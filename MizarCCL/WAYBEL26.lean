module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_7
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.PRALG_1
public import MizarCCL.WELLORD1
public import MizarCCL.QUANTAL1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.T_0TOPSP
public import MizarCCL.BORSUK_1
public import MizarCCL.TMAP_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL13
public import MizarCCL.WAYBEL15
public import MizarCCL.WAYBEL18
public import MizarCCL.WAYBEL20
public import MizarCCL.WAYBEL21
public import MizarCCL.WAYBEL25
public import MizarCCL.YELLOW14
public import MizarCCL.YELLOW16

@[expose] public section

/-!
# WAYBEL26 — Continuous Lattices between T₀ Spaces

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL26
("Continuous Lattices between T$_0$ Spaces", by Grzegorz Bancerek, September 24, 1999).
-/

namespace WAYBEL26

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

private theorem top_sub {T : PRE_TOPC.TopStruct.{u}} {V : TarskiSet.{u}} (h : V ∈ T.topology) :
    V ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family V h)

/-- Function mapping each element of A by F. -/
noncomputable def lam (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda A F)

theorem lam_spec (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (lam A F) ∧ RELAT_1.dom (lam A F) = A ∧
      ∀ x, x ∈ A → FUNCT_1.apply (lam A F) x = F x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda A F)

theorem lam_apply {A : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ A) : FUNCT_1.apply (lam A F) x = F x := (lam_spec A F).2.2 x hx

theorem lam_isFunctionOf {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (h : ∀ x, x ∈ A → F x ∈ B) : FUNCT_2.isFunctionOf (lam A F) A B := by
  have hs := lam_spec A F
  have hr : RELAT_1.rng (lam A F) ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
    have hxA : x ∈ A := hs.2.1 ▸ hx
    rw [hs.2.2 x hxA]
    exact h x hxA
  have := FUNCT_2.th2 hs.1 hr
  rwa [hs.2.1] at this

private theorem image_iff {A B f X y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    y ∈ RELAT_1.image f X ↔ ∃ x, x ∈ A ∧ x ∈ X ∧ y = FUNCT_1.apply f x := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hx⟩
    obtain ⟨hxd, hy⟩ := (FUNCT_1.th1 hf.1.1.2).mp hxy
    exact ⟨x, (FUNCT_2.functionOf_dom_eq hf hB) ▸ hxd, hx, hy⟩
  · rintro ⟨x, hxA, hx, hy⟩
    exact ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf hB).symm ▸ hxA, hy⟩, hx⟩

private theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdomf : RELAT_1.dom f = A := FUNCT_2.functionOf_dom_eq hf hBne
  have hdomg : RELAT_1.dom g = B := FUNCT_2.functionOf_dom_eq hg hCne
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ B := FUNCT_2.th5 hf hBne hx
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr
        ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hx, rfl⟩,
          (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg.symm ▸ hfx, rfl⟩⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := fun z hz => by
    obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng

private theorem comp_apply {A B f g x : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_1.isFunction g) (hx : x ∈ A) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) :=
  FUNCT_1.th13 hf.1.1.2 hg.2 ((FUNCT_2.functionOf_dom_eq hf hBne).symm ▸ hx)

private theorem comp_isContinuous {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) (hgc : PRE_TOPC.isContinuous Y Z g) :
    PRE_TOPC.isContinuous X Z (RELAT_1.comp f g) := by
  have hcomp := comp_isFunctionOf hYne hZne hf hg
  rw [TOPS_2.th43 hcomp (fun h => False.elim (hZne h))]
  intro P hPZ hPo
  have h1 : PRE_TOPC.isOpen Y (RELAT_1.invimage g P) :=
    (TOPS_2.th43 hg (fun h => False.elim (hZne h))).mp hgc P hPZ hPo
  have h1sub : RELAT_1.invimage g P ⊆ Y.carrier := fun y hy =>
    ((FUNCT_2.th38 hg hZne).mp hy).1
  have h2 : PRE_TOPC.isOpen X (RELAT_1.invimage f (RELAT_1.invimage g P)) :=
    (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc _ h1sub h1
  have heq : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) := by
    apply TARSKI.th1; intro x
    rw [FUNCT_2.th38 hcomp hZne, FUNCT_2.th38 hf hYne]
    constructor
    · rintro ⟨hx, hp⟩
      refine ⟨hx, (FUNCT_2.th38 hg hZne).mpr ⟨FUNCT_2.th5 hf hYne hx, ?_⟩⟩
      rwa [comp_apply hYne hf hg.1.1 hx] at hp
    · rintro ⟨hx, hp⟩
      refine ⟨hx, ?_⟩
      rw [comp_apply hYne hf hg.1.1 hx]
      exact ((FUNCT_2.th38 hg hZne).mp hp).2
  rw [heq]; exact h2

/-- Synonym for the product of relational structures. -/
noncomputable abbrev POS_prod (I J : TarskiSet.{u}) : ORDERS_2.RelStr.{u} := YELLOW_1.product I J

/-- Synonym for the product of topological structures. -/
noncomputable abbrev TOP_prod (I J : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} := WAYBEL18.productTop I J

/-- WAYBEL26:def 1 — oContMaps(X, Y) = ContMaps(X, Omega Y). -/
noncomputable def oContMaps (X Y : PRE_TOPC.TopStruct.{u}) : ORDERS_2.RelStr.{u} :=
  WAYBEL24.ContMaps X (WAYBEL25.Omega Y)

theorem reg_oContMaps_nonempty {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    (oContMaps X Y).carrier ≠ (∅ : TarskiSet.{u}) :=
  WAYBEL24.reg_ContMaps_nonempty hX hYne

theorem reg_oContMaps_preorder {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    ORDERS_2.isReflexive (oContMaps X Y) ∧ ORDERS_2.isTransitive (oContMaps X Y) ∧
      MONOID_0.isConstitutedFunctions (oContMaps X Y).toOneSorted :=
  ⟨WAYBEL24.reg_ContMaps_reflexive hYne (WAYBEL25.reg_Omega_reflexive Y),
   WAYBEL24.reg_ContMaps_transitive hYne (WAYBEL25.reg_Omega_transitive Y),
   WAYBEL24.reg_ContMaps_constitutedFunctions hYne⟩

theorem reg_oContMaps_antisymmetric {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hY0 : PRE_TOPC.isT0 Y) :
    ORDERS_2.isAntisymmetric (oContMaps X Y) :=
  WAYBEL24.reg_ContMaps_antisymmetric hYne (WAYBEL25.reg_Omega_antisymmetric hY0)

private theorem oContMaps_poset {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hY0 : PRE_TOPC.isT0 Y) :
    ORDERS_2.isPoset (oContMaps X Y) :=
  ⟨(reg_oContMaps_preorder hYne).1, (reg_oContMaps_preorder hYne).2.1,
    reg_oContMaps_antisymmetric hYne hY0⟩

theorem th1 {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {a : TarskiSet.{u}} :
    a ∈ (oContMaps X Y).carrier ↔
      FUNCT_2.isFunctionOf a X.carrier (WAYBEL25.Omega Y).carrier ∧
      PRE_TOPC.isContinuous X (WAYBEL25.Omega Y).toTopStruct a :=
  (WAYBEL24.def3 hYne).2.2 a

theorem th2 {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {a : TarskiSet.{u}} :
    a ∈ (oContMaps X Y).carrier ↔
      FUNCT_2.isFunctionOf a X.carrier Y.carrier ∧ PRE_TOPC.isContinuous X Y a :=
  (WAYBEL24.def3 hYne).2.2 a

theorem th3 {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {a b f g : TarskiSet.{u}} (ha : a ∈ (oContMaps X Y).carrier) (hb : b ∈ (oContMaps X Y).carrier)
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) (hg : FUNCT_2.isFunctionOf g X.carrier Y.carrier)
    (haf : a = f) (hbg : b = g) :
    ORDERS_2.le (oContMaps X Y) a b ↔ YELLOW_2.funcLe X.carrier (WAYBEL25.Omega Y).toRelStr f g := by
  subst haf; subst hbg
  change ORDERS_2.le (WAYBEL24.ContMaps X (WAYBEL25.Omega Y)) a b ↔ _
  rw [WAYBEL24.th20 (T := WAYBEL25.Omega Y) hYne ha hb]
  constructor
  · intro h i hi
    exact ⟨_, _, FUNCT_2.th5 hf hYne hi, FUNCT_2.th5 hg hYne hi, rfl, rfl, h i hi⟩
  · intro h i hi
    obtain ⟨x, y, _, _, rfl, rfl, hxy⟩ := h i hi
    exact hxy

private theorem le_iff {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ (oContMaps X Y).carrier) (hb : b ∈ (oContMaps X Y).carrier) :
    ORDERS_2.le (oContMaps X Y) a b ↔
      ∀ i, i ∈ X.carrier → ORDERS_2.le (WAYBEL25.Omega Y).toRelStr (FUNCT_1.apply a i) (FUNCT_1.apply b i) :=
  WAYBEL24.th20 hYne ha hb

/-- Redefinition of pi(A, x) as a subset of Omega Y. -/
theorem def_pi_redef {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {x A : TarskiSet.{u}} (hx : x ∈ X.carrier) (hA : A ⊆ (oContMaps X Y).carrier) :
    CARD_3.pi A x ⊆ (WAYBEL25.Omega Y).carrier := by
  intro y hy
  obtain ⟨f, _, hfA, rfl⟩ := (CARD_3.def6 A x y).mp hy
  exact FUNCT_2.th5 ((th2 hYne).mp (hA f hfA)).1 hYne hx

theorem reg_pi_nonempty {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (x : TarskiSet.{u}) (hA : A ⊆ (oContMaps X Y).carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) :
    CARD_3.pi A x ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 hAne
  exact mem_ne ((CARD_3.def6 A x _).mpr ⟨f, ((th2 hYne).mp (hA f hf)).1.1.1, hf, rfl⟩)

theorem th4 :
    YELLOW_9.isTopAugmentation (YELLOW_1.BoolePoset WAYBEL18.one1.{u})
      (WAYBEL25.Omega WAYBEL18.Sierpinski_Space.{u}) := by
  let B := YELLOW_1.BoolePoset (WAYBEL18.one1.{u})
  let S : WAYBEL_9.TopRelStr.{u} :=
    { carrier := B.carrier
      topology := AXIOMS.sep (ZFMISC_1.bool B.carrier)
        (fun U => WAYBEL11.isInaccessible B U ∧ WAYBEL_0.isUpper B U)
      topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
      InternalRel := B.InternalRel
      internalRel_rel := B.internalRel_rel }
  have hSc : WAYBEL11.isScott S := fun U hU => by
    change U ∈ AXIOMS.sep (ZFMISC_1.bool B.carrier) _ ↔ _
    rw [AXIOMS.sep_iff]
    exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩
  have hBP : ORDERS_2.isPoset B :=
    ⟨fun a ha => (YELLOW_1.th2 ha ha).mpr (fun _ h => h),
     fun a b c ha hb hc hab hbc => (YELLOW_1.th2 ha hc).mpr
       (fun z hz => (YELLOW_1.th2 hb hc).mp hbc z ((YELLOW_1.th2 ha hb).mp hab z hz)),
     fun a b ha hb hab hba => TARSKI.th1 fun z =>
       ⟨(YELLOW_1.th2 ha hb).mp hab z, (YELLOW_1.th2 hb ha).mp hba z⟩⟩
  have hcar : S.carrier = (WAYBEL18.Sierpinski_Space.{u}).carrier := by
    change (YELLOW_1.BoolePoset WAYBEL18.one1.{u}).carrier = _
    rw [YELLOW_1.BoolePoset_carrier]
    apply TARSKI.th1; intro x
    rw [ZFMISC_1.def1]
    change x ⊆ WAYBEL18.one1 ↔ x ∈ TARSKI.upair WAYBEL18.zero0 WAYBEL18.one1
    rw [TARSKI.def2]
    constructor
    · intro hx
      by_cases h0 : (∅ : TarskiSet.{u}) ∈ x
      · right; apply TARSKI.th1; intro z
        rw [TARSKI.def1]
        exact ⟨fun hz => (TARSKI.def1 _ z).mp (hx z hz), fun hz => hz ▸ h0⟩
      · left; apply TARSKI.th1; intro z
        exact ⟨fun hz => False.elim (h0 ((TARSKI.def1 _ z).mp (hx z hz) ▸ hz)),
               fun hz => False.elim (not_mem_empty z hz)⟩
    · rintro (rfl | rfl)
      · exact fun z hz => False.elim (not_mem_empty z hz)
      · exact fun _ hz => hz
  have htop : S.topology = (WAYBEL18.Sierpinski_Space.{u}).topology := WAYBEL18.th12 (T := S) rfl hSc
  have heq : S.toTopStruct = WAYBEL18.Sierpinski_Space.{u} := by
    cases h1 : S.toTopStruct with | mk a1 at1 af1 =>
    cases h2 : WAYBEL18.Sierpinski_Space.{u} with | mk b1 bt1 bf1 =>
    cases a1; cases b1; rw [h1, h2] at hcar htop
    simp only at hcar htop; subst hcar; subst htop; rfl
  have h := WAYBEL25.th16 hBP (YELLOW_1.BoolePoset_complete _) (S := S) rfl hSc
  rw [heq] at h
  exact h

theorem th5 {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    ∃ f, FUNCT_2.isFunctionOf f (YELLOW_1.InclPoset X.topology).carrier
        (oContMaps X WAYBEL18.Sierpinski_Space.{u}).carrier ∧
      WAYBEL_0.isIsomorphic (YELLOW_1.InclPoset X.topology)
        (oContMaps X WAYBEL18.Sierpinski_Space.{u}) f ∧
      ∀ V, V ⊆ X.carrier → PRE_TOPC.isOpen X V →
        FUNCT_1.apply f V = FUNCT_3.chi V X.carrier := by
  let SS := WAYBEL18.Sierpinski_Space.{u}
  have hSne : SS.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL18.Sierpinski_Space_nonempty
  let f := lam X.topology (fun V => FUNCT_3.chi V X.carrier)
  have hchi : ∀ V, V ∈ X.topology → FUNCT_3.chi V X.carrier ∈ (oContMaps X SS).carrier :=
    fun V hV => (th2 hSne).mpr (YELLOW16.th46 hX (top_sub hV) hV)
  have hf : FUNCT_2.isFunctionOf f X.topology (oContMaps X SS).carrier :=
    lam_isFunctionOf hchi
  have hTne : X.topology ≠ (∅ : TarskiSet.{u}) := mem_ne hX.1
  have hCne : (oContMaps X SS).carrier ≠ (∅ : TarskiSet.{u}) := reg_oContMaps_nonempty hX hSne
  have hord : ∀ V W, V ∈ X.topology → W ∈ X.topology →
      (ORDERS_2.le (YELLOW_1.InclPoset X.topology) V W ↔
        ORDERS_2.le (oContMaps X SS) (FUNCT_1.apply f V) (FUNCT_1.apply f W)) := by
    intro V W hV hW
    rw [lam_apply hV, lam_apply hW, YELLOW_1.th3 hTne hV hW]
    have h1 := (th2 hSne).mp (hchi V hV)
    have h2 := (th2 hSne).mp (hchi W hW)
    rw [th3 hSne (hchi V hV) (hchi W hW) h1.1 h2.1 rfl rfl]
    exact YELLOW16.th49 (T := X.toOneSorted) (top_sub hV) (top_sub hW) th4
  have h1open : TARSKI.singleton WAYBEL18.one1.{u} ∈ SS.topology :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))
  have h1sub : TARSKI.singleton WAYBEL18.one1.{u} ⊆ SS.carrier := top_sub h1open
  have hrng : RELAT_1.rng f = (oContMaps X SS).carrier := by
    apply TARSKI.th1; intro t
    constructor
    · intro ht
      obtain ⟨x, hxt⟩ := (RELAT_1.rng_iff _ _).mp ht
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxt)).2
    · intro ht
      obtain ⟨hg, hgc⟩ := (th2 hSne).mp ht
      let V := RELAT_1.invimage t (TARSKI.singleton WAYBEL18.one1.{u})
      have hVo : V ∈ X.topology :=
        (TOPS_2.th43 hg (fun h => False.elim (hSne h))).mp hgc _ h1sub h1open
      have heq : t = FUNCT_3.chi V X.carrier := by
        have hc := (YELLOW16.th46 hX (top_sub hVo) hVo).1
        apply FUNCT_2.th63 hg hc
        intro x hx
        have htx := FUNCT_2.th5 hg hSne hx
        by_cases hxV : x ∈ V
        · rw [(FUNCT_3.def3 hx).1 hxV]
          exact (TARSKI.def1 _ _).mp ((FUNCT_2.th38 hg hSne).mp hxV).2
        · rw [(FUNCT_3.def3 hx).2 hxV]
          rcases (TARSKI.def2 _ _ _).mp htx with h0 | h1
          · exact h0
          · exact False.elim (hxV ((FUNCT_2.th38 hg hSne).mpr ⟨hx, (TARSKI.def1 _ _).mpr h1⟩))
      apply (FUNCT_1.def3 hf.1.1.2).mpr
      refine ⟨V, (FUNCT_2.functionOf_dom_eq hf hCne).symm ▸ hVo, ?_⟩
      rw [lam_apply hVo]
      exact heq
  have hinj : FUNCT_1.isOneToOne f := by
    intro x y hx hy hxy
    have hd := FUNCT_2.functionOf_dom_eq hf hCne
    rw [hd] at hx hy
    rw [lam_apply hx, lam_apply hy] at hxy
    exact FUNCT_3.th38 (top_sub hx) (top_sub hy) hxy
  refine ⟨f, hf, ?_, fun V _ hV => lam_apply hV⟩
  exact (WAYBEL_0.th66 (S := YELLOW_1.InclPoset X.topology) (T := oContMaps X SS) hTne hCne hf).mpr ⟨hinj, hrng, hord⟩

theorem th6 {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    WAYBEL_1.areIsomorphic (YELLOW_1.InclPoset X.topology)
      (oContMaps X WAYBEL18.Sierpinski_Space.{u}) := by
  obtain ⟨f, hf, hiso, _⟩ := th5 hX
  exact ⟨f, hf, hiso⟩

/-- WAYBEL26:def 2 — postcomposition oContMaps(X, f). -/
noncomputable def oContMapsPost (X Y _Z : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  lam (oContMaps X Y).carrier (fun g => RELAT_1.comp g f)

/-- WAYBEL26:def 3 — precomposition oContMaps(f, X). -/
noncomputable def oContMapsPre (X _Y Z : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  lam (oContMaps Z X).carrier (fun g => RELAT_1.comp f g)

theorem def2 {X Y Z : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hg : g ∈ (oContMaps X Y).carrier) :
    FUNCT_1.apply (oContMapsPost X Y Z f) g = RELAT_1.comp g f :=
  lam_apply hg

theorem def3 {X Y Z : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hg : g ∈ (oContMaps Z X).carrier) :
    FUNCT_1.apply (oContMapsPre X Y Z f) g = RELAT_1.comp f g :=
  lam_apply hg

private theorem post_mem {X Y Z : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ (oContMaps Y Z).carrier) (hg : g ∈ (oContMaps X Y).carrier) :
    RELAT_1.comp g f ∈ (oContMaps X Z).carrier := by
  obtain ⟨hf1, hf2⟩ := (th2 hZne).mp hf
  obtain ⟨hg1, hg2⟩ := (th2 hYne).mp hg
  exact (th2 hZne).mpr ⟨comp_isFunctionOf hYne hZne hg1 hf1, comp_isContinuous hYne hZne hg1 hf1 hg2 hf2⟩

theorem oContMapsPost_isFunctionOf {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    FUNCT_2.isFunctionOf (oContMapsPost X Y Z f) (oContMaps X Y).carrier (oContMaps X Z).carrier :=
  lam_isFunctionOf fun _ hg => post_mem hYne hZne ((th2 hZne).mpr ⟨hf, hfc⟩) hg

theorem oContMapsPre_isFunctionOf {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    FUNCT_2.isFunctionOf (oContMapsPre X Y Z f) (oContMaps Z X).carrier (oContMaps Y X).carrier :=
  lam_isFunctionOf fun _ hg => post_mem hZne hXne hg ((th2 hZne).mpr ⟨hf, hfc⟩)

private theorem pi_iff {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {A x y : TarskiSet.{u}} (hA : A ⊆ (oContMaps X Y).carrier) :
    y ∈ CARD_3.pi A x ↔ ∃ f, f ∈ A ∧ y = FUNCT_1.apply f x := by
  rw [CARD_3.def6]
  constructor
  · rintro ⟨f, _, hf, hy⟩; exact ⟨f, hf, hy⟩
  · rintro ⟨f, hf, hy⟩; exact ⟨f, ((th2 hYne).mp (hA f hf)).1.1.1, hf, hy⟩

private theorem pi_directed {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {A x : TarskiSet.{u}} (hA : A ⊆ (oContMaps X Y).carrier)
    (hdir : WAYBEL_0.isDirected (oContMaps X Y) A) (hx : x ∈ X.carrier) :
    WAYBEL_0.isDirected (WAYBEL25.Omega Y).toRelStr (CARD_3.pi A x) := by
  intro a b _ _ ha hb
  obtain ⟨f, hf, rfl⟩ := (pi_iff hYne hA).mp ha
  obtain ⟨g, hg, rfl⟩ := (pi_iff hYne hA).mp hb
  obtain ⟨h, hh, hhA, hfh, hgh⟩ := hdir f g (hA f hf) (hA g hg) hf hg
  exact ⟨FUNCT_1.apply h x, FUNCT_2.th5 ((th2 hYne).mp hh).1 hYne hx,
    (pi_iff hYne hA).mpr ⟨h, hhA, rfl⟩,
    (le_iff hYne (hA f hf) hh).mp hfh x hx,
    (le_iff hYne (hA g hg) hh).mp hgh x hx⟩

private theorem meets_exists {A B : TarskiSet.{u}} (h : XBOOLE_0.meets A B) :
    ∃ z, z ∈ A ∧ z ∈ B := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.def4]
  exact ⟨fun hz => False.elim (hn ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩

/-- Directed suprema in oContMaps(X, Y) are computed pointwise. -/
theorem directed_sup_pointwise {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY0 : T_0TOPSP.isT0TopSpace Y)
    (hYmc : WAYBEL25.isMonotoneConvergence Y)
    {A : TarskiSet.{u}} (hA : A ⊆ (oContMaps X Y).carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hdir : WAYBEL_0.isDirected (oContMaps X Y) A) :
    YELLOW_0.exSupOf A (oContMaps X Y) ∧
      ∀ x, x ∈ X.carrier →
        FUNCT_1.apply (YELLOW_0.sup A (oContMaps X Y)) x =
          YELLOW_0.sup (CARD_3.pi A x) (WAYBEL25.Omega Y).toRelStr := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  let O := (WAYBEL25.Omega Y).toRelStr
  have hex : ∀ x, x ∈ X.carrier → YELLOW_0.exSupOf (CARD_3.pi A x) O := fun x hx =>
    (hYmc _ (def_pi_redef hYne hx hA) (reg_pi_nonempty hYne x hA hAne)
      (pi_directed hYne hA hdir hx)).1
  let s := lam X.carrier (fun x => YELLOW_0.sup (CARD_3.pi A x) O)
  have hsfn : FUNCT_2.isFunctionOf s X.carrier Y.carrier :=
    lam_isFunctionOf fun x hx => (YELLOW_0.def9 (hex x hx)).1
  have hsapp : ∀ x, x ∈ X.carrier → FUNCT_1.apply s x = YELLOW_0.sup (CARD_3.pi A x) O :=
    fun _ hx => lam_apply hx
  have hscont : PRE_TOPC.isContinuous X Y s := by
    rw [TOPS_2.th43 hsfn (fun h => False.elim (hYne h))]
    intro V hVY hVo
    let F := AXIOMS.sep X.topology (fun U => U ⊆ RELAT_1.invimage s V)
    have hFsub : F ⊆ X.topology := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
    have hFfam : F ⊆ ZFMISC_1.bool X.carrier := fun U hU => X.topology_family U (hFsub U hU)
    have hunion : RELAT_1.invimage s V = TARSKI.union F := by
      apply TARSKI.th1; intro x
      rw [TARSKI.def4]
      constructor
      · intro hxinv
        obtain ⟨hx, hsx⟩ := (FUNCT_2.th38 hsfn hYne).mp hxinv
        rw [hsapp x hx] at hsx
        have hm := (hYmc _ (def_pi_redef hYne hx hA) (reg_pi_nonempty hYne x hA hAne)
          (pi_directed hYne hA hdir hx)).2 V hVY hVo hsx
        obtain ⟨y, hy, hyV⟩ := meets_exists hm
        obtain ⟨f, hfA, rfl⟩ := (pi_iff hYne hA).mp hy
        obtain ⟨hf, hfc⟩ := (th2 hYne).mp (hA f hfA)
        let U := RELAT_1.invimage f V
        have hUo : U ∈ X.topology :=
          (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc V hVY hVo
        refine ⟨U, (FUNCT_2.th38 hf hYne).mpr ⟨hx, hyV⟩, (AXIOMS.sep_iff _ _ _).mpr ⟨hUo, ?_⟩⟩
        intro z hz
        obtain ⟨hzX, hfz⟩ := (FUNCT_2.th38 hf hYne).mp hz
        apply (FUNCT_2.th38 hsfn hYne).mpr
        refine ⟨hzX, ?_⟩
        have hfzY := FUNCT_2.th5 hf hYne hzX
        have hsz := (YELLOW_0.def9 (hex z hzX))
        rw [hsapp z hzX]
        exact WAYBEL25.th23 hVY hVo _ _ hfzY hsz.1 hfz
          (hsz.2.1 _ hfzY ((pi_iff hYne hA).mpr ⟨f, hfA, rfl⟩))
      · rintro ⟨U, hxU, hUF⟩
        exact ((AXIOMS.sep_iff _ _ U).mp hUF).2 x hxU
    rw [hunion]
    exact hX.2.1 F hFfam hFsub
  have hs : s ∈ (oContMaps X Y).carrier := (th2 hYne).mpr ⟨hsfn, hscont⟩
  have hupper : LATTICE3.isSetLEThan (oContMaps X Y) A s := by
    intro f hf hfA
    apply (le_iff hYne hf hs).mpr
    intro x hx
    rw [hsapp x hx]
    exact (YELLOW_0.def9 (hex x hx)).2.1 _ (FUNCT_2.th5 ((th2 hYne).mp hf).1 hYne hx)
      ((pi_iff hYne hA).mpr ⟨f, hfA, rfl⟩)
  have hleast : ∀ b, b ∈ (oContMaps X Y).carrier →
      LATTICE3.isSetLEThan (oContMaps X Y) A b → ORDERS_2.le (oContMaps X Y) s b := by
    intro b hb hbu
    apply (le_iff hYne hs hb).mpr
    intro x hx
    rw [hsapp x hx]
    apply (YELLOW_0.def9 (hex x hx)).2.2.1 _ (FUNCT_2.th5 ((th2 hYne).mp hb).1 hYne hx)
    intro y _ hy
    obtain ⟨f, hfA, rfl⟩ := (pi_iff hYne hA).mp hy
    exact (le_iff hYne (hA f hfA) hb).mp (hbu f (hA f hfA) hfA) x hx
  have hAex : YELLOW_0.exSupOf A (oContMaps X Y) :=
    (YELLOW_0.th15 (reg_oContMaps_antisymmetric hYne hY0.2.2) A).mpr ⟨s, hs, hupper, hleast⟩
  have heq : s = YELLOW_0.sup A (oContMaps X Y) :=
    (YELLOW_0.def9 hAex).2.2.2 s hs hupper hleast
  exact ⟨hAex, fun x hx => heq ▸ hsapp x hx⟩

theorem th7 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY0 : T_0TOPSP.isT0TopSpace Y)
    (hYmc : WAYBEL25.isMonotoneConvergence Y) :
    WAYBEL_0.isUpComplete (oContMaps X Y) := by
  intro A hA hAne hdir
  have h := YELLOW_0.def9 (directed_sup_pointwise hX hY0 hYmc hA hAne hdir).1
  exact ⟨_, h.1, h.2.1, h.2.2.1⟩

theorem th8 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    ORDERS_3.isMonotone (oContMaps X Y) (oContMaps X Z) (oContMapsPost X Y Z f) := by
  intro a b ha hb hab
  rw [def2 ha, def2 hb]
  have hfm := (th2 hZne).mpr ⟨hf, hfc⟩
  apply (le_iff hZne (post_mem hYne hZne hfm ha) (post_mem hYne hZne hfm hb)).mpr
  intro x hx
  have ha' := ((th2 hYne).mp ha).1
  have hb' := ((th2 hYne).mp hb).1
  rw [comp_apply hYne ha' hf.1.1 hx, comp_apply hYne hb' hf.1.1 hx]
  exact WAYBEL25.th21 hZne hf hfc _ _ (FUNCT_2.th5 ha' hYne hx) (FUNCT_2.th5 hb' hYne hx)
    ((le_iff hYne ha hb).mp hab x hx)

/-- The unlabeled theorem between Th8 and Th10: postcomposition preserves idempotence. -/
theorem th9 {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Y Y f)
    (hid : QUANTAL1.isIdempotent f) :
    QUANTAL1.isIdempotent (oContMapsPost X Y Y f) := by
  let F := oContMapsPost X Y Y f
  have hC := reg_oContMaps_nonempty (X := X) hX hYne
  have hF : FUNCT_2.isFunctionOf F (oContMaps X Y).carrier (oContMaps X Y).carrier :=
    oContMapsPost_isFunctionOf hYne hYne hf hfc
  apply FUNCT_2.th63 (comp_isFunctionOf hC hC hF hF) hF
  intro g hg
  rw [comp_apply hC hF hF.1.1 hg]
  change FUNCT_1.apply (oContMapsPost X Y Y f) (FUNCT_1.apply (oContMapsPost X Y Y f) g) =
    FUNCT_1.apply (oContMapsPost X Y Y f) g
  rw [def2 hg, def2 (post_mem hYne hYne ((th2 hYne).mpr ⟨hf, hfc⟩) hg), RELAT_1.th36]
  rw [show RELAT_1.comp f f = f from hid]

theorem th10 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    ORDERS_3.isMonotone (oContMaps Z X) (oContMaps Y X) (oContMapsPre X Y Z f) := by
  intro a b ha hb hab
  rw [def3 ha, def3 hb]
  have hfm := (th2 hZne).mpr ⟨hf, hfc⟩
  apply (le_iff hXne (post_mem hZne hXne ha hfm) (post_mem hZne hXne hb hfm)).mpr
  intro x hx
  rw [comp_apply hZne hf ((th2 hXne).mp ha).1.1.1 hx,
      comp_apply hZne hf ((th2 hXne).mp hb).1.1.1 hx]
  exact (le_iff hXne ha hb).mp hab _ (FUNCT_2.th5 hf hZne hx)

theorem th11 {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hY : PRE_TOPC.isTopSpace Y)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Y Y f)
    (hid : QUANTAL1.isIdempotent f) :
    QUANTAL1.isIdempotent (oContMapsPre X Y Y f) := by
  let F := oContMapsPre X Y Y f
  have hC := reg_oContMaps_nonempty (X := Y) hY hXne
  have hF : FUNCT_2.isFunctionOf F (oContMaps Y X).carrier (oContMaps Y X).carrier :=
    oContMapsPre_isFunctionOf hXne hYne hf hfc
  apply FUNCT_2.th63 (comp_isFunctionOf hC hC hF hF) hF
  intro g hg
  rw [comp_apply hC hF hF.1.1 hg]
  change FUNCT_1.apply (oContMapsPre X Y Y f) (FUNCT_1.apply (oContMapsPre X Y Y f) g) =
    FUNCT_1.apply (oContMapsPre X Y Y f) g
  rw [def3 hg, def3 (post_mem hYne hXne hg ((th2 hYne).mpr ⟨hf, hfc⟩)), ← RELAT_1.th36]
  rw [show RELAT_1.comp f f = f from hid]

private theorem lam_image_iff {A F y : TarskiSet.{u}} {G : TarskiSet.{u} → TarskiSet.{u}} :
    y ∈ RELAT_1.image (lam A G) F ↔ ∃ x, x ∈ A ∧ x ∈ F ∧ y = G x := by
  have hs := lam_spec A G
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hx⟩
    obtain ⟨hxd, hy⟩ := (FUNCT_1.th1 hs.1.2).mp hxy
    have hxA : x ∈ A := hs.2.1 ▸ hxd
    exact ⟨x, hxA, hx, hy.trans (hs.2.2 x hxA)⟩
  · rintro ⟨x, hxA, hx, hy⟩
    exact ⟨x, (FUNCT_1.th1 hs.1.2).mpr ⟨hs.2.1.symm ▸ hxA, hy.trans (hs.2.2 x hxA).symm⟩, hx⟩

theorem th12 {X Y Z : PRE_TOPC.TopStruct.{u}} {f x A : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f)
    (hx : x ∈ X.carrier) (hA : A ⊆ (oContMaps X Y).carrier) :
    CARD_3.pi (RELAT_1.image (oContMapsPost X Y Z f) A) x =
      RELAT_1.image f (CARD_3.pi A x) := by
  have hfm := (th2 hZne).mpr ⟨hf, hfc⟩
  apply TARSKI.th1; intro a
  rw [CARD_3.def6, image_iff hf hZne]
  constructor
  · rintro ⟨h, _, hh, rfl⟩
    obtain ⟨g, hg, hgA, rfl⟩ := (lam_image_iff (G := fun g => RELAT_1.comp g f)).mp hh
    have hg' := ((th2 hYne).mp hg).1
    exact ⟨FUNCT_1.apply g x, FUNCT_2.th5 hg' hYne hx,
      (pi_iff hYne hA).mpr ⟨g, hgA, rfl⟩, comp_apply hYne hg' hf.1.1 hx⟩
  · rintro ⟨b, _, hb, rfl⟩
    obtain ⟨g, hgA, rfl⟩ := (pi_iff hYne hA).mp hb
    have hg := hA g hgA
    have hcomp := post_mem hYne hZne hfm hg
    refine ⟨RELAT_1.comp g f, ((th2 hZne).mp hcomp).1.1.1, ?_, ?_⟩
    · exact (lam_image_iff (G := fun g => RELAT_1.comp g f)).mpr ⟨g, hg, hgA, rfl⟩
    · exact (comp_apply hYne ((th2 hYne).mp hg).1 hf.1.1 hx).symm

theorem th14 {X Y Z : PRE_TOPC.TopStruct.{u}} {f x A : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f)
    (hx : x ∈ Y.carrier) (hA : A ⊆ (oContMaps Z X).carrier) :
    CARD_3.pi (RELAT_1.image (oContMapsPre X Y Z f) A) x =
      CARD_3.pi A (FUNCT_1.apply f x) := by
  have hfm := (th2 hZne).mpr ⟨hf, hfc⟩
  apply TARSKI.th1; intro a
  rw [CARD_3.def6, pi_iff hXne hA]
  constructor
  · rintro ⟨h, _, hh, rfl⟩
    obtain ⟨g, hg, hgA, rfl⟩ := (lam_image_iff (G := fun g => RELAT_1.comp f g)).mp hh
    exact ⟨g, hgA, comp_apply hZne hf ((th2 hXne).mp hg).1.1.1 hx⟩
  · rintro ⟨g, hgA, rfl⟩
    have hg := hA g hgA
    have hcomp := post_mem hZne hXne hg hfm
    refine ⟨RELAT_1.comp f g, ((th2 hXne).mp hcomp).1.1.1, ?_, ?_⟩
    · exact (lam_image_iff (G := fun g => RELAT_1.comp f g)).mpr ⟨g, hg, hgA, rfl⟩
    · exact (comp_apply hZne hf ((th2 hXne).mp hg).1.1.1 hx).symm

private theorem image_directed {L M : ORDERS_2.RelStr.{u}} {F A : TarskiSet.{u}}
    (hM : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F L.carrier M.carrier) (hmon : ORDERS_3.isMonotone L M F)
    (hA : A ⊆ L.carrier) (hAne : A ≠ (∅ : TarskiSet.{u})) (hdir : WAYBEL_0.isDirected L A) :
    RELAT_1.image F A ⊆ M.carrier ∧ RELAT_1.image F A ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isDirected M (RELAT_1.image F A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, _, rfl⟩ := (image_iff hF hM).mp hy
    exact FUNCT_2.th5 hF hM hx
  · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hAne
    exact mem_ne ((image_iff hF hM).mpr ⟨x, hA x hx, hx, rfl⟩)
  · intro a b _ _ ha hb
    obtain ⟨x, hx, hxA, rfl⟩ := (image_iff hF hM).mp ha
    obtain ⟨y, hy, hyA, rfl⟩ := (image_iff hF hM).mp hb
    obtain ⟨z, hz, hzA, hxz, hyz⟩ := hdir x y hx hy hxA hyA
    exact ⟨FUNCT_1.apply F z, FUNCT_2.th5 hF hM hz,
      (image_iff hF hM).mpr ⟨z, hz, hzA, rfl⟩,
      hmon x z hx hz hxz, hmon y z hy hz hyz⟩

theorem th13 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : WAYBEL25.isMonotoneConvergence Y)
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    WAYBEL_0.isDirectedSupsPreserving (oContMaps X Y) (oContMaps X Z) (oContMapsPost X Y Z f) := by
  intro A hA hAne hdir _
  have hYne := hY0.1
  have hZne := hZ0.1
  have hF := oContMapsPost_isFunctionOf (X := X) hYne hZne hf hfc
  have hC := reg_oContMaps_nonempty (X := X) hX hZne
  obtain ⟨hIs, hIne, hId⟩ := image_directed hC hF (th8 hYne hZne hf hfc) hA hAne hdir
  obtain ⟨hSe, hSp⟩ := directed_sup_pointwise hX hY0 hYmc hA hAne hdir
  obtain ⟨hIe, hIp⟩ := directed_sup_pointwise hX hZ0 hZmc hIs hIne hId
  refine ⟨hIe, ?_⟩
  have hS := (YELLOW_0.def9 hSe).1
  have hI := (YELLOW_0.def9 hIe).1
  rw [def2 hS]
  apply FUNCT_2.th63 ((th2 hZne).mp hI).1
    ((th2 hZne).mp (post_mem hYne hZne ((th2 hZne).mpr ⟨hf, hfc⟩) hS)).1
  intro x hx
  rw [hIp x hx, comp_apply hYne ((th2 hYne).mp hS).1 hf.1.1 hx, hSp x hx,
    th12 hYne hZne hf hfc hx hA]
  have hp := WAYBEL25.th35 hYmc hZ0 hf hfc (CARD_3.pi A x)
    (def_pi_redef hYne hx hA) (reg_pi_nonempty hYne x hA hAne) (pi_directed hYne hA hdir hx)
  exact (hp (hYmc _ (def_pi_redef hYne hx hA) (reg_pi_nonempty hYne x hA hAne)
    (pi_directed hYne hA hdir hx)).1).2

theorem th15 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX0 : T_0TOPSP.isT0TopSpace X) (hXmc : WAYBEL25.isMonotoneConvergence X)
    (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier) (hfc : PRE_TOPC.isContinuous Y Z f) :
    WAYBEL_0.isDirectedSupsPreserving (oContMaps Z X) (oContMaps Y X) (oContMapsPre X Y Z f) := by
  intro A hA hAne hdir _
  have hXne := hX0.1
  have hF := oContMapsPre_isFunctionOf (X := X) hXne hZne hf hfc
  have hC := reg_oContMaps_nonempty (X := Y) hY hXne
  obtain ⟨hIs, hIne, hId⟩ := image_directed hC hF (th10 hXne hZne hf hfc) hA hAne hdir
  obtain ⟨hSe, hSp⟩ := directed_sup_pointwise hZ hX0 hXmc hA hAne hdir
  obtain ⟨hIe, hIp⟩ := directed_sup_pointwise hY hX0 hXmc hIs hIne hId
  refine ⟨hIe, ?_⟩
  have hS := (YELLOW_0.def9 hSe).1
  have hI := (YELLOW_0.def9 hIe).1
  rw [def3 hS]
  apply FUNCT_2.th63 ((th2 hXne).mp hI).1
    ((th2 hXne).mp (post_mem hZne hXne hS ((th2 hZne).mpr ⟨hf, hfc⟩))).1
  intro x hx
  rw [hIp x hx, comp_apply hZne hf ((th2 hXne).mp hS).1.1.1 hx,
    hSp _ (FUNCT_2.th5 hf hZne hx), th14 hXne hZne hf hfc hx hA]

private theorem widen {A B C f : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hBC : B ⊆ C) : FUNCT_2.isFunctionOf f A C := by
  apply FUNCT_2.functionOf_of hf.1.1 (FUNCT_2.functionOf_dom_eq hf hB)
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ _).mp hy
  exact hBC y (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem omega_sub_le {Y Z : PRE_TOPC.TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y Z)
    {a b : TarskiSet.{u}} (ha : a ∈ Y.carrier) (hb : b ∈ Y.carrier) :
    ORDERS_2.le (WAYBEL25.Omega Y).toRelStr a b ↔ ORDERS_2.le (WAYBEL25.Omega Z).toRelStr a b :=
  ⟨YELLOW_0.th59 (WAYBEL25.th17 hsub).1, fun h => YELLOW_0.th60 (WAYBEL25.th17 hsub).2 h ha hb⟩

theorem th16 {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace Y Z) :
    YELLOW_0.isSubRelStr (oContMaps X Z) (oContMaps X Y) ∧
      YELLOW_0.isFull (oContMaps X Z) (oContMaps X Y) := by
  have hcar : (oContMaps X Y).carrier ⊆ (oContMaps X Z).carrier := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := (th2 hYne).mp hf
    exact (th2 hZne).mpr ⟨widen hYne hf1 hsub.1,
      PRE_TOPC.th26 hX hZ (PRE_TOPC.subSpace_isTopSpace hZ hsub) hf1 hf2 hsub⟩
  have hle : ∀ a b, a ∈ (oContMaps X Y).carrier → b ∈ (oContMaps X Y).carrier →
      (ORDERS_2.le (oContMaps X Y) a b ↔ ORDERS_2.le (oContMaps X Z) a b) := by
    intro a b ha hb
    rw [le_iff hYne ha hb, le_iff hZne (hcar a ha) (hcar b hb)]
    constructor
    · intro h x hx
      exact (omega_sub_le hsub (FUNCT_2.th5 ((th2 hYne).mp ha).1 hYne hx)
        (FUNCT_2.th5 ((th2 hYne).mp hb).1 hYne hx)).mp (h x hx)
    · intro h x hx
      exact (omega_sub_le hsub (FUNCT_2.th5 ((th2 hYne).mp ha).1 hYne hx)
        (FUNCT_2.th5 ((th2 hYne).mp hb).1 hYne hx)).mpr (h x hx)
  have hfull : YELLOW_0.isFull (oContMaps X Z) (oContMaps X Y) := by
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ((oContMaps X Y).internalRel_rel p hp)
      exact (WELLORD1.restrict2_iff _ _ _ _).mpr ⟨(hle a b ha hb).mp hp, ha, hb⟩
    · intro hp
      obtain ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ p).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
      exact (hle a b ha hb).mpr hp1
  refine ⟨⟨hcar, ?_⟩, hfull⟩
  intro p hp
  have hp' : p ∈ WELLORD1.restrict2 (oContMaps X Z).InternalRel (oContMaps X Y).carrier := hfull ▸ hp
  exact ((XBOOLE_0.def4 _ _ p).mp hp').1

private theorem retract_sup {Y Z : PRE_TOPC.TopStruct.{u}} {f D : TarskiSet.{u}}
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hf : FUNCT_2.isFunctionOf f Z.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Z Y f)
    (hret : BORSUK_1.isRetraction Y f)
    (hD : D ⊆ Y.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hdir : WAYBEL_0.isDirected (WAYBEL25.Omega Z).toRelStr D) :
    YELLOW_0.exSupOf D (WAYBEL25.Omega Z).toRelStr ∧
      YELLOW_0.sup D (WAYBEL25.Omega Z).toRelStr ∈ Y.carrier := by
  have hZne := hZ0.1
  have hDZ : D ⊆ Z.carrier := fun x hx => hsub.1 x (hD x hx)
  have hex := (hZmc D hDZ hDne hdir).1
  have hs := YELLOW_0.def9 hex
  have hfZ := widen hYne hf hsub.1
  have hfcZ := PRE_TOPC.th26 hZ0.2.1 hZ0.2.1 (PRE_TOPC.subSpace_isTopSpace hZ0.2.1 hsub) hf hfc hsub
  have him : RELAT_1.image f D = D := by
    apply TARSKI.th1; intro y
    rw [image_iff hfZ hZne]
    constructor
    · rintro ⟨x, _, hx, rfl⟩
      rw [hret x (hD x hx)]; exact hx
    · intro hy
      exact ⟨y, hDZ y hy, hy, (hret y (hD y hy)).symm⟩
  have hp := WAYBEL25.th35 hZmc hZ0 hfZ hfcZ D hDZ hDne hdir hex
  refine ⟨hex, ?_⟩
  have he : YELLOW_0.sup D (WAYBEL25.Omega Z).toRelStr =
      FUNCT_1.apply f (YELLOW_0.sup D (WAYBEL25.Omega Z).toRelStr) := by
    rw [← hp.2, him]
  rw [he]
  exact FUNCT_2.th5 hf hYne hs.1

theorem th17 {Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hf : FUNCT_2.isFunctionOf f Z.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Z Y f)
    (hret : BORSUK_1.isRetraction Y f) :
    YELLOW_0.isSubRelStr (WAYBEL25.Omega Z).toRelStr (WAYBEL25.Omega Y).toRelStr ∧
      WAYBEL_0.isDirectedSupsInheriting (WAYBEL25.Omega Z).toRelStr (WAYBEL25.Omega Y).toRelStr := by
  refine ⟨(WAYBEL25.th17 hsub).1, ?_⟩
  intro D hD hdir hDne _
  have hdirZ : WAYBEL_0.isDirected (WAYBEL25.Omega Z).toRelStr D := by
    intro a b _ _ ha hb
    obtain ⟨c, hc, hcD, hac, hbc⟩ := hdir a b (hD a ha) (hD b hb) ha hb
    exact ⟨c, hsub.1 c hc, hcD, (omega_sub_le hsub (hD a ha) hc).mp hac,
      (omega_sub_le hsub (hD b hb) hc).mp hbc⟩
  exact (retract_sup hZ0 hZmc hYne hsub hf hfc hret hD hDne hdirZ).2

/-- WAYBEL26:Lm1 — a retraction onto a subspace makes that subspace monotone-convergence. -/
theorem lm1 {Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hf : FUNCT_2.isFunctionOf f Z.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Z Y f)
    (hret : BORSUK_1.isRetraction Y f) :
    WAYBEL25.isMonotoneConvergence Y := by
  intro D hD hDne hdir
  have hdirZ : WAYBEL_0.isDirected (WAYBEL25.Omega Z).toRelStr D := by
    intro a b _ _ ha hb
    obtain ⟨c, hc, hcD, hac, hbc⟩ := hdir a b (hD a ha) (hD b hb) ha hb
    exact ⟨c, hsub.1 c hc, hcD, (omega_sub_le hsub (hD a ha) hc).mp hac,
      (omega_sub_le hsub (hD b hb) hc).mp hbc⟩
  obtain ⟨hex, hsY⟩ := retract_sup hZ0 hZmc hYne hsub hf hfc hret hD hDne hdirZ
  let s := YELLOW_0.sup D (WAYBEL25.Omega Z).toRelStr
  have hs := YELLOW_0.def9 hex
  have hup : LATTICE3.isSetLEThan (WAYBEL25.Omega Y).toRelStr D s := fun a ha haD =>
    (omega_sub_le hsub ha hsY).mpr (hs.2.1 a (hsub.1 a ha) haD)
  have hleast : ∀ b, b ∈ Y.carrier → LATTICE3.isSetLEThan (WAYBEL25.Omega Y).toRelStr D b →
      ORDERS_2.le (WAYBEL25.Omega Y).toRelStr s b := by
    intro b hb hbu
    apply (omega_sub_le hsub hsY hb).mpr
    apply hs.2.2.1 b (hsub.1 b hb)
    intro a _ haD
    exact (omega_sub_le hsub (hD a haD) hb).mp (hbu a (hD a haD) haD)
  have hexY : YELLOW_0.exSupOf D (WAYBEL25.Omega Y).toRelStr :=
    (YELLOW_0.th15 (WAYBEL25.reg_Omega_antisymmetric (TSP_1.th14 hsub hYne hZ0.2.2)) D).mpr
      ⟨s, hsY, hup, hleast⟩
  have heq : s = YELLOW_0.sup D (WAYBEL25.Omega Y).toRelStr :=
    (YELLOW_0.def9 hexY).2.2.2 s hsY hup hleast
  refine ⟨hexY, ?_⟩
  intro V hVY hVo hsV
  obtain ⟨Q, hQZ, hQo, hVQ⟩ := (hsub.2 V hVY).mp hVo
  have hsQ : s ∈ Q := by
    rw [← heq, hVQ] at hsV
    exact ((XBOOLE_0.def4 _ _ _).mp hsV).1
  exact (hZmc D (fun x hx => hsub.1 x (hD x hx)) hDne hdirZ).2 Q hQZ hQo hsQ |> fun hm => by
    obtain ⟨d, hdD, hdQ⟩ := meets_exists hm
    intro hmiss
    apply not_mem_empty d
    have hdV : d ∈ V := hVQ ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hdQ, hD d hdD⟩
    have : d ∈ D ∩ V := (XBOOLE_0.def4 _ _ _).mpr ⟨hdD, hdV⟩
    change D ∩ V = (∅ : TarskiSet.{u}) at hmiss
    rwa [hmiss] at this

theorem th18 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hf : FUNCT_2.isFunctionOf f Z.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous Z Y f)
    (hret : BORSUK_1.isRetraction Y f) :
    YELLOW16.isRetractionOf (oContMapsPost X Z Y f) (oContMaps X Z) (oContMaps X Y) := by
  have hZne := hZ0.1
  have hY0 : T_0TOPSP.isT0TopSpace Y :=
    ⟨hYne, PRE_TOPC.subSpace_isTopSpace hZ0.2.1 hsub, TSP_1.th14 hsub hYne hZ0.2.2⟩
  have hYmc := lm1 hZ0 hZmc hYne hsub hf hfc hret
  have hF := oContMapsPost_isFunctionOf (X := X) hZne hYne hf hfc
  obtain ⟨hCS, hCF⟩ := th16 (X := X) hX hZ0.2.1 hYne hZne hsub
  have hCY := reg_oContMaps_nonempty (X := X) hX hYne
  have hfix : RELAT_1.restrict (oContMapsPost X Z Y f) (oContMaps X Y).carrier =
      RELAT_1.id (oContMaps X Y).carrier := by
    have hdomF := FUNCT_2.functionOf_dom_eq hF hCY
    apply FUNCT_1.th2 (FUNCT_1.restrict_isFunction hF.1.1) (FUNCT_1.id_isFunction _)
    · apply TARSKI.th1; intro g
      rw [RELAT_1.th57, (RELAT_1.th45 (X := (oContMaps X Y).carrier)).1, hdomF]
      exact ⟨fun h => h.1, fun h => ⟨h, hCS.1 g h⟩⟩
    · intro g hg
      obtain ⟨hgY, _⟩ := RELAT_1.th57.mp hg
      rw [FUNCT_1.th49 hF.1.1.2 hgY, FUNCT_1.th18 hgY, def2 (hCS.1 g hgY)]
      have hg1 := ((th2 hYne).mp hgY).1
      have hcomp := post_mem (X := X) hZne hYne ((th2 hYne).mpr ⟨hf, hfc⟩) (hCS.1 g hgY)
      apply FUNCT_2.th63 ((th2 hYne).mp hcomp).1 hg1
      intro x hx
      rw [comp_apply hZne ((th2 hZne).mp (hCS.1 g hgY)).1 hf.1.1 hx]
      exact hret _ (FUNCT_2.th5 hg1 hYne hx)
  refine ⟨hF, th13 hX hZ0 hZmc hY0 hYmc hf hfc, hfix, hCS, hCF, ?_⟩
  intro D hD hdir hDne _
  have hdirZ : WAYBEL_0.isDirected (oContMaps X Z) D := by
    intro a b _ _ ha hb
    obtain ⟨c, hc, hcD, hac, hbc⟩ := hdir a b (hD a ha) (hD b hb) ha hb
    exact ⟨c, hCS.1 c hc, hcD, YELLOW_0.th59 hCS hac, YELLOW_0.th59 hCS hbc⟩
  have hDZ : D ⊆ (oContMaps X Z).carrier := fun a ha => hCS.1 a (hD a ha)
  obtain ⟨hex, hp⟩ := directed_sup_pointwise hX hZ0 hZmc hDZ hDne hdirZ
  let s := YELLOW_0.sup D (oContMaps X Z)
  have hs : s ∈ (oContMaps X Z).carrier := (YELLOW_0.def9 hex).1
  have hs1 := ((th2 hZne).mp hs).1
  have hfs := post_mem (X := X) hZne hYne ((th2 hYne).mpr ⟨hf, hfc⟩) hs
  have heq : RELAT_1.comp s f = s := by
    apply FUNCT_2.th63 (widen hYne ((th2 hYne).mp hfs).1 hsub.1) hs1
    intro x hx
    rw [comp_apply hZne hs1 hf.1.1 hx, hp x hx]
    have hpiY : CARD_3.pi D x ⊆ Y.carrier := def_pi_redef hYne hx hD
    have hdirZ' := pi_directed hZne hDZ hdirZ hx
    have hr := retract_sup hZ0 hZmc hYne hsub hf hfc hret hpiY
      (reg_pi_nonempty hZne x hDZ hDne) hdirZ'
    exact hret _ hr.2
  change s ∈ (oContMaps X Y).carrier
  rw [← heq]
  exact hfs

theorem th19 {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hret : BORSUK_1.isRetractOf Y Z) :
    YELLOW16.isRetractOf (oContMaps X Y) (oContMaps X Z) := by
  obtain ⟨f, hf, hfc, hr⟩ := hret
  exact ⟨_, th18 hX hZ0 hZmc hYne hsub hf hfc hr⟩

theorem th20 {X Y Z : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hhom : TOPS_2.isHomeomorphism Y Z f) :
    WAYBEL_0.isIsomorphic (oContMaps X Y) (oContMaps X Z) (oContMapsPost X Y Z f) := by
  let g := FUNCT_1.inv f
  have hghom : TOPS_2.isHomeomorphism Z Y g := TOPS_2.th56 hhom
  have hf := hhom.1
  have hg := hghom.1
  have hCY := reg_oContMaps_nonempty (X := X) hX hYne
  have hCZ := reg_oContMaps_nonempty (X := X) hX hZne
  have hF := oContMapsPost_isFunctionOf (X := X) hYne hZne hf hhom.2.2.2.2.1
  have hG := oContMapsPost_isFunctionOf (X := X) hZne hYne hg hghom.2.2.2.2.1
  apply (YELLOW16.th15 hCY hCZ hF).mpr
  refine ⟨th8 hYne hZne hf hhom.2.2.2.2.1, oContMapsPost X Z Y g, hG,
    th8 hZne hYne hg hghom.2.2.2.2.1, ?_, ?_⟩
  · have hid : FUNCT_2.isFunctionOf (RELAT_1.id (oContMaps X Z).carrier)
        (oContMaps X Z).carrier (oContMaps X Z).carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.id_isFunction _) (RELAT_1.th45).1
        (by rw [(RELAT_1.th45).2] <;> exact fun _ h => h)
    apply FUNCT_2.th63 (comp_isFunctionOf hCY hCZ hG hF) hid
    intro a ha
    rw [comp_apply hCY hG hF.1.1 ha, FUNCT_1.th18 ha, def2 ha]
    have hag := post_mem (X := X) hZne hYne ((th2 hYne).mpr ⟨hg, hghom.2.2.2.2.1⟩) ha
    rw [def2 hag]
    have hagf := post_mem (X := X) hYne hZne ((th2 hZne).mpr ⟨hf, hhom.2.2.2.2.1⟩) hag
    apply FUNCT_2.th63 ((th2 hZne).mp hagf).1 ((th2 hZne).mp ha).1
    intro x hx
    rw [comp_apply hYne ((th2 hYne).mp hag).1 hf.1.1 hx,
      comp_apply hZne ((th2 hZne).mp ha).1 hg.1.1 hx]
    exact (FUNCT_1.th35 hf.1.1 hhom.2.2.2.1
      (hhom.2.2.1.symm ▸ FUNCT_2.th5 ((th2 hZne).mp ha).1 hZne hx)).1
  · have hid : FUNCT_2.isFunctionOf (RELAT_1.id (oContMaps X Y).carrier)
        (oContMaps X Y).carrier (oContMaps X Y).carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.id_isFunction _) (RELAT_1.th45).1
        (by rw [(RELAT_1.th45).2] <;> exact fun _ h => h)
    apply FUNCT_2.th63 (comp_isFunctionOf hCZ hCY hF hG) hid
    intro a ha
    rw [comp_apply hCZ hF hG.1.1 ha, FUNCT_1.th18 ha, def2 ha]
    have haf := post_mem (X := X) hYne hZne ((th2 hZne).mpr ⟨hf, hhom.2.2.2.2.1⟩) ha
    rw [def2 haf]
    have hafg := post_mem (X := X) hZne hYne ((th2 hYne).mpr ⟨hg, hghom.2.2.2.2.1⟩) haf
    apply FUNCT_2.th63 ((th2 hYne).mp hafg).1 ((th2 hYne).mp ha).1
    intro x hx
    rw [comp_apply hZne ((th2 hZne).mp haf).1 hg.1.1 hx,
      comp_apply hYne ((th2 hYne).mp ha).1 hf.1.1 hx]
    exact (FUNCT_1.th34 hf.1.1 hhom.2.2.2.1
      (hhom.2.1.symm ▸ FUNCT_2.th5 ((th2 hYne).mp ha).1 hYne hx)).1

theorem th21 {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hhom : T_0TOPSP.areHomeomorphic Y Z) :
    WAYBEL_1.areIsomorphic (oContMaps X Y) (oContMaps X Z) := by
  obtain ⟨f, hf⟩ := hhom
  exact ⟨_, oContMapsPost_isFunctionOf hYne hZne hf.1 hf.2.2.2.2.1, th20 hX hYne hZne hf⟩

theorem complete_isLATTICE {L : ORDERS_2.RelStr.{u}}
    (hne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L)
    (hC : LATTICE3.isCompletePoset L) : WAYBEL_0.isLATTICE L := by
  have hne' : ¬ STRUCT_0.isEmpty L.toOneSorted := hne
  exact ⟨(YELLOW_0.th21 hne' hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hC hP.2.2 (TARSKI.upair a b)).2,
    (YELLOW_0.th20 hne' hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hC hP.2.2 (TARSKI.upair a b)).1, hP⟩

theorem th22 {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace Y Z)
    (hret : BORSUK_1.isRetractOf Y Z)
    (hC : LATTICE3.isCompletePoset (oContMaps X Z))
    (hcont : WAYBEL_3.isContinuous (oContMaps X Z)) :
    LATTICE3.isCompletePoset (oContMaps X Y) ∧ WAYBEL_3.isContinuous (oContMaps X Y) := by
  have hr := th19 hX hZ0 hZmc hYne hsub hret
  have hP := oContMaps_poset (X := X) hZ0.1 hZ0.2.2
  have hCZ := reg_oContMaps_nonempty (X := X) hX hZ0.1
  have hCY := reg_oContMaps_nonempty (X := X) hX hYne
  exact ⟨YELLOW16.th21 hCZ hCY hP hC hr,
    YELLOW16.th22 hCZ hCY (complete_isLATTICE hCZ hP hC) hC hcont hr⟩

theorem th23 {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hY0 : T_0TOPSP.isT0TopSpace Y)
    (hZ0 : T_0TOPSP.isT0TopSpace Z) (hZmc : WAYBEL25.isMonotoneConvergence Z)
    (hret : WAYBEL18.isRetractOf Y Z)
    (hC : LATTICE3.isCompletePoset (oContMaps X Z))
    (hcont : WAYBEL_3.isContinuous (oContMaps X Z)) :
    LATTICE3.isCompletePoset (oContMaps X Y) ∧ WAYBEL_3.isContinuous (oContMaps X Y) := by
  obtain ⟨S, hSne, hsub, hSr, hhom⟩ := (YELLOW16.th57 hY0.1 hZ0.1).mp hret
  obtain ⟨hSC, hScont⟩ := th22 hX hZ0 hZmc hSne hsub hSr hC hcont
  have hiso := th21 hX hSne hY0.1 hhom
  have hCS := reg_oContMaps_nonempty (X := X) hX hSne
  have hCY := reg_oContMaps_nonempty (X := X) hX hY0.1
  exact ⟨WAYBEL20.th18 hCS hCY hiso hSC,
    WAYBEL15.th9 hCS hCY (oContMaps_poset hSne (TSP_1.th14 hsub hSne hZ0.2.2))
      (oContMaps_poset hY0.1 hY0.2.2) hiso hScont⟩

private theorem const_isContinuous {S T : PRE_TOPC.TopStruct.{u}}
    (hSTop : PRE_TOPC.isTopSpace S) (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {t0 : TarskiSet.{u}} (ht0 : t0 ∈ T.carrier) :
    PRE_TOPC.isContinuous S T (FUNCOP_1.mapsTo S.carrier t0) := by
  have hf : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo S.carrier t0) S.carrier T.carrier :=
    FUNCOP_1.th45 S.carrier T.carrier t0 ht0
  have hfdom : RELAT_1.dom (FUNCOP_1.mapsTo S.carrier t0) = S.carrier := (FUNCOP_1.th13 S.carrier t0).1
  intro P _ _
  by_cases htP : t0 ∈ P
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = S.carrier := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨_, hxy, _⟩; exact hfdom ▸ ((FUNCT_1.th1 hf.1.1.2).mp hxy).1
      · intro hx
        exact ⟨t0, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, (FUNCOP_1.th7 hx).symm⟩, htP⟩
    rw [hinv]
    change (S.carrier \ S.carrier) ∈ S.topology
    have h0 : S.carrier \ S.carrier = (∅ : TarskiSet.{u}) := XBOOLE_1.th37.mpr (fun _ h => h)
    rw [h0]
    exact PRE_TOPC.th1 hSTop
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨y, hxy, hyP⟩
        have ⟨hx, hy⟩ := (FUNCT_1.th1 hf.1.1.2).mp hxy
        have hyt0 : y = t0 := hy.trans (FUNCOP_1.th7 (hfdom ▸ hx))
        exact False.elim (htP (hyt0 ▸ hyP))
      · intro hx; exact False.elim (not_mem_empty x hx)
    rw [hinv]
    change (S.carrier \ (∅ : TarskiSet.{u})) ∈ S.topology
    have h0 : S.carrier \ (∅ : TarskiSet.{u}) = S.carrier := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun hz => ⟨hz, not_mem_empty z⟩⟩
    rw [h0]
    exact hSTop.1

private theorem const_mem {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {y : TarskiSet.{u}} (hy : y ∈ Y.carrier) :
    FUNCOP_1.mapsTo X.carrier y ∈ (oContMaps X Y).carrier :=
  (th2 (mem_ne hy)).mpr ⟨FUNCOP_1.th45 _ _ _ hy, const_isContinuous hX (mem_ne hy) hy⟩

private theorem point_mem {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (h : PRE_TOPC.isPoint x T.toOneSorted) (hT : T.carrier ≠ (∅ : TarskiSet.{u})) :
    x ∈ T.carrier := by
  rcases h with ⟨h0, _⟩ | ⟨_, hx⟩
  · obtain ⟨y, hy⟩ := XBOOLE_0.th7 hT
    exact False.elim ((XBOOLE_0.empty_iff y).mp (by
      have : T.carrier = (∅ : TarskiSet.{u}) := TARSKI.th1 fun z =>
        ⟨fun hz => False.elim (((XBOOLE_0.def1 _).mp h0) ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩
      rwa [this] at hy))
  · exact hx

private theorem point_of_mem {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ T.carrier) : PRE_TOPC.isPoint x T.toOneSorted :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

theorem th24 {Y : PRE_TOPC.TopStruct.{u}} (hY0 : T_0TOPSP.isT0TopSpace Y)
    (hT1 : ¬ PRE_TOPC.isT1 Y) :
    WAYBEL18.isRetractOf WAYBEL18.Sierpinski_Space.{u} Y := by
  have hYne := hY0.1
  have hex : ∃ p q, p ∈ Y.carrier ∧ q ∈ Y.carrier ∧ p ≠ q ∧
      ∀ G, G ⊆ Y.carrier → PRE_TOPC.isOpen Y G → p ∈ G → q ∈ G := by
    apply Classical.byContradiction
    intro hn
    apply hT1
    intro p q hp hq hpq
    have hp' := point_mem hp hYne
    have hq' := point_mem hq hYne
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨p, q, hp', hq', hpq, ?_⟩
    intro G hG hGo hpG
    apply Classical.byContradiction
    intro hqG
    exact hno ⟨G, hG, hGo, hpG, (XBOOLE_0.def5 _ _ _).mpr ⟨hq', hqG⟩⟩
  obtain ⟨p, q, hp, hq, hpq, hsep⟩ := hex
  have hV : ∃ V, V ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y V ∧ q ∈ V ∧ p ∉ V := by
    apply Classical.byContradiction
    intro hn
    apply hpq
    apply hY0.2.2 p q (point_of_mem hp) (point_of_mem hq)
    intro G hG hGo
    refine ⟨hsep G hG hGo, ?_⟩
    intro hqG
    apply Classical.byContradiction
    intro hpG
    exact hn ⟨G, hG, hGo, hqG, hpG⟩
  obtain ⟨V, hVY, hVo, hqV, hpV⟩ := hV
  have hi := YELLOW16.th47 hq hp hsep
  have hc := YELLOW16.th46 hY0.2.1 hVY hVo
  apply (WAYBEL25.def1_redef WAYBEL18.Sierpinski_Space_nonempty hYne).mpr
  exact ⟨_, _, hi.1, hi.2, hc.1, hc.2, YELLOW16.th48 hq hp hqV hpV⟩

theorem th25 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hY0 : T_0TOPSP.isT0TopSpace Y) (htriv : ¬ STRUCT_0.isTrivial Y.toOneSorted)
    (hsup : LATTICE3.withSuprema (oContMaps X Y)) :
    ¬ PRE_TOPC.isT1 Y := by
  have hYne := hY0.1
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ Y.carrier ∧ b ∈ Y.carrier ∧ a ≠ b := by
    apply Classical.byContradiction
    intro hn
    apply htriv
    intro a b ha hb
    apply Classical.byContradiction
    intro hab
    exact hn ⟨a, b, ha, hb, hab⟩
  obtain ⟨i, hi⟩ := XBOOLE_0.th7 hXne
  have hf := const_mem hX ha
  have hg := const_mem hX hb
  obtain ⟨h, hh, hfh, hgh, _⟩ := hsup.2 _ _ hf hg
  have hhi := FUNCT_2.th5 ((th2 hYne).mp hh).1 hYne hi
  have hah : ORDERS_2.le (WAYBEL25.Omega Y).toRelStr a (FUNCT_1.apply h i) := by
    have := (le_iff hYne hf hh).mp hfh i hi
    rwa [FUNCOP_1.th7 hi] at this
  have hbh : ORDERS_2.le (WAYBEL25.Omega Y).toRelStr b (FUNCT_1.apply h i) := by
    have := (le_iff hYne hg hh).mp hgh i hi
    rwa [FUNCOP_1.th7 hi] at this
  have hstrict : ∃ p q, p ∈ Y.carrier ∧ q ∈ Y.carrier ∧ p ≠ q ∧
      ORDERS_2.le (WAYBEL25.Omega Y).toRelStr p q := by
    by_cases he : a = FUNCT_1.apply h i
    · exact ⟨b, _, hb, hhi, fun hbe => hab (he.trans hbe.symm), hbh⟩
    · exact ⟨a, _, ha, hhi, he, hah⟩
  obtain ⟨p, q, hp, hq, hpq, hpqle⟩ := hstrict
  intro hT1
  obtain ⟨G, hG, hGo, hpG, hqG⟩ := hT1 p q (point_of_mem hp) (point_of_mem hq) hpq
  have hqG' : q ∈ G := WAYBEL25.th23 hG hGo p q hp hq hpG hpqle
  have : q ∈ Y.carrier \ G := hqG
  exact ((XBOOLE_0.def5 _ _ _).mp this).2 hqG'

/-- The Scott topology on a relational structure. -/
noncomputable def scottAug (L : ORDERS_2.RelStr.{u}) : WAYBEL_9.TopRelStr.{u} where
  carrier := L.carrier
  topology := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun U => WAYBEL11.isInaccessible L U ∧ WAYBEL_0.isUpper L U)
  topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
  InternalRel := L.InternalRel
  internalRel_rel := L.internalRel_rel

theorem scottAug_isScott (L : ORDERS_2.RelStr.{u}) : WAYBEL11.isScott (scottAug L) := fun U hU => by
  change U ∈ AXIOMS.sep (ZFMISC_1.bool L.carrier) _ ↔ _
  rw [AXIOMS.sep_iff]
  exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩

theorem injective_monotoneConvergence {T : PRE_TOPC.TopStruct.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T) :
    WAYBEL25.isMonotoneConvergence T := by
  obtain ⟨hL, hC, _⟩ := WAYBEL25.th20 hT0 hTinj
  have hS := WAYBEL25.th37 hT0 hTinj (S := scottAug (WAYBEL25.Omega T).toRelStr) rfl
    (scottAug_isScott _)
  rw [← hS]
  exact WAYBEL25.th29 hL.2.2 hC (scottAug_isScott _)

private theorem sierpinski_T0TopSpace : T_0TOPSP.isT0TopSpace WAYBEL18.Sierpinski_Space.{u} :=
  ⟨WAYBEL18.Sierpinski_Space_nonempty, WAYBEL18.Sierpinski_Space_isTopSpace,
    WAYBEL18.Sierpinski_Space_isT0⟩

private theorem sierpinski_nontrivial :
    ¬ STRUCT_0.isTrivial (WAYBEL18.Sierpinski_Space.{u}).toOneSorted := by
  intro h
  have h0 : WAYBEL18.zero0.{u} ∈ (WAYBEL18.Sierpinski_Space.{u}).carrier :=
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1 : WAYBEL18.one1.{u} ∈ (WAYBEL18.Sierpinski_Space.{u}).carrier :=
    (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have he := h _ _ h0 h1
  have hm : (∅ : TarskiSet.{u}) ∈ WAYBEL18.one1.{u} := (TARSKI.def1 _ _).mpr rfl
  rw [← he] at hm
  exact not_mem_empty _ hm

theorem reg_Sierpinski_nontrivial_monotoneConvergence :
    ¬ STRUCT_0.isTrivial (WAYBEL18.Sierpinski_Space.{u}).toOneSorted ∧
      WAYBEL25.isMonotoneConvergence WAYBEL18.Sierpinski_Space.{u} :=
  ⟨sierpinski_nontrivial,
    injective_monotoneConvergence sierpinski_T0TopSpace WAYBEL18.Sierpinski_Space_isInjective⟩

theorem reg_exists_injective_monotoneConvergence :
    ∃ T : PRE_TOPC.TopStruct.{u}, T_0TOPSP.isT0TopSpace T ∧ WAYBEL18.isInjective T ∧
      WAYBEL25.isMonotoneConvergence T ∧ ¬ STRUCT_0.isTrivial T.toOneSorted :=
  ⟨WAYBEL18.Sierpinski_Space.{u}, sierpinski_T0TopSpace, WAYBEL18.Sierpinski_Space_isInjective,
    reg_Sierpinski_nontrivial_monotoneConvergence.2, sierpinski_nontrivial⟩

theorem th26 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : WAYBEL25.isMonotoneConvergence Y)
    (htriv : ¬ STRUCT_0.isTrivial Y.toOneSorted)
    (hC : LATTICE3.isCompletePoset (oContMaps X Y))
    (hcont : WAYBEL_3.isContinuous (oContMaps X Y)) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset X.topology) := by
  have hCne := reg_oContMaps_nonempty (X := X) hX hY0.1
  have hL := complete_isLATTICE hCne (oContMaps_poset hY0.1 hY0.2.2) hC
  have hret := th24 hY0 (th25 hX hXne hY0 htriv hL.2.1)
  have hS := th23 hX sierpinski_T0TopSpace hY0 hYmc hret hC hcont
  have hSne := reg_oContMaps_nonempty (X := X) hX WAYBEL18.Sierpinski_Space_nonempty
  have hTne : (YELLOW_1.InclPoset X.topology).carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hX.1
  have hiso := WAYBEL_1.th6 hTne hSne (th6 hX)
  exact WAYBEL15.th9 hSne hTne
    (oContMaps_poset WAYBEL18.Sierpinski_Space_nonempty WAYBEL18.Sierpinski_Space_isT0)
    (YELLOW_1.InclPoset_poset _) hiso hS.2

theorem th27 {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hx : x ∈ X.carrier)
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : WAYBEL25.isMonotoneConvergence Y) :
    ∃ F, FUNCT_2.isFunctionOf F (oContMaps X Y).carrier (oContMaps X Y).carrier ∧
      WAYBEL_0.isDirectedSupsPreserving (oContMaps X Y) (oContMaps X Y) F ∧
      WAYBEL_1.isProjection (oContMaps X Y) F ∧
      (∀ f, FUNCT_2.isFunctionOf f X.carrier Y.carrier → PRE_TOPC.isContinuous X Y f →
        FUNCT_1.apply F f = FUNCOP_1.mapsTo X.carrier (FUNCT_1.apply f x)) ∧
      ∃ h, FUNCT_2.isFunctionOf h X.carrier X.carrier ∧ PRE_TOPC.isContinuous X X h ∧
        h = FUNCOP_1.mapsTo X.carrier x ∧ F = oContMapsPre Y X X h := by
  have hXne : X.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hx
  let h := FUNCOP_1.mapsTo X.carrier x
  have hh : FUNCT_2.isFunctionOf h X.carrier X.carrier := FUNCOP_1.th45 _ _ _ hx
  have hhc : PRE_TOPC.isContinuous X X h := const_isContinuous hX hXne hx
  have hid : QUANTAL1.isIdempotent h := by
    apply FUNCT_2.th63 (comp_isFunctionOf hXne hXne hh hh) hh
    intro z hz
    rw [comp_apply hXne hh hh.1.1 hz]
    exact (FUNCOP_1.th7 (FUNCT_2.th5 hh hXne hz)).trans (FUNCOP_1.th7 hz).symm
  let F := oContMapsPre Y X X h
  refine ⟨F, oContMapsPre_isFunctionOf hY0.1 hXne hh hhc,
    th15 hX hX hXne hY0 hYmc hh hhc,
    ⟨th11 hX hY0.1 hXne hh hhc hid, th10 hY0.1 hXne hh hhc⟩, ?_, h, hh, hhc, rfl, rfl⟩
  intro f hf hfc
  have hfm := (th2 hY0.1).mpr ⟨hf, hfc⟩
  rw [show F = oContMapsPre Y X X h from rfl, def3 hfm]
  have hfx := FUNCT_2.th5 hf hY0.1 hx
  apply FUNCT_2.th63 (comp_isFunctionOf hXne hY0.1 hh hf) (FUNCOP_1.th45 _ _ _ hfx)
  intro z hz
  rw [comp_apply hXne hh hf.1.1 hz, FUNCOP_1.th7 hz, FUNCOP_1.th7 hz]

theorem th28 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : WAYBEL25.isMonotoneConvergence Y)
    (hC : LATTICE3.isCompletePoset (oContMaps X Y))
    (hcont : WAYBEL_3.isContinuous (oContMaps X Y)) :
    LATTICE3.isCompletePoset (WAYBEL25.Omega Y).toRelStr ∧
      WAYBEL_3.isContinuous (WAYBEL25.Omega Y).toRelStr := by
  have hYne := hY0.1
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
  obtain ⟨F, hF, hFd, hFp, hFa, _⟩ := th27 hX hx hY0 hYmc
  let L := oContMaps X Y
  let R := YELLOW_2.Image L F
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := reg_oContMaps_nonempty hX hYne
  obtain ⟨hRL, hRC, hRcont⟩ := WAYBEL15.th15 hLne
    (complete_isLATTICE hLne (oContMaps_poset hYne hY0.2.2) hC) hC hcont hF hFp hFd
  have hRcar : ∀ a, a ∈ R.carrier ↔ ∃ y, y ∈ Y.carrier ∧ a = FUNCOP_1.mapsTo X.carrier y := by
    intro a
    change a ∈ RELAT_1.rng F ↔ _
    rw [FUNCT_1.def3 hF.1.1.2]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hfL : f ∈ L.carrier := (FUNCT_2.functionOf_dom_eq hF hLne) ▸ hf
      obtain ⟨hf1, hf2⟩ := (th2 hYne).mp hfL
      exact ⟨_, FUNCT_2.th5 hf1 hYne hx, hFa f hf1 hf2⟩
    · rintro ⟨y, hy, rfl⟩
      have hc := const_mem hX hy
      refine ⟨_, (FUNCT_2.functionOf_dom_eq hF hLne).symm ▸ hc, ?_⟩
      obtain ⟨hc1, hc2⟩ := (th2 hYne).mp hc
      rw [hFa _ hc1 hc2, FUNCOP_1.th7 hx]
  have hRL' : R.carrier ⊆ L.carrier := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := (hRcar a).mp ha
    exact const_mem hX hy
  have hP := WAYBEL24.def3 (S := X) (T := WAYBEL25.Omega Y) hYne
  have hRfull : YELLOW_0.isFull (YELLOW_1.powerRelStr X.carrier (WAYBEL25.Omega Y).toRelStr) R := by
    change WELLORD1.restrict2 L.InternalRel R.carrier = _
    have hLf : L.InternalRel = WELLORD1.restrict2
        (YELLOW_1.powerRelStr X.carrier (WAYBEL25.Omega Y).toRelStr).InternalRel L.carrier := hP.2.1
    rw [hLf]
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ p).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
      exact (WELLORD1.restrict2_iff _ _ _ _).mpr
        ⟨((WELLORD1.restrict2_iff _ _ _ _).mp hp1).1, ha, hb⟩
    · intro hp
      obtain ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ p).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
      exact (WELLORD1.restrict2_iff _ _ _ _).mpr
        ⟨(WELLORD1.restrict2_iff _ _ _ _).mpr ⟨hp1, hRL' a ha, hRL' b hb⟩, ha, hb⟩
  have hRsub : YELLOW_0.isSubRelStr
      (YELLOW_1.powerRelStr X.carrier (WAYBEL25.Omega Y).toRelStr) R := by
    refine ⟨fun a ha => hP.1.1 a (hRL' a ha), ?_⟩
    intro p hp
    have hp' : p ∈ WELLORD1.restrict2
        (YELLOW_1.powerRelStr X.carrier (WAYBEL25.Omega Y).toRelStr).InternalRel R.carrier :=
      hRfull ▸ hp
    exact ((XBOOLE_0.def4 _ _ p).mp hp').1
  have hiso := YELLOW16.th50 hXne hYne hRsub hRfull hRcar
  have hRne : R.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hYne
    exact mem_ne ((hRcar _).mpr ⟨y, hy, rfl⟩)
  have hsym := WAYBEL_1.th6 (L1 := (WAYBEL25.Omega Y).toRelStr) (L2 := R) hYne hRne hiso
  exact ⟨WAYBEL20.th18 hRne hYne hsym hRC,
    WAYBEL15.th9 hRne hYne hRL.2.2
      ⟨WAYBEL25.reg_Omega_reflexive Y, WAYBEL25.reg_Omega_transitive Y,
        WAYBEL25.reg_Omega_antisymmetric hY0.2.2⟩ hsym hRcont⟩

private theorem mem_funcs {A B f : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) : f ∈ FUNCT_2.Funcs A B := by
  apply (FUNCT_2.def2 A B f).mpr
  refine ⟨f, hf.1.1, rfl, FUNCT_2.functionOf_dom_eq hf hB, ?_⟩
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ _).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem funcs_mem {A B f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A B) :
    FUNCT_2.isFunctionOf f A B := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 A B f).mp hf
  exact FUNCT_2.functionOf_of hg hd hr

private theorem const_ms (M z : TarskiSet.{u}) :
    PBOOLE.isManySortedSet M (FUNCOP_1.mapsTo M z) :=
  ⟨FUNCOP_1.mapsTo_isFunction M z, (FUNCOP_1.th13 M z).1⟩

private theorem const_top_yielding (M : TarskiSet.{u}) (Y : PRE_TOPC.TopStruct.{u}) :
    WAYBEL18.isTopStructYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction M _).2).mp hx
  rw [(FUNCOP_1.th13 M _).1] at hi
  exact ⟨Y, FUNCOP_1.th7 hi⟩

private theorem const_top_nonempty (M : TarskiSet.{u}) {Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)) := by
  intro x hx T hT
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction M _).2).mp hx
  rw [(FUNCOP_1.th13 M _).1] at hi
  rw [FUNCOP_1.th7 hi] at hT
  rw [← WAYBEL18.encodeTopStruct_inj hT]
  exact hYne

private theorem const_topAt {M i : TarskiSet.{u}} (Y : PRE_TOPC.TopStruct.{u}) (hi : i ∈ M) :
    WAYBEL18.topAt (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)) i = Y :=
  WAYBEL18.topAt_encode (const_ms M _) (const_top_yielding M Y) hi (FUNCOP_1.th7 hi)

/-- WAYBEL26:30 — carriers of a constant family of encoded structures. -/
theorem th30 (S : STRUCT_0.OneSorted.{u}) (tag M : TarskiSet.{u}) :
    PRALG_1.Carrier M (FUNCOP_1.mapsTo M (TARSKI.pair S.carrier tag)) =
      FUNCOP_1.mapsTo M S.carrier := by
  have h1 : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo M (TARSKI.pair S.carrier tag)) := by
    intro x hx
    have hxM : x ∈ M := (FUNCOP_1.th13 M _).1 ▸ hx
    exact ⟨S, tag, FUNCOP_1.th7 hxM⟩
  have hd := PRALG_1.def13 (const_ms M _) h1
  apply FUNCT_1.th2 hd.1.1 (FUNCOP_1.mapsTo_isFunction M _)
    (hd.1.2.trans (FUNCOP_1.th13 M _).1.symm)
  intro i hi
  have hiM : i ∈ M := hd.1.2 ▸ hi
  obtain ⟨R, t, hR, hC⟩ := hd.2 i hiM
  rw [FUNCOP_1.th7 hiM] at hR
  rw [hC, FUNCOP_1.th7 hiM]
  exact (XTUPLE_0.th1 hR).1.symm

theorem th29 {X I J f i : TarskiSet.{u}}
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hTop : WAYBEL18.isTopStructYielding J)
    (hne : WAYBEL18.isNonEmptyTopYielding J)
    (hf : FUNCT_2.isFunctionOf f X (TOP_prod I J).carrier) (hi : i ∈ I) :
    FUNCT_1.apply (FUNCT_6.commute f) i = RELAT_1.comp f (WAYBEL18.projTop I J i) := by
  let P := TOP_prod I J
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL18.productTop_nonempty hJ hTop hne
  let C := TARSKI.union (RELAT_1.rng (PRALG_1.Carrier I J))
  have hC : ∀ j, j ∈ I → (WAYBEL18.topAt J j).carrier ⊆ C := by
    intro j hj y hy
    apply (TARSKI.def4 _ _).mpr
    refine ⟨(WAYBEL18.topAt J j).carrier, hy, ?_⟩
    have hc := WAYBEL18.Carrier_isManySortedSet hJ hTop
    apply (FUNCT_1.def3 hc.1.2).mpr
    exact ⟨j, hc.2.symm ▸ hj, (WAYBEL18.Carrier_apply_topAt hJ hTop hj).symm⟩
  have hPC : ∀ g, g ∈ P.carrier → g ∈ FUNCT_2.Funcs I C := by
    intro g hg
    obtain ⟨hgf, hgd⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hg
    apply (FUNCT_2.def2 I C g).mpr
    refine ⟨g, hgf, rfl, hgd, ?_⟩
    intro y hy
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hgf.2).mp hy
    have hjI : j ∈ I := hgd ▸ hj
    exact hC j hjI _ (WAYBEL18.elem_apply_mem hJ hTop hg hjI)
  have hfC : f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs I C) := by
    obtain ⟨p, hp⟩ := XBOOLE_0.th7 hPne
    exact mem_funcs (mem_ne (hPC p hp)) (widen hPne hf hPC)
  have hcf := FUNCT_6.th55 hXne hIne hfC
  have hTi := WAYBEL18.topAt_nonempty hJ hTop hne hi
  have hproj := WAYBEL18.projTop_isFunctionOf hJ hTop hi
  have hcomp := comp_isFunctionOf hPne hTi hf hproj
  have hci : FUNCT_1.apply (FUNCT_6.commute f) i ∈ FUNCT_2.Funcs X C := by
    obtain ⟨g, hg, hgeq, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp hcf
    rw [hgeq]
    exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨i, hd.symm ▸ hi, rfl⟩)
  obtain ⟨g, hg, hgeq, hd, _⟩ := (FUNCT_2.def2 _ _ _).mp hci
  rw [hgeq]
  apply FUNCT_1.th2 hg hcomp.1.1 (hd.trans (FUNCT_2.functionOf_dom_eq hcomp hTi).symm)
  intro x hx
  have hxX : x ∈ X := hd ▸ hx
  have he := FUNCT_6.th56 hXne hIne hfC hxX hi rfl hgeq
  rw [he.1, comp_apply hPne hf hproj.1.1 hxX]
  have hfx : FUNCT_1.apply f x ∈ P.carrier := FUNCT_2.th5 hf hPne hxX
  exact ((CARD_3.def16 (PRALG_1.Carrier I J) i).2 _
    ((CARD_3.def16 (PRALG_1.Carrier I J) i).1.symm ▸ hfx)).symm

private theorem funcs_apply {A B f x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A B) (hx : x ∈ A) : FUNCT_1.apply f x ∈ B := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp hf
  exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hd.symm ▸ hx, rfl⟩)

private theorem const_prod_iff {M C g : TarskiSet.{u}} :
    g ∈ CARD_3.product (FUNCOP_1.mapsTo M C) ↔ g ∈ FUNCT_2.Funcs M C := by
  constructor
  · intro hg
    obtain ⟨f, hf, hgf, hd, ha⟩ := (CARD_3.def5 (FUNCOP_1.mapsTo_isFunction M C) g).mp hg
    subst g
    have hdM : RELAT_1.dom f = M := hd.trans (FUNCOP_1.th13 M C).1
    apply (FUNCT_2.def2 M C f).mpr
    refine ⟨f, hf, rfl, hdM, ?_⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hiM : i ∈ M := hdM ▸ hi
    have := ha i ((FUNCOP_1.th13 M C).1.symm ▸ hiM)
    rwa [FUNCOP_1.th7 hiM] at this
  · intro hg
    obtain ⟨f, hf, hgf, hd, hr⟩ := (FUNCT_2.def2 M C g).mp hg
    subst g
    apply (CARD_3.th9 (FUNCOP_1.mapsTo_isFunction M C) hf).mpr
    refine ⟨hd.trans (FUNCOP_1.th13 M C).1.symm, ?_⟩
    intro i hi
    have hiM : i ∈ M := (FUNCOP_1.th13 M C).1 ▸ hi
    rw [FUNCOP_1.th7 hiM]
    exact hr _ ((FUNCT_1.def3 hf.2).mpr ⟨i, hd.symm ▸ hiM, rfl⟩)

private theorem carrier_const (M A B : TarskiSet.{u}) :
    PRALG_1.Carrier M (FUNCOP_1.mapsTo M (TARSKI.pair A B)) = FUNCOP_1.mapsTo M A :=
  th30 ⟨A⟩ B M

private theorem top_const_iff {M g : TarskiSet.{u}} (Y : PRE_TOPC.TopStruct.{u}) :
    g ∈ (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier ↔
      g ∈ FUNCT_2.Funcs M Y.carrier := by
  change g ∈ CARD_3.product (PRALG_1.Carrier M
    (FUNCOP_1.mapsTo M (TARSKI.pair Y.carrier Y.topology))) ↔ _
  rw [carrier_const]
  exact const_prod_iff

private theorem pos_const_iff {M g : TarskiSet.{u}} (R : ORDERS_2.RelStr.{u}) :
    g ∈ (POS_prod M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr R))).carrier ↔
      g ∈ FUNCT_2.Funcs M R.carrier := by
  change g ∈ CARD_3.product (PRALG_1.Carrier M
    (FUNCOP_1.mapsTo M (TARSKI.pair R.carrier R.InternalRel))) ↔ _
  rw [carrier_const]
  exact const_prod_iff

private theorem pos_const_le {M f g : TarskiSet.{u}} (R : ORDERS_2.RelStr.{u})
    (hf : f ∈ FUNCT_2.Funcs M R.carrier) (hg : g ∈ FUNCT_2.Funcs M R.carrier) :
    ORDERS_2.le (POS_prod M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr R))) f g ↔
      ∀ i, i ∈ M → ORDERS_2.le R (FUNCT_1.apply f i) (FUNCT_1.apply g i) := by
  change ORDERS_2.le (YELLOW_1.product M _) f g ↔ _
  rw [YELLOW_1.def4 ((pos_const_iff R).mpr hf) ((pos_const_iff R).mpr hg)]
  constructor
  · rintro ⟨f', g', _, _, rfl, rfl, h⟩ i hi
    obtain ⟨R', hR, _, _, hl⟩ := h i hi
    rw [FUNCOP_1.th7 hi] at hR
    rwa [ORDERS_3.encodeRelStr_inj hR]
  · intro h
    obtain ⟨f', hf', hff, _, _⟩ := (FUNCT_2.def2 _ _ _).mp hf
    obtain ⟨g', hg', hgg, _, _⟩ := (FUNCT_2.def2 _ _ _).mp hg
    exact ⟨f', g', hf', hg', hff.symm, hgg.symm, fun i hi => by
      rw [← hff, ← hgg]
      exact ⟨R, FUNCOP_1.th7 hi, funcs_apply hf hi, funcs_apply hg hi, h i hi⟩⟩

private theorem top_const_nonempty {M : TarskiSet.{u}} {Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier ≠
      (∅ : TarskiSet.{u}) :=
  WAYBEL18.productTop_nonempty (const_ms M _) (const_top_yielding M Y)
    (const_top_nonempty M hYne)

private theorem funcs_nonempty {A B : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.Funcs A B ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
  exact mem_ne (mem_funcs hB (lam_isFunctionOf (A := A) (F := fun _ => b) (fun _ _ => hb)))

theorem th32 {X Y : PRE_TOPC.TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    (oContMaps X Y).carrier ⊆ FUNCT_2.Funcs X.carrier Y.carrier :=
  fun _ ha => mem_funcs hYne ((th2 hYne).mp ha).1

private theorem to_product_funcs {X Y : PRE_TOPC.TopStruct.{u}} {M f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier) :
    f ∈ FUNCT_2.Funcs X.carrier (FUNCT_2.Funcs M Y.carrier) :=
  mem_funcs (funcs_nonempty hYne)
    (widen (top_const_nonempty hYne) hf (fun _ hg => (top_const_iff Y).mp hg))

theorem th31 {X Y : PRE_TOPC.TopStruct.{u}} {M f : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hMne : M ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier)
    (hfc : PRE_TOPC.isContinuous X
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))) f) :
    FUNCT_2.isFunctionOf (FUNCT_6.commute f) M (oContMaps X Y).carrier := by
  have hJ := const_ms M (WAYBEL18.encodeTopStruct Y)
  have hT := const_top_yielding M Y
  have hn := const_top_nonempty M hYne
  have hPne := top_const_nonempty (M := M) hYne
  have hcf := FUNCT_6.th55 hXne hMne (to_product_funcs hYne hf)
  obtain ⟨g, hg, he, hd, _⟩ := (FUNCT_2.def2 _ _ _).mp hcf
  have hvals : ∀ i, i ∈ M → FUNCT_1.apply (FUNCT_6.commute f) i ∈ (oContMaps X Y).carrier := by
    intro i hi
    have hproj := WAYBEL18.projTop_isFunctionOf hJ hT hi
    have hpc := WAYBEL18.th5 hJ hT hn hi
    rw [const_topAt Y hi] at hproj hpc
    rw [th29 hXne hMne hJ hT hn hf hi]
    exact (th2 hYne).mpr ⟨comp_isFunctionOf hPne hYne hf hproj,
      comp_isContinuous hPne hYne hf hproj hfc hpc⟩
  rw [he]
  apply FUNCT_2.functionOf_of hg hd
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
  rw [← he]
  exact hvals i (hd ▸ hi)

theorem th33 {X Y : PRE_TOPC.TopStruct.{u}} {M f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hMne : M ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f M (oContMaps X Y).carrier) :
    FUNCT_2.isFunctionOf (FUNCT_6.commute f) X.carrier
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier ∧
    PRE_TOPC.isContinuous X
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))) (FUNCT_6.commute f) := by
  have hO := reg_oContMaps_nonempty hX hYne
  have hfF : f ∈ FUNCT_2.Funcs M (FUNCT_2.Funcs X.carrier Y.carrier) :=
    mem_funcs (funcs_nonempty hYne) (widen hO hf (th32 hYne))
  have hcf := FUNCT_6.th55 hMne hXne hfF
  have hPne := top_const_nonempty (M := M) hYne
  have hfun : FUNCT_2.isFunctionOf (FUNCT_6.commute f) X.carrier
      (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier := by
    obtain ⟨g, hg, he, hd, _⟩ := (FUNCT_2.def2 _ _ _).mp hcf
    rw [he]
    apply FUNCT_2.functionOf_of hg hd
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
    rw [← he]
    exact (top_const_iff Y).mpr (funcs_apply hcf (hd ▸ hx))
  refine ⟨hfun, ?_⟩
  have hJ := const_ms M (WAYBEL18.encodeTopStruct Y)
  have hT := const_top_yielding M Y
  have hn := const_top_nonempty M hYne
  apply (WAYBEL18.th6 hX hJ hT hn hfun).mpr
  intro i hi
  rw [← th29 hXne hMne hJ hT hn hfun hi, FUNCT_6.th57 hMne hXne hfF, const_topAt Y hi]
  exact ((th2 hYne).mp (FUNCT_2.th5 hf hO hi)).2

private theorem commute_isomorphism {X Y : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hY : PRE_TOPC.isTopSpace Y) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M ≠ (∅ : TarskiSet.{u})) :
    ∃ F, FUNCT_2.isFunctionOf F
        (oContMaps X (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)))).carrier
        (POS_prod M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr (oContMaps X Y)))).carrier ∧
      WAYBEL_0.isIsomorphic
        (oContMaps X (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))))
        (POS_prod M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr (oContMaps X Y)))) F ∧
      ∀ f, FUNCT_2.isFunctionOf f X.carrier
          (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier →
        PRE_TOPC.isContinuous X
          (TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))) f →
        FUNCT_1.apply F f = FUNCT_6.commute f := by
  let P := TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))
  let A := oContMaps X P
  let B := POS_prod M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr (oContMaps X Y)))
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := top_const_nonempty hYne
  have hO := reg_oContMaps_nonempty hX hYne
  have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := reg_oContMaps_nonempty hX hPne
  have hAF : ∀ f, f ∈ A.carrier → f ∈ FUNCT_2.Funcs X.carrier (FUNCT_2.Funcs M Y.carrier) :=
    fun f hf => to_product_funcs hYne ((th2 hPne).mp hf).1
  have hBF : ∀ g, g ∈ B.carrier ↔ g ∈ FUNCT_2.Funcs M (oContMaps X Y).carrier :=
    fun _ => pos_const_iff _
  have hBF' : ∀ g, g ∈ B.carrier → g ∈ FUNCT_2.Funcs M (FUNCT_2.Funcs X.carrier Y.carrier) :=
    fun g hg => mem_funcs (funcs_nonempty hYne) (widen hO (funcs_mem ((hBF g).mp hg)) (th32 hYne))
  have hmap : ∀ f, f ∈ A.carrier → FUNCT_6.commute f ∈ B.carrier := by
    intro f hf
    obtain ⟨h1, h2⟩ := (th2 hPne).mp hf
    exact (hBF _).mpr (mem_funcs hO (th31 hXne hYne hMne h1 h2))
  let F := lam A.carrier FUNCT_6.commute
  have hF : FUNCT_2.isFunctionOf F A.carrier B.carrier := lam_isFunctionOf hmap
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAne
    exact mem_ne (hmap a ha)
  have hrng : RELAT_1.rng F = B.carrier := by
    apply TARSKI.th1; intro g
    constructor
    · intro hg
      obtain ⟨x, hxg⟩ := (RELAT_1.rng_iff _ _).mp hg
      exact (ZFMISC_1.th87.mp (hF.1.2 _ hxg)).2
    · intro hg
      have hc := th33 hX hXne hYne hMne (funcs_mem ((hBF g).mp hg))
      have hmem : FUNCT_6.commute g ∈ A.carrier := (th2 hPne).mpr hc
      apply (FUNCT_1.def3 hF.1.1.2).mpr
      refine ⟨FUNCT_6.commute g, (FUNCT_2.functionOf_dom_eq hF hBne).symm ▸ hmem, ?_⟩
      rw [lam_apply hmem, FUNCT_6.th57 hMne hXne (hBF' g hg)]
  have hinj : FUNCT_1.isOneToOne F := by
    intro f g hf hg he
    have hd := FUNCT_2.functionOf_dom_eq hF hBne
    rw [hd] at hf hg
    rw [lam_apply hf, lam_apply hg] at he
    have := congrArg FUNCT_6.commute he
    rwa [FUNCT_6.th57 hXne hMne (hAF f hf), FUNCT_6.th57 hXne hMne (hAF g hg)] at this
  have hord : ∀ f g, f ∈ A.carrier → g ∈ A.carrier →
      (ORDERS_2.le A f g ↔ ORDERS_2.le B (FUNCT_1.apply F f) (FUNCT_1.apply F g)) := by
    intro f g hf hg
    rw [lam_apply hf, lam_apply hg, le_iff hPne hf hg,
      pos_const_le (oContMaps X Y) ((hBF _).mp (hmap f hf)) ((hBF _).mp (hmap g hg))]
    have hci : ∀ a, a ∈ A.carrier → ∀ i, i ∈ M →
        FUNCT_1.apply (FUNCT_6.commute a) i ∈ (oContMaps X Y).carrier :=
      fun a ha i hi => funcs_apply ((hBF _).mp (hmap a ha)) hi
    have heval : ∀ a, a ∈ A.carrier → ∀ x, x ∈ X.carrier → ∀ i, i ∈ M →
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute a) i) x =
          FUNCT_1.apply (FUNCT_1.apply a x) i :=
      fun a ha x hx i hi => (FUNCT_6.th56 hXne hMne (hAF a ha) hx hi rfl rfl).1
    have hprod : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → ∀ x, x ∈ X.carrier →
        (ORDERS_2.le (WAYBEL25.Omega P).toRelStr (FUNCT_1.apply a x) (FUNCT_1.apply b x) ↔
          ∀ i, i ∈ M → ORDERS_2.le (WAYBEL25.Omega Y).toRelStr
            (FUNCT_1.apply (FUNCT_1.apply a x) i) (FUNCT_1.apply (FUNCT_1.apply b x) i)) := by
      intro a b ha hb x hx
      have hax := FUNCT_2.th5 ((th2 hPne).mp ha).1 hPne hx
      have hbx := FUNCT_2.th5 ((th2 hPne).mp hb).1 hPne hx
      rw [(WAYBEL25.def2 P).2 _ _ hax hbx, YELLOW14.th30 hYne hY hax hbx]
      constructor
      · intro h i hi
        exact ((WAYBEL25.def2 Y).2 _ _
          (funcs_apply ((top_const_iff Y).mp hax) hi)
          (funcs_apply ((top_const_iff Y).mp hbx) hi)).mpr (h i hi)
      · intro h i hi
        exact ((WAYBEL25.def2 Y).2 _ _
          (funcs_apply ((top_const_iff Y).mp hax) hi)
          (funcs_apply ((top_const_iff Y).mp hbx) hi)).mp (h i hi)
    constructor
    · intro h i hi
      apply (le_iff hYne (hci f hf i hi) (hci g hg i hi)).mpr
      intro x hx
      rw [heval f hf x hx i hi, heval g hg x hx i hi]
      exact (hprod f g hf hg x hx).mp (h x hx) i hi
    · intro h x hx
      apply (hprod f g hf hg x hx).mpr
      intro i hi
      have := (le_iff hYne (hci f hf i hi) (hci g hg i hi)).mp (h i hi) x hx
      rwa [heval f hf x hx i hi, heval g hg x hx i hi] at this
  refine ⟨F, hF, ?_, ?_⟩
  · exact (WAYBEL_0.th66 (S := A) (T := B) hAne hBne hF).mpr ⟨hinj, hrng, hord⟩
  · intro f hf hfc
    exact lam_apply ((th2 hPne).mpr ⟨hf, hfc⟩)

theorem th34 {X : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M ≠ (∅ : TarskiSet.{u})) :
    ∃ F, FUNCT_2.isFunctionOf F
        (oContMaps X (TOP_prod M (FUNCOP_1.mapsTo M
          (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u})))).carrier
        (POS_prod M (FUNCOP_1.mapsTo M
          (ORDERS_3.encodeRelStr (oContMaps X WAYBEL18.Sierpinski_Space.{u})))).carrier ∧
      WAYBEL_0.isIsomorphic
        (oContMaps X (TOP_prod M (FUNCOP_1.mapsTo M
          (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))))
        (POS_prod M (FUNCOP_1.mapsTo M
          (ORDERS_3.encodeRelStr (oContMaps X WAYBEL18.Sierpinski_Space.{u})))) F ∧
      ∀ f, FUNCT_2.isFunctionOf f X.carrier
          (TOP_prod M (FUNCOP_1.mapsTo M
            (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))).carrier →
        PRE_TOPC.isContinuous X
          (TOP_prod M (FUNCOP_1.mapsTo M
            (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))) f →
        FUNCT_1.apply F f = FUNCT_6.commute f :=
  commute_isomorphism hX hXne WAYBEL18.Sierpinski_Space_isTopSpace
    WAYBEL18.Sierpinski_Space_nonempty hMne

theorem th35 {X : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_1.areIsomorphic
      (oContMaps X (TOP_prod M (FUNCOP_1.mapsTo M
        (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))))
      (POS_prod M (FUNCOP_1.mapsTo M
        (ORDERS_3.encodeRelStr (oContMaps X WAYBEL18.Sierpinski_Space.{u})))) := by
  obtain ⟨F, hF, hiso, _⟩ := th34 hX hXne hMne
  exact ⟨F, hF, hiso⟩

theorem th36 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hXc : WAYBEL_3.isContinuous (YELLOW_1.InclPoset X.topology))
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYinj : WAYBEL18.isInjective Y) :
    LATTICE3.isCompletePoset (oContMaps X Y) ∧ WAYBEL_3.isContinuous (oContMaps X Y) := by
  let S := WAYBEL18.Sierpinski_Space.{u}
  let XS := oContMaps X S
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL18.Sierpinski_Space_nonempty
  have hXSne : XS.carrier ≠ (∅ : TarskiSet.{u}) := reg_oContMaps_nonempty hX hSne
  have hXSP : ORDERS_2.isPoset XS := oContMaps_poset hSne WAYBEL18.Sierpinski_Space_isT0
  have hTne : (YELLOW_1.InclPoset X.topology).carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hX.1
  have hXSC : LATTICE3.isCompletePoset XS :=
    WAYBEL20.th18 hTne hXSne (th6 hX) (YELLOW_1.lm3 hX hXne)
  have hXSc : WAYBEL_3.isContinuous XS :=
    WAYBEL15.th9 hTne hXSne (YELLOW_1.InclPoset_poset _) hXSP (th6 hX) hXc
  obtain ⟨M, hMne, hret⟩ := WAYBEL18.th19 hY0 hYinj
  let P := TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct S))
  let A := oContMaps X P
  let J := FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr XS)
  let B := POS_prod M J
  have hJ : PBOOLE.isManySortedSet M J := const_ms M _
  have hvals : ∀ v, v ∈ RELAT_1.rng J → v = ORDERS_3.encodeRelStr XS := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hJ.1.2).mp hv
    exact FUNCOP_1.th7 (hJ.2 ▸ hi)
  have hRY : YELLOW_1.isRelStrYielding J := fun v hv => ⟨XS, hvals v hv⟩
  have hNE : WAYBEL_3.isNonEmptyYielding J := by
    intro v hv R hR
    rw [← ORDERS_3.encodeRelStr_inj ((hvals v hv).symm.trans hR)]
    exact hXSne
  have hRF : WAYBEL_3.isReflexiveYielding J := by
    intro v hv R hR
    rw [← ORDERS_3.encodeRelStr_inj ((hvals v hv).symm.trans hR)]
    exact hXSP.1
  have hrel : ∀ i, i ∈ M → WAYBEL_3.relAt J i = XS := by
    intro i hi
    classical
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R :=
      ⟨XS, FUNCOP_1.th7 hi⟩
    unfold WAYBEL_3.relAt
    rw [dite_eq_left hex]
    exact ORDERS_3.encodeRelStr_inj ((Classical.choose_spec hex).symm.trans (FUNCOP_1.th7 hi))
  have hL := complete_isLATTICE hXSne hXSP hXSC
  have hBc : WAYBEL_3.isContinuous B := WAYBEL20.th33 hJ hRY hNE hRF (fun i hi => by
    rw [hrel i hi]; exact ⟨hXSc, hL, hXSC⟩)
  have hBC : LATTICE3.isCompletePoset B := WAYBEL_3.th31 hJ hRY hNE hRF (fun i hi => by
    rw [hrel i hi]; exact ⟨hL, hXSC⟩) |>.2
  have hBP : ORDERS_2.isPoset B := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      have hf' := (pos_const_iff XS).mp hf
      exact (pos_const_le XS hf' hf').mpr (fun i hi => hXSP.1 _ (funcs_apply hf' hi))
    · intro f g h hf hg hh hfg hgh
      have hf' := (pos_const_iff XS).mp hf
      have hg' := (pos_const_iff XS).mp hg
      have hh' := (pos_const_iff XS).mp hh
      exact (pos_const_le XS hf' hh').mpr (fun i hi =>
        hXSP.2.1 _ _ _ (funcs_apply hf' hi) (funcs_apply hg' hi) (funcs_apply hh' hi)
          ((pos_const_le XS hf' hg').mp hfg i hi) ((pos_const_le XS hg' hh').mp hgh i hi))
    · intro f g hf hg hfg hgf
      have hf' := (pos_const_iff XS).mp hf
      have hg' := (pos_const_iff XS).mp hg
      obtain ⟨f', hff, hfe, hfd, _⟩ := (FUNCT_2.def2 _ _ _).mp hf'
      obtain ⟨g', hgf', hge, hgd, _⟩ := (FUNCT_2.def2 _ _ _).mp hg'
      subst f
      subst g
      apply FUNCT_1.th2 hff hgf' (hfd.trans hgd.symm)
      intro i hi
      have hiM : i ∈ M := hfd ▸ hi
      exact hXSP.2.2 _ _ (funcs_apply hf' hiM) (funcs_apply hg' hiM)
        ((pos_const_le XS hf' hg').mp hfg i hiM) ((pos_const_le XS hg' hf').mp hgf i hiM)
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := top_const_nonempty hSne
  have hP0 : T_0TOPSP.isT0TopSpace P :=
    ⟨hPne, WAYBEL18.productTop_isTopSpace _ _,
      YELLOW14.reg_productConst_T0 hSne WAYBEL18.Sierpinski_Space_isTopSpace
        WAYBEL18.Sierpinski_Space_isT0⟩
  have hPinj : WAYBEL18.isInjective P :=
    WAYBEL18.th7 (const_ms M _) (const_top_yielding M S) (const_top_nonempty M hSne)
      (fun i hi => by rw [const_topAt S hi]; exact WAYBEL18.Sierpinski_Space_isInjective)
  have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := reg_oContMaps_nonempty hX hPne
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hXSne
    exact mem_ne ((pos_const_iff (M := M) XS).mpr
      (mem_funcs hXSne (lam_isFunctionOf (A := M) (F := fun _ => a) (fun _ _ => ha))))
  have hiso : WAYBEL_1.areIsomorphic B A :=
    WAYBEL_1.th6 hAne hBne (th35 hX hXne hMne)
  have hAC : LATTICE3.isCompletePoset A := WAYBEL20.th18 hBne hAne hiso hBC
  have hAc : WAYBEL_3.isContinuous A :=
    WAYBEL15.th9 hBne hAne hBP (oContMaps_poset hPne hP0.2.2) hiso hBc
  exact th23 hX hY0 hP0 (injective_monotoneConvergence hP0 hPinj) hret hAC hAc

/-- Cluster registration: there exists a nontrivial complete Scott topological lattice. -/
theorem reg_exists_nontrivial_complete_Scott :
    ∃ L : WAYBEL_9.TopRelStr.{u}, PRE_TOPC.isTopSpace L.toTopStruct ∧
      WAYBEL_0.isLATTICE L.toRelStr ∧ LATTICE3.isCompletePoset L.toRelStr ∧
      WAYBEL11.isScott L ∧ ¬ STRUCT_0.isTrivial L.toOneSorted := by
  let B := YELLOW_1.BoolePoset (WAYBEL18.one1.{u})
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((ZFMISC_1.def1 _ (∅ : TarskiSet.{u})).mpr (fun z hz => False.elim (not_mem_empty z hz)))
  have hBP : ORDERS_2.isPoset B :=
    ⟨fun a ha => (YELLOW_1.th2 ha ha).mpr (fun _ h => h),
     fun a b c ha hb hc hab hbc => (YELLOW_1.th2 ha hc).mpr
       (fun z hz => (YELLOW_1.th2 hb hc).mp hbc z ((YELLOW_1.th2 ha hb).mp hab z hz)),
     fun a b ha hb hab hba => TARSKI.th1 fun z =>
       ⟨(YELLOW_1.th2 ha hb).mp hab z, (YELLOW_1.th2 hb ha).mp hba z⟩⟩
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete _
  refine ⟨scottAug B, WAYBEL11.th16 (T := B), complete_isLATTICE hBne hBP hBC, hBC,
    scottAug_isScott B, ?_⟩
  intro htr
  have h0 : (∅ : TarskiSet.{u}) ∈ B.carrier :=
    (ZFMISC_1.def1 _ _).mpr (fun z hz => False.elim (not_mem_empty z hz))
  have h1 : WAYBEL18.one1.{u} ∈ B.carrier := (ZFMISC_1.def1 _ _).mpr (fun _ hz => hz)
  have he : (∅ : TarskiSet.{u}) = WAYBEL18.one1.{u} := htr _ _ h0 h1
  have hm : (∅ : TarskiSet.{u}) ∈ WAYBEL18.one1.{u} := (TARSKI.def1 _ _).mpr rfl
  rw [← he] at hm
  exact not_mem_empty _ hm

/-- WAYBEL26:37 — continuous maps into a complete Scott lattice. -/
theorem th37 {X : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hLlat : WAYBEL_0.isLATTICE L.toRelStr) (hLC : LATTICE3.isCompletePoset L.toRelStr)
    (hLSc : WAYBEL11.isScott L) (htriv : ¬ STRUCT_0.isTrivial L.toOneSorted) :
    (LATTICE3.isCompletePoset (oContMaps X L.toTopStruct) ∧
      WAYBEL_3.isContinuous (oContMaps X L.toTopStruct)) ↔
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset X.topology) ∧
      WAYBEL_3.isContinuous L.toRelStr := by
  have hP := hLlat.2.2
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro he
    apply htriv
    intro a b ha _
    have ha' : a ∈ L.carrier := ha
    rw [he] at ha'
    exact False.elim (not_mem_empty a ha')
  have hup : WAYBEL_0.isUpComplete L.toRelStr :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLC hP.2.2 D).1
  have htop : PRE_TOPC.isTopSpace L.toTopStruct := by
    have hs := WAYBEL11.th16 (T := L.toRelStr)
    have heq : L.topology = (scottAug L.toRelStr).topology := by
      apply TARSKI.th1; intro U
      constructor
      · intro hU
        have hsU : U ⊆ L.carrier := top_sub (T := L.toTopStruct) hU
        exact ((scottAug_isScott L.toRelStr) U hsU).mpr ((hLSc U hsU).mp hU)
      · intro hU
        have hsU : U ⊆ L.carrier := top_sub (T := (scottAug L.toRelStr).toTopStruct) hU
        exact (hLSc U hsU).mpr (((scottAug_isScott L.toRelStr) U hsU).mp hU)
    refine ⟨?_, ?_, ?_⟩
    · change L.carrier ∈ L.topology
      rw [heq]; exact hs.1
    · change ∀ a, a ⊆ ZFMISC_1.bool L.carrier → a ⊆ L.topology → TARSKI.union a ∈ L.topology
      rw [heq]; exact hs.2.1
    · change ∀ a b, a ⊆ L.carrier → b ⊆ L.carrier → a ∈ L.topology → b ∈ L.topology →
        a ∩ b ∈ L.topology
      rw [heq]; exact hs.2.2
  have hL0 : T_0TOPSP.isT0TopSpace L.toTopStruct :=
    ⟨hLne, htop, WAYBEL25.reg_complete_Scott_T0 hP hup hLSc⟩
  have hmc := WAYBEL25.th29 hP hLC hLSc
  constructor
  · rintro ⟨hC, hc⟩
    refine ⟨th26 hX hXne hL0 hmc htriv hC hc, ?_⟩
    have h := (th28 hX hXne hL0 hmc hC hc).2
    rwa [WAYBEL25.th15 hP hLC hLSc] at h
  · rintro ⟨hXc, hLc⟩
    exact th36 hX hXne hXc hL0 (WAYBEL25.th12 hLne hLlat hLC hLc rfl hLSc)

theorem reg_union_disjoin_relation (f : TarskiSet.{u}) :
    RELAT_1.isRelation (CARD_3.Union (CARD_3.disjoin f)) :=
  fun _ hx => CARD_3.th21 hx

/-- WAYBEL26:def 4 — the relation starGraph f consisting of pairs (x, y) with y ∈ f.x. -/
noncomputable def starGraph (f : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.converse (CARD_3.Union (CARD_3.disjoin f))

theorem starGraph_isRelation (f : TarskiSet.{u}) : RELAT_1.isRelation (starGraph f) :=
  RELAT_1.converse_isRelation _

theorem th38 (f x y : TarskiSet.{u}) :
    TARSKI.pair x y ∈ starGraph f ↔ x ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f x := by
  rw [starGraph, RELAT_1.def7, CARD_3.th22, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, rfl⟩⟩

theorem th39 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (XTUPLE_0.proj1 X) ∧ FINSET_1.isFinite (XTUPLE_0.proj2 X) := by
  have h1 := lam_spec X XTUPLE_0.fst
  have h2 := lam_spec X XTUPLE_0.snd
  constructor
  · apply FINSET_1.th1 (B := RELAT_1.rng (lam X XTUPLE_0.fst))
    · intro x hx
      obtain ⟨y, hy⟩ := (XTUPLE_0.def4 X x).mp hx
      apply (FUNCT_1.def3 h1.1.2).mpr
      refine ⟨TARSKI.pair x y, h1.2.1.symm ▸ hy, ?_⟩
      rw [h1.2.2 _ hy, XTUPLE_0.fst_pair]
    · exact FINSET_1.th8 h1.1 (h1.2.1.symm ▸ hX)
  · apply FINSET_1.th1 (B := RELAT_1.rng (lam X XTUPLE_0.snd))
    · intro x hx
      obtain ⟨y, hy⟩ := (XTUPLE_0.def5 X x).mp hx
      apply (FUNCT_1.def3 h2.1.2).mpr
      refine ⟨TARSKI.pair y x, h2.2.1.symm ▸ hy, ?_⟩
      rw [h2.2.2 _ hy, XTUPLE_0.snd_pair]
    · exact FINSET_1.th8 h2.1 (h2.2.1.symm ▸ hX)

/-- WAYBEL26:def 5 — (W, X)*graph, the function sending each x ∈ X to Im(W, x). -/
noncomputable def sectionGraph (W X : TarskiSet.{u}) : TarskiSet.{u} :=
  lam X (fun x => RELAT_1.Im W x)

theorem def5 (W X : TarskiSet.{u}) :
    FUNCT_1.isFunction (sectionGraph W X) ∧ RELAT_1.dom (sectionGraph W X) = X ∧
      ∀ x, x ∈ X → FUNCT_1.apply (sectionGraph W X) x = RELAT_1.Im W x :=
  lam_spec X _

private theorem mem_Im {W x y : TarskiSet.{u}} :
    y ∈ RELAT_1.Im W x ↔ TARSKI.pair x y ∈ W := by
  rw [RELAT_1.Im, RELAT_1.def13]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rwa [(TARSKI.def1 x z).mp hzx] at hz
  · intro h
    exact ⟨x, h, (TARSKI.def1 x x).mpr rfl⟩

theorem th41 {W X : TarskiSet.{u}} (hW : RELAT_1.isRelation W)
    (hdom : RELAT_1.dom W ⊆ X) : starGraph (sectionGraph W X) = W := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := starGraph_isRelation _ p hp
    obtain ⟨hx, hy⟩ := (th38 _ x y).mp hp
    have hd := def5 W X
    rw [hd.2.1] at hx
    rw [hd.2.2 x hx] at hy
    exact mem_Im.mp hy
  · intro hp
    obtain ⟨x, y, rfl⟩ := hW p hp
    have hx : x ∈ X := hdom x ((RELAT_1.dom_iff W x).mpr ⟨y, hp⟩)
    have hd := def5 W X
    apply (th38 _ x y).mpr
    refine ⟨hd.2.1.symm ▸ hx, ?_⟩
    rw [hd.2.2 x hx]
    exact mem_Im.mpr hp

theorem reg_subset_prodTop_relation {X Y : PRE_TOPC.TopStruct.{u}} {r : TarskiSet.{u}}
    (hr : r ⊆ (BORSUK_1.prodTop X Y).carrier) : RELAT_1.isRelation r := by
  intro p hp
  obtain ⟨x, y, _, _, he⟩ := (ZFMISC_1.def2 _ _ p).mp (hr p hp)
  exact ⟨x, y, he⟩

theorem reg_open_prodTop_relation {X Y : PRE_TOPC.TopStruct.{u}} {r : TarskiSet.{u}}
    (hr : r ∈ (BORSUK_1.prodTop X Y).topology) : RELAT_1.isRelation r :=
  reg_subset_prodTop_relation (top_sub hr)

private theorem prod_rect {X Y : PRE_TOPC.TopStruct.{u}} {W x y : TarskiSet.{u}}
    (hW : W ∈ (BORSUK_1.prodTop X Y).topology) (hp : TARSKI.pair x y ∈ W) :
    ∃ A B, A ∈ X.topology ∧ B ∈ Y.topology ∧ x ∈ A ∧ y ∈ B ∧
      ZFMISC_1.product A B ⊆ W := by
  obtain ⟨_, F, hF, hWF⟩ := (AXIOMS.sep_iff _ _ _).mp hW
  rw [hWF] at hp
  obtain ⟨R, hpR, hRF⟩ := (TARSKI.def4 _ _).mp hp
  obtain ⟨_, A, B, hA, hB, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp (hF R hRF)
  obtain ⟨hx, hy⟩ := ZFMISC_1.th87.mp hpR
  refine ⟨A, B, hA, hB, hx, hy, ?_⟩
  intro z hz
  rw [hWF]
  exact (TARSKI.def4 _ _).mpr ⟨_, hz, hRF⟩

private theorem local_open {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {U : TarskiSet.{u}}
    (h : ∀ x, x ∈ U → ∃ V, V ∈ T.topology ∧ x ∈ V ∧ V ⊆ U) : U ∈ T.topology := by
  let F := AXIOMS.sep T.topology (fun V => V ⊆ U)
  have hF : ∀ V, V ∈ F → V ∈ T.topology := fun V hv => ((AXIOMS.sep_iff _ _ V).mp hv).1
  have heq : TARSKI.union F = U := by
    apply TARSKI.th1; intro x
    constructor
    · intro hx
      obtain ⟨V, hxV, hVF⟩ := (TARSKI.def4 _ _).mp hx
      exact ((AXIOMS.sep_iff _ _ V).mp hVF).2 x hxV
    · intro hx
      obtain ⟨V, hV, hxV, hVU⟩ := h x hx
      exact (TARSKI.def4 _ _).mpr ⟨V, hxV, (AXIOMS.sep_iff _ _ V).mpr ⟨hV, hVU⟩⟩
  rw [← heq]
  exact hT.2.1 F (fun V hv => T.topology_family V (hF V hv)) hF

theorem th42 {X Y : PRE_TOPC.TopStruct.{u}} {W x : TarskiSet.{u}}
    (hY : PRE_TOPC.isTopSpace Y) (hW : W ∈ (BORSUK_1.prodTop X Y).topology) :
    RELAT_1.Im W x ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y (RELAT_1.Im W x) := by
  have hsub : RELAT_1.Im W x ⊆ Y.carrier := fun y hy =>
    (ZFMISC_1.th87.mp (top_sub hW _ (mem_Im.mp hy))).2
  refine ⟨hsub, local_open hY ?_⟩
  intro y hy
  obtain ⟨A, B, _, hB, hxA, hyB, hAB⟩ := prod_rect hW (mem_Im.mp hy)
  exact ⟨B, hB, hyB, fun z hz => mem_Im.mpr (hAB _ (ZFMISC_1.th87.mpr ⟨hxA, hz⟩))⟩

private theorem aug_carrier {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (h : YELLOW_9.isTopAugmentation L S) : S.carrier = L.carrier :=
  congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) h

private theorem finite_neighborhood {X : PRE_TOPC.TopStruct.{u}} {f x F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hF : FINSET_1.isFinite F)
    (hx : x ∈ X.carrier)
    (hK : ∀ B, B ∈ F → ∃ A, A ∈ X.topology ∧ x ∈ A ∧
      ZFMISC_1.product A B ⊆ starGraph f) :
    ∃ Q, Q ∈ X.topology ∧ x ∈ Q ∧
      ∀ z, z ∈ Q → ∀ B, B ∈ F → B ⊆ FUNCT_1.apply f z := by
  apply FINSET_1.sch_Finite (A := F)
    (fun C => ∃ Q, Q ∈ X.topology ∧ x ∈ Q ∧
      ∀ z, z ∈ Q → ∀ B, B ∈ C → B ⊆ FUNCT_1.apply f z) hF
  · exact ⟨X.carrier, hX.1, hx, fun _ _ B hB => False.elim (not_mem_empty B hB)⟩
  · intro B C hBF _ ih
    obtain ⟨Q, hQ, hxQ, hQz⟩ := ih
    obtain ⟨A, hA, hxA, hAB⟩ := hK B hBF
    refine ⟨Q ∩ A, hX.2.2 Q A (top_sub hQ) (top_sub hA) hQ hA,
      (XBOOLE_0.def4 _ _ _).mpr ⟨hxQ, hxA⟩, ?_⟩
    intro z hz D hD
    obtain ⟨hzQ, hzA⟩ := (XBOOLE_0.def4 _ _ _).mp hz
    rcases (XBOOLE_0.def3 _ _ _).mp hD with hDC | hDB
    · exact hQz z hzQ D hDC
    · have hDeq : D = B := (TARSKI.def1 B D).mp hDB
      subst D
      intro e he
      exact ((th38 f z e).mp (hAB _ (ZFMISC_1.th87.mpr ⟨hzA, he⟩))).2

theorem th40 {X Y : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}} {f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset Y.topology) S)
    (hSc : WAYBEL11.isScott S)
    (hf : FUNCT_2.isFunctionOf f X.carrier S.carrier)
    (hgraph : starGraph f ∈ (BORSUK_1.prodTop X Y).topology) :
    PRE_TOPC.isContinuous X S.toTopStruct f := by
  let L := YELLOW_1.InclPoset Y.topology
  have hSL : S.toRelStr = L := hAug
  have hScar : S.carrier = Y.topology := aug_carrier hAug
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := hScar.symm ▸ mem_ne hY.1
  have hdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  apply (TOPS_2.th43 hf (fun h => False.elim (hSne h))).mpr
  intro P hPS hPo
  have hScott := (hSc P hPS).mp hPo
  rw [hSL] at hScott
  apply local_open hX
  intro x hx
  obtain ⟨hxX, hfxP⟩ := (FUNCT_2.th38 hf hSne).mp hx
  let K := AXIOMS.sep Y.topology (fun B => ∃ A, A ∈ X.topology ∧ x ∈ A ∧
    ZFMISC_1.product A B ⊆ starGraph f)
  let J := AXIOMS.sep Y.topology (fun U => ∃ F, F ⊆ K ∧ FINSET_1.isFinite F ∧
    U = TARSKI.union F)
  have hJL : J ⊆ Y.topology := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
  have hKY : ∀ B, B ∈ K → B ∈ Y.topology := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
  have hopen : ∀ F, F ⊆ K → TARSKI.union F ∈ Y.topology := fun F hF =>
    hY.2.1 F (fun B hB => Y.topology_family B (hKY B (hF B hB)))
      (fun B hB => hKY B (hF B hB))
  have hJ : ∀ F, F ⊆ K → FINSET_1.isFinite F → TARSKI.union F ∈ J :=
    fun F hF hfin => (AXIOMS.sep_iff _ _ _).mpr ⟨hopen F hF, F, hF, hfin, rfl⟩
  have hKJ : ∀ B, B ∈ K → B ∈ J := by
    intro B hB
    have hs : TARSKI.singleton B ⊆ K := fun z hz => ((TARSKI.def1 B z).mp hz).symm ▸ hB
    have he : TARSKI.union (TARSKI.singleton B) = B := by
      apply TARSKI.th1; intro e
      constructor
      · intro he
        obtain ⟨C, heC, hC⟩ := (TARSKI.def4 _ _).mp he
        rwa [(TARSKI.def1 B C).mp hC] at heC
      · intro he
        exact (TARSKI.def4 _ _).mpr ⟨B, he, (TARSKI.def1 B B).mpr rfl⟩
    rw [← he]
    exact hJ _ hs (FINSET_1.singleton_isFinite B)
  have h0J : (∅ : TarskiSet.{u}) ∈ J := by
    have h := hJ (∅ : TarskiSet.{u}) (fun z hz => False.elim (not_mem_empty z hz))
      FINSET_1.empty_isFinite
    have he : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro e
      constructor
      · intro he
        obtain ⟨_, _, hz⟩ := (TARSKI.def4 _ _).mp he
        exact False.elim (not_mem_empty _ hz)
      · intro he
        exact False.elim (not_mem_empty e he)
    rwa [he] at h
  have hdir : WAYBEL_0.isDirected L J := by
    intro a b _ _ ha hb
    obtain ⟨_, F, hF, hFf, hFa⟩ := (AXIOMS.sep_iff _ _ _).mp ha
    obtain ⟨_, G, hG, hGf, hGb⟩ := (AXIOMS.sep_iff _ _ _).mp hb
    have hFG : F ∪ G ⊆ K := fun z hz =>
      ((XBOOLE_0.def3 _ _ _).mp hz).elim (hF z) (hG z)
    have hm := hJ (F ∪ G) hFG (FINSET_1.th2 hFf hGf)
    refine ⟨TARSKI.union (F ∪ G), hJL _ hm, hm, ?_, ?_⟩
    · apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hJL _ ha, hJL _ hm, ?_⟩
      intro e he
      rw [hFa] at he
      obtain ⟨C, heC, hC⟩ := (TARSKI.def4 _ _).mp he
      exact (TARSKI.def4 _ _).mpr ⟨C, heC, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hC)⟩
    · apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hJL _ hb, hJL _ hm, ?_⟩
      intro e he
      rw [hGb] at he
      obtain ⟨C, heC, hC⟩ := (TARSKI.def4 _ _).mp he
      exact (TARSKI.def4 _ _).mpr ⟨C, heC, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hC)⟩
  have hunion : TARSKI.union J = FUNCT_1.apply f x := by
    apply TARSKI.th1; intro e
    constructor
    · intro he
      obtain ⟨U, heU, hU⟩ := (TARSKI.def4 _ _).mp he
      obtain ⟨_, F, hF, _, hUF⟩ := (AXIOMS.sep_iff _ _ _).mp hU
      rw [hUF] at heU
      obtain ⟨B, heB, hBF⟩ := (TARSKI.def4 _ _).mp heU
      obtain ⟨_, A, _, hxA, hAB⟩ := (AXIOMS.sep_iff _ _ _).mp (hF B hBF)
      exact ((th38 f x e).mp (hAB _ (ZFMISC_1.th87.mpr ⟨hxA, heB⟩))).2
    · intro he
      have hp : TARSKI.pair x e ∈ starGraph f := (th38 f x e).mpr ⟨hdom.symm ▸ hxX, he⟩
      obtain ⟨A, B, hA, hB, hxA, heB, hAB⟩ := prod_rect hgraph hp
      have hBK : B ∈ K := (AXIOMS.sep_iff _ _ _).mpr ⟨hB, A, hA, hxA, hAB⟩
      exact (TARSKI.def4 _ _).mpr ⟨B, heB, hKJ B hBK⟩
  have hsup : YELLOW_0.sup J L ∈ P := by
    change YELLOW_0.sup J (YELLOW_1.InclPoset Y.topology) ∈ P
    rw [YELLOW_1.th22 hY hYne hJL, hunion]
    exact hfxP
  obtain ⟨U, hUJ, hUP⟩ := (XBOOLE_0.th3 J P).mp
    (hScott.1 J hJL (mem_ne h0J) hdir hsup)
  obtain ⟨_, F, hF, hFf, hUF⟩ := (AXIOMS.sep_iff _ _ _).mp hUJ
  obtain ⟨Q, hQ, hxQ, hQz⟩ := finite_neighborhood hX hFf hxX
    (fun B hB => ((AXIOMS.sep_iff _ _ B).mp (hF B hB)).2)
  refine ⟨Q, hQ, hxQ, ?_⟩
  intro z hz
  have hzX : z ∈ X.carrier := top_sub hQ z hz
  have hfz : FUNCT_1.apply f z ∈ Y.topology := hScar ▸ FUNCT_2.th5 hf hSne hzX
  apply (FUNCT_2.th38 hf hSne).mpr
  refine ⟨hzX, hScott.2 U (FUNCT_1.apply f z) (hJL U hUJ) hfz hUP ?_⟩
  apply YELLOW_1.InclPoset_le.mpr
  refine ⟨hJL U hUJ, hfz, ?_⟩
  intro e he
  rw [hUF] at he
  obtain ⟨B, heB, hBF⟩ := (TARSKI.def4 _ _).mp he
  exact hQz z hz B hBF e heB

theorem th43 {X Y : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}} {W : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset Y.topology) S)
    (hSc : WAYBEL11.isScott S)
    (hW : W ∈ (BORSUK_1.prodTop X Y).topology) :
    FUNCT_2.isFunctionOf (sectionGraph W X.carrier) X.carrier S.carrier ∧
      PRE_TOPC.isContinuous X S.toTopStruct (sectionGraph W X.carrier) := by
  have hScar : S.carrier = Y.topology := aug_carrier hAug
  have hf : FUNCT_2.isFunctionOf (sectionGraph W X.carrier) X.carrier S.carrier :=
    lam_isFunctionOf (fun x _ => hScar.symm ▸ (th42 (x := x) hY hW).2)
  refine ⟨hf, th40 hX hY hYne hAug hSc hf ?_⟩
  have hdom : RELAT_1.dom W ⊆ X.carrier := by
    intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff W x).mp hx
    exact (ZFMISC_1.th87.mp (top_sub hW _ hy)).1
  rwa [th41 (reg_open_prodTop_relation hW) hdom]

theorem th44 {X Y : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    {W1 W2 f1 f2 : TarskiSet.{u}}
    (hY : PRE_TOPC.isTopSpace Y)
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset Y.topology) S)
    (hSc : WAYBEL11.isScott S)
    (hW1 : W1 ∈ (BORSUK_1.prodTop X Y).topology)
    (hW2 : W2 ∈ (BORSUK_1.prodTop X Y).topology)
    (h12 : W1 ⊆ W2)
    (hf1 : f1 ∈ (oContMaps X S.toTopStruct).carrier)
    (hf2 : f2 ∈ (oContMaps X S.toTopStruct).carrier)
    (he1 : f1 = sectionGraph W1 X.carrier) (he2 : f2 = sectionGraph W2 X.carrier) :
    ORDERS_2.le (oContMaps X S.toTopStruct) f1 f2 := by
  have hScar : S.carrier = Y.topology := aug_carrier hAug
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := hScar.symm ▸ mem_ne hY.1
  have hSL : S.toRelStr = YELLOW_1.InclPoset Y.topology := hAug
  have hC : LATTICE3.isCompletePoset S.toRelStr := by
    rw [hSL]
    intro A
    let A' := A ∩ Y.topology
    have hA' : A' ⊆ Y.topology := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
    let U := TARSKI.union A'
    have hU : U ∈ Y.topology :=
      hY.2.1 A' (fun z hz => Y.topology_family z (hA' z hz)) hA'
    refine ⟨U, hU, ?_, ?_⟩
    · intro b hb hbA
      exact YELLOW_1.InclPoset_le.mpr ⟨hb, hU, fun z hz =>
        (TARSKI.def4 _ _).mpr ⟨b, hz, (XBOOLE_0.def4 _ _ _).mpr ⟨hbA, hb⟩⟩⟩
    · intro c hc hAc
      apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hU, hc, ?_⟩
      intro z hz
      obtain ⟨b, hzb, hb⟩ := (TARSKI.def4 _ _).mp hz
      obtain ⟨hbA, hbY⟩ := (XBOOLE_0.def4 _ _ _).mp hb
      exact (YELLOW_1.InclPoset_le.mp (hAc b hbY hbA)).2.2 z hzb
  have hP : ORDERS_2.isPoset S.toRelStr := hSL.symm ▸ YELLOW_1.InclPoset_poset Y.topology
  apply (le_iff (Y := S.toTopStruct) hSne hf1 hf2).mpr
  intro x hx
  rw [WAYBEL25.th15 hP hC hSc, hSL, he1, he2,
    (def5 W1 X.carrier).2.2 x hx, (def5 W2 X.carrier).2.2 x hx]
  apply YELLOW_1.InclPoset_le.mpr
  exact ⟨(th42 (x := x) hY hW1).2, (th42 (x := x) hY hW2).2,
    fun y hy => mem_Im.mpr (h12 _ (mem_Im.mp hy))⟩

/-- WAYBEL26:45 — monotone map from open subsets of a product to continuous maps. -/
theorem th45 {X Y : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset Y.topology) S)
    (hSc : WAYBEL11.isScott S) :
    ∃ F, FUNCT_2.isFunctionOf F
        (YELLOW_1.InclPoset (BORSUK_1.prodTop X Y).topology).carrier
        (oContMaps X S.toTopStruct).carrier ∧
      ORDERS_3.isMonotone (YELLOW_1.InclPoset (BORSUK_1.prodTop X Y).topology)
        (oContMaps X S.toTopStruct) F ∧
      ∀ W, W ∈ (BORSUK_1.prodTop X Y).topology →
        FUNCT_1.apply F W = sectionGraph W X.carrier := by
  have hSne : S.toTopStruct.carrier ≠ (∅ : TarskiSet.{u}) := by
    change S.carrier ≠ _
    rw [aug_carrier hAug]
    exact mem_ne hY.1
  let T := (BORSUK_1.prodTop X Y).topology
  let F := lam T (fun W => sectionGraph W X.carrier)
  have hm : ∀ W, W ∈ T → sectionGraph W X.carrier ∈ (oContMaps X S.toTopStruct).carrier :=
    fun W hW => (th2 hSne).mpr (th43 hX hY hYne hAug hSc hW)
  refine ⟨F, lam_isFunctionOf hm, ?_, fun W hW => lam_apply hW⟩
  intro W1 W2 hW1 hW2 hle
  have e1 : FUNCT_1.apply F W1 = sectionGraph W1 X.carrier := lam_apply (A := T) hW1
  have e2 : FUNCT_1.apply F W2 = sectionGraph W2 X.carrier := lam_apply (A := T) hW2
  rw [e1, e2]
  exact th44 hY hAug hSc hW1 hW2 (YELLOW_1.InclPoset_le.mp hle).2.2
    (hm W1 hW1) (hm W2 hW2) rfl rfl

end WAYBEL26
