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

@[expose] public section

/-!
# YELLOW16 — Retracts and Inheritance

Lean 4 translation of Mizar article `YELLOW16` ("Retracts and Inheritance",
by Grzegorz Bancerek, September 7, 1999).

Covers all definitions (`isRetractionOf`, `isUPSRetractionOf`, `isRetractOf`,
`isUPSRetractOf`, `isPosetYielding`, `inheritsSupOf`, `inheritsInfOf`),
lemmas (`lm1`, `lm2`), all 4 schemes (`sch_ProductSupsInheriting`,
`sch_PowerSupsInheriting`, `sch_ProductInfsInheriting`, `sch_PowerInfsInheriting`),
all cluster registrations, and all 56 non-canceled theorems (`th2`–`th57`; `Th1` is
canceled in Mizar).
-/

namespace YELLOW16

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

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
  have h1sub : RELAT_1.invimage g P ⊆ Y.carrier := fun y hy => by
    obtain ⟨z, hyz, _⟩ := (RELAT_1.def14 g P y).mp hy
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).1
  have h2 : PRE_TOPC.isOpen X (RELAT_1.invimage f (RELAT_1.invimage g P)) :=
    (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc _ h1sub h1
  have heq : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨z, hxz, hzP⟩
      obtain ⟨y, hxy, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact ⟨y, hxy, (RELAT_1.def14 g P y).mpr ⟨z, hyz, hzP⟩⟩
    · rintro ⟨y, hxy, hyinv⟩
      obtain ⟨z, hyz, hzP⟩ := (RELAT_1.def14 g P y).mp hyinv
      exact ⟨z, (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩, hzP⟩
  rw [heq]; exact h2

private theorem comp_monotone {A B C : ORDERS_2.RelStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (_hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hg : FUNCT_2.isFunctionOf g B.carrier C.carrier)
    (hfm : ORDERS_3.isMonotone A B f) (hgm : ORDERS_3.isMonotone B C g) :
    ORDERS_3.isMonotone A C (RELAT_1.comp f g) := by
  have hdomf : RELAT_1.dom f = A.carrier := FUNCT_2.functionOf_dom_eq hf hBne
  intro x y hx hy hxy
  rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf.symm ▸ hx),
      FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf.symm ▸ hy)]
  exact hgm _ _ (FUNCT_2.th5 hf hBne hx) (FUNCT_2.th5 hf hBne hy) (hfm x y hx hy hxy)

private theorem comp_dsp {A B C : ORDERS_2.RelStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (_hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hg : FUNCT_2.isFunctionOf g B.carrier C.carrier)
    (hfm : ORDERS_3.isMonotone A B f)
    (hfd : WAYBEL_0.isDirectedSupsPreserving A B f)
    (hgd : WAYBEL_0.isDirectedSupsPreserving B C g) :
    WAYBEL_0.isDirectedSupsPreserving A C (RELAT_1.comp f g) := by
  have hdomf : RELAT_1.dom f = A.carrier := FUNCT_2.functionOf_dom_eq hf hBne
  intro D hDsub hDne hDdir hexD
  have h1 := hfd D hDsub hDne hDdir hexD
  have hfDsub : RELAT_1.image f D ⊆ B.carrier := fun y hy => by
    obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 f D y).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hfDne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDne
    exact mem_ne ((RELAT_1.def13 f D _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hDsub x hx, rfl⟩, hx⟩)
  have hfDdir : WAYBEL_0.isDirected B (RELAT_1.image f D) := by
    intro a b _ _ ha hb
    obtain ⟨x, hxa, hxD⟩ := (RELAT_1.def13 f D a).mp ha
    obtain ⟨y, hyb, hyD⟩ := (RELAT_1.def13 f D b).mp hb
    have haeq : a = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxa).2
    have hbeq : b = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyb).2
    obtain ⟨z, hzA, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hxD) (hDsub y hyD) hxD hyD
    exact ⟨FUNCT_1.apply f z, FUNCT_2.th5 hf hBne hzA,
      (RELAT_1.def13 f D _).mpr ⟨z, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hzA, rfl⟩, hzD⟩,
      haeq ▸ hfm x z (hDsub x hxD) hzA hxz, hbeq ▸ hfm y z (hDsub y hyD) hzA hyz⟩
  have h2 := hgd (RELAT_1.image f D) hfDsub hfDne hfDdir h1.1
  have him_eq : RELAT_1.image (RELAT_1.comp f g) D = RELAT_1.image g (RELAT_1.image f D) := by
    apply TARSKI.th1; intro z
    rw [RELAT_1.def13, RELAT_1.def13]
    constructor
    · rintro ⟨x, hxz, hxD⟩
      obtain ⟨y, hxy, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact ⟨y, hyz, (RELAT_1.def13 f D y).mpr ⟨x, hxy, hxD⟩⟩
    · rintro ⟨y, hyz, hyfD⟩
      obtain ⟨x, hxy, hxD⟩ := (RELAT_1.def13 f D y).mp hyfD
      exact ⟨x, (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩, hxD⟩
  rw [him_eq, FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf.symm ▸ (YELLOW_0.def9 hexD).1), ← h1.2]
  exact h2


private theorem full_le {L S : ORDERS_2.RelStr.{u}} (hfull : YELLOW_0.isFull L S)
    {a b : TarskiSet.{u}} (ha : a ∈ S.carrier) (hb : b ∈ S.carrier)
    (h : ORDERS_2.le L a b) : ORDERS_2.le S a b := by
  change TARSKI.pair a b ∈ S.InternalRel
  rw [hfull]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩

/-! ## Section 1: Poset Retracts (`Th2`–`Th28`, `Def1`–`Def4`, Clusters) -/

/-- `YELLOW16:2` — pointwise `f ≤ g` in a `SubRelStr` `S` of `L` implies `f ≤ g` in `L`. -/
theorem th2 {X : TarskiSet.{u}} {L S : ORDERS_2.RelStr.{u}}
    (hsub : YELLOW_0.isSubRelStr L S) {f g : TarskiSet.{u}}
    (hle : YELLOW_2.funcLe X S f g) : YELLOW_2.funcLe X L f g := by
  intro i hi
  obtain ⟨a, b, ha, hb, hfa, hgb, hab⟩ := hle i hi
  exact ⟨a, b, hsub.1 a ha, hsub.1 b hb, hfa, hgb, hsub.2 _ hab⟩

/-- `YELLOW16:3` — for a full `SubRelStr` `S` of `L`, pointwise `f ≤ g` in `L` implies `f ≤ g` in `S`. -/
theorem th3 {X : TarskiSet.{u}} {L S : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hfull : YELLOW_0.isFull L S) {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X S.carrier) (hg : FUNCT_2.isFunctionOf g X S.carrier)
    (hle : YELLOW_2.funcLe X L f g) : YELLOW_2.funcLe X S f g := by
  intro i hi
  obtain ⟨a, b, _, _, hfa, hgb, hab⟩ := hle i hi
  have haS : a ∈ S.carrier := hfa ▸ FUNCT_2.th5 hf hSne hi
  have hbS : b ∈ S.carrier := hgb ▸ FUNCT_2.th5 hg hSne hi
  exact ⟨a, b, haS, hbS, hfa, hgb, full_le hfull haS hbS hab⟩

/-- Cluster registration: existence of a directed-sups-preserving monotone function `S → T`
(constant map). -/
theorem reg_exists_dsp_monotone {S T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTr : ORDERS_2.isReflexive T)
    (hTa : ORDERS_2.isAntisymmetric T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving S T f ∧ ORDERS_3.isMonotone S T f := by
  obtain ⟨t, ht⟩ := XBOOLE_0.th7 hTne
  let f := FUNCOP_1.mapsTo S.carrier t
  have hf : FUNCT_2.isFunctionOf f S.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction S.carrier t) (FUNCOP_1.th13 S.carrier t).1
      (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction S.carrier t).2).mp hz
        rw [FUNCOP_1.th7 ((FUNCOP_1.th13 S.carrier t).1 ▸ hx)]; exact ht)
  refine ⟨f, hf, ?_, fun x y hx hy _ => by rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]; exact hTr t ht⟩
  intro D hDsub hDne _ hexD
  have him : RELAT_1.image f D = TARSKI.singleton t := by
    apply TARSKI.th1; intro z
    rw [RELAT_1.def13, TARSKI.def1]
    constructor
    · rintro ⟨x, hxz, hxD⟩
      have hzeq : z = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxz).2
      rw [hzeq, FUNCOP_1.th7 (hDsub x hxD)]
    · intro hzt; rw [hzt]
      obtain ⟨x, hxD⟩ := XBOOLE_0.th7 hDne
      exact ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCOP_1.th13 S.carrier t).1.symm ▸ hDsub x hxD, (FUNCOP_1.th7 (hDsub x hxD)).symm⟩, hxD⟩
  rw [him, FUNCOP_1.th7 (YELLOW_0.def9 hexD).1]
  have hex : YELLOW_0.exSupOf (TARSKI.singleton t) T :=
    ⟨t, ht, fun b _ hb => (by rw [(TARSKI.def1 t b).mp hb]; exact hTr t ht),
      fun b hb hle => hle t ht ((TARSKI.def1 t t).mpr rfl),
      fun c hc h1 h2 => hTa c t hc ht (h2 t ht (fun b _ hb => (by rw [(TARSKI.def1 t b).mp hb]; exact hTr t ht)))
        (h1 t ht ((TARSKI.def1 t t).mpr rfl))⟩
  exact ⟨hex, (YELLOW_0.def9 hex).2.2.2 t ht (fun b _ hb => (by rw [(TARSKI.def1 t b).mp hb]; exact hTr t ht))
    (fun b hb hle => hle t ht ((TARSKI.def1 t t).mpr rfl)) |>.symm⟩

/-- `YELLOW16:4` — if `f` is idempotent and `rng g ⊆ rng f` and `rng g ⊆ dom f`, then `g * f = g`
(in Mizar composition order: `f * g = g`, i.e., `RELAT_1.comp g f = g`). -/
theorem th4 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hid : QUANTAL1.isIdempotent f)
    (hrf : RELAT_1.rng g ⊆ RELAT_1.rng f) (hrd : RELAT_1.rng g ⊆ RELAT_1.dom f) :
    RELAT_1.comp g f = g := by
  have hdom : RELAT_1.dom (RELAT_1.comp g f) = RELAT_1.dom g := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff, RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩; obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 g f x z).mp hxz; exact ⟨y, hxy⟩
    · rintro ⟨y, hxy⟩
      have hydf : y ∈ RELAT_1.dom f := hrd y ((RELAT_1.rng_iff g y).mpr ⟨x, hxy⟩)
      exact ⟨FUNCT_1.apply f y, (RELAT_1.def8 g f x _).mpr ⟨y, hxy, (FUNCT_1.th1 hf.2).mpr ⟨hydf, rfl⟩⟩⟩
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hg hf) hg hdom (fun x hx => ?_)
  have hxg : x ∈ RELAT_1.dom g := hdom ▸ hx
  rw [FUNCT_1.th13 hg.2 hf.2 hxg]
  have hgx_rf : FUNCT_1.apply g x ∈ RELAT_1.rng f := hrf _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hxg, rfl⟩)
  obtain ⟨z, hz, hfz⟩ := (FUNCT_1.def3 hf.2).mp hgx_rf
  rw [hfz, ← FUNCT_1.th13 hf.2 hf.2 hz, hid]

/-- Cluster registration: existence of an idempotent function `S → S` (identity map). -/
theorem reg_exists_idempotent (S : STRUCT_0.OneSorted.{u}) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier S.carrier ∧ QUANTAL1.isIdempotent f :=
  ⟨RELAT_1.id S.carrier,
   FUNCT_2.functionOf_of (FUNCT_1.id_isFunction S.carrier) (RELAT_1.th45 (X := S.carrier)).1
     (by rw [(RELAT_1.th45 (X := S.carrier)).2]),
   FUNCT_1.th2 id_fn (FUNCT_1.id_isFunction S.carrier) id_dom (fun x hx => by
     have hxS : x ∈ S.carrier := (RELAT_1.th45 (X := S.carrier)).1 ▸ (id_dom ▸ hx)
     rw [FUNCT_1.th13 (FUNCT_1.id_isFunction S.carrier).2 (FUNCT_1.id_isFunction S.carrier).2 ((RELAT_1.th45 (X := S.carrier)).1.symm ▸ hxS),
         FUNCT_1.th18 hxS, FUNCT_1.th18 hxS])⟩
where
  id_fn := FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction S.carrier) (FUNCT_1.id_isFunction S.carrier)
  id_dom : RELAT_1.dom (RELAT_1.comp (RELAT_1.id S.carrier) (RELAT_1.id S.carrier)) =
      RELAT_1.dom (RELAT_1.id S.carrier) := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff, (RELAT_1.th45 (X := S.carrier)).1]
    constructor
    · rintro ⟨z, hxz⟩; obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 _ _ x z).mp hxz
      exact ((RELAT_1.def10 S.carrier x y).mp hxy).1
    · intro hx; exact ⟨x, (RELAT_1.def8 _ _ x x).mpr ⟨x, (RELAT_1.def10 S.carrier x x).mpr ⟨hx, rfl⟩,
        (RELAT_1.def10 S.carrier x x).mpr ⟨hx, rfl⟩⟩⟩

/-- `YELLOW16:5` — a non-empty directed-sups-inheriting full `SubRelStr` of an up-complete
poset is up-complete. -/
theorem th5 {L S : ORDERS_2.RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting L S) :
    WAYBEL_0.isUpComplete S := by
  have hSr : ORDERS_2.isReflexive S := fun x hx =>
    full_le hfull hx hx (hLP.1 x (hsub.1 x hx))
  have hSa : ORDERS_2.isAntisymmetric S := fun x y hx hy hxy hyx =>
    hLP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)
  refine (WAYBEL_0.th75 hSr hSa).mpr fun D hDsub hDne hDdir => ?_
  have hDsubL : D ⊆ L.carrier := fun x hx => hsub.1 x (hDsub x hx)
  have hDdirL : WAYBEL_0.isDirected L D := fun a b _ _ ha hb => by
    obtain ⟨c, hcS, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨c, hsub.1 c hcS, hcD, hsub.2 _ hac, hsub.2 _ hbc⟩
  have hexL : YELLOW_0.exSupOf D L := (WAYBEL_0.th75 hLP.1 hLP.2.2).mp hLup D hDsubL hDne hDdirL
  have hsupS : YELLOW_0.sup D L ∈ S.carrier := hdsi D hDsub hDdir hDne hexL
  have hsupL := YELLOW_0.def9 hexL
  refine ⟨YELLOW_0.sup D L, hsupS,
    fun b hb hbD => full_le hfull hb hsupS (hsupL.2.1 b (hsub.1 b hb) hbD),
    fun b hb hble => full_le hfull hsupS hb (hsupL.2.2.1 b (hsub.1 b hb) (fun x _ hxD => hsub.2 _ (hble x (hDsub x hxD) hxD))),
    fun c hc h1 h2 => hSa c _ hc hsupS (h2 _ hsupS (fun b hb hbD => full_le hfull hb hsupS (hsupL.2.1 b (hsub.1 b hb) hbD)))
      (full_le hfull hsupS hc (hsupL.2.2.1 c (hsub.1 c hc) (fun x _ hxD => hsub.2 _ (h1 x (hDsub x hxD) hxD))))⟩

/-- `YELLOW16:6` — for an idempotent directed-sups-preserving self-map `f` on an up-complete
poset `L`, `Image L f` is `directed-sups-inheriting`. -/
theorem th6 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (_hLP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hid : QUANTAL1.isIdempotent f)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L f) :
    WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L f) := by
  have hdomf : RELAT_1.dom f = L.carrier := FUNCT_2.functionOf_dom_eq hf hLne
  intro D hDsub hDdir hDne hexD
  have hDsubL : D ⊆ L.carrier := fun y hy => by
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp (hDsub y hy)
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hDdirL : WAYBEL_0.isDirected L D := fun a b _ _ ha hb => by
    obtain ⟨c, hcI, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨c, hDsubL c hcD, hcD, ((XBOOLE_0.def4 _ _ _).mp hac).1, ((XBOOLE_0.def4 _ _ _).mp hbc).1⟩
  have hpres := hdsp D hDsubL hDne hDdirL hexD
  have hfD_eq : RELAT_1.image f D = D := by
    apply TARSKI.th1; intro y
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨x, hxy, hxD⟩
      have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
      obtain ⟨z, hz, hfz⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hDsub x hxD)
      have hfx : FUNCT_1.apply f x = x := by rw [hfz, ← FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hz, hid]
      rw [hyeq, hfx]; exact hxD
    · intro hyD
      obtain ⟨z, hz, hfz⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hDsub y hyD)
      have hfy : FUNCT_1.apply f y = y := by rw [hfz, ← FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hz, hid]
      exact ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hDsubL y hyD, hfy.symm⟩, hyD⟩
  rw [hfD_eq] at hpres
  change YELLOW_0.sup D L ∈ RELAT_1.rng f
  rw [hpres.2]
  exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨YELLOW_0.sup D L, hdomf.symm ▸ (YELLOW_0.def9 hexD).1, rfl⟩

/-- `YELLOW16:7` — if `S` is a `SubRelStr` of `T` and `f : T → S` satisfies `f * incl(S, T) = id S`,
then `f` is an idempotent function `T → T`. -/
theorem th7 {T S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : YELLOW_0.isSubRelStr T S) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hcomp : RELAT_1.comp (RELAT_1.id S.carrier) f = RELAT_1.id S.carrier) :
    FUNCT_2.isFunctionOf f T.carrier T.carrier ∧ QUANTAL1.isIdempotent f := by
  have hfT : FUNCT_2.isFunctionOf f T.carrier T.carrier :=
    FUNCT_2.functionOf_of hf.1.1 (FUNCT_2.functionOf_dom_eq hf hSne)
      (fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact hsub.1 y (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2)
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hff_fn := comp_isFunctionOf hTne hTne hfT hfT
  have hff_dom : RELAT_1.dom (RELAT_1.comp f f) = T.carrier := FUNCT_2.functionOf_dom_eq hff_fn hTne
  refine ⟨hfT, FUNCT_1.th2 hff_fn.1.1 hfT.1.1 (hff_dom.trans hdomf.symm) (fun x hx => ?_)⟩
  have hxT : x ∈ T.carrier := hff_dom ▸ hx
  have hfxS : FUNCT_1.apply f x ∈ S.carrier := FUNCT_2.th5 hf hSne hxT
  rw [FUNCT_1.th13 hfT.1.1.2 hfT.1.1.2 (hdomf.symm ▸ hxT)]
  have h1 := congrArg (fun k => FUNCT_1.apply k (FUNCT_1.apply f x)) hcomp
  rw [FUNCT_1.th13 (FUNCT_1.id_isFunction S.carrier).2 hf.1.1.2 ((RELAT_1.th45 (X := S.carrier)).1.symm ▸ hfxS),
      FUNCT_1.th18 hfxS] at h1
  exact h1

/-- `YELLOW16:def 1` — `f is_a_retraction_of T, S`. -/
def isRetractionOf (f : TarskiSet.{u}) (T S : ORDERS_2.RelStr.{u}) : Prop :=
  FUNCT_2.isFunctionOf f T.carrier S.carrier ∧
  WAYBEL_0.isDirectedSupsPreserving T S f ∧
  RELAT_1.restrict f S.carrier = RELAT_1.id S.carrier ∧
  YELLOW_0.isSubRelStr T S ∧ YELLOW_0.isFull T S ∧ WAYBEL_0.isDirectedSupsInheriting T S

/-- `YELLOW16:def 2` — `f is_an_UPS_retraction_of T, S`. -/
def isUPSRetractionOf (f : TarskiSet.{u}) (T S : ORDERS_2.RelStr.{u}) : Prop :=
  FUNCT_2.isFunctionOf f T.carrier S.carrier ∧
  WAYBEL_0.isDirectedSupsPreserving T S f ∧
  ∃ g, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧
    WAYBEL_0.isDirectedSupsPreserving S T g ∧
    RELAT_1.comp g f = RELAT_1.id S.carrier

/-- `YELLOW16:def 3` — `S is_a_retract_of T`. -/
def isRetractOf (S T : ORDERS_2.RelStr.{u}) : Prop :=
  ∃ f, isRetractionOf f T S

/-- `YELLOW16:def 4` — `S is_an_UPS_retract_of T`. -/
def isUPSRetractOf (S T : ORDERS_2.RelStr.{u}) : Prop :=
  ∃ f, isUPSRetractionOf f T S

/-- `YELLOW16:8` — if `f is_a_retraction_of T, S`, then `f * incl(S, T) = id S`. -/
theorem th8 {S T : ORDERS_2.RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    RELAT_1.comp (RELAT_1.id S.carrier) f = RELAT_1.id S.carrier := by
  have ⟨hf, _, hrest, hsub, _, _⟩ := hret
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hdom : RELAT_1.dom (RELAT_1.comp (RELAT_1.id S.carrier) f) = S.carrier := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩; obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 _ f x z).mp hxz
      exact ((RELAT_1.def10 S.carrier x y).mp hxy).1
    · intro hx; exact ⟨FUNCT_1.apply f x, (RELAT_1.def8 _ f x _).mpr
        ⟨x, (RELAT_1.def10 S.carrier x x).mpr ⟨hx, rfl⟩,
          (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hsub.1 x hx, rfl⟩⟩⟩
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction S.carrier) hf.1.1)
    (FUNCT_1.id_isFunction S.carrier) (hdom.trans (RELAT_1.th45 (X := S.carrier)).1.symm) (fun x hx => ?_)
  have hxS : x ∈ S.carrier := hdom ▸ hx
  rw [FUNCT_1.th13 (FUNCT_1.id_isFunction S.carrier).2 hf.1.1.2 ((RELAT_1.th45 (X := S.carrier)).1.symm ▸ hxS),
      FUNCT_1.th18 hxS]
  have h1 := congrArg (fun k => FUNCT_1.apply k x) hrest
  rwa [FUNCT_1.th49 hf.1.1.2 hxS, FUNCT_1.th18 hxS] at h1

/-- `YELLOW16:9` — every retraction `f` of `T, S` (with `T` up-complete) is an UPS-retraction. -/
theorem th9 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    isUPSRetractionOf f T S := by
  have ⟨hf, hfdsp, _, hsub, hfull, hdsi⟩ := hret
  have hincl : FUNCT_2.isFunctionOf (RELAT_1.id S.carrier) S.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction S.carrier) (RELAT_1.th45 (X := S.carrier)).1
      (by rw [(RELAT_1.th45 (X := S.carrier)).2]; exact hsub.1)
  have hincl_dsp : WAYBEL_0.isDirectedSupsPreserving S T (RELAT_1.id S.carrier) := by
    intro D hDsub hDne hDdir hexDS
    have him : RELAT_1.image (RELAT_1.id S.carrier) D = D := by
      apply TARSKI.th1; intro y
      rw [RELAT_1.def13]
      exact ⟨fun ⟨x, hxy, hxD⟩ => ((RELAT_1.def10 S.carrier x y).mp hxy).2 ▸ hxD,
        fun hyD => ⟨y, (RELAT_1.def10 S.carrier y y).mpr ⟨hDsub y hyD, rfl⟩, hyD⟩⟩
    have hDsubT : D ⊆ T.carrier := fun x hx => hsub.1 x (hDsub x hx)
    have hDdirT : WAYBEL_0.isDirected T D := fun a b _ _ ha hb => by
      obtain ⟨c, hcS, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
      exact ⟨c, hsub.1 c hcS, hcD, hsub.2 _ hac, hsub.2 _ hbc⟩
    have hexDT : YELLOW_0.exSupOf D T := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup D hDsubT hDne hDdirT
    have hsupTS : YELLOW_0.sup D T ∈ S.carrier := hdsi D hDsub hDdir hDne hexDT
    have hsupDS := YELLOW_0.def9 hexDS
    have hsupDT := YELLOW_0.def9 hexDT
    have hSa : ORDERS_2.isAntisymmetric S := fun x y hx hy hxy hyx =>
      hTP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)
    have heq : YELLOW_0.sup D T = YELLOW_0.sup D S := by
      refine hSa _ _ hsupTS hsupDS.1 ?_ ?_
      · exact full_le hfull hsupTS hsupDS.1
          (hsupDT.2.2.1 _ (hsub.1 _ hsupDS.1) (fun b _ hbD => hsub.2 _ (hsupDS.2.1 b (hDsub b hbD) hbD)))
      · exact hsupDS.2.2.1 _ hsupTS (fun b hb hbD => full_le hfull hb hsupTS (hsupDT.2.1 b (hsub.1 b hb) hbD))
    rw [him, FUNCT_1.th18 hsupDS.1, ← heq]
    exact ⟨hexDT, rfl⟩
  exact ⟨hf, hfdsp, RELAT_1.id S.carrier, hincl, hincl_dsp, th8 hSne hret⟩

/-- `YELLOW16:10` — if `f is_a_retraction_of T, S`, then `rng f = S.carrier`. -/
theorem th10 {S T : ORDERS_2.RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    RELAT_1.rng f = S.carrier := by
  have ⟨hf, _, hrest, hsub, _, _⟩ := hret
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  apply TARSKI.th1; intro y
  constructor
  · intro hy; obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  · intro hyS
    have h1 := congrArg (fun k => FUNCT_1.apply k y) hrest
    rw [FUNCT_1.th49 hf.1.1.2 hyS, FUNCT_1.th18 hyS] at h1
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨y, hdomf.symm ▸ hsub.1 y hyS, h1.symm⟩

/-- `YELLOW16:11` — if `f is_an_UPS_retraction_of T, S`, then `rng f = S.carrier`. -/
theorem th11 {S T : ORDERS_2.RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hret : isUPSRetractionOf f T S) :
    RELAT_1.rng f = S.carrier := by
  obtain ⟨hf, _, g, hg, _, hgf⟩ := hret
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hdomg : RELAT_1.dom g = S.carrier := FUNCT_2.functionOf_dom_eq hg hTne
  apply TARSKI.th1; intro y
  constructor
  · intro hy; obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  · intro hyS
    have h1 := congrArg (fun k => FUNCT_1.apply k y) hgf
    rw [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hyS), FUNCT_1.th18 hyS] at h1
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨FUNCT_1.apply g y, hdomf.symm ▸ FUNCT_2.th5 hg hTne hyS, h1.symm⟩

/-- `YELLOW16:12` — if `f is_a_retraction_of T, S`, then `f` is an idempotent function `T → T`. -/
theorem th12 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    FUNCT_2.isFunctionOf f T.carrier T.carrier ∧ QUANTAL1.isIdempotent f :=
  th7 hTne hSne hret.2.2.2.1 hret.1 (th8 hSne hret)

/-- `YELLOW16:13` — if `f is_a_retraction_of T, S`, then `Image T f = S`. -/
theorem th13 {S T : ORDERS_2.RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    YELLOW_2.Image T f = S := by
  have hrng := th10 hSne hret
  have hfull := hret.2.2.2.2.1
  have hcar : (YELLOW_2.Image T f).carrier = S.carrier := hrng
  have hIfull : YELLOW_0.isFull T (YELLOW_2.Image T f) :=
    (YELLOW_0.def15 (fun y hy => hret.2.2.2.1.1 y (hrng ▸ hy))).2.1
  exact YELLOW_0.th57 hIfull hfull hcar

/-- `YELLOW16:14` — if `T` is an up-complete poset and `f is_a_retraction_of T, S`, then
`f : T → T` is a directed-sups-preserving projection. -/
theorem th14 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {f : TarskiSet.{u}} (hret : isRetractionOf f T S) :
    WAYBEL_0.isDirectedSupsPreserving T T f ∧ WAYBEL_1.isProjection T f := by
  have ⟨hf, hfdsp, _, hsub, hfull, hdsi⟩ := hret
  have ⟨hfT, hid⟩ := th12 hSne hTne hret
  have hSr : ORDERS_2.isReflexive S := fun x hx =>
    full_le hfull hx hx (hTP.1 x (hsub.1 x hx))
  have hSa : ORDERS_2.isAntisymmetric S := fun x y hx hy hxy hyx =>
    hTP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)
  have hfmonS : ORDERS_3.isMonotone T S f := WAYBEL17.th3 hTP.1 hTP.2.2 hSne hf hfdsp
  have hfmonT : ORDERS_3.isMonotone T T f := fun x y hx hy hxy => hsub.2 _ (hfmonS x y hx hy hxy)
  have hfdspT : WAYBEL_0.isDirectedSupsPreserving T T f := by
    intro D hDsub hDne hDdir hexD
    have h1 := hfdsp D hDsub hDne hDdir hexD
    have hfDsub : RELAT_1.image f D ⊆ S.carrier := fun y hy => by
      obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 f D y).mp hy
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
    have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
    have hfDne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDne
      exact mem_ne ((RELAT_1.def13 f D _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hDsub x hx, rfl⟩, hx⟩)
    have hfDdirS : WAYBEL_0.isDirected S (RELAT_1.image f D) := by
      intro a b _ _ ha hb
      obtain ⟨x, hxa, hxD⟩ := (RELAT_1.def13 f D a).mp ha
      obtain ⟨y, hyb, hyD⟩ := (RELAT_1.def13 f D b).mp hb
      have haeq : a = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxa).2
      have hbeq : b = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyb).2
      obtain ⟨z, hzT, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hxD) (hDsub y hyD) hxD hyD
      exact ⟨FUNCT_1.apply f z, FUNCT_2.th5 hf hSne hzT,
        (RELAT_1.def13 f D _).mpr ⟨z, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hzT, rfl⟩, hzD⟩,
        haeq ▸ hfmonS x z (hDsub x hxD) hzT hxz, hbeq ▸ hfmonS y z (hDsub y hyD) hzT hyz⟩
    have hfDdirT : WAYBEL_0.isDirected T (RELAT_1.image f D) := fun a b _ _ ha hb => by
      obtain ⟨c, hcS, hcD, hac, hbc⟩ := hfDdirS a b (hfDsub a ha) (hfDsub b hb) ha hb
      exact ⟨c, hsub.1 c hcS, hcD, hsub.2 _ hac, hsub.2 _ hbc⟩
    have hexT : YELLOW_0.exSupOf (RELAT_1.image f D) T :=
      (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ (fun y hy => hsub.1 y (hfDsub y hy)) hfDne hfDdirT
    have hsupTS : YELLOW_0.sup (RELAT_1.image f D) T ∈ S.carrier := hdsi _ hfDsub hfDdirS hfDne hexT
    have hsupDS := YELLOW_0.def9 h1.1
    have hsupDT := YELLOW_0.def9 hexT
    have heq : YELLOW_0.sup (RELAT_1.image f D) T = YELLOW_0.sup (RELAT_1.image f D) S := by
      refine hSa _ _ hsupTS hsupDS.1 ?_ ?_
      · exact full_le hfull hsupTS hsupDS.1
          (hsupDT.2.2.1 _ (hsub.1 _ hsupDS.1) (fun b _ hbD => hsub.2 _ (hsupDS.2.1 b (hfDsub b hbD) hbD)))
      · exact hsupDS.2.2.1 _ hsupTS (fun b hb hbD => full_le hfull hb hsupTS (hsupDT.2.1 b (hsub.1 b hb) hbD))
    rw [heq, h1.2]; exact ⟨hexT, rfl⟩
  exact ⟨hfdspT, hid, hfmonT⟩

/-- `YELLOW16:15` — `f : S → T` is an order isomorphism iff `f` is monotone and has a
monotone two-sided inverse `g : T → S`. -/
theorem th15 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    WAYBEL_0.isIsomorphic S T f ↔
      ORDERS_3.isMonotone S T f ∧
      ∃ g, FUNCT_2.isFunctionOf g T.carrier S.carrier ∧
        ORDERS_3.isMonotone T S g ∧
        RELAT_1.comp g f = RELAT_1.id T.carrier ∧
        RELAT_1.comp f g = RELAT_1.id S.carrier := by
  have hdomf : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  constructor
  · intro hiso
    rcases hiso with ⟨_, _, h11, hfm, hinv_fn, hinv_m⟩ | ⟨hSe, _⟩
    · have ⟨_, hrng, _⟩ := (WAYBEL_0.th66 hSne hTne hf).mp (Or.inl ⟨hSne, hTne, h11, hfm, hinv_fn, hinv_m⟩)
      have hdomi : RELAT_1.dom (FUNCT_1.inv f) = T.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
      refine ⟨hfm, FUNCT_1.inv f, hinv_fn, hinv_m, ?_, ?_⟩
      · have hcfn := comp_isFunctionOf hSne hTne hinv_fn hf
        refine FUNCT_1.th2 hcfn.1.1 (FUNCT_1.id_isFunction T.carrier)
          ((FUNCT_2.functionOf_dom_eq hcfn hTne).trans (RELAT_1.th45 (X := T.carrier)).1.symm) (fun y hy => ?_)
        have hyT : y ∈ T.carrier := FUNCT_2.functionOf_dom_eq hcfn hTne ▸ hy
        rw [FUNCT_1.th13 hinv_fn.1.1.2 hf.1.1.2 (hdomi.symm ▸ hyT), FUNCT_1.th18 hyT]
        exact (FUNCT_1.th35 hf.1.1 h11 (hrng.symm ▸ hyT)).1
      · have hcfn := comp_isFunctionOf hTne hSne hf hinv_fn
        refine FUNCT_1.th2 hcfn.1.1 (FUNCT_1.id_isFunction S.carrier)
          ((FUNCT_2.functionOf_dom_eq hcfn hSne).trans (RELAT_1.th45 (X := S.carrier)).1.symm) (fun x hx => ?_)
        have hxS : x ∈ S.carrier := FUNCT_2.functionOf_dom_eq hcfn hSne ▸ hx
        rw [FUNCT_1.th13 hf.1.1.2 hinv_fn.1.1.2 (hdomf.symm ▸ hxS), FUNCT_1.th18 hxS]
        exact (FUNCT_1.th34 hf.1.1 h11 (hdomf.symm ▸ hxS)).1
    · exact False.elim (hSne hSe)
  · rintro ⟨hfm, g, hg, hgm, hgf, hfg⟩
    have hdomg : RELAT_1.dom g = T.carrier := FUNCT_2.functionOf_dom_eq hg hSne
    have h11 : FUNCT_1.isOneToOne f := fun x1 x2 hx1 hx2 heq => by
      have hx1S : x1 ∈ S.carrier := hdomf ▸ hx1
      have hx2S : x2 ∈ S.carrier := hdomf ▸ hx2
      have h1 := congrArg (fun k => FUNCT_1.apply k x1) hfg
      have h2 := congrArg (fun k => FUNCT_1.apply k x2) hfg
      rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 hx1, FUNCT_1.th18 hx1S] at h1
      rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 hx2, FUNCT_1.th18 hx2S] at h2
      rw [← h1, heq, h2]
    have hrng : RELAT_1.rng f = T.carrier := by
      apply TARSKI.th1; intro y
      constructor
      · intro hy; obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
      · intro hyT
        have h1 := congrArg (fun k => FUNCT_1.apply k y) hgf
        rw [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hyT), FUNCT_1.th18 hyT] at h1
        exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨FUNCT_1.apply g y, hdomf.symm ▸ FUNCT_2.th5 hg hSne hyT, h1.symm⟩
    have hinv_eq : FUNCT_1.inv f = g := by
      have hdomi : RELAT_1.dom (FUNCT_1.inv f) = T.carrier := (RELAT_1.th20 (R := f)).1.symm.trans hrng
      refine FUNCT_1.th2 (FUNCT_1.inv_isFunction hf.1.1 h11) hg.1.1 (hdomi.trans hdomg.symm) (fun y hy => ?_)
      have hyT : y ∈ T.carrier := hdomi ▸ hy
      have hgyS : FUNCT_1.apply g y ∈ S.carrier := FUNCT_2.th5 hg hSne hyT
      have hfgy : FUNCT_1.apply f (FUNCT_1.apply g y) = y := by
        have h1 := congrArg (fun k => FUNCT_1.apply k y) hgf
        rwa [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hyT), FUNCT_1.th18 hyT] at h1
      have h34 := (FUNCT_1.th34 hf.1.1 h11 (hdomf.symm ▸ hgyS)).1
      rwa [hfgy] at h34
    exact Or.inl ⟨hSne, hTne, h11, hfm, hinv_eq.symm ▸ hg, hinv_eq.symm ▸ hgm⟩

/-- `YELLOW16:16` — `S, T are_isomorphic` iff there exist monotone two-sided inverses `f : S → T`, `g : T → S`. -/
theorem th16 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_1.areIsomorphic S T ↔
      ∃ f g, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
        FUNCT_2.isFunctionOf g T.carrier S.carrier ∧
        ORDERS_3.isMonotone S T f ∧ ORDERS_3.isMonotone T S g ∧
        RELAT_1.comp g f = RELAT_1.id T.carrier ∧
        RELAT_1.comp f g = RELAT_1.id S.carrier := by
  constructor
  · rintro ⟨f, hf, hiso⟩
    obtain ⟨hfm, g, hg, hgm, hgf, hfg⟩ := (th15 hSne hTne hf).mp hiso
    exact ⟨f, g, hf, hg, hfm, hgm, hgf, hfg⟩
  · rintro ⟨f, g, hf, hg, hfm, hgm, hgf, hfg⟩
    exact ⟨f, hf, (th15 hSne hTne hf).mpr ⟨hfm, g, hg, hgm, hgf, hfg⟩⟩

/-- `YELLOW16:17` — isomorphic up-complete posets are UPS-retracts of each other. -/
theorem th17 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T)
    (hiso : WAYBEL_1.areIsomorphic S T) :
    isUPSRetractOf S T ∧ isUPSRetractOf T S := by
  obtain ⟨f, hf, hfiso⟩ := hiso
  have ⟨hfm, g, hg, hgm, hgf, hfg⟩ := (th15 hSne hTne hf).mp hfiso
  have hgiso : WAYBEL_0.isIsomorphic T S g := (th15 hTne hSne hg).mpr ⟨hgm, f, hf, hfm, hfg, hgf⟩
  have hfdsp : WAYBEL_0.isDirectedSupsPreserving S T f := fun D hD _ _ hex =>
    (WAYBEL13.th20 hSne hTne hSP.2.2 hTP.2.2 hf hfiso).2 D hD hex
  have hgdsp : WAYBEL_0.isDirectedSupsPreserving T S g := fun D hD _ _ hex =>
    (WAYBEL13.th20 hTne hSne hTP.2.2 hSP.2.2 hg hgiso).2 D hD hex
  exact ⟨⟨g, hg, hgdsp, f, hf, hfdsp, hfg⟩, ⟨f, hf, hfdsp, g, hg, hgdsp, hgf⟩⟩

/-- `YELLOW16:18` — for monotone `f : T → S` and `g : S → T` with `f * g = id S`,
`h = g * f` is a projection on `T` with `h | Image h = id (Image h)` and `S ≅ Image h`. -/
theorem th18 {T S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hfm : ORDERS_3.isMonotone T S f) (hgm : ORDERS_3.isMonotone S T g)
    (hgf : RELAT_1.comp g f = RELAT_1.id S.carrier) :
    let h := RELAT_1.comp f g
    FUNCT_2.isFunctionOf h T.carrier T.carrier ∧
    WAYBEL_1.isProjection T h ∧
    RELAT_1.restrict h (YELLOW_2.Image T h).carrier = RELAT_1.id (YELLOW_2.Image T h).carrier ∧
    WAYBEL_1.areIsomorphic S (YELLOW_2.Image T h) := by
  intro h
  have hhfn : FUNCT_2.isFunctionOf h T.carrier T.carrier := comp_isFunctionOf hSne hTne hf hg
  have hhdom : RELAT_1.dom h = T.carrier := FUNCT_2.functionOf_dom_eq hhfn hTne
  have hfdom : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hgdom : RELAT_1.dom g = S.carrier := FUNCT_2.functionOf_dom_eq hg hTne
  have hfg_pt : ∀ s, s ∈ S.carrier → FUNCT_1.apply f (FUNCT_1.apply g s) = s := fun s hs => by
    rw [← FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hgdom.symm ▸ hs), hgf, FUNCT_1.th18 hs]
  have hid : QUANTAL1.isIdempotent h := by
    have h2fn := comp_isFunctionOf hTne hTne hhfn hhfn
    refine FUNCT_1.th2 h2fn.1.1 hhfn.1.1 ((FUNCT_2.functionOf_dom_eq h2fn hTne).trans hhdom.symm) (fun x hx => ?_)
    have hxT : x ∈ T.carrier := FUNCT_2.functionOf_dom_eq h2fn hTne ▸ hx
    rw [FUNCT_1.th13 hhfn.1.1.2 hhfn.1.1.2 (hhdom.symm ▸ hxT)]
    have h1 : FUNCT_1.apply h x = FUNCT_1.apply g (FUNCT_1.apply f x) := FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfdom.symm ▸ hxT)
    rw [h1, FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfdom.symm ▸ FUNCT_2.th5 hg hTne (FUNCT_2.th5 hf hSne hxT)),
        hfg_pt _ (FUNCT_2.th5 hf hSne hxT)]
  have hhmon : ORDERS_3.isMonotone T T h := comp_monotone hSne hTne hf hg hfm hgm
  have hIsub : (YELLOW_2.Image T h).carrier ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff h y).mp hy; exact (ZFMISC_1.th87.mp (hhfn.1.2 _ hxy)).2
  have hrest : RELAT_1.restrict h (YELLOW_2.Image T h).carrier = RELAT_1.id (YELLOW_2.Image T h).carrier := by
    have hrdom : RELAT_1.dom (RELAT_1.restrict h (YELLOW_2.Image T h).carrier) = (YELLOW_2.Image T h).carrier := by
      apply TARSKI.th1; intro y; rw [RELAT_1.th57, hhdom]
      exact ⟨fun p => p.1, fun hy => ⟨hy, hIsub y hy⟩⟩
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hhfn.1.1) (FUNCT_1.id_isFunction _)
      (hrdom.trans (RELAT_1.th45 (X := _)).1.symm) (fun y hy => ?_)
    have hyI : y ∈ (YELLOW_2.Image T h).carrier := hrdom ▸ hy
    rw [FUNCT_1.th49 hhfn.1.1.2 hyI, FUNCT_1.th18 hyI]
    obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hhfn.1.1.2).mp hyI
    rw [hxy, ← FUNCT_1.th13 hhfn.1.1.2 hhfn.1.1.2 hx, hid]
  have hrng_eq : RELAT_1.rng h = RELAT_1.rng g := by
    apply TARSKI.th1; intro y
    rw [RELAT_1.rng_iff, RELAT_1.rng_iff]
    constructor
    · rintro ⟨x, hxy⟩; obtain ⟨s, _, hsy⟩ := (RELAT_1.def8 f g x y).mp hxy; exact ⟨s, hsy⟩
    · rintro ⟨s, hsy⟩
      have hsS : s ∈ S.carrier := (ZFMISC_1.th87.mp (hg.1.2 _ hsy)).1
      exact ⟨FUNCT_1.apply g s, (RELAT_1.def8 f g _ y).mpr
        ⟨s, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ FUNCT_2.th5 hg hTne hsS, (hfg_pt s hsS).symm⟩, hsy⟩⟩
  have hIne : (YELLOW_2.Image T h).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨t, ht⟩ := XBOOLE_0.th7 hTne
    exact mem_ne ((FUNCT_1.def3 hhfn.1.1.2).mpr ⟨t, hhdom.symm ▸ ht, rfl⟩)
  have hgI : FUNCT_2.isFunctionOf g S.carrier (YELLOW_2.Image T h).carrier :=
    FUNCT_2.functionOf_of hg.1.1 hgdom (fun y hy => by change y ∈ RELAT_1.rng h; rw [hrng_eq]; exact hy)
  have hfI : FUNCT_2.isFunctionOf (RELAT_1.restrict f (YELLOW_2.Image T h).carrier) (YELLOW_2.Image T h).carrier S.carrier := by
    have hdom : RELAT_1.dom (RELAT_1.restrict f (YELLOW_2.Image T h).carrier) = (YELLOW_2.Image T h).carrier := by
      apply TARSKI.th1; intro y; rw [RELAT_1.th57, hfdom]
      exact ⟨fun p => p.1, fun hy => ⟨hy, hIsub y hy⟩⟩
    exact FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hf.1.1) hdom (fun s hs => by
      obtain ⟨y, hys⟩ := (RELAT_1.rng_iff _ s).mp hs
      exact (ZFMISC_1.th87.mp (hf.1.2 _ ((RELAT_1.def11 f _ y s).mp hys).2)).2)
  have hgmI : ORDERS_3.isMonotone S (YELLOW_2.Image T h) g := fun x y hx hy hxy =>
    (XBOOLE_0.def4 _ _ _).mpr ⟨hgm x y hx hy hxy, ZFMISC_1.th87.mpr ⟨FUNCT_2.th5 hgI hIne hx, FUNCT_2.th5 hgI hIne hy⟩⟩
  have hfmI : ORDERS_3.isMonotone (YELLOW_2.Image T h) S (RELAT_1.restrict f (YELLOW_2.Image T h).carrier) := fun x y hx hy hxy => by
    rw [FUNCT_1.th49 hf.1.1.2 hx, FUNCT_1.th49 hf.1.1.2 hy]
    exact hfm x y (hIsub x hx) (hIsub y hy) ((XBOOLE_0.def4 _ _ _).mp hxy).1
  have hcomp1 : RELAT_1.comp (RELAT_1.restrict f (YELLOW_2.Image T h).carrier) g = RELAT_1.id (YELLOW_2.Image T h).carrier := by
    have hc := comp_isFunctionOf hSne hIne hfI hgI
    have hcd := FUNCT_2.functionOf_dom_eq hc hIne
    have hfId := FUNCT_2.functionOf_dom_eq hfI hSne
    refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) (hcd.trans (RELAT_1.th45 (X := _)).1.symm) (fun y hy => ?_)
    have hyI : y ∈ (YELLOW_2.Image T h).carrier := hcd ▸ hy
    rw [FUNCT_1.th13 hfI.1.1.2 hgI.1.1.2 (hfId.symm ▸ hyI), FUNCT_1.th49 hf.1.1.2 hyI, FUNCT_1.th18 hyI]
    have hyrg : y ∈ RELAT_1.rng g := hrng_eq ▸ hyI
    obtain ⟨s, hs, hgs⟩ := (FUNCT_1.def3 hg.1.1.2).mp hyrg
    rw [hgs, hfg_pt s (hgdom ▸ hs)]
  have hcomp2 : RELAT_1.comp g (RELAT_1.restrict f (YELLOW_2.Image T h).carrier) = RELAT_1.id S.carrier := by
    have hc := comp_isFunctionOf hIne hSne hgI hfI
    have hcd := FUNCT_2.functionOf_dom_eq hc hSne
    refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) (hcd.trans (RELAT_1.th45 (X := _)).1.symm) (fun s hs => ?_)
    have hsS : s ∈ S.carrier := hcd ▸ hs
    rw [FUNCT_1.th13 hgI.1.1.2 hfI.1.1.2 (hgdom.symm ▸ hsS), FUNCT_1.th49 hf.1.1.2 (FUNCT_2.th5 hgI hIne hsS),
        FUNCT_1.th18 hsS, hfg_pt s hsS]
  exact ⟨hhfn, ⟨hid, hhmon⟩, hrest, (th16 hSne hIne).mpr ⟨g, _, hgI, hfI, hgmI, hfmI, hcomp1, hcomp2⟩⟩

/-- `YELLOW16:19` — if `f is_an_UPS_retraction_of T, S` (with `T` up-complete poset), then there
exists a directed-sups-preserving projection `h : T → T` which is a retraction onto `Image T h ≅ S`. -/
theorem th19 {T S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hSP : ORDERS_2.isPoset S) (_hTup : WAYBEL_0.isUpComplete T)
    {f : TarskiSet.{u}} (hret : isUPSRetractionOf f T S) :
    ∃ h, FUNCT_2.isFunctionOf h T.carrier T.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving T T h ∧ WAYBEL_1.isProjection T h ∧
      isRetractionOf h T (YELLOW_2.Image T h) ∧ WAYBEL_1.areIsomorphic S (YELLOW_2.Image T h) := by
  obtain ⟨hf, hfdsp, g, hg, hgdsp, hgf⟩ := hret
  have hfm : ORDERS_3.isMonotone T S f := WAYBEL17.th3 hTP.1 hTP.2.2 hSne hf hfdsp
  have hgm : ORDERS_3.isMonotone S T g := WAYBEL17.th3 hSP.1 hSP.2.2 hTne hg hgdsp
  have ⟨hhfn, hhproj, hrest, hiso⟩ := th18 hTne hSne hf hg hfm hgm hgf
  let h := RELAT_1.comp f g
  have hhdsp : WAYBEL_0.isDirectedSupsPreserving T T h := comp_dsp hSne hTne hf hg hfm hfdsp hgdsp
  have hIsub : (YELLOW_2.Image T h).carrier ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff h y).mp hy; exact (ZFMISC_1.th87.mp (hhfn.1.2 _ hxy)).2
  have hIsubR : YELLOW_0.isSubRelStr T (YELLOW_2.Image T h) := (YELLOW_0.def15 hIsub).1
  have hIfull : YELLOW_0.isFull T (YELLOW_2.Image T h) := (YELLOW_0.def15 hIsub).2.1
  have hIdsi : WAYBEL_0.isDirectedSupsInheriting T (YELLOW_2.Image T h) := th6 hTne hTP hhfn hhproj.1 hhdsp
  have hhI : FUNCT_2.isFunctionOf h T.carrier (YELLOW_2.Image T h).carrier :=
    FUNCT_2.functionOf_of hhfn.1.1 (FUNCT_2.functionOf_dom_eq hhfn hTne) (fun _ hy => hy)
  have hhdspI : WAYBEL_0.isDirectedSupsPreserving T (YELLOW_2.Image T h) h := by
    intro D hDsub hDne hDdir hexD
    have h1 := hhdsp D hDsub hDne hDdir hexD
    have hhDsub : RELAT_1.image h D ⊆ (YELLOW_2.Image T h).carrier := fun y hy => by
      obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 h D y).mp hy; exact (RELAT_1.rng_iff h y).mpr ⟨x, hxy⟩
    have hsupI : YELLOW_0.sup (RELAT_1.image h D) T ∈ (YELLOW_2.Image T h).carrier := by
      rw [h1.2]; exact (FUNCT_1.def3 hhfn.1.1.2).mpr ⟨_, (FUNCT_2.functionOf_dom_eq hhfn hTne).symm ▸ (YELLOW_0.def9 hexD).1, rfl⟩
    have hsupT := YELLOW_0.def9 h1.1
    have hIa : ORDERS_2.isAntisymmetric (YELLOW_2.Image T h) := fun x y hx hy hxy hyx =>
      hTP.2.2 x y (hIsub x hx) (hIsub y hy) ((XBOOLE_0.def4 _ _ _).mp hxy).1 ((XBOOLE_0.def4 _ _ _).mp hyx).1
    have hexI : YELLOW_0.exSupOf (RELAT_1.image h D) (YELLOW_2.Image T h) :=
      ⟨_, hsupI,
        fun b hb hbD => (XBOOLE_0.def4 _ _ _).mpr ⟨hsupT.2.1 b (hIsub b hb) hbD, ZFMISC_1.th87.mpr ⟨hb, hsupI⟩⟩,
        fun b hb hble => (XBOOLE_0.def4 _ _ _).mpr
          ⟨hsupT.2.2.1 b (hIsub b hb) (fun x _ hxD => ((XBOOLE_0.def4 _ _ _).mp (hble x (hhDsub x hxD) hxD)).1),
           ZFMISC_1.th87.mpr ⟨hsupI, hb⟩⟩,
        fun c hc h1' h2' => hIa c _ hc hsupI
          (h2' _ hsupI (fun b hb hbD => (XBOOLE_0.def4 _ _ _).mpr ⟨hsupT.2.1 b (hIsub b hb) hbD, ZFMISC_1.th87.mpr ⟨hb, hsupI⟩⟩))
          ((XBOOLE_0.def4 _ _ _).mpr ⟨hsupT.2.2.1 c (hIsub c hc) (fun x _ hxD => ((XBOOLE_0.def4 _ _ _).mp (h1' x (hhDsub x hxD) hxD)).1),
            ZFMISC_1.th87.mpr ⟨hsupI, hc⟩⟩)⟩
    have heq : YELLOW_0.sup (RELAT_1.image h D) (YELLOW_2.Image T h) = YELLOW_0.sup (RELAT_1.image h D) T :=
      (YELLOW_0.def9 hexI).2.2.2 _ hsupI
        (fun b hb hbD => (XBOOLE_0.def4 _ _ _).mpr ⟨hsupT.2.1 b (hIsub b hb) hbD, ZFMISC_1.th87.mpr ⟨hb, hsupI⟩⟩)
        (fun b hb hble => (XBOOLE_0.def4 _ _ _).mpr
          ⟨hsupT.2.2.1 b (hIsub b hb) (fun x _ hxD => ((XBOOLE_0.def4 _ _ _).mp (hble x (hhDsub x hxD) hxD)).1),
           ZFMISC_1.th87.mpr ⟨hsupI, hb⟩⟩) |>.symm
    exact ⟨hexI, heq.trans h1.2⟩
  exact ⟨h, hhfn, hhdsp, hhproj, ⟨hhI, hhdspI, hrest, hIsubR, hIfull, hIdsi⟩, hiso⟩

/-- `YELLOW16:20` — a retract of an up-complete poset is up-complete. -/
theorem th20 {L S : ORDERS_2.RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLup : WAYBEL_0.isUpComplete L)
    (hret : isRetractOf S L) : WAYBEL_0.isUpComplete S := by
  obtain ⟨_, _, _, _, hsub, hfull, hdsi⟩ := hret
  exact th5 hLP hLup hsub hfull hdsi

/-- `YELLOW16:21` — a retract of a complete poset is complete. -/
theorem th21 {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L)
    (hret : isRetractOf S L) : LATTICE3.isCompletePoset S := by
  obtain ⟨f, hretf⟩ := hret
  have hLup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hLP.1 hLP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLC hLP.2.2 D).1
  have ⟨hfL, hid⟩ := th12 hSne hLne hretf
  have ⟨hfdsp, _⟩ := th14 hSne hLne hLP hLup hretf
  have hC := (YELLOW_2.th35 hLne hLP hLC hfL hid hfdsp).2.2
  rwa [th13 hSne hretf] at hC

/-- `YELLOW16:22` — a retract of a continuous complete lattice is continuous. -/
theorem th22 {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L) (hret : isRetractOf S L) :
    WAYBEL_3.isContinuous S := by
  obtain ⟨f, hretf⟩ := hret
  have hLP := hLL.2.2
  have hLup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hLP.1 hLP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLC hLP.2.2 D).1
  have ⟨hfL, _⟩ := th12 hSne hLne hretf
  have ⟨hfdsp, hproj⟩ := th14 hSne hLne hLP hLup hretf
  have hcont := (WAYBEL15.th15 hLne hLL hLC hLcont hfL hproj hfdsp).2.2
  rwa [th13 hSne hretf] at hcont

/-- `YELLOW16:23` — an UPS-retract of an up-complete poset is up-complete. -/
theorem th23 {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hSP : ORDERS_2.isPoset S)
    (hLup : WAYBEL_0.isUpComplete L) (hret : isUPSRetractOf S L) :
    WAYBEL_0.isUpComplete S := by
  obtain ⟨f, hretf⟩ := hret
  obtain ⟨h, hhfn, _, _, hreth, hiso⟩ := th19 hLne hSne hLP hSP hLup hretf
  have hIne : (YELLOW_2.Image L h).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨t, ht⟩ := XBOOLE_0.th7 hLne
    exact mem_ne ((FUNCT_1.def3 hhfn.1.1.2).mpr ⟨t, (FUNCT_2.functionOf_dom_eq hhfn hLne).symm ▸ ht, rfl⟩)
  have hIup : WAYBEL_0.isUpComplete (YELLOW_2.Image L h) := th20 hLP hLup ⟨h, hreth⟩
  have hIP : ORDERS_2.isPoset (YELLOW_2.Image L h) := by
    have ⟨_, _, _, hsub, hfull, _⟩ := hreth
    exact ⟨fun x hx => full_le hfull hx hx (hLP.1 x (hsub.1 x hx)),
      fun x y z hx hy hz hxy hyz => full_le hfull hx hz
        (hLP.2.1 x y z (hsub.1 x hx) (hsub.1 y hy) (hsub.1 z hz) (hsub.2 _ hxy) (hsub.2 _ hyz)),
      fun x y hx hy hxy hyx => hLP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)⟩
  exact WAYBEL13.th30 hIne hSne hIP hSP (by obtain ⟨f', g', hf', hg', hfm', hgm', hgf', hfg'⟩ := (th16 hSne hIne).mp hiso; exact (th16 hIne hSne).mpr ⟨g', f', hg', hf', hgm', hfm', hfg', hgf'⟩) hIup

/-- `YELLOW16:24` — an UPS-retract of a complete poset is complete. -/
theorem th24 {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hSP : ORDERS_2.isPoset S)
    (hLC : LATTICE3.isCompletePoset L) (hret : isUPSRetractOf S L) :
    LATTICE3.isCompletePoset S := by
  obtain ⟨f, hretf⟩ := hret
  have hLup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hLP.1 hLP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLC hLP.2.2 D).1
  obtain ⟨h, hhfn, _, _, hreth, hiso⟩ := th19 hLne hSne hLP hSP hLup hretf
  have hIne : (YELLOW_2.Image L h).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨t, ht⟩ := XBOOLE_0.th7 hLne
    exact mem_ne ((FUNCT_1.def3 hhfn.1.1.2).mpr ⟨t, (FUNCT_2.functionOf_dom_eq hhfn hLne).symm ▸ ht, rfl⟩)
  exact WAYBEL20.th18 hIne hSne (by obtain ⟨f', g', hf', hg', hfm', hgm', hgf', hfg'⟩ := (th16 hSne hIne).mp hiso; exact (th16 hIne hSne).mpr ⟨g', f', hg', hf', hgm', hfm', hfg', hgf'⟩) (th21 hLne hIne hLP hLC ⟨h, hreth⟩)

/-- `YELLOW16:25` — an UPS-retract of a continuous complete lattice is continuous. -/
theorem th25 {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLL : WAYBEL_0.isLATTICE L) (hSP : ORDERS_2.isPoset S)
    (hLC : LATTICE3.isCompletePoset L) (hLcont : WAYBEL_3.isContinuous L)
    (hret : isUPSRetractOf S L) : WAYBEL_3.isContinuous S := by
  obtain ⟨f, hretf⟩ := hret
  have hLP := hLL.2.2
  have hLup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hLP.1 hLP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLC hLP.2.2 D).1
  obtain ⟨h, hhfn, _, _, hreth, hiso⟩ := th19 hLne hSne hLP hSP hLup hretf
  have hIne : (YELLOW_2.Image L h).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨t, ht⟩ := XBOOLE_0.th7 hLne
    exact mem_ne ((FUNCT_1.def3 hhfn.1.1.2).mpr ⟨t, (FUNCT_2.functionOf_dom_eq hhfn hLne).symm ▸ ht, rfl⟩)
  have hIP : ORDERS_2.isPoset (YELLOW_2.Image L h) := by
    have ⟨_, _, _, hsub, hfull, _⟩ := hreth
    exact ⟨fun x hx => full_le hfull hx hx (hLP.1 x (hsub.1 x hx)),
      fun x y z hx hy hz hxy hyz => full_le hfull hx hz
        (hLP.2.1 x y z (hsub.1 x hx) (hsub.1 y hy) (hsub.1 z hz) (hsub.2 _ hxy) (hsub.2 _ hyz)),
      fun x y hx hy hxy hyx => hLP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)⟩
  exact WAYBEL15.th9 hIne hSne hIP hSP (by obtain ⟨f', g', hf', hg', hfm', hgm', hgf', hfg'⟩ := (th16 hSne hIne).mp hiso; exact (th16 hIne hSne).mpr ⟨g', f', hg', hf', hgm', hfm', hfg', hgf'⟩) (th22 hLne hIne hLL hLC hLcont ⟨h, hreth⟩)

/-- `YELLOW16:26` — for a full `SubRelStr` `S` of `L` and `SubRelStr` `R` of `S`,
`R` is full in `S` iff `R` is full in `L`. -/
theorem th26 {L S R : ORDERS_2.RelStr.{u}}
    (_hSsub : YELLOW_0.isSubRelStr L S) (hSfull : YELLOW_0.isFull L S)
    (hRsub : YELLOW_0.isSubRelStr S R) :
    YELLOW_0.isFull S R ↔ YELLOW_0.isFull L R := by
  have hprod : ZFMISC_1.product R.carrier R.carrier ⊆ ZFMISC_1.product S.carrier S.carrier := fun p hp => by
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    exact ZFMISC_1.th87.mpr ⟨hRsub.1 x hx, hRsub.1 y hy⟩
  have hcap : WELLORD1.restrict2 S.InternalRel R.carrier = WELLORD1.restrict2 L.InternalRel R.carrier := by
    apply TARSKI.th1; intro p
    change p ∈ S.InternalRel ∩ ZFMISC_1.product R.carrier R.carrier ↔
      p ∈ L.InternalRel ∩ ZFMISC_1.product R.carrier R.carrier
    rw [XBOOLE_0.def4, XBOOLE_0.def4, hSfull]
    change (p ∈ L.InternalRel ∩ ZFMISC_1.product S.carrier S.carrier ∧ _) ↔ _
    rw [XBOOLE_0.def4]
    exact ⟨fun ⟨⟨hL, _⟩, hR⟩ => ⟨hL, hR⟩, fun ⟨hL, hR⟩ => ⟨⟨hL, hprod p hR⟩, hR⟩⟩
  change R.InternalRel = WELLORD1.restrict2 S.InternalRel R.carrier ↔
    R.InternalRel = WELLORD1.restrict2 L.InternalRel R.carrier
  rw [hcap]

/-- `YELLOW16:27` — transitivity of `directed-sups-inheriting` for full subrelstrs. -/
theorem th27 {L S R : ORDERS_2.RelStr.{u}}
    (hLt : ORDERS_2.isTransitive L)
    (hSsub : YELLOW_0.isSubRelStr L S) (hSfull : YELLOW_0.isFull L S)
    (hSdsi : WAYBEL_0.isDirectedSupsInheriting L S)
    (hRsub : YELLOW_0.isSubRelStr S R)
    (hRdsi : WAYBEL_0.isDirectedSupsInheriting S R) :
    WAYBEL_0.isDirectedSupsInheriting L R := by
  intro D hDsub hDdir hDne hexDL
  have hDsubS : D ⊆ S.carrier := fun x hx => hRsub.1 x (hDsub x hx)
  have hDdirS : WAYBEL_0.isDirected S D := fun a b _ _ ha hb => by
    obtain ⟨c, hcR, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨c, hRsub.1 c hcR, hcD, hRsub.2 _ hac, hRsub.2 _ hbc⟩
  have hsupS : YELLOW_0.sup D L ∈ S.carrier := hSdsi D hDsubS hDdirS hDne hexDL
  have hsupL := YELLOW_0.def9 hexDL
  have hubS : LATTICE3.isSetLEThan S D (YELLOW_0.sup D L) := fun b hb hbD =>
    full_le hSfull hb hsupS (hsupL.2.1 b (hSsub.1 b hb) hbD)
  have hminS : ∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S D b → ORDERS_2.le S (YELLOW_0.sup D L) b := fun b hb hble =>
    full_le hSfull hsupS hb (hsupL.2.2.1 b (hSsub.1 b hb) (fun x _ hxD => hSsub.2 _ (hble x (hDsubS x hxD) hxD)))
  have hexDS : YELLOW_0.exSupOf D S :=
    ⟨YELLOW_0.sup D L, hsupS, hubS, hminS, fun c hc h1 h2 =>
      hsupL.2.2.2 c (hSsub.1 c hc)
        (fun x _ hxD => hSsub.2 _ (h1 x (hDsubS x hxD) hxD))
        (fun b hb hble => hLt c (YELLOW_0.sup D L) b (hSsub.1 c hc) hsupL.1 hb
          (hSsub.2 _ (h2 _ hsupS hubS)) (hsupL.2.2.1 b hb hble))⟩
  have hsupeq : YELLOW_0.sup D S = YELLOW_0.sup D L :=
    (YELLOW_0.def9 hexDS).2.2.2 _ hsupS hubS hminS |>.symm
  rw [← hsupeq]
  exact hRdsi D hDsub hDdir hDne hexDS

/-- `YELLOW16:28` — if `S1, S2` are directed-sups-inheriting full `SubRelStr`s of an up-complete
poset `L` and `S1` is a `SubRelStr` of `S2`, then `S1` is a directed-sups-inheriting full `SubRelStr` of `S2`. -/
theorem th28 {L S1 S2 : ORDERS_2.RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLup : WAYBEL_0.isUpComplete L)
    (h1sub : YELLOW_0.isSubRelStr L S1) (h1full : YELLOW_0.isFull L S1)
    (h1dsi : WAYBEL_0.isDirectedSupsInheriting L S1)
    (h2sub : YELLOW_0.isSubRelStr L S2) (h2full : YELLOW_0.isFull L S2)
    (h2dsi : WAYBEL_0.isDirectedSupsInheriting L S2)
    (h12 : YELLOW_0.isSubRelStr S2 S1) :
    YELLOW_0.isFull S2 S1 ∧ WAYBEL_0.isDirectedSupsInheriting S2 S1 := by
  refine ⟨(th26 h2sub h2full h12).mpr h1full, fun D hDsub hDdir hDne hexD2 => ?_⟩
  have hDsubL : D ⊆ L.carrier := fun x hx => h1sub.1 x (hDsub x hx)
  have hDsub2 : D ⊆ S2.carrier := fun x hx => h12.1 x (hDsub x hx)
  have hDdirL : WAYBEL_0.isDirected L D := fun a b _ _ ha hb => by
    obtain ⟨c, hc1, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨c, h1sub.1 c hc1, hcD, h1sub.2 _ hac, h1sub.2 _ hbc⟩
  have hDdir2 : WAYBEL_0.isDirected S2 D := fun a b _ _ ha hb => by
    obtain ⟨c, hc1, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨c, h12.1 c hc1, hcD, h12.2 _ hac, h12.2 _ hbc⟩
  have hexDL : YELLOW_0.exSupOf D L := (WAYBEL_0.th75 hLP.1 hLP.2.2).mp hLup D hDsubL hDne hDdirL
  have hsupL_in2 : YELLOW_0.sup D L ∈ S2.carrier := h2dsi D hDsub2 hDdir2 hDne hexDL
  have hsupL := YELLOW_0.def9 hexDL
  have hsup2 := YELLOW_0.def9 hexD2
  have hsupeq : YELLOW_0.sup D S2 = YELLOW_0.sup D L :=
    hLP.2.2 _ _ (h2sub.1 _ hsup2.1) hsupL.1
      (h2sub.2 _ (hsup2.2.2.1 _ hsupL_in2 (fun b hb hbD => full_le h2full hb hsupL_in2 (hsupL.2.1 b (h2sub.1 b hb) hbD))))
      (hsupL.2.2.1 _ (h2sub.1 _ hsup2.1) (fun b _ hbD => h2sub.2 _ (hsup2.2.1 b (hDsub2 b hbD) hbD)))
  rw [hsupeq]
  exact h1dsi D hDsub hDdir hDne hexDL

/-! ## Section 2: Products (`Def5`, `Lm1`–`Lm2`, `Th29`–`Th39`, Clusters) -/

/-- `YELLOW16:def 5` — `R is Poset-yielding` iff every element of `rng R` encodes a Poset. -/
def isPosetYielding (R : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.rng R → ∃ S : ORDERS_2.RelStr.{u}, x = ORDERS_3.encodeRelStr S ∧ ORDERS_2.isPoset S

/-- Cluster registration: `Poset-yielding` implies `RelStr-yielding` and `reflexive-yielding`. -/
theorem reg_PosetYielding_to_RelStrYielding {R : TarskiSet.{u}} (h : isPosetYielding R) :
    YELLOW_1.isRelStrYielding R ∧ WAYBEL_3.isReflexiveYielding R :=
  ⟨fun x hx => let ⟨S, hS, _⟩ := h x hx; ⟨S, hS⟩,
   fun x hx S hS => by
     obtain ⟨S', hS', hP⟩ := h x hx
     have heq : S = S' := ORDERS_3.encodeRelStr_inj (hS.symm.trans hS')
     rw [heq]; exact hP.1⟩

/-- Cluster registration: `X --> S` is `Poset-yielding` when `S` is a Poset. -/
theorem reg_mapsTo_PosetYielding (X : TarskiSet.{u}) {S : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset S) :
    isPosetYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X _).2).mp hx
  exact ⟨S, FUNCOP_1.th7 ((FUNCOP_1.th13 X _).1 ▸ hi), hP⟩

/-- Cluster registration: existence of a `Poset-yielding` `non-Empty` `ManySortedSet` of `I`. -/
theorem reg_exists_PosetYielding (I : TarskiSet.{u}) :
    ∃ J, PBOOLE.isManySortedSet I J ∧ isPosetYielding J ∧ WAYBEL_3.isNonEmptyYielding J := by
  let B := YELLOW_1.BoolePoset (∅ : TarskiSet.{u})
  have hBP : ORDERS_2.isPoset B :=
    ⟨fun a ha => (YELLOW_1.th2 ha ha).mpr (fun _ h => h),
     fun a b c ha hb hc hab hbc => (YELLOW_1.th2 ha hc).mpr (fun z hz => (YELLOW_1.th2 hb hc).mp hbc z ((YELLOW_1.th2 ha hb).mp hab z hz)),
     fun a b ha hb hab hba => TARSKI.th1 fun z => ⟨(YELLOW_1.th2 ha hb).mp hab z, (YELLOW_1.th2 hb ha).mp hba z⟩⟩
  refine ⟨FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr B),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩,
    reg_mapsTo_PosetYielding I hBP, ?_⟩
  intro x hx R hR
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
  have hRB : R = B := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 ((FUNCOP_1.th13 I _).1 ▸ hi)))
  rw [hRB]; exact mem_ne ((ZFMISC_1.def1 _ (∅ : TarskiSet.{u})).mpr (fun _ h => False.elim (not_mem_empty _ h)))

/-- Helper: for `Poset-yielding` `J` on `I`, `relAt J i` is a Poset. -/
theorem relAt_isPoset {I J i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J) (hi : i ∈ I) :
    ORDERS_2.isPoset (WAYBEL_3.relAt J i) := by
  have hmem : FUNCT_1.apply J i ∈ RELAT_1.rng J :=
    (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hi, rfl⟩
  obtain ⟨S, hS, hP⟩ := hpy _ hmem
  have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R := ⟨S, hS⟩
  have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have heq : WAYBEL_3.relAt J i = S := ORDERS_3.encodeRelStr_inj (hsp.symm.trans hS)
  rw [heq]; exact hP

/-- Helper: for `non-Empty` `Poset-yielding` `J` on `I`, `(relAt J i).carrier ≠ ∅`. -/
theorem relAt_nonempty {I J i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J) (hi : i ∈ I) :
    (WAYBEL_3.relAt J i).carrier ≠ (∅ : TarskiSet.{u}) := by
  have hmem : FUNCT_1.apply J i ∈ RELAT_1.rng J :=
    (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hi, rfl⟩
  obtain ⟨S, hS, _⟩ := hpy _ hmem
  have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R := ⟨S, hS⟩
  have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  exact hne _ hmem (WAYBEL_3.relAt J i) hsp

/-- Cluster registration: `product J` is transitive and antisymmetric (hence a Poset)
for `Poset-yielding` `non-Empty` `J`. -/
theorem reg_product_poset {I J : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (_hne : WAYBEL_3.isNonEmptyYielding J) :
    ORDERS_2.isPoset (YELLOW_1.product I J) := by
  have ⟨hry, hrf⟩ := reg_PosetYielding_to_RelStrYielding hpy
  exact ⟨WAYBEL_3.reg_product_reflexive hms hry hrf,
    WAYBEL_3.th29 hms hry (fun i hi => (relAt_isPoset hms hpy hi).2.1),
    WAYBEL_3.th30 hms hry (fun i hi => (relAt_isPoset hms hpy hi).2.2)⟩

private theorem product_apply_mem {I J f i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hry : YELLOW_1.isRelStrYielding J)
    (hf : f ∈ (YELLOW_1.product I J).carrier) (hi : i ∈ I) :
    FUNCT_1.apply f i ∈ (WAYBEL_3.relAt J i).carrier := by
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
  have hC := (PRALG_1.def13 hms h1s).1
  obtain ⟨f', _, rfl, _, hmem⟩ := (CARD_3.def5 hC.1 f).mp hf
  have hfi := hmem i (hC.2.symm ▸ hi)
  obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 i hi
  have hJi_mem : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hi, rfl⟩
  obtain ⟨R, hR⟩ := hry _ hJi_mem
  have hex : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
  have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hcar : S.carrier = (WAYBEL_3.relAt J i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
  rwa [hSeq, hcar] at hfi

/-- `YELLOW16:Lm1` — if `pi(X, i)` has a sup in `J.i` for every `i ∈ I`, then the pointwise sup
element `f` belongs to `product J` and is the sup of `X` in `product J`. -/
theorem lm1 {I J X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier)
    (hsup : ∀ i, i ∈ I → YELLOW_0.exSupOf (CARD_3.pi X i) (WAYBEL_3.relAt J i)) :
    let f := PBOOLE.msLambda I (fun i => YELLOW_0.sup (CARD_3.pi X i) (WAYBEL_3.relAt J i))
    f ∈ (YELLOW_1.product I J).carrier ∧
    YELLOW_0.exSupOf X (YELLOW_1.product I J) ∧
    YELLOW_0.sup X (YELLOW_1.product I J) = f := by
  intro f
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
  have hfms := PBOOLE.msLambda_isManySortedSet I (fun i => YELLOW_0.sup (CARD_3.pi X i) (WAYBEL_3.relAt J i))
  have hfP : f ∈ (YELLOW_1.product I J).carrier := by
    have hC := (PRALG_1.def13 hms h1s).1
    refine (CARD_3.def5 hC.1 f).mpr ⟨f, hfms.1, rfl, hfms.2.trans hC.2.symm, fun i hi => ?_⟩
    have hiI : i ∈ I := hC.2 ▸ hi
    obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 i hiI
    have hJi_mem : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hiI, rfl⟩
    obtain ⟨R, hR⟩ := hry _ hJi_mem
    have hex : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
    have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hcar : S.carrier = (WAYBEL_3.relAt J i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
    rw [hSeq, hcar, PBOOLE.msLambda_apply _ hiI]
    exact (YELLOW_0.def9 (hsup i hiI)).1
  have hub : LATTICE3.isSetLEThan (YELLOW_1.product I J) X f := by
    intro g hgP hgX
    refine (WAYBEL_3.th28 hms hry hgP hfP).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    have hgi_pi : FUNCT_1.apply g i ∈ CARD_3.pi X i := by
      have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
      obtain ⟨g', hgn, rfl, _, _⟩ := (CARD_3.def5 hC.1 g).mp hgP
      exact (CARD_3.def6 X i _).mpr ⟨g, hgn, hgX, rfl⟩
    exact (YELLOW_0.def9 (hsup i hi)).2.1 _ (product_apply_mem hms hry hgP hi) hgi_pi
  have hmin : ∀ b, b ∈ (YELLOW_1.product I J).carrier → LATTICE3.isSetLEThan (YELLOW_1.product I J) X b →
      ORDERS_2.le (YELLOW_1.product I J) f b := by
    intro b hbP hble
    refine (WAYBEL_3.th28 hms hry hfP hbP).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    refine (YELLOW_0.def9 (hsup i hi)).2.2.1 _ (product_apply_mem hms hry hbP hi) fun y _ hypi => ?_
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hypi
    exact (WAYBEL_3.th28 hms hry (hXsub g hgX) hbP).mp (hble g (hXsub g hgX) hgX) i hi
  have hPa := (reg_product_poset hms hpy hne).2.2
  have hex : YELLOW_0.exSupOf X (YELLOW_1.product I J) :=
    ⟨f, hfP, hub, hmin, fun c hcP h1 h2 => hPa c f hcP hfP (h2 f hfP hub) (hmin c hcP h1)⟩
  exact ⟨hfP, hex, (YELLOW_0.def9 hex).2.2.2 f hfP hub hmin |>.symm⟩

/-- `YELLOW16:Lm2` — dual: if `pi(X, i)` has an inf in `J.i` for every `i ∈ I`, then the pointwise inf
element `f` belongs to `product J` and is the inf of `X` in `product J`. -/
theorem lm2 {I J X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier)
    (hinf : ∀ i, i ∈ I → YELLOW_0.exInfOf (CARD_3.pi X i) (WAYBEL_3.relAt J i)) :
    let f := PBOOLE.msLambda I (fun i => YELLOW_0.inf (CARD_3.pi X i) (WAYBEL_3.relAt J i))
    f ∈ (YELLOW_1.product I J).carrier ∧
    YELLOW_0.exInfOf X (YELLOW_1.product I J) ∧
    YELLOW_0.inf X (YELLOW_1.product I J) = f := by
  intro f
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
  have hfms := PBOOLE.msLambda_isManySortedSet I (fun i => YELLOW_0.inf (CARD_3.pi X i) (WAYBEL_3.relAt J i))
  have hfP : f ∈ (YELLOW_1.product I J).carrier := by
    have hC := (PRALG_1.def13 hms h1s).1
    refine (CARD_3.def5 hC.1 f).mpr ⟨f, hfms.1, rfl, hfms.2.trans hC.2.symm, fun i hi => ?_⟩
    have hiI : i ∈ I := hC.2 ▸ hi
    obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 i hiI
    have hJi_mem : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hiI, rfl⟩
    obtain ⟨R, hR⟩ := hry _ hJi_mem
    have hex : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
    have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hcar : S.carrier = (WAYBEL_3.relAt J i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
    rw [hSeq, hcar, PBOOLE.msLambda_apply _ hiI]
    exact (YELLOW_0.def10 (hinf i hiI)).1
  have hlb : LATTICE3.isLEThan (YELLOW_1.product I J) f X := by
    intro g hgP hgX
    refine (WAYBEL_3.th28 hms hry hfP hgP).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    have hgi_pi : FUNCT_1.apply g i ∈ CARD_3.pi X i := by
      have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
      obtain ⟨g', hgn, rfl, _, _⟩ := (CARD_3.def5 hC.1 g).mp hgP
      exact (CARD_3.def6 X i _).mpr ⟨g, hgn, hgX, rfl⟩
    exact (YELLOW_0.def10 (hinf i hi)).2.1 _ (product_apply_mem hms hry hgP hi) hgi_pi
  have hmax : ∀ b, b ∈ (YELLOW_1.product I J).carrier → LATTICE3.isLEThan (YELLOW_1.product I J) b X →
      ORDERS_2.le (YELLOW_1.product I J) b f := by
    intro b hbP hble
    refine (WAYBEL_3.th28 hms hry hbP hfP).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    refine (YELLOW_0.def10 (hinf i hi)).2.2.1 _ (product_apply_mem hms hry hbP hi) fun y _ hypi => ?_
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hypi
    exact (WAYBEL_3.th28 hms hry hbP (hXsub g hgX)).mp (hble g (hXsub g hgX) hgX) i hi
  have hPa := (reg_product_poset hms hpy hne).2.2
  have hex : YELLOW_0.exInfOf X (YELLOW_1.product I J) :=
    ⟨f, hfP, hlb, hmax, fun c hcP h1 h2 => hPa c f hcP hfP (hmax c hcP h1) (h2 f hfP hlb)⟩
  exact ⟨hfP, hex, (YELLOW_0.def10 hex).2.2.2 f hfP hlb hmax |>.symm⟩

/-- `YELLOW16:29` — `f is_>=_than X` in `product J` iff `∀ i ∈ I, f.i is_>=_than pi(X, i)`. -/
theorem th29 {I J f X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hf : f ∈ (YELLOW_1.product I J).carrier) (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    LATTICE3.isSetLEThan (YELLOW_1.product I J) X f ↔
      ∀ i, i ∈ I → LATTICE3.isSetLEThan (WAYBEL_3.relAt J i) (CARD_3.pi X i) (FUNCT_1.apply f i) := by
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  constructor
  · intro h i hi y _ hypi
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hypi
    exact (WAYBEL_3.th28 hms hry (hXsub g hgX) hf).mp (h g (hXsub g hgX) hgX) i hi
  · intro h g hgP hgX
    refine (WAYBEL_3.th28 hms hry hgP hf).mpr fun i hi => ?_
    have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
    obtain ⟨g', hgn, rfl, _, _⟩ := (CARD_3.def5 hC.1 g).mp hgP
    exact h i hi _ (product_apply_mem hms hry hgP hi) ((CARD_3.def6 X i _).mpr ⟨g, hgn, hgX, rfl⟩)

/-- `YELLOW16:30` — `f is_<=_than X` in `product J` iff `∀ i ∈ I, f.i is_<=_than pi(X, i)`. -/
theorem th30 {I J f X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hf : f ∈ (YELLOW_1.product I J).carrier) (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    LATTICE3.isLEThan (YELLOW_1.product I J) f X ↔
      ∀ i, i ∈ I → LATTICE3.isLEThan (WAYBEL_3.relAt J i) (FUNCT_1.apply f i) (CARD_3.pi X i) := by
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  constructor
  · intro h i hi y _ hypi
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hypi
    exact (WAYBEL_3.th28 hms hry hf (hXsub g hgX)).mp (h g (hXsub g hgX) hgX) i hi
  · intro h g hgP hgX
    refine (WAYBEL_3.th28 hms hry hf hgP).mpr fun i hi => ?_
    have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
    obtain ⟨g', hgn, rfl, _, _⟩ := (CARD_3.def5 hC.1 g).mp hgP
    exact h i hi _ (product_apply_mem hms hry hgP hi) ((CARD_3.def6 X i _).mpr ⟨g, hgn, hgX, rfl⟩)

open Classical in
/-- `YELLOW16:31` — `ex_sup_of X, product J` iff `∀ i ∈ I, ex_sup_of pi(X, i), J.i`. -/
theorem th31 {I J X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    YELLOW_0.exSupOf X (YELLOW_1.product I J) ↔
      ∀ i, i ∈ I → YELLOW_0.exSupOf (CARD_3.pi X i) (WAYBEL_3.relAt J i) := by
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  constructor
  · intro hex i hi
    have hs := YELLOW_0.def9 hex
    have hsi := product_apply_mem hms hry hs.1 hi
    have hP_i := relAt_isPoset hms hpy hi
    have hub_i : LATTICE3.isSetLEThan (WAYBEL_3.relAt J i) (CARD_3.pi X i) (FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) i) :=
      (th29 hms hpy hs.1 hXsub).mp hs.2.1 i hi
    have hmin_i : ∀ b, b ∈ (WAYBEL_3.relAt J i).carrier →
        LATTICE3.isSetLEThan (WAYBEL_3.relAt J i) (CARD_3.pi X i) b →
        ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) i) b := by
      intro b hb hble
      -- Override sup X at coordinate i with b using FUNCT_7.override (or msLambda)
      let g := PBOOLE.msLambda I (fun j => if j = i then b else FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) j)
      have hgms := PBOOLE.msLambda_isManySortedSet I (fun j => if j = i then b else FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) j)
      have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
      have hgP : g ∈ (YELLOW_1.product I J).carrier := by
        have hC := (PRALG_1.def13 hms h1s).1
        refine (CARD_3.def5 hC.1 g).mpr ⟨g, hgms.1, rfl, hgms.2.trans hC.2.symm, fun j hj => ?_⟩
        have hjI : j ∈ I := hC.2 ▸ hj
        obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 j hjI
        have hJj_mem : FUNCT_1.apply J j ∈ RELAT_1.rng J := (FUNCT_1.def3 hms.1.2).mpr ⟨j, hms.2.symm ▸ hjI, rfl⟩
        obtain ⟨R, hR⟩ := hry _ hJj_mem
        have hex' : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J j = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
        have hsp : FUNCT_1.apply J j = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J j) := by
          unfold WAYBEL_3.relAt; rw [dite_eq_left hex']; exact Classical.choose_spec hex'
        have hcar : S.carrier = (WAYBEL_3.relAt J j).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
        rw [hSeq, hcar, PBOOLE.msLambda_apply _ hjI]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; exact hb
        · rw [ite_eq_right hji]; exact product_apply_mem hms hry hs.1 hjI
      have hgub : LATTICE3.isSetLEThan (YELLOW_1.product I J) X g := by
        refine (th29 hms hpy hgP hXsub).mpr fun j hj => ?_
        rw [PBOOLE.msLambda_apply _ hj]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; exact hble
        · rw [ite_eq_right hji]; exact (th29 hms hpy hs.1 hXsub).mp hs.2.1 j hj
      have hsg := (WAYBEL_3.th28 hms hry hs.1 hgP).mp (hs.2.2.1 g hgP hgub) i hi
      rwa [PBOOLE.msLambda_apply _ hi, ite_eq_left rfl] at hsg
    exact ⟨_, hsi, hub_i, hmin_i, fun c hc h1 h2 => hP_i.2.2 c _ hc hsi (h2 _ hsi hub_i) (hmin_i c hc h1)⟩
  · intro h; exact (lm1 hms hpy hne hXsub h).2.1

open Classical in
/-- `YELLOW16:32` — `ex_inf_of X, product J` iff `∀ i ∈ I, ex_inf_of pi(X, i), J.i`. -/
theorem th32 {I J X : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    YELLOW_0.exInfOf X (YELLOW_1.product I J) ↔
      ∀ i, i ∈ I → YELLOW_0.exInfOf (CARD_3.pi X i) (WAYBEL_3.relAt J i) := by
  have ⟨hry, _⟩ := reg_PosetYielding_to_RelStrYielding hpy
  constructor
  · intro hex i hi
    have hs := YELLOW_0.def10 hex
    have hsi := product_apply_mem hms hry hs.1 hi
    have hP_i := relAt_isPoset hms hpy hi
    have hlb_i : LATTICE3.isLEThan (WAYBEL_3.relAt J i) (FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) i) (CARD_3.pi X i) :=
      (th30 hms hpy hs.1 hXsub).mp hs.2.1 i hi
    have hmax_i : ∀ b, b ∈ (WAYBEL_3.relAt J i).carrier →
        LATTICE3.isLEThan (WAYBEL_3.relAt J i) b (CARD_3.pi X i) →
        ORDERS_2.le (WAYBEL_3.relAt J i) b (FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) i) := by
      intro b hb hble
      let g := PBOOLE.msLambda I (fun j => if j = i then b else FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) j)
      have hgms := PBOOLE.msLambda_isManySortedSet I (fun j => if j = i then b else FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) j)
      have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
      have hgP : g ∈ (YELLOW_1.product I J).carrier := by
        have hC := (PRALG_1.def13 hms h1s).1
        refine (CARD_3.def5 hC.1 g).mpr ⟨g, hgms.1, rfl, hgms.2.trans hC.2.symm, fun j hj => ?_⟩
        have hjI : j ∈ I := hC.2 ▸ hj
        obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 j hjI
        have hJj_mem : FUNCT_1.apply J j ∈ RELAT_1.rng J := (FUNCT_1.def3 hms.1.2).mpr ⟨j, hms.2.symm ▸ hjI, rfl⟩
        obtain ⟨R, hR⟩ := hry _ hJj_mem
        have hex' : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J j = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
        have hsp : FUNCT_1.apply J j = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J j) := by
          unfold WAYBEL_3.relAt; rw [dite_eq_left hex']; exact Classical.choose_spec hex'
        have hcar : S.carrier = (WAYBEL_3.relAt J j).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
        rw [hSeq, hcar, PBOOLE.msLambda_apply _ hjI]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; exact hb
        · rw [ite_eq_right hji]; exact product_apply_mem hms hry hs.1 hjI
      have hglb : LATTICE3.isLEThan (YELLOW_1.product I J) g X := by
        refine (th30 hms hpy hgP hXsub).mpr fun j hj => ?_
        rw [PBOOLE.msLambda_apply _ hj]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; exact hble
        · rw [ite_eq_right hji]; exact (th30 hms hpy hs.1 hXsub).mp hs.2.1 j hj
      have hgs := (WAYBEL_3.th28 hms hry hgP hs.1).mp (hs.2.2.1 g hgP hglb) i hi
      rwa [PBOOLE.msLambda_apply _ hi, ite_eq_left rfl] at hgs
    exact ⟨_, hsi, hlb_i, hmax_i, fun c hc h1 h2 => hP_i.2.2 c _ hc hsi (hmax_i c hc h1) (h2 _ hsi hlb_i)⟩
  · intro h; exact (lm2 hms hpy hne hXsub h).2.1

/-- `YELLOW16:33` — if `ex_sup_of X, product J`, then `(sup X).i = sup pi(X, i)`. -/
theorem th33 {I J X i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier)
    (hex : YELLOW_0.exSupOf X (YELLOW_1.product I J)) (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) i =
      YELLOW_0.sup (CARD_3.pi X i) (WAYBEL_3.relAt J i) := by
  have h1 := (lm1 hms hpy hne hXsub ((th31 hms hpy hne hXsub).mp hex)).2.2
  rw [h1, PBOOLE.msLambda_apply _ hi]

/-- `YELLOW16:34` — if `ex_inf_of X, product J`, then `(inf X).i = inf pi(X, i)`. -/
theorem th34 {I J X i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier)
    (hex : YELLOW_0.exInfOf X (YELLOW_1.product I J)) (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) i =
      YELLOW_0.inf (CARD_3.pi X i) (WAYBEL_3.relAt J i) := by
  have h1 := (lm2 hms hpy hne hXsub ((th32 hms hpy hne hXsub).mp hex)).2.2
  rw [h1, PBOOLE.msLambda_apply _ hi]

/-- `YELLOW16:35` — if `X` is a directed subset of `product J`, then `pi(X, i)` is directed in `J.i`. -/
theorem th35 {I J X i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hry : YELLOW_1.isRelStrYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier)
    (hXdir : WAYBEL_0.isDirected (YELLOW_1.product I J) X) (hi : i ∈ I) :
    WAYBEL_0.isDirected (WAYBEL_3.relAt J i) (CARD_3.pi X i) := by
  intro a b _ _ ha hb
  obtain ⟨f, _, hfX, rfl⟩ := (CARD_3.def6 X i a).mp ha
  obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i b).mp hb
  obtain ⟨h, hhP, hhX, hfh, hgh⟩ := hXdir f g (hXsub f hfX) (hXsub g hgX) hfX hgX
  have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
  obtain ⟨h', hhn, rfl, _, _⟩ := (CARD_3.def5 hC.1 h).mp hhP
  exact ⟨FUNCT_1.apply h i, product_apply_mem hms hry hhP hi,
    (CARD_3.def6 X i _).mpr ⟨h, hhn, hhX, rfl⟩,
    (WAYBEL_3.th28 hms hry (hXsub f hfX) hhP).mp hfh i hi,
    (WAYBEL_3.th28 hms hry (hXsub g hgX) hhP).mp hgh i hi⟩

/-- `YELLOW16:36` — if `∀ i ∈ I, K.i is SubRelStr of J.i`, then `product K is SubRelStr of product J`. -/
theorem th36 {I J K : TarskiSet.{u}}
    (hmsJ : PBOOLE.isManySortedSet I J) (hryJ : YELLOW_1.isRelStrYielding J)
    (hmsK : PBOOLE.isManySortedSet I K) (hryK : YELLOW_1.isRelStrYielding K)
    (hsub : ∀ i, i ∈ I → YELLOW_0.isSubRelStr (WAYBEL_3.relAt J i) (WAYBEL_3.relAt K i)) :
    YELLOW_0.isSubRelStr (YELLOW_1.product I J) (YELLOW_1.product I K) := by
  have h1sJ := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsJ.1 hryJ
  have h1sK := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsK.1 hryK
  have hcar : (YELLOW_1.product I K).carrier ⊆ (YELLOW_1.product I J).carrier := by
    intro f hf
    have hCJ := (PRALG_1.def13 hmsJ h1sJ).1
    have hCK := (PRALG_1.def13 hmsK h1sK).1
    obtain ⟨f', hfn, rfl, hdom, _⟩ := (CARD_3.def5 hCK.1 f).mp hf
    refine (CARD_3.def5 hCJ.1 f).mpr ⟨f, hfn, rfl, hdom.trans (hCK.2.trans hCJ.2.symm), fun i hi => ?_⟩
    have hiI : i ∈ I := hCJ.2 ▸ hi
    have hfiK := product_apply_mem hmsK hryK hf hiI
    obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hmsJ h1sJ).2 i hiI
    have hJi_mem : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hmsJ.1.2).mpr ⟨i, hmsJ.2.symm ▸ hiI, rfl⟩
    obtain ⟨R, hR⟩ := hryJ _ hJi_mem
    have hex : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
    have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hcarS : S.carrier = (WAYBEL_3.relAt J i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
    rw [hSeq, hcarS]
    exact (hsub i hiI).1 _ hfiK
  refine ⟨hcar, fun p hp => ?_⟩
  obtain ⟨f, g, hfK, hgK, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp ((YELLOW_1.product I K).internalRel_rel p hp)
  exact (WAYBEL_3.th28 hmsJ hryJ (hcar f hfK) (hcar g hgK)).mpr fun i hi =>
    (hsub i hi).2 _ ((WAYBEL_3.th28 hmsK hryK hfK hgK).mp hp i hi)

/-- `YELLOW16:37` — if `∀ i ∈ I, K.i is full SubRelStr of J.i`, then `product K is full SubRelStr of product J`. -/
theorem th37 {I J K : TarskiSet.{u}}
    (hmsJ : PBOOLE.isManySortedSet I J) (hryJ : YELLOW_1.isRelStrYielding J)
    (hmsK : PBOOLE.isManySortedSet I K) (hryK : YELLOW_1.isRelStrYielding K)
    (hsub : ∀ i, i ∈ I → YELLOW_0.isSubRelStr (WAYBEL_3.relAt J i) (WAYBEL_3.relAt K i))
    (hfull : ∀ i, i ∈ I → YELLOW_0.isFull (WAYBEL_3.relAt J i) (WAYBEL_3.relAt K i)) :
    YELLOW_0.isSubRelStr (YELLOW_1.product I J) (YELLOW_1.product I K) ∧
    YELLOW_0.isFull (YELLOW_1.product I J) (YELLOW_1.product I K) := by
  have hS := th36 hmsJ hryJ hmsK hryK hsub
  refine ⟨hS, ?_⟩
  apply TARSKI.th1; intro p
  change p ∈ (YELLOW_1.product I K).InternalRel ↔
    p ∈ (YELLOW_1.product I J).InternalRel ∩ ZFMISC_1.product (YELLOW_1.product I K).carrier (YELLOW_1.product I K).carrier
  rw [XBOOLE_0.def4]
  constructor
  · intro hp; exact ⟨hS.2 p hp, (YELLOW_1.product I K).internalRel_rel p hp⟩
  · rintro ⟨hpJ, hprod⟩
    obtain ⟨f, g, hfK, hgK, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hprod
    refine (WAYBEL_3.th28 hmsK hryK hfK hgK).mpr fun i hi => ?_
    have hleJ := (WAYBEL_3.th28 hmsJ hryJ (hS.1 f hfK) (hS.1 g hgK)).mp hpJ i hi
    exact full_le (hfull i hi) (product_apply_mem hmsK hryK hfK hi) (product_apply_mem hmsK hryK hgK hi) hleJ

private theorem relAt_mapsTo {X : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {i : TarskiSet.{u}} (hi : i ∈ X) :
    WAYBEL_3.relAt (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) i = L := by
  have hJi := FUNCOP_1.th7 (A := X) (z := ORDERS_3.encodeRelStr L) hi
  have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) i = ORDERS_3.encodeRelStr R := ⟨L, hJi⟩
  have hsp : FUNCT_1.apply (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) i =
      ORDERS_3.encodeRelStr (WAYBEL_3.relAt (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  exact ORDERS_3.encodeRelStr_inj (hsp.symm.trans hJi)

/-- `YELLOW16:38` — if `S` is a `SubRelStr` of `L`, then `S |^ X` is a `SubRelStr` of `L |^ X`. -/
theorem th38 {L S : ORDERS_2.RelStr.{u}} (X : TarskiSet.{u})
    (hsub : YELLOW_0.isSubRelStr L S) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X L) (YELLOW_1.powerRelStr X S) := by
  have hmsL : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryL : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsL.1.2).mp hv; exact ⟨L, FUNCOP_1.th7 (hmsL.2 ▸ hi)⟩
  have hmsS : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryS : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsS.1.2).mp hv; exact ⟨S, FUNCOP_1.th7 (hmsS.2 ▸ hi)⟩
  exact th36 hmsL hryL hmsS hryS (fun i hi => by rw [relAt_mapsTo hi, relAt_mapsTo hi]; exact hsub)

/-- `YELLOW16:39` — if `S` is a full `SubRelStr` of `L`, then `S |^ X` is a full `SubRelStr` of `L |^ X`. -/
theorem th39 {L S : ORDERS_2.RelStr.{u}} (X : TarskiSet.{u})
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X L) (YELLOW_1.powerRelStr X S) ∧
    YELLOW_0.isFull (YELLOW_1.powerRelStr X L) (YELLOW_1.powerRelStr X S) := by
  have hmsL : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryL : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsL.1.2).mp hv; exact ⟨L, FUNCOP_1.th7 (hmsL.2 ▸ hi)⟩
  have hmsS : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryS : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsS.1.2).mp hv; exact ⟨S, FUNCOP_1.th7 (hmsS.2 ▸ hi)⟩
  exact th37 hmsL hryL hmsS hryS
    (fun i hi => by rw [relAt_mapsTo hi, relAt_mapsTo hi]; exact hsub)
    (fun i hi => by rw [relAt_mapsTo hi, relAt_mapsTo hi]; exact hfull)


/-! ## Section 3: Inheritance (`Def6`–`Def7`, `Th40`–`Th43`, Schemes, Clusters) -/

/-- `YELLOW16:def 6` — `S inherits_sup_of X, T`. -/
def inheritsSupOf (S : ORDERS_2.RelStr.{u}) (X : TarskiSet.{u}) (T : ORDERS_2.RelStr.{u}) : Prop :=
  YELLOW_0.exSupOf X T → YELLOW_0.sup X T ∈ S.carrier

/-- `YELLOW16:def 7` — `S inherits_inf_of X, T`. -/
def inheritsInfOf (S : ORDERS_2.RelStr.{u}) (X : TarskiSet.{u}) (T : ORDERS_2.RelStr.{u}) : Prop :=
  YELLOW_0.exInfOf X T → YELLOW_0.inf X T ∈ S.carrier

/-- `YELLOW16:40` — for a full `SubRelStr` `S` of a transitive `T`, `S inherits_sup_of X, T`
iff `ex_sup_of X, T → ex_sup_of X, S ∧ sup X S = sup X T`. -/
theorem th40 {T S : ORDERS_2.RelStr.{u}}
    (hTt : ORDERS_2.isTransitive T)
    (hsub : YELLOW_0.isSubRelStr T S) (hfull : YELLOW_0.isFull T S)
    {X : TarskiSet.{u}} (hXsub : X ⊆ S.carrier) :
    inheritsSupOf S X T ↔
      (YELLOW_0.exSupOf X T → YELLOW_0.exSupOf X S ∧ YELLOW_0.sup X S = YELLOW_0.sup X T) := by
  constructor
  · intro hinh hexT
    have hsupS : YELLOW_0.sup X T ∈ S.carrier := hinh hexT
    have hsupT := YELLOW_0.def9 hexT
    have hubS : LATTICE3.isSetLEThan S X (YELLOW_0.sup X T) := fun b hb hbX =>
      full_le hfull hb hsupS (hsupT.2.1 b (hsub.1 b hb) hbX)
    have hminS : ∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S X b → ORDERS_2.le S (YELLOW_0.sup X T) b :=
      fun b hb hble => full_le hfull hsupS hb
        (hsupT.2.2.1 b (hsub.1 b hb) (fun x _ hxX => hsub.2 _ (hble x (hXsub x hxX) hxX)))
    have hexS : YELLOW_0.exSupOf X S :=
      ⟨YELLOW_0.sup X T, hsupS, hubS, hminS, fun c hc h1 h2 =>
        hsupT.2.2.2 c (hsub.1 c hc)
          (fun x _ hxX => hsub.2 _ (h1 x (hXsub x hxX) hxX))
          (fun b hb hble => hTt c (YELLOW_0.sup X T) b (hsub.1 c hc) hsupT.1 hb
            (hsub.2 _ (h2 _ hsupS hubS)) (hsupT.2.2.1 b hb hble))⟩
    exact ⟨hexS, (YELLOW_0.def9 hexS).2.2.2 _ hsupS hubS hminS |>.symm⟩
  · intro h hexT
    have ⟨hexS, heq⟩ := h hexT
    rw [← heq]; exact (YELLOW_0.def9 hexS).1

/-- `YELLOW16:41` — dual: `S inherits_inf_of X, T` iff `ex_inf_of X, T → ex_inf_of X, S ∧ inf X S = inf X T`. -/
theorem th41 {T S : ORDERS_2.RelStr.{u}}
    (hTt : ORDERS_2.isTransitive T)
    (hsub : YELLOW_0.isSubRelStr T S) (hfull : YELLOW_0.isFull T S)
    {X : TarskiSet.{u}} (hXsub : X ⊆ S.carrier) :
    inheritsInfOf S X T ↔
      (YELLOW_0.exInfOf X T → YELLOW_0.exInfOf X S ∧ YELLOW_0.inf X S = YELLOW_0.inf X T) := by
  constructor
  · intro hinh hexT
    have hinfS : YELLOW_0.inf X T ∈ S.carrier := hinh hexT
    have hinfT := YELLOW_0.def10 hexT
    have hlbS : LATTICE3.isLEThan S (YELLOW_0.inf X T) X := fun b hb hbX =>
      full_le hfull hinfS hb (hinfT.2.1 b (hsub.1 b hb) hbX)
    have hmaxS : ∀ b, b ∈ S.carrier → LATTICE3.isLEThan S b X → ORDERS_2.le S b (YELLOW_0.inf X T) :=
      fun b hb hble => full_le hfull hb hinfS
        (hinfT.2.2.1 b (hsub.1 b hb) (fun x _ hxX => hsub.2 _ (hble x (hXsub x hxX) hxX)))
    have hexS : YELLOW_0.exInfOf X S :=
      ⟨YELLOW_0.inf X T, hinfS, hlbS, hmaxS, fun c hc h1 h2 =>
        hinfT.2.2.2 c (hsub.1 c hc)
          (fun x _ hxX => hsub.2 _ (h1 x (hXsub x hxX) hxX))
          (fun b hb hble => hTt b (YELLOW_0.inf X T) c hb hinfT.1 (hsub.1 c hc)
            (hinfT.2.2.1 b hb hble) (hsub.2 _ (h2 _ hinfS hlbS)))⟩
    exact ⟨hexS, (YELLOW_0.def10 hexS).2.2.2 _ hinfS hlbS hmaxS |>.symm⟩
  · intro h hexT
    have ⟨hexS, heq⟩ := h hexT
    rw [← heq]; exact (YELLOW_0.def10 hexS).1

/-- `YELLOW16:sch 1` (`ProductSupsInheriting`) — inheritance of sups in products. -/
theorem sch_ProductSupsInheriting {I J K : TarskiSet.{u}}
    (hmsJ : PBOOLE.isManySortedSet I J) (hpyJ : isPosetYielding J) (hneJ : WAYBEL_3.isNonEmptyYielding J)
    (hmsK : PBOOLE.isManySortedSet I K) (hpyK : isPosetYielding K) (_hneK : WAYBEL_3.isNonEmptyYielding K)
    (P : TarskiSet.{u} → ORDERS_2.RelStr.{u} → Prop)
    (hA1 : ∀ X, X ⊆ (YELLOW_1.product I K).carrier → P X (YELLOW_1.product I K) →
      ∀ i, i ∈ I → P (CARD_3.pi X i) (WAYBEL_3.relAt K i))
    (hA2 : ∀ i, i ∈ I → YELLOW_0.isSubRelStr (WAYBEL_3.relAt J i) (WAYBEL_3.relAt K i))
    (hA3 : ∀ i, i ∈ I → ∀ X, X ⊆ (WAYBEL_3.relAt K i).carrier → P X (WAYBEL_3.relAt K i) →
      inheritsSupOf (WAYBEL_3.relAt K i) X (WAYBEL_3.relAt J i)) :
    ∀ X, X ⊆ (YELLOW_1.product I K).carrier → P X (YELLOW_1.product I K) →
      inheritsSupOf (YELLOW_1.product I K) X (YELLOW_1.product I J) := by
  have ⟨hryJ, _⟩ := reg_PosetYielding_to_RelStrYielding hpyJ
  have ⟨hryK, _⟩ := reg_PosetYielding_to_RelStrYielding hpyK
  have h1sK := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsK.1 hryK
  have hsubPK := th36 hmsJ hryJ hmsK hryK hA2
  intro X hXsub hPX hexJ
  have hXsubJ : X ⊆ (YELLOW_1.product I J).carrier := fun x hx => hsubPK.1 x (hXsub x hx)
  have hsupJ := YELLOW_0.def9 hexJ
  have hC_J := (PRALG_1.def13 hmsJ (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsJ.1 hryJ)).1
  have hC_K := (PRALG_1.def13 hmsK h1sK).1
  obtain ⟨f, hfn, hfeq, hdom, _⟩ := (CARD_3.def5 hC_J.1 _).mp hsupJ.1
  refine (CARD_3.def5 hC_K.1 _).mpr ⟨f, hfn, hfeq, hdom.trans (hC_J.2.trans hC_K.2.symm), fun i hi => ?_⟩
  have hiI : i ∈ I := hC_K.2 ▸ hi
  obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hmsK h1sK).2 i hiI
  have hKi_mem : FUNCT_1.apply K i ∈ RELAT_1.rng K := (FUNCT_1.def3 hmsK.1.2).mpr ⟨i, hmsK.2.symm ▸ hiI, rfl⟩
  obtain ⟨R, hR⟩ := hryK _ hKi_mem
  have hexR : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply K i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
  have hsp : FUNCT_1.apply K i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt K i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hexR]; exact Classical.choose_spec hexR
  have hcarS : S.carrier = (WAYBEL_3.relAt K i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
  rw [hSeq, hcarS, ← hfeq, th33 hmsJ hpyJ hneJ hXsubJ hexJ hiI]
  have hpi_sub : CARD_3.pi X i ⊆ (WAYBEL_3.relAt K i).carrier := fun y hy => by
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hy
    exact product_apply_mem hmsK hryK (hXsub g hgX) hiI
  exact hA3 i hiI _ hpi_sub (hA1 X hXsub hPX i hiI) ((th31 hmsJ hpyJ hneJ hXsubJ).mp hexJ i hiI)

/-- `YELLOW16:sch 2` (`PowerSupsInheriting`) — inheritance of sups in powers `S |^ I`. -/
theorem sch_PowerSupsInheriting {I : TarskiSet.{u}} {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hSP : ORDERS_2.isPoset S)
    (hsub : YELLOW_0.isSubRelStr L S)
    (P : TarskiSet.{u} → ORDERS_2.RelStr.{u} → Prop)
    (hA1 : ∀ X, X ⊆ (YELLOW_1.powerRelStr I S).carrier → P X (YELLOW_1.powerRelStr I S) →
      ∀ i, i ∈ I → P (CARD_3.pi X i) S)
    (hA2 : ∀ X, X ⊆ S.carrier → P X S → inheritsSupOf S X L) :
    ∀ X, X ⊆ (YELLOW_1.powerRelStr I S).carrier → P X (YELLOW_1.powerRelStr I S) →
      inheritsSupOf (YELLOW_1.powerRelStr I S) X (YELLOW_1.powerRelStr I L) := by
  let J := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)
  let K := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr S)
  have hmsJ : PBOOLE.isManySortedSet I J := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hmsK : PBOOLE.isManySortedSet I K := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hneJ : WAYBEL_3.isNonEmptyYielding J := fun v hv R hR => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsJ.1.2).mp hv
    have heq : R = L := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsJ.2 ▸ hi)))
    rw [heq]; exact hLne
  have hneK : WAYBEL_3.isNonEmptyYielding K := fun v hv R hR => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsK.1.2).mp hv
    have heq : R = S := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsK.2 ▸ hi)))
    rw [heq]; exact hSne
  exact sch_ProductSupsInheriting hmsJ (reg_mapsTo_PosetYielding I hLP) hneJ
    hmsK (reg_mapsTo_PosetYielding I hSP) hneK P
    (fun X hX hPX i hi => by rw [relAt_mapsTo hi]; exact hA1 X hX hPX i hi)
    (fun i hi => by rw [relAt_mapsTo hi, relAt_mapsTo hi]; exact hsub)
    (fun i hi X hX hPX => by rw [relAt_mapsTo hi] at hX hPX ⊢; rw [relAt_mapsTo hi]; exact hA2 X hX hPX)

/-- `YELLOW16:sch 3` (`ProductInfsInheriting`) — inheritance of infs in products. -/
theorem sch_ProductInfsInheriting {I J K : TarskiSet.{u}}
    (hmsJ : PBOOLE.isManySortedSet I J) (hpyJ : isPosetYielding J) (hneJ : WAYBEL_3.isNonEmptyYielding J)
    (hmsK : PBOOLE.isManySortedSet I K) (hpyK : isPosetYielding K) (_hneK : WAYBEL_3.isNonEmptyYielding K)
    (P : TarskiSet.{u} → ORDERS_2.RelStr.{u} → Prop)
    (hA1 : ∀ X, X ⊆ (YELLOW_1.product I K).carrier → P X (YELLOW_1.product I K) →
      ∀ i, i ∈ I → P (CARD_3.pi X i) (WAYBEL_3.relAt K i))
    (hA2 : ∀ i, i ∈ I → YELLOW_0.isSubRelStr (WAYBEL_3.relAt J i) (WAYBEL_3.relAt K i))
    (hA3 : ∀ i, i ∈ I → ∀ X, X ⊆ (WAYBEL_3.relAt K i).carrier → P X (WAYBEL_3.relAt K i) →
      inheritsInfOf (WAYBEL_3.relAt K i) X (WAYBEL_3.relAt J i)) :
    ∀ X, X ⊆ (YELLOW_1.product I K).carrier → P X (YELLOW_1.product I K) →
      inheritsInfOf (YELLOW_1.product I K) X (YELLOW_1.product I J) := by
  have ⟨hryJ, _⟩ := reg_PosetYielding_to_RelStrYielding hpyJ
  have ⟨hryK, _⟩ := reg_PosetYielding_to_RelStrYielding hpyK
  have h1sK := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsK.1 hryK
  have hsubPK := th36 hmsJ hryJ hmsK hryK hA2
  intro X hXsub hPX hexJ
  have hXsubJ : X ⊆ (YELLOW_1.product I J).carrier := fun x hx => hsubPK.1 x (hXsub x hx)
  have hinfJ := YELLOW_0.def10 hexJ
  have hC_J := (PRALG_1.def13 hmsJ (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsJ.1 hryJ)).1
  have hC_K := (PRALG_1.def13 hmsK h1sK).1
  obtain ⟨f, hfn, hfeq, hdom, _⟩ := (CARD_3.def5 hC_J.1 _).mp hinfJ.1
  refine (CARD_3.def5 hC_K.1 _).mpr ⟨f, hfn, hfeq, hdom.trans (hC_J.2.trans hC_K.2.symm), fun i hi => ?_⟩
  have hiI : i ∈ I := hC_K.2 ▸ hi
  obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hmsK h1sK).2 i hiI
  have hKi_mem : FUNCT_1.apply K i ∈ RELAT_1.rng K := (FUNCT_1.def3 hmsK.1.2).mpr ⟨i, hmsK.2.symm ▸ hiI, rfl⟩
  obtain ⟨R, hR⟩ := hryK _ hKi_mem
  have hexR : ∃ R' : ORDERS_2.RelStr.{u}, FUNCT_1.apply K i = ORDERS_3.encodeRelStr R' := ⟨R, hR⟩
  have hsp : FUNCT_1.apply K i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt K i) := by
    unfold WAYBEL_3.relAt; rw [dite_eq_left hexR]; exact Classical.choose_spec hexR
  have hcarS : S.carrier = (WAYBEL_3.relAt K i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
  rw [hSeq, hcarS, ← hfeq, th34 hmsJ hpyJ hneJ hXsubJ hexJ hiI]
  have hpi_sub : CARD_3.pi X i ⊆ (WAYBEL_3.relAt K i).carrier := fun y hy => by
    obtain ⟨g, _, hgX, rfl⟩ := (CARD_3.def6 X i y).mp hy
    exact product_apply_mem hmsK hryK (hXsub g hgX) hiI
  exact hA3 i hiI _ hpi_sub (hA1 X hXsub hPX i hiI) ((th32 hmsJ hpyJ hneJ hXsubJ).mp hexJ i hiI)

/-- `YELLOW16:sch 4` (`PowerInfsInheriting`) — inheritance of infs in powers `S |^ I`. -/
theorem sch_PowerInfsInheriting {I : TarskiSet.{u}} {L S : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hSP : ORDERS_2.isPoset S)
    (hsub : YELLOW_0.isSubRelStr L S)
    (P : TarskiSet.{u} → ORDERS_2.RelStr.{u} → Prop)
    (hA1 : ∀ X, X ⊆ (YELLOW_1.powerRelStr I S).carrier → P X (YELLOW_1.powerRelStr I S) →
      ∀ i, i ∈ I → P (CARD_3.pi X i) S)
    (hA2 : ∀ X, X ⊆ S.carrier → P X S → inheritsInfOf S X L) :
    ∀ X, X ⊆ (YELLOW_1.powerRelStr I S).carrier → P X (YELLOW_1.powerRelStr I S) →
      inheritsInfOf (YELLOW_1.powerRelStr I S) X (YELLOW_1.powerRelStr I L) := by
  let J := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)
  let K := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr S)
  have hmsJ : PBOOLE.isManySortedSet I J := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hmsK : PBOOLE.isManySortedSet I K := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hneJ : WAYBEL_3.isNonEmptyYielding J := fun v hv R hR => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsJ.1.2).mp hv
    have heq : R = L := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsJ.2 ▸ hi)))
    rw [heq]; exact hLne
  have hneK : WAYBEL_3.isNonEmptyYielding K := fun v hv R hR => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsK.1.2).mp hv
    have heq : R = S := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsK.2 ▸ hi)))
    rw [heq]; exact hSne
  exact sch_ProductInfsInheriting hmsJ (reg_mapsTo_PosetYielding I hLP) hneJ
    hmsK (reg_mapsTo_PosetYielding I hSP) hneK P
    (fun X hX hPX i hi => by rw [relAt_mapsTo hi]; exact hA1 X hX hPX i hi)
    (fun i hi => by rw [relAt_mapsTo hi, relAt_mapsTo hi]; exact hsub)
    (fun i hi X hX hPX => by rw [relAt_mapsTo hi] at hX hPX ⊢; rw [relAt_mapsTo hi]; exact hA2 X hX hPX)

/-- Cluster registration: for non-empty `X ⊆ product J`, `pi(X, i)` is non-empty. -/
theorem reg_pi_nonempty {I J X i : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hry : YELLOW_1.isRelStrYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    CARD_3.pi X i ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hfX⟩ := XBOOLE_0.th7 hXne
  have hC := (PRALG_1.def13 hms (YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry)).1
  obtain ⟨f', hfn, rfl, _, _⟩ := (CARD_3.def5 hC.1 f).mp (hXsub f hfX)
  exact mem_ne ((CARD_3.def6 X i _).mpr ⟨f, hfn, hfX, rfl⟩)

/-- `YELLOW16:42` — if `S` is a directed-sups-inheriting full `SubRelStr` of `L`, then
`S |^ X` is a directed-sups-inheriting `SubRelStr` of `L |^ X`. -/
theorem th42 {L S : ORDERS_2.RelStr.{u}} (X : TarskiSet.{u})
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting L S) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X L) (YELLOW_1.powerRelStr X S) ∧
    WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.powerRelStr X L) (YELLOW_1.powerRelStr X S) := by
  have hSP : ORDERS_2.isPoset S :=
    ⟨fun x hx => full_le hfull hx hx (hLP.1 x (hsub.1 x hx)),
     fun x y z hx hy hz hxy hyz => full_le hfull hx hz (hLP.2.1 x y z (hsub.1 x hx) (hsub.1 y hy) (hsub.1 z hz) (hsub.2 _ hxy) (hsub.2 _ hyz)),
     fun x y hx hy hxy hyx => hLP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (hsub.2 _ hxy) (hsub.2 _ hyx)⟩
  have hmsS : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryS : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr S)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsS.1.2).mp hv; exact ⟨S, FUNCOP_1.th7 (hmsS.2 ▸ hi)⟩
  refine ⟨th38 X hsub, fun D hDsub hDdir hDne hexD => ?_⟩
  exact sch_PowerSupsInheriting hLne hSne hLP hSP hsub
    (fun A R => A ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected R A)
    (fun A hA ⟨hAne, hAd⟩ i hi =>
      ⟨reg_pi_nonempty hmsS hryS hA hAne, by
        have h := th35 hmsS hryS hA hAd hi
        rwa [relAt_mapsTo hi] at h⟩)
    (fun A hA ⟨hAne, hAd⟩ hex => hdsi A hA hAd hAne hex)
    D hDsub ⟨hDne, hDdir⟩ hexD

/-- `YELLOW16:43` & cluster registration — if `L` is an up-complete poset, then `L |^ X` is up-complete. -/
theorem th43 (X : TarskiSet.{u}) {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLup : WAYBEL_0.isUpComplete L) :
    WAYBEL_0.isUpComplete (YELLOW_1.powerRelStr X L) := by
  have hmsL : PBOOLE.isManySortedSet X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hryL : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsL.1.2).mp hv; exact ⟨L, FUNCOP_1.th7 (hmsL.2 ▸ hi)⟩
  have hneL : WAYBEL_3.isNonEmptyYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := fun v hv R hR => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsL.1.2).mp hv
    have heq : R = L := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsL.2 ▸ hi)))
    rw [heq]; exact hLne
  have hpyL := reg_mapsTo_PosetYielding X hLP
  have hPP := reg_product_poset hmsL hpyL hneL
  refine (WAYBEL_0.th75 hPP.1 hPP.2.2).mpr fun D hDsub hDne hDdir => ?_
  refine (th31 hmsL hpyL hneL hDsub).mpr fun i hi => ?_
  rw [relAt_mapsTo hi]
  have hpi_sub : CARD_3.pi D i ⊆ L.carrier := fun y hy => by
    obtain ⟨g, _, hgD, rfl⟩ := (CARD_3.def6 D i y).mp hy
    have h := product_apply_mem hmsL hryL (hDsub g hgD) hi
    rwa [relAt_mapsTo hi] at h
  have hpi_ne : CARD_3.pi D i ≠ (∅ : TarskiSet.{u}) := reg_pi_nonempty hmsL hryL hDsub hDne
  have hpi_dir : WAYBEL_0.isDirected L (CARD_3.pi D i) := by
    have h := th35 hmsL hryL hDsub hDdir hi; rwa [relAt_mapsTo hi] at h
  exact (WAYBEL_0.th75 hLP.1 hLP.2.2).mp hLup _ hpi_sub hpi_ne hpi_dir

/-! ## Section 4: Topological Retracts (`Th44`–`Th57`) -/

/-- `YELLOW16:44` — for a topological retraction `f : T → S`, `rng f = S.carrier`. -/
theorem th44 {T S : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace S T) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hret : BORSUK_1.isRetraction S f) :
    RELAT_1.rng f = S.carrier := by
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  apply TARSKI.th1; intro y
  constructor
  · intro hy; obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  · intro hyS
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨y, hdomf.symm ▸ hsub.1 y hyS, (hret y hyS).symm⟩

/-- `YELLOW16:45` — a topological retraction `f : T → S` is idempotent. -/
theorem th45 {T S : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace S T) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hret : BORSUK_1.isRetraction S f) :
    QUANTAL1.isIdempotent f := by
  have hfT : FUNCT_2.isFunctionOf f T.carrier T.carrier :=
    FUNCT_2.functionOf_of hf.1.1 (FUNCT_2.functionOf_dom_eq hf hSne)
      (fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact hsub.1 y (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2)
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hff_fn := comp_isFunctionOf hTne hTne hfT hfT
  refine FUNCT_1.th2 hff_fn.1.1 hfT.1.1 ((FUNCT_2.functionOf_dom_eq hff_fn hTne).trans hdomf.symm) (fun x hx => ?_)
  have hxT : x ∈ T.carrier := FUNCT_2.functionOf_dom_eq hff_fn hTne ▸ hx
  rw [FUNCT_1.th13 hfT.1.1.2 hfT.1.1.2 (hdomf.symm ▸ hxT)]
  exact hret _ (FUNCT_2.th5 hf hSne hxT)

/-- `YELLOW16:46` — for an open subset `V` of `T`, `chi(V, T.carrier)` is a continuous
function `T → Sierpinski_Space`. -/
theorem th46 {T : PRE_TOPC.TopStruct.{u}}
    (hTop : PRE_TOPC.isTopSpace T) {V : TarskiSet.{u}}
    (hVT : V ⊆ T.carrier) (hVo : PRE_TOPC.isOpen T V) :
    FUNCT_2.isFunctionOf (FUNCT_3.chi V T.carrier) T.carrier WAYBEL18.Sierpinski_Space.{u}.carrier ∧
    PRE_TOPC.isContinuous T WAYBEL18.Sierpinski_Space.{u} (FUNCT_3.chi V T.carrier) := by
  have hS : WAYBEL18.Sierpinski_Space.{u}.carrier = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) := rfl
  have hSne : WAYBEL18.Sierpinski_Space.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((TARSKI.def2 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})).mpr (Or.inl rfl))
  have hchi_fn : FUNCT_2.isFunctionOf (FUNCT_3.chi V T.carrier) T.carrier WAYBEL18.Sierpinski_Space.{u}.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_3.chi_isFunction V T.carrier) (FUNCT_3.chi_dom V T.carrier) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_3.chi_isFunction V T.carrier).2).mp hy
    have hxT : x ∈ T.carrier := FUNCT_3.chi_dom V T.carrier ▸ hx
    by_cases hxV : x ∈ V
    · rw [(FUNCT_3.def3 hxT).1 hxV]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    · rw [(FUNCT_3.def3 hxT).2 hxV]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  refine ⟨hchi_fn, (TOPS_2.th43 hchi_fn (fun h => False.elim (hSne h))).mpr fun P _ hPo => ?_⟩
  rcases (XBOOLE_0.def3 _ _ P).mp hPo with h1 | h2
  · rcases (TARSKI.def2 _ _ P).mp h1 with rfl | rfl
    · have hem : RELAT_1.invimage (FUNCT_3.chi V T.carrier) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
        TARSKI.th1 fun z => ⟨fun hz => by obtain ⟨y, _, hy⟩ := (RELAT_1.def14 _ _ z).mp hz; exact False.elim (not_mem_empty y hy),
          fun hz => False.elim (not_mem_empty z hz)⟩
      rw [hem]; exact PRE_TOPC.th1 hTop
    · have heq : RELAT_1.invimage (FUNCT_3.chi V T.carrier) (TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u}))) = V := by
        apply TARSKI.th1; intro x
        rw [RELAT_1.def14]
        constructor
        · rintro ⟨y, hxy, hy1⟩
          have hxT : x ∈ T.carrier := (ZFMISC_1.th87.mp (hchi_fn.1.2 _ hxy)).1
          have hyeq : y = FUNCT_1.apply (FUNCT_3.chi V T.carrier) x := ((FUNCT_1.th1 hchi_fn.1.1.2).mp hxy).2
          have h1eq : FUNCT_1.apply (FUNCT_3.chi V T.carrier) x = TARSKI.singleton (∅ : TarskiSet.{u}) :=
            hyeq ▸ (TARSKI.def1 _ y).mp hy1
          exact Classical.byContradiction fun hnot => by
            rw [(FUNCT_3.def3 hxT).2 hnot] at h1eq
            have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
            rw [← h1eq] at hm; exact not_mem_empty _ hm
        · intro hxV
          exact ⟨TARSKI.singleton (∅ : TarskiSet.{u}),
            (FUNCT_1.th1 hchi_fn.1.1.2).mpr ⟨(FUNCT_3.chi_dom V T.carrier).symm ▸ hVT x hxV, ((FUNCT_3.def3 (hVT x hxV)).1 hxV).symm⟩,
            (TARSKI.def1 _ _).mpr rfl⟩
      rw [heq]; exact hVo
  · have hPeq : P = WAYBEL18.Sierpinski_Space.{u}.carrier := (TARSKI.def1 _ P).mp h2
    rw [hPeq]
    have heq : RELAT_1.invimage (FUNCT_3.chi V T.carrier) WAYBEL18.Sierpinski_Space.{u}.carrier = T.carrier := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨y, hxy, _⟩; exact (ZFMISC_1.th87.mp (hchi_fn.1.2 _ hxy)).1
      · intro hxT
        exact ⟨FUNCT_1.apply (FUNCT_3.chi V T.carrier) x,
          (FUNCT_1.th1 hchi_fn.1.1.2).mpr ⟨(FUNCT_3.chi_dom V T.carrier).symm ▸ hxT, rfl⟩,
          FUNCT_2.th5 hchi_fn hSne hxT⟩
    rw [heq]; exact hTop.1

/-- `YELLOW16:47` — if every open set containing `y` also contains `x`, then
`(0, 1) --> (y, x)` is a continuous function `Sierpinski_Space → T`. -/
theorem th47 {T : PRE_TOPC.TopStruct.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hy : y ∈ T.carrier)
    (hspec : ∀ W, W ⊆ T.carrier → PRE_TOPC.isOpen T W → y ∈ W → x ∈ W) :
    let f := FUNCT_4.pairMapsTo (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x
    FUNCT_2.isFunctionOf f WAYBEL18.Sierpinski_Space.{u}.carrier T.carrier ∧
    PRE_TOPC.isContinuous WAYBEL18.Sierpinski_Space.{u} T f := by
  intro f
  have h01 : (∅ : TarskiSet.{u}) ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact not_mem_empty _ hm
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hx
  have hf_fn : FUNCT_1.isFunction f := FUNCT_4.pairMapsTo_isFunction _ _ _ _
  have hf_dom : RELAT_1.dom f = WAYBEL18.Sierpinski_Space.{u}.carrier := (FUNCT_4.th62 _ _ _ _).1
  have hf0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = y := (FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).1 h01
  have hf1 : FUNCT_1.apply f (TARSKI.singleton (∅ : TarskiSet.{u})) = x := (FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).2
  have hfn : FUNCT_2.isFunctionOf f WAYBEL18.Sierpinski_Space.{u}.carrier T.carrier := by
    refine FUNCT_2.functionOf_of hf_fn hf_dom (fun z hz => ?_)
    obtain ⟨w, hw, rfl⟩ := (FUNCT_1.def3 hf_fn.2).mp hz
    rcases (TARSKI.def2 _ _ w).mp (hf_dom ▸ hw) with rfl | rfl
    · rw [hf0]; exact hy
    · rw [hf1]; exact hx
  refine ⟨hfn, (TOPS_2.th43 hfn (fun h => False.elim (hTne h))).mpr fun W hWT hWo => ?_⟩
  by_cases hyW : y ∈ W
  · have hxW : x ∈ W := hspec W hWT hWo hyW
    have heq : RELAT_1.invimage f W = WAYBEL18.Sierpinski_Space.{u}.carrier := by
      apply TARSKI.th1; intro w
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨z, hwz, _⟩; exact (ZFMISC_1.th87.mp (hfn.1.2 _ hwz)).1
      · intro hwS
        refine ⟨FUNCT_1.apply f w, (FUNCT_1.th1 hf_fn.2).mpr ⟨hf_dom.symm ▸ hwS, rfl⟩, ?_⟩
        rcases (TARSKI.def2 _ _ w).mp hwS with rfl | rfl
        · rw [hf0]; exact hyW
        · rw [hf1]; exact hxW
    rw [heq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  · by_cases hxW : x ∈ W
    · have heq : RELAT_1.invimage f W = TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u})) := by
        apply TARSKI.th1; intro w
        rw [RELAT_1.def14, TARSKI.def1]
        constructor
        · rintro ⟨z, hwz, hzW⟩
          have hwS : w ∈ WAYBEL18.Sierpinski_Space.{u}.carrier := (ZFMISC_1.th87.mp (hfn.1.2 _ hwz)).1
          have hzeq : z = FUNCT_1.apply f w := ((FUNCT_1.th1 hf_fn.2).mp hwz).2
          rcases (TARSKI.def2 _ _ w).mp hwS with rfl | rfl
          · rw [hzeq, hf0] at hzW; exact False.elim (hyW hzW)
          · rfl
        · rintro rfl
          exact ⟨x, (FUNCT_1.th1 hf_fn.2).mpr ⟨hf_dom.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hf1.symm⟩, hxW⟩
      rw [heq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))
    · have heq : RELAT_1.invimage f W = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro w
        rw [RELAT_1.def14]
        refine ⟨fun ⟨z, hwz, hzW⟩ => ?_, fun h => False.elim (not_mem_empty w h)⟩
        have hwS : w ∈ WAYBEL18.Sierpinski_Space.{u}.carrier := (ZFMISC_1.th87.mp (hfn.1.2 _ hwz)).1
        have hzeq : z = FUNCT_1.apply f w := ((FUNCT_1.th1 hf_fn.2).mp hwz).2
        rcases (TARSKI.def2 _ _ w).mp hwS with rfl | rfl
        · rw [hzeq, hf0] at hzW; exact False.elim (hyW hzW)
        · rw [hzeq, hf1] at hzW; exact False.elim (hxW hzW)
      rw [heq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))

/-- `YELLOW16:48` — if `x ∈ V` and `y ∉ V`, then `chi(V, T.carrier) * ((0, 1) --> (y, x)) = id Sierpinski_Space`. -/
theorem th48 {T : PRE_TOPC.TopStruct.{u}} {x y V : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hy : y ∈ T.carrier) (hxV : x ∈ V) (hyV : y ∉ V) :
    RELAT_1.comp (FUNCT_4.pairMapsTo (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x)
      (FUNCT_3.chi V T.carrier) =
      RELAT_1.id WAYBEL18.Sierpinski_Space.{u}.carrier := by
  let f := FUNCT_4.pairMapsTo (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x
  let g := FUNCT_3.chi V T.carrier
  have h01 : (∅ : TarskiSet.{u}) ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact not_mem_empty _ hm
  have hf_fn : FUNCT_1.isFunction f := FUNCT_4.pairMapsTo_isFunction _ _ _ _
  have hf_dom : RELAT_1.dom f = WAYBEL18.Sierpinski_Space.{u}.carrier := (FUNCT_4.th62 _ _ _ _).1
  have hg_fn : FUNCT_1.isFunction g := FUNCT_3.chi_isFunction V T.carrier
  have hg_dom : RELAT_1.dom g = T.carrier := FUNCT_3.chi_dom V T.carrier
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = WAYBEL18.Sierpinski_Space.{u}.carrier := by
    apply TARSKI.th1; intro w
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hwz⟩; obtain ⟨u, hwu, _⟩ := (RELAT_1.def8 f g w z).mp hwz
      exact hf_dom ▸ (RELAT_1.dom_iff f w).mpr ⟨u, hwu⟩
    · intro hwS
      have hfwT : FUNCT_1.apply f w ∈ T.carrier := by
        rcases (TARSKI.def2 _ _ w).mp hwS with rfl | rfl
        · rw [(FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).1 h01]; exact hy
        · rw [(FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).2]; exact hx
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f w), (RELAT_1.def8 f g w _).mpr
        ⟨FUNCT_1.apply f w, (FUNCT_1.th1 hf_fn.2).mpr ⟨hf_dom.symm ▸ hwS, rfl⟩,
          (FUNCT_1.th1 hg_fn.2).mpr ⟨hg_dom.symm ▸ hfwT, rfl⟩⟩⟩
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hf_fn hg_fn) (FUNCT_1.id_isFunction _)
    (hdom.trans (RELAT_1.th45 (X := _)).1.symm) (fun w hw => ?_)
  have hwS : w ∈ WAYBEL18.Sierpinski_Space.{u}.carrier := hdom ▸ hw
  rw [FUNCT_1.th13 hf_fn.2 hg_fn.2 (hf_dom.symm ▸ hwS), FUNCT_1.th18 hwS]
  rcases (TARSKI.def2 _ _ w).mp hwS with rfl | rfl
  · rw [(FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).1 h01]; exact (FUNCT_3.def3 hy).2 hyV
  · rw [(FUNCT_4.th63 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) y x).2]; exact (FUNCT_3.def3 hx).1 hxV

/-- `YELLOW16:49` — for subsets `V, W` of `T` and `S` a `TopAugmentation` of `BoolePoset 1`,
`V ⊆ W ↔ chi(V, T.carrier) ≤ chi(W, T.carrier)` pointwise in `S`. -/
theorem th49 {T : STRUCT_0.OneSorted.{u}} {V W : TarskiSet.{u}}
    (hVT : V ⊆ T.carrier) (_hWT : W ⊆ T.carrier)
    {S : WAYBEL_9.TopRelStr.{u}}
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) S) :
    V ⊆ W ↔ YELLOW_2.funcLe T.carrier S.toRelStr (FUNCT_3.chi V T.carrier) (FUNCT_3.chi W T.carrier) := by
  have h0B : (∅ : TarskiSet.{u}) ∈ (YELLOW_1.BoolePoset WAYBEL18.one1.{u}).carrier :=
    (ZFMISC_1.def1 _ _).mpr fun _ h => False.elim (not_mem_empty _ h)
  have h1B : WAYBEL18.one1.{u} ∈ (YELLOW_1.BoolePoset WAYBEL18.one1.{u}).carrier :=
    (ZFMISC_1.def1 _ _).mpr fun _ h => h
  have hSrel : S.toRelStr = YELLOW_1.BoolePoset WAYBEL18.one1.{u} := hAug
  rw [hSrel]
  constructor
  · intro hVW x hx
    by_cases hxV : x ∈ V
    · have hxW : x ∈ W := hVW x hxV
      refine ⟨WAYBEL18.one1, WAYBEL18.one1, h1B, h1B, ((FUNCT_3.def3 hx).1 hxV).symm, ((FUNCT_3.def3 hx).1 hxW).symm,
        (YELLOW_1.th2 h1B h1B).mpr (fun _ h => h)⟩
    · by_cases hxW : x ∈ W
      · refine ⟨∅, WAYBEL18.one1, h0B, h1B, ((FUNCT_3.def3 hx).2 hxV).symm, ((FUNCT_3.def3 hx).1 hxW).symm,
          (YELLOW_1.th2 h0B h1B).mpr (fun _ h => False.elim (not_mem_empty _ h))⟩
      · refine ⟨∅, ∅, h0B, h0B, ((FUNCT_3.def3 hx).2 hxV).symm, ((FUNCT_3.def3 hx).2 hxW).symm,
          (YELLOW_1.th2 h0B h0B).mpr (fun _ h => h)⟩
  · intro hle x hxV
    have hxT : x ∈ T.carrier := hVT x hxV
    obtain ⟨a, b, haB, hbB, ha, hb, hab⟩ := hle x hxT
    have hsub := (YELLOW_1.th2 haB hbB).mp hab
    rw [(FUNCT_3.def3 hxT).1 hxV] at ha
    exact Classical.byContradiction fun hnot => by
      rw [(FUNCT_3.def3 hxT).2 hnot] at hb
      have h0in : (∅ : TarskiSet.{u}) ∈ a := ha ▸ (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
      exact not_mem_empty (∅ : TarskiSet.{u}) (hb ▸ hsub (∅ : TarskiSet.{u}) h0in)

/-- `YELLOW16:50` — the diagonal (constant functions) full `SubRelStr` `R` of `L |^ X`
is isomorphic to `L`. -/
theorem th50 {L R : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X L) R)
    (hfull : YELLOW_0.isFull (YELLOW_1.powerRelStr X L) R)
    (hRcar : ∀ a, a ∈ R.carrier ↔ ∃ x, x ∈ L.carrier ∧ a = FUNCOP_1.mapsTo X x) :
    WAYBEL_1.areIsomorphic L R := by
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
  have hRne : R.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨l, hl⟩ := XBOOLE_0.th7 hLne
    exact mem_ne ((hRcar _).mpr ⟨l, hl, rfl⟩)
  let f := PBOOLE.msLambda L.carrier (fun x => FUNCOP_1.mapsTo X x)
  let g := PBOOLE.msLambda R.carrier (fun a => FUNCT_1.apply a x0)
  have hfms := PBOOLE.msLambda_isManySortedSet L.carrier (fun x => FUNCOP_1.mapsTo X x)
  have hgms := PBOOLE.msLambda_isManySortedSet R.carrier (fun a => FUNCT_1.apply a x0)
  have hf : FUNCT_2.isFunctionOf f L.carrier R.carrier :=
    FUNCT_2.functionOf_of hfms.1 hfms.2 fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfms.1.2).mp hy
      rw [PBOOLE.msLambda_apply _ (hfms.2 ▸ hx)]
      exact (hRcar _).mpr ⟨x, hfms.2 ▸ hx, rfl⟩
  have hg : FUNCT_2.isFunctionOf g R.carrier L.carrier :=
    FUNCT_2.functionOf_of hgms.1 hgms.2 fun y hy => by
      obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hgms.1.2).mp hy
      have haR : a ∈ R.carrier := hgms.2 ▸ ha
      rw [PBOOLE.msLambda_apply _ haR]
      obtain ⟨x, hxL, rfl⟩ := (hRcar a).mp haR
      rw [FUNCOP_1.th7 hx0]; exact hxL
  have hfm : ORDERS_3.isMonotone L R f := fun x y hx hy hxy => by
    rw [PBOOLE.msLambda_apply _ hx, PBOOLE.msLambda_apply _ hy]
    have hxR : FUNCOP_1.mapsTo X x ∈ R.carrier := (hRcar _).mpr ⟨x, hx, rfl⟩
    have hyR : FUNCOP_1.mapsTo X y ∈ R.carrier := (hRcar _).mpr ⟨y, hy, rfl⟩
    refine full_le hfull hxR hyR ((YELLOW_1.powerRelStr_le_iff (hsub.1 _ hxR) (hsub.1 _ hyR)).mpr fun i hi => ?_)
    rw [FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]; exact hxy
  have hgm : ORDERS_3.isMonotone R L g := fun a b ha hb hab => by
    rw [PBOOLE.msLambda_apply _ ha, PBOOLE.msLambda_apply _ hb]
    exact (YELLOW_1.powerRelStr_le_iff (hsub.1 a ha) (hsub.1 b hb)).mp (hsub.2 _ hab) x0 hx0
  have hgf : RELAT_1.comp g f = RELAT_1.id R.carrier := by
    have hc := comp_isFunctionOf hLne hRne hg hf
    refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hRne).trans (RELAT_1.th45 (X := _)).1.symm) (fun a ha => ?_)
    have haR : a ∈ R.carrier := FUNCT_2.functionOf_dom_eq hc hRne ▸ ha
    rw [FUNCT_1.th13 hgms.1.2 hfms.1.2 (hgms.2.symm ▸ haR), FUNCT_1.th18 haR, PBOOLE.msLambda_apply _ haR]
    obtain ⟨x, hxL, rfl⟩ := (hRcar a).mp haR
    rw [FUNCOP_1.th7 hx0, PBOOLE.msLambda_apply _ hxL]
  have hfg : RELAT_1.comp f g = RELAT_1.id L.carrier := by
    have hc := comp_isFunctionOf hRne hLne hf hg
    refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hLne).trans (RELAT_1.th45 (X := _)).1.symm) (fun x hx => ?_)
    have hxL : x ∈ L.carrier := FUNCT_2.functionOf_dom_eq hc hLne ▸ hx
    rw [FUNCT_1.th13 hfms.1.2 hgms.1.2 (hfms.2.symm ▸ hxL), FUNCT_1.th18 hxL,
        PBOOLE.msLambda_apply _ hxL, PBOOLE.msLambda_apply _ ((hRcar _).mpr ⟨x, hxL, rfl⟩), FUNCOP_1.th7 hx0]
  exact (th16 hLne hRne).mpr ⟨f, g, hf, hg, hfm, hgm, hgf, hfg⟩

/-- `YELLOW16:51` — `S, T are_homeomorphic` iff there exist continuous two-sided inverses
`f : S → T` and `g : T → S`. -/
theorem th51 {S T : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    T_0TOPSP.areHomeomorphic S T ↔
      ∃ f g, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
        FUNCT_2.isFunctionOf g T.carrier S.carrier ∧
        PRE_TOPC.isContinuous S T f ∧ PRE_TOPC.isContinuous T S g ∧
        RELAT_1.comp g f = RELAT_1.id T.carrier ∧
        RELAT_1.comp f g = RELAT_1.id S.carrier := by
  constructor
  · rintro ⟨f, hf⟩
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hf.1.1.1 hf.2.2.2.1)
        ((RELAT_1.th20 (R := f)).1.symm.trans hf.2.2.1)
        (by change RELAT_1.rng (RELAT_1.converse f) ⊆ _; rw [(RELAT_1.th20 (R := f)).2.symm, hf.2.1])
    have hdomi : RELAT_1.dom (FUNCT_1.inv f) = T.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
    refine ⟨f, FUNCT_1.inv f, hf.1, hinv_fn, hf.2.2.2.2.1, hf.2.2.2.2.2, ?_, ?_⟩
    · have hc := comp_isFunctionOf hSne hTne hinv_fn hf.1
      refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hTne).trans (RELAT_1.th45 (X := _)).1.symm) (fun y hy => ?_)
      have hyT : y ∈ T.carrier := FUNCT_2.functionOf_dom_eq hc hTne ▸ hy
      rw [FUNCT_1.th13 hinv_fn.1.1.2 hf.1.1.1.2 (hdomi.symm ▸ hyT), FUNCT_1.th18 hyT]
      exact (FUNCT_1.th35 hf.1.1.1 hf.2.2.2.1 (hf.2.2.1.symm ▸ hyT)).1
    · have hc := comp_isFunctionOf hTne hSne hf.1 hinv_fn
      refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hSne).trans (RELAT_1.th45 (X := _)).1.symm) (fun x hx => ?_)
      have hxS : x ∈ S.carrier := FUNCT_2.functionOf_dom_eq hc hSne ▸ hx
      rw [FUNCT_1.th13 hf.1.1.1.2 hinv_fn.1.1.2 (hf.2.1.symm ▸ hxS), FUNCT_1.th18 hxS]
      exact (FUNCT_1.th34 hf.1.1.1 hf.2.2.2.1 (hf.2.1.symm ▸ hxS)).1
  · rintro ⟨f, g, hf, hg, hfc, hgc, hgf, hfg⟩
    have hdomf : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
    have hdomg : RELAT_1.dom g = T.carrier := FUNCT_2.functionOf_dom_eq hg hSne
    have h11 : FUNCT_1.isOneToOne f := fun x1 x2 hx1 hx2 heq => by
      have hx1S : x1 ∈ S.carrier := hdomf ▸ hx1
      have hx2S : x2 ∈ S.carrier := hdomf ▸ hx2
      have h1 := congrArg (fun k => FUNCT_1.apply k x1) hfg
      have h2 := congrArg (fun k => FUNCT_1.apply k x2) hfg
      rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 hx1, FUNCT_1.th18 hx1S] at h1
      rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 hx2, FUNCT_1.th18 hx2S] at h2
      rw [← h1, heq, h2]
    have hrng : RELAT_1.rng f = T.carrier := by
      apply TARSKI.th1; intro y
      constructor
      · intro hy; obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
      · intro hyT
        have h1 := congrArg (fun k => FUNCT_1.apply k y) hgf
        rw [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hyT), FUNCT_1.th18 hyT] at h1
        exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨FUNCT_1.apply g y, hdomf.symm ▸ FUNCT_2.th5 hg hSne hyT, h1.symm⟩
    have hinv_eq : FUNCT_1.inv f = g := by
      have hdomi : RELAT_1.dom (FUNCT_1.inv f) = T.carrier := (RELAT_1.th20 (R := f)).1.symm.trans hrng
      refine FUNCT_1.th2 (FUNCT_1.inv_isFunction hf.1.1 h11) hg.1.1 (hdomi.trans hdomg.symm) (fun y hy => ?_)
      have hyT : y ∈ T.carrier := hdomi ▸ hy
      have hgyS : FUNCT_1.apply g y ∈ S.carrier := FUNCT_2.th5 hg hSne hyT
      have hfgy : FUNCT_1.apply f (FUNCT_1.apply g y) = y := by
        have h1 := congrArg (fun k => FUNCT_1.apply k y) hgf
        rwa [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hyT), FUNCT_1.th18 hyT] at h1
      have h34 := (FUNCT_1.th34 hf.1.1 h11 (hdomf.symm ▸ hgyS)).1
      rwa [hfgy] at h34
    exact ⟨f, hf, hdomf, hrng, h11, hfc, hinv_eq.symm ▸ hgc⟩

/-- `YELLOW16:52` — if `f * g = id S` and `h : S → R` is a homeomorphism, then
`(h * f) * (g * h⁻¹) = id R`. -/
theorem th52 {T S R : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {f g h : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hgf : RELAT_1.comp g f = RELAT_1.id S.carrier)
    (hh : TOPS_2.isHomeomorphism S R h) :
    RELAT_1.comp (RELAT_1.comp (FUNCT_1.inv h) g) (RELAT_1.comp f h) = RELAT_1.id R.carrier := by
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) R.carrier S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hh.1.1.1 hh.2.2.2.1)
      ((RELAT_1.th20 (R := h)).1.symm.trans hh.2.2.1)
      (by change RELAT_1.rng (RELAT_1.converse h) ⊆ _; rw [(RELAT_1.th20 (R := h)).2.symm, hh.2.1])
  have hc1 := comp_isFunctionOf hSne hTne hinv_fn hg
  have hc2 := comp_isFunctionOf hSne hRne hf hh.1
  have hc := comp_isFunctionOf hTne hRne hc1 hc2
  have hdom1 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv h) g) = R.carrier := FUNCT_2.functionOf_dom_eq hc1 hTne
  have hdomf : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hdomg : RELAT_1.dom g = S.carrier := FUNCT_2.functionOf_dom_eq hg hTne
  have hdomi : RELAT_1.dom (FUNCT_1.inv h) = R.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
  refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hRne).trans (RELAT_1.th45 (X := _)).1.symm) (fun r hr => ?_)
  have hrR : r ∈ R.carrier := FUNCT_2.functionOf_dom_eq hc hRne ▸ hr
  have hirS : FUNCT_1.apply (FUNCT_1.inv h) r ∈ S.carrier := FUNCT_2.th5 hinv_fn hSne hrR
  have hgirT : FUNCT_1.apply g (FUNCT_1.apply (FUNCT_1.inv h) r) ∈ T.carrier := FUNCT_2.th5 hg hTne hirS
  rw [FUNCT_1.th13 hc1.1.1.2 hc2.1.1.2 (hdom1.symm ▸ hrR),
      FUNCT_1.th13 hinv_fn.1.1.2 hg.1.1.2 (hdomi.symm ▸ hrR),
      FUNCT_1.th13 hf.1.1.2 hh.1.1.1.2 (hdomf.symm ▸ hgirT),
      FUNCT_1.th18 hrR]
  have h1 := congrArg (fun k => FUNCT_1.apply k (FUNCT_1.apply (FUNCT_1.inv h) r)) hgf
  rw [FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hdomg.symm ▸ hirS), FUNCT_1.th18 hirS] at h1
  rw [h1]
  exact (FUNCT_1.th35 hh.1.1.1 hh.2.2.2.1 (hh.2.2.1.symm ▸ hrR)).1

/-- `YELLOW16:53` — if `S is_Retract_of T` and `S, R are_homeomorphic`, then `R is_Retract_of T`. -/
theorem th53 {T S R : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hret : WAYBEL18.isRetractOf S T) (hhom : T_0TOPSP.areHomeomorphic S R) :
    WAYBEL18.isRetractOf R T := WAYBEL25.th9 hSne hRne hhom hret

/-- `YELLOW16:54` — the inclusion `incl(S, T) : S → T` of a subspace is continuous. -/
theorem th54 {T S : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hsub : PRE_TOPC.isSubSpace S T) :
    PRE_TOPC.isContinuous S T (TMAP_1.incl S) := TMAP_1.th87 hTne hsub

/-- `YELLOW16:55` — for a retraction `f : T → S`, `f * incl(S, T) = id S`. -/
theorem th55 {T S : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace S T) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hret : BORSUK_1.isRetraction S f) :
    RELAT_1.comp (TMAP_1.incl S) f = RELAT_1.id S.carrier := by
  have hincl_fn : FUNCT_2.isFunctionOf (TMAP_1.incl S) S.carrier T.carrier := TMAP_1.incl_isFunctionOf hsub
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨s, hs⟩ := XBOOLE_0.th7 hSne; exact mem_ne (hsub.1 s hs)
  have hc := comp_isFunctionOf hTne hSne hincl_fn hf
  refine FUNCT_1.th2 hc.1.1 (FUNCT_1.id_isFunction _) ((FUNCT_2.functionOf_dom_eq hc hSne).trans (RELAT_1.th45 (X := _)).1.symm) (fun s hs => ?_)
  have hsS : s ∈ S.carrier := FUNCT_2.functionOf_dom_eq hc hSne ▸ hs
  rw [FUNCT_1.th13 hincl_fn.1.1.2 hf.1.1.2 ((RELAT_1.th45 (X := S.carrier)).1.symm ▸ hsS),
      TMAP_1.th84 hsS, FUNCT_1.th18 hsS]
  exact hret s hsS

/-- `YELLOW16:56` — if `S` is a subspace retract (`BORSUK_1.isRetractOf S T`), then
`WAYBEL18.isRetractOf S T`. -/
theorem th56 {T S : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace S T) (hret : BORSUK_1.isRetractOf S T) :
    WAYBEL18.isRetractOf S T := by
  obtain ⟨f, hf, hfc, hretf⟩ := hret
  exact (WAYBEL25.def1_redef hSne hTne).mpr
    ⟨TMAP_1.incl S, f, TMAP_1.incl_isFunctionOf hsub, th54 hTne hsub, hf, hfc, th55 hSne hsub hf hretf⟩

/-- `YELLOW16:57` — `R is_Retract_of T` iff there is a non-empty subspace `S` of `T` such that
`S is_a_retract_of T` (`BORSUK_1`) and `S, R are_homeomorphic`. -/
theorem th57 {R T : PRE_TOPC.TopStruct.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL18.isRetractOf R T ↔
      ∃ S : PRE_TOPC.TopStruct.{u}, S.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace S T ∧ BORSUK_1.isRetractOf S T ∧ T_0TOPSP.areHomeomorphic S R := by
  constructor
  · intro hret
    obtain ⟨f, hf, hfc, hff, hhom⟩ := hret
    let S := WAYBEL18.Image T f
    have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL18.Image_nonempty (X := T.toOneSorted) hTne hTne hf
    have hsub : PRE_TOPC.isSubSpace S T :=
      ⟨fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2,
       fun P hP => by
         change P ∈ AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng f)) _ ↔ _
         rw [AXIOMS.sep_iff]
         exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ P).mpr hP, p⟩⟩⟩
    have hcf : FUNCT_2.isFunctionOf (WAYBEL18.corestr f) T.carrier S.carrier :=
      WAYBEL18.corestr_isFunctionOf (X := T.toOneSorted) hTne hf
    have hcfc : PRE_TOPC.isContinuous T S (WAYBEL18.corestr f) := WAYBEL18.th10 hTne hTne hf hfc
    have hretS : BORSUK_1.isRetraction S (WAYBEL18.corestr f) := fun y hy => by
      obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
      change FUNCT_1.apply f y = y
      rw [hxy, ← FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hx, hff]
    exact ⟨S, hSne, hsub, ⟨WAYBEL18.corestr f, hcf, hcfc, hretS⟩, hhom⟩
  · rintro ⟨S, hSne, hsub, hretS, hhom⟩
    exact th53 hSne hRne (th56 hTne hSne hsub hretS) hhom

end YELLOW16
