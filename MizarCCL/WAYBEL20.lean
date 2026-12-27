module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FINSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.EQREL_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.QUANTAL1
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_3
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL13
public import MizarCCL.WAYBEL15
public import MizarCCL.WAYBEL16

/-!
# WAYBEL20: Kernel Projections and Quotient Lattices

Full 1-to-1 translation of Mizar article `WAYBEL20` by Piotr Rudnicki (1998),
formalizing Sections I-2.7 through I-2.15 of the *Compendium of Continuous Lattices*:
- Preliminaries on product maps, projections, infs/sups in products, corestrictions, and compositions (`Th1`–`Th28`),
- Bounds and continuity of arbitrary products of continuous complete lattices (`Th29`–`Th33`, Theorem I-2.7(i)),
- `CLCongruence`, `kernel_op`, `kernel_congruence`, and quotient lattices `L ./. R` (`Def1`–`Def5`, `Th34`–`Th44`, Theorem I-2.11, Corollary I-2.13, Theorem I-2.14, Proposition I-2.15).
-/

@[expose] public section

namespace WAYBEL20

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (TARSKI.th1 fun x => ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim (not_mem_empty x hx)⟩)

private theorem pair_mem_id_iff {X a b : TarskiSet.{u}} :
    TARSKI.pair a b ∈ RELAT_1.id X ↔ a ∈ X ∧ a = b :=
  RELAT_1.def10 X a b

private theorem mem_productFunc_iff {f g a b c d : TarskiSet.{u}}
    (ha : a ∈ RELAT_1.dom f) (hb : b ∈ RELAT_1.dom g) :
    TARSKI.pair (TARSKI.pair a b) (TARSKI.pair c d) ∈ FUNCT_3.productFunc f g ↔
      c = FUNCT_1.apply f a ∧ d = FUNCT_1.apply g b := by
  have hfn := FUNCT_3.productFunc_isFunction f g
  have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.productFunc f g) := by
    rw [FUNCT_3.productFunc_dom]; exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
  rw [FUNCT_1.th1 hfn.2]
  have happ : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair a b) =
      TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply g b) := FUNCT_3.def8 ha hb
  rw [happ]
  exact ⟨fun ⟨_, heq⟩ => let ⟨h1, h2⟩ := XTUPLE_0.th1 heq; ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨hdom, by rw [h1, h2]⟩⟩

/-! ## Preliminaries (`Th1`–`Th28`) -/

/-- Mizar `WAYBEL20:1` — for `S ⊆ id X`, `proj1 S = proj2 S`. -/
theorem th1 {X S : TarskiSet.{u}} (hS : S ⊆ RELAT_1.id X) :
    XTUPLE_0.proj1 S = XTUPLE_0.proj2 S := by
  apply TARSKI.th1; intro x
  rw [XTUPLE_0.def4, XTUPLE_0.def5]
  constructor
  · rintro ⟨y, hxy⟩
    have ⟨_, heq⟩ := pair_mem_id_iff.mp (hS _ hxy)
    exact ⟨x, heq ▸ hxy⟩
  · rintro ⟨y, hyx⟩
    have ⟨_, heq⟩ := pair_mem_id_iff.mp (hS _ hyx)
    exact ⟨x, heq ▸ hyx⟩

/-- Mizar `WAYBEL20:2` — for `f : X → Y`, `[:f, f:]⁻¹(id Y)` is an equivalence relation on `X`. -/
theorem th2 {X Y f : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) :
    EQREL_1.isEquivalenceRelation X (RELAT_1.invimage (FUNCT_3.productFunc f f) (RELAT_1.id Y)) := by
  have hfdom : RELAT_1.dom f = X := hf.2.1 hYne
  let R := RELAT_1.invimage (FUNCT_3.productFunc f f) (RELAT_1.id Y)
  have hmem : ∀ a b, TARSKI.pair a b ∈ R ↔ a ∈ X ∧ b ∈ X ∧ FUNCT_1.apply f a = FUNCT_1.apply f b := by
    intro a b
    rw [RELAT_1.def14]
    constructor
    · rintro ⟨q, hpq, hqid⟩
      have hpdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.productFunc f f) :=
        (RELAT_1.dom_iff _ _).mpr ⟨q, hpq⟩
      rw [FUNCT_3.productFunc_dom, hfdom] at hpdom
      have ⟨ha, hb⟩ := ZFMISC_1.th87.mp hpdom
      have hqeq : q = TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
        have h1 := ((FUNCT_1.th1 (FUNCT_3.productFunc_isFunction f f).2).mp hpq).2
        rw [h1]; exact FUNCT_3.def8 (hfdom.symm ▸ ha) (hfdom.symm ▸ hb)
      rw [hqeq] at hqid
      exact ⟨ha, hb, (pair_mem_id_iff.mp hqid).2⟩
    · rintro ⟨ha, hb, heq⟩
      have hfaY : FUNCT_1.apply f a ∈ Y := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ ha)))).2
      refine ⟨TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply f b), ?_, pair_mem_id_iff.mpr ⟨hfaY, heq⟩⟩
      exact (mem_productFunc_iff (hfdom.symm ▸ ha) (hfdom.symm ▸ hb)).mpr ⟨rfl, rfl⟩
  have hRsub : R ⊆ ZFMISC_1.product X X := by
    intro p hp
    obtain ⟨q, hpq, _⟩ := (RELAT_1.def14 _ _ p).mp hp
    have hpdom : p ∈ RELAT_1.dom (FUNCT_3.productFunc f f) := (RELAT_1.dom_iff _ _).mpr ⟨q, hpq⟩
    rwa [FUNCT_3.productFunc_dom, hfdom] at hpdom
  have hRrel : RELSET_1.isRelationOf R X X := hRsub
  have hrefl : RELAT_2.isReflexiveIn R X := fun a ha => (hmem a a).mpr ⟨ha, ha, rfl⟩
  have htot : PARTFUN1.isTotal R X := by
    apply TARSKI.th1; intro a
    rw [RELAT_1.dom_iff]
    exact ⟨fun ⟨b, hab⟩ => (ZFMISC_1.th87.mp (hRsub _ hab)).1, fun ha => ⟨a, hrefl a ha⟩⟩
  have hsym : RELAT_2.isSymmetric R := fun a b _ _ hab => by
    have ⟨ha, hb, heq⟩ := (hmem a b).mp hab
    exact (hmem b a).mpr ⟨hb, ha, heq.symm⟩
  have htr : RELAT_2.isTransitive R := fun a b c _ _ _ hab hbc => by
    have ⟨ha, _, h1⟩ := (hmem a b).mp hab
    have ⟨_, hc, h2⟩ := (hmem b c).mp hbc
    exact (hmem a c).mpr ⟨ha, hc, h1.trans h2⟩
  exact ⟨hRrel, htot, hsym, htr⟩

/-- Mizar `WAYBEL20` redefinition coherence: `[:f, g:]` is a `Function of [:L1, L2:], [:T1, T2:]`. -/
theorem productFunc_isFunctionOf {L1 L2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier T2.carrier) :
    FUNCT_2.isFunctionOf (FUNCT_3.productFunc f g)
      (YELLOW_3.prodRelStr L1 L2).carrier (YELLOW_3.prodRelStr T1 T2).carrier := by
  have hfn := FUNCT_3.productFunc_isFunction f g
  have hdom : RELAT_1.dom (FUNCT_3.productFunc f g) = (YELLOW_3.prodRelStr L1 L2).carrier := by
    rw [FUNCT_3.productFunc_dom, hf.2.1 hT1ne, hg.2.1 hT2ne]; rfl
  have hrel : FUNCT_3.productFunc f g ⊆
      ZFMISC_1.product (YELLOW_3.prodRelStr L1 L2).carrier (YELLOW_3.prodRelStr T1 T2).carrier := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := hfn.1 p hp
    have ha : a ∈ RELAT_1.dom (FUNCT_3.productFunc f g) := (RELAT_1.dom_iff _ _).mpr ⟨b, hp⟩
    rw [hdom] at ha
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha
    have hbeq : b = TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) :=
      (((FUNCT_1.th1 hfn.2).mp hp).2).trans (FUNCT_3.def8 ((hf.2.1 hT1ne).symm ▸ hx) ((hg.2.1 hT2ne).symm ▸ hy))
    rw [hbeq]
    have hfx := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hT1ne).symm ▸ hx)))).2
    have hgy := (ZFMISC_1.th87.mp (hg.1.2 _ (FUNCT_1.def2.1 ((hg.2.1 hT2ne).symm ▸ hy)))).2
    exact ZFMISC_1.th87.mpr ⟨ha, ZFMISC_1.th87.mpr ⟨hfx, hgy⟩⟩
  refine ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h0 => ?_⟩
  obtain ⟨t1, ht1⟩ := exists_mem_of_ne_empty hT1ne
  obtain ⟨t2, ht2⟩ := exists_mem_of_ne_empty hT2ne
  exact False.elim (not_mem_empty (TARSKI.pair t1 t2) (h0 ▸ ZFMISC_1.th87.mpr ⟨ht1, ht2⟩))

/-- Mizar `WAYBEL20:3` — `proj1 ([:f, g:].:X) ⊆ f.:proj1 X ∧ proj2 ([:f, g:].:X) ⊆ g.:proj2 X`. -/
theorem th3 {f g X : TarskiSet.{u}} :
    XTUPLE_0.proj1 (RELAT_1.image (FUNCT_3.productFunc f g) X) ⊆ RELAT_1.image f (XTUPLE_0.proj1 X) ∧
      XTUPLE_0.proj2 (RELAT_1.image (FUNCT_3.productFunc f g) X) ⊆ RELAT_1.image g (XTUPLE_0.proj2 X) := by
  have hfn := FUNCT_3.productFunc_isFunction f g
  constructor
  · intro c hc
    obtain ⟨d, hcd⟩ := (XTUPLE_0.def4 _ c).mp hc
    obtain ⟨p, hpcd, hpX⟩ := (RELAT_1.def13 _ X _).mp hcd
    have hpdom : p ∈ RELAT_1.dom (FUNCT_3.productFunc f g) := (RELAT_1.dom_iff _ _).mpr ⟨_, hpcd⟩
    rw [FUNCT_3.productFunc_dom] at hpdom
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpdom
    have ⟨hcEq, _⟩ := (mem_productFunc_iff ha hb).mp hpcd
    rw [hcEq]
    exact (RELAT_1.def13 f _ _).mpr ⟨a, FUNCT_1.def2.1 ha, (XTUPLE_0.def4 X a).mpr ⟨b, hpX⟩⟩
  · intro d hd
    obtain ⟨c, hcd⟩ := (XTUPLE_0.def5 _ d).mp hd
    obtain ⟨p, hpcd, hpX⟩ := (RELAT_1.def13 _ X _).mp hcd
    have hpdom : p ∈ RELAT_1.dom (FUNCT_3.productFunc f g) := (RELAT_1.dom_iff _ _).mpr ⟨_, hpcd⟩
    rw [FUNCT_3.productFunc_dom] at hpdom
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpdom
    have ⟨_, hdEq⟩ := (mem_productFunc_iff ha hb).mp hpcd
    rw [hdEq]
    exact (RELAT_1.def13 g _ _).mpr ⟨b, FUNCT_1.def2.1 hb, (XTUPLE_0.def5 X b).mpr ⟨a, hpX⟩⟩

/-- Mizar `WAYBEL20:4` — if `X ⊆ [:dom f, dom g:]`, then
`proj1 ([:f, g:].:X) = f.:proj1 X ∧ proj2 ([:f, g:].:X) = g.:proj2 X`. -/
theorem th4 {f g X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hX : X ⊆ ZFMISC_1.product (RELAT_1.dom f) (RELAT_1.dom g)) :
    XTUPLE_0.proj1 (RELAT_1.image (FUNCT_3.productFunc f g) X) = RELAT_1.image f (XTUPLE_0.proj1 X) ∧
      XTUPLE_0.proj2 (RELAT_1.image (FUNCT_3.productFunc f g) X) = RELAT_1.image g (XTUPLE_0.proj2 X) := by
  have ⟨h1, h2⟩ := th3 (f := f) (g := g) (X := X)
  constructor
  · apply TARSKI.th1; intro c
    refine ⟨fun hc => h1 c hc, fun hc => ?_⟩
    obtain ⟨a, hac, ha1⟩ := (RELAT_1.def13 f _ c).mp hc
    obtain ⟨b, habX⟩ := (XTUPLE_0.def4 X a).mp ha1
    have ⟨ha, hb⟩ := ZFMISC_1.th87.mp (hX _ habX)
    have hceq : c = FUNCT_1.apply f a := ((FUNCT_1.th1 hf.2).mp hac).2
    refine (XTUPLE_0.def4 _ c).mpr ⟨FUNCT_1.apply g b, (RELAT_1.def13 _ X _).mpr
      ⟨TARSKI.pair a b, (mem_productFunc_iff ha hb).mpr ⟨hceq, rfl⟩, habX⟩⟩
  · apply TARSKI.th1; intro d
    refine ⟨fun hd => h2 d hd, fun hd => ?_⟩
    obtain ⟨b, hbd, hb2⟩ := (RELAT_1.def13 g _ d).mp hd
    obtain ⟨a, habX⟩ := (XTUPLE_0.def5 X b).mp hb2
    have ⟨ha, hb⟩ := ZFMISC_1.th87.mp (hX _ habX)
    have hdeq : d = FUNCT_1.apply g b := ((FUNCT_1.th1 hg.2).mp hbd).2
    refine (XTUPLE_0.def5 _ d).mpr ⟨FUNCT_1.apply f a, (RELAT_1.def13 _ X _).mpr
      ⟨TARSKI.pair a b, (mem_productFunc_iff ha hb).mpr ⟨rfl, hdeq⟩, habX⟩⟩

/-- Mizar `WAYBEL20:5` — if `ex_inf_of ∅, S`, then `S` is upper-bounded. -/
theorem th5 {S : ORDERS_2.RelStr.{u}} (hex : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) S) :
    YELLOW_0.isUpperBounded S := by
  obtain ⟨t, ht, _, hglb, _⟩ := hex
  exact ⟨t, ht, fun x hx _ => hglb x hx (fun _ _ h0 => False.elim (not_mem_empty _ h0))⟩

/-- Mizar `WAYBEL20:6` — if `ex_sup_of ∅, S`, then `S` is lower-bounded. -/
theorem th6 {S : ORDERS_2.RelStr.{u}} (hex : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) S) :
    YELLOW_0.isLowerBounded S := by
  obtain ⟨b, hb, _, hlub, _⟩ := hex
  exact ⟨b, hb, fun x hx _ => hlub x hx (fun _ _ h0 => False.elim (not_mem_empty _ h0))⟩

/-- Mizar `WAYBEL20:7` — generalized `YELLOW_3:47` / `YELLOW10:6`:
if `ex_inf_of D, [:L1, L2:]`, then `inf D = [inf proj1 D, inf proj2 D]` (and both exist). -/
theorem th7 {L1 L2 : ORDERS_2.RelStr.{u}}
    (_h1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {D : TarskiSet.{u}} (hD : D ⊆ (YELLOW_3.prodRelStr L1 L2).carrier)
    (hex : YELLOW_0.exInfOf D (YELLOW_3.prodRelStr L1 L2)) :
    YELLOW_0.exInfOf (XTUPLE_0.proj1 D) L1 ∧ YELLOW_0.exInfOf (XTUPLE_0.proj2 D) L2 ∧
      YELLOW_0.inf D (YELLOW_3.prodRelStr L1 L2) =
        TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) L1) (YELLOW_0.inf (XTUPLE_0.proj2 D) L2) := by
  have hinfMem : YELLOW_0.inf D (YELLOW_3.prodRelStr L1 L2) ∈ (YELLOW_3.prodRelStr L1 L2).carrier :=
    (YELLOW_0.def10 hex).1
  obtain ⟨a, b, ha, hb, hab⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier _).mp hinfMem
  have h1lb : LATTICE3.isLEThan L1 a (XTUPLE_0.proj1 D) := by
    intro x hx hx1
    obtain ⟨y, hxyD⟩ := (XTUPLE_0.def4 D x).mp hx1
    have hy := (ZFMISC_1.th87.mp (hD _ hxyD)).2
    have hle := (YELLOW_0.def10 hex).2.1 (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩) hxyD
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).1
  have h2lb : LATTICE3.isLEThan L2 b (XTUPLE_0.proj2 D) := by
    intro y hy hy2
    obtain ⟨x, hxyD⟩ := (XTUPLE_0.def5 D y).mp hy2
    have hx := (ZFMISC_1.th87.mp (hD _ hxyD)).1
    have hle := (YELLOW_0.def10 hex).2.1 (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩) hxyD
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).2
  have h1glb : ∀ c, c ∈ L1.carrier → LATTICE3.isLEThan L1 c (XTUPLE_0.proj1 D) → ORDERS_2.le L1 c a := by
    intro c hc hclb
    have hcb_lb : LATTICE3.isLEThan (YELLOW_3.prodRelStr L1 L2) (TARSKI.pair c b) D := by
      intro p hp hpD
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier p).mp hp
      exact YELLOW_3.th11.mp ⟨hclb x hx ((XTUPLE_0.def4 D x).mpr ⟨y, hpD⟩),
        h2lb y hy ((XTUPLE_0.def5 D y).mpr ⟨x, hpD⟩)⟩
    have hle := (YELLOW_0.def10 hex).2.2.1 (TARSKI.pair c b) (ZFMISC_1.th87.mpr ⟨hc, hb⟩) hcb_lb
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).1
  have h2glb : ∀ d, d ∈ L2.carrier → LATTICE3.isLEThan L2 d (XTUPLE_0.proj2 D) → ORDERS_2.le L2 d b := by
    intro d hd hdlb
    have had_lb : LATTICE3.isLEThan (YELLOW_3.prodRelStr L1 L2) (TARSKI.pair a d) D := by
      intro p hp hpD
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier p).mp hp
      exact YELLOW_3.th11.mp ⟨h1lb x hx ((XTUPLE_0.def4 D x).mpr ⟨y, hpD⟩),
        hdlb y hy ((XTUPLE_0.def5 D y).mpr ⟨x, hpD⟩)⟩
    have hle := (YELLOW_0.def10 hex).2.2.1 (TARSKI.pair a d) (ZFMISC_1.th87.mpr ⟨ha, hd⟩) had_lb
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).2
  have hex1 : YELLOW_0.exInfOf (XTUPLE_0.proj1 D) L1 :=
    ⟨a, ha, h1lb, h1glb, fun u hu hulb huglb => ha1 u a hu ha (h1glb u hu hulb) (huglb a ha h1lb)⟩
  have hex2 : YELLOW_0.exInfOf (XTUPLE_0.proj2 D) L2 :=
    ⟨b, hb, h2lb, h2glb, fun u hu hulb huglb => ha2 u b hu hb (h2glb u hu hulb) (huglb b hb h2lb)⟩
  have haEq : YELLOW_0.inf (XTUPLE_0.proj1 D) L1 = a := ((YELLOW_0.def10 hex1).2.2.2 a ha h1lb h1glb).symm
  have hbEq : YELLOW_0.inf (XTUPLE_0.proj2 D) L2 = b := ((YELLOW_0.def10 hex2).2.2.2 b hb h2lb h2glb).symm
  exact ⟨hex1, hex2, by rw [hab, haEq, hbEq]⟩

/-- Mizar `WAYBEL20:8` — generalized `YELLOW_3:46` / `YELLOW10:5`:
if `ex_sup_of D, [:L1, L2:]`, then `sup D = [sup proj1 D, sup proj2 D]` (and both exist). -/
theorem th8 {L1 L2 : ORDERS_2.RelStr.{u}}
    (_h1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {D : TarskiSet.{u}} (hD : D ⊆ (YELLOW_3.prodRelStr L1 L2).carrier)
    (hex : YELLOW_0.exSupOf D (YELLOW_3.prodRelStr L1 L2)) :
    YELLOW_0.exSupOf (XTUPLE_0.proj1 D) L1 ∧ YELLOW_0.exSupOf (XTUPLE_0.proj2 D) L2 ∧
      YELLOW_0.sup D (YELLOW_3.prodRelStr L1 L2) =
        TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L1) (YELLOW_0.sup (XTUPLE_0.proj2 D) L2) := by
  have hsupMem : YELLOW_0.sup D (YELLOW_3.prodRelStr L1 L2) ∈ (YELLOW_3.prodRelStr L1 L2).carrier :=
    (YELLOW_0.def9 hex).1
  obtain ⟨a, b, ha, hb, hab⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier _).mp hsupMem
  have h1ub : LATTICE3.isSetLEThan L1 (XTUPLE_0.proj1 D) a := by
    intro x hx hx1
    obtain ⟨y, hxyD⟩ := (XTUPLE_0.def4 D x).mp hx1
    have hy := (ZFMISC_1.th87.mp (hD _ hxyD)).2
    have hle := (YELLOW_0.def9 hex).2.1 (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩) hxyD
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).1
  have h2ub : LATTICE3.isSetLEThan L2 (XTUPLE_0.proj2 D) b := by
    intro y hy hy2
    obtain ⟨x, hxyD⟩ := (XTUPLE_0.def5 D y).mp hy2
    have hx := (ZFMISC_1.th87.mp (hD _ hxyD)).1
    have hle := (YELLOW_0.def9 hex).2.1 (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩) hxyD
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).2
  have h1lub : ∀ c, c ∈ L1.carrier → LATTICE3.isSetLEThan L1 (XTUPLE_0.proj1 D) c → ORDERS_2.le L1 a c := by
    intro c hc hcub
    have hcb_ub : LATTICE3.isSetLEThan (YELLOW_3.prodRelStr L1 L2) D (TARSKI.pair c b) := by
      intro p hp hpD
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier p).mp hp
      exact YELLOW_3.th11.mp ⟨hcub x hx ((XTUPLE_0.def4 D x).mpr ⟨y, hpD⟩),
        h2ub y hy ((XTUPLE_0.def5 D y).mpr ⟨x, hpD⟩)⟩
    have hle := (YELLOW_0.def9 hex).2.2.1 (TARSKI.pair c b) (ZFMISC_1.th87.mpr ⟨hc, hb⟩) hcb_ub
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).1
  have h2lub : ∀ d, d ∈ L2.carrier → LATTICE3.isSetLEThan L2 (XTUPLE_0.proj2 D) d → ORDERS_2.le L2 b d := by
    intro d hd hdub
    have had_ub : LATTICE3.isSetLEThan (YELLOW_3.prodRelStr L1 L2) D (TARSKI.pair a d) := by
      intro p hp hpD
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier p).mp hp
      exact YELLOW_3.th11.mp ⟨h1ub x hx ((XTUPLE_0.def4 D x).mpr ⟨y, hpD⟩),
        hdub y hy ((XTUPLE_0.def5 D y).mpr ⟨x, hpD⟩)⟩
    have hle := (YELLOW_0.def9 hex).2.2.1 (TARSKI.pair a d) (ZFMISC_1.th87.mpr ⟨ha, hd⟩) had_ub
    rw [hab] at hle
    exact (YELLOW_3.th11.mpr hle).2
  have hex1 : YELLOW_0.exSupOf (XTUPLE_0.proj1 D) L1 :=
    ⟨a, ha, h1ub, h1lub, fun u hu huub hulub => ha1 u a hu ha (hulub a ha h1ub) (h1lub u hu huub)⟩
  have hex2 : YELLOW_0.exSupOf (XTUPLE_0.proj2 D) L2 :=
    ⟨b, hb, h2ub, h2lub, fun u hu huub hulub => ha2 u b hu hb (hulub b hb h2ub) (h2lub u hu huub)⟩
  have haEq : YELLOW_0.sup (XTUPLE_0.proj1 D) L1 = a := ((YELLOW_0.def9 hex1).2.2.2 a ha h1ub h1lub).symm
  have hbEq : YELLOW_0.sup (XTUPLE_0.proj2 D) L2 = b := ((YELLOW_0.def9 hex2).2.2.2 b hb h2ub h2lub).symm
  exact ⟨hex1, hex2, by rw [hab, haEq, hbEq]⟩

/-- Helper: `exInfOf` in `prodRelStr` from `exInfOf` on both projections. -/
private theorem prod_exInfOf_of_projs {T1 T2 : ORDERS_2.RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric T1) (ha2 : ORDERS_2.isAntisymmetric T2)
    {Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_3.prodRelStr T1 T2).carrier)
    (hex1 : YELLOW_0.exInfOf (XTUPLE_0.proj1 Y) T1) (hex2 : YELLOW_0.exInfOf (XTUPLE_0.proj2 Y) T2) :
    YELLOW_0.exInfOf Y (YELLOW_3.prodRelStr T1 T2) ∧
      YELLOW_0.inf Y (YELLOW_3.prodRelStr T1 T2) =
        TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 Y) T1) (YELLOW_0.inf (XTUPLE_0.proj2 Y) T2) := by
  let a := YELLOW_0.inf (XTUPLE_0.proj1 Y) T1
  let b := YELLOW_0.inf (XTUPLE_0.proj2 Y) T2
  have ha : a ∈ T1.carrier := (YELLOW_0.def10 hex1).1
  have hb : b ∈ T2.carrier := (YELLOW_0.def10 hex2).1
  have hlb : LATTICE3.isLEThan (YELLOW_3.prodRelStr T1 T2) (TARSKI.pair a b) Y := by
    intro p hp hpY
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T1.carrier T2.carrier p).mp hp
    exact YELLOW_3.th11.mp ⟨(YELLOW_0.def10 hex1).2.1 x hx ((XTUPLE_0.def4 Y x).mpr ⟨y, hpY⟩),
      (YELLOW_0.def10 hex2).2.1 y hy ((XTUPLE_0.def5 Y y).mpr ⟨x, hpY⟩)⟩
  have hglb : ∀ q, q ∈ (YELLOW_3.prodRelStr T1 T2).carrier →
      LATTICE3.isLEThan (YELLOW_3.prodRelStr T1 T2) q Y →
      ORDERS_2.le (YELLOW_3.prodRelStr T1 T2) q (TARSKI.pair a b) := by
    intro q hq hqlb
    obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 T1.carrier T2.carrier q).mp hq
    refine YELLOW_3.th11.mp ⟨(YELLOW_0.def10 hex1).2.2.1 c hc fun x hx hx1 => ?_,
      (YELLOW_0.def10 hex2).2.2.1 d hd fun y hy hy2 => ?_⟩
    · obtain ⟨y, hxyY⟩ := (XTUPLE_0.def4 Y x).mp hx1
      exact (YELLOW_3.th11.mpr (hqlb _ (hY _ hxyY) hxyY)).1
    · obtain ⟨x, hxyY⟩ := (XTUPLE_0.def5 Y y).mp hy2
      exact (YELLOW_3.th11.mpr (hqlb _ (hY _ hxyY) hxyY)).2
  have hanti : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr T1 T2) := by
    intro p q hp hq hpq hqp
    obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
    have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hpq
    have ⟨h3, h4⟩ := YELLOW_3.th11.mpr hqp
    rw [ha1 x1 x2 hx1 hx2 h1 h3, ha2 y1 y2 hy1 hy2 h2 h4]
  have hex : YELLOW_0.exInfOf Y (YELLOW_3.prodRelStr T1 T2) :=
    ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨ha, hb⟩, hlb, hglb,
      fun u hu hulb huglb => hanti u _ hu (ZFMISC_1.th87.mpr ⟨ha, hb⟩) (hglb u hu hulb) (huglb _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) hlb)⟩
  exact ⟨hex, ((YELLOW_0.def10 hex).2.2.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) hlb hglb).symm⟩

/-- Helper: `exSupOf` in `prodRelStr` from `exSupOf` on both projections. -/
private theorem prod_exSupOf_of_projs {T1 T2 : ORDERS_2.RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric T1) (ha2 : ORDERS_2.isAntisymmetric T2)
    {Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_3.prodRelStr T1 T2).carrier)
    (hex1 : YELLOW_0.exSupOf (XTUPLE_0.proj1 Y) T1) (hex2 : YELLOW_0.exSupOf (XTUPLE_0.proj2 Y) T2) :
    YELLOW_0.exSupOf Y (YELLOW_3.prodRelStr T1 T2) ∧
      YELLOW_0.sup Y (YELLOW_3.prodRelStr T1 T2) =
        TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 Y) T1) (YELLOW_0.sup (XTUPLE_0.proj2 Y) T2) := by
  let a := YELLOW_0.sup (XTUPLE_0.proj1 Y) T1
  let b := YELLOW_0.sup (XTUPLE_0.proj2 Y) T2
  have ha : a ∈ T1.carrier := (YELLOW_0.def9 hex1).1
  have hb : b ∈ T2.carrier := (YELLOW_0.def9 hex2).1
  have hub : LATTICE3.isSetLEThan (YELLOW_3.prodRelStr T1 T2) Y (TARSKI.pair a b) := by
    intro p hp hpY
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T1.carrier T2.carrier p).mp hp
    exact YELLOW_3.th11.mp ⟨(YELLOW_0.def9 hex1).2.1 x hx ((XTUPLE_0.def4 Y x).mpr ⟨y, hpY⟩),
      (YELLOW_0.def9 hex2).2.1 y hy ((XTUPLE_0.def5 Y y).mpr ⟨x, hpY⟩)⟩
  have hlub : ∀ q, q ∈ (YELLOW_3.prodRelStr T1 T2).carrier →
      LATTICE3.isSetLEThan (YELLOW_3.prodRelStr T1 T2) Y q →
      ORDERS_2.le (YELLOW_3.prodRelStr T1 T2) (TARSKI.pair a b) q := by
    intro q hq hqub
    obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 T1.carrier T2.carrier q).mp hq
    refine YELLOW_3.th11.mp ⟨(YELLOW_0.def9 hex1).2.2.1 c hc fun x hx hx1 => ?_,
      (YELLOW_0.def9 hex2).2.2.1 d hd fun y hy hy2 => ?_⟩
    · obtain ⟨y, hxyY⟩ := (XTUPLE_0.def4 Y x).mp hx1
      exact (YELLOW_3.th11.mpr (hqub _ (hY _ hxyY) hxyY)).1
    · obtain ⟨x, hxyY⟩ := (XTUPLE_0.def5 Y y).mp hy2
      exact (YELLOW_3.th11.mpr (hqub _ (hY _ hxyY) hxyY)).2
  have hanti : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr T1 T2) := by
    intro p q hp hq hpq hqp
    obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
    have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hpq
    have ⟨h3, h4⟩ := YELLOW_3.th11.mpr hqp
    rw [ha1 x1 x2 hx1 hx2 h1 h3, ha2 y1 y2 hy1 hy2 h2 h4]
  have hex : YELLOW_0.exSupOf Y (YELLOW_3.prodRelStr T1 T2) :=
    ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨ha, hb⟩, hub, hlub,
      fun u hu huub hulub => hanti u _ hu (ZFMISC_1.th87.mpr ⟨ha, hb⟩) (hulub _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) hub) (hlub u hu huub)⟩
  exact ⟨hex, ((YELLOW_0.def9 hex).2.2.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) hub hlub).symm⟩

/-- Mizar `WAYBEL20:9` — product of infs-preserving maps is infs-preserving. -/
theorem th9 {L1 L2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hL1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (haL1 : ORDERS_2.isAntisymmetric L1) (haL2 : ORDERS_2.isAntisymmetric L2)
    (haT1 : ORDERS_2.isAntisymmetric T1) (haT2 : ORDERS_2.isAntisymmetric T2)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier T2.carrier)
    (hfp : WAYBEL_0.isInfsPreserving L1 T1 f) (hgp : WAYBEL_0.isInfsPreserving L2 T2 g) :
    WAYBEL_0.isInfsPreserving (YELLOW_3.prodRelStr L1 L2) (YELLOW_3.prodRelStr T1 T2)
      (FUNCT_3.productFunc f g) := by
  intro X hX hexX
  have ⟨hex1, hex2, hinfEq⟩ := th7 hL1ne hL2ne haL1 haL2 hX hexX
  have h1sub : XTUPLE_0.proj1 X ⊆ L1.carrier := fun a ha => by
    obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha; exact (ZFMISC_1.th87.mp (hX _ hab)).1
  have h2sub : XTUPLE_0.proj2 X ⊆ L2.carrier := fun b hb => by
    obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb; exact (ZFMISC_1.th87.mp (hX _ hab)).2
  have hpr1 := hfp (XTUPLE_0.proj1 X) h1sub hex1
  have hpr2 := hgp (XTUPLE_0.proj2 X) h2sub hex2
  have hXdom : X ⊆ ZFMISC_1.product (RELAT_1.dom f) (RELAT_1.dom g) := by
    rw [hf.2.1 hT1ne, hg.2.1 hT2ne]; exact hX
  have ⟨hp1, hp2⟩ := th4 hf.1.1 hg.1.1 hXdom
  have hfg := productFunc_isFunctionOf hT1ne hT2ne hf hg
  have hImgSub : RELAT_1.image (FUNCT_3.productFunc f g) X ⊆ (YELLOW_3.prodRelStr T1 T2).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ X y).mp hy
    exact (ZFMISC_1.th87.mp (hfg.1.2 _ hxy)).2
  have ⟨hexImg, hinfImg⟩ := prod_exInfOf_of_projs haT1 haT2 hImgSub (hp1.symm ▸ hpr1.1) (hp2.symm ▸ hpr2.1)
  refine ⟨hexImg, ?_⟩
  rw [hinfImg, hp1, hp2, hpr1.2, hpr2.2, hinfEq]
  exact (FUNCT_3.def8 ((hf.2.1 hT1ne).symm ▸ (YELLOW_0.def10 hex1).1)
    ((hg.2.1 hT2ne).symm ▸ (YELLOW_0.def10 hex2).1)).symm

/-- Mizar `WAYBEL20:10` — product of filtered-infs-preserving maps is filtered-infs-preserving. -/
theorem th10 {L1 L2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hL1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (haL1 : ORDERS_2.isAntisymmetric L1) (haL2 : ORDERS_2.isAntisymmetric L2)
    (haT1 : ORDERS_2.isAntisymmetric T1) (haT2 : ORDERS_2.isAntisymmetric T2)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier T2.carrier)
    (hfp : WAYBEL_0.isFilteredInfsPreserving L1 T1 f)
    (hgp : WAYBEL_0.isFilteredInfsPreserving L2 T2 g) :
    WAYBEL_0.isFilteredInfsPreserving (YELLOW_3.prodRelStr L1 L2) (YELLOW_3.prodRelStr T1 T2)
      (FUNCT_3.productFunc f g) := by
  intro X hX hXne hXfil hexX
  have ⟨hex1, hex2, hinfEq⟩ := th7 hL1ne hL2ne haL1 haL2 hX hexX
  have h1sub : XTUPLE_0.proj1 X ⊆ L1.carrier := fun a ha => by
    obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha; exact (ZFMISC_1.th87.mp (hX _ hab)).1
  have h2sub : XTUPLE_0.proj2 X ⊆ L2.carrier := fun b hb => by
    obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb; exact (ZFMISC_1.th87.mp (hX _ hab)).2
  have h1ne : XTUPLE_0.proj1 X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hXne
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hX p hp)
    exact not_mem_empty a (h0 ▸ (XTUPLE_0.def4 X a).mpr ⟨b, hp⟩)
  have h2ne : XTUPLE_0.proj2 X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hXne
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hX p hp)
    exact not_mem_empty b (h0 ▸ (XTUPLE_0.def5 X b).mpr ⟨a, hp⟩)
  have h1fil : WAYBEL_0.isFiltered L1 (XTUPLE_0.proj1 X) := by
    intro a1 a2 _ _ ha1 ha2
    obtain ⟨b1, h1⟩ := (XTUPLE_0.def4 X a1).mp ha1
    obtain ⟨b2, h2⟩ := (XTUPLE_0.def4 X a2).mp ha2
    obtain ⟨p, hpP, hpX, hp1, hp2⟩ := hXfil _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨a, b, ha, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
    exact ⟨a, ha, (XTUPLE_0.def4 X a).mpr ⟨b, hpX⟩, (YELLOW_3.th11.mpr hp1).1, (YELLOW_3.th11.mpr hp2).1⟩
  have h2fil : WAYBEL_0.isFiltered L2 (XTUPLE_0.proj2 X) := by
    intro b1 b2 _ _ hb1 hb2
    obtain ⟨a1, h1⟩ := (XTUPLE_0.def5 X b1).mp hb1
    obtain ⟨a2, h2⟩ := (XTUPLE_0.def5 X b2).mp hb2
    obtain ⟨p, hpP, hpX, hp1, hp2⟩ := hXfil _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨a, b, _, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
    exact ⟨b, hb, (XTUPLE_0.def5 X b).mpr ⟨a, hpX⟩, (YELLOW_3.th11.mpr hp1).2, (YELLOW_3.th11.mpr hp2).2⟩
  have hpr1 := hfp (XTUPLE_0.proj1 X) h1sub h1ne h1fil hex1
  have hpr2 := hgp (XTUPLE_0.proj2 X) h2sub h2ne h2fil hex2
  have hXdom : X ⊆ ZFMISC_1.product (RELAT_1.dom f) (RELAT_1.dom g) := by
    rw [hf.2.1 hT1ne, hg.2.1 hT2ne]; exact hX
  have ⟨hp1, hp2⟩ := th4 hf.1.1 hg.1.1 hXdom
  have hfg := productFunc_isFunctionOf hT1ne hT2ne hf hg
  have hImgSub : RELAT_1.image (FUNCT_3.productFunc f g) X ⊆ (YELLOW_3.prodRelStr T1 T2).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ X y).mp hy
    exact (ZFMISC_1.th87.mp (hfg.1.2 _ hxy)).2
  have ⟨hexImg, hinfImg⟩ := prod_exInfOf_of_projs haT1 haT2 hImgSub (hp1.symm ▸ hpr1.1) (hp2.symm ▸ hpr2.1)
  refine ⟨hexImg, ?_⟩
  rw [hinfImg, hp1, hp2, hpr1.2, hpr2.2, hinfEq]
  exact (FUNCT_3.def8 ((hf.2.1 hT1ne).symm ▸ (YELLOW_0.def10 hex1).1)
    ((hg.2.1 hT2ne).symm ▸ (YELLOW_0.def10 hex2).1)).symm

/-- Mizar `WAYBEL20:11` — product of sups-preserving maps is sups-preserving. -/
theorem th11 {L1 L2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hL1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (haL1 : ORDERS_2.isAntisymmetric L1) (haL2 : ORDERS_2.isAntisymmetric L2)
    (haT1 : ORDERS_2.isAntisymmetric T1) (haT2 : ORDERS_2.isAntisymmetric T2)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier T2.carrier)
    (hfp : WAYBEL_0.isSupsPreserving L1 T1 f) (hgp : WAYBEL_0.isSupsPreserving L2 T2 g) :
    WAYBEL_0.isSupsPreserving (YELLOW_3.prodRelStr L1 L2) (YELLOW_3.prodRelStr T1 T2)
      (FUNCT_3.productFunc f g) := by
  intro X hX hexX
  have ⟨hex1, hex2, hsupEq⟩ := th8 hL1ne hL2ne haL1 haL2 hX hexX
  have h1sub : XTUPLE_0.proj1 X ⊆ L1.carrier := fun a ha => by
    obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha; exact (ZFMISC_1.th87.mp (hX _ hab)).1
  have h2sub : XTUPLE_0.proj2 X ⊆ L2.carrier := fun b hb => by
    obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb; exact (ZFMISC_1.th87.mp (hX _ hab)).2
  have hpr1 := hfp (XTUPLE_0.proj1 X) h1sub hex1
  have hpr2 := hgp (XTUPLE_0.proj2 X) h2sub hex2
  have hXdom : X ⊆ ZFMISC_1.product (RELAT_1.dom f) (RELAT_1.dom g) := by
    rw [hf.2.1 hT1ne, hg.2.1 hT2ne]; exact hX
  have ⟨hp1, hp2⟩ := th4 hf.1.1 hg.1.1 hXdom
  have hfg := productFunc_isFunctionOf hT1ne hT2ne hf hg
  have hImgSub : RELAT_1.image (FUNCT_3.productFunc f g) X ⊆ (YELLOW_3.prodRelStr T1 T2).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ X y).mp hy
    exact (ZFMISC_1.th87.mp (hfg.1.2 _ hxy)).2
  have ⟨hexImg, hsupImg⟩ := prod_exSupOf_of_projs haT1 haT2 hImgSub (hp1.symm ▸ hpr1.1) (hp2.symm ▸ hpr2.1)
  refine ⟨hexImg, ?_⟩
  rw [hsupImg, hp1, hp2, hpr1.2, hpr2.2, hsupEq]
  exact (FUNCT_3.def8 ((hf.2.1 hT1ne).symm ▸ (YELLOW_0.def9 hex1).1)
    ((hg.2.1 hT2ne).symm ▸ (YELLOW_0.def9 hex2).1)).symm

/-- Mizar `WAYBEL20:12` — product of directed-sups-preserving maps is directed-sups-preserving. -/
theorem th12 {L1 L2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hL1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (haL1 : ORDERS_2.isAntisymmetric L1) (haL2 : ORDERS_2.isAntisymmetric L2)
    (haT1 : ORDERS_2.isAntisymmetric T1) (haT2 : ORDERS_2.isAntisymmetric T2)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier T2.carrier)
    (hfp : WAYBEL_0.isDirectedSupsPreserving L1 T1 f)
    (hgp : WAYBEL_0.isDirectedSupsPreserving L2 T2 g) :
    WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L1 L2) (YELLOW_3.prodRelStr T1 T2)
      (FUNCT_3.productFunc f g) := by
  intro X hX hXne hXdir hexX
  have ⟨hex1, hex2, hsupEq⟩ := th8 hL1ne hL2ne haL1 haL2 hX hexX
  have h1sub : XTUPLE_0.proj1 X ⊆ L1.carrier := fun a ha => by
    obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha; exact (ZFMISC_1.th87.mp (hX _ hab)).1
  have h2sub : XTUPLE_0.proj2 X ⊆ L2.carrier := fun b hb => by
    obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb; exact (ZFMISC_1.th87.mp (hX _ hab)).2
  have h1ne : XTUPLE_0.proj1 X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hXne
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hX p hp)
    exact not_mem_empty a (h0 ▸ (XTUPLE_0.def4 X a).mpr ⟨b, hp⟩)
  have h2ne : XTUPLE_0.proj2 X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hXne
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hX p hp)
    exact not_mem_empty b (h0 ▸ (XTUPLE_0.def5 X b).mpr ⟨a, hp⟩)
  have h1dir : WAYBEL_0.isDirected L1 (XTUPLE_0.proj1 X) := by
    intro a1 a2 _ _ ha1 ha2
    obtain ⟨b1, h1⟩ := (XTUPLE_0.def4 X a1).mp ha1
    obtain ⟨b2, h2⟩ := (XTUPLE_0.def4 X a2).mp ha2
    obtain ⟨p, hpP, hpX, hp1, hp2⟩ := hXdir _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨a, b, ha, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
    exact ⟨a, ha, (XTUPLE_0.def4 X a).mpr ⟨b, hpX⟩, (YELLOW_3.th11.mpr hp1).1, (YELLOW_3.th11.mpr hp2).1⟩
  have h2dir : WAYBEL_0.isDirected L2 (XTUPLE_0.proj2 X) := by
    intro b1 b2 _ _ hb1 hb2
    obtain ⟨a1, h1⟩ := (XTUPLE_0.def5 X b1).mp hb1
    obtain ⟨a2, h2⟩ := (XTUPLE_0.def5 X b2).mp hb2
    obtain ⟨p, hpP, hpX, hp1, hp2⟩ := hXdir _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨a, b, _, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
    exact ⟨b, hb, (XTUPLE_0.def5 X b).mpr ⟨a, hpX⟩, (YELLOW_3.th11.mpr hp1).2, (YELLOW_3.th11.mpr hp2).2⟩
  have hpr1 := hfp (XTUPLE_0.proj1 X) h1sub h1ne h1dir hex1
  have hpr2 := hgp (XTUPLE_0.proj2 X) h2sub h2ne h2dir hex2
  have hXdom : X ⊆ ZFMISC_1.product (RELAT_1.dom f) (RELAT_1.dom g) := by
    rw [hf.2.1 hT1ne, hg.2.1 hT2ne]; exact hX
  have ⟨hp1, hp2⟩ := th4 hf.1.1 hg.1.1 hXdom
  have hfg := productFunc_isFunctionOf hT1ne hT2ne hf hg
  have hImgSub : RELAT_1.image (FUNCT_3.productFunc f g) X ⊆ (YELLOW_3.prodRelStr T1 T2).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ X y).mp hy
    exact (ZFMISC_1.th87.mp (hfg.1.2 _ hxy)).2
  have ⟨hexImg, hsupImg⟩ := prod_exSupOf_of_projs haT1 haT2 hImgSub (hp1.symm ▸ hpr1.1) (hp2.symm ▸ hpr2.1)
  refine ⟨hexImg, ?_⟩
  rw [hsupImg, hp1, hp2, hpr1.2, hpr2.2, hsupEq]
  exact (FUNCT_3.def8 ((hf.2.1 hT1ne).symm ▸ (YELLOW_0.def9 hex1).1)
    ((hg.2.1 hT2ne).symm ▸ (YELLOW_0.def9 hex2).1)).symm

/-- Mizar `WAYBEL20:13` — if `X ⊆ id |L|` and `ex_inf_of X, [:L, L:]`, then `inf X ∈ id |L|`. -/
theorem th13 {L : ORDERS_2.RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hX : X ⊆ RELAT_1.id L.carrier)
    (hex : YELLOW_0.exInfOf X (YELLOW_3.prodRelStr L L)) :
    YELLOW_0.inf X (YELLOW_3.prodRelStr L L) ∈ RELAT_1.id L.carrier := by
  have hXsub : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun p hp => by
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation L.carrier) p (hX p hp)
    have ⟨haL, heq⟩ := pair_mem_id_iff.mp (hX _ hp)
    exact ZFMISC_1.th87.mpr ⟨haL, heq ▸ haL⟩
  have ⟨hex1, _, hinfEq⟩ := th7 hLne hLne ha ha hXsub hex
  rw [hinfEq, th1 hX]
  exact pair_mem_id_iff.mpr ⟨(YELLOW_0.def10 (th1 hX ▸ hex1)).1, rfl⟩

/-- Mizar `WAYBEL20:14` — if `X ⊆ id |L|` and `ex_sup_of X, [:L, L:]`, then `sup X ∈ id |L|`. -/
theorem th14 {L : ORDERS_2.RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hX : X ⊆ RELAT_1.id L.carrier)
    (hex : YELLOW_0.exSupOf X (YELLOW_3.prodRelStr L L)) :
    YELLOW_0.sup X (YELLOW_3.prodRelStr L L) ∈ RELAT_1.id L.carrier := by
  have hXsub : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun p hp => by
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation L.carrier) p (hX p hp)
    have ⟨haL, heq⟩ := pair_mem_id_iff.mp (hX _ hp)
    exact ZFMISC_1.th87.mpr ⟨haL, heq ▸ haL⟩
  have ⟨hex1, _, hsupEq⟩ := th8 hLne hLne ha ha hXsub hex
  rw [hsupEq, th1 hX]
  exact pair_mem_id_iff.mpr ⟨(YELLOW_0.def9 (th1 hX ▸ hex1)).1, rfl⟩

/-- Mizar `WAYBEL20:15` — isomorphism preserves reflexivity. -/
theorem th15 {L M : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (_hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic L M) (hr : ORDERS_2.isReflexive L) :
    ORDERS_2.isReflexive M := by
  obtain ⟨f, hf, hcase⟩ := hiso
  rcases hcase with ⟨_, _, h11, hfmono, hinv, _⟩ | ⟨heL, _⟩
  · have hinvDom : RELAT_1.dom (FUNCT_1.inv f) = M.carrier := hinv.2.1 hLne
    have hfrng : RELAT_1.rng f = M.carrier := (FUNCT_1.th33 h11).1.trans hinvDom
    intro y hy
    have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy)))).2
    have hfg : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y) = y :=
      (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hy)).1
    have hle := hfmono _ _ hgy hgy (hr _ hgy)
    rwa [hfg] at hle
  · exact False.elim (hLne heL)

/-- Mizar `WAYBEL20:16` — isomorphism preserves transitivity. -/
theorem th16 {L M : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (_hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic L M) (ht : ORDERS_2.isTransitive L) :
    ORDERS_2.isTransitive M := by
  obtain ⟨f, hf, hcase⟩ := hiso
  rcases hcase with ⟨_, _, h11, hfmono, hinv, hinvmono⟩ | ⟨heL, _⟩
  · have hinvDom : RELAT_1.dom (FUNCT_1.inv f) = M.carrier := hinv.2.1 hLne
    have hfrng : RELAT_1.rng f = M.carrier := (FUNCT_1.th33 h11).1.trans hinvDom
    intro y1 y2 y3 hy1 hy2 hy3 h12 h23
    have hx1 : FUNCT_1.apply (FUNCT_1.inv f) y1 ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy1)))).2
    have hx2 : FUNCT_1.apply (FUNCT_1.inv f) y2 ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy2)))).2
    have hx3 : FUNCT_1.apply (FUNCT_1.inv f) y3 ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy3)))).2
    have hle := hfmono _ _ hx1 hx3 (ht _ _ _ hx1 hx2 hx3 (hinvmono y1 y2 hy1 hy2 h12) (hinvmono y2 y3 hy2 hy3 h23))
    rwa [(FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hy1)).1, (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hy3)).1] at hle
  · exact False.elim (hLne heL)

/-- Mizar `WAYBEL20:17` — isomorphism preserves antisymmetry. -/
theorem th17 {L M : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (_hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic L M) (ha : ORDERS_2.isAntisymmetric L) :
    ORDERS_2.isAntisymmetric M := by
  obtain ⟨f, hf, hcase⟩ := hiso
  rcases hcase with ⟨_, _, h11, _, hinv, hinvmono⟩ | ⟨heL, _⟩
  · have hinvDom : RELAT_1.dom (FUNCT_1.inv f) = M.carrier := hinv.2.1 hLne
    have hfrng : RELAT_1.rng f = M.carrier := (FUNCT_1.th33 h11).1.trans hinvDom
    intro y1 y2 hy1 hy2 h12 h21
    have hx1 : FUNCT_1.apply (FUNCT_1.inv f) y1 ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy1)))).2
    have hx2 : FUNCT_1.apply (FUNCT_1.inv f) y2 ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hy2)))).2
    have heq := ha _ _ hx1 hx2 (hinvmono y1 y2 hy1 hy2 h12) (hinvmono y2 y1 hy2 hy1 h21)
    have hfg1 : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y1) = y1 :=
      (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hy1)).1
    have hfg2 : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y2) = y2 :=
      (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hy2)).1
    rw [← hfg1, ← hfg2, heq]
  · exact False.elim (hLne heL)

/-- Mizar `WAYBEL20:18` — isomorphism preserves completeness. -/
theorem th18 {L M : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic L M) (hc : LATTICE3.isCompletePoset L) :
    LATTICE3.isCompletePoset M := by
  obtain ⟨f, hf, hcase⟩ := hiso
  rcases hcase with ⟨_, _, h11, hfmono, hinv, hinvmono⟩ | ⟨heL, _⟩
  · have hfdom : RELAT_1.dom f = L.carrier := hf.2.1 hMne
    have hinvDom : RELAT_1.dom (FUNCT_1.inv f) = M.carrier := hinv.2.1 hLne
    have hfrng : RELAT_1.rng f = M.carrier := (FUNCT_1.th33 h11).1.trans hinvDom
    intro Y
    let X := AXIOMS.sep L.carrier (fun x => FUNCT_1.apply f x ∈ Y)
    obtain ⟨s, hsL, hsub, hslub⟩ := hc X
    have hfsM : FUNCT_1.apply f s ∈ M.carrier :=
      (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hsL)))).2
    refine ⟨FUNCT_1.apply f s, hfsM, ?_, ?_⟩
    · intro y hyM hyY
      have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ L.carrier :=
        (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hyM)))).2
      have hfg : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y) = y :=
        (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hyM)).1
      have hle := hfmono _ s hgy hsL (hsub _ hgy ((AXIOMS.sep_iff _ _ _).mpr ⟨hgy, hfg.symm ▸ hyY⟩))
      rwa [hfg] at hle
    · intro b hbM hbub
      have hgb : FUNCT_1.apply (FUNCT_1.inv f) b ∈ L.carrier :=
        (ZFMISC_1.th87.mp (hinv.1.2 _ (FUNCT_1.def2.1 (hinvDom.symm ▸ hbM)))).2
      have hfg : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) b) = b :=
        (FUNCT_1.th35 hf.1.1 h11 (hfrng.symm ▸ hbM)).1
      have hle := hfmono s _ hsL hgb (hslub _ hgb fun x hx hxX => by
        have hfxM : FUNCT_1.apply f x ∈ M.carrier :=
          (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hx)))).2
        have h1 := hinvmono _ b hfxM hbM (hbub _ hfxM ((AXIOMS.sep_iff _ _ x).mp hxX).2)
        rwa [(FUNCT_1.th34 hf.1.1 h11 (hfdom.symm ▸ hx)).1] at h1)
      rwa [hfg] at hle
  · exact False.elim (hLne heL)

/-- Mizar `WAYBEL20:19` — if `k : L → L` is infs-preserving, then `corestr k` is infs-preserving. -/
theorem th19 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hp : WAYBEL_0.isInfsPreserving L L k) :
    WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
  have hcor : WAYBEL_1.corestr L k = k := WAYBEL_1.th30 hk.1.1.1
  rw [hcor]
  intro X hX hexX
  have hpr := hp X hX hexX
  have hImg_sub : RELAT_1.image k X ⊆ (YELLOW_2.Image L k).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 k X y).mp hy
    exact (RELAT_1.rng_iff k y).mpr ⟨x, hxy⟩
  have hinfMem : YELLOW_0.inf (RELAT_1.image k X) L ∈ (YELLOW_2.Image L k).carrier := by
    rw [hpr.2]
    have hinfL := (YELLOW_0.def10 hexX).1
    have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hinfL)
    exact (RELAT_1.rng_iff k _).mpr ⟨_, FUNCT_1.def2.1 ((hk.2.1 hLne).symm ▸ hinfL)⟩
  have hfull := YELLOW_0.th56 (L := L) (X := RELAT_1.rng k) (FUNCT_2.functionOf_rng_sub hk)
  have hSub := YELLOW_0.th63 (S := YELLOW_2.Image L k) ht hfull.1 hfull.2 hImg_sub hpr.1 hinfMem
  exact ⟨hSub.1, hSub.2.trans hpr.2⟩

/-- Mizar `WAYBEL20:20` — if `k : L → L` is filtered-infs-preserving, then `corestr k` is filtered-infs-preserving. -/
theorem th20 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hp : WAYBEL_0.isFilteredInfsPreserving L L k) :
    WAYBEL_0.isFilteredInfsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
  have hcor : WAYBEL_1.corestr L k = k := WAYBEL_1.th30 hk.1.1.1
  rw [hcor]
  intro X hX hXne hXfil hexX
  have hpr := hp X hX hXne hXfil hexX
  have hImg_sub : RELAT_1.image k X ⊆ (YELLOW_2.Image L k).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 k X y).mp hy
    exact (RELAT_1.rng_iff k y).mpr ⟨x, hxy⟩
  have hinfMem : YELLOW_0.inf (RELAT_1.image k X) L ∈ (YELLOW_2.Image L k).carrier := by
    rw [hpr.2]
    have hinfL := (YELLOW_0.def10 hexX).1
    have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hinfL)
    exact (RELAT_1.rng_iff k _).mpr ⟨_, FUNCT_1.def2.1 ((hk.2.1 hLne).symm ▸ hinfL)⟩
  have hfull := YELLOW_0.th56 (L := L) (X := RELAT_1.rng k) (FUNCT_2.functionOf_rng_sub hk)
  have hSub := YELLOW_0.th63 (S := YELLOW_2.Image L k) ht hfull.1 hfull.2 hImg_sub hpr.1 hinfMem
  exact ⟨hSub.1, hSub.2.trans hpr.2⟩

/-- Mizar `WAYBEL20:21` — if `k : L → L` is sups-preserving, then `corestr k` is sups-preserving. -/
theorem th21 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hp : WAYBEL_0.isSupsPreserving L L k) :
    WAYBEL_0.isSupsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
  have hcor : WAYBEL_1.corestr L k = k := WAYBEL_1.th30 hk.1.1.1
  rw [hcor]
  intro X hX hexX
  have hpr := hp X hX hexX
  have hImg_sub : RELAT_1.image k X ⊆ (YELLOW_2.Image L k).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 k X y).mp hy
    exact (RELAT_1.rng_iff k y).mpr ⟨x, hxy⟩
  have hsupMem : YELLOW_0.sup (RELAT_1.image k X) L ∈ (YELLOW_2.Image L k).carrier := by
    rw [hpr.2]
    have hsupL := (YELLOW_0.def9 hexX).1
    have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hsupL)
    exact (RELAT_1.rng_iff k _).mpr ⟨_, FUNCT_1.def2.1 ((hk.2.1 hLne).symm ▸ hsupL)⟩
  have hfull := YELLOW_0.th56 (L := L) (X := RELAT_1.rng k) (FUNCT_2.functionOf_rng_sub hk)
  have hSub := YELLOW_0.th64 (S := YELLOW_2.Image L k) ht hfull.1 hfull.2 hImg_sub hpr.1 hsupMem
  exact ⟨hSub.1, hSub.2.trans hpr.2⟩

/-- Mizar `WAYBEL20:22` — if `k : L → L` is directed-sups-preserving, then `corestr k` is directed-sups-preserving. -/
theorem th22 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hp : WAYBEL_0.isDirectedSupsPreserving L L k) :
    WAYBEL_0.isDirectedSupsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
  have hcor : WAYBEL_1.corestr L k = k := WAYBEL_1.th30 hk.1.1.1
  rw [hcor]
  intro X hX hXne hXdir hexX
  have hpr := hp X hX hXne hXdir hexX
  have hImg_sub : RELAT_1.image k X ⊆ (YELLOW_2.Image L k).carrier := by
    intro y hy; obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 k X y).mp hy
    exact (RELAT_1.rng_iff k y).mpr ⟨x, hxy⟩
  have hsupMem : YELLOW_0.sup (RELAT_1.image k X) L ∈ (YELLOW_2.Image L k).carrier := by
    rw [hpr.2]
    have hsupL := (YELLOW_0.def9 hexX).1
    have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hsupL)
    exact (RELAT_1.rng_iff k _).mpr ⟨_, FUNCT_1.def2.1 ((hk.2.1 hLne).symm ▸ hsupL)⟩
  have hfull := YELLOW_0.th56 (L := L) (X := RELAT_1.rng k) (FUNCT_2.functionOf_rng_sub hk)
  have hSub := YELLOW_0.th64 (S := YELLOW_2.Image L k) ht hfull.1 hfull.2 hImg_sub hpr.1 hsupMem
  exact ⟨hSub.1, hSub.2.trans hpr.2⟩

/-- Mizar `WAYBEL20:23` (generalized `YELLOW_2:19`) — filtered-infs-preserving implies monotone. -/
theorem th23 {S T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hrS : ORDERS_2.isReflexive S) (haS : ORDERS_2.isAntisymmetric S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hp : WAYBEL_0.isFilteredInfsPreserving S T f) :
    ORDERS_3.isMonotone S T f := by
  have hfdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  intro x y hx hy hxy
  let P := TARSKI.upair x y
  have hPS : P ⊆ S.carrier := fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
  have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty x (h0 ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
  have hPfil : WAYBEL_0.isFiltered S P := fun a b _ _ ha hb =>
    ⟨x, hx, (TARSKI.def2 x y x).mpr (Or.inl rfl),
      ((TARSKI.def2 x y a).mp ha).elim (fun h => h ▸ hrS x hx) (fun h => h ▸ hxy),
      ((TARSKI.def2 x y b).mp hb).elim (fun h => h ▸ hrS x hx) (fun h => h ▸ hxy)⟩
  have hPex : YELLOW_0.exInfOf P S := by
    have hlb : LATTICE3.isLEThan S x P := fun z _ hz =>
      ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hrS x hx) (fun h => h ▸ hxy)
    have hglb : ∀ c, c ∈ S.carrier → LATTICE3.isLEThan S c P → ORDERS_2.le S c x :=
      fun c hc hclb => hclb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl))
    exact ⟨x, hx, hlb, hglb, fun u hu hulb huglb => haS u x hu hx (hglb u hu hulb) (huglb x hx hlb)⟩
  have hinfP : YELLOW_0.inf P S = x :=
    ((YELLOW_0.def10 hPex).2.2.2 x hx
      (fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hrS x hx) (fun h => h ▸ hxy))
      (fun c hc hclb => hclb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))).symm
  have hpr := hp P hPS hPne hPfil hPex
  rw [hinfP] at hpr
  have hfyT : FUNCT_1.apply f y ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hy)))).2
  have hfyImg : FUNCT_1.apply f y ∈ RELAT_1.image f P :=
    (RELAT_1.def13 f P _).mpr ⟨y, FUNCT_1.def2.1 (hfdom.symm ▸ hy), (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
  exact hpr.2 ▸ (YELLOW_0.def10 hpr.1).2.1 _ hfyT hfyImg

/-- Mizar `WAYBEL20:24` — monotone maps preserve filtered subsets. -/
theorem th24 {S T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmono : ORDERS_3.isMonotone S T f) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (hXfil : WAYBEL_0.isFiltered S X) :
    WAYBEL_0.isFiltered T (RELAT_1.image f X) := by
  have hfdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  intro y1 y2 _ _ hy1 hy2
  obtain ⟨x1, hx1y1, hx1X⟩ := (RELAT_1.def13 f X y1).mp hy1
  obtain ⟨x2, hx2y2, hx2X⟩ := (RELAT_1.def13 f X y2).mp hy2
  have hy1eq : y1 = FUNCT_1.apply f x1 := ((FUNCT_1.th1 hf.1.1.2).mp hx1y1).2
  have hy2eq : y2 = FUNCT_1.apply f x2 := ((FUNCT_1.th1 hf.1.1.2).mp hx2y2).2
  obtain ⟨z, hzS, hzX, hzx1, hzx2⟩ := hXfil x1 x2 (hX x1 hx1X) (hX x2 hx2X) hx1X hx2X
  have hfzT : FUNCT_1.apply f z ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hzS)))).2
  have hfzImg : FUNCT_1.apply f z ∈ RELAT_1.image f X :=
    (RELAT_1.def13 f X _).mpr ⟨z, FUNCT_1.def2.1 (hfdom.symm ▸ hzS), hzX⟩
  rw [hy1eq, hy2eq]
  exact ⟨FUNCT_1.apply f z, hfzT, hfzImg, hmono z x1 hzS (hX x1 hx1X) hzx1, hmono z x2 hzS (hX x2 hx2X) hzx2⟩

/-- Helper: `(g * f).:X = g.:(f.:X)` and `(g * f).x = g.(f.x)`. -/
private theorem mem_dom_comp {X Y Z f g x : TarskiSet.{u}}
    (hYne : Y ≠ (∅ : TarskiSet.{u})) (hZne : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hx : x ∈ X) : x ∈ RELAT_1.dom (RELAT_1.comp f g) := by
  have hxdom : x ∈ RELAT_1.dom f := (hf.2.1 hYne).symm ▸ hx
  have hfxY : FUNCT_1.apply f x ∈ Y := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 hxdom))).2
  have hfxdom : FUNCT_1.apply f x ∈ RELAT_1.dom g := (hg.2.1 hZne).symm ▸ hfxY
  exact (RELAT_1.dom_iff _ x).mpr ⟨FUNCT_1.apply g (FUNCT_1.apply f x),
    (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x, FUNCT_1.def2.1 hxdom, FUNCT_1.def2.1 hfxdom⟩⟩

private theorem image_comp_eq {f g X : TarskiSet.{u}} :
    RELAT_1.image (RELAT_1.comp f g) X = RELAT_1.image g (RELAT_1.image f X) :=
  RELAT_1.th126

/-- Mizar `WAYBEL20:25` — composition of infs-preserving maps is infs-preserving. -/
theorem th25 {L1 L2 L3 : ORDERS_2.RelStr.{u}}
    (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u})) (hL3ne : L3.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier L3.carrier)
    (hfp : WAYBEL_0.isInfsPreserving L1 L2 f) (hgp : WAYBEL_0.isInfsPreserving L2 L3 g) :
    WAYBEL_0.isInfsPreserving L1 L3 (RELAT_1.comp f g) := by
  intro X hX hexX
  have hpr1 := hfp X hX hexX
  have hfXsub : RELAT_1.image f X ⊆ L2.carrier := fun y hy => by
    obtain ⟨_, hxy, _⟩ := (RELAT_1.def13 f X y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hpr2 := hgp (RELAT_1.image f X) hfXsub hpr1.1
  rw [image_comp_eq]
  refine ⟨hpr2.1, hpr2.2.trans ?_⟩
  rw [hpr1.2]
  exact (FUNCT_1.th12 hf.1.1.2 hg.1.1.2 (mem_dom_comp hL2ne hL3ne hf hg (YELLOW_0.def10 hexX).1)).symm

/-- Mizar `WAYBEL20:26` — composition of filtered-infs-preserving maps is filtered-infs-preserving. -/
theorem th26 {L1 L2 L3 : ORDERS_2.RelStr.{u}}
    (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u})) (hL3ne : L3.carrier ≠ (∅ : TarskiSet.{u}))
    (hr1 : ORDERS_2.isReflexive L1) (ha1 : ORDERS_2.isAntisymmetric L1)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier L3.carrier)
    (hfp : WAYBEL_0.isFilteredInfsPreserving L1 L2 f)
    (hgp : WAYBEL_0.isFilteredInfsPreserving L2 L3 g) :
    WAYBEL_0.isFilteredInfsPreserving L1 L3 (RELAT_1.comp f g) := by
  have hfmono := th23 hL2ne hr1 ha1 hf hfp
  intro X hX hXne hXfil hexX
  have hpr1 := hfp X hX hXne hXfil hexX
  have hfXsub : RELAT_1.image f X ⊆ L2.carrier := fun y hy => by
    obtain ⟨_, hxy, _⟩ := (RELAT_1.def13 f X y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hfXne : RELAT_1.image f X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hXne
    exact not_mem_empty _ (h0 ▸ (RELAT_1.def13 f X _).mpr ⟨x, FUNCT_1.def2.1 ((hf.2.1 hL2ne).symm ▸ hX x hx), hx⟩)
  have hfXfil := th24 hL2ne hf hfmono hX hXfil
  have hpr2 := hgp (RELAT_1.image f X) hfXsub hfXne hfXfil hpr1.1
  rw [image_comp_eq]
  refine ⟨hpr2.1, hpr2.2.trans ?_⟩
  rw [hpr1.2]
  exact (FUNCT_1.th12 hf.1.1.2 hg.1.1.2 (mem_dom_comp hL2ne hL3ne hf hg (YELLOW_0.def10 hexX).1)).symm

/-- Mizar `WAYBEL20:27` — composition of sups-preserving maps is sups-preserving. -/
theorem th27 {L1 L2 L3 : ORDERS_2.RelStr.{u}}
    (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u})) (hL3ne : L3.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier L3.carrier)
    (hfp : WAYBEL_0.isSupsPreserving L1 L2 f) (hgp : WAYBEL_0.isSupsPreserving L2 L3 g) :
    WAYBEL_0.isSupsPreserving L1 L3 (RELAT_1.comp f g) := by
  intro X hX hexX
  have hpr1 := hfp X hX hexX
  have hfXsub : RELAT_1.image f X ⊆ L2.carrier := fun y hy => by
    obtain ⟨_, hxy, _⟩ := (RELAT_1.def13 f X y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hpr2 := hgp (RELAT_1.image f X) hfXsub hpr1.1
  rw [image_comp_eq]
  refine ⟨hpr2.1, hpr2.2.trans ?_⟩
  rw [hpr1.2]
  exact (FUNCT_1.th12 hf.1.1.2 hg.1.1.2 (mem_dom_comp hL2ne hL3ne hf hg (YELLOW_0.def9 hexX).1)).symm

/-- Mizar `WAYBEL20:28` — composition of directed-sups-preserving maps is directed-sups-preserving. -/
theorem th28 {L1 L2 L3 : ORDERS_2.RelStr.{u}}
    (hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u})) (hL3ne : L3.carrier ≠ (∅ : TarskiSet.{u}))
    (hr1 : ORDERS_2.isReflexive L1) (ha1 : ORDERS_2.isAntisymmetric L1)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier L3.carrier)
    (hfp : WAYBEL_0.isDirectedSupsPreserving L1 L2 f)
    (hgp : WAYBEL_0.isDirectedSupsPreserving L2 L3 g) :
    WAYBEL_0.isDirectedSupsPreserving L1 L3 (RELAT_1.comp f g) := by
  have hfdom : RELAT_1.dom f = L1.carrier := hf.2.1 hL2ne
  have hfmono : ORDERS_3.isMonotone L1 L2 f := by
    intro x y hx hy hxy
    let P := TARSKI.upair x y
    have hPS : P ⊆ L1.carrier := fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
    have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty x (h0 ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
    have hPdir : WAYBEL_0.isDirected L1 P := fun a b _ _ ha hb =>
      ⟨y, hy, (TARSKI.def2 x y y).mpr (Or.inr rfl),
        ((TARSKI.def2 x y a).mp ha).elim (fun h => h ▸ hxy) (fun h => h ▸ hr1 y hy),
        ((TARSKI.def2 x y b).mp hb).elim (fun h => h ▸ hxy) (fun h => h ▸ hr1 y hy)⟩
    have hPex : YELLOW_0.exSupOf P L1 := by
      have hub : LATTICE3.isSetLEThan L1 P y := fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hr1 y hy)
      have hlub : ∀ c, c ∈ L1.carrier → LATTICE3.isSetLEThan L1 P c → ORDERS_2.le L1 y c :=
        fun c hc hcub => hcub y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl))
      exact ⟨y, hy, hub, hlub, fun u hu huub hulub => ha1 u y hu hy (hulub y hy hub) (hlub u hu huub)⟩
    have hsupP : YELLOW_0.sup P L1 = y :=
      ((YELLOW_0.def9 hPex).2.2.2 y hy
        (fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hr1 y hy))
        (fun c hc hcub => hcub y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))).symm
    have hpr := hfp P hPS hPne hPdir hPex
    rw [hsupP] at hpr
    have hfxL2 : FUNCT_1.apply f x ∈ L2.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hx)))).2
    have hfxImg : FUNCT_1.apply f x ∈ RELAT_1.image f P :=
      (RELAT_1.def13 f P _).mpr ⟨x, FUNCT_1.def2.1 (hfdom.symm ▸ hx), (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
    exact hpr.2 ▸ (YELLOW_0.def9 hpr.1).2.1 _ hfxL2 hfxImg
  intro X hX hXne hXdir hexX
  have hpr1 := hfp X hX hXne hXdir hexX
  have hfXsub : RELAT_1.image f X ⊆ L2.carrier := fun y hy => by
    obtain ⟨_, hxy, _⟩ := (RELAT_1.def13 f X y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hfXne : RELAT_1.image f X ≠ (∅ : TarskiSet.{u}) := by
    intro h0; obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hXne
    exact not_mem_empty _ (h0 ▸ (RELAT_1.def13 f X _).mpr ⟨x, FUNCT_1.def2.1 (hfdom.symm ▸ hX x hx), hx⟩)
  have hfXdir : WAYBEL_0.isDirected L2 (RELAT_1.image f X) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨x1, hx1y1, hx1X⟩ := (RELAT_1.def13 f X y1).mp hy1
    obtain ⟨x2, hx2y2, hx2X⟩ := (RELAT_1.def13 f X y2).mp hy2
    have hy1eq : y1 = FUNCT_1.apply f x1 := ((FUNCT_1.th1 hf.1.1.2).mp hx1y1).2
    have hy2eq : y2 = FUNCT_1.apply f x2 := ((FUNCT_1.th1 hf.1.1.2).mp hx2y2).2
    obtain ⟨z, hzL1, hzX, hx1z, hx2z⟩ := hXdir x1 x2 (hX x1 hx1X) (hX x2 hx2X) hx1X hx2X
    have hfzL2 : FUNCT_1.apply f z ∈ L2.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hzL1)))).2
    have hfzImg : FUNCT_1.apply f z ∈ RELAT_1.image f X :=
      (RELAT_1.def13 f X _).mpr ⟨z, FUNCT_1.def2.1 (hfdom.symm ▸ hzL1), hzX⟩
    rw [hy1eq, hy2eq]
    exact ⟨FUNCT_1.apply f z, hfzL2, hfzImg, hfmono x1 z (hX x1 hx1X) hzL1 hx1z, hfmono x2 z (hX x2 hx2X) hzL1 hx2z⟩
  have hpr2 := hgp (RELAT_1.image f X) hfXsub hfXne hfXdir hpr1.1
  rw [image_comp_eq]
  refine ⟨hpr2.1, hpr2.2.trans ?_⟩
  rw [hpr1.2]
  exact (FUNCT_1.th12 hf.1.1.2 hg.1.1.2 (mem_dom_comp hL2ne hL3ne hf hg (YELLOW_0.def9 hexX).1)).symm


/-! ### Some remarks on lattice product -/

/-- Helper: construct a function on `I` with values `F i`. -/
private theorem exists_func_on {I : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ RELAT_1.dom f = I ∧
      ∀ i, i ∈ I → FUNCT_1.apply f i = F i :=
  FUNCT_1.sch_Lambda I F

/-- Mizar `WAYBEL20:29` — product of lower-bounded antisymmetric RelStrs is lower-bounded. -/
theorem th29 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (_hNE : WAYBEL_3.isNonEmptyYielding J)
    (hLB : ∀ i, i ∈ I →
      YELLOW_0.isLowerBounded (WAYBEL_3.relAt J i) ∧
      ORDERS_2.isAntisymmetric (WAYBEL_3.relAt J i)) :
    YELLOW_0.isLowerBounded (YELLOW_1.product I J) := by
  obtain ⟨f, hfun, hdom, hval⟩ := exists_func_on (I := I) (fun i => YELLOW_0.Bottom (WAYBEL_3.relAt J i))
  have hf_mem : f ∈ (YELLOW_1.product I J).carrier := by
    refine (WAYBEL_3.th27 hJ hRY).mpr ⟨hfun, hdom, fun i hi => ?_⟩
    rw [hval i hi]
    exact (YELLOW_0.def9 (YELLOW_0.th42 (hLB i hi).1 (hLB i hi).2).1).1
  refine ⟨f, hf_mem, fun b hb _ => ?_⟩
  refine (WAYBEL_3.th28 hJ hRY hf_mem hb).mpr fun i hi => ?_
  rw [hval i hi]
  exact YELLOW_0.th44 (hLB i hi).1 (hLB i hi).2
    (((WAYBEL_3.th27 hJ hRY).mp hb).2.2 i hi)

/-- Mizar `WAYBEL20:30` — product of upper-bounded antisymmetric RelStrs is upper-bounded. -/
theorem th30 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (_hNE : WAYBEL_3.isNonEmptyYielding J)
    (hUB : ∀ i, i ∈ I →
      YELLOW_0.isUpperBounded (WAYBEL_3.relAt J i) ∧
      ORDERS_2.isAntisymmetric (WAYBEL_3.relAt J i)) :
    YELLOW_0.isUpperBounded (YELLOW_1.product I J) := by
  obtain ⟨f, hfun, hdom, hval⟩ := exists_func_on (I := I) (fun i => YELLOW_0.Top (WAYBEL_3.relAt J i))
  have hf_mem : f ∈ (YELLOW_1.product I J).carrier := by
    refine (WAYBEL_3.th27 hJ hRY).mpr ⟨hfun, hdom, fun i hi => ?_⟩
    rw [hval i hi]
    exact (YELLOW_0.def10 (YELLOW_0.th43 (hUB i hi).1 (hUB i hi).2).1).1
  refine ⟨f, hf_mem, fun b hb _ => ?_⟩
  refine (WAYBEL_3.th28 hJ hRY hb hf_mem).mpr fun i hi => ?_
  rw [hval i hi]
  exact YELLOW_0.th45 (hUB i hi).1 (hUB i hi).2
    (((WAYBEL_3.th27 hJ hRY).mp hb).2.2 i hi)

/-- Mizar `WAYBEL20:31` — `(Bottom (product J)).i = Bottom (J.i)`. -/
theorem th31 {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (_hNE : WAYBEL_3.isNonEmptyYielding J)
    (hLB : ∀ j, j ∈ I →
      YELLOW_0.isLowerBounded (WAYBEL_3.relAt J j) ∧
      ORDERS_2.isAntisymmetric (WAYBEL_3.relAt J j))
    (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.Bottom (YELLOW_1.product I J)) i =
      YELLOW_0.Bottom (WAYBEL_3.relAt J i) := by
  obtain ⟨f, hfun, hdom, hval⟩ := exists_func_on (I := I) (fun j => YELLOW_0.Bottom (WAYBEL_3.relAt J j))
  have hf_mem : f ∈ (YELLOW_1.product I J).carrier := by
    refine (WAYBEL_3.th27 hJ hRY).mpr ⟨hfun, hdom, fun j hj => ?_⟩
    rw [hval j hj]
    exact (YELLOW_0.def9 (YELLOW_0.th42 (hLB j hj).1 (hLB j hj).2).1).1
  have hf_le : ∀ b, b ∈ (YELLOW_1.product I J).carrier →
      ORDERS_2.le (YELLOW_1.product I J) f b := fun b hb =>
    (WAYBEL_3.th28 hJ hRY hf_mem hb).mpr fun j hj => by
      rw [hval j hj]
      exact YELLOW_0.th44 (hLB j hj).1 (hLB j hj).2
        (((WAYBEL_3.th27 hJ hRY).mp hb).2.2 j hj)
  have hanti : ORDERS_2.isAntisymmetric (YELLOW_1.product I J) :=
    WAYBEL_3.th30 hJ hRY (fun j hj => (hLB j hj).2)
  have hex : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) (YELLOW_1.product I J) := by
    refine ⟨f, hf_mem, fun _ _ h => (not_mem_empty _ h).elim, fun b hb _ => hf_le b hb,
      fun c hc _ hcg => hanti _ _ hc hf_mem (hcg f hf_mem (fun _ _ h => (not_mem_empty _ h).elim)) (hf_le c hc)⟩
  have hbot : f = YELLOW_0.Bottom (YELLOW_1.product I J) := by
    have hs := YELLOW_0.def9 hex
    exact hanti _ _ hf_mem hs.1 (hf_le _ hs.1) (hs.2.2.1 f hf_mem (fun _ _ h => (not_mem_empty _ h).elim))
  rw [← hbot, hval i hi]

/-- Mizar `WAYBEL20:32` — `(Top (product J)).i = Top (J.i)`. -/
theorem th32 {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (_hNE : WAYBEL_3.isNonEmptyYielding J)
    (hUB : ∀ j, j ∈ I →
      YELLOW_0.isUpperBounded (WAYBEL_3.relAt J j) ∧
      ORDERS_2.isAntisymmetric (WAYBEL_3.relAt J j))
    (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.Top (YELLOW_1.product I J)) i =
      YELLOW_0.Top (WAYBEL_3.relAt J i) := by
  obtain ⟨f, hfun, hdom, hval⟩ := exists_func_on (I := I) (fun j => YELLOW_0.Top (WAYBEL_3.relAt J j))
  have hf_mem : f ∈ (YELLOW_1.product I J).carrier := by
    refine (WAYBEL_3.th27 hJ hRY).mpr ⟨hfun, hdom, fun j hj => ?_⟩
    rw [hval j hj]
    exact (YELLOW_0.def10 (YELLOW_0.th43 (hUB j hj).1 (hUB j hj).2).1).1
  have hle_f : ∀ b, b ∈ (YELLOW_1.product I J).carrier →
      ORDERS_2.le (YELLOW_1.product I J) b f := fun b hb =>
    (WAYBEL_3.th28 hJ hRY hb hf_mem).mpr fun j hj => by
      rw [hval j hj]
      exact YELLOW_0.th45 (hUB j hj).1 (hUB j hj).2
        (((WAYBEL_3.th27 hJ hRY).mp hb).2.2 j hj)
  have hanti : ORDERS_2.isAntisymmetric (YELLOW_1.product I J) :=
    WAYBEL_3.th30 hJ hRY (fun j hj => (hUB j hj).2)
  have hex : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) (YELLOW_1.product I J) := by
    refine ⟨f, hf_mem, fun _ _ h => (not_mem_empty _ h).elim, fun b hb _ => hle_f b hb,
      fun c hc _ hcg => hanti _ _ hc hf_mem (hle_f c hc) (hcg f hf_mem (fun _ _ h => (not_mem_empty _ h).elim))⟩
  have htop : f = YELLOW_0.Top (YELLOW_1.product I J) := by
    have hs := YELLOW_0.def10 hex
    exact hanti _ _ hf_mem hs.1 (hs.2.2.1 f hf_mem (fun _ _ h => (not_mem_empty _ h).elim)) (hle_f _ hs.1)
  rw [← htop, hval i hi]

/-- Mizar `WAYBEL20:33` (Theorem 2.7(i), p. 60) — product of continuous complete lattices is continuous. -/
theorem th33 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : WAYBEL_3.isNonEmptyYielding J) (hRF : WAYBEL_3.isReflexiveYielding J)
    (hCCL : ∀ i, i ∈ I →
      WAYBEL_3.isContinuous (WAYBEL_3.relAt J i) ∧
      WAYBEL_0.isLATTICE (WAYBEL_3.relAt J i) ∧
      LATTICE3.isCompletePoset (WAYBEL_3.relAt J i)) :
    WAYBEL_3.isContinuous (YELLOW_1.product I J) := by
  have hCL : ∀ i, i ∈ I →
      WAYBEL_0.isLATTICE (WAYBEL_3.relAt J i) ∧ LATTICE3.isCompletePoset (WAYBEL_3.relAt J i) :=
    fun i hi => (hCCL i hi).2
  have hpCL := WAYBEL_3.th31 hJ hRY hNE hRF hCL
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · have hbot_mem : YELLOW_0.Bottom (YELLOW_1.product I J) ∈ (YELLOW_1.product I J).carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hpCL.2 hpCL.1.2.2.2.2 (∅ : TarskiSet.{u})).1).1
      have hplb : YELLOW_0.isLowerBounded (YELLOW_1.product I J) := by
        obtain ⟨b, hb, _, hle⟩ := hpCL.2 (∅ : TarskiSet.{u})
        exact ⟨b, hb, fun z hz _ => hle z hz (fun _ _ h => (not_mem_empty _ h).elim)⟩
      have hwb : WAYBEL_3.isWayBelow (YELLOW_1.product I J)
          (YELLOW_0.Bottom (YELLOW_1.product I J)) x :=
        WAYBEL_3.th4 hpCL.1.2.2.2.2 hplb x
      intro he
      have hm : YELLOW_0.Bottom (YELLOW_1.product I J) ∈
          WAYBEL_3.waybelow (YELLOW_1.product I J) x :=
        (WAYBEL_3.th7 hbot_mem).mpr hwb
      rw [he] at hm
      exact not_mem_empty _ hm
    · exact WAYBEL_3.reg_waybelow_directed hpCL.1.2.2 (Or.inl hpCL.1.2.1) hx
  · intro D _ _ _
    exact hpCL.2 D
  · intro x hx
    have hwb_sub : WAYBEL_3.waybelow (YELLOW_1.product I J) x ⊆ (YELLOW_1.product I J).carrier :=
      fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hswx_mem : YELLOW_0.sup (WAYBEL_3.waybelow (YELLOW_1.product I J) x) (YELLOW_1.product I J) ∈
        (YELLOW_1.product I J).carrier :=
      (YELLOW_0.def9 (YELLOW_0.th17 hpCL.2 hpCL.1.2.2.2.2 _).1).1
    have hx' := (WAYBEL_3.th27 hJ hRY).mp hx
    have hs' := (WAYBEL_3.th27 hJ hRY).mp hswx_mem
    refine FUNCT_1.th2 hx'.1 hs'.1 (hx'.2.1.trans hs'.2.1.symm) fun i hi => ?_
    have hiI : i ∈ I := hx'.2.1 ▸ hi
    have hpi_eq : CARD_3.pi (WAYBEL_3.waybelow (YELLOW_1.product I J) x) i =
        WAYBEL_3.waybelow (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) := by
      apply TARSKI.th1; intro a
      rw [CARD_3.def6]
      constructor
      · rintro ⟨f, _, hfwb, rfl⟩
        have hfC : f ∈ (YELLOW_1.product I J).carrier := hwb_sub f hfwb
        have hfxi : FUNCT_1.apply f i ∈ (WAYBEL_3.relAt J i).carrier :=
          ((WAYBEL_3.th27 hJ hRY).mp hfC).2.2 i hiI
        have hwb : WAYBEL_3.isWayBelow (YELLOW_1.product I J) f x :=
          (WAYBEL_3.th7 hfC).mp hfwb
        exact (WAYBEL_3.th7 hfxi).mpr (((WAYBEL_3.th33 hJ hRY hNE hRF hCL hfC hx).mp hwb).1 i hiI)
      · intro ha
        have haC : a ∈ (WAYBEL_3.relAt J i).carrier := ((AXIOMS.sep_iff _ _ a).mp ha).1
        have hawb : WAYBEL_3.isWayBelow (WAYBEL_3.relAt J i) a (FUNCT_1.apply x i) :=
          (WAYBEL_3.th7 haC).mp ha
        classical
        obtain ⟨f, hffun, hfdom, hfval⟩ := exists_func_on (I := I)
          (fun j => if j = i then a else YELLOW_0.Bottom (WAYBEL_3.relAt J j))
        have hfC : f ∈ (YELLOW_1.product I J).carrier := by
          refine (WAYBEL_3.th27 hJ hRY).mpr ⟨hffun, hfdom, fun j hj => ?_⟩
          rw [hfval j hj]
          split
          · next hji => exact hji ▸ haC
          · exact (YELLOW_0.def9 (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (∅ : TarskiSet.{u})).1).1
        have hfwb : WAYBEL_3.isWayBelow (YELLOW_1.product I J) f x := by
          refine (WAYBEL_3.th33 hJ hRY hNE hRF hCL hfC hx).mpr ⟨fun j hj => ?_, ?_⟩
          · rw [hfval j hj]
            split
            · next hji => subst hji; exact hawb
            · have hjlb : YELLOW_0.isLowerBounded (WAYBEL_3.relAt J j) := by
                obtain ⟨b, hb, _, hle⟩ := (hCL j hj).2 (∅ : TarskiSet.{u})
                exact ⟨b, hb, fun z hz _ => hle z hz (fun _ _ h => (not_mem_empty _ h).elim)⟩
              exact WAYBEL_3.th4 (hCL j hj).1.2.2.2.2 hjlb (FUNCT_1.apply x j)
          · refine ⟨TARSKI.singleton i, FINSET_1.singleton_isFinite i,
              fun z hz => ((TARSKI.def1 i z).mp hz).symm ▸ hiI, fun j hj hjK => ?_⟩
            rw [hfval j hj]
            have hne : j ≠ i := fun h => hjK ((TARSKI.def1 i j).mpr h)
            simp [hne]
        refine ⟨f, hffun, (WAYBEL_3.th7 hfC).mpr hfwb, ?_⟩
        rw [hfval i hiI]
        simp
    rw [WAYBEL_3.th32 hJ hRY hNE hRF hCL hwb_sub hiI, hpi_eq]
    exact (hCCL i hiI).1.2.2 _ (hx'.2.2 i hiI)


/-! ### Kernel projections and quotient lattices -/

private theorem pfunc_apply {f g a b : TarskiSet.{u}}
    (ha : a ∈ RELAT_1.dom f) (hb : b ∈ RELAT_1.dom g) :
    FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair a b) =
      TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply g b) :=
  FUNCT_3.def8 ha hb

private theorem prod_ne {A B : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product A B ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
  intro h
  have hm : TARSKI.pair a b ∈ ZFMISC_1.product A B := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  rw [h] at hm; exact not_mem_empty _ hm



/-- Mizar `WAYBEL20:34` — for a `CLHomomorphism g : L → T`, `subrelstr ([:g, g:]⁻¹(id |T|))`
    is a `CLSubFrame` of `[:L, L:]`. -/
theorem th34 {L T : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (_hLC : LATTICE3.isCompletePoset L)
    (hTLat : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    {g S : TarskiSet.{u}}
    (hg : WAYBEL16.isCLHomomorphism L T g)
    (hS : S = RELAT_1.invimage (FUNCT_3.productFunc g g) (RELAT_1.id T.carrier)) :
    WAYBEL_5.isCLSubFrame (YELLOW_3.prodRelStr L L) (YELLOW_0.subrelstr (YELLOW_3.prodRelStr L L) S) := by
  have hgfo := hg.1
  have hgdsp := hg.2.1
  have hginfs := hg.2.2
  have hpL := (rfl : (YELLOW_3.prodRelStr L L).carrier = ZFMISC_1.product L.carrier L.carrier)
  have hpT := (rfl : (YELLOW_3.prodRelStr T T).carrier = ZFMISC_1.product T.carrier T.carrier)
  have hpg_fo := productFunc_isFunctionOf hTne hTne hgfo hgfo
  have hSsub : S ⊆ (YELLOW_3.prodRelStr L L).carrier := by
    rw [hS, hpL]
    intro p hp
    have hdom := ((FUNCT_1.def7 hpg_fo.1.1.2).mp hp).1
    rwa [hpg_fo.2.1 (prod_ne hTne hTne)] at hdom
  have hSne : S ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    have hgx : FUNCT_1.apply g x ∈ T.carrier :=
      (ZFMISC_1.th87.mp (hgfo.1.2 _ (FUNCT_1.def2.1 ((hgfo.2.1 hTne).symm ▸ hx)))).2
    have hxx_mem : TARSKI.pair x x ∈ S := by
      rw [hS]
      have hdom : TARSKI.pair x x ∈ RELAT_1.dom (FUNCT_3.productFunc g g) := by
        rw [hpg_fo.2.1 (prod_ne hTne hTne)]
        exact ZFMISC_1.th87.mpr ⟨hx, hx⟩
      refine (FUNCT_1.def7 hpg_fo.1.1.2).mpr ⟨hdom, ?_⟩
      rw [pfunc_apply ((hgfo.2.1 hTne).symm ▸ hx) ((hgfo.2.1 hTne).symm ▸ hx)]
      exact (RELAT_1.def10 T.carrier _ _).mpr ⟨hgx, rfl⟩
    intro he; rw [he] at hxx_mem; exact not_mem_empty _ hxx_mem
  have hfull := YELLOW_0.th56 hSsub
  have hpL_ne : (YELLOW_3.prodRelStr L L).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [hpL]; exact prod_ne hLne hLne
  have hpT_ne : (YELLOW_3.prodRelStr T T).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [hpT]; exact prod_ne hTne hTne
  have hpg_infs : WAYBEL_0.isInfsPreserving (YELLOW_3.prodRelStr L L) (YELLOW_3.prodRelStr T T)
      (FUNCT_3.productFunc g g) :=
    th9 hLne hLne hTne hTne hLLat.2.2.2.2 hLLat.2.2.2.2 hTLat.2.2.2.2 hTLat.2.2.2.2 hgfo hgfo hginfs hginfs
  have hpg_dsp : WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L L) (YELLOW_3.prodRelStr T T)
      (FUNCT_3.productFunc g g) :=
    th12 hLne hLne hTne hTne hLLat.2.2.2.2 hLLat.2.2.2.2 hTLat.2.2.2.2 hTLat.2.2.2.2 hgfo hgfo hgdsp hgdsp
  have himg_S_sub : RELAT_1.image (FUNCT_3.productFunc g g) S ⊆ RELAT_1.id T.carrier := by
    rw [hS]; exact FUNCT_1.th75 hpg_fo.1.1.2
  have hTC_prod : LATTICE3.isCompletePoset (YELLOW_3.prodRelStr T T) :=
    YELLOW_3.prodRelStr_complete hTne hTne hTC hTC hTLat.2.2.2.2 hTLat.2.2.2.2
  have hTanti_prod : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr T T) :=
    YELLOW_3.prodRelStr_antisymmetric hTLat.2.2.2.2 hTLat.2.2.2.2
  refine ⟨hfull.1, hfull.2, hSne, ?_, ?_⟩
  · -- infs-inheriting
    intro X hXsub hexX
    have hXsubS : X ⊆ S := hXsub
    have hXsubL : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun z hz => hSsub z (hXsubS z hz)
    have hpres := hpg_infs X hXsubL hexX
    have himg_sub : RELAT_1.image (FUNCT_3.productFunc g g) X ⊆ RELAT_1.id T.carrier :=
      fun z hz => himg_S_sub z (RELAT_1.th123 hXsubS z hz)
    have hex_img : YELLOW_0.exInfOf (RELAT_1.image (FUNCT_3.productFunc g g) X) (YELLOW_3.prodRelStr T T) :=
      (YELLOW_0.th17 hTC_prod hTanti_prod _).2
    have hinf_id : YELLOW_0.inf (RELAT_1.image (FUNCT_3.productFunc g g) X) (YELLOW_3.prodRelStr T T) ∈
        RELAT_1.id T.carrier :=
      th13 hTne hTLat.2.2.2.2 himg_sub hex_img
    have hinf_mem : YELLOW_0.inf X (YELLOW_3.prodRelStr L L) ∈ (YELLOW_3.prodRelStr L L).carrier :=
      (YELLOW_0.def10 hexX).1
    have hdom : YELLOW_0.inf X (YELLOW_3.prodRelStr L L) ∈ RELAT_1.dom (FUNCT_3.productFunc g g) := by
      rw [hpg_fo.2.1 (prod_ne hTne hTne), ← hpL]; exact hinf_mem
    change YELLOW_0.inf X (YELLOW_3.prodRelStr L L) ∈ S
    rw [hS]
    refine (FUNCT_1.def7 hpg_fo.1.1.2).mpr ⟨hdom, ?_⟩
    rw [← hpres.2]; exact hinf_id
  · -- directed-sups-inheriting
    intro X hXsub hXdir hXne hexX
    have hXsubS : X ⊆ S := hXsub
    have hXsubL : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun z hz => hSsub z (hXsubS z hz)
    have hXdirL : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) X :=
      ((YELLOW_2.th7 hfull.1).1 ⟨hXsub, hXdir⟩).2
    have hpres := hpg_dsp X hXsubL hXne hXdirL hexX
    have himg_sub : RELAT_1.image (FUNCT_3.productFunc g g) X ⊆ RELAT_1.id T.carrier :=
      fun z hz => himg_S_sub z (RELAT_1.th123 hXsubS z hz)
    have hex_img : YELLOW_0.exSupOf (RELAT_1.image (FUNCT_3.productFunc g g) X) (YELLOW_3.prodRelStr T T) :=
      (YELLOW_0.th17 hTC_prod hTanti_prod _).1
    have hsup_id : YELLOW_0.sup (RELAT_1.image (FUNCT_3.productFunc g g) X) (YELLOW_3.prodRelStr T T) ∈
        RELAT_1.id T.carrier :=
      th14 hTne hTLat.2.2.2.2 himg_sub hex_img
    have hsup_mem : YELLOW_0.sup X (YELLOW_3.prodRelStr L L) ∈ (YELLOW_3.prodRelStr L L).carrier :=
      (YELLOW_0.def9 hexX).1
    have hdom : YELLOW_0.sup X (YELLOW_3.prodRelStr L L) ∈ RELAT_1.dom (FUNCT_3.productFunc g g) := by
      rw [hpg_fo.2.1 (prod_ne hTne hTne), ← hpL]; exact hsup_mem
    change YELLOW_0.sup X (YELLOW_3.prodRelStr L L) ∈ S
    rw [hS]
    refine (FUNCT_1.def7 hpg_fo.1.1.2).mpr ⟨hdom, ?_⟩
    rw [← hpres.2]; exact hsup_id

/-- Mizar `WAYBEL20:def 1` (`EqRel R`) — retyping a subset `R` of `[:L, L:]` that is an
    equivalence relation on `L.carrier` as that equivalence relation. -/
def EqRel (_L : ORDERS_2.RelStr.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} := R

/-- Mizar `WAYBEL20:def 2` (`R is CLCongruence`, Definition 2.12 part I). -/
def isCLCongruence (L : ORDERS_2.RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  EQREL_1.isEquivalenceRelation L.carrier R ∧
  WAYBEL_5.isCLSubFrame (YELLOW_3.prodRelStr L L) (YELLOW_0.subrelstr (YELLOW_3.prodRelStr L L) R)

/-- Mizar `WAYBEL20:35` — for a `CLCongruence R` on a complete lattice `L`,
    `[inf Class(EqRel R, x), x] ∈ R`. -/
theorem th35 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    {R x : TarskiSet.{u}}
    (hR : isCLCongruence L R) (hx : x ∈ L.carrier) :
    TARSKI.pair (YELLOW_0.inf (EQREL_1.Class (EqRel L R) x) L) x ∈ R := by
  have hpL := (rfl : (YELLOW_3.prodRelStr L L).carrier = ZFMISC_1.product L.carrier L.carrier)
  have hReq := hR.1
  have hRsub : R ⊆ (YELLOW_3.prodRelStr L L).carrier := hpL.symm ▸ hReq.1
  have hRsub_infs := hR.2.2.2.2.1
  let X := ZFMISC_1.product (EQREL_1.Class R x) (TARSKI.singleton x)
  have hXsubR : X ⊆ R := by
    intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hbx : b = x := (TARSKI.def1 x b).mp hb
    subst hbx
    exact (EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mp ha
  have hXsubL : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun p hp => hRsub p (hXsubR p hp)
  have hCsubL : EQREL_1.Class R x ⊆ L.carrier := fun a ha =>
    (ZFMISC_1.th87.mp (hReq.1 _ ((EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mp ha))).1
  have hxC : x ∈ EQREL_1.Class R x :=
    (EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mpr
      (((XBOOLE_0.def4 _ _ _).mp ((EQREL_1.th10 hReq).symm ▸ (RELAT_1.def10 L.carrier x x).mpr ⟨hx, rfl⟩)).2)
  have hCne : EQREL_1.Class R x ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at hxC; exact not_mem_empty _ hxC
  have hxne : TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := fun h => by
    have hm : x ∈ TARSKI.singleton x := (TARSKI.def1 x x).mpr rfl
    rw [h] at hm; exact not_mem_empty _ hm
  have hp1 : XTUPLE_0.proj1 X = EQREL_1.Class R x := (FUNCT_5.th9 (Or.inl hxne)).1
  have hp2 : XTUPLE_0.proj2 X = TARSKI.singleton x := (FUNCT_5.th9 (Or.inl hCne)).2
  have hLC_prod : LATTICE3.isCompletePoset (YELLOW_3.prodRelStr L L) :=
    YELLOW_3.prodRelStr_complete hLne hLne hLC hLC hLLat.2.2.2.2 hLLat.2.2.2.2
  have hLanti_prod : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr L L) :=
    YELLOW_3.prodRelStr_antisymmetric hLLat.2.2.2.2 hLLat.2.2.2.2
  have hexX : YELLOW_0.exInfOf X (YELLOW_3.prodRelStr L L) :=
    (YELLOW_0.th17 hLC_prod hLanti_prod X).2
  have hinfX_in_R : YELLOW_0.inf X (YELLOW_3.prodRelStr L L) ∈ R :=
    hRsub_infs X hXsubR hexX
  have hinfX_eq : YELLOW_0.inf X (YELLOW_3.prodRelStr L L) =
      TARSKI.pair (YELLOW_0.inf (EQREL_1.Class R x) L) (YELLOW_0.inf (TARSKI.singleton x) L) := by
    rw [← hp1, ← hp2]
    exact YELLOW_3.th47 hLLat.2.2.2.2 hLLat.2.2.2.2 hXsubL (Or.inr hexX)
  have hinf_sing : YELLOW_0.inf (TARSKI.singleton x) L = x :=
    (YELLOW_0.th39 hLLat.2.2.1 hLLat.2.2.2.2 hx).2
  rw [hinfX_eq, hinf_sing] at hinfX_in_R
  exact hinfX_in_R

/-- Mizar `WAYBEL20:def 3` (`kernel_op R`, Theorem 2.11 (1) → (3) part a):
    the kernel operator `x ↦ inf Class(EqRel R, x)` associated to a `CLCongruence R`. -/
noncomputable def kernel_op (L : ORDERS_2.RelStr.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda L.carrier (fun x => YELLOW_0.inf (EQREL_1.Class (EqRel L R) x) L))

theorem kernel_op_def3 {L : ORDERS_2.RelStr.{u}} (R : TarskiSet.{u}) :
    FUNCT_1.isFunction (kernel_op L R) ∧
    RELAT_1.dom (kernel_op L R) = L.carrier ∧
    ∀ x, x ∈ L.carrier →
      FUNCT_1.apply (kernel_op L R) x = YELLOW_0.inf (EQREL_1.Class (EqRel L R) x) L :=
  Classical.choose_spec (FUNCT_1.sch_Lambda L.carrier (fun x => YELLOW_0.inf (EQREL_1.Class (EqRel L R) x) L))

/-- Existence / coherence of `kernel_op R`: it is a `kernel Function of L, L`. -/
theorem kernel_op_isKernel {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    {R : TarskiSet.{u}} (hR : isCLCongruence L R) :
    FUNCT_2.isFunctionOf (kernel_op L R) L.carrier L.carrier ∧
    WAYBEL_1.isKernel L (kernel_op L R) := by
  have hk := kernel_op_def3 (L := L) R
  have hReq := hR.1
  have hval_mem : ∀ x, x ∈ L.carrier → FUNCT_1.apply (kernel_op L R) x ∈ L.carrier := by
    intro x hx
    rw [hk.2.2 x hx]
    exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).1
  have hk_fo : FUNCT_2.isFunctionOf (kernel_op L R) L.carrier L.carrier := by
    refine ⟨⟨hk.1, fun p hp => ?_⟩, ⟨fun _ => hk.2.1, fun h => False.elim (hLne h)⟩⟩
    obtain ⟨x, y, rfl⟩ := hk.1.1 p hp
    have hxdom : x ∈ RELAT_1.dom (kernel_op L R) := (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
    have hx : x ∈ L.carrier := hk.2.1 ▸ hxdom
    have hy : y = FUNCT_1.apply (kernel_op L R) x := (FUNCT_1.apply_of_mem hk.1.2 hp).symm
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ hval_mem x hx⟩
  -- For x ∈ L, [k.x, x] ∈ R so Class(R, k.x) = Class(R, x) and k.(k.x) = k.x
  have hkx_R : ∀ x, x ∈ L.carrier → TARSKI.pair (FUNCT_1.apply (kernel_op L R) x) x ∈ R := by
    intro x hx; rw [hk.2.2 x hx]; exact th35 hLne hLLat hLC hR hx
  have hkx_le : ∀ x, x ∈ L.carrier → ORDERS_2.le L (FUNCT_1.apply (kernel_op L R) x) x := by
    intro x hx
    rw [hk.2.2 x hx]
    have hxC : x ∈ EQREL_1.Class (EqRel L R) x :=
      (EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mpr
        (((XBOOLE_0.def4 _ _ _).mp ((EQREL_1.th10 hReq).symm ▸ (RELAT_1.def10 L.carrier x x).mpr ⟨hx, rfl⟩)).2)
    exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).2.1 x hx hxC
  have hidem : QUANTAL1.isIdempotent (kernel_op L R) := by
    have hcomp_dom : RELAT_1.dom (RELAT_1.comp (kernel_op L R) (kernel_op L R)) = L.carrier := by
      apply TARSKI.th1; intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp hx
        obtain ⟨z, hxz, _⟩ := (RELAT_1.def8 _ _ x y).mp hy
        exact hk.2.1 ▸ (RELAT_1.dom_iff _ x).mpr ⟨z, hxz⟩
      · intro hx
        exact mem_dom_comp hLne hLne hk_fo hk_fo hx
    apply FUNCT_1.th2 (FUNCT_1.comp_isFunction hk.1 hk.1) hk.1 (hcomp_dom.trans hk.2.1.symm)
    intro x hxdom
    have hx : x ∈ L.carrier := hcomp_dom ▸ hxdom
    rw [FUNCT_1.th12 hk.1.2 hk.1.2 hxdom]
    have hkxL : FUNCT_1.apply (kernel_op L R) x ∈ L.carrier := hval_mem x hx
    have hceq : EQREL_1.Class (EqRel L R) (FUNCT_1.apply (kernel_op L R) x) =
        EQREL_1.Class (EqRel L R) x :=
      (EQREL_1.th35 hReq hkxL).mp (hkx_R x hx)
    rw [hk.2.2 _ hkxL, hceq, hk.2.2 x hx]
  have hmono : ORDERS_3.isMonotone L L (kernel_op L R) := by
    intro a b ha hb hab
    have hkaL := hval_mem a ha
    have hkbL := hval_mem b hb
    -- Since [k.a, a] ∈ R and [k.b, b] ∈ R, and R is infs-inheriting in [:L, L:],
    -- inf {[k.a, a], [k.b, b]} = [k.a ⊓ k.b, a ⊓ b] = [k.a ⊓ k.b, a] ∈ R!
    have hpL := (rfl : (YELLOW_3.prodRelStr L L).carrier = ZFMISC_1.product L.carrier L.carrier)
    have hRsub_infs := hR.2.2.2.2.1
    let p1 := TARSKI.pair (FUNCT_1.apply (kernel_op L R) a) a
    let p2 := TARSKI.pair (FUNCT_1.apply (kernel_op L R) b) b
    let P := TARSKI.upair p1 p2
    have hPsubR : P ⊆ R := fun z hz =>
      ((TARSKI.def2 p1 p2 z).mp hz).elim (fun e => e ▸ hkx_R a ha) (fun e => e ▸ hkx_R b hb)
    have hLC_prod := YELLOW_3.prodRelStr_complete hLne hLne hLC hLC hLLat.2.2.2.2 hLLat.2.2.2.2
    have hLanti_prod := YELLOW_3.prodRelStr_antisymmetric hLLat.2.2.2.2 hLLat.2.2.2.2
    have hexP := (YELLOW_0.th17 hLC_prod hLanti_prod P).2
    have hinfP_in_R : YELLOW_0.inf P (YELLOW_3.prodRelStr L L) ∈ R := hRsub_infs P hPsubR hexP
    have hPsubL : P ⊆ (YELLOW_3.prodRelStr L L).carrier := fun z hz => hpL.symm ▸ hReq.1 z (hPsubR z hz)
    have hinfP_eq : YELLOW_0.inf P (YELLOW_3.prodRelStr L L) =
        TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 P) L) (YELLOW_0.inf (XTUPLE_0.proj2 P) L) :=
      YELLOW_3.th47 hLLat.2.2.2.2 hLLat.2.2.2.2 hPsubL (Or.inr hexP)
    have hpr1 : XTUPLE_0.proj1 P =
        TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b) := by
      apply TARSKI.th1; intro z
      rw [XTUPLE_0.def4, TARSKI.def2]
      constructor
      · rintro ⟨w, hw⟩
        rcases (TARSKI.def2 p1 p2 _).mp hw with h | h
        · exact Or.inl (XTUPLE_0.th1 h).1
        · exact Or.inr (XTUPLE_0.th1 h).1
      · rintro (rfl | rfl)
        · exact ⟨a, (TARSKI.def2 p1 p2 p1).mpr (Or.inl rfl)⟩
        · exact ⟨b, (TARSKI.def2 p1 p2 p2).mpr (Or.inr rfl)⟩
    have hpr2 : XTUPLE_0.proj2 P = TARSKI.upair a b := by
      apply TARSKI.th1; intro z
      rw [XTUPLE_0.def5, TARSKI.def2]
      constructor
      · rintro ⟨w, hw⟩
        rcases (TARSKI.def2 p1 p2 _).mp hw with h | h
        · exact Or.inl (XTUPLE_0.th1 h).2
        · exact Or.inr (XTUPLE_0.th1 h).2
      · rintro (hz | hz)
        · rw [hz]; exact ⟨FUNCT_1.apply (kernel_op L R) a, (TARSKI.def2 p1 p2 p1).mpr (Or.inl rfl)⟩
        · rw [hz]; exact ⟨FUNCT_1.apply (kernel_op L R) b, (TARSKI.def2 p1 p2 p2).mpr (Or.inr rfl)⟩
    have hinf_ab : YELLOW_0.inf (TARSKI.upair a b) L = a := by
      have hexab := (YELLOW_0.th17 hLC hLLat.2.2.2.2 (TARSKI.upair a b)).2
      have hd := YELLOW_0.def10 hexab
      apply hLLat.2.2.2.2 _ _ hd.1 ha
      · exact hd.2.1 a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl))
      · exact hd.2.2.1 a ha fun z _ hz =>
          ((TARSKI.def2 a b z).mp hz).elim (fun e => e ▸ hLLat.2.2.1 a ha) (fun e => e ▸ hab)
    rw [hinfP_eq, hpr1, hpr2, hinf_ab] at hinfP_in_R
    have hmemC : YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b)) L ∈
        EQREL_1.Class (EqRel L R) a :=
      (EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mpr hinfP_in_R
    have hinf_kab_mem : YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b)) L ∈ L.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).1
    have hle1 : ORDERS_2.le L (FUNCT_1.apply (kernel_op L R) a)
        (YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b)) L) := by
      have h0 : ORDERS_2.le L (YELLOW_0.inf (EQREL_1.Class (EqRel L R) a) L)
          (YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b)) L) :=
        (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).2.1 _ hinf_kab_mem hmemC
      rwa [← hk.2.2 a ha] at h0
    have hle2 : ORDERS_2.le L
        (YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (kernel_op L R) a) (FUNCT_1.apply (kernel_op L R) b)) L)
        (FUNCT_1.apply (kernel_op L R) b) :=
      (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).2.1 _ hkbL ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
    exact hLLat.2.2.2.1 _ _ _ hkaL hinf_kab_mem hkbL hle1 hle2
  have hfle : YELLOW_2.funcLe L.carrier L (kernel_op L R) (RELAT_1.id L.carrier) :=
    (YELLOW_2.th9 hLne hk_fo ((WAYBEL_9.id_isFunctionOf L.carrier))).mpr fun x hx => by
      rw [FUNCT_1.th18 hx]; exact hkx_le x hx
  exact ⟨hk_fo, ⟨⟨hidem, hmono⟩, hfle⟩⟩

/-- Uniqueness for `kernel_op R`. -/
theorem kernel_op_uniq {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {R f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hspec : ∀ x, x ∈ L.carrier → FUNCT_1.apply f x = YELLOW_0.inf (EQREL_1.Class (EqRel L R) x) L) :
    f = kernel_op L R := by
  have hk := kernel_op_def3 (L := L) R
  apply FUNCT_1.th2 hf.1.1 hk.1 ((hf.2.1 hLne).trans hk.2.1.symm)
  intro x hxdom
  have hx : x ∈ L.carrier := (hf.2.1 hLne) ▸ hxdom
  rw [hspec x hx, hk.2.2 x hx]

/-- Mizar `WAYBEL20:36` (Theorem 2.11, (1) → (3) part b) —
    for a `CLCongruence R` on a complete lattice `L`, `kernel_op R` is
    `directed-sups-preserving` and `R = [:kernel_op R, kernel_op R:]⁻¹(id |L|)`. -/
theorem th36 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    {R : TarskiSet.{u}} (hR : isCLCongruence L R) :
    WAYBEL_0.isDirectedSupsPreserving L L (kernel_op L R) ∧
    R = RELAT_1.invimage (FUNCT_3.productFunc (kernel_op L R) (kernel_op L R)) (RELAT_1.id L.carrier) := by
  have hk := kernel_op_def3 (L := L) R
  have ⟨hk_fo, hker⟩ := kernel_op_isKernel hLne hLLat hLC hR
  have hReq := hR.1
  have hpL := (rfl : (YELLOW_3.prodRelStr L L).carrier = ZFMISC_1.product L.carrier L.carrier)
  have hRsub : R ⊆ (YELLOW_3.prodRelStr L L).carrier := hpL.symm ▸ hReq.1
  have hR_dsp := hR.2.2.2.2.2
  have hLC_prod := YELLOW_3.prodRelStr_complete hLne hLne hLC hLC hLLat.2.2.2.2 hLLat.2.2.2.2
  have hLanti_prod := YELLOW_3.prodRelStr_antisymmetric hLLat.2.2.2.2 hLLat.2.2.2.2
  have hkx_R : ∀ x, x ∈ L.carrier → TARSKI.pair (FUNCT_1.apply (kernel_op L R) x) x ∈ R := by
    intro x hx; rw [hk.2.2 x hx]; exact th35 hLne hLLat hLC hR hx
  constructor
  · -- directed-sups-preserving
    intro D hDsub hDne hDdir hexD
    have hex_img : YELLOW_0.exSupOf (RELAT_1.image (kernel_op L R) D) L :=
      (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).1
    refine ⟨hex_img, ?_⟩
    -- Let X = {[k.d, d] | d ∈ D} ⊆ R
    let X := AXIOMS.sep R (fun p => ∃ d, d ∈ D ∧ p = TARSKI.pair (FUNCT_1.apply (kernel_op L R) d) d)
    have hXsubR : X ⊆ R := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
    have hXsubL : X ⊆ (YELLOW_3.prodRelStr L L).carrier := fun p hp => hRsub p (hXsubR p hp)
    have hXne : X ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      have hm : TARSKI.pair (FUNCT_1.apply (kernel_op L R) d) d ∈ X :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hkx_R d (hDsub d hd), d, hd, rfl⟩
      intro he; rw [he] at hm; exact not_mem_empty _ hm
    have hXdir : WAYBEL_0.isDirected (YELLOW_0.subrelstr (YELLOW_3.prodRelStr L L) R) X := by
      intro p1 p2 hp1R hp2R hp1X hp2X
      obtain ⟨d1, hd1D, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp1X).2
      obtain ⟨d2, hd2D, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp2X).2
      obtain ⟨d3, hd3L, hd3D, h13, h23⟩ := hDdir d1 d2 (hDsub d1 hd1D) (hDsub d2 hd2D) hd1D hd2D
      let p3 := TARSKI.pair (FUNCT_1.apply (kernel_op L R) d3) d3
      have hp3R : p3 ∈ R := hkx_R d3 hd3L
      have hp3X : p3 ∈ X := (AXIOMS.sep_iff _ _ p3).mpr ⟨hp3R, d3, hd3D, rfl⟩
      have hfull := YELLOW_0.th56 hRsub
      have hle13 : ORDERS_2.le (YELLOW_3.prodRelStr L L) (TARSKI.pair (FUNCT_1.apply (kernel_op L R) d1) d1) p3 :=
        YELLOW_3.th11.mp ⟨hker.1.2 d1 d3 (hDsub d1 hd1D) hd3L h13, h13⟩
      have hle23 : ORDERS_2.le (YELLOW_3.prodRelStr L L) (TARSKI.pair (FUNCT_1.apply (kernel_op L R) d2) d2) p3 :=
        YELLOW_3.th11.mp ⟨hker.1.2 d2 d3 (hDsub d2 hd2D) hd3L h23, h23⟩
      exact ⟨p3, hp3R, hp3X,
        YELLOW_0.th60 hfull.2 hle13 hp1R hp3R,
        YELLOW_0.th60 hfull.2 hle23 hp2R hp3R⟩
    have hexX := (YELLOW_0.th17 hLC_prod hLanti_prod X).1
    have hsupX_in_R : YELLOW_0.sup X (YELLOW_3.prodRelStr L L) ∈ R :=
      hR_dsp X hXsubR hXdir hXne hexX
    have hsupX_eq : YELLOW_0.sup X (YELLOW_3.prodRelStr L L) =
        TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 X) L) (YELLOW_0.sup (XTUPLE_0.proj2 X) L) :=
      YELLOW_3.th46 hLLat.2.2.2.2 hLLat.2.2.2.2 hXsubL (Or.inr hexX)
    have hpr1 : XTUPLE_0.proj1 X = RELAT_1.image (kernel_op L R) D := by
      apply TARSKI.th1; intro z
      rw [XTUPLE_0.def4, FUNCT_1.def6 hk.1.2]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨d, hdD, heq⟩ := ((AXIOMS.sep_iff _ _ _).mp hw).2
        have ⟨e1, _⟩ := XTUPLE_0.th1 heq
        exact ⟨d, hk.2.1.symm ▸ hDsub d hdD, hdD, e1⟩
      · rintro ⟨d, _, hdD, rfl⟩
        exact ⟨d, (AXIOMS.sep_iff _ _ _).mpr ⟨hkx_R d (hDsub d hdD), d, hdD, rfl⟩⟩
    have hpr2 : XTUPLE_0.proj2 X = D := by
      apply TARSKI.th1; intro z
      rw [XTUPLE_0.def5]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨d, hdD, heq⟩ := ((AXIOMS.sep_iff _ _ _).mp hw).2
        exact (XTUPLE_0.th1 heq).2.symm ▸ hdD
      · intro hzD
        exact ⟨FUNCT_1.apply (kernel_op L R) z,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hkx_R z (hDsub z hzD), z, hzD, rfl⟩⟩
    rw [hsupX_eq, hpr1, hpr2] at hsupX_in_R
    have hsupD_L : YELLOW_0.sup D L ∈ L.carrier := (YELLOW_0.def9 hexD).1
    have hsupImg_L : YELLOW_0.sup (RELAT_1.image (kernel_op L R) D) L ∈ L.carrier :=
      (YELLOW_0.def9 hex_img).1
    -- So sup(k.:D) ∈ Class(R, sup D), hence k.(sup D) = inf Class(R, sup D) ≤ sup(k.:D)
    have hle1 : ORDERS_2.le L (FUNCT_1.apply (kernel_op L R) (YELLOW_0.sup D L))
        (YELLOW_0.sup (RELAT_1.image (kernel_op L R) D) L) := by
      rw [hk.2.2 _ hsupD_L]
      have hmemC : YELLOW_0.sup (RELAT_1.image (kernel_op L R) D) L ∈
          EQREL_1.Class (EqRel L R) (YELLOW_0.sup D L) :=
        (EQREL_1.th19 hReq.1 hReq.2.1 hReq.2.2.1).mpr hsupX_in_R
      exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hLLat.2.2.2.2 _).2).2.1 _ hsupImg_L hmemC
    -- Conversely, since k is monotone, k.d ≤ k.(sup D) for all d ∈ D, so sup(k.:D) ≤ k.(sup D)
    have hle2 : ORDERS_2.le L (YELLOW_0.sup (RELAT_1.image (kernel_op L R) D) L)
        (FUNCT_1.apply (kernel_op L R) (YELLOW_0.sup D L)) := by
      have hk_supD_L : FUNCT_1.apply (kernel_op L R) (YELLOW_0.sup D L) ∈ L.carrier :=
        (ZFMISC_1.th87.mp (hk_fo.1.2 _ (FUNCT_1.def2.1 (hk.2.1.symm ▸ hsupD_L)))).2
      apply (YELLOW_0.def9 hex_img).2.2.1 _ hk_supD_L
      intro y _ hyImg
      obtain ⟨d, _, hdD, rfl⟩ := (FUNCT_1.def6 hk.1.2).mp hyImg
      exact hker.1.2 d _ (hDsub d hdD) hsupD_L ((YELLOW_0.def9 hexD).2.1 d (hDsub d hdD) hdD)
    exact hLLat.2.2.2.2 _ _ hsupImg_L
      ((ZFMISC_1.th87.mp (hk_fo.1.2 _ (FUNCT_1.def2.1 (hk.2.1.symm ▸ hsupD_L)))).2) hle2 hle1
  · -- R = [:kernel_op R, kernel_op R:]⁻¹(id |L|)
    have hpk_fo := productFunc_isFunctionOf hLne hLne hk_fo hk_fo
    apply TARSKI.th1; intro p
    constructor
    · intro hpR
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hReq.1 p hpR)
      have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.productFunc (kernel_op L R) (kernel_op L R)) := by
        rw [hpk_fo.2.1 (prod_ne hLne hLne)]
        exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
      refine (FUNCT_1.def7 hpk_fo.1.1.2).mpr ⟨hdom, ?_⟩
      rw [pfunc_apply (hk.2.1.symm ▸ ha) (hk.2.1.symm ▸ hb)]
      have hceq : EQREL_1.Class (EqRel L R) a = EQREL_1.Class (EqRel L R) b :=
        (EQREL_1.th35 hReq ha).mp hpR
      have hka_eq_kb : FUNCT_1.apply (kernel_op L R) a = FUNCT_1.apply (kernel_op L R) b := by
        rw [hk.2.2 a ha, hk.2.2 b hb, hceq]
      have hkaL : FUNCT_1.apply (kernel_op L R) a ∈ L.carrier :=
        (ZFMISC_1.th87.mp (hk_fo.1.2 _ (FUNCT_1.def2.1 (hk.2.1.symm ▸ ha)))).2
      exact (RELAT_1.def10 L.carrier _ _).mpr ⟨hkaL, hka_eq_kb⟩
    · intro hp
      obtain ⟨hdom, hval⟩ := (FUNCT_1.def7 hpk_fo.1.1.2).mp hp
      rw [hpk_fo.2.1 (prod_ne hLne hLne)] at hdom
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hdom
      rw [pfunc_apply (hk.2.1.symm ▸ ha) (hk.2.1.symm ▸ hb)] at hval
      have hka_eq_kb : FUNCT_1.apply (kernel_op L R) a = FUNCT_1.apply (kernel_op L R) b :=
        ((RELAT_1.def10 L.carrier _ _).mp hval).2
      have haR : TARSKI.pair (FUNCT_1.apply (kernel_op L R) a) a ∈ R := hkx_R a ha
      have hbR : TARSKI.pair (FUNCT_1.apply (kernel_op L R) b) b ∈ R := hkx_R b hb
      rw [← hka_eq_kb] at hbR
      exact EQREL_1.th7 hReq.1 hReq.2.1 hReq.2.2.2
        (EQREL_1.th6 hReq.1 hReq.2.1 hReq.2.2.1 haR) hbR

/-- Mizar `WAYBEL20:37` (Theorem 2.11, (3) → (2)) —
    from a directed-sups-preserving kernel `k` on a continuous complete lattice `L`,
    `Class (EqRel R)` carries a continuous complete lattice `LR` ordered by `k.x ≤ k.y`
    such that `x ↦ Class(EqRel R, x)` is a `CLHomomorphism L LR`. -/
theorem th37 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {R k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L k)
    (hR : R = RELAT_1.invimage (FUNCT_3.productFunc k k) (RELAT_1.id L.carrier)) :
    ∃ LR : ORDERS_2.RelStr.{u},
      LR.carrier ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isLATTICE LR ∧ LATTICE3.isCompletePoset LR ∧ WAYBEL_3.isContinuous LR ∧
      LR.carrier = EQREL_1.Classes L.carrier (EqRel L R) ∧
      LR.InternalRel =
        AXIOMS.sep (ZFMISC_1.product (EQREL_1.Classes L.carrier (EqRel L R))
          (EQREL_1.Classes L.carrier (EqRel L R)))
          (fun p => ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧
            p = TARSKI.pair (EQREL_1.Class (EqRel L R) x) (EQREL_1.Class (EqRel L R) y) ∧
            ORDERS_2.le L (FUNCT_1.apply k x) (FUNCT_1.apply k y)) ∧
      ∀ g, FUNCT_2.isFunctionOf g L.carrier LR.carrier →
        (∀ x, x ∈ L.carrier → FUNCT_1.apply g x = EQREL_1.Class (EqRel L R) x) →
        WAYBEL16.isCLHomomorphism L LR g := by
  have hReq : EQREL_1.isEquivalenceRelation L.carrier R := hR ▸ th2 hLne hk
  have hkdom : RELAT_1.dom k = L.carrier := hk.2.1 hLne
  have hpk_fo := productFunc_isFunctionOf hLne hLne hk hk
  have hmemR_iff : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (TARSKI.pair x y ∈ R ↔ FUNCT_1.apply k x = FUNCT_1.apply k y) := by
    intro x y hx hy
    rw [hR, FUNCT_1.def7 hpk_fo.1.1.2]
    have hdom : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.productFunc k k) := by
      rw [hpk_fo.2.1 (prod_ne hLne hLne)]; exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    rw [pfunc_apply (hkdom.symm ▸ hx) (hkdom.symm ▸ hy)]
    have hkx : FUNCT_1.apply k x ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hk.1.2 _ (FUNCT_1.def2.1 (hkdom.symm ▸ hx)))).2
    constructor
    · intro ⟨_, h⟩; exact ((RELAT_1.def10 L.carrier _ _).mp h).2
    · intro heq; exact ⟨hdom, (RELAT_1.def10 L.carrier _ _).mpr ⟨hkx, heq⟩⟩
  have hclass_iff : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (EQREL_1.Class (EqRel L R) x = EQREL_1.Class (EqRel L R) y ↔
       FUNCT_1.apply k x = FUNCT_1.apply k y) := fun x y hx hy =>
    (EQREL_1.th35 hReq hx).symm.trans (hmemR_iff x y hx hy)
  let C := EQREL_1.Classes L.carrier (EqRel L R)
  let IRel := AXIOMS.sep (ZFMISC_1.product C C)
    (fun p => ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧
      p = TARSKI.pair (EQREL_1.Class (EqRel L R) x) (EQREL_1.Class (EqRel L R) y) ∧
      ORDERS_2.le L (FUNCT_1.apply k x) (FUNCT_1.apply k y))
  let LR : ORDERS_2.RelStr.{u} := ⟨⟨C⟩, IRel, fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1⟩
  have hCne : C ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    have hm : EQREL_1.Class (EqRel L R) x ∈ C := (EQREL_1.def3 hReq).mpr ⟨x, hx, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  -- Build isomorphism f : Image k → LR, y ↦ Class(R, y)
  have hImg_res := WAYBEL15.th14 hLne hLLat hLC hLcont hk hker hdsp
  have hImg_ne : (YELLOW_2.Image L k).carrier ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Image_nonempty hLne hLne hk
  have hImg_sub : (YELLOW_2.Image L k).carrier ⊆ L.carrier := FUNCT_2.functionOf_rng_sub hk
  obtain ⟨f, hffun, hfdom, hfval⟩ := FUNCT_1.sch_Lambda (YELLOW_2.Image L k).carrier
    (fun y => EQREL_1.Class (EqRel L R) y)
  have hf_fo : FUNCT_2.isFunctionOf f (YELLOW_2.Image L k).carrier LR.carrier := by
    refine ⟨⟨hffun, fun p hp => ?_⟩, ⟨fun _ => hfdom, fun h => False.elim (hCne h)⟩⟩
    obtain ⟨y, z, rfl⟩ := hffun.1 p hp
    have hy : y ∈ (YELLOW_2.Image L k).carrier := hfdom ▸ (RELAT_1.dom_iff _ y).mpr ⟨z, hp⟩
    have hz : z = EQREL_1.Class (EqRel L R) y := (FUNCT_1.apply_of_mem hffun.2 hp).symm.trans (hfval y hy)
    exact ZFMISC_1.th87.mpr ⟨hy, hz ▸ (EQREL_1.def3 hReq).mpr ⟨y, hImg_sub y hy, rfl⟩⟩
  have hf_11 : FUNCT_1.isOneToOne f := by
    intro y1 y2 hy1d hy2d heq
    have hy1 : y1 ∈ (YELLOW_2.Image L k).carrier := hfdom ▸ hy1d
    have hy2 : y2 ∈ (YELLOW_2.Image L k).carrier := hfdom ▸ hy2d
    rw [hfval y1 hy1, hfval y2 hy2] at heq
    have hkeq := (hclass_iff y1 y2 (hImg_sub y1 hy1) (hImg_sub y2 hy2)).mp heq
    rw [WAYBEL_1.lm2 hLne hk hker.1.1 hy1, WAYBEL_1.lm2 hLne hk hker.1.1 hy2] at hkeq
    exact hkeq
  have hf_onto : RELAT_1.rng f = LR.carrier := by
    apply TARSKI.th1; intro c
    constructor
    · intro hc; exact FUNCT_2.functionOf_rng_sub hf_fo c hc
    · intro hc
      obtain ⟨x, hxL, rfl⟩ := (EQREL_1.def3 hReq).mp hc
      have hkx_img : FUNCT_1.apply k x ∈ (YELLOW_2.Image L k).carrier :=
        (FUNCT_1.def3 hk.1.1.2).mpr ⟨x, hkdom.symm ▸ hxL, rfl⟩
      have hkx_L := hImg_sub _ hkx_img
      have hceq : EQREL_1.Class (EqRel L R) (FUNCT_1.apply k x) = EQREL_1.Class (EqRel L R) x :=
        (hclass_iff _ x hkx_L hxL).mpr (WAYBEL_1.lm2 hLne hk hker.1.1 hkx_img)
      refine (FUNCT_1.def3 hffun.2).mpr ⟨FUNCT_1.apply k x, hfdom.symm ▸ hkx_img, ?_⟩
      rw [hfval _ hkx_img, hceq]; rfl
  have hle_LR_iff : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (ORDERS_2.le LR (EQREL_1.Class (EqRel L R) x) (EQREL_1.Class (EqRel L R) y) ↔
       ORDERS_2.le L (FUNCT_1.apply k x) (FUNCT_1.apply k y)) := by
    intro x y hx hy
    change TARSKI.pair (EQREL_1.Class (EqRel L R) x) (EQREL_1.Class (EqRel L R) y) ∈ IRel ↔ _
    rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, x', y', hx', hy', heq, hle⟩
      have ⟨e1, e2⟩ := XTUPLE_0.th1 heq
      rw [(hclass_iff x x' hx hx').mp e1, (hclass_iff y y' hy hy').mp e2]
      exact hle
    · intro hle
      exact ⟨ZFMISC_1.th87.mpr ⟨(EQREL_1.def3 hReq).mpr ⟨x, hx, rfl⟩,
        (EQREL_1.def3 hReq).mpr ⟨y, hy, rfl⟩⟩, x, y, hx, hy, rfl, hle⟩
  have hfull_Img := YELLOW_0.th56 (L := L) hImg_sub
  have hf_iff_le : ∀ y1 y2, y1 ∈ (YELLOW_2.Image L k).carrier → y2 ∈ (YELLOW_2.Image L k).carrier →
      (ORDERS_2.le (YELLOW_2.Image L k) y1 y2 ↔ ORDERS_2.le LR (FUNCT_1.apply f y1) (FUNCT_1.apply f y2)) := by
    intro y1 y2 hy1 hy2
    rw [hfval y1 hy1, hfval y2 hy2, hle_LR_iff y1 y2 (hImg_sub y1 hy1) (hImg_sub y2 hy2),
      WAYBEL_1.lm2 hLne hk hker.1.1 hy1, WAYBEL_1.lm2 hLne hk hker.1.1 hy2]
    exact ⟨fun h => YELLOW_0.th59 hfull_Img.1 h, fun h => YELLOW_0.th60 hfull_Img.2 h hy1 hy2⟩
  have hinv_fo : FUNCT_2.isFunctionOf (FUNCT_1.inv f) LR.carrier (YELLOW_2.Image L k).carrier := by
    have hinv_f := FUNCT_1.inv_isFunction hffun hf_11
    have hinv_dom : RELAT_1.dom (FUNCT_1.inv f) = LR.carrier := (FUNCT_1.th33 hf_11).1.symm.trans hf_onto
    have hinv_rng : RELAT_1.rng (FUNCT_1.inv f) = (YELLOW_2.Image L k).carrier :=
      (FUNCT_1.th33 hf_11).2.symm.trans hfdom
    refine ⟨⟨hinv_f, fun p hp => ?_⟩, ⟨fun _ => hinv_dom, fun h => False.elim (hImg_ne h)⟩⟩
    obtain ⟨a, b, rfl⟩ := hinv_f.1 p hp
    exact ZFMISC_1.th87.mpr ⟨hinv_dom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hp⟩,
      hinv_rng ▸ (RELAT_1.rng_iff _ b).mpr ⟨a, hp⟩⟩
  have hf_iso : WAYBEL_1.areIsomorphic (YELLOW_2.Image L k) LR := by
    refine ⟨f, hf_fo, Or.inl ⟨hImg_ne, hCne, hf_11, ?_, hinv_fo, ?_⟩⟩
    · intro y1 y2 hy1 hy2 hle; exact (hf_iff_le y1 y2 hy1 hy2).mp hle
    · intro c1 c2 hc1 hc2 hle
      have h1 : FUNCT_1.apply (FUNCT_1.inv f) c1 ∈ (YELLOW_2.Image L k).carrier :=
        (ZFMISC_1.th87.mp (hinv_fo.1.2 _ (FUNCT_1.def2.1 ((hinv_fo.2.1 hImg_ne).symm ▸ hc1)))).2
      have h2 : FUNCT_1.apply (FUNCT_1.inv f) c2 ∈ (YELLOW_2.Image L k).carrier :=
        (ZFMISC_1.th87.mp (hinv_fo.1.2 _ (FUNCT_1.def2.1 ((hinv_fo.2.1 hImg_ne).symm ▸ hc2)))).2
      refine (hf_iff_le _ _ h1 h2).mpr ?_
      rw [(FUNCT_1.th35 hffun hf_11 (hf_onto.symm ▸ hc1)).1,
        (FUNCT_1.th35 hffun hf_11 (hf_onto.symm ▸ hc2)).1]
      exact hle
  have hLR_P : ORDERS_2.isPoset LR :=
    ⟨th15 hImg_ne hCne hf_iso hImg_res.1.2.2.1,
     th16 hImg_ne hCne hf_iso hImg_res.1.2.2.2.1,
     th17 hImg_ne hCne hf_iso hImg_res.1.2.2.2.2⟩
  have hLR_C : LATTICE3.isCompletePoset LR := th18 hImg_ne hCne hf_iso hImg_res.2.1
  have hLR_Lat : WAYBEL_0.isLATTICE LR := by
    refine ⟨⟨hCne, fun x y hx hy => ?_⟩, ⟨hCne, fun x y hx hy => ?_⟩, hLR_P⟩
    · obtain ⟨i, hi, hle, hgr, _⟩ := (YELLOW_0.th17 hLR_C hLR_P.2.2 (TARSKI.upair x y)).2
      refine ⟨i, hi, hle x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
        hle y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
        fun z hz hzx hzy => hgr z hz fun w _ hw =>
          ((TARSKI.def2 x y w).mp hw).elim (· ▸ hzx) (· ▸ hzy)⟩
    · obtain ⟨s, hs, hle, hgr⟩ := hLR_C (TARSKI.upair x y)
      refine ⟨s, hs, hle x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
        hle y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
        fun z hz hxz hyz => hgr z hz fun w _ hw =>
          ((TARSKI.def2 x y w).mp hw).elim (· ▸ hxz) (· ▸ hyz)⟩
  have hLR_cont : WAYBEL_3.isContinuous LR :=
    WAYBEL15.th9 hImg_ne hCne hImg_res.1.2.2 hLR_P hf_iso hImg_res.2.2
  refine ⟨LR, hCne, hLR_Lat, hLR_C, hLR_cont, rfl, rfl, ?_⟩
  -- For g : L → LR with g.x = Class(R, x), g = f ∘ corestr k, hence CLHomomorphism!
  intro g hg hgspec
  have hcor_fo := WAYBEL_1.corestr_isFunctionOf (L1 := L) (L2 := L) hLne hLne hk
  have hcor_eq : WAYBEL_1.corestr L k = k := WAYBEL_1.th30 hk.1.1.1
  have hg_eq : g = RELAT_1.comp (WAYBEL_1.corestr L k) f := by
    have hcomp_dom : RELAT_1.dom (RELAT_1.comp (WAYBEL_1.corestr L k) f) = L.carrier := by
      apply TARSKI.th1; intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp hx
        obtain ⟨z, hxz, _⟩ := (RELAT_1.def8 _ _ x y).mp hy
        exact (hcor_fo.2.1 hImg_ne) ▸ (RELAT_1.dom_iff _ x).mpr ⟨z, hxz⟩
      · intro hx
        exact mem_dom_comp hImg_ne hCne hcor_fo hf_fo hx
    apply FUNCT_1.th2 hg.1.1 (FUNCT_1.comp_isFunction hcor_fo.1.1 hffun)
      ((hg.2.1 hCne).trans hcomp_dom.symm)
    intro x hxdom
    have hx : x ∈ L.carrier := (hg.2.1 hCne) ▸ hxdom
    rw [FUNCT_1.th12 hcor_fo.1.1.2 hffun.2 (hcomp_dom.symm ▸ hx), hcor_eq, hgspec x hx]
    have hkx_img : FUNCT_1.apply k x ∈ (YELLOW_2.Image L k).carrier :=
      (FUNCT_1.def3 hk.1.1.2).mpr ⟨x, hkdom.symm ▸ hx, rfl⟩
    rw [hfval _ hkx_img]
    exact ((hclass_iff _ x (hImg_sub _ hkx_img) hx).mpr (WAYBEL_1.lm2 hLne hk hker.1.1 hkx_img)).symm
  have hcor_infs : WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) :=
    (WAYBEL_1.th56 hLne hLLat.2.2 hk hker).1
  have hcor_dsp : WAYBEL_0.isDirectedSupsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
    intro X hX hXne hXdir hexX
    have hpres := hdsp X hX hXne hXdir hexX
    have hexI := (YELLOW_0.th17 hImg_res.2.1 hImg_res.1.2.2.2.2 (RELAT_1.image (WAYBEL_1.corestr L k) X)).1
    refine ⟨hexI, ?_⟩
    rw [hcor_eq]
    have hsups_inh := (WAYBEL_1.th53 hLne hLLat.2.2 hk).2 hker
    have hpx_sub : RELAT_1.image k X ⊆ (YELLOW_2.Image L k).carrier := fun z hz => by
      obtain ⟨a, had, _, rfl⟩ := (FUNCT_1.def6 hk.1.1.2).mp hz
      exact (FUNCT_1.def3 hk.1.1.2).mpr ⟨a, had, rfl⟩
    have hsub := YELLOW_0.th64 hLLat.2.2.2.1 hfull_Img.1 hfull_Img.2 hpx_sub hpres.1
      (hsups_inh (RELAT_1.image k X) hpx_sub hpres.1)
    exact hsub.2.trans hpres.2
  have hf_iso_pres : WAYBEL_0.isInfsPreserving (YELLOW_2.Image L k) LR f ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image L k) LR f := by
    have h1 : WAYBEL_0.isInfsPreserving (YELLOW_2.Image L k) LR f := by
      intro X hX hexX
      have hexFX := (YELLOW_0.th17 hLR_C hLR_P.2.2 (RELAT_1.image f X)).2
      refine ⟨hexFX, ?_⟩
      have hinfX_I : YELLOW_0.inf X (YELLOW_2.Image L k) ∈ (YELLOW_2.Image L k).carrier :=
        (YELLOW_0.def10 hexX).1
      have hfinf_LR : FUNCT_1.apply f (YELLOW_0.inf X (YELLOW_2.Image L k)) ∈ LR.carrier :=
        (ZFMISC_1.th87.mp (hf_fo.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hinfX_I)))).2
      have hinfFX_LR : YELLOW_0.inf (RELAT_1.image f X) LR ∈ LR.carrier := (YELLOW_0.def10 hexFX).1
      apply hLR_P.2.2 _ _ hinfFX_LR hfinf_LR
      · have hg_inf_I : FUNCT_1.apply (FUNCT_1.inv f) (YELLOW_0.inf (RELAT_1.image f X) LR) ∈ (YELLOW_2.Image L k).carrier :=
          (ZFMISC_1.th87.mp (hinv_fo.1.2 _ (FUNCT_1.def2.1 ((hinv_fo.2.1 hImg_ne).symm ▸ hinfFX_LR)))).2
        have hfg : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) (YELLOW_0.inf (RELAT_1.image f X) LR)) =
            YELLOW_0.inf (RELAT_1.image f X) LR :=
          (FUNCT_1.th35 hffun hf_11 (hf_onto.symm ▸ hinfFX_LR)).1
        rw [← hfg]
        refine (hf_iff_le _ _ hg_inf_I hinfX_I).mp ?_
        apply (YELLOW_0.def10 hexX).2.2.1 _ hg_inf_I
        intro a haI haX
        have hfa : FUNCT_1.apply f a ∈ RELAT_1.image f X :=
          (FUNCT_1.def6 hffun.2).mpr ⟨a, hfdom.symm ▸ haI, haX, rfl⟩
        have hfa_LR : FUNCT_1.apply f a ∈ LR.carrier :=
          (ZFMISC_1.th87.mp (hf_fo.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ haI)))).2
        refine (hf_iff_le _ a hg_inf_I haI).mpr ?_
        rw [hfg]
        exact (YELLOW_0.def10 hexFX).2.1 _ hfa_LR hfa
      · apply (YELLOW_0.def10 hexFX).2.2.1 _ hfinf_LR
        intro b _ hbFX
        obtain ⟨a, had, haX, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hbFX
        have haI : a ∈ (YELLOW_2.Image L k).carrier := hfdom ▸ had
        exact (hf_iff_le _ a hinfX_I haI).mp ((YELLOW_0.def10 hexX).2.1 a haI haX)
    have h2 : WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image L k) LR f := by
      intro X hX _ _ hexX
      have hexFX := (YELLOW_0.th17 hLR_C hLR_P.2.2 (RELAT_1.image f X)).1
      refine ⟨hexFX, ?_⟩
      have hsupX_I : YELLOW_0.sup X (YELLOW_2.Image L k) ∈ (YELLOW_2.Image L k).carrier :=
        (YELLOW_0.def9 hexX).1
      have hfsup_LR : FUNCT_1.apply f (YELLOW_0.sup X (YELLOW_2.Image L k)) ∈ LR.carrier :=
        (ZFMISC_1.th87.mp (hf_fo.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hsupX_I)))).2
      have hsupFX_LR : YELLOW_0.sup (RELAT_1.image f X) LR ∈ LR.carrier := (YELLOW_0.def9 hexFX).1
      apply hLR_P.2.2 _ _ hsupFX_LR hfsup_LR
      · apply (YELLOW_0.def9 hexFX).2.2.1 _ hfsup_LR
        intro b _ hbFX
        obtain ⟨a, had, haX, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hbFX
        have haI : a ∈ (YELLOW_2.Image L k).carrier := hfdom ▸ had
        exact (hf_iff_le a _ haI hsupX_I).mp ((YELLOW_0.def9 hexX).2.1 a haI haX)
      · have hg_sup_I : FUNCT_1.apply (FUNCT_1.inv f) (YELLOW_0.sup (RELAT_1.image f X) LR) ∈ (YELLOW_2.Image L k).carrier :=
          (ZFMISC_1.th87.mp (hinv_fo.1.2 _ (FUNCT_1.def2.1 ((hinv_fo.2.1 hImg_ne).symm ▸ hsupFX_LR)))).2
        have hfg : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) (YELLOW_0.sup (RELAT_1.image f X) LR)) =
            YELLOW_0.sup (RELAT_1.image f X) LR :=
          (FUNCT_1.th35 hffun hf_11 (hf_onto.symm ▸ hsupFX_LR)).1
        rw [← hfg]
        refine (hf_iff_le _ _ hsupX_I hg_sup_I).mp ?_
        apply (YELLOW_0.def9 hexX).2.2.1 _ hg_sup_I
        intro a haI haX
        have hfa : FUNCT_1.apply f a ∈ RELAT_1.image f X :=
          (FUNCT_1.def6 hffun.2).mpr ⟨a, hfdom.symm ▸ haI, haX, rfl⟩
        have hfa_LR : FUNCT_1.apply f a ∈ LR.carrier :=
          (ZFMISC_1.th87.mp (hf_fo.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ haI)))).2
        refine (hf_iff_le a _ haI hg_sup_I).mpr ?_
        rw [hfg]
        exact (YELLOW_0.def9 hexFX).2.1 _ hfa_LR hfa
    exact ⟨h1, h2⟩
  refine ⟨hg, ?_, ?_⟩
  · rw [hg_eq]
    exact th28 hImg_ne hCne hLLat.2.2.1 hLLat.2.2.2.2 hcor_fo hf_fo hcor_dsp hf_iso_pres.2
  · rw [hg_eq]
    exact th25 hImg_ne hCne hcor_fo hf_fo hcor_infs hf_iso_pres.1

/-- Mizar `WAYBEL20:38` (Theorem 2.11, (2) → (1)) —
    if `Class (EqRel R)` carries a continuous complete lattice `LR` making `x ↦ Class(EqRel R, x)`
    a `CLHomomorphism L LR`, then `subrelstr R` is a `CLSubFrame` of `[:L, L:]`. -/
theorem th38 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    {R : TarskiSet.{u}}
    (hReq : EQREL_1.isEquivalenceRelation L.carrier R)
    (hLR : ∃ LR : ORDERS_2.RelStr.{u},
      LR.carrier ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isLATTICE LR ∧ LATTICE3.isCompletePoset LR ∧ WAYBEL_3.isContinuous LR ∧
      LR.carrier = EQREL_1.Classes L.carrier (EqRel L R) ∧
      ∀ g, FUNCT_2.isFunctionOf g L.carrier LR.carrier →
        (∀ x, x ∈ L.carrier → FUNCT_1.apply g x = EQREL_1.Class (EqRel L R) x) →
        WAYBEL16.isCLHomomorphism L LR g) :
    WAYBEL_5.isCLSubFrame (YELLOW_3.prodRelStr L L) (YELLOW_0.subrelstr (YELLOW_3.prodRelStr L L) R) := by
  obtain ⟨LR, hLRne, hLRLat, hLRC, _, hLRcar, hLRhom⟩ := hLR
  obtain ⟨g, hgfun, hgdom, hgval⟩ := FUNCT_1.sch_Lambda L.carrier (fun x => EQREL_1.Class (EqRel L R) x)
  have hg_fo : FUNCT_2.isFunctionOf g L.carrier LR.carrier := by
    refine ⟨⟨hgfun, fun p hp => ?_⟩, ⟨fun _ => hgdom, fun h => False.elim (hLRne h)⟩⟩
    obtain ⟨x, y, rfl⟩ := hgfun.1 p hp
    have hx : x ∈ L.carrier := hgdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
    have hy : y = EQREL_1.Class (EqRel L R) x := (FUNCT_1.apply_of_mem hgfun.2 hp).symm.trans (hgval x hx)
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ hLRcar.symm ▸ (EQREL_1.def3 hReq).mpr ⟨x, hx, rfl⟩⟩
  have hghom : WAYBEL16.isCLHomomorphism L LR g := hLRhom g hg_fo hgval
  have hpg_fo := productFunc_isFunctionOf hLRne hLRne hg_fo hg_fo
  have hReq_coimg : R = RELAT_1.invimage (FUNCT_3.productFunc g g) (RELAT_1.id LR.carrier) := by
    apply TARSKI.th1; intro p
    constructor
    · intro hpR
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hReq.1 p hpR)
      have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.productFunc g g) := by
        rw [hpg_fo.2.1 (prod_ne hLRne hLRne)]; exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
      refine (FUNCT_1.def7 hpg_fo.1.1.2).mpr ⟨hdom, ?_⟩
      rw [pfunc_apply (hgdom.symm ▸ ha) (hgdom.symm ▸ hb), hgval a ha, hgval b hb]
      exact (RELAT_1.def10 LR.carrier _ _).mpr
        ⟨hLRcar.symm ▸ (EQREL_1.def3 hReq).mpr ⟨a, ha, rfl⟩,
         (EQREL_1.th35 hReq ha).mp hpR⟩
    · intro hp
      obtain ⟨hdom, hval⟩ := (FUNCT_1.def7 hpg_fo.1.1.2).mp hp
      rw [hpg_fo.2.1 (prod_ne hLRne hLRne)] at hdom
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hdom
      rw [pfunc_apply (hgdom.symm ▸ ha) (hgdom.symm ▸ hb), hgval a ha, hgval b hb] at hval
      exact (EQREL_1.th35 hReq ha).mpr ((RELAT_1.def10 LR.carrier _ _).mp hval).2
  exact th34 hLne hLRne hLLat hLC hLRLat hLRC hghom hReq_coimg

/-- Cluster registration: existence of a `directed-sups-preserving kernel` function on any
    non-empty reflexive `RelStr` (`id L.carrier`). -/
theorem reg_exists_dsp_kernel {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hr : ORDERS_2.isReflexive L) :
    ∃ k, FUNCT_2.isFunctionOf k L.carrier L.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving L L k ∧ WAYBEL_1.isKernel L k := by
  refine ⟨RELAT_1.id L.carrier, (WAYBEL_9.id_isFunctionOf L.carrier), ?_, WAYBEL_1.id_isKernel hLne hr⟩
  intro X hX _ _ hexX
  have himg : RELAT_1.image (RELAT_1.id L.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction L.carrier).2]
    constructor
    · rintro ⟨x, hxd, hxX, rfl⟩
      rw [FUNCT_1.th18 ((RELAT_1.th45 (X := L.carrier)).1 ▸ hxd)]; exact hxX
    · intro hyX
      exact ⟨y, (RELAT_1.th45 (X := L.carrier)).1.symm ▸ hX y hyX, hyX, (FUNCT_1.th18 (hX y hyX)).symm⟩
  rw [himg, FUNCT_1.th18 (YELLOW_0.def9 hexX).1]
  exact ⟨hexX, rfl⟩

/-- Mizar `WAYBEL20:def 4` (`kernel_congruence k`) — `[:k, k:]⁻¹(id |L|)`. -/
noncomputable def kernel_congruence (L : ORDERS_2.RelStr.{u}) (k : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.invimage (FUNCT_3.productFunc k k) (RELAT_1.id L.carrier)

/-- Coherence for `kernel_congruence k`: it is a non-empty subset of `[:L, L:]`. -/
theorem kernel_congruence_coherence {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) {k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier) :
    kernel_congruence L k ≠ (∅ : TarskiSet.{u}) ∧
    kernel_congruence L k ⊆ (YELLOW_3.prodRelStr L L).carrier := by
  have hpL := (rfl : (YELLOW_3.prodRelStr L L).carrier = ZFMISC_1.product L.carrier L.carrier)
  have hpk := productFunc_isFunctionOf hLne hLne hk hk
  have hsub : kernel_congruence L k ⊆ (YELLOW_3.prodRelStr L L).carrier := by
    rw [hpL]
    intro p hp
    have hd := ((FUNCT_1.def7 hpk.1.1.2).mp hp).1
    rwa [hpk.2.1 (prod_ne hLne hLne)] at hd
  have hne : kernel_congruence L k ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    have hkx : FUNCT_1.apply k x ∈ L.carrier :=
      (ZFMISC_1.th87.mp (hk.1.2 _ (FUNCT_1.def2.1 ((hk.2.1 hLne).symm ▸ hx)))).2
    have hm : TARSKI.pair x x ∈ kernel_congruence L k := by
      refine (FUNCT_1.def7 hpk.1.1.2).mpr ⟨?_, ?_⟩
      · rw [hpk.2.1 (prod_ne hLne hLne)]; exact ZFMISC_1.th87.mpr ⟨hx, hx⟩
      · rw [pfunc_apply ((hk.2.1 hLne).symm ▸ hx) ((hk.2.1 hLne).symm ▸ hx)]
        exact (RELAT_1.def10 L.carrier _ _).mpr ⟨hkx, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  exact ⟨hne, hsub⟩

/-- Mizar `WAYBEL20:39` — `kernel_congruence k` is an equivalence relation on `L.carrier`. -/
theorem th39 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) {k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier) :
    EQREL_1.isEquivalenceRelation L.carrier (kernel_congruence L k) :=
  th2 hLne hk

/-- Mizar `WAYBEL20:40` (Theorem 2.11, (3) → (1)) —
    for a directed-sups-preserving kernel `k` on a continuous complete lattice `L`,
    `kernel_congruence k` is a `CLCongruence`. -/
theorem th40 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L k) :
    isCLCongruence L (kernel_congruence L k) := by
  have hReq := th39 hLne hk
  obtain ⟨LR, hLRne, hLRLat, hLRC, hLRcont, hLRcar, _, hLRhom⟩ :=
    th37 hLne hLLat hLC hLcont hk hker hdsp rfl
  exact ⟨hReq, th38 hLne hLLat hLC hReq ⟨LR, hLRne, hLRLat, hLRC, hLRcont, hLRcar, hLRhom⟩⟩

/-- Mizar `WAYBEL20:def 5` (`L ./. R`, Definition 2.12 part II — lattice quotient):
    the quotient lattice on `Class (EqRel R)` ordered by `inf(x, L) ≤ inf(y, L)`. -/
noncomputable def quotient (L : ORDERS_2.RelStr.{u}) (R : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  let C := EQREL_1.Classes L.carrier (EqRel L R)
  let IRel := AXIOMS.sep (ZFMISC_1.product C C)
    (fun p => ∃ x y, x ∈ C ∧ y ∈ C ∧ p = TARSKI.pair x y ∧
      ORDERS_2.le L (YELLOW_0.inf x L) (YELLOW_0.inf y L))
  ⟨⟨C⟩, IRel, fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1⟩

/-- Specification and properties of `L ./. R` (Definition 2.12 part II):
    `L ./. R` is a continuous complete lattice with carrier `Class (EqRel R)`
    and `x ≤ y ↔ inf(x, L) ≤ inf(y, L)`. -/
theorem quotient_spec {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {R : TarskiSet.{u}} (hR : isCLCongruence L R) :
    (quotient L R).carrier ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isLATTICE (quotient L R) ∧
    LATTICE3.isCompletePoset (quotient L R) ∧
    WAYBEL_3.isContinuous (quotient L R) ∧
    (quotient L R).carrier = EQREL_1.Classes L.carrier (EqRel L R) ∧
    ∀ x y, x ∈ (quotient L R).carrier → y ∈ (quotient L R).carrier →
      (ORDERS_2.le (quotient L R) x y ↔ ORDERS_2.le L (YELLOW_0.inf x L) (YELLOW_0.inf y L)) := by
  have hk := kernel_op_def3 (L := L) R
  have ⟨hk_fo, hker⟩ := kernel_op_isKernel hLne hLLat hLC hR
  have ⟨hdsp, hReq_co⟩ := th36 hLne hLLat hLC hR
  obtain ⟨LR, hLRne, hLRLat, hLRC, hLRcont, hLRcar, hLRrel, _⟩ :=
    th37 hLne hLLat hLC hLcont hk_fo hker hdsp hReq_co
  -- Show quotient L R = LR
  have hrel_eq : (quotient L R).InternalRel = LR.InternalRel := by
    rw [hLRrel]
    apply TARSKI.th1; intro p
    change p ∈ AXIOMS.sep (ZFMISC_1.product (EQREL_1.Classes L.carrier (EqRel L R))
        (EQREL_1.Classes L.carrier (EqRel L R))) _ ↔ _
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hpC, X, Y, hXC, hYC, rfl, hle⟩
      obtain ⟨x, hxL, rfl⟩ := (EQREL_1.def3 hR.1).mp hXC
      obtain ⟨y, hyL, rfl⟩ := (EQREL_1.def3 hR.1).mp hYC
      refine ⟨hpC, x, y, hxL, hyL, rfl, ?_⟩
      rw [hk.2.2 x hxL, hk.2.2 y hyL]
      exact hle
    · rintro ⟨hpC, x, y, hxL, hyL, rfl, hle⟩
      rw [hk.2.2 x hxL, hk.2.2 y hyL] at hle
      exact ⟨hpC, EQREL_1.Class (EqRel L R) x, EQREL_1.Class (EqRel L R) y,
        (EQREL_1.def3 hR.1).mpr ⟨x, hxL, rfl⟩,
        (EQREL_1.def3 hR.1).mpr ⟨y, hyL, rfl⟩, rfl, hle⟩
  have hq_eq : quotient L R = LR := by
    cases LR with | mk os ir hsub =>
    cases os with | mk car =>
    simp only [quotient] at hrel_eq hLRcar ⊢
    subst hLRcar; subst hrel_eq; rfl
  refine ⟨hq_eq ▸ hLRne, hq_eq ▸ hLRLat, hq_eq ▸ hLRC, hq_eq ▸ hLRcont, rfl, fun x y hx hy => ?_⟩
  change TARSKI.pair x y ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, a, b, _, _, heq, hle⟩
    have ⟨e1, e2⟩ := XTUPLE_0.th1 heq
    exact e1 ▸ e2 ▸ hle
  · intro hle
    exact ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, hx, hy, rfl, hle⟩

/-- Uniqueness for `L ./. R`. -/
theorem quotient_uniq {L Q : ORDERS_2.RelStr.{u}} {R : TarskiSet.{u}}
    (hcar : Q.carrier = EQREL_1.Classes L.carrier (EqRel L R))
    (hrel_sub : Q.InternalRel ⊆ ZFMISC_1.product Q.carrier Q.carrier)
    (hle : ∀ x y, x ∈ Q.carrier → y ∈ Q.carrier →
      (ORDERS_2.le Q x y ↔ ORDERS_2.le L (YELLOW_0.inf x L) (YELLOW_0.inf y L))) :
    Q = quotient L R := by
  cases Q with | mk os ir hsub =>
  cases os with | mk car =>
  simp only [quotient] at hcar hrel_sub hle ⊢
  subst hcar
  congr 1
  apply TARSKI.th1; intro p
  rw [AXIOMS.sep_iff]
  constructor
  · intro hp
    have hprod := hrel_sub p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hprod
    exact ⟨hprod, x, y, hx, hy, rfl, (hle x y hx hy).mp hp⟩
  · rintro ⟨_, x, y, hx, hy, rfl, h⟩
    exact (hle x y hx hy).mpr h

/-- Mizar `WAYBEL20:41` (Corollary 2.13, elements of `L ./. R`) —
    `x ∈ (L ./. R).carrier ↔ ∃ y ∈ L.carrier, x = Class(EqRel R, y)`. -/
theorem th41 {L : ORDERS_2.RelStr.{u}} {R x : TarskiSet.{u}}
    (hR : isCLCongruence L R) :
    x ∈ (quotient L R).carrier ↔ ∃ y, y ∈ L.carrier ∧ x = EQREL_1.Class (EqRel L R) y :=
  EQREL_1.def3 hR.1

/-- Mizar `WAYBEL20:42` (Corollary 2.13, congruence → kernel → congruence) —
    `R = kernel_congruence (kernel_op R)`. -/
theorem th42 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    {R : TarskiSet.{u}} (hR : isCLCongruence L R) :
    R = kernel_congruence L (kernel_op L R) :=
  (th36 hLne hLLat hLC hR).2

/-- Mizar `WAYBEL20:43` (Theorem 2.14, kernel → congruence → kernel) —
    `k = kernel_op (kernel_congruence k)`. -/
theorem th43 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L k) :
    k = kernel_op L (kernel_congruence L k) := by
  have hkc_cong := th40 hLne hLLat hLC hLcont hk hker hdsp
  have hpk := productFunc_isFunctionOf hLne hLne hk hk
  have hkdom : RELAT_1.dom k = L.carrier := hk.2.1 hLne
  apply kernel_op_uniq hLne hk
  intro x hx
  have hkxL : FUNCT_1.apply k x ∈ L.carrier :=
    (ZFMISC_1.th87.mp (hk.1.2 _ (FUNCT_1.def2.1 (hkdom.symm ▸ hx)))).2
  have hex := (YELLOW_0.th17 hLC hLLat.2.2.2.2 (EQREL_1.Class (EqRel L (kernel_congruence L k)) x)).2
  have hd := YELLOW_0.def10 hex
  apply hLLat.2.2.2.2 _ _ hkxL hd.1
  · apply hd.2.2.1 _ hkxL
    intro y hyL hyC
    have hyx : TARSKI.pair y x ∈ kernel_congruence L k :=
      (EQREL_1.th19 hkc_cong.1.1 hkc_cong.1.2.1 hkc_cong.1.2.2.1).mp hyC
    have hval := ((FUNCT_1.def7 hpk.1.1.2).mp hyx).2
    rw [pfunc_apply (hkdom.symm ▸ hyL) (hkdom.symm ▸ hx)] at hval
    have hky_eq_kx : FUNCT_1.apply k y = FUNCT_1.apply k x :=
      ((RELAT_1.def10 L.carrier _ _).mp hval).2
    have hky_le_y : ORDERS_2.le L (FUNCT_1.apply k y) y := by
      have hle := (YELLOW_2.th9 hLne hk ((WAYBEL_9.id_isFunctionOf L.carrier))).mp hker.2 y hyL
      rwa [FUNCT_1.th18 hyL] at hle
    rwa [← hky_eq_kx]
  · apply hd.2.1 _ hkxL
    refine (EQREL_1.th19 hkc_cong.1.1 hkc_cong.1.2.1 hkc_cong.1.2.2.1).mpr ?_
    refine (FUNCT_1.def7 hpk.1.1.2).mpr ⟨?_, ?_⟩
    · rw [hpk.2.1 (prod_ne hLne hLne)]; exact ZFMISC_1.th87.mpr ⟨hkxL, hx⟩
    · rw [pfunc_apply (hkdom.symm ▸ hkxL) (hkdom.symm ▸ hx)]
      have hkx_img : FUNCT_1.apply k x ∈ RELAT_1.rng k :=
        (FUNCT_1.def3 hk.1.1.2).mpr ⟨x, hkdom.symm ▸ hx, rfl⟩
      rw [WAYBEL_1.lm2 hLne hk hker.1.1 hkx_img]
      exact (RELAT_1.def10 L.carrier _ _).mpr ⟨hkxL, rfl⟩

/-- Mizar `WAYBEL20:44` (Proposition 2.15, p. 63) —
    for an infs-preserving projection `p` on a continuous complete lattice `L`,
    `Image p` is a continuous lattice and is infs-inheriting. -/
theorem th44 {L : ORDERS_2.RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier)
    (hproj : WAYBEL_1.isProjection L p)
    (hinfs : WAYBEL_0.isInfsPreserving L L p) :
    WAYBEL_0.isLATTICE (YELLOW_2.Image L p) ∧
    LATTICE3.isCompletePoset (YELLOW_2.Image L p) ∧
    WAYBEL_3.isContinuous (YELLOW_2.Image L p) ∧
    YELLOW_0.isInfsInheriting L (YELLOW_2.Image L p) := by
  let Lc := AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))
  let SLc := YELLOW_0.subrelstr L Lc
  have hLc_sub : Lc ⊆ L.carrier := fun _ hc => ((AXIOMS.sep_iff _ _ _).mp hc).1
  have hLc_ne : ¬ STRUCT_0.isEmpty SLc.toOneSorted := (WAYBEL_1.th43 hLne hLLat.2.2 hp hproj).1.2
  have hfull_Lc := YELLOW_0.th56 (L := L) hLc_sub
  have h51 := (WAYBEL_1.th51 hLne hLLat.2.2 hp hproj rfl).1 hinfs
  have hSLc_infs : YELLOW_0.isInfsInheriting L SLc := h51.1
  have hImg_infs : YELLOW_0.isInfsInheriting L (YELLOW_2.Image L p) := h51.2
  have hSLc_sups : YELLOW_0.isSupsInheriting L SLc := WAYBEL_1.th49 hLne hLLat.2.2 hp hproj.2 rfl
  have hSLc_dsp : WAYBEL_0.isDirectedSupsInheriting L SLc := fun X hX _ _ hexX =>
    hSLc_sups X hX hexX
  have hSLc_res := WAYBEL_5.thm27_ii hLne hLLat hLC hLcont
    ⟨hfull_Lc.1, hfull_Lc.2, hLc_ne, hSLc_infs, hSLc_dsp⟩
  let pc := RELAT_1.restrict p Lc
  have hpc_fo : FUNCT_2.isFunctionOf pc SLc.carrier SLc.carrier :=
    WAYBEL_1.th45 hLne hLLat.2.2 hp hproj rfl
  have hpc_clo : WAYBEL_1.isClosure SLc pc := WAYBEL_1.th47 hLne hLLat.2.2 hp hproj rfl
  have hpc_infs : WAYBEL_0.isInfsPreserving SLc SLc pc := by
    intro X hX _
    have hex_pcX := (YELLOW_0.th17 hSLc_res.2.1 hSLc_res.1.2.2.2.2 (RELAT_1.image pc X)).2
    refine ⟨hex_pcX, ?_⟩
    have hXL : X ⊆ L.carrier := fun z hz => hLc_sub z (hX z hz)
    have hexL := (YELLOW_0.th17 hLC hLLat.2.2.2.2 X).2
    have hpres := hinfs X hXL hexL
    have himg_eq : RELAT_1.image pc X = RELAT_1.image p X := RELAT_1.th129 hX
    have hsubX := YELLOW_0.th63 hLLat.2.2.2.1 hfull_Lc.1 hfull_Lc.2 hX hexL (hSLc_infs X hX hexL)
    have hpcX_sub : RELAT_1.image pc X ⊆ SLc.carrier := fun z hz => by
      obtain ⟨a, had, _, rfl⟩ := (FUNCT_1.def6 hpc_fo.1.1.2).mp hz
      exact (ZFMISC_1.th87.mp (hpc_fo.1.2 _ (FUNCT_1.def2.1 had))).2
    have hex_pX := (YELLOW_0.th17 hLC hLLat.2.2.2.2 (RELAT_1.image p X)).2
    have hsub_pX := YELLOW_0.th63 hLLat.2.2.2.1 hfull_Lc.1 hfull_Lc.2 hpcX_sub
      (himg_eq.symm ▸ hex_pX) (hSLc_infs _ hpcX_sub (himg_eq.symm ▸ hex_pX))
    rw [hsub_pX.2, himg_eq, hpres.2, ← hsubX.2]
    exact (FUNCT_1.th47 hp.1.1.2 ((hpc_fo.2.1 hLc_ne).symm ▸ (YELLOW_0.def10 hsubX.1).1)).symm
  have hcpc_fo := WAYBEL_1.corestr_isFunctionOf (L1 := SLc) (L2 := SLc) hLc_ne hLc_ne hpc_fo
  have hcpc_infs : WAYBEL_0.isInfsPreserving SLc (YELLOW_2.Image SLc pc) (WAYBEL_1.corestr SLc pc) :=
    th19 hSLc_res.1.2.2.2.1 hpc_fo hpc_infs
  have hcpc_sups : WAYBEL_0.isSupsPreserving SLc (YELLOW_2.Image SLc pc) (WAYBEL_1.corestr SLc pc) :=
    (WAYBEL_1.th55 hLc_ne hSLc_res.1.2.2 hpc_fo hpc_clo).1
  have hcpc_dsp : WAYBEL_0.isDirectedSupsPreserving SLc (YELLOW_2.Image SLc pc) (WAYBEL_1.corestr SLc pc) :=
    fun X hX _ _ hexX => hcpc_sups X hX hexX
  have hcpc_onto : FUNCT_2.isOnto (WAYBEL_1.corestr SLc pc) (YELLOW_2.Image SLc pc).carrier := by
    rw [WAYBEL_1.th30 hpc_fo.1.1.1]; rfl
  have hImg_pc_ne : (YELLOW_2.Image SLc pc).carrier ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Image_nonempty hLc_ne hLc_ne hpc_fo
  have hImg_pc_sub := YELLOW_0.th56 (L := SLc) (FUNCT_2.functionOf_rng_sub hpc_fo)
  have hImg_pc_P : ORDERS_2.isPoset (YELLOW_2.Image SLc pc) :=
    ⟨fun x hx => YELLOW_0.th60 hImg_pc_sub.2
       (hSLc_res.1.2.2.1 x (hImg_pc_sub.1.1 x hx)) hx hx,
     fun x y z hx hy hz hxy hyz => YELLOW_0.th60 hImg_pc_sub.2
       (hSLc_res.1.2.2.2.1 x y z (hImg_pc_sub.1.1 x hx) (hImg_pc_sub.1.1 y hy) (hImg_pc_sub.1.1 z hz)
         (YELLOW_0.th59 hImg_pc_sub.1 hxy)
         (YELLOW_0.th59 hImg_pc_sub.1 hyz)) hx hz,
     fun x y hx hy hxy hyx =>
       hSLc_res.1.2.2.2.2 x y (hImg_pc_sub.1.1 x hx) (hImg_pc_sub.1.1 y hy)
         (YELLOW_0.th59 hImg_pc_sub.1 hxy)
         (YELLOW_0.th59 hImg_pc_sub.1 hyx)⟩
  have hImg_pc_res := WAYBEL_5.thm27_iii hLc_ne hSLc_res.1 hSLc_res.2.1 hSLc_res.2.2
    hImg_pc_ne hImg_pc_P hcpc_fo hcpc_infs hcpc_dsp hcpc_onto
  -- Show Image L p = Image SLc pc
  have hrng_eq : RELAT_1.rng p = RELAT_1.rng pc :=
    (WAYBEL_1.th44 hLne hLLat.2.2 hp hproj).1.symm
  have hImg_eq : YELLOW_2.Image L p = YELLOW_2.Image SLc pc := by
    have hfull_p := YELLOW_0.th56 (L := L) (FUNCT_2.functionOf_rng_sub hp)
    have hfull_pc_L := WAYBEL15.th1 hfull_Lc.1 hfull_Lc.2 hImg_pc_sub.1 hImg_pc_sub.2
    exact YELLOW_0.th57 hfull_p.2 hfull_pc_L.2 hrng_eq
  rw [hImg_eq]
  exact ⟨hImg_pc_res.1, hImg_pc_res.2.1, hImg_pc_res.2.2, hImg_eq ▸ hImg_infs⟩

end WAYBEL20
