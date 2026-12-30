module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.WELLORD1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_0
public import MizarCCL.QUANTAL1

@[expose] public section

/-!
# WAYBEL_1: Galois Connections (CCL Chapter 0, Section 3)

Translation of Mizar MML article `WAYBEL_1` (index 240 of 368).
Covers distributivity, min/max, order isomorphism equivalence, Galois connections,
upper/lower adjoints, projections, closure and kernel operators, `corestr` and
`inclusion`, Heyting algebras, pseudocomplements, complements, and Boolean lattices.
-/

namespace WAYBEL_1

universe u

open ORDERS_2 (RelStr)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun w =>
    ⟨fun hw => (h ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem sup_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 h).1

private theorem inf_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf X L ∈ L.carrier := (YELLOW_0.def10 h).1

private theorem join_mem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetJoin L a b ∈ L.carrier := (LATTICE3.posetJoin_spec hS ha hb).1

private theorem meet_mem {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetMeet L a b ∈ L.carrier := (LATTICE3.posetMeet_spec hI ha hb).1

private theorem fun_rng_sub {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.rng f ⊆ B := fun y hy => by
  obtain ⟨x, hp⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2

private theorem fun_dom_eq {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = A :=
  ((FUNCT_2.def1 f A B).mp hf.2).1 hB

private theorem fun_apply_mem {A B f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B :=
  FUNCT_2.th5 hf hB hx

private theorem inv_isOneToOne {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FUNCT_1.inv f) := by
  have hinvf := FUNCT_1.inv_isFunction hf h11
  have h32 := (FUNCT_1.th32 hf hinvf h11).mp rfl
  refine (FUNCT_1.def4 (FUNCT_1.inv f)).mpr fun y1 y2 hy1 hy2 heq => ?_
  have h33 := (FUNCT_1.th33 h11).1
  have h1 := ((h32.2 y1 (FUNCT_1.apply (FUNCT_1.inv f) y1)).mp ⟨h33 ▸ hy1, rfl⟩).2
  have h2 := ((h32.2 y2 (FUNCT_1.apply (FUNCT_1.inv f) y2)).mp ⟨h33 ▸ hy2, rfl⟩).2
  rw [h1, h2, heq]

private theorem subrelstr_isFull (L : RelStr.{u}) (X : TarskiSet.{u}) :
    YELLOW_0.isFull L (YELLOW_0.subrelstr L X) := rfl

private theorem subrelstr_isSubRelStr {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    YELLOW_0.isSubRelStr L (YELLOW_0.subrelstr L X) :=
  ⟨hX, fun p hp => ((XBOOLE_0.def4 L.InternalRel (ZFMISC_1.product X X) p).mp hp).1⟩

private theorem full_subrelstr_isPoset {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hS : YELLOW_0.isSubRelStr L S) (hSf : YELLOW_0.isFull L S) :
    ORDERS_2.isPoset S :=
  ⟨fun x hx => YELLOW_0.th60 hSf (hP.1 x (hS.1 x hx)) hx hx,
   fun x y z hx hy hz hxy hyz =>
     YELLOW_0.th60 hSf (hP.2.1 x y z (hS.1 x hx) (hS.1 y hy) (hS.1 z hz)
       (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyz)) hx hz,
   fun x y hx hy hxy hyx =>
     hP.2.2 x y (hS.1 x hx) (hS.1 y hy) (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyx)⟩

private theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hrel : RELAT_1.isRelation (RELAT_1.comp f g) := RELAT_1.comp_isRelation f g
  have hfl : FUNCT_1.isFunctionLike (RELAT_1.comp f g) := FUNCT_1.comp_isFunctionLike hf.1.1.2 hg.1.1.2
  have hdomf : RELAT_1.dom f = A := fun_dom_eq hf hB
  have hdomg : RELAT_1.dom g = B := fun_dom_eq hg hC
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hp
      exact hdomf ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ B := fun_apply_mem hf hB hx
      have h1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hx, rfl⟩
      have h2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
        (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hfx, rfl⟩
      exact (RELAT_1.dom_iff _ x).mpr ⟨_, (RELAT_1.def8 f g _ _).mpr ⟨_, h1, h2⟩⟩
  have hrf : RELSET_1.isRelationOf (RELAT_1.comp f g) A C := fun p hp => by
    obtain ⟨x, z, rfl⟩ := hrel p hp
    obtain ⟨y, hxy, hyz⟩ := (RELAT_1.def8 f g x z).mp hp
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1, (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2⟩
  exact ⟨⟨⟨hrel, hfl⟩, hrf⟩, (FUNCT_2.def1 _ A C).mpr ⟨fun _ => hdom, fun he => (hC he).elim⟩⟩

private theorem id_isFunctionOf (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id A) A A := by
  have hfn := FUNCT_1.id_isFunction A
  have hrf : RELSET_1.isRelationOf (RELAT_1.id A) A A := fun p hp => by
    obtain ⟨x, y, rfl⟩ := hfn.1 p hp
    have ⟨hx, hxy⟩ := (RELAT_1.def10 A x y).mp hp
    exact ZFMISC_1.th87.mpr ⟨hx, hxy ▸ hx⟩
  refine ⟨⟨hfn, hrf⟩, (FUNCT_2.def1 _ A A).mpr ⟨fun _ => RELAT_1.th45.1, fun he => ?_⟩⟩
  subst he
  apply TARSKI.extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := hfn.1 p hp
    exact (not_mem_empty x ((RELAT_1.def10 ∅ x y).mp hp).1).elim
  · intro hp; exact (not_mem_empty p hp).elim

private theorem fun_ext {A B f g : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g A B)
    (heq : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g :=
  FUNCT_1.th2 hf.1.1 hg.1.1 ((fun_dom_eq hf hB).trans (fun_dom_eq hg hB).symm)
    (fun x hx => heq x ((fun_dom_eq hf hB) ▸ hx))

/-! ## Preliminaries -/

/-- Mizar `WAYBEL_1:def 1` (redefinition of `one-to-one` for functions between non-empty 1-sorted structures). -/
theorem def1 {L1 L2 : STRUCT_0.OneSorted.{u}} (hL2 : ¬ STRUCT_0.isEmpty L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier) :
    FUNCT_1.isOneToOne f ↔
      ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → FUNCT_1.apply f x = FUNCT_1.apply f y → x = y := by
  have hdom := fun_dom_eq hf hL2
  constructor
  · intro h11 x y hx hy hxy
    exact (FUNCT_1.def4 f).mp h11 x y (hdom ▸ hx) (hdom ▸ hy) hxy
  · intro h
    exact (FUNCT_1.def4 f).mpr fun x y hx hy hxy => h x y (hdom ▸ hx) (hdom ▸ hy) hxy

/-- Mizar `WAYBEL_1:def 2` (redefinition of `monotone`). -/
theorem def2 {L1 L2 : RelStr.{u}} {f : TarskiSet.{u}} :
    ORDERS_3.isMonotone L1 L2 f ↔
      ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → ORDERS_2.le L1 x y →
        ORDERS_2.le L2 (FUNCT_1.apply f x) (FUNCT_1.apply f y) := Iff.rfl

/-- Mizar `WAYBEL_1:1` (`Th1`): monotonicity of meet. -/
theorem th1 {L : RelStr.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) :
    ORDERS_2.le L (LATTICE3.posetMeet L x z) (LATTICE3.posetMeet L y z) := by
  have hxz := LATTICE3.posetMeet_spec hI hx hz
  have hyz := LATTICE3.posetMeet_spec hI hy hz
  have h1 := (YELLOW_0.th23 ha hI hy hz hyz.1).mp rfl
  exact h1.2.2 _ hxz.1 (ht _ x y hxz.1 hx hy hxz.2.1 hxy) hxz.2.2.1

/-- Mizar `WAYBEL_1:2` (`Th2`): monotonicity of join. -/
theorem th2 {L : RelStr.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) :
    ORDERS_2.le L (LATTICE3.posetJoin L x z) (LATTICE3.posetJoin L y z) := by
  have hxz := LATTICE3.posetJoin_spec hS hx hz
  have hyz := LATTICE3.posetJoin_spec hS hy hz
  have h1 := (YELLOW_0.th22 ha hS hx hz hxz.1).mp rfl
  exact h1.2.2 _ hyz.1 (ht x y _ hx hy hyz.1 hxy hyz.2.1) hyz.2.2.1

/-- Mizar `WAYBEL_1:3` (`Th3`): `Bottom L /\ x = Bottom L` and `Bottom L \/ x = x`. -/
theorem th3 {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    (LATTICE3.withInfima L →
      LATTICE3.posetMeet L (YELLOW_0.Bottom L) x = YELLOW_0.Bottom L) ∧
    (LATTICE3.withSuprema L → ORDERS_2.isReflexive L → ORDERS_2.isTransitive L →
      LATTICE3.posetJoin L (YELLOW_0.Bottom L) x = x) := by
  have hbotm : YELLOW_0.Bottom L ∈ L.carrier := sup_mem (YELLOW_0.th42 hlb ha).1
  have hbotle : ORDERS_2.le L (YELLOW_0.Bottom L) x := YELLOW_0.th44 hlb ha hx
  refine ⟨fun hI => ?_, fun hS hr _ => ?_⟩
  · have hM := LATTICE3.posetMeet_spec hI hbotm hx
    exact ha _ _ hM.1 hbotm hM.2.1 (YELLOW_0.th44 hlb ha hM.1)
  · exact ((YELLOW_0.th22 ha hS hbotm hx hx).mpr ⟨hbotle, hr x hx, fun _ _ _ hxc => hxc⟩).symm

/-- Mizar `WAYBEL_1:4` (`Th4`): `Top L /\ x = x` and `Top L \/ x = Top L`. -/
theorem th4 {L : RelStr.{u}}
    (hub : YELLOW_0.isUpperBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    (LATTICE3.withInfima L → ORDERS_2.isTransitive L → ORDERS_2.isReflexive L →
      LATTICE3.posetMeet L (YELLOW_0.Top L) x = x) ∧
    (LATTICE3.withSuprema L →
      LATTICE3.posetJoin L (YELLOW_0.Top L) x = YELLOW_0.Top L) := by
  have htopm : YELLOW_0.Top L ∈ L.carrier := inf_mem (YELLOW_0.th43 hub ha).1
  have htople : ORDERS_2.le L x (YELLOW_0.Top L) := YELLOW_0.th45 hub ha hx
  refine ⟨fun hI _ hr => ?_, fun hS => ?_⟩
  · exact ((YELLOW_0.th23 ha hI htopm hx hx).mpr ⟨htople, hr x hx, fun _ _ _ hcx => hcx⟩).symm
  · have hJ := LATTICE3.posetJoin_spec hS htopm hx
    exact ha _ _ hJ.1 htopm (YELLOW_0.th45 hub ha hJ.1) hJ.2.1

/-- Mizar `WAYBEL_1:def 3` (`Def3`): `L is distributive`. -/
def isDistributive (L : RelStr.{u}) : Prop :=
  ∀ x y z, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier →
    LATTICE3.posetMeet L x (LATTICE3.posetJoin L y z) =
      LATTICE3.posetJoin L (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L x z)

private theorem meet_comm {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y = LATTICE3.posetMeet L y x := by
  have hxy := LATTICE3.posetMeet_spec hI hx hy
  have hyx := LATTICE3.posetMeet_spec hI hy hx
  exact ha _ _ hxy.1 hyx.1 (hyx.2.2.2 _ hxy.1 hxy.2.2.1 hxy.2.1) (hxy.2.2.2 _ hyx.1 hyx.2.2.1 hyx.2.1)

private theorem join_comm {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y = LATTICE3.posetJoin L y x := by
  have hxy := LATTICE3.posetJoin_spec hS hx hy
  have hyx := LATTICE3.posetJoin_spec hS hy hx
  exact ha _ _ hxy.1 hyx.1 (hxy.2.2.2 _ hyx.1 hyx.2.2.1 hyx.2.1) (hyx.2.2.2 _ hxy.1 hxy.2.2.1 hxy.2.1)

private theorem join_assoc {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) (hP : ORDERS_2.isPoset L)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    LATTICE3.posetJoin L (LATTICE3.posetJoin L x y) z =
      LATTICE3.posetJoin L x (LATTICE3.posetJoin L y z) := by
  have hxy := LATTICE3.posetJoin_spec hS hx hy
  have hyz := LATTICE3.posetJoin_spec hS hy hz
  have h1 := LATTICE3.posetJoin_spec hS hxy.1 hz
  have h2 := LATTICE3.posetJoin_spec hS hx hyz.1
  exact hP.2.2 _ _ h1.1 h2.1
    (h1.2.2.2 _ h2.1 (hxy.2.2.2 _ h2.1 h2.2.1 (hP.2.1 _ _ _ hy hyz.1 h2.1 hyz.2.1 h2.2.2.1))
      (hP.2.1 _ _ _ hz hyz.1 h2.1 hyz.2.2.1 h2.2.2.1))
    (h2.2.2.2 _ h1.1 (hP.2.1 _ _ _ hx hxy.1 h1.1 hxy.2.1 h1.2.1)
      (hyz.2.2.2 _ h1.1 (hP.2.1 _ _ _ hy hxy.1 h1.1 hxy.2.2.1 h1.2.1) h1.2.2.1))

private theorem meet_assoc {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    LATTICE3.posetMeet L (LATTICE3.posetMeet L x y) z =
      LATTICE3.posetMeet L x (LATTICE3.posetMeet L y z) := by
  have hxy := LATTICE3.posetMeet_spec hI hx hy
  have hyz := LATTICE3.posetMeet_spec hI hy hz
  have h1 := LATTICE3.posetMeet_spec hI hxy.1 hz
  have h2 := LATTICE3.posetMeet_spec hI hx hyz.1
  exact hP.2.2 _ _ h1.1 h2.1
    (h2.2.2.2 _ h1.1 (hP.2.1 _ _ _ h1.1 hxy.1 hx h1.2.1 hxy.2.1)
      (hyz.2.2.2 _ h1.1 (hP.2.1 _ _ _ h1.1 hxy.1 hy h1.2.1 hxy.2.2.1) h1.2.2.1))
    (h1.2.2.2 _ h2.1 (hxy.2.2.2 _ h2.1 h2.2.1 (hP.2.1 _ _ _ h2.1 hyz.1 hy h2.2.2.1 hyz.2.1))
      (hP.2.1 _ _ _ h2.1 hyz.1 hz h2.2.2.1 hyz.2.2.1))

private theorem meet_absorb {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x (LATTICE3.posetJoin L x y) = x := by
  have hxy := LATTICE3.posetJoin_spec hL.2.1 hx hy
  exact ((YELLOW_0.th23 hL.2.2.2.2 hL.1 hx hxy.1 hx).mpr
    ⟨hL.2.2.1 x hx, hxy.2.1, fun _ _ hcx _ => hcx⟩).symm

private theorem join_absorb {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x (LATTICE3.posetMeet L x y) = x := by
  have hxy := LATTICE3.posetMeet_spec hL.1 hx hy
  exact ((YELLOW_0.th22 hL.2.2.2.2 hL.2.1 hx hxy.1 hx).mpr
    ⟨hL.2.2.1 x hx, hxy.2.1, fun _ _ hxc _ => hxc⟩).symm

private theorem meet_idem {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : LATTICE3.posetMeet L x x = x :=
  ((YELLOW_0.th23 hP.2.2 hI hx hx hx).mpr ⟨hP.1 x hx, hP.1 x hx, fun _ _ h _ => h⟩).symm

private theorem join_idem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : LATTICE3.posetJoin L x x = x :=
  ((YELLOW_0.th22 hP.2.2 hS hx hx hx).mpr ⟨hP.1 x hx, hP.1 x hx, fun _ _ h _ => h⟩).symm

/-- Mizar `WAYBEL_1:5` (`Th5`): dual distributivity equivalence in a lattice. -/
theorem th5 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    isDistributive L ↔
      ∀ x y z, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier →
        LATTICE3.posetJoin L x (LATTICE3.posetMeet L y z) =
          LATTICE3.posetMeet L (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L x z) := by
  have hI := hL.1; have hS := hL.2.1; have hP := hL.2.2
  constructor
  · intro hd x y z hx hy hz
    have hxy := join_mem hS hx hy
    have hxz := join_mem hS hx hz
    have hyz := meet_mem hI hy hz
    have h1 := hd (LATTICE3.posetJoin L x y) x z hxy hx hz
    have h2 : LATTICE3.posetMeet L (LATTICE3.posetJoin L x y) x = x := by
      rw [meet_comm hI hP.2.2 hxy hx, meet_absorb hL hx hy]
    have h3 : LATTICE3.posetMeet L (LATTICE3.posetJoin L x y) z =
        LATTICE3.posetJoin L (LATTICE3.posetMeet L z x) (LATTICE3.posetMeet L z y) := by
      rw [meet_comm hI hP.2.2 hxy hz]; exact hd z x y hz hx hy
    rw [h1, h2, h3, ← join_assoc hS hP hx (meet_mem hI hz hx) (meet_mem hI hz hy),
      meet_comm hI hP.2.2 hz hx, join_absorb hL hx hz, meet_comm hI hP.2.2 hz hy]
  · intro hd x y z hx hy hz
    have hxy := meet_mem hI hx hy
    have hxz := meet_mem hI hx hz
    have h1 := hd (LATTICE3.posetMeet L x y) x z hxy hx hz
    have h2 : LATTICE3.posetJoin L (LATTICE3.posetMeet L x y) x = x := by
      rw [join_comm hS hP.2.2 hxy hx, join_absorb hL hx hy]
    have h3 : LATTICE3.posetJoin L (LATTICE3.posetMeet L x y) z =
        LATTICE3.posetMeet L (LATTICE3.posetJoin L z x) (LATTICE3.posetJoin L z y) := by
      rw [join_comm hS hP.2.2 hxy hz]; exact hd z x y hz hx hy
    rw [h1, h2, h3, ← meet_assoc hI hP hx (join_mem hS hz hx) (join_mem hS hz hy),
      join_comm hS hP.2.2 hz hx, meet_absorb hL hx hz, join_comm hS hP.2.2 hz hy]

/-- Cluster registration: `BoolePoset X` is distributive. -/
theorem BoolePoset_isDistributive (X : TarskiSet.{u}) :
    isDistributive (YELLOW_1.BoolePoset X) := by
  intro x y z hx hy hz
  have hbne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
    rw [h] at h0; exact not_mem_empty ∅ h0
  rw [YELLOW_1.th4 X] at hx hy hz ⊢
  have hsubX : ∀ a, a ∈ (YELLOW_1.InclPoset (ZFMISC_1.bool X)).carrier → a ⊆ X :=
    fun a ha => (ZFMISC_1.def1 X a).mp ha
  have hyzU : y ∪ z ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th8 (hsubX y hy) (hsubX z hz))
  have hxyI : x ∩ y ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th1 XBOOLE_1.th17 (hsubX x hx))
  have hxzI : x ∩ z ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th1 XBOOLE_1.th17 (hsubX x hx))
  have hI1 : x ∩ (y ∪ z) ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th1 XBOOLE_1.th17 (hsubX x hx))
  have hU1 : (x ∩ y) ∪ (x ∩ z) ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th8 ((ZFMISC_1.def1 X _).mp hxyI) ((ZFMISC_1.def1 X _).mp hxzI))
  rw [YELLOW_1.th8 hbne hy hz hyzU, YELLOW_1.th9 hbne hx hyzU hI1,
    YELLOW_1.th9 hbne hx hy hxyI, YELLOW_1.th9 hbne hx hz hxzI,
    YELLOW_1.th8 hbne hxyI hxzI hU1]
  exact XBOOLE_1.th23

/-- Mizar `WAYBEL_1:def 4`: `ex_min_of X, S`. -/
def exMinOf (X : TarskiSet.{u}) (S : RelStr.{u}) : Prop :=
  YELLOW_0.exInfOf X S ∧ YELLOW_0.inf X S ∈ X

/-- Mizar `WAYBEL_1:def 5` (`Def5`): `ex_max_of X, S`. -/
def exMaxOf (X : TarskiSet.{u}) (S : RelStr.{u}) : Prop :=
  YELLOW_0.exSupOf X S ∧ YELLOW_0.sup X S ∈ X

/-- Mizar `WAYBEL_1:def 6` (`Def6`): `s is_minimum_of X`. -/
def isMinimumOf (S : RelStr.{u}) (s X : TarskiSet.{u}) : Prop :=
  YELLOW_0.exInfOf X S ∧ s = YELLOW_0.inf X S ∧ YELLOW_0.inf X S ∈ X

/-- Mizar `WAYBEL_1:def 7` (`Def7`): `s is_maximum_of X`. -/
def isMaximumOf (S : RelStr.{u}) (s X : TarskiSet.{u}) : Prop :=
  YELLOW_0.exSupOf X S ∧ s = YELLOW_0.sup X S ∧ YELLOW_0.sup X S ∈ X

/-- Cluster registration: `id L` is isomorphic. -/
theorem id_isIsomorphic (L : RelStr.{u}) :
    WAYBEL_0.isIsomorphic L L (RELAT_1.id L.carrier) := by
  by_cases hL : STRUCT_0.isEmpty L.toOneSorted
  · exact Or.inr ⟨hL, hL⟩
  · refine (WAYBEL_0.th66 hL hL (id_isFunctionOf L.carrier)).mpr
      ⟨FUNCT_1.id_isOneToOne L.carrier, RELAT_1.th45.2, fun x y hx hy => ?_⟩
    rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]

/-- Mizar `WAYBEL_1:def 8` (`Def8`): `L1, L2 are_isomorphic`. -/
def areIsomorphic (L1 L2 : RelStr.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f L1.carrier L2.carrier ∧ WAYBEL_0.isIsomorphic L1 L2 f

theorem areIsomorphic_refl (L : RelStr.{u}) : areIsomorphic L L :=
  ⟨RELAT_1.id L.carrier, id_isFunctionOf L.carrier, id_isIsomorphic L⟩

/-- Mizar `WAYBEL_1:6`: symmetry of `are_isomorphic` for non-empty `RelStr`s. -/
theorem th6 {L1 L2 : RelStr.{u}}
    (h1 : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2 : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hiso : areIsomorphic L1 L2) : areIsomorphic L2 L1 := by
  obtain ⟨f, hf, hfiso⟩ := hiso
  obtain ⟨_, _, h11, hmon, hinv_fn, hinv_mon⟩ := hfiso.resolve_right fun h => h1 h.1
  have hinv_inv : FUNCT_1.inv (FUNCT_1.inv f) = f := FUNCT_1.th43 hf.1.1 h11
  refine ⟨FUNCT_1.inv f, hinv_fn, Or.inl ⟨h2, h1, inv_isOneToOne hf.1.1 h11, hinv_mon, ?_, ?_⟩⟩
  · rw [hinv_inv]; exact hf
  · rw [hinv_inv]; exact hmon

/-- Mizar `WAYBEL_1:7`: transitivity of `are_isomorphic`. -/
theorem th7 {L1 L2 L3 : RelStr.{u}}
    (h12 : areIsomorphic L1 L2) (h23 : areIsomorphic L2 L3) : areIsomorphic L1 L3 := by
  obtain ⟨f, hf, hfiso⟩ := h12
  obtain ⟨g, hg, hgiso⟩ := h23
  by_cases h1 : STRUCT_0.isEmpty L1.toOneSorted
  · have h2 : STRUCT_0.isEmpty L2.toOneSorted := (hfiso.resolve_left fun h => h.1 h1).2
    have h3 : STRUCT_0.isEmpty L3.toOneSorted := (hgiso.resolve_left fun h => h.1 h2).2
    have h1eq : L1.carrier = (∅ : TarskiSet.{u}) := h1
    have h3eq : L3.carrier = (∅ : TarskiSet.{u}) := h3
    refine ⟨(∅ : TarskiSet.{u}), ?_, Or.inr ⟨h1, h3⟩⟩
    rw [h1eq, h3eq]
    have h0 := id_isFunctionOf (∅ : TarskiSet.{u})
    have hid0 : RELAT_1.id (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
      ((FUNCT_2.def1 _ ∅ ∅).mp h0.2).2 rfl
    rwa [hid0] at h0
  · have h2 : ¬ STRUCT_0.isEmpty L2.toOneSorted := (hfiso.resolve_right fun h => h1 h.1).2.1
    have h3 : ¬ STRUCT_0.isEmpty L3.toOneSorted := (hgiso.resolve_right fun h => h2 h.1).2.1
    have h66f := (WAYBEL_0.th66 h1 h2 hf).mp hfiso
    have h66g := (WAYBEL_0.th66 h2 h3 hg).mp hgiso
    have hcomp := comp_isFunctionOf h2 h3 hf hg
    have hdomf := fun_dom_eq hf h2
    refine ⟨RELAT_1.comp f g, hcomp, (WAYBEL_0.th66 h1 h3 hcomp).mpr ⟨?_, ?_, ?_⟩⟩
    · exact FUNCT_1.th24 hf.1.1.2 hg.1.1.2 h66f.1 h66g.1
    · rw [RELAT_1.th127, h66f.2.1]
      apply TARSKI.extensionality
      intro z
      constructor
      · intro hz; exact fun_rng_sub hg z (RELAT_1.th111 z hz)
      · intro hz
        obtain ⟨y, hydom, hgy⟩ := (FUNCT_1.def3 hg.1.1.2).mp (h66g.2.1 ▸ hz)
        exact (RELAT_1.def13 g L2.carrier z).mpr
          ⟨y, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hydom, hgy⟩, (fun_dom_eq hg h3) ▸ hydom⟩
    · intro x y hx hy
      rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hx), FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hy)]
      exact (h66f.2.2 x y hx hy).trans
        (h66g.2.2 _ _ (fun_apply_mem hf h2 hx) (fun_apply_mem hf h2 hy))

/-! ## Galois Connections -/

/-- Mizar `WAYBEL_1:def 9` (`Def9`): `Connection of S, T`. -/
def isConnection (S T : RelStr.{u}) (gc : TarskiSet.{u}) : Prop :=
  ∃ g d, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧
    FUNCT_2.isFunctionOf d T.carrier S.carrier ∧ gc = TARSKI.pair g d

/-- Mizar `WAYBEL_1:def 10` (`Def10`): `gc is Galois`. -/
def isGalois (S T : RelStr.{u}) (gc : TarskiSet.{u}) : Prop :=
  ∃ g d, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧
    FUNCT_2.isFunctionOf d T.carrier S.carrier ∧ gc = TARSKI.pair g d ∧
    ORDERS_3.isMonotone S T g ∧ ORDERS_3.isMonotone T S d ∧
    ∀ t s, t ∈ T.carrier → s ∈ S.carrier →
      (ORDERS_2.le T t (FUNCT_1.apply g s) ↔ ORDERS_2.le S (FUNCT_1.apply d t) s)

/-- Mizar `WAYBEL_1:8` (`Th8`): characterization of `[g, d] is Galois`. -/
theorem th8 {S T : RelStr.{u}} {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier) :
    isGalois S T (TARSKI.pair g d) ↔
      ORDERS_3.isMonotone S T g ∧ ORDERS_3.isMonotone T S d ∧
      ∀ t s, t ∈ T.carrier → s ∈ S.carrier →
        (ORDERS_2.le T t (FUNCT_1.apply g s) ↔ ORDERS_2.le S (FUNCT_1.apply d t) s) := by
  constructor
  · rintro ⟨g', d', _, _, hpair, hgm, hdm, hiff⟩
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hpair
    exact ⟨hgm, hdm, hiff⟩
  · rintro ⟨hgm, hdm, hiff⟩
    exact ⟨g, d, hg, hd, rfl, hgm, hdm, hiff⟩

/-- Mizar `WAYBEL_1:def 11` (`Def11`): `g is upper_adjoint`. -/
def isUpperAdjoint (S T : RelStr.{u}) (g : TarskiSet.{u}) : Prop :=
  ∃ d, FUNCT_2.isFunctionOf d T.carrier S.carrier ∧ isGalois S T (TARSKI.pair g d)

/-- Mizar `WAYBEL_1:def 12` (`Def12`): `d is lower_adjoint`. -/
def isLowerAdjoint (S T : RelStr.{u}) (d : TarskiSet.{u}) : Prop :=
  ∃ g, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧ isGalois S T (TARSKI.pair g d)

/-- Mizar `WAYBEL_1:9` (`Th9`): components of a Galois connection are upper and lower adjoints. -/
theorem th9 {S T : RelStr.{u}} {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d)) :
    isUpperAdjoint S T g ∧ isLowerAdjoint S T d :=
  ⟨⟨d, hd, hgal⟩, ⟨g, hg, hgal⟩⟩

/-- Mizar `WAYBEL_1:10` (`Th10`): `[g, d]` is Galois iff `g` is monotone and `d.t` is minimum of `g"(uparrow t)`. -/
theorem th10 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier) :
    isGalois S T (TARSKI.pair g d) ↔
      ORDERS_3.isMonotone S T g ∧
      ∀ t, t ∈ T.carrier →
        isMinimumOf S (FUNCT_1.apply d t) (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) := by
  have hdomg := fun_dom_eq hg hTne
  have hinv_iff : ∀ t s, t ∈ T.carrier → s ∈ S.carrier →
      (s ∈ RELAT_1.invimage g (WAYBEL_0.uparrowPt T t) ↔ ORDERS_2.le T t (FUNCT_1.apply g s)) := by
    intro t s ht hs
    constructor
    · intro h
      obtain ⟨y, hpy, hyU⟩ := (RELAT_1.def14 g _ s).mp h
      have hyeq : y = FUNCT_1.apply g s := ((FUNCT_1.th1 hg.1.1.2).mp hpy).2
      rw [hyeq] at hyU
      exact (WAYBEL_0.th18 ht (fun_apply_mem hg hTne hs)).mp hyU
    · intro hle
      exact (RELAT_1.def14 g _ s).mpr
        ⟨FUNCT_1.apply g s, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hs, rfl⟩,
         (WAYBEL_0.th18 ht (fun_apply_mem hg hTne hs)).mpr hle⟩
  constructor
  · intro hgal
    obtain ⟨hgm, _, hiff⟩ := (th8 hg hd).mp hgal
    refine ⟨hgm, fun t ht => ?_⟩
    have hdtm : FUNCT_1.apply d t ∈ S.carrier := fun_apply_mem hd hSne ht
    have hdt_in : FUNCT_1.apply d t ∈ RELAT_1.invimage g (WAYBEL_0.uparrowPt T t) :=
      (hinv_iff t _ ht hdtm).mpr ((hiff t _ ht hdtm).mpr (hPS.1 _ hdtm))
    have hres := (YELLOW_0.th31 hPS.2.2 hdtm (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t))).mpr
      ⟨fun s hs hsI => (hiff t s ht hs).mp ((hinv_iff t s ht hs).mp hsI),
       fun b hb hlb => hlb _ hdtm hdt_in⟩
    exact ⟨hres.2, hres.1, hres.1 ▸ hdt_in⟩
  · rintro ⟨hgm, hmin⟩
    have hiff : ∀ t s, t ∈ T.carrier → s ∈ S.carrier →
        (ORDERS_2.le T t (FUNCT_1.apply g s) ↔ ORDERS_2.le S (FUNCT_1.apply d t) s) := by
      intro t s ht hs
      obtain ⟨hex, heq, hmem⟩ := hmin t ht
      have hdtm := fun_apply_mem hd hSne ht
      have hi := (YELLOW_0.th31 hPS.2.2 hdtm _).mp ⟨heq, hex⟩
      constructor
      · intro hle; exact hi.1 s hs ((hinv_iff t s ht hs).mpr hle)
      · intro hle
        have h1 : ORDERS_2.le T t (FUNCT_1.apply g (FUNCT_1.apply d t)) :=
          (hinv_iff t _ ht hdtm).mp (heq ▸ hmem)
        exact hPT.2.1 t _ _ ht (fun_apply_mem hg hTne hdtm) (fun_apply_mem hg hTne hs)
          h1 (hgm _ s hdtm hs hle)
    have hdm : ORDERS_3.isMonotone T S d := by
      intro t1 t2 ht1 ht2 ht12
      have hdt2 := fun_apply_mem hd hSne ht2
      have h1 : ORDERS_2.le T t2 (FUNCT_1.apply g (FUNCT_1.apply d t2)) :=
        (hiff t2 _ ht2 hdt2).mpr (hPS.1 _ hdt2)
      exact (hiff t1 _ ht1 hdt2).mp
        (hPT.2.1 t1 t2 _ ht1 ht2 (fun_apply_mem hg hTne hdt2) ht12 h1)
    exact (th8 hg hd).mpr ⟨hgm, hdm, hiff⟩

/-- Mizar `WAYBEL_1:11` (`Th11`): `[g, d]` is Galois iff `d` is monotone and `g.s` is maximum of `d"(downarrow s)`. -/
theorem th11 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier) :
    isGalois S T (TARSKI.pair g d) ↔
      ORDERS_3.isMonotone T S d ∧
      ∀ s, s ∈ S.carrier →
        isMaximumOf T (FUNCT_1.apply g s) (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) := by
  have hdomd := fun_dom_eq hd hSne
  have hinv_iff : ∀ s t, s ∈ S.carrier → t ∈ T.carrier →
      (t ∈ RELAT_1.invimage d (WAYBEL_0.downarrowPt S s) ↔ ORDERS_2.le S (FUNCT_1.apply d t) s) := by
    intro s t hs ht
    constructor
    · intro h
      obtain ⟨y, hpy, hyD⟩ := (RELAT_1.def14 d _ t).mp h
      have hyeq : y = FUNCT_1.apply d t := ((FUNCT_1.th1 hd.1.1.2).mp hpy).2
      rw [hyeq] at hyD
      exact (WAYBEL_0.th17 hs (fun_apply_mem hd hSne ht)).mp hyD
    · intro hle
      exact (RELAT_1.def14 d _ t).mpr
        ⟨FUNCT_1.apply d t, (FUNCT_1.th1 hd.1.1.2).mpr ⟨hdomd ▸ ht, rfl⟩,
         (WAYBEL_0.th17 hs (fun_apply_mem hd hSne ht)).mpr hle⟩
  constructor
  · intro hgal
    obtain ⟨_, hdm, hiff⟩ := (th8 hg hd).mp hgal
    refine ⟨hdm, fun s hs => ?_⟩
    have hgsm : FUNCT_1.apply g s ∈ T.carrier := fun_apply_mem hg hTne hs
    have hgs_in : FUNCT_1.apply g s ∈ RELAT_1.invimage d (WAYBEL_0.downarrowPt S s) :=
      (hinv_iff s _ hs hgsm).mpr ((hiff _ s hgsm hs).mp (hPT.1 _ hgsm))
    have hres := (YELLOW_0.th30 hPT.2.2 hgsm (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s))).mpr
      ⟨fun t ht htI => (hiff t s ht hs).mpr ((hinv_iff s t hs ht).mp htI),
       fun b hb hub => hub _ hgsm hgs_in⟩
    exact ⟨hres.2, hres.1, hres.1 ▸ hgs_in⟩
  · rintro ⟨hdm, hmax⟩
    have hiff : ∀ t s, t ∈ T.carrier → s ∈ S.carrier →
        (ORDERS_2.le T t (FUNCT_1.apply g s) ↔ ORDERS_2.le S (FUNCT_1.apply d t) s) := by
      intro t s ht hs
      obtain ⟨hex, heq, hmem⟩ := hmax s hs
      have hgsm := fun_apply_mem hg hTne hs
      have hu := (YELLOW_0.th30 hPT.2.2 hgsm _).mp ⟨heq, hex⟩
      constructor
      · intro hle
        have h1 : ORDERS_2.le S (FUNCT_1.apply d (FUNCT_1.apply g s)) s :=
          (hinv_iff s _ hs hgsm).mp (heq ▸ hmem)
        exact hPS.2.1 _ _ s (fun_apply_mem hd hSne ht) (fun_apply_mem hd hSne hgsm) hs
          (hdm t _ ht hgsm hle) h1
      · intro hle; exact hu.1 t ht ((hinv_iff s t hs ht).mpr hle)
    have hgm : ORDERS_3.isMonotone S T g := by
      intro s1 s2 hs1 hs2 hs12
      have hgs1 := fun_apply_mem hg hTne hs1
      have h1 : ORDERS_2.le S (FUNCT_1.apply d (FUNCT_1.apply g s1)) s1 :=
        (hiff _ s1 hgs1 hs1).mp (hPT.1 _ hgs1)
      exact (hiff _ s2 hgs1 hs2).mpr
        (hPS.2.1 _ s1 s2 (fun_apply_mem hd hSne hgs1) hs1 hs2 h1 hs12)
    exact (th8 hg hd).mpr ⟨hgm, hdm, hiff⟩

/-- Mizar `WAYBEL_1:12` (`Th12`): every upper adjoint is infs-preserving. -/
theorem th12 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hua : isUpperAdjoint S T g) :
    WAYBEL_0.isInfsPreserving S T g := by
  obtain ⟨d, hd, hgal⟩ := hua
  obtain ⟨hgm, _, hiff⟩ := (th8 hg hd).mp hgal
  have hdomg := fun_dom_eq hg hTne
  intro X hX hexX
  have hm := inf_mem hexX
  have hiX := (YELLOW_0.th31 hPS.2.2 hm X).mp ⟨rfl, hexX⟩
  have hgm_mem := fun_apply_mem hg hTne hm
  have hres := (YELLOW_0.th31 hPT.2.2 hgm_mem (RELAT_1.image g X)).mpr
    ⟨YELLOW_2.th13 hTne hg hX hm hgm hiX.1, fun t ht htle => by
      apply (hiff t _ ht hm).mpr
      apply hiX.2 _ (fun_apply_mem hd hSne ht)
      intro x hx hxX
      apply (hiff t x ht hx).mp
      apply htle (FUNCT_1.apply g x) (fun_apply_mem hg hTne hx)
      exact (RELAT_1.def13 g X _).mpr ⟨x, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hx, rfl⟩, hxX⟩⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `WAYBEL_1:13` (`Th13`): every lower adjoint is sups-preserving. -/
theorem th13 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hla : isLowerAdjoint S T d) :
    WAYBEL_0.isSupsPreserving T S d := by
  obtain ⟨g, hg, hgal⟩ := hla
  obtain ⟨_, hdm, hiff⟩ := (th8 hg hd).mp hgal
  have hdomd := fun_dom_eq hd hSne
  intro X hX hexX
  have hm := sup_mem hexX
  have hsX := (YELLOW_0.th30 hPT.2.2 hm X).mp ⟨rfl, hexX⟩
  have hdm_mem := fun_apply_mem hd hSne hm
  have hres := (YELLOW_0.th30 hPS.2.2 hdm_mem (RELAT_1.image d X)).mpr
    ⟨YELLOW_2.th14 hSne hd hX hm hdm hsX.1, fun s hs hsge => by
      apply (hiff _ s hm hs).mp
      apply hsX.2 _ (fun_apply_mem hg hTne hs)
      intro t ht htX
      apply (hiff t s ht hs).mpr
      apply hsge (FUNCT_1.apply d t) (fun_apply_mem hd hSne ht)
      exact (RELAT_1.def13 d X _).mpr ⟨t, (FUNCT_1.th1 hd.1.1.2).mpr ⟨hdomd ▸ ht, rfl⟩, htX⟩⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `WAYBEL_1:14` (`Th14`): adjoint functor theorem for infs-preserving maps from complete posets. -/
theorem th14 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T) (hcS : LATTICE3.isCompletePoset S)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hip : WAYBEL_0.isInfsPreserving S T g) :
    ∃ d, FUNCT_2.isFunctionOf d T.carrier S.carrier ∧ isGalois S T (TARSKI.pair g d) ∧
      ∀ t, t ∈ T.carrier →
        isMinimumOf S (FUNCT_1.apply d t) (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) := by
  have hdomg := fun_dom_eq hg hTne
  have hgm : ORDERS_3.isMonotone S T g := by
    intro x y hx hy hxy
    let X := TARSKI.upair x y
    have hXsub : X ⊆ S.carrier := fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
    have hinfX : x = YELLOW_0.inf X S ∧ YELLOW_0.exInfOf X S :=
      (YELLOW_0.th31 hPS.2.2 hx X).mpr
        ⟨fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hPS.1 x hx) (fun h => h ▸ hxy),
         fun b _ hb => hb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl))⟩
    have hpres := hip X hXsub hinfX.2
    have hinfIm := (YELLOW_0.th31 hPT.2.2 (inf_mem hpres.1) (RELAT_1.image g X)).mp ⟨rfl, hpres.1⟩
    have hgyIm : FUNCT_1.apply g y ∈ RELAT_1.image g X :=
      (RELAT_1.def13 g X _).mpr ⟨y, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hy, rfl⟩,
        (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
    have hle := hinfIm.1 _ (fun_apply_mem hg hTne hy) hgyIm
    rw [hpres.2, ← hinfX.1] at hle
    exact hle
  let d := AXIOMS.sep (ZFMISC_1.product T.carrier S.carrier)
    (fun p => ∃ t, t ∈ T.carrier ∧ p = TARSKI.pair t (YELLOW_0.inf (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) S))
  have hd_rel : RELAT_1.isRelation d := fun p hp => by
    obtain ⟨t, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨t, _, rfl⟩
  have hd_fl : FUNCT_1.isFunctionLike d := fun x y1 y2 h1 h2 => by
    obtain ⟨t1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨t2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨ht, rfl⟩ := XTUPLE_0.th1 hp2
    rw [ht]
  have hd_dom : RELAT_1.dom d = T.carrier := by
    apply TARSKI.extensionality
    intro t
    constructor
    · intro ht
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff d t).mp ht
      obtain ⟨t', ht', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact ht'
    · intro ht
      have hex := (YELLOW_0.th17 hcS hPS.2.2 (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t))).2
      exact (RELAT_1.dom_iff d t).mpr ⟨_, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨ht, inf_mem hex⟩, t, ht, rfl⟩⟩
  have hd : FUNCT_2.isFunctionOf d T.carrier S.carrier :=
    ⟨⟨⟨hd_rel, hd_fl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
     (FUNCT_2.def1 d T.carrier S.carrier).mpr ⟨fun _ => hd_dom, fun he => (hSne he).elim⟩⟩
  have hd_app : ∀ t, t ∈ T.carrier →
      FUNCT_1.apply d t = YELLOW_0.inf (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) S := by
    intro t ht
    have hex := (YELLOW_0.th17 hcS hPS.2.2 (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t))).2
    have hp : TARSKI.pair t (YELLOW_0.inf (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) S) ∈ d :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨ht, inf_mem hex⟩, t, ht, rfl⟩
    exact ((FUNCT_1.th1 hd.1.1.2).mp hp).2.symm
  have hmin : ∀ t, t ∈ T.carrier →
      isMinimumOf S (FUNCT_1.apply d t) (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) := by
    intro t ht
    let X := RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)
    have hXsub : X ⊆ S.carrier := fun s hs => by
      obtain ⟨_, hps, _⟩ := (RELAT_1.def14 g _ s).mp hs
      exact hdomg ▸ ((FUNCT_1.th1 hg.1.1.2).mp hps).1
    have hexX := (YELLOW_0.th17 hcS hPS.2.2 X).2
    have hpres := hip X hXsub hexX
    have hinfIm := (YELLOW_0.th31 hPT.2.2 (inf_mem hpres.1) (RELAT_1.image g X)).mp ⟨rfl, hpres.1⟩
    have htle : LATTICE3.isLEThan T t (RELAT_1.image g X) := by
      intro y hy hyIm
      obtain ⟨s, hps, hsX⟩ := (RELAT_1.def13 g X y).mp hyIm
      obtain ⟨y', hps', hy'U⟩ := (RELAT_1.def14 g _ s).mp hsX
      have hyy' : y = y' := (((FUNCT_1.th1 hg.1.1.2).mp hps).2).trans (((FUNCT_1.th1 hg.1.1.2).mp hps').2).symm
      rw [hyy']
      exact (WAYBEL_0.th18 ht (hyy' ▸ hy)).mp hy'U
    have ht_le_g : ORDERS_2.le T t (FUNCT_1.apply g (YELLOW_0.inf X S)) := by
      rw [← hpres.2]; exact hinfIm.2 t ht htle
    have hmem : YELLOW_0.inf X S ∈ X :=
      (RELAT_1.def14 g _ _).mpr ⟨_, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ inf_mem hexX, rfl⟩,
        (WAYBEL_0.th18 ht (fun_apply_mem hg hTne (inf_mem hexX))).mpr ht_le_g⟩
    exact ⟨hexX, hd_app t ht, hmem⟩
  exact ⟨d, hd, (th10 hSne hTne hPS hPT hg hd).mpr ⟨hgm, hmin⟩, hmin⟩

/-- Mizar `WAYBEL_1:15` (`Th15`): adjoint functor theorem for sups-preserving maps from complete posets. -/
theorem th15 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T) (hcT : LATTICE3.isCompletePoset T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hsp : WAYBEL_0.isSupsPreserving T S d) :
    ∃ g, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧ isGalois S T (TARSKI.pair g d) ∧
      ∀ s, s ∈ S.carrier →
        isMaximumOf T (FUNCT_1.apply g s) (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) := by
  have hdomd := fun_dom_eq hd hSne
  have hdm : ORDERS_3.isMonotone T S d := by
    intro x y hx hy hxy
    let X := TARSKI.upair x y
    have hXsub : X ⊆ T.carrier := fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
    have hsupX : y = YELLOW_0.sup X T ∧ YELLOW_0.exSupOf X T :=
      (YELLOW_0.th30 hPT.2.2 hy X).mpr
        ⟨fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hPT.1 y hy),
         fun b _ hb => hb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩
    have hpres := hsp X hXsub hsupX.2
    have hsupIm := (YELLOW_0.th30 hPS.2.2 (sup_mem hpres.1) (RELAT_1.image d X)).mp ⟨rfl, hpres.1⟩
    have hdxIm : FUNCT_1.apply d x ∈ RELAT_1.image d X :=
      (RELAT_1.def13 d X _).mpr ⟨x, (FUNCT_1.th1 hd.1.1.2).mpr ⟨hdomd ▸ hx, rfl⟩,
        (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
    have hle := hsupIm.1 _ (fun_apply_mem hd hSne hx) hdxIm
    rw [hpres.2, ← hsupX.1] at hle
    exact hle
  let g := AXIOMS.sep (ZFMISC_1.product S.carrier T.carrier)
    (fun p => ∃ s, s ∈ S.carrier ∧ p = TARSKI.pair s (YELLOW_0.sup (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) T))
  have hg_rel : RELAT_1.isRelation g := fun p hp => by
    obtain ⟨s, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨s, _, rfl⟩
  have hg_fl : FUNCT_1.isFunctionLike g := fun x y1 y2 h1 h2 => by
    obtain ⟨s1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨s2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨hs, rfl⟩ := XTUPLE_0.th1 hp2
    rw [hs]
  have hg_dom : RELAT_1.dom g = S.carrier := by
    apply TARSKI.extensionality
    intro s
    constructor
    · intro hs
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff g s).mp hs
      obtain ⟨s', hs', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hs'
    · intro hs
      have hex := (YELLOW_0.th17 hcT hPT.2.2 (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s))).1
      exact (RELAT_1.dom_iff g s).mpr ⟨_, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨hs, sup_mem hex⟩, s, hs, rfl⟩⟩
  have hg : FUNCT_2.isFunctionOf g S.carrier T.carrier :=
    ⟨⟨⟨hg_rel, hg_fl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
     (FUNCT_2.def1 g S.carrier T.carrier).mpr ⟨fun _ => hg_dom, fun he => (hTne he).elim⟩⟩
  have hg_app : ∀ s, s ∈ S.carrier →
      FUNCT_1.apply g s = YELLOW_0.sup (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) T := by
    intro s hs
    have hex := (YELLOW_0.th17 hcT hPT.2.2 (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s))).1
    have hp : TARSKI.pair s (YELLOW_0.sup (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) T) ∈ g :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hs, sup_mem hex⟩, s, hs, rfl⟩
    exact ((FUNCT_1.th1 hg.1.1.2).mp hp).2.symm
  have hmax : ∀ s, s ∈ S.carrier →
      isMaximumOf T (FUNCT_1.apply g s) (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) := by
    intro s hs
    let X := RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)
    have hXsub : X ⊆ T.carrier := fun t ht => by
      obtain ⟨_, hpt, _⟩ := (RELAT_1.def14 d _ t).mp ht
      exact hdomd ▸ ((FUNCT_1.th1 hd.1.1.2).mp hpt).1
    have hexX := (YELLOW_0.th17 hcT hPT.2.2 X).1
    have hpres := hsp X hXsub hexX
    have hsupIm := (YELLOW_0.th30 hPS.2.2 (sup_mem hpres.1) (RELAT_1.image d X)).mp ⟨rfl, hpres.1⟩
    have hsge : LATTICE3.isSetLEThan S (RELAT_1.image d X) s := by
      intro y hy hyIm
      obtain ⟨t, hpt, htX⟩ := (RELAT_1.def13 d X y).mp hyIm
      obtain ⟨y', hpt', hy'D⟩ := (RELAT_1.def14 d _ t).mp htX
      have hyy' : y = y' := (((FUNCT_1.th1 hd.1.1.2).mp hpt).2).trans (((FUNCT_1.th1 hd.1.1.2).mp hpt').2).symm
      rw [hyy']
      exact (WAYBEL_0.th17 hs (hyy' ▸ hy)).mp hy'D
    have hd_le_s : ORDERS_2.le S (FUNCT_1.apply d (YELLOW_0.sup X T)) s := by
      rw [← hpres.2]; exact hsupIm.2 s hs hsge
    have hmem : YELLOW_0.sup X T ∈ X :=
      (RELAT_1.def14 d _ _).mpr ⟨_, (FUNCT_1.th1 hd.1.1.2).mpr ⟨hdomd ▸ sup_mem hexX, rfl⟩,
        (WAYBEL_0.th17 hs (fun_apply_mem hd hSne (sup_mem hexX))).mpr hd_le_s⟩
    exact ⟨hexX, hg_app s hs, hmem⟩
  exact ⟨g, hg, (th11 hSne hTne hPS hPT hg hd).mpr ⟨hdm, hmax⟩, hmax⟩

/-- Mizar `WAYBEL_1:16`: on a complete poset, `g` is infs-preserving iff monotone and upper adjoint. -/
theorem th16 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T) (hcS : LATTICE3.isCompletePoset S)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier) :
    WAYBEL_0.isInfsPreserving S T g ↔ ORDERS_3.isMonotone S T g ∧ isUpperAdjoint S T g := by
  constructor
  · intro hip
    obtain ⟨d, hd, hgal, _⟩ := th14 hSne hTne hPS hPT hcS hg hip
    exact ⟨((th8 hg hd).mp hgal).1, ⟨d, hd, hgal⟩⟩
  · rintro ⟨_, hua⟩
    exact th12 hSne hTne hPS hPT hg hua

/-- Mizar `WAYBEL_1:17` (`Th17`): on a complete poset, `d` is sups-preserving iff monotone and lower adjoint. -/
theorem th17 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T) (hcT : LATTICE3.isCompletePoset T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier) :
    WAYBEL_0.isSupsPreserving T S d ↔ ORDERS_3.isMonotone T S d ∧ isLowerAdjoint S T d := by
  constructor
  · intro hsp
    obtain ⟨g, hg, hgal, _⟩ := th15 hSne hTne hPS hPT hcT hd hsp
    exact ⟨((th8 hg hd).mp hgal).2.1, ⟨g, hg, hgal⟩⟩
  · rintro ⟨_, hla⟩
    exact th13 hSne hTne hPS hPT hd hla

/-- Mizar `WAYBEL_1:18` (`Th18`): unit and counit of a Galois connection (`d*g <= id S` and `id T <= g*d`). -/
theorem th18 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d)) :
    YELLOW_2.funcLe S.carrier S (RELAT_1.comp g d) (RELAT_1.id S.carrier) ∧
      YELLOW_2.funcLe T.carrier T (RELAT_1.id T.carrier) (RELAT_1.comp d g) := by
  obtain ⟨_, _, hiff⟩ := (th8 hg hd).mp hgal
  have hdomg := fun_dom_eq hg hTne
  have hdomd := fun_dom_eq hd hSne
  refine ⟨(YELLOW_2.th9 hSne (comp_isFunctionOf hTne hSne hg hd) (id_isFunctionOf S.carrier)).mpr
    (fun s hs => ?_),
    (YELLOW_2.th9 hTne (id_isFunctionOf T.carrier) (comp_isFunctionOf hSne hTne hd hg)).mpr
    (fun t ht => ?_)⟩
  · rw [FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs), FUNCT_1.th18 hs]
    exact (hiff _ s (fun_apply_mem hg hTne hs) hs).mp (hPT.1 _ (fun_apply_mem hg hTne hs))
  · rw [FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht), FUNCT_1.th18 ht]
    exact (hiff t _ ht (fun_apply_mem hd hSne ht)).mpr (hPS.1 _ (fun_apply_mem hd hSne ht))

/-- Mizar `WAYBEL_1:19` (`Th19`): monotone maps with `d*g <= id S` and `id T <= g*d` form a Galois connection. -/
theorem th19 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgm : ORDERS_3.isMonotone S T g) (hdm : ORDERS_3.isMonotone T S d)
    (hdg : YELLOW_2.funcLe S.carrier S (RELAT_1.comp g d) (RELAT_1.id S.carrier))
    (hgd : YELLOW_2.funcLe T.carrier T (RELAT_1.id T.carrier) (RELAT_1.comp d g)) :
    isGalois S T (TARSKI.pair g d) := by
  have hdomg := fun_dom_eq hg hTne
  have hdomd := fun_dom_eq hd hSne
  have hdg' := (YELLOW_2.th9 hSne (comp_isFunctionOf hTne hSne hg hd) (id_isFunctionOf S.carrier)).mp hdg
  have hgd' := (YELLOW_2.th9 hTne (id_isFunctionOf T.carrier) (comp_isFunctionOf hSne hTne hd hg)).mp hgd
  refine (th8 hg hd).mpr ⟨hgm, hdm, fun t s ht hs => ⟨fun hle => ?_, fun hle => ?_⟩⟩
  · have h1 := hdg' s hs
    rw [FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs), FUNCT_1.th18 hs] at h1
    exact hPS.2.1 _ _ s (fun_apply_mem hd hSne ht) (fun_apply_mem hd hSne (fun_apply_mem hg hTne hs)) hs
      (hdm t _ ht (fun_apply_mem hg hTne hs) hle) h1
  · have h1 := hgd' t ht
    rw [FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht), FUNCT_1.th18 ht] at h1
    exact hPT.2.1 t _ _ ht (fun_apply_mem hg hTne (fun_apply_mem hd hSne ht)) (fun_apply_mem hg hTne hs)
      h1 (hgm _ s (fun_apply_mem hd hSne ht) hs hle)

/-- Mizar `WAYBEL_1:20` (`Th20`): triangle identities `d = d*g*d` and `g = g*d*g`. -/
theorem th20 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgm : ORDERS_3.isMonotone S T g) (hdm : ORDERS_3.isMonotone T S d)
    (hdg : YELLOW_2.funcLe S.carrier S (RELAT_1.comp g d) (RELAT_1.id S.carrier))
    (hgd : YELLOW_2.funcLe T.carrier T (RELAT_1.id T.carrier) (RELAT_1.comp d g)) :
    d = RELAT_1.comp (RELAT_1.comp d g) d ∧ g = RELAT_1.comp (RELAT_1.comp g d) g := by
  have hdomg := fun_dom_eq hg hTne
  have hdomd := fun_dom_eq hd hSne
  have hdg_fn := comp_isFunctionOf hTne hSne hg hd
  have hgd_fn := comp_isFunctionOf hSne hTne hd hg
  have hdg' := (YELLOW_2.th9 hSne hdg_fn (id_isFunctionOf S.carrier)).mp hdg
  have hgd' := (YELLOW_2.th9 hTne (id_isFunctionOf T.carrier) hgd_fn).mp hgd
  constructor
  · apply fun_ext hSne hd (comp_isFunctionOf hTne hSne hgd_fn hd)
    intro t ht
    rw [FUNCT_1.th13 hgd_fn.1.1.2 hd.1.1.2 ((fun_dom_eq hgd_fn hTne) ▸ ht),
      FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht)]
    have hdt := fun_apply_mem hd hSne ht
    have hgdt := fun_apply_mem hg hTne hdt
    have h1 := hgd' t ht
    rw [FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht), FUNCT_1.th18 ht] at h1
    have h2 := hdg' (FUNCT_1.apply d t) hdt
    rw [FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hdt), FUNCT_1.th18 hdt] at h2
    exact hPS.2.2 _ _ hdt (fun_apply_mem hd hSne hgdt) (hdm t _ ht hgdt h1) h2
  · apply fun_ext hTne hg (comp_isFunctionOf hSne hTne hdg_fn hg)
    intro s hs
    rw [FUNCT_1.th13 hdg_fn.1.1.2 hg.1.1.2 ((fun_dom_eq hdg_fn hSne) ▸ hs),
      FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs)]
    have hgs := fun_apply_mem hg hTne hs
    have hdgs := fun_apply_mem hd hSne hgs
    have h1 := hdg' s hs
    rw [FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs), FUNCT_1.th18 hs] at h1
    have h2 := hgd' (FUNCT_1.apply g s) hgs
    rw [FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ hgs), FUNCT_1.th18 hgs] at h2
    exact hPT.2.2 _ _ hgs (fun_apply_mem hg hTne hdgs) h2 (hgm _ s hdgs hs h1)

/-- Mizar `WAYBEL_1:21` (`Th21`): `g = g*d*g → g*d` is idempotent (Mizar composition `d;g`). -/
theorem th21 {g d : TarskiSet.{u}}
    (h : g = RELAT_1.comp (RELAT_1.comp g d) g) :
    QUANTAL1.isIdempotent (RELAT_1.comp d g) := by
  unfold QUANTAL1.isIdempotent
  have hassoc1 : RELAT_1.comp (RELAT_1.comp d g) (RELAT_1.comp d g) =
      RELAT_1.comp d (RELAT_1.comp g (RELAT_1.comp d g)) := by
    rw [RELAT_1.th36]
  have hassoc2 : RELAT_1.comp g (RELAT_1.comp d g) = RELAT_1.comp (RELAT_1.comp g d) g :=
    RELAT_1.th36.symm
  rw [hassoc1, hassoc2, ← h]

/-- Mizar `WAYBEL_1:22` (`Th22`): for a Galois connection with `g` onto, `d.t` is minimum of `g"{t}`. -/
theorem th22 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d))
    (honto : FUNCT_2.isOnto g T.carrier)
    {t : TarskiSet.{u}} (ht : t ∈ T.carrier) :
    isMinimumOf S (FUNCT_1.apply d t) (RELAT_1.invimage g (TARSKI.singleton t)) := by
  obtain ⟨hgm, _, hiff⟩ := (th8 hg hd).mp hgal
  have hdomg := fun_dom_eq hg hTne
  have hdtm := fun_apply_mem hd hSne ht
  obtain ⟨s0, hs0dom, hgs0⟩ := (FUNCT_1.def3 hg.1.1.2).mp (honto.symm ▸ ht)
  have hs0 : s0 ∈ S.carrier := hdomg ▸ hs0dom
  have hdt_le_s0 : ORDERS_2.le S (FUNCT_1.apply d t) s0 :=
    (hiff t s0 ht hs0).mp (hgs0 ▸ hPT.1 t ht)
  have hgdt_le_t : ORDERS_2.le T (FUNCT_1.apply g (FUNCT_1.apply d t)) t := by
    have h1 := hgm _ s0 hdtm hs0 hdt_le_s0; rwa [← hgs0] at h1
  have ht_le_gdt : ORDERS_2.le T t (FUNCT_1.apply g (FUNCT_1.apply d t)) :=
    (hiff t _ ht hdtm).mpr (hPS.1 _ hdtm)
  have hgdt_eq : FUNCT_1.apply g (FUNCT_1.apply d t) = t :=
    hPT.2.2 _ t (fun_apply_mem hg hTne hdtm) ht hgdt_le_t ht_le_gdt
  have hdt_in : FUNCT_1.apply d t ∈ RELAT_1.invimage g (TARSKI.singleton t) :=
    (RELAT_1.def14 g _ _).mpr ⟨t, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hdtm, hgdt_eq.symm⟩,
      (TARSKI.def1 t t).mpr rfl⟩
  have hres := (YELLOW_0.th31 hPS.2.2 hdtm (RELAT_1.invimage g (TARSKI.singleton t))).mpr
    ⟨fun s hs hsI => by
      obtain ⟨y, hps, hyt⟩ := (RELAT_1.def14 g _ s).mp hsI
      have hyeq : y = FUNCT_1.apply g s := ((FUNCT_1.th1 hg.1.1.2).mp hps).2
      have hgs : FUNCT_1.apply g s = t := hyeq ▸ ((TARSKI.def1 t y).mp hyt)
      exact (hiff t s ht hs).mp (hgs ▸ hPT.1 t ht),
     fun b _ hlb => hlb _ hdtm hdt_in⟩
  exact ⟨hres.2, hres.1, hres.1 ▸ hdt_in⟩

/-- Mizar `WAYBEL_1:23` (`Th23`): if `d.t` is minimum of `g"{t}` for all `t`, then `g*d = id T`. -/
theorem th23 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hmin : ∀ t, t ∈ T.carrier →
      isMinimumOf S (FUNCT_1.apply d t) (RELAT_1.invimage g (TARSKI.singleton t))) :
    RELAT_1.comp d g = RELAT_1.id T.carrier := by
  have hdomd := fun_dom_eq hd hSne
  apply fun_ext hTne (comp_isFunctionOf hSne hTne hd hg) (id_isFunctionOf T.carrier)
  intro t ht
  rw [FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht), FUNCT_1.th18 ht]
  obtain ⟨_, heq, hmem⟩ := hmin t ht
  rw [← heq] at hmem
  obtain ⟨y, hpy, hyt⟩ := (RELAT_1.def14 g _ _).mp hmem
  have hyeq : y = FUNCT_1.apply g (FUNCT_1.apply d t) := ((FUNCT_1.th1 hg.1.1.2).mp hpy).2
  exact hyeq ▸ (TARSKI.def1 t y).mp hyt

/-- Mizar `WAYBEL_1:24`: in a Galois connection, `g` is onto iff `d` is one-to-one. -/
theorem th24 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d)) :
    FUNCT_2.isOnto g T.carrier ↔ FUNCT_1.isOneToOne d := by
  have hdomd := fun_dom_eq hd hSne
  have hdomg := fun_dom_eq hg hTne
  constructor
  · intro honto
    have hcomp := th23 hSne hTne hg hd (fun t ht => th22 hSne hTne hPS hPT hg hd hgal honto ht)
    refine (def1 hSne hd).mpr fun t1 t2 ht1 ht2 heq => ?_
    have h1 := FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht1)
    have h2 := FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht2)
    rw [hcomp, FUNCT_1.th18 ht1] at h1
    rw [hcomp, FUNCT_1.th18 ht2] at h2
    rw [h1, h2, heq]
  · intro h11
    obtain ⟨hgm, hdm, _⟩ := (th8 hg hd).mp hgal
    have ⟨hdg, hgd⟩ := th18 hSne hTne hPS hPT hg hd hgal
    have ⟨hd_tri, _⟩ := th20 hSne hTne hPS hPT hg hd hgm hdm hdg hgd
    apply TARSKI.extensionality
    intro t
    constructor
    · exact fun_rng_sub hg t
    · intro ht
      have hdt := fun_apply_mem hd hSne ht
      have hgdt := fun_apply_mem hg hTne hdt
      have heq_d : FUNCT_1.apply d t = FUNCT_1.apply d (FUNCT_1.apply g (FUNCT_1.apply d t)) := by
        have hcomp := FUNCT_1.th13 (comp_isFunctionOf hSne hTne hd hg).1.1.2 hd.1.1.2
          ((fun_dom_eq (comp_isFunctionOf hSne hTne hd hg) hTne) ▸ ht)
        rw [← hd_tri, FUNCT_1.th13 hd.1.1.2 hg.1.1.2 (hdomd ▸ ht)] at hcomp
        exact hcomp
      have hteq : t = FUNCT_1.apply g (FUNCT_1.apply d t) :=
        (def1 hSne hd).mp h11 t _ ht hgdt heq_d
      exact (FUNCT_1.def3 hg.1.1.2).mpr ⟨FUNCT_1.apply d t, hdomg ▸ hdt, hteq⟩

/-- Mizar `WAYBEL_1:25` (`Th25`): for a Galois connection with `d` onto, `g.s` is maximum of `d"{s}`. -/
theorem th25 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d))
    (honto : FUNCT_2.isOnto d S.carrier)
    {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    isMaximumOf T (FUNCT_1.apply g s) (RELAT_1.invimage d (TARSKI.singleton s)) := by
  obtain ⟨_, hdm, hiff⟩ := (th8 hg hd).mp hgal
  have hdomd := fun_dom_eq hd hSne
  have hgsm := fun_apply_mem hg hTne hs
  obtain ⟨t0, ht0dom, hdt0⟩ := (FUNCT_1.def3 hd.1.1.2).mp (honto.symm ▸ hs)
  have ht0 : t0 ∈ T.carrier := hdomd ▸ ht0dom
  have ht0_le_gs : ORDERS_2.le T t0 (FUNCT_1.apply g s) :=
    (hiff t0 s ht0 hs).mpr (hdt0 ▸ hPS.1 s hs)
  have hs_le_dgs : ORDERS_2.le S s (FUNCT_1.apply d (FUNCT_1.apply g s)) := by
    have h1 := hdm t0 _ ht0 hgsm ht0_le_gs; rwa [← hdt0] at h1
  have hdgs_le_s : ORDERS_2.le S (FUNCT_1.apply d (FUNCT_1.apply g s)) s :=
    (hiff _ s hgsm hs).mp (hPT.1 _ hgsm)
  have hdgs_eq : FUNCT_1.apply d (FUNCT_1.apply g s) = s :=
    hPS.2.2 _ s (fun_apply_mem hd hSne hgsm) hs hdgs_le_s hs_le_dgs
  have hgs_in : FUNCT_1.apply g s ∈ RELAT_1.invimage d (TARSKI.singleton s) :=
    (RELAT_1.def14 d _ _).mpr ⟨s, (FUNCT_1.th1 hd.1.1.2).mpr ⟨hdomd ▸ hgsm, hdgs_eq.symm⟩,
      (TARSKI.def1 s s).mpr rfl⟩
  have hres := (YELLOW_0.th30 hPT.2.2 hgsm (RELAT_1.invimage d (TARSKI.singleton s))).mpr
    ⟨fun t ht htI => by
      obtain ⟨y, hpt, hys⟩ := (RELAT_1.def14 d _ t).mp htI
      have hyeq : y = FUNCT_1.apply d t := ((FUNCT_1.th1 hd.1.1.2).mp hpt).2
      have hdt : FUNCT_1.apply d t = s := hyeq ▸ ((TARSKI.def1 s y).mp hys)
      exact (hiff t s ht hs).mpr (hdt ▸ hPS.1 s hs),
     fun b _ hub => hub _ hgsm hgs_in⟩
  exact ⟨hres.2, hres.1, hres.1 ▸ hgs_in⟩

/-- Mizar `WAYBEL_1:26` (`Th26`): if `g.s` is maximum of `d"{s}` for all `s`, then `d*g = id S`. -/
theorem th26 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hmax : ∀ s, s ∈ S.carrier →
      isMaximumOf T (FUNCT_1.apply g s) (RELAT_1.invimage d (TARSKI.singleton s))) :
    RELAT_1.comp g d = RELAT_1.id S.carrier := by
  have hdomg := fun_dom_eq hg hTne
  apply fun_ext hSne (comp_isFunctionOf hTne hSne hg hd) (id_isFunctionOf S.carrier)
  intro s hs
  rw [FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs), FUNCT_1.th18 hs]
  obtain ⟨_, heq, hmem⟩ := hmax s hs
  rw [← heq] at hmem
  obtain ⟨y, hpy, hys⟩ := (RELAT_1.def14 d _ _).mp hmem
  have hyeq : y = FUNCT_1.apply d (FUNCT_1.apply g s) := ((FUNCT_1.th1 hd.1.1.2).mp hpy).2
  exact hyeq ▸ (TARSKI.def1 s y).mp hys

/-- Mizar `WAYBEL_1:27`: in a Galois connection, `g` is one-to-one iff `d` is onto. -/
theorem th27 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgal : isGalois S T (TARSKI.pair g d)) :
    FUNCT_1.isOneToOne g ↔ FUNCT_2.isOnto d S.carrier := by
  have hdomd := fun_dom_eq hd hSne
  have hdomg := fun_dom_eq hg hTne
  constructor
  · intro h11
    obtain ⟨hgm, hdm, _⟩ := (th8 hg hd).mp hgal
    have ⟨hdg, hgd⟩ := th18 hSne hTne hPS hPT hg hd hgal
    have ⟨_, hg_tri⟩ := th20 hSne hTne hPS hPT hg hd hgm hdm hdg hgd
    apply TARSKI.extensionality
    intro s
    constructor
    · exact fun_rng_sub hd s
    · intro hs
      have hgs := fun_apply_mem hg hTne hs
      have hdgs := fun_apply_mem hd hSne hgs
      have heq_g : FUNCT_1.apply g s = FUNCT_1.apply g (FUNCT_1.apply d (FUNCT_1.apply g s)) := by
        have hcomp := FUNCT_1.th13 (comp_isFunctionOf hTne hSne hg hd).1.1.2 hg.1.1.2
          ((fun_dom_eq (comp_isFunctionOf hTne hSne hg hd) hSne) ▸ hs)
        rw [← hg_tri, FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs)] at hcomp
        exact hcomp
      have hseq : s = FUNCT_1.apply d (FUNCT_1.apply g s) :=
        (def1 hTne hg).mp h11 s _ hs hdgs heq_g
      exact (FUNCT_1.def3 hd.1.1.2).mpr ⟨FUNCT_1.apply g s, hdomd ▸ hgs, hseq⟩
  · intro honto
    have hcomp := th26 hSne hTne hg hd (fun s hs => th25 hSne hTne hPS hPT hg hd hgal honto hs)
    refine (def1 hTne hg).mpr fun s1 s2 hs1 hs2 heq => ?_
    have h1 := FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs1)
    have h2 := FUNCT_1.th13 hg.1.1.2 hd.1.1.2 (hdomg ▸ hs2)
    rw [hcomp, FUNCT_1.th18 hs1] at h1
    rw [hcomp, FUNCT_1.th18 hs2] at h2
    rw [h1, h2, heq]

/-! ## Projections, Closure and Kernel Operators -/

/-- Mizar `WAYBEL_1:def 13` (`Def13`): `p is projection`. -/
def isProjection (L : RelStr.{u}) (p : TarskiSet.{u}) : Prop :=
  QUANTAL1.isIdempotent p ∧ ORDERS_3.isMonotone L L p

theorem id_isProjection (L : RelStr.{u}) : isProjection L (RELAT_1.id L.carrier) :=
  ⟨YELLOW_2.th21 L, YELLOW_2.th11 L⟩

/-- Mizar `WAYBEL_1:def 14` (`Def14`): `c is closure`. -/
def isClosure (L : RelStr.{u}) (c : TarskiSet.{u}) : Prop :=
  isProjection L c ∧ YELLOW_2.funcLe L.carrier L (RELAT_1.id L.carrier) c

/-- Mizar `WAYBEL_1:Lm1`: `f <= f` when target is reflexive. -/
theorem lm1 {L1 L2 : RelStr.{u}} (hL2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hr : ORDERS_2.isReflexive L2) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier) :
    YELLOW_2.funcLe L1.carrier L2 f f :=
  (YELLOW_2.th9 hL2ne hf hf).mpr fun _ hx => hr _ (fun_apply_mem hf hL2ne hx)

theorem id_isClosure {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) : isClosure L (RELAT_1.id L.carrier) :=
  ⟨id_isProjection L, lm1 hLne hr (id_isFunctionOf L.carrier)⟩

/-- Mizar `WAYBEL_1:def 15` (`Def15`): `k is kernel`. -/
def isKernel (L : RelStr.{u}) (k : TarskiSet.{u}) : Prop :=
  isProjection L k ∧ YELLOW_2.funcLe L.carrier L k (RELAT_1.id L.carrier)

theorem id_isKernel {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) : isKernel L (RELAT_1.id L.carrier) :=
  ⟨id_isProjection L, lm1 hLne hr (id_isFunctionOf L.carrier)⟩

/-- Mizar `WAYBEL_1:Lm2`: idempotent self-map fixes its range. -/
theorem lm2 {L : STRUCT_0.OneSorted.{u}} (hLne : ¬ STRUCT_0.isEmpty L)
    {p x : TarskiSet.{u}} (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier)
    (hid : QUANTAL1.isIdempotent p) (hx : x ∈ RELAT_1.rng p) :
    FUNCT_1.apply p x = x := by
  have hmem : x ∈ AXIOMS.sep L.carrier (fun z => z = FUNCT_1.apply p z) :=
    (YELLOW_2.th19 hLne hp hid) ▸ hx
  exact ((AXIOMS.sep_iff _ _ _).mp hmem).2.symm

/-- Mizar `WAYBEL_1:28` (`Th28`): infimum of closed elements is fixed by a closure operator. -/
theorem th28 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {c X : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : isClosure L c) (hex : YELLOW_0.exInfOf X L) (hX : X ⊆ RELAT_1.rng c) :
    YELLOW_0.inf X L = FUNCT_1.apply c (YELLOW_0.inf X L) := by
  have hm := inf_mem hex
  have hcm := fun_apply_mem hc hLne hm
  have hi := (YELLOW_0.th31 hP.2.2 hm X).mp ⟨rfl, hex⟩
  have hle1 : ORDERS_2.le L (YELLOW_0.inf X L) (FUNCT_1.apply c (YELLOW_0.inf X L)) := by
    have h := (YELLOW_2.th9 hLne (id_isFunctionOf L.carrier) hc).mp hclo.2 _ hm
    rwa [FUNCT_1.th18 hm] at h
  have hle2 : ORDERS_2.le L (FUNCT_1.apply c (YELLOW_0.inf X L)) (YELLOW_0.inf X L) := by
    apply hi.2 _ hcm
    intro x hx hxX
    rw [← lm2 hLne hc hclo.1.1 (hX x hxX)]
    exact hclo.1.2 _ x hm hx (hi.1 x hx hxX)
  exact hP.2.2 _ _ hm hcm hle1 hle2

/-- Mizar `WAYBEL_1:29` (`Th29`): supremum of open elements is fixed by a kernel operator. -/
theorem th29 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {k X : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : isKernel L k) (hex : YELLOW_0.exSupOf X L) (hX : X ⊆ RELAT_1.rng k) :
    YELLOW_0.sup X L = FUNCT_1.apply k (YELLOW_0.sup X L) := by
  have hm := sup_mem hex
  have hkm := fun_apply_mem hk hLne hm
  have hs := (YELLOW_0.th30 hP.2.2 hm X).mp ⟨rfl, hex⟩
  have hle1 : ORDERS_2.le L (FUNCT_1.apply k (YELLOW_0.sup X L)) (YELLOW_0.sup X L) := by
    have h := (YELLOW_2.th9 hLne hk (id_isFunctionOf L.carrier)).mp hker.2 _ hm
    rwa [FUNCT_1.th18 hm] at h
  have hle2 : ORDERS_2.le L (YELLOW_0.sup X L) (FUNCT_1.apply k (YELLOW_0.sup X L)) := by
    apply hs.2 _ hkm
    intro x hx hxX
    rw [← lm2 hLne hk hker.1.1 (hX x hxX)]
    exact hker.1.2 x _ hx hm (hs.1 x hx hxX)
  exact hP.2.2 _ _ hm hkm hle2 hle1

/-- Mizar `WAYBEL_1:def 16`: `corestr g = (Image g).carrier |` g`. -/
noncomputable def corestr (L2 : RelStr.{u}) (g : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrictRng (YELLOW_2.Image L2 g).carrier g

/-- Mizar `WAYBEL_1:30` (`Th30`): `corestr g = g`. -/
theorem th30 {L2 : RelStr.{u}} {g : TarskiSet.{u}} (hrel : RELAT_1.isRelation g) :
    corestr L2 g = g := by
  unfold corestr YELLOW_2.Image
  apply TARSKI.extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := RELAT_1.restrictRng_isRelation _ _ p hp
    exact ((RELAT_1.def12 (RELAT_1.rng g) g x y).mp hp).2
  · intro hp
    obtain ⟨x, y, rfl⟩ := hrel p hp
    exact (RELAT_1.def12 (RELAT_1.rng g) g x y).mpr ⟨(RELAT_1.rng_iff g y).mpr ⟨x, hp⟩, hp⟩

theorem corestr_isFunctionOf {L1 L2 : RelStr.{u}}
    (hL1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (hL2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g L1.carrier L2.carrier) :
    FUNCT_2.isFunctionOf (corestr L2 g) L1.carrier (YELLOW_2.Image L2 g).carrier := by
  rw [th30 hg.1.1.1]
  have hrf : RELSET_1.isRelationOf g L1.carrier (RELAT_1.rng g) := fun p hp => by
    obtain ⟨x, y, rfl⟩ := hg.1.1.1 p hp
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hg.1.2 _ hp)).1, (RELAT_1.rng_iff g y).mpr ⟨x, hp⟩⟩
  have hImne := YELLOW_2.Image_nonempty hL1ne hL2ne hg
  exact ⟨⟨hg.1.1, hrf⟩, (FUNCT_2.def1 g L1.carrier _).mpr
    ⟨fun _ => fun_dom_eq hg hL2ne, fun he => (hImne he).elim⟩⟩

/-- Mizar `WAYBEL_1:Lm3`: `corestr g` is onto `Image g`. -/
theorem lm3 {L2 : RelStr.{u}} {g : TarskiSet.{u}} (hrel : RELAT_1.isRelation g) :
    FUNCT_2.isOnto (corestr L2 g) (YELLOW_2.Image L2 g).carrier := by
  unfold FUNCT_2.isOnto; rw [th30 hrel]; rfl

/-- Mizar `WAYBEL_1:31` (`Th31`): `corestr g` is monotone when `g` is monotone. -/
theorem th31 {L1 L2 : RelStr.{u}} (hL2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g L1.carrier L2.carrier)
    (hgm : ORDERS_3.isMonotone L1 L2 g) :
    ORDERS_3.isMonotone L1 (YELLOW_2.Image L2 g) (corestr L2 g) := by
  rw [th30 hg.1.1.1]
  have hdomg := fun_dom_eq hg hL2ne
  intro x y hx hy hxy
  exact YELLOW_0.th60 (subrelstr_isFull _ _) (hgm x y hx hy hxy)
    ((FUNCT_1.def3 hg.1.1.2).mpr ⟨x, hdomg ▸ hx, rfl⟩)
    ((FUNCT_1.def3 hg.1.1.2).mpr ⟨y, hdomg ▸ hy, rfl⟩)

/-- Mizar `WAYBEL_1:def 17`: `inclusion g = id (Image g)`. -/
noncomputable def inclusion (L2 : RelStr.{u}) (g : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.id (YELLOW_2.Image L2 g).carrier

theorem inclusion_isFunctionOf {L1 L2 : RelStr.{u}}
    (hL2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g L1.carrier L2.carrier) :
    FUNCT_2.isFunctionOf (inclusion L2 g) (YELLOW_2.Image L2 g).carrier L2.carrier := by
  have hfn := FUNCT_1.id_isFunction (RELAT_1.rng g)
  have hrf : RELSET_1.isRelationOf (inclusion L2 g) (RELAT_1.rng g) L2.carrier := fun p hp => by
    obtain ⟨x, y, rfl⟩ := hfn.1 p hp
    have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
    exact ZFMISC_1.th87.mpr ⟨hx, fun_rng_sub hg y (hxy ▸ hx)⟩
  exact ⟨⟨hfn, hrf⟩, (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => RELAT_1.th45.1, fun he => (hL2ne he).elim⟩⟩

/-- Mizar `WAYBEL_1:Lm4`: `inclusion g` is monotone (and one-to-one). -/
theorem lm4 {L1 L2 : RelStr.{u}} {g : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g L1.carrier L2.carrier) :
    FUNCT_1.isOneToOne (inclusion L2 g) ∧
      ORDERS_3.isMonotone (YELLOW_2.Image L2 g) L2 (inclusion L2 g) := by
  refine ⟨FUNCT_1.id_isOneToOne _, fun x y hx hy hxy => ?_⟩
  unfold inclusion
  rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  exact YELLOW_0.th59 (subrelstr_isSubRelStr (fun_rng_sub hg)) hxy

/-- Mizar `WAYBEL_1:32` (`Th32`): `(inclusion f) * (corestr f) = f`. -/
theorem th32 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) :
    RELAT_1.comp (corestr L f) (inclusion L f) = f := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hf
  have hdomf := fun_dom_eq hf hLne
  apply fun_ext hLne (comp_isFunctionOf hImne hLne (corestr_isFunctionOf hLne hLne hf) (inclusion_isFunctionOf hLne hf)) hf
  intro x hx
  have hdomc : RELAT_1.dom (corestr L f) = L.carrier := by rw [th30 hf.1.1.1]; exact hdomf
  rw [FUNCT_1.th13 (corestr_isFunctionOf hLne hLne hf).1.1.2 (inclusion_isFunctionOf hLne hf).1.1.2 (hdomc ▸ hx)]
  rw [th30 hf.1.1.1]
  have hfx : FUNCT_1.apply f x ∈ (YELLOW_2.Image L f).carrier :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hdomf ▸ hx, rfl⟩
  exact FUNCT_1.th18 hfx

/-- Mizar `WAYBEL_1:33` (`Th33`): for idempotent `f`, `(corestr f) * (inclusion f) = id (Image f)`. -/
theorem th33 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hid : QUANTAL1.isIdempotent f) :
    RELAT_1.comp (inclusion L f) (corestr L f) = RELAT_1.id (YELLOW_2.Image L f).carrier := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hf
  have hinc := inclusion_isFunctionOf hLne hf
  have hcor := corestr_isFunctionOf hLne hLne hf
  apply fun_ext hImne (comp_isFunctionOf hLne hImne hinc hcor) (id_isFunctionOf (YELLOW_2.Image L f).carrier)
  intro x hx
  rw [FUNCT_1.th13 hinc.1.1.2 hcor.1.1.2 ((fun_dom_eq hinc hLne) ▸ hx),
    th30 hf.1.1.1]
  unfold inclusion
  rw [FUNCT_1.th18 hx]
  exact lm2 hLne hf hid hx

/-- Mizar `WAYBEL_1:34`: every projection factors as `i * q` with `q * i = id T`. -/
theorem th34 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) (hpr : isProjection L f) :
    ∃ T : RelStr.{u}, ¬ STRUCT_0.isEmpty T.toOneSorted ∧ ORDERS_2.isPoset T ∧
      ∃ q i, FUNCT_2.isFunctionOf q L.carrier T.carrier ∧
        FUNCT_2.isFunctionOf i T.carrier L.carrier ∧
        ORDERS_3.isMonotone L T q ∧ FUNCT_2.isOnto q T.carrier ∧
        ORDERS_3.isMonotone T L i ∧ FUNCT_1.isOneToOne i ∧
        f = RELAT_1.comp q i ∧ RELAT_1.id T.carrier = RELAT_1.comp i q := by
  let T := YELLOW_2.Image L f
  exact ⟨T, YELLOW_2.Image_nonempty hLne hLne hf,
    full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hf)) rfl,
    corestr L f, inclusion L f,
    corestr_isFunctionOf hLne hLne hf, inclusion_isFunctionOf hLne hf,
    th31 hLne hf hpr.2, lm3 hf.1.1.1, (lm4 hf).2, (lm4 hf).1,
    (th32 hLne hf).symm, (th33 hLne hf hpr.1).symm⟩

/-- Mizar `WAYBEL_1:35`: converse factorization gives a projection. -/
theorem th35 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {f : TarskiSet.{u}} (_hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hfac : ∃ T : RelStr.{u}, ¬ STRUCT_0.isEmpty T.toOneSorted ∧
      ∃ q i, FUNCT_2.isFunctionOf q L.carrier T.carrier ∧
        FUNCT_2.isFunctionOf i T.carrier L.carrier ∧
        ORDERS_3.isMonotone L T q ∧ ORDERS_3.isMonotone T L i ∧
        f = RELAT_1.comp q i ∧ RELAT_1.id T.carrier = RELAT_1.comp i q) :
    isProjection L f := by
  obtain ⟨T, hTne, q, i, hq, hi, hqm, him, rfl, hid⟩ := hfac
  refine ⟨?_, YELLOW_2.th12 hTne hq hi hqm him⟩
  unfold QUANTAL1.isIdempotent
  have hassoc : RELAT_1.comp (RELAT_1.comp q i) (RELAT_1.comp q i) =
      RELAT_1.comp q (RELAT_1.comp (RELAT_1.comp i q) i) := by
    calc RELAT_1.comp (RELAT_1.comp q i) (RELAT_1.comp q i)
        = RELAT_1.comp q (RELAT_1.comp i (RELAT_1.comp q i)) := RELAT_1.th36
      _ = RELAT_1.comp q (RELAT_1.comp (RELAT_1.comp i q) i) := by rw [RELAT_1.th36]
  rw [hassoc, ← hid]
  have h1 : RELAT_1.comp (RELAT_1.id T.carrier) i = i := by
    apply fun_ext hLne (comp_isFunctionOf hTne hLne (id_isFunctionOf T.carrier) hi) hi
    intro t ht
    rw [FUNCT_1.th13 (id_isFunctionOf T.carrier).1.1.2 hi.1.1.2 ((RELAT_1.th45.1) ▸ ht),
      FUNCT_1.th18 ht]
  rw [h1]

/-- Mizar `WAYBEL_1:36` (`Th36`): if `f` is a closure, `[inclusion f, corestr f]` is Galois. -/
theorem th36 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) (hclo : isClosure L f) :
    isGalois (YELLOW_2.Image L f) L (TARSKI.pair (inclusion L f) (corestr L f)) := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hf
  have hImP := full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hf)) rfl
  refine th19 hImne hLne hImP hP (inclusion_isFunctionOf hLne hf) (corestr_isFunctionOf hLne hLne hf)
    (lm4 hf).2 (th31 hLne hf hclo.1.2) ?_ ?_
  · rw [th33 hLne hf hclo.1.1]
    exact lm1 hImne hImP.1 (id_isFunctionOf (YELLOW_2.Image L f).carrier)
  · rw [th32 hLne hf]; exact hclo.2

/-- Mizar `WAYBEL_1:37`: every closure is `g * d` for a Galois connection `[g, d]`. -/
theorem th37 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) (hclo : isClosure L f) :
    ∃ S : RelStr.{u}, ¬ STRUCT_0.isEmpty S.toOneSorted ∧ ORDERS_2.isPoset S ∧
      ∃ g d, FUNCT_2.isFunctionOf g S.carrier L.carrier ∧
        FUNCT_2.isFunctionOf d L.carrier S.carrier ∧
        isGalois S L (TARSKI.pair g d) ∧ f = RELAT_1.comp d g :=
  ⟨YELLOW_2.Image L f, YELLOW_2.Image_nonempty hLne hLne hf,
    full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hf)) rfl,
    inclusion L f, corestr L f, inclusion_isFunctionOf hLne hf, corestr_isFunctionOf hLne hLne hf,
    th36 hLne hP hf hclo, (th32 hLne hf).symm⟩

/-- Mizar `WAYBEL_1:38` (`Th38`): `g * d` from a Galois connection is a closure. -/
theorem th38 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hPL : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hfm : ORDERS_3.isMonotone L L f)
    (hfac : ∃ S : RelStr.{u}, ¬ STRUCT_0.isEmpty S.toOneSorted ∧ ORDERS_2.isPoset S ∧
      ∃ g d, FUNCT_2.isFunctionOf g S.carrier L.carrier ∧
        FUNCT_2.isFunctionOf d L.carrier S.carrier ∧
        isGalois S L (TARSKI.pair g d) ∧ f = RELAT_1.comp d g) :
    isClosure L f := by
  obtain ⟨S, hSne, hPS, g, d, hg, hd, hgal, rfl⟩ := hfac
  obtain ⟨hgm, hdm, _⟩ := (th8 hg hd).mp hgal
  have ⟨hdg, hgd⟩ := th18 hSne hLne hPS hPL hg hd hgal
  have ⟨_, hg_tri⟩ := th20 hSne hLne hPS hPL hg hd hgm hdm hdg hgd
  exact ⟨⟨th21 hg_tri, hfm⟩, hgd⟩

/-- Mizar `WAYBEL_1:39` (`Th39`): if `f` is a kernel, `[corestr f, inclusion f]` is Galois. -/
theorem th39 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) (hker : isKernel L f) :
    isGalois L (YELLOW_2.Image L f) (TARSKI.pair (corestr L f) (inclusion L f)) := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hf
  have hImP := full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hf)) rfl
  refine th19 hLne hImne hP hImP (corestr_isFunctionOf hLne hLne hf) (inclusion_isFunctionOf hLne hf)
    (th31 hLne hf hker.1.2) (lm4 hf).2 ?_ ?_
  · rw [th32 hLne hf]; exact hker.2
  · rw [th33 hLne hf hker.1.1]
    exact lm1 hImne hImP.1 (id_isFunctionOf (YELLOW_2.Image L f).carrier)

/-- Mizar `WAYBEL_1:40`: every kernel is `d * g` for a Galois connection `[g, d]`. -/
theorem th40 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier) (hker : isKernel L f) :
    ∃ T : RelStr.{u}, ¬ STRUCT_0.isEmpty T.toOneSorted ∧ ORDERS_2.isPoset T ∧
      ∃ g d, FUNCT_2.isFunctionOf g L.carrier T.carrier ∧
        FUNCT_2.isFunctionOf d T.carrier L.carrier ∧
        isGalois L T (TARSKI.pair g d) ∧ f = RELAT_1.comp g d :=
  ⟨YELLOW_2.Image L f, YELLOW_2.Image_nonempty hLne hLne hf,
    full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hf)) rfl,
    corestr L f, inclusion L f, corestr_isFunctionOf hLne hLne hf, inclusion_isFunctionOf hLne hf,
    th39 hLne hP hf hker, (th32 hLne hf).symm⟩

/-- Mizar `WAYBEL_1:41`: `d * g` from a Galois connection is a kernel. -/
theorem th41 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hPL : ORDERS_2.isPoset L) {f : TarskiSet.{u}}
    (hfm : ORDERS_3.isMonotone L L f)
    (hfac : ∃ T : RelStr.{u}, ¬ STRUCT_0.isEmpty T.toOneSorted ∧ ORDERS_2.isPoset T ∧
      ∃ g d, FUNCT_2.isFunctionOf g L.carrier T.carrier ∧
        FUNCT_2.isFunctionOf d T.carrier L.carrier ∧
        isGalois L T (TARSKI.pair g d) ∧ f = RELAT_1.comp g d) :
    isKernel L f := by
  obtain ⟨T, hTne, hPT, g, d, hg, hd, hgal, rfl⟩ := hfac
  obtain ⟨hgm, hdm, _⟩ := (th8 hg hd).mp hgal
  have ⟨hdg, hgd⟩ := th18 hLne hTne hPL hPT hg hd hgal
  have ⟨hd_tri, _⟩ := th20 hLne hTne hPL hPT hg hd hgm hdm hdg hgd
  exact ⟨⟨th21 hd_tri, hfm⟩, hdg⟩

/-- Mizar `WAYBEL_1:42` (`Th42`): range of a projection is `Lc ∩ Lk`. -/
theorem th42 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p) :
    RELAT_1.rng p =
      AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c)) ∩
      AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k) := by
  rw [YELLOW_2.th19 hLne hp hpr.1]
  apply TARSKI.extensionality
  intro x
  constructor
  · intro hx
    obtain ⟨hxL, hxeq⟩ := (AXIOMS.sep_iff _ _ _).mp hx
    exact (XBOOLE_0.def4 _ _ x).mpr
      ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hxL, hxeq ▸ hP.1 x hxL⟩,
       (AXIOMS.sep_iff _ _ _).mpr ⟨hxL, hxeq ▸ hP.1 x hxL⟩⟩
  · intro hx
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    obtain ⟨hxL, hle1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, hle2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨hxL, hP.2.2 x _ hxL (fun_apply_mem hp hLne hxL) hle1 hle2⟩

/-- Mizar `WAYBEL_1:43` (`Th43`): `Lc` and `Lk` are non-empty subsets of `L`. -/
theorem th43 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p) :
    let Lc := AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))
    let Lk := AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)
    (Lc ⊆ L.carrier ∧ Lc ≠ (∅ : TarskiSet.{u})) ∧ (Lk ⊆ L.carrier ∧ Lk ≠ (∅ : TarskiSet.{u})) := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hp
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hImne
  change y ∈ RELAT_1.rng p at hy
  rw [th42 hLne hP hp hpr] at hy
  obtain ⟨hyc, hyk⟩ := (XBOOLE_0.def4 _ _ y).mp hy
  refine ⟨⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, fun hemp => by rw [hemp] at hyc; exact not_mem_empty y hyc⟩,
          ⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, fun hemp => by rw [hemp] at hyk; exact not_mem_empty y hyk⟩⟩

/-- Mizar `WAYBEL_1:44` (`Th44`): `rng (p | Lc) = rng p` and `rng (p | Lk) = rng p`. -/
theorem th44 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p) :
    let Lc := AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))
    let Lk := AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)
    RELAT_1.rng (RELAT_1.restrict p Lc) = RELAT_1.rng p ∧
      RELAT_1.rng (RELAT_1.restrict p Lk) = RELAT_1.rng p := by
  have hdomp := fun_dom_eq hp hLne
  have h42 := th42 hLne hP hp hpr
  constructor <;> (
    apply TARSKI.extensionality
    intro y
    constructor
    · intro hy; exact RELAT_1.th70 y hy
    · intro hy
      have hy' := h42 ▸ hy
      have hyL : y ∈ L.carrier := fun_rng_sub hp y hy
      have hpy : FUNCT_1.apply p y = y := lm2 hLne hp hpr.1 hy
      have hpair : TARSKI.pair y y ∈ p := (FUNCT_1.th1 hp.1.1.2).mpr ⟨hdomp ▸ hyL, hpy.symm⟩
      first
      | exact (RELAT_1.rng_iff _ y).mpr ⟨y, (RELAT_1.def11 p _ y y).mpr ⟨((XBOOLE_0.def4 _ _ y).mp hy').1, hpair⟩⟩
      | exact (RELAT_1.rng_iff _ y).mpr ⟨y, (RELAT_1.def11 p _ y y).mpr ⟨((XBOOLE_0.def4 _ _ y).mp hy').2, hpair⟩⟩)

/-- Mizar `WAYBEL_1:45` (`Th45`): `p | Lc` is a self-map on `subrelstr Lc`. -/
theorem th45 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lc : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLc : Lc = AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict p Lc)
      (YELLOW_0.subrelstr L Lc).carrier (YELLOW_0.subrelstr L Lc).carrier := by
  have hLcsub : Lc ⊆ L.carrier := by rw [hLc]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hLcne : Lc ≠ (∅ : TarskiSet.{u}) := by rw [hLc]; exact (th43 hLne hP hp hpr).1.2
  have hdomp := fun_dom_eq hp hLne
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict p Lc) := FUNCT_1.restrict_isFunction hp.1.1
  have hdom : RELAT_1.dom (RELAT_1.restrict p Lc) = Lc := by
    rw [RELAT_1.th61, hdomp]
    exact TARSKI.extensionality fun w => ⟨fun h => ((XBOOLE_0.def4 _ _ w).mp h).2, fun h => (XBOOLE_0.def4 _ _ w).mpr ⟨hLcsub w h, h⟩⟩
  have hrf : RELSET_1.isRelationOf (RELAT_1.restrict p Lc) Lc Lc := fun q hq => by
    obtain ⟨x, y, rfl⟩ := hfn.1 q hq
    obtain ⟨hxLc, hpxy⟩ := (RELAT_1.def11 p Lc x y).mp hq
    have hyrng : y ∈ RELAT_1.rng p := (RELAT_1.rng_iff p y).mpr ⟨x, hpxy⟩
    have hyLc : y ∈ Lc := by
      rw [hLc]; exact ((XBOOLE_0.def4 _ _ y).mp ((th42 hLne hP hp hpr) ▸ hyrng)).1
    exact ZFMISC_1.th87.mpr ⟨hxLc, hyLc⟩
  exact ⟨⟨hfn, hrf⟩, (FUNCT_2.def1 _ Lc Lc).mpr ⟨fun _ => hdom, fun he => (hLcne he).elim⟩⟩

/-- Mizar `WAYBEL_1:46`: `p | Lk` is a self-map on `subrelstr Lk`. -/
theorem th46 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lk : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLk : Lk = AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict p Lk)
      (YELLOW_0.subrelstr L Lk).carrier (YELLOW_0.subrelstr L Lk).carrier := by
  have hLksub : Lk ⊆ L.carrier := by rw [hLk]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hLkne : Lk ≠ (∅ : TarskiSet.{u}) := by rw [hLk]; exact (th43 hLne hP hp hpr).2.2
  have hdomp := fun_dom_eq hp hLne
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict p Lk) := FUNCT_1.restrict_isFunction hp.1.1
  have hdom : RELAT_1.dom (RELAT_1.restrict p Lk) = Lk := by
    rw [RELAT_1.th61, hdomp]
    exact TARSKI.extensionality fun w => ⟨fun h => ((XBOOLE_0.def4 _ _ w).mp h).2, fun h => (XBOOLE_0.def4 _ _ w).mpr ⟨hLksub w h, h⟩⟩
  have hrf : RELSET_1.isRelationOf (RELAT_1.restrict p Lk) Lk Lk := fun q hq => by
    obtain ⟨x, y, rfl⟩ := hfn.1 q hq
    obtain ⟨hxLk, hpxy⟩ := (RELAT_1.def11 p Lk x y).mp hq
    have hyrng : y ∈ RELAT_1.rng p := (RELAT_1.rng_iff p y).mpr ⟨x, hpxy⟩
    have hyLk : y ∈ Lk := by
      rw [hLk]; exact ((XBOOLE_0.def4 _ _ y).mp ((th42 hLne hP hp hpr) ▸ hyrng)).2
    exact ZFMISC_1.th87.mpr ⟨hxLk, hyLk⟩
  exact ⟨⟨hfn, hrf⟩, (FUNCT_2.def1 _ Lk Lk).mpr ⟨fun _ => hdom, fun he => (hLkne he).elim⟩⟩

/-- Mizar `WAYBEL_1:47` (`Th47`): `p | Lc` is a closure operator on `subrelstr Lc`. -/
theorem th47 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lc : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLc : Lc = AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))) :
    isClosure (YELLOW_0.subrelstr L Lc) (RELAT_1.restrict p Lc) := by
  have hpc := th45 hLne hP hp hpr hLc
  have hLcsub : Lc ⊆ L.carrier := by rw [hLc]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hLcne : Lc ≠ (∅ : TarskiSet.{u}) := by rw [hLc]; exact (th43 hLne hP hp hpr).1.2
  have hSsub := subrelstr_isSubRelStr hLcsub
  have happ : ∀ x, x ∈ Lc → FUNCT_1.apply (RELAT_1.restrict p Lc) x = FUNCT_1.apply p x :=
    fun x hx => FUNCT_1.th49 hp.1.1.2 hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply fun_ext hLcne (comp_isFunctionOf hLcne hLcne hpc hpc) hpc
    intro x hx
    rw [FUNCT_1.th13 hpc.1.1.2 hpc.1.1.2 ((fun_dom_eq hpc hLcne) ▸ hx),
      happ x hx, happ _ (happ x hx ▸ fun_apply_mem hpc hLcne hx)]
    exact YELLOW_2.th18 hLne hp hpr.1 (hLcsub x hx)
  · intro x y hx hy hxy
    rw [happ x hx, happ y hy]
    exact YELLOW_0.th60 (subrelstr_isFull _ _) (hpr.2 x y (hLcsub x hx) (hLcsub y hy) (YELLOW_0.th59 hSsub hxy))
      (happ x hx ▸ fun_apply_mem hpc hLcne hx) (happ y hy ▸ fun_apply_mem hpc hLcne hy)
  · refine (YELLOW_2.th9 (YELLOW_2.subrelstr_nonempty hLcne) (id_isFunctionOf (YELLOW_0.subrelstr L Lc).carrier) hpc).mpr fun x hx => ?_
    rw [FUNCT_1.th18 hx, happ x hx]
    have hx' : x ∈ AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c)) := hLc ▸ hx
    exact YELLOW_0.th60 (subrelstr_isFull _ _) ((AXIOMS.sep_iff _ _ _).mp hx').2 hx (happ x hx ▸ fun_apply_mem hpc hLcne hx)

/-- Mizar `WAYBEL_1:48`: `p | Lk` is a kernel operator on `subrelstr Lk`. -/
theorem th48 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lk : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLk : Lk = AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)) :
    isKernel (YELLOW_0.subrelstr L Lk) (RELAT_1.restrict p Lk) := by
  have hpk := th46 hLne hP hp hpr hLk
  have hLksub : Lk ⊆ L.carrier := by rw [hLk]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hLkne : Lk ≠ (∅ : TarskiSet.{u}) := by rw [hLk]; exact (th43 hLne hP hp hpr).2.2
  have hSsub := subrelstr_isSubRelStr hLksub
  have happ : ∀ x, x ∈ Lk → FUNCT_1.apply (RELAT_1.restrict p Lk) x = FUNCT_1.apply p x :=
    fun x hx => FUNCT_1.th49 hp.1.1.2 hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply fun_ext hLkne (comp_isFunctionOf hLkne hLkne hpk hpk) hpk
    intro x hx
    rw [FUNCT_1.th13 hpk.1.1.2 hpk.1.1.2 ((fun_dom_eq hpk hLkne) ▸ hx),
      happ x hx, happ _ (happ x hx ▸ fun_apply_mem hpk hLkne hx)]
    exact YELLOW_2.th18 hLne hp hpr.1 (hLksub x hx)
  · intro x y hx hy hxy
    rw [happ x hx, happ y hy]
    exact YELLOW_0.th60 (subrelstr_isFull _ _) (hpr.2 x y (hLksub x hx) (hLksub y hy) (YELLOW_0.th59 hSsub hxy))
      (happ x hx ▸ fun_apply_mem hpk hLkne hx) (happ y hy ▸ fun_apply_mem hpk hLkne hy)
  · refine (YELLOW_2.th9 (YELLOW_2.subrelstr_nonempty hLkne) hpk (id_isFunctionOf (YELLOW_0.subrelstr L Lk).carrier)).mpr fun x hx => ?_
    rw [FUNCT_1.th18 hx, happ x hx]
    have hx' : x ∈ AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k) := hLk ▸ hx
    exact YELLOW_0.th60 (subrelstr_isFull _ _) ((AXIOMS.sep_iff _ _ _).mp hx').2 (happ x hx ▸ fun_apply_mem hpk hLkne hx) hx

/-- Mizar `WAYBEL_1:49` (`Th49`): `subrelstr Lc` is sups-inheriting. -/
theorem th49 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lc : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpm : ORDERS_3.isMonotone L L p)
    (hLc : Lc = AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))) :
    YELLOW_0.isSupsInheriting L (YELLOW_0.subrelstr L Lc) := by
  intro X hX hexX
  have hm := sup_mem hexX
  have hs := (YELLOW_0.th30 hP.2.2 hm X).mp ⟨rfl, hexX⟩
  rw [hLc]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hm, hs.2 _ (fun_apply_mem hp hLne hm) fun x hx hxX => ?_⟩
  have hx' : x ∈ AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c)) := hLc ▸ hX x hxX
  exact hP.2.1 x (FUNCT_1.apply p x) (FUNCT_1.apply p (YELLOW_0.sup X L))
    hx (fun_apply_mem hp hLne hx) (fun_apply_mem hp hLne hm)
    ((AXIOMS.sep_iff _ _ _).mp hx').2 (hpm x _ hx hm (hs.1 x hx hxX))

/-- Mizar `WAYBEL_1:50` (`Th50`): `subrelstr Lk` is infs-inheriting. -/
theorem th50 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lk : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpm : ORDERS_3.isMonotone L L p)
    (hLk : Lk = AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)) :
    YELLOW_0.isInfsInheriting L (YELLOW_0.subrelstr L Lk) := by
  intro X hX hexX
  have hm := inf_mem hexX
  have hi := (YELLOW_0.th31 hP.2.2 hm X).mp ⟨rfl, hexX⟩
  rw [hLk]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hm, hi.2 _ (fun_apply_mem hp hLne hm) fun x hx hxX => ?_⟩
  have hx' : x ∈ AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k) := hLk ▸ hX x hxX
  exact hP.2.1 (FUNCT_1.apply p (YELLOW_0.inf X L)) (FUNCT_1.apply p x) x
    (fun_apply_mem hp hLne hm) (fun_apply_mem hp hLne hx) hx
    (hpm _ x hm hx (hi.1 x hx hxX)) ((AXIOMS.sep_iff _ _ _).mp hx').2

/-- Mizar `WAYBEL_1:51`: preservation of (filtered) infs by a projection transfers to `subrelstr Lc` and `Image p`. -/
theorem th51 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lc : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLc : Lc = AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c))) :
    (WAYBEL_0.isInfsPreserving L L p →
      YELLOW_0.isInfsInheriting L (YELLOW_0.subrelstr L Lc) ∧ YELLOW_0.isInfsInheriting L (YELLOW_2.Image L p)) ∧
    (WAYBEL_0.isFilteredInfsPreserving L L p →
      WAYBEL_0.isFilteredInfsInheriting L (YELLOW_0.subrelstr L Lc) ∧
        WAYBEL_0.isFilteredInfsInheriting L (YELLOW_2.Image L p)) := by
  have hLcsub : Lc ⊆ L.carrier := by rw [hLc]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hdomp := fun_dom_eq hp hLne
  have hIm_infs_of : ∀ X, X ⊆ Lc → YELLOW_0.exInfOf X L →
      WAYBEL_0.preservesInfOf L L p X → YELLOW_0.inf X L ∈ Lc := by
    intro X hX hexX hpres
    have hm := inf_mem hexX
    have hiX := (YELLOW_0.th31 hP.2.2 hm X).mp ⟨rfl, hexX⟩
    have hprX := hpres hexX
    have hiIm := (YELLOW_0.th31 hP.2.2 (inf_mem hprX.1) (RELAT_1.image p X)).mp ⟨rfl, hprX.1⟩
    rw [hLc]
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hm, ?_⟩
    rw [← hprX.2]
    apply hiIm.2 _ hm
    intro y hy hyIm
    obtain ⟨x, hpx, hxX⟩ := (RELAT_1.def13 p X y).mp hyIm
    have hxL : x ∈ L.carrier := hLcsub x (hX x hxX)
    have hyeq : y = FUNCT_1.apply p x := ((FUNCT_1.th1 hp.1.1.2).mp hpx).2
    have hx' : x ∈ AXIOMS.sep L.carrier (fun c => ORDERS_2.le L c (FUNCT_1.apply p c)) := hLc ▸ hX x hxX
    rw [hyeq]
    exact hP.2.1 _ x _ hm hxL (fun_apply_mem hp hLne hxL) (hiX.1 x hxL hxX) ((AXIOMS.sep_iff _ _ _).mp hx').2
  have hIm_rng_of : ∀ X, X ⊆ RELAT_1.rng p → YELLOW_0.exInfOf X L →
      WAYBEL_0.preservesInfOf L L p X → YELLOW_0.inf X L ∈ RELAT_1.rng p := by
    intro X hX hexX hpres
    have hprX := hpres hexX
    rw [YELLOW_2.th20 hLne hp hpr.1 hX] at hprX
    rw [hprX.2]
    exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdomp ▸ inf_mem hexX, rfl⟩
  refine ⟨fun hip => ⟨fun X hX hexX => hIm_infs_of X hX hexX (hip X (XBOOLE_1.th1 hX hLcsub)),
    fun X hX hexX => hIm_rng_of X hX hexX (hip X (XBOOLE_1.th1 hX (fun_rng_sub hp)))⟩,
    fun hfip => ⟨fun X hX hXfil hXne hexX => ?_, fun X hX hXfil hXne hexX => ?_⟩⟩
  · have hXL := (YELLOW_2.th7 (subrelstr_isSubRelStr hLcsub)).2 ⟨hX, hXfil⟩
    exact hIm_infs_of X hX hexX (hfip X hXL.1 hXne hXL.2)
  · have hXL := (YELLOW_2.th7 (subrelstr_isSubRelStr (fun_rng_sub hp))).2 ⟨hX, hXfil⟩
    exact hIm_rng_of X hX hexX (hfip X hXL.1 hXne hXL.2)

/-- Mizar `WAYBEL_1:52`: preservation of (directed) sups by a projection transfers to `subrelstr Lk` and `Image p`. -/
theorem th52 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p Lk : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) (hpr : isProjection L p)
    (hLk : Lk = AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)) :
    (WAYBEL_0.isSupsPreserving L L p →
      YELLOW_0.isSupsInheriting L (YELLOW_0.subrelstr L Lk) ∧ YELLOW_0.isSupsInheriting L (YELLOW_2.Image L p)) ∧
    (WAYBEL_0.isDirectedSupsPreserving L L p →
      WAYBEL_0.isDirectedSupsInheriting L (YELLOW_0.subrelstr L Lk) ∧
        WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L p)) := by
  have hLksub : Lk ⊆ L.carrier := by rw [hLk]; exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hdomp := fun_dom_eq hp hLne
  have hIm_sups_of : ∀ X, X ⊆ Lk → YELLOW_0.exSupOf X L →
      WAYBEL_0.preservesSupOf L L p X → YELLOW_0.sup X L ∈ Lk := by
    intro X hX hexX hpres
    have hm := sup_mem hexX
    have hsX := (YELLOW_0.th30 hP.2.2 hm X).mp ⟨rfl, hexX⟩
    have hprX := hpres hexX
    have hsIm := (YELLOW_0.th30 hP.2.2 (sup_mem hprX.1) (RELAT_1.image p X)).mp ⟨rfl, hprX.1⟩
    rw [hLk]
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hm, ?_⟩
    rw [← hprX.2]
    apply hsIm.2 _ hm
    intro y hy hyIm
    obtain ⟨x, hpx, hxX⟩ := (RELAT_1.def13 p X y).mp hyIm
    have hxL : x ∈ L.carrier := hLksub x (hX x hxX)
    have hyeq : y = FUNCT_1.apply p x := ((FUNCT_1.th1 hp.1.1.2).mp hpx).2
    have hx' : x ∈ AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k) := hLk ▸ hX x hxX
    rw [hyeq]
    exact hP.2.1 _ x _ (fun_apply_mem hp hLne hxL) hxL hm ((AXIOMS.sep_iff _ _ _).mp hx').2 (hsX.1 x hxL hxX)
  have hIm_rng_of : ∀ X, X ⊆ RELAT_1.rng p → YELLOW_0.exSupOf X L →
      WAYBEL_0.preservesSupOf L L p X → YELLOW_0.sup X L ∈ RELAT_1.rng p := by
    intro X hX hexX hpres
    have hprX := hpres hexX
    rw [YELLOW_2.th20 hLne hp hpr.1 hX] at hprX
    rw [hprX.2]
    exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdomp ▸ sup_mem hexX, rfl⟩
  refine ⟨fun hsp => ⟨fun X hX hexX => hIm_sups_of X hX hexX (hsp X (XBOOLE_1.th1 hX hLksub)),
    fun X hX hexX => hIm_rng_of X hX hexX (hsp X (XBOOLE_1.th1 hX (fun_rng_sub hp)))⟩,
    fun hdsp => ⟨fun X hX hXdir hXne hexX => ?_, fun X hX hXdir hXne hexX => ?_⟩⟩
  · have hXL := (YELLOW_2.th7 (subrelstr_isSubRelStr hLksub)).1 ⟨hX, hXdir⟩
    exact hIm_sups_of X hX hexX (hdsp X hXL.1 hXne hXL.2)
  · have hXL := (YELLOW_2.th7 (subrelstr_isSubRelStr (fun_rng_sub hp))).1 ⟨hX, hXdir⟩
    exact hIm_rng_of X hX hexX (hdsp X hXL.1 hXne hXL.2)

/-- Mizar `WAYBEL_1:53` (`Th53`): closure image is infs-inheriting; kernel image is sups-inheriting. -/
theorem th53 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier) :
    (isClosure L p → YELLOW_0.isInfsInheriting L (YELLOW_2.Image L p)) ∧
    (isKernel L p → YELLOW_0.isSupsInheriting L (YELLOW_2.Image L p)) := by
  have hdomp := fun_dom_eq hp hLne
  refine ⟨fun hclo X hX hex => ?_, fun hker X hX hex => ?_⟩
  · rw [th28 hLne hP hp hclo hex hX]
    exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdomp ▸ inf_mem hex, rfl⟩
  · rw [th29 hLne hP hp hker hex hX]
    exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdomp ▸ sup_mem hex, rfl⟩

/-- Mizar `WAYBEL_1:54`: image of a projection on a complete poset is complete. -/
theorem th54 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {p : TarskiSet.{u}} (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier)
    (hpr : isProjection L p) :
    LATTICE3.isCompletePoset (YELLOW_2.Image L p) :=
  (YELLOW_2.th29 hLne hP hc hp hpr.2 (YELLOW_2.th19 hLne hp hpr.1)).2.2

/-- Mizar `WAYBEL_1:55`: for a closure `c`, `corestr c` is sups-preserving and `sup_Im X = c.(sup_L X)`. -/
theorem th55 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier) (hclo : isClosure L c) :
    WAYBEL_0.isSupsPreserving L (YELLOW_2.Image L c) (corestr L c) ∧
      ∀ X, X ⊆ (YELLOW_2.Image L c).carrier → YELLOW_0.exSupOf X L →
        YELLOW_0.exSupOf X (YELLOW_2.Image L c) ∧
          YELLOW_0.sup X (YELLOW_2.Image L c) = FUNCT_1.apply c (YELLOW_0.sup X L) := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hc
  have hImP := full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hc)) rfl
  have hsp : WAYBEL_0.isSupsPreserving L (YELLOW_2.Image L c) (corestr L c) :=
    th13 hImne hLne hImP hP (corestr_isFunctionOf hLne hLne hc)
      ⟨inclusion L c, inclusion_isFunctionOf hLne hc, th36 hLne hP hc hclo⟩
  refine ⟨hsp, fun X hX hexX => ?_⟩
  have hpres := hsp X (XBOOLE_1.th1 hX (fun_rng_sub hc)) hexX
  rw [th30 hc.1.1.1, YELLOW_2.th20 hLne hc hclo.1.1 hX] at hpres
  exact hpres

/-- Mizar `WAYBEL_1:56`: for a kernel `k`, `corestr k` is infs-preserving and `inf_Im X = k.(inf_L X)`. -/
theorem th56 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {k : TarskiSet.{u}}
    (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier) (hker : isKernel L k) :
    WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L k) (corestr L k) ∧
      ∀ X, X ⊆ (YELLOW_2.Image L k).carrier → YELLOW_0.exInfOf X L →
        YELLOW_0.exInfOf X (YELLOW_2.Image L k) ∧
          YELLOW_0.inf X (YELLOW_2.Image L k) = FUNCT_1.apply k (YELLOW_0.inf X L) := by
  have hImne := YELLOW_2.Image_nonempty hLne hLne hk
  have hImP := full_subrelstr_isPoset hP (subrelstr_isSubRelStr (fun_rng_sub hk)) rfl
  have hip : WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L k) (corestr L k) :=
    th12 hLne hImne hP hImP (corestr_isFunctionOf hLne hLne hk)
      ⟨inclusion L k, inclusion_isFunctionOf hLne hk, th39 hLne hP hk hker⟩
  refine ⟨hip, fun X hX hexX => ?_⟩
  have hpres := hip X (XBOOLE_1.th1 hX (fun_rng_sub hk)) hexX
  rw [th30 hk.1.1.1, YELLOW_2.th20 hLne hk hker.1.1 hX] at hpres
  exact hpres

/-! ## Heyting Algebras and Boolean Lattices -/

/-- Mizar `WAYBEL_1:57` (`Th57`): `[IdsMap L, SupMap L]` is Galois and `SupMap L` is sups-preserving. -/
theorem th57 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L) :
    isGalois L (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (TARSKI.pair (YELLOW_2.IdsMap L) (YELLOW_2.SupMap L)) ∧
      WAYBEL_0.isSupsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun X _ _ _ => (YELLOW_0.th17 hc hP.2.2 X).1
  have hIds_ne := YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1
  have hIdsP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hIds_fn : FUNCT_2.isFunctionOf (YELLOW_2.IdsMap L) L.carrier (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
    YELLOW_2.IdsMap_isFunctionOf hP
  have hSup_fn : FUNCT_2.isFunctionOf (YELLOW_2.SupMap L) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hIds_mon : ORDERS_3.isMonotone L (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (YELLOW_2.IdsMap L) :=
    YELLOW_2.th52 hLne hP
  have hSup_mon : ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) :=
    YELLOW_2.th51 hLne hP hup
  have hgal : isGalois L (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
      (TARSKI.pair (YELLOW_2.IdsMap L) (YELLOW_2.SupMap L)) := by
    refine ⟨YELLOW_2.IdsMap L, YELLOW_2.SupMap L, hIds_fn, hSup_fn, rfl, hIds_mon, hSup_mon, fun I s hI hs => ?_⟩
    have hIid := YELLOW_2.th41.mp hI
    rw [YELLOW_2.IdsMap_apply hLne hP hs, YELLOW_2.SupMap_apply hLne hP hup hIid]
    have hexI := (YELLOW_0.th17 hc hP.2.2 I).1
    have hsI := (YELLOW_0.th32 hc hP.2.2 (sup_mem hexI) I).mp rfl
    have hds_id : WAYBEL_0.downarrowPt L s ∈ WAYBEL_0.Ids L := by
      have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hs
      exact YELLOW_2.th41.mpr ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩
    constructor
    · intro hle
      have hsub : I ⊆ WAYBEL_0.downarrowPt L s := (YELLOW_1.InclPoset_le.mp hle).2.2
      exact hsI.2 s hs ((YELLOW_2.th1 hs hIid.1).mp hsub)
    · intro hle
      refine YELLOW_1.InclPoset_le.mpr ⟨hI, hds_id, (YELLOW_2.th1 hs hIid.1).mpr fun a ha haI => ?_⟩
      exact hP.2.1 a (YELLOW_0.sup I L) s ha (sup_mem hexI) hs (hsI.1 a ha haI) hle
  exact ⟨hgal, th13 hLne (YELLOW_1.InclPoset_nonempty hIds_ne) hP hIdsP hSup_fn
    ⟨YELLOW_2.IdsMap L, hIds_fn, hgal⟩⟩

/-- Mizar `WAYBEL_1:58`: `(IdsMap L) * (SupMap L)` is a closure and its image is isomorphic to `L`. -/
theorem th58 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L) :
    isClosure (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (RELAT_1.comp (YELLOW_2.SupMap L) (YELLOW_2.IdsMap L)) ∧
      areIsomorphic (YELLOW_2.Image (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
        (RELAT_1.comp (YELLOW_2.SupMap L) (YELLOW_2.IdsMap L))) L := by
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun X _ _ _ => (YELLOW_0.th17 hc hP.2.2 X).1
  have hIds_ne := YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1
  have hIdsP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hIds_fn : FUNCT_2.isFunctionOf (YELLOW_2.IdsMap L) L.carrier (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
    YELLOW_2.IdsMap_isFunctionOf hP
  have hSup_fn : FUNCT_2.isFunctionOf (YELLOW_2.SupMap L) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hgal := (th57 hLne hP hc).1
  have hcomp_fn := comp_isFunctionOf hLne hIds_ne hSup_fn hIds_fn
  have hcomp_mon := YELLOW_2.th12 hLne hSup_fn hIds_fn (YELLOW_2.th51 hLne hP hup) (YELLOW_2.th52 hLne hP)
  have hclo : isClosure (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
      (RELAT_1.comp (YELLOW_2.SupMap L) (YELLOW_2.IdsMap L)) :=
    th38 (YELLOW_1.InclPoset_nonempty hIds_ne) hIdsP hcomp_mon
      ⟨L, hLne, hP, YELLOW_2.IdsMap L, YELLOW_2.SupMap L, hIds_fn, hSup_fn, hgal, rfl⟩
  -- Show rng (SupMap ; IdsMap) = rng (IdsMap) and IdsMap is an isomorphism L → Image (SupMap ; IdsMap)
  have hIm_eq : (YELLOW_2.Image (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
      (RELAT_1.comp (YELLOW_2.SupMap L) (YELLOW_2.IdsMap L))).carrier = RELAT_1.rng (YELLOW_2.IdsMap L) := by
    apply TARSKI.extensionality
    intro I
    constructor
    · intro hI
      obtain ⟨J, hJdom, rfl⟩ := (FUNCT_1.def3 hcomp_fn.1.1.2).mp hI
      have hJ : J ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := (fun_dom_eq hcomp_fn hIds_ne) ▸ hJdom
      rw [FUNCT_1.th13 hSup_fn.1.1.2 hIds_fn.1.1.2 ((fun_dom_eq hSup_fn hLne) ▸ hJ)]
      exact (FUNCT_1.def3 hIds_fn.1.1.2).mpr
        ⟨FUNCT_1.apply (YELLOW_2.SupMap L) J, (fun_dom_eq hIds_fn hIds_ne) ▸ fun_apply_mem hSup_fn hLne hJ, rfl⟩
    · intro hI
      obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hIds_fn.1.1.2).mp hI
      have hx : x ∈ L.carrier := (fun_dom_eq hIds_fn hIds_ne) ▸ hxdom
      have hdxm : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L := by
        rw [← YELLOW_2.IdsMap_apply hLne hP hx]; exact fun_apply_mem hIds_fn hIds_ne hx
      have hsup_dx : YELLOW_0.sup (WAYBEL_0.downarrowPt L x) L = x := by
        have hres := (YELLOW_0.th32 hc hP.2.2 hx (WAYBEL_0.downarrowPt L x)).mpr
          ⟨fun a ha haD => (WAYBEL_0.th17 hx ha).mp haD,
           fun b _ hb => hb x hx ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx))⟩
        exact hres.symm
      refine (FUNCT_1.def3 hcomp_fn.1.1.2).mpr ⟨WAYBEL_0.downarrowPt L x, (fun_dom_eq hcomp_fn hIds_ne) ▸ hdxm, ?_⟩
      rw [FUNCT_1.th13 hSup_fn.1.1.2 hIds_fn.1.1.2 ((fun_dom_eq hSup_fn hLne) ▸ hdxm),
        YELLOW_2.SupMap_apply hLne hP hup (YELLOW_2.th41.mp hdxm), hsup_dx]
  have hImne := YELLOW_2.Image_nonempty (YELLOW_1.InclPoset_nonempty hIds_ne) (YELLOW_1.InclPoset_nonempty hIds_ne) hcomp_fn
  -- Build isomorphism L → Image (SupMap ; IdsMap) using IdsMap, then apply symmetry th6
  let Im := YELLOW_2.Image (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (RELAT_1.comp (YELLOW_2.SupMap L) (YELLOW_2.IdsMap L))
  have hIm_eq' : Im.carrier = RELAT_1.rng (YELLOW_2.IdsMap L) := hIm_eq
  have hIds_to_Im : FUNCT_2.isFunctionOf (YELLOW_2.IdsMap L) L.carrier Im.carrier := by
    have hrf : RELSET_1.isRelationOf (YELLOW_2.IdsMap L) L.carrier Im.carrier := fun p hp => by
      obtain ⟨x, y, rfl⟩ := hIds_fn.1.1.1 p hp
      exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hIds_fn.1.2 _ hp)).1,
        hIm_eq'.symm ▸ (RELAT_1.rng_iff _ y).mpr ⟨x, hp⟩⟩
    exact ⟨⟨hIds_fn.1.1, hrf⟩, (FUNCT_2.def1 _ L.carrier Im.carrier).mpr
      ⟨fun _ => fun_dom_eq hIds_fn hIds_ne, fun he => (hImne he).elim⟩⟩
  have hiso_L_Im : areIsomorphic L Im := by
    refine ⟨YELLOW_2.IdsMap L, hIds_to_Im, (WAYBEL_0.th66 hLne hImne hIds_to_Im).mpr ⟨?_, hIm_eq.symm, ?_⟩⟩
    · refine (def1 hImne hIds_to_Im).mpr fun x y hx hy heq => ?_
      rw [YELLOW_2.IdsMap_apply hLne hP hx, YELLOW_2.IdsMap_apply hLne hP hy] at heq
      have hxy : ORDERS_2.le L x y := (WAYBEL_0.th17 hy hx).mp (heq ▸ (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx))
      have hyx : ORDERS_2.le L y x := (WAYBEL_0.th17 hx hy).mp (heq.symm ▸ (WAYBEL_0.th17 hy hy).mpr (hP.1 y hy))
      exact hP.2.2 x y hx hy hxy hyx
    · intro x y hx hy
      constructor
      · intro hxy
        exact YELLOW_0.th60 (subrelstr_isFull _ _) (YELLOW_2.th52 hLne hP x y hx hy hxy)
          (fun_apply_mem hIds_to_Im hImne hx) (fun_apply_mem hIds_to_Im hImne hy)
      · intro hle
        have hle' := YELLOW_0.th59 (subrelstr_isSubRelStr (fun_rng_sub hcomp_fn)) hle
        rw [YELLOW_2.IdsMap_apply hLne hP hx, YELLOW_2.IdsMap_apply hLne hP hy] at hle'
        exact (WAYBEL_0.th17 hy hx).mp
          ((YELLOW_1.InclPoset_le.mp hle').2.2 x ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
  exact ⟨hclo, th6 hLne hImne hiso_L_Im⟩

/-- Mizar `WAYBEL_1:def 18` (`Def18`): `x "/\" : S → S`, `s ↦ x /\ s`. -/
noncomputable def meetMap (S : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product S.carrier S.carrier)
    (fun p => ∃ s, s ∈ S.carrier ∧ p = TARSKI.pair s (LATTICE3.posetMeet S x s))

theorem meetMap_isFunctionOf {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    FUNCT_2.isFunctionOf (meetMap S x) S.carrier S.carrier := by
  have hrel : RELAT_1.isRelation (meetMap S x) := fun p hp => by
    obtain ⟨s, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨s, _, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (meetMap S x) := fun a y1 y2 h1 h2 => by
    obtain ⟨s1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨s2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨hs, rfl⟩ := XTUPLE_0.th1 hp2
    rw [hs]
  have hdom : RELAT_1.dom (meetMap S x) = S.carrier := by
    apply TARSKI.extensionality
    intro s
    constructor
    · intro hs
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ s).mp hs
      obtain ⟨s', hs', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hs'
    · intro hs
      exact (RELAT_1.dom_iff _ s).mpr ⟨_, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨hs, meet_mem hI hx hs⟩, s, hs, rfl⟩⟩
  exact ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
    (FUNCT_2.def1 _ S.carrier S.carrier).mpr ⟨fun _ => hdom, fun he => (hI.1 he).elim⟩⟩

theorem meetMap_apply {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    {x s : TarskiSet.{u}} (hx : x ∈ S.carrier) (hs : s ∈ S.carrier) :
    FUNCT_1.apply (meetMap S x) s = LATTICE3.posetMeet S x s := by
  have hf := meetMap_isFunctionOf hI hx
  have hp : TARSKI.pair s (LATTICE3.posetMeet S x s) ∈ meetMap S x :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hs, meet_mem hI hx hs⟩, s, hs, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hp).2.symm

/-- Mizar `WAYBEL_1:59` (`Th59`): `{s ∈ S | x /\ s ≤ t} = (x "/\")"(downarrow t)`. -/
theorem th59 {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    {x t : TarskiSet.{u}} (hx : x ∈ S.carrier) (ht : t ∈ S.carrier) :
    AXIOMS.sep S.carrier (fun s => ORDERS_2.le S (LATTICE3.posetMeet S x s) t) =
      RELAT_1.invimage (meetMap S x) (WAYBEL_0.downarrowPt S t) := by
  have hf := meetMap_isFunctionOf hI hx
  have hdom := fun_dom_eq hf hI.1
  apply TARSKI.extensionality
  intro s
  constructor
  · intro hs
    obtain ⟨hsS, hle⟩ := (AXIOMS.sep_iff _ _ _).mp hs
    refine (RELAT_1.def14 (meetMap S x) _ s).mpr
      ⟨LATTICE3.posetMeet S x s,
       (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom ▸ hsS, (meetMap_apply hI hx hsS).symm⟩,
       (WAYBEL_0.th17 ht (meet_mem hI hx hsS)).mpr hle⟩
  · intro hs
    obtain ⟨y, hps, hyD⟩ := (RELAT_1.def14 (meetMap S x) _ s).mp hs
    have ⟨hsdom, hyeq⟩ := (FUNCT_1.th1 hf.1.1.2).mp hps
    have hsS : s ∈ S.carrier := hdom ▸ hsdom
    rw [meetMap_apply hI hx hsS] at hyeq
    rw [hyeq] at hyD
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hsS, (WAYBEL_0.th17 ht (meet_mem hI hx hsS)).mp hyD⟩

/-- Mizar `WAYBEL_1:60` (`Th60`): `x "/\"` is monotone on a semilattice. -/
theorem th60 {S : RelStr.{u}} (hS : WAYBEL_0.isSemilattice S)
    {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    ORDERS_3.isMonotone S S (meetMap S x) := by
  intro a b ha hb hab
  rw [meetMap_apply hS.1 hx ha, meetMap_apply hS.1 hx hb,
    meet_comm hS.1 hS.2.2.2 hx ha, meet_comm hS.1 hS.2.2.2 hx hb]
  exact th1 hS.2.2.2 hS.2.2.1 hS.1 ha hb hx hab

/-- Mizar `WAYBEL_1:61` (`Th61`): `(x "/\").:X = {x /\ y | y ∈ X}`. -/
theorem th61 {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    {x X : TarskiSet.{u}} (hx : x ∈ S.carrier) (hX : X ⊆ S.carrier) :
    RELAT_1.image (meetMap S x) X =
      AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet S x y) := by
  have hf := meetMap_isFunctionOf hI hx
  have hdom := fun_dom_eq hf hI.1
  apply TARSKI.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨y, hpy, hyX⟩ := (RELAT_1.def13 (meetMap S x) X z).mp hz
    have hyS : y ∈ S.carrier := hX y hyX
    have hzeq : z = LATTICE3.posetMeet S x y :=
      (((FUNCT_1.th1 hf.1.1.2).mp hpy).2).trans (meetMap_apply hI hx hyS)
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzeq ▸ meet_mem hI hx hyS, y, hyS, hyX, hzeq⟩
  · intro hz
    obtain ⟨_, y, hyS, hyX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    exact (RELAT_1.def13 (meetMap S x) X _).mpr
      ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom ▸ hyS, (meetMap_apply hI hx hyS).symm⟩, hyX⟩

/-- Mizar `WAYBEL_1:62` (`Th62`): `∀ x, x "/\" is lower_adjoint ↔ ∀ x t, ex_max_of {s | x /\ s ≤ t}, S`. -/
theorem th62 {S : RelStr.{u}} (hS : WAYBEL_0.isSemilattice S) :
    (∀ x, x ∈ S.carrier → isLowerAdjoint S S (meetMap S x)) ↔
      ∀ x t, x ∈ S.carrier → t ∈ S.carrier →
        exMaxOf (AXIOMS.sep S.carrier (fun s => ORDERS_2.le S (LATTICE3.posetMeet S x s) t)) S := by
  have hSne := hS.1.1
  have hP := hS.2
  constructor
  · intro hla x t hx ht
    obtain ⟨g, hg, hgal⟩ := hla x hx
    have hmax := ((th11 hSne hSne hP hP hg (meetMap_isFunctionOf hS.1 hx)).mp hgal).2 t ht
    rw [← th59 hS.1 hx ht] at hmax
    exact ⟨hmax.1, hmax.2.2⟩
  · intro hex x hx
    let g := AXIOMS.sep (ZFMISC_1.product S.carrier S.carrier)
      (fun p => ∃ t, t ∈ S.carrier ∧
        p = TARSKI.pair t (YELLOW_0.sup (AXIOMS.sep S.carrier (fun s => ORDERS_2.le S (LATTICE3.posetMeet S x s) t)) S))
    have hg_rel : RELAT_1.isRelation g := fun p hp => by
      obtain ⟨t, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      exact ⟨t, _, rfl⟩
    have hg_fl : FUNCT_1.isFunctionLike g := fun a y1 y2 h1 h2 => by
      obtain ⟨t1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
      obtain ⟨t2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
      obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
      obtain ⟨ht, rfl⟩ := XTUPLE_0.th1 hp2
      rw [ht]
    have hg_dom : RELAT_1.dom g = S.carrier := by
      apply TARSKI.extensionality
      intro t
      constructor
      · intro ht
        obtain ⟨_, hp⟩ := (RELAT_1.dom_iff g t).mp ht
        obtain ⟨t', ht', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
        rw [(XTUPLE_0.th1 hpeq).1]; exact ht'
      · intro ht
        have hex_xt := (hex x t hx ht).1
        exact (RELAT_1.dom_iff g t).mpr ⟨_, (AXIOMS.sep_iff _ _ _).mpr
          ⟨ZFMISC_1.th87.mpr ⟨ht, sup_mem hex_xt⟩, t, ht, rfl⟩⟩
    have hg : FUNCT_2.isFunctionOf g S.carrier S.carrier :=
      ⟨⟨⟨hg_rel, hg_fl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
       (FUNCT_2.def1 g S.carrier S.carrier).mpr ⟨fun _ => hg_dom, fun he => (hSne he).elim⟩⟩
    have hg_app : ∀ t, t ∈ S.carrier →
        FUNCT_1.apply g t = YELLOW_0.sup (AXIOMS.sep S.carrier (fun s => ORDERS_2.le S (LATTICE3.posetMeet S x s) t)) S := by
      intro t ht
      have hex_xt := (hex x t hx ht).1
      have hp : TARSKI.pair t (YELLOW_0.sup (AXIOMS.sep S.carrier (fun s => ORDERS_2.le S (LATTICE3.posetMeet S x s) t)) S) ∈ g :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨ht, sup_mem hex_xt⟩, t, ht, rfl⟩
      exact ((FUNCT_1.th1 hg.1.1.2).mp hp).2.symm
    refine ⟨g, hg, (th11 hSne hSne hP hP hg (meetMap_isFunctionOf hS.1 hx)).mpr ⟨th60 hS hx, fun t ht => ?_⟩⟩
    rw [← th59 hS.1 hx ht]
    exact ⟨(hex x t hx ht).1, hg_app t ht, (hex x t hx ht).2⟩

/-- Mizar `WAYBEL_1:63` (`Th63`): infinite distributivity when every `x "/\"` is a lower adjoint. -/
theorem th63 {S : RelStr.{u}} (hS : WAYBEL_0.isSemilattice S)
    (hla : ∀ x, x ∈ S.carrier → isLowerAdjoint S S (meetMap S x))
    {X x : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hex : YELLOW_0.exSupOf X S) (hx : x ∈ S.carrier) :
    LATTICE3.posetMeet S x (YELLOW_0.sup X S) =
      YELLOW_0.sup (AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet S x y)) S := by
  have hsp := th13 hS.1.1 hS.1.1 hS.2 hS.2 (meetMap_isFunctionOf hS.1 hx) (hla x hx)
  have hpres := hsp X hX hex
  rw [th61 hS.1 hx hX, meetMap_apply hS.1 hx (sup_mem hex)] at hpres
  exact hpres.2.symm

/-- Mizar `WAYBEL_1:64`: on a complete poset, all `x "/\"` are lower adjoints iff infinite distributivity holds. -/
theorem th64 {S : RelStr.{u}} (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hP : ORDERS_2.isPoset S) (hc : LATTICE3.isCompletePoset S) :
    (∀ x, x ∈ S.carrier → isLowerAdjoint S S (meetMap S x)) ↔
      ∀ X x, X ⊆ S.carrier → x ∈ S.carrier →
        LATTICE3.posetMeet S x (YELLOW_0.sup X S) =
          YELLOW_0.sup (AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet S x y)) S := by
  have hI : LATTICE3.withInfima S := ⟨hSne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair a b)).2
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hcS hca hcb => hgr c hcS fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hca) (· ▸ hcb)⟩⟩
  constructor
  · intro hla X x hX hx
    exact th63 ⟨hI, hP⟩ hla hX (YELLOW_0.th17 hc hP.2.2 X).1 hx
  · intro hdist x hx
    have hsp : WAYBEL_0.isSupsPreserving S S (meetMap S x) := by
      intro X hX hexX
      refine ⟨(YELLOW_0.th17 hc hP.2.2 _).1, ?_⟩
      rw [th61 hI hx hX, meetMap_apply hI hx (sup_mem hexX)]
      exact (hdist X x hX hx).symm
    exact ((th17 hSne hSne hP hP hc (meetMap_isFunctionOf hI hx)).mp hsp).2

/-- Mizar `WAYBEL_1:65` (`Th65`): infinite distributivity implies distributivity. -/
theorem th65 {S : RelStr.{u}} (hL : WAYBEL_0.isLATTICE S)
    (hinfd : ∀ X, X ⊆ S.carrier → YELLOW_0.exSupOf X S → ∀ x, x ∈ S.carrier →
      LATTICE3.posetMeet S x (YELLOW_0.sup X S) =
        YELLOW_0.sup (AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet S x y)) S) :
    isDistributive S := by
  intro x y z hx hy hz
  let X := TARSKI.upair y z
  have hXsub : X ⊆ S.carrier := fun w hw => ((TARSKI.def2 y z w).mp hw).elim (· ▸ hy) (· ▸ hz)
  have hJm := join_mem hL.2.1 hy hz
  have hJc := (YELLOW_0.th22 hL.2.2.2.2 hL.2.1 hy hz hJm).mp rfl
  have hsupX : LATTICE3.posetJoin S y z = YELLOW_0.sup X S ∧ YELLOW_0.exSupOf X S :=
    (YELLOW_0.th30 hL.2.2.2.2 hJm X).mpr
      ⟨fun w _ hw => ((TARSKI.def2 y z w).mp hw).elim (fun h => h ▸ hJc.1) (fun h => h ▸ hJc.2.1),
       fun b hb hbu => hJc.2.2 b hb (hbu y hy ((TARSKI.def2 y z y).mpr (Or.inl rfl)))
         (hbu z hz ((TARSKI.def2 y z z).mpr (Or.inr rfl)))⟩
  have hset : AXIOMS.sep S.carrier (fun w => ∃ u, u ∈ S.carrier ∧ u ∈ X ∧ w = LATTICE3.posetMeet S x u) =
      TARSKI.upair (LATTICE3.posetMeet S x y) (LATTICE3.posetMeet S x z) := by
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      obtain ⟨_, u, _, huX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hw
      rcases (TARSKI.def2 y z u).mp huX with rfl | rfl
      · exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    · intro hw
      rcases (TARSKI.def2 _ _ w).mp hw with rfl | rfl
      · exact (AXIOMS.sep_iff _ _ _).mpr ⟨meet_mem hL.1 hx hy, y, hy, (TARSKI.def2 y z y).mpr (Or.inl rfl), rfl⟩
      · exact (AXIOMS.sep_iff _ _ _).mpr ⟨meet_mem hL.1 hx hz, z, hz, (TARSKI.def2 y z z).mpr (Or.inr rfl), rfl⟩
  have hxy := meet_mem hL.1 hx hy
  have hxz := meet_mem hL.1 hx hz
  have hJ2m := join_mem hL.2.1 hxy hxz
  have hJ2c := (YELLOW_0.th22 hL.2.2.2.2 hL.2.1 hxy hxz hJ2m).mp rfl
  have hsup2 : LATTICE3.posetJoin S (LATTICE3.posetMeet S x y) (LATTICE3.posetMeet S x z) =
      YELLOW_0.sup (TARSKI.upair (LATTICE3.posetMeet S x y) (LATTICE3.posetMeet S x z)) S ∧
      YELLOW_0.exSupOf (TARSKI.upair (LATTICE3.posetMeet S x y) (LATTICE3.posetMeet S x z)) S :=
    (YELLOW_0.th30 hL.2.2.2.2 hJ2m _).mpr
      ⟨fun w _ hw => ((TARSKI.def2 _ _ w).mp hw).elim (fun h => h ▸ hJ2c.1) (fun h => h ▸ hJ2c.2.1),
       fun b hb hbu => hJ2c.2.2 b hb (hbu _ hxy ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbu _ hxz ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
  rw [hsupX.1, hinfd X hXsub hsupX.2 x hx, hset, ← hsup2.1]

/-- Mizar `WAYBEL_1:def 19` (`Def19`): `H is Heyting`. -/
def isHeyting (H : RelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE H ∧ ∀ x, x ∈ H.carrier → isLowerAdjoint H H (meetMap H x)

/-- Mizar `WAYBEL_1:def 20` (`Def20`): `a => : H → H`, the upper adjoint of `a "/\"`. -/
noncomputable def implMap (H : RelStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : isHeyting H ∧ a ∈ H.carrier then
    Classical.choose (h.1.2 a h.2)
  else (∅ : TarskiSet.{u})

theorem implMap_spec {H : RelStr.{u}} (hH : isHeyting H) {a : TarskiSet.{u}} (ha : a ∈ H.carrier) :
    FUNCT_2.isFunctionOf (implMap H a) H.carrier H.carrier ∧
      isGalois H H (TARSKI.pair (implMap H a) (meetMap H a)) := by
  classical
  unfold implMap
  rw [dite_eq_left ⟨hH, ha⟩]
  exact Classical.choose_spec (hH.2 a ha)

/-- Mizar `WAYBEL_1:66` (`Th66`): every Heyting algebra is distributive. -/
theorem th66 {H : RelStr.{u}} (hH : isHeyting H) : isDistributive H :=
  th65 hH.1 (fun _ hX hex _ hx => th63 ⟨hH.1.1, hH.1.2.2⟩ hH.2 hX hex hx)

/-- Mizar `WAYBEL_1:def 21`: `a => y = (a =>).y`. -/
noncomputable def impl (H : RelStr.{u}) (a y : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (implMap H a) y

theorem impl_mem {H : RelStr.{u}} (hH : isHeyting H)
    {a y : TarskiSet.{u}} (ha : a ∈ H.carrier) (hy : y ∈ H.carrier) :
    impl H a y ∈ H.carrier :=
  fun_apply_mem (implMap_spec hH ha).1 hH.1.1.1 hy

/-- Mizar `WAYBEL_1:67` (`Th67`): residuation `a /\ y ≤ x ↔ y ≤ a => x`. -/
theorem th67 {H : RelStr.{u}} (hH : isHeyting H)
    {x a y : TarskiSet.{u}} (hx : x ∈ H.carrier) (ha : a ∈ H.carrier) (hy : y ∈ H.carrier) :
    ORDERS_2.le H (LATTICE3.posetMeet H a y) x ↔ ORDERS_2.le H y (impl H a x) := by
  have ⟨hf, hgal⟩ := implMap_spec hH ha
  have hiff := ((th8 hf (meetMap_isFunctionOf hH.1.1 ha)).mp hgal).2.2 y x hy hx
  rw [meetMap_apply hH.1.1 ha hy] at hiff
  exact hiff.symm

/-- Mizar `WAYBEL_1:68` (`Th68`): every Heyting algebra is upper-bounded. -/
theorem th68 {H : RelStr.{u}} (hH : isHeyting H) : YELLOW_0.isUpperBounded H := by
  obtain ⟨a, ha⟩ := exists_mem_of_ne_empty hH.1.1.1
  refine ⟨impl H a a, impl_mem hH ha ha, fun y hy _ => ?_⟩
  exact (th67 hH ha ha hy).mp (LATTICE3.posetMeet_spec hH.1.1 ha hy).2.1

/-- Mizar `WAYBEL_1:69` (`Th69`): `Top H = a => b ↔ a ≤ b`. -/
theorem th69 {H : RelStr.{u}} (hH : isHeyting H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    YELLOW_0.Top H = impl H a b ↔ ORDERS_2.le H a b := by
  have hub := th68 hH
  have hP := hH.1.2.2
  have htopm : YELLOW_0.Top H ∈ H.carrier := inf_mem (YELLOW_0.th43 hub hP.2.2).1
  constructor
  · intro heq
    have hle : ORDERS_2.le H (YELLOW_0.Top H) (impl H a b) := heq ▸ hP.1 _ htopm
    have h1 := (th67 hH hb ha htopm).mpr hle
    rw [meet_comm hH.1.1 hP.2.2 ha htopm, (th4 hub hP.2.2 ha).1 hH.1.1 hP.2.1 hP.1] at h1
    exact h1
  · intro hab
    have h1 : ORDERS_2.le H (LATTICE3.posetMeet H a (YELLOW_0.Top H)) b := by
      rw [meet_comm hH.1.1 hP.2.2 ha htopm, (th4 hub hP.2.2 ha).1 hH.1.1 hP.2.1 hP.1]; exact hab
    exact hP.2.2 _ _ htopm (impl_mem hH ha hb) ((th67 hH hb ha htopm).mp h1)
      (YELLOW_0.th45 hub hP.2.2 (impl_mem hH ha hb))

/-- Mizar `WAYBEL_1:70`: `Top H = a => a`. -/
theorem th70 {H : RelStr.{u}} (hH : isHeyting H) {a : TarskiSet.{u}} (ha : a ∈ H.carrier) :
    YELLOW_0.Top H = impl H a a :=
  (th69 hH ha ha).mpr (hH.1.2.2.1 a ha)

/-- Mizar `WAYBEL_1:71`: `Top H = a => b ∧ Top H = b => a → a = b`. -/
theorem th71 {H : RelStr.{u}} (hH : isHeyting H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier)
    (h1 : YELLOW_0.Top H = impl H a b) (h2 : YELLOW_0.Top H = impl H b a) : a = b :=
  hH.1.2.2.2.2 a b ha hb ((th69 hH ha hb).mp h1) ((th69 hH hb ha).mp h2)

/-- Mizar `WAYBEL_1:72` (`Th72`): `b ≤ a => b`. -/
theorem th72 {H : RelStr.{u}} (hH : isHeyting H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ORDERS_2.le H b (impl H a b) :=
  (th67 hH hb ha hb).mp (LATTICE3.posetMeet_spec hH.1.1 ha hb).2.2.1

/-- Mizar `WAYBEL_1:73`: `Top H = a => Top H`. -/
theorem th73 {H : RelStr.{u}} (hH : isHeyting H) {a : TarskiSet.{u}} (ha : a ∈ H.carrier) :
    YELLOW_0.Top H = impl H a (YELLOW_0.Top H) :=
  (th69 hH ha (inf_mem (YELLOW_0.th43 (th68 hH) hH.1.2.2.2.2).1)).mpr
    (YELLOW_0.th45 (th68 hH) hH.1.2.2.2.2 ha)

/-- Mizar `WAYBEL_1:74`: `b = Top H => b`. -/
theorem th74 {H : RelStr.{u}} (hH : isHeyting H) {b : TarskiSet.{u}} (hb : b ∈ H.carrier) :
    b = impl H (YELLOW_0.Top H) b := by
  have hub := th68 hH
  have hP := hH.1.2.2
  have htopm : YELLOW_0.Top H ∈ H.carrier := inf_mem (YELLOW_0.th43 hub hP.2.2).1
  have hle1 := th72 hH htopm hb
  have hle2 : ORDERS_2.le H (impl H (YELLOW_0.Top H) b) b := by
    have h := (th67 hH hb htopm (impl_mem hH htopm hb)).mpr (hP.1 _ (impl_mem hH htopm hb))
    rwa [(th4 hub hP.2.2 (impl_mem hH htopm hb)).1 hH.1.1 hP.2.1 hP.1] at h
  exact hP.2.2 _ _ hb (impl_mem hH htopm hb) hle1 hle2

/-- Mizar `WAYBEL_1:Lm5`: modus ponens `a /\ (a => b) ≤ b`. -/
theorem lm5 {H : RelStr.{u}} (hH : isHeyting H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ORDERS_2.le H (LATTICE3.posetMeet H a (impl H a b)) b :=
  (th67 hH hb ha (impl_mem hH ha hb)).mpr (hH.1.2.2.1 _ (impl_mem hH ha hb))

/-- Mizar `WAYBEL_1:75` (`Th75`): contravariance in the first argument of `=>`. -/
theorem th75 {H : RelStr.{u}} (hH : isHeyting H)
    {a b c : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) (hc : c ∈ H.carrier)
    (hab : ORDERS_2.le H a b) :
    ORDERS_2.le H (impl H b c) (impl H a c) := by
  have hbc := impl_mem hH hb hc
  apply (th67 hH hc ha hbc).mp
  exact hH.1.2.2.2.1 _ _ c (meet_mem hH.1.1 ha hbc) (meet_mem hH.1.1 hb hbc) hc
    (th1 hH.1.2.2.2.2 hH.1.2.2.2.1 hH.1.1 ha hb hbc hab) (lm5 hH hb hc)

/-- Mizar `WAYBEL_1:76`: covariance in the second argument of `=>`. -/
theorem th76 {H : RelStr.{u}} (hH : isHeyting H)
    {a b c : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) (hc : c ∈ H.carrier)
    (hbc : ORDERS_2.le H b c) :
    ORDERS_2.le H (impl H a b) (impl H a c) := by
  have hab := impl_mem hH ha hb
  apply (th67 hH hc ha hab).mp
  exact hH.1.2.2.2.1 _ b c (meet_mem hH.1.1 ha hab) hb hc (lm5 hH ha hb) hbc

/-- Mizar `WAYBEL_1:77` (`Th77`): `a /\ (a => b) = a /\ b`. -/
theorem th77 {H : RelStr.{u}} (hH : isHeyting H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    LATTICE3.posetMeet H a (impl H a b) = LATTICE3.posetMeet H a b := by
  have hab := impl_mem hH ha hb
  have hM1 := LATTICE3.posetMeet_spec hH.1.1 ha hab
  have hM2 := LATTICE3.posetMeet_spec hH.1.1 ha hb
  refine hH.1.2.2.2.2 _ _ hM1.1 hM2.1
    (hM2.2.2.2 _ hM1.1 hM1.2.1 (lm5 hH ha hb)) ?_
  rw [meet_comm hH.1.1 hH.1.2.2.2.2 ha hb, meet_comm hH.1.1 hH.1.2.2.2.2 ha hab]
  exact th1 hH.1.2.2.2.2 hH.1.2.2.2.1 hH.1.1 hb hab ha (th72 hH ha hb)

/-- Mizar `WAYBEL_1:78` (`Th78`): `(a \/ b) => c = (a => c) /\ (b => c)`. -/
theorem th78 {H : RelStr.{u}} (hH : isHeyting H)
    {a b c : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) (hc : c ∈ H.carrier) :
    impl H (LATTICE3.posetJoin H a b) c =
      LATTICE3.posetMeet H (impl H a c) (impl H b c) := by
  have hP := hH.1.2.2
  have hJ := LATTICE3.posetJoin_spec hH.1.2.1 ha hb
  have hac := impl_mem hH ha hc
  have hbc := impl_mem hH hb hc
  have hM := LATTICE3.posetMeet_spec hH.1.1 hac hbc
  have hle1 : ORDERS_2.le H (impl H (LATTICE3.posetJoin H a b) c)
      (LATTICE3.posetMeet H (impl H a c) (impl H b c)) :=
    hM.2.2.2 _ (impl_mem hH hJ.1 hc)
      (th75 hH ha hJ.1 hc hJ.2.1) (th75 hH hb hJ.1 hc hJ.2.2.1)
  have hle2 : ORDERS_2.le H (LATTICE3.posetMeet H (impl H a c) (impl H b c))
      (impl H (LATTICE3.posetJoin H a b) c) := by
    apply (th67 hH hc hJ.1 hM.1).mp
    rw [meet_comm hH.1.1 hP.2.2 hJ.1 hM.1, th66 hH _ a b hM.1 ha hb]
    have h1 : ORDERS_2.le H (LATTICE3.posetMeet H (LATTICE3.posetMeet H (impl H a c) (impl H b c)) a) c := by
      rw [meet_comm hH.1.1 hP.2.2 hM.1 ha]
      exact hP.2.1 _ _ c (meet_mem hH.1.1 ha hM.1) (meet_mem hH.1.1 ha hac) hc
        (by rw [meet_comm hH.1.1 hP.2.2 ha hM.1, meet_comm hH.1.1 hP.2.2 ha hac]; exact th1 hP.2.2 hP.2.1 hH.1.1 hM.1 hac ha hM.2.1)
        (lm5 hH ha hc)
    have h2 : ORDERS_2.le H (LATTICE3.posetMeet H (LATTICE3.posetMeet H (impl H a c) (impl H b c)) b) c := by
      rw [meet_comm hH.1.1 hP.2.2 hM.1 hb]
      exact hP.2.1 _ _ c (meet_mem hH.1.1 hb hM.1) (meet_mem hH.1.1 hb hbc) hc
        (by rw [meet_comm hH.1.1 hP.2.2 hb hM.1, meet_comm hH.1.1 hP.2.2 hb hbc]; exact th1 hP.2.2 hP.2.1 hH.1.1 hM.1 hbc hb hM.2.2.1)
        (lm5 hH hb hc)
    exact (LATTICE3.posetJoin_spec hH.1.2.1 (meet_mem hH.1.1 hM.1 ha) (meet_mem hH.1.1 hM.1 hb)).2.2.2 c hc h1 h2
  exact hP.2.2 _ _ (impl_mem hH hJ.1 hc) hM.1 hle1 hle2

/-- Mizar `WAYBEL_1:def 22`: `'not' a = a => Bottom H` (pseudocomplement). -/
noncomputable def neg (H : RelStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  impl H a (YELLOW_0.Bottom H)

theorem neg_mem {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a : TarskiSet.{u}} (ha : a ∈ H.carrier) : neg H a ∈ H.carrier :=
  impl_mem hH ha (sup_mem (YELLOW_0.th42 hlb hH.1.2.2.2.2).1)

/-- Mizar `WAYBEL_1:79`: `'not' a` is the maximum of `{x ∈ H | a /\ x = Bottom H}`. -/
theorem th79 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a : TarskiSet.{u}} (ha : a ∈ H.carrier) :
    isMaximumOf H (neg H a)
      (AXIOMS.sep H.carrier (fun x => LATTICE3.posetMeet H a x = YELLOW_0.Bottom H)) := by
  have hP := hH.1.2.2
  have hbotm : YELLOW_0.Bottom H ∈ H.carrier := sup_mem (YELLOW_0.th42 hlb hP.2.2).1
  have hna := neg_mem hH hlb ha
  have hna_in : neg H a ∈ AXIOMS.sep H.carrier (fun x => LATTICE3.posetMeet H a x = YELLOW_0.Bottom H) :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hna, hP.2.2 _ _ (meet_mem hH.1.1 ha hna) hbotm
      (lm5 hH ha hbotm) (YELLOW_0.th44 hlb hP.2.2 (meet_mem hH.1.1 ha hna))⟩
  have hres := (YELLOW_0.th30 hP.2.2 hna _).mpr
    ⟨fun x hx hxS => by
      have heq : LATTICE3.posetMeet H a x = YELLOW_0.Bottom H := ((AXIOMS.sep_iff _ _ _).mp hxS).2
      exact (th67 hH hbotm ha hx).mp (by rw [heq]; exact hP.1 _ hbotm),
     fun b _ hb => hb _ hna hna_in⟩
  exact ⟨hres.2, hres.1, hres.1 ▸ hna_in⟩

/-- Mizar `WAYBEL_1:80` (`Th80`): `'not' (Bottom H) = Top H` and `'not' (Top H) = Bottom H`. -/
theorem th80 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H) :
    neg H (YELLOW_0.Bottom H) = YELLOW_0.Top H ∧ neg H (YELLOW_0.Top H) = YELLOW_0.Bottom H := by
  have hbotm : YELLOW_0.Bottom H ∈ H.carrier := sup_mem (YELLOW_0.th42 hlb hH.1.2.2.2.2).1
  exact ⟨(th70 hH hbotm).symm, (th74 hH hbotm).symm⟩

/-- Mizar `WAYBEL_1:81`: `b ≤ 'not' a ↔ a ≤ 'not' b`. -/
theorem th81 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ORDERS_2.le H b (neg H a) ↔ ORDERS_2.le H a (neg H b) := by
  have hbotm : YELLOW_0.Bottom H ∈ H.carrier := sup_mem (YELLOW_0.th42 hlb hH.1.2.2.2.2).1
  unfold neg
  rw [← th67 hH hbotm ha hb, ← th67 hH hbotm hb ha, meet_comm hH.1.1 hH.1.2.2.2.2 ha hb]

/-- Mizar `WAYBEL_1:82` (`Th82`): `b ≤ 'not' a ↔ a /\ b = Bottom H`. -/
theorem th82 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ORDERS_2.le H b (neg H a) ↔ LATTICE3.posetMeet H a b = YELLOW_0.Bottom H := by
  have hP := hH.1.2.2
  have hbotm : YELLOW_0.Bottom H ∈ H.carrier := sup_mem (YELLOW_0.th42 hlb hP.2.2).1
  unfold neg
  rw [← th67 hH hbotm ha hb]
  exact ⟨fun h => hP.2.2 _ _ (meet_mem hH.1.1 ha hb) hbotm h (YELLOW_0.th44 hlb hP.2.2 (meet_mem hH.1.1 ha hb)),
    fun h => by rw [h]; exact hP.1 _ hbotm⟩

/-- Mizar `WAYBEL_1:83`: `a ≤ b → 'not' b ≤ 'not' a`. -/
theorem th83 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) (hab : ORDERS_2.le H a b) :
    ORDERS_2.le H (neg H b) (neg H a) :=
  th75 hH ha hb (sup_mem (YELLOW_0.th42 hlb hH.1.2.2.2.2).1) hab

/-- Mizar `WAYBEL_1:84`: De Morgan law `'not' (a \/ b) = 'not' a /\ 'not' b`. -/
theorem th84 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    neg H (LATTICE3.posetJoin H a b) = LATTICE3.posetMeet H (neg H a) (neg H b) :=
  th78 hH ha hb (sup_mem (YELLOW_0.th42 hlb hH.1.2.2.2.2).1)

/-- Mizar `WAYBEL_1:85`: `'not' a \/ 'not' b ≤ 'not' (a /\ b)`. -/
theorem th85 {H : RelStr.{u}} (hH : isHeyting H) (hlb : YELLOW_0.isLowerBounded H)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ORDERS_2.le H (LATTICE3.posetJoin H (neg H a) (neg H b)) (neg H (LATTICE3.posetMeet H a b)) := by
  have hM := LATTICE3.posetMeet_spec hH.1.1 ha hb
  have hJ := LATTICE3.posetJoin_spec hH.1.2.1 (neg_mem hH hlb ha) (neg_mem hH hlb hb)
  exact hJ.2.2.2 _ (neg_mem hH hlb hM.1)
    (th83 hH hlb hM.1 ha hM.2.1) (th83 hH hlb hM.1 hb hM.2.2.1)

/-- Mizar `WAYBEL_1:def 23` (`Def23`): `y is_a_complement_of x`. -/
def isComplementOf (L : RelStr.{u}) (y x : TarskiSet.{u}) : Prop :=
  LATTICE3.posetJoin L x y = YELLOW_0.Top L ∧ LATTICE3.posetMeet L x y = YELLOW_0.Bottom L

/-- Mizar `WAYBEL_1:def 24` (`Def24`): `L is complemented`. -/
def isComplemented (L : RelStr.{u}) : Prop :=
  ∀ x, x ∈ L.carrier → ∃ y, y ∈ L.carrier ∧ isComplementOf L y x

/-- Cluster registration: `BoolePoset X` is complemented. -/
theorem BoolePoset_isComplemented (X : TarskiSet.{u}) :
    isComplemented (YELLOW_1.BoolePoset X) := by
  intro x hx
  have hbne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
    rw [h] at h0; exact not_mem_empty ∅ h0
  rw [YELLOW_1.th4 X] at hx ⊢
  have hxsub : x ⊆ X := (ZFMISC_1.def1 X x).mp hx
  have hy : X \ x ∈ (YELLOW_1.InclPoset (ZFMISC_1.bool X)).carrier :=
    (ZFMISC_1.def1 X _).mpr XBOOLE_1.th36
  have hXmem : X ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X X).mpr (fun _ h => h)
  have h0mem : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
  have hP := YELLOW_1.InclPoset_poset (ZFMISC_1.bool X)
  have htop : YELLOW_0.Top (YELLOW_1.InclPoset (ZFMISC_1.bool X)) = X :=
    ((YELLOW_0.th31 hP.2.2 hXmem ∅).mpr
      ⟨fun _ _ h => (not_mem_empty _ h).elim,
       fun b hb _ => YELLOW_1.InclPoset_le.mpr ⟨hb, hXmem, (ZFMISC_1.def1 X b).mp hb⟩⟩).1.symm
  have hbot : YELLOW_0.Bottom (YELLOW_1.InclPoset (ZFMISC_1.bool X)) = (∅ : TarskiSet.{u}) :=
    ((YELLOW_0.th30 hP.2.2 h0mem ∅).mpr
      ⟨fun _ _ h => (not_mem_empty _ h).elim,
       fun b hb _ => YELLOW_1.InclPoset_le.mpr ⟨h0mem, hb, XBOOLE_1.th2⟩⟩).1.symm
  have hunion : x ∪ (X \ x) = X := (XBOOLE_1.th45 hxsub).symm
  have hinter : x ∩ (X \ x) = (∅ : TarskiSet.{u}) :=
    TARSKI.extensionality fun w =>
      ⟨fun hw => let ⟨hwx, hwd⟩ := (XBOOLE_0.def4 _ _ w).mp hw
        (((XBOOLE_0.def5 X x w).mp hwd).2 hwx).elim,
       fun hw => (not_mem_empty w hw).elim⟩
  have hux : x ∪ (X \ x) ∈ ZFMISC_1.bool X := by rw [hunion]; exact hXmem
  have hix : x ∩ (X \ x) ∈ ZFMISC_1.bool X := by rw [hinter]; exact h0mem
  refine ⟨X \ x, hy, ?_, ?_⟩
  · rw [YELLOW_1.th8 hbne hx hy hux, hunion, htop]
  · rw [YELLOW_1.th9 hbne hx hy hix, hinter, hbot]

/-- Mizar `WAYBEL_1:Lm6`. -/
theorem lm6 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hb : YELLOW_0.isBounded L)
    (hdist : isDistributive L) (hcomp : isComplemented L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    ∃ x', x' ∈ L.carrier ∧ ∀ y, y ∈ L.carrier →
      ORDERS_2.le L (LATTICE3.posetMeet L (LATTICE3.posetJoin L y x') x) y ∧
      ORDERS_2.le L y (LATTICE3.posetJoin L (LATTICE3.posetMeet L y x) x') := by
  have hP := hL.2.2
  obtain ⟨x', hx', hcx⟩ := hcomp x hx
  refine ⟨x', hx', fun y hy => ⟨?_, ?_⟩⟩
  · rw [meet_comm hL.1 hP.2.2 (join_mem hL.2.1 hy hx') hx, hdist x y x' hx hy hx',
      hcx.2, join_comm hL.2.1 hP.2.2 (meet_mem hL.1 hx hy) (show YELLOW_0.Bottom L ∈ L.carrier from sup_mem (YELLOW_0.th42 hb.1 hP.2.2).1),
      (th3 hb.1 hP.2.2 (meet_mem hL.1 hx hy)).2 hL.2.1 hP.1 hP.2.1]
    exact (LATTICE3.posetMeet_spec hL.1 hx hy).2.2.1
  · rw [join_comm hL.2.1 hP.2.2 (meet_mem hL.1 hy hx) hx',
      (th5 hL).mp hdist x' y x hx' hy hx,
      join_comm hL.2.1 hP.2.2 hx' hx, hcx.1,
      meet_comm hL.1 hP.2.2 (join_mem hL.2.1 hx' hy) (show YELLOW_0.Top L ∈ L.carrier from inf_mem (YELLOW_0.th43 hb.2 hP.2.2).1),
      (th4 hb.2 hP.2.2 (join_mem hL.2.1 hx' hy)).1 hL.1 hP.2.1 hP.1]
    exact (LATTICE3.posetJoin_spec hL.2.1 hx' hy).2.2.1

/-- Mizar `WAYBEL_1:Lm7`. -/
theorem lm7 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hb : YELLOW_0.isBounded L)
    (h : ∀ x, x ∈ L.carrier → ∃ x', x' ∈ L.carrier ∧ ∀ y, y ∈ L.carrier →
      ORDERS_2.le L (LATTICE3.posetMeet L (LATTICE3.posetJoin L y x') x) y ∧
      ORDERS_2.le L y (LATTICE3.posetJoin L (LATTICE3.posetMeet L y x) x')) :
    isHeyting L ∧ ∀ x, x ∈ L.carrier → neg L (neg L x) = x := by
  have hP := hL.2.2
  have hSne := hL.1.1
  have hHey : isHeyting L := by
    refine ⟨hL, ?_⟩
    apply (th62 ⟨hL.1, hP⟩).mpr
    intro x t hx ht
    obtain ⟨x', hx', hxx'⟩ := h x hx
    let s0 := LATTICE3.posetJoin L t x'
    have hs0m : s0 ∈ L.carrier := join_mem hL.2.1 ht hx'
    have hs0_in : s0 ∈ AXIOMS.sep L.carrier (fun s => ORDERS_2.le L (LATTICE3.posetMeet L x s) t) := by
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hs0m, ?_⟩
      rw [meet_comm hL.1 hP.2.2 hx hs0m]
      exact (hxx' t ht).1
    have hsup := (YELLOW_0.th30 hP.2.2 hs0m _).mpr
      ⟨fun s hs hsS => by
        have hxs_le_t : ORDERS_2.le L (LATTICE3.posetMeet L s x) t := by
          rw [meet_comm hL.1 hP.2.2 hs hx]; exact ((AXIOMS.sep_iff _ _ _).mp hsS).2
        exact hP.2.1 s (LATTICE3.posetJoin L (LATTICE3.posetMeet L s x) x') s0
          hs (join_mem hL.2.1 (meet_mem hL.1 hs hx) hx') hs0m
          (hxx' s hs).2 (th2 hP.2.2 hP.2.1 hL.2.1 (meet_mem hL.1 hs hx) ht hx' hxs_le_t),
       fun b _ hbu => hbu s0 hs0m hs0_in⟩
    exact ⟨hsup.2, hsup.1 ▸ hs0_in⟩
  refine ⟨hHey, fun x hx => ?_⟩
  have hbotm : YELLOW_0.Bottom L ∈ L.carrier := sup_mem (YELLOW_0.th42 hb.1 hP.2.2).1
  obtain ⟨x', hx', hxx'⟩ := h x hx
  have hx'_le_nx : ORDERS_2.le L x' (neg L x) := by
    apply (th67 hHey hbotm hx hx').mp
    have h1 := (hxx' (YELLOW_0.Bottom L) hbotm).1
    rw [(th3 hb.1 hP.2.2 hx').2 hL.2.1 hP.1 hP.2.1, meet_comm hL.1 hP.2.2 hx' hx] at h1
    exact h1
  have hnx_le_x' : ORDERS_2.le L (neg L x) x' := by
    have hna := neg_mem hHey hb.1 hx
    have h1 := (hxx' (neg L x) hna).2
    have h2 : LATTICE3.posetMeet L (neg L x) x = YELLOW_0.Bottom L := by
      rw [meet_comm hL.1 hP.2.2 hna hx]
      exact (th82 hHey hb.1 hx hna).mp (hP.1 _ hna)
    rw [h2, (th3 hb.1 hP.2.2 hx').2 hL.2.1 hP.1 hP.2.1] at h1
    exact h1
  have hnx_eq_x' : neg L x = x' := hP.2.2 _ _ (neg_mem hHey hb.1 hx) hx' hnx_le_x' hx'_le_nx
  have hx_le_nnx : ORDERS_2.le L x (neg L (neg L x)) :=
    (th81 hHey hb.1 (neg_mem hHey hb.1 hx) hx).mpr (hP.1 _ (neg_mem hHey hb.1 hx))
  have hnnx_le_x : ORDERS_2.le L (neg L (neg L x)) x := by
    have hnnx := neg_mem hHey hb.1 (neg_mem hHey hb.1 hx)
    have h1 := (hxx' (neg L (neg L x)) hnnx).1
    have h2 : LATTICE3.posetMeet L (neg L (neg L x)) x' = YELLOW_0.Bottom L := by
      rw [← hnx_eq_x', meet_comm hL.1 hP.2.2 hnnx (neg_mem hHey hb.1 hx)]
      exact (th82 hHey hb.1 (neg_mem hHey hb.1 hx) hnnx).mp (hP.1 _ hnnx)
    -- Use distributivity of Heyting algebra: nnx = nnx / (x / x') = (nnx / x) / (nnx / x') = nnx / x <= x
    have htop_xx' : LATTICE3.posetJoin L x x' = YELLOW_0.Top L := by
      have htopm : YELLOW_0.Top L ∈ L.carrier := inf_mem (YELLOW_0.th43 hb.2 hP.2.2).1
      have ht1 := (hxx' (YELLOW_0.Top L) htopm).2
      rw [(th4 hb.2 hP.2.2 hx).1 hL.1 hP.2.1 hP.1] at ht1
      exact hP.2.2 _ _ (join_mem hL.2.1 hx hx') htopm
        (YELLOW_0.th45 hb.2 hP.2.2 (join_mem hL.2.1 hx hx')) ht1
    have h3 : LATTICE3.posetMeet L (neg L (neg L x)) (LATTICE3.posetJoin L x x') = neg L (neg L x) := by
      rw [htop_xx', meet_comm hL.1 hP.2.2 hnnx (show YELLOW_0.Top L ∈ L.carrier from inf_mem (YELLOW_0.th43 hb.2 hP.2.2).1),
        (th4 hb.2 hP.2.2 hnnx).1 hL.1 hP.2.1 hP.1]
    rw [← h3, th66 hHey _ x x' hnnx hx hx', h2,
      join_comm hL.2.1 hP.2.2 (meet_mem hL.1 hnnx hx) hbotm,
      (th3 hb.1 hP.2.2 (meet_mem hL.1 hnnx hx)).2 hL.2.1 hP.1 hP.2.1]
    exact (LATTICE3.posetMeet_spec hL.1 hnnx hx).2.2.1
  exact hP.2.2 _ _ (neg_mem hHey hb.1 (neg_mem hHey hb.1 hx)) hx hnnx_le_x hx_le_nnx

/-- Mizar `WAYBEL_1:86` (`Th86`): in a Heyting algebra with double negation, `'not' x` is a complement of `x`. -/
theorem th86 {L : RelStr.{u}} (hb : YELLOW_0.isBounded L)
    (hH : isHeyting L) (hdn : ∀ x, x ∈ L.carrier → neg L (neg L x) = x)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isComplementOf L (neg L x) x := by
  have hP := hH.1.2.2
  have hnx := neg_mem hH hb.1 hx
  have hmeet : LATTICE3.posetMeet L x (neg L x) = YELLOW_0.Bottom L :=
    (th82 hH hb.1 hx hnx).mp (hP.1 _ hnx)
  have hjoin : LATTICE3.posetJoin L x (neg L x) = YELLOW_0.Top L := by
    have h1 := th84 hH hb.1 hx hnx
    rw [hdn x hx, meet_comm hH.1.1 hP.2.2 hnx hx, hmeet] at h1
    have h2 : neg L (neg L (LATTICE3.posetJoin L x (neg L x))) = YELLOW_0.Top L := by
      rw [h1]; exact (th80 hH hb.1).1
    rwa [hdn _ (join_mem hH.1.2.1 hx hnx)] at h2
  exact ⟨hjoin, hmeet⟩

/-- Mizar `WAYBEL_1:87` (`Th87`): a bounded lattice is distributive & complemented iff Heyting with `'not' 'not' x = x`. -/
theorem th87 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hb : YELLOW_0.isBounded L) :
    (isDistributive L ∧ isComplemented L) ↔
      (isHeyting L ∧ ∀ x, x ∈ L.carrier → neg L (neg L x) = x) := by
  constructor
  · rintro ⟨hdist, hcomp⟩
    exact lm7 hL hb (fun x hx => lm6 hL hb hdist hcomp hx)
  · rintro ⟨hH, hdn⟩
    exact ⟨th66 hH, fun x hx => ⟨neg L x, neg_mem hH hb.1 hx, th86 hb hH hdn hx⟩⟩

/-- Mizar `WAYBEL_1:def 25` (`Def25`): `B is Boolean`. -/
def isBoolean (B : RelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE B ∧ YELLOW_0.isBounded B ∧ isDistributive B ∧ isComplemented B

/-- Cluster registration: every Boolean lattice is Heyting. -/
theorem Boolean_isHeyting {B : RelStr.{u}} (hB : isBoolean B) : isHeyting B :=
  ((th87 hB.1 hB.2.1).mp hB.2.2).1

/-- Cluster registration: `BoolePoset ∅` is a strict non-empty Boolean (hence Heyting) lattice. -/
theorem BoolePoset_isBoolean (X : TarskiSet.{u}) : isBoolean (YELLOW_1.BoolePoset X) := by
  have hP := YELLOW_1.InclPoset_poset (ZFMISC_1.bool X)
  have hbne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
    rw [h] at h0; exact not_mem_empty ∅ h0
  have hI : LATTICE3.withInfima (YELLOW_1.BoolePoset X) := by
    rw [YELLOW_1.th4 X]
    refine ⟨hbne, fun a b ha hb => ?_⟩
    have hab : a ∩ b ∈ ZFMISC_1.bool X :=
      (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th1 XBOOLE_1.th17 ((ZFMISC_1.def1 X a).mp ha))
    refine ⟨a ∩ b, hab, YELLOW_1.InclPoset_le.mpr ⟨hab, ha, XBOOLE_1.th17⟩,
      YELLOW_1.InclPoset_le.mpr ⟨hab, hb, fun w hw => ((XBOOLE_0.def4 a b w).mp hw).2⟩,
      fun c hc hca hcb => YELLOW_1.InclPoset_le.mpr ⟨hc, hab, fun w hw =>
        (XBOOLE_0.def4 a b w).mpr ⟨(YELLOW_1.InclPoset_le.mp hca).2.2 w hw,
          (YELLOW_1.InclPoset_le.mp hcb).2.2 w hw⟩⟩⟩
  have hS : LATTICE3.withSuprema (YELLOW_1.BoolePoset X) := by
    rw [YELLOW_1.th4 X]
    refine ⟨hbne, fun a b ha hb => ?_⟩
    have hab : a ∪ b ∈ ZFMISC_1.bool X :=
      (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th8 ((ZFMISC_1.def1 X a).mp ha) ((ZFMISC_1.def1 X b).mp hb))
    refine ⟨a ∪ b, hab, YELLOW_1.InclPoset_le.mpr ⟨ha, hab, XBOOLE_1.th7⟩,
      YELLOW_1.InclPoset_le.mpr ⟨hb, hab, fun w hw => (XBOOLE_0.def3 a b w).mpr (Or.inr hw)⟩,
      fun c hc hac hbc => YELLOW_1.InclPoset_le.mpr ⟨hab, hc, XBOOLE_1.th8
        (YELLOW_1.InclPoset_le.mp hac).2.2 (YELLOW_1.InclPoset_le.mp hbc).2.2⟩⟩
  have hB : YELLOW_0.isBounded (YELLOW_1.BoolePoset X) := by
    rw [YELLOW_1.th4 X]
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
    have hX : X ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X X).mpr (fun _ h => h)
    exact ⟨⟨∅, h0, fun a ha _ => YELLOW_1.InclPoset_le.mpr ⟨h0, ha, XBOOLE_1.th2⟩⟩,
           ⟨X, hX, fun a ha _ => YELLOW_1.InclPoset_le.mpr ⟨ha, hX, (ZFMISC_1.def1 X a).mp ha⟩⟩⟩
  exact ⟨⟨hI, hS, YELLOW_1.th4 X ▸ hP⟩, hB, BoolePoset_isDistributive X, BoolePoset_isComplemented X⟩

end WAYBEL_1
