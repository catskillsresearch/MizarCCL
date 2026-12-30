module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDERS_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.CLASSES1
public import MizarCCL.VALUED_1

@[expose] public section

/-!
# EQREL_1: Equivalence Relations and Partitions

Translation of Mizar MML article `EQREL_1` (index 83 in `mizarccl_translation_order.yaml`)
into pure `TarskiSet` Lean 4.

## Coverage
- Definitions: `nabla` (`def1`), `isTolerance`, `isEquivalenceRelation`, `eqJoin` (`def2`),
  `Class` (synonym for `RELAT_1.im`), `Classes` (`def3`), `isPartition` (`def4`),
  `SmallestPartition` (`def5`), `EqClass` (`def6`), `isFamilyClass`,
  `isPartitionMembered` (`def7`), `isPartFamily`, `Intersection` (`def8`), `proj` (`def9`).
- Local lemmas `lm1`, `lm2`, `lm3`, scheme `sch_ExEqRel`, cluster registrations.
- All 70 theorems (`th1`–`th70`, 0 canceled).
-/

namespace EQREL_1

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem subset_refl (A : TarskiSet.{u}) : A ⊆ A := fun _ hx => hx

private theorem mem_sep_iff {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ CLASSES1.sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (CLASSES1.sep_exists X P) x

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ORDINAL1.def11.2.1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem sub_isNatural {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (h : k ≤ᵉ n) : ORDINAL1.isNatural (n -ᶜ k) :=
  (ORDINAL1.def12 _).mpr (NAT_1.th21 hk hn h)


private theorem mem_dom_iff (R x : TarskiSet.{u}) : x ∈ RELAT_1.dom R ↔ ∃ y, TARSKI.pair x y ∈ R :=
  RELAT_1.dom_iff R x

private theorem mem_rng_iff (R y : TarskiSet.{u}) : y ∈ RELAT_1.rng R ↔ ∃ x, TARSKI.pair x y ∈ R :=
  RELAT_1.rng_iff R y

private theorem mem_image_iff (R X y : TarskiSet.{u}) :
    y ∈ RELAT_1.image R X ↔ ∃ x, x ∈ X ∧ TARSKI.pair x y ∈ R := by
  rw [RELAT_1.def13]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

private theorem mem_invimage_iff (R Y x : TarskiSet.{u}) :
    x ∈ RELAT_1.invimage R Y ↔ ∃ y, y ∈ Y ∧ TARSKI.pair x y ∈ R := by
  rw [RELAT_1.def14]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩

private theorem relOf_isRelation {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.isRelation R := fun z hz =>
  let ⟨a, b, _, _, hab⟩ := (ZFMISC_1.def2 X Y z).mp (hR z hz)
  ⟨a, b, hab⟩


private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h0
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ h1)

private theorem nat_lt_imp_add_one_le {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (h : i <ᵉ j) :
    i +ᶜ FUNCT_3.one ≤ᵉ j := by
  rcases NAT_1.th6 hj with rfl | ⟨k, hk, rfl⟩
  · have h0 : i = ∅ := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal zero_isNatural) h.1 (NAT_1.th2 hi)
    exact (h.2 h0).elim
  · have hle : i ≤ᵉ k := (NAT_1.th13 hi hk).mp h
    exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal hk) (nat_isReal one_isNatural)).mp hle

private theorem th7_right {A B : TarskiSet.{u}} : B ⊆ A ∪ B :=
  fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inr hx)

/-! ## `nabla`, `Tolerance`, `Equivalence_Relation`, `Th1`–`Th17`, `ExEqRel` -/

/-- `EQREL_1:def 1` — Total relation `nabla X = [:X, X:]`. -/
noncomputable def nabla (X : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product X X

theorem nabla_isRelationOf (X : TarskiSet.{u}) : RELSET_1.isRelationOf (nabla X) X X :=
  subset_refl _

theorem nabla_isTotal (X : TarskiSet.{u}) : PARTFUN1.isTotal (nabla X) X := by
  unfold PARTFUN1.isTotal nabla
  apply eq_of_sub
  · intro x hx
    obtain ⟨y, hxy⟩ := (mem_dom_iff (ZFMISC_1.product X X) x).mp hx
    exact (ZFMISC_1.th87.mp hxy).1
  · intro x hx
    exact (mem_dom_iff (ZFMISC_1.product X X) x).mpr ⟨x, ZFMISC_1.th87.mpr ⟨hx, hx⟩⟩

theorem nabla_field (X : TarskiSet.{u}) : RELAT_1.field (nabla X) = X := by
  apply eq_of_sub
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
    · obtain ⟨y, hxy⟩ := (mem_dom_iff _ x).mp hd; exact (ZFMISC_1.th87.mp hxy).1
    · obtain ⟨y, hyx⟩ := (mem_rng_iff _ x).mp hr; exact (ZFMISC_1.th87.mp hyx).2
  · intro x hx
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl (by rw [nabla_isTotal X]; exact hx))

theorem nabla_isReflexive (X : TarskiSet.{u}) : RELAT_2.isReflexive (nabla X) := by
  intro x hx
  rw [nabla_field] at hx
  exact ZFMISC_1.th87.mpr ⟨hx, hx⟩

/-- `EQREL_1:1` (`Th1`) — `nabla X ∪ R1 = nabla X`. -/
theorem th1 {X R1 : TarskiSet.{u}} (hR1 : RELSET_1.isRelationOf R1 X X) :
    nabla X ∪ R1 = nabla X := by
  rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th12 hR1

/-- `EQREL_1:2` (`Th2`) — `id X` is reflexive, symmetric, and transitive in `X`. -/
theorem th2 (X : TarskiSet.{u}) :
    RELAT_2.isReflexiveIn (RELAT_1.id X) X ∧
    RELAT_2.isSymmetricIn (RELAT_1.id X) X ∧
    RELAT_2.isTransitiveIn (RELAT_1.id X) X := by
  refine ⟨fun x hx => (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩,
    fun x y _ _ hxy => ?_, fun x y z _ _ _ hxy hyz => ?_⟩
  · have ⟨hx, heq⟩ := (RELAT_1.def10 X x y).mp hxy
    exact (RELAT_1.def10 X y x).mpr ⟨heq ▸ hx, heq.symm⟩
  · have ⟨hx, e1⟩ := (RELAT_1.def10 X x y).mp hxy
    have ⟨_, e2⟩ := (RELAT_1.def10 X y z).mp hyz
    exact (RELAT_1.def10 X x z).mpr ⟨hx, e1.trans e2⟩

/-- `EQREL_1` — Mode `Tolerance of X`: total, reflexive, symmetric `Relation of X`. -/
def isTolerance (X R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R X X ∧ PARTFUN1.isTotal R X ∧ RELAT_2.isReflexive R ∧ RELAT_2.isSymmetric R

/-- `EQREL_1` — Mode `Equivalence_Relation of X`: total, symmetric, transitive `Relation of X`. -/
def isEquivalenceRelation (X R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R X X ∧ PARTFUN1.isTotal R X ∧ RELAT_2.isSymmetric R ∧ RELAT_2.isTransitive R

/-- `EQREL_1:lm 1` — `[x, y] ∈ R → x ∈ X ∧ y ∈ X`. -/
theorem lm1 {X R x y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X) (h : TARSKI.pair x y ∈ R) :
    x ∈ X ∧ y ∈ X :=
  ZFMISC_1.th87.mp (hR _ h)

/-- `EQREL_1:3` (`Th3`) — `id X` is an `Equivalence_Relation of X`. -/
theorem th3 (X : TarskiSet.{u}) : isEquivalenceRelation X (RELAT_1.id X) := by
  have hrel : RELSET_1.isRelationOf (RELAT_1.id X) X X := fun z hz => by
    obtain ⟨a, b, rfl⟩ := (FUNCT_1.id_isFunction X).1 z hz
    have ⟨ha, hab⟩ := (RELAT_1.def10 X a b).mp hz
    exact ZFMISC_1.th87.mpr ⟨ha, hab ▸ ha⟩
  have hdom : PARTFUN1.isTotal (RELAT_1.id X) X := RELAT_1.th45.1
  have hfld : RELAT_1.field (RELAT_1.id X) = X := by
    unfold RELAT_1.field; rw [RELAT_1.th45.1, RELAT_1.th45.2]
    exact eq_of_sub (XBOOLE_1.th8 (subset_refl X) (subset_refl X)) XBOOLE_1.th7
  refine ⟨hrel, hdom, ?_, ?_⟩
  · unfold RELAT_2.isSymmetric; rw [hfld]; exact (th2 X).2.1
  · unfold RELAT_2.isTransitive; rw [hfld]; exact (th2 X).2.2

/-- `EQREL_1:4` (`Th4`) — `nabla X` is an `Equivalence_Relation of X`. -/
theorem th4 (X : TarskiSet.{u}) : isEquivalenceRelation X (nabla X) :=
  ⟨nabla_isRelationOf X, nabla_isTotal X,
   fun _ _ hx hy _ => by rw [nabla_field] at hx hy; exact ZFMISC_1.th87.mpr ⟨hy, hx⟩,
   fun _ _ _ hx _ hz _ _ => by rw [nabla_field] at hx hz; exact ZFMISC_1.th87.mpr ⟨hx, hz⟩⟩

theorem field_eq_of_total {X R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X) (ht : PARTFUN1.isTotal R X) :
    RELAT_1.field R = X := by
  apply eq_of_sub
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
    · exact ht ▸ hd
    · obtain ⟨y, hyx⟩ := (mem_rng_iff R x).mp hr; exact (lm1 hR hyx).2
  · intro x hx
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl (ht ▸ hx))

theorem isEquivalenceRelation_isReflexive {X R : TarskiSet.{u}} (hE : isEquivalenceRelation X R) :
    RELAT_2.isReflexive R := by
  intro x hx
  have hxX : x ∈ X := field_eq_of_total hE.1 hE.2.1 ▸ hx
  obtain ⟨y, hxy⟩ := (mem_dom_iff R x).mp (hE.2.1 ▸ hxX)
  have hyF : y ∈ RELAT_1.field R := (XBOOLE_0.def3 _ _ y).mpr (Or.inr ((mem_rng_iff R y).mpr ⟨x, hxy⟩))
  exact hE.2.2.2 x y x hx hyF hx hxy (hE.2.2.1 x y hx hyF hxy)

theorem isEquivalenceRelation_isTolerance {X R : TarskiSet.{u}} (hE : isEquivalenceRelation X R) :
    isTolerance X R :=
  ⟨hE.1, hE.2.1, isEquivalenceRelation_isReflexive hE, hE.2.2.1⟩

/-- `EQREL_1:5` (`Th5`) — For total reflexive `R` on `X`, `x ∈ X → [x, x] ∈ R`. -/
theorem th5 {X R x : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (ht : PARTFUN1.isTotal R X) (href : RELAT_2.isReflexive R) (hx : x ∈ X) :
    TARSKI.pair x x ∈ R :=
  href x (field_eq_of_total hR ht ▸ hx)

/-- `EQREL_1:6` (`Th6`) — For total symmetric `R` on `X`, `[x, y] ∈ R → [y, x] ∈ R`. -/
theorem th6 {X R x y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (ht : PARTFUN1.isTotal R X) (hsym : RELAT_2.isSymmetric R) (h : TARSKI.pair x y ∈ R) :
    TARSKI.pair y x ∈ R := by
  have ⟨hx, hy⟩ := lm1 hR h
  exact hsym x y (field_eq_of_total hR ht ▸ hx) (field_eq_of_total hR ht ▸ hy) h

/-- `EQREL_1:7` (`Th7`) — For total transitive `R` on `X`, `[x, y] ∈ R ∧ [y, z] ∈ R → [x, z] ∈ R`. -/
theorem th7 {X R x y z : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (ht : PARTFUN1.isTotal R X) (htr : RELAT_2.isTransitive R)
    (h1 : TARSKI.pair x y ∈ R) (h2 : TARSKI.pair y z ∈ R) :
    TARSKI.pair x z ∈ R := by
  have ⟨hx, hy⟩ := lm1 hR h1
  have ⟨_, hz⟩ := lm1 hR h2
  have hf := field_eq_of_total hR ht
  exact htr x y z (hf ▸ hx) (hf ▸ hy) (hf ▸ hz) h1 h2

/-- `EQREL_1:8` (`Th8`) — A total reflexive relation on a non-empty `X` is non-empty. -/
theorem th8 {X R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (ht : PARTFUN1.isTotal R X) (href : RELAT_2.isReflexive R) (hne : ∃ x, x ∈ X) :
    R ≠ ∅ := by
  obtain ⟨x, hx⟩ := hne
  intro h0
  exact (XBOOLE_0.empty_iff _).mp (h0 ▸ th5 hR ht href hx)

/-- `EQREL_1:9` (`Th9`) — `R is Equivalence_Relation of X ↔ R is reflexive, symmetric, transitive ∧ field R = X`. -/
theorem th9 {X R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X) :
    isEquivalenceRelation X R ↔
      RELAT_2.isReflexive R ∧ RELAT_2.isSymmetric R ∧ RELAT_2.isTransitive R ∧ RELAT_1.field R = X := by
  constructor
  · intro hE
    exact ⟨isEquivalenceRelation_isReflexive hE, hE.2.2.1, hE.2.2.2, field_eq_of_total hE.1 hE.2.1⟩
  · rintro ⟨href, hsym, htr, hfld⟩
    have ht : PARTFUN1.isTotal R X := by
      apply eq_of_sub
      · intro x hx
        obtain ⟨y, hxy⟩ := (mem_dom_iff R x).mp hx; exact (lm1 hR hxy).1
      · intro x hx
        exact (mem_dom_iff R x).mpr ⟨x, href x (hfld ▸ hx)⟩
    exact ⟨hR, ht, hsym, htr⟩

/-- `EQREL_1` redefinition — Intersection of two equivalence relations on `X` is an equivalence relation on `X`. -/
theorem inter_isEquivalenceRelation {X E1 E2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X E1) (h2 : isEquivalenceRelation X E2) :
    isEquivalenceRelation X (E1 ∩ E2) := by
  have hrel : RELSET_1.isRelationOf (E1 ∩ E2) X X := XBOOLE_1.th1 XBOOLE_1.th17 h1.1
  have ht : PARTFUN1.isTotal (E1 ∩ E2) X := by
    apply eq_of_sub
    · intro x hx; obtain ⟨y, hxy⟩ := (mem_dom_iff _ x).mp hx; exact (lm1 hrel hxy).1
    · intro x hx
      refine (mem_dom_iff _ x).mpr ⟨x, (XBOOLE_0.def4 _ _ _).mpr
        ⟨th5 h1.1 h1.2.1 (isEquivalenceRelation_isReflexive h1) hx,
         th5 h2.1 h2.2.1 (isEquivalenceRelation_isReflexive h2) hx⟩⟩
  refine ⟨hrel, ht, fun x y _ _ hxy => ?_, fun x y z _ _ _ hxy hyz => ?_⟩
  · have ⟨a, b⟩ := (XBOOLE_0.def4 _ _ _).mp hxy
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨th6 h1.1 h1.2.1 h1.2.2.1 a, th6 h2.1 h2.2.1 h2.2.2.1 b⟩
  · have ⟨a1, b1⟩ := (XBOOLE_0.def4 _ _ _).mp hxy
    have ⟨a2, b2⟩ := (XBOOLE_0.def4 _ _ _).mp hyz
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨th7 h1.1 h1.2.1 h1.2.2.2 a1 a2, th7 h2.1 h2.2.1 h2.2.2.2 b1 b2⟩

/-- `EQREL_1:10` (`Th10`) — `id X ∩ EqR = id X`. -/
theorem th10 {X EqR : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) :
    RELAT_1.id X ∩ EqR = RELAT_1.id X := by
  apply eq_of_sub XBOOLE_1.th17
  intro z hz
  obtain ⟨a, b, rfl⟩ := (FUNCT_1.id_isFunction X).1 z hz
  have ⟨ha, hab⟩ := (RELAT_1.def10 X a b).mp hz
  rw [← hab] at hz ⊢
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hz, th5 hE.1 hE.2.1 (isEquivalenceRelation_isReflexive hE) ha⟩

/-- `EQREL_1:11` (`Th11`) — Non-empty intersection of equivalence relations on `X` is an equivalence relation on `X`. -/
theorem th11 {X SFXX : TarskiSet.{u}} (hne : SFXX ≠ ∅)
    (hall : ∀ Y, Y ∈ SFXX → isEquivalenceRelation X Y) :
    isEquivalenceRelation X (SETFAM_1.meet SFXX) := by
  obtain ⟨Y0, hY0⟩ := XBOOLE_0.th7 hne
  have hrel : RELSET_1.isRelationOf (SETFAM_1.meet SFXX) X X :=
    XBOOLE_1.th1 (SETFAM_1.th3 hY0) (hall Y0 hY0).1
  have ht : PARTFUN1.isTotal (SETFAM_1.meet SFXX) X := by
    apply eq_of_sub
    · intro x hx; obtain ⟨y, hxy⟩ := (mem_dom_iff _ x).mp hx; exact (lm1 hrel hxy).1
    · intro x hx
      refine (mem_dom_iff _ x).mpr ⟨x, (SETFAM_1.def1 hne).mpr fun Y hY => ?_⟩
      have hEY := hall Y hY
      exact th5 hEY.1 hEY.2.1 (isEquivalenceRelation_isReflexive hEY) hx
  refine ⟨hrel, ht, fun x y _ _ hxy => ?_, fun x y z _ _ _ hxy hyz => ?_⟩
  · refine (SETFAM_1.def1 hne).mpr fun Y hY => ?_
    have hEY := hall Y hY
    exact th6 hEY.1 hEY.2.1 hEY.2.2.1 ((SETFAM_1.def1 hne).mp hxy Y hY)
  · refine (SETFAM_1.def1 hne).mpr fun Y hY => ?_
    have hEY := hall Y hY
    exact th7 hEY.1 hEY.2.1 hEY.2.2.2 ((SETFAM_1.def1 hne).mp hxy Y hY) ((SETFAM_1.def1 hne).mp hyz Y hY)

/-- `EQREL_1:12` (`Th12`) — Every relation `R` on `X` has a least containing equivalence relation on `X`. -/
theorem th12 {X R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X) :
    ∃ EqR, isEquivalenceRelation X EqR ∧ R ⊆ EqR ∧
      ∀ EqR2, isEquivalenceRelation X EqR2 → R ⊆ EqR2 → EqR ⊆ EqR2 := by
  let SF := CLASSES1.sep (ZFMISC_1.bool (ZFMISC_1.product X X))
    (fun Y => isEquivalenceRelation X Y ∧ R ⊆ Y)
  have hnab : nabla X ∈ SF :=
    mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr (subset_refl _), th4 X, hR⟩
  have hne : SF ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hnab)
  refine ⟨SETFAM_1.meet SF, th11 hne (fun Y hY => (mem_sep_iff.mp hY).2.1), ?_, ?_⟩
  · intro z hz
    exact (SETFAM_1.def1 hne).mpr fun Y hY => (mem_sep_iff.mp hY).2.2 z hz
  · intro EqR2 hE2 hRE2
    exact SETFAM_1.th3 (mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr hE2.1, hE2, hRE2⟩)

/-- `EQREL_1:def 2` — Join `EqR1 "\/" EqR2` of two equivalence relations on `X`. -/
noncomputable def eqJoin (X EqR1 EqR2 : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (RELSET_1.isRelationOf (EqR1 ∪ EqR2) X X)
  if h : RELSET_1.isRelationOf (EqR1 ∪ EqR2) X X then
    Classical.choose (th12 h)
  else ∅

theorem eqJoin_spec {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) :
    isEquivalenceRelation X (eqJoin X EqR1 EqR2) ∧
    (EqR1 ∪ EqR2) ⊆ eqJoin X EqR1 EqR2 ∧
    ∀ EqR, isEquivalenceRelation X EqR → (EqR1 ∪ EqR2) ⊆ EqR → eqJoin X EqR1 EqR2 ⊆ EqR := by
  have hu : RELSET_1.isRelationOf (EqR1 ∪ EqR2) X X := XBOOLE_1.th8 h1.1 h2.1
  unfold eqJoin; rw [dite_eq_left hu]
  exact Classical.choose_spec (th12 hu)

theorem def2 {X EqR1 EqR2 IT : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2)
    (hIT : isEquivalenceRelation X IT) :
    IT = eqJoin X EqR1 EqR2 ↔
      (EqR1 ∪ EqR2) ⊆ IT ∧ ∀ EqR, isEquivalenceRelation X EqR → (EqR1 ∪ EqR2) ⊆ EqR → IT ⊆ EqR := by
  have hs := eqJoin_spec h1 h2
  constructor
  · rintro rfl; exact ⟨hs.2.1, hs.2.2⟩
  · rintro ⟨hu, hmin⟩
    exact eq_of_sub (hmin _ hs.1 hs.2.1) (hs.2.2 IT hIT hu)

/-- `EQREL_1:13` (`Th13`) — Associativity of `"\/"`. -/
theorem th13 {X EqR1 EqR2 EqR3 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) (h3 : isEquivalenceRelation X EqR3) :
    eqJoin X (eqJoin X EqR1 EqR2) EqR3 = eqJoin X EqR1 (eqJoin X EqR2 EqR3) := by
  have s12 := eqJoin_spec h1 h2
  have s23 := eqJoin_spec h2 h3
  have sL := eqJoin_spec s12.1 h3
  have sR := eqJoin_spec h1 s23.1
  have h23R : eqJoin X EqR2 EqR3 ⊆ eqJoin X EqR1 (eqJoin X EqR2 EqR3) := XBOOLE_1.th1 th7_right sR.2.1
  have h12L : eqJoin X EqR1 EqR2 ⊆ eqJoin X (eqJoin X EqR1 EqR2) EqR3 := XBOOLE_1.th1 XBOOLE_1.th7 sL.2.1
  apply eq_of_sub
  · refine sL.2.2 _ sR.1 (XBOOLE_1.th8 ?_ (XBOOLE_1.th1 (XBOOLE_1.th1 th7_right s23.2.1) h23R))
    exact s12.2.2 _ sR.1 (XBOOLE_1.th8 (XBOOLE_1.th1 XBOOLE_1.th7 sR.2.1)
      (XBOOLE_1.th1 (XBOOLE_1.th1 XBOOLE_1.th7 s23.2.1) h23R))
  · refine sR.2.2 _ sL.1 (XBOOLE_1.th8 (XBOOLE_1.th1 (XBOOLE_1.th1 XBOOLE_1.th7 s12.2.1) h12L) ?_)
    exact s23.2.2 _ sL.1 (XBOOLE_1.th8 (XBOOLE_1.th1 (XBOOLE_1.th1 th7_right s12.2.1) h12L)
      (XBOOLE_1.th1 th7_right sL.2.1))

/-- `EQREL_1:14` (`Th14`) — `EqR "\/" EqR = EqR`. -/
theorem th14 {X EqR : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) :
    eqJoin X EqR EqR = EqR :=
  ((def2 hE hE hE).mpr ⟨XBOOLE_1.th8 (subset_refl _) (subset_refl _),
    fun _ _ h => XBOOLE_1.th1 XBOOLE_1.th7 h⟩).symm

/-- `EQREL_1:15` (`Th15`) — `EqR1 "\/" EqR2 = EqR2 "\/" EqR1`. -/
theorem th15 {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) :
    eqJoin X EqR1 EqR2 = eqJoin X EqR2 EqR1 := by
  have s12 := eqJoin_spec h1 h2
  have s21 := eqJoin_spec h2 h1
  apply eq_of_sub
  · exact s12.2.2 _ s21.1 (by rw [XBOOLE_0.union_comm]; exact s21.2.1)
  · exact s21.2.2 _ s12.1 (by rw [XBOOLE_0.union_comm]; exact s12.2.1)

/-- `EQREL_1:16` (`Th16`) — Absorption: `EqR1 ∩ (EqR1 "\/" EqR2) = EqR1`. -/
theorem th16 {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) :
    EqR1 ∩ eqJoin X EqR1 EqR2 = EqR1 :=
  XBOOLE_1.th28 (XBOOLE_1.th1 XBOOLE_1.th7 (eqJoin_spec h1 h2).2.1)

/-- `EQREL_1:17` (`Th17`) — Absorption: `EqR1 "\/" (EqR1 ∩ EqR2) = EqR1`. -/
theorem th17 {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) :
    eqJoin X EqR1 (EqR1 ∩ EqR2) = EqR1 :=
  ((def2 h1 (inter_isEquivalenceRelation h1 h2) h1).mpr
    ⟨XBOOLE_1.th8 (subset_refl _) XBOOLE_1.th17, fun _ _ h => XBOOLE_1.th1 XBOOLE_1.th7 h⟩).symm

/-- `EQREL_1:sch 1` (`ExEqRel`) — Existence of an `Equivalence_Relation of X` from a reflexive, symmetric, transitive predicate `P`. -/
theorem sch_ExEqRel (X : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (href : ∀ x, x ∈ X → P x x)
    (hsym : ∀ x y, P x y → P y x)
    (htr : ∀ x y z, P x y → P y z → P x z) :
    ∃ EqR, isEquivalenceRelation X EqR ∧
      ∀ x y, TARSKI.pair x y ∈ EqR ↔ x ∈ X ∧ y ∈ X ∧ P x y := by
  let EqR := CLASSES1.sep (ZFMISC_1.product X X) (fun z => ∃ x y, z = TARSKI.pair x y ∧ P x y)
  have hmem : ∀ x y, TARSKI.pair x y ∈ EqR ↔ x ∈ X ∧ y ∈ X ∧ P x y := fun x y => by
    rw [mem_sep_iff, ZFMISC_1.th87]
    constructor
    · rintro ⟨⟨hx, hy⟩, a, b, hab, hp⟩
      have ⟨e1, e2⟩ := XTUPLE_0.th1 hab
      exact ⟨hx, hy, e1 ▸ e2 ▸ hp⟩
    · rintro ⟨hx, hy, hp⟩
      exact ⟨⟨hx, hy⟩, x, y, rfl, hp⟩
  have hrel : RELSET_1.isRelationOf EqR X X := fun z hz => (mem_sep_iff.mp hz).1
  have ht : PARTFUN1.isTotal EqR X := by
    apply eq_of_sub
    · intro x hx; obtain ⟨y, hxy⟩ := (mem_dom_iff _ x).mp hx; exact (lm1 hrel hxy).1
    · intro x hx; exact (mem_dom_iff _ x).mpr ⟨x, (hmem x x).mpr ⟨hx, hx, href x hx⟩⟩
  refine ⟨EqR, ⟨hrel, ht, fun x y _ _ hxy => ?_, fun x y z _ _ _ hxy hyz => ?_⟩, hmem⟩
  · have ⟨hx, hy, hp⟩ := (hmem x y).mp hxy
    exact (hmem y x).mpr ⟨hy, hx, hsym x y hp⟩
  · have ⟨hx, _, hp1⟩ := (hmem x y).mp hxy
    have ⟨_, hz, hp2⟩ := (hmem y z).mp hyz
    exact (hmem x z).mpr ⟨hx, hz, htr x y z hp1 hp2⟩

/-! ## `Class(R, x)` and `Th18`–`Th30` -/

/-- `EQREL_1` synonym — `Class(R, x) = Im(R, x)`. -/
noncomputable def Class (R x : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.image R (TARSKI.singleton x)

/-- `EQREL_1:18` (`Th18`) — `y ∈ Class(R, x) ↔ [x, y] ∈ R`. -/
theorem th18 {R : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) (x y : TarskiSet.{u}) :
    y ∈ Class R x ↔ TARSKI.pair x y ∈ R := by
  unfold Class
  rw [mem_image_iff]
  constructor
  · rintro ⟨a, ha, h⟩; rw [(TARSKI.def1 _ a).mp ha] at h; exact h
  · intro h; exact ⟨x, (TARSKI.def1 _ x).mpr rfl, h⟩

/-- `EQREL_1:19` (`Th19`) — For total symmetric `R` on `X`, `y ∈ Class(R, x) ↔ [y, x] ∈ R`. -/
theorem th19 {X R x y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (ht : PARTFUN1.isTotal R X) (hsym : RELAT_2.isSymmetric R) :
    y ∈ Class R x ↔ TARSKI.pair y x ∈ R := by
  rw [th18 (relOf_isRelation hR)]
  exact ⟨th6 hR ht hsym, th6 hR ht hsym⟩

/-- `EQREL_1:20` (`Th20`) — For `Tolerance` `R` on `X`, `x ∈ X → x ∈ Class(R, x)`. -/
theorem th20 {X R x : TarskiSet.{u}} (hT : isTolerance X R) (hx : x ∈ X) :
    x ∈ Class R x :=
  (th18 (relOf_isRelation hT.1) x x).mpr (th5 hT.1 hT.2.1 hT.2.2.1 hx)

/-- `EQREL_1:21` (`Th21`) — For `Tolerance` `R` on `X`, `x ∈ X → ∃ y, x ∈ Class(R, y)`. -/
theorem th21 {X R x : TarskiSet.{u}} (hT : isTolerance X R) (hx : x ∈ X) :
    ∃ y, x ∈ Class R y := ⟨x, th20 hT hx⟩

/-- `EQREL_1:22` (`Th22`) — For transitive `Tolerance` `R`, `y ∈ Class(R, x) ∧ z ∈ Class(R, x) → [y, z] ∈ R`. -/
theorem th22 {X R x y z : TarskiSet.{u}} (hT : isTolerance X R) (htr : RELAT_2.isTransitive R)
    (hy : y ∈ Class R x) (hz : z ∈ Class R x) :
    TARSKI.pair y z ∈ R :=
  th7 hT.1 hT.2.1 htr ((th19 hT.1 hT.2.1 hT.2.2.2).mp hy) ((th18 (relOf_isRelation hT.1) x z).mp hz)

/-- `EQREL_1:lm 2` — For `x ∈ X`, `[x, y] ∈ EqR ↔ Class(EqR, x) = Class(EqR, y)`. -/
theorem lm2 {X EqR x y : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hx : x ∈ X) :
    TARSKI.pair x y ∈ EqR ↔ Class EqR x = Class EqR y := by
  have hrel := relOf_isRelation hE.1
  constructor
  · intro hxy
    apply eq_of_sub
    · intro z hz
      exact (th18 hrel y z).mpr (th7 hE.1 hE.2.1 hE.2.2.2 (th6 hE.1 hE.2.1 hE.2.2.1 hxy) ((th18 hrel x z).mp hz))
    · intro z hz
      exact (th18 hrel x z).mpr (th7 hE.1 hE.2.1 hE.2.2.2 hxy ((th18 hrel y z).mp hz))
  · intro heq
    have hxC : x ∈ Class EqR y := heq ▸ th20 (isEquivalenceRelation_isTolerance hE) hx
    exact th6 hE.1 hE.2.1 hE.2.2.1 ((th18 hrel y x).mp hxC)

/-- `EQREL_1:23` (`Th23`) — For `x ∈ X`, `y ∈ Class(EqR, x) ↔ Class(EqR, x) = Class(EqR, y)`. -/
theorem th23 {X EqR x y : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hx : x ∈ X) :
    y ∈ Class EqR x ↔ Class EqR x = Class EqR y :=
  (th18 (relOf_isRelation hE.1) x y).trans (lm2 hE hx)

/-- `EQREL_1:24` (`Th24`) — For `y ∈ X`, `Class(EqR, x) = Class(EqR, y) ∨ Class(EqR, x) misses Class(EqR, y)`. -/
theorem th24 {X EqR x y : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hy : y ∈ X) :
    Class EqR x = Class EqR y ∨ XBOOLE_0.misses (Class EqR x) (Class EqR y) := by
  by_cases h : XBOOLE_0.misses (Class EqR x) (Class EqR y)
  · exact Or.inr h
  · left
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 h
    have ⟨hzx, hzy⟩ := (XBOOLE_0.def4 _ _ z).mp hz
    have hrel := relOf_isRelation hE.1
    have hxz := (th18 hrel x z).mp hzx
    have hyz := (th18 hrel y z).mp hzy
    have hyx := th7 hE.1 hE.2.1 hE.2.2.2 hyz (th6 hE.1 hE.2.1 hE.2.2.1 hxz)
    exact ((lm2 hE hy).mp hyx).symm

/-- `EQREL_1:25` (`Th25`) — For `x ∈ X`, `Class(id X, x) = {x}`. -/
theorem th25 {X x : TarskiSet.{u}} (hx : x ∈ X) :
    Class (RELAT_1.id X) x = TARSKI.singleton x := by
  apply eq_of_sub
  · intro y hy
    have ⟨_, hxy⟩ := (RELAT_1.def10 X x y).mp ((th18 (relOf_isRelation (th3 X).1) x y).mp hy)
    exact (TARSKI.def1 x y).mpr hxy.symm
  · intro y hy
    rw [(TARSKI.def1 x y).mp hy]
    exact th20 (isEquivalenceRelation_isTolerance (th3 X)) hx

/-- `EQREL_1:26` (`Th26`) — For `x ∈ X`, `Class(nabla X, x) = X`. -/
theorem th26 {X x : TarskiSet.{u}} (hx : x ∈ X) :
    Class (nabla X) x = X := by
  apply eq_of_sub
  · intro y hy; exact (lm1 (nabla_isRelationOf X) ((th18 (relOf_isRelation (nabla_isRelationOf X)) x y).mp hy)).2
  · intro y hy; exact (th18 (relOf_isRelation (nabla_isRelationOf X)) x y).mpr (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

/-- `EQREL_1:27` (`Th27`) — `(∃ x, Class(EqR, x) = X) → EqR = nabla X`. -/
theorem th27 {X EqR : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR)
    (h : ∃ x, Class EqR x = X) : EqR = nabla X := by
  obtain ⟨x, hx⟩ := h
  apply eq_of_sub hE.1
  intro z hz
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X X z).mp hz
  exact th22 (isEquivalenceRelation_isTolerance hE) hE.2.2.2 (hx.symm ▸ ha) (hx.symm ▸ hb)

/-- `EQREL_1:28` (`Th28`) — Characterization of `[x, y] ∈ EqR1 "\/" EqR2` via finite chains in `EqR1 ∪ EqR2`. -/
theorem th28 {X EqR1 EqR2 x y : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2) (hx : x ∈ X) :
    TARSKI.pair x y ∈ eqJoin X EqR1 EqR2 ↔
      ∃ f, FINSEQ_1.isFinSequence f ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧
        x = FUNCT_1.apply f FUNCT_3.one ∧ y = FUNCT_1.apply f (FINSEQ_1.len f) ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ FINSEQ_1.len f →
          TARSKI.pair (FUNCT_1.apply f i) (FUNCT_1.apply f (i +ᶜ FUNCT_3.one)) ∈ EqR1 ∪ EqR2 := by
  have s12 := eqJoin_spec h1 h2
  constructor
  · intro hxy
    -- Define the chain relation Y on X and show it is an Equivalence_Relation containing EqR1 ∪ EqR2
    let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun a b =>
      ∃ f, FINSEQ_1.isFinSequence f ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧
        a = FUNCT_1.apply f FUNCT_3.one ∧ b = FUNCT_1.apply f (FINSEQ_1.len f) ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ FINSEQ_1.len f →
          TARSKI.pair (FUNCT_1.apply f i) (FUNCT_1.apply f (i +ᶜ FUNCT_3.one)) ∈ EqR1 ∪ EqR2
    have hPref : ∀ a, a ∈ X → P a a := fun a _ => by
      refine ⟨FINSEQ_1.singletonSeq a, FINSEQ_1.singletonSeq_isFinSequence a, ?_, ?_, ?_, ?_⟩
      · rw [((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1]
        exact XXREAL_0.le_refl (nat_isExtReal one_isNatural)
      · exact ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2.symm
      · rw [((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1]
        exact ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2.symm
      · intro i hi h1i hilt
        rw [((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1] at hilt
        exact (hilt.2 (XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal one_isNatural) hilt.1 h1i)).elim
    have hPsym : ∀ a b, P a b → P b a := by
      rintro a b ⟨f, hf, h1len, ha, hb, hstep⟩
      have hlenN := FINSEQ_1.len_isNatural hf
      let g := VALUED_1.mkFun (FINSEQ_1.Seg (FINSEQ_1.len f))
        (fun k => FUNCT_1.apply f ((FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ k))
      have hg_fun := VALUED_1.mkFun_isFunction (FINSEQ_1.Seg (FINSEQ_1.len f))
        (fun k => FUNCT_1.apply f ((FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ k))
      have hg_dom : RELAT_1.dom g = FINSEQ_1.Seg (FINSEQ_1.len f) := VALUED_1.mkFun_dom _ _
      have hg : FINSEQ_1.isFinSequence g := ⟨hg_fun, FINSEQ_1.len f, hlenN, hg_dom⟩
      have hglen : FINSEQ_1.len g = FINSEQ_1.len f :=
        FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg) hlenN ((FINSEQ_1.def3 hg).trans hg_dom)
      have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
        (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1len⟩
      have hlseg : FINSEQ_1.len f ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
        (FINSEQ_1.th1 hlenN).mpr ⟨h1len, XXREAL_0.le_refl (nat_isExtReal hlenN)⟩
      refine ⟨g, hg, hglen ▸ h1len, ?_, ?_, ?_⟩
      · rw [VALUED_1.mkFun_apply h1seg, ← XCMPLX_1.th26 (nat_isComplex hlenN) (nat_isComplex one_isNatural)]; exact hb
      · rw [hglen, VALUED_1.mkFun_apply hlseg,
            XCMPLX_0.add_comm (nat_isComplex hlenN) (nat_isComplex one_isNatural),
            ← XCMPLX_1.th26 (nat_isComplex one_isNatural) (nat_isComplex hlenN)]; exact ha
      · intro i hi h1i hilt
        rw [hglen] at hilt
        have hiseg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.th1 hi).mpr ⟨h1i, hilt.1⟩
        have hi1N := NAT_1.add_isNatural hi one_isNatural
        have hi1le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
          nat_lt_imp_add_one_le hi hlenN hilt
        have hi1seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
          (FINSEQ_1.th1 hi1N).mpr ⟨XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hi)
            (nat_isExtReal hi1N) h1i (NAT_1.th11 hi one_isNatural), hi1le⟩
        rw [VALUED_1.mkFun_apply hiseg, VALUED_1.mkFun_apply hi1seg]
        have hjN : ORDINAL1.isNatural ((FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ (i +ᶜ FUNCT_3.one)) :=
          sub_isNatural (NAT_1.add_isNatural hlenN one_isNatural) hi1N
            ((XREAL_1.th6 (nat_isReal hi) (nat_isReal hlenN) (nat_isReal one_isNatural)).mp hilt.1)
        have hjeq : (FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ (i +ᶜ FUNCT_3.one) = FINSEQ_1.len f -ᶜ i := by
          rw [XCMPLX_1.th36 (nat_isComplex (NAT_1.add_isNatural hlenN one_isNatural)) (nat_isComplex hi) (nat_isComplex one_isNatural),
              XCMPLX_1.th29 (nat_isComplex hlenN) (nat_isComplex one_isNatural) (nat_isComplex hi),
              ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex (nat_isComplex hlenN) (nat_isComplex hi)) (nat_isComplex one_isNatural)]
        have hj1eq : (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one = (FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ i := by
          rw [XCMPLX_1.th29 (nat_isComplex hlenN) (nat_isComplex one_isNatural) (nat_isComplex hi)]
        rw [hjeq, ← hj1eq]
        have hjN' : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ i) := hjeq ▸ hjN
        have h1j : FUNCT_3.one ≤ᵉ FINSEQ_1.len f -ᶜ i := by
          rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex one_isNatural)] at hi1le
          exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hi) (nat_isReal hlenN)).mp hi1le
        have hjlt : FINSEQ_1.len f -ᶜ i <ᵉ FINSEQ_1.len f := by
          refine ⟨?_, fun heq => ?_⟩
          · have := NAT_1.th11 hjN' hi
            rw [← XCMPLX_1.th27 (nat_isComplex hlenN) (nat_isComplex hi)] at this
            exact this
          · have h0 := XCMPLX_1.th16 (nat_isComplex hi) (nat_isComplex hlenN) heq
            rw [h0] at h1i
            have h10 : FUNCT_3.one = ∅ := XXREAL_0.th1 (nat_isExtReal one_isNatural) (nat_isExtReal zero_isNatural) h1i (NAT_1.th2 one_isNatural)
            exact one_ne_zero h10
        have hst := hstep _ hjN' h1j hjlt
        rcases (XBOOLE_0.def3 _ _ _).mp hst with hm1 | hm2
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th6 h1.1 h1.2.1 h1.2.2.1 hm1))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th6 h2.1 h2.2.1 h2.2.2.1 hm2))
    have hPtr : ∀ a b c, b ∈ X → P a b → P b c → P a c := by
      rintro a b c hbX ⟨f1, hf1, h1l1, ha1, hb1, hst1⟩ ⟨f2, hf2, h1l2, hb2, hc2, hst2⟩
      have hl1N := FINSEQ_1.len_isNatural hf1
      have hl2N := FINSEQ_1.len_isNatural hf2
      have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
      have hcatLen : FINSEQ_1.len (FINSEQ_1.concat f1 f2) = FINSEQ_1.len f1 +ᶜ FINSEQ_1.len f2 :=
        FINSEQ_1.th22 hf1 hf2
      have h1d1 : FUNCT_3.one ∈ RELAT_1.dom f1 := by
        rw [← FINSEQ_1.def3 hf1]
        exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1l1⟩
      have hl2d2 : FINSEQ_1.len f2 ∈ RELAT_1.dom f2 := by
        rw [← FINSEQ_1.def3 hf2]
        exact (FINSEQ_1.th1 hl2N).mpr ⟨h1l2, XXREAL_0.le_refl (nat_isExtReal hl2N)⟩
      refine ⟨FINSEQ_1.concat f1 f2, hcat, ?_, ?_, ?_, ?_⟩
      · rw [hcatLen]
        exact XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hl1N)
          (nat_isExtReal (NAT_1.add_isNatural hl1N hl2N)) h1l1 (NAT_1.th11 hl1N hl2N)
      · rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ h1d1]; exact ha1
      · rw [hcatLen, (FINSEQ_1.def7 hf1 hf2).2.2 _ hl2d2]; exact hc2
      · intro i hi h1i hilt
        rw [hcatLen] at hilt
        rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hl1N) with hil1 | hl1i
        · by_cases hieq : i = FINSEQ_1.len f1
          · subst hieq
            have hld1 : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
              rw [← FINSEQ_1.def3 hf1]
              exact (FINSEQ_1.th1 hl1N).mpr ⟨h1l1, XXREAL_0.le_refl (nat_isExtReal hl1N)⟩
            have h1d2 : FUNCT_3.one ∈ RELAT_1.dom f2 := by
              rw [← FINSEQ_1.def3 hf2]
              exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1l2⟩
            rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hld1, (FINSEQ_1.def7 hf1 hf2).2.2 _ h1d2, ← hb1, ← hb2]
            exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th5 h1.1 h1.2.1 (isEquivalenceRelation_isReflexive h1) hbX))
          · have hilt1 : i <ᵉ FINSEQ_1.len f1 := ⟨hil1, hieq⟩
            have hid1 : i ∈ RELAT_1.dom f1 := by
              rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil1⟩
            have hi1d1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f1 := by
              rw [← FINSEQ_1.def3 hf1]
              exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNatural)).mpr
                ⟨XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hi)
                  (nat_isExtReal (NAT_1.add_isNatural hi one_isNatural)) h1i (NAT_1.th11 hi one_isNatural),
                 nat_lt_imp_add_one_le hi hl1N hilt1⟩
            rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hid1, (FINSEQ_1.def7 hf1 hf2).2.1 _ hi1d1]
            exact hst1 i hi h1i hilt1
        · by_cases hieq : i = FINSEQ_1.len f1
          · subst hieq
            have hld1 : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
              rw [← FINSEQ_1.def3 hf1]
              exact (FINSEQ_1.th1 hl1N).mpr ⟨h1l1, XXREAL_0.le_refl (nat_isExtReal hl1N)⟩
            have h1d2 : FUNCT_3.one ∈ RELAT_1.dom f2 := by
              rw [← FINSEQ_1.def3 hf2]
              exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1l2⟩
            rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hld1, (FINSEQ_1.def7 hf1 hf2).2.2 _ h1d2, ← hb1, ← hb2]
            exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th5 h1.1 h1.2.1 (isEquivalenceRelation_isReflexive h1) hbX))
          · have hl1lti : FINSEQ_1.len f1 <ᵉ i := ⟨hl1i, fun h => hieq h.symm⟩
            have hjN := sub_isNatural hi hl1N hl1i
            have h1j : FUNCT_3.one ≤ᵉ i -ᶜ FINSEQ_1.len f1 := by
              have h1' : FINSEQ_1.len f1 +ᶜ FUNCT_3.one ≤ᵉ i := nat_lt_imp_add_one_le hl1N hi hl1lti
              rw [XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex one_isNatural)] at h1'
              exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hl1N) (nat_isReal hi)).mp h1'
            have hjlt : i -ᶜ FINSEQ_1.len f1 <ᵉ FINSEQ_1.len f2 := by
              refine ⟨?_, fun heq => hilt.2 ?_⟩
              · rw [XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex hl2N)] at hilt
                have := (XREAL_1.th6 (nat_isReal hi) (XREAL_0.add_isReal (nat_isReal hl2N) (nat_isReal hl1N))
                  (XREAL_0.neg_isReal (nat_isReal hl1N))).mp hilt.1
                change i -ᶜ FINSEQ_1.len f1 ≤ᵉ (FINSEQ_1.len f2 +ᶜ FINSEQ_1.len f1) -ᶜ FINSEQ_1.len f1 at this
                rw [← XCMPLX_1.th26 (nat_isComplex hl2N) (nat_isComplex hl1N)] at this
                exact this
              · rw [← heq, XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex hjN),
                    ← XCMPLX_1.th27 (nat_isComplex hi) (nat_isComplex hl1N)]
            have hjd2 : i -ᶜ FINSEQ_1.len f1 ∈ RELAT_1.dom f2 := by
              rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjlt.1⟩
            have hj1d2 : (i -ᶜ FINSEQ_1.len f1) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f2 := by
              rw [← FINSEQ_1.def3 hf2]
              exact (FINSEQ_1.th1 (NAT_1.add_isNatural hjN one_isNatural)).mpr
                ⟨XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hjN)
                  (nat_isExtReal (NAT_1.add_isNatural hjN one_isNatural)) h1j (NAT_1.th11 hjN one_isNatural),
                 nat_lt_imp_add_one_le hjN hl2N hjlt⟩
            have hieq2 : FINSEQ_1.len f1 +ᶜ (i -ᶜ FINSEQ_1.len f1) = i := by
              rw [XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex hjN)]
              exact (XCMPLX_1.th27 (nat_isComplex hi) (nat_isComplex hl1N)).symm
            have hi1eq2 : FINSEQ_1.len f1 +ᶜ ((i -ᶜ FINSEQ_1.len f1) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
              rw [XCMPLX_1.th1 (nat_isComplex hl1N) (nat_isComplex hjN) (nat_isComplex one_isNatural), hieq2]
            rw [← hieq2, (FINSEQ_1.def7 hf1 hf2).2.2 _ hjd2, hieq2, ← hi1eq2, (FINSEQ_1.def7 hf1 hf2).2.2 _ hj1d2]
            exact hst2 _ hjN h1j hjlt
    obtain ⟨Y, hYE, hYmem⟩ := sch_ExEqRel X (fun a b => a ∈ X ∧ b ∈ X ∧ P a b)
      (fun a ha => ⟨ha, ha, hPref a ha⟩)
      (fun a b ⟨ha, hb, hp⟩ => ⟨hb, ha, hPsym a b hp⟩)
      (fun a b c ⟨ha, hb, hp1⟩ ⟨_, hc, hp2⟩ => ⟨ha, hc, hPtr a b c hb hp1 hp2⟩)
    have huY : EqR1 ∪ EqR2 ⊆ Y := by
      intro z hz
      have hrel12 : RELSET_1.isRelationOf (EqR1 ∪ EqR2) X X := XBOOLE_1.th8 h1.1 h2.1
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X X z).mp (hrel12 z hz)
      refine (hYmem a b).mpr ⟨ha, hb, ha, hb, FINSEQ_1.pairSeq a b, FINSEQ_1.pairSeq_isFinSequence a b, ?_, ?_, ?_, ?_⟩
      · have hlen2 := ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).1
        rw [hlen2]
        have h2eq : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
          show ORDINAL1.succ CARD_1.num1 = FUNCT_3.one +ᶜ FUNCT_3.one
          have h1e : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := one_eq_succ_zero.symm
          rw [h1e, NAT_1.th38 one_isNatural]
        rw [h2eq]; exact NAT_1.th11 one_isNatural one_isNatural
      · exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).2.1.symm
      · rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).1]
        exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).2.2.symm
      · intro i hi h1i hilt
        have hlen2 := ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).1
        have h2eq : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
          show ORDINAL1.succ CARD_1.num1 = FUNCT_3.one +ᶜ FUNCT_3.one
          have h1e : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := one_eq_succ_zero.symm
          rw [h1e, NAT_1.th38 one_isNatural]
        rw [hlen2, h2eq] at hilt
        have hi1 : i ≤ᵉ FUNCT_3.one := (NAT_1.th13 hi one_isNatural).mp hilt
        have hieq : i = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal one_isNatural) hi1 h1i
        subst hieq
        rw [← h2eq, ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).2.1,
            ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).2.2]
        exact hz
    exact ((hYmem x y).mp (s12.2.2 Y hYE huY _ hxy)).2.2.2.2
  · rintro ⟨f, hf, h1len, rfl, rfl, hstep⟩
    have hlenN := FINSEQ_1.len_isNatural hf
    have hind : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len f →
        TARSKI.pair (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f i) ∈ eqJoin X EqR1 EqR2 := by
      refine NAT_1.sch_Ind (fun i => FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len f →
          TARSKI.pair (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f i) ∈ eqJoin X EqR1 EqR2) ?_ ?_
      · intro h10 _
        have h1e : FUNCT_3.one = ∅ := XXREAL_0.th1 (nat_isExtReal one_isNatural) (nat_isExtReal zero_isNatural) h10 (NAT_1.th2 one_isNatural)
        exact (one_ne_zero h1e).elim
      · intro i hi ih _ hi1le
        by_cases hi0 : i = ∅
        · subst hi0
          rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex one_isNatural)]
          have h10 : FUNCT_3.one +ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
            have h := XCMPLX_1.th17 (nat_isComplex one_isNatural) (nat_isComplex one_isNatural)
            have h0 : (FUNCT_3.one : TarskiSet.{u}) -ᶜ FUNCT_3.one = ∅ := XCMPLX_0.def6 (nat_isComplex one_isNatural)
            rw [h0] at h
            have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
              XCMPLX_1.th3 (nat_isComplex zero_isNatural) (XCMPLX_0.neg_isComplex (nat_isComplex zero_isNatural))
                (XCMPLX_0.def6 (nat_isComplex zero_isNatural)).symm
            rw [XCMPLX_0.def8, hneg0] at h; exact h.symm
          rw [h10]
          exact th5 s12.1.1 s12.1.2.1 (isEquivalenceRelation_isReflexive s12.1) hx
        · have h1i : FUNCT_3.one ≤ᵉ i := by
            rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
            · exact (hi0 rfl).elim
            · rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
              exact NAT_1.th11 one_isNatural hk
          have hilt : i <ᵉ FINSEQ_1.len f :=
            ⟨XXREAL_0.th2 (nat_isExtReal hi) (nat_isExtReal (NAT_1.add_isNatural hi one_isNatural))
              (nat_isExtReal hlenN) (NAT_1.th11 hi one_isNatural) hi1le, fun heq => by
              rw [heq, XCMPLX_0.add_comm (nat_isComplex hlenN) (nat_isComplex one_isNatural)] at hi1le
              have h := (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hlenN) (nat_isReal hlenN)).mp hi1le
              have h0 : FINSEQ_1.len f -ᶜ FINSEQ_1.len f = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 (nat_isComplex hlenN)
              rw [h0] at h
              exact one_ne_zero (XXREAL_0.th1 (nat_isExtReal one_isNatural) (nat_isExtReal zero_isNatural) h (NAT_1.th2 one_isNatural))⟩
          exact th7 s12.1.1 s12.1.2.1 s12.1.2.2.2 (ih h1i hilt.1) (s12.2.1 _ (hstep i hi h1i hilt))
    exact hind (FINSEQ_1.len f) hlenN h1len (XXREAL_0.le_refl (nat_isExtReal hlenN))

/-- `EQREL_1:29` (`Th29`) — If `E = EqR1 ∪ EqR2` is an equivalence relation, then `Class(E, x) = Class(EqR1, x) ∨ Class(E, x) = Class(EqR2, x)`. -/
theorem th29 {X E EqR1 EqR2 x : TarskiSet.{u}}
    (hE : isEquivalenceRelation X E) (h1 : isEquivalenceRelation X EqR1)
    (h2 : isEquivalenceRelation X EqR2) (heq : E = EqR1 ∪ EqR2) (_hx : x ∈ X) :
    Class E x = Class EqR1 x ∨ Class E x = Class EqR2 x := by
  by_cases hc1 : Class E x = Class EqR1 x
  · exact Or.inl hc1
  · right
    have hrelE := relOf_isRelation hE.1
    have hrel1 := relOf_isRelation h1.1
    have hrel2 := relOf_isRelation h2.1
    have hsub1 : Class EqR1 x ⊆ Class E x := fun z hz =>
      (th18 hrelE x z).mpr (heq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((th18 hrel1 x z).mp hz)))
    have hsub2 : Class EqR2 x ⊆ Class E x := fun z hz =>
      (th18 hrelE x z).mpr (heq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((th18 hrel2 x z).mp hz)))
    have hex1 : ∃ a, a ∈ Class E x ∧ a ∉ Class EqR1 x := Classical.byContradiction fun hna =>
      hc1 (eq_of_sub (fun a ha => Classical.byContradiction fun hna1 => hna ⟨a, ha, hna1⟩) hsub1)
    obtain ⟨a, haE, ha1⟩ := hex1
    have ha2 : TARSKI.pair x a ∈ EqR2 := by
      rcases (XBOOLE_0.def3 _ _ _).mp (heq ▸ (th18 hrelE x a).mp haE) with h | h
      · exact (ha1 ((th18 hrel1 x a).mpr h)).elim
      · exact h
    apply eq_of_sub _ hsub2
    intro y hyE
    rcases (XBOOLE_0.def3 _ _ _).mp (heq ▸ (th18 hrelE x y).mp hyE) with hy1 | hy2
    · have hyaE : TARSKI.pair y a ∈ E :=
        th7 hE.1 hE.2.1 hE.2.2.2 (th6 hE.1 hE.2.1 hE.2.2.1 ((th18 hrelE x y).mp hyE)) ((th18 hrelE x a).mp haE)
      rcases (XBOOLE_0.def3 _ _ _).mp (heq ▸ hyaE) with hya1 | hya2
      · exact (ha1 ((th18 hrel1 x a).mpr (th7 h1.1 h1.2.1 h1.2.2.2 hy1 hya1))).elim
      · exact (th18 hrel2 x y).mpr (th7 h2.1 h2.2.1 h2.2.2.2 ha2 (th6 h2.1 h2.2.1 h2.2.2.1 hya2))
    · exact (th18 hrel2 x y).mpr hy2

/-- `EQREL_1:30` (`Th30`) — `EqR1 ∪ EqR2 = nabla X → EqR1 = nabla X ∨ EqR2 = nabla X`. -/
theorem th30 {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isEquivalenceRelation X EqR1) (h2 : isEquivalenceRelation X EqR2)
    (hu : EqR1 ∪ EqR2 = nabla X) :
    EqR1 = nabla X ∨ EqR2 = nabla X := by
  by_cases hX : X = ∅
  · left; apply eq_of_sub h1.1
    intro z hz; obtain ⟨a, _, ha, _, _⟩ := (ZFMISC_1.def2 X X z).mp hz
    exact ((XBOOLE_0.empty_iff a).mp (hX ▸ ha)).elim
  · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
    rcases th29 (th4 X) h1 h2 hu.symm hx with hc1 | hc2
    · exact Or.inl (th27 h1 ⟨x, hc1.symm.trans (th26 hx)⟩)
    · exact Or.inr (th27 h2 ⟨x, hc2.symm.trans (th26 hx)⟩)

/-! ## `Class EqR`, `a_partition of X`, `SmallestPartition`, `EqClass`, `Th31`–`Th45` -/

/-- `EQREL_1:def 3` — Quotient set `Class EqR = { Class(EqR, x) | x ∈ X }`. -/
noncomputable def Classes (X EqR : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (ZFMISC_1.bool X) (fun A => ∃ x, x ∈ X ∧ A = Class EqR x)

theorem Classes_isSubsetFamily (X EqR : TarskiSet.{u}) :
    SETFAM_1.isSubsetFamily (Classes X EqR) X :=
  fun _ hA => (mem_sep_iff.mp hA).1

theorem def3 {X EqR A : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) :
    A ∈ Classes X EqR ↔ ∃ x, x ∈ X ∧ A = Class EqR x := by
  unfold Classes
  rw [mem_sep_iff, ZFMISC_1.def1]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun y hy => (lm1 hE.1 ((th18 (relOf_isRelation hE.1) x y).mp hy)).2, x, hx, rfl⟩

/-- `EQREL_1:31` (`Th31`) — `X = ∅ → Class EqR = ∅`. -/
theorem th31 {X EqR : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hX : X = ∅) :
    Classes X EqR = ∅ := by
  apply eq_of_sub _ XBOOLE_1.th2
  intro A hA
  obtain ⟨x, hx, _⟩ := (def3 hE).mp hA
  exact ((XBOOLE_0.empty_iff x).mp (hX ▸ hx)).elim

/-- `EQREL_1:def 4` — Mode `a_partition of X`. -/
def isPartition (X P : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily P X ∧
  TARSKI.union P = X ∧
  ∀ A, A ∈ P → A ≠ ∅ ∧ ∀ B, B ∈ P → A = B ∨ XBOOLE_0.misses A B

/-- `EQREL_1:32` (`Th32`) — Every `a_partition of ∅` is `∅`. -/
theorem th32 {P : TarskiSet.{u}} (hP : isPartition ∅ P) : P = ∅ := by
  apply eq_of_sub _ XBOOLE_1.th2
  intro A hA
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (hP.2.2 A hA).1
  have hxU : x ∈ TARSKI.union P := (TARSKI.def4 P x).mpr ⟨A, hx, hA⟩
  exact ((XBOOLE_0.empty_iff x).mp (hP.2.1 ▸ hxU)).elim

/-- `EQREL_1:33` (`Th33`) — `Class EqR` is `a_partition of X`. -/
theorem th33 {X EqR : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) :
    isPartition X (Classes X EqR) := by
  refine ⟨Classes_isSubsetFamily X EqR, ?_, ?_⟩
  · apply eq_of_sub
    · intro x hx
      obtain ⟨A, hxA, hAP⟩ := (TARSKI.def4 _ x).mp hx
      exact (ZFMISC_1.def1 X A).mp (Classes_isSubsetFamily X EqR A hAP) x hxA
    · intro x hx
      exact (TARSKI.def4 _ x).mpr ⟨Class EqR x, th20 (isEquivalenceRelation_isTolerance hE) hx,
        (def3 hE).mpr ⟨x, hx, rfl⟩⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := (def3 hE).mp hA
    refine ⟨fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ th20 (isEquivalenceRelation_isTolerance hE) hx), ?_⟩
    intro B hB
    obtain ⟨y, hy, rfl⟩ := (def3 hE).mp hB
    exact th24 hE hy

/-- `EQREL_1:34` (`Th34`) — Every `a_partition of X` is `Class EqR` for some `Equivalence_Relation of X`. -/
theorem th34 {X P : TarskiSet.{u}} (hP : isPartition X P) :
    ∃ EqR, isEquivalenceRelation X EqR ∧ P = Classes X EqR := by
  let Rpred : TarskiSet.{u} → TarskiSet.{u} → Prop := fun x y => ∃ A, A ∈ P ∧ x ∈ A ∧ y ∈ A
  have href : ∀ x, x ∈ X → Rpred x x := fun x hx => by
    obtain ⟨A, hxA, hAP⟩ := (TARSKI.def4 P x).mp (hP.2.1.symm ▸ hx)
    exact ⟨A, hAP, hxA, hxA⟩
  have hsym : ∀ x y, Rpred x y → Rpred y x := fun _ _ ⟨A, hA, hx, hy⟩ => ⟨A, hA, hy, hx⟩
  have htr : ∀ x y z, Rpred x y → Rpred y z → Rpred x z := by
    rintro x y z ⟨A, hAP, hxA, hyA⟩ ⟨B, hBP, hyB, hzB⟩
    rcases (hP.2.2 A hAP).2 B hBP with rfl | hdisj
    · exact ⟨A, hAP, hxA, hzB⟩
    · exact ((XBOOLE_0.empty_iff y).mp (hdisj ▸ (XBOOLE_0.def4 A B y).mpr ⟨hyA, hyB⟩)).elim
  obtain ⟨EqR, hE, hmem⟩ := sch_ExEqRel X Rpred href hsym htr
  refine ⟨EqR, hE, eq_of_sub ?_ ?_⟩
  · intro A hAP
    obtain ⟨x, hxA⟩ := XBOOLE_0.th7 (hP.2.2 A hAP).1
    have hxX : x ∈ X := hP.2.1 ▸ (TARSKI.def4 P x).mpr ⟨A, hxA, hAP⟩
    refine (def3 hE).mpr ⟨x, hxX, eq_of_sub ?_ ?_⟩
    · intro y hyA
      have hyX : y ∈ X := hP.2.1 ▸ (TARSKI.def4 P y).mpr ⟨A, hyA, hAP⟩
      exact (th18 (relOf_isRelation hE.1) x y).mpr ((hmem x y).mpr ⟨hxX, hyX, A, hAP, hxA, hyA⟩)
    · intro y hyC
      obtain ⟨_, _, B, hBP, hxB, hyB⟩ := (hmem x y).mp ((th18 (relOf_isRelation hE.1) x y).mp hyC)
      rcases (hP.2.2 A hAP).2 B hBP with rfl | hdisj
      · exact hyB
      · exact ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩)).elim
  · intro A hAC
    obtain ⟨x, hxX, rfl⟩ := (def3 hE).mp hAC
    obtain ⟨B, hxB, hBP⟩ := (TARSKI.def4 P x).mp (hP.2.1.symm ▸ hxX)
    have hEq : Class EqR x = B := eq_of_sub
      (fun y hyC => by
        obtain ⟨_, _, C, hCP, hxC, hyC'⟩ := (hmem x y).mp ((th18 (relOf_isRelation hE.1) x y).mp hyC)
        rcases (hP.2.2 B hBP).2 C hCP with rfl | hdisj
        · exact hyC'
        · exact ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 B C x).mpr ⟨hxB, hxC⟩)).elim)
      (fun y hyB => by
        have hyX : y ∈ X := hP.2.1 ▸ (TARSKI.def4 P y).mpr ⟨B, hyB, hBP⟩
        exact (th18 (relOf_isRelation hE.1) x y).mpr ((hmem x y).mpr ⟨hxX, hyX, B, hBP, hxB, hyB⟩))
    exact hEq.symm ▸ hBP

/-- `EQREL_1:35` (`Th35`) — For `x ∈ X`, `[x, y] ∈ EqR ↔ Class(EqR, x) = Class(EqR, y)`. -/
theorem th35 {X EqR x y : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hx : x ∈ X) :
    TARSKI.pair x y ∈ EqR ↔ Class EqR x = Class EqR y := lm2 hE hx

/-- `EQREL_1:36` (`Th36`) — `x ∈ Class EqR → ∃ y ∈ X, x = Class(EqR, y)`. -/
theorem th36 {X EqR x : TarskiSet.{u}} (hE : isEquivalenceRelation X EqR) (hx : x ∈ Classes X EqR) :
    ∃ y, y ∈ X ∧ x = Class EqR y := (def3 hE).mp hx

/-- Registration: every partition of a non-empty set `X` is non-empty. -/
theorem partition_nonempty {X P : TarskiSet.{u}} (hX : X ≠ ∅) (hP : isPartition X P) : P ≠ ∅ := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  obtain ⟨A, _, hAP⟩ := (TARSKI.def4 P x).mp (hP.2.1.symm ▸ hx)
  exact fun h0 => (XBOOLE_0.empty_iff A).mp (h0 ▸ hAP)

/-- Registration: every partition has non-empty elements. -/
theorem partition_withNonemptyElements {X P : TarskiSet.{u}} (hP : isPartition X P) :
    SETFAM_1.withNonemptyElements P :=
  fun h0 => (hP.2.2 ∅ h0).1 rfl

/-- `EQREL_1:def 5` — `SmallestPartition X = Class (id X)`. -/
noncomputable def SmallestPartition (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classes X (RELAT_1.id X)

theorem SmallestPartition_isPartition (X : TarskiSet.{u}) : isPartition X (SmallestPartition X) :=
  th33 (th3 X)

/-- `EQREL_1:37` (`Th37`) — `SmallestPartition X = {{x} | x ∈ X}`. -/
theorem th37 (X A : TarskiSet.{u}) :
    A ∈ SmallestPartition X ↔ ∃ x, x ∈ X ∧ A = TARSKI.singleton x := by
  unfold SmallestPartition
  rw [def3 (th3 X)]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, th25 hx⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (th25 hx).symm⟩

/-- `EQREL_1:def 6` — `EqClass(x, S1)`: the unique block of partition `S1` containing `x`. -/
theorem EqClass_exists {X x S1 : TarskiSet.{u}} (hx : x ∈ X) (hS : isPartition X S1) :
    ∃ A, x ∈ A ∧ A ∈ S1 := by
  obtain ⟨A, hxA, hAS⟩ := (TARSKI.def4 S1 x).mp (hS.2.1.symm ▸ hx)
  exact ⟨A, hxA, hAS⟩

noncomputable def EqClass (X x S1 : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (x ∈ X ∧ isPartition X S1)
  if h : x ∈ X ∧ isPartition X S1 then Classical.choose (EqClass_exists h.1 h.2) else ∅

theorem EqClass_spec {X x S1 : TarskiSet.{u}} (hx : x ∈ X) (hS : isPartition X S1) :
    x ∈ EqClass X x S1 ∧ EqClass X x S1 ∈ S1 := by
  unfold EqClass; rw [dite_eq_left ⟨hx, hS⟩]
  exact Classical.choose_spec (EqClass_exists hx hS)

theorem def6 {X x S1 A : TarskiSet.{u}} (hx : x ∈ X) (hS : isPartition X S1) :
    A = EqClass X x S1 ↔ x ∈ A ∧ A ∈ S1 := by
  have hs := EqClass_spec hx hS
  constructor
  · rintro rfl; exact hs
  · rintro ⟨hxA, hAS⟩
    rcases (hS.2.2 A hAS).2 (EqClass X x S1) hs.2 with heq | hdisj
    · exact heq
    · exact ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hs.1⟩)).elim

/-- `EQREL_1:38` (`Th38`) — Two partitions with the same `EqClass(x, ·)` for all `x ∈ X` are equal. -/
theorem th38 {X S1 S2 : TarskiSet.{u}} (h1 : isPartition X S1) (h2 : isPartition X S2)
    (heq : ∀ x, x ∈ X → EqClass X x S1 = EqClass X x S2) : S1 = S2 := by
  apply eq_of_sub
  · intro A hA
    obtain ⟨x, hxA⟩ := XBOOLE_0.th7 (h1.2.2 A hA).1
    have hxX : x ∈ X := h1.2.1 ▸ (TARSKI.def4 S1 x).mpr ⟨A, hxA, hA⟩
    have hAeq : A = EqClass X x S1 := (def6 hxX h1).mpr ⟨hxA, hA⟩
    rw [hAeq, heq x hxX]; exact (EqClass_spec hxX h2).2
  · intro A hA
    obtain ⟨x, hxA⟩ := XBOOLE_0.th7 (h2.2.2 A hA).1
    have hxX : x ∈ X := h2.2.1 ▸ (TARSKI.def4 S2 x).mpr ⟨A, hxA, hA⟩
    have hAeq : A = EqClass X x S2 := (def6 hxX h2).mpr ⟨hxA, hA⟩
    rw [hAeq, ← heq x hxX]; exact (EqClass_spec hxX h1).2

/-- `EQREL_1:39` (`Th39`) — For non-empty `X`, `{X}` is `a_partition of X`. -/
theorem th39 {X : TarskiSet.{u}} (hX : X ≠ ∅) : isPartition X (TARSKI.singleton X) := by
  refine ⟨fun A hA => (ZFMISC_1.def1 X A).mpr ((TARSKI.def1 X A).mp hA ▸ subset_refl X), ?_, ?_⟩
  · apply eq_of_sub
    · intro x hx; obtain ⟨A, hxA, hA⟩ := (TARSKI.def4 _ x).mp hx; exact (TARSKI.def1 X A).mp hA ▸ hxA
    · intro x hx; exact (TARSKI.def4 _ x).mpr ⟨X, hx, (TARSKI.def1 X X).mpr rfl⟩
  · intro A hA
    have hAX := (TARSKI.def1 X A).mp hA; subst hAX
    exact ⟨hX, fun B hB => Or.inl ((TARSKI.def1 A B).mp hB).symm⟩

/-- `EQREL_1` — Mode `Family-Class of X`: `Subset-Family of bool X`. -/
def isFamilyClass (X F : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily F (ZFMISC_1.bool X)

/-- `EQREL_1:def 7` — Attribute `partition-membered` for a `Family-Class of X`. -/
def isPartitionMembered (X F : TarskiSet.{u}) : Prop :=
  ∀ S, S ∈ F → isPartition X S

/-- `EQREL_1` — Mode `Part-Family of X`: partition-membered `Family-Class of X`. -/
def isPartFamily (X F : TarskiSet.{u}) : Prop :=
  isFamilyClass X F ∧ isPartitionMembered X F

/-- `EQREL_1:40` (`Th40`) — For any `p : a_partition of X`, `{p}` is a `Part-Family of X`. -/
theorem th40 {X p : TarskiSet.{u}} (hp : isPartition X p) :
    isPartFamily X (TARSKI.singleton p) :=
  ⟨fun S hS => (ZFMISC_1.def1 _ S).mpr ((TARSKI.def1 p S).mp hS ▸ hp.1),
   fun S hS => (TARSKI.def1 p S).mp hS ▸ hp⟩

/-- Registration: existence of a non-empty `Part-Family of X`. -/
theorem exists_nonempty_partFamily (X : TarskiSet.{u}) :
    ∃ F, isPartFamily X F ∧ F ≠ ∅ :=
  ⟨TARSKI.singleton (SmallestPartition X), th40 (SmallestPartition_isPartition X),
   fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.def1 _ _).mpr rfl)⟩

/-- `EQREL_1:41` (`Th41`) — `EqClass(x, S1) meets EqClass(y, S1) → EqClass(x, S1) = EqClass(y, S1)`. -/
theorem th41 {X S1 x y : TarskiSet.{u}} (hS : isPartition X S1) (hx : x ∈ X) (hy : y ∈ X)
    (hmeet : XBOOLE_0.meets (EqClass X x S1) (EqClass X y S1)) :
    EqClass X x S1 = EqClass X y S1 := by
  rcases (hS.2.2 _ (EqClass_spec hx hS).2).2 _ (EqClass_spec hy hS).2 with heq | hdisj
  · exact heq
  · exact (hmeet hdisj).elim

/-- `EQREL_1:lm 3` — Elements of `{EqClass(x, S) | S ∈ F}`. -/
noncomputable def eqClassesAt (X F x : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (ZFMISC_1.bool X) (fun A => ∃ S, S ∈ F ∧ A = EqClass X x S)

theorem lm3 {X F x A : TarskiSet.{u}} (hF : isPartFamily X F) (hx : x ∈ X) :
    A ∈ eqClassesAt X F x ↔ ∃ T, T ∈ F ∧ A = EqClass X x T := by
  unfold eqClassesAt
  rw [mem_sep_iff, ZFMISC_1.def1]
  constructor
  · exact fun h => h.2
  · rintro ⟨T, hTF, rfl⟩
    have hT := hF.2 T hTF
    exact ⟨(ZFMISC_1.def1 X _).mp (hT.1 _ (EqClass_spec hx hT).2), T, hTF, rfl⟩

/-- `EQREL_1:42` (`Th42`) — `A ∈ S → ∃ x ∈ X, A = EqClass(x, S)`. -/
theorem th42 {X S A : TarskiSet.{u}} (hS : isPartition X S) (hA : A ∈ S) :
    ∃ x, x ∈ X ∧ A = EqClass X x S := by
  obtain ⟨x, hxA⟩ := XBOOLE_0.th7 (hS.2.2 A hA).1
  have hxX : x ∈ X := hS.2.1 ▸ (TARSKI.def4 S x).mpr ⟨A, hxA, hA⟩
  exact ⟨x, hxX, (def6 hxX hS).mpr ⟨hxA, hA⟩⟩

/-- `EQREL_1:def 8` — `Intersection F`: coarsest common refinement of a non-empty `Part-Family of X`. -/
noncomputable def Intersection (X F : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (ZFMISC_1.bool X) (fun A => ∃ x, x ∈ X ∧ A = SETFAM_1.meet (eqClassesAt X F x))

theorem Intersection_isPartition {X F : TarskiSet.{u}} (hF : isPartFamily X F) (hneF : F ≠ ∅) :
    isPartition X (Intersection X F) := by
  obtain ⟨S0, hS0⟩ := XBOOLE_0.th7 hneF
  have hS0P := hF.2 S0 hS0
  have hneAt : ∀ x, x ∈ X → eqClassesAt X F x ≠ ∅ := fun x hx h0 =>
    (XBOOLE_0.empty_iff _).mp (h0 ▸ (lm3 hF hx).mpr ⟨S0, hS0, rfl⟩)
  have hmemAt : ∀ x, x ∈ X → x ∈ SETFAM_1.meet (eqClassesAt X F x) := fun x hx =>
    (SETFAM_1.def1 (hneAt x hx)).mpr fun B hB => by
      obtain ⟨T, hTF, rfl⟩ := (lm3 hF hx).mp hB
      exact (EqClass_spec hx (hF.2 T hTF)).1
  have hsubX : ∀ x, x ∈ X → SETFAM_1.meet (eqClassesAt X F x) ⊆ X := fun x hx =>
    XBOOLE_1.th1 (SETFAM_1.th3 ((lm3 hF hx).mpr ⟨S0, hS0, rfl⟩))
      ((ZFMISC_1.def1 X _).mp (hS0P.1 _ (EqClass_spec hx hS0P).2))
  refine ⟨fun A hA => (mem_sep_iff.mp hA).1, ?_, ?_⟩
  · apply eq_of_sub
    · intro x hx
      obtain ⟨A, hxA, hAI⟩ := (TARSKI.def4 _ x).mp hx
      exact (ZFMISC_1.def1 X A).mp (mem_sep_iff.mp hAI).1 x hxA
    · intro x hx
      refine (TARSKI.def4 _ x).mpr ⟨SETFAM_1.meet (eqClassesAt X F x), hmemAt x hx,
        mem_sep_iff.mpr ⟨(ZFMISC_1.def1 X _).mpr (hsubX x hx), x, hx, rfl⟩⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := (mem_sep_iff.mp hA).2
    refine ⟨fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hmemAt x hx), fun B hB => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (mem_sep_iff.mp hB).2
    by_cases hdisj : XBOOLE_0.misses (SETFAM_1.meet (eqClassesAt X F x)) (SETFAM_1.meet (eqClassesAt X F y))
    · exact Or.inr hdisj
    · left
      obtain ⟨z, hz⟩ := XBOOLE_0.th7 hdisj
      have ⟨hzx, hzy⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      have heqAt : eqClassesAt X F x = eqClassesAt X F y := eq_of_sub
        (fun C hC => by
          obtain ⟨T, hTF, rfl⟩ := (lm3 hF hx).mp hC
          have hzTx : z ∈ EqClass X x T := (SETFAM_1.def1 (hneAt x hx)).mp hzx _ hC
          have hzTy : z ∈ EqClass X y T := (SETFAM_1.def1 (hneAt y hy)).mp hzy _ ((lm3 hF hy).mpr ⟨T, hTF, rfl⟩)
          have hT := hF.2 T hTF
          have hEq : EqClass X x T = EqClass X y T :=
            th41 hT hx hy (fun h0 => (XBOOLE_0.empty_iff z).mp (h0 ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzTx, hzTy⟩))
          exact (lm3 hF hy).mpr ⟨T, hTF, hEq⟩)
        (fun C hC => by
          obtain ⟨T, hTF, rfl⟩ := (lm3 hF hy).mp hC
          have hzTy : z ∈ EqClass X y T := (SETFAM_1.def1 (hneAt y hy)).mp hzy _ hC
          have hzTx : z ∈ EqClass X x T := (SETFAM_1.def1 (hneAt x hx)).mp hzx _ ((lm3 hF hx).mpr ⟨T, hTF, rfl⟩)
          have hT := hF.2 T hTF
          have hEq : EqClass X y T = EqClass X x T :=
            th41 hT hy hx (fun h0 => (XBOOLE_0.empty_iff z).mp (h0 ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzTy, hzTx⟩))
          exact (lm3 hF hx).mpr ⟨T, hTF, hEq⟩)
      rw [heqAt]

theorem def8 {X F x : TarskiSet.{u}} (hF : isPartFamily X F) (hneF : F ≠ ∅) (hx : x ∈ X) :
    EqClass X x (Intersection X F) = SETFAM_1.meet (eqClassesAt X F x) := by
  obtain ⟨S0, hS0⟩ := XBOOLE_0.th7 hneF
  have hS0P := hF.2 S0 hS0
  have hneAt : eqClassesAt X F x ≠ ∅ := fun h0 =>
    (XBOOLE_0.empty_iff _).mp (h0 ▸ (lm3 hF hx).mpr ⟨S0, hS0, rfl⟩)
  have hxM : x ∈ SETFAM_1.meet (eqClassesAt X F x) :=
    (SETFAM_1.def1 hneAt).mpr fun B hB => by
      obtain ⟨T, hTF, rfl⟩ := (lm3 hF hx).mp hB
      exact (EqClass_spec hx (hF.2 T hTF)).1
  have hMsub : SETFAM_1.meet (eqClassesAt X F x) ⊆ X :=
    XBOOLE_1.th1 (SETFAM_1.th3 ((lm3 hF hx).mpr ⟨S0, hS0, rfl⟩))
      ((ZFMISC_1.def1 X _).mp (hS0P.1 _ (EqClass_spec hx hS0P).2))
  exact ((def6 hx (Intersection_isPartition hF hneF)).mpr
    ⟨hxM, mem_sep_iff.mpr ⟨(ZFMISC_1.def1 X _).mpr hMsub, x, hx, rfl⟩⟩).symm

/-- `EQREL_1:43` (`Th43`) — For partition `S` of `X` and `A ⊆ S`, `(union S) \ (union A) = union (S \ A)`. -/
theorem th43 {X S A : TarskiSet.{u}} (hS : isPartition X S) (hA : A ⊆ S) :
    TARSKI.union S \ TARSKI.union A = TARSKI.union (S \ A) := by
  apply eq_of_sub
  · intro x hx
    have ⟨hxS, hxnA⟩ := (XBOOLE_0.def5 _ _ x).mp hx
    obtain ⟨B, hxB, hBS⟩ := (TARSKI.def4 S x).mp hxS
    refine (TARSKI.def4 _ x).mpr ⟨B, hxB, (XBOOLE_0.def5 S A B).mpr ⟨hBS, fun hBA => ?_⟩⟩
    exact hxnA ((TARSKI.def4 A x).mpr ⟨B, hxB, hBA⟩)
  · intro x hx
    obtain ⟨B, hxB, hBSA⟩ := (TARSKI.def4 _ x).mp hx
    have ⟨hBS, hnBA⟩ := (XBOOLE_0.def5 S A B).mp hBSA
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨(TARSKI.def4 S x).mpr ⟨B, hxB, hBS⟩, fun hxA => ?_⟩
    obtain ⟨C, hxC, hCA⟩ := (TARSKI.def4 A x).mp hxA
    rcases (hS.2.2 B hBS).2 C (hA C hCA) with rfl | hdisj
    · exact hnBA hCA
    · exact (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 B C x).mpr ⟨hxB, hxC⟩)

/-- `EQREL_1:44` (`Th44`) — For partition `S` of `X` and `A ∈ S`, `union (S \ {A}) = X \ A`. -/
theorem th44 {X S A : TarskiSet.{u}} (hS : isPartition X S) (hA : A ∈ S) :
    TARSKI.union (S \ TARSKI.singleton A) = X \ A := by
  have hsub : TARSKI.singleton A ⊆ S := fun B hB => (TARSKI.def1 A B).mp hB ▸ hA
  rw [← th43 hS hsub, hS.2.1, ZFMISC_1.th25]

/-- `EQREL_1:45` (`Th45`) — `∅` is `a_partition of ∅`. -/
theorem th45 : isPartition (∅ : TarskiSet.{u}) ∅ :=
  ⟨XBOOLE_1.th2, ZFMISC_1.th2, fun A hA => ((XBOOLE_0.empty_iff A).mp hA).elim⟩

/-! ## Addenda from `BORSUK_1` (`Th46`–`Th70`, `proj`) -/

/-- `EQREL_1:46` (`Th46`) — `X ⊆ F"X1 → F.:X ⊆ X1`. -/
theorem th46 {F X X1 : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (h : X ⊆ RELAT_1.invimage F X1) : RELAT_1.image F X ⊆ X1 := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := (mem_image_iff F X y).mp hy
  obtain ⟨y', hy'1, hxy'⟩ := (mem_invimage_iff F X1 x).mp (h x hx)
  rw [hF.2 x y y' hxy hxy']; exact hy'1

/-- `EQREL_1:47` (`Th47`) — `e ⊆ [:X, Y:] → (.:pr1(X, Y)).e = pr1(X, Y).:e`. -/
theorem th47 {X Y e : TarskiSet.{u}} (he : e ⊆ ZFMISC_1.product X Y) :
    FUNCT_1.apply (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) e = RELAT_1.image (FUNCT_3.pr1 X Y) e :=
  FUNCT_3.def1 ((FUNCT_3.pr1_dom X Y).symm ▸ he)

/-- `EQREL_1:48` (`Th48`) — `e ⊆ [:X, Y:] → (.:pr2(X, Y)).e = pr2(X, Y).:e`. -/
theorem th48 {X Y e : TarskiSet.{u}} (he : e ⊆ ZFMISC_1.product X Y) :
    FUNCT_1.apply (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) e = RELAT_1.image (FUNCT_3.pr2 X Y) e :=
  FUNCT_3.def1 ((FUNCT_3.pr2_dom X Y).symm ▸ he)

/-- `EQREL_1:49` (`Th49`) — For `X1 ⊆ X, Y1 ⊆ Y` with `[:X1, Y1:] ≠ ∅`, `pr1(X,Y).:[:X1,Y1:] = X1 ∧ pr2(X,Y).:[:X1,Y1:] = Y1`. -/
theorem th49 {X Y X1 Y1 : TarskiSet.{u}} (hX1 : X1 ⊆ X) (hY1 : Y1 ⊆ Y)
    (hne : ZFMISC_1.product X1 Y1 ≠ ∅) :
    RELAT_1.image (FUNCT_3.pr1 X Y) (ZFMISC_1.product X1 Y1) = X1 ∧
    RELAT_1.image (FUNCT_3.pr2 X Y) (ZFMISC_1.product X1 Y1) = Y1 := by
  obtain ⟨p, hp⟩ := XBOOLE_0.th7 hne
  obtain ⟨x0, y0, hx0, hy0, _⟩ := (ZFMISC_1.def2 X1 Y1 p).mp hp
  constructor
  · apply eq_of_sub
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := (mem_image_iff _ _ x).mp hx
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X1 Y1 z).mp hz
      have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr1 X Y) := by
        rw [FUNCT_3.pr1_dom]; exact ZFMISC_1.th87.mpr ⟨hX1 a ha, hY1 b hb⟩
      have heq : x = FUNCT_1.apply (FUNCT_3.pr1 X Y) (TARSKI.pair a b) :=
        (FUNCT_3.pr1_isFunction X Y).2 _ _ _ hzx (FUNCT_1.apply_spec hdom)
      rw [heq]; change BINOP_1.apply2 (FUNCT_3.pr1 X Y) a b ∈ X1; rw [FUNCT_3.def4 (hX1 a ha) (hY1 b hb)]; exact ha
    · intro x hx
      have hdom : TARSKI.pair x y0 ∈ RELAT_1.dom (FUNCT_3.pr1 X Y) := by
        rw [FUNCT_3.pr1_dom]; exact ZFMISC_1.th87.mpr ⟨hX1 x hx, hY1 y0 hy0⟩
      refine (mem_image_iff _ _ x).mpr ⟨TARSKI.pair x y0, ZFMISC_1.th87.mpr ⟨hx, hy0⟩, ?_⟩
      have hspec := FUNCT_1.apply_spec hdom
      change TARSKI.pair (TARSKI.pair x y0) (BINOP_1.apply2 (FUNCT_3.pr1 X Y) x y0) ∈ FUNCT_3.pr1 X Y at hspec; rw [FUNCT_3.def4 (hX1 x hx) (hY1 y0 hy0)] at hspec; exact hspec
  · apply eq_of_sub
    · intro y hy
      obtain ⟨z, hz, hzy⟩ := (mem_image_iff _ _ y).mp hy
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X1 Y1 z).mp hz
      have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr2 X Y) := by
        rw [FUNCT_3.pr2_dom]; exact ZFMISC_1.th87.mpr ⟨hX1 a ha, hY1 b hb⟩
      have heq : y = FUNCT_1.apply (FUNCT_3.pr2 X Y) (TARSKI.pair a b) :=
        (FUNCT_3.pr2_isFunction X Y).2 _ _ _ hzy (FUNCT_1.apply_spec hdom)
      rw [heq]; change BINOP_1.apply2 (FUNCT_3.pr2 X Y) a b ∈ Y1; rw [FUNCT_3.def5 (hX1 a ha) (hY1 b hb)]; exact hb
    · intro y hy
      have hdom : TARSKI.pair x0 y ∈ RELAT_1.dom (FUNCT_3.pr2 X Y) := by
        rw [FUNCT_3.pr2_dom]; exact ZFMISC_1.th87.mpr ⟨hX1 x0 hx0, hY1 y hy⟩
      refine (mem_image_iff _ _ y).mpr ⟨TARSKI.pair x0 y, ZFMISC_1.th87.mpr ⟨hx0, hy⟩, ?_⟩
      have hspec := FUNCT_1.apply_spec hdom
      change TARSKI.pair (TARSKI.pair x0 y) (BINOP_1.apply2 (FUNCT_3.pr2 X Y) x0 y) ∈ FUNCT_3.pr2 X Y at hspec; rw [FUNCT_3.def5 (hX1 x0 hx0) (hY1 y hy)] at hspec; exact hspec

/-- `EQREL_1:50` (`Th50`) — Image-function form of `Th49`. -/
theorem th50 {X Y X1 Y1 : TarskiSet.{u}} (hX1 : X1 ⊆ X) (hY1 : Y1 ⊆ Y)
    (hne : ZFMISC_1.product X1 Y1 ≠ ∅) :
    FUNCT_1.apply (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) (ZFMISC_1.product X1 Y1) = X1 ∧
    FUNCT_1.apply (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) (ZFMISC_1.product X1 Y1) = Y1 := by
  have hsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product X Y := ZFMISC_1.th96 hX1 hY1
  rw [th47 hsub, th48 hsub]
  exact th49 hX1 hY1 hne

/-- `EQREL_1:51` (`Th51`) — `[:union (.:pr1.:H), meet (.:pr2.:H):] ⊆ A` for rectangular family `H` inside `A`. -/
theorem th51 {X Y A H : TarskiSet.{u}}
    (hH : ∀ e, e ∈ H → e ⊆ A ∧ ∃ X1 Y1, X1 ⊆ X ∧ Y1 ⊆ Y ∧ e = ZFMISC_1.product X1 Y1) :
    ZFMISC_1.product
      (TARSKI.union (RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) H))
      (SETFAM_1.meet (RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) H)) ⊆ A := by
  intro z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
  obtain ⟨U, hxU, hUim⟩ := (TARSKI.def4 _ x).mp hx
  obtain ⟨e, heH, heU⟩ := (mem_image_iff _ H U).mp hUim
  have ⟨heA, X1, Y1, hX1, hY1, heq⟩ := hH e heH
  subst heq
  have hsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product X Y := ZFMISC_1.th96 hX1 hY1
  have hdom1 : ZFMISC_1.product X1 Y1 ∈ RELAT_1.dom (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) := by
    rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ _).mpr hsub
  have hdom2 : ZFMISC_1.product X1 Y1 ∈ RELAT_1.dom (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) := by
    rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ _).mpr hsub
  have hUeq : U = RELAT_1.image (FUNCT_3.pr1 X Y) (ZFMISC_1.product X1 Y1) := by
    rw [← th47 hsub]
    exact (FUNCT_3.imageFunc_isFunction _).2 _ _ _ heU (FUNCT_1.apply_spec hdom1)
  have hne : ZFMISC_1.product X1 Y1 ≠ ∅ := by
    intro h0; rw [h0] at hUeq; obtain ⟨a, ha, _⟩ := (mem_image_iff _ ∅ x).mp (hUeq ▸ hxU); exact (XBOOLE_0.empty_iff a).mp ha
  have hxX1 : x ∈ X1 := (th49 hX1 hY1 hne).1 ▸ (hUeq ▸ hxU)
  have hY1im : Y1 ∈ RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) H := by
    refine (mem_image_iff _ H Y1).mpr ⟨ZFMISC_1.product X1 Y1, heH, ?_⟩
    have hsp := FUNCT_1.apply_spec hdom2
    rw [(th50 hX1 hY1 hne).2] at hsp; exact hsp
  have hyY1 : y ∈ Y1 := SETFAM_1.th3 hY1im y hy
  exact heA _ (ZFMISC_1.th87.mpr ⟨hxX1, hyY1⟩)

/-- `EQREL_1:52` (`Th52`) — `[:meet (.:pr1.:H), union (.:pr2.:H):] ⊆ A` for rectangular family `H` inside `A`. -/
theorem th52 {X Y A H : TarskiSet.{u}}
    (hH : ∀ e, e ∈ H → e ⊆ A ∧ ∃ X1 Y1, X1 ⊆ X ∧ Y1 ⊆ Y ∧ e = ZFMISC_1.product X1 Y1) :
    ZFMISC_1.product
      (SETFAM_1.meet (RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) H))
      (TARSKI.union (RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) H)) ⊆ A := by
  intro z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
  obtain ⟨V, hyV, hVim⟩ := (TARSKI.def4 _ y).mp hy
  obtain ⟨e, heH, heV⟩ := (mem_image_iff _ H V).mp hVim
  have ⟨heA, X1, Y1, hX1, hY1, heq⟩ := hH e heH
  subst heq
  have hsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product X Y := ZFMISC_1.th96 hX1 hY1
  have hdom1 : ZFMISC_1.product X1 Y1 ∈ RELAT_1.dom (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) := by
    rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ _).mpr hsub
  have hdom2 : ZFMISC_1.product X1 Y1 ∈ RELAT_1.dom (FUNCT_3.imageFunc (FUNCT_3.pr2 X Y)) := by
    rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ _).mpr hsub
  have hVeq : V = RELAT_1.image (FUNCT_3.pr2 X Y) (ZFMISC_1.product X1 Y1) := by
    rw [← th48 hsub]
    exact (FUNCT_3.imageFunc_isFunction _).2 _ _ _ heV (FUNCT_1.apply_spec hdom2)
  have hne : ZFMISC_1.product X1 Y1 ≠ ∅ := by
    intro h0; rw [h0] at hVeq; obtain ⟨a, ha, _⟩ := (mem_image_iff _ ∅ y).mp (hVeq ▸ hyV); exact (XBOOLE_0.empty_iff a).mp ha
  have hyY1 : y ∈ Y1 := (th49 hX1 hY1 hne).2 ▸ (hVeq ▸ hyV)
  have hX1im : X1 ∈ RELAT_1.image (FUNCT_3.imageFunc (FUNCT_3.pr1 X Y)) H := by
    refine (mem_image_iff _ H X1).mpr ⟨ZFMISC_1.product X1 Y1, heH, ?_⟩
    have hsp := FUNCT_1.apply_spec hdom1
    rw [(th50 hX1 hY1 hne).1] at hsp; exact hsp
  have hxX1 : x ∈ X1 := SETFAM_1.th3 hX1im x hx
  exact heA _ (ZFMISC_1.th87.mpr ⟨hxX1, hyY1⟩)

/-- `EQREL_1:53` (`Th53`) — `union (.:f.:H) = f.: union H`. -/
theorem th53 {X Y f H : TarskiSet.{u}} (hY : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (hH : SETFAM_1.isSubsetFamily H X) :
    TARSKI.union (RELAT_1.image (FUNCT_3.imageFunc f) H) = RELAT_1.image f (TARSKI.union H) := by
  have hdomf : RELAT_1.dom f = X := hf.2.1 hY
  apply eq_of_sub
  · intro y hy
    obtain ⟨U, hyU, hUim⟩ := (TARSKI.def4 _ y).mp hy
    obtain ⟨A, hAH, hAU⟩ := (mem_image_iff _ H U).mp hUim
    have hAsub : A ⊆ RELAT_1.dom f := hdomf.symm ▸ (ZFMISC_1.def1 X A).mp (hH A hAH)
    have hAdom : A ∈ RELAT_1.dom (FUNCT_3.imageFunc f) := by
      rw [FUNCT_3.imageFunc_dom]; exact (ZFMISC_1.def1 _ A).mpr hAsub
    have hUeq : U = RELAT_1.image f A := by
      rw [← FUNCT_3.def1 hAsub]
      exact (FUNCT_3.imageFunc_isFunction f).2 _ _ _ hAU (FUNCT_1.apply_spec hAdom)
    obtain ⟨x, hxA, hxy⟩ := (mem_image_iff f A y).mp (hUeq ▸ hyU)
    exact (mem_image_iff f _ y).mpr ⟨x, (TARSKI.def4 H x).mpr ⟨A, hxA, hAH⟩, hxy⟩
  · intro y hy
    obtain ⟨x, hxU, hxy⟩ := (mem_image_iff f _ y).mp hy
    obtain ⟨A, hxA, hAH⟩ := (TARSKI.def4 H x).mp hxU
    have hAsub : A ⊆ RELAT_1.dom f := hdomf.symm ▸ (ZFMISC_1.def1 X A).mp (hH A hAH)
    have hAdom : A ∈ RELAT_1.dom (FUNCT_3.imageFunc f) := by
      rw [FUNCT_3.imageFunc_dom]; exact (ZFMISC_1.def1 _ A).mpr hAsub
    refine (TARSKI.def4 _ y).mpr ⟨RELAT_1.image f A, (mem_image_iff f A y).mpr ⟨x, hxA, hxy⟩, ?_⟩
    refine (mem_image_iff _ H _).mpr ⟨A, hAH, ?_⟩
    have hsp := FUNCT_1.apply_spec hAdom
    rw [FUNCT_3.def1 hAsub] at hsp; exact hsp

/-- `EQREL_1:54` (`Th54`) — `union (union a) = union { union A | A ∈ a }`. -/
theorem th54 {X a : TarskiSet.{u}} (ha : SETFAM_1.isSubsetFamily a X) :
    TARSKI.union (TARSKI.union a) =
      TARSKI.union (CLASSES1.sep (ZFMISC_1.bool (TARSKI.union (TARSKI.union a)))
        (fun U => ∃ A, A ∈ a ∧ U = TARSKI.union A)) := by
  have _ := ha
  apply eq_of_sub
  · intro x hx
    obtain ⟨B, hxB, hBU⟩ := (TARSKI.def4 _ x).mp hx
    obtain ⟨A, hBA, hAa⟩ := (TARSKI.def4 a B).mp hBU
    refine (TARSKI.def4 _ x).mpr ⟨TARSKI.union A, (TARSKI.def4 A x).mpr ⟨B, hxB, hBA⟩,
      mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun y hy => by
        obtain ⟨C, hyC, hCA⟩ := (TARSKI.def4 A y).mp hy
        exact (TARSKI.def4 _ y).mpr ⟨C, hyC, (TARSKI.def4 a C).mpr ⟨A, hCA, hAa⟩⟩), A, hAa, rfl⟩⟩
  · intro x hx
    obtain ⟨U, hxU, hUS⟩ := (TARSKI.def4 _ x).mp hx
    exact (ZFMISC_1.def1 _ U).mp (mem_sep_iff.mp hUS).1 x hxU

/-- `EQREL_1:55` (`Th55`) — If `union D = X`, `A ⊆ D`, `B = union A`, then `X \ B ⊆ union (D \ A)`. -/
theorem th55 {X D A B : TarskiSet.{u}} (hU : TARSKI.union D = X) (hB : B = TARSKI.union A) :
    X \ B ⊆ TARSKI.union (D \ A) := by
  intro x hx
  have ⟨hxX, hxnB⟩ := (XBOOLE_0.def5 X B x).mp hx
  obtain ⟨C, hxC, hCD⟩ := (TARSKI.def4 D x).mp (hU.symm ▸ hxX)
  refine (TARSKI.def4 _ x).mpr ⟨C, hxC, (XBOOLE_0.def5 D A C).mpr ⟨hCD, fun hCA => ?_⟩⟩
  exact hxnB (hB.symm ▸ (TARSKI.def4 A x).mpr ⟨C, hxC, hCA⟩)

/-- `EQREL_1:56` (`Th56`) — Factoring `G` through `F` when `F.x = F.x' → G.x = G.x'`. -/
theorem th56 {X Y Z F G : TarskiSet.{u}} (hY : Y ≠ ∅) (hZ : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G X Z)
    (hfac : ∀ x x', x ∈ X → x' ∈ X → FUNCT_1.apply F x = FUNCT_1.apply F x' →
      FUNCT_1.apply G x = FUNCT_1.apply G x') :
    ∃ H, FUNCT_2.isFunctionOf H Y Z ∧ RELAT_1.comp F H = G := by
  obtain ⟨z0, hz0⟩ := XBOOLE_0.th7 hZ
  letI : ∀ y, Decidable (∃ x, x ∈ X ∧ FUNCT_1.apply F x = y) := fun _ => Classical.propDecidable _
  let hfun : TarskiSet.{u} → TarskiSet.{u} := fun y =>
    if h : ∃ x, x ∈ X ∧ FUNCT_1.apply F x = y then FUNCT_1.apply G (Classical.choose h) else z0
  let H := VALUED_1.mkFun Y hfun
  have hHfun := VALUED_1.mkFun_isFunction Y hfun
  have hHdom : RELAT_1.dom H = Y := VALUED_1.mkFun_dom Y hfun
  have hGdom : RELAT_1.dom G = X := hG.2.1 hZ
  have hFdom : RELAT_1.dom F = X := hF.2.1 hY
  have hGrng : ∀ x, x ∈ X → FUNCT_1.apply G x ∈ Z := fun x hx =>
    (ZFMISC_1.th87.mp (hG.1.2 _ (FUNCT_1.apply_spec (hGdom ▸ hx)))).2
  have hFrng : ∀ x, x ∈ X → FUNCT_1.apply F x ∈ Y := fun x hx =>
    (ZFMISC_1.th87.mp (hF.1.2 _ (FUNCT_1.apply_spec (hFdom ▸ hx)))).2
  have hHrng : RELAT_1.rng H ⊆ Z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hHfun.2).mp hz
    rw [VALUED_1.mkFun_apply (hHdom ▸ hy)]
    dsimp only [hfun]
    by_cases h : ∃ x, x ∈ X ∧ FUNCT_1.apply F x = y
    · rw [dite_eq_left h]; exact hGrng _ (Classical.choose_spec h).1
    · rw [dite_eq_right h]; exact hz0
  have hHO : FUNCT_2.isFunctionOf H Y Z :=
    ⟨⟨hHfun, RELSET_1.th4 hHfun.1 (fun _ hx => hHdom ▸ hx) hHrng⟩,
     ⟨fun _ => hHdom, fun h => (hZ h).elim⟩⟩
  refine ⟨H, hHO, FUNCT_1.th2 (FUNCT_1.comp_isFunction hF.1.1 hHfun) hG.1.1 ?_ ?_⟩
  · have hsub : RELAT_1.rng F ⊆ RELAT_1.dom H := by
      rw [hHdom]; intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hy
      exact hFrng x (hFdom ▸ hx)
    rw [RELAT_1.th27 hsub, hFdom, hGdom]
  · intro x hx
    have hxF : x ∈ RELAT_1.dom F := ((FUNCT_1.th11 hF.1.1.2).mp hx).1
    have hxX : x ∈ X := hFdom ▸ hxF
    rw [FUNCT_1.th12 hF.1.1.2 hHfun.2 hx, VALUED_1.mkFun_apply (hFrng x hxX)]
    dsimp only [hfun]
    have hex : ∃ x', x' ∈ X ∧ FUNCT_1.apply F x' = FUNCT_1.apply F x := ⟨x, hxX, rfl⟩
    rw [dite_eq_left hex]
    exact hfac _ x (Classical.choose_spec hex).1 hxX (Classical.choose_spec hex).2

/-- `EQREL_1:57` (`Th57`) — `F"{y} ⊆ (G * F)"{G.y}`. -/
theorem th57 {X Y Z y F G : TarskiSet.{u}} (hZ : Z ≠ ∅) (hy : y ∈ Y)
    (_hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G Y Z) :
    RELAT_1.invimage F (TARSKI.singleton y) ⊆
      RELAT_1.invimage (RELAT_1.comp F G) (TARSKI.singleton (FUNCT_1.apply G y)) := by
  intro x hx
  obtain ⟨y', hy', hxy'⟩ := (mem_invimage_iff F _ x).mp hx
  rw [(TARSKI.def1 y y').mp hy'] at hxy'
  have hyG : y ∈ RELAT_1.dom G := (hG.2.1 hZ).symm ▸ hy
  exact (mem_invimage_iff _ _ x).mpr
    ⟨FUNCT_1.apply G y, (TARSKI.def1 _ _).mpr rfl,
     (RELAT_1.def8 F G x (FUNCT_1.apply G y)).mpr ⟨y, hxy', FUNCT_1.apply_spec hyG⟩⟩

/-- `EQREL_1:58` (`Th58`) — `[:F, id Z:].(x, z) = [F.x, z]`. -/
theorem th58 {X Y Z F x z : TarskiSet.{u}} (hY : Y ≠ ∅) (hx : x ∈ X) (hz : z ∈ Z)
    (hF : FUNCT_2.isFunctionOf F X Y) :
    FUNCT_1.apply (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.pair x z) =
      TARSKI.pair (FUNCT_1.apply F x) z := by
  have hxF : x ∈ RELAT_1.dom F := (hF.2.1 hY).symm ▸ hx
  have hzI : z ∈ RELAT_1.dom (RELAT_1.id Z) := RELAT_1.th45.1.symm ▸ hz
  change BINOP_1.apply2 (FUNCT_3.productFunc F (RELAT_1.id Z)) x z = _; rw [FUNCT_3.def8 hxF hzI, FUNCT_1.th18 hz]

/-- `EQREL_1:59` (`Th59`) — `[:F, id Z:].:[:A, B:] = [:F.:A, B:]`. -/
theorem th59 {X Y Z F A B : TarskiSet.{u}} (hB : B ⊆ Z)
    (hF : FUNCT_2.isFunctionOf F X Y) :
    RELAT_1.image (FUNCT_3.productFunc F (RELAT_1.id Z)) (ZFMISC_1.product A B) =
      ZFMISC_1.product (RELAT_1.image F A) B := by
  apply eq_of_sub
  · intro q hq
    obtain ⟨p, hpAB, hpq⟩ := (mem_image_iff _ _ q).mp hq
    obtain ⟨a, b, haA, hbB, rfl⟩ := (ZFMISC_1.def2 A B p).mp hpAB
    have hdom := (mem_dom_iff _ _).mpr ⟨q, hpq⟩
    rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1] at hdom
    have ⟨haF, hbZ⟩ := ZFMISC_1.th87.mp hdom
    have heq := (FUNCT_3.productFunc_isFunction F (RELAT_1.id Z)).2 _ _ _ hpq
      (FUNCT_1.apply_spec (by rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1]; exact ZFMISC_1.th87.mpr ⟨haF, hbZ⟩))
    have hap : FUNCT_1.apply (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.pair a b) = TARSKI.pair (FUNCT_1.apply F a) b := by
      change BINOP_1.apply2 (FUNCT_3.productFunc F (RELAT_1.id Z)) a b = _
      rw [FUNCT_3.def8 haF (RELAT_1.th45.1.symm ▸ hbZ), FUNCT_1.th18 hbZ]
    rw [heq, hap]
    exact ZFMISC_1.th87.mpr ⟨(mem_image_iff F A _).mpr ⟨a, haA, FUNCT_1.apply_spec haF⟩, hbB⟩
  · intro q hq
    obtain ⟨y, b, hy, hbB, rfl⟩ := (ZFMISC_1.def2 _ B q).mp hq
    obtain ⟨a, haA, hay⟩ := (mem_image_iff F A y).mp hy
    have haF : a ∈ RELAT_1.dom F := (mem_dom_iff F a).mpr ⟨y, hay⟩
    have hbZ : b ∈ Z := hB b hbB
    have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.productFunc F (RELAT_1.id Z)) := by
      rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1]; exact ZFMISC_1.th87.mpr ⟨haF, hbZ⟩
    have hsp := FUNCT_1.apply_spec hdom
    have hap : FUNCT_1.apply (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.pair a b) = TARSKI.pair (FUNCT_1.apply F a) b := by
      change BINOP_1.apply2 (FUNCT_3.productFunc F (RELAT_1.id Z)) a b = _
      rw [FUNCT_3.def8 haF (RELAT_1.th45.1.symm ▸ hbZ), FUNCT_1.th18 hbZ]
    have hFa : FUNCT_1.apply F a = y := hF.1.1.2 a _ y (FUNCT_1.apply_spec haF) hay
    rw [hap, hFa] at hsp
    exact (mem_image_iff _ _ _).mpr ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨haA, hbB⟩, hsp⟩

/-- `EQREL_1:60` (`Th60`) — `[:F, id Z:]"{[y, z]} = [:F"{y}, {z}:]`. -/
theorem th60 {X Y Z F y z : TarskiSet.{u}} (hz : z ∈ Z)
    (hF : FUNCT_2.isFunctionOf F X Y) :
    RELAT_1.invimage (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.singleton (TARSKI.pair y z)) =
      ZFMISC_1.product (RELAT_1.invimage F (TARSKI.singleton y)) (TARSKI.singleton z) := by
  apply eq_of_sub
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := (mem_invimage_iff _ _ p).mp hp
    rw [(TARSKI.def1 _ q).mp hq] at hpq
    have hdom := (mem_dom_iff _ p).mpr ⟨TARSKI.pair y z, hpq⟩
    rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1] at hdom
    obtain ⟨a, b, haF, hbZ, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hdom
    have heq := (FUNCT_3.productFunc_isFunction F (RELAT_1.id Z)).2 _ _ _ hpq
      (FUNCT_1.apply_spec (by rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1]; exact ZFMISC_1.th87.mpr ⟨haF, hbZ⟩))
    have hap : FUNCT_1.apply (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.pair a b) = TARSKI.pair (FUNCT_1.apply F a) b := by change BINOP_1.apply2 (FUNCT_3.productFunc F (RELAT_1.id Z)) a b = _; rw [FUNCT_3.def8 haF (RELAT_1.th45.1.symm ▸ hbZ), FUNCT_1.th18 hbZ]
    rw [hap] at heq
    have ⟨ey, ez⟩ := XTUPLE_0.th1 heq
    refine ZFMISC_1.th87.mpr ⟨(mem_invimage_iff F _ a).mpr ⟨y, (TARSKI.def1 y y).mpr rfl, ?_⟩,
      (TARSKI.def1 z b).mpr ez.symm⟩
    have hsp := FUNCT_1.apply_spec haF
    rw [← ey] at hsp; exact hsp
  · intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    rw [(TARSKI.def1 z b).mp hb]
    obtain ⟨y', hy', hay'⟩ := (mem_invimage_iff F _ a).mp ha
    rw [(TARSKI.def1 y y').mp hy'] at hay'
    have haF : a ∈ RELAT_1.dom F := (mem_dom_iff F a).mpr ⟨y, hay'⟩
    have hdom : TARSKI.pair a z ∈ RELAT_1.dom (FUNCT_3.productFunc F (RELAT_1.id Z)) := by
      rw [FUNCT_3.productFunc_dom F (RELAT_1.id Z), RELAT_1.th45.1]
      exact ZFMISC_1.th87.mpr ⟨haF, hz⟩
    refine (mem_invimage_iff _ _ _).mpr ⟨TARSKI.pair y z, (TARSKI.def1 _ _).mpr rfl, ?_⟩
    have hsp := FUNCT_1.apply_spec hdom
    have hFy : FUNCT_1.apply F a = y := hF.1.1.2 a _ y (FUNCT_1.apply_spec haF) hay'
    have hap : FUNCT_1.apply (FUNCT_3.productFunc F (RELAT_1.id Z)) (TARSKI.pair a z) = TARSKI.pair (FUNCT_1.apply F a) z := by change BINOP_1.apply2 (FUNCT_3.productFunc F (RELAT_1.id Z)) a z = _; rw [FUNCT_3.def8 haF (RELAT_1.th45.1.symm ▸ hz), FUNCT_1.th18 hz]
    rw [hap, hFy] at hsp
    exact hsp

/-- `EQREL_1:61` (`Th61`) — For `D : Subset-Family of X` and `A ⊆ D`, `union A ⊆ X`. -/
theorem th61 {X D A : TarskiSet.{u}} (hD : SETFAM_1.isSubsetFamily D X) (hA : A ⊆ D) :
    TARSKI.union A ⊆ X := fun x hx => by
  obtain ⟨B, hxB, hBA⟩ := (TARSKI.def4 A x).mp hx
  exact (ZFMISC_1.def1 X B).mp (hD B (hA B hBA)) x hxB

/-- `EQREL_1:62` (`Th62`) — For partition `D` of `X` and `A, B ⊆ D`, `union (A ∩ B) = union A ∩ union B`. -/
theorem th62 {X D A B : TarskiSet.{u}} (hD : isPartition X D) (hA : A ⊆ D) (hB : B ⊆ D) :
    TARSKI.union (A ∩ B) = TARSKI.union A ∩ TARSKI.union B := by
  apply eq_of_sub
  · intro x hx
    obtain ⟨C, hxC, hCAB⟩ := (TARSKI.def4 _ x).mp hx
    have ⟨hCA, hCB⟩ := (XBOOLE_0.def4 A B C).mp hCAB
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨(TARSKI.def4 A x).mpr ⟨C, hxC, hCA⟩, (TARSKI.def4 B x).mpr ⟨C, hxC, hCB⟩⟩
  · intro x hx
    have ⟨hxA, hxB⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    obtain ⟨C1, hx1, h1A⟩ := (TARSKI.def4 A x).mp hxA
    obtain ⟨C2, hx2, h2B⟩ := (TARSKI.def4 B x).mp hxB
    rcases (hD.2.2 C1 (hA C1 h1A)).2 C2 (hB C2 h2B) with rfl | hdisj
    · exact (TARSKI.def4 _ x).mpr ⟨C1, hx1, (XBOOLE_0.def4 A B C1).mpr ⟨h1A, h2B⟩⟩
    · exact ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 C1 C2 x).mpr ⟨hx1, hx2⟩)).elim

/-- `EQREL_1:63` (`Th63`) — For partition `D` of `X`, `A ⊆ D`, `B = union A`, `X \ B = union (D \ A)`. -/
theorem th63 {X D A B : TarskiSet.{u}} (hD : isPartition X D) (hA : A ⊆ D) (hB : B = TARSKI.union A) :
    X \ B = TARSKI.union (D \ A) := by
  rw [hB, ← hD.2.1]; exact th43 hD hA

/-- `EQREL_1:64` (`Th64`) — For non-empty `X` and equivalence relation `E`, `Class E ≠ ∅`. -/
theorem th64 {X E : TarskiSet.{u}} (hX : X ≠ ∅) (hE : isEquivalenceRelation X E) :
    Classes X E ≠ ∅ :=
  partition_nonempty hX (th33 hE)

/-- `EQREL_1:def 9` — Canonical projection `proj D : Function of X, D` with `p ∈ (proj D).p`. -/
noncomputable def proj (X D : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun X (fun p => EqClass X p D)

theorem proj_isFunctionOf {X D : TarskiSet.{u}} (hD : isPartition X D) (hneD : D ≠ ∅) :
    FUNCT_2.isFunctionOf (proj X D) X D := by
  have hf := VALUED_1.mkFun_isFunction X (fun p => EqClass X p D)
  have hdom : RELAT_1.dom (proj X D) = X := VALUED_1.mkFun_dom _ _
  have hrng : RELAT_1.rng (proj X D) ⊆ D := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hpX : p ∈ X := hdom ▸ hp
    rw [VALUED_1.mkFun_apply hpX]
    exact (EqClass_spec hpX hD).2
  exact ⟨⟨hf, RELSET_1.th4 hf.1 (fun _ hx => hdom ▸ hx) hrng⟩,
    ⟨fun _ => hdom, fun h => (hneD h).elim⟩⟩

theorem def9 {X D p : TarskiSet.{u}} (hD : isPartition X D) (hp : p ∈ X) :
    p ∈ FUNCT_1.apply (proj X D) p := by
  rw [proj, VALUED_1.mkFun_apply hp]
  exact (EqClass_spec hp hD).1

/-- `EQREL_1:65` (`Th65`) — For `p ∈ A ∈ D`, `A = (proj D).p`. -/
theorem th65 {X D p A : TarskiSet.{u}} (hD : isPartition X D) (hp : p ∈ X) (hAD : A ∈ D) (hpA : p ∈ A) :
    A = FUNCT_1.apply (proj X D) p := by
  rw [proj, VALUED_1.mkFun_apply hp]
  exact (def6 hp hD).mpr ⟨hpA, hAD⟩

/-- `EQREL_1:66` (`Th66`) — For `A ∈ D`, `A = (proj D)"{A}`. -/
theorem th66 {X D A : TarskiSet.{u}} (hD : isPartition X D) (hAD : A ∈ D) :
    A = RELAT_1.invimage (proj X D) (TARSKI.singleton A) := by
  have hdom : RELAT_1.dom (proj X D) = X := VALUED_1.mkFun_dom _ _
  have hf := VALUED_1.mkFun_isFunction X (fun p => EqClass X p D)
  apply eq_of_sub
  · intro p hpA
    have hpX : p ∈ X := hD.2.1 ▸ (TARSKI.def4 D p).mpr ⟨A, hpA, hAD⟩
    refine (mem_invimage_iff _ _ p).mpr ⟨A, (TARSKI.def1 A A).mpr rfl, ?_⟩
    have hsp := FUNCT_1.apply_spec (hdom.symm ▸ hpX)
    rw [← th65 hD hpX hAD hpA] at hsp; exact hsp
  · intro p hp
    obtain ⟨B, hBA, hpB⟩ := (mem_invimage_iff _ _ p).mp hp
    rw [(TARSKI.def1 A B).mp hBA] at hpB
    have hpX : p ∈ X := hdom ▸ (mem_dom_iff _ p).mpr ⟨A, hpB⟩
    have hEq : A = FUNCT_1.apply (proj X D) p := hf.2 p A _ hpB (FUNCT_1.apply_spec (hdom.symm ▸ hpX))
    exact hEq.symm ▸ def9 hD hpX

/-- `EQREL_1:67` (`Th67`) — For `A ⊆ D`, `(proj D)"A = union A`. -/
theorem th67 {X D A : TarskiSet.{u}} (hD : isPartition X D) (hA : A ⊆ D) :
    RELAT_1.invimage (proj X D) A = TARSKI.union A := by
  have hdom : RELAT_1.dom (proj X D) = X := VALUED_1.mkFun_dom _ _
  have hf := VALUED_1.mkFun_isFunction X (fun p => EqClass X p D)
  apply eq_of_sub
  · intro p hp
    obtain ⟨B, hBA, hpB⟩ := (mem_invimage_iff _ A p).mp hp
    have hpX : p ∈ X := hdom ▸ (mem_dom_iff _ p).mpr ⟨B, hpB⟩
    have hEq : B = FUNCT_1.apply (proj X D) p := hf.2 p B _ hpB (FUNCT_1.apply_spec (hdom.symm ▸ hpX))
    exact (TARSKI.def4 A p).mpr ⟨B, hEq.symm ▸ def9 hD hpX, hBA⟩
  · intro p hp
    obtain ⟨B, hpB, hBA⟩ := (TARSKI.def4 A p).mp hp
    have hpX : p ∈ X := hD.2.1 ▸ (TARSKI.def4 D p).mpr ⟨B, hpB, hA B hBA⟩
    refine (mem_invimage_iff _ A p).mpr ⟨B, hBA, ?_⟩
    have hsp := FUNCT_1.apply_spec (hdom.symm ▸ hpX)
    rw [← th65 hD hpX (hA B hBA) hpB] at hsp; exact hsp

/-- `EQREL_1:68` (`Th68`) — `proj D` is onto `D`: for `W ∈ D`, `∃ w ∈ X, (proj D).w = W`. -/
theorem th68 {X D W : TarskiSet.{u}} (hD : isPartition X D) (hWD : W ∈ D) :
    ∃ w, w ∈ X ∧ FUNCT_1.apply (proj X D) w = W := by
  obtain ⟨w, hwW⟩ := XBOOLE_0.th7 (hD.2.2 W hWD).1
  have hwX : w ∈ X := hD.2.1 ▸ (TARSKI.def4 D w).mpr ⟨W, hwW, hWD⟩
  exact ⟨w, hwX, (th65 hD hwX hWD hwW).symm⟩

/-- `EQREL_1:69` (`Th69`) — Saturated subset `W ⊆ X` satisfies `W = (proj D)"((proj D).:W)`. -/
theorem th69 {X D W : TarskiSet.{u}} (hD : isPartition X D) (hW : W ⊆ X)
    (hsat : ∀ B, B ∈ D → XBOOLE_0.meets B W → B ⊆ W) :
    W = RELAT_1.invimage (proj X D) (RELAT_1.image (proj X D) W) := by
  have hdom : RELAT_1.dom (proj X D) = X := VALUED_1.mkFun_dom _ _
  have hf := VALUED_1.mkFun_isFunction X (fun p => EqClass X p D)
  apply eq_of_sub
  · intro x hxW
    have hxX : x ∈ X := hW x hxW
    exact (mem_invimage_iff _ _ x).mpr
      ⟨FUNCT_1.apply (proj X D) x,
       (mem_image_iff _ W _).mpr ⟨x, hxW, FUNCT_1.apply_spec (hdom.symm ▸ hxX)⟩,
       FUNCT_1.apply_spec (hdom.symm ▸ hxX)⟩
  · intro x hx
    obtain ⟨B, hBim, hxB⟩ := (mem_invimage_iff _ _ x).mp hx
    obtain ⟨y, hyW, hyB⟩ := (mem_image_iff _ W B).mp hBim
    have hxX : x ∈ X := hdom ▸ (mem_dom_iff _ x).mpr ⟨B, hxB⟩
    have hyX : y ∈ X := hW y hyW
    have hBx : B = FUNCT_1.apply (proj X D) x := hf.2 x B _ hxB (FUNCT_1.apply_spec (hdom.symm ▸ hxX))
    have hBy : B = FUNCT_1.apply (proj X D) y := hf.2 y B _ hyB (FUNCT_1.apply_spec (hdom.symm ▸ hyX))
    have hBD : B ∈ D := by rw [hBx, proj, VALUED_1.mkFun_apply hxX]; exact (EqClass_spec hxX hD).2
    have hmeet : XBOOLE_0.meets B W := fun h0 =>
      (XBOOLE_0.empty_iff y).mp (h0 ▸ (XBOOLE_0.def4 B W y).mpr ⟨hBy.symm ▸ def9 hD hyX, hyW⟩)
    exact hsat B hBD hmeet x (hBx.symm ▸ def9 hD hxX)

/-- `EQREL_1:70` (`Th70`) — Blocks of a partition sharing an element are equal. -/
theorem th70 {X P x a b : TarskiSet.{u}} (hP : isPartition X P)
    (hxa : x ∈ a) (haP : a ∈ P) (hxb : x ∈ b) (hbP : b ∈ P) : a = b := by
  rcases (hP.2.2 a haP).2 b hbP with heq | hdisj
  · exact heq
  · exact ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 a b x).mpr ⟨hxa, hxb⟩)).elim

end EQREL_1
