module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XREGULAR
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCOP_1
public import MizarCCL.SETFAM_1
public import MizarCCL.MCART_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.CARD_1
public import MizarCCL.WELLORD2
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_1
public import MizarCCL.ABIAN
public import MizarCCL.FINSEQ_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.EQREL_1
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.MSUALG_5
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_5
public import MizarCCL.WAYBEL_0

/-!
# LATTICE5: Jónsson Theorem

Translation of Mizar MML article `LATTICE5` (Jarosław Gryko, 1997).
Every lower-bounded lattice `L` admits a one-to-one lattice homomorphism into
`EqRelLATT A` for some non-empty set `A` whose image has representation type `≤ 3`.
-/

@[expose] public section

namespace LATTICE5

open TarskiSet TARSKI

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.REAL :=
  NUMBERS.th19 n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))).mp rfl).1
  rw [← h1]; exact FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence ∅)

private theorem nat_isOrdinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : ORDINAL1.isOrdinal n :=
  ORDINAL1.natural_isOrdinal hn

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one :=
  NUMBERS.lm2.symm

private theorem num2_eq : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  change ORDINAL1.succ (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one
  rw [num1_eq_one, NAT_1.th38 one_isNatural]

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  rw [num2_eq]; exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem le_refl_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ≤ᵉ n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) hab hbc

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) hab hba

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hs := FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})
  have hlen := ((FINSEQ_1.th40 hs).mp rfl).1
  have hdom : RELAT_1.dom (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
    rw [← FINSEQ_1.def3 hs, hlen, ← h]; exact FINSEQ_1.seg_zero
  exact FINSEQ_1.singletonSeq_nonempty ∅ (RELAT_1.th41 hs.1.1 (Or.inl hdom))

private theorem lt_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ n +ᶜ FUNCT_3.one :=
  XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hn) zero_lt_one

private theorem le_lt_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_nat ha hb hc hab hbc.1, fun heq =>
    hbc.2 (le_antisymm_nat hb hc hbc.1 (heq ▸ hab))⟩

private theorem one_le_of_ne_zero {n : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hne : n ≠ (∅ : TarskiSet.{u})) : FUNCT_3.one ≤ᵉ n := by
  rcases XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal one_isNatural) with h | h
  · by_cases heq : n = FUNCT_3.one
    · rw [heq]; exact le_refl_nat one_isNatural
    · exact absurd (NAT_1.th14 hn ⟨h, heq⟩) hne
  · exact h

private theorem add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  rcases XXREAL_0.le_connected (nat_isExtReal hb) (nat_isExtReal (NAT_1.add_isNatural ha one_isNatural)) with hlt | hle
  · by_cases heq : b = a +ᶜ FUNCT_3.one
    · rw [heq]; exact le_refl_nat (NAT_1.add_isNatural ha one_isNatural)
    · have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp ⟨hlt, heq⟩
      exact absurd (le_antisymm_nat ha hb h.1 hba) h.2
  · exact hle

private theorem bottom_mem {L : ORDERS_2.RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hLB : YELLOW_0.isLowerBounded L) :
    YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hLB hL.2.2).1).1

/-! ## Local helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_union_iff {X x : TarskiSet.{u}} :
    x ∈ TARSKI.union X ↔ ∃ Y, x ∈ Y ∧ Y ∈ X :=
  TARSKI.def4 X x

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem mem_eq_of_sub {f g x : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hsub : f ⊆ g) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x = FUNCT_1.apply g x := by
  have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ g := hsub _ (FUNCT_1.def2.1 hx)
  exact ((FUNCT_1.th1 hg.2).mp hp).2

/-- Build a function `f : X → Y` from a Lean function `F : TarskiSet → TarskiSet`. -/
noncomputable def mkFunc (X : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda X F)

theorem mkFunc_spec (X : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkFunc X F) ∧ RELAT_1.dom (mkFunc X F) = X ∧
      ∀ x, x ∈ X → FUNCT_1.apply (mkFunc X F) x = F x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda X F)

theorem mkFunc_isFunctionOf {X Y : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, x ∈ X → F x ∈ Y) :
    FUNCT_2.isFunctionOf (mkFunc X F) X Y := by
  have ⟨hfn, hdom, happ⟩ := mkFunc_spec X F
  refine ⟨⟨hfn, ?_⟩, fun _ => hdom, fun hY => ?_⟩
  · intro z hz
    obtain ⟨x, y, rfl⟩ := hfn.1 z hz
    have ⟨hx, hy⟩ := (FUNCT_1.th1 hfn.2).mp hz
    rw [hdom] at hx
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ happ x hx ▸ hF x hx⟩
  · apply eq_of_sub
    · intro z hz
      obtain ⟨x, _, rfl⟩ := hfn.1 z hz
      have hx : x ∈ X := hdom ▸ (FUNCT_1.th1 hfn.2).mp hz |>.1
      exact absurd (hY ▸ hF x hx) (not_mem_empty _)
    · intro z hz; exact absurd hz (not_mem_empty _)

/-- Helper: equivalence relation from `isRelationOf`, reflexivity, symmetry, transitivity on `X`. -/
private theorem functionOf_isFunction {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : FUNCT_1.isFunction f := hf.1.1

private theorem functionOf_dom_sub {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.dom f ⊆ X := fun x hx => by
  obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hy)).1

private theorem functionOf_rng_sub {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hx)).2

private theorem mkEquivRel {X R : TarskiSet.{u}}
    (hrel : RELSET_1.isRelationOf R X X)
    (hrefl : ∀ x, x ∈ X → TARSKI.pair x x ∈ R)
    (hsym : ∀ x y, TARSKI.pair x y ∈ R → TARSKI.pair y x ∈ R)
    (htrans : ∀ x y z, TARSKI.pair x y ∈ R → TARSKI.pair y z ∈ R → TARSKI.pair x z ∈ R) :
    EQREL_1.isEquivalenceRelation X R := by
  have htot : PARTFUN1.isTotal R X := by
    apply eq_of_sub
    · intro x hx
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff R x).mp hx
      exact (ZFMISC_1.th87.mp (hrel _ hp)).1
    · intro x hx
      exact (RELAT_1.dom_iff R x).mpr ⟨x, hrefl x hx⟩
  refine ⟨hrel, htot, ?_, ?_⟩
  · intro x y _ _ hxy; exact hsym x y hxy
  · intro x y z _ _ _ hxy hyz; exact htrans x y z hxy hyz

/-! ## Preliminaries (`Th1`–`Th3`) -/

/-- `LATTICE5:1` — If `f = ⋃ rng F` for a function-yielding function `F`, then
    `dom f = ⋃ rng (doms F)`. -/
theorem th1 {f F : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (hF : FUNCT_1.isFunction F)
    (hFy : FUNCOP_1.isFunctionYielding F)
    (heq : f = TARSKI.union (RELAT_1.rng F)) :
    RELAT_1.dom f = TARSKI.union (RELAT_1.rng (FUNCT_6.doms F)) := by
  apply eq_of_sub
  · intro x hx
    have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ TARSKI.union (RELAT_1.rng F) :=
      heq ▸ FUNCT_1.def2.1 hx
    obtain ⟨g, hpg, hgrng⟩ := mem_union_iff.mp hp
    obtain ⟨u, hudom, rfl⟩ := (FUNCT_1.def3 hF.2).mp hgrng
    have hgu : FUNCT_1.isFunction (FUNCT_1.apply F u) := hFy u hudom
    have h22 := FUNCT_6.th22 hF hgu hudom rfl
    have hxin : x ∈ FUNCT_1.apply (FUNCT_6.doms F) u :=
      h22.2.1 ▸ (RELAT_1.dom_iff _ x).mpr ⟨_, hpg⟩
    exact mem_union_iff.mpr ⟨_, hxin,
      (FUNCT_1.def3 (FUNCT_6.doms_isFunction F).2).mpr ⟨u, h22.1, rfl⟩⟩
  · intro x hx
    obtain ⟨A, hxA, hArng⟩ := mem_union_iff.mp hx
    obtain ⟨u, hudom, rfl⟩ := (FUNCT_1.def3 (FUNCT_6.doms_isFunction F).2).mp hArng
    have huF : u ∈ RELAT_1.dom F := (FUNCT_6.th59 hF hFy) ▸ hudom
    have hgu : FUNCT_1.isFunction (FUNCT_1.apply F u) := hFy u huF
    have hxdom : x ∈ RELAT_1.dom (FUNCT_1.apply F u) :=
      (FUNCT_6.th22 hF hgu huF rfl).2.1 ▸ hxA
    have hp : TARSKI.pair x (FUNCT_1.apply (FUNCT_1.apply F u) x) ∈ FUNCT_1.apply F u :=
      FUNCT_1.def2.1 hxdom
    have hpf : TARSKI.pair x (FUNCT_1.apply (FUNCT_1.apply F u) x) ∈ f :=
      heq ▸ mem_union_iff.mpr ⟨_, hp, (FUNCT_1.def3 hF.2).mpr ⟨u, huF, rfl⟩⟩
    exact (RELAT_1.dom_iff f x).mpr ⟨_, hpf⟩

/-- `LATTICE5:2` — `[:⋃ A, ⋃ B:] = ⋃ { [:a, b:] | a ∈ A, b ∈ B }`. -/
theorem th2 {A B : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u})) (_hB : B ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product (TARSKI.union A) (TARSKI.union B) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union A) (TARSKI.union B)))
        (fun Z => ∃ a b, a ∈ A ∧ b ∈ B ∧ Z = ZFMISC_1.product a b)) := by
  apply eq_of_sub
  · intro p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 (TARSKI.union A) (TARSKI.union B) p).mp hp
    obtain ⟨a, hxa, haA⟩ := mem_union_iff.mp hx
    obtain ⟨b, hyb, hbB⟩ := mem_union_iff.mp hy
    have hsub : ZFMISC_1.product a b ⊆ ZFMISC_1.product (TARSKI.union A) (TARSKI.union B) :=
      ZFMISC_1.th96 (fun z hz => mem_union_iff.mpr ⟨a, hz, haA⟩)
        (fun z hz => mem_union_iff.mpr ⟨b, hz, hbB⟩)
    exact mem_union_iff.mpr ⟨ZFMISC_1.product a b, ZFMISC_1.th87.mpr ⟨hxa, hyb⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, a, b, haA, hbB, rfl⟩⟩
  · intro p hp
    obtain ⟨Z, hpZ, hZ⟩ := mem_union_iff.mp hp
    exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ Z).mp hZ).1 p hpZ

/-- `LATTICE5:3` — If `A` is `⊆`-linear, then `[:⋃ A, ⋃ A:] = ⋃ { [:a, a:] | a ∈ A }`. -/
theorem th3 {A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u}))
    (hlin : ∀ a b, a ∈ A → b ∈ A → a ⊆ b ∨ b ⊆ a) :
    ZFMISC_1.product (TARSKI.union A) (TARSKI.union A) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union A) (TARSKI.union A)))
        (fun Z => ∃ a, a ∈ A ∧ Z = ZFMISC_1.product a a)) := by
  apply eq_of_sub
  · intro p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 (TARSKI.union A) (TARSKI.union A) p).mp hp
    obtain ⟨a, hxa, haA⟩ := mem_union_iff.mp hx
    obtain ⟨b, hyb, hbA⟩ := mem_union_iff.mp hy
    rcases hlin a b haA hbA with hab | hba
    · have hsub : ZFMISC_1.product b b ⊆ ZFMISC_1.product (TARSKI.union A) (TARSKI.union A) :=
        ZFMISC_1.th96 (fun z hz => mem_union_iff.mpr ⟨b, hz, hbA⟩)
          (fun z hz => mem_union_iff.mpr ⟨b, hz, hbA⟩)
      exact mem_union_iff.mpr ⟨ZFMISC_1.product b b, ZFMISC_1.th87.mpr ⟨hab x hxa, hyb⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, b, hbA, rfl⟩⟩
    · have hsub : ZFMISC_1.product a a ⊆ ZFMISC_1.product (TARSKI.union A) (TARSKI.union A) :=
        ZFMISC_1.th96 (fun z hz => mem_union_iff.mpr ⟨a, hz, haA⟩)
          (fun z hz => mem_union_iff.mpr ⟨a, hz, haA⟩)
      exact mem_union_iff.mpr ⟨ZFMISC_1.product a a, ZFMISC_1.th87.mpr ⟨hxa, hba y hyb⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, a, haA, rfl⟩⟩
  · intro p hp
    obtain ⟨Z, hpZ, hZ⟩ := mem_union_iff.mp hp
    exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ Z).mp hZ).1 p hpZ

/-! ## `EqRelLATT A` (`Def1`, `Th4`–`Th10`, completeness cluster) -/

/-- `LATTICE5:def 1` — `EqRelLATT A = LattPOSet (EqRelLatt A)`. -/
noncomputable def EqRelLATT (A : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  LATTICE3.LattPOSet (MSUALG_5.EqRelLatt A)

theorem EqRelLATT_isPoset (A : TarskiSet.{u}) : ORDERS_2.isPoset (EqRelLATT A) :=
  LATTICE3.LattPOSet_isPoset (MSUALG_5.EqRelLatt_isLattice A)

theorem EqRelLATT_nonempty (A : TarskiSet.{u}) :
    (EqRelLATT A).carrier ≠ (∅ : TarskiSet.{u}) :=
  LATTICE3.LattPOSet_nonempty (MSUALG_5.EqRelLatt_isLattice A)

/-- Cluster registration: `EqRelLATT A` has infima and suprema. -/
theorem EqRelLATT_withSuprema (A : TarskiSet.{u}) : LATTICE3.withSuprema (EqRelLATT A) :=
  (LATTICE3.th11 (MSUALG_5.EqRelLatt_isLattice A)).1

theorem EqRelLATT_withInfima (A : TarskiSet.{u}) : LATTICE3.withInfima (EqRelLATT A) :=
  (LATTICE3.th11 (MSUALG_5.EqRelLatt_isLattice A)).2

/-- `LATTICE5:4` — `x ∈ (EqRelLATT A).carrier ↔ x is Equivalence_Relation of A`. -/
theorem th4 (A x : TarskiSet.{u}) :
    x ∈ (EqRelLATT A).carrier ↔ EQREL_1.isEquivalenceRelation A x :=
  MSUALG_5.th21

/-- `LATTICE5:5` — In `EqRelLatt A`, `x ⊑ y ↔ x ⊆ y`. -/
theorem th5 {A x y : TarskiSet.{u}}
    (hx : x ∈ (MSUALG_5.EqRelLatt A).carrier) (hy : y ∈ (MSUALG_5.EqRelLatt A).carrier) :
    LATTICES.le (MSUALG_5.EqRelLatt A).toJoinSemiLattStr x y ↔ x ⊆ y := by
  have hxE := MSUALG_5.th21.mp hx
  have hyE := MSUALG_5.th21.mp hy
  constructor
  · intro hle
    have hj : LATTICES.join (MSUALG_5.EqRelLatt A).toJoinSemiLattStr x y = y := hle
    rw [MSUALG_5.EqRelLatt_join hxE hyE] at hj
    have hsp := EQREL_1.eqJoin_spec hxE hyE
    exact hj ▸ XBOOLE_1.th1 XBOOLE_1.th7 hsp.2.1
  · intro hsub
    show LATTICES.join (MSUALG_5.EqRelLatt A).toJoinSemiLattStr x y = y
    rw [MSUALG_5.EqRelLatt_join hxE hyE]
    exact ((EQREL_1.def2 hxE hyE hyE).mpr
      ⟨XBOOLE_1.th8 hsub (subset_refl y),
        fun _ _ h => XBOOLE_1.th1 (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)) h⟩).symm

/-- `LATTICE5:6` — In `EqRelLATT A`, `a ≤ b ↔ a ⊆ b`. -/
theorem th6 {A a b : TarskiSet.{u}}
    (ha : a ∈ (EqRelLATT A).carrier) (hb : b ∈ (EqRelLATT A).carrier) :
    ORDERS_2.le (EqRelLATT A) a b ↔ a ⊆ b :=
  (LATTICE3.th7 ha hb).symm.trans (th5 ha hb)

/-- `LATTICE5:7` — In `LattPOSet L`, `a ⊓ b = L.meet a b`. -/
theorem th7 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ (LATTICE3.LattPOSet L).carrier)
    (hb : b ∈ (LATTICE3.LattPOSet L).carrier) :
    LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b = LATTICES.meet L.toMeetSemiLattStr a b := by
  have hP := LATTICE3.LattPOSet_isPoset hL
  have hI := (LATTICE3.th11 hL).2
  have hm := LATTICE3.posetMeet_spec hI ha hb
  have hm_mem : LATTICES.meet L.toMeetSemiLattStr a b ∈ (LATTICE3.LattPOSet L).carrier :=
    LATTICES.meet_mem hL.1 ha hb
  have hMA := hL.2.2.2.1
  have hMC := hL.2.2.2.2.1
  have hMAss := hL.2.2.2.2.2.1
  have hJA := hL.2.2.2.2.2.2
  have hle_a : ORDERS_2.le (LATTICE3.LattPOSet L) (LATTICES.meet L.toMeetSemiLattStr a b) a :=
    (LATTICE3.th7 hm_mem ha).mp (LATTICES.th6 hMA hMC ha hb)
  have hle_b : ORDERS_2.le (LATTICE3.LattPOSet L) (LATTICES.meet L.toMeetSemiLattStr a b) b :=
    (LATTICE3.th7 hm_mem hb).mp (by
      rw [hMC a b ha hb]; exact LATTICES.th6 hMA hMC hb ha)
  have h1 : ORDERS_2.le (LATTICE3.LattPOSet L) (LATTICES.meet L.toMeetSemiLattStr a b)
      (LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b) :=
    hm.2.2.2 _ hm_mem hle_a hle_b
  have h2 : ORDERS_2.le (LATTICE3.LattPOSet L) (LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b)
      (LATTICES.meet L.toMeetSemiLattStr a b) := by
    have hma : LATTICES.le L.toJoinSemiLattStr (LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b) a :=
      (LATTICE3.th7 hm.1 ha).mpr hm.2.1
    have hmb : LATTICES.le L.toJoinSemiLattStr (LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b) b :=
      (LATTICE3.th7 hm.1 hb).mpr hm.2.2.1
    have hma' := (LATTICES.th4 hMA hJA hm.1 ha).mp hma
    have hmb' := (LATTICES.th4 hMA hJA hm.1 hb).mp hmb
    have hmeq : LATTICES.meet L.toMeetSemiLattStr (LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b)
        (LATTICES.meet L.toMeetSemiLattStr a b) = LATTICE3.posetMeet (LATTICE3.LattPOSet L) a b := by
      rw [hMAss _ a b hm.1 ha hb, hma', hmb']
    exact (LATTICE3.th7 hm.1 hm_mem).mp ((LATTICES.th4 hMA hJA hm.1 hm_mem).mpr hmeq)
  exact hP.2.2 _ _ hm.1 hm_mem h2 h1

/-- `LATTICE5:8` — In `EqRelLATT A`, `a ⊓ b = a ∩ b`. -/
theorem th8 {A a b : TarskiSet.{u}}
    (ha : a ∈ (EqRelLATT A).carrier) (hb : b ∈ (EqRelLATT A).carrier) :
    LATTICE3.posetMeet (EqRelLATT A) a b = a ∩ b :=
  (th7 (MSUALG_5.EqRelLatt_isLattice A) ha hb).trans
    (MSUALG_5.EqRelLatt_meet ((th4 A a).mp ha) ((th4 A b).mp hb))

/-- `LATTICE5:9` — In `LattPOSet L`, `a ⊔ b = L.join a b`. -/
theorem th9 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ (LATTICE3.LattPOSet L).carrier)
    (hb : b ∈ (LATTICE3.LattPOSet L).carrier) :
    LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b = LATTICES.join L.toJoinSemiLattStr a b := by
  have hP := LATTICE3.LattPOSet_isPoset hL
  have hS := (LATTICE3.th11 hL).1
  have hj := LATTICE3.posetJoin_spec hS ha hb
  have hj_mem : LATTICES.join L.toJoinSemiLattStr a b ∈ (LATTICE3.LattPOSet L).carrier :=
    LATTICES.join_mem hL.1 ha hb
  have hJC := hL.2.1
  have hJAss := hL.2.2.1
  have hMA := hL.2.2.2.1
  have hMC := hL.2.2.2.2.1
  have hJA := hL.2.2.2.2.2.2
  have ha_le : ORDERS_2.le (LATTICE3.LattPOSet L) a (LATTICES.join L.toJoinSemiLattStr a b) :=
    (LATTICE3.th7 ha hj_mem).mp (LATTICES.th5 hL.1 hMA hJA hJAss hMC ha hb)
  have hb_le : ORDERS_2.le (LATTICE3.LattPOSet L) b (LATTICES.join L.toJoinSemiLattStr a b) :=
    (LATTICE3.th7 hb hj_mem).mp (by
      rw [hJC a b ha hb]; exact LATTICES.th5 hL.1 hMA hJA hJAss hMC hb ha)
  have h1 : ORDERS_2.le (LATTICE3.LattPOSet L)
      (LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b) (LATTICES.join L.toJoinSemiLattStr a b) :=
    hj.2.2.2 _ hj_mem ha_le hb_le
  have h2 : ORDERS_2.le (LATTICE3.LattPOSet L) (LATTICES.join L.toJoinSemiLattStr a b)
      (LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b) :=
    (LATTICE3.th7 hj_mem hj.1).mp (by
      have h1' : LATTICES.join L.toJoinSemiLattStr a (LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b) =
          LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b := (LATTICE3.th7 ha hj.1).mpr hj.2.1
      have h2' : LATTICES.join L.toJoinSemiLattStr b (LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b) =
          LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b := (LATTICE3.th7 hb hj.1).mpr hj.2.2.1
      show LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b)
          (LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b) =
        LATTICE3.posetJoin (LATTICE3.LattPOSet L) a b
      rw [← hJAss a b _ ha hb hj.1, h2', h1'])
  exact hP.2.2 _ _ hj.1 hj_mem h1 h2

/-- `LATTICE5:10` — In `EqRelLATT A`, `a ⊔ b = eqJoin A a b`. -/
theorem th10 {A a b : TarskiSet.{u}}
    (ha : a ∈ (EqRelLATT A).carrier) (hb : b ∈ (EqRelLATT A).carrier) :
    LATTICE3.posetJoin (EqRelLATT A) a b = EQREL_1.eqJoin A a b :=
  (th9 (MSUALG_5.EqRelLatt_isLattice A) ha hb).trans
    (MSUALG_5.EqRelLatt_join ((th4 A a).mp ha) ((th4 A b).mp hb))

/-- `LATTICE5:def 2` (redefinition of `complete`) — A non-empty `RelStr` is complete iff
    every subset has an infimum. -/
theorem isComplete_iff {L : ORDERS_2.RelStr.{u}} (_hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.isCompletePoset L ↔
      ∀ X, X ⊆ L.carrier → ∃ a, a ∈ L.carrier ∧ LATTICE3.isLEThan L a X ∧
        ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a := by
  constructor
  · intro hcomp X _
    let Y := AXIOMS.sep L.carrier (fun c => LATTICE3.isLEThan L c X)
    obtain ⟨p, hp, hYp, hpmax⟩ := hcomp Y
    refine ⟨p, hp, ?_, fun b hb hle => hYp b hb ((AXIOMS.sep_iff _ _ b).mpr ⟨hb, hle⟩)⟩
    intro q hq hqX
    exact hpmax q hq (fun r _ hr => ((AXIOMS.sep_iff _ _ r).mp hr).2 q hq hqX)
  · intro hinf X
    let Y := AXIOMS.sep L.carrier (fun c => LATTICE3.isSetLEThan L X c)
    obtain ⟨p, hp, hpY, hpmin⟩ := hinf Y (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1)
    refine ⟨p, hp, ?_, fun r hr hXr => hpY r hr ((AXIOMS.sep_iff _ _ r).mpr ⟨hr, hXr⟩)⟩
    intro q hq hqX
    exact hpmin q hq (fun s _ hs => ((AXIOMS.sep_iff _ _ s).mp hs).2 q hq hqX)

/-- Cluster registration: `EqRelLATT A` is complete. -/
theorem EqRelLATT_isComplete (A : TarskiSet.{u}) :
    LATTICE3.isCompletePoset (EqRelLATT A) := by
  rw [isComplete_iff (EqRelLATT_nonempty A)]
  intro X hX
  by_cases hXe : X = (∅ : TarskiSet.{u})
  · refine ⟨EQREL_1.nabla A, (th4 A _).mpr (EQREL_1.th4 A),
      fun q _ hq => absurd (hXe ▸ hq) (not_mem_empty q), ?_⟩
    intro b hb _
    exact (th6 hb ((th4 A _).mpr (EQREL_1.th4 A))).mpr ((th4 A b).mp hb).1
  · let M := SETFAM_1.meet X
    have hM_eq : EQREL_1.isEquivalenceRelation A M := by
      obtain ⟨E0, hE0X⟩ := XBOOLE_0.th7 hXe
      have hE0 := (th4 A E0).mp (hX E0 hE0X)
      refine mkEquivRel
        (fun p hp => hE0.1 p ((SETFAM_1.def1 hXe).mp hp E0 hE0X))
        (fun x hx => (SETFAM_1.def1 hXe).mpr fun E hEX => by
          have hE := (th4 A E).mp (hX E hEX)
          have hfeq : RELAT_1.field E = A := EQREL_1.field_eq_of_total hE.1 hE.2.1
          exact EQREL_1.isEquivalenceRelation_isReflexive hE x (hfeq.symm ▸ hx))
        (fun x y hxy => (SETFAM_1.def1 hXe).mpr fun E hEX => by
          have hE := (th4 A E).mp (hX E hEX)
          have hfeq : RELAT_1.field E = A := EQREL_1.field_eq_of_total hE.1 hE.2.1
          have hp := (SETFAM_1.def1 hXe).mp hxy E hEX
          have ⟨hxA, hyA⟩ := ZFMISC_1.th87.mp (hE.1 _ hp)
          exact hE.2.2.1 x y (hfeq.symm ▸ hxA) (hfeq.symm ▸ hyA) hp)
        (fun x y z hxy hyz => (SETFAM_1.def1 hXe).mpr fun E hEX => by
          have hE := (th4 A E).mp (hX E hEX)
          have hfeq : RELAT_1.field E = A := EQREL_1.field_eq_of_total hE.1 hE.2.1
          have hp1 := (SETFAM_1.def1 hXe).mp hxy E hEX
          have hp2 := (SETFAM_1.def1 hXe).mp hyz E hEX
          have ⟨hxA, hyA⟩ := ZFMISC_1.th87.mp (hE.1 _ hp1)
          have ⟨_, hzA⟩ := ZFMISC_1.th87.mp (hE.1 _ hp2)
          exact hE.2.2.2 x y z (hfeq.symm ▸ hxA) (hfeq.symm ▸ hyA) (hfeq.symm ▸ hzA) hp1 hp2)
    refine ⟨M, (th4 A M).mpr hM_eq, ?_, ?_⟩
    · intro E hE hEX
      exact (th6 ((th4 A M).mpr hM_eq) hE).mpr
        (fun p hp => (SETFAM_1.def1 hXe).mp hp E hEX)
    · intro b hb hle
      refine (th6 hb ((th4 A M).mpr hM_eq)).mpr (fun p hp => (SETFAM_1.def1 hXe).mpr ?_)
      intro E hEX
      exact (th6 hb (hX E hEX)).mp (hle E (hX E hEX) hEX) p hp

/-! ## Homomorphisms, Sublattices, `are_joint_by`, and `type_of` (`Def3`–`Def4`, `Th11`–`Th13`) -/

/-- Mode `Homomorphism of L1, L2` — meet-preserving, join-preserving function `L1 → L2`. -/
def isHomomorphism (L1 L2 : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f L1.carrier L2.carrier ∧
    WAYBEL_0.isMeetPreserving L1 L2 f ∧
    WAYBEL_0.isJoinPreserving L1 L2 f

/-- Mode `Sublattice of L` — meet-inheriting, join-inheriting `SubRelStr` of `L`. -/
def isSublattice (L S : ORDERS_2.RelStr.{u}) : Prop :=
  YELLOW_0.isSubRelStr L S ∧ YELLOW_0.isMeetInheriting L S ∧ YELLOW_0.isJoinInheriting L S

/-- Cluster registration: constant map is a homomorphism between lattices. -/
theorem const_isHomomorphism {L1 L2 : ORDERS_2.RelStr.{u}}
    (h2 : ORDERS_2.isPoset L2)
    {c : TarskiSet.{u}} (hc : c ∈ L2.carrier) :
    isHomomorphism L1 L2 (FUNCOP_1.mapsTo L1.carrier c) := by
  let f := FUNCOP_1.mapsTo L1.carrier c
  have hdom : RELAT_1.dom f = L1.carrier := (FUNCOP_1.th13 L1.carrier c).1
  have hL2ne : L2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hc)
  have hfn : FUNCT_2.isFunctionOf f L1.carrier L2.carrier := by
    refine ⟨⟨FUNCOP_1.mapsTo_isFunction L1.carrier c, ?_⟩, fun _ => hdom, fun h => absurd h hL2ne⟩
    intro z hz
    obtain ⟨x, y, rfl⟩ := (FUNCOP_1.mapsTo_isFunction L1.carrier c).1 z hz
    have ⟨hx, hy⟩ := (FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction L1.carrier c).2).mp hz
    rw [hdom] at hx
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ (FUNCOP_1.th7 hx) ▸ hc⟩
  have himg : ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier →
      RELAT_1.image f (TARSKI.upair x y) = TARSKI.singleton c := fun x y hx hy => by
    apply eq_of_sub
    · intro z hz
      obtain ⟨w, hwf, hw⟩ := (RELAT_1.def13 f (TARSKI.upair x y) z).mp hz
      have hwc : w ∈ L1.carrier := ((TARSKI.def2 x y w).mp hw).elim (· ▸ hx) (· ▸ hy)
      have hz' := ((FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction L1.carrier c).2).mp hwf).2
      rw [FUNCOP_1.th7 hwc] at hz'
      exact (TARSKI.def1 c z).mpr hz'
    · intro z hz
      rw [(TARSKI.def1 c z).mp hz]
      refine (RELAT_1.def13 f (TARSKI.upair x y) c).mpr ⟨x, ?_, (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
      have hfc : FUNCT_1.apply f x = c := FUNCOP_1.th7 hx
      rw [← hfc]
      exact FUNCT_1.def2.1 (hdom.symm ▸ hx)
  refine ⟨hfn, ?_, ?_⟩
  · intro x y hx hy hex
    rw [himg x y hx hy]
    have hexC : YELLOW_0.exInfOf (TARSKI.singleton c) L2 :=
      ⟨c, hc, fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc,
        fun b _ hle => hle c hc ((TARSKI.def1 c c).mpr rfl),
        fun d hd hdle hdmax => h2.2.2 d c hd hc (hdle c hc ((TARSKI.def1 c c).mpr rfl))
          (hdmax c hc (fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc))⟩
    refine ⟨hexC, ?_⟩
    have hinf_eq : YELLOW_0.inf (TARSKI.singleton c) L2 = c :=
      ((YELLOW_0.def10 hexC).2.2.2 c hc (fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc)
        (fun b _ hle => hle c hc ((TARSKI.def1 c c).mpr rfl))).symm
    have hfp : FUNCT_1.apply f (YELLOW_0.inf (TARSKI.upair x y) L1) = c :=
      FUNCOP_1.th7 (YELLOW_0.def10 hex).1
    exact hinf_eq.trans hfp.symm
  · intro x y hx hy hex
    rw [himg x y hx hy]
    have hexC : YELLOW_0.exSupOf (TARSKI.singleton c) L2 :=
      ⟨c, hc, fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc,
        fun b _ hle => hle c hc ((TARSKI.def1 c c).mpr rfl),
        fun d hd hdle hdmin => h2.2.2 d c hd hc
          (hdmin c hc (fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc))
          (hdle c hc ((TARSKI.def1 c c).mpr rfl))⟩
    refine ⟨hexC, ?_⟩
    have hsup_eq : YELLOW_0.sup (TARSKI.singleton c) L2 = c :=
      ((YELLOW_0.def9 hexC).2.2.2 c hc (fun q _ hqc => (TARSKI.def1 c q).mp hqc ▸ h2.1 c hc)
        (fun b _ hle => hle c hc ((TARSKI.def1 c c).mpr rfl))).symm
    have hfp : FUNCT_1.apply f (YELLOW_0.sup (TARSKI.upair x y) L1) = c :=
      FUNCOP_1.th7 (YELLOW_0.def9 hex).1
    exact hsup_eq.trans hfp.symm

/-- Cluster registration: `L` itself is a strict sublattice of `L`. -/
theorem self_isSublattice {L : ORDERS_2.RelStr.{u}} (_hL : ORDERS_2.isPoset L) : isSublattice L L :=
  ⟨⟨subset_refl _, subset_refl _⟩,
    fun _ _ _ _ hex => (YELLOW_0.def10 hex).1,
    fun _ _ _ _ hex => (YELLOW_0.def9 hex).1⟩

/-- Cluster registration: `Image f` of a homomorphism `f : L1 → L2` is a sublattice of `L2`. -/
theorem Image_isSublattice {L1 L2 : ORDERS_2.RelStr.{u}}
    (h1 : ORDERS_2.isPoset L1) (_h2 : ORDERS_2.isPoset L2)
    (h1I : LATTICE3.withInfima L1) (h1S : LATTICE3.withSuprema L1)
    {f : TarskiSet.{u}} (hf : isHomomorphism L1 L2 f) :
    isSublattice L2 (YELLOW_2.Image L2 f) := by
  have hsub : YELLOW_0.isSubRelStr L2 (YELLOW_2.Image L2 f) :=
    ⟨fun y hy => functionOf_rng_sub hf.1 y hy, fun p hp => ((XBOOLE_0.def4 _ _ _).mp hp).1⟩
  have hfn := functionOf_isFunction hf.1
  refine ⟨hsub, ?_, ?_⟩
  · intro x y hx hy _
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hx
    obtain ⟨b, hb, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hy
    have ha1 : a ∈ L1.carrier := functionOf_dom_sub hf.1 a ha
    have hb1 : b ∈ L1.carrier := functionOf_dom_sub hf.1 b hb
    have hm1 := LATTICE3.posetMeet_spec h1I ha1 hb1
    have hex1 : YELLOW_0.exInfOf (TARSKI.upair a b) L1 :=
      ⟨LATTICE3.posetMeet L1 a b, hm1.1,
        fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hm1.2.1) (· ▸ hm1.2.2.1),
        fun c hc hle => hm1.2.2.2 c hc (hle a ha1 ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
          (hle b hb1 ((TARSKI.def2 a b b).mpr (Or.inr rfl))),
        fun d hd hdle hdmax => h1.2.2 d _ hd hm1.1
          (hm1.2.2.2 d hd (hdle a ha1 ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
            (hdle b hb1 ((TARSKI.def2 a b b).mpr (Or.inr rfl))))
          (hdmax _ hm1.1 fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hm1.2.1) (· ▸ hm1.2.2.1))⟩
    have hpres := hf.2.1 a b ha1 hb1 hex1
    have himg : RELAT_1.image f (TARSKI.upair a b) = TARSKI.upair (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
      apply eq_of_sub
      · intro z hz
        obtain ⟨w, hwf, hw⟩ := (RELAT_1.def13 f (TARSKI.upair a b) z).mp hz
        rcases (TARSKI.def2 a b w).mp hw with rfl | rfl
        · exact (TARSKI.def2 _ _ _).mpr (Or.inl ((FUNCT_1.th1 hfn.2).mp hwf).2)
        · exact (TARSKI.def2 _ _ _).mpr (Or.inr ((FUNCT_1.th1 hfn.2).mp hwf).2)
      · intro z hz
        rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
        · exact (RELAT_1.def13 _ _ _).mpr ⟨a, FUNCT_1.def2.1 ha, (TARSKI.def2 a b a).mpr (Or.inl rfl)⟩
        · exact (RELAT_1.def13 _ _ _).mpr ⟨b, FUNCT_1.def2.1 hb, (TARSKI.def2 a b b).mpr (Or.inr rfl)⟩
    have heq := hpres.2
    rw [himg] at heq
    rw [heq]
    have hdom_m : YELLOW_0.inf (TARSKI.upair a b) L1 ∈ RELAT_1.dom f := by
      have hL2ne' : L2.carrier ≠ (∅ : TarskiSet.{u}) :=
        fun he => not_mem_empty _ (he ▸ functionOf_rng_sub hf.1 _ hx)
      rw [hf.1.2.1 hL2ne']; exact (YELLOW_0.def10 hex1).1
    exact (FUNCT_1.def3 hfn.2).mpr ⟨_, hdom_m, rfl⟩
  · intro x y hx hy _
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hx
    obtain ⟨b, hb, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hy
    have ha1 : a ∈ L1.carrier := functionOf_dom_sub hf.1 a ha
    have hb1 : b ∈ L1.carrier := functionOf_dom_sub hf.1 b hb
    have hj1 := LATTICE3.posetJoin_spec h1S ha1 hb1
    have hex1 : YELLOW_0.exSupOf (TARSKI.upair a b) L1 :=
      ⟨LATTICE3.posetJoin L1 a b, hj1.1,
        fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hj1.2.1) (· ▸ hj1.2.2.1),
        fun c hc hge => hj1.2.2.2 c hc (hge a ha1 ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
          (hge b hb1 ((TARSKI.def2 a b b).mpr (Or.inr rfl))),
        fun d hd hdge hdmin => h1.2.2 d _ hd hj1.1
          (hdmin _ hj1.1 fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hj1.2.1) (· ▸ hj1.2.2.1))
          (hj1.2.2.2 d hd (hdge a ha1 ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
            (hdge b hb1 ((TARSKI.def2 a b b).mpr (Or.inr rfl))))⟩
    have hpres := hf.2.2 a b ha1 hb1 hex1
    have himg : RELAT_1.image f (TARSKI.upair a b) = TARSKI.upair (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
      apply eq_of_sub
      · intro z hz
        obtain ⟨w, hwf, hw⟩ := (RELAT_1.def13 f (TARSKI.upair a b) z).mp hz
        rcases (TARSKI.def2 a b w).mp hw with rfl | rfl
        · exact (TARSKI.def2 _ _ _).mpr (Or.inl ((FUNCT_1.th1 hfn.2).mp hwf).2)
        · exact (TARSKI.def2 _ _ _).mpr (Or.inr ((FUNCT_1.th1 hfn.2).mp hwf).2)
      · intro z hz
        rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
        · exact (RELAT_1.def13 _ _ _).mpr ⟨a, FUNCT_1.def2.1 ha, (TARSKI.def2 a b a).mpr (Or.inl rfl)⟩
        · exact (RELAT_1.def13 _ _ _).mpr ⟨b, FUNCT_1.def2.1 hb, (TARSKI.def2 a b b).mpr (Or.inr rfl)⟩
    have heq := hpres.2
    rw [himg] at heq
    rw [heq]
    have hdom_j : YELLOW_0.sup (TARSKI.upair a b) L1 ∈ RELAT_1.dom f := by
      have hL2ne' : L2.carrier ≠ (∅ : TarskiSet.{u}) :=
        fun he => not_mem_empty _ (he ▸ functionOf_rng_sub hf.1 _ hx)
      rw [hf.1.2.1 hL2ne']; exact (YELLOW_0.def9 hex1).1
    exact (FUNCT_1.def3 hfn.2).mpr ⟨_, hdom_j, rfl⟩

/-- `LATTICE5:def 3` — `x, y are_joint_by f, R1, R2`: `f` is a non-empty `FinSequence` of `X`
    from `x` to `y` alternating between `R1` (odd steps) and `R2` (even steps). -/
def are_joint_by (x y f R1 R2 : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply f FUNCT_3.one = x ∧
  FUNCT_1.apply f (FINSEQ_1.len f) = y ∧
  ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ FINSEQ_1.len f →
    (ABIAN.isOdd i → TARSKI.pair (FUNCT_1.apply f i) (FUNCT_1.apply f (i +ᶜ FUNCT_3.one)) ∈ R1) ∧
    (ABIAN.isEven i → TARSKI.pair (FUNCT_1.apply f i) (FUNCT_1.apply f (i +ᶜ FUNCT_3.one)) ∈ R2)

/-- `LATTICE5:11` — Constant sequence `o |-> x` joins `x, x` for reflexive `R1, R2`. -/
theorem th11 {X x o R1 R2 f : TarskiSet.{u}}
    (hx : x ∈ X) (ho : ORDINAL1.isNatural o) (hone : o ≠ (∅ : TarskiSet.{u}))
    (hR1 : RELAT_2.isReflexiveIn R1 X) (hR2 : RELAT_2.isReflexiveIn R2 X)
    (hf : f = FUNCOP_1.mapsTo (FINSEQ_1.Seg o) x) :
    are_joint_by x x f R1 R2 := by
  have h1le : FUNCT_3.one ≤ᵉ o := one_le_of_ne_zero ho hone
  have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg o :=
    (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, h1le⟩
  have hoseg : o ∈ FINSEQ_1.Seg o :=
    (FINSEQ_1.th1 ho).mpr ⟨h1le, le_refl_nat ho⟩
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg o := hf ▸ (FUNCOP_1.th13 (FINSEQ_1.Seg o) x).1
  have hfs : FINSEQ_1.isFinSequence f :=
    ⟨hf ▸ FUNCOP_1.mapsTo_isFunction _ _, ⟨o, ho, hdom⟩⟩
  have hlen : FINSEQ_1.len f = o := FINSEQ_1.len_eq_of_dom hfs ho hdom
  refine ⟨hf ▸ FUNCOP_1.th7 h1seg, ?_, ?_⟩
  · rw [hlen, hf]; exact FUNCOP_1.th7 hoseg
  · intro i hi h1i hilt
    rw [hlen] at hilt
    have hiseg : i ∈ FINSEQ_1.Seg o :=
      (FINSEQ_1.th1 hi).mpr ⟨h1i, hilt.1⟩
    have hi1n : ORDINAL1.isNatural (i +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hi one_isNatural
    have hi1seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg o := by
      refine (FINSEQ_1.th1 hi1n).mpr ⟨?_, add_one_le_of_lt hi ho hilt⟩
      exact le_trans_nat one_isNatural hi hi1n h1i (NAT_1.th11 hi one_isNatural)
    rw [hf, FUNCOP_1.th7 hiseg, FUNCOP_1.th7 hi1seg]
    exact ⟨fun _ => hR1 x hx, fun _ => hR2 x hx⟩

/-- `LATTICE5:12` — Padding a joining sequence of length `n` to any length `m ≥ n`. -/
theorem th12 {X x y R1 R2 n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hnm : n ≤ᵉ m)
    (hR1 : RELAT_2.isReflexiveIn R1 X) (hR2 : RELAT_2.isReflexiveIn R2 X)
    (hex : ∃ f, FINSEQ_1.isFinSequenceOf X f ∧ f ≠ (∅ : TarskiSet.{u}) ∧
      FINSEQ_1.len f = n ∧ are_joint_by x y f R1 R2) :
    ∃ h, FINSEQ_1.isFinSequenceOf X h ∧ h ≠ (∅ : TarskiSet.{u}) ∧
      FINSEQ_1.len h = m ∧ are_joint_by x y h R1 R2 := by
  classical
  obtain ⟨f, hfX, hfne, hlenf, hjf⟩ := hex
  have hdomf : RELAT_1.dom f = FINSEQ_1.Seg n := hlenf ▸ (FINSEQ_1.def3 hfX.1).symm
  have hnne : n ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    apply hfne
    have hdom0 : RELAT_1.dom f = (∅ : TarskiSet.{u}) := by
      rw [hdomf, h0]; exact FINSEQ_1.seg_zero
    exact RELAT_1.th41 hfX.1.1.1 (Or.inl hdom0)
  have h1len : FUNCT_3.one ≤ᵉ n := one_le_of_ne_zero hn hnne
  have h1lem : FUNCT_3.one ≤ᵉ m := le_trans_nat one_isNatural hn hm h1len hnm
  let h := mkFunc (FINSEQ_1.Seg m) (fun k => if k ≤ᵉ n then FUNCT_1.apply f k else y)
  have ⟨hhfn, hhdom, hhapp⟩ := mkFunc_spec (FINSEQ_1.Seg m) (fun k => if k ≤ᵉ n then FUNCT_1.apply f k else y)
  have hyX : y ∈ X := by
    have hnseg : n ∈ RELAT_1.dom f := hdomf ▸ (FINSEQ_1.th1 hn).mpr ⟨h1len, le_refl_nat hn⟩
    rw [← hjf.2.1, hlenf]
    exact hfX.2 _ ((FUNCT_1.def3 hfX.1.1.2).mpr ⟨n, hnseg, rfl⟩)
  have hhX : FINSEQ_1.isFinSequenceOf X h := by
    refine ⟨⟨hhfn, ⟨m, hm, hhdom⟩⟩, ?_⟩
    intro z hz
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hhfn.2).mp hz
    rw [hhdom] at hk
    rw [hhapp k hk]
    by_cases hkn : k ≤ᵉ n
    · rw [ite_eq_left hkn]
      have hk1 := ((FINSEQ_1.def1 m k).mp hk).2.1
      have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr ((FINSEQ_1.def1 m k).mp hk).1
      have hkdomf : k ∈ RELAT_1.dom f := hdomf ▸ (FINSEQ_1.th1 hknat).mpr ⟨hk1, hkn⟩
      exact hfX.2 _ ((FUNCT_1.def3 hfX.1.1.2).mpr ⟨k, hkdomf, rfl⟩)
    · rw [ite_eq_right hkn]; exact hyX
  have hhne : h ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have h1seg : FUNCT_3.one ∈ RELAT_1.dom h :=
      hhdom ▸ (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, h1lem⟩
    rw [h0, RELAT_1.th38.1] at h1seg
    exact not_mem_empty _ h1seg
  have hlenh : FINSEQ_1.len h = m := FINSEQ_1.len_eq_of_dom hhX.1 hm hhdom
  refine ⟨h, hhX, hhne, hlenh, ?_, ?_, ?_⟩
  · have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg m :=
      (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, h1lem⟩
    rw [hhapp _ h1seg, ite_eq_left h1len]; exact hjf.1
  · rw [hlenh]
    have hmseg : m ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hm).mpr ⟨h1lem, le_refl_nat hm⟩
    rw [hhapp _ hmseg]
    by_cases hmn : m ≤ᵉ n
    · rw [ite_eq_left hmn]
      have hmeqn : m = n := le_antisymm_nat hm hn hmn hnm
      rw [hmeqn, ← hlenf]; exact hjf.2.1
    · rw [ite_eq_right hmn]
  · intro i hi h1i hilt
    rw [hlenh] at hilt
    have hiseg : i ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hi).mpr ⟨h1i, hilt.1⟩
    have hi1n : ORDINAL1.isNatural (i +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hi one_isNatural
    have hi1seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg m :=
      (FINSEQ_1.th1 hi1n).mpr ⟨le_trans_nat one_isNatural hi hi1n h1i
        (NAT_1.th11 hi one_isNatural), add_one_le_of_lt hi hm hilt⟩
    rw [hhapp i hiseg, hhapp (i +ᶜ FUNCT_3.one) hi1seg]
    by_cases hlt : i <ᵉ n
    · have hle1 : i ≤ᵉ n := hlt.1
      have hle2 : i +ᶜ FUNCT_3.one ≤ᵉ n := add_one_le_of_lt hi hn hlt
      rw [ite_eq_left hle1, ite_eq_left hle2]
      exact hjf.2.2 i hi h1i (hlenf.symm ▸ hlt)
    · have hnle : n ≤ᵉ i := by
        rcases XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal hi) with h | h
        · exact h
        · by_cases heq : i = n
          · rw [heq]; exact le_refl_nat hn
          · exact absurd ⟨h, heq⟩ hlt
      have hnlt1 : ¬ (i +ᶜ FUNCT_3.one ≤ᵉ n) := by
        intro hle
        have h1lt : i <ᵉ i +ᶜ FUNCT_3.one := lt_add_one hi
        have hnlt : n <ᵉ i +ᶜ FUNCT_3.one := le_lt_trans_nat hn hi hi1n hnle h1lt
        exact hnlt.2 (le_antisymm_nat hn hi1n hnlt.1 hle)
      rw [ite_eq_right hnlt1]
      by_cases hin : i ≤ᵉ n
      · have hieqn : i = n := le_antisymm_nat hi hn hin hnle
        rw [ite_eq_left hin, hieqn, ← hlenf, hjf.2.1]
        exact ⟨fun _ => hR1 y hyX, fun _ => hR2 y hyX⟩
      · rw [ite_eq_right hin]
        exact ⟨fun _ => hR1 y hyX, fun _ => hR2 y hyX⟩

/-- Helper predicate for `type_of`: every `[x, y] ∈ e1 ⊔ e2` for `e1, e2 ∈ Y` is joined by
    a non-empty `FinSequence` of `X` of length `k`. -/
def isJointBound (X : TarskiSet.{u}) (Y : ORDERS_2.RelStr.{u}) (k : TarskiSet.{u}) : Prop :=
  ∀ e1 e2 x y, e1 ∈ Y.carrier → e2 ∈ Y.carrier →
    TARSKI.pair x y ∈ EQREL_1.eqJoin X e1 e2 →
    ∃ F, FINSEQ_1.isFinSequenceOf X F ∧ F ≠ (∅ : TarskiSet.{u}) ∧
      FINSEQ_1.len F = k ∧ are_joint_by x y F e1 e2

/-- Existence of `type_of Y` (`LATTICE5:def 4` existence). -/
theorem type_of_exists {X : TarskiSet.{u}} {Y : ORDERS_2.RelStr.{u}}
    (hY : isSublattice (EqRelLATT X) Y)
    (he : ∃ e, e ∈ Y.carrier ∧ e ≠ RELAT_1.id X)
    (ho : ∃ o, ORDINAL1.isNatural o ∧ isJointBound X Y o) :
    ∃ n, ORDINAL1.isNatural n ∧
      isJointBound X Y (n +ᶜ CARD_1.num2) ∧ ¬ isJointBound X Y (n +ᶜ FUNCT_3.one) := by
  obtain ⟨e, heY, hene⟩ := he
  have heEq : EQREL_1.isEquivalenceRelation X e := (th4 X e).mp (hY.1.1 e heY)
  have hnot1 : ¬ isJointBound X Y FUNCT_3.one := by
    intro hjb
    have hfeq : RELAT_1.field e = X := EQREL_1.field_eq_of_total heEq.1 heEq.2.1
    have hid_sub : RELAT_1.id X ⊆ e :=
      RELAT_1.th47 fun x hx => EQREL_1.isEquivalenceRelation_isReflexive heEq x (hfeq.symm ▸ hx)
    have hnot_sub : ¬ e ⊆ RELAT_1.id X := fun hsub => hene (eq_of_sub hsub hid_sub)
    have hexp : ∃ p, p ∈ e ∧ p ∉ RELAT_1.id X := Classical.byContradiction fun h =>
      hnot_sub fun p hp => Classical.byContradiction fun hpn => h ⟨p, hp, hpn⟩
    obtain ⟨p, hpe, hpnot⟩ := hexp
    obtain ⟨x, y, hxX, _, rfl⟩ := (ZFMISC_1.def2 X X p).mp (heEq.1 p hpe)
    have hxyne : x ≠ y := fun hxy => hpnot ((RELAT_1.def10 X x y).mpr ⟨hxX, hxy⟩)
    have hjoin : TARSKI.pair x y ∈ EQREL_1.eqJoin X e e := by
      rw [EQREL_1.th14 heEq]; exact hpe
    obtain ⟨F, _, _, hlenF, hF1, hFend, _⟩ := hjb e e x y heY heY hjoin
    rw [hlenF] at hFend
    exact hxyne (hF1.symm.trans hFend)
  obtain ⟨o, honat, hjo⟩ := ho
  have hex_k : ∃ n, ORDINAL1.isNatural n ∧ isJointBound X Y (n +ᶜ CARD_1.num2) := by
    refine ⟨o, honat, fun e1 e2 x y h1 h2 hxy => ?_⟩
    have h1Eq := (th4 X e1).mp (hY.1.1 e1 h1)
    have h2Eq := (th4 X e2).mp (hY.1.1 e2 h2)
    exact th12 honat (NAT_1.add_isNatural honat two_isNatural)
      (NAT_1.th11 honat two_isNatural)
      (fun u hu => EQREL_1.isEquivalenceRelation_isReflexive h1Eq u ((EQREL_1.field_eq_of_total h1Eq.1 h1Eq.2.1).symm ▸ hu))
      (fun u hu => EQREL_1.isEquivalenceRelation_isReflexive h2Eq u ((EQREL_1.field_eq_of_total h2Eq.1 h2Eq.2.1).symm ▸ hu))
      (hjo e1 e2 x y h1 h2 hxy)
  have hmin : ∀ k, ORDINAL1.isNatural k → isJointBound X Y (k +ᶜ CARD_1.num2) →
      ∃ n, ORDINAL1.isNatural n ∧ isJointBound X Y (n +ᶜ CARD_1.num2) ∧
        ¬ isJointBound X Y (n +ᶜ FUNCT_3.one) := by
    intro k hkn
    refine NAT_1.sch_NatInd
      (fun m => isJointBound X Y (m +ᶜ CARD_1.num2) →
        ∃ n, ORDINAL1.isNatural n ∧ isJointBound X Y (n +ᶜ CARD_1.num2) ∧
          ¬ isJointBound X Y (n +ᶜ FUNCT_3.one))
      ?_ ?_ k hkn
    · intro hj0
      refine ⟨∅, zero_isNatural, hj0, ?_⟩
      rw [XCMPLX_0.add_comm (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp zero_isNatural))
        (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural)),
        XCMPLX_0.add_real (nat_isReal one_isNatural) (nat_isReal zero_isNatural),
        ARYTM_0.th11 (nat_isReal one_isNatural) (nat_isReal zero_isNatural) rfl]
      exact hnot1
    · intro m hmn ih hjm1
      by_cases hprev : isJointBound X Y (m +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one)
      · have h2eq : m +ᶜ CARD_1.num2 = m +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one := by
          rw [num2_eq]
          exact XCMPLX_1.th1 (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp hmn))
            (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural))
            (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural))
        exact ih (h2eq ▸ hprev)
      · exact ⟨m +ᶜ FUNCT_3.one, NAT_1.add_isNatural hmn one_isNatural, hjm1, hprev⟩
  obtain ⟨k, hkn, hjk⟩ := hex_k
  exact hmin k hkn hjk

/-- `LATTICE5:def 4` — `type_of Y`: the representation type of a sublattice `Y` of `EqRelLATT X`. -/
noncomputable def type_of (X : TarskiSet.{u}) (Y : ORDERS_2.RelStr.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ n, ORDINAL1.isNatural n ∧
      isJointBound X Y (n +ᶜ CARD_1.num2) ∧ ¬ isJointBound X Y (n +ᶜ FUNCT_3.one) then
    Classical.choose h
  else (∅ : TarskiSet.{u})

theorem def4 {X : TarskiSet.{u}} {Y : ORDERS_2.RelStr.{u}}
    (hY : isSublattice (EqRelLATT X) Y)
    (he : ∃ e, e ∈ Y.carrier ∧ e ≠ RELAT_1.id X)
    (ho : ∃ o, ORDINAL1.isNatural o ∧ isJointBound X Y o) :
    ORDINAL1.isNatural (type_of X Y) ∧
      isJointBound X Y (type_of X Y +ᶜ CARD_1.num2) ∧
      ¬ isJointBound X Y (type_of X Y +ᶜ FUNCT_3.one) := by
  have hex := type_of_exists hY he ho
  unfold type_of
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- `LATTICE5:13` — If `Y` has some `e ≠ id X` and `isJointBound X Y (n + 2)`, then
    `type_of Y ≤ n`. -/
theorem th13 {X : TarskiSet.{u}} {Y : ORDERS_2.RelStr.{u}}
    (hY : isSublattice (EqRelLATT X) Y)
    (he : ∃ e, e ∈ Y.carrier ∧ e ≠ RELAT_1.id X)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hjn : isJointBound X Y (n +ᶜ CARD_1.num2)) :
    type_of X Y ≤ᵉ n := by
  have ⟨htnat, _, hnot⟩ := def4 hY he ⟨n +ᶜ CARD_1.num2, NAT_1.add_isNatural hn two_isNatural, hjn⟩
  apply Classical.byContradiction
  intro hnotle
  have hlt : n <ᵉ type_of X Y := by
    rcases XXREAL_0.le_connected (nat_isExtReal htnat) (nat_isExtReal hn) with h | h
    · exact absurd h hnotle
    · exact ⟨h, fun heq => hnotle (heq ▸ le_refl_nat hn)⟩
  have hle1 : n +ᶜ FUNCT_3.one ≤ᵉ type_of X Y := add_one_le_of_lt hn htnat hlt
  have hle2 : n +ᶜ CARD_1.num2 ≤ᵉ type_of X Y +ᶜ FUNCT_3.one := by
    have hassoc : n +ᶜ CARD_1.num2 = n +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one := by
      rw [num2_eq]
      exact XCMPLX_1.th1 (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp hn))
        (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural))
        (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural))
    rw [hassoc]
    exact (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
      (nat_isReal htnat) (nat_isReal one_isNatural)).mp hle1
  apply hnot
  intro e1 e2 x y h1 h2 hxy
  have h1Eq := (th4 X e1).mp (hY.1.1 e1 h1)
  have h2Eq := (th4 X e2).mp (hY.1.1 e2 h2)
  exact th12 (NAT_1.add_isNatural hn two_isNatural)
    (NAT_1.add_isNatural htnat one_isNatural) hle2
    (fun u hu => EQREL_1.isEquivalenceRelation_isReflexive h1Eq u ((EQREL_1.field_eq_of_total h1Eq.1 h1Eq.2.1).symm ▸ hu))
    (fun u hu => EQREL_1.isEquivalenceRelation_isReflexive h2Eq u ((EQREL_1.field_eq_of_total h2Eq.1 h2Eq.2.1).symm ▸ hu))
    (hjn e1 e2 x y h1 h2 hxy)

/-! ## Distance functions and `alpha d` (`Def5`–`Def8`, `Th14`–`Th15`) -/

/-- Mode `BiFunction of A, L` — function `[:A, A:] → L.carrier`. -/
def isBiFunction (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f (ZFMISC_1.product A A) L.carrier

/-- Pair application `f.(x, y) = f.[x, y]`. -/
noncomputable def biApp (f x y : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply f (TARSKI.pair x y)

/-- `LATTICE5:def 5` — `f is symmetric`. -/
def isSymmetric (A : TarskiSet.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ A → y ∈ A → biApp f x y = biApp f y x

/-- `LATTICE5:def 6` — `f is zeroed`. -/
def isZeroed (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ A → biApp f x x = YELLOW_0.Bottom L

/-- `LATTICE5:def 7` — `f is u.t.i.` (triangle inequality). -/
def isUTI (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y z, x ∈ A → y ∈ A → z ∈ A →
    ORDERS_2.le L (biApp f x z) (LATTICE3.posetJoin L (biApp f x y) (biApp f y z))

/-- Mode `distance_function of A, L`. -/
def isDistanceFunction (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  isBiFunction A L f ∧ isSymmetric A f ∧ isZeroed A L f ∧ isUTI A L f

private theorem biApp_mem {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {f x y : TarskiSet.{u}}
    (hf : isBiFunction A L f) (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ A) (hy : y ∈ A) :
    biApp f x y ∈ L.carrier := by
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom f := by
    rw [hf.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  exact functionOf_rng_sub hf _ ((FUNCT_1.def3 (functionOf_isFunction hf).2).mpr ⟨_, hdom, rfl⟩)

/-- Cluster registration: constant `Bottom L` map is a distance function on `A`. -/
theorem constBottom_isDistanceFunction {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L) :
    isDistanceFunction A L (FUNCOP_1.mapsTo (ZFMISC_1.product A A) (YELLOW_0.Bottom L)) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  let f := FUNCOP_1.mapsTo (ZFMISC_1.product A A) (YELLOW_0.Bottom L)
  have hdom : RELAT_1.dom f = ZFMISC_1.product A A := (FUNCOP_1.th13 _ _).1
  have hf : isBiFunction A L f := by
    refine ⟨⟨FUNCOP_1.mapsTo_isFunction _ _, ?_⟩, fun _ => hdom, fun h => absurd h hLne⟩
    intro z hz
    obtain ⟨p, y, rfl⟩ := (FUNCOP_1.mapsTo_isFunction _ _).1 z hz
    have ⟨hp, hy⟩ := (FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hz
    rw [hdom] at hp
    exact ZFMISC_1.th87.mpr ⟨hp, hy ▸ (FUNCOP_1.th7 hp) ▸ hbot⟩
  have happ : ∀ x y, x ∈ A → y ∈ A → biApp f x y = YELLOW_0.Bottom L :=
    fun x y hx hy => FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  refine ⟨hf, fun x y hx hy => (happ x y hx hy).trans (happ y x hy hx).symm,
    fun x hx => happ x x hx hx, fun x y z hx hy hz => ?_⟩
  rw [happ x z hx hz, happ x y hx hy, happ y z hy hz]
  exact (LATTICE3.posetJoin_spec hLS hbot hbot).2.1

/-- `LATTICE5:def 8` — `alpha d : L → EqRelLATT A`, sending `e ∈ L` to
    `{(x, y) ∈ A × A | d.(x, y) ≤ e}`. -/
noncomputable def alpha (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc L.carrier (fun e => AXIOMS.sep (ZFMISC_1.product A A)
    (fun p => ORDERS_2.le L (FUNCT_1.apply d p) e))

theorem def8 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) :
    FUNCT_2.isFunctionOf (alpha A L d) L.carrier (EqRelLATT A).carrier ∧
      ∀ e, e ∈ L.carrier →
        EQREL_1.isEquivalenceRelation A (FUNCT_1.apply (alpha A L d) e) ∧
        ∀ x y, x ∈ A → y ∈ A →
          (TARSKI.pair x y ∈ FUNCT_1.apply (alpha A L d) e ↔ ORDERS_2.le L (biApp d x y) e) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have hEq : ∀ e, e ∈ L.carrier →
      EQREL_1.isEquivalenceRelation A
        (AXIOMS.sep (ZFMISC_1.product A A) (fun p => ORDERS_2.le L (FUNCT_1.apply d p) e)) := by
    intro e he
    refine mkEquivRel
      (fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1)
      (fun x hx => (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hx⟩, by
        show ORDERS_2.le L (biApp d x x) e
        rw [hd.2.2.1 x hx]
        exact YELLOW_0.th44 hLB hL.2.2 he⟩)
      (fun x y hxy => by
        have ⟨hp, hle⟩ := (AXIOMS.sep_iff _ _ _).mp hxy
        have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hp
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hx⟩, ?_⟩
        show ORDERS_2.le L (biApp d y x) e
        rw [hd.2.1 y x hy hx]; exact hle)
      (fun x y z hxy hyz => by
        have ⟨hp1, hle1⟩ := (AXIOMS.sep_iff _ _ _).mp hxy
        have ⟨hp2, hle2⟩ := (AXIOMS.sep_iff _ _ _).mp hyz
        have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hp1
        have ⟨_, hz⟩ := ZFMISC_1.th87.mp hp2
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hz⟩, ?_⟩
        have hj := LATTICE3.posetJoin_spec hLS (biApp_mem hd.1 hLne hx hy) (biApp_mem hd.1 hLne hy hz)
        exact hL.2.1 _ _ _ (biApp_mem hd.1 hLne hx hz) hj.1 he
          (hd.2.2.2 x y z hx hy hz) (hj.2.2.2 e he hle1 hle2))
  have hfn : FUNCT_2.isFunctionOf (alpha A L d) L.carrier (EqRelLATT A).carrier :=
    mkFunc_isFunctionOf fun e he => (th4 A _).mpr (hEq e he)
  have ⟨_, _, happ⟩ := mkFunc_spec L.carrier (fun e => AXIOMS.sep (ZFMISC_1.product A A)
    (fun p => ORDERS_2.le L (FUNCT_1.apply d p) e))
  refine ⟨hfn, fun e he => ⟨happ e he ▸ hEq e he, fun x y hx hy => ?_⟩⟩
  unfold alpha
  rw [happ e he, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, h⟩⟩

/-- `LATTICE5:14` — `alpha d` is meet-preserving. -/
theorem th14 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLI : LATTICE3.withInfima L) (hLS : LATTICE3.withSuprema L)
    (hLB : YELLOW_0.isLowerBounded L) (hd : isDistanceFunction A L d) :
    WAYBEL_0.isMeetPreserving L (EqRelLATT A) (alpha A L d) := by
  have ⟨hfn, hspec⟩ := def8 hL hLS hLB hd
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty _ (h ▸ bottom_mem hL hLB)
  have hdom : RELAT_1.dom (alpha A L d) = L.carrier := hfn.2.1 (EqRelLATT_nonempty A)
  have hafn := functionOf_isFunction hfn
  intro a b ha hb hex
  have himg : RELAT_1.image (alpha A L d) (TARSKI.upair a b) =
      TARSKI.upair (FUNCT_1.apply (alpha A L d) a) (FUNCT_1.apply (alpha A L d) b) := by
    apply eq_of_sub
    · intro z hz
      obtain ⟨w, hwf, hw⟩ := (RELAT_1.def13 _ _ z).mp hz
      rcases (TARSKI.def2 a b w).mp hw with rfl | rfl
      · exact (TARSKI.def2 _ _ _).mpr (Or.inl ((FUNCT_1.th1 hafn.2).mp hwf).2)
      · exact (TARSKI.def2 _ _ _).mpr (Or.inr ((FUNCT_1.th1 hafn.2).mp hwf).2)
    · intro z hz
      rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
      · exact (RELAT_1.def13 _ _ _).mpr ⟨a, FUNCT_1.def2.1 (hdom.symm ▸ ha),
          (TARSKI.def2 a b a).mpr (Or.inl rfl)⟩
      · exact (RELAT_1.def13 _ _ _).mpr ⟨b, FUNCT_1.def2.1 (hdom.symm ▸ hb),
          (TARSKI.def2 a b b).mpr (Or.inr rfl)⟩
  rw [himg]
  have hfa := (th4 A _).mpr (hspec a ha).1
  have hfb := (th4 A _).mpr (hspec b hb).1
  have hmE := LATTICE3.posetMeet_spec (EqRelLATT_withInfima A) hfa hfb
  have hEP := EqRelLATT_isPoset A
  have hexE : YELLOW_0.exInfOf
      (TARSKI.upair (FUNCT_1.apply (alpha A L d) a) (FUNCT_1.apply (alpha A L d) b))
      (EqRelLATT A) :=
    ⟨LATTICE3.posetMeet (EqRelLATT A) (FUNCT_1.apply (alpha A L d) a) (FUNCT_1.apply (alpha A L d) b),
      hmE.1,
      fun q _ hqab => ((TARSKI.def2 _ _ q).mp hqab).elim (· ▸ hmE.2.1) (· ▸ hmE.2.2.1),
      fun c hc hle => hmE.2.2.2 c hc (hle _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
        (hle _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))),
      fun q hq hqle hqmax => hEP.2.2 q _ hq hmE.1
        (hmE.2.2.2 q hq (hqle _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
          (hqle _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))
        (hqmax _ hmE.1 fun r _ hrab => ((TARSKI.def2 _ _ r).mp hrab).elim (· ▸ hmE.2.1) (· ▸ hmE.2.2.1))⟩
  refine ⟨hexE, ?_⟩
  have hinfE : YELLOW_0.inf
      (TARSKI.upair (FUNCT_1.apply (alpha A L d) a) (FUNCT_1.apply (alpha A L d) b)) (EqRelLATT A) =
      FUNCT_1.apply (alpha A L d) a ∩ FUNCT_1.apply (alpha A L d) b := by
    rw [← th8 hfa hfb]
    exact ((YELLOW_0.def10 hexE).2.2.2 _ hmE.1
      (fun q _ hqab => ((TARSKI.def2 _ _ q).mp hqab).elim (· ▸ hmE.2.1) (· ▸ hmE.2.2.1))
      (fun c hc hle => hmE.2.2.2 c hc (hle _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
        (hle _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))).symm
  have hmL := LATTICE3.posetMeet_spec hLI ha hb
  have hinfL : YELLOW_0.inf (TARSKI.upair a b) L = LATTICE3.posetMeet L a b :=
    ((YELLOW_0.def10 hex).2.2.2 _ hmL.1
      (fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hmL.2.1) (· ▸ hmL.2.2.1))
      (fun c hc hle => hmL.2.2.2 c hc (hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
        (hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl))))).symm
  rw [hinfE, hinfL]
  apply eq_of_sub
  · intro p hp
    have ⟨hpa, hpb⟩ := (XBOOLE_0.def4 _ _ p).mp hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A A p).mp ((hspec a ha).1.1 p hpa)
    have hda := ((hspec a ha).2 x y hx hy).mp hpa
    have hdb := ((hspec b hb).2 x y hx hy).mp hpb
    exact ((hspec _ hmL.1).2 x y hx hy).mpr (hmL.2.2.2 _ (biApp_mem hd.1 hLne hx hy) hda hdb)
  · intro p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A A p).mp ((hspec _ hmL.1).1.1 p hp)
    have hdm := ((hspec _ hmL.1).2 x y hx hy).mp hp
    have hdmem := biApp_mem hd.1 hLne hx hy
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨((hspec a ha).2 x y hx hy).mpr (hL.2.1 _ _ _ hdmem hmL.1 ha hdm hmL.2.1),
       ((hspec b hb).2 x y hx hy).mpr (hL.2.1 _ _ _ hdmem hmL.1 hb hdm hmL.2.2.1)⟩

/-- `LATTICE5:15` — If `d : A × A → L` is onto (surjective onto `L.carrier`), then
    `alpha A L d` is one-to-one. -/
theorem th15 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) (honto : RELAT_1.rng d = L.carrier) :
    FUNCT_1.isOneToOne (alpha A L d) := by
  have ⟨hfn, hspec⟩ := def8 hL hLS hLB hd
  have hdom : RELAT_1.dom (alpha A L d) = L.carrier := hfn.2.1 (EqRelLATT_nonempty A)
  have hdfn := functionOf_isFunction hd.1
  refine (FUNCT_1.def4 (alpha A L d)).mpr ?_
  intro a b ha hb hab
  rw [hdom] at ha hb
  have hle_ab : ORDERS_2.le L a b := by
    have ha_rng : a ∈ RELAT_1.rng d := honto.symm ▸ ha
    obtain ⟨p, hpdom, hpa⟩ := (FUNCT_1.def3 hdfn.2).mp ha_rng
    have hpAA : p ∈ ZFMISC_1.product A A := functionOf_dom_sub hd.1 p hpdom
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A A p).mp hpAA
    have hxy_a : TARSKI.pair x y ∈ FUNCT_1.apply (alpha A L d) a :=
      ((hspec a ha).2 x y hx hy).mpr (by show ORDERS_2.le L (biApp d x y) a; rw [biApp, ← hpa]; exact hL.1 a ha)
    rw [hab] at hxy_a
    have hxy_b := ((hspec b hb).2 x y hx hy).mp hxy_a
    rw [biApp, ← hpa] at hxy_b
    exact hxy_b
  have hle_ba : ORDERS_2.le L b a := by
    have hb_rng : b ∈ RELAT_1.rng d := honto.symm ▸ hb
    obtain ⟨p, hpdom, hpb⟩ := (FUNCT_1.def3 hdfn.2).mp hb_rng
    have hpAA : p ∈ ZFMISC_1.product A A := functionOf_dom_sub hd.1 p hpdom
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A A p).mp hpAA
    have hxy_b : TARSKI.pair x y ∈ FUNCT_1.apply (alpha A L d) b :=
      ((hspec b hb).2 x y hx hy).mpr (by show ORDERS_2.le L (biApp d x y) b; rw [biApp, ← hpb]; exact hL.1 b hb)
    rw [← hab] at hxy_b
    have hxy_a := ((hspec a ha).2 x y hx hy).mp hxy_b
    rw [biApp, ← hpb] at hxy_a
    exact hxy_a
  exact hL.2.2 a b ha hb hle_ab hle_ba

/-! ## One-step extension `new_set` and `new_bi_fun` (`Def9`–`Def10`, `Th16`–`Th19`) -/

/-- `LATTICE5:def 9` — `new_set A = A ∪ {{A}, {{A}}, {{{A}}}}`. -/
noncomputable def new_set (A : TarskiSet.{u}) : TarskiSet.{u} :=
  A ∪ ENUMSET1.enumset3 (TARSKI.singleton A)
    (TARSKI.singleton (TARSKI.singleton A))
    (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)))

/-- Cluster registration: `new_set A` is non-empty. -/
theorem new_set_nonempty (A : TarskiSet.{u}) : new_set A ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : TARSKI.singleton A ∈ new_set A :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)))
  rw [h] at hm
  exact not_mem_empty _ hm

/-- Foundation helpers for the three fresh elements `{A}`, `{{A}}`, `{{{A}}}`. -/
private theorem no_2cycle {a b : TarskiSet.{u}} (h1 : a ∈ b) (h2 : b ∈ a) : False := by
  have ha : a ∈ TARSKI.upair a b := (TARSKI.def2 a b a).mpr (Or.inl rfl)
  obtain ⟨Y, hY, hdisj⟩ := TARSKI.th2 ha
  rcases (TARSKI.def2 a b Y).mp hY with hYa | hYb
  · exact hdisj ⟨b, (TARSKI.def2 a b b).mpr (Or.inr rfl), hYa ▸ h2⟩
  · exact hdisj ⟨a, ha, hYb ▸ h1⟩

private theorem s1_not_mem (A : TarskiSet.{u}) : TARSKI.singleton A ∉ A := fun h =>
  no_2cycle ((TARSKI.def1 A A).mpr rfl) h

private theorem s2_not_mem (A : TarskiSet.{u}) : TARSKI.singleton (TARSKI.singleton A) ∉ A := fun h => by
  have h1 : A ∈ TARSKI.singleton A := (TARSKI.def1 A A).mpr rfl
  have h2 : TARSKI.singleton A ∈ TARSKI.singleton (TARSKI.singleton A) := (TARSKI.def1 _ _).mpr rfl
  let S := ENUMSET1.enumset3 A (TARSKI.singleton A) (TARSKI.singleton (TARSKI.singleton A))
  obtain ⟨Y, hY, hdisj⟩ := TARSKI.th2 ((ENUMSET1.def1 _ _ _ A).mpr (Or.inl rfl) : A ∈ S)
  rcases (ENUMSET1.def1 _ _ _ Y).mp hY with rfl | rfl | rfl
  · exact hdisj ⟨_, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl)), h⟩
  · exact hdisj ⟨_, (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), h1⟩
  · exact hdisj ⟨_, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl)), h2⟩

private theorem s3_not_mem (A : TarskiSet.{u}) :
    TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∉ A := fun h => by
  have h1 : A ∈ TARSKI.singleton A := (TARSKI.def1 A A).mpr rfl
  have h2 : TARSKI.singleton A ∈ TARSKI.singleton (TARSKI.singleton A) := (TARSKI.def1 _ _).mpr rfl
  have h3 : TARSKI.singleton (TARSKI.singleton A) ∈ TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) :=
    (TARSKI.def1 _ _).mpr rfl
  let S := ENUMSET1.enumset4 A (TARSKI.singleton A)
      (TARSKI.singleton (TARSKI.singleton A))
      (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)))
  obtain ⟨Y, hY, hdisj⟩ := TARSKI.th2 ((ENUMSET1.def2 _ _ _ _ A).mpr (Or.inl rfl) : A ∈ S)
  rcases (ENUMSET1.def2 _ _ _ _ Y).mp hY with rfl | rfl | rfl | rfl
  · exact hdisj ⟨_, (ENUMSET1.def2 _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl))), h⟩
  · exact hdisj ⟨_, (ENUMSET1.def2 _ _ _ _ _).mpr (Or.inl rfl), h1⟩
  · exact hdisj ⟨_, (ENUMSET1.def2 _ _ _ _ _).mpr (Or.inr (Or.inl rfl)), h2⟩
  · exact hdisj ⟨_, (ENUMSET1.def2 _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))), h3⟩

private theorem s1_ne_s2 (A : TarskiSet.{u}) :
    TARSKI.singleton A ≠ TARSKI.singleton (TARSKI.singleton A) := fun h => by
  have hm : A ∈ TARSKI.singleton (TARSKI.singleton A) := h ▸ (TARSKI.def1 A A).mpr rfl
  have heq : A = TARSKI.singleton A := (TARSKI.def1 _ _).mp hm
  exact s1_not_mem A (heq ▸ (TARSKI.def1 A A).mpr rfl)

private theorem s1_ne_s3 (A : TarskiSet.{u}) :
    TARSKI.singleton A ≠ TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) := fun h => by
  have hm : A ∈ TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) := h ▸ (TARSKI.def1 A A).mpr rfl
  have heq : A = TARSKI.singleton (TARSKI.singleton A) := (TARSKI.def1 _ _).mp hm
  have h1 : A ∈ TARSKI.singleton A := (TARSKI.def1 A A).mpr rfl
  have h2 : TARSKI.singleton A ∈ A := by
    have h' : TARSKI.singleton A ∈ TARSKI.singleton (TARSKI.singleton A) := (TARSKI.def1 _ _).mpr rfl
    rw [← heq] at h'; exact h'
  exact no_2cycle h1 h2

private theorem s2_ne_s3 (A : TarskiSet.{u}) :
    TARSKI.singleton (TARSKI.singleton A) ≠ TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) :=
  fun h => s1_ne_s2 (TARSKI.singleton A) h

private theorem mem_new_set_iff (A x : TarskiSet.{u}) :
    x ∈ new_set A ↔ x ∈ A ∨ x = TARSKI.singleton A ∨
      x = TARSKI.singleton (TARSKI.singleton A) ∨
      x = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) := by
  unfold new_set
  rw [XBOOLE_0.def3, ENUMSET1.def1]

/-- 4-fold Cartesian product `[:A, B, C, D:] = [:[:[:A, B:], C:], D:]`. -/
noncomputable def prod4 (A B C D : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (ZFMISC_1.product (ZFMISC_1.product A B) C) D

/-- 4-tuple constructor `[x, y, a, b] = [[[x, y], a], b]`. -/
noncomputable def mkQuad (x y a b : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (TARSKI.pair x y) a) b

/-- 4-tuple projections `q`1_4`, `q`2_4`, `q`3_4`, `q`4_4`. -/
noncomputable def q1_4 (q : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.fst q))
noncomputable def q2_4 (q : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst q))
noncomputable def q3_4 (q : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.snd (XTUPLE_0.fst q)
noncomputable def q4_4 (q : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.snd q

private theorem mkQuad_mem_prod4 {A B C D x y a b : TarskiSet.{u}} :
    mkQuad x y a b ∈ prod4 A B C D ↔ x ∈ A ∧ y ∈ B ∧ a ∈ C ∧ b ∈ D := by
  unfold mkQuad prod4
  rw [ZFMISC_1.th87, ZFMISC_1.th87, ZFMISC_1.th87]
  exact ⟨fun ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ => ⟨hx, hy, ha, hb⟩, fun ⟨hx, hy, ha, hb⟩ => ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩⟩

private theorem quad_proj_mkQuad (x y a b : TarskiSet.{u}) :
    q1_4 (mkQuad x y a b) = x ∧ q2_4 (mkQuad x y a b) = y ∧
      q3_4 (mkQuad x y a b) = a ∧ q4_4 (mkQuad x y a b) = b := by
  unfold q1_4 q2_4 q3_4 q4_4 mkQuad
  simp [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

private theorem quad_mem_proj {A B C D q : TarskiSet.{u}} (hq : q ∈ prod4 A B C D) :
    q1_4 q ∈ A ∧ q2_4 q ∈ B ∧ q3_4 q ∈ C ∧ q4_4 q ∈ D ∧
      q = mkQuad (q1_4 q) (q2_4 q) (q3_4 q) (q4_4 q) := by
  obtain ⟨p1, b, hp1, hb, rfl⟩ := (ZFMISC_1.def2 _ D q).mp hq
  obtain ⟨p2, a, hp2, ha, rfl⟩ := (ZFMISC_1.def2 _ C p1).mp hp1
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A B p2).mp hp2
  change q1_4 (mkQuad x y a b) ∈ A ∧ q2_4 (mkQuad x y a b) ∈ B ∧
    q3_4 (mkQuad x y a b) ∈ C ∧ q4_4 (mkQuad x y a b) ∈ D ∧
    mkQuad x y a b = mkQuad (q1_4 (mkQuad x y a b)) (q2_4 (mkQuad x y a b))
      (q3_4 (mkQuad x y a b)) (q4_4 (mkQuad x y a b))
  have ⟨h1, h2, h3, h4⟩ := quad_proj_mkQuad x y a b
  rw [h1, h2, h3, h4]
  exact ⟨hx, hy, ha, hb, rfl⟩

/-- Helper: value function for `new_bi_fun(d, q)` on `(u, v) ∈ new_set A × new_set A`. -/
noncomputable def newBiVal (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u})
    (d q u v : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  let s1 := TARSKI.singleton A
  let s2 := TARSKI.singleton s1
  let s3 := TARSKI.singleton s2
  exact
    if u ∈ A ∧ v ∈ A then biApp d u v
    else if u = s1 ∧ v = s1 then YELLOW_0.Bottom L
    else if u = s2 ∧ v = s2 then YELLOW_0.Bottom L
    else if u = s3 ∧ v = s3 then YELLOW_0.Bottom L
    else if (u = s2 ∧ v = s3) ∨ (u = s3 ∧ v = s2) then q3_4 q
    else if (u = s1 ∧ v = s2) ∨ (u = s2 ∧ v = s1) then q4_4 q
    else if (u = s1 ∧ v = s3) ∨ (u = s3 ∧ v = s1) then LATTICE3.posetJoin L (q3_4 q) (q4_4 q)
    else if u ∈ A ∧ v = s1 then LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q)
    else if u = s1 ∧ v ∈ A then LATTICE3.posetJoin L (biApp d v (q1_4 q)) (q3_4 q)
    else if u ∈ A ∧ v = s2 then
      LATTICE3.posetJoin L (LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q)) (q4_4 q)
    else if u = s2 ∧ v ∈ A then
      LATTICE3.posetJoin L (LATTICE3.posetJoin L (biApp d v (q1_4 q)) (q3_4 q)) (q4_4 q)
    else if u ∈ A ∧ v = s3 then LATTICE3.posetJoin L (biApp d u (q2_4 q)) (q4_4 q)
    else if u = s3 ∧ v ∈ A then LATTICE3.posetJoin L (biApp d v (q2_4 q)) (q4_4 q)
    else YELLOW_0.Bottom L

/-- `LATTICE5:def 10` — `new_bi_fun(d, q)`: one-step extension of a `BiFunction d` on `A`
    to `new_set A` realizing the quadruple `q = [x, y, a, b]`. -/
noncomputable def new_bi_fun (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u})
    (d q : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc (ZFMISC_1.product (new_set A) (new_set A))
    (fun p => newBiVal A L d q (XTUPLE_0.fst p) (XTUPLE_0.snd p))

private theorem new_bi_fun_app {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q u v : TarskiSet.{u}}
    (hu : u ∈ new_set A) (hv : v ∈ new_set A) :
    biApp (new_bi_fun A L d q) u v = newBiVal A L d q u v := by
  unfold biApp new_bi_fun
  have hp := ZFMISC_1.th87.mpr ⟨hu, hv⟩
  rw [(mkFunc_spec _ _).2.2 _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem def10 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : q ∈ prod4 A A L.carrier L.carrier) :
    isBiFunction (new_set A) L (new_bi_fun A L d q) ∧
      (∀ u v, u ∈ A → v ∈ A → biApp (new_bi_fun A L d q) u v = biApp d u v) ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton A) (TARSKI.singleton A) = YELLOW_0.Bottom L ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton A))
        (TARSKI.singleton (TARSKI.singleton A)) = YELLOW_0.Bottom L ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)))
        (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) = YELLOW_0.Bottom L ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton A))
        (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) = q3_4 q ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)))
        (TARSKI.singleton (TARSKI.singleton A)) = q3_4 q ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton A)
        (TARSKI.singleton (TARSKI.singleton A)) = q4_4 q ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton A))
        (TARSKI.singleton A) = q4_4 q ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton A)
        (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) =
          LATTICE3.posetJoin L (q3_4 q) (q4_4 q) ∧
      biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)))
        (TARSKI.singleton A) = LATTICE3.posetJoin L (q3_4 q) (q4_4 q) ∧
      (∀ u, u ∈ A →
        biApp (new_bi_fun A L d q) u (TARSKI.singleton A) =
          LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q) ∧
        biApp (new_bi_fun A L d q) (TARSKI.singleton A) u =
          LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q) ∧
        biApp (new_bi_fun A L d q) u (TARSKI.singleton (TARSKI.singleton A)) =
          LATTICE3.posetJoin L (LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q)) (q4_4 q) ∧
        biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton A)) u =
          LATTICE3.posetJoin L (LATTICE3.posetJoin L (biApp d u (q1_4 q)) (q3_4 q)) (q4_4 q) ∧
        biApp (new_bi_fun A L d q) u (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) =
          LATTICE3.posetJoin L (biApp d u (q2_4 q)) (q4_4 q) ∧
        biApp (new_bi_fun A L d q) (TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) u =
          LATTICE3.posetJoin L (biApp d u (q2_4 q)) (q4_4 q)) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have ⟨hq1, hq2, hq3, hq4, _⟩ := quad_mem_proj hq
  have hs1m : TARSKI.singleton A ∈ new_set A := (mem_new_set_iff A _).mpr (Or.inr (Or.inl rfl))
  have hs2m : TARSKI.singleton (TARSKI.singleton A) ∈ new_set A :=
    (mem_new_set_iff A _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hs3m : TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∈ new_set A :=
    (mem_new_set_iff A _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hns1 := s1_not_mem A
  have hns2 := s2_not_mem A
  have hns3 := s3_not_mem A
  have h12 := s1_ne_s2 A
  have h13 := s1_ne_s3 A
  have h23 := s2_ne_s3 A
  have hbi : isBiFunction (new_set A) L (new_bi_fun A L d q) := by
    classical
    refine mkFunc_isFunctionOf fun p hp => ?_
    obtain ⟨u, v, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    unfold newBiVal
    by_cases h1 : u ∈ A ∧ v ∈ A
    · rw [ite_eq_left h1]; exact biApp_mem hd hLne h1.1 h1.2
    · rw [ite_eq_right h1]
      by_cases c1 : u = TARSKI.singleton A ∧ v = TARSKI.singleton A
      · rw [ite_eq_left c1]; exact hbot
      rw [ite_eq_right c1]; by_cases c2 : u = TARSKI.singleton (TARSKI.singleton A) ∧ v = TARSKI.singleton (TARSKI.singleton A)
      · rw [ite_eq_left c2]; exact hbot
      rw [ite_eq_right c2]; by_cases c3 : u = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∧ v = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))
      · rw [ite_eq_left c3]; exact hbot
      rw [ite_eq_right c3]; by_cases c4 : (u = TARSKI.singleton (TARSKI.singleton A) ∧ v = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) ∨ (u = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∧ v = TARSKI.singleton (TARSKI.singleton A))
      · rw [ite_eq_left c4]; exact hq3
      rw [ite_eq_right c4]; by_cases c5 : (u = TARSKI.singleton A ∧ v = TARSKI.singleton (TARSKI.singleton A)) ∨ (u = TARSKI.singleton (TARSKI.singleton A) ∧ v = TARSKI.singleton A)
      · rw [ite_eq_left c5]; exact hq4
      rw [ite_eq_right c5]; by_cases c6 : (u = TARSKI.singleton A ∧ v = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))) ∨ (u = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∧ v = TARSKI.singleton A)
      · rw [ite_eq_left c6]; exact (LATTICE3.posetJoin_spec hLS hq3 hq4).1
      rw [ite_eq_right c6]; by_cases c7 : u ∈ A ∧ v = TARSKI.singleton A
      · rw [ite_eq_left c7]; exact (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c7.1 hq1) hq3).1
      rw [ite_eq_right c7]; by_cases c8 : u = TARSKI.singleton A ∧ v ∈ A
      · rw [ite_eq_left c8]; exact (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c8.2 hq1) hq3).1
      rw [ite_eq_right c8]; by_cases c9 : u ∈ A ∧ v = TARSKI.singleton (TARSKI.singleton A)
      · rw [ite_eq_left c9]; exact (LATTICE3.posetJoin_spec hLS (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c9.1 hq1) hq3).1 hq4).1
      rw [ite_eq_right c9]; by_cases c10 : u = TARSKI.singleton (TARSKI.singleton A) ∧ v ∈ A
      · rw [ite_eq_left c10]; exact (LATTICE3.posetJoin_spec hLS (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c10.2 hq1) hq3).1 hq4).1
      rw [ite_eq_right c10]; by_cases c11 : u ∈ A ∧ v = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A))
      · rw [ite_eq_left c11]; exact (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c11.1 hq2) hq4).1
      rw [ite_eq_right c11]; by_cases c12 : u = TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) ∧ v ∈ A
      · rw [ite_eq_left c12]; exact (LATTICE3.posetJoin_spec hLS (biApp_mem hd hLne c12.2 hq2) hq4).1
      rw [ite_eq_right c12]; exact hbot
  refine ⟨hbi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [new_bi_fun_app ((mem_new_set_iff A u).mpr (Or.inl hu)) ((mem_new_set_iff A v).mpr (Or.inl hv))]
    unfold newBiVal; rw [ite_eq_left ⟨hu, hv⟩]
  · rw [new_bi_fun_app hs1m hs1m]; unfold newBiVal
    simp [hns1]
  · rw [new_bi_fun_app hs2m hs2m]; unfold newBiVal
    simp [hns2, h12.symm]
  · rw [new_bi_fun_app hs3m hs3m]; unfold newBiVal
    simp [hns3, h13.symm, h23.symm]
  · rw [new_bi_fun_app hs2m hs3m]; unfold newBiVal
    simp [hns2, h12.symm, h23, h23.symm]
  · rw [new_bi_fun_app hs3m hs2m]; unfold newBiVal
    simp [hns3, h13.symm, h23, h23.symm]
  · rw [new_bi_fun_app hs1m hs2m]; unfold newBiVal
    simp [hns1, h12, h12.symm, h13]
  · rw [new_bi_fun_app hs2m hs1m]; unfold newBiVal
    simp [hns2, h12, h12.symm, h13]
  · rw [new_bi_fun_app hs1m hs3m]; unfold newBiVal
    simp [hns1, h12, h13, h13.symm, h23.symm]
  · rw [new_bi_fun_app hs3m hs1m]; unfold newBiVal
    simp [hns3, h12, h13, h13.symm, h23.symm]
  · intro u hu
    have hu_n : u ∈ new_set A := (mem_new_set_iff A u).mpr (Or.inl hu)
    have hu1 : u ≠ TARSKI.singleton A := fun h => hns1 (h ▸ hu)
    have hu2 : u ≠ TARSKI.singleton (TARSKI.singleton A) := fun h => hns2 (h ▸ hu)
    have hu3 : u ≠ TARSKI.singleton (TARSKI.singleton (TARSKI.singleton A)) := fun h => hns3 (h ▸ hu)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [new_bi_fun_app hu_n hs1m]; unfold newBiVal; simp [hu, hns1, hu1, hu2, hu3]
    · rw [new_bi_fun_app hs1m hu_n]; unfold newBiVal; simp [hu, hns1, hu1, hu2, hu3]
    · rw [new_bi_fun_app hu_n hs2m]; unfold newBiVal; simp [hu, hns2, hu1, hu2, hu3, h12.symm]
    · rw [new_bi_fun_app hs2m hu_n]; unfold newBiVal; simp [hu, hns2, hu1, hu2, hu3, h12.symm]
    · rw [new_bi_fun_app hu_n hs3m]; unfold newBiVal; simp [hu, hns3, hu1, hu2, hu3, h13.symm, h23.symm]
    · rw [new_bi_fun_app hs3m hu_n]; unfold newBiVal; simp [hu, hns3, hu1, hu2, hu3, h13.symm, h23.symm]

/-- `LATTICE5:16` — `new_bi_fun(d, q)` is zeroed when `d` is zeroed. -/
theorem th16 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hz : isZeroed A L d)
    (hq : q ∈ prod4 A A L.carrier L.carrier) :
    isZeroed (new_set A) L (new_bi_fun A L d q) := by
  obtain ⟨_, hAA, h11, h22, h33, _⟩ := def10 hL hLS hLB hd hq
  intro x hx
  rcases (mem_new_set_iff A x).mp hx with hxA | rfl | rfl | rfl
  · rw [hAA x x hxA hxA]; exact hz x hxA
  · exact h11
  · exact h22
  · exact h33

/-- `LATTICE5:17` — `new_bi_fun(d, q)` is symmetric when `d` is symmetric. -/
theorem th17 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hs : isSymmetric A d)
    (hq : q ∈ prod4 A A L.carrier L.carrier) :
    isSymmetric (new_set A) (new_bi_fun A L d q) := by
  obtain ⟨_, hAA, _, _, _, h23, h32, h12, h21, h13, h31, hAu⟩ := def10 hL hLS hLB hd hq
  intro x y hx hy
  rcases (mem_new_set_iff A x).mp hx with hxA | rfl | rfl | rfl <;>
  rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
  · rw [hAA x y hxA hyA, hAA y x hyA hxA]; exact hs x y hxA hyA
  · rw [(hAu x hxA).1, (hAu x hxA).2.1]
  · rw [(hAu x hxA).2.2.1, (hAu x hxA).2.2.2.1]
  · rw [(hAu x hxA).2.2.2.2.1, (hAu x hxA).2.2.2.2.2]
  · rw [(hAu y hyA).2.1, (hAu y hyA).1]
  · rfl
  · rw [h12, h21]
  · rw [h13, h31]
  · rw [(hAu y hyA).2.2.2.1, (hAu y hyA).2.2.1]
  · rw [h21, h12]
  · rfl
  · rw [h23, h32]
  · rw [(hAu y hyA).2.2.2.2.2, (hAu y hyA).2.2.2.2.1]
  · rw [h31, h13]
  · rw [h32, h23]
  · rfl

/-- Local join-semilattice helpers for `th18`. -/
private theorem join_mem {L : ORDERS_2.RelStr.{u}} (hLS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetJoin L a b ∈ L.carrier :=
  (LATTICE3.posetJoin_spec hLS ha hb).1

private theorem le_join_l {L : ORDERS_2.RelStr.{u}} (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L)
    {x a b : TarskiSet.{u}} (hx : x ∈ L.carrier) (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (h : ORDERS_2.le L x a) : ORDERS_2.le L x (LATTICE3.posetJoin L a b) :=
  hL.2.1 x a _ hx ha (join_mem hLS ha hb) h (LATTICE3.posetJoin_spec hLS ha hb).2.1

private theorem le_join_r {L : ORDERS_2.RelStr.{u}} (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L)
    {x a b : TarskiSet.{u}} (hx : x ∈ L.carrier) (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (h : ORDERS_2.le L x b) : ORDERS_2.le L x (LATTICE3.posetJoin L a b) :=
  hL.2.1 x b _ hx hb (join_mem hLS ha hb) h (LATTICE3.posetJoin_spec hLS ha hb).2.2.1

private theorem join_le_of {L : ORDERS_2.RelStr.{u}} (hLS : LATTICE3.withSuprema L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hac : ORDERS_2.le L a c) (hbc : ORDERS_2.le L b c) :
    ORDERS_2.le L (LATTICE3.posetJoin L a b) c :=
  (LATTICE3.posetJoin_spec hLS ha hb).2.2.2 c hc hac hbc

/-- `LATTICE5:18` — `new_bi_fun(d, q)` satisfies the triangle inequality (`u.t.i.`)
    whenever `d` is symmetric and `u.t.i.` and `d.(q1, q2) ≤ q3 ⊔ q4`. -/
theorem th18 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hs : isSymmetric A d) (hu : isUTI A L d)
    (hq : q ∈ prod4 A A L.carrier L.carrier)
    (hbound : ORDERS_2.le L (biApp d (q1_4 q) (q2_4 q)) (LATTICE3.posetJoin L (q3_4 q) (q4_4 q))) :
    isUTI (new_set A) L (new_bi_fun A L d q) := by
  obtain ⟨hbi_new, hAA, h11, h22, h33, h23, h32, h12, h21, h13, h31, hAu⟩ := def10 hL hLS hLB hd hq
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have ⟨hx0, hy0, ha, hb, _⟩ := quad_mem_proj hq
  let x0 := q1_4 q; let y0 := q2_4 q; let a := q3_4 q; let b := q4_4 q
  let J := LATTICE3.posetJoin L
  have hab : J a b ∈ L.carrier := join_mem hLS ha hb
  have hdm : ∀ u v, u ∈ A → v ∈ A → biApp d u v ∈ L.carrier := fun u v huA hvA => biApp_mem hd hLne huA hvA
  have hjm : ∀ {u v}, u ∈ L.carrier → v ∈ L.carrier → J u v ∈ L.carrier :=
    fun huM hvM => join_mem hLS huM hvM
  -- Key inequalities relating d(u, x0), d(u, y0), d(u, v)
  have hux_uy : ∀ u, u ∈ A → ORDERS_2.le L (biApp d u x0) (J (J (biApp d u y0) b) a) := fun u huA => by
    have h1 : ORDERS_2.le L (biApp d u x0) (J (biApp d u y0) (biApp d y0 x0)) := hu u y0 x0 huA hy0 hx0
    have h2 : ORDERS_2.le L (biApp d y0 x0) (J a b) := hs y0 x0 hy0 hx0 ▸ hbound
    have h3 : ORDERS_2.le L (J (biApp d u y0) (biApp d y0 x0)) (J (J (biApp d u y0) b) a) :=
      join_le_of hLS (hdm u y0 huA hy0) (hdm y0 x0 hy0 hx0) (hjm (hjm (hdm u y0 huA hy0) hb) ha)
        (le_join_l hL hLS (hdm u y0 huA hy0) (hjm (hdm u y0 huA hy0) hb) ha
          (le_join_l hL hLS (hdm u y0 huA hy0) (hdm u y0 huA hy0) hb (hL.1 _ (hdm u y0 huA hy0))))
        (hL.2.1 _ _ _ (hdm y0 x0 hy0 hx0) hab (hjm (hjm (hdm u y0 huA hy0) hb) ha) h2
          (join_le_of hLS ha hb (hjm (hjm (hdm u y0 huA hy0) hb) ha)
            (le_join_r hL hLS ha (hjm (hdm u y0 huA hy0) hb) ha (hL.1 a ha))
            (le_join_l hL hLS hb (hjm (hdm u y0 huA hy0) hb) ha
              (le_join_r hL hLS hb (hdm u y0 huA hy0) hb (hL.1 b hb)))))
    exact hL.2.1 _ _ _ (hdm u x0 huA hx0) (hjm (hdm u y0 huA hy0) (hdm y0 x0 hy0 hx0)) (hjm (hjm (hdm u y0 huA hy0) hb) ha) h1 h3
  have huy_ux : ∀ u, u ∈ A → ORDERS_2.le L (biApp d u y0) (J (J (biApp d u x0) a) b) := fun u huA => by
    have h1 : ORDERS_2.le L (biApp d u y0) (J (biApp d u x0) (biApp d x0 y0)) := hu u x0 y0 huA hx0 hy0
    have h3 : ORDERS_2.le L (J (biApp d u x0) (biApp d x0 y0)) (J (J (biApp d u x0) a) b) :=
      join_le_of hLS (hdm u x0 huA hx0) (hdm x0 y0 hx0 hy0) (hjm (hjm (hdm u x0 huA hx0) ha) hb)
        (le_join_l hL hLS (hdm u x0 huA hx0) (hjm (hdm u x0 huA hx0) ha) hb
          (le_join_l hL hLS (hdm u x0 huA hx0) (hdm u x0 huA hx0) ha (hL.1 _ (hdm u x0 huA hx0))))
        (hL.2.1 _ _ _ (hdm x0 y0 hx0 hy0) hab (hjm (hjm (hdm u x0 huA hx0) ha) hb) hbound
          (join_le_of hLS ha hb (hjm (hjm (hdm u x0 huA hx0) ha) hb)
            (le_join_l hL hLS ha (hjm (hdm u x0 huA hx0) ha) hb
              (le_join_r hL hLS ha (hdm u x0 huA hx0) ha (hL.1 a ha)))
            (le_join_r hL hLS hb (hjm (hdm u x0 huA hx0) ha) hb (hL.1 b hb))))
    exact hL.2.1 _ _ _ (hdm u y0 huA hy0) (hjm (hdm u x0 huA hx0) (hdm x0 y0 hx0 hy0)) (hjm (hjm (hdm u x0 huA hx0) ha) hb) h1 h3
  have huv_x0 : ∀ u v, u ∈ A → v ∈ A → ORDERS_2.le L (biApp d u v) (J (biApp d u x0) (biApp d v x0)) :=
    fun u v huA hvA => hs x0 v hx0 hvA ▸ hu u x0 v huA hx0 hvA
  have huv_y0 : ∀ u v, u ∈ A → v ∈ A → ORDERS_2.le L (biApp d u v) (J (biApp d u y0) (biApp d v y0)) :=
    fun u v huA hvA => hs y0 v hy0 hvA ▸ hu u y0 v huA hy0 hvA
  -- Helper: if x ≤ r and y ≤ r, then x ⊔ y ≤ r; plus monotonicity of join
  have hmono : ∀ {p1 p2 q1 q2}, p1 ∈ L.carrier → p2 ∈ L.carrier → q1 ∈ L.carrier → q2 ∈ L.carrier →
      ORDERS_2.le L p1 q1 → ORDERS_2.le L p2 q2 → ORDERS_2.le L (J p1 p2) (J q1 q2) :=
    fun hp1 hp2 hq1 hq2 h1 h2 =>
      join_le_of hLS hp1 hp2 (hjm hq1 hq2)
        (le_join_l hL hLS hp1 hq1 hq2 h1) (le_join_r hL hLS hp2 hq1 hq2 h2)
  have hbot_le : ∀ {w}, w ∈ L.carrier → ORDERS_2.le L (YELLOW_0.Bottom L) w :=
    fun hw => YELLOW_0.th44 hLB hL.2.2 hw

  intro x y z hx hy hz
  have hmem_e : ∀ u v, u ∈ new_set A → v ∈ new_set A → biApp (new_bi_fun A L d q) u v ∈ L.carrier :=
    fun u v hu' hv' => biApp_mem hbi_new hLne hu' hv'
  have hrhs_mem : J (biApp (new_bi_fun A L d q) x y) (biApp (new_bi_fun A L d q) y z) ∈ L.carrier :=
    hjm (hmem_e x y hx hy) (hmem_e y z hy hz)
  rcases (mem_new_set_iff A x).mp hx with hxA | rfl | rfl | rfl <;>
  rcases (mem_new_set_iff A z).mp hz with hzA | rfl | rfl | rfl
  · -- x ∈ A, z ∈ A
    rw [hAA x z hxA hzA]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [hAA x y hxA hyA, hAA y z hyA hzA]; exact hu x y z hxA hyA hzA
    · rw [(hAu x hxA).1, (hAu z hzA).2.1]
      exact hL.2.1 _ _ _ (hdm x z hxA hzA) (hjm (hdm x x0 hxA hx0) (hdm z x0 hzA hx0)) (hjm (hjm (hdm x x0 hxA hx0) ha) (hjm (hdm z x0 hzA hx0) ha))
        (huv_x0 x z hxA hzA)
        (hmono (hdm x x0 hxA hx0) (hdm z x0 hzA hx0) (hjm (hdm x x0 hxA hx0) ha) (hjm (hdm z x0 hzA hx0) ha)
          (le_join_l hL hLS (hdm x x0 hxA hx0) (hdm x x0 hxA hx0) ha (hL.1 _ (hdm x x0 hxA hx0)))
          (le_join_l hL hLS (hdm z x0 hzA hx0) (hdm z x0 hzA hx0) ha (hL.1 _ (hdm z x0 hzA hx0))))
    · rw [(hAu x hxA).2.2.1, (hAu z hzA).2.2.2.1]
      exact hL.2.1 _ _ _ (hdm x z hxA hzA) (hjm (hdm x x0 hxA hx0) (hdm z x0 hzA hx0)) (hjm (hjm (hjm (hdm x x0 hxA hx0) ha) hb) (hjm (hjm (hdm z x0 hzA hx0) ha) hb))
        (huv_x0 x z hxA hzA)
        (hmono (hdm x x0 hxA hx0) (hdm z x0 hzA hx0)
          (hjm (hjm (hdm x x0 hxA hx0) ha) hb) (hjm (hjm (hdm z x0 hzA hx0) ha) hb)
          (le_join_l hL hLS (hdm x x0 hxA hx0) (hjm (hdm x x0 hxA hx0) ha) hb
            (le_join_l hL hLS (hdm x x0 hxA hx0) (hdm x x0 hxA hx0) ha (hL.1 _ (hdm x x0 hxA hx0))))
          (le_join_l hL hLS (hdm z x0 hzA hx0) (hjm (hdm z x0 hzA hx0) ha) hb
            (le_join_l hL hLS (hdm z x0 hzA hx0) (hdm z x0 hzA hx0) ha (hL.1 _ (hdm z x0 hzA hx0)))))
    · rw [(hAu x hxA).2.2.2.2.1, (hAu z hzA).2.2.2.2.2]
      exact hL.2.1 _ _ _ (hdm x z hxA hzA) (hjm (hdm x y0 hxA hy0) (hdm z y0 hzA hy0)) (hjm (hjm (hdm x y0 hxA hy0) hb) (hjm (hdm z y0 hzA hy0) hb))
        (huv_y0 x z hxA hzA)
        (hmono (hdm x y0 hxA hy0) (hdm z y0 hzA hy0) (hjm (hdm x y0 hxA hy0) hb) (hjm (hdm z y0 hzA hy0) hb)
          (le_join_l hL hLS (hdm x y0 hxA hy0) (hdm x y0 hxA hy0) hb (hL.1 _ (hdm x y0 hxA hy0)))
          (le_join_l hL hLS (hdm z y0 hzA hy0) (hdm z y0 hzA hy0) hb (hL.1 _ (hdm z y0 hzA hy0))))
  · -- x ∈ A, z = s1: LHS = d(x, x0) ⊔ a
    rw [(hAu x hxA).1]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [hAA x y hxA hyA, (hAu y hyA).1]
      exact join_le_of hLS (hdm x x0 hxA hx0) ha (hjm (hdm x y hxA hyA) (hjm (hdm y x0 hyA hx0) ha))
        (hL.2.1 _ _ _ (hdm x x0 hxA hx0) (hjm (hdm x y hxA hyA) (hdm y x0 hyA hx0)) (hjm (hdm x y hxA hyA) (hjm (hdm y x0 hyA hx0) ha))
          (hu x y x0 hxA hyA hx0)
          (hmono (hdm x y hxA hyA) (hdm y x0 hyA hx0) (hdm x y hxA hyA) (hjm (hdm y x0 hyA hx0) ha)
            (hL.1 _ (hdm x y hxA hyA))
            (le_join_l hL hLS (hdm y x0 hyA hx0) (hdm y x0 hyA hx0) ha (hL.1 _ (hdm y x0 hyA hx0)))))
        (le_join_r hL hLS ha (hdm x y hxA hyA) (hjm (hdm y x0 hyA hx0) ha)
          (le_join_r hL hLS ha (hdm y x0 hyA hx0) ha (hL.1 a ha)))
    · rw [(hAu x hxA).1, h11]
      exact le_join_l hL hLS (hjm (hdm x x0 hxA hx0) ha) (hjm (hdm x x0 hxA hx0) ha) hbot (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
    · rw [(hAu x hxA).2.2.1, h21]
      exact le_join_l hL hLS (hjm (hdm x x0 hxA hx0) ha) (hjm (hjm (hdm x x0 hxA hx0) ha) hb) hb
        (le_join_l hL hLS (hjm (hdm x x0 hxA hx0) ha) (hjm (hdm x x0 hxA hx0) ha) hb (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
    · rw [(hAu x hxA).2.2.2.2.1, h31]
      exact join_le_of hLS (hdm x x0 hxA hx0) ha (hjm (hjm (hdm x y0 hxA hy0) hb) hab)
        (hL.2.1 _ _ _ (hdm x x0 hxA hx0) (hjm (hjm (hdm x y0 hxA hy0) hb) ha) (hjm (hjm (hdm x y0 hxA hy0) hb) hab) (hux_uy x hxA)
          (hmono (hjm (hdm x y0 hxA hy0) hb) ha (hjm (hdm x y0 hxA hy0) hb) hab (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
            (le_join_l hL hLS ha ha hb (hL.1 a ha))))
        (le_join_r hL hLS ha (hjm (hdm x y0 hxA hy0) hb) hab (le_join_l hL hLS ha ha hb (hL.1 a ha)))
  · -- x ∈ A, z = s2: LHS = (d(x, x0) ⊔ a) ⊔ b
    rw [(hAu x hxA).2.2.1]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [hAA x y hxA hyA, (hAu y hyA).2.2.1]
      have hR := hjm (hdm x y hxA hyA) (hjm (hjm (hdm y x0 hyA hx0) ha) hb)
      refine join_le_of hLS (hjm (hdm x x0 hxA hx0) ha) hb hR ?_ ?_
      · refine join_le_of hLS (hdm x x0 hxA hx0) ha hR ?_ ?_
        · exact hL.2.1 _ _ _ (hdm x x0 hxA hx0) (hjm (hdm x y hxA hyA) (hdm y x0 hyA hx0)) hR
            (hu x y x0 hxA hyA hx0)
            (hmono (hdm x y hxA hyA) (hdm y x0 hyA hx0) (hdm x y hxA hyA) (hjm (hjm (hdm y x0 hyA hx0) ha) hb)
              (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))) (le_join_l hL hLS (hdm y x0 hyA hx0) (hjm (hdm y x0 hyA hx0) ha) hb
                (le_join_l hL hLS (hdm y x0 hyA hx0) (hdm y x0 hyA hx0) ha (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))))
        · exact le_join_r hL hLS ha (hdm x y hxA hyA) (hjm (hjm (hdm y x0 hyA hx0) ha) hb)
            (le_join_l hL hLS ha (hjm (hdm y x0 hyA hx0) ha) hb
              (le_join_r hL hLS ha (hdm y x0 hyA hx0) ha (hL.1 a ha)))
      · exact le_join_r hL hLS hb (hdm x y hxA hyA) (hjm (hjm (hdm y x0 hyA hx0) ha) hb)
          (le_join_r hL hLS hb (hjm (hdm y x0 hyA hx0) ha) hb (hL.1 b hb))
    · rw [(hAu x hxA).1, h12]
      exact hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
    · rw [(hAu x hxA).2.2.1, h22]
      exact le_join_l hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hbot (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
    · rw [(hAu x hxA).2.2.2.2.1, h32]
      have hR := hjm (hjm (hdm x y0 hxA hy0) hb) ha
      refine join_le_of hLS (hjm (hdm x x0 hxA hx0) ha) hb hR ?_ ?_
      · exact join_le_of hLS (hdm x x0 hxA hx0) ha hR (hux_uy x hxA)
          (le_join_r hL hLS ha (hjm (hdm x y0 hxA hy0) hb) ha (hL.1 a ha))
      · exact le_join_l hL hLS hb (hjm (hdm x y0 hxA hy0) hb) ha
          (le_join_r hL hLS hb (hdm x y0 hxA hy0) hb (hL.1 b hb))
  · -- x ∈ A, z = s3: LHS = d(x, y0) ⊔ b
    rw [(hAu x hxA).2.2.2.2.1]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [hAA x y hxA hyA, (hAu y hyA).2.2.2.2.1]
      exact join_le_of hLS (hdm x y0 hxA hy0) hb (hjm (hdm x y hxA hyA) (hjm (hdm y y0 hyA hy0) hb))
        (hL.2.1 _ _ _ (hdm x y0 hxA hy0) (hjm (hdm x y hxA hyA) (hdm y y0 hyA hy0)) (hjm (hdm x y hxA hyA) (hjm (hdm y y0 hyA hy0) hb))
          (hu x y y0 hxA hyA hy0)
          (hmono (hdm x y hxA hyA) (hdm y y0 hyA hy0) (hdm x y hxA hyA) (hjm (hdm y y0 hyA hy0) hb)
            (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))) (le_join_l hL hLS (hdm y y0 hyA hy0) (hdm y y0 hyA hy0) hb (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))))
        (le_join_r hL hLS hb (hdm x y hxA hyA) (hjm (hdm y y0 hyA hy0) hb)
          (le_join_r hL hLS hb (hdm y y0 hyA hy0) hb (hL.1 b hb)))
    · rw [(hAu x hxA).1, h13]
      exact join_le_of hLS (hdm x y0 hxA hy0) hb (hjm (hjm (hdm x x0 hxA hx0) ha) hab)
        (hL.2.1 _ _ _ (hdm x y0 hxA hy0) (hjm (hjm (hdm x x0 hxA hx0) ha) hb) (hjm (hjm (hdm x x0 hxA hx0) ha) hab) (huy_ux x hxA)
          (hmono (hjm (hdm x x0 hxA hx0) ha) hb (hjm (hdm x x0 hxA hx0) ha) hab (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
            (le_join_r hL hLS hb ha hb (hL.1 b hb))))
        (le_join_r hL hLS hb (hjm (hdm x x0 hxA hx0) ha) hab (le_join_r hL hLS hb ha hb (hL.1 b hb)))
    · rw [(hAu x hxA).2.2.1, h23]
      exact join_le_of hLS (hdm x y0 hxA hy0) hb (hjm (hjm (hjm (hdm x x0 hxA hx0) ha) hb) ha)
        (le_join_l hL hLS (hdm x y0 hxA hy0) (hjm (hjm (hdm x x0 hxA hx0) ha) hb) ha (huy_ux x hxA))
        (le_join_l hL hLS hb (hjm (hjm (hdm x x0 hxA hx0) ha) hb) ha
          (le_join_r hL hLS hb (hjm (hdm x x0 hxA hx0) ha) hb (hL.1 b hb)))
    · rw [(hAu x hxA).2.2.2.2.1, h33]
      exact le_join_l hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hbot (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
  · -- x = s1, z ∈ A: symmetric to (z ∈ A, s1)
    rw [(hAu z hzA).2.1]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.1, hAA y z hyA hzA]
      exact join_le_of hLS (hdm z x0 hzA hx0) ha (hjm (hjm (hdm y x0 hyA hx0) ha) (hdm y z hyA hzA))
        (hL.2.1 _ _ _ (hdm z x0 hzA hx0) (hjm (hdm z y hzA hyA) (hdm y x0 hyA hx0)) (hjm (hjm (hdm y x0 hyA hx0) ha) (hdm y z hyA hzA))
          (hu z y x0 hzA hyA hx0)
          (join_le_of hLS (hdm z y hzA hyA) (hdm y x0 hyA hx0) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
            (le_join_r hL hLS (hdm z y hzA hyA) (hjm (hdm y x0 hyA hx0) ha) (hdm y z hyA hzA)
              (by rw [hs z y hzA hyA]; exact hL.1 _ (hdm y z hyA hzA)))
            (le_join_l hL hLS (hdm y x0 hyA hx0) (hjm (hdm y x0 hyA hx0) ha) (hdm y z hyA hzA)
              (le_join_l hL hLS (hdm y x0 hyA hx0) (hdm y x0 hyA hx0) ha (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))))))
        (le_join_l hL hLS ha (hjm (hdm y x0 hyA hx0) ha) (hdm y z hyA hzA)
          (le_join_r hL hLS ha (hdm y x0 hyA hx0) ha (hL.1 a ha)))
    · rw [h11, (hAu z hzA).2.1]
      exact le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hbot (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
    · rw [h12, (hAu z hzA).2.2.2.1]
      exact le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_l hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
    · rw [h13, (hAu z hzA).2.2.2.2.2]
      exact join_le_of hLS (hdm z x0 hzA hx0) ha (hjm hab (hjm (hdm z y0 hzA hy0) hb))
        (hL.2.1 _ _ _ (hdm z x0 hzA hx0) (hjm (hjm (hdm z y0 hzA hy0) hb) ha) (hjm hab (hjm (hdm z y0 hzA hy0) hb)) (hux_uy z hzA)
          (join_le_of hLS (hjm (hdm z y0 hzA hy0) hb) ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
            (le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
            (le_join_l hL hLS ha hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_l hL hLS ha ha hb (hL.1 a ha)))))
        (le_join_l hL hLS ha hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_l hL hLS ha ha hb (hL.1 a ha)))
  · -- x = s1, z = s1: LHS = ⊥
    rw [h11]; exact hbot_le hrhs_mem
  · -- x = s1, z = s2: LHS = b
    rw [h12]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.1, (hAu y hyA).2.2.1]
      exact le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb))
    · rw [h11, h12]; exact le_join_r hL hLS hb hbot hb (hL.1 b hb)
    · rw [h12, h22]; exact le_join_l hL hLS hb hb hbot (hL.1 b hb)
    · rw [h13, h32]
      exact le_join_l hL hLS hb hab ha (le_join_r hL hLS hb ha hb (hL.1 b hb))
  · -- x = s1, z = s3: LHS = a ⊔ b
    rw [h13]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.1, (hAu y hyA).2.2.2.2.1]
      exact join_le_of hLS ha hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
        (le_join_l hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) ha (hL.1 a ha)))
        (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb)))
    · rw [h11, h13]; exact le_join_r hL hLS hab hbot hab (hL.1 _ hab)
    · rw [h12, h23]
      exact join_le_of hLS ha hb (hjm hb ha) (le_join_r hL hLS ha hb ha (hL.1 a ha))
        (le_join_l hL hLS hb hb ha (hL.1 b hb))
    · rw [h13, h33]; exact le_join_l hL hLS hab hab hbot (hL.1 _ hab)
  · -- x = s2, z ∈ A: LHS = (d(z, x0) ⊔ a) ⊔ b
    rw [(hAu z hzA).2.2.2.1]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.1, hAA y z hyA hzA]
      have hR := hjm (hjm (hjm (hdm y x0 hyA hx0) ha) hb) (hdm y z hyA hzA)
      refine join_le_of hLS (hjm (hdm z x0 hzA hx0) ha) hb hR ?_ ?_
      · refine join_le_of hLS (hdm z x0 hzA hx0) ha hR ?_ ?_
        · exact hL.2.1 _ _ _ (hdm z x0 hzA hx0) (hjm (hdm z y hzA hyA) (hdm y x0 hyA hx0)) hR
            (hu z y x0 hzA hyA hx0)
            (join_le_of hLS (hdm z y hzA hyA) (hdm y x0 hyA hx0) hR
              (le_join_r hL hLS (hdm z y hzA hyA) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA) (by rw [hs z y hzA hyA]; exact hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
              (le_join_l hL hLS (hdm y x0 hyA hx0) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA)
                (le_join_l hL hLS (hdm y x0 hyA hx0) (hjm (hdm y x0 hyA hx0) ha) hb
                  (le_join_l hL hLS (hdm y x0 hyA hx0) (hdm y x0 hyA hx0) ha (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))))))
        · exact le_join_l hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA)
            (le_join_l hL hLS ha (hjm (hdm y x0 hyA hx0) ha) hb
              (le_join_r hL hLS ha (hdm y x0 hyA hx0) ha (hL.1 a ha)))
      · exact le_join_l hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA)
          (le_join_r hL hLS hb (hjm (hdm y x0 hyA hx0) ha) hb (hL.1 b hb))
    · rw [h21, (hAu z hzA).2.1]
      exact join_le_of hLS (hjm (hdm z x0 hzA hx0) ha) hb (hjm hb (hjm (hdm z x0 hzA hx0) ha))
        (le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))) (le_join_l hL hLS hb hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 b hb))
    · rw [h22, (hAu z hzA).2.2.2.1]
      exact le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hbot (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
    · rw [h23, (hAu z hzA).2.2.2.2.2]
      have hR := hjm ha (hjm (hdm z y0 hzA hy0) hb)
      refine join_le_of hLS (hjm (hdm z x0 hzA hx0) ha) hb hR ?_ ?_
      · exact join_le_of hLS (hdm z x0 hzA hx0) ha hR
          (hL.2.1 _ _ _ (hdm z x0 hzA hx0) (hjm (hjm (hdm z y0 hzA hy0) hb) ha) hR (hux_uy z hzA)
            (join_le_of hLS (hjm (hdm z y0 hzA hy0) hb) ha hR
              (le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))) (le_join_l hL hLS ha ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 a ha))))
          (le_join_l hL hLS ha ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 a ha))
      · exact le_join_r hL hLS hb ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb))
  · -- x = s2, z = s1: LHS = b
    rw [h21]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.1, (hAu y hyA).1]
      exact le_join_l hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb))
    · rw [h21, h11]; exact le_join_l hL hLS hb hb hbot (hL.1 b hb)
    · rw [h22, h21]; exact le_join_r hL hLS hb hbot hb (hL.1 b hb)
    · rw [h23, h31]
      exact le_join_r hL hLS hb ha hab (le_join_r hL hLS hb ha hb (hL.1 b hb))
  · -- x = s2, z = s2: LHS = ⊥
    rw [h22]; exact hbot_le hrhs_mem
  · -- x = s2, z = s3: LHS = a
    rw [h23]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.1, (hAu y hyA).2.2.2.2.1]
      exact le_join_l hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_l hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) ha (hL.1 a ha)))
    · rw [h21, h13]
      exact le_join_r hL hLS ha hb hab (le_join_l hL hLS ha ha hb (hL.1 a ha))
    · rw [h22, h23]; exact le_join_r hL hLS ha hbot ha (hL.1 a ha)
    · rw [h23, h33]; exact le_join_l hL hLS ha ha hbot (hL.1 a ha)
  · -- x = s3, z ∈ A: LHS = d(z, y0) ⊔ b
    rw [(hAu z hzA).2.2.2.2.2]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.2.2, hAA y z hyA hzA]
      exact join_le_of hLS (hdm z y0 hzA hy0) hb (hjm (hjm (hdm y y0 hyA hy0) hb) (hdm y z hyA hzA))
        (hL.2.1 _ _ _ (hdm z y0 hzA hy0) (hjm (hdm z y hzA hyA) (hdm y y0 hyA hy0)) (hjm (hjm (hdm y y0 hyA hy0) hb) (hdm y z hyA hzA))
          (hu z y y0 hzA hyA hy0)
          (join_le_of hLS (hdm z y hzA hyA) (hdm y y0 hyA hy0) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
            (le_join_r hL hLS (hdm z y hzA hyA) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA) (by rw [hs z y hzA hyA]; exact hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
            (le_join_l hL hLS (hdm y y0 hyA hy0) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA)
              (le_join_l hL hLS (hdm y y0 hyA hy0) (hdm y y0 hyA hy0) hb (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))))))
        (le_join_l hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hdm y z hyA hzA) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb)))
    · rw [h31, (hAu z hzA).2.1]
      exact join_le_of hLS (hdm z y0 hzA hy0) hb (hjm hab (hjm (hdm z x0 hzA hx0) ha))
        (hL.2.1 _ _ _ (hdm z y0 hzA hy0) (hjm (hjm (hdm z x0 hzA hx0) ha) hb) (hjm hab (hjm (hdm z x0 hzA hx0) ha)) (huy_ux z hzA)
          (join_le_of hLS (hjm (hdm z x0 hzA hx0) ha) hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
            (le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))))
            (le_join_l hL hLS hb hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb ha hb (hL.1 b hb)))))
        (le_join_l hL hLS hb hab (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb ha hb (hL.1 b hb)))
    · rw [h32, (hAu z hzA).2.2.2.1]
      exact join_le_of hLS (hdm z y0 hzA hy0) hb (hjm ha (hjm (hjm (hdm z x0 hzA hx0) ha) hb))
        (le_join_r hL hLS (hdm z y0 hzA hy0) ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (huy_ux z hzA))
        (le_join_r hL hLS hb ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb)))
    · rw [h33, (hAu z hzA).2.2.2.2.2]
      exact le_join_r hL hLS (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hbot (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (hL.1 _ (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))))
  · -- x = s3, z = s1: LHS = a ⊔ b
    rw [h31]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.2.2, (hAu y hyA).1]
      exact join_le_of hLS ha hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption)))
        (le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) ha (hL.1 a ha)))
        (le_join_l hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_r hL hLS hb (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (hL.1 b hb)))
    · rw [h31, h11]; exact le_join_l hL hLS hab hab hbot (hL.1 _ hab)
    · rw [h32, h21]; exact hL.1 _ hab
    · rw [h33, h31]; exact le_join_r hL hLS hab hbot hab (hL.1 _ hab)
  · -- x = s3, z = s2: LHS = a
    rw [h32]
    rcases (mem_new_set_iff A y).mp hy with hyA | rfl | rfl | rfl
    · rw [(hAu y hyA).2.2.2.2.2, (hAu y hyA).2.2.1]
      exact le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) (le_join_l hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) hb (le_join_r hL hLS ha (by (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); (all_goals try apply hjm); all_goals (first | exact ha | exact hb | exact hab | exact hbot | (apply hdm <;> assumption))) ha (hL.1 a ha)))
    · rw [h31, h12]
      exact le_join_l hL hLS ha hab hb (le_join_l hL hLS ha ha hb (hL.1 a ha))
    · rw [h32, h22]; exact le_join_l hL hLS ha ha hbot (hL.1 a ha)
    · rw [h33, h32]; exact le_join_r hL hLS ha hbot ha (hL.1 a ha)
  · -- x = s3, z = s3: LHS = ⊥
    rw [h33]; exact hbot_le hrhs_mem

/-- `LATTICE5:19` — `d ⊆ new_bi_fun(d, q)`. -/
theorem th19 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : q ∈ prod4 A A L.carrier L.carrier) :
    d ⊆ new_bi_fun A L d q := by
  obtain ⟨hbi_new, hAA, _⟩ := def10 hL hLS hLB hd hq
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have hdfn := functionOf_isFunction hd
  have hdom_new : RELAT_1.dom (new_bi_fun A L d q) = ZFMISC_1.product (new_set A) (new_set A) :=
    hbi_new.2.1 hLne
  intro p hp
  obtain ⟨k, v, rfl⟩ := hdfn.1 p hp
  have ⟨hkdom, hv⟩ := (FUNCT_1.th1 hdfn.2).mp hp
  have hkAA : k ∈ ZFMISC_1.product A A := functionOf_dom_sub hd k hkdom
  obtain ⟨u, w, hu, hw, rfl⟩ := (ZFMISC_1.def2 A A k).mp hkAA
  have hu' : u ∈ new_set A := (mem_new_set_iff A u).mpr (Or.inl hu)
  have hw' : w ∈ new_set A := (mem_new_set_iff A w).mpr (Or.inl hw)
  have hval : v = biApp (new_bi_fun A L d q) u w := by
    rw [hAA u w hu hw]; exact hv
  rw [hval]
  exact FUNCT_1.def2.1 (hdom_new.symm ▸ ZFMISC_1.th87.mpr ⟨hu', hw'⟩)

/-! ## Transfinite one-step extension `ConsecutiveSet` and `ConsecutiveDelta` (`Def11`–`Def19`, `Th20`–`Th37`) -/

/-- Set of quadruples `[x, y, a, b]` with `d.(x, y) ≤ a ⊔ b`. -/
noncomputable def DistSet (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (prod4 A A L.carrier L.carrier)
    (fun q => ORDERS_2.le L (biApp d (q1_4 q) (q2_4 q)) (LATTICE3.posetJoin L (q3_4 q) (q4_4 q)))

/-- `LATTICE5:def 11` — `DistEsti(d) = card (DistSet A L d)`. -/
noncomputable def DistEsti (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (DistSet A L d)

private theorem card_isOrdinal {C : TarskiSet.{u}} (h : CARD_1.isCardinal C) : ORDINAL1.isOrdinal C := by
  obtain ⟨B, hB, rfl, _⟩ := h; exact hB

theorem def11 (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) :
    CARD_1.isCardinal (DistEsti A L d) ∧
      TARSKI.are_equipotent (DistEsti A L d) (DistSet A L d) :=
  ⟨CARD_1.card_isCardinal _, WELLORD2.are_equipotent_symm (CARD_1.def2 (DistSet A L d))⟩

/-- `LATTICE5:20` — For any distance function `d` on non-empty `A`, `DistEsti(d) ≠ ∅`. -/
theorem th20 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) :
    DistEsti A L d ≠ (∅ : TarskiSet.{u}) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  obtain ⟨x, hxA⟩ := XBOOLE_0.th7 hAne
  have hq : mkQuad x x (YELLOW_0.Bottom L) (YELLOW_0.Bottom L) ∈ DistSet A L d := by
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨mkQuad_mem_prod4.mpr ⟨hxA, hxA, hbot, hbot⟩, ?_⟩
    have ⟨h1, h2, h3, h4⟩ := quad_proj_mkQuad x x (YELLOW_0.Bottom L) (YELLOW_0.Bottom L)
    rw [h1, h2, h3, h4, hd.2.2.1 x hxA]
    exact (LATTICE3.posetJoin_spec hLS hbot hbot).2.1
  intro h0
  have heq := (def11 A L d).2
  rw [h0] at heq
  obtain ⟨Z, hZ⟩ := heq
  have hnot := hZ.2.1 _ hq
  obtain ⟨a, ha0, _⟩ := hnot
  exact not_mem_empty a ha0

/-- Helper: limit-step value for transfinite recursion `union rng L`. -/
noncomputable def limitUnion (_E L : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng L)

/-- `LATTICE5:def 12` — `ConsecutiveSet(A, O)`: transfinite iteration of `new_set` starting at `A`. -/
noncomputable def ConsecutiveSet (A O : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ x, ORDINAL2.RecWitness O x A (fun _ X => new_set X) limitUnion then
    Classical.choose h
  else (∅ : TarskiSet.{u})

theorem def12_iff (A : TarskiSet.{u}) (O : TarskiSet.{u}) (hO : ORDINAL1.isOrdinal O) (x : TarskiSet.{u}) :
    x = ConsecutiveSet A O ↔ ORDINAL2.RecWitness O x A (fun _ X => new_set X) limitUnion := by
  have ⟨hex, huniq⟩ := ORDINAL2.sch_TSDef (B0 := A) hO (fun _ X => new_set X) limitUnion
  unfold ConsecutiveSet
  rw [dite_eq_left hex]
  exact ⟨fun h => h ▸ Classical.choose_spec hex, fun hw => huniq x _ hw (Classical.choose_spec hex)⟩

/-- `LATTICE5:21` — `ConsecutiveSet(A, ∅) = A`. -/
theorem th21 (A : TarskiSet.{u}) : ConsecutiveSet A (∅ : TarskiSet.{u}) = A :=
  ORDINAL2.sch_TSResult0 (ConsecutiveSet A) (fun _ X => new_set X) limitUnion (def12_iff A)

/-- `LATTICE5:22` — `ConsecutiveSet(A, succ O) = new_set (ConsecutiveSet(A, O))`. -/
theorem th22 (A : TarskiSet.{u}) {O : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) :
    ConsecutiveSet A (ORDINAL1.succ O) = new_set (ConsecutiveSet A O) :=
  ORDINAL2.sch_TSResultS (ConsecutiveSet A) (fun _ X => new_set X) limitUnion (def12_iff A) O hO

/-- `LATTICE5:23` — At a non-empty limit ordinal `O`, `ConsecutiveSet(A, O) = union rng T`. -/
theorem th23 {A O T : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O)
    (hne : O ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal O)
    (hT : ORDINAL1.isTSequence T) (hdom : RELAT_1.dom T = O)
    (hval : ∀ O1, ORDINAL1.isOrdinal O1 → O1 ∈ O → FUNCT_1.apply T O1 = ConsecutiveSet A O1) :
    ConsecutiveSet A O = TARSKI.union (RELAT_1.rng T) :=
  ORDINAL2.sch_TSResultL (ConsecutiveSet A) (fun _ X => new_set X) limitUnion (def12_iff A)
    hO hne hlim hT hdom hval

/-- `LATTICE5:24` — `A ⊆ ConsecutiveSet(A, O)` for every ordinal `O`. -/
theorem th24 (A : TarskiSet.{u}) {O : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) :
    A ⊆ ConsecutiveSet A O := by
  refine ORDINAL2.sch_OrdinalInd (fun B => A ⊆ ConsecutiveSet A B) ?_ ?_ ?_ O hO
  · rw [th21]
  · intro B hB ih
    rw [th22 A hB]
    exact fun x hx => (mem_new_set_iff _ x).mpr (Or.inl (ih x hx))
  · intro B hB hne hlim ih
    obtain ⟨T, hT, hdom, hval⟩ := ORDINAL2.sch_TSLambda hB (ConsecutiveSet A)
    rw [th23 hB hne hlim hT hdom hval]
    have h0in : (∅ : TarskiSet.{u}) ∈ B := ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 hB ⟨XBOOLE_1.th2, hne.symm⟩
    intro x hx
    have hx0 : x ∈ ConsecutiveSet A ∅ := by rw [th21]; exact hx
    refine mem_union_iff.mpr ⟨ConsecutiveSet A ∅, hx0, ?_⟩
    rw [← hval ∅ ORDINAL1.empty_isOrdinal h0in]
    exact (FUNCT_1.def3 hT.1.2).mpr ⟨∅, hdom.symm ▸ h0in, rfl⟩

/-- Cluster registration: `ConsecutiveSet(A, O)` is non-empty when `A` is non-empty. -/
theorem ConsecutiveSet_nonempty {A O : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hO : ORDINAL1.isOrdinal O) :
    ConsecutiveSet A O ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hAne
  intro h0
  exact not_mem_empty x (h0 ▸ th24 A hO x hx)

/-- `LATTICE5:29` — `O1 ⊆ O2 → ConsecutiveSet(A, O1) ⊆ ConsecutiveSet(A, O2)`. -/
theorem th29 (A : TarskiSet.{u}) {O1 O2 : TarskiSet.{u}}
    (h1 : ORDINAL1.isOrdinal O1) (h2 : ORDINAL1.isOrdinal O2) (hsub : O1 ⊆ O2) :
    ConsecutiveSet A O1 ⊆ ConsecutiveSet A O2 := by
  refine ORDINAL2.sch_OrdinalInd (fun B => O1 ⊆ B → ConsecutiveSet A O1 ⊆ ConsecutiveSet A B)
    ?_ ?_ ?_ O2 h2 hsub
  · intro h0
    have heq : O1 = (∅ : TarskiSet.{u}) := eq_of_sub h0 XBOOLE_1.th2
    rw [heq]
  · intro B hB ih hsubS
    have hlt_or : O1 = ORDINAL1.succ B ∨ O1 ⊆ B := by
      rcases ORDINAL1.th14 h1 (ORDINAL1.th17 hB) with hlt | heq | hgt
      · exact Or.inr ((ORDINAL1.th22 h1 hB).mp hlt)
      · exact Or.inl heq
      · exact (no_2cycle (hsubS _ hgt) (hsubS _ hgt)).elim
    rcases hlt_or with rfl | hle
    · exact subset_refl _
    · rw [th22 A hB]
      exact fun x hx => (mem_new_set_iff _ x).mpr (Or.inl (ih hle x hx))
  · intro B hB hne hlim ih hsubB
    by_cases heq : O1 = B
    · rw [heq]
    · have h1inB : O1 ∈ B := ORDINAL1.th11 h1.1 hB ⟨hsubB, heq⟩
      obtain ⟨T, hT, hdom, hval⟩ := ORDINAL2.sch_TSLambda hB (ConsecutiveSet A)
      rw [th23 hB hne hlim hT hdom hval]
      intro x hx
      refine mem_union_iff.mpr ⟨ConsecutiveSet A O1, hx, ?_⟩
      rw [← hval O1 h1 h1inB]
      exact (FUNCT_1.def3 hT.1.2).mpr ⟨O1, hdom.symm ▸ h1inB, rfl⟩

/-- Helper: membership in `ConsecutiveSet A O` at a limit ordinal `O` comes from some `C ∈ O`. -/
private theorem mem_ConsecutiveSet_limit {A O x : TarskiSet.{u}}
    (hO : ORDINAL1.isOrdinal O) (hne : O ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal O)
    (hx : x ∈ ConsecutiveSet A O) :
    ∃ C, ORDINAL1.isOrdinal C ∧ C ∈ O ∧ x ∈ ConsecutiveSet A C := by
  obtain ⟨T, hT, hdom, hval⟩ := ORDINAL2.sch_TSLambda hO (ConsecutiveSet A)
  rw [th23 hO hne hlim hT hdom hval] at hx
  obtain ⟨Y, hxY, hYrng⟩ := mem_union_iff.mp hx
  obtain ⟨C, hCdom, rfl⟩ := (FUNCT_1.def3 hT.1.2).mp hYrng
  rw [hdom] at hCdom
  have hCord := ORDINAL1.th13 hO hCdom
  exact ⟨C, hCord, hCdom, hval C hCord hCdom ▸ hxY⟩

/-- `LATTICE5:def 13` — Mode `QuadrSeq of d`: one-to-one T-sequence with cardinal domain
    whose range is `DistSet A L d`. -/
def isQuadrSeq (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d q : TarskiSet.{u}) : Prop :=
  ORDINAL1.isTSequence q ∧
    CARD_1.isCardinal (RELAT_1.dom q) ∧
    FUNCT_1.isOneToOne q ∧
    RELAT_1.rng q = DistSet A L d

/-- Existence of a `QuadrSeq of d`. -/
theorem exists_QuadrSeq (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) :
    ∃ q, isQuadrSeq A L d q := by
  obtain ⟨hcard, hequip⟩ := def11 A L d
  obtain ⟨f, hfn, h11, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun _ _).mp hequip
  have hdom_ord : ORDINAL1.isOrdinal (RELAT_1.dom f) := hdom.symm ▸ card_isOrdinal hcard
  refine ⟨f, ⟨hfn, hdom_ord⟩, hdom.symm ▸ hcard, h11, hrng⟩

/-- `LATTICE5:def 14` — `Quadr(q, O) = q.O`. -/
noncomputable def Quadr (q O : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_1.apply q O

theorem def14 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hq : isQuadrSeq A L d q) (hO : ORDINAL1.isOrdinal O) (hOdom : O ∈ RELAT_1.dom q) :
    Quadr q O ∈ prod4 (ConsecutiveSet A O) (ConsecutiveSet A O) L.carrier L.carrier := by
  have hmem : Quadr q O ∈ DistSet A L d :=
    hq.2.2.2 ▸ (FUNCT_1.def3 hq.1.1.2).mpr ⟨O, hOdom, rfl⟩
  have hp4 := ((AXIOMS.sep_iff _ _ _).mp hmem).1
  have ⟨h1, h2, h3, h4, hqeq⟩ := quad_mem_proj hp4
  rw [hqeq]
  exact mkQuad_mem_prod4.mpr ⟨th24 A hO _ h1, th24 A hO _ h2, h3, h4⟩

/-- `LATTICE5:25` — `O ∈ DistEsti(d) ↔ O ∈ dom q` for any `QuadrSeq q` of `d`. -/
theorem th25 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hq : isQuadrSeq A L d q) :
    O ∈ DistEsti A L d ↔ O ∈ RELAT_1.dom q := by
  have hdom_eq : RELAT_1.dom q = DistEsti A L d := by
    have heq1 : TARSKI.are_equipotent (RELAT_1.dom q) (DistSet A L d) :=
      (WELLORD2.are_equipotent_fun _ _).mpr ⟨q, hq.1.1, hq.2.2.1, rfl, hq.2.2.2⟩
    have heq2 : TARSKI.are_equipotent (RELAT_1.dom q) (DistEsti A L d) :=
      WELLORD2.th15 heq1 (WELLORD2.are_equipotent_symm (def11 A L d).2)
    have hc1 := CARD_1.th5 (RELAT_1.dom q) (DistEsti A L d)
    have hcard_eq : CARD_1.card (RELAT_1.dom q) = CARD_1.card (DistEsti A L d) := hc1.mp heq2
    rw [CARD_1.card_of_cardinal hq.2.1, CARD_1.card_of_cardinal (def11 A L d).1] at hcard_eq
    exact hcard_eq
  rw [hdom_eq]

/-- `LATTICE5:def 15` — `BiFun(z, A, L) = z`. -/
def BiFun (z : TarskiSet.{u}) : TarskiSet.{u} := z

/-- `LATTICE5:def 16` — `ConsecutiveDelta(q, O)`: transfinite iteration of `new_bi_fun`
    along the quadruple sequence `q`. -/
noncomputable def ConsecutiveDelta (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u})
    (d q O : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ x, ORDINAL2.RecWitness O x d
      (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion then
    Classical.choose h
  else (∅ : TarskiSet.{u})

theorem def16_iff (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d q : TarskiSet.{u})
    (O : TarskiSet.{u}) (hO : ORDINAL1.isOrdinal O) (x : TarskiSet.{u}) :
    x = ConsecutiveDelta A L d q O ↔
      ORDINAL2.RecWitness O x d
        (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion := by
  have ⟨hex, huniq⟩ := ORDINAL2.sch_TSDef (B0 := d) hO
    (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion
  unfold ConsecutiveDelta
  rw [dite_eq_left hex]
  exact ⟨fun h => h ▸ Classical.choose_spec hex, fun hw => huniq x _ hw (Classical.choose_spec hex)⟩

/-- `LATTICE5:26` — `ConsecutiveDelta(q, ∅) = d`. -/
theorem th26 (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d q : TarskiSet.{u}) :
    ConsecutiveDelta A L d q (∅ : TarskiSet.{u}) = d :=
  ORDINAL2.sch_TSResult0 (ConsecutiveDelta A L d q)
    (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion
    (def16_iff A L d q)

/-- `LATTICE5:27` — `ConsecutiveDelta(q, succ O) = new_bi_fun(ConsecutiveDelta(q, O), Quadr(q, O))`. -/
theorem th27 (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d q : TarskiSet.{u})
    {O : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) :
    ConsecutiveDelta A L d q (ORDINAL1.succ O) =
      new_bi_fun (ConsecutiveSet A O) L (BiFun (ConsecutiveDelta A L d q O)) (Quadr q O) :=
  ORDINAL2.sch_TSResultS (ConsecutiveDelta A L d q)
    (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion
    (def16_iff A L d q) O hO

/-- `LATTICE5:28` — At a non-empty limit ordinal `O`, `ConsecutiveDelta(q, O) = union rng T`. -/
theorem th28 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O T : TarskiSet.{u}}
    (hO : ORDINAL1.isOrdinal O) (hne : O ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal O)
    (hT : ORDINAL1.isTSequence T) (hdom : RELAT_1.dom T = O)
    (hval : ∀ O1, ORDINAL1.isOrdinal O1 → O1 ∈ O → FUNCT_1.apply T O1 = ConsecutiveDelta A L d q O1) :
    ConsecutiveDelta A L d q O = TARSKI.union (RELAT_1.rng T) :=
  ORDINAL2.sch_TSResultL (ConsecutiveDelta A L d q)
    (fun C X => new_bi_fun (ConsecutiveSet A C) L (BiFun X) (Quadr q C)) limitUnion
    (def16_iff A L d q) hO hne hlim hT hdom hval

/-- Helper: combined monotonicity and `BiFunction` property of `ConsecutiveDelta` (`Th30` + `Th32`). -/
private theorem ConsecutiveDelta_bi_mono {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : isQuadrSeq A L d q)
    {O : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isBiFunction (ConsecutiveSet A O) L (ConsecutiveDelta A L d q O) ∧
      ∀ C, ORDINAL1.isOrdinal C → C ⊆ O →
        ConsecutiveDelta A L d q C ⊆ ConsecutiveDelta A L d q O := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  refine ORDINAL2.sch_OrdinalInd
    (fun B => B ⊆ DistEsti A L d →
      isBiFunction (ConsecutiveSet A B) L (ConsecutiveDelta A L d q B) ∧
        ∀ C, ORDINAL1.isOrdinal C → C ⊆ B →
          ConsecutiveDelta A L d q C ⊆ ConsecutiveDelta A L d q B)
    ?_ ?_ ?_ O hO hOsub
  · intro _
    rw [th21, th26]
    refine ⟨hd, fun C _ hC0 => ?_⟩
    have hCeq : C = (∅ : TarskiSet.{u}) := eq_of_sub hC0 XBOOLE_1.th2
    rw [hCeq, th26]
  · intro B hB ih hSsub
    have hBin : B ∈ DistEsti A L d := hSsub B (ORDINAL1.th6 B)
    have hBsub : B ⊆ DistEsti A L d := fun x hx => hSsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    have ⟨hbiB, hmonoB⟩ := ih hBsub
    have hqB : Quadr q B ∈ prod4 (ConsecutiveSet A B) (ConsecutiveSet A B) L.carrier L.carrier :=
      def14 hq hB ((th25 hq).mp hBin)
    have hbiS : isBiFunction (ConsecutiveSet A (ORDINAL1.succ B)) L
        (ConsecutiveDelta A L d q (ORDINAL1.succ B)) := by
      rw [th22 A hB, th27 A L d q hB]
      exact (def10 hL hLS hLB hbiB hqB).1
    have hstep : ConsecutiveDelta A L d q B ⊆ ConsecutiveDelta A L d q (ORDINAL1.succ B) := by
      rw [th27 A L d q hB]
      exact th19 hL hLS hLB hbiB hqB
    refine ⟨hbiS, fun C hC hCS => ?_⟩
    rcases ORDINAL1.th14 hC (ORDINAL1.th17 hB) with hlt | heq | hgt
    · exact fun p hp => hstep p (hmonoB C hC ((ORDINAL1.th22 hC hB).mp hlt) p hp)
    · rw [heq]
    · exact (no_2cycle (hCS _ hgt) (hCS _ hgt)).elim
  · intro B hB hne hlim ih hBsub
    obtain ⟨T, hT, hdom, hval⟩ := ORDINAL2.sch_TSLambda hB (ConsecutiveDelta A L d q)
    have heqB : ConsecutiveDelta A L d q B = TARSKI.union (RELAT_1.rng T) :=
      th28 hB hne hlim hT hdom hval
    have hCsub : ∀ C, ORDINAL1.isOrdinal C → C ∈ B → C ⊆ DistEsti A L d := fun C _ hCB =>
      fun x hx => hBsub x (hB.1 C hCB x hx)
    have hmono_lt : ∀ C, ORDINAL1.isOrdinal C → C ∈ B →
        ConsecutiveDelta A L d q C ⊆ ConsecutiveDelta A L d q B := fun C hC hCB => by
      rw [heqB]
      intro p hp
      refine mem_union_iff.mpr ⟨ConsecutiveDelta A L d q C, hp, ?_⟩
      rw [← hval C hC hCB]
      exact (FUNCT_1.def3 hT.1.2).mpr ⟨C, hdom.symm ▸ hCB, rfl⟩
    have hmem_lim : ∀ p, p ∈ ConsecutiveDelta A L d q B →
        ∃ C, ORDINAL1.isOrdinal C ∧ C ∈ B ∧ p ∈ ConsecutiveDelta A L d q C := fun p hp => by
      rw [heqB] at hp
      obtain ⟨Y, hpY, hYrng⟩ := mem_union_iff.mp hp
      obtain ⟨C, hCdom, rfl⟩ := (FUNCT_1.def3 hT.1.2).mp hYrng
      rw [hdom] at hCdom
      have hC := ORDINAL1.th13 hB hCdom
      exact ⟨C, hC, hCdom, hval C hC hCdom ▸ hpY⟩
    have hrel : RELAT_1.isRelation (ConsecutiveDelta A L d q B) := fun p hp => by
      obtain ⟨C, hC, hCB, hpC⟩ := hmem_lim p hp
      exact (functionOf_isFunction (ih C hCB (hCsub C hC hCB)).1).1 p hpC
    have hfnlike : FUNCT_1.isFunctionLike (ConsecutiveDelta A L d q B) := by
      intro x y1 y2 h1 h2
      obtain ⟨C1, hC1, hC1B, hp1⟩ := hmem_lim _ h1
      obtain ⟨C2, hC2, hC2B, hp2⟩ := hmem_lim _ h2
      rcases ORDINAL1.th16 hC1 hC2 with h12 | h21
      · have hp1' := (ih C2 hC2B (hCsub C2 hC2 hC2B)).2 C1 hC1 h12 _ hp1
        exact (functionOf_isFunction (ih C2 hC2B (hCsub C2 hC2 hC2B)).1).2 x y1 y2 hp1' hp2
      · have h21sub : C2 ⊆ C1 := hC1.1 C2 h21
        have hp2' := (ih C1 hC1B (hCsub C1 hC1 hC1B)).2 C2 hC2 h21sub _ hp2
        exact (functionOf_isFunction (ih C1 hC1B (hCsub C1 hC1 hC1B)).1).2 x y1 y2 hp1 hp2'
    have hsub_prod : ConsecutiveDelta A L d q B ⊆
        ZFMISC_1.product (ZFMISC_1.product (ConsecutiveSet A B) (ConsecutiveSet A B)) L.carrier := by
      intro p hp
      obtain ⟨C, hC, hCB, hpC⟩ := hmem_lim p hp
      have hpP := (ih C hCB (hCsub C hC hCB)).1.1.2 p hpC
      obtain ⟨k, v, hk, hv, rfl⟩ := (ZFMISC_1.def2 _ L.carrier p).mp hpP
      obtain ⟨u, w, hu, hw, rfl⟩ := (ZFMISC_1.def2 _ _ k).mp hk
      have hCsubB : C ⊆ B := hB.1 C hCB
      exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨th29 A hC hB hCsubB u hu, th29 A hC hB hCsubB w hw⟩, hv⟩
    have hdomB : RELAT_1.dom (ConsecutiveDelta A L d q B) =
        ZFMISC_1.product (ConsecutiveSet A B) (ConsecutiveSet A B) := by
      apply eq_of_sub
      · intro k hk
        obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ k).mp hk
        exact (ZFMISC_1.th87.mp (hsub_prod _ hv)).1
      · intro k hk
        obtain ⟨u, w, hu, hw, rfl⟩ := (ZFMISC_1.def2 _ _ k).mp hk
        obtain ⟨C1, hC1, hC1B, hu1⟩ := mem_ConsecutiveSet_limit hB hne hlim hu
        obtain ⟨C2, hC2, hC2B, hw2⟩ := mem_ConsecutiveSet_limit hB hne hlim hw
        rcases ORDINAL1.th16 hC1 hC2 with h12 | h21
        · have hu2 : u ∈ ConsecutiveSet A C2 := th29 A hC1 hC2 h12 u hu1
          have hdomC2 : TARSKI.pair u w ∈ RELAT_1.dom (ConsecutiveDelta A L d q C2) := by
            rw [(ih C2 hC2B (hCsub C2 hC2 hC2B)).1.2.1 hLne]
            exact ZFMISC_1.th87.mpr ⟨hu2, hw2⟩
          obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ _).mp hdomC2
          exact (RELAT_1.dom_iff _ _).mpr ⟨v, hmono_lt C2 hC2 hC2B _ hv⟩
        · have hw1 : w ∈ ConsecutiveSet A C1 := th29 A hC2 hC1 (hC1.1 C2 h21) w hw2
          have hdomC1 : TARSKI.pair u w ∈ RELAT_1.dom (ConsecutiveDelta A L d q C1) := by
            rw [(ih C1 hC1B (hCsub C1 hC1 hC1B)).1.2.1 hLne]
            exact ZFMISC_1.th87.mpr ⟨hu1, hw1⟩
          obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ _).mp hdomC1
          exact (RELAT_1.dom_iff _ _).mpr ⟨v, hmono_lt C1 hC1 hC1B _ hv⟩
    refine ⟨⟨⟨⟨hrel, hfnlike⟩, hsub_prod⟩, fun _ => hdomB, fun h => absurd h hLne⟩, fun C hC hCB => ?_⟩
    by_cases heq : C = B
    · rw [heq]
    · exact hmono_lt C hC (ORDINAL1.th11 hC.1 hB ⟨hCB, heq⟩)

/-- `LATTICE5:30` — `ConsecutiveDelta(q, O)` is a `BiFunction` of `ConsecutiveSet(A, O), L`. -/
theorem th30 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isBiFunction (ConsecutiveSet A O) L (ConsecutiveDelta A L d q O) :=
  (ConsecutiveDelta_bi_mono hL hLS hLB hd hq hO hOsub).1

/-- `LATTICE5:31` — `d ⊆ ConsecutiveDelta(q, O)`. -/
theorem th31 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    d ⊆ ConsecutiveDelta A L d q O :=
  by
    have h := (ConsecutiveDelta_bi_mono hL hLS hLB hd hq hO hOsub).2 ∅ ORDINAL1.empty_isOrdinal XBOOLE_1.th2
    rw [th26] at h; exact h

/-- `LATTICE5:32` — `O1 ⊆ O2 → ConsecutiveDelta(q, O1) ⊆ ConsecutiveDelta(q, O2)`. -/
theorem th32 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O1 O2 : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : isQuadrSeq A L d q)
    (h1 : ORDINAL1.isOrdinal O1) (h2 : ORDINAL1.isOrdinal O2)
    (h12 : O1 ⊆ O2) (h2sub : O2 ⊆ DistEsti A L d) :
    ConsecutiveDelta A L d q O1 ⊆ ConsecutiveDelta A L d q O2 :=
  (ConsecutiveDelta_bi_mono hL hLS hLB hd hq h2 h2sub).2 O1 h1 h12

/-- Helper: `biApp (ConsecutiveDelta A L d q O) x y` agrees with `ConsecutiveDelta ... C` for `C ⊆ O`. -/
private theorem ConsecutiveDelta_biApp_eq {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    {d q C O x y : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hq : isQuadrSeq A L d q)
    (hC : ORDINAL1.isOrdinal C) (hO : ORDINAL1.isOrdinal O)
    (hCO : C ⊆ O) (hOsub : O ⊆ DistEsti A L d)
    (hx : x ∈ ConsecutiveSet A C) (hy : y ∈ ConsecutiveSet A C) :
    biApp (ConsecutiveDelta A L d q C) x y = biApp (ConsecutiveDelta A L d q O) x y := by
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ bottom_mem hL hLB)
  have hbiC := th30 hL hLS hLB hd hq hC (fun z hz => hOsub z (hCO z hz))
  have hbiO := th30 hL hLS hLB hd hq hO hOsub
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom (ConsecutiveDelta A L d q C) := by
    rw [hbiC.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  exact mem_eq_of_sub (functionOf_isFunction hbiC) (functionOf_isFunction hbiO)
    (th32 hL hLS hLB hd hq hC hO hCO hOsub) hdom

/-- `LATTICE5:33` — `ConsecutiveDelta(q, O)` is zeroed when `d` is zeroed. -/
theorem th33 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hz : isZeroed A L d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isZeroed (ConsecutiveSet A O) L (ConsecutiveDelta A L d q O) := by
  refine ORDINAL2.sch_OrdinalInd
    (fun B => B ⊆ DistEsti A L d → isZeroed (ConsecutiveSet A B) L (ConsecutiveDelta A L d q B))
    ?_ ?_ ?_ O hO hOsub
  · intro _; rw [th21, th26]; exact hz
  · intro B hB ih hSsub
    have hBin : B ∈ DistEsti A L d := hSsub B (ORDINAL1.th6 B)
    have hBsub : B ⊆ DistEsti A L d := fun x hx => hSsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    rw [th22 A hB, th27 A L d q hB]
    exact th16 hL hLS hLB (th30 hL hLS hLB hd hq hB hBsub) (ih hBsub) (def14 hq hB ((th25 hq).mp hBin))
  · intro B hB hne hlim ih hBsub x hx
    obtain ⟨C, hC, hCB, hxC⟩ := mem_ConsecutiveSet_limit hB hne hlim hx
    have hCsubB : C ⊆ B := hB.1 C hCB
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC hB hCsubB hBsub hxC hxC]
    exact ih C hCB (fun z hz => hBsub z (hCsubB z hz)) x hxC

/-- `LATTICE5:34` — `ConsecutiveDelta(q, O)` is symmetric when `d` is symmetric. -/
theorem th34 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hs : isSymmetric A d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isSymmetric (ConsecutiveSet A O) (ConsecutiveDelta A L d q O) := by
  refine ORDINAL2.sch_OrdinalInd
    (fun B => B ⊆ DistEsti A L d → isSymmetric (ConsecutiveSet A B) (ConsecutiveDelta A L d q B))
    ?_ ?_ ?_ O hO hOsub
  · intro _; rw [th21, th26]; exact hs
  · intro B hB ih hSsub
    have hBin : B ∈ DistEsti A L d := hSsub B (ORDINAL1.th6 B)
    have hBsub : B ⊆ DistEsti A L d := fun x hx => hSsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    rw [th22 A hB, th27 A L d q hB]
    exact th17 hL hLS hLB (th30 hL hLS hLB hd hq hB hBsub) (ih hBsub) (def14 hq hB ((th25 hq).mp hBin))
  · intro B hB hne hlim ih hBsub x y hx hy
    obtain ⟨C1, hC1, hC1B, hx1⟩ := mem_ConsecutiveSet_limit hB hne hlim hx
    obtain ⟨C2, hC2, hC2B, hy2⟩ := mem_ConsecutiveSet_limit hB hne hlim hy
    rcases ORDINAL1.th16 hC1 hC2 with h12 | h21
    · have hx2 := th29 A hC1 hC2 h12 x hx1
      have hC2subB : C2 ⊆ B := hB.1 C2 hC2B
      rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC2 hB hC2subB hBsub hx2 hy2,
          ← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC2 hB hC2subB hBsub hy2 hx2]
      exact ih C2 hC2B (fun z hz => hBsub z (hC2subB z hz)) x y hx2 hy2
    · have hy1 := th29 A hC2 hC1 (hC1.1 C2 h21) y hy2
      have hC1subB : C1 ⊆ B := hB.1 C1 hC1B
      rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC1 hB hC1subB hBsub hx1 hy1,
          ← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC1 hB hC1subB hBsub hy1 hx1]
      exact ih C1 hC1B (fun z hz => hBsub z (hC1subB z hz)) x y hx1 hy1

/-- `LATTICE5:35` — `ConsecutiveDelta(q, O)` is `u.t.i.` when `d` is symmetric and `u.t.i.`
    and `O ⊆ DistEsti(d)`. -/
theorem th35 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isBiFunction A L d) (hs : isSymmetric A d) (hu : isUTI A L d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isUTI (ConsecutiveSet A O) L (ConsecutiveDelta A L d q O) := by
  refine ORDINAL2.sch_OrdinalInd
    (fun B => B ⊆ DistEsti A L d → isUTI (ConsecutiveSet A B) L (ConsecutiveDelta A L d q B))
    ?_ ?_ ?_ O hO hOsub
  · intro _; rw [th21, th26]; exact hu
  · intro B hB ih hSsub
    have hBin : B ∈ DistEsti A L d := hSsub B (ORDINAL1.th6 B)
    have hBsub : B ⊆ DistEsti A L d := fun x hx => hSsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    have hBdom : B ∈ RELAT_1.dom q := (th25 hq).mp hBin
    have hqDist : Quadr q B ∈ DistSet A L d :=
      hq.2.2.2 ▸ (FUNCT_1.def3 hq.1.1.2).mpr ⟨B, hBdom, rfl⟩
    have ⟨hp4, hle_d⟩ := (AXIOMS.sep_iff _ _ _).mp hqDist
    have ⟨hq1A, hq2A, _, _, _⟩ := quad_mem_proj hp4
    have hbound : ORDERS_2.le L
        (biApp (ConsecutiveDelta A L d q B) (q1_4 (Quadr q B)) (q2_4 (Quadr q B)))
        (LATTICE3.posetJoin L (q3_4 (Quadr q B)) (q4_4 (Quadr q B))) := by
      have heq : biApp d (q1_4 (Quadr q B)) (q2_4 (Quadr q B)) =
          biApp (ConsecutiveDelta A L d q B) (q1_4 (Quadr q B)) (q2_4 (Quadr q B)) := by
        have h0 := ConsecutiveDelta_biApp_eq hL hLS hLB hd hq ORDINAL1.empty_isOrdinal hB
          XBOOLE_1.th2 hBsub (th21 A ▸ hq1A) (th21 A ▸ hq2A)
        rw [th26] at h0; exact h0
      rw [← heq]; exact hle_d
    rw [th22 A hB, th27 A L d q hB]
    exact th18 hL hLS hLB (th30 hL hLS hLB hd hq hB hBsub)
      (th34 hL hLS hLB hd hs hq hB hBsub) (ih hBsub) (def14 hq hB hBdom) hbound
  · intro B hB hne hlim ih hBsub x y z hx hy hz
    obtain ⟨C1, hC1, hC1B, hx1⟩ := mem_ConsecutiveSet_limit hB hne hlim hx
    obtain ⟨C2, hC2, hC2B, hy2⟩ := mem_ConsecutiveSet_limit hB hne hlim hy
    obtain ⟨C3, hC3, hC3B, hz3⟩ := mem_ConsecutiveSet_limit hB hne hlim hz
    -- Pick the maximum of C1, C2, C3
    have hmax12 : ∃ C12, ORDINAL1.isOrdinal C12 ∧ C12 ∈ B ∧ C1 ⊆ C12 ∧ C2 ⊆ C12 := by
      rcases ORDINAL1.th16 hC1 hC2 with h | h
      · exact ⟨C2, hC2, hC2B, h, subset_refl _⟩
      · exact ⟨C1, hC1, hC1B, subset_refl _, hC1.1 C2 h⟩
    obtain ⟨C12, hC12, hC12B, h1_12, h2_12⟩ := hmax12
    have hmax : ∃ C, ORDINAL1.isOrdinal C ∧ C ∈ B ∧ C1 ⊆ C ∧ C2 ⊆ C ∧ C3 ⊆ C := by
      rcases ORDINAL1.th16 hC12 hC3 with h | h
      · exact ⟨C3, hC3, hC3B, fun w hw => h w (h1_12 w hw), fun w hw => h w (h2_12 w hw), subset_refl _⟩
      · exact ⟨C12, hC12, hC12B, h1_12, h2_12, hC12.1 C3 h⟩
    obtain ⟨C, hC, hCB, h1C, h2C, h3C⟩ := hmax
    have hxC := th29 A hC1 hC h1C x hx1
    have hyC := th29 A hC2 hC h2C y hy2
    have hzC := th29 A hC3 hC h3C z hz3
    have hCsubB : C ⊆ B := hB.1 C hCB
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC hB hCsubB hBsub hxC hzC,
        ← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC hB hCsubB hBsub hxC hyC,
        ← ConsecutiveDelta_biApp_eq hL hLS hLB hd hq hC hB hCsubB hBsub hyC hzC]
    exact ih C hCB (fun w hw => hBsub w (hCsubB w hw)) x y z hxC hyC hzC

/-- `LATTICE5:36` (unlabeled theorem at L4002) — `ConsecutiveDelta(q, O)` is a
    `distance_function` on `ConsecutiveSet(A, O)` for `O ⊆ DistEsti(d)`. -/
theorem th36 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d q O : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) (hq : isQuadrSeq A L d q)
    (hO : ORDINAL1.isOrdinal O) (hOsub : O ⊆ DistEsti A L d) :
    isDistanceFunction (ConsecutiveSet A O) L (ConsecutiveDelta A L d q O) :=
  ⟨th30 hL hLS hLB hd.1 hq hO hOsub,
   th34 hL hLS hLB hd.1 hd.2.1 hq hO hOsub,
   th33 hL hLS hLB hd.1 hd.2.2.1 hq hO hOsub,
   th35 hL hLS hLB hd.1 hd.2.1 hd.2.2.2 hq hO hOsub⟩

/-- `LATTICE5:def 17` — `NextSet(d) = ConsecutiveSet(A, DistEsti(d))`. -/
noncomputable def NextSet (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) (d : TarskiSet.{u}) : TarskiSet.{u} :=
  ConsecutiveSet A (DistEsti A L d)

/-- Cluster registration: `NextSet(d)` is non-empty when `A` is non-empty. -/
theorem NextSet_nonempty {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u})) : NextSet A L d ≠ (∅ : TarskiSet.{u}) :=
  ConsecutiveSet_nonempty hAne (card_isOrdinal (def11 A L d).1)

/-- `LATTICE5:def 18` — `NextDelta(q) = ConsecutiveDelta(q, DistEsti(d))`. -/
noncomputable def NextDelta (A : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u})
    (d q : TarskiSet.{u}) : TarskiSet.{u} :=
  ConsecutiveDelta A L d q (DistEsti A L d)

theorem NextDelta_isDistanceFunction {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    {d q : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) (hq : isQuadrSeq A L d q) :
    isDistanceFunction (NextSet A L d) L (NextDelta A L d q) :=
  th36 hL hLS hLB hd hq (card_isOrdinal (def11 A L d).1) (subset_refl _)

/-- `LATTICE5:def 19` — `Aq, dq is_extension_of A, d`. -/
def is_extension_of (L : ORDERS_2.RelStr.{u}) (Aq dq A d : TarskiSet.{u}) : Prop :=
  ∃ q, isQuadrSeq A L d q ∧ Aq = NextSet A L d ∧ dq = NextDelta A L d q

/-- `LATTICE5:37` — Every `d.(x, y) ≤ a ⊔ b` is witnessed by 3 intermediate points
    `z1, z2, z3 ∈ Aq` with `dq(x, z1) = a`, `dq(z1, z2) = b`, `dq(z2, z3) = a`, `dq(z3, y) = b`. -/
theorem th37 {A Aq : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d dq x y a b : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) (hext : is_extension_of L Aq dq A d)
    (hx : x ∈ A) (hy : y ∈ A) (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hle : ORDERS_2.le L (biApp d x y) (LATTICE3.posetJoin L a b)) :
    ∃ z1 z2 z3, z1 ∈ Aq ∧ z2 ∈ Aq ∧ z3 ∈ Aq ∧
      biApp dq x z1 = a ∧ biApp dq z2 z3 = a ∧ biApp dq z1 z2 = b ∧ biApp dq z3 y = b := by
  obtain ⟨q, hq, rfl, rfl⟩ := hext
  have hDord : ORDINAL1.isOrdinal (DistEsti A L d) := card_isOrdinal (def11 A L d).1
  have hqmem : mkQuad x y a b ∈ DistSet A L d := by
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨mkQuad_mem_prod4.mpr ⟨hx, hy, ha, hb⟩, ?_⟩
    have ⟨h1, h2, h3, h4⟩ := quad_proj_mkQuad x y a b
    rw [h1, h2, h3, h4]; exact hle
  rw [← hq.2.2.2] at hqmem
  obtain ⟨C, hCdom, hqC⟩ := (FUNCT_1.def3 hq.1.1.2).mp hqmem
  have hCin : C ∈ DistEsti A L d := (th25 hq).mpr hCdom
  have hC : ORDINAL1.isOrdinal C := ORDINAL1.th13 hDord hCin
  have hSsub : ORDINAL1.succ C ⊆ DistEsti A L d := (ORDINAL1.th21 hC hDord).mp hCin
  have hCsub : C ⊆ DistEsti A L d := fun w hw => hSsub w ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hw))
  let AC := ConsecutiveSet A C
  let dC := ConsecutiveDelta A L d q C
  let dS := ConsecutiveDelta A L d q (ORDINAL1.succ C)
  let z1 := TARSKI.singleton AC
  let z2 := TARSKI.singleton z1
  let z3 := TARSKI.singleton z2
  have hxC : x ∈ AC := th24 A hC x hx
  have hyC : y ∈ AC := th24 A hC y hy
  have hz1S : z1 ∈ ConsecutiveSet A (ORDINAL1.succ C) := by
    rw [th22 A hC]; exact (mem_new_set_iff AC z1).mpr (Or.inr (Or.inl rfl))
  have hz2S : z2 ∈ ConsecutiveSet A (ORDINAL1.succ C) := by
    rw [th22 A hC]; exact (mem_new_set_iff AC z2).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hz3S : z3 ∈ ConsecutiveSet A (ORDINAL1.succ C) := by
    rw [th22 A hC]; exact (mem_new_set_iff AC z3).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hxS : x ∈ ConsecutiveSet A (ORDINAL1.succ C) := by
    rw [th22 A hC]; exact (mem_new_set_iff AC x).mpr (Or.inl hxC)
  have hyS : y ∈ ConsecutiveSet A (ORDINAL1.succ C) := by
    rw [th22 A hC]; exact (mem_new_set_iff AC y).mpr (Or.inl hyC)
  have hSord : ORDINAL1.isOrdinal (ORDINAL1.succ C) := ORDINAL1.th17 hC
  have hbiC := th30 hL hLS hLB hd.1 hq hC hCsub
  have hzC := th33 hL hLS hLB hd.1 hd.2.2.1 hq hC hCsub
  have hqC' : Quadr q C = mkQuad x y a b := hqC.symm
  have hd10 := def10 hL hLS hLB hbiC (def14 hq hC hCdom)
  have hbot_join : ∀ w, w ∈ L.carrier → LATTICE3.posetJoin L (YELLOW_0.Bottom L) w = w := fun w hw => by
    have hj := LATTICE3.posetJoin_spec hLS (bottom_mem hL hLB) hw
    exact hL.2.2 _ w hj.1 hw (hj.2.2.2 w hw (YELLOW_0.th44 hLB hL.2.2 hw) (hL.1 w hw)) hj.2.2.1
  have ⟨h1, h2, h3, h4⟩ := quad_proj_mkQuad x y a b
  have hdS_eq : dS = new_bi_fun AC L dC (Quadr q C) := th27 A L d q hC
  refine ⟨z1, z2, z3, th29 A hSord hDord hSsub z1 hz1S,
    th29 A hSord hDord hSsub z2 hz2S, th29 A hSord hDord hSsub z3 hz3S, ?_, ?_, ?_, ?_⟩
  · unfold NextDelta
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd.1 hq hSord hDord hSsub (subset_refl _) hxS hz1S]
    change biApp dS x z1 = a
    rw [hdS_eq, (hd10.2.2.2.2.2.2.2.2.2.2.2 x hxC).1, hqC', h1, h3, hzC x hxC, hbot_join a ha]
  · unfold NextDelta
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd.1 hq hSord hDord hSsub (subset_refl _) hz2S hz3S]
    change biApp dS z2 z3 = a
    rw [hdS_eq, hd10.2.2.2.2.2.1, hqC', h3]
  · unfold NextDelta
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd.1 hq hSord hDord hSsub (subset_refl _) hz1S hz2S]
    change biApp dS z1 z2 = b
    rw [hdS_eq, hd10.2.2.2.2.2.2.2.1, hqC', h4]
  · unfold NextDelta
    rw [← ConsecutiveDelta_biApp_eq hL hLS hLB hd.1 hq hSord hDord hSsub (subset_refl _) hz3S hyS]
    change biApp dS z3 y = b
    rw [hdS_eq, (hd10.2.2.2.2.2.2.2.2.2.2.2 y hyC).2.2.2.2.2, hqC', h2, h4, hzC y hyC, hbot_join b hb]

/-! ## Countable Extension Sequences, `BasicDF`, and Jónsson's Theorem (`Def20`–`Def21`, `Th38`–`Th44`) -/

/-- `LATTICE5:def 20` — Mode `ExtensionSeq of A, d`. -/
def isExtensionSeq (L : ORDERS_2.RelStr.{u}) (A d S : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction S ∧
    RELAT_1.dom S = ORDINAL1.omega ∧
    FUNCT_1.apply S (∅ : TarskiSet.{u}) = TARSKI.pair A d ∧
    ∀ n, ORDINAL1.isNatural n →
      ∃ A9 d9 Aq dq, A9 ≠ (∅ : TarskiSet.{u}) ∧ isDistanceFunction A9 L d9 ∧
        Aq ≠ (∅ : TarskiSet.{u}) ∧ isDistanceFunction Aq L dq ∧
        is_extension_of L Aq dq A9 d9 ∧
        FUNCT_1.apply S n = TARSKI.pair A9 d9 ∧
        FUNCT_1.apply S (n +ᶜ FUNCT_3.one) = TARSKI.pair Aq dq

/-- Existence of an `ExtensionSeq of A, d`. -/
theorem exists_ExtensionSeq {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) :
    ∃ S, isExtensionSeq L A d S := by
  let step : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun _ p =>
    let A9 := XTUPLE_0.fst p
    let d9 := XTUPLE_0.snd p
    let q := Classical.choose (exists_QuadrSeq A9 L d9)
    TARSKI.pair (NextSet A9 L d9) (NextDelta A9 L d9 q)
  obtain ⟨S, hS, hdomS, h0, hsucc, _⟩ :=
    ORDINAL2.sch_TSExist1 (B0 := TARSKI.pair A d) ORDINAL1.def11.1 step limitUnion
  have hstep_ok : ∀ n, ORDINAL1.isNatural n →
      ∃ A9 d9, A9 ≠ (∅ : TarskiSet.{u}) ∧ isDistanceFunction A9 L d9 ∧
        FUNCT_1.apply S n = TARSKI.pair A9 d9 := by
    intro n hn
    refine NAT_1.sch_NatInd (fun k => ∃ A9 d9, A9 ≠ (∅ : TarskiSet.{u}) ∧
      isDistanceFunction A9 L d9 ∧ FUNCT_1.apply S k = TARSKI.pair A9 d9) ?_ ?_ n hn
    · exact ⟨A, d, hAne, hd, h0 ORDINAL1.def11.2.1⟩
    · intro k hk ⟨A9, d9, hA9ne, hd9, hSk⟩
      have hsucc_in : ORDINAL1.succ k ∈ ORDINAL1.omega :=
        (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural hk)
      have hSk1 : FUNCT_1.apply S (k +ᶜ FUNCT_3.one) = step k (FUNCT_1.apply S k) := by
        rw [← NAT_1.th38 hk]; exact hsucc k (nat_isOrdinal hk) hsucc_in
      rw [hSk1, hSk]
      change ∃ Aq dq, Aq ≠ ∅ ∧ isDistanceFunction Aq L dq ∧
        TARSKI.pair (NextSet (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9)))
          (NextDelta (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9))
            (Classical.choose (exists_QuadrSeq (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9))))) =
          TARSKI.pair Aq dq
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨NextSet A9 L d9, NextDelta A9 L d9 (Classical.choose (exists_QuadrSeq A9 L d9)),
        NextSet_nonempty hA9ne,
        NextDelta_isDistanceFunction hL hLS hLB hd9 (Classical.choose_spec (exists_QuadrSeq A9 L d9)), rfl⟩
  refine ⟨S, hS.1, hdomS, h0 ORDINAL1.def11.2.1, fun n hn => ?_⟩
  obtain ⟨A9, d9, hA9ne, hd9, hSn⟩ := hstep_ok n hn
  have hsucc_in : ORDINAL1.succ n ∈ ORDINAL1.omega :=
    (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural hn)
  have hSn1 : FUNCT_1.apply S (n +ᶜ FUNCT_3.one) = step n (FUNCT_1.apply S n) := by
    rw [← NAT_1.th38 hn]; exact hsucc n (nat_isOrdinal hn) hsucc_in
  rw [hSn] at hSn1
  let q := Classical.choose (exists_QuadrSeq A9 L d9)
  have hq := Classical.choose_spec (exists_QuadrSeq A9 L d9)
  have hSn1' : FUNCT_1.apply S (n +ᶜ FUNCT_3.one) = TARSKI.pair (NextSet A9 L d9) (NextDelta A9 L d9 q) := by
    rw [hSn1]; change TARSKI.pair (NextSet (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9)))
      (NextDelta (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9))
        (Classical.choose (exists_QuadrSeq (XTUPLE_0.fst (TARSKI.pair A9 d9)) L (XTUPLE_0.snd (TARSKI.pair A9 d9))))) = _
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨A9, d9, NextSet A9 L d9, NextDelta A9 L d9 q, hA9ne, hd9, NextSet_nonempty hA9ne,
    NextDelta_isDistanceFunction hL hLS hLB hd9 hq, ⟨q, hq, rfl, rfl⟩, hSn, hSn1'⟩

/-- `LATTICE5:38` — `k ≤ l → (S.k)`1 ⊆ (S.l)`1` for an `ExtensionSeq S`. -/
theorem th38 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S k l : TarskiSet.{u}}
    (hS : isExtensionSeq L A d S)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l) (hkl : k ≤ᵉ l) :
    XTUPLE_0.fst (FUNCT_1.apply S k) ⊆ XTUPLE_0.fst (FUNCT_1.apply S l) := by
  refine NAT_1.sch_NatInd (fun m => k ≤ᵉ m →
    XTUPLE_0.fst (FUNCT_1.apply S k) ⊆ XTUPLE_0.fst (FUNCT_1.apply S m)) ?_ ?_ l hl hkl
  · intro hk0
    have hkeq : k = (∅ : TarskiSet.{u}) := le_antisymm_nat hk zero_isNatural hk0 (NAT_1.th2 hk)
    rw [hkeq]
  · intro m hm ih hkm1
    rcases NAT_1.th8 hk hm hkm1 with hkm | rfl
    · obtain ⟨A9, d9, Aq, dq, _, _, _, _, ⟨q, _, rfl, rfl⟩, hSm, hSm1⟩ := hS.2.2.2 m hm
      have hstep : XTUPLE_0.fst (FUNCT_1.apply S m) ⊆ XTUPLE_0.fst (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) := by
        rw [hSm, hSm1, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]
        exact th24 A9 (card_isOrdinal (def11 A9 L d9).1)
      exact fun x hx => hstep x (ih hkm x hx)
    · exact subset_refl _

/-- `LATTICE5:39` — `k ≤ l → (S.k)`2 ⊆ (S.l)`2` for an `ExtensionSeq S`. -/
theorem th39 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S k l : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hS : isExtensionSeq L A d S)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l) (hkl : k ≤ᵉ l) :
    XTUPLE_0.snd (FUNCT_1.apply S k) ⊆ XTUPLE_0.snd (FUNCT_1.apply S l) := by
  refine NAT_1.sch_NatInd (fun m => k ≤ᵉ m →
    XTUPLE_0.snd (FUNCT_1.apply S k) ⊆ XTUPLE_0.snd (FUNCT_1.apply S m)) ?_ ?_ l hl hkl
  · intro hk0
    have hkeq : k = (∅ : TarskiSet.{u}) := le_antisymm_nat hk zero_isNatural hk0 (NAT_1.th2 hk)
    rw [hkeq]
  · intro m hm ih hkm1
    rcases NAT_1.th8 hk hm hkm1 with hkm | rfl
    · obtain ⟨A9, d9, Aq, dq, _, hd9, _, _, ⟨q, hq, rfl, rfl⟩, hSm, hSm1⟩ := hS.2.2.2 m hm
      have hstep : XTUPLE_0.snd (FUNCT_1.apply S m) ⊆ XTUPLE_0.snd (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) := by
        rw [hSm, hSm1, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
        exact th31 hL hLS hLB hd9.1 hq (card_isOrdinal (def11 A9 L d9).1) (subset_refl _)
      exact fun x hx => hstep x (ih hkm x hx)
    · exact subset_refl _

/-- `LATTICE5:def 21` — `BasicDF(L)`: canonical distance function on `L.carrier` sending
    `(x, x) ↦ Bottom L` and `(x, y) ↦ x ⊔ y` for `x ≠ y`. -/
noncomputable def BasicDF (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} := by
  classical
  exact mkFunc (ZFMISC_1.product L.carrier L.carrier)
    (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then YELLOW_0.Bottom L
              else LATTICE3.posetJoin L (XTUPLE_0.fst p) (XTUPLE_0.snd p))

theorem def21 {L : ORDERS_2.RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L) :
    isDistanceFunction L.carrier L (BasicDF L) ∧
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
        (x ≠ y → biApp (BasicDF L) x y = LATTICE3.posetJoin L x y) ∧
        (x = y → biApp (BasicDF L) x y = YELLOW_0.Bottom L) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hbi : isBiFunction L.carrier L (BasicDF L) := by
    classical
    refine mkFunc_isFunctionOf fun p hp => ?_
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier p).mp hp
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]; exact hbot
    · rw [ite_eq_right hxy]; exact join_mem hLS hx hy
  have happ : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (x ≠ y → biApp (BasicDF L) x y = LATTICE3.posetJoin L x y) ∧
      (x = y → biApp (BasicDF L) x y = YELLOW_0.Bottom L) := by
    classical
    intro x y hx hy
    have hsp := (mkFunc_spec (ZFMISC_1.product L.carrier L.carrier)
      (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then YELLOW_0.Bottom L
                else LATTICE3.posetJoin L (XTUPLE_0.fst p) (XTUPLE_0.snd p))).2.2
      (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩)
    change (x ≠ y → FUNCT_1.apply (BasicDF L) (TARSKI.pair x y) = LATTICE3.posetJoin L x y) ∧
           (x = y → FUNCT_1.apply (BasicDF L) (TARSKI.pair x y) = YELLOW_0.Bottom L)
    unfold BasicDF; rw [hsp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun hne => ite_eq_right hne, fun heq => ite_eq_left heq⟩
  refine ⟨⟨hbi, ?_, ?_, ?_⟩, happ⟩
  · intro x y hx hy
    by_cases hxy : x = y
    · rw [hxy]
    · rw [(happ x y hx hy).1 hxy, (happ y x hy hx).1 (Ne.symm hxy)]
      have jxy := LATTICE3.posetJoin_spec hLS hx hy
      have jyx := LATTICE3.posetJoin_spec hLS hy hx
      exact hL.2.2 _ _ jxy.1 jyx.1 (jxy.2.2.2 _ jyx.1 jyx.2.2.1 jyx.2.1)
        (jyx.2.2.2 _ jxy.1 jxy.2.2.1 jxy.2.1)
  · intro x hx; exact (happ x x hx hx).2 rfl
  · intro x y z hx hy hz
    by_cases hxz : x = z
    · rw [(happ x z hx hz).2 hxz]
      exact YELLOW_0.th44 hLB hL.2.2 (join_mem hLS
        (biApp_mem hbi (fun h => not_mem_empty _ (h ▸ hbot)) hx hy)
        (biApp_mem hbi (fun h => not_mem_empty _ (h ▸ hbot)) hy hz))
    · rw [(happ x z hx hz).1 hxz]
      have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
      have hxy_m := biApp_mem hbi hLne hx hy
      have hyz_m := biApp_mem hbi hLne hy hz
      by_cases hxy : x = y
      · have hyz : y ≠ z := fun h => hxz (hxy.trans h)
        rw [(happ y z hy hz).1 hyz, ← hxy]
        exact le_join_r hL hLS (join_mem hLS hx hz) (biApp_mem hbi hLne hx hx) (join_mem hLS hx hz) (hL.1 _ (join_mem hLS hx hz))
      · by_cases hyz : y = z
        · rw [(happ x y hx hy).1 hxy, hyz]
          exact le_join_l hL hLS (join_mem hLS hx hz) (join_mem hLS hx hz) (biApp_mem hbi hLne hz hz) (hL.1 _ (join_mem hLS hx hz))
        · rw [(happ x y hx hy).1 hxy, (happ y z hy hz).1 hyz]
          exact join_le_of hLS hx hz (join_mem hLS (join_mem hLS hx hy) (join_mem hLS hy hz))
            (le_join_l hL hLS hx (join_mem hLS hx hy) (join_mem hLS hy hz) (LATTICE3.posetJoin_spec hLS hx hy).2.1)
            (le_join_r hL hLS hz (join_mem hLS hx hy) (join_mem hLS hy hz) (LATTICE3.posetJoin_spec hLS hy hz).2.2.1)

/-- `LATTICE5:40` — `BasicDF(L)` is onto `L.carrier`. -/
theorem th40 {L : ORDERS_2.RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L) :
    RELAT_1.rng (BasicDF L) = L.carrier := by
  have ⟨hd, happ⟩ := def21 hL hLS hLB
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have hdom : RELAT_1.dom (BasicDF L) = ZFMISC_1.product L.carrier L.carrier := hd.1.2.1 hLne
  apply eq_of_sub
  · exact functionOf_rng_sub hd.1
  · intro x hx
    by_cases hxb : x = YELLOW_0.Bottom L
    · refine (FUNCT_1.def3 (functionOf_isFunction hd.1).2).mpr
        ⟨TARSKI.pair x x, hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hx⟩, ?_⟩
      exact hxb.trans ((happ x x hx hx).2 rfl).symm
    · refine (FUNCT_1.def3 (functionOf_isFunction hd.1).2).mpr
        ⟨TARSKI.pair x (YELLOW_0.Bottom L), hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hbot⟩, ?_⟩
      show x = biApp (BasicDF L) x (YELLOW_0.Bottom L)
      rw [(happ x (YELLOW_0.Bottom L) hx hbot).1 hxb]
      have hj := LATTICE3.posetJoin_spec hLS hx hbot
      exact hL.2.2 x _ hx hj.1 hj.2.1 (hj.2.2.2 x hx (hL.1 x hx) (YELLOW_0.th44 hLB hL.2.2 hx))

/-- `LATTICE5:lm 4` — `succ ∅ ⊆ DistEsti(d)` for a distance function `d` on non-empty `A`. -/
theorem lm4 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hd : isDistanceFunction A L d) :
    ORDINAL1.succ (∅ : TarskiSet.{u}) ⊆ DistEsti A L d := by
  have hD := card_isOrdinal (def11 A L d).1
  have h0in : (∅ : TarskiSet.{u}) ∈ DistEsti A L d :=
    ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 hD ⟨XBOOLE_1.th2, (th20 hAne hL hLS hLB hd).symm⟩
  exact (ORDINAL1.th21 ORDINAL1.empty_isOrdinal hD).mp h0in

/-- Union of the sets `(S.i)`1` for an `ExtensionSeq S`. -/
noncomputable def unionSets (S : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (mkFunc ORDINAL1.omega (fun i => XTUPLE_0.fst (FUNCT_1.apply S i))))

/-- Union of the distance functions `(S.i)`2` for an `ExtensionSeq S`. -/
noncomputable def unionDists (S : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (mkFunc ORDINAL1.omega (fun i => XTUPLE_0.snd (FUNCT_1.apply S i))))

private theorem mem_unionSets_iff (S x : TarskiSet.{u}) :
    x ∈ unionSets S ↔ ∃ i, ORDINAL1.isNatural i ∧ x ∈ XTUPLE_0.fst (FUNCT_1.apply S i) := by
  unfold unionSets
  have ⟨hfn, hdom, happ⟩ := mkFunc_spec ORDINAL1.omega (fun i => XTUPLE_0.fst (FUNCT_1.apply S i))
  constructor
  · intro hx
    obtain ⟨Y, hxY, hYrng⟩ := mem_union_iff.mp hx
    obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hYrng
    rw [hdom] at hidom
    exact ⟨i, (ORDINAL1.def12 i).mpr hidom, happ i hidom ▸ hxY⟩
  · rintro ⟨i, hi, hxi⟩
    have hidom : i ∈ ORDINAL1.omega := (ORDINAL1.def12 i).mp hi
    refine mem_union_iff.mpr ⟨XTUPLE_0.fst (FUNCT_1.apply S i), hxi, ?_⟩
    rw [← happ i hidom]
    exact (FUNCT_1.def3 hfn.2).mpr ⟨i, hdom.symm ▸ hidom, rfl⟩

private theorem mem_unionDists_iff (S p : TarskiSet.{u}) :
    p ∈ unionDists S ↔ ∃ i, ORDINAL1.isNatural i ∧ p ∈ XTUPLE_0.snd (FUNCT_1.apply S i) := by
  unfold unionDists
  have ⟨hfn, hdom, happ⟩ := mkFunc_spec ORDINAL1.omega (fun i => XTUPLE_0.snd (FUNCT_1.apply S i))
  constructor
  · intro hp
    obtain ⟨Y, hpY, hYrng⟩ := mem_union_iff.mp hp
    obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hYrng
    rw [hdom] at hidom
    exact ⟨i, (ORDINAL1.def12 i).mpr hidom, happ i hidom ▸ hpY⟩
  · rintro ⟨i, hi, hpi⟩
    have hidom : i ∈ ORDINAL1.omega := (ORDINAL1.def12 i).mp hi
    refine mem_union_iff.mpr ⟨XTUPLE_0.snd (FUNCT_1.apply S i), hpi, ?_⟩
    rw [← happ i hidom]
    exact (FUNCT_1.def3 hfn.2).mpr ⟨i, hdom.symm ▸ hidom, rfl⟩

private theorem extSeq_step_dist {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S i : TarskiSet.{u}}
    (hS : isExtensionSeq L A d S) (hi : ORDINAL1.isNatural i) :
    XTUPLE_0.fst (FUNCT_1.apply S i) ≠ (∅ : TarskiSet.{u}) ∧
      isDistanceFunction (XTUPLE_0.fst (FUNCT_1.apply S i)) L (XTUPLE_0.snd (FUNCT_1.apply S i)) := by
  obtain ⟨A9, d9, _, _, hA9ne, hd9, _, _, _, hSi, _⟩ := hS.2.2.2 i hi
  rw [hSi, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hA9ne, hd9⟩

/-- `LATTICE5:41` — For an `ExtensionSeq S`, `unionDists S` is a `distance_function`
    on `unionSets S`, `L`. -/
theorem th41 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hS : isExtensionSeq L A d S) :
    isDistanceFunction (unionSets S) L (unionDists S) := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have hrel : RELAT_1.isRelation (unionDists S) := fun p hp => by
    obtain ⟨i, hi, hpi⟩ := (mem_unionDists_iff S p).mp hp
    exact (functionOf_isFunction (extSeq_step_dist hS hi).2.1).1 p hpi
  have hfnlike : FUNCT_1.isFunctionLike (unionDists S) := by
    intro k v1 v2 h1 h2
    obtain ⟨i, hi, hp1⟩ := (mem_unionDists_iff S _).mp h1
    obtain ⟨j, hj, hp2⟩ := (mem_unionDists_iff S _).mp h2
    rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
    · have hp1' := th39 hL hLS hLB hS hi hj hij _ hp1
      exact (functionOf_isFunction (extSeq_step_dist hS hj).2.1).2 k v1 v2 hp1' hp2
    · have hp2' := th39 hL hLS hLB hS hj hi hji _ hp2
      exact (functionOf_isFunction (extSeq_step_dist hS hi).2.1).2 k v1 v2 hp1 hp2'
  have hsub_prod : unionDists S ⊆
      ZFMISC_1.product (ZFMISC_1.product (unionSets S) (unionSets S)) L.carrier := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := (mem_unionDists_iff S p).mp hp
    have hpP := (extSeq_step_dist hS hi).2.1.1.2 p hpi
    obtain ⟨k, v, hk, hv, rfl⟩ := (ZFMISC_1.def2 _ L.carrier p).mp hpP
    obtain ⟨u, w, hu, hw, rfl⟩ := (ZFMISC_1.def2 _ _ k).mp hk
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr
      ⟨(mem_unionSets_iff S u).mpr ⟨i, hi, hu⟩, (mem_unionSets_iff S w).mpr ⟨i, hi, hw⟩⟩, hv⟩
  have hdom : RELAT_1.dom (unionDists S) = ZFMISC_1.product (unionSets S) (unionSets S) := by
    apply eq_of_sub
    · intro k hk
      obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ k).mp hk
      exact (ZFMISC_1.th87.mp (hsub_prod _ hv)).1
    · intro k hk
      obtain ⟨u, w, hu, hw, rfl⟩ := (ZFMISC_1.def2 _ _ k).mp hk
      obtain ⟨i, hi, hui⟩ := (mem_unionSets_iff S u).mp hu
      obtain ⟨j, hj, hwj⟩ := (mem_unionSets_iff S w).mp hw
      rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
      · have huj := th38 hS hi hj hij u hui
        have hdk : TARSKI.pair u w ∈ RELAT_1.dom (XTUPLE_0.snd (FUNCT_1.apply S j)) := by
          rw [(extSeq_step_dist hS hj).2.1.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨huj, hwj⟩
        obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ _).mp hdk
        exact (RELAT_1.dom_iff _ _).mpr ⟨v, (mem_unionDists_iff S _).mpr ⟨j, hj, hv⟩⟩
      · have hwi := th38 hS hj hi hji w hwj
        have hdk : TARSKI.pair u w ∈ RELAT_1.dom (XTUPLE_0.snd (FUNCT_1.apply S i)) := by
          rw [(extSeq_step_dist hS hi).2.1.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨hui, hwi⟩
        obtain ⟨v, hv⟩ := (RELAT_1.dom_iff _ _).mp hdk
        exact (RELAT_1.dom_iff _ _).mpr ⟨v, (mem_unionDists_iff S _).mpr ⟨i, hi, hv⟩⟩
  have hbi : isBiFunction (unionSets S) L (unionDists S) :=
    ⟨⟨⟨hrel, hfnlike⟩, hsub_prod⟩, fun _ => hdom, fun h => absurd h hLne⟩
  have hagree : ∀ i x y, ORDINAL1.isNatural i →
      x ∈ XTUPLE_0.fst (FUNCT_1.apply S i) → y ∈ XTUPLE_0.fst (FUNCT_1.apply S i) →
      biApp (XTUPLE_0.snd (FUNCT_1.apply S i)) x y = biApp (unionDists S) x y := fun i x y hi hx hy => by
    have hdi := (extSeq_step_dist hS hi).2.1
    have hpdom : TARSKI.pair x y ∈ RELAT_1.dom (XTUPLE_0.snd (FUNCT_1.apply S i)) := by
      rw [hdi.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    exact mem_eq_of_sub (functionOf_isFunction hdi) ⟨hrel, hfnlike⟩
      (fun p hp => (mem_unionDists_iff S p).mpr ⟨i, hi, hp⟩) hpdom
  refine ⟨hbi, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨i, hi, hxi⟩ := (mem_unionSets_iff S x).mp hx
    obtain ⟨j, hj, hyj⟩ := (mem_unionSets_iff S y).mp hy
    rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
    · have hxj := th38 hS hi hj hij x hxi
      rw [← hagree j x y hj hxj hyj, ← hagree j y x hj hyj hxj]
      exact (extSeq_step_dist hS hj).2.2.1 x y hxj hyj
    · have hyi := th38 hS hj hi hji y hyj
      rw [← hagree i x y hi hxi hyi, ← hagree i y x hi hyi hxi]
      exact (extSeq_step_dist hS hi).2.2.1 x y hxi hyi
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := (mem_unionSets_iff S x).mp hx
    rw [← hagree i x x hi hxi hxi]
    exact (extSeq_step_dist hS hi).2.2.2.1 x hxi
  · intro x y z hx hy hz
    obtain ⟨i, hi, hxi⟩ := (mem_unionSets_iff S x).mp hx
    obtain ⟨j, hj, hyj⟩ := (mem_unionSets_iff S y).mp hy
    obtain ⟨k, hk, hzk⟩ := (mem_unionSets_iff S z).mp hz
    have hmax12 : ∃ m, ORDINAL1.isNatural m ∧ i ≤ᵉ m ∧ j ≤ᵉ m := by
      rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
      · exact ⟨j, hj, hij, le_refl_nat hj⟩
      · exact ⟨i, hi, le_refl_nat hi, hji⟩
    obtain ⟨m, hm, him, hjm⟩ := hmax12
    have hmax : ∃ n, ORDINAL1.isNatural n ∧ i ≤ᵉ n ∧ j ≤ᵉ n ∧ k ≤ᵉ n := by
      rcases XXREAL_0.le_connected (nat_isExtReal hm) (nat_isExtReal hk) with hmk | hkm
      · exact ⟨k, hk, le_trans_nat hi hm hk him hmk, le_trans_nat hj hm hk hjm hmk, le_refl_nat hk⟩
      · exact ⟨m, hm, him, hjm, hkm⟩
    obtain ⟨n, hn, hin, hjn, hkn⟩ := hmax
    have hxn := th38 hS hi hn hin x hxi
    have hyn := th38 hS hj hn hjn y hyj
    have hzn := th38 hS hk hn hkn z hzk
    rw [← hagree n x z hn hxn hzn, ← hagree n x y hn hxn hyn, ← hagree n y z hn hyn hzn]
    exact (extSeq_step_dist hS hn).2.2.2.2 x y z hxn hyn hzn

/-- `LATTICE5:42` — In the limit `(FS, FD)` of an `ExtensionSeq S`, every `FD.(x, y) ≤ a ⊔ b`
    has 3 intermediate points `z1, z2, z3 ∈ FS` with `FD(x, z1) = a`, `FD(z2, z3) = a`,
    `FD(z1, z2) = b`, `FD(z3, y) = b`. -/
theorem th42 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S x y a b : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hS : isExtensionSeq L A d S)
    (hx : x ∈ unionSets S) (hy : y ∈ unionSets S) (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hle : ORDERS_2.le L (biApp (unionDists S) x y) (LATTICE3.posetJoin L a b)) :
    ∃ z1 z2 z3, z1 ∈ unionSets S ∧ z2 ∈ unionSets S ∧ z3 ∈ unionSets S ∧
      biApp (unionDists S) x z1 = a ∧ biApp (unionDists S) z2 z3 = a ∧
      biApp (unionDists S) z1 z2 = b ∧ biApp (unionDists S) z3 y = b := by
  have hFD := th41 hL hLS hLB hS
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ bottom_mem hL hLB)
  obtain ⟨i, hi, hxi⟩ := (mem_unionSets_iff S x).mp hx
  obtain ⟨j, hj, hyj⟩ := (mem_unionSets_iff S y).mp hy
  have ⟨n, hn, hxn, hyn⟩ : ∃ n, ORDINAL1.isNatural n ∧
      x ∈ XTUPLE_0.fst (FUNCT_1.apply S n) ∧ y ∈ XTUPLE_0.fst (FUNCT_1.apply S n) := by
    rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
    · exact ⟨j, hj, th38 hS hi hj hij x hxi, hyj⟩
    · exact ⟨i, hi, hxi, th38 hS hj hi hji y hyj⟩
  obtain ⟨A9, d9, Aq, dq, _, hd9, _, hdq, hext, hSn, hSn1⟩ := hS.2.2.2 n hn
  have hx9 : x ∈ A9 := by rw [hSn, XTUPLE_0.fst_pair] at hxn; exact hxn
  have hy9 : y ∈ A9 := by rw [hSn, XTUPLE_0.fst_pair] at hyn; exact hyn
  have hagree : ∀ m u w, ORDINAL1.isNatural m →
      u ∈ XTUPLE_0.fst (FUNCT_1.apply S m) → w ∈ XTUPLE_0.fst (FUNCT_1.apply S m) →
      biApp (XTUPLE_0.snd (FUNCT_1.apply S m)) u w = biApp (unionDists S) u w := fun m u w hm hu hw => by
    have hdm := (extSeq_step_dist hS hm).2.1
    have hpdom : TARSKI.pair u w ∈ RELAT_1.dom (XTUPLE_0.snd (FUNCT_1.apply S m)) := by
      rw [hdm.2.1 hLne]; exact ZFMISC_1.th87.mpr ⟨hu, hw⟩
    exact mem_eq_of_sub (functionOf_isFunction hdm) (functionOf_isFunction hFD.1)
      (fun p hp => (mem_unionDists_iff S p).mpr ⟨m, hm, hp⟩) hpdom
  have hle9 : ORDERS_2.le L (biApp d9 x y) (LATTICE3.posetJoin L a b) := by
    have heq := hagree n x y hn hxn hyn
    rw [hSn, XTUPLE_0.snd_pair] at heq
    rw [heq]; exact hle
  obtain ⟨z1, z2, z3, hz1, hz2, hz3, h1, h2, h3, h4⟩ :=
    th37 hL hLS hLB hd9 hext hx9 hy9 ha hb hle9
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hsubA : A9 ⊆ Aq := by
    obtain ⟨q, _, rfl, _⟩ := hext
    exact th24 A9 (card_isOrdinal (def11 A9 L d9).1)
  have hmem1 : ∀ w, w ∈ Aq → w ∈ XTUPLE_0.fst (FUNCT_1.apply S (n +ᶜ FUNCT_3.one)) := fun w hw => by
    rw [hSn1, XTUPLE_0.fst_pair]; exact hw
  have hval1 : ∀ u w, u ∈ Aq → w ∈ Aq → biApp (unionDists S) u w = biApp dq u w := fun u w hu hw => by
    have heq := hagree (n +ᶜ FUNCT_3.one) u w hn1 (hmem1 u hu) (hmem1 w hw)
    rw [hSn1, XTUPLE_0.snd_pair] at heq
    exact heq.symm
  exact ⟨z1, z2, z3,
    (mem_unionSets_iff S z1).mpr ⟨n +ᶜ FUNCT_3.one, hn1, hmem1 z1 hz1⟩,
    (mem_unionSets_iff S z2).mpr ⟨n +ᶜ FUNCT_3.one, hn1, hmem1 z2 hz2⟩,
    (mem_unionSets_iff S z3).mpr ⟨n +ᶜ FUNCT_3.one, hn1, hmem1 z3 hz3⟩,
    (hval1 x z1 (hsubA x hx9) hz1).trans h1,
    (hval1 z2 z3 hz2 hz3).trans h2,
    (hval1 z1 z2 hz1 hz2).trans h3,
    (hval1 z3 y hz3 (hsubA y hy9)).trans h4⟩

/-- Helper: `alpha (unionSets S) L (unionDists S)` is a lattice homomorphism `L → EqRelLATT (unionSets S)`. -/
theorem alpha_limit_isHomomorphism {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLI : LATTICE3.withInfima L) (hLS : LATTICE3.withSuprema L)
    (hLB : YELLOW_0.isLowerBounded L) (hS : isExtensionSeq L A d S) :
    isHomomorphism L (EqRelLATT (unionSets S)) (alpha (unionSets S) L (unionDists S)) := by
  let FS := unionSets S
  let FD := unionDists S
  let f := alpha FS L FD
  have hFD := th41 hL hLS hLB hS
  have ⟨hfn, hspec⟩ := def8 hL hLS hLB hFD
  have hdom : RELAT_1.dom f = L.carrier := hfn.2.1 (EqRelLATT_nonempty FS)
  have hafn := functionOf_isFunction hfn
  refine ⟨hfn, th14 hL hLI hLS hLB hFD, ?_⟩
  intro a b ha hb hex
  have himg : RELAT_1.image f (TARSKI.upair a b) =
      TARSKI.upair (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
    apply eq_of_sub
    · intro z hz
      obtain ⟨w, hwf, hw⟩ := (RELAT_1.def13 _ _ z).mp hz
      rcases (TARSKI.def2 a b w).mp hw with rfl | rfl
      · exact (TARSKI.def2 _ _ _).mpr (Or.inl ((FUNCT_1.th1 hafn.2).mp hwf).2)
      · exact (TARSKI.def2 _ _ _).mpr (Or.inr ((FUNCT_1.th1 hafn.2).mp hwf).2)
    · intro z hz
      rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
      · exact (RELAT_1.def13 _ _ _).mpr ⟨a, FUNCT_1.def2.1 (hdom.symm ▸ ha),
          (TARSKI.def2 a b a).mpr (Or.inl rfl)⟩
      · exact (RELAT_1.def13 _ _ _).mpr ⟨b, FUNCT_1.def2.1 (hdom.symm ▸ hb),
          (TARSKI.def2 a b b).mpr (Or.inr rfl)⟩
  rw [himg]
  have hfa := (th4 FS _).mpr (hspec a ha).1
  have hfb := (th4 FS _).mpr (hspec b hb).1
  have hjE := LATTICE3.posetJoin_spec (EqRelLATT_withSuprema FS) hfa hfb
  have hEP := EqRelLATT_isPoset FS
  have hexE : YELLOW_0.exSupOf (TARSKI.upair (FUNCT_1.apply f a) (FUNCT_1.apply f b)) (EqRelLATT FS) :=
    ⟨LATTICE3.posetJoin (EqRelLATT FS) (FUNCT_1.apply f a) (FUNCT_1.apply f b), hjE.1,
      fun q _ hqab => ((TARSKI.def2 _ _ q).mp hqab).elim (· ▸ hjE.2.1) (· ▸ hjE.2.2.1),
      fun c hc hge => hjE.2.2.2 c hc (hge _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
        (hge _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))),
      fun q hq hqge hqmin => hEP.2.2 q _ hq hjE.1
        (hqmin _ hjE.1 fun r _ hrab => ((TARSKI.def2 _ _ r).mp hrab).elim (· ▸ hjE.2.1) (· ▸ hjE.2.2.1))
        (hjE.2.2.2 q hq (hqge _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
          (hqge _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))⟩
  refine ⟨hexE, ?_⟩
  have hsupE : YELLOW_0.sup (TARSKI.upair (FUNCT_1.apply f a) (FUNCT_1.apply f b)) (EqRelLATT FS) =
      EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
    rw [← th10 hfa hfb]
    exact ((YELLOW_0.def9 hexE).2.2.2 _ hjE.1
      (fun q _ hqab => ((TARSKI.def2 _ _ q).mp hqab).elim (· ▸ hjE.2.1) (· ▸ hjE.2.2.1))
      (fun c hc hge => hjE.2.2.2 c hc (hge _ hfa ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
        (hge _ hfb ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))).symm
  have hjL := LATTICE3.posetJoin_spec hLS ha hb
  have hsupL : YELLOW_0.sup (TARSKI.upair a b) L = LATTICE3.posetJoin L a b :=
    ((YELLOW_0.def9 hex).2.2.2 _ hjL.1
      (fun q _ hqab => ((TARSKI.def2 a b q).mp hqab).elim (· ▸ hjL.2.1) (· ▸ hjL.2.2.1))
      (fun c hc hge => hjL.2.2.2 c hc (hge a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
        (hge b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl))))).symm
  rw [hsupE, hsupL]
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ bottom_mem hL hLB)
  apply eq_of_sub
  · -- eqJoin FS (f.a) (f.b) ⊆ f.(a ⊔ b)
    have hfab := (th4 FS _).mpr (hspec _ hjL.1).1
    have hle_a : ORDERS_2.le (EqRelLATT FS) (FUNCT_1.apply f a) (FUNCT_1.apply f (LATTICE3.posetJoin L a b)) :=
      (th6 hfa hfab).mpr fun p hp => by
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 FS FS p).mp ((hspec a ha).1.1 p hp)
        exact ((hspec _ hjL.1).2 x y hx hy).mpr
          (hL.2.1 _ a _ (biApp_mem hFD.1 hLne hx hy) ha hjL.1 (((hspec a ha).2 x y hx hy).mp hp) hjL.2.1)
    have hle_b : ORDERS_2.le (EqRelLATT FS) (FUNCT_1.apply f b) (FUNCT_1.apply f (LATTICE3.posetJoin L a b)) :=
      (th6 hfb hfab).mpr fun p hp => by
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 FS FS p).mp ((hspec b hb).1.1 p hp)
        exact ((hspec _ hjL.1).2 x y hx hy).mpr
          (hL.2.1 _ b _ (biApp_mem hFD.1 hLne hx hy) hb hjL.1 (((hspec b hb).2 x y hx hy).mp hp) hjL.2.2.1)
    have hle_j := hjE.2.2.2 _ hfab hle_a hle_b
    rw [th10 hfa hfb] at hle_j
    exact (th6 (th10 hfa hfb ▸ hjE.1) hfab).mp hle_j
  · -- f.(a ⊔ b) ⊆ eqJoin FS (f.a) (f.b)
    intro p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 FS FS p).mp ((hspec _ hjL.1).1.1 p hp)
    have hle_xy : ORDERS_2.le L (biApp FD x y) (LATTICE3.posetJoin L a b) :=
      ((hspec _ hjL.1).2 x y hx hy).mp hp
    obtain ⟨z1, z2, z3, hz1, hz2, hz3, h1, h2, h3, h4⟩ := th42 hL hLS hLB hS hx hy ha hb hle_xy
    have hJeq : EQREL_1.isEquivalenceRelation FS (EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b)) :=
      (th4 FS _).mp (th10 hfa hfb ▸ hjE.1)
    have hfeq : RELAT_1.field (EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b)) = FS :=
      EQREL_1.field_eq_of_total hJeq.1 hJeq.2.1
    have hsub_a : FUNCT_1.apply f a ⊆ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      (th6 hfa (th10 hfa hfb ▸ hjE.1)).mp (th10 hfa hfb ▸ hjE.2.1)
    have hsub_b : FUNCT_1.apply f b ⊆ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      (th6 hfb (th10 hfa hfb ▸ hjE.1)).mp (th10 hfa hfb ▸ hjE.2.2.1)
    have hx1 : TARSKI.pair x z1 ∈ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      hsub_a _ (((hspec a ha).2 x z1 hx hz1).mpr (h1.symm ▸ hL.1 a ha))
    have h12 : TARSKI.pair z1 z2 ∈ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      hsub_b _ (((hspec b hb).2 z1 z2 hz1 hz2).mpr (h3.symm ▸ hL.1 b hb))
    have h23 : TARSKI.pair z2 z3 ∈ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      hsub_a _ (((hspec a ha).2 z2 z3 hz2 hz3).mpr (h2.symm ▸ hL.1 a ha))
    have h3y : TARSKI.pair z3 y ∈ EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) :=
      hsub_b _ (((hspec b hb).2 z3 y hz3 hy).mpr (h4.symm ▸ hL.1 b hb))
    have hx2 := hJeq.2.2.2 x z1 z2 (hfeq.symm ▸ hx) (hfeq.symm ▸ hz1) (hfeq.symm ▸ hz2) hx1 h12
    have hx3 := hJeq.2.2.2 x z2 z3 (hfeq.symm ▸ hx) (hfeq.symm ▸ hz2) (hfeq.symm ▸ hz3) hx2 h23
    exact hJeq.2.2.2 x z3 y (hfeq.symm ▸ hx) (hfeq.symm ▸ hz3) (hfeq.symm ▸ hy) hx3 h3y

/-- Natural-number arithmetic helpers for `3 + 2 = 5` in `th43` and `th44`. -/
private theorem three_isNatural : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural two_isNatural

private theorem four_isNatural : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural three_isNatural

private theorem five_isNatural : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural four_isNatural

private theorem num3_eq : (CARD_1.num3 : TarskiSet.{u}) = CARD_1.num2 +ᶜ FUNCT_3.one :=
  NAT_1.th38 two_isNatural

private theorem num4_eq : (CARD_1.num4 : TarskiSet.{u}) = CARD_1.num3 +ᶜ FUNCT_3.one :=
  NAT_1.th38 three_isNatural

private theorem num5_eq : (CARD_1.num5 : TarskiSet.{u}) = CARD_1.num4 +ᶜ FUNCT_3.one :=
  NAT_1.th38 four_isNatural

private theorem three_add_two : (CARD_1.num3 : TarskiSet.{u}) +ᶜ CARD_1.num2 = CARD_1.num5 := by
  rw [num2_eq, XCMPLX_1.th1 (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp three_isNatural))
    (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural))
    (NUMBERS.th20 _ ((ORDINAL1.def12 _).mp one_isNatural)),
    ← num4_eq, ← num5_eq]

/-- `LATTICE5:lm 2` — If `1 ≤ j < 5`, then `j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4`. -/
theorem lm2 {j : TarskiSet.{u}} (hj : ORDINAL1.isNatural j)
    (h1 : FUNCT_3.one ≤ᵉ j) (h5 : j <ᵉ CARD_1.num5) :
    j = FUNCT_3.one ∨ j = CARD_1.num2 ∨ j = CARD_1.num3 ∨ j = CARD_1.num4 := by
  have hle4 : j ≤ᵉ CARD_1.num4 := (NAT_1.th13 hj four_isNatural).mp (num5_eq ▸ h5)
  rcases NAT_1.th8 hj three_isNatural (num4_eq ▸ hle4) with hle3 | rfl
  · rcases NAT_1.th8 hj two_isNatural (num3_eq ▸ hle3) with hle2 | rfl
    · rcases NAT_1.th8 hj one_isNatural (num2_eq ▸ hle2) with hle1 | rfl
      · exact Or.inl (le_antisymm_nat hj one_isNatural hle1 h1)
      · exact Or.inr (Or.inl num2_eq.symm)
    · exact Or.inr (Or.inr (Or.inl num3_eq.symm))
  · exact Or.inr (Or.inr (Or.inr num4_eq.symm))

/-- `LATTICE5:lm 3` — If `m ∈ Seg 5`, then `m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5`. -/
theorem lm3 {m : TarskiSet.{u}} (hm : m ∈ FINSEQ_1.Seg CARD_1.num5) :
    m = FUNCT_3.one ∨ m = CARD_1.num2 ∨ m = CARD_1.num3 ∨ m = CARD_1.num4 ∨ m = CARD_1.num5 := by
  have ⟨hmw, h1, hle5⟩ := (FINSEQ_1.def1 CARD_1.num5 m).mp hm
  have hmn : ORDINAL1.isNatural m := (ORDINAL1.def12 m).mpr hmw
  by_cases h5 : m = CARD_1.num5
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · rcases lm2 hmn h1 ⟨hle5, h5⟩ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- `LATTICE5:43` — For `f = alpha FD` on the limit of an `ExtensionSeq S`, any
    `[x, y] ∈ e1 ⊔ e2` with `e1, e2 ∈ Image f` is joined by a `FinSequence` of length `3 + 2`. -/
theorem th43 {A : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {d S e1 e2 x y : TarskiSet.{u}}
    (hL : ORDERS_2.isPoset L) (hLS : LATTICE3.withSuprema L) (hLB : YELLOW_0.isLowerBounded L)
    (hS : isExtensionSeq L A d S)
    (he1 : e1 ∈ (YELLOW_2.Image (EqRelLATT (unionSets S)) (alpha (unionSets S) L (unionDists S))).carrier)
    (he2 : e2 ∈ (YELLOW_2.Image (EqRelLATT (unionSets S)) (alpha (unionSets S) L (unionDists S))).carrier)
    (hxy : TARSKI.pair x y ∈ EQREL_1.eqJoin (unionSets S) e1 e2) :
    ∃ F, FINSEQ_1.isFinSequenceOf (unionSets S) F ∧ F ≠ (∅ : TarskiSet.{u}) ∧
      FINSEQ_1.len F = CARD_1.num3 +ᶜ CARD_1.num2 ∧ are_joint_by x y F e1 e2 := by
  classical
  let FS := unionSets S
  let FD := unionDists S
  let f := alpha FS L FD
  have hFD := th41 hL hLS hLB hS
  have ⟨hfn, hspec⟩ := def8 hL hLS hLB hFD
  have hafn := functionOf_isFunction hfn
  obtain ⟨a, hadom, rfl⟩ := (FUNCT_1.def3 hafn.2).mp he1
  obtain ⟨b, hbdom, rfl⟩ := (FUNCT_1.def3 hafn.2).mp he2
  have ha : a ∈ L.carrier := functionOf_dom_sub hfn a hadom
  have hb : b ∈ L.carrier := functionOf_dom_sub hfn b hbdom
  have hfa := (th4 FS _).mpr (hspec a ha).1
  have hfb := (th4 FS _).mpr (hspec b hb).1
  have hjL := LATTICE3.posetJoin_spec hLS ha hb
  have hfab := (th4 FS _).mpr (hspec _ hjL.1).1
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ bottom_mem hL hLB)
  -- eqJoin FS (f.a) (f.b) ⊆ f.(a ⊔ b)
  have hsub_j : EQREL_1.eqJoin FS (FUNCT_1.apply f a) (FUNCT_1.apply f b) ⊆
      FUNCT_1.apply f (LATTICE3.posetJoin L a b) := by
    have hjE := LATTICE3.posetJoin_spec (EqRelLATT_withSuprema FS) hfa hfb
    have hle_a : ORDERS_2.le (EqRelLATT FS) (FUNCT_1.apply f a) (FUNCT_1.apply f (LATTICE3.posetJoin L a b)) :=
      (th6 hfa hfab).mpr fun p hp => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 FS FS p).mp ((hspec a ha).1.1 p hp)
        exact ((hspec _ hjL.1).2 u v hu hv).mpr
          (hL.2.1 _ a _ (biApp_mem hFD.1 hLne hu hv) ha hjL.1 (((hspec a ha).2 u v hu hv).mp hp) hjL.2.1)
    have hle_b : ORDERS_2.le (EqRelLATT FS) (FUNCT_1.apply f b) (FUNCT_1.apply f (LATTICE3.posetJoin L a b)) :=
      (th6 hfb hfab).mpr fun p hp => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 FS FS p).mp ((hspec b hb).1.1 p hp)
        exact ((hspec _ hjL.1).2 u v hu hv).mpr
          (hL.2.1 _ b _ (biApp_mem hFD.1 hLne hu hv) hb hjL.1 (((hspec b hb).2 u v hu hv).mp hp) hjL.2.2.1)
    have hle_j := hjE.2.2.2 _ hfab hle_a hle_b
    rw [th10 hfa hfb] at hle_j
    exact (th6 (th10 hfa hfb ▸ hjE.1) hfab).mp hle_j
  have hxy_ab : TARSKI.pair x y ∈ FUNCT_1.apply f (LATTICE3.posetJoin L a b) := hsub_j _ hxy
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp ((hspec _ hjL.1).1.1 _ hxy_ab)
  have hle_xy : ORDERS_2.le L (biApp FD x y) (LATTICE3.posetJoin L a b) :=
    ((hspec _ hjL.1).2 x y hx hy).mp hxy_ab
  obtain ⟨z1, z2, z3, hz1, hz2, hz3, h1, h2, h3, h4⟩ := th42 hL hLS hLB hS hx hy ha hb hle_xy
  let val : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    if k = FUNCT_3.one then x
    else if k = CARD_1.num2 then z1
    else if k = CARD_1.num3 then z2
    else if k = CARD_1.num4 then z3
    else y
  let F := mkFunc (FINSEQ_1.Seg CARD_1.num5) val
  have ⟨hFfn, hFdom, hFapp⟩ := mkFunc_spec (FINSEQ_1.Seg CARD_1.num5) val
  have h1lt2 : FUNCT_3.one <ᵉ CARD_1.num2 := num2_eq.symm ▸ lt_add_one one_isNatural
  have h2lt3 : CARD_1.num2 <ᵉ CARD_1.num3 := num3_eq.symm ▸ lt_add_one two_isNatural
  have h3lt4 : CARD_1.num3 <ᵉ CARD_1.num4 := num4_eq.symm ▸ lt_add_one three_isNatural
  have h4lt5 : CARD_1.num4 <ᵉ CARD_1.num5 := num5_eq.symm ▸ lt_add_one four_isNatural
  have h1le5 : FUNCT_3.one ≤ᵉ CARD_1.num5 :=
    le_trans_nat one_isNatural two_isNatural five_isNatural h1lt2.1
      (le_trans_nat two_isNatural three_isNatural five_isNatural h2lt3.1
        (le_trans_nat three_isNatural four_isNatural five_isNatural h3lt4.1 h4lt5.1))
  have h1ne2 : FUNCT_3.one ≠ CARD_1.num2 := h1lt2.2
  have h1ne3 : FUNCT_3.one ≠ CARD_1.num3 :=
    (le_lt_trans_nat one_isNatural two_isNatural three_isNatural h1lt2.1 h2lt3).2
  have h1ne4 : FUNCT_3.one ≠ CARD_1.num4 :=
    (le_lt_trans_nat one_isNatural three_isNatural four_isNatural
      (le_trans_nat one_isNatural two_isNatural three_isNatural h1lt2.1 h2lt3.1) h3lt4).2
  have h1ne5 : FUNCT_3.one ≠ CARD_1.num5 :=
    (le_lt_trans_nat one_isNatural four_isNatural five_isNatural
      (le_trans_nat one_isNatural three_isNatural four_isNatural
        (le_trans_nat one_isNatural two_isNatural three_isNatural h1lt2.1 h2lt3.1) h3lt4.1) h4lt5).2
  have h2ne3 : CARD_1.num2 ≠ CARD_1.num3 := h2lt3.2
  have h2ne4 : CARD_1.num2 ≠ CARD_1.num4 :=
    (le_lt_trans_nat two_isNatural three_isNatural four_isNatural h2lt3.1 h3lt4).2
  have h2ne5 : CARD_1.num2 ≠ CARD_1.num5 :=
    (le_lt_trans_nat two_isNatural four_isNatural five_isNatural
      (le_trans_nat two_isNatural three_isNatural four_isNatural h2lt3.1 h3lt4.1) h4lt5).2
  have h3ne4 : CARD_1.num3 ≠ CARD_1.num4 := h3lt4.2
  have h3ne5 : CARD_1.num3 ≠ CARD_1.num5 :=
    (le_lt_trans_nat three_isNatural four_isNatural five_isNatural h3lt4.1 h4lt5).2
  have h4ne5 : CARD_1.num4 ≠ CARD_1.num5 := h4lt5.2
  have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg CARD_1.num5 :=
    (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, h1le5⟩
  have h2seg : CARD_1.num2 ∈ FINSEQ_1.Seg CARD_1.num5 :=
    (FINSEQ_1.th1 two_isNatural).mpr ⟨h1lt2.1, le_trans_nat two_isNatural four_isNatural five_isNatural
      (le_trans_nat two_isNatural three_isNatural four_isNatural h2lt3.1 h3lt4.1) h4lt5.1⟩
  have h3seg : CARD_1.num3 ∈ FINSEQ_1.Seg CARD_1.num5 :=
    (FINSEQ_1.th1 three_isNatural).mpr ⟨le_trans_nat one_isNatural two_isNatural three_isNatural h1lt2.1 h2lt3.1,
      le_trans_nat three_isNatural four_isNatural five_isNatural h3lt4.1 h4lt5.1⟩
  have h4seg : CARD_1.num4 ∈ FINSEQ_1.Seg CARD_1.num5 :=
    (FINSEQ_1.th1 four_isNatural).mpr ⟨le_trans_nat one_isNatural three_isNatural four_isNatural
      (le_trans_nat one_isNatural two_isNatural three_isNatural h1lt2.1 h2lt3.1) h3lt4.1, h4lt5.1⟩
  have h5seg : CARD_1.num5 ∈ FINSEQ_1.Seg CARD_1.num5 :=
    (FINSEQ_1.th1 five_isNatural).mpr ⟨h1le5, le_refl_nat five_isNatural⟩
  have hF1 : FUNCT_1.apply F FUNCT_3.one = x := by rw [hFapp _ h1seg]; simp [val]
  have hF2 : FUNCT_1.apply F CARD_1.num2 = z1 := by rw [hFapp _ h2seg]; simp [val, h1ne2.symm]
  have hF3 : FUNCT_1.apply F CARD_1.num3 = z2 := by rw [hFapp _ h3seg]; simp [val, h1ne3.symm, h2ne3.symm]
  have hF4 : FUNCT_1.apply F CARD_1.num4 = z3 := by rw [hFapp _ h4seg]; simp [val, h1ne4.symm, h2ne4.symm, h3ne4.symm]
  have hF5 : FUNCT_1.apply F CARD_1.num5 = y := by rw [hFapp _ h5seg]; simp [val, h1ne5.symm, h2ne5.symm, h3ne5.symm, h4ne5.symm]
  have hFX : FINSEQ_1.isFinSequenceOf FS F := by
    refine ⟨⟨hFfn, ⟨CARD_1.num5, five_isNatural, hFdom⟩⟩, ?_⟩
    intro z hz
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hFfn.2).mp hz
    rw [hFdom] at hk
    rcases lm3 hk with rfl | rfl | rfl | rfl | rfl
    · rw [hF1]; exact hx
    · rw [hF2]; exact hz1
    · rw [hF3]; exact hz2
    · rw [hF4]; exact hz3
    · rw [hF5]; exact hy
  have hFne : F ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have h1d : FUNCT_3.one ∈ RELAT_1.dom F := hFdom.symm ▸ h1seg
    rw [h0, RELAT_1.th38.1] at h1d
    exact not_mem_empty _ h1d
  have hlenF : FINSEQ_1.len F = CARD_1.num5 := FINSEQ_1.len_eq_of_dom hFX.1 five_isNatural hFdom
  refine ⟨F, hFX, hFne, hlenF.trans three_add_two.symm, hF1, hlenF ▸ hF5, ?_⟩
  intro i hi h1i hilt
  rw [hlenF] at hilt
  rcases lm2 hi h1i hilt with rfl | rfl | rfl | rfl
  · rw [← num2_eq, hF1, hF2]
    exact ⟨fun _ => ((hspec a ha).2 x z1 hx hz1).mpr (h1.symm ▸ hL.1 a ha),
           fun hev => absurd hev ABIAN.one_isOdd⟩
  · rw [← num3_eq, hF2, hF3]
    have h2ev : ABIAN.isEven (CARD_1.num2 : TarskiSet.{u}) := by
      rw [num2_eq]
      exact ABIAN.odd_add_one_isEven (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp one_isNatural)) ABIAN.one_isOdd
    exact ⟨fun hodd => absurd h2ev hodd,
           fun _ => ((hspec b hb).2 z1 z2 hz1 hz2).mpr (h3.symm ▸ hL.1 b hb)⟩
  · rw [← num4_eq, hF3, hF4]
    have h2ev : ABIAN.isEven (CARD_1.num2 : TarskiSet.{u}) := by
      rw [num2_eq]
      exact ABIAN.odd_add_one_isEven (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp one_isNatural)) ABIAN.one_isOdd
    have h3odd : ABIAN.isOdd (CARD_1.num3 : TarskiSet.{u}) := by
      rw [num3_eq]
      exact ABIAN.even_add_one_isOdd (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp two_isNatural)) h2ev
    exact ⟨fun _ => ((hspec a ha).2 z2 z3 hz2 hz3).mpr (h2.symm ▸ hL.1 a ha),
           fun hev => absurd hev h3odd⟩
  · rw [← num5_eq, hF4, hF5]
    have h2ev : ABIAN.isEven (CARD_1.num2 : TarskiSet.{u}) := by
      rw [num2_eq]
      exact ABIAN.odd_add_one_isEven (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp one_isNatural)) ABIAN.one_isOdd
    have h3odd : ABIAN.isOdd (CARD_1.num3 : TarskiSet.{u}) := by
      rw [num3_eq]
      exact ABIAN.even_add_one_isOdd (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp two_isNatural)) h2ev
    have h4ev : ABIAN.isEven (CARD_1.num4 : TarskiSet.{u}) := by
      rw [num4_eq]
      exact ABIAN.odd_add_one_isEven (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp three_isNatural)) h3odd
    exact ⟨fun hodd => absurd h4ev hodd,
           fun _ => ((hspec b hb).2 z3 y hz3 hy).mpr (h4.symm ▸ hL.1 b hb)⟩

/-- `LATTICE5:44` (Jónsson's Theorem, unlabeled theorem at L5249) — Every lower-bounded lattice
    `L` admits a one-to-one lattice homomorphism `f : L → EqRelLATT A` for a non-empty set `A`
    such that `type_of (Image f) ≤ 3`. -/
theorem th44 {L : ORDERS_2.RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hLI : LATTICE3.withInfima L) (hLS : LATTICE3.withSuprema L)
    (hLB : YELLOW_0.isLowerBounded L) :
    ∃ A f, A ≠ (∅ : TarskiSet.{u}) ∧ isHomomorphism L (EqRelLATT A) f ∧
      FUNCT_1.isOneToOne f ∧
      type_of A (YELLOW_2.Image (EqRelLATT A) f) ≤ᵉ CARD_1.num3 := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := bottom_mem hL hLB
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hbot)
  have hBDF := (def21 hL hLS hLB).1
  obtain ⟨S, hS⟩ := exists_ExtensionSeq hLne hL hLS hLB hBDF
  let FS := unionSets S
  let FD := unionDists S
  let f := alpha FS L FD
  have hFSne : FS ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hbotFS : YELLOW_0.Bottom L ∈ FS :=
      (mem_unionSets_iff S _).mpr ⟨∅, zero_isNatural, by rw [hS.2.2.1, XTUPLE_0.fst_pair]; exact hbot⟩
    exact not_mem_empty _ (h0 ▸ hbotFS)
  have hFD := th41 hL hLS hLB hS
  have honto : RELAT_1.rng FD = L.carrier := by
    apply eq_of_sub
    · exact functionOf_rng_sub hFD.1
    · intro y hy
      have hy0 : y ∈ RELAT_1.rng (BasicDF L) := (th40 hL hLS hLB).symm ▸ hy
      obtain ⟨p, hp⟩ := (RELAT_1.rng_iff (BasicDF L) y).mp hy0
      have hpFD : TARSKI.pair p y ∈ FD :=
        (mem_unionDists_iff S _).mpr ⟨∅, zero_isNatural, by rw [hS.2.2.1, XTUPLE_0.snd_pair]; exact hp⟩
      exact (RELAT_1.rng_iff FD y).mpr ⟨p, hpFD⟩
  have hhom := alpha_limit_isHomomorphism hL hLI hLS hLB hS
  have h11 : FUNCT_1.isOneToOne f := th15 hL hLS hLB hFD honto
  refine ⟨FS, f, hFSne, hhom, h11, ?_⟩
  by_cases hex : ∃ e, e ∈ (YELLOW_2.Image (EqRelLATT FS) f).carrier ∧ e ≠ RELAT_1.id FS
  · exact th13 (Image_isSublattice hL (EqRelLATT_isPoset FS) hLI hLS hhom) hex three_isNatural
      (fun e1 e2 x y he1 he2 hxy => th43 hL hLS hLB hS he1 he2 hxy)
  · -- If every e ∈ Image f equals id FS, then type_of returns ∅ ≤ 3
    have hno : ¬ ∃ n, ORDINAL1.isNatural n ∧
        isJointBound FS (YELLOW_2.Image (EqRelLATT FS) f) (n +ᶜ CARD_1.num2) ∧
        ¬ isJointBound FS (YELLOW_2.Image (EqRelLATT FS) f) (n +ᶜ FUNCT_3.one) := by
      rintro ⟨n, hn, _, hnot⟩
      apply hnot
      intro e1 e2 x y he1 he2 hxy
      have h1id : e1 = RELAT_1.id FS := Classical.byContradiction fun hne => hex ⟨e1, he1, hne⟩
      have h2id : e2 = RELAT_1.id FS := Classical.byContradiction fun hne => hex ⟨e2, he2, hne⟩
      rw [h1id, h2id] at hxy
      have hjeq : EQREL_1.eqJoin FS (RELAT_1.id FS) (RELAT_1.id FS) = RELAT_1.id FS :=
        EQREL_1.th14 (EQREL_1.th3 FS)
      rw [hjeq] at hxy
      have ⟨hxFS, hxyeq⟩ := (RELAT_1.def10 FS x y).mp hxy
      subst hxyeq
      let m := n +ᶜ FUNCT_3.one
      have hm : ORDINAL1.isNatural m := NAT_1.add_isNatural hn one_isNatural
      have hmne : m ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        have hlt : n <ᵉ (∅ : TarskiSet.{u}) := h0 ▸ lt_add_one hn
        exact hlt.2 (le_antisymm_nat hn zero_isNatural hlt.1 (NAT_1.th2 hn))
      let F := FUNCOP_1.mapsTo (FINSEQ_1.Seg m) x
      have hdomF : RELAT_1.dom F = FINSEQ_1.Seg m := (FUNCOP_1.th13 (FINSEQ_1.Seg m) x).1
      have hFX : FINSEQ_1.isFinSequenceOf FS F := by
        refine ⟨⟨FUNCOP_1.mapsTo_isFunction _ _, ⟨m, hm, hdomF⟩⟩, fun z hz => ?_⟩
        obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hz
        rw [hdomF] at hk
        rw [FUNCOP_1.th7 hk]; exact hxFS
      have hFne : F ≠ (∅ : TarskiSet.{u}) := by
        intro h0
        have h1m : FUNCT_3.one ∈ RELAT_1.dom F :=
          hdomF.symm ▸ (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, one_le_of_ne_zero hm hmne⟩
        rw [h0, RELAT_1.th38.1] at h1m
        exact not_mem_empty _ h1m
      have hrefl : RELAT_2.isReflexiveIn (RELAT_1.id FS) FS :=
        fun u hu => (RELAT_1.def10 FS u u).mpr ⟨hu, rfl⟩
      exact ⟨F, hFX, hFne, FINSEQ_1.len_eq_of_dom hFX.1 hm hdomF,
        h1id.symm ▸ h2id.symm ▸ th11 hxFS hm hmne hrefl hrefl rfl⟩
    unfold type_of
    rw [dite_eq_right hno]
    exact NAT_1.th2 three_isNatural
