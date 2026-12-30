module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.NORMSP_1
public import MizarCCL.VFUNCT_1
public import MizarCCL.BHSP_1

/-!
# MizarCCL.BHSP_2 — Introduction to Banach and Hilbert Spaces - Part II

Formalization of Mizar MML article BHSP_2 (Jan Popiolek, 1991):
convergence of sequences in a RealUnitarySpace (Def1), limit lim seq (Def2),
norm sequence ||.seq.|| (Def3), distance sequence dist(seq, x) (Def4),
open balls Ball(x, r) (Def5), closed balls cl_Ball(x, r) (Def6),
spheres Sphere(x, r) (Def7), lemma lm1, and all 56 theorems (th1..th56).
-/

@[expose] public section

namespace BHSP_2

attribute [local instance] Classical.propDecidable

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ two_isNatural

private theorem zero_mem_NAT : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mpr hn)

private theorem zero_lt_two : XXREAL_0.lt (∅ : TarskiSet.{u}) XCMPLX_1.two := by
  refine ⟨NAT_1.th2 two_isNatural, fun h => ?_⟩
  have hm : FUNCT_3.one ∈ XCMPLX_1.two := by
    change FUNCT_3.one ∈ ORDINAL1.succ FUNCT_3.one
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XCMPLX_0.real_isComplex ha

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul (∅ : TarskiSet.{u}) a = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) (rC ha), mul_zero_r ha]

private theorem neg_zero_r : XCMPLX_0.neg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h := XCMPLX_0.def6 (rC zero_isReal)
  rw [XCMPLX_0.add_comm (rC zero_isReal) (XCMPLX_0.neg_isComplex (rC zero_isReal)),
      add_zero_r (XREAL_0.neg_isReal zero_isReal)] at h
  exact h

private theorem sub_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.sub a (∅ : TarskiSet.{u}) = a := by
  change XCMPLX_0.add a (XCMPLX_0.neg ∅) = a
  rw [neg_zero_r, add_zero_r ha]

private theorem half_add_half {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    XCMPLX_0.add (XCMPLX_0.div r XCMPLX_1.two) (XCMPLX_0.div r XCMPLX_1.two) = r := by
  have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => zero_lt_two.2 h.symm
  have hhr := XREAL_0.div_isReal hr two_isReal
  rw [← XCMPLX_1.th11 (rC hhr), XCMPLX_0.mul_comm (rC two_isReal) (rC hhr),
      XCMPLX_1.th87 (rC hr) (rC two_isReal) h2ne]

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c := by
  refine ⟨le_trans_r ha hb hc h1 h2.1, ?_⟩
  intro heq; subst heq
  exact h2.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal ha) h2.1 h1)

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c := by
  refine ⟨le_trans_r ha hb hc h1.1 h2, ?_⟩
  intro heq; subst heq
  exact h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 h2)

private theorem nat_max {m1 m2 : TarskiSet.{u}} (h1 : m1 ∈ NUMBERS.NAT) (h2 : m2 ∈ NUMBERS.NAT) :
    ∃ m, m ∈ NUMBERS.NAT ∧ XXREAL_0.le m1 m ∧ XXREAL_0.le m2 m := by
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal h1)) (XXREAL_0.real_isExtReal (nat_isReal h2)) with h | h
  · exact ⟨m2, h2, h, XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal h2))⟩
  · exact ⟨m1, h1, XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal h1)), h⟩

private theorem ne_empty_not_isEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X :=
  fun hE => hE (XBOOLE_0.th7 hX)

private theorem elem_mem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  (SUBSET_1.isElement_iff_mem (ne_empty_not_isEmpty hX)).mp hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

private theorem add_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    ALGSTR_0.add X.toAddMagma x y ∈ X.carrier :=
  elem_mem hX.2.1 (ALGSTR_0.add_isElement X.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    (x : TarskiSet.{u}) : ALGSTR_0.neg X.toAddLoopStr x ∈ X.carrier :=
  elem_mem hX.2.1 (ALGSTR_0.neg_isElement X.toAddLoopStr x)

private theorem sub_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x : TarskiSet.{u}} (y : TarskiSet.{u}) (hx : x ∈ X.carrier) :
    ALGSTR_0.sub X.toAddLoopStr x y ∈ X.carrier :=
  add_mem hX hx (neg_mem hX y)

private theorem smul_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) :
    RLVECT_1.smul X.toRLSStruct a x ∈ X.carrier :=
  elem_mem hX.2.1 (RLVECT_1.smul_isElement X.toRLSStruct ha (mem_elem hx))

private theorem zero_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X) :
    X.ZeroF ∈ X.carrier :=
  elem_mem hX.2.1 X.zeroF_elem

private theorem dist_isReal (X : BHSP_1.UNITSTR.{u}) (x y : TarskiSet.{u}) :
    XREAL_0.isReal (BHSP_1.dist X x y) :=
  BHSP_1.norm_isReal X _

-- ============================================================================
-- Convergence and Limit (Def1, Def2, Th1 - Th19)
-- ============================================================================

/-- Mizar BHSP_2:def 1: convergence of a sequence in a RealUnitarySpace. -/
def isConvergent (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) : Prop :=
  ∃ g, g ∈ X.carrier ∧
    ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
        XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S n) g) r

/-- Uniqueness of limits in a RealUnitarySpace (for Def2). -/
theorem lim_unique {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g1 g2 : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hg1 : g1 ∈ X.carrier) (hg2 : g2 ∈ X.carrier)
    (h1 : ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
        XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S n) g1) r)
    (h2 : ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
        XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S n) g2) r) :
    g1 = g2 := by
  apply Classical.byContradiction; intro hne
  have hd_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (BHSP_1.dist X g1 g2) :=
    (BHSP_1.th38 hX hg1 hg2).mp hne
  let r := XCMPLX_0.div (BHSP_1.dist X g1 g2) XCMPLX_1.two
  have hrR : XREAL_0.isReal r := XREAL_0.div_isReal (dist_isReal X g1 g2) two_isReal
  have hr_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) r :=
    XREAL_1.th139 (dist_isReal X g1 g2) two_isReal hd_pos zero_lt_two
  rcases h1 r hrR hr_pos with ⟨m1, hm1, hb1⟩
  rcases h2 r hrR hr_pos with ⟨m2, hm2, hb2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  have hsm : FUNCT_1.apply S m ∈ X.carrier := NORMSP_1.seq_apply_mem hX.2.1 hS hm
  have hd1 : XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S m) g1) r := hb1 m hm hm1m
  have hd2 : XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S m) g2) r := hb2 m hm hm2m
  have htri := BHSP_1.th35 hX hg1 hsm hg2
  rw [BHSP_1.dist_symm hX hg1 hsm] at htri
  have hsum : XXREAL_0.lt (XCMPLX_0.add (BHSP_1.dist X (FUNCT_1.apply S m) g1)
                           (BHSP_1.dist X (FUNCT_1.apply S m) g2)) (XCMPLX_0.add r r) :=
    XREAL_1.th8 (dist_isReal X _ g1) hrR (dist_isReal X _ g2) hrR hd1 hd2.1
  rw [half_add_half (dist_isReal X g1 g2)] at hsum
  have hlt := lt_of_le_of_lt_r (dist_isReal X g1 g2)
    (XREAL_0.add_isReal (dist_isReal X _ g1) (dist_isReal X _ g2)) (dist_isReal X g1 g2) htri hsum
  exact hlt.2 rfl

/-- Mizar BHSP_2:def 2: limit lim seq of a convergent sequence in a RealUnitarySpace. -/
noncomputable def lim (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConvergent X S then Classical.choose h else X.ZeroF

theorem lim_mem {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X) (S : TarskiSet.{u}) :
    lim X S ∈ X.carrier := by
  unfold lim; split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact zero_mem hX

theorem lim_spec {X : BHSP_1.UNITSTR.{u}} {S : TarskiSet.{u}} (hc : isConvergent X S) :
    ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
        XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S n) (lim X S)) r := by
  unfold lim; rw [dite_eq_left hc]; exact (Classical.choose_spec hc).2

theorem lim_eq_iff {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) :
    lim X S = g ↔
      ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
        ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
          XXREAL_0.lt (BHSP_1.dist X (FUNCT_1.apply S n) g) r := by
  constructor
  · intro h; rw [← h]; exact lim_spec hc
  · intro h; exact lim_unique hX hS (lim_mem hX S) hg (lim_spec hc) h

/-- Mizar BHSP_2:1: constant sequence is convergent. -/
theorem th1 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hconst : FUNCT_1.isConstant S) : isConvergent X S := by
  refine ⟨FUNCT_1.apply S (∅ : TarskiSet.{u}), NORMSP_1.seq_apply_mem hX.2.1 hS zero_mem_NAT, ?_⟩
  intro r _ hrpos
  refine ⟨∅, zero_mem_NAT, fun n hn _ => ?_⟩
  have heq : FUNCT_1.apply S n = FUNCT_1.apply S (∅ : TarskiSet.{u}) :=
    hconst n ∅ ((hS.2.1 hX.2.1).symm ▸ hn) ((hS.2.1 hX.2.1).symm ▸ zero_mem_NAT)
  rw [heq, BHSP_1.th34 hX (NORMSP_1.seq_apply_mem hX.2.1 hS zero_mem_NAT)]
  exact hrpos

/-- Mizar BHSP_2:2: eventually equal to a convergent sequence implies convergent. -/
theorem th2 {X : BHSP_1.UNITSTR.{u}} {S S9 : TarskiSet.{u}}
    (hc : isConvergent X S)
    (hev : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le k n →
      FUNCT_1.apply S9 n = FUNCT_1.apply S n) :
    isConvergent X S9 := by
  rcases hc with ⟨g, hg, hspec⟩
  rcases hev with ⟨k, hk, hkn⟩
  refine ⟨g, hg, fun r hr hrpos => ?_⟩
  rcases hspec r hr hrpos with ⟨m1, hm1, hb1⟩
  rcases nat_max hk hm1 with ⟨m, hm, hkm, hm1m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [hkn n hn (le_trans_r (nat_isReal hk) (nat_isReal hm) (nat_isReal hn) hkm hmn)]
  exact hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)

/-- Mizar BHSP_2:3: sum of convergent sequences is convergent. -/
theorem th3 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    isConvergent X (NORMSP_1.seqAdd hX.2.1 S1 S2) := by
  rcases hc1 with ⟨g1, hg1, hsp1⟩
  rcases hc2 with ⟨g2, hg2, hsp2⟩
  refine ⟨ALGSTR_0.add X.toAddMagma g1 g2, add_mem hX hg1 hg2, fun r hr hrpos => ?_⟩
  let r2 := XCMPLX_0.div r XCMPLX_1.two
  have hr2R := XREAL_0.div_isReal hr two_isReal
  have hr2_pos := XREAL_1.th139 hr two_isReal hrpos zero_lt_two
  rcases hsp1 r2 hr2R hr2_pos with ⟨m1, hm1, hb1⟩
  rcases hsp2 r2 hr2R hr2_pos with ⟨m2, hm2, hb2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [NORMSP_1.seqAdd_apply hX.2.1 S1 S2 hn]
  have hd1 := hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hd2 := hb2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hle := BHSP_1.th40 hX (NORMSP_1.seq_apply_mem hX.2.1 h1 hn) (NORMSP_1.seq_apply_mem hX.2.1 h2 hn) hg1 hg2
  have hsum := XREAL_1.th8 (dist_isReal X _ g1) hr2R (dist_isReal X _ g2) hr2R hd1 hd2.1
  rw [half_add_half hr] at hsum
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (XREAL_0.add_isReal (dist_isReal X _ g1) (dist_isReal X _ g2)) hr hle hsum

/-- Mizar BHSP_2:4: difference of convergent sequences is convergent. -/
theorem th4 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    isConvergent X (NORMSP_1.seqSub hX.2.1 S1 S2) := by
  rcases hc1 with ⟨g1, hg1, hsp1⟩
  rcases hc2 with ⟨g2, hg2, hsp2⟩
  refine ⟨ALGSTR_0.sub X.toAddLoopStr g1 g2, sub_mem hX g2 hg1, fun r hr hrpos => ?_⟩
  let r2 := XCMPLX_0.div r XCMPLX_1.two
  have hr2R := XREAL_0.div_isReal hr two_isReal
  have hr2_pos := XREAL_1.th139 hr two_isReal hrpos zero_lt_two
  rcases hsp1 r2 hr2R hr2_pos with ⟨m1, hm1, hb1⟩
  rcases hsp2 r2 hr2R hr2_pos with ⟨m2, hm2, hb2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [NORMSP_1.seqSub_apply hX.2.1 S1 S2 hn]
  have hd1 := hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hd2 := hb2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hle := BHSP_1.th41 hX (NORMSP_1.seq_apply_mem hX.2.1 h1 hn) (NORMSP_1.seq_apply_mem hX.2.1 h2 hn) hg1 hg2
  have hsum := XREAL_1.th8 (dist_isReal X _ g1) hr2R (dist_isReal X _ g2) hr2R hd1 hd2.1
  rw [half_add_half hr] at hsum
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (XREAL_0.add_isReal (dist_isReal X _ g1) (dist_isReal X _ g2)) hr hle hsum

/-- Mizar BHSP_2:5: scalar multiple of a convergent sequence is convergent. -/
theorem th5 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a S : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    isConvergent X (NORMSP_1.seqSmul hX.2.1 a S) := by
  rcases hc with ⟨g, hg, hsp⟩
  refine ⟨RLVECT_1.smul X.toRLSStruct a g, smul_mem hX ha hg, fun r hr hrpos => ?_⟩
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · refine ⟨∅, zero_mem_NAT, fun n hn _ => ?_⟩
    rw [NORMSP_1.seqSmul_apply hX.2.1 a S hn, ha0]
    have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
    rw [RLVECT_1.th10 hX.2 zero_isReal (mem_elem hsn) (Or.inl rfl),
        RLVECT_1.th10 hX.2 zero_isReal (mem_elem hg) (Or.inl rfl),
        ]
    change XXREAL_0.lt (BHSP_1.dist X X.ZeroF X.ZeroF) r
    rw [BHSP_1.th34 hX (zero_mem hX)]
    exact hrpos
  · have habs_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (COMPLEX1.cabs a) :=
      (COMPLEX1.th47 (rC ha)).mp ha0
    have habs_ne0 : COMPLEX1.cabs a ≠ (∅ : TarskiSet.{u}) := fun h => habs_pos.2 h.symm
    let ra := XCMPLX_0.div r (COMPLEX1.cabs a)
    have hraR := XREAL_0.div_isReal hr (COMPLEX1.cabs_isReal a)
    have hra_pos := XREAL_1.th139 hr (COMPLEX1.cabs_isReal a) hrpos habs_pos
    rcases hsp ra hraR hra_pos with ⟨m, hm, hb⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    rw [NORMSP_1.seqSmul_apply hX.2.1 a S hn]
    have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
    have hdist_eq : BHSP_1.dist X (RLVECT_1.smul X.toRLSStruct a (FUNCT_1.apply S n))
                      (RLVECT_1.smul X.toRLSStruct a g) =
                    XCMPLX_0.mul (COMPLEX1.cabs a) (BHSP_1.dist X (FUNCT_1.apply S n) g) := by
      unfold BHSP_1.dist
      rw [← RLVECT_1.th34 hX.2 ha (mem_elem hsn) (mem_elem hg), BHSP_1.th27 hX ha (sub_mem hX g hsn)]
    rw [hdist_eq]
    have hmul := XREAL_1.th68 (dist_isReal X _ g) hraR (COMPLEX1.cabs_isReal a) habs_pos (hb n hn hmn)
    rw [XCMPLX_0.mul_comm (rC (dist_isReal X _ g)) (rC (COMPLEX1.cabs_isReal a)),
        XCMPLX_1.th87 (rC hr) (rC (COMPLEX1.cabs_isReal a)) habs_ne0] at hmul
    exact hmul

/-- Mizar BHSP_2:6: negation of a convergent sequence is convergent. -/
theorem th6 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    isConvergent X (VFUNCT_1.fNeg X.toAddLoopStr S) := by
  rw [← BHSP_1.th55 hX.2 hS]
  exact th5 hX (XREAL_0.neg_isReal one_isReal) hS hc

/-- Mizar BHSP_2:7: shifted sequence seq + x is convergent. -/
theorem th7 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hx : x ∈ X.carrier) (hc : isConvergent X S) :
    isConvergent X (BHSP_1.seqAddPt hX.2.1 S x) := by
  rcases hc with ⟨g, hg, hsp⟩
  refine ⟨ALGSTR_0.add X.toAddMagma g x, add_mem hX hg hx, fun r hr hrpos => ?_⟩
  rcases hsp r hr hrpos with ⟨m, hm, hb⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [BHSP_1.seqAddPt_apply hX.2.1 S x hn]
  have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
  have hle := BHSP_1.th40 hX hsn hx hg hx
  rw [BHSP_1.th34 hX hx, add_zero_r (dist_isReal X _ g)] at hle
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (dist_isReal X _ g) hr hle (hb n hn hmn)

/-- Mizar BHSP_2:8: shifted sequence seq - x is convergent. -/
theorem th8 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) :
    isConvergent X (NORMSP_1.seqSubPt hX.2.1 S x) := by
  rw [BHSP_1.th56 hX.2 hS]
  exact th7 hX hS (neg_mem hX x) hc

/-- Mizar BHSP_2:9: norm characterization of convergence. -/
theorem th9 (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) :
    isConvergent X S ↔
      ∃ g, g ∈ X.carrier ∧
        ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
          ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
            XXREAL_0.lt (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g)) r :=
  Iff.rfl

/-- Mizar BHSP_2:10: limit of a constant sequence with value x ∈ rng seq is x. -/
theorem th10 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hconst : FUNCT_1.isConstant S) (hx : x ∈ RELAT_1.rng S) :
    lim X S = x := by
  rcases (FUNCT_1.def3 hS.1.1.2).mp hx with ⟨n0, hn0, rfl⟩
  have hn0N : n0 ∈ NUMBERS.NAT := (hS.2.1 hX.2.1) ▸ hn0
  have hxM : FUNCT_1.apply S n0 ∈ X.carrier := NORMSP_1.seq_apply_mem hX.2.1 hS hn0N
  refine (lim_eq_iff hX hS (th1 hX hS hconst) hxM).mpr (fun r _ hrpos => ?_)
  refine ⟨∅, zero_mem_NAT, fun n hn _ => ?_⟩
  rw [hconst n n0 ((hS.2.1 hX.2.1).symm ▸ hn) hn0, BHSP_1.th34 hX hxM]
  exact hrpos

/-- Mizar BHSP_2:11: limit of a constant sequence with seq.n = x is x. -/
theorem th11 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hconst : FUNCT_1.isConstant S) (hex : ∃ n, n ∈ NUMBERS.NAT ∧ FUNCT_1.apply S n = x) :
    lim X S = x := by
  rcases hex with ⟨n, hn, rfl⟩
  exact th10 hX hS hconst ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, (hS.2.1 hX.2.1).symm ▸ hn, rfl⟩)

/-- Mizar BHSP_2:12: eventually equal convergent sequences have the same limit. -/
theorem th12 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S S9 : TarskiSet.{u}} (hS9 : NORMSP_1.isSequenceOf S9 X.toOneSorted)
    (hc : isConvergent X S)
    (hev : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le k n →
      FUNCT_1.apply S9 n = FUNCT_1.apply S n) :
    lim X S = lim X S9 := by
  have hc9 : isConvergent X S9 := th2 hc hev
  rcases hev with ⟨k, hk, hkn⟩
  symm
  refine (lim_eq_iff hX hS9 hc9 (lim_mem hX S)).mpr (fun r hr hrpos => ?_)
  rcases lim_spec hc r hr hrpos with ⟨m1, hm1, hb1⟩
  rcases nat_max hk hm1 with ⟨m, hm, hkm, hm1m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [hkn n hn (le_trans_r (nat_isReal hk) (nat_isReal hm) (nat_isReal hn) hkm hmn)]
  exact hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)

/-- Mizar BHSP_2:13: lim (seq1 + seq2) = lim seq1 + lim seq2. -/
theorem th13 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    lim X (NORMSP_1.seqAdd hX.2.1 S1 S2) = ALGSTR_0.add X.toAddMagma (lim X S1) (lim X S2) := by
  refine (lim_eq_iff hX (NORMSP_1.seqAdd_isSequenceOf hX.2.1 h1 h2) (th3 hX h1 h2 hc1 hc2)
           (add_mem hX (lim_mem hX S1) (lim_mem hX S2))).mpr (fun r hr hrpos => ?_)
  let r2 := XCMPLX_0.div r XCMPLX_1.two
  have hr2R := XREAL_0.div_isReal hr two_isReal
  have hr2_pos := XREAL_1.th139 hr two_isReal hrpos zero_lt_two
  rcases lim_spec hc1 r2 hr2R hr2_pos with ⟨m1, hm1, hb1⟩
  rcases lim_spec hc2 r2 hr2R hr2_pos with ⟨m2, hm2, hb2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [NORMSP_1.seqAdd_apply hX.2.1 S1 S2 hn]
  have hd1 := hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hd2 := hb2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hle := BHSP_1.th40 hX (NORMSP_1.seq_apply_mem hX.2.1 h1 hn) (NORMSP_1.seq_apply_mem hX.2.1 h2 hn)
                (lim_mem hX S1) (lim_mem hX S2)
  have hsum := XREAL_1.th8 (dist_isReal X _ _) hr2R (dist_isReal X _ _) hr2R hd1 hd2.1
  rw [half_add_half hr] at hsum
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (XREAL_0.add_isReal (dist_isReal X _ _) (dist_isReal X _ _)) hr hle hsum

/-- Mizar BHSP_2:14: lim (seq1 - seq2) = lim seq1 - lim seq2. -/
theorem th14 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    lim X (NORMSP_1.seqSub hX.2.1 S1 S2) = ALGSTR_0.sub X.toAddLoopStr (lim X S1) (lim X S2) := by
  refine (lim_eq_iff hX (NORMSP_1.seqSub_isSequenceOf hX.2.1 h1 h2) (th4 hX h1 h2 hc1 hc2)
           (sub_mem hX (lim X S2) (lim_mem hX S1))).mpr (fun r hr hrpos => ?_)
  let r2 := XCMPLX_0.div r XCMPLX_1.two
  have hr2R := XREAL_0.div_isReal hr two_isReal
  have hr2_pos := XREAL_1.th139 hr two_isReal hrpos zero_lt_two
  rcases lim_spec hc1 r2 hr2R hr2_pos with ⟨m1, hm1, hb1⟩
  rcases lim_spec hc2 r2 hr2R hr2_pos with ⟨m2, hm2, hb2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [NORMSP_1.seqSub_apply hX.2.1 S1 S2 hn]
  have hd1 := hb1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hd2 := hb2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hle := BHSP_1.th41 hX (NORMSP_1.seq_apply_mem hX.2.1 h1 hn) (NORMSP_1.seq_apply_mem hX.2.1 h2 hn)
                (lim_mem hX S1) (lim_mem hX S2)
  have hsum := XREAL_1.th8 (dist_isReal X _ _) hr2R (dist_isReal X _ _) hr2R hd1 hd2.1
  rw [half_add_half hr] at hsum
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (XREAL_0.add_isReal (dist_isReal X _ _) (dist_isReal X _ _)) hr hle hsum

/-- Mizar BHSP_2:15: lim (a * seq) = a * lim seq. -/
theorem th15 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a S : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    lim X (NORMSP_1.seqSmul hX.2.1 a S) = RLVECT_1.smul X.toRLSStruct a (lim X S) := by
  refine (lim_eq_iff hX (NORMSP_1.seqSmul_isSequenceOf hX.2.1 ha hS) (th5 hX ha hS hc)
           (smul_mem hX ha (lim_mem hX S))).mpr (fun r hr hrpos => ?_)
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · refine ⟨∅, zero_mem_NAT, fun n hn _ => ?_⟩
    rw [NORMSP_1.seqSmul_apply hX.2.1 a S hn, ha0]
    have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
    rw [RLVECT_1.th10 hX.2 zero_isReal (mem_elem hsn) (Or.inl rfl),
        RLVECT_1.th10 hX.2 zero_isReal (mem_elem (lim_mem hX S)) (Or.inl rfl),
        ]
    change XXREAL_0.lt (BHSP_1.dist X X.ZeroF X.ZeroF) r
    rw [BHSP_1.th34 hX (zero_mem hX)]
    exact hrpos
  · have habs_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (COMPLEX1.cabs a) :=
      (COMPLEX1.th47 (rC ha)).mp ha0
    have habs_ne0 : COMPLEX1.cabs a ≠ (∅ : TarskiSet.{u}) := fun h => habs_pos.2 h.symm
    let ra := XCMPLX_0.div r (COMPLEX1.cabs a)
    have hraR := XREAL_0.div_isReal hr (COMPLEX1.cabs_isReal a)
    have hra_pos := XREAL_1.th139 hr (COMPLEX1.cabs_isReal a) hrpos habs_pos
    rcases lim_spec hc ra hraR hra_pos with ⟨m, hm, hb⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    rw [NORMSP_1.seqSmul_apply hX.2.1 a S hn]
    have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
    have hdist_eq : BHSP_1.dist X (RLVECT_1.smul X.toRLSStruct a (FUNCT_1.apply S n))
                      (RLVECT_1.smul X.toRLSStruct a (lim X S)) =
                    XCMPLX_0.mul (COMPLEX1.cabs a) (BHSP_1.dist X (FUNCT_1.apply S n) (lim X S)) := by
      unfold BHSP_1.dist
      rw [← RLVECT_1.th34 hX.2 ha (mem_elem hsn) (mem_elem (lim_mem hX S)),
          BHSP_1.th27 hX ha (sub_mem hX (lim X S) hsn)]
    rw [hdist_eq]
    have hmul := XREAL_1.th68 (dist_isReal X _ _) hraR (COMPLEX1.cabs_isReal a) habs_pos (hb n hn hmn)
    rw [XCMPLX_0.mul_comm (rC (dist_isReal X _ _)) (rC (COMPLEX1.cabs_isReal a)),
        XCMPLX_1.th87 (rC hr) (rC (COMPLEX1.cabs_isReal a)) habs_ne0] at hmul
    exact hmul

/-- Mizar BHSP_2:16: lim (-seq) = -(lim seq). -/
theorem th16 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    lim X (VFUNCT_1.fNeg X.toAddLoopStr S) = ALGSTR_0.neg X.toAddLoopStr (lim X S) := by
  rw [← BHSP_1.th55 hX.2 hS, th15 hX (XREAL_0.neg_isReal one_isReal) hS hc,
      ← RLVECT_1.th16 hX.2 (mem_elem (lim_mem hX S))]

/-- Mizar BHSP_2:17: lim (seq + x) = lim seq + x. -/
theorem th17 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hx : x ∈ X.carrier) (hc : isConvergent X S) :
    lim X (BHSP_1.seqAddPt hX.2.1 S x) = ALGSTR_0.add X.toAddMagma (lim X S) x := by
  refine (lim_eq_iff hX (BHSP_1.seqAddPt_isSequenceOf hX.2.1 hS hx) (th7 hX hS hx hc)
           (add_mem hX (lim_mem hX S) hx)).mpr (fun r hr hrpos => ?_)
  rcases lim_spec hc r hr hrpos with ⟨m, hm, hb⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [BHSP_1.seqAddPt_apply hX.2.1 S x hn]
  have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
  have hle := BHSP_1.th40 hX hsn hx (lim_mem hX S) hx
  rw [BHSP_1.th34 hX hx, add_zero_r (dist_isReal X _ _)] at hle
  exact lt_of_le_of_lt_r (dist_isReal X _ _) (dist_isReal X _ _) hr hle (hb n hn hmn)

/-- Mizar BHSP_2:18: lim (seq - x) = lim seq - x. -/
theorem th18 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    lim X (NORMSP_1.seqSubPt hX.2.1 S x) = ALGSTR_0.sub X.toAddLoopStr (lim X S) x := by
  rw [BHSP_1.th56 hX.2 hS, th17 hX hS (neg_mem hX x) hc]
  rfl

/-- Mizar BHSP_2:19: norm characterization of lim seq = g. -/
theorem th19 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) :
    lim X S = g ↔
      ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
        ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
          XXREAL_0.lt (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g)) r :=
  lim_eq_iff hX hS hc hg

-- ============================================================================
-- Norm Sequence ||.seq.|| and Distance Sequence dist(seq, x) (Def3, Def4, Th20 - Th39)
-- ============================================================================

/-- Mizar BHSP_2:def 3: real sequence ||.seq.|| with (||.seq.||).n = ||.seq.n.||. -/
noncomputable def normSeq (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.norm X (FUNCT_1.apply S n)))

theorem normSeq_apply (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (normSeq X S) n = BHSP_1.norm X (FUNCT_1.apply S n) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.norm X (FUNCT_1.apply S n)))).2.2 n hn

theorem normSeq_isRealSequence (X : BHSP_1.UNITSTR.{u}) (S : TarskiSet.{u}) :
    SEQ_1.isRealSequence (normSeq X S) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.norm X (FUNCT_1.apply S n)))
  have hrng : RELAT_1.rng (normSeq X S) ⊆ NUMBERS.REAL := by
    intro y hy
    rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨n, hn, rfl⟩
    rw [hspec.2.1] at hn
    rw [hspec.2.2 n hn]
    exact BHSP_1.norm_isReal X _
  exact FUNCT_2.functionOf_of hspec.1 hspec.2.1 hrng

/-- Mizar BHSP_2:21: seq convergent ∧ lim seq = g → ||.seq.|| convergent ∧ lim ||.seq.|| = ||.g.||. -/
theorem th21 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X S) ∧ SEQ_2.lim (normSeq X S) = BHSP_1.norm X g := by
  have hrs := normSeq_isRealSequence X S
  have hspec : ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XXREAL_0.le m n →
        XXREAL_0.lt (COMPLEX1.cabs (XCMPLX_0.sub (FUNCT_1.apply (normSeq X S) n) (BHSP_1.norm X g))) r := by
    intro r hr hrpos
    rcases (lim_eq_iff hX hS hc hg).mp hlim r hr hrpos with ⟨m, hm, hb⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    rw [normSeq_apply X S hn]
    have hsn := NORMSP_1.seq_apply_mem hX.2.1 hS hn
    exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (dist_isReal X _ g) hr
      (BHSP_1.th33 hX hsn hg) (hb n hn hmn)
  have hconv : COMSEQ_2.isConvergent (normSeq X S) :=
    (SEQ_2.def6 hrs).mpr ⟨BHSP_1.norm X g, BHSP_1.norm_isReal X g, hspec⟩
  exact ⟨hconv, ((SEQ_2.def7 hrs hconv (BHSP_1.norm_isReal X g)).mpr hspec).symm⟩

/-- Mizar BHSP_2:20: seq convergent → ||.seq.|| convergent. -/
theorem th20 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    COMSEQ_2.isConvergent (normSeq X S) :=
  (th21 hX hS hc (lim_mem hX S) rfl).1

/-- Mizar BHSP_2:22: seq convergent ∧ lim seq = g → ||.seq - g.|| convergent ∧ lim ||.seq - g.|| = 0. -/
theorem th22 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 S g)) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 S g)) = (∅ : TarskiSet.{u}) := by
  have hsub_seq := NORMSP_1.seqSubPt_isSequenceOf hX.2.1 hS (x := g)
  have hsub_conv := th8 hX hS hc (x := g)
  have hsub_lim : lim X (NORMSP_1.seqSubPt hX.2.1 S g) = X.ZeroF := by
    rw [th18 hX hS hc, hlim]
    exact RLVECT_1.th15 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hg)
  have h21 := th21 hX hsub_seq hsub_conv (zero_mem hX) hsub_lim
  rw [(BHSP_1.th26 hX (zero_mem hX)).mpr rfl] at h21
  exact h21

/-- Mizar BHSP_2:def 4: real sequence dist(seq, x) with dist(seq, x).n = dist(seq.n, x). -/
noncomputable def distSeq (X : BHSP_1.UNITSTR.{u}) (S x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.dist X (FUNCT_1.apply S n) x))

theorem distSeq_apply (X : BHSP_1.UNITSTR.{u}) (S x : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (distSeq X S x) n = BHSP_1.dist X (FUNCT_1.apply S n) x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.dist X (FUNCT_1.apply S n) x))).2.2 n hn

theorem distSeq_isRealSequence (X : BHSP_1.UNITSTR.{u}) (S x : TarskiSet.{u}) :
    SEQ_1.isRealSequence (distSeq X S x) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => BHSP_1.dist X (FUNCT_1.apply S n) x))
  have hrng : RELAT_1.rng (distSeq X S x) ⊆ NUMBERS.REAL := by
    intro y hy
    rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨n, hn, rfl⟩
    rw [hspec.2.1] at hn
    rw [hspec.2.2 n hn]
    exact dist_isReal X _ x
  exact FUNCT_2.functionOf_of hspec.1 hspec.2.1 hrng

private theorem distSeq_eq_normSeq_subPt {X : BHSP_1.UNITSTR.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S x : TarskiSet.{u}) :
    distSeq X S x = normSeq X (NORMSP_1.seqSubPt hX S x) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ zero_isReal)
  have hd1 := (distSeq_isRealSequence X S x).2.1 hRne
  have hd2 := (normSeq_isRealSequence X (NORMSP_1.seqSubPt hX S x)).2.1 hRne
  refine FUNCT_1.th2 (distSeq_isRealSequence X S x).1.1 (normSeq_isRealSequence X _).1.1 (hd1.trans hd2.symm) ?_
  intro n hn; rw [hd1] at hn
  rw [distSeq_apply X S x hn, normSeq_apply X _ hn, NORMSP_1.seqSubPt_apply hX S x hn]
  rfl

/-- Mizar BHSP_2:24: seq convergent ∧ lim seq = g → dist(seq, g) convergent ∧ lim dist(seq, g) = 0. -/
theorem th24 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (distSeq X S g) ∧ SEQ_2.lim (distSeq X S g) = (∅ : TarskiSet.{u}) := by
  rw [distSeq_eq_normSeq_subPt hX.2.1 S g]
  exact th22 hX hS hc hg hlim

/-- Mizar BHSP_2:23: seq convergent ∧ lim seq = g → dist(seq, g) convergent. -/
theorem th23 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (distSeq X S g) :=
  (th24 hX hS hc hg hlim).1

/-- Mizar BHSP_2:25: lim ||.seq1 + seq2.|| = ||.g1 + g2.||. -/
theorem th25 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqAdd hX.2.1 S1 S2)) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqAdd hX.2.1 S1 S2)) = BHSP_1.norm X (ALGSTR_0.add X.toAddMagma g1 g2) :=
  th21 hX (NORMSP_1.seqAdd_isSequenceOf hX.2.1 h1 h2) (th3 hX h1 h2 hc1 hc2) (add_mem hX hg1 hg2)
    (by rw [th13 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:26: lim ||.(seq1 + seq2) - (g1 + g2).|| = 0. -/
theorem th26 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqAdd hX.2.1 S1 S2) (ALGSTR_0.add X.toAddMagma g1 g2))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqAdd hX.2.1 S1 S2) (ALGSTR_0.add X.toAddMagma g1 g2))) = (∅ : TarskiSet.{u}) :=
  th22 hX (NORMSP_1.seqAdd_isSequenceOf hX.2.1 h1 h2) (th3 hX h1 h2 hc1 hc2) (add_mem hX hg1 hg2)
    (by rw [th13 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:27: lim ||.seq1 - seq2.|| = ||.g1 - g2.||. -/
theorem th27 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (_hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSub hX.2.1 S1 S2)) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSub hX.2.1 S1 S2)) = BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr g1 g2) :=
  th21 hX (NORMSP_1.seqSub_isSequenceOf hX.2.1 h1 h2) (th4 hX h1 h2 hc1 hc2) (sub_mem hX g2 hg1)
    (by rw [th14 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:28: lim ||.(seq1 - seq2) - (g1 - g2).|| = 0. -/
theorem th28 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (_hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSub hX.2.1 S1 S2) (ALGSTR_0.sub X.toAddLoopStr g1 g2))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSub hX.2.1 S1 S2) (ALGSTR_0.sub X.toAddLoopStr g1 g2))) = (∅ : TarskiSet.{u}) :=
  th22 hX (NORMSP_1.seqSub_isSequenceOf hX.2.1 h1 h2) (th4 hX h1 h2 hc1 hc2) (sub_mem hX g2 hg1)
    (by rw [th14 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:29: lim ||.a * seq.|| = ||.a * g.||. -/
theorem th29 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a S g : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S)
    (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSmul hX.2.1 a S)) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSmul hX.2.1 a S)) = BHSP_1.norm X (RLVECT_1.smul X.toRLSStruct a g) :=
  th21 hX (NORMSP_1.seqSmul_isSequenceOf hX.2.1 ha hS) (th5 hX ha hS hc) (smul_mem hX ha hg)
    (by rw [th15 hX ha hS hc, hlim])

/-- Mizar BHSP_2:30: lim ||.(a * seq) - (a * g).|| = 0. -/
theorem th30 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a S g : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S)
    (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSmul hX.2.1 a S) (RLVECT_1.smul X.toRLSStruct a g))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSmul hX.2.1 a S) (RLVECT_1.smul X.toRLSStruct a g))) = (∅ : TarskiSet.{u}) :=
  th22 hX (NORMSP_1.seqSmul_isSequenceOf hX.2.1 ha hS) (th5 hX ha hS hc) (smul_mem hX ha hg)
    (by rw [th15 hX ha hS hc, hlim])

/-- Mizar BHSP_2:31: lim ||.-seq.|| = ||.-g.||. -/
theorem th31 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (VFUNCT_1.fNeg X.toAddLoopStr S)) ∧
      SEQ_2.lim (normSeq X (VFUNCT_1.fNeg X.toAddLoopStr S)) = BHSP_1.norm X (ALGSTR_0.neg X.toAddLoopStr g) :=
  th21 hX (BHSP_1.seqNeg_isSequenceOf hX.2.1 hS) (th6 hX hS hc) (neg_mem hX g)
    (by rw [th16 hX hS hc, hlim])

/-- Mizar BHSP_2:32: lim ||.(-seq) - (-g).|| = 0. -/
theorem th32 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (VFUNCT_1.fNeg X.toAddLoopStr S) (ALGSTR_0.neg X.toAddLoopStr g))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (VFUNCT_1.fNeg X.toAddLoopStr S) (ALGSTR_0.neg X.toAddLoopStr g))) = (∅ : TarskiSet.{u}) :=
  th22 hX (BHSP_1.seqNeg_isSequenceOf hX.2.1 hS) (th6 hX hS hc) (neg_mem hX g)
    (by rw [th16 hX hS hc, hlim])

/-- Mizar BHSP_2:Lm1: lim ||.seq + x.|| = ||.g + x.||. -/
theorem lm1 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hx : x ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (BHSP_1.seqAddPt hX.2.1 S x)) ∧
      SEQ_2.lim (normSeq X (BHSP_1.seqAddPt hX.2.1 S x)) = BHSP_1.norm X (ALGSTR_0.add X.toAddMagma g x) :=
  th21 hX (BHSP_1.seqAddPt_isSequenceOf hX.2.1 hS hx) (th7 hX hS hx hc) (add_mem hX hg hx)
    (by rw [th17 hX hS hx hc, hlim])

/-- Mizar BHSP_2:33: lim ||.(seq + x) - (g + x).|| = 0. -/
theorem th33 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hx : x ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (BHSP_1.seqAddPt hX.2.1 S x) (ALGSTR_0.add X.toAddMagma g x))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (BHSP_1.seqAddPt hX.2.1 S x) (ALGSTR_0.add X.toAddMagma g x))) = (∅ : TarskiSet.{u}) :=
  th22 hX (BHSP_1.seqAddPt_isSequenceOf hX.2.1 hS hx) (th7 hX hS hx hc) (add_mem hX hg hx)
    (by rw [th17 hX hS hx hc, hlim])

/-- Mizar BHSP_2:34: lim ||.seq - x.|| = ||.g - x.||. -/
theorem th34 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 S x)) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 S x)) = BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr g x) :=
  th21 hX (NORMSP_1.seqSubPt_isSequenceOf hX.2.1 hS) (th8 hX hS hc) (sub_mem hX x hg)
    (by rw [th18 hX hS hc, hlim])

/-- Mizar BHSP_2:35: lim ||.(seq - x) - (g - x).|| = 0. -/
theorem th35 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSubPt hX.2.1 S x) (ALGSTR_0.sub X.toAddLoopStr g x))) ∧
      SEQ_2.lim (normSeq X (NORMSP_1.seqSubPt hX.2.1 (NORMSP_1.seqSubPt hX.2.1 S x) (ALGSTR_0.sub X.toAddLoopStr g x))) = (∅ : TarskiSet.{u}) :=
  th22 hX (NORMSP_1.seqSubPt_isSequenceOf hX.2.1 hS) (th8 hX hS hc) (sub_mem hX x hg)
    (by rw [th18 hX hS hc, hlim])

/-- Mizar BHSP_2:36: lim dist(seq1 + seq2, g1 + g2) = 0. -/
theorem th36 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (distSeq X (NORMSP_1.seqAdd hX.2.1 S1 S2) (ALGSTR_0.add X.toAddMagma g1 g2)) ∧
      SEQ_2.lim (distSeq X (NORMSP_1.seqAdd hX.2.1 S1 S2) (ALGSTR_0.add X.toAddMagma g1 g2)) = (∅ : TarskiSet.{u}) :=
  th24 hX (NORMSP_1.seqAdd_isSequenceOf hX.2.1 h1 h2) (th3 hX h1 h2 hc1 hc2) (add_mem hX hg1 hg2)
    (by rw [th13 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:37: lim dist(seq1 - seq2, g1 - g2) = 0. -/
theorem th37 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S1 S2 g1 g2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hg1 : g1 ∈ X.carrier) (hl1 : lim X S1 = g1)
    (hc2 : isConvergent X S2) (_hg2 : g2 ∈ X.carrier) (hl2 : lim X S2 = g2) :
    COMSEQ_2.isConvergent (distSeq X (NORMSP_1.seqSub hX.2.1 S1 S2) (ALGSTR_0.sub X.toAddLoopStr g1 g2)) ∧
      SEQ_2.lim (distSeq X (NORMSP_1.seqSub hX.2.1 S1 S2) (ALGSTR_0.sub X.toAddLoopStr g1 g2)) = (∅ : TarskiSet.{u}) :=
  th24 hX (NORMSP_1.seqSub_isSequenceOf hX.2.1 h1 h2) (th4 hX h1 h2 hc1 hc2) (sub_mem hX g2 hg1)
    (by rw [th14 hX h1 h2 hc1 hc2, hl1, hl2])

/-- Mizar BHSP_2:38: lim dist(a * seq, a * g) = 0. -/
theorem th38 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {a S g : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hc : isConvergent X S)
    (hg : g ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (distSeq X (NORMSP_1.seqSmul hX.2.1 a S) (RLVECT_1.smul X.toRLSStruct a g)) ∧
      SEQ_2.lim (distSeq X (NORMSP_1.seqSmul hX.2.1 a S) (RLVECT_1.smul X.toRLSStruct a g)) = (∅ : TarskiSet.{u}) :=
  th24 hX (NORMSP_1.seqSmul_isSequenceOf hX.2.1 ha hS) (th5 hX ha hS hc) (smul_mem hX ha hg)
    (by rw [th15 hX ha hS hc, hlim])

/-- Mizar BHSP_2:39: lim dist(seq + x, g + x) = 0. -/
theorem th39 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {S g x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted)
    (hc : isConvergent X S) (hg : g ∈ X.carrier) (hx : x ∈ X.carrier) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (distSeq X (BHSP_1.seqAddPt hX.2.1 S x) (ALGSTR_0.add X.toAddMagma g x)) ∧
      SEQ_2.lim (distSeq X (BHSP_1.seqAddPt hX.2.1 S x) (ALGSTR_0.add X.toAddMagma g x)) = (∅ : TarskiSet.{u}) :=
  th24 hX (BHSP_1.seqAddPt_isSequenceOf hX.2.1 hS hx) (th7 hX hS hx hc) (add_mem hX hg hx)
    (by rw [th17 hX hS hx hc, hlim])

-- ============================================================================
-- Balls, Closed Balls, and Spheres (Def5 - Def7, Th40 - Th56)
-- ============================================================================

/-- Mizar BHSP_2:def 5: open ball Ball(x, r) = { y ∈ X | ||.x - y.|| < r }. -/
noncomputable def Ball (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X.carrier (fun y => XXREAL_0.lt (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x y)) r)

/-- Mizar BHSP_2:def 6: closed ball cl_Ball(x, r) = { y ∈ X | ||.x - y.|| ≤ r }. -/
noncomputable def cl_Ball (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X.carrier (fun y => XXREAL_0.le (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x y)) r)

/-- Mizar BHSP_2:def 7: sphere Sphere(x, r) = { y ∈ X | ||.x - y.|| = r }. -/
noncomputable def Sphere (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X.carrier (fun y => BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x y) = r)

theorem Ball_sub (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : Ball X x r ⊆ X.carrier :=
  fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1

theorem cl_Ball_sub (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : cl_Ball X x r ⊆ X.carrier :=
  fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1

theorem Sphere_sub (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) : Sphere X x r ⊆ X.carrier :=
  fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1

/-- Mizar BHSP_2:40: z ∈ Ball(x, r) ↔ ||.x - z.|| < r (for z ∈ X). -/
theorem th40 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ Ball X x r ↔ XXREAL_0.lt (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x z)) r := by
  unfold Ball; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- Mizar BHSP_2:41: z ∈ Ball(x, r) ↔ dist(x, z) < r (for z ∈ X). -/
theorem th41 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ Ball X x r ↔ XXREAL_0.lt (BHSP_1.dist X x z) r :=
  th40 hz

/-- Mizar BHSP_2:42: 0 < r → x ∈ Ball(x, r). -/
theorem th42 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hrpos : XXREAL_0.lt (∅ : TarskiSet.{u}) r) :
    x ∈ Ball X x r := by
  rw [th41 hx, BHSP_1.th34 hX hx]; exact hrpos

/-- Mizar BHSP_2:43: y ∈ Ball(x, r) ∧ z ∈ Ball(x, r) → dist(y, z) < 2 * r. -/
theorem th43 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x y z r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier)
    (hr : XREAL_0.isReal r) (hyB : y ∈ Ball X x r) (hzB : z ∈ Ball X x r) :
    XXREAL_0.lt (BHSP_1.dist X y z) (XCMPLX_0.mul XCMPLX_1.two r) := by
  have hxy : XXREAL_0.lt (BHSP_1.dist X x y) r := (th41 hy).mp hyB
  have hxz : XXREAL_0.lt (BHSP_1.dist X x z) r := (th41 hz).mp hzB
  have hyx : XXREAL_0.lt (BHSP_1.dist X y x) r := by rw [BHSP_1.dist_symm hX hy hx]; exact hxy
  have htri := BHSP_1.th35 hX hy hx hz
  have hsum := XREAL_1.th8 (dist_isReal X y x) hr (dist_isReal X x z) hr hyx hxz.1
  rw [← XCMPLX_1.th11 (rC hr)] at hsum
  exact lt_of_le_of_lt_r (dist_isReal X y z)
    (XREAL_0.add_isReal (dist_isReal X y x) (dist_isReal X x z)) (XREAL_0.mul_isReal two_isReal hr) htri hsum

/-- Mizar BHSP_2:44: y ∈ Ball(x, r) → y - z ∈ Ball(x - z, r). -/
theorem th44 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x y z r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier)
    (hyB : y ∈ Ball X x r) :
    ALGSTR_0.sub X.toAddLoopStr y z ∈ Ball X (ALGSTR_0.sub X.toAddLoopStr x z) r := by
  rw [th41 (sub_mem hX z hy), BHSP_1.th42 hX hx hy hz]
  exact (th41 hy).mp hyB

/-- Mizar BHSP_2:45: y ∈ Ball(x, r) → y - x ∈ Ball(0.X, r). -/
theorem th45 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x y r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hyB : y ∈ Ball X x r) :
    ALGSTR_0.sub X.toAddLoopStr y x ∈ Ball X X.ZeroF r := by
  have h := th44 hX hx hy hx hyB
  have h0 : ALGSTR_0.sub X.toAddLoopStr x x = X.ZeroF :=
    RLVECT_1.th15 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hx)
  rw [h0] at h; exact h

/-- Mizar BHSP_2:46: y ∈ Ball(x, r) ∧ r ≤ q → y ∈ Ball(x, q). -/
theorem th46 {X : BHSP_1.UNITSTR.{u}} {x y r q : TarskiSet.{u}}
    (hy : y ∈ X.carrier) (hr : XREAL_0.isReal r) (hq : XREAL_0.isReal q)
    (hyB : y ∈ Ball X x r) (hrq : XXREAL_0.le r q) :
    y ∈ Ball X x q :=
  (th41 hy).mpr (lt_of_lt_of_le_r (dist_isReal X x y) hr hq ((th41 hy).mp hyB) hrq)

/-- Mizar BHSP_2:47: z ∈ cl_Ball(x, r) ↔ ||.x - z.|| ≤ r (for z ∈ X). -/
theorem th47 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ cl_Ball X x r ↔ XXREAL_0.le (BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x z)) r := by
  unfold cl_Ball; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- Mizar BHSP_2:48: z ∈ cl_Ball(x, r) ↔ dist(x, z) ≤ r (for z ∈ X). -/
theorem th48 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ cl_Ball X x r ↔ XXREAL_0.le (BHSP_1.dist X x z) r :=
  th47 hz

/-- Mizar BHSP_2:49: 0 ≤ r → x ∈ cl_Ball(x, r). -/
theorem th49 {X : BHSP_1.UNITSTR.{u}} (hX : BHSP_1.isRealUnitarySpace X)
    {x r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hr0 : XXREAL_0.le (∅ : TarskiSet.{u}) r) :
    x ∈ cl_Ball X x r := by
  rw [th48 hx, BHSP_1.th34 hX hx]; exact hr0

/-- Mizar BHSP_2:50: y ∈ Ball(x, r) → y ∈ cl_Ball(x, r). -/
theorem th50 {X : BHSP_1.UNITSTR.{u}} {x y r : TarskiSet.{u}} (hyB : y ∈ Ball X x r) :
    y ∈ cl_Ball X x r := by
  rcases (AXIOMS.sep_iff _ _ y).mp hyB with ⟨hy, hlt⟩
  exact (AXIOMS.sep_iff _ _ y).mpr ⟨hy, hlt.1⟩

/-- Mizar BHSP_2:51: z ∈ Sphere(x, r) ↔ ||.x - z.|| = r (for z ∈ X). -/
theorem th51 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ Sphere X x r ↔ BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x z) = r := by
  unfold Sphere; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- Mizar BHSP_2:52: z ∈ Sphere(x, r) ↔ dist(x, z) = r (for z ∈ X). -/
theorem th52 {X : BHSP_1.UNITSTR.{u}} {x z r : TarskiSet.{u}} (hz : z ∈ X.carrier) :
    z ∈ Sphere X x r ↔ BHSP_1.dist X x z = r :=
  th51 hz

/-- Mizar BHSP_2:53: y ∈ Sphere(x, r) → y ∈ cl_Ball(x, r). -/
theorem th53 {X : BHSP_1.UNITSTR.{u}} {x y r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hyS : y ∈ Sphere X x r) :
    y ∈ cl_Ball X x r := by
  rcases (AXIOMS.sep_iff _ _ y).mp hyS with ⟨hy, heq⟩
  refine (AXIOMS.sep_iff _ _ y).mpr ⟨hy, ?_⟩
  rw [heq]; exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal hr)

/-- Mizar BHSP_2:54: Ball(x, r) ⊆ cl_Ball(x, r). -/
theorem th54 (X : BHSP_1.UNITSTR.{u}) (x r : TarskiSet.{u}) :
    Ball X x r ⊆ cl_Ball X x r :=
  fun _ hy => th50 hy

/-- Mizar BHSP_2:55: Sphere(x, r) ⊆ cl_Ball(x, r). -/
theorem th55 (X : BHSP_1.UNITSTR.{u}) (x : TarskiSet.{u}) {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    Sphere X x r ⊆ cl_Ball X x r :=
  fun _ hy => th53 hr hy

/-- Mizar BHSP_2:56: Ball(x, r) ∪ Sphere(x, r) = cl_Ball(x, r). -/
theorem th56 (X : BHSP_1.UNITSTR.{u}) (x : TarskiSet.{u}) {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (Ball X x r ∪ Sphere X x r) = cl_Ball X x r := by
  apply TARSKI.extensionality; intro y
  rw [XBOOLE_0.def3]
  constructor
  · rintro (hyB | hyS)
    · exact th50 hyB
    · exact th53 hr hyS
  · intro hyC
    rcases (AXIOMS.sep_iff _ _ y).mp hyC with ⟨hy, hle⟩
    by_cases heq : BHSP_1.norm X (ALGSTR_0.sub X.toAddLoopStr x y) = r
    · exact Or.inr ((AXIOMS.sep_iff _ _ y).mpr ⟨hy, heq⟩)
    · exact Or.inl ((AXIOMS.sep_iff _ _ y).mpr ⟨hy, ⟨hle, heq⟩⟩)

end BHSP_2

end
