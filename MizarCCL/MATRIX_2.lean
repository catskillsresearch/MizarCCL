module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.INT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_4
public import MizarCCL.MATRIX_1

@[expose] public section

/-!
# Mizar MATRIX_2 — Some Properties of Some Special Matrices

Faithful translation of Mizar MML article MATRIX_2 (Katarzyna Jankowska, 1991).
Covers all definitions (Def1–Def14), registrations, and all 26 theorems (Th1–Th26):
- Constant n × m matrix constMat n m a ((n, m) --> a), 2×2 matrix mat2x2 a b c d
  ((a, b)][(c, d)), single-row matrix FINSEQ_1.singletonSeq p (<*p*>).
- Upper/lower triangular matrices (isUpperTriangular, isLowerTriangular),
  DelCol, DelLine, Deleting.
- Permutational sets (isPermutational, permLen), Permutations n,
  symmetric group Group_of_Perm n (with nonempty, associative, Group-like registrations).
- Transpositions (isBeingTransposition), even permutations (isEven),
  signed elements signedElem x p (-(x, p)), and FinOmega X.
-/

namespace MATRIX_2

open TarskiSet
open scoped XBOOLE_0

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

private theorem mem_sep {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) := fun h => by
  rw [h] at hx
  exact (XBOOLE_0.empty_iff x).mp hx

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X := by
  apply Classical.byContradiction
  intro h
  apply hX
  apply TARSKI.extensionality
  intro x
  exact ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

private theorem mem_rng_iff_apply {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    {y : TarskiSet.{u}} :
    y ∈ RELAT_1.rng f ↔ ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := by
  constructor
  · intro hy
    rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
    have ⟨hx, heq⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨x, hx, heq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact (RELAT_1.rng_iff f _).mpr ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hx, rfl⟩⟩

private theorem singletonSeq_props (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one ∧
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  (FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl

private theorem pairSeq_props (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = CARD_1.num2 ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) CARD_1.num2 = y :=
  (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [← (singletonSeq_props (∅ : TarskiSet.{u})).1]
  exact FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence ∅)

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  rw [← (pairSeq_props (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).1]
  exact FINSEQ_1.len_isNatural (FINSEQ_1.pairSeq_isFinSequence ∅ ∅)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.th19 n hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n :=
  XCMPLX_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hne : n ≠ (∅ : TarskiSet.{u})) :
    XXREAL_0.le FUNCT_3.one n := by
  let p := FINSEQ_2.constSeq n (∅ : TarskiSet.{u})
  have hp : FINSEQ_1.isFinSequence p := FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})
  have hlen : FINSEQ_1.len p = n := FINSEQ_2.constSeq_len hn (∅ : TarskiSet.{u})
  have hpne : p ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    exact hne (by rw [← hlen, h0, FINSEQ_1.len_empty])
  exact hlen ▸ (FINSEQ_1.th20 hp).mp hpne

private theorem nat_pos_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hne : n ≠ (∅ : TarskiSet.{u})) :
    XXREAL_0.lt (∅ : TarskiSet.{u}) n :=
  ⟨NAT_1.th2 hn, fun heq => hne heq.symm⟩

private theorem one_mem_seg_of_pos {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n) :
    FUNCT_3.one ∈ FINSEQ_1.Seg n := by
  rw [FINSEQ_1.th1 one_isNatural]
  exact ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural),
         one_le_of_ne_zero hn (fun h => hpos.2 h.symm)⟩

private theorem perm_dom {f X : TarskiSet.{u}} (hf : FUNCT_2.isPermutation f X) :
    RELAT_1.dom f = X := by
  by_cases hX : X = (∅ : TarskiSet.{u})
  · subst hX
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hxy⟩
      exact ((ZFMISC_1.th87).mp (hf.1.1.2 _ hxy)).1
    · intro hx
      exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  · exact hf.1.2.1 hX

private theorem perm_rng_sub {f X : TarskiSet.{u}} (hf : FUNCT_2.isPermutation f X) :
    RELAT_1.rng f ⊆ X := fun y hy => by
  rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
  exact ((ZFMISC_1.th87).mp (hf.1.1.2 _ hxy)).2

private theorem comp_isPermutation {f g X : TarskiSet.{u}}
    (hf : FUNCT_2.isPermutation f X) (hg : FUNCT_2.isPermutation g X) :
    FUNCT_2.isPermutation (RELAT_1.comp f g) X := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) :=
    FUNCT_1.comp_isFunction hf.1.1.1 hg.1.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = X := by
    apply TARSKI.extensionality
    intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, hxy, _⟩
      rw [← perm_dom hf]
      exact (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hxf : x ∈ RELAT_1.dom f := (perm_dom hf).symm ▸ hx
      have hfx : FUNCT_1.apply f x ∈ X :=
        perm_rng_sub hf _ ((mem_rng_iff_apply hf.1.1.1).mpr ⟨x, hxf, rfl⟩)
      have hfxg : FUNCT_1.apply f x ∈ RELAT_1.dom g := (perm_dom hg).symm ▸ hfx
      refine ⟨FUNCT_1.apply g (FUNCT_1.apply f x),
        (RELAT_1.def8 f g x (FUNCT_1.apply g (FUNCT_1.apply f x))).mpr ⟨FUNCT_1.apply f x, ?_, ?_⟩⟩
      · exact (FUNCT_1.th1 hf.1.1.1.2).mpr ⟨hxf, rfl⟩
      · exact (FUNCT_1.th1 hg.1.1.1.2).mpr ⟨hfxg, rfl⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) = X := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
      rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, _, hyz⟩
      exact perm_rng_sub hg z ((RELAT_1.rng_iff g z).mpr ⟨y, hyz⟩)
    · intro hz
      have hzg : z ∈ RELAT_1.rng g := hg.2.2.symm ▸ hz
      rcases (RELAT_1.rng_iff g z).mp hzg with ⟨y, hyz⟩
      have hyX : y ∈ X := perm_dom hg ▸ (RELAT_1.dom_iff g y).mpr ⟨z, hyz⟩
      have hyf : y ∈ RELAT_1.rng f := hf.2.2.symm ▸ hyX
      rcases (RELAT_1.rng_iff f y).mp hyf with ⟨x, hxy⟩
      exact (RELAT_1.rng_iff _ z).mpr ⟨x, (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩⟩
  have h11 : FUNCT_1.isOneToOne (RELAT_1.comp f g) :=
    FUNCT_1.th24 hf.1.1.1.2 hg.1.1.1.2 hf.2.1 hg.2.1
  exact FUNCT_2.th57 (FUNCT_2.functionOf_of hfn hdom (fun y hy => hrng ▸ hy)) h11 hrng

private theorem func_eq_of_dom_eq {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g)
    (happ : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = FUNCT_1.apply g x) :
    f = g :=
  FUNCT_1.th2 hf hg hdom happ

private theorem finseq_ext {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (happ : ∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q := by
  apply func_eq_of_dom_eq hp.1 hq.1
  · rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq, hlen]
  · exact happ

/-! ## Special matrices: constant, 2×2, single-row (Th1–Th6) -/

/-- Mizar MATRIX_2: (n, m) --> a = n |-> (m |-> a), the constant n × m matrix. -/
noncomputable def constMat (n m a : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.constSeq n (FINSEQ_2.constSeq m a)

theorem constMat_isMatrixOf {D n m a : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (ha : a ∈ D) :
    MATRIX_1.isMatrixOf n m D (constMat n m a) := by
  have hrow : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq m a) :=
    FINSEQ_2.th63 hm ha
  have hrowlen : FINSEQ_1.len (FINSEQ_2.constSeq m a) = m :=
    FINSEQ_2.constSeq_len hm a
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) (constMat n m a) :=
    FINSEQ_2.th63 hn ((FINSEQ_1.def11 D _).mpr hrow)
  have hMlen : FINSEQ_1.len (constMat n m a) = n :=
    FINSEQ_2.constSeq_len hn _
  refine ⟨⟨hMseq, ⟨m, hm, fun x hx => ?_⟩⟩, hMlen, fun p _ hp_rng => ?_⟩
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hx with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen] at hi
    refine ⟨FINSEQ_2.constSeq m a, hrow.1, ?_, hrowlen⟩
    exact (FINSEQ_2.th57 hi).symm
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hp_rng with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen] at hi
    change FINSEQ_1.len (FUNCT_1.apply (FINSEQ_2.constSeq n (FINSEQ_2.constSeq m a)) i) = m
    rw [FINSEQ_2.th57 hi]
    exact hrowlen

/-- Mizar MATRIX_2:1: For [i, j] ∈ Indices ((n, m) --> a), ((n, m) --> a)*(i, j) = a. -/
theorem th1 {D n m a i j : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (ha : a ∈ D)
    (hij : TARSKI.pair i j ∈ MATRIX_1.Indices (constMat n m a)) :
    MATRIX_1.entry (constMat n m a) i j = a := by
  have hM := constMat_isMatrixOf hn hm ha
  have hMlen : FINSEQ_1.len (constMat n m a) = n := hM.2.1
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have hi_seg : i ∈ FINSEQ_1.Seg n := by
    rw [← hMlen, FINSEQ_1.def3 hM.1.1.1]
    exact hi
  have hrow_eq : FUNCT_1.apply (constMat n m a) i = FINSEQ_2.constSeq m a :=
    FINSEQ_2.th57 hi_seg
  have hw : MATRIX_1.width (constMat n m a) = m := by
    have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := by
      apply nat_pos_of_ne_zero hn
      intro h0
      rw [h0, FINSEQ_1.seg_zero] at hi_seg
      exact (XBOOLE_0.empty_iff i).mp hi_seg
    exact ((MATRIX_1.th20 hM.1 (hMlen.symm ▸ hpos)).mp (by rwa [hMlen])).symm
  rw [hw] at hj
  unfold MATRIX_1.entry
  rw [hrow_eq]
  exact FINSEQ_2.th57 hj

/-- Mizar MATRIX_2:2: ((n, n) --> a) + ((n, n) --> b) = (n, n) --> (a + b) in an AddMagma. -/
theorem th2 {K : ALGSTR_0.AddMagma.{u}} {n a b : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (ha : a ∈ K.carrier) (hb : b ∈ K.carrier)
    (hadd : ∀ x y, x ∈ K.carrier → y ∈ K.carrier → ALGSTR_0.add K x y ∈ K.carrier) :
    MATRIX_1.addMat K n (constMat n n a) (constMat n n b) =
      constMat n n (ALGSTR_0.add K a b) := by
  have hab : ALGSTR_0.add K a b ∈ K.carrier := hadd a b ha hb
  have hA := constMat_isMatrixOf hn hn ha
  have hB := constMat_isMatrixOf hn hn hb
  have hC := constMat_isMatrixOf hn hn hab
  have ⟨hS, hS_entry⟩ := MATRIX_1.addMat_spec hadd hn hA hB
  apply MATRIX_1.th21 hS.1 hC.1
  · rw [hS.2.1, hC.2.1]
  · have hSw := (MATRIX_1.th24 hn hS).2.1
    have hCw := (MATRIX_1.th24 hn hC).2.1
    rw [hSw, hCw]
  · intro i j hij
    have hIndA : MATRIX_1.Indices (constMat n n a) = MATRIX_1.Indices (MATRIX_1.addMat K n (constMat n n a) (constMat n n b)) := by
      rw [(MATRIX_1.th24 hn hA).2.2, (MATRIX_1.th24 hn hS).2.2]
    have hIndB : MATRIX_1.Indices (constMat n n b) = MATRIX_1.Indices (MATRIX_1.addMat K n (constMat n n a) (constMat n n b)) := by
      rw [(MATRIX_1.th24 hn hB).2.2, (MATRIX_1.th24 hn hS).2.2]
    have hIndC : MATRIX_1.Indices (constMat n n (ALGSTR_0.add K a b)) =
        MATRIX_1.Indices (MATRIX_1.addMat K n (constMat n n a) (constMat n n b)) := by
      rw [(MATRIX_1.th24 hn hC).2.2, (MATRIX_1.th24 hn hS).2.2]
    have hijA : TARSKI.pair i j ∈ MATRIX_1.Indices (constMat n n a) := by rwa [hIndA]
    have hijB : TARSKI.pair i j ∈ MATRIX_1.Indices (constMat n n b) := by rwa [hIndB]
    have hijC : TARSKI.pair i j ∈ MATRIX_1.Indices (constMat n n (ALGSTR_0.add K a b)) := by
      rwa [hIndC]
    rw [hS_entry i j hijA, th1 hn hn ha hijA, th1 hn hn hb hijB, th1 hn hn hab hijC]

/-- Mizar MATRIX_2: (a, b)][(c, d) = <*<*a, b*>, <*c, d*>*>, the 2×2 matrix. -/
noncomputable def mat2x2 (a b c d : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.pairSeq (FINSEQ_1.pairSeq a b) (FINSEQ_1.pairSeq c d)

private theorem pairSeq_isFinSequenceOf {D x y : TarskiSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq x y) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence x y
  have ⟨hlen, ha1, ha2⟩ := pairSeq_props x y
  refine ⟨hp, fun z hz => ?_⟩
  rcases (mem_rng_iff_apply hp.1).mp hz with ⟨i, hi, rfl⟩
  rw [← FINSEQ_1.def3 hp, hlen, FINSEQ_1.th2.2, TARSKI.def2] at hi
  rcases hi with rfl | rfl
  · rwa [ha1]
  · rwa [ha2]

private theorem singletonSeq_isFinSequenceOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  have hp := FINSEQ_1.singletonSeq_isFinSequence x
  have ⟨hlen, ha1⟩ := singletonSeq_props x
  refine ⟨hp, fun z hz => ?_⟩
  rcases (mem_rng_iff_apply hp.1).mp hz with ⟨i, hi, rfl⟩
  rw [← FINSEQ_1.def3 hp, hlen, FINSEQ_1.th2.1, TARSKI.def1] at hi
  subst hi; rwa [ha1]

theorem mat2x2_isMatrixOf {D a b c d : TarskiSet.{u}}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    MATRIX_1.isMatrixOf CARD_1.num2 CARD_1.num2 D (mat2x2 a b c d) := by
  have hr1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq a b) := pairSeq_isFinSequenceOf ha hb
  have hr2 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq c d) := pairSeq_isFinSequenceOf hc hd
  have hr1len : FINSEQ_1.len (FINSEQ_1.pairSeq a b) = CARD_1.num2 := (pairSeq_props a b).1
  have hr2len : FINSEQ_1.len (FINSEQ_1.pairSeq c d) = CARD_1.num2 := (pairSeq_props c d).1
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) (mat2x2 a b c d) :=
    pairSeq_isFinSequenceOf ((FINSEQ_1.def11 D _).mpr hr1)
      ((FINSEQ_1.def11 D _).mpr hr2)
  have ⟨hMlen, hMa1, hMa2⟩ := pairSeq_props (FINSEQ_1.pairSeq a b) (FINSEQ_1.pairSeq c d)
  have hMlen' : FINSEQ_1.len (mat2x2 a b c d) = CARD_1.num2 := hMlen
  refine ⟨⟨hMseq, ⟨CARD_1.num2, two_isNatural, fun x hx => ?_⟩⟩, hMlen', fun p _ hp_rng => ?_⟩
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hx with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen', FINSEQ_1.th2.2, TARSKI.def2] at hi
    rcases hi with rfl | rfl
    · exact ⟨FINSEQ_1.pairSeq a b, hr1.1, hMa1.symm, hr1len⟩
    · exact ⟨FINSEQ_1.pairSeq c d, hr2.1, hMa2.symm, hr2len⟩
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hp_rng with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen', FINSEQ_1.th2.2, TARSKI.def2] at hi
    rcases hi with rfl | rfl
    · unfold mat2x2; rw [hMa1]; exact hr1len
    · unfold mat2x2; rw [hMa2]; exact hr2len

/-- Mizar MATRIX_2:3: len M = 2, width M = 2, Indices M = [:Seg 2, Seg 2:] for M = (a,b)][(c,d). -/
theorem th3 {D a b c d : TarskiSet.{u}}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    FINSEQ_1.len (mat2x2 a b c d) = CARD_1.num2 ∧
    MATRIX_1.width (mat2x2 a b c d) = CARD_1.num2 ∧
    MATRIX_1.Indices (mat2x2 a b c d) =
      ZFMISC_1.product (FINSEQ_1.Seg CARD_1.num2) (FINSEQ_1.Seg CARD_1.num2) :=
  MATRIX_1.th24 two_isNatural (mat2x2_isMatrixOf ha hb hc hd)

/-- Mizar MATRIX_2:4: [1,1], [1,2], [2,1], [2,2] belong to Indices ((a,b)][(c,d)). -/
theorem th4 {D a b c d : TarskiSet.{u}}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    TARSKI.pair FUNCT_3.one FUNCT_3.one ∈ MATRIX_1.Indices (mat2x2 a b c d) ∧
    TARSKI.pair FUNCT_3.one CARD_1.num2 ∈ MATRIX_1.Indices (mat2x2 a b c d) ∧
    TARSKI.pair CARD_1.num2 FUNCT_3.one ∈ MATRIX_1.Indices (mat2x2 a b c d) ∧
    TARSKI.pair CARD_1.num2 CARD_1.num2 ∈ MATRIX_1.Indices (mat2x2 a b c d) := by
  have hInd := (th3 ha hb hc hd).2.2
  have h1 : FUNCT_3.one ∈ FINSEQ_1.Seg CARD_1.num2 := by
    rw [FINSEQ_1.th2.2, TARSKI.def2]; exact Or.inl rfl
  have h2 : CARD_1.num2 ∈ FINSEQ_1.Seg CARD_1.num2 := by
    rw [FINSEQ_1.th2.2, TARSKI.def2]; exact Or.inr rfl
  rw [hInd]
  exact ⟨(ZFMISC_1.th87).mpr ⟨h1, h1⟩, (ZFMISC_1.th87).mpr ⟨h1, h2⟩,
         (ZFMISC_1.th87).mpr ⟨h2, h1⟩, (ZFMISC_1.th87).mpr ⟨h2, h2⟩⟩

/-- Mizar MATRIX_2:5: Entries of M = (a,b)][(c,d) are a, b, c, d. -/
theorem th5 (a b c d : TarskiSet.{u}) :
    MATRIX_1.entry (mat2x2 a b c d) FUNCT_3.one FUNCT_3.one = a ∧
    MATRIX_1.entry (mat2x2 a b c d) FUNCT_3.one CARD_1.num2 = b ∧
    MATRIX_1.entry (mat2x2 a b c d) CARD_1.num2 FUNCT_3.one = c ∧
    MATRIX_1.entry (mat2x2 a b c d) CARD_1.num2 CARD_1.num2 = d := by
  have ⟨_, hMa1, hMa2⟩ := pairSeq_props (FINSEQ_1.pairSeq a b) (FINSEQ_1.pairSeq c d)
  have ⟨_, ha, hb⟩ := pairSeq_props a b
  have ⟨_, hc, hd⟩ := pairSeq_props c d
  unfold MATRIX_1.entry mat2x2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMa1, ha]
  · rw [hMa1, hb]
  · rw [hMa2, hc]
  · rw [hMa2, hd]

/-- Mizar MATRIX_2:6: M = <*<*a*>*> is a 1×1 matrix with M*(1, 1) = a. -/
theorem th6 {D a : TarskiSet.{u}} (ha : a ∈ D) :
    MATRIX_1.isMatrixOf FUNCT_3.one FUNCT_3.one D
      (FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq a)) ∧
    MATRIX_1.entry (FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq a)) FUNCT_3.one FUNCT_3.one = a := by
  have hr : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq a) := singletonSeq_isFinSequenceOf ha
  have ⟨hrlen, hra1⟩ := singletonSeq_props a
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D)
      (FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq a)) :=
    singletonSeq_isFinSequenceOf ((FINSEQ_1.def11 D _).mpr hr)
  have ⟨hMlen, hMa1⟩ := singletonSeq_props (FINSEQ_1.singletonSeq a)
  refine ⟨⟨⟨hMseq, ⟨FUNCT_3.one, one_isNatural, fun x hx => ?_⟩⟩, hMlen, fun p _ hp_rng => ?_⟩, ?_⟩
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hx with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen, FINSEQ_1.th2.1, TARSKI.def1] at hi
    subst hi
    exact ⟨FINSEQ_1.singletonSeq a, hr.1, hMa1.symm, hrlen⟩
  · rcases (mem_rng_iff_apply hMseq.1.1).mp hp_rng with ⟨i, hi, rfl⟩
    rw [← FINSEQ_1.def3 hMseq.1, hMlen, FINSEQ_1.th2.1, TARSKI.def1] at hi
    subst hi
    rw [hMa1]
    exact hrlen
  · unfold MATRIX_1.entry
    rw [hMa1, hra1]

/-! ## General matrix properties, Line/Col/transpose (Th7–Th16) -/

/-- Mizar MATRIX_2:7: Any matrix M over D of length n is a Matrix of n, width M, D. -/
theorem th7 {D n M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hlen : FINSEQ_1.len M = n) :
    MATRIX_1.isMatrixOf n (MATRIX_1.width M) D M := by
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0
    refine ⟨hM, hlen, fun p _ hp => ?_⟩
    rcases (mem_rng_iff_apply hM.1.1.1).mp hp with ⟨i, hi, _⟩
    rw [← FINSEQ_1.def3 hM.1.1, hlen, FINSEQ_1.seg_zero] at hi
    exact False.elim ((XBOOLE_0.empty_iff i).mp hi)
  · have hn : ORDINAL1.isNatural n := hlen ▸ FINSEQ_1.len_isNatural hM.1.1
    have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) :=
      hlen.symm ▸ nat_pos_of_ne_zero hn h0
    have h := (MATRIX_1.th20 hM hpos).mpr rfl
    rwa [hlen] at h

/-- Mizar MATRIX_2:8: For k ∈ dom M, M.k = Line(M, k). -/
theorem th8 {D M k : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hk : k ∈ RELAT_1.dom M) :
    FUNCT_1.apply M k = MATRIX_1.Line D M k := by
  have ⟨hLineD, hLineLen, hLineApp, _⟩ := MATRIX_1.Line_spec hM hk
  have hMk_mem : FUNCT_1.apply M k ∈ FINSEQ_1.finSeqs D :=
    hM.1.2 _ ((mem_rng_iff_apply hM.1.1.1).mpr ⟨k, hk, rfl⟩)
  have hMk_seq : FINSEQ_1.isFinSequenceOf D (FUNCT_1.apply M k) :=
    (FINSEQ_1.def11 D _).mp hMk_mem
  have hMof : MATRIX_1.isMatrixOf (FINSEQ_1.len M) (MATRIX_1.width M) D M :=
    th7 hM rfl
  have hMk_len : FINSEQ_1.len (FUNCT_1.apply M k) = MATRIX_1.width M :=
    hMof.2.2 _ hMk_seq ((mem_rng_iff_apply hM.1.1.1).mpr ⟨k, hk, rfl⟩)
  apply finseq_ext hMk_seq.1 hLineD.1 (hMk_len.trans hLineLen.symm)
  intro j hj
  rw [← FINSEQ_1.def3 hMk_seq.1, hMk_len] at hj
  rw [hLineApp j hj]
  rfl

/-- Mizar MATRIX_2:9: If len M1 = len M2, width M1 = width M2, and M1@ = M2@, then M1 = M2. -/
theorem th9 {D M1 M2 : TarskiSet.{u}}
    (h1 : MATRIX_1.isMatrix D M1) (h2 : MATRIX_1.isMatrix D M2)
    (hlen : FINSEQ_1.len M1 = FINSEQ_1.len M2)
    (hw : MATRIX_1.width M1 = MATRIX_1.width M2)
    (ht : MATRIX_1.transpose D M1 = MATRIX_1.transpose D M2) :
    M1 = M2 := by
  have ⟨_, _, _, h1e⟩ := MATRIX_1.transpose_spec h1
  have ⟨_, _, _, h2e⟩ := MATRIX_1.transpose_spec h2
  apply MATRIX_1.th21 h1 h2 hlen hw
  intro i j hij
  have hij2 : TARSKI.pair i j ∈ MATRIX_1.Indices M2 := by
    unfold MATRIX_1.Indices at hij ⊢
    rwa [← FINSEQ_1.def3 h1.1.1, hlen, FINSEQ_1.def3 h2.1.1, hw] at hij
  rw [← h1e j i hij, ht, h2e j i hij2]

/-- Mizar MATRIX_2:10: len (M@) = width M. -/
theorem th10 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    FINSEQ_1.len (MATRIX_1.transpose D M) = MATRIX_1.width M :=
  (MATRIX_1.transpose_spec hM).2.1

/-- Mizar MATRIX_2:11: If len M > 0 and width M > 0, then len (M@) = width M and width (M@) = len M. -/
theorem th11 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (_hlen_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M))
    (hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (MATRIX_1.width M)) :
    FINSEQ_1.len (MATRIX_1.transpose D M) = MATRIX_1.width M ∧
    MATRIX_1.width (MATRIX_1.transpose D M) = FINSEQ_1.len M := by
  have ⟨hT, hTlen, hTind, _⟩ := MATRIX_1.transpose_spec hM
  refine ⟨hTlen, ?_⟩
  have h1w : FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width M) :=
    one_mem_seg_of_pos (MATRIX_1.width_isNatural M) hw_pos
  have hsegEq : FINSEQ_1.Seg (MATRIX_1.width (MATRIX_1.transpose D M)) =
      FINSEQ_1.Seg (FINSEQ_1.len M) := by
    apply TARSKI.extensionality
    intro j
    have hiff := hTind FUNCT_3.one j
    unfold MATRIX_1.Indices at hiff
    rw [← FINSEQ_1.def3 hT.1.1, hTlen, ← FINSEQ_1.def3 hM.1.1,
        ZFMISC_1.th87, ZFMISC_1.th87] at hiff
    exact ⟨fun hj => (hiff.mp ⟨h1w, hj⟩).1, fun hj => (hiff.mpr ⟨hj, h1w⟩).2⟩
  exact FINSEQ_1.th6 (MATRIX_1.width_isNatural _) (FINSEQ_1.len_isNatural hM.1.1) hsegEq

/-- Mizar MATRIX_2:12: If len M > 0 and width M > 0, then width (M@) = len M. -/
theorem th12 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hlen_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M))
    (hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (MATRIX_1.width M)) :
    MATRIX_1.width (MATRIX_1.transpose D M) = FINSEQ_1.len M :=
  (th11 hM hlen_pos hw_pos).2

/-- Mizar MATRIX_2:13: If len M > 0 and width M > 0, then (M@)@ = M. -/
theorem th13 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hlen_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M))
    (hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (MATRIX_1.width M)) :
    MATRIX_1.transpose D (MATRIX_1.transpose D M) = M := by
  have ⟨hT, hTlen, hTind, hTe⟩ := MATRIX_1.transpose_spec hM
  have ⟨hTT, hTTlen, _, hTTe⟩ := MATRIX_1.transpose_spec hT
  have hTw : MATRIX_1.width (MATRIX_1.transpose D M) = FINSEQ_1.len M :=
    th12 hM hlen_pos hw_pos
  have hTTw : MATRIX_1.width (MATRIX_1.transpose D (MATRIX_1.transpose D M)) = MATRIX_1.width M := by
    have h := th12 hT (hTlen.symm ▸ hw_pos) (hTw.symm ▸ hlen_pos)
    rwa [hTlen] at h
  apply MATRIX_1.th21 hTT hM (hTTlen.trans hTw) hTTw
  intro i j hij
  have hijM : TARSKI.pair i j ∈ MATRIX_1.Indices M := by
    unfold MATRIX_1.Indices at hij ⊢
    rwa [← FINSEQ_1.def3 hTT.1.1, hTTlen, hTw, FINSEQ_1.def3 hM.1.1, hTTw] at hij
  have hjiT : TARSKI.pair j i ∈ MATRIX_1.Indices (MATRIX_1.transpose D M) :=
    (hTind j i).mpr hijM
  rw [hTTe i j hjiT, hTe j i hijM]

/-- Mizar MATRIX_2:14: For i ∈ dom M, Line(M, i) = Col(M@, i) (when width M > 0). -/
theorem th14 {D M i : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (MATRIX_1.width M))
    (hi : i ∈ RELAT_1.dom M) :
    MATRIX_1.Line D M i = MATRIX_1.Col D (MATRIX_1.transpose D M) i := by
  have hlen_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) := by
    apply nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hM.1.1)
    intro h0
    rw [← FINSEQ_1.def3 hM.1.1, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have ⟨hT, hTlen, _, hTe⟩ := MATRIX_1.transpose_spec hM
  have hTw : MATRIX_1.width (MATRIX_1.transpose D M) = FINSEQ_1.len M :=
    th12 hM hlen_pos hw_pos
  have hi_seg : i ∈ FINSEQ_1.Seg (MATRIX_1.width (MATRIX_1.transpose D M)) := by
    rw [hTw, FINSEQ_1.def3 hM.1.1]; exact hi
  have ⟨hLD, hLlen, hLapp, _⟩ := MATRIX_1.Line_spec hM hi
  have ⟨hCD, hClen, hCapp, _⟩ := MATRIX_1.Col_spec hT hi_seg
  apply finseq_ext hLD.1 hCD.1 (hLlen.trans (hClen.trans hTlen).symm)
  intro j hj
  rw [← FINSEQ_1.def3 hLD.1, hLlen] at hj
  have hjT : j ∈ RELAT_1.dom (MATRIX_1.transpose D M) := by
    rw [← FINSEQ_1.def3 hT.1.1, hTlen]; exact hj
  rw [hLapp j hj, hCapp j hjT]
  exact (hTe j i ((ZFMISC_1.th87).mpr ⟨hi, hj⟩)).symm

/-- Mizar MATRIX_2:15: For j ∈ Seg (width M), Line(M@, j) = Col(M, j) (when len M > 0). -/
theorem th15 {D M j : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hlen_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M))
    (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width M)) :
    MATRIX_1.Line D (MATRIX_1.transpose D M) j = MATRIX_1.Col D M j := by
  have hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (MATRIX_1.width M) := by
    apply nat_pos_of_ne_zero (MATRIX_1.width_isNatural M)
    intro h0
    rw [h0, FINSEQ_1.seg_zero] at hj
    exact (XBOOLE_0.empty_iff j).mp hj
  have ⟨hT, hTlen, _, hTe⟩ := MATRIX_1.transpose_spec hM
  have hTw : MATRIX_1.width (MATRIX_1.transpose D M) = FINSEQ_1.len M :=
    th12 hM hlen_pos hw_pos
  have hjT : j ∈ RELAT_1.dom (MATRIX_1.transpose D M) := by
    rw [← FINSEQ_1.def3 hT.1.1, hTlen]; exact hj
  have ⟨hLD, hLlen, hLapp, _⟩ := MATRIX_1.Line_spec hT hjT
  have ⟨hCD, hClen, hCapp, _⟩ := MATRIX_1.Col_spec hM hj
  apply finseq_ext hLD.1 hCD.1 ((hLlen.trans hTw).trans hClen.symm)
  intro i hi
  rw [← FINSEQ_1.def3 hLD.1, hLlen] at hi
  have hiM : i ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM.1.1, ← hTw]; exact hi
  rw [hLapp i hi, hCapp i hiM]
  exact hTe j i ((ZFMISC_1.th87).mpr ⟨hiM, hj⟩)

/-- Mizar MATRIX_2:16: For i ∈ Seg (len M), M.i = Line(M, i). -/
theorem th16 {D M i : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M)
    (hi : i ∈ FINSEQ_1.Seg (FINSEQ_1.len M)) :
    FUNCT_1.apply M i = MATRIX_1.Line D M i :=
  th8 hM (by rw [← FINSEQ_1.def3 hM.1.1]; exact hi)

/-! ## Triangular matrices, DelCol, DelLine, Deleting (Def3–Def6) -/

/-- Mizar MATRIX_2:def 3: A matrix M over a ZeroStr is upper triangular if
    M*(i, j) = 0 for all [i, j] ∈ Indices M with i > j. -/
def isUpperTriangular (K : STRUCT_0.ZeroStr.{u}) (M : TarskiSet.{u}) : Prop :=
  ∀ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M → XXREAL_0.lt j i →
    MATRIX_1.entry M i j = K.ZeroF

/-- Mizar MATRIX_2:def 4: A matrix M over a ZeroStr is lower triangular if
    M*(i, j) = 0 for all [i, j] ∈ Indices M with i < j. -/
def isLowerTriangular (K : STRUCT_0.ZeroStr.{u}) (M : TarskiSet.{u}) : Prop :=
  ∀ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M → XXREAL_0.lt i j →
    MATRIX_1.entry M i j = K.ZeroF

/-- Registration: every diagonal matrix is upper triangular and lower triangular. -/
theorem diagonal_isUpperTriangular {K : STRUCT_0.ZeroStr.{u}} {M : TarskiSet.{u}}
    (hd : MATRIX_1.isDiagonal K M) : isUpperTriangular K M :=
  fun i j hij hlt => Classical.byContradiction fun hne => hlt.2 (hd i j hij hne).symm

theorem diagonal_isLowerTriangular {K : STRUCT_0.ZeroStr.{u}} {M : TarskiSet.{u}}
    (hd : MATRIX_1.isDiagonal K M) : isLowerTriangular K M :=
  fun i j hij hlt => Classical.byContradiction fun hne => hlt.2 (hd i j hij hne)

/-- Mizar MATRIX_2:def 5: DelCol(M, i) deletes column i from matrix M. -/
noncomputable def DelCol (D M i : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : MATRIX_1.isMatrix D M then
    Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural h.1.1)
      (fun k => FINSEQ_3.Del (MATRIX_1.Line D M k) i))
  else (∅ : TarskiSet.{u})

theorem DelCol_spec {D M i : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    MATRIX_1.isMatrix D (DelCol D M i) ∧
    FINSEQ_1.len (DelCol D M i) = FINSEQ_1.len M ∧
    (∀ k, k ∈ RELAT_1.dom M →
      FUNCT_1.apply (DelCol D M i) k = FINSEQ_3.Del (MATRIX_1.Line D M k) i) := by
  classical
  unfold DelCol
  rw [dite_eq_left hM]
  let N := Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hM.1.1)
    (fun k => FINSEQ_3.Del (MATRIX_1.Line D M k) i))
  have ⟨hNseq, hNlen, hNapp⟩ : FINSEQ_1.isFinSequence N ∧ FINSEQ_1.len N = FINSEQ_1.len M ∧
      ∀ k, k ∈ RELAT_1.dom N → FUNCT_1.apply N k = FINSEQ_3.Del (MATRIX_1.Line D M k) i :=
    Classical.choose_spec (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hM.1.1)
      (fun k => FINSEQ_3.Del (MATRIX_1.Line D M k) i))
  have hdomEq : RELAT_1.dom N = RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hNseq, ← FINSEQ_1.def3 hM.1.1, hNlen]
  have hNof : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) N := by
    refine ⟨hNseq, fun y hy => ?_⟩
    rcases (mem_rng_iff_apply hNseq.1).mp hy with ⟨k, hk, rfl⟩
    rw [hNapp k hk]
    have hkM : k ∈ RELAT_1.dom M := hdomEq ▸ hk
    have hLD := (MATRIX_1.Line_spec hM hkM).1
    exact (FINSEQ_1.def11 D _).mpr (FINSEQ_3.th105 hLD)
  have hNtab : MATRIX_1.isTabular N := by
    by_cases h0 : FINSEQ_1.len M = (∅ : TarskiSet.{u})
    · refine ⟨∅, ORDINAL1.empty_isNatural, fun x hx => ?_⟩
      rcases (mem_rng_iff_apply hNseq.1).mp hx with ⟨k, hk, _⟩
      rw [hdomEq, ← FINSEQ_1.def3 hM.1.1, h0, FINSEQ_1.seg_zero] at hk
      exact False.elim ((XBOOLE_0.empty_iff k).mp hk)
    · have hpos := nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hM.1.1) h0
      have h1M : FUNCT_3.one ∈ RELAT_1.dom M := by
        rw [← FINSEQ_1.def3 hM.1.1]
        exact one_mem_seg_of_pos (FINSEQ_1.len_isNatural hM.1.1) hpos
      have hL1 := MATRIX_1.Line_spec hM h1M
      have hD1 := FINSEQ_3.del_isFinSequence (i := i) hL1.1.1
      refine ⟨FINSEQ_1.len (FINSEQ_3.Del (MATRIX_1.Line D M FUNCT_3.one) i),
              FINSEQ_1.len_isNatural hD1, fun x hx => ?_⟩
      rcases (mem_rng_iff_apply hNseq.1).mp hx with ⟨k, hk, rfl⟩
      rw [hNapp k hk]
      have hkM : k ∈ RELAT_1.dom M := hdomEq ▸ hk
      have hLk := MATRIX_1.Line_spec hM hkM
      have hDk := FINSEQ_3.del_isFinSequence (i := i) hLk.1.1
      refine ⟨FINSEQ_3.Del (MATRIX_1.Line D M k) i, hDk, rfl, ?_⟩
      by_cases hi_in : i ∈ FINSEQ_1.Seg (MATRIX_1.width M)
      · have hi1 : i ∈ RELAT_1.dom (MATRIX_1.Line D M FUNCT_3.one) := by
          rw [← FINSEQ_1.def3 hL1.1.1, hL1.2.1]; exact hi_in
        have hik : i ∈ RELAT_1.dom (MATRIX_1.Line D M k) := by
          rw [← FINSEQ_1.def3 hLk.1.1, hLk.2.1]; exact hi_in
        obtain ⟨m1, hm1nat, hm1eq, hm1del⟩ := (FINSEQ_3.th104 hL1.1.1).1 hi1
        obtain ⟨mk, hmknat, hmkeq, hmkdel⟩ := (FINSEQ_3.th104 hLk.1.1).1 hik
        rw [hm1del, hmkdel]
        have haddEq : XCMPLX_0.add mk FUNCT_3.one = XCMPLX_0.add m1 FUNCT_3.one := by
          rw [← hmkeq, ← hm1eq, hLk.2.1, hL1.2.1]
        exact XCMPLX_1.th2 (nat_isComplex hmknat) (nat_isComplex hm1nat)
          (nat_isComplex one_isNatural) haddEq
      · have hi1 : i ∉ RELAT_1.dom (MATRIX_1.Line D M FUNCT_3.one) := by
          rw [← FINSEQ_1.def3 hL1.1.1, hL1.2.1]; exact hi_in
        have hik : i ∉ RELAT_1.dom (MATRIX_1.Line D M k) := by
          rw [← FINSEQ_1.def3 hLk.1.1, hLk.2.1]; exact hi_in
        rw [(FINSEQ_3.th104 hL1.1.1).2 hi1, (FINSEQ_3.th104 hLk.1.1).2 hik, hL1.2.1, hLk.2.1]
  exact ⟨⟨hNof, hNtab⟩, hNlen, fun k hk => hNapp k (hdomEq.symm ▸ hk)⟩

/-- Registration: DelLine(M, i) = FINSEQ_3.Del M i is a matrix over D. -/
noncomputable def DelLine (M i : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_3.Del M i

theorem DelLine_isMatrix {D M i : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    MATRIX_1.isMatrix D (DelLine M i) := by
  have hof : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) (FINSEQ_3.Del M i) :=
    FINSEQ_3.th105 hM.1
  rcases hM.2 with ⟨n, hn, htab⟩
  refine ⟨hof, ⟨n, hn, fun x hx => htab x (FINSEQ_3.th106 hM.1.1 x hx)⟩⟩

/-- Mizar MATRIX_2:def 6: Deleting(M, i, j) = DelCol(DelLine(M, i), j). -/
noncomputable def Deleting (D M i j : TarskiSet.{u}) : TarskiSet.{u} :=
  DelCol D (DelLine M i) j

theorem Deleting_isMatrix {D M i j : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    MATRIX_1.isMatrix D (Deleting D M i j) :=
  (DelCol_spec (DelLine_isMatrix hM)).1

/-! ## Permutational sets and Permutations n (Def7–Def9, Th17–Th19) -/

/-- Mizar MATRIX_2:def 7: A set P is permutational if there exists a natural n such that
    every element of P is a permutation of Seg n. -/
def isPermutational (P : TarskiSet.{u}) : Prop :=
  ∃ n, ORDINAL1.isNatural n ∧ ∀ x, x ∈ P → FUNCT_2.isPermutation x (FINSEQ_1.Seg n)

/-- Mizar MATRIX_2:17: For every natural n, there exists a nonempty permutational set
    of permutations of Seg n. -/
theorem th17 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ P, P ≠ (∅ : TarskiSet.{u}) ∧ isPermutational P ∧
      ∀ x, x ∈ P → FUNCT_2.isPermutation x (FINSEQ_1.Seg n) := by
  refine ⟨TARSKI.singleton (RELAT_1.id (FINSEQ_1.Seg n)),
          ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl),
          ⟨n, hn, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [(TARSKI.def1 _ _).mp hx]
    exact FUNCT_2.id_isPermutation (FINSEQ_1.Seg n)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact FUNCT_2.id_isPermutation (FINSEQ_1.Seg n)

/-- Mizar MATRIX_2:def 8: permLen P (len P) for a nonempty permutational set P. -/
noncomputable def permLen (P : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isPermutational P then Classical.choose h else (∅ : TarskiSet.{u})

theorem permLen_spec {P : TarskiSet.{u}} (hPne : P ≠ (∅ : TarskiSet.{u}))
    (hP : isPermutational P) :
    ORDINAL1.isNatural (permLen P) ∧
    (∀ x, x ∈ P → FUNCT_2.isPermutation x (FINSEQ_1.Seg (permLen P))) ∧
    (∀ n, ORDINAL1.isNatural n →
      (∀ x, x ∈ P → FUNCT_2.isPermutation x (FINSEQ_1.Seg n)) → permLen P = n) := by
  classical
  unfold permLen
  rw [dite_eq_left hP]
  have ⟨hnat, hall⟩ := Classical.choose_spec hP
  refine ⟨hnat, hall, fun n hn halln => ?_⟩
  rcases exists_mem_of_ne_empty hPne with ⟨x, hx⟩
  have h1 := hall x hx
  have h2 := halln x hx
  have hseg : FINSEQ_1.Seg (Classical.choose hP) = FINSEQ_1.Seg n :=
    (perm_dom h1).symm.trans (perm_dom h2)
  exact FINSEQ_1.th6 hnat hn hseg

/-- Mizar MATRIX_2:def 9: Permutations n is the set of all permutations of Seg n. -/
noncomputable def Permutations (n : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (FUNCT_2.Funcs (FINSEQ_1.Seg n) (FINSEQ_1.Seg n))
    (fun f => FUNCT_2.isPermutation f (FINSEQ_1.Seg n))

theorem mem_Permutations {n x : TarskiSet.{u}} :
    x ∈ Permutations n ↔ FUNCT_2.isPermutation x (FINSEQ_1.Seg n) := by
  unfold Permutations
  rw [mem_sep]
  constructor
  · exact fun h => h.2
  · intro hx
    refine ⟨?_, hx⟩
    exact (FUNCT_2.def2 (FINSEQ_1.Seg n) (FINSEQ_1.Seg n) x).mpr ⟨x, hx.1.1.1, rfl, perm_dom hx, perm_rng_sub hx⟩

theorem Permutations_nonempty (n : TarskiSet.{u}) :
    Permutations n ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem (mem_Permutations.mpr (FUNCT_2.id_isPermutation (FINSEQ_1.Seg n)))

theorem Permutations_isPermutational {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isPermutational (Permutations n) :=
  ⟨n, hn, fun _ hx => mem_Permutations.mp hx⟩

/-- Mizar MATRIX_2:18: len (Permutations n) = n. -/
theorem th18 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    permLen (Permutations n) = n :=
  (permLen_spec (Permutations_nonempty n) (Permutations_isPermutational hn)).2.2 n hn
    (fun _ hx => mem_Permutations.mp hx)

/-- Mizar MATRIX_2:19: Permutations 1 = {idseq 1}. -/
theorem th19 : Permutations FUNCT_3.one = TARSKI.singleton (FINSEQ_2.idseq FUNCT_3.one) := by
  have hid_eq : FINSEQ_2.idseq FUNCT_3.one = RELAT_1.id (FINSEQ_1.Seg FUNCT_3.one) := rfl
  apply TARSKI.extensionality
  intro x
  rw [mem_Permutations, TARSKI.def1, hid_eq]
  constructor
  · intro hx
    have hid := FUNCT_2.id_isPermutation (FINSEQ_1.Seg FUNCT_3.one)
    apply func_eq_of_dom_eq hx.1.1.1 hid.1.1.1 ((perm_dom hx).trans (perm_dom hid).symm)
    intro k hk
    rw [perm_dom hx, FINSEQ_1.th2.1, TARSKI.def1] at hk
    subst hk
    have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg FUNCT_3.one := by
      rw [FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
    have happ_mem : FUNCT_1.apply x FUNCT_3.one ∈ FINSEQ_1.Seg FUNCT_3.one :=
      perm_rng_sub hx _ ((mem_rng_iff_apply hx.1.1.1).mpr ⟨FUNCT_3.one, (perm_dom hx).symm ▸ h1seg, rfl⟩)
    rw [FINSEQ_1.th2.1, TARSKI.def1] at happ_mem
    rw [happ_mem, FUNCT_1.th18 h1seg]
  · rintro rfl
    exact FUNCT_2.id_isPermutation (FINSEQ_1.Seg FUNCT_3.one)

/-! ## Symmetric Group Group_of_Perm n (Def10, Th20–Th24) -/

/-- Composition binary operation on Permutations n: (p, q) ↦ RELAT_1.comp p q. -/
noncomputable def permMult (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (Permutations n) (Permutations n))
    (fun z => RELAT_1.comp (XTUPLE_0.fst z) (XTUPLE_0.snd z)))

theorem permMult_isBinOp (n : TarskiSet.{u}) :
    BINOP_1.isBinOp (permMult n) (Permutations n) ∧
    ∀ p q, p ∈ Permutations n → q ∈ Permutations n →
      FUNCT_1.apply (permMult n) (TARSKI.pair p q) = RELAT_1.comp p q := by
  have ⟨hfn, hdom, happ⟩ : FUNCT_1.isFunction (permMult n) ∧
      RELAT_1.dom (permMult n) = ZFMISC_1.product (Permutations n) (Permutations n) ∧
      ∀ z, z ∈ ZFMISC_1.product (Permutations n) (Permutations n) →
        FUNCT_1.apply (permMult n) z = RELAT_1.comp (XTUPLE_0.fst z) (XTUPLE_0.snd z) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda
      (ZFMISC_1.product (Permutations n) (Permutations n))
      (fun z => RELAT_1.comp (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  have hrng : RELAT_1.rng (permMult n) ⊆ Permutations n := by
    intro y hy
    rcases (mem_rng_iff_apply hfn).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rw [happ z hz]
    rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨p, q, hp, hq, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact mem_Permutations.mpr (comp_isPermutation (mem_Permutations.mp hp) (mem_Permutations.mp hq))
  have hbin : BINOP_1.isBinOp (permMult n) (Permutations n) :=
    FUNCT_2.functionOf_of hfn hdom hrng
  refine ⟨hbin, fun p q hp hq => ?_⟩
  have hz : TARSKI.pair p q ∈ ZFMISC_1.product (Permutations n) (Permutations n) :=
    (ZFMISC_1.th87).mpr ⟨hp, hq⟩
  have happ' := happ (TARSKI.pair p q) hz
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at happ'
  exact happ'

/-- Mizar MATRIX_2:def 10: Group_of_Perm n = multMagma(# Permutations n, permMult n #). -/
noncomputable def Group_of_Perm (n : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  { carrier := Permutations n, multF := permMult n, multF_binOp := (permMult_isBinOp n).1 }

/-- Mizar MATRIX_2:20: idseq n ∈ Group_of_Perm n. -/
theorem th20 (n : TarskiSet.{u}) :
    FINSEQ_2.idseq n ∈ (Group_of_Perm n).carrier :=
  mem_Permutations.mpr (FUNCT_2.id_isPermutation (FINSEQ_1.Seg n))

/-- Mizar MATRIX_2:21: In Group_of_Perm n, p * idseq n = p and idseq n * p = p. -/
theorem th21 {n p : TarskiSet.{u}} (hp : p ∈ (Group_of_Perm n).carrier) :
    ALGSTR_0.mul (Group_of_Perm n) p (FINSEQ_2.idseq n) = p ∧
    ALGSTR_0.mul (Group_of_Perm n) (FINSEQ_2.idseq n) p = p := by
  have ⟨_, hmul⟩ := permMult_isBinOp n
  have hp' : p ∈ Permutations n := hp
  have hid : FINSEQ_2.idseq n ∈ Permutations n := th20 n
  have hperm := mem_Permutations.mp hp'
  have hidp := FUNCT_2.id_isPermutation (FINSEQ_1.Seg n)
  change FUNCT_1.apply (permMult n) (TARSKI.pair p (FINSEQ_2.idseq n)) = p ∧
         FUNCT_1.apply (permMult n) (TARSKI.pair (FINSEQ_2.idseq n) p) = p
  rw [hmul p _ hp' hid, hmul _ p hid hp']
  have hid_eq : FINSEQ_2.idseq n = RELAT_1.id (FINSEQ_1.Seg n) := rfl
  rw [hid_eq]
  refine ⟨?_, ?_⟩
  · have hcomp := comp_isPermutation hperm hidp
    apply func_eq_of_dom_eq hcomp.1.1.1 hperm.1.1.1 ((perm_dom hcomp).trans (perm_dom hperm).symm)
    intro k hk
    have hk_seg : k ∈ FINSEQ_1.Seg n := perm_dom hcomp ▸ hk
    have hk_dom : k ∈ RELAT_1.dom p := (perm_dom hperm).symm ▸ hk_seg
    rw [FUNCT_1.th13 hperm.1.1.1.2 hidp.1.1.1.2 hk_dom]
    have hpk : FUNCT_1.apply p k ∈ FINSEQ_1.Seg n :=
      perm_rng_sub hperm _ ((mem_rng_iff_apply hperm.1.1.1).mpr ⟨k, hk_dom, rfl⟩)
    exact FUNCT_1.th18 hpk
  · have hcomp := comp_isPermutation hidp hperm
    apply func_eq_of_dom_eq hcomp.1.1.1 hperm.1.1.1 ((perm_dom hcomp).trans (perm_dom hperm).symm)
    intro k hk
    have hk_seg : k ∈ FINSEQ_1.Seg n := perm_dom hcomp ▸ hk
    have hk_id : k ∈ RELAT_1.dom (RELAT_1.id (FINSEQ_1.Seg n)) := (perm_dom hidp).symm ▸ hk_seg
    rw [FUNCT_1.th13 hidp.1.1.1.2 hperm.1.1.1.2 hk_id]
    rw [FUNCT_1.th18 hk_seg]

/-- Mizar MATRIX_2:22: In Group_of_Perm n, every p has inverse p⁻¹ with
    p * p⁻¹ = idseq n and p⁻¹ * p = idseq n. -/
theorem th22 {n p : TarskiSet.{u}} (hp : p ∈ (Group_of_Perm n).carrier) :
    RELAT_1.converse p ∈ (Group_of_Perm n).carrier ∧
    ALGSTR_0.mul (Group_of_Perm n) p (RELAT_1.converse p) = FINSEQ_2.idseq n ∧
    ALGSTR_0.mul (Group_of_Perm n) (RELAT_1.converse p) p = FINSEQ_2.idseq n := by
  have ⟨_, hmul⟩ := permMult_isBinOp n
  have hp' : p ∈ Permutations n := hp
  have hperm := mem_Permutations.mp hp'
  have hinv_perm : FUNCT_2.isPermutation (RELAT_1.converse p) (FINSEQ_1.Seg n) :=
    FUNCT_2.inv_isPermutation hperm
  have hinv : RELAT_1.converse p ∈ Permutations n := mem_Permutations.mpr hinv_perm
  refine ⟨hinv, ?_, ?_⟩
  · change FUNCT_1.apply (permMult n) (TARSKI.pair p (RELAT_1.converse p)) = FINSEQ_2.idseq n
    rw [hmul p _ hp' hinv]
    exact (FUNCT_2.th61 hperm).1
  · change FUNCT_1.apply (permMult n) (TARSKI.pair (RELAT_1.converse p) p) = FINSEQ_2.idseq n
    rw [hmul _ p hinv hp']
    exact (FUNCT_2.th61 hperm).2

/-- Registration: Group_of_Perm n is a Group (nonempty, Group-like, associative). -/
theorem Group_of_Perm_isGroup (n : TarskiSet.{u}) :
    GROUP_1.isGroup (Group_of_Perm n) := by
  have ⟨_, hmul⟩ := permMult_isBinOp n
  have hne : ¬ XBOOLE_0.isEmpty (Group_of_Perm n).carrier := fun h => h ⟨_, th20 n⟩
  refine ⟨Permutations_nonempty n, ?_, ?_⟩
  · refine ⟨FINSEQ_2.idseq n, SUBSET_1.isElement_of (th20 n), fun x hx => ?_⟩
    have hx' : x ∈ (Group_of_Perm n).carrier := SUBSET_1.isElement_mem hne hx
    have ⟨h1, h2⟩ := th21 hx'
    have ⟨hinv, hi1, hi2⟩ := th22 hx'
    exact ⟨h1, h2, ⟨RELAT_1.converse x, SUBSET_1.isElement_of hinv, hi1, hi2⟩⟩
  · intro x y z hx hy hz
    have hx' : x ∈ Permutations n := SUBSET_1.isElement_mem hne hx
    have hy' : y ∈ Permutations n := SUBSET_1.isElement_mem hne hy
    have hz' : z ∈ Permutations n := SUBSET_1.isElement_mem hne hz
    have hxy : RELAT_1.comp x y ∈ Permutations n :=
      mem_Permutations.mpr (comp_isPermutation (mem_Permutations.mp hx') (mem_Permutations.mp hy'))
    have hyz : RELAT_1.comp y z ∈ Permutations n :=
      mem_Permutations.mpr (comp_isPermutation (mem_Permutations.mp hy') (mem_Permutations.mp hz'))
    change FUNCT_1.apply (permMult n) (TARSKI.pair (FUNCT_1.apply (permMult n) (TARSKI.pair x y)) z) =
           FUNCT_1.apply (permMult n) (TARSKI.pair x (FUNCT_1.apply (permMult n) (TARSKI.pair y z)))
    rw [hmul x y hx' hy', hmul _ z hxy hz', hmul y z hy' hz', hmul x _ hx' hyz]
    exact RELAT_1.th36

/-- Mizar MATRIX_2:23: Associativity of Group_of_Perm n. -/
theorem th23 (n : TarskiSet.{u}) :
    GROUP_1.isAssociative (Group_of_Perm n) :=
  (Group_of_Perm_isGroup n).2.2

/-- Mizar MATRIX_2:24: idseq n = 1_(Group_of_Perm n). -/
theorem th24 (n : TarskiSet.{u}) :
    FINSEQ_2.idseq n = GROUP_1.oneG (Group_of_Perm n) :=
  GROUP_1.th4 (GROUP_1.isGroupLike_isUnital (Group_of_Perm_isGroup n).2.1)
    (SUBSET_1.isElement_of (th20 n))
    (fun _ hx => th21 (SUBSET_1.isElement_mem (fun h => h ⟨_, th20 n⟩) hx))

/-! ## Transpositions, Even Permutations, -(x, p), FinOmega, and Finiteness (Def11–Def14, Th25–Th26) -/

/-- Mizar MATRIX_2:def 11: A permutation p of Seg n is a transposition if there exist
    distinct i, j ∈ dom p such that p(i) = j, p(j) = i, and p(k) = k for all
    k ∈ dom p \ {i, j}. -/
def isBeingTransposition (p : TarskiSet.{u}) : Prop :=
  ∃ i j, i ∈ RELAT_1.dom p ∧ j ∈ RELAT_1.dom p ∧ i ≠ j ∧
    FUNCT_1.apply p i = j ∧ FUNCT_1.apply p j = i ∧
    ∀ k, k ∈ RELAT_1.dom p → k ≠ i → k ≠ j → FUNCT_1.apply p k = k

/-- Mizar MATRIX_2:def 12: A permutation p ∈ Permutations n is even if it is the product
    in Group_of_Perm n of an even-length finite sequence of transpositions. -/
def isEven (n p : TarskiSet.{u}) : Prop :=
  ∃ l, FINSEQ_1.isFinSequenceOf (Group_of_Perm n).carrier l ∧
    INT_1.intMod (FINSEQ_1.len l) CARD_1.num2 = (∅ : TarskiSet.{u}) ∧
    GROUP_4.Product (Group_of_Perm n) l = p ∧
    ∀ i, i ∈ RELAT_1.dom l → isBeingTransposition (FUNCT_1.apply l i)

private theorem add_zero_left_complex {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) a = a := by
  have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := nat_isReal ORDINAL1.empty_isNatural
  have h0c : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XCMPLX_0.real_isComplex h0r
  rw [XCMPLX_0.add_comm h0c ha]
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0r h0r,
      ARYTM_0.th11 hr h0r rfl, ARYTM_0.th11 hs h0r rfl]

private theorem zero_mul_complex {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    XCMPLX_0.mul (∅ : TarskiSet.{u}) c = (∅ : TarskiSet.{u}) := by
  have h0c : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := nat_isComplex ORDINAL1.empty_isNatural
  have hmc : XCMPLX_0.isComplex (XCMPLX_0.mul (∅ : TarskiSet.{u}) c) := XCMPLX_0.mul_isComplex h0c hc
  have h1 : XCMPLX_0.add (XCMPLX_0.mul (∅ : TarskiSet.{u}) c) (XCMPLX_0.mul (∅ : TarskiSet.{u}) c) =
      XCMPLX_0.add (∅ : TarskiSet.{u}) (XCMPLX_0.mul (∅ : TarskiSet.{u}) c) := by
    rw [XCMPLX_0.mul_comm h0c hc, ← XCMPLX_1.th8 hc h0c h0c,
        add_zero_left_complex h0c, ← XCMPLX_0.mul_comm h0c hc, add_zero_left_complex hmc]
  exact XCMPLX_1.th2 hmc h0c hmc h1

private theorem intMod_zero_left {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    INT_1.intMod (∅ : TarskiSet.{u}) x = (∅ : TarskiSet.{u}) := by
  by_cases h : x = (∅ : TarskiSet.{u})
  · rw [h]; exact INT_1.def10_zero _
  · rw [INT_1.def10_ne h, INT_1.def9, XCMPLX_0.def9]
    have hinv : XCMPLX_0.isComplex (XCMPLX_0.inv x) := XCMPLX_0.inv_isComplex hx
    rw [zero_mul_complex hinv]
    have hfl : INT_1.floor (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
      (INT_1.th25 (nat_isReal ORDINAL1.empty_isNatural)).mpr INT_1.zero_isInteger
    rw [hfl, zero_mul_complex hx]
    exact XCMPLX_1.th14 (nat_isComplex ORDINAL1.empty_isNatural)

/-- Mizar MATRIX_2:25: id (Seg n) is an even permutation. -/
theorem th25 (n : TarskiSet.{u}) : isEven n (RELAT_1.id (FINSEQ_1.Seg n)) := by
  have hEmpty_seq : FINSEQ_1.isFinSequenceOf (Group_of_Perm n).carrier (∅ : TarskiSet.{u}) := by
    refine ⟨FINSEQ_1.empty_isFinSequence, fun y hy => ?_⟩
    rw [RELAT_1.th38.2] at hy
    exact False.elim ((XBOOLE_0.empty_iff y).mp hy)
  have hlen0 : FINSEQ_1.len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := FINSEQ_1.len_empty
  have hG := Group_of_Perm_isGroup n
  have hprod0 : GROUP_4.Product (Group_of_Perm n) (∅ : TarskiSet.{u}) =
      GROUP_1.oneG (Group_of_Perm n) :=
    GROUP_4.th8 hG
  refine ⟨∅, hEmpty_seq, by rw [hlen0]; exact intMod_zero_left (nat_isComplex two_isNatural), ?_, ?_⟩
  · rw [hprod0, ← th24 n]; rfl
  · intro i hi
    rw [RELAT_1.th38.1] at hi
    exact False.elim ((XBOOLE_0.empty_iff i).mp hi)

/-- Mizar MATRIX_2:def 13: signedElem K n x p (-(x, p)) is x if p is even,
    and -x otherwise, for an element x of an AddGroup K. -/
noncomputable def signedElem (K : ALGSTR_0.AddLoopStr.{u}) (n x p : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if isEven n p then x else ALGSTR_0.neg K x

/-- Mizar MATRIX_2:def 14: FinOmega X = X viewed as an element of Fin X when X is finite. -/
def FinOmega (X : TarskiSet.{u}) : TarskiSet.{u} := X

theorem FinOmega_mem_Fin {X : TarskiSet.{u}} (hfin : FINSET_1.isFinite X) :
    FinOmega X ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X X).mpr ⟨fun _ hx => hx, hfin⟩

/-- Mizar MATRIX_2:26: Permutations n is finite for every natural n. -/
theorem th26 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (Permutations n) := by
  have hSegFin : FINSET_1.isFinite (FINSEQ_1.Seg n) := FINSEQ_1.seg_isFinite hn
  have hProdFin : FINSET_1.isFinite
      (ZFMISC_1.product (FINSEQ_1.Seg n) (FINSEQ_1.Seg n)) :=
    FINSET_1.product_isFinite hSegFin hSegFin
  have hPowFin : FINSET_1.isFinite
      (ZFMISC_1.bool (ZFMISC_1.product (FINSEQ_1.Seg n) (FINSEQ_1.Seg n))) :=
    FINSET_1.bool_isFinite hProdFin
  refine FINSET_1.th1 (fun f hf => ?_) hPowFin
  have hperm := mem_Permutations.mp hf
  exact (ZFMISC_1.def1 _ _).mpr hperm.1.1.2

end MATRIX_2





