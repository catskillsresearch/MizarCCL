module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_6
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1

/-!
# MizarCCL.MATRIX_1 — Matrices: Abelian Group of Matrices

Formalization of Mizar MML article MATRIX_1 (Katarzyna Jankowska, 1991):
tabular finite sequences, matrices over an arbitrary set D, matrix width,
indices, entries M*(i,j), matrix lambda and existence schemes (MatrixLambda,
MatrixEx), transpose M@, rows Line(M,i) and columns Col(M,i),
n-Matrices_over K, zero/identity matrices, negation, addition, diagonal
matrices, the Abelian group n-G_Matrix_over F, and Values M with its
finiteness and cardinality bound card (Values M) ≤ len M * width M.
-/

@[expose] public section

namespace MATRIX_1

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem one_eq_succ_empty : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality
  intro x
  rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨fun hx => Or.inr hx,
         fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id⟩

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_empty]
  exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  change ORDINAL1.isNatural (ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u})))
  exact ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.th19 n hn

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, ?_⟩
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

private theorem nat_pos_iff_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.lt (∅ : TarskiSet.{u}) n ↔ n ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hlt h0; subst h0; exact hlt.2 rfl
  · intro hne
    exact ⟨NAT_1.th2 hn, fun h => hne h.symm⟩

private theorem mem_rng_iff_apply {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.rng f ↔ ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := by
  rw [FUNCT_1.def3 hf.2]
  exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩⟩

private theorem mem_prod_elim {A B p : TarskiSet.{u}} (hp : p ∈ ZFMISC_1.product A B) :
    ∃ a b, a ∈ A ∧ b ∈ B ∧ p = TARSKI.pair a b :=
  (ZFMISC_1.def2 A B p).mp hp

private theorem finSeq_of_finSeqs_mem {D p : TarskiSet.{u}} :
    p ∈ FINSEQ_1.finSeqs D ↔ FINSEQ_1.isFinSequenceOf D p :=
  FINSEQ_1.def11 D p

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x := by
  have hseq := FINSEQ_1.singletonSeq_isFinSequence x
  have h40 := (FINSEQ_1.th40 hseq).mp rfl
  apply TARSKI.extensionality
  intro y
  rw [mem_rng_iff_apply hseq.1, ← FINSEQ_1.def3 hseq, h40.1, FINSEQ_1.th2.1, TARSKI.def1]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [(TARSKI.def1 _ k).mp hk, h40.2]
  · rintro rfl
    exact ⟨FUNCT_3.one, (TARSKI.def1 _ _).mpr rfl, h40.2⟩

private theorem finSeq_isFinite_rng {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSET_1.isFinite (RELAT_1.rng p) :=
  (FINSEQ_1.th52 (RELAT_1.rng p)).mpr ⟨p, hp, rfl⟩

private theorem one_mem_seg_of_pos {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n) :
    FUNCT_3.one ∈ FINSEQ_1.Seg n := by
  rw [FINSEQ_1.th1 one_isNatural]
  refine ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), ?_⟩
  let p := FINSEQ_2.constSeq n (∅ : TarskiSet.{u})
  have hp : FINSEQ_1.isFinSequence p := FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})
  have hlen : FINSEQ_1.len p = n := FINSEQ_2.constSeq_len hn (∅ : TarskiSet.{u})
  have hpne : p ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have h0' : n = (∅ : TarskiSet.{u}) := by rw [← hlen, h0, FINSEQ_1.len_empty]
    exact hpos.2 h0'.symm
  exact hlen ▸ (FINSEQ_1.th20 hp).mp hpne

-- ============================================================================
-- Tabular Finite Sequences (Def1, Th1..Th9)
-- ============================================================================

/-- Mizar MATRIX_1:def 1: a FinSequence-yielding FinSequence x is tabular if all
    FinSequences in rng x have the same length n. -/
def isTabular (x : TarskiSet.{u}) : Prop :=
  ∃ n, ORDINAL1.isNatural n ∧ ∀ s, s ∈ RELAT_1.rng x →
    ∃ s', FINSEQ_1.isFinSequence s' ∧ s' = s ∧ FINSEQ_1.len s' = n

/-- Mizar MATRIX_1:1: x is tabular ↔ ∃ n : Nat, ∀ s ∈ rng x, len s = n. -/
theorem th1 {x : TarskiSet.{u}} :
    isTabular x ↔ ∃ n, ORDINAL1.isNatural n ∧ ∀ s, s ∈ RELAT_1.rng x →
      ∃ s', FINSEQ_1.isFinSequence s' ∧ s' = s ∧ FINSEQ_1.len s' = n :=
  Iff.rfl

/-- Mizar MATRIX_1:5: ∅ is tabular. -/
theorem th5 : isTabular (∅ : TarskiSet.{u}) :=
  ⟨∅, ORDINAL1.empty_isNatural, fun _ hx => by
    rw [RELAT_1.th38.2] at hx
    exact False.elim ((XBOOLE_0.empty_iff _).mp hx)⟩

/-- Mizar MATRIX_1 registration 1: existence of a tabular FinSequence. -/
theorem tabular_exists : ∃ x : TarskiSet.{u}, FINSEQ_1.isFinSequence x ∧ isTabular x :=
  ⟨∅, FINSEQ_1.empty_isFinSequence, th5⟩

/-- Mizar MATRIX_1:2: <*s*> is tabular for any FinSequence s. -/
theorem th2 {s : TarskiSet.{u}} (hs : FINSEQ_1.isFinSequence s) :
    isTabular (FINSEQ_1.singletonSeq s) := by
  refine ⟨FINSEQ_1.len s, FINSEQ_1.len_isNatural hs, fun x hx => ?_⟩
  rw [rng_singletonSeq, TARSKI.def1] at hx
  exact ⟨s, hs, hx.symm, rfl⟩

/-- Mizar MATRIX_1:3: m |-> (n |-> x) is tabular. -/
theorem th3 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (x : TarskiSet.{u}) :
    isTabular (FINSEQ_2.constSeq m (FINSEQ_2.constSeq n x)) := by
  refine ⟨n, hn, fun y hy => ?_⟩
  have hseq := FINSEQ_2.constSeq_isFinSequence hm (FINSEQ_2.constSeq n x)
  rcases (mem_rng_iff_apply hseq.1).mp hy with ⟨k, hk, rfl⟩
  rw [← FINSEQ_1.def3 hseq, FINSEQ_2.constSeq_len hm] at hk
  rw [FINSEQ_2.th57 hk]
  exact ⟨FINSEQ_2.constSeq n x, FINSEQ_2.constSeq_isFinSequence hn x, rfl, FINSEQ_2.constSeq_len hn x⟩

/-- Mizar MATRIX_1:4: <*s1, s2*> is tabular when len s1 = n ∧ len s2 = n. -/
theorem th4 {n s1 s2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hs1 : FINSEQ_1.isFinSequence s1) (hs2 : FINSEQ_1.isFinSequence s2)
    (h1 : FINSEQ_1.len s1 = n) (h2 : FINSEQ_1.len s2 = n) :
    isTabular (FINSEQ_1.pairSeq s1 s2) := by
  refine ⟨n, hn, fun x hx => ?_⟩
  have hseq := FINSEQ_1.pairSeq_isFinSequence s1 s2
  have h44 := (FINSEQ_1.th44 hseq).mp rfl
  rcases (mem_rng_iff_apply hseq.1).mp hx with ⟨k, hk, rfl⟩
  rw [← FINSEQ_1.def3 hseq, h44.1, FINSEQ_1.th2.2, TARSKI.def2] at hk
  rcases hk with rfl | rfl
  · rw [h44.2.1]; exact ⟨s1, hs1, rfl, h1⟩
  · rw [h44.2.2]; exact ⟨s2, hs2, rfl, h2⟩

/-- Mizar MATRIX_1:6: <*<*x*>*> is tabular. -/
theorem th6 (x : TarskiSet.{u}) :
    isTabular (FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq x)) :=
  th2 (FINSEQ_1.singletonSeq_isFinSequence x)

/-- Mizar MATRIX_1:7: <*<*x1, x2*>*> is tabular. -/
theorem th7 (x1 x2 : TarskiSet.{u}) :
    isTabular (FINSEQ_1.singletonSeq (FINSEQ_1.pairSeq x1 x2)) :=
  th2 (FINSEQ_1.pairSeq_isFinSequence x1 x2)

/-- Mizar MATRIX_1:8: <*<*x1*>, <*x2*>*> is tabular. -/
theorem th8 (x1 x2 : TarskiSet.{u}) :
    isTabular (FINSEQ_1.pairSeq (FINSEQ_1.singletonSeq x1) (FINSEQ_1.singletonSeq x2)) := by
  have h1 := FINSEQ_1.singletonSeq_isFinSequence x1
  have h2 := FINSEQ_1.singletonSeq_isFinSequence x2
  exact th4 one_isNatural h1 h2 ((FINSEQ_1.th40 h1).mp rfl).1 ((FINSEQ_1.th40 h2).mp rfl).1

/-- Mizar MATRIX_1:9: <*<*x1, x2*>, <*y1, y2*>*> is tabular. -/
theorem th9 (x1 x2 y1 y2 : TarskiSet.{u}) :
    isTabular (FINSEQ_1.pairSeq (FINSEQ_1.pairSeq x1 x2) (FINSEQ_1.pairSeq y1 y2)) := by
  have h1 := FINSEQ_1.pairSeq_isFinSequence x1 x2
  have h2 := FINSEQ_1.pairSeq_isFinSequence y1 y2
  exact th4 two_isNatural h1 h2 ((FINSEQ_1.th44 h1).mp rfl).1 ((FINSEQ_1.th44 h2).mp rfl).1

-- ============================================================================
-- Matrices over D and Matrix of m, n, D (Def2, Th10..Th19)
-- ============================================================================

/-- Mizar MATRIX_1 mode Matrix of D: tabular FinSequence of D*. -/
def isMatrix (D M : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M ∧ isTabular M

/-- Mizar MATRIX_1 registration 2: existence of a Matrix of D (empty matrix). -/
theorem matrix_exists (D : TarskiSet.{u}) : ∃ M, isMatrix D M :=
  ⟨∅, FINSEQ_1.emptySeq_isFinSequenceOf (FINSEQ_1.finSeqs D), th5⟩

/-- Mizar MATRIX_1 registration 3: for non empty D, existence of a non empty Matrix of D. -/
theorem nonempty_matrix_exists {D : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u})) :
    ∃ M, isMatrix D M ∧ M ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hD with ⟨d, hd⟩
  let s := FINSEQ_1.singletonSeq d
  have hs : FINSEQ_1.isFinSequenceOf D s := by
    refine ⟨FINSEQ_1.singletonSeq_isFinSequence d, fun y hy => ?_⟩
    rw [rng_singletonSeq, TARSKI.def1] at hy
    exact hy ▸ hd
  let M := FINSEQ_1.singletonSeq s
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M := by
    refine ⟨FINSEQ_1.singletonSeq_isFinSequence s, fun y hy => ?_⟩
    rw [rng_singletonSeq, TARSKI.def1] at hy
    exact hy ▸ finSeq_of_finSeqs_mem.mpr hs
  have hne : M ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have h40 : FINSEQ_1.len M = FUNCT_3.one :=
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence s)).mp rfl).1
    rw [h0, FINSEQ_1.len_empty] at h40
    exact zero_lt_one.2 h40
  exact ⟨M, ⟨hMseq, th2 hs.1⟩, hne⟩

/-- Mizar MATRIX_1:def 2: M is a Matrix of m, n, D if M is a Matrix of D,
    len M = m, and every FinSequence p of D in rng M has len p = n. -/
def isMatrixOf (m n D M : TarskiSet.{u}) : Prop :=
  isMatrix D M ∧ FINSEQ_1.len M = m ∧
    ∀ p, FINSEQ_1.isFinSequenceOf D p → p ∈ RELAT_1.rng M → FINSEQ_1.len p = n

/-- Mizar MATRIX_1:10: for a ∈ D, m |-> (n |-> a) is a Matrix of m, n, D. -/
theorem th10 {D m n a : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (ha : a ∈ D) :
    isMatrixOf m n D (FINSEQ_2.constSeq m (FINSEQ_2.constSeq n a)) := by
  have hna : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq n a) := FINSEQ_2.th63 hn ha
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D)
      (FINSEQ_2.constSeq m (FINSEQ_2.constSeq n a)) :=
    FINSEQ_2.th63 hm (finSeq_of_finSeqs_mem.mpr hna)
  refine ⟨⟨hMseq, th3 hm hn a⟩, FINSEQ_2.constSeq_len hm _, fun p _ hp => ?_⟩
  rcases (mem_rng_iff_apply hMseq.1.1).mp hp with ⟨k, hk, heq⟩
  rw [← FINSEQ_1.def3 hMseq.1, FINSEQ_2.constSeq_len hm] at hk
  rw [FINSEQ_2.th57 hk] at heq
  rw [← heq]
  exact FINSEQ_2.constSeq_len hn a

/-- Mizar MATRIX_1:11: for p : FinSequence of D, <*p*> is Matrix of 1, len p, D. -/
theorem th11 {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) :
    isMatrixOf FUNCT_3.one (FINSEQ_1.len p) D (FINSEQ_1.singletonSeq p) := by
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) (FINSEQ_1.singletonSeq p) := by
    refine ⟨FINSEQ_1.singletonSeq_isFinSequence p, fun y hy => ?_⟩
    rw [rng_singletonSeq, TARSKI.def1] at hy
    exact hy ▸ finSeq_of_finSeqs_mem.mpr hp
  refine ⟨⟨hMseq, th2 hp.1⟩, ((FINSEQ_1.th40 hMseq.1).mp rfl).1, fun q _ hq => ?_⟩
  rw [rng_singletonSeq, TARSKI.def1] at hq
  rw [hq]

/-- Mizar MATRIX_1:12: for p, q : FinSequence of D of length n, <*p, q*> is Matrix of 2, n, D. -/
theorem th12 {D n p q : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q)
    (hlenp : FINSEQ_1.len p = n) (hlenq : FINSEQ_1.len q = n) :
    isMatrixOf CARD_1.num2 n D (FINSEQ_1.pairSeq p q) := by
  have hMseq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) (FINSEQ_1.pairSeq p q) :=
    FINSEQ_2.th13 (finSeq_of_finSeqs_mem.mpr hp) (finSeq_of_finSeqs_mem.mpr hq)
  have h44 := (FINSEQ_1.th44 hMseq.1).mp rfl
  refine ⟨⟨hMseq, th4 hn hp.1 hq.1 hlenp hlenq⟩, h44.1, fun r _ hr => ?_⟩
  rcases (mem_rng_iff_apply hMseq.1.1).mp hr with ⟨k, hk, heq⟩
  rw [← FINSEQ_1.def3 hMseq.1, h44.1, FINSEQ_1.th2.2, TARSKI.def2] at hk
  rcases hk with rfl | rfl
  · rw [h44.2.1] at heq; rw [← heq]; exact hlenp
  · rw [h44.2.2] at heq; rw [← heq]; exact hlenq

/-- Mizar MATRIX_1:13: ∅ is Matrix of 0, m, D for any natural m. -/
theorem th13 {D m : TarskiSet.{u}} :
    isMatrixOf (∅ : TarskiSet.{u}) m D (∅ : TarskiSet.{u}) :=
  ⟨⟨FINSEQ_1.emptySeq_isFinSequenceOf _, th5⟩, FINSEQ_1.len_empty, fun _ _ hp => by
    rw [RELAT_1.th38.2] at hp
    exact False.elim ((XBOOLE_0.empty_iff _).mp hp)⟩

/-- Mizar MATRIX_1:14: for x ∈ D, <*<*x*>*> is Matrix of 1, 1, D. -/
theorem th14 {D x : TarskiSet.{u}} (hx : x ∈ D) :
    isMatrixOf FUNCT_3.one FUNCT_3.one D (FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq x)) := by
  have h1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
    refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, fun y hy => ?_⟩
    rw [rng_singletonSeq, TARSKI.def1] at hy
    exact hy ▸ hx
  have h := th11 h1
  rwa [((FINSEQ_1.th40 h1.1).mp rfl).1] at h

/-- Mizar MATRIX_1:15: for x1, x2 ∈ D, <*<*x1, x2*>*> is Matrix of 1, 2, D. -/
theorem th15 {D x1 x2 : TarskiSet.{u}} (h1 : x1 ∈ D) (h2 : x2 ∈ D) :
    isMatrixOf FUNCT_3.one CARD_1.num2 D (FINSEQ_1.singletonSeq (FINSEQ_1.pairSeq x1 x2)) := by
  have hp : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq x1 x2) := FINSEQ_2.th13 h1 h2
  have h := th11 hp
  rwa [((FINSEQ_1.th44 hp.1).mp rfl).1] at h

/-- Mizar MATRIX_1:16: for x1, x2 ∈ D, <*<*x1*>, <*x2*>*> is Matrix of 2, 1, D. -/
theorem th16 {D x1 x2 : TarskiSet.{u}} (h1 : x1 ∈ D) (h2 : x2 ∈ D) :
    isMatrixOf CARD_1.num2 FUNCT_3.one D
      (FINSEQ_1.pairSeq (FINSEQ_1.singletonSeq x1) (FINSEQ_1.singletonSeq x2)) := by
  have hs1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x1) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence x1, fun y hy => by
      rw [rng_singletonSeq, TARSKI.def1] at hy; exact hy ▸ h1⟩
  have hs2 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x2) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence x2, fun y hy => by
      rw [rng_singletonSeq, TARSKI.def1] at hy; exact hy ▸ h2⟩
  exact th12 one_isNatural hs1 hs2 ((FINSEQ_1.th40 hs1.1).mp rfl).1 ((FINSEQ_1.th40 hs2.1).mp rfl).1

/-- Mizar MATRIX_1:17: for x1, x2, y1, y2 ∈ D, <*<*x1, x2*>, <*y1, y2*>*> is Matrix of 2, 2, D. -/
theorem th17 {D x1 x2 y1 y2 : TarskiSet.{u}} (hx1 : x1 ∈ D) (hx2 : x2 ∈ D)
    (hy1 : y1 ∈ D) (hy2 : y2 ∈ D) :
    isMatrixOf CARD_1.num2 CARD_1.num2 D
      (FINSEQ_1.pairSeq (FINSEQ_1.pairSeq x1 x2) (FINSEQ_1.pairSeq y1 y2)) := by
  have hp1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq x1 x2) := FINSEQ_2.th13 hx1 hx2
  have hp2 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq y1 y2) := FINSEQ_2.th13 hy1 hy2
  exact th12 two_isNatural hp1 hp2 ((FINSEQ_1.th44 hp1.1).mp rfl).1 ((FINSEQ_1.th44 hp2.1).mp rfl).1

/-- Mizar MATRIX_1:18: existence of a Matrix of m, n, D (for D ≠ ∅). -/
theorem th18 {D m n : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ∃ M, isMatrixOf m n D M := by
  rcases XBOOLE_0.th7 hD with ⟨a, ha⟩
  exact ⟨FINSEQ_2.constSeq m (FINSEQ_2.constSeq n a), th10 hm hn ha⟩

/-- Mizar MATRIX_1:19: for M : Matrix of 1, 1, D, ∃ x ∈ D, M = <*<*x*>*>. -/
theorem th19 {D M : TarskiSet.{u}} (hM : isMatrixOf FUNCT_3.one FUNCT_3.one D M) :
    ∃ x, x ∈ D ∧ M = FINSEQ_1.singletonSeq (FINSEQ_1.singletonSeq x) := by
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM.1.1.1, hM.2.1, FINSEQ_1.th2.1]
    exact (TARSKI.def1 _ _).mpr rfl
  let s := FUNCT_1.apply M FUNCT_3.one
  have hs_rng : s ∈ RELAT_1.rng M := (mem_rng_iff_apply hM.1.1.1.1).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
  have hsD : FINSEQ_1.isFinSequenceOf D s := finSeq_of_finSeqs_mem.mp (hM.1.1.2 s hs_rng)
  have hslen : FINSEQ_1.len s = FUNCT_3.one := hM.2.2 s hsD hs_rng
  have h1doms : FUNCT_3.one ∈ RELAT_1.dom s := by
    rw [← FINSEQ_1.def3 hsD.1, hslen, FINSEQ_1.th2.1]
    exact (TARSKI.def1 _ _).mpr rfl
  let x := FUNCT_1.apply s FUNCT_3.one
  have hxD : x ∈ D := hsD.2 x ((mem_rng_iff_apply hsD.1.1).mpr ⟨FUNCT_3.one, h1doms, rfl⟩)
  have hs_eq : s = FINSEQ_1.singletonSeq x := (FINSEQ_1.th40 hsD.1).mpr ⟨hslen, rfl⟩
  have hM_eq : M = FINSEQ_1.singletonSeq s := (FINSEQ_1.th40 hM.1.1.1).mpr ⟨hM.2.1, rfl⟩
  exact ⟨x, hxD, hM_eq.trans (congrArg FINSEQ_1.singletonSeq hs_eq)⟩

-- ============================================================================
-- Width, Indices, Entry (Def3..Def5, Th20..Th28, Schemes MatrixLambda & MatrixEx)
-- ============================================================================

/-- Mizar MATRIX_1:def 3: width x of a tabular FinSequence x.
    If len x > 0, width x = len s for any s ∈ rng x; if len x = 0, width x = 0. -/
noncomputable def width (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len x) ∧
      ∃ s, FINSEQ_1.isFinSequence s ∧ s ∈ RELAT_1.rng x then
    FINSEQ_1.len (Classical.choose h.2)
  else (∅ : TarskiSet.{u})

theorem width_isNatural (x : TarskiSet.{u}) : ORDINAL1.isNatural (width x) := by
  classical
  unfold width
  split
  · rename_i h
    exact FINSEQ_1.len_isNatural (Classical.choose_spec h.2).1
  · exact ORDINAL1.empty_isNatural

theorem width_eq_zero {x : TarskiSet.{u}} (h0 : FINSEQ_1.len x = (∅ : TarskiSet.{u})) :
    width x = (∅ : TarskiSet.{u}) := by
  classical
  unfold width
  rw [dite_eq_right]
  rintro ⟨hlt, _⟩
  rw [h0] at hlt
  exact hlt.2 rfl

theorem width_eq_len_of_mem {x s : TarskiSet.{u}} (htab : isTabular x)
    (hs : FINSEQ_1.isFinSequence s) (hs_rng : s ∈ RELAT_1.rng x)
    (hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len x)) :
    width x = FINSEQ_1.len s := by
  classical
  have hex : ∃ s', FINSEQ_1.isFinSequence s' ∧ s' ∈ RELAT_1.rng x := ⟨s, hs, hs_rng⟩
  unfold width
  rw [dite_eq_left ⟨hpos, hex⟩]
  rcases htab with ⟨n, _, hall⟩
  have h1 := hall _ (Classical.choose_spec hex).2
  rcases h1 with ⟨s1, _, hs1eq, hs1len⟩
  have h2 := hall s hs_rng
  rcases h2 with ⟨s2, _, hs2eq, hs2len⟩
  rw [← hs1eq, hs1len, ← hs2eq, hs2len]

/-- Mizar MATRIX_1:20: for M : Matrix of D with len M > 0,
    M is Matrix of len M, n, D ↔ n = width M. -/
theorem th20 {D M n : TarskiSet.{u}} (hM : isMatrix D M)
    (hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M)) :
    isMatrixOf (FINSEQ_1.len M) n D M ↔ n = width M := by
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM.1.1]
    exact one_mem_seg_of_pos (FINSEQ_1.len_isNatural hM.1.1) hpos
  let s := FUNCT_1.apply M FUNCT_3.one
  have hs_rng : s ∈ RELAT_1.rng M := (mem_rng_iff_apply hM.1.1.1).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
  have hsD : FINSEQ_1.isFinSequenceOf D s := finSeq_of_finSeqs_mem.mp (hM.1.2 s hs_rng)
  have hw : width M = FINSEQ_1.len s := width_eq_len_of_mem hM.2 hsD.1 hs_rng hpos
  constructor
  · intro hMof
    exact (hMof.2.2 s hsD hs_rng).symm.trans hw.symm
  · rintro rfl
    refine ⟨hM, rfl, fun p hp hp_rng => ?_⟩
    exact (width_eq_len_of_mem hM.2 hp.1 hp_rng hpos).symm

/-- Mizar MATRIX_1:def 4: Indices M = [:dom M, Seg (width M):]. -/
noncomputable def Indices (M : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (RELAT_1.dom M) (FINSEQ_1.Seg (width M))

/-- Mizar MATRIX_1:def 5: M*(i, j) = (M.i).j. -/
noncomputable def entry (M i j : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_1.apply M i) j

theorem entry_mem {D M i j : TarskiSet.{u}} (hM : isMatrix D M)
    (hij : TARSKI.pair i j ∈ Indices M) : entry M i j ∈ D := by
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) := by
    rw [nat_pos_iff_ne_zero (FINSEQ_1.len_isNatural hM.1.1)]
    intro h0
    rw [← FINSEQ_1.def3 hM.1.1, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  let p := FUNCT_1.apply M i
  have hp_rng : p ∈ RELAT_1.rng M := (mem_rng_iff_apply hM.1.1.1).mpr ⟨i, hi, rfl⟩
  have hpD : FINSEQ_1.isFinSequenceOf D p := finSeq_of_finSeqs_mem.mp (hM.1.2 p hp_rng)
  have hplen : FINSEQ_1.len p = width M := (width_eq_len_of_mem hM.2 hpD.1 hp_rng hpos).symm
  have hjdom : j ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hpD.1, hplen]; exact hj
  exact hpD.2 (FUNCT_1.apply p j) ((mem_rng_iff_apply hpD.1.1).mpr ⟨j, hjdom, rfl⟩)

/-- Mizar MATRIX_1:21: equal matrices of the same length and width with matching entries are equal. -/
theorem th21 {D M1 M2 : TarskiSet.{u}} (h1 : isMatrix D M1) (h2 : isMatrix D M2)
    (hlen : FINSEQ_1.len M1 = FINSEQ_1.len M2) (hw : width M1 = width M2)
    (hent : ∀ i j, TARSKI.pair i j ∈ Indices M1 → entry M1 i j = entry M2 i j) :
    M1 = M2 := by
  have hdom : RELAT_1.dom M1 = RELAT_1.dom M2 := by
    rw [← FINSEQ_1.def3 h1.1.1, ← FINSEQ_1.def3 h2.1.1, hlen]
  apply FUNCT_1.th2 h1.1.1.1 h2.1.1.1 hdom
  intro i hi
  have hpos1 : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M1) := by
    rw [nat_pos_iff_ne_zero (FINSEQ_1.len_isNatural h1.1.1)]
    intro h0; rw [← FINSEQ_1.def3 h1.1.1, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have hpos2 : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M2) := hlen ▸ hpos1
  let p1 := FUNCT_1.apply M1 i
  let p2 := FUNCT_1.apply M2 i
  have hp1D : FINSEQ_1.isFinSequenceOf D p1 :=
    finSeq_of_finSeqs_mem.mp (h1.1.2 p1 ((mem_rng_iff_apply h1.1.1.1).mpr ⟨i, hi, rfl⟩))
  have hp2D : FINSEQ_1.isFinSequenceOf D p2 :=
    finSeq_of_finSeqs_mem.mp (h2.1.2 p2 ((mem_rng_iff_apply h2.1.1.1).mpr ⟨i, hdom ▸ hi, rfl⟩))
  have hl1 : FINSEQ_1.len p1 = width M1 :=
    (width_eq_len_of_mem h1.2 hp1D.1 ((mem_rng_iff_apply h1.1.1.1).mpr ⟨i, hi, rfl⟩) hpos1).symm
  have hl2 : FINSEQ_1.len p2 = width M2 :=
    (width_eq_len_of_mem h2.2 hp2D.1 ((mem_rng_iff_apply h2.1.1.1).mpr ⟨i, hdom ▸ hi, rfl⟩) hpos2).symm
  have hpdom : RELAT_1.dom p1 = RELAT_1.dom p2 := by
    rw [← FINSEQ_1.def3 hp1D.1, ← FINSEQ_1.def3 hp2D.1, hl1, hl2, hw]
  apply FUNCT_1.th2 hp1D.1.1 hp2D.1.1 hpdom
  intro j hj
  rw [← FINSEQ_1.def3 hp1D.1, hl1] at hj
  exact hent i j ((ZFMISC_1.th87).mpr ⟨hi, hj⟩)

/-- Mizar MATRIX_1:22: M : Matrix of 0, n, D → len M = 0 ∧ width M = 0 ∧ Indices M = ∅. -/
theorem th22 {D n M : TarskiSet.{u}} (hM : isMatrixOf (∅ : TarskiSet.{u}) n D M) :
    FINSEQ_1.len M = (∅ : TarskiSet.{u}) ∧ width M = (∅ : TarskiSet.{u}) ∧ Indices M = (∅ : TarskiSet.{u}) := by
  have hl : FINSEQ_1.len M = (∅ : TarskiSet.{u}) := hM.2.1
  have hw : width M = (∅ : TarskiSet.{u}) := width_eq_zero hl
  have hind : Indices M = (∅ : TarskiSet.{u}) := by
    unfold Indices
    rw [← FINSEQ_1.def3 hM.1.1.1, hl, FINSEQ_1.seg_zero]
    exact ZFMISC_1.th90.mpr (Or.inl rfl)
  exact ⟨hl, hw, hind⟩

/-- Mizar MATRIX_1:23: n > 0 ∧ M : Matrix of n, m, D → len M = n ∧ width M = m ∧ Indices M = [:Seg n, Seg m:]. -/
theorem th23 {D n m M : TarskiSet.{u}} (hn : XXREAL_0.lt (∅ : TarskiSet.{u}) n)
    (hM : isMatrixOf n m D M) :
    FINSEQ_1.len M = n ∧ width M = m ∧ Indices M = ZFMISC_1.product (FINSEQ_1.Seg n) (FINSEQ_1.Seg m) := by
  have hl : FINSEQ_1.len M = n := hM.2.1
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) := hl.symm ▸ hn
  have hw : width M = m := ((th20 hM.1 hpos).mp (hl ▸ hM)).symm
  have hind : Indices M = ZFMISC_1.product (FINSEQ_1.Seg n) (FINSEQ_1.Seg m) := by
    unfold Indices
    rw [← FINSEQ_1.def3 hM.1.1.1, hl, hw]
  exact ⟨hl, hw, hind⟩

/-- Mizar MATRIX_1:24: M : Matrix of n, n, D → len M = n ∧ width M = n ∧ Indices M = [:Seg n, Seg n:]. -/
theorem th24 {D n M : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hM : isMatrixOf n n D M) :
    FINSEQ_1.len M = n ∧ width M = n ∧ Indices M = ZFMISC_1.product (FINSEQ_1.Seg n) (FINSEQ_1.Seg n) := by
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0
    have ⟨hl, hw, hind⟩ := th22 hM
    exact ⟨hl, hw, by rw [hind, FINSEQ_1.seg_zero, (ZFMISC_1.th90.mpr (Or.inl rfl))]⟩
  · exact th23 ((nat_pos_iff_ne_zero hn).mpr h0) hM

/-- Mizar MATRIX_1:25: for M : Matrix of n, m, D, len M = n ∧ (n > 0 → width M = m). -/
theorem th25 {D n m M : TarskiSet.{u}} (hM : isMatrixOf n m D M) :
    FINSEQ_1.len M = n ∧ (XXREAL_0.lt (∅ : TarskiSet.{u}) n → width M = m) :=
  ⟨hM.2.1, fun hpos => (th23 hpos hM).2.1⟩

/-- Mizar MATRIX_1:26: for M1, M2 : Matrix of n, n, D, Indices M1 = Indices M2. -/
theorem th26 {D n M1 M2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : isMatrixOf n n D M1) (h2 : isMatrixOf n n D M2) :
    Indices M1 = Indices M2 :=
  (th24 hn h1).2.2.trans (th24 hn h2).2.2.symm

/-- Mizar MATRIX_1:27: extensionality for square matrices of order n over D. -/
theorem th27 {D n M1 M2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : isMatrixOf n n D M1) (h2 : isMatrixOf n n D M2)
    (hent : ∀ i j, TARSKI.pair i j ∈ Indices M1 → entry M1 i j = entry M2 i j) :
    M1 = M2 := by
  have ⟨hl1, hw1, _⟩ := th24 hn h1
  have ⟨hl2, hw2, _⟩ := th24 hn h2
  exact th21 h1.1 h2.1 (hl1.trans hl2.symm) (hw1.trans hw2.symm) hent

/-- Mizar MATRIX_1:28: for M : Matrix of n, m, D, len M = n ∧ (n > 0 → width M = m). -/
theorem th28 {D n m M : TarskiSet.{u}} (hM : isMatrixOf n m D M) :
    FINSEQ_1.len M = n ∧ (XXREAL_0.lt (∅ : TarskiSet.{u}) n → width M = m) :=
  th25 hM

/-- Mizar MATRIX_1:sch 1 (MatrixLambda): existence of an n × m matrix over D
    with M*(i, j) = F i j for all [i, j] ∈ Indices M. -/
theorem sch_MatrixLambda {D n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg m → F i j ∈ D) :
    ∃ M, isMatrixOf n m D M ∧
      ∀ i j, TARSKI.pair i j ∈ Indices M → entry M i j = F i j := by
  let row : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    Classical.choose (FINSEQ_1.sch_SeqLambda hm (fun j => F i j))
  have hrow : ∀ i, FINSEQ_1.isFinSequence (row i) ∧ FINSEQ_1.len (row i) = m ∧
      ∀ j, j ∈ RELAT_1.dom (row i) → FUNCT_1.apply (row i) j = F i j := fun i =>
    Classical.choose_spec (FINSEQ_1.sch_SeqLambda hm (fun j => F i j))
  rcases FINSEQ_1.sch_SeqLambda hn row with ⟨M, hMseq, hMlen, hMapp⟩
  have hMof : isMatrixOf n m D M := by
    have hMfin : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M := by
      refine ⟨hMseq, fun y hy => ?_⟩
      rcases (mem_rng_iff_apply hMseq.1).mp hy with ⟨i, hi, rfl⟩
      rw [hMapp i hi]
      rw [← FINSEQ_1.def3 hMseq, hMlen] at hi
      have ⟨hrseq, hrlen, hrapp⟩ := hrow i
      refine finSeq_of_finSeqs_mem.mpr ⟨hrseq, fun z hz => ?_⟩
      rcases (mem_rng_iff_apply hrseq.1).mp hz with ⟨j, hj, rfl⟩
      rw [hrapp j hj]
      rw [← FINSEQ_1.def3 hrseq, hrlen] at hj
      exact hF i j hi hj
    have hMtab : isTabular M := by
      refine ⟨m, hm, fun s hs => ?_⟩
      rcases (mem_rng_iff_apply hMseq.1).mp hs with ⟨i, hi, rfl⟩
      rw [hMapp i hi]
      exact ⟨row i, (hrow i).1, rfl, (hrow i).2.1⟩
    refine ⟨⟨hMfin, hMtab⟩, hMlen, fun p _ hp => ?_⟩
    rcases (mem_rng_iff_apply hMseq.1).mp hp with ⟨i, hi, rfl⟩
    rw [hMapp i hi]
    exact (hrow i).2.1
  refine ⟨M, hMof, fun i j hij => ?_⟩
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := by
    rw [nat_pos_iff_ne_zero hn]
    intro h0; rw [← FINSEQ_1.def3 hMseq, hMlen, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have hw : width M = m := (th23 hpos hMof).2.1
  unfold entry
  rw [hMapp i hi]
  have hjdom : j ∈ RELAT_1.dom (row i) := by
    rw [← FINSEQ_1.def3 (hrow i).1, (hrow i).2.1, ← hw]; exact hj
  exact (hrow i).2.2 j hjdom

/-- Mizar MATRIX_1:sch 2 (MatrixEx): existence of an n × m matrix over D
    satisfying P[i, j, M*(i, j)] whenever ∀ i ∈ Seg n, ∀ j ∈ Seg m, ∃ x ∈ D, P i j x. -/
theorem sch_MatrixEx {D n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg m → ∃ x, x ∈ D ∧ P i j x) :
    ∃ M, isMatrixOf n m D M ∧
      ∀ i j, TARSKI.pair i j ∈ Indices M → P i j (entry M i j) := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun i j =>
    if h : i ∈ FINSEQ_1.Seg n ∧ j ∈ FINSEQ_1.Seg m then
      Classical.choose (hP i j h.1 h.2)
    else (∅ : TarskiSet.{u})
  have hF : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg m → F i j ∈ D := by
    intro i j hi hj
    dsimp only [F]
    rw [dite_eq_left ⟨hi, hj⟩]
    exact (Classical.choose_spec (hP i j hi hj)).1
  rcases sch_MatrixLambda hn hm F hF with ⟨M, hM, hMent⟩
  refine ⟨M, hM, fun i j hij => ?_⟩
  rw [hMent i j hij]
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := by
    rw [nat_pos_iff_ne_zero hn]
    intro h0; rw [← FINSEQ_1.def3 hM.1.1.1, hM.2.1, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have ⟨_, hw, _⟩ := th23 hpos hM
  have hi' : i ∈ FINSEQ_1.Seg n := by rw [← hM.2.1, FINSEQ_1.def3 hM.1.1.1]; exact hi
  have hj' : j ∈ FINSEQ_1.Seg m := hw ▸ hj
  dsimp only [F]
  rw [dite_eq_left ⟨hi', hj'⟩]
  exact (Classical.choose_spec (hP i j hi' hj')).2

-- ============================================================================
-- Transpose, Line, Col (Def6..Def8)
-- ============================================================================

/-- Mizar MATRIX_1:def 6: transpose M@ of a matrix M over D. -/
theorem transpose_exists {D M : TarskiSet.{u}} (hM : isMatrix D M) :
    ∃ T, isMatrix D T ∧ FINSEQ_1.len T = width M ∧
      (∀ i j, TARSKI.pair i j ∈ Indices T ↔ TARSKI.pair j i ∈ Indices M) ∧
      (∀ i j, TARSKI.pair j i ∈ Indices M → entry T i j = entry M j i) := by
  by_cases h0 : width M = (∅ : TarskiSet.{u})
  · refine ⟨(∅ : TarskiSet.{u}), ⟨FINSEQ_1.emptySeq_isFinSequenceOf _, th5⟩,
      FINSEQ_1.len_empty.trans h0.symm, ?_, ?_⟩
    · intro i j
      unfold Indices
      rw [← FINSEQ_1.def3 FINSEQ_1.empty_isFinSequence, FINSEQ_1.len_empty, FINSEQ_1.seg_zero, h0, FINSEQ_1.seg_zero]
      rw [ZFMISC_1.th90.mpr (Or.inl rfl), ZFMISC_1.th90.mpr (Or.inr rfl)]
      exact ⟨fun h => False.elim ((XBOOLE_0.empty_iff _).mp h), fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    · intro i j hji
      unfold Indices at hji
      rw [h0, FINSEQ_1.seg_zero, ZFMISC_1.th90.mpr (Or.inr rfl)] at hji
      exact False.elim ((XBOOLE_0.empty_iff _).mp hji)
  · have hw_nat : ORDINAL1.isNatural (width M) := width_isNatural M
    have hl_nat : ORDINAL1.isNatural (FINSEQ_1.len M) := FINSEQ_1.len_isNatural hM.1.1
    have hw_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (width M) := (nat_pos_iff_ne_zero hw_nat).mpr h0
    have hf : ∀ i j, i ∈ FINSEQ_1.Seg (width M) → j ∈ FINSEQ_1.Seg (FINSEQ_1.len M) → entry M j i ∈ D := by
      intro i j hi hj
      exact entry_mem hM ((ZFMISC_1.th87).mpr ⟨(FINSEQ_1.def3 hM.1.1) ▸ hj, hi⟩)
    rcases sch_MatrixLambda hw_nat hl_nat (fun i j => entry M j i) hf with ⟨T, hT, hTent⟩
    have ⟨hTlen, _, hTind⟩ := th23 hw_pos hT
    refine ⟨T, hT.1, hTlen, ?_, ?_⟩
    · intro i j
      rw [hTind]; unfold Indices; rw [← FINSEQ_1.def3 hM.1.1, ZFMISC_1.th87, ZFMISC_1.th87]
      exact and_comm
    · intro i j hji
      have hij : TARSKI.pair i j ∈ Indices T := by
        rw [hTind]; unfold Indices at hji; rw [← FINSEQ_1.def3 hM.1.1, ZFMISC_1.th87] at hji
        exact (ZFMISC_1.th87).mpr ⟨hji.2, hji.1⟩
      exact hTent i j hij

noncomputable def transpose (D M : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isMatrix D M then Classical.choose (transpose_exists h) else (∅ : TarskiSet.{u})

theorem transpose_spec {D M : TarskiSet.{u}} (hM : isMatrix D M) :
    isMatrix D (transpose D M) ∧ FINSEQ_1.len (transpose D M) = width M ∧
    (∀ i j, TARSKI.pair i j ∈ Indices (transpose D M) ↔ TARSKI.pair j i ∈ Indices M) ∧
    (∀ i j, TARSKI.pair j i ∈ Indices M → entry (transpose D M) i j = entry M j i) := by
  classical
  unfold transpose
  rw [dite_eq_left hM]
  exact Classical.choose_spec (transpose_exists hM)

theorem transpose_isMatrixOf {D n M : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hM : isMatrixOf n n D M) : isMatrixOf n n D (transpose D M) := by
  have ⟨hT, hTlen, hTind, _⟩ := transpose_spec hM.1
  have ⟨_, hMw, hMind⟩ := th24 hn hM
  rw [hMw] at hTlen
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0
    refine ⟨hT, hTlen, fun p _ hp => ?_⟩
    rcases (mem_rng_iff_apply hT.1.1.1).mp hp with ⟨k, hk, _⟩
    rw [← FINSEQ_1.def3 hT.1.1, hTlen, FINSEQ_1.seg_zero] at hk
    exact False.elim ((XBOOLE_0.empty_iff k).mp hk)
  · have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := (nat_pos_iff_ne_zero hn).mpr h0
    have h1n : FUNCT_3.one ∈ FINSEQ_1.Seg n := one_mem_seg_of_pos hn hpos
    have hTpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len (transpose D M)) := hTlen.symm ▸ hpos
    have hwT : width (transpose D M) = n := by
      have hsegEq : FINSEQ_1.Seg (width (transpose D M)) = FINSEQ_1.Seg n := by
        apply TARSKI.extensionality
        intro j
        have hiff := hTind FUNCT_3.one j
        rw [hMind] at hiff
        unfold Indices at hiff
        rw [← FINSEQ_1.def3 hT.1.1, hTlen, ZFMISC_1.th87, ZFMISC_1.th87] at hiff
        exact ⟨fun hj => (hiff.mp ⟨h1n, hj⟩).1, fun hj => (hiff.mpr ⟨hj, h1n⟩).2⟩
      exact FINSEQ_1.th6 (width_isNatural _) hn hsegEq
    have h := (th20 hT hTpos).mpr hwT.symm
    rwa [hTlen] at h

/-- Mizar MATRIX_1:def 7: Line(M, i), the i-th row of M as a FinSequence of D of length width M. -/
noncomputable def Line (D M i : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isMatrix D M ∧ i ∈ RELAT_1.dom M then
    Classical.choose (FINSEQ_1.sch_SeqLambda (width_isNatural M) (fun j => entry M i j))
  else (∅ : TarskiSet.{u})

theorem Line_spec {D M i : TarskiSet.{u}} (hM : isMatrix D M) (hi : i ∈ RELAT_1.dom M) :
    FINSEQ_1.isFinSequenceOf D (Line D M i) ∧
    FINSEQ_1.len (Line D M i) = width M ∧
    (∀ j, j ∈ FINSEQ_1.Seg (width M) → FUNCT_1.apply (Line D M i) j = entry M i j) ∧
    Line D M i ∈ FINSEQ_2.tuplesOn (width M) D := by
  classical
  unfold Line
  rw [dite_eq_left ⟨hM, hi⟩]
  let p := Classical.choose (FINSEQ_1.sch_SeqLambda (width_isNatural M) (fun j => entry M i j))
  have ⟨hp, hplen, hpapp⟩ : FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = width M ∧
      ∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply p k = entry M i k :=
    Classical.choose_spec (FINSEQ_1.sch_SeqLambda (width_isNatural M) (fun j => entry M i j))
  have hpD : FINSEQ_1.isFinSequenceOf D p := by
    refine ⟨hp, fun y hy => ?_⟩
    rcases (mem_rng_iff_apply hp.1).mp hy with ⟨j, hj, rfl⟩
    rw [hpapp j hj]
    rw [← FINSEQ_1.def3 hp, hplen] at hj
    exact entry_mem hM ((ZFMISC_1.th87).mpr ⟨hi, hj⟩)
  refine ⟨hpD, hplen, fun j hj => hpapp j (by rw [← FINSEQ_1.def3 hp, hplen]; exact hj), ?_⟩
  exact (FINSEQ_2.th133 hpD).mpr hplen

/-- Mizar MATRIX_1:def 8: Col(M, i), the i-th column of M as a FinSequence of D of length len M. -/
noncomputable def Col (D M i : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isMatrix D M ∧ i ∈ FINSEQ_1.Seg (width M) then
    Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural h.1.1.1) (fun j => entry M j i))
  else (∅ : TarskiSet.{u})

theorem Col_spec {D M i : TarskiSet.{u}} (hM : isMatrix D M) (hi : i ∈ FINSEQ_1.Seg (width M)) :
    FINSEQ_1.isFinSequenceOf D (Col D M i) ∧
    FINSEQ_1.len (Col D M i) = FINSEQ_1.len M ∧
    (∀ j, j ∈ RELAT_1.dom M → FUNCT_1.apply (Col D M i) j = entry M j i) ∧
    Col D M i ∈ FINSEQ_2.tuplesOn (FINSEQ_1.len M) D := by
  classical
  unfold Col
  rw [dite_eq_left ⟨hM, hi⟩]
  let p := Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hM.1.1) (fun j => entry M j i))
  have ⟨hp, hplen, hpapp⟩ : FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = FINSEQ_1.len M ∧
      ∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply p k = entry M k i :=
    Classical.choose_spec (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hM.1.1) (fun j => entry M j i))
  have hpD : FINSEQ_1.isFinSequenceOf D p := by
    refine ⟨hp, fun y hy => ?_⟩
    rcases (mem_rng_iff_apply hp.1).mp hy with ⟨j, hj, rfl⟩
    rw [hpapp j hj]
    rw [← FINSEQ_1.def3 hp, hplen, FINSEQ_1.def3 hM.1.1] at hj
    exact entry_mem hM ((ZFMISC_1.th87).mpr ⟨hj, hi⟩)
  refine ⟨hpD, hplen, fun j hj => hpapp j (by rw [← FINSEQ_1.def3 hp, hplen, FINSEQ_1.def3 hM.1.1]; exact hj), ?_⟩
  exact (FINSEQ_2.th133 hpD).mpr hplen

-- ============================================================================
-- Matrix Algebra & Abelian Group of Matrices (Def9..Def15, Th29..Th35)
-- ============================================================================

/-- Mizar MATRIX_1:def 9: n-Matrices_over K = n-tuples_on (n-tuples_on (carrier K)). -/
noncomputable def matricesOver (n : TarskiSet.{u}) (K : STRUCT_0.OneSorted.{u}) : TarskiSet.{u} :=
  FINSEQ_2.tuplesOn n (FINSEQ_2.tuplesOn n K.carrier)

/-- Mizar MATRIX_1:30: x ∈ n-Matrices_over K ↔ x is Matrix of n, n, K. -/
theorem th30 {n : TarskiSet.{u}} {K : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) :
    x ∈ matricesOver n K ↔ isMatrixOf n n K.carrier x := by
  unfold matricesOver
  constructor
  · intro hx
    have ht := (FINSEQ_2.th131 n (FINSEQ_2.tuplesOn n K.carrier) x).mpr hx
    have hxseq : FINSEQ_1.isFinSequence x := ht.1.1
    have hxrng : RELAT_1.rng x ⊆ FINSEQ_2.tuplesOn n K.carrier := ht.1.2
    have hxlen : FINSEQ_1.len x = n := ht.2
    have hxD : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs K.carrier) x :=
      ⟨hxseq, fun p hp => FINSEQ_2.th134 K.carrier n p (hxrng p hp)⟩
    have htab : isTabular x := by
      refine ⟨n, hn, fun p hp => ?_⟩
      have hpT := (FINSEQ_2.th131 n K.carrier p).mpr (hxrng p hp)
      exact ⟨p, hpT.1.1, rfl, hpT.2⟩
    refine ⟨⟨hxD, htab⟩, hxlen, fun p _ hp => ?_⟩
    exact ((FINSEQ_2.th131 n K.carrier p).mpr (hxrng p hp)).2
  · rintro ⟨⟨hxD, _⟩, hxlen, hrows⟩
    have hsub : RELAT_1.rng x ⊆ FINSEQ_2.tuplesOn n K.carrier := by
      intro p hp
      have hpD : FINSEQ_1.isFinSequenceOf K.carrier p := finSeq_of_finSeqs_mem.mp (hxD.2 p hp)
      exact (FINSEQ_2.th133 hpD).mpr (hrows p hpD hp)
    exact (FINSEQ_2.th133 ⟨hxD.1, hsub⟩).mpr hxlen

/-- Mizar MATRIX_1 registration 4: n-Matrices_over K is non empty (for non empty K). -/
theorem matricesOver_nonempty {n : TarskiSet.{u}} {K : STRUCT_0.OneSorted.{u}}
    (hn : ORDINAL1.isNatural n) (hK : K.carrier ≠ (∅ : TarskiSet.{u})) :
    matricesOver n K ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hK with ⟨a, ha⟩
  have hmem : FINSEQ_2.constSeq n (FINSEQ_2.constSeq n a) ∈ matricesOver n K :=
    (th30 hn).mpr (th10 hn hn ha)
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ hmem)

/-- Mizar MATRIX_1:def 10: 0.(K, n) = n |-> (n |-> 0.K). -/
noncomputable def zeroMat (K : STRUCT_0.ZeroStr.{u}) (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.constSeq n (FINSEQ_2.constSeq n K.ZeroF)

theorem zeroMat_isMatrixOf {K : STRUCT_0.ZeroStr.{u}} (h0 : K.ZeroF ∈ K.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isMatrixOf n n K.carrier (zeroMat K n) :=
  th10 hn hn h0

/-- Mizar MATRIX_1:29: [i, j] ∈ Indices (0.(K, n)) → (0.(K, n))*(i, j) = 0.K. -/
theorem th29 {K : STRUCT_0.ZeroStr.{u}} (h0 : K.ZeroF ∈ K.carrier)
    {n i j : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hij : TARSKI.pair i j ∈ Indices (zeroMat K n)) :
    entry (zeroMat K n) i j = K.ZeroF := by
  have hM := zeroMat_isMatrixOf h0 hn
  rw [(th24 hn hM).2.2] at hij
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  unfold entry zeroMat
  rw [FINSEQ_2.th57 hi, FINSEQ_2.th57 hj]

/-- Mizar MATRIX_1:def 11: 1.(K, n), the n × n identity matrix over K. -/
theorem oneMat_exists {K : ALGSTR_0.DoubleLoopStr.{u}}
    (h0 : K.ZeroF ∈ K.carrier) (h1 : K.OneF ∈ K.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ M, isMatrixOf n n K.carrier M ∧
      (∀ i, TARSKI.pair i i ∈ Indices M → entry M i i = K.OneF) ∧
      (∀ i j, TARSKI.pair i j ∈ Indices M → i ≠ j → entry M i j = K.ZeroF) := by
  classical
  let f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun i j => if i = j then K.OneF else K.ZeroF
  have hf : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg n → f i j ∈ K.carrier := by
    intro i j _ _
    dsimp only [f]; split <;> assumption
  rcases sch_MatrixLambda hn hn f hf with ⟨M, hM, hMent⟩
  refine ⟨M, hM, fun i hii => ?_, fun i j hij hne => ?_⟩
  · rw [hMent i i hii]; dsimp only [f]; rw [ite_eq_left rfl]
  · rw [hMent i j hij]; dsimp only [f]; rw [ite_eq_right hne]

noncomputable def oneMat (K : ALGSTR_0.DoubleLoopStr.{u}) (n : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : K.ZeroF ∈ K.carrier ∧ K.OneF ∈ K.carrier ∧ ORDINAL1.isNatural n then
    Classical.choose (oneMat_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem oneMat_spec {K : ALGSTR_0.DoubleLoopStr.{u}}
    (h0 : K.ZeroF ∈ K.carrier) (h1 : K.OneF ∈ K.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isMatrixOf n n K.carrier (oneMat K n) ∧
    (∀ i, TARSKI.pair i i ∈ Indices (oneMat K n) → entry (oneMat K n) i i = K.OneF) ∧
    (∀ i j, TARSKI.pair i j ∈ Indices (oneMat K n) → i ≠ j → entry (oneMat K n) i j = K.ZeroF) := by
  classical
  unfold oneMat
  rw [dite_eq_left ⟨h0, h1, hn⟩]
  exact Classical.choose_spec (oneMat_exists h0 h1 hn)

/-- Mizar MATRIX_1:def 12: -A, the entrywise additive inverse of an n × n matrix A over K. -/
theorem negMat_exists {K : ALGSTR_0.AddLoopStr.{u}}
    (hneg : ∀ x, x ∈ K.carrier → ALGSTR_0.neg K x ∈ K.carrier)
    {n A : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hA : isMatrixOf n n K.carrier A) :
    ∃ M, isMatrixOf n n K.carrier M ∧
      ∀ i j, TARSKI.pair i j ∈ Indices A → entry M i j = ALGSTR_0.neg K (entry A i j) := by
  have hAind := (th24 hn hA).2.2
  have hf : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg n → ALGSTR_0.neg K (entry A i j) ∈ K.carrier := by
    intro i j hi hj
    exact hneg _ (entry_mem hA.1 (hAind.symm ▸ (ZFMISC_1.th87).mpr ⟨hi, hj⟩))
  rcases sch_MatrixLambda hn hn (fun i j => ALGSTR_0.neg K (entry A i j)) hf with ⟨M, hM, hMent⟩
  refine ⟨M, hM, fun i j hij => hMent i j (th26 hn hM hA ▸ hij)⟩

noncomputable def negMat (K : ALGSTR_0.AddLoopStr.{u}) (n A : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : (∀ x, x ∈ K.carrier → ALGSTR_0.neg K x ∈ K.carrier) ∧ ORDINAL1.isNatural n ∧
      isMatrixOf n n K.carrier A then
    Classical.choose (negMat_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem negMat_spec {K : ALGSTR_0.AddLoopStr.{u}}
    (hneg : ∀ x, x ∈ K.carrier → ALGSTR_0.neg K x ∈ K.carrier)
    {n A : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hA : isMatrixOf n n K.carrier A) :
    isMatrixOf n n K.carrier (negMat K n A) ∧
    ∀ i j, TARSKI.pair i j ∈ Indices A → entry (negMat K n A) i j = ALGSTR_0.neg K (entry A i j) := by
  classical
  unfold negMat
  rw [dite_eq_left ⟨hneg, hn, hA⟩]
  exact Classical.choose_spec (negMat_exists hneg hn hA)

/-- Mizar MATRIX_1:def 13: A + B, the entrywise sum of n × n matrices A, B over K. -/
theorem addMat_exists {K : ALGSTR_0.AddMagma.{u}}
    (hadd : ∀ x y, x ∈ K.carrier → y ∈ K.carrier → ALGSTR_0.add K x y ∈ K.carrier)
    {n A B : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : isMatrixOf n n K.carrier A) (hB : isMatrixOf n n K.carrier B) :
    ∃ M, isMatrixOf n n K.carrier M ∧
      ∀ i j, TARSKI.pair i j ∈ Indices A → entry M i j = ALGSTR_0.add K (entry A i j) (entry B i j) := by
  have hAind := (th24 hn hA).2.2
  have hBind := (th24 hn hB).2.2
  have hf : ∀ i j, i ∈ FINSEQ_1.Seg n → j ∈ FINSEQ_1.Seg n →
      ALGSTR_0.add K (entry A i j) (entry B i j) ∈ K.carrier := by
    intro i j hi hj
    exact hadd _ _ (entry_mem hA.1 (hAind.symm ▸ (ZFMISC_1.th87).mpr ⟨hi, hj⟩))
      (entry_mem hB.1 (hBind.symm ▸ (ZFMISC_1.th87).mpr ⟨hi, hj⟩))
  rcases sch_MatrixLambda hn hn (fun i j => ALGSTR_0.add K (entry A i j) (entry B i j)) hf with ⟨M, hM, hMent⟩
  refine ⟨M, hM, fun i j hij => hMent i j (th26 hn hM hA ▸ hij)⟩

noncomputable def addMat (K : ALGSTR_0.AddMagma.{u}) (n A B : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : (∀ x y, x ∈ K.carrier → y ∈ K.carrier → ALGSTR_0.add K x y ∈ K.carrier) ∧
      ORDINAL1.isNatural n ∧ isMatrixOf n n K.carrier A ∧ isMatrixOf n n K.carrier B then
    Classical.choose (addMat_exists h.1 h.2.1 h.2.2.1 h.2.2.2)
  else (∅ : TarskiSet.{u})

theorem addMat_spec {K : ALGSTR_0.AddMagma.{u}}
    (hadd : ∀ x y, x ∈ K.carrier → y ∈ K.carrier → ALGSTR_0.add K x y ∈ K.carrier)
    {n A B : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : isMatrixOf n n K.carrier A) (hB : isMatrixOf n n K.carrier B) :
    isMatrixOf n n K.carrier (addMat K n A B) ∧
    ∀ i j, TARSKI.pair i j ∈ Indices A →
      entry (addMat K n A B) i j = ALGSTR_0.add K (entry A i j) (entry B i j) := by
  classical
  unfold addMat
  rw [dite_eq_left ⟨hadd, hn, hA, hB⟩]
  exact Classical.choose_spec (addMat_exists hadd hn hA hB)

/-- Mizar MATRIX_1:def 14: M is diagonal. -/
def isDiagonal (K : STRUCT_0.ZeroStr.{u}) (M : TarskiSet.{u}) : Prop :=
  ∀ i j, TARSKI.pair i j ∈ Indices M → entry M i j ≠ K.ZeroF → i = j

/-- Mizar MATRIX_1 registration 5: existence of a diagonal Matrix of n, K. -/
theorem diagonal_matrix_exists {K : STRUCT_0.ZeroStr.{u}} (h0 : K.ZeroF ∈ K.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ M, isMatrixOf n n K.carrier M ∧ isDiagonal K M :=
  ⟨zeroMat K n, zeroMat_isMatrixOf h0 hn, fun _ _ hij hne =>
    False.elim (hne (th29 h0 hn hij))⟩

/-- Mizar MATRIX_1:31: A + B = B + A for n × n matrices over an abelian group / field F. -/
theorem th31 {F : ALGSTR_0.AddLoopStr.{u}} (hAb : RLVECT_1.isAbelian F.toAddMagma)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n A B : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : isMatrixOf n n F.carrier A) (hB : isMatrixOf n n F.carrier B) :
    addMat F.toAddMagma n A B = addMat F.toAddMagma n B A := by
  have hABspec := addMat_spec (K := F.toAddMagma) hadd hn hA hB
  have hBAspec := addMat_spec (K := F.toAddMagma) hadd hn hB hA
  apply th27 hn hABspec.1 hBAspec.1
  intro i j hij
  have hijA : TARSKI.pair i j ∈ Indices A := th26 hn hABspec.1 hA ▸ hij
  have hijB : TARSKI.pair i j ∈ Indices B := th26 hn hABspec.1 hB ▸ hij
  rw [hABspec.2 i j hijA, hBAspec.2 i j hijB]
  exact hAb (entry A i j) (entry B i j)
    (SUBSET_1.isElement_of (entry_mem hA.1 hijA))
    (SUBSET_1.isElement_of (entry_mem hB.1 hijB))

/-- Mizar MATRIX_1:32: (A + B) + C = A + (B + C). -/
theorem th32 {F : ALGSTR_0.AddLoopStr.{u}} (hAssoc : RLVECT_1.isAddAssociative F.toAddMagma)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n A B C : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : isMatrixOf n n F.carrier A) (hB : isMatrixOf n n F.carrier B)
    (hC : isMatrixOf n n F.carrier C) :
    addMat F.toAddMagma n (addMat F.toAddMagma n A B) C =
      addMat F.toAddMagma n A (addMat F.toAddMagma n B C) := by
  have hAB := addMat_spec (K := F.toAddMagma) hadd hn hA hB
  have hBC := addMat_spec (K := F.toAddMagma) hadd hn hB hC
  have hL := addMat_spec (K := F.toAddMagma) hadd hn hAB.1 hC
  have hR := addMat_spec (K := F.toAddMagma) hadd hn hA hBC.1
  apply th27 hn hL.1 hR.1
  intro i j hij
  have hijA : TARSKI.pair i j ∈ Indices A := th26 hn hL.1 hA ▸ hij
  have hijB : TARSKI.pair i j ∈ Indices B := th26 hn hL.1 hB ▸ hij
  have hijC : TARSKI.pair i j ∈ Indices C := th26 hn hL.1 hC ▸ hij
  have hijAB : TARSKI.pair i j ∈ Indices (addMat F.toAddMagma n A B) := th26 hn hL.1 hAB.1 ▸ hij
  rw [hL.2 i j hijAB, hAB.2 i j hijA, hR.2 i j hijA, hBC.2 i j hijB]
  exact hAssoc _ _ _
    (SUBSET_1.isElement_of (entry_mem hA.1 hijA))
    (SUBSET_1.isElement_of (entry_mem hB.1 hijB))
    (SUBSET_1.isElement_of (entry_mem hC.1 hijC))

/-- Mizar MATRIX_1:33: A + 0.(F, n) = A. -/
theorem th33 {F : ALGSTR_0.AddLoopStr.{u}} (h0 : F.ZeroF ∈ F.carrier)
    (hRZ : RLVECT_1.isRightZeroed F)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n A : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hA : isMatrixOf n n F.carrier A) :
    addMat F.toAddMagma n A (zeroMat F.toZeroStr n) = A := by
  have hZ := zeroMat_isMatrixOf (K := F.toZeroStr) h0 hn
  have hAZ := addMat_spec (K := F.toAddMagma) hadd hn hA hZ
  apply th27 hn hAZ.1 hA
  intro i j hij
  have hijA : TARSKI.pair i j ∈ Indices A := th26 hn hAZ.1 hA ▸ hij
  have hijZ : TARSKI.pair i j ∈ Indices (zeroMat F.toZeroStr n) := th26 hn hAZ.1 hZ ▸ hij
  rw [hAZ.2 i j hijA, th29 (K := F.toZeroStr) h0 hn hijZ]
  exact hRZ _ (SUBSET_1.isElement_of (entry_mem hA.1 hijA))

/-- Mizar MATRIX_1:34: A + (-A) = 0.(F, n). -/
theorem th34 {F : ALGSTR_0.AddLoopStr.{u}} (h0 : F.ZeroF ∈ F.carrier)
    (hRC : ∀ x, x ∈ F.carrier → ALGSTR_0.neg F x ∈ F.carrier ∧ ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F x) = F.ZeroF)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n A : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hA : isMatrixOf n n F.carrier A) :
    addMat F.toAddMagma n A (negMat F n A) = zeroMat F.toZeroStr n := by
  have hneg : ∀ x, x ∈ F.carrier → ALGSTR_0.neg F x ∈ F.carrier := fun x hx => (hRC x hx).1
  have hNA := negMat_spec hneg hn hA
  have hZ := zeroMat_isMatrixOf (K := F.toZeroStr) h0 hn
  have hL := addMat_spec (K := F.toAddMagma) hadd hn hA hNA.1
  apply th27 hn hL.1 hZ
  intro i j hij
  have hijA : TARSKI.pair i j ∈ Indices A := th26 hn hL.1 hA ▸ hij
  have hijZ : TARSKI.pair i j ∈ Indices (zeroMat F.toZeroStr n) := th26 hn hL.1 hZ ▸ hij
  rw [hL.2 i j hijA, hNA.2 i j hijA, th29 (K := F.toZeroStr) h0 hn hijZ]
  exact (hRC _ (entry_mem hA.1 hijA)).2

/-- Mizar MATRIX_1:def 15: n-G_Matrix_over F, the Abelian group of n × n matrices over F. -/
noncomputable def addMatBinOp (F : ALGSTR_0.AddLoopStr.{u}) (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (matricesOver n F.toOneSorted) (matricesOver n F.toOneSorted))
    (fun p => addMat F.toAddMagma n (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem addMatBinOp_isBinOp {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hFne : F.carrier ≠ (∅ : TarskiSet.{u})) :
    BINOP_1.isBinOp (addMatBinOp F n) (matricesOver n F.toOneSorted) ∧
    ∀ A B, A ∈ matricesOver n F.toOneSorted → B ∈ matricesOver n F.toOneSorted →
      FUNCT_1.apply (addMatBinOp F n) (TARSKI.pair A B) = addMat F.toAddMagma n A B := by
  let Mset := matricesOver n F.toOneSorted
  let D := ZFMISC_1.product Mset Mset
  let fn := addMatBinOp F n
  have hspec : FUNCT_1.isFunction fn ∧ RELAT_1.dom fn = D ∧
      ∀ p, p ∈ D → FUNCT_1.apply fn p = addMat F.toAddMagma n (XTUPLE_0.fst p) (XTUPLE_0.snd p) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda D (fun p => addMat F.toAddMagma n (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have ⟨hfn, hdom, happ⟩ := hspec
  have hrel : RELSET_1.isRelationOf fn D Mset := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ D := hdom ▸ (RELAT_1.dom_iff fn p).mpr ⟨y, hz⟩
    rcases mem_prod_elim hp with ⟨A, B, hA, hB, rfl⟩
    have hy : y = addMat F.toAddMagma n A B := by
      have happPair : TARSKI.pair (TARSKI.pair A B) (FUNCT_1.apply fn (TARSKI.pair A B)) ∈ fn :=
        ((@FUNCT_1.def2 fn (TARSKI.pair A B)).1 (hdom.symm ▸ hp))
      have hyeq : y = FUNCT_1.apply fn (TARSKI.pair A B) := hfn.2 _ y _ hz happPair
      have h1 := hyeq.trans (happ _ hp)
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
      exact h1
    rw [hy]
    exact (ZFMISC_1.th87).mpr ⟨hp, (th30 hn).mpr (addMat_spec (K := F.toAddMagma) hadd hn ((th30 hn).mp hA) ((th30 hn).mp hB)).1⟩
  have hQT : FUNCT_2.isQuasiTotal fn D Mset :=
    ⟨fun _ => hdom, fun hE => False.elim (matricesOver_nonempty hn hFne hE)⟩
  refine ⟨⟨⟨hfn, hrel⟩, hQT⟩, fun A B hA hB => ?_⟩
  have hp : TARSKI.pair A B ∈ D := (ZFMISC_1.th87).mpr ⟨hA, hB⟩
  have h1 := happ _ hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
  exact h1

noncomputable def G_Matrix_over {F : ALGSTR_0.AddLoopStr.{u}}
    (h0 : F.ZeroF ∈ F.carrier)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ALGSTR_0.AddLoopStr.{u} where
  carrier := matricesOver n F.toOneSorted
  ZeroF := zeroMat F.toZeroStr n
  zeroF_elem := SUBSET_1.isElement_of ((th30 hn).mpr (zeroMat_isMatrixOf (K := F.toZeroStr) h0 hn))
  addF := addMatBinOp F n
  addF_binOp := (addMatBinOp_isBinOp hadd hn (fun hE => (XBOOLE_0.empty_iff _).mp (hE ▸ h0))).1

theorem G_Matrix_over_isAbGroup {F : ALGSTR_0.AddLoopStr.{u}}
    (hF : VECTSP_1.isAbGroup F)
    (h0 : F.ZeroF ∈ F.carrier)
    (hadd : ∀ x y, x ∈ F.carrier → y ∈ F.carrier → ALGSTR_0.add F.toAddMagma x y ∈ F.carrier)
    (hRC : ∀ x, x ∈ F.carrier → ALGSTR_0.neg F x ∈ F.carrier ∧ ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F x) = F.ZeroF)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    VECTSP_1.isAbGroup (G_Matrix_over h0 hadd hn) := by
  have hFne : F.carrier ≠ (∅ : TarskiSet.{u}) := fun hE => (XBOOLE_0.empty_iff _).mp (hE ▸ h0)
  have hMne : matricesOver n F.toOneSorted ≠ (∅ : TarskiSet.{u}) := matricesOver_nonempty hn hFne
  have ⟨_, hbinApp⟩ := addMatBinOp_isBinOp hadd hn hFne
  have haddEq : ∀ A B, A ∈ matricesOver n F.toOneSorted → B ∈ matricesOver n F.toOneSorted →
      ALGSTR_0.add (G_Matrix_over h0 hadd hn).toAddMagma A B = addMat F.toAddMagma n A B :=
    fun A B hA hB => hbinApp A B hA hB
  have toMem : ∀ A, STRUCT_0.isElement A (G_Matrix_over h0 hadd hn).toOneSorted → A ∈ matricesOver n F.toOneSorted :=
    fun A hA => (SUBSET_1.isElement_iff_mem (fun hE => hE (XBOOLE_0.th7 hMne))).mp hA
  refine ⟨?_, hMne, ?_, ?_, ?_⟩
  · intro A B hAe hBe
    have hA := toMem A hAe
    have hB := toMem B hBe
    rw [haddEq A B hA hB, haddEq B A hB hA]
    exact th31 hF.1 hadd hn ((th30 hn).mp hA) ((th30 hn).mp hB)
  · intro A B C hAe hBe hCe
    have hA := toMem A hAe
    have hB := toMem B hBe
    have hC := toMem C hCe
    have hAB : addMat F.toAddMagma n A B ∈ matricesOver n F.toOneSorted :=
      (th30 hn).mpr (addMat_spec (K := F.toAddMagma) hadd hn ((th30 hn).mp hA) ((th30 hn).mp hB)).1
    have hBC : addMat F.toAddMagma n B C ∈ matricesOver n F.toOneSorted :=
      (th30 hn).mpr (addMat_spec (K := F.toAddMagma) hadd hn ((th30 hn).mp hB) ((th30 hn).mp hC)).1
    rw [haddEq A B hA hB, haddEq _ C hAB hC, haddEq B C hB hC, haddEq A _ hA hBC]
    exact th32 hF.2.2.1 hadd hn ((th30 hn).mp hA) ((th30 hn).mp hB) ((th30 hn).mp hC)
  · intro A hAe
    have hA := toMem A hAe
    have hZ : zeroMat F.toZeroStr n ∈ matricesOver n F.toOneSorted :=
      (th30 hn).mpr (zeroMat_isMatrixOf (K := F.toZeroStr) h0 hn)
    change ALGSTR_0.add (G_Matrix_over h0 hadd hn).toAddMagma A (zeroMat F.toZeroStr n) = A
    rw [haddEq A _ hA hZ]
    exact th33 h0 hF.2.2.2.1 hadd hn ((th30 hn).mp hA)
  · intro A hAe
    have hA := toMem A hAe
    have hneg : ∀ x, x ∈ F.carrier → ALGSTR_0.neg F x ∈ F.carrier := fun x hx => (hRC x hx).1
    have hNA : negMat F n A ∈ matricesOver n F.toOneSorted :=
      (th30 hn).mpr (negMat_spec hneg hn ((th30 hn).mp hA)).1
    refine ⟨negMat F n A, SUBSET_1.isElement_of hNA, ?_⟩
    rw [haddEq A _ hA hNA]
    exact th34 h0 hRC hadd hn ((th30 hn).mp hA)

-- ============================================================================
-- Indices Bounds, Values F, and Cardinality Bound (Def16, Th35..Th47)
-- ============================================================================

/-- Mizar MATRIX_1:35: any two 0 × n and 0 × m matrices over K are equal. -/
theorem th35 {D n m M1 M2 : TarskiSet.{u}}
    (h1 : isMatrixOf (∅ : TarskiSet.{u}) n D M1) (h2 : isMatrixOf (∅ : TarskiSet.{u}) m D M2) :
    M1 = M2 := by
  have h1e : M1 = (∅ : TarskiSet.{u}) := by
    have hdom : RELAT_1.dom M1 = (∅ : TarskiSet.{u}) := by
      rw [← FINSEQ_1.def3 h1.1.1.1, h1.2.1, FINSEQ_1.seg_zero]
    exact RELAT_1.th41 h1.1.1.1.1.1 (Or.inl hdom)
  have h2e : M2 = (∅ : TarskiSet.{u}) := by
    have hdom : RELAT_1.dom M2 = (∅ : TarskiSet.{u}) := by
      rw [← FINSEQ_1.def3 h2.1.1.1, h2.2.1, FINSEQ_1.seg_zero]
    exact RELAT_1.th41 h2.1.1.1.1.1 (Or.inl hdom)
  exact h1e.trans h2e.symm

/-- Mizar MATRIX_1:36: 1 ≤ i ≤ len M ∧ 1 ≤ j ≤ width M → [i, j] ∈ Indices M. -/
theorem th36 {D M i j : TarskiSet.{u}} (hM : isMatrix D M)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hi1 : XXREAL_0.le FUNCT_3.one i) (hi2 : XXREAL_0.le i (FINSEQ_1.len M))
    (hj1 : XXREAL_0.le FUNCT_3.one j) (hj2 : XXREAL_0.le j (width M)) :
    TARSKI.pair i j ∈ Indices M := by
  unfold Indices
  rw [← FINSEQ_1.def3 hM.1.1]
  exact (ZFMISC_1.th87).mpr
    ⟨(FINSEQ_1.th1 hi).mpr ⟨hi1, hi2⟩,
     (FINSEQ_1.th1 hj).mpr ⟨hj1, hj2⟩⟩

/-- Mizar MATRIX_1:37: for M : Matrix of n, m, D, 1 ≤ i ≤ n ∧ 1 ≤ j ≤ m → [i, j] ∈ Indices M. -/
theorem th37 {D n m M i j : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hM : isMatrixOf n m D M)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hi1 : XXREAL_0.le FUNCT_3.one i) (hi2 : XXREAL_0.le i n)
    (hj1 : XXREAL_0.le FUNCT_3.one j) (hj2 : XXREAL_0.le j m) :
    TARSKI.pair i j ∈ Indices M := by
  have h1leN : XXREAL_0.le FUNCT_3.one n :=
    XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hi) (nat_isExtReal hn) hi1 hi2
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := by
    refine ⟨NAT_1.th2 hn, fun h0 => ?_⟩
    rw [← h0] at h1leN
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural)
      (nat_isExtReal one_isNatural) (NAT_1.th2 one_isNatural) h1leN)
  have ⟨_, _, hind⟩ := th23 hpos hM
  rw [hind]
  exact (ZFMISC_1.th87).mpr
    ⟨(FINSEQ_1.th1 hi).mpr ⟨hi1, hi2⟩, (FINSEQ_1.th1 hj).mpr ⟨hj1, hj2⟩⟩

/-- Mizar MATRIX_1:38: [i, j] ∈ Indices M → 1 ≤ i ≤ len M ∧ 1 ≤ j ≤ width M. -/
theorem th38 {M i j : TarskiSet.{u}} (hM : FINSEQ_1.isFinSequence M)
    (hij : TARSKI.pair i j ∈ Indices M) :
    ORDINAL1.isNatural i ∧ XXREAL_0.le FUNCT_3.one i ∧ XXREAL_0.le i (FINSEQ_1.len M) ∧
    ORDINAL1.isNatural j ∧ XXREAL_0.le FUNCT_3.one j ∧ XXREAL_0.le j (width M) := by
  unfold Indices at hij
  rw [← FINSEQ_1.def3 hM] at hij
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have ⟨hiO, hi1, hi2⟩ := (FINSEQ_1.def1 (FINSEQ_1.len M) i).mp hi
  have ⟨hjO, hj1, hj2⟩ := (FINSEQ_1.def1 (width M) j).mp hj
  exact ⟨hiO, hi1, hi2, hjO, hj1, hj2⟩

/-- Mizar MATRIX_1:39: for M : Matrix of n, m, D, [i, j] ∈ Indices M → 1 ≤ i ≤ n ∧ 1 ≤ j ≤ m. -/
theorem th39 {D n m M i j : TarskiSet.{u}} (hM : isMatrixOf n m D M)
    (hij : TARSKI.pair i j ∈ Indices M) :
    ORDINAL1.isNatural i ∧ XXREAL_0.le FUNCT_3.one i ∧ XXREAL_0.le i n ∧
    ORDINAL1.isNatural j ∧ XXREAL_0.le FUNCT_3.one j ∧ XXREAL_0.le j m := by
  have ⟨hiN, hi1, hi2, hjN, hj1, hj2⟩ := th38 hM.1.1.1 hij
  have hnN : ORDINAL1.isNatural n := hM.2.1 ▸ FINSEQ_1.len_isNatural hM.1.1.1
  rw [hM.2.1] at hi2
  have h1leN : XXREAL_0.le FUNCT_3.one n :=
    XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hiN) (nat_isExtReal hnN) hi1 hi2
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) := by
    rw [hM.2.1]
    refine ⟨NAT_1.th2 hnN, fun h0 => ?_⟩
    rw [← h0] at h1leN
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural)
      (nat_isExtReal one_isNatural) (NAT_1.th2 one_isNatural) h1leN)
  have hw : width M = m := ((th20 hM.1 hpos).mp (hM.2.1 ▸ hM)).symm
  rw [hw] at hj2
  exact ⟨hiN, hi1, hi2, hjN, hj1, hj2⟩

/-- Mizar MATRIX_1:def 16: Values F = Union (rngs F). -/
noncomputable def Values (F : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.Union (FUNCT_6.rngs F)

/-- Mizar MATRIX_1:40: for M : FinSequence of D* and i ∈ dom M, M.i is a FinSequence of D. -/
theorem th40 {D M i : TarskiSet.{u}} (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M)
    (hi : i ∈ RELAT_1.dom M) : FINSEQ_1.isFinSequenceOf D (FUNCT_1.apply M i) :=
  finSeq_of_finSeqs_mem.mp (hM.2 _ ((mem_rng_iff_apply hM.1.1).mpr ⟨i, hi, rfl⟩))

private theorem rngs_dom_eq {D M : TarskiSet.{u}}
    (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M) :
    RELAT_1.dom (FUNCT_6.rngs M) = RELAT_1.dom M := by
  apply TARSKI.extensionality
  intro i
  rw [(FUNCT_6.def3 M).1, FUNCT_6.th19 hM.1.1]
  exact ⟨fun h => h.1, fun hi => ⟨hi, (th40 hM hi).1.1⟩⟩

/-- Mizar MATRIX_1:41: Values M = union {rng f | f ∈ rng M}. -/
theorem th41 {D M : TarskiSet.{u}} (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M) :
    ∀ y, y ∈ Values M ↔ ∃ f, FINSEQ_1.isFinSequenceOf D f ∧ f ∈ RELAT_1.rng M ∧ y ∈ RELAT_1.rng f := by
  intro y
  unfold Values CARD_3.Union
  rw [TARSKI.def4]
  have hrf := FUNCT_6.rngs_isFunction M
  constructor
  · rintro ⟨Y, hy, hY⟩
    rcases (mem_rng_iff_apply hrf).mp hY with ⟨i, hi, rfl⟩
    have hiM : i ∈ RELAT_1.dom M := (rngs_dom_eq hM) ▸ hi
    have hfi : FINSEQ_1.isFinSequenceOf D (FUNCT_1.apply M i) := th40 hM hiM
    have heq := (FUNCT_6.th22 hM.1.1 hfi.1.1 hiM rfl).2.2.2
    rw [heq] at hy
    exact ⟨FUNCT_1.apply M i, hfi, (mem_rng_iff_apply hM.1.1).mpr ⟨i, hiM, rfl⟩, hy⟩
  · rintro ⟨f, hfD, hf_rng, hy⟩
    rcases (mem_rng_iff_apply hM.1.1).mp hf_rng with ⟨i, hiM, hfi_eq⟩
    have h22 := FUNCT_6.th22 hM.1.1 hfD.1.1 hiM hfi_eq.symm
    exact ⟨RELAT_1.rng f, hy, h22.2.2.2 ▸ (mem_rng_iff_apply hrf).mpr ⟨i, h22.2.2.1, rfl⟩⟩

/-- Mizar MATRIX_1 registration 6: Values M is finite for any M : FinSequence of D*. -/
theorem Values_isFinite {D M : TarskiSet.{u}}
    (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) M) :
    FINSET_1.isFinite (Values M) := by
  unfold Values CARD_3.Union
  have hrf := FUNCT_6.rngs_isFunction M
  have hMdom_fin : FINSET_1.isFinite (RELAT_1.dom M) := by
    rw [← FINSEQ_1.def3 hM.1]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hM.1)
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng (FUNCT_6.rngs M)) := by
    rw [← RELAT_1.th113]
    exact FINSET_1.th5 hrf (by rw [rngs_dom_eq hM]; exact hMdom_fin)
  have hfm : FINSET_1.isFiniteMembered (RELAT_1.rng (FUNCT_6.rngs M)) := by
    intro Y hY
    rcases (mem_rng_iff_apply hrf).mp hY with ⟨i, hi, rfl⟩
    have hiM : i ∈ RELAT_1.dom M := (rngs_dom_eq hM) ▸ hi
    have hfi := th40 hM hiM
    rw [(FUNCT_6.th22 hM.1.1 hfi.1.1 hiM rfl).2.2.2]
    exact finSeq_isFinite_rng hfi.1
  exact FINSET_1.union_finite_finiteMembered hrng_fin hfm

/-- Mizar MATRIX_1:42: for M : Matrix of D, i ∈ dom M ∧ M.i = f → len f = width M. -/
theorem th42 {D M i f : TarskiSet.{u}} (hM : isMatrix D M)
    (hi : i ∈ RELAT_1.dom M) (hf : FUNCT_1.apply M i = f) :
    FINSEQ_1.len f = width M := by
  have hpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len M) := by
    rw [nat_pos_iff_ne_zero (FINSEQ_1.len_isNatural hM.1.1)]
    intro h0; rw [← FINSEQ_1.def3 hM.1.1, h0, FINSEQ_1.seg_zero] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have hf_rng : f ∈ RELAT_1.rng M := (mem_rng_iff_apply hM.1.1.1).mpr ⟨i, hi, hf⟩
  have hfD : FINSEQ_1.isFinSequenceOf D f := finSeq_of_finSeqs_mem.mp (hM.1.2 f hf_rng)
  exact ((th20 hM hpos).mpr rfl).2.2 f hfD hf_rng

/-- Mizar MATRIX_1:43: for M : Matrix of D, i ∈ dom M ∧ M.i = f ∧ j ∈ dom f → [i, j] ∈ Indices M. -/
theorem th43 {D M i j f : TarskiSet.{u}} (hM : isMatrix D M)
    (hi : i ∈ RELAT_1.dom M) (hf : FUNCT_1.apply M i = f) (hj : j ∈ RELAT_1.dom f) :
    TARSKI.pair i j ∈ Indices M := by
  have hfD : FINSEQ_1.isFinSequenceOf D f := hf ▸ th40 hM.1 hi
  have hlen : FINSEQ_1.len f = width M := th42 hM hi hf
  rw [← FINSEQ_1.def3 hfD.1, hlen] at hj
  exact (ZFMISC_1.th87).mpr ⟨hi, hj⟩

/-- Mizar MATRIX_1:44: for M : Matrix of D, [i, j] ∈ Indices M ∧ M.i = f → len f = width M ∧ j ∈ dom f. -/
theorem th44 {D M i j f : TarskiSet.{u}} (hM : isMatrix D M)
    (hij : TARSKI.pair i j ∈ Indices M) (hf : FUNCT_1.apply M i = f) :
    FINSEQ_1.len f = width M ∧ j ∈ RELAT_1.dom f := by
  have ⟨hi, hj⟩ := (ZFMISC_1.th87).mp hij
  have hfD : FINSEQ_1.isFinSequenceOf D f := hf ▸ th40 hM.1 hi
  have hlen : FINSEQ_1.len f = width M := th42 hM hi hf
  exact ⟨hlen, by rw [← FINSEQ_1.def3 hfD.1, hlen]; exact hj⟩

/-- Mizar MATRIX_1:45: Values M = {M*(i, j) | [i, j] ∈ Indices M}. -/
theorem th45 {D M : TarskiSet.{u}} (hM : isMatrix D M) :
    ∀ y, y ∈ Values M ↔ ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
      TARSKI.pair i j ∈ Indices M ∧ y = entry M i j := by
  intro y
  rw [th41 hM.1]
  constructor
  · rintro ⟨f, hfD, hf_rng, hy⟩
    rcases (mem_rng_iff_apply hM.1.1.1).mp hf_rng with ⟨i, hi, rfl⟩
    rcases (mem_rng_iff_apply hfD.1.1).mp hy with ⟨j, hj, rfl⟩
    have hij : TARSKI.pair i j ∈ Indices M := th43 hM hi rfl hj
    have ⟨hiN, _, _, hjN, _, _⟩ := th38 hM.1.1 hij
    exact ⟨i, j, hiN, hjN, hij, rfl⟩
  · rintro ⟨i, j, _, _, hij, rfl⟩
    have ⟨hi, _⟩ := (ZFMISC_1.th87).mp hij
    have hfD : FINSEQ_1.isFinSequenceOf D (FUNCT_1.apply M i) := th40 hM.1 hi
    have ⟨_, hj⟩ := th44 hM hij rfl
    exact ⟨FUNCT_1.apply M i, hfD, (mem_rng_iff_apply hM.1.1.1).mpr ⟨i, hi, rfl⟩,
      (mem_rng_iff_apply hfD.1.1).mpr ⟨j, hj, rfl⟩⟩

/-- Mizar MATRIX_1:46: card (Values M) ≤ (len M) * (width M). -/
theorem th46 {D M : TarskiSet.{u}} (hM : isMatrix D M) :
    CARD_1.card (Values M) ⊆ XCMPLX_0.mul (FINSEQ_1.len M) (width M) := by
  rcases FUNCT_1.sch_Lambda (Indices M) (fun p => entry M (XTUPLE_0.fst p) (XTUPLE_0.snd p)) with
    ⟨g, hgfn, hgdom, hgapp⟩
  have hsub : Values M ⊆ RELAT_1.rng g := by
    intro y hy
    rcases (th45 hM y).mp hy with ⟨i, j, _, _, hij, rfl⟩
    have hmem : TARSKI.pair i j ∈ RELAT_1.dom g := hgdom.symm ▸ hij
    have hval : FUNCT_1.apply g (TARSKI.pair i j) = entry M i j := by
      have := hgapp (TARSKI.pair i j) hij
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at this
      exact this
    exact (mem_rng_iff_apply hgfn).mpr ⟨TARSKI.pair i j, hmem, hval⟩
  have h1 : CARD_1.card (Values M) ⊆ CARD_1.card (RELAT_1.rng g) := CARD_1.th11 hsub
  have h2 : CARD_1.card (RELAT_1.rng g) ⊆ CARD_1.card (RELAT_1.dom g) := by
    rw [← RELAT_1.th113]
    exact CARD_1.th67 hgfn
  have hdom_card : CARD_1.card (RELAT_1.dom g) = XCMPLX_0.mul (FINSEQ_1.len M) (width M) := by
    rw [hgdom]; unfold Indices; rw [← FINSEQ_1.def3 hM.1.1]
    have hfin1 : FINSET_1.isFinite (FINSEQ_1.Seg (FINSEQ_1.len M)) :=
      FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hM.1.1)
    have hfin2 : FINSET_1.isFinite (FINSEQ_1.Seg (width M)) :=
      FINSEQ_1.seg_isFinite (width_isNatural M)
    rw [CARD_2.th46 hfin1 hfin2, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hM.1.1),
        FINSEQ_1.th57 (width_isNatural M)]
  exact fun x hx => hdom_card ▸ h2 x (h1 x hx)

/-- Mizar MATRIX_1:47: 1 ≤ i ≤ len M ∧ 1 ≤ j ≤ width M → M*(i, j) ∈ Values M. -/
theorem th47 {D M i j : TarskiSet.{u}} (hM : isMatrix D M)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hi1 : XXREAL_0.le FUNCT_3.one i) (hi2 : XXREAL_0.le i (FINSEQ_1.len M))
    (hj1 : XXREAL_0.le FUNCT_3.one j) (hj2 : XXREAL_0.le j (width M)) :
    entry M i j ∈ Values M :=
  (th45 hM _).mpr ⟨i, j, hi, hj, th36 hM hi hj hi1 hi2 hj1 hj2, rfl⟩

end MATRIX_1

end
