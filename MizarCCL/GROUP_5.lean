module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_2
public import MizarCCL.GROUP_3
public import MizarCCL.GROUP_4

/-!
# GROUP_5 — Commutator and Center of a Group

Lean 4 translation of vendor/mml/group_5.miz (index 196 of 368).

Translates all 10 definitions (conjSeq / F |^ a, comm / [.a,b.], comm3 / [.a,b,c.],
commutatorsSet, commutatorsSub, commutators, commSubSet, commSub, derivedSubgroup / G',
center) and all 82 theorems (th1–th82, 0 canceled), including the Hall–Witt identity
(th46), commutator subgroup normality and bilinearity (th68–th71), the derived subgroup
index-2 inclusion (th76), and properties of the center (th77–th82).
-/

@[expose] public section

namespace GROUP_5

open TarskiSet
open scoped XBOOLE_0

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  eq_of_sub (fun x hx => (h x).mp hx) (fun x hx => (h x).mpr hx)

private theorem mem_elem {G : ALGSTR_0.MultMagma.{u}} {a : TarskiSet.{u}}
    (ha : a ∈ G.carrier) : STRUCT_0.isElement a G.toOneSorted :=
  SUBSET_1.isElement_of ha

private theorem elem_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a G.toOneSorted) : a ∈ G.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) ha

private theorem one_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    GROUP_1.oneG G ∈ G.carrier :=
  elem_mem hne (GROUP_1.oneG_isElement G)

private theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    ALGSTR_0.mul G a b ∈ G.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement G (mem_elem ha) (mem_elem hb))

private theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (a : TarskiSet.{u}) : GROUP_1.invG G a ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G a)

private theorem conj_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_3.conj G a b ∈ G.carrier :=
  mul_mem hne (mul_mem hne (inv_mem hne b) ha) hb

private theorem mul_assoc {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G a b) c = ALGSTR_0.mul G a (ALGSTR_0.mul G b c) :=
  hG.2.2 a b c (mem_elem ha) (mem_elem hb) (mem_elem hc)

private theorem mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G a (GROUP_1.oneG G) = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).1

private theorem one_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.oneG G) a = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).2

private theorem mul_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G a (GROUP_1.invG G a) = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem ha)).1

private theorem inv_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.invG G a) a = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem ha)).2

private theorem inv_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.invG G (GROUP_1.oneG G) = GROUP_1.oneG G :=
  GROUP_1.th8 hG

private theorem inv_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.invG G (GROUP_1.invG G a) = a :=
  GROUP_1.invG_involutive hG (mem_elem ha)

private theorem inv_mul_rev {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_1.invG G (ALGSTR_0.mul G a b) = ALGSTR_0.mul G (GROUP_1.invG G b) (GROUP_1.invG G a) :=
  GROUP_1.th16 hG (mem_elem ha) (mem_elem hb)

private theorem pow_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a i : TarskiSet.{u}} (ha : a ∈ G.carrier) (hi : INT_1.isInteger i) :
    GROUP_1.pow G a i ∈ G.carrier :=
  elem_mem hne (GROUP_1.pow_isElement hne ha hi)

private theorem dom_eq_seg {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) :=
  (FINSEQ_1.def3 hp).symm

private theorem mem_rng_of_mem_dom {f k : TarskiSet.{u}} (hf : FUNCT_1.isFunctionLike f)
    (hk : k ∈ RELAT_1.dom f) : FUNCT_1.apply f k ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf).mpr ⟨k, hk, rfl⟩

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    INT_1.isInteger n :=
  NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn)

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, ?_⟩
  rw [FINSEQ_1.th31 hp.1 hq.1]
  intro x hx
  exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (hp.2 x) (hq.2 x)

private theorem singletonSeq_isFinSequenceOf {D a : TarskiSet.{u}} (ha : a ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq a) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence a, ?_⟩
  rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2]
  intro x hx; rw [(TARSKI.def1 a x).mp hx]; exact ha

private theorem len_singletonSeq (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

-- ============================================================================
-- Section 1: Preliminary Subgroup & Conjugation Theorems (Th1–Th8)
-- ============================================================================

/-- Mizar GROUP_5:1: x ∈ (1).G ↔ x = 1_G. -/
theorem th1 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (x : TarskiSet.{u}) :
    x ∈ (GROUP_2.trivialSubgroup hG).carrier ↔ x = GROUP_1.oneG G := by
  rw [GROUP_2.trivialSubgroup_carrier]
  exact TARSKI.def1 (GROUP_1.oneG G) x

/-- Mizar GROUP_5:2: a ∈ H → b ∈ H → a |^ b ∈ H. -/
theorem th2 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a b : TarskiSet.{u}}
    (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    GROUP_3.conj G a b ∈ H.carrier := by
  unfold GROUP_3.conj
  exact GROUP_2.th50 hG.1 hH (GROUP_2.th50 hG.1 hH (GROUP_2.th51 hG hH hb) ha) hb

/-- Mizar GROUP_5:3: for normal N, a ∈ N → a |^ b ∈ N. -/
theorem th3 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a b : TarskiSet.{u}} (ha : a ∈ N.carrier) (hb : b ∈ G.carrier) :
    GROUP_3.conj G a b ∈ N.carrier := by
  have h1 : GROUP_3.conj G a b ∈ (GROUP_3.subConj hG hN hb).carrier := by
    rw [GROUP_3.th58 hG hN hb]
    exact ⟨a, hN.2.2.1 a ha, rfl, ha⟩
  rw [hNorm b hb] at h1
  exact h1

/-- Mizar GROUP_5:4: x ∈ H1 * H2 ↔ ∃ a b, x = a * b ∧ a ∈ H1 ∧ b ∈ H2. -/
theorem th4 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (_h1 : GROUP_2.isSubgroup H1 G) (_h2 : GROUP_2.isSubgroup H2 G) (x : TarskiSet.{u}) :
    x ∈ GROUP_4.subProd G H1 H2 ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = ALGSTR_0.mul G a b ∧
        a ∈ H1.carrier ∧ b ∈ H2.carrier := by
  unfold GROUP_4.subProd
  exact GROUP_2.th8 hG.1

/-- Mizar GROUP_5:5: if H1 * H2 = H2 * H1, then x ∈ H1 "\/" H2 ↔ ∃ a b, x = a * b ∧ a ∈ H1 ∧ b ∈ H2. -/
theorem th5 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G)
    (hcomm : GROUP_4.subProd G H1 H2 = GROUP_4.subProd G H2 H1) (x : TarskiSet.{u}) :
    x ∈ (GROUP_4.subJoin hG h1 h2).carrier ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = ALGSTR_0.mul G a b ∧
        a ∈ H1.carrier ∧ b ∈ H2.carrier := by
  rw [GROUP_4.th51 hG h1 h2 hcomm]
  exact th4 hG h1 h2 x

/-- Mizar GROUP_5:6: in a commutative group, x ∈ H1 "\/" H2 ↔ ∃ a b, x = a * b ∧ a ∈ H1 ∧ b ∈ H2. -/
theorem th6 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (x : TarskiSet.{u}) :
    x ∈ (GROUP_4.subJoin hG h1 h2).carrier ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = ALGSTR_0.mul G a b ∧
        a ∈ H1.carrier ∧ b ∈ H2.carrier := by
  apply th5 hG h1 h2
  apply eq_of_mem
  intro y
  rw [th4 hG h1 h2, th4 hG h2 h1]
  constructor
  · rintro ⟨a, b, haG, hbG, rfl, ha1, hb2⟩
    exact ⟨b, a, hbG, haG,
      hcomm a b (mem_elem haG) (mem_elem hbG), hb2, ha1⟩
  · rintro ⟨b, a, hbG, haG, rfl, hb2, ha1⟩
    exact ⟨a, b, haG, hbG,
      hcomm b a (mem_elem hbG) (mem_elem haG), ha1, hb2⟩

/-- Mizar GROUP_5:8: for normal N, H * N = N * H. -/
theorem th8 {G H N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) :
    GROUP_4.subProd G H N = GROUP_4.subProd G N H := by
  apply eq_of_mem
  intro x
  rw [th4 hG hH hN, th4 hG hN hH]
  constructor
  · rintro ⟨a, b, haG, hbG, rfl, haH, hbN⟩
    have hcN : GROUP_3.conj G b (GROUP_1.invG G a) ∈ N.carrier :=
      th3 hG hN hNorm hbN (inv_mem hG.1 a)
    refine ⟨GROUP_3.conj G b (GROUP_1.invG G a), a, hN.2.2.1 _ hcN, haG, ?_, hcN, haH⟩
    unfold GROUP_3.conj
    rw [inv_inv hG haG, mul_assoc hG (mul_mem hG.1 haG hbG) (inv_mem hG.1 a) haG,
        inv_mul hG haG, mul_one hG (mul_mem hG.1 haG hbG)]
  · rintro ⟨b, a, hbG, haG, rfl, hbN, haH⟩
    have hcN : GROUP_3.conj G b a ∈ N.carrier := th3 hG hN hNorm hbN haG
    refine ⟨a, GROUP_3.conj G b a, haG, hN.2.2.1 _ hcN, ?_, haH, hcN⟩
    unfold GROUP_3.conj
    rw [← mul_assoc hG haG (mul_mem hG.1 (inv_mem hG.1 a) hbG) haG,
        ← mul_assoc hG haG (inv_mem hG.1 a) hbG,
        mul_inv hG haG, one_mul hG hbG]

/-- Mizar GROUP_5:7: for normal N1, N2, x ∈ N1 "\/" N2 ↔ ∃ a b, x = a * b ∧ a ∈ N1 ∧ b ∈ N2. -/
theorem th7 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup N1 G) (h2 : GROUP_2.isSubgroup N2 G)
    (_hn1 : GROUP_3.isNormal hG N1 h1) (hn2 : GROUP_3.isNormal hG N2 h2) (x : TarskiSet.{u}) :
    x ∈ (GROUP_4.subJoin hG h1 h2).carrier ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = ALGSTR_0.mul G a b ∧
        a ∈ N1.carrier ∧ b ∈ N2.carrier :=
  th5 hG h1 h2 (th8 hG h1 h2 hn2) x

-- ============================================================================
-- Section 2: Conjugation of a Finite Sequence F |^ a (Def1, Th9–Th15)
-- ============================================================================

theorem conjSeq_exists {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    ∃ p, FINSEQ_1.isFinSequenceOf G.carrier p ∧
      FINSEQ_1.len p = FINSEQ_1.len F ∧
      ∀ k, k ∈ RELAT_1.dom F → FUNCT_1.apply p k = GROUP_3.conj G (FUNCT_1.apply F k) a := by
  have ⟨hFseq, hFrng⟩ := hF
  have hlen : ORDINAL1.isNatural (FINSEQ_1.len F) := FINSEQ_1.len_isNatural hFseq
  have hsch := FINSEQ_1.sch_SeqLambda hlen (fun k => GROUP_3.conj G (FUNCT_1.apply F k) a)
  rcases hsch with ⟨p, hpseq, hlenp, hval⟩
  have hdom_eq : RELAT_1.dom p = RELAT_1.dom F := by
    rw [dom_eq_seg hpseq, hlenp, ← dom_eq_seg hFseq]
  have hrngp : RELAT_1.rng p ⊆ G.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hpseq.1.2).mp hy with ⟨k, hk, rfl⟩
    rw [hval k hk]
    have hkF : k ∈ RELAT_1.dom F := hdom_eq ▸ hk
    have hFk : FUNCT_1.apply F k ∈ G.carrier := hFrng _ (mem_rng_of_mem_dom hFseq.1.2 hkF)
    exact conj_mem hG.1 hFk ha
  refine ⟨p, ⟨hpseq, hrngp⟩, hlenp, fun k hk => hval k (hdom_eq.symm ▸ hk)⟩

/-- Mizar GROUP_5:def 1: F |^ a, entrywise conjugation of a finite sequence in G. -/
noncomputable def conjSeq (G : ALGSTR_0.MultMagma.{u}) (F a : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : GROUP_1.isGroup G ∧ FINSEQ_1.isFinSequenceOf G.carrier F ∧ a ∈ G.carrier then
    Classical.choose (conjSeq_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem conjSeq_spec {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    FINSEQ_1.isFinSequenceOf G.carrier (conjSeq G F a) ∧
      FINSEQ_1.len (conjSeq G F a) = FINSEQ_1.len F ∧
      ∀ k, k ∈ RELAT_1.dom F →
        FUNCT_1.apply (conjSeq G F a) k = GROUP_3.conj G (FUNCT_1.apply F k) a := by
  classical
  unfold conjSeq
  rw [dite_eq_left ⟨hG, hF, ha⟩]
  exact Classical.choose_spec (conjSeq_exists hG hF ha)

private theorem conjSeq_dom {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    RELAT_1.dom (conjSeq G F a) = RELAT_1.dom F := by
  have ⟨hcs, hlen, _⟩ := conjSeq_spec hG hF ha
  rw [dom_eq_seg hcs.1, hlen, ← dom_eq_seg hF.1]

/-- Mizar GROUP_5:9: (F1 |^ a) ^ (F2 |^ a) = (F1 ^ F2) |^ a. -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F1 F2 a : TarskiSet.{u}}
    (hF1 : FINSEQ_1.isFinSequenceOf G.carrier F1)
    (hF2 : FINSEQ_1.isFinSequenceOf G.carrier F2) (ha : a ∈ G.carrier) :
    FINSEQ_1.concat (conjSeq G F1 a) (conjSeq G F2 a) =
      conjSeq G (FINSEQ_1.concat F1 F2) a := by
  have ⟨h1, hlen1, hval1⟩ := conjSeq_spec hG hF1 ha
  have ⟨h2, hlen2, hval2⟩ := conjSeq_spec hG hF2 ha
  have h12 : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.concat F1 F2) :=
    concat_isFinSequenceOf hF1 hF2
  have ⟨hc, hlenc, hvalc⟩ := conjSeq_spec hG h12 ha
  have hcat := concat_isFinSequenceOf h1 h2
  have hlen_lhs : FINSEQ_1.len (FINSEQ_1.concat (conjSeq G F1 a) (conjSeq G F2 a)) =
      FINSEQ_1.len (conjSeq G (FINSEQ_1.concat F1 F2) a) := by
    rw [FINSEQ_1.th22 h1.1 h2.1, hlen1, hlen2, hlenc, FINSEQ_1.th22 hF1.1 hF2.1]
  apply FINSEQ_1.th14 hcat.1 hc.1 hlen_lhs
  intro k hkN hk1 hklen
  rw [hlen_lhs] at hklen
  have hkdom : k ∈ RELAT_1.dom (FINSEQ_1.concat F1 F2) := by
    rw [dom_eq_seg h12.1, ← hlenc]
    exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, hklen⟩
  rw [hvalc k hkdom]
  rcases FINSEQ_1.th25 hF1.1 hF2.1 hkN hkdom with hk1dom | ⟨n, hnN, hn2, rfl⟩
  · have hk1c : k ∈ RELAT_1.dom (conjSeq G F1 a) := (conjSeq_dom hG hF1 ha).symm ▸ hk1dom
    rw [(FINSEQ_1.def7 h1.1 h2.1).2.1 k hk1c, (FINSEQ_1.def7 hF1.1 hF2.1).2.1 k hk1dom, hval1 k hk1dom]
  · have hn2c : n ∈ RELAT_1.dom (conjSeq G F2 a) := (conjSeq_dom hG hF2 ha).symm ▸ hn2
    rw [← hlen1, (FINSEQ_1.def7 h1.1 h2.1).2.2 n hn2c, hlen1,
        (FINSEQ_1.def7 hF1.1 hF2.1).2.2 n hn2, hval2 n hn2]

/-- Mizar GROUP_5:10: (<*> the carrier of G) |^ a = ∅. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conjSeq G (∅ : TarskiSet.{u}) a = (∅ : TarskiSet.{u}) := by
  have hE : FINSEQ_1.isFinSequenceOf G.carrier (∅ : TarskiSet.{u}) :=
    ⟨FINSEQ_1.empty_isFinSequence, fun _ hx => ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.2 ▸ hx)).elim⟩
  have ⟨hcs, hlen, _⟩ := conjSeq_spec hG hE ha
  apply FINSEQ_1.th14 hcs.1 FINSEQ_1.empty_isFinSequence hlen
  intro k hkN hk1 hklen
  have hkdom : k ∈ RELAT_1.dom (∅ : TarskiSet.{u}) := by
    rw [dom_eq_seg FINSEQ_1.empty_isFinSequence, ← hlen]
    exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, hklen⟩
  rw [RELAT_1.th38.1] at hkdom
  exact ((XBOOLE_0.empty_iff k).mp hkdom).elim

/-- Mizar GROUP_5:11: <* a *> |^ b = <* a |^ b *>. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conjSeq G (FINSEQ_1.singletonSeq a) b = FINSEQ_1.singletonSeq (GROUP_3.conj G a b) := by
  have hF : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.singletonSeq a) :=
    singletonSeq_isFinSequenceOf ha
  have ⟨hcs, hlen, hval⟩ := conjSeq_spec hG hF hb
  rw [len_singletonSeq] at hlen
  apply FINSEQ_1.th14 hcs.1 (FINSEQ_1.singletonSeq_isFinSequence _) (hlen.trans (len_singletonSeq _).symm)
  intro k hkN hk1 hklen
  rw [hlen] at hklen
  have hk_eq : k = FUNCT_3.one :=
    XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hkN))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ARYTM_3.lm2)) hklen hk1
  subst hk_eq
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq a) := by
    rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1]
    exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, hklen⟩
  rw [hval FUNCT_3.one h1dom,
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2,
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence (GROUP_3.conj G a b))).mp rfl).2]

/-- Mizar GROUP_5:12: <* a, b *> |^ c = <* a |^ c, b |^ c *>. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    conjSeq G (FINSEQ_1.pairSeq a b) c =
      FINSEQ_1.pairSeq (GROUP_3.conj G a c) (GROUP_3.conj G b c) := by
  have hFa := singletonSeq_isFinSequenceOf ha
  have hFb := singletonSeq_isFinSequenceOf hb
  unfold FINSEQ_1.pairSeq
  rw [← th9 hG hFa hFb hc, th11 hG ha hc, th11 hG hb hc]

/-- Mizar GROUP_5:13: <* a, b, c *> |^ d = <* a |^ d, b |^ d, c |^ d *>. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c d : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) (hd : d ∈ G.carrier) :
    conjSeq G (FINSEQ_1.tripleSeq a b c) d =
      FINSEQ_1.tripleSeq (GROUP_3.conj G a d) (GROUP_3.conj G b d) (GROUP_3.conj G c d) := by
  have hFa := singletonSeq_isFinSequenceOf ha
  have hFb := singletonSeq_isFinSequenceOf hb
  have hFc := singletonSeq_isFinSequenceOf hc
  have hFab : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.pairSeq a b) :=
    concat_isFinSequenceOf hFa hFb
  change conjSeq G (FINSEQ_1.concat (FINSEQ_1.pairSeq a b) (FINSEQ_1.singletonSeq c)) d =
    FINSEQ_1.concat (FINSEQ_1.pairSeq (GROUP_3.conj G a d) (GROUP_3.conj G b d))
      (FINSEQ_1.singletonSeq (GROUP_3.conj G c d))
  rw [← th9 hG hFab hFc hd, th12 hG ha hb hd, th11 hG hc hd]

/-- Mizar GROUP_5:14: Product (F |^ a) = (Product F) |^ a. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    GROUP_4.Product G (conjSeq G F a) = GROUP_3.conj G (GROUP_4.Product G F) a := by
  refine FINSEQ_1.sch_IndSeq (fun p =>
    FINSEQ_1.isFinSequenceOf G.carrier p →
      GROUP_4.Product G (conjSeq G p a) = GROUP_3.conj G (GROUP_4.Product G p) a) ?_ ?_ F hF.1 hF
  · intro _
    rw [th10 hG ha, GROUP_4.th8 hG, GROUP_3.th17 hG ha]
  · intro p x hp ih hpx
    have hFrng := hpx.2
    have hprng : RELAT_1.rng p ⊆ G.carrier := fun y hy =>
      hFrng y ((FINSEQ_1.th31 hp (FINSEQ_1.singletonSeq_isFinSequence x)).symm ▸
        (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
    have hxG : x ∈ G.carrier :=
      hFrng x ((FINSEQ_1.th31 hp (FINSEQ_1.singletonSeq_isFinSequence x)).symm ▸
        (XBOOLE_0.def3 _ _ x).mpr (Or.inr (by
          rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
          exact (TARSKI.def1 x x).mpr rfl)))
    have hpG : FINSEQ_1.isFinSequenceOf G.carrier p := ⟨hp, hprng⟩
    have hxSeq := singletonSeq_isFinSequenceOf hxG
    have ⟨hcp, _, _⟩ := conjSeq_spec hG hpG ha
    have hPp : GROUP_4.Product G p ∈ G.carrier :=
      GROUP_4.Product_mem hG hpG
    rw [← th9 hG hpG hxSeq ha, th11 hG hxG ha,
        GROUP_4.th6 hG hcp (conj_mem hG.1 hxG ha),
        GROUP_4.th6 hG hpG hxG,
        ih hpG,
        GROUP_3.th23 hG hPp hxG ha]

/-- Mizar GROUP_5:15: (F |^ a) |^ I = (F |^ I) |^ a (when len F = len I). -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F I a : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf G.carrier F)
    (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len I) (ha : a ∈ G.carrier) :
    GROUP_4.powSeq G (conjSeq G F a) I = conjSeq G (GROUP_4.powSeq G F I) a := by
  have ⟨hFa, hlenFa, hvalFa⟩ := conjSeq_spec hG hF ha
  have hlenFaI : FINSEQ_1.len (conjSeq G F a) = FINSEQ_1.len I := hlenFa.trans hlen
  have ⟨hLseq, hLlen, hLval⟩ := GROUP_4.powSeq_spec (G := G) (I := I) hFa.1
  have ⟨hFIseq0, hFIlen, hFIval⟩ := GROUP_4.powSeq_spec (G := G) (I := I) hF.1
  have hFIseq := GROUP_4.powSeq_isFinSequenceOf hG.1 hF hI hlen
  have ⟨hRseq, hRlen, hRval⟩ := conjSeq_spec hG hFIseq ha
  have hlenLR : FINSEQ_1.len (GROUP_4.powSeq G (conjSeq G F a) I) =
      FINSEQ_1.len (conjSeq G (GROUP_4.powSeq G F I) a) := by
    rw [hLlen, hlenFa, hRlen, hFIlen]
  apply FINSEQ_1.th14 hLseq hRseq.1 hlenLR
  intro k hkN hk1 hklen
  have hkdomF : k ∈ RELAT_1.dom F := by
    rw [dom_eq_seg hF.1, ← hlenFa, ← hLlen]
    exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, hklen⟩
  have hkdomFa : k ∈ RELAT_1.dom (conjSeq G F a) := (conjSeq_dom hG hF ha).symm ▸ hkdomF
  have hkdomFI : k ∈ RELAT_1.dom (GROUP_4.powSeq G F I) := by
    rw [dom_eq_seg hFIseq.1, hFIlen, ← dom_eq_seg hF.1]
    exact hkdomF
  have hkdomI : k ∈ RELAT_1.dom I := by
    rw [dom_eq_seg hI.1, ← hlen, ← dom_eq_seg hF.1]
    exact hkdomF
  have hFk : FUNCT_1.apply F k ∈ G.carrier :=
    hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hkdomF, rfl⟩)
  have hIk : INT_1.isInteger (FUNCT_1.apply I k) :=
    hI.2 _ ((FUNCT_1.def3 hI.1.1.2).mpr ⟨k, hkdomI, rfl⟩)
  rw [hLval k hkdomFa, hRval k hkdomFI, hFIval k hkdomF, hvalFa k hkdomF]
  exact (GROUP_3.th28 hG hFk ha hIk).symm

-- ============================================================================
-- Section 3: Commutator [.a, b.] (Def2, Th16–Th38)
-- ============================================================================

/-- Mizar GROUP_5:def 2: commutator [.a, b.] = a" * b" * a * b. -/
noncomputable def comm (G : ALGSTR_0.MultMagma.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G b)) a) b

theorem comm_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b ∈ G.carrier :=
  mul_mem hne (mul_mem hne (mul_mem hne (inv_mem hne a) (inv_mem hne b)) ha) hb

/-- Mizar GROUP_5:16: five parenthesizations of [.a, b.]. -/
theorem th16 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G b)) a) b ∧
    comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (GROUP_1.invG G b) a)) b ∧
    comm G a b = ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) a) b) ∧
    comm G a b = ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (GROUP_1.invG G b) (ALGSTR_0.mul G a b)) ∧
    comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G b)) (ALGSTR_0.mul G a b) := by
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  have h1 : comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G b)) a) b := rfl
  have h2 : comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (GROUP_1.invG G b) a)) b := by
    unfold comm; rw [mul_assoc hG ha' hb' ha]
  have h3 : comm G a b = ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) a) b) := by
    rw [h2, mul_assoc hG ha' (mul_mem hG.1 hb' ha) hb]
  have h4 : comm G a b = ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G (GROUP_1.invG G b) (ALGSTR_0.mul G a b)) := by
    rw [h3, mul_assoc hG hb' ha hb]
  have h5 : comm G a b = ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G b)) (ALGSTR_0.mul G a b) := by
    unfold comm; rw [mul_assoc hG (mul_mem hG.1 ha' hb') ha hb]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Mizar GROUP_5:17: [.a, b.] = (b * a)" * (a * b). -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b = ALGSTR_0.mul G (GROUP_1.invG G (ALGSTR_0.mul G b a)) (ALGSTR_0.mul G a b) := by
  rw [(th16 hG ha hb).2.2.2.2, inv_mul_rev hG hb ha]

/-- Mizar GROUP_5:18: [.a, b.] = (b" |^ a) * b ∧ [.a, b.] = a" * (a |^ b). -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b = ALGSTR_0.mul G (GROUP_3.conj G (GROUP_1.invG G b) a) b ∧
    comm G a b = ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_3.conj G a b) :=
  ⟨rfl, (th16 hG ha hb).2.2.1⟩

/-- Mizar GROUP_5:19: [.1_G, a.] = 1_G ∧ [.a, 1_G.] = 1_G. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    comm G (GROUP_1.oneG G) a = GROUP_1.oneG G ∧
    comm G a (GROUP_1.oneG G) = GROUP_1.oneG G := by
  constructor
  · rw [(th18 hG (one_mem hG.1) ha).2, inv_one hG, GROUP_3.th17 hG ha, mul_one hG (one_mem hG.1)]
  · rw [(th18 hG ha (one_mem hG.1)).1, inv_one hG, GROUP_3.th17 hG ha, mul_one hG (one_mem hG.1)]

/-- Mizar GROUP_5:20: [.a, a.] = 1_G. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    comm G a a = GROUP_1.oneG G := by
  rw [(th18 hG ha ha).2, GROUP_3.th20 hG ha, inv_mul hG ha]

/-- Mizar GROUP_5:21: [.a, a".] = 1_G ∧ [.a", a.] = 1_G. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    comm G a (GROUP_1.invG G a) = GROUP_1.oneG G ∧
    comm G (GROUP_1.invG G a) a = GROUP_1.oneG G := by
  have ha' := inv_mem hG.1 a
  constructor
  · rw [(th18 hG ha ha').2, (GROUP_3.th21 hG ha).1, inv_mul hG ha]
  · rw [(th18 hG ha' ha).1, GROUP_3.th20 hG ha', inv_mul hG ha]

/-- Mizar GROUP_5:22: [.a, b.]" = [.b, a.]. -/
theorem th22 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_1.invG G (comm G a b) = comm G b a := by
  rw [th17 hG ha hb, inv_mul_rev hG (inv_mem hG.1 _) (mul_mem hG.1 ha hb),
      inv_inv hG (mul_mem hG.1 hb ha), th17 hG hb ha]

/-- Mizar GROUP_5:23: [.a, b.] |^ c = [.a |^ c, b |^ c.]. -/
theorem th23 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    GROUP_3.conj G (comm G a b) c = comm G (GROUP_3.conj G a c) (GROUP_3.conj G b c) := by
  unfold comm
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  rw [GROUP_3.th23 hG (mul_mem hG.1 (mul_mem hG.1 ha' hb') ha) hb hc,
      GROUP_3.th23 hG (mul_mem hG.1 ha' hb') ha hc,
      GROUP_3.th23 hG ha' hb' hc,
      GROUP_3.th26 hG ha hc, GROUP_3.th26 hG hb hc]

/-- Mizar GROUP_5:24: [.a, b.] = (a" |^ 2) * ((a * b") |^ 2) * (b |^ 2). -/
theorem th24 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b =
      ALGSTR_0.mul G
        (ALGSTR_0.mul G
          (GROUP_1.pow G (GROUP_1.invG G a) CARD_1.num2)
          (GROUP_1.pow G (ALGSTR_0.mul G a (GROUP_1.invG G b)) CARD_1.num2))
        (GROUP_1.pow G b CARD_1.num2) := by
  have hu := GROUP_1.isGroupLike_isUnital hG.2.1
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  have hab' := mul_mem hG.1 ha hb'
  rw [GROUP_1.th26 hG.1 hu ha', GROUP_1.th26 hG.1 hu hab', GROUP_1.th26 hG.1 hu hb]
  rw [mul_assoc hG ha' ha' (mul_mem hG.1 hab' hab'),
      ← mul_assoc hG ha' hab' hab',
      ← mul_assoc hG ha' ha hb',
      inv_mul hG ha, one_mul hG hb',
      mul_assoc hG ha' (mul_mem hG.1 hb' hab') (mul_mem hG.1 hb hb),
      mul_assoc hG hb' hab' (mul_mem hG.1 hb hb),
      mul_assoc hG ha hb' (mul_mem hG.1 hb hb),
      ← mul_assoc hG hb' hb hb,
      inv_mul hG hb, one_mul hG hb,
      ← mul_assoc hG ha' hb' (mul_mem hG.1 ha hb)]
  exact (th16 hG ha hb).2.2.2.2

/-- Mizar GROUP_5:25: [.a * b, c.] = ([.a, c.] |^ b) * [.b, c.]. -/
theorem th25 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    comm G (ALGSTR_0.mul G a b) c =
      ALGSTR_0.mul G (GROUP_3.conj G (comm G a c) b) (comm G b c) := by
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  have hc' := inv_mem hG.1 c
  have h1 : comm G (ALGSTR_0.mul G a b) c =
      ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) (GROUP_1.invG G a)) (GROUP_1.invG G c)) (ALGSTR_0.mul G a b)) c := by
    unfold comm; rw [inv_mul_rev hG ha hb]
  rw [h1]
  unfold GROUP_3.conj comm
  rw [mul_assoc hG (mul_mem hG.1 hb' (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 ha' hc') ha) hc)) hb
        (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hb' hc') hb) hc),
      ← mul_assoc hG hb (mul_mem hG.1 (mul_mem hG.1 hb' hc') hb) hc,
      ← mul_assoc hG hb (mul_mem hG.1 hb' hc') hb,
      ← mul_assoc hG hb hb' hc',
      mul_inv hG hb, one_mul hG hc',
      ← mul_assoc hG (mul_mem hG.1 hb' (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 ha' hc') ha) hc))
        (mul_mem hG.1 hc' hb) hc,
      mul_assoc hG hb' (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 ha' hc') ha) hc) (mul_mem hG.1 hc' hb),
      mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 ha' hc') ha) hc (mul_mem hG.1 hc' hb),
      ← mul_assoc hG hc hc' hb,
      mul_inv hG hc, one_mul hG hb,
      mul_assoc hG (mul_mem hG.1 ha' hc') ha hb,
      ← mul_assoc hG hb' (mul_mem hG.1 ha' hc') (mul_mem hG.1 ha hb),
      ← mul_assoc hG hb' ha' hc']

/-- Mizar GROUP_5:26: [.a, b * c.] = [.a, c.] * ([.a, b.] |^ c). -/
theorem th26 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    comm G a (ALGSTR_0.mul G b c) =
      ALGSTR_0.mul G (comm G a c) (GROUP_3.conj G (comm G a b) c) := by
  have h1 := th25 hG hb hc ha
  have h2 := congrArg (GROUP_1.invG G) h1
  rw [th22 hG (mul_mem hG.1 hb hc) ha,
      inv_mul_rev hG (conj_mem hG.1 (comm_mem hG.1 hb ha) hc) (comm_mem hG.1 hc ha),
      th22 hG hc ha,
      ← GROUP_3.th26 hG (comm_mem hG.1 hb ha) hc,
      th22 hG hb ha] at h2
  exact h2

/-- Mizar GROUP_5:27: [.a", b.] = [.b, a.] |^ a". -/
theorem th27 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G (GROUP_1.invG G a) b = GROUP_3.conj G (comm G b a) (GROUP_1.invG G a) := by
  have ha' := inv_mem hG.1 a
  have h1 : ALGSTR_0.mul G (GROUP_3.conj G (comm G (GROUP_1.invG G a) b) a) (comm G a b) =
      GROUP_1.oneG G := by
    rw [← th25 hG ha' ha hb, inv_mul hG ha, (th19 hG hb).1]
  have h2 : GROUP_3.conj G (comm G (GROUP_1.invG G a) b) a = comm G b a := by
    have hmul := congrArg (fun x => ALGSTR_0.mul G x (comm G b a)) h1
    rw [mul_assoc hG (conj_mem hG.1 (comm_mem hG.1 ha' hb) ha) (comm_mem hG.1 ha hb) (comm_mem hG.1 hb ha)] at hmul
    rw [← th22 hG ha hb, mul_inv hG (comm_mem hG.1 ha hb),
        mul_one hG (conj_mem hG.1 (comm_mem hG.1 ha' hb) ha),
        one_mul hG (inv_mem hG.1 _), th22 hG ha hb] at hmul
    exact hmul
  have h3 := congrArg (fun x => GROUP_3.conj G x (GROUP_1.invG G a)) h2
  rw [GROUP_3.th24 hG (comm_mem hG.1 ha' hb) ha ha', mul_inv hG ha,
      GROUP_3.th19 hG (comm_mem hG.1 ha' hb)] at h3
  exact h3

/-- Mizar GROUP_5:28: [.a, b".] = [.b, a.] |^ b". -/
theorem th28 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a (GROUP_1.invG G b) = GROUP_3.conj G (comm G b a) (GROUP_1.invG G b) := by
  have hb' := inv_mem hG.1 b
  have h1 := congrArg (GROUP_1.invG G) (th27 hG hb ha)
  rw [th22 hG hb' ha, ← GROUP_3.th26 hG (comm_mem hG.1 ha hb) hb', th22 hG ha hb] at h1
  exact h1

/-- Mizar GROUP_5:29: [.a", b".] = [.a, b.] |^ (a * b)" ∧ [.a", b".] = [.a, b.] |^ (b * a)". -/
theorem th29 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G (GROUP_1.invG G a) (GROUP_1.invG G b) =
      GROUP_3.conj G (comm G a b) (GROUP_1.invG G (ALGSTR_0.mul G a b)) ∧
    comm G (GROUP_1.invG G a) (GROUP_1.invG G b) =
      GROUP_3.conj G (comm G a b) (GROUP_1.invG G (ALGSTR_0.mul G b a)) := by
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  constructor
  · rw [th27 hG ha hb', th27 hG hb ha,
        GROUP_3.th24 hG (comm_mem hG.1 ha hb) hb' ha',
        ← inv_mul_rev hG ha hb]
  · rw [th28 hG ha' hb, th28 hG hb ha,
        GROUP_3.th24 hG (comm_mem hG.1 ha hb) ha' hb',
        ← inv_mul_rev hG hb ha]

/-- Mizar GROUP_5:30: [.a, b |^ a".] = [.b, a".]. -/
theorem th30 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a (GROUP_3.conj G b (GROUP_1.invG G a)) = comm G b (GROUP_1.invG G a) := by
  have ha' := inv_mem hG.1 a
  calc comm G a (GROUP_3.conj G b (GROUP_1.invG G a))
      = comm G (GROUP_3.conj G a (GROUP_1.invG G a)) (GROUP_3.conj G b (GROUP_1.invG G a)) := by
          rw [(GROUP_3.th21 hG ha).1]
    _ = GROUP_3.conj G (comm G a b) (GROUP_1.invG G a) := (th23 hG ha hb ha').symm
    _ = comm G b (GROUP_1.invG G a) := (th28 hG hb ha).symm

/-- Mizar GROUP_5:31: [.a |^ b", b.] = [.b", a.]. -/
theorem th31 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G (GROUP_3.conj G a (GROUP_1.invG G b)) b = comm G (GROUP_1.invG G b) a := by
  have hb' := inv_mem hG.1 b
  calc comm G (GROUP_3.conj G a (GROUP_1.invG G b)) b
      = comm G (GROUP_3.conj G a (GROUP_1.invG G b)) (GROUP_3.conj G b (GROUP_1.invG G b)) := by
          rw [(GROUP_3.th21 hG hb).1]
    _ = GROUP_3.conj G (comm G a b) (GROUP_1.invG G b) := (th23 hG ha hb hb').symm
    _ = comm G (GROUP_1.invG G b) a := (th27 hG hb ha).symm

/-- Mizar GROUP_5:34: [.a |^ i, b.] = (a |^ (-i)) * ((a |^ b) |^ i). -/
theorem th34 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b i : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hi : INT_1.isInteger i) :
    comm G (GROUP_1.pow G a i) b =
      ALGSTR_0.mul G (GROUP_1.pow G a (XCMPLX_0.neg i)) (GROUP_1.pow G (GROUP_3.conj G a b) i) := by
  rw [(th18 hG (pow_mem hG.1 ha hi) hb).2,
      ← GROUP_1.th35 hG ha hi,
      GROUP_3.th28 hG ha hb hi]

/-- Mizar GROUP_5:35: [.a, b |^ i.] = ((b |^ a) |^ (-i)) * (b |^ i). -/
theorem th35 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b i : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hi : INT_1.isInteger i) :
    comm G a (GROUP_1.pow G b i) =
      ALGSTR_0.mul G (GROUP_1.pow G (GROUP_3.conj G b a) (XCMPLX_0.neg i)) (GROUP_1.pow G b i) := by
  have hneg : INT_1.isInteger (XCMPLX_0.neg i) := INT_1.neg_isInteger hi
  rw [(th18 hG ha (pow_mem hG.1 hb hi)).1,
      ← GROUP_1.th35 hG hb hi,
      GROUP_3.th28 hG hb ha hneg]

/-- Mizar GROUP_5:32: [.a |^ n, b.] = (a |^ (-n)) * ((a |^ b) |^ n). -/
theorem th32 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b n : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    comm G (GROUP_1.pow G a n) b =
      ALGSTR_0.mul G (GROUP_1.pow G a (XCMPLX_0.neg n)) (GROUP_1.pow G (GROUP_3.conj G a b) n) :=
  th34 hG ha hb (nat_isInteger hn)

/-- Mizar GROUP_5:33: [.a, b |^ n.] = ((b |^ a) |^ (-n)) * (b |^ n). -/
theorem th33 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b n : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    comm G a (GROUP_1.pow G b n) =
      ALGSTR_0.mul G (GROUP_1.pow G (GROUP_3.conj G b a) (XCMPLX_0.neg n)) (GROUP_1.pow G b n) :=
  th35 hG ha hb (nat_isInteger hn)

/-- Mizar GROUP_5:36: [.a, b.] = 1_G ↔ a * b = b * a. -/
theorem th36 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b = GROUP_1.oneG G ↔ ALGSTR_0.mul G a b = ALGSTR_0.mul G b a := by
  rw [th17 hG ha hb]
  constructor
  · intro h
    have hmul := congrArg (ALGSTR_0.mul G (ALGSTR_0.mul G b a)) h
    rw [← mul_assoc hG (mul_mem hG.1 hb ha) (inv_mem hG.1 _) (mul_mem hG.1 ha hb),
        mul_inv hG (mul_mem hG.1 hb ha), one_mul hG (mul_mem hG.1 ha hb),
        mul_one hG (mul_mem hG.1 hb ha)] at hmul
    exact hmul
  · intro h
    rw [h, inv_mul hG (mul_mem hG.1 hb ha)]

/-- Mizar GROUP_5:37: G is commutative ↔ ∀ a b ∈ G, [.a, b.] = 1_G. -/
theorem th37 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔ ∀ a b, a ∈ G.carrier → b ∈ G.carrier → comm G a b = GROUP_1.oneG G := by
  constructor
  · intro hcomm a b ha hb
    exact (th36 hG ha hb).mpr (hcomm a b (mem_elem ha) (mem_elem hb))
  · intro hall a b ha hb
    have haG := elem_mem hG.1 ha
    have hbG := elem_mem hG.1 hb
    exact (th36 hG haG hbG).mp (hall a b haG hbG)

/-- Mizar GROUP_5:38: a ∈ H → b ∈ H → [.a, b.] ∈ H. -/
theorem th38 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a b : TarskiSet.{u}}
    (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    comm G a b ∈ H.carrier := by
  unfold comm
  exact GROUP_2.th50 hG.1 hH
    (GROUP_2.th50 hG.1 hH
      (GROUP_2.th50 hG.1 hH (GROUP_2.th51 hG hH ha) (GROUP_2.th51 hG hH hb)) ha) hb

-- ============================================================================
-- Section 4: Triple Commutator [.a, b, c.] & Hall–Witt Identity (Def3, Th39–Th46)
-- ============================================================================

/-- Mizar GROUP_5:def 3: triple commutator [.a, b, c.] = [.[.a, b.], c.]. -/
noncomputable def comm3 (G : ALGSTR_0.MultMagma.{u}) (a b c : TarskiSet.{u}) : TarskiSet.{u} :=
  comm G (comm G a b) c

/-- Mizar GROUP_5:39: [.a, b, 1_G.] = 1_G ∧ [.a, 1_G, b.] = 1_G ∧ [.1_G, a, b.] = 1_G. -/
theorem th39 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm3 G a b (GROUP_1.oneG G) = GROUP_1.oneG G ∧
    comm3 G a (GROUP_1.oneG G) b = GROUP_1.oneG G ∧
    comm3 G (GROUP_1.oneG G) a b = GROUP_1.oneG G := by
  unfold comm3
  refine ⟨(th19 hG (comm_mem hG.1 ha hb)).2, ?_, ?_⟩
  · rw [(th19 hG ha).2, (th19 hG hb).1]
  · rw [(th19 hG ha).1, (th19 hG hb).1]

/-- Mizar GROUP_5:40: [.a, a, b.] = 1_G. -/
theorem th40 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm3 G a a b = GROUP_1.oneG G := by
  unfold comm3
  rw [th20 hG ha, (th19 hG hb).1]

/-- Mizar GROUP_5:41: [.a, b, a.] = [.a |^ b, a.]. -/
theorem th41 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm3 G a b a = comm G (GROUP_3.conj G a b) a := by
  have ha' := inv_mem hG.1 a
  have hab := conj_mem hG.1 ha hb
  unfold comm3
  rw [(th18 hG ha hb).2, th25 hG ha' hab ha, (th21 hG ha).2,
      GROUP_3.th17 hG hab, one_mul hG (comm_mem hG.1 hab ha)]

/-- Mizar GROUP_5:42: [.b, a, a.] = ([.b, a".] * [.b, a.]) |^ a. -/
theorem th42 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm3 G b a a = GROUP_3.conj G (ALGSTR_0.mul G (comm G b (GROUP_1.invG G a)) (comm G b a)) a := by
  have ha' := inv_mem hG.1 a
  unfold comm3
  rw [(th18 hG (comm_mem hG.1 hb ha) ha).2, th22 hG hb ha,
      GROUP_3.th23 hG (comm_mem hG.1 hb ha') (comm_mem hG.1 hb ha) ha,
      th28 hG hb ha, GROUP_3.th24 hG (comm_mem hG.1 ha hb) ha' ha,
      inv_mul hG ha, GROUP_3.th19 hG (comm_mem hG.1 ha hb)]

/-- Mizar GROUP_5:43: [.a, b, b |^ a.] = [.b, [.b, a.].]. -/
theorem th43 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm3 G a b (GROUP_3.conj G b a) = comm G b (comm G b a) := by
  have hb' := inv_mem hG.1 b
  have hba := conj_mem hG.1 hb ha
  have hb'a := conj_mem hG.1 hb' ha
  have hinv : GROUP_3.conj G (GROUP_1.invG G b) a = GROUP_1.invG G (GROUP_3.conj G b a) :=
    GROUP_3.th26 hG hb ha
  have hL : comm3 G a b (GROUP_3.conj G b a) = comm G b (GROUP_3.conj G b a) := by
    unfold comm3
    rw [(th18 hG ha hb).1, th25 hG hb'a hb hba, hinv, (th21 hG hba).2,
        GROUP_3.th17 hG hb, one_mul hG (comm_mem hG.1 hb hba)]
  have hR : comm G b (comm G b a) = comm G b (GROUP_3.conj G b a) := by
    rw [(th18 hG hb ha).2, th26 hG hb hb' hba, (th21 hG hb).1,
        GROUP_3.th17 hG hba, mul_one hG (comm_mem hG.1 hb hba)]
  exact hL.trans hR.symm

/-- Mizar GROUP_5:44: [.a * b, c.] = [.a, c.] * [.a, c, b.] * [.b, c.]. -/
theorem th44 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    comm G (ALGSTR_0.mul G a b) c =
      ALGSTR_0.mul G (ALGSTR_0.mul G (comm G a c) (comm3 G a c b)) (comm G b c) := by
  have hac := comm_mem hG.1 ha hc
  rw [th25 hG ha hb hc]
  congr 1
  unfold comm3
  rw [(th18 hG hac hb).2, ← mul_assoc hG hac (inv_mem hG.1 _) (conj_mem hG.1 hac hb),
      mul_inv hG hac, one_mul hG (conj_mem hG.1 hac hb)]

/-- Mizar GROUP_5:45: [.a, b * c.] = [.a, c.] * [.a, b.] * [.a, b, c.]. -/
theorem th45 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    comm G a (ALGSTR_0.mul G b c) =
      ALGSTR_0.mul G (ALGSTR_0.mul G (comm G a c) (comm G a b)) (comm3 G a b c) := by
  have hab := comm_mem hG.1 ha hb
  have hac := comm_mem hG.1 ha hc
  have hstep : ALGSTR_0.mul G (comm G a b) (comm3 G a b c) = GROUP_3.conj G (comm G a b) c := by
    unfold comm3
    rw [(th18 hG hab hc).2, ← mul_assoc hG hab (inv_mem hG.1 _) (conj_mem hG.1 hab hc),
        mul_inv hG hab, one_mul hG (conj_mem hG.1 hab hc)]
  rw [th26 hG ha hb hc, ← hstep]
  exact (mul_assoc hG hac hab (comm_mem hG.1 hab hc)).symm

private theorem hall_witt_term {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    GROUP_3.conj G (comm3 G a (GROUP_1.invG G b) c) b =
      ALGSTR_0.mul G
        (ALGSTR_0.mul G
          (ALGSTR_0.mul G (GROUP_1.invG G (GROUP_3.conj G b a)) (GROUP_1.invG G c))
          (GROUP_3.conj G b a))
        (GROUP_3.conj G c b) := by
  have hb' := inv_mem hG.1 b
  have hc' := inv_mem hG.1 c
  have hU : GROUP_3.conj G b a ∈ G.carrier := conj_mem hG.1 hb ha
  have hU'm : GROUP_1.invG G (GROUP_3.conj G b a) ∈ G.carrier := inv_mem hG.1 _
  have hcomm_ab' : comm G a (GROUP_1.invG G b) = ALGSTR_0.mul G (GROUP_3.conj G b a) (GROUP_1.invG G b) := by
    rw [(th18 hG ha hb').1, inv_inv hG hb]
  have hcomm_ab'_inv : GROUP_1.invG G (comm G a (GROUP_1.invG G b)) =
      ALGSTR_0.mul G b (GROUP_1.invG G (GROUP_3.conj G b a)) := by
    rw [hcomm_ab', inv_mul_rev hG hU hb', inv_inv hG hb]
  have hLHS : GROUP_3.conj G (comm3 G a (GROUP_1.invG G b) c) b =
      ALGSTR_0.mul G
        (ALGSTR_0.mul G (GROUP_1.invG G b)
          (ALGSTR_0.mul G
            (ALGSTR_0.mul G
              (ALGSTR_0.mul G (ALGSTR_0.mul G b (GROUP_1.invG G (GROUP_3.conj G b a))) (GROUP_1.invG G c))
              (ALGSTR_0.mul G (GROUP_3.conj G b a) (GROUP_1.invG G b))) c)) b := by
    have hinner : comm3 G a (GROUP_1.invG G b) c =
        ALGSTR_0.mul G
          (ALGSTR_0.mul G
            (ALGSTR_0.mul G (GROUP_1.invG G (comm G a (GROUP_1.invG G b))) (GROUP_1.invG G c))
            (comm G a (GROUP_1.invG G b))) c := rfl
    rw [hinner, hcomm_ab'_inv, hcomm_ab']
    rfl
  rw [hLHS]
  rw [← mul_assoc hG hb' (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hb hU'm) hc') (mul_mem hG.1 hU hb')) hc,
      ← mul_assoc hG hb' (mul_mem hG.1 (mul_mem hG.1 hb hU'm) hc') (mul_mem hG.1 hU hb'),
      ← mul_assoc hG hb' (mul_mem hG.1 hb hU'm) hc',
      ← mul_assoc hG hb' hb hU'm,
      inv_mul hG hb, one_mul hG hU'm,
      ← mul_assoc hG (mul_mem hG.1 hU'm hc') hU hb',
      mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 hU'm hc') hU) hb' hc,
      mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 hU'm hc') hU) (mul_mem hG.1 hb' hc) hb]
  rfl

/-- Mizar GROUP_5:46 (Hall–Witt identity):
([.a, b", c.] |^ b) * ([.b, c", a.] |^ c) * ([.c, a", b.] |^ a) = 1_G. -/
theorem th46 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    ALGSTR_0.mul G
      (ALGSTR_0.mul G
        (GROUP_3.conj G (comm3 G a (GROUP_1.invG G b) c) b)
        (GROUP_3.conj G (comm3 G b (GROUP_1.invG G c) a) c))
      (GROUP_3.conj G (comm3 G c (GROUP_1.invG G a) b) a) = GROUP_1.oneG G := by
  rw [hall_witt_term hG ha hb hc, hall_witt_term hG hb hc ha, hall_witt_term hG hc ha hb]
  let U := GROUP_3.conj G b a
  let V := GROUP_3.conj G c b
  let W := GROUP_3.conj G a c
  change ALGSTR_0.mul G
    (ALGSTR_0.mul G
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G U) (GROUP_1.invG G c)) U) V)
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G V) (GROUP_1.invG G a)) V) W))
    (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G W) (GROUP_1.invG G b)) W) U) = GROUP_1.oneG G
  have hU : U ∈ G.carrier := conj_mem hG.1 hb ha
  have hV : V ∈ G.carrier := conj_mem hG.1 hc hb
  have hW : W ∈ G.carrier := conj_mem hG.1 ha hc
  have hU' : GROUP_1.invG G U ∈ G.carrier := inv_mem hG.1 U
  have hV' : GROUP_1.invG G V ∈ G.carrier := inv_mem hG.1 V
  have hW' : GROUP_1.invG G W ∈ G.carrier := inv_mem hG.1 W
  have ha' := inv_mem hG.1 a
  have hb' := inv_mem hG.1 b
  have hc' := inv_mem hG.1 c
  have ht1 : ALGSTR_0.mul G
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G U) (GROUP_1.invG G c)) U) V)
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G V) (GROUP_1.invG G a)) V) W) =
      ALGSTR_0.mul G
        (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G U) (GROUP_1.invG G c)) U) (GROUP_1.invG G a)) V) W := by
    rw [← mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) hV)
          (mul_mem hG.1 (mul_mem hG.1 hV' ha') hV) hW,
        ← mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) hV)
          (mul_mem hG.1 hV' ha') hV,
        mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) hV (mul_mem hG.1 hV' ha'),
        ← mul_assoc hG hV hV' ha', mul_inv hG hV, one_mul hG ha']
  rw [ht1]
  have ht2 : ALGSTR_0.mul G
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G U) (GROUP_1.invG G c)) U) (GROUP_1.invG G a)) V) W)
      (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G W) (GROUP_1.invG G b)) W) U) =
      ALGSTR_0.mul G
        (ALGSTR_0.mul G
          (ALGSTR_0.mul G (GROUP_1.invG G U) (GROUP_1.invG G c))
          (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G U (GROUP_1.invG G a)) V) (GROUP_1.invG G b)) W)) U := by
    rw [← mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) ha') hV) hW)
          (mul_mem hG.1 (mul_mem hG.1 hW' hb') hW) hU,
        ← mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) ha') hV) hW)
          (mul_mem hG.1 hW' hb') hW,
        mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU' hc') hU) ha') hV) hW (mul_mem hG.1 hW' hb'),
        ← mul_assoc hG hW hW' hb', mul_inv hG hW, one_mul hG hb',
        mul_assoc hG (mul_mem hG.1 hU' hc') hU ha',
        mul_assoc hG (mul_mem hG.1 hU' hc') (mul_mem hG.1 hU ha') hV,
        mul_assoc hG (mul_mem hG.1 hU' hc') (mul_mem hG.1 (mul_mem hG.1 hU ha') hV) hb',
        mul_assoc hG (mul_mem hG.1 hU' hc') (mul_mem hG.1 (mul_mem hG.1 (mul_mem hG.1 hU ha') hV) hb') hW]
  rw [ht2]
  have hmid : ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G U (GROUP_1.invG G a)) V) (GROUP_1.invG G b)) W = c := by
    have hUa : ALGSTR_0.mul G U (GROUP_1.invG G a) = ALGSTR_0.mul G (GROUP_1.invG G a) b := by
      show ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) b) a) (GROUP_1.invG G a) = _
      rw [mul_assoc hG (mul_mem hG.1 ha' hb) ha ha', mul_inv hG ha, mul_one hG (mul_mem hG.1 ha' hb)]
    have hUaV : ALGSTR_0.mul G (ALGSTR_0.mul G U (GROUP_1.invG G a)) V =
        ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) c) b := by
      rw [hUa]
      show ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) b) (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) c) b) = _
      rw [← mul_assoc hG (mul_mem hG.1 ha' hb) (mul_mem hG.1 hb' hc) hb,
          mul_assoc hG ha' hb (mul_mem hG.1 hb' hc),
          ← mul_assoc hG hb hb' hc, mul_inv hG hb, one_mul hG hc]
    have hUaVb : ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G U (GROUP_1.invG G a)) V) (GROUP_1.invG G b) =
        ALGSTR_0.mul G (GROUP_1.invG G a) c := by
      rw [hUaV, mul_assoc hG (mul_mem hG.1 ha' hc) hb hb', mul_inv hG hb, mul_one hG (mul_mem hG.1 ha' hc)]
    rw [hUaVb]
    show ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G a) c) (ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G c) a) c) = c
    rw [← mul_assoc hG (mul_mem hG.1 ha' hc) (mul_mem hG.1 hc' ha) hc,
        mul_assoc hG ha' hc (mul_mem hG.1 hc' ha),
        ← mul_assoc hG hc hc' ha, mul_inv hG hc, one_mul hG ha,
        inv_mul hG ha, one_mul hG hc]
  rw [hmid, mul_assoc hG hU' hc' hc, inv_mul hG hc, mul_one hG hU', inv_mul hG hU]

-- ============================================================================
-- Section 5: Commutator Sets commutators(A, B), commutators(H1, H2), commutators G
-- (Def4–Def6, Th47–Th59)
-- ============================================================================

/-- Mizar GROUP_5:def 4: commutators(A, B) = { [.a, b.] | a ∈ A ∧ b ∈ B }. -/
noncomputable def commutatorsSet (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ a ∈ A ∧ b ∈ B ∧ x = comm G a b))

theorem commutatorsSet_sub (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) :
    commutatorsSet G A B ⊆ G.carrier := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ a ∈ A ∧ b ∈ B ∧ x = comm G a b)) x).mp hx).1

/-- Mizar GROUP_5:47: x ∈ commutators(A, B) ↔ ∃ a b, x = [.a, b.] ∧ a ∈ A ∧ b ∈ B. -/
theorem th47 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) (x : TarskiSet.{u}) :
    x ∈ commutatorsSet G A B ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = comm G a b ∧ a ∈ A ∧ b ∈ B := by
  unfold commutatorsSet
  rw [Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ a ∈ A ∧ b ∈ B ∧ x = comm G a b)) x]
  constructor
  · rintro ⟨_, a, b, haG, hbG, haA, hbB, rfl⟩
    exact ⟨a, b, haG, hbG, rfl, haA, hbB⟩
  · rintro ⟨a, b, haG, hbG, rfl, haA, hbB⟩
    exact ⟨comm_mem hne (hA a haA) (hB b hbB), a, b, haG, hbG, haA, hbB, rfl⟩

/-- Mizar GROUP_5:48: commutators(∅, A) = ∅ ∧ commutators(A, ∅) = ∅. -/
theorem th48 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    commutatorsSet G (∅ : TarskiSet.{u}) A = (∅ : TarskiSet.{u}) ∧
    commutatorsSet G A (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hE : (∅ : TarskiSet.{u}) ⊆ G.carrier := fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim
  constructor
  · apply XBOOLE_0.empty_eq
    rintro ⟨x, hx⟩
    rcases (th47 hne hE hA x).mp hx with ⟨_, _, _, _, _, ha, _⟩
    exact (XBOOLE_0.empty_iff _).mp ha
  · apply XBOOLE_0.empty_eq
    rintro ⟨x, hx⟩
    rcases (th47 hne hA hE x).mp hx with ⟨_, _, _, _, _, _, hb⟩
    exact (XBOOLE_0.empty_iff _).mp hb

/-- Mizar GROUP_5:49: commutators({a}, {b}) = {[.a, b.]}. -/
theorem th49 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    commutatorsSet G (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (comm G a b) := by
  have hAs : TARSKI.singleton a ⊆ G.carrier := fun x hx => (TARSKI.def1 a x).mp hx ▸ ha
  have hBs : TARSKI.singleton b ⊆ G.carrier := fun x hx => (TARSKI.def1 b x).mp hx ▸ hb
  apply eq_of_mem
  intro x
  rw [th47 hne hAs hBs x, TARSKI.def1]
  constructor
  · rintro ⟨a', b', _, _, rfl, ha', hb'⟩
    rw [(TARSKI.def1 a a').mp ha', (TARSKI.def1 b b').mp hb']
  · rintro rfl
    exact ⟨a, b, ha, hb, rfl, (TARSKI.def1 a a).mpr rfl, (TARSKI.def1 b b).mpr rfl⟩

/-- Mizar GROUP_5:50: A ⊆ B → C ⊆ D → commutators(A, C) ⊆ commutators(B, D). -/
theorem th50 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A B C D : TarskiSet.{u}} (hB : B ⊆ G.carrier) (hD : D ⊆ G.carrier)
    (hAB : A ⊆ B) (hCD : C ⊆ D) :
    commutatorsSet G A C ⊆ commutatorsSet G B D := by
  have hA : A ⊆ G.carrier := fun x hx => hB x (hAB x hx)
  have hC : C ⊆ G.carrier := fun x hx => hD x (hCD x hx)
  intro x hx
  rcases (th47 hne hA hC x).mp hx with ⟨a, b, haG, hbG, rfl, haA, hbC⟩
  exact (th47 hne hB hD _).mpr ⟨a, b, haG, hbG, rfl, hAB a haA, hCD b hbC⟩

/-- Mizar GROUP_5:51: G is commutative ↔ for all nonempty A, B ⊆ G, commutators(A, B) = {1_G}. -/
theorem th51 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔
      ∀ A B, A ⊆ G.carrier → B ⊆ G.carrier → A ≠ (∅ : TarskiSet.{u}) → B ≠ (∅ : TarskiSet.{u}) →
        commutatorsSet G A B = TARSKI.singleton (GROUP_1.oneG G) := by
  constructor
  · intro hcomm A B hA hB hAne hBne
    rcases XBOOLE_0.th7 hAne with ⟨a0, ha0⟩
    rcases XBOOLE_0.th7 hBne with ⟨b0, hb0⟩
    apply eq_of_mem
    intro x
    rw [th47 hG.1 hA hB x, TARSKI.def1]
    constructor
    · rintro ⟨a, b, haG, hbG, rfl, _, _⟩
      exact (th37 hG).mp hcomm a b haG hbG
    · rintro rfl
      exact ⟨a0, b0, hA a0 ha0, hB b0 hb0, ((th37 hG).mp hcomm a0 b0 (hA a0 ha0) (hB b0 hb0)).symm, ha0, hb0⟩
  · intro hall
    refine (th37 hG).mpr fun a b ha hb => ?_
    have hAs : TARSKI.singleton a ⊆ G.carrier := fun x hx => (TARSKI.def1 a x).mp hx ▸ ha
    have hBs : TARSKI.singleton b ⊆ G.carrier := fun x hx => (TARSKI.def1 b x).mp hx ▸ hb
    have hAne : TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) :=
      fun h => (XBOOLE_0.empty_iff a).mp (h ▸ (TARSKI.def1 a a).mpr rfl)
    have hBne : TARSKI.singleton b ≠ (∅ : TarskiSet.{u}) :=
      fun h => (XBOOLE_0.empty_iff b).mp (h ▸ (TARSKI.def1 b b).mpr rfl)
    have heq := hall _ _ hAs hBs hAne hBne
    rw [th49 hG.1 ha hb] at heq
    have hmem : comm G a b ∈ TARSKI.singleton (GROUP_1.oneG G) :=
      heq ▸ (TARSKI.def1 (comm G a b) (comm G a b)).mpr rfl
    exact (TARSKI.def1 (GROUP_1.oneG G) (comm G a b)).mp hmem

/-- Mizar GROUP_5:def 5: commutators(H1, H2) = commutators(carr H1, carr H2). -/
noncomputable def commutatorsSub (G H1 H2 : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  commutatorsSet G H1.carrier H2.carrier

/-- Mizar GROUP_5:52: x ∈ commutators(H1, H2) ↔ ∃ a b, x = [.a, b.] ∧ a ∈ H1 ∧ b ∈ H2. -/
theorem th52 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (x : TarskiSet.{u}) :
    x ∈ commutatorsSub G H1 H2 ↔
      ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = comm G a b ∧ a ∈ H1.carrier ∧ b ∈ H2.carrier :=
  th47 hG.1 h1.2.2.1 h2.2.2.1 x

/-- Mizar GROUP_5:53: 1_G ∈ commutators(H1, H2). -/
theorem th53 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_1.oneG G ∈ commutatorsSub G H1 H2 :=
  (th52 hG h1 h2 _).mpr
    ⟨GROUP_1.oneG G, GROUP_1.oneG G, one_mem hG.1, one_mem hG.1,
      ((th19 hG (one_mem hG.1)).1).symm, GROUP_2.th46 hG h1, GROUP_2.th46 hG h2⟩

/-- Mizar GROUP_5:54: commutators((1).G, H) = {1_G} ∧ commutators(H, (1).G) = {1_G}. -/
theorem th54 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    commutatorsSub G (GROUP_2.trivialSubgroup hG) H = TARSKI.singleton (GROUP_1.oneG G) ∧
    commutatorsSub G H (GROUP_2.trivialSubgroup hG) = TARSKI.singleton (GROUP_1.oneG G) := by
  have hT := GROUP_2.trivialSubgroup_isSubgroup hG
  constructor
  · apply eq_of_mem
    intro x
    rw [th52 hG hT hH x, TARSKI.def1]
    constructor
    · rintro ⟨a, b, _, hbG, rfl, haT, _⟩
      rw [(th1 hG a).mp haT, (th19 hG hbG).1]
    · rintro rfl
      exact (th52 hG hT hH _).mp (th53 hG hT hH)
  · apply eq_of_mem
    intro x
    rw [th52 hG hH hT x, TARSKI.def1]
    constructor
    · rintro ⟨a, b, haG, _, rfl, _, hbT⟩
      rw [(th1 hG b).mp hbT, (th19 hG haG).2]
    · rintro rfl
      exact (th52 hG hH hT _).mp (th53 hG hH hT)

/-- Mizar GROUP_5:55: for normal N, commutators(H, N) ⊆ N ∧ commutators(N, H) ⊆ N. -/
theorem th55 {G H N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) :
    commutatorsSub G H N ⊆ N.carrier ∧ commutatorsSub G N H ⊆ N.carrier := by
  constructor
  · intro x hx
    rcases (th52 hG hH hN x).mp hx with ⟨a, b, haG, hbG, rfl, _, hbN⟩
    rw [(th18 hG haG hbG).1]
    exact GROUP_2.th50 hG.1 hN (th3 hG hN hNorm (GROUP_2.th51 hG hN hbN) haG) hbN
  · intro x hx
    rcases (th52 hG hN hH x).mp hx with ⟨a, b, haG, hbG, rfl, haN, _⟩
    rw [(th18 hG haG hbG).2]
    exact GROUP_2.th50 hG.1 hN (GROUP_2.th51 hG hN haN) (th3 hG hN hNorm haN hbG)

/-- Mizar GROUP_5:56: monotonicity of commutators(H1, H3) in subgroups. -/
theorem th56 {G H1 H2 H3 H4 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h2 : GROUP_2.isSubgroup H2 G) (h4 : GROUP_2.isSubgroup H4 G)
    (h12 : GROUP_2.isSubgroup H1 H2) (h34 : GROUP_2.isSubgroup H3 H4) :
    commutatorsSub G H1 H3 ⊆ commutatorsSub G H2 H4 :=
  th50 hG.1 h2.2.2.1 h4.2.2.1 h12.2.2.1 h34.2.2.1

/-- Mizar GROUP_5:57: G is commutative ↔ ∀ H1 H2, commutators(H1, H2) = {1_G}. -/
theorem th57 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔
      ∀ H1 H2, GROUP_2.isSubgroup H1 G → GROUP_2.isSubgroup H2 G →
        commutatorsSub G H1 H2 = TARSKI.singleton (GROUP_1.oneG G) := by
  constructor
  · intro hcomm H1 H2 h1 h2
    exact (th51 hG).mp hcomm H1.carrier H2.carrier h1.2.2.1 h2.2.2.1 h1.1 h2.1
  · intro hall
    refine (th37 hG).mpr fun a b ha hb => ?_
    have heq := hall G G (GROUP_2.th54 hG) (GROUP_2.th54 hG)
    have hmem : comm G a b ∈ commutatorsSub G G G :=
      (th52 hG (GROUP_2.th54 hG) (GROUP_2.th54 hG) _).mpr ⟨a, b, ha, hb, rfl, ha, hb⟩
    rw [heq] at hmem
    exact (TARSKI.def1 (GROUP_1.oneG G) (comm G a b)).mp hmem

/-- Mizar GROUP_5:def 6: commutators G = commutators((Omega).G, (Omega).G). -/
noncomputable def commutators (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  commutatorsSub G (GROUP_2.omegaSubgroup G) (GROUP_2.omegaSubgroup G)

/-- Mizar GROUP_5:58: x ∈ commutators G ↔ ∃ a b ∈ G, x = [.a, b.]. -/
theorem th58 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (x : TarskiSet.{u}) :
    x ∈ commutators G ↔ ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = comm G a b := by
  unfold commutators GROUP_2.omegaSubgroup
  rw [th52 hG (GROUP_2.th54 hG) (GROUP_2.th54 hG) x]
  constructor
  · rintro ⟨a, b, ha, hb, rfl, _, _⟩; exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, hb, rfl, ha, hb⟩

/-- Mizar GROUP_5:59: G is commutative ↔ commutators G = {1_G}. -/
theorem th59 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔ commutators G = TARSKI.singleton (GROUP_1.oneG G) := by
  constructor
  · intro hcomm
    exact (th57 hG).mp hcomm G G (GROUP_2.th54 hG) (GROUP_2.th54 hG)
  · intro heq
    refine (th37 hG).mpr fun a b ha hb => ?_
    have hmem : comm G a b ∈ commutators G := (th58 hG _).mpr ⟨a, b, ha, hb, rfl⟩
    rw [heq] at hmem
    exact (TARSKI.def1 (GROUP_1.oneG G) (comm G a b)).mp hmem

-- ============================================================================
-- Section 6: Commutator Subgroups [.A, B.], [.H1, H2.], and Derived Subgroup G'
-- (Def7–Def9, Th60–Th76)
-- ============================================================================

/-- Mizar GROUP_5:def 7: [.A, B.] = gr commutators(A, B). -/
noncomputable def commSubSet {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (A B : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  GROUP_4.gr hG (commutatorsSet_sub G A B)

theorem commSubSet_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (A B : TarskiSet.{u}) : GROUP_2.isSubgroup (commSubSet hG A B) G :=
  GROUP_4.gr_isSubgroup hG (commutatorsSet_sub G A B)

/-- Mizar GROUP_5:60: a ∈ A → b ∈ B → [.a, b.] ∈ [.A, B.]. -/
theorem th60 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B a b : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier)
    (ha : a ∈ A) (hb : b ∈ B) :
    comm G a b ∈ (commSubSet hG A B).carrier :=
  GROUP_4.gr_contains hG (commutatorsSet_sub G A B) (comm G a b)
    ((th47 hG.1 hA hB _).mpr ⟨a, b, hA a ha, hB b hb, rfl, ha, hb⟩)

/-- Mizar GROUP_5:61: x ∈ [.A, B.] ↔ ∃ F I, len F = len I ∧ rng F ⊆ commutators(A, B) ∧ x = Product(F |^ I). -/
theorem th61 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (A B x : TarskiSet.{u}) :
    x ∈ (commSubSet hG A B).carrier ↔
      ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ commutatorsSet G A B ∧
        x = GROUP_4.Product G (GROUP_4.powSeq G F I) := by
  unfold commSubSet
  rw [GROUP_4.th28 hG (commutatorsSet_sub G A B)]
  constructor
  · rintro ⟨F, I, hF, hI, hlen, hrng, hEq⟩; exact ⟨F, I, hF, hI, hlen, hrng, hEq.symm⟩
  · rintro ⟨F, I, hF, hI, hlen, hrng, hEq⟩; exact ⟨F, I, hF, hI, hlen, hrng, hEq.symm⟩

/-- Mizar GROUP_5:62: A ⊆ C → B ⊆ D → [.A, B.] is Subgroup of [.C, D.]. -/
theorem th62 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B C D : TarskiSet.{u}} (hC : C ⊆ G.carrier) (hD : D ⊆ G.carrier)
    (hAC : A ⊆ C) (hBD : B ⊆ D) :
    GROUP_2.isSubgroup (commSubSet hG A B) (commSubSet hG C D) :=
  GROUP_4.th32 hG (commutatorsSet_sub G A B) (commutatorsSet_sub G C D)
    (th50 hG.1 hC hD hAC hBD)

/-- Mizar GROUP_5:def 8: [.H1, H2.] = [.carr H1, carr H2.]. -/
noncomputable def commSub {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) : ALGSTR_0.MultMagma.{u} :=
  commSubSet hG H1.carrier H2.carrier

theorem commSub_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) : GROUP_2.isSubgroup (commSub hG H1 H2) G :=
  commSubSet_isSubgroup hG H1.carrier H2.carrier

/-- Mizar GROUP_5:63: [.H1, H2.] = gr commutators(H1, H2). -/
theorem th63 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) :
    commSub hG H1 H2 = GROUP_4.gr hG (commutatorsSet_sub G H1.carrier H2.carrier) :=
  rfl

/-- Mizar GROUP_5:64: x ∈ [.H1, H2.] ↔ ∃ F I, len F = len I ∧ rng F ⊆ commutators(H1, H2) ∧ x = Product(F |^ I). -/
theorem th64 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (x : TarskiSet.{u}) :
    x ∈ (commSub hG H1 H2).carrier ↔
      ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ commutatorsSub G H1 H2 ∧
        x = GROUP_4.Product G (GROUP_4.powSeq G F I) :=
  th61 hG H1.carrier H2.carrier x

/-- Mizar GROUP_5:65: a ∈ H1 → b ∈ H2 → [.a, b.] ∈ [.H1, H2.]. -/
theorem th65 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G)
    {a b : TarskiSet.{u}} (ha : a ∈ H1.carrier) (hb : b ∈ H2.carrier) :
    comm G a b ∈ (commSub hG H1 H2).carrier :=
  th60 hG h1.2.2.1 h2.2.2.1 ha hb

/-- Mizar GROUP_5:66: monotonicity of [.H1, H3.] in subgroups. -/
theorem th66 {G H1 H2 H3 H4 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h2 : GROUP_2.isSubgroup H2 G) (h4 : GROUP_2.isSubgroup H4 G)
    (h12 : GROUP_2.isSubgroup H1 H2) (h34 : GROUP_2.isSubgroup H3 H4) :
    GROUP_2.isSubgroup (commSub hG H1 H3) (commSub hG H2 H4) :=
  th62 hG h2.2.2.1 h4.2.2.1 h12.2.2.1 h34.2.2.1

/-- Mizar GROUP_5:67: for normal N, [.N, H.] and [.H, N.] are subgroups of N. -/
theorem th67 {G H N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) :
    GROUP_2.isSubgroup (commSub hG N H) N ∧ GROUP_2.isSubgroup (commSub hG H N) N :=
  ⟨GROUP_4.gr_minimal hG (commutatorsSet_sub G N.carrier H.carrier) hN (th55 hG hH hN hNorm).2,
   GROUP_4.gr_minimal hG (commutatorsSet_sub G H.carrier N.carrier) hN (th55 hG hH hN hNorm).1⟩

/-- Mizar GROUP_5:68: for normal N1, N2, [.N1, N2.] is normal in G. -/
theorem th68 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup N1 G) (h2 : GROUP_2.isSubgroup N2 G)
    (hn1 : GROUP_3.isNormal hG N1 h1) (hn2 : GROUP_3.isNormal hG N2 h2) :
    GROUP_3.isNormal hG (commSub hG N1 N2) (commSub_isSubgroup hG N1 N2) := by
  have hSub := commSub_isSubgroup hG N1 N2
  intro g hg
  apply GROUP_2.th59 (GROUP_3.subConj_isSubgroup hG hSub hg) hSub
  have hconj_sub : ∀ x c, x ∈ (commSub hG N1 N2).carrier → c ∈ G.carrier →
      GROUP_3.conj G x c ∈ (commSub hG N1 N2).carrier := by
    intro x c hx hc
    rcases (th64 hG N1 N2 x).mp hx with ⟨F, I, hF, hI, hlen, hrng, rfl⟩
    have ⟨hFc, hlenFc, hvalFc⟩ := conjSeq_spec hG hF hc
    have hFI := GROUP_4.powSeq_isFinSequenceOf hG.1 hF hI hlen
    have hEq : GROUP_3.conj G (GROUP_4.Product G (GROUP_4.powSeq G F I)) c =
        GROUP_4.Product G (GROUP_4.powSeq G (conjSeq G F c) I) := by
      rw [← th14 hG hFI hc, ← th15 hG hF hI hlen hc]
    rw [hEq]
    refine (th64 hG N1 N2 _).mpr ⟨conjSeq G F c, I, hFc, hI, hlenFc.trans hlen, ?_, rfl⟩
    intro y hy
    rcases (FUNCT_1.def3 hFc.1.1.2).mp hy with ⟨k, hk, rfl⟩
    have hkF : k ∈ RELAT_1.dom F := (conjSeq_dom hG hF hc) ▸ hk
    rw [hvalFc k hkF]
    have hFk : FUNCT_1.apply F k ∈ commutatorsSub G N1 N2 :=
      hrng _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hkF, rfl⟩)
    rcases (th52 hG h1 h2 _).mp hFk with ⟨a, b, haG, hbG, hEqk, ha1, hb2⟩
    rw [hEqk, th23 hG haG hbG hc]
    exact (th52 hG h1 h2 _).mpr
      ⟨GROUP_3.conj G a c, GROUP_3.conj G b c,
        conj_mem hG.1 haG hc, conj_mem hG.1 hbG hc, rfl,
        th3 hG h1 hn1 ha1 hc, th3 hG h2 hn2 hb2 hc⟩
  apply eq_of_mem
  intro x
  rw [GROUP_3.th58 hG hSub hg]
  constructor
  · rintro ⟨y, _, rfl, hy⟩
    exact hconj_sub y g hy hg
  · intro hx
    have hxG := hSub.2.2.1 x hx
    have hg' := inv_mem hG.1 g
    have hy : GROUP_3.conj G x (GROUP_1.invG G g) ∈ (commSub hG N1 N2).carrier :=
      hconj_sub x (GROUP_1.invG G g) hx hg'
    refine ⟨GROUP_3.conj G x (GROUP_1.invG G g), conj_mem hG.1 hxG hg', ?_, hy⟩
    rw [GROUP_3.th24 hG hxG hg' hg, inv_mul hG hg, GROUP_3.th19 hG hxG]

/-- Mizar GROUP_5:69: [.H1, H2.] = [.H2, H1.]. -/
theorem th69 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    commSub hG H1 H2 = commSub hG H2 H1 := by
  have hsub12 : GROUP_2.isSubgroup (commSub hG H1 H2) (commSub hG H2 H1) := by
    refine GROUP_4.gr_minimal hG (commutatorsSet_sub G H1.carrier H2.carrier) (commSub_isSubgroup hG H2 H1) ?_
    intro x hx
    rcases (th52 hG h1 h2 x).mp hx with ⟨a, b, haG, hbG, rfl, ha1, hb2⟩
    rw [← inv_inv hG (comm_mem hG.1 haG hbG), th22 hG haG hbG]
    exact GROUP_2.th51 hG (commSub_isSubgroup hG H2 H1) (th65 hG h2 h1 hb2 ha1)
  have hsub21 : GROUP_2.isSubgroup (commSub hG H2 H1) (commSub hG H1 H2) := by
    refine GROUP_4.gr_minimal hG (commutatorsSet_sub G H2.carrier H1.carrier) (commSub_isSubgroup hG H1 H2) ?_
    intro x hx
    rcases (th52 hG h2 h1 x).mp hx with ⟨b, a, hbG, haG, rfl, hb2, ha1⟩
    rw [← inv_inv hG (comm_mem hG.1 hbG haG), th22 hG hbG haG]
    exact GROUP_2.th51 hG (commSub_isSubgroup hG H1 H2) (th65 hG h1 h2 ha1 hb2)
  exact GROUP_2.th59 (commSub_isSubgroup hG H1 H2) (commSub_isSubgroup hG H2 H1)
    (eq_of_sub hsub12.2.2.1 hsub21.2.2.1)

/-- Mizar GROUP_5:70: for normal N1, N2, N3, [.N1 "\/" N2, N3.] = [.N1, N3.] "\/" [.N2, N3.]. -/
theorem th70 {G N1 N2 N3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup N1 G) (h2 : GROUP_2.isSubgroup N2 G) (h3 : GROUP_2.isSubgroup N3 G)
    (hn1 : GROUP_3.isNormal hG N1 h1) (hn2 : GROUP_3.isNormal hG N2 h2) (hn3 : GROUP_3.isNormal hG N3 h3) :
    commSub hG (GROUP_4.subJoin hG h1 h2) N3 =
      GROUP_4.subJoin hG (commSub_isSubgroup hG N1 N3) (commSub_isSubgroup hG N2 N3) := by
  have h12 := GROUP_4.subJoin_isSubgroup hG h1 h2
  have hL := commSub_isSubgroup hG (GROUP_4.subJoin hG h1 h2) N3
  have h13 := commSub_isSubgroup hG N1 N3
  have h23 := commSub_isSubgroup hG N2 N3
  have hR := GROUP_4.subJoin_isSubgroup hG h13 h23
  have hn13 := th68 hG h1 h3 hn1 hn3
  have hn23 := th68 hG h2 h3 hn2 hn3
  -- Inclusion LHS ⊆ RHS: generators [.a*b, c.] = ([.a, c.] |^ b) * [.b, c.] lie in [.N1, N3.] "\/" [.N2, N3.]
  have hLR : GROUP_2.isSubgroup (commSub hG (GROUP_4.subJoin hG h1 h2) N3)
      (GROUP_4.subJoin hG h13 h23) := by
    refine GROUP_4.gr_minimal hG (commutatorsSet_sub G (GROUP_4.subJoin hG h1 h2).carrier N3.carrier) hR ?_
    intro x hx
    rcases (th52 hG h12 h3 x).mp hx with ⟨ab, c, _, hcG, rfl, hab12, hc3⟩
    rcases (th7 hG h1 h2 hn1 hn2 ab).mp hab12 with ⟨a, b, haG, hbG, rfl, ha1, hb2⟩
    rw [th25 hG haG hbG hcG]
    have hac : comm G a c ∈ (commSub hG N1 N3).carrier := th65 hG h1 h3 ha1 hc3
    have hacb : GROUP_3.conj G (comm G a c) b ∈ (commSub hG N1 N3).carrier :=
      th3 hG h13 hn13 hac hbG
    have hbc : comm G b c ∈ (commSub hG N2 N3).carrier := th65 hG h2 h3 hb2 hc3
    exact (th7 hG h13 h23 hn13 hn23 _).mpr
      ⟨GROUP_3.conj G (comm G a c) b, comm G b c,
        h13.2.2.1 _ hacb, h23.2.2.1 _ hbc, rfl, hacb, hbc⟩
  -- Inclusion RHS ⊆ LHS: [.N1, N3.] ⊆ LHS and [.N2, N3.] ⊆ LHS
  have h1_sub_12 : GROUP_2.isSubgroup N1 (GROUP_4.subJoin hG h1 h2) :=
    GROUP_2.th57 h1 h12 (fun x hx => GROUP_4.gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)))
  have h2_sub_12 : GROUP_2.isSubgroup N2 (GROUP_4.subJoin hG h1 h2) :=
    GROUP_2.th57 h2 h12 (fun x hx => GROUP_4.gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)))
  have h3_refl : GROUP_2.isSubgroup N3 N3 := GROUP_2.th57 h3 h3 (fun _ h => h)
  have h13_L := th66 hG h12 h3 h1_sub_12 h3_refl
  have h23_L := th66 hG h12 h3 h2_sub_12 h3_refl
  have hRL : GROUP_2.isSubgroup (GROUP_4.subJoin hG h13 h23)
      (commSub hG (GROUP_4.subJoin hG h1 h2) N3) := by
    refine GROUP_4.gr_minimal hG _ hL ?_
    intro x hx
    exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (h13_L.2.2.1 x) (h23_L.2.2.1 x)
  exact GROUP_2.th59 hL hR (eq_of_sub hLR.2.2.1 hRL.2.2.1)

/-- Mizar GROUP_5:71: for normal N1, N2, N3, [.N1, N2 "\/" N3.] = [.N1, N2.] "\/" [.N1, N3.]. -/
theorem th71 {G N1 N2 N3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup N1 G) (h2 : GROUP_2.isSubgroup N2 G) (h3 : GROUP_2.isSubgroup N3 G)
    (hn1 : GROUP_3.isNormal hG N1 h1) (hn2 : GROUP_3.isNormal hG N2 h2) (hn3 : GROUP_3.isNormal hG N3 h3) :
    commSub hG N1 (GROUP_4.subJoin hG h2 h3) =
      GROUP_4.subJoin hG (commSub_isSubgroup hG N1 N2) (commSub_isSubgroup hG N1 N3) := by
  have h23 := GROUP_4.subJoin_isSubgroup hG h2 h3
  rw [th69 hG h1 h23, th70 hG h2 h3 h1 hn2 hn3 hn1]
  have h21 := th69 hG h2 h1
  have h31 := th69 hG h3 h1
  apply GROUP_2.th59 (GROUP_4.subJoin_isSubgroup hG _ _) (GROUP_4.subJoin_isSubgroup hG _ _)
  have hL := congrArg (fun M => M.carrier) h21
  have hR := congrArg (fun M => M.carrier) h31
  apply eq_of_mem
  intro x
  rw [GROUP_4.th49 hG _ _, GROUP_4.th49 hG _ _, hL, hR]

/-- Mizar GROUP_5:def 9: derived (commutator) subgroup G' = [.(Omega).G, (Omega).G.]. -/
noncomputable def derivedSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ALGSTR_0.MultMagma.{u} :=
  commSub hG (GROUP_2.omegaSubgroup G) (GROUP_2.omegaSubgroup G)

theorem derivedSubgroup_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_2.isSubgroup (derivedSubgroup hG) G :=
  commSub_isSubgroup hG G G

theorem derivedSubgroup_isNormal {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_3.isNormal hG (derivedSubgroup hG) (derivedSubgroup_isSubgroup hG) :=
  th68 hG (GROUP_2.th54 hG) (GROUP_2.th54 hG) (GROUP_3.th114 hG).2 (GROUP_3.th114 hG).2

/-- Mizar GROUP_5:72: G' = gr commutators G. -/
theorem th72 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    derivedSubgroup hG = GROUP_4.gr hG (commutatorsSet_sub G G.carrier G.carrier) :=
  rfl

/-- Mizar GROUP_5:73: x ∈ G' ↔ ∃ F I, len F = len I ∧ rng F ⊆ commutators G ∧ x = Product(F |^ I). -/
theorem th73 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (x : TarskiSet.{u}) :
    x ∈ (derivedSubgroup hG).carrier ↔
      ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ commutators G ∧
        x = GROUP_4.Product G (GROUP_4.powSeq G F I) :=
  th64 hG G G x

/-- Mizar GROUP_5:74: [.a, b.] ∈ G'. -/
theorem th74 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    comm G a b ∈ (derivedSubgroup hG).carrier :=
  th65 hG (GROUP_2.th54 hG) (GROUP_2.th54 hG) ha hb

/-- Mizar GROUP_5:75: G is commutative ↔ G' = (1).G. -/
theorem th75 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔ derivedSubgroup hG = GROUP_2.trivialSubgroup hG := by
  constructor
  · intro hcomm
    have hT := GROUP_2.trivialSubgroup_isSubgroup hG
    have hsub : GROUP_2.isSubgroup (derivedSubgroup hG) (GROUP_2.trivialSubgroup hG) := by
      refine GROUP_4.gr_minimal hG (commutatorsSet_sub G G.carrier G.carrier) hT ?_
      intro x hx
      change x ∈ commutators G at hx
      rw [(th59 hG).mp hcomm] at hx
      rw [GROUP_2.trivialSubgroup_carrier]
      exact hx
    have hsup : (GROUP_2.trivialSubgroup hG).carrier ⊆ (derivedSubgroup hG).carrier := fun x hx => by
      rw [(th1 hG x).mp hx]
      exact GROUP_2.th46 hG (derivedSubgroup_isSubgroup hG)
    exact GROUP_2.th59 (derivedSubgroup_isSubgroup hG) hT (eq_of_sub hsub.2.2.1 hsup)
  · intro heq
    refine (th37 hG).mpr fun a b ha hb => ?_
    have hmem : comm G a b ∈ (derivedSubgroup hG).carrier := th74 hG ha hb
    rw [heq] at hmem
    exact (th1 hG _).mp hmem

private theorem card_two_cases {X u v : TarskiSet.{u}}
    (_hfin : FINSET_1.isFinite X) (hcard : CARD_1.card X = CARD_1.num2)
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
    ∀ w, w ∈ X → w = u ∨ w = v := by
  intro w hw
  apply Classical.byContradiction
  intro hnot
  have hwu : w ≠ u := fun h => hnot (Or.inl h)
  have hwv : w ≠ v := fun h => hnot (Or.inr h)
  have hsub : TARSKI.upair u v ∪ TARSKI.singleton w ⊆ X := by
    intro z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with huv | hws
    · rcases (TARSKI.def2 u v z).mp huv with rfl | rfl <;> assumption
    · rw [(TARSKI.def1 w z).mp hws]; exact hw
  have hpair_fin : FINSET_1.isFinite (TARSKI.upair u v) := FINSET_1.upair_isFinite u v
  have hwnot : w ∉ TARSKI.upair u v := fun h => ((TARSKI.def2 u v w).mp h).elim hwu hwv
  have hcard_pair : CARD_1.card (TARSKI.upair u v) = CARD_1.num2 := CARD_2.th57 hne
  have hcard3 : CARD_1.card (TARSKI.upair u v ∪ TARSKI.singleton w) =
      XCMPLX_0.add CARD_1.num2 FUNCT_3.one := by
    rw [CARD_2.th41 hpair_fin hwnot, hcard_pair]
  have hsubC : CARD_1.card (TARSKI.upair u v ∪ TARSKI.singleton w) ⊆ CARD_1.card X :=
    CARD_1.th11 hsub
  rw [hcard3, hcard] at hsubC
  have h2N : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
    change ORDINAL1.isNatural (ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u})))
    exact ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  have hsucc : XCMPLX_0.add (CARD_1.num2 : TarskiSet.{u}) FUNCT_3.one = ORDINAL1.succ CARD_1.num2 :=
    (NAT_1.th38 h2N).symm
  rw [hsucc] at hsubC
  have hmem : (CARD_1.num2 : TarskiSet.{u}) ∈ ORDINAL1.succ (CARD_1.num2 : TarskiSet.{u}) := by
    rw [ORDINAL1.succ_def, XBOOLE_0.def3]; exact Or.inr ((TARSKI.def1 _ _).mpr rfl)
  have hself : (CARD_1.num2 : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) := hsubC _ hmem
  rcases TARSKI.regularity ((TARSKI.def1 (CARD_1.num2 : TarskiSet.{u}) CARD_1.num2).mpr rfl) with ⟨y, hy, hdisj⟩
  rw [(TARSKI.def1 _ _).mp hy] at hdisj
  exact hdisj ⟨CARD_1.num2, (TARSKI.def1 _ _).mpr rfl, hself⟩

/-- Mizar GROUP_5:76: if Left_Cosets H is finite and index H = 2, then G' is Subgroup of H. -/
theorem th76 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G)
    (hfin : FINSET_1.isFinite (GROUP_2.LeftCosets G H))
    (hidx : GROUP_2.Index G H = CARD_1.num2) :
    GROUP_2.isSubgroup (derivedSubgroup hG) H := by
  -- Step 1: Any two elements outside H lie in the same left coset of H, hence x" * y ∈ H and x * y ∈ H
  have hHcos : H.carrier ∈ GROUP_2.LeftCosets G H := (GROUP_2.th135 hG hH).1
  have htwo_out : ∀ x y, x ∈ G.carrier → y ∈ G.carrier → x ∉ H.carrier → y ∉ H.carrier →
      ALGSTR_0.mul G (GROUP_1.invG G x) y ∈ H.carrier := by
    intro x y hx hy hxH hyH
    have hxcos : GROUP_2.lCoset G x H ∈ GROUP_2.LeftCosets G H :=
      GROUP_2.mem_LeftCosets_iff.mpr ⟨x, hx, rfl⟩
    have hycos : GROUP_2.lCoset G y H ∈ GROUP_2.LeftCosets G H :=
      GROUP_2.mem_LeftCosets_iff.mpr ⟨y, hy, rfl⟩
    have hlcos_mem : ∀ z, z ∈ G.carrier → z ∈ GROUP_2.lCoset G z H := fun z hz => by
      unfold GROUP_2.lCoset GROUP_2.lMul GROUP_2.carr
      exact (GROUP_2.th8 hG.1).mpr ⟨z, GROUP_1.oneG G, hz, one_mem hG.1,
        (mul_one hG hz).symm, (TARSKI.def1 z z).mpr rfl, GROUP_2.th46 hG hH⟩
    have hxne : GROUP_2.lCoset G x H ≠ H.carrier := fun h => hxH (h ▸ hlcos_mem x hx)
    have hyne : GROUP_2.lCoset G y H ≠ H.carrier := fun h => hyH (h ▸ hlcos_mem y hy)
    have hcases := card_two_cases hfin hidx hHcos hxcos hxne.symm (GROUP_2.lCoset G y H) hycos
    have hyeq : GROUP_2.lCoset G y H = GROUP_2.lCoset G x H := hcases.resolve_left hyne
    have hy_in_xH : y ∈ GROUP_2.lCoset G x H := hyeq ▸ hlcos_mem y hy
    unfold GROUP_2.lCoset GROUP_2.lMul GROUP_2.carr at hy_in_xH
    rcases (GROUP_2.th8 hG.1).mp hy_in_xH with ⟨x', h, _, hhG, heq, hx', hhH⟩
    rw [(TARSKI.def1 x x').mp hx'] at heq
    rw [heq, ← mul_assoc hG (inv_mem hG.1 x) hx hhG, inv_mul hG hx, one_mul hG hhG]
    exact hhH
  have hmul_out : ∀ x y, x ∈ G.carrier → y ∈ G.carrier → x ∉ H.carrier → y ∉ H.carrier →
      ALGSTR_0.mul G x y ∈ H.carrier := by
    intro x y hx hy hxH hyH
    have hx'H : GROUP_1.invG G x ∉ H.carrier := fun h => by
      have := GROUP_2.th51 hG hH h
      rw [inv_inv hG hx] at this; exact hxH this
    have h := htwo_out (GROUP_1.invG G x) y (inv_mem hG.1 x) hy hx'H hyH
    rw [inv_inv hG hx] at h
    exact h
  -- Step 2: H is closed under conjugation by any g ∈ G
  have hconjH : ∀ h g, h ∈ H.carrier → g ∈ G.carrier → GROUP_3.conj G h g ∈ H.carrier := by
    intro h g hh hg
    by_cases hgH : g ∈ H.carrier
    · exact th2 hG hH hh hgH
    · have hg'h_out : ALGSTR_0.mul G (GROUP_1.invG G g) h ∉ H.carrier := fun hm => by
        have hg'H : GROUP_1.invG G g ∈ H.carrier := by
          have := GROUP_2.th50 hG.1 hH hm (GROUP_2.th51 hG hH hh)
          rw [mul_assoc hG (inv_mem hG.1 g) (hH.2.2.1 h hh) (inv_mem hG.1 h),
              mul_inv hG (hH.2.2.1 h hh), mul_one hG (inv_mem hG.1 g)] at this
          exact this
        have := GROUP_2.th51 hG hH hg'H
        rw [inv_inv hG hg] at this; exact hgH this
      exact hmul_out (ALGSTR_0.mul G (GROUP_1.invG G g) h) g
        (mul_mem hG.1 (inv_mem hG.1 g) (hH.2.2.1 h hh)) hg hg'h_out hgH
  -- Step 3: Every commutator [.a, b.] lies in H, hence G' = gr(commutators G) ⊆ H
  refine GROUP_4.gr_minimal hG (commutatorsSet_sub G G.carrier G.carrier) hH ?_
  intro x hx
  rcases (th58 hG x).mp hx with ⟨a, b, ha, hb, rfl⟩
  by_cases haH : a ∈ H.carrier
  · rw [(th18 hG ha hb).2]
    exact GROUP_2.th50 hG.1 hH (GROUP_2.th51 hG hH haH) (hconjH a b haH hb)
  · by_cases hbH : b ∈ H.carrier
    · rw [(th18 hG ha hb).1]
      exact GROUP_2.th50 hG.1 hH (hconjH (GROUP_1.invG G b) a (GROUP_2.th51 hG hH hbH) ha) hbH
    · rw [th17 hG ha hb]
      exact GROUP_2.th50 hG.1 hH
        (GROUP_2.th51 hG hH (hmul_out b a hb ha hbH haH))
        (hmul_out a b ha hb haH hbH)

-- ============================================================================
-- Section 7: Center of a Group (Def10, Th77–Th82)
-- ============================================================================

noncomputable def centerCarrier (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier
    (fun a => ∀ b, b ∈ G.carrier → ALGSTR_0.mul G a b = ALGSTR_0.mul G b a))

theorem mem_centerCarrier (G : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) :
    a ∈ centerCarrier G ↔
      a ∈ G.carrier ∧ ∀ b, b ∈ G.carrier → ALGSTR_0.mul G a b = ALGSTR_0.mul G b a :=
  Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun a => ∀ b, b ∈ G.carrier → ALGSTR_0.mul G a b = ALGSTR_0.mul G b a)) a

theorem centerCarrier_sub (G : ALGSTR_0.MultMagma.{u}) :
    centerCarrier G ⊆ G.carrier := fun x hx => ((mem_centerCarrier G x).mp hx).1

theorem centerCarrier_ne {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    centerCarrier G ≠ (∅ : TarskiSet.{u}) := by
  have h1 : GROUP_1.oneG G ∈ centerCarrier G :=
    (mem_centerCarrier G _).mpr ⟨one_mem hG.1, fun b hb => by rw [one_mul hG hb, mul_one hG hb]⟩
  exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h1)

theorem centerCarrier_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ∀ x y, x ∈ centerCarrier G → y ∈ centerCarrier G → ALGSTR_0.mul G x y ∈ centerCarrier G := by
  intro x y hx hy
  have ⟨hxG, hxC⟩ := (mem_centerCarrier G x).mp hx
  have ⟨hyG, hyC⟩ := (mem_centerCarrier G y).mp hy
  refine (mem_centerCarrier G _).mpr ⟨mul_mem hG.1 hxG hyG, fun b hb => ?_⟩
  rw [mul_assoc hG hxG hyG hb, hyC b hb, ← mul_assoc hG hxG hb hyG, hxC b hb, mul_assoc hG hb hxG hyG]

theorem centerCarrier_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ∀ x, x ∈ centerCarrier G → GROUP_1.invG G x ∈ centerCarrier G := by
  intro x hx
  have ⟨hxG, hxC⟩ := (mem_centerCarrier G x).mp hx
  have hx' := inv_mem hG.1 x
  refine (mem_centerCarrier G _).mpr ⟨hx', fun b hb => ?_⟩
  -- x * b = b * x => x" * (x * b) * x" = x" * (b * x) * x" => b * x" = x" * b
  have h := congrArg (fun z => ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G x) z) (GROUP_1.invG G x))
    (hxC b hb)
  rw [← mul_assoc hG hx' hxG hb, inv_mul hG hxG, one_mul hG hb,
      mul_assoc hG hx' (mul_mem hG.1 hb hxG) hx',
      mul_assoc hG hb hxG hx', mul_inv hG hxG, mul_one hG hb] at h
  exact h.symm

/-- Mizar GROUP_5:def 10: center G, the center of G. -/
noncomputable def center {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ALGSTR_0.MultMagma.{u} :=
  GROUP_2.mkSubgroup hG (centerCarrier_sub G) (centerCarrier_ne hG)
    (centerCarrier_mul hG) (centerCarrier_inv hG)

theorem center_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_2.isSubgroup (center hG) G :=
  GROUP_2.mkSubgroup_isSubgroup hG (centerCarrier_sub G) (centerCarrier_ne hG)
    (centerCarrier_mul hG) (centerCarrier_inv hG)

/-- Mizar GROUP_5:77: a ∈ center G ↔ ∀ b ∈ G, a * b = b * a (for a ∈ G). -/
theorem th77 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ (center hG).carrier ↔ ∀ b, b ∈ G.carrier → ALGSTR_0.mul G a b = ALGSTR_0.mul G b a := by
  change a ∈ centerCarrier G ↔ _
  rw [mem_centerCarrier G a]
  exact ⟨And.right, fun h => ⟨ha, h⟩⟩

/-- Mizar GROUP_5:78: center G is a normal subgroup of G. -/
theorem th78 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_3.isNormal hG (center hG) (center_isSubgroup hG) := by
  have hZ := center_isSubgroup hG
  intro g hg
  apply GROUP_2.th59 (GROUP_3.subConj_isSubgroup hG hZ hg) hZ
  apply eq_of_mem
  intro x
  rw [GROUP_3.th58 hG hZ hg]
  constructor
  · rintro ⟨a, haG, rfl, haZ⟩
    have haC := (th77 hG haG).mp haZ
    have hconj_eq : GROUP_3.conj G a g = a := by
      unfold GROUP_3.conj
      rw [mul_assoc hG (inv_mem hG.1 g) haG hg, haC g hg,
          ← mul_assoc hG (inv_mem hG.1 g) hg haG, inv_mul hG hg, one_mul hG haG]
    rw [hconj_eq]; exact haZ
  · intro hxZ
    have hxG := hZ.2.2.1 x hxZ
    have hxC := (th77 hG hxG).mp hxZ
    refine ⟨x, hxG, ?_, hxZ⟩
    unfold GROUP_3.conj
    rw [mul_assoc hG (inv_mem hG.1 g) hxG hg, hxC g hg,
        ← mul_assoc hG (inv_mem hG.1 g) hg hxG, inv_mul hG hg, one_mul hG hxG]

/-- Mizar GROUP_5:79: every subgroup of center G is normal in G. -/
theorem th79 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) (hHZ : GROUP_2.isSubgroup H (center hG)) :
    GROUP_3.isNormal hG H hH := by
  intro g hg
  apply GROUP_2.th59 (GROUP_3.subConj_isSubgroup hG hH hg) hH
  apply eq_of_mem
  intro x
  rw [GROUP_3.th58 hG hH hg]
  constructor
  · rintro ⟨a, haG, rfl, haH⟩
    have haC := (th77 hG haG).mp (hHZ.2.2.1 a haH)
    have hconj_eq : GROUP_3.conj G a g = a := by
      unfold GROUP_3.conj
      rw [mul_assoc hG (inv_mem hG.1 g) haG hg, haC g hg,
          ← mul_assoc hG (inv_mem hG.1 g) hg haG, inv_mul hG hg, one_mul hG haG]
    rw [hconj_eq]; exact haH
  · intro hxH
    have hxG := hH.2.2.1 x hxH
    have hxC := (th77 hG hxG).mp (hHZ.2.2.1 x hxH)
    refine ⟨x, hxG, ?_, hxH⟩
    unfold GROUP_3.conj
    rw [mul_assoc hG (inv_mem hG.1 g) hxG hg, hxC g hg,
        ← mul_assoc hG (inv_mem hG.1 g) hg hxG, inv_mul hG hg, one_mul hG hxG]

/-- Mizar GROUP_5:80: center G is commutative. -/
theorem th80 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative (center hG) := by
  have hZ := center_isSubgroup hG
  intro a b ha hb
  have haZ : a ∈ (center hG).carrier := elem_mem hZ.1 ha
  have hbZ : b ∈ (center hG).carrier := elem_mem hZ.1 hb
  have haG : a ∈ G.carrier := hZ.2.2.1 a haZ
  have hbG : b ∈ G.carrier := hZ.2.2.1 b hbZ
  rw [GROUP_2.th43 hG.1 hZ haZ hbZ, GROUP_2.th43 hG.1 hZ hbZ haZ]
  exact (th77 hG haG).mp haZ b hbG

/-- Mizar GROUP_5:81: a ∈ center G ↔ con_class a = {a}. -/
theorem th81 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ (center hG).carrier ↔ GROUP_3.conClassElem G a = TARSKI.singleton a := by
  rw [th77 hG ha]
  constructor
  · intro haC
    apply eq_of_mem
    intro x
    rw [GROUP_3.th79 hG ha, TARSKI.def1]
    constructor
    · rintro ⟨b, hbG, rfl, hconj⟩
      rcases (GROUP_3.th74 hG ha hbG).mp hconj with ⟨g, hg, rfl⟩
      unfold GROUP_3.conj
      rw [mul_assoc hG (inv_mem hG.1 g) ha hg, haC g hg,
          ← mul_assoc hG (inv_mem hG.1 g) hg ha, inv_mul hG hg, one_mul hG ha]
    · intro hxa; rw [hxa]
      exact ⟨a, ha, rfl, GROUP_3.th75 hG ha⟩
  · intro heq b hb
    have hmem : GROUP_3.conj G a b ∈ TARSKI.singleton a := heq ▸ GROUP_3.th82 hG ha hb
    have hconj_eq : GROUP_3.conj G a b = a := (TARSKI.def1 a _).mp hmem
    have hmul := congrArg (ALGSTR_0.mul G b) hconj_eq
    unfold GROUP_3.conj at hmul
    rw [← mul_assoc hG hb (mul_mem hG.1 (inv_mem hG.1 b) ha) hb,
        ← mul_assoc hG hb (inv_mem hG.1 b) ha,
        mul_inv hG hb, one_mul hG ha] at hmul
    exact hmul

/-- Mizar GROUP_5:82: G is commutative ↔ center G = G. -/
theorem th82 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔ center hG = G := by
  have hZ := center_isSubgroup hG
  constructor
  · intro hcomm
    apply GROUP_2.th59 hZ (GROUP_2.th54 hG)
    apply eq_of_sub hZ.2.2.1
    intro a ha
    exact (th77 hG ha).mpr fun b hb =>
      hcomm a b (mem_elem ha) (mem_elem hb)
  · intro heq a b ha hb
    have haG := elem_mem hG.1 ha
    have hbG := elem_mem hG.1 hb
    have haZ : a ∈ (center hG).carrier := heq.symm ▸ haG
    exact (th77 hG haG).mp haZ b hbG

end GROUP_5

end
