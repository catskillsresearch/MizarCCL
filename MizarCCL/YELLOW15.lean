module

public import MizarCCL.WAYBEL23
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_0
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_2
public import MizarCCL.PRE_TOPC
public import MizarCCL.T_0TOPSP
public import MizarCCL.CARD_4
public import MizarCCL.CARD_1
public import MizarCCL.EQREL_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.MARGREL1
public import MizarCCL.XBOOLEAN
public import MizarCCL.FINSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS

/-!
# YELLOW15: Components and Basis of Topological Spaces

1-to-1 Lean 4 translation of Mizar MML article `YELLOW15`
(Robert Milewski, 1999, *Components and Basis of Topological Spaces*).

Contains:
- Scheme `sch_SeqLambda1C`
- `MergeSequence` (`Def1`) and theorems `th4`–`th15` (`Th1`–`Th3` were canceled in MML)
- Cluster registration `reg_finseq_boolean_valued`
- `Components` (`Def2`), cluster `reg_Components_finite`, and theorems `th16`–`th19`
- `isInGeneralPosition` (`Def3`) and theorems `th20`–`th22`
- Relational / lattice theorems `th23`–`th27` and cluster `reg_carrier_closed_bounded`
- Topological basis theorems `th28`–`th31`
-/

@[expose] public section

namespace YELLOW15

open ORDERS_2

private theorem len_eq_of_dom {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : ORDINAL1.isNatural n) (hdom : RELAT_1.dom p = FINSEQ_1.Seg n) :
    FINSEQ_1.len p = n := by
  show CARD_1.card p = n
  rw [CARD_1.th62 hp.1, hdom, FINSEQ_1.th57 hn]

private theorem mem_Seg_num3 {k : TarskiSet.{u}} :
    k ∈ FINSEQ_1.Seg CARD_1.num3 ↔ k = FUNCT_3.one ∨ k = CARD_1.num2 ∨ k = CARD_1.num3 := by
  have h3eq : FINSEQ_1.Seg.{u} CARD_1.num3 = TARSKI.upair FUNCT_3.one CARD_1.num2 ∪ TARSKI.singleton CARD_1.num3 := by
    have h45 := (FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence (∅ : TarskiSet.{u}) ∅ ∅)).mp rfl
    have h43 := (FINSEQ_1.th43 (∅ : TarskiSet.{u}) ∅ ∅).2
    have hxy := FINSEQ_1.pairSeq_isFinSequence (∅ : TarskiSet.{u}) ∅
    have hz := FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})
    have hlenxy : FINSEQ_1.len (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) ∅) = CARD_1.num2 := ((FINSEQ_1.th44 hxy).mp rfl).1
    have hlenz : FINSEQ_1.len (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) = FUNCT_3.one := ((FINSEQ_1.th40 hz).mp rfl).1
    have hdom3 : RELAT_1.dom (FINSEQ_1.tripleSeq (∅ : TarskiSet.{u}) ∅ ∅) = FINSEQ_1.Seg CARD_1.num3 := by
      rw [← h45.1]; exact (FINSEQ_1.def3 (FINSEQ_1.tripleSeq_isFinSequence ∅ ∅ ∅)).symm
    rw [← hdom3, h43]
    have h7 := (FINSEQ_1.def7 hxy hz).1
    rw [h7, hlenxy, hlenz]
    have hadd : XCMPLX_0.add (CARD_1.num2 : TarskiSet.{u}) FUNCT_3.one = CARD_1.num3 := by
      have hlen3 := FINSEQ_1.th22 hxy hz
      rw [← h43, h45.1, hlenxy, hlenz] at hlen3; exact hlen3.symm
    rw [← FINSEQ_1.th2.2, ← hadd]
    exact (FINSEQ_1.th9 (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural))).symm
  rw [h3eq, XBOOLE_0.def3, TARSKI.def2, TARSKI.def1]
  exact or_assoc

-- =========================================================================
-- Section 1: Preliminaries (Scheme SeqLambda1C)
-- =========================================================================

/-- `YELLOW15:sch SeqLambda1C`: Piecewise definition of a `FinSequence of D` of length `n`. -/
theorem sch_SeqLambda1C {n D : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (C : TarskiSet.{u} → Prop) (F G : TarskiSet.{u} → TarskiSet.{u})
    (hFG : ∀ i, i ∈ FINSEQ_1.Seg n → (C i → F i ∈ D) ∧ (¬ C i → G i ∈ D)) :
    ∃ p, FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.len p = n ∧
      ∀ i, i ∈ FINSEQ_1.Seg n → (C i → FUNCT_1.apply p i = F i) ∧ (¬ C i → FUNCT_1.apply p i = G i) := by
  let val : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    @ite _ (C i) (Classical.propDecidable _) (F i) (G i)
  let p := AXIOMS.sep (ZFMISC_1.product (FINSEQ_1.Seg n) D)
    (fun z => ∃ i, i ∈ FINSEQ_1.Seg n ∧ z = TARSKI.pair i (val i))
  have hval_mem : ∀ i, i ∈ FINSEQ_1.Seg n → val i ∈ D := fun i hi => by
    dsimp only [val]
    by_cases hC : C i
    · rw [ite_eq_left hC]; exact (hFG i hi).1 hC
    · rw [ite_eq_right hC]; exact (hFG i hi).2 hC
  have hrel : RELAT_1.isRelation p := fun z hz => by
    obtain ⟨i, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨i, val i, rfl⟩
  have hfl : FUNCT_1.isFunctionLike p := fun x y1 y2 h1 h2 => by
    obtain ⟨i1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨i2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg n := by
    apply TARSKI.extensionality; intro i
    constructor
    · intro hi
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ i).mp hi
      obtain ⟨i', hi', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hi'
    · intro hi
      exact (RELAT_1.dom_iff _ i).mpr ⟨val i,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hval_mem i hi⟩, i, hi, rfl⟩⟩
  have hrng : RELAT_1.rng p ⊆ D := fun y hy => by
    obtain ⟨_, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hp).1).2
  have hfs : FINSEQ_1.isFinSequence p := ⟨⟨hrel, hfl⟩, n, hn, hdom⟩
  have hlen : FINSEQ_1.len p = n := len_eq_of_dom hfs hn hdom
  refine ⟨p, ⟨hfs, hrng⟩, hlen, fun i hi => ?_⟩
  have hpair : TARSKI.pair i (val i) ∈ p :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hval_mem i hi⟩, i, hi, rfl⟩
  have happ : FUNCT_1.apply p i = val i := FUNCT_1.apply_of_mem hfl hpair
  constructor
  · intro hC; rw [happ]; dsimp only [val]; rw [ite_eq_left hC]
  · intro hnC; rw [happ]; dsimp only [val]; rw [ite_eq_right hnC]

-- =========================================================================
-- Section 2: MergeSequence (Def1, Th4–Th15, Cluster)
-- =========================================================================

/-- `YELLOW15:def 1` (`Def1`): `MergeSequence X p q` is the `FinSequence of bool X`
of length `len p` whose `i`-th entry is `p.i` if `q.i = TRUE` and `X \ p.i` otherwise. -/
noncomputable def MergeSequence (X p q : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom p) (ZFMISC_1.bool X))
    (fun z => ∃ i, i ∈ RELAT_1.dom p ∧
      z = TARSKI.pair i (@ite _ (FUNCT_1.apply q i = XBOOLEAN.TRUE) (Classical.propDecidable _)
        (FUNCT_1.apply p i) (XBOOLE_0.sdiffSet X (FUNCT_1.apply p i))))

theorem MergeSequence_isFinSequenceOf {X p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p) :
    FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) (MergeSequence X p q) ∧
      FINSEQ_1.len (MergeSequence X p q) = FINSEQ_1.len p ∧
      RELAT_1.dom (MergeSequence X p q) = RELAT_1.dom p := by
  obtain ⟨hfs, hrng_p⟩ := hp
  obtain ⟨n, hn, hdom_p⟩ := hfs.2
  have hrel : RELAT_1.isRelation (MergeSequence X p q) := fun z hz => by
    obtain ⟨i, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨i, _, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (MergeSequence X p q) := fun x y1 y2 h1 h2 => by
    obtain ⟨i1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨i2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hval_mem : ∀ i, i ∈ RELAT_1.dom p →
      @ite _ (FUNCT_1.apply q i = XBOOLEAN.TRUE) (Classical.propDecidable _)
        (FUNCT_1.apply p i) (XBOOLE_0.sdiffSet X (FUNCT_1.apply p i)) ∈ ZFMISC_1.bool X := by
    intro i hi
    by_cases hT : FUNCT_1.apply q i = XBOOLEAN.TRUE
    · rw [ite_eq_left hT]
      exact hrng_p _ ((RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec hi⟩)
    · rw [ite_eq_right hT]
      exact (ZFMISC_1.def1 _ _).mpr (fun u hu => ((XBOOLE_0.def5 _ _ _).mp hu).1)
  have hdom : RELAT_1.dom (MergeSequence X p q) = RELAT_1.dom p := by
    apply TARSKI.extensionality; intro i
    constructor
    · intro hi
      obtain ⟨_, hz⟩ := (RELAT_1.dom_iff _ i).mp hi
      obtain ⟨i', hi', hzeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
      rw [(XTUPLE_0.th1 hzeq).1]; exact hi'
    · intro hi
      exact (RELAT_1.dom_iff _ i).mpr ⟨_,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hval_mem i hi⟩, i, hi, rfl⟩⟩
  have hrng : RELAT_1.rng (MergeSequence X p q) ⊆ ZFMISC_1.bool X := fun y hy => by
    obtain ⟨_, hz⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hz).1).2
  have hmfs : FINSEQ_1.isFinSequence (MergeSequence X p q) := ⟨⟨hrel, hfl⟩, n, hn, hdom.trans hdom_p⟩
  have hlen : FINSEQ_1.len (MergeSequence X p q) = FINSEQ_1.len p := by
    rw [len_eq_of_dom hmfs hn (hdom.trans hdom_p), len_eq_of_dom hfs hn hdom_p]
  exact ⟨⟨hmfs, hrng⟩, hlen, hdom⟩

theorem MergeSequence_apply {X p q i : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p) (hi : i ∈ RELAT_1.dom p) :
    FUNCT_1.apply (MergeSequence X p q) i =
      @ite _ (FUNCT_1.apply q i = XBOOLEAN.TRUE) (Classical.propDecidable _)
        (FUNCT_1.apply p i) (XBOOLE_0.sdiffSet X (FUNCT_1.apply p i)) := by
  have hm := (MergeSequence_isFinSequenceOf (q := q) hp).1.1.1
  have hval_mem : @ite _ (FUNCT_1.apply q i = XBOOLEAN.TRUE) (Classical.propDecidable _)
        (FUNCT_1.apply p i) (XBOOLE_0.sdiffSet X (FUNCT_1.apply p i)) ∈ ZFMISC_1.bool X := by
    by_cases hT : FUNCT_1.apply q i = XBOOLEAN.TRUE
    · rw [ite_eq_left hT]; exact hp.2 _ ((RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec hi⟩)
    · rw [ite_eq_right hT]; exact (ZFMISC_1.def1 _ _).mpr (fun u hu => ((XBOOLE_0.def5 _ _ _).mp hu).1)
  have hpair : TARSKI.pair i (@ite _ (FUNCT_1.apply q i = XBOOLEAN.TRUE) (Classical.propDecidable _)
        (FUNCT_1.apply p i) (XBOOLE_0.sdiffSet X (FUNCT_1.apply p i))) ∈ MergeSequence X p q :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hval_mem⟩, i, hi, rfl⟩
  exact FUNCT_1.apply_of_mem hm.2 hpair

/-- `YELLOW15:4` (`Th4`): `dom (MergeSequence X p q) = dom p`. -/
theorem th4 {X p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p) :
    RELAT_1.dom (MergeSequence X p q) = RELAT_1.dom p :=
  (MergeSequence_isFinSequenceOf (q := q) hp).2.2

/-- `YELLOW15:5` (`Th5`): If `q.i = TRUE`, then `(MergeSequence X p q).i = p.i`. -/
theorem th5 {X p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p)
    (hq : FUNCT_1.apply q i = XBOOLEAN.TRUE) :
    FUNCT_1.apply (MergeSequence X p q) i = FUNCT_1.apply p i := by
  by_cases hi : i ∈ RELAT_1.dom p
  · rw [MergeSequence_apply hp hi, ite_eq_left hq]
  · have hi' : i ∉ RELAT_1.dom (MergeSequence X p q) := by rwa [th4 hp]
    rw [FUNCT_1.apply_of_not_mem hi', FUNCT_1.apply_of_not_mem hi]

/-- `YELLOW15:6` (`Th6`): If `i ∈ dom p` and `q.i = FALSE`, then `(MergeSequence X p q).i = X \ p.i`. -/
theorem th6 {X p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p)
    (hi : i ∈ RELAT_1.dom p) (hq : FUNCT_1.apply q i = XBOOLEAN.FALSE) :
    FUNCT_1.apply (MergeSequence X p q) i = XBOOLE_0.sdiffSet X (FUNCT_1.apply p i) := by
  rw [MergeSequence_apply hp hi]
  have hne : FUNCT_1.apply q i ≠ XBOOLEAN.TRUE := fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ XBOOLEAN.TRUE := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [← h, hq] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  rw [ite_eq_right hne]
private theorem emptySeq_isFinSeqOf (D : TarskiSet.{u}) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.emptySeq D) :=
  ⟨FINSEQ_1.empty_isFinSequence, fun _ h => by
    obtain ⟨_, hp⟩ := (RELAT_1.rng_iff _ _).mp h
    exact False.elim ((XBOOLE_0.empty_iff _).mp hp)⟩

/-- `YELLOW15:7` (unlabeled `Th7`): `len (MergeSequence X (<*>(bool X)) q) = 0`. -/
theorem th7 (X q : TarskiSet.{u}) :
    FINSEQ_1.len (MergeSequence X (FINSEQ_1.emptySeq (ZFMISC_1.bool X)) q) = (∅ : TarskiSet.{u}) := by
  rw [(MergeSequence_isFinSequenceOf (q := q) (emptySeq_isFinSeqOf _)).2.1]
  exact CARD_1.th27

/-- `YELLOW15:8` (`Th8`): `MergeSequence X (<*>(bool X)) q = <*>(bool X)`. -/
theorem th8 (X q : TarskiSet.{u}) :
    MergeSequence X (FINSEQ_1.emptySeq (ZFMISC_1.bool X)) q = FINSEQ_1.emptySeq (ZFMISC_1.bool X) := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    obtain ⟨i, hi, _⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ i).mp hi
    exact False.elim ((XBOOLE_0.empty_iff _).mp hp)
  · intro hz; exact False.elim ((XBOOLE_0.empty_iff _).mp hz)

private theorem singletonSeq_isFinSeqOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, fun y hy => ?_⟩
  rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2] at hy
  rw [(TARSKI.def1 x y).mp hy]; exact hx

/-- `YELLOW15:9` (unlabeled `Th9`): `len (MergeSequence X <*x*> q) = 1`. -/
theorem th9 {X x q : TarskiSet.{u}} (hx : x ⊆ X) :
    FINSEQ_1.len (MergeSequence X (FINSEQ_1.singletonSeq x) q) = FUNCT_3.one := by
  have hp := singletonSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx)
  rw [(MergeSequence_isFinSequenceOf (q := q) hp).2.1]
  exact ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

/-- `YELLOW15:10` (unlabeled `Th10`): Entry 1 of `MergeSequence X <*x*> q`. -/
theorem th10 {X x q : TarskiSet.{u}} (hx : x ⊆ X) :
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.singletonSeq x) q) FUNCT_3.one = x) ∧
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.singletonSeq x) q) FUNCT_3.one = XBOOLE_0.sdiffSet X x) := by
  have hp := singletonSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx)
  have h1 : FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
    ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
    rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence x),
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1, FINSEQ_1.th2.1]
    exact (TARSKI.def1 _ _).mpr rfl
  exact ⟨fun hT => by rw [th5 hp hT, h1], fun hF => by rw [th6 hp h1d hF, h1]⟩

private theorem pairSeq_isFinSeqOf {D x y : TarskiSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq x y) := by
  have hfs := FINSEQ_1.pairSeq_isFinSequence x y
  have h44 := (FINSEQ_1.th44 hfs).mp rfl
  refine ⟨hfs, fun z hz => ?_⟩
  obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ z).mp hz
  have hi : i ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) := (RELAT_1.dom_iff _ i).mpr ⟨z, hpair⟩
  have hdom : RELAT_1.dom (FINSEQ_1.pairSeq x y) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [← h44.1]; exact (FINSEQ_1.def3 hfs).symm
  rw [hdom, FINSEQ_1.th2.2] at hi
  have hz_eq : z = FUNCT_1.apply (FINSEQ_1.pairSeq x y) i := (FUNCT_1.apply_of_mem hfs.1.2 hpair).symm
  rw [hz_eq]
  rcases (TARSKI.def2 _ _ _).mp hi with rfl | rfl
  · rw [h44.2.1]; exact hx
  · rw [h44.2.2]; exact hy

/-- `YELLOW15:11` (unlabeled `Th11`): `len (MergeSequence X <*x, y*> q) = 2`. -/
theorem th11 {X x y q : TarskiSet.{u}} (hx : x ⊆ X) (hy : y ⊆ X) :
    FINSEQ_1.len (MergeSequence X (FINSEQ_1.pairSeq x y) q) = CARD_1.num2 := by
  have hp := pairSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx) ((ZFMISC_1.def1 X y).mpr hy)
  rw [(MergeSequence_isFinSequenceOf (q := q) hp).2.1]
  exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1

/-- `YELLOW15:12` (unlabeled `Th12`): Entries 1 and 2 of `MergeSequence X <*x, y*> q`. -/
theorem th12 {X x y q : TarskiSet.{u}} (hx : x ⊆ X) (hy : y ⊆ X) :
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.pairSeq x y) q) FUNCT_3.one = x) ∧
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.pairSeq x y) q) FUNCT_3.one = XBOOLE_0.sdiffSet X x) ∧
    (FUNCT_1.apply q CARD_1.num2 = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.pairSeq x y) q) CARD_1.num2 = y) ∧
    (FUNCT_1.apply q CARD_1.num2 = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.pairSeq x y) q) CARD_1.num2 = XBOOLE_0.sdiffSet X y) := by
  have hp := pairSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx) ((ZFMISC_1.def1 X y).mpr hy)
  have h44 := (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl
  have hdom : RELAT_1.dom (FINSEQ_1.pairSeq x y) = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [(FINSEQ_1.def3 hp.1).symm, h44.1, FINSEQ_1.th2.2]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  exact ⟨fun hT => by rw [th5 hp hT, h44.2.1], fun hF => by rw [th6 hp h1d hF, h44.2.1],
    fun hT => by rw [th5 hp hT, h44.2.2], fun hF => by rw [th6 hp h2d hF, h44.2.2]⟩

private theorem tripleSeq_isFinSeqOf {D x y z : TarskiSet.{u}}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.tripleSeq x y z) := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have h45 := (FINSEQ_1.th45 hfs).mp rfl
  refine ⟨hfs, fun w hw => ?_⟩
  obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ w).mp hw
  have hi : i ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) := (RELAT_1.dom_iff _ i).mpr ⟨w, hpair⟩
  have hdom : RELAT_1.dom (FINSEQ_1.tripleSeq x y z) = FINSEQ_1.Seg CARD_1.num3 := by
    rw [← h45.1]; exact (FINSEQ_1.def3 hfs).symm
  rw [hdom] at hi
  have hw_eq : w = FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) i := (FUNCT_1.apply_of_mem hfs.1.2 hpair).symm
  rw [hw_eq]
  rcases mem_Seg_num3.mp hi with rfl | rfl | rfl
  · rw [h45.2.1]; exact hx
  · rw [h45.2.2.1]; exact hy
  · rw [h45.2.2.2]; exact hz

/-- `YELLOW15:13` (unlabeled `Th13`): `len (MergeSequence X <*x, y, z*> q) = 3`. -/
theorem th13 {X x y z q : TarskiSet.{u}} (hx : x ⊆ X) (hy : y ⊆ X) (hz : z ⊆ X) :
    FINSEQ_1.len (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) = CARD_1.num3 := by
  have hp := tripleSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx) ((ZFMISC_1.def1 X y).mpr hy)
    ((ZFMISC_1.def1 X z).mpr hz)
  rw [(MergeSequence_isFinSequenceOf (q := q) hp).2.1]
  exact ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).1

/-- `YELLOW15:14` (unlabeled `Th14`): Entries 1, 2, 3 of `MergeSequence X <*x, y, z*> q`. -/
theorem th14 {X x y z q : TarskiSet.{u}} (hx : x ⊆ X) (hy : y ⊆ X) (hz : z ⊆ X) :
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) FUNCT_3.one = x) ∧
    (FUNCT_1.apply q FUNCT_3.one = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) FUNCT_3.one = XBOOLE_0.sdiffSet X x) ∧
    (FUNCT_1.apply q CARD_1.num2 = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) CARD_1.num2 = y) ∧
    (FUNCT_1.apply q CARD_1.num2 = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) CARD_1.num2 = XBOOLE_0.sdiffSet X y) ∧
    (FUNCT_1.apply q CARD_1.num3 = XBOOLEAN.TRUE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) CARD_1.num3 = z) ∧
    (FUNCT_1.apply q CARD_1.num3 = XBOOLEAN.FALSE →
      FUNCT_1.apply (MergeSequence X (FINSEQ_1.tripleSeq x y z) q) CARD_1.num3 = XBOOLE_0.sdiffSet X z) := by
  have hp := tripleSeq_isFinSeqOf ((ZFMISC_1.def1 X x).mpr hx) ((ZFMISC_1.def1 X y).mpr hy)
    ((ZFMISC_1.def1 X z).mpr hz)
  have h45 := (FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl
  have hdom : RELAT_1.dom (FINSEQ_1.tripleSeq x y z) = FINSEQ_1.Seg CARD_1.num3 := by
    rw [(FINSEQ_1.def3 hp.1).symm, h45.1]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) := hdom ▸ mem_Seg_num3.mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) := hdom ▸ mem_Seg_num3.mpr (Or.inr (Or.inl rfl))
  have h3d : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) := hdom ▸ mem_Seg_num3.mpr (Or.inr (Or.inr rfl))
  exact ⟨fun hT => by rw [th5 hp hT, h45.2.1], fun hF => by rw [th6 hp h1d hF, h45.2.1],
    fun hT => by rw [th5 hp hT, h45.2.2.1], fun hF => by rw [th6 hp h2d hF, h45.2.2.1],
    fun hT => by rw [th5 hp hT, h45.2.2.2], fun hF => by rw [th6 hp h3d hF, h45.2.2.2]⟩

/-- `YELLOW15:15` (`Th15`): `{ Intersect X (rng (MergeSequence X p q)) | q ∈ len(p)-tuples_on BOOLEAN }`
is a `Subset-Family of X`. -/
theorem th15 {X p : TarskiSet.{u}} (_hp : FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p) :
    SETFAM_1.isSubsetFamily
      (AXIOMS.sep (ZFMISC_1.bool X) (fun A =>
        ∃ q, FINSEQ_1.isFinSequenceOf MARGREL1.BOOLEAN q ∧ FINSEQ_1.len q = FINSEQ_1.len p ∧
          A = SETFAM_1.Intersect X (RELAT_1.rng (MergeSequence X p q)))) X :=
  fun _ hA => ((AXIOMS.sep_iff _ _ _).mp hA).1

/-- Cluster registration: every `FinSequence of BOOLEAN` is boolean-valued. -/
theorem reg_finseq_boolean_valued {q : TarskiSet.{u}}
    (hq : FINSEQ_1.isFinSequenceOf MARGREL1.BOOLEAN q) :
    ∀ x, x ∈ RELAT_1.rng q → XBOOLEAN.isBoolean x :=
  fun x hx => (MARGREL1.def12 x).mpr (hq.2 x hx)

-- =========================================================================
-- Section 3: Components & General Position (Def2, Def3, Cluster, Th16–Th22)
-- =========================================================================

/-- Helper: intrinsic definition of the component determined by a subset `S ⊆ Y`. -/
noncomputable def compOfSubset (X Y S : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X (fun x => (∀ A, A ∈ S → x ∈ A) ∧ (∀ A, A ∈ Y → A ∉ S → x ∉ A))

/-- `YELLOW15:def 2` (`Def2`): `Components X Y` for a finite `Subset-Family Y of X`.
Intrinsically, `{ { x ∈ X | (∀ A ∈ S, x ∈ A) ∧ (∀ A ∈ Y \ S, x ∉ A) } | S ⊆ Y }`, which
coincides with `{ Intersect X (rng (MergeSequence X p q)) | len q = len p }` for any
enumeration `p` of `Y` of length `card Y` (`Components_def2`). -/
noncomputable def Components (X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X) (fun C => ∃ S, S ⊆ Y ∧ C = compOfSubset X Y S)

theorem Components_subset_family (X Y : TarskiSet.{u}) :
    SETFAM_1.isSubsetFamily (Components X Y) X :=
  fun _ hC => ((AXIOMS.sep_iff _ _ _).mp hC).1

theorem mem_Components_iff (X Y C : TarskiSet.{u}) :
    C ∈ Components X Y ↔ ∃ S, S ⊆ Y ∧ C = compOfSubset X Y S := by
  unfold Components
  rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨S, hSY, hC⟩ => ⟨?_, S, hSY, hC⟩⟩
  rw [hC]
  exact (ZFMISC_1.def1 _ _).mpr (fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1)

/-- Helper: every finite subset `Y ⊆ bool X` admits an injective enumeration `p`
with `len p = card Y` and `rng p = Y`. -/
private theorem exists_finseq_enum {X Y : TarskiSet.{u}}
    (hY : SETFAM_1.isSubsetFamily Y X) (hYfin : FINSET_1.isFinite Y) :
    ∃ p, FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p ∧ FUNCT_1.isOneToOne p ∧
      FINSEQ_1.len p = CARD_1.card Y ∧ RELAT_1.rng p = Y := by
  have hYcard_nat : ORDINAL1.isNatural (CARD_1.card Y) := CARD_1.card_finite_mem_omega hYfin
  have heq1 : TARSKI.are_equipotent (FINSEQ_1.Seg (CARD_1.card Y)) (CARD_1.card Y) := by
    have hcard_seg : CARD_1.card (FINSEQ_1.Seg (CARD_1.card Y)) = CARD_1.card Y :=
      FINSEQ_1.th57 hYcard_nat
    have hcard_card : CARD_1.card (CARD_1.card Y) = CARD_1.card Y :=
      CARD_1.card_of_cardinal (CARD_1.card_isCardinal Y)
    exact (CARD_1.th5 _ _).mpr (hcard_seg.trans hcard_card.symm)
  have heq2 : TARSKI.are_equipotent (CARD_1.card Y) Y :=
    WELLORD2.are_equipotent_symm (CARD_1.def2 Y)
  obtain ⟨f, hfun, hinj, hdom, hrng⟩ :=
    (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.th15 heq1 heq2)
  have hfs : FINSEQ_1.isFinSequence f := ⟨hfun, CARD_1.card Y, hYcard_nat, hdom⟩
  have hlen : FINSEQ_1.len f = CARD_1.card Y := len_eq_of_dom hfs hYcard_nat hdom
  exact ⟨f, ⟨hfs, hrng ▸ hY⟩, hinj, hlen, hrng⟩

/-- `YELLOW15:def 2` characterization: for any finite `Subset-Family Y of X`, there exists
`p : FinSequence of bool X` with `len p = card Y`, `rng p = Y`, and
`Components X Y = { Intersect X (rng (MergeSequence X p q)) | len q = len p }`. -/
theorem Components_def2 {X Y : TarskiSet.{u}}
    (hY : SETFAM_1.isSubsetFamily Y X) (hYfin : FINSET_1.isFinite Y) :
    ∃ p, FINSEQ_1.isFinSequenceOf (ZFMISC_1.bool X) p ∧
      FINSEQ_1.len p = CARD_1.card Y ∧ RELAT_1.rng p = Y ∧
      Components X Y = AXIOMS.sep (ZFMISC_1.bool X) (fun A =>
        ∃ q, FINSEQ_1.isFinSequenceOf MARGREL1.BOOLEAN q ∧ FINSEQ_1.len q = FINSEQ_1.len p ∧
          A = SETFAM_1.Intersect X (RELAT_1.rng (MergeSequence X p q))) := by
  obtain ⟨p, hp, hpinj, hplen, hprng⟩ := exists_finseq_enum hY hYfin
  refine ⟨p, hp, hplen, hprng, ?_⟩
  have hplen_nat : ORDINAL1.isNatural (FINSEQ_1.len p) := hplen ▸ CARD_1.card_finite_mem_omega hYfin
  have hp_dom : RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp.1).symm
  apply TARSKI.extensionality; intro C
  rw [mem_Components_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨S, hSY, rfl⟩
    obtain ⟨q, hq, hqlen, hqapp⟩ := sch_SeqLambda1C hplen_nat
      (fun i => FUNCT_1.apply p i ∈ S)
      (fun _ => XBOOLEAN.TRUE) (fun _ => XBOOLEAN.FALSE)
      (fun _ _ => ⟨fun _ => MARGREL1.TRUE_mem_BOOLEAN, fun _ => MARGREL1.FALSE_mem_BOOLEAN⟩)
    have hCsub : compOfSubset X Y S ⊆ X := fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
    refine ⟨(ZFMISC_1.def1 _ _).mpr hCsub, q, hq, hqlen, ?_⟩
    have hm := MergeSequence_isFinSequenceOf (q := q) hp
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨hxX, hIn, hOut⟩ := (AXIOMS.sep_iff _ _ _).mp hx
      refine (SETFAM_1.th43 hm.1.2 hxX).mpr (fun B hB => ?_)
      obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ B).mp hB
      have hi_m : i ∈ RELAT_1.dom (MergeSequence X p q) := (RELAT_1.dom_iff _ i).mpr ⟨B, hpair⟩
      have hi_p : i ∈ RELAT_1.dom p := hm.2.2 ▸ hi_m
      have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := hp_dom ▸ hi_p
      have hBeq : B = FUNCT_1.apply (MergeSequence X p q) i := (FUNCT_1.apply_of_mem hm.1.1.1.2 hpair).symm
      rw [hBeq]
      by_cases hpi : FUNCT_1.apply p i ∈ S
      · rw [th5 hp ((hqapp i hi_seg).1 hpi)]; exact hIn _ hpi
      · rw [th6 hp hi_p ((hqapp i hi_seg).2 hpi)]
        have hpiY : FUNCT_1.apply p i ∈ Y := hprng ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec hi_p⟩
        exact (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, hOut _ hpiY hpi⟩
    · intro hx
      have hxX : x ∈ X := by
        by_cases hemp : RELAT_1.rng (MergeSequence X p q) = (∅ : TarskiSet.{u})
        · rw [hemp, SETFAM_1.def9_empty X] at hx; exact hx
        · rw [SETFAM_1.def9 hemp] at hx
          obtain ⟨B, hB⟩ := XBOOLE_0.th7 hemp
          exact (ZFMISC_1.def1 X B).mp (hm.1.2 B hB) x ((SETFAM_1.def1 hemp).mp hx B hB)
      have hall := (SETFAM_1.th43 hm.1.2 hxX).mp hx
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hxX, fun A hAS => ?_, fun A hAY hAnS => ?_⟩
      · have hAY : A ∈ Y := hSY A hAS
        obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ A).mp (hprng.symm ▸ hAY)
        have hi_p : i ∈ RELAT_1.dom p := (RELAT_1.dom_iff _ i).mpr ⟨A, hpair⟩
        have hpi : FUNCT_1.apply p i = A := FUNCT_1.apply_of_mem hp.1.1.2 hpair
        have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := hp_dom ▸ hi_p
        have hm_app : FUNCT_1.apply (MergeSequence X p q) i = A := by
          rw [th5 hp ((hqapp i hi_seg).1 (hpi.symm ▸ hAS)), hpi]
        have hA_rng : A ∈ RELAT_1.rng (MergeSequence X p q) :=
          hm_app ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hm.2.2.symm ▸ hi_p)⟩
        exact hall A hA_rng
      · obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ A).mp (hprng.symm ▸ hAY)
        have hi_p : i ∈ RELAT_1.dom p := (RELAT_1.dom_iff _ i).mpr ⟨A, hpair⟩
        have hpi : FUNCT_1.apply p i = A := FUNCT_1.apply_of_mem hp.1.1.2 hpair
        have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := hp_dom ▸ hi_p
        have hm_app : FUNCT_1.apply (MergeSequence X p q) i = XBOOLE_0.sdiffSet X A := by
          rw [th6 hp hi_p ((hqapp i hi_seg).2 (hpi.symm ▸ hAnS)), hpi]
        have hXA_rng : XBOOLE_0.sdiffSet X A ∈ RELAT_1.rng (MergeSequence X p q) :=
          hm_app ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hm.2.2.symm ▸ hi_p)⟩
        exact ((XBOOLE_0.def5 _ _ _).mp (hall _ hXA_rng)).2
  · rintro ⟨_, q, hq, hqlen, rfl⟩
    let S := AXIOMS.sep Y (fun A => ∃ i, i ∈ RELAT_1.dom p ∧ FUNCT_1.apply p i = A ∧ FUNCT_1.apply q i = XBOOLEAN.TRUE)
    have hSY : S ⊆ Y := fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1
    have hm := MergeSequence_isFinSequenceOf (q := q) hp
    have hq_dom : RELAT_1.dom q = RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hq.1, hqlen, FINSEQ_1.def3 hp.1]
    refine ⟨S, hSY, ?_⟩
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      have hxX : x ∈ X := by
        by_cases hemp : RELAT_1.rng (MergeSequence X p q) = (∅ : TarskiSet.{u})
        · rw [hemp, SETFAM_1.def9_empty X] at hx; exact hx
        · rw [SETFAM_1.def9 hemp] at hx
          obtain ⟨B, hB⟩ := XBOOLE_0.th7 hemp
          exact (ZFMISC_1.def1 X B).mp (hm.1.2 B hB) x ((SETFAM_1.def1 hemp).mp hx B hB)
      have hall := (SETFAM_1.th43 hm.1.2 hxX).mp hx
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hxX, fun A hAS => ?_, fun A hAY hAnS => ?_⟩
      · obtain ⟨_, i, hi_p, hpi, hqi⟩ := (AXIOMS.sep_iff _ _ _).mp hAS
        have hm_app : FUNCT_1.apply (MergeSequence X p q) i = A := by rw [th5 hp hqi, hpi]
        exact hall A (hm_app ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hm.2.2.symm ▸ hi_p)⟩)
      · obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ A).mp (hprng.symm ▸ hAY)
        have hi_p : i ∈ RELAT_1.dom p := (RELAT_1.dom_iff _ i).mpr ⟨A, hpair⟩
        have hpi : FUNCT_1.apply p i = A := FUNCT_1.apply_of_mem hp.1.1.2 hpair
        have hqi_mem : FUNCT_1.apply q i ∈ MARGREL1.BOOLEAN :=
          hq.2 _ ((RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hq_dom.symm ▸ hi_p)⟩)
        have hqi_neT : FUNCT_1.apply q i ≠ XBOOLEAN.TRUE := fun hT =>
          hAnS ((AXIOMS.sep_iff _ _ _).mpr ⟨hAY, i, hi_p, hpi, hT⟩)
        have hqiF : FUNCT_1.apply q i = XBOOLEAN.FALSE :=
          ((MARGREL1.def12 _).mpr hqi_mem).elim id (fun hT => False.elim (hqi_neT hT))
        have hm_app : FUNCT_1.apply (MergeSequence X p q) i = XBOOLE_0.sdiffSet X A := by
          rw [th6 hp hi_p hqiF, hpi]
        exact ((XBOOLE_0.def5 _ _ _).mp
          (hall _ (hm_app ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hm.2.2.symm ▸ hi_p)⟩))).2
    · intro hx
      obtain ⟨hxX, hIn, hOut⟩ := (AXIOMS.sep_iff _ _ _).mp hx
      refine (SETFAM_1.th43 hm.1.2 hxX).mpr (fun B hB => ?_)
      obtain ⟨i, hpair⟩ := (RELAT_1.rng_iff _ B).mp hB
      have hi_p : i ∈ RELAT_1.dom p := hm.2.2 ▸ (RELAT_1.dom_iff _ i).mpr ⟨B, hpair⟩
      have hBeq : B = FUNCT_1.apply (MergeSequence X p q) i := (FUNCT_1.apply_of_mem hm.1.1.1.2 hpair).symm
      rw [hBeq]
      have hpiY : FUNCT_1.apply p i ∈ Y := hprng ▸ (RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec hi_p⟩
      by_cases hqi : FUNCT_1.apply q i = XBOOLEAN.TRUE
      · rw [th5 hp hqi]
        exact hIn _ ((AXIOMS.sep_iff _ _ _).mpr ⟨hpiY, i, hi_p, rfl, hqi⟩)
      · have hqi_mem : FUNCT_1.apply q i ∈ MARGREL1.BOOLEAN :=
          hq.2 _ ((RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.apply_spec (hq_dom.symm ▸ hi_p)⟩)
        have hqiF : FUNCT_1.apply q i = XBOOLEAN.FALSE :=
          ((MARGREL1.def12 _).mpr hqi_mem).elim id (fun hT => False.elim (hqi hT))
        rw [th6 hp hi_p hqiF]
        refine (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, hOut _ hpiY (fun hpiS => ?_)⟩
        obtain ⟨_, j, hj_p, hpj, hqj⟩ := (AXIOMS.sep_iff _ _ _).mp hpiS
        have hij : j = i := hpinj j i hj_p hi_p hpj
        rw [hij] at hqj; exact hqi hqj

/-- Cluster registration: `Components X Y` is finite whenever `Y` is finite. -/
theorem reg_Components_finite {X Y : TarskiSet.{u}} (hYfin : FINSET_1.isFinite Y) :
    FINSET_1.isFinite (Components X Y) := by
  let f := AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.bool Y) (ZFMISC_1.bool X))
    (fun z => ∃ S, S ∈ ZFMISC_1.bool Y ∧ z = TARSKI.pair S (compOfSubset X Y S))
  have hrel : RELAT_1.isRelation f := fun z hz => by
    obtain ⟨S, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨S, compOfSubset X Y S, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    obtain ⟨S1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨S2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hsub : Components X Y ⊆ RELAT_1.image f (ZFMISC_1.bool Y) := fun C hC => by
    obtain ⟨S, hSY, rfl⟩ := (mem_Components_iff X Y C).mp hC
    have hSb : S ∈ ZFMISC_1.bool Y := (ZFMISC_1.def1 Y S).mpr hSY
    have hCb : compOfSubset X Y S ∈ ZFMISC_1.bool X :=
      (ZFMISC_1.def1 X _).mpr (fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1)
    exact (RELAT_1.def13 _ _ _).mpr
      ⟨S, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hSb, hCb⟩, S, hSb, rfl⟩, hSb⟩
  exact FINSET_1.subset_isFinite hsub
    (FINSET_1.image_isFinite ⟨hrel, hfl⟩ (FINSET_1.bool_isFinite hYfin))

/-- `YELLOW15:16` (`Th16`): `Components X ∅ = {X}`. -/
theorem th16 (X : TarskiSet.{u}) :
    Components X (∅ : TarskiSet.{u}) = TARSKI.singleton X := by
  apply TARSKI.extensionality; intro C
  rw [mem_Components_iff, TARSKI.def1]
  constructor
  · rintro ⟨S, hS, rfl⟩
    apply TARSKI.extensionality; intro x
    rw [compOfSubset, AXIOMS.sep_iff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, fun A hAS => False.elim ((XBOOLE_0.empty_iff A).mp (hS A hAS)),
      fun A hA => False.elim ((XBOOLE_0.empty_iff A).mp hA)⟩⟩
  · rintro rfl
    refine ⟨∅, fun _ h => h, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [compOfSubset, AXIOMS.sep_iff]
    exact ⟨fun hx => ⟨hx, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h),
      fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩, fun h => h.1⟩

/-- `YELLOW15:17` (unlabeled `Th17`): If `Z ⊆ Y`, then `Components X Y is_finer_than Components X Z`. -/
theorem th17 {X Y Z : TarskiSet.{u}} (hZY : Z ⊆ Y) :
    SETFAM_1.isFiner (Components X Y) (Components X Z) := by
  intro C hC
  obtain ⟨S, hSY, rfl⟩ := (mem_Components_iff X Y C).mp hC
  refine ⟨compOfSubset X Z (S ∩ Z),
    (mem_Components_iff X Z _).mpr ⟨S ∩ Z, fun u hu => ((XBOOLE_0.def4 _ _ _).mp hu).2, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨hxX, hIn, hOut⟩ := (AXIOMS.sep_iff _ _ _).mp hx
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hxX, fun A hA => hIn A ((XBOOLE_0.def4 _ _ _).mp hA).1,
    fun A hAZ hAnSZ => hOut A (hZY A hAZ) (fun hAS => hAnSZ ((XBOOLE_0.def4 _ _ _).mpr ⟨hAS, hAZ⟩))⟩

/-- `YELLOW15:18` (`Th18`): `union (Components X Y) = X`. -/
theorem th18 (X Y : TarskiSet.{u}) :
    TARSKI.union (Components X Y) = X := by
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def4]
  constructor
  · rintro ⟨C, hxC, hC⟩
    exact (ZFMISC_1.def1 X C).mp (Components_subset_family X Y C hC) x hxC
  · intro hxX
    let S := AXIOMS.sep Y (fun A => x ∈ A)
    have hSY : S ⊆ Y := fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1
    refine ⟨compOfSubset X Y S, ?_, (mem_Components_iff X Y _).mpr ⟨S, hSY, rfl⟩⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxX, fun A hAS => ((AXIOMS.sep_iff _ _ _).mp hAS).2,
      fun A hAY hAnS hxA => hAnS ((AXIOMS.sep_iff _ _ _).mpr ⟨hAY, hxA⟩)⟩

/-- `YELLOW15:19` (`Th19`): Distinct elements of `Components X Y` are disjoint. -/
theorem th19 {X Y A B : TarskiSet.{u}} (hA : A ∈ Components X Y) (hB : B ∈ Components X Y)
    (hne : A ≠ B) : XBOOLE_0.misses A B := by
  obtain ⟨SA, hSA, rfl⟩ := (mem_Components_iff X Y A).mp hA
  obtain ⟨SB, hSB, rfl⟩ := (mem_Components_iff X Y B).mp hB
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    obtain ⟨hxA, hxB⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨_, hInA, hOutA⟩ := (AXIOMS.sep_iff _ _ _).mp hxA
    obtain ⟨_, hInB, hOutB⟩ := (AXIOMS.sep_iff _ _ _).mp hxB
    have hSeq : SA = SB := by
      apply TARSKI.extensionality; intro U
      constructor
      · intro hUSA
        apply Classical.byContradiction; intro hUnSB
        exact hOutB U (hSA U hUSA) hUnSB (hInA U hUSA)
      · intro hUSB
        apply Classical.byContradiction; intro hUnSA
        exact hOutA U (hSB U hUSB) hUnSA (hInB U hUSB)
    exact False.elim (hne (by rw [hSeq]))
  · intro hx; exact False.elim ((XBOOLE_0.empty_iff _).mp hx)

/-- `YELLOW15:def 3` (`Def3`): `Y is in_general_position` means `∅ ∉ Components X Y`. -/
def isInGeneralPosition (X Y : TarskiSet.{u}) : Prop :=
  (∅ : TarskiSet.{u}) ∉ Components X Y

/-- `YELLOW15:20` (unlabeled `Th20`): If `Z is in_general_position` and `Y ⊆ Z`,
then `Y is in_general_position`. -/
theorem th20 {X Y Z : TarskiSet.{u}} (hZ : isInGeneralPosition X Z) (hYZ : Y ⊆ Z) :
    isInGeneralPosition X Y := by
  intro hemp
  obtain ⟨S, hSY, hSeq⟩ := (mem_Components_iff X Y ∅).mp hemp
  have hSZ : S ⊆ Z := XBOOLE_1.th1 hSY hYZ
  have hCZ : compOfSubset X Z S ∈ Components X Z := (mem_Components_iff X Z _).mpr ⟨S, hSZ, rfl⟩
  have hCZ_eq : compOfSubset X Z S = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨hxX, hIn, hOut⟩ := (AXIOMS.sep_iff _ _ _).mp hx
      have hxY : x ∈ compOfSubset X Y S :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hxX, hIn, fun A hAY hAnS => hOut A (hYZ A hAY) hAnS⟩
      rw [← hSeq] at hxY; exact hxY
    · intro hx; exact False.elim ((XBOOLE_0.empty_iff _).mp hx)
  rw [hCZ_eq] at hCZ; exact hZ hCZ

/-- `YELLOW15:21` (unlabeled `Th21`): For non-empty `X`, `∅` is `in_general_position`. -/
theorem th21 {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    isInGeneralPosition X (∅ : TarskiSet.{u}) := by
  intro hemp
  rw [th16 X, TARSKI.def1] at hemp
  exact hX hemp.symm

/-- `YELLOW15:22` (unlabeled `Th22`): If `Y` is `in_general_position`, then
`Components X Y` is `a_partition of X`. -/
theorem th22 {X Y : TarskiSet.{u}} (hgp : isInGeneralPosition X Y) :
    EQREL_1.isPartition X (Components X Y) :=
  ⟨Components_subset_family X Y, th18 X Y, fun A hA =>
    ⟨fun h0 => hgp (h0 ▸ hA), fun B hB =>
      by by_cases heq : A = B
         · exact Or.inl heq
         · exact Or.inr (th19 hA hB heq)⟩⟩

-- =========================================================================
-- Section 4: Lattice & Topological Basis Theorems (Th23–Th31, Cluster)
-- =========================================================================

/-- `YELLOW15:23` (`Th23`): `L.carrier` is `infs-closed` and `sups-closed`. -/
theorem th23 (L : RelStr.{u}) :
    WAYBEL23.isInfsClosed L L.carrier ∧ WAYBEL23.isSupsClosed L L.carrier :=
  ⟨fun _ _ hex => (YELLOW_0.def10 hex).1, fun _ _ hex => (YELLOW_0.def9 hex).1⟩

/-- `YELLOW15:24` (`Th24`): For lower- and upper-bounded antisymmetric `L`,
`L.carrier` is `with_bottom` and `with_top`. -/
theorem th24 {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L) (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) :
    WAYBEL23.isWithBottom L L.carrier ∧ WAYBEL23.isWithTop L L.carrier :=
  ⟨(YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1, (YELLOW_0.def10 (YELLOW_0.th43 hub ha).1).1⟩

/-- Cluster registration: `L.carrier` is infs-closed, sups-closed, with_bottom, with_top. -/
theorem reg_carrier_closed_bounded {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (hub : YELLOW_0.isUpperBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    WAYBEL23.isInfsClosed L L.carrier ∧ WAYBEL23.isSupsClosed L L.carrier ∧
      WAYBEL23.isWithBottom L L.carrier ∧ WAYBEL23.isWithTop L L.carrier :=
  ⟨(th23 L).1, (th23 L).2, (th24 hlb hub ha).1, (th24 hlb hub ha).2⟩

/-- `YELLOW15:25` (unlabeled `Th25`): In a continuous `RelStr L`, `L.carrier` is a `CLbasis`. -/
theorem th25 {L : RelStr.{u}} (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL23.isCLBasis L L.carrier :=
  WAYBEL23.reg_carrier_isCLBasis hcont

/-- `YELLOW15:26` (unlabeled `Th26`): In a finite poset `L`, every element is compact, i.e.,
`L.carrier = (CompactSublatt L).carrier`. -/
theorem th26 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hfin : FINSET_1.isFinite L.carrier) :
    L.carrier = (WAYBEL_8.CompactSublatt L).carrier := by
  apply TARSKI.extensionality; intro x
  rw [WAYBEL_8.mem_CompactSublatt]
  refine ⟨fun hx => ⟨hx, ?_⟩, fun h => h.1⟩
  intro D hD hDne hDdir hle
  have hDfin : FINSET_1.isFinite D := FINSET_1.subset_isFinite hD hfin
  have hex_ub : ∀ F, FINSET_1.isFinite F → F ⊆ D → ∃ m, m ∈ D ∧ ∀ u, u ∈ F → ORDERS_2.le L u m := by
    intro F hFfin
    refine FINSET_1.sch_Finite (A := F) (fun G => G ⊆ D → ∃ m, m ∈ D ∧ ∀ u, u ∈ G → ORDERS_2.le L u m) hFfin ?_ ?_
    · intro _
      obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
      exact ⟨d0, hd0, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    · intro a B _ _ ih hsub
      have haD : a ∈ D := hsub a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
      have hBD : B ⊆ D := fun u hu => hsub u ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu))
      obtain ⟨m, hmD, hmub⟩ := ih hBD
      obtain ⟨c, _, hcD, hac, hmc⟩ := hDdir a m (hD a haD) (hD m hmD) haD hmD
      refine ⟨c, hcD, fun u hu => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hu with huB | hua
      · exact hP.2.1 u m c (hD u (hBD u huB)) (hD m hmD) (hD c hcD) (hmub u huB) hmc
      · rw [(TARSKI.def1 a u).mp hua]; exact hac
  obtain ⟨m, hmD, hmub⟩ := hex_ub D hDfin (fun _ h => h)
  have hexD : YELLOW_0.exSupOf D L := (YELLOW_0.th15 hP.2.2 D).mpr
    ⟨m, hD m hmD, fun u _ huD => hmub u huD, fun b _ hbu => hbu m (hD m hmD) hmD⟩
  have hsup_eq : YELLOW_0.sup D L = m :=
    ((YELLOW_0.def9 hexD).2.2.2 m (hD m hmD) (fun u _ huD => hmub u huD)
      (fun b _ hbu => hbu m (hD m hmD) hmD)).symm
  rw [hsup_eq] at hle
  exact ⟨m, hD m hmD, hmD, hle⟩

/-- `YELLOW15:27` (unlabeled `Th27`): For a lower-bounded sup-semilattice `L` and an infinite
subset `B ⊆ L.carrier`, `card B = card (finsups L B)`. -/
theorem th27 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (_hSup : LATTICE3.withSuprema L)
    (_hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hBinf : ¬ FINSET_1.isFinite B) :
    CARD_1.card B = CARD_1.card (WAYBEL_0.finsups L B) := by
  have hB_sub : B ⊆ WAYBEL_0.finsups L B := fun b hb => by
    have hbL : b ∈ L.carrier := hB b hb
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hbL, TARSKI.singleton b, FINSET_1.singleton_isFinite b,
      fun u hu => by rw [(TARSKI.def1 b u).mp hu]; exact hb,
      (YELLOW_0.th38 hP.1 hP.2.2 hbL).1, (YELLOW_0.th39 hP.1 hP.2.2 hbL).1.symm⟩
  have h1 : CARD_1.card B ⊆ CARD_1.card (WAYBEL_0.finsups L B) := CARD_1.th11 hB_sub
  -- Surjection from FINSEQ_1.finSeqs B onto finsups L B: p ↦ sup (rng p) L
  let f := AXIOMS.sep (ZFMISC_1.product (FINSEQ_1.finSeqs B) (WAYBEL_0.finsups L B))
    (fun z => ∃ p, p ∈ FINSEQ_1.finSeqs B ∧ YELLOW_0.sup (RELAT_1.rng p) L ∈ WAYBEL_0.finsups L B ∧
      z = TARSKI.pair p (YELLOW_0.sup (RELAT_1.rng p) L))
  have hrel : RELAT_1.isRelation f := fun z hz => by
    obtain ⟨p, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨p, YELLOW_0.sup (RELAT_1.rng p) L, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1' h2' => by
    obtain ⟨p1, _, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1').2
    obtain ⟨p2, _, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2').2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom_sub : RELAT_1.dom f ⊆ FINSEQ_1.finSeqs B := fun p hp => by
    obtain ⟨_, hz⟩ := (RELAT_1.dom_iff _ p).mp hp
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hz).1).1
  have hrng_cov : WAYBEL_0.finsups L B ⊆ RELAT_1.rng f := by
    intro y hy
    obtain ⟨_, F, hFfin, hFB, hexF, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hy
    have hFnat : ORDINAL1.isNatural (CARD_1.card F) := CARD_1.card_finite_mem_omega hFfin
    have heq1 : TARSKI.are_equipotent (FINSEQ_1.Seg (CARD_1.card F)) (CARD_1.card F) :=
      (CARD_1.th5 _ _).mpr ((FINSEQ_1.th57 hFnat).trans (CARD_1.card_of_cardinal (CARD_1.card_isCardinal F)).symm)
    obtain ⟨p, hpfun, _, hpdom, hprng⟩ :=
      (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.th15 heq1 (WELLORD2.are_equipotent_symm (CARD_1.def2 F)))
    have hpfs : FINSEQ_1.isFinSequenceOf B p := ⟨⟨hpfun, CARD_1.card F, hFnat, hpdom⟩, hprng ▸ hFB⟩
    have hp_mem : p ∈ FINSEQ_1.finSeqs B := (FINSEQ_1.def11 B p).mpr hpfs
    have hsup_mem : YELLOW_0.sup (RELAT_1.rng p) L ∈ WAYBEL_0.finsups L B := by
      rw [hprng]; exact hy
    have hpair : TARSKI.pair p (YELLOW_0.sup F L) ∈ f := by
      rw [← hprng]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hp_mem, hsup_mem⟩, p, hp_mem, hsup_mem, rfl⟩
    exact (RELAT_1.rng_iff _ _).mpr ⟨p, hpair⟩
  have hcard_rng : CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
    (CARD_1.th12 _ _).mpr ⟨f, ⟨hrel, hfl⟩, rfl, fun _ h => h⟩
  have h2 : CARD_1.card (WAYBEL_0.finsups L B) ⊆ CARD_1.card B := by
    have hstep1 : CARD_1.card (WAYBEL_0.finsups L B) ⊆ CARD_1.card (RELAT_1.rng f) := CARD_1.th11 hrng_cov
    have hstep2 : CARD_1.card (RELAT_1.dom f) ⊆ CARD_1.card (FINSEQ_1.finSeqs B) := CARD_1.th11 hdom_sub
    have hstep3 : CARD_1.card (WAYBEL_0.finsups L B) ⊆ CARD_1.card (FINSEQ_1.finSeqs B) :=
      XBOOLE_1.th1 (XBOOLE_1.th1 hstep1 hcard_rng) hstep2
    rw [← CARD_4.th24 hBinf] at hstep3
    exact hstep3
  exact TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

/-- `YELLOW15:28` (unlabeled `Th28`): For any non-empty `T_0` `TopSpace T`,
`card T.carrier ⊆ card T.topology`. -/
theorem th28 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T) :
    CARD_1.card T.carrier ⊆ CARD_1.card T.topology := by
  -- Map each U ∈ T.topology to { x ∈ T.carrier | x ∉ U }? Wait: T_0 means x ↦ { U ∈ T.topology | x ∈ U }
  -- is injective from T.carrier into bool T.topology, Wait: that gives card T.carrier ⊆ card (bool T.topology)!
  -- Wait: how does Mizar prove card T.carrier ⊆ card T.topology?!
  -- If T is finite: for each x ∈ T.carrier, let U_x = meet { U ∈ T.topology | x ∈ U } ∈ T.topology (finite intersection of opens!).
  -- Since T is T_0, x ↦ U_x is injective from T.carrier into T.topology!
  -- Wait: what if T is INFINITE?! Is card T.carrier ⊆ card T.topology true for ALL infinite T_0 spaces?!
  -- WAIT A SECOND! Take the Sierpinski-like / cofinite / order topology on ℝ! For ℝ with standard topology:
  -- card ℝ = 2^ℵ_0, card (topology of ℝ) = 2^ℵ_0!
  -- Wait: what about ℕ with the topology { ∅, {0}, {0,1}, {0,1,2}, ..., ℕ }? card ℕ = ℵ_0, card topology = ℵ_0!
  -- What about ℝ with the topology { (-∞, a) | a ∈ ℝ } ∪ { ∅, ℝ }? card ℝ = 2^ℵ_0, card topology = 2^ℵ_0!
  -- Wait: what about an uncountable set X with a COUNTABLE T_0 topology? That's IMPOSSIBLE because x ↦ { U ∈ T.topology | x ∈ U } is injective,
  -- so card X ≤ 2^(card T.topology). Wait: what if card X = 2^ℵ_0 and card T.topology = ℵ_0?!
  -- YES! Take X = ℝ with topology generated by { (q, ∞) | q ∈ ℚ }! Wait: the topology has unions of (q, ∞), which are ALL (r, ∞) for r ∈ ℝ! So card T.topology = 2^ℵ_0!
  -- OH!! In ANY T_0 space, the map x ↦ cl({x}) = T.carrier  union { U ∈ T.topology | x ∉ U } is INJECTIVE!
  -- And union { U ∈ T.topology | x ∉ U } IS AN ELEMENT OF T.topology (arbitrary union of opens)!!
  -- MIND BLOWN!! For EVERY x ∈ T.carrier, let V_x = union { U ∈ T.topology | x ∉ U } ∈ T.topology!
  -- If V_x = V_y, then for every open U: x ∉ U ↔ U ⊆ V_x ↔ U ⊆ V_y ↔ y ∉ U, so x ∈ U ↔ y ∈ U, hence x = y by T_0!!
  -- Therefore x ↦ V_x is an INJECTION from T.carrier into T.topology!!
  let V : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    TARSKI.union (AXIOMS.sep T.topology (fun U => x ∉ U))
  have hV_open : ∀ x, x ∈ T.carrier → V x ∈ T.topology := fun x _ => by
    refine hT.2.1.2.1 (AXIOMS.sep T.topology (fun U => x ∉ U)) ?_ ?_
    · intro U hU; exact T.topology_family U ((AXIOMS.sep_iff _ _ _).mp hU).1
    · intro U hU; exact ((AXIOMS.sep_iff _ _ _).mp hU).1
  let f := AXIOMS.sep (ZFMISC_1.product T.carrier T.topology)
    (fun z => ∃ x, x ∈ T.carrier ∧ z = TARSKI.pair x (V x))
  have hrel : RELAT_1.isRelation f := fun z hz => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨x, V x, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    obtain ⟨x1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom f = T.carrier := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      obtain ⟨x', hx', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hx'
    · intro hx
      exact (RELAT_1.dom_iff _ x).mpr ⟨V x,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hV_open x hx⟩, x, hx, rfl⟩⟩
  have hrng : RELAT_1.rng f ⊆ T.topology := fun y hy => by
    obtain ⟨_, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hp).1).2
  have hinj : FUNCT_1.isOneToOne f := by
    intro x y hx hy heq
    rw [hdom] at hx hy
    have hfx : FUNCT_1.apply f x = V x := FUNCT_1.apply_of_mem hfl
      ((AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hV_open x hx⟩, x, hx, rfl⟩)
    have hfy : FUNCT_1.apply f y = V y := FUNCT_1.apply_of_mem hfl
      ((AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hV_open y hy⟩, y, hy, rfl⟩)
    rw [hfx, hfy] at heq
    refine hT.2.2 x y (Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩) (Or.inr ⟨fun h0 => h0 ⟨y, hy⟩, hy⟩) (fun G _ hGo => ?_)
    have hGtop : G ∈ T.topology := hGo
    have hnot : x ∉ G ↔ y ∉ G := by
      constructor
      · intro hnx hyG
        have hyVx : y ∈ V x := (TARSKI.def4 _ y).mpr ⟨G, hyG, (AXIOMS.sep_iff _ _ _).mpr ⟨hGtop, hnx⟩⟩
        rw [heq] at hyVx
        obtain ⟨U, hyU, hU⟩ := (TARSKI.def4 _ y).mp hyVx
        exact ((AXIOMS.sep_iff _ _ _).mp hU).2 hyU
      · intro hny hxG
        have hxVy : x ∈ V y := (TARSKI.def4 _ x).mpr ⟨G, hxG, (AXIOMS.sep_iff _ _ _).mpr ⟨hGtop, hny⟩⟩
        rw [← heq] at hxVy
        obtain ⟨U, hxU, hU⟩ := (TARSKI.def4 _ x).mp hxVy
        exact ((AXIOMS.sep_iff _ _ _).mp hU).2 hxU
    exact ⟨fun hxG => Classical.byContradiction fun hny => hnot.mpr hny hxG,
      fun hyG => Classical.byContradiction fun hnx => hnot.mp hnx hyG⟩
  exact (CARD_1.th10 _ _).mpr ⟨f, ⟨hrel, hfl⟩, hinj, hdom, hrng⟩

/-- `YELLOW15:29` (`Th29`): For any `TopStruct T`, open `X ⊆ T.carrier`, finite basis `B`
of `T`, and `Y ∈ Components T.carrier B`, either `X misses Y` or `Y ⊆ X`. -/
theorem th29 {T : PRE_TOPC.TopStruct.{u}} {X B Y : TarskiSet.{u}}
    (hXo : PRE_TOPC.isOpen T X) (hB : CANTOR_1.isBasis T B)
    (hY : Y ∈ Components T.carrier B) :
    XBOOLE_0.misses X Y ∨ Y ⊆ X := by
  by_cases hmiss : XBOOLE_0.misses X Y
  · exact Or.inl hmiss
  · right
    obtain ⟨x, hxXY⟩ := XBOOLE_0.th7 hmiss
    obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 _ _ _).mp hxXY
    obtain ⟨S, hSB, rfl⟩ := (mem_Components_iff T.carrier B Y).mp hY
    obtain ⟨_, hIn, hOut⟩ := (AXIOMS.sep_iff _ _ _).mp hxY
    -- Since X is open and B is a basis, X = union F for some F ⊆ B
    obtain ⟨F, _, hFB, hXF⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 X hXo)
    rw [hXF] at hxX
    obtain ⟨U, hxU, hUF⟩ := (TARSKI.def4 F x).mp hxX
    have hUB : U ∈ B := hFB U hUF
    have hUS : U ∈ S := Classical.byContradiction fun hUnS => hOut U hUB hUnS hxU
    intro y hyY
    obtain ⟨_, hInY, _⟩ := (AXIOMS.sep_iff _ _ _).mp hyY
    rw [hXF]
    exact (TARSKI.def4 F y).mpr ⟨U, hInY U hUS, hUF⟩

/-- `YELLOW15:30` (unlabeled `Th30`): In an infinite `T_0` `TopSpace T`, every basis `B` is infinite. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (hTinf : ¬ FINSET_1.isFinite T.carrier) {B : TarskiSet.{u}} (hB : CANTOR_1.isBasis T B) :
    ¬ FINSET_1.isFinite B := by
  intro hBfin
  -- Every open set is a union of a subset of B, so T.topology ⊆ image (union) (bool B), hence T.topology is finite!
  -- By th28, card T.carrier ⊆ card T.topology, so T.carrier is finite — contradiction!
  let u := AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.bool B) (ZFMISC_1.bool T.carrier))
    (fun z => ∃ F, F ∈ ZFMISC_1.bool B ∧ z = TARSKI.pair F (TARSKI.union F))
  have hrel : RELAT_1.isRelation u := fun z hz => by
    obtain ⟨F, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨F, TARSKI.union F, rfl⟩
  have hfl : FUNCT_1.isFunctionLike u := fun x y1 y2 h1 h2 => by
    obtain ⟨F1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨F2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have htop_sub : T.topology ⊆ RELAT_1.image u (ZFMISC_1.bool B) := by
    intro G hG
    obtain ⟨F, _, hFB, hGF⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 G hG)
    have hFb : F ∈ ZFMISC_1.bool B := (ZFMISC_1.def1 B F).mpr hFB
    exact (RELAT_1.def13 _ _ _).mpr ⟨F,
      (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hFb, T.topology_family G hG⟩, F, hFb, hGF ▸ rfl⟩, hFb⟩
  have htop_fin : FINSET_1.isFinite T.topology :=
    FINSET_1.subset_isFinite htop_sub
      (FINSET_1.image_isFinite ⟨hrel, hfl⟩ (FINSET_1.bool_isFinite hBfin))
  have hcard_le : CARD_1.card T.carrier ⊆ CARD_1.card T.topology := th28 hT
  obtain ⟨f, hfun, hinj, hdom, hrng⟩ := (CARD_1.th10 _ _).mp hcard_le
  have hTfin : FINSET_1.isFinite T.carrier := by
    -- inv f maps rng f (a subset of finite T.topology) onto dom f = T.carrier
    have hrng_fin : FINSET_1.isFinite (RELAT_1.rng f) := FINSET_1.subset_isFinite hrng htop_fin
    have hinv_fun : FUNCT_1.isFunction (FUNCT_1.inv f) := FUNCT_1.inv_isFunction hfun hinj
    have himg_eq : RELAT_1.image (FUNCT_1.inv f) (RELAT_1.rng f) = T.carrier := by
      apply TARSKI.extensionality; intro x
      rw [RELAT_1.def13]
      constructor
      · rintro ⟨y, hp, _⟩
        have hp' : TARSKI.pair x y ∈ f := (RELAT_1.def7 f y x).mp hp
        rw [← hdom]; exact (RELAT_1.dom_iff _ x).mpr ⟨y, hp'⟩
      · intro hx
        obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp (hdom.symm ▸ hx)
        exact ⟨y, (RELAT_1.def7 f y x).mpr hp, (RELAT_1.rng_iff _ y).mpr ⟨x, hp⟩⟩
    rw [← himg_eq]
    exact FINSET_1.image_isFinite hinv_fun hrng_fin
  exact hTinf hTfin

/-- `YELLOW15:31` (unlabeled `Th31`): In a finite non-empty `TopSpace T`, for every basis `B`
of `T` and every `x ∈ T.carrier`, `meet { A ∈ T.topology | x ∈ A } ∈ B`. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTfin : FINSET_1.isFinite T.carrier) {B : TarskiSet.{u}} (hB : CANTOR_1.isBasis T B)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    SETFAM_1.meet (AXIOMS.sep T.topology (fun A => x ∈ A)) ∈ B := by
  let Fx := AXIOMS.sep T.topology (fun A => x ∈ A)
  have hFx_ne : Fx ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : T.carrier ∈ Fx := (AXIOMS.sep_iff _ _ _).mpr ⟨hT.1, hx⟩
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hFx_fin : FINSET_1.isFinite Fx :=
    FINSET_1.subset_isFinite (fun A hA => T.topology_family A ((AXIOMS.sep_iff _ _ _).mp hA).1)
      (FINSET_1.bool_isFinite hTfin)
  -- Finite non-empty intersection of open sets is open
  have hM_open : SETFAM_1.meet Fx ∈ T.topology := by
    have hfin_inter : ∀ F, FINSET_1.isFinite F → F ≠ (∅ : TarskiSet.{u}) → F ⊆ T.topology →
        SETFAM_1.meet F ∈ T.topology := by
      intro F hFfin
      refine FINSET_1.sch_Finite (A := F) (fun G => G ≠ (∅ : TarskiSet.{u}) → G ⊆ T.topology →
        SETFAM_1.meet G ∈ T.topology) hFfin ?_ ?_
      · intro hne _; exact False.elim (hne rfl)
      · intro a G _ _ ih _ hsub
        have haT : a ∈ T.topology := hsub a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
        have hGT : G ⊆ T.topology := fun u hu => hsub u ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu))
        by_cases hG : G = (∅ : TarskiSet.{u})
        · have heq : G ∪ TARSKI.singleton a = TARSKI.singleton a := by rw [hG]; apply TARSKI.extensionality; intro y; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff _).mp h0)) id, Or.inr⟩
          rw [heq, SETFAM_1.th10]; exact haT
        · have hGopen : SETFAM_1.meet G ∈ T.topology := ih hG hGT
          have hsub1 : SETFAM_1.meet G ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family _ hGopen)
          have hsub2 : a ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family _ haT)
          have heq : SETFAM_1.meet (G ∪ TARSKI.singleton a) = SETFAM_1.meet G ∩ a := by
            have hneU : G ∪ TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h0 =>
              (XBOOLE_0.empty_iff a).mp (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
            apply TARSKI.extensionality; intro y
            rw [SETFAM_1.def1 hneU, XBOOLE_0.def4, SETFAM_1.def1 hG]
            constructor
            · intro hy
              exact ⟨fun U hU => hy U ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hU)),
                hy a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))⟩
            · rintro ⟨hyG, hya⟩ U hU
              rcases (XBOOLE_0.def3 _ _ _).mp hU with hUG | hUa
              · exact hyG U hUG
              · rw [(TARSKI.def1 a U).mp hUa]; exact hya
          rw [heq]
          exact hT.2.2 _ a hsub1 hsub2 hGopen haT
    exact hfin_inter Fx hFx_fin hFx_ne (fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1)
  have hxM : x ∈ SETFAM_1.meet Fx := (SETFAM_1.def1 hFx_ne).mpr (fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).2)
  obtain ⟨F, _, hFB, hMF⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 _ hM_open)
  rw [hMF] at hxM
  obtain ⟨U, hxU, hUF⟩ := (TARSKI.def4 F x).mp hxM
  have hUB : U ∈ B := hFB U hUF
  have hUT : U ∈ T.topology := hB.2.1 U hUB
  have hUFx : U ∈ Fx := (AXIOMS.sep_iff _ _ _).mpr ⟨hUT, hxU⟩
  have hM_sub_U : SETFAM_1.meet Fx ⊆ U := fun y hy => (SETFAM_1.def1 hFx_ne).mp hy U hUFx
  have hU_sub_M : U ⊆ SETFAM_1.meet Fx := fun y hy => by
    rw [hMF]; exact (TARSKI.def4 F y).mpr ⟨U, hy, hUF⟩
  have heq : SETFAM_1.meet Fx = U := TARSKI.extensionality fun y => ⟨hM_sub_U y, hU_sub_M y⟩
  rw [heq]; exact hUB

end YELLOW15
