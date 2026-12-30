module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FUNCT_6
public import MizarCCL.FINSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQ_5
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.GRAPH_2
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.TREES_9
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.MSAFREE2
public import MizarCCL.MSATERM
public import MizarCCL.EXTENS_1

/-!
# MSSCYC_1: The Correspondence Between Monotonic Many Sorted Signatures and Well-Founded Graphs. Part I

Faithful translation of Mizar MML article `MSSCYC_1` (`vendor/mml/msscyc_1.miz`,
Czesław Byliński and Piotr Rudnicki, 1996) into standalone Lean 4 `TarskiSet`.
-/

@[expose] public section

namespace MSSCYC_1

/-! ## Arithmetic and sequence helpers -/

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    unfold FUNCT_3.one ORDINAL1.succ
    exact TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff z).mp h0).elim) id⟩
  rw [h01]; exact ORDINAL1.succ_isNatural zero_isNat

private theorem two_isNat : ORDINAL1.isNatural (XCMPLX_0.add FUNCT_3.one FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural one_isNat one_isNat

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th19 n hn

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  NUMBERS.th31 n (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  NUMBERS.th11 n (nat_isReal hn)

private theorem le_refl_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.le n n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem le_total_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XXREAL_0.le a b ∨ XXREAL_0.le b a :=
  XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb)

private theorem zero_le_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.le (∅ : TarskiSet.{u}) n :=
  NAT_1.th2 hn

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨zero_le_nat one_isNat, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [← h] at hm
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm⟩

private theorem add_comm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.add a b = XCMPLX_0.add b a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal hb), XCMPLX_0.add_real (nat_isReal hb) (nat_isReal ha)]
  exact ARYTM_0.add_comm (nat_isReal ha) (nat_isReal hb)

private theorem add_assoc_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    XCMPLX_0.add (XCMPLX_0.add a b) c = XCMPLX_0.add a (XCMPLX_0.add b c) :=
  (XCMPLX_1.th1 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)).symm

private theorem add_zero_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.add n (∅ : TarskiSet.{u}) = n := by
  rw [XCMPLX_0.add_real (nat_isReal hn) (nat_isReal zero_isNat)]
  exact ARYTM_0.th11 (nat_isReal hn) (nat_isReal zero_isNat) rfl

private theorem zero_add_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) n = n :=
  (add_comm_nat zero_isNat hn).trans (add_zero_nat hn)

private theorem add_cancel_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : XCMPLX_0.add a c = XCMPLX_0.add b c) : a = b := by
  have h1 := XCMPLX_1.th26 (nat_isComplex ha) (nat_isComplex hc)
  have h2 := XCMPLX_1.th26 (nat_isComplex hb) (nat_isComplex hc)
  rw [h1, h, ← h2]

private theorem add_le_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : XXREAL_0.le a b) : XXREAL_0.le (XCMPLX_0.add a c) (XCMPLX_0.add b c) :=
  (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp h

private theorem add_le_cancel_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : XXREAL_0.le (XCMPLX_0.add a c) (XCMPLX_0.add b c)) : XXREAL_0.le a b :=
  (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mpr h

private theorem add_lt_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : XXREAL_0.lt a b) : XXREAL_0.lt (XCMPLX_0.add a c) (XCMPLX_0.add b c) :=
  ⟨add_le_right_nat ha hb hc h.1, fun heq => h.2 (add_cancel_right_nat ha hb hc heq)⟩

private theorem le_add_right_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XXREAL_0.le a (XCMPLX_0.add a b) :=
  NAT_1.th11 ha hb

private theorem one_le_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.le FUNCT_3.one (XCMPLX_0.add n FUNCT_3.one) := by
  rw [add_comm_nat hn one_isNat]
  exact le_add_right_nat one_isNat hn

private theorem lt_add_one_self {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.lt n (XCMPLX_0.add n FUNCT_3.one) :=
  (NAT_1.th13 hn hn).mpr (le_refl_nat hn)

private theorem add_one_le_iff_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XXREAL_0.le (XCMPLX_0.add a FUNCT_3.one) b ↔ XXREAL_0.lt a b := by
  constructor
  · intro h
    have hlt := lt_add_one_self ha
    exact ⟨le_trans_nat ha (NAT_1.add_isNatural ha one_isNat) hb hlt.1 h,
      fun heq => hlt.2 (le_antisymm_nat ha (NAT_1.add_isNatural ha one_isNat) hlt.1 (heq ▸ h))⟩
  · intro h
    rcases le_total_nat (NAT_1.add_isNatural ha one_isNat) hb with hle | hge
    · exact hle
    · by_cases heq : b = XCMPLX_0.add a FUNCT_3.one
      · rw [heq]; exact le_refl_nat (NAT_1.add_isNatural ha one_isNat)
      · have hlt2 : XXREAL_0.lt b (XCMPLX_0.add a FUNCT_3.one) := ⟨hge, heq⟩
        have hba : XXREAL_0.le b a := (NAT_1.th13 hb ha).mp hlt2
        exact False.elim (h.2 (le_antisymm_nat ha hb h.1 hba))

private theorem one_lt_two : XXREAL_0.lt (FUNCT_3.one : TarskiSet.{u}) (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) :=
  lt_add_one_self one_isNat

private theorem one_ne_two : (FUNCT_3.one : TarskiSet.{u}) ≠ XCMPLX_0.add FUNCT_3.one FUNCT_3.one :=
  one_lt_two.2

private theorem finseq_isFinSequenceOf_of_mem {D f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hmem : ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len f) → FUNCT_1.apply f n ∈ D) :
    FINSEQ_1.isFinSequenceOf D f := by
  refine ⟨hf, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hf.1.2).mp hy with ⟨n, hn, rfl⟩
  exact hmem n (FINSEQ_1.def3 hf ▸ hn)

private theorem seg_iff {n k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ∈ FINSEQ_1.Seg n ↔ XXREAL_0.le FUNCT_3.one k ∧ XXREAL_0.le k n :=
  FINSEQ_1.th1 hk

private theorem seg_zero_eq : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun hx => by
      have hxN := FINSEQ_1.seg_subset_NAT _ x hx
      have ⟨h1, h2⟩ := (seg_iff hxN).mp hx
      exact False.elim (zero_lt_one.2 (le_antisymm_nat zero_isNat one_isNat zero_lt_one.1 (le_trans_nat one_isNat hxN zero_isNat h1 h2))),
     fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

private theorem len_empty_eq : FINSEQ_1.len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h := FINSEQ_1.def3 (FINSEQ_1.empty_isFinSequence : FINSEQ_1.isFinSequence (∅ : TarskiSet.{u}))
  rw [RELAT_1.th38.1] at h
  rcases FINSEQ_1.th3 (FINSEQ_1.len_isNatural FINSEQ_1.empty_isFinSequence) with h0 | hmem
  · exact h0
  · exact False.elim ((XBOOLE_0.empty_iff _).mp (h ▸ hmem))

private theorem len_singleton (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem apply_singleton (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem singleton_ne_empty (x : TarskiSet.{u}) :
    FINSEQ_1.singletonSeq x ≠ (∅ : TarskiSet.{u}) := by
  refine (FINSEQ_1.th20 (FINSEQ_1.singletonSeq_isFinSequence x)).mpr ?_
  rw [len_singleton]
  exact le_refl_nat one_isNat

private theorem num2_eq_add : (CARD_1.num2 : TarskiSet.{u}) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one := by
  have h := ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (∅ : TarskiSet.{u}) ∅)).mp rfl).1
  have h2 : FINSEQ_1.len (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) ∅) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one := by
    unfold FINSEQ_1.pairSeq
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
        len_singleton]
  exact h.symm.trans h2

private theorem pairSeq_props (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) = y := by
  have h := (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl
  rwa [num2_eq_add] at h

private theorem empty_isChain {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    GRAPH_1.isChain G (∅ : TarskiSet.{u}) :=
  GRAPH_1.th14 hG

private theorem empty_isOrientedChain (G : GRAPH_1.MultiGraphStruct.{u}) :
    GRAPH_1.isOrientedChain G (∅ : TarskiSet.{u}) := by
  intro n hn
  rw [len_empty_eq, seg_zero_eq] at hn
  exact False.elim ((XBOOLE_0.empty_iff n).mp hn)

private theorem source_apply_mem {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {e : TarskiSet.{u}} (he : e ∈ G.carrier') : FUNCT_1.apply G.Source e ∈ G.carrier :=
  FUNCT_2.th5 G.source_fun hG he

private theorem target_apply_mem {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {e : TarskiSet.{u}} (he : e ∈ G.carrier') : FUNCT_1.apply G.Target e ∈ G.carrier :=
  FUNCT_2.th5 G.target_fun hG he

/-! ## Some properties of graphs and trees (`Def1`–`Def4`, `Th2`–`Th19`) -/

/-- `MSSCYC_1:def 1` (`Def1`) — compatibility redefinition of `Chain of G`:
    `c` is a chain of `G` iff `c` is a `FinSequence of the carrier' of G` and
    there exists a `FinSequence of the carrier of G` which `is_vertex_seq_of c`. -/
theorem def1 {G : GRAPH_1.MultiGraphStruct.{u}} {c : TarskiSet.{u}} :
    GRAPH_1.isChain G c ↔
      FINSEQ_1.isFinSequenceOf G.carrier' c ∧
      ∃ p, FINSEQ_1.isFinSequenceOf G.carrier p ∧ GRAPH_2.isVertexSeqOf G p c := by
  constructor
  · rintro ⟨hc_fs, hc_mem, p, hp_fs, hp_len, hp_mem, hjoin⟩
    refine ⟨finseq_isFinSequenceOf_of_mem hc_fs hc_mem,
      p, finseq_isFinSequenceOf_of_mem hp_fs hp_mem,
      finseq_isFinSequenceOf_of_mem hp_fs hp_mem, hp_len, ?_⟩
    intro n hn h1n hnc
    rcases hjoin n ((seg_iff hn).mpr ⟨h1n, hnc⟩) with ⟨x', y', _, _, rfl, rfl, hj⟩
    exact hj
  · rintro ⟨⟨hc_fs, hc_rng⟩, p, _, ⟨⟨hp_fs, hp_rng⟩, hp_len, hjoin⟩⟩
    refine ⟨hc_fs, fun n hn => ?_, p, hp_fs, hp_len, fun n hn => ?_, fun n hn => ?_⟩
    · exact hc_rng (FUNCT_1.apply c n)
        ((FUNCT_1.def3 hc_fs.1.2).mpr ⟨n, FINSEQ_1.def3 hc_fs ▸ hn, rfl⟩)
    · exact hp_rng (FUNCT_1.apply p n)
        ((FUNCT_1.def3 hp_fs.1.2).mpr ⟨n, FINSEQ_1.def3 hp_fs ▸ hn, rfl⟩)
    · have hnN := FINSEQ_1.seg_subset_NAT _ n hn
      have ⟨h1n, hnc⟩ := (seg_iff hnN).mp hn
      have hlc := FINSEQ_1.len_isNatural hc_fs
      have hn_le_p : XXREAL_0.le n (FINSEQ_1.len p) :=
        hp_len ▸ le_trans_nat hnN hlc (NAT_1.add_isNatural hlc one_isNat) hnc (le_add_right_nat hlc one_isNat)
      have hn1_le_p : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len p) :=
        hp_len ▸ add_le_right_nat hnN hlc one_isNat hnc
      have h1_n1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add n FUNCT_3.one) := one_le_add_one hnN
      have hx : FUNCT_1.apply p n ∈ G.carrier :=
        hp_rng _ ((FUNCT_1.def3 hp_fs.1.2).mpr ⟨n, FINSEQ_1.def3 hp_fs ▸ (seg_iff hnN).mpr ⟨h1n, hn_le_p⟩, rfl⟩)
      have hy : FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) ∈ G.carrier :=
        hp_rng _ ((FUNCT_1.def3 hp_fs.1.2).mpr
          ⟨XCMPLX_0.add n FUNCT_3.one,
           FINSEQ_1.def3 hp_fs ▸ (seg_iff (NAT_1.add_isNatural hnN one_isNat)).mpr ⟨h1_n1, hn1_le_p⟩, rfl⟩)
      have hGne : ¬ XBOOLE_0.isEmpty G.carrier := fun he => he ⟨_, hx⟩
      exact ⟨FUNCT_1.apply p n, FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one),
        Or.inr ⟨hGne, hx⟩, Or.inr ⟨hGne, hy⟩, rfl, rfl, hjoin n hnN h1n hnc⟩

-- Th1 is canceled in MML.

/-- `MSSCYC_1:2` (`Th2`) — if `n ≤ len p`, then `(1, n)-cut p = (1, n)-cut (p ^ q)`. -/
theorem th2 {p q n : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hn : ORDINAL1.isNatural n) (hnp : XXREAL_0.le n (FINSEQ_1.len p)) :
    GRAPH_2.cut FUNCT_3.one n p = GRAPH_2.cut FUNCT_3.one n (FINSEQ_1.concat p q) := by
  have hlp := FINSEQ_1.len_isNatural hp
  have hlq := FINSEQ_1.len_isNatural hq
  have hlpq : FINSEQ_1.len (FINSEQ_1.concat p q) = XCMPLX_0.add (FINSEQ_1.len p) (FINSEQ_1.len q) :=
    FINSEQ_1.th22 hp hq
  by_cases h1n : XXREAL_0.le FUNCT_3.one n
  · have hnpq : XXREAL_0.le n (FINSEQ_1.len (FINSEQ_1.concat p q)) :=
      hlpq ▸ le_trans_nat hn hlp (NAT_1.add_isNatural hlp hlq) hnp (le_add_right_nat hlp hlq)
    have hcp := GRAPH_2.def1_pos (p := p) one_isNat hn (le_refl_nat one_isNat) h1n hnp
    have hcpq := GRAPH_2.def1_pos (p := FINSEQ_1.concat p q) one_isNat hn (le_refl_nat one_isNat) h1n hnpq
    have hlen_eq : FINSEQ_1.len (GRAPH_2.cut FUNCT_3.one n p) =
        FINSEQ_1.len (GRAPH_2.cut FUNCT_3.one n (FINSEQ_1.concat p q)) := by
      have hl1 := FINSEQ_1.len_isNatural hcp.1
      have hl2 := FINSEQ_1.len_isNatural hcpq.1
      exact add_cancel_right_nat hl1 hl2 one_isNat (hcp.2.1.trans hcpq.2.1.symm)
    refine FINSEQ_1.th14 hcp.1 hcpq.1 hlen_eq ?_
    intro k hk h1k hkl
    have hlc1 := FINSEQ_1.len_isNatural hcp.1
    have hlc1_eq : FINSEQ_1.len (GRAPH_2.cut FUNCT_3.one n p) = n :=
      add_cancel_right_nat hlc1 hn one_isNat hcp.2.1
    have hkp : XXREAL_0.le k (FINSEQ_1.len p) :=
      le_trans_nat hk hn hlp (hlc1_eq ▸ hkl) hnp
    have hkdom : k ∈ RELAT_1.dom p := FINSEQ_1.def3 hp ▸ (seg_iff hk).mpr ⟨h1k, hkp⟩
    have h01k : XXREAL_0.le (XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one) k := by
      rwa [zero_add_nat one_isNat]
    obtain ⟨i, hiN, _, hilt, hki⟩ := (GRAPH_2.th1 zero_isNat hk hlc1).mp ⟨h01k, hkl⟩
    have hilt2 : XXREAL_0.lt i (FINSEQ_1.len (GRAPH_2.cut FUNCT_3.one n (FINSEQ_1.concat p q))) :=
      hlen_eq ▸ hilt
    have hki' : XCMPLX_0.add FUNCT_3.one i = k := (add_comm_nat one_isNat hiN).trans hki.symm
    have heq1 := hcp.2.2 i hiN hilt
    have heq2 := hcpq.2.2 i hiN hilt2
    have hcat_k : FUNCT_1.apply (FINSEQ_1.concat p q) k = FUNCT_1.apply p k :=
      (FINSEQ_1.def7 hp hq).2.1 k hkdom
    rw [hki, heq1, heq2, hki', hcat_k]
  · have hneg1 : GRAPH_2.cut FUNCT_3.one n p = ∅ :=
      GRAPH_2.def1_neg fun h => h1n h.2.2.2.1
    have hneg2 : GRAPH_2.cut FUNCT_3.one n (FINSEQ_1.concat p q) = ∅ :=
      GRAPH_2.def1_neg fun h => h1n h.2.2.2.1
    rw [hneg1, hneg2]

/-- Synonym `c is directed` for `c is oriented` (`GRAPH_1.isOrientedChain`). -/
abbrev isDirected (G : GRAPH_1.MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  GRAPH_1.isOrientedChain G c

/-- `MSSCYC_1:def 2` (`Def2`) — `c is cyclic` for a `Chain of G`. -/
def isCyclic (G : GRAPH_1.MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  ∃ p, FINSEQ_1.isFinSequenceOf G.carrier p ∧
    GRAPH_2.isVertexSeqOf G p c ∧
    FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply p (FINSEQ_1.len p)

/-- Cluster registration: `void for Graph`. -/
theorem exists_void_Graph :
    ∃ G : GRAPH_1.MultiGraphStruct.{u}, GRAPH_1.isGraph G ∧ STRUCT_0.isVoid G.toTwoSorted := by
  let V : TarskiSet.{u} := TARSKI.singleton FUNCT_3.one
  let E : TarskiSet.{u} := ∅
  let S : TarskiSet.{u} := FUNCOP_1.mapsTo E FUNCT_3.one
  have hS : FUNCT_2.isFunctionOf S E V := FUNCOP_1.th45 E V FUNCT_3.one ((TARSKI.def1 _ _).mpr rfl)
  let G : GRAPH_1.MultiGraphStruct.{u} :=
    { carrier := V, carrier' := E, Source := S, Target := S, source_fun := hS, target_fun := hS }
  refine ⟨G, fun h => ?_, rfl⟩
  exact (XBOOLE_0.empty_iff FUNCT_3.one).mp (h ▸ (TARSKI.def1 FUNCT_3.one FUNCT_3.one).mpr rfl)

/-- `MSSCYC_1:3` (`Th3`) — `rng (the Source of G) ∪ rng (the Target of G) ⊆ the carrier of G`. -/
theorem th3 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    (RELAT_1.rng G.Source ∪ RELAT_1.rng G.Target) ⊆ G.carrier := by
  refine XBOOLE_1.th8 (fun y hy => ?_) (fun y hy => ?_)
  · rcases (FUNCT_1.def3 G.source_fun.1.1.2).mp hy with ⟨x, hx, rfl⟩
    exact source_apply_mem hG (G.source_fun.2.1 hG ▸ hx)
  · rcases (FUNCT_1.def3 G.target_fun.1.1.2).mp hy with ⟨x, hx, rfl⟩
    exact target_apply_mem hG (G.target_fun.2.1 hG ▸ hx)

/-- Cluster registration: `finite simple connected non void strict for Graph`. -/
theorem exists_finite_simple_connected_nonVoid_Graph :
    ∃ G : GRAPH_1.MultiGraphStruct.{u},
      GRAPH_1.isGraph G ∧ GRAPH_1.isFiniteGraph G ∧ GRAPH_1.isSimple G ∧
      GRAPH_1.isConnected G ∧ STRUCT_0.isNonVoid G.toTwoSorted := by
  let one : TarskiSet.{u} := FUNCT_3.one
  let two : TarskiSet.{u} := XCMPLX_0.add FUNCT_3.one FUNCT_3.one
  let V : TarskiSet.{u} := TARSKI.upair one two
  let E : TarskiSet.{u} := TARSKI.singleton one
  let S : TarskiSet.{u} := FUNCOP_1.mapsTo E one
  let T : TarskiSet.{u} := FUNCOP_1.mapsTo E two
  have h1V : one ∈ V := (TARSKI.def2 one two one).mpr (Or.inl rfl)
  have h2V : two ∈ V := (TARSKI.def2 one two two).mpr (Or.inr rfl)
  have h1E : one ∈ E := (TARSKI.def1 one one).mpr rfl
  have hS : FUNCT_2.isFunctionOf S E V := FUNCOP_1.th45 E V one h1V
  have hT : FUNCT_2.isFunctionOf T E V := FUNCOP_1.th45 E V two h2V
  let G : GRAPH_1.MultiGraphStruct.{u} :=
    { carrier := V, carrier' := E, Source := S, Target := T, source_fun := hS, target_fun := hT }
  have hG : GRAPH_1.isGraph G := fun h => (XBOOLE_0.empty_iff one).mp (h ▸ h1V)
  have hFin : GRAPH_1.isFiniteGraph G :=
    ⟨FINSET_1.upair_isFinite one two, FINSET_1.singleton_isFinite one⟩
  have hS1 : FUNCT_1.apply S one = one := FUNCOP_1.th7 h1E
  have hT1 : FUNCT_1.apply T one = two := FUNCOP_1.th7 h1E
  have hSimple : GRAPH_1.isSimple G := by
    rintro ⟨e, he, hst⟩
    have he1 : e = one := (TARSKI.def1 one e).mp he
    subst he1
    exact one_ne_two (hS1.symm.trans (hst.trans hT1))
  have hNV : STRUCT_0.isNonVoid G.toTwoSorted := fun h =>
    (XBOOLE_0.empty_iff one).mp (h ▸ h1E)
  have hConn : GRAPH_1.isConnected G := by
    rintro ⟨G1, G2, hG1, hG2, hmiss, hsum⟩
    rcases hsum with ⟨hT_tol, hS_tol, hEq⟩
    have hdef5 := GRAPH_1.def5 hG1 hG2 hS_tol hT_tol
    have hV_eq : V = (G1.carrier ∪ G2.carrier) := (congrArg (fun M => M.carrier) hEq).trans hdef5.1
    have hE_eq : E = (G1.carrier' ∪ G2.carrier') := (congrArg (fun M => M.carrier') hEq).trans hdef5.2.1
    have h1_in_E : one ∈ (G1.carrier' ∪ G2.carrier') := hE_eq ▸ h1E
    have hCase : ∀ (A B : GRAPH_1.MultiGraphStruct.{u}),
        GRAPH_1.isGraph A → GRAPH_1.isGraph B →
        XBOOLE_0.misses A.carrier B.carrier →
        V = (A.carrier ∪ B.carrier) →
        FUNCT_1.apply G.Source one = FUNCT_1.apply A.Source one →
        FUNCT_1.apply G.Target one = FUNCT_1.apply A.Target one →
        one ∈ A.carrier' → False := by
      intro A B hA hB hdisj hVu hSA hTA h1A
      have h1_in_A : one ∈ A.carrier := (hS1.symm.trans hSA) ▸ source_apply_mem hA h1A
      have h2_in_A : two ∈ A.carrier := (hT1.symm.trans hTA) ▸ target_apply_mem hA h1A
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
      have hbV : b ∈ V := hVu.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr hb)
      rcases (TARSKI.def2 one two b).mp hbV with rfl | rfl
      · exact (XBOOLE_0.empty_iff one).mp (hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1_in_A, hb⟩)
      · exact (XBOOLE_0.empty_iff two).mp (hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2_in_A, hb⟩)
    rcases (XBOOLE_0.def3 _ _ _).mp h1_in_E with h1G1 | h1G2
    · have hst := hdef5.2.2.1 one h1G1
      exact hCase G1 G2 hG1 hG2 hmiss hV_eq (hEq ▸ hst.1) (hEq ▸ hst.2) h1G1
    · have hst := hdef5.2.2.2 one h1G2
      exact hCase G2 G1 hG2 hG1 (XBOOLE_0.misses_symm hmiss)
        (hV_eq.trans (XBOOLE_0.union_comm _ _)) (hEq ▸ hst.1) (hEq ▸ hst.2) h1G2
  exact ⟨G, hG, hFin, hSimple, hConn, hNV⟩

/-- `MSSCYC_1:4` (`Th4`) — if `s = Source.e` and `t = Target.e`,
    then `<*s, t*> is_vertex_seq_of <*e*>`. -/
theorem th4 {G : GRAPH_1.MultiGraphStruct.{u}} {e s t : TarskiSet.{u}}
    (hs_mem : s ∈ G.carrier) (ht_mem : t ∈ G.carrier)
    (hs : s = FUNCT_1.apply G.Source e) (ht : t = FUNCT_1.apply G.Target e) :
    GRAPH_2.isVertexSeqOf G (FINSEQ_1.pairSeq s t) (FINSEQ_1.singletonSeq e) := by
  have ⟨hplen, hp1, hp2⟩ := pairSeq_props s t
  refine ⟨?_, ?_, ?_⟩
  · refine finseq_isFinSequenceOf_of_mem (FINSEQ_1.pairSeq_isFinSequence s t) fun n hn => ?_
    rw [hplen] at hn
    have hnN := FINSEQ_1.seg_subset_NAT _ n hn
    have ⟨h1n, hn2⟩ := (seg_iff hnN).mp hn
    by_cases heq : n = FUNCT_3.one
    · rw [heq, hp1]; exact hs_mem
    · have hlt : XXREAL_0.lt FUNCT_3.one n := ⟨h1n, fun h => heq h.symm⟩
      have h2n : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) n :=
        (add_one_le_iff_lt one_isNat hnN).mpr hlt
      rw [le_antisymm_nat hnN two_isNat hn2 h2n, hp2]; exact ht_mem
  · rw [hplen, len_singleton]
  · intro n hn h1n hnc
    rw [len_singleton] at hnc
    have hn1 : n = FUNCT_3.one := le_antisymm_nat hn one_isNat hnc h1n
    subst hn1
    rw [apply_singleton, hp1, hp2]
    exact Or.inl ⟨hs.symm, ht.symm⟩

/-- `MSSCYC_1:5` (`Th5`) — if `e ∈ the carrier' of G`, then `<*e*>` is a directed `Chain of G`. -/
theorem th5 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {e : TarskiSet.{u}}
    (he : e ∈ G.carrier') :
    GRAPH_1.isChain G (FINSEQ_1.singletonSeq e) ∧ isDirected G (FINSEQ_1.singletonSeq e) := by
  have hs_mem := source_apply_mem hG he
  have ht_mem := target_apply_mem hG he
  have hvs := th4 hs_mem ht_mem rfl rfl
  have hfs_e : FINSEQ_1.isFinSequenceOf G.carrier' (FINSEQ_1.singletonSeq e) := by
    refine finseq_isFinSequenceOf_of_mem (FINSEQ_1.singletonSeq_isFinSequence e) fun n hn => ?_
    rw [len_singleton] at hn
    have hnN := FINSEQ_1.seg_subset_NAT _ n hn
    have ⟨h1n, hn1⟩ := (seg_iff hnN).mp hn
    rw [le_antisymm_nat hnN one_isNat hn1 h1n, apply_singleton]
    exact he
  refine ⟨def1.mpr ⟨hfs_e, FINSEQ_1.pairSeq _ _, hvs.1, hvs⟩, ?_⟩
  intro n hn hn1
  rw [len_singleton] at hn hn1
  have hnN := FINSEQ_1.seg_subset_NAT _ n hn
  have ⟨h1n, hn_le1⟩ := (seg_iff hnN).mp hn
  have hneq1 : n = FUNCT_3.one := le_antisymm_nat hnN one_isNat hn_le1 h1n
  subst hneq1
  have ⟨_, h2le1⟩ := (seg_iff two_isNat).mp hn1
  exact False.elim (one_ne_two (le_antisymm_nat one_isNat two_isNat one_lt_two.1 h2le1))

/-- Cluster registration: for a non-void graph `G`, there exists a directed non-empty
    one-to-one `Chain of G`. -/
theorem exists_directed_nonEmpty_oneToOne_Chain {G : GRAPH_1.MultiGraphStruct.{u}}
    (hG : GRAPH_1.isGraph G) (hnv : STRUCT_0.isNonVoid G.toTwoSorted) :
    ∃ c, GRAPH_1.isChain G c ∧ isDirected G c ∧ c ≠ ∅ ∧ FUNCT_1.isOneToOne c := by
  obtain ⟨e, he⟩ := XBOOLE_0.th7 hnv
  have ⟨hc, hd⟩ := th5 hG he
  refine ⟨FINSEQ_1.singletonSeq e, hc, hd, singleton_ne_empty e, ?_⟩
  intro x1 x2 hx1 hx2 _
  rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence e), len_singleton] at hx1 hx2
  have hx1N := FINSEQ_1.seg_subset_NAT _ x1 hx1
  have hx2N := FINSEQ_1.seg_subset_NAT _ x2 hx2
  have ⟨h1a, ha1⟩ := (seg_iff hx1N).mp hx1
  have ⟨h1b, hb1⟩ := (seg_iff hx2N).mp hx2
  exact (le_antisymm_nat hx1N one_isNat ha1 h1a).trans (le_antisymm_nat hx2N one_isNat hb1 h1b).symm

/-- `MSSCYC_1:Lm1` — if `c` is cyclic and `p is_vertex_seq_of c`, then `p.1 = p.(len p)`. -/
theorem lm1 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c p : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (_hp : FINSEQ_1.isFinSequenceOf G.carrier p)
    (hcyc : isCyclic G c) (hvs : GRAPH_2.isVertexSeqOf G p c) :
    FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply p (FINSEQ_1.len p) := by
  rcases hcyc with ⟨P, _, hPvs, hPeq⟩
  by_cases hcond : CARD_1.card G.carrier = FUNCT_3.one ∨ (c ≠ ∅ ∧ ¬ GRAPH_2.alternatesVerticesIn G c)
  · have hP := GRAPH_2.vertexSeq_unique hG hc hcond hPvs
    have hp' := GRAPH_2.vertexSeq_unique hG hc hcond hvs
    rw [hp', ← hP]
    exact hPeq
  · by_cases hc0 : c = ∅
    · have hlenp : FINSEQ_1.len p = FUNCT_3.one := by
        rw [hvs.2.1, hc0, len_empty_eq, zero_add_nat one_isNat]
      rw [hlenp]
    · have halt : GRAPH_2.alternatesVerticesIn G c :=
        Classical.byContradiction fun hna => hcond (Or.inr ⟨hc0, hna⟩)
      by_cases hEq : p = P
      · rw [hEq]; exact hPeq
      · have ⟨htvp, haltp⟩ := GRAPH_2.th37 hG hc halt hvs
        have ⟨_, haltP⟩ := GRAPH_2.th37 hG hc halt hPvs
        have hrngp := GRAPH_2.th36 hG hc halt hvs
        have hrngP := GRAPH_2.th36 hG hc halt hPvs
        have hlenEq : FINSEQ_1.len p = FINSEQ_1.len P := hvs.2.1.trans hPvs.2.1.symm
        have hrngEq : RELAT_1.rng p = RELAT_1.rng P := hrngp.trans hrngP.symm
        have hlp := FINSEQ_1.len_isNatural hvs.1.1
        have h1lp : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len p) :=
          hvs.2.1 ▸ one_le_add_one (FINSEQ_1.len_isNatural hc.1)
        have hdiff1 := GRAPH_2.th21 hvs.1.1 hPvs.1.1 htvp haltp haltP hEq hlenEq hrngEq
          FUNCT_3.one one_isNat (le_refl_nat one_isNat) h1lp
        have hdiffl := GRAPH_2.th21 hvs.1.1 hPvs.1.1 htvp haltp haltP hEq hlenEq hrngEq
          (FINSEQ_1.len p) hlp h1lp (le_refl_nat hlp)
        have hdiffl' : FUNCT_1.apply p (FINSEQ_1.len p) ≠ FUNCT_1.apply P (FINSEQ_1.len P) := by
          rwa [← hlenEq]
        have hp1_mem : FUNCT_1.apply p FUNCT_3.one ∈
            TARSKI.upair (FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one))
              (FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)) :=
          hrngp ▸ (FUNCT_1.def3 hvs.1.1.1.2).mpr
            ⟨FUNCT_3.one, FINSEQ_1.def3 hvs.1.1 ▸ (seg_iff one_isNat).mpr ⟨le_refl_nat one_isNat, h1lp⟩, rfl⟩
        have hpl_mem : FUNCT_1.apply p (FINSEQ_1.len p) ∈
            TARSKI.upair (FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one))
              (FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)) :=
          hrngp ▸ (FUNCT_1.def3 hvs.1.1.1.2).mpr
            ⟨FINSEQ_1.len p, FINSEQ_1.def3 hvs.1.1 ▸ (seg_iff hlp).mpr ⟨h1lp, le_refl_nat hlp⟩, rfl⟩
        have hP1_mem : FUNCT_1.apply P FUNCT_3.one ∈
            TARSKI.upair (FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one))
              (FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)) :=
          hrngP ▸ (FUNCT_1.def3 hPvs.1.1.1.2).mpr
            ⟨FUNCT_3.one, FINSEQ_1.def3 hPvs.1.1 ▸ (seg_iff one_isNat).mpr ⟨le_refl_nat one_isNat, hlenEq ▸ h1lp⟩, rfl⟩
        rcases (TARSKI.def2 _ _ _).mp hp1_mem with hp1 | hp1 <;>
        rcases (TARSKI.def2 _ _ _).mp hpl_mem with hpl | hpl <;>
        rcases (TARSKI.def2 _ _ _).mp hP1_mem with hP1 | hP1
        · exact hp1.trans hpl.symm
        · exact hp1.trans hpl.symm
        · exact False.elim (hdiff1 (hp1.trans hP1.symm))
        · exact False.elim (hdiffl' (hpl.trans (hPeq.symm.trans hP1).symm))
        · exact False.elim (hdiffl' (hpl.trans (hPeq.symm.trans hP1).symm))
        · exact False.elim (hdiff1 (hp1.trans hP1.symm))
        · exact hp1.trans hpl.symm
        · exact hp1.trans hpl.symm

/-- `MSSCYC_1:6` (`Th6`) — if `c` is cyclic and `vs is_vertex_seq_of c`, then `vs.1 = vs.(len vs)`. -/
theorem th6 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hvs_fs : FINSEQ_1.isFinSequenceOf G.carrier vs)
    (hcyc : isCyclic G c) (hvs : GRAPH_2.isVertexSeqOf G vs c) :
    FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply vs (FINSEQ_1.len vs) :=
  lm1 hG hc hvs_fs hcyc hvs

/-- `MSSCYC_1:7` (`Th7`) — for `e ∈ the carrier' of G` and `fe = <*e*>`,
    `vertex-seq fe = <*Source.e, Target.e*>`. -/
theorem th7 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {e fe : TarskiSet.{u}}
    (he : e ∈ G.carrier') (hfe_c : GRAPH_1.isChain G fe) (hfe_d : isDirected G fe)
    (hfe : fe = FINSEQ_1.singletonSeq e) :
    GRAPH_2.orientedVertexSeq G fe =
      FINSEQ_1.pairSeq (FUNCT_1.apply G.Source e) (FUNCT_1.apply G.Target e) := by
  have hs_mem := source_apply_mem hG he
  have ht_mem := target_apply_mem hG he
  have hne : fe ≠ ∅ := hfe ▸ singleton_ne_empty e
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hfe_c hfe_d hne
  have hvs : GRAPH_2.isVertexSeqOf G
      (FINSEQ_1.pairSeq (FUNCT_1.apply G.Source e) (FUNCT_1.apply G.Target e)) fe :=
    hfe ▸ th4 hs_mem ht_mem rfl rfl
  have hp1 : FUNCT_1.apply (FINSEQ_1.pairSeq (FUNCT_1.apply G.Source e) (FUNCT_1.apply G.Target e))
      FUNCT_3.one = FUNCT_1.apply G.Source (FUNCT_1.apply fe FUNCT_3.one) := by
    rw [(pairSeq_props _ _).2.1, hfe, apply_singleton]
  exact GRAPH_2.orientedVertexSeq_unique hfe_c hne hspec ⟨hvs, hp1⟩

/-- `MSSCYC_1:8` (`Th8`) — `len ((m, n)-cut f) ≤ len f`. -/
theorem th8 {f m n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    XXREAL_0.le (FINSEQ_1.len (GRAPH_2.cut m n f)) (FINSEQ_1.len f) := by
  have hlf := FINSEQ_1.len_isNatural hf
  by_cases hcond : XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len f)
  · have hpos := GRAPH_2.def1_pos (p := f) hm hn hcond.1 hcond.2.1 hcond.2.2
    have hlc := FINSEQ_1.len_isNatural hpos.1
    have hle1 : XXREAL_0.le (XCMPLX_0.add (FINSEQ_1.len (GRAPH_2.cut m n f)) FUNCT_3.one)
        (XCMPLX_0.add (FINSEQ_1.len (GRAPH_2.cut m n f)) m) := by
      rw [add_comm_nat hlc one_isNat, add_comm_nat hlc hm]
      exact add_le_right_nat one_isNat hm hlc hcond.1
    have hle2 : XXREAL_0.le (XCMPLX_0.add (FINSEQ_1.len (GRAPH_2.cut m n f)) FUNCT_3.one)
        (XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one) :=
      le_trans_nat (NAT_1.add_isNatural hlc one_isNat) (NAT_1.add_isNatural hlc hm)
        (NAT_1.add_isNatural hlf one_isNat) hle1
        (hpos.2.1.symm ▸ add_le_right_nat hn hlf one_isNat hcond.2.2)
    exact add_le_cancel_right_nat hlc hlf one_isNat hle2
  · have hneg : GRAPH_2.cut m n f = ∅ :=
      GRAPH_2.def1_neg fun h => hcond ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    rw [hneg, len_empty_eq]
    exact zero_le_nat hlf

/-- `MSSCYC_1:9` (`Th9`) — if `c` is a directed `Chain of G` and `1 ≤ m ≤ n ≤ len c`,
    then `(m, n)-cut c` is a directed `Chain of G`. -/
theorem th9 {G : GRAPH_1.MultiGraphStruct.{u}} {c m n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hd : isDirected G c)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n)
    (hnc : XXREAL_0.le n (FINSEQ_1.len c)) :
    GRAPH_1.isChain G (GRAPH_2.cut m n c) ∧ isDirected G (GRAPH_2.cut m n c) := by
  have ⟨hc_fs, p, _, hvs⟩ := def1.mp hc
  have hvs1 := GRAPH_2.th42 hc hm hn h1m hmn hnc rfl hvs rfl
  have hc1_fs : FINSEQ_1.isFinSequenceOf G.carrier' (GRAPH_2.cut m n c) :=
    GRAPH_2.cut_isFinSequenceOf hc_fs
  have hc1_chain : GRAPH_1.isChain G (GRAPH_2.cut m n c) :=
    def1.mpr ⟨hc1_fs, GRAPH_2.cut m (XCMPLX_0.add n FUNCT_3.one) p, hvs1.1, hvs1⟩
  refine ⟨hc1_chain, ?_⟩
  have hpos := GRAPH_2.def1_pos (p := c) hm hn h1m hmn hnc
  have hlc1 := FINSEQ_1.len_isNatural hpos.1
  have hlc := FINSEQ_1.len_isNatural hc.1
  intro k hk hk1
  have hkN := FINSEQ_1.seg_subset_NAT _ k hk
  have ⟨h1k, hkl⟩ := (seg_iff hkN).mp hk
  have ⟨_, hk1l⟩ := (seg_iff (NAT_1.add_isNatural hkN one_isNat)).mp hk1
  have h01k : XXREAL_0.le (XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one) k := by
    rwa [zero_add_nat one_isNat]
  obtain ⟨i, hiN, _, hilt, hki⟩ := (GRAPH_2.th1 zero_isNat hkN hlc1).mp ⟨h01k, hkl⟩
  have hi1_lt : XXREAL_0.lt (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len (GRAPH_2.cut m n c)) := by
    rw [← hki]
    exact (add_one_le_iff_lt hkN hlc1).mp hk1l
  have hval_k : FUNCT_1.apply (GRAPH_2.cut m n c) k = FUNCT_1.apply c (XCMPLX_0.add m i) := by
    rw [hki]
    exact hpos.2.2 i hiN hilt
  have hval_k1 : FUNCT_1.apply (GRAPH_2.cut m n c) (XCMPLX_0.add k FUNCT_3.one) =
      FUNCT_1.apply c (XCMPLX_0.add (XCMPLX_0.add m i) FUNCT_3.one) := by
    have heq := hpos.2.2 (XCMPLX_0.add i FUNCT_3.one) (NAT_1.add_isNatural hiN one_isNat) hi1_lt
    rw [← hki] at heq
    rw [heq, hki, ← add_assoc_nat hm hiN one_isNat]
  rw [hval_k, hval_k1]
  have hmiN := NAT_1.add_isNatural hm hiN
  have h1mi : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add m i) :=
    le_trans_nat one_isNat hm hmiN h1m (le_add_right_nat hm hiN)
  have hmi1_lt : XXREAL_0.lt (XCMPLX_0.add (XCMPLX_0.add m i) FUNCT_3.one) (XCMPLX_0.add n FUNCT_3.one) := by
    rw [← hpos.2.1]
    have hlt' := add_lt_right_nat (NAT_1.add_isNatural hiN one_isNat) hlc1 hm hi1_lt
    rw [add_comm_nat (NAT_1.add_isNatural hiN one_isNat) hm, ← add_assoc_nat hm hiN one_isNat] at hlt'
    exact hlt'
  have hmi1_le_n : XXREAL_0.le (XCMPLX_0.add (XCMPLX_0.add m i) FUNCT_3.one) n :=
    (NAT_1.th13 (NAT_1.add_isNatural hmiN one_isNat) hn).mp hmi1_lt
  have hmi1_le_c : XXREAL_0.le (XCMPLX_0.add (XCMPLX_0.add m i) FUNCT_3.one) (FINSEQ_1.len c) :=
    le_trans_nat (NAT_1.add_isNatural hmiN one_isNat) hn hlc hmi1_le_n hnc
  have hmi_le_c : XXREAL_0.le (XCMPLX_0.add m i) (FINSEQ_1.len c) :=
    le_trans_nat hmiN (NAT_1.add_isNatural hmiN one_isNat) hlc (le_add_right_nat hmiN one_isNat) hmi1_le_c
  exact hd (XCMPLX_0.add m i) ((seg_iff hmiN).mpr ⟨h1mi, hmi_le_c⟩)
    ((seg_iff (NAT_1.add_isNatural hmiN one_isNat)).mpr ⟨one_le_add_one hmiN, hmi1_le_c⟩)

/-- `MSSCYC_1:10` (`Th10`) — for a non-empty directed `Chain of G`,
    `len (vertex-seq oc) = len oc + 1`. -/
theorem th10 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {oc : TarskiSet.{u}}
    (hoc : GRAPH_1.isChain G oc) (hd : isDirected G oc) (hne : oc ≠ ∅) :
    FINSEQ_1.len (GRAPH_2.orientedVertexSeq G oc) = XCMPLX_0.add (FINSEQ_1.len oc) FUNCT_3.one :=
  (GRAPH_2.orientedVertexSeq_spec hG hoc hd hne).1.2.1

/-- Cluster registration: `vertex-seq oc -> non empty` for a directed non-empty `Chain of G`. -/
theorem orientedVertexSeq_nonEmpty {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {oc : TarskiSet.{u}} (hoc : GRAPH_1.isChain G oc) (hd : isDirected G oc) (hne : oc ≠ ∅) :
    GRAPH_2.orientedVertexSeq G oc ≠ ∅ := by
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hoc hd hne
  exact (FINSEQ_1.th20 hspec.1.1.1).mpr (hspec.1.2.1 ▸ one_le_add_one (FINSEQ_1.len_isNatural hoc.1))

/-- `MSSCYC_1:11` (`Th11`) — for a directed non-empty `Chain of G` and `1 ≤ n ≤ len oc`,
    `(vertex-seq oc).n = Source.(oc.n)` and `(vertex-seq oc).(n + 1) = Target.(oc.n)`. -/
theorem th11 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {oc n : TarskiSet.{u}}
    (hoc : GRAPH_1.isChain G oc) (hd : isDirected G oc) (hne : oc ≠ ∅)
    (hn : ORDINAL1.isNatural n) (h1n : XXREAL_0.le FUNCT_3.one n)
    (hnl : XXREAL_0.le n (FINSEQ_1.len oc)) :
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) n = FUNCT_1.apply G.Source (FUNCT_1.apply oc n) ∧
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) (XCMPLX_0.add n FUNCT_3.one) =
      FUNCT_1.apply G.Target (FUNCT_1.apply oc n) := by
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hoc hd hne
  have hloc := FINSEQ_1.len_isNatural hoc.1
  let P : TarskiSet.{u} → Prop := fun k =>
    XXREAL_0.le FUNCT_3.one k → XXREAL_0.le k (FINSEQ_1.len oc) →
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) k = FUNCT_1.apply G.Source (FUNCT_1.apply oc k) ∧
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) (XCMPLX_0.add k FUNCT_3.one) =
        FUNCT_1.apply G.Target (FUNCT_1.apply oc k)
  have hP0 : P (∅ : TarskiSet.{u}) := fun h10 _ =>
    False.elim (zero_lt_one.2 (le_antisymm_nat zero_isNat one_isNat zero_lt_one.1 h10))
  have hPstep : ∀ k, ORDINAL1.isNatural k → P k → P (XCMPLX_0.add k FUNCT_3.one) := by
    intro k hk ih _ hk1l
    have hsrc : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) (XCMPLX_0.add k FUNCT_3.one) =
        FUNCT_1.apply G.Source (FUNCT_1.apply oc (XCMPLX_0.add k FUNCT_3.one)) := by
      by_cases hk0 : k = ∅
      · rw [hk0, zero_add_nat one_isNat]; exact hspec.2
      · have h1k : XXREAL_0.le FUNCT_3.one k := by
          have h := (add_one_le_iff_lt zero_isNat hk).mpr ⟨zero_le_nat hk, fun h => hk0 h.symm⟩
          rwa [zero_add_nat one_isNat] at h
        have hkl : XXREAL_0.le k (FINSEQ_1.len oc) :=
          le_trans_nat hk (NAT_1.add_isNatural hk one_isNat) hloc (le_add_right_nat hk one_isNat) hk1l
        have htgt := (ih h1k hkl).2
        have hdir := hd k ((seg_iff hk).mpr ⟨h1k, hkl⟩)
          ((seg_iff (NAT_1.add_isNatural hk one_isNat)).mpr ⟨one_le_add_one hk, hk1l⟩)
        exact htgt.trans hdir.symm
    have hjoin := hspec.1.2.2 (XCMPLX_0.add k FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
      (one_le_add_one hk) hk1l
    refine ⟨hsrc, ?_⟩
    rcases hjoin with ⟨_, ht⟩ | ⟨hs, ht⟩
    · exact ht.symm
    · exact hs.symm.trans (hsrc.symm.trans ht.symm)
  exact NAT_1.sch_Ind P hP0 hPstep n hn h1n hnl

/-- `MSSCYC_1:12` (`Th12`) — if `1 ≤ m ≤ n ≤ len f`, then `(m, n)-cut f` is non-empty. -/
theorem th12 {f m n : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequence f)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n)
    (hnf : XXREAL_0.le n (FINSEQ_1.len f)) :
    GRAPH_2.cut m n f ≠ ∅ := by
  have hpos := GRAPH_2.def1_pos (p := f) hm hn h1m hmn hnf
  intro he
  have hlen := hpos.2.1
  rw [he, len_empty_eq, zero_add_nat hm] at hlen
  have hlt : XXREAL_0.lt m (XCMPLX_0.add n FUNCT_3.one) :=
    (NAT_1.th13 hm hn).mpr hmn
  exact hlt.2 hlen

/-- `MSSCYC_1:13` (`Th13`) — if `c` is a directed `Chain of G`, `1 ≤ m ≤ n ≤ len c`,
    and `c1 = (m, n)-cut c`, then `vertex-seq c1 = (m, n + 1)-cut (vertex-seq c)`. -/
theorem th13 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c c1 m n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hd : isDirected G c)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n)
    (hnc : XXREAL_0.le n (FINSEQ_1.len c)) (hc1 : c1 = GRAPH_2.cut m n c) :
    GRAPH_2.orientedVertexSeq G c1 =
      GRAPH_2.cut m (XCMPLX_0.add n FUNCT_3.one) (GRAPH_2.orientedVertexSeq G c) := by
  have hcne : c ≠ ∅ :=
    (FINSEQ_1.th20 hc.1).mpr (le_trans_nat one_isNat hn (FINSEQ_1.len_isNatural hc.1)
      (le_trans_nat one_isNat hm hn h1m hmn) hnc)
  have hc1ne : c1 ≠ ∅ := hc1 ▸ th12 hc.1 hm hn h1m hmn hnc
  have ⟨hc1_c, hc1_d⟩ := th9 hc hd hm hn h1m hmn hnc
  rw [← hc1] at hc1_c hc1_d
  have hspec_c := GRAPH_2.orientedVertexSeq_spec hG hc hd hcne
  have hspec_c1 := GRAPH_2.orientedVertexSeq_spec hG hc1_c hc1_d hc1ne
  have hvs1 := GRAPH_2.th42 hc hm hn h1m hmn hnc hc1 hspec_c.1 rfl
  have hpos_c := GRAPH_2.def1_pos (p := c) hm hn h1m hmn hnc
  have h1le_c1 : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c1) := (FINSEQ_1.th20 hc1_c.1).mp hc1ne
  have h0lt_c1 : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len (GRAPH_2.cut m n c)) := by
    refine ⟨zero_le_nat (FINSEQ_1.len_isNatural hpos_c.1), fun h => ?_⟩
    rw [hc1, ← h] at h1le_c1
    exact zero_lt_one.2 (le_antisymm_nat zero_isNat one_isNat zero_lt_one.1 h1le_c1)
  have hc1_1 : FUNCT_1.apply c1 FUNCT_3.one = FUNCT_1.apply c m := by
    rw [hc1]
    have h := hpos_c.2.2 (∅ : TarskiSet.{u}) zero_isNat h0lt_c1
    rwa [zero_add_nat one_isNat, add_zero_nat hm] at h
  have hvs_len : FINSEQ_1.len (GRAPH_2.orientedVertexSeq G c) =
      XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one := hspec_c.1.2.1
  have hm_le_n1 : XXREAL_0.le m (XCMPLX_0.add n FUNCT_3.one) :=
    le_trans_nat hm hn (NAT_1.add_isNatural hn one_isNat) hmn (le_add_right_nat hn one_isNat)
  have hn1_le_vs : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one)
      (FINSEQ_1.len (GRAPH_2.orientedVertexSeq G c)) :=
    hvs_len ▸ add_le_right_nat hn (FINSEQ_1.len_isNatural hc.1) one_isNat hnc
  have hpos_vs := GRAPH_2.def1_pos (p := GRAPH_2.orientedVertexSeq G c) hm (NAT_1.add_isNatural hn one_isNat)
    h1m hm_le_n1 hn1_le_vs
  have hcut_ne : GRAPH_2.cut m (XCMPLX_0.add n FUNCT_3.one) (GRAPH_2.orientedVertexSeq G c) ≠ ∅ :=
    th12 hspec_c.1.1.1 hm (NAT_1.add_isNatural hn one_isNat) h1m hm_le_n1 hn1_le_vs
  have h0lt_vs1 : XXREAL_0.lt (∅ : TarskiSet.{u})
      (FINSEQ_1.len (GRAPH_2.cut m (XCMPLX_0.add n FUNCT_3.one) (GRAPH_2.orientedVertexSeq G c))) := by
    have h1l := (FINSEQ_1.th20 hpos_vs.1).mp hcut_ne
    refine ⟨zero_le_nat (FINSEQ_1.len_isNatural hpos_vs.1), fun h => ?_⟩
    rw [← h] at h1l
    exact zero_lt_one.2 (le_antisymm_nat zero_isNat one_isNat zero_lt_one.1 h1l)
  have hvs1_1 : FUNCT_1.apply
      (GRAPH_2.cut m (XCMPLX_0.add n FUNCT_3.one) (GRAPH_2.orientedVertexSeq G c)) FUNCT_3.one =
      FUNCT_1.apply G.Source (FUNCT_1.apply c1 FUNCT_3.one) := by
    have h := hpos_vs.2.2 (∅ : TarskiSet.{u}) zero_isNat h0lt_vs1
    rw [zero_add_nat one_isNat, add_zero_nat hm] at h
    rw [h, hc1_1]
    exact (th11 hG hc hd hcne hm h1m (le_trans_nat hm hn (FINSEQ_1.len_isNatural hc.1) hmn hnc)).1
  exact GRAPH_2.orientedVertexSeq_unique hc1_c hc1ne hspec_c1 ⟨hvs1, hvs1_1⟩

/-- `MSSCYC_1:14` (`Th14`) — for a directed non-empty `Chain of G`,
    `(vertex-seq oc).(len oc + 1) = Target.(oc.(len oc))`. -/
theorem th14 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {oc : TarskiSet.{u}}
    (hoc : GRAPH_1.isChain G oc) (hd : isDirected G oc) (hne : oc ≠ ∅) :
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) (XCMPLX_0.add (FINSEQ_1.len oc) FUNCT_3.one) =
      FUNCT_1.apply G.Target (FUNCT_1.apply oc (FINSEQ_1.len oc)) :=
  (th11 hG hoc hd hne (FINSEQ_1.len_isNatural hoc.1)
    ((FINSEQ_1.th20 hoc.1).mp hne) (le_refl_nat (FINSEQ_1.len_isNatural hoc.1))).2

/-- `MSSCYC_1:15` (`Th15`) — for directed non-empty `c1, c2`,
    `(vertex-seq c1).(len c1 + 1) = (vertex-seq c2).1` iff `c1 ^ c2` is a directed non-empty `Chain of G`. -/
theorem th15 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c1 c2 : TarskiSet.{u}}
    (hc1 : GRAPH_1.isChain G c1) (hd1 : isDirected G c1) (hne1 : c1 ≠ ∅)
    (hc2 : GRAPH_1.isChain G c2) (hd2 : isDirected G c2) (hne2 : c2 ≠ ∅) :
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c1) (XCMPLX_0.add (FINSEQ_1.len c1) FUNCT_3.one) =
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c2) FUNCT_3.one ↔
      GRAPH_1.isChain G (FINSEQ_1.concat c1 c2) ∧ isDirected G (FINSEQ_1.concat c1 c2) ∧
      FINSEQ_1.concat c1 c2 ≠ ∅ := by
  have hl1 := FINSEQ_1.len_isNatural hc1.1
  have hl2 := FINSEQ_1.len_isNatural hc2.1
  have h1l1 : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c1) := (FINSEQ_1.th20 hc1.1).mp hne1
  have h1l2 : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c2) := (FINSEQ_1.th20 hc2.1).mp hne2
  have hspec1 := GRAPH_2.orientedVertexSeq_spec hG hc1 hd1 hne1
  have hspec2 := GRAPH_2.orientedVertexSeq_spec hG hc2 hd2 hne2
  have hcat_fs : FINSEQ_1.isFinSequence (FINSEQ_1.concat c1 c2) :=
    FINSEQ_1.concat_isFinSequence hc1.1 hc2.1
  have hcat_len : FINSEQ_1.len (FINSEQ_1.concat c1 c2) =
      XCMPLX_0.add (FINSEQ_1.len c1) (FINSEQ_1.len c2) :=
    FINSEQ_1.th22 hc1.1 hc2.1
  constructor
  · intro heq
    have hcat_of : FINSEQ_1.isFinSequenceOf G.carrier' (FINSEQ_1.concat c1 c2) := by
      have ⟨h1of, _⟩ := def1.mp hc1
      have ⟨h2of, _⟩ := def1.mp hc2
      refine ⟨hcat_fs, ?_⟩
      rw [FINSEQ_1.th31 hc1.1 hc2.1]
      exact XBOOLE_1.th8 h1of.2 h2of.2
    let p := GRAPH_2.glue (GRAPH_2.orientedVertexSeq G c1) (GRAPH_2.orientedVertexSeq G c2)
    have hp_of : FINSEQ_1.isFinSequenceOf G.carrier p :=
      GRAPH_2.glue_isFinSequenceOf hspec1.1.1 hspec2.1.1
    have hp_len : FINSEQ_1.len p =
        XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.concat c1 c2)) FUNCT_3.one := by
      have hgl := GRAPH_2.th13 hspec1.1.1.1 hspec2.1.1.1
        (orientedVertexSeq_nonEmpty hG hc2 hd2 hne2)
      rw [hspec1.1.2.1, hspec2.1.2.1] at hgl
      have hlp := FINSEQ_1.len_isNatural hp_of.1
      have hsum : XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len c1) FUNCT_3.one)
            (XCMPLX_0.add (FINSEQ_1.len c2) FUNCT_3.one) =
          XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len c1) (FINSEQ_1.len c2)) FUNCT_3.one)
            FUNCT_3.one := by
        rw [add_assoc_nat hl1 one_isNat (NAT_1.add_isNatural hl2 one_isNat),
            ← add_assoc_nat one_isNat hl2 one_isNat,
            add_comm_nat one_isNat hl2,
            add_assoc_nat hl2 one_isNat one_isNat,
            ← add_assoc_nat hl1 hl2 two_isNat,
            ← add_assoc_nat (NAT_1.add_isNatural hl1 hl2) one_isNat one_isNat]
      rw [hsum] at hgl
      rw [hcat_len]
      exact add_cancel_right_nat hlp (NAT_1.add_isNatural (NAT_1.add_isNatural hl1 hl2) one_isNat)
        one_isNat hgl
    have hp_vs : GRAPH_2.isVertexSeqOf G p (FINSEQ_1.concat c1 c2) := by
      refine ⟨hp_of, hp_len, fun n hn h1n hnc => ?_⟩
      by_cases hn1 : XXREAL_0.le n (FINSEQ_1.len c1)
      · have hndom : n ∈ RELAT_1.dom c1 := FINSEQ_1.def3 hc1.1 ▸ (seg_iff hn).mpr ⟨h1n, hn1⟩
        have hcat_n : FUNCT_1.apply (FINSEQ_1.concat c1 c2) n = FUNCT_1.apply c1 n :=
          (FINSEQ_1.def7 hc1.1 hc2.1).2.1 n hndom
        have hpn : FUNCT_1.apply p n = FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c1) n :=
          GRAPH_2.th14 hspec1.1.1.1 hn h1n
            (hspec1.1.2.1 ▸ le_trans_nat hn hl1 (NAT_1.add_isNatural hl1 one_isNat) hn1
              (le_add_right_nat hl1 one_isNat))
        have hpn1 : FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c1) (XCMPLX_0.add n FUNCT_3.one) :=
          GRAPH_2.th14 hspec1.1.1.1 (NAT_1.add_isNatural hn one_isNat) (one_le_add_one hn)
            (hspec1.1.2.1 ▸ add_le_right_nat hn hl1 one_isNat hn1)
        rw [hcat_n, hpn, hpn1]
        exact hspec1.1.2.2 n hn h1n hn1
      · have hlt : XXREAL_0.lt (FINSEQ_1.len c1) n :=
          ⟨(le_total_nat hl1 hn).resolve_right hn1, fun h => hn1 (h ▸ le_refl_nat hl1)⟩
        obtain ⟨k, hkN, h1k, hkl2, hnk⟩ :
            ∃ k, ORDINAL1.isNatural k ∧ XXREAL_0.le FUNCT_3.one k ∧
              XXREAL_0.le k (FINSEQ_1.len c2) ∧ n = XCMPLX_0.add (FINSEQ_1.len c1) k := by
          obtain ⟨j, hjN, hne⟩ := NAT_1.th10 hl1 hn hlt.1
          have hj0 : j ≠ ∅ := fun h => hlt.2 (hne.trans (h ▸ add_zero_nat hl1)).symm
          have h1j : XXREAL_0.le FUNCT_3.one j := by
            have h := (add_one_le_iff_lt zero_isNat hjN).mpr ⟨zero_le_nat hjN, fun h => hj0 h.symm⟩
            rwa [zero_add_nat one_isNat] at h
          have hjl2 : XXREAL_0.le j (FINSEQ_1.len c2) := by
            rw [hcat_len, hne] at hnc
            rw [add_comm_nat hl1 hjN, add_comm_nat hl1 hl2] at hnc
            exact add_le_cancel_right_nat hjN hl2 hl1 hnc
          exact ⟨j, hjN, h1j, hjl2, hne⟩
        have hkdom : k ∈ RELAT_1.dom c2 := FINSEQ_1.def3 hc2.1 ▸ (seg_iff hkN).mpr ⟨h1k, hkl2⟩
        have hcat_n : FUNCT_1.apply (FINSEQ_1.concat c1 c2) n = FUNCT_1.apply c2 k := by
          rw [hnk]; exact (FINSEQ_1.def7 hc1.1 hc2.1).2.2 k hkdom
        have hpn1 : FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c2) (XCMPLX_0.add k FUNCT_3.one) := by
          have hklt : XXREAL_0.lt k (FINSEQ_1.len (GRAPH_2.orientedVertexSeq G c2)) := by
            rw [hspec2.1.2.1]
            exact (NAT_1.th13 hkN hl2).mpr hkl2
          have h := GRAPH_2.th15 hspec1.1.1.1 hspec2.1.1.1 hkN h1k hklt
          rw [hspec1.1.2.1, add_assoc_nat hl1 one_isNat hkN,
              add_comm_nat one_isNat hkN, ← add_assoc_nat hl1 hkN one_isNat, ← hnk] at h
          exact h
        have hpn : FUNCT_1.apply p n = FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c2) k := by
          by_cases hk1 : k = FUNCT_3.one
          · rw [hnk, hk1]
            have h := GRAPH_2.th14 (q := GRAPH_2.orientedVertexSeq G c2) hspec1.1.1.1
              (NAT_1.add_isNatural hl1 one_isNat) (one_le_add_one hl1)
              (by rw [hspec1.1.2.1]; exact le_refl_nat (NAT_1.add_isNatural hl1 one_isNat))
            exact h.trans heq
          · obtain ⟨j, hjN, hkj⟩ := NAT_1.th10 one_isNat hkN h1k
            have hj0 : j ≠ ∅ := fun h => hk1 (hkj.trans (by rw [h, add_zero_nat one_isNat]))
            have h1j : XXREAL_0.le FUNCT_3.one j := by
              have h := (add_one_le_iff_lt zero_isNat hjN).mpr ⟨zero_le_nat hjN, fun h => hj0 h.symm⟩
              rwa [zero_add_nat one_isNat] at h
            have hjlt : XXREAL_0.lt j (FINSEQ_1.len (GRAPH_2.orientedVertexSeq G c2)) := by
              rw [hspec2.1.2.1]
              have hj_le_l2 : XXREAL_0.le j (FINSEQ_1.len c2) := by
                have hjl1 : XXREAL_0.le j (XCMPLX_0.add FUNCT_3.one j) := by
                  rw [add_comm_nat one_isNat hjN]; exact le_add_right_nat hjN one_isNat
                exact le_trans_nat hjN hkN hl2 (hkj ▸ hjl1) hkl2
              exact (NAT_1.th13 hjN hl2).mpr hj_le_l2
            have h := GRAPH_2.th15 hspec1.1.1.1 hspec2.1.1.1 hjN h1j hjlt
            rw [hspec1.1.2.1, add_assoc_nat hl1 one_isNat hjN, ← hkj, ← hnk] at h
            rw [add_comm_nat hjN one_isNat, ← hkj] at h
            exact h
        rw [hcat_n, hpn, hpn1]
        exact hspec2.1.2.2 k hkN h1k hkl2
    have hcat_chain : GRAPH_1.isChain G (FINSEQ_1.concat c1 c2) :=
      def1.mpr ⟨hcat_of, p, hp_of, hp_vs⟩
    have hcat_dir : isDirected G (FINSEQ_1.concat c1 c2) := by
      intro n hn hn1
      have hnN := FINSEQ_1.seg_subset_NAT _ n hn
      have ⟨h1n, _⟩ := (seg_iff hnN).mp hn
      have ⟨_, hn1c⟩ := (seg_iff (NAT_1.add_isNatural hnN one_isNat)).mp hn1
      by_cases h1 : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len c1)
      · have hnl1 : XXREAL_0.le n (FINSEQ_1.len c1) :=
          le_trans_nat hnN (NAT_1.add_isNatural hnN one_isNat) hl1 (le_add_right_nat hnN one_isNat) h1
        rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.1 n (FINSEQ_1.def3 hc1.1 ▸ (seg_iff hnN).mpr ⟨h1n, hnl1⟩),
            (FINSEQ_1.def7 hc1.1 hc2.1).2.1 (XCMPLX_0.add n FUNCT_3.one)
              (FINSEQ_1.def3 hc1.1 ▸ (seg_iff (NAT_1.add_isNatural hnN one_isNat)).mpr ⟨one_le_add_one hnN, h1⟩)]
        exact hd1 n ((seg_iff hnN).mpr ⟨h1n, hnl1⟩)
          ((seg_iff (NAT_1.add_isNatural hnN one_isNat)).mpr ⟨one_le_add_one hnN, h1⟩)
      · by_cases h2 : n = FINSEQ_1.len c1
        · subst h2
          have h1d2 : FUNCT_3.one ∈ RELAT_1.dom c2 :=
            FINSEQ_1.def3 hc2.1 ▸ (seg_iff one_isNat).mpr ⟨le_refl_nat one_isNat, h1l2⟩
          rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.1 (FINSEQ_1.len c1)
                (FINSEQ_1.def3 hc1.1 ▸ (seg_iff hl1).mpr ⟨h1l1, le_refl_nat hl1⟩),
              (FINSEQ_1.def7 hc1.1 hc2.1).2.2 FUNCT_3.one h1d2]
          exact hspec2.2.symm.trans (heq.symm.trans (th14 hG hc1 hd1 hne1))
        · have hl1_lt_n : XXREAL_0.lt (FINSEQ_1.len c1) n := by
            have hle : XXREAL_0.le (FINSEQ_1.len c1) n := by
              have hlt : XXREAL_0.lt (FINSEQ_1.len c1) (XCMPLX_0.add n FUNCT_3.one) :=
                ⟨(le_total_nat hl1 (NAT_1.add_isNatural hnN one_isNat)).resolve_right h1,
                 fun he => h1 (he ▸ le_refl_nat hl1)⟩
              exact (NAT_1.th13 hl1 hnN).mp hlt
            exact ⟨hle, fun he => h2 he.symm⟩
          obtain ⟨j, hjN, hne⟩ := NAT_1.th10 hl1 hnN hl1_lt_n.1
          have hj0 : j ≠ ∅ := fun h => hl1_lt_n.2 (hne.trans (h ▸ add_zero_nat hl1)).symm
          have h1j : XXREAL_0.le FUNCT_3.one j := by
            have h := (add_one_le_iff_lt zero_isNat hjN).mpr ⟨zero_le_nat hjN, fun h => hj0 h.symm⟩
            rwa [zero_add_nat one_isNat] at h
          have hj1l2 : XXREAL_0.le (XCMPLX_0.add j FUNCT_3.one) (FINSEQ_1.len c2) := by
            rw [hcat_len, hne, add_assoc_nat hl1 hjN one_isNat,
                add_comm_nat hl1 (NAT_1.add_isNatural hjN one_isNat), add_comm_nat hl1 hl2] at hn1c
            exact add_le_cancel_right_nat (NAT_1.add_isNatural hjN one_isNat) hl2 hl1 hn1c
          have hjl2 : XXREAL_0.le j (FINSEQ_1.len c2) :=
            le_trans_nat hjN (NAT_1.add_isNatural hjN one_isNat) hl2 (le_add_right_nat hjN one_isNat) hj1l2
          rw [hne, add_assoc_nat hl1 hjN one_isNat,
              (FINSEQ_1.def7 hc1.1 hc2.1).2.2 j (FINSEQ_1.def3 hc2.1 ▸ (seg_iff hjN).mpr ⟨h1j, hjl2⟩),
              (FINSEQ_1.def7 hc1.1 hc2.1).2.2 (XCMPLX_0.add j FUNCT_3.one)
                (FINSEQ_1.def3 hc2.1 ▸ (seg_iff (NAT_1.add_isNatural hjN one_isNat)).mpr ⟨one_le_add_one hjN, hj1l2⟩)]
          exact hd2 j ((seg_iff hjN).mpr ⟨h1j, hjl2⟩)
            ((seg_iff (NAT_1.add_isNatural hjN one_isNat)).mpr ⟨one_le_add_one hjN, hj1l2⟩)
    have hcat_ne : FINSEQ_1.concat c1 c2 ≠ ∅ :=
      (FINSEQ_1.th20 hcat_fs).mpr
        (hcat_len ▸ le_trans_nat one_isNat hl1 (NAT_1.add_isNatural hl1 hl2) h1l1 (le_add_right_nat hl1 hl2))
    exact ⟨hcat_chain, hcat_dir, hcat_ne⟩
  · rintro ⟨_, hcat_dir, _⟩
    have hl1_seg : FINSEQ_1.len c1 ∈ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.concat c1 c2)) :=
      (seg_iff hl1).mpr ⟨h1l1, hcat_len ▸ le_add_right_nat hl1 hl2⟩
    have hl1_1_seg : XCMPLX_0.add (FINSEQ_1.len c1) FUNCT_3.one ∈
        FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.concat c1 c2)) := by
      refine (seg_iff (NAT_1.add_isNatural hl1 one_isNat)).mpr ⟨one_le_add_one hl1, ?_⟩
      rw [hcat_len, add_comm_nat hl1 one_isNat, add_comm_nat hl1 hl2]
      exact add_le_right_nat one_isNat hl2 hl1 h1l2
    have hdir := hcat_dir (FINSEQ_1.len c1) hl1_seg hl1_1_seg
    rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.1 (FINSEQ_1.len c1)
          (FINSEQ_1.def3 hc1.1 ▸ (seg_iff hl1).mpr ⟨h1l1, le_refl_nat hl1⟩),
        (FINSEQ_1.def7 hc1.1 hc2.1).2.2 FUNCT_3.one
          (FINSEQ_1.def3 hc2.1 ▸ (seg_iff one_isNat).mpr ⟨le_refl_nat one_isNat, h1l2⟩)] at hdir
    exact (th14 hG hc1 hd1 hne1).trans (hdir.symm.trans hspec2.2.symm)

/-- `MSSCYC_1:16` (`Th16`) — for directed non-empty `c = c1 ^ c2`,
    `(vertex-seq c).1 = (vertex-seq c1).1` and `(vertex-seq c).(len c + 1) = (vertex-seq c2).(len c2 + 1)`. -/
theorem th16 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c c1 c2 : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hd : isDirected G c) (hne : c ≠ ∅)
    (hc1 : GRAPH_1.isChain G c1) (hd1 : isDirected G c1) (hne1 : c1 ≠ ∅)
    (hc2 : GRAPH_1.isChain G c2) (hd2 : isDirected G c2) (hne2 : c2 ≠ ∅)
    (heq : c = FINSEQ_1.concat c1 c2) :
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) FUNCT_3.one =
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c1) FUNCT_3.one ∧
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) =
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c2) (XCMPLX_0.add (FINSEQ_1.len c2) FUNCT_3.one) := by
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hc hd hne
  have hspec1 := GRAPH_2.orientedVertexSeq_spec hG hc1 hd1 hne1
  have h1d1 : FUNCT_3.one ∈ RELAT_1.dom c1 :=
    FINSEQ_1.def3 hc1.1 ▸ (seg_iff one_isNat).mpr ⟨le_refl_nat one_isNat, (FINSEQ_1.th20 hc1.1).mp hne1⟩
  have hl2d2 : FINSEQ_1.len c2 ∈ RELAT_1.dom c2 :=
    FINSEQ_1.def3 hc2.1 ▸ (seg_iff (FINSEQ_1.len_isNatural hc2.1)).mpr
      ⟨(FINSEQ_1.th20 hc2.1).mp hne2, le_refl_nat (FINSEQ_1.len_isNatural hc2.1)⟩
  constructor
  · rw [hspec.2, hspec1.2, heq, (FINSEQ_1.def7 hc1.1 hc2.1).2.1 FUNCT_3.one h1d1]
  · rw [th14 hG hc hd hne, th14 hG hc2 hd2 hne2, heq,
        FINSEQ_1.th22 hc1.1 hc2.1, (FINSEQ_1.def7 hc1.1 hc2.1).2.2 (FINSEQ_1.len c2) hl2d2]

/-- `MSSCYC_1:17` (`Th17`) — if `oc` is a cyclic directed non-empty `Chain of G`,
    then `(vertex-seq oc).1 = (vertex-seq oc).(len oc + 1)`. -/
theorem th17 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {oc : TarskiSet.{u}}
    (hoc : GRAPH_1.isChain G oc) (hd : isDirected G oc) (hne : oc ≠ ∅) (hcyc : isCyclic G oc) :
    FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) FUNCT_3.one =
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G oc) (XCMPLX_0.add (FINSEQ_1.len oc) FUNCT_3.one) := by
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hoc hd hne
  rw [← hspec.1.2.1]
  exact th6 hG hoc hspec.1.1 hcyc hspec.1

/-- `MSSCYC_1:18` (`Th18`) — if `c` is a cyclic directed non-empty `Chain of G`, then for every
    natural `n`, there exists a directed `Chain of G` `ch` with `len ch = n` and `ch ^ c`
    a directed non-empty `Chain of G`. -/
theorem th18 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hd : isDirected G c) (hne : c ≠ ∅) (hcyc : isCyclic G c)
    (hn : ORDINAL1.isNatural n) :
    ∃ ch, GRAPH_1.isChain G ch ∧ isDirected G ch ∧ FINSEQ_1.len ch = n ∧
      GRAPH_1.isChain G (FINSEQ_1.concat ch c) ∧ isDirected G (FINSEQ_1.concat ch c) ∧
      FINSEQ_1.concat ch c ≠ ∅ := by
  have ⟨hc_of, _⟩ := def1.mp hc
  have hlc := FINSEQ_1.len_isNatural hc.1
  have h1lc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c) := (FINSEQ_1.th20 hc.1).mp hne
  let Z : TarskiSet.{u} → Prop := fun k =>
    ∃ ch, GRAPH_1.isChain G ch ∧ isDirected G ch ∧ RELAT_1.rng ch ⊆ RELAT_1.rng c ∧
      FINSEQ_1.len ch = k ∧ GRAPH_1.isChain G (FINSEQ_1.concat ch c) ∧
      isDirected G (FINSEQ_1.concat ch c) ∧ FINSEQ_1.concat ch c ≠ ∅
  have hZ0 : Z (∅ : TarskiSet.{u}) := by
    refine ⟨∅, empty_isChain hG, empty_isOrientedChain G, ?_, len_empty_eq, ?_, ?_, ?_⟩
    · rw [RELAT_1.th38.2]; exact fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)
    · rw [(FINSEQ_1.th34 hc.1).2]; exact hc
    · rw [(FINSEQ_1.th34 hc.1).2]; exact hd
    · rw [(FINSEQ_1.th34 hc.1).2]; exact hne
  have hZstep : ∀ k, ORDINAL1.isNatural k → Z k → Z (XCMPLX_0.add k FUNCT_3.one) := by
    intro k hk ⟨ch, hch_c, hch_d, hch_rng, hch_len, hcat_c, hcat_d, hcat_ne⟩
    have hclc_rng : FUNCT_1.apply c (FINSEQ_1.len c) ∈ RELAT_1.rng c :=
      (FUNCT_1.def3 hc.1.1.2).mpr
        ⟨FINSEQ_1.len c, FINSEQ_1.def3 hc.1 ▸ (seg_iff hlc).mpr ⟨h1lc, le_refl_nat hlc⟩, rfl⟩
    have hclc_E : FUNCT_1.apply c (FINSEQ_1.len c) ∈ G.carrier' := hc_of.2 _ hclc_rng
    let ch9 := FINSEQ_1.singletonSeq (FUNCT_1.apply c (FINSEQ_1.len c))
    have ⟨hch9_c, hch9_d⟩ := th5 hG hclc_E
    have hch9_ne : ch9 ≠ ∅ := singleton_ne_empty _
    have hch9_len : FINSEQ_1.len ch9 = FUNCT_3.one := len_singleton _
    have hch9_rng : RELAT_1.rng ch9 ⊆ RELAT_1.rng c := by
      rw [((FINSEQ_1.th38 hch9_c.1).mp rfl).2]
      exact ZFMISC_1.th31.mpr hclc_rng
    have hch9_end : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G ch9)
        (XCMPLX_0.add (FINSEQ_1.len ch9) FUNCT_3.one) =
        FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) FUNCT_3.one := by
      rw [th7 hG hclc_E hch9_c hch9_d rfl, hch9_len, (pairSeq_props _ _).2.2,
          ← th14 hG hc hd hne, ← th17 hG hc hd hne hcyc]
    by_cases hk0 : k = ∅
    · have hcat9 := (th15 hG hch9_c hch9_d hch9_ne hc hd hne).mp hch9_end
      exact ⟨ch9, hch9_c, hch9_d, hch9_rng, by rw [hch9_len, hk0, zero_add_nat one_isNat],
        hcat9.1, hcat9.2.1, hcat9.2.2⟩
    · have hch_ne : ch ≠ ∅ := fun h => hk0 (hch_len.symm.trans (h ▸ len_empty_eq))
      have h1_dch : FUNCT_3.one ∈ RELAT_1.dom ch :=
        FINSEQ_1.def3 hch_c.1 ▸ (seg_iff one_isNat).mpr
          ⟨le_refl_nat one_isNat, (FINSEQ_1.th20 hch_c.1).mp hch_ne⟩
      have hch1_rng : FUNCT_1.apply ch FUNCT_3.one ∈ RELAT_1.rng c :=
        hch_rng _ ((FUNCT_1.def3 hch_c.1.1.2).mpr ⟨FUNCT_3.one, h1_dch, rfl⟩)
      rcases (FUNCT_1.def3 hc.1.1.2).mp hch1_rng with ⟨i, hi_dom, hci_eq⟩
      have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ hi_dom
      have hiN := FINSEQ_1.seg_subset_NAT _ i hi_seg
      have ⟨h1i, hilc⟩ := (seg_iff hiN).mp hi_seg
      have hspec_c := GRAPH_2.orientedVertexSeq_spec hG hc hd hne
      have hspec_ch := GRAPH_2.orientedVertexSeq_spec hG hch_c hch_d hch_ne
      have hch_end : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G ch)
          (XCMPLX_0.add (FINSEQ_1.len ch) FUNCT_3.one) =
          FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) FUNCT_3.one :=
        (th15 hG hch_c hch_d hch_ne hc hd hne).mpr ⟨hcat_c, hcat_d, hcat_ne⟩
      by_cases hi1 : i = FUNCT_3.one
      · have hlink : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G ch9)
            (XCMPLX_0.add (FINSEQ_1.len ch9) FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G ch) FUNCT_3.one := by
          rw [hch9_end, hspec_c.2, ← hi1, ← hci_eq, ← hspec_ch.2, hi1]
        have ⟨hch1_c, hch1_d, hch1_ne⟩ := (th15 hG hch9_c hch9_d hch9_ne hch_c hch_d hch_ne).mp hlink
        have hch1_len : FINSEQ_1.len (FINSEQ_1.concat ch9 ch) = XCMPLX_0.add k FUNCT_3.one := by
          rw [FINSEQ_1.th22 hch9_c.1 hch_c.1, hch9_len, hch_len, add_comm_nat one_isNat hk]
        have hch1_rng : RELAT_1.rng (FINSEQ_1.concat ch9 ch) ⊆ RELAT_1.rng c := by
          rw [FINSEQ_1.th31 hch9_c.1 hch_c.1]
          exact XBOOLE_1.th8 hch9_rng hch_rng
        have hch1_end : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G (FINSEQ_1.concat ch9 ch))
            (XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.concat ch9 ch)) FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) FUNCT_3.one := by
          rw [(th16 hG hch1_c hch1_d hch1_ne hch9_c hch9_d hch9_ne hch_c hch_d hch_ne rfl).2, hch_end]
        have ⟨hc1c, hc1d, hc1ne⟩ := (th15 hG hch1_c hch1_d hch1_ne hc hd hne).mp hch1_end
        exact ⟨FINSEQ_1.concat ch9 ch, hch1_c, hch1_d, hch1_rng, hch1_len, hc1c, hc1d, hc1ne⟩
      · have h1lti : XXREAL_0.lt FUNCT_3.one i := ⟨h1i, fun h => hi1 h.symm⟩
        have h2lei : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) i :=
          (add_one_le_iff_lt one_isNat hiN).mpr h1lti
        obtain ⟨j, hjN, h1j, hjlt, hij⟩ := (GRAPH_2.th1 one_isNat hiN hlc).mp ⟨h2lei, hilc⟩
        have hj_dom : j ∈ RELAT_1.dom c :=
          FINSEQ_1.def3 hc.1 ▸ (seg_iff hjN).mpr ⟨h1j, hjlt.1⟩
        have hcj_rng : FUNCT_1.apply c j ∈ RELAT_1.rng c :=
          (FUNCT_1.def3 hc.1.1.2).mpr ⟨j, hj_dom, rfl⟩
        have hcj_E : FUNCT_1.apply c j ∈ G.carrier' := hc_of.2 _ hcj_rng
        let chj := FINSEQ_1.singletonSeq (FUNCT_1.apply c j)
        have ⟨hchj_c, hchj_d⟩ := th5 hG hcj_E
        have hchj_ne : chj ≠ ∅ := singleton_ne_empty _
        have hchj_len : FINSEQ_1.len chj = FUNCT_3.one := len_singleton _
        have hchj_rng : RELAT_1.rng chj ⊆ RELAT_1.rng c := by
          rw [((FINSEQ_1.th38 hchj_c.1).mp rfl).2]
          exact ZFMISC_1.th31.mpr hcj_rng
        have hlink : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G chj)
            (XCMPLX_0.add (FINSEQ_1.len chj) FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G ch) FUNCT_3.one := by
          rw [th7 hG hcj_E hchj_c hchj_d rfl, hchj_len, (pairSeq_props _ _).2.2]
          have hdir := hd j ((seg_iff hjN).mpr ⟨h1j, hjlt.1⟩) (hij ▸ hi_seg)
          rw [← hdir, ← hij, ← hci_eq, ← hspec_ch.2]
        have ⟨hch1_c, hch1_d, hch1_ne⟩ := (th15 hG hchj_c hchj_d hchj_ne hch_c hch_d hch_ne).mp hlink
        have hch1_len : FINSEQ_1.len (FINSEQ_1.concat chj ch) = XCMPLX_0.add k FUNCT_3.one := by
          rw [FINSEQ_1.th22 hchj_c.1 hch_c.1, hchj_len, hch_len, add_comm_nat one_isNat hk]
        have hch1_rng : RELAT_1.rng (FINSEQ_1.concat chj ch) ⊆ RELAT_1.rng c := by
          rw [FINSEQ_1.th31 hchj_c.1 hch_c.1]
          exact XBOOLE_1.th8 hchj_rng hch_rng
        have hch1_end : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G (FINSEQ_1.concat chj ch))
            (XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.concat chj ch)) FUNCT_3.one) =
            FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) FUNCT_3.one := by
          rw [(th16 hG hch1_c hch1_d hch1_ne hchj_c hchj_d hchj_ne hch_c hch_d hch_ne rfl).2, hch_end]
        have ⟨hc1c, hc1d, hc1ne⟩ := (th15 hG hch1_c hch1_d hch1_ne hc hd hne).mp hch1_end
        exact ⟨FINSEQ_1.concat chj ch, hch1_c, hch1_d, hch1_rng, hch1_len, hc1c, hc1d, hc1ne⟩
  rcases NAT_1.sch_Ind Z hZ0 hZstep n hn with ⟨ch, hch_c, hch_d, _, hch_len, hc1, hc2, hc3⟩
  exact ⟨ch, hch_c, hch_d, hch_len, hc1, hc2, hc3⟩

/-- `MSSCYC_1:def 3` (`Def3`) — `G is directed_cycle-less`. -/
def isDirectedCycleLess (G : GRAPH_1.MultiGraphStruct.{u}) : Prop :=
  ∀ dc, GRAPH_1.isChain G dc → isDirected G dc → dc ≠ ∅ → ¬ isCyclic G dc

/-- Antonym `G is with_directed_cycle` for `G is directed_cycle-less`. -/
abbrev isWithDirectedCycle (G : GRAPH_1.MultiGraphStruct.{u}) : Prop :=
  ¬ isDirectedCycleLess G

/-- Cluster registration: `void -> directed_cycle-less for Graph`. -/
theorem void_isDirectedCycleLess {G : GRAPH_1.MultiGraphStruct.{u}}
    (hv : STRUCT_0.isVoid G.toTwoSorted) : isDirectedCycleLess G := by
  intro dc hdc _ hne _
  have ⟨hdc_of, _⟩ := def1.mp hdc
  have h1d : FUNCT_3.one ∈ RELAT_1.dom dc :=
    FINSEQ_1.def3 hdc_of.1 ▸ (seg_iff one_isNat).mpr
      ⟨le_refl_nat one_isNat, (FINSEQ_1.th20 hdc_of.1).mp hne⟩
  have hmem : FUNCT_1.apply dc FUNCT_3.one ∈ G.carrier' :=
    hdc_of.2 _ ((FUNCT_1.def3 hdc_of.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩)
  exact (XBOOLE_0.empty_iff _).mp (hv ▸ hmem)

/-- `MSSCYC_1:def 4` (`Def4`) — `G is well-founded`. -/
def isWellFounded (G : GRAPH_1.MultiGraphStruct.{u}) : Prop :=
  ∀ v, v ∈ G.carrier → ∃ n, ORDINAL1.isNatural n ∧
    ∀ c, GRAPH_1.isChain G c → isDirected G c → c ≠ ∅ →
      FUNCT_1.apply (GRAPH_2.orientedVertexSeq G c) (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) = v →
      XXREAL_0.le (FINSEQ_1.len c) n

/-- Cluster registration: for a void graph `G`, every `Chain of G` is empty. -/
theorem void_chain_empty {G : GRAPH_1.MultiGraphStruct.{u}}
    (hv : STRUCT_0.isVoid G.toTwoSorted) {c : TarskiSet.{u}} (hc : GRAPH_1.isChain G c) :
    c = ∅ :=
  Classical.byContradiction fun hne => by
    have ⟨hc_of, _⟩ := def1.mp hc
    have h1d : FUNCT_3.one ∈ RELAT_1.dom c :=
      FINSEQ_1.def3 hc_of.1 ▸ (seg_iff one_isNat).mpr
        ⟨le_refl_nat one_isNat, (FINSEQ_1.th20 hc_of.1).mp hne⟩
    exact (XBOOLE_0.empty_iff _).mp (hv ▸ hc_of.2 _ ((FUNCT_1.def3 hc_of.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩))

/-- Cluster registration: `void -> well-founded for Graph`. -/
theorem void_isWellFounded {G : GRAPH_1.MultiGraphStruct.{u}}
    (hv : STRUCT_0.isVoid G.toTwoSorted) : isWellFounded G := fun _ _ =>
  ⟨∅, zero_isNat, fun _ hc _ hne _ => False.elim (hne (void_chain_empty hv hc))⟩

/-- Cluster registration: `non well-founded -> non void for Graph`. -/
theorem nonWellFounded_nonVoid {G : GRAPH_1.MultiGraphStruct.{u}}
    (hnwf : ¬ isWellFounded G) : STRUCT_0.isNonVoid G.toTwoSorted :=
  fun hv => hnwf (void_isWellFounded hv)

/-- Cluster registration: `well-founded for Graph`. -/
theorem exists_wellFounded_Graph :
    ∃ G : GRAPH_1.MultiGraphStruct.{u}, GRAPH_1.isGraph G ∧ isWellFounded G := by
  obtain ⟨G, hG, hv⟩ := exists_void_Graph
  exact ⟨G, hG, void_isWellFounded hv⟩

/-- Cluster registration: `well-founded -> directed_cycle-less for Graph`. -/
theorem wellFounded_isDirectedCycleLess {G : GRAPH_1.MultiGraphStruct.{u}}
    (hG : GRAPH_1.isGraph G) (hwf : isWellFounded G) : isDirectedCycleLess G := by
  intro dc hdc hd hne hcyc
  have hspec := GRAPH_2.orientedVertexSeq_spec hG hdc hd hne
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (GRAPH_2.orientedVertexSeq G dc) :=
    FINSEQ_1.def3 hspec.1.1.1 ▸ (seg_iff one_isNat).mpr
      ⟨le_refl_nat one_isNat, hspec.1.2.1 ▸ one_le_add_one (FINSEQ_1.len_isNatural hdc.1)⟩
  let v := FUNCT_1.apply (GRAPH_2.orientedVertexSeq G dc) FUNCT_3.one
  have hv : v ∈ G.carrier :=
    hspec.1.1.2 _ ((FUNCT_1.def3 hspec.1.1.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩)
  obtain ⟨n, hn, hbound⟩ := hwf v hv
  obtain ⟨ch, hch_c, hch_d, hch_len, hcc_c, hcc_d, hcc_ne⟩ :=
    th18 hG hdc hd hne hcyc (NAT_1.add_isNatural hn one_isNat)
  have hch_ne : ch ≠ ∅ :=
    (FINSEQ_1.th20 hch_c.1).mpr (hch_len ▸ one_le_add_one hn)
  have hcc_end : FUNCT_1.apply (GRAPH_2.orientedVertexSeq G (FINSEQ_1.concat ch dc))
      (XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.concat ch dc)) FUNCT_3.one) = v := by
    rw [(th16 hG hcc_c hcc_d hcc_ne hch_c hch_d hch_ne hdc hd hne rfl).2,
        ← th17 hG hdc hd hne hcyc]
  have hle_n := hbound (FINSEQ_1.concat ch dc) hcc_c hcc_d hcc_ne hcc_end
  have hcc_len : FINSEQ_1.len (FINSEQ_1.concat ch dc) =
      XCMPLX_0.add (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len dc) := by
    rw [FINSEQ_1.th22 hch_c.1 hdc.1, hch_len]
  have hn1_le : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len (FINSEQ_1.concat ch dc)) :=
    hcc_len ▸ le_add_right_nat (NAT_1.add_isNatural hn one_isNat) (FINSEQ_1.len_isNatural hdc.1)
  have hn1_le_n : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) n :=
    le_trans_nat (NAT_1.add_isNatural hn one_isNat) (FINSEQ_1.len_isNatural hcc_c.1) hn hn1_le hle_n
  exact ((add_one_le_iff_lt hn hn).mp hn1_le_n).2 rfl

/-- Cluster registration: `non well-founded for Graph`. -/
theorem exists_nonWellFounded_Graph :
    ∃ G : GRAPH_1.MultiGraphStruct.{u}, GRAPH_1.isGraph G ∧ ¬ isWellFounded G := by
  let one : TarskiSet.{u} := FUNCT_3.one
  let V : TarskiSet.{u} := TARSKI.singleton one
  let E : TarskiSet.{u} := TARSKI.singleton one
  have h1V : one ∈ V := (TARSKI.def1 one one).mpr rfl
  let S : TarskiSet.{u} := FUNCOP_1.mapsTo E one
  have hS : FUNCT_2.isFunctionOf S E V := FUNCOP_1.th45 E V one h1V
  let G : GRAPH_1.MultiGraphStruct.{u} :=
    { carrier := V, carrier' := E, Source := S, Target := S, source_fun := hS, target_fun := hS }
  have hG : GRAPH_1.isGraph G := fun h => (XBOOLE_0.empty_iff one).mp (h ▸ h1V)
  have hS1 : FUNCT_1.apply S one = one := FUNCOP_1.th7 h1V
  refine ⟨G, hG, fun hwf => ?_⟩
  have hwdc := wellFounded_isDirectedCycleLess hG hwf
  have ⟨hdc_c, hdc_d⟩ := th5 hG h1V
  have hvs := th4 (G := G) h1V h1V hS1.symm hS1.symm
  have hcyc : isCyclic G (FINSEQ_1.singletonSeq one) :=
    ⟨FINSEQ_1.pairSeq one one, hvs.1, hvs, by
      rw [(pairSeq_props one one).1, (pairSeq_props one one).2.1, (pairSeq_props one one).2.2]⟩
  exact hwdc (FINSEQ_1.singletonSeq one) hdc_c hdc_d (singleton_ne_empty one) hcyc

/-- Cluster registration: `directed_cycle-less for Graph`. -/
theorem exists_directedCycleLess_Graph :
    ∃ G : GRAPH_1.MultiGraphStruct.{u}, GRAPH_1.isGraph G ∧ isDirectedCycleLess G := by
  obtain ⟨G, hG, hwf⟩ := exists_wellFounded_Graph
  exact ⟨G, hG, wellFounded_isDirectedCycleLess hG hwf⟩

/-- `MSSCYC_1:19` (`Th19`) — for a `DecoratedTree` `t`, a `Node of t` `p`, and `k ∈ NAT`,
    `p | k` (`p | Seg k`) is a `Node of t`. -/
theorem th19 {t p k : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hp : TREES_4.isNode t p) (hk : ORDINAL1.isNatural k) :
    TREES_4.isNode t (RELAT_1.restrict p (FINSEQ_1.Seg k)) := by
  have hdom : TREES_1.isTree (RELAT_1.dom t) := ht.2
  have hp_fs : FINSEQ_1.isFinSequence p := (TREES_1.th19 hdom hp).1
  have hres_fs : FINSEQ_1.isFinSequence (RELAT_1.restrict p (FINSEQ_1.Seg k)) :=
    FINSEQ_1.th15 hp_fs hk
  have hsub : RELAT_1.restrict p (FINSEQ_1.Seg k) ⊆ p := RELAT_1.th59
  exact TREES_1.th20 hdom hres_fs hp hsub

/-! ## Some properties of many sorted algebras (`Th20`–`Th27`, `Def5`) -/

private theorem sort_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {v : TarskiSet.{u}} (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hv : v ∈ S.carrier) :
    FUNCT_1.apply A.Sorts v ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hAne ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨v, A.sorts_ms.2.symm ▸ hv, h0.symm⟩)

private theorem ms_nonEmpty_at {I X i : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet I X) (hXne : MSAFREE.isNonEmptyMS X) (hi : i ∈ I) :
    FUNCT_1.apply X i ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hXne ((FUNCT_1.def3 hXms.1.2).mpr ⟨i, hXms.2.symm ▸ hi, h0.symm⟩)

/-- `MSSCYC_1:20` (`Th20`) — if `t` is a non-root `Term of S, X`, then there exists
    an `OperSymbol of S` `o` with `t.{} = [o, the carrier of S]`. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X t : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (ht : MSATERM.isTerm S X t) (hnr : ¬ TREES_9.isRoot t) :
    ∃ o, o ∈ S.carrier' ∧ FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair o S.carrier := by
  rcases MSATERM.th2 hSvoid hXms hXne ht with ⟨s, v, hs, hv, hroot⟩ | hprod
  · have hrt : t = TREES_4.rootTree (TARSKI.pair v s) := MSATERM.th5 hSvoid hXms ht hs hv hroot
    exact False.elim (hnr (hrt ▸ (TREES_4.th3 _).1))
  · rcases (ZFMISC_1.def2 _ _ _).mp hprod with ⟨o, c, ho, hc, heq⟩
    have hcS : c = S.carrier := (TARSKI.def1 S.carrier c).mp hc
    exact ⟨o, ho, hcS ▸ heq⟩

/-- `MSSCYC_1:21` (`Th21`) — if `G` is a `GeneratorSet of A`, `B` is an `MSSubset of A`,
    and `G ⊆ B`, then `B` is a `GeneratorSet of A`. -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {G B : TarskiSet.{u}}
    (hG : MSAFREE.isGeneratorSet hSne A G) (hB : MSUALG_2.isMSSubset A B)
    (hGB : PBOOLE.msSub S.carrier G B) :
    MSAFREE.isGeneratorSet hSne A B := by
  refine ⟨hB, ?_⟩
  have hGenB_sub : PBOOLE.msSub S.carrier B (MSUALG_2.GenMSAlg A B hSne hB).Sorts :=
    MSUALG_2.subset_GenMSAlg A B hSne hB
  have hG_in_GenB : PBOOLE.msSub S.carrier G (MSUALG_2.GenMSAlg A B hSne hB).Sorts :=
    fun i hi => fun x hx => hGenB_sub i hi _ (hGB i hi _ hx)
  have hGenG_sub_GenB : PBOOLE.msSub S.carrier
      (MSUALG_2.GenMSAlg A G hSne hG.1).Sorts (MSUALG_2.GenMSAlg A B hSne hB).Sorts :=
    (MSUALG_2.GenMSAlg_least hSne hG.1 (MSUALG_2.GenMSAlg_isMSSubAlgebra A B hSne hB) hG_in_GenB).1.2
  have hGenB_sub_A : PBOOLE.msSub S.carrier (MSUALG_2.GenMSAlg A B hSne hB).Sorts A.Sorts :=
    (MSUALG_2.GenMSAlg_isMSSubAlgebra A B hSne hB).1.2
  have hGenG_eq : (MSUALG_2.GenMSAlg A G hSne hG.1).Sorts = A.Sorts := congrArg (fun M => M.Sorts) hG.2
  rw [hGenG_eq] at hGenG_sub_GenB
  have hSorts_eq : (MSUALG_2.GenMSAlg A B hSne hB).Sorts = A.Sorts :=
    PBOOLE.th146 (MSUALG_2.GenMSAlg A B hSne hB).sorts_ms A.sorts_ms hGenB_sub_A hGenG_sub_GenB
  have hsub1 := MSUALG_2.GenMSAlg_isMSSubAlgebra A B hSne hB
  have hsub2 : MSUALG_2.isMSSubAlgebra (MSUALG_2.GenMSAlg A B hSne hB) A :=
    MSUALG_2.th8 (MSUALG_2.th5 rfl) hsub1 (hSorts_eq ▸ PBOOLE.msSub_refl _ _)
  exact MSUALG_2.th7 hsub1 hsub2

/-- Cluster registration: for a finitely-generated non-empty `MSAlgebra` `A`,
    there exists a non-empty finite-yielding `GeneratorSet of A`. -/
theorem exists_nonEmpty_finiteYielding_GeneratorSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hfg : MSAFREE2.isFinitelyGenerated hSne A) :
    ∃ H, MSAFREE.isGeneratorSet hSne A H ∧ MSAFREE.isNonEmptyMS H ∧ FINSET_1.isFiniteYielding H := by
  unfold MSAFREE2.isFinitelyGenerated at hfg
  rw [ite_eq_left hSvoid] at hfg
  rcases hfg with ⟨G, hGgen, hGfin⟩
  obtain ⟨B, _, hBmem⟩ := PBOOLE.th134 A.sorts_ms hAne
  let C := PBOOLE.msLambda S.carrier (fun i => TARSKI.singleton (FUNCT_1.apply B i))
  let H := PBOOLE.msUnion S.carrier G C
  have hHms : PBOOLE.isManySortedSet S.carrier H := PBOOLE.msLambda_isManySortedSet _ _
  have hHsub : MSUALG_2.isMSSubset A H := by
    refine ⟨hHms, fun i hi x hx => ?_⟩
    rw [PBOOLE.def4 hi] at hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hxG | hxC
    · exact hGgen.1.2 i hi x hxG
    · rw [PBOOLE.msLambda_apply _ hi] at hxC
      have hxeq : x = FUNCT_1.apply B i := (TARSKI.def1 _ _).mp hxC
      exact hxeq ▸ hBmem i hi
  have hGH : PBOOLE.msSub S.carrier G H := fun i hi x hx => by
    rw [PBOOLE.def4 hi]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
  have hHgen : MSAFREE.isGeneratorSet hSne A H := th21 hSne hSvoid hGgen hHsub hGH
  have hHne : MSAFREE.isNonEmptyMS H := by
    intro h0
    rcases (FUNCT_1.def3 hHms.1.2).mp h0 with ⟨i, hi_dom, hi_eq⟩
    have hi : i ∈ S.carrier := hHms.2 ▸ hi_dom
    have hBi : FUNCT_1.apply B i ∈ FUNCT_1.apply H i := by
      rw [PBOOLE.def4 hi, PBOOLE.msLambda_apply _ hi]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
    exact (XBOOLE_0.empty_iff _).mp (hi_eq ▸ hBi)
  have hHfin : FINSET_1.isFiniteYielding H := by
    intro y hy
    rcases (FUNCT_1.def3 hHms.1.2).mp hy with ⟨i, hi_dom, rfl⟩
    have hi : i ∈ S.carrier := hHms.2 ▸ hi_dom
    rw [PBOOLE.def4 hi, PBOOLE.msLambda_apply _ hi]
    have hGi_rng : FUNCT_1.apply G i ∈ RELAT_1.rng G :=
      (FUNCT_1.def3 hGgen.1.1.1.2).mpr ⟨i, hGgen.1.1.2.symm ▸ hi, rfl⟩
    exact FINSET_1.union_isFinite (hGfin _ hGi_rng) (FINSET_1.singleton_isFinite _)
  exact ⟨H, hHgen, hHne, hHfin⟩

/-- `MSSCYC_1:22` (`Th22`) — if `X` is a non-empty `GeneratorSet of A`, then there exists
    an epimorphism `F` from `FreeMSA X` onto `A`. -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {X : TarskiSet.{u}} (hXgen : MSAFREE.isGeneratorSet hSne A X) (hXne : MSAFREE.isNonEmptyMS X) :
    ∃ F, MSUALG_3.isMSFunOf (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne) A F ∧
      MSUALG_3.isEpimorphism (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne) A F := by
  let FMSA := MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne
  have hFne : MSUALG_1.isNonEmpty FMSA.toManySorted := MSAFREE.FreeMSA_isNonEmpty hSne hSvoid hXgen.1.1 hXne
  have hRev_msf : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeGen S X) A.Sorts (MSAFREE.Reverse S X) := by
    have hR := MSAFREE.Reverse_isManySortedFunctionOf hSvoid hXgen.1.1
    refine ⟨hR.1, fun i hi => ?_⟩
    exact FUNCT_2.th7 (hR.2 i hi) (fun h0 => False.elim (ms_nonEmpty_at hXgen.1.1 hXne hi h0)) (hXgen.1.2 i hi)
  have hfree := MSAFREE.th16 hSne hSvoid hXgen.1.1 hXne
  obtain ⟨h, hh_msf, hh_hom, hh_res⟩ := hfree A hAne (MSAFREE.Reverse S X) hRev_msf
  refine ⟨h, hh_msf, hh_hom, ?_⟩
  let Im := MSUALG_3.Image FMSA A h hSne hh_msf hh_hom hFne hAne
  have hX_in_Im : PBOOLE.msSub S.carrier X Im.Sorts := by
    intro s hs x hx
    have hR_rng : FUNCT_6.rngs (MSAFREE.Reverse S X) = X := EXTENS_1.th10 hSvoid hXgen.1.1
    have hR_ms := (MSAFREE.Reverse_isManySortedFunctionOf hSvoid hXgen.1.1).1
    have hs_domR : s ∈ RELAT_1.dom (MSAFREE.Reverse S X) := hR_ms.2.symm ▸ hs
    have hRs_fun := FUNCT_2.functionOf_isFunction (hRev_msf.2 s hs)
    have hx_rng : x ∈ RELAT_1.rng (FUNCT_1.apply (MSAFREE.Reverse S X) s) := by
      have h1 := (FUNCT_6.th22 hR_ms.1 hRs_fun hs_domR rfl).2.2.2
      rw [hR_rng] at h1
      exact h1 ▸ hx
    rcases (FUNCT_1.def3 hRs_fun.2).mp hx_rng with ⟨c, hc_dom, hxc⟩
    have hres_s : FUNCT_1.apply (MSAFREE.Reverse S X) s =
        RELAT_1.restrict (FUNCT_1.apply h s) (FUNCT_1.apply (MSAFREE.FreeGen S X) s) := by
      rw [← hh_res]; exact MSAFREE.msRestrict_apply hs
    have hhs_fun := FUNCT_2.functionOf_isFunction (hh_msf.2 s hs)
    have hdom_eq : RELAT_1.dom (FUNCT_1.apply (MSAFREE.Reverse S X) s) =
        (RELAT_1.dom (FUNCT_1.apply h s) ∩ FUNCT_1.apply (MSAFREE.FreeGen S X) s) := by
      rw [hres_s]; exact RELAT_1.th61
    have ⟨hc_domh, hc_FG⟩ := (XBOOLE_0.def4 _ _ _).mp (hdom_eq ▸ hc_dom)
    have hx_eq : x = FUNCT_1.apply (FUNCT_1.apply h s) c := by
      rw [hxc, hres_s]
      have hc_dom_res : c ∈ RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply h s) (FUNCT_1.apply (MSAFREE.FreeGen S X) s)) :=
        RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hc_domh, hc_FG⟩
      exact FUNCT_1.th47 hhs_fun.2 hc_dom_res
    have hc_in_F : c ∈ FUNCT_1.apply FMSA.Sorts s := by
      rw [MSAFREE.FreeGen_apply hs] at hc_FG
      change c ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) s
      rw [MSAFREE.FreeSort_apply hs]
      exact (MSAFREE.FreeGenAt_subset S X s) c hc_FG
    show x ∈ FUNCT_1.apply (MSUALG_3.imageSorts FMSA h) s
    rw [MSUALG_3.imageSorts_apply hs]
    exact (FUNCT_1.def6 hhs_fun.2).mpr ⟨c, hc_domh, hc_in_F, hx_eq⟩
  have hGen_sub_Im : PBOOLE.msSub S.carrier (MSUALG_2.GenMSAlg A X hSne hXgen.1).Sorts Im.Sorts :=
    (MSUALG_2.GenMSAlg_least hSne hXgen.1 (MSUALG_2.restrictAlg_isMSSubAlgebra _ _ _ _) hX_in_Im).1.2
  have hIm_sub_A : PBOOLE.msSub S.carrier Im.Sorts A.Sorts :=
    (MSUALG_2.restrictAlg_isMSSubAlgebra _ _ _ _).1.2
  rw [congrArg (fun M => M.Sorts) hXgen.2] at hGen_sub_Im
  have hIm_eq : Im.Sorts = A.Sorts := PBOOLE.th146 Im.sorts_ms A.sorts_ms hIm_sub_A hGen_sub_Im
  intro s hs
  have hhs := hh_msf.2 s hs
  have hhs_fun := FUNCT_2.functionOf_isFunction hhs
  have hdom_h : RELAT_1.dom (FUNCT_1.apply h s) = FUNCT_1.apply FMSA.Sorts s :=
    hhs.2.1 (sort_nonEmpty hAne hs)
  have hEq_s : FUNCT_1.apply Im.Sorts s = FUNCT_1.apply A.Sorts s := congrArg (fun M => FUNCT_1.apply M s) hIm_eq
  rw [show FUNCT_1.apply Im.Sorts s = RELAT_1.image (FUNCT_1.apply h s) (FUNCT_1.apply FMSA.Sorts s) from
        MSUALG_3.imageSorts_apply hs] at hEq_s
  rw [← hEq_s]
  exact TARSKI.extensionality fun y => by
    rw [FUNCT_1.def3 hhs_fun.2, FUNCT_1.def6 hhs_fun.2]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hdom_h ▸ hx, rfl⟩
    · rintro ⟨x, hx, _, rfl⟩; exact ⟨x, hx, rfl⟩

/-- `MSSCYC_1:23` (`Th23`) — if `A` is not finite-yielding and `X` is a non-empty `GeneratorSet of A`,
    then `FreeMSA X` is not finite-yielding. -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {X : TarskiSet.{u}} (hXgen : MSAFREE.isGeneratorSet hSne A X) (hXne : MSAFREE.isNonEmptyMS X)
    (hnfin : ¬ MSAFREE2.isFiniteYieldingAlg A) :
    ¬ MSAFREE2.isFiniteYieldingAlg (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne) := by
  intro hFfin
  apply hnfin
  obtain ⟨F, hF_msf, _, hF_onto⟩ := th22 hSne hSvoid hAne hXgen hXne
  intro y hy
  rcases (FUNCT_1.def3 A.sorts_ms.1.2).mp hy with ⟨i, hi_dom, rfl⟩
  have hi : i ∈ S.carrier := A.sorts_ms.2 ▸ hi_dom
  have hFi_fun := FUNCT_2.functionOf_isFunction (hF_msf.2 i hi)
  have hdom_Fi : RELAT_1.dom (FUNCT_1.apply F i) =
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne).Sorts i :=
    (hF_msf.2 i hi).2.1 (sort_nonEmpty hAne hi)
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom (FUNCT_1.apply F i)) := by
    rw [hdom_Fi]
    have hF_rng : FUNCT_1.apply (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne).Sorts i ∈
        RELAT_1.rng (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne).Sorts :=
      (FUNCT_1.def3 (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne).sorts_ms.1.2).mpr
        ⟨i, (MSAFREE.FreeMSA hSne hSvoid hXgen.1.1 hXne).sorts_ms.2.symm ▸ hi, rfl⟩
    exact hFfin _ hF_rng
  have hrng_eq : RELAT_1.rng (FUNCT_1.apply F i) = FUNCT_1.apply A.Sorts i := hF_onto i hi
  rw [← hrng_eq]
  exact FINSET_1.th8 hFi_fun hdom_fin

/-- Cluster registration: for finite-yielding `X` and `v ∈ S.carrier`, `FreeGen(v, X)` is finite. -/
theorem FreeGenAt_isFinite {S : MSUALG_1.ManySortedSign.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X)
    (_hXne : MSAFREE.isNonEmptyMS X) (hXfin : FINSET_1.isFiniteYielding X) (hv : v ∈ S.carrier) :
    FINSET_1.isFinite (MSAFREE.FreeGenAt S X v) := by
  have hXv_fin : FINSET_1.isFinite (FUNCT_1.apply X v) :=
    hXfin _ ((FUNCT_1.def3 hXms.1.2).mpr ⟨v, hXms.2.symm ▸ hv, rfl⟩)
  have hequip : TARSKI.are_equipotent (FUNCT_1.apply X v) (MSAFREE.FreeGenAt S X v) := by
    let Z := AXIOMS.sep (ZFMISC_1.product (FUNCT_1.apply X v) (MSAFREE.FreeGenAt S X v))
      (fun p => ∃ a, a ∈ FUNCT_1.apply X v ∧ p = TARSKI.pair a (TREES_4.rootTree (TARSKI.pair a v)))
    refine ⟨Z, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨TREES_4.rootTree (TARSKI.pair x v), (MSAFREE.FreeGenAt_mem hSvoid hXms hv).mpr ⟨x, hx, rfl⟩, ?_⟩
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨hx, (MSAFREE.FreeGenAt_mem hSvoid hXms hv).mpr ⟨x, hx, rfl⟩⟩, x, hx, rfl⟩
    · intro y hy
      rcases (MSAFREE.FreeGenAt_mem hSvoid hXms hv).mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, hx, rfl⟩⟩
    · intro x y z u hxy hzu
      rcases ((AXIOMS.sep_iff _ _ _).mp hxy).2 with ⟨a, _, ha_eq⟩
      rcases ((AXIOMS.sep_iff _ _ _).mp hzu).2 with ⟨b, _, hb_eq⟩
      have ⟨hxa, hy⟩ := XTUPLE_0.th1 ha_eq
      have ⟨hzb, hu⟩ := XTUPLE_0.th1 hb_eq
      constructor
      · intro hxz
        have hab : a = b := hxa.symm.trans (hxz.trans hzb)
        rw [hy, hu, hab]
      · intro hyu
        have hrt : TREES_4.rootTree (TARSKI.pair a v) = TREES_4.rootTree (TARSKI.pair b v) :=
          hy.symm.trans (hyu.trans hu)
        have hab := (XTUPLE_0.th1 (TREES_4.th4 hrt)).1
        rw [hxa, hzb, hab]
  exact CARD_1.th38 hequip hXv_fin

/-- `MSSCYC_1:24` (`Th24`) — if `(the Arity of S).o = {}`, then `dom Den(o, A) = {{}}`. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {o : TarskiSet.{u}} (ho : o ∈ S.carrier') (har : FUNCT_1.apply S.Arity o = (∅ : TarskiSet.{u})) :
    RELAT_1.dom (MSUALG_1.Den o A) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hDen_fun := MSUALG_1.Den_isFunctionOf (A := A) ho
  have hres_mem : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hres_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := by
    rw [MSUALG_1.Result_eq hSne ho]
    exact sort_nonEmpty hAne hres_mem
  have hdom : RELAT_1.dom (MSUALG_1.Den o A) = MSUALG_1.Args o A :=
    hDen_fun.2.1 hres_ne
  rw [hdom]
  have hArgs : MSUALG_1.Args o A = CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    MSUALG_1.Args_eq ho
  rw [hArgs]
  have har' : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) := har
  rw [har']
  have hcomp_empty : RELAT_1.comp (∅ : TarskiSet.{u}) A.Sorts = (∅ : TarskiSet.{u}) :=
    TARSKI.extensionality fun p => ⟨fun hp => by
      rcases (RELAT_1.def1 _).mp (RELAT_1.comp_isRelation _ _) p hp with ⟨x, y, rfl⟩
      rcases (RELAT_1.def8 _ _ _ _).mp hp with ⟨z, hxz, _⟩
      exact False.elim ((XBOOLE_0.empty_iff _).mp hxz),
     fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
  rw [hcomp_empty]
  exact CARD_3.th10

/-- `MSSCYC_1:def 5` (`Def5`) — `S is finitely_operated`. -/
def isFinitelyOperated (S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  ∀ s, s ∈ S.carrier → FINSET_1.isFinite (AXIOMS.sep S.carrier' (fun o => MSUALG_1.theResultSortOf S o = s))

/-- `MSSCYC_1:25` (`Th25`) — if `S` is `finitely_operated`, then `Constants(A, v)` is finite. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v : TarskiSet.{u}} (hv : v ∈ S.carrier) (hfo : isFinitelyOperated S) :
    FINSET_1.isFinite (MSUALG_2.ConstantsAt A v) := by
  let Ov := AXIOMS.sep S.carrier' (fun o => MSUALG_1.theResultSortOf S o = v)
  have hOv_fin : FINSET_1.isFinite Ov := hfo v hv
  let COv := AXIOMS.sep Ov (fun o => FUNCT_1.apply S.Arity o = (∅ : TarskiSet.{u}))
  have hCOv_sub : COv ⊆ Ov := fun o ho => ((AXIOMS.sep_iff _ _ _).mp ho).1
  have hCOv_fin : FINSET_1.isFinite COv := FINSET_1.subset_isFinite hCOv_sub hOv_fin
  let f := PBOOLE.msLambda COv (fun o => FUNCT_1.apply (MSUALG_1.Den o A) (∅ : TarskiSet.{u}))
  have hf_ms := PBOOLE.msLambda_isManySortedSet COv (fun o => FUNCT_1.apply (MSUALG_1.Den o A) (∅ : TarskiSet.{u}))
  have hf_fun : FUNCT_1.isFunction f := hf_ms.1
  have hf_dom : RELAT_1.dom f = COv := hf_ms.2
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng f) :=
    FINSET_1.th8 hf_fun (hf_dom ▸ hCOv_fin)
  have hsub : MSUALG_2.ConstantsAt A v ⊆ RELAT_1.rng f := by
    intro c hc
    rcases (MSUALG_2.def3.mp hc).2 with ⟨o, ho, har, hres, hc_rng⟩
    have ho_COv : o ∈ COv :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨ho, hres⟩, har⟩
    have hDen_fun := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := A) ho)
    rcases (FUNCT_1.def3 hDen_fun.2).mp hc_rng with ⟨x, hx_dom, hxc⟩
    have hx0 : x = (∅ : TarskiSet.{u}) :=
      (TARSKI.def1 _ _).mp (th24 hSne hSvoid hAne ho har ▸ hx_dom)
    refine (FUNCT_1.def3 hf_fun.2).mpr ⟨o, hf_dom.symm ▸ ho_COv, ?_⟩
    rw [PBOOLE.msLambda_apply _ ho_COv, ← hx0, hxc]
  exact FINSET_1.subset_isFinite hsub hrng_fin

/-- `MSSCYC_1:26` (`Th26`) — `{t ∈ (FreeMSA X).Sorts.v : depth t = 0} = FreeGen(v, X) ∪ Constants(FreeMSA X, v)`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X)
    (hXne : MSAFREE.isNonEmptyMS X) (hv : v ∈ S.carrier) :
    AXIOMS.sep (FUNCT_1.apply (MSAFREE.FreeMSA hSne hSvoid hXms hXne).Sorts v)
      (fun t => MSAFREE2.depth t = (∅ : TarskiSet.{u})) =
      (MSAFREE.FreeGenAt S X v ∪ MSUALG_2.ConstantsAt (MSAFREE.FreeMSA hSne hSvoid hXms hXne) v) := by
  let FMSA := MSAFREE.FreeMSA hSne hSvoid hXms hXne
  have hFne : MSUALG_1.isNonEmpty FMSA.toManySorted := MSAFREE.FreeMSA_isNonEmpty hSne hSvoid hXms hXne
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    rcases (AXIOMS.sep_iff _ _ _).mp hx with ⟨hx_sort, hx_depth⟩
    have hx_FS : x ∈ MSAFREE.FreeSortAt S X v := by
      change x ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) v at hx_sort
      rwa [MSAFREE.FreeSort_apply hv] at hx_sort
    rcases MSAFREE.FreeSortAt_mem.mp hx_FS with ⟨hx_TS, ⟨a, haX, hroot⟩ | ⟨o, ho, hroot, hres⟩⟩
    · have hx_rt : x = TREES_4.rootTree (TARSKI.pair a v) := MSATERM.th5 hSvoid hXms hx_TS hv haX hroot
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((MSAFREE.FreeGenAt_mem hSvoid hXms hv).mpr ⟨a, haX, hx_rt⟩))
    · have hx_term : MSATERM.isTerm S X x := hx_TS
      obtain ⟨ars, hars_seq, hx_tree⟩ := MSATERM.th10 hSvoid hXms hXne hx_term ho hroot
      have hft := TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) x hx_TS)
      have hdom_el : RELAT_1.dom x = TREES_1.elementaryTree (∅ : TarskiSet.{u}) :=
        TREES_1.th43 hft.1.1.2 hft.2 hx_depth
      have hx_rt : x = TREES_4.rootTree (FUNCT_1.apply x (∅ : TarskiSet.{u})) :=
        TREES_4.th5 hft.1.1 hdom_el
      have hars_dt : TREES_3.isDTreeYielding ars := fun y hy =>
        (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) y (hars_seq.1.2 y hy))).1.1
      have hars_empty : ars = (∅ : TarskiSet.{u}) :=
        (TREES_4.th17 hars_seq.1.1 hars_dt (hx_rt.symm.trans hx_tree)).2
      have hlen_ar : FINSEQ_1.len (MSUALG_1.theArityOf S o) = (∅ : TarskiSet.{u}) := by
        have h := (MSATERM.th22 hSne hSvoid hXms ho hars_seq).1
        rw [hars_empty, len_empty_eq] at h
        exact h.symm
      have har_fs : FINSEQ_1.isFinSequence (MSUALG_1.theArityOf S o) :=
        ((FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)).1
      have har_empty : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) :=
        Classical.byContradiction fun hne => by
          have h1le := (FINSEQ_1.th20 har_fs).mp hne
          rw [hlen_ar] at h1le
          exact zero_lt_one.2 (le_antisymm_nat zero_isNat one_isNat zero_lt_one.1 h1le)
      have hdom_Den : RELAT_1.dom (MSUALG_1.Den o FMSA) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
        th24 hSne hSvoid hFne ho har_empty
      have h0_dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (MSUALG_1.Den o FMSA) :=
        hdom_Den.symm ▸ (TARSKI.def1 _ _).mpr rfl
      have hDen_eq : MSUALG_1.Den o FMSA = MSAFREE.DenOp S X o := by
        unfold MSUALG_1.Den
        change FUNCT_1.apply (MSAFREE.FreeOper S X) o = MSAFREE.DenOp S X o
        exact MSAFREE.FreeOper_apply ho
      have h0_args : (∅ : TarskiSet.{u}) ∈
          FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (MSAFREE.FreeSort S X))) o := by
        have hDen_fo := MSUALG_1.Den_isFunctionOf (A := FMSA) ho
        have hres_ne : MSUALG_1.Result o FMSA ≠ (∅ : TarskiSet.{u}) := by
          rw [MSUALG_1.Result_eq hSne ho]
          exact sort_nonEmpty hFne (MSUALG_1.theResultSortOf_mem hSne ho)
        have h1 : RELAT_1.dom (MSUALG_1.Den o FMSA) = MSUALG_1.Args o FMSA := hDen_fo.2.1 hres_ne
        have h2 : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o FMSA := h1 ▸ h0_dom
        exact h2
      have hx_val : FUNCT_1.apply (MSUALG_1.Den o FMSA) (∅ : TarskiSet.{u}) = x := by
        rw [hDen_eq, MSAFREE.DenOp_apply h0_args, hx_tree, hars_empty]
      have hDen_fun := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := FMSA) ho)
      have hx_rng : x ∈ RELAT_1.rng (MSUALG_1.Den o FMSA) :=
        (FUNCT_1.def3 hDen_fun.2).mpr ⟨∅, h0_dom, hx_val.symm⟩
      have hx_const : x ∈ MSUALG_2.ConstantsAt FMSA v :=
        MSUALG_2.def3.mpr ⟨hx_sort, o, ho, har_empty, hres, hx_rng⟩
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx_const)
  · intro hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hx_FG | hx_C
    · have hx_sort : x ∈ FUNCT_1.apply FMSA.Sorts v := by
        change x ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) v
        rw [MSAFREE.FreeSort_apply hv]
        exact (MSAFREE.FreeGenAt_subset S X v) x hx_FG
      rcases (MSAFREE.FreeGenAt_mem hSvoid hXms hv).mp hx_FG with ⟨a, _, rfl⟩
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hx_sort, ?_⟩
      unfold MSAFREE2.depth
      rw [(TREES_4.th3 _).1]
      exact TREES_1.th42
    · rcases MSUALG_2.def3.mp hx_C with ⟨hx_sort, o, ho, har, _, hx_rng⟩
      have hdom_Den : RELAT_1.dom (MSUALG_1.Den o FMSA) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
        th24 hSne hSvoid hFne ho har
      have hDen_fun := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := FMSA) ho)
      rcases (FUNCT_1.def3 hDen_fun.2).mp hx_rng with ⟨d, hd_dom, hdx⟩
      have hd0 : d = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (hdom_Den ▸ hd_dom)
      have hDen_eq : MSUALG_1.Den o FMSA = MSAFREE.DenOp S X o := by
        unfold MSUALG_1.Den
        change FUNCT_1.apply (MSAFREE.FreeOper S X) o = MSAFREE.DenOp S X o
        exact MSAFREE.FreeOper_apply ho
      have h0_args : (∅ : TarskiSet.{u}) ∈
          FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (MSAFREE.FreeSort S X))) o := by
        have hDen_fo := MSUALG_1.Den_isFunctionOf (A := FMSA) ho
        have hres_ne : MSUALG_1.Result o FMSA ≠ (∅ : TarskiSet.{u}) := by
          rw [MSUALG_1.Result_eq hSne ho]
          exact sort_nonEmpty hFne (MSUALG_1.theResultSortOf_mem hSne ho)
        have h1 : RELAT_1.dom (MSUALG_1.Den o FMSA) = MSUALG_1.Args o FMSA := hDen_fo.2.1 hres_ne
        have h2 : d ∈ MSUALG_1.Args o FMSA := h1 ▸ hd_dom
        rw [← hd0]
        exact h2
      have hx_rt : x = TREES_4.rootTree (MSAFREE.Sym S o) := by
        rw [hdx, hd0, hDen_eq, MSAFREE.DenOp_apply h0_args]
        exact (TREES_4.th20 _).2
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hx_sort, ?_⟩
      unfold MSAFREE2.depth
      rw [hx_rt, (TREES_4.th3 _).1]
      exact TREES_1.th42

/-- `MSSCYC_1:27` (`Th27`) — if `t = [o, the carrier of S]-tree a`, `k ∈ dom a`, and `ak = a.k`,
    then `depth ak < depth t`. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v vk o t a k ak : TarskiSet.{u}}
    (_hXms : PBOOLE.isManySortedSet S.carrier X) (_hXne : MSAFREE.isNonEmptyMS X)
    (_hv : v ∈ S.carrier) (_hvk : vk ∈ S.carrier) (_ho : o ∈ S.carrier')
    (ha : MSATERM.isArgumentSeq S X (MSAFREE.Sym S o) a)
    (_hk : ORDINAL1.isNatural k) (ht : t = TREES_4.joinDTree (MSAFREE.Sym S o) a)
    (hk_dom : k ∈ RELAT_1.dom a) (hak : ak = FUNCT_1.apply a k) :
    XXREAL_0.lt (MSAFREE2.depth ak) (MSAFREE2.depth t) := by
  have hdt : TREES_3.isDTreeYielding a := fun y hy =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) y (ha.1.2 y hy))).1.1
  have hdom_t : RELAT_1.dom t = TREES_3.treeSeq (FUNCT_6.doms a) := by
    rw [ht]; exact (TREES_4.def4 ha.1.1 hdt).2.1
  have hdoms_fs : FINSEQ_1.isFinSequence (FUNCT_6.doms a) := by
    have ⟨hdom_eq, _⟩ := TREES_3.th37 ha.1.1.1 hdt
    exact ⟨FUNCT_6.doms_isFunction a, FINSEQ_1.len a, FINSEQ_1.len_isNatural ha.1.1,
      hdom_eq.trans (FINSEQ_1.def3 ha.1.1).symm⟩
  have hdoms_ft : TREES_3.isFinTreeYielding (FUNCT_6.doms a) := by
    intro y hy
    have hdoms_fun := FUNCT_6.doms_isFunction a
    rcases (FUNCT_1.def3 hdoms_fun.2).mp hy with ⟨j, hj_dom, rfl⟩
    have hj_a : j ∈ RELAT_1.dom a := (TREES_3.th37 ha.1.1.1 hdt).1 ▸ hj_dom
    have haj_term : FUNCT_1.apply a j ∈ MSATERM.Terms S X :=
      ha.1.2 _ ((FUNCT_1.def3 ha.1.1.1.2).mpr ⟨j, hj_a, rfl⟩)
    have hft := TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) _ haj_term)
    rw [(FUNCT_6.th22 ha.1.1.1 hft.1.1.1 hj_a rfl).2.1]
    exact ⟨hft.2, hft.1.1.2⟩
  have hak_rng : RELAT_1.dom ak ∈ RELAT_1.rng (FUNCT_6.doms a) := by
    have hdoms_fun := FUNCT_6.doms_isFunction a
    have hk_doms : k ∈ RELAT_1.dom (FUNCT_6.doms a) := (TREES_3.th37 ha.1.1.1 hdt).1.symm ▸ hk_dom
    refine (FUNCT_1.def3 hdoms_fun.2).mpr ⟨k, hk_doms, ?_⟩
    have hak_term : FUNCT_1.apply a k ∈ MSATERM.Terms S X :=
      ha.1.2 _ ((FUNCT_1.def3 ha.1.1.1.2).mpr ⟨k, hk_dom, rfl⟩)
    have hft := TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) _ hak_term)
    rw [(FUNCT_6.th22 ha.1.1.1 hft.1.1.1 hk_dom rfl).2.1, hak]
  unfold MSAFREE2.depth
  rw [hdom_t]
  exact TREES_3.th78 hdoms_fs hdoms_ft hak_rng

end MSSCYC_1
