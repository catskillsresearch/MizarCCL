module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_6
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_6
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.TREES_A
public import MizarCCL.PRE_CIRC

/-!
# TREES_9 — Subtrees

Faithful translation of Mizar MML article `TREES_9` (index 127, by Grzegorz Bancerek,
`vendor/mml/trees_9.miz`).

Covers:
- Subtree associativity and root decorated trees (`th1`–`th6`, `isRoot` `def1`).
- Finite-branching trees and decorated trees (`isFiniteBranching` `def2`, `dtreeIsFiniteOrder` `def3`,
  `dtreeIsFiniteBranching` `def4`), cluster registrations, and successor sequences
  (`th7`, `nodeSucc` `def5`, `dtreeSucc` `def6`, `th8`–`th9`).
- `Subtrees`, `FixedSubtrees`, `C-Subtrees`, `C-ImmediateSubtrees` for single decorated trees and
  sets of decorated trees (`th10`–`th27`).
- Successor sequence properties, prefix restrictions, and label access (`th28`–`th42`).
- Tree levels, König's Lemma for infinite finite-branching trees (`th43`–`th51`), and
  stabilization of weakly decreasing sequences in `NAT` (`th52`).
-/

@[expose] public section

namespace TREES_9

open Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local instance : Nonempty TarskiSet.{u} := ⟨(∅ : TarskiSet.{u})⟩

/-! ## Local Helpers -/

private theorem zero_nat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 n).mp hn
private theorem nat_real {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.th12 n (NUMBERS.th14 n (NUMBERS.th17 n (nat_mem_omega hn))))
private theorem nat_extReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  NUMBERS.th31 n ((XREAL_0.def1 n).mp (nat_real hn))
private theorem nat_complex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  (XCMPLX_0.def2 n).mpr (NUMBERS.th11 n ((XREAL_0.def1 n).mp (nat_real hn)))
private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨NAT_1.th2 one_nat, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩
private theorem add_zero_r {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ (∅ : TarskiSet.{u}) = x := by
  have h := XCMPLX_1.th27 hx hx
  rw [XCMPLX_1.th14 hx, XCMPLX_0.add_comm (nat_complex zero_nat) hx] at h; exact h.symm
private theorem add_zero_l {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : (∅ : TarskiSet.{u}) +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (nat_complex zero_nat) hx]; exact add_zero_r hx
private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1.1 h2, fun heq => h1.2 (XXREAL_0.th1 ha hb h1.1 (heq ▸ h2))⟩
private theorem mem_nat_isNat {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hk : k ∈ n) :
    ORDINAL1.isNatural k :=
  (ORDINAL1.def12 k).mpr (ORDINAL1.def11.1.1 n (nat_mem_omega hn) k hk)

private theorem concat_isFinSeqOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun z hz => by
    rw [FINSEQ_1.th31 hp.1 hq.1] at hz
    exact ((XBOOLE_0.def3 _ _ _).mp hz).elim (hp.2 z) (hq.2 z)⟩

private theorem concat_cancel_l {p q1 q2 : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq1 : FINSEQ_1.isFinSequence q1) (hq2 : FINSEQ_1.isFinSequence q2)
    (heq : FINSEQ_1.concat p q1 = FINSEQ_1.concat p q2) : q1 = q2 :=
  FINSEQ_1.th33 hq1 hq2 hp (Or.inr heq)

private theorem len_eq_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hl : FINSEQ_1.len p = ∅) : p = ∅ :=
  Classical.byContradiction fun hne => by
    have h1 := (FINSEQ_1.th20 hp).mp hne
    rw [hl] at h1
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_extReal zero_nat) (nat_extReal one_nat) zero_lt_one.1 h1)

private theorem concat_eq_empty_l {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h : FINSEQ_1.concat p q = (∅ : TarskiSet.{u})) : p = ∅ := by
  have hl := congrArg FINSEQ_1.len h
  rw [FINSEQ_1.th22 hp hq, FINSEQ_1.len_empty] at hl
  have hp0 : FINSEQ_1.len p = ∅ := by
    have hle := NAT_1.th11 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)
    rw [hl] at hle
    exact XXREAL_0.th1 (nat_extReal (FINSEQ_1.len_isNatural hp)) (nat_extReal zero_nat) hle (NAT_1.th2 (FINSEQ_1.len_isNatural hp))
  exact len_eq_zero hp hp0

private theorem nat_le_iff_subset {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) : m ≤ᵉ n ↔ m ⊆ n :=
  ⟨fun h => (NAT_1.th39 hm hn).mp h, fun h => (NAT_1.th39 hm hn).mpr h⟩

private theorem nat_lt_iff_mem {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) : m <ᵉ n ↔ m ∈ n := by
  constructor
  · intro hlt
    rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hm) (ORDINAL1.natural_isOrdinal hn) with h | rfl | h
    · exact h
    · exact absurd rfl hlt.2
    · have hle : n ≤ᵉ m := (nat_le_iff_subset hn hm).mpr ((ORDINAL1.natural_isOrdinal hm).1 n h)
      exact absurd (XXREAL_0.th1 (nat_extReal hm) (nat_extReal hn) hlt.1 hle) hlt.2
  · intro hmem
    have hle : m ≤ᵉ n := (nat_le_iff_subset hm hn).mpr ((ORDINAL1.natural_isOrdinal hn).1 m hmem)
    exact ⟨hle, fun h => ORDINAL1.th5 (h ▸ hmem) (fun _ hz => hz)⟩

private theorem nat_add_one_eq_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one = ORDINAL1.succ n := (NAT_1.th38 hn).symm

private theorem nat_lt_succ_iff {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    m <ᵉ n +ᶜ FUNCT_3.one ↔ m ≤ᵉ n := by
  rw [nat_add_one_eq_succ hn, nat_lt_iff_mem hm (ORDINAL1.succ_isNatural hn),
      ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]
  constructor
  · rintro (h | rfl)
    · exact ((nat_lt_iff_mem hm hn).mpr h).1
    · exact XXREAL_0.le_refl (nat_extReal hm)
  · intro hle
    by_cases heq : m = n
    · exact Or.inr heq
    · exact Or.inl ((nat_lt_iff_mem hm hn).mp ⟨hle, heq⟩)

private theorem nat_add_one_le_of_lt {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hlt : m <ᵉ n) :
    m +ᶜ FUNCT_3.one ≤ᵉ n := by
  have hm_mem : m ∈ n := (nat_lt_iff_mem hm hn).mp hlt
  have hsub : ORDINAL1.succ m ⊆ n := by
    intro x hx
    rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hx
    rcases hx with hxm | rfl
    · exact (ORDINAL1.natural_isOrdinal hn).1 m hm_mem x hxm
    · exact hm_mem
  rw [nat_add_one_eq_succ hm]
  exact (nat_le_iff_subset (ORDINAL1.succ_isNatural hm) hn).mpr hsub

private theorem card_nat_eq {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card n = n := CARD_1.card_of_cardinal (CARD_1.natural_isCardinal hn)

private theorem card_nat_of_fin {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A) :
    ORDINAL1.isNatural (CARD_1.card A) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hA
  have hcn : CARD_1.card A = n := ((CARD_1.th5 A n).mp heq).trans (card_nat_eq hn)
  exact hcn.symm ▸ hn

private theorem card_le_of_subset {A B : TarskiSet.{u}}
    (hB : FINSET_1.isFinite B) (hAB : A ⊆ B) : CARD_1.card A ≤ᵉ CARD_1.card B :=
  (nat_le_iff_subset (card_nat_of_fin (FINSET_1.subset_isFinite hAB hB)) (card_nat_of_fin hB)).mpr (CARD_1.th11 hAB)

private theorem fin_of_subset {A B : TarskiSet.{u}} (hB : FINSET_1.isFinite B) (hAB : A ⊆ B) :
    FINSET_1.isFinite A := FINSET_1.subset_isFinite hAB hB

private theorem fin_of_equipotent {A B : TarskiSet.{u}}
    (heq : TARSKI.are_equipotent A B) (hB : FINSET_1.isFinite B) : FINSET_1.isFinite A := by
  obtain ⟨n, hn, hBn⟩ := CARD_1.th43 hB
  have hnA : TARSKI.are_equipotent n A := WELLORD2.are_equipotent_symm (WELLORD2.th15 heq hBn)
  obtain ⟨g, hg, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun n A).mp hnA
  exact ⟨g, hg, hrng, hdom.symm ▸ hn⟩

private theorem card_succ_seg {p m : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hm : ORDINAL1.isNatural m) :
    CARD_1.card (TREES_2.replaceSet m (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k))) = m := by
  let g := Classical.choose (FUNCT_1.sch_Lambda m (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k)))
  have hg := Classical.choose_spec (FUNCT_1.sch_Lambda m (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k)))
  have hinj : FUNCT_1.isOneToOne g := by
    refine  fun x1 x2 hx1 hx2 heq => ?_
    rw [hg.2.1] at hx1 hx2
    rw [hg.2.2 x1 hx1, hg.2.2 x2 hx2] at heq
    have hsing := concat_cancel_l hp (FINSEQ_1.singletonSeq_isFinSequence x1)
      (FINSEQ_1.singletonSeq_isFinSequence x2) heq
    have h1 := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) hsing
    rw [(FINSEQ_1.def8 x1).2, (FINSEQ_1.def8 x2).2] at h1
    exact h1
  have hrng : RELAT_1.rng g = TREES_2.replaceSet m (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k)) := by
    refine TARSKI.th1 fun y => ?_
    rw [FUNCT_1.def3 hg.1.2, TREES_2.mem_replaceSet, hg.2.1]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hg.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hg.2.2 x hx).symm⟩⟩
  have hequip : TARSKI.are_equipotent m (RELAT_1.rng g) :=
    (WELLORD2.are_equipotent_fun m (RELAT_1.rng g)).mpr ⟨g, hg.1, hinj, hg.2.1, rfl⟩
  rw [← hrng, ← (CARD_1.th5 m (RELAT_1.rng g)).mp hequip, card_nat_eq hm]

private theorem exists_add_one_of_pos {k : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (h1k : FUNCT_3.one ≤ᵉ k) :
    ∃ i, ORDINAL1.isNatural i ∧ k = i +ᶜ FUNCT_3.one := by
  have hk0 : k ≠ ∅ := fun h0 => zero_lt_one.2 (XXREAL_0.th1 (nat_extReal zero_nat) (nat_extReal one_nat) zero_lt_one.1 (h0 ▸ h1k))
  rcases NAT_1.th6 hk with rfl | ⟨i, hi, rfl⟩
  · exact (hk0 rfl).elim
  · exact ⟨i, hi, rfl⟩

private theorem one_le_add_one {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    FUNCT_3.one ≤ᵉ i +ᶜ FUNCT_3.one := by
  have h := NAT_1.th11 one_nat hi
  rwa [XCMPLX_0.add_comm (nat_complex one_nat) (nat_complex hi)] at h

private theorem exists_cons_of_ne_empty {D w : TarskiSet.{u}}
    (hw : FINSEQ_1.isFinSequenceOf D w) (hw0 : w ≠ (∅ : TarskiSet.{u})) :
    ∃ x q, x ∈ D ∧ FINSEQ_1.isFinSequenceOf D q ∧ w = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) q := by
  have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len w := (FINSEQ_1.th20 hw.1).mp hw0
  obtain ⟨m, hmN, hlen⟩ := exists_add_one_of_pos (FINSEQ_1.len_isNatural hw.1) h1le
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom w := by
    rw [← FINSEQ_1.def3 hw.1]
    exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_extReal one_nat), h1le⟩
  have hxD : FUNCT_1.apply w FUNCT_3.one ∈ D :=
    hw.2 _ ((FUNCT_1.def3 hw.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩)
  let q := Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply w (k +ᶜ FUNCT_3.one)))
  have hq_spec := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply w (k +ᶜ FUNCT_3.one)))
  have hq_fs : FINSEQ_1.isFinSequence q := ⟨hq_spec.1, m, hmN, hq_spec.2.1⟩
  have hq_len : FINSEQ_1.len q = m :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hq_fs) hmN ((FINSEQ_1.def3 hq_fs).trans hq_spec.2.1)
  have hq_D : FINSEQ_1.isFinSequenceOf D q := by
    refine ⟨hq_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hq_fs.1.2).mp hy
    rw [hq_spec.2.1] at hk
    rw [hq_spec.2.2 k hk]
    obtain ⟨hkN, _, hkm⟩ := (FINSEQ_1.def1 _ _).mp hk
    have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom w := by
      rw [← FINSEQ_1.def3 hw.1, hlen]
      exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hkN one_nat, one_le_add_one hkN,
        (XREAL_1.th6 (nat_real hkN) (nat_real hmN) (nat_real one_nat)).mp hkm⟩
    exact hw.2 _ ((FUNCT_1.def3 hw.1.1.2).mpr ⟨k +ᶜ FUNCT_3.one, hk1_dom, rfl⟩)
  have hsx := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply w FUNCT_3.one)
  have hlen_eq : FINSEQ_1.len w = FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq (FUNCT_1.apply w FUNCT_3.one)) q) := by
    rw [FINSEQ_1.th22 hsx hq_fs, FINSEQ_1.len_singletonSeq, hq_len, hlen,
        XCMPLX_0.add_comm (nat_complex one_nat) (nat_complex hmN)]
  refine ⟨FUNCT_1.apply w FUNCT_3.one, q, hxD, hq_D, FINSEQ_1.th14 hw.1 (FINSEQ_1.concat_isFinSequence hsx hq_fs) hlen_eq fun k hkN h1k hkle => ?_⟩
  by_cases hk1 : k = FUNCT_3.one
  · subst hk1
    have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply w FUNCT_3.one)) := by
      rw [← FINSEQ_1.def3 hsx, FINSEQ_1.len_singletonSeq]
      exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_extReal one_nat), XXREAL_0.le_refl (nat_extReal one_nat)⟩
    rw [(FINSEQ_1.def7 hsx hq_fs).2.1 _ h1s, (FINSEQ_1.def8 _).2]
  · obtain ⟨j, hjN, rfl⟩ := exists_add_one_of_pos hkN h1k
    have hj0 : j ≠ ∅ := fun h0 => hk1 (by rw [h0, add_zero_l (nat_complex one_nat)])
    have h1j : FUNCT_3.one ≤ᵉ j := by
      rcases NAT_1.th6 hjN with rfl | ⟨r, hrN, rfl⟩
      · exact (hj0 rfl).elim
      · exact one_le_add_one hrN
    have hjm : j ≤ᵉ m := by
      rw [hlen] at hkle
      exact (XREAL_1.th6 (nat_real hjN) (nat_real hmN) (nat_real one_nat)).mpr hkle
    have hj_dom : j ∈ RELAT_1.dom q := by
      rw [hq_spec.2.1]; exact (FINSEQ_1.def1 _ _).mpr ⟨hjN, h1j, hjm⟩
    have h7 := (FINSEQ_1.def7 hsx hq_fs).2.2 j hj_dom
    rw [FINSEQ_1.len_singletonSeq, XCMPLX_0.add_comm (nat_complex one_nat) (nat_complex hjN),
        hq_spec.2.2 j (hq_spec.2.1 ▸ hj_dom)] at h7
    exact h7.symm

private theorem mk_isFunctionOf {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = X) (hrng : RELAT_1.rng f ⊆ Y)
    (hY : Y ≠ (∅ : TarskiSet.{u})) : FUNCT_2.isFunctionOf f X Y :=
  ⟨⟨hf, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    obtain ⟨ha, hb⟩ := (FUNCT_1.th1 hf.2).mp hz
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ ha, hrng b ((FUNCT_1.def3 hf.2).mpr ⟨a, ha, hb⟩)⟩⟩,
   ⟨fun _ => hdom, fun h0 => (hY h0).elim⟩⟩

private theorem finSeqs_nonempty (D : TarskiSet.{u}) : FINSEQ_1.finSeqs D ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (FINSEQ_1.def11 D ∅).mpr
    ⟨FINSEQ_1.empty_isFinSequence, fun z hz => by rw [RELAT_1.th38.2] at hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim⟩)

private theorem dtree_isFinSeq_of_dom {T p : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hp : p ∈ RELAT_1.dom T) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega p :=
  TREES_1.th19 hT.2 hp

/-! ## Preliminaries: Finite -> Finite-Order Registration, `Th1`–`Th6`, `isRoot` (`Def1`) -/

/-- Registration: every finite `Tree` is `finite-order`. -/
theorem finiteTree_isFiniteOrder {T : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hfin : FINSET_1.isFinite T) :
    TREES_2.isFiniteOrder T := by
  have hcN := card_nat_of_fin hfin
  refine ⟨CARD_1.card T, hcN, fun t ht hmem => ?_⟩
  have htF := TREES_1.th19 hT ht
  have hsub : TREES_2.replaceSet (CARD_1.card T +ᶜ FUNCT_3.one)
      (fun k => FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) ⊆ T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hy
    have hkN : ORDINAL1.isNatural k := mem_nat_isNat (NAT_1.add_isNatural hcN one_nat) hk
    have hkle : k ≤ᵉ CARD_1.card T :=
      (nat_lt_succ_iff hkN hcN).mp ((nat_lt_iff_mem hkN (NAT_1.add_isNatural hcN one_nat)).mpr hk)
    by_cases hkc : k = CARD_1.card T
    · exact hkc ▸ hmem
    · exact hT.1.2.2 t (CARD_1.card T) k htF hcN hkN hmem hkle
  have hle := card_le_of_subset hfin hsub
  rw [card_succ_seg htF.1 (NAT_1.add_isNatural hcN one_nat)] at hle
  have hlt := (nat_lt_succ_iff hcN hcN).mpr (XXREAL_0.le_refl (nat_extReal hcN))
  exact hlt.2 (XXREAL_0.th1 (nat_extReal hcN) (nat_extReal (NAT_1.add_isNatural hcN one_nat)) hlt.1 hle)

/-- `TREES_9:1` (`Th1`): `t | <*>NAT = t` for every `DecoratedTree t`. -/
theorem th1 {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    TREES_2.subtree t (∅ : TarskiSet.{u}) = t := by
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 ht.2
  obtain ⟨hsub, hdom, happ⟩ := TREES_2.def10 ht h0
  have hdom' : RELAT_1.dom (TREES_2.subtree t ∅) = RELAT_1.dom t := by
    rw [hdom, TREES_1.th31 ht.2]
  refine FUNCT_1.th2 hsub.1 ht.1 hdom' fun q hq => ?_
  have hq' : q ∈ TREES_1.subtree (RELAT_1.dom t) ∅ := by rwa [← hdom]
  rw [happ q hq', (FINSEQ_1.th34 (TREES_1.th19 ht.2 (hdom' ▸ hq)).1).2]

/-- `TREES_9:2` (`Th2`): for a `Tree t` and `p, q : FinSequence of NAT` with `p ^ q ∈ t`,
    `t | (p ^ q) = (t | p) | q`. -/
theorem th2 {t p q : TarskiSet.{u}} (ht : TREES_1.isTree t)
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p)
    (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q)
    (hpq : FINSEQ_1.concat p q ∈ t) :
    TREES_1.subtree t (FINSEQ_1.concat p q) = TREES_1.subtree (TREES_1.subtree t p) q := by
  have hpT : p ∈ t := TREES_1.th21 ht hp.1 hq.1 hpq
  have hqTp : q ∈ TREES_1.subtree t p := (TREES_1.def6 hq).mpr hpq
  have hTp : TREES_1.isTree (TREES_1.subtree t p) := TREES_1.subtree_isTree ht hpT
  refine TARSKI.th1 fun r => ?_
  constructor
  · intro hr
    have hrF := TREES_1.th19 (TREES_1.subtree_isTree ht hpq) hr
    have hpqr : FINSEQ_1.concat (FINSEQ_1.concat p q) r ∈ t := (TREES_1.def6 hrF).mp hr
    rw [FINSEQ_1.th32 hp.1 hq.1 hrF.1] at hpqr
    have hqr_fs : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat q r) :=
      concat_isFinSeqOf hq hrF
    exact (TREES_1.def6 hrF).mpr ((TREES_1.def6 hqr_fs).mpr hpqr)
  · intro hr
    have hrF := TREES_1.th19 (TREES_1.subtree_isTree hTp hqTp) hr
    have hqr_fs : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat q r) :=
      concat_isFinSeqOf hq hrF
    have hqr : FINSEQ_1.concat q r ∈ TREES_1.subtree t p := (TREES_1.def6 hrF).mp hr
    have hpqr : FINSEQ_1.concat p (FINSEQ_1.concat q r) ∈ t := (TREES_1.def6 hqr_fs).mp hqr
    rw [← FINSEQ_1.th32 hp.1 hq.1 hrF.1] at hpqr
    exact (TREES_1.def6 hrF).mpr hpqr

/-- `TREES_9:3` (`Th3`): for a `DecoratedTree t` and `p, q : FinSequence of NAT` with `p ^ q ∈ dom t`,
    `t | (p ^ q) = (t | p) | q`. -/
theorem th3 {t p q : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p)
    (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q)
    (hpq : FINSEQ_1.concat p q ∈ RELAT_1.dom t) :
    TREES_2.subtree t (FINSEQ_1.concat p q) = TREES_2.subtree (TREES_2.subtree t p) q := by
  have hpT : p ∈ RELAT_1.dom t := TREES_1.th21 ht.2 hp.1 hq.1 hpq
  obtain ⟨hSubPQ, hdomPQ, happPQ⟩ := TREES_2.def10 ht hpq
  obtain ⟨hSubP, hdomP, happP⟩ := TREES_2.def10 ht hpT
  have hqSubP : q ∈ RELAT_1.dom (TREES_2.subtree t p) := by
    rw [hdomP]; exact (TREES_1.def6 hq).mpr hpq
  obtain ⟨hSubPQ2, hdomPQ2, happPQ2⟩ := TREES_2.def10 hSubP hqSubP
  have hdom_eq : RELAT_1.dom (TREES_2.subtree t (FINSEQ_1.concat p q)) =
      RELAT_1.dom (TREES_2.subtree (TREES_2.subtree t p) q) := by
    rw [hdomPQ, hdomPQ2, hdomP]; exact th2 ht.2 hp hq hpq
  refine FUNCT_1.th2 hSubPQ.1 hSubPQ2.1 hdom_eq fun r hr => ?_
  have hrPQ : r ∈ TREES_1.subtree (RELAT_1.dom t) (FINSEQ_1.concat p q) := hdomPQ ▸ hr
  have hrPQ2 : r ∈ TREES_1.subtree (RELAT_1.dom (TREES_2.subtree t p)) q := hdomPQ2 ▸ (hdom_eq ▸ hr)
  have hrF := TREES_1.th19 (TREES_1.subtree_isTree ht.2 hpq) hrPQ
  have hqrP : FINSEQ_1.concat q r ∈ TREES_1.subtree (RELAT_1.dom t) p := by
    rw [← hdomP]; exact (TREES_1.def6 hrF).mp hrPQ2
  rw [happPQ r hrPQ, happPQ2 r hrPQ2, happP (FINSEQ_1.concat q r) hqrP,
      FINSEQ_1.th32 hp.1 hq.1 hrF.1]

/-- `TREES_9:def 1` (`Def1`): a `DecoratedTree` is `root` iff `dom t = elementary_tree 0`. -/
def isRoot (t : TarskiSet.{u}) : Prop :=
  RELAT_1.dom t = TREES_1.elementaryTree (∅ : TarskiSet.{u})

theorem isRoot_iff_rootTree {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    isRoot t ↔ ∃ x, t = TREES_4.rootTree x := by
  constructor
  · intro h; exact ⟨FUNCT_1.apply t ∅, TREES_4.th5 ht h⟩
  · rintro ⟨x, rfl⟩
    exact (FUNCOP_1.th13 (TREES_1.elementaryTree ∅) x).1

/-- `TREES_9:4` (`Th4`): for `DecoratedTree t`, `t is root ↔ {} ∈ Leaves (dom t)`. -/
theorem th4 {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    isRoot t ↔ (∅ : TarskiSet.{u}) ∈ TREES_1.Leaves (RELAT_1.dom t) := by
  constructor
  · intro hroot
    refine (TREES_1.def5 _ _).mpr ⟨TREES_1.th22 ht.2, ?_⟩
    rintro ⟨q, hq, hss⟩
    rw [hroot, TREES_1.th29] at hq
    have hq0 : q = ∅ := (TARSKI.def1 _ _).mp hq
    exact hss.2 hq0.symm
  · intro hleaf
    obtain ⟨_, hno⟩ := (TREES_1.def5 _ _).mp hleaf
    unfold isRoot
    rw [TREES_1.th29]
    refine TARSKI.th1 fun q => ?_
    rw [TARSKI.def1]
    constructor
    · intro hq
      exact Classical.byContradiction fun hq0 => hno ⟨q, hq, ⟨XBOOLE_1.th2, fun h => hq0 h.symm⟩⟩
    · rintro rfl; exact TREES_1.th22 ht.2

/-- `TREES_9:5` (`Th5`): for `Tree t` and `p ∈ t`, `t|p = elementary_tree 0 ↔ p ∈ Leaves t`. -/
theorem th5 {t p : TarskiSet.{u}} (ht : TREES_1.isTree t) (hp : p ∈ t) :
    TREES_1.subtree t p = TREES_1.elementaryTree (∅ : TarskiSet.{u}) ↔ p ∈ TREES_1.Leaves t := by
  have hpF := TREES_1.th19 ht hp
  constructor
  · intro heq
    refine (TREES_1.def5 _ _).mpr ⟨hp, ?_⟩
    rintro ⟨q, hq, hss⟩
    have hqF := TREES_1.th19 ht hq
    obtain ⟨r, hr, hqr⟩ := (TREES_1.th1 hpF.1 hqF.1).mp hss.1
    have hrN : FINSEQ_1.isFinSequenceOf ORDINAL1.omega r := by
      refine ⟨hr, fun z hz => ?_⟩
      have hz' : z ∈ RELAT_1.rng q := by
        rw [hqr, FINSEQ_1.th31 hpF.1 hr]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)
      exact hqF.2 z hz'
    have hr_sub : r ∈ TREES_1.subtree t p := (TREES_1.def6 hrN).mpr (hqr ▸ hq)
    rw [heq, TREES_1.th29] at hr_sub
    have hr0 : r = ∅ := (TARSKI.def1 _ _).mp hr_sub
    rw [hr0, (FINSEQ_1.th34 hpF.1).1] at hqr
    exact hss.2 hqr.symm
  · intro hleaf
    obtain ⟨_, hno⟩ := (TREES_1.def5 _ _).mp hleaf
    rw [TREES_1.th29]
    refine TARSKI.th1 fun r => ?_
    rw [TARSKI.def1]
    constructor
    · intro hr
      have hrF := TREES_1.th19 (TREES_1.subtree_isTree ht hp) hr
      have hpr : FINSEQ_1.concat p r ∈ t := (TREES_1.def6 hrF).mp hr
      exact Classical.byContradiction fun hr0 => by
        have hsub : p ⊆ FINSEQ_1.concat p r :=
          (TREES_1.th1 hpF.1 (FINSEQ_1.concat_isFinSequence hpF.1 hrF.1)).mpr ⟨r, hrF.1, rfl⟩
        have hne : p ≠ FINSEQ_1.concat p r := fun heq => by
          have hl := congrArg FINSEQ_1.len heq
          rw [FINSEQ_1.th22 hpF.1 hrF.1] at hl
          have hlr0 : FINSEQ_1.len r = ∅ :=
            XCMPLX_1.th2 (nat_complex (FINSEQ_1.len_isNatural hrF.1)) (nat_complex zero_nat)
              (nat_complex (FINSEQ_1.len_isNatural hpF.1))
              (by rw [XCMPLX_0.add_comm (nat_complex (FINSEQ_1.len_isNatural hrF.1)) (nat_complex (FINSEQ_1.len_isNatural hpF.1)),
                      XCMPLX_0.add_comm (nat_complex zero_nat) (nat_complex (FINSEQ_1.len_isNatural hpF.1)),
                      add_zero_r (nat_complex (FINSEQ_1.len_isNatural hpF.1))]; exact hl.symm)
          exact hr0 (len_eq_zero hrF.1 hlr0)
        exact hno ⟨FINSEQ_1.concat p r, hpr, ⟨hsub, hne⟩⟩
    · rintro rfl; exact TREES_1.th22 (TREES_1.subtree_isTree ht hp)

/-- `TREES_9:6`: for `DecoratedTree t` and `p ∈ dom t`, `t|p is root ↔ p ∈ Leaves (dom t)`. -/
theorem th6 {t p : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) (hp : p ∈ RELAT_1.dom t) :
    isRoot (TREES_2.subtree t p) ↔ p ∈ TREES_1.Leaves (RELAT_1.dom t) := by
  unfold isRoot
  rw [(TREES_2.def10 ht hp).2.1]
  exact th5 ht.2 hp

/-- Registration: `root-tree x` is `finite` and `root`. -/
theorem rootTree_isRoot (x : TarskiSet.{u}) : isRoot (TREES_4.rootTree x) :=
  (FUNCOP_1.th13 (TREES_1.elementaryTree ∅) x).1

theorem rootTree_isFinite_and_isRoot (x : TarskiSet.{u}) :
    FINSET_1.isFinite (TREES_4.rootTree x) ∧ isRoot (TREES_4.rootTree x) :=
  ⟨PRE_CIRC.rootTree_isFinite x, rootTree_isRoot x⟩

/-- Registration: existence of a `root DecoratedTree` and a `finite non root DecoratedTree`. -/
theorem exists_root_dtree : ∃ t : TarskiSet.{u}, TREES_2.isDecoratedTree t ∧ isRoot t :=
  ⟨TREES_4.rootTree ∅, TREES_4.rootTree_isDecoratedTree ∅, rootTree_isRoot ∅⟩

theorem exists_finite_nonRoot_dtree :
    ∃ t : TarskiSet.{u}, TREES_2.isDecoratedTree t ∧ FINSET_1.isFinite t ∧ ¬ isRoot t := by
  let t := FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) (∅ : TarskiSet.{u})
  have htT : TREES_1.isTree (TREES_1.elementaryTree FUNCT_3.one) := TREES_1.elementaryTree_isTree one_nat
  have hdom : RELAT_1.dom t = TREES_1.elementaryTree FUNCT_3.one :=
    (FUNCOP_1.th13 (TREES_1.elementaryTree FUNCT_3.one) ∅).1
  have ht : TREES_2.isDecoratedTree t :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, by unfold TREES_2.isDecoratedTreeLike; rw [hdom]; exact htT⟩
  have hfin : FINSET_1.isFinite t := by
    have hdom_fin : FINSET_1.isFinite (TREES_1.elementaryTree FUNCT_3.one) := by
      have hsub : TREES_1.elementaryTree FUNCT_3.one ⊆
          TARSKI.upair (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq ∅) := by
        intro p hp
        rcases TREES_1.th30 hp with rfl | ⟨k, hkN, hklt, rfl⟩
        · exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · have hk0 : k = ∅ := by
            have hle := (nat_lt_succ_iff hkN zero_nat).mp (by rw [add_zero_l (nat_complex one_nat)]; exact hklt)
            exact XXREAL_0.th1 (nat_extReal hkN) (nat_extReal zero_nat) hle (NAT_1.th2 hkN)
          rw [hk0]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
      exact FINSET_1.subset_isFinite hsub (FINSET_1.upair_isFinite _ _)
    exact (FINSET_1.th10 ht.1).mp (hdom.symm ▸ hdom_fin)
  have hnr : ¬ isRoot t := by
    intro hr
    unfold isRoot at hr
    rw [hdom, TREES_1.th29] at hr
    have hmem : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∈ TREES_1.elementaryTree FUNCT_3.one :=
      TREES_1.th28 zero_nat (zero_lt_one)
    rw [hr] at hmem
    have h0 : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) = ∅ := (TARSKI.def1 _ _).mp hmem
    have hl := congrArg FINSEQ_1.len h0
    rw [FINSEQ_1.len_singletonSeq, FINSEQ_1.len_empty] at hl
    exact zero_lt_one.2 hl.symm
  exact ⟨t, ht, hfin, hnr⟩

/-! ## Finite-Branching Trees and Decorated Trees (`Def2`–`Def4`, Registrations) -/

/-- `TREES_9:def 2` (`Def2`): a `Tree` is `finite-branching` iff every `succ x` is finite. -/
def isFiniteBranching (T : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ T → FINSET_1.isFinite (TREES_2.succ T x)

/-- Registration: `finite-order → finite-branching` for `Tree`. -/
theorem finiteOrder_isFiniteBranching {T : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hfo : TREES_2.isFiniteOrder T) : isFiniteBranching T :=
  fun _ hx => TREES_2.th18 hT hfo hx

/-- `TREES_9:def 3` (`Def3`): `finite-order` for `DecoratedTree`. -/
def dtreeIsFiniteOrder (T : TarskiSet.{u}) : Prop :=
  TREES_2.isFiniteOrder (RELAT_1.dom T)

/-- `TREES_9:def 4` (`Def4`): `finite-branching` for `DecoratedTree`. -/
def dtreeIsFiniteBranching (T : TarskiSet.{u}) : Prop :=
  isFiniteBranching (RELAT_1.dom T)

/-- Registrations for `DecoratedTree`. -/
theorem finiteDTree_isFiniteOrder {T : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hfin : FINSET_1.isFinite T) : dtreeIsFiniteOrder T :=
  finiteTree_isFiniteOrder hT.2 ((FINSET_1.th10 hT.1).mpr hfin)

theorem dtreeFiniteOrder_isFiniteBranching {T : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hfo : dtreeIsFiniteOrder T) : dtreeIsFiniteBranching T :=
  finiteOrder_isFiniteBranching hT.2 hfo

/-! ## Successor Sequences (`Th7`, `Def5`–`Def6`, `Th8`–`Th9`) -/

/-- `TREES_9:7` (`Th7`): for a finite-branching `Tree t`, `p ∈ t`, `n : NAT`,
    `p ^ <*n*> ∈ succ p ↔ n < card (succ p)`. -/
theorem th7 {t p n : TarskiSet.{u}} (ht : TREES_1.isTree t) (hfb : isFiniteBranching t)
    (hp : p ∈ t) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.concat p (FINSEQ_1.singletonSeq n) ∈ TREES_2.succ t p ↔
      n <ᵉ CARD_1.card (TREES_2.succ t p) := by
  have hpF := TREES_1.th19 ht hp
  have hfin : FINSET_1.isFinite (TREES_2.succ t p) := hfb p hp
  have hcN : ORDINAL1.isNatural (CARD_1.card (TREES_2.succ t p)) := card_nat_of_fin hfin
  -- Define injection f : succ t p → NAT sending p ^ <*k*> ↦ k, and prove succ t p is an initial segment!
  -- Specifically, for any k : NAT, if p ^ <*k*> ∈ t then for all m < k, p ^ <*m*> ∈ t (TREES_1:def 3).
  have hinit : ∀ m k, ORDINAL1.isNatural m → ORDINAL1.isNatural k →
      m <ᵉ k → FINSEQ_1.concat p (FINSEQ_1.singletonSeq k) ∈ TREES_2.succ t p →
      FINSEQ_1.concat p (FINSEQ_1.singletonSeq m) ∈ TREES_2.succ t p := by
    intro m k hm hk hmk hkS
    have hkT : FINSEQ_1.concat p (FINSEQ_1.singletonSeq k) ∈ t := (TREES_2.th12 hk).mp hkS
    have hmT : FINSEQ_1.concat p (FINSEQ_1.singletonSeq m) ∈ t :=
      ht.1.2.2 p k m hpF hk hm hkT hmk.1
    exact (TREES_2.th12 hm).mpr hmT
  -- Construct bijection between { k ∈ NAT | p ^ <*k*> ∈ succ t p } and succ t p
  -- Since succ t p is finite, let c = card (succ t p).
  -- Actually even simpler: for any m : NAT, let S_m = { p ^ <*k*> | k ∈ m } = replaceSet m (fun k => p ^ <*k*>).
  constructor
  · intro hnS
    -- S_{n+1} ⊆ succ t p, so n + 1 = card S_{n+1} ≤ card (succ t p), hence n < card (succ t p)
    have hsub : TREES_2.replaceSet (n +ᶜ FUNCT_3.one) (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k)) ⊆
        TREES_2.succ t p := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hy
      have hkN : ORDINAL1.isNatural k := mem_nat_isNat (NAT_1.add_isNatural hn one_nat) hk
      have hkle : k ≤ᵉ n := (nat_lt_succ_iff hkN hn).mp ((nat_lt_iff_mem hkN (NAT_1.add_isNatural hn one_nat)).mpr hk)
      by_cases hkn : k = n
      · exact hkn ▸ hnS
      · exact hinit k n hkN hn ⟨hkle, hkn⟩ hnS
    have hle := card_le_of_subset hfin hsub
    rw [card_succ_seg hpF.1 (NAT_1.add_isNatural hn one_nat)] at hle
    exact lt_of_lt_of_le (nat_extReal hn) (nat_extReal (NAT_1.add_isNatural hn one_nat))
      (nat_extReal hcN) ((nat_lt_succ_iff hn hn).mpr (XXREAL_0.le_refl (nat_extReal hn))) hle
  · intro hnlt
    -- If p ^ <*n*> ∉ succ t p, then succ t p ⊆ S_n, so card (succ t p) ≤ n, contradicting n < card (succ t p)!
    exact Classical.byContradiction fun hnS => by
      have hsub : TREES_2.succ t p ⊆ TREES_2.replaceSet n (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k)) := by
        intro y hy
        obtain ⟨_, k, hkN, hy_eq⟩ := (TREES_2.mem_succ _ _ _).mp hy; rw [hy_eq] at hy ⊢
        refine (TREES_2.mem_replaceSet _ _ _).mpr ⟨k, ?_, rfl⟩
        have hklt : k <ᵉ n := by
          rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hkN) (ORDINAL1.natural_isOrdinal hn) with h | rfl | h
          · exact (nat_lt_iff_mem hkN hn).mpr h
          · exact absurd hy hnS
          · exact absurd (hinit n k hn hkN ((nat_lt_iff_mem hn hkN).mpr h) hy) hnS
        exact (nat_lt_iff_mem hkN hn).mp hklt
      have hSn_fin : FINSET_1.isFinite (TREES_2.replaceSet n (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k))) := by
        have heq : TARSKI.are_equipotent (TREES_2.replaceSet n (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq k))) n :=
          (CARD_1.th5 _ _).mpr ((card_succ_seg hpF.1 hn).trans (card_nat_eq hn).symm)
        have hn_fin : FINSET_1.isFinite n := ⟨RELAT_1.id n, FUNCT_1.id_isFunction n, RELAT_1.id_rng n, (RELAT_1.id_dom n).symm ▸ hn⟩
        exact fin_of_equipotent heq hn_fin
      have hle := card_le_of_subset hSn_fin hsub
      rw [card_succ_seg hpF.1 hn] at hle
      exact hnlt.2 (XXREAL_0.th1 (nat_extReal hn) (nat_extReal hcN) hnlt.1 hle)

/-- `TREES_9:def 5` (`Def5`): `p succ`, the one-to-one FinSequence of successors of `p` in `t`. -/
noncomputable def nodeSucc (t p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (CARD_1.card (TREES_2.succ t p)))
    (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq (k -ᶜ FUNCT_3.one))))

theorem def5 {t p : TarskiSet.{u}} (ht : TREES_1.isTree t) (hfb : isFiniteBranching t) (hp : p ∈ t) :
    FUNCT_1.isOneToOne (nodeSucc t p) ∧
    FINSEQ_1.isFinSequenceOf t (nodeSucc t p) ∧
    FINSEQ_1.len (nodeSucc t p) = CARD_1.card (TREES_2.succ t p) ∧
    RELAT_1.rng (nodeSucc t p) = TREES_2.succ t p ∧
    ∀ i, ORDINAL1.isNatural i → i <ᵉ FINSEQ_1.len (nodeSucc t p) →
      FUNCT_1.apply (nodeSucc t p) (i +ᶜ FUNCT_3.one) = FINSEQ_1.concat p (FINSEQ_1.singletonSeq i) := by
  have hpF := TREES_1.th19 ht hp
  have hcN : ORDINAL1.isNatural (CARD_1.card (TREES_2.succ t p)) := card_nat_of_fin (hfb p hp)
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (CARD_1.card (TREES_2.succ t p)))
    (fun k => FINSEQ_1.concat p (FINSEQ_1.singletonSeq (k -ᶜ FUNCT_3.one))))
  have hfs : FINSEQ_1.isFinSequence (nodeSucc t p) := ⟨hspec.1, CARD_1.card (TREES_2.succ t p), hcN, hspec.2.1⟩
  have hlen : FINSEQ_1.len (nodeSucc t p) = CARD_1.card (TREES_2.succ t p) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hcN ((FINSEQ_1.def3 hfs).trans hspec.2.1)
  have hval : ∀ k, k ∈ FINSEQ_1.Seg (CARD_1.card (TREES_2.succ t p)) →
      FUNCT_1.apply (nodeSucc t p) k = FINSEQ_1.concat p (FINSEQ_1.singletonSeq (k -ᶜ FUNCT_3.one)) :=
    hspec.2.2
  have happ : ∀ i, ORDINAL1.isNatural i → i <ᵉ FINSEQ_1.len (nodeSucc t p) →
      FUNCT_1.apply (nodeSucc t p) (i +ᶜ FUNCT_3.one) = FINSEQ_1.concat p (FINSEQ_1.singletonSeq i) := by
    intro i hi hilt
    rw [hlen] at hilt
    have hmem : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (CARD_1.card (TREES_2.succ t p)) := by
      exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hi one_nat, one_le_add_one hi, nat_add_one_le_of_lt hi hcN hilt⟩
    rw [hval _ hmem, ← XCMPLX_1.th26 (nat_complex hi) (nat_complex one_nat)]
  have hrng : RELAT_1.rng (nodeSucc t p) = TREES_2.succ t p := by
    refine TARSKI.th1 fun y => ?_
    rw [FUNCT_1.def3 hfs.1.2, ← FINSEQ_1.def3 hfs, hlen]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hkN, h1k, hkle⟩ := (FINSEQ_1.def1 _ _).mp hk
      obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
      have hilt : i <ᵉ CARD_1.card (TREES_2.succ t p) :=
        lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
          (nat_extReal hcN) ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
      rw [happ i hiN (hlen.symm ▸ hilt)]
      exact (th7 ht hfb hp hiN).mpr hilt
    · intro hy
      obtain ⟨_, i, hiN, hy_eq⟩ := (TREES_2.mem_succ _ _ _).mp hy; rw [hy_eq] at hy ⊢
      have hilt : i <ᵉ CARD_1.card (TREES_2.succ t p) := (th7 ht hfb hp hiN).mp hy
      have hmem : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (CARD_1.card (TREES_2.succ t p)) :=
        (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hiN one_nat,
          one_le_add_one hiN, nat_add_one_le_of_lt hiN hcN hilt⟩
      exact ⟨i +ᶜ FUNCT_3.one, hmem, (happ i hiN (hlen.symm ▸ hilt)).symm⟩
  have h11 : FUNCT_1.isOneToOne (nodeSucc t p) := by
    refine  fun k1 k2 hk1 hk2 heq => ?_
    rw [← FINSEQ_1.def3 hfs, hlen] at hk1 hk2
    rw [hval k1 hk1, hval k2 hk2] at heq
    have hsing := concat_cancel_l hpF.1 (FINSEQ_1.singletonSeq_isFinSequence _)
      (FINSEQ_1.singletonSeq_isFinSequence _) heq
    have h1 := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) hsing
    rw [(FINSEQ_1.def8 _).2, (FINSEQ_1.def8 _).2] at h1
    have hk1N := ((FINSEQ_1.def1 _ _).mp hk1).1
    have hk2N := ((FINSEQ_1.def1 _ _).mp hk2).1
    have h2 := congrArg (fun z => z +ᶜ FUNCT_3.one) h1
    rw [← XCMPLX_1.th27 (nat_complex hk1N) (nat_complex one_nat),
        ← XCMPLX_1.th27 (nat_complex hk2N) (nat_complex one_nat)] at h2
    exact h2
  have hfsof : FINSEQ_1.isFinSequenceOf t (nodeSucc t p) :=
    ⟨hfs, hrng.symm ▸ TREES_2.succ_subset t p⟩
  exact ⟨h11, hfsof, hlen, hrng, happ⟩

theorem def5_uniq {t p q : TarskiSet.{u}} (ht : TREES_1.isTree t) (hfb : isFiniteBranching t)
    (hp : p ∈ t) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len q = CARD_1.card (TREES_2.succ t p))
    (happ : ∀ i, ORDINAL1.isNatural i → i <ᵉ FINSEQ_1.len q →
      FUNCT_1.apply q (i +ᶜ FUNCT_3.one) = FINSEQ_1.concat p (FINSEQ_1.singletonSeq i)) :
    q = nodeSucc t p := by
  obtain ⟨_, hfs, hlen', _, happ'⟩ := def5 ht hfb hp
  refine FINSEQ_1.th14 hq hfs.1 (hlen.trans hlen'.symm) fun k hkN h1k hkle => ?_
  obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
  have hilt : i <ᵉ FINSEQ_1.len q :=
    lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
      (nat_extReal (FINSEQ_1.len_isNatural hq))
      ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
  rw [happ i hiN hilt, happ' i hiN ((hlen.trans hlen'.symm) ▸ hilt)]

/-- `TREES_9:def 6` (`Def6`): `succ(t, p) = t * (p succ)`. -/
noncomputable def dtreeSucc (t p : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (nodeSucc (RELAT_1.dom t) p) t

theorem def6 {t p : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t) (hp : p ∈ RELAT_1.dom t) :
    FINSEQ_1.isFinSequence (dtreeSucc t p) ∧
    dtreeSucc t p = RELAT_1.comp (nodeSucc (RELAT_1.dom t) p) t := by
  obtain ⟨_, hfs, _, hrng, _⟩ := def5 ht.2 hfb hp
  have hdom_comp : RELAT_1.dom (dtreeSucc t p) = RELAT_1.dom (nodeSucc (RELAT_1.dom t) p) := by
    refine RELAT_1.th27 ?_
    rw [hrng]; exact TREES_2.succ_subset (RELAT_1.dom t) p
  have hfun : FUNCT_1.isFunction (dtreeSucc t p) := FUNCT_1.comp_isFunction hfs.1.1 ht.1
  have hfs_comp : FINSEQ_1.isFinSequence (dtreeSucc t p) :=
    ⟨hfun, FINSEQ_1.len (nodeSucc (RELAT_1.dom t) p), FINSEQ_1.len_isNatural hfs.1,
     hdom_comp.trans (FINSEQ_1.def3 hfs.1).symm⟩
  exact ⟨hfs_comp, rfl⟩

/-- `TREES_9:8` (`Th8`): every finite-branching `DecoratedTree t` equals `x-tree p` for some
    `x` and `DTree-yielding FinSequence p`. -/
theorem th8 {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) (hfb : dtreeIsFiniteBranching t) :
    ∃ x p, FINSEQ_1.isFinSequence p ∧ TREES_3.isDTreeYielding p ∧
      t = TREES_4.joinDTree x p := by
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 ht.2
  have hcN : ORDINAL1.isNatural (CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅)) :=
    card_nat_of_fin (hfb ∅ h0)
  let p := Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅)))
    (fun k => TREES_2.subtree t (FINSEQ_1.singletonSeq (k -ᶜ FUNCT_3.one))))
  have hp_spec := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅)))
    (fun k => TREES_2.subtree t (FINSEQ_1.singletonSeq (k -ᶜ FUNCT_3.one))))
  have hp_fs : FINSEQ_1.isFinSequence p := ⟨hp_spec.1, CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅), hcN, hp_spec.2.1⟩
  have hp_len : FINSEQ_1.len p = CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp_fs) hcN ((FINSEQ_1.def3 hp_fs).trans hp_spec.2.1)
  have hp_val : ∀ i, ORDINAL1.isNatural i → i <ᵉ FINSEQ_1.len p →
      FUNCT_1.apply p (i +ᶜ FUNCT_3.one) = TREES_2.subtree t (FINSEQ_1.singletonSeq i) := by
    intro i hi hilt
    rw [hp_len] at hilt
    have hmem : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅)) :=
      (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hi one_nat, one_le_add_one hi, nat_add_one_le_of_lt hi hcN hilt⟩
    rw [hp_spec.2.2 _ hmem, ← XCMPLX_1.th26 (nat_complex hi) (nat_complex one_nat)]
  have hp_dt : TREES_3.isDTreeYielding p := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hp_fs.1.2).mp hy
    rw [← FINSEQ_1.def3 hp_fs, hp_len] at hk
    obtain ⟨hkN, h1k, hkle⟩ := (FINSEQ_1.def1 _ _).mp hk
    obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
    have hilt : i <ᵉ CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅) :=
      lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
        (nat_extReal hcN) ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
    rw [hp_val i hiN (hp_len.symm ▸ hilt)]
    have hi_dom : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom t := by
      have h1 := (th7 ht.2 hfb h0 hiN).mpr hilt
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).2] at h1
      exact TREES_2.succ_subset _ _ _ h1
    exact (TREES_2.def10 ht hi_dom).1
  refine ⟨FUNCT_1.apply t ∅, p, hp_fs, hp_dt, ?_⟩
  have hj := TREES_4.def4 (x := FUNCT_1.apply t ∅) hp_fs hp_dt
  have hdom_eq : RELAT_1.dom t = RELAT_1.dom (TREES_4.joinDTree (FUNCT_1.apply t ∅) p) := by
    refine TARSKI.th1 fun w => ?_
    rw [TREES_4.th11 hp_fs hp_dt]
    constructor
    · intro hw
      by_cases hw0 : w = ∅
      · exact Or.inl hw0
      · have hwF := TREES_1.th19 ht.2 hw
        obtain ⟨i, q, hiM, hqF, rfl⟩ := exists_cons_of_ne_empty hwF hw0
        have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 _).mpr hiM
        have hi_dom : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom t :=
          TREES_1.th21 ht.2 (FINSEQ_1.singletonSeq_isFinSequence i) hqF.1 hw
        have hilt : i <ᵉ FINSEQ_1.len p := by
          rw [hp_len]
          have hS : FINSEQ_1.concat (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq i) ∈ TREES_2.succ (RELAT_1.dom t) ∅ :=
            (TREES_2.th12 hiN).mpr (by rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).2]; exact hi_dom)
          exact (th7 ht.2 hfb h0 hiN).mp hS
        have hSub := TREES_2.def10 ht hi_dom
        have hq_node : q ∈ RELAT_1.dom (TREES_2.subtree t (FINSEQ_1.singletonSeq i)) := by
          rw [hSub.2.1]; exact (TREES_1.def6 hqF).mpr hw
        exact Or.inr ⟨i, TREES_2.subtree t (FINSEQ_1.singletonSeq i), q, hiN, hSub.1, hq_node,
          hilt, (hp_val i hiN hilt).symm, rfl⟩
    · rintro (rfl | ⟨i, T, q, hiN, _, hqT, hilt, hTeq, rfl⟩)
      · exact h0
      · rw [hTeq, hp_val i hiN hilt] at hqT

        have hi_dom : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom t := by
          have h1 := (th7 ht.2 hfb h0 hiN).mpr (hp_len ▸ hilt)
          rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).2] at h1
          exact TREES_2.succ_subset _ _ _ h1
        unfold TREES_4.isNode at hqT; rw [(TREES_2.def10 ht hi_dom).2.1] at hqT
        have hqF := TREES_1.th19 (TREES_1.subtree_isTree ht.2 hi_dom) hqT
        exact (TREES_1.def6 hqF).mp hqT
  refine FUNCT_1.th2 ht.1 hj.1.1 hdom_eq fun w hw => ?_
  by_cases hw0 : w = ∅
  · subst hw0; exact (hj.2.2.1).symm
  · have hwF := TREES_1.th19 ht.2 hw
    obtain ⟨i, q, hiM, hqF, rfl⟩ := exists_cons_of_ne_empty hwF hw0
    have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 _).mpr hiM
    have hi_dom : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom t :=
      TREES_1.th21 ht.2 (FINSEQ_1.singletonSeq_isFinSequence i) hqF.1 hw
    have hilt : i <ᵉ FINSEQ_1.len p := by
      rw [hp_len]
      have hS : FINSEQ_1.concat (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq i) ∈ TREES_2.succ (RELAT_1.dom t) ∅ :=
        (TREES_2.th12 hiN).mpr (by rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).2]; exact hi_dom)
      exact (th7 ht.2 hfb h0 hiN).mp hS
    have hSub := TREES_2.def10 ht hi_dom
    have hq_sub : q ∈ TREES_1.subtree (RELAT_1.dom t) (FINSEQ_1.singletonSeq i) := (TREES_1.def6 hqF).mpr hw
    have h12 := TREES_4.th12 (x := FUNCT_1.apply t ∅) hp_fs hp_dt hiN hSub.1 (hSub.2.1.symm ▸ hq_sub) hilt (hp_val i hiN hilt).symm
    rw [h12, hSub.2.2 q hq_sub]

/-- Registration: subtree of a finite `DecoratedTree` is finite. -/
theorem subtree_isFinite {t p : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hfin : FINSET_1.isFinite t) (hp : p ∈ RELAT_1.dom t) :
    FINSET_1.isFinite (TREES_2.subtree t p) :=
  PRE_CIRC.subtree_dtree_isFinite ht hfin hp

/-- `TREES_9:9` (`Th9`): for a finite `Tree t` and `p ∈ t`, `t = t|p → p = ∅`. -/
theorem th9 {t p : TarskiSet.{u}} (ht : TREES_1.isTree t) (hfin : FINSET_1.isFinite t)
    (hp : p ∈ t) (heq : t = TREES_1.subtree t p) : p = (∅ : TarskiSet.{u}) := by
  exact Classical.byContradiction fun hp0 => by
    have hlt := TREES_1.th48 ht hfin hp hp0
    rw [← heq] at hlt
    exact hlt.2 rfl

/-! ## Subtrees, FixedSubtrees, C-Subtrees, C-ImmediateSubtrees (`Th10`–`Th27`) -/

/-- `TREES_9:def 7`: `Subtrees t = { t|p | p ∈ dom t }`. -/
noncomputable def Subtrees (t : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_2.replaceSet (RELAT_1.dom t) (fun p => TREES_2.subtree t p)

/-- `TREES_9:10` (`Th10`): `x ∈ Subtrees t ↔ ∃ n ∈ dom t, x = t|n`. -/
theorem th10 {t x : TarskiSet.{u}} :
    x ∈ Subtrees t ↔ ∃ n, n ∈ RELAT_1.dom t ∧ x = TREES_2.subtree t n :=
  TREES_2.mem_replaceSet _ _ _

/-- `TREES_9:11` (`Th11`): `t ∈ Subtrees t`. -/
theorem th11 {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) : t ∈ Subtrees t :=
  th10.mpr ⟨∅, TREES_1.th22 ht.2, (th1 ht).symm⟩

/-- Registrations: `Subtrees t` is `constituted-DTrees` and `non empty`;
    for `t : DecoratedTree of D`, `Subtrees t ⊆ Trees D` (and `⊆ FinTrees D` when finite). -/
theorem Subtrees_isConstitutedDTrees {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    TREES_3.isConstitutedDTrees (Subtrees t) := fun x hx => by
  obtain ⟨p, hp, rfl⟩ := th10.mp hx
  exact (TREES_2.def10 ht hp).1

theorem Subtrees_nonempty {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    Subtrees t ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff t).mp (h ▸ th11 ht)

theorem Subtrees_subset_TreesOf {D t : TarskiSet.{u}} (_hD : D ≠ ∅)
    (ht : TREES_2.isDecoratedTreeOf D t) : Subtrees t ⊆ TREES_3.TreesOf D := fun x hx => by
  obtain ⟨p, hp, rfl⟩ := th10.mp hx
  have hSub := TREES_2.def10 ht.1 hp
  exact TREES_3.def7_iff.mpr ⟨hSub.1, XBOOLE_1.th1 (TREES_2.th32 ht.1 hp) ht.2⟩

theorem Subtrees_subset_FinTreesOf {D t : TarskiSet.{u}} (_hD : D ≠ ∅)
    (ht : TREES_2.isDecoratedTreeOf D t) (hfin : FINSET_1.isFinite t) :
    Subtrees t ⊆ TREES_3.FinTreesOf D := fun x hx => by
  obtain ⟨p, hp, rfl⟩ := th10.mp hx
  have hSub := TREES_2.def10 ht.1 hp
  exact TREES_3.def8_iff.mpr ⟨⟨hSub.1, XBOOLE_1.th1 (TREES_2.th32 ht.1 hp) ht.2⟩,
    (FINSET_1.th10 hSub.1.1).mpr (subtree_isFinite ht.1 hfin hp)⟩

theorem mem_Subtrees_isFinite {t x : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hfin : FINSET_1.isFinite t) (hx : x ∈ Subtrees t) :
    FINSET_1.isFinite x := by
  obtain ⟨p, hp, rfl⟩ := th10.mp hx
  exact subtree_isFinite ht hfin hp

/-- `TREES_9:12`: `t1 is finite ∧ Subtrees t1 = Subtrees t2 → t1 = t2`. -/
theorem th12 {t1 t2 : TarskiSet.{u}}
    (ht1 : TREES_2.isDecoratedTree t1) (ht2 : TREES_2.isDecoratedTree t2)
    (hfin1 : FINSET_1.isFinite t1) (heq : Subtrees t1 = Subtrees t2) : t1 = t2 := by
  have h12 : t1 ∈ Subtrees t2 := heq ▸ th11 ht1
  have h21 : t2 ∈ Subtrees t1 := heq.symm ▸ th11 ht2
  obtain ⟨p, hp, hp_eq⟩ := th10.mp h12
  obtain ⟨q, hq, hq_eq⟩ := th10.mp h21
  have hdom_eq : RELAT_1.dom t1 = TREES_1.subtree (RELAT_1.dom t1) (FINSEQ_1.concat q p) := by
    have hqF := TREES_1.th19 ht1.2 hq
    have hpF := TREES_1.th19 ht2.2 hp
    have hqp_dom : FINSEQ_1.concat q p ∈ RELAT_1.dom t1 := by
      rw [hq_eq, (TREES_2.def10 ht1 hq).2.1] at hp
      exact (TREES_1.def6 hpF).mp hp
    have h1 : t1 = TREES_2.subtree t1 (FINSEQ_1.concat q p) := by
      rw [th3 ht1 hqF hpF hqp_dom, ← hq_eq]; exact hp_eq
    rw [← (TREES_2.def10 ht1 hqp_dom).2.1, ← h1]
  have hqF := TREES_1.th19 ht1.2 hq
  have hpF := TREES_1.th19 ht2.2 hp
  have hqp_dom : FINSEQ_1.concat q p ∈ RELAT_1.dom t1 := by
    rw [hq_eq, (TREES_2.def10 ht1 hq).2.1] at hp
    exact (TREES_1.def6 hpF).mp hp
  have hqp0 : FINSEQ_1.concat q p = ∅ :=
    th9 ht1.2 ((FINSET_1.th10 ht1.1).mpr hfin1) hqp_dom hdom_eq
  have hq0 : q = ∅ := concat_eq_empty_l hqF.1 hpF.1 hqp0
  rw [hq_eq, hq0, th1 ht1]

/-- `TREES_9:13`: for `n ∈ dom t`, `Subtrees (t|n) ⊆ Subtrees t`. -/
theorem th13 {t n : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) (hn : n ∈ RELAT_1.dom t) :
    Subtrees (TREES_2.subtree t n) ⊆ Subtrees t := fun x hx => by
  obtain ⟨q, hq, rfl⟩ := th10.mp hx
  have hSub := TREES_2.def10 ht hn
  rw [hSub.2.1] at hq
  have hnF := TREES_1.th19 ht.2 hn
  have hqF := TREES_1.th19 (TREES_1.subtree_isTree ht.2 hn) hq
  have hnq : FINSEQ_1.concat n q ∈ RELAT_1.dom t := (TREES_1.def6 hqF).mp hq
  exact th10.mpr ⟨FINSEQ_1.concat n q, hnq, (th3 ht hnF hqF hnq).symm⟩

/-- `TREES_9:def 8`: `FixedSubtrees t = { [p, t|p] | p ∈ dom t }`. -/
noncomputable def FixedSubtrees (t : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_2.replaceSet (RELAT_1.dom t) (fun p => TARSKI.pair p (TREES_2.subtree t p))

/-- `TREES_9:14`: `x ∈ FixedSubtrees t ↔ ∃ n ∈ dom t, x = [n, t|n]`. -/
theorem th14 {t x : TarskiSet.{u}} :
    x ∈ FixedSubtrees t ↔ ∃ n, n ∈ RELAT_1.dom t ∧ x = TARSKI.pair n (TREES_2.subtree t n) :=
  TREES_2.mem_replaceSet _ _ _

/-- `TREES_9:15` (`Th15`): `[{}, t] ∈ FixedSubtrees t`. -/
theorem th15 {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    TARSKI.pair (∅ : TarskiSet.{u}) t ∈ FixedSubtrees t :=
  th14.mpr ⟨∅, TREES_1.th22 ht.2, by rw [th1 ht]⟩

theorem FixedSubtrees_subset {t : TarskiSet.{u}} :
    FixedSubtrees t ⊆ ZFMISC_1.product (RELAT_1.dom t) (Subtrees t) := fun x hx => by
  obtain ⟨n, hn, rfl⟩ := th14.mp hx
  exact ZFMISC_1.th87.mpr ⟨hn, th10.mpr ⟨n, hn, rfl⟩⟩

theorem FixedSubtrees_nonempty {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    FixedSubtrees t ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff _).mp (h ▸ th15 ht)

/-- `TREES_9:16`: `FixedSubtrees t1 = FixedSubtrees t2 → t1 = t2`. -/
theorem th16 {t1 t2 : TarskiSet.{u}}
    (ht1 : TREES_2.isDecoratedTree t1) (ht2 : TREES_2.isDecoratedTree t2)
    (heq : FixedSubtrees t1 = FixedSubtrees t2) : t1 = t2 := by
  have h1 := th15 ht1
  rw [heq] at h1
  obtain ⟨n, _, hpair⟩ := th14.mp h1
  obtain ⟨hn0, ht_eq⟩ := XTUPLE_0.th1 hpair
  rw [← hn0, th1 ht2] at ht_eq
  exact ht_eq

/-- `TREES_9:def 9`: `C-Subtrees t = { t|p | p ∈ dom t ∧ (p ∉ Leaves (dom t) ∨ t.p ∈ C) }`. -/
noncomputable def CSubtrees (C t : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_3.sep (Subtrees t) (fun x =>
    ∃ p, p ∈ RELAT_1.dom t ∧ x = TREES_2.subtree t p ∧
      (p ∉ TREES_1.Leaves (RELAT_1.dom t) ∨ FUNCT_1.apply t p ∈ C))

/-- `TREES_9:17` (`Th17`): characterization of `C-Subtrees t`. -/
theorem th17 {C t x : TarskiSet.{u}} :
    x ∈ CSubtrees C t ↔
      ∃ n, n ∈ RELAT_1.dom t ∧ x = TREES_2.subtree t n ∧
        (n ∉ TREES_1.Leaves (RELAT_1.dom t) ∨ FUNCT_1.apply t n ∈ C) := by
  rw [CSubtrees, TREES_3.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, hn, rfl, hcond⟩
    exact ⟨th10.mpr ⟨n, hn, rfl⟩, ⟨n, hn, rfl, hcond⟩⟩

theorem CSubtrees_subset (C t : TarskiSet.{u}) : CSubtrees C t ⊆ Subtrees t :=
  fun _ hx => ((TREES_3.sep_iff _ _ _).mp hx).1

/-- `TREES_9:18`: `C-Subtrees t = ∅ ↔ t is root ∧ t.{} ∉ C`. -/
theorem th18 {C t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    CSubtrees C t = (∅ : TarskiSet.{u}) ↔ isRoot t ∧ FUNCT_1.apply t ∅ ∉ C := by
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 ht.2
  constructor
  · intro he
    have hnot : ¬ ((∅ : TarskiSet.{u}) ∉ TREES_1.Leaves (RELAT_1.dom t) ∨ FUNCT_1.apply t ∅ ∈ C) :=
      fun hc => (XBOOLE_0.empty_iff t).mp (he ▸ th17.mpr ⟨∅, h0, (th1 ht).symm, hc⟩)
    have hleaf : (∅ : TarskiSet.{u}) ∈ TREES_1.Leaves (RELAT_1.dom t) :=
      Classical.byContradiction fun hnl => hnot (Or.inl hnl)
    exact ⟨(th4 ht).mpr hleaf, fun hc => hnot (Or.inr hc)⟩
  · rintro ⟨hroot, hnc⟩
    refine XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ?_
    obtain ⟨n, hn, _, hcond⟩ := th17.mp hx
    rw [hroot, TREES_1.th29] at hn
    have hn0 : n = ∅ := (TARSKI.def1 _ _).mp hn
    subst hn0
    rcases hcond with hnl | hc
    · exact hnl ((th4 ht).mp hroot)
    · exact hnc hc

/-- `TREES_9:def 10`: `C-ImmediateSubtrees t : C-Subtrees t → (Subtrees t)*`. -/
noncomputable def CImmediateSubtrees (C t : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (CSubtrees C t) (fun d =>
    Classical.epsilon (fun p => FINSEQ_1.isFinSequenceOf (Subtrees t) p ∧
      TREES_3.isDTreeYielding p ∧ d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p)))

private theorem exists_immediate_subtrees {t d : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hfb : dtreeIsFiniteBranching t)
    (hd_mem : d ∈ Subtrees t) :
    ∃ p, FINSEQ_1.isFinSequenceOf (Subtrees t) p ∧ TREES_3.isDTreeYielding p ∧
      d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p := by
  obtain ⟨n, hn, rfl⟩ := th10.mp hd_mem
  have hSub := TREES_2.def10 ht hn
  have hfb_sub : dtreeIsFiniteBranching (TREES_2.subtree t n) := by
    intro q hq
    rw [hSub.2.1] at hq
    have hnF := TREES_1.th19 ht.2 hn
    have hqF := TREES_1.th19 (TREES_1.subtree_isTree ht.2 hn) hq
    have hnq : FINSEQ_1.concat n q ∈ RELAT_1.dom t := (TREES_1.def6 hqF).mp hq
    -- succ (dom t | n) q injects into succ (dom t) (n ^ q) via r ↦ n ^ r
    have hsub : TREES_2.replaceSet (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t n)) q)
        (fun r => FINSEQ_1.concat n r) ⊆ TREES_2.succ (RELAT_1.dom t) (FINSEQ_1.concat n q) := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hy
      obtain ⟨hqk, k, hkN, hr_eq⟩ := (TREES_2.mem_succ _ _ _).mp hr; rw [hr_eq] at hqk ⊢
      rw [hSub.2.1] at hqk
      have hqkF : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) :=
        concat_isFinSeqOf hqF (FINSEQ_1.th74 (nat_mem_omega hkN))
      have hnqk : FINSEQ_1.concat n (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) ∈ RELAT_1.dom t :=
        (TREES_1.def6 hqkF).mp hqk
      rw [← FINSEQ_1.th32 hnF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence k)] at hnqk ⊢
      exact (TREES_2.th12 hkN).mpr hnqk
    have hfin_img : FINSET_1.isFinite (TREES_2.replaceSet (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t n)) q)
        (fun r => FINSEQ_1.concat n r)) := fin_of_subset (hfb _ hnq) hsub
    -- Bijection back via left-cancellation of n ^ _
    let f := Classical.choose (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t n)) q)
      (fun r => FINSEQ_1.concat n r))
    have hf := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t n)) q)
      (fun r => FINSEQ_1.concat n r))
    have hinj : FUNCT_1.isOneToOne f :=  fun x1 x2 hx1 hx2 heq => by
      rw [hf.2.1] at hx1 hx2
      rw [hf.2.2 x1 hx1, hf.2.2 x2 hx2] at heq
      have hx1F := TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx1)
      have hx2F := TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx2)
      exact concat_cancel_l hnF.1 hx1F.1 hx2F.1 heq
    have hrng : RELAT_1.rng f = TREES_2.replaceSet (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t n)) q)
        (fun r => FINSEQ_1.concat n r) := TARSKI.th1 fun y => by
      rw [FUNCT_1.def3 hf.1.2, TREES_2.mem_replaceSet, hf.2.1]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hf.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hf.2.2 x hx).symm⟩⟩
    exact fin_of_equipotent ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf.1, hinj, hf.2.1, hrng⟩) hfin_img
  obtain ⟨x, p, hp_fs, hp_dt, hteq⟩ := th8 hSub.1 hfb_sub
  have hx_eq : x = FUNCT_1.apply (TREES_2.subtree t n) ∅ := by
    rw [hteq, (TREES_4.def4 hp_fs hp_dt).2.2.1]
  subst hx_eq
  have hp_sub : FINSEQ_1.isFinSequenceOf (Subtrees t) p := by
    refine ⟨hp_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hp_fs.1.2).mp hy
    rw [← FINSEQ_1.def3 hp_fs] at hk
    obtain ⟨hkN, h1k, hkle⟩ := (FINSEQ_1.def1 _ _).mp hk
    obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
    have hilt : i <ᵉ FINSEQ_1.len p :=
      lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
        (nat_extReal (FINSEQ_1.len_isNatural hp_fs))
        ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
    -- Show p.(i+1) = (t|n) | <*i*> ∈ Subtrees (t|n) ⊆ Subtrees t
    have hpi_dt : TREES_2.isDecoratedTree (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) := hp_dt _ hy
    have hi_dom : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom (TREES_2.subtree t n) := by
      rw [hteq, TREES_4.th11 hp_fs hp_dt]
      refine Or.inr ⟨i, FUNCT_1.apply p (i +ᶜ FUNCT_3.one), ∅, hiN, hpi_dt,
        TREES_1.th22 hpi_dt.2, hilt, rfl, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).1.symm⟩
    have hpi_eq : FUNCT_1.apply p (i +ᶜ FUNCT_3.one) =
        TREES_2.subtree (TREES_2.subtree t n) (FINSEQ_1.singletonSeq i) := by
      have hSubI := TREES_2.def10 hSub.1 hi_dom
      have hdomI : RELAT_1.dom (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) =
          RELAT_1.dom (TREES_2.subtree (TREES_2.subtree t n) (FINSEQ_1.singletonSeq i)) := by
        rw [hSubI.2.1]
        refine TARSKI.th1 fun q => ?_
        constructor
        · intro hq
          have hqF := TREES_1.th19 hpi_dt.2 hq
          refine (TREES_1.def6 hqF).mpr ?_
          rw [hteq, TREES_4.th11 hp_fs hp_dt]
          exact Or.inr ⟨i, FUNCT_1.apply p (i +ᶜ FUNCT_3.one), q, hiN, hpi_dt, hq, hilt, rfl, rfl⟩
        · intro hq
          have hqF := TREES_1.th19 (TREES_1.subtree_isTree hSub.1.2 hi_dom) hq
          have hiq : FINSEQ_1.concat (FINSEQ_1.singletonSeq i) q ∈ RELAT_1.dom (TREES_2.subtree t n) :=
            (TREES_1.def6 hqF).mp hq
          rw [hteq, TREES_4.th11 hp_fs hp_dt] at hiq
          rcases hiq with h0 | ⟨j, Tj, r, hjN, _, hrTj, hjlt, hTjeq, heq⟩
          · exact absurd (concat_eq_empty_l (FINSEQ_1.singletonSeq_isFinSequence i) hqF.1 h0)
              ((fun h => by have hl := congrArg FINSEQ_1.len h; rw [FINSEQ_1.len_singletonSeq, FINSEQ_1.len_empty] at hl; exact zero_lt_one.2 hl.symm))
          · have hjF := TREES_1.th19 (hTjeq ▸ (hp_dt _ ((FUNCT_1.def3 hp_fs.1.2).mpr ⟨j +ᶜ FUNCT_3.one, by
              rw [← FINSEQ_1.def3 hp_fs]; exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hjN one_nat, one_le_add_one hjN,
                nat_add_one_le_of_lt hjN (FINSEQ_1.len_isNatural hp_fs) hjlt⟩, rfl⟩)).2) hrTj
            have h1 := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) heq
            have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq i) := by
              rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence i), FINSEQ_1.len_singletonSeq]
              exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_extReal one_nat), XXREAL_0.le_refl (nat_extReal one_nat)⟩
            have h1sj : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq j) := by
              rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence j), FINSEQ_1.len_singletonSeq]
              exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_extReal one_nat), XXREAL_0.le_refl (nat_extReal one_nat)⟩
            rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence i) hqF.1).2.1 _ h1s,
                (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence j) hjF.1).2.1 _ h1sj,
                (FINSEQ_1.def8 i).2, (FINSEQ_1.def8 j).2] at h1
            subst h1
            have hqr := concat_cancel_l (FINSEQ_1.singletonSeq_isFinSequence i) hqF.1 hjF.1 heq
            rw [hTjeq] at hrTj; exact hqr ▸ hrTj
      refine FUNCT_1.th2 hpi_dt.1 hSubI.1.1 hdomI fun q hq => ?_
      have hqSub : q ∈ TREES_1.subtree (RELAT_1.dom (TREES_2.subtree t n)) (FINSEQ_1.singletonSeq i) := by
        rw [← hSubI.2.1, ← hdomI]; exact hq
      rw [hSubI.2.2 q hqSub]
      have h12 := TREES_4.th12 (x := FUNCT_1.apply (TREES_2.subtree t n) ∅) hp_fs hp_dt hiN hpi_dt hq hilt rfl
      rw [hteq, h12]
    exact th13 ht hn _ (by rw [hpi_eq]; exact th10.mpr ⟨FINSEQ_1.singletonSeq i, hi_dom, rfl⟩)
  exact ⟨p, hp_sub, hp_dt, hteq⟩

theorem def10 {C t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t) :
    FUNCT_2.isFunctionOf (CImmediateSubtrees C t) (CSubtrees C t) (FINSEQ_1.finSeqs (Subtrees t)) ∧
    ∀ d, d ∈ CSubtrees C t → ∀ p, FINSEQ_1.isFinSequenceOf (Subtrees t) p →
      p = FUNCT_1.apply (CImmediateSubtrees C t) d →
      d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CSubtrees C t) (fun d =>
    Classical.epsilon (fun p => FINSEQ_1.isFinSequenceOf (Subtrees t) p ∧
      TREES_3.isDTreeYielding p ∧ d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p)))
  have hval : ∀ d, d ∈ CSubtrees C t →
      FINSEQ_1.isFinSequenceOf (Subtrees t) (FUNCT_1.apply (CImmediateSubtrees C t) d) ∧
      TREES_3.isDTreeYielding (FUNCT_1.apply (CImmediateSubtrees C t) d) ∧
      d = TREES_4.joinDTree (FUNCT_1.apply d ∅) (FUNCT_1.apply (CImmediateSubtrees C t) d) := by
    intro d hd
    unfold CImmediateSubtrees
    rw [hspec.2.2 d hd]
    exact Classical.epsilon_spec (exists_immediate_subtrees ht hfb (CSubtrees_subset C t d hd))
  have hfunOf : FUNCT_2.isFunctionOf (CImmediateSubtrees C t) (CSubtrees C t) (FINSEQ_1.finSeqs (Subtrees t)) :=
    mk_isFunctionOf hspec.1 hspec.2.1 (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
      rw [hspec.2.1] at hd
      exact (FINSEQ_1.def11 _ _).mpr (hval d hd).1) (finSeqs_nonempty _)
  exact ⟨hfunOf, fun d hd p _ hp => hp ▸ (hval d hd).2.2⟩

theorem def10_uniq {C t f : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t)
    (hf : FUNCT_2.isFunctionOf f (CSubtrees C t) (FINSEQ_1.finSeqs (Subtrees t)))
    (hspec : ∀ d, d ∈ CSubtrees C t → ∀ p, FINSEQ_1.isFinSequenceOf (Subtrees t) p →
      p = FUNCT_1.apply f d → d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p) :
    f = CImmediateSubtrees C t := by
  obtain ⟨hg, hgspec⟩ := def10 (C := C) ht hfb
  have hff := FUNCT_2.functionOf_isFunction hf
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = CSubtrees C t := hf.2.1 (finSeqs_nonempty _)
  have hdomg : RELAT_1.dom (CImmediateSubtrees C t) = CSubtrees C t := hg.2.1 (finSeqs_nonempty _)
  refine FUNCT_1.th2 hff hgf (hdomf.trans hdomg.symm) fun d hd => ?_
  have hdC : d ∈ CSubtrees C t := hdomf ▸ hd
  have hrngf : RELAT_1.rng f ⊆ FINSEQ_1.finSeqs (Subtrees t) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨ha, rfl⟩))).2
  have hrngg : RELAT_1.rng (CImmediateSubtrees C t) ⊆ FINSEQ_1.finSeqs (Subtrees t) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hgf.2).mp hy
    exact (ZFMISC_1.th87.mp (hg.1.2 _ ((FUNCT_1.th1 hgf.2).mpr ⟨ha, rfl⟩))).2
  have hpf : FINSEQ_1.isFinSequenceOf (Subtrees t) (FUNCT_1.apply f d) :=
    (FINSEQ_1.def11 _ _).mp (hrngf _ ((FUNCT_1.def3 hff.2).mpr ⟨d, hd, rfl⟩))
  have hpg : FINSEQ_1.isFinSequenceOf (Subtrees t) (FUNCT_1.apply (CImmediateSubtrees C t) d) :=
    (FINSEQ_1.def11 _ _).mp (hrngg _ ((FUNCT_1.def3 hgf.2).mpr ⟨d, hdomg.symm ▸ hdC, rfl⟩))
  have hdtf : TREES_3.isDTreeYielding (FUNCT_1.apply f d) :=
    fun y hy => Subtrees_isConstitutedDTrees ht y (hpf.2 y hy)
  have hdtg : TREES_3.isDTreeYielding (FUNCT_1.apply (CImmediateSubtrees C t) d) :=
    fun y hy => Subtrees_isConstitutedDTrees ht y (hpg.2 y hy)
  have heq1 := hspec d hdC _ hpf rfl
  have heq2 := hgspec d hdC _ hpg rfl
  exact (TREES_4.th15 hpf.1 hpg.1 hdtf hdtg (heq1.symm.trans heq2)).2

/-- `TREES_9:def 11`: `Subtrees X = ⋃ { Subtrees t | t ∈ X }` for a set `X` of decorated trees. -/
noncomputable def SubtreesSet (X : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (TREES_2.replaceSet X (fun t => Subtrees t))

/-- `TREES_9:19` (`Th19`): `x ∈ Subtrees X ↔ ∃ t ∈ X, ∃ n ∈ dom t, x = t|n`. -/
theorem th19 {X x : TarskiSet.{u}} :
    x ∈ SubtreesSet X ↔ ∃ t, t ∈ X ∧ ∃ n, n ∈ RELAT_1.dom t ∧ x = TREES_2.subtree t n := by
  rw [SubtreesSet, TARSKI.def4]
  constructor
  · rintro ⟨S, hxS, hS⟩
    obtain ⟨t, ht, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
    obtain ⟨n, hn, rfl⟩ := th10.mp hxS
    exact ⟨t, ht, n, hn, rfl⟩
  · rintro ⟨t, ht, n, hn, rfl⟩
    exact ⟨Subtrees t, th10.mpr ⟨n, hn, rfl⟩, (TREES_2.mem_replaceSet _ _ _).mpr ⟨t, ht, rfl⟩⟩

theorem SubtreesSet_isConstitutedDTrees {X : TarskiSet.{u}} (hX : TREES_3.isConstitutedDTrees X) :
    TREES_3.isConstitutedDTrees (SubtreesSet X) := fun x hx => by
  obtain ⟨t, ht, n, hn, rfl⟩ := th19.mp hx
  exact (TREES_2.def10 (hX t ht) hn).1

theorem SubtreesSet_nonempty {X : TarskiSet.{u}}
    (hX : TREES_3.isConstitutedDTrees X) (hne : X ≠ ∅) : SubtreesSet X ≠ ∅ := by
  obtain ⟨t, ht⟩ := XBOOLE_0.th7 hne
  exact fun h => (XBOOLE_0.empty_iff t).mp (h ▸ th19.mpr ⟨t, ht, ∅, TREES_1.th22 (hX t ht).2, (th1 (hX t ht)).symm⟩)

theorem SubtreesSet_subset_TreesOf {D X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hX : X ⊆ TREES_3.TreesOf D) : SubtreesSet X ⊆ TREES_3.TreesOf D := fun x hx => by
  obtain ⟨t, ht, n, hn, rfl⟩ := th19.mp hx
  exact Subtrees_subset_TreesOf _hD (TREES_3.def7_iff.mp (hX t ht)) _ (th10.mpr ⟨n, hn, rfl⟩)

theorem SubtreesSet_subset_FinTreesOf {D X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hX : X ⊆ TREES_3.FinTreesOf D) : SubtreesSet X ⊆ TREES_3.FinTreesOf D := fun x hx => by
  obtain ⟨t, ht, n, hn, rfl⟩ := th19.mp hx
  obtain ⟨hdt, hfin⟩ := TREES_3.def8_iff.mp (hX t ht)
  exact Subtrees_subset_FinTreesOf _hD hdt ((FINSET_1.th10 hdt.1.1).mp hfin) _ (th10.mpr ⟨n, hn, rfl⟩)

/-- `TREES_9:20`: `t ∈ X → t ∈ Subtrees X`. -/
theorem th20 {X t : TarskiSet.{u}} (hX : TREES_3.isConstitutedDTrees X) (ht : t ∈ X) :
    t ∈ SubtreesSet X :=
  th19.mpr ⟨t, ht, ∅, TREES_1.th22 (hX t ht).2, (th1 (hX t ht)).symm⟩

/-- `TREES_9:21`: `X ⊆ Y → Subtrees X ⊆ Subtrees Y`. -/
theorem th21 {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) : SubtreesSet X ⊆ SubtreesSet Y := fun x hx => by
  obtain ⟨t, ht, n, hn, rfl⟩ := th19.mp hx
  exact th19.mpr ⟨t, hXY t ht, n, hn, rfl⟩

/-- `TREES_9:22`: `Subtrees {t} = Subtrees t`. -/
theorem th22 (t : TarskiSet.{u}) : SubtreesSet (TARSKI.singleton t) = Subtrees t :=
  TARSKI.th1 fun x => by
    rw [th19, th10]
    constructor
    · rintro ⟨s, hs, n, hn, rfl⟩; rw [(TARSKI.def1 _ _).mp hs] at hn ⊢; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨t, (TARSKI.def1 _ _).mpr rfl, n, hn, rfl⟩

/-- `TREES_9:23`: `Subtrees X = union { Subtrees t | t ∈ X }`. -/
theorem th23 (X : TarskiSet.{u}) :
    SubtreesSet X = TARSKI.union (TREES_2.replaceSet X (fun t => Subtrees t)) := rfl

/-- `TREES_9:def 12`: `C-Subtrees X`. -/
noncomputable def CSubtreesSet (C X : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (TREES_2.replaceSet X (fun t => CSubtrees C t))

/-- `TREES_9:24` (`Th24`): characterization of `C-Subtrees X`. -/
theorem th24 {C X x : TarskiSet.{u}} :
    x ∈ CSubtreesSet C X ↔
      ∃ t, t ∈ X ∧ ∃ n, n ∈ RELAT_1.dom t ∧ x = TREES_2.subtree t n ∧
        (n ∉ TREES_1.Leaves (RELAT_1.dom t) ∨ FUNCT_1.apply t n ∈ C) := by
  rw [CSubtreesSet, TARSKI.def4]
  constructor
  · rintro ⟨S, hxS, hS⟩
    obtain ⟨t, ht, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
    obtain ⟨n, hn, rfl, hcond⟩ := th17.mp hxS
    exact ⟨t, ht, n, hn, rfl, hcond⟩
  · rintro ⟨t, ht, n, hn, rfl, hcond⟩
    exact ⟨CSubtrees C t, th17.mpr ⟨n, hn, rfl, hcond⟩, (TREES_2.mem_replaceSet _ _ _).mpr ⟨t, ht, rfl⟩⟩

theorem CSubtreesSet_subset (C X : TarskiSet.{u}) : CSubtreesSet C X ⊆ SubtreesSet X := fun x hx => by
  obtain ⟨t, ht, n, hn, rfl, _⟩ := th24.mp hx
  exact th19.mpr ⟨t, ht, n, hn, rfl⟩

/-- `TREES_9:25`: `C-Subtrees X = ∅ ↔ ∀ t ∈ X, t is root ∧ t.{} ∉ C`. -/
theorem th25 {C X : TarskiSet.{u}} (hX : TREES_3.isConstitutedDTrees X) :
    CSubtreesSet C X = (∅ : TarskiSet.{u}) ↔
      ∀ t, t ∈ X → isRoot t ∧ FUNCT_1.apply t ∅ ∉ C := by
  constructor
  · intro he t ht
    refine (th18 (hX t ht)).mp (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ?_)
    obtain ⟨n, hn, rfl, hc⟩ := th17.mp hx
    exact (XBOOLE_0.empty_iff _).mp (he ▸ th24.mpr ⟨t, ht, n, hn, rfl, hc⟩)
  · intro hall
    refine XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ?_
    obtain ⟨t, ht, n, hn, rfl, hc⟩ := th24.mp hx
    have he := (th18 (hX t ht)).mpr (hall t ht)
    exact (XBOOLE_0.empty_iff _).mp (he ▸ th17.mpr ⟨n, hn, rfl, hc⟩)

/-- `TREES_9:26`: `C-Subtrees {t} = C-Subtrees t`. -/
theorem th26 (C t : TarskiSet.{u}) : CSubtreesSet C (TARSKI.singleton t) = CSubtrees C t :=
  TARSKI.th1 fun x => by
    rw [th24, th17]
    constructor
    · rintro ⟨s, hs, n, hn, rfl, hc⟩; rw [(TARSKI.def1 _ _).mp hs] at hn hc ⊢; exact ⟨n, hn, rfl, hc⟩
    · rintro ⟨n, hn, rfl, hc⟩; exact ⟨t, (TARSKI.def1 _ _).mpr rfl, n, hn, rfl, hc⟩

/-- `TREES_9:27`: `C-Subtrees X = union { C-Subtrees t | t ∈ X }`. -/
theorem th27 (C X : TarskiSet.{u}) :
    CSubtreesSet C X = TARSKI.union (TREES_2.replaceSet X (fun t => CSubtrees C t)) := rfl

/-- `TREES_9:def 13`: `C-ImmediateSubtrees X : C-Subtrees X → (Subtrees X)*`. -/
noncomputable def CImmediateSubtreesSet (C X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (CSubtreesSet C X) (fun d =>
    Classical.epsilon (fun p => FINSEQ_1.isFinSequenceOf (SubtreesSet X) p ∧
      TREES_3.isDTreeYielding p ∧ d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p)))

theorem def13 {C X : TarskiSet.{u}} (hX : TREES_3.isConstitutedDTrees X)
    (hfb : ∀ t, t ∈ X → dtreeIsFiniteBranching t) :
    FUNCT_2.isFunctionOf (CImmediateSubtreesSet C X) (CSubtreesSet C X) (FINSEQ_1.finSeqs (SubtreesSet X)) ∧
    ∀ d, d ∈ CSubtreesSet C X → ∀ p, FINSEQ_1.isFinSequenceOf (SubtreesSet X) p →
      p = FUNCT_1.apply (CImmediateSubtreesSet C X) d →
      d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p := by
  have hex : ∀ d, d ∈ CSubtreesSet C X →
      ∃ p, FINSEQ_1.isFinSequenceOf (SubtreesSet X) p ∧ TREES_3.isDTreeYielding p ∧
        d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p := by
    intro d hd
    obtain ⟨t, ht, n, hn, rfl, _⟩ := th24.mp hd
    obtain ⟨p, hp, hdt, heq⟩ := exists_immediate_subtrees (hX t ht) (hfb t ht) (th10.mpr ⟨n, hn, rfl⟩)
    refine ⟨p, ⟨hp.1, fun y hy => ?_⟩, hdt, heq⟩
    obtain ⟨m, hm, rfl⟩ := th10.mp (hp.2 y hy)
    exact th19.mpr ⟨t, ht, m, hm, rfl⟩
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CSubtreesSet C X) (fun d =>
    Classical.epsilon (fun p => FINSEQ_1.isFinSequenceOf (SubtreesSet X) p ∧
      TREES_3.isDTreeYielding p ∧ d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p)))
  have hval : ∀ d, d ∈ CSubtreesSet C X →
      FINSEQ_1.isFinSequenceOf (SubtreesSet X) (FUNCT_1.apply (CImmediateSubtreesSet C X) d) ∧
      TREES_3.isDTreeYielding (FUNCT_1.apply (CImmediateSubtreesSet C X) d) ∧
      d = TREES_4.joinDTree (FUNCT_1.apply d ∅) (FUNCT_1.apply (CImmediateSubtreesSet C X) d) := by
    intro d hd; unfold CImmediateSubtreesSet; rw [hspec.2.2 d hd]; exact Classical.epsilon_spec (hex d hd)
  refine ⟨mk_isFunctionOf hspec.1 hspec.2.1 (fun y hy => by
    obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at hd
    exact (FINSEQ_1.def11 _ _).mpr (hval d hd).1) (finSeqs_nonempty _),
    fun d hd p _ hp => hp ▸ (hval d hd).2.2⟩

theorem def13_uniq {C X f : TarskiSet.{u}} (hX : TREES_3.isConstitutedDTrees X)
    (hfb : ∀ t, t ∈ X → dtreeIsFiniteBranching t)
    (hf : FUNCT_2.isFunctionOf f (CSubtreesSet C X) (FINSEQ_1.finSeqs (SubtreesSet X)))
    (hspec : ∀ d, d ∈ CSubtreesSet C X → ∀ p, FINSEQ_1.isFinSequenceOf (SubtreesSet X) p →
      p = FUNCT_1.apply f d → d = TREES_4.joinDTree (FUNCT_1.apply d ∅) p) :
    f = CImmediateSubtreesSet C X := by
  obtain ⟨hg, hgspec⟩ := def13 (C := C) hX hfb
  have hff := FUNCT_2.functionOf_isFunction hf
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = CSubtreesSet C X := hf.2.1 (finSeqs_nonempty _)
  have hdomg : RELAT_1.dom (CImmediateSubtreesSet C X) = CSubtreesSet C X := hg.2.1 (finSeqs_nonempty _)
  refine FUNCT_1.th2 hff hgf (hdomf.trans hdomg.symm) fun d hd => ?_
  have hdC : d ∈ CSubtreesSet C X := hdomf ▸ hd
  have hrngf : RELAT_1.rng f ⊆ FINSEQ_1.finSeqs (SubtreesSet X) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨ha, rfl⟩))).2
  have hrngg : RELAT_1.rng (CImmediateSubtreesSet C X) ⊆ FINSEQ_1.finSeqs (SubtreesSet X) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hgf.2).mp hy
    exact (ZFMISC_1.th87.mp (hg.1.2 _ ((FUNCT_1.th1 hgf.2).mpr ⟨ha, rfl⟩))).2
  have hpf : FINSEQ_1.isFinSequenceOf (SubtreesSet X) (FUNCT_1.apply f d) :=
    (FINSEQ_1.def11 _ _).mp (hrngf _ ((FUNCT_1.def3 hff.2).mpr ⟨d, hd, rfl⟩))
  have hpg : FINSEQ_1.isFinSequenceOf (SubtreesSet X) (FUNCT_1.apply (CImmediateSubtreesSet C X) d) :=
    (FINSEQ_1.def11 _ _).mp (hrngg _ ((FUNCT_1.def3 hgf.2).mpr ⟨d, hdomg.symm ▸ hdC, rfl⟩))
  have hdtf : TREES_3.isDTreeYielding (FUNCT_1.apply f d) :=
    fun y hy => SubtreesSet_isConstitutedDTrees hX y (hpf.2 y hy)
  have hdtg : TREES_3.isDTreeYielding (FUNCT_1.apply (CImmediateSubtreesSet C X) d) :=
    fun y hy => SubtreesSet_isConstitutedDTrees hX y (hpg.2 y hy)
  exact (TREES_4.th15 hpf.1 hpg.1 hdtf hdtg ((hspec d hdC _ hpf rfl).symm.trans (hgspec d hdC _ hpg rfl))).2

/-! ## Successor Sequence Properties and Prefix Restrictions (`Th28`–`Th42`) -/

/-- Registration: every `Tree` has an empty element (`∅ ∈ t`). -/
theorem exists_empty_mem_tree {t : TarskiSet.{u}} (ht : TREES_1.isTree t) :
    ∃ p, p ∈ t ∧ p = (∅ : TarskiSet.{u}) :=
  ⟨∅, TREES_1.th22 ht, rfl⟩

/-- `TREES_9:28`: for finite-branching `DecoratedTree t` and `p ∈ dom t`,
    `len succ(t, p) = len (p succ) ∧ dom succ(t, p) = dom (p succ)`. -/
theorem th28 {t p : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t) (hp : p ∈ RELAT_1.dom t) :
    FINSEQ_1.len (dtreeSucc t p) = FINSEQ_1.len (nodeSucc (RELAT_1.dom t) p) ∧
    RELAT_1.dom (dtreeSucc t p) = RELAT_1.dom (nodeSucc (RELAT_1.dom t) p) := by
  obtain ⟨_, hfs, _, hrng, _⟩ := def5 ht.2 hfb hp
  obtain ⟨hfs_s, _⟩ := def6 ht hfb hp
  have hdom : RELAT_1.dom (dtreeSucc t p) = RELAT_1.dom (nodeSucc (RELAT_1.dom t) p) :=
    RELAT_1.th27 (hrng.symm ▸ TREES_2.succ_subset (RELAT_1.dom t) p)
  have hlen : FINSEQ_1.len (dtreeSucc t p) = FINSEQ_1.len (nodeSucc (RELAT_1.dom t) p) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs_s) (FINSEQ_1.len_isNatural hfs.1)
      ((FINSEQ_1.def3 hfs_s).trans (hdom.trans (FINSEQ_1.def3 hfs.1).symm))
  exact ⟨hlen, hdom⟩

/-- `TREES_9:29` (`Th29`): for `p : FinTree-yielding FinSequence` and `n = ∅ ∈ tree p`,
    `card (succ n) = len p`. -/
theorem th29 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hpt : TREES_3.isTreeYielding p) (hn : n = (∅ : TarskiSet.{u})) :
    CARD_1.card (TREES_2.succ (TREES_3.treeSeq p) n) = FINSEQ_1.len p := by
  subst hn
  have hseq_eq : TREES_2.succ (TREES_3.treeSeq p) ∅ =
      TREES_2.replaceSet (FINSEQ_1.len p) (fun k => FINSEQ_1.concat (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq k)) := by
    refine TARSKI.th1 fun x => ?_
    rw [TREES_2.mem_succ, TREES_2.mem_replaceSet]
    constructor
    · rintro ⟨hxT, k, hkN, rfl⟩
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).2] at hxT
      have h1 := (TREES_3.th49 hp hpt).1 (FINSEQ_1.singletonSeq k)
      have hxL : FINSEQ_1.singletonSeq k ∈ TREES_2.level (TREES_3.treeSeq p) FUNCT_3.one :=
        (TREES_2.mem_level _ _ _).mpr ⟨hxT, FINSEQ_1.len_singletonSeq k⟩
      obtain ⟨m, hmN, hmlt, hkm⟩ := h1.mp hxL
      have heq := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) hkm
      rw [(FINSEQ_1.def8 k).2, (FINSEQ_1.def8 m).2] at heq
      subst heq
      exact ⟨k, (nat_lt_iff_mem hkN (FINSEQ_1.len_isNatural hp)).mp hmlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hkN := mem_nat_isNat (FINSEQ_1.len_isNatural hp) hk
      have hklt := (nat_lt_iff_mem hkN (FINSEQ_1.len_isNatural hp)).mpr hk
      have hxL : FINSEQ_1.singletonSeq k ∈ TREES_2.level (TREES_3.treeSeq p) FUNCT_3.one :=
        ((TREES_3.th49 hp hpt).1 _).mpr ⟨k, hkN, hklt, rfl⟩
      have hxT : FINSEQ_1.singletonSeq k ∈ TREES_3.treeSeq p := ((TREES_2.mem_level _ _ _).mp hxL).1
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).2]
      exact ⟨hxT, k, hkN, ((FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).2).symm⟩
  rw [hseq_eq]
  exact card_succ_seg FINSEQ_1.empty_isFinSequence (FINSEQ_1.len_isNatural hp)

/-- `TREES_9:30`: for `t = x-tree p` and `n = ∅ ∈ dom t`, `succ(t, n) = roots p`. -/
theorem th30 {t x p n : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t)
    (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hteq : t = TREES_4.joinDTree x p) (hn : n = (∅ : TarskiSet.{u})) :
    dtreeSucc t n = TREES_3.roots p := by
  subst hn
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 ht.2
  obtain ⟨hfs_s, _⟩ := def6 ht hfb h0
  obtain ⟨_, hfs_n, hlen_n, _, happ_n⟩ := def5 ht.2 hfb h0
  obtain ⟨hfs_r, hdom_r, happ_r⟩ := TREES_3.def18 hp hdt
  obtain ⟨hdoms_fs, hdoms_ty⟩ := TREES_3.doms_isFinSequence hp hdt
  have hdoms_len : FINSEQ_1.len (FUNCT_6.doms p) = FINSEQ_1.len p := by
    have hfp : FUNCOP_1.isFunctionYielding p := fun x hx =>
      (hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨x, hx, rfl⟩)).1
    have hdd : RELAT_1.dom (FUNCT_6.doms p) = RELAT_1.dom p := FUNCT_6.th59 hp.1 hfp
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hdoms_fs) (FINSEQ_1.len_isNatural hp)
      ((FINSEQ_1.def3 hdoms_fs).trans (hdd.trans (FINSEQ_1.def3 hp).symm))
  have hcard : CARD_1.card (TREES_2.succ (RELAT_1.dom t) ∅) = FINSEQ_1.len p := by
    rw [hteq, TREES_4.th10 hp hdt, th29 hdoms_fs hdoms_ty rfl, hdoms_len]
  have hlen_r : FINSEQ_1.len (TREES_3.roots p) = FINSEQ_1.len p :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs_r) (FINSEQ_1.len_isNatural hp)
      ((FINSEQ_1.def3 hfs_r).trans (hdom_r.trans (FINSEQ_1.def3 hp).symm))
  have hlen_eq : FINSEQ_1.len (dtreeSucc t ∅) = FINSEQ_1.len (TREES_3.roots p) := by
    rw [(th28 ht hfb h0).1, hlen_n, hcard, hlen_r]
  refine FINSEQ_1.th14 hfs_s hfs_r hlen_eq fun k hkN h1k hkle => ?_
  obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
  have hdom_s := (th28 ht hfb h0).2
  have hk_dom_s : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (dtreeSucc t ∅) := by
    rw [← FINSEQ_1.def3 hfs_s]; exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hkle⟩
  have hk_dom_n : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom t) ∅) := hdom_s ▸ hk_dom_s
  have hilt : i <ᵉ FINSEQ_1.len p := by
    rw [← hlen_r, ← hlen_eq]
    exact lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
      (nat_extReal (FINSEQ_1.len_isNatural hfs_s))
      ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
  have hk_dom_p : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hiN one_nat, one_le_add_one hiN,
      nat_add_one_le_of_lt hiN (FINSEQ_1.len_isNatural hp) hilt⟩
  have hpi_dt : TREES_2.isDecoratedTree (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) :=
    hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨i +ᶜ FUNCT_3.one, hk_dom_p, rfl⟩)
  unfold dtreeSucc
  obtain ⟨Ti, _, hTi_eq, hTi_root⟩ := happ_r (i +ᶜ FUNCT_3.one) hk_dom_p
  rw [FUNCT_1.th13 hfs_n.1.1.2 ht.1.2 hk_dom_n,
      happ_n i hiN (by rw [hlen_n, hcard]; exact hilt),
      (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).2,
      hTi_root, hTi_eq]
  have h12 := TREES_4.th12 (x := x) hp hdt hiN hpi_dt (TREES_1.th22 hpi_dt.2) hilt rfl
  rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).1] at h12
  rw [hteq, h12]

/-- Registration: if `T` is finite-branching `DecoratedTree` and `t ∈ dom T`,
    then `T|t` is finite-branching. -/
theorem subtree_isFiniteBranching {T t : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hfb : dtreeIsFiniteBranching T) (ht : t ∈ RELAT_1.dom T) :
    dtreeIsFiniteBranching (TREES_2.subtree T t) := by
  have hSub := TREES_2.def10 hT ht
  intro q hq
  rw [hSub.2.1] at hq
  have htF := TREES_1.th19 hT.2 ht
  have hqF := TREES_1.th19 (TREES_1.subtree_isTree hT.2 ht) hq
  have htq : FINSEQ_1.concat t q ∈ RELAT_1.dom T := (TREES_1.def6 hqF).mp hq
  have hsub : TREES_2.replaceSet (TREES_2.succ (RELAT_1.dom (TREES_2.subtree T t)) q)
      (fun r => FINSEQ_1.concat t r) ⊆ TREES_2.succ (RELAT_1.dom T) (FINSEQ_1.concat t q) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hy
    obtain ⟨hqk, k, hkN, hr_eq⟩ := (TREES_2.mem_succ _ _ _).mp hr
    rw [hr_eq] at hqk ⊢
    rw [hSub.2.1] at hqk
    have hqkF : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) :=
      concat_isFinSeqOf hqF (FINSEQ_1.th74 (nat_mem_omega hkN))
    have htqk : FINSEQ_1.concat t (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) ∈ RELAT_1.dom T :=
      (TREES_1.def6 hqkF).mp hqk
    rw [← FINSEQ_1.th32 htF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence k)] at htqk ⊢
    exact (TREES_2.th12 hkN).mpr htqk
  let f := Classical.choose (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree T t)) q)
    (fun r => FINSEQ_1.concat t r))
  have hf := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree T t)) q)
    (fun r => FINSEQ_1.concat t r))
  have hinj : FUNCT_1.isOneToOne f := fun x1 x2 hx1 hx2 heq => by
    rw [hf.2.1] at hx1 hx2
    rw [hf.2.2 x1 hx1, hf.2.2 x2 hx2] at heq
    exact concat_cancel_l htF.1 (TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx1)).1
      (TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx2)).1 heq
  have hrng : RELAT_1.rng f = TREES_2.replaceSet (TREES_2.succ (RELAT_1.dom (TREES_2.subtree T t)) q)
      (fun r => FINSEQ_1.concat t r) := TARSKI.th1 fun y => by
    rw [FUNCT_1.def3 hf.1.2, TREES_2.mem_replaceSet, hf.2.1]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hf.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hf.2.2 x hx).symm⟩⟩
  exact fin_of_equipotent ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf.1, hinj, hf.2.1, hrng⟩)
    (fin_of_subset (hfb _ htq) hsub)

/-- `TREES_9:31`: for finite-branching `DecoratedTree t`, `p ∈ dom t`, `q ∈ dom (t|p)`,
    `succ(t, p ^ q) = succ(t|p, q)`. -/
theorem th31 {t p q : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hfb : dtreeIsFiniteBranching t) (hp : p ∈ RELAT_1.dom t)
    (hq : q ∈ RELAT_1.dom (TREES_2.subtree t p)) :
    dtreeSucc t (FINSEQ_1.concat p q) = dtreeSucc (TREES_2.subtree t p) q := by
  have hSub := TREES_2.def10 ht hp
  have hfb_sub := subtree_isFiniteBranching ht hfb hp
  have hpF := TREES_1.th19 ht.2 hp
  have hqF := TREES_1.th19 hSub.1.2 hq
  have hpq : FINSEQ_1.concat p q ∈ RELAT_1.dom t := (TREES_1.def6 hqF).mp (hSub.2.1 ▸ hq)
  obtain ⟨hfs1, _⟩ := def6 ht hfb hpq
  obtain ⟨hfs2, _⟩ := def6 hSub.1 hfb_sub hq
  obtain ⟨_, hns1, hlen1, _, happ1⟩ := def5 ht.2 hfb hpq
  obtain ⟨_, hns2, hlen2, _, happ2⟩ := def5 hSub.1.2 hfb_sub hq
  -- Show card (succ (dom t) (p ^ q)) = card (succ (dom (t|p)) q) via bijection r ↦ p ^ r
  have hcard_eq : CARD_1.card (TREES_2.succ (RELAT_1.dom t) (FINSEQ_1.concat p q)) =
      CARD_1.card (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t p)) q) := by
    let f := Classical.choose (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t p)) q)
      (fun r => FINSEQ_1.concat p r))
    have hf := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_2.succ (RELAT_1.dom (TREES_2.subtree t p)) q)
      (fun r => FINSEQ_1.concat p r))
    have hinj : FUNCT_1.isOneToOne f := fun x1 x2 hx1 hx2 heq => by
      rw [hf.2.1] at hx1 hx2; rw [hf.2.2 x1 hx1, hf.2.2 x2 hx2] at heq
      exact concat_cancel_l hpF.1 (TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx1)).1
        (TREES_1.th19 hSub.1.2 (TREES_2.succ_subset _ _ _ hx2)).1 heq
    have hrng : RELAT_1.rng f = TREES_2.succ (RELAT_1.dom t) (FINSEQ_1.concat p q) := TARSKI.th1 fun y => by
      rw [FUNCT_1.def3 hf.1.2, hf.2.1]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [hf.2.2 r hr]
        obtain ⟨hrD, k, hkN, hr_eq⟩ := (TREES_2.mem_succ _ _ _).mp hr
        rw [hr_eq] at hrD ⊢
        have hqkF := concat_isFinSeqOf hqF (FINSEQ_1.th74 (nat_mem_omega hkN))
        have hpqk : FINSEQ_1.concat p (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) ∈ RELAT_1.dom t :=
          (TREES_1.def6 hqkF).mp (hSub.2.1 ▸ hrD)
        rw [← FINSEQ_1.th32 hpF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence k)] at hpqk ⊢
        exact (TREES_2.th12 hkN).mpr hpqk
      · intro hy
        obtain ⟨hyD, k, hkN, hy_eq⟩ := (TREES_2.mem_succ _ _ _).mp hy
        rw [hy_eq] at hyD ⊢
        have hqkF := concat_isFinSeqOf hqF (FINSEQ_1.th74 (nat_mem_omega hkN))
        have hpqk : FINSEQ_1.concat p (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) ∈ RELAT_1.dom t := by
          rwa [← FINSEQ_1.th32 hpF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence k)]
        have hqk_sub : FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) ∈ RELAT_1.dom (TREES_2.subtree t p) := by
          rw [hSub.2.1]; exact (TREES_1.def6 hqkF).mpr hpqk
        have hmem : FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) ∈ TREES_2.succ (RELAT_1.dom (TREES_2.subtree t p)) q :=
          (TREES_2.th12 hkN).mpr hqk_sub
        refine ⟨FINSEQ_1.concat q (FINSEQ_1.singletonSeq k), hmem, ?_⟩
        rw [hf.2.2 _ hmem, FINSEQ_1.th32 hpF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence k)]
    exact ((CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf.1, hinj, hf.2.1, hrng⟩)).symm
  have hlen_eq : FINSEQ_1.len (dtreeSucc t (FINSEQ_1.concat p q)) =
      FINSEQ_1.len (dtreeSucc (TREES_2.subtree t p) q) := by
    rw [(th28 ht hfb hpq).1, (th28 hSub.1 hfb_sub hq).1, hlen1, hlen2, hcard_eq]
  refine FINSEQ_1.th14 hfs1 hfs2 hlen_eq fun k hkN h1k hkle => ?_
  obtain ⟨i, hiN, rfl⟩ := exists_add_one_of_pos hkN h1k
  have hilt : i <ᵉ FINSEQ_1.len (nodeSucc (RELAT_1.dom t) (FINSEQ_1.concat p q)) := by
    rw [← (th28 ht hfb hpq).1]
    exact lt_of_lt_of_le (nat_extReal hiN) (nat_extReal (NAT_1.add_isNatural hiN one_nat))
      (nat_extReal (FINSEQ_1.len_isNatural hfs1))
      ((nat_lt_succ_iff hiN hiN).mpr (XXREAL_0.le_refl (nat_extReal hiN))) hkle
  have hilt2 : i <ᵉ FINSEQ_1.len (nodeSucc (RELAT_1.dom (TREES_2.subtree t p)) q) := by
    rw [hlen2, ← hcard_eq, ← hlen1]; exact hilt
  have hk1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom t) (FINSEQ_1.concat p q)) := by
    rw [← (th28 ht hfb hpq).2, ← FINSEQ_1.def3 hfs1]
    exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hkle⟩
  have hk2 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom (TREES_2.subtree t p)) q) := by
    rw [← (th28 hSub.1 hfb_sub hq).2, ← FINSEQ_1.def3 hfs2, ← hlen_eq]
    exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hkle⟩
  unfold dtreeSucc
  rw [FUNCT_1.th13 hns1.1.1.2 ht.1.2 hk1, FUNCT_1.th13 hns2.1.1.2 hSub.1.1.2 hk2,
      happ1 i hiN hilt, happ2 i hiN hilt2]
  have hqi_sub : FINSEQ_1.concat q (FINSEQ_1.singletonSeq i) ∈ TREES_1.subtree (RELAT_1.dom t) p := by
    rw [← hSub.2.1]
    exact TREES_2.succ_subset _ _ _ ((th7 hSub.1.2 hfb_sub hq hiN).mpr (hlen2 ▸ hilt2))
  rw [hSub.2.2 _ hqi_sub, FINSEQ_1.th32 hpF.1 hqF.1 (FINSEQ_1.singletonSeq_isFinSequence i)]

/-- `TREES_9:32` (`Th32`): for `n : NAT` and `r : FinSequence`,
    `r | Seg n` is a `FinSequence` and a prefix of `r` (`⊆ r`). -/
theorem th32 {n r : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hr : FINSEQ_1.isFinSequence r) :
    ∃ q, FINSEQ_1.isFinSequence q ∧ q = RELAT_1.restrict r (FINSEQ_1.Seg n) ∧ q ⊆ r :=
  ⟨RELAT_1.restrict r (FINSEQ_1.Seg n), FINSEQ_1.th15 hr hn, rfl, RELAT_1.th59⟩

/-- `TREES_9:33` (`Th33`): for `r : FinSequence of D`, `k + 1 ≤ len r`,
    `r | Seg (k + 1) = (r | Seg k) ^ <*r.(k + 1)*>`. -/
theorem th33 {D r r1 r2 k : TarskiSet.{u}} (hr : FINSEQ_1.isFinSequenceOf D r)
    (hk : ORDINAL1.isNatural k) (hkle : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len r)
    (hr1 : r1 = RELAT_1.restrict r (FINSEQ_1.Seg (k +ᶜ FUNCT_3.one)))
    (hr2 : r2 = RELAT_1.restrict r (FINSEQ_1.Seg k)) :
    ∃ x, x ∈ D ∧ r1 = FINSEQ_1.concat r2 (FINSEQ_1.singletonSeq x) := by
  have hk1N := NAT_1.add_isNatural hk one_nat
  have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom r := by
    rw [← FINSEQ_1.def3 hr.1]
    exact (FINSEQ_1.def1 _ _).mpr ⟨hk1N, one_le_add_one hk, hkle⟩
  have hxD : FUNCT_1.apply r (k +ᶜ FUNCT_3.one) ∈ D :=
    hr.2 _ ((FUNCT_1.def3 hr.1.1.2).mpr ⟨k +ᶜ FUNCT_3.one, hk1_dom, rfl⟩)
  have hfs1 : FINSEQ_1.isFinSequence r1 := hr1 ▸ FINSEQ_1.th15 hr.1 hk1N
  have hfs2 : FINSEQ_1.isFinSequence r2 := hr2 ▸ FINSEQ_1.th15 hr.1 hk
  have hlen1 : FINSEQ_1.len r1 = k +ᶜ FUNCT_3.one := by
    rw [hr1]; exact (FINSEQ_1.th17 hr.1 hk1N hkle rfl).1
  have hlen2 : FINSEQ_1.len r2 = k := by
    rw [hr2]; exact (FINSEQ_1.th17 hr.1 hk (XXREAL_0.th2 (nat_extReal hk) (nat_extReal hk1N)
      (nat_extReal (FINSEQ_1.len_isNatural hr.1)) (NAT_1.th11 hk one_nat) hkle) rfl).1
  have hsx := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply r (k +ᶜ FUNCT_3.one))
  have hlen_eq : FINSEQ_1.len r1 = FINSEQ_1.len (FINSEQ_1.concat r2 (FINSEQ_1.singletonSeq (FUNCT_1.apply r (k +ᶜ FUNCT_3.one)))) := by
    rw [FINSEQ_1.th22 hfs2 hsx, FINSEQ_1.len_singletonSeq, hlen1, hlen2]
  refine ⟨FUNCT_1.apply r (k +ᶜ FUNCT_3.one), hxD,
    FINSEQ_1.th14 hfs1 (FINSEQ_1.concat_isFinSequence hfs2 hsx) hlen_eq fun i hiN h1i hile => ?_⟩
  rw [hlen1] at hile
  have hi_seg1 : i ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hile⟩
  rw [hr1, FUNCT_1.th49 hr.1.1.2 hi_seg1]
  by_cases hik : i = k +ᶜ FUNCT_3.one
  · subst hik
    have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply r (k +ᶜ FUNCT_3.one))) := by
      rw [← FINSEQ_1.def3 hsx, FINSEQ_1.len_singletonSeq]
      exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_extReal one_nat), XXREAL_0.le_refl (nat_extReal one_nat)⟩
    have h7 := (FINSEQ_1.def7 hfs2 hsx).2.2 FUNCT_3.one h1s
    rw [hlen2, (FINSEQ_1.def8 _).2] at h7; exact h7.symm
  · have hi_lek : i ≤ᵉ k := (nat_lt_succ_iff hiN hk).mp ⟨hile, hik⟩
    have hi_seg2 : i ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hi_lek⟩
    have hi_dom2 : i ∈ RELAT_1.dom r2 := by rw [← FINSEQ_1.def3 hfs2, hlen2]; exact hi_seg2
    rw [(FINSEQ_1.def7 hfs2 hsx).2.1 i hi_dom2, hr2, FUNCT_1.th49 hr.1.1.2 hi_seg2]

/-- `TREES_9:34` (`Th34`): for `r : FinSequence of D`, `1 ≤ len r`,
    `r | Seg 1 = <*r.1*>`. -/
theorem th34 {D r r1 : TarskiSet.{u}} (hr : FINSEQ_1.isFinSequenceOf D r)
    (h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len r)
    (hr1 : r1 = RELAT_1.restrict r (FINSEQ_1.Seg FUNCT_3.one)) :
    ∃ x, x ∈ D ∧ r1 = FINSEQ_1.singletonSeq x := by
  have h1le' : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len r := by
    rwa [add_zero_l (nat_complex one_nat)]
  have hr1' : r1 = RELAT_1.restrict r (FINSEQ_1.Seg ((∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one)) := by
    rwa [add_zero_l (nat_complex one_nat)]
  obtain ⟨x, hxD, heq⟩ := th33 hr zero_nat h1le' hr1' rfl
  have h0 : RELAT_1.restrict r (FINSEQ_1.Seg (∅ : TarskiSet.{u})) = ∅ := by
    rw [FINSEQ_1.seg_zero]; exact RELAT_1.th81
  rw [h0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence x)).2] at heq
  exact ⟨x, hxD, heq⟩

/-- `TREES_9:35`: `T.p = (T|p).∅`. -/
theorem th35 {T p : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) (hp : p ∈ RELAT_1.dom T) :
    FUNCT_1.apply T p = FUNCT_1.apply (TREES_2.subtree T p) (∅ : TarskiSet.{u}) := by
  have hSub := TREES_2.def10 hT hp
  have h0 : (∅ : TarskiSet.{u}) ∈ TREES_1.subtree (RELAT_1.dom T) p :=
    TREES_1.th22 (TREES_1.subtree_isTree hT.2 hp)
  rw [hSub.2.2 ∅ h0, (FINSEQ_1.th34 (TREES_1.th19 hT.2 hp).1).1]

/-- `TREES_9:36` (`Th36`): `succ(T, t) = T * (t succ)`. -/
theorem th36 (T t : TarskiSet.{u}) :
    dtreeSucc T t = RELAT_1.comp (nodeSucc (RELAT_1.dom T) t) T := rfl

/-- `TREES_9:37` (`Th37`): `dom (T * (t succ)) = dom (t succ)`. -/
theorem th37 {T t : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (ht : t ∈ RELAT_1.dom T) :
    RELAT_1.dom (RELAT_1.comp (nodeSucc (RELAT_1.dom T) t) T) = RELAT_1.dom (nodeSucc (RELAT_1.dom T) t) :=
  (th28 hT hfb ht).2

/-- `TREES_9:38` (`Th38`): `dom succ(T, t) = dom (t succ)`. -/
theorem th38 {T t : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (ht : t ∈ RELAT_1.dom T) :
    RELAT_1.dom (dtreeSucc T t) = RELAT_1.dom (nodeSucc (RELAT_1.dom T) t) :=
  (th28 hT hfb ht).2

/-- `TREES_9:39` (`Th39`): `t ^ <*n*> ∈ dom T ↔ n + 1 ∈ dom (t succ)`. -/
theorem th39 {T t n : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (ht : t ∈ RELAT_1.dom T) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.concat t (FINSEQ_1.singletonSeq n) ∈ RELAT_1.dom T ↔
      n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom T) t) := by
  obtain ⟨_, hfs, hlen, _, _⟩ := def5 hT.2 hfb ht
  rw [← FINSEQ_1.def3 hfs.1, hlen, FINSEQ_1.def1]
  have hcN := card_nat_of_fin (hfb t ht)
  rw [← (TREES_2.th12 (W := RELAT_1.dom T) (w := t) hn), th7 hT.2 hfb ht hn]
  constructor
  · intro hlt
    exact ⟨NAT_1.add_isNatural hn one_nat, one_le_add_one hn, nat_add_one_le_of_lt hn hcN hlt⟩
  · rintro ⟨_, _, hle⟩
    exact lt_of_lt_of_le (nat_extReal hn) (nat_extReal (NAT_1.add_isNatural hn one_nat))
      (nat_extReal hcN) ((nat_lt_succ_iff hn hn).mpr (XXREAL_0.le_refl (nat_extReal hn))) hle

/-- `TREES_9:40` (`Th40`): `x ^ <*n*> ∈ dom T → T.(x ^ <*n*>) = succ(T, x).(n + 1)`. -/
theorem th40 {T x n : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (hx : x ∈ RELAT_1.dom T) (hn : ORDINAL1.isNatural n)
    (hxn : FINSEQ_1.concat x (FINSEQ_1.singletonSeq n) ∈ RELAT_1.dom T) :
    FUNCT_1.apply T (FINSEQ_1.concat x (FINSEQ_1.singletonSeq n)) =
      FUNCT_1.apply (dtreeSucc T x) (n +ᶜ FUNCT_3.one) := by
  obtain ⟨_, hfs, hlen, _, happ⟩ := def5 hT.2 hfb hx
  have hmem : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom T) x) :=
    (th39 hT hfb hx hn).mp hxn
  have hnlt : n <ᵉ FINSEQ_1.len (nodeSucc (RELAT_1.dom T) x) := by
    rw [hlen]; exact (th7 hT.2 hfb hx hn).mp ((TREES_2.th12 hn).mpr hxn)
  unfold dtreeSucc
  rw [FUNCT_1.th13 hfs.1.1.2 hT.1.2 hmem, happ n hn hnlt]

/-- `TREES_9:41`: `x' ∈ succ x → T.x' ∈ rng succ(T, x)`. -/
theorem th41 {T x x' : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (hx : x ∈ RELAT_1.dom T)
    (hx' : x' ∈ TREES_2.succ (RELAT_1.dom T) x) :
    FUNCT_1.apply T x' ∈ RELAT_1.rng (dtreeSucc T x) := by
  obtain ⟨hx'D, n, hnN, hx'_eq⟩ := (TREES_2.mem_succ _ _ _).mp hx'
  rw [hx'_eq] at hx'D ⊢
  obtain ⟨hfs_s, _⟩ := def6 hT hfb hx
  have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (dtreeSucc T x) :=
    (th38 hT hfb hx).symm ▸ (th39 hT hfb hx hnN).mp hx'D
  exact (FUNCT_1.def3 hfs_s.1.2).mpr ⟨n +ᶜ FUNCT_3.one, hdom, th40 hT hfb hx hnN hx'D⟩

/-- `TREES_9:42`: `y' ∈ rng succ(T, x) → ∃ x', y' = T.x' ∧ x' ∈ succ x`. -/
theorem th42 {T x y' : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hfb : dtreeIsFiniteBranching T) (hx : x ∈ RELAT_1.dom T)
    (hy' : y' ∈ RELAT_1.rng (dtreeSucc T x)) :
    ∃ x', y' = FUNCT_1.apply T x' ∧ x' ∈ TREES_2.succ (RELAT_1.dom T) x := by
  obtain ⟨hfs_s, _⟩ := def6 hT hfb hx
  obtain ⟨_, hfs_n, _, hrng_n, _⟩ := def5 hT.2 hfb hx
  obtain ⟨k, hk_dom, rfl⟩ := (FUNCT_1.def3 hfs_s.1.2).mp hy'
  have hk_n : k ∈ RELAT_1.dom (nodeSucc (RELAT_1.dom T) x) := (th38 hT hfb hx) ▸ hk_dom
  refine ⟨FUNCT_1.apply (nodeSucc (RELAT_1.dom T) x) k, ?_, ?_⟩
  · unfold dtreeSucc; exact FUNCT_1.th13 hfs_n.1.1.2 hT.1.2 hk_n
  · rw [← hrng_n]; exact (FUNCT_1.def3 hfs_n.1.1.2).mpr ⟨k, hk_n, rfl⟩

/-! ## Tree Levels and König's Lemma (`Th43`–`Th51`) -/

/-- `TREES_9:43` (`Th43`): for `Tree T` and `t ∈ T`, `ProperPrefixes t` is a finite `Chain of T`. -/
theorem th43 {T t : TarskiSet.{u}} (hT : TREES_1.isTree T) (ht : t ∈ T) :
    FINSET_1.isFinite (TREES_1.ProperPrefixes t) ∧
    TREES_2.isChain T (TREES_1.ProperPrefixes t) := by
  have htF := TREES_1.th19 hT ht
  -- ProperPrefixes t ⊆ replaceSet (len t) (fun k => t | Seg k), hence finite!
  have hsub_fin : TREES_1.ProperPrefixes t ⊆
      TREES_2.replaceSet (FINSEQ_1.len t) (fun k => RELAT_1.restrict t (FINSEQ_1.Seg k)) := by
    intro x hx
    have hxF := TREES_1.th11 hx
    have hss : XBOOLE_0.ssubset x t := (TREES_1.th12 hxF).mp hx
    obtain ⟨k, hkN, rfl⟩ := (TREES_1.def1 hxF htF.1).mp hss.1
    have hlt := TREES_1.th13 hxF htF.1 hx
    have hklt : k <ᵉ FINSEQ_1.len t := by
      rcases XXREAL_0.le_connected (nat_extReal hkN) (nat_extReal (FINSEQ_1.len_isNatural htF.1)) with hle | hge
      · by_cases heq : k = FINSEQ_1.len t
        · subst heq
          have htr : RELAT_1.restrict t (FINSEQ_1.Seg (FINSEQ_1.len t)) = t := by
            rw [FINSEQ_1.def3 htF.1]; exact RELAT_1.th69 htF.1.1.1
          exact (hss.2 htr).elim
        · exact ⟨hle, heq⟩
      · have htr : RELAT_1.restrict t (FINSEQ_1.Seg k) = t := by
          have hdom_sub : RELAT_1.dom t ⊆ FINSEQ_1.Seg k := by
            rw [← FINSEQ_1.def3 htF.1]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural htF.1) hkN).mp hge
          exact RELAT_1.th68 htF.1.1.1 hdom_sub
        exact (hss.2 htr).elim
    exact (TREES_2.mem_replaceSet _ _ _).mpr ⟨k, (nat_lt_iff_mem hkN (FINSEQ_1.len_isNatural htF.1)).mp hklt, rfl⟩
  have hrep_fin : FINSET_1.isFinite (TREES_2.replaceSet (FINSEQ_1.len t) (fun k => RELAT_1.restrict t (FINSEQ_1.Seg k))) := by
    let g := Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.len t) (fun k => RELAT_1.restrict t (FINSEQ_1.Seg k)))
    have hg := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.len t) (fun k => RELAT_1.restrict t (FINSEQ_1.Seg k)))
    have hrng : RELAT_1.rng g = TREES_2.replaceSet (FINSEQ_1.len t) (fun k => RELAT_1.restrict t (FINSEQ_1.Seg k)) :=
      TARSKI.th1 fun y => by
        rw [FUNCT_1.def3 hg.1.2, TREES_2.mem_replaceSet, hg.2.1]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hg.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hg.2.2 x hx).symm⟩⟩
    exact ⟨g, hg.1, hrng, hg.2.1.symm ▸ FINSEQ_1.len_isNatural htF.1⟩
  have hchain : TREES_2.isChain T (TREES_1.ProperPrefixes t) := by
    refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
    · have hxF := TREES_1.th11 hx
      exact TREES_1.th20 hT hxF ht ((TREES_1.th12 hxF).mp hx).1
    · have hxF := TREES_1.th11 hx
      have hyF := TREES_1.th11 hy
      obtain ⟨k1, hk1, rfl⟩ := (TREES_1.def1 hxF htF.1).mp ((TREES_1.th12 hxF).mp hx).1
      obtain ⟨k2, hk2, rfl⟩ := (TREES_1.def1 hyF htF.1).mp ((TREES_1.th12 hyF).mp hy).1
      rcases XXREAL_0.le_connected (nat_extReal hk1) (nat_extReal hk2) with hle | hge
      · exact Or.inl (RELAT_1.th75 ((FINSEQ_1.th5 hk1 hk2).mp hle))
      · exact Or.inr (RELAT_1.th75 ((FINSEQ_1.th5 hk2 hk1).mp hge))
  exact ⟨fin_of_subset hrep_fin hsub_fin, hchain⟩

/-- `TREES_9:44` (`Th44`): `T-level 0 = {{}}`. -/
theorem th44 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    TREES_2.level T (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
  TARSKI.th1 fun x => by
    rw [TREES_2.mem_level, TARSKI.def1]
    constructor
    · rintro ⟨hxT, hlen⟩
      exact len_eq_zero (TREES_1.th19 hT hxT).1 hlen
    · rintro rfl
      exact ⟨TREES_1.th22 hT, FINSEQ_1.len_empty⟩

/-- `TREES_9:45` (`Th45`): `T-level (n + 1) = union { succ w | w ∈ T ∧ len w = n }`. -/
theorem th45 {T n : TarskiSet.{u}} (hT : TREES_1.isTree T) (hn : ORDINAL1.isNatural n) :
    TREES_2.level T (n +ᶜ FUNCT_3.one) =
      TARSKI.union (TREES_2.replaceSet (TREES_2.level T n) (fun w => TREES_2.succ T w)) :=
  TARSKI.th1 fun x => by
    rw [TREES_2.mem_level, TARSKI.def4]
    constructor
    · rintro ⟨hxT, hlen⟩
      have hxF := TREES_1.th19 hT hxT
      have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len x := hlen ▸ one_le_add_one hn
      have hne : x ≠ ∅ := (FINSEQ_1.th20 hxF.1).mpr h1le
      -- Split x = (x | Seg n) ^ <*x.(n+1)*> via th33!
      have hr1 : x = RELAT_1.restrict x (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) := by
        rw [← hlen, FINSEQ_1.def3 hxF.1]; exact (RELAT_1.th69 hxF.1.1.1).symm
      obtain ⟨k, hk_om, hx_eq⟩ := th33 hxF hn
        (by rw [hlen]; exact XXREAL_0.le_refl (nat_extReal (NAT_1.add_isNatural hn one_nat))) hr1 rfl
      let w := RELAT_1.restrict x (FINSEQ_1.Seg n)
      have hw_fs : FINSEQ_1.isFinSequence w := FINSEQ_1.th15 hxF.1 hn
      have hw_T : w ∈ T := TREES_1.th20 hT hw_fs hxT RELAT_1.th59
      have hw_len : FINSEQ_1.len w = n := (FINSEQ_1.th17 hxF.1 hn (hlen ▸ NAT_1.th11 hn one_nat) rfl).1
      have hw_L : w ∈ TREES_2.level T n := (TREES_2.mem_level _ _ _).mpr ⟨hw_T, hw_len⟩
      have hx_succ : x ∈ TREES_2.succ T w := by
        rw [hx_eq]; exact (TREES_2.th12 ((ORDINAL1.def12 k).mpr hk_om)).mpr (hx_eq ▸ hxT)
      exact ⟨TREES_2.succ T w, hx_succ, (TREES_2.mem_replaceSet _ _ _).mpr ⟨w, hw_L, rfl⟩⟩
    · rintro ⟨S, hxS, hS⟩
      obtain ⟨w, hwL, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
      obtain ⟨hwT, hw_len⟩ := (TREES_2.mem_level _ _ _).mp hwL
      obtain ⟨hxT, k, _, hx_eq⟩ := (TREES_2.mem_succ _ _ _).mp hxS
      refine ⟨hxT, ?_⟩
      rw [hx_eq, FINSEQ_1.th22 (TREES_1.th19 hT hwT).1 (FINSEQ_1.singletonSeq_isFinSequence k),
          FINSEQ_1.len_singletonSeq, hw_len]

/-- `TREES_9:46` (`Th46`): for finite-branching `Tree T` and `n : NAT`, `T-level n` is finite. -/
theorem th46 {T n : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hfb : isFiniteBranching T) (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (TREES_2.level T n) := by
  refine NAT_1.sch_NatInd (fun k => FINSET_1.isFinite (TREES_2.level T k)) ?_ ?_ n hn
  · rw [th44 hT]; exact FINSET_1.singleton_isFinite _
  · intro k hk ih
    rw [th45 hT hk]
    -- replaceSet (level T k) (succ T) is a finite family of finite sets!
    have hfam_fin : FINSET_1.isFinite (TREES_2.replaceSet (TREES_2.level T k) (fun w => TREES_2.succ T w)) := by
      let g := Classical.choose (FUNCT_1.sch_Lambda (TREES_2.level T k) (fun w => TREES_2.succ T w))
      have hg := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_2.level T k) (fun w => TREES_2.succ T w))
      have hrng : RELAT_1.rng g = TREES_2.replaceSet (TREES_2.level T k) (fun w => TREES_2.succ T w) :=
        TARSKI.th1 fun y => by
          rw [FUNCT_1.def3 hg.1.2, TREES_2.mem_replaceSet, hg.2.1]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hg.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hg.2.2 x hx).symm⟩⟩
      exact hrng ▸ FINSET_1.th8 hg.1 (hg.2.1.symm ▸ ih)
    refine FINSET_1.th7.mp ⟨hfam_fin, fun S hS => ?_⟩
    obtain ⟨w, hwL, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
    exact hfb w ((TREES_2.mem_level _ _ _).mp hwL).1

/-- `TREES_9:47` (`Th47`): for finite-branching `Tree T`,
    `T is finite ↔ ∃ n : NAT, T-level n = ∅`. -/
theorem th47 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) (hfb : isFiniteBranching T) :
    FINSET_1.isFinite T ↔ ∃ n, ORDINAL1.isNatural n ∧ TREES_2.level T n = (∅ : TarskiSet.{u}) := by
  constructor
  · intro hfin
    have hhN := (TREES_1.def12_spec hT hfin).1
    refine ⟨TREES_1.height T +ᶜ FUNCT_3.one, NAT_1.add_isNatural hhN one_nat,
      XBOOLE_0.empty_eq fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨hwT, hw_len⟩ := (TREES_2.mem_level _ _ _).mp hw
    have hle := (TREES_1.def12_spec hT hfin).2.2 w hwT
    rw [hw_len] at hle
    have hlt := (nat_lt_succ_iff hhN hhN).mpr (XXREAL_0.le_refl (nat_extReal hhN))
    exact hlt.2 (XXREAL_0.th1 (nat_extReal hhN) (nat_extReal (NAT_1.add_isNatural hhN one_nat)) hlt.1 hle)
  · rintro ⟨n, hn, hLn0⟩
    -- Prove by induction on k that ∀ k : NAT, level T (n + k) = ∅, hence T ⊆ ⋃_{m < n} level T m!
    have hge_empty : ∀ m, ORDINAL1.isNatural m → n ≤ᵉ m → TREES_2.level T m = ∅ := by
      have hshift : ∀ k, ORDINAL1.isNatural k → TREES_2.level T (n +ᶜ k) = ∅ :=
        NAT_1.sch_NatInd (fun k => TREES_2.level T (n +ᶜ k) = ∅)
          (by rw [add_zero_r (nat_complex hn)]; exact hLn0)
          (fun k hk ih => by
            rw [XCMPLX_1.th1 (nat_complex hn) (nat_complex hk) (nat_complex one_nat), th45 hT (NAT_1.add_isNatural hn hk), ih]
            refine XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ?_
            obtain ⟨S, _, hS⟩ := (TARSKI.def4 _ _).mp hx
            obtain ⟨w, hw, _⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
            exact (XBOOLE_0.empty_iff w).mp hw)
      intro m hm hnm
      obtain ⟨k, hk, hmeq⟩ := NAT_1.th10 hn hm hnm
      rw [hmeq]; exact hshift k hk
    have hsub : T ⊆ TARSKI.union (TREES_2.replaceSet n (fun m => TREES_2.level T m)) := by
      intro w hw
      have hwF := TREES_1.th19 hT hw
      have hwlN := FINSEQ_1.len_isNatural hwF.1
      have hlt : FINSEQ_1.len w <ᵉ n :=
        Classical.byContradiction fun hnl => by
          have hge : n ≤ᵉ FINSEQ_1.len w :=
            (XXREAL_0.le_connected (nat_extReal hwlN) (nat_extReal hn)).resolve_left fun hle =>
              by
                by_cases heq : FINSEQ_1.len w = n
                · exact (by rw [heq] at hwlN; have hwL : w ∈ TREES_2.level T n := (TREES_2.mem_level _ _ _).mpr ⟨hw, heq⟩; rw [hLn0] at hwL; exact (XBOOLE_0.empty_iff w).mp hwL)
                · exact hnl ⟨hle, heq⟩
          have hwL : w ∈ TREES_2.level T (FINSEQ_1.len w) := (TREES_2.mem_level _ _ _).mpr ⟨hw, rfl⟩
          rw [hge_empty _ hwlN hge] at hwL
          exact (XBOOLE_0.empty_iff w).mp hwL
      exact (TARSKI.def4 _ _).mpr ⟨TREES_2.level T (FINSEQ_1.len w),
        (TREES_2.mem_level _ _ _).mpr ⟨hw, rfl⟩,
        (TREES_2.mem_replaceSet _ _ _).mpr ⟨FINSEQ_1.len w, (nat_lt_iff_mem hwlN hn).mp hlt, rfl⟩⟩
    have hfam_fin : FINSET_1.isFinite (TREES_2.replaceSet n (fun m => TREES_2.level T m)) := by
      let g := Classical.choose (FUNCT_1.sch_Lambda n (fun m => TREES_2.level T m))
      have hg := Classical.choose_spec (FUNCT_1.sch_Lambda n (fun m => TREES_2.level T m))
      have hrng : RELAT_1.rng g = TREES_2.replaceSet n (fun m => TREES_2.level T m) :=
        TARSKI.th1 fun y => by
          rw [FUNCT_1.def3 hg.1.2, TREES_2.mem_replaceSet, hg.2.1]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ hg.2.2 x hx⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.trans (hg.2.2 x hx).symm⟩⟩
      exact ⟨g, hg.1, hrng, hg.2.1.symm ▸ hn⟩
    refine fin_of_subset (FINSET_1.th7.mp ⟨hfam_fin, fun S hS => ?_⟩) hsub
    obtain ⟨m, hm, rfl⟩ := (TREES_2.mem_replaceSet _ _ _).mp hS
    exact th46 hT hfb (mem_nat_isNat hn hm)

/-- `TREES_9:48` (`Th48`, König's Lemma — Chain form):
    every infinite finite-branching `Tree` has an infinite `Chain`. -/
theorem th48 {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hfb : isFiniteBranching T) (hinf : ¬ FINSET_1.isFinite T) :
    ∃ C, TREES_2.isChain T C ∧ ¬ FINSET_1.isFinite C := by
  refine TREES_2.th29 hT ?_ hfb
  intro n hn
  have hne : TREES_2.level T n ≠ ∅ := fun h0 => hinf ((th47 hT hfb).mpr ⟨n, hn, h0⟩)
  obtain ⟨w, hwL⟩ := XBOOLE_0.th7 hne
  obtain ⟨hwT, hw_len⟩ := (TREES_2.mem_level _ _ _).mp hwL
  have hwF := TREES_1.th19 hT hwT
  -- ProperPrefixes w is a finite Chain of T of cardinality len w = n!
  obtain ⟨hfin, hch⟩ := th43 hT hwT
  have hcard : CARD_1.card (TREES_1.ProperPrefixes w) = n := by
    let g := Classical.choose (FUNCT_1.sch_Lambda n (fun k => RELAT_1.restrict w (FINSEQ_1.Seg k)))
    have hg := Classical.choose_spec (FUNCT_1.sch_Lambda n (fun k => RELAT_1.restrict w (FINSEQ_1.Seg k)))
    have hinj : FUNCT_1.isOneToOne g := fun k1 k2 hk1 hk2 heq => by
      rw [hg.2.1] at hk1 hk2; rw [hg.2.2 k1 hk1, hg.2.2 k2 hk2] at heq
      have hk1N := mem_nat_isNat hn hk1
      have hk2N := mem_nat_isNat hn hk2
      have h1 := (FINSEQ_1.th17 hwF.1 hk1N (hw_len.symm ▸ ((nat_lt_iff_mem hk1N hn).mpr hk1).1) rfl).1
      have h2 := (FINSEQ_1.th17 hwF.1 hk2N (hw_len.symm ▸ ((nat_lt_iff_mem hk2N hn).mpr hk2).1) rfl).1
      rw [← h1, ← h2, heq]
    have hrng : RELAT_1.rng g = TREES_1.ProperPrefixes w := TARSKI.th1 fun x => by
      rw [FUNCT_1.def3 hg.1.2, hg.2.1]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [hg.2.2 k hk]
        have hkN := mem_nat_isNat hn hk
        have hklt := (nat_lt_iff_mem hkN hn).mpr hk
        have hfs_k := FINSEQ_1.th15 hwF.1 hkN
        have hlen_k := (FINSEQ_1.th17 hwF.1 hkN (hw_len.symm ▸ hklt.1) rfl).1
        exact (TREES_1.th12 hfs_k).mpr ⟨RELAT_1.th59,
          fun heq => hklt.2 (by rw [← hlen_k, heq, hw_len])⟩
      · intro hx
        have hxF := TREES_1.th11 hx
        have hss := (TREES_1.th12 hxF).mp hx
        obtain ⟨k, hkN, rfl⟩ := (TREES_1.def1 hxF hwF.1).mp hss.1
        have hklt : k <ᵉ n := by
          rcases XXREAL_0.le_connected (nat_extReal hkN) (nat_extReal hn) with hle | hge
          · by_cases heq : k = n
            · have htr : RELAT_1.restrict w (FINSEQ_1.Seg k) = w := by
                rw [heq, ← hw_len, FINSEQ_1.def3 hwF.1]; exact RELAT_1.th69 hwF.1.1.1
              exact (hss.2 htr).elim
            · exact ⟨hle, heq⟩
          · have htr : RELAT_1.restrict w (FINSEQ_1.Seg k) = w := by
              have hds : RELAT_1.dom w ⊆ FINSEQ_1.Seg k := by
                rw [← FINSEQ_1.def3 hwF.1, hw_len]; exact (FINSEQ_1.th5 hn hkN).mp hge
              exact RELAT_1.th68 hwF.1.1.1 hds
            exact (hss.2 htr).elim
        exact ⟨k, (nat_lt_iff_mem hkN hn).mp hklt, (hg.2.2 k ((nat_lt_iff_mem hkN hn).mp hklt)).symm⟩
    rw [← hrng, ← (CARD_1.th5 n (RELAT_1.rng g)).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨g, hg.1, hinj, hg.2.1, rfl⟩),
        card_nat_eq hn]
  exact ⟨TREES_1.ProperPrefixes w, hch, hfin, hcard⟩

/-- `TREES_9:49` (`Th49`, König's Lemma — Branch form):
    every infinite finite-branching `Tree` has an infinite `Branch`. -/
theorem th49 {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hfb : isFiniteBranching T) (hinf : ¬ FINSET_1.isFinite T) :
    ∃ B, TREES_2.isBranch T B ∧ ¬ FINSET_1.isFinite B := by
  obtain ⟨C, hC, hCinf⟩ := th48 hT hfb hinf
  obtain ⟨B, hB, hCB⟩ := TREES_2.th28 hT hC
  exact ⟨B, hB, fun hBfin => hCinf (fin_of_subset hBfin hCB)⟩

/-- `TREES_9:50` (`Th50`): for an infinite `Chain C` of `Tree T` and `t ∈ C`,
    there exists `t' ∈ C` with `t ⊂ t'`. -/
theorem th50 {T C t : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hC : TREES_2.isChain T C) (hCinf : ¬ FINSET_1.isFinite C) (ht : t ∈ C) :
    ∃ t', t' ∈ T ∧ t' ∈ C ∧ XBOOLE_0.ssubset t t' := by
  exact Classical.byContradiction fun hno => by
    -- Every u ∈ C must satisfy u ⊆ t, so C ⊆ ProperPrefixes t ∪ {t}, contradicting hCinf!
    have hsub : C ⊆ TREES_1.ProperPrefixes t ∪ TARSKI.singleton t := by
      intro u hu
      rcases hC.2 u t hu ht with hut | htu
      · by_cases heq : u = t
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr heq))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TREES_1.th12 (TREES_1.th19 hT (hC.1 u hu)).1).mpr ⟨hut, heq⟩))
      · by_cases heq : t = u
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr heq.symm))
        · exact (hno ⟨u, hC.1 u hu, hu, ⟨htu, heq⟩⟩).elim
    have hfin : FINSET_1.isFinite (TREES_1.ProperPrefixes t ∪ TARSKI.singleton t) :=
      FINSET_1.th2 (th43 hT (hC.1 t ht)).1 (FINSET_1.singleton_isFinite t)
    exact hCinf (fin_of_subset hfin hsub)

/-- `TREES_9:51` (`Th51`): for an infinite `Branch B` of `Tree T` and `t ∈ B`,
    there exists `t' ∈ B` with `t' ∈ succ t`. -/
theorem th51 {T B t : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hB : TREES_2.isBranch T B) (hBinf : ¬ FINSET_1.isFinite B) (ht : t ∈ B) :
    ∃ t', t' ∈ T ∧ t' ∈ B ∧ t' ∈ TREES_2.succ T t := by
  obtain ⟨u, huT, huB, hss⟩ := th50 hT hB.1 hBinf ht
  have htT := hB.1.1 t ht
  have htF := TREES_1.th19 hT htT
  have huF := TREES_1.th19 hT huT
  have hlt : FINSEQ_1.len t <ᵉ FINSEQ_1.len u := TREES_1.th13 htF.1 huF.1 ((TREES_1.th12 htF.1).mpr hss)
  have hle1 : FINSEQ_1.len t +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len u :=
    nat_add_one_le_of_lt (FINSEQ_1.len_isNatural htF.1) (FINSEQ_1.len_isNatural huF.1) hlt
  have hrt : t = RELAT_1.restrict u (FINSEQ_1.Seg (FINSEQ_1.len t)) := by
    obtain ⟨k, hkN, hteq⟩ := (TREES_1.def1 htF.1 huF.1).mp hss.1
    have hk_eq : k = FINSEQ_1.len t := by
      have hkle : k ≤ᵉ FINSEQ_1.len u :=
        (XXREAL_0.le_connected (nat_extReal hkN) (nat_extReal (FINSEQ_1.len_isNatural huF.1))).resolve_right fun hge => by
          have htr : RELAT_1.restrict u (FINSEQ_1.Seg k) = u :=
            RELAT_1.th68 huF.1.1.1 (by rw [← FINSEQ_1.def3 huF.1]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural huF.1) hkN).mp hge)
          exact hss.2 (hteq.trans htr)
      exact (FINSEQ_1.th17 huF.1 hkN hkle hteq).1.symm
    exact hk_eq ▸ hteq
  obtain ⟨k, hk_om, ht'_eq⟩ := th33 huF (FINSEQ_1.len_isNatural htF.1) hle1 rfl hrt
  let t' := RELAT_1.restrict u (FINSEQ_1.Seg (FINSEQ_1.len t +ᶜ FUNCT_3.one))
  have ht'_fs := FINSEQ_1.th15 huF.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural htF.1) one_nat)
  have ht'_T : t' ∈ T := TREES_1.th20 hT ht'_fs huT RELAT_1.th59
  have ht'_succ : t' ∈ TREES_2.succ T t := by
    have : t' = FINSEQ_1.concat t (FINSEQ_1.singletonSeq k) := ht'_eq
    rw [this]; exact (TREES_2.th12 ((ORDINAL1.def12 k).mpr hk_om)).mpr (this ▸ ht'_T)
  have ht'_B : t' ∈ B := by
    by_cases heq : t' = u
    · exact heq ▸ huB
    · exact TREES_2.th25 hT hB ht'_fs RELAT_1.th59 huB
  exact ⟨t', ht'_T, ht'_B, ht'_succ⟩

/-! ## Stabilization of Weakly Decreasing Sequences in `NAT` (`Th52`) -/

/-- `TREES_9:52` (`Th52`): every weakly decreasing `f : NAT → NAT` is eventually constant. -/
theorem th52 {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f NUMBERS.NAT NUMBERS.NAT)
    (hdec : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply f (n +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply f n) :
    ∃ m, ORDINAL1.isNatural m ∧ ∀ n, ORDINAL1.isNatural n → m ≤ᵉ n →
      FUNCT_1.apply f n = FUNCT_1.apply f m := by
  have hff := FUNCT_2.functionOf_isFunction hf
  have hNAT_ne : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := fun h => by
    have hz : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT := nat_mem_omega zero_nat
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ hz)
  have hdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hNAT_ne
  have hval_nat : ∀ k, ORDINAL1.isNatural k → ORDINAL1.isNatural (FUNCT_1.apply f k) := by
    intro k hk
    have hk_dom : k ∈ RELAT_1.dom f := hdom.symm ▸ nat_mem_omega hk
    have hy : FUNCT_1.apply f k ∈ NUMBERS.NAT :=
      (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨hk_dom, rfl⟩))).2
    exact (ORDINAL1.def12 _).mpr hy
  -- By induction on k, f.(m + k) ≤ f.m for all m, k : NAT
  have hmono : ∀ m k, ORDINAL1.isNatural m → ORDINAL1.isNatural k →
      FUNCT_1.apply f (m +ᶜ k) ≤ᵉ FUNCT_1.apply f m := by
    intro m k hm hk
    refine NAT_1.sch_NatInd (fun j => FUNCT_1.apply f (m +ᶜ j) ≤ᵉ FUNCT_1.apply f m) ?_ ?_ k hk
    · rw [add_zero_r (nat_complex hm)]; exact XXREAL_0.le_refl (nat_extReal (hval_nat m hm))
    · intro j hj ih
      rw [XCMPLX_1.th1 (nat_complex hm) (nat_complex hj) (nat_complex one_nat)]
      exact XXREAL_0.th2 (nat_extReal (hval_nat _ (NAT_1.add_isNatural (NAT_1.add_isNatural hm hj) one_nat)))
        (nat_extReal (hval_nat _ (NAT_1.add_isNatural hm hj))) (nat_extReal (hval_nat m hm))
        (hdec (m +ᶜ j) (NAT_1.add_isNatural hm hj)) ih
  -- Pick minimum value v0 of rng f using NAT_1.sch_Min!
  have hex_val : ∃ v, ORDINAL1.isNatural v ∧ ∃ m, ORDINAL1.isNatural m ∧ FUNCT_1.apply f m = v :=
    ⟨FUNCT_1.apply f ∅, hval_nat ∅ zero_nat, ∅, zero_nat, rfl⟩
  obtain ⟨v0, hv0N, ⟨m, hmN, hfm⟩, hmin⟩ :=
    NAT_1.sch_Min (fun v => ∃ m, ORDINAL1.isNatural m ∧ FUNCT_1.apply f m = v) hex_val
  refine ⟨m, hmN, fun n hn hmn => ?_⟩
  obtain ⟨k, hkN, hneq⟩ := NAT_1.th10 hmN hn hmn; rw [hneq]
  have hle : FUNCT_1.apply f (m +ᶜ k) ≤ᵉ FUNCT_1.apply f m := hmono m k hmN hkN
  have hge : v0 ≤ᵉ FUNCT_1.apply f (m +ᶜ k) :=
    hmin (FUNCT_1.apply f (m +ᶜ k)) (hval_nat _ (NAT_1.add_isNatural hmN hkN)) ⟨m +ᶜ k, NAT_1.add_isNatural hmN hkN, rfl⟩
  rw [hfm] at hle ⊢
  exact XXREAL_0.th1 (nat_extReal (hval_nat _ (NAT_1.add_isNatural hmN hkN))) (nat_extReal hv0N) hle hge

end TREES_9
