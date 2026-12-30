module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_7
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQ_5
public import MizarCCL.GRAPH_1
public import MizarCCL.PARTFUN1
public import MizarCCL.XXREAL_2

@[expose] public section

/-!
# GRAPH_2 — Vertex Sequences Induced by Chains

Faithful Lean 4 translation of Mizar MML article `GRAPH_2` by Yatsuka Nakamura and
Piotr Rudnicki (1995):
- Preliminaries on `Seg`, `Sgm`, and interval cardinalities (`Th1`–`Th5`, `Lm1`).
- The cut operation `(m, n)-cut p` (`Def1`, `Lm2`, `Th6`–`Th12`).
- The glueing catenation `p ^' q` (`Def2`, `Th13`–`Th18`).
- Two-valued alternating finite sequences (`Def3`–`Def4`, `Lm3`–`Lm6`, `Th19`–`Th23`).
- Finite subsequences of finite sequences (`Th24`–`Th28`).
- Vertex sequences induced by chains (`Def5`–`Def8`, `Lm7`, `Th29`–`Th44`).
- Simple chains, paths, and oriented chains (`Def9`–`Def10`, `Lm8`, `Th45`–`Th52`).
- Addenda on `^'`, `min_at`, `is_non_decreasing_on`, `is_split_at` (`Def11`–`Def13`, `Th53`–`Th63`).
-/

namespace GRAPH_2

open scoped Classical

/-! ## Internal Helpers -/

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th19 n hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  NUMBERS.th11 n (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  NUMBERS.th31 n (nat_isReal hn)

private theorem nat_isInt {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  NUMBERS.th17 n hn

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    unfold FUNCT_3.one ORDINAL1.succ
    exact eq_of_mem fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  rw [h01]; exact ORDINAL1.succ_isNatural zero_isNat

private theorem two_isNat : ORDINAL1.isNatural (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) :=
  NAT_1.add_isNatural one_isNat one_isNat

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => not_mem_empty (∅ : TarskiSet.{u}) (by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
    rwa [← h] at hm)⟩

private theorem add_comm_nat {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.add a b = XCMPLX_0.add b a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal hb), XCMPLX_0.add_real (nat_isReal hb) (nat_isReal ha)]
  exact ARYTM_0.add_comm (nat_isReal ha) (nat_isReal hb)

private theorem add_assoc_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    XCMPLX_0.add (XCMPLX_0.add a b) c = XCMPLX_0.add a (XCMPLX_0.add b c) :=
  (XCMPLX_1.th1 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)).symm

private theorem add_zero_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    XCMPLX_0.add a ∅ = a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal zero_isNat)]
  exact ARYTM_0.th11 (nat_isReal ha) (nat_isReal zero_isNat) rfl

private theorem zero_add_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    XCMPLX_0.add ∅ a = a :=
  (add_comm_nat zero_isNat ha).trans (add_zero_nat ha)

private theorem add_sub_cancel_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.sub (XCMPLX_0.add a b) b = a :=
  (XCMPLX_1.th26 (nat_isComplex ha) (nat_isComplex hb)).symm

private theorem sub_add_cancel_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.add (XCMPLX_0.sub a b) b = a :=
  (XCMPLX_1.th27 (nat_isComplex ha) (nat_isComplex hb)).symm

private theorem nat_sub_isNat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hle : XXREAL_0.le b a) :
    ORDINAL1.isNatural (XCMPLX_0.sub a b) :=
  INT_1.th5 (nat_isInt ha) (nat_isInt hb) hle

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem lt_le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c :=
  ⟨le_trans_nat ha hb hc h1.1 h2,
   fun heq => h1.2 (XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1.1 (heq ▸ h2))⟩

private theorem le_lt_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c :=
  ⟨le_trans_nat ha hb hc h1 h2.1,
   fun heq => h2.2 (XXREAL_0.th1 (nat_isExtReal hb) (nat_isExtReal hc) h2.1 (heq ▸ h1))⟩

private theorem add_one_le_iff_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XXREAL_0.le (XCMPLX_0.add a FUNCT_3.one) b ↔ XXREAL_0.lt a b := by
  constructor
  · intro h
    have hlt1 := (NAT_1.th13 ha ha).mpr (XXREAL_0.le_refl (nat_isExtReal ha))
    exact lt_le_trans_nat ha (NAT_1.add_isNatural ha one_isNat) hb hlt1 h
  · intro h
    by_cases hb0 : b = (∅ : TarskiSet.{u})
    · exfalso; rw [hb0] at h
      exact h.2 (XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal zero_isNat) h.1 (NAT_1.th2 ha))
    · obtain ⟨k, hk, hbk⟩ := (NAT_1.th6 hb).resolve_left hb0
      rw [hbk] at h ⊢
      exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hk) (nat_isReal one_isNat)).mp ((NAT_1.th13 ha hk).mp h)

private theorem len_empty_eq : FINSEQ_1.len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hN := FINSEQ_1.len_isNatural (FINSEQ_1.empty_isFinSequence.{u})
  refine NAT_1.th14 hN ⟨?_, fun h1 => ((FINSEQ_1.th20 FINSEQ_1.empty_isFinSequence).mpr
    (h1 ▸ XXREAL_0.le_refl (nat_isExtReal hN))) rfl⟩
  exact (XXREAL_0.le_connected (nat_isExtReal hN) (nat_isExtReal one_isNat)).resolve_right
    (fun hle => ((FINSEQ_1.th20 FINSEQ_1.empty_isFinSequence).mpr hle) rfl)

private theorem len_eq_empty_iff {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len p = (∅ : TarskiSet.{u}) ↔ p = (∅ : TarskiSet.{u}) :=
  ⟨fun h => Classical.byContradiction fun hne =>
      zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat)
        zero_lt_one.1 (h ▸ (FINSEQ_1.th20 hp).mp hne)),
   fun h => h ▸ len_empty_eq⟩

private theorem card_fin_isNat {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨p, hpf, hprng, hpnat⟩ := hX
  have hle : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom p) :=
    hprng ▸ (CARD_1.th12 (RELAT_1.rng p) (RELAT_1.dom p)).mpr ⟨p, hpf, rfl, fun _ h => h⟩
  have homO := CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal
  have hdomO := ORDINAL1.th13 homO hpnat
  have hle2 : CARD_1.card X ⊆ RELAT_1.dom p := XBOOLE_1.th1 hle (CARD_1.th8 hdomO)
  rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hdomO with hlt | heq | hgt
  · exact homO.1 (RELAT_1.dom p) hpnat _ hlt
  · rwa [heq]
  · exfalso; have hmem := hle2 _ hgt
    obtain ⟨y, hy, hd⟩ := TARSKI.regularity ((TARSKI.def1 (RELAT_1.dom p) _).mpr rfl)
    rw [(TARSKI.def1 _ y).mp hy] at hd; exact hd ⟨RELAT_1.dom p, (TARSKI.def1 _ _).mpr rfl, hmem⟩

private theorem seg_isFinite {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSET_1.isFinite (FINSEQ_1.Seg k) := by
  refine NAT_1.sch_Ind (fun n => FINSET_1.isFinite (FINSEQ_1.Seg n)) ?_ ?_ k hk
  · have h0 : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by have hxN := FINSEQ_1.seg_subset_NAT ∅ x hx; have ⟨h1, h2⟩ := (FINSEQ_1.th1 hxN).mp hx; exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 (le_trans_nat one_isNat hxN zero_isNat h1 h2))
    rw [h0]; exact FINSET_1.empty_isFinite
  · intro n hn ih
    rw [← FINSEQ_1.th9 hn]
    exact FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite _)

/-! ## Section 1: Preliminaries (`Th1`–`Th5`, `Lm1`) -/

/-- `GRAPH_2:1` (`Th1`) — `m + 1 ≤ k ∧ k ≤ n ↔ ∃ i ∈ NAT, m ≤ i ∧ i < n ∧ k = i + 1`. -/
theorem th1 {m k n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    (XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) k ∧ XXREAL_0.le k n) ↔
      ∃ i, ORDINAL1.isNatural i ∧ XXREAL_0.le m i ∧ XXREAL_0.lt i n ∧ k = XCMPLX_0.add i FUNCT_3.one := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1le_m1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add m FUNCT_3.one) :=
      add_comm_nat one_isNat hm ▸ NAT_1.th11 one_isNat hm
    have h1le_k : XXREAL_0.le FUNCT_3.one k :=
      le_trans_nat one_isNat (NAT_1.add_isNatural hm one_isNat) hk h1le_m1 h1
    let i := XCMPLX_0.sub k FUNCT_3.one
    have hi : ORDINAL1.isNatural i := nat_sub_isNat hk one_isNat h1le_k
    refine ⟨i, hi, ?_, ?_, (sub_add_cancel_nat hk one_isNat).symm⟩
    · have h9 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hm one_isNat)) (nat_isReal hk) (nat_isReal one_isNat)).mp h1
      rwa [add_sub_cancel_nat hm one_isNat] at h9
    · exact (add_one_le_iff_lt hi hn).mp ((sub_add_cancel_nat hk one_isNat).symm ▸ h2)
  · rintro ⟨i, hi, hmi, hin, rfl⟩
    exact ⟨(XREAL_1.th6 (nat_isReal hm) (nat_isReal hi) (nat_isReal one_isNat)).mp hmi,
           (add_one_le_iff_lt hi hn).mpr hin⟩

/-- `GRAPH_2:2` (`Th2`) — if `q = p | Seg n`, then `len q ≤ len p` and `∀ i ∈ [1..len q], p.i = q.i`. -/
theorem th2 {p q n : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hn : ORDINAL1.isNatural n)
    (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg n)) :
    FINSEQ_1.isFinSequence q ∧ XXREAL_0.le (FINSEQ_1.len q) (FINSEQ_1.len p) ∧
      ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i (FINSEQ_1.len q) →
        FUNCT_1.apply p i = FUNCT_1.apply q i := by
  rcases XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal (FINSEQ_1.len_isNatural hp)) with hle | hge
  · have hqfs : FINSEQ_1.isFinSequence q := by
      refine ⟨hq ▸ FUNCT_1.restrict_isFunction hp.1, n, hn, ?_⟩
      rw [hq, RELAT_1.th61, ← FINSEQ_1.def3 hp, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 ((FINSEQ_1.th5 hn (FINSEQ_1.len_isNatural hp)).mp hle)
    have h17 := FINSEQ_1.th17 hp hn hle hq
    refine ⟨hqfs, h17.1.symm ▸ hle, fun i hi h1i hilq => ?_⟩
    have hiSeg : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hi).mpr ⟨h1i, h17.1 ▸ hilq⟩
    have hidom : i ∈ RELAT_1.dom q := h17.2.symm ▸ hiSeg
    rw [hq, FUNCT_1.th47 hp.1.2 (hq ▸ hidom)]
  · have hsub : RELAT_1.dom p ⊆ FINSEQ_1.Seg n := by
      rw [← FINSEQ_1.def3 hp]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) hn).mp hge
    have hres := FUNCT_1.restrict_isFunction hp.1 (X := FINSEQ_1.Seg n)
    have hdom_eq : RELAT_1.dom (RELAT_1.restrict p (FINSEQ_1.Seg n)) = RELAT_1.dom p := by
      rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsub
    have h20 : q = p := hq.trans (FUNCT_1.th2 hres hp.1 hdom_eq fun x hx => FUNCT_1.th47 hp.1.2 hx)
    subst h20
    exact ⟨hp, XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp)), fun _ _ _ _ => rfl⟩

/-- `GRAPH_2:3` (`Th3`) — for `X ⊆ Seg k` and `Y ⊆ dom (Sgm X)`,
    `(Sgm X) * (Sgm Y) = Sgm (rng ((Sgm X) | Y))`. -/
theorem th3 {X Y k : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hX : X ⊆ FINSEQ_1.Seg k)
    (hY : Y ⊆ RELAT_1.dom (FINSEQ_1.Sgm X)) :
    RELAT_1.comp (FINSEQ_1.Sgm Y) (FINSEQ_1.Sgm X) =
      FINSEQ_1.Sgm (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm X) Y)) := by
  have hSX := FINSEQ_1.def13 ⟨k, hk, hX⟩
  have hYseg : Y ⊆ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.Sgm X)) :=
    FINSEQ_1.def3 hSX.1.1 ▸ hY
  have hSY := FINSEQ_1.def13 ⟨FINSEQ_1.len (FINSEQ_1.Sgm X), FINSEQ_1.len_isNatural hSX.1.1, hYseg⟩
  have hSY_mem : ∀ z, z ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) → FUNCT_1.apply (FINSEQ_1.Sgm Y) z ∈ Y := by
    intro z hz; have h := (FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨z, hz, rfl⟩; rwa [hSY.2.1] at h
  have hYfin : FINSET_1.isFinite Y := FINSET_1.th1 hYseg (seg_isFinite (FINSEQ_1.len_isNatural hSX.1.1))
  have hdomSY : RELAT_1.dom (FINSEQ_1.Sgm Y) = FINSEQ_1.Seg (CARD_1.card Y) := by
    exact FINSEQ_3.th40 (FINSEQ_1.len_isNatural hSX.1.1) hYseg
  let M := RELAT_1.comp (FINSEQ_1.Sgm Y) (FINSEQ_1.Sgm X)
  have hMfn : FUNCT_1.isFunction M := FUNCT_1.comp_isFunction hSY.1.1.1 hSX.1.1.1
  have hMdom : RELAT_1.dom M = FINSEQ_1.Seg (CARD_1.card Y) := by
    rw [← hdomSY]; apply eq_of_mem; intro z
    rw [FUNCT_1.th11 hSY.1.1.1.2]
    exact ⟨fun h => h.1, fun hz => ⟨hz, hY _ (hSY_mem z hz)⟩⟩
  have hMfs : FINSEQ_1.isFinSequence M := ⟨hMfn, CARD_1.card Y, card_fin_isNat hYfin, hMdom⟩
  have hMrng : RELAT_1.rng M = RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm X) Y) := by
    apply eq_of_mem; intro z; constructor
    · intro hz
      rcases (FUNCT_1.def3 hMfn.2).mp hz with ⟨i, hi, rfl⟩
      have hiSY : i ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hdomSY.symm ▸ (hMdom ▸ hi)
      rw [FUNCT_1.th12 hSY.1.1.1.2 hSX.1.1.1.2 hi]
      have hyY : FUNCT_1.apply (FINSEQ_1.Sgm Y) i ∈ Y := hSY_mem i hiSY
      have hres := FUNCT_1.restrict_isFunction hSX.1.1.1 (X := Y)
      have hydom : FUNCT_1.apply (FINSEQ_1.Sgm Y) i ∈ RELAT_1.dom (RELAT_1.restrict (FINSEQ_1.Sgm X) Y) := by
        rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hY _ hyY, hyY⟩
      exact (FUNCT_1.def3 hres.2).mpr ⟨_, hydom, (FUNCT_1.th47 hSX.1.1.1.2 hydom).symm⟩
    · intro hz
      have hres := FUNCT_1.restrict_isFunction hSX.1.1.1 (X := Y)
      rcases (FUNCT_1.def3 hres.2).mp hz with ⟨y, hydom, rfl⟩
      have hy_int := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hydom)
      rcases (FUNCT_1.def3 hSY.1.1.1.2).mp (hSY.2.1.symm ▸ hy_int.2) with ⟨i, hiSY, hyi⟩
      have hiM : i ∈ RELAT_1.dom M := hMdom.symm ▸ (hdomSY ▸ hiSY)
      refine (FUNCT_1.def3 hMfn.2).mpr ⟨i, hiM, ?_⟩
      rw [FUNCT_1.th12 hSY.1.1.1.2 hSX.1.1.1.2 hiM, ← hyi, FUNCT_1.th47 hSX.1.1.1.2 hydom]
  have hRsub : RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm X) Y) ⊆ FINSEQ_1.Seg k :=
    XBOOLE_1.th1 RELAT_1.th70 (hSX.2.1.symm ▸ hX)
  have hMnat : FINSEQ_1.isFinSequenceOf NUMBERS.NAT M :=
    ⟨hMfs, fun z hz => FINSEQ_1.seg_subset_NAT k z (hRsub z (hMrng ▸ hz))⟩
  refine FINSEQ_1.def13_unique ⟨k, hk, hRsub⟩ hMnat hMrng ?_
  intro l m k1 k2 hl hm hk1 hk2 h1l hlt hmle hk1_eq hk2_eq
  have hlM : l ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hMfs]; exact (FINSEQ_1.th1 hl).mpr ⟨h1l, le_trans_nat hl hm (FINSEQ_1.len_isNatural hMfs) hlt.1 hmle⟩
  have hmM : m ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hMfs]; exact (FINSEQ_1.th1 hm).mpr ⟨le_trans_nat one_isNat hl hm h1l hlt.1, hmle⟩
  have hlSY : l ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hdomSY.symm ▸ (hMdom ▸ hlM)
  have hmSY : m ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hdomSY.symm ▸ (hMdom ▸ hmM)
  have hyl_dom : FUNCT_1.apply (FINSEQ_1.Sgm Y) l ∈ RELAT_1.dom (FINSEQ_1.Sgm X) := hY _ (hSY_mem l hlSY)
  have hym_dom : FUNCT_1.apply (FINSEQ_1.Sgm Y) m ∈ RELAT_1.dom (FINSEQ_1.Sgm X) := hY _ (hSY_mem m hmSY)
  have hylN : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm Y) l) :=
    FINSEQ_1.seg_subset_NAT _ _ (FINSEQ_1.def3 hSX.1.1 ▸ hyl_dom)
  have hymN : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm Y) m) :=
    FINSEQ_1.seg_subset_NAT _ _ (FINSEQ_1.def3 hSX.1.1 ▸ hym_dom)
  have hSY_le : XXREAL_0.le m (FINSEQ_1.len (FINSEQ_1.Sgm Y)) :=
    ((FINSEQ_1.th1 hm).mp (FINSEQ_1.def3 hSY.1.1 ▸ hmSY)).2
  have hSY_lt := hSY.2.2 l m _ _ hl hm hylN hymN h1l hlt hSY_le rfl rfl
  rw [hk1_eq, hk2_eq, FUNCT_1.th12 hSY.1.1.1.2 hSX.1.1.1.2 hlM, FUNCT_1.th12 hSY.1.1.1.2 hSX.1.1.1.2 hmM]
  exact hSX.2.2 _ _ _ _ hylN hymN
    (hSX.1.2 _ ((FUNCT_1.def3 hSX.1.1.1.2).mpr ⟨_, hyl_dom, rfl⟩))
    (hSX.1.2 _ ((FUNCT_1.def3 hSX.1.1.1.2).mpr ⟨_, hym_dom, rfl⟩))
    ((FINSEQ_1.th1 hylN).mp (FINSEQ_1.def3 hSX.1.1 ▸ hyl_dom)).1 hSY_lt
    ((FINSEQ_1.th1 hymN).mp (FINSEQ_1.def3 hSX.1.1 ▸ hym_dom)).2 rfl rfl

/-- Interval of natural numbers `{ k ∈ NAT | m ≤ k ∧ k ≤ m + n }`. -/
noncomputable def natInterval (m n : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep NUMBERS.NAT (fun k => XXREAL_0.le m k ∧ XXREAL_0.le k (XCMPLX_0.add m n))

private theorem mem_natInterval {m n k : TarskiSet.{u}} :
    k ∈ natInterval m n ↔ ORDINAL1.isNatural k ∧ XXREAL_0.le m k ∧ XXREAL_0.le k (XCMPLX_0.add m n) := by
  unfold natInterval; rw [AXIOMS.sep_iff]; rfl

/-- `GRAPH_2:Lm1` — `card { k ∈ NAT | m ≤ k ∧ k ≤ m + n } = n + 1`. -/
theorem lm1 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (natInterval m n) ∧ CARD_1.card (natInterval m n) = XCMPLX_0.add n FUNCT_3.one := by
  refine NAT_1.sch_Ind (fun n => FINSET_1.isFinite (natInterval m n) ∧
      CARD_1.card (natInterval m n) = XCMPLX_0.add n FUNCT_3.one) ?_ ?_ n hn
  · have heq : natInterval m ∅ = TARSKI.singleton m := by
      apply eq_of_mem; intro k; rw [mem_natInterval, TARSKI.def1, add_zero_nat hm]
      exact ⟨fun ⟨hk, h1, h2⟩ => XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal hm) h2 h1,
             fun h => h.symm ▸ ⟨hm, XXREAL_0.le_refl (nat_isExtReal hm), XXREAL_0.le_refl (nat_isExtReal hm)⟩⟩
    rw [heq, zero_add_nat one_isNat]
    refine ⟨FINSET_1.singleton_isFinite m, ?_⟩
    rw [CARD_1.th30 m]; unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
    exact eq_of_mem fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, Or.inr⟩
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNat
    have hmk := NAT_1.add_isNatural hm hk
    have hmk1 := NAT_1.add_isNatural hmk one_isNat
    have htop_not : XCMPLX_0.add m (XCMPLX_0.add k FUNCT_3.one) ∉ natInterval m k := by
      intro hmem
      have hle := (mem_natInterval.mp hmem).2.2
      rw [← add_assoc_nat hm hk one_isNat] at hle
      have hlt := (NAT_1.th13 hmk hmk).mpr (XXREAL_0.le_refl (nat_isExtReal hmk))
      exact hlt.2 (XXREAL_0.th1 (nat_isExtReal hmk) (nat_isExtReal hmk1) hlt.1 hle)
    have hunion : natInterval m (XCMPLX_0.add k FUNCT_3.one) =
        natInterval m k ∪ TARSKI.singleton (XCMPLX_0.add m (XCMPLX_0.add k FUNCT_3.one)) := by
      apply eq_of_mem; intro z; rw [mem_natInterval, XBOOLE_0.def3, mem_natInterval, TARSKI.def1]
      constructor
      · rintro ⟨hz, hmz, hzle⟩
        by_cases htop : z = XCMPLX_0.add m (XCMPLX_0.add k FUNCT_3.one)
        · exact Or.inr htop
        · left; refine ⟨hz, hmz, ?_⟩
          rw [← add_assoc_nat hm hk one_isNat] at hzle htop
          exact (NAT_1.th13 hz hmk).mp ⟨hzle, htop⟩
      · rintro (⟨hz, hmz, hzk⟩ | rfl)
        · refine ⟨hz, hmz, le_trans_nat hz hmk (NAT_1.add_isNatural hm hk1) hzk ?_⟩
          rw [← add_assoc_nat hm hk one_isNat]; exact NAT_1.th11 hmk one_isNat
        · exact ⟨NAT_1.add_isNatural hm hk1, NAT_1.th11 hm hk1,
                 XXREAL_0.le_refl (nat_isExtReal (NAT_1.add_isNatural hm hk1))⟩
    rw [hunion]
    refine ⟨FINSET_1.union_isFinite ih.1 (FINSET_1.singleton_isFinite _), ?_⟩
    rw [CARD_2.th41 ih.1 htop_not, ih.2]

/-- `GRAPH_2:4` (`Th4`) — `card { k ∈ NAT | m ≤ k ∧ k ≤ m + n } = n + 1`. -/
theorem th4 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    CARD_1.card (natInterval m n) = XCMPLX_0.add n FUNCT_3.one :=
  (lm1 hm hn).2

/-- `GRAPH_2:5` (`Th5`) — for `1 ≤ l ≤ n`, `(Sgm { k ∈ NAT | m + 1 ≤ k ∧ k ≤ m + n }).l = m + l`. -/
theorem th5 {m n l : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hl : ORDINAL1.isNatural l)
    (h1l : XXREAL_0.le FUNCT_3.one l) (hln : XXREAL_0.le l n) :
    FUNCT_1.apply (FINSEQ_1.Sgm (AXIOMS.sep NUMBERS.NAT
      (fun k => XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) k ∧ XXREAL_0.le k (XCMPLX_0.add m n)))) l =
      XCMPLX_0.add m l := by
  let X := AXIOMS.sep NUMBERS.NAT
    (fun k => XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) k ∧ XXREAL_0.le k (XCMPLX_0.add m n))
  have hXsub : X ⊆ FINSEQ_1.Seg (XCMPLX_0.add m n) := fun k hk => by
    have ⟨hkN, h1, h2⟩ := (AXIOMS.sep_iff _ _ _).mp hk
    have hkNat := hkN
    have h1k : XXREAL_0.le FUNCT_3.one k :=
      le_trans_nat one_isNat (NAT_1.add_isNatural hm one_isNat) hkNat
        (add_comm_nat one_isNat hm ▸ NAT_1.th11 one_isNat hm) h1
    exact (FINSEQ_1.th1 hkNat).mpr ⟨h1k, h2⟩
  -- Build p : Seg n → NAT by p.i = m + i and apply FINSEQ_1.def13_unique!
  have ⟨p, hpfn, hpdom, hpapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg n) (fun i => XCMPLX_0.add m i)
  have hpfs : FINSEQ_1.isFinSequence p := ⟨hpfn, n, hn, hpdom⟩
  have hpnat : FINSEQ_1.isFinSequenceOf NUMBERS.NAT p := by
    refine ⟨hpfs, fun z hz => ?_⟩
    rcases (FUNCT_1.def3 hpfn.2).mp hz with ⟨i, hi, rfl⟩
    rw [hpapp i (hpdom ▸ hi)]
    exact NAT_1.add_isNatural hm (FINSEQ_1.seg_subset_NAT n i (hpdom ▸ hi))
  have hprng : RELAT_1.rng p = X := by
    apply eq_of_mem; intro k; constructor
    · intro hk
      rcases (FUNCT_1.def3 hpfn.2).mp hk with ⟨i, hi, rfl⟩
      have hiSeg : i ∈ FINSEQ_1.Seg n := hpdom ▸ hi
      have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT n i hiSeg
      have ⟨h1i, hin⟩ := (FINSEQ_1.th1 hiN).mp hiSeg
      rw [hpapp i hiSeg]
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨NAT_1.add_isNatural hm hiN, ?_, ?_⟩
      · rw [add_comm_nat hm one_isNat, add_comm_nat hm hiN]
        exact (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hiN) (nat_isReal hm)).mp h1i
      · rw [add_comm_nat hm hiN, add_comm_nat hm hn]
        exact (XREAL_1.th6 (nat_isReal hiN) (nat_isReal hn) (nat_isReal hm)).mp hin
    · intro hk
      have ⟨hkN, h1, h2⟩ := (AXIOMS.sep_iff _ _ _).mp hk
      have hkNat := hkN
      have hm_le_k : XXREAL_0.le m k :=
        le_trans_nat hm (NAT_1.add_isNatural hm one_isNat) hkNat (NAT_1.th11 hm one_isNat) h1
      let i := XCMPLX_0.sub k m
      have hiN : ORDINAL1.isNatural i := nat_sub_isNat hkNat hm hm_le_k
      have h1i : XXREAL_0.le FUNCT_3.one i := by
        have h9 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hm one_isNat)) (nat_isReal hkNat) (nat_isReal hm)).mp h1
        rwa [add_comm_nat hm one_isNat, add_sub_cancel_nat one_isNat hm] at h9
      have hin : XXREAL_0.le i n := by
        have h9 := (XREAL_1.th9 (nat_isReal hkNat) (nat_isReal (NAT_1.add_isNatural hm hn)) (nat_isReal hm)).mp h2
        rwa [add_comm_nat hm hn, add_sub_cancel_nat hn hm] at h9
      have hiSeg : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hiN).mpr ⟨h1i, hin⟩
      refine (FUNCT_1.def3 hpfn.2).mpr ⟨i, hpdom.symm ▸ hiSeg, ?_⟩
      rw [hpapp i hiSeg, add_comm_nat hm hiN, sub_add_cancel_nat hkNat hm]
  have hpSgm : p = FINSEQ_1.Sgm X := by
    refine FINSEQ_1.def13_unique ⟨XCMPLX_0.add m n, NAT_1.add_isNatural hm hn, hXsub⟩ hpnat hprng ?_
    intro a b k1 k2 ha hb _ _ h1a hlt hble hk1 hk2
    have hplen : FINSEQ_1.len p = n := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hpfs) hn ((FINSEQ_1.def3 hpfs).trans hpdom)
    have haSeg : a ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 ha).mpr ⟨h1a, le_trans_nat ha hb hn hlt.1 (hplen ▸ hble)⟩
    have hbSeg : b ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hb).mpr ⟨le_trans_nat one_isNat ha hb h1a hlt.1, hplen ▸ hble⟩
    rw [hk1, hk2, hpapp a haSeg, hpapp b hbSeg, add_comm_nat hm ha, add_comm_nat hm hb]
    exact XREAL_1.th8 (nat_isReal ha) (nat_isReal hb) (nat_isReal hm) (nat_isReal hm) hlt (XXREAL_0.le_refl (nat_isExtReal hm))
  have hlSeg : l ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hl).mpr ⟨h1l, hln⟩
  rw [← hpSgm, hpapp l hlSeg]

/-! ## Section 2: The Cut Operation (`Def1`, `Lm2`, `Th6`–`Th12`) -/

theorem cut_exists {p m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (_h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) :
    ∃ q, FINSEQ_1.isFinSequence q ∧
      XCMPLX_0.add (FINSEQ_1.len q) m = XCMPLX_0.add n FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → XXREAL_0.lt i (FINSEQ_1.len q) →
        FUNCT_1.apply q (XCMPLX_0.add i FUNCT_3.one) = FUNCT_1.apply p (XCMPLX_0.add m i) := by
  let L := XCMPLX_0.sub (XCMPLX_0.add n FUNCT_3.one) m
  have hmn1 : XXREAL_0.le m (XCMPLX_0.add n FUNCT_3.one) :=
    le_trans_nat hm hn (NAT_1.add_isNatural hn one_isNat) hmn (NAT_1.th11 hn one_isNat)
  have hLN : ORDINAL1.isNatural L := nat_sub_isNat (NAT_1.add_isNatural hn one_isNat) hm hmn1
  have ⟨q, hqfn, hqdom, hqapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg L)
    (fun k => FUNCT_1.apply p (XCMPLX_0.add m (XCMPLX_0.sub k FUNCT_3.one)))
  have hqfs : FINSEQ_1.isFinSequence q := ⟨hqfn, L, hLN, hqdom⟩
  have hqlen : FINSEQ_1.len q = L := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hqfs) hLN
    ((FINSEQ_1.def3 hqfs).trans hqdom)
  refine ⟨q, hqfs, hqlen.symm ▸ sub_add_cancel_nat (NAT_1.add_isNatural hn one_isNat) hm, fun i hi hilt => ?_⟩
  have hi1_le : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) L :=
    (add_one_le_iff_lt hi hLN).mpr (hqlen ▸ hilt)
  have hi1_Seg : XCMPLX_0.add i FUNCT_3.one ∈ FINSEQ_1.Seg L :=
    (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr
      ⟨add_comm_nat one_isNat hi ▸ NAT_1.th11 one_isNat hi, hi1_le⟩
  rw [hqapp _ hi1_Seg, add_sub_cancel_nat hi one_isNat]

/-- `GRAPH_2:def 1` (`Def1`) — `(m, n)-cut p`. -/
noncomputable def cut (m n p : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural m ∧ ORDINAL1.isNatural n ∧
         XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len p)
  then Classical.choose (cut_exists (p := p) h.1 h.2.1 h.2.2.1 h.2.2.2.1)
  else ∅

/-- Specification of `GRAPH_2:def 1` in the in-bounds case. -/
theorem def1_pos {p m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnp : XXREAL_0.le n (FINSEQ_1.len p)) :
    FINSEQ_1.isFinSequence (cut m n p) ∧
    XCMPLX_0.add (FINSEQ_1.len (cut m n p)) m = XCMPLX_0.add n FUNCT_3.one ∧
    ∀ i, ORDINAL1.isNatural i → XXREAL_0.lt i (FINSEQ_1.len (cut m n p)) →
      FUNCT_1.apply (cut m n p) (XCMPLX_0.add i FUNCT_3.one) = FUNCT_1.apply p (XCMPLX_0.add m i) := by
  unfold cut; rw [dite_eq_left ⟨hm, hn, h1m, hmn, hnp⟩]
  exact Classical.choose_spec (cut_exists (p := p) hm hn h1m hmn)

/-- Out-of-bounds case of `GRAPH_2:def 1`. -/
theorem def1_neg {p m n : TarskiSet.{u}}
    (h : ¬ (ORDINAL1.isNatural m ∧ ORDINAL1.isNatural n ∧
            XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len p))) :
    cut m n p = ∅ := by
  unfold cut; rw [dite_eq_right h]

theorem cut_isFinSequence (m n p : TarskiSet.{u}) : FINSEQ_1.isFinSequence (cut m n p) := by
  by_cases h : ORDINAL1.isNatural m ∧ ORDINAL1.isNatural n ∧
      XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len p)
  · exact (def1_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1
  · rw [def1_neg h]; exact FINSEQ_1.empty_isFinSequence

/-- `GRAPH_2:Lm2` — extended cut specification for `1 ≤ m ≤ n + 1` and `n ≤ len p`. -/
theorem lm2 {p m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn1 : XXREAL_0.le m (XCMPLX_0.add n FUNCT_3.one))
    (hnp : XXREAL_0.le n (FINSEQ_1.len p)) :
    XCMPLX_0.add (FINSEQ_1.len (cut m n p)) m = XCMPLX_0.add n FUNCT_3.one ∧
    ∀ i, ORDINAL1.isNatural i → XXREAL_0.lt i (FINSEQ_1.len (cut m n p)) →
      FUNCT_1.apply (cut m n p) (XCMPLX_0.add i FUNCT_3.one) = FUNCT_1.apply p (XCMPLX_0.add m i) := by
  by_cases hmn : XXREAL_0.le m n
  · exact (def1_pos hm hn h1m hmn hnp).2
  · have hm_eq : m = XCMPLX_0.add n FUNCT_3.one := by
      have hgt : XXREAL_0.lt n m :=
        ⟨(XXREAL_0.le_connected (nat_isExtReal hm) (nat_isExtReal hn)).resolve_left hmn,
         fun heq => hmn (heq ▸ XXREAL_0.le_refl (nat_isExtReal hn))⟩
      exact XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal (NAT_1.add_isNatural hn one_isNat))
        hmn1 ((add_one_le_iff_lt hn hm).mpr hgt)
    have h0 : cut m n p = ∅ := def1_neg (fun hc => hmn hc.2.2.2.1)
    rw [h0, len_empty_eq, zero_add_nat hm, hm_eq]
    refine ⟨rfl, fun i hi hilt => ?_⟩
    exfalso
    exact hilt.2 (XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal zero_isNat) hilt.1 (NAT_1.th2 hi))

/-- `GRAPH_2:6` (`Th6`) — for `1 ≤ m ≤ len p`, `(m, m)-cut p = <* p.m *>`. -/
theorem th6 {p m : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (h1m : XXREAL_0.le FUNCT_3.one m) (hmp : XXREAL_0.le m (FINSEQ_1.len p)) :
    cut m m p = FINSEQ_1.singletonSeq (FUNCT_1.apply p m) := by
  have hd := def1_pos hm hm h1m (XXREAL_0.le_refl (nat_isExtReal hm)) hmp
  have hlen1 : FINSEQ_1.len (cut m m p) = FUNCT_3.one := by
    have h := congrArg (fun x => XCMPLX_0.sub x m) hd.2.1
    rw [add_sub_cancel_nat (FINSEQ_1.len_isNatural hd.1) hm, add_comm_nat hm one_isNat,
        add_sub_cancel_nat one_isNat hm] at h
    exact h
  have hval : FUNCT_1.apply (cut m m p) FUNCT_3.one = FUNCT_1.apply p m := by
    have h0 := hd.2.2 ∅ zero_isNat (hlen1.symm ▸ zero_lt_one)
    rwa [zero_add_nat one_isNat, add_zero_nat hm] at h0
  exact (FINSEQ_1.th40 hd.1).mpr ⟨hlen1, hval⟩

/-- `GRAPH_2:7` (`Th7`) — `(1, len p)-cut p = p`. -/
theorem th7 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    cut FUNCT_3.one (FINSEQ_1.len p) p = p := by
  have hlp := FINSEQ_1.len_isNatural hp
  by_cases hp0 : p = ∅
  · subst hp0
    rw [len_empty_eq]
    exact def1_neg fun hc => zero_lt_one.2
      (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 hc.2.2.2.1)
  · have h1le := (FINSEQ_1.th20 hp).mp hp0
    have hd := def1_pos one_isNat hlp (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1le
      (XXREAL_0.le_refl (nat_isExtReal hlp))
    have hlen : FINSEQ_1.len (cut FUNCT_3.one (FINSEQ_1.len p) p) = FINSEQ_1.len p := by
      have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) hd.2.1
      rwa [add_sub_cancel_nat (FINSEQ_1.len_isNatural hd.1) one_isNat,
           add_sub_cancel_nat hlp one_isNat] at h
    refine FUNCT_1.th2 hd.1.1 hp.1 (by rw [← FINSEQ_1.def3 hd.1, ← FINSEQ_1.def3 hp, hlen]) fun k hk => ?_
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := hlen ▸ (FINSEQ_1.def3 hd.1 ▸ hk)
    have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
    have ⟨h1k, hklp⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
    obtain ⟨i, hi, _, hilp, rfl⟩ := (th1 zero_isNat hkN hlp).mp ⟨by rwa [zero_add_nat one_isNat], hklp⟩
    rw [hd.2.2 i hi (hlen.symm ▸ hilp), add_comm_nat one_isNat hi]

/-- `GRAPH_2:8` (`Th8`) — for `m ≤ n ≤ r ≤ len p`,
    `(m+1, n)-cut p ^ (n+1, r)-cut p = (m+1, r)-cut p`. -/
theorem th8 {p m n r : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hr : ORDINAL1.isNatural r)
    (hmn : XXREAL_0.le m n) (hnr : XXREAL_0.le n r) (hrp : XXREAL_0.le r (FINSEQ_1.len p)) :
    FINSEQ_1.concat (cut (XCMPLX_0.add m FUNCT_3.one) n p) (cut (XCMPLX_0.add n FUNCT_3.one) r p) =
      cut (XCMPLX_0.add m FUNCT_3.one) r p := by
  have hlp := FINSEQ_1.len_isNatural hp
  have hm1 := NAT_1.add_isNatural hm one_isNat
  have hn1 := NAT_1.add_isNatural hn one_isNat
  have h1m1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add m FUNCT_3.one) :=
    add_comm_nat one_isNat hm ▸ NAT_1.th11 one_isNat hm
  have h1n1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add n FUNCT_3.one) :=
    add_comm_nat one_isNat hn ▸ NAT_1.th11 one_isNat hn
  have hnp : XXREAL_0.le n (FINSEQ_1.len p) := le_trans_nat hn hr hlp hnr hrp
  have hmr : XXREAL_0.le m r := le_trans_nat hm hn hr hmn hnr
  have h1 := lm2 hm1 hn h1m1 ((XREAL_1.th6 (nat_isReal hm) (nat_isReal hn) (nat_isReal one_isNat)).mp hmn) hnp
  have h2 := lm2 hn1 hr h1n1 ((XREAL_1.th6 (nat_isReal hn) (nat_isReal hr) (nat_isReal one_isNat)).mp hnr) hrp
  have h3 := lm2 hm1 hr h1m1 ((XREAL_1.th6 (nat_isReal hm) (nat_isReal hr) (nat_isReal one_isNat)).mp hmr) hrp
  let q1 := cut (XCMPLX_0.add m FUNCT_3.one) n p
  let q2 := cut (XCMPLX_0.add n FUNCT_3.one) r p
  let q3 := cut (XCMPLX_0.add m FUNCT_3.one) r p
  have hq1 := cut_isFinSequence (XCMPLX_0.add m FUNCT_3.one) n p
  have hq2 := cut_isFinSequence (XCMPLX_0.add n FUNCT_3.one) r p
  have hq3 := cut_isFinSequence (XCMPLX_0.add m FUNCT_3.one) r p
  have hl1 := FINSEQ_1.len_isNatural hq1
  have hl2 := FINSEQ_1.len_isNatural hq2
  have hl3 := FINSEQ_1.len_isNatural hq3
  have hl1_eq : XCMPLX_0.add (FINSEQ_1.len q1) m = n := by
    have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) h1.1
    rw [← add_assoc_nat hl1 hm one_isNat, add_sub_cancel_nat (NAT_1.add_isNatural hl1 hm) one_isNat,
        add_sub_cancel_nat hn one_isNat] at h
    exact h
  have hl2_eq : XCMPLX_0.add (FINSEQ_1.len q2) n = r := by
    have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) h2.1
    rw [← add_assoc_nat hl2 hn one_isNat, add_sub_cancel_nat (NAT_1.add_isNatural hl2 hn) one_isNat,
        add_sub_cancel_nat hr one_isNat] at h
    exact h
  have hl3_eq : XCMPLX_0.add (FINSEQ_1.len q3) m = r := by
    have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) h3.1
    rw [← add_assoc_nat hl3 hm one_isNat, add_sub_cancel_nat (NAT_1.add_isNatural hl3 hm) one_isNat,
        add_sub_cancel_nat hr one_isNat] at h
    exact h
  have hlen_cat : FINSEQ_1.len (FINSEQ_1.concat q1 q2) = FINSEQ_1.len q3 := by
    rw [FINSEQ_1.th22 hq1 hq2]
    have hsum : XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len q1) (FINSEQ_1.len q2)) m =
        XCMPLX_0.add (FINSEQ_1.len q3) m := by
      rw [hl3_eq, add_comm_nat hl1 hl2, add_assoc_nat hl2 hl1 hm, hl1_eq, hl2_eq]
    have hsub := congrArg (fun x => XCMPLX_0.sub x m) hsum
    rwa [add_sub_cancel_nat (NAT_1.add_isNatural hl1 hl2) hm, add_sub_cancel_nat hl3 hm] at hsub
  have hcat := FINSEQ_1.concat_isFinSequence hq1 hq2
  refine FUNCT_1.th2 hcat.1 hq3.1 (by rw [← FINSEQ_1.def3 hcat, ← FINSEQ_1.def3 hq3, hlen_cat]) fun k hk => ?_
  have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len q3) := hlen_cat ▸ (FINSEQ_1.def3 hcat ▸ hk)
  have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
  have ⟨h1k, hkl3⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
  obtain ⟨i, hi, _, hil3, rfl⟩ := (th1 zero_isNat hkN hl3).mp ⟨by rwa [zero_add_nat one_isNat], hkl3⟩
  rw [h3.2 i hi hil3]
  by_cases hi1 : XXREAL_0.lt i (FINSEQ_1.len q1)
  · have hi1_dom : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom q1 := by
      rw [← FINSEQ_1.def3 hq1]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr
        ⟨add_comm_nat one_isNat hi ▸ NAT_1.th11 one_isNat hi, (add_one_le_iff_lt hi hl1).mpr hi1⟩
    rw [(FINSEQ_1.def7 hq1 hq2).2.1 _ hi1_dom, h1.2 i hi hi1]
  · have hl1_le_i : XXREAL_0.le (FINSEQ_1.len q1) i := by
      by_cases heq : i = FINSEQ_1.len q1
      · rw [heq]; exact XXREAL_0.le_refl (nat_isExtReal hl1)
      · exact (XXREAL_0.le_connected (nat_isExtReal hl1) (nat_isExtReal hi)).resolve_right fun h => hi1 ⟨h, heq⟩
    let j := XCMPLX_0.sub i (FINSEQ_1.len q1)
    have hj : ORDINAL1.isNatural j := nat_sub_isNat hi hl1 hl1_le_i
    have hlen_sum : FINSEQ_1.len q3 = XCMPLX_0.add (FINSEQ_1.len q1) (FINSEQ_1.len q2) := by
      rw [← hlen_cat, FINSEQ_1.th22 hq1 hq2]
    have hj_lt : XXREAL_0.lt j (FINSEQ_1.len q2) := by
      rw [hlen_sum] at hil3
      refine ⟨?_, fun heq => hil3.2 (by rw [← sub_add_cancel_nat hi hl1]; change XCMPLX_0.add j _ = _; rw [heq, add_comm_nat hl2 hl1])⟩
      have hsub := (XREAL_1.th9 (nat_isReal hi) (nat_isReal (NAT_1.add_isNatural hl1 hl2)) (nat_isReal hl1)).mp hil3.1
      rwa [add_comm_nat hl1 hl2, add_sub_cancel_nat hl2 hl1] at hsub
    have hj1_dom : XCMPLX_0.add j FUNCT_3.one ∈ RELAT_1.dom q2 := by
      rw [← FINSEQ_1.def3 hq2]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hj one_isNat)).mpr
        ⟨add_comm_nat one_isNat hj ▸ NAT_1.th11 one_isNat hj, (add_one_le_iff_lt hj hl2).mpr hj_lt⟩
    have hi1_eq : XCMPLX_0.add i FUNCT_3.one = XCMPLX_0.add (FINSEQ_1.len q1) (XCMPLX_0.add j FUNCT_3.one) := by
      rw [← add_assoc_nat hl1 hj one_isNat, add_comm_nat hl1 hj, sub_add_cancel_nat hi hl1]
    rw [hi1_eq, (FINSEQ_1.def7 hq1 hq2).2.2 _ hj1_dom, h2.2 j hj hj_lt]
    have hidx : XCMPLX_0.add (XCMPLX_0.add n FUNCT_3.one) j = XCMPLX_0.add (XCMPLX_0.add m FUNCT_3.one) i := by
      rw [← hl1_eq, add_comm_nat hl1 hm, add_assoc_nat hm hl1 one_isNat,
          add_comm_nat hl1 one_isNat, ← add_assoc_nat hm one_isNat hl1,
          add_assoc_nat hm1 hl1 hj, add_comm_nat hl1 hj, sub_add_cancel_nat hi hl1]
    rw [hidx]

/-- `GRAPH_2:9` (`Th9`) — for `m ≤ len p`, `(1, m)-cut p ^ (m+1, len p)-cut p = p`. -/
theorem th9 {p m : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hm : ORDINAL1.isNatural m)
    (hmp : XXREAL_0.le m (FINSEQ_1.len p)) :
    FINSEQ_1.concat (cut FUNCT_3.one m p) (cut (XCMPLX_0.add m FUNCT_3.one) (FINSEQ_1.len p) p) = p := by
  have h := th8 hp zero_isNat hm (FINSEQ_1.len_isNatural hp) (NAT_1.th2 hm) hmp
    (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp)))
  rwa [zero_add_nat one_isNat, th7 hp] at h

/-- `GRAPH_2:10` (`Th10`) — for `m ≤ n ≤ len p`,
    `(1, m)-cut p ^ (m+1, n)-cut p ^ (n+1, len p)-cut p = p`. -/
theorem th10 {p m n : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hmn : XXREAL_0.le m n) (hnp : XXREAL_0.le n (FINSEQ_1.len p)) :
    FINSEQ_1.concat (FINSEQ_1.concat (cut FUNCT_3.one m p) (cut (XCMPLX_0.add m FUNCT_3.one) n p))
      (cut (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len p) p) = p := by
  have h := th8 hp zero_isNat hm hn (NAT_1.th2 hm) hmn hnp
  rw [zero_add_nat one_isNat] at h
  rw [h, th9 hp hn hnp]

/-- `GRAPH_2:11` (`Th11`) — `rng ((m, n)-cut p) ⊆ rng p`. -/
theorem th11 {p m n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.rng (cut m n p) ⊆ RELAT_1.rng p := by
  by_cases h : ORDINAL1.isNatural m ∧ ORDINAL1.isNatural n ∧
      XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len p)
  · rcases h with ⟨hm, hn, h1m, hmn, hnp⟩
    have hd := def1_pos hm hn h1m hmn hnp
    have hlq := FINSEQ_1.len_isNatural hd.1
    intro z hz
    rcases (FUNCT_1.def3 hd.1.1.2).mp hz with ⟨k, hk, rfl⟩
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len (cut m n p)) := FINSEQ_1.def3 hd.1 ▸ hk
    have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
    have ⟨h1k, hkl⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
    obtain ⟨i, hi, _, hil, rfl⟩ := (th1 zero_isNat hkN hlq).mp ⟨by rwa [zero_add_nat one_isNat], hkl⟩
    rw [hd.2.2 i hi hil]
    have hmi_dom : XCMPLX_0.add m i ∈ RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hp]
      have hle_n : XXREAL_0.le (XCMPLX_0.add m i) n := by
        have hlt1 : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len (cut m n p)) :=
          (add_one_le_iff_lt hi hlq).mpr hil
        have hadd := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hi one_isNat)) (nat_isReal hlq) (nat_isReal hm)).mp hlt1
        rw [hd.2.1, add_comm_nat hi one_isNat, add_assoc_nat one_isNat hi hm, add_comm_nat hi hm,
            add_comm_nat one_isNat (NAT_1.add_isNatural hm hi)] at hadd
        exact (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hm hi)) (nat_isReal hn) (nat_isReal one_isNat)).mpr hadd
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hm hi)).mpr
        ⟨le_trans_nat one_isNat hm (NAT_1.add_isNatural hm hi) h1m (NAT_1.th11 hm hi),
         le_trans_nat (NAT_1.add_isNatural hm hi) hn (FINSEQ_1.len_isNatural hp) hle_n hnp⟩
    exact (FUNCT_1.def3 hp.1.2).mpr ⟨_, hmi_dom, rfl⟩
  · rw [def1_neg h, RELAT_1.th38.2]; exact fun z hz => (not_mem_empty z hz).elim

/-- Redefinition (`GRAPH_2`): if `p` is a `FinSequence of D`, then `(m, n)-cut p` is a `FinSequence of D`. -/
theorem cut_isFinSequenceOf {D p m n : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) :
    FINSEQ_1.isFinSequenceOf D (cut m n p) :=
  ⟨cut_isFinSequence m n p, XBOOLE_1.th1 (th11 hp.1) hp.2⟩

/-- `GRAPH_2:12` (`Th12`) — for `1 ≤ m ≤ n ≤ len p`,
    `((m, n)-cut p).1 = p.m ∧ ((m, n)-cut p).(len ((m, n)-cut p)) = p.n`. -/
theorem th12 {p m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnp : XXREAL_0.le n (FINSEQ_1.len p)) :
    FUNCT_1.apply (cut m n p) FUNCT_3.one = FUNCT_1.apply p m ∧
      FUNCT_1.apply (cut m n p) (FINSEQ_1.len (cut m n p)) = FUNCT_1.apply p n := by
  have hd := def1_pos hm hn h1m hmn hnp
  have hlq := FINSEQ_1.len_isNatural hd.1
  have h1le_lq : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len (cut m n p)) := by
    have hadd : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one m) (XCMPLX_0.add (FINSEQ_1.len (cut m n p)) m) := by
      rw [hd.2.1, add_comm_nat one_isNat hm]
      exact (XREAL_1.th6 (nat_isReal hm) (nat_isReal hn) (nat_isReal one_isNat)).mp hmn
    exact (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hlq) (nat_isReal hm)).mpr hadd
  have h0lt : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len (cut m n p)) :=
    lt_le_trans_nat zero_isNat one_isNat hlq zero_lt_one h1le_lq
  constructor
  · have h0 := hd.2.2 ∅ zero_isNat h0lt
    rwa [zero_add_nat one_isNat, add_zero_nat hm] at h0
  · let i := XCMPLX_0.sub (FINSEQ_1.len (cut m n p)) FUNCT_3.one
    have hi : ORDINAL1.isNatural i := nat_sub_isNat hlq one_isNat h1le_lq
    have hi_lt : XXREAL_0.lt i (FINSEQ_1.len (cut m n p)) :=
      (add_one_le_iff_lt hi hlq).mp ((sub_add_cancel_nat hlq one_isNat).symm ▸ XXREAL_0.le_refl (nat_isExtReal hlq))
    have hlast := hd.2.2 i hi hi_lt
    rw [sub_add_cancel_nat hlq one_isNat] at hlast
    rw [hlast]
    have hmi : XCMPLX_0.add m i = n := by
      have h1 : XCMPLX_0.add (XCMPLX_0.add m i) FUNCT_3.one = XCMPLX_0.add n FUNCT_3.one := by
        rw [add_assoc_nat hm hi one_isNat, sub_add_cancel_nat hlq one_isNat, add_comm_nat hm hlq, hd.2.1]
      have h2 := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) h1
      rwa [add_sub_cancel_nat (NAT_1.add_isNatural hm hi) one_isNat, add_sub_cancel_nat hn one_isNat] at h2
    rw [hmi]

/-! ## Section 3: The Glueing Catenation (`Def2`, `Th13`–`Th18`) -/

/-- `GRAPH_2:def 2` (`Def2`) — glueing catenation `p ^' q = p ^ (2, len q)-cut q`. -/
noncomputable def glue (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.concat p (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)

theorem glue_isFinSequence {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (q : TarskiSet.{u}) :
    FINSEQ_1.isFinSequence (glue p q) :=
  FINSEQ_1.concat_isFinSequence hp (cut_isFinSequence _ _ q)

/-- `GRAPH_2:13` (`Th13`) — for `q ≠ ∅`, `len (p ^' q) + 1 = len p + len q`. -/
theorem th13 {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hq0 : q ≠ ∅) :
    XCMPLX_0.add (FINSEQ_1.len (glue p q)) FUNCT_3.one = XCMPLX_0.add (FINSEQ_1.len p) (FINSEQ_1.len q) := by
  have hlp := FINSEQ_1.len_isNatural hp
  have hlq := FINSEQ_1.len_isNatural hq
  have h1lq : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len q) := (FINSEQ_1.th20 hq).mp hq0
  have h2le : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) :=
    (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hlq) (nat_isReal one_isNat)).mp h1lq
  have hcut := lm2 two_isNat hlq (NAT_1.th11 one_isNat one_isNat) h2le (XXREAL_0.le_refl (nat_isExtReal hlq))
  have hlc := FINSEQ_1.len_isNatural (cut_isFinSequence (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)
  have hlc1 : XCMPLX_0.add (FINSEQ_1.len (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)) FUNCT_3.one =
      FINSEQ_1.len q := by
    have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) hcut.1
    rw [← add_assoc_nat hlc one_isNat one_isNat, add_sub_cancel_nat (NAT_1.add_isNatural hlc one_isNat) one_isNat,
        add_sub_cancel_nat hlq one_isNat] at h
    exact h
  unfold glue
  rw [FINSEQ_1.th22 hp (cut_isFinSequence _ _ q), add_assoc_nat hlp hlc one_isNat, hlc1]

/-- `GRAPH_2:14` (`Th14`) — for `1 ≤ k ≤ len p`, `(p ^' q).k = p.k`. -/
theorem th14 {p q k : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (h1k : XXREAL_0.le FUNCT_3.one k) (hkp : XXREAL_0.le k (FINSEQ_1.len p)) :
    FUNCT_1.apply (glue p q) k = FUNCT_1.apply p k := by
  have hkdom : k ∈ RELAT_1.dom p := by rw [← FINSEQ_1.def3 hp]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkp⟩
  exact (FINSEQ_1.def7 hp (cut_isFinSequence _ _ q)).2.1 _ hkdom

/-- `GRAPH_2:15` (`Th15`) — for `1 ≤ k < len q`, `(p ^' q).(len p + k) = q.(k + 1)`. -/
theorem th15 {p q k : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hk : ORDINAL1.isNatural k)
    (h1k : XXREAL_0.le FUNCT_3.one k) (hkq : XXREAL_0.lt k (FINSEQ_1.len q)) :
    FUNCT_1.apply (glue p q) (XCMPLX_0.add (FINSEQ_1.len p) k) =
      FUNCT_1.apply q (XCMPLX_0.add k FUNCT_3.one) := by
  have hlq := FINSEQ_1.len_isNatural hq
  have h2le : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) :=
    le_trans_nat two_isNat (NAT_1.add_isNatural hk one_isNat) hlq
      ((XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hk) (nat_isReal one_isNat)).mp h1k)
      ((add_one_le_iff_lt hk hlq).mpr hkq)
  have hd := def1_pos (p := q) two_isNat hlq (NAT_1.th11 one_isNat one_isNat) h2le (XXREAL_0.le_refl (nat_isExtReal hlq))
  have hlc := FINSEQ_1.len_isNatural hd.1
  have hlc_eq : XCMPLX_0.add (FINSEQ_1.len (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)) FUNCT_3.one =
      FINSEQ_1.len q := by
    have h := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) hd.2.1
    rw [← add_assoc_nat hlc one_isNat one_isNat, add_sub_cancel_nat (NAT_1.add_isNatural hlc one_isNat) one_isNat,
        add_sub_cancel_nat hlq one_isNat] at h
    exact h
  have hk_le_lc : XXREAL_0.le k (FINSEQ_1.len (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)) :=
    (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlc) (nat_isReal one_isNat)).mpr
      (hlc_eq.symm ▸ (add_one_le_iff_lt hk hlq).mpr hkq)
  have hkdom : k ∈ RELAT_1.dom (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q) := by
    rw [← FINSEQ_1.def3 hd.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_lc⟩
  unfold glue
  rw [(FINSEQ_1.def7 hp hd.1).2.2 _ hkdom]
  let i := XCMPLX_0.sub k FUNCT_3.one
  have hi : ORDINAL1.isNatural i := nat_sub_isNat hk one_isNat h1k
  have hi_lt : XXREAL_0.lt i (FINSEQ_1.len (cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) q)) :=
    (add_one_le_iff_lt hi hlc).mp ((sub_add_cancel_nat hk one_isNat).symm ▸ hk_le_lc)
  have hval := hd.2.2 i hi hi_lt
  rw [sub_add_cancel_nat hk one_isNat] at hval
  rw [hval]
  have hidx : XCMPLX_0.add (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) i = XCMPLX_0.add k FUNCT_3.one := by
    rw [add_assoc_nat one_isNat one_isNat hi, add_comm_nat one_isNat hi,
        sub_add_cancel_nat hk one_isNat, add_comm_nat one_isNat hk]
  rw [hidx]

/-- `GRAPH_2:16` (`Th16`) — for `1 < len q`, `(p ^' q).(len (p ^' q)) = q.(len q)`. -/
theorem th16 {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h1q : XXREAL_0.lt FUNCT_3.one (FINSEQ_1.len q)) :
    FUNCT_1.apply (glue p q) (FINSEQ_1.len (glue p q)) = FUNCT_1.apply q (FINSEQ_1.len q) := by
  have hlq := FINSEQ_1.len_isNatural hq
  have hlp := FINSEQ_1.len_isNatural hp
  let k := XCMPLX_0.sub (FINSEQ_1.len q) FUNCT_3.one
  have hk : ORDINAL1.isNatural k := nat_sub_isNat hlq one_isNat h1q.1
  have h2le : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len q) :=
    (add_one_le_iff_lt one_isNat hlq).mpr h1q
  have h1k : XXREAL_0.le FUNCT_3.one k := by
    have h9 := (XREAL_1.th9 (nat_isReal two_isNat) (nat_isReal hlq) (nat_isReal one_isNat)).mp h2le
    rwa [add_sub_cancel_nat one_isNat one_isNat] at h9
  have hkq : XXREAL_0.lt k (FINSEQ_1.len q) :=
    (add_one_le_iff_lt hk hlq).mp ((sub_add_cancel_nat hlq one_isNat).symm ▸ XXREAL_0.le_refl (nat_isExtReal hlq))
  have hq0 : q ≠ ∅ := (FINSEQ_1.th20 hq).mpr h1q.1
  have hlen_glue : FINSEQ_1.len (glue p q) = XCMPLX_0.add (FINSEQ_1.len p) k := by
    have h13 := th13 hp hq hq0
    have h1 : XCMPLX_0.add (FINSEQ_1.len (glue p q)) FUNCT_3.one =
        XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len p) k) FUNCT_3.one := by
      rw [h13, add_assoc_nat hlp hk one_isNat, sub_add_cancel_nat hlq one_isNat]
    have h2 := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) h1
    rwa [add_sub_cancel_nat (FINSEQ_1.len_isNatural (glue_isFinSequence hp q)) one_isNat,
         add_sub_cancel_nat (NAT_1.add_isNatural hlp hk) one_isNat] at h2
  rw [hlen_glue, th15 hp hq hk h1k hkq, sub_add_cancel_nat hlq one_isNat]

/-- `GRAPH_2:17` (`Th17`) — `rng (p ^' q) ⊆ rng p ∪ rng q`. -/
theorem th17 {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    RELAT_1.rng (glue p q) ⊆ RELAT_1.rng p ∪ RELAT_1.rng q := by
  unfold glue
  rw [FINSEQ_1.th31 hp (cut_isFinSequence _ _ q)]
  exact XBOOLE_1.th13 ((fun _ h => h)) (th11 hq)

/-- Redefinition (`GRAPH_2`): if `p, q` are `FinSequence of D`, then `p ^' q` is a `FinSequence of D`. -/
theorem glue_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (glue p q) :=
  ⟨glue_isFinSequence hp.1 q, XBOOLE_1.th1 (th17 hp.1 hq.1) (XBOOLE_1.th8 hp.2 hq.2)⟩

/-- `GRAPH_2:18` (`Th18`) — if `p ≠ ∅`, `q ≠ ∅`, and `p.(len p) = q.1`,
    then `rng (p ^' q) = rng p ∪ rng q`. -/
theorem th18 {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hp0 : p ≠ ∅) (hq0 : q ≠ ∅) (hmatch : FUNCT_1.apply p (FINSEQ_1.len p) = FUNCT_1.apply q FUNCT_3.one) :
    RELAT_1.rng (glue p q) = RELAT_1.rng p ∪ RELAT_1.rng q := by
  apply eq_of_mem; intro z; constructor
  · exact fun hz => th17 hp hq z hz
  · intro hz
    have hlp := FINSEQ_1.len_isNatural hp
    have hlq := FINSEQ_1.len_isNatural hq
    have h1p : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len p) := (FINSEQ_1.th20 hp).mp hp0
    have h1q : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len q) := (FINSEQ_1.th20 hq).mp hq0
    have h13 := th13 hp hq hq0
    have hlg := FINSEQ_1.len_isNatural (glue_isFinSequence hp q)
    have hlp_le_lg : XXREAL_0.le (FINSEQ_1.len p) (FINSEQ_1.len (glue p q)) := by
      unfold glue; rw [FINSEQ_1.th22 hp (cut_isFinSequence _ _ q)]
      exact NAT_1.th11 hlp (FINSEQ_1.len_isNatural (cut_isFinSequence _ _ q))
    rcases (XBOOLE_0.def3 _ _ _).mp hz with hzp | hzq
    · rcases (FUNCT_1.def3 hp.1.2).mp hzp with ⟨k, hk, rfl⟩
      have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := FINSEQ_1.def3 hp ▸ hk
      have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
      have ⟨h1k, hkp⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
      have hkdom : k ∈ RELAT_1.dom (glue p q) := by
        rw [← FINSEQ_1.def3 (glue_isFinSequence hp q)]
        exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, le_trans_nat hkN hlp hlg hkp hlp_le_lg⟩
      exact (FUNCT_1.def3 (glue_isFinSequence hp q).1.2).mpr ⟨k, hkdom, (th14 hp hkN h1k hkp).symm⟩
    · rcases (FUNCT_1.def3 hq.1.2).mp hzq with ⟨k, hk, rfl⟩
      have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len q) := FINSEQ_1.def3 hq ▸ hk
      have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
      have ⟨h1k, hkq⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
      by_cases hk1 : k = FUNCT_3.one
      · rw [hk1, ← hmatch]
        have hpdom : FINSEQ_1.len p ∈ RELAT_1.dom (glue p q) := by
          rw [← FINSEQ_1.def3 (glue_isFinSequence hp q)]
          exact (FINSEQ_1.th1 hlp).mpr ⟨h1p, hlp_le_lg⟩
        exact (FUNCT_1.def3 (glue_isFinSequence hp q).1.2).mpr
          ⟨FINSEQ_1.len p, hpdom, (th14 hp hlp h1p (XXREAL_0.le_refl (nat_isExtReal hlp))).symm⟩
      · have h1lt : XXREAL_0.lt FUNCT_3.one k := ⟨h1k, fun h => hk1 h.symm⟩
        let j := XCMPLX_0.sub k FUNCT_3.one
        have hj : ORDINAL1.isNatural j := nat_sub_isNat hkN one_isNat h1k
        have h1j : XXREAL_0.le FUNCT_3.one j := by
          have h9 := (XREAL_1.th9 (nat_isReal two_isNat) (nat_isReal hkN) (nat_isReal one_isNat)).mp
            ((add_one_le_iff_lt one_isNat hkN).mpr h1lt)
          rwa [add_sub_cancel_nat one_isNat one_isNat] at h9
        have hjq : XXREAL_0.lt j (FINSEQ_1.len q) :=
          (add_one_le_iff_lt hj hlq).mp ((sub_add_cancel_nat hkN one_isNat).symm ▸ hkq)
        have hdom : XCMPLX_0.add (FINSEQ_1.len p) j ∈ RELAT_1.dom (glue p q) := by
          rw [← FINSEQ_1.def3 (glue_isFinSequence hp q)]
          refine (FINSEQ_1.th1 (NAT_1.add_isNatural hlp hj)).mpr ⟨?_, ?_⟩
          · exact le_trans_nat one_isNat hlp (NAT_1.add_isNatural hlp hj) h1p (NAT_1.th11 hlp hj)
          · have hle1 : XXREAL_0.le (XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len p) j) FUNCT_3.one)
                (XCMPLX_0.add (FINSEQ_1.len (glue p q)) FUNCT_3.one) := by
              rw [h13, add_assoc_nat hlp hj one_isNat, sub_add_cancel_nat hkN one_isNat,
                  add_comm_nat hlp hkN, add_comm_nat hlp hlq]
              exact (XREAL_1.th6 (nat_isReal hkN) (nat_isReal hlq) (nat_isReal hlp)).mp hkq
            exact (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hlp hj)) (nat_isReal hlg) (nat_isReal one_isNat)).mpr hle1
        refine (FUNCT_1.def3 (glue_isFinSequence hp q).1.2).mpr ⟨XCMPLX_0.add (FINSEQ_1.len p) j, hdom, ?_⟩
        rw [th15 hp hq hj h1j hjq, sub_add_cancel_nat hkN one_isNat]


/-! ## Section 4: Two-Valued Alternating FinSequences (`Def3`–`Def4`, `Lm3`–`Lm6`, `Th19`–`Th23`) -/

private theorem two_eq_num2 : XCMPLX_0.add (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one = CARD_1.num2 := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
    unfold FUNCT_3.one CARD_1.num1 CARD_1.num0 ORDINAL1.succ
    exact eq_of_mem fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  have hnot : (FUNCT_3.one : TarskiSet.{u}) ∉ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    fun h => zero_lt_one.2 ((TARSKI.def1 _ _).mp h).symm
  have hu : TARSKI.singleton (∅ : TarskiSet.{u}) ∪ TARSKI.singleton FUNCT_3.one =
      TARSKI.upair ∅ FUNCT_3.one :=
    eq_of_mem fun z => by rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]
  have h41 := CARD_2.th41 (FINSET_1.singleton_isFinite (∅ : TarskiSet.{u})) hnot
  rw [hu, CARD_1.th30 ∅, ← h1, CARD_2.th57 zero_lt_one.2] at h41
  exact h41.symm

private theorem card_upair_eq_two {x y : TarskiSet.{u}} (hxy : x ≠ y) :
    CARD_1.card (TARSKI.upair x y) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one := by
  rw [CARD_2.th57 hxy, two_eq_num2]

/-- `GRAPH_2:def 3` (`Def3`) — a finite sequence `f` is `TwoValued` iff `card (rng f) = 2`. -/
def isTwoValued (f : TarskiSet.{u}) : Prop :=
  CARD_1.card (RELAT_1.rng f) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one

/-- `GRAPH_2:def 4` (`Def4`) — a finite sequence `f` is `Alternating` iff adjacent terms differ. -/
def isAlternating (f : TarskiSet.{u}) : Prop :=
  ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i →
    XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len f) →
    FUNCT_1.apply f i ≠ FUNCT_1.apply f (XCMPLX_0.add i FUNCT_3.one)

/-- `GRAPH_2:Lm3` — properties of `<* 1, 2 *>`. -/
theorem lm3 :
    let p : TarskiSet.{u} := FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)
    XXREAL_0.lt (FUNCT_3.one : TarskiSet.{u}) (FINSEQ_1.len p) ∧
    (FUNCT_3.one : TarskiSet.{u}) ≠ XCMPLX_0.add FUNCT_3.one FUNCT_3.one ∧
    RELAT_1.rng p = TARSKI.upair FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) := by
  let p : TarskiSet.{u} := FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)
  have hp : FINSEQ_1.isFinSequence p := FINSEQ_1.pairSeq_isFinSequence _ _
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have h1lt2 : XXREAL_0.lt (FUNCT_3.one : TarskiSet.{u}) (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) :=
    (NAT_1.th13 one_isNat one_isNat).mpr (XXREAL_0.le_refl (nat_isExtReal one_isNat))
  refine ⟨by rw [h44.1, ← two_eq_num2]; exact h1lt2, h1lt2.2, ?_⟩
  change RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.singletonSeq FUNCT_3.one)
    (FINSEQ_1.singletonSeq (XCMPLX_0.add FUNCT_3.one FUNCT_3.one))) = _
  rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence (XCMPLX_0.add FUNCT_3.one FUNCT_3.one))).mp rfl).2]
  exact eq_of_mem fun z => by
    rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]

/-- `GRAPH_2:19` (`Th19`) — `p is TwoValued ↔ 1 < len p ∧ ∃ x y, x ≠ y ∧ rng p = {x, y}`. -/
theorem th19 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    isTwoValued p ↔ XXREAL_0.lt FUNCT_3.one (FINSEQ_1.len p) ∧
      ∃ x y, x ≠ y ∧ RELAT_1.rng p = TARSKI.upair x y := by
  have hlp := FINSEQ_1.len_isNatural hp
  constructor
  · intro htv
    unfold isTwoValued at htv
    rw [two_eq_num2] at htv
    obtain ⟨x, y, hxy, hrng⟩ := CARD_2.th60 htv
    refine ⟨?_, x, y, hxy, hrng⟩
    have hx_rng : x ∈ RELAT_1.rng p := hrng.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have hy_rng : y ∈ RELAT_1.rng p := hrng.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    rcases (FUNCT_1.def3 hp.1.2).mp hx_rng with ⟨ix, hix, rfl⟩
    rcases (FUNCT_1.def3 hp.1.2).mp hy_rng with ⟨iy, hiy, rfl⟩
    have hixN : ORDINAL1.isNatural ix := FINSEQ_1.seg_subset_NAT _ ix (FINSEQ_1.def3 hp ▸ hix)
    have hiyN : ORDINAL1.isNatural iy := FINSEQ_1.seg_subset_NAT _ iy (FINSEQ_1.def3 hp ▸ hiy)
    have ⟨h1ix, hixp⟩ := (FINSEQ_1.th1 hixN).mp (FINSEQ_1.def3 hp ▸ hix)
    have ⟨h1iy, hiyp⟩ := (FINSEQ_1.th1 hiyN).mp (FINSEQ_1.def3 hp ▸ hiy)
    have h1le : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len p) := le_trans_nat one_isNat hixN hlp h1ix hixp
    refine ⟨h1le, fun heq => hxy ?_⟩
    have hix1 : ix = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hixN) (nat_isExtReal one_isNat) (heq ▸ hixp) h1ix
    have hiy1 : iy = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hiyN) (nat_isExtReal one_isNat) (heq ▸ hiyp) h1iy
    rw [hix1, hiy1]
  · rintro ⟨_, x, y, hxy, hrng⟩
    unfold isTwoValued; rw [hrng]; exact card_upair_eq_two hxy

/-- `GRAPH_2:Lm4` — `<* 1, 2 *>` is `TwoValued`. -/
theorem lm4 : isTwoValued (FINSEQ_1.pairSeq (FUNCT_3.one : TarskiSet.{u}) (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)) :=
  (th19 (FINSEQ_1.pairSeq_isFinSequence _ _)).mpr ⟨lm3.{u}.1, _, _, lm3.{u}.2.1, lm3.{u}.2.2⟩

/-- `GRAPH_2:Lm5` — adjacent elements of `<* 1, 2 *>` differ. -/
theorem lm5 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1i : XXREAL_0.le FUNCT_3.one i)
    (hi1 : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one)
      (FINSEQ_1.len (FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)))) :
    FUNCT_1.apply (FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)) i ≠
      FUNCT_1.apply (FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)) (XCMPLX_0.add i FUNCT_3.one) := by
  have h44 := (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one))).mp rfl
  rw [h44.1, ← two_eq_num2] at hi1
  have hi_le1 := (XREAL_1.th6 (nat_isReal hi) (nat_isReal one_isNat) (nat_isReal one_isNat)).mpr hi1
  have hi_eq1 : i = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal one_isNat) hi_le1 h1i
  have h2 := h44.2.2; rw [← two_eq_num2] at h2; rw [hi_eq1, h44.2.1, h2]; exact lm3.{u}.2.1

/-- `GRAPH_2:Lm6` — `<* 1, 2 *>` is `Alternating`. -/
theorem lm6 : isAlternating (FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one)) :=
  fun _ hi h1i hi1 => lm5 hi h1i hi1

/-- Cluster registration (`GRAPH_2`): there exists a `TwoValued Alternating FinSequence`. -/
theorem exists_TwoValued_Alternating :
    ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequence f ∧ isTwoValued f ∧ isAlternating f :=
  ⟨FINSEQ_1.pairSeq FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one),
   FINSEQ_1.pairSeq_isFinSequence _ _, lm4, lm6⟩

private theorem alt_step {a x y i : TarskiSet.{u}}
    (ha : FINSEQ_1.isFinSequence a) (halt : isAlternating a)
    (hrng : RELAT_1.rng a = TARSKI.upair x y)
    (hi : ORDINAL1.isNatural i) (h1i : XXREAL_0.le FUNCT_3.one i)
    (hi1 : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len a)) :
    (FUNCT_1.apply a i = x → FUNCT_1.apply a (XCMPLX_0.add i FUNCT_3.one) = y) ∧
    (FUNCT_1.apply a i = y → FUNCT_1.apply a (XCMPLX_0.add i FUNCT_3.one) = x) := by
  have hdom : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom a := by
    rw [← FINSEQ_1.def3 ha]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr
      ⟨add_comm_nat one_isNat hi ▸ NAT_1.th11 one_isNat hi, hi1⟩
  have hmem : FUNCT_1.apply a (XCMPLX_0.add i FUNCT_3.one) ∈ TARSKI.upair x y :=
    hrng ▸ (FUNCT_1.def3 ha.1.2).mpr ⟨_, hdom, rfl⟩
  have hne := halt i hi h1i hi1
  rcases (TARSKI.def2 _ _ _).mp hmem with h | h
  · exact ⟨fun hix => (hne (hix.trans h.symm)).elim, fun _ => h⟩
  · exact ⟨fun _ => h, fun hiy => (hne (hiy.trans h.symm)).elim⟩

/-- `GRAPH_2:20` (`Th20`) — two `TwoValued Alternating` sequences with the same length,
    same range, and same first element are equal. -/
theorem th20 {a1 a2 : TarskiSet.{u}}
    (ha1 : FINSEQ_1.isFinSequence a1) (ha2 : FINSEQ_1.isFinSequence a2)
    (htv1 : isTwoValued a1) (halt1 : isAlternating a1) (halt2 : isAlternating a2)
    (hlen : FINSEQ_1.len a1 = FINSEQ_1.len a2) (hrng : RELAT_1.rng a1 = RELAT_1.rng a2)
    (h1 : FUNCT_1.apply a1 FUNCT_3.one = FUNCT_1.apply a2 FUNCT_3.one) :
    a1 = a2 := by
  obtain ⟨_, x, y, _, hr1⟩ := (th19 ha1).mp htv1
  have hr2 : RELAT_1.rng a2 = TARSKI.upair x y := hrng.symm.trans hr1
  have hind : ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i (FINSEQ_1.len a1) →
      FUNCT_1.apply a1 i = FUNCT_1.apply a2 i := by
    refine NAT_1.sch_Ind (fun i => XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i (FINSEQ_1.len a1) →
      FUNCT_1.apply a1 i = FUNCT_1.apply a2 i) ?_ ?_
    · intro h10 _; exfalso
      exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h10)
    · intro k hk ih _ hk1le
      by_cases hk0 : k = ∅
      · rw [hk0, zero_add_nat one_isNat]; exact h1
      · have h1k : XXREAL_0.le FUNCT_3.one k :=
          (add_one_le_iff_lt zero_isNat hk).mpr ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩ |> fun h => by
            rwa [zero_add_nat one_isNat] at h
        have hkle : XXREAL_0.le k (FINSEQ_1.len a1) :=
          le_trans_nat hk (NAT_1.add_isNatural hk one_isNat) (FINSEQ_1.len_isNatural ha1) (NAT_1.th11 hk one_isNat) hk1le
        have heq_k := ih h1k hkle
        have hkdom : k ∈ RELAT_1.dom a1 := by rw [← FINSEQ_1.def3 ha1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
        have hmem : FUNCT_1.apply a1 k ∈ TARSKI.upair x y := hr1 ▸ (FUNCT_1.def3 ha1.1.2).mpr ⟨k, hkdom, rfl⟩
        rcases (TARSKI.def2 _ _ _).mp hmem with hkx | hky
        · rw [(alt_step ha1 halt1 hr1 hk h1k hk1le).1 hkx,
              (alt_step ha2 halt2 hr2 hk h1k (hlen ▸ hk1le)).1 (heq_k.symm.trans hkx)]
        · rw [(alt_step ha1 halt1 hr1 hk h1k hk1le).2 hky,
              (alt_step ha2 halt2 hr2 hk h1k (hlen ▸ hk1le)).2 (heq_k.symm.trans hky)]
  refine FUNCT_1.th2 ha1.1 ha2.1 (by rw [← FINSEQ_1.def3 ha1, ← FINSEQ_1.def3 ha2, hlen]) fun i hi => ?_
  have hiSeg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len a1) := FINSEQ_1.def3 ha1 ▸ hi
  have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i hiSeg
  have ⟨h1i, hil⟩ := (FINSEQ_1.th1 hiN).mp hiSeg
  exact hind i hiN h1i hil

/-- `GRAPH_2:21` (`Th21`) — two distinct `TwoValued Alternating` sequences with the same
    length and range differ at every index `1 ≤ i ≤ len a1`. -/
theorem th21 {a1 a2 : TarskiSet.{u}}
    (ha1 : FINSEQ_1.isFinSequence a1) (ha2 : FINSEQ_1.isFinSequence a2)
    (htv1 : isTwoValued a1) (halt1 : isAlternating a1) (halt2 : isAlternating a2)
    (hne : a1 ≠ a2) (hlen : FINSEQ_1.len a1 = FINSEQ_1.len a2) (hrng : RELAT_1.rng a1 = RELAT_1.rng a2) :
    ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i (FINSEQ_1.len a1) →
      FUNCT_1.apply a1 i ≠ FUNCT_1.apply a2 i := by
  obtain ⟨_, x, y, hxy, hr1⟩ := (th19 ha1).mp htv1
  have hr2 : RELAT_1.rng a2 = TARSKI.upair x y := hrng.symm.trans hr1
  have h1ne : FUNCT_1.apply a1 FUNCT_3.one ≠ FUNCT_1.apply a2 FUNCT_3.one :=
    fun h1 => hne (th20 ha1 ha2 htv1 halt1 halt2 hlen hrng h1)
  refine NAT_1.sch_Ind (fun i => XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i (FINSEQ_1.len a1) →
    FUNCT_1.apply a1 i ≠ FUNCT_1.apply a2 i) ?_ ?_
  · intro h10 _; exfalso
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h10)
  · intro k hk ih _ hk1le
    by_cases hk0 : k = ∅
    · rw [hk0, zero_add_nat one_isNat]; exact h1ne
    · have h1k : XXREAL_0.le FUNCT_3.one k :=
        (add_one_le_iff_lt zero_isNat hk).mpr ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩ |> fun h => by
          rwa [zero_add_nat one_isNat] at h
      have hkle : XXREAL_0.le k (FINSEQ_1.len a1) :=
        le_trans_nat hk (NAT_1.add_isNatural hk one_isNat) (FINSEQ_1.len_isNatural ha1) (NAT_1.th11 hk one_isNat) hk1le
      have hne_k := ih h1k hkle
      have hkdom1 : k ∈ RELAT_1.dom a1 := by rw [← FINSEQ_1.def3 ha1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
      have hkdom2 : k ∈ RELAT_1.dom a2 := by rw [← FINSEQ_1.def3 ha2, ← hlen]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
      have hmem1 : FUNCT_1.apply a1 k ∈ TARSKI.upair x y := hr1 ▸ (FUNCT_1.def3 ha1.1.2).mpr ⟨k, hkdom1, rfl⟩
      have hmem2 : FUNCT_1.apply a2 k ∈ TARSKI.upair x y := hr2 ▸ (FUNCT_1.def3 ha2.1.2).mpr ⟨k, hkdom2, rfl⟩
      rcases (TARSKI.def2 _ _ _).mp hmem1 with h1x | h1y
      · have h2y : FUNCT_1.apply a2 k = y := ((TARSKI.def2 _ _ _).mp hmem2).resolve_left (fun h2x => hne_k (h1x.trans h2x.symm))
        rw [(alt_step ha1 halt1 hr1 hk h1k hk1le).1 h1x, (alt_step ha2 halt2 hr2 hk h1k (hlen ▸ hk1le)).2 h2y]
        exact hxy.symm
      · have h2x : FUNCT_1.apply a2 k = x := ((TARSKI.def2 _ _ _).mp hmem2).resolve_right (fun h2y => hne_k (h1y.trans h2y.symm))
        rw [(alt_step ha1 halt1 hr1 hk h1k hk1le).2 h1y, (alt_step ha2 halt2 hr2 hk h1k (hlen ▸ hk1le)).1 h2x]
        exact hxy

/-- `GRAPH_2:22` (`Th22`) — there are at most two `TwoValued Alternating` sequences with
    a given length and range. -/
theorem th22 {a1 a2 a : TarskiSet.{u}}
    (ha1 : FINSEQ_1.isFinSequence a1) (ha2 : FINSEQ_1.isFinSequence a2) (ha : FINSEQ_1.isFinSequence a)
    (htv1 : isTwoValued a1) (halt1 : isAlternating a1) (halt2 : isAlternating a2) (halt : isAlternating a)
    (hne : a1 ≠ a2) (hlen12 : FINSEQ_1.len a1 = FINSEQ_1.len a2) (hrng12 : RELAT_1.rng a1 = RELAT_1.rng a2)
    (hlen : FINSEQ_1.len a = FINSEQ_1.len a1) (hrng : RELAT_1.rng a = RELAT_1.rng a1) :
    a = a1 ∨ a = a2 := by
  obtain ⟨h1lt, x, y, _, hr1⟩ := (th19 ha1).mp htv1
  have h1dom1 : FUNCT_3.one ∈ RELAT_1.dom a1 := by
    rw [← FINSEQ_1.def3 ha1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1lt.1⟩
  have h1dom2 : FUNCT_3.one ∈ RELAT_1.dom a2 := by
    rw [← FINSEQ_1.def3 ha2, ← hlen12]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1lt.1⟩
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom a := by
    rw [← FINSEQ_1.def3 ha, hlen]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1lt.1⟩
  have hm1 : FUNCT_1.apply a1 FUNCT_3.one ∈ TARSKI.upair x y := hr1 ▸ (FUNCT_1.def3 ha1.1.2).mpr ⟨_, h1dom1, rfl⟩
  have hm2 : FUNCT_1.apply a2 FUNCT_3.one ∈ TARSKI.upair x y := hr1 ▸ hrng12 ▸ (FUNCT_1.def3 ha2.1.2).mpr ⟨_, h1dom2, rfl⟩
  have hm : FUNCT_1.apply a FUNCT_3.one ∈ TARSKI.upair x y := hr1 ▸ hrng ▸ (FUNCT_1.def3 ha.1.2).mpr ⟨_, h1dom, rfl⟩
  have h1ne : FUNCT_1.apply a1 FUNCT_3.one ≠ FUNCT_1.apply a2 FUNCT_3.one :=
    fun h => hne (th20 ha1 ha2 htv1 halt1 halt2 hlen12 hrng12 h)
  have htva : isTwoValued a := by unfold isTwoValued; rw [hrng]; exact htv1
  rcases (TARSKI.def2 _ _ _).mp hm1 with h1x | h1y
  · have h2y : FUNCT_1.apply a2 FUNCT_3.one = y := ((TARSKI.def2 _ _ _).mp hm2).resolve_left (fun h2x => h1ne (h1x.trans h2x.symm))
    rcases (TARSKI.def2 _ _ _).mp hm with hax | hay
    · exact Or.inl (th20 ha ha1 htva halt halt1 hlen hrng (hax.trans h1x.symm))
    · exact Or.inr (th20 ha ha2 htva halt halt2 (hlen.trans hlen12) (hrng.trans hrng12) (hay.trans h2y.symm))
  · have h2x : FUNCT_1.apply a2 FUNCT_3.one = x := ((TARSKI.def2 _ _ _).mp hm2).resolve_right (fun h2y => h1ne (h1y.trans h2y.symm))
    rcases (TARSKI.def2 _ _ _).mp hm with hax | hay
    · exact Or.inr (th20 ha ha2 htva halt halt2 (hlen.trans hlen12) (hrng.trans hrng12) (hax.trans h2x.symm))
    · exact Or.inl (th20 ha ha1 htva halt halt1 hlen hrng (hay.trans h1y.symm))

/-- `GRAPH_2:23` (`Th23`) — for `X ≠ Y` and `n > 1`, there exists a `TwoValued Alternating`
    sequence `a1` of length `n` with `rng a1 = {X, Y}` and `a1.1 = X`. -/
theorem th23 {X Y n : TarskiSet.{u}}
    (hXY : X ≠ Y) (hn : ORDINAL1.isNatural n) (h1n : XXREAL_0.lt FUNCT_3.one n) :
    ∃ a1, FINSEQ_1.isFinSequence a1 ∧ isTwoValued a1 ∧ isAlternating a1 ∧
      RELAT_1.rng a1 = TARSKI.upair X Y ∧ FINSEQ_1.len a1 = n ∧ FUNCT_1.apply a1 FUNCT_3.one = X := by
  -- Construct by induction on n ≥ 2!
  have hind : ∀ k, ORDINAL1.isNatural k → XXREAL_0.lt FUNCT_3.one k →
      ∃ a1, FINSEQ_1.isFinSequence a1 ∧ isTwoValued a1 ∧ isAlternating a1 ∧
        RELAT_1.rng a1 = TARSKI.upair X Y ∧ FINSEQ_1.len a1 = k ∧ FUNCT_1.apply a1 FUNCT_3.one = X := by
    refine NAT_1.sch_Ind (fun k => XXREAL_0.lt FUNCT_3.one k →
      ∃ a1, FINSEQ_1.isFinSequence a1 ∧ isTwoValued a1 ∧ isAlternating a1 ∧
        RELAT_1.rng a1 = TARSKI.upair X Y ∧ FINSEQ_1.len a1 = k ∧ FUNCT_1.apply a1 FUNCT_3.one = X) ?_ ?_
    · intro h0; exfalso
      exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h0.1)
    · intro k hk ih hk1gt
      by_cases hk1 : k = FUNCT_3.one
      · subst hk1
        let a1 := FINSEQ_1.pairSeq X Y
        have ha1 := FINSEQ_1.pairSeq_isFinSequence X Y
        have h44 := (FINSEQ_1.th44 ha1).mp rfl
        have hrng : RELAT_1.rng a1 = TARSKI.upair X Y := by
          unfold a1 FINSEQ_1.pairSeq
          rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence X) (FINSEQ_1.singletonSeq_isFinSequence Y),
              ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence X)).mp rfl).2,
              ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence Y)).mp rfl).2]
          exact eq_of_mem fun z => by rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]
        have halt : isAlternating a1 := fun i hi h1i hi1 => by
          rw [h44.1, ← two_eq_num2] at hi1
          have hi_eq1 : i = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal one_isNat)
            ((XREAL_1.th6 (nat_isReal hi) (nat_isReal one_isNat) (nat_isReal one_isNat)).mpr hi1) h1i
          rw [hi_eq1, h44.2.1, two_eq_num2, h44.2.2]; exact hXY
        exact ⟨a1, ha1, (th19 ha1).mpr ⟨h44.1.symm ▸ two_eq_num2.symm ▸ hk1gt, X, Y, hXY, hrng⟩,
               halt, hrng, h44.1.trans two_eq_num2.symm, h44.2.1⟩
      · have h1le_k : XXREAL_0.le FUNCT_3.one k := by
          have h2le := (add_one_le_iff_lt one_isNat (NAT_1.add_isNatural hk one_isNat)).mpr hk1gt
          exact (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hk) (nat_isReal one_isNat)).mpr h2le
        obtain ⟨a, ha, _, halt, hrng, hlen, ha1⟩ := ih ⟨h1le_k, fun h => hk1 h.symm⟩
        let next := if FUNCT_1.apply a k = X then Y else X
        let b := FINSEQ_1.concat a (FINSEQ_1.singletonSeq next)
        have hb := FINSEQ_1.concat_isFinSequence ha (FINSEQ_1.singletonSeq_isFinSequence next)
        have hlen_b : FINSEQ_1.len b = XCMPLX_0.add k FUNCT_3.one := by
          unfold b; rw [FINSEQ_1.th22 ha (FINSEQ_1.singletonSeq_isFinSequence next), hlen,
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence next)).mp rfl).1]
        have hrng_b : RELAT_1.rng b = TARSKI.upair X Y := by
          unfold b; rw [FINSEQ_1.th31 ha (FINSEQ_1.singletonSeq_isFinSequence next), hrng,
            ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence next)).mp rfl).2]
          apply eq_of_mem; intro z; rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def2]
          refine ⟨fun h => h.elim id fun hzn => ?_, Or.inl⟩
          rw [hzn]; dsimp only [next]; split
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hb1 : FUNCT_1.apply b FUNCT_3.one = X := by
          have h1dom : FUNCT_3.one ∈ RELAT_1.dom a := by
            rw [← FINSEQ_1.def3 ha, hlen]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1le_k⟩
          unfold b; rw [(FINSEQ_1.def7 ha (FINSEQ_1.singletonSeq_isFinSequence next)).2.1 _ h1dom, ha1]
        have halt_b : isAlternating b := fun i hi h1i hi1 => by
          rw [hlen_b] at hi1
          have hi_le_k := (XREAL_1.th6 (nat_isReal hi) (nat_isReal hk) (nat_isReal one_isNat)).mpr hi1
          have hidom : i ∈ RELAT_1.dom a := by
            rw [← FINSEQ_1.def3 ha, hlen]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le_k⟩
          unfold b; rw [(FINSEQ_1.def7 ha (FINSEQ_1.singletonSeq_isFinSequence next)).2.1 _ hidom]
          by_cases hik : i = k
          · subst hik
            have h1dom_s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq next) := by
              rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence next),
                  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence next)).mp rfl).1]
              exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), XXREAL_0.le_refl (nat_isExtReal one_isNat)⟩
            rw [← hlen, (FINSEQ_1.def7 ha (FINSEQ_1.singletonSeq_isFinSequence next)).2.2 _ h1dom_s,
                ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence next)).mp rfl).2, hlen]
            dsimp only [next]; split
            · rename_i hX; rw [hX]; exact hXY
            · rename_i hX; exact hX
          · have hi1_le_k : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) k := (add_one_le_iff_lt hi hk).mpr ⟨hi_le_k, hik⟩
            have hi1dom : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom a := by
              rw [← FINSEQ_1.def3 ha, hlen]
              exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr
                ⟨add_comm_nat one_isNat hi ▸ NAT_1.th11 one_isNat hi, hi1_le_k⟩
            rw [(FINSEQ_1.def7 ha (FINSEQ_1.singletonSeq_isFinSequence next)).2.1 _ hi1dom]
            exact halt i hi h1i (hlen.symm ▸ hi1_le_k)
        exact ⟨b, hb, (th19 hb).mpr ⟨hlen_b.symm ▸ hk1gt, X, Y, hXY, hrng_b⟩, halt_b, hrng_b, hlen_b, hb1⟩
  exact hind n hn h1n

/-! ## Section 5: Finite Subsequences of Finite Sequences (`Th24`–`Th28`) -/

/-- Cluster registration (`GRAPH_2`): every subset of a finite sequence is `FinSubsequence-like`. -/
theorem subset_isFinSubsequence {fs fss : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequence fs) (hsub : fss ⊆ fs) :
    FINSEQ_1.isFinSubsequence fss := by
  have hfn : FUNCT_1.isFunction fss :=
    ⟨fun z hz => hfs.1.1 z (hsub z hz),
     fun x y1 y2 h1 h2 => hfs.1.2 x y1 y2 (hsub _ h1) (hsub _ h2)⟩
  refine ⟨hfn, FINSEQ_1.len fs, FINSEQ_1.len_isNatural hfs, ?_⟩
  rw [FINSEQ_1.def3 hfs]; exact (RELAT_1.th11 hsub).1

/-- `GRAPH_2:24` (`Th24`) — for a finite subsequence `f` and finite sequences `g, h` with
    `rng g ⊆ dom f` and `rng h ⊆ dom f`, `f * (g ^ h) = (f * g) ^ (f * h)`. -/
theorem th24 {f g h : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSubsequence f)
    (hg : FINSEQ_1.isFinSequence g) (hh : FINSEQ_1.isFinSequence h)
    (hrg : RELAT_1.rng g ⊆ RELAT_1.dom f) (hrh : RELAT_1.rng h ⊆ RELAT_1.dom f) :
    RELAT_1.comp (FINSEQ_1.concat g h) f =
      FINSEQ_1.concat (RELAT_1.comp g f) (RELAT_1.comp h f) := by
  have hfg_fn := FUNCT_1.comp_isFunction hg.1 hf.1
  have hfh_fn := FUNCT_1.comp_isFunction hh.1 hf.1
  have hgh := FINSEQ_1.concat_isFinSequence hg hh
  have hfgh_fn := FUNCT_1.comp_isFunction hgh.1 hf.1
  have hdom_fg : RELAT_1.dom (RELAT_1.comp g f) = RELAT_1.dom g := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hg.1.2]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hrg _ ((FUNCT_1.def3 hg.1.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  have hdom_fh : RELAT_1.dom (RELAT_1.comp h f) = RELAT_1.dom h := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hh.1.2]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hrh _ ((FUNCT_1.def3 hh.1.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  have hdom_fgh : RELAT_1.dom (RELAT_1.comp (FINSEQ_1.concat g h) f) = RELAT_1.dom (FINSEQ_1.concat g h) := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hgh.1.2]
    refine ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
    have hm : FUNCT_1.apply (FINSEQ_1.concat g h) x ∈ RELAT_1.rng (FINSEQ_1.concat g h) :=
      (FUNCT_1.def3 hgh.1.2).mpr ⟨x, hx, rfl⟩
    rw [FINSEQ_1.th31 hg hh] at hm
    exact XBOOLE_1.th8 hrg hrh _ hm
  have hfg_fs : FINSEQ_1.isFinSequence (RELAT_1.comp g f) :=
    ⟨hfg_fn, FINSEQ_1.len g, FINSEQ_1.len_isNatural hg, hdom_fg.trans (FINSEQ_1.def3 hg).symm⟩
  have hfh_fs : FINSEQ_1.isFinSequence (RELAT_1.comp h f) :=
    ⟨hfh_fn, FINSEQ_1.len h, FINSEQ_1.len_isNatural hh, hdom_fh.trans (FINSEQ_1.def3 hh).symm⟩
  have hlen_fg : FINSEQ_1.len (RELAT_1.comp g f) = FINSEQ_1.len g :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfg_fs) (FINSEQ_1.len_isNatural hg)
      ((FINSEQ_1.def3 hfg_fs).trans (hdom_fg.trans (FINSEQ_1.def3 hg).symm))
  have hlen_fh : FINSEQ_1.len (RELAT_1.comp h f) = FINSEQ_1.len h :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfh_fs) (FINSEQ_1.len_isNatural hh)
      ((FINSEQ_1.def3 hfh_fs).trans (hdom_fh.trans (FINSEQ_1.def3 hh).symm))
  have hcat := FINSEQ_1.concat_isFinSequence hfg_fs hfh_fs
  have hdom_eq : RELAT_1.dom (RELAT_1.comp (FINSEQ_1.concat g h) f) =
      RELAT_1.dom (FINSEQ_1.concat (RELAT_1.comp g f) (RELAT_1.comp h f)) := by
    rw [hdom_fgh, ← FINSEQ_1.def3 hgh, ← FINSEQ_1.def3 hcat, FINSEQ_1.th22 hg hh,
        FINSEQ_1.th22 hfg_fs hfh_fs, hlen_fg, hlen_fh]
  refine FUNCT_1.th2 hfgh_fn hcat.1 hdom_eq fun k hk => ?_
  have hk_gh : k ∈ RELAT_1.dom (FINSEQ_1.concat g h) := hdom_fgh ▸ hk
  rw [FUNCT_1.th12 hgh.1.2 hf.1.2 hk]
  rcases FINSEQ_1.th25 hg hh (FINSEQ_1.seg_subset_NAT _ k (FINSEQ_1.def3 hgh ▸ hk_gh)) hk_gh with hkg | ⟨j, hj, hjh, rfl⟩
  · have hk_fg : k ∈ RELAT_1.dom (RELAT_1.comp g f) := hdom_fg.symm ▸ hkg
    rw [(FINSEQ_1.def7 hg hh).2.1 _ hkg, (FINSEQ_1.def7 hfg_fs hfh_fs).2.1 _ hk_fg,
        FUNCT_1.th12 hg.1.2 hf.1.2 hk_fg]
  · have hj_fh : j ∈ RELAT_1.dom (RELAT_1.comp h f) := hdom_fh.symm ▸ hjh
    rw [(FINSEQ_1.def7 hg hh).2.2 _ hjh, ← hlen_fg, (FINSEQ_1.def7 hfg_fs hfh_fs).2.2 _ hj_fh,
        FUNCT_1.th12 hh.1.2 hf.1.2 hj_fh]

/-- `GRAPH_2:25` (`Th25`) — for `fss ⊆ fs`, `dom fss ⊆ dom fs ∧ rng fss ⊆ rng fs`. -/
theorem th25 {fs fss : TarskiSet.{u}} (hsub : fss ⊆ fs) :
    RELAT_1.dom fss ⊆ RELAT_1.dom fs ∧ RELAT_1.rng fss ⊆ RELAT_1.rng fs :=
  RELAT_1.th11 hsub

/-- `GRAPH_2:26` (`Th26`) — `fs ⊆ fs`. -/
theorem th26 (fs : TarskiSet.{u}) : fs ⊆ fs := fun _ h => h

/-- `GRAPH_2:27` (`Th27`) — for `fss ⊆ fs`, `fss | Y ⊆ fs`. -/
theorem th27 {fs fss Y : TarskiSet.{u}} (hsub : fss ⊆ fs) :
    RELAT_1.restrict fss Y ⊆ fs :=
  XBOOLE_1.th1 (RELAT_1.th59) hsub

/-- `GRAPH_2:28` (`Th28`) — composition of `Seq` on nested finite subsequences:
    if `Seq fss = fs1`, `fss1 ⊆ fs1`, `Seq fss1 = fs2`, and
    `fss2 = fss | rng ((Sgm dom fss) | dom fss1)`, then `Seq fss2 = fs2`. -/
theorem th28 {fs fs1 fs2 fss fss1 fss2 : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequence fs)
    (hfss : fss ⊆ fs)
    (hseq1 : FINSEQ_1.Seq fss = fs1)
    (hfss1 : fss1 ⊆ fs1)
    (hseq2 : FINSEQ_1.Seq fss1 = fs2)
    (hfss2 : fss2 = RELAT_1.restrict fss (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)))) :
    FINSEQ_1.Seq fss2 = fs2 := by
  have hfss_sub := subset_isFinSubsequence hfs hfss
  have hdom_sub : RELAT_1.dom fss ⊆ FINSEQ_1.Seg (FINSEQ_1.len fs) :=
    FINSEQ_1.def3 hfs ▸ (RELAT_1.th11 hfss).1
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len fs, FINSEQ_1.len_isNatural hfs, hdom_sub⟩
  have hdom_fs1 : RELAT_1.dom fs1 = RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss)) := by
    rw [← hseq1]; unfold FINSEQ_1.Seq
    apply eq_of_mem; intro z; rw [FUNCT_1.th11 hS.1.1.1.2]
    refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
    have hm := (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨z, hz, rfl⟩
    rwa [hS.2.1] at hm
  have hdom1_sub : RELAT_1.dom fss1 ⊆ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss)) :=
    hdom_fs1 ▸ (RELAT_1.th11 hfss1).1
  have hdom_fss2 : RELAT_1.dom fss2 = RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)) := by
    rw [hfss2, RELAT_1.th61, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 (XBOOLE_1.th1 RELAT_1.th70 (hS.2.1.symm ▸ (fun _ h => h)))
  have h3 := th3 (FINSEQ_1.len_isNatural hfs) hdom_sub hdom1_sub
  rw [← hseq2]; unfold FINSEQ_1.Seq
  rw [hdom_fss2, ← h3, hfss2]
  have hS1 := FINSEQ_1.def13 ⟨FINSEQ_1.len (FINSEQ_1.Sgm (RELAT_1.dom fss)),
    FINSEQ_1.len_isNatural hS.1.1, FINSEQ_1.def3 hS.1.1 ▸ hdom1_sub⟩
  have hfs1_fn : FUNCT_1.isFunction fs1 := hseq1 ▸ FUNCT_1.comp_isFunction hS.1.1.1 hfss_sub.1
  have hfs1_fs : FINSEQ_1.isFinSequence fs1 :=
    ⟨hfs1_fn, FINSEQ_1.len (FINSEQ_1.Sgm (RELAT_1.dom fss)), FINSEQ_1.len_isNatural hS.1.1,
     hdom_fs1.trans (FINSEQ_1.def3 hS.1.1).symm⟩
  have hfss1_sub := subset_isFinSubsequence hfs1_fs hfss1
  have hres_fn := FUNCT_1.restrict_isFunction hfss_sub.1 (X := RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)))
  have hLfn := FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hS1.1.1.1 hS.1.1.1) hres_fn
  have hRfn := FUNCT_1.comp_isFunction hS1.1.1.1 hfss1_sub.1
  have hdomL : RELAT_1.dom (RELAT_1.comp (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss1)) (FINSEQ_1.Sgm (RELAT_1.dom fss)))
      (RELAT_1.restrict fss (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1))))) =
      RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss1)) := by
    apply eq_of_mem; intro z
    rw [FUNCT_1.th11 (FUNCT_1.comp_isFunction hS1.1.1.1 hS.1.1.1).2, FUNCT_1.th11 hS1.1.1.1.2]
    refine ⟨fun h => h.1.1, fun hz => ?_⟩
    have hz1 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈ RELAT_1.dom fss1 := by
      have hm := (FUNCT_1.def3 hS1.1.1.1.2).mpr ⟨z, hz, rfl⟩; rwa [hS1.2.1] at hm
    have hz2 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss)) :=
      hdom1_sub _ hz1
    have hcomp_val : FUNCT_1.apply (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss1)) (FINSEQ_1.Sgm (RELAT_1.dom fss))) z =
        FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss)) (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z) :=
      FUNCT_1.th12 hS1.1.1.1.2 hS.1.1.1.2 ((FUNCT_1.th11 hS1.1.1.1.2).mpr ⟨hz, hz2⟩)
    refine ⟨⟨hz, hz2⟩, ?_⟩
    rw [← hfss2, hdom_fss2, hcomp_val]
    have hSXres := FUNCT_1.restrict_isFunction hS.1.1.1 (X := RELAT_1.dom fss1)
    have hdom_r : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈
        RELAT_1.dom (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hz2, hz1⟩
    exact (FUNCT_1.def3 hSXres.2).mpr ⟨_, hdom_r, (FUNCT_1.th47 hS.1.1.1.2 hdom_r).symm⟩
  have hdomR : RELAT_1.dom (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss1)) fss1) =
      RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss1)) := by
    apply eq_of_mem; intro z; rw [FUNCT_1.th11 hS1.1.1.1.2]
    refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
    have hm := (FUNCT_1.def3 hS1.1.1.1.2).mpr ⟨z, hz, rfl⟩; rwa [hS1.2.1] at hm
  refine FUNCT_1.th2 hLfn hRfn (hdomL.trans hdomR.symm) fun z hz => ?_
  have hzS1 : z ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss1)) := hdomL ▸ hz
  have hzR : z ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss1)) fss1) := hdomR.symm ▸ hzS1
  have hz1 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈ RELAT_1.dom fss1 := by
    have hm := (FUNCT_1.def3 hS1.1.1.1.2).mpr ⟨z, hzS1, rfl⟩; rwa [hS1.2.1] at hm
  have hz2 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom fss)) :=
    hdom1_sub _ hz1
  have hzComp : z ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss1)) (FINSEQ_1.Sgm (RELAT_1.dom fss))) :=
    (FUNCT_1.th11 hS1.1.1.1.2).mpr ⟨hzS1, hz2⟩
  rw [FUNCT_1.th12 (FUNCT_1.comp_isFunction hS1.1.1.1 hS.1.1.1).2 hres_fn.2 hz,
      FUNCT_1.th12 hS1.1.1.1.2 hS.1.1.1.2 hzComp,
      FUNCT_1.th12 hS1.1.1.1.2 hfss1_sub.1.2 hzR]
  have hmem_res : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss)) (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z) ∈
      RELAT_1.dom (RELAT_1.restrict fss (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)))) := by
    rw [← hfss2, hdom_fss2]
    have hSXres := FUNCT_1.restrict_isFunction hS.1.1.1 (X := RELAT_1.dom fss1)
    have hdom_r : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈
        RELAT_1.dom (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fss)) (RELAT_1.dom fss1)) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hz2, hz1⟩
    exact (FUNCT_1.def3 hSXres.2).mpr ⟨_, hdom_r, (FUNCT_1.th47 hS.1.1.1.2 hdom_r).symm⟩
  rw [FUNCT_1.th47 hfss_sub.1.2 hmem_res]
  -- fss1.u = fs1.u = fss.((Sgm dom fss).u) since fss1 ⊆ fs1 and u ∈ dom fss1
  have hpair : TARSKI.pair (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z)
      (FUNCT_1.apply fss1 (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z)) ∈ fs1 :=
    hfss1 _ ((FUNCT_1.def2 (f := fss1) (x := FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z)).1 hz1)
  have hfs1_eq : FUNCT_1.apply fs1 (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z) =
      FUNCT_1.apply fss1 (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z) :=
    ((FUNCT_1.th1 hfs1_fn.2).mp hpair).2.symm
  rw [← hfs1_eq, ← hseq1]; unfold FINSEQ_1.Seq
  have hu_dom : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom fss1)) z ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom fss)) fss) := by
    rw [FUNCT_1.th11 hS.1.1.1.2]
    refine ⟨hz2, ?_⟩
    have hm := (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨_, hz2, rfl⟩; rwa [hS.2.1] at hm
  rw [FUNCT_1.th12 hS.1.1.1.2 hfss_sub.1.2 hu_dom]


/-! ## Section 6: Vertex Sequences Induced by Chains (`Def5`–`Def8`, `Lm7`, `Th29`–`Th44`) -/

private theorem graph_ne {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    G.carrier ≠ (∅ : TarskiSet.{u}) := hG

private theorem vertex_mem_carrier {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {v : TarskiSet.{u}} : GRAPH_1.isVertex v G ↔ v ∈ G.carrier := by
  unfold GRAPH_1.isVertex STRUCT_0.isElement SUBSET_1.isElement
  constructor
  · intro hv; exact hv.elim (fun h => (hG (XBOOLE_0.empty_eq ((XBOOLE_0.def1 _).mp h.1))).elim) (fun h => h.2)
  · intro hv; exact Or.inr ⟨fun he => hG (XBOOLE_0.empty_eq ((XBOOLE_0.def1 _).mp he)), hv⟩

private theorem source_mem {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {e : TarskiSet.{u}} (he : e ∈ G.carrier') :
    FUNCT_1.apply G.Source e ∈ G.carrier :=
  FUNCT_2.th5 G.source_fun (graph_ne hG) he

private theorem target_mem {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {e : TarskiSet.{u}} (he : e ∈ G.carrier') :
    FUNCT_1.apply G.Target e ∈ G.carrier :=
  FUNCT_2.th5 G.target_fun (graph_ne hG) he

/-- `GRAPH_2:29` (`Th29`) — `e joins v1, v2 → e joins v2, v1`. -/
theorem th29 {G : GRAPH_1.MultiGraphStruct.{u}} {e v1 v2 : TarskiSet.{u}}
    (h : GRAPH_1.joins G e v1 v2) : GRAPH_1.joins G e v2 v1 :=
  h.elim Or.inr Or.inl

/-- `GRAPH_2:30` (`Th30`) — `e joins v1, v2 ∧ e joins v3, v4 → (v1 = v3 ∧ v2 = v4) ∨ (v1 = v4 ∧ v2 = v3)`. -/
theorem th30 {G : GRAPH_1.MultiGraphStruct.{u}} {e v1 v2 v3 v4 : TarskiSet.{u}}
    (h1 : GRAPH_1.joins G e v1 v2) (h2 : GRAPH_1.joins G e v3 v4) :
    (v1 = v3 ∧ v2 = v4) ∨ (v1 = v4 ∧ v2 = v3) := by
  rcases h1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases h2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
  · exact Or.inl ⟨hs1.symm.trans hs2, ht1.symm.trans ht2⟩
  · exact Or.inr ⟨hs1.symm.trans hs2, ht1.symm.trans ht2⟩
  · exact Or.inr ⟨ht1.symm.trans ht2, hs1.symm.trans hs2⟩
  · exact Or.inl ⟨ht1.symm.trans ht2, hs1.symm.trans hs2⟩

/-- `GRAPH_2:def 5` (`Def5`) — `G-VSet X = { v ∈ G.carrier | ∃ e ∈ G.carrier', e ∈ X ∧ (v = Source.e ∨ v = Target.e) }`. -/
noncomputable def VSet (G : GRAPH_1.MultiGraphStruct.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep G.carrier (fun v => ∃ e, e ∈ G.carrier' ∧ e ∈ X ∧
    (v = FUNCT_1.apply G.Source e ∨ v = FUNCT_1.apply G.Target e))

/-- `GRAPH_2:def 6` (`Def6`) — `vs is_vertex_seq_of c` in `G`. -/
def isVertexSeqOf (G : GRAPH_1.MultiGraphStruct.{u}) (vs c : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf G.carrier vs ∧
  FINSEQ_1.len vs = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one ∧
  ∀ n, ORDINAL1.isNatural n → XXREAL_0.le FUNCT_3.one n → XXREAL_0.le n (FINSEQ_1.len c) →
    GRAPH_1.joins G (FUNCT_1.apply c n) (FUNCT_1.apply vs n) (FUNCT_1.apply vs (XCMPLX_0.add n FUNCT_3.one))

/-- `GRAPH_2:31` (`Th31`) — for a non-empty chain `c` and `vs is_vertex_seq_of c`,
    `G-VSet (rng c) = rng vs`. -/
theorem th31 {G : GRAPH_1.MultiGraphStruct.{u}} (_hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hc0 : c ≠ ∅) (hvs : isVertexSeqOf G vs c) :
    VSet G (RELAT_1.rng c) = RELAT_1.rng vs := by
  have hlc := FINSEQ_1.len_isNatural hc.1
  have h1lc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c) := (FINSEQ_1.th20 hc.1).mp hc0
  apply eq_of_mem; intro v; constructor
  · intro hv
    rcases (AXIOMS.sep_iff _ _ _).mp hv with ⟨_, e, _, heRng, hev⟩
    rcases (FUNCT_1.def3 hc.1.1.2).mp heRng with ⟨n, hn, rfl⟩
    have hnSeg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ hn
    have hnN : ORDINAL1.isNatural n := FINSEQ_1.seg_subset_NAT _ n hnSeg
    have ⟨h1n, hnc⟩ := (FINSEQ_1.th1 hnN).mp hnSeg
    have hj := hvs.2.2 n hnN h1n hnc
    have hndom : n ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
      exact (FINSEQ_1.th1 hnN).mpr ⟨h1n, le_trans_nat hnN hlc (NAT_1.add_isNatural hlc one_isNat) hnc (NAT_1.th11 hlc one_isNat)⟩
    have hn1dom : XCMPLX_0.add n FUNCT_3.one ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hnN one_isNat)).mpr
        ⟨add_comm_nat one_isNat hnN ▸ NAT_1.th11 one_isNat hnN,
         (XREAL_1.th6 (nat_isReal hnN) (nat_isReal hlc) (nat_isReal one_isNat)).mp hnc⟩
    rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hev with rfl | rfl
    · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨n, hndom, hs⟩
    · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨_, hn1dom, ht⟩
    · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨_, hn1dom, hs⟩
    · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨n, hndom, ht⟩
  · intro hv
    have hvC : v ∈ G.carrier := hvs.1.2 v hv
    rcases (FUNCT_1.def3 hvs.1.1.1.2).mp hv with ⟨n, hn, rfl⟩
    have hnSeg : n ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) :=
      hvs.2.1 ▸ (FINSEQ_1.def3 hvs.1.1 ▸ hn)
    have hnN : ORDINAL1.isNatural n := FINSEQ_1.seg_subset_NAT _ n hnSeg
    have ⟨h1n, hnc1⟩ := (FINSEQ_1.th1 hnN).mp hnSeg
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hvC, ?_⟩
    by_cases hnc : XXREAL_0.le n (FINSEQ_1.len c)
    · have hn_cseg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := (FINSEQ_1.th1 hnN).mpr ⟨h1n, hnc⟩
      have hn_cdom : n ∈ RELAT_1.dom c := (FINSEQ_1.def3 hc.1).symm ▸ hn_cseg
      refine ⟨FUNCT_1.apply c n, hc.2.1 n hn_cseg, (FUNCT_1.def3 hc.1.1.2).mpr ⟨n, hn_cdom, rfl⟩, ?_⟩
      rcases hvs.2.2 n hnN h1n hnc with ⟨hs, _⟩ | ⟨_, ht⟩
      · exact Or.inl hs.symm
      · exact Or.inr ht.symm
    · have hn_eq : n = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one := by
        have hgt : XXREAL_0.lt (FINSEQ_1.len c) n :=
          ⟨(XXREAL_0.le_connected (nat_isExtReal hnN) (nat_isExtReal hlc)).resolve_left hnc,
           fun h => hnc (h ▸ XXREAL_0.le_refl (nat_isExtReal hlc))⟩
        exact XXREAL_0.th1 (nat_isExtReal hnN) (nat_isExtReal (NAT_1.add_isNatural hlc one_isNat))
          hnc1 ((add_one_le_iff_lt hlc hnN).mpr hgt)
      have hlc_cseg : FINSEQ_1.len c ∈ FINSEQ_1.Seg (FINSEQ_1.len c) :=
        (FINSEQ_1.th1 hlc).mpr ⟨h1lc, XXREAL_0.le_refl (nat_isExtReal hlc)⟩
      have hlc_cdom : FINSEQ_1.len c ∈ RELAT_1.dom c := (FINSEQ_1.def3 hc.1).symm ▸ hlc_cseg
      refine ⟨FUNCT_1.apply c (FINSEQ_1.len c), hc.2.1 _ hlc_cseg,
              (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, hlc_cdom, rfl⟩, ?_⟩
      rw [hn_eq]
      rcases hvs.2.2 (FINSEQ_1.len c) hlc h1lc (XXREAL_0.le_refl (nat_isExtReal hlc)) with ⟨_, ht⟩ | ⟨hs, _⟩
      · exact Or.inr ht.symm
      · exact Or.inl hs.symm

/-- `GRAPH_2:32` (`Th32`) — `<* v *>` is a vertex sequence of `∅`. -/
theorem th32 {G : GRAPH_1.MultiGraphStruct.{u}} {v : TarskiSet.{u}} (hv : v ∈ G.carrier) :
    isVertexSeqOf G (FINSEQ_1.singletonSeq v) ∅ := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence v
  have h40 := (FINSEQ_1.th40 hs).mp rfl
  refine ⟨⟨hs, fun z hz => ?_⟩, ?_, fun n hn h1n hn0 => ?_⟩
  · rw [((FINSEQ_1.th38 hs).mp rfl).2, TARSKI.def1] at hz; exact hz ▸ hv
  · rw [h40.1, len_empty_eq, zero_add_nat one_isNat]
  · exfalso; rw [len_empty_eq] at hn0
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat)
      zero_lt_one.1 (le_trans_nat one_isNat hn zero_isNat h1n hn0))

/-- `GRAPH_2:33` (`Th33`) — every chain `c` of `G` has a vertex sequence `vs`. -/
theorem th33 {G : GRAPH_1.MultiGraphStruct.{u}} {c : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) :
    ∃ vs, isVertexSeqOf G vs c := by
  obtain ⟨p, hp, hplen, hpmem, hpjoin⟩ := hc.2.2
  refine ⟨p, ⟨hp, fun z hz => ?_⟩, hplen, fun n hn h1n hnc => ?_⟩
  · rcases (FUNCT_1.def3 hp.1.2).mp hz with ⟨k, hk, rfl⟩
    exact hpmem k (FINSEQ_1.def3 hp ▸ hk)
  · obtain ⟨x', y', _, _, hx', hy', hj⟩ := hpjoin n ((FINSEQ_1.th1 hn).mpr ⟨h1n, hnc⟩)
    rwa [hx', hy'] at hj

/-- `GRAPH_2:34` (`Th34`) — for a non-empty chain `c`, two distinct vertex sequences `vs1 ≠ vs2`
    differ at index `1` and are the only vertex sequences of `c`. -/
theorem th34 {G : GRAPH_1.MultiGraphStruct.{u}} {c vs1 vs2 : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hc0 : c ≠ ∅)
    (h1 : isVertexSeqOf G vs1 c) (h2 : isVertexSeqOf G vs2 c) (hne : vs1 ≠ vs2) :
    FUNCT_1.apply vs1 FUNCT_3.one ≠ FUNCT_1.apply vs2 FUNCT_3.one ∧
      ∀ vs, isVertexSeqOf G vs c → vs = vs1 ∨ vs = vs2 := by
  have hlc := FINSEQ_1.len_isNatural hc.1
  have h1lc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c) := (FINSEQ_1.th20 hc.1).mp hc0
  have huniq_step : ∀ {u1 u2 : TarskiSet.{u}}, isVertexSeqOf G u1 c → isVertexSeqOf G u2 c →
      FUNCT_1.apply u1 FUNCT_3.one = FUNCT_1.apply u2 FUNCT_3.one → u1 = u2 := by
    intro u1 u2 hu1 hu2 heq1
    have hind : ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i →
        XXREAL_0.le i (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) →
        FUNCT_1.apply u1 i = FUNCT_1.apply u2 i := by
      refine NAT_1.sch_Ind (fun i => XXREAL_0.le FUNCT_3.one i →
        XXREAL_0.le i (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) →
        FUNCT_1.apply u1 i = FUNCT_1.apply u2 i) ?_ ?_
      · intro h10 _; exfalso
        exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h10)
      · intro k hk ih _ hk1le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_nat one_isNat]; exact heq1
        · have h1k : XXREAL_0.le FUNCT_3.one k :=
            (add_one_le_iff_lt zero_isNat hk).mpr ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩ |> fun h => by
              rwa [zero_add_nat one_isNat] at h
          have hkc : XXREAL_0.le k (FINSEQ_1.len c) :=
            (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlc) (nat_isReal one_isNat)).mpr hk1le
          have heqk := ih h1k (le_trans_nat hk hlc (NAT_1.add_isNatural hlc one_isNat) hkc (NAT_1.th11 hlc one_isNat))
          have hj1 := hu1.2.2 k hk h1k hkc
          have hj2 := hu2.2.2 k hk h1k hkc
          rcases th30 hj1 hj2 with ⟨_, hnext⟩ | ⟨hcross1, hcross2⟩
          · exact hnext
          · exact hcross2.trans (heqk.symm.trans hcross1)
    refine FUNCT_1.th2 hu1.1.1.1 hu2.1.1.1
      (by rw [← FINSEQ_1.def3 hu1.1.1, ← FINSEQ_1.def3 hu2.1.1, hu1.2.1, hu2.2.1]) fun i hi => ?_
    have hiSeg : i ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) :=
      hu1.2.1 ▸ (FINSEQ_1.def3 hu1.1.1 ▸ hi)
    have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i hiSeg
    have ⟨h1i, hil⟩ := (FINSEQ_1.th1 hiN).mp hiSeg
    exact hind i hiN h1i hil
  have h1ne : FUNCT_1.apply vs1 FUNCT_3.one ≠ FUNCT_1.apply vs2 FUNCT_3.one :=
    fun h => hne (huniq_step h1 h2 h)
  refine ⟨h1ne, fun vs hvs => ?_⟩
  have hj1 := h1.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lc
  have hj2 := h2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lc
  have hjv := hvs.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lc
  rcases th30 hjv hj1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl (huniq_step hvs h1 h)
  · rcases th30 hj1 hj2 with ⟨h12, _⟩ | ⟨_, h21⟩
    · exact (h1ne h12).elim
    · exact Or.inr (huniq_step hvs h2 (h.trans h21))

/-- `GRAPH_2:def 7` (`Def7`) — `c alternates_vertices_in G`. -/
def alternatesVerticesIn (G : GRAPH_1.MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c) ∧
  CARD_1.card (VSet G (RELAT_1.rng c)) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one ∧
  ∀ n, n ∈ RELAT_1.dom c → FUNCT_1.apply G.Source (FUNCT_1.apply c n) ≠ FUNCT_1.apply G.Target (FUNCT_1.apply c n)

/-- `GRAPH_2:35` (`Th35`) — if `c alternates_vertices_in G` and `vs is_vertex_seq_of c`,
    then `∀ k ∈ dom c, vs.k ≠ vs.(k+1)`. -/
theorem th35 {G : GRAPH_1.MultiGraphStruct.{u}} {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (halt : alternatesVerticesIn G c) (hvs : isVertexSeqOf G vs c) :
    ∀ k, k ∈ RELAT_1.dom c → FUNCT_1.apply vs k ≠ FUNCT_1.apply vs (XCMPLX_0.add k FUNCT_3.one) := by
  intro k hk heq
  have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ hk
  have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k hkSeg
  have ⟨h1k, hkc⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
  have hne := halt.2.2 k hk
  rcases hvs.2.2 k hkN h1k hkc with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact hne (hs.trans (heq.trans ht.symm))
  · exact hne (hs.trans (heq.symm.trans ht.symm))

/-- `GRAPH_2:36` (`Th36`) — if `c alternates_vertices_in G` and `vs is_vertex_seq_of c`,
    then `rng vs = {Source.(c.1), Target.(c.1)}`. -/
theorem th36 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (halt : alternatesVerticesIn G c) (hvs : isVertexSeqOf G vs c) :
    RELAT_1.rng vs = TARSKI.upair (FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one))
      (FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)) := by
  have hc0 : c ≠ ∅ := (FINSEQ_1.th20 hc.1).mpr halt.1
  have hV := th31 hG hc hc0 hvs
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom c := by
    rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), halt.1⟩
  have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ h1dom
  have hst_ne := halt.2.2 FUNCT_3.one h1dom
  have hsub : TARSKI.upair (FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one))
      (FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)) ⊆ VSet G (RELAT_1.rng c) := by
    intro v hv
    rcases (TARSKI.def2 _ _ _).mp hv with rfl | rfl
    · exact (AXIOMS.sep_iff _ _ _).mpr ⟨source_mem hG (hc.2.1 _ h1seg), FUNCT_1.apply c FUNCT_3.one,
        hc.2.1 _ h1seg, (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, h1dom, rfl⟩, Or.inl rfl⟩
    · exact (AXIOMS.sep_iff _ _ _).mpr ⟨target_mem hG (hc.2.1 _ h1seg), FUNCT_1.apply c FUNCT_3.one,
        hc.2.1 _ h1seg, (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, h1dom, rfl⟩, Or.inr rfl⟩
  have hcard : CARD_1.card (VSet G (RELAT_1.rng c)) = CARD_1.num2 := halt.2.1.trans two_eq_num2
  obtain ⟨x, y, hxy, hVeq⟩ := CARD_2.th60 hcard
  have hs_in : FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one) ∈ TARSKI.upair x y :=
    hVeq ▸ hsub _ ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
  have ht_in : FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one) ∈ TARSKI.upair x y :=
    hVeq ▸ hsub _ ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
  rw [← hV, hVeq]
  rcases (TARSKI.def2 _ _ _).mp hs_in with hsx | hsy <;> rcases (TARSKI.def2 _ _ _).mp ht_in with htx | hty
  · exact (hst_ne (hsx.trans htx.symm)).elim
  · rw [hsx, hty]
  · rw [hsy, htx]; exact eq_of_mem fun z => by rw [TARSKI.def2, TARSKI.def2]; exact Or.comm
  · exact (hst_ne (hsy.trans hty.symm)).elim

/-- `GRAPH_2:37` (`Th37`) — if `c alternates_vertices_in G` and `vs is_vertex_seq_of c`,
    then `vs` is a `TwoValued Alternating FinSequence`. -/
theorem th37 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (halt : alternatesVerticesIn G c) (hvs : isVertexSeqOf G vs c) :
    isTwoValued vs ∧ isAlternating vs := by
  have hc0 : c ≠ ∅ := (FINSEQ_1.th20 hc.1).mpr halt.1
  constructor
  · unfold isTwoValued; rw [← th31 hG hc hc0 hvs]; exact halt.2.1
  · intro i hi h1i hi1
    rw [hvs.2.1] at hi1
    have hic : XXREAL_0.le i (FINSEQ_1.len c) :=
      (XREAL_1.th6 (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hc.1)) (nat_isReal one_isNat)).mpr hi1
    have hidom : i ∈ RELAT_1.dom c := by rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hic⟩
    exact th35 hc halt hvs i hidom

/-- `GRAPH_2:38` (`Th38`) — if `c alternates_vertices_in G`, then `c` has exactly two
    distinct vertex sequences `vs1, vs2`. -/
theorem th38 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (halt : alternatesVerticesIn G c) :
    ∃ vs1 vs2, vs1 ≠ vs2 ∧ isVertexSeqOf G vs1 c ∧ isVertexSeqOf G vs2 c ∧
      ∀ vs, isVertexSeqOf G vs c → vs = vs1 ∨ vs = vs2 := by
  have hlc := FINSEQ_1.len_isNatural hc.1
  have hc0 : c ≠ ∅ := (FINSEQ_1.th20 hc.1).mpr halt.1
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom c := by
    rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), halt.1⟩
  let x := FUNCT_1.apply G.Source (FUNCT_1.apply c FUNCT_3.one)
  let y := FUNCT_1.apply G.Target (FUNCT_1.apply c FUNCT_3.one)
  have hxy : x ≠ y := halt.2.2 FUNCT_3.one h1dom
  have h1lt : XXREAL_0.lt FUNCT_3.one (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) :=
    (add_one_le_iff_lt one_isNat (NAT_1.add_isNatural hlc one_isNat)).mp
      ((XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hlc) (nat_isReal one_isNat)).mp halt.1)
  obtain ⟨vs1, hvs1_fs, _, hvs1_alt, hvs1_rng, hvs1_len, hvs1_1⟩ :=
    th23 hxy (NAT_1.add_isNatural hlc one_isNat) h1lt
  obtain ⟨vs2, hvs2_fs, _, hvs2_alt, hvs2_rng, hvs2_len, hvs2_1⟩ :=
    th23 hxy.symm (NAT_1.add_isNatural hlc one_isNat) h1lt
  have hxy_sub : TARSKI.upair x y ⊆ G.carrier := by
    have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ h1dom
    intro z hz; rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · exact source_mem hG (hc.2.1 _ h1seg)
    · exact target_mem hG (hc.2.1 _ h1seg)
  -- Helper: any alternating seq of length len c + 1 with rng {x, y} is a vertex seq of c
  have hmk : ∀ vs, FINSEQ_1.isFinSequence vs → isAlternating vs →
      RELAT_1.rng vs = TARSKI.upair x y → FINSEQ_1.len vs = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one →
      isVertexSeqOf G vs c := by
    intro vs hvs_fs hvs_alt hvs_rng hvs_len
    refine ⟨⟨hvs_fs, hvs_rng.symm ▸ hxy_sub⟩, hvs_len, fun n hn h1n hnc => ?_⟩
    have hn_dom_c : n ∈ RELAT_1.dom c := by rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th1 hn).mpr ⟨h1n, hnc⟩
    have hn_seg_c : n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ hn_dom_c
    obtain ⟨vs0, hvs0⟩ := th33 hc
    have hV0 := (th31 hG hc hc0 hvs0).trans (th36 hG hc halt hvs0)
    have hsn_in : FUNCT_1.apply G.Source (FUNCT_1.apply c n) ∈ TARSKI.upair x y := by
      rw [← hV0]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨source_mem hG (hc.2.1 _ hn_seg_c),
        FUNCT_1.apply c n, hc.2.1 _ hn_seg_c, (FUNCT_1.def3 hc.1.1.2).mpr ⟨n, hn_dom_c, rfl⟩, Or.inl rfl⟩
    have htn_in : FUNCT_1.apply G.Target (FUNCT_1.apply c n) ∈ TARSKI.upair x y := by
      rw [← hV0]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨target_mem hG (hc.2.1 _ hn_seg_c),
        FUNCT_1.apply c n, hc.2.1 _ hn_seg_c, (FUNCT_1.def3 hc.1.1.2).mpr ⟨n, hn_dom_c, rfl⟩, Or.inr rfl⟩
    have hst_n := halt.2.2 n hn_dom_c
    have hndom : n ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs_fs, hvs_len]
      exact (FINSEQ_1.th1 hn).mpr ⟨h1n, le_trans_nat hn hlc (NAT_1.add_isNatural hlc one_isNat) hnc (NAT_1.th11 hlc one_isNat)⟩
    have hn1dom : XCMPLX_0.add n FUNCT_3.one ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs_fs, hvs_len]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr
        ⟨add_comm_nat one_isNat hn ▸ NAT_1.th11 one_isNat hn,
         (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc) (nat_isReal one_isNat)).mp hnc⟩
    have hv1_in : FUNCT_1.apply vs n ∈ TARSKI.upair x y := hvs_rng ▸ (FUNCT_1.def3 hvs_fs.1.2).mpr ⟨n, hndom, rfl⟩
    have hv2_in : FUNCT_1.apply vs (XCMPLX_0.add n FUNCT_3.one) ∈ TARSKI.upair x y :=
      hvs_rng ▸ (FUNCT_1.def3 hvs_fs.1.2).mpr ⟨_, hn1dom, rfl⟩
    have hv12_ne := hvs_alt n hn h1n (hvs_len.symm ▸ (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc) (nat_isReal one_isNat)).mp hnc)
    rcases (TARSKI.def2 _ _ _).mp hsn_in with hsx | hsy <;>
    rcases (TARSKI.def2 _ _ _).mp htn_in with htx | hty <;>
    rcases (TARSKI.def2 _ _ _).mp hv1_in with hv1x | hv1y <;>
    rcases (TARSKI.def2 _ _ _).mp hv2_in with hv2x | hv2y
    all_goals first
      | exact (hst_n (hsx.trans htx.symm)).elim
      | exact (hst_n (hsy.trans hty.symm)).elim
      | exact (hv12_ne (hv1x.trans hv2x.symm)).elim
      | exact (hv12_ne (hv1y.trans hv2y.symm)).elim
      | exact Or.inl ⟨hsx.trans hv1x.symm, hty.trans hv2y.symm⟩
      | exact Or.inr ⟨hsx.trans hv2x.symm, hty.trans hv1y.symm⟩
      | exact Or.inr ⟨hsy.trans hv2y.symm, htx.trans hv1x.symm⟩
      | exact Or.inl ⟨hsy.trans hv1y.symm, htx.trans hv2x.symm⟩
  have hvs2_rng' : RELAT_1.rng vs2 = TARSKI.upair x y :=
    hvs2_rng.trans (eq_of_mem fun z => by rw [TARSKI.def2, TARSKI.def2]; exact Or.comm)
  have hvs1_ok := hmk vs1 hvs1_fs hvs1_alt hvs1_rng hvs1_len
  have hvs2_ok := hmk vs2 hvs2_fs hvs2_alt hvs2_rng' hvs2_len
  have hne12 : vs1 ≠ vs2 := fun h => hxy (hvs1_1.symm.trans ((congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) h).trans hvs2_1))
  exact ⟨vs1, vs2, hne12, hvs1_ok, hvs2_ok, (th34 hc hc0 hvs1_ok hvs2_ok hne12).2⟩

/-- `GRAPH_2:Lm7` — a non-empty set `D` in which all elements are equal has `card D = 1`. -/
theorem lm7 {D : TarskiSet.{u}} (hDne : D ≠ ∅) (heq : ∀ x y, x ∈ D → y ∈ D → x = y) :
    CARD_1.card D = FUNCT_3.one := by
  obtain ⟨x0, hx0⟩ : ∃ x, x ∈ D := Classical.byContradiction fun h => hDne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  have hD : D = TARSKI.singleton x0 := eq_of_mem fun z => by
    rw [TARSKI.def1]; exact ⟨fun hz => heq z x0 hz hx0, fun h => h ▸ hx0⟩
  rw [hD, CARD_1.th30 x0]
  unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
  exact eq_of_mem fun z => by
    rw [XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, Or.inr⟩

/-- `GRAPH_2:39` (`Th39`) — uniqueness characterization of vertex sequences:
    `vs is_vertex_seq_of c` is the unique vertex sequence of `c` iff
    `card G.carrier = 1 ∨ (c ≠ ∅ ∧ ¬ c alternates_vertices_in G)`. -/
theorem th39 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hvs : isVertexSeqOf G vs c) :
    (CARD_1.card G.carrier = FUNCT_3.one ∨ (c ≠ ∅ ∧ ¬ alternatesVerticesIn G c)) ↔
      ∀ vs1, isVertexSeqOf G vs1 c → vs1 = vs := by
  constructor
  · rintro (hcard1 | ⟨hc0, hnalt⟩) vs1 hvs1
    · -- card G.carrier = 1 → all vertices equal → vs1 = vs
      have hall : ∀ x y, x ∈ G.carrier → y ∈ G.carrier → x = y := by
        intro x y hx hy
        have h1 : CARD_1.card G.carrier = CARD_1.num1 := hcard1.trans (by
          unfold FUNCT_3.one CARD_1.num1 CARD_1.num0 ORDINAL1.succ
          exact eq_of_mem fun z => by
            rw [XBOOLE_0.def3, TARSKI.def1]
            exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩)
        obtain ⟨a, hGa⟩ := (CARD_2.th42 G.carrier).mp h1
        rw [hGa, TARSKI.def1] at hx hy
        exact hx.trans hy.symm
      refine FUNCT_1.th2 hvs1.1.1.1 hvs.1.1.1
        (by rw [← FINSEQ_1.def3 hvs1.1.1, ← FINSEQ_1.def3 hvs.1.1, hvs1.2.1, hvs.2.1]) fun i hi => ?_
      have hi2 : i ∈ RELAT_1.dom vs := by
        rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1, ← hvs1.2.1, FINSEQ_1.def3 hvs1.1.1]; exact hi
      exact hall _ _ (hvs1.1.2 _ ((FUNCT_1.def3 hvs1.1.1.1.2).mpr ⟨i, hi, rfl⟩))
        (hvs.1.2 _ ((FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨i, hi2, rfl⟩))
    · -- c ≠ ∅ ∧ ¬ alternatesVerticesIn G c: if vs1 ≠ vs, we derive alternatesVerticesIn G c!
      refine Classical.byContradiction fun hne => hnalt ?_
      have hlc := FINSEQ_1.len_isNatural hc.1
      have h1lc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len c) := (FINSEQ_1.th20 hc.1).mp hc0
      have h1ne : FUNCT_1.apply vs1 FUNCT_3.one ≠ FUNCT_1.apply vs FUNCT_3.one :=
        (th34 hc hc0 hvs1 hvs hne).1
      -- Induct: for all k ∈ [1..len c + 1], vs1.k ≠ vs.k and {vs1.k, vs.k} = {vs1.1, vs.1}!
      let x := FUNCT_1.apply vs1 FUNCT_3.one
      let y := FUNCT_1.apply vs FUNCT_3.one
      have hind : ∀ i, ORDINAL1.isNatural i → XXREAL_0.le FUNCT_3.one i →
          XXREAL_0.le i (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) →
          (FUNCT_1.apply vs1 i = x ∧ FUNCT_1.apply vs i = y) ∨
          (FUNCT_1.apply vs1 i = y ∧ FUNCT_1.apply vs i = x) := by
        refine NAT_1.sch_Ind (fun i => XXREAL_0.le FUNCT_3.one i →
          XXREAL_0.le i (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) →
          (FUNCT_1.apply vs1 i = x ∧ FUNCT_1.apply vs i = y) ∨
          (FUNCT_1.apply vs1 i = y ∧ FUNCT_1.apply vs i = x)) ?_ ?_
        · intro h10 _; exfalso
          exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h10)
        · intro k hk ih _ hk1le
          by_cases hk0 : k = ∅
          · rw [hk0, zero_add_nat one_isNat]; exact Or.inl ⟨rfl, rfl⟩
          · have h1k : XXREAL_0.le FUNCT_3.one k :=
              (add_one_le_iff_lt zero_isNat hk).mpr ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩ |> fun h => by
                rwa [zero_add_nat one_isNat] at h
            have hkc : XXREAL_0.le k (FINSEQ_1.len c) :=
              (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlc) (nat_isReal one_isNat)).mpr hk1le
            have hprev := ih h1k (le_trans_nat hk hlc (NAT_1.add_isNatural hlc one_isNat) hkc (NAT_1.th11 hlc one_isNat))
            have hj1 := hvs1.2.2 k hk h1k hkc
            have hj2 := hvs.2.2 k hk h1k hkc
            rcases hprev with ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩
            · rcases th30 hj1 hj2 with ⟨h12, _⟩ | ⟨ha, hb⟩
              · exact (h1ne (h1x.symm.trans (h12.trans h2y))).elim
              · exact Or.inr ⟨hb.trans h2y, ha.symm.trans h1x⟩
            · rcases th30 hj1 hj2 with ⟨h12, _⟩ | ⟨ha, hb⟩
              · exact (h1ne (h2x.symm.trans (h12.symm.trans h1y))).elim
              · exact Or.inl ⟨hb.trans h2x, ha.symm.trans h1y⟩
      have hrng_vs : RELAT_1.rng vs = TARSKI.upair x y := by
        apply eq_of_mem; intro z; constructor
        · intro hz
          rcases (FUNCT_1.def3 hvs.1.1.1.2).mp hz with ⟨i, hi, rfl⟩
          have hiSeg : i ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) :=
            hvs.2.1 ▸ (FINSEQ_1.def3 hvs.1.1 ▸ hi)
          have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i hiSeg
          have ⟨h1i, hil⟩ := (FINSEQ_1.th1 hiN).mp hiSeg
          rcases hind i hiN h1i hil with ⟨_, h2y⟩ | ⟨_, h2x⟩
          · exact (TARSKI.def2 _ _ _).mpr (Or.inr h2y)
          · exact (TARSKI.def2 _ _ _).mpr (Or.inl h2x)
        · intro hz
          have h1dom : FUNCT_3.one ∈ RELAT_1.dom vs := by
            rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
            exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat),
              le_trans_nat one_isNat hlc (NAT_1.add_isNatural hlc one_isNat) h1lc (NAT_1.th11 hlc one_isNat)⟩
          have h2dom : XCMPLX_0.add FUNCT_3.one FUNCT_3.one ∈ RELAT_1.dom vs := by
            rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
            exact (FINSEQ_1.th1 two_isNat).mpr ⟨NAT_1.th11 one_isNat one_isNat,
              (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hlc) (nat_isReal one_isNat)).mp h1lc⟩
          rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
          · have hj1 := hvs1.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lc
            have hj2 := hvs.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lc
            rcases th30 hj1 hj2 with ⟨h12, _⟩ | ⟨ha, _⟩
            · exact (h1ne h12).elim
            · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨_, h2dom, ha⟩
          · exact (FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
      refine ⟨h1lc, ?_, fun n hn => ?_⟩
      · rw [th31 hG hc hc0 hvs, hrng_vs]; exact card_upair_eq_two h1ne
      · have hnSeg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) := FINSEQ_1.def3 hc.1 ▸ hn
        have hnN : ORDINAL1.isNatural n := FINSEQ_1.seg_subset_NAT _ n hnSeg
        have ⟨h1n, hnc⟩ := (FINSEQ_1.th1 hnN).mp hnSeg
        have hj1 := hvs1.2.2 n hnN h1n hnc
        have hj2 := hvs.2.2 n hnN h1n hnc
        have hprev := hind n hnN h1n (le_trans_nat hnN hlc (NAT_1.add_isNatural hlc one_isNat) hnc (NAT_1.th11 hlc one_isNat))
        have hnext_ne : FUNCT_1.apply vs n ≠ FUNCT_1.apply vs (XCMPLX_0.add n FUNCT_3.one) := by
          rcases hprev with ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩ <;> rcases th30 hj1 hj2 with ⟨h12, _⟩ | ⟨ha, _⟩
          · exact (h1ne (h1x.symm.trans (h12.trans h2y))).elim
          · rw [h2y, ← ha, h1x]; exact h1ne.symm
          · exact (h1ne (h2x.symm.trans (h12.symm.trans h1y))).elim
          · rw [h2x, ← ha, h1y]; exact h1ne
        intro hst
        rcases hj2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact hnext_ne (hs.symm.trans (hst.trans ht))
        · exact hnext_ne (ht.symm.trans (hst.symm.trans hs))
  · intro huniq
    by_cases hc0 : c = ∅
    · left
      refine lm7 (graph_ne hG) fun x y hx hy => ?_
      have hx_eq : FINSEQ_1.singletonSeq x = vs := huniq _ (hc0.symm ▸ th32 hx)
      have hy_eq : FINSEQ_1.singletonSeq y = vs := huniq _ (hc0.symm ▸ th32 hy)
      have hxy := hx_eq.trans hy_eq.symm
      have h40x := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2
      have h40y := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2
      rw [← h40x, ← h40y, hxy]
    · right
      refine ⟨hc0, fun halt => ?_⟩
      obtain ⟨vs1, vs2, hne, h1, h2, _⟩ := th38 hG hc halt
      exact hne ((huniq vs1 h1).trans (huniq vs2 h2).symm)

/-- `GRAPH_2:def 8` (`Def8`) — `vertex-seq c`, the unique vertex sequence of `c` when
    `card G.carrier = 1 ∨ (c ≠ ∅ ∧ ¬ c alternates_vertices_in G)`. -/
noncomputable def vertexSeq (G : GRAPH_1.MultiGraphStruct.{u}) (c : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : GRAPH_1.isChain G c then Classical.choose (th33 h) else ∅

theorem vertexSeq_spec {G : GRAPH_1.MultiGraphStruct.{u}} {c : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) :
    isVertexSeqOf G (vertexSeq G c) c := by
  unfold vertexSeq; rw [dite_eq_left hc]; exact Classical.choose_spec (th33 hc)

theorem vertexSeq_unique {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c vs : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c)
    (hcond : CARD_1.card G.carrier = FUNCT_3.one ∨ (c ≠ ∅ ∧ ¬ alternatesVerticesIn G c))
    (hvs : isVertexSeqOf G vs c) :
    vs = vertexSeq G c :=
  (th39 hG hc (vertexSeq_spec hc)).mp hcond vs hvs

/-- `GRAPH_2:40` (`Th40`) — restriction of a vertex sequence: if `vs is_vertex_seq_of c`,
    `c1 = c | Seg n`, and `vs1 = vs | Seg (n+1)`, then `vs1 is_vertex_seq_of c1`. -/
theorem th40 {G : GRAPH_1.MultiGraphStruct.{u}} {c vs c1 vs1 n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c) (hn : ORDINAL1.isNatural n)
    (hvs : isVertexSeqOf G vs c)
    (hc1 : c1 = RELAT_1.restrict c (FINSEQ_1.Seg n))
    (hvs1 : vs1 = RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one))) :
    isVertexSeqOf G vs1 c1 := by
  have hlc := FINSEQ_1.len_isNatural hc.1
  have hn1 := NAT_1.add_isNatural hn one_isNat
  have h2c := th2 hc.1 hn hc1
  have h2v := th2 hvs.1.1 hn1 hvs1
  refine ⟨⟨h2v.1, XBOOLE_1.th1 (hvs1.symm ▸ RELAT_1.th70) hvs.1.2⟩, ?_, fun k hk h1k hkc1 => ?_⟩
  · rcases XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal hlc) with hle | hge
    · have h17c := FINSEQ_1.th17 hc.1 hn hle hc1
      have hle1 : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len vs) :=
        hvs.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc) (nat_isReal one_isNat)).mp hle
      have h17v := FINSEQ_1.th17 hvs.1.1 hn1 hle1 hvs1
      rw [h17v.1, h17c.1]
    · have hsubc : RELAT_1.dom c ⊆ FINSEQ_1.Seg n := by
        rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th5 hlc hn).mp hge
      have hdomc : RELAT_1.dom (RELAT_1.restrict c (FINSEQ_1.Seg n)) = RELAT_1.dom c := by
        rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsubc
      have hc1_eq : c1 = c := hc1.trans (FUNCT_1.th2 (FUNCT_1.restrict_isFunction hc.1.1) hc.1.1 hdomc
        fun x hx => FUNCT_1.th47 hc.1.1.2 hx)
      have hge1 : XXREAL_0.le (FINSEQ_1.len vs) (XCMPLX_0.add n FUNCT_3.one) :=
        hvs.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hlc) (nat_isReal hn) (nat_isReal one_isNat)).mp hge
      have hsubv : RELAT_1.dom vs ⊆ FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one) := by
        rw [← FINSEQ_1.def3 hvs.1.1]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hvs.1.1) hn1).mp hge1
      have hdomv : RELAT_1.dom (RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one))) = RELAT_1.dom vs := by
        rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsubv
      have hvs1_eq : vs1 = vs := hvs1.trans (FUNCT_1.th2 (FUNCT_1.restrict_isFunction hvs.1.1.1) hvs.1.1.1 hdomv
        fun x hx => FUNCT_1.th47 hvs.1.1.1.2 hx)
      rw [hvs1_eq, hc1_eq, hvs.2.1]
  · have hlen_v1 : FINSEQ_1.len vs1 = XCMPLX_0.add (FINSEQ_1.len c1) FUNCT_3.one := by
      rcases XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal hlc) with hle | hge
      · rw [(FINSEQ_1.th17 hvs.1.1 hn1 (hvs.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc) (nat_isReal one_isNat)).mp hle) hvs1).1,
            (FINSEQ_1.th17 hc.1 hn hle hc1).1]
      · have h1 : c1 = c := by
          have hsub : RELAT_1.dom c ⊆ FINSEQ_1.Seg n := by rw [← FINSEQ_1.def3 hc.1]; exact (FINSEQ_1.th5 hlc hn).mp hge
          exact hc1.trans (FUNCT_1.th2 (FUNCT_1.restrict_isFunction hc.1.1) hc.1.1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsub)
            fun x hx => FUNCT_1.th47 hc.1.1.2 hx)
        have h2 : vs1 = vs := by
          have hge1 : XXREAL_0.le (FINSEQ_1.len vs) (XCMPLX_0.add n FUNCT_3.one) :=
            hvs.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hlc) (nat_isReal hn) (nat_isReal one_isNat)).mp hge
          have hsub : RELAT_1.dom vs ⊆ FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one) := by
            rw [← FINSEQ_1.def3 hvs.1.1]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hvs.1.1) hn1).mp hge1
          exact hvs1.trans (FUNCT_1.th2 (FUNCT_1.restrict_isFunction hvs.1.1.1) hvs.1.1.1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsub)
            fun x hx => FUNCT_1.th47 hvs.1.1.1.2 hx)
        rw [h1, h2, hvs.2.1]
    have hkc : XXREAL_0.le k (FINSEQ_1.len c) := le_trans_nat hk (FINSEQ_1.len_isNatural h2c.1) hlc hkc1 h2c.2.1
    have hklv1 : XXREAL_0.le k (FINSEQ_1.len vs1) := by
      rw [hlen_v1]; exact le_trans_nat hk (FINSEQ_1.len_isNatural h2c.1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural h2c.1) one_isNat)
        hkc1 (NAT_1.th11 (FINSEQ_1.len_isNatural h2c.1) one_isNat)
    have hk1lv1 : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len vs1) := by
      rw [hlen_v1]; exact (XREAL_1.th6 (nat_isReal hk) (nat_isReal (FINSEQ_1.len_isNatural h2c.1)) (nat_isReal one_isNat)).mp hkc1
    rw [← h2c.2.2 k hk h1k hkc1, ← h2v.2.2 k hk h1k hklv1,
        ← h2v.2.2 (XCMPLX_0.add k FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
          (add_comm_nat one_isNat hk ▸ NAT_1.th11 one_isNat hk) hk1lv1]
    exact hvs.2.2 k hk h1k hkc

/-- `GRAPH_2:42` (`Th42`) — cut of a vertex sequence: if `1 ≤ m ≤ n ≤ len c`, `c1 = (m, n)-cut c`,
    `vs is_vertex_seq_of c`, and `vs1 = (m, n+1)-cut vs`, then `vs1 is_vertex_seq_of c1`. -/
theorem th42 {G : GRAPH_1.MultiGraphStruct.{u}} {c c1 vs vs1 m n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnc : XXREAL_0.le n (FINSEQ_1.len c))
    (hc1 : c1 = cut m n c) (hvs : isVertexSeqOf G vs c)
    (hvs1 : vs1 = cut m (XCMPLX_0.add n FUNCT_3.one) vs) :
    isVertexSeqOf G vs1 c1 := by
  have hlc_nat := FINSEQ_1.len_isNatural hc.1
  have hn1 := NAT_1.add_isNatural hn one_isNat
  have hdc := def1_pos (p := c) hm hn h1m hmn hnc
  have hmn1 : XXREAL_0.le m (XCMPLX_0.add n FUNCT_3.one) := le_trans_nat hm hn hn1 hmn (NAT_1.th11 hn one_isNat)
  have hn1v : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len vs) :=
    hvs.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc_nat) (nat_isReal one_isNat)).mp hnc
  have hdv := def1_pos (p := vs) hm hn1 h1m hmn1 hn1v
  have hlc1 := FINSEQ_1.len_isNatural hdc.1
  have hlv1 := FINSEQ_1.len_isNatural hdv.1
  have hlen_eq : FINSEQ_1.len (cut m (XCMPLX_0.add n FUNCT_3.one) vs) =
      XCMPLX_0.add (FINSEQ_1.len (cut m n c)) FUNCT_3.one := by
    have hsum : XCMPLX_0.add (FINSEQ_1.len (cut m (XCMPLX_0.add n FUNCT_3.one) vs)) m =
        XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len (cut m n c)) FUNCT_3.one) m := by
      rw [hdv.2.1, add_assoc_nat hlc1 one_isNat hm, add_comm_nat one_isNat hm,
          ← add_assoc_nat hlc1 hm one_isNat, hdc.2.1]
    have hsub := congrArg (fun x => XCMPLX_0.sub x m) hsum
    rwa [add_sub_cancel_nat hlv1 hm, add_sub_cancel_nat (NAT_1.add_isNatural hlc1 one_isNat) hm] at hsub
  rw [hc1, hvs1]
  refine ⟨cut_isFinSequenceOf hvs.1, hlen_eq, fun k hk h1k hkc1 => ?_⟩
  obtain ⟨i, hi, _, hilc1, rfl⟩ := (th1 zero_isNat hk hlc1).mp ⟨by rwa [zero_add_nat one_isNat], hkc1⟩
  have hi_lt_v1 : XXREAL_0.lt i (FINSEQ_1.len (cut m (XCMPLX_0.add n FUNCT_3.one) vs)) :=
    hlen_eq.symm ▸ lt_le_trans_nat hi hlc1 (NAT_1.add_isNatural hlc1 one_isNat) hilc1 (NAT_1.th11 hlc1 one_isNat)
  have hi1_lt_v1 : XXREAL_0.lt (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len (cut m (XCMPLX_0.add n FUNCT_3.one) vs)) :=
    hlen_eq.symm ▸ (NAT_1.th13 (NAT_1.add_isNatural hi one_isNat) hlc1).mpr ((add_one_le_iff_lt hi hlc1).mpr hilc1)
  rw [hdc.2.2 i hi hilc1, hdv.2.2 i hi hi_lt_v1, hdv.2.2 (XCMPLX_0.add i FUNCT_3.one) (NAT_1.add_isNatural hi one_isNat) hi1_lt_v1,
      ← add_assoc_nat hm hi one_isNat]
  have hmi_le_n : XXREAL_0.le (XCMPLX_0.add m i) n := by
    have hle1 : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len (cut m n c)) :=
      (add_one_le_iff_lt hi hlc1).mpr hilc1
    have hadd := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hi one_isNat)) (nat_isReal hlc1) (nat_isReal hm)).mp hle1
    rw [hdc.2.1, add_comm_nat hi one_isNat, add_assoc_nat one_isNat hi hm, add_comm_nat hi hm,
        add_comm_nat one_isNat (NAT_1.add_isNatural hm hi)] at hadd
    exact (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hm hi)) (nat_isReal hn) (nat_isReal one_isNat)).mpr hadd
  exact hvs.2.2 (XCMPLX_0.add m i) (NAT_1.add_isNatural hm hi)
    (le_trans_nat one_isNat hm (NAT_1.add_isNatural hm hi) h1m (NAT_1.th11 hm hi))
    (le_trans_nat (NAT_1.add_isNatural hm hi) hn hlc_nat hmi_le_n hnc)

private theorem isChain_of_vertexSeq {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {c vs : TarskiSet.{u}}
    (hc : FINSEQ_1.isFinSequence c)
    (hedges : ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) → FUNCT_1.apply c n ∈ G.carrier')
    (hvs : isVertexSeqOf G vs c) :
    GRAPH_1.isChain G c := by
  refine ⟨hc, hedges, vs, hvs.1.1, hvs.2.1, fun n hn => ?_, fun n hn => ?_⟩
  · exact hvs.1.2 _ ((FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨n, (FINSEQ_1.def3 hvs.1.1).symm ▸ hn, rfl⟩)
  · have hnN : ORDINAL1.isNatural n := FINSEQ_1.seg_subset_NAT _ n hn
    have ⟨h1n, hnc⟩ := (FINSEQ_1.th1 hnN).mp hn
    have hlc := FINSEQ_1.len_isNatural hc
    have hndom : n ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
      exact (FINSEQ_1.th1 hnN).mpr ⟨h1n, le_trans_nat hnN hlc (NAT_1.add_isNatural hlc one_isNat) hnc (NAT_1.th11 hlc one_isNat)⟩
    have hn1dom : XCMPLX_0.add n FUNCT_3.one ∈ RELAT_1.dom vs := by
      rw [← FINSEQ_1.def3 hvs.1.1, hvs.2.1]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hnN one_isNat)).mpr
        ⟨add_comm_nat one_isNat hnN ▸ NAT_1.th11 one_isNat hnN,
         (XREAL_1.th6 (nat_isReal hnN) (nat_isReal hlc) (nat_isReal one_isNat)).mp hnc⟩
    exact ⟨FUNCT_1.apply vs n, FUNCT_1.apply vs (XCMPLX_0.add n FUNCT_3.one),
      (vertex_mem_carrier hG).mpr (hvs.1.2 _ ((FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨n, hndom, rfl⟩)),
      (vertex_mem_carrier hG).mpr (hvs.1.2 _ ((FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨_, hn1dom, rfl⟩)),
      rfl, rfl, hvs.2.2 n hnN h1n hnc⟩

/-- `GRAPH_2:41` (`Th41`) — for `1 ≤ m ≤ n ≤ len c`, `(m, n)-cut c` is a `Chain of G`. -/
theorem th41 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c q m n : TarskiSet.{u}}
    (hc : GRAPH_1.isChain G c)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnc : XXREAL_0.le n (FINSEQ_1.len c))
    (hq : q = cut m n c) :
    GRAPH_1.isChain G q := by
  subst hq
  obtain ⟨vs, hvs⟩ := th33 hc
  have hvs1 := th42 hc hm hn h1m hmn hnc rfl hvs rfl
  have hqfs : FINSEQ_1.isFinSequence (cut m n c) := cut_isFinSequence m n c
  have hcrng : RELAT_1.rng c ⊆ G.carrier' := fun e he => by
    rcases (FUNCT_1.def3 hc.1.1.2).mp he with ⟨k, hk, rfl⟩
    exact hc.2.1 k (FINSEQ_1.def3 hc.1 ▸ hk)
  refine isChain_of_vertexSeq hG hqfs (fun k hk => ?_) hvs1
  exact hcrng _ (th11 hc.1 _ ((FUNCT_1.def3 hqfs.1.2).mpr ⟨k, (FINSEQ_1.def3 hqfs).symm ▸ hk, rfl⟩))

/-- `GRAPH_2:44` (`Th44`) — glueing of vertex sequences: if `vs1 is_vertex_seq_of c1`,
    `vs2 is_vertex_seq_of c2`, and `vs1.(len vs1) = vs2.1`, then
    `vs1 ^' vs2 is_vertex_seq_of (c1 ^ c2)`. -/
theorem th44 {G : GRAPH_1.MultiGraphStruct.{u}} {c1 c2 vs1 vs2 c vs : TarskiSet.{u}}
    (hc1 : GRAPH_1.isChain G c1) (hc2 : GRAPH_1.isChain G c2)
    (hvs1 : isVertexSeqOf G vs1 c1) (hvs2 : isVertexSeqOf G vs2 c2)
    (hmatch : FUNCT_1.apply vs1 (FINSEQ_1.len vs1) = FUNCT_1.apply vs2 FUNCT_3.one)
    (hc : c = FINSEQ_1.concat c1 c2) (hvs : vs = glue vs1 vs2) :
    isVertexSeqOf G vs c := by
  have hlc1 := FINSEQ_1.len_isNatural hc1.1
  have hlc2 := FINSEQ_1.len_isNatural hc2.1
  have hvs2_ne : vs2 ≠ ∅ := (FINSEQ_1.th20 hvs2.1.1).mpr
    (hvs2.2.1.symm ▸ (add_comm_nat one_isNat hlc2 ▸ NAT_1.th11 one_isNat hlc2))
  have h13 := th13 hvs1.1.1 hvs2.1.1 hvs2_ne
  have hlen_vs : FINSEQ_1.len (glue vs1 vs2) = XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.concat c1 c2)) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hc1.1 hc2.1]
    have hsum : XCMPLX_0.add (FINSEQ_1.len (glue vs1 vs2)) FUNCT_3.one =
        XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.add (FINSEQ_1.len c1) (FINSEQ_1.len c2)) FUNCT_3.one) FUNCT_3.one := by
      rw [h13, hvs1.2.1, hvs2.2.1, add_assoc_nat hlc1 one_isNat (NAT_1.add_isNatural hlc2 one_isNat),
          ← add_assoc_nat one_isNat hlc2 one_isNat, add_comm_nat one_isNat hlc2,
          ← add_assoc_nat hlc1 (NAT_1.add_isNatural hlc2 one_isNat) one_isNat,
          ← add_assoc_nat hlc1 hlc2 one_isNat]
    have hsub := congrArg (fun x => XCMPLX_0.sub x FUNCT_3.one) hsum
    rwa [add_sub_cancel_nat (FINSEQ_1.len_isNatural (glue_isFinSequence hvs1.1.1 vs2)) one_isNat,
         add_sub_cancel_nat (NAT_1.add_isNatural (NAT_1.add_isNatural hlc1 hlc2) one_isNat) one_isNat] at hsub
  rw [hc, hvs]
  refine ⟨glue_isFinSequenceOf hvs1.1 hvs2.1, hlen_vs, fun n hn h1n hnc => ?_⟩
  rw [FINSEQ_1.th22 hc1.1 hc2.1] at hnc
  by_cases hnc1 : XXREAL_0.le n (FINSEQ_1.len c1)
  · have hndom1 : n ∈ RELAT_1.dom c1 := by rw [← FINSEQ_1.def3 hc1.1]; exact (FINSEQ_1.th1 hn).mpr ⟨h1n, hnc1⟩
    have hn_le_v1 : XXREAL_0.le n (FINSEQ_1.len vs1) :=
      hvs1.2.1.symm ▸ le_trans_nat hn hlc1 (NAT_1.add_isNatural hlc1 one_isNat) hnc1 (NAT_1.th11 hlc1 one_isNat)
    have hn1_le_v1 : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len vs1) :=
      hvs1.2.1.symm ▸ (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlc1) (nat_isReal one_isNat)).mp hnc1
    rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.1 _ hndom1,
        th14 hvs1.1.1 hn h1n hn_le_v1,
        th14 hvs1.1.1 (NAT_1.add_isNatural hn one_isNat) (add_comm_nat one_isNat hn ▸ NAT_1.th11 one_isNat hn) hn1_le_v1]
    exact hvs1.2.2 n hn h1n hnc1
  · have hc1_lt_n : XXREAL_0.lt (FINSEQ_1.len c1) n :=
      ⟨(XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal hlc1)).resolve_left hnc1,
       fun h => hnc1 (h ▸ XXREAL_0.le_refl (nat_isExtReal hlc1))⟩
    let j := XCMPLX_0.sub n (FINSEQ_1.len c1)
    have hj : ORDINAL1.isNatural j := nat_sub_isNat hn hlc1 hc1_lt_n.1
    have h1j : XXREAL_0.le FUNCT_3.one j := by
      have h9 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hlc1 one_isNat)) (nat_isReal hn) (nat_isReal hlc1)).mp
        ((add_one_le_iff_lt hlc1 hn).mpr hc1_lt_n)
      rwa [add_comm_nat hlc1 one_isNat, add_sub_cancel_nat one_isNat hlc1] at h9
    have hjc2 : XXREAL_0.le j (FINSEQ_1.len c2) := by
      have h9 := (XREAL_1.th9 (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hlc1 hlc2)) (nat_isReal hlc1)).mp hnc
      rwa [add_comm_nat hlc1 hlc2, add_sub_cancel_nat hlc2 hlc1] at h9
    have hjdom2 : j ∈ RELAT_1.dom c2 := by rw [← FINSEQ_1.def3 hc2.1]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hjc2⟩
    have hn_eq : n = XCMPLX_0.add (FINSEQ_1.len c1) j := by
      rw [add_comm_nat hlc1 hj, sub_add_cancel_nat hn hlc1]
    have hn1_eq : XCMPLX_0.add n FUNCT_3.one = XCMPLX_0.add (FINSEQ_1.len vs1) j := by
      rw [hvs1.2.1, hn_eq, add_assoc_nat hlc1 hj one_isNat, add_comm_nat hj one_isNat, ← add_assoc_nat hlc1 one_isNat hj]
    have hj_lt_v2 : XXREAL_0.lt j (FINSEQ_1.len vs2) :=
      hvs2.2.1.symm ▸ (NAT_1.th13 hj hlc2).mpr hjc2
    rw [hn_eq, (FINSEQ_1.def7 hc1.1 hc2.1).2.2 _ hjdom2, ← hn_eq, hn1_eq, th15 hvs1.1.1 hvs2.1.1 hj h1j hj_lt_v2]
    by_cases hj1 : j = FUNCT_3.one
    · have hn_v1 : n = FINSEQ_1.len vs1 := by rw [hn_eq, hj1, hvs1.2.1]
      rw [hn_v1, th14 hvs1.1.1 (FINSEQ_1.len_isNatural hvs1.1.1)
            (hvs1.2.1.symm ▸ (add_comm_nat one_isNat hlc1 ▸ NAT_1.th11 one_isNat hlc1))
            (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hvs1.1.1))),
          hmatch, hj1]
      exact hvs2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) (hj1 ▸ hjc2)
    · have h1ltj : XXREAL_0.lt FUNCT_3.one j := ⟨h1j, fun h => hj1 h.symm⟩
      let k := XCMPLX_0.sub j FUNCT_3.one
      have hk : ORDINAL1.isNatural k := nat_sub_isNat hj one_isNat h1j
      have h1k : XXREAL_0.le FUNCT_3.one k := by
        have h9 := (XREAL_1.th9 (nat_isReal two_isNat) (nat_isReal hj) (nat_isReal one_isNat)).mp
          ((add_one_le_iff_lt one_isNat hj).mpr h1ltj)
        rwa [add_sub_cancel_nat one_isNat one_isNat] at h9
      have hk_lt_v2 : XXREAL_0.lt k (FINSEQ_1.len vs2) :=
        lt_le_trans_nat hk hj (FINSEQ_1.len_isNatural hvs2.1.1)
          ((add_one_le_iff_lt hk hj).mp ((sub_add_cancel_nat hj one_isNat).symm ▸ XXREAL_0.le_refl (nat_isExtReal hj)))
          hj_lt_v2.1
      have hn_v1k : n = XCMPLX_0.add (FINSEQ_1.len vs1) k := by
        rw [hvs1.2.1, hn_eq, add_assoc_nat hlc1 one_isNat hk, add_comm_nat one_isNat hk, sub_add_cancel_nat hj one_isNat]
      rw [hn_v1k, th15 hvs1.1.1 hvs2.1.1 hk h1k hk_lt_v2, sub_add_cancel_nat hj one_isNat]
      exact hvs2.2.2 j hj h1j hjc2

/-- `GRAPH_2:43` (`Th43`) — if `vs1 is_vertex_seq_of c1`, `vs2 is_vertex_seq_of c2`, and
    `vs1.(len vs1) = vs2.1`, then `c1 ^ c2` is a `Chain of G`. -/
theorem th43 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) {c1 c2 vs1 vs2 : TarskiSet.{u}}
    (hc1 : GRAPH_1.isChain G c1) (hc2 : GRAPH_1.isChain G c2)
    (hvs1 : isVertexSeqOf G vs1 c1) (hvs2 : isVertexSeqOf G vs2 c2)
    (hmatch : FUNCT_1.apply vs1 (FINSEQ_1.len vs1) = FUNCT_1.apply vs2 FUNCT_3.one) :
    GRAPH_1.isChain G (FINSEQ_1.concat c1 c2) := by
  have hvs := th44 hc1 hc2 hvs1 hvs2 hmatch rfl rfl
  have hcat := FINSEQ_1.concat_isFinSequence hc1.1 hc2.1
  refine isChain_of_vertexSeq hG hcat (fun n hn => ?_) hvs
  have hndom : n ∈ RELAT_1.dom (FINSEQ_1.concat c1 c2) := (FINSEQ_1.def3 hcat).symm ▸ hn
  rcases FINSEQ_1.th25 hc1.1 hc2.1 (FINSEQ_1.seg_subset_NAT _ n hn) hndom with h1 | ⟨j, _, hj2, rfl⟩
  · rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.1 _ h1]; exact hc1.2.1 n (FINSEQ_1.def3 hc1.1 ▸ h1)
  · rw [(FINSEQ_1.def7 hc1.1 hc2.1).2.2 _ hj2]; exact hc2.2.1 j (FINSEQ_1.def3 hc2.1 ▸ hj2)


/-! ## Simple chains, paths, and oriented chains (`Lm8`, `Def9`–`Def10`, `Th45`–`Th52`) -/

private theorem add_lt_add_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : XXREAL_0.lt a b) : XXREAL_0.lt (XCMPLX_0.add a c) (XCMPLX_0.add b c) :=
  ⟨(XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp h.1, fun heq =>
    h.2 (by
      have h1 := congrArg (fun z => XCMPLX_0.sub z c) heq
      rwa [add_sub_cancel_nat ha hc, add_sub_cancel_nat hb hc] at h1)⟩

private theorem sub_lt_sub_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (_hca : XXREAL_0.le c a) (h : XXREAL_0.lt a b) :
    XXREAL_0.lt (XCMPLX_0.sub a c) (XCMPLX_0.sub b c) :=
  ⟨(XREAL_1.th9 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp h.1, fun heq =>
    h.2 (by
      have h1 := congrArg (fun z => XCMPLX_0.add z c) heq
      rwa [sub_add_cancel_nat ha hc, sub_add_cancel_nat hb hc] at h1)⟩

private theorem le_of_not_lt_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : ¬ XXREAL_0.lt b a) :
    XXREAL_0.le a b := by
  rcases XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb) with hle | hle
  · exact hle
  · by_cases heq : b = a
    · exact heq ▸ XXREAL_0.le_refl (nat_isExtReal hb)
    · exact (h ⟨hle, heq⟩).elim

private theorem graph_exists_vertex {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    ∃ v, v ∈ G.carrier :=
  Classical.byContradiction fun h => graph_ne hG (XBOOLE_0.empty_eq h)

/-- `GRAPH_2:Lm8` — `<*v*> is_vertex_seq_of {}`. -/
theorem lm8 {G : GRAPH_1.MultiGraphStruct.{u}} {v : TarskiSet.{u}} (hv : v ∈ G.carrier) :
    isVertexSeqOf G (FINSEQ_1.singletonSeq v) (∅ : TarskiSet.{u}) :=
  th32 hv

/-- `GRAPH_2:def 9` (`Def9`) — `c is simple` (for a `Chain of G`). -/
def isSimple (G : GRAPH_1.MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  GRAPH_1.isChain G c ∧
  ∃ vs, isVertexSeqOf G vs c ∧
    ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
      XXREAL_0.le FUNCT_3.one n → XXREAL_0.lt n m → XXREAL_0.le m (FINSEQ_1.len vs) →
      FUNCT_1.apply vs n = FUNCT_1.apply vs m →
      n = FUNCT_3.one ∧ m = FINSEQ_1.len vs

private theorem empty_isChain {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    GRAPH_1.isChain G (∅ : TarskiSet.{u}) := by
  obtain ⟨v, hv⟩ := graph_exists_vertex hG
  exact isChain_of_vertexSeq hG FINSEQ_1.empty_isFinSequence (fun _ hn => by
    rw [len_empty_eq] at hn; have ⟨h1, h2⟩ := (FINSEQ_1.th1 (FINSEQ_1.seg_subset_NAT _ _ hn)).mp hn; exact (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 (le_trans_nat one_isNat (FINSEQ_1.seg_subset_NAT _ _ hn) zero_isNat h1 h2))).elim) (lm8 hv)

private theorem empty_isSimple {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    isSimple G (∅ : TarskiSet.{u}) := by
  obtain ⟨v, hv⟩ := graph_exists_vertex hG
  refine ⟨empty_isChain hG, FINSEQ_1.singletonSeq v, lm8 hv, fun n m hn hm h1n hnm hml _ => ?_⟩
  rw [((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence v)).mp rfl).1] at hml
  have h1ltm : XXREAL_0.lt FUNCT_3.one m := le_lt_trans_nat one_isNat hn hm h1n hnm
  exact (h1ltm.2 (XXREAL_0.th1 (nat_isExtReal one_isNat) (nat_isExtReal hm) h1ltm.1 hml)).elim

/-- Cluster registration: `cluster simple for Chain of G`. -/
theorem exists_simple_Chain {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    ∃ c, isSimple G c :=
  ⟨∅, empty_isSimple hG⟩

/-- `GRAPH_2:45` (`Th45`) — `sc|(Seg n) is simple Chain of G`. -/
theorem th45 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {sc n : TarskiSet.{u}} (hsc : isSimple G sc) (hn : ORDINAL1.isNatural n) :
    isSimple G (RELAT_1.restrict sc (FINSEQ_1.Seg n)) := by
  refine ⟨GRAPH_1.th4 hG hsc.1 hn, ?_⟩
  obtain ⟨vs, hvs, hsimp⟩ := hsc.2
  have hth2 := th2 hvs.1.1 (NAT_1.add_isNatural hn one_isNat) rfl
  refine ⟨RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one)),
          th40 hsc.1 hn hvs rfl rfl, fun k m hk hm h1k hkm hml heq => ?_⟩
  have hlp9 : ORDINAL1.isNatural (FINSEQ_1.len (RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one)))) :=
    FINSEQ_1.len_isNatural hth2.1
  have hlvs : ORDINAL1.isNatural (FINSEQ_1.len vs) := FINSEQ_1.len_isNatural hvs.1.1
  have hkl : XXREAL_0.le k (FINSEQ_1.len (RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one)))) :=
    le_trans_nat hk hm hlp9 hkm.1 hml
  have h1m : XXREAL_0.le FUNCT_3.one m := le_trans_nat one_isNat hk hm h1k hkm.1
  have hpk : FUNCT_1.apply vs k = FUNCT_1.apply (RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one))) k :=
    hth2.2.2 k hk h1k hkl
  have hpm : FUNCT_1.apply vs m = FUNCT_1.apply (RELAT_1.restrict vs (FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one))) m :=
    hth2.2.2 m hm h1m hml
  have hle_len := hth2.2.1
  have hmlvs : XXREAL_0.le m (FINSEQ_1.len vs) := le_trans_nat hm hlp9 hlvs hml hle_len
  rw [← hpk, ← hpm] at heq
  have ⟨hk1, hmvs⟩ := hsimp k m hk hm h1k hkm hmlvs heq
  exact ⟨hk1, XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal hlp9) hml (hmvs.symm ▸ hle_len)⟩

/-- `GRAPH_2:46` (`Th46`) — `2 < len sc ∧ vs1 is_vertex_seq_of sc ∧ vs2 is_vertex_seq_of sc → vs1 = vs2`. -/
theorem th46 {G : GRAPH_1.MultiGraphStruct.{u}}
    {sc vs1 vs2 : TarskiSet.{u}} (hsc : isSimple G sc)
    (h2lt : XXREAL_0.lt CARD_1.num2 (FINSEQ_1.len sc))
    (hvs1 : isVertexSeqOf G vs1 sc) (hvs2 : isVertexSeqOf G vs2 sc) :
    vs1 = vs2 := by
  refine Classical.byContradiction fun hne => ?_
  have hlsc : ORDINAL1.isNatural (FINSEQ_1.len sc) := FINSEQ_1.len_isNatural hsc.1.1
  have hlv1 : FINSEQ_1.len vs1 = XCMPLX_0.add (FINSEQ_1.len sc) FUNCT_3.one := hvs1.2.1
  have hlv2 : FINSEQ_1.len vs2 = XCMPLX_0.add (FINSEQ_1.len sc) FUNCT_3.one := hvs2.2.1
  have hdom1 : RELAT_1.dom vs1 = FINSEQ_1.Seg (FINSEQ_1.len vs1) := (FINSEQ_1.def3 hvs1.1.1).symm
  have hdom2 : RELAT_1.dom vs2 = FINSEQ_1.Seg (FINSEQ_1.len vs2) := (FINSEQ_1.def3 hvs2.1.1).symm
  have hex : ∃ j, ORDINAL1.isNatural j ∧ j ∈ RELAT_1.dom vs1 ∧ FUNCT_1.apply vs1 j ≠ FUNCT_1.apply vs2 j :=
    Classical.byContradiction fun hall => hne <|
      FUNCT_1.th2 hvs1.1.1.1 hvs2.1.1.1 (by rw [hdom1, hdom2, hlv1, hlv2]) fun x hx =>
        Classical.byContradiction fun hdiff =>
          hall ⟨x, FINSEQ_1.seg_subset_NAT _ x (hdom1 ▸ hx), hx, hdiff⟩
  obtain ⟨k, hk, ⟨hkd, hkne⟩, hmin⟩ :=
    NAT_1.sch_Min (fun j => j ∈ RELAT_1.dom vs1 ∧ FUNCT_1.apply vs1 j ≠ FUNCT_1.apply vs2 j) hex
  have ⟨h1k, hklv1⟩ := (FINSEQ_1.th1 hk).mp (hdom1 ▸ hkd)
  by_cases hk1 : k = FUNCT_3.one
  · subst hk1
    have htwo_eq : XCMPLX_0.add (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one = CARD_1.num2 := two_eq_num2
    have h2_le_sc : XXREAL_0.le CARD_1.num2 (FINSEQ_1.len sc) := h2lt.1
    have h1_le_sc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len sc) :=
      le_trans_nat one_isNat two_isNat hlsc (htwo_eq ▸ NAT_1.th11 one_isNat one_isNat) (htwo_eq ▸ h2_le_sc)
    have hsc_ne : sc ≠ ∅ := fun h0 => by
      rw [h0, len_empty_eq] at h1_le_sc
      exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h1_le_sc)
    have h3 : ORDINAL1.isNatural (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := NAT_1.add_isNatural (htwo_eq ▸ two_isNat) one_isNat
    have h3_lt_v1 : XXREAL_0.lt (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) (FINSEQ_1.len vs1) := by
      rw [hlv1]
      exact add_lt_add_right_nat (htwo_eq ▸ two_isNat) hlsc one_isNat h2lt
    have h1j1 := hvs1.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1_le_sc
    have h2j1 := hvs2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1_le_sc
    have h1j2 := hvs1.2.2 CARD_1.num2 (htwo_eq ▸ two_isNat) (htwo_eq ▸ NAT_1.th11 one_isNat one_isNat) h2_le_sc
    have h2j2 := hvs2.2.2 CARD_1.num2 (htwo_eq ▸ two_isNat) (htwo_eq ▸ NAT_1.th11 one_isNat one_isNat) h2_le_sc
    rw [htwo_eq] at h1j1 h2j1
    have hswap : FUNCT_1.apply vs1 FUNCT_3.one = FUNCT_1.apply vs2 CARD_1.num2 ∧
                 FUNCT_1.apply vs1 CARD_1.num2 = FUNCT_1.apply vs2 FUNCT_3.one := by
      rcases th30 h1j1 h2j1 with ⟨h11, _⟩ | hsw
      · exact (hkne h11).elim
      · exact hsw
    have hv1_13 : FUNCT_1.apply vs1 FUNCT_3.one = FUNCT_1.apply vs1 (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := by
      rcases th30 h1j2 h2j2 with ⟨h22, _⟩ | ⟨_, h23⟩
      · exact (hkne (hswap.1.trans (h22.symm.trans hswap.2))).elim
      · exact hswap.1.trans h23.symm
    have hv2_13 : FUNCT_1.apply vs2 FUNCT_3.one = FUNCT_1.apply vs2 (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := by
      rcases th30 h1j2 h2j2 with ⟨h22, _⟩ | ⟨h23, _⟩
      · exact (hkne (hswap.1.trans (h22.symm.trans hswap.2))).elim
      · exact hswap.2.symm.trans h23
    obtain ⟨vs, hvs, hsimp⟩ := hsc.2
    have hvs_eq : vs = vs1 ∨ vs = vs2 := (th34 hsc.1 hsc_ne hvs1 hvs2 hne).2 vs hvs
    have h1_lt_3 : XXREAL_0.lt FUNCT_3.one (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := by
      have h1lt2 : XXREAL_0.lt FUNCT_3.one CARD_1.num2 := by
        rw [← htwo_eq]
        exact (add_one_le_iff_lt one_isNat two_isNat).mp (XXREAL_0.le_refl (nat_isExtReal two_isNat))
      exact lt_le_trans_nat one_isNat (htwo_eq ▸ two_isNat) h3 h1lt2 (NAT_1.th11 (htwo_eq ▸ two_isNat) one_isNat)
    rcases hvs_eq with hvs_eq | hvs_eq
    · rw [hvs_eq] at hsimp
      have ⟨_, h3eq⟩ := hsimp FUNCT_3.one (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) one_isNat h3
        (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1_lt_3 h3_lt_v1.1 hv1_13
      exact h3_lt_v1.2 h3eq
    · rw [hvs_eq] at hsimp
      have h3_lt_v2 : XXREAL_0.lt (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) (FINSEQ_1.len vs2) := by
        rw [hlv2, ← hlv1]; exact h3_lt_v1
      have ⟨_, h3eq⟩ := hsimp FUNCT_3.one (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) one_isNat h3
        (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1_lt_3 h3_lt_v2.1 hv2_13
      exact h3_lt_v2.2 h3eq
  · have h1_lt_k : XXREAL_0.lt FUNCT_3.one k := ⟨h1k, fun h => hk1 h.symm⟩
    have h2_le_k : XXREAL_0.le (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) k :=
      (add_one_le_iff_lt one_isNat hk).mpr h1_lt_k
    obtain ⟨k1, hk1n, h1k1, hk1ltk, hkeq⟩ := (th1 one_isNat hk hk).mp ⟨h2_le_k, XXREAL_0.le_refl (nat_isExtReal hk)⟩
    have hk1_le_v1 : XXREAL_0.le k1 (FINSEQ_1.len vs1) :=
      le_trans_nat hk1n hk (FINSEQ_1.len_isNatural hvs1.1.1) hk1ltk.1 hklv1
    have hk1d : k1 ∈ RELAT_1.dom vs1 := hdom1.symm ▸ (FINSEQ_1.th1 hk1n).mpr ⟨h1k1, hk1_le_v1⟩
    have hk1eq : FUNCT_1.apply vs1 k1 = FUNCT_1.apply vs2 k1 :=
      Classical.byContradiction fun hdiff =>
        hk1ltk.2 (XXREAL_0.th1 (nat_isExtReal hk1n) (nat_isExtReal hk) hk1ltk.1 (hmin k1 hk1n ⟨hk1d, hdiff⟩))
    have hk1_le_sc : XXREAL_0.le k1 (FINSEQ_1.len sc) := by
      rw [hkeq, hlv1] at hklv1
      exact (XREAL_1.th6 (nat_isReal hk1n) (nat_isReal hlsc) (nat_isReal one_isNat)).mpr hklv1
    have hj1 := hvs1.2.2 k1 hk1n h1k1 hk1_le_sc
    have hj2 := hvs2.2.2 k1 hk1n h1k1 hk1_le_sc
    rw [← hkeq] at hj1 hj2
    rcases th30 hj1 hj2 with ⟨_, hkk⟩ | ⟨hkk1, hkk2⟩
    · exact hkne hkk
    · exact hkne (hkk2.trans (hk1eq.symm.trans hkk1))

/-- `GRAPH_2:47` (`Th47`) — any vertex sequence of a simple chain has only its endpoints possibly equal. -/
theorem th47 {G : GRAPH_1.MultiGraphStruct.{u}}
    {sc vs : TarskiSet.{u}} (hsc : isSimple G sc) (hvs : isVertexSeqOf G vs sc) :
    ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
      XXREAL_0.le FUNCT_3.one n → XXREAL_0.lt n m → XXREAL_0.le m (FINSEQ_1.len vs) →
      FUNCT_1.apply vs n = FUNCT_1.apply vs m →
      n = FUNCT_3.one ∧ m = FINSEQ_1.len vs := by
  have hlsc : ORDINAL1.isNatural (FINSEQ_1.len sc) := FINSEQ_1.len_isNatural hsc.1.1
  have htwo_eq : XCMPLX_0.add (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one = CARD_1.num2 := two_eq_num2
  by_cases h2lt : XXREAL_0.lt CARD_1.num2 (FINSEQ_1.len sc)
  · obtain ⟨vs1, hvs1, hsimp⟩ := hsc.2
    rw [th46 hsc h2lt hvs hvs1]
    exact hsimp
  · obtain ⟨vs1, hvs1, hsimp⟩ := hsc.2
    intro n m hn hm h1n hnm hml heq
    by_cases hl0 : FINSEQ_1.len sc = ∅
    · have hlv : FINSEQ_1.len vs = FUNCT_3.one := by
        rw [hvs.2.1, hl0, zero_add_nat one_isNat]
      rw [hlv] at hml
      have h1ltm := le_lt_trans_nat one_isNat hn hm h1n hnm
      exact (h1ltm.2 (XXREAL_0.th1 (nat_isExtReal one_isNat) (nat_isExtReal hm) h1ltm.1 hml)).elim
    · rcases NAT_1.th6 hlsc with h0 | ⟨k, hk, hlk⟩
      · exact (hl0 h0).elim
      · by_cases hk0 : k = ∅
        · have hl1 : FINSEQ_1.len sc = FUNCT_3.one := by rw [hlk, hk0, zero_add_nat one_isNat]
          have hlv : FINSEQ_1.len vs = XCMPLX_0.add FUNCT_3.one FUNCT_3.one := by rw [hvs.2.1, hl1]
          have hn1m : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) m := (add_one_le_iff_lt hn hm).mpr hnm
          have hn1le2 : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) :=
            le_trans_nat (NAT_1.add_isNatural hn one_isNat) hm two_isNat hn1m (hlv ▸ hml)
          have hnle1 : XXREAL_0.le n FUNCT_3.one :=
            (XREAL_1.th6 (nat_isReal hn) (nat_isReal one_isNat) (nat_isReal one_isNat)).mpr hn1le2
          have hn1 : n = FUNCT_3.one := XXREAL_0.th1 (nat_isExtReal hn) (nat_isExtReal one_isNat) hnle1 h1n
          rw [hn1] at hn1m
          exact ⟨hn1, XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal two_isNat) (hlv ▸ hml) hn1m |>.trans hlv.symm⟩
        · rcases NAT_1.th6 hk with h0 | ⟨j, hj, hkj⟩
          · exact (hk0 h0).elim
          · have hj0 : j = ∅ := Classical.byContradiction fun hjne => by
              rcases NAT_1.th6 hj with h0 | ⟨r, hr, hjr⟩
              · exact hjne h0
              · have hge3 : XXREAL_0.le (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) (FINSEQ_1.len sc) := by
                  rw [hlk, hkj, hjr, ← htwo_eq]
                  have h1 : XXREAL_0.le (∅ : TarskiSet.{u}) r := NAT_1.th2 hr
                  have h2 := (XREAL_1.th6 (nat_isReal zero_isNat) (nat_isReal hr) (nat_isReal one_isNat)).mp h1
                  rw [zero_add_nat one_isNat] at h2
                  have h3 := (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal (NAT_1.add_isNatural hr one_isNat)) (nat_isReal one_isNat)).mp h2
                  exact (XREAL_1.th6 (nat_isReal two_isNat) (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hr one_isNat) one_isNat)) (nat_isReal one_isNat)).mp h3
                exact h2lt ((add_one_le_iff_lt (htwo_eq ▸ two_isNat) hlsc).mp hge3)
            have hl2 : FINSEQ_1.len sc = CARD_1.num2 := by
              rw [hlk, hkj, hj0, zero_add_nat one_isNat, htwo_eq]
            have hlv : FINSEQ_1.len vs = XCMPLX_0.add CARD_1.num2 FUNCT_3.one := by rw [hvs.2.1, hl2]
            have hlv1 : FINSEQ_1.len vs1 = XCMPLX_0.add CARD_1.num2 FUNCT_3.one := by rw [hvs1.2.1, hl2]
            have h3 : ORDINAL1.isNatural (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := NAT_1.add_isNatural (htwo_eq ▸ two_isNat) one_isNat
            have h1_le_2 : XXREAL_0.le FUNCT_3.one CARD_1.num2 := htwo_eq ▸ NAT_1.th11 one_isNat one_isNat
            have hj1 := hvs.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) (hl2.symm ▸ h1_le_2)
            have hj1' := hvs1.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) (hl2.symm ▸ h1_le_2)
            have hj2 := hvs.2.2 CARD_1.num2 (htwo_eq ▸ two_isNat) h1_le_2 (hl2.symm ▸ XXREAL_0.le_refl (nat_isExtReal (htwo_eq ▸ two_isNat)))
            have hj2' := hvs1.2.2 CARD_1.num2 (htwo_eq ▸ two_isNat) h1_le_2 (hl2.symm ▸ XXREAL_0.le_refl (nat_isExtReal (htwo_eq ▸ two_isNat)))
            rw [htwo_eq] at hj1 hj1'
            have h12_eq := th30 hj1 hj1'
            have h23_eq := th30 hj2 hj2'
            have hn1m : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) m := (add_one_le_iff_lt hn hm).mpr hnm
            have hn_le_2 : XXREAL_0.le n CARD_1.num2 :=
              (XREAL_1.th6 (nat_isReal hn) (nat_isReal (htwo_eq ▸ two_isNat)) (nat_isReal one_isNat)).mpr
                (le_trans_nat (NAT_1.add_isNatural hn one_isNat) hm h3 hn1m (hlv ▸ hml))
            have h1lt2 : XXREAL_0.lt FUNCT_3.one CARD_1.num2 := by
              rw [← htwo_eq]
              exact (add_one_le_iff_lt one_isNat two_isNat).mp (XXREAL_0.le_refl (nat_isExtReal two_isNat))
            have h2lt3 : XXREAL_0.lt CARD_1.num2 (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) :=
              (add_one_le_iff_lt (htwo_eq ▸ two_isNat) h3).mp (XXREAL_0.le_refl (nat_isExtReal h3))
            by_cases hn1 : n = FUNCT_3.one
            · subst hn1
              have h2_le_m : XXREAL_0.le CARD_1.num2 m := by rwa [htwo_eq] at hn1m
              by_cases hm2 : m = CARD_1.num2
              · subst hm2
                have hv1_12 : FUNCT_1.apply vs1 FUNCT_3.one = FUNCT_1.apply vs1 CARD_1.num2 := by
                  rcases h12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact h1.symm.trans (heq.trans h2)
                  · exact h2.symm.trans (heq.symm.trans h1)
                have ⟨_, h2eq3⟩ := hsimp FUNCT_3.one CARD_1.num2 one_isNat (htwo_eq ▸ two_isNat)
                  (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1lt2 (hlv1.symm ▸ h2lt3.1) hv1_12
                exact (h2lt3.2 (h2eq3.trans hlv1)).elim
              · have h2ltm : XXREAL_0.lt CARD_1.num2 m := ⟨h2_le_m, fun h => hm2 h.symm⟩
                have h3lem : XXREAL_0.le (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) m :=
                  (add_one_le_iff_lt (htwo_eq ▸ two_isNat) hm).mpr h2ltm
                exact ⟨rfl, XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal h3) (hlv ▸ hml) h3lem |>.trans hlv.symm⟩
            · have h1ltn : XXREAL_0.lt FUNCT_3.one n := ⟨h1n, fun h => hn1 h.symm⟩
              have h2len : XXREAL_0.le CARD_1.num2 n := by
                rw [← htwo_eq]; exact (add_one_le_iff_lt one_isNat hn).mpr h1ltn
              have hn2 : n = CARD_1.num2 :=
                XXREAL_0.th1 (nat_isExtReal hn) (nat_isExtReal (htwo_eq ▸ two_isNat)) hn_le_2 h2len
              subst hn2
              have hm3 : m = XCMPLX_0.add CARD_1.num2 FUNCT_3.one :=
                XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal h3) (hlv ▸ hml) hn1m
              subst hm3
              have hv1_23 : FUNCT_1.apply vs1 CARD_1.num2 = FUNCT_1.apply vs1 (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) := by
                rcases h23_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1.symm.trans (heq.trans h2)
                · exact h2.symm.trans (heq.symm.trans h1)
              have ⟨h2eq1, _⟩ := hsimp CARD_1.num2 (XCMPLX_0.add CARD_1.num2 FUNCT_3.one) (htwo_eq ▸ two_isNat) h3
                h1_le_2 h2lt3 (hlv1.symm ▸ XXREAL_0.le_refl (nat_isExtReal h3)) hv1_23
              exact (h1lt2.2 h2eq1.symm).elim

/-- Internal helper for `Th48`: deleting a middle interval `(a, b)` from `Seg d`. -/
private theorem sgm_split_seg {a b d : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hd : ORDINAL1.isNatural d)
    (hab : XXREAL_0.lt a b) (hbd : XXREAL_0.le b (XCMPLX_0.add d FUNCT_3.one)) :
    let X := AXIOMS.sep (FINSEQ_1.Seg d) (fun k => XXREAL_0.le k a ∨ XXREAL_0.le b k)
    let gap := XCMPLX_0.sub (XCMPLX_0.sub b FUNCT_3.one) a
    let L := XCMPLX_0.sub d gap
    ORDINAL1.isNatural gap ∧ ORDINAL1.isNatural L ∧
    FINSEQ_1.len (FINSEQ_1.Sgm X) = L ∧
    (∀ k, ORDINAL1.isNatural k → XXREAL_0.le FUNCT_3.one k → XXREAL_0.le k L →
      FUNCT_1.apply (FINSEQ_1.Sgm X) k =
        if XXREAL_0.le k a then k else XCMPLX_0.add k gap) := by
  intro X gap L
  have h1b : XXREAL_0.le FUNCT_3.one b := by
    have h0a : XXREAL_0.le (∅ : TarskiSet.{u}) a := NAT_1.th2 ha
    have h0ltb : XXREAL_0.lt (∅ : TarskiSet.{u}) b := le_lt_trans_nat zero_isNat ha hb h0a hab
    have h1 := (add_one_le_iff_lt zero_isNat hb).mpr h0ltb
    rwa [zero_add_nat one_isNat] at h1
  have hb1 : ORDINAL1.isNatural (XCMPLX_0.sub b FUNCT_3.one) := nat_sub_isNat hb one_isNat h1b
  have ha_le_b1 : XXREAL_0.le a (XCMPLX_0.sub b FUNCT_3.one) := by
    have h1 := (add_one_le_iff_lt ha hb).mpr hab
    have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural ha one_isNat)) (nat_isReal hb) (nat_isReal one_isNat)).mp h1
    rwa [add_sub_cancel_nat ha one_isNat] at h2
  have hgap : ORDINAL1.isNatural gap := nat_sub_isNat hb1 ha ha_le_b1
  have hb1_le_d : XXREAL_0.le (XCMPLX_0.sub b FUNCT_3.one) d := by
    have h2 := (XREAL_1.th9 (nat_isReal hb) (nat_isReal (NAT_1.add_isNatural hd one_isNat)) (nat_isReal one_isNat)).mp hbd
    rwa [add_sub_cancel_nat hd one_isNat] at h2
  have hgap_le_b1 : XXREAL_0.le gap (XCMPLX_0.sub b FUNCT_3.one) := by
    have h1 : XXREAL_0.le (∅ : TarskiSet.{u}) a := NAT_1.th2 ha
    have h2 := (XREAL_1.th6 (nat_isReal zero_isNat) (nat_isReal ha) (nat_isReal hgap)).mp h1
    rw [zero_add_nat hgap, add_comm_nat ha hgap, sub_add_cancel_nat hb1 ha] at h2
    exact h2
  have hgap_le_d : XXREAL_0.le gap d := le_trans_nat hgap hb1 hd hgap_le_b1 hb1_le_d
  have hL : ORDINAL1.isNatural L := nat_sub_isNat hd hgap hgap_le_d
  have ha_le_L : XXREAL_0.le a L := by
    have h1 : XCMPLX_0.add a gap = XCMPLX_0.sub b FUNCT_3.one := by
      rw [add_comm_nat ha hgap, sub_add_cancel_nat hb1 ha]
    have h2 := (XREAL_1.th9 (nat_isReal hb1) (nat_isReal hd) (nat_isReal hgap)).mp hb1_le_d
    rwa [← h1, add_sub_cancel_nat ha hgap] at h2
  obtain ⟨g, hgf, hgdom, hgval⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg L)
    (fun k => if XXREAL_0.le k a then k else XCMPLX_0.add k gap)
  have hg_fs : FINSEQ_1.isFinSequence g := ⟨hgf, L, hL, hgdom⟩
  have hg_len : FINSEQ_1.len g = L := by
    have h := FINSEQ_1.def3 hg_fs
    rw [hgdom] at h
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) hL h
  have hX_sub : X ⊆ FINSEQ_1.Seg d := fun _ hx => (AXIOMS.sep_iff _ _ _).mp hx |>.1
  have hg_rng : RELAT_1.rng g = X := by
    apply eq_of_mem; intro y
    constructor
    · intro hy
      obtain ⟨k, hkd, hky⟩ := (FUNCT_1.def3 hgf.2).mp hy
      have hk : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k (hgdom ▸ hkd)
      have ⟨h1k, hkL⟩ := (FINSEQ_1.th1 hk).mp (hgdom ▸ hkd)
      rw [hgval k (hgdom ▸ hkd)] at hky
      rw [hky]
      by_cases hka : XXREAL_0.le k a
      · rw [ite_eq_left hka]
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨(FINSEQ_1.th1 hk).mpr ⟨h1k,
          le_trans_nat hk ha hd hka (le_trans_nat ha hb1 hd ha_le_b1 hb1_le_d)⟩, Or.inl hka⟩
      · rw [ite_eq_right hka]
        have haltk : XXREAL_0.lt a k :=
          ⟨(XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal ha)).resolve_left hka,
           fun h => hka (h ▸ XXREAL_0.le_refl (nat_isExtReal ha))⟩
        have ha1lek : XXREAL_0.le (XCMPLX_0.add a FUNCT_3.one) k := (add_one_le_iff_lt ha hk).mpr haltk
        have hb_le_kgap : XXREAL_0.le b (XCMPLX_0.add k gap) := by
          have h1 := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural ha one_isNat)) (nat_isReal hk) (nat_isReal hgap)).mp ha1lek
          have h2 : XCMPLX_0.add (XCMPLX_0.add a FUNCT_3.one) gap = b := by
            rw [add_assoc_nat ha one_isNat hgap, add_comm_nat one_isNat hgap, ← add_assoc_nat ha hgap one_isNat,
                add_comm_nat ha hgap, sub_add_cancel_nat hb1 ha, sub_add_cancel_nat hb one_isNat]
          rwa [h2] at h1
        have hkgap_le_d : XXREAL_0.le (XCMPLX_0.add k gap) d := by
          have h1 := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hL) (nat_isReal hgap)).mp hkL
          rwa [sub_add_cancel_nat hd hgap] at h1
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨(FINSEQ_1.th1 (NAT_1.add_isNatural hk hgap)).mpr
          ⟨le_trans_nat one_isNat hb (NAT_1.add_isNatural hk hgap) h1b hb_le_kgap, hkgap_le_d⟩, Or.inr hb_le_kgap⟩
    · intro hy
      have ⟨hyd, hycond⟩ := (AXIOMS.sep_iff _ _ _).mp hy
      have hyn : ORDINAL1.isNatural y := FINSEQ_1.seg_subset_NAT _ y hyd
      have ⟨h1y, hyd_le⟩ := (FINSEQ_1.th1 hyn).mp hyd
      rcases hycond with hya | hby
      · have hyL : XXREAL_0.le y L := le_trans_nat hyn ha hL hya ha_le_L
        have hydom : y ∈ RELAT_1.dom g := hgdom.symm ▸ (FINSEQ_1.th1 hyn).mpr ⟨h1y, hyL⟩
        exact (FUNCT_1.def3 hgf.2).mpr ⟨y, hydom, by rw [hgval y (hgdom ▸ hydom), ite_eq_left hya]⟩
      · have hb1_le_b : XXREAL_0.le (XCMPLX_0.sub b FUNCT_3.one) b := by
          have h := NAT_1.th11 hb1 one_isNat; rwa [sub_add_cancel_nat hb one_isNat] at h
        have hgap_le_y : XXREAL_0.le gap y :=
          le_trans_nat hgap hb hyn (le_trans_nat hgap hb1 hb hgap_le_b1 hb1_le_b) hby
        let k := XCMPLX_0.sub y gap
        have hk : ORDINAL1.isNatural k := nat_sub_isNat hyn hgap hgap_le_y
        have haltk : XXREAL_0.lt a k := by
          have h1 : XCMPLX_0.add (XCMPLX_0.add a FUNCT_3.one) gap = b := by
            rw [add_assoc_nat ha one_isNat hgap, add_comm_nat one_isNat hgap, ← add_assoc_nat ha hgap one_isNat,
                add_comm_nat ha hgap, sub_add_cancel_nat hb1 ha, sub_add_cancel_nat hb one_isNat]
          have h2 := (XREAL_1.th9 (nat_isReal hb) (nat_isReal hyn) (nat_isReal hgap)).mp hby
          rw [← h1, add_sub_cancel_nat (NAT_1.add_isNatural ha one_isNat) hgap] at h2
          exact (add_one_le_iff_lt ha hk).mp h2
        have h1k : XXREAL_0.le FUNCT_3.one k := by
          have h0ltk : XXREAL_0.lt (∅ : TarskiSet.{u}) k := le_lt_trans_nat zero_isNat ha hk (NAT_1.th2 ha) haltk
          have h1 := (add_one_le_iff_lt zero_isNat hk).mpr h0ltk
          rwa [zero_add_nat one_isNat] at h1
        have hkL : XXREAL_0.le k L := (XREAL_1.th9 (nat_isReal hyn) (nat_isReal hd) (nat_isReal hgap)).mp hyd_le
        have hkdom : k ∈ RELAT_1.dom g := hgdom.symm ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, hkL⟩
        have hnotka : ¬ XXREAL_0.le k a := fun h => haltk.2 (XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hk) haltk.1 h)
        exact (FUNCT_1.def3 hgf.2).mpr ⟨k, hkdom, by rw [hgval k (hgdom ▸ hkdom), ite_eq_right hnotka, sub_add_cancel_nat hyn hgap]⟩
  have hg_of_nat : FINSEQ_1.isFinSequenceOf NUMBERS.NAT g :=
    ⟨hg_fs, fun z hz => by
      have hzX : z ∈ X := by rwa [← hg_rng]
      exact (ORDINAL1.def12 z).mp (FINSEQ_1.seg_subset_NAT _ z (hX_sub z hzX))⟩
  have hg_inc : ∀ l m k1 k2, ORDINAL1.isNatural l → ORDINAL1.isNatural m →
      ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
      XXREAL_0.le FUNCT_3.one l → XXREAL_0.lt l m → XXREAL_0.le m (FINSEQ_1.len g) →
      k1 = FUNCT_1.apply g l → k2 = FUNCT_1.apply g m → XXREAL_0.lt k1 k2 := by
    intro l m k1 k2 hl hm _ _ h1l hlm hml hk1e hk2e
    rw [hg_len] at hml
    have hld : l ∈ RELAT_1.dom g := hgdom.symm ▸ (FINSEQ_1.th1 hl).mpr ⟨h1l, le_trans_nat hl hm hL hlm.1 hml⟩
    have hmd : m ∈ RELAT_1.dom g := hgdom.symm ▸ (FINSEQ_1.th1 hm).mpr ⟨le_trans_nat one_isNat hl hm h1l hlm.1, hml⟩
    rw [hgval l (hgdom ▸ hld)] at hk1e
    rw [hgval m (hgdom ▸ hmd)] at hk2e
    rw [hk1e, hk2e]
    by_cases hla : XXREAL_0.le l a
    · rw [ite_eq_left hla]
      by_cases hma : XXREAL_0.le m a
      · rw [ite_eq_left hma]; exact hlm
      · rw [ite_eq_right hma]
        exact lt_le_trans_nat hl hm (NAT_1.add_isNatural hm hgap) hlm (NAT_1.th11 hm hgap)
    · rw [ite_eq_right hla]
      have hma : ¬ XXREAL_0.le m a := fun h => hla (le_trans_nat hl hm ha hlm.1 h)
      rw [ite_eq_right hma]
      exact add_lt_add_right_nat hl hm hgap hlm
  have hsgm_eq : FINSEQ_1.Sgm X = g :=
    (FINSEQ_1.def13_unique ⟨d, hd, hX_sub⟩ hg_of_nat hg_rng hg_inc).symm
  refine ⟨hgap, hL, by rw [hsgm_eq, hg_len], fun k hk h1k hkL => ?_⟩
  rw [hsgm_eq, hgval k ((FINSEQ_1.th1 hk).mpr ⟨h1k, hkL⟩)]

/-- `GRAPH_2:48` (`Th48`) — a non-simple chain contains a strictly shorter subchain with the same endpoints. -/
theorem th48 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {c vs : TarskiSet.{u}} (hc : GRAPH_1.isChain G c) (hnots : ¬ isSimple G c)
    (hvs : isVertexSeqOf G vs c) :
    ∃ fc fvs c1 vs1,
      fc ⊆ c ∧ fvs ⊆ vs ∧
      GRAPH_1.isChain G c1 ∧
      XXREAL_0.lt (FINSEQ_1.len c1) (FINSEQ_1.len c) ∧
      isVertexSeqOf G vs1 c1 ∧
      XXREAL_0.lt (FINSEQ_1.len vs1) (FINSEQ_1.len vs) ∧
      FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply vs1 FUNCT_3.one ∧
      FUNCT_1.apply vs (FINSEQ_1.len vs) = FUNCT_1.apply vs1 (FINSEQ_1.len vs1) ∧
      FINSEQ_1.Seq fc = c1 ∧ FINSEQ_1.Seq fvs = vs1 := by
  have hbad : ∃ n m, ORDINAL1.isNatural n ∧ ORDINAL1.isNatural m ∧
      XXREAL_0.le FUNCT_3.one n ∧ XXREAL_0.lt n m ∧ XXREAL_0.le m (FINSEQ_1.len vs) ∧
      FUNCT_1.apply vs n = FUNCT_1.apply vs m ∧
      (n ≠ FUNCT_3.one ∨ m ≠ FINSEQ_1.len vs) :=
    Classical.byContradiction fun hall => hnots
      ⟨hc, vs, hvs, fun n m hn hm h1n hnm hml heq =>
        Classical.byContradiction fun hne =>
          hall ⟨n, m, hn, hm, h1n, hnm, hml, heq,
            by by_cases h1 : n = FUNCT_3.one
               · exact Or.inr fun h2 => hne ⟨h1, h2⟩
               · exact Or.inl h1⟩⟩
  obtain ⟨n, m, hn, hm, h1n, hnm, hmlvs, hvseq, _⟩ := hbad
  have hlc : ORDINAL1.isNatural (FINSEQ_1.len c) := FINSEQ_1.len_isNatural hc.1
  have hlvs : ORDINAL1.isNatural (FINSEQ_1.len vs) := FINSEQ_1.len_isNatural hvs.1.1
  have hlv_eq : FINSEQ_1.len vs = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one := hvs.2.1
  let n1 := XCMPLX_0.sub n FUNCT_3.one
  have hn1 : ORDINAL1.isNatural n1 := nat_sub_isNat hn one_isNat h1n
  have hn1_lt_m : XXREAL_0.lt n1 m :=
    lt_le_trans_nat hn1 hn hm
      ((add_one_le_iff_lt hn1 hn).mp ((sub_add_cancel_nat hn one_isNat).symm ▸ XXREAL_0.le_refl (nat_isExtReal hn)))
      hnm.1
  let Xc := AXIOMS.sep (FINSEQ_1.Seg (FINSEQ_1.len c)) (fun k => XXREAL_0.le k n1 ∨ XXREAL_0.le m k)
  let Xv := AXIOMS.sep (FINSEQ_1.Seg (FINSEQ_1.len vs)) (fun k => XXREAL_0.le k n ∨ XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) k)
  have hSc := sgm_split_seg hn1 hm hlc hn1_lt_m (hlv_eq ▸ hmlvs)
  have hSv := sgm_split_seg hn (NAT_1.add_isNatural hm one_isNat) hlvs
    (lt_le_trans_nat hn hm (NAT_1.add_isNatural hm one_isNat) hnm (NAT_1.th11 hm one_isNat))
    ((XREAL_1.th6 (nat_isReal hm) (nat_isReal hlvs) (nat_isReal one_isNat)).mp hmlvs)
  have hgap_eq_c : XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1 = XCMPLX_0.sub m n := by
    have h1 : XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) n = m := by
      have hm1 : ORDINAL1.isNatural (XCMPLX_0.sub m FUNCT_3.one) :=
        nat_sub_isNat hm one_isNat (le_trans_nat one_isNat hn hm h1n hnm.1)
      have hgc : ORDINAL1.isNatural (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) := hSc.1
      calc XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) n
          = XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) (XCMPLX_0.add n1 FUNCT_3.one) := by
            rw [sub_add_cancel_nat hn one_isNat]
        _ = XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) n1) FUNCT_3.one :=
            (add_assoc_nat hgc hn1 one_isNat).symm
        _ = XCMPLX_0.add (XCMPLX_0.sub m FUNCT_3.one) FUNCT_3.one := by rw [sub_add_cancel_nat hm1 hn1]
        _ = m := sub_add_cancel_nat hm one_isNat
    calc XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1
        = XCMPLX_0.sub (XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub m FUNCT_3.one) n1) n) n := (add_sub_cancel_nat hSc.1 hn).symm
      _ = XCMPLX_0.sub m n := by rw [h1]
  have hgap_eq_v : XCMPLX_0.sub (XCMPLX_0.sub (XCMPLX_0.add m FUNCT_3.one) FUNCT_3.one) n = XCMPLX_0.sub m n := by
    rw [add_sub_cancel_nat hm one_isNat]
  let gap := XCMPLX_0.sub m n
  have hgap : ORDINAL1.isNatural gap := by unfold gap; rw [← hgap_eq_v]; exact hSv.1
  have hgap_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) gap := by
    have h1 := sub_lt_sub_right_nat hn hm hn (XXREAL_0.le_refl (nat_isExtReal hn)) hnm
    have h0 : XCMPLX_0.sub n n = ∅ := by calc XCMPLX_0.sub n n = XCMPLX_0.sub (XCMPLX_0.add ∅ n) n := by rw [zero_add_nat hn]
      _ = ∅ := add_sub_cancel_nat zero_isNat hn
    rw [h0] at h1
    exact h1
  let fc := RELAT_1.restrict c Xc
  let fvs := RELAT_1.restrict vs Xv
  let c1 := FINSEQ_1.Seq fc
  let vs1 := FINSEQ_1.Seq fvs
  have hfc_sub : fc ⊆ c := RELAT_1.th59
  have hfvs_sub : fvs ⊆ vs := RELAT_1.th59
  have hXc_sub_dom : Xc ⊆ RELAT_1.dom c := fun _ hx => (FINSEQ_1.def3 hc.1).symm ▸ ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hXv_sub_dom : Xv ⊆ RELAT_1.dom vs := fun _ hx => (FINSEQ_1.def3 hvs.1.1).symm ▸ ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hdom_fc : RELAT_1.dom fc = Xc := by
    rw [RELAT_1.th61 (R := c) (X := Xc)]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hXc_sub_dom
  have hdom_fvs : RELAT_1.dom fvs = Xv := by
    rw [RELAT_1.th61 (R := vs) (X := Xv)]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hXv_sub_dom
  have hfc_fsub : FINSEQ_1.isFinSubsequence fc := subset_isFinSubsequence hc.1 hfc_sub
  have hfvs_fsub : FINSEQ_1.isFinSubsequence fvs := subset_isFinSubsequence hvs.1.1 hfvs_sub
  have hc1_fs : FINSEQ_1.isFinSequence c1 := FINSEQ_1.seq_isFinSequence hfc_fsub
  have hvs1_fs : FINSEQ_1.isFinSequence vs1 := FINSEQ_1.seq_isFinSequence hfvs_fsub
  have hSgm_c_spec := FINSEQ_1.def13 (X := Xc) ⟨FINSEQ_1.len c, hlc, fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1⟩
  have hSgm_v_spec := FINSEQ_1.def13 (X := Xv) ⟨FINSEQ_1.len vs, hlvs, fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1⟩
  have hdom_c1 : RELAT_1.dom c1 = RELAT_1.dom (FINSEQ_1.Sgm Xc) := by
    unfold c1 FINSEQ_1.Seq
    rw [hdom_fc]
    exact RELAT_1.th27 (fun x hx => by rw [hdom_fc, ← hSgm_c_spec.2.1]; exact hx)
  have hdom_vs1 : RELAT_1.dom vs1 = RELAT_1.dom (FINSEQ_1.Sgm Xv) := by
    unfold vs1 FINSEQ_1.Seq
    rw [hdom_fvs]
    exact RELAT_1.th27 (fun x hx => by rw [hdom_fvs, ← hSgm_v_spec.2.1]; exact hx)
  have hLc_nat : ORDINAL1.isNatural (XCMPLX_0.sub (FINSEQ_1.len c) gap) := by
    unfold gap; rw [← hgap_eq_c]; exact hSc.2.1
  have hLv_nat : ORDINAL1.isNatural (XCMPLX_0.sub (FINSEQ_1.len vs) gap) := by
    unfold gap; rw [← hgap_eq_v]; exact hSv.2.1
  have hlen_c1 : FINSEQ_1.len c1 = XCMPLX_0.sub (FINSEQ_1.len c) gap := by
    have h1 := FINSEQ_1.def3 hc1_fs
    rw [hdom_c1, ← FINSEQ_1.def3 hSgm_c_spec.1.1, hSc.2.2.1, hgap_eq_c] at h1
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hc1_fs) hLc_nat h1
  have hlen_vs1 : FINSEQ_1.len vs1 = XCMPLX_0.sub (FINSEQ_1.len vs) gap := by
    have h1 := FINSEQ_1.def3 hvs1_fs
    rw [hdom_vs1, ← FINSEQ_1.def3 hSgm_v_spec.1.1, hSv.2.2.1, hgap_eq_v] at h1
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hvs1_fs) hLv_nat h1
  have hlc1 : ORDINAL1.isNatural (FINSEQ_1.len c1) := FINSEQ_1.len_isNatural hc1_fs
  have hlv1 : ORDINAL1.isNatural (FINSEQ_1.len vs1) := FINSEQ_1.len_isNatural hvs1_fs
  have hlen_vs1_eq : FINSEQ_1.len vs1 = XCMPLX_0.add (FINSEQ_1.len c1) FUNCT_3.one := by
    rw [hlen_vs1, hlen_c1, hlv_eq]
    have h1 : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub (FINSEQ_1.len c) gap) FUNCT_3.one) gap =
              XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one := by
      rw [add_assoc_nat hLc_nat one_isNat hgap, add_comm_nat one_isNat hgap,
          ← add_assoc_nat hLc_nat hgap one_isNat, sub_add_cancel_nat hlc hgap]
    rw [← h1, add_sub_cancel_nat (NAT_1.add_isNatural hLc_nat one_isNat) hgap]
  have hc1_lt : XXREAL_0.lt (FINSEQ_1.len c1) (FINSEQ_1.len c) := by
    have h1 := add_lt_add_right_nat zero_isNat hgap hlc1 hgap_pos
    rw [zero_add_nat hlc1, add_comm_nat hgap hlc1, hlen_c1, sub_add_cancel_nat hlc hgap, ← hlen_c1] at h1
    exact h1
  have hvs1_lt : XXREAL_0.lt (FINSEQ_1.len vs1) (FINSEQ_1.len vs) := by
    rw [hlen_vs1_eq, hlv_eq]
    exact add_lt_add_right_nat hlc1 hlc one_isNat hc1_lt
  have hc1_val : ∀ k, ORDINAL1.isNatural k → XXREAL_0.le FUNCT_3.one k → XXREAL_0.le k (FINSEQ_1.len c1) →
      FUNCT_1.apply c1 k = FUNCT_1.apply c (if XXREAL_0.le k n1 then k else XCMPLX_0.add k gap) := by
    intro k hk h1k hkl
    have hkdc1 : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Xc) := by
      rw [← FINSEQ_1.def3 hSgm_c_spec.1.1, hSc.2.2.1, hgap_eq_c, ← hlen_c1]
      exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
    have hsgk : FUNCT_1.apply (FINSEQ_1.Sgm Xc) k = if XXREAL_0.le k n1 then k else XCMPLX_0.add k gap := by
      have h := hSc.2.2.2 k hk h1k (by rwa [hgap_eq_c, ← hlen_c1])
      rwa [hgap_eq_c] at h
    have hsgmem : FUNCT_1.apply (FINSEQ_1.Sgm Xc) k ∈ Xc :=
      (by have hr := (FUNCT_1.def3 hSgm_c_spec.1.1.1.2).mpr ⟨k, hkdc1, rfl⟩; rw [hSgm_c_spec.2.1] at hr; exact hr)
    unfold c1 FINSEQ_1.Seq
    rw [hdom_fc, FUNCT_1.th13 hSgm_c_spec.1.1.1.2 hfc_fsub.1.2 hkdc1,
        FUNCT_1.th49 hc.1.1.2 hsgmem, hsgk]
  have hvs1_val : ∀ k, ORDINAL1.isNatural k → XXREAL_0.le FUNCT_3.one k → XXREAL_0.le k (FINSEQ_1.len vs1) →
      FUNCT_1.apply vs1 k = FUNCT_1.apply vs (if XXREAL_0.le k n then k else XCMPLX_0.add k gap) := by
    intro k hk h1k hkl
    have hkdv1 : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Xv) := by
      rw [← FINSEQ_1.def3 hSgm_v_spec.1.1, hSv.2.2.1, hgap_eq_v, ← hlen_vs1]
      exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
    have hsgk : FUNCT_1.apply (FINSEQ_1.Sgm Xv) k = if XXREAL_0.le k n then k else XCMPLX_0.add k gap := by
      have h := hSv.2.2.2 k hk h1k (by rwa [hgap_eq_v, ← hlen_vs1])
      rwa [hgap_eq_v] at h
    have hsgmem : FUNCT_1.apply (FINSEQ_1.Sgm Xv) k ∈ Xv :=
      (by have hr := (FUNCT_1.def3 hSgm_v_spec.1.1.1.2).mpr ⟨k, hkdv1, rfl⟩; rw [hSgm_v_spec.2.1] at hr; exact hr)
    unfold vs1 FINSEQ_1.Seq
    rw [hdom_fvs, FUNCT_1.th13 hSgm_v_spec.1.1.1.2 hfvs_fsub.1.2 hkdv1,
        FUNCT_1.th49 hvs.1.1.1.2 hsgmem, hsgk]
  have hvs1_of : FINSEQ_1.isFinSequenceOf G.carrier vs1 := by
    refine ⟨hvs1_fs, fun y hy => ?_⟩
    obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hvs1_fs.1.2).mp hy
    have hk := FINSEQ_1.seg_subset_NAT _ k ((FINSEQ_1.def3 hvs1_fs) ▸ hkd)
    have ⟨h1k, hkl⟩ := (FINSEQ_1.th1 hk).mp ((FINSEQ_1.def3 hvs1_fs) ▸ hkd)
    rw [hvs1_val k hk h1k hkl]
    have hsgmem : FUNCT_1.apply (FINSEQ_1.Sgm Xv) k ∈ Xv := by
      have hkdv1 : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Xv) := hdom_vs1 ▸ hkd
      exact (by have hr := (FUNCT_1.def3 hSgm_v_spec.1.1.1.2).mpr ⟨k, hkdv1, rfl⟩; rw [hSgm_v_spec.2.1] at hr; exact hr)
    have hsgk : FUNCT_1.apply (FINSEQ_1.Sgm Xv) k = if XXREAL_0.le k n then k else XCMPLX_0.add k gap := by
      have h := hSv.2.2.2 k hk h1k (by rwa [hgap_eq_v, ← hlen_vs1])
      rwa [hgap_eq_v] at h
    rw [← hsgk]
    exact hvs.1.2 _ ((FUNCT_1.def3 hvs.1.1.1.2).mpr ⟨_, hXv_sub_dom _ hsgmem, rfl⟩)
  have hvs1_vseq : isVertexSeqOf G vs1 c1 := by
    refine ⟨hvs1_of, hlen_vs1_eq, fun k hk h1k hklc1 => ?_⟩
    have hk_le_v1 : XXREAL_0.le k (FINSEQ_1.len vs1) :=
      hlen_vs1_eq.symm ▸ le_trans_nat hk hlc1 (NAT_1.add_isNatural hlc1 one_isNat) hklc1 (NAT_1.th11 hlc1 one_isNat)
    have hk1_le_v1 : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len vs1) :=
      hlen_vs1_eq.symm ▸ (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlc1) (nat_isReal one_isNat)).mp hklc1
    have h1k1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) :=
      add_comm_nat one_isNat hk ▸ NAT_1.th11 one_isNat hk
    rw [hc1_val k hk h1k hklc1, hvs1_val k hk h1k hk_le_v1,
        hvs1_val (XCMPLX_0.add k FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat) h1k1 hk1_le_v1]
    by_cases hkn1 : XXREAL_0.le k n1
    · have hkn : XXREAL_0.le k n := le_trans_nat hk hn1 hn hkn1
        ((sub_add_cancel_nat hn one_isNat).symm ▸ NAT_1.th11 hn1 one_isNat)
      have hk1n : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) n := by
        have h := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hn1) (nat_isReal one_isNat)).mp hkn1
        rwa [sub_add_cancel_nat hn one_isNat] at h
      rw [ite_eq_left hkn1, ite_eq_left hkn, ite_eq_left hk1n]
      have hklc : XXREAL_0.le k (FINSEQ_1.len c) := le_trans_nat hk hlc1 hlc hklc1 hc1_lt.1
      exact hvs.2.2 k hk h1k hklc
    · rw [ite_eq_right hkn1]
      have hn1ltk : XXREAL_0.lt n1 k :=
        ⟨(XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal hn1)).resolve_left hkn1,
         fun h => hkn1 (h ▸ XXREAL_0.le_refl (nat_isExtReal hn1))⟩
      have hnlek : XXREAL_0.le n k := by
        have h := (add_one_le_iff_lt hn1 hk).mpr hn1ltk
        rwa [sub_add_cancel_nat hn one_isNat] at h
      have hnotk1n : ¬ XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) n := fun h => by
        have hklt : XXREAL_0.lt k n := (add_one_le_iff_lt hk hn).mp h
        exact hklt.2 (XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal hn) hklt.1 hnlek)
      rw [ite_eq_right hnotk1n]
      have hkgap_le_c : XXREAL_0.le (XCMPLX_0.add k gap) (FINSEQ_1.len c) := by
        have h := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlc1) (nat_isReal hgap)).mp hklc1
        rwa [hlen_c1, sub_add_cancel_nat hlc hgap] at h
      have h1kgap : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k gap) :=
        le_trans_nat one_isNat hk (NAT_1.add_isNatural hk hgap) h1k (NAT_1.th11 hk hgap)
      have hj := hvs.2.2 (XCMPLX_0.add k gap) (NAT_1.add_isNatural hk hgap) h1kgap hkgap_le_c
      have hadd_eq : XCMPLX_0.add (XCMPLX_0.add k FUNCT_3.one) gap =
                     XCMPLX_0.add (XCMPLX_0.add k gap) FUNCT_3.one := by
        rw [add_assoc_nat hk one_isNat hgap, add_comm_nat one_isNat hgap, ← add_assoc_nat hk hgap one_isNat]
      rw [hadd_eq]
      by_cases hkn : XXREAL_0.le k n
      · rw [ite_eq_left hkn]
        have hkeqn : k = n := XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal hn) hkn hnlek
        rw [hkeqn, add_comm_nat hn hgap, sub_add_cancel_nat hm hn, hvseq]
        have hkeqn' : XCMPLX_0.add k gap = m := by rw [hkeqn, add_comm_nat hn hgap, sub_add_cancel_nat hm hn]
        rwa [hkeqn'] at hj
      · rw [ite_eq_right hkn]; exact hj
  have hc1_edges : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len c1) → FUNCT_1.apply c1 k ∈ G.carrier' := by
    intro k hk
    have hkn := FINSEQ_1.seg_subset_NAT _ k hk
    have ⟨h1k, hkl⟩ := (FINSEQ_1.th1 hkn).mp hk
    rw [hc1_val k hkn h1k hkl]
    have hsgmem : FUNCT_1.apply (FINSEQ_1.Sgm Xc) k ∈ Xc := by
      have hkdc1 : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Xc) := by
        rw [← FINSEQ_1.def3 hSgm_c_spec.1.1, hSc.2.2.1, hgap_eq_c, ← hlen_c1]; exact hk
      exact (by have hr := (FUNCT_1.def3 hSgm_c_spec.1.1.1.2).mpr ⟨k, hkdc1, rfl⟩; rw [hSgm_c_spec.2.1] at hr; exact hr)
    have hsgk : FUNCT_1.apply (FINSEQ_1.Sgm Xc) k = if XXREAL_0.le k n1 then k else XCMPLX_0.add k gap := by
      have h := hSc.2.2.2 k hkn h1k (by rwa [hgap_eq_c, ← hlen_c1])
      rwa [hgap_eq_c] at h
    rw [← hsgk]
    exact hc.2.1 _ ((AXIOMS.sep_iff _ _ _).mp hsgmem).1
  have hc1_chain : GRAPH_1.isChain G c1 := isChain_of_vertexSeq hG hc1_fs hc1_edges hvs1_vseq
  have h1_le_v1 : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len vs1) := by
    rw [hlen_vs1_eq, add_comm_nat hlc1 one_isNat]; exact NAT_1.th11 one_isNat hlc1
  have hv1_start : FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply vs1 FUNCT_3.one := by
    rw [hvs1_val FUNCT_3.one one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1_le_v1, ite_eq_left h1n]
  have hv1_end : FUNCT_1.apply vs (FINSEQ_1.len vs) = FUNCT_1.apply vs1 (FINSEQ_1.len vs1) := by
    rw [hvs1_val (FINSEQ_1.len vs1) hlv1 h1_le_v1 (XXREAL_0.le_refl (nat_isExtReal hlv1))]
    by_cases hlv1n : XXREAL_0.le (FINSEQ_1.len vs1) n
    · rw [ite_eq_left hlv1n]
      have hle_m : XXREAL_0.le (FINSEQ_1.len vs) m := by
        have h1 := (XREAL_1.th6 (nat_isReal hlv1) (nat_isReal hn) (nat_isReal hgap)).mp hlv1n
        rwa [hlen_vs1, sub_add_cancel_nat hlvs hgap, add_comm_nat hn hgap, sub_add_cancel_nat hm hn] at h1
      have hmeq : m = FINSEQ_1.len vs := XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal hlvs) hmlvs hle_m
      have hlv1eq : FINSEQ_1.len vs1 = n := by
        rw [hlen_vs1, ← hmeq]
        have h1 : XCMPLX_0.add n gap = m := by rw [add_comm_nat hn hgap, sub_add_cancel_nat hm hn]
        rw [← h1, add_sub_cancel_nat hn hgap]
      rw [hlv1eq, hvseq, hmeq]
    · rw [ite_eq_right hlv1n, hlen_vs1, sub_add_cancel_nat hlvs hgap]
  exact ⟨fc, fvs, c1, vs1, hfc_sub, hfvs_sub, hc1_chain, hc1_lt, hvs1_vseq, hvs1_lt, hv1_start, hv1_end, rfl, rfl⟩

/-- `GRAPH_2:49` (`Th49`) — every chain contains a simple subchain with the same endpoints. -/
theorem th49 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {c vs : TarskiSet.{u}} (hc : GRAPH_1.isChain G c) (hvs : isVertexSeqOf G vs c) :
    ∃ fc fvs sc vs1,
      fc ⊆ c ∧ fvs ⊆ vs ∧
      isSimple G sc ∧
      FINSEQ_1.Seq fc = sc ∧ FINSEQ_1.Seq fvs = vs1 ∧
      isVertexSeqOf G vs1 sc ∧
      FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply vs1 FUNCT_3.one ∧
      FUNCT_1.apply vs (FINSEQ_1.len vs) = FUNCT_1.apply vs1 (FINSEQ_1.len vs1) := by
  by_cases hs : isSimple G c
  · exact ⟨c, vs, c, vs, th26 c, th26 vs, hs,
      FINSEQ_3.th116 hc.1, FINSEQ_3.th116 hvs.1.1, hvs, rfl, rfl⟩
  · let P : TarskiSet.{u} → Prop := fun k =>
      ∃ fc fvs c1 vs1, fc ⊆ c ∧ fvs ⊆ vs ∧ GRAPH_1.isChain G c1 ∧
        FINSEQ_1.Seq fc = c1 ∧ FINSEQ_1.Seq fvs = vs1 ∧
        isVertexSeqOf G vs1 c1 ∧
        FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply vs1 FUNCT_3.one ∧
        FUNCT_1.apply vs (FINSEQ_1.len vs) = FUNCT_1.apply vs1 (FINSEQ_1.len vs1) ∧
        FINSEQ_1.len c1 = k ∧ ¬ isSimple G c1
    have hP0 : ∃ k, ORDINAL1.isNatural k ∧ P k :=
      ⟨FINSEQ_1.len c, FINSEQ_1.len_isNatural hc.1,
       c, vs, c, vs, th26 c, th26 vs, hc,
       FINSEQ_3.th116 hc.1, FINSEQ_3.th116 hvs.1.1, hvs, rfl, rfl, rfl, hs⟩
    obtain ⟨k, _, ⟨fc, fvs, c1, vs1, hfc, hfvs, hc1, hseqc, hseqv, hvs1, hst, hend, hlk, hns1⟩, hmin⟩ :=
      NAT_1.sch_Min P hP0
    obtain ⟨fc1, fvs1, c2, vs2, hfc1, hfvs1, hc2, hltc2, hvs2, _, hst2, hend2, hseqc2, hseqv2⟩ :=
      th48 hG hc1 hns1 hvs1
    let fc' := RELAT_1.restrict fc (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fc)) (RELAT_1.dom fc1)))
    let fvs' := RELAT_1.restrict fvs (RELAT_1.rng (RELAT_1.restrict (FINSEQ_1.Sgm (RELAT_1.dom fvs)) (RELAT_1.dom fvs1)))
    have hfc'_sub : fc' ⊆ c := th27 hfc
    have hfvs'_sub : fvs' ⊆ vs := th27 hfvs
    have hseq_fc' : FINSEQ_1.Seq fc' = c2 := th28 hc.1 hfc hseqc hfc1 hseqc2 rfl
    have hseq_fvs' : FINSEQ_1.Seq fvs' = vs2 := th28 hvs.1.1 hfvs hseqv hfvs1 hseqv2 rfl
    by_cases hs2 : isSimple G c2
    · exact ⟨fc', fvs', c2, vs2, hfc'_sub, hfvs'_sub, hs2, hseq_fc', hseq_fvs', hvs2,
        hst.trans hst2, hend.trans hend2⟩
    · have hle := hmin (FINSEQ_1.len c2) (FINSEQ_1.len_isNatural hc2.1)
        ⟨fc', fvs', c2, vs2, hfc'_sub, hfvs'_sub, hc2, hseq_fc', hseq_fvs', hvs2,
         hst.trans hst2, hend.trans hend2, rfl, hs2⟩
      rw [← hlk] at hle
      exact (hltc2.2 (XXREAL_0.th1 (nat_isExtReal (FINSEQ_1.len_isNatural hc2.1))
        (nat_isExtReal (FINSEQ_1.len_isNatural hc1.1)) hltc2.1 hle)).elim

/-- Cluster registration: `cluster empty -> one-to-one for Chain of G`. -/
theorem empty_isPath {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    GRAPH_1.isPath G (∅ : TarskiSet.{u}) :=
  ⟨empty_isChain hG, fun x _ hx _ _ => (not_mem_empty x (RELAT_1.th38.1.symm ▸ hx)).elim⟩

/-- `GRAPH_2:50` (`Th50`) — `p is Path of G → p|Seg n is Path of G`. -/
theorem th50 {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {p n : TarskiSet.{u}} (hp : GRAPH_1.isPath G p) (hn : ORDINAL1.isNatural n) :
    GRAPH_1.isPath G (RELAT_1.restrict p (FINSEQ_1.Seg n)) := by
  refine ⟨GRAPH_1.th4 hG hp.1 hn, ?_⟩
  intro x y hx hy hxy
  have hdx : x ∈ RELAT_1.dom p ∧ x ∈ FINSEQ_1.Seg n :=
    (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 (R := p) (X := FINSEQ_1.Seg n) ▸ hx)
  have hdy : y ∈ RELAT_1.dom p ∧ y ∈ FINSEQ_1.Seg n :=
    (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 (R := p) (X := FINSEQ_1.Seg n) ▸ hy)
  rw [FUNCT_1.th49 hp.1.1.1.2 hdx.2, FUNCT_1.th49 hp.1.1.1.2 hdy.2] at hxy
  exact hp.2 x y hdx.1 hdy.1 hxy

/-- Cluster registration: `cluster simple for Path of G`. -/
theorem exists_simple_Path {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G) :
    ∃ p, GRAPH_1.isPath G p ∧ isSimple G p :=
  ⟨∅, empty_isPath hG, empty_isSimple hG⟩

/-- `GRAPH_2:51` (`Th51`) — `2 < len sc → sc is Path of G`. -/
theorem th51 {G : GRAPH_1.MultiGraphStruct.{u}}
    {sc : TarskiSet.{u}} (hsc : isSimple G sc)
    (h2lt : XXREAL_0.lt CARD_1.num2 (FINSEQ_1.len sc)) :
    GRAPH_1.isPath G sc := by
  refine ⟨hsc.1, ?_⟩
  intro m n hm_dom hn_dom hmn_eq
  refine Classical.byContradiction fun hne => ?_
  have hm := FINSEQ_1.seg_subset_NAT _ m ((FINSEQ_1.def3 hsc.1.1) ▸ hm_dom)
  have hn := FINSEQ_1.seg_subset_NAT _ n ((FINSEQ_1.def3 hsc.1.1) ▸ hn_dom)
  have ⟨h1m, hml⟩ := (FINSEQ_1.th1 hm).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hm_dom)
  have ⟨h1n, hnl⟩ := (FINSEQ_1.th1 hn).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hn_dom)
  have hwlog : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b →
      XXREAL_0.le FUNCT_3.one a → XXREAL_0.lt a b → XXREAL_0.le b (FINSEQ_1.len sc) →
      FUNCT_1.apply sc a = FUNCT_1.apply sc b → False := by
    intro a b ha hb h1a hab hbl heq
    obtain ⟨vs, hvs, hsimp⟩ := hsc.2
    have hlc := FINSEQ_1.len_isNatural hsc.1.1
    have hlv : FINSEQ_1.len vs = XCMPLX_0.add (FINSEQ_1.len sc) FUNCT_3.one := hvs.2.1
    have h1b : XXREAL_0.le FUNCT_3.one b := le_trans_nat one_isNat ha hb h1a hab.1
    have hal : XXREAL_0.le a (FINSEQ_1.len sc) := le_trans_nat ha hb hlc hab.1 hbl
    have hja := hvs.2.2 a ha h1a hal
    have hjb := hvs.2.2 b hb h1b hbl
    rw [heq] at hja
    have hb_le_v : XXREAL_0.le b (FINSEQ_1.len vs) :=
      hlv.symm ▸ le_trans_nat hb hlc (NAT_1.add_isNatural hlc one_isNat) hbl (NAT_1.th11 hlc one_isNat)
    have hb1_le_v : XXREAL_0.le (XCMPLX_0.add b FUNCT_3.one) (FINSEQ_1.len vs) :=
      hlv.symm ▸ (XREAL_1.th6 (nat_isReal hb) (nat_isReal hlc) (nat_isReal one_isNat)).mp hbl
    have ha1_lt_b1 : XXREAL_0.lt (XCMPLX_0.add a FUNCT_3.one) (XCMPLX_0.add b FUNCT_3.one) :=
      add_lt_add_right_nat ha hb one_isNat hab
    have h1_le_a1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add a FUNCT_3.one) :=
      add_comm_nat one_isNat ha ▸ NAT_1.th11 one_isNat ha
    rcases th30 hja hjb with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have ⟨ha1_eq, _⟩ := hsimp (XCMPLX_0.add a FUNCT_3.one) (XCMPLX_0.add b FUNCT_3.one)
        (NAT_1.add_isNatural ha one_isNat) (NAT_1.add_isNatural hb one_isNat)
        h1_le_a1 ha1_lt_b1 hb1_le_v h2
      have h1lta1 : XXREAL_0.lt FUNCT_3.one (XCMPLX_0.add a FUNCT_3.one) := by
        have h0lta : XXREAL_0.lt (∅ : TarskiSet.{u}) a := lt_le_trans_nat zero_isNat one_isNat ha zero_lt_one h1a
        have h := add_lt_add_right_nat zero_isNat ha one_isNat h0lta
        rwa [zero_add_nat one_isNat] at h
      exact h1lta1.2 ha1_eq.symm
    · have ha_lt_b1 : XXREAL_0.lt a (XCMPLX_0.add b FUNCT_3.one) :=
        lt_le_trans_nat ha hb (NAT_1.add_isNatural hb one_isNat) hab (NAT_1.th11 hb one_isNat)
      have ⟨ha1, hb1_eq⟩ := hsimp a (XCMPLX_0.add b FUNCT_3.one) ha (NAT_1.add_isNatural hb one_isNat)
        h1a ha_lt_b1 hb1_le_v h1
      have hbeq : b = FINSEQ_1.len sc := by
        rw [hlv] at hb1_eq
        have h := congrArg (fun z => XCMPLX_0.sub z FUNCT_3.one) hb1_eq
        rwa [add_sub_cancel_nat hb one_isNat, add_sub_cancel_nat hlc one_isNat] at h
      have h2eq : XCMPLX_0.add a FUNCT_3.one = CARD_1.num2 := by rw [ha1, two_eq_num2]
      have ha1_lt_b : XXREAL_0.lt (XCMPLX_0.add a FUNCT_3.one) b := by rw [h2eq, hbeq]; exact h2lt
      have ⟨h2eq1, _⟩ := hsimp (XCMPLX_0.add a FUNCT_3.one) b (NAT_1.add_isNatural ha one_isNat) hb
        h1_le_a1 ha1_lt_b hb_le_v h2
      have h1lt2 : XXREAL_0.lt FUNCT_3.one CARD_1.num2 := by
        rw [← two_eq_num2]
        exact (add_one_le_iff_lt one_isNat two_isNat).mp (XXREAL_0.le_refl (nat_isExtReal two_isNat))
      exact h1lt2.2 (h2eq ▸ h2eq1).symm
  rcases XXREAL_0.le_connected (nat_isExtReal hm) (nat_isExtReal hn) with hle | hle
  · exact hwlog m n hm hn h1m ⟨hle, hne⟩ hnl hmn_eq
  · exact hwlog n m hn hm h1n ⟨hle, fun h => hne h.symm⟩ hml hmn_eq.symm

/-- `GRAPH_2:52` (`Th52`) — `sc is Path of G ↔ len sc = 0 ∨ len sc = 1 ∨ sc.1 ≠ sc.2`. -/
theorem th52 {G : GRAPH_1.MultiGraphStruct.{u}} {sc : TarskiSet.{u}} (hsc : isSimple G sc) :
    GRAPH_1.isPath G sc ↔
      FINSEQ_1.len sc = ∅ ∨ FINSEQ_1.len sc = FUNCT_3.one ∨
      FUNCT_1.apply sc FUNCT_3.one ≠ FUNCT_1.apply sc CARD_1.num2 := by
  have hlc := FINSEQ_1.len_isNatural hsc.1.1
  constructor
  · intro hp
    by_cases h0 : FINSEQ_1.len sc = ∅
    · exact Or.inl h0
    · by_cases h1 : FINSEQ_1.len sc = FUNCT_3.one
      · exact Or.inr (Or.inl h1)
      · right; right; intro heq
        rcases NAT_1.th6 hlc with hz | ⟨k, hk, hlk⟩
        · exact h0 hz
        · rcases NAT_1.th6 hk with hk0 | ⟨j, hj, hkj⟩
          · exact h1 (by rw [hlk, hk0, zero_add_nat one_isNat])
          · have h2_le : XXREAL_0.le CARD_1.num2 (FINSEQ_1.len sc) := by
              rw [hlk, hkj, ← two_eq_num2]
              have h := (XREAL_1.th6 (nat_isReal zero_isNat) (nat_isReal hj) (nat_isReal one_isNat)).mp (NAT_1.th2 hj)
              rw [zero_add_nat one_isNat] at h
              exact (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal (NAT_1.add_isNatural hj one_isNat)) (nat_isReal one_isNat)).mp h
            have h1_le : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len sc) :=
              le_trans_nat one_isNat (two_eq_num2 ▸ two_isNat) hlc (two_eq_num2 ▸ NAT_1.th11 one_isNat one_isNat) h2_le
            have h1d : FUNCT_3.one ∈ RELAT_1.dom sc :=
              (FINSEQ_1.def3 hsc.1.1).symm ▸ (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1_le⟩
            have h2d : CARD_1.num2 ∈ RELAT_1.dom sc :=
              (FINSEQ_1.def3 hsc.1.1).symm ▸ (FINSEQ_1.th1 (two_eq_num2 ▸ two_isNat)).mpr
                ⟨two_eq_num2 ▸ NAT_1.th11 one_isNat one_isNat, h2_le⟩
            have h1eq2 := hp.2 FUNCT_3.one CARD_1.num2 h1d h2d heq
            have h1lt2 : XXREAL_0.lt FUNCT_3.one CARD_1.num2 := by
              rw [← two_eq_num2]
              exact (add_one_le_iff_lt one_isNat two_isNat).mp (XXREAL_0.le_refl (nat_isExtReal two_isNat))
            exact h1lt2.2 h1eq2
  · intro hcond
    rcases hcond with h0 | h1 | h12
    · refine ⟨hsc.1, fun x _ hx _ _ => ?_⟩
      rw [← FINSEQ_1.def3 hsc.1.1, h0] at hx
      have ⟨h1, h2⟩ := (FINSEQ_1.th1 (FINSEQ_1.seg_subset_NAT _ x hx)).mp hx
      exact (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 (le_trans_nat one_isNat (FINSEQ_1.seg_subset_NAT _ x hx) zero_isNat h1 h2))).elim
    · refine ⟨hsc.1, fun x y hx hy _ => ?_⟩
      have hxn := FINSEQ_1.seg_subset_NAT _ x ((FINSEQ_1.def3 hsc.1.1) ▸ hx)
      have hyn := FINSEQ_1.seg_subset_NAT _ y ((FINSEQ_1.def3 hsc.1.1) ▸ hy)
      have ⟨h1x, hx1⟩ := (FINSEQ_1.th1 hxn).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hx)
      have ⟨h1y, hy1⟩ := (FINSEQ_1.th1 hyn).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hy)
      rw [h1] at hx1 hy1
      exact (XXREAL_0.th1 (nat_isExtReal hxn) (nat_isExtReal one_isNat) hx1 h1x).trans
        (XXREAL_0.th1 (nat_isExtReal hyn) (nat_isExtReal one_isNat) hy1 h1y).symm
    · by_cases h2lt : XXREAL_0.lt CARD_1.num2 (FINSEQ_1.len sc)
      · exact th51 hsc h2lt
      · refine ⟨hsc.1, fun x y hx hy hxy => Classical.byContradiction fun hne => ?_⟩
        have hxn := FINSEQ_1.seg_subset_NAT _ x ((FINSEQ_1.def3 hsc.1.1) ▸ hx)
        have hyn := FINSEQ_1.seg_subset_NAT _ y ((FINSEQ_1.def3 hsc.1.1) ▸ hy)
        have ⟨h1x, hxl⟩ := (FINSEQ_1.th1 hxn).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hx)
        have ⟨h1y, hyl⟩ := (FINSEQ_1.th1 hyn).mp ((FINSEQ_1.def3 hsc.1.1) ▸ hy)
        have hle2 : XXREAL_0.le (FINSEQ_1.len sc) CARD_1.num2 :=
          le_of_not_lt_nat hlc (two_eq_num2 ▸ two_isNat) h2lt
        have hx2 : XXREAL_0.le x CARD_1.num2 := le_trans_nat hxn hlc (two_eq_num2 ▸ two_isNat) hxl hle2
        have hy2 : XXREAL_0.le y CARD_1.num2 := le_trans_nat hyn hlc (two_eq_num2 ▸ two_isNat) hyl hle2
        have h1_or_2 : ∀ z, ORDINAL1.isNatural z → XXREAL_0.le FUNCT_3.one z → XXREAL_0.le z CARD_1.num2 →
            z = FUNCT_3.one ∨ z = CARD_1.num2 := fun z hz h1z hz2 => by
          by_cases hz1 : z = FUNCT_3.one
          · exact Or.inl hz1
          · right
            have h2lez : XXREAL_0.le CARD_1.num2 z := by
              rw [← two_eq_num2]; exact (add_one_le_iff_lt one_isNat hz).mpr ⟨h1z, fun h => hz1 h.symm⟩
            exact XXREAL_0.th1 (nat_isExtReal hz) (nat_isExtReal (two_eq_num2 ▸ two_isNat)) hz2 h2lez
        rcases h1_or_2 x hxn h1x hx2 with rfl | rfl <;> rcases h1_or_2 y hyn h1y hy2 with rfl | rfl
        · exact hne rfl
        · exact h12 hxy
        · exact h12 hxy.symm
        · exact hne rfl

/-- Cluster registration: `cluster empty -> oriented for Chain of G`. -/
theorem empty_isOriented {G : GRAPH_1.MultiGraphStruct.{u}} :
    GRAPH_1.isOrientedChain G (∅ : TarskiSet.{u}) := by
  intro n hn
  rw [len_empty_eq] at hn
  have ⟨h1, h2⟩ := (FINSEQ_1.th1 (FINSEQ_1.seg_subset_NAT _ n hn)).mp hn
  exact (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 (le_trans_nat one_isNat (FINSEQ_1.seg_subset_NAT _ n hn) zero_isNat h1 h2))).elim

theorem orientedVertexSeq_exists {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {oc : TarskiSet.{u}} (hoc : GRAPH_1.isChain G oc) (hor : GRAPH_1.isOrientedChain G oc)
    (hne : oc ≠ ∅) :
    ∃ vs, isVertexSeqOf G vs oc ∧
      FUNCT_1.apply vs FUNCT_3.one = FUNCT_1.apply G.Source (FUNCT_1.apply oc FUNCT_3.one) := by
  have hloc : ORDINAL1.isNatural (FINSEQ_1.len oc) := FINSEQ_1.len_isNatural hoc.1
  have h1_le_oc : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len oc) := by
    rcases NAT_1.th6 hloc with h0 | ⟨k, hk, hlk⟩
    · exact (hne ((len_eq_empty_iff hoc.1).mp h0)).elim
    · rw [hlk, add_comm_nat hk one_isNat]; exact NAT_1.th11 one_isNat hk
  obtain ⟨z, hzf, hzdom, hzval⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len oc))
    (fun j => FUNCT_1.apply G.Source (FUNCT_1.apply oc j))
  have hz_fs : FINSEQ_1.isFinSequence z := ⟨hzf, FINSEQ_1.len oc, hloc, hzdom⟩
  have hzl : FINSEQ_1.len z = FINSEQ_1.len oc := by
    have h := FINSEQ_1.def3 hz_fs; rw [hzdom] at h
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hz_fs) hloc h
  let lastv := FUNCT_1.apply G.Target (FUNCT_1.apply oc (FINSEQ_1.len oc))
  let vs := FINSEQ_1.concat z (FINSEQ_1.singletonSeq lastv)
  have hvs_fs : FINSEQ_1.isFinSequence vs := FINSEQ_1.concat_isFinSequence hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv)
  have hvs_len : FINSEQ_1.len vs = XCMPLX_0.add (FINSEQ_1.len oc) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv), hzl, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence lastv)).mp rfl).1]
  have hvs_of : FINSEQ_1.isFinSequenceOf G.carrier vs := by
    refine ⟨hvs_fs, fun y hy => ?_⟩
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hvs_fs.1.2).mp hy
    have hxn := FINSEQ_1.seg_subset_NAT _ x ((FINSEQ_1.def3 hvs_fs) ▸ hxd)
    have ⟨h1x, hxl⟩ := (FINSEQ_1.th1 hxn).mp ((FINSEQ_1.def3 hvs_fs) ▸ hxd)
    rw [hvs_len] at hxl
    by_cases hxoc : XXREAL_0.le x (FINSEQ_1.len oc)
    · have hxdz : x ∈ RELAT_1.dom z := hzdom.symm ▸ (FINSEQ_1.th1 hxn).mpr ⟨h1x, hxoc⟩
      rw [(FINSEQ_1.def7 hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv)).2.1 x hxdz, hzval x (hzdom ▸ hxdz)]
      exact source_mem hG (hoc.2.1 x ((FINSEQ_1.th1 hxn).mpr ⟨h1x, hxoc⟩))
    · have hlt : XXREAL_0.lt (FINSEQ_1.len oc) x :=
        ⟨(XXREAL_0.le_connected (nat_isExtReal hxn) (nat_isExtReal hloc)).resolve_left hxoc,
         fun h => hxoc (h ▸ XXREAL_0.le_refl (nat_isExtReal hloc))⟩
      have hxeq : x = XCMPLX_0.add (FINSEQ_1.len oc) FUNCT_3.one :=
        XXREAL_0.th1 (nat_isExtReal hxn) (nat_isExtReal (NAT_1.add_isNatural hloc one_isNat)) hxl
          ((add_one_le_iff_lt hloc hxn).mpr hlt)
      rw [hxeq, ← hzl, FINSEQ_1.th42 hz_fs]
      exact target_mem hG (hoc.2.1 (FINSEQ_1.len oc) ((FINSEQ_1.th1 hloc).mpr ⟨h1_le_oc, XXREAL_0.le_refl (nat_isExtReal hloc)⟩))
  refine ⟨vs, ⟨hvs_of, hvs_len, fun n hn h1n hnoc => ?_⟩, ?_⟩
  · have hndz : n ∈ RELAT_1.dom z := hzdom.symm ▸ (FINSEQ_1.th1 hn).mpr ⟨h1n, hnoc⟩
    have hvsn : FUNCT_1.apply vs n = FUNCT_1.apply G.Source (FUNCT_1.apply oc n) := by
      rw [(FINSEQ_1.def7 hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv)).2.1 n hndz, hzval n (hzdom ▸ hndz)]
    have hvsn1 : FUNCT_1.apply vs (XCMPLX_0.add n FUNCT_3.one) = FUNCT_1.apply G.Target (FUNCT_1.apply oc n) := by
      by_cases hneq : n = FINSEQ_1.len oc
      · rw [hneq, ← hzl, FINSEQ_1.th42 hz_fs, hzl]
      · have hnlt : XXREAL_0.lt n (FINSEQ_1.len oc) := ⟨hnoc, hneq⟩
        have hn1le : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len oc) :=
          (add_one_le_iff_lt hn hloc).mpr hnlt
        have hn1seg : XCMPLX_0.add n FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len oc) :=
          (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr
            ⟨add_comm_nat one_isNat hn ▸ NAT_1.th11 one_isNat hn, hn1le⟩
        have hn1dz : XCMPLX_0.add n FUNCT_3.one ∈ RELAT_1.dom z := hzdom.symm ▸ hn1seg
        rw [(FINSEQ_1.def7 hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv)).2.1 _ hn1dz, hzval _ hn1seg]
        exact hor n ((FINSEQ_1.th1 hn).mpr ⟨h1n, hnoc⟩) hn1seg
    exact Or.inl ⟨hvsn.symm, hvsn1.symm⟩
  · have h1dz : FUNCT_3.one ∈ RELAT_1.dom z :=
      hzdom.symm ▸ (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1_le_oc⟩
    rw [(FINSEQ_1.def7 hz_fs (FINSEQ_1.singletonSeq_isFinSequence lastv)).2.1 FUNCT_3.one h1dz, hzval FUNCT_3.one (hzdom ▸ h1dz)]

/-- `GRAPH_2:def 10` (`Def10`) — `vertex-seq oc` for a non-empty oriented chain `oc`. -/
noncomputable def orientedVertexSeq (G : GRAPH_1.MultiGraphStruct.{u}) (oc : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : GRAPH_1.isGraph G ∧ GRAPH_1.isChain G oc ∧ GRAPH_1.isOrientedChain G oc ∧ oc ≠ ∅ then
    Classical.choose (orientedVertexSeq_exists h.1 h.2.1 h.2.2.1 h.2.2.2)
  else ∅

theorem orientedVertexSeq_spec {G : GRAPH_1.MultiGraphStruct.{u}} (hG : GRAPH_1.isGraph G)
    {oc : TarskiSet.{u}} (hoc : GRAPH_1.isChain G oc) (hor : GRAPH_1.isOrientedChain G oc)
    (hne : oc ≠ ∅) :
    isVertexSeqOf G (orientedVertexSeq G oc) oc ∧
    FUNCT_1.apply (orientedVertexSeq G oc) FUNCT_3.one = FUNCT_1.apply G.Source (FUNCT_1.apply oc FUNCT_3.one) := by
  unfold orientedVertexSeq
  rw [dite_eq_left ⟨hG, hoc, hor, hne⟩]
  exact Classical.choose_spec (orientedVertexSeq_exists hG hoc hor hne)

theorem orientedVertexSeq_unique {G : GRAPH_1.MultiGraphStruct.{u}}
    {oc vs1 vs2 : TarskiSet.{u}} (hoc : GRAPH_1.isChain G oc) (hne : oc ≠ ∅)
    (h1 : isVertexSeqOf G vs1 oc ∧ FUNCT_1.apply vs1 FUNCT_3.one = FUNCT_1.apply G.Source (FUNCT_1.apply oc FUNCT_3.one))
    (h2 : isVertexSeqOf G vs2 oc ∧ FUNCT_1.apply vs2 FUNCT_3.one = FUNCT_1.apply G.Source (FUNCT_1.apply oc FUNCT_3.one)) :
    vs1 = vs2 :=
  Classical.byContradiction fun hne_vs =>
    (th34 hoc hne h1.1 h2.1 hne_vs).1 (h1.2.trans h2.2.symm)

/-! ## Addenda (`Def11`–`Def13`, `Th53`–`Th63`) -/

/-- `GRAPH_2:55` (`Th55`) — `f ^' {} = f`. -/
theorem th55 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    glue f (∅ : TarskiSet.{u}) = f := by
  unfold glue
  have hcut : cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u}) = ∅ := by
    rw [len_empty_eq]
    refine def1_neg fun h => ?_
    have h10 : XXREAL_0.le FUNCT_3.one (∅ : TarskiSet.{u}) :=
      le_trans_nat one_isNat two_isNat zero_isNat h.2.2.1 h.2.2.2.1
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNat) (nat_isExtReal one_isNat) zero_lt_one.1 h10)
  rw [hcut]
  exact (FINSEQ_1.th34 hf).1

/-- `GRAPH_2:53` (`Th53`) — `(f1 ^' f2)/.1 = f1/.1` for non-empty `f1`. -/
theorem th53 {D f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequenceOf D f1) (hf1ne : f1 ≠ ∅)
    (_hf2 : FINSEQ_1.isFinSequenceOf D f2) :
    PARTFUN1.apply_at (glue f1 f2) FUNCT_3.one = PARTFUN1.apply_at f1 FUNCT_3.one := by
  have h1le : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len f1) := (FINSEQ_1.th20 hf1.1).mp hf1ne
  exact th14 hf1.1 one_isNat (XXREAL_0.le_refl (nat_isExtReal one_isNat)) h1le

/-- `GRAPH_2:54` (`Th54`) — `(f1 ^' f2)/.len(f1^'f2) = f2/.len f2` for `1 < len f2`. -/
theorem th54 {D f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequenceOf D f1) (hf2 : FINSEQ_1.isFinSequenceOf D f2)
    (h1lt : XXREAL_0.lt FUNCT_3.one (FINSEQ_1.len f2)) :
    PARTFUN1.apply_at (glue f1 f2) (FINSEQ_1.len (glue f1 f2)) =
    PARTFUN1.apply_at f2 (FINSEQ_1.len f2) :=
  th16 hf1.1 hf2.1 h1lt

/-- `GRAPH_2:56` (`Th56`) — `f ^' <*x*> = f`. -/
theorem th56 {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    glue f (FINSEQ_1.singletonSeq x) = f := by
  unfold glue
  have hlen1 : FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
    ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1
  have hcut : cut (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) (FINSEQ_1.len (FINSEQ_1.singletonSeq x)) (FINSEQ_1.singletonSeq x) = ∅ := by
    rw [hlen1]
    refine def1_neg fun h => ?_
    have h1lt2 : XXREAL_0.lt FUNCT_3.one (XCMPLX_0.add FUNCT_3.one FUNCT_3.one) :=
      (add_one_le_iff_lt one_isNat two_isNat).mp (XXREAL_0.le_refl (nat_isExtReal two_isNat))
    exact h1lt2.2 (XXREAL_0.th1 (nat_isExtReal one_isNat) (nat_isExtReal two_isNat) h1lt2.1 h.2.2.2.1)
  rw [hcut]
  exact (FINSEQ_1.th34 hf).1

/-- `GRAPH_2:57` (`Th57`) — `1 ≤ n ∧ n ≤ len f1 → (f1 ^' f2)/.n = f1/.n`. -/
theorem th57 {D f1 f2 n : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequenceOf D f1) (_hf2 : FINSEQ_1.isFinSequenceOf D f2)
    (hn : ORDINAL1.isNatural n) (h1n : XXREAL_0.le FUNCT_3.one n)
    (hnl : XXREAL_0.le n (FINSEQ_1.len f1)) :
    PARTFUN1.apply_at (glue f1 f2) n = PARTFUN1.apply_at f1 n :=
  th14 hf1.1 hn h1n hnl

/-- `GRAPH_2:58` (`Th58`) — `1 ≤ n ∧ n < len f2 → (f1 ^' f2)/.(len f1 + n) = f2/.(n + 1)`. -/
theorem th58 {D f1 f2 n : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequenceOf D f1) (hf2 : FINSEQ_1.isFinSequenceOf D f2)
    (hn : ORDINAL1.isNatural n) (h1n : XXREAL_0.le FUNCT_3.one n)
    (hnlt : XXREAL_0.lt n (FINSEQ_1.len f2)) :
    PARTFUN1.apply_at (glue f1 f2) (XCMPLX_0.add (FINSEQ_1.len f1) n) =
    PARTFUN1.apply_at f2 (XCMPLX_0.add n FUNCT_3.one) :=
  th15 hf1.1 hf2.1 hn h1n hnlt

private theorem int_isReal {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.INT) : XREAL_0.isReal x :=
  NUMBERS.th15 x hx

private theorem int_isExtReal {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.INT) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 x (int_isReal hx)

private theorem cut_int_rng_props {F m n : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnF : XXREAL_0.le n (FINSEQ_1.len F)) :
    let C := cut m n F
    let X := RELAT_1.rng C
    FINSEQ_1.isFinSequence C ∧
    XCMPLX_0.add (FINSEQ_1.len C) m = XCMPLX_0.add n FUNCT_3.one ∧
    FINSET_1.isFinite X ∧ X ≠ ∅ ∧ X ⊆ NUMBERS.INT ∧
    MEMBERED.isExtRealMembered X ∧ XXREAL_2.isLeftEnd X := by
  intro C X
  have hspec := def1_pos hm hn h1m hmn hnF
  have hC_fs : FINSEQ_1.isFinSequence C := hspec.1
  have hC_len_eq : XCMPLX_0.add (FINSEQ_1.len C) m = XCMPLX_0.add n FUNCT_3.one := hspec.2.1
  have hC_len_nat : ORDINAL1.isNatural (FINSEQ_1.len C) := FINSEQ_1.len_isNatural hC_fs
  have hC_ne : C ≠ ∅ := fun h0 => by
    rw [h0, len_empty_eq, zero_add_nat hm] at hC_len_eq
    have hlt : XXREAL_0.lt n (XCMPLX_0.add n FUNCT_3.one) :=
      (add_one_le_iff_lt hn (NAT_1.add_isNatural hn one_isNat)).mp
        (XXREAL_0.le_refl (nat_isExtReal (NAT_1.add_isNatural hn one_isNat)))
    rw [← hC_len_eq] at hlt
    exact hlt.2 (XXREAL_0.th1 (nat_isExtReal hn) (nat_isExtReal hm) hlt.1 hmn)
  have h1leC : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len C) := (FINSEQ_1.th20 hC_fs).mp hC_ne
  have hX_fin : FINSET_1.isFinite X := by
    have hdom_fin : FINSET_1.isFinite (RELAT_1.dom C) := by
      rw [← FINSEQ_1.def3 hC_fs]; exact seg_isFinite hC_len_nat
    exact FINSET_1.th8 hC_fs.1 hdom_fin
  have hX_ne : X ≠ ∅ := fun h0 => by
    have h1d : FUNCT_3.one ∈ RELAT_1.dom C :=
      (FINSEQ_1.def3 hC_fs).symm ▸ (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1leC⟩
    have h1r : FUNCT_1.apply C FUNCT_3.one ∈ X := (FUNCT_1.def3 hC_fs.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩
    rw [h0] at h1r; exact not_mem_empty _ h1r
  have hX_sub : X ⊆ NUMBERS.INT := by
    intro y hy
    obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hC_fs.1.2).mp hy
    have hk := FINSEQ_1.seg_subset_NAT _ k ((FINSEQ_1.def3 hC_fs) ▸ hkd)
    have ⟨h1k, hkC⟩ := (FINSEQ_1.th1 hk).mp ((FINSEQ_1.def3 hC_fs) ▸ hkd)
    let i := XCMPLX_0.sub k FUNCT_3.one
    have hi : ORDINAL1.isNatural i := nat_sub_isNat hk one_isNat h1k
    have hi_lt : XXREAL_0.lt i (FINSEQ_1.len C) :=
      (add_one_le_iff_lt hi hC_len_nat).mp ((sub_add_cancel_nat hk one_isNat).symm ▸ hkC)
    have hval := hspec.2.2 i hi hi_lt
    rw [sub_add_cancel_nat hk one_isNat] at hval
    rw [hval]
    have hmi_nat := NAT_1.add_isNatural hm hi
    have h1mi : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add m i) :=
      le_trans_nat one_isNat hm hmi_nat h1m (NAT_1.th11 hm hi)
    have hmi_le_n : XXREAL_0.le (XCMPLX_0.add m i) n := by
      have h1 := add_lt_add_right_nat hi hC_len_nat hm hi_lt
      rw [hC_len_eq, add_comm_nat hi hm] at h1
      have h2 := (add_one_le_iff_lt hmi_nat (NAT_1.add_isNatural hn one_isNat)).mpr h1
      exact (XREAL_1.th6 (nat_isReal hmi_nat) (nat_isReal hn) (nat_isReal one_isNat)).mpr h2
    have hmi_dom : XCMPLX_0.add m i ∈ RELAT_1.dom F :=
      (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hmi_nat).mpr ⟨h1mi, le_trans_nat hmi_nat hn (FINSEQ_1.len_isNatural hF.1) hmi_le_n hnF⟩
    exact hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨_, hmi_dom, rfl⟩)
  have hX_ext : MEMBERED.isExtRealMembered X := fun x hx => int_isExtReal (hX_sub x hx)
  have hX_left : XXREAL_2.isLeftEnd X := (XXREAL_2.finite_left_right_end hX_ext hX_fin hX_ne).1
  exact ⟨hC_fs, hC_len_eq, hX_fin, hX_ne, hX_sub, hX_ext, hX_left⟩

theorem minAt_exists {F m n : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnF : XXREAL_0.le n (FINSEQ_1.len F)) :
    ∃ ma, ORDINAL1.isNatural ma ∧
      ∃ X, FINSET_1.isFinite X ∧ X ≠ ∅ ∧ X ⊆ NUMBERS.INT ∧
        X = RELAT_1.rng (cut m n F) ∧
        XCMPLX_0.add ma FUNCT_3.one = XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) (cut m n F)) m := by
  have ⟨hC_fs, _, hX_fin, hX_ne, hX_sub, hX_ext, hX_left⟩ := cut_int_rng_props hF hm hn h1m hmn hnF
  let C := cut m n F
  let X := RELAT_1.rng C
  have hidx_nat : ORDINAL1.isNatural (FINSEQ_4.indexOf (XXREAL_2.min X) C) := FINSEQ_4.def4_isNatural hC_fs
  have hmin_mem : XXREAL_2.min X ∈ X := hX_left
  have h1le_idx : XXREAL_0.le FUNCT_3.one (FINSEQ_4.indexOf (XXREAL_2.min X) C) := (FINSEQ_4.th21 hC_fs hmin_mem).1
  have h1le_sum : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) C) m) :=
    le_trans_nat one_isNat hidx_nat (NAT_1.add_isNatural hidx_nat hm) h1le_idx (NAT_1.th11 hidx_nat hm)
  let ma := XCMPLX_0.sub (XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) C) m) FUNCT_3.one
  have hma : ORDINAL1.isNatural ma := nat_sub_isNat (NAT_1.add_isNatural hidx_nat hm) one_isNat h1le_sum
  exact ⟨ma, hma, X, hX_fin, hX_ne, hX_sub, rfl, sub_add_cancel_nat (NAT_1.add_isNatural hidx_nat hm) one_isNat⟩

/-- `GRAPH_2:def 11` (`Def11`) — `min_at(F, m, n)`, the first index in `[m, n]` achieving the minimum of `F`. -/
noncomputable def minAt (F m n : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : FINSEQ_1.isFinSequenceOf NUMBERS.INT F ∧ ORDINAL1.isNatural m ∧ ORDINAL1.isNatural n ∧
         XXREAL_0.le FUNCT_3.one m ∧ XXREAL_0.le m n ∧ XXREAL_0.le n (FINSEQ_1.len F) then
    Classical.choose (minAt_exists h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else ∅

theorem minAt_spec {F m n : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnF : XXREAL_0.le n (FINSEQ_1.len F)) :
    ORDINAL1.isNatural (minAt F m n) ∧
    ∃ X, FINSET_1.isFinite X ∧ X ≠ ∅ ∧ X ⊆ NUMBERS.INT ∧
      X = RELAT_1.rng (cut m n F) ∧
      XCMPLX_0.add (minAt F m n) FUNCT_3.one = XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) (cut m n F)) m := by
  unfold minAt
  rw [dite_eq_left ⟨hF, hm, hn, h1m, hmn, hnF⟩]
  exact Classical.choose_spec (minAt_exists hF hm hn h1m hmn hnF)

theorem minAt_unique {F m n ma1 ma2 : TarskiSet.{u}}
    (hma1 : ORDINAL1.isNatural ma1) (hma2 : ORDINAL1.isNatural ma2)
    (h1 : ∃ X, FINSET_1.isFinite X ∧ X ≠ ∅ ∧ X ⊆ NUMBERS.INT ∧ X = RELAT_1.rng (cut m n F) ∧
      XCMPLX_0.add ma1 FUNCT_3.one = XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) (cut m n F)) m)
    (h2 : ∃ X, FINSET_1.isFinite X ∧ X ≠ ∅ ∧ X ⊆ NUMBERS.INT ∧ X = RELAT_1.rng (cut m n F) ∧
      XCMPLX_0.add ma2 FUNCT_3.one = XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) (cut m n F)) m) :
    ma1 = ma2 := by
  obtain ⟨X1, _, _, _, rfl, heq1⟩ := h1
  obtain ⟨X2, _, _, _, hX2, heq2⟩ := h2
  rw [hX2] at heq2
  have h := congrArg (fun z => XCMPLX_0.sub z FUNCT_3.one) (heq1.trans heq2.symm)
  rwa [add_sub_cancel_nat hma1 one_isNat, add_sub_cancel_nat hma2 one_isNat] at h

/-- `GRAPH_2:59` (`Th59`) — characterization of `min_at(F, m, n)`. -/
theorem th59 {F m n ma : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hma : ORDINAL1.isNatural ma)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmn : XXREAL_0.le m n) (hnF : XXREAL_0.le n (FINSEQ_1.len F)) :
    ma = minAt F m n ↔
      XXREAL_0.le m ma ∧ XXREAL_0.le ma n ∧
      (∀ i, ORDINAL1.isNatural i → XXREAL_0.le m i → XXREAL_0.le i n →
        XXREAL_0.le (FUNCT_1.apply F ma) (FUNCT_1.apply F i)) ∧
      (∀ i, ORDINAL1.isNatural i → XXREAL_0.le m i → XXREAL_0.lt i ma →
        XXREAL_0.lt (FUNCT_1.apply F ma) (FUNCT_1.apply F i)) := by
  have ⟨hC_fs, hC_len_eq, hX_fin, hX_ne, hX_sub, hX_ext, hX_left⟩ := cut_int_rng_props hF hm hn h1m hmn hnF
  have hspec := def1_pos hm hn h1m hmn hnF
  have hC_len_nat := FINSEQ_1.len_isNatural hC_fs
  let C := cut m n F
  let X := RELAT_1.rng C
  have hidx_nat := FINSEQ_4.def4_isNatural (x := XXREAL_2.min X) hC_fs
  have hmin_mem : XXREAL_2.min X ∈ X := hX_left
  have ⟨h1_idx, hidx_leC⟩ := FINSEQ_4.th21 hC_fs hmin_mem
  have hC_idx : FUNCT_1.apply C (FINSEQ_4.indexOf (XXREAL_2.min X) C) = XXREAL_2.min X :=
    FINSEQ_4.th19 hC_fs hmin_mem
  have hmin_ext : XXREAL_0.isExtReal (XXREAL_2.min X) := hX_ext _ hmin_mem
  have hmin_def := (XXREAL_2.def7 hX_ext hX_left hmin_ext).mp rfl
  -- Helper: for m ≤ i ≤ n, F.i = C.(i - m + 1) and F.i ∈ X
  have hFi_eq : ∀ i, ORDINAL1.isNatural i → XXREAL_0.le m i → XXREAL_0.le i n →
      let d := XCMPLX_0.sub i m
      ORDINAL1.isNatural d ∧ XCMPLX_0.add d FUNCT_3.one ∈ RELAT_1.dom C ∧
      FUNCT_1.apply F i = FUNCT_1.apply C (XCMPLX_0.add d FUNCT_3.one) ∧
      FUNCT_1.apply F i ∈ X := by
    intro i hi hmi hin
    let d := XCMPLX_0.sub i m
    have hd : ORDINAL1.isNatural d := nat_sub_isNat hi hm hmi
    have hd_lt : XXREAL_0.lt d (FINSEQ_1.len C) := by
      have h1 : XXREAL_0.le (XCMPLX_0.add d m) n := by rwa [sub_add_cancel_nat hi hm]
      have h2 := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hd hm)) (nat_isReal hn) (nat_isReal one_isNat)).mp h1
      rw [← hC_len_eq, add_assoc_nat hd hm one_isNat, add_comm_nat hm one_isNat, ← add_assoc_nat hd one_isNat hm] at h2
      have h3 := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hd one_isNat)) (nat_isReal hC_len_nat) (nat_isReal hm)).mpr h2
      exact (add_one_le_iff_lt hd hC_len_nat).mp h3
    have hd1_dom : XCMPLX_0.add d FUNCT_3.one ∈ RELAT_1.dom C :=
      (FINSEQ_1.def3 hC_fs).symm ▸ (FINSEQ_1.th1 (NAT_1.add_isNatural hd one_isNat)).mpr
        ⟨add_comm_nat one_isNat hd ▸ NAT_1.th11 one_isNat hd, (add_one_le_iff_lt hd hC_len_nat).mpr hd_lt⟩
    have hval := hspec.2.2 d hd hd_lt
    rw [add_comm_nat hm hd, sub_add_cancel_nat hi hm] at hval
    have hmem : FUNCT_1.apply F i ∈ X :=
      (FUNCT_1.def3 hC_fs.1.2).mpr ⟨XCMPLX_0.add d FUNCT_3.one, hd1_dom, hval.symm⟩
    exact ⟨hd, hd1_dom, hval.symm, hmem⟩
  constructor
  · intro hma_eq
    have ⟨_, X', _, _, _, hX'eq, heq⟩ := minAt_spec hF hm hn h1m hmn hnF
    rw [← hma_eq, hX'eq] at heq
    have hm_le_ma : XXREAL_0.le m ma := by
      have h1 := (XREAL_1.th6 (nat_isReal one_isNat) (nat_isReal hidx_nat) (nat_isReal hm)).mp h1_idx
      rw [← heq, add_comm_nat one_isNat hm] at h1
      exact (XREAL_1.th6 (nat_isReal hm) (nat_isReal hma) (nat_isReal one_isNat)).mpr h1
    have hma_le_n : XXREAL_0.le ma n := by
      have h1 := (XREAL_1.th6 (nat_isReal hidx_nat) (nat_isReal hC_len_nat) (nat_isReal hm)).mp hidx_leC
      rw [← heq, hC_len_eq] at h1
      exact (XREAL_1.th6 (nat_isReal hma) (nat_isReal hn) (nat_isReal one_isNat)).mpr h1
    have ⟨hd, _, hFma_eq, _⟩ := hFi_eq ma hma hm_le_ma hma_le_n
    have hd1_eq : XCMPLX_0.add (XCMPLX_0.sub ma m) FUNCT_3.one = FINSEQ_4.indexOf (XXREAL_2.min X) C := by
      have h1 : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub ma m) FUNCT_3.one) m =
                XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) C) m := by
        rw [add_assoc_nat hd one_isNat hm, add_comm_nat one_isNat hm, ← add_assoc_nat hd hm one_isNat,
            sub_add_cancel_nat hma hm, heq]
      have h2 := congrArg (fun z => XCMPLX_0.sub z m) h1
      rwa [add_sub_cancel_nat (NAT_1.add_isNatural hd one_isNat) hm, add_sub_cancel_nat hidx_nat hm] at h2
    have hFma_min : FUNCT_1.apply F ma = XXREAL_2.min X := by
      rw [hFma_eq, hd1_eq, hC_idx]
    refine ⟨hm_le_ma, hma_le_n, fun i hi hmi hin => ?_, fun i hi hmi hilt => ?_⟩
    · have ⟨_, _, _, hmem⟩ := hFi_eq i hi hmi hin
      rw [hFma_min]; exact hmin_def.2 _ hmem
    · have hin : XXREAL_0.le i n := le_trans_nat hi hma hn hilt.1 hma_le_n
      have ⟨hdi, hdi1_dom, hFi_c, hmem⟩ := hFi_eq i hi hmi hin
      have hle : XXREAL_0.le (FUNCT_1.apply F ma) (FUNCT_1.apply F i) := by
        rw [hFma_min]; exact hmin_def.2 _ hmem
      refine ⟨hle, fun hfeq => ?_⟩
      have hdi_lt : XXREAL_0.lt (XCMPLX_0.add (XCMPLX_0.sub i m) FUNCT_3.one) (FINSEQ_4.indexOf (XXREAL_2.min X) C) := by
        rw [← hd1_eq]
        exact add_lt_add_right_nat hdi hd one_isNat (sub_lt_sub_right_nat hi hma hm hmi hilt)
      have hneq := FINSEQ_4.th24 hC_fs (NAT_1.add_isNatural hdi one_isNat) hdi1_dom hdi_lt
      exact hneq (hFi_c.symm.trans (hfeq.symm.trans hFma_min))
  · rintro ⟨hm_le_ma, hma_le_n, hle_all, hlt_prev⟩
    have ⟨hd, hd1_dom, hFma_c, hFma_mem⟩ := hFi_eq ma hma hm_le_ma hma_le_n
    have hFma_ext : XXREAL_0.isExtReal (FUNCT_1.apply F ma) := hX_ext _ hFma_mem
    have hFma_min : FUNCT_1.apply F ma = XXREAL_2.min X := by
      refine (XXREAL_2.def7 hX_ext hX_left hFma_ext).mpr ⟨hFma_mem, fun y hy => ?_⟩
      obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hC_fs.1.2).mp hy
      have hk := FINSEQ_1.seg_subset_NAT _ k ((FINSEQ_1.def3 hC_fs) ▸ hkd)
      have ⟨h1k, hkC⟩ := (FINSEQ_1.th1 hk).mp ((FINSEQ_1.def3 hC_fs) ▸ hkd)
      let k1 := XCMPLX_0.sub k FUNCT_3.one
      have hk1 : ORDINAL1.isNatural k1 := nat_sub_isNat hk one_isNat h1k
      have hk1_lt : XXREAL_0.lt k1 (FINSEQ_1.len C) :=
        (add_one_le_iff_lt hk1 hC_len_nat).mp ((sub_add_cancel_nat hk one_isNat).symm ▸ hkC)
      have hval := hspec.2.2 k1 hk1 hk1_lt
      rw [sub_add_cancel_nat hk one_isNat] at hval
      rw [hval]
      have hmk1_nat := NAT_1.add_isNatural hm hk1
      have hmk1_le_n : XXREAL_0.le (XCMPLX_0.add m k1) n := by
        have h1 := add_lt_add_right_nat hk1 hC_len_nat hm hk1_lt
        rw [hC_len_eq, add_comm_nat hk1 hm] at h1
        have h2 := (add_one_le_iff_lt hmk1_nat (NAT_1.add_isNatural hn one_isNat)).mpr h1
        exact (XREAL_1.th6 (nat_isReal hmk1_nat) (nat_isReal hn) (nat_isReal one_isNat)).mpr h2
      exact hle_all (XCMPLX_0.add m k1) hmk1_nat (NAT_1.th11 hm hk1) hmk1_le_n
    have hd1_eq : XCMPLX_0.add (XCMPLX_0.sub ma m) FUNCT_3.one = FINSEQ_4.indexOf (XXREAL_2.min X) C := by
      refine Classical.byContradiction fun hne => ?_
      rcases XXREAL_0.le_connected (nat_isExtReal (NAT_1.add_isNatural hd one_isNat)) (nat_isExtReal hidx_nat) with hle | hle
      · exact FINSEQ_4.th24 hC_fs (NAT_1.add_isNatural hd one_isNat) hd1_dom ⟨hle, hne⟩ (hFma_c.symm.trans hFma_min)
      · have hidx_lt : XXREAL_0.lt (FINSEQ_4.indexOf (XXREAL_2.min X) C) (XCMPLX_0.add (XCMPLX_0.sub ma m) FUNCT_3.one) :=
          ⟨hle, fun h => hne h.symm⟩
        let idx1 := XCMPLX_0.sub (FINSEQ_4.indexOf (XXREAL_2.min X) C) FUNCT_3.one
        have hidx1 : ORDINAL1.isNatural idx1 := nat_sub_isNat hidx_nat one_isNat h1_idx
        have hidx1_lt_C : XXREAL_0.lt idx1 (FINSEQ_1.len C) :=
          (add_one_le_iff_lt hidx1 hC_len_nat).mp ((sub_add_cancel_nat hidx_nat one_isNat).symm ▸ hidx_leC)
        have hval := hspec.2.2 idx1 hidx1 hidx1_lt_C
        rw [sub_add_cancel_nat hidx_nat one_isNat, hC_idx] at hval
        let j := XCMPLX_0.add m idx1
        have hj : ORDINAL1.isNatural j := NAT_1.add_isNatural hm hidx1
        have hj_lt_ma : XXREAL_0.lt j ma := by
          have h1 := add_lt_add_right_nat hidx_nat (NAT_1.add_isNatural hd one_isNat) hm hidx_lt
          have hLHS : XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) C) m = XCMPLX_0.add j FUNCT_3.one := by
            unfold j
            rw [← sub_add_cancel_nat hidx_nat one_isNat, add_assoc_nat hidx1 one_isNat hm,
                add_comm_nat one_isNat hm, ← add_assoc_nat hidx1 hm one_isNat, add_comm_nat hidx1 hm]
          have hRHS : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub ma m) FUNCT_3.one) m = XCMPLX_0.add ma FUNCT_3.one := by
            rw [add_assoc_nat hd one_isNat hm, add_comm_nat one_isNat hm, ← add_assoc_nat hd hm one_isNat,
                sub_add_cancel_nat hma hm]
          rw [hLHS, hRHS] at h1
          exact ⟨(XREAL_1.th6 (nat_isReal hj) (nat_isReal hma) (nat_isReal one_isNat)).mpr h1.1,
                 fun h => h1.2 (by rw [h])⟩
        have hlt := hlt_prev j hj (NAT_1.th11 hm hidx1) hj_lt_ma
        exact hlt.2 (hFma_min.trans hval)
    have hma_eq_sum : XCMPLX_0.add ma FUNCT_3.one = XCMPLX_0.add (FINSEQ_4.indexOf (XXREAL_2.min X) C) m := by
      rw [← hd1_eq, add_assoc_nat hd one_isNat hm, add_comm_nat one_isNat hm, ← add_assoc_nat hd hm one_isNat,
          sub_add_cancel_nat hma hm]
    have hms := minAt_spec hF hm hn h1m hmn hnF
    exact minAt_unique hma hms.1 ⟨X, hX_fin, hX_ne, hX_sub, rfl, hma_eq_sum⟩ hms.2

/-- `GRAPH_2:60` (`Th60`) — `1 ≤ m ∧ m ≤ len F → min_at(F, m, m) = m`. -/
theorem th60 {F m : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F) (hm : ORDINAL1.isNatural m)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmF : XXREAL_0.le m (FINSEQ_1.len F)) :
    minAt F m m = m := by
  symm
  refine (th59 hF hm hm hm h1m (XXREAL_0.le_refl (nat_isExtReal hm)) hmF).mpr
    ⟨XXREAL_0.le_refl (nat_isExtReal hm), XXREAL_0.le_refl (nat_isExtReal hm), ?_, ?_⟩
  · intro i hi hmi him
    have him_eq : i = m := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal hm) him hmi
    rw [him_eq]
    have hmd : m ∈ RELAT_1.dom F := (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hm).mpr ⟨h1m, hmF⟩
    exact XXREAL_0.le_refl (int_isExtReal (hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨m, hmd, rfl⟩)))
  · intro i hi hmi hilt
    exact (hilt.2 (XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal hm) hilt.1 hmi)).elim

/-- `GRAPH_2:def 12` (`Def12`) — `F is_non_decreasing_on m, n`. -/
def isNonDecreasingOn (F m n : TarskiSet.{u}) : Prop :=
  ∀ i j, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
    XXREAL_0.le m i → XXREAL_0.le i j → XXREAL_0.le j n →
    XXREAL_0.le (FUNCT_1.apply F i) (FUNCT_1.apply F j)

/-- `GRAPH_2:def 13` (`Def13`) — `F is_split_at n`. -/
def isSplitAt (F n : TarskiSet.{u}) : Prop :=
  ∀ i j, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
    XXREAL_0.le FUNCT_3.one i → XXREAL_0.le i n →
    XXREAL_0.lt n j → XXREAL_0.le j (FINSEQ_1.len F) →
    XXREAL_0.le (FUNCT_1.apply F i) (FUNCT_1.apply F j)

/-- `GRAPH_2:61` (`Th61`) — selection-sort step preserves `is_non_decreasing_on 1, k+1`. -/
theorem th61 {F F1 k ma : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hk : ORDINAL1.isNatural k) (hma : ORDINAL1.isNatural ma)
    (hk1F : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len F))
    (hma_eq : ma = minAt F (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len F))
    (hsplit : isSplitAt F k) (hnd : isNonDecreasingOn F FUNCT_3.one k)
    (hF1 : F1 = FUNCT_7.update (FUNCT_7.update F (XCMPLX_0.add k FUNCT_3.one) (FUNCT_1.apply F ma))
                  ma (FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one))) :
    isNonDecreasingOn F1 FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) := by
  have hk1 := NAT_1.add_isNatural hk one_isNat
  have h1k1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) :=
    add_comm_nat one_isNat hk ▸ NAT_1.th11 one_isNat hk
  have hlF := FINSEQ_1.len_isNatural hF.1
  have h59 := (th59 hF hk1 hlF hma h1k1 hk1F (XXREAL_0.le_refl (nat_isExtReal hlF))).mp hma_eq
  let Fk := FUNCT_7.update F (XCMPLX_0.add k FUNCT_3.one) (FUNCT_1.apply F ma)
  have hFk_fn : FUNCT_1.isFunction Fk := FUNCT_7.update_isFunction hF.1.1
  have hdom_Fk : RELAT_1.dom Fk = RELAT_1.dom F := FUNCT_7.th30 hF.1.1
  have hk1_dom : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom F :=
    (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hk1).mpr ⟨h1k1, hk1F⟩
  intro i j hi hj h1i hij hjk1
  by_cases hjeq : j = XCMPLX_0.add k FUNCT_3.one
  · by_cases hieq : i = j
    · rw [hieq]
      have hF1_of : FINSEQ_1.isFinSequenceOf NUMBERS.INT F1 := by
        rw [hF1]
        have hma_dom : ma ∈ RELAT_1.dom F :=
          (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hma).mpr ⟨le_trans_nat one_isNat hk1 hma h1k1 h59.1, h59.2.1⟩
        have hFma_int : FUNCT_1.apply F ma ∈ NUMBERS.INT := hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨ma, hma_dom, rfl⟩)
        have hFk1_int : FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) ∈ NUMBERS.INT :=
          hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨_, hk1_dom, rfl⟩)
        exact FUNCT_7.update_isFinSequenceOf (FUNCT_7.update_isFinSequenceOf hF hFma_int) hFk1_int
      have hjd : j ∈ RELAT_1.dom F1 := by
        rw [hF1, FUNCT_7.th30 hFk_fn, hdom_Fk, hjeq]; exact hk1_dom
      exact XXREAL_0.le_refl (int_isExtReal (hF1_of.2 _ ((FUNCT_1.def3 hF1_of.1.1.2).mpr ⟨j, hjd, rfl⟩)))
    · have hilt : XXREAL_0.lt i (XCMPLX_0.add k FUNCT_3.one) := hjeq ▸ ⟨hij, hieq⟩
      have hik : XXREAL_0.le i k :=
        (XREAL_1.th6 (nat_isReal hi) (nat_isReal hk) (nat_isReal one_isNat)).mpr
          ((add_one_le_iff_lt hi hk1).mpr hilt)
      have hi_ne_ma : i ≠ ma := fun h => by
        rw [h] at hilt
        exact hilt.2 (XXREAL_0.th1 (nat_isExtReal hma) (nat_isExtReal hk1) hilt.1 h59.1)
      have hF1i : FUNCT_1.apply F1 i = FUNCT_1.apply F i := by
        rw [hF1, FUNCT_7.th32 hFk_fn hi_ne_ma.symm, FUNCT_7.th32 hF.1.1 hilt.2.symm]
      rw [hF1i, hjeq]
      by_cases hma_k1 : XCMPLX_0.add k FUNCT_3.one = ma
      · have h1 : FUNCT_1.apply F1 (XCMPLX_0.add k FUNCT_3.one) = FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) := by rw [hF1, hma_k1]; exact FUNCT_7.th31 (FUNCT_7.update_isFunction hF.1.1) (by rw [FUNCT_7.th30 hF.1.1]; exact hma_k1 ▸ hk1_dom)
        rw [h1]
        exact hsplit i (XCMPLX_0.add k FUNCT_3.one) hi hk1 h1i hik
          ((add_one_le_iff_lt hk hk1).mp (XXREAL_0.le_refl (nat_isExtReal hk1))) hk1F
      · rw [hF1, FUNCT_7.th32 hFk_fn (fun h => hma_k1 h.symm), FUNCT_7.th31 hF.1.1 hk1_dom]
        have hk_lt_ma : XXREAL_0.lt k ma :=
          (add_one_le_iff_lt hk hma).mp h59.1
        exact hsplit i ma hi hma h1i hik hk_lt_ma h59.2.1
  · have hjlt : XXREAL_0.lt j (XCMPLX_0.add k FUNCT_3.one) := ⟨hjk1, hjeq⟩
    have hilt : XXREAL_0.lt i (XCMPLX_0.add k FUNCT_3.one) := le_lt_trans_nat hi hj hk1 hij hjlt
    have hi_ne_ma : i ≠ ma := fun h => by
      rw [h] at hilt; exact hilt.2 (XXREAL_0.th1 (nat_isExtReal hma) (nat_isExtReal hk1) hilt.1 h59.1)
    have hj_ne_ma : j ≠ ma := fun h => by
      rw [h] at hjlt; exact hjlt.2 (XXREAL_0.th1 (nat_isExtReal hma) (nat_isExtReal hk1) hjlt.1 h59.1)
    have hF1i : FUNCT_1.apply F1 i = FUNCT_1.apply F i := by
      rw [hF1, FUNCT_7.th32 hFk_fn hi_ne_ma.symm, FUNCT_7.th32 hF.1.1 hilt.2.symm]
    have hF1j : FUNCT_1.apply F1 j = FUNCT_1.apply F j := by
      rw [hF1, FUNCT_7.th32 hFk_fn hj_ne_ma.symm, FUNCT_7.th32 hF.1.1 hjlt.2.symm]
    have hjk : XXREAL_0.le j k :=
      (XREAL_1.th6 (nat_isReal hj) (nat_isReal hk) (nat_isReal one_isNat)).mpr
        ((add_one_le_iff_lt hj hk1).mpr hjlt)
    rw [hF1i, hF1j]
    exact hnd i j hi hj h1i hij hjk

/-- `GRAPH_2:62` (`Th62`) — selection-sort step preserves `is_split_at (k+1)`. -/
theorem th62 {F F1 k ma : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.INT F)
    (hk : ORDINAL1.isNatural k) (hma : ORDINAL1.isNatural ma)
    (hk1F : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len F))
    (hma_eq : ma = minAt F (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len F))
    (hsplit : isSplitAt F k)
    (hF1 : F1 = FUNCT_7.update (FUNCT_7.update F (XCMPLX_0.add k FUNCT_3.one) (FUNCT_1.apply F ma))
                  ma (FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one))) :
    isSplitAt F1 (XCMPLX_0.add k FUNCT_3.one) := by
  have hk1 := NAT_1.add_isNatural hk one_isNat
  have h1k1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) :=
    add_comm_nat one_isNat hk ▸ NAT_1.th11 one_isNat hk
  have hlF := FINSEQ_1.len_isNatural hF.1
  have h59 := (th59 hF hk1 hlF hma h1k1 hk1F (XXREAL_0.le_refl (nat_isExtReal hlF))).mp hma_eq
  let Fk := FUNCT_7.update F (XCMPLX_0.add k FUNCT_3.one) (FUNCT_1.apply F ma)
  have hFk_fs : FINSEQ_1.isFinSequence Fk := FUNCT_7.update_isFinSequence hF.1
  have hF1_fs : FINSEQ_1.isFinSequence F1 := hF1.symm ▸ FUNCT_7.update_isFinSequence hFk_fs
  have hdom_Fk : RELAT_1.dom Fk = RELAT_1.dom F := FUNCT_7.th30 hF.1.1
  have hdom_F1 : RELAT_1.dom F1 = RELAT_1.dom F := by rw [hF1, FUNCT_7.th30 hFk_fs.1, hdom_Fk]
  have hlen_F1 : FINSEQ_1.len F1 = FINSEQ_1.len F := by
    have h := FINSEQ_1.def3 hF1_fs
    rw [hdom_F1, ← FINSEQ_1.def3 hF.1] at h
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hF1_fs) hlF h
  have hk1_dom : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom F :=
    (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hk1).mpr ⟨h1k1, hk1F⟩
  intro i j hi hj h1i hik1 hk1ltj hjF1
  rw [hlen_F1] at hjF1
  have hj_dom : j ∈ RELAT_1.dom F :=
    (FINSEQ_1.def3 hF.1).symm ▸ (FINSEQ_1.th1 hj).mpr ⟨le_trans_nat one_isNat hk1 hj h1k1 hk1ltj.1, hjF1⟩
  have hk_lt_j : XXREAL_0.lt k j :=
    (add_one_le_iff_lt hk hj).mp hk1ltj.1
  have hk_lt_k1 : XXREAL_0.lt k (XCMPLX_0.add k FUNCT_3.one) :=
    (add_one_le_iff_lt hk hk1).mp (XXREAL_0.le_refl (nat_isExtReal hk1))
  by_cases hieq : i = XCMPLX_0.add k FUNCT_3.one
  · have hF1i : FUNCT_1.apply F1 i = FUNCT_1.apply F ma := by
      rw [hieq]
      by_cases hma_k1 : XCMPLX_0.add k FUNCT_3.one = ma
      · have h1 : FUNCT_1.apply F1 ma = FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) := by rw [hF1]; exact FUNCT_7.th31 hFk_fs.1 (hdom_Fk.symm ▸ (hma_k1 ▸ hk1_dom))
        rw [hma_k1, h1, hma_k1]
      · rw [hF1, FUNCT_7.th32 hFk_fs.1 (fun h => hma_k1 h.symm), FUNCT_7.th31 hF.1.1 hk1_dom]
    rw [hF1i]
    by_cases hjma : j = ma
    · rw [hF1, hjma, FUNCT_7.th31 hFk_fs.1 (hdom_Fk.symm ▸ (hjma ▸ hj_dom))]
      exact h59.2.2.1 (XCMPLX_0.add k FUNCT_3.one) hk1 (XXREAL_0.le_refl (nat_isExtReal hk1)) hk1F
    · rw [hF1, FUNCT_7.th32 hFk_fs.1 (fun h => hjma h.symm), FUNCT_7.th32 hF.1.1 hk1ltj.2]
      exact h59.2.2.1 j hj hk1ltj.1 hjF1
  · have hilt : XXREAL_0.lt i (XCMPLX_0.add k FUNCT_3.one) := ⟨hik1, hieq⟩
    have hik : XXREAL_0.le i k :=
      (XREAL_1.th6 (nat_isReal hi) (nat_isReal hk) (nat_isReal one_isNat)).mpr
        ((add_one_le_iff_lt hi hk1).mpr hilt)
    have hi_ne_ma : i ≠ ma := fun h => by
      rw [h] at hilt; exact hilt.2 (XXREAL_0.th1 (nat_isExtReal hma) (nat_isExtReal hk1) hilt.1 h59.1)
    have hF1i : FUNCT_1.apply F1 i = FUNCT_1.apply F i := by
      rw [hF1, FUNCT_7.th32 hFk_fs.1 hi_ne_ma.symm, FUNCT_7.th32 hF.1.1 hilt.2.symm]
    rw [hF1i]
    by_cases hjma : j = ma
    · rw [hF1, hjma, FUNCT_7.th31 hFk_fs.1 (hdom_Fk.symm ▸ (hjma ▸ hj_dom))]
      exact hsplit i (XCMPLX_0.add k FUNCT_3.one) hi hk1 h1i hik hk_lt_k1 hk1F
    · rw [hF1, FUNCT_7.th32 hFk_fs.1 (fun h => hjma h.symm), FUNCT_7.th32 hF.1.1 hk1ltj.2]
      exact hsplit i j hi hj h1i hik hk_lt_j hjF1

/-- `GRAPH_2:63` (`Th63`) — `n ≤ m → f is_non_decreasing_on m, n`. -/
theorem th63 {f m n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.INT f)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h1m : XXREAL_0.le FUNCT_3.one m) (hmf : XXREAL_0.le m (FINSEQ_1.len f))
    (hnm : XXREAL_0.le n m) :
    isNonDecreasingOn f m n := by
  intro i j hi hj hmi hij hjn
  have hmj : XXREAL_0.le m j := le_trans_nat hm hi hj hmi hij
  have hjm : XXREAL_0.le j m := le_trans_nat hj hn hm hjn hnm
  have hjeq : j = m := XXREAL_0.th1 (nat_isExtReal hj) (nat_isExtReal hm) hjm hmj
  have hieq : i = m := XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal hm) (hjeq ▸ hij) hmi
  rw [hieq, hjeq]
  have hmd : m ∈ RELAT_1.dom f := (FINSEQ_1.def3 hf.1).symm ▸ (FINSEQ_1.th1 hm).mpr ⟨h1m, hmf⟩
  exact XXREAL_0.le_refl (int_isExtReal (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨m, hmd, rfl⟩)))


end GRAPH_2
