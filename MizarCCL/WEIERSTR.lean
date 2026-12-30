module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_2
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TOPMETR
public import MizarCCL.EUCLID
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.VALUED_0
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_4
public import MizarCCL.RCOMP_1

@[expose] public section

/-!
# WEIERSTR — The Theorem of Weierstrass

Faithful Lean 4 translation of Mizar MML article `WEIERSTR` by Józef Białas and
Yatsuka Nakamura (1995):
- Finite ball families covered by a single ball (`Th1`–`Th3`).
- Continuous images of compact subsets (`Th4`–`Th10`).
- Compact subsets of `R^1` are real-bounded, closed, and sequentially compact (`Def1`–`Def3`, `Lm1`, `Th11`–`Th15`).
- Distance functions `dist(x)`, `dist_max(P)`, `dist_min(P)` and attainment of extreme distances between compact sets (`Def4`–`Def10`, `Lm2`, `Th16`–`Th34`).
-/

namespace WEIERSTR

open scoped Classical

/-! ## Internal Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  NUMBERS.th11 x hx

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 x hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 ∅ ORDINAL1.empty_isNatural

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    unfold FUNCT_3.one ORDINAL1.succ
    exact TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

theorem num2_isNat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  have h0 : (CARD_1.num0 : TarskiSet.{u}) = ∅ := rfl
  have h1 : (CARD_1.num1 : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    rw [← h0]; rfl
  have h2 : (CARD_1.num2 : TarskiSet.{u}) = ORDINAL1.succ CARD_1.num1 := rfl
  rw [h2, h1]
  exact ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 FUNCT_3.one one_isNat

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => by
    unfold FUNCT_3.one at h
    have hmem : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem
    exact not_mem_empty ∅ hmem⟩

private theorem real_add_isReal {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : XREAL_0.isReal (XCMPLX_0.add a b) :=
  XREAL_0.add_isReal ha hb

private theorem real_sub_isReal {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : XREAL_0.isReal (XCMPLX_0.sub a b) :=
  XREAL_0.sub_isReal ha hb

private theorem real_add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]
  exact ARYTM_0.th11 ha zero_isReal rfl

private theorem real_zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add ∅ a = a :=
  (XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex ha)).trans (real_add_zero ha)

private theorem real_le_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) h1 h2

private theorem real_lt_le_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c :=
  ⟨real_le_trans ha hb hc h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 (real_isExtReal ha) (real_isExtReal hb) h1.1 (heq ▸ h2))⟩

private theorem real_le_lt_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c :=
  ⟨real_le_trans ha hb hc h1 h2.1, fun heq =>
    h2.2 (XXREAL_0.th1 (real_isExtReal hb) (real_isExtReal hc) h2.1 (heq ▸ h1))⟩

private theorem real_add_le_add {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le c d) :
    XXREAL_0.le (XCMPLX_0.add a c) (XCMPLX_0.add b d) :=
  XREAL_1.th7 ha hb hc hd h1 h2

private theorem real_add_lt_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : XXREAL_0.lt a b) : XXREAL_0.lt (XCMPLX_0.add a c) (XCMPLX_0.add b c) :=
  ⟨(XREAL_1.th6 ha hb hc).mp h.1, fun heq =>
    h.2 (XCMPLX_1.th2 (real_isComplex ha) (real_isComplex hb) (real_isComplex hc) heq)⟩

private theorem real_add_le_add_lt {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt c d) :
    XXREAL_0.lt (XCMPLX_0.add a c) (XCMPLX_0.add b d) :=
  real_le_lt_trans (real_add_isReal ha hc) (real_add_isReal hb hc) (real_add_isReal hb hd)
    ((XREAL_1.th6 ha hb hc).mp h1)
    (by
      rw [XCMPLX_0.add_comm (real_isComplex hb) (real_isComplex hc),
          XCMPLX_0.add_comm (real_isComplex hb) (real_isComplex hd)]
      exact real_add_lt_add_right hc hd hb h2)

private theorem finset_exists_finseq {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ∃ p, FINSEQ_1.isFinSequence p ∧ RELAT_1.rng p = X := by
  obtain ⟨n, hn, Z, hdom, hrng, hbij⟩ := FINSEQ_1.th56 hX
  -- Z ⊆ X × Seg n is a bijection; flip it to a function p : Seg n → X
  have hex : ∀ k, k ∈ FINSEQ_1.Seg n → ∃ x, x ∈ X ∧ TARSKI.pair x k ∈ Z := fun k hk => hrng k hk
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    if h : k ∈ FINSEQ_1.Seg n then Classical.choose (hex k h) else ∅
  obtain ⟨p, hpf, hpdom, hpval⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg n) pick
  have hp_fs : FINSEQ_1.isFinSequence p := ⟨hpf, n, hn, hpdom⟩
  have hprng : RELAT_1.rng p = X := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hpf.2).mp hx
      have hkn : k ∈ FINSEQ_1.Seg n := hpdom ▸ hkd
      rw [hpval k hkn]; unfold pick; rw [dite_eq_left hkn]
      exact (Classical.choose_spec (hex k hkn)).1
    · intro hxX
      obtain ⟨k, hkn, hxkZ⟩ := hdom x hxX
      have hspec := Classical.choose_spec (hex k hkn)
      have heq : Classical.choose (hex k hkn) = x := (hbij _ k x k hspec.2 hxkZ).mpr rfl
      refine (FUNCT_1.def3 hpf.2).mpr ⟨k, hpdom.symm ▸ hkn, ?_⟩
      rw [hpval k hkn]; unfold pick; rw [dite_eq_left hkn, heq]
  exact ⟨p, hp_fs, hprng⟩

/-- Image family `f.:P = { f.:A | A ∈ P }` for a subset-family `P` of `T`. -/
noncomputable def imageFamily (S : STRUCT_0.OneSorted.{u}) (f P : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool S.carrier) (fun Q => ∃ A, A ∈ P ∧ Q = RELAT_1.image f A)

/-! ## Finite Ball Families (`Th1`–`Th3`) -/

/-- `WEIERSTR:1` (`Th1`) — union of two metric balls is contained in a single ball. -/
theorem th1 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {x1 x2 r1 r2 : TarskiSet.{u}}
    (hx1 : x1 ∈ M.carrier) (hx2 : x2 ∈ M.carrier)
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    ∃ x r, x ∈ M.carrier ∧ XREAL_0.isReal r ∧
      METRIC_1.Ball M x1 r1 ∪ METRIC_1.Ball M x2 r2 ⊆ METRIC_1.Ball M x r := by
  have hMne : M.carrier ≠ ∅ := fun h0 => not_mem_empty x1 (h0 ▸ hx1)
  have hd12R : XREAL_0.isReal (METRIC_1.dist M x1 x2) :=
    METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of hx2)
  have ha1R : XREAL_0.isReal (COMPLEX1.cabs r1) := COMPLEX1.cabs_isReal r1
  have ha2R : XREAL_0.isReal (COMPLEX1.cabs r2) := COMPLEX1.cabs_isReal r2
  let r := XCMPLX_0.add (XCMPLX_0.add (COMPLEX1.cabs r1) (COMPLEX1.cabs r2)) (METRIC_1.dist M x1 x2)
  have hrR : XREAL_0.isReal r := real_add_isReal (real_add_isReal ha1R ha2R) hd12R
  refine ⟨x1, r, hx1, hrR, fun a ha => ?_⟩
  rcases (XBOOLE_0.def3 _ _ a).mp ha with ha1 | ha2
  · have haM : a ∈ M.carrier := METRIC_1.Ball_sub M x1 r1 a ha1
    have hdaR : XREAL_0.isReal (METRIC_1.dist M x1 a) :=
      METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of haM)
    have hdlt : XXREAL_0.lt (METRIC_1.dist M x1 a) r1 :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of haM)).mp ha1).2
    have hr1_le : XXREAL_0.le r1 (COMPLEX1.cabs r1) := (ABSVALUE.th4 hr1).2
    have h0a2 : XXREAL_0.le (∅ : TarskiSet.{u}) (COMPLEX1.cabs r2) := COMPLEX1.th46 (real_isComplex hr2)
    have h0d12 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist M x1 x2) :=
      METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of hx2)
    have h1 : XXREAL_0.le r1 (XCMPLX_0.add (COMPLEX1.cabs r1) (COMPLEX1.cabs r2)) := by
      have h := real_add_le_add hr1 ha1R zero_isReal ha2R hr1_le h0a2
      rwa [real_add_zero hr1] at h
    have h2 : XXREAL_0.le r1 r := by
      have h := real_add_le_add hr1 (real_add_isReal ha1R ha2R) zero_isReal hd12R h1 h0d12
      rwa [real_add_zero hr1] at h
    exact (METRIC_1.th11 (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of haM)).mpr
      ⟨hMne, real_lt_le_trans hdaR hr1 hrR hdlt h2⟩
  · have haM : a ∈ M.carrier := METRIC_1.Ball_sub M x2 r2 a ha2
    have hda1R : XREAL_0.isReal (METRIC_1.dist M x1 a) :=
      METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of haM)
    have hda2R : XREAL_0.isReal (METRIC_1.dist M x2 a) :=
      METRIC_1.dist_isReal (SUBSET_1.isElement_of hx2) (SUBSET_1.isElement_of haM)
    have hdlt : XXREAL_0.lt (METRIC_1.dist M x2 a) r2 :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hx2) (SUBSET_1.isElement_of haM)).mp ha2).2
    have hlt_a2 : XXREAL_0.lt (METRIC_1.dist M x2 a) (COMPLEX1.cabs r2) :=
      real_lt_le_trans hda2R hr2 ha2R hdlt (ABSVALUE.th4 hr2).2
    have htri : XXREAL_0.le (METRIC_1.dist M x1 a) (XCMPLX_0.add (METRIC_1.dist M x1 x2) (METRIC_1.dist M x2 a)) :=
      hM.2.2.2 x1 x2 a (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of hx2) (SUBSET_1.isElement_of haM)
    have h0a1 : XXREAL_0.le (∅ : TarskiSet.{u}) (COMPLEX1.cabs r1) := COMPLEX1.th46 (real_isComplex hr1)
    have hsum1 : XXREAL_0.lt (XCMPLX_0.add (METRIC_1.dist M x1 x2) (METRIC_1.dist M x2 a))
                             (XCMPLX_0.add (METRIC_1.dist M x1 x2) (COMPLEX1.cabs r2)) :=
      real_add_le_add_lt hd12R hd12R hda2R ha2R (XXREAL_0.le_refl (real_isExtReal hd12R)) hlt_a2
    have hsum2 : XXREAL_0.le (XCMPLX_0.add (METRIC_1.dist M x1 x2) (COMPLEX1.cabs r2)) r := by
      have h := real_add_le_add zero_isReal ha1R (real_add_isReal hd12R ha2R) (real_add_isReal hd12R ha2R)
        h0a1 (XXREAL_0.le_refl (real_isExtReal (real_add_isReal hd12R ha2R)))
      rw [real_zero_add (real_add_isReal hd12R ha2R)] at h
      have heq : XCMPLX_0.add (COMPLEX1.cabs r1) (XCMPLX_0.add (METRIC_1.dist M x1 x2) (COMPLEX1.cabs r2)) = r := by
        unfold r
        rw [XCMPLX_0.add_comm (real_isComplex hd12R) (real_isComplex ha2R),
            XCMPLX_1.th1 (real_isComplex ha1R) (real_isComplex ha2R) (real_isComplex hd12R)]
      rwa [heq] at h
    exact (METRIC_1.th11 (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of haM)).mpr
      ⟨hMne, real_le_lt_trans hda1R (real_add_isReal hd12R hda2R) hrR htri
        (real_lt_le_trans (real_add_isReal hd12R hda2R) (real_add_isReal hd12R ha2R) hrR hsum1 hsum2)⟩

/-- `WEIERSTR:2` (`Th2`) — peeling one ball off a finite ball-family indexed by `Seg (n + 1)`. -/
theorem th2 {M : METRIC_1.MetrStruct.{u}} {n F p : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hFfam : SETFAM_1.isSubsetFamily F M.carrier)
    (hp : FINSEQ_1.isFinSequence p) (hFball : TOPMETR.isBallFamily M F)
    (hrng : RELAT_1.rng p = F) (hdom : RELAT_1.dom p = FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one)) :
    ∃ G, SETFAM_1.isSubsetFamily G M.carrier ∧ FINSET_1.isFinite G ∧ TOPMETR.isBallFamily M G ∧
      ∃ q, FINSEQ_1.isFinSequence q ∧ RELAT_1.rng q = G ∧ RELAT_1.dom q = FINSEQ_1.Seg n ∧
        ∃ x r, x ∈ M.carrier ∧ XREAL_0.isReal r ∧
          TARSKI.union F ⊆ TARSKI.union G ∪ METRIC_1.Ball M x r := by
  have hn1 : ORDINAL1.isNatural (XCMPLX_0.add n FUNCT_3.one) := NAT_1.add_isNatural hn one_isNat
  have hn1_mem : XCMPLX_0.add n FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [hdom]
    refine (FINSEQ_1.th1 hn1).mpr ⟨?_, XXREAL_0.le_refl (real_isExtReal (NUMBERS.th19 _ hn1))⟩
    rw [XCMPLX_0.add_comm (real_isComplex (NUMBERS.th19 n hn)) (real_isComplex one_isReal)]
    exact NAT_1.th11 one_isNat hn
  have hpn1_F : FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) ∈ F :=
    hrng ▸ (FUNCT_1.def3 hp.1.2).mpr ⟨_, hn1_mem, rfl⟩
  obtain ⟨x, r, hxM, hrR, hball_eq⟩ := hFball _ hpn1_F
  let q := RELAT_1.restrict p (FINSEQ_1.Seg n)
  have hq_fs : FINSEQ_1.isFinSequence q := FINSEQ_1.th15 hp hn
  have hlen_p : FINSEQ_1.len p = XCMPLX_0.add n FUNCT_3.one := by
    have h := FINSEQ_1.def3 hp; rw [hdom] at h
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp) hn1 h
  have hq_dom : RELAT_1.dom q = FINSEQ_1.Seg n :=
    (FINSEQ_1.th17 hp hn (hlen_p.symm ▸ NAT_1.th11 hn one_isNat) rfl).2
  have hG_sub_F : RELAT_1.rng q ⊆ F := fun y hy => hrng ▸ RELAT_1.th70 y hy
  have hG_fam : SETFAM_1.isSubsetFamily (RELAT_1.rng q) M.carrier := fun A hA => hFfam A (hG_sub_F A hA)
  have hG_ball : TOPMETR.isBallFamily M (RELAT_1.rng q) := fun A hA => hFball A (hG_sub_F A hA)
  have hG_fin : FINSET_1.isFinite (RELAT_1.rng q) := by
    have hdom_fin : FINSET_1.isFinite (RELAT_1.dom q) := by
      rw [hq_dom]; exact FINSEQ_1.seg_isFinite hn
    exact FINSET_1.th8 hq_fs.1 hdom_fin
  refine ⟨RELAT_1.rng q, hG_fam, hG_fin, hG_ball, q, hq_fs, rfl, hq_dom, x, r, hxM, hrR, fun t ht => ?_⟩
  obtain ⟨A, htA, hAF⟩ := (TARSKI.def4 F t).mp ht
  obtain ⟨s, hsdom, hsA⟩ := (FUNCT_1.def3 hp.1.2).mp (hrng.symm ▸ hAF)
  have hs_seg : s ∈ FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one) := hdom ▸ hsdom
  rw [← FINSEQ_1.th9 hn] at hs_seg
  rcases (XBOOLE_0.def3 _ _ s).mp hs_seg with hsn | hss
  · have hsq_dom : s ∈ RELAT_1.dom q := hq_dom.symm ▸ hsn
    have hqs : FUNCT_1.apply q s = A := by
      rw [FUNCT_1.th49 hp.1.2 hsn]; exact hsA.symm
    have hAG : A ∈ RELAT_1.rng q := (FUNCT_1.def3 hq_fs.1.2).mpr ⟨s, hsq_dom, hqs.symm⟩
    exact (XBOOLE_0.def3 _ _ t).mpr (Or.inl ((TARSKI.def4 _ t).mpr ⟨A, htA, hAG⟩))
  · have hseq : s = XCMPLX_0.add n FUNCT_3.one := (TARSKI.def1 _ _).mp hss
    rw [hseq, hball_eq] at hsA
    exact (XBOOLE_0.def3 _ _ t).mpr (Or.inr (hsA ▸ htA))

/-- `WEIERSTR:3` (`Th3`) — the union of a finite ball-family in a non-empty metric space is contained in a single ball. -/
theorem th3 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {F : TarskiSet.{u}} (hFfam : SETFAM_1.isSubsetFamily F M.carrier)
    (hFfin : FINSET_1.isFinite F) (hFball : TOPMETR.isBallFamily M F) :
    ∃ x r, x ∈ M.carrier ∧ XREAL_0.isReal r ∧ TARSKI.union F ⊆ METRIC_1.Ball M x r := by
  have hind : ∀ n, ORDINAL1.isNatural n →
      ∀ F', SETFAM_1.isSubsetFamily F' M.carrier → TOPMETR.isBallFamily M F' →
        (∃ p, FINSEQ_1.isFinSequence p ∧ RELAT_1.rng p = F' ∧ RELAT_1.dom p = FINSEQ_1.Seg n) →
        ∃ x r, x ∈ M.carrier ∧ XREAL_0.isReal r ∧ TARSKI.union F' ⊆ METRIC_1.Ball M x r := by
    refine NAT_1.sch_Ind (fun n => ∀ F', SETFAM_1.isSubsetFamily F' M.carrier → TOPMETR.isBallFamily M F' →
      (∃ p, FINSEQ_1.isFinSequence p ∧ RELAT_1.rng p = F' ∧ RELAT_1.dom p = FINSEQ_1.Seg n) →
      ∃ x r, x ∈ M.carrier ∧ XREAL_0.isReal r ∧ TARSKI.union F' ⊆ METRIC_1.Ball M x r) ?_ ?_
    · intro F' _ _ ⟨p, hp, hrng, hdom⟩
      have hx0 : ∃ x, x ∈ M.carrier := Classical.byContradiction fun h => hMne (XBOOLE_0.empty_eq h)
      obtain ⟨x, hxM⟩ := hx0
      refine ⟨x, ∅, hxM, zero_isReal, fun t ht => ?_⟩
      obtain ⟨A, _, hAF'⟩ := (TARSKI.def4 F' t).mp ht
      obtain ⟨s, hsd, _⟩ := (FUNCT_1.def3 hp.1.2).mp (hrng.symm ▸ hAF')
      rw [hdom] at hsd
      have hsN := FINSEQ_1.seg_subset_NAT ∅ s hsd
      have ⟨h1s, hs0⟩ := (FINSEQ_1.th1 hsN).mp hsd
      exact (zero_lt_one.2 (XXREAL_0.th1 (real_isExtReal zero_isReal) (real_isExtReal one_isReal) zero_lt_one.1
        (real_le_trans one_isReal (NUMBERS.th19 s hsN) zero_isReal h1s hs0))).elim
    · intro n hn ih F' hF'fam hF'ball ⟨p, hp, hrng, hdom⟩
      obtain ⟨G, hGfam, _, hGball, q, hq, hqrng, hqdom, x1, r1, hx1M, hr1R, hsub⟩ :=
        th2 hn hF'fam hp hF'ball hrng hdom
      obtain ⟨x2, r2, hx2M, hr2R, hGsub⟩ := ih G hGfam hGball ⟨q, hq, hqrng, hqdom⟩
      obtain ⟨x, r, hxM, hrR, h12sub⟩ := th1 hM hx1M hx2M hr1R hr2R
      refine ⟨x, r, hxM, hrR, fun t ht => h12sub t ?_⟩
      rcases (XBOOLE_0.def3 _ _ t).mp (hsub t ht) with htG | ht1
      · exact (XBOOLE_0.def3 _ _ t).mpr (Or.inr (hGsub t htG))
      · exact (XBOOLE_0.def3 _ _ t).mpr (Or.inl ht1)
  obtain ⟨p, hp, hrng⟩ := finset_exists_finseq hFfin
  exact hind (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp) F hFfam hFball
    ⟨p, hp, hrng, (FINSEQ_1.def3 hp).symm⟩

/-! ## Continuous Images of Compact Subsets (`Th4`–`Th10`) -/

/-- `WEIERSTR:4` (`Th4`) — if `f : T → S` is continuous and `B` is an open family in `S`, then `f"B` is open in `T`. -/
theorem th4 {T S : PRE_TOPC.TopStruct.{u}} {f B : TarskiSet.{u}}
    (hSne : S.carrier ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hcont : PRE_TOPC.isContinuous T S f)
    (hBfam : SETFAM_1.isSubsetFamily B S.carrier) (hBopen : TOPS_2.isOpenFamily S B) :
    TOPS_2.isOpenFamily T (TOPS_2.preimageFamily T.toOneSorted f B) := by
  intro P hP
  obtain ⟨_, Q, hQB, rfl⟩ := (AXIOMS.sep_iff _ _ P).mp hP
  have hQsub : Q ⊆ S.carrier := (ZFMISC_1.def1 S.carrier Q).mp (hBfam Q hQB)
  exact (TOPS_2.th43 hf (fun h0 => (hSne h0).elim)).mp hcont Q hQsub (hBopen Q hQB)

/-- `WEIERSTR:5` (`Th5`) — if `Q` is a finite subset-family of `S`, then `f"Q` is finite. -/
theorem th5 {T _S : PRE_TOPC.TopStruct.{u}} {f Q : TarskiSet.{u}} (hQfin : FINSET_1.isFinite Q) :
    FINSET_1.isFinite (TOPS_2.preimageFamily T.toOneSorted f Q) := by
  obtain ⟨g, hgf, hgdom, hgval⟩ := FUNCT_1.sch_Lambda Q (fun A => RELAT_1.invimage f A)
  have hsub : TOPS_2.preimageFamily T.toOneSorted f Q ⊆ RELAT_1.rng g := by
    intro P hP
    obtain ⟨_, A, hAQ, rfl⟩ := (AXIOMS.sep_iff _ _ P).mp hP
    exact (FUNCT_1.def3 hgf.2).mpr ⟨A, hgdom.symm ▸ hAQ, (hgval A hAQ).symm⟩
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng g) := FINSET_1.th8 hgf (hgdom.symm ▸ hQfin)
  exact FINSET_1.th1 hsub hrng_fin

/-- `WEIERSTR:6` (`Th6`) — if `P` is a finite subset-family of `T`, then `f.:P` is finite. -/
theorem th6 {_T S : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}} (hPfin : FINSET_1.isFinite P) :
    FINSET_1.isFinite (imageFamily S.toOneSorted f P) := by
  obtain ⟨g, hgf, hgdom, hgval⟩ := FUNCT_1.sch_Lambda P (fun A => RELAT_1.image f A)
  have hsub : imageFamily S.toOneSorted f P ⊆ RELAT_1.rng g := by
    intro Q hQ
    obtain ⟨_, A, hAP, rfl⟩ := (AXIOMS.sep_iff _ _ Q).mp hQ
    exact (FUNCT_1.def3 hgf.2).mpr ⟨A, hgdom.symm ▸ hAP, (hgval A hAP).symm⟩
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng g) := FINSET_1.th8 hgf (hgdom.symm ▸ hPfin)
  exact FINSET_1.th1 hsub hrng_fin

/-- `WEIERSTR:7` (`Th7`) — a finite subcover of `P` from `f"F` induces a finite subcover of `f.:P` from `F`. -/
theorem th7 {T S : PRE_TOPC.TopStruct.{u}} {f P F : TarskiSet.{u}}
    (_hSne : S.carrier ≠ ∅) (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hFfam : SETFAM_1.isSubsetFamily F S.carrier)
    (hB : ∃ B, SETFAM_1.isSubsetFamily B T.carrier ∧
      B ⊆ TOPS_2.preimageFamily T.toOneSorted f F ∧
      SETFAM_1.isCover B P ∧ FINSET_1.isFinite B) :
    ∃ G, SETFAM_1.isSubsetFamily G S.carrier ∧ G ⊆ F ∧
      SETFAM_1.isCover G (RELAT_1.image f P) ∧ FINSET_1.isFinite G := by
  obtain ⟨B, _, hBsub, hBcov, hBfin⟩ := hB
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hch : ∀ A, A ∈ B → ∃ Q, Q ∈ F ∧ A = RELAT_1.invimage f Q := fun A hA =>
    ((AXIOMS.sep_iff _ _ A).mp (hBsub A hA)).2
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun A =>
    if h : A ∈ B then Classical.choose (hch A h) else ∅
  obtain ⟨g, hgf, hgdom, hgval⟩ := FUNCT_1.sch_Lambda B pick
  let G := RELAT_1.rng g
  have hGsub : G ⊆ F := by
    intro Q hQ
    obtain ⟨A, hAd, rfl⟩ := (FUNCT_1.def3 hgf.2).mp hQ
    have hAB : A ∈ B := hgdom ▸ hAd
    rw [hgval A hAB]
    unfold pick; rw [dite_eq_left hAB]
    exact (Classical.choose_spec (hch A hAB)).1
  have hGfam : SETFAM_1.isSubsetFamily G S.carrier := fun Q hQ => hFfam Q (hGsub Q hQ)
  have hGfin : FINSET_1.isFinite G := FINSET_1.th8 hgf (hgdom.symm ▸ hBfin)
  have hGcov : SETFAM_1.isCover G (RELAT_1.image f P) := by
    intro y hy
    obtain ⟨x, _, hxP, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hy
    obtain ⟨A, hxA, hAB⟩ := (TARSKI.def4 B x).mp (hBcov x hxP)
    have hspec := Classical.choose_spec (hch A hAB)
    let Q := Classical.choose (hch A hAB)
    have hQG : Q ∈ G := (FUNCT_1.def3 hgf.2).mpr ⟨A, hgdom.symm ▸ hAB, by rw [hgval A hAB]; unfold pick; rw [dite_eq_left hAB]⟩
    have hxinv : x ∈ RELAT_1.invimage f Q := hspec.2 ▸ hxA
    have hyQ : FUNCT_1.apply f x ∈ Q := ((FUNCT_1.def7 hffun.2).mp hxinv).2
    exact (TARSKI.def4 G _).mpr ⟨Q, hyQ, hQG⟩
  exact ⟨G, hGfam, hGsub, hGcov, hGfin⟩

/-- `WEIERSTR:8` (`Th8`) — continuous image of a compact subset is compact. -/
theorem th8 {T S : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hSne : S.carrier ≠ ∅) (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hPsub : P ⊆ T.carrier) (hPcomp : COMPTS_1.isCompactSubset T P)
    (hcont : PRE_TOPC.isContinuous T S f) :
    COMPTS_1.isCompactSubset S (RELAT_1.image f P) := by
  intro F hFfam hFcov hFopen
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hfdom : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hpreFam : SETFAM_1.isSubsetFamily (TOPS_2.preimageFamily T.toOneSorted f F) T.carrier :=
    TOPS_2.th42 T.toOneSorted f F
  have hpreOpen : TOPS_2.isOpenFamily T (TOPS_2.preimageFamily T.toOneSorted f F) :=
    th4 hSne hf hcont hFfam hFopen
  have hpreCov : SETFAM_1.isCover (TOPS_2.preimageFamily T.toOneSorted f F) P := by
    intro x hxP
    have hfx : FUNCT_1.apply f x ∈ RELAT_1.image f P :=
      (FUNCT_1.def6 hffun.2).mpr ⟨x, hfdom.symm ▸ hPsub x hxP, hxP, rfl⟩
    obtain ⟨Q, hfxQ, hQF⟩ := (TARSKI.def4 F _).mp (hFcov _ hfx)
    have hinv_sub : RELAT_1.invimage f Q ⊆ T.carrier := fun z hz => hfdom ▸ ((FUNCT_1.def7 hffun.2).mp hz).1
    have hinv_mem : RELAT_1.invimage f Q ∈ TOPS_2.preimageFamily T.toOneSorted f F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr hinv_sub, Q, hQF, rfl⟩
    have hxinv : x ∈ RELAT_1.invimage f Q := (FUNCT_1.def7 hffun.2).mpr ⟨hfdom.symm ▸ hPsub x hxP, hfxQ⟩
    exact (TARSKI.def4 _ x).mpr ⟨RELAT_1.invimage f Q, hxinv, hinv_mem⟩
  obtain ⟨B, hBfam, hBsub, hBcov, hBfin⟩ := hPcomp _ hpreFam hpreCov hpreOpen
  exact th7 hSne hf hFfam ⟨B, hBfam, hBsub, hBcov, hBfin⟩

/-- `WEIERSTR:9` (`Th9`) — continuous real-valued image of a compact subset is compact in `R^1`. -/
theorem th9 {T : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier TOPMETR.R1.carrier)
    (hPsub : P ⊆ T.carrier) (hPcomp : COMPTS_1.isCompactSubset T P)
    (hcont : PRE_TOPC.isContinuous T TOPMETR.R1 f) :
    COMPTS_1.isCompactSubset TOPMETR.R1 (RELAT_1.image f P) :=
  th8 (fun h0 => not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ zero_isReal)) hf hPsub hPcomp hcont

/-- `WEIERSTR:10` (`Th10`) — continuous real-valued image of a compact subset of `TOP-REAL 2` is compact in `R^1`. -/
theorem th10 {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (EUCLID.TOP_REAL CARD_1.num2 num2_isNat).toTopStruct.carrier TOPMETR.R1.carrier)
    (hPsub : P ⊆ (EUCLID.TOP_REAL CARD_1.num2 num2_isNat).toTopStruct.carrier)
    (hPcomp : COMPTS_1.isCompactSubset (EUCLID.TOP_REAL CARD_1.num2 num2_isNat).toTopStruct P)
    (hcont : PRE_TOPC.isContinuous (EUCLID.TOP_REAL CARD_1.num2 num2_isNat).toTopStruct TOPMETR.R1 f) :
    COMPTS_1.isCompactSubset TOPMETR.R1 (RELAT_1.image f P) :=
  th9 hf hPsub hPcomp hcont

/-! ## Compact Subsets of `R^1` and Extreme Value Theorem (`Def1`–`Def3`, `Lm1`, `Th11`–`Th15`) -/

/-- `WEIERSTR:def 1` (`Def1`) — `[#](P)`, viewing a subset `P` of `R^1` as a subset of `REAL`. -/
def carrierOf (P : TarskiSet.{u}) : TarskiSet.{u} := P

/-- `WEIERSTR:def 2` (`Def2`) — `upper_bound(P)` for a subset `P` of `R^1`. -/
noncomputable def upperBound (P : TarskiSet.{u}) : TarskiSet.{u} :=
  SEQ_4.upperBound (carrierOf P)

/-- `WEIERSTR:def 3` (`Def3`) — `lower_bound(P)` for a subset `P` of `R^1`. -/
noncomputable def lowerBound (P : TarskiSet.{u}) : TarskiSet.{u} :=
  SEQ_4.lowerBound (carrierOf P)

/-- `WEIERSTR:11` (`Th11`) — every compact subset of `R^1` is real-bounded. -/
theorem th11 {P : TarskiSet.{u}} (hPsub : P ⊆ TOPMETR.R1.carrier)
    (hPcomp : COMPTS_1.isCompactSubset TOPMETR.R1 P) :
    XXREAL_2.isRealBounded (carrierOf P) := by
  have hRne : METRIC_1.RealSpace.{u}.carrier ≠ ∅ := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hRS := METRIC_1.RealSpace_isMetrSpace.{u, u}.2
  let F := AXIOMS.sep (ZFMISC_1.bool TOPMETR.R1.carrier)
    (fun B => ∃ x, x ∈ P ∧ B = METRIC_1.Ball METRIC_1.RealSpace x FUNCT_3.one)
  have hFfam : SETFAM_1.isSubsetFamily F TOPMETR.R1.carrier := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
  have hFopen : TOPS_2.isOpenFamily TOPMETR.R1 F := by
    intro B hB
    obtain ⟨_, x, hxP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    exact PCOMPS_1.th29 hRS.2.2.2 (SUBSET_1.isElement_of (hPsub x hxP)) one_isReal
  have hFcov : SETFAM_1.isCover F P := by
    intro x hxP
    have hxB : x ∈ METRIC_1.Ball METRIC_1.RealSpace x FUNCT_3.one := by
      refine (METRIC_1.th11 (SUBSET_1.isElement_of (hPsub x hxP)) (SUBSET_1.isElement_of (hPsub x hxP))).mpr ?_
      unfold METRIC_1.dist; rw [hRS.1 x (SUBSET_1.isElement_of (hPsub x hxP))]; exact ⟨hRne, zero_lt_one⟩
    have hBF : METRIC_1.Ball METRIC_1.RealSpace x FUNCT_3.one ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (METRIC_1.Ball_sub METRIC_1.RealSpace x FUNCT_3.one), x, hxP, rfl⟩
    exact (TARSKI.def4 F x).mpr ⟨_, hxB, hBF⟩
  obtain ⟨G, hGfam, hGsub, hGcov, hGfin⟩ := hPcomp F hFfam hFcov hFopen
  have hGball : TOPMETR.isBallFamily METRIC_1.RealSpace G := by
    intro B hB
    obtain ⟨_, x, hxP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp (hGsub B hB)
    exact ⟨x, FUNCT_3.one, hPsub x hxP, one_isReal, rfl⟩
  obtain ⟨c, r, hcR, hrR, hGball_sub⟩ := th3 hRS hRne hGfam hGfin hGball
  have habsR : XREAL_0.isReal (COMPLEX1.cabs r) := COMPLEX1.cabs_isReal r
  have hloR : XREAL_0.isReal (XCMPLX_0.sub c (COMPLEX1.cabs r)) := real_sub_isReal hcR habsR
  have hhiR : XREAL_0.isReal (XCMPLX_0.add c (COMPLEX1.cabs r)) := real_add_isReal hcR habsR
  refine ⟨⟨XCMPLX_0.sub c (COMPLEX1.cabs r), hloR, real_isExtReal hloR, fun y hyP => ?_⟩,
          ⟨XCMPLX_0.add c (COMPLEX1.cabs r), hhiR, real_isExtReal hhiR, fun y hyP => ?_⟩⟩
  · have hyR : XREAL_0.isReal y := hPsub y hyP
    have hyB : y ∈ METRIC_1.Ball METRIC_1.RealSpace c r := hGball_sub y (hGcov y hyP)
    have hdist : XXREAL_0.lt (METRIC_1.dist METRIC_1.RealSpace c y) r :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hcR) (SUBSET_1.isElement_of hyR)).mp hyB).2
    rw [TOPMETR.th11 hcR hyR rfl rfl] at hdist
    have hle_abs : XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub c y)) (COMPLEX1.cabs r) :=
      (real_lt_le_trans (COMPLEX1.cabs_isReal _) hrR habsR hdist (ABSVALUE.th4 hrR).2).1
    have hcy_le : XXREAL_0.le (XCMPLX_0.sub c y) (COMPLEX1.cabs r) :=
      real_le_trans (real_sub_isReal hcR hyR) (COMPLEX1.cabs_isReal _) habsR
        (ABSVALUE.th4 (real_sub_isReal hcR hyR)).2 hle_abs
    have h1 := (XREAL_1.th6 (real_sub_isReal hcR hyR) habsR hyR).mp hcy_le
    rw [← XCMPLX_1.th27 (real_isComplex hcR) (real_isComplex hyR)] at h1
    have h2 := (XREAL_1.th9 hcR (real_add_isReal habsR hyR) habsR).mp h1
    rw [XCMPLX_0.add_comm (real_isComplex habsR) (real_isComplex hyR),
        ← XCMPLX_1.th26 (real_isComplex hyR) (real_isComplex habsR)] at h2
    exact h2
  · have hyR : XREAL_0.isReal y := hPsub y hyP
    have hyB : y ∈ METRIC_1.Ball METRIC_1.RealSpace c r := hGball_sub y (hGcov y hyP)
    have hdist : XXREAL_0.lt (METRIC_1.dist METRIC_1.RealSpace c y) r :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hcR) (SUBSET_1.isElement_of hyR)).mp hyB).2
    have hsym : METRIC_1.dist METRIC_1.RealSpace c y = METRIC_1.dist METRIC_1.RealSpace y c := hRS.2.2.1 c y (SUBSET_1.isElement_of hcR) (SUBSET_1.isElement_of hyR)
    rw [hsym, TOPMETR.th11 hyR hcR rfl rfl] at hdist
    have hle_abs : XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub y c)) (COMPLEX1.cabs r) :=
      (real_lt_le_trans (COMPLEX1.cabs_isReal _) hrR habsR hdist (ABSVALUE.th4 hrR).2).1
    have hyc_le : XXREAL_0.le (XCMPLX_0.sub y c) (COMPLEX1.cabs r) :=
      real_le_trans (real_sub_isReal hyR hcR) (COMPLEX1.cabs_isReal _) habsR
        (ABSVALUE.th4 (real_sub_isReal hyR hcR)).2 hle_abs
    have h1 := (XREAL_1.th6 (real_sub_isReal hyR hcR) habsR hcR).mp hyc_le
    rw [← XCMPLX_1.th27 (real_isComplex hyR) (real_isComplex hcR),
        XCMPLX_0.add_comm (real_isComplex habsR) (real_isComplex hcR)] at h1
    exact h1

/-- `WEIERSTR:12` (`Th12`) — every compact subset of `R^1` is sequentially closed in `REAL`. -/
theorem th12 {P : TarskiSet.{u}} (hPsub : P ⊆ TOPMETR.R1.carrier)
    (hPcomp : COMPTS_1.isCompactSubset TOPMETR.R1 P) :
    RCOMP_1.isClosed (carrierOf P) := by
  have hRne : METRIC_1.RealSpace.{u}.carrier ≠ ∅ := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hRS := METRIC_1.RealSpace_isMetrSpace.{u, u}.2
  intro s1 hs1 hrng hconv
  let g := SEQ_2.lim s1
  have hgR : XREAL_0.isReal g := SEQ_2.lim_isReal hs1 hconv
  refine Classical.byContradiction fun hgnotP => ?_
  have htwoR : XREAL_0.isReal (NUMBERS.two : TarskiSet.{u}) :=
    NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2))
  have h02 : XXREAL_0.lt (∅ : TarskiSet.{u}) (NUMBERS.two : TarskiSet.{u}) := by
    have h2nat : ORDINAL1.isNatural (NUMBERS.two : TarskiSet.{u}) := ORDINAL1.succ_isNatural ARYTM_3.lm2
    refine ⟨NAT_1.th2 h2nat, fun h => ?_⟩
    have h1in2 : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.two := ORDINAL1.th6 FUNCT_3.one
    rw [← h] at h1in2
    exact (XBOOLE_0.empty_iff _).mp h1in2
  let rad : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    XCMPLX_0.div (COMPLEX1.cabs (XCMPLX_0.sub x g)) NUMBERS.two
  let F := AXIOMS.sep (ZFMISC_1.bool TOPMETR.R1.carrier)
    (fun B => ∃ x, x ∈ P ∧ B = METRIC_1.Ball METRIC_1.RealSpace x (rad x))
  have hFfam : SETFAM_1.isSubsetFamily F TOPMETR.R1.carrier := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
  have hrad_pos : ∀ x, x ∈ P → XREAL_0.isReal (rad x) ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) (rad x) := by
    intro x hxP
    have hxR : XREAL_0.isReal x := hPsub x hxP
    have hxg_ne : XCMPLX_0.sub x g ≠ ∅ := fun h0 => by
      have h := congrArg (fun z => XCMPLX_0.add z g) h0
      rw [← XCMPLX_1.th27 (real_isComplex hxR) (real_isComplex hgR), real_zero_add hgR] at h
      have hgP : g ∈ carrierOf P := by rw [← h]; exact hxP
      exact hgnotP hgP
    have habs_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (COMPLEX1.cabs (XCMPLX_0.sub x g)) :=
      ⟨COMPLEX1.th46 (real_isComplex (real_sub_isReal hxR hgR)),
       fun h0 => hxg_ne (COMPLEX1.th45 (real_isComplex (real_sub_isReal hxR hgR)) h0.symm)⟩
    have hrR : XREAL_0.isReal (rad x) := XREAL_0.div_isReal (COMPLEX1.cabs_isReal _) htwoR
    exact ⟨hrR, XREAL_1.th139 (COMPLEX1.cabs_isReal _) htwoR habs_pos h02⟩
  have hFopen : TOPS_2.isOpenFamily TOPMETR.R1 F := by
    intro B hB
    obtain ⟨_, x, hxP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    exact PCOMPS_1.th29 hRS.2.2.2 (SUBSET_1.isElement_of (hPsub x hxP)) (hrad_pos x hxP).1
  have hFcov : SETFAM_1.isCover F P := by
    intro x hxP
    have hxB : x ∈ METRIC_1.Ball METRIC_1.RealSpace x (rad x) := by
      refine (METRIC_1.th11 (SUBSET_1.isElement_of (hPsub x hxP)) (SUBSET_1.isElement_of (hPsub x hxP))).mpr ?_
      unfold METRIC_1.dist; rw [hRS.1 x (SUBSET_1.isElement_of (hPsub x hxP))]; exact ⟨hRne, (hrad_pos x hxP).2⟩
    have hBF : METRIC_1.Ball METRIC_1.RealSpace x (rad x) ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (METRIC_1.Ball_sub METRIC_1.RealSpace x (rad x)), x, hxP, rfl⟩
    exact (TARSKI.def4 F x).mpr ⟨_, hxB, hBF⟩
  obtain ⟨G, _, hGsub, hGcov, hGfin⟩ := hPcomp F hFfam hFcov hFopen
  have heventual_B : ∀ B, B ∈ G → ∃ N, ORDINAL1.isNatural N ∧
      ∀ m, ORDINAL1.isNatural m → XXREAL_0.le N m → FUNCT_1.apply s1 m ∉ B := by
    intro B hBG
    obtain ⟨_, x, hxP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp (hGsub B hBG)
    have hxR : XREAL_0.isReal x := hPsub x hxP
    have ⟨hrR, hrpos⟩ := hrad_pos x hxP
    obtain ⟨N, hN, hNspec⟩ := (SEQ_2.def7 hs1 hconv hgR).mp rfl (rad x) hrR hrpos
    refine ⟨N, hN, fun m hm hNm hmB => ?_⟩
    have hs1dom : RELAT_1.dom s1 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hs1 hRne
    have hsmR : XREAL_0.isReal (FUNCT_1.apply s1 m) :=
      hPsub _ (hrng _ ((FUNCT_1.def3 hs1.1.1.2).mpr ⟨m, hs1dom.symm ▸ (ORDINAL1.def12 m).mp hm, rfl⟩))
    have hd1 : XXREAL_0.lt (METRIC_1.dist METRIC_1.RealSpace x (FUNCT_1.apply s1 m)) (rad x) :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hxR) (SUBSET_1.isElement_of hsmR)).mp hmB).2
    have hd2 : XXREAL_0.lt (METRIC_1.dist METRIC_1.RealSpace (FUNCT_1.apply s1 m) g) (rad x) := by
      rw [TOPMETR.th11 hsmR hgR rfl rfl]; exact hNspec m hm hNm
    have htri : XXREAL_0.le (METRIC_1.dist METRIC_1.RealSpace x g)
        (XCMPLX_0.add (METRIC_1.dist METRIC_1.RealSpace x (FUNCT_1.apply s1 m))
                      (METRIC_1.dist METRIC_1.RealSpace (FUNCT_1.apply s1 m) g)) :=
      hRS.2.2.2 x (FUNCT_1.apply s1 m) g (SUBSET_1.isElement_of hxR) (SUBSET_1.isElement_of hsmR) (SUBSET_1.isElement_of hgR)
    have hsum_lt : XXREAL_0.lt (XCMPLX_0.add (METRIC_1.dist METRIC_1.RealSpace x (FUNCT_1.apply s1 m))
                                             (METRIC_1.dist METRIC_1.RealSpace (FUNCT_1.apply s1 m) g))
                               (XCMPLX_0.add (rad x) (rad x)) :=
      real_add_le_add_lt (METRIC_1.dist_isReal (SUBSET_1.isElement_of hxR) (SUBSET_1.isElement_of hsmR)) hrR
        (METRIC_1.dist_isReal (SUBSET_1.isElement_of hsmR) (SUBSET_1.isElement_of hgR)) hrR hd1.1 hd2
    have h2rad : XCMPLX_0.add (rad x) (rad x) = COMPLEX1.cabs (XCMPLX_0.sub x g) :=
      XCMPLX_1.th65 (real_isComplex (COMPLEX1.cabs_isReal (XCMPLX_0.sub x g)))
    have hlt_self : XXREAL_0.lt (COMPLEX1.cabs (XCMPLX_0.sub x g)) (COMPLEX1.cabs (XCMPLX_0.sub x g)) := by
      have h := real_le_lt_trans (METRIC_1.dist_isReal (SUBSET_1.isElement_of hxR) (SUBSET_1.isElement_of hgR))
        (real_add_isReal (METRIC_1.dist_isReal (SUBSET_1.isElement_of hxR) (SUBSET_1.isElement_of hsmR))
                         (METRIC_1.dist_isReal (SUBSET_1.isElement_of hsmR) (SUBSET_1.isElement_of hgR)))
        (real_add_isReal hrR hrR) htri hsum_lt
      rwa [TOPMETR.th11 hxR hgR rfl rfl, h2rad] at h
    exact hlt_self.2 rfl
  have heventual_G : ∃ N, ORDINAL1.isNatural N ∧
      ∀ m, ORDINAL1.isNatural m → XXREAL_0.le N m → FUNCT_1.apply s1 m ∉ TARSKI.union G := by
    obtain ⟨p, hp, hrngp⟩ := finset_exists_finseq hGfin
    have hind : ∀ k, ORDINAL1.isNatural k → XXREAL_0.le k (FINSEQ_1.len p) →
        ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → XXREAL_0.le N m →
          ∀ j, ORDINAL1.isNatural j → XXREAL_0.le FUNCT_3.one j → XXREAL_0.le j k →
            FUNCT_1.apply s1 m ∉ FUNCT_1.apply p j := by
      refine NAT_1.sch_Ind (fun k => XXREAL_0.le k (FINSEQ_1.len p) →
        ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → XXREAL_0.le N m →
          ∀ j, ORDINAL1.isNatural j → XXREAL_0.le FUNCT_3.one j → XXREAL_0.le j k →
            FUNCT_1.apply s1 m ∉ FUNCT_1.apply p j) ?_ ?_
      · intro _
        refine ⟨∅, ORDINAL1.empty_isNatural, fun _ _ _ j hj h1j hj0 _ => ?_⟩
        exact zero_lt_one.2 (XXREAL_0.th1 (real_isExtReal zero_isReal) (real_isExtReal one_isReal) zero_lt_one.1
          (real_le_trans one_isReal (NUMBERS.th19 j hj) zero_isReal h1j hj0))
      · intro k hk ih hk1le
        have hkle : XXREAL_0.le k (FINSEQ_1.len p) :=
          real_le_trans (NUMBERS.th19 k hk) (NUMBERS.th19 _ (NAT_1.add_isNatural hk one_isNat))
            (NUMBERS.th19 _ (FINSEQ_1.len_isNatural hp)) (NAT_1.th11 hk one_isNat) hk1le
        obtain ⟨N1, hN1, hN1spec⟩ := ih hkle
        have hk1_dom : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom p := by
          rw [← FINSEQ_1.def3 hp]
          refine (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr ⟨?_, hk1le⟩
          rw [XCMPLX_0.add_comm (real_isComplex (NUMBERS.th19 k hk)) (real_isComplex one_isReal)]
          exact NAT_1.th11 one_isNat hk
        have hpk1G : FUNCT_1.apply p (XCMPLX_0.add k FUNCT_3.one) ∈ G :=
          hrngp ▸ (FUNCT_1.def3 hp.1.2).mpr ⟨_, hk1_dom, rfl⟩
        obtain ⟨N2, hN2, hN2spec⟩ := heventual_B _ hpk1G
        refine ⟨XCMPLX_0.add N1 N2, NAT_1.add_isNatural hN1 hN2, fun m hm hNm j hj h1j hjk1 => ?_⟩
        have hN1m : XXREAL_0.le N1 m :=
          real_le_trans (NUMBERS.th19 N1 hN1) (NUMBERS.th19 _ (NAT_1.add_isNatural hN1 hN2))
            (NUMBERS.th19 m hm) (NAT_1.th11 hN1 hN2) hNm
        have hN2m : XXREAL_0.le N2 m := by
          have h := NAT_1.th11 hN2 hN1
          rw [XCMPLX_0.add_comm (real_isComplex (NUMBERS.th19 N2 hN2)) (real_isComplex (NUMBERS.th19 N1 hN1))] at h
          exact real_le_trans (NUMBERS.th19 N2 hN2) (NUMBERS.th19 _ (NAT_1.add_isNatural hN1 hN2))
            (NUMBERS.th19 m hm) h hNm
        by_cases hjeq : j = XCMPLX_0.add k FUNCT_3.one
        · rw [hjeq]; exact hN2spec m hm hN2m
        · have hjlt : XXREAL_0.lt j (XCMPLX_0.add k FUNCT_3.one) := ⟨hjk1, hjeq⟩
          have hjk : XXREAL_0.le j k := (NAT_1.th13 hj hk).mp hjlt
          exact hN1spec m hm hN1m j hj h1j hjk
    obtain ⟨N, hN, hNspec⟩ := hind (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp)
      (XXREAL_0.le_refl (real_isExtReal (NUMBERS.th19 _ (FINSEQ_1.len_isNatural hp))))
    refine ⟨N, hN, fun m hm hNm hmem => ?_⟩
    obtain ⟨B, hsmB, hBG⟩ := (TARSKI.def4 G _).mp hmem
    obtain ⟨j, hjd, hjB⟩ := (FUNCT_1.def3 hp.1.2).mp (hrngp.symm ▸ hBG)
    have hjN := FINSEQ_1.seg_subset_NAT _ j ((FINSEQ_1.def3 hp) ▸ hjd)
    have ⟨h1j, hjl⟩ := (FINSEQ_1.th1 hjN).mp ((FINSEQ_1.def3 hp) ▸ hjd)
    exact hNspec m hm hNm j hjN h1j hjl (hjB.symm ▸ hsmB)
  obtain ⟨N, hN, hNspec⟩ := heventual_G
  have hs1dom : RELAT_1.dom s1 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hs1 hRne
  have hsNP : FUNCT_1.apply s1 N ∈ P :=
    hrng _ ((FUNCT_1.def3 hs1.1.1.2).mpr ⟨N, hs1dom.symm ▸ (ORDINAL1.def12 N).mp hN, rfl⟩)
  exact hNspec N hN (XXREAL_0.le_refl (real_isExtReal (NUMBERS.th19 N hN))) (hGcov _ hsNP)

/-- `WEIERSTR:13` (`Th13`) — every compact subset of `R^1` is sequentially compact in `REAL`. -/
theorem th13 {P : TarskiSet.{u}} (hPsub : P ⊆ TOPMETR.R1.carrier)
    (hPcomp : COMPTS_1.isCompactSubset TOPMETR.R1 P) :
    RCOMP_1.isCompact (carrierOf P) := by
  have hbd := th11 hPsub hPcomp
  have hcl := th12 hPsub hPcomp
  intro s1 hs1 hrng
  obtain ⟨⟨lo, hloR, _, hlo_spec⟩, ⟨hi, hhiR, _, hhi_spec⟩⟩ := hbd
  have hs1_bd : COMSEQ_2.isBounded s1 := by
    let M := XCMPLX_0.add (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) FUNCT_3.one
    have haLo := COMPLEX1.cabs_isReal lo
    have haHi := COMPLEX1.cabs_isReal hi
    have hMR : XREAL_0.isReal M := real_add_isReal (real_add_isReal haLo haHi) one_isReal
    refine ⟨M, hMR, fun n hnd => ?_⟩
    have hsnP : FUNCT_1.apply s1 n ∈ P :=
      hrng _ ((FUNCT_1.def3 hs1.1.1.2).mpr ⟨n, hnd, rfl⟩)
    have hsnR : XREAL_0.isReal (FUNCT_1.apply s1 n) := hPsub _ hsnP
    have hlo_le : XXREAL_0.le lo (FUNCT_1.apply s1 n) := hlo_spec _ hsnP
    have hhi_le : XXREAL_0.le (FUNCT_1.apply s1 n) hi := hhi_spec _ hsnP
    have habs_le : XXREAL_0.le (COMPLEX1.cabs (FUNCT_1.apply s1 n)) (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) := by
      have h1 : XXREAL_0.le (XCMPLX_0.neg (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi))) (FUNCT_1.apply s1 n) := by
        have hneg_lo : XXREAL_0.le (XCMPLX_0.neg (COMPLEX1.cabs lo)) lo := (ABSVALUE.th4 hloR).1
        have hle_sum : XXREAL_0.le (COMPLEX1.cabs lo) (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) := by
          have h := real_add_le_add haLo haLo zero_isReal haHi
            (XXREAL_0.le_refl (real_isExtReal haLo)) (COMPLEX1.th46 (real_isComplex hhiR))
          rwa [real_add_zero haLo] at h
        have hneg_le : XXREAL_0.le (XCMPLX_0.neg (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi))) (XCMPLX_0.neg (COMPLEX1.cabs lo)) :=
          (XREAL_1.th24 haLo (real_add_isReal haLo haHi)).mp hle_sum
        exact real_le_trans (XREAL_0.neg_isReal (real_add_isReal haLo haHi)) (XREAL_0.neg_isReal haLo) hsnR
          hneg_le (real_le_trans (XREAL_0.neg_isReal haLo) hloR hsnR hneg_lo hlo_le)
      have h2 : XXREAL_0.le (FUNCT_1.apply s1 n) (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) := by
        have hhi_abs : XXREAL_0.le hi (COMPLEX1.cabs hi) := (ABSVALUE.th4 hhiR).2
        have hle_sum : XXREAL_0.le (COMPLEX1.cabs hi) (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) := by
          have h := real_add_le_add zero_isReal haLo haHi haHi
            (COMPLEX1.th46 (real_isComplex hloR)) (XXREAL_0.le_refl (real_isExtReal haHi))
          rwa [real_zero_add haHi] at h
        exact real_le_trans hsnR hhiR (real_add_isReal haLo haHi) hhi_le
          (real_le_trans hhiR haHi (real_add_isReal haLo haHi) hhi_abs hle_sum)
      exact (ABSVALUE.th5 hsnR (real_add_isReal haLo haHi)).mp ⟨h1, h2⟩
    have hltM : XXREAL_0.lt (XCMPLX_0.add (COMPLEX1.cabs lo) (COMPLEX1.cabs hi)) M := by
      have h := real_add_le_add_lt (real_add_isReal haLo haHi) (real_add_isReal haLo haHi) zero_isReal one_isReal
        (XXREAL_0.le_refl (real_isExtReal (real_add_isReal haLo haHi))) zero_lt_one
      rwa [real_add_zero (real_add_isReal haLo haHi)] at h
    exact real_le_lt_trans (COMPLEX1.cabs_isReal _) (real_add_isReal haLo haHi) hMR habs_le hltM
  obtain ⟨s2, hs2, hsubseq, hconv2⟩ := SEQ_4.th40 hs1 hs1_bd
  have hrng2 : RELAT_1.rng s2 ⊆ P := fun y hy => hrng y (VALUED_0.lm1 hsubseq y hy)
  exact ⟨s2, hs2, hsubseq, hconv2, hcl s2 hs2 hrng2 hconv2⟩

/-- `WEIERSTR:Lm1` — if `P ≠ ∅` is compact and `f : T → R^1` is continuous, then `f.:P` contains its `upper_bound` and `lower_bound`. -/
theorem lm1 {T : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier TOPMETR.R1.carrier)
    (hPsub : P ⊆ T.carrier) (hPne : P ≠ ∅)
    (hPcomp : COMPTS_1.isCompactSubset T P)
    (hcont : PRE_TOPC.isContinuous T TOPMETR.R1 f) :
    upperBound (RELAT_1.image f P) ∈ RELAT_1.image f P ∧
    lowerBound (RELAT_1.image f P) ∈ RELAT_1.image f P := by
  have hRne : TOPMETR.R1.{u}.carrier ≠ ∅ := fun h0 => not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ zero_isReal)
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hfdom : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hRne
  have himg_sub : RELAT_1.image f P ⊆ NUMBERS.REAL := fun y hy => by
    obtain ⟨x, hxdom, _, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hy
    exact FUNCT_2.th5 hf hRne (hfdom ▸ hxdom)
  have himg_ne : RELAT_1.image f P ≠ ∅ := fun h0 => by
    obtain ⟨x, hxP⟩ : ∃ x, x ∈ P := Classical.byContradiction fun h => hPne (XBOOLE_0.empty_eq h)
    have hfx : FUNCT_1.apply f x ∈ RELAT_1.image f P :=
      (FUNCT_1.def6 hffun.2).mpr ⟨x, hfdom.symm ▸ hPsub x hxP, hxP, rfl⟩
    rw [h0] at hfx; exact not_mem_empty _ hfx
  have himg_comp : RCOMP_1.isCompact (RELAT_1.image f P) :=
    th13 himg_sub (th9 hf hPsub hPcomp hcont)
  exact RCOMP_1.th14 himg_sub himg_ne himg_comp

/-- `WEIERSTR:14` (`Th14`, Weierstrass Maximum Theorem) — a continuous real function on a non-empty compact subset attains its `upper_bound`. -/
theorem th14 {T : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier TOPMETR.R1.carrier)
    (hPsub : P ⊆ T.carrier) (hPne : P ≠ ∅)
    (hPcomp : COMPTS_1.isCompactSubset T P)
    (hcont : PRE_TOPC.isContinuous T TOPMETR.R1 f) :
    ∃ x1, x1 ∈ T.carrier ∧ x1 ∈ P ∧ FUNCT_1.apply f x1 = upperBound (RELAT_1.image f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hmem := (lm1 hf hPsub hPne hPcomp hcont).1
  obtain ⟨x1, _, hx1P, hx1eq⟩ := (FUNCT_1.def6 hffun.2).mp hmem
  exact ⟨x1, hPsub x1 hx1P, hx1P, hx1eq.symm⟩

/-- `WEIERSTR:15` (`Th15`, Weierstrass Minimum Theorem) — a continuous real function on a non-empty compact subset attains its `lower_bound`. -/
theorem th15 {T : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier TOPMETR.R1.carrier)
    (hPsub : P ⊆ T.carrier) (hPne : P ≠ ∅)
    (hPcomp : COMPTS_1.isCompactSubset T P)
    (hcont : PRE_TOPC.isContinuous T TOPMETR.R1 f) :
    ∃ x2, x2 ∈ T.carrier ∧ x2 ∈ P ∧ FUNCT_1.apply f x2 = lowerBound (RELAT_1.image f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hmem := (lm1 hf hPsub hPne hPcomp hcont).2
  obtain ⟨x2, _, hx2P, hx2eq⟩ := (FUNCT_1.def6 hffun.2).mp hmem
  exact ⟨x2, hPsub x2 hx2P, hx2P, hx2eq.symm⟩


-- ============================================================================
-- Helpers: building real-valued functions on A and 1-Lipschitz continuity
-- ============================================================================

noncomputable def mkRealFunc (A : TarskiSet.{u}) (g : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product A NUMBERS.REAL) (fun p => ∃ y, y ∈ A ∧ p = TARSKI.pair y (g y))

private theorem mkRealFunc_isFunctionOf {A : TarskiSet.{u}} {g : TarskiSet.{u} → TarskiSet.{u}}
    (hg : ∀ y, y ∈ A → XREAL_0.isReal (g y)) :
    FUNCT_2.isFunctionOf (mkRealFunc A g) A TOPMETR.R1.carrier := by
  have hsub : mkRealFunc A g ⊆ ZFMISC_1.product A NUMBERS.REAL :=
    fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
  have hrel : RELAT_1.isRelation (mkRealFunc A g) := fun p hp => by
    obtain ⟨_, y, _, rfl⟩ := (AXIOMS.sep_iff _ _ p).mp hp
    exact ⟨y, g y, rfl⟩
  have hlike : FUNCT_1.isFunctionLike (mkRealFunc A g) := by
    intro a b1 b2 h1 h2
    obtain ⟨_, y1, _, heq1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, y2, _, heq2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    have h1' := XTUPLE_0.th1 heq1
    have h2' := XTUPLE_0.th1 heq2
    rw [h1'.2, h2'.2, ← h1'.1, ← h2'.1]
  have hdom : RELAT_1.dom (mkRealFunc A g) = A := by
    apply TARSKI.th1; intro y; constructor
    · intro hy
      obtain ⟨b, hpair⟩ := (RELAT_1.dom_iff (mkRealFunc A g) y).mp hy
      obtain ⟨_, y', hy', heq⟩ := (AXIOMS.sep_iff _ _ _).mp hpair
      exact (XTUPLE_0.th1 heq).1 ▸ hy'
    · intro hy
      refine (RELAT_1.dom_iff (mkRealFunc A g) y).mpr ⟨g y, ?_⟩
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hg y hy⟩, y, hy, rfl⟩
  exact ⟨⟨⟨hrel, hlike⟩, hsub⟩, ⟨fun _ => hdom, fun h => False.elim (METRIC_1.RealSpace_isMetrSpace.{u, u}.1 h)⟩⟩

private theorem mkRealFunc_apply {A : TarskiSet.{u}} {g : TarskiSet.{u} → TarskiSet.{u}}
    (hg : ∀ y, y ∈ A → XREAL_0.isReal (g y)) {y : TarskiSet.{u}} (hy : y ∈ A) :
    FUNCT_1.apply (mkRealFunc A g) y = g y := by
  have hf := mkRealFunc_isFunctionOf hg
  have hpair : TARSKI.pair y (g y) ∈ mkRealFunc A g :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hg y hy⟩, y, hy, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hpair).2.symm

private theorem mkRealFunc_uniq {A : TarskiSet.{u}} {g : TarskiSet.{u} → TarskiSet.{u}}
    (hg : ∀ y, y ∈ A → XREAL_0.isReal (g y)) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A TOPMETR.R1.carrier)
    (hspec : ∀ y, y ∈ A → FUNCT_1.apply f y = g y) :
    f = mkRealFunc A g := by
  have hRne : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hmk := mkRealFunc_isFunctionOf hg
  refine FUNCT_1.th2 hf.1.1 hmk.1.1 ?_ ?_
  · rw [FUNCT_2.functionOf_dom_eq hf hRne, FUNCT_2.functionOf_dom_eq hmk hRne]
  · intro y hy
    have hyA : y ∈ A := (FUNCT_2.functionOf_dom_eq hf hRne) ▸ hy
    rw [hspec y hyA, mkRealFunc_apply hg hyA]

private theorem image_sub_codomain {A B f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.image f P ⊆ B := by
  intro y hy
  obtain ⟨x, hpair, _⟩ := (RELAT_1.def13 f P y).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2

private theorem lipschitz1_continuous {M : METRIC_1.MetrStruct.{u}} {f : TarskiSet.{u}}
    (_hMne : M.carrier ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier)
    (hlip : ∀ p1 p2, p1 ∈ M.carrier → p2 ∈ M.carrier →
      XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub (FUNCT_1.apply f p1) (FUNCT_1.apply f p2)))
                  (METRIC_1.dist M p1 p2)) :
    PRE_TOPC.isContinuous (PCOMPS_1.TopSpaceMetr M) TOPMETR.R1 f := by
  have hRne : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hdom : RELAT_1.dom f = M.carrier := FUNCT_2.functionOf_dom_eq hf hRne
  refine (TOPS_2.th43 hf (fun h => False.elim (hRne h))).mpr ?_
  intro U hUsub hUopen
  have hUfam : ∀ x, x ∈ U → ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧
      METRIC_1.Ball METRIC_1.RealSpace x r ⊆ U := ((AXIOMS.sep_iff _ _ U).mp hUopen).2
  refine (AXIOMS.sep_iff _ _ (RELAT_1.invimage f U)).mpr ⟨?_, ?_⟩
  · exact (ZFMISC_1.def1 _ _).mpr fun z hz => hdom ▸ ((FUNCT_1.def7 hf.1.1.2).mp hz).1
  · intro y hy
    have hyM : y ∈ M.carrier := hdom ▸ ((FUNCT_1.def7 hf.1.1.2).mp hy).1
    have hfyU : FUNCT_1.apply f y ∈ U := ((FUNCT_1.def7 hf.1.1.2).mp hy).2
    have hfyR : XREAL_0.isReal (FUNCT_1.apply f y) := hUsub _ hfyU
    obtain ⟨r, hrR, hrpos, hBallU⟩ := hUfam (FUNCT_1.apply f y) hfyU
    refine ⟨r, hrR, hrpos, fun z hz => ?_⟩
    have hzM : z ∈ M.carrier := METRIC_1.Ball_sub M y r z hz
    have hdist_lt : XXREAL_0.lt (METRIC_1.dist M y z) r :=
      ((METRIC_1.th11 (SUBSET_1.isElement_of hyM) (SUBSET_1.isElement_of hzM)).mp hz).2
    have hfzR : XREAL_0.isReal (FUNCT_1.apply f z) :=
      (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hzM, rfl⟩))).2
    have habs_lt : XXREAL_0.lt (COMPLEX1.cabs (XCMPLX_0.sub (FUNCT_1.apply f y) (FUNCT_1.apply f z))) r :=
      real_le_lt_trans (COMPLEX1.cabs_isReal _)
        (METRIC_1.dist_isReal (SUBSET_1.isElement_of hyM) (SUBSET_1.isElement_of hzM)) hrR
        (hlip y z hyM hzM) hdist_lt
    have hfzBall : FUNCT_1.apply f z ∈ METRIC_1.Ball METRIC_1.RealSpace (FUNCT_1.apply f y) r := by
      refine (METRIC_1.th11 (SUBSET_1.isElement_of hfyR) (SUBSET_1.isElement_of hfzR)).mpr ⟨hRne, ?_⟩
      rwa [TOPMETR.th11 hfyR hfzR rfl rfl]
    exact (FUNCT_1.def7 hf.1.1.2).mpr ⟨hdom.symm ▸ hzM, hBallU _ hfzBall⟩

-- ============================================================================
-- Def4: dist(x) as a Function of TopSpaceMetr(M), R^1
-- ============================================================================

/-- `WEIERSTR:def 4` — `dist(x)`: the function `y ↦ dist(y, x)` from `TopSpaceMetr(M)` to `R^1`. -/
noncomputable def distPoint (M : METRIC_1.MetrStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  mkRealFunc M.carrier (fun y => METRIC_1.dist M y x)

theorem distPoint_isFunctionOf {M : METRIC_1.MetrStruct.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) :
    FUNCT_2.isFunctionOf (distPoint M x) (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier :=
  mkRealFunc_isFunctionOf fun _ hy =>
    METRIC_1.dist_isReal (SUBSET_1.isElement_of hy) (SUBSET_1.isElement_of hx)

/-- `WEIERSTR:def 4` specification: `(dist(x)).y = dist(y, x)`. -/
theorem def4 {M : METRIC_1.MetrStruct.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ M.carrier) (hy : y ∈ M.carrier) :
    FUNCT_1.apply (distPoint M x) y = METRIC_1.dist M y x :=
  mkRealFunc_apply (fun _ hy' => METRIC_1.dist_isReal (SUBSET_1.isElement_of hy') (SUBSET_1.isElement_of hx)) hy

/-- `WEIERSTR:def 4` uniqueness. -/
theorem distPoint_uniq {M : METRIC_1.MetrStruct.{u}} {x f : TarskiSet.{u}}
    (hx : x ∈ M.carrier)
    (hf : FUNCT_2.isFunctionOf f (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier)
    (hspec : ∀ y, y ∈ M.carrier → FUNCT_1.apply f y = METRIC_1.dist M y x) :
    f = distPoint M x :=
  mkRealFunc_uniq (fun _ hy' => METRIC_1.dist_isReal (SUBSET_1.isElement_of hy') (SUBSET_1.isElement_of hx)) hf hspec

-- ============================================================================
-- Th16–Th18: continuity and attainment of dist(x)
-- ============================================================================

/-- `WEIERSTR:16` — `dist(x)` is continuous. -/
theorem th16 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : x ∈ M.carrier) :
    PRE_TOPC.isContinuous (PCOMPS_1.TopSpaceMetr M) TOPMETR.R1 (distPoint M x) := by
  refine lipschitz1_continuous hMne (distPoint_isFunctionOf hx) ?_
  intro p1 p2 hp1 hp2
  rw [def4 hx hp1, def4 hx hp2]
  have hd1R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hx)
  have hd2R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hx)
  have hd12R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hp2)
  have htri1 : XXREAL_0.le (METRIC_1.dist M p1 x)
      (XCMPLX_0.add (METRIC_1.dist M p1 p2) (METRIC_1.dist M p2 x)) :=
    hM.2.2.2 p1 p2 x (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hx)
  have htri2 : XXREAL_0.le (METRIC_1.dist M p2 x)
      (XCMPLX_0.add (METRIC_1.dist M p2 p1) (METRIC_1.dist M p1 x)) :=
    hM.2.2.2 p2 p1 x (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hx)
  have hsym : METRIC_1.dist M p2 p1 = METRIC_1.dist M p1 p2 :=
    hM.2.2.1 p2 p1 (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hp1)
  rw [hsym] at htri2
  have hle1 : XXREAL_0.le (XCMPLX_0.sub (METRIC_1.dist M p1 x) (METRIC_1.dist M p2 x)) (METRIC_1.dist M p1 p2) := by
    have h := (XREAL_1.th9 hd1R (real_add_isReal hd12R hd2R) hd2R).mp htri1
    rwa [← XCMPLX_1.th26 (real_isComplex hd12R) (real_isComplex hd2R)] at h
  have hle2 : XXREAL_0.le (XCMPLX_0.neg (METRIC_1.dist M p1 p2))
      (XCMPLX_0.sub (METRIC_1.dist M p1 x) (METRIC_1.dist M p2 x)) := by
    have h1 := (XREAL_1.th9 hd2R (real_add_isReal hd12R hd1R) hd1R).mp htri2
    rw [← XCMPLX_1.th26 (real_isComplex hd12R) (real_isComplex hd1R)] at h1
    have h2 := (XREAL_1.th24 (real_sub_isReal hd2R hd1R) hd12R).mp h1
    have hneg_sub : XCMPLX_0.neg (XCMPLX_0.sub (METRIC_1.dist M p2 x) (METRIC_1.dist M p1 x)) =
        XCMPLX_0.sub (METRIC_1.dist M p1 x) (METRIC_1.dist M p2 x) :=
      XCMPLX_1.th142 (real_isComplex hd2R) (real_isComplex hd1R)
    rwa [hneg_sub] at h2
  exact (ABSVALUE.th5 (real_sub_isReal hd1R hd2R) hd12R).mp ⟨hle2, hle1⟩

/-- `WEIERSTR:17` — `dist(x)` attains its `upper_bound` on any nonempty compact subset `P`. -/
theorem th17 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {x P : TarskiSet.{u}} (hx : x ∈ M.carrier) (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P) :
    ∃ x1, x1 ∈ M.carrier ∧ x1 ∈ P ∧
      FUNCT_1.apply (distPoint M x) x1 = upperBound (RELAT_1.image (distPoint M x) P) :=
  th14 (distPoint_isFunctionOf hx) hPsub hPne hPcomp (th16 hM hMne hx)

/-- `WEIERSTR:18` — `dist(x)` attains its `lower_bound` on any nonempty compact subset `P`. -/
theorem th18 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {x P : TarskiSet.{u}} (hx : x ∈ M.carrier) (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P) :
    ∃ x2, x2 ∈ M.carrier ∧ x2 ∈ P ∧
      FUNCT_1.apply (distPoint M x) x2 = lowerBound (RELAT_1.image (distPoint M x) P) :=
  th15 (distPoint_isFunctionOf hx) hPsub hPne hPcomp (th16 hM hMne hx)

-- ============================================================================
-- Def5 & Def6: dist_max(P) and dist_min(P)
-- ============================================================================

private theorem distImage_bounds_isReal {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (hMne : M.carrier ≠ ∅) {P x : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hPne : P ≠ ∅)
    (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P) (hx : x ∈ M.carrier) :
    XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M x) P)) ∧
    XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M x) P)) := by
  have hRne : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hf := distPoint_isFunctionOf hx
  have himg_sub : RELAT_1.image (distPoint M x) P ⊆ TOPMETR.R1.carrier := image_sub_codomain hf
  have hbd := th11 himg_sub (th8 hRne hf hPsub hPcomp (th16 hM hMne hx))
  have hdom : RELAT_1.dom (distPoint M x) = M.carrier := FUNCT_2.functionOf_dom_eq hf hRne
  obtain ⟨p, hpP⟩ := XBOOLE_0.th7 hPne
  have himg_ne : RELAT_1.image (distPoint M x) P ≠ ∅ := fun h0 => by
    have hmem : METRIC_1.dist M p x ∈ RELAT_1.image (distPoint M x) P :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨p, hdom.symm ▸ hPsub p hpP, hpP, (def4 hx (hPsub p hpP)).symm⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  exact ⟨XXREAL_2.sup_isReal himg_sub himg_ne hbd.2,
         XXREAL_2.inf_isReal himg_sub himg_ne hbd.1⟩

/-- `WEIERSTR:def 5` — `dist_max(P)`: `x ↦ upper_bound((dist(x)).:P)`. -/
noncomputable def distMax (M : METRIC_1.MetrStruct.{u}) (P : TarskiSet.{u}) : TarskiSet.{u} :=
  mkRealFunc M.carrier (fun x =>
    if XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M x) P))
    then upperBound (RELAT_1.image (distPoint M x) P) else ∅)

/-- `WEIERSTR:def 6` — `dist_min(P)`: `x ↦ lower_bound((dist(x)).:P)`. -/
noncomputable def distMin (M : METRIC_1.MetrStruct.{u}) (P : TarskiSet.{u}) : TarskiSet.{u} :=
  mkRealFunc M.carrier (fun x =>
    if XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M x) P))
    then lowerBound (RELAT_1.image (distPoint M x) P) else ∅)

theorem distMax_isFunctionOf (M : METRIC_1.MetrStruct.{u}) (P : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (distMax M P) (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier :=
  mkRealFunc_isFunctionOf fun x _ => by
    by_cases h : XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M x) P))
    · simp [h]
    · simp [h]; exact zero_isReal

theorem distMin_isFunctionOf (M : METRIC_1.MetrStruct.{u}) (P : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (distMin M P) (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier :=
  mkRealFunc_isFunctionOf fun x _ => by
    by_cases h : XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M x) P))
    · simp [h]
    · simp [h]; exact zero_isReal

/-- `WEIERSTR:def 5` specification: `(dist_max(P)).x = upper_bound((dist(x)).:P)`. -/
theorem def5 {M : METRIC_1.MetrStruct.{u}} {P x : TarskiSet.{u}} (hx : x ∈ M.carrier)
    (hr : XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M x) P))) :
    FUNCT_1.apply (distMax M P) x = upperBound (RELAT_1.image (distPoint M x) P) := by
  have h := mkRealFunc_apply (A := M.carrier)
    (g := fun y => if XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M y) P))
                   then upperBound (RELAT_1.image (distPoint M y) P) else ∅)
    (fun y _ => by by_cases hy : XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M y) P)) <;> simp [hy, zero_isReal]) hx
  simpa [distMax, hr] using h

/-- `WEIERSTR:def 6` specification: `(dist_min(P)).x = lower_bound((dist(x)).:P)`. -/
theorem def6 {M : METRIC_1.MetrStruct.{u}} {P x : TarskiSet.{u}} (hx : x ∈ M.carrier)
    (hr : XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M x) P))) :
    FUNCT_1.apply (distMin M P) x = lowerBound (RELAT_1.image (distPoint M x) P) := by
  have h := mkRealFunc_apply (A := M.carrier)
    (g := fun y => if XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M y) P))
                   then lowerBound (RELAT_1.image (distPoint M y) P) else ∅)
    (fun y _ => by by_cases hy : XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M y) P)) <;> simp [hy, zero_isReal]) hx
  simpa [distMin, hr] using h

/-- `WEIERSTR:def 5` uniqueness. -/
theorem distMax_uniq {M : METRIC_1.MetrStruct.{u}} {P f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier)
    (hall : ∀ x, x ∈ M.carrier → XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M x) P)))
    (hspec : ∀ x, x ∈ M.carrier → FUNCT_1.apply f x = upperBound (RELAT_1.image (distPoint M x) P)) :
    f = distMax M P :=
  mkRealFunc_uniq
    (fun y _ => by by_cases hy : XREAL_0.isReal (upperBound (RELAT_1.image (distPoint M y) P)) <;> simp [hy, zero_isReal])
    hf (fun x hx => by simp [hall x hx, hspec x hx])

/-- `WEIERSTR:def 6` uniqueness. -/
theorem distMin_uniq {M : METRIC_1.MetrStruct.{u}} {P f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (PCOMPS_1.TopSpaceMetr M).carrier TOPMETR.R1.carrier)
    (hall : ∀ x, x ∈ M.carrier → XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M x) P)))
    (hspec : ∀ x, x ∈ M.carrier → FUNCT_1.apply f x = lowerBound (RELAT_1.image (distPoint M x) P)) :
    f = distMin M P :=
  mkRealFunc_uniq
    (fun y _ => by by_cases hy : XREAL_0.isReal (lowerBound (RELAT_1.image (distPoint M y) P)) <;> simp [hy, zero_isReal])
    hf (fun x hx => by simp [hall x hx, hspec x hx])

-- ============================================================================
-- Th19–Th23: Bounds and 1-Lipschitz properties of dist_max and dist_min
-- ============================================================================

/-- `WEIERSTR:19` — `p1 ∈ P → lower_bound((dist(p2)).:P) ≤ dist(p1,p2) ≤ upper_bound((dist(p2)).:P)`. -/
theorem th19 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P p1 p2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier)
    (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hp1 : p1 ∈ M.carrier) (hp2 : p2 ∈ M.carrier) (hp1P : p1 ∈ P) :
    XXREAL_0.le (METRIC_1.dist M p1 p2) (upperBound (RELAT_1.image (distPoint M p2) P)) ∧
    XXREAL_0.le (lowerBound (RELAT_1.image (distPoint M p2) P)) (METRIC_1.dist M p1 p2) := by
  have hRne : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have hf := distPoint_isFunctionOf hp2
  have hcont := th16 hM hMne hp2
  have himg_sub : RELAT_1.image (distPoint M p2) P ⊆ TOPMETR.R1.carrier := image_sub_codomain hf
  have himg_comp : COMPTS_1.isCompactSubset TOPMETR.R1 (RELAT_1.image (distPoint M p2) P) :=
    th8 hRne hf hPsub hPcomp hcont
  have hbd : XXREAL_2.isRealBounded (carrierOf (RELAT_1.image (distPoint M p2) P)) :=
    th11 himg_sub himg_comp
  have hdom : RELAT_1.dom (distPoint M p2) = M.carrier := FUNCT_2.functionOf_dom_eq hf hRne
  have hmem : METRIC_1.dist M p1 p2 ∈ RELAT_1.image (distPoint M p2) P :=
    (FUNCT_1.def6 hf.1.1.2).mpr ⟨p1, hdom.symm ▸ hp1, hp1P, (def4 hp2 hp1).symm⟩
  have hXe := MEMBERED.realMembered_isExtRealMembered himg_sub
  exact ⟨XXREAL_2.th4 hXe hmem, XXREAL_2.th3 hXe hmem⟩

/-- `WEIERSTR:20` — `|upper_bound((dist(p1)).:P) - upper_bound((dist(p2)).:P)| ≤ dist(p1, p2)`. -/
theorem th20 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P p1 p2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hp1 : p1 ∈ M.carrier) (hp2 : p2 ∈ M.carrier) :
    XXREAL_0.le
      (COMPLEX1.cabs (XCMPLX_0.sub (upperBound (RELAT_1.image (distPoint M p1) P))
                                   (upperBound (RELAT_1.image (distPoint M p2) P))))
      (METRIC_1.dist M p1 p2) := by
  have hbound : ∀ q1 q2, q1 ∈ M.carrier → q2 ∈ M.carrier →
      XXREAL_0.le (XCMPLX_0.sub (upperBound (RELAT_1.image (distPoint M q1) P))
                                (upperBound (RELAT_1.image (distPoint M q2) P)))
                  (METRIC_1.dist M q1 q2) := by
    intro q1 q2 hq1 hq2
    obtain ⟨x1, hx1M, hx1P, hx1eq⟩ := th17 hM hMne hq1 hPsub hPne hPcomp
    rw [def4 hq1 hx1M] at hx1eq
    have hx1le : XXREAL_0.le (METRIC_1.dist M x1 q2) (upperBound (RELAT_1.image (distPoint M q2) P)) :=
      (th19 hM hMne hPsub hPcomp hx1M hq2 hx1P).1
    have htri : XXREAL_0.le (METRIC_1.dist M x1 q1)
        (XCMPLX_0.add (METRIC_1.dist M x1 q2) (METRIC_1.dist M q2 q1)) :=
      hM.2.2.2 x1 q2 q1 (SUBSET_1.isElement_of hx1M) (SUBSET_1.isElement_of hq2) (SUBSET_1.isElement_of hq1)
    have hsym : METRIC_1.dist M q2 q1 = METRIC_1.dist M q1 q2 :=
      hM.2.2.1 q2 q1 (SUBSET_1.isElement_of hq2) (SUBSET_1.isElement_of hq1)
    rw [hsym, hx1eq] at htri
    have hu1R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hq1).1
    have hu2R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hq2).1
    have hd12R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hq1) (SUBSET_1.isElement_of hq2)
    have hdx2R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1M) (SUBSET_1.isElement_of hq2)
    have hsum_le : XXREAL_0.le (upperBound (RELAT_1.image (distPoint M q1) P))
        (XCMPLX_0.add (upperBound (RELAT_1.image (distPoint M q2) P)) (METRIC_1.dist M q1 q2)) :=
      real_le_trans hu1R (real_add_isReal hdx2R hd12R) (real_add_isReal hu2R hd12R) htri
        (real_add_le_add hdx2R hu2R hd12R hd12R hx1le (XXREAL_0.le_refl (real_isExtReal hd12R)))
    have h := (XREAL_1.th9 hu1R (real_add_isReal hu2R hd12R) hu2R).mp hsum_le
    rw [XCMPLX_0.add_comm (real_isComplex hu2R) (real_isComplex hd12R),
        ← XCMPLX_1.th26 (real_isComplex hd12R) (real_isComplex hu2R)] at h
    exact h
  have h1 := hbound p1 p2 hp1 hp2
  have h2_raw := hbound p2 p1 hp2 hp1
  have hsym : METRIC_1.dist M p2 p1 = METRIC_1.dist M p1 p2 :=
    hM.2.2.1 p2 p1 (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hp1)
  rw [hsym] at h2_raw
  have hu1R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp1).1
  have hu2R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp2).1
  have hd12R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hp2)
  have h2 : XXREAL_0.le (XCMPLX_0.neg (METRIC_1.dist M p1 p2))
      (XCMPLX_0.sub (upperBound (RELAT_1.image (distPoint M p1) P))
                    (upperBound (RELAT_1.image (distPoint M p2) P))) := by
    have h := (XREAL_1.th24 (real_sub_isReal hu2R hu1R) hd12R).mp h2_raw
    rwa [XCMPLX_1.th142 (real_isComplex hu2R) (real_isComplex hu1R)] at h
  exact (ABSVALUE.th5 (real_sub_isReal hu1R hu2R) hd12R).mp ⟨h2, h1⟩

/-- `WEIERSTR:21` — `x1 = (dist_max(P)).p1 ∧ x2 = (dist_max(P)).p2 → |x1 - x2| ≤ dist(p1, p2)`. -/
theorem th21 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P p1 p2 x1 x2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hp1 : p1 ∈ M.carrier) (hp2 : p2 ∈ M.carrier)
    (hx1 : x1 = FUNCT_1.apply (distMax M P) p1) (hx2 : x2 = FUNCT_1.apply (distMax M P) p2) :
    XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub x1 x2)) (METRIC_1.dist M p1 p2) := by
  rw [hx1, hx2, def5 hp1 (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp1).1, def5 hp2 (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp2).1]
  exact th20 hM hMne hPsub hPne hPcomp hp1 hp2

/-- `WEIERSTR:22` — `|lower_bound((dist(p1)).:P) - lower_bound((dist(p2)).:P)| ≤ dist(p1, p2)`. -/
theorem th22 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P p1 p2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hp1 : p1 ∈ M.carrier) (hp2 : p2 ∈ M.carrier) :
    XXREAL_0.le
      (COMPLEX1.cabs (XCMPLX_0.sub (lowerBound (RELAT_1.image (distPoint M p1) P))
                                   (lowerBound (RELAT_1.image (distPoint M p2) P))))
      (METRIC_1.dist M p1 p2) := by
  have hbound : ∀ q1 q2, q1 ∈ M.carrier → q2 ∈ M.carrier →
      XXREAL_0.le (XCMPLX_0.sub (lowerBound (RELAT_1.image (distPoint M q1) P))
                                (lowerBound (RELAT_1.image (distPoint M q2) P)))
                  (METRIC_1.dist M q1 q2) := by
    intro q1 q2 hq1 hq2
    obtain ⟨x2, hx2M, hx2P, hx2eq⟩ := th18 hM hMne hq2 hPsub hPne hPcomp
    rw [def4 hq2 hx2M] at hx2eq
    have hx2ge : XXREAL_0.le (lowerBound (RELAT_1.image (distPoint M q1) P)) (METRIC_1.dist M x2 q1) :=
      (th19 hM hMne hPsub hPcomp hx2M hq1 hx2P).2
    have htri : XXREAL_0.le (METRIC_1.dist M x2 q1)
        (XCMPLX_0.add (METRIC_1.dist M x2 q2) (METRIC_1.dist M q2 q1)) :=
      hM.2.2.2 x2 q2 q1 (SUBSET_1.isElement_of hx2M) (SUBSET_1.isElement_of hq2) (SUBSET_1.isElement_of hq1)
    have hsym : METRIC_1.dist M q2 q1 = METRIC_1.dist M q1 q2 :=
      hM.2.2.1 q2 q1 (SUBSET_1.isElement_of hq2) (SUBSET_1.isElement_of hq1)
    rw [hsym, hx2eq] at htri
    have hl1R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hq1).2
    have hl2R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hq2).2
    have hd12R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hq1) (SUBSET_1.isElement_of hq2)
    have hdx1R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hx2M) (SUBSET_1.isElement_of hq1)
    have hsum_le : XXREAL_0.le (lowerBound (RELAT_1.image (distPoint M q1) P))
        (XCMPLX_0.add (lowerBound (RELAT_1.image (distPoint M q2) P)) (METRIC_1.dist M q1 q2)) :=
      real_le_trans hl1R hdx1R (real_add_isReal hl2R hd12R) hx2ge htri
    have h := (XREAL_1.th9 hl1R (real_add_isReal hl2R hd12R) hl2R).mp hsum_le
    rw [XCMPLX_0.add_comm (real_isComplex hl2R) (real_isComplex hd12R),
        ← XCMPLX_1.th26 (real_isComplex hd12R) (real_isComplex hl2R)] at h
    exact h
  have h1 := hbound p1 p2 hp1 hp2
  have h2_raw := hbound p2 p1 hp2 hp1
  have hsym : METRIC_1.dist M p2 p1 = METRIC_1.dist M p1 p2 :=
    hM.2.2.1 p2 p1 (SUBSET_1.isElement_of hp2) (SUBSET_1.isElement_of hp1)
  rw [hsym] at h2_raw
  have hl1R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp1).2
  have hl2R := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp2).2
  have hd12R := METRIC_1.dist_isReal (SUBSET_1.isElement_of hp1) (SUBSET_1.isElement_of hp2)
  have h2 : XXREAL_0.le (XCMPLX_0.neg (METRIC_1.dist M p1 p2))
      (XCMPLX_0.sub (lowerBound (RELAT_1.image (distPoint M p1) P))
                    (lowerBound (RELAT_1.image (distPoint M p2) P))) := by
    have h := (XREAL_1.th24 (real_sub_isReal hl2R hl1R) hd12R).mp h2_raw
    rwa [XCMPLX_1.th142 (real_isComplex hl2R) (real_isComplex hl1R)] at h
  exact (ABSVALUE.th5 (real_sub_isReal hl1R hl2R) hd12R).mp ⟨h2, h1⟩

/-- `WEIERSTR:23` — `x1 = (dist_min(P)).p1 ∧ x2 = (dist_min(P)).p2 → |x1 - x2| ≤ dist(p1, p2)`. -/
theorem th23 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P p1 p2 x1 x2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hp1 : p1 ∈ M.carrier) (hp2 : p2 ∈ M.carrier)
    (hx1 : x1 = FUNCT_1.apply (distMin M P) p1) (hx2 : x2 = FUNCT_1.apply (distMin M P) p2) :
    XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub x1 x2)) (METRIC_1.dist M p1 p2) := by
  rw [hx1, hx2, def6 hp1 (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp1).2, def6 hp2 (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hp2).2]
  exact th22 hM hMne hPsub hPne hPcomp hp1 hp2

-- ============================================================================
-- Lm2, Th24–Th29: continuity and attainment of dist_max and dist_min
-- ============================================================================

/-- `WEIERSTR:Lm2` — `[#]R^1 ≠ {}`. -/
theorem lm2 : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) :=
  METRIC_1.RealSpace_isMetrSpace.{u, u}.1

/-- `WEIERSTR:24` — `X ≠ {} ∧ X is compact → dist_max(X) is continuous`. -/
theorem th24 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {X : TarskiSet.{u}} (hXsub : X ⊆ M.carrier)
    (hXne : X ≠ ∅) (hXcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) X) :
    PRE_TOPC.isContinuous (PCOMPS_1.TopSpaceMetr M) TOPMETR.R1 (distMax M X) :=
  lipschitz1_continuous hMne (distMax_isFunctionOf M X)
    (fun _ _ hp1 hp2 => th21 hM hMne hXsub hXne hXcomp hp1 hp2 rfl rfl)

/-- `WEIERSTR:25` — `dist_max(P)` attains its `upper_bound` on `Q`. -/
theorem th25 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1, x1 ∈ M.carrier ∧ x1 ∈ Q ∧
      FUNCT_1.apply (distMax M P) x1 = upperBound (RELAT_1.image (distMax M P) Q) :=
  th14 (distMax_isFunctionOf M P) hQsub hQne hQcomp (th24 hM hMne hPsub hPne hPcomp)

/-- `WEIERSTR:26` — `dist_max(P)` attains its `lower_bound` on `Q`. -/
theorem th26 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x2, x2 ∈ M.carrier ∧ x2 ∈ Q ∧
      FUNCT_1.apply (distMax M P) x2 = lowerBound (RELAT_1.image (distMax M P) Q) :=
  th15 (distMax_isFunctionOf M P) hQsub hQne hQcomp (th24 hM hMne hPsub hPne hPcomp)

/-- `WEIERSTR:27` — `X ≠ {} ∧ X is compact → dist_min(X) is continuous`. -/
theorem th27 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {X : TarskiSet.{u}} (hXsub : X ⊆ M.carrier)
    (hXne : X ≠ ∅) (hXcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) X) :
    PRE_TOPC.isContinuous (PCOMPS_1.TopSpaceMetr M) TOPMETR.R1 (distMin M X) :=
  lipschitz1_continuous hMne (distMin_isFunctionOf M X)
    (fun _ _ hp1 hp2 => th23 hM hMne hXsub hXne hXcomp hp1 hp2 rfl rfl)

/-- `WEIERSTR:28` — `dist_min(P)` attains its `upper_bound` on `Q`. -/
theorem th28 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1, x1 ∈ M.carrier ∧ x1 ∈ Q ∧
      FUNCT_1.apply (distMin M P) x1 = upperBound (RELAT_1.image (distMin M P) Q) :=
  th14 (distMin_isFunctionOf M P) hQsub hQne hQcomp (th27 hM hMne hPsub hPne hPcomp)

/-- `WEIERSTR:29` — `dist_min(P)` attains its `lower_bound` on `Q`. -/
theorem th29 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x2, x2 ∈ M.carrier ∧ x2 ∈ Q ∧
      FUNCT_1.apply (distMin M P) x2 = lowerBound (RELAT_1.image (distMin M P) Q) :=
  th15 (distMin_isFunctionOf M P) hQsub hQne hQcomp (th27 hM hMne hPsub hPne hPcomp)

-- ============================================================================
-- Def7–Def10: min_dist_min, max_dist_min, min_dist_max, max_dist_max
-- ============================================================================

/-- `WEIERSTR:def 7` — `min_dist_min(P, Q) = lower_bound((dist_min(P)).:Q)`. -/
noncomputable def minDistMin (M : METRIC_1.MetrStruct.{u}) (P Q : TarskiSet.{u}) : TarskiSet.{u} :=
  lowerBound (RELAT_1.image (distMin M P) Q)

/-- `WEIERSTR:def 8` — `max_dist_min(P, Q) = upper_bound((dist_min(P)).:Q)`. -/
noncomputable def maxDistMin (M : METRIC_1.MetrStruct.{u}) (P Q : TarskiSet.{u}) : TarskiSet.{u} :=
  upperBound (RELAT_1.image (distMin M P) Q)

/-- `WEIERSTR:def 9` — `min_dist_max(P, Q) = lower_bound((dist_max(P)).:Q)`. -/
noncomputable def minDistMax (M : METRIC_1.MetrStruct.{u}) (P Q : TarskiSet.{u}) : TarskiSet.{u} :=
  lowerBound (RELAT_1.image (distMax M P) Q)

/-- `WEIERSTR:def 10` — `max_dist_max(P, Q) = upper_bound((dist_max(P)).:Q)`. -/
noncomputable def maxDistMax (M : METRIC_1.MetrStruct.{u}) (P Q : TarskiSet.{u}) : TarskiSet.{u} :=
  upperBound (RELAT_1.image (distMax M P) Q)

-- ============================================================================
-- Th30–Th34: Attainment of min/max distances between compact sets
-- ============================================================================

/-- `WEIERSTR:30` — `∃ x1 ∈ P, x2 ∈ Q, dist(x1, x2) = min_dist_min(P, Q)`. -/
theorem th30 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1 x2, x1 ∈ M.carrier ∧ x2 ∈ M.carrier ∧ x1 ∈ P ∧ x2 ∈ Q ∧
      METRIC_1.dist M x1 x2 = minDistMin M P Q := by
  obtain ⟨x2, hx2M, hx2Q, hx2eq⟩ := th29 hM hMne hPsub hQsub hPne hPcomp hQne hQcomp
  obtain ⟨x1, hx1M, hx1P, hx1eq⟩ := th18 hM hMne hx2M hPsub hPne hPcomp
  refine ⟨x1, x2, hx1M, hx2M, hx1P, hx2Q, ?_⟩
  rw [← def4 hx2M hx1M, hx1eq, ← def6 hx2M (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2M).2, hx2eq]; rfl

/-- `WEIERSTR:31` — `∃ x1 ∈ P, x2 ∈ Q, dist(x1, x2) = min_dist_max(P, Q)`. -/
theorem th31 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1 x2, x1 ∈ M.carrier ∧ x2 ∈ M.carrier ∧ x1 ∈ P ∧ x2 ∈ Q ∧
      METRIC_1.dist M x1 x2 = minDistMax M P Q := by
  obtain ⟨x2, hx2M, hx2Q, hx2eq⟩ := th26 hM hMne hPsub hQsub hPne hPcomp hQne hQcomp
  obtain ⟨x1, hx1M, hx1P, hx1eq⟩ := th17 hM hMne hx2M hPsub hPne hPcomp
  refine ⟨x1, x2, hx1M, hx2M, hx1P, hx2Q, ?_⟩
  rw [← def4 hx2M hx1M, hx1eq, ← def5 hx2M (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2M).1, hx2eq]; rfl

/-- `WEIERSTR:32` — `∃ x1 ∈ P, x2 ∈ Q, dist(x1, x2) = max_dist_min(P, Q)`. -/
theorem th32 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1 x2, x1 ∈ M.carrier ∧ x2 ∈ M.carrier ∧ x1 ∈ P ∧ x2 ∈ Q ∧
      METRIC_1.dist M x1 x2 = maxDistMin M P Q := by
  obtain ⟨x2, hx2M, hx2Q, hx2eq⟩ := th28 hM hMne hPsub hQsub hPne hPcomp hQne hQcomp
  obtain ⟨x1, hx1M, hx1P, hx1eq⟩ := th18 hM hMne hx2M hPsub hPne hPcomp
  refine ⟨x1, x2, hx1M, hx2M, hx1P, hx2Q, ?_⟩
  rw [← def4 hx2M hx1M, hx1eq, ← def6 hx2M (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2M).2, hx2eq]; rfl

/-- `WEIERSTR:33` — `∃ x1 ∈ P, x2 ∈ Q, dist(x1, x2) = max_dist_max(P, Q)`. -/
theorem th33 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPne : P ≠ ∅) (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQne : Q ≠ ∅) (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q) :
    ∃ x1 x2, x1 ∈ M.carrier ∧ x2 ∈ M.carrier ∧ x1 ∈ P ∧ x2 ∈ Q ∧
      METRIC_1.dist M x1 x2 = maxDistMax M P Q := by
  obtain ⟨x2, hx2M, hx2Q, hx2eq⟩ := th25 hM hMne hPsub hQsub hPne hPcomp hQne hQcomp
  obtain ⟨x1, hx1M, hx1P, hx1eq⟩ := th17 hM hMne hx2M hPsub hPne hPcomp
  refine ⟨x1, x2, hx1M, hx2M, hx1P, hx2Q, ?_⟩
  rw [← def4 hx2M hx1M, hx1eq, ← def5 hx2M (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2M).1, hx2eq]; rfl

/-- `WEIERSTR:34` — `x1 ∈ P ∧ x2 ∈ Q → min_dist_min(P, Q) ≤ dist(x1, x2) ≤ max_dist_max(P, Q)`. -/
theorem th34 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) (hMne : M.carrier ≠ ∅)
    {P Q x1 x2 : TarskiSet.{u}} (hPsub : P ⊆ M.carrier) (hQsub : Q ⊆ M.carrier)
    (hPcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) P)
    (hQcomp : COMPTS_1.isCompactSubset (PCOMPS_1.TopSpaceMetr M) Q)
    (hx1 : x1 ∈ M.carrier) (hx2 : x2 ∈ M.carrier) (hx1P : x1 ∈ P) (hx2Q : x2 ∈ Q) :
    XXREAL_0.le (minDistMin M P Q) (METRIC_1.dist M x1 x2) ∧
    XXREAL_0.le (METRIC_1.dist M x1 x2) (maxDistMax M P Q) := by
  have hPne : P ≠ ∅ := fun h => (XBOOLE_0.empty_iff x1).mp (h ▸ hx1P)
  have hRne : TOPMETR.R1.carrier ≠ (∅ : TarskiSet.{u}) := METRIC_1.RealSpace_isMetrSpace.{u, u}.1
  have h19 := th19 hM hMne hPsub hPcomp hx1 hx2 hx1P
  have hmin_le : XXREAL_0.le (minDistMin M P Q) (METRIC_1.dist M x1 x2) := by
    have hf := distMin_isFunctionOf M P
    have hcont := th27 hM hMne hPsub hPne hPcomp
    have himg_sub : RELAT_1.image (distMin M P) Q ⊆ TOPMETR.R1.carrier := image_sub_codomain hf
    have hbd := th11 himg_sub (th8 hRne hf hQsub hQcomp hcont)
    have hdom : RELAT_1.dom (distMin M P) = M.carrier := FUNCT_2.functionOf_dom_eq hf hRne
    have hloR := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2).2
    have hmem : lowerBound (RELAT_1.image (distPoint M x2) P) ∈ RELAT_1.image (distMin M P) Q :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨x2, hdom.symm ▸ hx2, hx2Q, (def6 hx2 hloR).symm⟩
    have himg_ne : RELAT_1.image (distMin M P) Q ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
    have hminR : XREAL_0.isReal (minDistMin M P Q) := XXREAL_2.inf_isReal himg_sub himg_ne hbd.1
    have hle1 : XXREAL_0.le (minDistMin M P Q) (lowerBound (RELAT_1.image (distPoint M x2) P)) :=
      XXREAL_2.th3 (MEMBERED.realMembered_isExtRealMembered himg_sub) hmem
    exact real_le_trans hminR hloR
      (METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of hx2)) hle1 h19.2
  have hmax_le : XXREAL_0.le (METRIC_1.dist M x1 x2) (maxDistMax M P Q) := by
    have hf := distMax_isFunctionOf M P
    have hcont := th24 hM hMne hPsub hPne hPcomp
    have himg_sub : RELAT_1.image (distMax M P) Q ⊆ TOPMETR.R1.carrier := image_sub_codomain hf
    have hbd := th11 himg_sub (th8 hRne hf hQsub hQcomp hcont)
    have hdom : RELAT_1.dom (distMax M P) = M.carrier := FUNCT_2.functionOf_dom_eq hf hRne
    have hhiR := (distImage_bounds_isReal hM hMne hPsub hPne hPcomp hx2).1
    have hmem : upperBound (RELAT_1.image (distPoint M x2) P) ∈ RELAT_1.image (distMax M P) Q :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨x2, hdom.symm ▸ hx2, hx2Q, (def5 hx2 hhiR).symm⟩
    have himg_ne : RELAT_1.image (distMax M P) Q ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
    have hmaxR : XREAL_0.isReal (maxDistMax M P Q) := XXREAL_2.sup_isReal himg_sub himg_ne hbd.2
    have hle2 : XXREAL_0.le (upperBound (RELAT_1.image (distPoint M x2) P)) (maxDistMax M P Q) :=
      XXREAL_2.th4 (MEMBERED.realMembered_isExtRealMembered himg_sub) hmem
    exact real_le_trans (METRIC_1.dist_isReal (SUBSET_1.isElement_of hx1) (SUBSET_1.isElement_of hx2))
      hhiR hmaxR h19.1 hle2
  exact ⟨hmin_le, hmax_le⟩

end WEIERSTR
