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
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.INT_1
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.SEQ_4
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TOPMETR
public import MizarCCL.HEINE
public import MizarCCL.BORSUK_1
public import MizarCCL.RLVECT_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3

/-!
# SPPOL_1: Extremal Properties of Vertices on Special Polygons I

Mizar article `SPPOL_1` by Yatsuka Nakamura and Czesław Byliński (1994).
Formalizes extremal points of line segments and subsets in `TOP-REAL n`,
compactness and closedness of line segments and polygonal traces `L~f`,
horizontal/vertical subsets and segments in `TOP-REAL 2`, alternating
special sequences, and extremality of interior vertices of special polygons.
-/

@[expose] public section

namespace SPPOL_1

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  rw [CARD_1.th49, CARD_1.num0]; rfl
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := RFUNCT_3.zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := RFUNCT_3.one_isReal
private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ EUCLID.two_isNatural)
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ hk)
private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx
private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => not_mem_empty (∅ : TarskiSet.{u})
    (by have : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
        rwa [← h] at this)⟩

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := NAT_1.th38 (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  have h1 : ORDINAL1.succ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
    rw [one_eq_num1]; rfl
  have h2 : CARD_1.num2 = ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u})) := rfl
  rw [h2, h, h1]

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha)]; exact add_zero_c ha

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th19 hs one_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (realC one_isReal) (realC ha)]; exact mul_one_c ha

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h : a *ᶜ (∅ : TarskiSet.{u}) = a *ᶜ ((∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u})) := by
    rw [add_zero_c zero_isReal]
  rw [XCMPLX_1.th8 (realC ha) (realC zero_isReal) (realC zero_isReal)] at h
  have hz := XCMPLX_0.mul_isComplex (realC ha) (realC zero_isReal)
  have h2 := congrArg (· -ᶜ (a *ᶜ (∅ : TarskiSet.{u}))) h
  rw [XCMPLX_1.th14 hz, (XCMPLX_1.th26 hz hz).symm] at h2
  exact h2.symm

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (realC zero_isReal) (realC ha)]; exact mul_zero_c ha

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ (∅ : TarskiSet.{u}) = a := by
  have h := XCMPLX_1.th27 (realC ha) (realC zero_isReal)
  rw [add_zero_c (XREAL_0.sub_isReal ha zero_isReal)] at h
  exact h.symm

private theorem sub_mul_c {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a -ᶜ b) *ᶜ c = (a *ᶜ c) -ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex (realC ha) (realC hb)) (realC hc),
      XCMPLX_1.th40 (realC hc) (realC ha) (realC hb),
      XCMPLX_0.mul_comm (realC hc) (realC ha),
      XCMPLX_0.mul_comm (realC hc) (realC hb)]

private theorem add_mul_c {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) *ᶜ c = (a *ᶜ c) +ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (realC ha) (realC hb)) (realC hc),
      XCMPLX_1.th8 (realC hc) (realC ha) (realC hb),
      XCMPLX_0.mul_comm (realC hc) (realC ha),
      XCMPLX_0.mul_comm (realC hc) (realC hb)]

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) h1.1 h2,
   fun heq => h1.2 (XXREAL_0.th1 (realE ha) (realE hb) h1.1 (heq ▸ h2))⟩

private theorem nat_lt_or_eq_of_le {a b : TarskiSet.{u}} (hle : a ≤ᵉ b) : a <ᵉ b ∨ a = b := by
  by_cases h : a = b
  · exact Or.inr h
  · exact Or.inl ⟨hle, h⟩

private theorem nat_add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hlt : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  by_cases hle : a +ᶜ FUNCT_3.one ≤ᵉ b
  · exact hle
  · have hlt2 : b <ᵉ a +ᶜ FUNCT_3.one := by
      rcases XXREAL_0.le_connected (realE (XREAL_0.add_isReal (nat_isReal ha) one_isReal)) (realE (nat_isReal hb)) with h | h
      · exact False.elim (hle h)
      · exact ⟨h, fun heq => hle (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hb)))⟩
    have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp hlt2
    exact False.elim (hlt.2 (XXREAL_0.th1 (realE (nat_isReal ha)) (realE (nat_isReal hb)) hlt.1 hba))

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem tr_add_mem {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma p1 p2 ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th64 hn hp1 hp2, EUCLID.th22 hn]
  exact EUCLID.fadd_mem_REALn hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp2)

private theorem tr_smul_mem {n r p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hr : XREAL_0.isReal r) (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) :
    RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th65 hn hr hp, EUCLID.th22 hn]
  exact EUCLID.smul_mem_REALn hn hr (EUCLID.th22 hn ▸ hp)

private theorem LSegN_mem {n p1 p2 z : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    z ∈ TOPREAL1.LSegN n hn p1 p2 ↔
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
        z = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2) :=
  RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty hn) hp1 hp2

private theorem LSegN_symm {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    TOPREAL1.LSegN n hn p1 p2 = TOPREAL1.LSegN n hn p2 p1 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have hsub : ∀ u v, u ∈ (EUCLID.TOP_REAL n hn).carrier → v ∈ (EUCLID.TOP_REAL n hn).carrier →
      TOPREAL1.LSegN n hn u v ⊆ TOPREAL1.LSegN n hn v u := by
    intro u v hu hv x hx
    obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem hn hu hv).mp hx
    have h1rR := XREAL_0.sub_isReal one_isReal hrR
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hrR one_isReal hr1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hrR one_isReal hr0
    refine (LSegN_mem hn hv hu).mpr ⟨FUNCT_3.one -ᶜ r, h1rR, h1r0, h1r1, ?_⟩
    rw [XCMPLX_1.th18 (realC one_isReal) (realC hrR)]
    exact hV.2.1 _ _ (mem_elem (tr_smul_mem hn h1rR hu)) (mem_elem (tr_smul_mem hn hrR hv))
  exact TARSKI.extensionality (fun x => ⟨fun h => hsub p1 p2 hp1 hp2 x h, fun h => hsub p2 p1 hp2 hp1 x h⟩)

private theorem convex_comb_eq_add_r {t a b : TarskiSet.{u}}
    (ht : XREAL_0.isReal t) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (FUNCT_3.one -ᶜ t) *ᶜ a +ᶜ t *ᶜ b = a +ᶜ t *ᶜ (b -ᶜ a) := by
  have hct := realC ht; have hca := realC ha; have hcb := realC hb
  have hta := XCMPLX_0.mul_isComplex hct hca
  have htb := XCMPLX_0.mul_isComplex hct hcb
  rw [sub_mul_c one_isReal ht ha, one_mul_c ha, XCMPLX_1.th40 hct hcb hca,
      ← XCMPLX_1.th29 hca htb hta,
      XCMPLX_0.add_comm hca htb,
      XCMPLX_1.th29 htb hca hta]
  exact XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex htb hta) hca

private theorem convex_comb_diff {n p1 p2 r s : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    VALUED_1.fsub
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2))
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ s) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct s p2)) =
    VALUED_1.smul (r -ᶜ s) (VALUED_1.fsub p2 p1) := by
  have hp1R : p1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp1
  have hp2R : p2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp2
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have h1s := XREAL_0.sub_isReal one_isReal hs
  have hrs := XREAL_0.sub_isReal hr hs
  rw [EUCLID.th64 hn (tr_smul_mem hn h1r hp1) (tr_smul_mem hn hr hp2),
      EUCLID.th64 hn (tr_smul_mem hn h1s hp1) (tr_smul_mem hn hs hp2),
      EUCLID.th65 hn h1r hp1, EUCLID.th65 hn hr hp2,
      EUCLID.th65 hn h1s hp1, EUCLID.th65 hn hs hp2]
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p1).mp hp1R
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p2).mp hp2R
  have hA1 := EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn h1r hp1R) (EUCLID.smul_mem_REALn hn hr hp2R)
  have hA2 := EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn h1s hp1R) (EUCLID.smul_mem_REALn hn hs hp2R)
  have hL := EUCLID.fsub_mem_REALn hn hA1 hA2
  have hsub21 := EUCLID.fsub_mem_REALn hn hp2R hp1R
  have hR := EUCLID.smul_mem_REALn hn hrs hsub21
  have htL := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hL
  have htR := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hR
  apply FUNCT_1.th2 htL.1.1.1 htR.1.1.1 (by rw [← FINSEQ_1.def3 htL.1.1, ← FINSEQ_1.def3 htR.1.1, htL.2, htR.2])
  intro k hk
  have hk_seg : k ∈ FINSEQ_1.Seg n := by rw [← htL.2, FINSEQ_1.def3 htL.1.1]; exact hk
  have hk1 : k ∈ RELAT_1.dom p1 := by rw [← FINSEQ_1.def3 ht1.1.1, ht1.2]; exact hk_seg
  have hk2 : k ∈ RELAT_1.dom p2 := by rw [← FINSEQ_1.def3 ht2.1.1, ht2.2]; exact hk_seg
  have ha : XREAL_0.isReal (FUNCT_1.apply p1 k) :=
    (XREAL_0.def1 _).mpr (ht1.1.2 _ ((FUNCT_1.def3 ht1.1.1.1.2).mpr ⟨k, hk1, rfl⟩))
  have hb : XREAL_0.isReal (FUNCT_1.apply p2 k) :=
    (XREAL_0.def1 _).mpr (ht2.1.2 _ ((FUNCT_1.def3 ht2.1.1.1.2).mpr ⟨k, hk2, rfl⟩))
  have hda1 : k ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ r) p1) (VALUED_1.smul r p2)) := by
    have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hA1
    rw [← FINSEQ_1.def3 ht.1.1, ht.2]; exact hk_seg
  have hda2 : k ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ s) p1) (VALUED_1.smul s p2)) := by
    have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hA2
    rw [← FINSEQ_1.def3 ht.1.1, ht.2]; exact hk_seg
  have hds21 : k ∈ RELAT_1.dom (VALUED_1.fsub p2 p1) := by
    have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hsub21
    rw [← FINSEQ_1.def3 ht.1.1, ht.2]; exact hk_seg
  have hdom_rhs : k ∈ RELAT_1.dom (VALUED_1.smul (r -ᶜ s) (VALUED_1.fsub p2 p1)) := by
    rw [← FINSEQ_1.def3 htR.1.1, htR.2]; exact hk_seg
  have hcA2 : VALUED_0.isComplexValued (VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ s) p1) (VALUED_1.smul s p2)) :=
    fun y hy => realC ((XREAL_0.def1 _).mpr (((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hA2).1.2 y hy))
  have hfA2 : FUNCT_1.isFunction (VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ s) p1) (VALUED_1.smul s p2)) :=
    ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hA2).1.1.1
  have hcp1 : VALUED_0.isComplexValued p1 := fun y hy => realC ((XREAL_0.def1 _).mpr (ht1.1.2 y hy))
  rw [VALUED_1.th13 hfA2 hcA2 hk, VALUED_1.def1_apply hda1, VALUED_1.def1_apply hda2,
      VALUED_1.def5_apply hdom_rhs, VALUED_1.th13 ht1.1.1.1 hcp1 hds21,
      VALUED_1.th6 (realC h1r) k, VALUED_1.th6 (realC hr) k,
      VALUED_1.th6 (realC h1s) k, VALUED_1.th6 (realC hs) k]
  rw [convex_comb_eq_add_r hr ha hb, convex_comb_eq_add_r hs ha hb]
  have hba := XREAL_0.sub_isReal hb ha
  rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (realC ha) (realC (XREAL_0.mul_isReal hr hba))) (realC ha) (realC (XREAL_0.mul_isReal hs hba)),
      XCMPLX_0.add_comm (realC ha) (realC (XREAL_0.mul_isReal hr hba)),
      (XCMPLX_1.th26 (realC (XREAL_0.mul_isReal hr hba)) (realC ha)).symm,
      sub_mul_c hr hs hba]

/-! ## Section 1: Preliminaries (`Th1`–`Th4`, `FinSeqFam`, `FinSeqFam9`) -/

/-- `SPPOL_1:1` (`Th1`): for natural numbers `n, k`, `n < k → n ≤ k - 1`. -/
theorem th1 {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) (hlt : n <ᵉ k) :
    n ≤ᵉ k -ᶜ FUNCT_3.one := by
  have h1 : n +ᶜ FUNCT_3.one ≤ᵉ k := nat_add_one_le_of_lt hn hk hlt
  have h2 := (XREAL_1.th9 (XREAL_0.add_isReal (nat_isReal hn) one_isReal) (nat_isReal hk) one_isReal).mp h1
  rwa [(XCMPLX_1.th26 (realC (nat_isReal hn)) (realC one_isReal)).symm] at h2

/-- `SPPOL_1:2` (`Th2`): `1 ≤ k - m ∧ k - m ≤ n → k - m ∈ Seg n ∧ k - m ∈ NAT`. -/
theorem th2 {k m n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k -ᶜ m)
    (h2 : k -ᶜ m ≤ᵉ n) :
    k -ᶜ m ∈ FINSEQ_1.Seg n ∧ ORDINAL1.isNatural (k -ᶜ m) := by
  have h0 : (∅ : TarskiSet.{u}) ≤ᵉ k -ᶜ m :=
    XXREAL_0.th2 (realE zero_isReal) (realE one_isReal)
      (realE (XREAL_0.sub_isReal (nat_isReal hk) (nat_isReal hm))) zero_lt_one.1 h1
  have hint : INT_1.isInteger (k -ᶜ m) :=
    INT_1.add_isInteger (INT_1.natural_isInteger hk) (INT_1.neg_isInteger (INT_1.natural_isInteger hm))
  have hnat : ORDINAL1.isNatural (k -ᶜ m) := INT_1.th3 hint h0
  exact ⟨(FINSEQ_1.th1 hnat).mpr ⟨h1, h2⟩, hnat⟩

/-- Helper for Fraenkel image sets `{ F(f, i) : i ∈ dom f ∧ P i }`. -/
noncomputable def finSeqImage (f : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  RELAT_1.image (Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun i => F f i)))
    (AXIOMS.sep (RELAT_1.dom f) P)

theorem mem_finSeqImage_iff {f : TarskiSet.{u}}
    {F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    {x : TarskiSet.{u}} :
    x ∈ finSeqImage f F P ↔ ∃ i, i ∈ RELAT_1.dom f ∧ P i ∧ x = F f i := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun i => F f i))
  unfold finSeqImage
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨i, hip, hi⟩
    have ⟨hidom, hPi⟩ := (AXIOMS.sep_iff _ _ _).mp hi
    have heq : x = FUNCT_1.apply (Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun i => F f i))) i :=
      ((FUNCT_1.th1 hspec.1.2).mp hip).2
    rw [heq, hspec.2.2 i hidom]
    exact ⟨i, hidom, hPi, rfl⟩
  · rintro ⟨i, hidom, hPi, rfl⟩
    refine ⟨i, ?_, (AXIOMS.sep_iff _ _ _).mpr ⟨hidom, hPi⟩⟩
    exact (FUNCT_1.th1 hspec.1.2).mpr ⟨hspec.2.1.symm ▸ hidom, (hspec.2.2 i hidom).symm⟩

/-- `SPPOL_1:sch 1` (`FinSeqFam`): `{ F(f, i) : i ∈ dom f ∧ P i }` is finite. -/
theorem sch_FinSeqFam {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop) :
    FINSET_1.isFinite (finSeqImage f F P) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun i => F f i))
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom f) := by
    rw [← FINSEQ_1.def3 hf]
    exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hf)
  have hsub_fin : FINSET_1.isFinite (AXIOMS.sep (RELAT_1.dom f) P) :=
    FINSET_1.subset_isFinite (fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1) hdom_fin
  exact FINSET_1.image_isFinite hspec.1 hsub_fin

/-- `SPPOL_1:sch 2` (`FinSeqFam9`): `{ F(f, i) : 1 ≤ i ∧ i ≤ len f ∧ P i }` is finite. -/
theorem sch_FinSeqFam9 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop) :
    FINSET_1.isFinite (finSeqImage f F (fun i =>
      ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len f ∧ P i)) :=
  sch_FinSeqFam hf F _

/-- `SPPOL_1:3` (`Th3`): `|.x1 - x2.| - |.x2 - x3.| ≤ |.x1 - x3.|` in `REAL n`. -/
theorem th3 {n x1 x2 x3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ EUCLID.REALn n) (hx2 : x2 ∈ EUCLID.REALn n) (hx3 : x3 ∈ EUCLID.REALn n) :
    EUCLID.norm (VALUED_1.fsub x1 x2) -ᶜ EUCLID.norm (VALUED_1.fsub x2 x3) ≤ᵉ
      EUCLID.norm (VALUED_1.fsub x1 x3) := by
  have h1 := EUCLID.th19 hn hx1 hx2 hx3
  have hsym : EUCLID.norm (VALUED_1.fsub x3 x2) = EUCLID.norm (VALUED_1.fsub x2 x3) := by
    have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
    have ht3 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x3).mp hx3
    unfold EUCLID.norm; rw [EUCLID.th20 ht3.1 ht2.1]
  rw [hsym, XCMPLX_0.add_comm (realC (EUCLID.norm_isReal _)) (realC (EUCLID.norm_isReal _))] at h1
  exact (XREAL_1.th20 (EUCLID.norm_isReal _) (EUCLID.norm_isReal _) (EUCLID.norm_isReal _)).mp h1

/-- `SPPOL_1:4` (`Th4`): `|.x2 - x1.| - |.x2 - x3.| ≤ |.x3 - x1.|` in `REAL n`. -/
theorem th4 {n x1 x2 x3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ EUCLID.REALn n) (hx2 : x2 ∈ EUCLID.REALn n) (hx3 : x3 ∈ EUCLID.REALn n) :
    EUCLID.norm (VALUED_1.fsub x2 x1) -ᶜ EUCLID.norm (VALUED_1.fsub x2 x3) ≤ᵉ
      EUCLID.norm (VALUED_1.fsub x3 x1) := by
  have h1 := th3 hn hx1 hx2 hx3
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  have ht3 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x3).mp hx3
  have h12 : EUCLID.norm (VALUED_1.fsub x1 x2) = EUCLID.norm (VALUED_1.fsub x2 x1) := by
    unfold EUCLID.norm; rw [EUCLID.th20 ht1.1 ht2.1]
  have h13 : EUCLID.norm (VALUED_1.fsub x1 x3) = EUCLID.norm (VALUED_1.fsub x3 x1) := by
    unfold EUCLID.norm; rw [EUCLID.th20 ht1.1 ht3.1]
  rwa [h12, h13] at h1

/-! ## Section 2: Distances, Line Segments, and Extremal Points (`Th5`–`Th14`, `Def1`) -/

/-- `SPPOL_1:5` (`Th5`): `dist(u1, u2) = |.v1 - v2.|` in `Euclid n`. -/
theorem th5 {n u1 u2 v1 v2 : TarskiSet.{u}}
    (hv1 : v1 ∈ EUCLID.REALn n) (hv2 : v2 ∈ EUCLID.REALn n)
    (heq1 : v1 = u1) (heq2 : v2 = u2) :
    METRIC_1.dist (EUCLID.Euclid n) u1 u2 = EUCLID.norm (VALUED_1.fsub v1 v2) := by
  rw [← heq1, ← heq2]
  exact EUCLID.def6 hv1 hv2

/-- `SPPOL_1:39` (`Th39`): for `p, q ∈ TOP-REAL n`, `dist(p, q) = |.p - q.|`. -/
theorem th39 {n p q p' q' : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) (hq : q ∈ (EUCLID.TOP_REAL n hn).carrier)
    (heq1 : p = p') (heq2 : q = q') :
    METRIC_1.dist (EUCLID.Euclid n) p' q' = EUCLID.norm (VALUED_1.fsub p q) :=
  th5 (EUCLID.th22 hn ▸ hp) (EUCLID.th22 hn ▸ hq) heq1 heq2

private theorem convex_comb_zero {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ (∅ : TarskiSet.{u})) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (∅ : TarskiSet.{u}) p2) = p1 := by
  have hp1R : p1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp1
  have hp2R : p2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp2
  rw [sub_zero_c one_isReal, EUCLID.th64 hn (tr_smul_mem hn one_isReal hp1) (tr_smul_mem hn zero_isReal hp2),
      EUCLID.th65 hn one_isReal hp1, EUCLID.th65 hn zero_isReal hp2]
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p1).mp hp1R
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p2).mp hp2R
  have htL := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp
    (EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn one_isReal hp1R) (EUCLID.smul_mem_REALn hn zero_isReal hp2R))
  apply FUNCT_1.th2 htL.1.1.1 ht1.1.1.1 (by rw [← FINSEQ_1.def3 htL.1.1, ← FINSEQ_1.def3 ht1.1.1, htL.2, ht1.2])
  intro k hk
  have hk_seg : k ∈ FINSEQ_1.Seg n := by rw [← htL.2, FINSEQ_1.def3 htL.1.1]; exact hk
  have hk1 : k ∈ RELAT_1.dom p1 := by rw [← FINSEQ_1.def3 ht1.1.1, ht1.2]; exact hk_seg
  have hk2 : k ∈ RELAT_1.dom p2 := by rw [← FINSEQ_1.def3 ht2.1.1, ht2.2]; exact hk_seg
  have ha : XREAL_0.isReal (FUNCT_1.apply p1 k) :=
    (XREAL_0.def1 _).mpr (ht1.1.2 _ ((FUNCT_1.def3 ht1.1.1.1.2).mpr ⟨k, hk1, rfl⟩))
  have hb : XREAL_0.isReal (FUNCT_1.apply p2 k) :=
    (XREAL_0.def1 _).mpr (ht2.1.2 _ ((FUNCT_1.def3 ht2.1.1.1.2).mpr ⟨k, hk2, rfl⟩))
  rw [VALUED_1.def1_apply hk, VALUED_1.th6 (realC one_isReal) k, VALUED_1.th6 (realC zero_isReal) k,
      one_mul_c ha, zero_mul_c hb, add_zero_c ha]

private theorem convex_comb_one {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ FUNCT_3.one) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct FUNCT_3.one p2) = p2 := by
  have hp1R : p1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp1
  have hp2R : p2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp2
  rw [XCMPLX_1.th14 (realC one_isReal), EUCLID.th64 hn (tr_smul_mem hn zero_isReal hp1) (tr_smul_mem hn one_isReal hp2),
      EUCLID.th65 hn zero_isReal hp1, EUCLID.th65 hn one_isReal hp2]
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p1).mp hp1R
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p2).mp hp2R
  have htL := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp
    (EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn zero_isReal hp1R) (EUCLID.smul_mem_REALn hn one_isReal hp2R))
  apply FUNCT_1.th2 htL.1.1.1 ht2.1.1.1 (by rw [← FINSEQ_1.def3 htL.1.1, ← FINSEQ_1.def3 ht2.1.1, htL.2, ht2.2])
  intro k hk
  have hk_seg : k ∈ FINSEQ_1.Seg n := by rw [← htL.2, FINSEQ_1.def3 htL.1.1]; exact hk
  have hk1 : k ∈ RELAT_1.dom p1 := by rw [← FINSEQ_1.def3 ht1.1.1, ht1.2]; exact hk_seg
  have hk2 : k ∈ RELAT_1.dom p2 := by rw [← FINSEQ_1.def3 ht2.1.1, ht2.2]; exact hk_seg
  have ha : XREAL_0.isReal (FUNCT_1.apply p1 k) :=
    (XREAL_0.def1 _).mpr (ht1.1.2 _ ((FUNCT_1.def3 ht1.1.1.1.2).mpr ⟨k, hk1, rfl⟩))
  have hb : XREAL_0.isReal (FUNCT_1.apply p2 k) :=
    (XREAL_0.def1 _).mpr (ht2.1.2 _ ((FUNCT_1.def3 ht2.1.1.1.2).mpr ⟨k, hk2, rfl⟩))
  rw [VALUED_1.def1_apply hk, VALUED_1.th6 (realC zero_isReal) k, VALUED_1.th6 (realC one_isReal) k,
      zero_mul_c ha, one_mul_c hb, zero_add_c hb]

/-- `SPPOL_1:7` (`Th7`): `LSeg(q1, q2) ⊆ LSeg(p1, p2) ∧ p1 ∈ LSeg(q1, q2) → p1 = q1 ∨ p1 = q2`. -/
theorem th7 {n p1 p2 q1 q2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hq2 : q2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hsub : TOPREAL1.LSegN n hn q1 q2 ⊆ TOPREAL1.LSegN n hn p1 p2)
    (hp1in : p1 ∈ TOPREAL1.LSegN n hn q1 q2) :
    p1 = q1 ∨ p1 = q2 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have hq1in : q1 ∈ TOPREAL1.LSegN n hn p1 p2 := hsub q1 (RLTOPSP1.th68 hV hq1 hq2)
  have hq2in : q2 ∈ TOPREAL1.LSegN n hn p1 p2 := hsub q2 (LSegN_symm hn hq1 hq2 ▸ RLTOPSP1.th68 hV hq2 hq1)
  obtain ⟨r1, hr1R, hr10, _, hq1eq⟩ := (LSegN_mem hn hp1 hp2).mp hq1in
  obtain ⟨r2, hr2R, hr20, _, hq2eq⟩ := (LSegN_mem hn hp1 hp2).mp hq2in
  obtain ⟨s, hsR, hs0, hs1, hp1eq⟩ := (LSegN_mem hn hq1 hq2).mp hp1in
  have hp1_0 := (convex_comb_zero hn hp1 hp2).symm
  by_cases h12 : p1 = p2
  · left
    have hdiff := convex_comb_diff hn hp1 hp2 hr1R zero_isReal
    rw [← hq1eq, ← hp1_0, ← h12] at hdiff
    have hnorm0 : EUCLID.norm (VALUED_1.fsub q1 p1) = (∅ : TarskiSet.{u}) := by
      have hsub0 : EUCLID.norm (VALUED_1.fsub p1 p1) = (∅ : TarskiSet.{u}) :=
        (EUCLID.th16 hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp1)).mpr rfl
      have hfs := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (EUCLID.fsub_mem_REALn hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp1))).1
      rw [hdiff, EUCLID.th11 (XREAL_0.sub_isReal hr1R zero_isReal) hfs, hsub0, mul_zero_c (COMPLEX1.cabs_isReal _)]
    exact ((EUCLID.th16 hn (EUCLID.th22 hn ▸ hq1) (EUCLID.th22 hn ▸ hp1)).mp hnorm0).symm
  · by_cases hs0eq : s = (∅ : TarskiSet.{u})
    · left; rw [hp1eq, hs0eq, convex_comb_zero hn hq1 hq2]
    · by_cases hs1eq : s = FUNCT_3.one
      · right; rw [hp1eq, hs1eq, convex_comb_one hn hq1 hq2]
      · left
        have h1sR := XREAL_0.sub_isReal one_isReal hsR
        let t := (FUNCT_3.one -ᶜ s) *ᶜ r1 +ᶜ s *ᶜ r2
        have htR : XREAL_0.isReal t :=
          XREAL_0.add_isReal (XREAL_0.mul_isReal h1sR hr1R) (XREAL_0.mul_isReal hsR hr2R)
        have h1s_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ s :=
          ⟨XREAL_1.th48 hsR one_isReal hs1, fun h => hs1eq ((XCMPLX_1.th15 (realC one_isReal) (realC hsR) h.symm).symm)⟩
        have hp1_t : p1 = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ t) p1)
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct t p2) := by
          have hp1R : p1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp1
          have hp2R : p2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp2
          have hq1R : q1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hq1
          have hq2R : q2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hq2
          have h1r1 := XREAL_0.sub_isReal one_isReal hr1R
          have h1r2 := XREAL_0.sub_isReal one_isReal hr2R
          have h1t := XREAL_0.sub_isReal one_isReal htR
          refine hp1eq.trans ?_
          rw [EUCLID.th64 hn (tr_smul_mem hn h1sR hq1) (tr_smul_mem hn hsR hq2),
              EUCLID.th65 hn h1sR hq1, EUCLID.th65 hn hsR hq2,
              EUCLID.th64 hn (tr_smul_mem hn h1t hp1) (tr_smul_mem hn htR hp2),
              EUCLID.th65 hn h1t hp1, EUCLID.th65 hn htR hp2]
          have hL_mem := EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn h1sR hq1R) (EUCLID.smul_mem_REALn hn hsR hq2R)
          have hR_mem := EUCLID.fadd_mem_REALn hn (EUCLID.smul_mem_REALn hn h1t hp1R) (EUCLID.smul_mem_REALn hn htR hp2R)
          have htL := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hL_mem
          have hTR := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp hR_mem
          apply FUNCT_1.th2 htL.1.1.1 hTR.1.1.1 (by rw [← FINSEQ_1.def3 htL.1.1, ← FINSEQ_1.def3 hTR.1.1, htL.2, hTR.2])
          intro k hk
          have hk_seg : k ∈ FINSEQ_1.Seg n := by rw [← htL.2, FINSEQ_1.def3 htL.1.1]; exact hk
          have hkR : k ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ t) p1) (VALUED_1.smul t p2)) := by
            rw [← FINSEQ_1.def3 hTR.1.1, hTR.2]; exact hk_seg
          have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p1).mp hp1R
          have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL p2).mp hp2R
          have hk1 : k ∈ RELAT_1.dom p1 := by rw [← FINSEQ_1.def3 ht1.1.1, ht1.2]; exact hk_seg
          have hk2 : k ∈ RELAT_1.dom p2 := by rw [← FINSEQ_1.def3 ht2.1.1, ht2.2]; exact hk_seg
          have ha : XREAL_0.isReal (FUNCT_1.apply p1 k) :=
            (XREAL_0.def1 _).mpr (ht1.1.2 _ ((FUNCT_1.def3 ht1.1.1.1.2).mpr ⟨k, hk1, rfl⟩))
          have hb : XREAL_0.isReal (FUNCT_1.apply p2 k) :=
            (XREAL_0.def1 _).mpr (ht2.1.2 _ ((FUNCT_1.def3 ht2.1.1.1.2).mpr ⟨k, hk2, rfl⟩))
          have hq1_dom : k ∈ RELAT_1.dom q1 := by
            have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL q1).mp hq1R
            rw [← FINSEQ_1.def3 ht.1.1, ht.2]; exact hk_seg
          have hq2_dom : k ∈ RELAT_1.dom q2 := by
            have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL q2).mp hq2R
            rw [← FINSEQ_1.def3 ht.1.1, ht.2]; exact hk_seg
          have hq1_val : FUNCT_1.apply q1 k = FUNCT_1.apply p1 k +ᶜ r1 *ᶜ (FUNCT_1.apply p2 k -ᶜ FUNCT_1.apply p1 k) := by
            have hq1' := hq1eq
            rw [EUCLID.th64 hn (tr_smul_mem hn h1r1 hp1) (tr_smul_mem hn hr1R hp2),
                EUCLID.th65 hn h1r1 hp1, EUCLID.th65 hn hr1R hp2] at hq1'
            rw [hq1', VALUED_1.def1_apply (hq1' ▸ hq1_dom),
                VALUED_1.th6 (realC h1r1) k, VALUED_1.th6 (realC hr1R) k,
                convex_comb_eq_add_r hr1R ha hb]
          have hq2_val : FUNCT_1.apply q2 k = FUNCT_1.apply p1 k +ᶜ r2 *ᶜ (FUNCT_1.apply p2 k -ᶜ FUNCT_1.apply p1 k) := by
            have hq2' := hq2eq
            rw [EUCLID.th64 hn (tr_smul_mem hn h1r2 hp1) (tr_smul_mem hn hr2R hp2),
                EUCLID.th65 hn h1r2 hp1, EUCLID.th65 hn hr2R hp2] at hq2'
            rw [hq2', VALUED_1.def1_apply (hq2' ▸ hq2_dom),
                VALUED_1.th6 (realC h1r2) k, VALUED_1.th6 (realC hr2R) k,
                convex_comb_eq_add_r hr2R ha hb]
          rw [VALUED_1.def1_apply hk, VALUED_1.def1_apply hkR,
              VALUED_1.th6 (realC h1sR) k, VALUED_1.th6 (realC hsR) k,
              VALUED_1.th6 (realC h1t) k, VALUED_1.th6 (realC htR) k,
              hq1_val, hq2_val, convex_comb_eq_add_r htR ha hb]
          let a := FUNCT_1.apply p1 k
          let b := FUNCT_1.apply p2 k
          have hba := XREAL_0.sub_isReal hb ha
          have hc1s := realC h1sR; have hcs := realC hsR; have hca := realC ha; have hcba := realC hba
          have hcr1 := realC hr1R; have hcr2 := realC hr2R
          change (FUNCT_3.one -ᶜ s) *ᶜ (a +ᶜ r1 *ᶜ (b -ᶜ a)) +ᶜ s *ᶜ (a +ᶜ r2 *ᶜ (b -ᶜ a)) = a +ᶜ t *ᶜ (b -ᶜ a)
          rw [XCMPLX_1.th8 hc1s hca (XCMPLX_0.mul_isComplex hcr1 hcba),
              XCMPLX_1.th8 hcs hca (XCMPLX_0.mul_isComplex hcr2 hcba)]
          let A := (FUNCT_3.one -ᶜ s) *ᶜ a
          let B := (FUNCT_3.one -ᶜ s) *ᶜ (r1 *ᶜ (b -ᶜ a))
          let C := s *ᶜ a
          let D := s *ᶜ (r2 *ᶜ (b -ᶜ a))
          have hA := XCMPLX_0.mul_isComplex hc1s hca
          have hB := XCMPLX_0.mul_isComplex hc1s (XCMPLX_0.mul_isComplex hcr1 hcba)
          have hC := XCMPLX_0.mul_isComplex hcs hca
          have hD := XCMPLX_0.mul_isComplex hcs (XCMPLX_0.mul_isComplex hcr2 hcba)
          have hrearr : (A +ᶜ B) +ᶜ (C +ᶜ D) = (A +ᶜ C) +ᶜ (B +ᶜ D) := by
            rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.add_isComplex hC hD),
                XCMPLX_1.th1 hB hC hD, XCMPLX_0.add_comm hB hC,
                ← XCMPLX_1.th1 hC hB hD, XCMPLX_1.th1 hA hC (XCMPLX_0.add_isComplex hB hD)]
          rw [hrearr]
          have hAC : A +ᶜ C = a := by
            change (FUNCT_3.one -ᶜ s) *ᶜ a +ᶜ s *ᶜ a = a
            rw [← add_mul_c h1sR hsR ha, ← XCMPLX_1.th27 (realC one_isReal) hcs, one_mul_c ha]
          have hBD : B +ᶜ D = t *ᶜ (b -ᶜ a) := by
            change (FUNCT_3.one -ᶜ s) *ᶜ (r1 *ᶜ (b -ᶜ a)) +ᶜ s *ᶜ (r2 *ᶜ (b -ᶜ a)) = _
            rw [XCMPLX_1.th4 hc1s hcr1 hcba, XCMPLX_1.th4 hcs hcr2 hcba,
                ← add_mul_c (XREAL_0.mul_isReal h1sR hr1R) (XREAL_0.mul_isReal hsR hr2R) hba]
          rw [hAC, hBD]
        have hdiff := convex_comb_diff hn hp1 hp2 htR zero_isReal
        rw [← hp1_t, ← hp1_0, sub_zero_c htR] at hdiff
        have hnorm0 : EUCLID.norm (VALUED_1.smul t (VALUED_1.fsub p2 p1)) = (∅ : TarskiSet.{u}) := by
          rw [← hdiff]
          exact (EUCLID.th16 hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp1)).mpr rfl
        have hfs := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (EUCLID.fsub_mem_REALn hn (EUCLID.th22 hn ▸ hp2) (EUCLID.th22 hn ▸ hp1))).1
        rw [EUCLID.th11 htR hfs] at hnorm0
        have hd_ne : EUCLID.norm (VALUED_1.fsub p2 p1) ≠ (∅ : TarskiSet.{u}) :=
          fun h0 => h12 ((EUCLID.th16 hn (EUCLID.th22 hn ▸ hp2) (EUCLID.th22 hn ▸ hp1)).mp h0).symm
        have habs_t0 : COMPLEX1.abs t = (∅ : TarskiSet.{u}) :=
          (XCMPLX_1.th6 (realC (COMPLEX1.cabs_isReal t)) (realC (EUCLID.norm_isReal _)) hnorm0).resolve_right hd_ne
        have ht0 : t = (∅ : TarskiSet.{u}) := COMPLEX1.th45 (realC htR) habs_t0
        have hp1m : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ s) *ᶜ r1 :=
          XREAL_1.th127 h1sR hr1R h1s_pos.1 hr10
        have hp2m : (∅ : TarskiSet.{u}) ≤ᵉ s *ᶜ r2 :=
          XREAL_1.th127 hsR hr2R hs0 hr20
        have hm1_0 : (FUNCT_3.one -ᶜ s) *ᶜ r1 = (∅ : TarskiSet.{u}) := by
          have hle : (FUNCT_3.one -ᶜ s) *ᶜ r1 ≤ᵉ (∅ : TarskiSet.{u}) := by
            have := XREAL_1.th31 (XREAL_0.mul_isReal hsR hr2R) (XREAL_0.mul_isReal h1sR hr1R) hp2m
            rw [XCMPLX_0.add_comm (realC (XREAL_0.mul_isReal hsR hr2R)) (realC (XREAL_0.mul_isReal h1sR hr1R))] at this
            change (FUNCT_3.one -ᶜ s) *ᶜ r1 ≤ᵉ t at this
            rwa [ht0] at this
          exact XXREAL_0.th1 (realE (XREAL_0.mul_isReal h1sR hr1R)) (realE zero_isReal) hle hp1m
        have hr1_0 : r1 = (∅ : TarskiSet.{u}) :=
          (XCMPLX_1.th6 (realC h1sR) (realC hr1R) hm1_0).resolve_left (fun h => h1s_pos.2 h.symm)
        rw [hq1eq, hr1_0, ← hp1_0]

/-- `SPPOL_1:8` (`Th8`): `LSeg(p1, p2) = LSeg(q1, q2) → (p1 = q1 ∧ p2 = q2) ∨ (p1 = q2 ∧ p2 = q1)`. -/
theorem th8 {n p1 p2 q1 q2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hq2 : q2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (heq : TOPREAL1.LSegN n hn p1 p2 = TOPREAL1.LSegN n hn q1 q2) :
    (p1 = q1 ∧ p2 = q2) ∨ (p1 = q2 ∧ p2 = q1) := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have h1 : p1 = q1 ∨ p1 = q2 :=
    th7 hn hp1 hp2 hq1 hq2 (fun _ h => heq.symm ▸ h) (heq ▸ RLTOPSP1.th68 hV hp1 hp2)
  have h2 : p2 = q1 ∨ p2 = q2 :=
    th7 hn hp2 hp1 hq1 hq2 (fun _ h => LSegN_symm hn hp1 hp2 ▸ heq.symm ▸ h)
      (heq ▸ LSegN_symm hn hp1 hp2 ▸ RLTOPSP1.th68 hV hp2 hp1)
  have h3 : q1 = p1 ∨ q1 = p2 :=
    th7 hn hq1 hq2 hp1 hp2 (fun _ h => heq ▸ h) (heq.symm ▸ RLTOPSP1.th68 hV hq1 hq2)
  have h4 : q2 = p1 ∨ q2 = p2 :=
    th7 hn hq2 hq1 hp1 hp2 (fun _ h => LSegN_symm hn hq1 hq2 ▸ heq ▸ h)
      (heq.symm ▸ LSegN_symm hn hq1 hq2 ▸ RLTOPSP1.th68 hV hq2 hq1)
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · rcases h4 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases h2 with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases h3 with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- `SPPOL_1:def 1` (`Def1`): `p is_extremal_in P`. -/
def isExtremalIn (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (p P : TarskiSet.{u}) : Prop :=
  p ∈ P ∧ ∀ p1 p2, p1 ∈ (EUCLID.TOP_REAL n hn).carrier → p2 ∈ (EUCLID.TOP_REAL n hn).carrier →
    p ∈ TOPREAL1.LSegN n hn p1 p2 → TOPREAL1.LSegN n hn p1 p2 ⊆ P → p = p1 ∨ p = p2

/-- `SPPOL_1:9` (`Th9`): extremality is inherited by subsets containing `p`. -/
theorem th9 {n p P Q : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hext : isExtremalIn n hn p P) (hQP : Q ⊆ P) (hpQ : p ∈ Q) :
    isExtremalIn n hn p Q :=
  ⟨hpQ, fun p1 p2 hp1 hp2 hpin hsub =>
    hext.2 p1 p2 hp1 hp2 hpin (fun x hx => hQP x (hsub x hx))⟩

/-- `SPPOL_1:10` (`Th10`): `p is_extremal_in {p}`. -/
theorem th10 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isExtremalIn n hn p (TARSKI.singleton p) := by
  refine ⟨(TARSKI.def1 p p).mpr rfl, fun p1 _ hp1 hp2 _ hsub => ?_⟩
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  exact Or.inl ((TARSKI.def1 p p1).mp (hsub p1 (RLTOPSP1.th68 hV hp1 hp2))).symm

/-- `SPPOL_1:11` (`Th11`): `p1 is_extremal_in LSeg(p1, p2)`. -/
theorem th11 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    isExtremalIn n hn p1 (TOPREAL1.LSegN n hn p1 p2) :=
  ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace hn) hp1 hp2,
   fun _ _ hq1 hq2 hpin hsub => th7 hn hp1 hp2 hq1 hq2 hsub hpin⟩

/-- `SPPOL_1:12` (`Th12`): `p2 is_extremal_in LSeg(p1, p2)`. -/
theorem th12 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    isExtremalIn n hn p2 (TOPREAL1.LSegN n hn p1 p2) :=
  LSegN_symm hn hp1 hp2 ▸ th11 hn hp2 hp1

/-- `SPPOL_1:13` (`Th13`): `p is_extremal_in LSeg(p1, p2) → p = p1 ∨ p = p2`. -/
theorem th13 {n p p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hext : isExtremalIn n hn p (TOPREAL1.LSegN n hn p1 p2)) :
    p = p1 ∨ p = p2 :=
  hext.2 p1 p2 hp1 hp2 hext.1 (fun _ h => h)

/-- `SPPOL_1:14` (`Th14`): if `p1`1 ≠ p2`1` and `p1`2 ≠ p2`2`, then there is an interior point
    `p ∈ LSeg(p1, p2)` with both coordinates distinct from both endpoints. -/
theorem th14 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p1 ≠ EUCLID.coord1 p2) (h2 : EUCLID.coord2 p1 ≠ EUCLID.coord2 p2) :
    ∃ p, p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ p ∈ TOPREAL1.LSeg2 p1 p2 ∧
      EUCLID.coord1 p ≠ EUCLID.coord1 p1 ∧ EUCLID.coord1 p ≠ EUCLID.coord1 p2 ∧
      EUCLID.coord2 p ≠ EUCLID.coord2 p1 ∧ EUCLID.coord2 p ≠ EUCLID.coord2 p2 := by
  have hx1 := coord1_isReal hp1; have hy1 := coord2_isReal hp1
  have hx2 := coord1_isReal hp2; have hy2 := coord2_isReal hp2
  have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
    rw [← one_add_one]; exact XREAL_1.th31 one_isReal one_isReal zero_lt_one.1
  have h2pos : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 :=
    lt_of_lt_of_le zero_isReal one_isReal two_isReal zero_lt_one h1le2
  have h2ne0 : (CARD_1.num2 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => h2pos.2 h.symm
  let half := FUNCT_3.one /ᶜ CARD_1.num2
  have hhalfR : XREAL_0.isReal half := XREAL_0.div_isReal one_isReal two_isReal
  have hhalf0 : (∅ : TarskiSet.{u}) ≤ᵉ half := (XREAL_1.th139 one_isReal two_isReal zero_lt_one h2pos).1
  have hhalf1 : half ≤ᵉ FUNCT_3.one := XREAL_1.th183 one_isReal two_isReal zero_lt_one.1 h1le2
  have h1_half : FUNCT_3.one -ᶜ half = half := by
    have hsum : half +ᶜ half = FUNCT_3.one := by
      rw [XCMPLX_1.th62 (realC one_isReal) (realC one_isReal) (realC two_isReal), one_add_one,
          XCMPLX_1.th60 (realC two_isReal) h2ne0]
    rw [← hsum]; exact (XCMPLX_1.th26 (realC hhalfR) (realC hhalfR)).symm
  let p := ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
    (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ half) p1)
    (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct half p2)
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural (XREAL_0.sub_isReal one_isReal hhalfR) hp1)
      (tr_smul_mem EUCLID.two_isNatural hhalfR hp2)
  have hp_seg : p ∈ TOPREAL1.LSeg2 p1 p2 :=
    (LSegN_mem EUCLID.two_isNatural hp1 hp2).mpr ⟨half, hhalfR, hhalf0, hhalf1, rfl⟩
  have hp_eq : p = EUCLID.point2
      ((EUCLID.coord1 p1 +ᶜ EUCLID.coord1 p2) /ᶜ CARD_1.num2)
      ((EUCLID.coord2 p1 +ᶜ EUCLID.coord2 p2) /ᶜ CARD_1.num2) := by
    change ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma _ _ = _
    rw [h1_half, EUCLID.th53 hp1, EUCLID.th53 hp2,
        EUCLID.th58 hhalfR hx1 hy1, EUCLID.th58 hhalfR hx2 hy2,
        EUCLID.th56 (XREAL_0.mul_isReal hhalfR hx1) (XREAL_0.mul_isReal hhalfR hy1)
          (XREAL_0.mul_isReal hhalfR hx2) (XREAL_0.mul_isReal hhalfR hy2),
        ← XCMPLX_1.th8 (realC hhalfR) (realC hx1) (realC hx2),
        ← XCMPLX_1.th8 (realC hhalfR) (realC hy1) (realC hy2)]
    have hm : ∀ z, XREAL_0.isReal z → half *ᶜ z = z /ᶜ CARD_1.num2 := fun z hz => by
      change (FUNCT_3.one /ᶜ CARD_1.num2) *ᶜ z = z /ᶜ CARD_1.num2
      rw [XCMPLX_0.mul_comm (realC hhalfR) (realC hz)]
      exact XCMPLX_1.th99 (realC hz) (realC two_isReal)
    rw [hm _ (XREAL_0.add_isReal hx1 hx2), hm _ (XREAL_0.add_isReal hy1 hy2),
        (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2, (EUCLID.th52 _ _).2]
  have hmid_ne : ∀ a b, XREAL_0.isReal a → XREAL_0.isReal b → a ≠ b →
      (a +ᶜ b) /ᶜ CARD_1.num2 ≠ a ∧ (a +ᶜ b) /ᶜ CARD_1.num2 ≠ b := by
    intro a b ha hb hab
    have h2x : ∀ x, XREAL_0.isReal x → x *ᶜ CARD_1.num2 = x +ᶜ x := fun x hx => by
      rw [← one_add_one, XCMPLX_1.th8 (realC hx) (realC one_isReal) (realC one_isReal), mul_one_c hx]
    constructor
    · intro heq
      have hmul := congrArg (· *ᶜ CARD_1.num2) heq
      rw [XCMPLX_1.th87 (realC (XREAL_0.add_isReal ha hb)) (realC two_isReal) h2ne0, h2x a ha] at hmul
      exact hab (XCMPLX_1.th2 (realC hb) (realC ha) (realC ha) (by
        rw [XCMPLX_0.add_comm (realC hb) (realC ha)]; exact hmul)).symm
    · intro heq
      have hmul := congrArg (· *ᶜ CARD_1.num2) heq
      rw [XCMPLX_1.th87 (realC (XREAL_0.add_isReal ha hb)) (realC two_isReal) h2ne0, h2x b hb] at hmul
      exact hab (XCMPLX_1.th2 (realC ha) (realC hb) (realC hb) hmul)
  have ⟨hc1a, hc1b⟩ := hmid_ne _ _ hx1 hx2 h1
  have ⟨hc2a, hc2b⟩ := hmid_ne _ _ hy1 hy2 h2
  refine ⟨p, hp_car, hp_seg, ?_, ?_, ?_, ?_⟩ <;> rw [hp_eq]
  · rw [(EUCLID.th52 _ _).1]; exact hc1a
  · rw [(EUCLID.th52 _ _).1]; exact hc1b
  · rw [(EUCLID.th52 _ _).2]; exact hc2a
  · rw [(EUCLID.th52 _ _).2]; exact hc2b


/-- `SPPOL_1:6` (`Th6`): every closed nonempty subset `P ⊆ LSeg(p1, p2)` attains a minimum parameter `s ∈ [0, 1]`. -/
theorem th6 {n P p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hPne : P ≠ (∅ : TarskiSet.{u}))
    (hPcl : PRE_TOPC.isClosed (EUCLID.TOP_REAL n hn).toTopStruct P)
    (hPsub : P ⊆ TOPREAL1.LSegN n hn p1 p2) :
    ∃ s, XREAL_0.isReal s ∧ (∅ : TarskiSet.{u}) ≤ᵉ s ∧ s ≤ᵉ FUNCT_3.one ∧
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ s) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct s p2) ∈ P ∧
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) ≤ᵉ r → r ≤ᵉ FUNCT_3.one →
        ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2) ∈ P →
        s ≤ᵉ r := by
  let A := AXIOMS.sep (XXREAL_1.closedInt (∅ : TarskiSet.{u}) FUNCT_3.one) (fun r =>
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2) ∈ P)
  have hA_mem : ∀ r, r ∈ A ↔ XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2) ∈ P := by
    intro r; unfold A
    rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨hrI, hP⟩
      have hrR : XREAL_0.isReal r := (XREAL_0.def1 r).mpr (RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal r hrI)
      have ⟨h0, h1⟩ := (XXREAL_1.th1 (realE hrR)).mp hrI
      exact ⟨hrR, h0, h1, hP⟩
    · rintro ⟨hrR, h0, h1, hP⟩
      exact ⟨(XXREAL_1.th1 (realE hrR)).mpr ⟨h0, h1⟩, hP⟩
  have hA_real : MEMBERED.isRealMembered A := fun r hr => ((hA_mem r).mp hr).1
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hPne
  obtain ⟨r0, hr0R, hr00, hr01, hx0eq⟩ := (LSegN_mem hn hp1 hp2).mp (hPsub x0 hx0)
  have hA_ne : A ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact not_mem_empty r0 (h0 ▸ (hA_mem r0).mpr ⟨hr0R, hr00, hr01, hx0eq ▸ hx0⟩)
  have hA_bb : XXREAL_2.isBoundedBelow A :=
    ⟨(∅ : TarskiSet.{u}), zero_isReal, realE zero_isReal, fun r hr => ((hA_mem r).mp hr).2.1⟩
  obtain ⟨s, hsR, hs_lb, hs_app⟩ := SEQ_4.th7 hA_real hA_ne hA_bb
  have hs0 : (∅ : TarskiSet.{u}) ≤ᵉ s := Classical.byContradiction fun hlt_not => by
    have hs_neg : s <ᵉ (∅ : TarskiSet.{u}) := by
      rcases XXREAL_0.le_connected (realE zero_isReal) (realE hsR) with h | h
      · exact False.elim (hlt_not h)
      · exact ⟨h, fun heq => hlt_not (heq.symm ▸ XXREAL_0.le_refl (realE zero_isReal))⟩
    let eps := (∅ : TarskiSet.{u}) -ᶜ s
    have hepsR : XREAL_0.isReal eps := XREAL_0.sub_isReal zero_isReal hsR
    have heps_pos : (∅ : TarskiSet.{u}) <ᵉ eps := XREAL_1.th50 hsR zero_isReal hs_neg
    obtain ⟨r, hrA, hlt⟩ := hs_app eps hepsR heps_pos
    have hsum : s +ᶜ eps = (∅ : TarskiSet.{u}) := by
      change s +ᶜ ((∅ : TarskiSet.{u}) -ᶜ s) = (∅ : TarskiSet.{u})
      rw [XCMPLX_0.add_comm (realC hsR) (realC hepsR)]
      exact (XCMPLX_1.th27 (realC zero_isReal) (realC hsR)).symm
    rw [hsum] at hlt
    have hr0 := ((hA_mem r).mp hrA).2.1
    exact hlt.2 (XXREAL_0.th1 (realE ((hA_mem r).mp hrA).1) (realE zero_isReal) hlt.1 hr0)
  have hs1 : s ≤ᵉ FUNCT_3.one :=
    XXREAL_0.th2 (realE hsR) (realE hr0R) (realE one_isReal)
      (hs_lb r0 ((hA_mem r0).mpr ⟨hr0R, hr00, hr01, hx0eq ▸ hx0⟩)) hr01
  let q := ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
    (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ s) p1)
    (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct s p2)
  have hq_car : q ∈ (EUCLID.TOP_REAL n hn).carrier :=
    tr_add_mem hn (tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hsR) hp1) (tr_smul_mem hn hsR hp2)
  have hq_in_P : q ∈ P := by
    by_cases h12 : p1 = p2
    · have hq_eq : q = x0 := by
        have hdiff := convex_comb_diff hn hp1 hp2 hsR hr0R
        rw [← hx0eq, ← h12] at hdiff
        have hsub0 : EUCLID.norm (VALUED_1.fsub p1 p1) = (∅ : TarskiSet.{u}) :=
          (EUCLID.th16 hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp1)).mpr rfl
        have hfs := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (EUCLID.fsub_mem_REALn hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp1))).1
        have hnorm0 : EUCLID.norm (VALUED_1.fsub q x0) = (∅ : TarskiSet.{u}) := by
          change EUCLID.norm (VALUED_1.fsub (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ s) p1)
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct s p2)) x0) = (∅ : TarskiSet.{u})
          rw [← h12, hdiff, EUCLID.th11 (XREAL_0.sub_isReal hsR hr0R) hfs, hsub0, mul_zero_c (COMPLEX1.cabs_isReal _)]
        exact (EUCLID.th16 hn (EUCLID.th22 hn ▸ hq_car) (EUCLID.th22 hn ▸ RLTOPSP1.LSeg_sub _ _ _ x0 (hPsub x0 hx0))).mp hnorm0
      rwa [hq_eq]
    · refine Classical.byContradiction fun hq_not => ?_
      have hPsub_car : P ⊆ (EUCLID.TOP_REAL n hn).carrier :=
        fun x hx => RLTOPSP1.LSeg_sub _ _ _ x (hPsub x hx)
      have hopen : PRE_TOPC.isOpen (EUCLID.TOP_REAL n hn).toTopStruct ((EUCLID.TOP_REAL n hn).carrier \ P) :=
        hPcl
      have hq_compl : q ∈ (EUCLID.TOP_REAL n hn).carrier \ P :=
        (XBOOLE_0.def5 _ _ _).mpr ⟨hq_car, hq_not⟩
      have hfam : (EUCLID.TOP_REAL n hn).carrier \ P ∈ PCOMPS_1.Family_open_set (EUCLID.Euclid n) := hopen
      have hsub_eu : (EUCLID.TOP_REAL n hn).carrier \ P ⊆ (EUCLID.Euclid n).carrier := by
        rw [EUCLID.th22 hn]; exact fun x hx => ((XBOOLE_0.def5 _ _ _).mp hx).1
      obtain ⟨eps, hepsR, heps_pos, hball_sub⟩ :=
        (PCOMPS_1.mem_Family_open_set_iff hsub_eu).mp hfam q hq_compl
      let d := EUCLID.norm (VALUED_1.fsub p2 p1)
      have hdR : XREAL_0.isReal d := EUCLID.norm_isReal _
      have hd_ne : d ≠ (∅ : TarskiSet.{u}) :=
        fun h0 => h12 ((EUCLID.th16 hn (EUCLID.th22 hn ▸ hp2) (EUCLID.th22 hn ▸ hp1)).mp h0).symm
      have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d :=
        ⟨EUCLID.th9 ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (EUCLID.fsub_mem_REALn hn (EUCLID.th22 hn ▸ hp2) (EUCLID.th22 hn ▸ hp1))).1, fun h => hd_ne h.symm⟩
      let delta := eps /ᶜ d
      have hdeltaR : XREAL_0.isReal delta := XREAL_0.div_isReal hepsR hdR
      have hdelta_pos : (∅ : TarskiSet.{u}) <ᵉ delta := XREAL_1.th139 hepsR hdR heps_pos hd_pos
      obtain ⟨r, hrA, hr_lt⟩ := hs_app delta hdeltaR hdelta_pos
      have ⟨hrR, _, _, hqr_in⟩ := (hA_mem r).mp hrA
      have hs_le_r : s ≤ᵉ r := hs_lb r hrA
      have hrs0 : (∅ : TarskiSet.{u}) ≤ᵉ r -ᶜ s := XREAL_1.th48 hsR hrR hs_le_r
      have hrs_lt : r -ᶜ s <ᵉ delta :=
        ⟨(XREAL_1.th20 hrR hsR hdeltaR).mp hr_lt.1, fun heq => hr_lt.2 (by
          rw [← heq, XCMPLX_0.add_comm (realC hsR) (realC (XREAL_0.sub_isReal hrR hsR)),
              ← XCMPLX_1.th27 (realC hrR) (realC hsR)])⟩
      let qr := ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2)
      have hqr_car : qr ∈ (EUCLID.TOP_REAL n hn).carrier :=
        tr_add_mem hn (tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hrR) hp1) (tr_smul_mem hn hrR hp2)
      have hdist_eq : METRIC_1.dist (EUCLID.Euclid n) q qr = (r -ᶜ s) *ᶜ d := by
        rw [th39 hn hq_car hqr_car rfl rfl]
        have hsym : EUCLID.norm (VALUED_1.fsub q qr) = EUCLID.norm (VALUED_1.fsub qr q) := by
          have hqR : q ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hq_car
          have hqrR : qr ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hqr_car
          have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL q).mp hqR
          have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL qr).mp hqrR
          unfold EUCLID.norm; rw [EUCLID.th20 ht1.1 ht2.1]
        rw [hsym, convex_comb_diff hn hp1 hp2 hrR hsR]
        have hfs := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (EUCLID.fsub_mem_REALn hn (EUCLID.th22 hn ▸ hp2) (EUCLID.th22 hn ▸ hp1))).1
        rw [EUCLID.th11 (XREAL_0.sub_isReal hrR hsR) hfs, COMPLEX1.th43 (XREAL_0.sub_isReal hrR hsR) hrs0]
      have hdist_lt : METRIC_1.dist (EUCLID.Euclid n) q qr <ᵉ eps := by
        rw [hdist_eq]
        have hmul := XREAL_1.th68 (XREAL_0.sub_isReal hrR hsR) hdeltaR hdR hd_pos hrs_lt
        rwa [XCMPLX_1.th87 (realC hepsR) (realC hdR) hd_ne] at hmul
      have hqE : q ∈ (EUCLID.Euclid n).carrier := by change q ∈ EUCLID.REALn n; exact EUCLID.th22 hn ▸ hq_car
      have hqrE : qr ∈ (EUCLID.Euclid n).carrier := by change qr ∈ EUCLID.REALn n; exact EUCLID.th22 hn ▸ hqr_car
      have hqr_ball : qr ∈ METRIC_1.Ball (EUCLID.Euclid n) q eps :=
        (METRIC_1.th11 (mem_elem hqE) (mem_elem hqrE)).mpr ⟨EUCLID.Euclid_nonempty hn, hdist_lt⟩
      exact ((XBOOLE_0.def5 _ _ _).mp (hball_sub qr hqr_ball)).2 hqr_in
  exact ⟨s, hsR, hs0, hs1, hq_in_P, fun r hrR hr0 hr1 hrP =>
    hs_lb r ((hA_mem r).mpr ⟨hrR, hr0, hr1, hrP⟩)⟩

/-- Registration (`SPPOL_1` after `Th8`): `LSeg(p1, p2)` is compact in `TOP-REAL n`. -/
theorem LSeg_isCompact {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    COMPTS_1.isCompactSubset (EUCLID.TOP_REAL n hn).toTopStruct (TOPREAL1.LSegN n hn p1 p2) := by
  by_cases h12 : p1 = p2
  · have hsing : TOPREAL1.LSegN n hn p1 p2 = TARSKI.singleton p1 := by
      rw [← h12]; exact RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace hn) hp1
    rw [hsing]
    intro F hFfam hFcov _
    obtain ⟨U, hp1U, hUF⟩ := (TARSKI.def4 F p1).mp (hFcov p1 ((TARSKI.def1 p1 p1).mpr rfl))
    refine ⟨TARSKI.singleton U, ?_, fun X hX => ((TARSKI.def1 U X).mp hX) ▸ hUF,
      fun x hx => ?_, FINSET_1.singleton_isFinite U⟩
    · intro X hX; exact hFfam X (((TARSKI.def1 U X).mp hX) ▸ hUF)
    · rw [(TARSKI.def1 p1 x).mp hx]
      exact (TARSKI.def4 _ p1).mpr ⟨U, hp1U, (TARSKI.def1 U U).mpr rfl⟩
  · obtain ⟨f, hffn, hfhom, _, _⟩ := TOPREAL1.th9 hn hp1 hp2 h12
    have hI01_comp : COMPTS_1.isCompact BORSUK_1.I01.{u} := by
      rw [← TOPMETR.th20]
      exact HEINE.th4 zero_isReal one_isReal XREAL_0.lm8
    have hPsub : TOPREAL1.LSegN n hn p1 p2 ⊆ (EUCLID.TOP_REAL n hn).carrier := RLTOPSP1.LSeg_sub _ _ _
    rw [COMPTS_1.th3 hPsub]
    exact COMPTS_1.th14 hffn hfhom.2.1 hfhom.2.2.1 hI01_comp hfhom.2.2.2.2.1

/-! ## Section 3: Horizontal and Vertical Subsets, Closedness of `LSeg(f, i)` and `L~f` (`Def2`–`Def3`, `Th15`–`Th26`, `Th40`–`Th41`) -/

/-- `SPPOL_1:def 2` (`Def2`): `P is horizontal` in `TOP-REAL 2`. -/
def isHorizontal (P : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ P → q ∈ P → EUCLID.coord2 p = EUCLID.coord2 q

/-- `SPPOL_1:def 3` (`Def3`): `P is vertical` in `TOP-REAL 2`. -/
def isVertical (P : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ P → q ∈ P → EUCLID.coord1 p = EUCLID.coord1 q

/-- `SPPOL_1:Lm1`: a non-trivial horizontal subset of `TOP-REAL 2` is non-vertical. -/
theorem lm1 {P : TarskiSet.{u}}
    (hPsub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hnt : ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q)
    (hhor : isHorizontal P) :
    ¬ isVertical P := by
  intro hver
  obtain ⟨p, q, hp, hq, hne⟩ := hnt
  have hc1 := hver p q hp hq
  have hc2 := hhor p q hp hq
  exact hne (by rw [EUCLID.th53 (hPsub p hp), EUCLID.th53 (hPsub q hq), hc1, hc2])

/-- Cluster registration (`SPPOL_1` after `Lm1`): non-trivial horizontal subsets of `TOP-REAL 2` are non-vertical. -/
theorem nonTrivial_horizontal_nonVertical {P : TarskiSet.{u}}
    (hPsub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hnt : ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q) (hhor : isHorizontal P) :
    ¬ isVertical P := lm1 hPsub hnt hhor

/-- `SPPOL_1:15` (`Th15`): `p`2 = q`2 ↔ LSeg(p, q) is horizontal`. -/
theorem th15 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    EUCLID.coord2 p = EUCLID.coord2 q ↔ isHorizontal (TOPREAL1.LSeg2 p q) := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  constructor
  · intro heq u v hu hv
    have hu' : EUCLID.coord2 u = EUCLID.coord2 p := by
      have h1 := TOPREAL3.th12 (coord2_isReal hp) (coord1_isReal hp) (coord1_isReal hq) (by
        rw [← EUCLID.th53 hp, heq, ← EUCLID.th53 hq]; exact hu)
      exact h1
    have hv' : EUCLID.coord2 v = EUCLID.coord2 p := by
      have h1 := TOPREAL3.th12 (coord2_isReal hp) (coord1_isReal hp) (coord1_isReal hq) (by
        rw [← EUCLID.th53 hp, heq, ← EUCLID.th53 hq]; exact hv)
      exact h1
    exact hu'.trans hv'.symm
  · intro hhor
    exact hhor p q (RLTOPSP1.th68 hV hp hq) (by change q ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural p q; rw [LSegN_symm EUCLID.two_isNatural hp hq]; exact RLTOPSP1.th68 hV hq hp)

/-- `SPPOL_1:16` (`Th16`): `p`1 = q`1 ↔ LSeg(p, q) is vertical`. -/
theorem th16 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    EUCLID.coord1 p = EUCLID.coord1 q ↔ isVertical (TOPREAL1.LSeg2 p q) := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  constructor
  · intro heq u v hu hv
    have hu' : EUCLID.coord1 u = EUCLID.coord1 p :=
      TOPREAL3.th11 (coord1_isReal hp) (coord2_isReal hp) (coord2_isReal hq) (by
        rw [← EUCLID.th53 hp, heq, ← EUCLID.th53 hq]; exact hu)
    have hv' : EUCLID.coord1 v = EUCLID.coord1 p :=
      TOPREAL3.th11 (coord1_isReal hp) (coord2_isReal hp) (coord2_isReal hq) (by
        rw [← EUCLID.th53 hp, heq, ← EUCLID.th53 hq]; exact hv)
    exact hu'.trans hv'.symm
  · intro hver
    exact hver p q (RLTOPSP1.th68 hV hp hq) (by change q ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural p q; rw [LSegN_symm EUCLID.two_isNatural hp hq]; exact RLTOPSP1.th68 hV hq hp)

/-- `SPPOL_1:40` (`Th40`): if `LSeg(p, q)` is horizontal and `r ∈ LSeg(p, q)`, then `p`2 = r`2`. -/
theorem th40 {p q r : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hhor : isHorizontal (TOPREAL1.LSeg2 p q)) (hr : r ∈ TOPREAL1.LSeg2 p q) :
    EUCLID.coord2 p = EUCLID.coord2 r :=
  hhor p r (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp hq) hr

/-- `SPPOL_1:41` (`Th41`): if `LSeg(p, q)` is vertical and `r ∈ LSeg(p, q)`, then `p`1 = r`1`. -/
theorem th41 {p q r : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hver : isVertical (TOPREAL1.LSeg2 p q)) (hr : r ∈ TOPREAL1.LSeg2 p q) :
    EUCLID.coord1 p = EUCLID.coord1 r :=
  hver p r (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp hq) hr

/-- `SPPOL_1:17` (`Th17`): if two points on `LSeg(p, q)` have distinct `x` and equal `y`, then `LSeg(p, q)` is horizontal. -/
theorem th17 {p q p1 p2 : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp1 : p1 ∈ TOPREAL1.LSeg2 p q) (hp2 : p2 ∈ TOPREAL1.LSeg2 p q)
    (hx : EUCLID.coord1 p1 ≠ EUCLID.coord1 p2) (hy : EUCLID.coord2 p1 = EUCLID.coord2 p2) :
    isHorizontal (TOPREAL1.LSeg2 p q) := by
  obtain ⟨r1, hr1R, _, _, hp1eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hp1
  obtain ⟨r2, hr2R, _, _, hp2eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hp2
  have hpx := coord1_isReal hp; have hpy := coord2_isReal hp
  have hqx := coord1_isReal hq; have hqy := coord2_isReal hq
  have hcoord : ∀ r u, XREAL_0.isReal r →
      u = ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p)
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r q) →
      EUCLID.coord1 u = EUCLID.coord1 p +ᶜ r *ᶜ (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) ∧
      EUCLID.coord2 u = EUCLID.coord2 p +ᶜ r *ᶜ (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) := by
    intro r u hr hu
    have h1r := XREAL_0.sub_isReal one_isReal hr
    rw [hu, EUCLID.th53 hp, EUCLID.th53 hq,
        EUCLID.th58 h1r hpx hpy, EUCLID.th58 hr hqx hqy,
        EUCLID.th56 (XREAL_0.mul_isReal h1r hpx) (XREAL_0.mul_isReal h1r hpy)
          (XREAL_0.mul_isReal hr hqx) (XREAL_0.mul_isReal hr hqy),
        (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2,
        convex_comb_eq_add_r hr hpx hqx, convex_comb_eq_add_r hr hpy hqy,
        ← EUCLID.th53 hp, ← EUCLID.th53 hq]
    exact ⟨rfl, rfl⟩
  have ⟨hx1, hy1⟩ := hcoord r1 p1 hr1R hp1eq
  have ⟨hx2, hy2⟩ := hcoord r2 p2 hr2R hp2eq
  have hr_ne : r1 ≠ r2 := fun h => hx (by rw [hx1, hx2, h])
  rw [hy1, hy2] at hy
  have hmul_eq : r1 *ᶜ (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) = r2 *ᶜ (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) := by
    have h := congrArg (· -ᶜ EUCLID.coord2 p) hy
    rw [XCMPLX_0.add_comm (realC hpy) (realC (XREAL_0.mul_isReal hr1R (XREAL_0.sub_isReal hqy hpy))),
        XCMPLX_0.add_comm (realC hpy) (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqy hpy))),
        (XCMPLX_1.th26 (realC (XREAL_0.mul_isReal hr1R (XREAL_0.sub_isReal hqy hpy))) (realC hpy)).symm,
        (XCMPLX_1.th26 (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqy hpy))) (realC hpy)).symm] at h
    exact h
  have hdiff0 : (r1 -ᶜ r2) *ᶜ (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) = (∅ : TarskiSet.{u}) := by
    rw [sub_mul_c hr1R hr2R (XREAL_0.sub_isReal hqy hpy), hmul_eq,
        XCMPLX_1.th14 (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqy hpy)))]
  have hr12_ne : r1 -ᶜ r2 ≠ (∅ : TarskiSet.{u}) := fun h => hr_ne (XCMPLX_1.th15 (realC hr1R) (realC hr2R) h)
  have hdy0 : EUCLID.coord2 q -ᶜ EUCLID.coord2 p = (∅ : TarskiSet.{u}) :=
    (XCMPLX_1.th6 (realC (XREAL_0.sub_isReal hr1R hr2R)) (realC (XREAL_0.sub_isReal hqy hpy)) hdiff0).resolve_left hr12_ne
  exact (th15 hp hq).mp (XCMPLX_1.th15 (realC hqy) (realC hpy) hdy0).symm

/-- `SPPOL_1:18` (`Th18`): if two points on `LSeg(p, q)` have distinct `y` and equal `x`, then `LSeg(p, q)` is vertical. -/
theorem th18 {p q p1 p2 : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp1 : p1 ∈ TOPREAL1.LSeg2 p q) (hp2 : p2 ∈ TOPREAL1.LSeg2 p q)
    (hy : EUCLID.coord2 p1 ≠ EUCLID.coord2 p2) (hx : EUCLID.coord1 p1 = EUCLID.coord1 p2) :
    isVertical (TOPREAL1.LSeg2 p q) := by
  obtain ⟨r1, hr1R, _, _, hp1eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hp1
  obtain ⟨r2, hr2R, _, _, hp2eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hp2
  have hpx := coord1_isReal hp; have hpy := coord2_isReal hp
  have hqx := coord1_isReal hq; have hqy := coord2_isReal hq
  have hcoord : ∀ r u, XREAL_0.isReal r →
      u = ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p)
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r q) →
      EUCLID.coord1 u = EUCLID.coord1 p +ᶜ r *ᶜ (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) ∧
      EUCLID.coord2 u = EUCLID.coord2 p +ᶜ r *ᶜ (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) := by
    intro r u hr hu
    have h1r := XREAL_0.sub_isReal one_isReal hr
    rw [hu, EUCLID.th53 hp, EUCLID.th53 hq,
        EUCLID.th58 h1r hpx hpy, EUCLID.th58 hr hqx hqy,
        EUCLID.th56 (XREAL_0.mul_isReal h1r hpx) (XREAL_0.mul_isReal h1r hpy)
          (XREAL_0.mul_isReal hr hqx) (XREAL_0.mul_isReal hr hqy),
        (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2,
        convex_comb_eq_add_r hr hpx hqx, convex_comb_eq_add_r hr hpy hqy,
        ← EUCLID.th53 hp, ← EUCLID.th53 hq]
    exact ⟨rfl, rfl⟩
  have ⟨hx1, hy1⟩ := hcoord r1 p1 hr1R hp1eq
  have ⟨hx2, hy2⟩ := hcoord r2 p2 hr2R hp2eq
  have hr_ne : r1 ≠ r2 := fun h => hy (by rw [hy1, hy2, h])
  rw [hx1, hx2] at hx
  have hmul_eq : r1 *ᶜ (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) = r2 *ᶜ (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) := by
    have h := congrArg (· -ᶜ EUCLID.coord1 p) hx
    rw [XCMPLX_0.add_comm (realC hpx) (realC (XREAL_0.mul_isReal hr1R (XREAL_0.sub_isReal hqx hpx))),
        XCMPLX_0.add_comm (realC hpx) (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqx hpx))),
        (XCMPLX_1.th26 (realC (XREAL_0.mul_isReal hr1R (XREAL_0.sub_isReal hqx hpx))) (realC hpx)).symm,
        (XCMPLX_1.th26 (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqx hpx))) (realC hpx)).symm] at h
    exact h
  have hdiff0 : (r1 -ᶜ r2) *ᶜ (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) = (∅ : TarskiSet.{u}) := by
    rw [sub_mul_c hr1R hr2R (XREAL_0.sub_isReal hqx hpx), hmul_eq,
        XCMPLX_1.th14 (realC (XREAL_0.mul_isReal hr2R (XREAL_0.sub_isReal hqx hpx)))]
  have hr12_ne : r1 -ᶜ r2 ≠ (∅ : TarskiSet.{u}) := fun h => hr_ne (XCMPLX_1.th15 (realC hr1R) (realC hr2R) h)
  have hdx0 : EUCLID.coord1 q -ᶜ EUCLID.coord1 p = (∅ : TarskiSet.{u}) :=
    (XCMPLX_1.th6 (realC (XREAL_0.sub_isReal hr1R hr2R)) (realC (XREAL_0.sub_isReal hqx hpx)) hdiff0).resolve_left hr12_ne
  exact (th16 hp hq).mp (XCMPLX_1.th15 (realC hqx) (realC hpx) hdx0).symm

/-- Cluster registration (`SPPOL_1` after `Th18`): `LSeg(f, i)` is closed in `TOP-REAL 2`. -/
theorem LSegSeq_isClosed {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) :
    PRE_TOPC.isClosed TOPREAL1.TOP_REAL_2.{u}.toTopStruct
      (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) := by
  by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hb.1 hb.2]
    have hi_le : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
        (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
        hb.2
    have h1_le_i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        hb.1 (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
    have hidom : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨hb.1, hi_le⟩
    have hi1dom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1_le_i1, hb.2⟩
    have hfi : PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hidom, rfl⟩)
    have hfi1 : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i +ᶜ FUNCT_3.one, hi1dom, rfl⟩)
    exact COMPTS_1.th7 (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural)
      (TOPREAL1.TOP_REAL_isT2 EUCLID.two_isNatural) (RLTOPSP1.LSeg_sub _ _ _) (LSeg_isCompact EUCLID.two_isNatural hfi hfi1)
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb]
    change TOPREAL1.TOP_REAL_2.{u}.carrier \ (∅ : TarskiSet.{u}) ∈ TOPREAL1.TOP_REAL_2.{u}.topology
    have hdiff : TOPREAL1.TOP_REAL_2.{u}.carrier \ (∅ : TarskiSet.{u}) = TOPREAL1.TOP_REAL_2.{u}.carrier :=
      TARSKI.extensionality (fun x => by rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩)
    rw [hdiff]; exact (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural).1

/-- `SPPOL_1:19` (`Th19`): if `f` is special, then `LSeg(f, i)` is vertical or horizontal. -/
theorem th19 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) :
    isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) ∨
      isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) := by
  by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hb.1 hb.2]
    have hi_le : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
        (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
        hb.2
    have h1_le_i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        hb.1 (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
    have hfi : PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i, by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨hb.1, hi_le⟩, rfl⟩)
    have hfi1 : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i +ᶜ FUNCT_3.one, by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1_le_i1, hb.2⟩, rfl⟩)
    rcases hsp i hi hb.1 hb.2 with h1 | h2
    · exact Or.inl ((th16 hfi hfi1).mp h1)
    · exact Or.inr ((th15 hfi hfi1).mp h2)
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb]
    exact Or.inl (fun _ _ hp => False.elim (not_mem_empty _ hp))

/-- `SPPOL_1:20` (`Th20`): if `f` is one-to-one and `1 ≤ i, i + 1 ≤ len f`, then `LSeg(f, i)` is non-trivial. -/
theorem th20 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (h11 : FUNCT_1.isOneToOne f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    ∃ p q, p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∧
      q ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∧ p ≠ q := by
  have hi_le : i ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
      hi1
  have h1_le_i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
      h1i (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
  have hidom : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le⟩
  have hi1dom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1_le_i1, hi1⟩
  have ⟨hp1, hp2⟩ := TOPREAL1.th21 EUCLID.two_isNatural hf hi h1i hi1
  refine ⟨PARTFUN1.apply_at f i, PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one), hp1, hp2, fun heq => ?_⟩
  have hieq : i = i +ᶜ FUNCT_3.one := h11 i (i +ᶜ FUNCT_3.one) hidom hi1dom heq
  have h01 : (∅ : TarskiSet.{u}) = FUNCT_3.one := by
    have h := congrArg (· -ᶜ i) hieq
    rw [XCMPLX_1.th14 (realC (nat_isReal hi)),
        XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal),
        (XCMPLX_1.th26 (realC one_isReal) (realC (nat_isReal hi))).symm] at h
    exact h
  exact zero_lt_one.2 h01

/-- `SPPOL_1:21` (`Th21`): if `f` is one-to-one, `1 ≤ i, i+1 ≤ len f`, and `LSeg(f, i)` is vertical, then it is non-horizontal. -/
theorem th21 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (h11 : FUNCT_1.isOneToOne f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hver : isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)) :
    ¬ isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) :=
  fun hhor => lm1 (TOPREAL1.LSegSeq_subset EUCLID.two_isNatural) (th20 hf hi h11 h1i hi1) hhor hver

/-- `SPPOL_1:22` (`Th22`): `{ LSeg(f, i) : 1 ≤ i ≤ len f }` is finite. -/
theorem th22 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSET_1.isFinite (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len f)) :=
  sch_FinSeqFam hf _ _

/-- `SPPOL_1:23` (`Th23`): `{ LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f }` is finite. -/
theorem th23 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSET_1.isFinite (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)) :=
  sch_FinSeqFam hf _ _

/-- `SPPOL_1:Lm2`: `{ LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f ∧ i ≠ k ∧ i ≠ k + 1 }` is finite. -/
theorem lm2 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSET_1.isFinite (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
        i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧ i ≠ k ∧ i ≠ k +ᶜ FUNCT_3.one)) :=
  sch_FinSeqFam hf _ _

/-- `SPPOL_1:24` (`Th24`): `{ LSeg(f, i) : 1 ≤ i ≤ len f }` is a subset-family of `TOP-REAL 2`. -/
theorem th24 {f : TarskiSet.{u}} :
    SETFAM_1.isSubsetFamily (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len f))
      TOPREAL1.TOP_REAL_2.{u}.carrier := by
  intro X hX
  obtain ⟨i, _, _, rfl⟩ := mem_finSeqImage_iff.mp hX
  exact (ZFMISC_1.def1 _ _).mpr (TOPREAL1.LSegSeq_subset EUCLID.two_isNatural)

/-- `SPPOL_1:25` (`Th25`): `{ LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f }` is a subset-family of `TOP-REAL 2`. -/
theorem th25 {f : TarskiSet.{u}} :
    SETFAM_1.isSubsetFamily (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f))
      TOPREAL1.TOP_REAL_2.{u}.carrier := by
  intro X hX
  obtain ⟨i, _, _, rfl⟩ := mem_finSeqImage_iff.mp hX
  exact (ZFMISC_1.def1 _ _).mpr (TOPREAL1.LSegSeq_subset EUCLID.two_isNatural)

/-- `SPPOL_1:Lm3`: `{ LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f ∧ i ≠ k ∧ i ≠ k + 1 }` is a subset-family of `TOP-REAL 2`. -/
theorem lm3 {f k : TarskiSet.{u}} :
    SETFAM_1.isSubsetFamily (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
      (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
        i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧ i ≠ k ∧ i ≠ k +ᶜ FUNCT_3.one))
      TOPREAL1.TOP_REAL_2.{u}.carrier := by
  intro X hX
  obtain ⟨i, _, _, rfl⟩ := mem_finSeqImage_iff.mp hX
  exact (ZFMISC_1.def1 _ _).mpr (TOPREAL1.LSegSeq_subset EUCLID.two_isNatural)

private theorem finite_union_closed {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hFfin : FINSET_1.isFinite F)
    (hFfam : SETFAM_1.isSubsetFamily F T.carrier)
    (hFcl : TOPS_2.isClosedFamily T F) :
    PRE_TOPC.isClosed T (TARSKI.union F) := by
  have hP := FINSET_1.sch_Finite (A := F) (fun G =>
    SETFAM_1.isSubsetFamily G T.carrier → TOPS_2.isClosedFamily T G → PRE_TOPC.isClosed T (TARSKI.union G))
  apply hP hFfin ?_ ?_ hFfam hFcl
  · intro _ _
    rw [ZFMISC_1.th2]
    change T.carrier \ (∅ : TarskiSet.{u}) ∈ T.topology
    have hdiff : T.carrier \ (∅ : TarskiSet.{u}) = T.carrier :=
      TARSKI.extensionality (fun x => by rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩)
    rw [hdiff]; exact hT.1
  · intro x B _ _ ih hfam hcl
    have hBun : TARSKI.union (B ∪ TARSKI.singleton x) = TARSKI.union B ∪ x := by
      rw [ZFMISC_1.th78, ZFMISC_1.th25]
    rw [hBun]
    have hBfam : SETFAM_1.isSubsetFamily B T.carrier := fun Y hY => hfam Y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hY))
    have hBcl : TOPS_2.isClosedFamily T B := fun Y hY => hcl Y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hY))
    have hxcl : PRE_TOPC.isClosed T x := hcl x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
    have hBucl := ih hBfam hBcl
    have hcompl : T.carrier \ (TARSKI.union B ∪ x) = (T.carrier \ TARSKI.union B) ∩ (T.carrier \ x) := by
      apply TARSKI.extensionality; intro p
      rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def3]
      exact ⟨fun ⟨hp, hnot⟩ => ⟨⟨hp, fun h => hnot (Or.inl h)⟩, ⟨hp, fun h => hnot (Or.inr h)⟩⟩,
        fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, fun h => h.elim h1 h2⟩⟩
    change T.carrier \ (TARSKI.union B ∪ x) ∈ T.topology
    rw [hcompl]
    exact hT.2.2 _ _ (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) hBucl hxcl

/-- `SPPOL_1:26` (`Th26`): `union { LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f }` is closed in `TOP-REAL 2`. -/
theorem th26 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    PRE_TOPC.isClosed TOPREAL1.TOP_REAL_2.{u}.toTopStruct
      (TARSKI.union (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
        (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f))) := by
  refine finite_union_closed (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural) (th23 hf.1) th25 (fun X hX => ?_)
  obtain ⟨i, _, ⟨hi, _, _⟩, rfl⟩ := mem_finSeqImage_iff.mp hX
  exact LSegSeq_isClosed hf hi

/-- Cluster registration (`SPPOL_1` after `Th26`): `L~f` is closed in `TOP-REAL 2`. -/
theorem L_tilde_isClosed {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    PRE_TOPC.isClosed TOPREAL1.TOP_REAL_2.{u}.toTopStruct
      (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) := by
  have heq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.union (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
        (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)) := by
    apply TARSKI.extensionality; intro x
    rw [TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural, TARSKI.def4]
    constructor
    · rintro ⟨i, hi, h1i, hi1, hx⟩
      have hi_le : i ≤ᵉ FINSEQ_1.len f :=
        XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
          (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
          (by rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]; exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1)
          hi1
      have hidom : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le⟩
      exact ⟨TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i, hx, mem_finSeqImage_iff.mpr ⟨i, hidom, ⟨hi, h1i, hi1⟩, rfl⟩⟩
    · rintro ⟨Y, hxY, hY⟩
      obtain ⟨i, _, ⟨hi, h1i, hi1⟩, rfl⟩ := mem_finSeqImage_iff.mp hY
      exact ⟨i, hi, h1i, hi1, hxY⟩
  rw [heq]; exact th26 hf

/-- `SPPOL_1:Lm4`: `union { LSeg(f, i) : 1 ≤ i ∧ i + 1 ≤ len f ∧ i ≠ k ∧ i ≠ k + 1 }` is closed in `TOP-REAL 2`. -/
theorem lm4 {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    PRE_TOPC.isClosed TOPREAL1.TOP_REAL_2.{u}.toTopStruct
      (TARSKI.union (finSeqImage f (fun g i => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
        (fun i => ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
          i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧ i ≠ k ∧ i ≠ k +ᶜ FUNCT_3.one))) := by
  refine finite_union_closed (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural) (lm2 hf.1) lm3 (fun X hX => ?_)
  obtain ⟨i, _, ⟨hi, _, _, _, _⟩, rfl⟩ := mem_finSeqImage_iff.mp hX
  exact LSegSeq_isClosed hf hi

/-- Cluster registration (`SPPOL_1` at end): there exists a compact non-empty horizontal subset of `TOP-REAL 2`. -/
theorem compact_nonempty_horizontal_exists :
    ∃ P, P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct P ∧
      P ≠ (∅ : TarskiSet.{u}) ∧ isHorizontal P := by
  let p := EUCLID.point2 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  refine ⟨TOPREAL1.LSeg2 p p, RLTOPSP1.LSeg_sub _ _ _, LSeg_isCompact EUCLID.two_isNatural hp hp, ?_, (th15 hp hp).mp rfl⟩
  intro h0
  exact not_mem_empty p (h0 ▸ RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp hp)


/-! ## Section 4: Alternating Special Sequences, Corners, and Generators (`Def4`–`Def5`, `Th27`–`Th38`, `Lm5`) -/

/-- `SPPOL_1:def 4` (`Def4`): `f is alternating` in `TOP-REAL 2`. -/
def isAlternating (f : TarskiSet.{u}) : Prop :=
  ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i →
    i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f →
    EUCLID.coord1 (PARTFUN1.apply_at f i) ≠ EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) ∧
    EUCLID.coord2 (PARTFUN1.apply_at f i) ≠ EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2))

private theorem add_two_eq_add_one_add_one {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i +ᶜ CARD_1.num2 = (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
  rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hi)) (realC one_isReal) (realC one_isReal)]

private theorem le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i ≤ᵉ i +ᶜ FUNCT_3.one := by
  rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]
  exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) hab hbc.1,
   fun heq => hbc.2 (XXREAL_0.th1 (realE hb) (realE hc) hbc.1 (heq ▸ hab))⟩

private theorem apply_at_mem_tr2 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hile : i ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  have hi_dom : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact hi_seg
  exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hi_dom, rfl⟩)

private theorem i1_le_len {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hle : i +ᶜ FUNCT_3.one ≤ᵉ i +ᶜ CARD_1.num2 := by
    rw [add_two_eq_add_one_add_one hi]; exact le_succ_nat hi1Nat
  exact XXREAL_0.th2 (realE (nat_isReal hi1Nat))
    (realE (nat_isReal (NAT_1.add_isNatural hi EUCLID.two_isNatural)))
    (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) hle hi2

private theorem i_le_len {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    i ≤ᵉ FINSEQ_1.len f :=
  XXREAL_0.th2 (realE (nat_isReal hi))
    (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
    (realE (nat_isReal (FINSEQ_1.len_isNatural hf)))
    (le_succ_nat hi) (i1_le_len hf hi hi2)

private theorem LSeg2_left {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    p ∈ TOPREAL1.LSeg2 p q :=
  RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp hq

private theorem LSeg2_right {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    q ∈ TOPREAL1.LSeg2 p q := by
  change q ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural p q
  rw [LSegN_symm EUCLID.two_isNatural hp hq]
  exact RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq hp

private theorem le_of_zero_le_sub {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : (∅ : TarskiSet.{u}) ≤ᵉ b -ᶜ a) : a ≤ᵉ b := by
  have h1 := (XREAL_1.th6 zero_isReal (XREAL_0.sub_isReal hb ha) ha).mp h
  rwa [zero_add_c ha, ← XCMPLX_1.th27 (realC hb) (realC ha)] at h1

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (h : i <ᵉ j) :
    i +ᶜ FUNCT_3.one ≤ᵉ j := by
  refine Classical.byContradiction fun hnot => ?_
  have hlt : j <ᵉ i +ᶜ FUNCT_3.one := by
    rcases XXREAL_0.le_connected (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE (nat_isReal hj)) with hle | hge
    · exact False.elim (hnot hle)
    · exact ⟨hge, fun heq => hnot (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hj)))⟩
  have hji : j ≤ᵉ i := (NAT_1.th13 hj hi).mp hlt
  exact h.2 (XXREAL_0.th1 (realE (nat_isReal hi)) (realE (nat_isReal hj)) h.1 hji)

/-- `SPPOL_1:27` (`Th27`): in a special alternating sequence, vertical step `i` is followed by horizontal step `i+1`. -/
theorem th27 {f i : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (h1 : EUCLID.coord1 (PARTFUN1.apply_at f i) = EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))) :
    EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) =
      EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have hsp2 := hsp (i +ᶜ FUNCT_3.one) hi1Nat h1i1 (add_two_eq_add_one_add_one hi ▸ hi2)
  rw [← add_two_eq_add_one_add_one hi] at hsp2
  rcases hsp2 with hc1 | hc2
  · exact False.elim ((halt i hi h1i hi2).1 (h1.trans hc1))
  · exact hc2

/-- `SPPOL_1:28` (`Th28`): in a special alternating sequence, horizontal step `i` is followed by vertical step `i+1`. -/
theorem th28 {f i : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (h2 : EUCLID.coord2 (PARTFUN1.apply_at f i) = EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))) :
    EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) =
      EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have hsp2 := hsp (i +ᶜ FUNCT_3.one) hi1Nat h1i1 (add_two_eq_add_one_add_one hi ▸ hi2)
  rw [← add_two_eq_add_one_add_one hi] at hsp2
  rcases hsp2 with hc1 | hc2
  · exact hc1
  · exact False.elim ((halt i hi h1i hi2).2 (h2.trans hc2))

/-- `SPPOL_1:29` (`Th29`): corner coordinate characterization (forward). -/
theorem th29 {f i p1 p2 p3 : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hp1 : p1 = PARTFUN1.apply_at f i)
    (hp2 : p2 = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
    (hp3 : p3 = PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) :
    (EUCLID.coord1 p1 = EUCLID.coord1 p2 ∧ EUCLID.coord1 p3 ≠ EUCLID.coord1 p2) ∨
    (EUCLID.coord2 p1 = EUCLID.coord2 p2 ∧ EUCLID.coord2 p3 ≠ EUCLID.coord2 p2) := by
  subst hp1 hp2 hp3
  rcases hsp i hi h1i (i1_le_len hf hi hi2) with hc1 | hc2
  · exact Or.inl ⟨hc1, fun h => (halt i hi h1i hi2).1 (hc1.trans h.symm)⟩
  · exact Or.inr ⟨hc2, fun h => (halt i hi h1i hi2).2 (hc2.trans h.symm)⟩

/-- `SPPOL_1:30` (`Th30`): corner coordinate characterization (backward). -/
theorem th30 {f i p1 p2 p3 : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hp1 : p1 = PARTFUN1.apply_at f i)
    (hp2 : p2 = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
    (hp3 : p3 = PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) :
    (EUCLID.coord1 p3 = EUCLID.coord1 p2 ∧ EUCLID.coord1 p1 ≠ EUCLID.coord1 p2) ∨
    (EUCLID.coord2 p3 = EUCLID.coord2 p2 ∧ EUCLID.coord2 p1 ≠ EUCLID.coord2 p2) := by
  subst hp1 hp2 hp3
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have hsp2 := hsp (i +ᶜ FUNCT_3.one) hi1Nat h1i1 (add_two_eq_add_one_add_one hi ▸ hi2)
  rw [← add_two_eq_add_one_add_one hi] at hsp2
  rcases hsp2 with hc1 | hc2
  · exact Or.inl ⟨hc1.symm, fun h => (halt i hi h1i hi2).1 (h.trans hc1)⟩
  · exact Or.inr ⟨hc2.symm, fun h => (halt i hi h1i hi2).2 (h.trans hc2)⟩

/-- `SPPOL_1:Lm5` (`Lm5`): diagonal segment between `f/.i` and `f/.(i+2)` contains an off-axis point. -/
theorem lm5 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    ∃ p, p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) ∧
      EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f i) ∧
      EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) ∧
      EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f i) ∧
      EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) := by
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi2Nat)) h1i
      (XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal hi2Nat)) (le_succ_nat hi)
        (add_two_eq_add_one_add_one hi ▸ le_succ_nat (NAT_1.add_isNatural hi one_isNat)))
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  have ⟨hc1, hc2⟩ := halt i hi h1i hi2
  exact th14 hp1 hp2 hc1 hc2

/-- `SPPOL_1:31` (`Th31`): `LSeg(f/.i, f/.(i+2))` is not contained in `LSeg(f, i) ∪ LSeg(f, i+1)`. -/
theorem th31 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    ¬ (TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)) := by
  intro hsub
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      h1i1 (add_two_eq_add_one_add_one hi ▸ le_succ_nat hi1Nat)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  have hp3 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  obtain ⟨p, _, hp_seg, hne1a, hne1b, hne2a, hne2b⟩ := lm5 hf hi halt h1i hi2
  have hp_un := (XBOOLE_0.def3 _ _ _).mp (hsub p hp_seg)
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2),
      TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 (add_two_eq_add_one_add_one hi ▸ hi2),
      ← add_two_eq_add_one_add_one hi] at hp_un
  rcases hsp i hi h1i (i1_le_len hf.1 hi hi2) with hc1 | hc2
  · have hc2' := th27 hi hsp halt h1i hi2 hc1
    rcases hp_un with hL1 | hL2
    · exact hne1a ((th16 hp1 hp2).mp hc1 p (PARTFUN1.apply_at f i) hL1 (LSeg2_left hp1 hp2))
    · exact hne2b ((th15 hp2 hp3).mp hc2' p (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) hL2 (LSeg2_right hp2 hp3))
  · have hc1' := th28 hi hsp halt h1i hi2 hc2
    rcases hp_un with hL1 | hL2
    · exact hne2a ((th15 hp1 hp2).mp hc2 p (PARTFUN1.apply_at f i) hL1 (LSeg2_left hp1 hp2))
    · exact hne1b ((th16 hp2 hp3).mp hc1' p (PARTFUN1.apply_at f (i +ᶜ CARD_1.num2)) hL2 (LSeg2_right hp2 hp3))

/-- `SPPOL_1:32` (`Th32`): if `LSeg(f, i)` is vertical, then `LSeg(f, i+1)` is horizontal. -/
theorem th32 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hv : isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)) :
    isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      h1i1 (add_two_eq_add_one_add_one hi ▸ le_succ_nat hi1Nat)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  have hp3 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)] at hv
  have hc1 := hv (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
    (LSeg2_left hp1 hp2) (LSeg2_right hp1 hp2)
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 (add_two_eq_add_one_add_one hi ▸ hi2),
      ← add_two_eq_add_one_add_one hi]
  exact (th15 hp2 hp3).mp (th27 hi hsp halt h1i hi2 hc1)

/-- `SPPOL_1:33` (`Th33`): if `LSeg(f, i)` is horizontal, then `LSeg(f, i+1)` is vertical. -/
theorem th33 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hh : isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)) :
    isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      h1i1 (add_two_eq_add_one_add_one hi ▸ le_succ_nat hi1Nat)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  have hp3 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)] at hh
  have hc2 := hh (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
    (LSeg2_left hp1 hp2) (LSeg2_right hp1 hp2)
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 (add_two_eq_add_one_add_one hi ▸ hi2),
      ← add_two_eq_add_one_add_one hi]
  exact (th16 hp2 hp3).mp (th28 hi hsp halt h1i hi2 hc2)

/-- `SPPOL_1:34` (`Th34`): in a special alternating sequence, consecutive segments alternate vertical/horizontal. -/
theorem th34 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    (isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) ∧
      isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one))) ∨
    (isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) ∧
      isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one))) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  rcases hsp i hi h1i (i1_le_len hf.1 hi hi2) with hc1 | hc2
  · have hv : isVertical (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) := by
      rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)]
      exact (th16 hp1 hp2).mp hc1
    exact Or.inl ⟨hv, th32 hf hi hsp halt h1i hi2 hv⟩
  · have hh : isHorizontal (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) := by
      rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)]
      exact (th15 hp1 hp2).mp hc2
    exact Or.inr ⟨hh, th33 hf hi hsp halt h1i hi2 hh⟩

private theorem tr2_ext {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p = EUCLID.coord1 q) (h2 : EUCLID.coord2 p = EUCLID.coord2 q) : p = q := by
  rw [EUCLID.th53 hp, EUCLID.th53 hq, h1, h2]

private theorem lseg2_point2 {a b r : TarskiSet.{u}}
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hr : XREAL_0.isReal r) :
    ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) a)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r b) =
    EUCLID.point2
      ((FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord1 a +ᶜ r *ᶜ EUCLID.coord1 b)
      ((FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord2 a +ᶜ r *ᶜ EUCLID.coord2 b) := by
  have h1mr := XREAL_0.sub_isReal one_isReal hr
  have ha1 := coord1_isReal ha; have ha2 := coord2_isReal ha
  have hb1 := coord1_isReal hb; have hb2 := coord2_isReal hb
  have hsa := EUCLID.th58 h1mr ha1 ha2
  rw [← EUCLID.th53 ha] at hsa
  have hsb := EUCLID.th58 hr hb1 hb2
  rw [← EUCLID.th53 hb] at hsb
  rw [hsa, hsb]
  exact EUCLID.th56 (XREAL_0.mul_isReal h1mr ha1) (XREAL_0.mul_isReal h1mr ha2)
    (XREAL_0.mul_isReal hr hb1) (XREAL_0.mul_isReal hr hb2)

private theorem lseg2_coord1 {a b r : TarskiSet.{u}}
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hr : XREAL_0.isReal r) :
    EUCLID.coord1 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) a)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r b)) =
    (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord1 a +ᶜ r *ᶜ EUCLID.coord1 b := by
  rw [lseg2_point2 ha hb hr]; exact (EUCLID.th52 _ _).1

private theorem lseg2_coord2 {a b r : TarskiSet.{u}}
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hr : XREAL_0.isReal r) :
    EUCLID.coord2 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) a)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r b)) =
    (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord2 a +ᶜ r *ᶜ EUCLID.coord2 b := by
  rw [lseg2_point2 ha hb hr]; exact (EUCLID.th52 _ _).2

private theorem lseg2_at_zero {a b : TarskiSet.{u}}
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ (∅ : TarskiSet.{u})) a)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (∅ : TarskiSet.{u}) b) = a := by
  rw [lseg2_point2 ha hb zero_isReal, sub_zero_c one_isReal,
      one_mul_c (coord1_isReal ha), zero_mul_c (coord1_isReal hb), add_zero_c (coord1_isReal ha),
      one_mul_c (coord2_isReal ha), zero_mul_c (coord2_isReal hb), add_zero_c (coord2_isReal ha),
      ← EUCLID.th53 ha]

private theorem lseg2_at_one {a b : TarskiSet.{u}}
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ FUNCT_3.one) a)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct FUNCT_3.one b) = b := by
  rw [lseg2_point2 ha hb one_isReal, XCMPLX_1.th14 (realC one_isReal),
      zero_mul_c (coord1_isReal ha), one_mul_c (coord1_isReal hb), zero_add_c (coord1_isReal hb),
      zero_mul_c (coord2_isReal ha), one_mul_c (coord2_isReal hb), zero_add_c (coord2_isReal hb),
      ← EUCLID.th53 hb]

private theorem convex_step_id {r x y : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    (FUNCT_3.one -ᶜ r) *ᶜ x +ᶜ r *ᶜ y = x +ᶜ r *ᶜ (y -ᶜ x) := by
  have hrx := XREAL_0.mul_isReal hr hx
  have hry := XREAL_0.mul_isReal hr hy
  rw [sub_mul_c one_isReal hr hx, one_mul_c hx, XCMPLX_1.th40 (realC hr) (realC hy) (realC hx),
      ← XCMPLX_1.th29 (realC hx) (realC hry) (realC hrx),
      XCMPLX_0.add_comm (realC hx) (realC hry),
      XCMPLX_1.th29 (realC hry) (realC hx) (realC hrx),
      XCMPLX_0.add_comm (realC (XREAL_0.sub_isReal hry hrx)) (realC hx)]

/-- Helper: a point `v` strictly between `a` and `b` cannot have `a` on the vertical line through `v`
    and `b` on the horizontal line through `v` (with `a ≠ v` and `b ≠ v`). -/
private theorem not_strict_between_axes {v a b : TarskiSet.{u}}
    (hv : v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hmem : v ∈ TOPREAL1.LSeg2 a b)
    (hne_a : v ≠ a) (hne_b : v ≠ b)
    (ha1 : EUCLID.coord1 a = EUCLID.coord1 v)
    (hb2 : EUCLID.coord2 b = EUCLID.coord2 v) : False := by
  obtain ⟨r, hr, _, _, hv_eq⟩ := (LSegN_mem EUCLID.two_isNatural ha hb).mp hmem
  have hr_ne0 : r ≠ (∅ : TarskiSet.{u}) := by
    intro hr0eq; subst hr0eq
    exact hne_a (hv_eq.trans (lseg2_at_zero ha hb))
  have hb1_ne : EUCLID.coord1 b ≠ EUCLID.coord1 v := fun hb1 =>
    hne_b (tr2_ext hv hb hb1.symm hb2.symm)
  have hc1 := congrArg EUCLID.coord1 hv_eq
  rw [lseg2_coord1 ha hb hr, ha1] at hc1
  have hv1R := coord1_isReal hv
  have hb1R := coord1_isReal hb
  have hdiff : r *ᶜ (EUCLID.coord1 b -ᶜ EUCLID.coord1 v) = (∅ : TarskiSet.{u}) := by
    have h2 : r *ᶜ (EUCLID.coord1 b -ᶜ EUCLID.coord1 v) +ᶜ EUCLID.coord1 v =
        (∅ : TarskiSet.{u}) +ᶜ EUCLID.coord1 v := by
      rw [zero_add_c hv1R,
          XCMPLX_0.add_comm (realC (XREAL_0.mul_isReal hr (XREAL_0.sub_isReal hb1R hv1R))) (realC hv1R),
          ← convex_step_id hr hv1R hb1R, ← hc1]
    exact XCMPLX_1.th2 (realC (XREAL_0.mul_isReal hr (XREAL_0.sub_isReal hb1R hv1R)))
      (realC zero_isReal) (realC hv1R) h2
  rcases XCMPLX_1.th6 (realC hr) (realC (XREAL_0.sub_isReal hb1R hv1R)) hdiff with hr0' | hbv0
  · exact hr_ne0 hr0'
  · exact hb1_ne (XCMPLX_1.th15 (realC hb1R) (realC hv1R) hbv0)

/-- Helper: if `v` is an endpoint of both `L1` (vertical) and `L2` (horizontal), and `a, b ∈ L1 ∪ L2`
    with `v ∈ LSeg(a, b)`, `v ≠ a`, `v ≠ b`, then contradiction. -/
private theorem corner_not_strict_between {v p1 p3 a b : TarskiSet.{u}}
    (hv : v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp3 : p3 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (ha : a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hb : b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hL1 : (isVertical (TOPREAL1.LSeg2 p1 v) ∧ isHorizontal (TOPREAL1.LSeg2 v p3)) ∨
           (isHorizontal (TOPREAL1.LSeg2 p1 v) ∧ isVertical (TOPREAL1.LSeg2 v p3)))
    (ha_in : a ∈ TOPREAL1.LSeg2 p1 v ∪ TOPREAL1.LSeg2 v p3)
    (hb_in : b ∈ TOPREAL1.LSeg2 p1 v ∪ TOPREAL1.LSeg2 v p3)
    (hv_mem : v ∈ TOPREAL1.LSeg2 a b)
    (hne_a : v ≠ a) (hne_b : v ≠ b) : False := by
  have ha_u := (XBOOLE_0.def3 _ _ _).mp ha_in
  have hb_u := (XBOOLE_0.def3 _ _ _).mp hb_in
  rcases ha_u with ha1 | ha2 <;> rcases hb_u with hb1 | hb2
  · have hsub : TOPREAL1.LSeg2 a b ⊆ TOPREAL1.LSeg2 v p1 := by
      have h := TOPREAL1.th6 EUCLID.two_isNatural hp1 hv ha hb ha1 hb1
      change TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural a b ⊆
        TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural v p1
      rw [LSegN_symm EUCLID.two_isNatural hv hp1]; exact h
    rcases th7 EUCLID.two_isNatural hv hp1 ha hb hsub hv_mem with h | h
    · exact hne_a h
    · exact hne_b h
  · rcases hL1 with ⟨hV, hH⟩ | ⟨hH, hV⟩
    · exact not_strict_between_axes hv ha hb hv_mem hne_a hne_b
        (hV a v ha1 (LSeg2_right hp1 hv)) (hH b v hb2 (LSeg2_left hv hp3))
    · exact not_strict_between_axes hv hb ha
        (by change v ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural b a; rw [LSegN_symm EUCLID.two_isNatural hb ha]; exact hv_mem)
        hne_b hne_a (hV b v hb2 (LSeg2_left hv hp3)) (hH a v ha1 (LSeg2_right hp1 hv))
  · rcases hL1 with ⟨hV, hH⟩ | ⟨hH, hV⟩
    · exact not_strict_between_axes hv hb ha
        (by change v ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural b a; rw [LSegN_symm EUCLID.two_isNatural hb ha]; exact hv_mem)
        hne_b hne_a (hV b v hb1 (LSeg2_right hp1 hv)) (hH a v ha2 (LSeg2_left hv hp3))
    · exact not_strict_between_axes hv ha hb hv_mem hne_a hne_b
        (hV a v ha2 (LSeg2_left hv hp3)) (hH b v hb1 (LSeg2_right hp1 hv))
  · have hsub : TOPREAL1.LSeg2 a b ⊆ TOPREAL1.LSeg2 v p3 :=
      TOPREAL1.th6 EUCLID.two_isNatural hv hp3 ha hb ha2 hb2
    rcases th7 EUCLID.two_isNatural hv hp3 ha hb hsub hv_mem with h | h
    · exact hne_a h
    · exact hne_b h

/-- `SPPOL_1:35` (`Th35`): a corner `f/.(i+1)` of a special alternating sequence cannot lie strictly inside
    a segment `LSeg(p, q) ⊆ LSeg(f, i) ∪ LSeg(f, i+1)`. -/
theorem th35 {f i p q : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hmem : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ TOPREAL1.LSeg2 p q)
    (hsub : TOPREAL1.LSeg2 p q ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)) :
    PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) = p ∨
    PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) = q := by
  refine Classical.byContradiction fun hne => ?_
  have hnep : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ≠ p := fun h => hne (Or.inl h)
  have hneq : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ≠ q := fun h => hne (Or.inr h)
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      h1i1 (add_two_eq_add_one_add_one hi ▸ le_succ_nat hi1Nat)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  have hp3 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  have h34 := th34 hf hi hsp halt h1i hi2
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2),
      TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 (add_two_eq_add_one_add_one hi ▸ hi2),
      ← add_two_eq_add_one_add_one hi] at h34 hsub
  exact corner_not_strict_between hp2 hp1 hp3 hp hq h34
    (hsub p (LSeg2_left hp hq)) (hsub q (LSeg2_right hp hq)) hmem hnep hneq

/-- `SPPOL_1:36` (`Th36`): `f/.(i+1)` is extremal in `LSeg(f, i) ∪ LSeg(f, i+1)`. -/
theorem th36 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f) :
    isExtremalIn CARD_1.num2 EUCLID.two_isNatural (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
      (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
       TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)) := by
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hp2 := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  refine ⟨?_, fun p q hp hq hmem hsub => th35 hf hi hsp halt h1i hi2 hp hq hmem hsub⟩
  rw [XBOOLE_0.def3]
  left
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)]
  exact LSeg2_right hp1 hp2

/-- Helper: for `v = (1 - r)*p + r*q` with `0 < r < 1` and `a = (1 - t)*v + t*p`, `b = (1 - t')*v + t'*q`
    with `0 < t`, `0 < t'`, we have `v ∈ LSeg(a, b)`. -/
private theorem strict_between_subseg {v p q r t t' : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) (hr1 : r <ᵉ FUNCT_3.one)
    (hv_eq : v = ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p)
      (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r q))
    (ht : XREAL_0.isReal t) (ht0 : (∅ : TarskiSet.{u}) <ᵉ t)
    (ht' : XREAL_0.isReal t') (ht'0 : (∅ : TarskiSet.{u}) <ᵉ t') :
    let TR2 := TOPREAL1.TOP_REAL_2.{u}
    let a := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ t) v) (RLVECT_1.smul TR2.toRLSStruct t p)
    let b := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ t') v) (RLVECT_1.smul TR2.toRLSStruct t' q)
    v ∈ TOPREAL1.LSeg2 a b := by
  intro TR2 a b
  have h1mr : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  have h1mr_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th50 hr one_isReal hr1
  have hv_car : v ∈ TR2.carrier := by
    rw [hv_eq]
    exact tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mr hp)
      (tr_smul_mem EUCLID.two_isNatural hr hq)
  have h1mt := XREAL_0.sub_isReal one_isReal ht
  have h1mt' := XREAL_0.sub_isReal one_isReal ht'
  have ha_car : a ∈ TR2.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mt hv_car)
      (tr_smul_mem EUCLID.two_isNatural ht hp)
  have hb_car : b ∈ TR2.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mt' hv_car)
      (tr_smul_mem EUCLID.two_isNatural ht' hq)
  let α := t *ᶜ r
  let β := t' *ᶜ (FUNCT_3.one -ᶜ r)
  have hαR := XREAL_0.mul_isReal ht hr
  have hβR := XREAL_0.mul_isReal ht' h1mr
  have hα_pos : (∅ : TarskiSet.{u}) <ᵉ α := XREAL_1.th129 ht hr ht0 hr0
  have hβ_pos : (∅ : TarskiSet.{u}) <ᵉ β := XREAL_1.th129 ht' h1mr ht'0 h1mr_pos
  have hαβR := XREAL_0.add_isReal hαR hβR
  have hαβ_pos : (∅ : TarskiSet.{u}) <ᵉ α +ᶜ β := XREAL_1.th34 hαR hβR hα_pos.1 hβ_pos
  have hαβ_ne : α +ᶜ β ≠ (∅ : TarskiSet.{u}) := fun h => hαβ_pos.2 h.symm
  let lam := α /ᶜ (α +ᶜ β)
  have hlamR := XREAL_0.div_isReal hαR hαβR
  have hlam_pos : (∅ : TarskiSet.{u}) <ᵉ lam := XREAL_1.th139 hαR hαβR hα_pos hαβ_pos
  have h1mlamR := XREAL_0.sub_isReal one_isReal hlamR
  have h1mlam_eq : FUNCT_3.one -ᶜ lam = β /ᶜ (α +ᶜ β) := by
    have h1 : (FUNCT_3.one -ᶜ lam) *ᶜ (α +ᶜ β) = β := by
      rw [sub_mul_c one_isReal hlamR hαβR, one_mul_c hαβR,
          XCMPLX_1.th87 (realC hαR) (realC hαβR) hαβ_ne,
          XCMPLX_0.add_comm (realC hαR) (realC hβR),
          ← XCMPLX_1.th26 (realC hβR) (realC hαR)]
    exact (XCMPLX_1.th89 (realC h1mlamR) (realC hαβR) hαβ_ne).trans (by rw [h1])
  have h1mlam_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ lam := by
    rw [h1mlam_eq]; exact XREAL_1.th139 hβR hαβR hβ_pos hαβ_pos
  have hlam_le1 : lam ≤ᵉ FUNCT_3.one := le_of_zero_le_sub hlamR one_isReal h1mlam_pos.1
  rw [LSegN_mem EUCLID.two_isNatural ha_car hb_car]
  refine ⟨lam, hlamR, hlam_pos.1, hlam_le1, ?_⟩
  have h_rhs_car : ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ lam) a)
      (RLVECT_1.smul TR2.toRLSStruct lam b) ∈ TR2.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mlamR ha_car)
      (tr_smul_mem EUCLID.two_isNatural hlamR hb_car)
  have h_scalar : ∀ (vp vq : TarskiSet.{u}), XREAL_0.isReal vp → XREAL_0.isReal vq →
      let vv := (FUNCT_3.one -ᶜ r) *ᶜ vp +ᶜ r *ᶜ vq
      let va := (FUNCT_3.one -ᶜ t) *ᶜ vv +ᶜ t *ᶜ vp
      let vb := (FUNCT_3.one -ᶜ t') *ᶜ vv +ᶜ t' *ᶜ vq
      vv = (FUNCT_3.one -ᶜ lam) *ᶜ va +ᶜ lam *ᶜ vb := by
    intro vp vq hvp hvq vv va vb
    have hvvR := XREAL_0.add_isReal (XREAL_0.mul_isReal h1mr hvp) (XREAL_0.mul_isReal hr hvq)
    have hdR := XREAL_0.sub_isReal hvp hvq
    have hvp_vv : vp -ᶜ vv = r *ᶜ (vp -ᶜ vq) := by
      have hsub1 : vp -ᶜ vv = (vp -ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vp) -ᶜ r *ᶜ vq :=
        XCMPLX_1.th36 (realC hvp) (realC (XREAL_0.mul_isReal h1mr hvp)) (realC (XREAL_0.mul_isReal hr hvq))
      rw [hsub1, sub_mul_c one_isReal hr hvp, one_mul_c hvp,
          XCMPLX_1.th37 (realC hvp) (realC hvp) (realC (XREAL_0.mul_isReal hr hvp)),
          XCMPLX_1.th14 (realC hvp), zero_add_c (XREAL_0.mul_isReal hr hvp),
          ← XCMPLX_1.th40 (realC hr) (realC hvp) (realC hvq)]
    have hva_eq : va = vv +ᶜ α *ᶜ (vp -ᶜ vq) := by
      dsimp only [va]
      rw [convex_step_id ht hvvR hvp, hvp_vv, ← XCMPLX_1.th4 (realC ht) (realC hr) (realC hdR)]
    have hvb_eq : vb = vv -ᶜ β *ᶜ (vp -ᶜ vq) := by
      have hvv_vq : vv -ᶜ vq = (FUNCT_3.one -ᶜ r) *ᶜ (vp -ᶜ vq) := by
        dsimp only [vv]
        rw [XCMPLX_0.add_comm (realC (XREAL_0.mul_isReal h1mr hvp)) (realC (XREAL_0.mul_isReal hr hvq)),
            XCMPLX_1.th29 (realC (XREAL_0.mul_isReal hr hvq)) (realC (XREAL_0.mul_isReal h1mr hvp)) (realC hvq),
            XCMPLX_0.add_comm (realC (XREAL_0.sub_isReal (XREAL_0.mul_isReal hr hvq) hvq)) (realC (XREAL_0.mul_isReal h1mr hvp))]
        -- (1-r)*vp + (r*vq - vq) = (1-r)*vp - (1-r)*vq = (1-r)*(vp - vq)
        have h1 : (FUNCT_3.one -ᶜ r) *ᶜ vp +ᶜ (r *ᶜ vq -ᶜ vq) = (FUNCT_3.one -ᶜ r) *ᶜ vp -ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vq := by
          have hrvq : r *ᶜ vq +ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vq = vq := by
            rw [← add_mul_c hr h1mr hvq, XCMPLX_0.add_comm (realC hr) (realC h1mr),
                ← XCMPLX_1.th27 (realC one_isReal) (realC hr), one_mul_c hvq]
          have h2 : (FUNCT_3.one -ᶜ r) *ᶜ vp +ᶜ (r *ᶜ vq -ᶜ vq) +ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vq =
              ((FUNCT_3.one -ᶜ r) *ᶜ vp -ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vq) +ᶜ (FUNCT_3.one -ᶜ r) *ᶜ vq := by
            rw [← XCMPLX_1.th27 (realC (XREAL_0.mul_isReal h1mr hvp)) (realC (XREAL_0.mul_isReal h1mr hvq)),
                ← XCMPLX_1.th1 (realC (XREAL_0.mul_isReal h1mr hvp))
                  (realC (XREAL_0.sub_isReal (XREAL_0.mul_isReal hr hvq) hvq)) (realC (XREAL_0.mul_isReal h1mr hvq)),
                ← XCMPLX_1.th29 (realC (XREAL_0.mul_isReal hr hvq)) (realC (XREAL_0.mul_isReal h1mr hvq)) (realC hvq),
                hrvq, XCMPLX_1.th14 (realC hvq), add_zero_c (XREAL_0.mul_isReal h1mr hvp)]
          exact XCMPLX_1.th2 (realC (XREAL_0.add_isReal (XREAL_0.mul_isReal h1mr hvp) (XREAL_0.sub_isReal (XREAL_0.mul_isReal hr hvq) hvq)))
            (realC (XREAL_0.sub_isReal (XREAL_0.mul_isReal h1mr hvp) (XREAL_0.mul_isReal h1mr hvq)))
            (realC (XREAL_0.mul_isReal h1mr hvq)) h2
        rw [h1, ← XCMPLX_1.th40 (realC h1mr) (realC hvp) (realC hvq)]
      have hvb_sum : vb +ᶜ β *ᶜ (vp -ᶜ vq) = vv := by
        dsimp only [vb, β]
        rw [← XCMPLX_1.th4 (realC ht') (realC h1mr) (realC hdR), ← hvv_vq,
            ← XCMPLX_1.th1 (realC (XREAL_0.mul_isReal h1mt' hvvR)) (realC (XREAL_0.mul_isReal ht' hvq))
              (realC (XREAL_0.mul_isReal ht' (XREAL_0.sub_isReal hvvR hvq))),
            ← XCMPLX_1.th8 (realC ht') (realC hvq) (realC (XREAL_0.sub_isReal hvvR hvq)),
            XCMPLX_0.add_comm (realC hvq) (realC (XREAL_0.sub_isReal hvvR hvq)),
            ← XCMPLX_1.th27 (realC hvvR) (realC hvq),
            ← add_mul_c h1mt' ht' hvvR, ← XCMPLX_1.th27 (realC one_isReal) (realC ht'), one_mul_c hvvR]
      rw [← hvb_sum, ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal (XREAL_0.mul_isReal h1mt' hvvR) (XREAL_0.mul_isReal ht' hvq)))
        (realC (XREAL_0.mul_isReal hβR hdR))]
    have hcancel : (FUNCT_3.one -ᶜ lam) *ᶜ α = lam *ᶜ β := by
      rw [h1mlam_eq,
          XCMPLX_0.mul_comm (realC (XREAL_0.div_isReal hβR hαβR)) (realC hαR),
          XCMPLX_1.th74 (realC hαR) (realC hβR) (realC hαβR),
          XCMPLX_0.mul_comm (realC hlamR) (realC hβR),
          XCMPLX_1.th74 (realC hβR) (realC hαR) (realC hαβR),
          XCMPLX_0.mul_comm (realC hαR) (realC hβR)]
    rw [hva_eq, hvb_eq,
        XCMPLX_1.th8 (realC h1mlamR) (realC hvvR) (realC (XREAL_0.mul_isReal hαR hdR)),
        XCMPLX_1.th40 (realC hlamR) (realC hvvR) (realC (XREAL_0.mul_isReal hβR hdR)),
        XCMPLX_1.th4 (realC h1mlamR) (realC hαR) (realC hdR),
        XCMPLX_1.th4 (realC hlamR) (realC hβR) (realC hdR),
        hcancel]
    have hX := XREAL_0.mul_isReal (XREAL_0.mul_isReal hlamR hβR) hdR
    have hA := XREAL_0.mul_isReal h1mlamR hvvR
    have hB := XREAL_0.mul_isReal hlamR hvvR
    have hsum : (FUNCT_3.one -ᶜ lam) *ᶜ vv +ᶜ lam *ᶜ vv = vv := by
      rw [← add_mul_c h1mlamR hlamR hvvR, ← XCMPLX_1.th27 (realC one_isReal) (realC hlamR), one_mul_c hvvR]
    have hrearr : ((FUNCT_3.one -ᶜ lam) *ᶜ vv +ᶜ (lam *ᶜ β) *ᶜ (vp -ᶜ vq)) +ᶜ
        (lam *ᶜ vv -ᶜ (lam *ᶜ β) *ᶜ (vp -ᶜ vq)) =
        ((FUNCT_3.one -ᶜ lam) *ᶜ vv +ᶜ lam *ᶜ vv) := by
      rw [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal hA hX)) (realC (XREAL_0.sub_isReal hB hX)),
          ← XCMPLX_1.th29 (realC hB) (realC (XREAL_0.add_isReal hA hX)) (realC hX),
          XCMPLX_0.add_comm (realC hB) (realC (XREAL_0.add_isReal hA hX)),
          ← XCMPLX_1.th1 (realC hA) (realC hX) (realC hB),
          XCMPLX_0.add_comm (realC hX) (realC hB),
          XCMPLX_1.th1 (realC hA) (realC hB) (realC hX),
          ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hA hB)) (realC hX)]
    rw [hrearr, hsum]
  refine tr2_ext hv_car h_rhs_car ?_ ?_
  · rw [lseg2_coord1 ha_car hb_car hlamR, lseg2_coord1 hv_car hp ht, lseg2_coord1 hv_car hq ht']
    have hv1 : EUCLID.coord1 v = (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord1 p +ᶜ r *ᶜ EUCLID.coord1 q := by
      rw [hv_eq, lseg2_coord1 hp hq hr]
    rw [hv1]
    exact h_scalar (EUCLID.coord1 p) (EUCLID.coord1 q) (coord1_isReal hp) (coord1_isReal hq)
  · rw [lseg2_coord2 ha_car hb_car hlamR, lseg2_coord2 hv_car hp ht, lseg2_coord2 hv_car hq ht']
    have hv2 : EUCLID.coord2 v = (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord2 p +ᶜ r *ᶜ EUCLID.coord2 q := by
      rw [hv_eq, lseg2_coord2 hp hq hr]
    rw [hv2]
    exact h_scalar (EUCLID.coord2 p) (EUCLID.coord2 q) (coord2_isReal hp) (coord2_isReal hq)

/-- Helper: for `v ≠ w` in `TOP-REAL 2` and `s > 0`, there exists `t ∈ (0, 1]` such that
    `x = (1 - t)*v + t*w` satisfies `x ≠ v`, `x ∈ LSeg(v, w)`, and `x ∈ Ball(v, s)` in `Euclid 2`. -/
private theorem point_toward_in_ball {v w s : TarskiSet.{u}}
    (hv : v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hw : w ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hne : v ≠ w) (hs : XREAL_0.isReal s) (hs0 : (∅ : TarskiSet.{u}) <ᵉ s) :
    ∃ t, XREAL_0.isReal t ∧ (∅ : TarskiSet.{u}) <ᵉ t ∧ t ≤ᵉ FUNCT_3.one ∧
      let TR2 := TOPREAL1.TOP_REAL_2.{u}
      let x := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ t) v) (RLVECT_1.smul TR2.toRLSStruct t w)
      x ∈ TR2.carrier ∧ x ≠ v ∧ x ∈ TOPREAL1.LSeg2 v w ∧
      x ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) v s := by
  let TR2 := TOPREAL1.TOP_REAL_2.{u}
  have hvR : v ∈ EUCLID.REALn CARD_1.num2 := EUCLID.th22 EUCLID.two_isNatural ▸ hv
  have hwR : w ∈ EUCLID.REALn CARD_1.num2 := EUCLID.th22 EUCLID.two_isNatural ▸ hw
  have hdiffR : VALUED_1.fsub w v ∈ EUCLID.REALn CARD_1.num2 :=
    EUCLID.fsub_mem_REALn EUCLID.two_isNatural hwR hvR
  have hd_pos : (∅ : TarskiSet.{u}) <ᵉ EUCLID.norm (VALUED_1.fsub w v) :=
    EUCLID.th17 EUCLID.two_isNatural hwR hvR hne.symm
  have hdR := EUCLID.norm_isReal (VALUED_1.fsub w v)
  have h2R : XREAL_0.isReal CARD_1.num2 := nat_isReal EUCLID.two_isNatural
  have h2_pos : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
    rw [← one_add_one]; exact XREAL_1.th34 one_isReal one_isReal zero_lt_one.1 zero_lt_one
  have h2dR := XREAL_0.mul_isReal h2R hdR
  have h2d_pos : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 *ᶜ EUCLID.norm (VALUED_1.fsub w v) :=
    XREAL_1.th129 h2R hdR h2_pos hd_pos
  let q_ratio := s /ᶜ (CARD_1.num2 *ᶜ EUCLID.norm (VALUED_1.fsub w v))
  have hqR := XREAL_0.div_isReal hs h2dR
  have hq_pos : (∅ : TarskiSet.{u}) <ᵉ q_ratio := XREAL_1.th139 hs h2dR hs0 h2d_pos
  -- Pick t ∈ (0, 1] with t ≤ q_ratio
  have ht_exists : ∃ t, XREAL_0.isReal t ∧ (∅ : TarskiSet.{u}) <ᵉ t ∧ t ≤ᵉ FUNCT_3.one ∧ t ≤ᵉ q_ratio := by
    rcases XXREAL_0.le_connected (realE one_isReal) (realE hqR) with h1q | hq1
    · exact ⟨FUNCT_3.one, one_isReal, zero_lt_one, XXREAL_0.le_refl (realE one_isReal), h1q⟩
    · exact ⟨q_ratio, hqR, hq_pos, hq1, XXREAL_0.le_refl (realE hqR)⟩
  obtain ⟨t, htR, ht_pos, ht_le1, ht_leq⟩ := ht_exists
  have h1mt := XREAL_0.sub_isReal one_isReal htR
  let x := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ t) v) (RLVECT_1.smul TR2.toRLSStruct t w)
  have hx_car : x ∈ TR2.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mt hv)
      (tr_smul_mem EUCLID.two_isNatural htR hw)
  have hxR : x ∈ EUCLID.REALn CARD_1.num2 := EUCLID.th22 EUCLID.two_isNatural ▸ hx_car
  -- Show x - v = t * (w - v) in REAL 2 using EUCLID.th69, EUCLID.th65, EUCLID.th62, EUCLID.th58
  have hxv : VALUED_1.fsub x v = VALUED_1.smul t (VALUED_1.fsub w v) := by
    have hL : VALUED_1.fsub x v = ALGSTR_0.sub TR2.toAddLoopStr x v :=
      (EUCLID.th69 EUCLID.two_isNatural hx_car hv).symm
    have hR : VALUED_1.smul t (VALUED_1.fsub w v) =
        RLVECT_1.smul TR2.toRLSStruct t (ALGSTR_0.sub TR2.toAddLoopStr w v) := by
      rw [EUCLID.th69 EUCLID.two_isNatural hw hv,
          EUCLID.th65 EUCLID.two_isNatural htR (EUCLID.th22 EUCLID.two_isNatural ▸ hdiffR)]
    rw [hL, hR, EUCLID.th53 hx_car, EUCLID.th53 hv, EUCLID.th53 hw,
        EUCLID.th62 (coord1_isReal hx_car) (coord2_isReal hx_car) (coord1_isReal hv) (coord2_isReal hv),
        EUCLID.th62 (coord1_isReal hw) (coord2_isReal hw) (coord1_isReal hv) (coord2_isReal hv),
        EUCLID.th58 htR (XREAL_0.sub_isReal (coord1_isReal hw) (coord1_isReal hv))
          (XREAL_0.sub_isReal (coord2_isReal hw) (coord2_isReal hv))]
    have hsc : ∀ (av aw : TarskiSet.{u}), XREAL_0.isReal av → XREAL_0.isReal aw →
        ((FUNCT_3.one -ᶜ t) *ᶜ av +ᶜ t *ᶜ aw) -ᶜ av = t *ᶜ (aw -ᶜ av) := by
      intro av aw hav haw
      rw [convex_step_id htR hav haw,
          XCMPLX_0.add_comm (realC hav) (realC (XREAL_0.mul_isReal htR (XREAL_0.sub_isReal haw hav))),
          ← XCMPLX_1.th26 (realC (XREAL_0.mul_isReal htR (XREAL_0.sub_isReal haw hav))) (realC hav)]
    rw [lseg2_coord1 hv hw htR, lseg2_coord2 hv hw htR,
        hsc (EUCLID.coord1 v) (EUCLID.coord1 w) (coord1_isReal hv) (coord1_isReal hw),
        hsc (EUCLID.coord2 v) (EUCLID.coord2 w) (coord2_isReal hv) (coord2_isReal hw)]
  have hnorm_xv : EUCLID.norm (VALUED_1.fsub x v) = t *ᶜ EUCLID.norm (VALUED_1.fsub w v) := by
    rw [hxv, EUCLID.th11 htR ((FINSEQ_2.mem_tuplesOn_iff CARD_1.num2 NUMBERS.REAL _).mp hdiffR).1, COMPLEX1.th43 htR ht_pos.1]
  have hx_ne : x ≠ v := by
    intro hxeq
    have h0 : EUCLID.norm (VALUED_1.fsub x v) = (∅ : TarskiSet.{u}) :=
      (EUCLID.th16 EUCLID.two_isNatural hxR hvR).mpr hxeq
    rw [hnorm_xv] at h0
    rcases XCMPLX_1.th6 (realC htR) (realC hdR) h0 with ht0' | hd0'
    · exact ht_pos.2 ht0'.symm
    · exact hd_pos.2 hd0'.symm
  have hx_seg : x ∈ TOPREAL1.LSeg2 v w :=
    (LSegN_mem EUCLID.two_isNatural hv hw).mpr ⟨t, htR, ht_pos.1, ht_le1, rfl⟩
  have hx_ball : x ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) v s := by
    have hvE : v ∈ (EUCLID.Euclid CARD_1.num2).carrier := by change v ∈ EUCLID.REALn CARD_1.num2; exact hvR
    have hxE : x ∈ (EUCLID.Euclid CARD_1.num2).carrier := by change x ∈ EUCLID.REALn CARD_1.num2; exact hxR
    refine (METRIC_1.th11 (mem_elem hvE) (mem_elem hxE)).mpr ⟨EUCLID.Euclid_nonempty EUCLID.two_isNatural, ?_⟩
    have hsym : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) v x = METRIC_1.dist (EUCLID.Euclid CARD_1.num2) x v := by
      rw [th5 hvR hxR rfl rfl, th5 hxR hvR rfl rfl, EUCLID.th18 EUCLID.two_isNatural hvR hxR]
    rw [hsym, th5 hxR hvR rfl rfl, hnorm_xv]
    have hle_half : t *ᶜ EUCLID.norm (VALUED_1.fsub w v) ≤ᵉ s /ᶜ CARD_1.num2 := by
      have h1 : t *ᶜ EUCLID.norm (VALUED_1.fsub w v) ≤ᵉ q_ratio *ᶜ EUCLID.norm (VALUED_1.fsub w v) :=
        XREAL_1.th64 htR hqR hdR ht_leq hd_pos.1
      have h2 : q_ratio *ᶜ EUCLID.norm (VALUED_1.fsub w v) = s /ᶜ CARD_1.num2 := by
        have hd_ne : EUCLID.norm (VALUED_1.fsub w v) ≠ (∅ : TarskiSet.{u}) := fun h => hd_pos.2 h.symm
        dsimp only [q_ratio]
        rw [XCMPLX_0.mul_comm (realC hqR) (realC hdR),
            XCMPLX_1.th74 (realC hdR) (realC hs) (realC h2dR),
            XCMPLX_0.mul_comm (realC hdR) (realC hs),
            ← XCMPLX_1.th91 (realC hs) (realC h2R) (realC hdR) hd_ne]
      exact h2 ▸ h1
    have hhalf_lt : s /ᶜ CARD_1.num2 <ᵉ s := by
      have h1 : s /ᶜ CARD_1.num2 +ᶜ s /ᶜ CARD_1.num2 = s := by
        have h2_ne : (CARD_1.num2 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => h2_pos.2 h.symm
        rw [XCMPLX_1.th62 (realC hs) (realC hs) (realC h2R)]
        have hss : s +ᶜ s = s *ᶜ CARD_1.num2 := by
          rw [← one_add_one, XCMPLX_1.th8 (realC hs) (realC one_isReal) (realC one_isReal),
              XCMPLX_0.mul_comm (realC hs) (realC one_isReal), one_mul_c hs]
        rw [hss, ← XCMPLX_1.th89 (realC hs) (realC h2R) h2_ne]
      have hs2_pos : (∅ : TarskiSet.{u}) <ᵉ s /ᶜ CARD_1.num2 := XREAL_1.th139 hs h2R hs0 h2_pos
      have hlt := XREAL_1.th29 (XREAL_0.div_isReal hs h2R) (XREAL_0.div_isReal hs h2R) hs2_pos
      rwa [h1] at hlt
    exact lt_of_le_of_lt (XREAL_0.mul_isReal htR hdR) (XREAL_0.div_isReal hs h2R) hs hle_half hhalf_lt
  exact ⟨t, htR, ht_pos, ht_le1, hx_car, hx_ne, hx_seg, hx_ball⟩

/-- `SPPOL_1:37` (`Th37`): open-ball escape from an L-shaped corner `LSeg(f, i) ∪ LSeg(f, i+1)`. -/
theorem th37 {f i p q u s : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hsp : TOPREAL1.isSpecial f) (halt : isAlternating f)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi2 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
    (hmem : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ TOPREAL1.LSeg2 p q)
    (hneq : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ≠ q)
    (hp_not : p ∉ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one))
    (hs : XREAL_0.isReal s) (hs0 : (∅ : TarskiSet.{u}) <ᵉ s) :
    ∃ p3, p3 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      p3 ∉ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one) ∧
      p3 ∈ TOPREAL1.LSeg2 p q ∧
      p3 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u s := by
  subst hu
  let v := PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hi2Nat := NAT_1.add_isNatural hi EUCLID.two_isNatural
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (le_succ_nat hi)
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ CARD_1.num2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      h1i1 (add_two_eq_add_one_add_one hi ▸ le_succ_nat hi1Nat)
  have hp1 := apply_at_mem_tr2 hf hi h1i (i_le_len hf.1 hi hi2)
  have hv_car := apply_at_mem_tr2 hf hi1Nat h1i1 (i1_le_len hf.1 hi hi2)
  have hp3 := apply_at_mem_tr2 hf hi2Nat h1i2 hi2
  have hv_in : v ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one) := by
    rw [XBOOLE_0.def3]; left
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2)]
    exact LSeg2_right hp1 hv_car
  have hnep : v ≠ p := fun h => hp_not (h ▸ hv_in)
  obtain ⟨r, hr, hr0, hr1, hv_eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hmem
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r :=
    ⟨hr0, fun heq => hnep (hv_eq.trans (by rw [← heq]; exact lseg2_at_zero hp hq))⟩
  have hr_lt1 : r <ᵉ FUNCT_3.one :=
    ⟨hr1, fun heq => hneq (hv_eq.trans (by rw [heq]; exact lseg2_at_one hp hq))⟩
  obtain ⟨tp, htpR, htp0, _, ha_car, ha_ne, ha_seg, ha_ball⟩ := point_toward_in_ball hv_car hp hnep hs hs0
  obtain ⟨tq, htqR, htq0, _, hb_car, hb_ne, hb_seg, hb_ball⟩ := point_toward_in_ball hv_car hq hneq hs hs0
  let TR2 := TOPREAL1.TOP_REAL_2.{u}
  let a := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ tp) v) (RLVECT_1.smul TR2.toRLSStruct tp p)
  let b := ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ tq) v) (RLVECT_1.smul TR2.toRLSStruct tq q)
  by_cases ha_in : a ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)
  · by_cases hb_in : b ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∪
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one)
    · exfalso
      have hv_ab : v ∈ TOPREAL1.LSeg2 a b :=
        strict_between_subseg hp hq hr hr_pos hr_lt1 hv_eq htpR htp0 htqR htq0
      have h34 := th34 hf hi hsp halt h1i hi2
      rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (i1_le_len hf.1 hi hi2),
          TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 (add_two_eq_add_one_add_one hi ▸ hi2),
          ← add_two_eq_add_one_add_one hi] at h34 ha_in hb_in
      exact corner_not_strict_between hv_car hp1 hp3 ha_car hb_car h34 ha_in hb_in hv_ab ha_ne.symm hb_ne.symm
    · exact ⟨b, hb_car, hb_in,
        TOPREAL1.th6 EUCLID.two_isNatural hp hq hv_car hq hmem (LSeg2_right hp hq) b hb_seg, hb_ball⟩
  · exact ⟨a, ha_car, ha_in,
      TOPREAL1.th6 EUCLID.two_isNatural hp hq hv_car hp hmem (LSeg2_left hp hq) a ha_seg, ha_ball⟩

/-- `SPPOL_1:def 5` (`Def5`): `f1, f2 are_generators_of P`. -/
def areGeneratorsOf (f1 f2 P : TarskiSet.{u}) : Prop :=
  isAlternating f1 ∧ TOPREAL1.isBeingSSeq f1 ∧
  isAlternating f2 ∧ TOPREAL1.isBeingSSeq f2 ∧
  PARTFUN1.apply_at f1 FUNCT_3.one = PARTFUN1.apply_at f2 FUNCT_3.one ∧
  PARTFUN1.apply_at f1 (FINSEQ_1.len f1) = PARTFUN1.apply_at f2 (FINSEQ_1.len f2) ∧
  isAlternating (FINSEQ_1.tripleSeq (PARTFUN1.apply_at f1 CARD_1.num2)
    (PARTFUN1.apply_at f1 FUNCT_3.one) (PARTFUN1.apply_at f2 CARD_1.num2)) ∧
  isAlternating (FINSEQ_1.tripleSeq (PARTFUN1.apply_at f1 (FINSEQ_1.len f1 -ᶜ FUNCT_3.one))
    (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) (PARTFUN1.apply_at f2 (FINSEQ_1.len f2 -ᶜ FUNCT_3.one))) ∧
  PARTFUN1.apply_at f1 FUNCT_3.one ≠ PARTFUN1.apply_at f1 (FINSEQ_1.len f1) ∧
  TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∩
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 =
    TARSKI.upair (PARTFUN1.apply_at f1 FUNCT_3.one) (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) ∧
  P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∪
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2

/-- Helper: if `p0 ∈ LSeg(p, q)` and `x ∈ LSeg(p, p0)` with `x ≠ p0`, then `p0 ∈ LSeg(x, q)`. -/
private theorem between_shift_left {p q p0 x : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp0_car : p0 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp0_pq : p0 ∈ TOPREAL1.LSeg2 p q)
    (hx_pp0 : x ∈ TOPREAL1.LSeg2 p p0)
    (hx_ne : x ≠ p0) :
    p0 ∈ TOPREAL1.LSeg2 x q := by
  let TR2 := TOPREAL1.TOP_REAL_2.{u}
  have hx_car : x ∈ TR2.carrier := RLTOPSP1.LSeg_sub _ _ _ x hx_pp0
  obtain ⟨r, hr, hr0, hr1, hp0_eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hq).mp hp0_pq
  obtain ⟨s, hs, hs0, hs1, hx_eq⟩ := (LSegN_mem EUCLID.two_isNatural hp hp0_car).mp hx_pp0
  have hs_lt1 : s <ᵉ FUNCT_3.one :=
    ⟨hs1, fun heq => hx_ne (hx_eq.trans (by rw [heq]; exact lseg2_at_one hp hp0_car))⟩
  have hsrR := XREAL_0.mul_isReal hs hr
  have hsr_le_r : s *ᶜ r ≤ᵉ r := by
    have h := XREAL_1.th64 hs one_isReal hr hs1 hr0
    rwa [one_mul_c hr] at h
  have hsr_lt1 : s *ᶜ r <ᵉ FUNCT_3.one := by
    by_cases hr0eq : r = (∅ : TarskiSet.{u})
    · rw [hr0eq, XCMPLX_0.mul_comm (realC hs) (realC zero_isReal), zero_mul_c hs]; exact zero_lt_one
    · have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r := ⟨hr0, Ne.symm hr0eq⟩
      have h1 : s *ᶜ r <ᵉ FUNCT_3.one *ᶜ r := XREAL_1.th68 hs one_isReal hr hr_pos hs_lt1
      rw [one_mul_c hr] at h1
      exact lt_of_lt_of_le hsrR hr one_isReal h1 hr1
  have hdenR := XREAL_0.sub_isReal one_isReal hsrR
  have hden_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ s *ᶜ r := XREAL_1.th50 hsrR one_isReal hsr_lt1
  have hden_ne : FUNCT_3.one -ᶜ s *ᶜ r ≠ (∅ : TarskiSet.{u}) := fun h0 => hden_pos.2 h0.symm
  have hnumR := XREAL_0.sub_isReal hr hsrR
  have hnum_nn : (∅ : TarskiSet.{u}) ≤ᵉ r -ᶜ s *ᶜ r := XREAL_1.th48 hsrR hr hsr_le_r
  let t := (r -ᶜ s *ᶜ r) /ᶜ (FUNCT_3.one -ᶜ s *ᶜ r)
  have htR := XREAL_0.div_isReal hnumR hdenR
  have ht0 : (∅ : TarskiSet.{u}) ≤ᵉ t := XREAL_1.th136 hnumR hdenR hnum_nn hden_pos.1
  have hnum_le_den : r -ᶜ s *ᶜ r ≤ᵉ FUNCT_3.one -ᶜ s *ᶜ r :=
    (XREAL_1.th9 hr one_isReal hsrR).mp hr1
  have ht1 : t ≤ᵉ FUNCT_3.one := by
    have h := XREAL_1.th72 hdenR hnumR hdenR hden_pos.1 hnum_le_den
    rwa [XCMPLX_1.th60 (realC hdenR) hden_ne] at h
  rw [LSegN_mem EUCLID.two_isNatural hx_car hq]
  refine ⟨t, htR, ht0, ht1, ?_⟩
  have h1mt := XREAL_0.sub_isReal one_isReal htR
  have h1ms := XREAL_0.sub_isReal one_isReal hs
  have h1mr := XREAL_0.sub_isReal one_isReal hr
  have hrhs_car : ALGSTR_0.add TR2.toAddMagma (RLVECT_1.smul TR2.toRLSStruct (FUNCT_3.one -ᶜ t) x)
      (RLVECT_1.smul TR2.toRLSStruct t q) ∈ TR2.carrier :=
    tr_add_mem EUCLID.two_isNatural (tr_smul_mem EUCLID.two_isNatural h1mt hx_car)
      (tr_smul_mem EUCLID.two_isNatural htR hq)
  have h1mt_eq : FUNCT_3.one -ᶜ t = (FUNCT_3.one -ᶜ r) /ᶜ (FUNCT_3.one -ᶜ s *ᶜ r) := by
    have h1 : (FUNCT_3.one -ᶜ t) *ᶜ (FUNCT_3.one -ᶜ s *ᶜ r) = FUNCT_3.one -ᶜ r := by
      rw [sub_mul_c one_isReal htR hdenR, one_mul_c hdenR,
          XCMPLX_1.th87 (realC hnumR) (realC hdenR) hden_ne,
          XCMPLX_1.th37 (realC hdenR) (realC hr) (realC hsrR),
          XCMPLX_1.th21 (realC one_isReal) (realC hsrR) (realC hr),
          ← XCMPLX_1.th27 (realC h1mr) (realC hsrR)]
    exact (XCMPLX_1.th89 (realC h1mt) (realC hdenR) hden_ne).trans (by rw [h1])
  have hscalar : ∀ (vp vq : TarskiSet.{u}), XREAL_0.isReal vp → XREAL_0.isReal vq →
      let v0 := (FUNCT_3.one -ᶜ r) *ᶜ vp +ᶜ r *ᶜ vq
      let vx := (FUNCT_3.one -ᶜ s) *ᶜ vp +ᶜ s *ᶜ v0
      v0 = (FUNCT_3.one -ᶜ t) *ᶜ vx +ᶜ t *ᶜ vq := by
    intro vp vq hvp hvq v0 vx
    have hvx_eq : vx = (FUNCT_3.one -ᶜ s *ᶜ r) *ᶜ vp +ᶜ (s *ᶜ r) *ᶜ vq := by
      dsimp only [vx, v0]
      rw [XCMPLX_1.th8 (realC hs) (realC (XREAL_0.mul_isReal h1mr hvp)) (realC (XREAL_0.mul_isReal hr hvq)),
          XCMPLX_1.th1 (realC (XREAL_0.mul_isReal h1ms hvp))
            (realC (XREAL_0.mul_isReal hs (XREAL_0.mul_isReal h1mr hvp)))
            (realC (XREAL_0.mul_isReal hs (XREAL_0.mul_isReal hr hvq))),
          XCMPLX_1.th4 (realC hs) (realC h1mr) (realC hvp),
          XCMPLX_1.th4 (realC hs) (realC hr) (realC hvq),
          ← add_mul_c h1ms (XREAL_0.mul_isReal hs h1mr) hvp]
      have hcomb : (FUNCT_3.one -ᶜ s) +ᶜ s *ᶜ (FUNCT_3.one -ᶜ r) = FUNCT_3.one -ᶜ s *ᶜ r := by
        rw [XCMPLX_1.th40 (realC hs) (realC one_isReal) (realC hr),
            XCMPLX_0.mul_comm (realC hs) (realC one_isReal), one_mul_c hs,
            XCMPLX_0.add_comm (realC h1ms) (realC (XREAL_0.sub_isReal hs hsrR)),
            ← XCMPLX_1.th29 (realC hs) (realC h1ms) (realC hsrR),
            XCMPLX_0.add_comm (realC hs) (realC h1ms),
            ← XCMPLX_1.th27 (realC one_isReal) (realC hs)]
      rw [hcomb]
    rw [hvx_eq,
        XCMPLX_1.th8 (realC h1mt) (realC (XREAL_0.mul_isReal hdenR hvp)) (realC (XREAL_0.mul_isReal hsrR hvq)),
        XCMPLX_1.th4 (realC h1mt) (realC hdenR) (realC hvp),
        XCMPLX_1.th4 (realC h1mt) (realC hsrR) (realC hvq),
        ← XCMPLX_1.th1 (realC (XREAL_0.mul_isReal (XREAL_0.mul_isReal h1mt hdenR) hvp))
          (realC (XREAL_0.mul_isReal (XREAL_0.mul_isReal h1mt hsrR) hvq))
          (realC (XREAL_0.mul_isReal htR hvq)),
        ← add_mul_c (XREAL_0.mul_isReal h1mt hsrR) htR hvq]
    have hc1 : (FUNCT_3.one -ᶜ t) *ᶜ (FUNCT_3.one -ᶜ s *ᶜ r) = FUNCT_3.one -ᶜ r := by
      rw [h1mt_eq, XCMPLX_1.th87 (realC h1mr) (realC hdenR) hden_ne]
    have hc2 : (FUNCT_3.one -ᶜ t) *ᶜ (s *ᶜ r) +ᶜ t = r := by
      rw [h1mt_eq,
          XCMPLX_0.mul_comm (realC (XREAL_0.div_isReal h1mr hdenR)) (realC hsrR),
          XCMPLX_1.th74 (realC hsrR) (realC h1mr) (realC hdenR),
          XCMPLX_0.mul_comm (realC hsrR) (realC h1mr),
          XCMPLX_1.th62 (realC (XREAL_0.mul_isReal h1mr hsrR)) (realC hnumR) (realC hdenR)]
      have htop : (FUNCT_3.one -ᶜ r) *ᶜ (s *ᶜ r) +ᶜ (r -ᶜ s *ᶜ r) = r *ᶜ (FUNCT_3.one -ᶜ s *ᶜ r) := by
        rw [sub_mul_c one_isReal hr hsrR, one_mul_c hsrR,
            ← XCMPLX_1.th29 (realC hsrR) (realC hnumR) (realC (XREAL_0.mul_isReal hr hsrR)),
            XCMPLX_0.add_comm (realC hsrR) (realC hnumR),
            ← XCMPLX_1.th27 (realC hr) (realC hsrR),
            XCMPLX_1.th40 (realC hr) (realC one_isReal) (realC hsrR),
            XCMPLX_0.mul_comm (realC hr) (realC one_isReal), one_mul_c hr]
      rw [htop]
      exact (XCMPLX_1.th89 (realC hr) (realC hdenR) hden_ne).symm
    rw [hc1, hc2]
  refine tr2_ext hp0_car hrhs_car ?_ ?_
  · rw [lseg2_coord1 hx_car hq htR, hx_eq, lseg2_coord1 hp hp0_car hs, hp0_eq, lseg2_coord1 hp hq hr]
    exact hscalar (EUCLID.coord1 p) (EUCLID.coord1 q) (coord1_isReal hp) (coord1_isReal hq)
  · rw [lseg2_coord2 hx_car hq htR, hx_eq, lseg2_coord2 hp hp0_car hs, hp0_eq, lseg2_coord2 hp hq hr]
    exact hscalar (EUCLID.coord2 p) (EUCLID.coord2 q) (coord2_isReal hp) (coord2_isReal hq)

/-- `SPPOL_1:38` (`Th38`): every interior vertex `f1/.i` of a generator `f1` of `P` is extremal in `P`. -/
theorem th38 {f1 f2 P i : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f1)
    (hf2 : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f2)
    (hgen : areGeneratorsOf f1 f2 P)
    (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) <ᵉ i)
    (hi_lt : i <ᵉ FINSEQ_1.len f1) :
    isExtremalIn CARD_1.num2 EUCLID.two_isNatural (PARTFUN1.apply_at f1 i) P := by
  let TR2 := TOPREAL1.TOP_REAL_2.{u}
  obtain ⟨halt1, hsseq1, _, _, _, _, _, _, _, hinter, hP⟩ := hgen
  obtain ⟨h1to1, _, _, hsnc1, hsp1⟩ := hsseq1
  have hlenNat := FINSEQ_1.len_isNatural hf1.1
  let p0 := PARTFUN1.apply_at f1 i
  have h2_le_i : CARD_1.num2 ≤ᵉ i := by
    rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi h1i
  have hjNat : ORDINAL1.isNatural (i -ᶜ FUNCT_3.one) :=
    NAT_1.th21 one_isNat hi h1i.1
  let j := i -ᶜ FUNCT_3.one
  have hj1 : j +ᶜ FUNCT_3.one = i := (XCMPLX_1.th27 (realC (nat_isReal hi)) (realC one_isReal)).symm
  have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j := by
    have h := (XREAL_1.th9 (nat_isReal EUCLID.two_isNatural) (nat_isReal hi) one_isReal).mp h2_le_i
    have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
      rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
    exact h2m1 ▸ h
  have hi1_le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f1 := nat_succ_le_of_lt hi hlenNat hi_lt
  have hj2_le : j +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f1 := by
    rw [add_two_eq_add_one_add_one hjNat, hj1]; exact hi1_le
  have hp0_car : p0 ∈ TR2.carrier := apply_at_mem_tr2 hf1 hi h1i.1 hi_lt.1
  have hj_car : PARTFUN1.apply_at f1 j ∈ TR2.carrier := apply_at_mem_tr2 hf1 hjNat h1j (i_le_len hf1.1 hjNat hj2_le)
  have hi1_car : PARTFUN1.apply_at f1 (i +ᶜ FUNCT_3.one) ∈ TR2.carrier :=
    apply_at_mem_tr2 hf1 (NAT_1.add_isNatural hi one_isNat)
      (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        h1i.1 (le_succ_nat hi)) hi1_le
  have hp0_Lj : p0 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 j := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1j (hj1 ▸ hi_lt.1), hj1]
    exact LSeg2_right hj_car hp0_car
  have hp0_Li : p0 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 i := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i.1 hi1_le]
    exact LSeg2_left hp0_car hi1_car
  have hp0_Lf1 : p0 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 :=
    (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨i, hi, h1i.1, hi1_le, hp0_Li⟩
  have hp0_P : p0 ∈ P := by rw [hP, XBOOLE_0.def3]; exact Or.inl hp0_Lf1
  let F := finSeqImage f1 (fun g k => TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g k)
    (fun k => ORDINAL1.isNatural k ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧
      k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f1 ∧ k ≠ j ∧ k ≠ j +ᶜ FUNCT_3.one)
  let P1 := TARSKI.union F
  let Q := P1 ∪ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2
  have hP1_closed : PRE_TOPC.isClosed TR2.toTopStruct P1 := lm4 hf1
  have hP2_closed : PRE_TOPC.isClosed TR2.toTopStruct (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2) :=
    L_tilde_isClosed hf2
  have hQ_closed : PRE_TOPC.isClosed TR2.toTopStruct Q :=
    TOPS_1.th9 (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural) hP1_closed hP2_closed
  -- Show p0 ∉ Q
  have hp0_not_Q : p0 ∉ Q := by
    intro hmemQ
    rcases (XBOOLE_0.def3 _ _ _).mp hmemQ with hmemP1 | hmemP2
    · obtain ⟨Z, hp0Z, hZF⟩ := (TARSKI.def4 _ _).mp hmemP1
      obtain ⟨k, _, ⟨hkNat, _, _, hkj, hki⟩, rfl⟩ := mem_finSeqImage_iff.mp hZF
      rw [hj1] at hki
      rcases XXREAL_0.le_connected (realE (nat_isReal hkNat)) (realE (nat_isReal hi)) with hki_le | hik_le
      · have hki_lt : k <ᵉ i := ⟨hki_le, hki⟩
        have hk_le_j : k ≤ᵉ j := by
          have h := nat_succ_le_of_lt hkNat hi hki_lt
          have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hkNat one_isNat)) (nat_isReal hi) one_isReal).mp h
          rwa [← XCMPLX_1.th26 (realC (nat_isReal hkNat)) (realC one_isReal)] at h2
        have hk_lt_j : k <ᵉ j := ⟨hk_le_j, hkj⟩
        have hk1_lt_i : k +ᶜ FUNCT_3.one <ᵉ i := by
          rw [← hj1]
          exact ⟨(XREAL_1.th6 (nat_isReal hkNat) (nat_isReal hjNat) one_isReal).mp hk_lt_j.1,
                 fun heq => hkj (XCMPLX_1.th2 (realC (nat_isReal hkNat)) (realC (nat_isReal hjNat)) (realC one_isReal) heq)⟩
        have hmiss := hsnc1 k i hkNat hi hk1_lt_i
        exact not_mem_empty p0 (hmiss ▸ ((XBOOLE_0.def4 _ _ _).mpr ⟨hp0Z, hp0_Li⟩))
      · have hik_lt : i <ᵉ k := ⟨hik_le, fun h => hki h.symm⟩
        have hj1_lt_k : j +ᶜ FUNCT_3.one <ᵉ k := hj1 ▸ hik_lt
        have hmiss := hsnc1 j k hjNat hkNat hj1_lt_k
        exact not_mem_empty p0 (hmiss ▸ ((XBOOLE_0.def4 _ _ _).mpr ⟨hp0_Lj, hp0Z⟩))
    · have hp0_inter : p0 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∩
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hp0_Lf1, hmemP2⟩
      rw [hinter, TARSKI.def2] at hp0_inter
      have h1_le_len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f1 :=
        XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hlenNat)) h1i.1 hi_lt.1
      have hdom1 : FUNCT_3.one ∈ RELAT_1.dom f1 := by
        rw [← FINSEQ_1.def3 hf1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_len⟩
      have hdomi : i ∈ RELAT_1.dom f1 := by
        rw [← FINSEQ_1.def3 hf1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i.1, hi_lt.1⟩
      have hdomL : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
        rw [← FINSEQ_1.def3 hf1.1]; exact (FINSEQ_1.th1 hlenNat).mpr ⟨h1_le_len, XXREAL_0.le_refl (realE (nat_isReal hlenNat))⟩
      rcases hp0_inter with heq1 | heqL
      · have hi1 := h1to1 i FUNCT_3.one hdomi hdom1 heq1
        exact h1i.2 hi1.symm
      · have hiL := h1to1 i (FINSEQ_1.len f1) hdomi hdomL heqL
        exact hi_lt.2 hiL
  -- Since Q is closed and p0 ∉ Q, there is r0 > 0 with Ball(p0, r0) ⊆ TR2.carrier \ Q
  have hQc_open : PRE_TOPC.isOpen TR2.toTopStruct (TR2.carrier \ Q) := TOPS_1.th3.mp hQ_closed
  have hp0_Qc : p0 ∈ TR2.carrier \ Q := (XBOOLE_0.def5 _ _ _).mpr ⟨hp0_car, hp0_not_Q⟩
  have hQc_fam : TR2.carrier \ Q ∈ PCOMPS_1.Family_open_set (EUCLID.Euclid CARD_1.num2) := hQc_open
  have hsub_eu : TR2.carrier \ Q ⊆ (EUCLID.Euclid CARD_1.num2).carrier := by
    intro y hy
    change y ∈ EUCLID.REALn CARD_1.num2
    exact EUCLID.th22 EUCLID.two_isNatural ▸ ((XBOOLE_0.def5 _ _ _).mp hy).1
  obtain ⟨r0, hr0R, hr0_pos, hball_sub⟩ :=
    (PCOMPS_1.mem_Family_open_set_iff hsub_eu).mp hQc_fam p0 hp0_Qc
  -- Decomposition: P = Q ∪ (LSeg(f1, j) ∪ LSeg(f1, i))
  have hP_decomp : ∀ y, y ∈ P → y ∈ Q ∨
      y ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 j ∪
          TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 i := by
    intro y hyP
    rcases (XBOOLE_0.def3 _ _ _).mp (hP ▸ hyP) with hy1 | hy2
    · obtain ⟨k, hkNat, h1k, hk1_le, hyZ⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hy1
      by_cases hkj : k = j
      · right; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hkj ▸ hyZ))
      · by_cases hki : k = i
        · right; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (hki ▸ hyZ))
        · left; refine (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def4 _ _).mpr ?_))
          have hk_le : k ≤ᵉ FINSEQ_1.len f1 :=
            XXREAL_0.th2 (realE (nat_isReal hkNat)) (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat)))
              (realE (nat_isReal hlenNat)) (le_succ_nat hkNat) hk1_le
          have hk_dom : k ∈ RELAT_1.dom f1 := by
            rw [← FINSEQ_1.def3 hf1.1]; exact (FINSEQ_1.th1 hkNat).mpr ⟨h1k, hk_le⟩
          exact ⟨TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 k, hyZ,
            mem_finSeqImage_iff.mpr ⟨k, hk_dom, ⟨hkNat, h1k, hk1_le, hkj, hj1.symm ▸ hki⟩, rfl⟩⟩
    · left; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hy2)
  -- Prove isExtremalIn p0 P
  refine ⟨hp0_P, fun p q hp hq hp0_pq hsub => ?_⟩
  by_cases hsubL : TOPREAL1.LSeg2 p q ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 j ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 i
  · have h35 := th35 hf1 hjNat hsp1 halt1 h1j hj2_le hp hq (hj1.symm ▸ hp0_pq) (hj1.symm ▸ hsubL)
    rwa [hj1] at h35
  · refine Classical.byContradiction fun hne => ?_
    have hnep : p0 ≠ p := fun h => hne (Or.inl h)
    have hneq : p0 ≠ q := fun h => hne (Or.inr h)
    obtain ⟨x, hx_pq, hx_notL⟩ : ∃ x, x ∈ TOPREAL1.LSeg2 p q ∧
        x ∉ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 j ∪
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 i :=
      Classical.byContradiction fun h => hsubL fun z hz =>
        Classical.byContradiction fun hnz => h ⟨z, hz, hnz⟩
    have hx_car : x ∈ TR2.carrier := RLTOPSP1.LSeg_sub _ _ _ x hx_pq
    have hx_ne : x ≠ p0 := fun h => hx_notL (h ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp0_Lj))
    have hsplit := TOPREAL1.th5 EUCLID.two_isNatural hp0_car hp hq hp0_pq
    have hx_split := (XBOOLE_0.def3 _ _ _).mp (by change x ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural p p0 ∪ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural p0 q; rw [← hsplit]; exact hx_pq)
    have hcontra : ∀ y, y ∈ TR2.carrier → p0 ≠ y → p0 ∈ TOPREAL1.LSeg2 x y → TOPREAL1.LSeg2 x y ⊆ P → False := by
      intro y hy hp0_ne_y hp0_xy hxy_P
      obtain ⟨p3, _, hp3_notL, hp3_xy, hp3_ball⟩ :=
        th37 hf1 hjNat hsp1 halt1 h1j hj2_le hx_car hy (congrArg (PARTFUN1.apply_at f1) hj1.symm) (hj1.symm ▸ hp0_xy)
          (hj1.symm ▸ hp0_ne_y) (hj1.symm ▸ hx_notL) hr0R hr0_pos
      rw [hj1] at hp3_notL
      rcases hP_decomp p3 (hxy_P p3 hp3_xy) with hp3_Q | hp3_L
      · exact ((XBOOLE_0.def5 _ _ _).mp (hball_sub p3 hp3_ball)).2 hp3_Q
      · exact hp3_notL hp3_L
    rcases hx_split with hx_pp0 | hx_p0q
    · exact hcontra q hq hneq (between_shift_left hp hq hp0_car hp0_pq hx_pp0 hx_ne)
        (XBOOLE_1.th1 (TOPREAL1.th6 EUCLID.two_isNatural hp hq hx_car hq hx_pq (LSeg2_right hp hq)) hsub)
    · have hp0_qp : p0 ∈ TOPREAL1.LSeg2 q p := by
        change p0 ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural q p
        rw [LSegN_symm EUCLID.two_isNatural hq hp]; exact hp0_pq
      have hx_qp0 : x ∈ TOPREAL1.LSeg2 q p0 := by
        change x ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural q p0
        rw [LSegN_symm EUCLID.two_isNatural hq hp0_car]; exact hx_p0q
      exact hcontra p hp hnep (between_shift_left hq hp hp0_car hp0_qp hx_qp0 hx_ne)
        (XBOOLE_1.th1 (TOPREAL1.th6 EUCLID.two_isNatural hp hq hx_car hp hx_pq (LSeg2_left hp hq)) hsub)

end SPPOL_1
end
