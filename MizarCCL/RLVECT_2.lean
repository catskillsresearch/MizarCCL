module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.SETWISEO
public import MizarCCL.SETWOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.VECTSP_1

/-!
# RLVECT_2 — Linear Combinations in Real Linear Spaces

Lean 4 translation of Mizar `RLVECT_2` (`vendor/mml/rlvect_2.miz`).
-/

@[expose] public section

namespace RLVECT_2

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Basic arithmetic & FinSequence helpers
-- ============================================================================

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem mem_of_isElem {X x : TarskiSet.{u}}
    (hX : X ≠ ∅) (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (fun h => hX (XBOOLE_0.empty_eq h)) hx

private theorem mem_elem {V : STRUCT_0.OneSorted.{u}} {v : TarskiSet.{u}}
    (hv : v ∈ V.carrier) : STRUCT_0.isElement v V :=
  SUBSET_1.isElement_of hv

private theorem elem_mem {V : STRUCT_0.OneSorted.{u}} (hne : V.carrier ≠ ∅)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V) : v ∈ V.carrier :=
  mem_of_isElem hne hv

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
    rw [XBOOLE_0.def3]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h1]
  exact ORDINAL1.succ_isNatural zero_isNat

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal zero_isNat

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNat

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp zero_isReal

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp one_isReal

private theorem real_isComplex {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_omega_nat {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_lt_succ_self {j : TarskiSet.{u}} (hj : ORDINAL1.isNatural j) :
    j <ᵉ (j +ᶜ FUNCT_3.one) :=
  (NAT_1.th13 hj hj).mpr
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj)))

private theorem lt_of_lt_of_le_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c := by
  have hae := XREAL_0.real_isExtReal (XREAL_0.natural_isReal ha)
  have hbe := XREAL_0.real_isExtReal (XREAL_0.natural_isReal hb)
  have hce := XREAL_0.real_isExtReal (XREAL_0.natural_isReal hc)
  refine ⟨XXREAL_0.th2 hae hbe hce h1.1 h2, fun heq => ?_⟩
  subst heq
  exact h1.2 (XXREAL_0.th1 hae hbe h1.1 h2)

private theorem succ_mem_Seg {j n : TarskiSet.{u}}
    (hj : ORDINAL1.isNatural j) (hle : (j +ᶜ FUNCT_3.one) ≤ᵉ n) :
    (j +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n := by
  have hj1 := NAT_1.add_isNatural hj one_isNat
  refine (FINSEQ_1.def1 n (j +ᶜ FUNCT_3.one)).mpr ⟨nat_mem_omega hj1, ?_, hle⟩
  have h1 := NAT_1.th11 one_isNat hj
  rwa [XCMPLX_0.add_comm (real_isComplex one_isReal) (real_isComplex (XREAL_0.natural_isReal hj))] at h1

private theorem not_mem_Seg_succ {j : TarskiSet.{u}} (hj : ORDINAL1.isNatural j) :
    (j +ᶜ FUNCT_3.one) ∉ FINSEQ_1.Seg j := by
  intro hmem
  have hle : (j +ᶜ FUNCT_3.one) ≤ᵉ j := ((FINSEQ_1.def1 j _).mp hmem).2.2
  have hlt : j <ᵉ (j +ᶜ FUNCT_3.one) := nat_lt_succ_self hj
  exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj))
    (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hj one_isNat))) hlt.1 hle)

private theorem finseq_apply_mem {D F k : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F) (hk : k ∈ RELAT_1.dom F) :
    FUNCT_1.apply F k ∈ D := by
  have hrng : FUNCT_1.apply F k ∈ RELAT_1.rng F := (FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hk, rfl⟩
  exact hF.2 _ hrng

private theorem finseq_dom_eq_Seg {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequence F) :
    RELAT_1.dom F = FINSEQ_1.Seg (FINSEQ_1.len F) :=
  (FINSEQ_1.def3 hF).symm

private theorem converse_isFunction {f : TarskiSet.{u}}
    (hfn : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isFunction (RELAT_1.converse f) := by
  refine ⟨RELAT_1.converse_isRelation f, fun y x1 x2 h1 h2 => ?_⟩
  have hp1 : TARSKI.pair x1 y ∈ f := (RELAT_1.def7 f y x1).mp h1
  have hp2 : TARSKI.pair x2 y ∈ f := (RELAT_1.def7 f y x2).mp h2
  have hx1 : x1 ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x1).mpr ⟨y, hp1⟩
  have hx2 : x2 ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x2).mpr ⟨y, hp2⟩
  have he1 : FUNCT_1.apply f x1 = y := hfn.2 x1 _ y (FUNCT_1.def2.1 hx1) hp1
  have he2 : FUNCT_1.apply f x2 = y := hfn.2 x2 _ y (FUNCT_1.def2.1 hx2) hp2
  exact h11 x1 x2 hx1 hx2 (he1.trans he2.symm)

private theorem converse_isOneToOne {f : TarskiSet.{u}}
    (hfn : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (RELAT_1.converse f) := by
  have hcfn := converse_isFunction hfn h11
  intro y1 y2 hy1 hy2 heq
  have hp1 : TARSKI.pair (FUNCT_1.apply (RELAT_1.converse f) y1) y1 ∈ f :=
    (RELAT_1.def7 f y1 _).mp (FUNCT_1.def2.1 hy1)
  have hp2 : TARSKI.pair (FUNCT_1.apply (RELAT_1.converse f) y2) y2 ∈ f :=
    (RELAT_1.def7 f y2 _).mp (FUNCT_1.def2.1 hy2)
  rw [← heq] at hp2
  exact hfn.2 _ y1 y2 hp1 hp2

private theorem Seg_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (FINSEQ_1.Seg n) := by
  have heq : TARSKI.are_equipotent (FINSEQ_1.Seg n) n :=
    (CARD_1.th5 (FINSEQ_1.Seg n) n).mpr (FINSEQ_1.th55 hn)
  rcases (WELLORD2.are_equipotent_fun (FINSEQ_1.Seg n) n).mp heq with ⟨f, hfn, h11, hdom, hrng⟩
  have hinv_fn : FUNCT_1.isFunction (RELAT_1.converse f) := converse_isFunction hfn h11
  have hinv_dom : RELAT_1.dom (RELAT_1.converse f) = n := (RELAT_1.th20 (R := f)).1.symm.trans hrng
  have hinv_rng : RELAT_1.rng (RELAT_1.converse f) = FINSEQ_1.Seg n := (RELAT_1.th20 (R := f)).2.symm.trans hdom
  exact (FINSET_1.def1 (FINSEQ_1.Seg n)).mpr ⟨RELAT_1.converse f, hinv_fn, hinv_rng, hinv_dom ▸ hn⟩

private theorem Seg_mem_Fin_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.Seg n ∈ FINSUB_1.Fin ORDINAL1.omega := by
  refine (FINSUB_1.def5 ORDINAL1.omega (FINSEQ_1.Seg n)).mpr ⟨?_, Seg_isFinite hn⟩
  intro x hx
  exact ((FINSEQ_1.def1 n x).mp hx).1

-- ============================================================================
-- LATTICE/ADDLOOP algebraic helpers for RLVECT_2:1–18
-- ============================================================================

/-- `RLVECT_2:Def1`: `vector(S, x)` — element `x` viewed as an element of `S`. -/
def vector (_S : STRUCT_0.OneSorted.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := x

/-- `RLVECT_2:1`: `vector(S, v) = v`. -/
theorem th1 (S : STRUCT_0.OneSorted.{u}) (v : TarskiSet.{u}) :
    vector S v = v := rfl

private theorem add_comm_binop {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) :
    BINOP_1.isCommutative V.addF V.carrier :=
  fun a b ha hb => hab a b ha hb

private theorem add_assoc_binop {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) :
    BINOP_1.isAssociative V.addF V.carrier :=
  fun a b c ha hb hc => (hass a b c ha hb hc).symm

private theorem add_is_unity {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    BINOP_1.is_a_unity_wrt (STRUCT_0.zero V.toZeroStr) V.addF V.carrier := by
  constructor
  · intro a ha
    have h1 := hab (STRUCT_0.zero V.toZeroStr) a V.zeroF_elem ha
    exact h1.trans (h0 a ha)
  · intro a ha
    exact h0 a ha

private theorem add_has_unity {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    SETWISEO.isHavingAUnity V.addF V.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, V.zeroF_elem, add_is_unity hab h0⟩

private theorem add_unity_eq_zero {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    SETWISEO.unity V.addF V.carrier = STRUCT_0.zero V.toZeroStr := by
  have hu := add_has_unity hab h0
  exact BINOP_1.th10 (SETWISEO.unity_isElement hu) V.zeroF_elem
    (SETWISEO.unity_spec hu) (add_is_unity hab h0)

/-- `RLVECT_2:2` (`Th2`): pointwise sum of FinSequences has sum equal to sum of sums. -/
theorem th2 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {F G H : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hH : FINSEQ_1.isFinSequenceOf V.carrier H)
    (hlenFG : FINSEQ_1.len F = FINSEQ_1.len G)
    (hlenFH : FINSEQ_1.len F = FINSEQ_1.len H)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply H k = ALGSTR_0.add V.toAddMagma (FUNCT_1.apply F k) (FUNCT_1.apply G k)) :
    RLVECT_1.Sum V H = ALGSTR_0.add V.toAddMagma (RLVECT_1.Sum V F) (RLVECT_1.Sum V G) := by
  rcases RLVECT_1.def12_exists hne hF with ⟨f, hffn, hSumF, hf0, hfs⟩
  rcases RLVECT_1.def12_exists hne hG with ⟨g, hgfn, hSumG, hg0, hgs⟩
  rcases RLVECT_1.def12_exists hne hH with ⟨h, hhfn, hSumH, hh0, hhs⟩
  have hlenNat := FINSEQ_1.len_isNatural hF.1
  have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply h j =
        ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply g j) := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply h j =
        ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply g j)) ?_ ?_
    · intro _
      rw [hh0, hf0, hg0]
      exact (h0 (STRUCT_0.zero V.toZeroStr) V.zeroF_elem).symm
    · intro j hjn ih hle
      have hj := nat_mem_omega hjn
      have hjlt : j <ᵉ FINSEQ_1.len F := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat (nat_lt_succ_self hjn) hle
      have hle_j : j ≤ᵉ FINSEQ_1.len F := hjlt.1
      have hDomF : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
        rw [finseq_dom_eq_Seg hF.1]
        exact succ_mem_Seg hjn hle
      have hDomG : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := by
        rw [finseq_dom_eq_Seg hG.1, ← hlenFG]
        exact succ_mem_Seg hjn hle
      have hfj : STRUCT_0.isElement (FUNCT_1.apply f j) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hffn hne hj)
      have hgj : STRUCT_0.isElement (FUNCT_1.apply g j) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hgfn hne hj)
      have hFj1 : STRUCT_0.isElement (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (finseq_apply_mem hF hDomF)
      have hGj1 : STRUCT_0.isElement (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (finseq_apply_mem hG hDomG)
      have hhj1 := hhs j hjn (hlenFH ▸ hjlt)
      have hfj1 := hfs j hjn hjlt
      have hgj1 := hgs j hjn (hlenFG ▸ hjlt)
      rw [hhj1, hfj1, hgj1, ih hle_j, hpt _ hDomF]
      have hfg_el := BINOP_1.apply2_binop_isElement V.addF_binOp hfj hgj
      have hFG_el := BINOP_1.apply2_binop_isElement V.addF_binOp hFj1 hGj1
      have hfF_el := BINOP_1.apply2_binop_isElement V.addF_binOp hfj hFj1
      have hgF_el := BINOP_1.apply2_binop_isElement V.addF_binOp hgj hFj1
      calc ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply g j))
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)))
          = ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma
                (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply g j))
                (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)))
              (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) :=
              (hass _ _ _ hfg_el hFj1 hGj1).symm
        _ = ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j)
                (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply g j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one))))
              (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) := by
              rw [hass _ _ _ hfj hgj hFj1]
        _ = ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j)
                (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) (FUNCT_1.apply g j)))
              (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) := by
              rw [hab _ _ hgj hFj1]
        _ = ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma
                (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)))
                (FUNCT_1.apply g j))
              (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) := by
              rw [← hass _ _ _ hfj hFj1 hgj]
        _ = ALGSTR_0.add V.toAddMagma
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)))
              (ALGSTR_0.add V.toAddMagma (FUNCT_1.apply g j) (FUNCT_1.apply G (j +ᶜ FUNCT_3.one))) :=
              hass _ _ _ hfF_el hgj hGj1
  rw [hSumH, hSumF, hSumG, ← hlenFH, ← hlenFG]
  exact hInd (FINSEQ_1.len F) hlenNat
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))

/-- `RLVECT_2:3`: scalar multiple of a FinSequence has sum equal to `a * Sum F`. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a F G : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply G k = RLVECT_1.smul V a (FUNCT_1.apply F k)) :
    RLVECT_1.Sum V.toAddLoopStr G = RLVECT_1.smul V a (RLVECT_1.Sum V.toAddLoopStr F) := by
  have hne := hV.1
  rcases RLVECT_1.def12_exists hne hF with ⟨f, hffn, hSumF, hf0, hfs⟩
  rcases RLVECT_1.def12_exists hne hG with ⟨g, _, hSumG, hg0, hgs⟩
  have hlenNat := FINSEQ_1.len_isNatural hF.1
  have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply g j = RLVECT_1.smul V a (FUNCT_1.apply f j) := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply g j = RLVECT_1.smul V a (FUNCT_1.apply f j)) ?_ ?_
    · intro _
      rw [hg0, hf0]
      exact (RLVECT_1.th10 hV ha V.zeroF_elem (Or.inr rfl)).symm
    · intro j hjn ih hle
      have hj := nat_mem_omega hjn
      have hjlt : j <ᵉ FINSEQ_1.len F := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat (nat_lt_succ_self hjn) hle
      have hDomF : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
        rw [finseq_dom_eq_Seg hF.1]
        exact succ_mem_Seg hjn hle
      have hfj : STRUCT_0.isElement (FUNCT_1.apply f j) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hffn hne hj)
      have hFj1 : STRUCT_0.isElement (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (finseq_apply_mem hF hDomF)
      rw [hgs j hjn (hlen ▸ hjlt), hfs j hjn hjlt, ih hjlt.1, hpt _ hDomF]
      exact (hV.2.2.2.2.2.1 a _ _ ha hfj hFj1).symm
  rw [hSumG, hSumF, ← hlen]
  exact hInd (FINSEQ_1.len F) hlenNat
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))

/-- `RLVECT_2:4` (`Th4`): pointwise negation of a FinSequence has sum `- Sum F`. -/
theorem th4 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply G k = ALGSTR_0.neg V (FUNCT_1.apply F k)) :
    RLVECT_1.Sum V G = ALGSTR_0.neg V (RLVECT_1.Sum V F) := by
  rcases RLVECT_1.def12_exists hne hF with ⟨f, hffn, hSumF, hf0, hfs⟩
  rcases RLVECT_1.def12_exists hne hG with ⟨g, _, hSumG, hg0, hgs⟩
  have hlenNat := FINSEQ_1.len_isNatural hF.1
  have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply g j = ALGSTR_0.neg V (FUNCT_1.apply f j) := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply g j = ALGSTR_0.neg V (FUNCT_1.apply f j)) ?_ ?_
    · intro _
      rw [hg0, hf0]
      exact (RLVECT_1.th12 hass h0 hrc).symm
    · intro j hjn ih hle
      have hj := nat_mem_omega hjn
      have hjlt : j <ᵉ FINSEQ_1.len F := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat (nat_lt_succ_self hjn) hle
      have hDomF : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
        rw [finseq_dom_eq_Seg hF.1]
        exact succ_mem_Seg hjn hle
      have hfj : STRUCT_0.isElement (FUNCT_1.apply f j) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hffn hne hj)
      have hFj1 : STRUCT_0.isElement (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (finseq_apply_mem hF hDomF)
      rw [hgs j hjn (hlen ▸ hjlt), hfs j hjn hjlt, ih hjlt.1, hpt _ hDomF]
      exact (RLVECT_1.th31 hab hass h0 hrc hfj hFj1).symm
  rw [hSumG, hSumF, ← hlen]
  exact hInd (FINSEQ_1.len F) hlenNat
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))

/-- `RLVECT_2:5`: pointwise difference of FinSequences has sum `Sum F - Sum G`. -/
theorem th5 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F G H : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hH : FINSEQ_1.isFinSequenceOf V.carrier H)
    (hlenFG : FINSEQ_1.len F = FINSEQ_1.len G)
    (hlenFH : FINSEQ_1.len F = FINSEQ_1.len H)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply H k = ALGSTR_0.sub V (FUNCT_1.apply F k) (FUNCT_1.apply G k)) :
    RLVECT_1.Sum V H = ALGSTR_0.sub V (RLVECT_1.Sum V F) (RLVECT_1.Sum V G) := by
  have hnegG_ex : ∃ G', FINSEQ_1.isFinSequenceOf V.carrier G' ∧
      FINSEQ_1.len G' = FINSEQ_1.len G ∧
      ∀ k, k ∈ RELAT_1.dom G → FUNCT_1.apply G' k = ALGSTR_0.neg V (FUNCT_1.apply G k) := by
    rcases FUNCT_1.sch_Lambda (RELAT_1.dom G) (fun k => ALGSTR_0.neg V (FUNCT_1.apply G k)) with
      ⟨G', hG'fn, hG'dom, hG'app⟩
    have hG'seq : FINSEQ_1.isFinSequence G' :=
      ⟨hG'fn, FINSEQ_1.len G, FINSEQ_1.len_isNatural hG.1, hG'dom.trans (finseq_dom_eq_Seg hG.1)⟩
    have hG'rng : RELAT_1.rng G' ⊆ V.carrier := by
      intro y hy
      rcases (FUNCT_1.def3 hG'fn.2).mp hy with ⟨k, hk, rfl⟩
      rw [hG'dom] at hk
      rw [hG'app k hk]
      exact elem_mem hne (ALGSTR_0.neg_isElement V _)
    refine ⟨G', ⟨hG'seq, hG'rng⟩, ?_, fun k hk => hG'app k hk⟩
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hG'seq) (FINSEQ_1.len_isNatural hG.1)
      ((finseq_dom_eq_Seg hG'seq).symm.trans (hG'dom.trans (finseq_dom_eq_Seg hG.1)))
  rcases hnegG_ex with ⟨G', hG', hlenG', hptG'⟩
  have hSumG' : RLVECT_1.Sum V G' = ALGSTR_0.neg V (RLVECT_1.Sum V G) :=
    th4 hne hab hass h0 hrc hG hG' hlenG'.symm hptG'
  have hSumH : RLVECT_1.Sum V H =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.Sum V F) (RLVECT_1.Sum V G') := by
    apply th2 hne hab hass h0 hF hG' hH (hlenFG.trans hlenG'.symm) hlenFH
    intro k hk
    have hkG : k ∈ RELAT_1.dom G := by
      rw [finseq_dom_eq_Seg hG.1, ← hlenFG, ← finseq_dom_eq_Seg hF.1]
      exact hk
    rw [hpt k hk, hptG' k hkG]
    rfl
  rw [hSumH, hSumG']
  rfl

-- ============================================================================
-- Bridge: RLVECT_1.Sum V F = SETWISEO.setwiseFold V.addF (dom F) F' ω V
-- ============================================================================

private theorem extend_finseq_to_omega {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    ∃ F', FUNCT_2.isFunctionOf F' ORDINAL1.omega V.carrier ∧
      ∀ k, k ∈ RELAT_1.dom F → FUNCT_1.apply F' k = FUNCT_1.apply F k := by
  classical
  rcases FUNCT_1.sch_Lambda ORDINAL1.omega (fun k =>
    if k ∈ RELAT_1.dom F then FUNCT_1.apply F k else STRUCT_0.zero V.toZeroStr) with
    ⟨F', hfn, hdom, happ⟩
  have hrng : RELAT_1.rng F' ⊆ V.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨k, hk, rfl⟩
    rw [hdom] at hk
    rw [happ k hk]
    split
    · rename_i hkd
      exact finseq_apply_mem hF hkd
    · exact elem_mem hne V.zeroF_elem
  have hrel : RELSET_1.isRelationOf F' ORDINAL1.omega V.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ ORDINAL1.omega := by
      rw [← hdom]; exact (RELAT_1.dom_iff F' x).mpr ⟨y, hz⟩
    have hy : y ∈ V.carrier :=
      hrng y ((RELAT_1.rng_iff F' y).mpr ⟨x, hz⟩)
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  refine ⟨F', ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hne⟩, ?_⟩
  intro k hk
  have hko : k ∈ ORDINAL1.omega := by
    rw [finseq_dom_eq_Seg hF.1] at hk
    exact ((FINSEQ_1.def1 _ k).mp hk).1
  rw [happ k hko, ite_eq_left hk]

private theorem omega_ne_empty : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := nat_mem_omega zero_isNat
  rw [h] at h0
  exact (XBOOLE_0.empty_iff _).mp h0

private theorem setwiseFold_congr_set {F X Y B1 B2 f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (h1 : B1 ∈ FINSUB_1.Fin X) (h2 : B2 ∈ FINSUB_1.Fin X) (heq : B1 = B2) :
    SETWISEO.setwiseFold F B1 f X Y hY h1 = SETWISEO.setwiseFold F B2 f X Y hY h2 := by
  subst heq
  rfl

/-- Key bridge: `Sum V F` equals `setwiseFold V.addF (dom F) F'` for any extension `F' : ω → V`. -/
theorem Sum_eq_setwiseFold {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {F F' : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hF' : FUNCT_2.isFunctionOf F' ORDINAL1.omega V.carrier)
    (hagree : ∀ k, k ∈ RELAT_1.dom F → FUNCT_1.apply F' k = FUNCT_1.apply F k)
    (hdom : RELAT_1.dom F ∈ FINSUB_1.Fin ORDINAL1.omega) :
    RLVECT_1.Sum V F = SETWISEO.setwiseFold V.addF (RELAT_1.dom F) F' ORDINAL1.omega V.carrier hne hdom := by
  rcases RLVECT_1.def12_exists hne hF with ⟨f, _, hSumF, hf0, hfs⟩
  have hlenNat := FINSEQ_1.len_isNatural hF.1
  have hcomm := add_comm_binop hne hab
  have hassoc := add_assoc_binop hne hass
  have hu := add_has_unity hab h0
  have hInd : ∀ j, ORDINAL1.isNatural j →
      ∀ (hjn : ORDINAL1.isNatural j), j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f j =
        SETWISEO.setwiseFold V.addF (FINSEQ_1.Seg j) F' ORDINAL1.omega V.carrier hne
          (Seg_mem_Fin_omega hjn) := by
    refine NAT_1.sch_NatInd (fun j => ∀ (hjn : ORDINAL1.isNatural j), j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f j =
        SETWISEO.setwiseFold V.addF (FINSEQ_1.Seg j) F' ORDINAL1.omega V.carrier hne
          (Seg_mem_Fin_omega hjn)) ?_ ?_
    · intro _ _
      rw [hf0]
      have hSeg0 : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := by
        apply eq_of_sub
        · intro x hx
          have ⟨hxo, h1x, hx0⟩ := (FINSEQ_1.def1 ∅ x).mp hx
          have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) :=
            XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal)
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (mem_omega_nat hxo)))
              (XREAL_0.real_isExtReal zero_isReal) h1x hx0
          have h01 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) := NAT_1.th2 one_isNat
          have heq : (FUNCT_3.one : TarskiSet.{u}) = ∅ :=
            XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal zero_isReal) h10 h01
          have h0m : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
          rw [heq] at h0m
          exact False.elim ((XBOOLE_0.empty_iff _).mp h0m)
        · intro x hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
      have h1 := setwiseFold_congr_set (F := V.addF) (f := F') hne (Seg_mem_Fin_omega zero_isNat)
        (SETWISEO.empty_mem_Fin ORDINAL1.omega) hSeg0
      rw [h1]
      have h2 : SETWISEO.setwiseFold V.addF ∅ F' ORDINAL1.omega V.carrier hne
          (SETWISEO.empty_mem_Fin ORDINAL1.omega) = SETWISEO.unity V.addF V.carrier :=
        SETWISEO.th31 omega_ne_empty hne V.addF_binOp hF' hcomm hassoc hu
      rw [h2, add_unity_eq_zero hab h0]
    · intro j hjn ih _ hle
      have hj1n := NAT_1.add_isNatural hjn one_isNat
      have hjlt : j <ᵉ FINSEQ_1.len F := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat (nat_lt_succ_self hjn) hle
      have hDomF : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
        rw [finseq_dom_eq_Seg hF.1]
        exact succ_mem_Seg hjn hle
      rw [hfs j hjn hjlt, ih hjn hjlt.1, ← hagree _ hDomF]
      have hstep := SETWOP_2.th2 omega_ne_empty hne V.addF_binOp hF'
        (Seg_mem_Fin_omega hjn) (nat_mem_omega hj1n)
        hcomm hassoc (Or.inr hu) (not_mem_Seg_succ hjn)
      change BINOP_1.apply2 V.addF _ _ = _
      rw [← hstep]
      exact setwiseFold_congr_set hne _ _ (FINSEQ_1.th9 hjn)
  have h1 := hInd (FINSEQ_1.len F) hlenNat hlenNat
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))
  rw [hSumF, h1]
  exact setwiseFold_congr_set hne _ hdom (finseq_dom_eq_Seg hF.1).symm

/-- `RLVECT_2:6` (`Th6`): permutation invariance of `Sum`. -/
theorem th6 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {F G f : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hf : FUNCT_2.isPermutation f (RELAT_1.dom F))
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ i, i ∈ RELAT_1.dom G → FUNCT_1.apply G i = FUNCT_1.apply F (FUNCT_1.apply f i)) :
    RLVECT_1.Sum V F = RLVECT_1.Sum V G := by
  rcases extend_finseq_to_omega hne hF with ⟨F', hF', hF'ag⟩
  rcases extend_finseq_to_omega hne hG with ⟨G', hG', hG'ag⟩
  have hdomF : RELAT_1.dom F ∈ FINSUB_1.Fin ORDINAL1.omega := by
    rw [finseq_dom_eq_Seg hF.1]
    exact Seg_mem_Fin_omega (FINSEQ_1.len_isNatural hF.1)
  have hdomG : RELAT_1.dom G ∈ FINSUB_1.Fin ORDINAL1.omega := by
    rw [finseq_dom_eq_Seg hG.1]
    exact Seg_mem_Fin_omega (FINSEQ_1.len_isNatural hG.1)
  rw [Sum_eq_setwiseFold hne hab hass h0 hF hF' hF'ag hdomF,
      Sum_eq_setwiseFold hne hab hass h0 hG hG' hG'ag hdomG]
  have hdomEq : RELAT_1.dom G = RELAT_1.dom F := by
    rw [finseq_dom_eq_Seg hG.1, finseq_dom_eq_Seg hF.1, hlen]
  have hf_fn : FUNCT_1.isFunction f := hf.1.1.1
  have hf_11 : FUNCT_1.isOneToOne f := hf.2.1
  have hf_dom : RELAT_1.dom f = RELAT_1.dom G := by
    rcases Classical.em (RELAT_1.dom F = ∅) with hFe | hFne
    · have hf0 : f = ∅ := hf.1.2.2 hFe
      rw [hf0, RELAT_1.th38.1, hdomEq, hFe]
    · rw [hf.1.2.1 hFne, hdomEq]
  have hf_rng : RELAT_1.rng f = RELAT_1.dom F := by
    exact hf.2.2
  have hcomp : RELAT_1.restrict G' (RELAT_1.dom G) = RELAT_1.comp f F' := by
    have hfn1 : FUNCT_1.isFunction (RELAT_1.restrict G' (RELAT_1.dom G)) :=
      FUNCT_1.restrict_isFunction hG'.1.1
    have hfn2 : FUNCT_1.isFunction (RELAT_1.comp f F') :=
      FUNCT_1.comp_isFunction hf_fn hF'.1.1
    have hdom1 : RELAT_1.dom (RELAT_1.restrict G' (RELAT_1.dom G)) = RELAT_1.dom G := by
      apply RELAT_1.th62
      rw [hG'.2.1 hne]
      exact ((FINSUB_1.def5 _ _).mp hdomG).1
    have hdom2 : RELAT_1.dom (RELAT_1.comp f F') = RELAT_1.dom G := by
      apply eq_of_sub
      · intro x hx
        rw [← hf_dom]
        exact ((FUNCT_1.th11 hf_fn.2).mp hx).1
      · intro x hx
        have hxf : x ∈ RELAT_1.dom f := hf_dom.symm ▸ hx
        have hfx_rng : FUNCT_1.apply f x ∈ RELAT_1.dom F := by
          rw [← hf_rng]
          exact (FUNCT_1.def3 hf_fn.2).mpr ⟨x, hxf, rfl⟩
        have hfx_o : FUNCT_1.apply f x ∈ RELAT_1.dom F' := by
          rw [hF'.2.1 hne]
          exact ((FINSUB_1.def5 _ _).mp hdomF).1 _ hfx_rng
        exact (FUNCT_1.th11 hf_fn.2).mpr ⟨hxf, hfx_o⟩
    apply FUNCT_1.th2 hfn1 hfn2 (hdom1.trans hdom2.symm)
    intro x hx
    rw [hdom1] at hx
    have hxf : x ∈ RELAT_1.dom f := hf_dom.symm ▸ hx
    have hfx_dom : FUNCT_1.apply f x ∈ RELAT_1.dom F := by
      rw [← hf_rng]
      exact (FUNCT_1.def3 hf_fn.2).mpr ⟨x, hxf, rfl⟩
    rw [FUNCT_1.th49 hG'.1.1.2 hx, hG'ag x hx, hpt x hx,
        ← hF'ag _ hfx_dom, FUNCT_1.th13 hf_fn.2 hF'.1.1.2 hxf]
  exact (SETWOP_2.th5 omega_ne_empty omega_ne_empty hne V.addF_binOp hF' hG'
    hdomG hdomF (add_comm_binop hne hab) (add_assoc_binop hne hass)
    (Or.inr (add_has_unity hab h0))
    ⟨f, hf_fn, hf_dom, hf_rng, hf_11, hcomp⟩).symm

/-- `RLVECT_2:7`: if `G = F * f` for a permutation `f` of `dom F`, then `Sum F = Sum G`. -/
theorem th7 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {F G f : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hf : FUNCT_2.isPermutation f (RELAT_1.dom F))
    (hGeq : G = RELAT_1.comp f F) :
    RLVECT_1.Sum V F = RLVECT_1.Sum V G := by
  have hf_fn : FUNCT_1.isFunction f := hf.1.1.1
  have hdomG : RELAT_1.dom G = RELAT_1.dom F := by
    rw [hGeq]
    apply eq_of_sub
    · intro x hx
      have hxf := ((FUNCT_1.th11 hf_fn.2).mp hx).1
      rcases Classical.em (RELAT_1.dom F = ∅) with hFe | hFne
      · rw [hf.1.2.2 hFe, RELAT_1.th38.1] at hxf
        exact False.elim ((XBOOLE_0.empty_iff _).mp hxf)
      · rwa [hf.1.2.1 hFne] at hxf
    · intro x hx
      have hFne : RELAT_1.dom F ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
      have hxf : x ∈ RELAT_1.dom f := by rwa [hf.1.2.1 hFne]
      have hfx : FUNCT_1.apply f x ∈ RELAT_1.dom F := by
        rw [← hf.2.2]
        exact (FUNCT_1.def3 hf_fn.2).mpr ⟨x, hxf, rfl⟩
      exact (FUNCT_1.th11 hf_fn.2).mpr ⟨hxf, hfx⟩
  have hlen : FINSEQ_1.len F = FINSEQ_1.len G :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hF.1) (FINSEQ_1.len_isNatural hG.1)
      ((finseq_dom_eq_Seg hF.1).symm.trans (hdomG.symm.trans (finseq_dom_eq_Seg hG.1)))
  apply th6 hne hab hass h0 hF hG hf hlen
  intro i hi
  rw [hdomG] at hi
  have hFne : RELAT_1.dom F ≠ ∅ := fun h => (XBOOLE_0.empty_iff i).mp (h ▸ hi)
  have hif : i ∈ RELAT_1.dom f := by rwa [hf.1.2.1 hFne]
  rw [hGeq, FUNCT_1.th13 hf_fn.2 hF.1.1.2 hif]

-- ============================================================================
-- Finite Subset Sum: Sum(T) (RLVECT_2:Def2, Th8–Th18)
-- ============================================================================

/-- `RLVECT_2:Def2`: sum `SumSet V T` of a finite subset `T ⊆ V.carrier`. -/
noncomputable def SumSet (V : ALGSTR_0.AddLoopStr.{u}) (T : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : V.carrier ≠ ∅ ∧ T ∈ FINSUB_1.Fin V.carrier then
    SETWISEO.setwiseFold V.addF T (RELAT_1.id V.carrier) V.carrier V.carrier h.1 h.2
  else
    STRUCT_0.zero V.toZeroStr

theorem SumSet_eq_fold {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    {T : TarskiSet.{u}} (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V T = SETWISEO.setwiseFold V.addF T (RELAT_1.id V.carrier) V.carrier V.carrier hne hT := by
  unfold SumSet
  rw [dite_eq_left ⟨hne, hT⟩]

private theorem setwiseFold_mem_any {F X Y B f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hB : B ∈ FINSUB_1.Fin X)
    (hF : BINOP_1.isBinOp F Y) (hf : FUNCT_2.isFunctionOf f X Y) :
    SETWISEO.setwiseFold F B f X Y hY hB ∈ Y := by
  rcases Classical.em (B = ∅) with hBe | hBne
  · subst hBe
    unfold SETWISEO.setwiseFold
    have hnil : SETWISEO.elems (∅ : TarskiSet.{u}) ((FINSUB_1.def5 X ∅).mp hB).2 = [] := by
      have hspec := (Classical.choose_spec
        (SETWISEO.finite_has_nodup_list ((FINSUB_1.def5 X ∅).mp hB).2)).2
      cases h : SETWISEO.elems (∅ : TarskiSet.{u}) ((FINSUB_1.def5 X ∅).mp hB).2 with
      | nil => rfl
      | cons a _ =>
          have hmem : a ∈ (∅ : TarskiSet.{u}) := by
            have := (hspec a).mp
            unfold SETWISEO.elems at h
            rw [h] at this
            exact this List.mem_cons_self
          exact False.elim ((XBOOLE_0.empty_iff a).mp hmem)
    rw [hnil]
    change SETWISEO.finishFold F Y hY none ∈ Y
    unfold SETWISEO.finishFold
    by_cases hu : SETWISEO.isHavingAUnity F Y
    · rw [dite_eq_left hu]
      exact mem_of_isElem hY (SETWISEO.unity_isElement hu)
    · rw [dite_eq_right hu]
      exact Classical.choose_spec (XBOOLE_0.th7 hY)
  · exact SETWISEO.setwiseFold_mem hY hB hBne hF hf

theorem SumSet_isElement (V : ALGSTR_0.AddLoopStr.{u}) (T : TarskiSet.{u}) :
    STRUCT_0.isElement (SumSet V T) V.toOneSorted := by
  classical
  unfold SumSet
  split
  · next h =>
    exact mem_elem (setwiseFold_mem_any h.1 h.2 V.addF_binOp (FUNCT_2.id_isPermutation V.carrier).1)
  · exact V.zeroF_elem

/-- Characterization of `SumSet V T`: there exists a one-to-one FinSequence `F` of `V`
    with `rng F = T` and `SumSet V T = Sum V F`, and every such `F` gives `SumSet V T`. -/
theorem SumSet_def2 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {T : TarskiSet.{u}} (hT : T ∈ FINSUB_1.Fin V.carrier) :
    (∃ F, FINSEQ_1.isFinSequenceOf V.carrier F ∧ FUNCT_1.isOneToOne F ∧
      RELAT_1.rng F = T ∧ SumSet V T = RLVECT_1.Sum V F) ∧
    (∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = T → SumSet V T = RLVECT_1.Sum V F) := by
  have hTsub : T ⊆ V.carrier := ((FINSUB_1.def5 V.carrier T).mp hT).1
  have hTfin : FINSET_1.isFinite T := ((FINSUB_1.def5 V.carrier T).mp hT).2
  have hall : ∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = T → SumSet V T = RLVECT_1.Sum V F := by
    intro F hF hF11 hFrng
    rcases extend_finseq_to_omega hne hF with ⟨F', hF', hF'ag⟩
    have hdomF : RELAT_1.dom F ∈ FINSUB_1.Fin ORDINAL1.omega := by
      rw [finseq_dom_eq_Seg hF.1]
      exact Seg_mem_Fin_omega (FINSEQ_1.len_isNatural hF.1)
    rw [SumSet_eq_fold hne hT, Sum_eq_setwiseFold hne hab hass h0 hF hF' hF'ag hdomF]
    have hcomp : RELAT_1.restrict F' (RELAT_1.dom F) = RELAT_1.comp F (RELAT_1.id V.carrier) := by
      have hfn1 := FUNCT_1.restrict_isFunction hF'.1.1 (X := RELAT_1.dom F)
      have hfn2 := FUNCT_1.comp_isFunction hF.1.1 (FUNCT_1.id_isFunction V.carrier)
      have hdom1 : RELAT_1.dom (RELAT_1.restrict F' (RELAT_1.dom F)) = RELAT_1.dom F := by
        apply RELAT_1.th62
        rw [hF'.2.1 hne]
        exact ((FINSUB_1.def5 _ _).mp hdomF).1
      have hdom2 : RELAT_1.dom (RELAT_1.comp F (RELAT_1.id V.carrier)) = RELAT_1.dom F := by
        apply eq_of_sub
        · intro x hx; exact ((FUNCT_1.th11 hF.1.1.2).mp hx).1
        · intro x hx
          have hFx : FUNCT_1.apply F x ∈ V.carrier := finseq_apply_mem hF hx
          exact (FUNCT_1.th11 hF.1.1.2).mpr ⟨hx, (RELAT_1.th45 (X := V.carrier)).1.symm ▸ hFx⟩
      apply FUNCT_1.th2 hfn1 hfn2 (hdom1.trans hdom2.symm)
      intro x hx
      rw [hdom1] at hx
      have hFx : FUNCT_1.apply F x ∈ V.carrier := finseq_apply_mem hF hx
      rw [FUNCT_1.th49 hF'.1.1.2 hx, hF'ag x hx,
          FUNCT_1.th13 hF.1.1.2 (FUNCT_1.id_isFunction V.carrier).2 hx, FUNCT_1.th18 hFx]
    exact (SETWOP_2.th5 hne omega_ne_empty hne V.addF_binOp
      (FUNCT_2.id_isPermutation V.carrier).1 hF' hdomF hT
      (add_comm_binop hne hab) (add_assoc_binop hne hass)
      (Or.inr (add_has_unity hab h0))
      ⟨F, hF.1.1, rfl, hFrng, hF11, hcomp⟩).symm
  refine ⟨?_, hall⟩
  rcases FINSEQ_1.th56 hTfin with ⟨n, hn, heq⟩
  rcases (WELLORD2.are_equipotent_fun T (FINSEQ_1.Seg n)).mp heq with ⟨s, hs_fn, hs_11, hs_dom, hs_rng⟩
  let F := RELAT_1.converse s
  have hF_fn : FUNCT_1.isFunction F := converse_isFunction hs_fn hs_11
  have hF_11 : FUNCT_1.isOneToOne F := converse_isOneToOne hs_fn hs_11
  have hF_dom : RELAT_1.dom F = FINSEQ_1.Seg n := (RELAT_1.th20 (R := s)).1.symm.trans hs_rng
  have hF_rng : RELAT_1.rng F = T := (RELAT_1.th20 (R := s)).2.symm.trans hs_dom
  have hF_seq : FINSEQ_1.isFinSequenceOf V.carrier F :=
    ⟨⟨hF_fn, n, hn, hF_dom⟩, hF_rng ▸ hTsub⟩
  exact ⟨F, hF_seq, hF_11, hF_rng, hall F hF_seq hF_11 hF_rng⟩

/-- `RLVECT_2:8` (`Th8`): `SumSet V ∅ = 0.V`. -/
theorem th8 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V) :
    SumSet V (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr := by
  rw [SumSet_eq_fold hne (SETWISEO.empty_mem_Fin V.carrier)]
  have h1 := SETWISEO.th31 hne hne V.addF_binOp (FUNCT_2.id_isPermutation V.carrier).1
    (add_comm_binop hne hab) (add_assoc_binop hne hass) (add_has_unity hab h0)
  exact h1.trans (add_unity_eq_zero hab h0)

/-- `RLVECT_2:9`: `SumSet V {v} = v`. -/
theorem th9 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (_h0 : RLVECT_1.isRightZeroed V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    SumSet V (TARSKI.singleton v) = v := by
  rw [SumSet_eq_fold hne (SETWISEO.singleton_mem_Fin_aux hv)]
  have h1 := SETWISEO.th17 hne hne hv V.addF_binOp (FUNCT_2.id_isPermutation V.carrier).1
    (add_comm_binop hne hab) (add_assoc_binop hne hass)
  exact h1.trans (FUNCT_1.th18 hv)

/-- `RLVECT_2:12` (`Th12`): disjoint union `SumSet (T ∪ S) = SumSet T + SumSet S`. -/
theorem th12 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier)
    (hdisj : XBOOLE_0.misses T S) :
    SumSet V (T ∪ S) = ALGSTR_0.add V.toAddMagma (SumSet V T) (SumSet V S) := by
  rw [SumSet_eq_fold hne (SETWISEO.union_mem_Fin hT hS),
      SumSet_eq_fold hne hT, SumSet_eq_fold hne hS]
  exact SETWOP_2.th4 hne hne V.addF_binOp (FUNCT_2.id_isPermutation V.carrier).1
    hT hS (add_comm_binop hne hab) (add_assoc_binop hne hass)
    (Or.inr (add_has_unity hab h0)) hdisj

/-- `RLVECT_2:10`: for `v1 ≠ v2`, `SumSet {v1, v2} = v1 + v2`. -/
theorem th10 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2) :
    SumSet V (TARSKI.upair v1 v2) = ALGSTR_0.add V.toAddMagma v1 v2 := by
  have heq : TARSKI.upair v1 v2 = TARSKI.singleton v1 ∪ TARSKI.singleton v2 := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
  have hdisj : XBOOLE_0.misses (TARSKI.singleton v1) (TARSKI.singleton v2) := by
    apply eq_of_sub
    · intro x hx
      rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h1, h2⟩
      exact False.elim (h12 (((TARSKI.def1 v1 x).mp h1).symm.trans ((TARSKI.def1 v2 x).mp h2)))
    · intro x hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  rw [heq, th12 hne hab hass h0 (SETWISEO.singleton_mem_Fin_aux hv2)
        (SETWISEO.singleton_mem_Fin_aux hv1) hdisj,
      th9 hne hab hass h0 hv1, th9 hne hab hass h0 hv2]

/-- `RLVECT_2:11`: for distinct `v1, v2, v3`, `SumSet {v1, v2, v3} = (v1 + v2) + v3`. -/
theorem th11 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {v1 v2 v3 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (h12 : v1 ≠ v2) (h23 : v2 ≠ v3) (h13 : v1 ≠ v3) :
    SumSet V (TARSKI.upair v1 v2 ∪ TARSKI.singleton v3) =
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) v3 := by
  have h12_mem : TARSKI.upair v1 v2 ∈ FINSUB_1.Fin V.carrier := by
    have heq : TARSKI.upair v1 v2 = TARSKI.singleton v1 ∪ TARSKI.singleton v2 := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
    rw [heq]
    exact SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hv1) (SETWISEO.singleton_mem_Fin_aux hv2)
  have hdisj : XBOOLE_0.misses (TARSKI.upair v1 v2) (TARSKI.singleton v3) := by
    apply eq_of_sub
    · intro x hx
      rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h1, h2⟩
      have hx3 : x = v3 := (TARSKI.def1 v3 x).mp h2
      rcases (TARSKI.def2 v1 v2 x).mp h1 with hx1 | hx2
      · exact False.elim (h13 (hx1.symm.trans hx3))
      · exact False.elim (h23 (hx2.symm.trans hx3))
    · intro x hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  rw [th12 hne hab hass h0 (SETWISEO.singleton_mem_Fin_aux hv3) h12_mem hdisj,
      th10 hne hab hass h0 hv1 hv2 h12, th9 hne hab hass h0 hv3]

private theorem misses_of_forall {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A → x ∈ B → False) : XBOOLE_0.misses A B := by
  apply eq_of_sub
  · intro x hx
    rcases (XBOOLE_0.def4 A B x).mp hx with ⟨h1, h2⟩
    exact False.elim (h x h1 h2)
  · intro x hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

private theorem add_sub_cancel {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a V.toOneSorted) (hb : STRUCT_0.isElement b V.toOneSorted) :
    ALGSTR_0.sub V (ALGSTR_0.add V.toAddMagma a b) b = a := by
  change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma a b) (ALGSTR_0.neg V b) = a
  rw [hass a b (ALGSTR_0.neg V b) ha hb (ALGSTR_0.neg_isElement V b)]
  change ALGSTR_0.add V.toAddMagma a (ALGSTR_0.sub V b b) = a
  rw [RLVECT_1.th15 hass h0 hrc hb, h0 a ha]

private theorem sub_sub_self {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a V.toOneSorted) (hb : STRUCT_0.isElement b V.toOneSorted) :
    ALGSTR_0.sub V a (ALGSTR_0.sub V a b) = b := by
  change ALGSTR_0.add V.toAddMagma a (ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma a (ALGSTR_0.neg V b))) = b
  have hnb := ALGSTR_0.neg_isElement V b
  have hna := ALGSTR_0.neg_isElement V a
  rw [RLVECT_1.th31 hab hass h0 hrc ha hnb]
  change ALGSTR_0.add V.toAddMagma a (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V a) (ALGSTR_0.neg V (ALGSTR_0.neg V b))) = b
  rw [RLVECT_1.th17 hass h0 hrc hb,
      ← hass a (ALGSTR_0.neg V a) b ha hna hb]
  change ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V a a) b = b
  rw [RLVECT_1.th15 hass h0 hrc ha,
      hab (STRUCT_0.zero V.toZeroStr) b V.zeroF_elem hb,
      h0 b hb]

private theorem sub_Fin_mem {X A B : TarskiSet.{u}}
    (hB : B ∈ FINSUB_1.Fin X) (hAB : A ⊆ B) : A ∈ FINSUB_1.Fin X := by
  have ⟨hBX, hBfin⟩ := (FINSUB_1.def5 X B).mp hB
  exact (FINSUB_1.def5 X A).mpr ⟨fun x hx => hBX x (hAB x hx), FINSET_1.th1 hAB hBfin⟩

/-- `RLVECT_2:16` (`Th16`): `SumSet (T \ S) = SumSet T - SumSet (T ∩ S)`. -/
theorem th16 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {S T : TarskiSet.{u}} (_hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (T \ S) = ALGSTR_0.sub V (SumSet V T) (SumSet V (T ∩ S)) := by
  have hTS : T \ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hTiS : T ∩ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th17
  have hunion : (T \ S) ∪ (T ∩ S) = T := by
    rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th51
  have hdisj : XBOOLE_0.misses (T \ S) (T ∩ S) :=
    misses_of_forall fun x h1 h2 => ((XBOOLE_0.def5 T S x).mp h1).2 ((XBOOLE_0.def4 T S x).mp h2).2
  have hsum : SumSet V T = ALGSTR_0.add V.toAddMagma (SumSet V (T \ S)) (SumSet V (T ∩ S)) := by
    have h1 := th12 hne hab hass h0 hTiS hTS hdisj
    rwa [hunion] at h1
  rw [hsum]
  exact (add_sub_cancel hass h0 hrc (SumSet_isElement V (T \ S)) (SumSet_isElement V (T ∩ S))).symm

/-- `RLVECT_2:13` (`Th13`): `SumSet (T ∪ S) = SumSet T + SumSet S - SumSet (T ∩ S)`. -/
theorem th13 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (T ∪ S) =
      ALGSTR_0.sub V (ALGSTR_0.add V.toAddMagma (SumSet V T) (SumSet V S)) (SumSet V (T ∩ S)) := by
  have hTS : T \ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hunion : (T \ S) ∪ S = T ∪ S := by
    rw [XBOOLE_0.union_comm, XBOOLE_1.th39, XBOOLE_0.union_comm]
  have h1 : SumSet V (T ∪ S) = ALGSTR_0.add V.toAddMagma (SumSet V (T \ S)) (SumSet V S) := by
    have h1' := th12 hne hab hass h0 hS hTS XBOOLE_1.th79
    rwa [hunion] at h1'
  rw [h1, th16 hne hab hass h0 hrc hS hT]
  have eT := SumSet_isElement V T
  have eS := SumSet_isElement V S
  have enI := ALGSTR_0.neg_isElement V (SumSet V (T ∩ S))
  change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (SumSet V T) (ALGSTR_0.neg V (SumSet V (T ∩ S)))) (SumSet V S) =
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (SumSet V T) (SumSet V S)) (ALGSTR_0.neg V (SumSet V (T ∩ S)))
  rw [hass _ _ _ eT enI eS, hab _ _ enI eS, ← hass _ _ _ eT eS enI]

/-- `RLVECT_2:14`: `SumSet (T ∩ S) = SumSet T + SumSet S - SumSet (T ∪ S)`. -/
theorem th14 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (T ∩ S) =
      ALGSTR_0.sub V (ALGSTR_0.add V.toAddMagma (SumSet V T) (SumSet V S)) (SumSet V (T ∪ S)) := by
  have h13 := th13 hne hab hass h0 hrc hS hT
  have eTS := ALGSTR_0.add_isElement V.toAddMagma (SumSet_isElement V T) (SumSet_isElement V S)
  have eI := SumSet_isElement V (T ∩ S)
  rw [h13]
  exact (sub_sub_self hab hass h0 hrc eTS eI).symm

/-- `RLVECT_2:15` (`Th15`): `SumSet (T \ S) = SumSet (T ∪ S) - SumSet S`. -/
theorem th15 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (T \ S) = ALGSTR_0.sub V (SumSet V (T ∪ S)) (SumSet V S) := by
  have hTS : T \ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hunion : (T \ S) ∪ S = T ∪ S := by
    rw [XBOOLE_0.union_comm, XBOOLE_1.th39, XBOOLE_0.union_comm]
  have h1 : SumSet V (T ∪ S) = ALGSTR_0.add V.toAddMagma (SumSet V (T \ S)) (SumSet V S) := by
    have h1' := th12 hne hab hass h0 hS hTS XBOOLE_1.th79
    rwa [hunion] at h1'
  rw [h1]
  exact (add_sub_cancel hass h0 hrc (SumSet_isElement V (T \ S)) (SumSet_isElement V S)).symm

/-- `RLVECT_2:18`: `SumSet (T \+\ S) = SumSet (T \ S) + SumSet (S \ T)`. -/
theorem th18 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (XBOOLE_0.symmdiff T S) =
      ALGSTR_0.add V.toAddMagma (SumSet V (T \ S)) (SumSet V (S \ T)) := by
  have hTS : T \ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hST : S \ T ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hS XBOOLE_1.th36
  exact th12 hne hab hass h0 hST hTS XBOOLE_1.th82

/-- `RLVECT_2:17`: `SumSet (T \+\ S) = SumSet (T ∪ S) - SumSet (T ∩ S)`. -/
theorem th17 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {S T : TarskiSet.{u}} (hS : S ∈ FINSUB_1.Fin V.carrier) (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SumSet V (XBOOLE_0.symmdiff T S) =
      ALGSTR_0.sub V (SumSet V (T ∪ S)) (SumSet V (T ∩ S)) := by
  have hU : T ∪ S ∈ FINSUB_1.Fin V.carrier := SETWISEO.union_mem_Fin hT hS
  have hI : T ∩ S ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th17
  have hsd : XBOOLE_0.symmdiff T S = (T ∪ S) \ (T ∩ S) := XBOOLE_1.th101
  have hUI : (T ∪ S) ∩ (T ∩ S) = T ∩ S := by
    rw [XBOOLE_0.inter_comm]
    apply XBOOLE_1.th28
    intro x hx
    exact (XBOOLE_0.def3 T S x).mpr (Or.inl ((XBOOLE_0.def4 T S x).mp hx).1)
  rw [hsd, th16 hne hab hass h0 hrc hI hU, hUI]

-- ============================================================================
-- Linear Combinations: Definitions, Carrier, ZeroLC, SumLC (RLVECT_2:19–36)
-- ============================================================================

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_mem_REAL)

/-- `RLVECT_2:Def3`: `L` is a linear combination of `V` iff `L : V.carrier → ℝ`
    and there exists a finite subset `T ⊆ V.carrier` outside which `L.v = 0`. -/
def isLinearCombination (V : STRUCT_0.ZeroStr.{u}) (L : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf L V.carrier NUMBERS.REAL ∧
  ∃ T, T ∈ FINSUB_1.Fin V.carrier ∧ ∀ v, v ∈ V.carrier → v ∉ T → FUNCT_1.apply L v = (∅ : TarskiSet.{u})

/-- `RLVECT_2:Def4` (redefine): `Carrier V L = {v ∈ V.carrier | L.v ≠ 0}`. -/
noncomputable def Carrier (V : STRUCT_0.OneSorted.{u}) (L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier (fun v => FUNCT_1.apply L v ≠ (∅ : TarskiSet.{u})))

theorem mem_Carrier_iff {V : STRUCT_0.OneSorted.{u}} {L v : TarskiSet.{u}} :
    v ∈ Carrier V L ↔ v ∈ V.carrier ∧ FUNCT_1.apply L v ≠ (∅ : TarskiSet.{u}) :=
  Classical.choose_spec (XBOOLE_0.sch_separation V.carrier (fun v => FUNCT_1.apply L v ≠ (∅ : TarskiSet.{u}))) v

theorem Carrier_subset (V : STRUCT_0.OneSorted.{u}) (L : TarskiSet.{u}) :
    Carrier V L ⊆ V.carrier :=
  fun _ hv => (mem_Carrier_iff.mp hv).1

theorem Carrier_mem_Fin {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    Carrier V.toOneSorted L ∈ FINSUB_1.Fin V.carrier := by
  rcases hL.2 with ⟨T, hT, hTout⟩
  apply sub_Fin_mem hT
  intro v hv
  have ⟨hvV, hne0⟩ := mem_Carrier_iff.mp hv
  exact Classical.byContradiction fun hnv => hne0 (hTout v hvV hnv)

/-- `RLVECT_2:19`: `L.v = 0 ↔ v ∉ Carrier(L)`. -/
theorem th19 {V : STRUCT_0.OneSorted.{u}} {L v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply L v = (∅ : TarskiSet.{u}) ↔ v ∉ Carrier V L := by
  rw [mem_Carrier_iff]
  constructor
  · intro h0 ⟨_, hne⟩; exact hne h0
  · intro hnot; exact Classical.byContradiction fun hne => hnot ⟨hv, hne⟩

/-- `RLVECT_2:Def5`: `ZeroLC(V)` — the constant-zero linear combination on `V`. -/
noncomputable def ZeroLC (V : STRUCT_0.OneSorted.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo V.carrier (∅ : TarskiSet.{u})

theorem ZeroLC_isFunctionOf (V : STRUCT_0.OneSorted.{u}) :
    FUNCT_2.isFunctionOf (ZeroLC V) V.carrier NUMBERS.REAL := by
  have hfn := FUNCOP_1.mapsTo_isFunction V.carrier (∅ : TarskiSet.{u})
  have hdom : RELAT_1.dom (ZeroLC V) = V.carrier := (FUNCOP_1.th13 V.carrier (∅ : TarskiSet.{u})).1
  have hrel : RELSET_1.isRelationOf (ZeroLC V) V.carrier NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := by rw [← hdom]; exact (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy0 : y = (∅ : TarskiSet.{u}) := by
      have happ := FUNCOP_1.th7 hx (z := (∅ : TarskiSet.{u}))
      have hpair := FUNCT_1.def2.1 (hdom.symm ▸ hx)
      exact (hfn.2 x y _ hz hpair).trans happ
    rw [hy0]
    exact ZFMISC_1.th87.mpr ⟨hx, zero_mem_REAL⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩

/-- `RLVECT_2:20` (`Th20`): `ZeroLC(V).v = 0` for `v ∈ V.carrier`. -/
theorem th20 {V : STRUCT_0.OneSorted.{u}} {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply (ZeroLC V) v = (∅ : TarskiSet.{u}) :=
  FUNCOP_1.th7 hv

theorem Carrier_ZeroLC (V : STRUCT_0.OneSorted.{u}) :
    Carrier V (ZeroLC V) = (∅ : TarskiSet.{u}) := by
  apply eq_of_sub
  · intro v hv
    have ⟨hvV, hne⟩ := mem_Carrier_iff.mp hv
    exact False.elim (hne (th20 hvV))
  · intro v hv; exact False.elim ((XBOOLE_0.empty_iff v).mp hv)

theorem ZeroLC_isLinearCombination (V : STRUCT_0.ZeroStr.{u}) :
    isLinearCombination V (ZeroLC V.toOneSorted) :=
  ⟨ZeroLC_isFunctionOf V.toOneSorted, ∅, SETWISEO.empty_mem_Fin V.carrier,
   fun _ hv _ => th20 hv⟩

/-- `RLVECT_2:Def6`: `L` is a linear combination of `A` iff `Carrier(L) ⊆ A`. -/
def isLinearCombinationOf (V : STRUCT_0.ZeroStr.{u}) (A L : TarskiSet.{u}) : Prop :=
  isLinearCombination V L ∧ Carrier V.toOneSorted L ⊆ A

/-- `RLVECT_2:21`: `A ⊆ B → isLinearCombinationOf V A L → isLinearCombinationOf V B L`. -/
theorem th21 {V : STRUCT_0.ZeroStr.{u}} {A B L : TarskiSet.{u}}
    (hAB : A ⊆ B) (hL : isLinearCombinationOf V A L) :
    isLinearCombinationOf V B L :=
  ⟨hL.1, fun x hx => hAB x (hL.2 x hx)⟩

/-- `RLVECT_2:22` (`Th22`): `ZeroLC(V)` is a linear combination of any `A`. -/
theorem th22 (V : STRUCT_0.ZeroStr.{u}) (A : TarskiSet.{u}) :
    isLinearCombinationOf V A (ZeroLC V.toOneSorted) :=
  ⟨ZeroLC_isLinearCombination V, fun x hx => by
    rw [Carrier_ZeroLC] at hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

/-- Extensionality for linear combinations (`RLVECT_2:Def9` compatibility). -/
theorem lc_ext {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2)
    (h : ∀ v, v ∈ V.carrier → FUNCT_1.apply L1 v = FUNCT_1.apply L2 v) :
    L1 = L2 := by
  apply FUNCT_1.th2 hL1.1.1.1 hL2.1.1.1
  · rw [hL1.1.2.1 REAL_ne_empty, hL2.1.2.1 REAL_ne_empty]
  · intro x hx
    rw [hL1.1.2.1 REAL_ne_empty] at hx
    exact h x hx

/-- `RLVECT_2:23` (`Th23`): every linear combination of `∅` equals `ZeroLC(V)`. -/
theorem th23 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombinationOf V (∅ : TarskiSet.{u}) L) :
    L = ZeroLC V.toOneSorted := by
  apply lc_ext hL.1 (ZeroLC_isLinearCombination V)
  intro v hv
  rw [th20 hv]
  exact (th19 hv).mpr fun hmem => (XBOOLE_0.empty_iff v).mp (hL.2 v hmem)

-- ============================================================================
-- f (#) F and Sum(L) (RLVECT_2:Def7, Th24–Th36)
-- ============================================================================

/-- `RLVECT_2:Def7`: `f (#) F` — FinSequence with `(f (#) F).i = f.(F.i) * F.i`. -/
noncomputable def lcApply (V : RLVECT_1.RLSStruct.{u}) (f F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom F)
    (fun i => RLVECT_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i)))

theorem lcApply_spec (V : RLVECT_1.RLSStruct.{u}) (f F : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcApply V f F) ∧
    RELAT_1.dom (lcApply V f F) = RELAT_1.dom F ∧
    ∀ i, i ∈ RELAT_1.dom F →
      FUNCT_1.apply (lcApply V f F) i =
        RLVECT_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom F)
    (fun i => RLVECT_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i)))

theorem lcApply_isFinSequenceOf {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ ∅)
    {f F : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f V.carrier NUMBERS.REAL)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    FINSEQ_1.isFinSequenceOf V.carrier (lcApply V f F) ∧
    FINSEQ_1.len (lcApply V f F) = FINSEQ_1.len F := by
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f F
  have hseq : FINSEQ_1.isFinSequence (lcApply V f F) :=
    ⟨hfn, FINSEQ_1.len F, FINSEQ_1.len_isNatural hF.1, hdom.trans (finseq_dom_eq_Seg hF.1)⟩
  have hrng : RELAT_1.rng (lcApply V f F) ⊆ V.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨i, hi, rfl⟩
    rw [hdom] at hi
    rw [happ i hi]
    have hFi : FUNCT_1.apply F i ∈ V.carrier := finseq_apply_mem hF hi
    have hfFi : FUNCT_1.apply f (FUNCT_1.apply F i) ∈ NUMBERS.REAL := FUNCT_2.th5 hf REAL_ne_empty hFi
    exact elem_mem hne (RLVECT_1.smul_isElement V ((XREAL_0.def1 _).mpr hfFi) (mem_elem hFi))
  have hlen : FINSEQ_1.len (lcApply V f F) = FINSEQ_1.len F :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hseq) (FINSEQ_1.len_isNatural hF.1)
      ((finseq_dom_eq_Seg hseq).symm.trans (hdom.trans (finseq_dom_eq_Seg hF.1)))
  exact ⟨⟨hseq, hrng⟩, hlen⟩

/-- `RLVECT_2:24` (`Th24`): `i ∈ dom F → (f (#) F).i = f.(F.i) * F.i`. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} {f F i v : TarskiSet.{u}}
    (hi : i ∈ RELAT_1.dom F) (hv : v = FUNCT_1.apply F i) :
    FUNCT_1.apply (lcApply V f F) i = RLVECT_1.smul V (FUNCT_1.apply f v) v := by
  rw [(lcApply_spec V f F).2.2 i hi, hv]

/-- `RLVECT_2:25`: `f (#) <*> = <*>`. -/
theorem th25 (V : RLVECT_1.RLSStruct.{u}) (f : TarskiSet.{u}) :
    lcApply V f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have ⟨hfn, hdom, _⟩ := lcApply_spec V f (∅ : TarskiSet.{u})
  rw [RELAT_1.th38.1] at hdom
  apply eq_of_sub
  · intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ RELAT_1.dom (lcApply V f ∅) := (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    rw [hdom] at hx
    exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  · intro z hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)

/-- `RLVECT_2:26` (`Th26`): `f (#) <* v *> = <* f.v * v *>`. -/
theorem th26 (V : RLVECT_1.RLSStruct.{u}) (f v : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.singletonSeq v) =
      FINSEQ_1.singletonSeq (RLVECT_1.smul V (FUNCT_1.apply f v) v) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence v
  have ⟨hlen, hv1⟩ := (FINSEQ_1.th40 hs).mp rfl
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f (FINSEQ_1.singletonSeq v)
  have hseq : FINSEQ_1.isFinSequence (lcApply V f (FINSEQ_1.singletonSeq v)) :=
    ⟨hfn, FUNCT_3.one, one_isNat, hdom.trans ((finseq_dom_eq_Seg hs).trans (by rw [hlen]))⟩
  have hlen' : FINSEQ_1.len (lcApply V f (FINSEQ_1.singletonSeq v)) = FUNCT_3.one :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hseq) one_isNat
      ((finseq_dom_eq_Seg hseq).symm.trans (hdom.trans ((finseq_dom_eq_Seg hs).trans (by rw [hlen]))))
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq v) := by
    rw [finseq_dom_eq_Seg hs, hlen, FINSEQ_1.th2.1]
    exact (TARSKI.def1 _ _).mpr rfl
  exact (FINSEQ_1.th40 hseq).mpr ⟨hlen', by rw [happ FUNCT_3.one h1dom, hv1]⟩

/-- `RLVECT_2:27` (`Th27`): `f (#) <* v1, v2 *> = <* f.v1 * v1, f.v2 * v2 *>`. -/
theorem th27 (V : RLVECT_1.RLSStruct.{u}) (f v1 v2 : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.pairSeq v1 v2) =
      FINSEQ_1.pairSeq (RLVECT_1.smul V (FUNCT_1.apply f v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply f v2) v2) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence v1 v2
  have ⟨hlen, hv1, hv2⟩ := (FINSEQ_1.th44 hp).mp rfl
  have h2n : ORDINAL1.isNatural CARD_1.num2 :=
    ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural zero_isNat)
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f (FINSEQ_1.pairSeq v1 v2)
  have hseq : FINSEQ_1.isFinSequence (lcApply V f (FINSEQ_1.pairSeq v1 v2)) :=
    ⟨hfn, CARD_1.num2, h2n, hdom.trans ((finseq_dom_eq_Seg hp).trans (by rw [hlen]))⟩
  have hlen' : FINSEQ_1.len (lcApply V f (FINSEQ_1.pairSeq v1 v2)) = CARD_1.num2 :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hseq) h2n
      ((finseq_dom_eq_Seg hseq).symm.trans (hdom.trans ((finseq_dom_eq_Seg hp).trans (by rw [hlen]))))
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq v1 v2) := by
    rw [finseq_dom_eq_Seg hp, hlen, FINSEQ_1.th2.2]
    exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2dom : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq v1 v2) := by
    rw [finseq_dom_eq_Seg hp, hlen, FINSEQ_1.th2.2]
    exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  exact (FINSEQ_1.th44 hseq).mpr
    ⟨hlen', by rw [happ _ h1dom, hv1], by rw [happ _ h2dom, hv2]⟩

/-- `RLVECT_2:28`: `f (#) <* v1, v2, v3 *> = <* f.v1 * v1, f.v2 * v2, f.v3 * v3 *>`. -/
theorem th28 (V : RLVECT_1.RLSStruct.{u}) (f v1 v2 v3 : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3) =
      FINSEQ_1.tripleSeq (RLVECT_1.smul V (FUNCT_1.apply f v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply f v2) v2)
        (RLVECT_1.smul V (FUNCT_1.apply f v3) v3) := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence v1 v2 v3
  have ⟨hlen, hv1, hv2, hv3⟩ := (FINSEQ_1.th45 ht).mp rfl
  have h2n : ORDINAL1.isNatural CARD_1.num2 :=
    ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural zero_isNat)
  have h3n : ORDINAL1.isNatural CARD_1.num3 := ORDINAL1.succ_isNatural h2n
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f (FINSEQ_1.tripleSeq v1 v2 v3)
  have hseq : FINSEQ_1.isFinSequence (lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3)) :=
    ⟨hfn, CARD_1.num3, h3n, hdom.trans ((finseq_dom_eq_Seg ht).trans (by rw [hlen]))⟩
  have hlen' : FINSEQ_1.len (lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3)) = CARD_1.num3 :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hseq) h3n
      ((finseq_dom_eq_Seg hseq).symm.trans (hdom.trans ((finseq_dom_eq_Seg ht).trans (by rw [hlen]))))
  have h2le3 : CARD_1.num2 ≤ᵉ CARD_1.num3 := by
    change CARD_1.num2 ≤ᵉ ORDINAL1.succ CARD_1.num2
    rw [NAT_1.th38 h2n]
    exact NAT_1.th11 h2n one_isNat
  have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
    have h1e : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num2 := by
      rw [FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    exact ((FINSEQ_1.def1 CARD_1.num2 _).mp h1e).2.2
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    exact (FINSEQ_1.th5 h2n h3n).mp h2le3 _ (by rw [FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl))
  have h2dom : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    exact (FINSEQ_1.th5 h2n h3n).mp h2le3 _ (by rw [FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl))
  have h3dom : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    refine (FINSEQ_1.def1 CARD_1.num3 CARD_1.num3).mpr ⟨nat_mem_omega h3n, ?_,
      XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h3n))⟩
    exact XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal)
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h2n))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h3n)) h1le2 h2le3
  exact (FINSEQ_1.th45 hseq).mpr
    ⟨hlen', by rw [happ _ h1dom, hv1], by rw [happ _ h2dom, hv2], by rw [happ _ h3dom, hv3]⟩

-- ============================================================================
-- SumLC (Sum of a Linear Combination) & th29–th36
-- ============================================================================

noncomputable def lcTermFn (V : RLVECT_1.RLSStruct.{u}) (L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun v => RLVECT_1.smul V (FUNCT_1.apply L v) v))

private theorem lcTermFn_spec (V : RLVECT_1.RLSStruct.{u}) (L : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcTermFn V L) ∧
    RELAT_1.dom (lcTermFn V L) = V.carrier ∧
    ∀ v, v ∈ V.carrier →
      FUNCT_1.apply (lcTermFn V L) v = RLVECT_1.smul V (FUNCT_1.apply L v) v :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun v => RLVECT_1.smul V (FUNCT_1.apply L v) v))

private theorem lcTermFn_isFunctionOf {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ ∅)
    {L : TarskiSet.{u}} (hL : FUNCT_2.isFunctionOf L V.carrier NUMBERS.REAL) :
    FUNCT_2.isFunctionOf (lcTermFn V L) V.carrier V.carrier := by
  have ⟨hfn, hdom, happ⟩ := lcTermFn_spec V L
  have hrel : RELSET_1.isRelationOf (lcTermFn V L) V.carrier V.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := by rw [← hdom]; exact (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy : y = RLVECT_1.smul V (FUNCT_1.apply L x) x :=
      (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    have hLx : FUNCT_1.apply L x ∈ NUMBERS.REAL := FUNCT_2.th5 hL REAL_ne_empty hx
    exact ZFMISC_1.th87.mpr ⟨hx,
      elem_mem hne (RLVECT_1.smul_isElement V ((XREAL_0.def1 _).mpr hLx) (mem_elem hx))⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hne⟩

/-- `RLVECT_2:Def8`: sum `SumLC V L` of a linear combination `L` of `V`. -/
noncomputable def SumLC (V : RLVECT_1.RLSStruct.{u}) (L : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : V.carrier ≠ ∅ ∧ Carrier V.toOneSorted L ∈ FINSUB_1.Fin V.carrier then
    SETWISEO.setwiseFold V.addF (Carrier V.toOneSorted L) (lcTermFn V L) V.carrier V.carrier h.1 h.2
  else
    STRUCT_0.zero V.toZeroStr

theorem SumLC_eq_fold {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ ∅)
    {L : TarskiSet.{u}} (hC : Carrier V.toOneSorted L ∈ FINSUB_1.Fin V.carrier) :
    SumLC V L =
      SETWISEO.setwiseFold V.addF (Carrier V.toOneSorted L) (lcTermFn V L) V.carrier V.carrier hne hC := by
  unfold SumLC
  rw [dite_eq_left ⟨hne, hC⟩]

theorem SumLC_isElement {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ ∅)
    {L : TarskiSet.{u}} (hL : isLinearCombination V.toZeroStr L) :
    STRUCT_0.isElement (SumLC V L) V.toOneSorted := by
  rw [SumLC_eq_fold hne (Carrier_mem_Fin hL)]
  exact mem_elem (setwiseFold_mem_any hne (Carrier_mem_Fin hL) V.addF_binOp
    (lcTermFn_isFunctionOf hne hL.1))

/-- Characterization of `SumLC V L` (`RLVECT_2:Def8`): existence and uniqueness via
    one-to-one FinSequences `F` with `rng F = Carrier(L)`. -/
theorem SumLC_def8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L : TarskiSet.{u}} (hL : isLinearCombination V.toZeroStr L) :
    (∃ F, FINSEQ_1.isFinSequenceOf V.carrier F ∧ FUNCT_1.isOneToOne F ∧
      RELAT_1.rng F = Carrier V.toOneSorted L ∧
      SumLC V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F)) ∧
    (∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = Carrier V.toOneSorted L →
      SumLC V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F)) := by
  have hne := hV.1
  have hab := hV.2.1
  have hass := hV.2.2.1
  have h0 := hV.2.2.2.1
  have hC := Carrier_mem_Fin hL
  have hTfn := lcTermFn_isFunctionOf hne hL.1
  have hall : ∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = Carrier V.toOneSorted L →
      SumLC V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F) := by
    intro F hF hF11 hFrng
    have ⟨hlcF, _⟩ := lcApply_isFinSequenceOf hne hL.1 hF
    rcases extend_finseq_to_omega hne hlcF with ⟨G', hG', hG'ag⟩
    have hdomG : RELAT_1.dom (lcApply V L F) ∈ FINSUB_1.Fin ORDINAL1.omega := by
      rw [finseq_dom_eq_Seg hlcF.1]
      exact Seg_mem_Fin_omega (FINSEQ_1.len_isNatural hlcF.1)
    have hdomEq : RELAT_1.dom (lcApply V L F) = RELAT_1.dom F := (lcApply_spec V L F).2.1
    rw [SumLC_eq_fold hne hC, Sum_eq_setwiseFold hne hab hass h0 hlcF hG' hG'ag hdomG]
    have hcomp : RELAT_1.restrict G' (RELAT_1.dom (lcApply V L F)) = RELAT_1.comp F (lcTermFn V L) := by
      have hfn1 := FUNCT_1.restrict_isFunction hG'.1.1 (X := RELAT_1.dom (lcApply V L F))
      have hfn2 := FUNCT_1.comp_isFunction hF.1.1 hTfn.1.1
      have hdom1 : RELAT_1.dom (RELAT_1.restrict G' (RELAT_1.dom (lcApply V L F))) = RELAT_1.dom F := by
        rw [hdomEq]
        apply RELAT_1.th62
        rw [hG'.2.1 hne, ← hdomEq]
        exact ((FINSUB_1.def5 _ _).mp hdomG).1
      have hdom2 : RELAT_1.dom (RELAT_1.comp F (lcTermFn V L)) = RELAT_1.dom F := by
        apply eq_of_sub
        · intro x hx; exact ((FUNCT_1.th11 hF.1.1.2).mp hx).1
        · intro x hx
          have hFx : FUNCT_1.apply F x ∈ V.carrier := finseq_apply_mem hF hx
          exact (FUNCT_1.th11 hF.1.1.2).mpr ⟨hx, (lcTermFn_spec V L).2.1.symm ▸ hFx⟩
      apply FUNCT_1.th2 hfn1 hfn2 (hdom1.trans hdom2.symm)
      intro x hx
      rw [hdom1] at hx
      have hxG : x ∈ RELAT_1.dom (lcApply V L F) := hdomEq.symm ▸ hx
      have hFx : FUNCT_1.apply F x ∈ V.carrier := finseq_apply_mem hF hx
      rw [FUNCT_1.th49 hG'.1.1.2 hxG, hG'ag x hxG, (lcApply_spec V L F).2.2 x hx,
          FUNCT_1.th13 hF.1.1.2 hTfn.1.1.2 hx, (lcTermFn_spec V L).2.2 _ hFx]
    exact (SETWOP_2.th5 hne omega_ne_empty hne V.addF_binOp hTfn hG' hdomG hC
      (add_comm_binop hne hab) (add_assoc_binop hne hass)
      (Or.inr (add_has_unity hab h0))
      ⟨F, hF.1.1, hdomEq.symm, hFrng, hF11, hcomp⟩).symm
  refine ⟨?_, hall⟩
  rcases FINSEQ_1.th56 ((FINSUB_1.def5 _ _).mp hC).2 with ⟨n, hn, heq⟩
  rcases (WELLORD2.are_equipotent_fun (Carrier V.toOneSorted L) (FINSEQ_1.Seg n)).mp heq with
    ⟨s, hs_fn, hs_11, hs_dom, hs_rng⟩
  let F := RELAT_1.converse s
  have hF_fn : FUNCT_1.isFunction F := converse_isFunction hs_fn hs_11
  have hF_11 : FUNCT_1.isOneToOne F := converse_isOneToOne hs_fn hs_11
  have hF_dom : RELAT_1.dom F = FINSEQ_1.Seg n := (RELAT_1.th20 (R := s)).1.symm.trans hs_rng
  have hF_rng : RELAT_1.rng F = Carrier V.toOneSorted L := (RELAT_1.th20 (R := s)).2.symm.trans hs_dom
  have hF_seq : FINSEQ_1.isFinSequenceOf V.carrier F :=
    ⟨⟨hF_fn, n, hn, hF_dom⟩, hF_rng ▸ Carrier_subset V.toOneSorted L⟩
  exact ⟨F, hF_seq, hF_11, hF_rng, hall F hF_seq hF_11 hF_rng⟩

/-- Helper: `SumLC V L` equals `setwiseFold` over ANY finite `T ⊇ Carrier(L)`. -/
theorem SumLC_eq_fold_superset {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L T : TarskiSet.{u}} (hL : isLinearCombination V.toZeroStr L)
    (hT : T ∈ FINSUB_1.Fin V.carrier) (hsub : Carrier V.toOneSorted L ⊆ T) :
    SumLC V L = SETWISEO.setwiseFold V.addF T (lcTermFn V L) V.carrier V.carrier hV.1 hT := by
  have hne := hV.1
  have hab := hV.2.1
  have hass := hV.2.2.1
  have h0 := hV.2.2.2.1
  have hC := Carrier_mem_Fin hL
  have hTfn := lcTermFn_isFunctionOf hne hL.1
  have hD : T \ Carrier V.toOneSorted L ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hunion : Carrier V.toOneSorted L ∪ (T \ Carrier V.toOneSorted L) = T := by
    rw [XBOOLE_1.th39]; exact XBOOLE_1.th12 hsub
  have hdisj : XBOOLE_0.misses (Carrier V.toOneSorted L) (T \ Carrier V.toOneSorted L) :=
    XBOOLE_0.misses_symm XBOOLE_1.th79
  have hDzero : SETWISEO.setwiseFold V.addF (T \ Carrier V.toOneSorted L) (lcTermFn V L)
      V.carrier V.carrier hne hD = STRUCT_0.zero V.toZeroStr := by
    rcases Classical.em (T \ Carrier V.toOneSorted L = ∅) with hDe | hDne
    · have h1 := setwiseFold_congr_set (F := V.addF) (f := lcTermFn V L) hne hD
        (SETWISEO.empty_mem_Fin V.carrier) hDe
      rw [h1]
      exact (SETWISEO.th31 hne hne V.addF_binOp hTfn
        (add_comm_binop hne hab) (add_assoc_binop hne hass) (add_has_unity hab h0)).trans
        (add_unity_eq_zero hab h0)
    · apply SETWOP_2.th8 hne hne V.addF_binOp hTfn hD
        (add_comm_binop hne hab) (add_assoc_binop hne hass) (add_has_unity hab h0)
        (add_unity_eq_zero hab h0).symm
      apply eq_of_sub
      · intro y hy
        rcases (FUNCT_1.def6 hTfn.1.1.2).mp hy with ⟨x, _, hxD, rfl⟩
        have ⟨hxT, hxnotC⟩ := (XBOOLE_0.def5 T (Carrier V.toOneSorted L) x).mp hxD
        have hxV : x ∈ V.carrier := ((FINSUB_1.def5 V.carrier T).mp hT).1 x hxT
        rw [(lcTermFn_spec V L).2.2 x hxV, (th19 hxV).mpr hxnotC,
            RLVECT_1.th10 hV zero_isReal (mem_elem hxV) (Or.inl rfl)]
        exact (TARSKI.def1 _ _).mpr rfl
      · intro y hy
        rw [(TARSKI.def1 _ y).mp hy]
        rcases XBOOLE_0.th7 hDne with ⟨x, hxD⟩
        have ⟨hxT, hxnotC⟩ := (XBOOLE_0.def5 T (Carrier V.toOneSorted L) x).mp hxD
        have hxV : x ∈ V.carrier := ((FINSUB_1.def5 V.carrier T).mp hT).1 x hxT
        refine (FUNCT_1.def6 hTfn.1.1.2).mpr
          ⟨x, (lcTermFn_spec V L).2.1.symm ▸ hxV, hxD, ?_⟩
        rw [(lcTermFn_spec V L).2.2 x hxV, (th19 hxV).mpr hxnotC]
        exact (RLVECT_1.th10 hV zero_isReal (mem_elem hxV) (Or.inl rfl)).symm
  have hfold := SETWOP_2.th4 hne hne V.addF_binOp hTfn hC hD
    (add_comm_binop hne hab) (add_assoc_binop hne hass) (Or.inr (add_has_unity hab h0)) hdisj
  have hcongr := setwiseFold_congr_set (F := V.addF) (f := lcTermFn V L) hne
    (SETWISEO.union_mem_Fin hC hD) hT hunion
  rw [SumLC_eq_fold hne hC, ← hcongr, hfold, hDzero]
  exact (h0 _ (mem_elem (setwiseFold_mem_any hne hC V.addF_binOp hTfn))).symm

/-- `RLVECT_2:30`: `SumLC V (ZeroLC V) = 0.V`. -/
theorem th30 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    SumLC V (ZeroLC V.toOneSorted) = STRUCT_0.zero V.toZeroStr := by
  have hL := ZeroLC_isLinearCombination V.toZeroStr
  rw [SumLC_eq_fold hV.1 (Carrier_mem_Fin hL)]
  have h1 := setwiseFold_congr_set (F := V.addF) (f := lcTermFn V (ZeroLC V.toOneSorted))
    hV.1 (Carrier_mem_Fin hL) (SETWISEO.empty_mem_Fin V.carrier) (Carrier_ZeroLC V.toOneSorted)
  rw [h1]
  exact (SETWISEO.th31 hV.1 hV.1 V.addF_binOp (lcTermFn_isFunctionOf hV.1 hL.1)
    (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1)
    (add_has_unity hV.2.1 hV.2.2.2.1)).trans (add_unity_eq_zero hV.2.1 hV.2.2.2.1)

/-- `RLVECT_2:31`: for any linear combination `L` of `∅`, `SumLC V L = 0.V`. -/
theorem th31 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L : TarskiSet.{u}} (hL : isLinearCombinationOf V.toZeroStr (∅ : TarskiSet.{u}) L) :
    SumLC V L = STRUCT_0.zero V.toZeroStr := by
  rw [th23 hL]
  exact th30 hV

/-- `RLVECT_2:32` (`Th32`): for any linear combination `L` of `{v}`, `SumLC V L = L.v * v`. -/
theorem th32 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) L) :
    SumLC V L = RLVECT_1.smul V (FUNCT_1.apply L v) v := by
  rw [SumLC_eq_fold_superset hV hL.1 (SETWISEO.singleton_mem_Fin_aux hv) hL.2]
  have h1 := SETWISEO.th17 hV.1 hV.1 hv V.addF_binOp (lcTermFn_isFunctionOf hV.1 hL.1.1)
    (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1)
  exact h1.trans ((lcTermFn_spec V L).2.2 v hv)

/-- `RLVECT_2:33` (`Th33`): for `v1 ≠ v2` and `L` a linear combination of `{v1, v2}`,
    `SumLC V L = L.v1 * v1 + L.v2 * v2`. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2)
    (hL : isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) L) :
    SumLC V L = ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V (FUNCT_1.apply L v1) v1) (RLVECT_1.smul V (FUNCT_1.apply L v2) v2) := by
  have heq : TARSKI.upair v1 v2 = TARSKI.singleton v1 ∪ TARSKI.singleton v2 := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
  have hT : TARSKI.upair v1 v2 ∈ FINSUB_1.Fin V.carrier := by
    rw [heq]; exact SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hv1)
      (SETWISEO.singleton_mem_Fin_aux hv2)
  have hdisj : XBOOLE_0.misses (TARSKI.singleton v1) (TARSKI.singleton v2) :=
    misses_of_forall fun x h1 h2 => h12 (((TARSKI.def1 v1 x).mp h1).symm.trans ((TARSKI.def1 v2 x).mp h2))
  rw [SumLC_eq_fold_superset hV hL.1 hT hL.2]
  have hcongr := setwiseFold_congr_set (F := V.addF) (f := lcTermFn V L) hV.1 hT
    (SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hv1) (SETWISEO.singleton_mem_Fin_aux hv2)) heq
  rw [hcongr]
  have hTfn := lcTermFn_isFunctionOf hV.1 hL.1.1
  have h4 := SETWOP_2.th4 hV.1 hV.1 V.addF_binOp hTfn
    (SETWISEO.singleton_mem_Fin_aux hv1) (SETWISEO.singleton_mem_Fin_aux hv2)
    (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1)
    (Or.inr (add_has_unity hV.2.1 hV.2.2.2.1)) hdisj
  rw [h4,
      SETWISEO.th17 hV.1 hV.1 hv1 V.addF_binOp hTfn (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1),
      SETWISEO.th17 hV.1 hV.1 hv2 V.addF_binOp hTfn (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1),
      (lcTermFn_spec V L).2.2 v1 hv1, (lcTermFn_spec V L).2.2 v2 hv2]
  rfl

/-- `RLVECT_2:34`: `Carrier(L) = ∅ → SumLC V L = 0.V`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L : TarskiSet.{u}} (hL : isLinearCombination V.toZeroStr L)
    (hCe : Carrier V.toOneSorted L = ∅) :
    SumLC V L = STRUCT_0.zero V.toZeroStr :=
  th31 hV ⟨hL, hCe ▸ fun _ h => h⟩

/-- `RLVECT_2:35`: `Carrier(L) = {v} → SumLC V L = L.v * v`. -/
theorem th35 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : isLinearCombination V.toZeroStr L)
    (hC : Carrier V.toOneSorted L = TARSKI.singleton v) :
    SumLC V L = RLVECT_1.smul V (FUNCT_1.apply L v) v :=
  th32 hV hv ⟨hL, hC ▸ fun _ h => h⟩

/-- `RLVECT_2:36`: `Carrier(L) = {v1, v2} ∧ v1 ≠ v2 → SumLC V L = L.v1 * v1 + L.v2 * v2`. -/
theorem th36 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2)
    (hL : isLinearCombination V.toZeroStr L)
    (hC : Carrier V.toOneSorted L = TARSKI.upair v1 v2) :
    SumLC V L = ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V (FUNCT_1.apply L v1) v1) (RLVECT_1.smul V (FUNCT_1.apply L v2) v2) :=
  th33 hV hv1 hv2 h12 ⟨hL, hC ▸ fun _ h => h⟩

/-- `RLVECT_2:29`: `A ≠ ∅ ∧ A is linearly-closed ↔ ∀ L of A, SumLC V L ∈ A`. -/
theorem th29 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) :
    (A ≠ ∅ ∧ RLSUB_1.isLinearlyClosed V A) ↔
      ∀ L, isLinearCombinationOf V.toZeroStr A L → SumLC V L ∈ A := by
  constructor
  · rintro ⟨hAne, hcl⟩ L hL
    have h0A : STRUCT_0.zero V.toZeroStr ∈ A := by
      rcases XBOOLE_0.th7 hAne with ⟨v, hvA⟩
      have h0v := hcl.2 (∅ : TarskiSet.{u}) v zero_isReal hvA
      rwa [RLVECT_1.th10 hV zero_isReal (mem_elem (hAsub v hvA)) (Or.inl rfl)] at h0v
    rcases (SumLC_def8 hV hL.1).1 with ⟨F, hF, _, hFrng, hSum⟩
    rw [hSum]
    have ⟨hlcF, _⟩ := lcApply_isFinSequenceOf hV.1 hL.1.1 hF
    rcases RLVECT_1.def12_exists hV.1 hlcF with ⟨f, _, hSumF, hf0, hfs⟩
    have hlenNat := FINSEQ_1.len_isNatural hlcF.1
    have hdomEq : RELAT_1.dom (lcApply V L F) = RELAT_1.dom F := (lcApply_spec V L F).2.1
    have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len (lcApply V L F) →
        FUNCT_1.apply f j ∈ A := by
      refine NAT_1.sch_NatInd (fun j => j ≤ᵉ FINSEQ_1.len (lcApply V L F) →
          FUNCT_1.apply f j ∈ A) ?_ ?_
      · intro _; rw [hf0]; exact h0A
      · intro j hjn ih hle
        have hjlt := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat
          (nat_lt_succ_self hjn) hle
        rw [hfs j hjn hjlt]
        have hDom : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
          rw [← hdomEq, finseq_dom_eq_Seg hlcF.1]
          exact succ_mem_Seg hjn hle
        rw [(lcApply_spec V L F).2.2 _ hDom]
        have hFv_rng : FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ Carrier V.toOneSorted L := by
          rw [← hFrng]; exact (FUNCT_1.def3 hF.1.1.2).mpr ⟨_, hDom, rfl⟩
        have hFvA : FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ A := hL.2 _ hFv_rng
        have hLFv : XREAL_0.isReal (FUNCT_1.apply L (FUNCT_1.apply F (j +ᶜ FUNCT_3.one))) :=
          (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1.1 REAL_ne_empty (hAsub _ hFvA))
        exact hcl.1 _ _ (ih hjlt.1) (hcl.2 _ _ hLFv hFvA)
    rw [hSumF]
    exact hInd _ hlenNat (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))
  · intro hall
    have h0A : STRUCT_0.zero V.toZeroStr ∈ A := by
      have := hall (ZeroLC V.toOneSorted) (th22 V.toZeroStr A)
      rwa [th30 hV] at this
    refine ⟨fun hAe => (XBOOLE_0.empty_iff _).mp (hAe ▸ h0A), ?_, ?_⟩
    · -- closed under addition
      intro v u hvA huA
      have hvV := hAsub v hvA
      have huV := hAsub u huA
      rcases Classical.em (v = u) with rfl | hvu
      · -- L = (v ↦ 2, else 0)
        classical
        rcases FUNCT_1.sch_Lambda V.carrier (fun x =>
          if x = v then (FUNCT_3.one +ᶜ FUNCT_3.one) else (∅ : TarskiSet.{u})) with
          ⟨L, hLfn, hLdom, hLapp⟩
        have h2real : XREAL_0.isReal (FUNCT_3.one +ᶜ FUNCT_3.one) :=
          XREAL_0.add_isReal one_isReal one_isReal
        have hLof : FUNCT_2.isFunctionOf L V.carrier NUMBERS.REAL := by
          have hrel : RELSET_1.isRelationOf L V.carrier NUMBERS.REAL := by
            intro z hz
            rcases hLfn.1 z hz with ⟨x, y, rfl⟩
            have hx : x ∈ V.carrier := by rw [← hLdom]; exact (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
            have hy := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
            rw [hy]; split
            · exact ZFMISC_1.th87.mpr ⟨hx, (XREAL_0.def1 _).mp h2real⟩
            · exact ZFMISC_1.th87.mpr ⟨hx, zero_mem_REAL⟩
          exact ⟨⟨hLfn, hrel⟩, fun _ => hLdom, fun h => absurd h REAL_ne_empty⟩
        have hLC : isLinearCombinationOf V.toZeroStr A L := by
          refine ⟨⟨hLof, TARSKI.singleton v, SETWISEO.singleton_mem_Fin_aux hvV, fun x hx hnv => ?_⟩, ?_⟩
          · rw [hLapp x hx, ite_eq_right (fun h => hnv ((TARSKI.def1 v x).mpr h))]
          · intro x hx
            have ⟨hxV, hne0⟩ := mem_Carrier_iff.mp hx
            by_cases hxv : x = v
            · rwa [hxv]
            · rw [hLapp x hxV, ite_eq_right hxv] at hne0; exact False.elim (hne0 rfl)
        have hLCv : isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) L := by
          refine ⟨hLC.1, fun x hx => ?_⟩
          have ⟨hxV, hne0⟩ := mem_Carrier_iff.mp hx
          by_cases hxv : x = v
          · exact (TARSKI.def1 v x).mpr hxv
          · rw [hLapp x hxV, ite_eq_right hxv] at hne0; exact False.elim (hne0 rfl)
        have hmem := hall L hLC
        rw [th32 hV hvV hLCv, hLapp v hvV, ite_eq_left rfl,
            hV.2.2.2.2.2.2.1 FUNCT_3.one FUNCT_3.one v one_isReal one_isReal (mem_elem hvV),
            hV.2.2.2.2.2.2.2.2 v (mem_elem hvV)] at hmem
        exact hmem
      · -- v ≠ u: L = (v ↦ 1, u ↦ 1, else 0)
        classical
        rcases FUNCT_1.sch_Lambda V.carrier (fun x =>
          if x = v ∨ x = u then FUNCT_3.one else (∅ : TarskiSet.{u})) with
          ⟨L, hLfn, hLdom, hLapp⟩
        have hLof : FUNCT_2.isFunctionOf L V.carrier NUMBERS.REAL := by
          have hrel : RELSET_1.isRelationOf L V.carrier NUMBERS.REAL := by
            intro z hz
            rcases hLfn.1 z hz with ⟨x, y, rfl⟩
            have hx : x ∈ V.carrier := by rw [← hLdom]; exact (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
            have hy := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
            rw [hy]; split
            · exact ZFMISC_1.th87.mpr ⟨hx, one_mem_REAL⟩
            · exact ZFMISC_1.th87.mpr ⟨hx, zero_mem_REAL⟩
          exact ⟨⟨hLfn, hrel⟩, fun _ => hLdom, fun h => absurd h REAL_ne_empty⟩
        have hTvu : TARSKI.upair v u ∈ FINSUB_1.Fin V.carrier := by
          have heq : TARSKI.upair v u = TARSKI.singleton v ∪ TARSKI.singleton u := by
            apply TARSKI.extensionality; intro x
            rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
          rw [heq]
          exact SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hvV) (SETWISEO.singleton_mem_Fin_aux huV)
        have hLCvu : isLinearCombinationOf V.toZeroStr (TARSKI.upair v u) L := by
          refine ⟨⟨hLof, TARSKI.upair v u, hTvu, fun x hx hnot => ?_⟩, fun x hx => ?_⟩
          · rw [hLapp x hx, ite_eq_right (fun h => hnot ((TARSKI.def2 v u x).mpr h))]
          · have ⟨hxV, hne0⟩ := mem_Carrier_iff.mp hx
            by_cases h : x = v ∨ x = u
            · exact (TARSKI.def2 v u x).mpr h
            · rw [hLapp x hxV, ite_eq_right h] at hne0; exact False.elim (hne0 rfl)
        have hLC : isLinearCombinationOf V.toZeroStr A L :=
          th21 (fun x hx => ((TARSKI.def2 v u x).mp hx).elim (fun h => h ▸ hvA) (fun h => h ▸ huA)) hLCvu
        have hmem := hall L hLC
        rw [th33 hV hvV huV hvu hLCvu,
            hLapp v hvV, ite_eq_left (Or.inl rfl), hLapp u huV, ite_eq_left (Or.inr rfl),
            hV.2.2.2.2.2.2.2.2 v (mem_elem hvV), hV.2.2.2.2.2.2.2.2 u (mem_elem huV)] at hmem
        exact hmem
    · -- closed under scalar multiplication
      intro a v ha hvA
      have hvV := hAsub v hvA
      classical
      rcases FUNCT_1.sch_Lambda V.carrier (fun x => if x = v then a else (∅ : TarskiSet.{u})) with
        ⟨L, hLfn, hLdom, hLapp⟩
      have hLof : FUNCT_2.isFunctionOf L V.carrier NUMBERS.REAL := by
        have hrel : RELSET_1.isRelationOf L V.carrier NUMBERS.REAL := by
          intro z hz
          rcases hLfn.1 z hz with ⟨x, y, rfl⟩
          have hx : x ∈ V.carrier := by rw [← hLdom]; exact (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
          have hy := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
          rw [hy]; split
          · exact ZFMISC_1.th87.mpr ⟨hx, (XREAL_0.def1 _).mp ha⟩
          · exact ZFMISC_1.th87.mpr ⟨hx, zero_mem_REAL⟩
        exact ⟨⟨hLfn, hrel⟩, fun _ => hLdom, fun h => absurd h REAL_ne_empty⟩
      have hLCv : isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) L := by
        refine ⟨⟨hLof, TARSKI.singleton v, SETWISEO.singleton_mem_Fin_aux hvV, fun x hx hnot => ?_⟩, fun x hx => ?_⟩
        · rw [hLapp x hx, ite_eq_right (fun h => hnot ((TARSKI.def1 v x).mpr h))]
        · have ⟨hxV, hne0⟩ := mem_Carrier_iff.mp hx
          by_cases h : x = v
          · exact (TARSKI.def1 v x).mpr h
          · rw [hLapp x hxV, ite_eq_right h] at hne0; exact False.elim (hne0 rfl)
      have hLC : isLinearCombinationOf V.toZeroStr A L :=
        th21 (fun x hx => ((TARSKI.def1 v x).mp hx) ▸ hvA) hLCv
      have hmem := hall L hLC
      rw [th32 hV hvV hLCv, hLapp v hvV, ite_eq_left rfl] at hmem
      exact hmem

-- ============================================================================
-- Algebraic Operations on Linear Combinations (RLVECT_2:Def10–Def13, Th37–Th57)
-- ============================================================================

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  have hc := real_isComplex ha
  have h1 := XCMPLX_1.th26 hc (XCMPLX_0.neg_isComplex hc)
  rw [XCMPLX_0.def6 hc, XCMPLX_0.def8, XCMPLX_0.neg_involutive hc] at h1
  rw [XCMPLX_0.add_comm hc (real_isComplex zero_isReal)]
  exact h1.symm

private theorem zero_add_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a :=
  (XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex ha)).trans (add_zero_real ha)

private theorem mul_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have ha0 : XREAL_0.isReal (a *ᶜ (∅ : TarskiSet.{u})) := XREAL_0.mul_isReal ha zero_isReal
  have h1 : (a *ᶜ (∅ : TarskiSet.{u})) +ᶜ (a *ᶜ (∅ : TarskiSet.{u})) =
      (∅ : TarskiSet.{u}) +ᶜ (a *ᶜ (∅ : TarskiSet.{u})) := by
    rw [← XCMPLX_1.th8 (real_isComplex ha) (real_isComplex zero_isReal) (real_isComplex zero_isReal),
        add_zero_real zero_isReal, zero_add_real ha0]
  exact XCMPLX_1.th2 (real_isComplex ha0) (real_isComplex zero_isReal) (real_isComplex ha0) h1

private theorem zero_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) *ᶜ a = (∅ : TarskiSet.{u}) :=
  (XCMPLX_0.mul_comm (real_isComplex zero_isReal) (real_isComplex ha)).trans (mul_zero_real ha)

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (real_isComplex ha),
      XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ha one_isReal rfl

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem neg_one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (-ᶜ FUNCT_3.one) *ᶜ a = -ᶜ a := by
  have hc := real_isComplex ha
  rw [XCMPLX_1.th174 (real_isComplex one_isReal) hc, one_mul_real ha]

private theorem lc_apply_isReal {V : STRUCT_0.ZeroStr.{u}} {L v : TarskiSet.{u}}
    (hL : isLinearCombination V L) (hv : v ∈ V.carrier) :
    XREAL_0.isReal (FUNCT_1.apply L v) :=
  (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 REAL_ne_empty hv)

/-- `RLVECT_2:Def10`: sum `lcAdd V L1 L2` of two linear combinations. -/
noncomputable def lcAdd (V : STRUCT_0.OneSorted.{u}) (L1 L2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun v => FUNCT_1.apply L1 v +ᶜ FUNCT_1.apply L2 v))

theorem lcAdd_spec (V : STRUCT_0.OneSorted.{u}) (L1 L2 : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcAdd V L1 L2) ∧
    RELAT_1.dom (lcAdd V L1 L2) = V.carrier ∧
    ∀ v, v ∈ V.carrier →
      FUNCT_1.apply (lcAdd V L1 L2) v = FUNCT_1.apply L1 v +ᶜ FUNCT_1.apply L2 v :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun v => FUNCT_1.apply L1 v +ᶜ FUNCT_1.apply L2 v))

/-- `RLVECT_2:37` (`Th37`): `Carrier(L1 + L2) ⊆ Carrier(L1) ∪ Carrier(L2)`. -/
theorem th37 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (_hL1 : isLinearCombination V L1) (_hL2 : isLinearCombination V L2) :
    Carrier V.toOneSorted (lcAdd V.toOneSorted L1 L2) ⊆
      Carrier V.toOneSorted L1 ∪ Carrier V.toOneSorted L2 := by
  intro v hv
  have ⟨hvV, hne⟩ := mem_Carrier_iff.mp hv
  rw [(lcAdd_spec V.toOneSorted L1 L2).2.2 v hvV] at hne
  apply (XBOOLE_0.def3 _ _ v).mpr
  by_cases h1 : FUNCT_1.apply L1 v = ∅
  · right
    refine mem_Carrier_iff.mpr ⟨hvV, fun h2 => hne ?_⟩
    rw [h1, h2]
    exact add_zero_real zero_isReal
  · left
    exact mem_Carrier_iff.mpr ⟨hvV, h1⟩

theorem lcAdd_isLinearCombination {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) :
    isLinearCombination V (lcAdd V.toOneSorted L1 L2) := by
  have ⟨hfn, hdom, happ⟩ := lcAdd_spec V.toOneSorted L1 L2
  have hrel : RELSET_1.isRelationOf (lcAdd V.toOneSorted L1 L2) V.carrier NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := by rw [← hdom]; exact (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy := (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, (XREAL_0.def1 _).mp
      (XREAL_0.add_isReal (lc_apply_isReal hL1 hx) (lc_apply_isReal hL2 hx))⟩
  have hT := SETWISEO.union_mem_Fin (Carrier_mem_Fin hL1) (Carrier_mem_Fin hL2)
  refine ⟨⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩,
    Carrier V.toOneSorted L1 ∪ Carrier V.toOneSorted L2, hT, fun v hv hnot => ?_⟩
  exact (th19 hv).mpr fun hmem => hnot (th37 hL1 hL2 v hmem)

/-- `RLVECT_2:38` (`Th38`): sum of two linear combinations of `A` is a linear combination of `A`. -/
theorem th38 {V : STRUCT_0.ZeroStr.{u}} {A L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombinationOf V A L1) (hL2 : isLinearCombinationOf V A L2) :
    isLinearCombinationOf V A (lcAdd V.toOneSorted L1 L2) := by
  refine ⟨lcAdd_isLinearCombination hL1.1 hL2.1, fun v hv => ?_⟩
  rcases (XBOOLE_0.def3 _ _ v).mp (th37 hL1.1 hL2.1 v hv) with h1 | h2
  · exact hL1.2 v h1
  · exact hL2.2 v h2

/-- `RLVECT_2:39`: `L1 + L2 = L2 + L1`. -/
theorem th39 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) :
    lcAdd V.toOneSorted L1 L2 = lcAdd V.toOneSorted L2 L1 := by
  apply lc_ext (lcAdd_isLinearCombination hL1 hL2) (lcAdd_isLinearCombination hL2 hL1)
  intro v hv
  rw [(lcAdd_spec V.toOneSorted L1 L2).2.2 v hv, (lcAdd_spec V.toOneSorted L2 L1).2.2 v hv]
  exact XCMPLX_0.add_comm (real_isComplex (lc_apply_isReal hL1 hv))
    (real_isComplex (lc_apply_isReal hL2 hv))

/-- `RLVECT_2:40` (`Th40`): `L1 + (L2 + L3) = (L1 + L2) + L3`. -/
theorem th40 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 L3 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) (hL3 : isLinearCombination V L3) :
    lcAdd V.toOneSorted L1 (lcAdd V.toOneSorted L2 L3) =
      lcAdd V.toOneSorted (lcAdd V.toOneSorted L1 L2) L3 := by
  apply lc_ext (lcAdd_isLinearCombination hL1 (lcAdd_isLinearCombination hL2 hL3))
    (lcAdd_isLinearCombination (lcAdd_isLinearCombination hL1 hL2) hL3)
  intro v hv
  rw [(lcAdd_spec _ _ _).2.2 v hv, (lcAdd_spec _ _ _).2.2 v hv,
      (lcAdd_spec _ _ _).2.2 v hv, (lcAdd_spec _ _ _).2.2 v hv]
  exact XCMPLX_1.th1 (real_isComplex (lc_apply_isReal hL1 hv))
    (real_isComplex (lc_apply_isReal hL2 hv)) (real_isComplex (lc_apply_isReal hL3 hv))

/-- `RLVECT_2:41` (`Th41`): `L + ZeroLC(V) = L ∧ ZeroLC(V) + L = L`. -/
theorem th41 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    lcAdd V.toOneSorted L (ZeroLC V.toOneSorted) = L ∧
    lcAdd V.toOneSorted (ZeroLC V.toOneSorted) L = L := by
  have hZ := ZeroLC_isLinearCombination V
  have hR : lcAdd V.toOneSorted L (ZeroLC V.toOneSorted) = L := by
    apply lc_ext (lcAdd_isLinearCombination hL hZ) hL
    intro v hv
    rw [(lcAdd_spec _ _ _).2.2 v hv, th20 hv]
    exact add_zero_real (lc_apply_isReal hL hv)
  exact ⟨hR, (th39 hZ hL).trans hR⟩

/-- `RLVECT_2:Def11`: scalar multiple `lcSmul V a L` of a linear combination. -/
noncomputable def lcSmul (V : STRUCT_0.OneSorted.{u}) (a L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier (fun v => a *ᶜ FUNCT_1.apply L v))

theorem lcSmul_spec (V : STRUCT_0.OneSorted.{u}) (a L : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcSmul V a L) ∧
    RELAT_1.dom (lcSmul V a L) = V.carrier ∧
    ∀ v, v ∈ V.carrier → FUNCT_1.apply (lcSmul V a L) v = a *ᶜ FUNCT_1.apply L v :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier (fun v => a *ᶜ FUNCT_1.apply L v))

theorem lcSmul_isLinearCombination {V : STRUCT_0.ZeroStr.{u}} {a L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hL : isLinearCombination V L) :
    isLinearCombination V (lcSmul V.toOneSorted a L) := by
  have ⟨hfn, hdom, happ⟩ := lcSmul_spec V.toOneSorted a L
  have hrel : RELSET_1.isRelationOf (lcSmul V.toOneSorted a L) V.carrier NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := by rw [← hdom]; exact (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy := (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, (XREAL_0.def1 _).mp
      (XREAL_0.mul_isReal ha (lc_apply_isReal hL hx))⟩
  refine ⟨⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩,
    Carrier V.toOneSorted L, Carrier_mem_Fin hL, fun v hv hnot => ?_⟩
  rw [happ v hv, (th19 hv).mpr hnot]
  exact mul_zero_real ha

/-- `RLVECT_2:42` (`Th42`): `a ≠ 0 → Carrier(a * L) = Carrier(L)`. -/
theorem th42 {V : STRUCT_0.ZeroStr.{u}} {a L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (ha0 : a ≠ ∅) (hL : isLinearCombination V L) :
    Carrier V.toOneSorted (lcSmul V.toOneSorted a L) = Carrier V.toOneSorted L := by
  apply eq_of_sub
  · intro v hv
    have ⟨hvV, hne⟩ := mem_Carrier_iff.mp hv
    rw [(lcSmul_spec V.toOneSorted a L).2.2 v hvV] at hne
    refine mem_Carrier_iff.mpr ⟨hvV, fun h0 => hne ?_⟩
    rw [h0]; exact mul_zero_real ha
  · intro v hv
    have ⟨hvV, hne⟩ := mem_Carrier_iff.mp hv
    refine mem_Carrier_iff.mpr ⟨hvV, ?_⟩
    rw [(lcSmul_spec V.toOneSorted a L).2.2 v hvV]
    intro h0
    rcases XCMPLX_1.th6 (real_isComplex ha) (real_isComplex (lc_apply_isReal hL hvV)) h0 with h | h
    · exact ha0 h
    · exact hne h

/-- `RLVECT_2:43` (`Th43`): `0 * L = ZeroLC(V)`. -/
theorem th43 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    lcSmul V.toOneSorted (∅ : TarskiSet.{u}) L = ZeroLC V.toOneSorted := by
  apply lc_ext (lcSmul_isLinearCombination zero_isReal hL) (ZeroLC_isLinearCombination V)
  intro v hv
  rw [(lcSmul_spec _ _ _).2.2 v hv, th20 hv]
  exact zero_mul_real (lc_apply_isReal hL hv)

/-- `RLVECT_2:44` (`Th44`): `L` is a linear combination of `A → a * L` is a linear combination of `A`. -/
theorem th44 {V : STRUCT_0.ZeroStr.{u}} {A a L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hL : isLinearCombinationOf V A L) :
    isLinearCombinationOf V A (lcSmul V.toOneSorted a L) := by
  refine ⟨lcSmul_isLinearCombination ha hL.1, fun v hv => ?_⟩
  have ⟨hvV, hne⟩ := mem_Carrier_iff.mp hv
  rw [(lcSmul_spec _ _ _).2.2 v hvV] at hne
  apply hL.2 v
  refine mem_Carrier_iff.mpr ⟨hvV, fun h0 => hne ?_⟩
  rw [h0]; exact mul_zero_real ha

/-- `RLVECT_2:45` (`Th45`): `(a + b) * L = a * L + b * L`. -/
theorem th45 {V : STRUCT_0.ZeroStr.{u}} {a b L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hL : isLinearCombination V L) :
    lcSmul V.toOneSorted (a +ᶜ b) L =
      lcAdd V.toOneSorted (lcSmul V.toOneSorted a L) (lcSmul V.toOneSorted b L) := by
  apply lc_ext (lcSmul_isLinearCombination (XREAL_0.add_isReal ha hb) hL)
    (lcAdd_isLinearCombination (lcSmul_isLinearCombination ha hL) (lcSmul_isLinearCombination hb hL))
  intro v hv
  rw [(lcSmul_spec _ _ _).2.2 v hv, (lcAdd_spec _ _ _).2.2 v hv,
      (lcSmul_spec _ _ _).2.2 v hv, (lcSmul_spec _ _ _).2.2 v hv]
  have ha' := real_isComplex ha
  have hb' := real_isComplex hb
  have hv' := real_isComplex (lc_apply_isReal hL hv)
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex ha' hb') hv',
      XCMPLX_1.th8 hv' ha' hb', XCMPLX_0.mul_comm hv' ha', XCMPLX_0.mul_comm hv' hb']

/-- `RLVECT_2:46` (`Th46`): `a * (L1 + L2) = a * L1 + a * L2`. -/
theorem th46 {V : STRUCT_0.ZeroStr.{u}} {a L1 L2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) :
    lcSmul V.toOneSorted a (lcAdd V.toOneSorted L1 L2) =
      lcAdd V.toOneSorted (lcSmul V.toOneSorted a L1) (lcSmul V.toOneSorted a L2) := by
  apply lc_ext (lcSmul_isLinearCombination ha (lcAdd_isLinearCombination hL1 hL2))
    (lcAdd_isLinearCombination (lcSmul_isLinearCombination ha hL1) (lcSmul_isLinearCombination ha hL2))
  intro v hv
  rw [(lcSmul_spec _ _ _).2.2 v hv, (lcAdd_spec _ _ _).2.2 v hv,
      (lcAdd_spec _ _ _).2.2 v hv, (lcSmul_spec _ _ _).2.2 v hv, (lcSmul_spec _ _ _).2.2 v hv]
  have h1 := real_isComplex (lc_apply_isReal hL1 hv)
  have h2 := real_isComplex (lc_apply_isReal hL2 hv)
  have ha' := real_isComplex ha
  exact XCMPLX_1.th8 ha' h1 h2

/-- `RLVECT_2:47` (`Th47`): `a * (b * L) = (a * b) * L`. -/
theorem th47 {V : STRUCT_0.ZeroStr.{u}} {a b L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hL : isLinearCombination V L) :
    lcSmul V.toOneSorted a (lcSmul V.toOneSorted b L) = lcSmul V.toOneSorted (a *ᶜ b) L := by
  apply lc_ext (lcSmul_isLinearCombination ha (lcSmul_isLinearCombination hb hL))
    (lcSmul_isLinearCombination (XREAL_0.mul_isReal ha hb) hL)
  intro v hv
  rw [(lcSmul_spec _ _ _).2.2 v hv, (lcSmul_spec _ _ _).2.2 v hv, (lcSmul_spec _ _ _).2.2 v hv]
  exact XCMPLX_1.th4 (real_isComplex ha) (real_isComplex hb)
    (real_isComplex (lc_apply_isReal hL hv))

/-- `RLVECT_2:48` (`Th48`): `1 * L = L`. -/
theorem th48 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    lcSmul V.toOneSorted FUNCT_3.one L = L := by
  apply lc_ext (lcSmul_isLinearCombination one_isReal hL) hL
  intro v hv
  rw [(lcSmul_spec _ _ _).2.2 v hv]
  exact one_mul_real (lc_apply_isReal hL hv)

/-- `RLVECT_2:Def12`: negation `lcNeg V L = (-1) * L`. -/
noncomputable def lcNeg (V : STRUCT_0.OneSorted.{u}) (L : TarskiSet.{u}) : TarskiSet.{u} :=
  lcSmul V (-ᶜ FUNCT_3.one) L

theorem lcNeg_isLinearCombination {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    isLinearCombination V (lcNeg V.toOneSorted L) :=
  lcSmul_isLinearCombination neg_one_isReal hL

/-- `RLVECT_2:49` (`Th49`): `(-L).v = -(L.v)`. -/
theorem th49 {V : STRUCT_0.ZeroStr.{u}} {L v : TarskiSet.{u}}
    (hL : isLinearCombination V L) (hv : v ∈ V.carrier) :
    FUNCT_1.apply (lcNeg V.toOneSorted L) v = -ᶜ (FUNCT_1.apply L v) := by
  unfold lcNeg
  rw [(lcSmul_spec _ _ _).2.2 v hv]
  exact neg_one_mul_real (lc_apply_isReal hL hv)

/-- `RLVECT_2:50`: `L1 + L2 = ZeroLC(V) → L2 = -L1`. -/
theorem th50 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2)
    (heq : lcAdd V.toOneSorted L1 L2 = ZeroLC V.toOneSorted) :
    L2 = lcNeg V.toOneSorted L1 := by
  apply lc_ext hL2 (lcNeg_isLinearCombination hL1)
  intro v hv
  have h0 : FUNCT_1.apply L1 v +ᶜ FUNCT_1.apply L2 v = (∅ : TarskiSet.{u}) := by
    have := congrArg (fun f => FUNCT_1.apply f v) heq
    rwa [(lcAdd_spec _ _ _).2.2 v hv, th20 hv] at this
  rw [th49 hL1 hv]
  have h1c := real_isComplex (lc_apply_isReal hL1 hv)
  have h2c := real_isComplex (lc_apply_isReal hL2 hv)
  have hstep := XCMPLX_1.th26 h2c h1c
  rw [XCMPLX_0.add_comm h2c h1c, h0, XCMPLX_0.def8, zero_add_real (XREAL_0.neg_isReal (lc_apply_isReal hL1 hv))] at hstep
  exact hstep

/-- `RLVECT_2:51`: `Carrier(-L) = Carrier(L)`. -/
theorem th51 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    Carrier V.toOneSorted (lcNeg V.toOneSorted L) = Carrier V.toOneSorted L := by
  have hne : -ᶜ (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
    intro h0
    have hneg0 : -ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      have h := XCMPLX_0.def6 (real_isComplex zero_isReal)
      rwa [zero_add_real (XREAL_0.neg_isReal zero_isReal)] at h
    have h1 := XCMPLX_0.neg_involutive (real_isComplex one_isReal)
    rw [h0, hneg0] at h1
    have h0m : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h1] at h0m
    exact (XBOOLE_0.empty_iff _).mp h0m
  exact th42 neg_one_isReal hne hL

/-- `RLVECT_2:52`: `L` is a linear combination of `A → -L` is a linear combination of `A`. -/
theorem th52 {V : STRUCT_0.ZeroStr.{u}} {A L : TarskiSet.{u}}
    (hL : isLinearCombinationOf V A L) :
    isLinearCombinationOf V A (lcNeg V.toOneSorted L) :=
  th44 neg_one_isReal hL

/-- `RLVECT_2:53`: `-(-L) = L`. -/
theorem th53 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    lcNeg V.toOneSorted (lcNeg V.toOneSorted L) = L := by
  apply lc_ext (lcNeg_isLinearCombination (lcNeg_isLinearCombination hL)) hL
  intro v hv
  rw [th49 (lcNeg_isLinearCombination hL) hv, th49 hL hv]
  exact XCMPLX_0.neg_involutive (real_isComplex (lc_apply_isReal hL hv))

/-- `RLVECT_2:Def13`: difference `lcSub V L1 L2 = L1 + (-L2)`. -/
noncomputable def lcSub (V : STRUCT_0.OneSorted.{u}) (L1 L2 : TarskiSet.{u}) : TarskiSet.{u} :=
  lcAdd V L1 (lcNeg V L2)

theorem lcSub_isLinearCombination {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) :
    isLinearCombination V (lcSub V.toOneSorted L1 L2) :=
  lcAdd_isLinearCombination hL1 (lcNeg_isLinearCombination hL2)

/-- `RLVECT_2:54` (`Th54`): `(L1 - L2).v = L1.v - L2.v`. -/
theorem th54 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 v : TarskiSet.{u}}
    (_hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) (hv : v ∈ V.carrier) :
    FUNCT_1.apply (lcSub V.toOneSorted L1 L2) v = FUNCT_1.apply L1 v -ᶜ FUNCT_1.apply L2 v := by
  unfold lcSub
  rw [(lcAdd_spec _ _ _).2.2 v hv, th49 hL2 hv, XCMPLX_0.def8]

/-- `RLVECT_2:55`: `Carrier(L1 - L2) ⊆ Carrier(L1) ∪ Carrier(L2)`. -/
theorem th55 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination V L1) (hL2 : isLinearCombination V L2) :
    Carrier V.toOneSorted (lcSub V.toOneSorted L1 L2) ⊆
      Carrier V.toOneSorted L1 ∪ Carrier V.toOneSorted L2 := by
  have h := th37 hL1 (lcNeg_isLinearCombination hL2)
  rwa [th51 hL2] at h

/-- `RLVECT_2:56`: difference of two linear combinations of `A` is a linear combination of `A`. -/
theorem th56 {V : STRUCT_0.ZeroStr.{u}} {A L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombinationOf V A L1) (hL2 : isLinearCombinationOf V A L2) :
    isLinearCombinationOf V A (lcSub V.toOneSorted L1 L2) :=
  th38 hL1 (th52 hL2)

/-- `RLVECT_2:57` (`Th57`): `L - L = ZeroLC(V)`. -/
theorem th57 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    lcSub V.toOneSorted L L = ZeroLC V.toOneSorted := by
  apply lc_ext (lcSub_isLinearCombination hL hL) (ZeroLC_isLinearCombination V)
  intro v hv
  rw [th54 hL hL hv, th20 hv, XCMPLX_0.def8]
  exact XCMPLX_0.def6 (real_isComplex (lc_apply_isReal hL hv))

-- ============================================================================
-- Space of Linear Combinations: LinComb(V), LC_RLSpace(V), LC_RLSpace(A) (RLVECT_2:58–65)
-- ============================================================================

/-- `RLVECT_2:Def14`: `LinComb(V)` — the set of all linear combinations of `V`. -/
noncomputable def LinComb (V : STRUCT_0.ZeroStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FUNCT_2.Funcs V.carrier NUMBERS.REAL)
    (fun L => isLinearCombination V L))

theorem mem_LinComb_iff {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}} :
    L ∈ LinComb V ↔ isLinearCombination V L := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (FUNCT_2.Funcs V.carrier NUMBERS.REAL)
    (fun L => isLinearCombination V L)) L
  constructor
  · intro h; exact (hspec.mp h).2
  · intro h; exact hspec.mpr ⟨(FUNCT_2.def2 V.carrier NUMBERS.REAL L).mpr
      ⟨L, h.1.1.1, rfl, h.1.2.1 REAL_ne_empty, FUNCT_2.functionOf_rng_sub h.1⟩, h⟩

theorem LinComb_ne_empty (V : STRUCT_0.ZeroStr.{u}) : LinComb V ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ mem_LinComb_iff.mpr (ZeroLC_isLinearCombination V))

/-- `RLVECT_2:Def15` / `Def16`: coercion aliases `@e` / `@L` (identity in untyped set theory). -/
def lcCast (x : TarskiSet.{u}) : TarskiSet.{u} := x

/-- `RLVECT_2:Def17`: `LCAdd(V)` — binary addition on `LinComb(V)`. -/
noncomputable def LCAdd (V : STRUCT_0.ZeroStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product (LinComb V) (LinComb V))
    (fun p => lcAdd V.toOneSorted (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem LCAdd_spec (V : STRUCT_0.ZeroStr.{u}) :
    FUNCT_1.isFunction (LCAdd V) ∧
    RELAT_1.dom (LCAdd V) = ZFMISC_1.product (LinComb V) (LinComb V) ∧
    ∀ L1 L2, L1 ∈ LinComb V → L2 ∈ LinComb V →
      BINOP_1.apply2 (LCAdd V) L1 L2 = lcAdd V.toOneSorted L1 L2 := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (LinComb V) (LinComb V))
    (fun p => lcAdd V.toOneSorted (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  refine ⟨hfn, hdom, fun L1 L2 h1 h2 => ?_⟩
  change FUNCT_1.apply (LCAdd V) (TARSKI.pair L1 L2) = lcAdd V.toOneSorted L1 L2
  unfold LCAdd
  rw [happ _ (ZFMISC_1.th87.mpr ⟨h1, h2⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem LCAdd_isBinOp (V : STRUCT_0.ZeroStr.{u}) :
    BINOP_1.isBinOp (LCAdd V) (LinComb V) := by
  have ⟨hfn, hdom, happ⟩ := LCAdd_spec V
  have hrel : RELSET_1.isRelationOf (LCAdd V) (ZFMISC_1.product (LinComb V) (LinComb V)) (LinComb V) := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product (LinComb V) (LinComb V) := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 (LinComb V) (LinComb V) p).mp hp with ⟨L1, L2, h1, h2, rfl⟩
    have hy : y = lcAdd V.toOneSorted L1 L2 :=
      (hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))).trans (happ L1 L2 h1 h2)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, mem_LinComb_iff.mpr
      (lcAdd_isLinearCombination (mem_LinComb_iff.mp h1) (mem_LinComb_iff.mp h2))⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h (LinComb_ne_empty V)⟩

/-- `RLVECT_2:Def18`: `LCMult(V)` — scalar multiplication `ℝ × LinComb(V) → LinComb(V)`. -/
noncomputable def LCMult (V : STRUCT_0.ZeroStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL (LinComb V))
    (fun p => lcSmul V.toOneSorted (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem LCMult_spec (V : STRUCT_0.ZeroStr.{u}) :
    FUNCT_1.isFunction (LCMult V) ∧
    RELAT_1.dom (LCMult V) = ZFMISC_1.product NUMBERS.REAL (LinComb V) ∧
    ∀ a L, a ∈ NUMBERS.REAL → L ∈ LinComb V →
      BINOP_1.apply2 (LCMult V) a L = lcSmul V.toOneSorted a L := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL (LinComb V))
    (fun p => lcSmul V.toOneSorted (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  refine ⟨hfn, hdom, fun a L ha hL => ?_⟩
  change FUNCT_1.apply (LCMult V) (TARSKI.pair a L) = lcSmul V.toOneSorted a L
  unfold LCMult
  rw [happ _ (ZFMISC_1.th87.mpr ⟨ha, hL⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem LCMult_isFunctionOf (V : STRUCT_0.ZeroStr.{u}) :
    FUNCT_2.isFunctionOf (LCMult V) (ZFMISC_1.product NUMBERS.REAL (LinComb V)) (LinComb V) := by
  have ⟨hfn, hdom, happ⟩ := LCMult_spec V
  have hrel : RELSET_1.isRelationOf (LCMult V) (ZFMISC_1.product NUMBERS.REAL (LinComb V)) (LinComb V) := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product NUMBERS.REAL (LinComb V) := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 NUMBERS.REAL (LinComb V) p).mp hp with ⟨a, L, ha, hL, rfl⟩
    have hy : y = lcSmul V.toOneSorted a L :=
      (hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))).trans (happ a L ha hL)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, mem_LinComb_iff.mpr
      (lcSmul_isLinearCombination ((XREAL_0.def1 a).mpr ha) (mem_LinComb_iff.mp hL))⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h (LinComb_ne_empty V)⟩

/-- `RLVECT_2:Def19`: `LC_RLSpace(V)` — the real linear space of linear combinations of `V`. -/
noncomputable def LC_RLSpace (V : STRUCT_0.ZeroStr.{u}) : RLVECT_1.RLSStruct.{u} where
  carrier := LinComb V
  ZeroF := ZeroLC V.toOneSorted
  zeroF_elem := SUBSET_1.isElement_of (mem_LinComb_iff.mpr (ZeroLC_isLinearCombination V))
  addF := LCAdd V
  addF_binOp := LCAdd_isBinOp V
  Mult := LCMult V
  Mult_isFunctionOf := LCMult_isFunctionOf V

/-- Registration: `LC_RLSpace(V)` is a real linear space. -/
theorem LC_RLSpace_isRealLinearSpace (V : STRUCT_0.ZeroStr.{u}) :
    RLVECT_1.isRealLinearSpace (LC_RLSpace V) := by
  have hne := LinComb_ne_empty V
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Abelian
    intro L1 L2 h1 h2
    have h1m := mem_of_isElem hne h1
    have h2m := mem_of_isElem hne h2
    change BINOP_1.apply2 (LCAdd V) L1 L2 = BINOP_1.apply2 (LCAdd V) L2 L1
    rw [(LCAdd_spec V).2.2 L1 L2 h1m h2m, (LCAdd_spec V).2.2 L2 L1 h2m h1m]
    exact th39 (mem_LinComb_iff.mp h1m) (mem_LinComb_iff.mp h2m)
  · -- add-associative
    intro L1 L2 L3 h1 h2 h3
    have h1m := mem_of_isElem hne h1
    have h2m := mem_of_isElem hne h2
    have h3m := mem_of_isElem hne h3
    have h12m := mem_LinComb_iff.mpr (lcAdd_isLinearCombination (mem_LinComb_iff.mp h1m) (mem_LinComb_iff.mp h2m))
    have h23m := mem_LinComb_iff.mpr (lcAdd_isLinearCombination (mem_LinComb_iff.mp h2m) (mem_LinComb_iff.mp h3m))
    change BINOP_1.apply2 (LCAdd V) (BINOP_1.apply2 (LCAdd V) L1 L2) L3 =
      BINOP_1.apply2 (LCAdd V) L1 (BINOP_1.apply2 (LCAdd V) L2 L3)
    rw [(LCAdd_spec V).2.2 L1 L2 h1m h2m, (LCAdd_spec V).2.2 _ L3 h12m h3m,
        (LCAdd_spec V).2.2 L2 L3 h2m h3m, (LCAdd_spec V).2.2 L1 _ h1m h23m]
    exact (th40 (mem_LinComb_iff.mp h1m) (mem_LinComb_iff.mp h2m) (mem_LinComb_iff.mp h3m)).symm
  · -- right_zeroed
    intro L hL
    have hLm := mem_of_isElem hne hL
    change BINOP_1.apply2 (LCAdd V) L (ZeroLC V.toOneSorted) = L
    rw [(LCAdd_spec V).2.2 L _ hLm (mem_LinComb_iff.mpr (ZeroLC_isLinearCombination V))]
    exact (th41 (mem_LinComb_iff.mp hLm)).1
  · -- right_complementable
    intro L hL
    have hLm := mem_of_isElem hne hL
    have hnegm := mem_LinComb_iff.mpr (lcNeg_isLinearCombination (mem_LinComb_iff.mp hLm))
    refine ⟨lcNeg V.toOneSorted L, SUBSET_1.isElement_of hnegm, ?_⟩
    change BINOP_1.apply2 (LCAdd V) L (lcNeg V.toOneSorted L) = ZeroLC V.toOneSorted
    rw [(LCAdd_spec V).2.2 L _ hLm hnegm]
    exact th57 (mem_LinComb_iff.mp hLm)
  · -- vector-distributive
    intro a L1 L2 ha h1 h2
    have h1m := mem_of_isElem hne h1
    have h2m := mem_of_isElem hne h2
    have haR := (XREAL_0.def1 a).mp ha
    have h12m := mem_LinComb_iff.mpr (lcAdd_isLinearCombination (mem_LinComb_iff.mp h1m) (mem_LinComb_iff.mp h2m))
    have ha1m := mem_LinComb_iff.mpr (lcSmul_isLinearCombination ha (mem_LinComb_iff.mp h1m))
    have ha2m := mem_LinComb_iff.mpr (lcSmul_isLinearCombination ha (mem_LinComb_iff.mp h2m))
    change BINOP_1.apply2 (LCMult V) a (BINOP_1.apply2 (LCAdd V) L1 L2) =
      BINOP_1.apply2 (LCAdd V) (BINOP_1.apply2 (LCMult V) a L1) (BINOP_1.apply2 (LCMult V) a L2)
    rw [(LCAdd_spec V).2.2 L1 L2 h1m h2m, (LCMult_spec V).2.2 a _ haR h12m,
        (LCMult_spec V).2.2 a L1 haR h1m, (LCMult_spec V).2.2 a L2 haR h2m,
        (LCAdd_spec V).2.2 _ _ ha1m ha2m]
    exact th46 ha (mem_LinComb_iff.mp h1m) (mem_LinComb_iff.mp h2m)
  · -- scalar-distributive
    intro a b L ha hb hL
    have hLm := mem_of_isElem hne hL
    have haR := (XREAL_0.def1 a).mp ha
    have hbR := (XREAL_0.def1 b).mp hb
    have habR := (XREAL_0.def1 _).mp (XREAL_0.add_isReal ha hb)
    have haLm := mem_LinComb_iff.mpr (lcSmul_isLinearCombination ha (mem_LinComb_iff.mp hLm))
    have hbLm := mem_LinComb_iff.mpr (lcSmul_isLinearCombination hb (mem_LinComb_iff.mp hLm))
    change BINOP_1.apply2 (LCMult V) (a +ᶜ b) L =
      BINOP_1.apply2 (LCAdd V) (BINOP_1.apply2 (LCMult V) a L) (BINOP_1.apply2 (LCMult V) b L)
    rw [(LCMult_spec V).2.2 _ L habR hLm, (LCMult_spec V).2.2 a L haR hLm,
        (LCMult_spec V).2.2 b L hbR hLm, (LCAdd_spec V).2.2 _ _ haLm hbLm]
    exact th45 ha hb (mem_LinComb_iff.mp hLm)
  · -- scalar-associative
    intro a b L ha hb hL
    have hLm := mem_of_isElem hne hL
    have haR := (XREAL_0.def1 a).mp ha
    have hbR := (XREAL_0.def1 b).mp hb
    have habR := (XREAL_0.def1 _).mp (XREAL_0.mul_isReal ha hb)
    have hbLm := mem_LinComb_iff.mpr (lcSmul_isLinearCombination hb (mem_LinComb_iff.mp hLm))
    change BINOP_1.apply2 (LCMult V) (a *ᶜ b) L =
      BINOP_1.apply2 (LCMult V) a (BINOP_1.apply2 (LCMult V) b L)
    rw [(LCMult_spec V).2.2 _ L habR hLm, (LCMult_spec V).2.2 b L hbR hLm,
        (LCMult_spec V).2.2 a _ haR hbLm]
    exact (th47 ha hb (mem_LinComb_iff.mp hLm)).symm
  · -- scalar-unital
    intro L hL
    have hLm := mem_of_isElem hne hL
    change BINOP_1.apply2 (LCMult V) FUNCT_3.one L = L
    rw [(LCMult_spec V).2.2 FUNCT_3.one L one_mem_REAL hLm]
    exact th48 (mem_LinComb_iff.mp hLm)

/-- `RLVECT_2:58`: `(LC_RLSpace V).carrier = LinComb V`. -/
theorem th58 (V : STRUCT_0.ZeroStr.{u}) : (LC_RLSpace V).carrier = LinComb V := rfl

/-- `RLVECT_2:59`: `0.(LC_RLSpace V) = ZeroLC V`. -/
theorem th59 (V : STRUCT_0.ZeroStr.{u}) :
    STRUCT_0.zero (LC_RLSpace V).toZeroStr = ZeroLC V.toOneSorted := rfl

/-- `RLVECT_2:60`: `(LC_RLSpace V).addF = LCAdd V`. -/
theorem th60 (V : STRUCT_0.ZeroStr.{u}) : (LC_RLSpace V).addF = LCAdd V := rfl

/-- `RLVECT_2:61`: `(LC_RLSpace V).Mult = LCMult V`. -/
theorem th61 (V : STRUCT_0.ZeroStr.{u}) : (LC_RLSpace V).Mult = LCMult V := rfl

/-- `RLVECT_2:62` (`Th62`): addition in `LC_RLSpace(V)` agrees with `lcAdd`. -/
theorem th62 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (h1 : isLinearCombination V L1) (h2 : isLinearCombination V L2) :
    ALGSTR_0.add (LC_RLSpace V).toAddMagma L1 L2 = lcAdd V.toOneSorted L1 L2 :=
  (LCAdd_spec V).2.2 L1 L2 (mem_LinComb_iff.mpr h1) (mem_LinComb_iff.mpr h2)

/-- `RLVECT_2:63` (`Th63`): scalar multiplication in `LC_RLSpace(V)` agrees with `lcSmul`. -/
theorem th63 {V : STRUCT_0.ZeroStr.{u}} {a L : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hL : isLinearCombination V L) :
    RLVECT_1.smul (LC_RLSpace V) a L = lcSmul V.toOneSorted a L :=
  (LCMult_spec V).2.2 a L ((XREAL_0.def1 a).mp ha) (mem_LinComb_iff.mpr hL)

/-- `RLVECT_2:64` (`Th64`): negation in `LC_RLSpace(V)` agrees with `lcNeg`. -/
theorem th64 {V : STRUCT_0.ZeroStr.{u}} {L : TarskiSet.{u}}
    (hL : isLinearCombination V L) :
    ALGSTR_0.neg (LC_RLSpace V).toAddLoopStr L = lcNeg V.toOneSorted L := by
  have hS := LC_RLSpace_isRealLinearSpace V
  have hLm : STRUCT_0.isElement L (LC_RLSpace V).toOneSorted := mem_elem (mem_LinComb_iff.mpr hL)
  have hneg : ALGSTR_0.add (LC_RLSpace V).toAddMagma (lcNeg V.toOneSorted L) L =
      STRUCT_0.zero (LC_RLSpace V).toZeroStr := by
    rw [th62 (lcNeg_isLinearCombination hL) hL, th39 (lcNeg_isLinearCombination hL) hL]
    exact th57 hL
  exact (RLVECT_1.th6 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1
    (mem_elem (mem_LinComb_iff.mpr (lcNeg_isLinearCombination hL))) hLm hneg).symm

/-- `RLVECT_2:65`: subtraction in `LC_RLSpace(V)` agrees with `lcSub`. -/
theorem th65 {V : STRUCT_0.ZeroStr.{u}} {L1 L2 : TarskiSet.{u}}
    (h1 : isLinearCombination V L1) (h2 : isLinearCombination V L2) :
    ALGSTR_0.sub (LC_RLSpace V).toAddLoopStr L1 L2 = lcSub V.toOneSorted L1 L2 := by
  change ALGSTR_0.add (LC_RLSpace V).toAddMagma L1 (ALGSTR_0.neg (LC_RLSpace V).toAddLoopStr L2) = _
  rw [th64 h2, th62 h1 (lcNeg_isLinearCombination h2)]
  rfl

/-- `RLVECT_2:Def20`: `LC_RLSpace_sub V A` — the subspace of `LC_RLSpace(V)` consisting
    of all linear combinations of `A`. -/
noncomputable def LC_RLSpace_sub (V : STRUCT_0.ZeroStr.{u}) (A : TarskiSet.{u}) :
    RLVECT_1.RLSStruct.{u} :=
  let S := Classical.choose (XBOOLE_0.sch_separation (LinComb V)
    (fun L => isLinearCombinationOf V A L))
  have hSsub : S ⊆ (LC_RLSpace V).carrier := fun x hx =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation (LinComb V)
      (fun L => isLinearCombinationOf V A L)) x).mp hx).1
  have hSne : S ≠ ∅ := by
    intro h
    have h0 : ZeroLC V.toOneSorted ∈ S :=
      (Classical.choose_spec (XBOOLE_0.sch_separation (LinComb V)
        (fun L => isLinearCombinationOf V A L)) (ZeroLC V.toOneSorted)).mpr
        ⟨mem_LinComb_iff.mpr (ZeroLC_isLinearCombination V), th22 V A⟩
    rw [h] at h0
    exact (XBOOLE_0.empty_iff _).mp h0
  have hScl : RLSUB_1.isLinearlyClosed (LC_RLSpace V) S := by
    have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (LinComb V)
      (fun L => isLinearCombinationOf V A L))
    constructor
    · intro L1 L2 h1 h2
      have h1' := (hsp L1).mp h1
      have h2' := (hsp L2).mp h2
      rw [th62 h1'.2.1 h2'.2.1]
      exact (hsp _).mpr ⟨mem_LinComb_iff.mpr (lcAdd_isLinearCombination h1'.2.1 h2'.2.1),
        th38 h1'.2 h2'.2⟩
    · intro a L ha hL
      have hL' := (hsp L).mp hL
      rw [th63 ha hL'.2.1]
      exact (hsp _).mpr ⟨mem_LinComb_iff.mpr (lcSmul_isLinearCombination ha hL'.2.1),
        th44 ha hL'.2⟩
  RLSUB_1.mkSubspace (LC_RLSpace_isRealLinearSpace V) hSsub hSne hScl

theorem LC_RLSpace_sub_isSubspace (V : STRUCT_0.ZeroStr.{u}) (A : TarskiSet.{u}) :
    RLSUB_1.isSubspace (LC_RLSpace_sub V A) (LC_RLSpace V) := by
  unfold LC_RLSpace_sub
  exact RLSUB_1.th24 (LC_RLSpace_isRealLinearSpace V) _ _ _

theorem mem_LC_RLSpace_sub_iff {V : STRUCT_0.ZeroStr.{u}} {A L : TarskiSet.{u}} :
    L ∈ (LC_RLSpace_sub V A).carrier ↔ isLinearCombinationOf V A L := by
  unfold LC_RLSpace_sub RLSUB_1.mkSubspace
  dsimp only
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (LinComb V)
    (fun L => isLinearCombinationOf V A L)) L
  constructor
  · intro h; exact (hsp.mp h).2
  · intro h; exact hsp.mpr ⟨mem_LinComb_iff.mpr h.1, h⟩

-- ============================================================================
-- FinSequence Sums in Vector Spaces over a Ring R (RLVECT_2:66–71)
-- ============================================================================

/-- `RLVECT_2:66` (`Th66`): in a `VectSpStr` over a ring `R`,
    `(∀ k ∈ dom F, F.k = a * G.k) → Sum F = a * Sum G`. -/
theorem th66 {R : ALGSTR_0.DoubleLoopStr.{u}} (hRne : R.carrier ≠ ∅)
    (hRass : RLVECT_1.isAddAssociative R.toAddMagma)
    (hR0 : RLVECT_1.isRightZeroed R.toAddLoopStr)
    (hRrc : ALGSTR_0.isRightComplementable R.toAddLoopStr)
    {V : VECTSP_1.VectSpStr R.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a F G : TarskiSet.{u}} (ha : STRUCT_0.isElement a R.toOneSorted)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply F k = VECTSP_1.smul V a (FUNCT_1.apply G k)) :
    RLVECT_1.Sum V.toAddLoopStr F = VECTSP_1.smul V a (RLVECT_1.Sum V.toAddLoopStr G) := by
  have hne := hV.1
  rcases RLVECT_1.def12_exists hne hF with ⟨f, _, hSumF, hf0, hfs⟩
  rcases RLVECT_1.def12_exists hne hG with ⟨g, hgfn, hSumG, hg0, hgs⟩
  have hlenNat := FINSEQ_1.len_isNatural hF.1
  have ha0 : VECTSP_1.smul V a (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr :=
    (VECTSP_1.th14 hRne hRass hR0 hRrc hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
      hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2 ha V.zeroF_elem).2.2
  have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f j = VECTSP_1.smul V a (FUNCT_1.apply g j) := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f j = VECTSP_1.smul V a (FUNCT_1.apply g j)) ?_ ?_
    · intro _; rw [hf0, hg0, ha0]
    · intro j hjn ih hle
      have hj := nat_mem_omega hjn
      have hjlt := lt_of_lt_of_le_nat hjn (NAT_1.add_isNatural hjn one_isNat) hlenNat
        (nat_lt_succ_self hjn) hle
      have hDomF : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
        rw [finseq_dom_eq_Seg hF.1]; exact succ_mem_Seg hjn hle
      have hDomG : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := by
        rw [finseq_dom_eq_Seg hG.1, ← hlen]; exact succ_mem_Seg hjn hle
      have hgj : STRUCT_0.isElement (FUNCT_1.apply g j) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hgfn hne hj)
      have hGj1 : STRUCT_0.isElement (FUNCT_1.apply G (j +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (finseq_apply_mem hG hDomG)
      rw [hfs j hjn hjlt, hgs j hjn (hlen ▸ hjlt), ih hjlt.1, hpt _ hDomF]
      exact (hV.2.2.2.2.2.1 a _ _ ha hgj hGj1).symm
  rw [hSumF, hSumG, ← hlen]
  exact hInd _ hlenNat (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenNat)))

/-- `RLVECT_2:67`: `(∀ k ∈ dom F, G.k = a * F.k) → Sum G = a * Sum F`. -/
theorem th67 {R : ALGSTR_0.DoubleLoopStr.{u}} (hRne : R.carrier ≠ ∅)
    (hRass : RLVECT_1.isAddAssociative R.toAddMagma)
    (hR0 : RLVECT_1.isRightZeroed R.toAddLoopStr)
    (hRrc : ALGSTR_0.isRightComplementable R.toAddLoopStr)
    {V : VECTSP_1.VectSpStr R.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a F G : TarskiSet.{u}} (ha : STRUCT_0.isElement a R.toOneSorted)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply G k = VECTSP_1.smul V a (FUNCT_1.apply F k)) :
    RLVECT_1.Sum V.toAddLoopStr G = VECTSP_1.smul V a (RLVECT_1.Sum V.toAddLoopStr F) := by
  apply th66 hRne hRass hR0 hRrc hV ha hG hF hlen.symm
  intro k hk
  have hkF : k ∈ RELAT_1.dom F := by
    rw [finseq_dom_eq_Seg hF.1, hlen, ← finseq_dom_eq_Seg hG.1]; exact hk
  exact hpt k hkF

/-- `RLVECT_2:68`: pointwise difference in a `VectSpStr` has sum `Sum F - Sum G`. -/
theorem th68 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr R.toOneSorted}
    (hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    {F G H : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hH : FINSEQ_1.isFinSequenceOf V.carrier H)
    (hlenFG : FINSEQ_1.len F = FINSEQ_1.len G)
    (hlenFH : FINSEQ_1.len F = FINSEQ_1.len H)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply H k = ALGSTR_0.sub V.toAddLoopStr (FUNCT_1.apply F k) (FUNCT_1.apply G k)) :
    RLVECT_1.Sum V.toAddLoopStr H =
      ALGSTR_0.sub V.toAddLoopStr (RLVECT_1.Sum V.toAddLoopStr F) (RLVECT_1.Sum V.toAddLoopStr G) :=
  th5 hne hab hass h0 hrc hF hG hH hlenFG hlenFH hpt

/-- `RLVECT_2:69`: `a * Sum(<*>) = 0.V` in a `VectSpStr`. -/
theorem th69 {R : ALGSTR_0.DoubleLoopStr.{u}} (hRne : R.carrier ≠ ∅)
    (hRass : RLVECT_1.isAddAssociative R.toAddMagma)
    (hR0 : RLVECT_1.isRightZeroed R.toAddLoopStr)
    (hRrc : ALGSTR_0.isRightComplementable R.toAddLoopStr)
    {V : VECTSP_1.VectSpStr R.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a R.toOneSorted) :
    VECTSP_1.smul V a (RLVECT_1.Sum V.toAddLoopStr (FINSEQ_1.emptySeq V.carrier)) =
      STRUCT_0.zero V.toZeroStr := by
  rw [RLVECT_1.th43 hV.1]
  exact (VECTSP_1.th14 hRne hRass hR0 hRrc hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
    hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2 ha V.zeroF_elem).2.2

/-- `RLVECT_2:70`: `a * Sum<* v, u *> = a * v + a * u` in a `VectSpStr`. -/
theorem th70 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr R.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a v u : TarskiSet.{u}} (ha : STRUCT_0.isElement a R.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) (hu : STRUCT_0.isElement u V.toOneSorted) :
    VECTSP_1.smul V a (RLVECT_1.Sum V.toAddLoopStr (FINSEQ_1.pairSeq v u)) =
      ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a v) (VECTSP_1.smul V a u) := by
  rw [RLVECT_1.th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hu]
  exact hV.2.2.2.2.2.1 a v u ha hv hu

/-- `RLVECT_2:71`: `a * Sum<* v, u, w *> = a * v + a * u + a * w` in a `VectSpStr`. -/
theorem th71 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr R.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a v u w : TarskiSet.{u}} (ha : STRUCT_0.isElement a R.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    VECTSP_1.smul V a (RLVECT_1.Sum V.toAddLoopStr (FINSEQ_1.tripleSeq v u w)) =
      ALGSTR_0.add V.toAddMagma
        (ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a v) (VECTSP_1.smul V a u))
        (VECTSP_1.smul V a w) := by
  rw [RLVECT_1.th46 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hu hw,
      hV.2.2.2.2.2.1 a _ w ha (ALGSTR_0.add_isElement V.toAddMagma hv hu) hw,
      hV.2.2.2.2.2.1 a v u ha hv hu]

end RLVECT_2


