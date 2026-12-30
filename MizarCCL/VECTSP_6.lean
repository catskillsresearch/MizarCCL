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
public import MizarCCL.FUNCT_3
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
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
public import MizarCCL.RLVECT_2
public import MizarCCL.VECTSP_1
public import MizarCCL.VECTSP_4

/-!
# VECTSP_6 — Linear Combinations in Vector Space

Lean 4 translation of Mizar `VECTSP_6` (`vendor/mml/vectsp_6.miz`).
-/

@[expose] public section

namespace VECTSP_6

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem zero_mem_F {F : STRUCT_0.ZeroStr.{u}} (hne : F.carrier ≠ ∅) :
    STRUCT_0.zero F ∈ F.carrier :=
  elem_mem hne F.zeroF_elem

private theorem one_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅) :
    STRUCT_0.one F.toOneStr ∈ F.carrier :=
  elem_mem hne F.oneF_elem

private theorem add_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅)
    {a b : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) :
    ALGSTR_0.add F.toAddMagma a b ∈ F.carrier :=
  elem_mem hne (ALGSTR_0.add_isElement F.toAddMagma (mem_elem ha) (mem_elem hb))

private theorem neg_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅)
    {a : TarskiSet.{u}} : ALGSTR_0.neg F.toAddLoopStr a ∈ F.carrier :=
  elem_mem hne (ALGSTR_0.neg_isElement F.toAddLoopStr a)

private theorem mul_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅)
    {a b : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) :
    ALGSTR_0.mul F.toMultMagma a b ∈ F.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement F.toMultMagma (mem_elem ha) (mem_elem hb))

private theorem add_mem_V {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hne : V.carrier ≠ ∅) {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ V.carrier :=
  elem_mem hne (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hu) (mem_elem hv))

private theorem smul_mem_V {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hFne : F.carrier ≠ ∅) (hVne : V.carrier ≠ ∅)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ V.carrier) :
    VECTSP_1.smul V a v ∈ V.carrier :=
  elem_mem hVne (VECTSP_1.smul_isElement V hFne hVne (mem_elem ha) (mem_elem hv))

private theorem omega_ne_empty : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural
  rw [h] at h0
  exact (XBOOLE_0.empty_iff _).mp h0

private theorem finseq_dom_eq_Seg {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) :=
  (FINSEQ_1.def3 hp).symm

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
    (hfn : FUNCT_1.isFunction f) (_h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (RELAT_1.converse f) := by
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
  intro x hx; exact ((FINSEQ_1.def1 n x).mp hx).1

private theorem sub_Fin_mem {X A B : TarskiSet.{u}}
    (hB : B ∈ FINSUB_1.Fin X) (hAB : A ⊆ B) : A ∈ FINSUB_1.Fin X := by
  have ⟨hBX, hBfin⟩ := (FINSUB_1.def5 X B).mp hB
  exact (FINSUB_1.def5 X A).mpr ⟨XBOOLE_1.th1 hAB hBX, FINSET_1.subset_isFinite hAB hBfin⟩

private theorem finseq_apply_mem {D p i : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hi : i ∈ RELAT_1.dom p) :
    FUNCT_1.apply p i ∈ D :=
  hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩)

private theorem add_comm_binop {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) : BINOP_1.isCommutative V.addF V.carrier :=
  fun a b ha hb => hab a b ha hb

private theorem add_assoc_binop {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) : BINOP_1.isAssociative V.addF V.carrier :=
  fun a b c ha hb hc => (hass a b c ha hb hc).symm

private theorem add_is_unity {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    BINOP_1.is_a_unity_wrt (STRUCT_0.zero V.toZeroStr) V.addF V.carrier := by
  constructor
  · intro a ha; exact (hab _ _ V.zeroF_elem ha).trans (h0 a ha)
  · intro a ha; exact h0 a ha

private theorem add_has_unity {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    SETWISEO.isHavingAUnity V.addF V.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, V.zeroF_elem, add_is_unity hab h0⟩

private theorem add_unity_eq_zero {V : ALGSTR_0.AddLoopStr.{u}} (_hne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (h0 : RLVECT_1.isRightZeroed V) :
    SETWISEO.unity V.addF V.carrier = STRUCT_0.zero V.toZeroStr := by
  have hu := add_has_unity _hne hab h0
  exact BINOP_1.th10 (SETWISEO.unity_isElement hu) V.zeroF_elem
    (SETWISEO.unity_spec hu) (add_is_unity hab h0)

private theorem setwiseFold_congr_set {F X Y B1 B2 f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hB1 : B1 ∈ FINSUB_1.Fin X) (hB2 : B2 ∈ FINSUB_1.Fin X) (heq : B1 = B2) :
    SETWISEO.setwiseFold F B1 f X Y hY hB1 = SETWISEO.setwiseFold F B2 f X Y hY hB2 := by
  subst heq; rfl

private theorem setwiseFold_mem_any {F X Y B f : TarskiSet.{u}}
    (hX : X ≠ ∅) (hY : Y ≠ ∅) (hB : B ∈ FINSUB_1.Fin X)
    (hF : BINOP_1.isBinOp F Y) (hf : FUNCT_2.isFunctionOf f X Y)
    (hc : BINOP_1.isCommutative F Y) (ha : BINOP_1.isAssociative F Y)
    (hu : SETWISEO.isHavingAUnity F Y) :
    SETWISEO.setwiseFold F B f X Y hY hB ∈ Y := by
  rcases Classical.em (B = ∅) with rfl | hneB
  · rw [setwiseFold_congr_set hY hB (SETWISEO.empty_mem_Fin X) rfl]
    change SETWISEO.setwiseFold F (SETWISEO.emptyFin X) f X Y hY (SETWISEO.empty_mem_Fin X) ∈ Y
    rw [SETWISEO.th31 hX hY hF hf hc ha hu]
    exact SUBSET_1.isElement_mem (fun h => hY (XBOOLE_0.empty_eq h)) (SETWISEO.unity_isElement hu)
  · exact SETWISEO.setwiseFold_mem hY hB hneB hF hf

private theorem fold_empty {V : ALGSTR_0.AddLoopStr.{u}} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f V.carrier V.carrier) (hE : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin V.carrier) :
    SETWISEO.setwiseFold V.addF ∅ f V.carrier V.carrier hVne hE = STRUCT_0.zero V.toZeroStr := by
  rw [setwiseFold_congr_set hVne hE (SETWISEO.empty_mem_Fin V.carrier) rfl]
  exact (SETWISEO.th31 hVne hVne V.addF_binOp hf (add_comm_binop hVne hab)
    (add_assoc_binop hVne hass) (add_has_unity hVne hab h0)).trans (add_unity_eq_zero hVne hab h0)

private theorem fold_insert_disjoint {V : ALGSTR_0.AddLoopStr.{u}} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V) {f X x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f V.carrier V.carrier)
    (hX : X ∈ FINSUB_1.Fin V.carrier) (hxV : x ∈ V.carrier) (hxX : x ∉ X)
    (hUX : X ∪ TARSKI.singleton x ∈ FINSUB_1.Fin V.carrier) :
    SETWISEO.setwiseFold V.addF (X ∪ TARSKI.singleton x) f V.carrier V.carrier hVne hUX =
      ALGSTR_0.add V.toAddMagma
        (SETWISEO.setwiseFold V.addF X f V.carrier V.carrier hVne hX)
        (FUNCT_1.apply f x) := by
  have hS := SETWISEO.singleton_mem_Fin hVne hxV
  have hdisj : XBOOLE_0.misses X (TARSKI.singleton x) := by
    apply TARSKI.extensionality; intro y
    rw [XBOOLE_0.def4, TARSKI.def1]
    exact ⟨fun ⟨hyX, hyx⟩ => False.elim (hxX (hyx ▸ hyX)), fun h => False.elim ((XBOOLE_0.empty_iff y).mp h)⟩
  rw [setwiseFold_congr_set hVne hUX (SETWISEO.union_mem_Fin hX hS) rfl,
      SETWOP_2.th4 hVne hVne V.addF_binOp hf hX hS
        (add_comm_binop hVne hab) (add_assoc_binop hVne hass) (Or.inr (add_has_unity hVne hab h0)) hdisj,
      SETWISEO.th17 hVne hVne hxV V.addF_binOp hf (add_comm_binop hVne hab) (add_assoc_binop hVne hass)]
  rfl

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
    · rename_i hkd; exact finseq_apply_mem hF hkd
    · exact elem_mem hne V.zeroF_elem
  have hrel : RELSET_1.isRelationOf F' ORDINAL1.omega V.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ ORDINAL1.omega := hdom ▸ (RELAT_1.dom_iff F' x).mpr ⟨y, hz⟩
    have hy : y ∈ V.carrier := hrng y ((RELAT_1.rng_iff F' y).mpr ⟨x, hz⟩)
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  refine ⟨F', ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hne⟩, fun k hk => ?_⟩
  have hko : k ∈ ORDINAL1.omega := by
    rw [finseq_dom_eq_Seg hF.1] at hk
    exact ((FINSEQ_1.def1 _ k).mp hk).1
  rw [happ k hko, ite_eq_left hk]

-- ============================================================================
-- Section 1: Linear Combinations, Carrier, ZeroLC (Def1 - Def4, Th1 - Th7)
-- ============================================================================

/-- Mizar `VECTSP_6:def 1`: `L` is a `Linear_Combination of V`. -/
def isLinearCombination (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf L V.carrier GF.carrier ∧
  ∃ T, T ⊆ V.carrier ∧ FINSET_1.isFinite T ∧
    ∀ v, v ∈ V.carrier → v ∉ T → FUNCT_1.apply L v = STRUCT_0.zero GF

/-- Mizar `VECTSP_6:def 2`: `Carrier(L) = {v ∈ V : L.v ≠ 0.GF}`. -/
noncomputable def Carrier (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier (fun v => FUNCT_1.apply L v ≠ STRUCT_0.zero GF))

theorem mem_Carrier_iff {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L v : TarskiSet.{u}} :
    v ∈ Carrier GF V L ↔ v ∈ V.carrier ∧ FUNCT_1.apply L v ≠ STRUCT_0.zero GF :=
  Classical.choose_spec (XBOOLE_0.sch_separation V.carrier (fun v => FUNCT_1.apply L v ≠ STRUCT_0.zero GF)) v

theorem Carrier_subset (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L : TarskiSet.{u}) : Carrier GF V L ⊆ V.carrier :=
  fun _ hv => (mem_Carrier_iff.mp hv).1

theorem Carrier_mem_Fin {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L : TarskiSet.{u}} (hL : isLinearCombination GF V L) :
    Carrier GF V L ∈ FINSUB_1.Fin V.carrier := by
  rcases hL.2 with ⟨T, _, hTfin, hTz⟩
  refine (FINSUB_1.def5 V.carrier _).mpr ⟨Carrier_subset GF V L, FINSET_1.subset_isFinite ?_ hTfin⟩
  intro v hv
  rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
  exact Classical.byContradiction fun hnt => hne (hTz v hvV hnt)

theorem lc_apply_mem {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L v : TarskiSet.{u}}
    (hL : isLinearCombination GF V L) (hv : v ∈ V.carrier) :
    FUNCT_1.apply L v ∈ GF.carrier :=
  FUNCT_2.th5 hL.1 hFne hv

/-- Mizar `VECTSP_6:1`: `x ∈ Carrier(L) ↔ ∃ v ∈ V, x = v ∧ L.v ≠ 0.GF`. -/
theorem th1 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L x : TarskiSet.{u}} :
    x ∈ Carrier GF V L ↔ ∃ v, v ∈ V.carrier ∧ x = v ∧ FUNCT_1.apply L v ≠ STRUCT_0.zero GF := by
  rw [mem_Carrier_iff]
  exact ⟨fun ⟨hx, hne⟩ => ⟨x, hx, rfl, hne⟩, fun ⟨_, hv, hxv, hne⟩ => hxv ▸ ⟨hv, hne⟩⟩

/-- Mizar `VECTSP_6:2`: `L.v = 0.GF ↔ v ∉ Carrier(L)`. -/
theorem th2 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply L v = STRUCT_0.zero GF ↔ v ∉ Carrier GF V L := by
  rw [mem_Carrier_iff]
  exact ⟨fun h ⟨_, hne⟩ => hne h, fun h => Classical.byContradiction fun hne => h ⟨hv, hne⟩⟩

/-- Mizar `VECTSP_6:def 3`: `ZeroLC(V) = V --> 0.GF`. -/
noncomputable def ZeroLC (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    TarskiSet.{u} :=
  FUNCOP_1.mapsTo V.carrier (STRUCT_0.zero GF)

theorem ZeroLC_isFunctionOf {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    FUNCT_2.isFunctionOf (ZeroLC GF V) V.carrier GF.carrier := by
  unfold ZeroLC
  have hfn := FUNCOP_1.mapsTo_isFunction V.carrier (STRUCT_0.zero GF)
  have hdom := (FUNCOP_1.th13 V.carrier (STRUCT_0.zero GF)).1
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.mapsTo V.carrier (STRUCT_0.zero GF)) V.carrier GF.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy : y = STRUCT_0.zero GF :=
      (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (FUNCOP_1.th7 hx)
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ zero_mem_F hFne⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hFne⟩

/-- Mizar `VECTSP_6:3`: `ZeroLC(V).v = 0.GF`. -/
theorem th3 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply (ZeroLC GF V) v = STRUCT_0.zero GF :=
  FUNCOP_1.th7 hv

theorem Carrier_ZeroLC (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    Carrier GF V (ZeroLC GF V) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro v
  rw [mem_Carrier_iff]
  exact ⟨fun ⟨hv, hne⟩ => False.elim (hne (th3 hv)), fun h => False.elim ((XBOOLE_0.empty_iff v).mp h)⟩

theorem ZeroLC_isLinearCombination {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    isLinearCombination GF V (ZeroLC GF V) :=
  ⟨ZeroLC_isFunctionOf hFne V, ∅, XBOOLE_1.th2, FINSET_1.empty_isFinite, fun _ hv _ => th3 hv⟩

/-- Mizar `VECTSP_6:def 7` (redef): extensionality of linear combinations. -/
theorem lc_ext {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF V L1) (hL2 : isLinearCombination GF V L2)
    (h : ∀ v, v ∈ V.carrier → FUNCT_1.apply L1 v = FUNCT_1.apply L2 v) :
    L1 = L2 :=
  FUNCT_1.th2 hL1.1.1.1 hL2.1.1.1
    ((hL1.1.2.1 hFne).trans (hL2.1.2.1 hFne).symm)
    (fun v hv => h v (hL1.1.2.1 hFne ▸ hv))

/-- Mizar `VECTSP_6:def 4`: `L` is a `Linear_Combination of A`. -/
def isLinearCombinationOf (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (A L : TarskiSet.{u}) : Prop :=
  isLinearCombination GF V L ∧ Carrier GF V L ⊆ A

/-- Mizar `VECTSP_6:4`: `A ⊆ B → L is LC of A → L is LC of B`. -/
theorem th4 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {A B L : TarskiSet.{u}} (hAB : A ⊆ B) (hL : isLinearCombinationOf GF V A L) :
    isLinearCombinationOf GF V B L :=
  ⟨hL.1, XBOOLE_1.th1 hL.2 hAB⟩

/-- Mizar `VECTSP_6:5`: `ZeroLC(V) is Linear_Combination of A`. -/
theorem th5 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) (A : TarskiSet.{u}) :
    isLinearCombinationOf GF V A (ZeroLC GF V) :=
  ⟨ZeroLC_isLinearCombination hFne V, Carrier_ZeroLC GF V ▸ XBOOLE_1.th2⟩

/-- Mizar `VECTSP_6:6`: every `Linear_Combination of ∅` equals `ZeroLC(V)`. -/
theorem th6 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombinationOf GF V (∅ : TarskiSet.{u}) L) :
    L = ZeroLC GF V := by
  apply lc_ext hFne hL.1 (ZeroLC_isLinearCombination hFne V)
  intro v hv
  rw [th3 hv]
  exact (th2 hv).mpr fun hC => (XBOOLE_0.empty_iff v).mp (hL.2 v hC)

/-- Mizar `VECTSP_6:7`: `L is Linear_Combination of Carrier(L)`. -/
theorem th7 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L : TarskiSet.{u}} (hL : isLinearCombination GF V L) :
    isLinearCombinationOf GF V (Carrier GF V L) L :=
  ⟨hL, fun _ h => h⟩

-- ============================================================================
-- Section 2: Application `f (#) F` to FinSequences (Def5, Th8 - Th13)
-- ============================================================================

/-- Mizar `VECTSP_6:def 5`: `f (#) F`, scaling each entry `F.i` by `f.(F.i)`. -/
noncomputable def lcApply {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (f F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom F)
    (fun i => VECTSP_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i)))

theorem lcApply_spec {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (f F : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcApply V f F) ∧
    RELAT_1.dom (lcApply V f F) = RELAT_1.dom F ∧
    ∀ i, i ∈ RELAT_1.dom F →
      FUNCT_1.apply (lcApply V f F) i =
        VECTSP_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom F)
    (fun i => VECTSP_1.smul V (FUNCT_1.apply f (FUNCT_1.apply F i)) (FUNCT_1.apply F i)))

theorem lcApply_isFinSequenceOf {GF : STRUCT_0.OneSorted.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF} (hVne : V.carrier ≠ ∅)
    {f F : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f V.carrier GF.carrier)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    FINSEQ_1.isFinSequenceOf V.carrier (lcApply V f F) ∧
    FINSEQ_1.len (lcApply V f F) = FINSEQ_1.len F := by
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f F
  have hfs : FINSEQ_1.isFinSequence (lcApply V f F) := by
    refine ⟨hfn, FINSEQ_1.len F, FINSEQ_1.len_isNatural hF.1, ?_⟩
    rw [hdom]; exact finseq_dom_eq_Seg hF.1
  have hrng : RELAT_1.rng (lcApply V f F) ⊆ V.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨i, hi, rfl⟩
    rw [hdom] at hi
    rw [happ i hi]
    have hFi : FUNCT_1.apply F i ∈ V.carrier := finseq_apply_mem hF hi
    exact smul_mem_V hFne hVne (FUNCT_2.th5 hf hFne hFi) hFi
  have hlen : FINSEQ_1.len (lcApply V f F) = FINSEQ_1.len F :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hF.1)
      ((finseq_dom_eq_Seg hfs).symm.trans (hdom.trans (finseq_dom_eq_Seg hF.1)))
  exact ⟨⟨hfs, hrng⟩, hlen⟩

/-- Mizar `VECTSP_6:8`: `i ∈ dom F ∧ v = F.i → (f (#) F).i = f.v * v`. -/
theorem th8 {GF : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} GF}
    {f F i v : TarskiSet.{u}} (hi : i ∈ RELAT_1.dom F) (hv : v = FUNCT_1.apply F i) :
    FUNCT_1.apply (lcApply V f F) i = VECTSP_1.smul V (FUNCT_1.apply f v) v := by
  rw [(lcApply_spec V f F).2.2 i hi, ← hv]

/-- Mizar `VECTSP_6:9`: `f (#) <*> = <*>`. -/
theorem th9 {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF) (f : TarskiSet.{u}) :
    lcApply V f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have ⟨hfn, hdom, _⟩ := lcApply_spec V f ∅
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ RELAT_1.dom (∅ : TarskiSet.{u}) := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    rcases (RELAT_1.dom_iff ∅ x).mp hx with ⟨b, hb⟩
    exact False.elim ((XBOOLE_0.empty_iff _).mp hb)
  · intro hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
    rw [XBOOLE_0.def3]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

/-- Mizar `VECTSP_6:10`: `f (#) <*v*> = <*f.v * v*>`. -/
theorem th10 {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (f v : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.singletonSeq v) =
      FINSEQ_1.singletonSeq (VECTSP_1.smul V (FUNCT_1.apply f v) v) := by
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

/-- Mizar `VECTSP_6:11`: `f (#) <*v1, v2*> = <*f.v1 * v1, f.v2 * v2*>`. -/
theorem th11 {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (f v1 v2 : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.pairSeq v1 v2) =
      FINSEQ_1.pairSeq (VECTSP_1.smul V (FUNCT_1.apply f v1) v1)
        (VECTSP_1.smul V (FUNCT_1.apply f v2) v2) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence v1 v2
  have ⟨hlen, hv1, hv2⟩ := (FINSEQ_1.th44 hp).mp rfl
  have h2n : ORDINAL1.isNatural CARD_1.num2 :=
    ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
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

/-- Mizar `VECTSP_6:12`: `f (#) <*v1, v2, v3*> = <*f.v1 * v1, f.v2 * v2, f.v3 * v3*>`. -/
theorem th12 {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (f v1 v2 v3 : TarskiSet.{u}) :
    lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3) =
      FINSEQ_1.tripleSeq (VECTSP_1.smul V (FUNCT_1.apply f v1) v1)
        (VECTSP_1.smul V (FUNCT_1.apply f v2) v2)
        (VECTSP_1.smul V (FUNCT_1.apply f v3) v3) := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence v1 v2 v3
  have ⟨hlen, hv1, hv2, hv3⟩ := (FINSEQ_1.th45 ht).mp rfl
  have h2n : ORDINAL1.isNatural CARD_1.num2 :=
    ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  have h3n : ORDINAL1.isNatural CARD_1.num3 := ORDINAL1.succ_isNatural h2n
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f (FINSEQ_1.tripleSeq v1 v2 v3)
  have hseq : FINSEQ_1.isFinSequence (lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3)) :=
    ⟨hfn, CARD_1.num3, h3n, hdom.trans ((finseq_dom_eq_Seg ht).trans (by rw [hlen]))⟩
  have hlen' : FINSEQ_1.len (lcApply V f (FINSEQ_1.tripleSeq v1 v2 v3)) = CARD_1.num3 :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hseq) h3n
      ((finseq_dom_eq_Seg hseq).symm.trans (hdom.trans ((finseq_dom_eq_Seg ht).trans (by rw [hlen]))))
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    refine (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp one_isNat,
      XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNat)), ?_⟩
    have h12 : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) CARD_1.num2 := by
      have h := ((FINSEQ_1.def1 CARD_1.num2 FUNCT_3.one).mp (FINSEQ_1.th2.2.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl))).2.2
      exact h
    have h23 : XXREAL_0.le (CARD_1.num2 : TarskiSet.{u}) CARD_1.num3 := by
      change XXREAL_0.le CARD_1.num2 (ORDINAL1.succ CARD_1.num2)
      rw [NAT_1.th38 h2n]; exact NAT_1.th11 h2n one_isNat
    exact XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNat))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h2n))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h3n)) h12 h23
  have h2dom : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    refine (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp h2n, ?_, ?_⟩
    · exact ((FINSEQ_1.def1 CARD_1.num2 CARD_1.num2).mp (FINSEQ_1.th2.2.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl))).2.1
    · change XXREAL_0.le CARD_1.num2 (ORDINAL1.succ CARD_1.num2)
      rw [NAT_1.th38 h2n]; exact NAT_1.th11 h2n one_isNat
  have h3dom : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
    rw [finseq_dom_eq_Seg ht, hlen]
    refine (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp h3n, ?_,
      XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h3n))⟩
    have h12 := ((FINSEQ_1.def1 CARD_1.num2 CARD_1.num2).mp (FINSEQ_1.th2.2.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl))).2.1
    have h23 : XXREAL_0.le (CARD_1.num2 : TarskiSet.{u}) CARD_1.num3 := by
      change XXREAL_0.le CARD_1.num2 (ORDINAL1.succ CARD_1.num2)
      rw [NAT_1.th38 h2n]; exact NAT_1.th11 h2n one_isNat
    exact XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNat))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h2n))
      (XREAL_0.real_isExtReal (XREAL_0.natural_isReal h3n)) h12 h23
  exact (FINSEQ_1.th45 hseq).mpr
    ⟨hlen', by rw [happ _ h1dom, hv1], by rw [happ _ h2dom, hv2], by rw [happ _ h3dom, hv3]⟩

/-- Mizar `VECTSP_6:13`: `f (#) (F ^ G) = (f (#) F) ^ (f (#) G)`. -/
theorem th13 {GF : STRUCT_0.OneSorted.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF} (hVne : V.carrier ≠ ∅)
    {f F G : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f V.carrier GF.carrier)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) (hG : FINSEQ_1.isFinSequenceOf V.carrier G) :
    lcApply V f (FINSEQ_1.concat F G) = FINSEQ_1.concat (lcApply V f F) (lcApply V f G) := by
  have ⟨hlF, hlenF⟩ := lcApply_isFinSequenceOf hFne hVne hf hF
  have ⟨hlG, hlenG⟩ := lcApply_isFinSequenceOf hFne hVne hf hG
  have hFG : FINSEQ_1.isFinSequence (FINSEQ_1.concat F G) := FINSEQ_1.concat_isFinSequence hF.1 hG.1
  have hlr : FINSEQ_1.isFinSequence (FINSEQ_1.concat (lcApply V f F) (lcApply V f G)) :=
    FINSEQ_1.concat_isFinSequence hlF.1 hlG.1
  have ⟨hfn, hdom, happ⟩ := lcApply_spec V f (FINSEQ_1.concat F G)
  have hdomEq : RELAT_1.dom (lcApply V f (FINSEQ_1.concat F G)) =
      RELAT_1.dom (FINSEQ_1.concat (lcApply V f F) (lcApply V f G)) := by
    rw [hdom, finseq_dom_eq_Seg hFG, finseq_dom_eq_Seg hlr,
        FINSEQ_1.th22 hF.1 hG.1, FINSEQ_1.th22 hlF.1 hlG.1, hlenF, hlenG]
  apply FUNCT_1.th2 hfn hlr.1 hdomEq
  intro i hi
  rw [hdom] at hi
  have hiNat : ORDINAL1.isNatural i :=
    (ORDINAL1.def12 i).mpr ((FINSEQ_1.def1 _ i).mp (finseq_dom_eq_Seg hFG ▸ hi)).1
  rcases FINSEQ_1.th25 hF.1 hG.1 hiNat hi with hiF | ⟨n, hn, hnd, rfl⟩
  · have hiLF : i ∈ RELAT_1.dom (lcApply V f F) := (lcApply_spec V f F).2.1.symm ▸ hiF
    rw [happ i hi, (FINSEQ_1.def7 hF.1 hG.1).2.1 i hiF,
        (FINSEQ_1.def7 hlF.1 hlG.1).2.1 i hiLF, (lcApply_spec V f F).2.2 i hiF]
  · have hnLG : n ∈ RELAT_1.dom (lcApply V f G) := (lcApply_spec V f G).2.1.symm ▸ hnd
    rw [happ _ hi, (FINSEQ_1.def7 hF.1 hG.1).2.2 n hnd, ← hlenF,
        (FINSEQ_1.def7 hlF.1 hlG.1).2.2 n hnLG, (lcApply_spec V f G).2.2 n hnd]

-- ============================================================================
-- Section 3: Sum of a Linear Combination (Def6, Th14 - Th21)
-- ============================================================================

noncomputable def lcTermFn {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun v => VECTSP_1.smul V (FUNCT_1.apply L v) v))

private theorem lcTermFn_spec {GF : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} GF)
    (L : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcTermFn V L) ∧
    RELAT_1.dom (lcTermFn V L) = V.carrier ∧
    ∀ v, v ∈ V.carrier →
      FUNCT_1.apply (lcTermFn V L) v = VECTSP_1.smul V (FUNCT_1.apply L v) v :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun v => VECTSP_1.smul V (FUNCT_1.apply L v) v))

private theorem lcTermFn_isFunctionOf {GF : STRUCT_0.OneSorted.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF} (hVne : V.carrier ≠ ∅)
    {L : TarskiSet.{u}} (hL : FUNCT_2.isFunctionOf L V.carrier GF.carrier) :
    FUNCT_2.isFunctionOf (lcTermFn V L) V.carrier V.carrier := by
  have ⟨hfn, hdom, happ⟩ := lcTermFn_spec V L
  have hrel : RELSET_1.isRelationOf (lcTermFn V L) V.carrier V.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy : y = VECTSP_1.smul V (FUNCT_1.apply L x) x :=
      (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, smul_mem_V hFne hVne (FUNCT_2.th5 hL hFne hx) hx⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hVne⟩

/-- Mizar `VECTSP_6:def 6`: `Sum(L)`, the sum of a linear combination `L` of `V`. -/
noncomputable def SumLC (GF : STRUCT_0.ZeroStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : V.carrier ≠ ∅ ∧ Carrier GF V L ∈ FINSUB_1.Fin V.carrier then
    SETWISEO.setwiseFold V.addF (Carrier GF V L) (lcTermFn V L) V.carrier V.carrier h.1 h.2
  else
    STRUCT_0.zero V.toZeroStr

theorem SumLC_eq_fold {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    (hVne : V.carrier ≠ ∅) {L : TarskiSet.{u}}
    (hC : Carrier GF V L ∈ FINSUB_1.Fin V.carrier) :
    SumLC GF V L =
      SETWISEO.setwiseFold V.addF (Carrier GF V L) (lcTermFn V L) V.carrier V.carrier hVne hC := by
  unfold SumLC; rw [dite_eq_left ⟨hVne, hC⟩]

theorem SumLC_mem {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {L : TarskiSet.{u}} (hL : isLinearCombination GF V L) :
    SumLC GF V L ∈ V.carrier := by
  rw [SumLC_eq_fold hVne (Carrier_mem_Fin hL)]
  exact setwiseFold_mem_any hVne hVne (Carrier_mem_Fin hL) V.addF_binOp
    (lcTermFn_isFunctionOf hFne hVne hL.1) (add_comm_binop hVne hab) (add_assoc_binop hVne hass)
    (add_has_unity hVne hab h0)

/-- Characterization of `SumLC` (`VECTSP_6:def 6`): existence and uniqueness via one-to-one
    FinSequences `F` enumerating `Carrier(L)`. -/
theorem SumLC_def6 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {L : TarskiSet.{u}} (hL : isLinearCombination GF V L) :
    (∃ F, FINSEQ_1.isFinSequenceOf V.carrier F ∧ FUNCT_1.isOneToOne F ∧
      RELAT_1.rng F = Carrier GF V L ∧
      SumLC GF V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F)) ∧
    (∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = Carrier GF V L →
      SumLC GF V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F)) := by
  have hC := Carrier_mem_Fin hL
  have hTfn := lcTermFn_isFunctionOf hFne hVne hL.1
  have hall : ∀ F, FINSEQ_1.isFinSequenceOf V.carrier F → FUNCT_1.isOneToOne F →
      RELAT_1.rng F = Carrier GF V L →
      SumLC GF V L = RLVECT_1.Sum V.toAddLoopStr (lcApply V L F) := by
    intro F hF hF11 hFrng
    have ⟨hlcF, _⟩ := lcApply_isFinSequenceOf hFne hVne hL.1 hF
    rcases extend_finseq_to_omega (V := V.toAddLoopStr) hVne hlcF with ⟨G', hG', hG'ag⟩
    have hdomG : RELAT_1.dom (lcApply V L F) ∈ FINSUB_1.Fin ORDINAL1.omega := by
      rw [finseq_dom_eq_Seg hlcF.1]
      exact Seg_mem_Fin_omega (FINSEQ_1.len_isNatural hlcF.1)
    have hdomEq : RELAT_1.dom (lcApply V L F) = RELAT_1.dom F := (lcApply_spec V L F).2.1
    rw [SumLC_eq_fold hVne hC, RLVECT_2.Sum_eq_setwiseFold hVne hab hass h0 hlcF hG' hG'ag hdomG]
    have hcomp : RELAT_1.restrict G' (RELAT_1.dom (lcApply V L F)) = RELAT_1.comp F (lcTermFn V L) := by
      have hfn1 := FUNCT_1.restrict_isFunction hG'.1.1 (X := RELAT_1.dom (lcApply V L F))
      have hfn2 := FUNCT_1.comp_isFunction hF.1.1 hTfn.1.1
      have hdom1 : RELAT_1.dom (RELAT_1.restrict G' (RELAT_1.dom (lcApply V L F))) = RELAT_1.dom F := by
        rw [hdomEq]
        apply RELAT_1.th62
        rw [hG'.2.1 hVne, ← hdomEq]
        exact ((FINSUB_1.def5 _ _).mp hdomG).1
      have hdom2 : RELAT_1.dom (RELAT_1.comp F (lcTermFn V L)) = RELAT_1.dom F := by
        apply eq_of_sub
        · intro x hx; exact ((FUNCT_1.th11 hF.1.1.2).mp hx).1
        · intro x hx
          exact (FUNCT_1.th11 hF.1.1.2).mpr ⟨hx, (lcTermFn_spec V L).2.1.symm ▸ finseq_apply_mem hF hx⟩
      apply FUNCT_1.th2 hfn1 hfn2 (hdom1.trans hdom2.symm)
      intro x hx
      rw [hdom1] at hx
      have hxG : x ∈ RELAT_1.dom (lcApply V L F) := hdomEq.symm ▸ hx
      have hFx : FUNCT_1.apply F x ∈ V.carrier := finseq_apply_mem hF hx
      rw [FUNCT_1.th49 hG'.1.1.2 hxG, hG'ag x hxG, (lcApply_spec V L F).2.2 x hx,
          FUNCT_1.th13 hF.1.1.2 hTfn.1.1.2 hx, (lcTermFn_spec V L).2.2 _ hFx]
    exact (SETWOP_2.th5 hVne omega_ne_empty hVne V.addF_binOp hTfn hG' hdomG hC
      (add_comm_binop hVne hab) (add_assoc_binop hVne hass)
      (Or.inr (add_has_unity hVne hab h0))
      ⟨F, hF.1.1, hdomEq.symm, hFrng, hF11, hcomp⟩).symm
  refine ⟨?_, hall⟩
  rcases FINSEQ_1.th56 ((FINSUB_1.def5 _ _).mp hC).2 with ⟨n, hn, heq⟩
  rcases (WELLORD2.are_equipotent_fun (Carrier GF V L) (FINSEQ_1.Seg n)).mp heq with
    ⟨s, hs_fn, hs_11, hs_dom, hs_rng⟩
  let F := RELAT_1.converse s
  have hF_fn : FUNCT_1.isFunction F := converse_isFunction hs_fn hs_11
  have hF_11 : FUNCT_1.isOneToOne F := converse_isOneToOne hs_fn hs_11
  have hF_dom : RELAT_1.dom F = FINSEQ_1.Seg n := (RELAT_1.th20 (R := s)).1.symm.trans hs_rng
  have hF_rng : RELAT_1.rng F = Carrier GF V L := (RELAT_1.th20 (R := s)).2.symm.trans hs_dom
  have hF_fs : FINSEQ_1.isFinSequenceOf V.carrier F :=
    ⟨⟨hF_fn, n, hn, hF_dom⟩, hF_rng.symm ▸ Carrier_subset GF V L⟩
  exact ⟨F, hF_fs, hF_11, hF_rng, hall F hF_fs hF_11 hF_rng⟩

/-- Helper: `SumLC` equals `setwiseFold` over ANY finite `T ⊇ Carrier(L)`. -/
theorem SumLC_eq_fold_superset {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {L T : TarskiSet.{u}} (hL : isLinearCombination GF.toZeroStr V L)
    (hT : T ∈ FINSUB_1.Fin V.carrier) (hsub : Carrier GF.toZeroStr V L ⊆ T) :
    SumLC GF.toZeroStr V L =
      SETWISEO.setwiseFold V.addF T (lcTermFn V L) V.carrier V.carrier hV.1 hT := by
  have hVne := hV.1
  have hab := hV.2.1
  have hass := hV.2.2.1
  have h0 := hV.2.2.2.1
  have hC := Carrier_mem_Fin hL
  have hTfn := lcTermFn_isFunctionOf hF.1 hVne hL.1
  have hD : T \ Carrier GF.toZeroStr V L ∈ FINSUB_1.Fin V.carrier := sub_Fin_mem hT XBOOLE_1.th36
  have hunion : Carrier GF.toZeroStr V L ∪ (T \ Carrier GF.toZeroStr V L) = T := by
    rw [XBOOLE_1.th39]; exact XBOOLE_1.th12 hsub
  have hdisj : XBOOLE_0.misses (Carrier GF.toZeroStr V L) (T \ Carrier GF.toZeroStr V L) :=
    XBOOLE_0.misses_symm XBOOLE_1.th79
  have hDzero : SETWISEO.setwiseFold V.addF (T \ Carrier GF.toZeroStr V L) (lcTermFn V L)
      V.carrier V.carrier hVne hD = STRUCT_0.zero V.toZeroStr := by
    rcases Classical.em (T \ Carrier GF.toZeroStr V L = ∅) with hDe | hDne
    · rw [setwiseFold_congr_set hVne hD (SETWISEO.empty_mem_Fin V.carrier) hDe]
      exact fold_empty hVne hab hass h0 hTfn (SETWISEO.empty_mem_Fin V.carrier)
    · apply SETWOP_2.th8 hVne hVne V.addF_binOp hTfn hD
        (add_comm_binop hVne hab) (add_assoc_binop hVne hass) (add_has_unity hVne hab h0)
        (add_unity_eq_zero hVne hab h0).symm
      apply eq_of_sub
      · intro y hy
        rcases (FUNCT_1.def6 hTfn.1.1.2).mp hy with ⟨x, _, hxD, rfl⟩
        have ⟨hxT, hxnotC⟩ := (XBOOLE_0.def5 T (Carrier GF.toZeroStr V L) x).mp hxD
        have hxV : x ∈ V.carrier := ((FINSUB_1.def5 V.carrier T).mp hT).1 x hxT
        rw [(lcTermFn_spec V L).2.2 x hxV, (th2 hxV).mpr hxnotC,
            (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
              hVne hass h0 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
              (mem_elem (zero_mem_F hF.1)) (mem_elem hxV)).1]
        exact (TARSKI.def1 _ _).mpr rfl
      · intro y hy
        rw [(TARSKI.def1 _ y).mp hy]
        rcases XBOOLE_0.th7 hDne with ⟨x, hxD⟩
        have ⟨hxT, hxnotC⟩ := (XBOOLE_0.def5 T (Carrier GF.toZeroStr V L) x).mp hxD
        have hxV : x ∈ V.carrier := ((FINSUB_1.def5 V.carrier T).mp hT).1 x hxT
        refine (FUNCT_1.def6 hTfn.1.1.2).mpr ⟨x, (lcTermFn_spec V L).2.1.symm ▸ hxV, hxD, ?_⟩
        rw [(lcTermFn_spec V L).2.2 x hxV, (th2 hxV).mpr hxnotC]
        exact (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
          hVne hass h0 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
          (mem_elem (zero_mem_F hF.1)) (mem_elem hxV)).1.symm
  have hfold := SETWOP_2.th4 hVne hVne V.addF_binOp hTfn hC hD
    (add_comm_binop hVne hab) (add_assoc_binop hVne hass) (Or.inr (add_has_unity hVne hab h0)) hdisj
  have hcongr := setwiseFold_congr_set (F := V.addF) (f := lcTermFn V L) hVne
    (SETWISEO.union_mem_Fin hC hD) hT hunion
  rw [SumLC_eq_fold hVne hC, ← hcongr, hfold, hDzero]
  exact (h0 _ (mem_elem (setwiseFold_mem_any hVne hVne hC V.addF_binOp hTfn
    (add_comm_binop hVne hab) (add_assoc_binop hVne hass) (add_has_unity hVne hab h0)))).symm

/-- Mizar `VECTSP_6:15`: `Sum(ZeroLC(V)) = 0.V`. -/
theorem th15 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr) :
    SumLC GF V (ZeroLC GF V) = STRUCT_0.zero V.toZeroStr := by
  have hL := ZeroLC_isLinearCombination hFne V
  rw [SumLC_eq_fold hVne (Carrier_mem_Fin hL),
      setwiseFold_congr_set hVne (Carrier_mem_Fin hL) (SETWISEO.empty_mem_Fin V.carrier) (Carrier_ZeroLC GF V)]
  exact fold_empty hVne hab hass h0 (lcTermFn_isFunctionOf hFne hVne hL.1) (SETWISEO.empty_mem_Fin V.carrier)

/-- Mizar `VECTSP_6:16`: every `Linear_Combination of ∅` has `Sum(l) = 0.V`. -/
theorem th16 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {L : TarskiSet.{u}} (hL : isLinearCombinationOf GF V (∅ : TarskiSet.{u}) L) :
    SumLC GF V L = STRUCT_0.zero V.toZeroStr := by
  rw [th6 hFne hL]; exact th15 hFne hVne hab hass h0

/-- Mizar `VECTSP_6:17`: for `l` a `Linear_Combination of {v}`, `Sum(l) = l.v * v`. -/
theorem th17 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : isLinearCombinationOf GF.toZeroStr V (TARSKI.singleton v) L) :
    SumLC GF.toZeroStr V L = VECTSP_1.smul V (FUNCT_1.apply L v) v := by
  have hS := SETWISEO.singleton_mem_Fin hV.1 hv
  rw [SumLC_eq_fold_superset hF hV hL.1 hS hL.2,
      SETWISEO.th17 hV.1 hV.1 hv V.addF_binOp (lcTermFn_isFunctionOf hF.1 hV.1 hL.1.1)
        (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1),
      (lcTermFn_spec V L).2.2 v hv]

/-- Mizar `VECTSP_6:18`: for `v1 ≠ v2` and `l` a `Linear_Combination of {v1, v2}`,
    `Sum(l) = l.v1 * v1 + l.v2 * v2`. -/
theorem th18 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hne : v1 ≠ v2)
    (hL : isLinearCombinationOf GF.toZeroStr V (TARSKI.upair v1 v2) L) :
    SumLC GF.toZeroStr V L =
      ALGSTR_0.add V.toAddMagma
        (VECTSP_1.smul V (FUNCT_1.apply L v1) v1)
        (VECTSP_1.smul V (FUNCT_1.apply L v2) v2) := by
  have heq : TARSKI.upair v1 v2 = TARSKI.singleton v1 ∪ TARSKI.singleton v2 := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
  have hS1 := SETWISEO.singleton_mem_Fin hV.1 hv1
  have hS2 := SETWISEO.singleton_mem_Fin hV.1 hv2
  have hP : TARSKI.upair v1 v2 ∈ FINSUB_1.Fin V.carrier := heq ▸ SETWISEO.union_mem_Fin hS1 hS2
  have hU : TARSKI.singleton v1 ∪ TARSKI.singleton v2 ∈ FINSUB_1.Fin V.carrier :=
    SETWISEO.union_mem_Fin hS1 hS2
  have hv2not : v2 ∉ TARSKI.singleton v1 := fun h => hne ((TARSKI.def1 v1 v2).mp h).symm
  rw [SumLC_eq_fold_superset hF hV hL.1 hP hL.2,
      setwiseFold_congr_set hV.1 hP hU heq,
      fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 (lcTermFn_isFunctionOf hF.1 hV.1 hL.1.1)
        hS1 hv2 hv2not hU,
      SETWISEO.th17 hV.1 hV.1 hv1 V.addF_binOp (lcTermFn_isFunctionOf hF.1 hV.1 hL.1.1)
        (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1),
      (lcTermFn_spec V L).2.2 v1 hv1, (lcTermFn_spec V L).2.2 v2 hv2]

/-- Mizar `VECTSP_6:19`: `Carrier(L) = ∅ → Sum(L) = 0.V`. -/
theorem th19 {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {L : TarskiSet.{u}} (hL : isLinearCombination GF V L)
    (hC : Carrier GF V L = (∅ : TarskiSet.{u})) :
    SumLC GF V L = STRUCT_0.zero V.toZeroStr :=
  th16 hFne hVne hab hass h0 ⟨hL, hC ▸ fun _ h => h⟩

/-- Mizar `VECTSP_6:20`: `Carrier(L) = {v} → Sum(L) = L.v * v`. -/
theorem th20 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : isLinearCombination GF.toZeroStr V L)
    (hC : Carrier GF.toZeroStr V L = TARSKI.singleton v) :
    SumLC GF.toZeroStr V L = VECTSP_1.smul V (FUNCT_1.apply L v) v :=
  th17 hF hV hv ⟨hL, hC ▸ fun _ h => h⟩

/-- Mizar `VECTSP_6:21`: `Carrier(L) = {v1, v2} ∧ v1 ≠ v2 → Sum(L) = L.v1 * v1 + L.v2 * v2`. -/
theorem th21 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hne : v1 ≠ v2)
    (hL : isLinearCombination GF.toZeroStr V L)
    (hC : Carrier GF.toZeroStr V L = TARSKI.upair v1 v2) :
    SumLC GF.toZeroStr V L =
      ALGSTR_0.add V.toAddMagma
        (VECTSP_1.smul V (FUNCT_1.apply L v1) v1)
        (VECTSP_1.smul V (FUNCT_1.apply L v2) v2) :=
  th18 hF hV hv1 hv2 hne ⟨hL, hC ▸ fun _ h => h⟩

/-- Helper: construct a single-point linear combination sending `u ↦ a` and everything else to `0.GF`. -/
private theorem exists_singleton_lc {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {u a : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (ha : a ∈ GF.carrier) :
    ∃ L, isLinearCombinationOf GF V (TARSKI.singleton u) L ∧ FUNCT_1.apply L u = a := by
  let gfn : TarskiSet.{u} → TarskiSet.{u} := fun v =>
    @dite _ (v = u) (Classical.propDecidable _) (fun _ => a) (fun _ => STRUCT_0.zero GF)
  rcases FUNCT_1.sch_Lambda V.carrier gfn with ⟨L, hLfn, hLdom, hLapp⟩
  have hLof : FUNCT_2.isFunctionOf L V.carrier GF.carrier := by
    refine ⟨⟨hLfn, ?_⟩, fun _ => hLdom, fun h => absurd h hFne⟩
    intro z hz
    rcases hLfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hLdom ▸ (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
    have hy : y = gfn x := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
    rw [hy]
    refine ZFMISC_1.th87.mpr ⟨hx, ?_⟩
    unfold gfn; split
    · exact ha
    · exact zero_mem_F hFne
  have hLlc : isLinearCombination GF V L := by
    refine ⟨hLof, TARSKI.singleton u, fun x hx => (TARSKI.def1 u x).mp hx ▸ hu,
      FINSET_1.singleton_isFinite u, fun v hv hnv => ?_⟩
    rw [hLapp v hv]
    unfold gfn; rw [dite_eq_right (fun h => hnv ((TARSKI.def1 u v).mpr h))]
  have hCsub : Carrier GF V L ⊆ TARSKI.singleton u := by
    intro v hv
    rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
    rw [hLapp v hvV] at hne
    unfold gfn at hne
    exact Classical.byContradiction fun hnu => by
      rw [dite_eq_right (fun h => hnu ((TARSKI.def1 u v).mpr h))] at hne
      exact hne rfl
  refine ⟨L, ⟨hLlc, hCsub⟩, ?_⟩
  rw [hLapp u hu]; unfold gfn; rw [dite_eq_left rfl]

/-- Helper: construct a two-point linear combination sending `u ↦ a`, `w ↦ b` for `u ≠ w`. -/
private theorem exists_pair_lc {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {u w a b : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (huw : u ≠ w)
    (ha : a ∈ GF.carrier) (hb : b ∈ GF.carrier) :
    ∃ L, isLinearCombinationOf GF V (TARSKI.upair u w) L ∧
      FUNCT_1.apply L u = a ∧ FUNCT_1.apply L w = b := by
  let gfn : TarskiSet.{u} → TarskiSet.{u} := fun v =>
    @dite _ (v = u) (Classical.propDecidable _) (fun _ => a)
      (fun _ => @dite _ (v = w) (Classical.propDecidable _) (fun _ => b) (fun _ => STRUCT_0.zero GF))
  rcases FUNCT_1.sch_Lambda V.carrier gfn with ⟨L, hLfn, hLdom, hLapp⟩
  have hLof : FUNCT_2.isFunctionOf L V.carrier GF.carrier := by
    refine ⟨⟨hLfn, ?_⟩, fun _ => hLdom, fun h => absurd h hFne⟩
    intro z hz
    rcases hLfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hLdom ▸ (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
    have hy : y = gfn x := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
    rw [hy]
    refine ZFMISC_1.th87.mpr ⟨hx, ?_⟩
    unfold gfn; split
    · exact ha
    · split
      · exact hb
      · exact zero_mem_F hFne
  have hPsub : TARSKI.upair u w ⊆ V.carrier := fun x hx =>
    ((TARSKI.def2 u w x).mp hx).elim (fun h => h ▸ hu) (fun h => h ▸ hw)
  have hPfin : FINSET_1.isFinite (TARSKI.upair u w) := FINSET_1.upair_isFinite u w
  have hLlc : isLinearCombination GF V L := by
    refine ⟨hLof, TARSKI.upair u w, hPsub, hPfin, fun v hv hnv => ?_⟩
    rw [hLapp v hv]
    unfold gfn
    rw [dite_eq_right (fun h => hnv ((TARSKI.def2 u w v).mpr (Or.inl h))),
        dite_eq_right (fun h => hnv ((TARSKI.def2 u w v).mpr (Or.inr h)))]
  have hCsub : Carrier GF V L ⊆ TARSKI.upair u w := by
    intro v hv
    rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
    rw [hLapp v hvV] at hne
    unfold gfn at hne
    exact Classical.byContradiction fun hnp => by
      rw [dite_eq_right (fun h => hnp ((TARSKI.def2 u w v).mpr (Or.inl h))),
          dite_eq_right (fun h => hnp ((TARSKI.def2 u w v).mpr (Or.inr h)))] at hne
      exact hne rfl
  refine ⟨L, ⟨hLlc, hCsub⟩, ?_, ?_⟩
  · rw [hLapp u hu]; unfold gfn; rw [dite_eq_left rfl]
  · rw [hLapp w hw]; unfold gfn; rw [dite_eq_right huw.symm, dite_eq_left rfl]

/-- Mizar `VECTSP_6:14`: `A ≠ ∅ ∧ A is linearly-closed ↔ ∀ l : Linear_Combination of A, Sum(l) ∈ A`. -/
theorem th14 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) :
    (A ≠ (∅ : TarskiSet.{u}) ∧ VECTSP_4.isLinearlyClosed V A) ↔
      ∀ L, isLinearCombinationOf GF.toZeroStr V A L → SumLC GF.toZeroStr V L ∈ A := by
  constructor
  · rintro ⟨hAne, hAlc⟩ L hL
    have hC := Carrier_mem_Fin hL.1
    have hTfn := lcTermFn_isFunctionOf hF.1 hV.1 hL.1.1
    rw [SumLC_eq_fold hV.1 hC]
    have h0A : STRUCT_0.zero V.toZeroStr ∈ A :=
      VECTSP_4.th1 (VECTSP_4.isField_isRing hF) hV hA hAne hAlc
    -- Prove by finite induction on B ⊆ A that fold over B lies in A
    have hind : ∀ B, FINSET_1.isFinite B → B ⊆ A →
        ∀ hB : B ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF B (lcTermFn V L) V.carrier V.carrier hV.1 hB ∈ A := by
      intro B hBfin
      refine FINSET_1.sch_Finite
        (fun X => X ⊆ A → ∀ hX : X ∈ FINSUB_1.Fin V.carrier,
          SETWISEO.setwiseFold V.addF X (lcTermFn V L) V.carrier V.carrier hV.1 hX ∈ A)
        hBfin ?_ ?_
      · intro _ hE
        rw [fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn hE]
        exact h0A
      · intro x X _ _ hih hXA hUX
        have hXsubA : X ⊆ A := fun y hy => hXA y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
        have hxA : x ∈ A := hXA x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        have hxV : x ∈ V.carrier := hA x hxA
        have hXfin : X ∈ FINSUB_1.Fin V.carrier :=
          sub_Fin_mem hUX (fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
        have hfoldX : SETWISEO.setwiseFold V.addF X (lcTermFn V L) V.carrier V.carrier hV.1 hXfin ∈ A :=
          hih hXsubA hXfin
        by_cases hxX : x ∈ X
        · have heq : X ∪ TARSKI.singleton x = X := by
            apply TARSKI.extensionality; intro y
            rw [XBOOLE_0.def3, TARSKI.def1]
            exact ⟨fun h => h.elim id (fun hy => hy ▸ hxX), Or.inl⟩
          rwa [setwiseFold_congr_set hV.1 hUX hXfin heq]
        rw [fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn hXfin hxV hxX hUX,
            (lcTermFn_spec V L).2.2 x hxV]
        have htermA : VECTSP_1.smul V (FUNCT_1.apply L x) x ∈ A :=
          hAlc.2 (FUNCT_1.apply L x) x (lc_apply_mem hF.1 hL.1 hxV) hxV hxA
        exact hAlc.1 _ _ (hA _ hfoldX) (hA _ htermA) hfoldX htermA
    exact hind _ ((FINSUB_1.def5 V.carrier _).mp hC).2 hL.2 hC
  · intro hall
    have h0A : STRUCT_0.zero V.toZeroStr ∈ A := by
      rw [← th15 hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1]
      exact hall _ (th5 hF.1 V A)
    have hAne : A ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0A)
    refine ⟨hAne, ?_, ?_⟩
    · intro u v hu hv huA hvA
      have huV := hA u huA
      have hvV := hA v hvA
      by_cases huv : u = v
      · subst huv
        let two := ALGSTR_0.add GF.toAddMagma (STRUCT_0.one GF.toOneStr) (STRUCT_0.one GF.toOneStr)
        have htwo : two ∈ GF.carrier := add_mem_F hF.1 (one_mem_F hF.1) (one_mem_F hF.1)
        rcases exists_singleton_lc hF.1 huV htwo with ⟨L, hL, hLu⟩
        have hLA : isLinearCombinationOf GF.toZeroStr V A L :=
          th4 (fun x hx => (TARSKI.def1 u x).mp hx ▸ huA) hL
        have hsum := hall L hLA
        rw [th17 hF hV huV hL, hLu] at hsum
        have hdist := hV.2.2.2.2.2.2.1 (STRUCT_0.one GF.toOneStr) (STRUCT_0.one GF.toOneStr) u
          (mem_elem (one_mem_F hF.1)) (mem_elem (one_mem_F hF.1)) (mem_elem huV)
        rw [hV.2.2.2.2.2.2.2.2 u (mem_elem huV)] at hdist
        rwa [hdist] at hsum
      · rcases exists_pair_lc hF.1 huV hvV huv (one_mem_F hF.1) (one_mem_F hF.1) with ⟨L, hL, hLu, hLv⟩
        have hLA : isLinearCombinationOf GF.toZeroStr V A L :=
          th4 (fun x hx => ((TARSKI.def2 u v x).mp hx).elim (fun h => h ▸ huA) (fun h => h ▸ hvA)) hL
        have hsum := hall L hLA
        rw [th18 hF hV huV hvV huv hL, hLu, hLv,
            hV.2.2.2.2.2.2.2.2 u (mem_elem huV), hV.2.2.2.2.2.2.2.2 v (mem_elem hvV)] at hsum
        exact hsum
    · intro a v haF _hv hvA
      have hvV := hA v hvA
      rcases exists_singleton_lc hF.1 hvV haF with ⟨L, hL, hLv⟩
      have hLA : isLinearCombinationOf GF.toZeroStr V A L :=
        th4 (fun x hx => (TARSKI.def1 v x).mp hx ▸ hvA) hL
      have hsum := hall L hLA
      rw [th17 hF hV hvV hL, hLv] at hsum
      exact hsum

-- ============================================================================
-- Section 4: Operations on Linear Combinations (Def8 - Def11, Th22 - Th49)
-- ============================================================================

/-- Mizar `VECTSP_6:def 8`: pointwise sum `L1 + L2` of linear combinations. -/
noncomputable def lcAdd (GF : ALGSTR_0.AddLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L1 L2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun v => ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v)))

theorem lcAdd_spec (GF : ALGSTR_0.AddLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L1 L2 : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcAdd GF V L1 L2) ∧
    RELAT_1.dom (lcAdd GF V L1 L2) = V.carrier ∧
    ∀ v, v ∈ V.carrier →
      FUNCT_1.apply (lcAdd GF V L1 L2) v =
        ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun v => ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v)))

/-- Mizar `VECTSP_6:22`: `(L1 + L2).v = L1.v + L2.v`. -/
theorem th22 {GF : ALGSTR_0.AddLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {L1 L2 v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply (lcAdd GF V L1 L2) v =
      ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v) :=
  (lcAdd_spec GF V L1 L2).2.2 v hv

theorem lcAdd_isLinearCombination {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    isLinearCombination GF.toZeroStr V (lcAdd GF.toAddLoopStr V L1 L2) := by
  have ⟨hfn, hdom, happ⟩ := lcAdd_spec GF.toAddLoopStr V L1 L2
  have hof : FUNCT_2.isFunctionOf (lcAdd GF.toAddLoopStr V L1 L2) V.carrier GF.carrier := by
    refine ⟨⟨hfn, ?_⟩, fun _ => hdom, fun h => absurd h hF.1⟩
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy : y = ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 x) (FUNCT_1.apply L2 x) :=
      (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, add_mem_F hF.1 (lc_apply_mem hF.1 hL1 hx) (lc_apply_mem hF.1 hL2 hx)⟩
  rcases hL1.2 with ⟨T1, hT1s, hT1f, hT1z⟩
  rcases hL2.2 with ⟨T2, hT2s, hT2f, hT2z⟩
  refine ⟨hof, T1 ∪ T2, XBOOLE_1.th8 hT1s hT2s, FINSET_1.union_isFinite hT1f hT2f, fun v hv hnv => ?_⟩
  rw [happ v hv,
      hT1z v hv (fun h => hnv ((XBOOLE_0.def3 _ _ v).mpr (Or.inl h))),
      hT2z v hv (fun h => hnv ((XBOOLE_0.def3 _ _ v).mpr (Or.inr h)))]
  exact hF.2.2.1 _ (mem_elem (zero_mem_F hF.1))

/-- Mizar `VECTSP_6:23`: `Carrier(L1 + L2) ⊆ Carrier(L1) ∪ Carrier(L2)`. -/
theorem th23 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}} :
    Carrier GF.toZeroStr V (lcAdd GF.toAddLoopStr V L1 L2) ⊆
      Carrier GF.toZeroStr V L1 ∪ Carrier GF.toZeroStr V L2 := by
  intro v hv
  rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
  rw [th22 hvV] at hne
  exact Classical.byContradiction fun hnu => by
    have h1 : FUNCT_1.apply L1 v = STRUCT_0.zero GF.toZeroStr :=
      (th2 hvV).mpr fun h => hnu ((XBOOLE_0.def3 _ _ v).mpr (Or.inl h))
    have h2 : FUNCT_1.apply L2 v = STRUCT_0.zero GF.toZeroStr :=
      (th2 hvV).mpr fun h => hnu ((XBOOLE_0.def3 _ _ v).mpr (Or.inr h))
    rw [h1, h2] at hne
    exact hne (hF.2.2.1 _ (mem_elem (zero_mem_F hF.1)))

/-- Mizar `VECTSP_6:24`: sum of two LCs of `A` is an LC of `A`. -/
theorem th24 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {A L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombinationOf GF.toZeroStr V A L1)
    (hL2 : isLinearCombinationOf GF.toZeroStr V A L2) :
    isLinearCombinationOf GF.toZeroStr V A (lcAdd GF.toAddLoopStr V L1 L2) :=
  ⟨lcAdd_isLinearCombination hF hL1.1 hL2.1, XBOOLE_1.th1 (th23 hF) (XBOOLE_1.th8 hL1.2 hL2.2)⟩

/-- Mizar `VECTSP_6:25`: `L1 + L2 = L2 + L1`. -/
theorem th25 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    lcAdd GF.toAddLoopStr V L1 L2 = lcAdd GF.toAddLoopStr V L2 L1 := by
  apply lc_ext hF.1 (lcAdd_isLinearCombination hF hL1 hL2) (lcAdd_isLinearCombination hF hL2 hL1)
  intro v hv
  rw [th22 hv, th22 hv]
  exact hF.2.2.2.2.1 _ _ (mem_elem (lc_apply_mem hF.1 hL1 hv)) (mem_elem (lc_apply_mem hF.1 hL2 hv))

/-- Mizar `VECTSP_6:26`: `L1 + (L2 + L3) = (L1 + L2) + L3`. -/
theorem th26 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 L3 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2)
    (hL3 : isLinearCombination GF.toZeroStr V L3) :
    lcAdd GF.toAddLoopStr V L1 (lcAdd GF.toAddLoopStr V L2 L3) =
      lcAdd GF.toAddLoopStr V (lcAdd GF.toAddLoopStr V L1 L2) L3 := by
  apply lc_ext hF.1
    (lcAdd_isLinearCombination hF hL1 (lcAdd_isLinearCombination hF hL2 hL3))
    (lcAdd_isLinearCombination hF (lcAdd_isLinearCombination hF hL1 hL2) hL3)
  intro v hv
  rw [th22 hv, th22 hv, th22 hv, th22 hv]
  exact (hF.2.1 _ _ _ (mem_elem (lc_apply_mem hF.1 hL1 hv))
    (mem_elem (lc_apply_mem hF.1 hL2 hv)) (mem_elem (lc_apply_mem hF.1 hL3 hv))).symm

/-- Mizar `VECTSP_6:27`: `L + ZeroLC(V) = L ∧ ZeroLC(V) + L = L`. -/
theorem th27 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    lcAdd GF.toAddLoopStr V L (ZeroLC GF.toZeroStr V) = L ∧
    lcAdd GF.toAddLoopStr V (ZeroLC GF.toZeroStr V) L = L := by
  have h1 : lcAdd GF.toAddLoopStr V L (ZeroLC GF.toZeroStr V) = L := by
    apply lc_ext hF.1 (lcAdd_isLinearCombination hF hL (ZeroLC_isLinearCombination hF.1 V)) hL
    intro v hv
    rw [th22 hv, th3 hv]
    exact hF.2.2.1 _ (mem_elem (lc_apply_mem hF.1 hL hv))
  exact ⟨h1, (th25 hF (ZeroLC_isLinearCombination hF.1 V) hL).trans h1⟩

private theorem field_rdist {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF) :
    VECTSP_1.isRightDistributive GF :=
  fun x y z hx hy hz => (hF.2.2.2.2.2.2.2.2.1 x y z hx hy hz).1

private theorem field_ldist {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF) :
    VECTSP_1.isLeftDistributive GF :=
  fun x y z hx hy hz => (hF.2.2.2.2.2.2.2.2.1 x y z hx hy hz).2

/-- Mizar `VECTSP_6:def 9`: scalar multiple `a * L` of a linear combination. -/
noncomputable def lcSmul (GF : ALGSTR_0.DoubleLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (a L : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun v => ALGSTR_0.mul GF.toMultMagma a (FUNCT_1.apply L v)))

theorem lcSmul_spec (GF : ALGSTR_0.DoubleLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (a L : TarskiSet.{u}) :
    FUNCT_1.isFunction (lcSmul GF V a L) ∧
    RELAT_1.dom (lcSmul GF V a L) = V.carrier ∧
    ∀ v, v ∈ V.carrier →
      FUNCT_1.apply (lcSmul GF V a L) v = ALGSTR_0.mul GF.toMultMagma a (FUNCT_1.apply L v) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun v => ALGSTR_0.mul GF.toMultMagma a (FUNCT_1.apply L v)))

theorem lcSmul_isLinearCombination {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) (hL : isLinearCombination GF.toZeroStr V L) :
    isLinearCombination GF.toZeroStr V (lcSmul GF V a L) := by
  have ⟨hfn, hdom, happ⟩ := lcSmul_spec GF V a L
  have hof : FUNCT_2.isFunctionOf (lcSmul GF V a L) V.carrier GF.carrier := by
    refine ⟨⟨hfn, ?_⟩, fun _ => hdom, fun h => absurd h hF.1⟩
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
    have hy : y = ALGSTR_0.mul GF.toMultMagma a (FUNCT_1.apply L x) :=
      (hfn.2 x y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hx))).trans (happ x hx)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, mul_mem_F hF.1 ha (lc_apply_mem hF.1 hL hx)⟩
  rcases hL.2 with ⟨T, hTs, hTf, hTz⟩
  refine ⟨hof, T, hTs, hTf, fun v hv hnv => ?_⟩
  rw [happ v hv, hTz v hv hnv]
  exact VECTSP_1.th6 hF.2.1 hF.2.2.1 hF.2.2.2.1 (field_rdist hF) (mem_elem ha)

/-- Mizar `VECTSP_6:28`: `Carrier(a * L) ⊆ Carrier(L)`. -/
theorem th28 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) :
    Carrier GF.toZeroStr V (lcSmul GF V a L) ⊆ Carrier GF.toZeroStr V L := by
  intro v hv
  rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
  rw [(lcSmul_spec GF V a L).2.2 v hvV] at hne
  refine mem_Carrier_iff.mpr ⟨hvV, fun h0 => hne ?_⟩
  rw [h0]
  exact VECTSP_1.th6 hF.2.1 hF.2.2.1 hF.2.2.2.1 (field_rdist hF) (mem_elem ha)

/-- Mizar `VECTSP_6:29`: `a ≠ 0.GF → Carrier(a * L) = Carrier(L)`. -/
theorem th29 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) (ha0 : a ≠ STRUCT_0.zero GF.toZeroStr)
    (hL : isLinearCombination GF.toZeroStr V L) :
    Carrier GF.toZeroStr V (lcSmul GF V a L) = Carrier GF.toZeroStr V L := by
  apply eq_of_sub (th28 hF ha)
  intro v hv
  rcases mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
  refine mem_Carrier_iff.mpr ⟨hvV, fun h0 => ?_⟩
  rw [(lcSmul_spec GF V a L).2.2 v hvV] at h0
  rcases (VECTSP_1.th12 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.1
    hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1
    (mem_elem ha) (mem_elem (lc_apply_mem hF.1 hL hvV))).mp h0 with rfl | hLv0
  · exact ha0 rfl
  · exact hne hLv0

/-- Mizar `VECTSP_6:30`: `0.GF * L = ZeroLC(V)`. -/
theorem th30 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    lcSmul GF V (STRUCT_0.zero GF.toZeroStr) L = ZeroLC GF.toZeroStr V := by
  apply lc_ext hF.1 (lcSmul_isLinearCombination hF (zero_mem_F hF.1) hL)
    (ZeroLC_isLinearCombination hF.1 V)
  intro v hv
  rw [(lcSmul_spec GF V _ L).2.2 v hv, th3 hv]
  exact VECTSP_1.th7 hF.2.1 hF.2.2.1 hF.2.2.2.1 (field_ldist hF)
    (mem_elem (lc_apply_mem hF.1 hL hv))

/-- Mizar `VECTSP_6:31`: `L is LC of A → a * L is LC of A`. -/
theorem th31 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {A a L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) (hL : isLinearCombinationOf GF.toZeroStr V A L) :
    isLinearCombinationOf GF.toZeroStr V A (lcSmul GF V a L) :=
  ⟨lcSmul_isLinearCombination hF ha hL.1, XBOOLE_1.th1 (th28 hF ha) hL.2⟩

/-- Mizar `VECTSP_6:32`: `(a + b) * L = a * L + b * L`. -/
theorem th32 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a b L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) (hb : b ∈ GF.carrier) (hL : isLinearCombination GF.toZeroStr V L) :
    lcSmul GF V (ALGSTR_0.add GF.toAddMagma a b) L =
      lcAdd GF.toAddLoopStr V (lcSmul GF V a L) (lcSmul GF V b L) := by
  apply lc_ext hF.1 (lcSmul_isLinearCombination hF (add_mem_F hF.1 ha hb) hL)
    (lcAdd_isLinearCombination hF (lcSmul_isLinearCombination hF ha hL) (lcSmul_isLinearCombination hF hb hL))
  intro v hv
  rw [(lcSmul_spec GF V _ L).2.2 v hv, th22 hv,
      (lcSmul_spec GF V a L).2.2 v hv, (lcSmul_spec GF V b L).2.2 v hv]
  exact (field_ldist hF) (FUNCT_1.apply L v) a b
    (mem_elem (lc_apply_mem hF.1 hL hv)) (mem_elem ha) (mem_elem hb)

/-- Mizar `VECTSP_6:33`: `a * (L1 + L2) = a * L1 + a * L2`. -/
theorem th33 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a L1 L2 : TarskiSet.{u}}
    (ha : a ∈ GF.carrier)
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    lcSmul GF V a (lcAdd GF.toAddLoopStr V L1 L2) =
      lcAdd GF.toAddLoopStr V (lcSmul GF V a L1) (lcSmul GF V a L2) := by
  apply lc_ext hF.1 (lcSmul_isLinearCombination hF ha (lcAdd_isLinearCombination hF hL1 hL2))
    (lcAdd_isLinearCombination hF (lcSmul_isLinearCombination hF ha hL1) (lcSmul_isLinearCombination hF ha hL2))
  intro v hv
  rw [(lcSmul_spec GF V a _).2.2 v hv, th22 hv, th22 hv,
      (lcSmul_spec GF V a L1).2.2 v hv, (lcSmul_spec GF V a L2).2.2 v hv]
  exact (field_rdist hF) a _ _ (mem_elem ha)
    (mem_elem (lc_apply_mem hF.1 hL1 hv)) (mem_elem (lc_apply_mem hF.1 hL2 hv))

/-- Mizar `VECTSP_6:34`: `a * (b * L) = (a * b) * L`. -/
theorem th34 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {a b L : TarskiSet.{u}}
    (ha : a ∈ GF.carrier) (hb : b ∈ GF.carrier) (hL : isLinearCombination GF.toZeroStr V L) :
    lcSmul GF V a (lcSmul GF V b L) = lcSmul GF V (ALGSTR_0.mul GF.toMultMagma a b) L := by
  apply lc_ext hF.1 (lcSmul_isLinearCombination hF ha (lcSmul_isLinearCombination hF hb hL))
    (lcSmul_isLinearCombination hF (mul_mem_F hF.1 ha hb) hL)
  intro v hv
  rw [(lcSmul_spec GF V a _).2.2 v hv, (lcSmul_spec GF V b L).2.2 v hv, (lcSmul_spec GF V _ L).2.2 v hv]
  exact (hF.2.2.2.2.2.2.1 a b _ (mem_elem ha) (mem_elem hb) (mem_elem (lc_apply_mem hF.1 hL hv))).symm

/-- Mizar `VECTSP_6:35`: `1.GF * L = L`. -/
theorem th35 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    lcSmul GF V (STRUCT_0.one GF.toOneStr) L = L := by
  apply lc_ext hF.1 (lcSmul_isLinearCombination hF (one_mem_F hF.1) hL) hL
  intro v hv
  rw [(lcSmul_spec GF V _ L).2.2 v hv]
  exact (hF.2.2.2.2.2.2.2.1 _ (mem_elem (lc_apply_mem hF.1 hL hv))).2

/-- Mizar `VECTSP_6:48`: `(-1.GF) * a = -a`. -/
theorem th48 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {a : TarskiSet.{u}} (ha : a ∈ GF.carrier) :
    ALGSTR_0.mul GF.toMultMagma (ALGSTR_0.neg GF.toAddLoopStr (STRUCT_0.one GF.toOneStr)) a =
      ALGSTR_0.neg GF.toAddLoopStr a := by
  rw [VECTSP_1.th9 hF.2.1 hF.2.2.1 hF.2.2.2.1 (field_ldist hF)
        (mem_elem (one_mem_F hF.1)) (mem_elem ha),
      (hF.2.2.2.2.2.2.2.1 a (mem_elem ha)).2]

/-- Mizar `VECTSP_6:49`: `-1.GF ≠ 0.GF` in a field. -/
theorem th49 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF) :
    ALGSTR_0.neg GF.toAddLoopStr (STRUCT_0.one GF.toOneStr) ≠ STRUCT_0.zero GF.toZeroStr := by
  intro h0
  have h1 := congrArg (ALGSTR_0.neg GF.toAddLoopStr) h0
  rw [RLVECT_1.th17 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem (one_mem_F hF.1)),
      RLVECT_1.th12 hF.2.1 hF.2.2.1 hF.2.2.2.1] at h1
  exact hF.2.2.2.2.2.2.2.2.2.2 h1.symm

/-- Mizar `VECTSP_6:def 10`: negation `-L = (-1.GF) * L`. -/
noncomputable def lcNeg (GF : ALGSTR_0.DoubleLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L : TarskiSet.{u}) : TarskiSet.{u} :=
  lcSmul GF V (ALGSTR_0.neg GF.toAddLoopStr (STRUCT_0.one GF.toOneStr)) L

theorem lcNeg_isLinearCombination {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    isLinearCombination GF.toZeroStr V (lcNeg GF V L) :=
  lcSmul_isLinearCombination hF (neg_mem_F hF.1) hL

/-- Mizar `VECTSP_6:36`: `(-L).v = -(L.v)`. -/
theorem th36 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L v : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) (hv : v ∈ V.carrier) :
    FUNCT_1.apply (lcNeg GF V L) v = ALGSTR_0.neg GF.toAddLoopStr (FUNCT_1.apply L v) := by
  unfold lcNeg
  rw [(lcSmul_spec GF V _ L).2.2 v hv]
  exact th48 hF (lc_apply_mem hF.1 hL hv)

/-- Mizar `VECTSP_6:37`: `L1 + L2 = ZeroLC(V) → L2 = -L1`. -/
theorem th37 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2)
    (heq : lcAdd GF.toAddLoopStr V L1 L2 = ZeroLC GF.toZeroStr V) :
    L2 = lcNeg GF V L1 := by
  apply lc_ext hF.1 hL2 (lcNeg_isLinearCombination hF hL1)
  intro v hv
  have h0 : ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v) =
      STRUCT_0.zero GF.toZeroStr := by
    have := congrArg (fun f => FUNCT_1.apply f v) heq
    rwa [th22 hv, th3 hv] at this
  rw [th36 hF hL1 hv]
  exact ((VECTSP_1.th16 hF.2.1 hF.2.2.1 hF.2.2.2.1
    (mem_elem (lc_apply_mem hF.1 hL1 hv)) (mem_elem (lc_apply_mem hF.1 hL2 hv))).mp h0).symm

/-- Mizar `VECTSP_6:38`: `Carrier(-L) = Carrier(L)`. -/
theorem th38 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    Carrier GF.toZeroStr V (lcNeg GF V L) = Carrier GF.toZeroStr V L :=
  th29 hF (neg_mem_F hF.1) (th49 hF) hL

/-- Mizar `VECTSP_6:39`: `L is LC of A → -L is LC of A`. -/
theorem th39 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {A L : TarskiSet.{u}}
    (hL : isLinearCombinationOf GF.toZeroStr V A L) :
    isLinearCombinationOf GF.toZeroStr V A (lcNeg GF V L) :=
  th31 hF (neg_mem_F hF.1) hL

/-- Mizar `VECTSP_6:def 11`: difference `L1 - L2 = L1 + (-L2)`. -/
noncomputable def lcSub (GF : ALGSTR_0.DoubleLoopStr.{u}) (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted)
    (L1 L2 : TarskiSet.{u}) : TarskiSet.{u} :=
  lcAdd GF.toAddLoopStr V L1 (lcNeg GF V L2)

theorem lcSub_isLinearCombination {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    isLinearCombination GF.toZeroStr V (lcSub GF V L1 L2) :=
  lcAdd_isLinearCombination hF hL1 (lcNeg_isLinearCombination hF hL2)

/-- Mizar `VECTSP_6:40`: `(L1 - L2).v = L1.v - L2.v`. -/
theorem th40 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 v : TarskiSet.{u}}
    (hL2 : isLinearCombination GF.toZeroStr V L2) (hv : v ∈ V.carrier) :
    FUNCT_1.apply (lcSub GF V L1 L2) v =
      ALGSTR_0.sub GF.toAddLoopStr (FUNCT_1.apply L1 v) (FUNCT_1.apply L2 v) := by
  unfold lcSub
  rw [th22 hv, th36 hF hL2 hv]; rfl

/-- Mizar `VECTSP_6:41`: `Carrier(L1 - L2) ⊆ Carrier(L1) ∪ Carrier(L2)`. -/
theorem th41 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L1 L2 : TarskiSet.{u}}
    (hL2 : isLinearCombination GF.toZeroStr V L2) :
    Carrier GF.toZeroStr V (lcSub GF V L1 L2) ⊆
      Carrier GF.toZeroStr V L1 ∪ Carrier GF.toZeroStr V L2 := by
  have h := th23 hF (V := V) (L1 := L1) (L2 := lcNeg GF V L2)
  rwa [th38 hF hL2] at h

/-- Mizar `VECTSP_6:42`: difference of two LCs of `A` is an LC of `A`. -/
theorem th42 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {A L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombinationOf GF.toZeroStr V A L1)
    (hL2 : isLinearCombinationOf GF.toZeroStr V A L2) :
    isLinearCombinationOf GF.toZeroStr V A (lcSub GF V L1 L2) :=
  th24 hF hL1 (th39 hF hL2)

/-- Mizar `VECTSP_6:43`: `L - L = ZeroLC(V)`. -/
theorem th43 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {L : TarskiSet.{u}}
    (hL : isLinearCombination GF.toZeroStr V L) :
    lcSub GF V L L = ZeroLC GF.toZeroStr V := by
  apply lc_ext hF.1 (lcSub_isLinearCombination hF hL hL) (ZeroLC_isLinearCombination hF.1 V)
  intro v hv
  rw [th40 hF hL hv, th3 hv]
  exact RLVECT_1.th15 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem (lc_apply_mem hF.1 hL hv))

/-- Mizar `VECTSP_6:44`: `Sum(L1 + L2) = Sum(L1) + Sum(L2)`. -/
theorem th44 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    SumLC GF.toZeroStr V (lcAdd GF.toAddLoopStr V L1 L2) =
      ALGSTR_0.add V.toAddMagma (SumLC GF.toZeroStr V L1) (SumLC GF.toZeroStr V L2) := by
  have hT : Carrier GF.toZeroStr V L1 ∪ Carrier GF.toZeroStr V L2 ∈ FINSUB_1.Fin V.carrier :=
    SETWISEO.union_mem_Fin (Carrier_mem_Fin hL1) (Carrier_mem_Fin hL2)
  rw [SumLC_eq_fold_superset hF hV (lcAdd_isLinearCombination hF hL1 hL2) hT (th23 hF),
      SumLC_eq_fold_superset hF hV hL1 hT XBOOLE_1.th7,
      SumLC_eq_fold_superset hF hV hL2 hT (XBOOLE_1.th7 (Y := Carrier GF.toZeroStr V L1) (X := Carrier GF.toZeroStr V L2) |> fun h => by
        rw [XBOOLE_0.union_comm]; exact h)]
  have hTfn12 := lcTermFn_isFunctionOf hF.1 hV.1 (lcAdd_isLinearCombination hF hL1 hL2).1
  have hTfn1 := lcTermFn_isFunctionOf hF.1 hV.1 hL1.1
  have hTfn2 := lcTermFn_isFunctionOf hF.1 hV.1 hL2.1
  -- Prove by finite induction on B ⊆ V.carrier
  have hind : ∀ B, FINSET_1.isFinite B → B ⊆ V.carrier →
      ∀ hB : B ∈ FINSUB_1.Fin V.carrier,
      SETWISEO.setwiseFold V.addF B (lcTermFn V (lcAdd GF.toAddLoopStr V L1 L2)) V.carrier V.carrier hV.1 hB =
        ALGSTR_0.add V.toAddMagma
          (SETWISEO.setwiseFold V.addF B (lcTermFn V L1) V.carrier V.carrier hV.1 hB)
          (SETWISEO.setwiseFold V.addF B (lcTermFn V L2) V.carrier V.carrier hV.1 hB) := by
    intro B hBfin
    refine FINSET_1.sch_Finite
      (fun X => X ⊆ V.carrier → ∀ hX : X ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF X (lcTermFn V (lcAdd GF.toAddLoopStr V L1 L2)) V.carrier V.carrier hV.1 hX =
          ALGSTR_0.add V.toAddMagma
            (SETWISEO.setwiseFold V.addF X (lcTermFn V L1) V.carrier V.carrier hV.1 hX)
            (SETWISEO.setwiseFold V.addF X (lcTermFn V L2) V.carrier V.carrier hV.1 hX))
      hBfin ?_ ?_
    · intro _ hE
      rw [fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn12 hE,
          fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn1 hE,
          fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn2 hE]
      exact (hV.2.2.2.1 _ V.zeroF_elem).symm
    · intro x X _ _ hih hXV hUX
      have hXsub : X ⊆ V.carrier := fun y hy => hXV y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
      have hxV : x ∈ V.carrier := hXV x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
      have hXfin : X ∈ FINSUB_1.Fin V.carrier :=
        sub_Fin_mem hUX (fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
      by_cases hxX : x ∈ X
      · have heq : X ∪ TARSKI.singleton x = X := by
          apply TARSKI.extensionality; intro y
          rw [XBOOLE_0.def3, TARSKI.def1]
          exact ⟨fun h => h.elim id (fun hy => hy ▸ hxX), Or.inl⟩
        rw [setwiseFold_congr_set hV.1 hUX hXfin heq, setwiseFold_congr_set hV.1 hUX hXfin heq,
            setwiseFold_congr_set hV.1 hUX hXfin heq]
        exact hih hXsub hXfin
      rw [fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn12 hXfin hxV hxX hUX,
          fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn1 hXfin hxV hxX hUX,
          fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn2 hXfin hxV hxX hUX,
          hih hXsub hXfin,
          (lcTermFn_spec V _).2.2 x hxV, (lcTermFn_spec V L1).2.2 x hxV, (lcTermFn_spec V L2).2.2 x hxV,
          th22 hxV]
      -- Simplify (s1 + s2) + (a1*x + a2*x) = (s1 + a1*x) + (s2 + a2*x)
      have hs1 := setwiseFold_mem_any hV.1 hV.1 hXfin V.addF_binOp hTfn1
        (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1) (add_has_unity hV.1 hV.2.1 hV.2.2.2.1)
      have hs2 := setwiseFold_mem_any hV.1 hV.1 hXfin V.addF_binOp hTfn2
        (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1) (add_has_unity hV.1 hV.2.1 hV.2.2.2.1)
      have ht1 := smul_mem_V hF.1 hV.1 (lc_apply_mem hF.1 hL1 hxV) hxV
      have ht2 := smul_mem_V hF.1 hV.1 (lc_apply_mem hF.1 hL2 hxV) hxV
      change ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma _ _)
          (VECTSP_1.smul V (ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L1 x) (FUNCT_1.apply L2 x)) x) =
        ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma _ _) (ALGSTR_0.add V.toAddMagma _ _)
      rw [hV.2.2.2.2.2.2.1 _ _ x (mem_elem (lc_apply_mem hF.1 hL1 hxV))
            (mem_elem (lc_apply_mem hF.1 hL2 hxV)) (mem_elem hxV)]
      have hass := hV.2.2.1
      have hab := hV.2.1
      rw [hass _ _ _ (mem_elem hs1) (mem_elem hs2) (mem_elem (add_mem_V hV.1 ht1 ht2)),
          ← hass _ _ _ (mem_elem hs2) (mem_elem ht1) (mem_elem ht2),
          hab _ _ (mem_elem hs2) (mem_elem ht1),
          hass _ _ _ (mem_elem ht1) (mem_elem hs2) (mem_elem ht2),
          ← hass _ _ _ (mem_elem hs1) (mem_elem ht1) (mem_elem (add_mem_V hV.1 hs2 ht2))]
  exact hind _ ((FINSUB_1.def5 V.carrier _).mp hT).2 ((FINSUB_1.def5 V.carrier _).mp hT).1 hT

/-- Mizar `VECTSP_6:45`: `Sum(a * L) = a * Sum(L)`. -/
theorem th45 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a L : TarskiSet.{u}} (ha : a ∈ GF.carrier) (hL : isLinearCombination GF.toZeroStr V L) :
    SumLC GF.toZeroStr V (lcSmul GF V a L) = VECTSP_1.smul V a (SumLC GF.toZeroStr V L) := by
  have hC := Carrier_mem_Fin hL
  rw [SumLC_eq_fold_superset hF hV (lcSmul_isLinearCombination hF ha hL) hC (th28 hF ha),
      SumLC_eq_fold hV.1 hC]
  have hTfna := lcTermFn_isFunctionOf hF.1 hV.1 (lcSmul_isLinearCombination hF ha hL).1
  have hTfn := lcTermFn_isFunctionOf hF.1 hV.1 hL.1
  have hind : ∀ B, FINSET_1.isFinite B → B ⊆ V.carrier →
      ∀ hB : B ∈ FINSUB_1.Fin V.carrier,
      SETWISEO.setwiseFold V.addF B (lcTermFn V (lcSmul GF V a L)) V.carrier V.carrier hV.1 hB =
        VECTSP_1.smul V a (SETWISEO.setwiseFold V.addF B (lcTermFn V L) V.carrier V.carrier hV.1 hB) := by
    intro B hBfin
    refine FINSET_1.sch_Finite
      (fun X => X ⊆ V.carrier → ∀ hX : X ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF X (lcTermFn V (lcSmul GF V a L)) V.carrier V.carrier hV.1 hX =
          VECTSP_1.smul V a (SETWISEO.setwiseFold V.addF X (lcTermFn V L) V.carrier V.carrier hV.1 hX))
      hBfin ?_ ?_
    · intro _ hE
      rw [fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfna hE,
          fold_empty hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn hE]
      exact (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
        hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
        (mem_elem ha) V.zeroF_elem).2.2.symm
    · intro x X _ _ hih hXV hUX
      have hXsub : X ⊆ V.carrier := fun y hy => hXV y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
      have hxV : x ∈ V.carrier := hXV x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
      have hXfin : X ∈ FINSUB_1.Fin V.carrier :=
        sub_Fin_mem hUX (fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
      by_cases hxX : x ∈ X
      · have heq : X ∪ TARSKI.singleton x = X := by
          apply TARSKI.extensionality; intro y
          rw [XBOOLE_0.def3, TARSKI.def1]
          exact ⟨fun h => h.elim id (fun hy => hy ▸ hxX), Or.inl⟩
        rw [setwiseFold_congr_set hV.1 hUX hXfin heq, setwiseFold_congr_set hV.1 hUX hXfin heq]
        exact hih hXsub hXfin
      have hs := setwiseFold_mem_any hV.1 hV.1 hXfin V.addF_binOp hTfn
        (add_comm_binop hV.1 hV.2.1) (add_assoc_binop hV.1 hV.2.2.1) (add_has_unity hV.1 hV.2.1 hV.2.2.2.1)
      have ht := smul_mem_V hF.1 hV.1 (lc_apply_mem hF.1 hL hxV) hxV
      rw [fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfna hXfin hxV hxX hUX,
          fold_insert_disjoint hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hTfn hXfin hxV hxX hUX,
          hih hXsub hXfin,
          (lcTermFn_spec V _).2.2 x hxV, (lcTermFn_spec V L).2.2 x hxV,
          (lcSmul_spec GF V a L).2.2 x hxV]
      change ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a _)
          (VECTSP_1.smul V (ALGSTR_0.mul GF.toMultMagma a (FUNCT_1.apply L x)) x) =
        VECTSP_1.smul V a (ALGSTR_0.add V.toAddMagma _ _)
      rw [hV.2.2.2.2.2.2.2.1 a _ x (mem_elem ha) (mem_elem (lc_apply_mem hF.1 hL hxV)) (mem_elem hxV),
          hV.2.2.2.2.2.1 a _ _ (mem_elem ha) (mem_elem hs) (mem_elem ht)]
  exact hind _ ((FINSUB_1.def5 V.carrier _).mp hC).2 (Carrier_subset _ _ _) hC

/-- Mizar `VECTSP_6:46`: `Sum(-L) = -Sum(L)`. -/
theorem th46 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {L : TarskiSet.{u}} (hL : isLinearCombination GF.toZeroStr V L) :
    SumLC GF.toZeroStr V (lcNeg GF V L) = ALGSTR_0.neg V.toAddLoopStr (SumLC GF.toZeroStr V L) := by
  unfold lcNeg
  rw [th45 hF hV (neg_mem_F hF.1) hL]
  exact (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
    hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
    (mem_elem (one_mem_F hF.1))
    (mem_elem (SumLC_mem hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hL))).2.1

/-- Mizar `VECTSP_6:47`: `Sum(L1 - L2) = Sum(L1) - Sum(L2)`. -/
theorem th47 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {L1 L2 : TarskiSet.{u}}
    (hL1 : isLinearCombination GF.toZeroStr V L1) (hL2 : isLinearCombination GF.toZeroStr V L2) :
    SumLC GF.toZeroStr V (lcSub GF V L1 L2) =
      ALGSTR_0.sub V.toAddLoopStr (SumLC GF.toZeroStr V L1) (SumLC GF.toZeroStr V L2) := by
  unfold lcSub
  rw [th44 hF hV hL1 (lcNeg_isLinearCombination hF hL2), th46 hF hV hL2]; rfl

end VECTSP_6
