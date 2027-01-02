/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_5
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NUMBERS
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0

/-!
# GRAPH_1 — Graphs

Lean 4 translation of Mizar's `GRAPH_1` (`vendor/mml/graph_1.miz`,
*Graphs*, by Krzysztof Hryniewiecki).

Covers:
- `MultiGraphStruct` extending `STRUCT_0.TwoSorted` with `Source, Target : Function of carrier', carrier`
- `Graph` (non-empty `MultiGraphStruct`), `Vertex`, `Edge`, `dom`/`cod` (`Def1`–`Def4`)
- Graph union `G1 ∪ G2` (`Def5`), `is_sum_of` (`Def6`)
- Graph properties: `oriented`, `non-multi`, `simple`, `connected`, `finite` (`Def7`–`Def11`)
- Incidence, `joins`, chains, oriented chains, paths, cycles (`Def12`–`Def17`)
- Subgraphs (`Def18`, `Def24`), vertex/edge counts and degrees (`Def19`–`Def23`), `boolGraph` (`Def25`)
- Scheme `GraphSeparation` and all 34 theorems (`th1`–`th34`).
-/

@[expose] public section

namespace GRAPH_1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [NUMBERS.lm2]
  exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

/-! ## `MultiGraphStruct`, `Graph`, `dom`, `cod` (`Def1`–`Def4`) -/

/-- Mizar `struct (2-sorted) MultiGraphStruct (# carrier, carrier' -> set, Source, Target -> Function of carrier', carrier #)`. -/
structure MultiGraphStruct.{u} extends STRUCT_0.TwoSorted.{u} where
  Source : TarskiSet.{u}
  Target : TarskiSet.{u}
  source_fun : FUNCT_2.isFunctionOf Source carrier' carrier
  target_fun : FUNCT_2.isFunctionOf Target carrier' carrier

/-- Mode `Vertex of G` — `Element of G`. -/
def isVertex (x : TarskiSet.{u}) (G : MultiGraphStruct.{u}) : Prop :=
  STRUCT_0.isElement x G.toOneSorted

/-- Mode `Edge of G` — `Element of the carrier' of G`. -/
def isEdge (e : TarskiSet.{u}) (G : MultiGraphStruct.{u}) : Prop :=
  SUBSET_1.isElement e G.carrier'

/-- Mode `Graph` — `non empty MultiGraphStruct`. -/
def isGraph (G : MultiGraphStruct.{u}) : Prop :=
  STRUCT_0.isNonEmpty G.toOneSorted

theorem exists_nonEmpty_nonVoid_MultiGraphStruct :
    ∃ G : MultiGraphStruct.{u},
      STRUCT_0.isNonEmpty G.toOneSorted ∧ STRUCT_0.isNonVoid G.toTwoSorted := by
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  have h1ne : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff _).mp (h ▸ hm)
  let G : MultiGraphStruct.{u} :=
    { carrier := CARD_1.num1
      carrier' := CARD_1.num1
      Source := FUNCT_5.op1
      Target := FUNCT_5.op1
      source_fun := FUNCT_5.op1_isUnOp
      target_fun := FUNCT_5.op1_isUnOp }
  exact ⟨G, h1ne, h1ne⟩

/-- `GRAPH_1:def 1` / `Def3` — `dom f = (the Source of C).f` when `C` is non-void and non-empty. -/
noncomputable def dom (C : MultiGraphStruct.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if STRUCT_0.isNonVoid C.toTwoSorted ∧ STRUCT_0.isNonEmpty C.toOneSorted then
    FUNCT_1.apply C.Source f
  else (∅ : TarskiSet.{u})

/-- `GRAPH_1:def 2` / `Def4` — `cod f = (the Target of C).f` when `C` is non-void and non-empty. -/
noncomputable def cod (C : MultiGraphStruct.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if STRUCT_0.isNonVoid C.toTwoSorted ∧ STRUCT_0.isNonEmpty C.toOneSorted then
    FUNCT_1.apply C.Target f
  else (∅ : TarskiSet.{u})

theorem def1 {C : MultiGraphStruct.{u}} (hnv : STRUCT_0.isNonVoid C.toTwoSorted)
    (hne : STRUCT_0.isNonEmpty C.toOneSorted) (f : TarskiSet.{u}) :
    dom C f = FUNCT_1.apply C.Source f := by
  classical
  unfold dom; exact ite_eq_left ⟨hnv, hne⟩

theorem def2 {C : MultiGraphStruct.{u}} (hnv : STRUCT_0.isNonVoid C.toTwoSorted)
    (hne : STRUCT_0.isNonEmpty C.toOneSorted) (f : TarskiSet.{u}) :
    cod C f = FUNCT_1.apply C.Target f := by
  classical
  unfold cod; exact ite_eq_left ⟨hnv, hne⟩

/-! ## Basic function facts (`Th1`–`Th3`) -/

/-- `GRAPH_1:1` (`Th1`) — `dom (the Source of G) = E ∧ dom (the Target of G) = E`. -/
theorem th1 {G : MultiGraphStruct.{u}} (hG : isGraph G) :
    RELAT_1.dom G.Source = G.carrier' ∧ RELAT_1.dom G.Target = G.carrier' :=
  ⟨G.source_fun.2.1 hG, G.target_fun.2.1 hG⟩

/-- `GRAPH_1:2` (`Th2`) — every vertex of a Graph is in its carrier. -/
theorem th2 {G : MultiGraphStruct.{u}} (hG : isGraph G) {x : TarskiSet.{u}} (hx : isVertex x G) :
    x ∈ G.carrier :=
  SUBSET_1.isElement_mem (fun he => hG (TARSKI.th1 fun z =>
    ⟨fun hz => False.elim (he ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)) hx

private theorem apply_mem_carrier {f E V v : TarskiSet.{u}}
    (hV : V ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f E V) (hv : v ∈ E) :
    FUNCT_1.apply f v ∈ V := by
  have hdom : v ∈ RELAT_1.dom f := (hf.2.1 hV).symm ▸ hv
  have hpair : TARSKI.pair v (FUNCT_1.apply f v) ∈ f :=
    FUNCT_1.def2.1 hdom
  exact RELSET_1.relationOf_valued hf.1.2 _ (RELAT_1.pair_mem_rng hpair)

/-- `GRAPH_1:3` (`Th3`) — for `v ∈ E`, `(the Source of G).v ∈ V ∧ (the Target of G).v ∈ V`. -/
theorem th3 {G : MultiGraphStruct.{u}} (hG : isGraph G) {v : TarskiSet.{u}} (hv : v ∈ G.carrier') :
    FUNCT_1.apply G.Source v ∈ G.carrier ∧ FUNCT_1.apply G.Target v ∈ G.carrier :=
  ⟨apply_mem_carrier hG G.source_fun hv, apply_mem_carrier hG G.target_fun hv⟩

/-! ## Graph union `G1 ∪ G2` and `is_sum_of` (`Def5`–`Def6`) -/

theorem union_isFunctionOf {f1 f2 E1 E2 V1 V2 : TarskiSet.{u}}
    (hV1 : V1 ≠ (∅ : TarskiSet.{u})) (hV2 : V2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 E1 V1) (hf2 : FUNCT_2.isFunctionOf f2 E2 V2)
    (htol : PARTFUN1.tolerates f1 f2) :
    FUNCT_2.isFunctionOf (f1 ∪ f2) (E1 ∪ E2) (V1 ∪ V2) := by
  have hfun : FUNCT_1.isFunction (f1 ∪ f2) := by
    have hrel : RELAT_1.isRelation (f1 ∪ f2) := by
      intro z hz
      rcases (XBOOLE_0.def3 f1 f2 z).mp hz with h1 | h2
      · exact hf1.1.1.1 z h1
      · exact hf2.1.1.1 z h2
    refine ⟨hrel, fun x y1 y2 h1 h2 => ?_⟩
    rcases (XBOOLE_0.def3 f1 f2 _).mp h1 with h1a | h1b <;>
      rcases (XBOOLE_0.def3 f1 f2 _).mp h2 with h2a | h2b
    · exact hf1.1.1.2 x y1 y2 h1a h2a
    · have hdx1 : x ∈ RELAT_1.dom f1 := RELAT_1.pair_mem_dom h1a
      have hdx2 : x ∈ RELAT_1.dom f2 := RELAT_1.pair_mem_dom h2b
      have hy1 : FUNCT_1.apply f1 x = y1 := (FUNCT_1.def2.1 hdx1 |> fun hp => hf1.1.1.2 x _ y1 hp h1a)
      have hy2 : FUNCT_1.apply f2 x = y2 := (FUNCT_1.def2.1 hdx2 |> fun hp => hf2.1.1.2 x _ y2 hp h2b)
      exact hy1.symm.trans ((htol x ((XBOOLE_0.def4 _ _ x).mpr ⟨hdx1, hdx2⟩)).trans hy2)
    · have hdx1 : x ∈ RELAT_1.dom f1 := RELAT_1.pair_mem_dom h2a
      have hdx2 : x ∈ RELAT_1.dom f2 := RELAT_1.pair_mem_dom h1b
      have hy1 : FUNCT_1.apply f2 x = y1 := (FUNCT_1.def2.1 hdx2 |> fun hp => hf2.1.1.2 x _ y1 hp h1b)
      have hy2 : FUNCT_1.apply f1 x = y2 := (FUNCT_1.def2.1 hdx1 |> fun hp => hf1.1.1.2 x _ y2 hp h2a)
      exact hy1.symm.trans (((htol x ((XBOOLE_0.def4 _ _ x).mpr ⟨hdx1, hdx2⟩)).symm).trans hy2)
    · exact hf2.1.1.2 x y1 y2 h1b h2b
  have hrel : RELSET_1.isRelationOf (f1 ∪ f2) (E1 ∪ E2) (V1 ∪ V2) := by
    intro z hz
    rcases (XBOOLE_0.def3 f1 f2 z).mp hz with h1 | h2
    · rcases hf1.1.1.1 z h1 with ⟨a, b, rfl⟩
      have hab := (ZFMISC_1.th87 (x := a) (y := b) (X := E1) (Y := V1)).mp (hf1.1.2 _ h1)
      exact ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def3 E1 E2 a).mpr (Or.inl hab.1),
        (XBOOLE_0.def3 V1 V2 b).mpr (Or.inl hab.2)⟩
    · rcases hf2.1.1.1 z h2 with ⟨a, b, rfl⟩
      have hab := (ZFMISC_1.th87 (x := a) (y := b) (X := E2) (Y := V2)).mp (hf2.1.2 _ h2)
      exact ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def3 E1 E2 a).mpr (Or.inr hab.1),
        (XBOOLE_0.def3 V1 V2 b).mpr (Or.inr hab.2)⟩
  have hVne : V1 ∪ V2 ≠ (∅ : TarskiSet.{u}) := fun he => by
    apply hV1; apply TARSKI.th1; intro x
    rw [XBOOLE_0.empty_iff]
    exact ⟨fun hx => (XBOOLE_0.empty_iff x).mp (he ▸ (XBOOLE_0.def3 V1 V2 x).mpr (Or.inl hx)), False.elim⟩
  refine ⟨⟨hfun, hrel⟩, fun _ => ?_, fun h => False.elim (hVne h)⟩
  rw [RELAT_1.th1, hf1.2.1 hV1, hf2.2.1 hV2]

private theorem apply_union_left {f1 f2 x : TarskiSet.{u}}
    (_hf1 : FUNCT_1.isFunction f1) (hf12 : FUNCT_1.isFunction (f1 ∪ f2))
    (hx : x ∈ RELAT_1.dom f1) :
    FUNCT_1.apply (f1 ∪ f2) x = FUNCT_1.apply f1 x := by
  have hp1 : TARSKI.pair x (FUNCT_1.apply f1 x) ∈ f1 := FUNCT_1.def2.1 hx
  have hp12 : TARSKI.pair x (FUNCT_1.apply f1 x) ∈ f1 ∪ f2 := (XBOOLE_0.def3 f1 f2 _).mpr (Or.inl hp1)
  have hdom12 : x ∈ RELAT_1.dom (f1 ∪ f2) := RELAT_1.pair_mem_dom hp12
  exact hf12.2 x _ _ (FUNCT_1.def2.1 hdom12) hp12

private theorem apply_union_right {f1 f2 x : TarskiSet.{u}}
    (_hf2 : FUNCT_1.isFunction f2) (hf12 : FUNCT_1.isFunction (f1 ∪ f2))
    (hx : x ∈ RELAT_1.dom f2) :
    FUNCT_1.apply (f1 ∪ f2) x = FUNCT_1.apply f2 x := by
  have hp2 : TARSKI.pair x (FUNCT_1.apply f2 x) ∈ f2 := FUNCT_1.def2.1 hx
  have hp12 : TARSKI.pair x (FUNCT_1.apply f2 x) ∈ f1 ∪ f2 := (XBOOLE_0.def3 f1 f2 _).mpr (Or.inr hp2)
  have hdom12 : x ∈ RELAT_1.dom (f1 ∪ f2) := RELAT_1.pair_mem_dom hp12
  exact hf12.2 x _ _ (FUNCT_1.def2.1 hdom12) hp12

/-- `GRAPH_1:def 5` — graph union `G1 ∪ G2` (when sources and targets tolerate each other). -/
noncomputable def unionGraph (G1 G2 : MultiGraphStruct.{u}) : MultiGraphStruct.{u} := by
  classical
  exact if h : isGraph G1 ∧ isGraph G2 ∧
      PARTFUN1.tolerates G1.Source G2.Source ∧ PARTFUN1.tolerates G1.Target G2.Target then
    { carrier := G1.carrier ∪ G2.carrier
      carrier' := G1.carrier' ∪ G2.carrier'
      Source := G1.Source ∪ G2.Source
      Target := G1.Target ∪ G2.Target
      source_fun := union_isFunctionOf h.1 h.2.1 G1.source_fun G2.source_fun h.2.2.1
      target_fun := union_isFunctionOf h.1 h.2.1 G1.target_fun G2.target_fun h.2.2.2 }
  else G1

theorem unionGraph_isGraph {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    isGraph (unionGraph G1 G2) := by
  classical
  unfold unionGraph; rw [dite_eq_left ⟨h1, h2, hS, hT⟩]
  intro he
  apply h1; apply TARSKI.th1; intro x
  rw [XBOOLE_0.empty_iff]
  exact ⟨fun hx => (XBOOLE_0.empty_iff x).mp (he ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)), False.elim⟩

theorem def5 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    (unionGraph G1 G2).carrier = G1.carrier ∪ G2.carrier ∧
    (unionGraph G1 G2).carrier' = G1.carrier' ∪ G2.carrier' ∧
    (∀ v, v ∈ G1.carrier' →
      FUNCT_1.apply (unionGraph G1 G2).Source v = FUNCT_1.apply G1.Source v ∧
      FUNCT_1.apply (unionGraph G1 G2).Target v = FUNCT_1.apply G1.Target v) ∧
    (∀ v, v ∈ G2.carrier' →
      FUNCT_1.apply (unionGraph G1 G2).Source v = FUNCT_1.apply G2.Source v ∧
      FUNCT_1.apply (unionGraph G1 G2).Target v = FUNCT_1.apply G2.Target v) := by
  classical
  have hU : unionGraph G1 G2 =
      { carrier := G1.carrier ∪ G2.carrier
        carrier' := G1.carrier' ∪ G2.carrier'
        Source := G1.Source ∪ G2.Source
        Target := G1.Target ∪ G2.Target
        source_fun := union_isFunctionOf h1 h2 G1.source_fun G2.source_fun hS
        target_fun := union_isFunctionOf h1 h2 G1.target_fun G2.target_fun hT } := by
    unfold unionGraph; exact dite_eq_left ⟨h1, h2, hS, hT⟩
  rw [hU]
  refine ⟨rfl, rfl, fun v hv => ?_, fun v hv => ?_⟩
  · exact ⟨apply_union_left G1.source_fun.1.1 (union_isFunctionOf h1 h2 G1.source_fun G2.source_fun hS).1.1
        ((G1.source_fun.2.1 h1).symm ▸ hv),
      apply_union_left G1.target_fun.1.1 (union_isFunctionOf h1 h2 G1.target_fun G2.target_fun hT).1.1
        ((G1.target_fun.2.1 h1).symm ▸ hv)⟩
  · exact ⟨apply_union_right G2.source_fun.1.1 (union_isFunctionOf h1 h2 G1.source_fun G2.source_fun hS).1.1
        ((G2.source_fun.2.1 h2).symm ▸ hv),
      apply_union_right G2.target_fun.1.1 (union_isFunctionOf h1 h2 G1.target_fun G2.target_fun hT).1.1
        ((G2.target_fun.2.1 h2).symm ▸ hv)⟩

/-- `GRAPH_1:def 6` — `G is_sum_of G1, G2`. -/
def isSumOf (G G1 G2 : MultiGraphStruct.{u}) : Prop :=
  PARTFUN1.tolerates G1.Target G2.Target ∧
  PARTFUN1.tolerates G1.Source G2.Source ∧
  G = unionGraph G1 G2

/-! ## Graph attributes (`Def7`–`Def11`) -/

/-- `GRAPH_1:def 7` — `IT is oriented`. -/
def isOriented (G : MultiGraphStruct.{u}) : Prop :=
  ∀ x y, x ∈ G.carrier' → y ∈ G.carrier' →
    FUNCT_1.apply G.Source x = FUNCT_1.apply G.Source y →
    FUNCT_1.apply G.Target x = FUNCT_1.apply G.Target y → x = y

/-- `GRAPH_1:def 8` — `IT is non-multi`. -/
def isNonMulti (G : MultiGraphStruct.{u}) : Prop :=
  ∀ x y, x ∈ G.carrier' → y ∈ G.carrier' →
    ((FUNCT_1.apply G.Source x = FUNCT_1.apply G.Source y ∧
      FUNCT_1.apply G.Target x = FUNCT_1.apply G.Target y) ∨
     (FUNCT_1.apply G.Source x = FUNCT_1.apply G.Target y ∧
      FUNCT_1.apply G.Source y = FUNCT_1.apply G.Target x)) → x = y

/-- `GRAPH_1:def 9` — `IT is simple` (no self-loops). -/
def isSimple (G : MultiGraphStruct.{u}) : Prop :=
  ¬ ∃ x, x ∈ G.carrier' ∧ FUNCT_1.apply G.Source x = FUNCT_1.apply G.Target x

/-- `GRAPH_1:def 10` — `IT is connected`. -/
def isConnected (G : MultiGraphStruct.{u}) : Prop :=
  ¬ ∃ G1 G2 : MultiGraphStruct.{u},
    isGraph G1 ∧ isGraph G2 ∧ XBOOLE_0.misses G1.carrier G2.carrier ∧ isSumOf G G1 G2

/-- `GRAPH_1:def 11` — `IT is finite`. -/
def isFiniteGraph (G : MultiGraphStruct.{u}) : Prop :=
  FINSET_1.isFinite G.carrier ∧ FINSET_1.isFinite G.carrier'

/-! ## Incidence, chains, paths, cycles (`Def12`–`Def17`) -/

/-- `GRAPH_1:def 12` — `v joins x, y`. -/
def joins (G : MultiGraphStruct.{u}) (v x y : TarskiSet.{u}) : Prop :=
  (FUNCT_1.apply G.Source v = x ∧ FUNCT_1.apply G.Target v = y) ∨
  (FUNCT_1.apply G.Source v = y ∧ FUNCT_1.apply G.Target v = x)

/-- `GRAPH_1:def 13` — `x, y are_incident`. -/
def areIncident (G : MultiGraphStruct.{u}) (x y : TarskiSet.{u}) : Prop :=
  ∃ v, v ∈ G.carrier' ∧ joins G v x y

/-- `GRAPH_1:def 14` — `c is Chain of G`. -/
def isChain (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequence c ∧
  (∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) → FUNCT_1.apply c n ∈ G.carrier') ∧
  ∃ p, FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one ∧
    (∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p n ∈ G.carrier) ∧
    ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) →
      ∃ x' y', isVertex x' G ∧ isVertex y' G ∧
        x' = FUNCT_1.apply p n ∧ y' = FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) ∧
        joins G (FUNCT_1.apply c n) x' y'

/-- `GRAPH_1:def 15` — `c is oriented` (for a `Chain of G`). -/
def isOrientedChain (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) → XCMPLX_0.add n FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len c) →
    FUNCT_1.apply G.Source (FUNCT_1.apply c (XCMPLX_0.add n FUNCT_3.one)) =
    FUNCT_1.apply G.Target (FUNCT_1.apply c n)

/-- Mode `Path of G` — `one-to-one Chain of G`. -/
def isPath (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  isChain G c ∧ FUNCT_1.isOneToOne c

/-- Mode `OrientedPath of G` — `one-to-one oriented Chain of G`. -/
def isOrientedPath (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  isPath G c ∧ isOrientedChain G c

/-- `GRAPH_1:def 16` — `c is cyclic` (for a `Path of G`). -/
def isCyclic (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  ∃ p, FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one ∧
    (∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p n ∈ G.carrier) ∧
    (∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len c) →
      ∃ x' y', isVertex x' G ∧ isVertex y' G ∧
        x' = FUNCT_1.apply p n ∧ y' = FUNCT_1.apply p (XCMPLX_0.add n FUNCT_3.one) ∧
        joins G (FUNCT_1.apply c n) x' y') ∧
    FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply p (FINSEQ_1.len p)

/-- Mode `Cycle of G` — `cyclic Path of G`. -/
def isCycle (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  isPath G c ∧ isCyclic G c

/-- Mode `OrientedCycle of G` — `cyclic OrientedPath of G`. -/
def isOrientedCycle (G : MultiGraphStruct.{u}) (c : TarskiSet.{u}) : Prop :=
  isOrientedPath G c ∧ isCyclic G c

/-! ## Subgraphs, counts, degrees, and `bool G` (`Def18`–`Def25`, `GraphSeparation`) -/

/-- `GRAPH_1:def 18` / `Def24` — `H is Subgraph of G` (`H c= G`). -/
def isSubgraph (H G : MultiGraphStruct.{u}) : Prop :=
  H.carrier ⊆ G.carrier ∧
  H.carrier' ⊆ G.carrier' ∧
  ∀ v, v ∈ H.carrier' →
    FUNCT_1.apply H.Source v = FUNCT_1.apply G.Source v ∧
    FUNCT_1.apply H.Target v = FUNCT_1.apply G.Target v ∧
    FUNCT_1.apply G.Source v ∈ H.carrier ∧
    FUNCT_1.apply G.Target v ∈ H.carrier

theorem isSubgraph_refl {G : MultiGraphStruct.{u}} (hG : isGraph G) : isSubgraph G G :=
  ⟨TARSKI.subset_refl _, TARSKI.subset_refl _, fun _v hv =>
    ⟨rfl, rfl, (th3 hG hv).1, (th3 hG hv).2⟩⟩

/-- `GRAPH_1:def 19` — `VerticesCount G = card (the carrier of G)`. -/
noncomputable def VerticesCount (G : MultiGraphStruct.{u}) : TarskiSet.{u} :=
  CARD_1.card G.carrier

/-- `GRAPH_1:def 20` — `EdgesCount G = card (the carrier' of G)`. -/
noncomputable def EdgesCount (G : MultiGraphStruct.{u}) : TarskiSet.{u} :=
  CARD_1.card G.carrier'

/-- `GRAPH_1:def 21` — `EdgesIn x = card {z ∈ E | (the Target of G).z = x}`. -/
noncomputable def EdgesIn (G : MultiGraphStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (AXIOMS.sep G.carrier' (fun z => FUNCT_1.apply G.Target z = x))

/-- `GRAPH_1:def 22` — `EdgesOut x = card {z ∈ E | (the Source of G).z = x}`. -/
noncomputable def EdgesOut (G : MultiGraphStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (AXIOMS.sep G.carrier' (fun z => FUNCT_1.apply G.Source z = x))

/-- `GRAPH_1:def 23` — `Degree x = EdgesIn x + EdgesOut x`. -/
noncomputable def Degree (G : MultiGraphStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  XCMPLX_0.add (EdgesIn G x) (EdgesOut G x)

/-- Canonical set encoding of a `MultiGraphStruct` as a 4-tuple `[[[V, E], S], T]`. -/
noncomputable def encodeGraph (G : MultiGraphStruct.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (TARSKI.pair G.carrier G.carrier') G.Source) G.Target

theorem encodeGraph_injective {G1 G2 : MultiGraphStruct.{u}}
    (h : encodeGraph G1 = encodeGraph G2) : G1 = G2 := by
  have h1 := TARSKI.pair_inj.mp h
  have h2 := TARSKI.pair_inj.mp h1.1
  have h3 := TARSKI.pair_inj.mp h2.1
  cases G1 with
  | mk t1 s1 tg1 hs1 htg1 =>
    cases t1 with
    | mk o1 e1 =>
      cases o1 with
      | mk v1 =>
        cases G2 with
        | mk t2 s2 tg2 hs2 htg2 =>
          cases t2 with
          | mk o2 e2 =>
            cases o2 with
            | mk v2 =>
              dsimp only at h1 h2 h3
              rcases h3 with ⟨hv, he⟩; rcases h2 with ⟨_, hs⟩; rcases h1 with ⟨_, ht⟩
              subst hv; subst he; subst hs; subst ht; rfl

/-- `GRAPH_1:def 25` — `bool G = { encodeGraph H | H is strict Subgraph of G }`. -/
noncomputable def boolGraph (G : MultiGraphStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep
    (ZFMISC_1.product
      (ZFMISC_1.product
        (ZFMISC_1.product (ZFMISC_1.bool G.carrier) (ZFMISC_1.bool G.carrier'))
        (ZFMISC_1.bool G.Source))
      (ZFMISC_1.bool G.Target))
    (fun x => ∃ H : MultiGraphStruct.{u}, isGraph H ∧ isSubgraph H G ∧ x = encodeGraph H)

/-- `GRAPH_1:sch 1` (`GraphSeparation`) — separation over subgraphs of `G`. -/
theorem sch_GraphSeparation (G : MultiGraphStruct.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, ∀ x, x ∈ X ↔
      (∃ H : MultiGraphStruct.{u}, isGraph H ∧ isSubgraph H G ∧ x = encodeGraph H) ∧ P x := by
  refine ⟨AXIOMS.sep (boolGraph G) P, fun x => ?_⟩
  rw [AXIOMS.sep_iff, boolGraph, AXIOMS.sep_iff]
  constructor
  · rintro ⟨⟨_, hex⟩, hP⟩; exact ⟨hex, hP⟩
  · rintro ⟨⟨H, hHg, hHsub, rfl⟩, hP⟩
    have hST : H.Source ⊆ G.Source ∧ H.Target ⊆ G.Target := by
      constructor
      · intro z hz
        rcases H.source_fun.1.1.1 z hz with ⟨v, y, rfl⟩
        have hv : v ∈ H.carrier' := (H.source_fun.2.1 hHg) ▸ RELAT_1.pair_mem_dom hz
        have hy : y = FUNCT_1.apply H.Source v :=
          H.source_fun.1.1.2 v y _ hz (FUNCT_1.def2.1 ((H.source_fun.2.1 hHg).symm ▸ hv))
        have hGne : isGraph G := fun hGe => hHg (TARSKI.th1 fun a =>
          ⟨fun ha => False.elim ((XBOOLE_0.empty_iff a).mp (hGe ▸ hHsub.1 a ha)),
            fun ha => False.elim ((XBOOLE_0.empty_iff a).mp ha)⟩)
        have hdomG : v ∈ RELAT_1.dom G.Source := (G.source_fun.2.1 hGne).symm ▸ hHsub.2.1 v hv
        rw [hy, (hHsub.2.2 v hv).1]
        exact FUNCT_1.def2.1 hdomG
      · intro z hz
        rcases H.target_fun.1.1.1 z hz with ⟨v, y, rfl⟩
        have hv : v ∈ H.carrier' := (H.target_fun.2.1 hHg) ▸ RELAT_1.pair_mem_dom hz
        have hy : y = FUNCT_1.apply H.Target v :=
          H.target_fun.1.1.2 v y _ hz (FUNCT_1.def2.1 ((H.target_fun.2.1 hHg).symm ▸ hv))
        have hGne : isGraph G := fun hGe => hHg (TARSKI.th1 fun a =>
          ⟨fun ha => False.elim ((XBOOLE_0.empty_iff a).mp (hGe ▸ hHsub.1 a ha)),
            fun ha => False.elim ((XBOOLE_0.empty_iff a).mp ha)⟩)
        have hdomG : v ∈ RELAT_1.dom G.Target := (G.target_fun.2.1 hGne).symm ▸ hHsub.2.1 v hv
        rw [hy, (hHsub.2.2 v hv).2.1]
        exact FUNCT_1.def2.1 hdomG
    refine ⟨⟨?_, ⟨H, hHg, hHsub, rfl⟩⟩, hP⟩
    exact ZFMISC_1.th87.mpr
      ⟨ZFMISC_1.th87.mpr
        ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 _ _).mpr hHsub.1, (ZFMISC_1.def1 _ _).mpr hHsub.2.1⟩,
          (ZFMISC_1.def1 _ _).mpr hST.1⟩,
        (ZFMISC_1.def1 _ _).mpr hST.2⟩

/-! ## Main theorems (`Th4`–`Th34`) -/

/-- `GRAPH_1:14` (`Th14`) — the empty sequence `∅` is a `Chain of G`. -/
theorem th14 {G : MultiGraphStruct.{u}} (hG : isGraph G) :
    isChain G (∅ : TarskiSet.{u}) := by
  have hlen0 : FINSEQ_1.len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := CARD_1.th27
  have hseg0 : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := FINSEQ_1.seg_zero
  have hexV : ∃ x, x ∈ G.carrier := Classical.byContradiction fun hno =>
    hG (TARSKI.th1 fun z =>
      ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  rcases hexV with ⟨x, hxG⟩
  refine ⟨FINSEQ_1.empty_isFinSequence, fun n hn => by
      rw [hlen0, hseg0] at hn; exact False.elim ((XBOOLE_0.empty_iff n).mp hn), ?_⟩
  let p := FINSEQ_1.singletonSeq x
  have hpfs : FINSEQ_1.isFinSequence p := FINSEQ_1.singletonSeq_isFinSequence x
  have hplen : FINSEQ_1.len p = FUNCT_3.one := FINSEQ_1.len_singletonSeq x
  have h01 : XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one = FUNCT_3.one := by
    have h1r := XREAL_0.natural_isReal one_isNatural
    have h0r := XREAL_0.natural_isReal ORDINAL1.empty_isNatural
    rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex h0r) (XREAL_0.real_isComplex h1r),
      XCMPLX_0.add_real h1r h0r, ARYTM_0.th11 h1r h0r rfl]
  refine ⟨p, hpfs, by rw [hlen0, h01]; exact hplen, fun n hn => ?_, fun n hn => by
      rw [hlen0, hseg0] at hn; exact False.elim ((XBOOLE_0.empty_iff n).mp hn)⟩
  rw [hplen, FINSEQ_1.th2.1] at hn
  have hn1 : n = FUNCT_3.one := (TARSKI.def1 _ _).mp hn
  rw [hn1, (FINSEQ_1.def8 x).2]
  exact hxG

/-- `GRAPH_1:4` (`Th4`) — `p|Seg(n)` is a `Chain of G`. -/
theorem th4 {G : MultiGraphStruct.{u}} (_hG : isGraph G) {c n : TarskiSet.{u}}
    (hc : isChain G c) (hn : ORDINAL1.isNatural n) :
    isChain G (RELAT_1.restrict c (FINSEQ_1.Seg n)) := by
  let q := RELAT_1.restrict c (FINSEQ_1.Seg n)
  have hqfs : FINSEQ_1.isFinSequence q := FINSEQ_1.th15 hc.1 hn
  have hdomq : RELAT_1.dom q = FINSEQ_1.Seg (FINSEQ_1.len q) := (FINSEQ_1.def3 hqfs).symm
  have hdomc : RELAT_1.dom c = FINSEQ_1.Seg (FINSEQ_1.len c) := (FINSEQ_1.def3 hc.1).symm
  have hqsub : FINSEQ_1.Seg (FINSEQ_1.len q) ⊆ FINSEQ_1.Seg (FINSEQ_1.len c) := by
    rw [← hdomq, ← hdomc, RELAT_1.th61]
    exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1
  have hqapp : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len q) → FUNCT_1.apply q k = FUNCT_1.apply c k := by
    intro k hk
    have hkdom : k ∈ RELAT_1.dom q := hdomq.symm ▸ hk
    have hpq : TARSKI.pair k (FUNCT_1.apply q k) ∈ q := FUNCT_1.def2.1 hkdom
    have hpc : TARSKI.pair k (FUNCT_1.apply q k) ∈ c := ((RELAT_1.def11 c (FINSEQ_1.Seg n) k _).mp hpq).2
    exact hc.1.1.2 k _ _ hpc (FUNCT_1.def2.1 (hdomc.symm ▸ hqsub k hk))
  rcases hc.2.2 with ⟨p, hpfs, hplen, hpv, hpj⟩
  let p' := RELAT_1.restrict p (FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one))
  have hlenq_nat : ORDINAL1.isNatural (FINSEQ_1.len q) := FINSEQ_1.len_isNatural hqfs
  have hlenc_nat : ORDINAL1.isNatural (FINSEQ_1.len c) := FINSEQ_1.len_isNatural hc.1
  have hsucc_nat : ORDINAL1.isNatural (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) :=
    NAT_1.add_isNatural hlenq_nat one_isNatural
  have hsuccc_nat : ORDINAL1.isNatural (XCMPLX_0.add (FINSEQ_1.len c) FUNCT_3.one) :=
    NAT_1.add_isNatural hlenc_nat one_isNatural
  have hp'fs : FINSEQ_1.isFinSequence p' := FINSEQ_1.th15 hpfs hsucc_nat
  have hdomp : RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hpfs).symm
  have hle_qc : XXREAL_0.le (FINSEQ_1.len q) (FINSEQ_1.len c) :=
    (FINSEQ_1.th5 hlenq_nat hlenc_nat).mpr hqsub
  have hsubp : FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := by
    rw [hplen]
    exact (FINSEQ_1.th5 hsucc_nat hsuccc_nat).mp
      ((XREAL_1.th6 (XREAL_0.natural_isReal hlenq_nat) (XREAL_0.natural_isReal hlenc_nat)
        (XREAL_0.natural_isReal one_isNatural)).mp hle_qc)
  have hdomp' : RELAT_1.dom p' = FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) := by
    rw [RELAT_1.th61, hdomp]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.2, fun hx => ⟨hsubp x hx, hx⟩⟩
  have hp'len : FINSEQ_1.len p' = XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp'fs) hsucc_nat ((FINSEQ_1.def3 hp'fs).trans hdomp')
  have hp'app : ∀ k, k ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) →
      FUNCT_1.apply p' k = FUNCT_1.apply p k := by
    intro k hk
    have hkdom : k ∈ RELAT_1.dom p' := hdomp'.symm ▸ hk
    have hpp' : TARSKI.pair k (FUNCT_1.apply p' k) ∈ p' := FUNCT_1.def2.1 hkdom
    have hpp : TARSKI.pair k (FUNCT_1.apply p' k) ∈ p := ((RELAT_1.def11 p _ k _).mp hpp').2
    exact hpfs.1.2 k _ _ hpp (FUNCT_1.def2.1 (hdomp.symm ▸ hsubp k hk))
  refine ⟨hqfs, fun k hk => by rw [hqapp k hk]; exact hc.2.1 k (hqsub k hk),
    p', hp'fs, hp'len, fun k hk => by
      rw [hp'len] at hk; rw [hp'app k hk]; exact hpv k (hsubp k hk),
    fun k hk => ?_⟩
  rcases hpj k (hqsub k hk) with ⟨x', y', hx', hy', hxe, hye, hjoin⟩
  have hk1 : k ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) :=
    (FINSEQ_1.th5 hlenq_nat hsucc_nat).mp (NAT_1.th11 hlenq_nat one_isNatural) k hk
  have hk2 : XCMPLX_0.add k FUNCT_3.one ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len q) FUNCT_3.one) := by
    rcases (FINSEQ_1.def1 (FINSEQ_1.len q) k).mp hk with ⟨hk_om, h1k, hkq⟩
    have hk_nat : ORDINAL1.isNatural k := hk_om
    apply (FINSEQ_1.th1 (NAT_1.add_isNatural hk_nat one_isNatural)).mpr
    refine ⟨NAT_1.th12 one_isNatural hk_nat one_isNatural h1k,
      (XREAL_1.th6 (XREAL_0.natural_isReal hk_nat) (XREAL_0.natural_isReal hlenq_nat)
        (XREAL_0.natural_isReal one_isNatural)).mp hkq⟩
  exact ⟨x', y', hx', hy', hxe.trans (hp'app k hk1).symm,
    hye.trans (hp'app (XCMPLX_0.add k FUNCT_3.one) hk2).symm, (hqapp k hk).symm ▸ hjoin⟩

/-- `GRAPH_1:5` (`Th5`) — `G1 ⊆ G → Source G1 ⊆ Source G ∧ Target G1 ⊆ Target G`. -/
theorem th5 {G1 G : MultiGraphStruct.{u}} (h1 : isGraph G1) (hG : isGraph G)
    (hsub : isSubgraph G1 G) :
    G1.Source ⊆ G.Source ∧ G1.Target ⊆ G.Target := by
  constructor
  · intro z hz
    rcases G1.source_fun.1.1.1 z hz with ⟨v, y, rfl⟩
    have hv : v ∈ G1.carrier' := (G1.source_fun.2.1 h1) ▸ RELAT_1.pair_mem_dom hz
    have hy : y = FUNCT_1.apply G1.Source v :=
      G1.source_fun.1.1.2 v y _ hz (FUNCT_1.def2.1 ((G1.source_fun.2.1 h1).symm ▸ hv))
    rw [hy, (hsub.2.2 v hv).1]
    exact FUNCT_1.def2.1 ((G.source_fun.2.1 hG).symm ▸ hsub.2.1 v hv)
  · intro z hz
    rcases G1.target_fun.1.1.1 z hz with ⟨v, y, rfl⟩
    have hv : v ∈ G1.carrier' := (G1.target_fun.2.1 h1) ▸ RELAT_1.pair_mem_dom hz
    have hy : y = FUNCT_1.apply G1.Target v :=
      G1.target_fun.1.1.2 v y _ hz (FUNCT_1.def2.1 ((G1.target_fun.2.1 h1).symm ▸ hv))
    rw [hy, (hsub.2.2 v hv).2.1]
    exact FUNCT_1.def2.1 ((G.target_fun.2.1 hG).symm ▸ hsub.2.1 v hv)

/-- `GRAPH_1:6` (`Th6`) — `Source (G1 ∪ G2) = Source G1 ∪ Source G2 ∧ Target (G1 ∪ G2) = Target G1 ∪ Target G2`. -/
theorem th6 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    (unionGraph G1 G2).Source = G1.Source ∪ G2.Source ∧
    (unionGraph G1 G2).Target = G1.Target ∪ G2.Target := by
  classical
  unfold unionGraph; rw [dite_eq_left ⟨h1, h2, hS, hT⟩]; exact ⟨rfl, rfl⟩

private theorem graph_eq_of_fields {G1 G2 : MultiGraphStruct.{u}}
    (hv : G1.carrier = G2.carrier) (he : G1.carrier' = G2.carrier')
    (hs : G1.Source = G2.Source) (ht : G1.Target = G2.Target) : G1 = G2 :=
  encodeGraph_injective (by rw [encodeGraph, encodeGraph, hv, he, hs, ht])

/-- `GRAPH_1:7` (`Th7`) — `G = G ∪ G`. -/
theorem th7 {G : MultiGraphStruct.{u}} (hG : isGraph G) :
    G = unionGraph G G := by
  have hS : PARTFUN1.tolerates G.Source G.Source := PARTFUN1.tolerates_refl G.Source
  have hT : PARTFUN1.tolerates G.Target G.Target := PARTFUN1.tolerates_refl G.Target
  have hd := def5 hG hG hS hT
  have h6 := th6 hG hG hS hT
  have hunionSelf : ∀ X : TarskiSet.{u}, X ∪ X = X := fun X =>
    TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
  exact (graph_eq_of_fields
    (hd.1.trans (hunionSelf G.carrier))
    (hd.2.1.trans (hunionSelf G.carrier'))
    (h6.1.trans (hunionSelf G.Source))
    (h6.2.trans (hunionSelf G.Target))).symm

/-- `GRAPH_1:8` (`Th8`) — `G1 ∪ G2 = G2 ∪ G1`. -/
theorem th8 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    unionGraph G1 G2 = unionGraph G2 G1 := by
  have hS' := PARTFUN1.tolerates_symm hS
  have hT' := PARTFUN1.tolerates_symm hT
  have hd1 := def5 h1 h2 hS hT
  have hd2 := def5 h2 h1 hS' hT'
  have h61 := th6 h1 h2 hS hT
  have h62 := th6 h2 h1 hS' hT'
  exact graph_eq_of_fields
    (hd1.1.trans ((XBOOLE_0.union_comm _ _).trans hd2.1.symm))
    (hd1.2.1.trans ((XBOOLE_0.union_comm _ _).trans hd2.2.1.symm))
    (h61.1.trans ((XBOOLE_0.union_comm _ _).trans h62.1.symm))
    (h61.2.trans ((XBOOLE_0.union_comm _ _).trans h62.2.symm))

private theorem tolerates_union_left {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf12 : FUNCT_1.isFunction (f1 ∪ f2))
    (h13 : PARTFUN1.tolerates f1 f3) (h23 : PARTFUN1.tolerates f2 f3) :
    PARTFUN1.tolerates (f1 ∪ f2) f3 := by
  intro x hx
  have hpair := (XBOOLE_0.def4 (RELAT_1.dom (f1 ∪ f2)) (RELAT_1.dom f3) x).mp hx
  rw [RELAT_1.th1] at hpair
  rcases (XBOOLE_0.def3 _ _ x).mp hpair.1 with hx1 | hx2
  · rw [apply_union_left hf1 hf12 hx1]
    exact h13 x ((XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hpair.2⟩)
  · rw [apply_union_right hf2 hf12 hx2]
    exact h23 x ((XBOOLE_0.def4 _ _ x).mpr ⟨hx2, hpair.2⟩)

/-- `GRAPH_1:9` (`Th9`) — `(G1 ∪ G2) ∪ G3 = G1 ∪ (G2 ∪ G3)`. -/
theorem th9 {G1 G2 G3 : MultiGraphStruct.{u}}
    (h1 : isGraph G1) (h2 : isGraph G2) (h3 : isGraph G3)
    (hS12 : PARTFUN1.tolerates G1.Source G2.Source) (hT12 : PARTFUN1.tolerates G1.Target G2.Target)
    (hS13 : PARTFUN1.tolerates G1.Source G3.Source) (hT13 : PARTFUN1.tolerates G1.Target G3.Target)
    (hS23 : PARTFUN1.tolerates G2.Source G3.Source) (hT23 : PARTFUN1.tolerates G2.Target G3.Target) :
    unionGraph (unionGraph G1 G2) G3 = unionGraph G1 (unionGraph G2 G3) := by
  have h12g := unionGraph_isGraph h1 h2 hS12 hT12
  have h23g := unionGraph_isGraph h2 h3 hS23 hT23
  have hd12 := def5 h1 h2 hS12 hT12
  have hd23 := def5 h2 h3 hS23 hT23
  have h612 := th6 h1 h2 hS12 hT12
  have h623 := th6 h2 h3 hS23 hT23
  have hS12_3 : PARTFUN1.tolerates (unionGraph G1 G2).Source G3.Source := by
    rw [h612.1]
    exact tolerates_union_left G1.source_fun.1.1 G2.source_fun.1.1 (h612.1 ▸ (unionGraph G1 G2).source_fun.1.1) hS13 hS23
  have hT12_3 : PARTFUN1.tolerates (unionGraph G1 G2).Target G3.Target := by
    rw [h612.2]
    exact tolerates_union_left G1.target_fun.1.1 G2.target_fun.1.1 (h612.2 ▸ (unionGraph G1 G2).target_fun.1.1) hT13 hT23
  have hS1_23 : PARTFUN1.tolerates G1.Source (unionGraph G2 G3).Source := by
    rw [h623.1]
    exact PARTFUN1.tolerates_symm (tolerates_union_left G2.source_fun.1.1 G3.source_fun.1.1
      (h623.1 ▸ (unionGraph G2 G3).source_fun.1.1) (PARTFUN1.tolerates_symm hS12) (PARTFUN1.tolerates_symm hS13))
  have hT1_23 : PARTFUN1.tolerates G1.Target (unionGraph G2 G3).Target := by
    rw [h623.2]
    exact PARTFUN1.tolerates_symm (tolerates_union_left G2.target_fun.1.1 G3.target_fun.1.1
      (h623.2 ▸ (unionGraph G2 G3).target_fun.1.1) (PARTFUN1.tolerates_symm hT12) (PARTFUN1.tolerates_symm hT13))
  have hdL := def5 h12g h3 hS12_3 hT12_3
  have hdR := def5 h1 h23g hS1_23 hT1_23
  have h6L := th6 h12g h3 hS12_3 hT12_3
  have h6R := th6 h1 h23g hS1_23 hT1_23
  exact graph_eq_of_fields
    (by rw [hdL.1, hd12.1, hdR.1, hd23.1, XBOOLE_1.th4])
    (by rw [hdL.2.1, hd12.2.1, hdR.2.1, hd23.2.1, XBOOLE_1.th4])
    (by rw [h6L.1, h612.1, h6R.1, h623.1, XBOOLE_1.th4])
    (by rw [h6L.2, h612.2, h6R.2, h623.2, XBOOLE_1.th4])

/-- `GRAPH_1:10` (`Th10`) — `G is_sum_of G1, G2 → G is_sum_of G2, G1`. -/
theorem th10 {G G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hsum : isSumOf G G1 G2) : isSumOf G G2 G1 :=
  ⟨PARTFUN1.tolerates_symm hsum.1, PARTFUN1.tolerates_symm hsum.2.1,
    hsum.2.2.trans (th8 h1 h2 hsum.2.1 hsum.1)⟩

/-- `GRAPH_1:11` (`Th11`) — `G is_sum_of G, G`. -/
theorem th11 {G : MultiGraphStruct.{u}} (hG : isGraph G) : isSumOf G G G :=
  ⟨PARTFUN1.tolerates_refl _, PARTFUN1.tolerates_refl _, th7 hG⟩

private theorem tolerates_of_common_supergraph {G1 G2 G : MultiGraphStruct.{u}}
    (h1 : isGraph G1) (h2 : isGraph G2) (hG : isGraph G)
    (h1G : isSubgraph G1 G) (h2G : isSubgraph G2 G) :
    PARTFUN1.tolerates G1.Source G2.Source ∧ PARTFUN1.tolerates G1.Target G2.Target := by
  have hs1 := th5 h1 hG h1G
  have hs2 := th5 h2 hG h2G
  constructor
  · intro x hx
    have hpair := (XBOOLE_0.def4 _ _ x).mp hx
    have hx1 : x ∈ G1.carrier' := (G1.source_fun.2.1 h1) ▸ hpair.1
    have hx2 : x ∈ G2.carrier' := (G2.source_fun.2.1 h2) ▸ hpair.2
    exact (h1G.2.2 x hx1).1.trans (h2G.2.2 x hx2).1.symm
  · intro x hx
    have hpair := (XBOOLE_0.def4 _ _ x).mp hx
    have hx1 : x ∈ G1.carrier' := (G1.target_fun.2.1 h1) ▸ hpair.1
    have hx2 : x ∈ G2.carrier' := (G2.target_fun.2.1 h2) ▸ hpair.2
    exact (h1G.2.2 x hx1).2.1.trans (h2G.2.2 x hx2).2.1.symm

/-- `GRAPH_1:12` (`Th12`) — `(∃ G, G1 ⊆ G ∧ G2 ⊆ G) → G1 ∪ G2 = G2 ∪ G1`. -/
theorem th12 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hex : ∃ G, isGraph G ∧ isSubgraph G1 G ∧ isSubgraph G2 G) :
    unionGraph G1 G2 = unionGraph G2 G1 := by
  rcases hex with ⟨G, hG, h1G, h2G⟩
  have htol := tolerates_of_common_supergraph h1 h2 hG h1G h2G
  exact th8 h1 h2 htol.1 htol.2

/-- `GRAPH_1:13` (`Th13`) — `(∃ G, G1 ⊆ G ∧ G2 ⊆ G ∧ G3 ⊆ G) → (G1 ∪ G2) ∪ G3 = G1 ∪ (G2 ∪ G3)`. -/
theorem th13 {G1 G2 G3 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2) (h3 : isGraph G3)
    (hex : ∃ G, isGraph G ∧ isSubgraph G1 G ∧ isSubgraph G2 G ∧ isSubgraph G3 G) :
    unionGraph (unionGraph G1 G2) G3 = unionGraph G1 (unionGraph G2 G3) := by
  rcases hex with ⟨G, hG, h1G, h2G, h3G⟩
  have h12 := tolerates_of_common_supergraph h1 h2 hG h1G h2G
  have h13 := tolerates_of_common_supergraph h1 h3 hG h1G h3G
  have h23 := tolerates_of_common_supergraph h2 h3 hG h2G h3G
  exact th9 h1 h2 h3 h12.1 h12.2 h13.1 h13.2 h23.1 h23.2

/-- `GRAPH_1:15` (`Th15`) — two subgraphs of `G` with equal carriers and edge sets are equal. -/
theorem th15 {G H1 H2 : MultiGraphStruct.{u}} (h1 : isGraph H1) (h2 : isGraph H2)
    (h1G : isSubgraph H1 G) (h2G : isSubgraph H2 G)
    (hv : H1.carrier = H2.carrier) (he : H1.carrier' = H2.carrier') :
    H1 = H2 := by
  have hs : H1.Source = H2.Source := by
    apply FUNCT_1.th2 H1.source_fun.1.1 H2.source_fun.1.1
    · rw [H1.source_fun.2.1 h1, H2.source_fun.2.1 h2, he]
    · intro x hx
      have hx1 : x ∈ H1.carrier' := (H1.source_fun.2.1 h1) ▸ hx
      exact (h1G.2.2 x hx1).1.trans (h2G.2.2 x (he ▸ hx1)).1.symm
  have ht : H1.Target = H2.Target := by
    apply FUNCT_1.th2 H1.target_fun.1.1 H2.target_fun.1.1
    · rw [H1.target_fun.2.1 h1, H2.target_fun.2.1 h2, he]
    · intro x hx
      have hx1 : x ∈ H1.carrier' := (H1.target_fun.2.1 h1) ▸ hx
      exact (h1G.2.2 x hx1).2.1.trans (h2G.2.2 x (he ▸ hx1)).2.1.symm
  exact graph_eq_of_fields hv he hs ht

/-- `GRAPH_1:16` (`Th16`) — antisymmetry of subgraph relation: `G1 ⊆ G2 → G2 ⊆ G1 → G1 = G2`. -/
theorem th16 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (h12 : isSubgraph G1 G2) (h21 : isSubgraph G2 G1) : G1 = G2 :=
  th15 h1 h2 h12 (isSubgraph_refl h2)
    (XBOOLE_0.eq_iff_subset.mpr ⟨h12.1, h21.1⟩)
    (XBOOLE_0.eq_iff_subset.mpr ⟨h12.2.1, h21.2.1⟩)

/-- `GRAPH_1:17` (`Th17`) — transitivity of subgraph relation: `G1 ⊆ G2 → G2 ⊆ G3 → G1 ⊆ G3`. -/
theorem th17 {G1 G2 G3 : MultiGraphStruct.{u}}
    (h12 : isSubgraph G1 G2) (h23 : isSubgraph G2 G3) : isSubgraph G1 G3 :=
  ⟨fun x hx => h23.1 x (h12.1 x hx),
    fun x hx => h23.2.1 x (h12.2.1 x hx),
    fun v hv => by
      have hv2 := h12.2.1 v hv
      have h1 := h12.2.2 v hv
      have h2 := h23.2.2 v hv2
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.1 ▸ h1.2.2.1, h2.2.1 ▸ h1.2.2.2⟩⟩

/-- `GRAPH_1:19` (`Th19`) — `G1 ⊆ G1 ∪ G2 ∧ G2 ⊆ G1 ∪ G2` under tolerance. -/
theorem th19 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    isSubgraph G1 (unionGraph G1 G2) ∧ isSubgraph G2 (unionGraph G1 G2) := by
  have hd := def5 h1 h2 hS hT
  constructor
  · refine ⟨fun x hx => hd.1.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx),
      fun x hx => hd.2.1.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx), fun v hv => ?_⟩
    have hv' := hd.2.2.1 v hv
    exact ⟨hv'.1.symm, hv'.2.symm, hv'.1 ▸ (th3 h1 hv).1, hv'.2 ▸ (th3 h1 hv).2⟩
  · refine ⟨fun x hx => hd.1.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx),
      fun x hx => hd.2.1.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx), fun v hv => ?_⟩
    have hv' := hd.2.2.2 v hv
    exact ⟨hv'.1.symm, hv'.2.symm, hv'.1 ▸ (th3 h2 hv).1, hv'.2 ▸ (th3 h2 hv).2⟩

/-- `GRAPH_1:18` (`Th18`) — `G is_sum_of G1, G2 → G1 ⊆ G ∧ G2 ⊆ G`. -/
theorem th18 {G G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hsum : isSumOf G G1 G2) : isSubgraph G1 G ∧ isSubgraph G2 G := by
  rw [hsum.2.2]; exact th19 h1 h2 hsum.2.1 hsum.1

/-- `GRAPH_1:20` (`Th20`) — `(∃ G, G1 ⊆ G ∧ G2 ⊆ G) → G1 ⊆ G1 ∪ G2 ∧ G2 ⊆ G1 ∪ G2`. -/
theorem th20 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hex : ∃ G, isGraph G ∧ isSubgraph G1 G ∧ isSubgraph G2 G) :
    isSubgraph G1 (unionGraph G1 G2) ∧ isSubgraph G2 (unionGraph G1 G2) := by
  rcases hex with ⟨G, hG, h1G, h2G⟩
  have htol := tolerates_of_common_supergraph h1 h2 hG h1G h2G
  exact th19 h1 h2 htol.1 htol.2

/-- `GRAPH_1:21` (`Th21`) — `G1 ⊆ G3 → G2 ⊆ G3 → G is_sum_of G1, G2 → G ⊆ G3`. -/
theorem th21 {G G1 G2 G3 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (h13 : isSubgraph G1 G3) (h23 : isSubgraph G2 G3) (hsum : isSumOf G G1 G2) :
    isSubgraph G G3 := by
  rw [hsum.2.2]
  have hd := def5 h1 h2 hsum.2.1 hsum.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun v hv => ?_⟩
  · rcases (XBOOLE_0.def3 _ _ x).mp (hd.1 ▸ hx) with h | h
    · exact h13.1 x h
    · exact h23.1 x h
  · rcases (XBOOLE_0.def3 _ _ x).mp (hd.2.1 ▸ hx) with h | h
    · exact h13.2.1 x h
    · exact h23.2.1 x h
  · rcases (XBOOLE_0.def3 _ _ v).mp (hd.2.1 ▸ hv) with hv1 | hv2
    · have h1v := hd.2.2.1 v hv1
      have h3v := h13.2.2 v hv1
      exact ⟨h1v.1.trans h3v.1, h1v.2.trans h3v.2.1,
        hd.1.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl h3v.2.2.1),
        hd.1.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl h3v.2.2.2)⟩
    · have h2v := hd.2.2.2 v hv2
      have h3v := h23.2.2 v hv2
      exact ⟨h2v.1.trans h3v.1, h2v.2.trans h3v.2.1,
        hd.1.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr h3v.2.2.1),
        hd.1.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr h3v.2.2.2)⟩
/-- `GRAPH_1:22` (`Th22`) — `G1 ⊆ G → G2 ⊆ G → G1 ∪ G2 ⊆ G`. -/
theorem th22 {G G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2) (hG : isGraph G)
    (h1G : isSubgraph G1 G) (h2G : isSubgraph G2 G) :
    isSubgraph (unionGraph G1 G2) G := by
  have htol := tolerates_of_common_supergraph h1 h2 hG h1G h2G
  exact th21 h1 h2 h1G h2G ⟨htol.2, htol.1, rfl⟩

/-- `GRAPH_1:23` (`Th23`) — `G1 ⊆ G2 → G1 ∪ G2 = G2 ∧ G2 ∪ G1 = G2`. -/
theorem th23 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (h12 : isSubgraph G1 G2) :
    unionGraph G1 G2 = G2 ∧ unionGraph G2 G1 = G2 := by
  have htol := tolerates_of_common_supergraph h1 h2 h2 h12 (isSubgraph_refl h2)
  have huG := unionGraph_isGraph h1 h2 htol.1 htol.2
  have h12u : unionGraph G1 G2 = G2 :=
    th16 huG h2 (th22 h1 h2 h2 h12 (isSubgraph_refl h2)) (th19 h1 h2 htol.1 htol.2).2
  exact ⟨h12u, (th8 h1 h2 htol.1 htol.2).symm.trans h12u⟩

/-- `GRAPH_1:24` (`Th24`) — `(G1 ∪ G2 = G2 ∨ G2 ∪ G1 = G2) → G1 ⊆ G2`. -/
theorem th24 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target)
    (heq : unionGraph G1 G2 = G2 ∨ unionGraph G2 G1 = G2) : isSubgraph G1 G2 := by
  rcases heq with h | h
  · rw [← h]; exact (th19 h1 h2 hS hT).1
  · rw [← h]; exact (th19 h2 h1 (PARTFUN1.tolerates_symm hS) (PARTFUN1.tolerates_symm hT)).2

/-- `GRAPH_1:25` (`Th25`) — every subgraph of an oriented graph is oriented. -/
theorem th25 {G1 G : MultiGraphStruct.{u}} (hG : isOriented G) (hsub : isSubgraph G1 G) :
    isOriented G1 := fun x y hx hy hs ht =>
  hG x y (hsub.2.1 x hx) (hsub.2.1 y hy)
    ((hsub.2.2 x hx).1.symm.trans (hs.trans (hsub.2.2 y hy).1))
    ((hsub.2.2 x hx).2.1.symm.trans (ht.trans (hsub.2.2 y hy).2.1))

/-- `GRAPH_1:26` (`Th26`) — every subgraph of a non-multi graph is non-multi. -/
theorem th26 {G1 G : MultiGraphStruct.{u}} (hG : isNonMulti G) (hsub : isSubgraph G1 G) :
    isNonMulti G1 := fun x y hx hy hor => by
  have hx' := hsub.2.2 x hx
  have hy' := hsub.2.2 y hy
  apply hG x y (hsub.2.1 x hx) (hsub.2.1 y hy)
  rcases hor with ⟨hs, ht⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hx'.1.symm.trans (hs.trans hy'.1), hx'.2.1.symm.trans (ht.trans hy'.2.1)⟩
  · exact Or.inr ⟨hx'.1.symm.trans (h1.trans hy'.2.1), hy'.1.symm.trans (h2.trans hx'.2.1)⟩

/-- `GRAPH_1:27` (`Th27`) — every subgraph of a simple graph is simple. -/
theorem th27 {G1 G : MultiGraphStruct.{u}} (hG : isSimple G) (hsub : isSubgraph G1 G) :
    isSimple G1 := fun ⟨x, hx, heq⟩ =>
  hG ⟨x, hsub.2.1 x hx, (hsub.2.2 x hx).1.symm.trans (heq.trans (hsub.2.2 x hx).2.1)⟩

/-- `GRAPH_1:28` (`Th28`) — `encodeGraph G1 ∈ boolGraph G ↔ G1 ⊆ G`. -/
theorem th28 {G1 G : MultiGraphStruct.{u}} (h1 : isGraph G1) (hG : isGraph G) :
    encodeGraph G1 ∈ boolGraph G ↔ isSubgraph G1 G := by
  rw [boolGraph, AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, H, _, hHG, henc⟩
    exact (encodeGraph_injective henc) ▸ hHG
  · intro h1G
    have hST := th5 h1 hG h1G
    refine ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr
        ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 _ _).mpr h1G.1, (ZFMISC_1.def1 _ _).mpr h1G.2.1⟩,
          (ZFMISC_1.def1 _ _).mpr hST.1⟩,
        (ZFMISC_1.def1 _ _).mpr hST.2⟩,
      G1, h1, h1G, rfl⟩

/-- `GRAPH_1:29` (`Th29`) — `encodeGraph G ∈ boolGraph G`. -/
theorem th29 {G : MultiGraphStruct.{u}} (hG : isGraph G) :
    encodeGraph G ∈ boolGraph G :=
  (th28 hG hG).mpr (isSubgraph_refl hG)

/-- `GRAPH_1:30` (`Th30`) — `G1 ⊆ G2 ↔ boolGraph G1 ⊆ boolGraph G2`. -/
theorem th30 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2) :
    isSubgraph G1 G2 ↔ boolGraph G1 ⊆ boolGraph G2 := by
  constructor
  · intro h12 x hx
    rcases ((AXIOMS.sep_iff _ _ x).mp hx).2 with ⟨H, hHg, hH1, rfl⟩
    exact (th28 hHg h2).mpr (th17 hH1 h12)
  · intro hsub
    exact (th28 h1 h2).mp (hsub _ (th29 h1))

/-- `GRAPH_1:31` (`Th31`) — `{encodeGraph G} ⊆ boolGraph G`. -/
theorem th31 {G : MultiGraphStruct.{u}} (hG : isGraph G) :
    TARSKI.singleton (encodeGraph G) ⊆ boolGraph G := fun x hx =>
  ((TARSKI.def1 _ x).mp hx) ▸ th29 hG

/-- `GRAPH_1:32` (`Th32`) — `boolGraph (G1 ∪ G2) ⊆ boolGraph G1 ∪ boolGraph G2 → G1 ⊆ G2 ∨ G2 ⊆ G1`. -/
theorem th32 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target)
    (hsub : boolGraph (unionGraph G1 G2) ⊆ boolGraph G1 ∪ boolGraph G2) :
    isSubgraph G1 G2 ∨ isSubgraph G2 G1 := by
  have huG := unionGraph_isGraph h1 h2 hS hT
  have hm := hsub _ (th29 huG)
  rcases (XBOOLE_0.def3 _ _ _).mp hm with hm1 | hm2
  · have hu1 : isSubgraph (unionGraph G1 G2) G1 := (th28 huG h1).mp hm1
    exact Or.inr (th17 (th19 h1 h2 hS hT).2 hu1)
  · have hu2 : isSubgraph (unionGraph G1 G2) G2 := (th28 huG h2).mp hm2
    exact Or.inl (th17 (th19 h1 h2 hS hT).1 hu2)

/-- `GRAPH_1:33` (`Th33`) — `boolGraph G1 ∪ boolGraph G2 ⊆ boolGraph (G1 ∪ G2)`. -/
theorem th33 {G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2)
    (hS : PARTFUN1.tolerates G1.Source G2.Source) (hT : PARTFUN1.tolerates G1.Target G2.Target) :
    boolGraph G1 ∪ boolGraph G2 ⊆ boolGraph (unionGraph G1 G2) := by
  have huG := unionGraph_isGraph h1 h2 hS hT
  have h19 := th19 h1 h2 hS hT
  intro x hx
  rcases (XBOOLE_0.def3 _ _ x).mp hx with hx1 | hx2
  · exact (th30 h1 huG).mp h19.1 x hx1
  · exact (th30 h2 huG).mp h19.2 x hx2

/-- `GRAPH_1:34` (`Th34`) — `G1 ∈ bool G → G2 ∈ bool G → (G1 ∪ G2) ∈ bool G`. -/
theorem th34 {G G1 G2 : MultiGraphStruct.{u}} (h1 : isGraph G1) (h2 : isGraph G2) (hG : isGraph G)
    (hm1 : encodeGraph G1 ∈ boolGraph G) (hm2 : encodeGraph G2 ∈ boolGraph G) :
    encodeGraph (unionGraph G1 G2) ∈ boolGraph G := by
  have h1G := (th28 h1 hG).mp hm1
  have h2G := (th28 h2 hG).mp hm2
  have htol := tolerates_of_common_supergraph h1 h2 hG h1G h2G
  exact (th28 (unionGraph_isGraph h1 h2 htol.1 htol.2) hG).mpr (th22 h1 h2 hG h1G h2G)

end GRAPH_1
