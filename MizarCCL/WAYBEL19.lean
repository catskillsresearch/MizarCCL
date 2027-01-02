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
public import MizarCCL.FINSET_1
public import MizarCCL.CLASSES1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_2
public import MizarCCL.COMPTS_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.URYSOHN1
public import MizarCCL.BORSUK_1
public import MizarCCL.CANTOR_1
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_6
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_7
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11

/-!
# WAYBEL19: The Lawson Topology

Full translation of Mizar article `WAYBEL19` by Grzegorz Bancerek (1998),
formalizing Sections III-1.1 through III-1.10 of the *Compendium of Continuous Lattices*
(Gierz, Hofmann, Keimel, Lawson, Mislove, Scott):
- Lower topology `isLower`, `omega R`, local/global bases, continuity and filtered-inf preservation (`Def1`, `Def2`, `Th1`–`Th17`),
- `TopPoset` mode, `TopInd` scheme, refinements and net convergence (`Th18`–`Th28`),
- Lawson topology `isLawson`, `lambda R`, property(S), open/closed sets, filtered nets (`Def3`, `Def4`, `Th29`–`Th43`),
- Compactness and `T_1` of the Lawson topology on complete lattices (Theorem III-1.9),
- Hausdorffness of the Lawson topology on continuous lattices (Theorem III-1.10).
-/

@[expose] public section

namespace WAYBEL19

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (TARSKI.th1 fun x => ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim (not_mem_empty x hx)⟩)

private theorem relStr_carrier_eq {R1 R2 : ORDERS_2.RelStr.{u}} (h : R1 = R2) : R1.carrier = R2.carrier :=
  congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) h

/-- Helper: `{(uparrow x)\` | x ∈ R}`, the canonical subbasis of the lower topology on `R`:
the complement `R.carrier \ uparrow x` in the carrier of each principal upper set `uparrow x`. -/
noncomputable def lowerSubbasis (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool R.carrier)
    (fun U => ∃ x, x ∈ R.carrier ∧ U = R.carrier \ WAYBEL_0.uparrowPt R x)

theorem mem_lowerSubbasis_iff {R : ORDERS_2.RelStr.{u}} {U : TarskiSet.{u}} :
    U ∈ lowerSubbasis R ↔ ∃ x, x ∈ R.carrier ∧ U = R.carrier \ WAYBEL_0.uparrowPt R x := by
  unfold lowerSubbasis; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(ZFMISC_1.def1 R.carrier _).mpr (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1), x, hx, rfl⟩

theorem lowerSubbasis_sub_bool (R : ORDERS_2.RelStr.{u}) :
    lowerSubbasis R ⊆ ZFMISC_1.bool R.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

/-- Helper: generate a `TopSpace` from any prebasis `P ⊆ bool X`. -/
private theorem mkTopFromPrebasis (X P : TarskiSet.{u}) (hP : P ⊆ ZFMISC_1.bool X) :
    let tau := CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X P)
    let T : PRE_TOPC.TopStruct.{u} := ⟨⟨X⟩, tau, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1⟩
    PRE_TOPC.isTopSpace T ∧ CANTOR_1.isPrebasis T P := by
  intro tau T
  have hFMsub : CANTOR_1.FinMeetCl X P ⊆ ZFMISC_1.bool X :=
    fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hT_top : PRE_TOPC.isTopSpace T := by
    refine ⟨?_, ?_, ?_⟩
    · -- X ∈ tau: X ∈ FinMeetCl X P (empty intersection), hence X ∈ UniCl
      have hX_FM : X ∈ CANTOR_1.FinMeetCl X P :=
        CANTOR_1.def3.mpr ⟨∅, XBOOLE_1.th2, XBOOLE_1.th2, FINSET_1.empty_isFinite, (SETFAM_1.def9_empty X).symm⟩
      exact CANTOR_1.def1 hFMsub |>.mpr ⟨TARSKI.singleton X,
        fun U hU => (ZFMISC_1.def1 X U).mpr (((TARSKI.def1 X U).mp hU) ▸ TARSKI.subset_refl X),
        fun U hU => ((TARSKI.def1 X U).mp hU) ▸ hX_FM, ZFMISC_1.th25.symm⟩
    · -- arbitrary union of sets in tau
      intro G _ hG
      let Y := AXIOMS.sep (ZFMISC_1.bool X) (fun W => W ∈ CANTOR_1.FinMeetCl X P ∧ ∃ U, U ∈ G ∧ W ⊆ U)
      refine (CANTOR_1.def1 hFMsub).mpr ⟨Y, fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1,
        fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.1, ?_⟩
      apply TARSKI.th1; intro x
      rw [TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨U, hxU, hUG⟩
        obtain ⟨Z, _, hZFM, hUZ⟩ := (CANTOR_1.def1 hFMsub).mp (hG U hUG)
        rw [hUZ] at hxU
        obtain ⟨W, hxW, hWZ⟩ := (TARSKI.def4 Z x).mp hxU
        have hWU : W ⊆ U := fun z hz => hUZ ▸ (TARSKI.def4 Z z).mpr ⟨W, hz, hWZ⟩
        exact ⟨W, hxW, (AXIOMS.sep_iff _ _ W).mpr ⟨hFMsub W (hZFM W hWZ), hZFM W hWZ, U, hUG, hWU⟩⟩
      · rintro ⟨W, hxW, hWY⟩
        obtain ⟨_, U, hUG, hWU⟩ := ((AXIOMS.sep_iff _ _ W).mp hWY).2
        exact ⟨U, hWU x hxW, hUG⟩
    · -- binary intersection
      intro A B _ _ hA hB
      obtain ⟨ZA, _, hZAFM, hAZ⟩ := (CANTOR_1.def1 hFMsub).mp hA
      obtain ⟨ZB, _, hZBFM, hBZ⟩ := (CANTOR_1.def1 hFMsub).mp hB
      let Y := AXIOMS.sep (ZFMISC_1.bool X) (fun W => ∃ U V, U ∈ ZA ∧ V ∈ ZB ∧ W = U ∩ V)
      have hYFM : Y ⊆ CANTOR_1.FinMeetCl X P := by
        intro W hWY
        obtain ⟨U, V, hUA, hVB, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWY).2
        obtain ⟨FA, hFAsub, hFAP, hFAfin, hUeq⟩ := CANTOR_1.def3.mp (hZAFM U hUA)
        obtain ⟨FB, hFBsub, hFBP, hFBfin, hVeq⟩ := CANTOR_1.def3.mp (hZBFM V hVB)
        refine CANTOR_1.def3.mpr ⟨FA ∪ FB,
          fun S hS => ((XBOOLE_0.def3 FA FB S).mp hS).elim (hFAsub S) (hFBsub S),
          fun S hS => ((XBOOLE_0.def3 FA FB S).mp hS).elim (hFAP S) (hFBP S),
          FINSET_1.union_isFinite hFAfin hFBfin, ?_⟩
        rw [hUeq, hVeq]
        apply TARSKI.th1; intro z
        rw [XBOOLE_0.def4]
        by_cases hFA0 : FA = (∅ : TarskiSet.{u})
        · by_cases hFB0 : FB = (∅ : TarskiSet.{u})
          · have hU0 : FA ∪ FB = (∅ : TarskiSet.{u}) := by
              rw [hFA0, hFB0]; apply TARSKI.th1; intro s; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
            rw [hU0, hFA0, hFB0, SETFAM_1.def9_empty]
            exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
          · have hUeq' : FA ∪ FB = FB := by
              rw [hFA0]; apply TARSKI.th1; intro s; rw [XBOOLE_0.def3]
              exact ⟨fun h => h.elim (fun h0 => False.elim (not_mem_empty s h0)) id, Or.inr⟩
            rw [hUeq', hFA0, SETFAM_1.def9_empty, SETFAM_1.def9 hFB0, SETFAM_1.def1 hFB0]
            exact ⟨fun h => h.2, fun hz => ⟨by
              obtain ⟨S0, hS0⟩ := exists_mem_of_ne_empty hFB0
              exact (ZFMISC_1.def1 X S0).mp (hFBsub S0 hS0) z (hz S0 hS0), hz⟩⟩
        · by_cases hFB0 : FB = (∅ : TarskiSet.{u})
          · have hUeq' : FA ∪ FB = FA := by
              rw [hFB0]; apply TARSKI.th1; intro s; rw [XBOOLE_0.def3]
              exact ⟨fun h => h.elim id (fun h0 => False.elim (not_mem_empty s h0)), Or.inl⟩
            rw [hUeq', hFB0, SETFAM_1.def9_empty, SETFAM_1.def9 hFA0, SETFAM_1.def1 hFA0]
            exact ⟨fun h => h.1, fun hz => ⟨hz, by
              obtain ⟨S0, hS0⟩ := exists_mem_of_ne_empty hFA0
              exact (ZFMISC_1.def1 X S0).mp (hFAsub S0 hS0) z (hz S0 hS0)⟩⟩
          · have hU0 : FA ∪ FB ≠ (∅ : TarskiSet.{u}) := fun h0 => by
              obtain ⟨S0, hS0⟩ := exists_mem_of_ne_empty hFA0
              exact not_mem_empty S0 (h0 ▸ (XBOOLE_0.def3 FA FB S0).mpr (Or.inl hS0))
            rw [SETFAM_1.def9 hFA0, SETFAM_1.def9 hFB0, SETFAM_1.def9 hU0,
                SETFAM_1.def1 hFA0, SETFAM_1.def1 hFB0, SETFAM_1.def1 hU0]
            exact ⟨fun ⟨h1, h2⟩ S hS => ((XBOOLE_0.def3 FA FB S).mp hS).elim (h1 S) (h2 S),
                   fun hz => ⟨fun S hS => hz S ((XBOOLE_0.def3 FA FB S).mpr (Or.inl hS)),
                              fun S hS => hz S ((XBOOLE_0.def3 FA FB S).mpr (Or.inr hS))⟩⟩
      refine (CANTOR_1.def1 hFMsub).mpr ⟨Y, fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, hYFM, ?_⟩
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, hAZ, hBZ, TARSKI.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨⟨U, hxU, hUA⟩, ⟨V, hxV, hVB⟩⟩
        have hUVsub : U ∩ V ⊆ X := fun z hz =>
          (ZFMISC_1.def1 X U).mp (hFMsub U (hZAFM U hUA)) z ((XBOOLE_0.def4 U V z).mp hz).1
        exact ⟨U ∩ V, (XBOOLE_0.def4 U V x).mpr ⟨hxU, hxV⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X _).mpr hUVsub, U, V, hUA, hVB, rfl⟩⟩
      · rintro ⟨W, hxW, hWY⟩
        obtain ⟨U, V, hUA, hVB, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWY).2
        have ⟨hxU, hxV⟩ := (XBOOLE_0.def4 U V x).mp hxW
        exact ⟨⟨U, hxU, hUA⟩, ⟨V, hxV, hVB⟩⟩
  refine ⟨hT_top, hP, ?_, ?_⟩
  · -- P ⊆ tau
    intro U hUP
    have hUFM : U ∈ CANTOR_1.FinMeetCl X P :=
      CANTOR_1.def3.mpr ⟨TARSKI.singleton U,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hP U hUP,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hUP,
        FINSET_1.singleton_isFinite U, by
          have hne : TARSKI.singleton U ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty U (h0 ▸ (TARSKI.def1 U U).mpr rfl)
          rw [SETFAM_1.def9 hne, SETFAM_1.th10]⟩
    exact (CANTOR_1.def1 hFMsub).mpr ⟨TARSKI.singleton U,
      fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hP U hUP,
      fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hUFM, ZFMISC_1.th25.symm⟩
  · -- ∃ B basis of T with B ⊆ FinMeetCl X P
    refine ⟨CANTOR_1.FinMeetCl X P, ⟨hFMsub, ?_, ?_⟩, TARSKI.subset_refl _⟩
    · intro U hUFM
      exact (CANTOR_1.def1 hFMsub).mpr ⟨TARSKI.singleton U,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hFMsub U hUFM,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hUFM, ZFMISC_1.th25.symm⟩
    · exact TARSKI.subset_refl _

/-! ## Section 1: Lower Topology (`Def1`, `Lm1`, `Th1`–`Th17`) -/

/-- Mizar `WAYBEL19:def 1` (1.1. DEFINITION, p. 142 part I): `T` has the lower topology. -/
def isLower (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CANTOR_1.isPrebasis T.toTopStruct (lowerSubbasis T.toRelStr)

/-- Mizar `WAYBEL19:Lm1` — equal `RelStr`s have the same `lowerSubbasis`. -/
theorem lm1 {L T : ORDERS_2.RelStr.{u}} (hEq : L = T) :
    lowerSubbasis L = lowerSubbasis T := by rw [hEq]

/-- Registration: every 1-element reflexive `TopSpace` `TopRelStr` is `lower`. -/
theorem trivial_reflexive_isLower {T : WAYBEL_9.TopRelStr.{u}}
    (hTop : PRE_TOPC.isTopSpace T.toTopStruct) (hrefl : ORDERS_2.isReflexive T.toRelStr)
    {x0 : TarskiSet.{u}} (h1 : T.carrier = TARSKI.singleton x0) :
    isLower T := by
  have hx0 : x0 ∈ T.carrier := h1.symm ▸ (TARSKI.def1 x0 x0).mpr rfl
  have hsub : lowerSubbasis T.toRelStr = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro U
    rw [mem_lowerSubbasis_iff, TARSKI.def1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxx0 : x = x0 := (TARSKI.def1 x0 x).mp (h1 ▸ hx)
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def5]
      refine ⟨fun ⟨hz, hnot⟩ => False.elim (hnot ?_), fun h => False.elim (not_mem_empty z h)⟩
      have hzx0 : z = x0 := (TARSKI.def1 x0 z).mp (h1 ▸ hz)
      rw [hzx0, hxx0]; exact (WAYBEL_0.th18 (L := T.toRelStr) hx0 hx0).mpr (hrefl x0 hx0)
    · rintro rfl
      refine ⟨x0, hx0, ?_⟩
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def5]
      refine ⟨fun h => False.elim (not_mem_empty z h), fun ⟨hz, hnot⟩ => False.elim (hnot ?_)⟩
      have hzx0 : z = x0 := (TARSKI.def1 x0 z).mp (h1 ▸ hz)
      rw [hzx0]; exact (WAYBEL_0.th18 (L := T.toRelStr) hx0 hx0).mpr (hrefl x0 hx0)
  unfold isLower; rw [hsub]
  have hPsub : TARSKI.singleton (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool T.carrier := fun U hU =>
    ((TARSKI.def1 ∅ U).mp hU) ▸ (ZFMISC_1.def1 T.carrier ∅).mpr XBOOLE_1.th2
  refine ⟨hPsub, fun U hU => ((TARSKI.def1 ∅ U).mp hU) ▸ PRE_TOPC.th1 hTop,
    T.topology, ⟨T.topology_family, TARSKI.subset_refl _, fun U hU =>
      (CANTOR_1.def1 T.topology_family).mpr ⟨TARSKI.singleton U,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ T.topology_family U hU,
        fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hU, ZFMISC_1.th25.symm⟩⟩, ?_⟩
  intro U hU
  have hUsub : U ⊆ TARSKI.singleton x0 := h1 ▸ (ZFMISC_1.def1 T.carrier U).mp (T.topology_family U hU)
  by_cases hU0 : U = (∅ : TarskiSet.{u})
  · rw [hU0]
    exact CANTOR_1.def3.mpr ⟨TARSKI.singleton ∅, hPsub, TARSKI.subset_refl _,
      FINSET_1.singleton_isFinite ∅, by
        have hne : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ ∅ := fun h0 => by
          have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 ∅ ∅).mpr rfl
          rw [h0] at hm; exact not_mem_empty ∅ hm
        rw [SETFAM_1.def9 hne, SETFAM_1.th10]⟩
  · have hUeq : U = T.carrier := by
      rw [h1]; apply TARSKI.th1; intro z; rw [TARSKI.def1]
      refine ⟨fun hz => (TARSKI.def1 x0 z).mp (hUsub z hz), fun hz => ?_⟩
      obtain ⟨w, hw⟩ := exists_mem_of_ne_empty hU0
      have hwx0 : w = x0 := (TARSKI.def1 x0 w).mp (hUsub w hw)
      rwa [hz, ← hwx0]
    rw [hUeq]
    exact CANTOR_1.def3.mpr ⟨∅, XBOOLE_1.th2, XBOOLE_1.th2, FINSET_1.empty_isFinite, (SETFAM_1.def9_empty T.carrier).symm⟩

/-- Mizar `WAYBEL19:1` & registration — every non-empty `RelStr` has a `lower` correct `TopAugmentation`. -/
theorem th1 (L : ORDERS_2.RelStr.{u}) (_hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ T : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L T ∧
      PRE_TOPC.isTopSpace T.toTopStruct ∧ isLower T := by
  have hmk := mkTopFromPrebasis L.carrier (lowerSubbasis L) (lowerSubbasis_sub_bool L)
  let tau := CANTOR_1.UniCl L.carrier (CANTOR_1.FinMeetCl L.carrier (lowerSubbasis L))
  let T : WAYBEL_9.TopRelStr.{u} :=
    { carrier := L.carrier
      InternalRel := L.InternalRel
      internalRel_rel := L.internalRel_rel
      topology := tau
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  exact ⟨T, rfl, hmk.1, hmk.2⟩

/-- Mizar `WAYBEL19:2` — two `lower` `TopSpace` `TopRelStr`s with the same `RelStr` have the same topology. -/
theorem th2 {L1 L2 : WAYBEL_9.TopRelStr.{u}}
    (h1 : PRE_TOPC.isTopSpace L1.toTopStruct) (h2 : PRE_TOPC.isTopSpace L2.toTopStruct)
    (hlo1 : isLower L1) (hlo2 : isLower L2) (hEq : L1.toRelStr = L2.toRelStr) :
    L1.topology = L2.topology :=
  YELLOW_9.th26 h1 h2 (relStr_carrier_eq hEq) hlo1 (hEq ▸ hlo2)

/-- Mizar `WAYBEL19:def 2` (1.1. DEFINITION, p. 142 part II): the lower topology `omega R`. -/
noncomputable def omega (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  CANTOR_1.UniCl R.carrier (CANTOR_1.FinMeetCl R.carrier (lowerSubbasis R))

theorem def2 {R : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hAug : YELLOW_9.isTopAugmentation R T) (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hlo : isLower T) :
    omega R = T.topology := by
  have hmk := mkTopFromPrebasis R.carrier (lowerSubbasis R) (lowerSubbasis_sub_bool R)
  exact YELLOW_9.th26 hmk.1 hTop (relStr_carrier_eq hAug).symm hmk.2 (hAug ▸ hlo)

/-- Mizar `WAYBEL19:3` — equal `RelStr`s have the same `omega`. -/
theorem th3 {R1 R2 : ORDERS_2.RelStr.{u}} (hEq : R1 = R2) : omega R1 = omega R2 := by rw [hEq]

/-- Mizar `WAYBEL19:4` — in a `lower` `TopRelStr`, `(uparrow x)`` is open and `uparrow x` is closed. -/
theorem th4 {T : WAYBEL_9.TopRelStr.{u}} (hlo : isLower T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) ∧
    PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr x) := by
  have hop : PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) :=
    hlo.2.1 _ (mem_lowerSubbasis_iff.mpr ⟨x, hx, rfl⟩)
  exact ⟨hop, hop⟩

/-- Helper: `(uparrow x)`` is lower in a transitive `RelStr`. -/
private theorem compl_uparrow_isLower {R : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive R)
    {x : TarskiSet.{u}} (hx : x ∈ R.carrier) :
    WAYBEL_0.isLower R (R.carrier \ WAYBEL_0.uparrowPt R x) := by
  intro a b ha hb haU hba
  have ⟨_, hnot⟩ := (XBOOLE_0.def5 _ _ a).mp haU
  refine (XBOOLE_0.def5 _ _ b).mpr ⟨hb, fun hbup => hnot ?_⟩
  have hxb := (WAYBEL_0.th18 hx hb).mp hbup
  exact (WAYBEL_0.th18 hx ha).mpr (ht x b a hx hb ha hxb hba)

/-- Mizar `WAYBEL19:5` — every open set in a transitive `lower` `TopRelStr` is lower. -/
theorem th5 {T : WAYBEL_9.TopRelStr.{u}} (ht : ORDERS_2.isTransitive T.toRelStr) (hlo : isLower T)
    {A : TarskiSet.{u}} (hAop : PRE_TOPC.isOpen T.toTopStruct A) :
    WAYBEL_0.isLower T.toRelStr A := by
  obtain ⟨B, hB, hBFM⟩ := hlo.2.2
  obtain ⟨Y, _, hYB, hAY⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 A hAop)
  intro a b ha hb haA hba
  rw [hAY] at haA ⊢
  obtain ⟨W, haW, hWY⟩ := (TARSKI.def4 Y a).mp haA
  obtain ⟨F, hFsub, hFP, _, hWeq⟩ := CANTOR_1.def3.mp (hBFM W (hYB W hWY))
  refine (TARSKI.def4 Y b).mpr ⟨W, ?_, hWY⟩
  rw [hWeq] at haW ⊢
  by_cases hF0 : F = (∅ : TarskiSet.{u})
  · rw [hF0, SETFAM_1.def9_empty]; exact hb
  · rw [SETFAM_1.def9 hF0, SETFAM_1.def1 hF0] at haW ⊢
    intro U hUF
    obtain ⟨x, hx, rfl⟩ := mem_lowerSubbasis_iff.mp (hFP U hUF)
    exact compl_uparrow_isLower ht hx a b ha hb (haW _ hUF) hba

/-- Mizar `WAYBEL19:6` — every closed set in a transitive `lower` `TopRelStr` is upper. -/
theorem th6 {T : WAYBEL_9.TopRelStr.{u}} (ht : ORDERS_2.isTransitive T.toRelStr) (hlo : isLower T)
    {A : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (hAcl : PRE_TOPC.isClosed T.toTopStruct A) :
    WAYBEL_0.isUpper T.toRelStr A := by
  have hloC := th5 ht hlo hAcl
  intro a b ha hb haA hab
  exact Classical.byContradiction fun hbnot =>
    ((XBOOLE_0.def5 _ _ a).mp (hloC b a hb ha ((XBOOLE_0.def5 _ _ b).mpr ⟨hb, hbnot⟩) hab)).2 haA

/-- Helper: `{(uparrow F)\` | F ⊆ T finite}`, the canonical basis of the lower topology:
the complement `R.carrier \ uparrow F` in the carrier of the upper set of each finite `F`. -/
noncomputable def lowerBasis (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool R.carrier)
    (fun U => ∃ F, F ⊆ R.carrier ∧ FINSET_1.isFinite F ∧ U = R.carrier \ WAYBEL_0.uparrow R F)

theorem mem_lowerBasis_iff {R : ORDERS_2.RelStr.{u}} {U : TarskiSet.{u}} :
    U ∈ lowerBasis R ↔ ∃ F, F ⊆ R.carrier ∧ FINSET_1.isFinite F ∧ U = R.carrier \ WAYBEL_0.uparrow R F := by
  unfold lowerBasis; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨F, hF, hFfin, rfl⟩
    exact ⟨(ZFMISC_1.def1 R.carrier _).mpr (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1), F, hF, hFfin, rfl⟩

/-- Key set identity: `FinMeetCl R.carrier (lowerSubbasis R) = lowerBasis R`. -/
private theorem FinMeetCl_lowerSubbasis_eq (R : ORDERS_2.RelStr.{u}) :
    CANTOR_1.FinMeetCl R.carrier (lowerSubbasis R) = lowerBasis R := by
  apply TARSKI.th1; intro U
  rw [CANTOR_1.def3, mem_lowerBasis_iff]
  constructor
  · rintro ⟨G, _, hGsub, hGfin, rfl⟩
    -- Map each W ∈ G to an x ∈ R.carrier with W = (uparrow x)`
    have hex : ∀ W, W ∈ G → ∃ x, x ∈ R.carrier ∧ W = R.carrier \ WAYBEL_0.uparrowPt R x :=
      fun W hW => mem_lowerSubbasis_iff.mp (hGsub W hW)
    open Classical in
    obtain ⟨g, hgfn, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda G
      (fun W => if h : W ∈ G then Classical.choose (hex W h) else ∅)
    let F' := RELAT_1.rng g
    have hF'sub : F' ⊆ R.carrier := by
      intro x hx
      obtain ⟨W, hWd, rfl⟩ := (FUNCT_1.def3 hgfn.2).mp hx
      have hWG : W ∈ G := hgdom ▸ hWd
      rw [hgapp W hWG, dite_eq_left hWG]
      exact (Classical.choose_spec (hex W hWG)).1
    have hF'fin : FINSET_1.isFinite F' := by
      have : F' = RELAT_1.image g G := by
        apply TARSKI.th1; intro y
        rw [FUNCT_1.def3 hgfn.2, RELAT_1.def13, hgdom]
        exact ⟨fun ⟨W, hW, hEq⟩ => ⟨W, hEq ▸ FUNCT_1.def2.1 (hgdom.symm ▸ hW), hW⟩,
          fun ⟨W, hWy, hW⟩ => ⟨W, hW, ((FUNCT_1.th1 hgfn.2).mp hWy).2⟩⟩
      rw [this]; exact FINSET_1.image_isFinite hgfn hGfin
    refine ⟨F', hF'sub, hF'fin, ?_⟩
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5]
    by_cases hG0 : G = (∅ : TarskiSet.{u})
    · rw [hG0, SETFAM_1.def9_empty]
      have hF'0 : F' = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro x
        refine ⟨fun hx => ?_, fun h => False.elim (not_mem_empty x h)⟩
        obtain ⟨W, hWd, _⟩ := (FUNCT_1.def3 hgfn.2).mp hx
        exact False.elim (not_mem_empty W (hG0 ▸ (hgdom ▸ hWd)))
      rw [hF'0]
      exact ⟨fun hz => ⟨hz, fun hup => by
        obtain ⟨y, _, _, hy0⟩ := (WAYBEL_0.def16 hz).mp hup
        exact not_mem_empty y hy0⟩, fun h => h.1⟩
    · rw [SETFAM_1.def9 hG0, SETFAM_1.def1 hG0]
      constructor
      · intro hall
        obtain ⟨W0, hW0⟩ := exists_mem_of_ne_empty hG0
        have hzR : z ∈ R.carrier :=
          (ZFMISC_1.def1 R.carrier W0).mp (lowerSubbasis_sub_bool R W0 (hGsub W0 hW0)) z (hall W0 hW0)
        refine ⟨hzR, fun hzup => ?_⟩
        obtain ⟨x, _, hxz, hxF'⟩ := (WAYBEL_0.def16 hzR).mp hzup
        obtain ⟨W, hWd, rfl⟩ := (FUNCT_1.def3 hgfn.2).mp hxF'
        have hWG : W ∈ G := hgdom ▸ hWd
        rw [hgapp W hWG, dite_eq_left hWG] at hxz
        have hWeq := (Classical.choose_spec (hex W hWG)).2
        have hzW := hall W hWG
        rw [hWeq] at hzW
        exact ((XBOOLE_0.def5 _ _ z).mp hzW).2 ((WAYBEL_0.th18 (Classical.choose_spec (hex W hWG)).1 hzR).mpr hxz)
      · rintro ⟨hzR, hnotup⟩ W hWG
        have hspec := Classical.choose_spec (hex W hWG)
        rw [hspec.2]
        refine (XBOOLE_0.def5 _ _ z).mpr ⟨hzR, fun hzup => hnotup ?_⟩
        have hxz := (WAYBEL_0.th18 hspec.1 hzR).mp hzup
        have hxF' : Classical.choose (hex W hWG) ∈ F' := by
          rw [FUNCT_1.def3 hgfn.2]
          exact ⟨W, hgdom.symm ▸ hWG, by rw [hgapp W hWG, dite_eq_left hWG]⟩
        exact (WAYBEL_0.def16 hzR).mpr ⟨_, hspec.1, hxz, hxF'⟩
  · rintro ⟨F, hFsub, hFfin, rfl⟩
    obtain ⟨g, hgfn, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda F
      (fun x => R.carrier \ WAYBEL_0.uparrowPt R x)
    let G := RELAT_1.rng g
    have hGP : G ⊆ lowerSubbasis R := by
      intro W hW
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hgfn.2).mp hW
      have hxF : x ∈ F := hgdom ▸ hxd
      rw [hgapp x hxF]
      exact mem_lowerSubbasis_iff.mpr ⟨x, hFsub x hxF, rfl⟩
    have hGfin : FINSET_1.isFinite G := by
      have : G = RELAT_1.image g F := by
        apply TARSKI.th1; intro y
        rw [FUNCT_1.def3 hgfn.2, RELAT_1.def13, hgdom]
        exact ⟨fun ⟨x, hx, hEq⟩ => ⟨x, hEq ▸ FUNCT_1.def2.1 (hgdom.symm ▸ hx), hx⟩,
          fun ⟨x, hxy, hx⟩ => ⟨x, hx, ((FUNCT_1.th1 hgfn.2).mp hxy).2⟩⟩
      rw [this]; exact FINSET_1.image_isFinite hgfn hFfin
    refine ⟨G, fun W hW => lowerSubbasis_sub_bool R W (hGP W hW), hGP, hGfin, ?_⟩
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5]
    by_cases hG0 : G = (∅ : TarskiSet.{u})
    · rw [hG0, SETFAM_1.def9_empty]
      have hF0 : F = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro x
        refine ⟨fun hx => ?_, fun h => False.elim (not_mem_empty x h)⟩
        have hm : FUNCT_1.apply g x ∈ G := (FUNCT_1.def3 hgfn.2).mpr ⟨x, hgdom.symm ▸ hx, rfl⟩
        exact False.elim (not_mem_empty _ (hG0 ▸ hm))
      rw [hF0]
      exact ⟨fun h => h.1, fun hz => ⟨hz, fun hup => by
        obtain ⟨y, _, _, hy0⟩ := (WAYBEL_0.def16 hz).mp hup
        exact not_mem_empty y hy0⟩⟩
    · rw [SETFAM_1.def9 hG0, SETFAM_1.def1 hG0]
      constructor
      · rintro ⟨hzR, hnotup⟩ W hWG
        obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hgfn.2).mp hWG
        have hxF : x ∈ F := hgdom ▸ hxd
        rw [hgapp x hxF]
        exact (XBOOLE_0.def5 _ _ z).mpr ⟨hzR, fun hzup => hnotup
          ((WAYBEL_0.def16 hzR).mpr ⟨x, hFsub x hxF, (WAYBEL_0.th18 (hFsub x hxF) hzR).mp hzup, hxF⟩)⟩
      · intro hall
        obtain ⟨W0, hW0⟩ := exists_mem_of_ne_empty hG0
        have hzR : z ∈ R.carrier :=
          (ZFMISC_1.def1 R.carrier W0).mp (lowerSubbasis_sub_bool R W0 (hGP W0 hW0)) z (hall W0 hW0)
        refine ⟨hzR, fun hzup => ?_⟩
        obtain ⟨x, _, hxz, hxF⟩ := (WAYBEL_0.def16 hzR).mp hzup
        have hWG : R.carrier \ WAYBEL_0.uparrowPt R x ∈ G := by
          rw [FUNCT_1.def3 hgfn.2]; exact ⟨x, hgdom.symm ▸ hxF, (hgapp x hxF).symm⟩
        exact ((XBOOLE_0.def5 _ _ z).mp (hall _ hWG)).2 ((WAYBEL_0.th18 (hFsub x hxF) hzR).mpr hxz)

/-- Mizar `WAYBEL19:7` — `T` is lower iff `{(uparrow F)\` | F finite}` is a Basis of `T`. -/
theorem th7 {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct) :
    isLower T ↔ CANTOR_1.isBasis T.toTopStruct (lowerBasis T.toRelStr) := by
  have hFM := FinMeetCl_lowerSubbasis_eq T.toRelStr
  constructor
  · intro hlo
    have hEq := def2 (R := T.toRelStr) rfl hTop hlo
    unfold omega at hEq
    rw [hFM] at hEq
    have hLBsub : lowerBasis T.toRelStr ⊆ ZFMISC_1.bool T.carrier :=
      fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    refine ⟨hLBsub, fun U hU => ?_, fun U hU => hEq ▸ hU⟩
    show U ∈ T.topology
    rw [← hEq]
    exact (CANTOR_1.def1 hLBsub).mpr ⟨TARSKI.singleton U,
      fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hLBsub U hU,
      fun S hS => ((TARSKI.def1 U S).mp hS) ▸ hU, ZFMISC_1.th25.symm⟩
  · intro hB
    refine ⟨lowerSubbasis_sub_bool T.toRelStr, fun U hU => ?_, lowerBasis T.toRelStr, hB, hFM ▸ TARSKI.subset_refl _⟩
    obtain ⟨x, hx, rfl⟩ := mem_lowerSubbasis_iff.mp hU
    have h1 : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x ∈ lowerBasis T.toRelStr :=
      mem_lowerBasis_iff.mpr ⟨TARSKI.singleton x,
        fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hx, FINSET_1.singleton_isFinite x, rfl⟩
    exact hB.2.1 _ h1

/-- Mizar `WAYBEL19:8` (1.2. LEMMA (i) generalized) — if `f : S → T` preserves infs of all non-empty subsets,
then `f` is continuous for the lower topologies on complete lattices `S, T`. -/
theorem th8 {S T : WAYBEL_9.TopRelStr.{u}}
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlo : isLower S) (hTlo : isLower T)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (_hTc : LATTICE3.isCompletePoset T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : ∀ X, X ⊆ S.carrier → X ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.preservesInfOf S.toRelStr T.toRelStr f X) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f := by
  have hfdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  -- It suffices to show f ⁻¹' ((uparrow y)`) is open in S for each y ∈ T, i.e. f ⁻¹' (uparrow y) is closed!
  refine (YELLOW_9.th35 hStop hTtop hTne hTlo hf).mpr fun U hU => ?_
  obtain ⟨y, hy, rfl⟩ := mem_lowerSubbasis_iff.mp hU
  let X := RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr y)
  have hXS : X ⊆ S.carrier := fun z hz => by
    obtain ⟨w, hzw, _⟩ := (RELAT_1.def14 f _ z).mp hz
    exact hfdom ▸ (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
  have hinv_compl : RELAT_1.invimage f (T.toRelStr.carrier \ WAYBEL_0.uparrowPt T.toRelStr y) = S.carrier \ X := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨w, hzw, hw⟩
      have hzS : z ∈ S.carrier := hfdom ▸ (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
      refine ⟨hzS, fun ⟨w', hzw', hw'⟩ => ?_⟩
      have hww' : w = w' := ((FUNCT_1.th1 hf.1.1.2).mp hzw).2.trans ((FUNCT_1.th1 hf.1.1.2).mp hzw').2.symm
      exact ((XBOOLE_0.def5 _ _ w).mp hw).2 (hww' ▸ hw')
    · rintro ⟨hzS, hnot⟩
      have hpair := FUNCT_1.def2.1 (hfdom.symm ▸ hzS)
      have hfzT : FUNCT_1.apply f z ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2
      exact ⟨FUNCT_1.apply f z, hpair, (XBOOLE_0.def5 _ _ _).mpr ⟨hfzT, fun hup => hnot ⟨_, hpair, hup⟩⟩⟩
  rw [hinv_compl]
  by_cases hX0 : X = (∅ : TarskiSet.{u})
  · rw [hX0]
    have : S.carrier \ (∅ : TarskiSet.{u}) = S.carrier := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty z⟩⟩
    rw [this]; exact hStop.1
  · -- f preserves inf of X, so f(inf X) = inf(f.:X) ≥ y, hence inf X ∈ X.
    -- Also f is monotone (since preserves binary infs!), so X = uparrow (inf X)!
    have hinf_ex := (YELLOW_0.th17 hSc hSlat.2.2.2.2 X).2
    have hprX := hpres X hXS hX0 hinf_ex
    have hinfS : YELLOW_0.inf X S.toRelStr ∈ S.carrier := (YELLOW_0.def10 hinf_ex).1
    have hf_inf_eq : FUNCT_1.apply f (YELLOW_0.inf X S.toRelStr) = YELLOW_0.inf (RELAT_1.image f X) T.toRelStr :=
      hprX.2.symm
    have hy_lb : LATTICE3.isLEThan T.toRelStr y (RELAT_1.image f X) := by
      intro b hbT hbImg
      obtain ⟨a, hab, haX⟩ := (RELAT_1.def13 f X b).mp hbImg
      obtain ⟨w, haw, hwup⟩ := (RELAT_1.def14 f _ a).mp haX
      have hbw : b = w := ((FUNCT_1.th1 hf.1.1.2).mp hab).2.trans ((FUNCT_1.th1 hf.1.1.2).mp haw).2.symm
      exact (WAYBEL_0.th18 hy hbT).mp (hbw ▸ hwup)
    have hy_le_finf : ORDERS_2.le T.toRelStr y (FUNCT_1.apply f (YELLOW_0.inf X S.toRelStr)) := by
      rw [hf_inf_eq]; exact (YELLOW_0.def10 hprX.1).2.2.1 y hy hy_lb
    -- Monotonicity of f from preserving inf of {a, b}
    have hf_mono : ∀ a b, a ∈ S.carrier → b ∈ S.carrier → ORDERS_2.le S.toRelStr a b →
        ORDERS_2.le T.toRelStr (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
      intro a b ha hb hab
      let P := TARSKI.upair a b
      have hPS : P ⊆ S.carrier := fun z hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ ha) (· ▸ hb)
      have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty a (h0 ▸ (TARSKI.def2 a b a).mpr (Or.inl rfl))
      have hPex := (YELLOW_0.th17 hSc hSlat.2.2.2.2 P).2
      have hinfP : YELLOW_0.inf P S.toRelStr = a := by
        refine ((YELLOW_0.def10 hPex).2.2.2 a ha (fun z _ hzP => ?_) (fun _ _ hclb => hclb a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)))).symm
        rcases (TARSKI.def2 a b z).mp hzP with hza | hzb
        · rw [hza]; exact hSlat.2.2.1 a ha
        · rw [hzb]; exact hab
      have hprP := hpres P hPS hPne hPex
      rw [hinfP] at hprP
      have hfbImg : FUNCT_1.apply f b ∈ RELAT_1.image f P :=
        (RELAT_1.def13 f P _).mpr ⟨b, FUNCT_1.def2.1 (hfdom.symm ▸ hb), (TARSKI.def2 a b b).mpr (Or.inr rfl)⟩
      have hfbT : FUNCT_1.apply f b ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hb)))).2
      exact hprP.2 ▸ (YELLOW_0.def10 hprP.1).2.1 (FUNCT_1.apply f b) hfbT hfbImg
    have hXeq : X = WAYBEL_0.uparrowPt S.toRelStr (YELLOW_0.inf X S.toRelStr) := by
      apply TARSKI.th1; intro z
      constructor
      · intro hzX
        exact (WAYBEL_0.th18 hinfS (hXS z hzX)).mpr ((YELLOW_0.def10 hinf_ex).2.1 z (hXS z hzX) hzX)
      · intro hzup
        have hzS : z ∈ S.carrier := WAYBEL_0.uparrow_sub S.toRelStr _ z hzup
        have hle := (WAYBEL_0.th18 hinfS hzS).mp hzup
        have hfzT : FUNCT_1.apply f z ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hzS)))).2
        have hfinfT : FUNCT_1.apply f (YELLOW_0.inf X S.toRelStr) ∈ T.carrier :=
          (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hinfS)))).2
        have hy_le_fz := hTlat.2.2.2.1 y (FUNCT_1.apply f (YELLOW_0.inf X S.toRelStr)) (FUNCT_1.apply f z)
          hy hfinfT hfzT hy_le_finf (hf_mono _ _ hinfS hzS hle)
        exact (RELAT_1.def14 f _ z).mpr ⟨FUNCT_1.apply f z, FUNCT_1.def2.1 (hfdom.symm ▸ hzS),
          (WAYBEL_0.th18 hy hfzT).mpr hy_le_fz⟩
    rw [hXeq]
    exact (th4 hSlo hinfS).1

/-- Mizar `WAYBEL19:9` (1.2. LEMMA (i), p. 143) — infs-preserving map between lower complete TopLattices is continuous. -/
theorem th9 {S T : WAYBEL_9.TopRelStr.{u}}
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlo : isLower S) (hTlo : isLower T)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : WAYBEL_0.isInfsPreserving S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f :=
  th8 hStop hTtop hSne hTne hSlo hTlo hSlat hTlat hSc hTc hf (fun X hX _ => hpres X hX)

/-- Mizar `WAYBEL19:10` — criterion for `inf F ∈ Cl F` via a prebasis. -/
theorem th10 {T : WAYBEL_9.TopRelStr.{u}} (_hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlo : isLower T) (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    {BB F : TarskiSet.{u}} (hBB : CANTOR_1.isPrebasis T.toTopStruct BB)
    (hF : F ⊆ T.carrier) (hFne : F ≠ (∅ : TarskiSet.{u})) (hFfil : WAYBEL_0.isFiltered T.toRelStr F)
    (hmeet : ∀ A, A ⊆ T.carrier → A ∈ BB → YELLOW_0.inf F T.toRelStr ∈ A → ¬ XBOOLE_0.misses F A) :
    YELLOW_0.inf F T.toRelStr ∈ PRE_TOPC.Cl T.toTopStruct F := by
  have hinf_ex := (YELLOW_0.th17 hTc hTlat.2.2.2.2 F).2
  have hinfT : YELLOW_0.inf F T.toRelStr ∈ T.carrier := (YELLOW_0.def10 hinf_ex).1
  refine (PRE_TOPC.def7 hinfT).mpr fun G _ hGop hinfG => ?_
  obtain ⟨B, hB, hBFM⟩ := hBB.2.2
  obtain ⟨Y, _, hYB, hGY⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 G hGop)
  rw [hGY] at hinfG
  obtain ⟨W, hinfW, hWY⟩ := (TARSKI.def4 Y _).mp hinfG
  obtain ⟨K, _, hKBB, hKfin, hWeq⟩ := CANTOR_1.def3.mp (hBFM W (hYB W hWY))
  have hWG : W ⊆ G := fun z hz => hGY ▸ (TARSKI.def4 Y z).mpr ⟨W, hz, hWY⟩
  -- Prove by finite induction on K that ∃ x ∈ F, x ∈ Intersect T.carrier K
  have hKmeet : ∀ K', FINSET_1.isFinite K' → K' ⊆ K → ∃ x, x ∈ F ∧ x ∈ SETFAM_1.Intersect T.carrier K' := by
    intro K' hK'fin
    refine FINSET_1.sch_Finite (P := fun K' => K' ⊆ K → ∃ x, x ∈ F ∧ x ∈ SETFAM_1.Intersect T.carrier K')
      hK'fin ?_ ?_
    · intro _
      obtain ⟨x, hxF⟩ := exists_mem_of_ne_empty hFne
      exact ⟨x, hxF, (SETFAM_1.def9_empty T.carrier).symm ▸ hF x hxF⟩
    · intro A K0 _ _ ih hsub
      have hAK : A ∈ K := hsub A ((XBOOLE_0.def3 K0 (TARSKI.singleton A) A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
      have hK0K : K0 ⊆ K := fun S hS => hsub S ((XBOOLE_0.def3 K0 (TARSKI.singleton A) S).mpr (Or.inl hS))
      obtain ⟨x0, hx0F, hx0I⟩ := ih hK0K
      have hABB : A ∈ BB := hKBB A hAK
      have hAT : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hBB.1 A hABB)
      have hinfA : YELLOW_0.inf F T.toRelStr ∈ A := by
        have hKne : K ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty A (h0 ▸ hAK)
        rw [hWeq, SETFAM_1.def9 hKne, SETFAM_1.def1 hKne] at hinfW
        exact hinfW A hAK
      obtain ⟨x1, hx1⟩ := exists_mem_of_ne_empty (hmeet A hAT hABB hinfA)
      have ⟨hx1F, hx1A⟩ := (XBOOLE_0.def4 F A x1).mp hx1
      obtain ⟨z, _, hzF, hzx0, hzx1⟩ := hFfil x0 x1 (hF x0 hx0F) (hF x1 hx1F) hx0F hx1F
      have hA_lo : WAYBEL_0.isLower T.toRelStr A := th5 hTlat.2.2.2.1 hTlo (hBB.2.1 A hABB)
      have hzA : z ∈ A := hA_lo x1 z (hF x1 hx1F) (hF z hzF) hx1A hzx1
      have hne' : K0 ∪ TARSKI.singleton A ≠ (∅ : TarskiSet.{u}) := fun h0 =>
        not_mem_empty A (h0 ▸ (XBOOLE_0.def3 K0 _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
      refine ⟨z, hzF, ?_⟩
      rw [SETFAM_1.def9 hne', SETFAM_1.def1 hne']
      intro S hS
      rcases (XBOOLE_0.def3 K0 (TARSKI.singleton A) S).mp hS with hSK0 | hSA
      · have hK0ne : K0 ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty S (h0 ▸ hSK0)
        rw [SETFAM_1.def9 hK0ne, SETFAM_1.def1 hK0ne] at hx0I
        have hS_lo : WAYBEL_0.isLower T.toRelStr S := th5 hTlat.2.2.2.1 hTlo (hBB.2.1 S (hKBB S (hK0K S hSK0)))
        exact hS_lo x0 z (hF x0 hx0F) (hF z hzF) (hx0I S hSK0) hzx0
      · exact ((TARSKI.def1 A S).mp hSA) ▸ hzA
  obtain ⟨x, hxF, hxW⟩ := hKmeet K hKfin (TARSKI.subset_refl K)
  exact fun h0 => not_mem_empty x (h0 ▸ (XBOOLE_0.def4 F G x).mpr ⟨hxF, hWG x (hWeq.symm ▸ hxW)⟩)
/-- Mizar `WAYBEL19:11` (1.2. LEMMA (ii), p. 143) — a continuous map between lower complete
`TopLattice`s is filtered-infs-preserving. -/
theorem th11 {S T : WAYBEL_9.TopRelStr.{u}}
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (_hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlo : isLower S) (hTlo : isLower T)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f) :
    WAYBEL_0.isFilteredInfsPreserving S.toRelStr T.toRelStr f := by
  have hfdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  have hSpos := hSlat.2.2
  have hTpos := hTlat.2.2
  have hf_mono : ∀ x y, x ∈ S.carrier → y ∈ S.carrier → ORDERS_2.le S.toRelStr x y →
      ORDERS_2.le T.toRelStr (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
    intro x y hx hy hxy
    have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
      (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hx)))).2
    have hfyT : FUNCT_1.apply f y ∈ T.carrier :=
      (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hy)))).2
    have hup_cl : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr (FUNCT_1.apply f x)) :=
      (th4 hTlo hfxT).2
    have hinv_sub : RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (FUNCT_1.apply f x)) ⊆ S.carrier := by
      intro z hz; obtain ⟨w, hzw, _⟩ := (RELAT_1.def14 f _ z).mp hz
      exact hfdom ▸ (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
    have hinv_cl : PRE_TOPC.isClosed S.toTopStruct (RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (FUNCT_1.apply f x))) :=
      hcont _ (WAYBEL_0.uparrow_sub T.toRelStr _) hup_cl
    have hinv_up : WAYBEL_0.isUpper S.toRelStr (RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (FUNCT_1.apply f x))) :=
      th6 hSpos.2.1 hSlo hinv_sub hinv_cl
    have hx_mem : x ∈ RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (FUNCT_1.apply f x)) :=
      (RELAT_1.def14 f _ x).mpr ⟨FUNCT_1.apply f x, FUNCT_1.def2.1 (hfdom.symm ▸ hx),
        (WAYBEL_0.th18 hfxT hfxT).mpr (hTpos.1 _ hfxT)⟩
    have hy_mem := hinv_up x y hx hy hx_mem hxy
    obtain ⟨w, hyw, hwup⟩ := (RELAT_1.def14 f _ y).mp hy_mem
    have hweq : w = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyw).2
    exact (WAYBEL_0.th18 hfxT hfyT).mp (hweq ▸ hwup)
  intro F hF hFne hFfil _
  have hinfF_ex := (YELLOW_0.th17 hSc hSpos.2.2 F).2
  have hinfFS : YELLOW_0.inf F S.toRelStr ∈ S.carrier := (YELLOW_0.def10 hinfF_ex).1
  have hfinfF_T : FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr) ∈ T.carrier :=
    (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 (hfdom.symm ▸ hinfFS)))).2
  have hinf_cl : YELLOW_0.inf F S.toRelStr ∈ PRE_TOPC.Cl S.toTopStruct F := by
    refine th10 hStop hSlo hSlat hSc hSlo hF hFne hFfil fun A _ hA hinfA => ?_
    obtain ⟨a, ha, rfl⟩ := mem_lowerSubbasis_iff.mp hA
    intro hmiss
    have ha_lb : LATTICE3.isLEThan S.toRelStr a F := by
      intro x hxS hxF
      have hxnot : x ∉ S.carrier \ WAYBEL_0.uparrowPt S.toRelStr a := fun hxa =>
        not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 F _ x).mpr ⟨hxF, hxa⟩)
      have hxup : x ∈ WAYBEL_0.uparrowPt S.toRelStr a :=
        Classical.byContradiction fun hno => hxnot ((XBOOLE_0.def5 _ _ x).mpr ⟨hxS, hno⟩)
      exact (WAYBEL_0.th18 ha hxS).mp hxup
    have ha_le_inf : ORDERS_2.le S.toRelStr a (YELLOW_0.inf F S.toRelStr) :=
      (YELLOW_0.def10 hinfF_ex).2.2.1 a ha ha_lb
    exact ((XBOOLE_0.def5 _ _ _).mp hinfA).2 ((WAYBEL_0.th18 ha hinfFS).mpr ha_le_inf)
  have hfF_ex := (YELLOW_0.th17 hTc hTpos.2.2 (RELAT_1.image f F)).2
  have hinf_fF_T : YELLOW_0.inf (RELAT_1.image f F) T.toRelStr ∈ T.carrier := (YELLOW_0.def10 hfF_ex).1
  have hle1 : ORDERS_2.le T.toRelStr (FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr))
      (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr) := by
    refine (YELLOW_0.def10 hfF_ex).2.2.1 _ hfinfF_T fun y _ hyImg => ?_
    obtain ⟨x, hxy, hxF⟩ := (RELAT_1.def13 f F y).mp hyImg
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
    rw [hyeq]
    exact hf_mono _ x hinfFS (hF x hxF) ((YELLOW_0.def10 hinfF_ex).2.1 x (hF x hxF) hxF)
  have hF_sub_inv : F ⊆ RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr)) := by
    intro x hxF
    have hxS := hF x hxF
    have hp := FUNCT_1.def2.1 (hfdom.symm ▸ hxS)
    have hfxT : FUNCT_1.apply f x ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
    have hfxImg : FUNCT_1.apply f x ∈ RELAT_1.image f F := (RELAT_1.def13 f F _).mpr ⟨x, hp, hxF⟩
    exact (RELAT_1.def14 f _ x).mpr ⟨FUNCT_1.apply f x, hp,
      (WAYBEL_0.th18 hinf_fF_T hfxT).mpr ((YELLOW_0.def10 hfF_ex).2.1 _ hfxT hfxImg)⟩
  have hinv_sub : RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr)) ⊆ S.carrier := by
    intro z hz
    obtain ⟨w, hzw, _⟩ := (RELAT_1.def14 f _ z).mp hz
    exact hfdom ▸ (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
  have hinv_cl : PRE_TOPC.isClosed S.toTopStruct
      (RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr))) :=
    hcont _ (WAYBEL_0.uparrow_sub T.toRelStr _) (th4 hTlo hinf_fF_T).2
  have hCl_sub : PRE_TOPC.Cl S.toTopStruct F ⊆
      RELAT_1.invimage f (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr)) := by
    have h1 := PRE_TOPC.th19 (T := S.toTopStruct) hF_sub_inv
    rw [(PRE_TOPC.th22 hinv_sub).1 hinv_cl] at h1
    exact h1
  obtain ⟨w, hinfw, hwup⟩ := (RELAT_1.def14 f _ _).mp (hCl_sub _ hinf_cl)
  have hweq : w = FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr) := ((FUNCT_1.th1 hf.1.1.2).mp hinfw).2
  have hle2 : ORDERS_2.le T.toRelStr (YELLOW_0.inf (RELAT_1.image f F) T.toRelStr)
      (FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr)) :=
    (WAYBEL_0.th18 hinf_fF_T hfinfF_T).mp (hweq ▸ hwup)
  exact ⟨hfF_ex, hTpos.2.2 _ _ hinf_fF_T hfinfF_T hle2 hle1⟩

/-- Mizar `WAYBEL19:12` (1.2. LEMMA (iii), p. 143) — a continuous map between lower complete
`TopLattice`s preserving all finite infs is `infs-preserving`. -/
theorem th12 {S T : WAYBEL_9.TopRelStr.{u}}
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlo : isLower S) (hTlo : isLower T)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f)
    (hfin : ∀ X, FINSET_1.isFinite X → X ⊆ S.carrier → WAYBEL_0.preservesInfOf S.toRelStr T.toRelStr f X) :
    WAYBEL_0.isInfsPreserving S.toRelStr T.toRelStr f :=
  WAYBEL_0.th71 (T := T.toRelStr) hTne ⟨hSlat.1, hSlat.2.2⟩ hTlat.2.2 hf hfin
    (th11 hStop hTtop hSne hTne hSlo hTlo hSlat hTlat hSc hTc hf hcont)

/-- Mizar `WAYBEL19:13` (Remark before 1.3., p. 143) — in a lower reflexive transitive
non-empty `TopRelStr`, `Cl {x} = uparrow x`. -/
theorem th13 {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hr : ORDERS_2.isReflexive T.toRelStr) (ht : ORDERS_2.isTransitive T.toRelStr)
    (hlo : isLower T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x) = WAYBEL_0.uparrowPt T.toRelStr x := by
  have hsub : TARSKI.singleton x ⊆ WAYBEL_0.uparrowPt T.toRelStr x := fun z hz => by
    rw [(TARSKI.def1 x z).mp hz]
    exact (WAYBEL_0.th18 hx hx).mpr (hr x hx)
  have hCl_sub : PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x) ⊆ WAYBEL_0.uparrowPt T.toRelStr x := by
    have h1 := PRE_TOPC.th19 (T := T.toTopStruct) hsub
    have h2 : PRE_TOPC.Cl T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr x) = WAYBEL_0.uparrowPt T.toRelStr x :=
      (PRE_TOPC.th22 (WAYBEL_0.uparrow_sub T.toRelStr (TARSKI.singleton x))).1 (th4 hlo hx).2
    rwa [h2] at h1
  apply TARSKI.th1; intro z
  refine ⟨fun hz => hCl_sub z hz, fun hz => ?_⟩
  have hzT : z ∈ T.carrier := WAYBEL_0.uparrow_sub T.toRelStr _ z hz
  have hCl_cl : PRE_TOPC.isClosed T.toTopStruct (PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x)) :=
    (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T.toTopStruct _)).2 hTop PRE_TOPC.Cl_idempotent
  have hCl_up : WAYBEL_0.isUpper T.toRelStr (PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x)) :=
    th6 ht hlo (PRE_TOPC.Cl_isSubset T.toTopStruct _) hCl_cl
  have hx_cl : x ∈ PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x) :=
    PRE_TOPC.th18 (fun y hy => ((TARSKI.def1 x y).mp hy) ▸ hx) x ((TARSKI.def1 x x).mpr rfl)
  exact hCl_up x z hx hzT hx_cl ((WAYBEL_0.th18 hx hzT).mp hz)

/-- Mizar `WAYBEL19` mode `TopPoset`: a `TopSpace`-like reflexive transitive antisymmetric `TopRelStr`. -/
def isTopPoset (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  PRE_TOPC.isTopSpace T.toTopStruct ∧ ORDERS_2.isPoset T.toRelStr

/-- Mizar `WAYBEL19` cluster registration (Remark before 1.3., p. 143):
`cluster lower -> T_0 for non empty TopPoset`. -/
theorem lower_TopPoset_isT0 {T : WAYBEL_9.TopRelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : isTopPoset T) (hlo : isLower T) : PRE_TOPC.isT0 T.toTopStruct := by
  intro x y hx hy hiff
  have hnotemp : ¬ XBOOLE_0.isEmpty T.carrier := fun h => by
    obtain ⟨t, ht⟩ := exists_mem_of_ne_empty hTne; exact h ⟨t, ht⟩
  have hxT : x ∈ T.carrier := hx.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
  have hyT : y ∈ T.carrier := hy.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
  have hxy : ORDERS_2.le T.toRelStr x y := Classical.byContradiction fun hnot => by
    have hVop := (th4 hlo hxT).1
    have hVsub : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x ⊆ T.carrier :=
      fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hyV : y ∈ T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x :=
      (XBOOLE_0.def5 _ _ y).mpr ⟨hyT, fun hup => hnot ((WAYBEL_0.th18 hxT hyT).mp hup)⟩
    have hxV := (hiff _ hVsub hVop).mpr hyV
    exact ((XBOOLE_0.def5 _ _ x).mp hxV).2 ((WAYBEL_0.th18 hxT hxT).mpr (hTP.2.1 x hxT))
  have hyx : ORDERS_2.le T.toRelStr y x := Classical.byContradiction fun hnot => by
    have hVop := (th4 hlo hyT).1
    have hVsub : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr y ⊆ T.carrier :=
      fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hxV : x ∈ T.carrier \ WAYBEL_0.uparrowPt T.toRelStr y :=
      (XBOOLE_0.def5 _ _ x).mpr ⟨hxT, fun hup => hnot ((WAYBEL_0.th18 hyT hxT).mp hup)⟩
    have hyV := (hiff _ hVsub hVop).mp hxV
    exact ((XBOOLE_0.def5 _ _ y).mp hyV).2 ((WAYBEL_0.th18 hyT hyT).mpr (hTP.2.1 y hyT))
  exact hTP.2.2.2 x y hxT hyT hxy hyx

/-- Mizar `WAYBEL19` cluster registration: `cluster -> lower-bounded for TopAugmentation of R`. -/
theorem topAugmentation_isLowerBounded {R : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded R) (hAug : YELLOW_9.isTopAugmentation R T) :
    YELLOW_0.isLowerBounded T.toRelStr :=
  hAug.symm ▸ hlb

/-- Mizar `WAYBEL19:14` — `(uparrow [s, t])\` = [: (uparrow s)\`, |T| :] ∪ [: |S|, (uparrow t)\` :]`. -/
theorem th14 {S T : ORDERS_2.RelStr.{u}} {s t : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (ht : t ∈ T.carrier) :
    (YELLOW_3.prodRelStr S T).carrier \ WAYBEL_0.uparrowPt (YELLOW_3.prodRelStr S T) (TARSKI.pair s t) =
      ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier ∪
        ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) := by
  have hst : TARSKI.pair s t ∈ (YELLOW_3.prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hs, ht⟩
  apply TARSKI.th1; intro p
  rw [XBOOLE_0.def5, XBOOLE_0.def3]
  constructor
  · rintro ⟨hp, hnotup⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
    have hnotle : ¬ (ORDERS_2.le S s a ∧ ORDERS_2.le T t b) := fun h =>
      hnotup ((WAYBEL_0.th18 hst hp).mpr (YELLOW_3.th11.mp h))
    by_cases hsa : ORDERS_2.le S s a
    · exact Or.inr (ZFMISC_1.th87.mpr ⟨ha, (XBOOLE_0.def5 _ _ b).mpr ⟨hb, fun htb =>
        hnotle ⟨hsa, (WAYBEL_0.th18 ht hb).mp htb⟩⟩⟩)
    · exact Or.inl (ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def5 _ _ a).mpr ⟨ha, fun h =>
        hsa ((WAYBEL_0.th18 hs ha).mp h)⟩, hb⟩)
  · rintro (hL | hR)
    · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hL
      have ⟨haS, hnot⟩ := (XBOOLE_0.def5 _ _ a).mp ha
      have hp : TARSKI.pair a b ∈ (YELLOW_3.prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨haS, hb⟩
      exact ⟨hp, fun hup => hnot ((WAYBEL_0.th18 hs haS).mpr (YELLOW_3.th11.mpr ((WAYBEL_0.th18 hst hp).mp hup)).1)⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hR
      have ⟨hbT, hnot⟩ := (XBOOLE_0.def5 _ _ b).mp hb
      have hp : TARSKI.pair a b ∈ (YELLOW_3.prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨ha, hbT⟩
      exact ⟨hp, fun hup => hnot ((WAYBEL_0.th18 ht hbT).mpr (YELLOW_3.th11.mpr ((WAYBEL_0.th18 hst hp).mp hup)).2)⟩

/-- Mizar `WAYBEL19:15` (1.3. LEMMA, p. 143, variant I) — for lower-bounded non-empty posets
`S, T` and lower correct TopAugmentations `S', T'`, `omega [:S, T:] = (prodTop S' T').topology`. -/
theorem th15 {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (_hSP : ORDERS_2.isPoset S) (_hTP : ORDERS_2.isPoset T)
    (hSlb : YELLOW_0.isLowerBounded S) (hTlb : YELLOW_0.isLowerBounded T)
    {S' T' : WAYBEL_9.TopRelStr.{u}}
    (hS'top : PRE_TOPC.isTopSpace S'.toTopStruct) (hT'top : PRE_TOPC.isTopSpace T'.toTopStruct)
    (hS'aug : YELLOW_9.isTopAugmentation S S') (hT'aug : YELLOW_9.isTopAugmentation T T')
    (hS'lo : isLower S') (hT'lo : isLower T') :
    omega (YELLOW_3.prodRelStr S T) = (BORSUK_1.prodTop S'.toTopStruct T'.toTopStruct).topology := by
  have hS'car : S'.carrier = S.carrier := relStr_carrier_eq hS'aug
  have hT'car : T'.carrier = T.carrier := relStr_carrier_eq hT'aug
  let SxT := BORSUK_1.prodTop S'.toTopStruct T'.toTopStruct
  have hSxT_top : PRE_TOPC.isTopSpace SxT := BORSUK_1.prodTop_isTopSpace hS'top hT'top
  have hSxT_car : SxT.carrier = (YELLOW_3.prodRelStr S T).carrier := by
    change ZFMISC_1.product S'.carrier T'.carrier = ZFMISC_1.product S.carrier T.carrier
    rw [hS'car, hT'car]
  have hBB := YELLOW_9.th41 hS'top hT'top hS'lo hT'lo
  let P1 := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product S'.carrier T'.carrier))
    (fun U => ∃ b, b ∈ lowerSubbasis T'.toRelStr ∧ U = ZFMISC_1.product S'.carrier b)
  let P2 := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product S'.carrier T'.carrier))
    (fun U => ∃ a, a ∈ lowerSubbasis S'.toRelStr ∧ U = ZFMISC_1.product a T'.carrier)
  have hBBpre : CANTOR_1.isPrebasis SxT (P1 ∪ P2) := hBB
  let BX := lowerSubbasis (YELLOW_3.prodRelStr S T)
  have hBXsub : BX ⊆ ZFMISC_1.bool SxT.carrier := hSxT_car.symm ▸ lowerSubbasis_sub_bool _
  have hBX_open : BX ⊆ SxT.topology := by
    intro U hU
    obtain ⟨p, hp, rfl⟩ := mem_lowerSubbasis_iff.mp hU
    obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
    rw [th14 hs ht]
    have h1 : ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier ∈ SxT.topology := by
      have hm : ZFMISC_1.product (S'.carrier \ WAYBEL_0.uparrowPt S'.toRelStr s) T'.carrier ∈ P2 := by
        rw [AXIOMS.sep_iff]
        refine ⟨(ZFMISC_1.def1 _ _).mpr fun q hq => ?_, _,
          mem_lowerSubbasis_iff.mpr ⟨s, hS'car.symm ▸ hs, rfl⟩, rfl⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
        exact ZFMISC_1.th87.mpr ⟨((XBOOLE_0.def5 _ _ a).mp ha).1, hb⟩
      have heq : ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier =
          ZFMISC_1.product (S'.carrier \ WAYBEL_0.uparrowPt S'.toRelStr s) T'.carrier := by
        rw [hS'car, hS'aug, hT'car]
      rw [heq]; exact hBBpre.2.1 _ ((XBOOLE_0.def3 P1 P2 _).mpr (Or.inr hm))
    have h2 : ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) ∈ SxT.topology := by
      have hm : ZFMISC_1.product S'.carrier (T'.carrier \ WAYBEL_0.uparrowPt T'.toRelStr t) ∈ P1 := by
        rw [AXIOMS.sep_iff]
        refine ⟨(ZFMISC_1.def1 _ _).mpr fun q hq => ?_, _,
          mem_lowerSubbasis_iff.mpr ⟨t, hT'car.symm ▸ ht, rfl⟩, rfl⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
        exact ZFMISC_1.th87.mpr ⟨ha, ((XBOOLE_0.def5 _ _ b).mp hb).1⟩
      have heq : ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) =
          ZFMISC_1.product S'.carrier (T'.carrier \ WAYBEL_0.uparrowPt T'.toRelStr t) := by
        rw [hS'car, hT'car, hT'aug]
      rw [heq]; exact hBBpre.2.1 _ ((XBOOLE_0.def3 P1 P2 _).mpr (Or.inl hm))
    have hsub1 : ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier ⊆ SxT.carrier :=
      (ZFMISC_1.def1 _ _).mp (SxT.topology_family _ h1)
    have hsub2 : ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) ⊆ SxT.carrier :=
      (ZFMISC_1.def1 _ _).mp (SxT.topology_family _ h2)
    have hun := hSxT_top.2.1 (TARSKI.upair
      (ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier)
      (ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t)))
      (fun V hV => ((TARSKI.def2 _ _ V).mp hV).elim (· ▸ (ZFMISC_1.def1 _ _).mpr hsub1) (· ▸ (ZFMISC_1.def1 _ _).mpr hsub2))
      (fun V hV => ((TARSKI.def2 _ _ V).mp hV).elim (· ▸ h1) (· ▸ h2))
    rwa [ZFMISC_1.th75] at hun
  obtain ⟨botS, hbotS, hbotSle⟩ := hSlb
  obtain ⟨botT, hbotT, hbotTle⟩ := hTlb
  have hup_botS : S.carrier \ WAYBEL_0.uparrowPt S botS = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5]
    exact ⟨fun ⟨hzS, hnot⟩ => False.elim (hnot ((WAYBEL_0.th18 hbotS hzS).mpr (hbotSle z hzS hzS))),
      fun h => False.elim (not_mem_empty z h)⟩
  have hup_botT : T.carrier \ WAYBEL_0.uparrowPt T botT = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5]
    exact ⟨fun ⟨hzT, hnot⟩ => False.elim (hnot ((WAYBEL_0.th18 hbotT hzT).mpr (hbotTle z hzT hzT))),
      fun h => False.elim (not_mem_empty z h)⟩
  have hBB_sub_BX : P1 ∪ P2 ⊆ BX := by
    intro U hU
    rcases (XBOOLE_0.def3 P1 P2 U).mp hU with hU1 | hU2
    · obtain ⟨_, b, hb, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hU1
      obtain ⟨t, ht, rfl⟩ := mem_lowerSubbasis_iff.mp hb
      have htT : t ∈ T.carrier := hT'car ▸ ht
      refine mem_lowerSubbasis_iff.mpr ⟨TARSKI.pair botS t, ZFMISC_1.th87.mpr ⟨hbotS, htT⟩, ?_⟩
      rw [th14 hbotS htT, hup_botS]
      have h0 : ZFMISC_1.product (∅ : TarskiSet.{u}) T.carrier = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro q
        exact ⟨fun h => False.elim (by obtain ⟨a, _, ha, _, _⟩ := (ZFMISC_1.def2 _ _ q).mp h; exact not_mem_empty a ha),
          fun h => False.elim (not_mem_empty q h)⟩
      have hu0 : (∅ : TarskiSet.{u}) ∪ ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) =
          ZFMISC_1.product S.carrier (T.carrier \ WAYBEL_0.uparrowPt T t) :=
        TARSKI.th1 fun q => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => False.elim (not_mem_empty q h0)) id, Or.inr⟩
      rw [h0, hu0, hS'car, hT'aug]
    · obtain ⟨_, a, ha, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hU2
      obtain ⟨s, hs, rfl⟩ := mem_lowerSubbasis_iff.mp ha
      have hsS : s ∈ S.carrier := hS'car ▸ hs
      refine mem_lowerSubbasis_iff.mpr ⟨TARSKI.pair s botT, ZFMISC_1.th87.mpr ⟨hsS, hbotT⟩, ?_⟩
      rw [th14 hsS hbotT, hup_botT]
      have h0 : ZFMISC_1.product S.carrier (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro q
        exact ⟨fun h => False.elim (by obtain ⟨_, b, _, hb, _⟩ := (ZFMISC_1.def2 _ _ q).mp h; exact not_mem_empty b hb),
          fun h => False.elim (not_mem_empty q h)⟩
      have hu0 : ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier ∪ (∅ : TarskiSet.{u}) =
          ZFMISC_1.product (S.carrier \ WAYBEL_0.uparrowPt S s) T.carrier :=
        TARSKI.th1 fun q => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (fun h0 => False.elim (not_mem_empty q h0)), Or.inl⟩
      rw [h0, hu0, hS'aug, hT'car]
  have hBasBB := (YELLOW_9.th23 hSxT_top hBBpre.1).mp hBBpre
  have hEqBB : SxT.topology = CANTOR_1.UniCl SxT.carrier (CANTOR_1.FinMeetCl SxT.carrier (P1 ∪ P2)) :=
    (YELLOW_9.th22 hSxT_top hBasBB.1).mpr hBasBB
  have hFM_sub : ∀ A, CANTOR_1.FinMeetCl SxT.carrier A ⊆ ZFMISC_1.bool SxT.carrier :=
    fun _ _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hFM_mono : CANTOR_1.FinMeetCl SxT.carrier (P1 ∪ P2) ⊆ CANTOR_1.FinMeetCl SxT.carrier BX :=
    CANTOR_1.th14 hBB_sub_BX
  have hUni_sub1 : SxT.topology ⊆ CANTOR_1.UniCl SxT.carrier (CANTOR_1.FinMeetCl SxT.carrier BX) := by
    rw [hEqBB]
    exact CANTOR_1.th9 (hFM_sub _) (hFM_sub _) hFM_mono
  have hFM_open : CANTOR_1.FinMeetCl SxT.carrier BX ⊆ SxT.topology := by
    have h1 := CANTOR_1.th14 (X := SxT.carrier) hBX_open
    rwa [← CANTOR_1.th5 hSxT_top] at h1
  have hUni_sub2 : CANTOR_1.UniCl SxT.carrier (CANTOR_1.FinMeetCl SxT.carrier BX) ⊆ SxT.topology := by
    have h1 := CANTOR_1.th9 (hFM_sub _) SxT.topology_family hFM_open
    rwa [← CANTOR_1.th6 hSxT_top] at h1
  have hEq : CANTOR_1.UniCl SxT.carrier (CANTOR_1.FinMeetCl SxT.carrier BX) = SxT.topology :=
    TARSKI.th1 fun U => ⟨fun h => hUni_sub2 U h, fun h => hUni_sub1 U h⟩
  unfold omega
  rw [← hSxT_car]
  exact hEq

/-- Mizar `WAYBEL19:16` (1.3. LEMMA, p. 143, variant II) — for lower lower-bounded non-empty
`TopPoset`s `S, T`, `omega [:S, T:] = (prodTop S T).topology`. -/
theorem th16 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTP : isTopPoset S) (hTTP : isTopPoset T)
    (hSlb : YELLOW_0.isLowerBounded S.toRelStr) (hTlb : YELLOW_0.isLowerBounded T.toRelStr)
    (hSlo : isLower S) (hTlo : isLower T) :
    omega (YELLOW_3.prodRelStr S.toRelStr T.toRelStr) =
      (BORSUK_1.prodTop S.toTopStruct T.toTopStruct).topology :=
  th15 hSne hTne hSTP.2 hTTP.2 hSlb hTlb hSTP.1 hTTP.1 rfl rfl hSlo hTlo

/-- Mizar `WAYBEL19:17` (1.4. LEMMA, p. 144) — for lower complete `TopLattice`s `T` and `T2`
(a TopAugmentation of `[:T, T:]`), `inf_op T : T2 → T` is continuous. -/
theorem th17 {T T2 : WAYBEL_9.TopRelStr.{u}}
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct) (hT2top : PRE_TOPC.isTopSpace T2.toTopStruct)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTlo : isLower T) (hT2lo : isLower T2)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hT2aug : YELLOW_9.isTopAugmentation (YELLOW_3.prodRelStr T.toRelStr T.toRelStr) T2) :
    PRE_TOPC.isContinuous T2.toTopStruct T.toTopStruct (WAYBEL_2.inf_op T.toRelStr) := by
  have hT2car : T2.carrier = (YELLOW_3.prodRelStr T.toRelStr T.toRelStr).carrier :=
    relStr_carrier_eq hT2aug
  have hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [hT2car]
    intro h0
    obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hTne
    exact not_mem_empty (TARSKI.pair x x) (h0 ▸ ZFMISC_1.th87.mpr ⟨hx, hx⟩)
  have hPpos : ORDERS_2.isPoset (YELLOW_3.prodRelStr T.toRelStr T.toRelStr) := by
    refine ⟨fun p hp => ?_, fun p q r hp hq hr hpq hqr => ?_, fun p q hp hq hpq hqp => ?_⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hp
      exact YELLOW_3.th11.mp ⟨hTlat.2.2.1 a ha, hTlat.2.2.1 b hb⟩
    · obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hp
      obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier q).mp hq
      obtain ⟨a3, b3, ha3, hb3, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier r).mp hr
      have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hpq
      have ⟨h3, h4⟩ := YELLOW_3.th11.mpr hqr
      exact YELLOW_3.th11.mp ⟨hTlat.2.2.2.1 a1 a2 a3 ha1 ha2 ha3 h1 h3,
        hTlat.2.2.2.1 b1 b2 b3 hb1 hb2 hb3 h2 h4⟩
    · obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hp
      obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier q).mp hq
      have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hpq
      have ⟨h3, h4⟩ := YELLOW_3.th11.mpr hqp
      rw [hTlat.2.2.2.2 a1 a2 ha1 ha2 h1 h3, hTlat.2.2.2.2 b1 b2 hb1 hb2 h2 h4]
  have hPc : LATTICE3.isCompletePoset (YELLOW_3.prodRelStr T.toRelStr T.toRelStr) := by
    intro X
    let X1 := AXIOMS.sep T.carrier (fun a => ∃ b, b ∈ T.carrier ∧ TARSKI.pair a b ∈ X)
    let X2 := AXIOMS.sep T.carrier (fun b => ∃ a, a ∈ T.carrier ∧ TARSKI.pair a b ∈ X)
    obtain ⟨s1, hs1T, hs1ub, hs1lub⟩ := hTc X1
    obtain ⟨s2, hs2T, hs2ub, hs2lub⟩ := hTc X2
    refine ⟨TARSKI.pair s1 s2, ZFMISC_1.th87.mpr ⟨hs1T, hs2T⟩, ?_, ?_⟩
    · intro p hpP hpX
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hpP
      exact YELLOW_3.th11.mp ⟨hs1ub a ha ((AXIOMS.sep_iff _ _ _).mpr ⟨ha, b, hb, hpX⟩),
        hs2ub b hb ((AXIOMS.sep_iff _ _ _).mpr ⟨hb, a, ha, hpX⟩)⟩
    · intro q hqP hqub
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier q).mp hqP
      refine YELLOW_3.th11.mp ⟨hs1lub c hc fun a ha haX1 => ?_, hs2lub d hd fun b hb hbX2 => ?_⟩
      · obtain ⟨_, b, hb, habX⟩ := (AXIOMS.sep_iff _ _ _).mp haX1
        exact (YELLOW_3.th11.mpr (hqub _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) habX)).1
      · obtain ⟨_, a, ha, habX⟩ := (AXIOMS.sep_iff _ _ _).mp hbX2
        exact (YELLOW_3.th11.mpr (hqub _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩) habX)).2
  have hT2lat : WAYBEL_0.isLATTICE T2.toRelStr := by
    rw [hT2aug]
    exact ⟨YELLOW_3.prodRelStr_withInfima hTlat.1 hTlat.1,
      YELLOW_3.prodRelStr_withSuprema hTlat.2.1 hTlat.2.1, hPpos⟩
  have hT2c : LATTICE3.isCompletePoset T2.toRelStr := hT2aug.symm ▸ hPc
  have hf : FUNCT_2.isFunctionOf (WAYBEL_2.inf_op T.toRelStr) T2.carrier T.carrier := by
    rw [hT2car]; exact WAYBEL_2.inf_op_isFunctionOf hTlat.1
  refine th9 hT2top hTtop hT2ne hTne hT2lo hTlo hT2lat hTlat hT2c hTc hf ?_
  intro X hX _
  have hX' : X ⊆ (YELLOW_3.prodRelStr T.toRelStr T.toRelStr).carrier := hT2car ▸ hX
  have hinfX_ex := (YELLOW_0.th17 hT2c hT2lat.2.2.2.2 X).2
  have hinfIm_ex := (YELLOW_0.th17 hTc hTlat.2.2.2.2 (RELAT_1.image (WAYBEL_2.inf_op T.toRelStr) X)).2
  refine ⟨hinfIm_ex, ?_⟩
  have hinfX_T2 : YELLOW_0.inf X T2.toRelStr ∈ (YELLOW_3.prodRelStr T.toRelStr T.toRelStr).carrier :=
    hT2car ▸ (YELLOW_0.def10 hinfX_ex).1
  obtain ⟨a, b, ha, hb, hab_eq⟩ := (ZFMISC_1.def2 T.carrier T.carrier _).mp hinfX_T2
  have hmeetT : LATTICE3.posetMeet T.toRelStr a b ∈ T.carrier := (LATTICE3.posetMeet_spec hTlat.1 ha hb).1
  rw [hab_eq, WAYBEL_2.inf_op_apply hTlat.1 ha hb]
  refine ((YELLOW_0.def10 hinfIm_ex).2.2.2 _ hmeetT ?_ ?_).symm
  · intro z _ hzImg
    obtain ⟨p, hpz, hpX⟩ := (RELAT_1.def13 _ X z).mp hzImg
    have hpP := hX' p hpX
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hpP
    have hzeq : z = LATTICE3.posetMeet T.toRelStr x y :=
      (((FUNCT_1.th1 (WAYBEL_2.inf_op_isFunctionOf hTlat.1).1.1.2).mp hpz).2).trans
        (WAYBEL_2.inf_op_apply hTlat.1 hx hy)
    have hleP : ORDERS_2.le (YELLOW_3.prodRelStr T.toRelStr T.toRelStr) (TARSKI.pair a b) (TARSKI.pair x y) := by
      rw [← hab_eq, ← hT2aug]
      exact (YELLOW_0.def10 hinfX_ex).2.1 _ (hX _ hpX) hpX
    have ⟨hax, hby⟩ := YELLOW_3.th11.mpr hleP
    rw [hzeq]
    have hmx := hTlat.2.2.2.1 _ a x hmeetT ha hx (LATTICE3.posetMeet_spec hTlat.1 ha hb).2.1 hax
    have hmy := hTlat.2.2.2.1 _ b y hmeetT hb hy (LATTICE3.posetMeet_spec hTlat.1 ha hb).2.2.1 hby
    exact (LATTICE3.posetMeet_spec hTlat.1 hx hy).2.2.2 _ hmeetT hmx hmy
  · intro c hc hclb
    have hcc_lb : LATTICE3.isLEThan T2.toRelStr (TARSKI.pair c c) X := by
      intro p hpT2 hpX
      have hpP : p ∈ (YELLOW_3.prodRelStr T.toRelStr T.toRelStr).carrier := hT2car ▸ hpT2
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hpP
      have hdom : TARSKI.pair x y ∈ RELAT_1.dom (WAYBEL_2.inf_op T.toRelStr) :=
        ((WAYBEL_2.inf_op_isFunctionOf hTlat.1).2.1 hTne).symm ▸ hpP
      have hpair := FUNCT_1.def2.1 hdom
      have himg : LATTICE3.posetMeet T.toRelStr x y ∈ RELAT_1.image (WAYBEL_2.inf_op T.toRelStr) X := by
        rw [← WAYBEL_2.inf_op_apply hTlat.1 hx hy]
        exact (RELAT_1.def13 _ X _).mpr ⟨TARSKI.pair x y, hpair, hpX⟩
      have hcle := hclb _ (LATTICE3.posetMeet_spec hTlat.1 hx hy).1 himg
      have hcx := hTlat.2.2.2.1 c _ x hc (LATTICE3.posetMeet_spec hTlat.1 hx hy).1 hx hcle (LATTICE3.posetMeet_spec hTlat.1 hx hy).2.1
      have hcy := hTlat.2.2.2.1 c _ y hc (LATTICE3.posetMeet_spec hTlat.1 hx hy).1 hy hcle (LATTICE3.posetMeet_spec hTlat.1 hx hy).2.2.1
      rw [hT2aug]; exact YELLOW_3.th11.mp ⟨hcx, hcy⟩
    have hcc_le : ORDERS_2.le (YELLOW_3.prodRelStr T.toRelStr T.toRelStr) (TARSKI.pair c c) (TARSKI.pair a b) := by
      rw [← hab_eq, ← hT2aug]
      exact (YELLOW_0.def10 hinfX_ex).2.2.1 _ (hT2car.symm ▸ ZFMISC_1.th87.mpr ⟨hc, hc⟩) hcc_lb
    have ⟨hca, hcb⟩ := YELLOW_3.th11.mpr hcc_le
    exact (LATTICE3.posetMeet_spec hTlat.1 ha hb).2.2.2 c hc hca hcb

/-! ## Refinements (`TopInd`, `Th18`–`Th28`) -/

/-- Mizar `WAYBEL19:sch 1` (`TopInd`) — structural induction on open sets via a prebasis. -/
theorem sch_TopInd {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    {P : TarskiSet.{u} → Prop}
    (h1 : ∃ K, CANTOR_1.isPrebasis T.toTopStruct K ∧ ∀ A, A ⊆ T.carrier → A ∈ K → P A)
    (h2 : ∀ F, F ⊆ ZFMISC_1.bool T.carrier → (∀ A, A ⊆ T.carrier → A ∈ F → P A) → P (TARSKI.union F))
    (h3 : ∀ A1 A2, A1 ⊆ T.carrier → A2 ⊆ T.carrier → P A1 → P A2 → P (A1 ∩ A2))
    (h4 : P T.carrier) :
    ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T.toTopStruct A → P A := by
  obtain ⟨K, hK, hKP⟩ := h1
  have hBas := (YELLOW_9.th23 hTop hK.1).mp hK
  intro A _ hAop
  obtain ⟨F, hFsub, hFFM, hAF⟩ := (CANTOR_1.def1 hBas.1).mp (hBas.2.2 A hAop)
  rw [hAF]
  refine h2 F hFsub fun B _ hBF => ?_
  obtain ⟨Y, _, hYK, hYfin, hBY⟩ := CANTOR_1.def3.mp (hFFM B hBF)
  rw [hBY]
  have hQ : ∀ Z, FINSET_1.isFinite Z → Z ⊆ K → P (SETFAM_1.Intersect T.carrier Z) := by
    intro Z hZfin
    refine FINSET_1.sch_Finite (P := fun Z => Z ⊆ K → P (SETFAM_1.Intersect T.carrier Z)) hZfin ?_ ?_
    · intro _; rw [SETFAM_1.def9_empty]; exact h4
    · intro X Z0 _ _ ih hsub
      have hXK : X ∈ K := hsub X ((XBOOLE_0.def3 Z0 (TARSKI.singleton X) X).mpr (Or.inr ((TARSKI.def1 X X).mpr rfl)))
      have hZ0K : Z0 ⊆ K := fun S hS => hsub S ((XBOOLE_0.def3 Z0 (TARSKI.singleton X) S).mpr (Or.inl hS))
      have hXT : X ⊆ T.carrier := (ZFMISC_1.def1 T.carrier X).mp (hK.1 X hXK)
      have hIZ0T : SETFAM_1.Intersect T.carrier Z0 ⊆ T.carrier := by
        by_cases h0 : Z0 = (∅ : TarskiSet.{u})
        · rw [h0, SETFAM_1.def9_empty]
        · rw [SETFAM_1.def9 h0]
          intro z hz
          obtain ⟨W, hW⟩ := exists_mem_of_ne_empty h0
          exact (ZFMISC_1.def1 T.carrier W).mp (hK.1 W (hZ0K W hW)) z ((SETFAM_1.def1 h0).mp hz W hW)
      have hEq : SETFAM_1.Intersect T.carrier (Z0 ∪ TARSKI.singleton X) =
          SETFAM_1.Intersect T.carrier Z0 ∩ X := by
        have hne' : Z0 ∪ TARSKI.singleton X ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          not_mem_empty X (h0 ▸ (XBOOLE_0.def3 Z0 _ X).mpr (Or.inr ((TARSKI.def1 X X).mpr rfl)))
        apply TARSKI.th1; intro z
        rw [XBOOLE_0.def4, SETFAM_1.def9 hne', SETFAM_1.def1 hne']
        by_cases h0 : Z0 = (∅ : TarskiSet.{u})
        · rw [h0, SETFAM_1.def9_empty]
          constructor
          · intro hall
            have hzX := hall X ((XBOOLE_0.def3 _ _ X).mpr (Or.inr ((TARSKI.def1 X X).mpr rfl)))
            exact ⟨hXT z hzX, hzX⟩
          · rintro ⟨_, hzX⟩ S hS
            rcases (XBOOLE_0.def3 _ _ S).mp hS with hS0 | hSX
            · exact False.elim (not_mem_empty S hS0)
            · exact ((TARSKI.def1 X S).mp hSX) ▸ hzX
        · rw [SETFAM_1.def9 h0, SETFAM_1.def1 h0]
          constructor
          · intro hall
            exact ⟨fun S hS => hall S ((XBOOLE_0.def3 _ _ S).mpr (Or.inl hS)),
              hall X ((XBOOLE_0.def3 _ _ X).mpr (Or.inr ((TARSKI.def1 X X).mpr rfl)))⟩
          · rintro ⟨hall, hzX⟩ S hS
            rcases (XBOOLE_0.def3 _ _ S).mp hS with hS0 | hSX
            · exact hall S hS0
            · exact ((TARSKI.def1 X S).mp hSX) ▸ hzX
      rw [hEq]
      exact h3 _ X hIZ0T hXT (ih hZ0K) (hKP X hXT hXK)
  exact hQ Y hYfin hYK

/-- Mizar `WAYBEL19:18` — equal underlying `RelStr` preserves `isSatisfyingAxiomOfApproximation`. -/
theorem th18 {L1 L2 : ORDERS_2.RelStr.{u}} (hEq : L1 = L2)
    (h1 : WAYBEL_3.isSatisfyingAxiomOfApproximation L1) :
    WAYBEL_3.isSatisfyingAxiomOfApproximation L2 :=
  hEq ▸ h1

/-- Mizar `WAYBEL19` cluster registration: `cluster -> continuous for TopAugmentation of T`. -/
theorem topAugmentation_isContinuous {T : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hc : WAYBEL_3.isContinuous T) (hAug : YELLOW_9.isTopAugmentation T S) :
    WAYBEL_3.isContinuous S.toRelStr :=
  hAug.symm ▸ hc

/-- Mizar `WAYBEL19:19` — every open set of `T` or `S` is open in any `Refinement` `R` of `T, S`. -/
theorem th19 {T S R : PRE_TOPC.TopStruct.{u}} (hRef : YELLOW_9.isRefinement T S R)
    {W : TarskiSet.{u}} (hW : W ∈ T.topology ∨ W ∈ S.topology) :
    PRE_TOPC.isOpen R W :=
  hRef.2.2.2.1 W ((XBOOLE_0.def3 T.topology S.topology W).mpr hW)

/-- Mizar `WAYBEL19:20` — an open subset of `T` is open in any `Refinement` `R` of `T, S`. -/
theorem th20 {T S R : PRE_TOPC.TopStruct.{u}} (hRef : YELLOW_9.isRefinement T S R)
    {V : TarskiSet.{u}} (hV : PRE_TOPC.isOpen T V) :
    PRE_TOPC.isOpen R V :=
  th19 hRef (Or.inl hV)

/-- Mizar `WAYBEL19:21` — if `T.carrier = S.carrier`, a closed subset of `T` is closed in any
`Refinement` `R` of `T, S`. -/
theorem th21 {T S R : PRE_TOPC.TopStruct.{u}} (hcar : T.carrier = S.carrier)
    (hRef : YELLOW_9.isRefinement T S R) {V : TarskiSet.{u}} (hV : PRE_TOPC.isClosed T V) :
    PRE_TOPC.isClosed R V := by
  have hRcar : R.carrier = T.carrier := by
    rw [hRef.2.1, ← hcar]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
  show PRE_TOPC.isOpen R (R.carrier \ V)
  rw [hRcar]
  exact th20 hRef hV

/-- Mizar `WAYBEL19:22` — enlarging a basis or prebasis inside `T.topology` preserves being
a basis or prebasis. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} {K O : TarskiSet.{u}}
    (hKO : K ⊆ O) (hOT : O ⊆ T.topology) :
    (CANTOR_1.isBasis T K → CANTOR_1.isBasis T O) ∧
      (CANTOR_1.isPrebasis T K → CANTOR_1.isPrebasis T O) := by
  have hOsub : O ⊆ ZFMISC_1.bool T.carrier := fun U hU => T.topology_family U (hOT U hU)
  constructor
  · intro hK
    refine ⟨hOsub, hOT, fun U hU => CANTOR_1.th9 hK.1 hOsub hKO U (hK.2.2 U hU)⟩
  · intro hK
    obtain ⟨B, hB, hBFM⟩ := hK.2.2
    exact ⟨hOsub, hOT, B, hB, fun U hU => CANTOR_1.th14 hKO U (hBFM U hU)⟩

/-- Mizar `WAYBEL19:23` (`YELLOW_9:58` revised) — if `T1.carrier = T2.carrier`, then
`B1 ∪ B2` is a prebasis of any `Refinement` `T` of `T1, T2`. -/
theorem th23 {T1 T2 T : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hcar : T1.carrier = T2.carrier) (hRef : YELLOW_9.isRefinement T1 T2 T)
    {B1 B2 : TarskiSet.{u}} (hB1 : CANTOR_1.isPrebasis T1 B1) (hB2 : CANTOR_1.isPrebasis T2 B2) :
    CANTOR_1.isPrebasis T (B1 ∪ B2) := by
  have h58 := YELLOW_9.th58 h1 h2 hRef hB1 hB2
  have hRcar : T.carrier = T1.carrier := by
    rw [hRef.2.1, ← hcar]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
  have hPsub : B1 ∪ B2 ⊆ ZFMISC_1.bool T.carrier := fun U hU =>
    h58.1 U ((XBOOLE_0.def3 _ _ U).mpr (Or.inl hU))
  have hPopen : TOPS_2.isOpenFamily T (B1 ∪ B2) := fun U hU =>
    h58.2.1 U ((XBOOLE_0.def3 _ _ U).mpr (Or.inl hU))
  have hFMsub : CANTOR_1.FinMeetCl T.carrier (B1 ∪ B2 ∪ TARSKI.upair T1.carrier T2.carrier) ⊆
      CANTOR_1.FinMeetCl T.carrier (B1 ∪ B2) := by
    intro W hW
    obtain ⟨Y, _, hYsub, hYfin, rfl⟩ := CANTOR_1.def3.mp hW
    let Y' := Y \ TARSKI.singleton T.carrier
    have hY'fin : FINSET_1.isFinite Y' :=
      FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1) hYfin
    have hY'sub : Y' ⊆ B1 ∪ B2 := by
      intro U hU
      have ⟨hUY, hUne⟩ := (XBOOLE_0.def5 _ _ U).mp hU
      rcases (XBOOLE_0.def3 _ _ U).mp (hYsub U hUY) with hU12 | hUpair
      · exact hU12
      · exfalso
        rcases (TARSKI.def2 T1.carrier T2.carrier U).mp hUpair with rfl | rfl
        · exact hUne ((TARSKI.def1 _ _).mpr hRcar.symm)
        · exact hUne ((TARSKI.def1 _ _).mpr (hRcar.trans hcar).symm)
    refine CANTOR_1.def3.mpr ⟨Y', fun U hU => hPsub U (hY'sub U hU), hY'sub, hY'fin, ?_⟩
    apply TARSKI.th1; intro z
    by_cases hY'0 : Y' = (∅ : TarskiSet.{u})
    · rw [hY'0, SETFAM_1.def9_empty]
      by_cases hY0 : Y = (∅ : TarskiSet.{u})
      · rw [hY0, SETFAM_1.def9_empty]
      · rw [SETFAM_1.def9 hY0, SETFAM_1.def1 hY0]
        constructor
        · intro hall
          obtain ⟨U0, hU0⟩ := exists_mem_of_ne_empty hY0
          exact (ZFMISC_1.def1 T.carrier U0).mp (h58.1 U0 (hYsub U0 hU0)) z (hall U0 hU0)
        · intro hzT U hUY
          have hUeq : U = T.carrier := Classical.byContradiction fun hne =>
            not_mem_empty U (hY'0 ▸ (XBOOLE_0.def5 _ _ U).mpr ⟨hUY, fun hs => hne ((TARSKI.def1 _ _).mp hs)⟩)
          exact hUeq.symm ▸ hzT
    · have hYne : Y ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        obtain ⟨U, hU⟩ := exists_mem_of_ne_empty hY'0
        exact not_mem_empty U (h0 ▸ ((XBOOLE_0.def5 _ _ U).mp hU).1)
      rw [SETFAM_1.def9 hY'0, SETFAM_1.def1 hY'0, SETFAM_1.def9 hYne, SETFAM_1.def1 hYne]
      constructor
      · intro hall U hUY'
        exact hall U ((XBOOLE_0.def5 _ _ U).mp hUY').1
      · intro hall U hUY
        by_cases hUT : U = T.carrier
        · rw [hUT]
          obtain ⟨U0, hU0⟩ := exists_mem_of_ne_empty hY'0
          exact (ZFMISC_1.def1 T.carrier U0).mp (hPsub U0 (hY'sub U0 hU0)) z (hall U0 hU0)
        · exact hall U ((XBOOLE_0.def5 _ _ U).mpr ⟨hUY, fun hs => hUT ((TARSKI.def1 _ _).mp hs)⟩)
  obtain ⟨B, hB, hBFM⟩ := h58.2.2
  exact ⟨hPsub, hPopen, B, hB, fun U hU => hFMsub U (hBFM U hU)⟩

/-- Helper: preimage of an open set under a continuous map is open. -/
private theorem continuous_invimage_open {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) {f A : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hc : PRE_TOPC.isContinuous X Y f) (hA : PRE_TOPC.isOpen Y A) :
    PRE_TOPC.isOpen X (RELAT_1.invimage f A) := by
  have hfdom : RELAT_1.dom f = X.carrier := hf.2.1 hYne
  have hAsub : A ⊆ Y.carrier := (ZFMISC_1.def1 _ _).mp (Y.topology_family A hA)
  have hYA_cl : PRE_TOPC.isClosed Y (Y.carrier \ A) := by
    show PRE_TOPC.isOpen Y (Y.carrier \ (Y.carrier \ A))
    have heq : Y.carrier \ (Y.carrier \ A) = A := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def5]
      exact ⟨fun ⟨hzY, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzY, hza⟩,
        fun hza => ⟨hAsub z hza, fun h => h.2 hza⟩⟩
    rwa [heq]
  have hcl := hc (Y.carrier \ A) (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1) hYA_cl
  have heq : X.carrier \ RELAT_1.invimage f (Y.carrier \ A) = RELAT_1.invimage f A := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨hzX, hnot⟩
      have hp := FUNCT_1.def2.1 (hfdom.symm ▸ hzX)
      have hfzY : FUNCT_1.apply f z ∈ Y.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
      exact ⟨FUNCT_1.apply f z, hp, Classical.byContradiction fun hna =>
        hnot ⟨FUNCT_1.apply f z, hp, (XBOOLE_0.def5 _ _ _).mpr ⟨hfzY, hna⟩⟩⟩
    · rintro ⟨w, hzw, hwA⟩
      have hzX : z ∈ X.carrier := hfdom ▸ (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
      refine ⟨hzX, fun ⟨w', hzw', hw'⟩ => ?_⟩
      have hww' : w = w' := ((FUNCT_1.th1 hf.1.1.2).mp hzw).2.trans ((FUNCT_1.th1 hf.1.1.2).mp hzw').2.symm
      exact ((XBOOLE_0.def5 _ _ w').mp hw').2 (hww' ▸ hwA)
  rwa [← heq]

/-- Mizar `WAYBEL19:24` — if `f : T1 → T2` and `g : S1 → S2` are continuous and agree with
`h : R1 → R2` between refinements, then `h` is continuous. -/
theorem th24 {T1 S1 T2 S2 R1 R2 : PRE_TOPC.TopStruct.{u}}
    (hR1 : YELLOW_9.isRefinement T1 S1 R1) (hR2 : YELLOW_9.isRefinement T2 S2 R2)
    (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hR2ne : R2.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f T1.carrier T2.carrier)
    (hf2 : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hfR : FUNCT_2.isFunctionOf f R1.carrier R2.carrier)
    (hc1 : PRE_TOPC.isContinuous T1 T2 f) (hc2 : PRE_TOPC.isContinuous S1 S2 f) :
    PRE_TOPC.isContinuous R1 R2 f := by
  refine (YELLOW_9.th35 hR1.1 hR2.1 hR2ne hR2.2.2 hfR).mpr fun A hA => ?_
  rcases (XBOOLE_0.def3 T2.topology S2.topology A).mp hA with hAT2 | hAS2
  · exact th19 hR1 (Or.inl (continuous_invimage_open hT2ne hf1 hc1 hAT2))
  · exact th19 hR1 (Or.inr (continuous_invimage_open hS2ne hf2 hc2 hAS2))

/-- Mizar `WAYBEL19:25` — prebasis criterion for net convergence: if `N` is eventually in
every prebasis element containing `p`, then `p ∈ Lim N`. -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (hTop : PRE_TOPC.isTopSpace T)
    {K : TarskiSet.{u}} (hK : CANTOR_1.isPrebasis T K)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier)
    (hev : ∀ A, A ⊆ T.carrier → p ∈ A → A ∈ K → WAYBEL_0.isEventuallyIn N A) :
    p ∈ YELLOW_6.Lim N := by
  refine YELLOW_6.def15.mpr ⟨hp, fun V hV => ?_⟩
  have hIntOpen : PRE_TOPC.isOpen T (TOPS_1.Int T V) := TOPS_1.Int_isOpen hTop V
  have hIntSub : TOPS_1.Int T V ⊆ V := TOPS_1.th16 hV.1
  have hBas := (YELLOW_9.th23 hTop hK.1).mp hK
  obtain ⟨F, _, hFFM, hIntEq⟩ := (CANTOR_1.def1 hBas.1).mp (hBas.2.2 _ hIntOpen)
  have hpU : p ∈ TARSKI.union F := hIntEq ▸ hV.2
  obtain ⟨W, hpW, hWF⟩ := (TARSKI.def4 F p).mp hpU
  have hWV : W ⊆ V := fun z hz => hIntSub z (hIntEq.symm ▸ (TARSKI.def4 F z).mpr ⟨W, hz, hWF⟩)
  obtain ⟨Y, _, hYK, hYfin, hWY⟩ := CANTOR_1.def3.mp (hFFM W hWF)
  -- By finite induction on Y, N is eventually in Intersect T.carrier Y = W
  have hYev : ∀ Z, FINSET_1.isFinite Z → Z ⊆ Y → WAYBEL_0.isEventuallyIn N (SETFAM_1.Intersect T.carrier Z) := by
    intro Z hZfin
    refine FINSET_1.sch_Finite (P := fun Z => Z ⊆ Y → WAYBEL_0.isEventuallyIn N (SETFAM_1.Intersect T.carrier Z)) hZfin ?_ ?_
    · intro _
      rw [SETFAM_1.def9_empty]
      obtain ⟨i0, hi0⟩ := exists_mem_of_ne_empty hN.2.2
      exact ⟨i0, hi0, fun j hj _ => WAYBEL_0.netApply_mem (fun h => not_mem_empty p (h ▸ hp)) N hj⟩
    · intro A Z0 _ _ ih hsub
      have hAY : A ∈ Y := hsub A ((XBOOLE_0.def3 Z0 (TARSKI.singleton A) A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
      have hZ0Y : Z0 ⊆ Y := fun S hS => hsub S ((XBOOLE_0.def3 Z0 (TARSKI.singleton A) S).mpr (Or.inl hS))
      obtain ⟨i1, hi1, hi1Z0⟩ := ih hZ0Y
      have hAK : A ∈ K := hYK A hAY
      have hAT : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hK.1 A hAK)
      have hpA : p ∈ A := by
        have hYne : Y ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty A (h0 ▸ hAY)
        rw [hWY, SETFAM_1.def9 hYne, SETFAM_1.def1 hYne] at hpW
        exact hpW A hAY
      obtain ⟨i2, hi2, hi2A⟩ := hev A hAT hpA hAK
      obtain ⟨i3, hi3, _, hi13, hi23⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
      have hne' : Z0 ∪ TARSKI.singleton A ≠ (∅ : TarskiSet.{u}) := fun h0 =>
        not_mem_empty A (h0 ▸ (XBOOLE_0.def3 Z0 _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
      refine ⟨i3, hi3, fun j hj hi3j => ?_⟩
      rw [SETFAM_1.def9 hne', SETFAM_1.def1 hne']
      intro S hS
      rcases (XBOOLE_0.def3 Z0 (TARSKI.singleton A) S).mp hS with hSZ0 | hSA
      · have hZ0ne : Z0 ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty S (h0 ▸ hSZ0)
        have hmem := hi1Z0 j hj (hN.1 i1 i3 j hi1 hi3 hj hi13 hi3j)
        rw [SETFAM_1.def9 hZ0ne, SETFAM_1.def1 hZ0ne] at hmem
        exact hmem S hSZ0
      · exact ((TARSKI.def1 A S).mp hSA) ▸ hi2A j hj (hN.1 i2 i3 j hi2 hi3 hj hi23 hi3j)
  obtain ⟨i, hi, hiW⟩ := hYev Y hYfin (TARSKI.subset_refl Y)
  exact ⟨i, hi, fun j hj hij => hWV _ (hWY.symm ▸ hiW j hj hij)⟩

/-- Mizar `WAYBEL19:26` — if a net `N` is eventually in `S`, then `Lim N ⊆ Cl S`. -/
theorem th26 {T : PRE_TOPC.TopStruct.{u}} (hTop : PRE_TOPC.isTopSpace T)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {S : TarskiSet.{u}} (hev : WAYBEL_0.isEventuallyIn N S) :
    YELLOW_6.Lim N ⊆ PRE_TOPC.Cl T S := by
  intro p hpLim
  obtain ⟨hpT, hpNbhd⟩ := YELLOW_6.def15.mp hpLim
  refine (PRE_TOPC.def7 hpT).mpr fun G hGsub hGop hpG => ?_
  have hGnbhd : CONNSP_2.isNeighborhoodOfPoint T p G :=
    ⟨hGsub, ((TOPS_1.th23 hTop hGsub).1 hGop).symm ▸ hpG⟩
  obtain ⟨i1, hi1, hi1S⟩ := hev
  obtain ⟨i2, hi2, hi2G⟩ := hpNbhd G hGnbhd
  obtain ⟨j, hj, _, hi1j, hi2j⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
  intro hmiss
  exact not_mem_empty (WAYBEL_0.netApply N j)
    (hmiss ▸ (XBOOLE_0.def4 S G _).mpr ⟨hi1S j hj hi1j, hi2G j hj hi2j⟩)

/-- Mizar `WAYBEL19:27` — the underlying mapping of `X+id` and `X opp+id` is `id X`. -/
theorem th27 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) :
    (YELLOW_9.plusId hRne hX).mapping = RELAT_1.id X ∧
      (YELLOW_9.oppPlusId hRne hX).mapping = RELAT_1.id X :=
  ⟨rfl, rfl⟩

/-- Mizar `WAYBEL19:28` — in a reflexive antisymmetric `RelStr`, `(uparrow x) ∩ (downarrow x) = {x}`. -/
theorem th28 {R : ORDERS_2.RelStr.{u}} (hr : ORDERS_2.isReflexive R) (ha : ORDERS_2.isAntisymmetric R)
    {x : TarskiSet.{u}} (hx : x ∈ R.carrier) :
    WAYBEL_0.uparrowPt R x ∩ WAYBEL_0.downarrowPt R x = TARSKI.singleton x := by
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.def4, TARSKI.def1]
  constructor
  · rintro ⟨hzup, hzdn⟩
    have hzR : z ∈ R.carrier := WAYBEL_0.uparrow_sub R (TARSKI.singleton x) z hzup
    exact ha z x hzR hx ((WAYBEL_0.th17 hx hzR).mp hzdn) ((WAYBEL_0.th18 hx hzR).mp hzup)
  · intro hzx; rw [hzx]
    exact ⟨(WAYBEL_0.th18 hx hx).mpr (hr x hx), (WAYBEL_0.th17 hx hx).mpr (hr x hx)⟩

/-! ## Lawson Topology (`Def3`, `Def4`, `Lm2`–`Lm4`, `Th29`–`Th43`) -/

/-- Mizar `WAYBEL19:def 3` (1.5. DEFINITION, p. 144, part I) — `T is Lawson` iff
`omega T ∪ sigma T` is a prebasis of `T`. -/
def isLawson (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CANTOR_1.isPrebasis T.toTopStruct (omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr)

/-- Mizar `WAYBEL19:29` — for a complete lattice `R`, lower TopAugmentation `LL`,
Scott TopAugmentation `S`, and correct TopAugmentation `T` of `R`,
`T is Lawson ↔ T is Refinement of S, LL`. -/
theorem th29 {R : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf R.carrier))
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hRlat : WAYBEL_0.isLATTICE R) (hRc : LATTICE3.isCompletePoset R)
    {LL S T : WAYBEL_9.TopRelStr.{u}}
    (hLLtop : PRE_TOPC.isTopSpace LL.toTopStruct) (hLLaug : YELLOW_9.isTopAugmentation R LL) (hLLlo : isLower LL)
    (hSaug : YELLOW_9.isTopAugmentation R S) (hSsc : WAYBEL11.isScott S)
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct) (hTaug : YELLOW_9.isTopAugmentation R T) :
    isLawson T ↔ YELLOW_9.isRefinement S.toTopStruct LL.toTopStruct T.toTopStruct := by
  have hLLeq : LL.topology = omega R := (def2 hLLaug hLLtop hLLlo).symm
  have hSeq : S.topology = WAYBEL11.sigma R := YELLOW_9.th51 hEx hRne hRlat.2.2 hRc hSaug hSsc
  have hScar : S.carrier = R.carrier := relStr_carrier_eq hSaug
  have hLLcar : LL.carrier = R.carrier := relStr_carrier_eq hLLaug
  have hTcar : T.carrier = R.carrier := relStr_carrier_eq hTaug
  have hcarEq : T.carrier = S.carrier ∪ LL.carrier := by
    rw [hTcar, hScar, hLLcar]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨Or.inl, fun h => h.elim id id⟩
  have hunEq : omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr = S.topology ∪ LL.topology := by
    rw [hTaug, hSeq, hLLeq]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3, XBOOLE_0.def3]; exact or_comm
  unfold isLawson YELLOW_9.isRefinement
  rw [hunEq]
  exact ⟨fun h => ⟨hTtop, hcarEq, h⟩, fun h => h.2.2⟩

/-- Mizar `WAYBEL19` cluster registration: `cluster Lawson strict correct for TopAugmentation of R`. -/
theorem exists_Lawson_TopAugmentation {R : ORDERS_2.RelStr.{u}} :
    ∃ T : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation R T ∧ PRE_TOPC.isTopSpace T.toTopStruct ∧ isLawson T := by
  have hOmSub : omega R ⊆ ZFMISC_1.bool R.carrier :=
    fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hSigSub : WAYBEL11.sigma R ⊆ ZFMISC_1.bool R.carrier :=
    (YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R)).topology_family
  have hPsub : omega R ∪ WAYBEL11.sigma R ⊆ ZFMISC_1.bool R.carrier := fun U hU =>
    ((XBOOLE_0.def3 _ _ U).mp hU).elim (hOmSub U) (hSigSub U)
  let hgen := mkTopFromPrebasis R.carrier (omega R ∪ WAYBEL11.sigma R) hPsub
  let T : WAYBEL_9.TopRelStr.{u} :=
    { carrier := R.carrier
      InternalRel := R.InternalRel
      internalRel_rel := R.internalRel_rel
      topology := CANTOR_1.UniCl R.carrier (CANTOR_1.FinMeetCl R.carrier (omega R ∪ WAYBEL11.sigma R))
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  exact ⟨T, rfl, hgen.1, hgen.2⟩

/-- Helper: existence of a Scott correct TopAugmentation for any `RelStr`. -/
private theorem exists_Scott_TopAugmentation (R : ORDERS_2.RelStr.{u}) :
    ∃ S : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation R S ∧ PRE_TOPC.isTopSpace S.toTopStruct ∧ WAYBEL11.isScott S := by
  let tau := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun S => WAYBEL11.isInaccessible R S ∧ WAYBEL_0.isUpper R S)
  let S : WAYBEL_9.TopRelStr.{u} :=
    { carrier := R.carrier
      InternalRel := R.InternalRel
      internalRel_rel := R.internalRel_rel
      topology := tau
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  have hTop : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := R)
  have hSc : WAYBEL11.isScott S := fun A hA => by
    show A ∈ tau ↔ _
    rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 R.carrier A).mpr hA, h⟩⟩
  exact ⟨S, rfl, hTop, hSc⟩

/-- Mizar `WAYBEL19` cluster registration: `cluster Scott complete strict for TopLattice`. -/
theorem exists_Scott_complete_TopLattice :
    ∃ T : WAYBEL_9.TopRelStr.{u},
      T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T.toTopStruct ∧
        WAYBEL_0.isLATTICE T.toRelStr ∧ LATTICE3.isCompletePoset T.toRelStr ∧ WAYBEL11.isScott T := by
  obtain ⟨R, hRne, hRlat, hRc, _⟩ := WAYBEL_3.reg_exists_continuous_complete_LATTICE
  obtain ⟨T, hAug, hTop, hSc⟩ := exists_Scott_TopAugmentation R
  exact ⟨T, (relStr_carrier_eq hAug).symm ▸ hRne, hTop, hAug.symm ▸ hRlat, hAug.symm ▸ hRc, hSc⟩

/-- Mizar `WAYBEL19` cluster registration: `cluster Lawson continuous for complete strict TopLattice`. -/
theorem exists_Lawson_continuous_complete_TopLattice :
    ∃ T : WAYBEL_9.TopRelStr.{u},
      T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T.toTopStruct ∧
        WAYBEL_0.isLATTICE T.toRelStr ∧ LATTICE3.isCompletePoset T.toRelStr ∧
        WAYBEL_3.isContinuous T.toRelStr ∧ isLawson T := by
  obtain ⟨R, hRne, hRlat, hRc, hCont⟩ := WAYBEL_3.reg_exists_continuous_complete_LATTICE
  obtain ⟨T, hAug, hTop, hLaw⟩ := exists_Lawson_TopAugmentation (R := R)
  exact ⟨T, (relStr_carrier_eq hAug).symm ▸ hRne, hTop, hAug.symm ▸ hRlat, hAug.symm ▸ hRc,
    hAug.symm ▸ hCont, hLaw⟩

/-- Helper: existence of a lower correct TopAugmentation for any `RelStr`. -/
private theorem exists_lower_TopAugmentation (R : ORDERS_2.RelStr.{u}) :
    ∃ LL : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation R LL ∧ PRE_TOPC.isTopSpace LL.toTopStruct ∧ isLower LL := by
  let hgen := mkTopFromPrebasis R.carrier (lowerSubbasis R) (lowerSubbasis_sub_bool R)
  let LL : WAYBEL_9.TopRelStr.{u} :=
    { carrier := R.carrier
      InternalRel := R.InternalRel
      internalRel_rel := R.internalRel_rel
      topology := omega R
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  exact ⟨LL, rfl, hgen.1, hgen.2⟩

/-- Mizar `WAYBEL19:30` — for a Lawson complete `TopLattice` `T`,
`sigma T ∪ {(uparrow x)\` | x ∈ T}` is a prebasis of `T`. -/
theorem th30 {T : WAYBEL_9.TopRelStr.{u}}
    (_hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (_hTlat : WAYBEL_0.isLATTICE T.toRelStr) (_hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) :
    CANTOR_1.isPrebasis T.toTopStruct (WAYBEL11.sigma T.toRelStr ∪ lowerSubbasis T.toRelStr) := by
  let K := WAYBEL11.sigma T.toRelStr ∪ lowerSubbasis T.toRelStr
  have hLo_in_om : lowerSubbasis T.toRelStr ⊆ omega T.toRelStr := fun U hU =>
    CANTOR_1.th1 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) U
      (CANTOR_1.th4 (lowerSubbasis_sub_bool T.toRelStr) U hU)
  have hK_in_OS : K ⊆ omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr := fun U hU =>
    ((XBOOLE_0.def3 _ _ U).mp hU).elim
      (fun h => (XBOOLE_0.def3 _ _ U).mpr (Or.inr h))
      (fun h => (XBOOLE_0.def3 _ _ U).mpr (Or.inl (hLo_in_om U h)))
  have hKsub : K ⊆ ZFMISC_1.bool T.carrier := fun U hU => hLaw.1 U (hK_in_OS U hU)
  have hKopen : TOPS_2.isOpenFamily T.toTopStruct K := fun U hU => hLaw.2.1 U (hK_in_OS U hU)
  let hgen := mkTopFromPrebasis T.carrier K hKsub
  let TK : PRE_TOPC.TopStruct.{u} :=
    { carrier := T.carrier
      topology := CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier K)
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  have hTKtop : PRE_TOPC.isTopSpace TK := hgen.1
  have hOS_in_TK : omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr ⊆ TK.topology := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUom | hUsig
    · have hFM : CANTOR_1.FinMeetCl T.carrier (lowerSubbasis T.toRelStr) ⊆ CANTOR_1.FinMeetCl T.carrier K :=
        CANTOR_1.th14 (fun V hV => (XBOOLE_0.def3 _ _ V).mpr (Or.inr hV))
      exact CANTOR_1.th9 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1)
        (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) hFM U hUom
    · exact CANTOR_1.th1 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) U
        (CANTOR_1.th4 hKsub U ((XBOOLE_0.def3 _ _ U).mpr (Or.inl hUsig)))
  have hFM_OS : CANTOR_1.FinMeetCl T.carrier (omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr) ⊆ TK.topology := by
    have h1 := CANTOR_1.th14 (X := T.carrier) hOS_in_TK
    rwa [← CANTOR_1.th5 hTKtop] at h1
  have hUni_OS : CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier (omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr)) ⊆ TK.topology := by
    have h1 := CANTOR_1.th9 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) TK.topology_family hFM_OS
    rwa [← CANTOR_1.th6 hTKtop] at h1
  have hBasOS := (YELLOW_9.th23 hTtop hLaw.1).mp hLaw
  have hTeqOS := (YELLOW_9.th22 hTtop hBasOS.1).mpr hBasOS
  have hFMK_open : TOPS_2.isOpenFamily T.toTopStruct (CANTOR_1.FinMeetCl T.carrier K) := by
    have h1 := CANTOR_1.th14 (X := T.carrier) hKopen
    rwa [← CANTOR_1.th5 hTtop] at h1
  refine ⟨hKsub, hKopen, CANTOR_1.FinMeetCl T.carrier K,
    ⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, hFMK_open, fun U hU => hUni_OS U (hTeqOS ▸ hU)⟩,
    TARSKI.subset_refl _⟩

/-- Helper family for `WAYBEL19:31`: `{W \ uparrow x | W ∈ sigma T, x ∈ T}`. -/
noncomputable def lawsonSubbasis31 (T : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun U => ∃ W x, W ∈ WAYBEL11.sigma T ∧ x ∈ T.carrier ∧ U = W \ WAYBEL_0.uparrowPt T x)

/-- Mizar `WAYBEL19:31` — for a Lawson complete `TopLattice` `T`,
`sigma T ∪ {W \ uparrow x | W ∈ sigma T, x ∈ T}` is a prebasis of `T`. -/
theorem th31 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) :
    CANTOR_1.isPrebasis T.toTopStruct (WAYBEL11.sigma T.toRelStr ∪ lawsonSubbasis31 T.toRelStr) := by
  have h30 := th30 hEx hTne hTtop hTlat hTc hLaw
  have hSigTop : PRE_TOPC.isTopSpace (YELLOW_6.ConvergenceSpace T.toOneSorted (WAYBEL11.ScottConvergence T.toRelStr)) :=
    YELLOW_6.ConvergenceSpace_isTopSpace hTne
  have hT_in_sig : T.carrier ∈ WAYBEL11.sigma T.toRelStr := hSigTop.1
  have hKsub : WAYBEL11.sigma T.toRelStr ∪ lowerSubbasis T.toRelStr ⊆
      WAYBEL11.sigma T.toRelStr ∪ lawsonSubbasis31 T.toRelStr := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUs | hUl
    · exact (XBOOLE_0.def3 _ _ U).mpr (Or.inl hUs)
    · obtain ⟨x, hx, rfl⟩ := mem_lowerSubbasis_iff.mp hUl
      refine (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((AXIOMS.sep_iff _ _ _).mpr ⟨?_, T.carrier, x, hT_in_sig, hx, rfl⟩))
      exact (ZFMISC_1.def1 _ _).mpr fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hOopen : WAYBEL11.sigma T.toRelStr ∪ lawsonSubbasis31 T.toRelStr ⊆ T.topology := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUs | hU31
    · exact h30.2.1 U ((XBOOLE_0.def3 _ _ U).mpr (Or.inl hUs))
    · obtain ⟨_, W, x, hW, hx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hU31
      have hWop : W ∈ T.topology := h30.2.1 W ((XBOOLE_0.def3 _ _ W).mpr (Or.inl hW))
      have hWsub : W ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family W hWop)
      have hXop : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x ∈ T.topology :=
        h30.2.1 _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_lowerSubbasis_iff.mpr ⟨x, hx, rfl⟩)))
      have hXsub : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x ⊆ T.carrier :=
        fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have heq : W \ WAYBEL_0.uparrowPt T.toRelStr x = W ∩ (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def5]
        exact ⟨fun ⟨hzW, hn⟩ => ⟨hzW, hWsub z hzW, hn⟩, fun ⟨hzW, _, hn⟩ => ⟨hzW, hn⟩⟩
      rw [heq]; exact hTtop.2.2 W _ hWsub hXsub hWop hXop
  exact (th22 hKsub hOopen).2 h30

/-- Helper family for `WAYBEL19:32`: `{W \ uparrow F | W ∈ sigma T, F finite}`. -/
noncomputable def lawsonBasis (T : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun U => ∃ W F, W ∈ WAYBEL11.sigma T ∧ F ⊆ T.carrier ∧ FINSET_1.isFinite F ∧
      U = W \ WAYBEL_0.uparrow T F)

/-- Mizar `WAYBEL19:32` — for a Lawson complete `TopLattice` `T`,
`{W \ uparrow F | W ∈ sigma T, F finite}` is a Basis of `T`. -/
theorem th32 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) :
    CANTOR_1.isBasis T.toTopStruct (lawsonBasis T.toRelStr) := by
  have h30 := th30 hEx hTne hTtop hTlat hTc hLaw
  have hBas30 := (YELLOW_9.th23 hTtop h30.1).mp h30
  have hSigTop : PRE_TOPC.isTopSpace (YELLOW_6.ConvergenceSpace T.toOneSorted (WAYBEL11.ScottConvergence T.toRelStr)) :=
    YELLOW_6.ConvergenceSpace_isTopSpace hTne
  have hFM_sub : CANTOR_1.FinMeetCl T.carrier (WAYBEL11.sigma T.toRelStr ∪ lowerSubbasis T.toRelStr) ⊆
      lawsonBasis T.toRelStr := by
    intro U hU
    obtain ⟨Y, _, hYsub, hYfin, rfl⟩ := CANTOR_1.def3.mp hU
    have hInd : ∀ Z, FINSET_1.isFinite Z → Z ⊆ Y → SETFAM_1.Intersect T.carrier Z ∈ lawsonBasis T.toRelStr := by
      intro Z hZfin
      refine FINSET_1.sch_Finite (P := fun Z => Z ⊆ Y → SETFAM_1.Intersect T.carrier Z ∈ lawsonBasis T.toRelStr) hZfin ?_ ?_
      · intro _
        rw [SETFAM_1.def9_empty]
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (TARSKI.subset_refl _),
          T.carrier, ∅, hSigTop.1, fun _ h => False.elim (not_mem_empty _ h), FINSET_1.empty_isFinite, ?_⟩
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]
        exact ⟨fun hz => ⟨hz, fun hup => by obtain ⟨y, _, _, hy0⟩ := (WAYBEL_0.def16 hz).mp hup; exact not_mem_empty y hy0⟩,
          fun h => h.1⟩
      · intro A Z0 _ _ ih hsub
        have hAY : A ∈ Y := hsub A ((XBOOLE_0.def3 Z0 (TARSKI.singleton A) A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
        have hZ0Y : Z0 ⊆ Y := fun S hS => hsub S ((XBOOLE_0.def3 Z0 (TARSKI.singleton A) S).mpr (Or.inl hS))
        obtain ⟨_, W, F, hW, hFT, hFfin, hIZ0⟩ := (AXIOMS.sep_iff _ _ _).mp (ih hZ0Y)
        have hAT : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (h30.1 A (hYsub A hAY))
        have hEqInt : SETFAM_1.Intersect T.carrier (Z0 ∪ TARSKI.singleton A) =
            (W \ WAYBEL_0.uparrow T.toRelStr F) ∩ A := by
          have hne' : Z0 ∪ TARSKI.singleton A ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty A (h0 ▸ (XBOOLE_0.def3 Z0 _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
          apply TARSKI.th1; intro z
          rw [XBOOLE_0.def4, ← hIZ0, SETFAM_1.def9 hne', SETFAM_1.def1 hne']
          by_cases h0 : Z0 = (∅ : TarskiSet.{u})
          · rw [h0, SETFAM_1.def9_empty]
            exact ⟨fun hall => let hzA := hall A ((XBOOLE_0.def3 _ _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl))); ⟨hAT z hzA, hzA⟩,
              fun ⟨_, hzA⟩ S hS => ((XBOOLE_0.def3 _ _ S).mp hS).elim
                (fun hS0 => False.elim (not_mem_empty S hS0)) (fun hSA => ((TARSKI.def1 A S).mp hSA) ▸ hzA)⟩
          · rw [SETFAM_1.def9 h0, SETFAM_1.def1 h0]
            exact ⟨fun hall => ⟨fun S hS => hall S ((XBOOLE_0.def3 _ _ S).mpr (Or.inl hS)),
                hall A ((XBOOLE_0.def3 _ _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))⟩,
              fun ⟨hall, hzA⟩ S hS => ((XBOOLE_0.def3 _ _ S).mp hS).elim
                (hall S) (fun hSA => ((TARSKI.def1 A S).mp hSA) ▸ hzA)⟩
        rw [hEqInt]
        have hWT : W ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (h30.1 W ((XBOOLE_0.def3 _ _ W).mpr (Or.inl hW)))
        rcases (XBOOLE_0.def3 _ _ A).mp (hYsub A hAY) with hAs | hAl
        · have hWA : W ∩ A ∈ WAYBEL11.sigma T.toRelStr := hSigTop.2.2 W A hWT hAT hW hAs
          refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun z hz => hAT z ((XBOOLE_0.def4 _ _ z).mp hz).2,
            W ∩ A, F, hWA, hFT, hFfin, ?_⟩
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def4]
          exact ⟨fun ⟨⟨hzW, hn⟩, hzA⟩ => ⟨⟨hzW, hzA⟩, hn⟩, fun ⟨⟨hzW, hzA⟩, hn⟩ => ⟨⟨hzW, hn⟩, hzA⟩⟩
        · obtain ⟨x, hx, rfl⟩ := mem_lowerSubbasis_iff.mp hAl
          let F' := F ∪ TARSKI.singleton x
          have hF'T : F' ⊆ T.carrier := fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim (hFT z) (fun hs => ((TARSKI.def1 x z).mp hs) ▸ hx)
          have hF'fin : FINSET_1.isFinite F' := FINSET_1.union_isFinite hFfin (FINSET_1.singleton_isFinite x)
          refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun z hz => hWT z ((XBOOLE_0.def5 _ _ z).mp ((XBOOLE_0.def4 _ _ z).mp hz).1).1,
            W, F', hW, hF'T, hF'fin, ?_⟩
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def5]
          constructor
          · rintro ⟨⟨hzW, hnF⟩, ⟨hzT, hnx⟩⟩
            refine ⟨hzW, fun hup => ?_⟩
            obtain ⟨y, hyT, hyz, hyF'⟩ := (WAYBEL_0.def16 hzT).mp hup
            rcases (XBOOLE_0.def3 F _ y).mp hyF' with hyF | hyx
            · exact hnF ((WAYBEL_0.def16 hzT).mpr ⟨y, hyT, hyz, hyF⟩)
            · exact hnx ((WAYBEL_0.th18 hx hzT).mpr (((TARSKI.def1 x y).mp hyx) ▸ hyz))
          · rintro ⟨hzW, hnF'⟩
            have hzT := hWT z hzW
            refine ⟨⟨hzW, fun hup => hnF' ?_⟩, ⟨hzT, fun hup => hnF' ?_⟩⟩
            · obtain ⟨y, hyT, hyz, hyF⟩ := (WAYBEL_0.def16 hzT).mp hup
              exact (WAYBEL_0.def16 hzT).mpr ⟨y, hyT, hyz, (XBOOLE_0.def3 F _ y).mpr (Or.inl hyF)⟩
            · exact (WAYBEL_0.def16 hzT).mpr ⟨x, hx, (WAYBEL_0.th18 hx hzT).mp hup,
                (XBOOLE_0.def3 F _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl))⟩
    exact hInd Y hYfin (TARSKI.subset_refl Y)
  have hLB_open : lawsonBasis T.toRelStr ⊆ T.topology := by
    intro U hU
    obtain ⟨_, W, F, hW, hFT, hFfin, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hU
    have hWop : W ∈ T.topology := h30.2.1 W ((XBOOLE_0.def3 _ _ W).mpr (Or.inl hW))
    have hWsub : W ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family W hWop)
    have hFop : T.carrier \ WAYBEL_0.uparrow T.toRelStr F ∈ T.topology := by
      have hm : T.carrier \ WAYBEL_0.uparrow T.toRelStr F ∈ lowerBasis T.toRelStr :=
        mem_lowerBasis_iff.mpr ⟨F, hFT, hFfin, rfl⟩
      rw [← FinMeetCl_lowerSubbasis_eq] at hm
      have hm2 : T.carrier \ WAYBEL_0.uparrow T.toRelStr F ∈
          CANTOR_1.FinMeetCl T.carrier (WAYBEL11.sigma T.toRelStr ∪ lowerSubbasis T.toRelStr) :=
        CANTOR_1.th14 (fun V hV => (XBOOLE_0.def3 _ _ V).mpr (Or.inr hV)) _ hm
      exact hBas30.2.1 _ hm2
    have hFsub : T.carrier \ WAYBEL_0.uparrow T.toRelStr F ⊆ T.carrier :=
      fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have heq : W \ WAYBEL_0.uparrow T.toRelStr F = W ∩ (T.carrier \ WAYBEL_0.uparrow T.toRelStr F) := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def5]
      exact ⟨fun ⟨hzW, hn⟩ => ⟨hzW, hWsub z hzW, hn⟩, fun ⟨hzW, _, hn⟩ => ⟨hzW, hn⟩⟩
    rw [heq]; exact hTtop.2.2 W _ hWsub hFsub hWop hFop
  exact (th22 hFM_sub hLB_open).1 hBas30

/-- Mizar `WAYBEL19:def 4` (1.5. DEFINITION, p. 144, part II) — `lambda T`, the Lawson topology on `T`. -/
noncomputable def lambda (T : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier (omega T ∪ WAYBEL11.sigma T))

theorem def4 {T : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hAug : YELLOW_9.isTopAugmentation T S) (hTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hLaw : isLawson S) :
    lambda T = S.topology := by
  have hBas := (YELLOW_9.th23 hTop hLaw.1).mp hLaw
  have hEq := (YELLOW_9.th22 hTop hBas.1).mpr hBas
  unfold lambda
  rw [← hAug]
  exact hEq.symm

/-- Mizar `WAYBEL19:33` — `lambda R = UniCl FinMeetCl (sigma R ∪ omega R)`. -/
theorem th33 (R : ORDERS_2.RelStr.{u}) :
    lambda R = CANTOR_1.UniCl R.carrier (CANTOR_1.FinMeetCl R.carrier (WAYBEL11.sigma R ∪ omega R)) := by
  have hcomm : omega R ∪ WAYBEL11.sigma R = WAYBEL11.sigma R ∪ omega R :=
    TARSKI.th1 fun z => by rw [XBOOLE_0.def3, XBOOLE_0.def3]; exact or_comm
  unfold lambda; rw [hcomm]

/-- Mizar `WAYBEL19:34` — for a Refinement `M` of a Scott TopAugmentation `S` and a lower
TopAugmentation `T` of a complete lattice `R`, `lambda R = M.topology`. -/
theorem th34 {R : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf R.carrier))
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hRlat : WAYBEL_0.isLATTICE R) (hRc : LATTICE3.isCompletePoset R)
    {T S : WAYBEL_9.TopRelStr.{u}}
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct) (hTaug : YELLOW_9.isTopAugmentation R T) (hTlo : isLower T)
    (hSaug : YELLOW_9.isTopAugmentation R S) (hSsc : WAYBEL11.isScott S)
    {M : PRE_TOPC.TopStruct.{u}} (hM : YELLOW_9.isRefinement S.toTopStruct T.toTopStruct M) :
    lambda R = M.topology := by
  have hTcar : T.carrier = R.carrier := relStr_carrier_eq hTaug
  have hScar : S.carrier = R.carrier := relStr_carrier_eq hSaug
  have hMcar : M.carrier = R.carrier := by
    rw [hM.2.1, hScar, hTcar]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
  have hTeq : T.topology = omega R := (def2 hTaug hTtop hTlo).symm
  have hSeq : S.topology = WAYBEL11.sigma R := YELLOW_9.th51 hEx hRne hRlat.2.2 hRc hSaug hSsc
  have hBas := (YELLOW_9.th23 hM.1 hM.2.2.1).mp hM.2.2
  have hMeq := (YELLOW_9.th22 hM.1 hBas.1).mpr hBas
  rw [th33 R, hMeq, hMcar, hSeq, hTeq]

/-- Mizar `WAYBEL19:Lm2` — arbitrary union of `property(S)` subsets has `property(S)`. -/
theorem lm2 {T : ORDERS_2.RelStr.{u}} {F : TarskiSet.{u}}
    (hF : ∀ A, A ⊆ T.carrier → A ∈ F → WAYBEL11.hasPropertyS T A)
    (hFsub : F ⊆ ZFMISC_1.bool T.carrier) :
    WAYBEL11.hasPropertyS T (TARSKI.union F) := by
  intro D hDsub hDne hDdir hsupU
  obtain ⟨A, hsupA, hAF⟩ := (TARSKI.def4 F _).mp hsupU
  obtain ⟨y, hyD, hyAll⟩ := hF A ((ZFMISC_1.def1 T.carrier A).mp (hFsub A hAF)) hAF D hDsub hDne hDdir hsupA
  exact ⟨y, hyD, fun x hxD hyx => (TARSKI.def4 F x).mpr ⟨A, hyAll x hxD hyx, hAF⟩⟩

/-- Mizar `WAYBEL19:Lm3` — binary intersection of `property(S)` subsets has `property(S)`. -/
theorem lm3 {T : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive T)
    {A1 A2 : TarskiSet.{u}}
    (h1 : WAYBEL11.hasPropertyS T A1) (h2 : WAYBEL11.hasPropertyS T A2) :
    WAYBEL11.hasPropertyS T (A1 ∩ A2) := by
  intro D hDsub hDne hDdir hsup
  have ⟨hs1, hs2⟩ := (XBOOLE_0.def4 A1 A2 _).mp hsup
  obtain ⟨y1, hy1D, hy1All⟩ := h1 D hDsub hDne hDdir hs1
  obtain ⟨y2, hy2D, hy2All⟩ := h2 D hDsub hDne hDdir hs2
  obtain ⟨y, hyT, hyD, hy1y, hy2y⟩ := hDdir y1 y2 (hDsub y1 hy1D) (hDsub y2 hy2D) hy1D hy2D
  refine ⟨y, hyD, fun x hxD hyx => (XBOOLE_0.def4 A1 A2 x).mpr ⟨?_, ?_⟩⟩
  · exact hy1All x hxD (ht y1 y x (hDsub y1 hy1D) hyT (hDsub x hxD) hy1y hyx)
  · exact hy2All x hxD (ht y2 y x (hDsub y2 hy2D) hyT (hDsub x hxD) hy2y hyx)

/-- Mizar `WAYBEL19:Lm4` — `[#]T` has `property(S)`. -/
theorem lm4 {T : ORDERS_2.RelStr.{u}} : WAYBEL11.hasPropertyS T T.carrier := by
  intro D hDsub hDne _ _
  obtain ⟨y, hyD⟩ := exists_mem_of_ne_empty hDne
  exact ⟨y, hyD, fun x hxD _ => hDsub x hxD⟩

/-- Mizar `WAYBEL19:35` — every open subset of a lower up-complete `TopLattice` has `property(S)`. -/
theorem th35 {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hup : WAYBEL_0.isUpComplete T.toRelStr)
    (hlo : isLower T) {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hAop : PRE_TOPC.isOpen T.toTopStruct A) :
    WAYBEL11.hasPropertyS T.toRelStr A := by
  refine sch_TopInd hTop (P := fun S => WAYBEL11.hasPropertyS T.toRelStr S)
    ⟨lowerSubbasis T.toRelStr, hlo, fun U _ hU => ?_⟩
    (fun F hFsub hF => lm2 hF hFsub)
    (fun A1 A2 _ _ h1 h2 => lm3 hTlat.2.2.2.1 h1 h2)
    lm4 A hA hAop
  obtain ⟨x, hx, rfl⟩ := mem_lowerSubbasis_iff.mp hU
  intro D hDsub hDne hDdir hsupU
  have hsupEx : YELLOW_0.exSupOf D T.toRelStr := by
    obtain ⟨s, hs, hsub, hslub⟩ := hup D hDsub hDne hDdir
    exact ⟨s, hs, hsub, hslub, fun u hu huub hulub =>
      hTlat.2.2.2.2 u s hu hs (hulub s hs hsub) (hslub u hu huub)⟩
  have hsupT : YELLOW_0.sup D T.toRelStr ∈ T.carrier := (YELLOW_0.def9 hsupEx).1
  have hnotle : ¬ ORDERS_2.le T.toRelStr x (YELLOW_0.sup D T.toRelStr) := fun hle =>
    ((XBOOLE_0.def5 _ _ _).mp hsupU).2 ((WAYBEL_0.th18 hx hsupT).mpr hle)
  obtain ⟨y, hyD⟩ := exists_mem_of_ne_empty hDne
  refine ⟨y, hyD, fun d hdD _ => (XBOOLE_0.def5 _ _ d).mpr ⟨hDsub d hdD, fun hupD => hnotle ?_⟩⟩
  exact hTlat.2.2.2.1 x d _ hx (hDsub d hdD) hsupT ((WAYBEL_0.th18 hx (hDsub d hdD)).mp hupD)
    ((YELLOW_0.def9 hsupEx).2.1 d (hDsub d hdD) hdD)

/-- Mizar `WAYBEL19:36` (Remark after 1.5., p. 144) — every open subset of a Lawson complete
`TopLattice` has `property(S)`. -/
theorem th36 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hAop : PRE_TOPC.isOpen T.toTopStruct A) :
    WAYBEL11.hasPropertyS T.toRelStr A := by
  have hup : WAYBEL_0.isUpComplete T.toRelStr := fun D _ _ _ => hTc D
  obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
  obtain ⟨LL, hLLaug, hLLtop, hLLlo⟩ := exists_lower_TopAugmentation T.toRelStr
  have hSeq : S.topology = WAYBEL11.sigma T.toRelStr := YELLOW_9.th51 hEx hTne hTlat.2.2 hTc hSaug hSsc
  have hLLeq : LL.topology = omega T.toRelStr := (def2 hLLaug hLLtop hLLlo).symm
  refine sch_TopInd hTop (P := fun U => WAYBEL11.hasPropertyS T.toRelStr U)
    ⟨omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr, hLaw, fun U hUT hU => ?_⟩
    (fun F hFsub hF => lm2 hF hFsub)
    (fun A1 A2 _ _ h1 h2 => lm3 hTlat.2.2.2.1 h1 h2)
    lm4 A hA hAop
  rcases (XBOOLE_0.def3 _ _ U).mp hU with hUom | hUsig
  · have hUop : PRE_TOPC.isOpen LL.toTopStruct U := by show U ∈ LL.topology; rw [hLLeq]; exact hUom
    exact hLLaug ▸ th35 hLLtop (hLLaug.symm ▸ hTlat) (hLLaug.symm ▸ hup) hLLlo ((relStr_carrier_eq hLLaug).symm ▸ hUT) hUop
  · have hUop : PRE_TOPC.isOpen S.toTopStruct U := by show U ∈ S.topology; rw [hSeq]; exact hUsig
    exact hSaug ▸ ((WAYBEL11.th15 hSsc ((relStr_carrier_eq hSaug).symm ▸ hUT)).mp hUop).2

/-- Mizar `WAYBEL19:37` — every Scott-open set is Lawson-open. -/
theorem th37 {S T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hSc : LATTICE3.isCompletePoset S.toRelStr)
    (hSsc : WAYBEL11.isScott S)
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct) (hTaug : YELLOW_9.isTopAugmentation S.toRelStr T)
    (hTlaw : isLawson T) {A : TarskiSet.{u}} (hAop : PRE_TOPC.isOpen S.toTopStruct A) :
    PRE_TOPC.isOpen T.toTopStruct A := by
  obtain ⟨LL, hLLaug, hLLtop, hLLlo⟩ := exists_lower_TopAugmentation S.toRelStr
  have hRef : YELLOW_9.isRefinement S.toTopStruct LL.toTopStruct T.toTopStruct :=
    (th29 hEx hSne hSlat hSc hLLtop hLLaug hLLlo rfl hSsc hTtop hTaug).mp hTlaw
  exact th20 hRef hAop

/-- Mizar `WAYBEL19:38` — in a Lawson complete `TopLattice` `T`, `uparrow x`, `downarrow x`,
and `{x}` are closed. -/
theorem th38 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr x) ∧
      PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr x) ∧
      PRE_TOPC.isClosed T.toTopStruct (TARSKI.singleton x) := by
  obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
  obtain ⟨LL, hLLaug, hLLtop, hLLlo⟩ := exists_lower_TopAugmentation T.toRelStr
  have hRef : YELLOW_9.isRefinement S.toTopStruct LL.toTopStruct T.toTopStruct :=
    (th29 hEx hTne hTlat hTc hLLtop hLLaug hLLlo hSaug hSsc hTtop rfl).mp hLaw
  have hcar : S.carrier = LL.carrier := (relStr_carrier_eq hSaug).trans (relStr_carrier_eq hLLaug).symm
  have hup_cl : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr x) := by
    have h1 : PRE_TOPC.isClosed LL.toTopStruct (WAYBEL_0.uparrowPt LL.toRelStr x) :=
      (th4 hLLlo ((relStr_carrier_eq hLLaug).symm ▸ hx)).2
    rw [hLLaug] at h1
    exact th21 hcar.symm (YELLOW_9.th55 hRef) h1
  have hdn_cl : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr x) := by
    have hupS : WAYBEL_0.isUpComplete S.toRelStr := fun D _ _ _ => hSaug.symm ▸ hTc D
    have h1 : PRE_TOPC.isClosed S.toTopStruct (WAYBEL_0.downarrowPt S.toRelStr x) :=
      WAYBEL11.th12 (hSaug.symm ▸ hTlat.2.2) hupS hSsc ((relStr_carrier_eq hSaug).symm ▸ hx)
    rw [hSaug] at h1
    exact th21 hcar hRef h1
  have hsing_cl : PRE_TOPC.isClosed T.toTopStruct (TARSKI.singleton x) := by
    rw [← th28 hTlat.2.2.1 hTlat.2.2.2.2 hx]
    show PRE_TOPC.isOpen T.toTopStruct (T.carrier \ (WAYBEL_0.uparrowPt T.toRelStr x ∩ WAYBEL_0.downarrowPt T.toRelStr x))
    have heq : T.carrier \ (WAYBEL_0.uparrowPt T.toRelStr x ∩ WAYBEL_0.downarrowPt T.toRelStr x) =
        (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) ∪ (T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x) := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def4]
      exact ⟨fun ⟨hzT, hn⟩ => Classical.byCases (fun h1 => Or.inr ⟨hzT, fun h2 => hn ⟨h1, h2⟩⟩) (fun h1 => Or.inl ⟨hzT, h1⟩),
        fun h => h.elim (fun ⟨hzT, h1⟩ => ⟨hzT, fun ⟨ha, _⟩ => h1 ha⟩) (fun ⟨hzT, h2⟩ => ⟨hzT, fun ⟨_, hb⟩ => h2 hb⟩)⟩
    rw [heq]
    have hsub1 : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hsub2 : T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hun := hTtop.2.1 (TARSKI.upair (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) (T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x))
      (fun V hV => ((TARSKI.def2 _ _ V).mp hV).elim (· ▸ (ZFMISC_1.def1 _ _).mpr hsub1) (· ▸ (ZFMISC_1.def1 _ _).mpr hsub2))
      (fun V hV => ((TARSKI.def2 _ _ V).mp hV).elim (· ▸ hup_cl) (· ▸ hdn_cl))
    rwa [ZFMISC_1.th75] at hun
  exact ⟨hup_cl, hdn_cl, hsing_cl⟩

/-- Mizar `WAYBEL19:39` — in a Lawson complete `TopLattice` `T`, `(uparrow x)\``,
`(downarrow x)\``, and `{x}\`` are open. -/
theorem th39 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.uparrowPt T.toRelStr x) ∧
      PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x) ∧
      PRE_TOPC.isOpen T.toTopStruct (T.carrier \ TARSKI.singleton x) :=
  th38 hEx hTne hTtop hTlat hTc hLaw hx

/-- Mizar `WAYBEL19:40` — in a Lawson complete continuous `TopLattice` `T`,
`wayabove x` is open and `(wayabove x)\`` is closed. -/
theorem th40 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hLaw : isLawson T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct (WAYBEL_3.wayabove T.toRelStr x) ∧
      PRE_TOPC.isClosed T.toTopStruct (T.carrier \ WAYBEL_3.wayabove T.toRelStr x) := by
  obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
  have hwaS : PRE_TOPC.isOpen S.toTopStruct (WAYBEL_3.wayabove S.toRelStr x) :=
    WAYBEL11.th36 (hSaug.symm ▸ hTlat) (hSaug.symm ▸ hTc) (hSaug.symm ▸ hCont) hSsc ((relStr_carrier_eq hSaug).symm ▸ hx)
  rw [hSaug] at hwaS
  have hwaT : PRE_TOPC.isOpen T.toTopStruct (WAYBEL_3.wayabove T.toRelStr x) :=
    th37 ((relStr_carrier_eq hSaug).symm ▸ hEx) ((relStr_carrier_eq hSaug).symm ▸ hTne)
      (hSaug.symm ▸ hTlat) (hSaug.symm ▸ hTc) hSsc hTtop hSaug.symm hLaw hwaS
  refine ⟨hwaT, ?_⟩
  show PRE_TOPC.isOpen T.toTopStruct (T.carrier \ (T.carrier \ WAYBEL_3.wayabove T.toRelStr x))
  have heq : T.carrier \ (T.carrier \ WAYBEL_3.wayabove T.toRelStr x) = WAYBEL_3.wayabove T.toRelStr x := by
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨hzT, hn⟩ => Classical.byContradiction fun hna => hn ⟨hzT, hna⟩,
      fun hza => ⟨WAYBEL_3.wayabove_sub T.toRelStr x z hza, fun h => h.2 hza⟩⟩
  rwa [heq]

/-- Mizar `WAYBEL19:41` (1.6. PROPOSITION (i), p. 144) — an upper Lawson-open subset is Scott-open. -/
theorem th41 {S T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hSc : LATTICE3.isCompletePoset S.toRelStr)
    (hSsc : WAYBEL11.isScott S)
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct) (hTaug : YELLOW_9.isTopAugmentation S.toRelStr T)
    (hTlaw : isLawson T) {A : TarskiSet.{u}} (hAT : A ⊆ T.carrier)
    (hAup : WAYBEL_0.isUpper T.toRelStr A) (hAop : PRE_TOPC.isOpen T.toTopStruct A) :
    PRE_TOPC.isOpen S.toTopStruct A := by
  have hTcar : T.carrier = S.carrier := relStr_carrier_eq hTaug
  have hPropS : WAYBEL11.hasPropertyS T.toRelStr A :=
    th36 (hTcar.symm ▸ hEx) (hTcar.symm ▸ hSne) hTtop (hTaug.symm ▸ hSlat) (hTaug.symm ▸ hSc) hTlaw hAT hAop
  exact (WAYBEL11.th15 hSsc (hTcar ▸ hAT)).mpr ⟨hTaug ▸ hAup, hTaug ▸ hPropS⟩

/-- Mizar `WAYBEL19:42` (1.6. PROPOSITION (ii), p. 144) — a lower subset of a Lawson complete
`TopLattice` is closed iff it is closed under directed sups. -/
theorem th42 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) {A : TarskiSet.{u}} (hAT : A ⊆ T.carrier)
    (hAlo : WAYBEL_0.isLower T.toRelStr A) :
    PRE_TOPC.isClosed T.toTopStruct A ↔ WAYBEL11.isClosedUnderDirectedSups T.toRelStr A := by
  obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
  have hScar : S.carrier = T.carrier := relStr_carrier_eq hSaug
  have hupS : WAYBEL_0.isUpComplete S.toRelStr := fun D _ _ _ => hSaug.symm ▸ hTc D
  have hScl : PRE_TOPC.isClosed S.toTopStruct A ↔ WAYBEL11.isClosedUnderDirectedSups T.toRelStr A := by
    rw [WAYBEL11.th7 (hSaug.symm ▸ hTlat.2.2) hupS hSsc (hScar.symm ▸ hAT), hSaug]
    exact ⟨fun h => h.2, fun h => ⟨hAlo, h⟩⟩
  rw [← hScl]
  constructor
  · intro hAcl
    have hcomp_up : WAYBEL_0.isUpper T.toRelStr (T.carrier \ A) := by
      intro x y hx hy hxC hxy
      exact (XBOOLE_0.def5 _ _ y).mpr ⟨hy, fun hyA => ((XBOOLE_0.def5 _ _ x).mp hxC).2 (hAlo y x hy hx hyA hxy)⟩
    show PRE_TOPC.isOpen S.toTopStruct (S.carrier \ A)
    rw [hScar]
    exact th41 (hScar.symm ▸ hEx) (hScar.symm ▸ hTne) (hSaug.symm ▸ hTlat) (hSaug.symm ▸ hTc) hSsc
      hTtop hSaug.symm hLaw (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1) hcomp_up hAcl
  · intro hAclS
    show PRE_TOPC.isOpen T.toTopStruct (T.carrier \ A)
    rw [← hScar]
    exact th37 (hScar.symm ▸ hEx) (hScar.symm ▸ hTne) (hSaug.symm ▸ hTlat) (hSaug.symm ▸ hTc) hSsc
      hTtop hSaug.symm hLaw hAclS

/-- Mizar `WAYBEL19:43` (1.7. LEMMA, p. 145) — for a non-empty filtered subset `F` of a Lawson
complete `TopLattice` `T`, `Lim (F opp+id) = {inf F}`. -/
theorem th43 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) {F : TarskiSet.{u}}
    (hF : F ⊆ T.carrier) (hFne : F ≠ (∅ : TarskiSet.{u})) (hFfil : WAYBEL_0.isFiltered T.toRelStr F) :
    YELLOW_6.Lim (T := T.toTopStruct) (YELLOW_9.oppPlusId (R := T.toRelStr) hTne hF) =
      TARSKI.singleton (YELLOW_0.inf F T.toRelStr) := by
  let N := YELLOW_9.oppPlusId (R := T.toRelStr) hTne hF
  have hNcar : N.carrier = F := rfl
  have hNle : ∀ i j, i ∈ F → j ∈ F → (ORDERS_2.le N.toRelStr i j ↔ ORDERS_2.le T.toRelStr j i) := by
    intro i j hi hj
    show TARSKI.pair i j ∈ RELAT_1.converse (YELLOW_0.subrelstr T.toRelStr F).InternalRel ↔ ORDERS_2.le T.toRelStr j i
    rw [RELAT_1.def7]
    change TARSKI.pair j i ∈ T.toRelStr.InternalRel ∩ ZFMISC_1.product F F ↔ _
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hj, hi⟩⟩⟩
  have hNnet : WAYBEL_0.isNet N := by
    refine ⟨fun i j k hi hj hk hij hjk => ?_, ⟨fun i j hi hj _ _ => ?_, hFne⟩⟩
    · exact (hNle i k hi hk).mpr (hTlat.2.2.2.1 k j i (hF k hk) (hF j hj) (hF i hi)
        ((hNle j k hj hk).mp hjk) ((hNle i j hi hj).mp hij))
    · obtain ⟨z, _, hzF, hzi, hzj⟩ := hFfil i j (hF i hi) (hF j hj) hi hj
      exact ⟨z, hzF, hzF, (hNle i z hi hzF).mpr hzi, (hNle j z hj hzF).mpr hzj⟩
  have hNapp : ∀ j, j ∈ F → WAYBEL_0.netApply N j = j := fun j hj => (YELLOW_9.th7 hTne hF).2 j hj
  have hinfEx := (YELLOW_0.th17 hTc hTlat.2.2.2.2 F).2
  have hinfT : YELLOW_0.inf F T.toRelStr ∈ T.carrier := (YELLOW_0.def10 hinfEx).1
  obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
  have hSeq : S.topology = WAYBEL11.sigma T.toRelStr := YELLOW_9.th51 hEx hTne hTlat.2.2 hTc hSaug hSsc
  apply TARSKI.th1; intro p
  rw [TARSKI.def1]
  constructor
  · intro hpLim
    have hpT : p ∈ T.carrier := (YELLOW_6.def15.mp hpLim).1
    -- p ≤ inf F
    have hp_le_inf : ORDERS_2.le T.toRelStr p (YELLOW_0.inf F T.toRelStr) := by
      refine (YELLOW_0.def10 hinfEx).2.2.1 p hpT fun x hxT hxF => ?_
      have hev : WAYBEL_0.isEventuallyIn N (WAYBEL_0.downarrowPt T.toRelStr x) :=
        ⟨x, hxF, fun j hjF hxj => by
          rw [hNapp j hjF]
          exact (WAYBEL_0.th17 hxT (hF j hjF)).mpr ((hNle x j hxF hjF).mp hxj)⟩
      have hpCl := th26 hTtop hNnet hev p hpLim
      have hdnCl := (PRE_TOPC.th22 (WAYBEL_0.downarrow_sub T.toRelStr (TARSKI.singleton x))).1
        (th38 hEx hTne hTtop hTlat hTc hLaw hxT).2.1
      have hpDn : p ∈ WAYBEL_0.downarrowPt T.toRelStr x := by
        change p ∈ WAYBEL_0.downarrow T.toRelStr (TARSKI.singleton x)
        rwa [← hdnCl]
      exact (WAYBEL_0.th17 hxT hpT).mp hpDn
    -- inf F ≤ p
    have hinf_le_p : ORDERS_2.le T.toRelStr (YELLOW_0.inf F T.toRelStr) p := by
      obtain ⟨x0, hx0F⟩ := exists_mem_of_ne_empty hFne
      have hev : WAYBEL_0.isEventuallyIn N (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr)) :=
        ⟨x0, hx0F, fun j hjF _ => by
          rw [hNapp j hjF]
          exact (WAYBEL_0.th18 hinfT (hF j hjF)).mpr ((YELLOW_0.def10 hinfEx).2.1 j (hF j hjF) hjF)⟩
      have hpCl := th26 hTtop hNnet hev p hpLim
      have hupCl := (PRE_TOPC.th22 (WAYBEL_0.uparrow_sub T.toRelStr (TARSKI.singleton _))).1
        (th38 hEx hTne hTtop hTlat hTc hLaw hinfT).1
      have hpUp : p ∈ WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr) := by
        change p ∈ WAYBEL_0.uparrow T.toRelStr (TARSKI.singleton (YELLOW_0.inf F T.toRelStr))
        rwa [← hupCl]
      exact (WAYBEL_0.th18 hinfT hpT).mp hpUp
    exact hTlat.2.2.2.2 p _ hpT hinfT hp_le_inf hinf_le_p
  · intro hpEq; rw [hpEq]
    have h30 := th30 hEx hTne hTtop hTlat hTc hLaw
    refine th25 hTtop h30 hNnet hinfT fun A hAT hinfA hAK => ?_
    rcases (XBOOLE_0.def3 _ _ A).mp hAK with hAsig | hAlo
    · have hAopS : PRE_TOPC.isOpen S.toTopStruct A := by show A ∈ S.topology; rw [hSeq]; exact hAsig
      have hAup : WAYBEL_0.isUpper T.toRelStr A :=
        hSaug ▸ ((WAYBEL11.th15 hSsc ((relStr_carrier_eq hSaug).symm ▸ hAT)).mp hAopS).1
      obtain ⟨x0, hx0F⟩ := exists_mem_of_ne_empty hFne
      exact ⟨x0, hx0F, fun j hjF _ => by
        change FUNCT_1.apply (RELAT_1.id F) j ∈ A
        rw [FUNCT_1.th18 (show j ∈ F from hjF)]
        exact hAup _ j hinfT (hF j hjF) hinfA ((YELLOW_0.def10 hinfEx).2.1 j (hF j hjF) hjF)⟩
    · obtain ⟨y, hyT, rfl⟩ := mem_lowerSubbasis_iff.mp hAlo
      have hnotle : ¬ ORDERS_2.le T.toRelStr y (YELLOW_0.inf F T.toRelStr) := fun hle =>
        ((XBOOLE_0.def5 _ _ _).mp hinfA).2 ((WAYBEL_0.th18 hyT hinfT).mpr hle)
      have hex : ∃ i, i ∈ F ∧ ¬ ORDERS_2.le T.toRelStr y i := Classical.byContradiction fun hno =>
        hnotle ((YELLOW_0.def10 hinfEx).2.2.1 y hyT fun x _ hxF =>
          Classical.byContradiction fun hnx => hno ⟨x, hxF, hnx⟩)
      obtain ⟨i, hiF, hnyi⟩ := hex
      refine ⟨i, hiF, fun j hjF hij => ?_⟩
      change FUNCT_1.apply (RELAT_1.id F) j ∈ T.toRelStr.carrier \ WAYBEL_0.uparrowPt T.toRelStr y
      rw [FUNCT_1.th18 (show j ∈ F from hjF)]
      refine (XBOOLE_0.def5 _ _ j).mpr ⟨hF j hjF, fun hup => hnyi ?_⟩
      exact hTlat.2.2.2.1 y j i hyT (hF j hjF) (hF i hiF)
        ((WAYBEL_0.th18 hyT (hF j hjF)).mp hup) ((hNle i j hiF hjF).mp hij)

/-- Mizar `WAYBEL19` cluster registration (1.9. THEOREM, p. 146):
`cluster Lawson -> T_1 compact for complete TopLattice`. -/
theorem Lawson_isT1_isCompact {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : isLawson T) :
    PRE_TOPC.isT1 T.toTopStruct ∧ COMPTS_1.isCompact T.toTopStruct := by
  have hnotemp : ¬ XBOOLE_0.isEmpty T.carrier := fun h => by
    obtain ⟨t, ht⟩ := exists_mem_of_ne_empty hTne; exact h ⟨t, ht⟩
  constructor
  · -- T_1: every singleton {q} is closed, so T  {q} is open and contains p ≠ q
    intro p q hp hq hpq
    have hpT : p ∈ T.carrier := hp.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
    have hqT : q ∈ T.carrier := hq.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
    have hopen : PRE_TOPC.isOpen T.toTopStruct (T.carrier \ TARSKI.singleton q) :=
      (th39 hEx hTne hTtop hTlat hTc hLaw hqT).2.2
    refine ⟨T.carrier \ TARSKI.singleton q, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hopen,
      (XBOOLE_0.def5 _ _ p).mpr ⟨hpT, fun hs => hpq ((TARSKI.def1 q p).mp hs)⟩, ?_⟩
    exact (XBOOLE_0.def5 _ _ q).mpr ⟨hqT, fun h => ((XBOOLE_0.def5 _ _ q).mp h).2 ((TARSKI.def1 q q).mpr rfl)⟩
  · -- Compactness via Alexander's Subbasis Lemma (WAYBEL_7:31) and WAYBEL_3:37
    have h30 := th30 hEx hTne hTtop hTlat hTc hLaw
    obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
    have hSeq : S.topology = WAYBEL11.sigma T.toRelStr := YELLOW_9.th51 hEx hTne hTlat.2.2 hTc hSaug hSsc
    have hcomp : WAYBEL_3.isCompact (YELLOW_1.InclPoset T.topology) T.carrier := by
      refine (WAYBEL_7.th31 hTtop hTne h30 hTtop.1 hTtop.1 (TARSKI.subset_refl _)).mpr fun F hFK hFcov => ?_
      let I2 := AXIOMS.sep T.carrier (fun y => T.carrier \ WAYBEL_0.uparrowPt T.toRelStr y ∈ F)
      have hI2sub : I2 ⊆ T.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
      have hsupEx := (YELLOW_0.th17 hTc hTlat.2.2.2.2 I2).1
      let x := YELLOW_0.sup I2 T.toRelStr
      have hxT : x ∈ T.carrier := (YELLOW_0.def9 hsupEx).1
      obtain ⟨Y, hxY, hYF⟩ := (TARSKI.def4 F x).mp (hFcov x hxT)
      have hYsig : Y ∈ WAYBEL11.sigma T.toRelStr := by
        rcases (XBOOLE_0.def3 _ _ Y).mp (hFK Y hYF) with hYs | hYl
        · exact hYs
        · exfalso
          obtain ⟨y, hyT, rfl⟩ := mem_lowerSubbasis_iff.mp hYl
          have hyI2 : y ∈ I2 := (AXIOMS.sep_iff _ _ y).mpr ⟨hyT, hYF⟩
          have hyx : ORDERS_2.le T.toRelStr y x := (YELLOW_0.def9 hsupEx).2.1 y hyT hyI2
          exact ((XBOOLE_0.def5 _ _ x).mp hxY).2 ((WAYBEL_0.th18 hyT hxT).mpr hyx)
      have hYopS : PRE_TOPC.isOpen S.toTopStruct Y := by show Y ∈ S.topology; rw [hSeq]; exact hYsig
      have hYT : Y ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (h30.1 Y (hFK Y hYF))
      have ⟨hYup, hYpropS⟩ := (WAYBEL11.th15 hSsc ((relStr_carrier_eq hSaug).symm ▸ hYT)).mp hYopS
      rw [hSaug] at hYup hYpropS
      -- x = sup I2 = sup (finsups I2), and finsups I2 is directed non-empty
      have hFSsub : WAYBEL_0.finsups T.toRelStr I2 ⊆ T.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
      have hFSne : WAYBEL_0.finsups T.toRelStr I2 ≠ (∅ : TarskiSet.{u}) := by
        intro h0
        have hbotEx := (YELLOW_0.th17 hTc hTlat.2.2.2.2 (∅ : TarskiSet.{u})).1
        have hmem : YELLOW_0.sup (∅ : TarskiSet.{u}) T.toRelStr ∈ WAYBEL_0.finsups T.toRelStr I2 :=
          (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def9 hbotEx).1, ∅, FINSET_1.empty_isFinite,
            fun _ h => False.elim (not_mem_empty _ h), hbotEx, rfl⟩
        exact not_mem_empty _ (h0 ▸ hmem)
      have hFSdir : WAYBEL_0.isDirected T.toRelStr (WAYBEL_0.finsups T.toRelStr I2) := by
        intro a b _ _ ha hb
        obtain ⟨_, Ya, hYafin, hYaI2, _, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
        obtain ⟨_, Yb, hYbfin, hYbI2, _, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
        have hYab_ex := (YELLOW_0.th17 hTc hTlat.2.2.2.2 (Ya ∪ Yb)).1
        have hYab_mem : YELLOW_0.sup (Ya ∪ Yb) T.toRelStr ∈ WAYBEL_0.finsups T.toRelStr I2 :=
          (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def9 hYab_ex).1, Ya ∪ Yb,
            FINSET_1.union_isFinite hYafin hYbfin,
            fun z hz => ((XBOOLE_0.def3 Ya Yb z).mp hz).elim (hYaI2 z) (hYbI2 z), hYab_ex, rfl⟩
        refine ⟨YELLOW_0.sup (Ya ∪ Yb) T.toRelStr, (YELLOW_0.def9 hYab_ex).1, hYab_mem, ?_, ?_⟩
        · exact (YELLOW_0.def9 (YELLOW_0.th17 hTc hTlat.2.2.2.2 Ya).1).2.2.1 _ (YELLOW_0.def9 hYab_ex).1
            fun z hzT hzYa => (YELLOW_0.def9 hYab_ex).2.1 z hzT ((XBOOLE_0.def3 Ya Yb z).mpr (Or.inl hzYa))
        · exact (YELLOW_0.def9 (YELLOW_0.th17 hTc hTlat.2.2.2.2 Yb).1).2.2.1 _ (YELLOW_0.def9 hYab_ex).1
            fun z hzT hzYb => (YELLOW_0.def9 hYab_ex).2.1 z hzT ((XBOOLE_0.def3 Ya Yb z).mpr (Or.inr hzYb))
      have hsupEq : YELLOW_0.sup (WAYBEL_0.finsups T.toRelStr I2) T.toRelStr = x :=
        (WAYBEL_0.th55 hTlat.2.2 hTlat.2.1 hI2sub (Or.inr hTc)).symm
      obtain ⟨y, hyFS, hyAll⟩ := hYpropS (WAYBEL_0.finsups T.toRelStr I2) hFSsub hFSne hFSdir (hsupEq.symm ▸ hxY)
      obtain ⟨hyT, a, hafin, haI2, haEx, hyEq⟩ := (AXIOMS.sep_iff _ _ y).mp hyFS
      have hyY : y ∈ Y := hyAll y hyFS (hTlat.2.2.1 y hyT)
      -- Build finite subcover G = {Y} ∪ {(uparrow c)` | c ∈ a}
      obtain ⟨g, hgfn, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda a (fun c => T.carrier \ WAYBEL_0.uparrowPt T.toRelStr c)
      let AA := RELAT_1.rng g
      let G := TARSKI.singleton Y ∪ AA
      have hAAfin : FINSET_1.isFinite AA := by
        have : AA = RELAT_1.image g a := by
          apply TARSKI.th1; intro z
          rw [FUNCT_1.def3 hgfn.2, RELAT_1.def13, hgdom]
          exact ⟨fun ⟨c, hc, hEq⟩ => ⟨c, hEq ▸ FUNCT_1.def2.1 (hgdom.symm ▸ hc), hc⟩,
            fun ⟨c, hcz, hc⟩ => ⟨c, hc, ((FUNCT_1.th1 hgfn.2).mp hcz).2⟩⟩
        rw [this]; exact FINSET_1.image_isFinite hgfn hafin
      have hGfin : FINSET_1.isFinite G := FINSET_1.union_isFinite (FINSET_1.singleton_isFinite Y) hAAfin
      have hGF : G ⊆ F := by
        intro W hW
        rcases (XBOOLE_0.def3 _ _ W).mp hW with hWY | hWAA
        · exact ((TARSKI.def1 Y W).mp hWY) ▸ hYF
        · obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 hgfn.2).mp hWAA
          have hca : c ∈ a := hgdom ▸ hcd
          rw [hgapp c hca]
          exact ((AXIOMS.sep_iff _ _ c).mp (haI2 c hca)).2
      refine ⟨G, hGfin, hGF, fun u huT => Classical.byContradiction fun hunotG => ?_⟩
      have huNotY : u ∉ Y := fun huY => hunotG ((TARSKI.def4 G u).mpr ⟨Y, huY,
        (XBOOLE_0.def3 _ _ Y).mpr (Or.inl ((TARSKI.def1 Y Y).mpr rfl))⟩)
      have hu_ub : LATTICE3.isSetLEThan T.toRelStr a u := by
        intro c hcT hca
        have hWAA : T.carrier \ WAYBEL_0.uparrowPt T.toRelStr c ∈ AA := by
          rw [FUNCT_1.def3 hgfn.2]; exact ⟨c, hgdom.symm ▸ hca, (hgapp c hca).symm⟩
        have huNotW : u ∉ T.carrier \ WAYBEL_0.uparrowPt T.toRelStr c := fun huW =>
          hunotG ((TARSKI.def4 G u).mpr ⟨_, huW, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hWAA)⟩)
        have huUp : u ∈ WAYBEL_0.uparrowPt T.toRelStr c :=
          Classical.byContradiction fun hno => huNotW ((XBOOLE_0.def5 _ _ u).mpr ⟨huT, hno⟩)
        exact (WAYBEL_0.th18 hcT huT).mp huUp
      have hyu : ORDERS_2.le T.toRelStr y u := hyEq ▸ (YELLOW_0.def9 haEx).2.2.1 u huT hu_ub
      exact huNotY (hYup y u hyT huT hyY hyu)
    exact (WAYBEL_3.th37 hTtop).mp hcomp

/-- Mizar `WAYBEL19` cluster registration (1.10. THEOREM, p. 146):
`cluster Lawson -> Hausdorff for complete continuous TopLattice`.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `T.carrier`. -/
theorem Lawson_isHausdorff {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hLaw : isLawson T) :
    PRE_TOPC.isT2 T.toTopStruct := by
  have hnotemp : ¬ XBOOLE_0.isEmpty T.carrier := fun h => by
    obtain ⟨t, ht⟩ := exists_mem_of_ne_empty hTne; exact h ⟨t, ht⟩
  have h24 := (WAYBEL_3.th24 ⟨hTlat.1, hTlat.2.2⟩ hCont.2.1 hCont.1).mp hCont.2.2
  intro x y hx hy hxy
  have hxT : x ∈ T.carrier := hx.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
  have hyT : y ∈ T.carrier := hy.elim (fun h => False.elim (hnotemp h.1)) (fun h => h.2)
  by_cases hyx : ORDERS_2.le T.toRelStr y x
  · have hnotxy : ¬ ORDERS_2.le T.toRelStr x y := fun hle => hxy (hTlat.2.2.2.2 x y hxT hyT hle hyx)
    obtain ⟨u, huT, hux, hnuy⟩ := h24 x y hxT hyT hnotxy
    refine ⟨WAYBEL_3.wayabove T.toRelStr u, T.carrier \ WAYBEL_0.uparrowPt T.toRelStr u,
      WAYBEL_3.wayabove_sub T.toRelStr u, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
      (th40 hEx hTne hTtop hTlat hTc hCont hLaw huT).1,
      (th39 hEx hTne hTtop hTlat hTc hLaw huT).1,
      (WAYBEL_3.th8 hxT).mpr hux,
      (XBOOLE_0.def5 _ _ y).mpr ⟨hyT, fun hup => hnuy ((WAYBEL_0.th18 huT hyT).mp hup)⟩, ?_⟩
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def4]
    exact ⟨fun ⟨h1, h2⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp h2).2
        ((WAYBEL_3.th11 hTlat.2.2.1 hTlat.2.2.2.2 huT).2 z h1)),
      fun h => False.elim (not_mem_empty z h)⟩
  · obtain ⟨u, huT, huy, hnux⟩ := h24 y x hyT hxT hyx
    refine ⟨T.carrier \ WAYBEL_0.uparrowPt T.toRelStr u, WAYBEL_3.wayabove T.toRelStr u,
      fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, WAYBEL_3.wayabove_sub T.toRelStr u,
      (th39 hEx hTne hTtop hTlat hTc hLaw huT).1,
      (th40 hEx hTne hTtop hTlat hTc hCont hLaw huT).1,
      (XBOOLE_0.def5 _ _ x).mpr ⟨hxT, fun hup => hnux ((WAYBEL_0.th18 huT hxT).mp hup)⟩,
      (WAYBEL_3.th8 hyT).mpr huy, ?_⟩
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def4]
    exact ⟨fun ⟨h1, h2⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp h1).2
        ((WAYBEL_3.th11 hTlat.2.2.1 hTlat.2.2.2.2 huT).2 z h2)),
      fun h => False.elim (not_mem_empty z h)⟩

end WAYBEL19
