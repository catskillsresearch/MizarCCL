module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_7
public import MizarCCL.FUNCOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.FINSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.CARD_3
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.T_0TOPSP
public import MizarCCL.CANTOR_1
public import MizarCCL.BORSUK_1
public import MizarCCL.PRALG_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL13

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# WAYBEL18 — Injective Spaces

1-to-1 Lean 4 translation of Mizar MML article `WAYBEL18`
(*Injective Spaces*, by Artur Korniłowicz, 1999;
article 340 in `mizarccl_translation_order.yaml`, Gierz et al. II-3 Lemmas 3.2–3.4).
-/

@[expose] public section

namespace WAYBEL18

universe u

open PRE_TOPC (TopStruct)

private theorem not_mem_empty (x : TarskiSet.{u}) (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem invimage_iff_apply {f P x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f P ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ P := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyP⟩
    have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    have hy : y = FUNCT_1.apply f x := hf.2 x y _ hxy (FUNCT_1.def2.1 hxdom)
    exact ⟨hxdom, hy ▸ hyP⟩
  · rintro ⟨hxdom, hfxP⟩
    exact ⟨FUNCT_1.apply f x, FUNCT_1.def2.1 hxdom, hfxP⟩

private theorem funcOf_apply_mem {f A B x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hBne : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hdom : RELAT_1.dom f = A := hf.2.1 hBne
  have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := FUNCT_1.def2.1 (hdom.symm ▸ hx)
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2

/-! ## Union Closure and Bases (Th1–Th2) -/

/-- `WAYBEL18:1` (`Th1`) — removing or adding `{}` does not change `UniCl`. -/
theorem th1 {X A B : TarskiSet.{u}}
    (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool X)
    (h : B = A \ TARSKI.singleton (∅ : TarskiSet.{u}) ∨ A = B ∪ TARSKI.singleton (∅ : TarskiSet.{u})) :
    CANTOR_1.UniCl X A = CANTOR_1.UniCl X B := by
  apply TARSKI.th1; intro x
  rw [CANTOR_1.def1 hA, CANTOR_1.def1 hB]
  constructor
  · rintro ⟨Y, hYsub, hYA, rfl⟩
    refine ⟨Y \ TARSKI.singleton (∅ : TarskiSet.{u}),
      fun z hz => hYsub z ((XBOOLE_0.def5 _ _ z).mp hz).1, fun z hz => ?_, ?_⟩
    · have ⟨hzY, hzne⟩ := (XBOOLE_0.def5 _ _ z).mp hz
      rcases h with rfl | rfl
      · exact (XBOOLE_0.def5 _ _ z).mpr ⟨hYA z hzY, hzne⟩
      · rcases (XBOOLE_0.def3 _ _ z).mp (hYA z hzY) with hzB | hz0
        · exact hzB
        · exact False.elim (hzne hz0)
    · apply TARSKI.th1; intro u
      rw [TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨z, hu, hzY⟩
        exact ⟨z, hu, (XBOOLE_0.def5 _ _ z).mpr ⟨hzY, fun h0 =>
          not_mem_empty u ((TARSKI.def1 _ z).mp h0 ▸ hu)⟩⟩
      · rintro ⟨z, hu, hz⟩
        exact ⟨z, hu, ((XBOOLE_0.def5 _ _ z).mp hz).1⟩
  · rintro ⟨Y, hYsub, hYB, rfl⟩
    refine ⟨Y, hYsub, fun z hz => ?_, rfl⟩
    rcases h with rfl | rfl
    · exact ((XBOOLE_0.def5 _ _ z).mp (hYB z hz)).1
    · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl (hYB z hz))

/-- `WAYBEL18:2` (`Th2`) — `K` is a Basis of `T` iff `K \ {{}}` is a Basis of `T`. -/
theorem th2 {T : TopStruct.{u}} {K : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hK : K ⊆ ZFMISC_1.bool T.carrier) :
    CANTOR_1.isBasis T K ↔ CANTOR_1.isBasis T (K \ TARSKI.singleton (∅ : TarskiSet.{u})) := by
  have hK' : K \ TARSKI.singleton (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool T.carrier :=
    fun x hx => hK x ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hu : CANTOR_1.UniCl T.carrier K = CANTOR_1.UniCl T.carrier (K \ TARSKI.singleton (∅ : TarskiSet.{u})) :=
    th1 hK hK' (Or.inl rfl)
  constructor
  · rintro ⟨_, hopen, hqb⟩
    refine ⟨hK', fun P hP => hopen P ((XBOOLE_0.def5 _ _ P).mp hP).1, ?_⟩
    rw [CANTOR_1.isQuasiBasis, ← hu]; exact hqb
  · rintro ⟨_, hopen, hqb⟩
    refine ⟨hK, fun P hP => ?_, ?_⟩
    · by_cases hP0 : P = (∅ : TarskiSet.{u})
      · rw [hP0]; exact PRE_TOPC.th1 hT
      · exact hopen P ((XBOOLE_0.def5 _ _ P).mpr ⟨hP, fun h => hP0 ((TARSKI.def1 _ P).mp h)⟩)
    · rw [CANTOR_1.isQuasiBasis, hu]; exact hqb

/-! ## TopStruct-Yielding Families and Product Topology (Def1–Def4, Th3–Th6) -/

/-- Set-theoretic encoding of a `TopStruct` as `(carrier, topology)`. -/
noncomputable def encodeTopStruct (T : TopStruct.{u}) : TarskiSet.{u} :=
  TARSKI.pair T.carrier T.topology

theorem encodeTopStruct_inj {S T : TopStruct.{u}} (h : encodeTopStruct S = encodeTopStruct T) :
    S = T := by
  obtain ⟨hc, ht⟩ := XTUPLE_0.th1 h
  cases S with
  | mk sS tS fS =>
    cases T with
    | mk sT tT fT =>
      cases sS; cases sT; simp_all

/-- `WAYBEL18:def 1` (`Def1`) — `F is TopStruct-yielding`. -/
def isTopStructYielding (F : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.rng F → ∃ T : TopStruct.{u}, x = encodeTopStruct T

/-- `non-Empty` for a `TopStruct-yielding` family: every value has non-empty carrier. -/
def isNonEmptyTopYielding (F : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.rng F → ∀ T : TopStruct.{u}, x = encodeTopStruct T →
    T.carrier ≠ (∅ : TarskiSet.{u})

/-- Registration: `TopStruct-yielding → 1-sorted-yielding`. -/
theorem isTopStructYielding_to_isOneSortedYielding {F : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction F) (h : isTopStructYielding F) :
    PRALG_1.isOneSortedYielding F := by
  intro x hx
  have hmem : FUNCT_1.apply F x ∈ RELAT_1.rng F := (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩
  obtain ⟨T, hT⟩ := h _ hmem
  exact ⟨T.toOneSorted, T.topology, hT⟩

/-- Registration: for any set `I`, there exists a `TopStruct-yielding` `ManySortedSet of I`. -/
theorem exists_TopStructYielding (I : TarskiSet.{u}) :
    ∃ J : TarskiSet.{u}, PBOOLE.isManySortedSet I J ∧ isTopStructYielding J := by
  let T0 : TopStruct.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      topology := ZFMISC_1.bool (TARSKI.singleton (∅ : TarskiSet.{u}))
      topology_family := fun _ h => h }
  refine ⟨FUNCOP_1.mapsTo I (encodeTopStruct T0),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
  rw [(FUNCOP_1.th13 I _).1] at hi
  exact ⟨T0, FUNCOP_1.th7 hi⟩

/-- Registration: for any set `I`, there exists a `TopStruct-yielding non-Empty` `ManySortedSet of I`. -/
theorem exists_TopStructYielding_nonEmpty (I : TarskiSet.{u}) :
    ∃ J : TarskiSet.{u}, PBOOLE.isManySortedSet I J ∧ isTopStructYielding J ∧ isNonEmptyTopYielding J := by
  let T0 : TopStruct.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      topology := ZFMISC_1.bool (TARSKI.singleton (∅ : TarskiSet.{u}))
      topology_family := fun _ h => h }
  refine ⟨FUNCOP_1.mapsTo I (encodeTopStruct T0),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, fun x hx => ?_, fun x hx T hT => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
    rw [(FUNCOP_1.th13 I _).1] at hi
    exact ⟨T0, FUNCOP_1.th7 hi⟩
  · obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
    rw [(FUNCOP_1.th13 I _).1] at hi
    rw [FUNCOP_1.th7 hi] at hT
    have hEq := encodeTopStruct_inj hT
    subst hEq
    intro h0; have hm : (∅ : TarskiSet.{u}) ∈ T0.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl; rw [h0] at hm; exact not_mem_empty _ hm

/-- Decode `J.i` as a `TopStruct` when `J` is `TopStruct-yielding`. -/
noncomputable def topAt (J i : TarskiSet.{u}) : TopStruct.{u} :=
  open Classical in
  if h : ∃ T : TopStruct.{u}, FUNCT_1.apply J i = encodeTopStruct T
  then Classical.choose h
  else { carrier := ∅, topology := ZFMISC_1.bool ∅, topology_family := fun _ h => h }

theorem topAt_spec {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hi : i ∈ I) :
    FUNCT_1.apply J i = encodeTopStruct (topAt J i) := by
  have hmem : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩
  have hex := hTop _ hmem
  unfold topAt; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem topAt_encode {I J i : TarskiSet.{u}} {T : TopStruct.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hi : i ∈ I)
    (heq : FUNCT_1.apply J i = encodeTopStruct T) :
    topAt J i = T :=
  encodeTopStruct_inj ((topAt_spec hJ hTop hi).symm.trans heq)

theorem Carrier_apply_topAt {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hi : i ∈ I) :
    FUNCT_1.apply (PRALG_1.Carrier I J) i = (topAt J i).carrier := by
  have h1s := isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hspec := PRALG_1.def13 hJ h1s
  obtain ⟨R, tag, hR, hC⟩ := hspec.2 i hi
  rw [hC]
  have heq := (topAt_spec hJ hTop hi).symm.trans hR
  exact (XTUPLE_0.th1 heq).1.symm

theorem Carrier_isManySortedSet {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) :
    PBOOLE.isManySortedSet I (PRALG_1.Carrier I J) :=
  (PRALG_1.def13 hJ (isTopStructYielding_to_isOneSortedYielding hJ.1 hTop)).1

/-- `WAYBEL18:def 2` (`Def2`) — `product_prebasis J`. -/
noncomputable def productPrebasis (I J : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (CARD_3.product (PRALG_1.Carrier I J))) (fun x =>
    ∃ i, i ∈ I ∧ ∃ V, V ⊆ (topAt J i).carrier ∧ PRE_TOPC.isOpen (topAt J i) V ∧
      x = CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i V))

theorem def2 {I J x : TarskiSet.{u}}
    (hx : x ⊆ CARD_3.product (PRALG_1.Carrier I J)) :
    x ∈ productPrebasis I J ↔
      ∃ i, i ∈ I ∧ ∃ V, V ⊆ (topAt J i).carrier ∧ PRE_TOPC.isOpen (topAt J i) V ∧
        x = CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i V) := by
  unfold productPrebasis; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ x).mpr hx, h⟩⟩

theorem productPrebasis_family (I J : TarskiSet.{u}) :
    productPrebasis I J ⊆ ZFMISC_1.bool (CARD_3.product (PRALG_1.Carrier I J)) :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- `WAYBEL18:3` (`Th3`) — `TopStruct ⟨X, UniCl X (FinMeetCl X A)⟩` is `TopSpace-like`. -/
theorem th3 {X A : TarskiSet.{u}} (_hA : A ⊆ ZFMISC_1.bool X) :
    PRE_TOPC.isTopSpace
      { carrier := X
        topology := CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A)
        topology_family := CANTOR_1.UniCl_isSubsetFamily X _ } := by
  have hFM : CANTOR_1.FinMeetCl X A ⊆ ZFMISC_1.bool X := CANTOR_1.FinMeetCl_isSubsetFamily X A
  refine ⟨?_, ?_, ?_⟩
  · exact CANTOR_1.th1 hFM X (CANTOR_1.th8 X A)
  · intro a _ hasub
    let Y := AXIOMS.sep (CANTOR_1.FinMeetCl X A) (fun w => ∃ u, u ∈ a ∧ w ⊆ u)
    have hYF : Y ⊆ ZFMISC_1.bool X := fun w hw => hFM w ((AXIOMS.sep_iff _ _ w).mp hw).1
    have hYFM : Y ⊆ CANTOR_1.FinMeetCl X A := fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1
    have heq : TARSKI.union a = TARSKI.union Y := by
      apply TARSKI.th1; intro x
      rw [TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨u, hxu, hua⟩
        obtain ⟨Yu, _, hYuFM, rfl⟩ := (CANTOR_1.def1 hFM).mp (hasub u hua)
        obtain ⟨w, hxw, hwYu⟩ := (TARSKI.def4 Yu x).mp hxu
        exact ⟨w, hxw, (AXIOMS.sep_iff _ _ w).mpr ⟨hYuFM w hwYu, TARSKI.union Yu, hua, fun z hz => (TARSKI.def4 Yu z).mpr ⟨w, hz, hwYu⟩⟩⟩
      · rintro ⟨w, hxw, hwY⟩
        obtain ⟨_, u, hua, hwu⟩ := (AXIOMS.sep_iff _ _ w).mp hwY
        exact ⟨u, hwu x hxw, hua⟩
    change TARSKI.union a ∈ CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A)
    rw [heq]
    exact (CANTOR_1.def1 hFM).mpr ⟨Y, hYF, hYFM, rfl⟩
  · intro a b _ _ ha hb
    obtain ⟨Ya, hYaF, hYaFM, haeq⟩ := (CANTOR_1.def1 hFM).mp ha
    obtain ⟨Yb, hYbF, hYbFM, hbeq⟩ := (CANTOR_1.def1 hFM).mp hb
    subst haeq; subst hbeq
    let Z := AXIOMS.sep (ZFMISC_1.bool X) (fun w => ∃ u v, u ∈ Ya ∧ v ∈ Yb ∧ w = u ∩ v)
    have hZF : Z ⊆ ZFMISC_1.bool X := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hZFM : Z ⊆ CANTOR_1.FinMeetCl X A := by
      intro w hw
      obtain ⟨_, u, v, hu, hv, rfl⟩ := (AXIOMS.sep_iff _ _ w).mp hw
      exact CANTOR_1.th12 (hYaFM u hu) (hYbFM v hv)
    have heq : TARSKI.union Ya ∩ TARSKI.union Yb = TARSKI.union Z := by
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, TARSKI.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨⟨u, hxu, hu⟩, ⟨v, hxv, hv⟩⟩
        have huvX : u ∩ v ⊆ X := fun z hz => (ZFMISC_1.def1 X u).mp (hYaF u hu) z ((XBOOLE_0.def4 u v z).mp hz).1
        exact ⟨u ∩ v, (XBOOLE_0.def4 u v x).mpr ⟨hxu, hxv⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X _).mpr huvX, u, v, hu, hv, rfl⟩⟩
      · rintro ⟨w, hxw, hwZ⟩
        obtain ⟨_, u, v, hu, hv, rfl⟩ := (AXIOMS.sep_iff _ _ w).mp hwZ
        have ⟨hxu, hxv⟩ := (XBOOLE_0.def4 u v x).mp hxw
        exact ⟨⟨u, hxu, hu⟩, ⟨v, hxv, hv⟩⟩
    change TARSKI.union Ya ∩ TARSKI.union Yb ∈ CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A)
    rw [heq]
    exact (CANTOR_1.def1 hFM).mpr ⟨Z, hZF, hZFM, rfl⟩

/-- `WAYBEL18:def 3` (`Def3`) — `product J`, the Tychonoff product topological space. -/
noncomputable def productTop (I J : TarskiSet.{u}) : TopStruct.{u} where
  carrier := CARD_3.product (PRALG_1.Carrier I J)
  topology := CANTOR_1.UniCl (CARD_3.product (PRALG_1.Carrier I J))
    (CANTOR_1.FinMeetCl (CARD_3.product (PRALG_1.Carrier I J)) (productPrebasis I J))
  topology_family := CANTOR_1.UniCl_isSubsetFamily _ _

theorem productTop_isTopSpace (I J : TarskiSet.{u}) :
    PRE_TOPC.isTopSpace (productTop I J) :=
  th3 (productPrebasis_family I J)

theorem def3 (I J : TarskiSet.{u}) :
    (productTop I J).carrier = CARD_3.product (PRALG_1.Carrier I J) ∧
    CANTOR_1.isPrebasis (productTop I J) (productPrebasis I J) := by
  refine ⟨rfl, productPrebasis_family I J, ?_, ?_⟩
  · intro x hx
    exact CANTOR_1.th1 (CANTOR_1.FinMeetCl_isSubsetFamily _ _) x
      (CANTOR_1.th4 (productPrebasis_family I J) x hx)
  · refine ⟨CANTOR_1.FinMeetCl (CARD_3.product (PRALG_1.Carrier I J)) (productPrebasis I J),
      ⟨CANTOR_1.FinMeetCl_isSubsetFamily _ _,
       fun x hx => CANTOR_1.th1 (CANTOR_1.FinMeetCl_isSubsetFamily _ _) x hx,
       fun x hx => hx⟩, fun x hx => hx⟩

theorem productTop_uniq {I J : TarskiSet.{u}} {P : TopStruct.{u}}
    (hP : PRE_TOPC.isTopSpace P)
    (hc : P.carrier = CARD_3.product (PRALG_1.Carrier I J))
    (hpb : CANTOR_1.isPrebasis P (productPrebasis I J)) :
    P = productTop I J :=
  CANTOR_1.th17 hP (productTop_isTopSpace I J) hc hpb (def3 I J).2

/-- Registration: `product J` is non-empty when `J` is `non-Empty`. -/
theorem productTop_nonempty {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hne : isNonEmptyTopYielding J) :
    (productTop I J).carrier ≠ (∅ : TarskiSet.{u}) := by
  have hC := Carrier_isManySortedSet hJ hTop
  intro h0
  have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (PRALG_1.Carrier I J) := (CARD_3.th26 hC.1).mp h0
  obtain ⟨i, hi, happ⟩ := (FUNCT_1.def3 hC.1.2).mp hmem
  rw [hC.2] at hi
  rw [Carrier_apply_topAt hJ hTop hi] at happ
  exact hne _ ((FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩) (topAt J i) (topAt_spec hJ hTop hi) happ.symm

/-- Registration: `J.i` is non-empty when `J` is `non-Empty`. -/
theorem topAt_nonempty {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hne : isNonEmptyTopYielding J)
    (hi : i ∈ I) :
    (topAt J i).carrier ≠ (∅ : TarskiSet.{u}) :=
  hne _ ((FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩) (topAt J i) (topAt_spec hJ hTop hi)

/-- Registration: every element of `product J` is a function. -/
theorem productTop_constitutedFunctions {I J x : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J)
    (hx : x ∈ (productTop I J).carrier) :
    FUNCT_1.isFunction x ∧ RELAT_1.dom x = I := by
  have hC := Carrier_isManySortedSet hJ hTop
  obtain ⟨g, hg, rfl, hdom, _⟩ := (CARD_3.def5 hC.1 x).mp hx
  exact ⟨hg, hC.2 ▸ hdom⟩

/-- Redefined functor: for `x ∈ product J` and `i ∈ I`, `x.i ∈ (J.i).carrier`. -/
theorem elem_apply_mem {I J x i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J)
    (hx : x ∈ (productTop I J).carrier) (hi : i ∈ I) :
    FUNCT_1.apply x i ∈ (topAt J i).carrier := by
  have hC := Carrier_isManySortedSet hJ hTop
  obtain ⟨g, _, rfl, _, happ⟩ := (CARD_3.def5 hC.1 x).mp hx
  rw [← Carrier_apply_topAt hJ hTop hi]
  exact happ i (hC.2.symm ▸ hi)

/-- `WAYBEL18:def 4` (`Def4`) — `proj(J, i) = proj(Carrier J, i)`. -/
noncomputable def projTop (I J i : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.proj (PRALG_1.Carrier I J) i

theorem projTop_isFunctionOf {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hi : i ∈ I) :
    FUNCT_2.isFunctionOf (projTop I J i) (productTop I J).carrier (topAt J i).carrier := by
  have hdef := CARD_3.def16 (PRALG_1.Carrier I J) i
  refine ⟨⟨CARD_3.proj_isFunction _ _, fun p hp => ?_⟩, fun _ => hdef.1, fun h0 => ?_⟩
  · have hfn := CARD_3.proj_isFunction (PRALG_1.Carrier I J) i
    obtain ⟨x, y, rfl⟩ := hfn.1 p hp
    have hxdom : x ∈ RELAT_1.dom (projTop I J i) := (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply (projTop I J i) x := hfn.2 x y _ hp (FUNCT_1.def2.1 hxdom)
    rw [hy]
    have hxP : x ∈ (productTop I J).carrier := by change x ∈ CARD_3.product _; rw [← hdef.1]; exact hxdom
    change TARSKI.pair x (FUNCT_1.apply (CARD_3.proj (PRALG_1.Carrier I J) i) x) ∈ _
    rw [hdef.2 x hxdom]
    exact ZFMISC_1.th87.mpr ⟨hxP, elem_apply_mem hJ hTop hxP hi⟩
  · have hC := Carrier_isManySortedSet hJ hTop
    have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (PRALG_1.Carrier I J) :=
      (FUNCT_1.def3 hC.1.2).mpr ⟨i, hC.2.symm ▸ hi, ((Carrier_apply_topAt hJ hTop hi).trans h0).symm⟩
    have hP0 : CARD_3.product (PRALG_1.Carrier I J) = (∅ : TarskiSet.{u}) := (CARD_3.th26 hC.1).mpr hmem
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      have hfn := CARD_3.proj_isFunction (PRALG_1.Carrier I J) i
      obtain ⟨x, y, rfl⟩ := hfn.1 p hp
      have hxdom : x ∈ RELAT_1.dom (CARD_3.proj (PRALG_1.Carrier I J) i) := (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
      rw [hdef.1, hP0] at hxdom; exact False.elim (not_mem_empty x hxdom)
    · intro hp; exact False.elim (not_mem_empty p hp)

/-- `WAYBEL18:4` (`Th4`) — `proj(J, i) " P = product ((Carrier J) +* (i, P))`. -/
theorem th4 {I J i P : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J)
    (hi : i ∈ I) (hP : P ⊆ (topAt J i).carrier) :
    RELAT_1.invimage (projTop I J i) P =
      CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i P) := by
  have hC := Carrier_isManySortedSet hJ hTop
  have hupd := FUNCT_7.update_isFunction (i := i) (x := P) hC.1
  have hdom : RELAT_1.dom (FUNCT_7.update (PRALG_1.Carrier I J) i P) = I := by
    rw [FUNCT_7.th30 hC.1, hC.2]
  have hdef := CARD_3.def16 (PRALG_1.Carrier I J) i
  unfold projTop
  apply TARSKI.th1; intro x
  rw [invimage_iff_apply (CARD_3.proj_isFunction _ _), CARD_3.def5 hupd]
  constructor
  · rintro ⟨hxdom, hmem⟩
    have hxP : x ∈ CARD_3.product (PRALG_1.Carrier I J) := hdef.1 ▸ hxdom
    rw [hdef.2 x hxdom] at hmem
    obtain ⟨g, hg, hgx, hgdom, hgapp⟩ := (CARD_3.def5 hC.1 x).mp hxP
    subst x
    refine ⟨g, hg, rfl, by rw [hdom, ← hC.2]; exact hgdom, fun k hk => ?_⟩
    rw [hdom] at hk
    by_cases hki : k = i
    · subst k; rw [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hi)]; exact hmem
    · rw [FUNCT_7.th32 hC.1 (fun h => hki h.symm)]
      exact hgapp k (hC.2.symm ▸ hk)
  · rintro ⟨g, hg, hgx, hgdom, hgapp⟩
    subst x
    have hgP : g ∈ CARD_3.product (PRALG_1.Carrier I J) := by
      refine (CARD_3.def5 hC.1 g).mpr ⟨g, hg, rfl, by rw [hC.2, ← hdom]; exact hgdom, fun k hk => ?_⟩
      rw [hC.2] at hk
      by_cases hki : k = i
      · subst k
        have hgi := hgapp i (hdom.symm ▸ hi)
        rw [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hi)] at hgi
        rw [Carrier_apply_topAt hJ hTop hi]
        exact hP _ hgi
      · have hgk := hgapp k (hdom.symm ▸ hk)
        rwa [FUNCT_7.th32 hC.1 (fun h => hki h.symm)] at hgk
    have hgi := hgapp i (hdom.symm ▸ hi)
    rw [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hi)] at hgi
    exact ⟨hdef.1.symm ▸ hgP, by rw [hdef.2 g (hdef.1.symm ▸ hgP)]; exact hgi⟩

/-- `WAYBEL18:5` (`Th5`) — `proj(J, i)` is continuous. -/
theorem th5 {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hne : isNonEmptyTopYielding J)
    (hi : i ∈ I) :
    PRE_TOPC.isContinuous (productTop I J) (topAt J i) (projTop I J i) := by
  have hfn := projTop_isFunctionOf hJ hTop hi
  have hne_i := topAt_nonempty hJ hTop hne hi
  rw [TOPS_2.th43 hfn (fun h => False.elim (hne_i h))]
  intro P hP hPo
  rw [th4 hJ hTop hi hP]
  have hsub : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i P) ⊆ (productTop I J).carrier := by
    rw [← th4 hJ hTop hi hP]
    intro x hx
    have hxd := ((invimage_iff_apply (CARD_3.proj_isFunction (PRALG_1.Carrier I J) i)).mp hx).1
    change x ∈ CARD_3.product _; rw [← (CARD_3.def16 (PRALG_1.Carrier I J) i).1]; exact hxd
  have hmem : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i P) ∈ productPrebasis I J :=
    (def2 hsub).mpr ⟨i, hi, P, hP, hPo, rfl⟩
  exact (def3 I J).2.2.1 _ hmem

/-- `WAYBEL18:6` (`Th6`) — universal property of the product topology:
`f : X → product J` is continuous iff `proj(J, i) * f` is continuous for all `i ∈ I`. -/
theorem th6 {X : TopStruct.{u}} {I J f : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hne : isNonEmptyTopYielding J)
    (hf : FUNCT_2.isFunctionOf f X.carrier (productTop I J).carrier) :
    PRE_TOPC.isContinuous X (productTop I J) f ↔
      ∀ i, i ∈ I → PRE_TOPC.isContinuous X (topAt J i) (RELAT_1.comp f (projTop I J i)) := by
  have hPne := productTop_nonempty hJ hTop hne
  constructor
  · intro hfc i hi
    exact TOPS_2.th46 hPne hf (projTop_isFunctionOf hJ hTop hi) hfc (th5 hJ hTop hne hi)
  · intro hall
    rw [TOPS_2.th43 hf (fun h => False.elim (hPne h))]
    have hdomf : RELAT_1.dom f = X.carrier := hf.2.1 hPne
    have hpre : ∀ W, W ∈ productPrebasis I J → PRE_TOPC.isOpen X (RELAT_1.invimage f W) := by
      intro W hW
      have hWsub : W ⊆ (productTop I J).carrier := (ZFMISC_1.def1 _ W).mp (productPrebasis_family I J W hW)
      obtain ⟨i, hi, V, hV, hVo, rfl⟩ := (def2 hWsub).mp hW
      rw [← th4 hJ hTop hi hV, ← RELAT_1.th146]
      have hpi := projTop_isFunctionOf hJ hTop hi
      have hne_i := topAt_nonempty hJ hTop hne hi
      have hcomp : FUNCT_2.isFunctionOf (RELAT_1.comp f (projTop I J i)) X.carrier (topAt J i).carrier :=
        ⟨⟨FUNCT_1.comp_isFunction hf.1.1 hpi.1.1, RELSET_1.comp_isRelationOf hf.1.2 hpi.1.2⟩,
         FUNCT_2.th13 hf.1.2 hf.2 hpi.1.2 hpi.2 (fun h => False.elim (hPne h))⟩
      exact (TOPS_2.th43 hcomp (fun h => False.elim (hne_i h))).mp (hall i hi) V hV hVo
    have hfin : ∀ W, W ∈ CANTOR_1.FinMeetCl (productTop I J).carrier (productPrebasis I J) →
        PRE_TOPC.isOpen X (RELAT_1.invimage f W) := by
      intro W hW
      obtain ⟨Y, hYF, hYpb, hYfin, rfl⟩ := CANTOR_1.def3.mp hW
      have hinv_top : RELAT_1.invimage f (productTop I J).carrier = X.carrier := by
        apply TARSKI.th1; intro x
        rw [invimage_iff_apply hf.1.1, hdomf]
        exact ⟨fun h => h.1, fun hx => ⟨hx, funcOf_apply_mem hf hPne hx⟩⟩
      have hI0 : SETFAM_1.Intersect (productTop I J).carrier (∅ : TarskiSet.{u}) = (productTop I J).carrier :=
        SETFAM_1.def9_empty (productTop I J).carrier
      exact FINSET_1.sch_Finite (fun B => PRE_TOPC.isOpen X (RELAT_1.invimage f (SETFAM_1.Intersect (productTop I J).carrier B)))
        hYfin (by rw [hI0, hinv_top]; exact hX.1) (fun a B haY _ ih => by
          have hBa : B ∪ TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty a (h0 ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
          have haSub : a ⊆ (productTop I J).carrier := (ZFMISC_1.def1 _ a).mp (hYF a haY)
          have heq : SETFAM_1.Intersect (productTop I J).carrier (B ∪ TARSKI.singleton a) =
              SETFAM_1.Intersect (productTop I J).carrier B ∩ a := by
            rw [SETFAM_1.def9 hBa]
            by_cases hB0 : B = (∅ : TarskiSet.{u})
            · subst hB0; rw [SETFAM_1.def9_empty]
              apply TARSKI.th1; intro y
              rw [SETFAM_1.def1 hBa, XBOOLE_0.def4]
              constructor
              · intro hy
                have hya := hy a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
                exact ⟨haSub y hya, hya⟩
              · rintro ⟨_, hya⟩ z hz
                rcases (XBOOLE_0.def3 _ _ z).mp hz with hzB | hza
                · exact False.elim (not_mem_empty z hzB)
                · exact (TARSKI.def1 a z).mp hza ▸ hya
            · rw [SETFAM_1.def9 hB0]
              apply TARSKI.th1; intro y
              rw [SETFAM_1.def1 hBa, XBOOLE_0.def4, SETFAM_1.def1 hB0]
              constructor
              · intro hy
                exact ⟨fun z hz => hy z ((XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)),
                       hy a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))⟩
              · rintro ⟨hyB, hya⟩ z hz
                rcases (XBOOLE_0.def3 _ _ z).mp hz with hzB | hza
                · exact hyB z hzB
                · exact (TARSKI.def1 a z).mp hza ▸ hya
          rw [heq, FUNCT_1.th68 hf.1.1.2]
          have h1 : RELAT_1.invimage f (SETFAM_1.Intersect (productTop I J).carrier B) ⊆ X.carrier :=
            fun x hx => hdomf ▸ ((invimage_iff_apply hf.1.1).mp hx).1
          have h2 : RELAT_1.invimage f a ⊆ X.carrier :=
            fun x hx => hdomf ▸ ((invimage_iff_apply hf.1.1).mp hx).1
          exact hX.2.2 _ _ h1 h2 ih (hpre a (hYpb a haY)))
    intro P _ hPo
    have hFM := CANTOR_1.FinMeetCl_isSubsetFamily (productTop I J).carrier (productPrebasis I J)
    obtain ⟨Y, _, hYFM, rfl⟩ := (CANTOR_1.def1 hFM).mp hPo
    let Z := AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun U => ∃ W, W ∈ Y ∧ U = RELAT_1.invimage f W)
    have hZF : Z ⊆ ZFMISC_1.bool X.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hZopen : Z ⊆ X.topology := by
      intro U hU
      obtain ⟨_, W, hWY, rfl⟩ := (AXIOMS.sep_iff _ _ U).mp hU
      exact hfin W (hYFM W hWY)
    have heq : RELAT_1.invimage f (TARSKI.union Y) = TARSKI.union Z := by
      apply TARSKI.th1; intro x
      rw [invimage_iff_apply hf.1.1, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨hxdom, W, hfxW, hWY⟩
        have hsub : RELAT_1.invimage f W ⊆ X.carrier := fun u hu => hdomf ▸ ((invimage_iff_apply hf.1.1).mp hu).1
        exact ⟨RELAT_1.invimage f W, (invimage_iff_apply hf.1.1).mpr ⟨hxdom, hfxW⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr hsub, W, hWY, rfl⟩⟩
      · rintro ⟨U, hxU, hUZ⟩
        obtain ⟨_, W, hWY, rfl⟩ := (AXIOMS.sep_iff _ _ U).mp hUZ
        have ⟨hxdom, hfxW⟩ := (invimage_iff_apply hf.1.1).mp hxU
        exact ⟨hxdom, W, hfxW, hWY⟩
    rw [heq]
    exact hX.2.1 Z hZF hZopen


/-! ## Injective Spaces, Retracts, and Sierpinski Space (Def5–Def9, Th7–Th11, Lm1) -/

/-- `WAYBEL18:def 5` (`Def5`, Gierz et al. II-3 Definition 3.1) — `Z is injective`. -/
def isInjective (Z : TopStruct.{u}) : Prop :=
  ∀ X Y : TopStruct.{u},
    X.carrier ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isTopSpace X →
    Y.carrier ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isTopSpace Y →
    PRE_TOPC.isSubSpace X Y →
    ∀ f, FUNCT_2.isFunctionOf f X.carrier Z.carrier → PRE_TOPC.isContinuous X Z f →
      ∃ g, FUNCT_2.isFunctionOf g Y.carrier Z.carrier ∧ PRE_TOPC.isContinuous Y Z g ∧
        RELAT_1.restrict g X.carrier = f

/-- `WAYBEL18:7` (`Th7`, Gierz et al. II-3 Lemma 3.2(i)) — product of injective spaces is injective. -/
theorem th7 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : isTopStructYielding J) (hne : isNonEmptyTopYielding J)
    (hinj : ∀ i, i ∈ I → isInjective (topAt J i)) :
    isInjective (productTop I J) := by
  have hPne := productTop_nonempty hJ hTop hne
  have hC := Carrier_isManySortedSet hJ hTop
  intro X Y hXne hX hYne hY hSub f hf hfc
  have hdomf : RELAT_1.dom f = X.carrier := hf.2.1 hPne
  -- For each i ∈ I, extend proj(J, i) * f to g_i : Y → J.i
  have hex : ∀ i, i ∈ I → ∃ gi, FUNCT_2.isFunctionOf gi Y.carrier (topAt J i).carrier ∧
      PRE_TOPC.isContinuous Y (topAt J i) gi ∧
      RELAT_1.restrict gi X.carrier = RELAT_1.comp f (projTop I J i) := by
    intro i hi
    have hpi := projTop_isFunctionOf hJ hTop hi
    have hfi : FUNCT_2.isFunctionOf (RELAT_1.comp f (projTop I J i)) X.carrier (topAt J i).carrier :=
      ⟨⟨FUNCT_1.comp_isFunction hf.1.1 hpi.1.1, RELSET_1.comp_isRelationOf hf.1.2 hpi.1.2⟩,
       FUNCT_2.th13 hf.1.2 hf.2 hpi.1.2 hpi.2 (fun h => False.elim (hPne h))⟩
    have hfic : PRE_TOPC.isContinuous X (topAt J i) (RELAT_1.comp f (projTop I J i)) :=
      (th6 hX hJ hTop hne hf).mp hfc i hi
    exact hinj i hi X Y hXne hX hYne hY hSub _ hfi hfic
  let gAt : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    open Classical in
    if h : i ∈ I then Classical.choose (hex i h) else (∅ : TarskiSet.{u})
  have hgAt_spec : ∀ i (hi : i ∈ I),
      FUNCT_2.isFunctionOf (gAt i) Y.carrier (topAt J i).carrier ∧
      PRE_TOPC.isContinuous Y (topAt J i) (gAt i) ∧
      RELAT_1.restrict (gAt i) X.carrier = RELAT_1.comp f (projTop I J i) := by
    intro i hi; simp only [gAt, dite_eq_left hi]; exact Classical.choose_spec (hex i hi)
  let g := PBOOLE.msLambda Y.carrier (fun y => PBOOLE.msLambda I (fun i => FUNCT_1.apply (gAt i) y))
  have hg_ms := PBOOLE.msLambda_isManySortedSet Y.carrier
    (fun y => PBOOLE.msLambda I (fun i => FUNCT_1.apply (gAt i) y))
  have hg_val : ∀ y, y ∈ Y.carrier → FUNCT_1.apply g y ∈ (productTop I J).carrier := by
    intro y hy
    have heq : FUNCT_1.apply g y = PBOOLE.msLambda I (fun i => FUNCT_1.apply (gAt i) y) :=
      PBOOLE.msLambda_apply _ hy
    rw [heq]
    have hms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply (gAt i) y)
    refine (CARD_3.def5 hC.1 _).mpr ⟨_, hms.1, rfl, by rw [hms.2, hC.2], fun i hi => ?_⟩
    rw [hC.2] at hi
    rw [PBOOLE.msLambda_apply _ hi, Carrier_apply_topAt hJ hTop hi]
    exact funcOf_apply_mem (hgAt_spec i hi).1 (topAt_nonempty hJ hTop hne hi) hy
  have hg_fn : FUNCT_2.isFunctionOf g Y.carrier (productTop I J).carrier := by
    refine ⟨⟨hg_ms.1, fun p hp => ?_⟩, fun _ => hg_ms.2, fun h0 => False.elim (hPne h0)⟩
    obtain ⟨y, z, rfl⟩ := hg_ms.1.1 p hp
    have hydom : y ∈ RELAT_1.dom g := (RELAT_1.dom_iff g y).mpr ⟨z, hp⟩
    have hyY : y ∈ Y.carrier := hg_ms.2 ▸ hydom
    have hz : z = FUNCT_1.apply g y := hg_ms.1.2 y z _ hp (FUNCT_1.def2.1 hydom)
    rw [hz]; exact ZFMISC_1.th87.mpr ⟨hyY, hg_val y hyY⟩
  have hcomp_eq : ∀ i, i ∈ I → RELAT_1.comp g (projTop I J i) = gAt i := by
    intro i hi
    have hpi := projTop_isFunctionOf hJ hTop hi
    have hgi := (hgAt_spec i hi).1
    have hne_i := topAt_nonempty hJ hTop hne hi
    have hcf : FUNCT_2.isFunctionOf (RELAT_1.comp g (projTop I J i)) Y.carrier (topAt J i).carrier :=
      ⟨⟨FUNCT_1.comp_isFunction hg_fn.1.1 hpi.1.1, RELSET_1.comp_isRelationOf hg_fn.1.2 hpi.1.2⟩,
       FUNCT_2.th13 hg_fn.1.2 hg_fn.2 hpi.1.2 hpi.2 (fun h => False.elim (hPne h))⟩
    refine FUNCT_1.th2 hcf.1.1 hgi.1.1 ((hcf.2.1 hne_i).trans (hgi.2.1 hne_i).symm) fun y hy => ?_
    have hyY : y ∈ Y.carrier := (hcf.2.1 hne_i) ▸ hy
    have hgyP : FUNCT_1.apply g y ∈ (productTop I J).carrier := hg_val y hyY
    have hdef := CARD_3.def16 (PRALG_1.Carrier I J) i
    rw [FUNCT_1.th13 hg_fn.1.1.2 hpi.1.1.2 (hg_ms.2.symm ▸ hyY)]
    change FUNCT_1.apply (CARD_3.proj (PRALG_1.Carrier I J) i) (FUNCT_1.apply g y) = _
    rw [hdef.2 _ (hdef.1.symm ▸ hgyP), PBOOLE.msLambda_apply _ hyY, PBOOLE.msLambda_apply _ hi]
  refine ⟨g, hg_fn, (th6 hY hJ hTop hne hg_fn).mpr (fun i hi => by
    rw [hcomp_eq i hi]; exact (hgAt_spec i hi).2.1), ?_⟩
  have hres_fn : FUNCT_1.isFunction (RELAT_1.restrict g X.carrier) := FUNCT_1.restrict_isFunction hg_ms.1
  have hres_dom : RELAT_1.dom (RELAT_1.restrict g X.carrier) = X.carrier := by
    rw [RELAT_1.th61, hg_ms.2]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hSub.1
  refine FUNCT_1.th2 hres_fn hf.1.1 (hres_dom.trans hdomf.symm) fun x hx => ?_
  have hxX : x ∈ X.carrier := hres_dom ▸ hx
  have hxY : x ∈ Y.carrier := hSub.1 x hxX
  rw [FUNCT_1.th49 hg_ms.1.2 hxX]
  have hgxP : FUNCT_1.apply g x ∈ (productTop I J).carrier := hg_val x hxY
  have hfxP : FUNCT_1.apply f x ∈ (productTop I J).carrier := funcOf_apply_mem hf hPne hxX
  have ⟨hgxfn, hgxdom⟩ := productTop_constitutedFunctions hJ hTop hgxP
  have ⟨hfxfn, hfxdom⟩ := productTop_constitutedFunctions hJ hTop hfxP
  refine FUNCT_1.th2 hgxfn hfxfn (hgxdom.trans hfxdom.symm) fun i hi => ?_
  have hiI : i ∈ I := hgxdom ▸ hi
  rw [PBOOLE.msLambda_apply _ hxY, PBOOLE.msLambda_apply _ hiI]
  have hgi := (hgAt_spec i hiI).1
  have hreq := (hgAt_spec i hiI).2.2
  have h1 : FUNCT_1.apply (RELAT_1.restrict (gAt i) X.carrier) x = FUNCT_1.apply (gAt i) x :=
    FUNCT_1.th49 hgi.1.1.2 hxX
  rw [← h1, hreq, FUNCT_1.th13 hf.1.1.2 (projTop_isFunctionOf hJ hTop hiI).1.1.2 (hdomf.symm ▸ hxX)]
  have hdef := CARD_3.def16 (PRALG_1.Carrier I J) i
  change FUNCT_1.apply (CARD_3.proj (PRALG_1.Carrier I J) i) (FUNCT_1.apply f x) = _
  exact hdef.2 _ (hdef.1.symm ▸ hfxP)

/-- `WAYBEL18:8` (Gierz et al. II-3 Lemma 3.2(ii)) — a retract of an injective space is injective. -/
theorem th8 {T S : TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT : PRE_TOPC.isTopSpace T) (hTinj : isInjective T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSub : PRE_TOPC.isSubSpace S T)
    (hret : BORSUK_1.isRetractOf S T) :
    isInjective S := by
  obtain ⟨r, hr_fn, hr_cont, hr_ret⟩ := hret
  intro X Y hXne hX hYne hY hXY f hf hfc
  have hfT : FUNCT_2.isFunctionOf f X.carrier T.carrier :=
    ⟨⟨hf.1.1, fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X.carrier S.carrier p).mp (hf.1.2 p hp)
      exact ZFMISC_1.th87.mpr ⟨ha, hSub.1 b hb⟩⟩,
     fun _ => hf.2.1 hSne, fun h0 => False.elim (hTne h0)⟩
  have hfcT : PRE_TOPC.isContinuous X T f := by
    rw [TOPS_2.th43 hfT (fun h => False.elim (hTne h))]
    intro Q hQ hQo
    have hQS : Q ∩ S.carrier ⊆ S.carrier := fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
    have hQSo : PRE_TOPC.isOpen S (Q ∩ S.carrier) := (hSub.2 _ hQS).mpr ⟨Q, hQ, hQo, rfl⟩
    have hinv_eq : RELAT_1.invimage f Q = RELAT_1.invimage f (Q ∩ S.carrier) := by
      apply TARSKI.th1; intro x
      rw [invimage_iff_apply hf.1.1, invimage_iff_apply hf.1.1, XBOOLE_0.def4]
      constructor
      · rintro ⟨hxdom, hfxQ⟩
        have hxX : x ∈ X.carrier := (hf.2.1 hSne) ▸ hxdom
        exact ⟨hxdom, hfxQ, funcOf_apply_mem hf hSne hxX⟩
      · rintro ⟨hxdom, hfxQ, _⟩; exact ⟨hxdom, hfxQ⟩
    rw [hinv_eq]
    exact (TOPS_2.th43 hf (fun h => False.elim (hSne h))).mp hfc _ hQS hQSo
  obtain ⟨g, hg_fn, hg_cont, hg_res⟩ := hTinj X Y hXne hX hYne hY hXY f hfT hfcT
  have hrg_fn : FUNCT_2.isFunctionOf (RELAT_1.comp g r) Y.carrier S.carrier :=
    ⟨⟨FUNCT_1.comp_isFunction hg_fn.1.1 hr_fn.1.1, RELSET_1.comp_isRelationOf hg_fn.1.2 hr_fn.1.2⟩,
     FUNCT_2.th13 hg_fn.1.2 hg_fn.2 hr_fn.1.2 hr_fn.2 (fun h => False.elim (hTne h))⟩
  have hrg_cont : PRE_TOPC.isContinuous Y S (RELAT_1.comp g r) :=
    TOPS_2.th46 hTne hg_fn hr_fn hg_cont hr_cont
  refine ⟨RELAT_1.comp g r, hrg_fn, hrg_cont, ?_⟩
  have hres_fn : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.comp g r) X.carrier) := FUNCT_1.restrict_isFunction hrg_fn.1.1
  have hres_dom : RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp g r) X.carrier) = X.carrier := by
    rw [RELAT_1.th61, hrg_fn.2.1 hSne]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hXY.1
  refine FUNCT_1.th2 hres_fn hf.1.1 (hres_dom.trans (hf.2.1 hSne).symm) fun x hx => ?_
  have hxX : x ∈ X.carrier := hres_dom ▸ hx
  have hxY : x ∈ Y.carrier := hXY.1 x hxX
  rw [FUNCT_1.th49 hrg_fn.1.1.2 hxX, FUNCT_1.th13 hg_fn.1.1.2 hr_fn.1.1.2 ((hg_fn.2.1 hTne).symm ▸ hxY)]
  have hgx : FUNCT_1.apply g x = FUNCT_1.apply f x := by
    rw [← FUNCT_1.th49 hg_fn.1.1.2 hxX, hg_res]
  rw [hgx]
  exact hr_ret _ (funcOf_apply_mem hf hSne hxX)

/-- `WAYBEL18:def 6` (`Def6`) — `Image f = Y | (rng f)`. -/
noncomputable def Image (Y : TopStruct.{u}) (f : TarskiSet.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop Y (RELAT_1.rng f)

/-- Registration: `Image f` is non-empty when `X` and `Y` are non-empty. -/
theorem Image_nonempty {X : STRUCT_0.OneSorted.{u}} {Y : TopStruct.{u}} {f : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    (Image Y f).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
  intro h0
  have hmem : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (hf.2.1 hYne).symm ▸ hx, rfl⟩
  change RELAT_1.rng f = ∅ at h0
  rw [h0] at hmem; exact not_mem_empty _ hmem

/-- `WAYBEL18:9` (`Th9`) — `the carrier of Image f = rng f`. -/
theorem th9 (Y : TopStruct.{u}) (f : TarskiSet.{u}) :
    (Image Y f).carrier = RELAT_1.rng f :=
  rfl

/-- `WAYBEL18:def 7` (`Def7`) — `corestr f = f`, viewed as a function `X → Image Y f`. -/
def corestr (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem corestr_isFunctionOf {X : STRUCT_0.OneSorted.{u}} {Y : TopStruct.{u}} {f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    FUNCT_2.isFunctionOf (corestr f) X.carrier (Image Y f).carrier := by
  refine ⟨⟨hf.1.1, fun p hp => ?_⟩, fun _ => hf.2.1 hYne, fun h0 => ?_⟩
  · obtain ⟨x, y, rfl⟩ := hf.1.1.1 p hp
    have hx : x ∈ X.carrier := (hf.2.1 hYne) ▸ ((RELAT_1.dom_iff f x).mpr ⟨y, hp⟩)
    have hy : y ∈ RELAT_1.rng f := (XTUPLE_0.def5 f y).mpr ⟨x, hp⟩
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  · apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := hf.1.1.1 p hp
      have hy : y ∈ RELAT_1.rng f := (XTUPLE_0.def5 f y).mpr ⟨x, hp⟩
      change RELAT_1.rng f = ∅ at h0
      rw [h0] at hy; exact False.elim (not_mem_empty y hy)
    · intro hp; exact False.elim (not_mem_empty p hp)

/-- `WAYBEL18:10` (`Th10`) — if `f` is continuous, then `corestr f` is continuous. -/
theorem th10 {X Y : TopStruct.{u}} {f : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) (hfc : PRE_TOPC.isContinuous X Y f) :
    PRE_TOPC.isContinuous X (Image Y f) (corestr f) := by
  have hcf := corestr_isFunctionOf (X := X.toOneSorted) hYne hf
  have hIne := Image_nonempty (X := X.toOneSorted) hXne hYne hf
  rw [TOPS_2.th43 hcf (fun h => False.elim (hIne h))]
  intro P hP hPo
  obtain ⟨_, Q, hQ, hQo, rfl⟩ := (AXIOMS.sep_iff _ _ P).mp hPo
  have hinv : RELAT_1.invimage (corestr f) (Q ∩ RELAT_1.rng f) = RELAT_1.invimage f Q := by
    apply TARSKI.th1; intro x
    rw [corestr, invimage_iff_apply hf.1.1, invimage_iff_apply hf.1.1, XBOOLE_0.def4]
    constructor
    · rintro ⟨hx, hfxQ, _⟩; exact ⟨hx, hfxQ⟩
    · rintro ⟨hx, hfxQ⟩; exact ⟨hx, hfxQ, (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hx, rfl⟩⟩
  rw [hinv]
  exact (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc Q hQ hQo

/-- Registration: `corestr f` is onto `Image Y f`. -/
theorem corestr_onto (Y : TopStruct.{u}) (f : TarskiSet.{u}) :
    RELAT_1.rng (corestr f) = (Image Y f).carrier :=
  rfl

/-- `WAYBEL18:def 8` (`Def8`) — `X is_Retract_of Y`. -/
def isRetractOf (X Y : TopStruct.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f Y.carrier Y.carrier ∧
    PRE_TOPC.isContinuous Y Y f ∧
    RELAT_1.comp f f = f ∧
    T_0TOPSP.areHomeomorphic (Image Y f) X

/-- `WAYBEL18:11` (`Th11`, Gierz et al. II-3 Lemma 3.2(iii)) —
if `T` is injective and `corestr f : T → Image S f` is a homeomorphism, then `T is_Retract_of S`. -/
theorem th11 {T S : TopStruct.{u}} {f : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT : PRE_TOPC.isTopSpace T) (hTinj : isInjective T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS : PRE_TOPC.isTopSpace S)
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hhom : TOPS_2.isHomeomorphism T (Image S f) (corestr f)) :
    isRetractOf T S := by
  have hIne : (Image S f).carrier ≠ (∅ : TarskiSet.{u}) := Image_nonempty (X := T.toOneSorted) hTne hSne hf
  have hSub : PRE_TOPC.isSubSpace (Image S f) S :=
    ⟨fun y hy => by
      obtain ⟨x, hx⟩ := (XTUPLE_0.def5 f y).mp hy
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hx)).2,
     fun P hP => by
      change P ∈ AXIOMS.sep _ _ ↔ _; rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ P).mpr hP, h⟩⟩⟩
  have hI_top : PRE_TOPC.isTopSpace (Image S f) := by
    refine ⟨(hSub.2 _ (fun _ h => h)).mpr ⟨S.carrier, fun _ h => h, hS.1, (XBOOLE_1.th28 hSub.1).symm.trans (XBOOLE_0.inter_comm _ _)⟩, ?_, ?_⟩
    · intro a ha hasub
      have hUsub : TARSKI.union a ⊆ (Image S f).carrier := fun x hx => by
        obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hx
        exact (ZFMISC_1.def1 _ u).mp (ha u hua) x hxu
      let W := AXIOMS.sep (ZFMISC_1.bool S.carrier) (fun Q => Q ∈ S.topology ∧ Q ∩ (Image S f).carrier ∈ a)
      have hWF : W ⊆ ZFMISC_1.bool S.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
      have hWo : W ⊆ S.topology := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).2.1
      have hUWsub : TARSKI.union W ⊆ S.carrier := fun x hx => by
        obtain ⟨Q, hxQ, hQW⟩ := (TARSKI.def4 W x).mp hx
        exact (ZFMISC_1.def1 _ Q).mp (hWF Q hQW) x hxQ
      refine (hSub.2 _ hUsub).mpr ⟨TARSKI.union W, hUWsub, hS.2.1 W hWF hWo, ?_⟩
      apply TARSKI.th1; intro x
      rw [TARSKI.def4, XBOOLE_0.def4, TARSKI.def4]
      constructor
      · rintro ⟨u, hxu, hua⟩
        have huSub := (ZFMISC_1.def1 _ u).mp (ha u hua)
        obtain ⟨Q, hQ, hQo, rfl⟩ := (hSub.2 u huSub).mp (hasub u hua)
        have ⟨hxQ, hxI⟩ := (XBOOLE_0.def4 Q _ x).mp hxu
        exact ⟨⟨Q, hxQ, (AXIOMS.sep_iff _ _ Q).mpr ⟨(ZFMISC_1.def1 _ Q).mpr hQ, hQo, hua⟩⟩, hxI⟩
      · rintro ⟨⟨Q, hxQ, hQW⟩, hxI⟩
        have hQa := ((AXIOMS.sep_iff _ _ Q).mp hQW).2.2
        exact ⟨Q ∩ (Image S f).carrier, (XBOOLE_0.def4 Q _ x).mpr ⟨hxQ, hxI⟩, hQa⟩
    · intro a b ha hb hao hbo
      obtain ⟨Qa, hQa, hQao, rfl⟩ := (hSub.2 a ha).mp hao
      obtain ⟨Qb, hQb, hQbo, rfl⟩ := (hSub.2 b hb).mp hbo
      have hQab : Qa ∩ Qb ⊆ S.carrier := fun x hx => hQa x ((XBOOLE_0.def4 Qa Qb x).mp hx).1
      have hab : (Qa ∩ (Image S f).carrier) ∩ (Qb ∩ (Image S f).carrier) ⊆ (Image S f).carrier :=
        fun x hx => ((XBOOLE_0.def4 _ _ x).mp ((XBOOLE_0.def4 _ _ x).mp hx).1).2
      refine (hSub.2 _ hab).mpr ⟨Qa ∩ Qb, hQab, hS.2.2 Qa Qb hQa hQb hQao hQbo, ?_⟩
      apply TARSKI.th1; intro x
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
  have hinv_hom : TOPS_2.isHomeomorphism (Image S f) T (FUNCT_1.inv f) :=
    TOPS_2.th56 hhom
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) (Image S f).carrier T.carrier := hinv_hom.1
  have hinv_cont : PRE_TOPC.isContinuous (Image S f) T (FUNCT_1.inv f) := hinv_hom.2.2.2.2.1
  obtain ⟨g, hg_fn, hg_cont, hg_res⟩ :=
    hTinj (Image S f) S hIne hI_top hSne hS hSub (FUNCT_1.inv f) hinv_fn hinv_cont
  have hf_cont_S : PRE_TOPC.isContinuous T S f := by
    rw [TOPS_2.th43 hf (fun h => False.elim (hSne h))]
    intro Q hQ hQo
    have hQS : Q ∩ RELAT_1.rng f ⊆ (Image S f).carrier := fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
    have hQSo : PRE_TOPC.isOpen (Image S f) (Q ∩ RELAT_1.rng f) := (hSub.2 _ hQS).mpr ⟨Q, hQ, hQo, rfl⟩
    have hinv_eq : RELAT_1.invimage f Q = RELAT_1.invimage (corestr f) (Q ∩ RELAT_1.rng f) := by
      apply TARSKI.th1; intro x
      rw [corestr, invimage_iff_apply hf.1.1, invimage_iff_apply hf.1.1, XBOOLE_0.def4]
      exact ⟨fun ⟨hx, hQ⟩ => ⟨hx, hQ, (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hx, rfl⟩⟩,
             fun ⟨hx, hQ, _⟩ => ⟨hx, hQ⟩⟩
    rw [hinv_eq]
    exact (TOPS_2.th43 hhom.1 (fun h => False.elim (hIne h))).mp hhom.2.2.2.2.1 _ hQS hQSo
  let r := RELAT_1.comp g f
  have hr_fn : FUNCT_2.isFunctionOf r S.carrier S.carrier :=
    ⟨⟨FUNCT_1.comp_isFunction hg_fn.1.1 hf.1.1, RELSET_1.comp_isRelationOf hg_fn.1.2 hf.1.2⟩,
     FUNCT_2.th13 hg_fn.1.2 hg_fn.2 hf.1.2 hf.2 (fun h => False.elim (hTne h))⟩
  have hr_cont : PRE_TOPC.isContinuous S S r := TOPS_2.th46 hTne hg_fn hf hg_cont hf_cont_S
  have hgf_id : ∀ t, t ∈ T.carrier → FUNCT_1.apply g (FUNCT_1.apply f t) = t := by
    intro t ht
    have hft : FUNCT_1.apply f t ∈ (Image S f).carrier :=
      (FUNCT_1.def3 hf.1.1.2).mpr ⟨t, (hf.2.1 hSne).symm ▸ ht, rfl⟩
    rw [← FUNCT_1.th49 hg_fn.1.1.2 hft, hg_res]
    exact (FUNCT_1.th34 hf.1.1 hhom.2.2.2.1 ((hf.2.1 hSne).symm ▸ ht)).1
  have hrr : RELAT_1.comp r r = r := by
    have hrr_fn : FUNCT_2.isFunctionOf (RELAT_1.comp r r) S.carrier S.carrier :=
      ⟨⟨FUNCT_1.comp_isFunction hr_fn.1.1 hr_fn.1.1, RELSET_1.comp_isRelationOf hr_fn.1.2 hr_fn.1.2⟩,
       FUNCT_2.th13 hr_fn.1.2 hr_fn.2 hr_fn.1.2 hr_fn.2 (fun h => False.elim (hSne h))⟩
    refine FUNCT_1.th2 hrr_fn.1.1 hr_fn.1.1 ((hrr_fn.2.1 hSne).trans (hr_fn.2.1 hSne).symm) fun y hy => ?_
    have hyS : y ∈ S.carrier := (hrr_fn.2.1 hSne) ▸ hy
    have hgyT : FUNCT_1.apply g y ∈ T.carrier := funcOf_apply_mem hg_fn hTne hyS
    have hryS : FUNCT_1.apply r y ∈ S.carrier := funcOf_apply_mem hr_fn hSne hyS
    rw [FUNCT_1.th13 hr_fn.1.1.2 hr_fn.1.1.2 ((hr_fn.2.1 hSne).symm ▸ hyS)]
    change FUNCT_1.apply (RELAT_1.comp g f) (FUNCT_1.apply (RELAT_1.comp g f) y) =
      FUNCT_1.apply (RELAT_1.comp g f) y
    rw [FUNCT_1.th13 hg_fn.1.1.2 hf.1.1.2 ((hg_fn.2.1 hTne).symm ▸ hryS),
        FUNCT_1.th13 hg_fn.1.1.2 hf.1.1.2 ((hg_fn.2.1 hTne).symm ▸ hyS),
        hgf_id _ hgyT]
  have hrng : RELAT_1.rng r = RELAT_1.rng f := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def3 hr_fn.1.1.2, FUNCT_1.def3 hf.1.1.2]
    constructor
    · rintro ⟨s, hsdom, rfl⟩
      have hsS : s ∈ S.carrier := (hr_fn.2.1 hSne) ▸ hsdom
      have hgsT : FUNCT_1.apply g s ∈ T.carrier := funcOf_apply_mem hg_fn hTne hsS
      exact ⟨FUNCT_1.apply g s, (hf.2.1 hSne).symm ▸ hgsT,
        FUNCT_1.th13 hg_fn.1.1.2 hf.1.1.2 ((hg_fn.2.1 hTne).symm ▸ hsS)⟩
    · rintro ⟨t, htdom, rfl⟩
      have htT : t ∈ T.carrier := (hf.2.1 hSne) ▸ htdom
      have hftS : FUNCT_1.apply f t ∈ S.carrier := funcOf_apply_mem hf hSne htT
      refine ⟨FUNCT_1.apply f t, (hr_fn.2.1 hSne).symm ▸ hftS, ?_⟩
      change FUNCT_1.apply f t = FUNCT_1.apply (RELAT_1.comp g f) (FUNCT_1.apply f t)
      rw [FUNCT_1.th13 hg_fn.1.1.2 hf.1.1.2 ((hg_fn.2.1 hTne).symm ▸ hftS), hgf_id t htT]
  refine ⟨r, hr_fn, hr_cont, hrr, ?_⟩
  have hIm : Image S r = Image S f := by unfold Image; rw [hrng]
  rw [hIm]
  exact ⟨FUNCT_1.inv f, hinv_hom⟩

/-- Set-theoretic numerals `0 = ∅` and `1 = {∅}`. -/
noncomputable abbrev zero0 : TarskiSet.{u} := (∅ : TarskiSet.{u})
noncomputable abbrev one1 : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})

private theorem zero0_ne_one1 : (zero0.{u}) ≠ one1.{u} := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ one1.{u} := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [← h] at hm; exact not_mem_empty (∅ : TarskiSet.{u}) hm

/-- `WAYBEL18:def 9` (`Def9`) — `Sierpinski_Space`: carrier `{0, 1}`, topology `{∅, {1}, {0, 1}}`. -/
noncomputable def Sierpinski_Space : TopStruct.{u} where
  carrier := TARSKI.upair zero0 one1
  topology := TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton one1) ∪
    TARSKI.singleton (TARSKI.upair zero0 one1)
  topology_family := by
    intro A hA
    apply (ZFMISC_1.def1 _ A).mpr
    rcases (XBOOLE_0.def3 _ _ A).mp hA with h1 | h2
    · rcases (TARSKI.def2 _ _ A).mp h1 with rfl | rfl
      · exact fun x hx => False.elim (not_mem_empty x hx)
      · exact fun x hx => (TARSKI.def2 zero0 one1 x).mpr (Or.inr ((TARSKI.def1 one1 x).mp hx))
    · rw [(TARSKI.def1 _ A).mp h2]

theorem def9 :
    (Sierpinski_Space.{u}).carrier = TARSKI.upair zero0 one1 ∧
    (Sierpinski_Space.{u}).topology =
      TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton one1) ∪
      TARSKI.singleton (TARSKI.upair zero0 one1) :=
  ⟨rfl, rfl⟩

/-- Registration: `Sierpinski_Space` is non-empty. -/
theorem Sierpinski_Space_nonempty : (Sierpinski_Space.{u}).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  not_mem_empty zero0 (h0 ▸ show zero0 ∈ (Sierpinski_Space.{u}).carrier from (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl))

private theorem mem_Sierpinski_topology {A : TarskiSet.{u}} :
    A ∈ (Sierpinski_Space.{u}).topology ↔
      A = (∅ : TarskiSet.{u}) ∨ A = TARSKI.singleton one1 ∨ A = TARSKI.upair zero0 one1 := by
  change A ∈ _ ∪ _ ↔ _
  rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1]
  exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3)),
         fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr)⟩

/-- Registration: `Sierpinski_Space` is `TopSpace-like`. -/
theorem Sierpinski_Space_isTopSpace : PRE_TOPC.isTopSpace (Sierpinski_Space.{u}) := by
  refine ⟨show (Sierpinski_Space.{u}).carrier ∈ (Sierpinski_Space.{u}).topology from mem_Sierpinski_topology.mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · intro a _ hasub
    by_cases h0 : zero0.{u} ∈ TARSKI.union a
    · apply mem_Sierpinski_topology.mpr; right; right
      apply TARSKI.th1; intro x
      constructor
      · intro hx
        obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hx
        exact (ZFMISC_1.def1 _ u).mp ((Sierpinski_Space.{u}).topology_family u (hasub u hua)) x hxu
      · intro hx
        obtain ⟨u, h0u, hua⟩ := (TARSKI.def4 a zero0).mp h0
        rcases mem_Sierpinski_topology.mp (hasub u hua) with rfl | rfl | rfl
        · exact False.elim (not_mem_empty _ h0u)
        · exact False.elim (zero0_ne_one1 ((TARSKI.def1 one1 zero0).mp h0u))
        · exact (TARSKI.def4 a x).mpr ⟨_, hx, hua⟩
    · by_cases h1 : one1.{u} ∈ TARSKI.union a
      · apply mem_Sierpinski_topology.mpr; right; left
        apply TARSKI.th1; intro x
        rw [TARSKI.def1]
        constructor
        · intro hx
          obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hx
          have hxC := (ZFMISC_1.def1 _ u).mp ((Sierpinski_Space.{u}).topology_family u (hasub u hua)) x hxu
          rcases (TARSKI.def2 zero0 one1 x).mp hxC with rfl | rfl
          · exact False.elim (h0 hx)
          · rfl
        · rintro rfl; exact h1
      · apply mem_Sierpinski_topology.mpr; left
        apply TARSKI.th1; intro x
        constructor
        · intro hx
          obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hx
          have hxC := (ZFMISC_1.def1 _ u).mp ((Sierpinski_Space.{u}).topology_family u (hasub u hua)) x hxu
          rcases (TARSKI.def2 zero0 one1 x).mp hxC with rfl | rfl
          · exact False.elim (h0 hx)
          · exact False.elim (h1 hx)
        · intro hx; exact False.elim (not_mem_empty x hx)
  · intro a b _ _ ha hb
    rcases mem_Sierpinski_topology.mp ha with rfl | rfl | rfl
    · rw [XBOOLE_1.th28 XBOOLE_1.th2]; exact mem_Sierpinski_topology.mpr (Or.inl rfl)
    · rcases mem_Sierpinski_topology.mp hb with rfl | rfl | rfl
      · rw [XBOOLE_0.inter_comm, XBOOLE_1.th28 XBOOLE_1.th2]; exact mem_Sierpinski_topology.mpr (Or.inl rfl)
      · rw [XBOOLE_1.th28 (fun _ h => h)]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
      · have hsub : TARSKI.singleton one1.{u} ⊆ TARSKI.upair zero0 one1 :=
          fun x hx => (TARSKI.def2 zero0 one1 x).mpr (Or.inr ((TARSKI.def1 one1 x).mp hx))
        rw [XBOOLE_1.th28 hsub]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
    · rcases mem_Sierpinski_topology.mp hb with rfl | rfl | rfl
      · rw [XBOOLE_0.inter_comm, XBOOLE_1.th28 XBOOLE_1.th2]; exact mem_Sierpinski_topology.mpr (Or.inl rfl)
      · have hsub : TARSKI.singleton one1.{u} ⊆ TARSKI.upair zero0 one1 :=
          fun x hx => (TARSKI.def2 zero0 one1 x).mpr (Or.inr ((TARSKI.def1 one1 x).mp hx))
        rw [XBOOLE_0.inter_comm, XBOOLE_1.th28 hsub]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
      · rw [XBOOLE_1.th28 (fun _ h => h)]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inr rfl))

/-- `WAYBEL18:Lm1` & Registration: `Sierpinski_Space` is `T_0`. -/
theorem lm1 : PRE_TOPC.isT0 (Sierpinski_Space.{u}) := by
  intro x y hx hy hall
  have hS_not_empty : ¬ XBOOLE_0.isEmpty (Sierpinski_Space.{u}).carrier := fun h =>
    Sierpinski_Space_nonempty ((XBOOLE_0.def1 _).mp h |> fun hn =>
      TARSKI.th1 (fun z => ⟨fun hz => False.elim (hn ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩))
  have hxC : x ∈ TARSKI.upair zero0 one1 := hx.elim (fun h => False.elim (hS_not_empty h.1)) (fun h => h.2)
  have hyC : y ∈ TARSKI.upair zero0 one1 := hy.elim (fun h => False.elim (hS_not_empty h.1)) (fun h => h.2)
  have h1sub : TARSKI.singleton one1.{u} ⊆ (Sierpinski_Space.{u}).carrier :=
    fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
  have h1open : PRE_TOPC.isOpen (Sierpinski_Space.{u}) (TARSKI.singleton one1) :=
    mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
  have hiff := hall (TARSKI.singleton one1) h1sub h1open
  rcases (TARSKI.def2 zero0 one1 x).mp hxC with rfl | rfl <;>
  rcases (TARSKI.def2 zero0 one1 y).mp hyC with rfl | rfl
  · rfl
  · exact False.elim (zero0_ne_one1 ((TARSKI.def1 one1 zero0).mp (hiff.mpr ((TARSKI.def1 one1 one1).mpr rfl))))
  · exact False.elim (zero0_ne_one1 ((TARSKI.def1 one1 zero0).mp (hiff.mp ((TARSKI.def1 one1 one1).mpr rfl))))
  · rfl

/-- Registration: `Sierpinski_Space` is `T_0`. -/
theorem Sierpinski_Space_isT0 : PRE_TOPC.isT0 (Sierpinski_Space.{u}) := lm1

/-- Registration (Gierz et al. II-3 Lemma 3.3): `Sierpinski_Space` is injective. -/
theorem Sierpinski_Space_isInjective : isInjective (Sierpinski_Space.{u}) := by
  intro X Y _ _ _ hY hSub f hf hfc
  have hSne := Sierpinski_Space_nonempty.{u}
  have h1sub : TARSKI.singleton one1.{u} ⊆ (Sierpinski_Space.{u}).carrier :=
    fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
  have h1open : PRE_TOPC.isOpen (Sierpinski_Space.{u}) (TARSKI.singleton one1) :=
    mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
  have hUopen : PRE_TOPC.isOpen X (RELAT_1.invimage f (TARSKI.singleton one1)) :=
    (TOPS_2.th43 hf (fun h => False.elim (hSne h))).mp hfc _ h1sub h1open
  have hUsub : RELAT_1.invimage f (TARSKI.singleton one1) ⊆ X.carrier :=
    fun x hx => (hf.2.1 hSne) ▸ ((invimage_iff_apply hf.1.1).mp hx).1
  obtain ⟨Q, _, hQo, hUQ⟩ := (hSub.2 _ hUsub).mp hUopen
  let g := PBOOLE.msLambda Y.carrier (fun y => open Classical in if y ∈ Q then one1 else zero0)
  have hg_ms := PBOOLE.msLambda_isManySortedSet Y.carrier
    (fun y => open Classical in if y ∈ Q then one1 else zero0)
  have hg_fn : FUNCT_2.isFunctionOf g Y.carrier (Sierpinski_Space.{u}).carrier := by
    refine ⟨⟨hg_ms.1, fun p hp => ?_⟩, fun _ => hg_ms.2, fun h0 => False.elim (hSne h0)⟩
    obtain ⟨y, z, rfl⟩ := hg_ms.1.1 p hp
    have hydom : y ∈ RELAT_1.dom g := (RELAT_1.dom_iff g y).mpr ⟨z, hp⟩
    have hyY : y ∈ Y.carrier := hg_ms.2 ▸ hydom
    have hz : z = FUNCT_1.apply g y := hg_ms.1.2 y z _ hp (FUNCT_1.def2.1 hydom)
    rw [hz, PBOOLE.msLambda_apply _ hyY]
    by_cases hyQ : y ∈ Q
    · rw [ite_eq_left hyQ]; exact ZFMISC_1.th87.mpr ⟨hyY, show one1 ∈ (Sierpinski_Space.{u}).carrier from (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)⟩
    · rw [ite_eq_right hyQ]; exact ZFMISC_1.th87.mpr ⟨hyY, show zero0 ∈ (Sierpinski_Space.{u}).carrier from (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)⟩
  have hg_cont : PRE_TOPC.isContinuous Y (Sierpinski_Space.{u}) g := by
    rw [TOPS_2.th43 hg_fn (fun h => False.elim (hSne h))]
    intro P _ hPo
    rcases mem_Sierpinski_topology.mp hPo with rfl | rfl | rfl
    · have h0 : RELAT_1.invimage g (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro y; rw [invimage_iff_apply hg_ms.1]
        exact ⟨fun h => False.elim (not_mem_empty _ h.2), fun h => False.elim (not_mem_empty y h)⟩
      rw [h0]; exact PRE_TOPC.th1 hY
    · have hQeq : RELAT_1.invimage g (TARSKI.singleton one1) = Q := by
        apply TARSKI.th1; intro y
        rw [invimage_iff_apply hg_ms.1, hg_ms.2, TARSKI.def1]
        constructor
        · rintro ⟨hyY, hgy⟩
          rw [PBOOLE.msLambda_apply _ hyY] at hgy
          by_cases hyQ : y ∈ Q
          · exact hyQ
          · rw [ite_eq_right hyQ] at hgy; exact False.elim (zero0_ne_one1 hgy)
        · intro hyQ
          have hyY : y ∈ Y.carrier := (ZFMISC_1.def1 _ Q).mp (Y.topology_family Q hQo) y hyQ
          refine ⟨hyY, ?_⟩
          rw [PBOOLE.msLambda_apply _ hyY, ite_eq_left hyQ]
      rw [hQeq]; exact hQo
    · have hYeq : RELAT_1.invimage g (TARSKI.upair zero0 one1) = Y.carrier := by
        apply TARSKI.th1; intro y
        rw [invimage_iff_apply hg_ms.1, hg_ms.2]
        exact ⟨fun h => h.1, fun hyY => ⟨hyY, show FUNCT_1.apply g y ∈ (Sierpinski_Space.{u}).carrier from funcOf_apply_mem hg_fn hSne hyY⟩⟩
      rw [hYeq]; exact hY.1
  refine ⟨g, hg_fn, hg_cont, ?_⟩
  have hres_fn : FUNCT_1.isFunction (RELAT_1.restrict g X.carrier) := FUNCT_1.restrict_isFunction hg_ms.1
  have hres_dom : RELAT_1.dom (RELAT_1.restrict g X.carrier) = X.carrier := by
    rw [RELAT_1.th61, hg_ms.2]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hSub.1
  refine FUNCT_1.th2 hres_fn hf.1.1 (hres_dom.trans (hf.2.1 hSne).symm) fun x hx => ?_
  have hxX : x ∈ X.carrier := hres_dom ▸ hx
  have hxY : x ∈ Y.carrier := hSub.1 x hxX
  rw [FUNCT_1.th49 hg_ms.1.2 hxX, PBOOLE.msLambda_apply _ hxY]
  have hfxC : FUNCT_1.apply f x ∈ TARSKI.upair zero0 one1 := funcOf_apply_mem hf hSne hxX
  by_cases hxQ : x ∈ Q
  · rw [ite_eq_left hxQ]
    have hxU : x ∈ RELAT_1.invimage f (TARSKI.singleton one1) := by
      rw [hUQ]; exact (XBOOLE_0.def4 Q X.carrier x).mpr ⟨hxQ, hxX⟩
    exact ((TARSKI.def1 one1 _).mp ((invimage_iff_apply hf.1.1).mp hxU).2).symm
  · rw [ite_eq_right hxQ]
    rcases (TARSKI.def2 zero0 one1 _).mp hfxC with h0 | h1
    · exact h0.symm
    · exfalso
      have hxU : x ∈ RELAT_1.invimage f (TARSKI.singleton one1) :=
        (invimage_iff_apply hf.1.1).mpr ⟨(hf.2.1 hSne).symm ▸ hxX, (TARSKI.def1 one1 _).mpr h1⟩
      rw [hUQ] at hxU
      exact hxQ ((XBOOLE_0.def4 Q X.carrier x).mp hxU).1


/-! ## Constant Families, Powers of Sierpinski Space, and Main Theorems (Th12–Th19) -/

/-- Registration: `I --> T` is `non-Empty` when `T` is non-empty. -/
theorem mapsTo_nonEmpty_top (I : TarskiSet.{u}) {T : TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    isNonEmptyTopYielding (FUNCOP_1.mapsTo I (encodeTopStruct T)) := by
  intro x hx S hS
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
  rw [(FUNCOP_1.th13 I _).1] at hi
  rw [FUNCOP_1.th7 hi] at hS
  rw [← encodeTopStruct_inj hS]; exact hTne

/-- Registration: `I --> T` is `TopStruct-yielding`. -/
theorem mapsTo_TopStructYielding (I : TarskiSet.{u}) (T : TopStruct.{u}) :
    isTopStructYielding (FUNCOP_1.mapsTo I (encodeTopStruct T)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
  rw [(FUNCOP_1.th13 I _).1] at hi
  exact ⟨T, FUNCOP_1.th7 hi⟩

private theorem mapsTo_relStr_isManySorted (I : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) :
    PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) :=
  ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩

private theorem mapsTo_relStr_yielding (I : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) :
    YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hx
  rw [(FUNCOP_1.th13 I _).1] at hi
  exact ⟨L, FUNCOP_1.th7 hi⟩

private theorem relAt_mapsTo {I i : TarskiSet.{u}} (L : ORDERS_2.RelStr.{u}) (hi : i ∈ I) :
    WAYBEL_3.relAt (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) i = L := by
  have heq : FUNCT_1.apply (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) i = ORDERS_3.encodeRelStr L :=
    FUNCOP_1.th7 hi
  have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) i = ORDERS_3.encodeRelStr R :=
    ⟨L, heq⟩
  unfold WAYBEL_3.relAt; rw [dite_eq_left hex]
  exact ORDERS_3.encodeRelStr_inj ((Classical.choose_spec hex).symm.trans heq)

private theorem Carrier_mapsTo_relStr_ms (I : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) :
    PBOOLE.isManySortedSet I (PRALG_1.Carrier I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
  have h1s : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) := fun k hk => by
    rw [(FUNCOP_1.th13 I _).1] at hk; exact ⟨L.toOneSorted, L.InternalRel, FUNCOP_1.th7 hk⟩
  exact (PRALG_1.def13 (mapsTo_relStr_isManySorted I L) h1s).1

private theorem Carrier_mapsTo_relStr_apply {I i : TarskiSet.{u}} (L : ORDERS_2.RelStr.{u}) (hi : i ∈ I) :
    FUNCT_1.apply (PRALG_1.Carrier I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) i = L.carrier := by
  have hms := mapsTo_relStr_isManySorted I L
  have h1s : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L)) := fun k hk => by
    rw [(FUNCOP_1.th13 I _).1] at hk
    exact ⟨L.toOneSorted, L.InternalRel, FUNCOP_1.th7 hk⟩
  obtain ⟨R, tag, hR, hC⟩ := (PRALG_1.def13 hms h1s).2 i hi
  rw [FUNCOP_1.th7 hi] at hR
  rw [hC]
  exact (XTUPLE_0.th1 hR).1.symm

private theorem prod_mapsTo_le_iff {I : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier)
    (hy : y ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier) :
    ORDERS_2.le (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) x y ↔
      ∀ i, i ∈ I → ORDERS_2.le L (FUNCT_1.apply x i) (FUNCT_1.apply y i) := by
  have hC := Carrier_mapsTo_relStr_ms I L
  rw [YELLOW_1.def4 hx hy]
  constructor
  · rintro ⟨f, g, _, _, rfl, rfl, hall⟩ i hi
    obtain ⟨R, hR, _, _, hle⟩ := hall i hi
    have heq : R = L := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 hi))
    subst heq; exact hle
  · intro hall
    obtain ⟨f, hf, hfx, _, hfapp⟩ := (CARD_3.def5 hC.1 x).mp hx
    obtain ⟨g, hg, hgy, _, hgapp⟩ := (CARD_3.def5 hC.1 y).mp hy
    subst x; subst y
    refine ⟨f, g, hf, hg, rfl, rfl, fun i hi => ⟨L, FUNCOP_1.th7 hi, ?_, ?_, hall i hi⟩⟩
    · have := hfapp i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
    · have := hgapp i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this

/-- Registration: `product (I --> L)` is antisymmetric when `L` is antisymmetric. -/
theorem product_mapsTo_antisymmetric {I : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hLa : ORDERS_2.isAntisymmetric L) :
    ORDERS_2.isAntisymmetric (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
  have hC := Carrier_mapsTo_relStr_ms I L
  intro x y hx hy hxy hyx
  obtain ⟨fx, hfx, hfx_eq, hfxdom, hfxapp⟩ := (CARD_3.def5 hC.1 x).mp hx
  obtain ⟨fy, hfy, hfy_eq, hfydom, hfyapp⟩ := (CARD_3.def5 hC.1 y).mp hy
  subst x; subst y
  refine FUNCT_1.th2 hfx hfy (hfxdom.trans hfydom.symm) fun i hi => ?_
  have hiI : i ∈ I := hC.2 ▸ (hfxdom ▸ hi)
  have hxi : FUNCT_1.apply fx i ∈ L.carrier := by
    have := hfxapp i (hC.2.symm ▸ hiI); rwa [Carrier_mapsTo_relStr_apply L hiI] at this
  have hyi : FUNCT_1.apply fy i ∈ L.carrier := by
    have := hfyapp i (hC.2.symm ▸ hiI); rwa [Carrier_mapsTo_relStr_apply L hiI] at this
  exact hLa _ _ hxi hyi ((prod_mapsTo_le_iff hx hy).mp hxy i hiI) ((prod_mapsTo_le_iff hy hx).mp hyx i hiI)

/-- Registration: `product (I --> L)` is transitive when `L` is transitive. -/
theorem product_mapsTo_transitive {I : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hLt : ORDERS_2.isTransitive L) :
    ORDERS_2.isTransitive (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
  have hC := Carrier_mapsTo_relStr_ms I L
  intro x y z hx hy hz hxy hyz
  refine (prod_mapsTo_le_iff hx hz).mpr fun i hi => ?_
  have hxi : FUNCT_1.apply x i ∈ L.carrier := by
    obtain ⟨f, _, hfeq, _, happ⟩ := (CARD_3.def5 hC.1 x).mp hx
    subst hfeq; have := happ i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
  have hyi : FUNCT_1.apply y i ∈ L.carrier := by
    obtain ⟨f, _, hfeq, _, happ⟩ := (CARD_3.def5 hC.1 y).mp hy
    subst hfeq; have := happ i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
  have hzi : FUNCT_1.apply z i ∈ L.carrier := by
    obtain ⟨f, _, hfeq, _, happ⟩ := (CARD_3.def5 hC.1 z).mp hz
    subst hfeq; have := happ i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
  exact hLt _ _ _ hxi hyi hzi ((prod_mapsTo_le_iff hx hy).mp hxy i hi) ((prod_mapsTo_le_iff hy hz).mp hyz i hi)

/-- Registration: `product (I --> L)` is `with_suprema` and `complete` when `L` is a complete LATTICE. -/
theorem product_mapsTo_withSuprema_complete {I : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLc : LATTICE3.isCompletePoset L) :
    LATTICE3.withSuprema (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) ∧
      LATTICE3.isCompletePoset (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
  have hC := Carrier_mapsTo_relStr_ms I L
  have hcomp : LATTICE3.isCompletePoset (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
    intro X
    let s := PBOOLE.msLambda I (fun i => YELLOW_0.sup (AXIOMS.sep L.carrier (fun a => ∃ f, f ∈ X ∧ f ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier ∧ a = FUNCT_1.apply f i)) L)
    have hs_ms := PBOOLE.msLambda_isManySortedSet I (fun i => YELLOW_0.sup (AXIOMS.sep L.carrier (fun a => ∃ f, f ∈ X ∧ f ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier ∧ a = FUNCT_1.apply f i)) L)
    have hex_i : ∀ i, YELLOW_0.exSupOf (AXIOMS.sep L.carrier (fun a => ∃ f, f ∈ X ∧ f ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier ∧ a = FUNCT_1.apply f i)) L := fun i =>
      (YELLOW_0.th17 hLc hL.2.2.2.2 _).1
    have hs_mem : s ∈ (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier := by
      refine (CARD_3.def5 hC.1 s).mpr ⟨s, hs_ms.1, rfl, by rw [hs_ms.2, hC.2], fun i hi => ?_⟩
      rw [hC.2] at hi
      rw [Carrier_mapsTo_relStr_apply L hi, PBOOLE.msLambda_apply _ hi]
      exact (YELLOW_0.def9 (hex_i i)).1
    refine ⟨s, hs_mem, ?_, ?_⟩
    · intro f hfP hfX
      refine (prod_mapsTo_le_iff hfP hs_mem).mpr fun i hi => ?_
      have hfi : FUNCT_1.apply f i ∈ L.carrier := by
        obtain ⟨g, _, hgeq, _, happ⟩ := (CARD_3.def5 hC.1 f).mp hfP
        subst hgeq; have := happ i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
      rw [PBOOLE.msLambda_apply _ hi]
      exact (YELLOW_0.def9 (hex_i i)).2.1 _ hfi ((AXIOMS.sep_iff _ _ _).mpr ⟨hfi, f, hfX, hfP, rfl⟩)
    · intro b hbP hbub
      refine (prod_mapsTo_le_iff hs_mem hbP).mpr fun i hi => ?_
      have hbi : FUNCT_1.apply b i ∈ L.carrier := by
        obtain ⟨g, _, hgeq, _, happ⟩ := (CARD_3.def5 hC.1 b).mp hbP
        subst hgeq; have := happ i (hC.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply L hi] at this
      rw [PBOOLE.msLambda_apply _ hi]
      refine (YELLOW_0.def9 (hex_i i)).2.2.1 _ hbi fun a _ haS => ?_
      obtain ⟨_, f, hfX, hfP, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp haS
      exact (prod_mapsTo_le_iff hfP hbP).mp (hbub f hfP hfX) i hi
  have hPne : (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hL.1.1
    intro h0
    have hm : FUNCOP_1.mapsTo I x ∈ CARD_3.product (PRALG_1.Carrier I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L))) := by
      refine (CARD_3.def5 hC.1 _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction I x, rfl,
        by rw [(FUNCOP_1.th13 I x).1, hC.2], fun i hi => ?_⟩
      rw [hC.2] at hi; rw [FUNCOP_1.th7 hi, Carrier_mapsTo_relStr_apply L hi]; exact hx
    change CARD_3.product _ = ∅ at h0
    rw [h0] at hm; exact not_mem_empty _ hm
  exact ⟨⟨hPne, fun x y hx hy => by
    obtain ⟨s, hs, hub, hl⟩ := hcomp (TARSKI.upair x y)
    exact ⟨s, hs, hub x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hub y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun c hc hxc hyc => hl c hc (fun z _ hz => (TARSKI.def2 x y z).mp hz |>.elim (· ▸ hxc) (· ▸ hyc))⟩⟩, hcomp⟩

/-- Registration: `product (I --> X)` is algebraic when `X` is an algebraic lower-bounded LATTICE. -/
theorem product_mapsTo_algebraic {I : TarskiSet.{u}} {X : ORDERS_2.RelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hXL : WAYBEL_0.isLATTICE X) (hXlb : YELLOW_0.isLowerBounded X) (hXalg : WAYBEL_8.isAlgebraic X) :
    WAYBEL_8.isAlgebraic (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr X))) := by
  have hne : WAYBEL_3.isNonEmptyYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr X)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
    rw [(FUNCOP_1.th13 I _).1] at hi; rw [FUNCOP_1.th7 hi] at hR
    rw [← ORDERS_3.encodeRelStr_inj hR]; exact hXL.1.1
  have hrefl : WAYBEL_3.isReflexiveYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr X)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
    rw [(FUNCOP_1.th13 I _).1] at hi; rw [FUNCOP_1.th7 hi] at hR
    rw [← ORDERS_3.encodeRelStr_inj hR]; exact hXL.2.2.1
  have h25 := WAYBEL13.th25 hIne (mapsTo_relStr_isManySorted I X) (mapsTo_relStr_yielding I X)
    hne hrefl (fun i hi => by rw [relAt_mapsTo X hi]; exact ⟨hXL, hXlb, hXalg⟩)
  exact h25.2.2

private theorem bool_one1_eq : ZFMISC_1.bool one1.{u} = TARSKI.upair zero0 one1 := by
  apply TARSKI.th1; intro x
  rw [ZFMISC_1.def1, TARSKI.def2]
  constructor
  · intro hx
    by_cases h0 : (∅ : TarskiSet.{u}) ∈ x
    · right; apply TARSKI.th1; intro z
      rw [TARSKI.def1]
      exact ⟨fun hz => (TARSKI.def1 _ z).mp (hx z hz), fun hz => hz ▸ h0⟩
    · left; apply TARSKI.th1; intro z
      exact ⟨fun hz => False.elim (h0 ((TARSKI.def1 _ z).mp (hx z hz) ▸ hz)),
             fun hz => False.elim (not_mem_empty z hz)⟩
  · rintro (rfl | rfl)
    · exact fun z hz => False.elim (not_mem_empty z hz)
    · exact fun _ hz => hz

private theorem BoolePoset_one1_lattice_complete :
    WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset one1.{u}) ∧
      LATTICE3.isCompletePoset (YELLOW_1.BoolePoset one1.{u}) := by
  have hne : (YELLOW_1.BoolePoset one1.{u}).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ (ZFMISC_1.def1 one1 ∅).mpr XBOOLE_1.th2)
  have hrefl : ORDERS_2.isReflexive (YELLOW_1.BoolePoset one1.{u}) := fun x hx =>
    (YELLOW_1.th2 hx hx).mpr (fun _ h => h)
  have htrans : ORDERS_2.isTransitive (YELLOW_1.BoolePoset one1.{u}) := fun x y z hx hy hz hxy hyz =>
    (YELLOW_1.th2 hx hz).mpr (fun u hu => (YELLOW_1.th2 hy hz).mp hyz u ((YELLOW_1.th2 hx hy).mp hxy u hu))
  have hanti : ORDERS_2.isAntisymmetric (YELLOW_1.BoolePoset one1.{u}) := fun x y hx hy hxy hyx =>
    XBOOLE_0.def10.mpr ⟨(YELLOW_1.th2 hx hy).mp hxy, (YELLOW_1.th2 hy hx).mp hyx⟩
  have hinf : LATTICE3.withInfima (YELLOW_1.BoolePoset one1.{u}) := ⟨hne, fun a b ha hb => by
    have hab : a ∩ b ∈ (YELLOW_1.BoolePoset one1.{u}).carrier :=
      (ZFMISC_1.def1 one1 _).mpr (fun z hz => (ZFMISC_1.def1 one1 a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1)
    exact ⟨a ∩ b, hab,
      (YELLOW_1.th2 hab ha).mpr (fun z hz => ((XBOOLE_0.def4 a b z).mp hz).1),
      (YELLOW_1.th2 hab hb).mpr (fun z hz => ((XBOOLE_0.def4 a b z).mp hz).2),
      fun c hc hca hcb => (YELLOW_1.th2 hc hab).mpr (fun z hz => (XBOOLE_0.def4 a b z).mpr
        ⟨(YELLOW_1.th2 hc ha).mp hca z hz, (YELLOW_1.th2 hc hb).mp hcb z hz⟩)⟩⟩
  have hsup : LATTICE3.withSuprema (YELLOW_1.BoolePoset one1.{u}) := ⟨hne, fun a b ha hb => by
    have hab : a ∪ b ∈ (YELLOW_1.BoolePoset one1.{u}).carrier :=
      (ZFMISC_1.def1 one1 _).mpr (fun z hz => (XBOOLE_0.def3 a b z).mp hz |>.elim
        ((ZFMISC_1.def1 one1 a).mp ha z) ((ZFMISC_1.def1 one1 b).mp hb z))
    exact ⟨a ∪ b, hab,
      (YELLOW_1.th2 ha hab).mpr (fun z hz => (XBOOLE_0.def3 a b z).mpr (Or.inl hz)),
      (YELLOW_1.th2 hb hab).mpr (fun z hz => (XBOOLE_0.def3 a b z).mpr (Or.inr hz)),
      fun c hc hac hbc => (YELLOW_1.th2 hab hc).mpr (fun z hz => (XBOOLE_0.def3 a b z).mp hz |>.elim
        ((YELLOW_1.th2 ha hc).mp hac z) ((YELLOW_1.th2 hb hc).mp hbc z))⟩⟩
  have hcomp : LATTICE3.isCompletePoset (YELLOW_1.BoolePoset one1.{u}) := fun X => by
    let U := TARSKI.union (X ∩ ZFMISC_1.bool one1)
    have hU : U ∈ (YELLOW_1.BoolePoset one1.{u}).carrier :=
      (ZFMISC_1.def1 one1 U).mpr fun z hz => by
        obtain ⟨w, hzw, hw⟩ := (TARSKI.def4 _ z).mp hz
        exact (ZFMISC_1.def1 one1 w).mp ((XBOOLE_0.def4 _ _ w).mp hw).2 z hzw
    refine ⟨U, hU, fun a ha haX => (YELLOW_1.th2 ha hU).mpr fun z hz =>
        (TARSKI.def4 _ z).mpr ⟨a, hz, (XBOOLE_0.def4 _ _ a).mpr ⟨haX, ha⟩⟩,
      fun b hb hbub => (YELLOW_1.th2 hU hb).mpr fun z hz => by
        obtain ⟨w, hzw, hw⟩ := (TARSKI.def4 _ z).mp hz
        have ⟨hwX, hwB⟩ := (XBOOLE_0.def4 _ _ w).mp hw
        exact (YELLOW_1.th2 hwB hb).mp (hbub w hwB hwX) z hzw⟩
  exact ⟨⟨hinf, hsup, hrefl, htrans, hanti⟩, hcomp⟩

/-- `WAYBEL18:12` — for any Scott `TopAugmentation` `T` of `BoolePoset 1`,
`T.topology = Sierpinski_Space.topology`. -/
theorem th12 {T : WAYBEL_9.TopRelStr.{u}}
    (hAug : YELLOW_9.isTopAugmentation (YELLOW_1.BoolePoset one1) T)
    (hSc : WAYBEL11.isScott T) :
    T.topology = (Sierpinski_Space.{u}).topology := by
  have hcar : T.carrier = TARSKI.upair zero0 one1 := by
    have h1 : T.toRelStr = YELLOW_1.BoolePoset one1 := hAug
    calc T.carrier = T.toRelStr.carrier := rfl
      _ = (YELLOW_1.BoolePoset one1).carrier := by rw [h1]
      _ = ZFMISC_1.bool one1 := YELLOW_1.BoolePoset_carrier one1
      _ = TARSKI.upair zero0 one1 := bool_one1_eq
  have hle_iff : ∀ a b, a ∈ T.carrier → b ∈ T.carrier →
      (ORDERS_2.le T.toRelStr a b ↔ a ⊆ b) := by
    intro a b ha hb
    have h1 : T.toRelStr = YELLOW_1.BoolePoset one1 := hAug
    rw [h1]
    rw [hcar, ← bool_one1_eq] at ha hb
    exact YELLOW_1.th2 ha hb
  have hsup_mem : ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.sup D T.toRelStr ∈ D := by
    intro D hD hDne
    have h1 : T.toRelStr = YELLOW_1.BoolePoset one1 := hAug
    rw [h1]
    have hDB : D ⊆ (YELLOW_1.BoolePoset one1).carrier := by
      rw [YELLOW_1.BoolePoset_carrier, bool_one1_eq, ← hcar]; exact hD
    rw [YELLOW_1.th21 hDB]
    by_cases h1D : one1.{u} ∈ D
    · have hu : TARSKI.union D = one1.{u} := by
        apply TARSKI.th1; intro z
        rw [TARSKI.def4, TARSKI.def1]
        constructor
        · rintro ⟨w, hzw, hwD⟩
          rcases (TARSKI.def2 zero0 one1 w).mp (hcar ▸ hD w hwD) with rfl | rfl
          · exact False.elim (not_mem_empty z hzw)
          · exact (TARSKI.def1 _ z).mp hzw
        · rintro rfl; exact ⟨one1, (TARSKI.def1 _ _).mpr rfl, h1D⟩
      rw [hu]; exact h1D
    · obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      have hd0 : d = zero0 := by
        rcases (TARSKI.def2 zero0 one1 d).mp (hcar ▸ hD d hdD) with h | h
        · exact h
        · exact False.elim (h1D (h ▸ hdD))
      have hu : TARSKI.union D = zero0.{u} := by
        apply TARSKI.th1; intro z
        rw [TARSKI.def4]
        constructor
        · rintro ⟨w, hzw, hwD⟩
          rcases (TARSKI.def2 zero0 one1 w).mp (hcar ▸ hD w hwD) with rfl | rfl
          · exact hzw
          · exact False.elim (h1D hwD)
        · intro hz; exact False.elim (not_mem_empty z hz)
      rw [hu, ← hd0]; exact hdD
  apply TARSKI.th1; intro S
  rw [mem_Sierpinski_topology]
  constructor
  · intro hS
    have hSsub : S ⊆ T.carrier := (ZFMISC_1.def1 _ S).mp (T.topology_family S hS)
    have ⟨_, hUp⟩ := (hSc S hSsub).mp hS
    by_cases h0S : zero0.{u} ∈ S
    · right; right
      have h0T : zero0.{u} ∈ T.carrier := hcar.symm ▸ (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
      have h1T : one1.{u} ∈ T.carrier := hcar.symm ▸ (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
      have h1S : one1.{u} ∈ S := hUp zero0 one1 h0T h1T h0S ((hle_iff zero0 one1 h0T h1T).mpr XBOOLE_1.th2)
      apply TARSKI.th1; intro x
      exact ⟨fun hx => hcar ▸ hSsub x hx, fun hx => (TARSKI.def2 zero0 one1 x).mp hx |>.elim (· ▸ h0S) (· ▸ h1S)⟩
    · by_cases h1S : one1.{u} ∈ S
      · right; left
        apply TARSKI.th1; intro x; rw [TARSKI.def1]
        exact ⟨fun hx => (TARSKI.def2 zero0 one1 x).mp (hcar ▸ hSsub x hx) |>.elim (fun h => False.elim (h0S (h ▸ hx))) id,
               fun h => h ▸ h1S⟩
      · left
        apply TARSKI.th1; intro x
        exact ⟨fun hx => (TARSKI.def2 zero0 one1 x).mp (hcar ▸ hSsub x hx) |>.elim (fun h => False.elim (h0S (h ▸ hx))) (fun h => False.elim (h1S (h ▸ hx))),
               fun hx => False.elim (not_mem_empty x hx)⟩
  · intro hcases
    have hSsub : S ⊆ T.carrier := by
      rw [hcar]
      rcases hcases with rfl | rfl | rfl
      · exact XBOOLE_1.th2
      · exact fun x hx => (TARSKI.def2 zero0 one1 x).mpr (Or.inr ((TARSKI.def1 one1 x).mp hx))
      · exact fun _ hx => hx
    refine (hSc S hSsub).mpr ⟨fun D hD hDne _ hsup => ?_, ?_⟩
    · intro h0
      exact not_mem_empty _ (h0 ▸ (XBOOLE_0.def4 D S _).mpr ⟨hsup_mem D hD hDne, hsup⟩)
    · intro x y hx hy hxS hxy
      have hsub := (hle_iff x y hx hy).mp hxy
      rcases hcases with rfl | rfl | rfl
      · exact False.elim (not_mem_empty x hxS)
      · have hx1 : x = one1 := (TARSKI.def1 one1 x).mp hxS
        subst hx1
        rcases (TARSKI.def2 zero0 one1 y).mp (hcar ▸ hy) with rfl | rfl
        · exact False.elim (not_mem_empty (∅ : TarskiSet.{u}) (hsub _ ((TARSKI.def1 _ _).mpr rfl)))
        · exact (TARSKI.def1 one1 one1).mpr rfl
      · exact hcar ▸ hy

/-- `WAYBEL18:13` (`Th13`) — `{ product ((Carrier (I --> Sierpinski_Space)) +* (i, {1})) | i ∈ I }`
is a prebasis of `product (I --> Sierpinski_Space)`. -/
theorem th13 {I : TarskiSet.{u}} (_hIne : I ≠ (∅ : TarskiSet.{u})) :
    let J := FUNCOP_1.mapsTo I (encodeTopStruct (Sierpinski_Space.{u}))
    let A := AXIOMS.sep (ZFMISC_1.bool (productTop I J).carrier) (fun x =>
      ∃ i, i ∈ I ∧ x = CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I J) i (TARSKI.singleton one1)))
    CANTOR_1.isPrebasis (productTop I J) A := by
  intro J A
  have hJ : PBOOLE.isManySortedSet I J := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hTop : isTopStructYielding J := mapsTo_TopStructYielding I (Sierpinski_Space.{u})
  have hC := Carrier_isManySortedSet hJ hTop
  have htop_eq : ∀ i, i ∈ I → topAt J i = Sierpinski_Space.{u} := fun i hi =>
    topAt_encode hJ hTop hi (FUNCOP_1.th7 hi)
  have hAsub : A ⊆ ZFMISC_1.bool (productTop I J).carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hApb : A ⊆ productPrebasis I J := by
    intro x hx
    obtain ⟨hxB, i, hi, rfl⟩ := (AXIOMS.sep_iff _ _ x).mp hx
    refine (def2 ((ZFMISC_1.def1 _ _).mp hxB)).mpr ⟨i, hi, TARSKI.singleton one1, ?_, ?_, rfl⟩
    · rw [htop_eq i hi]; exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from
        (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
    · rw [htop_eq i hi]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))
  have hAopen : TOPS_2.isOpenFamily (productTop I J) A :=
    fun x hx => (def3 I J).2.2.1 x (hApb x hx)
  refine ⟨hAsub, hAopen, CANTOR_1.FinMeetCl (productTop I J).carrier A, ?_, fun _ h => h⟩
  have hFMA_sub := CANTOR_1.FinMeetCl_isSubsetFamily (productTop I J).carrier A
  have hFMP_sub := CANTOR_1.FinMeetCl_isSubsetFamily (productTop I J).carrier (productPrebasis I J)
  refine ⟨hFMA_sub, ?_, ?_⟩
  · intro x hx
    exact CANTOR_1.th1 hFMP_sub x (CANTOR_1.th14 hApb x hx)
  · have hpb_split : ∀ w, w ∈ productPrebasis I J →
        w = (∅ : TarskiSet.{u}) ∨ w = (productTop I J).carrier ∨ w ∈ A := by
      intro w hw
      have hwsub := (ZFMISC_1.def1 _ w).mp (productPrebasis_family I J w hw)
      obtain ⟨i, hi, V, _, hVo, rfl⟩ := (def2 hwsub).mp hw
      rw [htop_eq i hi] at hVo
      rcases mem_Sierpinski_topology.mp hVo with rfl | rfl | rfl
      · left
        have hupd := FUNCT_7.update_isFunction (i := i) (x := (∅ : TarskiSet.{u})) hC.1
        refine (CARD_3.th26 hupd).mpr ((FUNCT_1.def3 hupd.2).mpr ⟨i, by rw [FUNCT_7.th30 hC.1, hC.2]; exact hi, ?_⟩)
        exact (FUNCT_7.th31 hC.1 (hC.2.symm ▸ hi)).symm
      · right; right
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hwsub, i, hi, rfl⟩
      · right; left
        have hCi : FUNCT_1.apply (PRALG_1.Carrier I J) i = TARSKI.upair zero0 one1 := by
          rw [Carrier_apply_topAt hJ hTop hi, htop_eq i hi]; rfl
        rw [← hCi, FUNCT_7.th35 hC.1]; rfl
    have hFM_sub : CANTOR_1.FinMeetCl (productTop I J).carrier (productPrebasis I J) ⊆
        CANTOR_1.FinMeetCl (productTop I J).carrier A ∪ TARSKI.singleton (∅ : TarskiSet.{u}) := by
      intro W hW
      obtain ⟨Y, hYF, hYpb, hYfin, rfl⟩ := CANTOR_1.def3.mp hW
      by_cases h0Y : (∅ : TarskiSet.{u}) ∈ Y
      · refine (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr ?_))
        have hYne : Y ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ h0Y)
        rw [SETFAM_1.def9 hYne]
        apply TARSKI.th1; intro z
        rw [SETFAM_1.def1 hYne]
        exact ⟨fun hz => hz ∅ h0Y, fun hz => False.elim (not_mem_empty z hz)⟩
      · refine (XBOOLE_0.def3 _ _ _).mpr (Or.inl (CANTOR_1.def3.mpr ?_))
        let Y' := Y ∩ A
        refine ⟨Y', fun z hz => hYF z ((XBOOLE_0.def4 Y A z).mp hz).1,
          fun z hz => ((XBOOLE_0.def4 Y A z).mp hz).2,
          FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def4 Y A z).mp hz).1) hYfin, ?_⟩
        apply TARSKI.th1; intro z
        by_cases hYne : Y = (∅ : TarskiSet.{u})
        · have hY'0 : Y' = (∅ : TarskiSet.{u}) := by
            subst hYne; exact XBOOLE_1.th28 XBOOLE_1.th2
          rw [hYne, hY'0, SETFAM_1.def9_empty]
        · rw [SETFAM_1.def9 hYne, SETFAM_1.def1 hYne]
          by_cases hY'ne : Y' = (∅ : TarskiSet.{u})
          · rw [hY'ne, SETFAM_1.def9_empty]
            constructor
            · intro hz
              obtain ⟨w, hwY⟩ := XBOOLE_0.th7 hYne
              exact (ZFMISC_1.def1 _ w).mp (hYF w hwY) z (hz w hwY)
            · intro hz w hwY
              rcases hpb_split w (hYpb w hwY) with rfl | rfl | hwA
              · exact False.elim (h0Y hwY)
              · exact hz
              · exact False.elim (not_mem_empty w (hY'ne ▸ (XBOOLE_0.def4 Y A w).mpr ⟨hwY, hwA⟩))
          · rw [SETFAM_1.def9 hY'ne, SETFAM_1.def1 hY'ne]
            constructor
            · intro hz w hwY'; exact hz w ((XBOOLE_0.def4 Y A w).mp hwY').1
            · intro hz w hwY
              rcases hpb_split w (hYpb w hwY) with rfl | rfl | hwA
              · exact False.elim (h0Y hwY)
              · obtain ⟨u, huY'⟩ := XBOOLE_0.th7 hY'ne
                exact (ZFMISC_1.def1 _ u).mp (hYF u ((XBOOLE_0.def4 Y A u).mp huY').1) z (hz u huY')
              · exact hz w ((XBOOLE_0.def4 Y A w).mpr ⟨hwY, hwA⟩)
    intro G hG
    have hU_sub : CANTOR_1.FinMeetCl (productTop I J).carrier A ∪ TARSKI.singleton (∅ : TarskiSet.{u}) ⊆
        ZFMISC_1.bool (productTop I J).carrier := fun w hw => by
      rcases (XBOOLE_0.def3 _ _ w).mp hw with hw1 | hw2
      · exact hFMA_sub w hw1
      · rw [(TARSKI.def1 _ w).mp hw2]; exact (ZFMISC_1.def1 _ _).mpr XBOOLE_1.th2
    have hUnion_eq : CANTOR_1.UniCl (productTop I J).carrier
        (CANTOR_1.FinMeetCl (productTop I J).carrier A ∪ TARSKI.singleton (∅ : TarskiSet.{u})) =
        CANTOR_1.UniCl (productTop I J).carrier (CANTOR_1.FinMeetCl (productTop I J).carrier A) :=
      th1 hU_sub hFMA_sub (Or.inr rfl)
    rw [← hUnion_eq]
    obtain ⟨Y, hYF, hYFM, rfl⟩ := (CANTOR_1.def1 hFMP_sub).mp hG
    exact (CANTOR_1.def1 hU_sub).mpr ⟨Y, hYF, fun w hw => hFM_sub w (hYFM w hw), rfl⟩

/-- `WAYBEL18:14` (`Th14`) — `BoolePoset X ≅ product (X --> BoolePoset 1)` via `Y ↦ chi(Y, X)`. -/
theorem th14 {X : TarskiSet.{u}} (_hXne : X ≠ (∅ : TarskiSet.{u})) :
    let P := YELLOW_1.product X (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset one1)))
    ∃ f, FUNCT_2.isFunctionOf f (YELLOW_1.BoolePoset X).carrier P.carrier ∧
      WAYBEL_0.isIsomorphic (YELLOW_1.BoolePoset X) P f ∧
      ∀ Y, Y ⊆ X → FUNCT_1.apply f Y = FUNCT_3.chi Y X := by
  intro P
  have hC := Carrier_mapsTo_relStr_ms X (YELLOW_1.BoolePoset one1)
  have hchi_mem : ∀ Y, Y ⊆ X → FUNCT_3.chi Y X ∈ P.carrier := by
    intro Y _
    have hcf := FUNCT_3.chi_isFunctionOf Y X
    refine (CARD_3.def5 hC.1 _).mpr ⟨_, hcf.1.1, rfl, by rw [hcf.2.1 (by intro h; exact not_mem_empty _ (h ▸ (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl))), hC.2], fun i hi => ?_⟩
    rw [hC.2] at hi
    rw [Carrier_mapsTo_relStr_apply (YELLOW_1.BoolePoset one1) hi, YELLOW_1.BoolePoset_carrier, bool_one1_eq]
    by_cases hiY : i ∈ Y
    · rw [(FUNCT_3.def3 hi).1 hiY]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
    · rw [(FUNCT_3.def3 hi).2 hiY]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
  let f := PBOOLE.msLambda (YELLOW_1.BoolePoset X).carrier (fun Y => FUNCT_3.chi Y X)
  have hf_ms := PBOOLE.msLambda_isManySortedSet (YELLOW_1.BoolePoset X).carrier (fun Y => FUNCT_3.chi Y X)
  have hBne : (YELLOW_1.BoolePoset X).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2)
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty (FUNCT_3.chi ∅ X) (h0 ▸ hchi_mem ∅ XBOOLE_1.th2)
  have hf_fn : FUNCT_2.isFunctionOf f (YELLOW_1.BoolePoset X).carrier P.carrier := by
    refine ⟨⟨hf_ms.1, fun p hp => ?_⟩, fun _ => hf_ms.2, fun h0 => False.elim (hPne h0)⟩
    obtain ⟨Y, z, rfl⟩ := hf_ms.1.1 p hp
    have hYdom : Y ∈ RELAT_1.dom f := (RELAT_1.dom_iff f Y).mpr ⟨z, hp⟩
    have hYB : Y ∈ (YELLOW_1.BoolePoset X).carrier := hf_ms.2 ▸ hYdom
    have hz : z = FUNCT_1.apply f Y := hf_ms.1.2 Y z _ hp (FUNCT_1.def2.1 hYdom)
    rw [hz, PBOOLE.msLambda_apply _ hYB]
    exact ZFMISC_1.th87.mpr ⟨hYB, hchi_mem Y ((ZFMISC_1.def1 X Y).mp hYB)⟩
  have h11 : FUNCT_1.isOneToOne f := by
    intro Y1 Y2 hY1 hY2 heq
    have hY1B : Y1 ∈ (YELLOW_1.BoolePoset X).carrier := hf_ms.2 ▸ hY1
    have hY2B : Y2 ∈ (YELLOW_1.BoolePoset X).carrier := hf_ms.2 ▸ hY2
    rw [PBOOLE.msLambda_apply _ hY1B, PBOOLE.msLambda_apply _ hY2B] at heq
    apply TARSKI.th1; intro x
    constructor
    · intro hx1
      have hxX := (ZFMISC_1.def1 X Y1).mp hY1B x hx1
      exact Classical.byContradiction fun hx2 => by
        have h1 := (FUNCT_3.def3 hxX).1 hx1
        have h2 := (FUNCT_3.def3 hxX).2 hx2
        rw [heq] at h1; exact zero0_ne_one1 (h2.symm.trans h1)
    · intro hx2
      have hxX := (ZFMISC_1.def1 X Y2).mp hY2B x hx2
      exact Classical.byContradiction fun hx1 => by
        have h1 := (FUNCT_3.def3 hxX).2 hx1
        have h2 := (FUNCT_3.def3 hxX).1 hx2
        rw [heq] at h1; exact zero0_ne_one1 (h1.symm.trans h2)
  have hrng : RELAT_1.rng f = P.carrier := by
    apply TARSKI.th1; intro g
    rw [FUNCT_1.def3 hf_ms.1.2]
    constructor
    · rintro ⟨Y, hYdom, rfl⟩
      have hYB : Y ∈ (YELLOW_1.BoolePoset X).carrier := hf_ms.2 ▸ hYdom
      rw [PBOOLE.msLambda_apply _ hYB]; exact hchi_mem Y ((ZFMISC_1.def1 X Y).mp hYB)
    · intro hgP
      obtain ⟨h, hh, hgeq, hhdom, hhapp⟩ := (CARD_3.def5 hC.1 g).mp hgP
      subst g
      let Y := AXIOMS.sep X (fun x => FUNCT_1.apply h x = one1)
      have hYX : Y ⊆ X := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
      have hYB : Y ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 X Y).mpr hYX
      refine ⟨Y, hf_ms.2.symm ▸ hYB, ?_⟩
      rw [PBOOLE.msLambda_apply _ hYB]
      have hcf := FUNCT_3.chi_isFunctionOf Y X
      have hcdom : RELAT_1.dom (FUNCT_3.chi Y X) = X :=
        hcf.2.1 (fun h0 => not_mem_empty _ (h0 ▸ (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)))
      refine FUNCT_1.th2 hh hcf.1.1 (by rw [hhdom, hC.2, hcdom]) fun x hx => ?_
      have hxX : x ∈ X := hC.2 ▸ (hhdom ▸ hx)
      have hhx : FUNCT_1.apply h x ∈ TARSKI.upair zero0 one1 := by
        have := hhapp x (hC.2.symm ▸ hxX)
        rwa [Carrier_mapsTo_relStr_apply (YELLOW_1.BoolePoset one1) hxX, YELLOW_1.BoolePoset_carrier, bool_one1_eq] at this
      by_cases hx1 : FUNCT_1.apply h x = one1
      · rw [hx1, (FUNCT_3.def3 hxX).1 ((AXIOMS.sep_iff _ _ x).mpr ⟨hxX, hx1⟩)]; rfl
      · rcases (TARSKI.def2 zero0 one1 _).mp hhx with h0 | h1
        · rw [h0, (FUNCT_3.def3 hxX).2 (fun hm => hx1 ((AXIOMS.sep_iff _ _ x).mp hm).2)]
        · exact False.elim (hx1 h1)
  refine ⟨f, hf_fn, (WAYBEL_0.th66 hBne hPne hf_fn).mpr ⟨h11, hrng, fun Y1 Y2 hY1 hY2 => ?_⟩,
    fun Y hY => PBOOLE.msLambda_apply _ ((ZFMISC_1.def1 X Y).mpr hY)⟩
  rw [YELLOW_1.th2 hY1 hY2, PBOOLE.msLambda_apply _ hY1, PBOOLE.msLambda_apply _ hY2,
      prod_mapsTo_le_iff (hchi_mem Y1 ((ZFMISC_1.def1 X Y1).mp hY1)) (hchi_mem Y2 ((ZFMISC_1.def1 X Y2).mp hY2))]
  constructor
  · intro hsub i hi
    by_cases hi1 : i ∈ Y1
    · have hi2 : i ∈ Y2 := hsub i hi1
      rw [(FUNCT_3.def3 hi).1 hi1, (FUNCT_3.def3 hi).1 hi2]
      exact (YELLOW_1.th2 ((ZFMISC_1.def1 one1 one1).mpr (fun _ h => h)) ((ZFMISC_1.def1 one1 one1).mpr (fun _ h => h))).mpr (fun _ h => h)
    · rw [(FUNCT_3.def3 hi).2 hi1]
      have h2B : FUNCT_1.apply (FUNCT_3.chi Y2 X) i ∈ ZFMISC_1.bool one1 := by
        rw [bool_one1_eq]; by_cases hi2 : i ∈ Y2
        · rw [(FUNCT_3.def3 hi).1 hi2]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
        · rw [(FUNCT_3.def3 hi).2 hi2]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
      exact (YELLOW_1.th2 ((ZFMISC_1.def1 one1 zero0).mpr XBOOLE_1.th2) h2B).mpr XBOOLE_1.th2
  · intro hall i hi1
    have hiX : i ∈ X := (ZFMISC_1.def1 X Y1).mp hY1 i hi1
    have hle := hall i hiX
    have hc1 : FUNCT_1.apply (FUNCT_3.chi Y1 X) i ∈ ZFMISC_1.bool one1 := by
      rw [(FUNCT_3.def3 hiX).1 hi1]; exact (ZFMISC_1.def1 one1 one1).mpr (fun _ h => h)
    have hc2 : FUNCT_1.apply (FUNCT_3.chi Y2 X) i ∈ ZFMISC_1.bool one1 := by
      rw [bool_one1_eq]; by_cases hi2 : i ∈ Y2
      · rw [(FUNCT_3.def3 hiX).1 hi2]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
      · rw [(FUNCT_3.def3 hiX).2 hi2]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
    have hsub := (YELLOW_1.th2 hc1 hc2).mp hle
    exact Classical.byContradiction fun hi2 => by
      rw [(FUNCT_3.def3 hiX).1 hi1, (FUNCT_3.def3 hiX).2 hi2] at hsub
      exact not_mem_empty (∅ : TarskiSet.{u}) (hsub _ ((TARSKI.def1 _ _).mpr rfl))

/-- `WAYBEL18:15` (`Th15`, Gierz et al. II-3 Lemma 3.4(i)) —
for any Scott `TopAugmentation` `T` of `product (I --> BoolePoset 1)`,
`T.topology = (product (I --> Sierpinski_Space)).topology`. -/
theorem th15 {I : TarskiSet.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hAug : YELLOW_9.isTopAugmentation
      (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset one1)))) T)
    (hSc : WAYBEL11.isScott T) :
    T.topology = (productTop I (FUNCOP_1.mapsTo I (encodeTopStruct (Sierpinski_Space.{u})))).topology := by
  let Jrel := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset one1))
  let Jtop := FUNCOP_1.mapsTo I (encodeTopStruct (Sierpinski_Space.{u}))
  have hCR := Carrier_mapsTo_relStr_ms I (YELLOW_1.BoolePoset one1)
  have hJtop : PBOOLE.isManySortedSet I Jtop := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hTopJ : isTopStructYielding Jtop := mapsTo_TopStructYielding I (Sierpinski_Space.{u})
  have hCT := Carrier_isManySortedSet hJtop hTopJ
  have hCar_eq : PRALG_1.Carrier I Jrel = PRALG_1.Carrier I Jtop := by
    refine FUNCT_1.th2 hCR.1 hCT.1 (hCR.2.trans hCT.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hCR.2 ▸ hi
    rw [Carrier_mapsTo_relStr_apply (YELLOW_1.BoolePoset one1) hiI,
        Carrier_apply_topAt hJtop hTopJ hiI,
        topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI),
        YELLOW_1.BoolePoset_carrier, bool_one1_eq]; rfl
  have hTcar : T.carrier = (productTop I Jtop).carrier := by
    have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
    calc T.carrier = T.toRelStr.carrier := rfl
      _ = CARD_3.product (PRALG_1.Carrier I Jrel) := by rw [h1]; rfl
      _ = CARD_3.product (PRALG_1.Carrier I Jtop) := by rw [hCar_eq]
  have hTtop : PRE_TOPC.isTopSpace T.toTopStruct := by
    refine ⟨(hSc T.carrier (fun _ h => h)).mpr
      ⟨fun D hD hDne _ _ => by
        obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
        intro h0; exact not_mem_empty d (h0 ▸ (XBOOLE_0.def4 D T.carrier d).mpr ⟨hd, hD d hd⟩),
       fun _ _ _ hy _ _ => hy⟩, ?_, ?_⟩
    · intro a ha hasub
      have hUsub : TARSKI.union a ⊆ T.carrier := fun x hx => by
        obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hx
        exact (ZFMISC_1.def1 _ u).mp (ha u hua) x hxu
      refine (hSc _ hUsub).mpr ⟨fun D hD hDne hDdir hsup => ?_, fun x y hx hy hxU hxy => ?_⟩
      · obtain ⟨u, hsu, hua⟩ := (TARSKI.def4 a _).mp hsup
        have ⟨hinacc, _⟩ := (hSc u ((ZFMISC_1.def1 _ u).mp (ha u hua))).mp (hasub u hua)
        obtain ⟨d, hd⟩ := XBOOLE_0.th7 (hinacc D hD hDne hDdir hsu)
        have ⟨hdD, hdu⟩ := (XBOOLE_0.def4 D u d).mp hd
        intro h0; exact not_mem_empty d (h0 ▸ (XBOOLE_0.def4 D _ d).mpr ⟨hdD, (TARSKI.def4 a d).mpr ⟨u, hdu, hua⟩⟩)
      · obtain ⟨u, hxu, hua⟩ := (TARSKI.def4 a x).mp hxU
        have ⟨_, hup⟩ := (hSc u ((ZFMISC_1.def1 _ u).mp (ha u hua))).mp (hasub u hua)
        exact (TARSKI.def4 a y).mpr ⟨u, hup x y hx hy hxu hxy, hua⟩
    · intro a b ha hb hao hbo
      have hab : a ∩ b ⊆ T.carrier := fun x hx => ha x ((XBOOLE_0.def4 a b x).mp hx).1
      have ⟨hia, hua⟩ := (hSc a ha).mp hao
      have ⟨hib, hub⟩ := (hSc b hb).mp hbo
      refine (hSc _ hab).mpr ⟨fun D hD hDne hDdir hsup => ?_, fun x y hx hy hxab hxy => ?_⟩
      · have ⟨hsa, hsb⟩ := (XBOOLE_0.def4 a b _).mp hsup
        obtain ⟨d1, hd1⟩ := XBOOLE_0.th7 (hia D hD hDne hDdir hsa)
        obtain ⟨d2, hd2⟩ := XBOOLE_0.th7 (hib D hD hDne hDdir hsb)
        have ⟨hd1D, hd1a⟩ := (XBOOLE_0.def4 D a d1).mp hd1
        have ⟨hd2D, hd2b⟩ := (XBOOLE_0.def4 D b d2).mp hd2
        obtain ⟨d, hdT, hdD, h1d, h2d⟩ := hDdir d1 d2 (hD d1 hd1D) (hD d2 hd2D) hd1D hd2D
        intro h0; exact not_mem_empty d (h0 ▸ (XBOOLE_0.def4 D (a ∩ b) d).mpr
          ⟨hdD, (XBOOLE_0.def4 a b d).mpr ⟨hua d1 d (hD d1 hd1D) hdT hd1a h1d, hub d2 d (hD d2 hd2D) hdT hd2b h2d⟩⟩)
      · have ⟨hxa, hxb⟩ := (XBOOLE_0.def4 a b x).mp hxab
        exact (XBOOLE_0.def4 a b y).mpr ⟨hua x y hx hy hxa hxy, hub x y hx hy hxb hxy⟩
  have ⟨hBL, hBcomp⟩ := BoolePoset_one1_lattice_complete.{u}
  have hPcomp := (product_mapsTo_withSuprema_complete (I := I) hBL hBcomp).2
  have hPa := product_mapsTo_antisymmetric (I := I) hBL.2.2.2.2
  -- Helper: pointwise characterization of sup in T.toRelStr
  have hsup_eq1 : ∀ D i, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → i ∈ I →
      (FUNCT_1.apply (YELLOW_0.sup D T.toRelStr) i = one1 ↔ ∃ d, d ∈ D ∧ FUNCT_1.apply d i = one1) := by
    intro D i hD _ hi
    have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
    rw [h1]
    have hDB : D ⊆ (YELLOW_1.product I Jrel).carrier := by
      intro z hz; change z ∈ CARD_3.product (PRALG_1.Carrier I Jrel)
      rw [hCar_eq]; exact show z ∈ (productTop I Jtop).carrier from hTcar ▸ hD z hz
    have hexD : YELLOW_0.exSupOf D (YELLOW_1.product I Jrel) := (YELLOW_0.th17 hPcomp hPa D).1
    have hsp := YELLOW_0.def9 hexD
    constructor
    · intro hsup1
      exact Classical.byContradiction fun hno => by
        let b := PBOOLE.msLambda I (fun k => (open Classical in if k = i then zero0 else one1))
        have hb_ms := PBOOLE.msLambda_isManySortedSet I (fun k => (open Classical in if k = i then zero0 else one1))
        have hbP : b ∈ (YELLOW_1.product I Jrel).carrier := by
          refine (CARD_3.def5 hCR.1 b).mpr ⟨b, hb_ms.1, rfl, by rw [hb_ms.2, hCR.2], fun k hk => ?_⟩
          rw [hCR.2] at hk; rw [Carrier_mapsTo_relStr_apply _ hk, PBOOLE.msLambda_apply _ hk, YELLOW_1.BoolePoset_carrier, bool_one1_eq]
          by_cases hki : k = i
          · rw [ite_eq_left hki]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
          · rw [ite_eq_right hki]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
        have hbub : LATTICE3.isSetLEThan (YELLOW_1.product I Jrel) D b := by
          intro d hdP hdD
          refine (prod_mapsTo_le_iff hdP hbP).mpr fun k hk => ?_
          have hdk : FUNCT_1.apply d k ∈ ZFMISC_1.bool one1 := by
            obtain ⟨g, _, hgeq, _, happ⟩ := (CARD_3.def5 hCR.1 d).mp hdP
            subst hgeq; have := happ k (hCR.2.symm ▸ hk); rwa [Carrier_mapsTo_relStr_apply _ hk, YELLOW_1.BoolePoset_carrier] at this
          have hbk : FUNCT_1.apply b k ∈ ZFMISC_1.bool one1 := by
            rw [PBOOLE.msLambda_apply _ hk, bool_one1_eq]
            by_cases hki : k = i
            · rw [ite_eq_left hki]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
            · rw [ite_eq_right hki]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
          refine (YELLOW_1.th2 hdk hbk).mpr ?_
          rw [PBOOLE.msLambda_apply _ hk]
          by_cases hki : k = i
          · subst k; rw [ite_eq_left rfl]
            have hd0 : FUNCT_1.apply d i = zero0 := by
              rcases (TARSKI.def2 zero0 one1 _).mp (bool_one1_eq ▸ hdk) with h | h
              · exact h
              · exact False.elim (hno ⟨d, hdD, h⟩)
            rw [hd0]
          · rw [ite_eq_right hki]; exact (ZFMISC_1.def1 one1 _).mp hdk
        have hleb := (prod_mapsTo_le_iff hsp.1 hbP).mp (hsp.2.2.1 b hbP hbub) i hi
        have hs1 : FUNCT_1.apply (YELLOW_0.sup D (YELLOW_1.product I Jrel)) i ∈ ZFMISC_1.bool one1 := by
          rw [hsup1]; exact (ZFMISC_1.def1 one1 one1).mpr (fun _ h => h)
        have hb1 : FUNCT_1.apply b i ∈ ZFMISC_1.bool one1 := by
          rw [PBOOLE.msLambda_apply _ hi, ite_eq_left rfl]; exact (ZFMISC_1.def1 one1 zero0).mpr XBOOLE_1.th2
        have hsub := (YELLOW_1.th2 hs1 hb1).mp hleb
        rw [hsup1, PBOOLE.msLambda_apply _ hi, ite_eq_left rfl] at hsub
        exact not_mem_empty (∅ : TarskiSet.{u}) (hsub _ ((TARSKI.def1 _ _).mpr rfl))
    · rintro ⟨d, hdD, hdi1⟩
      have hle := (prod_mapsTo_le_iff (hDB d hdD) hsp.1).mp (hsp.2.1 d (hDB d hdD) hdD) i hi
      have hd1 : FUNCT_1.apply d i ∈ ZFMISC_1.bool one1 := by
        rw [hdi1]; exact (ZFMISC_1.def1 one1 one1).mpr (fun _ h => h)
      have hs1 : FUNCT_1.apply (YELLOW_0.sup D (YELLOW_1.product I Jrel)) i ∈ ZFMISC_1.bool one1 := by
        obtain ⟨g, _, hgeq, _, happ⟩ := (CARD_3.def5 hCR.1 _).mp hsp.1
        rw [hgeq]; have := happ i (hCR.2.symm ▸ hi); rwa [Carrier_mapsTo_relStr_apply _ hi, YELLOW_1.BoolePoset_carrier] at this
      have hsub := (YELLOW_1.th2 hd1 hs1).mp hle
      rw [hdi1] at hsub
      rcases (TARSKI.def2 zero0 one1 _).mp (bool_one1_eq ▸ hs1) with h0 | h1'
      · rw [h0] at hsub; exact False.elim (not_mem_empty (∅ : TarskiSet.{u}) (hsub _ ((TARSKI.def1 _ _).mpr rfl)))
      · exact h1'
  let A := AXIOMS.sep (ZFMISC_1.bool (productTop I Jtop).carrier) (fun x =>
    ∃ i, i ∈ I ∧ x = CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)))
  have hA_pb_P : CANTOR_1.isPrebasis (productTop I Jtop) A := th13 hIne
  have hA_open_T : TOPS_2.isOpenFamily T.toTopStruct A := by
    intro W hW
    obtain ⟨hWB, i, hi, rfl⟩ := (AXIOMS.sep_iff _ _ W).mp hW
    have hWsub : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ⊆ T.carrier :=
      hTcar.symm ▸ (ZFMISC_1.def1 _ _).mp hWB
    have hmem_iff : ∀ f, f ∈ T.carrier →
        (f ∈ CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ↔
          FUNCT_1.apply f i = one1) := by
      intro f hf
      have hfP : f ∈ (productTop I Jtop).carrier := hTcar ▸ hf
      have htop_eq : topAt Jtop i = Sierpinski_Space.{u} := topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)
      have h1sub : TARSKI.singleton one1.{u} ⊆ (topAt Jtop i).carrier := by
        rw [htop_eq]; exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from
          (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
      rw [← th4 hJtop hTopJ hi h1sub, projTop, invimage_iff_apply (CARD_3.proj_isFunction _ _)]
      have hdef := CARD_3.def16 (PRALG_1.Carrier I Jtop) i
      rw [hdef.1, TARSKI.def1]
      exact ⟨fun ⟨hf', h⟩ => by rw [hdef.2 f (hdef.1.symm ▸ hf')] at h; exact h,
             fun h => ⟨hfP, by rw [hdef.2 f (hdef.1.symm ▸ hfP)]; exact h⟩⟩
    refine (hSc _ hWsub).mpr ⟨fun D hD hDne _ hsup => ?_, fun x y hx hy hxW hxy => ?_⟩
    · have hsupT : YELLOW_0.sup D T.toRelStr ∈ T.carrier := hWsub _ hsup
      have h1 := (hmem_iff _ hsupT).mp hsup
      obtain ⟨d, hdD, hdi1⟩ := (hsup_eq1 D i hD hDne hi).mp h1
      intro h0; exact not_mem_empty d (h0 ▸ (XBOOLE_0.def4 D _ d).mpr ⟨hdD, (hmem_iff d (hD d hdD)).mpr hdi1⟩)
    · have hx1 := (hmem_iff x hx).mp hxW
      have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
      rw [h1] at hxy
      have hxR : x ∈ (YELLOW_1.product I Jrel).carrier := by
        change x ∈ CARD_3.product _; rw [hCar_eq]; exact show x ∈ (productTop I Jtop).carrier from hTcar ▸ hx
      have hyR : y ∈ (YELLOW_1.product I Jrel).carrier := by
        change y ∈ CARD_3.product _; rw [hCar_eq]; exact show y ∈ (productTop I Jtop).carrier from hTcar ▸ hy
      have hle := (prod_mapsTo_le_iff hxR hyR).mp hxy i hi
      have hxB : FUNCT_1.apply x i ∈ ZFMISC_1.bool one1 := by
        rw [hx1]; exact (ZFMISC_1.def1 one1 one1).mpr (fun _ h => h)
      have hyB : FUNCT_1.apply y i ∈ ZFMISC_1.bool one1 := by
        rw [bool_one1_eq]
        have := elem_apply_mem hJtop hTopJ (hTcar ▸ hy) hi
        rwa [topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)] at this
      have hsub := (YELLOW_1.th2 hxB hyB).mp hle
      rw [hx1] at hsub
      rcases (TARSKI.def2 zero0 one1 _).mp (bool_one1_eq ▸ hyB) with h0 | h1'
      · rw [h0] at hsub; exact False.elim (not_mem_empty (∅ : TarskiSet.{u}) (hsub _ ((TARSKI.def1 _ _).mpr rfl)))
      · exact (hmem_iff y hy).mpr h1'
  have hT_sub_P : T.topology ⊆ (productTop I Jtop).topology := by
    intro G hG
    have hGsub : G ⊆ T.carrier := (ZFMISC_1.def1 _ G).mp (T.topology_family G hG)
    have ⟨hGinacc, hGup⟩ := (hSc G hGsub).mp hG
    have hFMA_sub := CANTOR_1.FinMeetCl_isSubsetFamily (productTop I Jtop).carrier A
    have hG_in_Uni : G ∈ CANTOR_1.UniCl (productTop I Jtop).carrier (CANTOR_1.FinMeetCl (productTop I Jtop).carrier A) := by
      let Y := AXIOMS.sep (CANTOR_1.FinMeetCl (productTop I Jtop).carrier A) (fun W => W ⊆ G)
      refine (CANTOR_1.def1 hFMA_sub).mpr ⟨Y, fun W hW => hFMA_sub W ((AXIOMS.sep_iff _ _ W).mp hW).1,
        fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, ?_⟩
      apply TARSKI.th1; intro f
      rw [TARSKI.def4]
      constructor
      · intro hfG
        have hfT : f ∈ T.carrier := hGsub f hfG
        have hfP : f ∈ (productTop I Jtop).carrier := hTcar ▸ hfT
        let S_f := AXIOMS.sep I (fun i => FUNCT_1.apply f i = one1)
        let D := AXIOMS.sep T.carrier (fun g => ∃ F, F ⊆ S_f ∧ FINSET_1.isFinite F ∧ g = FUNCT_3.chi F I)
        have hDsub : D ⊆ T.carrier := fun g hg => ((AXIOMS.sep_iff _ _ g).mp hg).1
        have hchi_T : ∀ F, F ⊆ I → FUNCT_3.chi F I ∈ T.carrier := by
          intro F _
          rw [hTcar]
          have hcf := FUNCT_3.chi_isFunctionOf F I
          refine (CARD_3.def5 hCT.1 _).mpr ⟨_, hcf.1.1, rfl,
            by rw [hcf.2.1 (fun h0 => not_mem_empty _ (h0 ▸ (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl))), hCT.2], fun i hi => ?_⟩
          rw [hCT.2] at hi
          rw [Carrier_apply_topAt hJtop hTopJ hi, topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)]
          by_cases hiF : i ∈ F
          · rw [(FUNCT_3.def3 hi).1 hiF]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
          · rw [(FUNCT_3.def3 hi).2 hiF]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
        have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          have hm : FUNCT_3.chi ∅ I ∈ D := (AXIOMS.sep_iff _ _ _).mpr
            ⟨hchi_T ∅ XBOOLE_1.th2, ∅, XBOOLE_1.th2, FINSET_1.empty_isFinite, rfl⟩
          rw [h0] at hm; exact not_mem_empty _ hm
        have hDdir : WAYBEL_0.isDirected T.toRelStr D := by
          intro g1 g2 _ _ hg1 hg2
          obtain ⟨_, F1, hF1, hF1fin, rfl⟩ := (AXIOMS.sep_iff _ _ g1).mp hg1
          obtain ⟨_, F2, hF2, hF2fin, rfl⟩ := (AXIOMS.sep_iff _ _ g2).mp hg2
          have hF12 : F1 ∪ F2 ⊆ S_f := fun i hi =>
            (XBOOLE_0.def3 F1 F2 i).mp hi |>.elim (hF1 i) (hF2 i)
          have hF12I : F1 ∪ F2 ⊆ I := fun i hi => ((AXIOMS.sep_iff _ _ i).mp (hF12 i hi)).1
          have hF12fin : FINSET_1.isFinite (F1 ∪ F2) := FINSET_1.union_isFinite hF1fin hF2fin
          have h12T := hchi_T (F1 ∪ F2) hF12I
          refine ⟨FUNCT_3.chi (F1 ∪ F2) I, h12T,
            (AXIOMS.sep_iff _ _ _).mpr ⟨h12T, F1 ∪ F2, hF12, hF12fin, rfl⟩, ?_, ?_⟩
          · have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
            rw [h1]
            have h1R : FUNCT_3.chi F1 I ∈ (YELLOW_1.product I Jrel).carrier := by
              change _ ∈ CARD_3.product _; rw [hCar_eq]; exact show _ ∈ (productTop I Jtop).carrier from hTcar ▸ hchi_T F1 (fun i hi => ((AXIOMS.sep_iff _ _ i).mp (hF1 i hi)).1)
            have h12R : FUNCT_3.chi (F1 ∪ F2) I ∈ (YELLOW_1.product I Jrel).carrier := by
              change _ ∈ CARD_3.product _; rw [hCar_eq]; exact show _ ∈ (productTop I Jtop).carrier from hTcar ▸ h12T
            refine (prod_mapsTo_le_iff h1R h12R).mpr fun i hi => ?_
            have hc1 : FUNCT_1.apply (FUNCT_3.chi F1 I) i ∈ ZFMISC_1.bool one1 := by
              rw [bool_one1_eq]; by_cases h : i ∈ F1
              · rw [(FUNCT_3.def3 hi).1 h]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
              · rw [(FUNCT_3.def3 hi).2 h]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
            have hc12 : FUNCT_1.apply (FUNCT_3.chi (F1 ∪ F2) I) i ∈ ZFMISC_1.bool one1 := by
              rw [bool_one1_eq]; by_cases h : i ∈ F1 ∪ F2
              · rw [(FUNCT_3.def3 hi).1 h]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
              · rw [(FUNCT_3.def3 hi).2 h]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
            refine (YELLOW_1.th2 hc1 hc12).mpr ?_
            by_cases h : i ∈ F1
            · rw [(FUNCT_3.def3 hi).1 h, (FUNCT_3.def3 hi).1 ((XBOOLE_0.def3 F1 F2 i).mpr (Or.inl h))]
            · rw [(FUNCT_3.def3 hi).2 h]; exact XBOOLE_1.th2
          · have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
            rw [h1]
            have h2R : FUNCT_3.chi F2 I ∈ (YELLOW_1.product I Jrel).carrier := by
              change _ ∈ CARD_3.product _; rw [hCar_eq]; exact show _ ∈ (productTop I Jtop).carrier from hTcar ▸ hchi_T F2 (fun i hi => ((AXIOMS.sep_iff _ _ i).mp (hF2 i hi)).1)
            have h12R : FUNCT_3.chi (F1 ∪ F2) I ∈ (YELLOW_1.product I Jrel).carrier := by
              change _ ∈ CARD_3.product _; rw [hCar_eq]; exact show _ ∈ (productTop I Jtop).carrier from hTcar ▸ h12T
            refine (prod_mapsTo_le_iff h2R h12R).mpr fun i hi => ?_
            have hc2 : FUNCT_1.apply (FUNCT_3.chi F2 I) i ∈ ZFMISC_1.bool one1 := by
              rw [bool_one1_eq]; by_cases h : i ∈ F2
              · rw [(FUNCT_3.def3 hi).1 h]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
              · rw [(FUNCT_3.def3 hi).2 h]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
            have hc12 : FUNCT_1.apply (FUNCT_3.chi (F1 ∪ F2) I) i ∈ ZFMISC_1.bool one1 := by
              rw [bool_one1_eq]; by_cases h : i ∈ F1 ∪ F2
              · rw [(FUNCT_3.def3 hi).1 h]; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
              · rw [(FUNCT_3.def3 hi).2 h]; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
            refine (YELLOW_1.th2 hc2 hc12).mpr ?_
            by_cases h : i ∈ F2
            · rw [(FUNCT_3.def3 hi).1 h, (FUNCT_3.def3 hi).1 ((XBOOLE_0.def3 F1 F2 i).mpr (Or.inr h))]
            · rw [(FUNCT_3.def3 hi).2 h]; exact XBOOLE_1.th2
        have hsup_eq_f : YELLOW_0.sup D T.toRelStr = f := by
          have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
          have hsupT : YELLOW_0.sup D T.toRelStr ∈ (productTop I Jtop).carrier := by
            rw [h1]; change _ ∈ CARD_3.product _; rw [← hCar_eq]
            exact (YELLOW_0.def9 (YELLOW_0.th17 hPcomp hPa D).1).1
          have ⟨hsfn, hsdom⟩ := productTop_constitutedFunctions hJtop hTopJ hsupT
          have ⟨hffn, hfdom⟩ := productTop_constitutedFunctions hJtop hTopJ hfP
          refine FUNCT_1.th2 hsfn hffn (hsdom.trans hfdom.symm) fun i hi => ?_
          have hiI : i ∈ I := hsdom ▸ hi
          have hsiC : FUNCT_1.apply (YELLOW_0.sup D T.toRelStr) i ∈ TARSKI.upair zero0 one1 := by
            have := elem_apply_mem hJtop hTopJ hsupT hiI
            rwa [topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI)] at this
          have hfiC : FUNCT_1.apply f i ∈ TARSKI.upair zero0 one1 := by
            have := elem_apply_mem hJtop hTopJ hfP hiI
            rwa [topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI)] at this
          by_cases hfi1 : FUNCT_1.apply f i = one1
          · rw [hfi1, hsup_eq1 D i hDsub hDne hiI]
            have hsingS : TARSKI.singleton i ⊆ S_f := fun k hk =>
              (TARSKI.def1 i k).mp hk ▸ (AXIOMS.sep_iff _ _ i).mpr ⟨hiI, hfi1⟩
            have hsingI : TARSKI.singleton i ⊆ I := fun k hk => (TARSKI.def1 i k).mp hk ▸ hiI
            refine ⟨FUNCT_3.chi (TARSKI.singleton i) I,
              (AXIOMS.sep_iff _ _ _).mpr ⟨hchi_T _ hsingI, TARSKI.singleton i, hsingS, FINSET_1.singleton_isFinite i, rfl⟩,
              (FUNCT_3.def3 hiI).1 ((TARSKI.def1 i i).mpr rfl)⟩
          · rcases (TARSKI.def2 zero0 one1 _).mp hfiC with hfi0 | hfi1'
            · rw [hfi0]
              rcases (TARSKI.def2 zero0 one1 _).mp hsiC with hsi0 | hsi1
              · exact hsi0
              · exfalso
                obtain ⟨d, hdD, hdi1⟩ := (hsup_eq1 D i hDsub hDne hiI).mp hsi1
                obtain ⟨_, F, hFS, _, rfl⟩ := (AXIOMS.sep_iff _ _ d).mp hdD
                by_cases hiF : i ∈ F
                · exact hfi1 ((AXIOMS.sep_iff _ _ i).mp (hFS i hiF)).2
                · rw [(FUNCT_3.def3 hiI).2 hiF] at hdi1; exact zero0_ne_one1 hdi1
            · exact False.elim (hfi1 hfi1')
        obtain ⟨g, hg⟩ := XBOOLE_0.th7 (hGinacc D hDsub hDne hDdir (hsup_eq_f.symm ▸ hfG))
        have ⟨hgD, hgG⟩ := (XBOOLE_0.def4 D G g).mp hg
        obtain ⟨hgT, F, hFS, hFfin, rfl⟩ := (AXIOMS.sep_iff _ _ g).mp hgD
        let B := AXIOMS.sep A (fun U => ∃ i, i ∈ F ∧ U = CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)))
        have hBF : B ⊆ ZFMISC_1.bool (productTop I Jtop).carrier := fun U hU => hA_pb_P.1 U ((AXIOMS.sep_iff _ _ U).mp hU).1
        have hBA : B ⊆ A := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
        have hBfin : FINSET_1.isFinite B := by
          let phi := PBOOLE.msLambda F (fun i => CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)))
          have hphi_ms := PBOOLE.msLambda_isManySortedSet F (fun i => CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)))
          have hBsub_img : B ⊆ RELAT_1.image phi F := by
            intro U hU
            obtain ⟨_, i, hiF, rfl⟩ := (AXIOMS.sep_iff _ _ U).mp hU
            have hmem := (RELAT_1.def13 phi F (FUNCT_1.apply phi i)).mpr ⟨i, FUNCT_1.def2.1 (hphi_ms.2.symm ▸ hiF), hiF⟩
            rwa [PBOOLE.msLambda_apply _ hiF] at hmem
          exact FINSET_1.subset_isFinite hBsub_img (FINSET_1.image_isFinite hphi_ms.1 hFfin)
        let W := SETFAM_1.Intersect (productTop I Jtop).carrier B
        have hWFM : W ∈ CANTOR_1.FinMeetCl (productTop I Jtop).carrier A :=
          CANTOR_1.def3.mpr ⟨B, hBF, hBA, hBfin, rfl⟩
        have hmemW : ∀ h, h ∈ (productTop I Jtop).carrier → (h ∈ W ↔ ∀ i, i ∈ F → FUNCT_1.apply h i = one1) := by
          intro h hhP
          by_cases hB0 : B = (∅ : TarskiSet.{u})
          · have hW_eq : W = (productTop I Jtop).carrier := by change SETFAM_1.Intersect (productTop I Jtop).carrier B = _; rw [hB0]; exact SETFAM_1.def9_empty _
            rw [hW_eq]
            refine ⟨fun _ i hiF => ?_, fun _ => hhP⟩
            have hiI : i ∈ I := ((AXIOMS.sep_iff _ _ i).mp (hFS i hiF)).1
            have h1sub : TARSKI.singleton one1.{u} ⊆ (topAt Jtop i).carrier := by
              rw [topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI)]
              exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
            have hUsub : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ⊆ (productTop I Jtop).carrier := by
              rw [← th4 hJtop hTopJ hiI h1sub]
              intro z hz; change z ∈ CARD_3.product _; rw [← (CARD_3.def16 (PRALG_1.Carrier I Jtop) i).1]
              exact ((invimage_iff_apply (CARD_3.proj_isFunction _ _)).mp hz).1
            have hUA : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ∈ A :=
              (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUsub, i, hiI, rfl⟩
            have hmB : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ∈ B := (AXIOMS.sep_iff _ _ _).mpr ⟨hUA, i, hiF, rfl⟩; rw [hB0] at hmB; exact False.elim (not_mem_empty _ hmB)
          · rw [show W = SETFAM_1.meet B from SETFAM_1.def9 hB0, SETFAM_1.def1 hB0]
            constructor
            · intro hall i hiF
              have hiI : i ∈ I := ((AXIOMS.sep_iff _ _ i).mp (hFS i hiF)).1
              have h1sub : TARSKI.singleton one1.{u} ⊆ (topAt Jtop i).carrier := by
                rw [topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI)]
                exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
              have hUsub : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ⊆ (productTop I Jtop).carrier := by
                rw [← th4 hJtop hTopJ hiI h1sub]
                intro z hz; change z ∈ CARD_3.product _; rw [← (CARD_3.def16 (PRALG_1.Carrier I Jtop) i).1]
                exact ((invimage_iff_apply (CARD_3.proj_isFunction _ _)).mp hz).1
              have hUB : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier I Jtop) i (TARSKI.singleton one1)) ∈ B :=
                (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUsub, i, hiI, rfl⟩, i, hiF, rfl⟩
              have hhU := hall _ hUB
              rw [← th4 hJtop hTopJ hiI h1sub, projTop, invimage_iff_apply (CARD_3.proj_isFunction _ _)] at hhU
              have hdef := CARD_3.def16 (PRALG_1.Carrier I Jtop) i
              rw [hdef.2 h hhU.1] at hhU
              exact (TARSKI.def1 one1 _).mp hhU.2
            · intro hall U hUB
              obtain ⟨_, i, hiF, rfl⟩ := (AXIOMS.sep_iff _ _ U).mp hUB
              have hiI : i ∈ I := ((AXIOMS.sep_iff _ _ i).mp (hFS i hiF)).1
              have h1sub : TARSKI.singleton one1.{u} ⊆ (topAt Jtop i).carrier := by
                rw [topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI)]
                exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
              rw [← th4 hJtop hTopJ hiI h1sub, projTop, invimage_iff_apply (CARD_3.proj_isFunction _ _)]
              have hdef := CARD_3.def16 (PRALG_1.Carrier I Jtop) i
              exact ⟨hdef.1.symm ▸ hhP, by rw [hdef.2 h (hdef.1.symm ▸ hhP)]; exact (TARSKI.def1 one1 _).mpr (hall i hiF)⟩
        have hfW : f ∈ W := (hmemW f hfP).mpr fun i hiF => ((AXIOMS.sep_iff _ _ i).mp (hFS i hiF)).2
        have hWG : W ⊆ G := by
          intro h hhW
          have hhP : h ∈ (productTop I Jtop).carrier := (ZFMISC_1.def1 _ W).mp (hFMA_sub W hWFM) h hhW
          have hhT : h ∈ T.carrier := hTcar.symm ▸ hhP
          refine hGup (FUNCT_3.chi F I) h hgT hhT hgG ?_
          have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
          rw [h1]
          have hgR : FUNCT_3.chi F I ∈ (YELLOW_1.product I Jrel).carrier := by
            change _ ∈ CARD_3.product _; rw [hCar_eq]; exact show _ ∈ (productTop I Jtop).carrier from hTcar ▸ hgT
          have hhR : h ∈ (YELLOW_1.product I Jrel).carrier := by
            change _ ∈ CARD_3.product _; rw [hCar_eq]; exact hhP
          refine (prod_mapsTo_le_iff hgR hhR).mpr fun i hi => ?_
          have hgi : FUNCT_1.apply (FUNCT_3.chi F I) i ∈ ZFMISC_1.bool one1 := by
            rw [bool_one1_eq]; by_cases h' : i ∈ F
            · rw [(FUNCT_3.def3 hi).1 h']; exact (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
            · rw [(FUNCT_3.def3 hi).2 h']; exact (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
          have hhi : FUNCT_1.apply h i ∈ ZFMISC_1.bool one1 := by
            rw [bool_one1_eq]
            have := elem_apply_mem hJtop hTopJ hhP hi
            rwa [topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)] at this
          refine (YELLOW_1.th2 hgi hhi).mpr ?_
          by_cases hiF : i ∈ F
          · rw [(FUNCT_3.def3 hi).1 hiF, (hmemW h hhP).mp hhW i hiF]; exact fun _ z => z
          · rw [(FUNCT_3.def3 hi).2 hiF]; exact XBOOLE_1.th2
        exact ⟨W, hfW, (AXIOMS.sep_iff _ _ W).mpr ⟨hWFM, hWG⟩⟩
      · rintro ⟨W, hfW, hWY⟩
        exact ((AXIOMS.sep_iff _ _ W).mp hWY).2 f hfW
    have hFM_open : ∀ W, W ∈ CANTOR_1.FinMeetCl (productTop I Jtop).carrier A →
        W ∈ (productTop I Jtop).topology := by
      intro W hW
      exact CANTOR_1.th1 (CANTOR_1.FinMeetCl_isSubsetFamily _ _) W
        (CANTOR_1.th14 (fun x hx => by
          obtain ⟨hxB, i, hi, rfl⟩ := (AXIOMS.sep_iff _ _ x).mp hx
          refine (def2 ((ZFMISC_1.def1 _ _).mp hxB)).mpr ⟨i, hi, TARSKI.singleton one1, ?_, ?_, rfl⟩
          · rw [topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)]
            exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
          · rw [topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)]
            exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl))) W hW)
    obtain ⟨Y, hYF, hYFM, rfl⟩ := (CANTOR_1.def1 hFMA_sub).mp hG_in_Uni
    exact (productTop_isTopSpace I Jtop).2.1 Y hYF (fun W hW => hFM_open W (hYFM W hW))
  have hP_sub_T : (productTop I Jtop).topology ⊆ T.topology := by
    obtain ⟨G, hGbasis, hGFM⟩ := hA_pb_P.2.2
    have hFM_open_T : ∀ W, W ∈ CANTOR_1.FinMeetCl (productTop I Jtop).carrier A → W ∈ T.topology := by
      intro W hW
      obtain ⟨Y, hYF, hYA, hYfin, rfl⟩ := CANTOR_1.def3.mp hW
      exact FINSET_1.sch_Finite (fun B => SETFAM_1.Intersect (productTop I Jtop).carrier B ∈ T.topology)
        hYfin (by rw [SETFAM_1.def9_empty, ← hTcar]; exact hTtop.1) (fun a B haY _ ih => by
          have hBa : B ∪ TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty a (h0 ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
          have haSub : a ⊆ (productTop I Jtop).carrier := (ZFMISC_1.def1 _ a).mp (hYF a haY)
          have heq : SETFAM_1.Intersect (productTop I Jtop).carrier (B ∪ TARSKI.singleton a) =
              SETFAM_1.Intersect (productTop I Jtop).carrier B ∩ a := by
            rw [SETFAM_1.def9 hBa]
            by_cases hB0 : B = (∅ : TarskiSet.{u})
            · subst hB0; rw [SETFAM_1.def9_empty]
              apply TARSKI.th1; intro y; rw [SETFAM_1.def1 hBa, XBOOLE_0.def4]
              constructor
              · intro hy
                have hya := hy a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
                exact ⟨haSub y hya, hya⟩
              · rintro ⟨_, hya⟩ z hz
                rcases (XBOOLE_0.def3 _ _ z).mp hz with hzB | hza
                · exact False.elim (not_mem_empty z hzB)
                · exact (TARSKI.def1 a z).mp hza ▸ hya
            · rw [SETFAM_1.def9 hB0]
              apply TARSKI.th1; intro y; rw [SETFAM_1.def1 hBa, XBOOLE_0.def4, SETFAM_1.def1 hB0]
              constructor
              · intro hy
                exact ⟨fun z hz => hy z ((XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)),
                       hy a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))⟩
              · rintro ⟨hyB, hya⟩ z hz
                rcases (XBOOLE_0.def3 _ _ z).mp hz with hzB | hza
                · exact hyB z hzB
                · exact (TARSKI.def1 a z).mp hza ▸ hya
          rw [heq]
          exact hTtop.2.2 _ _ ((ZFMISC_1.def1 _ _).mp (T.topology_family _ ih)) (hTcar.symm ▸ haSub) ih (hA_open_T a (hYA a haY)))
    intro U hU
    obtain ⟨Y, hYF, hYG, rfl⟩ := (CANTOR_1.def1 hGbasis.1).mp (hGbasis.2.2 U hU)
    exact hTtop.2.1 Y (hTcar.symm ▸ hYF) (fun W hW => hFM_open_T W (hGFM W (hYG W hW)))
  exact XBOOLE_0.def10.mpr ⟨hT_sub_P, hP_sub_T⟩

/-- `WAYBEL18:16` (`Th16`) — two `TopSpace`s with equal carrier and topology have the same injectivity. -/
theorem th16 {T S : TopStruct.{u}}
    (hcar : T.carrier = S.carrier) (htop : T.topology = S.topology)
    (hinj : isInjective T) :
    isInjective S := by
  have heq : T = S := by
    cases T with
    | mk sT tT fT =>
      cases S with
      | mk sS tS fS =>
        cases sT; cases sS; simp_all
  exact heq ▸ hinj

/-- `WAYBEL18:17` (Gierz et al. II-3 Lemma 3.4(i) part II) —
every Scott `TopAugmentation` of `product (I --> BoolePoset 1)` is injective. -/
theorem th17 {I : TarskiSet.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hAug : YELLOW_9.isTopAugmentation
      (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset one1)))) T)
    (hSc : WAYBEL11.isScott T) :
    isInjective T.toTopStruct := by
  let Jtop := FUNCOP_1.mapsTo I (encodeTopStruct (Sierpinski_Space.{u}))
  have hJtop : PBOOLE.isManySortedSet I Jtop := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hTopJ : isTopStructYielding Jtop := mapsTo_TopStructYielding I (Sierpinski_Space.{u})
  have hneJ : isNonEmptyTopYielding Jtop := mapsTo_nonEmpty_top I Sierpinski_Space_nonempty
  have hPinj : isInjective (productTop I Jtop) :=
    th7 hJtop hTopJ hneJ fun i hi => by
      rw [topAt_encode hJtop hTopJ hi (FUNCOP_1.th7 hi)]
      exact Sierpinski_Space_isInjective
  have htop_eq : (productTop I Jtop).topology = T.topology := (th15 hIne hAug hSc).symm
  let Jrel := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset one1))
  have hCR := Carrier_mapsTo_relStr_ms I (YELLOW_1.BoolePoset one1)
  have hCT := Carrier_isManySortedSet hJtop hTopJ
  have hCar_eq : PRALG_1.Carrier I Jrel = PRALG_1.Carrier I Jtop := by
    refine FUNCT_1.th2 hCR.1 hCT.1 (hCR.2.trans hCT.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hCR.2 ▸ hi
    rw [Carrier_mapsTo_relStr_apply (YELLOW_1.BoolePoset one1) hiI,
        Carrier_apply_topAt hJtop hTopJ hiI,
        topAt_encode hJtop hTopJ hiI (FUNCOP_1.th7 hiI),
        YELLOW_1.BoolePoset_carrier, bool_one1_eq]; rfl
  have hcar_eq : (productTop I Jtop).carrier = T.carrier := by
    have h1 : T.toRelStr = YELLOW_1.product I Jrel := hAug
    calc (productTop I Jtop).carrier = CARD_3.product (PRALG_1.Carrier I Jtop) := rfl
      _ = CARD_3.product (PRALG_1.Carrier I Jrel) := by rw [← hCar_eq]
      _ = (YELLOW_1.product I Jrel).carrier := rfl
      _ = T.toRelStr.carrier := by rw [← h1]
      _ = T.carrier := rfl
  exact th16 hcar_eq htop_eq hPinj

/-- `WAYBEL18:18` (`Th18`, Gierz et al. II-3 Lemma 3.4(ii)) —
every `T_0-TopSpace` embeds homeomorphically into a power of `Sierpinski_Space`. -/
theorem th18 {T : TopStruct.{u}} (hT0 : T_0TOPSP.isT0TopSpace T) :
    ∃ M, M ≠ (∅ : TarskiSet.{u}) ∧
      ∃ f, FUNCT_2.isFunctionOf f T.carrier
          (productTop M (FUNCOP_1.mapsTo M (encodeTopStruct (Sierpinski_Space.{u})))).carrier ∧
        TOPS_2.isHomeomorphism T
          (Image (productTop M (FUNCOP_1.mapsTo M (encodeTopStruct (Sierpinski_Space.{u})))) f)
          (corestr f) := by
  have ⟨hTne, hT, hT_isT0⟩ := hT0
  let M := T.topology
  have hMne : M ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty T.carrier (h0 ▸ hT.1)
  let J := FUNCOP_1.mapsTo M (encodeTopStruct (Sierpinski_Space.{u}))
  have hJ : PBOOLE.isManySortedSet M J := ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have hTopJ : isTopStructYielding J := mapsTo_TopStructYielding M (Sierpinski_Space.{u})
  have hneJ : isNonEmptyTopYielding J := mapsTo_nonEmpty_top M Sierpinski_Space_nonempty
  have hC := Carrier_isManySortedSet hJ hTopJ
  have hPne := productTop_nonempty hJ hTopJ hneJ
  let f := PBOOLE.msLambda T.carrier (fun x => PBOOLE.msLambda M (fun U => (open Classical in if x ∈ U then one1 else zero0)))
  have hf_ms := PBOOLE.msLambda_isManySortedSet T.carrier
    (fun x => PBOOLE.msLambda M (fun U => (open Classical in if x ∈ U then one1 else zero0)))
  have hf_val : ∀ x, x ∈ T.carrier → FUNCT_1.apply f x ∈ (productTop M J).carrier := by
    intro x hx
    rw [PBOOLE.msLambda_apply _ hx]
    have hms := PBOOLE.msLambda_isManySortedSet M (fun U => (open Classical in if x ∈ U then one1 else zero0))
    refine (CARD_3.def5 hC.1 _).mpr ⟨_, hms.1, rfl, by rw [hms.2, hC.2], fun U hU => ?_⟩
    rw [hC.2] at hU
    rw [PBOOLE.msLambda_apply _ hU, Carrier_apply_topAt hJ hTopJ hU,
        topAt_encode hJ hTopJ hU (FUNCOP_1.th7 hU)]
    by_cases hxU : x ∈ U
    · rw [ite_eq_left hxU]; exact show one1 ∈ (Sierpinski_Space.{u}).carrier from (TARSKI.def2 zero0 one1 one1).mpr (Or.inr rfl)
    · rw [ite_eq_right hxU]; exact show zero0 ∈ (Sierpinski_Space.{u}).carrier from (TARSKI.def2 zero0 one1 zero0).mpr (Or.inl rfl)
  have hf_fn : FUNCT_2.isFunctionOf f T.carrier (productTop M J).carrier := by
    refine ⟨⟨hf_ms.1, fun p hp => ?_⟩, fun _ => hf_ms.2, fun h0 => False.elim (hPne h0)⟩
    obtain ⟨x, y, rfl⟩ := hf_ms.1.1 p hp
    have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
    have hxT : x ∈ T.carrier := hf_ms.2 ▸ hxdom
    have hy : y = FUNCT_1.apply f x := hf_ms.1.2 x y _ hp (FUNCT_1.def2.1 hxdom)
    rw [hy]; exact ZFMISC_1.th87.mpr ⟨hxT, hf_val x hxT⟩
  have hf_cont : PRE_TOPC.isContinuous T (productTop M J) f := by
    refine (th6 hT hJ hTopJ hneJ hf_fn).mpr fun U hU => ?_
    have htopU : topAt J U = Sierpinski_Space.{u} := topAt_encode hJ hTopJ hU (FUNCOP_1.th7 hU)
    have hpi := projTop_isFunctionOf hJ hTopJ hU
    have hcomp : FUNCT_2.isFunctionOf (RELAT_1.comp f (projTop M J U)) T.carrier (topAt J U).carrier :=
      ⟨⟨FUNCT_1.comp_isFunction hf_fn.1.1 hpi.1.1, RELSET_1.comp_isRelationOf hf_fn.1.2 hpi.1.2⟩,
       FUNCT_2.th13 hf_fn.1.2 hf_fn.2 hpi.1.2 hpi.2 (fun h => False.elim (hPne h))⟩
    rw [TOPS_2.th43 hcomp (fun h => False.elim (topAt_nonempty hJ hTopJ hneJ hU h))]
    intro V _ hVo
    rw [htopU] at hVo
    have hdomc : RELAT_1.dom (RELAT_1.comp f (projTop M J U)) = T.carrier :=
      hcomp.2.1 (topAt_nonempty hJ hTopJ hneJ hU)
    have happ_c : ∀ x, x ∈ T.carrier →
        FUNCT_1.apply (RELAT_1.comp f (projTop M J U)) x = (open Classical in if x ∈ U then one1 else zero0) := by
      intro x hx
      rw [FUNCT_1.th13 hf_fn.1.1.2 hpi.1.1.2 (hf_ms.2.symm ▸ hx)]
      have hdef := CARD_3.def16 (PRALG_1.Carrier M J) U
      change FUNCT_1.apply (CARD_3.proj (PRALG_1.Carrier M J) U) (FUNCT_1.apply f x) = _
      rw [hdef.2 _ (hdef.1.symm ▸ hf_val x hx), PBOOLE.msLambda_apply _ hx, PBOOLE.msLambda_apply _ hU]
    rcases mem_Sierpinski_topology.mp hVo with rfl | rfl | rfl
    · have h0 : RELAT_1.invimage (RELAT_1.comp f (projTop M J U)) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro x; rw [invimage_iff_apply hcomp.1.1]
        exact ⟨fun h => False.elim (not_mem_empty _ h.2), fun h => False.elim (not_mem_empty x h)⟩
      rw [h0]; exact PRE_TOPC.th1 hT
    · have hUeq : RELAT_1.invimage (RELAT_1.comp f (projTop M J U)) (TARSKI.singleton one1) = U := by
        apply TARSKI.th1; intro x; rw [invimage_iff_apply hcomp.1.1, hdomc, TARSKI.def1]
        constructor
        · rintro ⟨hxT, heq⟩
          rw [happ_c x hxT] at heq
          by_cases hxU : x ∈ U
          · exact hxU
          · rw [ite_eq_right hxU] at heq; exact False.elim (zero0_ne_one1 heq)
        · intro hxU
          have hxT : x ∈ T.carrier := (ZFMISC_1.def1 _ U).mp (T.topology_family U hU) x hxU
          exact ⟨hxT, by rw [happ_c x hxT, ite_eq_left hxU]⟩
      rw [hUeq]; exact hU
    · have hTeq : RELAT_1.invimage (RELAT_1.comp f (projTop M J U)) (TARSKI.upair zero0 one1) = T.carrier := by
        apply TARSKI.th1; intro x; rw [invimage_iff_apply hcomp.1.1, hdomc]
        exact ⟨fun h => h.1, fun hxT => ⟨hxT, by
          have := funcOf_apply_mem hcomp (topAt_nonempty hJ hTopJ hneJ hU) hxT
          rwa [htopU] at this⟩⟩
      rw [hTeq]; exact hT.1
  have hf_11 : FUNCT_1.isOneToOne f := by
    intro x y hx hy heq
    have hxT : x ∈ T.carrier := hf_ms.2 ▸ hx
    have hyT : y ∈ T.carrier := hf_ms.2 ▸ hy
    have hT_not_empty : ¬ XBOOLE_0.isEmpty T.carrier := fun h =>
      hTne (TARSKI.th1 fun z => ⟨fun hz => False.elim (((XBOOLE_0.def1 _).mp h) ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    refine hT_isT0 x y (Or.inr ⟨hT_not_empty, hxT⟩) (Or.inr ⟨hT_not_empty, hyT⟩) fun U _ hUo => ?_
    have hfxU := congrArg (fun g => FUNCT_1.apply g U) heq
    rw [PBOOLE.msLambda_apply _ hxT, PBOOLE.msLambda_apply _ hyT,
        PBOOLE.msLambda_apply _ hUo, PBOOLE.msLambda_apply _ hUo] at hfxU
    constructor
    · intro hxU
      rw [ite_eq_left hxU] at hfxU
      exact Classical.byContradiction fun hyU => by rw [ite_eq_right hyU] at hfxU; exact zero0_ne_one1 hfxU.symm
    · intro hyU
      rw [ite_eq_left hyU] at hfxU
      exact Classical.byContradiction fun hxU => by rw [ite_eq_right hxU] at hfxU; exact zero0_ne_one1 hfxU
  have hcf := corestr_isFunctionOf (X := T.toOneSorted) hPne hf_fn
  have hcf_cont := th10 hTne hPne hf_fn hf_cont
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv (corestr f)) (Image (productTop M J) f).carrier T.carrier := by
    have hfn_inv := FUNCT_1.inv_isFunction hf_fn.1.1 hf_11
    refine ⟨⟨hfn_inv, fun p hp => ?_⟩, fun _ => (FUNCT_1.th33 hf_11).1.symm, fun h0 => False.elim (hTne h0)⟩
    obtain ⟨y, x, rfl⟩ := hfn_inv.1 p hp
    have hxy : TARSKI.pair x y ∈ f := (RELAT_1.def7 f y x).mp hp
    have hx : x ∈ T.carrier := hf_ms.2 ▸ ((RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩)
    have hy : y ∈ RELAT_1.rng f := (XTUPLE_0.def5 f y).mpr ⟨x, hxy⟩
    exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
  have hinv_cont : PRE_TOPC.isContinuous (Image (productTop M J) f) T (FUNCT_1.inv (corestr f)) := by
    rw [TOPS_2.th43 hinv_fn (fun h => False.elim (hTne h))]
    intro U _ hUo
    have htopU : topAt J U = Sierpinski_Space.{u} := topAt_encode hJ hTopJ hUo (FUNCOP_1.th7 hUo)
    have h1sub : TARSKI.singleton one1.{u} ⊆ (topAt J U).carrier := by
      rw [htopU]; exact fun z hz => show z ∈ TARSKI.upair zero0 one1 from (TARSKI.def2 zero0 one1 z).mpr (Or.inr ((TARSKI.def1 one1 z).mp hz))
    have hWUopen : PRE_TOPC.isOpen (productTop M J) (RELAT_1.invimage (projTop M J U) (TARSKI.singleton one1)) :=
      (TOPS_2.th43 (projTop_isFunctionOf hJ hTopJ hUo) (fun h => False.elim (topAt_nonempty hJ hTopJ hneJ hUo h))).mp
        (th5 hJ hTopJ hneJ hUo) _ h1sub (by rw [htopU]; exact mem_Sierpinski_topology.mpr (Or.inr (Or.inl rfl)))
    have hWUsub : RELAT_1.invimage (projTop M J U) (TARSKI.singleton one1) ⊆ (productTop M J).carrier := by
      intro z hz; change z ∈ CARD_3.product _; rw [← (CARD_3.def16 (PRALG_1.Carrier M J) U).1]
      exact ((invimage_iff_apply (CARD_3.proj_isFunction _ _)).mp hz).1
    have heq : RELAT_1.invimage (FUNCT_1.inv (corestr f)) U =
        RELAT_1.invimage (projTop M J U) (TARSKI.singleton one1) ∩ RELAT_1.rng f := by
      apply TARSKI.th1; intro y
      rw [invimage_iff_apply hinv_fn.1.1, hinv_fn.2.1 hTne, XBOOLE_0.def4,
          projTop, invimage_iff_apply (CARD_3.proj_isFunction _ _)]
      have hdef := CARD_3.def16 (PRALG_1.Carrier M J) U
      constructor
      · rintro ⟨hyR, hinvU⟩
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf_fn.1.1.2).mp hyR
        have hxT : x ∈ T.carrier := hf_ms.2 ▸ hxdom
        have hfx_inv : FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f x) = x := (FUNCT_1.th34 hf_fn.1.1 hf_11 hxdom).1
        rw [corestr, hfx_inv] at hinvU
        refine ⟨⟨hdef.1.symm ▸ hf_val x hxT, ?_⟩, hyR⟩
        rw [hdef.2 _ (hdef.1.symm ▸ hf_val x hxT), PBOOLE.msLambda_apply _ hxT, PBOOLE.msLambda_apply _ hUo, ite_eq_left hinvU]
        exact (TARSKI.def1 one1 one1).mpr rfl
      · rintro ⟨⟨hydom, h1⟩, hyR⟩
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf_fn.1.1.2).mp hyR
        have hxT : x ∈ T.carrier := hf_ms.2 ▸ hxdom
        rw [hdef.2 _ hydom, PBOOLE.msLambda_apply _ hxT, PBOOLE.msLambda_apply _ hUo, TARSKI.def1] at h1
        have hxU : x ∈ U := Classical.byContradiction fun hxU => by rw [ite_eq_right hxU] at h1; exact zero0_ne_one1 h1
        have hfx_inv : FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f x) = x := (FUNCT_1.th34 hf_fn.1.1 hf_11 hxdom).1
        exact ⟨hyR, by rw [corestr, hfx_inv]; exact hxU⟩
    rw [heq]
    have hsubI : RELAT_1.invimage (projTop M J U) (TARSKI.singleton one1) ∩ RELAT_1.rng f ⊆ (Image (productTop M J) f).carrier :=
      fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsubI,
      RELAT_1.invimage (projTop M J U) (TARSKI.singleton one1), hWUsub, hWUopen, rfl⟩
  refine ⟨M, hMne, f, hf_fn, hcf, hf_ms.2, rfl, hf_11, hcf_cont, hinv_cont⟩

/-- `WAYBEL18:19` (`Th19`, Gierz et al. II-3 Lemma 3.4(iii)) —
every injective `T_0-TopSpace` is a retract of a power of `Sierpinski_Space`. -/
theorem th19 {T : TopStruct.{u}} (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : isInjective T) :
    ∃ M, M ≠ (∅ : TarskiSet.{u}) ∧
      isRetractOf T (productTop M (FUNCOP_1.mapsTo M (encodeTopStruct (Sierpinski_Space.{u})))) := by
  obtain ⟨M, hMne, f, hf, hhom⟩ := th18 hT0
  let J := FUNCOP_1.mapsTo M (encodeTopStruct (Sierpinski_Space.{u}))
  have hJ : PBOOLE.isManySortedSet M J := ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have hTopJ : isTopStructYielding J := mapsTo_TopStructYielding M (Sierpinski_Space.{u})
  have hneJ : isNonEmptyTopYielding J := mapsTo_nonEmpty_top M Sierpinski_Space_nonempty
  exact ⟨M, hMne, th11 hT0.1 hT0.2.1 hTinj (productTop_nonempty hJ hTopJ hneJ) (productTop_isTopSpace M J) hf hhom⟩

end WAYBEL18
