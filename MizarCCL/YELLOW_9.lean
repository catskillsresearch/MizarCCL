module

public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL_9
public import MizarCCL.YELLOW_6
public import MizarCCL.BORSUK_1
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_2
public import MizarCCL.TOPS_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.SETFAM_1
public import MizarCCL.FINSET_1

@[expose] public section

/-!
# YELLOW_9 — Bases and Refinements of Topologies

Translates Mizar article `YELLOW_9` (Grzegorz Bancerek) into standalone Lean 4 over `TarskiSet`.

Covers:
- Definitions 1–6: `incl`, `plusId`, `oppPlusId`, `isTopAugmentation`, `isTopExtension`, `isRefinement`.
- Theorems `th1`–`th61` (all 61 theorems, 0 canceled), covering complements, principal filters/ideals,
  `UniCl`/`FinMeetCl` algebra, bases and prebases, continuity and net convergence via prebases,
  product topology bases/prebases, topological augmentations, extensions, and refinements.
-/

namespace YELLOW_9

open ORDERS_2 LATTICE3

local notation:50 a:51 " ≤[" R "] " b:51 => ORDERS_2.le R a b

private theorem mem_binter_iff {A B x : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_bunion_iff {A B x : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_sdiff_iff {A B x : TarskiSet.{u}} : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B :=
  XBOOLE_0.def5 A B x

private theorem mem_singleton_iff {a x : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem mem_upair_iff {a b x : TarskiSet.{u}} : x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem mem_bool_iff {X A : TarskiSet.{u}} : A ∈ ZFMISC_1.bool X ↔ A ⊆ X :=
  ZFMISC_1.def1 X A

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_Intersect_iff {X A z : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    z ∈ SETFAM_1.Intersect X A ↔ z ∈ X ∧ ∀ B, B ∈ A → z ∈ B := by
  exact Classical.byCases
    (fun hA0 : A = (∅ : TarskiSet.{u}) => by
      subst hA0; rw [SETFAM_1.def9_empty _]
      exact ⟨fun hz => ⟨hz, fun B hB => absurd hB (not_mem_empty B)⟩, fun h => h.1⟩)
    (fun hAne : A ≠ (∅ : TarskiSet.{u}) => by
      rw [SETFAM_1.def9 hAne, SETFAM_1.def1 hAne]
      obtain ⟨B0, hB0⟩ := XBOOLE_0.th7 hAne
      exact ⟨fun hall => ⟨mem_bool_iff.mp (hA B0 hB0) z (hall B0 hB0), hall⟩, fun h => h.2⟩)

private theorem Intersect_sub {X A : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X A ⊆ X := fun _ hz => ((mem_Intersect_iff hA).mp hz).1

private theorem Intersect_bunion {X A B : TarskiSet.{u}}
    (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X (A ∪ B) = SETFAM_1.Intersect X A ∩ SETFAM_1.Intersect X B := by
  have hAB : A ∪ B ⊆ ZFMISC_1.bool X := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h; exact hA U h; exact hB U h
  apply TARSKI.extensionality; intro z
  rw [mem_binter_iff, mem_Intersect_iff hAB, mem_Intersect_iff hA, mem_Intersect_iff hB]
  constructor
  · rintro ⟨hzX, hall⟩
    exact ⟨⟨hzX, fun U hU => hall U (mem_bunion_iff.mpr (Or.inl hU))⟩,
      ⟨hzX, fun U hU => hall U (mem_bunion_iff.mpr (Or.inr hU))⟩⟩
  · rintro ⟨⟨hzX, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hzX, fun U hU => by rcases mem_bunion_iff.mp hU with h | h; exact h1 U h; exact h2 U h⟩

/-! ## Section 1: Complements, Principal Filters/Ideals, and Inclusion Nets (Def1–Def3, Th1–Th7) -/

/-- YELLOW_9:1: y ∈ (uparrow x)` iff ¬ (x ≤ y). -/
theorem th1 {R : ORDERS_2.RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier) :
    y ∈ R.carrier \ WAYBEL_0.uparrowPt R x ↔ ¬ (x ≤[R] y) := by
  rw [mem_sdiff_iff, WAYBEL_0.th18 hx hy]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- YELLOW_9:2: For a function f : S → T and X ⊆ T, (f"X)` = f"(X`). -/
theorem th2 {S T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f X : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    S.carrier \ RELAT_1.invimage f X = RELAT_1.invimage f (T.carrier \ X) := by
  apply TARSKI.extensionality; intro x
  rw [mem_sdiff_iff, RELAT_1.def14, RELAT_1.def14]
  constructor
  · rintro ⟨hxS, hnot⟩
    have hxdom : x ∈ RELAT_1.dom f := (hf.2.1 hTne).symm ▸ hxS
    have hfxT : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hf hTne hxS
    refine ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdom, rfl⟩,
      mem_sdiff_iff.mpr ⟨hfxT, fun hfxX => hnot ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdom, rfl⟩, hfxX⟩⟩⟩
  · rintro ⟨y, hxy, hyDiff⟩
    have ⟨hxdom, hy_eq⟩ := (FUNCT_1.th1 hf.1.1.2).mp hxy
    have hxS : x ∈ S.carrier := (hf.2.1 hTne) ▸ hxdom
    refine ⟨hxS, fun ⟨z, hxz, hzX⟩ => ?_⟩
    have hz_eq := ((FUNCT_1.th1 hf.1.1.2).mp hxz).2
    rw [hy_eq, ← hz_eq] at hyDiff
    exact (mem_sdiff_iff.mp hyDiff).2 hzX

/-- YELLOW_9:3: COMPLEMENT F = { a` | a ∈ F }. -/
theorem th3 {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}} (hF : F ⊆ ZFMISC_1.bool T.carrier) :
    SETFAM_1.complement T.carrier F =
      AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun b => ∃ a, a ∈ F ∧ b = T.carrier \ a) := by
  apply TARSKI.extensionality; intro b
  rw [AXIOMS.sep_iff]
  constructor
  · intro hb
    have hbsub : b ⊆ T.carrier := mem_bool_iff.mp ((SETFAM_1.complement_sep T.carrier F).1 b hb)
    have hcompF : T.carrier \ b ∈ F := (SETFAM_1.def7 hbsub).mp hb
    refine ⟨mem_bool_iff.mpr hbsub, T.carrier \ b, hcompF, ?_⟩
    apply TARSKI.extensionality; intro z
    rw [mem_sdiff_iff, mem_sdiff_iff]
    exact ⟨fun hz => ⟨hbsub z hz, fun h => h.2 hz⟩, fun ⟨hzT, hnot⟩ => Classical.byContradiction fun hzb => hnot ⟨hzT, hzb⟩⟩
  · rintro ⟨hbB, a, haF, rfl⟩
    have hasub : a ⊆ T.carrier := mem_bool_iff.mp (hF a haF)
    apply (SETFAM_1.def7 (mem_bool_iff.mp hbB)).mpr
    have heq : T.carrier \ (T.carrier \ a) = a := by
      apply TARSKI.extensionality; intro z
      rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzT, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzT, hza⟩,
        fun hza => ⟨hasub z hza, fun h => h.2 hza⟩⟩
    change T.carrier \ (T.carrier \ a) ∈ F; rw [heq]; exact haF

/-- YELLOW_9:4: uparrow F = union { uparrow x | x ∈ F } and downarrow F = union { downarrow x | x ∈ F }. -/
theorem th4 {R : ORDERS_2.RelStr.{u}} {F : TarskiSet.{u}} (hF : F ⊆ R.carrier) :
    WAYBEL_0.uparrow R F =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun U => ∃ x, x ∈ F ∧ U = WAYBEL_0.uparrowPt R x)) ∧
    WAYBEL_0.downarrow R F =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun U => ∃ x, x ∈ F ∧ U = WAYBEL_0.downarrowPt R x)) := by
  constructor
  · apply TARSKI.extensionality; intro y
    rw [TARSKI.def4, WAYBEL_0.uparrow, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hyR, x, hxR, hxy, hxF⟩
      exact ⟨WAYBEL_0.uparrowPt R x, (WAYBEL_0.th18 hxR hyR).mpr hxy,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1), x, hxF, rfl⟩⟩
    · rintro ⟨U, hyU, hU⟩
      obtain ⟨x, hxF, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
      have hyR : y ∈ R.carrier := ((AXIOMS.sep_iff _ _ y).mp hyU).1
      exact ⟨hyR, x, hF x hxF, (WAYBEL_0.th18 (hF x hxF) hyR).mp hyU, hxF⟩
  · apply TARSKI.extensionality; intro y
    rw [TARSKI.def4, WAYBEL_0.downarrow, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hyR, x, hxR, hyx, hxF⟩
      exact ⟨WAYBEL_0.downarrowPt R x, (WAYBEL_0.th17 hxR hyR).mpr hyx,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1), x, hxF, rfl⟩⟩
    · rintro ⟨U, hyU, hU⟩
      obtain ⟨x, hxF, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
      have hyR : y ∈ R.carrier := ((AXIOMS.sep_iff _ _ y).mp hyU).1
      exact ⟨hyR, x, hF x hxF, (WAYBEL_0.th17 (hF x hxF) hyR).mp hyU, hxF⟩

/-- YELLOW_9:5: Intersect { (uparrow x)` | x ∈ F } = (uparrow F)`. -/
theorem th5 {R : ORDERS_2.RelStr.{u}} {F : TarskiSet.{u}} (hF : F ⊆ R.carrier) :
    let A := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun U => ∃ x, x ∈ F ∧ U = R.carrier \ WAYBEL_0.uparrowPt R x)
    SETFAM_1.Intersect R.carrier A = R.carrier \ WAYBEL_0.uparrow R F := by
  intro A
  have hA : A ⊆ ZFMISC_1.bool R.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  apply TARSKI.extensionality; intro y
  rw [mem_Intersect_iff hA, mem_sdiff_iff, WAYBEL_0.uparrow, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hyR, hall⟩
    refine ⟨hyR, fun ⟨_, x, hxR, hxy, hxF⟩ => ?_⟩
    have hU : R.carrier \ WAYBEL_0.uparrowPt R x ∈ A :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr XBOOLE_1.th36, x, hxF, rfl⟩
    exact (mem_sdiff_iff.mp (hall _ hU)).2 ((WAYBEL_0.th18 hxR hyR).mpr hxy)
  · rintro ⟨hyR, hnot⟩
    refine ⟨hyR, fun U hUA => ?_⟩
    obtain ⟨x, hxF, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUA).2
    refine mem_sdiff_iff.mpr ⟨hyR, fun hyU => hnot ⟨hyR, x, hF x hxF, (WAYBEL_0.th18 (hF x hxF) hyR).mp hyU, hxF⟩⟩

/-- YELLOW_9:def 1: incl(S, R) = id (carrier of S) as a function from S to R. -/
noncomputable def incl (S : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  RELAT_1.id S.carrier

theorem incl_isFunctionOf {S R : ORDERS_2.RelStr.{u}} (hsub : S.carrier ⊆ R.carrier)
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (incl S) S.carrier R.carrier :=
  ⟨⟨FUNCT_1.id_isFunction S.carrier, fun p hp => by
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation S.carrier) p hp
    have ⟨ha, hab⟩ := (RELAT_1.def10 S.carrier a b).mp hp
    exact ZFMISC_1.th87.mpr ⟨ha, hsub b (hab ▸ ha)⟩⟩,
   fun _ => RELAT_1.id_dom S.carrier, fun h0 => absurd h0 hRne⟩

/-- YELLOW_9:def 2: X+id — the identity net on subrelstr X in R. -/
noncomputable def plusId {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) : WAYBEL_0.NetStr R.toOneSorted where
  toRelStr := YELLOW_0.subrelstr R X
  mapping := RELAT_1.id X
  mapping_fn := incl_isFunctionOf (S := YELLOW_0.subrelstr R X) hX hRne

/-- YELLOW_9:def 3: X opp+id — the identity net on (subrelstr X) opp in R. -/
noncomputable def oppPlusId {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) : WAYBEL_0.NetStr R.toOneSorted where
  toRelStr := LATTICE3.dualRelStr (YELLOW_0.subrelstr R X)
  mapping := RELAT_1.id X
  mapping_fn := incl_isFunctionOf (S := LATTICE3.dualRelStr (YELLOW_0.subrelstr R X)) hX hRne

/-- YELLOW_9:6: Properties of X+id. -/
theorem th6 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) :
    (plusId hRne hX).carrier = X ∧
      (∀ x, x ∈ X → FUNCT_1.apply (plusId hRne hX).mapping x = x) :=
  ⟨rfl, fun _ hx => FUNCT_1.th18 hx⟩

/-- YELLOW_9:7: Properties of X opp+id. -/
theorem th7 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) :
    (oppPlusId hRne hX).carrier = X ∧
      (∀ x, x ∈ X → FUNCT_1.apply (oppPlusId hRne hX).mapping x = x) :=
  ⟨rfl, fun _ hx => FUNCT_1.th18 hx⟩

/-! ## Section 2: Empty/Singleton TopSpaces and UniCl / FinMeetCl Algebra (Th8–Th21) -/

/-- YELLOW_9:8: An empty TopSpace has topology {∅}. -/
theorem th8 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (he : T.carrier = (∅ : TarskiSet.{u})) :
    T.topology = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro A
  rw [mem_singleton_iff]
  constructor
  · intro hA
    have hAsub : A ⊆ (∅ : TarskiSet.{u}) := he ▸ mem_bool_iff.mp (T.topology_family A hA)
    exact XBOOLE_1.th3 hAsub
  · rintro rfl; exact he ▸ hT.1

/-- YELLOW_9:9: A 1-element TopSpace has discrete topology bool {x} = {∅, {x}}. -/
theorem th9 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x : TarskiSet.{u}}
    (hcar : T.carrier = TARSKI.singleton x) :
    T.topology = ZFMISC_1.bool T.carrier ∧ T.topology = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x) := by
  have h1 : T.topology = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x) := by
    apply TARSKI.extensionality; intro A
    rw [mem_upair_iff]
    constructor
    · intro hA
      have hAsub : A ⊆ TARSKI.singleton x := hcar ▸ mem_bool_iff.mp (T.topology_family A hA)
      exact (ZFMISC_1.th33).mp hAsub
    · rintro (rfl | rfl)
      · exact PRE_TOPC.th1 hT
      · exact hcar ▸ hT.1
  have h2 : ZFMISC_1.bool T.carrier = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x) := by
    rw [hcar]; exact ZFMISC_1.th24
  exact ⟨h1.trans h2.symm, h1⟩

/-- YELLOW_9:10: In a 1-element TopSpace, {carrier} is a Basis and ∅ and {∅} are prebases. -/
theorem th10 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x : TarskiSet.{u}}
    (hcar : T.carrier = TARSKI.singleton x) :
    CANTOR_1.isBasis T (TARSKI.singleton T.carrier) ∧
      CANTOR_1.isPrebasis T (∅ : TarskiSet.{u}) ∧
      CANTOR_1.isPrebasis T (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  have ⟨_, hTop⟩ := th9 hT hcar
  have hB : CANTOR_1.isBasis T (TARSKI.singleton T.carrier) := by
    have hsub : TARSKI.singleton T.carrier ⊆ ZFMISC_1.bool T.carrier := fun A hA => by
      rw [mem_singleton_iff.mp hA]; exact mem_bool_iff.mpr (fun _ h => h)
    refine ⟨hsub, fun A hA => by rw [mem_singleton_iff.mp hA]; exact hT.1, fun O hO => ?_⟩
    rw [hTop, mem_upair_iff] at hO
    apply (CANTOR_1.def1 hsub).mpr
    rcases hO with rfl | rfl
    · exact ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _), ZFMISC_1.th2.symm⟩
    · refine ⟨TARSKI.singleton T.carrier, hsub, fun _ h => h, ?_⟩
      rw [ZFMISC_1.th25, hcar]
  refine ⟨hB, ?_, ?_⟩
  · refine ⟨fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
      TARSKI.singleton T.carrier, hB, fun A hA => ?_⟩
    rw [mem_singleton_iff.mp hA]
    exact CANTOR_1.def3.mpr ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
      FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩
  · have hSsub : TARSKI.singleton (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool T.carrier := fun A hA => by
      rw [mem_singleton_iff.mp hA]; exact mem_bool_iff.mpr (fun _ h => absurd h (not_mem_empty _))
    refine ⟨hSsub, fun A hA => by rw [mem_singleton_iff.mp hA]; exact PRE_TOPC.th1 hT,
      TARSKI.singleton T.carrier, hB, fun A hA => ?_⟩
    rw [mem_singleton_iff.mp hA]
    exact CANTOR_1.def3.mpr ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
      FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩

/-- YELLOW_9:11: For A = {Y} ⊆ bool X, FinMeetCl X A = {Y, X} and UniCl X A = {Y, ∅}. -/
theorem th11 {X Y : TarskiSet.{u}} (hY : Y ⊆ X) :
    CANTOR_1.FinMeetCl X (TARSKI.singleton Y) = TARSKI.upair Y X ∧
      CANTOR_1.UniCl X (TARSKI.singleton Y) = TARSKI.upair Y (∅ : TarskiSet.{u}) := by
  have hA : TARSKI.singleton Y ⊆ ZFMISC_1.bool X := fun A hA => by rw [mem_singleton_iff.mp hA]; exact mem_bool_iff.mpr hY
  constructor
  · apply TARSKI.extensionality; intro Z
    rw [CANTOR_1.def3, mem_upair_iff]
    constructor
    · rintro ⟨F, _, hFA, _, rfl⟩
      rcases (ZFMISC_1.th33).mp hFA with rfl | rfl
      · exact Or.inr (SETFAM_1.def9_empty _)
      · exact Or.inl (by
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff hA]
          exact ⟨fun h => h.2 Y (mem_singleton_iff.mpr rfl),
            fun hz => ⟨hY z hz, fun B hB => (mem_singleton_iff.mp hB).symm ▸ hz⟩⟩)
    · rintro (hZ | hZ)
      · rw [hZ]; refine ⟨TARSKI.singleton Y, hA, fun _ h => h, FINSET_1.singleton_isFinite Y, ?_⟩
        apply TARSKI.extensionality; intro z
        rw [mem_Intersect_iff hA]
        exact ⟨fun hz => ⟨hY z hz, fun B hB => (mem_singleton_iff.mp hB).symm ▸ hz⟩,
          fun h => h.2 Y (mem_singleton_iff.mpr rfl)⟩
      · rw [hZ]; exact ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
          FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩
  · apply TARSKI.extensionality; intro Z
    rw [CANTOR_1.def1 hA, mem_upair_iff]
    constructor
    · rintro ⟨F, _, hFA, rfl⟩
      rcases (ZFMISC_1.th33).mp hFA with rfl | rfl
      · exact Or.inr ZFMISC_1.th2
      · exact Or.inl ZFMISC_1.th25
    · rintro (hZ | hZ)
      · rw [hZ]; exact ⟨TARSKI.singleton Y, hA, fun _ h => h, ZFMISC_1.th25.symm⟩
      · rw [hZ]; exact ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _), ZFMISC_1.th2.symm⟩

/-- YELLOW_9:12: Adding or removing X from a subset family A of X does not change Intersect X A. -/
theorem th12 {X A B : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool X)
    (h : A = B ∪ TARSKI.singleton X ∨ B = A \ TARSKI.singleton X) :
    SETFAM_1.Intersect X A = SETFAM_1.Intersect X B := by
  apply TARSKI.extensionality; intro z
  rw [mem_Intersect_iff hA, mem_Intersect_iff hB]
  rcases h with rfl | rfl
  · constructor
    · rintro ⟨hzX, hall⟩; exact ⟨hzX, fun U hU => hall U (mem_bunion_iff.mpr (Or.inl hU))⟩
    · rintro ⟨hzX, hall⟩
      refine ⟨hzX, fun U hU => ?_⟩
      rcases mem_bunion_iff.mp hU with hU' | hU'
      · exact hall U hU'
      · rw [mem_singleton_iff.mp hU']; exact hzX
  · constructor
    · rintro ⟨hzX, hall⟩; exact ⟨hzX, fun U hU => hall U (mem_sdiff_iff.mp hU).1⟩
    · rintro ⟨hzX, hall⟩
      refine ⟨hzX, fun U hU => Classical.byCases
        (fun hUX : U = X => hUX.symm ▸ hzX)
        (fun hne => hall U (mem_sdiff_iff.mpr ⟨hU, fun hs => hne (mem_singleton_iff.mp hs)⟩))⟩

/-- YELLOW_9:13: Adding or removing X from A does not change FinMeetCl X A. -/
theorem th13 {X A B : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool X)
    (h : A = B ∪ TARSKI.singleton X ∨ B = A \ TARSKI.singleton X) :
    CANTOR_1.FinMeetCl X A = CANTOR_1.FinMeetCl X B := by
  apply TARSKI.extensionality; intro Z
  rw [CANTOR_1.def3, CANTOR_1.def3]
  constructor
  · rintro ⟨Y, hYX, hYA, hYfin, rfl⟩
    let Y' := Y \ TARSKI.singleton X
    have hY'X : Y' ⊆ ZFMISC_1.bool X := fun U hU => hYX U (mem_sdiff_iff.mp hU).1
    have hY'B : Y' ⊆ B := fun U hU => by
      have ⟨hUY, hUne⟩ := mem_sdiff_iff.mp hU
      rcases h with rfl | rfl
      · rcases mem_bunion_iff.mp (hYA U hUY) with h | h; exact h; exact absurd h hUne
      · exact mem_sdiff_iff.mpr ⟨hYA U hUY, hUne⟩
    have hY'fin : FINSET_1.isFinite Y' := FINSET_1.subset_isFinite XBOOLE_1.th36 hYfin
    exact ⟨Y', hY'X, hY'B, hY'fin, th12 hYX hY'X (Or.inr rfl)⟩
  · rintro ⟨Y, hYX, hYB, hYfin, rfl⟩
    have hYA : Y ⊆ A := fun U hU => by
      rcases h with rfl | rfl
      · exact mem_bunion_iff.mpr (Or.inl (hYB U hU))
      · exact (mem_sdiff_iff.mp (hYB U hU)).1
    exact ⟨Y, hYX, hYA, hYfin, rfl⟩

/-- YELLOW_9:14: If X ∈ A, then x ∈ FinMeetCl X A iff x = Intersect X Y for some finite nonempty Y ⊆ A. -/
theorem th14 {X A x : TarskiSet.{u}} (_hA : A ⊆ ZFMISC_1.bool X) (hXA : X ∈ A) :
    x ∈ CANTOR_1.FinMeetCl X A ↔
      ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ FINSET_1.isFinite Y ∧ Y ≠ (∅ : TarskiSet.{u}) ∧
        x = SETFAM_1.Intersect X Y := by
  rw [CANTOR_1.def3]
  constructor
  · rintro ⟨Y, hYX, hYA, hYfin, rfl⟩
    exact Classical.byCases
      (fun hY0 : Y = (∅ : TarskiSet.{u}) => by
        subst hY0
        have hSX : TARSKI.singleton X ⊆ ZFMISC_1.bool X := fun U hU => by
          rw [mem_singleton_iff.mp hU]; exact mem_bool_iff.mpr (fun _ h => h)
        refine ⟨TARSKI.singleton X, hSX, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hXA,
          FINSET_1.singleton_isFinite X, fun h0 => not_mem_empty X (h0 ▸ mem_singleton_iff.mpr rfl), ?_⟩
        exact (th12 hSX (fun _ h => absurd h (not_mem_empty _)) (Or.inl (by apply TARSKI.extensionality; intro u; rw [mem_bunion_iff]; exact ⟨Or.inr, fun h => h.elim (fun he => absurd he (not_mem_empty u)) id⟩))).symm)
      (fun hYne => ⟨Y, hYX, hYA, hYfin, hYne, rfl⟩)
  · rintro ⟨Y, hYX, hYA, hYfin, _, rfl⟩; exact ⟨Y, hYX, hYA, hYfin, rfl⟩

/-- YELLOW_9:15: UniCl X (UniCl X A) = UniCl X A. -/
theorem th15 {X A : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    CANTOR_1.UniCl X (CANTOR_1.UniCl X A) = CANTOR_1.UniCl X A := by
  have hUsub : CANTOR_1.UniCl X A ⊆ ZFMISC_1.bool X := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  apply TARSKI.extensionality; intro Z
  constructor
  · intro hZ
    obtain ⟨F, _, hFU, rfl⟩ := (CANTOR_1.def1 hUsub).mp hZ
    let G := AXIOMS.sep A (fun U => ∃ V, V ∈ F ∧ U ⊆ V)
    have hGA : G ⊆ A := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    apply (CANTOR_1.def1 hA).mpr
    refine ⟨G, fun U hU => hA U (hGA U hU), hGA, ?_⟩
    apply TARSKI.extensionality; intro z
    rw [TARSKI.def4, TARSKI.def4]
    constructor
    · rintro ⟨V, hzV, hVF⟩
      obtain ⟨H, _, hHA, rfl⟩ := (CANTOR_1.def1 hA).mp (hFU V hVF)
      obtain ⟨U, hzU, hUH⟩ := (TARSKI.def4 H z).mp hzV
      exact ⟨U, hzU, (AXIOMS.sep_iff _ _ U).mpr ⟨hHA U hUH, TARSKI.union H, hVF, fun w hw => (TARSKI.def4 H w).mpr ⟨U, hw, hUH⟩⟩⟩
    · rintro ⟨U, hzU, hUG⟩
      obtain ⟨V, hVF, hUV⟩ := ((AXIOMS.sep_iff _ _ U).mp hUG).2
      exact ⟨V, hUV z hzU, hVF⟩
  · exact CANTOR_1.th1 hUsub Z

/-- YELLOW_9:16: UniCl X ∅ = {∅}. -/
theorem th16 (X : TarskiSet.{u}) :
    CANTOR_1.UniCl X (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hE : (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool X := fun _ h => absurd h (not_mem_empty _)
  apply TARSKI.extensionality; intro Z
  rw [CANTOR_1.def1 hE, mem_singleton_iff]
  constructor
  · rintro ⟨Y, _, hYE, rfl⟩; rw [XBOOLE_1.th3 hYE]; exact ZFMISC_1.th2
  · rintro rfl; exact ⟨∅, hE, fun _ h => h, ZFMISC_1.th2.symm⟩

/-- YELLOW_9:17: FinMeetCl X ∅ = {X}. -/
theorem th17 (X : TarskiSet.{u}) :
    CANTOR_1.FinMeetCl X (∅ : TarskiSet.{u}) = TARSKI.singleton X := by
  have hE : (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool X := fun _ h => absurd h (not_mem_empty _)
  apply TARSKI.extensionality; intro Z
  rw [CANTOR_1.def3, mem_singleton_iff]
  constructor
  · rintro ⟨Y, _, hYE, _, rfl⟩; rw [XBOOLE_1.th3 hYE]; exact SETFAM_1.def9_empty _
  · rintro rfl; exact ⟨∅, hE, fun _ h => h, FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩

/-- YELLOW_9:18: For A = {∅, X}, UniCl X A = A and FinMeetCl X A = A. -/
theorem th18 (X : TarskiSet.{u}) :
    let A := TARSKI.upair (∅ : TarskiSet.{u}) X
    CANTOR_1.UniCl X A = A ∧ CANTOR_1.FinMeetCl X A = A := by
  intro A
  have hA : A ⊆ ZFMISC_1.bool X := fun U hU => by
    rcases mem_upair_iff.mp hU with rfl | rfl
    · exact mem_bool_iff.mpr (fun _ h => absurd h (not_mem_empty _))
    · exact mem_bool_iff.mpr (fun _ h => h)
  constructor
  · apply TARSKI.extensionality; intro Z
    constructor
    · intro hZ
      obtain ⟨Y, _, hYA, rfl⟩ := (CANTOR_1.def1 hA).mp hZ
      exact Classical.byCases
        (fun hXY : X ∈ Y => mem_upair_iff.mpr (Or.inr (by
          apply TARSKI.extensionality; intro z
          rw [TARSKI.def4]
          exact ⟨fun ⟨U, hzU, hUY⟩ => mem_bool_iff.mp (hA U (hYA U hUY)) z hzU,
            fun hzX => ⟨X, hzX, hXY⟩⟩)))
        (fun hnotX => mem_upair_iff.mpr (Or.inl (by
          apply TARSKI.extensionality; intro z
          rw [TARSKI.def4]
          refine ⟨fun ⟨U, hzU, hUY⟩ => ?_, fun h => absurd h (not_mem_empty z)⟩
          rcases mem_upair_iff.mp (hYA U hUY) with rfl | rfl
          · exact hzU
          · exact absurd hUY hnotX)))
    · exact CANTOR_1.th1 hA Z
  · apply TARSKI.extensionality; intro Z
    constructor
    · intro hZ
      obtain ⟨Y, hYX, hYA, _, rfl⟩ := CANTOR_1.def3.mp hZ
      exact Classical.byCases
        (fun hEY : (∅ : TarskiSet.{u}) ∈ Y => mem_upair_iff.mpr (Or.inl (by
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff hYX]
          exact ⟨fun h => h.2 ∅ hEY, fun h => absurd h (not_mem_empty z)⟩)))
        (fun hnotE => mem_upair_iff.mpr (Or.inr (by
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff hYX]
          refine ⟨fun h => h.1, fun hzX => ⟨hzX, fun U hUY => ?_⟩⟩
          rcases mem_upair_iff.mp (hYA U hUY) with rfl | rfl
          · exact absurd hUY hnotE
          · exact hzX)))
    · exact CANTOR_1.th4 hA Z

/-- YELLOW_9:19: Monotonicity of UniCl (A ⊆ B → UniCl X A ⊆ UniCl Y B, and A = B → UniCl X A = UniCl Y B). -/
theorem th19 {X Y A B : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool Y) :
    (A ⊆ B → CANTOR_1.UniCl X A ⊆ CANTOR_1.UniCl Y B) ∧
      (A = B → CANTOR_1.UniCl X A = CANTOR_1.UniCl Y B) := by
  have hmon : ∀ {X' Y' A' B' : TarskiSet.{u}}, A' ⊆ ZFMISC_1.bool X' → B' ⊆ ZFMISC_1.bool Y' →
      A' ⊆ B' → CANTOR_1.UniCl X' A' ⊆ CANTOR_1.UniCl Y' B' := by
    intro X' Y' A' B' hA' hB' hAB Z hZ
    obtain ⟨F, _, hFA, rfl⟩ := (CANTOR_1.def1 hA').mp hZ
    exact (CANTOR_1.def1 hB').mpr ⟨F, fun U hU => hB' U (hAB U (hFA U hU)), fun U hU => hAB U (hFA U hU), rfl⟩
  exact ⟨hmon hA hB, fun hEq => XBOOLE_0.def10.mpr ⟨hmon hA hB (hEq ▸ fun _ h => h), hmon hB hA (hEq.symm ▸ fun _ h => h)⟩⟩

/-- YELLOW_9:20: If A = B ⊆ bool X ∩ bool Y and X ∈ A, then FinMeetCl Y B = {Y} ∪ FinMeetCl X A. -/
theorem th20 {X Y A B : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool Y)
    (hEq : A = B) (hXA : X ∈ A) :
    CANTOR_1.FinMeetCl Y B = TARSKI.singleton Y ∪ CANTOR_1.FinMeetCl X A := by
  subst hEq
  apply TARSKI.extensionality; intro Z
  rw [mem_bunion_iff, mem_singleton_iff, CANTOR_1.def3, CANTOR_1.def3]
  constructor
  · rintro ⟨F, hFY, hFA, hFfin, rfl⟩
    exact Classical.byCases
      (fun hF0 : F = (∅ : TarskiSet.{u}) => Or.inl (hF0.symm ▸ SETFAM_1.def9_empty _))
      (fun hFne => Or.inr ⟨F, fun U hU => hA U (hFA U hU), hFA, hFfin, by
        rw [SETFAM_1.def9 hFne, SETFAM_1.def9 hFne]⟩)
  · rintro (rfl | ⟨F, _, hFA, hFfin, rfl⟩)
    · exact ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
        FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩
    · exact Classical.byCases
        (fun hF0 : F = (∅ : TarskiSet.{u}) => by
          subst hF0; rw [SETFAM_1.def9_empty _]
          refine ⟨TARSKI.singleton X, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hB X hXA,
            fun U hU => (mem_singleton_iff.mp hU).symm ▸ hXA, FINSET_1.singleton_isFinite X, ?_⟩
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff (fun U hU => (mem_singleton_iff.mp hU).symm ▸ hB X hXA)]
          exact ⟨fun hz => ⟨mem_bool_iff.mp (hB X hXA) z hz, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hz⟩,
            fun h => h.2 X (mem_singleton_iff.mpr rfl)⟩)
        (fun hFne => ⟨F, fun U hU => hB U (hFA U hU), hFA, hFfin, by
          rw [SETFAM_1.def9 hFne, SETFAM_1.def9 hFne]⟩)

/-- YELLOW_9:21: UniCl X (FinMeetCl X (UniCl X A)) = UniCl X (FinMeetCl X A). -/
theorem th21 {X A : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X (CANTOR_1.UniCl X A)) =
      CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A) := by
  have hFMsub := CANTOR_1.FinMeetCl_isSubsetFamily X A
  have hFMUsub := CANTOR_1.FinMeetCl_isSubsetFamily X (CANTOR_1.UniCl X A)
  have hUsub : CANTOR_1.UniCl X A ⊆ ZFMISC_1.bool X := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  apply XBOOLE_0.def10.mpr; constructor
  · -- Key step: every finite intersection of unions of elements of A is a union of finite intersections of elements of A!
    have hstep : CANTOR_1.FinMeetCl X (CANTOR_1.UniCl X A) ⊆ CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A) := by
      intro Z hZ
      obtain ⟨Y, _, hYU, hYfin, rfl⟩ := CANTOR_1.def3.mp hZ
      -- Induction on finite Y ⊆ UniCl X A
      have hInd := FINSET_1.sch_Finite (A := Y)
        (fun F => SETFAM_1.Intersect X F ∈ CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A)) hYfin
        (by
          rw [SETFAM_1.def9_empty _]
          exact CANTOR_1.th1 hFMsub X (CANTOR_1.def3.mpr ⟨∅, fun _ h => absurd h (not_mem_empty _),
            fun _ h => absurd h (not_mem_empty _), FINSET_1.empty_isFinite, (SETFAM_1.def9_empty _).symm⟩))
        (fun V F hVY hFY ih => by
          have hFX : F ⊆ ZFMISC_1.bool X := fun U hU => hUsub U (hYU U (hFY U hU))
          have hVX : TARSKI.singleton V ⊆ ZFMISC_1.bool X := fun U hU => (mem_singleton_iff.mp hU).symm ▸ hUsub V (hYU V hVY)
          rw [Intersect_bunion hFX hVX]
          have hSV : SETFAM_1.Intersect X (TARSKI.singleton V) = V := by
            apply TARSKI.extensionality; intro z
            rw [mem_Intersect_iff hVX]
            exact ⟨fun h => h.2 V (mem_singleton_iff.mpr rfl),
              fun hz => ⟨mem_bool_iff.mp (hUsub V (hYU V hVY)) z hz, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hz⟩⟩
          rw [hSV]
          obtain ⟨G1, _, hG1FM, hIFeq⟩ := (CANTOR_1.def1 hFMsub).mp ih
          obtain ⟨G2, _, hG2A, hVeq⟩ := (CANTOR_1.def1 hA).mp (hYU V hVY)
          -- Intersect X F ∩ V = union { U1 ∩ U2 | U1 ∈ G1, U2 ∈ G2 }, and each U1 ∩ U2 ∈ FinMeetCl X A!
          let G := AXIOMS.sep (CANTOR_1.FinMeetCl X A) (fun W => ∃ U1 U2, U1 ∈ G1 ∧ U2 ∈ G2 ∧ W = U1 ∩ U2)
          have hGFM : G ⊆ CANTOR_1.FinMeetCl X A := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
          apply (CANTOR_1.def1 hFMsub).mpr
          refine ⟨G, fun W hW => hFMsub W (hGFM W hW), hGFM, ?_⟩
          apply TARSKI.extensionality; intro z
          rw [mem_binter_iff, hIFeq, hVeq, TARSKI.def4, TARSKI.def4, TARSKI.def4]
          constructor
          · rintro ⟨⟨U1, hz1, h1⟩, ⟨U2, hz2, h2⟩⟩
            have h12FM : U1 ∩ U2 ∈ CANTOR_1.FinMeetCl X A := by
              obtain ⟨K1, hK1X, hK1A, hK1fin, hU1eq⟩ := CANTOR_1.def3.mp (hG1FM U1 h1)
              have hK2X : TARSKI.singleton U2 ⊆ ZFMISC_1.bool X := fun U hU => (mem_singleton_iff.mp hU).symm ▸ hA U2 (hG2A U2 h2)
              refine CANTOR_1.def3.mpr ⟨K1 ∪ TARSKI.singleton U2,
                fun U hU => by rcases mem_bunion_iff.mp hU with h | h; exact hK1X U h; exact hK2X U h,
                fun U hU => by rcases mem_bunion_iff.mp hU with h | h; exact hK1A U h; exact (mem_singleton_iff.mp h).symm ▸ hG2A U2 h2,
                FINSET_1.union_isFinite hK1fin (FINSET_1.singleton_isFinite U2), ?_⟩
              rw [Intersect_bunion hK1X hK2X, ← hU1eq]
              congr 1
              apply TARSKI.extensionality; intro w
              rw [mem_Intersect_iff hK2X]
              exact ⟨fun hw => ⟨mem_bool_iff.mp (hA U2 (hG2A U2 h2)) w hw, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hw⟩,
                fun h => h.2 U2 (mem_singleton_iff.mpr rfl)⟩
            exact ⟨U1 ∩ U2, mem_binter_iff.mpr ⟨hz1, hz2⟩,
              (AXIOMS.sep_iff _ _ _).mpr ⟨h12FM, U1, U2, h1, h2, rfl⟩⟩
          · rintro ⟨W, hzW, hWG⟩
            obtain ⟨U1, U2, h1, h2, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWG).2
            have ⟨hz1, hz2⟩ := mem_binter_iff.mp hzW
            exact ⟨⟨U1, hz1, h1⟩, ⟨U2, hz2, h2⟩⟩)
      exact hInd
    have hUFsub : CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X A) ⊆ ZFMISC_1.bool X := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hsub2 := (th19 hFMUsub hUFsub).1 hstep
    rw [th15 hFMsub] at hsub2
    exact hsub2
  · apply (th19 hFMsub hFMUsub).1
    intro Z hZ
    obtain ⟨Y, hYX, hYA, hYfin, rfl⟩ := CANTOR_1.def3.mp hZ
    exact CANTOR_1.def3.mpr ⟨Y, hYX, fun U hU => CANTOR_1.th1 hA U (hYA U hU), hYfin, rfl⟩

/-! ## Section 3: Characterizations of Bases and Prebases (Th22–Th32) -/

/-- YELLOW_9:22: T.topology = UniCl T.carrier K ↔ K is a Basis of T. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {K : TarskiSet.{u}}
    (hK : K ⊆ ZFMISC_1.bool T.carrier) :
    T.topology = CANTOR_1.UniCl T.carrier K ↔ CANTOR_1.isBasis T K := by
  constructor
  · intro hEq
    refine ⟨hK, fun U hUK => by show U ∈ T.topology; rw [hEq]; exact CANTOR_1.th1 hK U hUK, fun O hO => hEq ▸ hO⟩
  · rintro ⟨_, hKop, hKqb⟩
    apply XBOOLE_0.def10.mpr; refine ⟨hKqb, ?_⟩
    intro O hO
    obtain ⟨Y, hYT, hYK, rfl⟩ := (CANTOR_1.def1 hK).mp hO
    exact hT.2.1 Y hYT (fun U hU => hKop U (hYK U hU))

/-- YELLOW_9:23: K is a prebasis of T ↔ FinMeetCl T.carrier K is a Basis of T. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {K : TarskiSet.{u}}
    (hK : K ⊆ ZFMISC_1.bool T.carrier) :
    CANTOR_1.isPrebasis T K ↔ CANTOR_1.isBasis T (CANTOR_1.FinMeetCl T.carrier K) := by
  have hFMsub := CANTOR_1.FinMeetCl_isSubsetFamily T.carrier K
  constructor
  · rintro ⟨_, hKop, B, hB, hBFM⟩
    refine ⟨hFMsub, fun U hU => ?_, fun O hO => ?_⟩
    · obtain ⟨Y, _, hYK, hYfin, rfl⟩ := CANTOR_1.def3.mp hU
      exact FINSET_1.sch_Finite (A := Y) (fun F => PRE_TOPC.isOpen T (SETFAM_1.Intersect T.carrier F)) hYfin
        (by rw [SETFAM_1.def9_empty _]; exact hT.1)
        (fun V F hVY hFY ih => by
          have hFT : F ⊆ ZFMISC_1.bool T.carrier := fun U hU => hK U (hYK U (hFY U hU))
          have hVT : TARSKI.singleton V ⊆ ZFMISC_1.bool T.carrier := fun U hU => (mem_singleton_iff.mp hU).symm ▸ hK V (hYK V hVY)
          rw [Intersect_bunion hFT hVT]
          have hSV : SETFAM_1.Intersect T.carrier (TARSKI.singleton V) = V := by
            apply TARSKI.extensionality; intro z
            rw [mem_Intersect_iff hVT]
            exact ⟨fun h => h.2 V (mem_singleton_iff.mpr rfl),
              fun hz => ⟨mem_bool_iff.mp (hK V (hYK V hVY)) z hz, fun U hU => (mem_singleton_iff.mp hU).symm ▸ hz⟩⟩
          rw [hSV]
          exact hT.2.2 _ V (Intersect_sub hFT) (mem_bool_iff.mp (hK V (hYK V hVY))) ih (hKop V (hYK V hVY)))
    · exact (th19 hB.1 hFMsub).1 hBFM O (hB.2.2 O hO)
  · intro hB
    exact ⟨hK, fun U hU => hB.2.1 U (CANTOR_1.th4 hK U hU),
      CANTOR_1.FinMeetCl T.carrier K, hB, fun _ h => h⟩

/-- YELLOW_9:24: If UniCl T.carrier B is a prebasis of T, then B is a prebasis of T. -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {B : TarskiSet.{u}}
    (hB : B ⊆ ZFMISC_1.bool T.carrier) (hPre : CANTOR_1.isPrebasis T (CANTOR_1.UniCl T.carrier B)) :
    CANTOR_1.isPrebasis T B := by
  have hUsub : CANTOR_1.UniCl T.carrier B ⊆ ZFMISC_1.bool T.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hBas := (th23 hT hUsub).mp hPre
  have hTopEq := (th22 hT (CANTOR_1.FinMeetCl_isSubsetFamily T.carrier _)).mpr hBas
  rw [th21 hB] at hTopEq
  exact (th23 hT hB).mpr ((th22 hT (CANTOR_1.FinMeetCl_isSubsetFamily T.carrier B)).mp hTopEq)

/-- YELLOW_9:25: Two TopSpaces with the same carrier and a common Basis have the same topology. -/
theorem th25 {T1 T2 : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hcar : T1.carrier = T2.carrier) {B : TarskiSet.{u}}
    (hB1 : CANTOR_1.isBasis T1 B) (hB2 : CANTOR_1.isBasis T2 B) :
    T1.topology = T2.topology := by
  rw [(th22 h1 hB1.1).mpr hB1, (th22 h2 hB2.1).mpr hB2, hcar]

/-- YELLOW_9:26: Two TopSpaces with the same carrier and a common prebasis have the same topology. -/
theorem th26 {T1 T2 : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hcar : T1.carrier = T2.carrier) {P : TarskiSet.{u}}
    (hP1 : CANTOR_1.isPrebasis T1 P) (hP2 : CANTOR_1.isPrebasis T2 P) :
    T1.topology = T2.topology := by
  have hB1 := (th23 h1 hP1.1).mp hP1
  have hB2 := (th23 h2 hP2.1).mp hP2
  rw [hcar] at hB1
  exact th25 h1 h2 hcar hB1 hB2

/-- YELLOW_9:27: Every Basis of T is open and a prebasis of T. -/
theorem th27 {T : PRE_TOPC.TopStruct.{u}} {K : TarskiSet.{u}} (hK : CANTOR_1.isBasis T K) :
    TOPS_2.isOpenFamily T K ∧ CANTOR_1.isPrebasis T K :=
  ⟨hK.2.1, hK.1, hK.2.1, K, hK, CANTOR_1.th4 hK.1⟩

/-- YELLOW_9:28: Every prebasis of T is an open family. -/
theorem th28 {T : PRE_TOPC.TopStruct.{u}} {K : TarskiSet.{u}} (hK : CANTOR_1.isPrebasis T K) :
    TOPS_2.isOpenFamily T K := hK.2.1

/-- YELLOW_9:29: If B is a prebasis of T, then B ∪ {T.carrier} is a prebasis of T. -/
theorem th29 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {B : TarskiSet.{u}}
    (hB : CANTOR_1.isPrebasis T B) :
    CANTOR_1.isPrebasis T (B ∪ TARSKI.singleton T.carrier) := by
  have hCsub : B ∪ TARSKI.singleton T.carrier ⊆ ZFMISC_1.bool T.carrier := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h
    · exact hB.1 U h
    · rw [mem_singleton_iff.mp h]; exact mem_bool_iff.mpr (fun _ z => z)
  apply (th23 hT hCsub).mpr
  rw [th13 hCsub hB.1 (Or.inl rfl)]
  exact (th23 hT hB.1).mp hB

/-- YELLOW_9:30: If B is a Basis of T, then B ∪ {T.carrier} is a Basis of T. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {B : TarskiSet.{u}}
    (hB : CANTOR_1.isBasis T B) :
    CANTOR_1.isBasis T (B ∪ TARSKI.singleton T.carrier) := by
  have hCsub : B ∪ TARSKI.singleton T.carrier ⊆ ZFMISC_1.bool T.carrier := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h
    · exact hB.1 U h
    · rw [mem_singleton_iff.mp h]; exact mem_bool_iff.mpr (fun _ z => z)
  refine ⟨hCsub, fun U hU => ?_, fun O hO => (th19 hB.1 hCsub).1 (fun _ h => mem_bunion_iff.mpr (Or.inl h)) O (hB.2.2 O hO)⟩
  rcases mem_bunion_iff.mp hU with h | h
  · exact hB.2.1 U h
  · rw [mem_singleton_iff.mp h]; exact hT.1

/-- YELLOW_9:31: For a Basis B of T and A ⊆ T, A is open iff ∀ p ∈ A, ∃ a ∈ B, p ∈ a ∧ a ⊆ A. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {B A : TarskiSet.{u}}
    (hB : CANTOR_1.isBasis T B) (_hA : A ⊆ T.carrier) :
    PRE_TOPC.isOpen T A ↔ ∀ p, p ∈ A → ∃ a, a ∈ B ∧ p ∈ a ∧ a ⊆ A := by
  constructor
  · intro hAop p hpA
    obtain ⟨Y, _, hYB, hAeq⟩ := (CANTOR_1.def1 hB.1).mp (hB.2.2 A hAop)
    rw [hAeq] at hpA
    obtain ⟨a, hpa, haY⟩ := (TARSKI.def4 Y p).mp hpA
    exact ⟨a, hYB a haY, hpa, fun z hz => hAeq.symm ▸ (TARSKI.def4 Y z).mpr ⟨a, hz, haY⟩⟩
  · intro hall
    let Y := AXIOMS.sep B (fun a => a ⊆ A)
    have hYB : Y ⊆ B := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hAeq : A = TARSKI.union Y := by
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4]
      constructor
      · intro hpA
        obtain ⟨a, haB, hpa, haA⟩ := hall p hpA
        exact ⟨a, hpa, (AXIOMS.sep_iff _ _ a).mpr ⟨haB, haA⟩⟩
      · rintro ⟨a, hpa, haY⟩; exact ((AXIOMS.sep_iff _ _ a).mp haY).2 p hpa
    rw [hAeq]
    exact hT.2.1 Y (fun a ha => hB.1 a (hYB a ha)) (fun a ha => hB.2.1 a (hYB a ha))

/-- YELLOW_9:32: If B ⊆ T.topology and every open A is locally covered by B, then B is a Basis of T. -/
theorem th32 {T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (hBop : B ⊆ T.topology)
    (hcov : ∀ A, PRE_TOPC.isOpen T A → ∀ p, p ∈ A → ∃ a, a ∈ B ∧ p ∈ a ∧ a ⊆ A) :
    CANTOR_1.isBasis T B := by
  have hBsub : B ⊆ ZFMISC_1.bool T.carrier := fun a ha => T.topology_family a (hBop a ha)
  refine ⟨hBsub, hBop, fun A hAop => ?_⟩
  let Y := AXIOMS.sep B (fun a => a ⊆ A)
  have hYB : Y ⊆ B := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  apply (CANTOR_1.def1 hBsub).mpr
  refine ⟨Y, fun a ha => hBsub a (hYB a ha), hYB, ?_⟩
  apply TARSKI.extensionality; intro p
  rw [TARSKI.def4]
  constructor
  · intro hpA
    obtain ⟨a, haB, hpa, haA⟩ := hcov A hAop p hpA
    exact ⟨a, hpa, (AXIOMS.sep_iff _ _ a).mpr ⟨haB, haA⟩⟩
  · rintro ⟨a, hpa, haY⟩; exact ((AXIOMS.sep_iff _ _ a).mp haY).2 p hpa


/-! ## Section 4: Continuity, Closure, Net Convergence, and Product Topologies via Bases/Prebases (Th33–Th43) -/

private theorem invimage_union {f F : TarskiSet.{u}} :
    RELAT_1.invimage f (TARSKI.union F) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool (RELAT_1.dom f)) (fun U => ∃ A, A ∈ F ∧ U = RELAT_1.invimage f A)) := by
  apply TARSKI.extensionality; intro x
  rw [RELAT_1.def14, TARSKI.def4]
  constructor
  · rintro ⟨y, hxy, hyU⟩
    obtain ⟨A, hyA, hAF⟩ := (TARSKI.def4 F y).mp hyU
    have hxI : x ∈ RELAT_1.invimage f A := (RELAT_1.def14 f A x).mpr ⟨y, hxy, hyA⟩
    have hIsub : RELAT_1.invimage f A ⊆ RELAT_1.dom f := fun z hz => by
      obtain ⟨w, hzw, _⟩ := (RELAT_1.def14 f A z).mp hz; exact (RELAT_1.dom_iff f z).mpr ⟨w, hzw⟩
    exact ⟨RELAT_1.invimage f A, hxI, (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hIsub, A, hAF, rfl⟩⟩
  · rintro ⟨U, hxU, hUF⟩
    obtain ⟨A, hAF, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUF).2
    obtain ⟨y, hxy, hyA⟩ := (RELAT_1.def14 f A x).mp hxU
    exact ⟨y, hxy, (TARSKI.def4 F y).mpr ⟨A, hyA, hAF⟩⟩

private theorem invimage_binter {f A B : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.invimage f (A ∩ B) = RELAT_1.invimage f A ∩ RELAT_1.invimage f B := by
  apply TARSKI.extensionality; intro x
  rw [mem_binter_iff, RELAT_1.def14, RELAT_1.def14, RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyAB⟩; have ⟨h1, h2⟩ := mem_binter_iff.mp hyAB; exact ⟨⟨y, hxy, h1⟩, ⟨y, hxy, h2⟩⟩
  · rintro ⟨⟨y1, hxy1, hy1A⟩, ⟨y2, hxy2, hy2B⟩⟩
    have h12 : y1 = y2 := hf.2 x y1 y2 hxy1 hxy2
    exact ⟨y1, hxy1, mem_binter_iff.mpr ⟨hy1A, h12 ▸ hy2B⟩⟩

private theorem invimage_target {f S T : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S T)
    (hTne : T ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.invimage f T = S := by
  apply TARSKI.extensionality; intro x
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, _⟩; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
  · intro hxS
    exact ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hTne).symm ▸ hxS, rfl⟩, FUNCT_2.th5 hf hTne hxS⟩

private theorem isContinuous_iff_open {S T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔ ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → PRE_TOPC.isOpen S (RELAT_1.invimage f A) := by
  constructor
  · intro hcont A hAsub hAop
    have hCl : PRE_TOPC.isClosed T (T.carrier \ A) := by
      show PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ A))
      have heq : T.carrier \ (T.carrier \ A) = A := by
        apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
        exact ⟨fun ⟨hzT, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzT, hza⟩,
          fun hza => ⟨hAsub z hza, fun h => h.2 hza⟩⟩
      rw [heq]; exact hAop
    have hPreCl := hcont (T.carrier \ A) XBOOLE_1.th36 hCl
    rw [← th2 hTne hf] at hPreCl
    have hPreSub : RELAT_1.invimage f A ⊆ S.carrier := fun x hx => by
      obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 f A x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    have heq2 : S.carrier \ (S.carrier \ RELAT_1.invimage f A) = RELAT_1.invimage f A := by
      apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzS, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzS, hza⟩,
        fun hza => ⟨hPreSub z hza, fun h => h.2 hza⟩⟩
    show PRE_TOPC.isOpen S (RELAT_1.invimage f A)
    rw [← heq2]; exact hPreCl
  · intro hall P hPsub hPcl
    show PRE_TOPC.isOpen S (S.carrier \ RELAT_1.invimage f P)
    rw [th2 hTne hf]
    exact hall (T.carrier \ P) XBOOLE_1.th36 hPcl

/-- YELLOW_9:33: For a Basis K of T, f : S → T is continuous iff f"(A) is open for every A ∈ K. -/
theorem th33 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {K f : TarskiSet.{u}}
    (hK : CANTOR_1.isBasis T K) (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔ ∀ A, A ∈ K → PRE_TOPC.isOpen S (RELAT_1.invimage f A) := by
  rw [isContinuous_iff_open hTne hf]
  constructor
  · intro hcont A hAK; exact hcont A (mem_bool_iff.mp (hK.1 A hAK)) (hK.2.1 A hAK)
  · intro hKpre O _ hOop
    obtain ⟨Y, _, hYK, rfl⟩ := (CANTOR_1.def1 hK.1).mp (hK.2.2 O hOop)
    rw [invimage_union]
    apply hS.2.1 _ (fun U hU => by
      have hdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
      exact hdom ▸ ((AXIOMS.sep_iff _ _ U).mp hU).1)
    intro U hU
    obtain ⟨A, hAY, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    exact hKpre A (hYK A hAY)

/-- YELLOW_9:34: For a Basis K of T, f : S → T is continuous iff f"(A) is closed for every A ∈ COMPLEMENT K. -/
theorem th34 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {K f : TarskiSet.{u}}
    (hK : CANTOR_1.isBasis T K) (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔
      ∀ A, A ∈ SETFAM_1.complement T.carrier K → PRE_TOPC.isClosed S (RELAT_1.invimage f A) := by
  rw [th33 hS hTne hK hf, th3 hK.1]
  constructor
  · intro h A hA
    obtain ⟨B, hBK, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hA).2
    show PRE_TOPC.isOpen S (S.carrier \ RELAT_1.invimage f (T.carrier \ B))
    rw [← th2 hTne hf]
    have hPreSub : RELAT_1.invimage f B ⊆ S.carrier := fun x hx => by
      obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 f B x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    have heq : S.carrier \ (S.carrier \ RELAT_1.invimage f B) = RELAT_1.invimage f B := by
      apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzS, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzS, hza⟩,
        fun hza => ⟨hPreSub z hza, fun h => h.2 hza⟩⟩
    rw [heq]; exact h B hBK
  · intro h B hBK
    have hCB : T.carrier \ B ∈ AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun b => ∃ a, a ∈ K ∧ b = T.carrier \ a) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr XBOOLE_1.th36, B, hBK, rfl⟩
    have hCl := h (T.carrier \ B) hCB
    show PRE_TOPC.isOpen S (RELAT_1.invimage f B)
    have hOpen : PRE_TOPC.isOpen S (S.carrier \ RELAT_1.invimage f (T.carrier \ B)) := hCl
    rw [← th2 hTne hf] at hOpen
    have hPreSub : RELAT_1.invimage f B ⊆ S.carrier := fun x hx => by
      obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 f B x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    have heq : S.carrier \ (S.carrier \ RELAT_1.invimage f B) = RELAT_1.invimage f B := by
      apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzS, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzS, hza⟩,
        fun hza => ⟨hPreSub z hza, fun h => h.2 hza⟩⟩
    rwa [heq] at hOpen

/-- YELLOW_9:35: For a prebasis K of T, f : S → T is continuous iff f"(A) is open for every A ∈ K. -/
theorem th35 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {K f : TarskiSet.{u}}
    (hK : CANTOR_1.isPrebasis T K) (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔ ∀ A, A ∈ K → PRE_TOPC.isOpen S (RELAT_1.invimage f A) := by
  have hBas := (th23 hT hK.1).mp hK
  rw [th33 hS hTne hBas hf]
  constructor
  · intro h A hAK; exact h A (CANTOR_1.th4 hK.1 A hAK)
  · intro hKpre U hUFM
    obtain ⟨Y, _, hYK, hYfin, rfl⟩ := CANTOR_1.def3.mp hUFM
    exact FINSET_1.sch_Finite (A := Y) (fun F => PRE_TOPC.isOpen S (RELAT_1.invimage f (SETFAM_1.Intersect T.carrier F))) hYfin
      (by rw [SETFAM_1.def9_empty, invimage_target hf hTne]; exact hS.1)
      (fun V F hVY hFY ih => by
        have hFT : F ⊆ ZFMISC_1.bool T.carrier := fun A hA => hK.1 A (hYK A (hFY A hA))
        have hVT : TARSKI.singleton V ⊆ ZFMISC_1.bool T.carrier := fun A hA => (mem_singleton_iff.mp hA).symm ▸ hK.1 V (hYK V hVY)
        rw [Intersect_bunion hFT hVT]
        have hSV : SETFAM_1.Intersect T.carrier (TARSKI.singleton V) = V := by
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff hVT]
          exact ⟨fun h => h.2 V (mem_singleton_iff.mpr rfl),
            fun hz => ⟨mem_bool_iff.mp (hK.1 V (hYK V hVY)) z hz, fun A hA => (mem_singleton_iff.mp hA).symm ▸ hz⟩⟩
        rw [hSV, invimage_binter hf.1.1]
        have hSub1 : RELAT_1.invimage f (SETFAM_1.Intersect T.carrier F) ⊆ S.carrier := fun x hx => by
          obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 _ _ x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
        have hSub2 : RELAT_1.invimage f V ⊆ S.carrier := fun x hx => by
          obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 _ _ x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
        exact hS.2.2 _ _ hSub1 hSub2 ih (hKpre V (hYK V hVY)))

/-- YELLOW_9:36: For a prebasis K of T, f : S → T is continuous iff f"(A) is closed for every A ∈ COMPLEMENT K. -/
theorem th36 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {K f : TarskiSet.{u}}
    (hK : CANTOR_1.isPrebasis T K) (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔
      ∀ A, A ∈ SETFAM_1.complement T.carrier K → PRE_TOPC.isClosed S (RELAT_1.invimage f A) := by
  rw [th35 hS hT hTne hK hf, th3 hK.1]
  constructor
  · intro h A hA
    obtain ⟨B, hBK, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hA).2
    show PRE_TOPC.isOpen S (S.carrier \ RELAT_1.invimage f (T.carrier \ B))
    rw [← th2 hTne hf]
    have hPreSub : RELAT_1.invimage f B ⊆ S.carrier := fun x hx => by
      obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 f B x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    have heq : S.carrier \ (S.carrier \ RELAT_1.invimage f B) = RELAT_1.invimage f B := by
      apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzS, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzS, hza⟩,
        fun hza => ⟨hPreSub z hza, fun h => h.2 hza⟩⟩
    rw [heq]; exact h B hBK
  · intro h B hBK
    have hCB : T.carrier \ B ∈ AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun b => ∃ a, a ∈ K ∧ b = T.carrier \ a) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr XBOOLE_1.th36, B, hBK, rfl⟩
    have hOpen : PRE_TOPC.isOpen S (S.carrier \ RELAT_1.invimage f (T.carrier \ B)) := h (T.carrier \ B) hCB
    rw [← th2 hTne hf] at hOpen
    have hPreSub : RELAT_1.invimage f B ⊆ S.carrier := fun x hx => by
      obtain ⟨_, hxy, _⟩ := (RELAT_1.def14 f B x).mp hx; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    have heq : S.carrier \ (S.carrier \ RELAT_1.invimage f B) = RELAT_1.invimage f B := by
      apply TARSKI.extensionality; intro z; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzS, hnot⟩ => Classical.byContradiction fun hza => hnot ⟨hzS, hza⟩,
        fun hza => ⟨hPreSub z hza, fun h => h.2 hza⟩⟩
    rwa [heq] at hOpen

/-- YELLOW_9:37: Closure criterion via a Basis K: if every A ∈ K with x ∈ A meets X, then x ∈ Cl X. -/
theorem th37 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x X K : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hX : X ⊆ T.carrier) (hK : CANTOR_1.isBasis T K)
    (h : ∀ A, A ∈ K → x ∈ A → XBOOLE_0.meets A X) :
    x ∈ PRE_TOPC.Cl T X := by
  apply (PRE_TOPC.th15 hX hx).mpr
  intro C _ hCcl hXC
  exact Classical.byContradiction fun hxC => by
    have hOp : PRE_TOPC.isOpen T (T.carrier \ C) := hCcl
    obtain ⟨A, hAK, hxA, hASub⟩ := (th31 hT hK XBOOLE_1.th36).mp hOp x (mem_sdiff_iff.mpr ⟨hx, hxC⟩)
    obtain ⟨z, hzA, hzX⟩ := (XBOOLE_0.th3 A X).mp (h A hAK hxA)
    exact (mem_sdiff_iff.mp (hASub z hzA)).2 (hXC z hzX)

/-- YELLOW_9:38: Closure criterion via a prebasis K. -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x X K : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hX : X ⊆ T.carrier) (hK : CANTOR_1.isPrebasis T K)
    (h : ∀ Z, Z ⊆ K → FINSET_1.isFinite Z → x ∈ SETFAM_1.Intersect T.carrier Z →
      XBOOLE_0.meets (SETFAM_1.Intersect T.carrier Z) X) :
    x ∈ PRE_TOPC.Cl T X := by
  apply th37 hT hx hX ((th23 hT hK.1).mp hK)
  intro A hAFM hxA
  obtain ⟨Z, _, hZK, hZfin, rfl⟩ := CANTOR_1.def3.mp hAFM
  exact h Z hZK hZfin hxA

/-- YELLOW_9:39: Net convergence criterion via a prebasis K:
if N is eventually in every A ∈ K containing x, then x ∈ Lim N. -/
theorem th39 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {K x : TarskiSet.{u}}
    (hK : CANTOR_1.isPrebasis T K) (hx : x ∈ T.carrier)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    (h : ∀ A, A ∈ K → x ∈ A → WAYBEL_0.isEventuallyIn N A) :
    x ∈ YELLOW_6.Lim N := by
  refine YELLOW_6.def15.mpr ⟨hx, fun V hV => ?_⟩
  have hOop : PRE_TOPC.isOpen T (TOPS_1.Int T V) := TOPS_1.Int_isOpen hT V
  have hOsub : TOPS_1.Int T V ⊆ T.carrier := TOPS_1.Int_isSubset T V
  have hO_sub_V : TOPS_1.Int T V ⊆ V := TOPS_1.th16 hV.1
  have hBas := (th23 hT hK.1).mp hK
  obtain ⟨U, hUFM, hxU, hUO⟩ := (th31 hT hBas hOsub).mp hOop x hV.2
  obtain ⟨Y, hYT, hYK, hYfin, rfl⟩ := CANTOR_1.def3.mp hUFM
  have hEvY : WAYBEL_0.isEventuallyIn N (SETFAM_1.Intersect T.carrier Y) :=
    FINSET_1.sch_Finite (A := Y) (fun F => WAYBEL_0.isEventuallyIn N (SETFAM_1.Intersect T.carrier F)) hYfin
      (by rw [SETFAM_1.def9_empty]; exact YELLOW_6.th20 hTne hN)
      (fun A F hAY hFY ih => by
        have hFT : F ⊆ ZFMISC_1.bool T.carrier := fun B hB => hK.1 B (hYK B (hFY B hB))
        have hAT : TARSKI.singleton A ⊆ ZFMISC_1.bool T.carrier := fun B hB => (mem_singleton_iff.mp hB).symm ▸ hK.1 A (hYK A hAY)
        rw [Intersect_bunion hFT hAT]
        have hSA : SETFAM_1.Intersect T.carrier (TARSKI.singleton A) = A := by
          apply TARSKI.extensionality; intro z
          rw [mem_Intersect_iff hAT]
          exact ⟨fun hz => hz.2 A (mem_singleton_iff.mpr rfl),
            fun hz => ⟨mem_bool_iff.mp (hK.1 A (hYK A hAY)) z hz, fun B hB => (mem_singleton_iff.mp hB).symm ▸ hz⟩⟩
        rw [hSA]
        have hxA : x ∈ A := ((mem_Intersect_iff hYT).mp hxU).2 A hAY
        obtain ⟨i1, hi1, hge1⟩ := ih
        obtain ⟨i2, hi2, hge2⟩ := h A (hYK A hAY) hxA
        obtain ⟨i3, hi3, _, h13, h23⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
        exact ⟨i3, hi3, fun j hj h3j => mem_binter_iff.mpr
          ⟨hge1 j hj (hN.1 i1 i3 j hi1 hi3 hj h13 h3j), hge2 j hj (hN.1 i2 i3 j hi2 hi3 hj h23 h3j)⟩⟩)
  exact (WAYBEL_0.th8 N (fun z hz => hO_sub_V z (hUO z hz))).1 hEvY

/-- YELLOW_9:40: For Bases B1 of T1 and B2 of T2, { a × b | a ∈ B1, b ∈ B2 } is a Basis of prodTop T1 T2. -/
theorem th40 {T1 T2 : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    {B1 B2 : TarskiSet.{u}} (hB1 : CANTOR_1.isBasis T1 B1) (hB2 : CANTOR_1.isBasis T2 B2) :
    let B := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
      (fun U => ∃ a b, a ∈ B1 ∧ b ∈ B2 ∧ U = ZFMISC_1.product a b)
    CANTOR_1.isBasis (BORSUK_1.prodTop T1 T2) B := by
  intro B
  apply th32
  · intro U hUB
    obtain ⟨a, b, haB1, hbB2, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUB).2
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ _).mp hUB).1,
      TARSKI.singleton (ZFMISC_1.product a b), fun R hR => ?_, ZFMISC_1.th25.symm⟩
    rw [mem_singleton_iff.mp hR]
    exact (BORSUK_1.mem_prodRects h1 h2).mpr ⟨a, b, hB1.2.1 a haB1, hB2.2.1 b hbB2, rfl⟩
  · intro O hOop p hpO
    obtain ⟨A, hAsub, hOeq⟩ := ((AXIOMS.sep_iff _ _ O).mp hOop).2
    rw [hOeq] at hpO
    obtain ⟨R, hpR, hRA⟩ := (TARSKI.def4 A p).mp hpO
    obtain ⟨U1, U2, hU1op, hU2op, rfl⟩ := (BORSUK_1.mem_prodRects h1 h2).mp (hAsub R hRA)
    obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpR
    obtain ⟨a, haB1, hx1a, haU1⟩ := (th31 h1 hB1 (mem_bool_iff.mp (T1.topology_family U1 hU1op))).mp hU1op x1 hx1
    obtain ⟨b, hbB2, hx2b, hbU2⟩ := (th31 h2 hB2 (mem_bool_iff.mp (T2.topology_family U2 hU2op))).mp hU2op x2 hx2
    have habSub : ZFMISC_1.product a b ⊆ ZFMISC_1.product T1.carrier T2.carrier := fun q hq => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
      exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hB1.1 a haB1) u hu, mem_bool_iff.mp (hB2.1 b hbB2) v hv⟩
    refine ⟨ZFMISC_1.product a b,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr habSub, a, b, haB1, hbB2, rfl⟩,
      ZFMISC_1.th87.mpr ⟨hx1a, hx2b⟩, fun q hq => ?_⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
    rw [hOeq]
    exact (TARSKI.def4 A _).mpr ⟨ZFMISC_1.product U1 U2, ZFMISC_1.th87.mpr ⟨haU1 u hu, hbU2 v hv⟩, hRA⟩

/-- YELLOW_9:41: For prebases B1 of T1 and B2 of T2,
{ |T1| × b | b ∈ B2 } ∪ { a × |T2| | a ∈ B1 } is a prebasis of prodTop T1 T2. -/
theorem th41 {T1 T2 : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    {B1 B2 : TarskiSet.{u}} (hB1 : CANTOR_1.isPrebasis T1 B1) (hB2 : CANTOR_1.isPrebasis T2 B2) :
    let P1 := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
      (fun U => ∃ b, b ∈ B2 ∧ U = ZFMISC_1.product T1.carrier b)
    let P2 := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
      (fun U => ∃ a, a ∈ B1 ∧ U = ZFMISC_1.product a T2.carrier)
    CANTOR_1.isPrebasis (BORSUK_1.prodTop T1 T2) (P1 ∪ P2) := by
  intro P1 P2
  have hPsub : P1 ∪ P2 ⊆ ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier) := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h; exact ((AXIOMS.sep_iff _ _ U).mp h).1; exact ((AXIOMS.sep_iff _ _ U).mp h).1
  have hPop : TOPS_2.isOpenFamily (BORSUK_1.prodTop T1 T2) (P1 ∪ P2) := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h
    · obtain ⟨b, hb, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp h).2
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ _).mp h).1,
        TARSKI.singleton (ZFMISC_1.product T1.carrier b), fun R hR => ?_, ZFMISC_1.th25.symm⟩
      rw [mem_singleton_iff.mp hR]
      exact (BORSUK_1.mem_prodRects h1 h2).mpr ⟨T1.carrier, b, h1.1, hB2.2.1 b hb, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp h).2
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ _).mp h).1,
        TARSKI.singleton (ZFMISC_1.product a T2.carrier), fun R hR => ?_, ZFMISC_1.th25.symm⟩
      rw [mem_singleton_iff.mp hR]
      exact (BORSUK_1.mem_prodRects h1 h2).mpr ⟨a, T2.carrier, hB1.2.1 a ha, h2.1, rfl⟩
  let Bas1 := CANTOR_1.FinMeetCl T1.carrier B1
  let Bas2 := CANTOR_1.FinMeetCl T2.carrier B2
  have hBas := th40 h1 h2 ((th23 h1 hB1.1).mp hB1) ((th23 h2 hB2.1).mp hB2)
  refine ⟨hPsub, hPop, _, hBas, ?_⟩
  intro U hU
  obtain ⟨a, b, haFM, hbFM, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
  obtain ⟨Y1, hY1T, hY1B1, hY1fin, rfl⟩ := CANTOR_1.def3.mp haFM
  obtain ⟨Y2, hY2T, hY2B2, hY2fin, rfl⟩ := CANTOR_1.def3.mp hbFM
  -- Intersect T1 Y1 × Intersect T2 Y2 = Intersect (T1×T2) ({ a × T2 | a ∈ Y1 } ∪ { T1 × b | b ∈ Y2 })
  let F1 := AXIOMS.sep P2 (fun W => ∃ a, a ∈ Y1 ∧ W = ZFMISC_1.product a T2.carrier)
  let F2 := AXIOMS.sep P1 (fun W => ∃ b, b ∈ Y2 ∧ W = ZFMISC_1.product T1.carrier b)
  have hF1fin : FINSET_1.isFinite F1 := by
    refine FINSET_1.sch_Finite (A := Y1) (fun S => FINSET_1.isFinite (AXIOMS.sep P2 (fun W => ∃ a, a ∈ S ∧ W = ZFMISC_1.product a T2.carrier))) hY1fin
      (by
        have h0 : AXIOMS.sep P2 (fun W => ∃ a, a ∈ (∅ : TarskiSet.{u}) ∧ W = ZFMISC_1.product a T2.carrier) = ∅ := by
          apply TARSKI.extensionality; intro W; rw [AXIOMS.sep_iff]
          exact ⟨fun ⟨_, a, ha, _⟩ => absurd ha (not_mem_empty a), fun h => absurd h (not_mem_empty W)⟩
        rw [h0]; exact FINSET_1.empty_isFinite)
      (fun a S _ _ ih => by
        have hsub : AXIOMS.sep P2 (fun W => ∃ a', a' ∈ S ∪ TARSKI.singleton a ∧ W = ZFMISC_1.product a' T2.carrier) ⊆
            AXIOMS.sep P2 (fun W => ∃ a', a' ∈ S ∧ W = ZFMISC_1.product a' T2.carrier) ∪ TARSKI.singleton (ZFMISC_1.product a T2.carrier) := fun W hW => by
          have ⟨hWP, a', ha', hWeq⟩ := (AXIOMS.sep_iff _ _ W).mp hW
          rcases mem_bunion_iff.mp ha' with hS | hSing
          · exact mem_bunion_iff.mpr (Or.inl ((AXIOMS.sep_iff _ _ W).mpr ⟨hWP, a', hS, hWeq⟩))
          · exact mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr ((mem_singleton_iff.mp hSing) ▸ hWeq)))
        exact FINSET_1.subset_isFinite hsub (FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite _)))
  have hF2fin : FINSET_1.isFinite F2 := by
    refine FINSET_1.sch_Finite (A := Y2) (fun S => FINSET_1.isFinite (AXIOMS.sep P1 (fun W => ∃ b, b ∈ S ∧ W = ZFMISC_1.product T1.carrier b))) hY2fin
      (by
        have h0 : AXIOMS.sep P1 (fun W => ∃ b, b ∈ (∅ : TarskiSet.{u}) ∧ W = ZFMISC_1.product T1.carrier b) = ∅ := by
          apply TARSKI.extensionality; intro W; rw [AXIOMS.sep_iff]
          exact ⟨fun ⟨_, b, hb, _⟩ => absurd hb (not_mem_empty b), fun h => absurd h (not_mem_empty W)⟩
        rw [h0]; exact FINSET_1.empty_isFinite)
      (fun b S _ _ ih => by
        have hsub : AXIOMS.sep P1 (fun W => ∃ b', b' ∈ S ∪ TARSKI.singleton b ∧ W = ZFMISC_1.product T1.carrier b') ⊆
            AXIOMS.sep P1 (fun W => ∃ b', b' ∈ S ∧ W = ZFMISC_1.product T1.carrier b') ∪ TARSKI.singleton (ZFMISC_1.product T1.carrier b) := fun W hW => by
          have ⟨hWP, b', hb', hWeq⟩ := (AXIOMS.sep_iff _ _ W).mp hW
          rcases mem_bunion_iff.mp hb' with hS | hSing
          · exact mem_bunion_iff.mpr (Or.inl ((AXIOMS.sep_iff _ _ W).mpr ⟨hWP, b', hS, hWeq⟩))
          · exact mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr ((mem_singleton_iff.mp hSing) ▸ hWeq)))
        exact FINSET_1.subset_isFinite hsub (FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite _)))
  have hFsubP : F1 ∪ F2 ⊆ P1 ∪ P2 := fun W hW => by
    rcases mem_bunion_iff.mp hW with h | h
    · exact mem_bunion_iff.mpr (Or.inr ((AXIOMS.sep_iff _ _ W).mp h).1)
    · exact mem_bunion_iff.mpr (Or.inl ((AXIOMS.sep_iff _ _ W).mp h).1)
  have hFsubB : F1 ∪ F2 ⊆ ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier) :=
    fun W hW => hPsub W (hFsubP W hW)
  refine CANTOR_1.def3.mpr ⟨F1 ∪ F2, hFsubB, hFsubP, FINSET_1.union_isFinite hF1fin hF2fin, ?_⟩
  apply TARSKI.extensionality; intro q
  change q ∈ ZFMISC_1.product (SETFAM_1.Intersect T1.carrier Y1) (SETFAM_1.Intersect T2.carrier Y2) ↔ q ∈ SETFAM_1.Intersect (ZFMISC_1.product T1.carrier T2.carrier) (F1 ∪ F2)
  rw [mem_Intersect_iff hFsubB]
  constructor
  · intro hq
    obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
    have ⟨hx1T, h1all⟩ := (mem_Intersect_iff hY1T).mp hx1
    have ⟨hx2T, h2all⟩ := (mem_Intersect_iff hY2T).mp hx2
    refine ⟨ZFMISC_1.th87.mpr ⟨hx1T, hx2T⟩, fun W hW => ?_⟩
    rcases mem_bunion_iff.mp hW with h | h
    · obtain ⟨a, haY1, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp h).2
      exact ZFMISC_1.th87.mpr ⟨h1all a haY1, hx2T⟩
    · obtain ⟨b, hbY2, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp h).2
      exact ZFMISC_1.th87.mpr ⟨hx1T, h2all b hbY2⟩
  · rintro ⟨hqP, hall⟩
    obtain ⟨x1, x2, hx1T, hx2T, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hqP
    apply ZFMISC_1.th87.mpr
    refine ⟨(mem_Intersect_iff hY1T).mpr ⟨hx1T, fun a haY1 => ?_⟩,
      (mem_Intersect_iff hY2T).mpr ⟨hx2T, fun b hbY2 => ?_⟩⟩
    · have haSub : ZFMISC_1.product a T2.carrier ⊆ ZFMISC_1.product T1.carrier T2.carrier := fun p hp => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hY1T a haY1) u hu, hv⟩
      have hW : ZFMISC_1.product a T2.carrier ∈ F1 :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr haSub, a, hY1B1 a haY1, rfl⟩, a, haY1, rfl⟩
      exact (ZFMISC_1.th87.mp (hall _ (mem_bunion_iff.mpr (Or.inl hW)))).1
    · have hbSub : ZFMISC_1.product T1.carrier b ⊆ ZFMISC_1.product T1.carrier T2.carrier := fun p hp => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        exact ZFMISC_1.th87.mpr ⟨hu, mem_bool_iff.mp (hY2T b hbY2) v hv⟩
      have hW : ZFMISC_1.product T1.carrier b ∈ F2 :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hbSub, b, hY2B2 b hbY2, rfl⟩, b, hbY2, rfl⟩
      exact (ZFMISC_1.th87.mp (hall _ (mem_bunion_iff.mpr (Or.inr hW)))).2

/-- YELLOW_9:42: Product of unions of families equals union of pairwise products. -/
theorem th42 {X1 X2 A1 A2 : TarskiSet.{u}}
    (hA1 : A1 ⊆ ZFMISC_1.bool X1) (hA2 : A2 ⊆ ZFMISC_1.bool X2) :
    ZFMISC_1.product (TARSKI.union A1) (TARSKI.union A2) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X1 X2))
        (fun U => ∃ a b, a ∈ A1 ∧ b ∈ A2 ∧ U = ZFMISC_1.product a b)) := by
  apply TARSKI.extensionality; intro p
  rw [TARSKI.def4]
  constructor
  · intro hp
    obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    obtain ⟨a, hx1a, ha1⟩ := (TARSKI.def4 A1 x1).mp hx1
    obtain ⟨b, hx2b, hb2⟩ := (TARSKI.def4 A2 x2).mp hx2
    have habSub : ZFMISC_1.product a b ⊆ ZFMISC_1.product X1 X2 := fun q hq => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
      exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hA1 a ha1) u hu, mem_bool_iff.mp (hA2 b hb2) v hv⟩
    exact ⟨ZFMISC_1.product a b, ZFMISC_1.th87.mpr ⟨hx1a, hx2b⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr habSub, a, b, ha1, hb2, rfl⟩⟩
  · rintro ⟨U, hpU, hUF⟩
    obtain ⟨a, b, ha1, hb2, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUF).2
    obtain ⟨x1, x2, hx1a, hx2b, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpU
    exact ZFMISC_1.th87.mpr ⟨(TARSKI.def4 A1 x1).mpr ⟨a, hx1a, ha1⟩, (TARSKI.def4 A2 x2).mpr ⟨b, hx2b, hb2⟩⟩

/-- YELLOW_9:43: If B1, B2 are prebases of T1, T2 covering T1, T2, then { a × b | a ∈ B1, b ∈ B2 } is a prebasis of prodTop T1 T2. -/
theorem th43 {T1 T2 : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    {B1 B2 : TarskiSet.{u}} (hB1 : CANTOR_1.isPrebasis T1 B1) (hB2 : CANTOR_1.isPrebasis T2 B2)
    (hcov1 : TARSKI.union B1 = T1.carrier) (hcov2 : TARSKI.union B2 = T2.carrier) :
    let P := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
      (fun U => ∃ a b, a ∈ B1 ∧ b ∈ B2 ∧ U = ZFMISC_1.product a b)
    CANTOR_1.isPrebasis (BORSUK_1.prodTop T1 T2) P := by
  intro P
  have hPsub : P ⊆ ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier) := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hPop : TOPS_2.isOpenFamily (BORSUK_1.prodTop T1 T2) P := fun U hU => by
    obtain ⟨a, b, ha, hb, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ _).mp hU).1,
      TARSKI.singleton (ZFMISC_1.product a b), fun R hR => ?_, ZFMISC_1.th25.symm⟩
    rw [mem_singleton_iff.mp hR]
    exact (BORSUK_1.mem_prodRects h1 h2).mpr ⟨a, b, hB1.2.1 a ha, hB2.2.1 b hb, rfl⟩
  -- Every a × T2 and T1 × b is in UniCl (T1×T2) P!
  have hP12 := th41 h1 h2 hB1 hB2
  have hP12sub : (AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
        (fun U => ∃ b, b ∈ B2 ∧ U = ZFMISC_1.product T1.carrier b) ∪
      AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier))
        (fun U => ∃ a, a ∈ B1 ∧ U = ZFMISC_1.product a T2.carrier)) ⊆
      CANTOR_1.UniCl (ZFMISC_1.product T1.carrier T2.carrier) P := by
    intro U hU
    apply (CANTOR_1.def1 hPsub).mpr
    rcases mem_bunion_iff.mp hU with h | h
    · obtain ⟨b, hb, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp h).2
      let F := AXIOMS.sep P (fun W => ∃ a, a ∈ B1 ∧ W = ZFMISC_1.product a b)
      have hFP : F ⊆ P := fun _ hW => ((AXIOMS.sep_iff _ _ _).mp hW).1
      refine ⟨F, fun W hW => hPsub W (hFP W hW), hFP, ?_⟩
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4]
      constructor
      · intro hp
        obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        rw [← hcov1] at hx1
        obtain ⟨a, hx1a, haB1⟩ := (TARSKI.def4 B1 x1).mp hx1
        have habSub : ZFMISC_1.product a b ⊆ ZFMISC_1.product T1.carrier T2.carrier := fun q hq => by
          obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
          exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hB1.1 a haB1) u hu, mem_bool_iff.mp (hB2.1 b hb) v hv⟩
        exact ⟨ZFMISC_1.product a b, ZFMISC_1.th87.mpr ⟨hx1a, hx2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr habSub, a, b, haB1, hb, rfl⟩, a, haB1, rfl⟩⟩
      · rintro ⟨W, hpW, hWF⟩
        obtain ⟨a, haB1, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWF).2
        obtain ⟨x1, x2, hx1a, hx2b, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpW
        exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hB1.1 a haB1) x1 hx1a, hx2b⟩
    · obtain ⟨a, ha, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp h).2
      let F := AXIOMS.sep P (fun W => ∃ b, b ∈ B2 ∧ W = ZFMISC_1.product a b)
      have hFP : F ⊆ P := fun _ hW => ((AXIOMS.sep_iff _ _ _).mp hW).1
      refine ⟨F, fun W hW => hPsub W (hFP W hW), hFP, ?_⟩
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4]
      constructor
      · intro hp
        obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        rw [← hcov2] at hx2
        obtain ⟨b, hx2b, hbB2⟩ := (TARSKI.def4 B2 x2).mp hx2
        have habSub : ZFMISC_1.product a b ⊆ ZFMISC_1.product T1.carrier T2.carrier := fun q hq => by
          obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
          exact ZFMISC_1.th87.mpr ⟨mem_bool_iff.mp (hB1.1 a ha) u hu, mem_bool_iff.mp (hB2.1 b hbB2) v hv⟩
        exact ⟨ZFMISC_1.product a b, ZFMISC_1.th87.mpr ⟨hx1, hx2b⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr habSub, a, b, ha, hbB2, rfl⟩, b, hbB2, rfl⟩⟩
      · rintro ⟨W, hpW, hWF⟩
        obtain ⟨b, hbB2, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWF).2
        obtain ⟨x1, x2, hx1a, hx2b, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpW
        exact ZFMISC_1.th87.mpr ⟨hx1a, mem_bool_iff.mp (hB2.1 b hbB2) x2 hx2b⟩
  have hProdTop := BORSUK_1.prodTop_isTopSpace h1 h2
  have hUP : CANTOR_1.isPrebasis (BORSUK_1.prodTop T1 T2) (CANTOR_1.UniCl (ZFMISC_1.product T1.carrier T2.carrier) P) := by
    have hUsub : CANTOR_1.UniCl (ZFMISC_1.product T1.carrier T2.carrier) P ⊆
        ZFMISC_1.bool (ZFMISC_1.product T1.carrier T2.carrier) := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    refine ⟨hUsub, fun U hU => ?_, ?_⟩
    · obtain ⟨Y, hYT, hYP, rfl⟩ := (CANTOR_1.def1 hPsub).mp hU
      exact hProdTop.2.1 Y hYT (fun W hW => hPop W (hYP W hW))
    · rcases hP12.2.2 with ⟨B, hB, hBFM⟩
      refine ⟨B, hB, fun U hU => ?_⟩
      obtain ⟨Y, hYT, hYP12, hYfin, rfl⟩ := CANTOR_1.def3.mp (hBFM U hU)
      exact CANTOR_1.def3.mpr ⟨Y, hYT, fun W hW => hP12sub W (hYP12 W hW), hYfin, rfl⟩
  exact th24 hProdTop hPsub hUP

/-! ## Section 5: Topological Augmentations, Extensions, and Refinements (Def4–Def6, Th44–Th61) -/

/-- YELLOW_9:def 4: T is a TopAugmentation of R iff T.toRelStr = R. -/
def isTopAugmentation (R : ORDERS_2.RelStr.{u}) (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  T.toRelStr = R

/-- YELLOW_9:44: Every TopRelStr T is a TopAugmentation of T.toRelStr. -/
theorem th44 (T : WAYBEL_9.TopRelStr.{u}) : isTopAugmentation T.toRelStr T := rfl

/-- YELLOW_9:45: TopAugmentation is symmetric. -/
theorem th45 {S T : WAYBEL_9.TopRelStr.{u}} (h : isTopAugmentation S.toRelStr T) :
    isTopAugmentation T.toRelStr S := h.symm

/-- YELLOW_9:46: TopAugmentation is transitive. -/
theorem th46 {R : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (h1 : isTopAugmentation R T1) (h2 : isTopAugmentation T1.toRelStr T2) :
    isTopAugmentation R T2 := h2.trans h1

/-- YELLOW_9:47: Equality of RelStr preserves up-completeness. -/
theorem th47 {S T : ORDERS_2.RelStr.{u}} (hEq : S = T) (hup : WAYBEL_0.isUpComplete S) :
    WAYBEL_0.isUpComplete T := hEq ▸ hup

/-- YELLOW_9:48: A TopAugmentation T of R with topology sigma R is a TopSpace (correct). -/
theorem th48 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {T : WAYBEL_9.TopRelStr.{u}} (hAug : isTopAugmentation R T)
    (hTop : T.topology = WAYBEL11.sigma R) :
    PRE_TOPC.isTopSpace T.toTopStruct := by
  have hCS := YELLOW_6.ConvergenceSpace_isTopSpace (S := R.toOneSorted) (C := WAYBEL11.ScottConvergence R) hRne
  have hEq : T.toTopStruct = YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R) := by
    have hcar : T.carrier = (YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R)).carrier := by
      rw [YELLOW_6.ConvergenceSpace_carrier]; exact congrArg (fun S : ORDERS_2.RelStr => S.carrier) hAug
    have hTop2 : T.topology = (YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R)).topology := hTop
    cases T with | mk ts r rr =>
      cases ts with | mk s t tf =>
        cases s with | mk c =>
          dsimp only [WAYBEL_9.TopRelStr.toTopStruct] at hcar hTop2 ⊢
          generalize YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R) = CS at hcar hTop2 ⊢
          cases CS with | mk s2 t2 tf2 =>
            cases s2 with | mk c2 =>
              simp only at hcar hTop2; subst hcar; subst hTop2; rfl
  rw [hEq]; exact hCS

/-- YELLOW_9:49: For a complete lattice S, a TopAugmentation T with topology sigma S is Scott. -/
theorem th49 {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset S) (hc : LATTICE3.isCompletePoset S)
    {T : WAYBEL_9.TopRelStr.{u}} (hAug : isTopAugmentation S T) (hTop : T.topology = WAYBEL11.sigma S) :
    WAYBEL11.isScott T := by
  have hcar : T.carrier = S.carrier := congrArg (fun S : ORDERS_2.RelStr => S.carrier) hAug
  exact WAYBEL11.th37 (hcar.symm ▸ hEx) (hcar.symm ▸ hSne) (hAug.symm ▸ hP) (hAug.symm ▸ hc) (hAug.symm ▸ hTop)

/-- YELLOW_9:50: Two complete Scott TopRelStrs with equal RelStr have the same open sets. -/
theorem th50 {S T : WAYBEL_9.TopRelStr.{u}} (hEq : S.toRelStr = T.toRelStr)
    (hScS : WAYBEL11.isScott S) (hScT : WAYBEL11.isScott T)
    {F : TarskiSet.{u}} (hF : F ⊆ S.carrier) :
    PRE_TOPC.isOpen S.toTopStruct F ↔ PRE_TOPC.isOpen T.toTopStruct F := by
  have hcar : S.carrier = T.carrier := congrArg (fun S : ORDERS_2.RelStr => S.carrier) hEq
  rw [hScS F hF, hScT F (hcar ▸ hF), hEq]

/-- YELLOW_9:51: For a complete lattice S, any Scott TopAugmentation T of S has topology sigma S. -/
theorem th51 {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset S) (hc : LATTICE3.isCompletePoset S)
    {T : WAYBEL_9.TopRelStr.{u}} (hAug : isTopAugmentation S T) (hSc : WAYBEL11.isScott T) :
    T.topology = WAYBEL11.sigma S := by
  have hcar : T.carrier = S.carrier := congrArg (fun S : ORDERS_2.RelStr => S.carrier) hAug
  have h32 := WAYBEL11.th32 (hcar.symm ▸ hEx) (hcar.symm ▸ hSne) (hAug.symm ▸ hP) (hAug.symm ▸ hc) hSc
  have hTop : T.topology = WAYBEL11.sigma T.toRelStr := congrArg PRE_TOPC.TopStruct.topology h32
  rw [hAug] at hTop; exact hTop

/-- YELLOW_9:52: Equal complete lattices have equal sigma topologies. -/
theorem th52 {S T : ORDERS_2.RelStr.{u}} (hEq : S = T) : WAYBEL11.sigma S = WAYBEL11.sigma T := by
  rw [hEq]

/-- YELLOW_9:def 5: T is a TopExtension of S iff T is a TopSpace with S.carrier = T.carrier and S.topology ⊆ T.topology. -/
def isTopExtension (S T : PRE_TOPC.TopStruct.{u}) : Prop :=
  PRE_TOPC.isTopSpace T ∧ S.carrier = T.carrier ∧ S.topology ⊆ T.topology

/-- Helper: given any subset family P ⊆ bool X, UniCl X (FinMeetCl X P) is a TopSpace topology on X with prebasis P. -/
private theorem genTopSpace (X P : TarskiSet.{u}) (hP : P ⊆ ZFMISC_1.bool X) :
    let tau := CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X P)
    let T : PRE_TOPC.TopStruct.{u} := ⟨⟨X⟩, tau, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1⟩
    PRE_TOPC.isTopSpace T ∧ CANTOR_1.isPrebasis T P := by
  intro tau T
  have hFMsub := CANTOR_1.FinMeetCl_isSubsetFamily X P
  have hTop : PRE_TOPC.isTopSpace T := by
    refine ⟨?_, ?_, ?_⟩
    · exact CANTOR_1.th1 hFMsub X (CANTOR_1.def3.mpr ⟨∅, fun _ h => absurd h (not_mem_empty _),
        fun _ h => absurd h (not_mem_empty _), FINSET_1.empty_isFinite, (SETFAM_1.def9_empty X).symm⟩)
    · intro F hFX hFtau
      have h1 : TARSKI.union F ∈ CANTOR_1.UniCl X tau :=
        (CANTOR_1.def1 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1)).mpr ⟨F, hFX, hFtau, rfl⟩
      rwa [th15 hFMsub] at h1
    · intro A B _ _ hA hB
      obtain ⟨F1, _, hF1, rfl⟩ := (CANTOR_1.def1 hFMsub).mp hA
      obtain ⟨F2, _, hF2, rfl⟩ := (CANTOR_1.def1 hFMsub).mp hB
      let G := AXIOMS.sep (CANTOR_1.FinMeetCl X P) (fun W => ∃ U1 U2, U1 ∈ F1 ∧ U2 ∈ F2 ∧ W = U1 ∩ U2)
      have hGFM : G ⊆ CANTOR_1.FinMeetCl X P := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
      apply (CANTOR_1.def1 hFMsub).mpr
      refine ⟨G, fun W hW => hFMsub W (hGFM W hW), hGFM, ?_⟩
      apply TARSKI.extensionality; intro z
      rw [mem_binter_iff, TARSKI.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨⟨U1, hz1, h1⟩, ⟨U2, hz2, h2⟩⟩
        obtain ⟨K1, hK1X, hK1P, hK1fin, hU1eq⟩ := CANTOR_1.def3.mp (hF1 U1 h1)
        obtain ⟨K2, hK2X, hK2P, hK2fin, hU2eq⟩ := CANTOR_1.def3.mp (hF2 U2 h2)
        have h12FM : U1 ∩ U2 ∈ CANTOR_1.FinMeetCl X P :=
          CANTOR_1.def3.mpr ⟨K1 ∪ K2,
            fun W hW => by rcases mem_bunion_iff.mp hW with h | h; exact hK1X W h; exact hK2X W h,
            fun W hW => by rcases mem_bunion_iff.mp hW with h | h; exact hK1P W h; exact hK2P W h,
            FINSET_1.union_isFinite hK1fin hK2fin,
            by rw [Intersect_bunion hK1X hK2X, ← hU1eq, ← hU2eq]⟩
        exact ⟨U1 ∩ U2, mem_binter_iff.mpr ⟨hz1, hz2⟩, (AXIOMS.sep_iff _ _ _).mpr ⟨h12FM, U1, U2, h1, h2, rfl⟩⟩
      · rintro ⟨W, hzW, hWG⟩
        obtain ⟨U1, U2, h1, h2, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWG).2
        have ⟨hz1, hz2⟩ := mem_binter_iff.mp hzW
        exact ⟨⟨U1, hz1, h1⟩, ⟨U2, hz2, h2⟩⟩
  have hPre : CANTOR_1.isPrebasis T P :=
    (th23 hTop hP).mpr ((th22 hTop hFMsub).mp rfl)
  exact ⟨hTop, hPre⟩

/-- YELLOW_9:53: Every TopStruct S has a TopExtension T with S.topology as a prebasis of T. -/
theorem th53 (S : PRE_TOPC.TopStruct.{u}) :
    ∃ T : PRE_TOPC.TopStruct.{u}, isTopExtension S T ∧ CANTOR_1.isPrebasis T S.topology := by
  have ⟨hTop, hPre⟩ := genTopSpace S.carrier S.topology S.topology_family
  exact ⟨_, ⟨hTop, rfl, hPre.2.1⟩, hPre⟩

/-- YELLOW_9:def 6: T is a Refinement of T1 and T2 iff T is a TopSpace with carrier T1 ∪ T2
and prebasis T1.topology ∪ T2.topology. -/
def isRefinement (T1 T2 T : PRE_TOPC.TopStruct.{u}) : Prop :=
  PRE_TOPC.isTopSpace T ∧ T.carrier = T1.carrier ∪ T2.carrier ∧
    CANTOR_1.isPrebasis T (T1.topology ∪ T2.topology)

/-- Existence of a Refinement for any two TopStructs T1, T2. -/
theorem exists_Refinement (T1 T2 : PRE_TOPC.TopStruct.{u}) :
    ∃ T : PRE_TOPC.TopStruct.{u}, isRefinement T1 T2 T := by
  have hPsub : T1.topology ∪ T2.topology ⊆ ZFMISC_1.bool (T1.carrier ∪ T2.carrier) := fun U hU => by
    rcases mem_bunion_iff.mp hU with h | h
    · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inl (mem_bool_iff.mp (T1.topology_family U h) z hz)))
    · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inr (mem_bool_iff.mp (T2.topology_family U h) z hz)))
  have ⟨hTop, hPre⟩ := genTopSpace (T1.carrier ∪ T2.carrier) (T1.topology ∪ T2.topology) hPsub
  exact ⟨_, hTop, rfl, hPre⟩

/-- YELLOW_9:54: Any two Refinements of T1, T2 are equal as TopStructs. -/
theorem th54 {T1 T2 T T' : PRE_TOPC.TopStruct.{u}}
    (h1 : isRefinement T1 T2 T) (h2 : isRefinement T1 T2 T') : T = T' := by
  have hcar : T.carrier = T'.carrier := h1.2.1.trans h2.2.1.symm
  have htop : T.topology = T'.topology := th26 h1.1 h2.1 hcar h1.2.2 h2.2.2
  cases T with | mk s1 t1 f1 =>
    cases T' with | mk s2 t2 f2 =>
      cases s1 with | mk c1 =>
        cases s2 with | mk c2 =>
          simp only at hcar htop; subst hcar; subst htop; rfl

/-- YELLOW_9:55: Refinement is symmetric in T1 and T2. -/
theorem th55 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (h : isRefinement T1 T2 T) :
    isRefinement T2 T1 T := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2.1]; apply TARSKI.extensionality; intro z; rw [mem_bunion_iff, mem_bunion_iff]; exact or_comm
  · have heq : T1.topology ∪ T2.topology = T2.topology ∪ T1.topology := by
      apply TARSKI.extensionality; intro z; rw [mem_bunion_iff, mem_bunion_iff]; exact or_comm
    exact heq ▸ h.2.2

/-- YELLOW_9:56: For a Refinement T of T1, T2, T1.topology ∪ T2.topology is a prebasis of T. -/
theorem th56 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (h : isRefinement T1 T2 T) :
    CANTOR_1.isPrebasis T (T1.topology ∪ T2.topology) := h.2.2

/-- YELLOW_9:57: If T1.carrier = T2.carrier, then a Refinement T of T1, T2 is a TopExtension of both T1 and T2. -/
theorem th57 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (hcar : T1.carrier = T2.carrier)
    (h : isRefinement T1 T2 T) :
    isTopExtension T1 T ∧ isTopExtension T2 T := by
  have hcar1 : T1.carrier = T.carrier := by
    rw [h.2.1, hcar]; apply TARSKI.extensionality; intro z; rw [mem_bunion_iff]; exact ⟨Or.inl, fun h => h.elim id id⟩
  refine ⟨⟨h.1, hcar1, fun U hU => h.2.2.2.1 U (mem_bunion_iff.mpr (Or.inl hU))⟩,
    ⟨h.1, hcar.symm.trans hcar1, fun U hU => h.2.2.2.1 U (mem_bunion_iff.mpr (Or.inr hU))⟩⟩

/-- YELLOW_9:58: If B1 is a prebasis of T1 and B2 is a prebasis of T2, then
B1 ∪ B2 ∪ {T1.carrier, T2.carrier} is a prebasis of any Refinement T of T1, T2. -/
theorem th58 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hRef : isRefinement T1 T2 T) {B1 B2 : TarskiSet.{u}}
    (hB1 : CANTOR_1.isPrebasis T1 B1) (hB2 : CANTOR_1.isPrebasis T2 B2) :
    CANTOR_1.isPrebasis T (B1 ∪ B2 ∪ TARSKI.upair T1.carrier T2.carrier) := by
  let P := B1 ∪ B2 ∪ TARSKI.upair T1.carrier T2.carrier
  have hPsub : P ⊆ ZFMISC_1.bool T.carrier := fun U hU => by
    rw [hRef.2.1]
    rcases mem_bunion_iff.mp hU with h12 | hpair
    · rcases mem_bunion_iff.mp h12 with h | h
      · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inl (mem_bool_iff.mp (hB1.1 U h) z hz)))
      · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inr (mem_bool_iff.mp (hB2.1 U h) z hz)))
    · rcases mem_upair_iff.mp hpair with rfl | rfl
      · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inl hz))
      · exact mem_bool_iff.mpr (fun z hz => mem_bunion_iff.mpr (Or.inr hz))
  have hPop : TOPS_2.isOpenFamily T P := fun U hU => by
    rcases mem_bunion_iff.mp hU with h12 | hpair
    · rcases mem_bunion_iff.mp h12 with h | h
      · exact hRef.2.2.2.1 U (mem_bunion_iff.mpr (Or.inl (hB1.2.1 U h)))
      · exact hRef.2.2.2.1 U (mem_bunion_iff.mpr (Or.inr (hB2.2.1 U h)))
    · rcases mem_upair_iff.mp hpair with rfl | rfl
      · exact hRef.2.2.2.1 _ (mem_bunion_iff.mpr (Or.inl h1.1))
      · exact hRef.2.2.2.1 _ (mem_bunion_iff.mpr (Or.inr h2.1))
  -- Show T1.topology ∪ T2.topology ⊆ UniCl T.carrier (FinMeetCl T.carrier P)
  have hFMsub := CANTOR_1.FinMeetCl_isSubsetFamily T.carrier P
  have hT12_sub : T1.topology ∪ T2.topology ⊆ CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier P) := by
    intro O hO
    rcases mem_bunion_iff.mp hO with hO1 | hO2
    · have hBas1 := (th23 h1 hB1.1).mp hB1
      obtain ⟨Y, _, hYFM, rfl⟩ := (CANTOR_1.def1 hBas1.1).mp (hBas1.2.2 O hO1)
      apply (CANTOR_1.def1 hFMsub).mpr
      have hY_in_FM : Y ⊆ CANTOR_1.FinMeetCl T.carrier P := fun U hU => by
        obtain ⟨K, hKT1, hKB1, hKfin, rfl⟩ := CANTOR_1.def3.mp (hYFM U hU)
        have hK'T : K ∪ TARSKI.singleton T1.carrier ⊆ ZFMISC_1.bool T.carrier := fun W hW => by
          rcases mem_bunion_iff.mp hW with h | h
          · exact hPsub W (mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inl (hKB1 W h)))))
          · rw [mem_singleton_iff.mp h]; exact hPsub T1.carrier (mem_bunion_iff.mpr (Or.inr (mem_upair_iff.mpr (Or.inl rfl))))
        refine CANTOR_1.def3.mpr ⟨K ∪ TARSKI.singleton T1.carrier, hK'T,
          fun W hW => by
            rcases mem_bunion_iff.mp hW with h | h
            · exact mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inl (hKB1 W h))))
            · rw [mem_singleton_iff.mp h]; exact mem_bunion_iff.mpr (Or.inr (mem_upair_iff.mpr (Or.inl rfl))),
          FINSET_1.union_isFinite hKfin (FINSET_1.singleton_isFinite _), ?_⟩
        apply TARSKI.extensionality; intro z
        rw [mem_Intersect_iff hKT1, mem_Intersect_iff hK'T]
        constructor
        · rintro ⟨hz1, hall⟩
          refine ⟨hRef.2.1.symm ▸ mem_bunion_iff.mpr (Or.inl hz1), fun W hW => ?_⟩
          rcases mem_bunion_iff.mp hW with h | h; exact hall W h; rw [mem_singleton_iff.mp h]; exact hz1
        · rintro ⟨_, hall⟩
          exact ⟨hall T1.carrier (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))),
            fun W hW => hall W (mem_bunion_iff.mpr (Or.inl hW))⟩
      exact ⟨Y, fun U hU => hFMsub U (hY_in_FM U hU), hY_in_FM, rfl⟩
    · have hBas2 := (th23 h2 hB2.1).mp hB2
      obtain ⟨Y, _, hYFM, rfl⟩ := (CANTOR_1.def1 hBas2.1).mp (hBas2.2.2 O hO2)
      apply (CANTOR_1.def1 hFMsub).mpr
      have hY_in_FM : Y ⊆ CANTOR_1.FinMeetCl T.carrier P := fun U hU => by
        obtain ⟨K, hKT2, hKB2, hKfin, rfl⟩ := CANTOR_1.def3.mp (hYFM U hU)
        have hK'T : K ∪ TARSKI.singleton T2.carrier ⊆ ZFMISC_1.bool T.carrier := fun W hW => by
          rcases mem_bunion_iff.mp hW with h | h
          · exact hPsub W (mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inr (hKB2 W h)))))
          · rw [mem_singleton_iff.mp h]; exact hPsub T2.carrier (mem_bunion_iff.mpr (Or.inr (mem_upair_iff.mpr (Or.inr rfl))))
        refine CANTOR_1.def3.mpr ⟨K ∪ TARSKI.singleton T2.carrier, hK'T,
          fun W hW => by
            rcases mem_bunion_iff.mp hW with h | h
            · exact mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inr (hKB2 W h))))
            · rw [mem_singleton_iff.mp h]; exact mem_bunion_iff.mpr (Or.inr (mem_upair_iff.mpr (Or.inr rfl))),
          FINSET_1.union_isFinite hKfin (FINSET_1.singleton_isFinite _), ?_⟩
        apply TARSKI.extensionality; intro z
        rw [mem_Intersect_iff hKT2, mem_Intersect_iff hK'T]
        constructor
        · rintro ⟨hz2, hall⟩
          refine ⟨hRef.2.1.symm ▸ mem_bunion_iff.mpr (Or.inr hz2), fun W hW => ?_⟩
          rcases mem_bunion_iff.mp hW with h | h; exact hall W h; rw [mem_singleton_iff.mp h]; exact hz2
        · rintro ⟨_, hall⟩
          exact ⟨hall T2.carrier (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))),
            fun W hW => hall W (mem_bunion_iff.mpr (Or.inl hW))⟩
      exact ⟨Y, fun U hU => hFMsub U (hY_in_FM U hU), hY_in_FM, rfl⟩
  -- Since T1.topology ∪ T2.topology is a prebasis of T and ⊆ UniCl (FinMeetCl P),
  -- T.topology = UniCl (FinMeetCl (T1∪T2)) ⊆ UniCl (FinMeetCl (UniCl (FinMeetCl P))) = UniCl (FinMeetCl P) ⊆ T.topology!
  have hRefBas := (th23 hRef.1 hRef.2.2.1).mp hRef.2.2
  have hUFM_sub : CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier P) ⊆ ZFMISC_1.bool T.carrier :=
    fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hFM_sub_FM : CANTOR_1.FinMeetCl T.carrier (T1.topology ∪ T2.topology) ⊆
      CANTOR_1.FinMeetCl T.carrier (CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier P)) := fun U hU => by
    obtain ⟨Y, hYT, hY12, hYfin, rfl⟩ := CANTOR_1.def3.mp hU
    exact CANTOR_1.def3.mpr ⟨Y, hYT, fun W hW => hT12_sub W (hY12 W hW), hYfin, rfl⟩
  have hTopSub : T.topology ⊆ CANTOR_1.UniCl T.carrier (CANTOR_1.FinMeetCl T.carrier P) := by
    intro O hO
    have hO1 := (th19 hRefBas.1 (CANTOR_1.FinMeetCl_isSubsetFamily T.carrier _)).1 hFM_sub_FM O (hRefBas.2.2 O hO)
    rw [th21 hFMsub] at hO1
    have hFMFM : CANTOR_1.FinMeetCl T.carrier (CANTOR_1.FinMeetCl T.carrier P) ⊆ CANTOR_1.FinMeetCl T.carrier P := fun W hW => by
      obtain ⟨Y, _, hYFM, hYfin, rfl⟩ := CANTOR_1.def3.mp hW
      exact FINSET_1.sch_Finite (A := Y) (fun F => SETFAM_1.Intersect T.carrier F ∈ CANTOR_1.FinMeetCl T.carrier P) hYfin
        (CANTOR_1.def3.mpr ⟨∅, fun _ h => absurd h (not_mem_empty _), fun _ h => absurd h (not_mem_empty _),
          FINSET_1.empty_isFinite, rfl⟩)
        (fun A F hAY hFY ih => by
          have hFT : F ⊆ ZFMISC_1.bool T.carrier := fun B hB => hFMsub B (hYFM B (hFY B hB))
          have hAT : TARSKI.singleton A ⊆ ZFMISC_1.bool T.carrier := fun B hB => (mem_singleton_iff.mp hB).symm ▸ hFMsub A (hYFM A hAY)
          rw [Intersect_bunion hFT hAT]
          have hSA : SETFAM_1.Intersect T.carrier (TARSKI.singleton A) = A := by
            apply TARSKI.extensionality; intro z
            rw [mem_Intersect_iff hAT]
            exact ⟨fun hz => hz.2 A (mem_singleton_iff.mpr rfl),
              fun hz => ⟨mem_bool_iff.mp (hFMsub A (hYFM A hAY)) z hz, fun B hB => (mem_singleton_iff.mp hB).symm ▸ hz⟩⟩
          rw [hSA]
          obtain ⟨K1, hK1T, hK1P, hK1fin, hIFeq⟩ := CANTOR_1.def3.mp ih
          obtain ⟨K2, hK2T, hK2P, hK2fin, hAeq⟩ := CANTOR_1.def3.mp (hYFM A hAY)
          exact CANTOR_1.def3.mpr ⟨K1 ∪ K2,
            fun B hB => by rcases mem_bunion_iff.mp hB with h | h; exact hK1T B h; exact hK2T B h,
            fun B hB => by rcases mem_bunion_iff.mp hB with h | h; exact hK1P B h; exact hK2P B h,
            FINSET_1.union_isFinite hK1fin hK2fin, by rw [Intersect_bunion hK1T hK2T, ← hIFeq, ← hAeq]⟩)
    exact (th19 (CANTOR_1.FinMeetCl_isSubsetFamily T.carrier _) hFMsub).1 hFMFM O hO1
  apply (th23 hRef.1 hPsub).mpr
  refine ⟨hFMsub, fun U hU => ?_, hTopSub⟩
  obtain ⟨Y, _, hYP, hYfin, rfl⟩ := CANTOR_1.def3.mp hU
  exact FINSET_1.sch_Finite (A := Y) (fun F => PRE_TOPC.isOpen T (SETFAM_1.Intersect T.carrier F)) hYfin
    (by rw [SETFAM_1.def9_empty]; exact hRef.1.1)
    (fun A F hAY hFY ih => by
      have hFT : F ⊆ ZFMISC_1.bool T.carrier := fun B hB => hPsub B (hYP B (hFY B hB))
      have hAT : TARSKI.singleton A ⊆ ZFMISC_1.bool T.carrier := fun B hB => (mem_singleton_iff.mp hB).symm ▸ hPsub A (hYP A hAY)
      rw [Intersect_bunion hFT hAT]
      have hSA : SETFAM_1.Intersect T.carrier (TARSKI.singleton A) = A := by
        apply TARSKI.extensionality; intro z
        rw [mem_Intersect_iff hAT]
        exact ⟨fun hz => hz.2 A (mem_singleton_iff.mpr rfl),
          fun hz => ⟨mem_bool_iff.mp (hPsub A (hYP A hAY)) z hz, fun B hB => (mem_singleton_iff.mp hB).symm ▸ hz⟩⟩
      rw [hSA]
      exact hRef.1.2.2 _ A (Intersect_sub hFT) (mem_bool_iff.mp (hPsub A (hYP A hAY))) ih (hPop A (hYP A hAY)))

/-- YELLOW_9:59: For Bases B1 of T1 and B2 of T2, B1 ∪ B2 ∪ INTERSECTION(B1, B2) is a Basis of any Refinement T. -/
theorem th59 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hRef : isRefinement T1 T2 T) {B1 B2 : TarskiSet.{u}}
    (hB1 : CANTOR_1.isBasis T1 B1) (hB2 : CANTOR_1.isBasis T2 B2) :
    CANTOR_1.isBasis T (B1 ∪ B2 ∪ SETFAM_1.familyIntersection B1 B2) := by
  let B := B1 ∪ B2 ∪ SETFAM_1.familyIntersection B1 B2
  apply th32
  · intro U hU
    rcases mem_bunion_iff.mp hU with h12 | hI
    · rcases mem_bunion_iff.mp h12 with h | h
      · exact hRef.2.2.2.1 U (mem_bunion_iff.mpr (Or.inl (hB1.2.1 U h)))
      · exact hRef.2.2.2.1 U (mem_bunion_iff.mpr (Or.inr (hB2.2.1 U h)))
    · obtain ⟨A1, A2, hA1, hA2, rfl⟩ := (SETFAM_1.def5 B1 B2 U).mp hI
      have h1op : PRE_TOPC.isOpen T A1 := hRef.2.2.2.1 A1 (mem_bunion_iff.mpr (Or.inl (hB1.2.1 A1 hA1)))
      have h2op : PRE_TOPC.isOpen T A2 := hRef.2.2.2.1 A2 (mem_bunion_iff.mpr (Or.inr (hB2.2.1 A2 hA2)))
      exact hRef.1.2.2 A1 A2 (mem_bool_iff.mp (T.topology_family A1 h1op)) (mem_bool_iff.mp (T.topology_family A2 h2op)) h1op h2op
  · intro O hOop p hpO
    have hRefBas := (th23 hRef.1 hRef.2.2.1).mp hRef.2.2
    obtain ⟨U, hUFM, hpU, hUO⟩ := (th31 hRef.1 hRefBas (mem_bool_iff.mp (T.topology_family O hOop))).mp hOop p hpO
    obtain ⟨Y, hYT, hY12, hYfin, rfl⟩ := CANTOR_1.def3.mp hUFM
    -- Partition Y into Y1 ⊆ T1.topology and Y2 ⊆ T2.topology
    let Y1 := Y ∩ T1.topology
    let Y2 := Y ∩ T2.topology
    have hY1fin : FINSET_1.isFinite Y1 := FINSET_1.subset_isFinite XBOOLE_1.th17 hYfin
    have hY2fin : FINSET_1.isFinite Y2 := FINSET_1.subset_isFinite XBOOLE_1.th17 hYfin
    have hY1sub : Y1 ⊆ ZFMISC_1.bool T1.carrier := fun W hW => T1.topology_family W (mem_binter_iff.mp hW).2
    have hY2sub : Y2 ⊆ ZFMISC_1.bool T2.carrier := fun W hW => T2.topology_family W (mem_binter_iff.mp hW).2
    have hO1op : PRE_TOPC.isOpen T1 (SETFAM_1.Intersect T1.carrier Y1) :=
      FINSET_1.sch_Finite (A := Y1) (fun F => PRE_TOPC.isOpen T1 (SETFAM_1.Intersect T1.carrier F)) hY1fin
        (by rw [SETFAM_1.def9_empty]; exact h1.1)
        (fun A F hAY hFY ih => by
          have hFT : F ⊆ ZFMISC_1.bool T1.carrier := fun W hW => hY1sub W (hFY W hW)
          have hAT : TARSKI.singleton A ⊆ ZFMISC_1.bool T1.carrier := fun W hW => (mem_singleton_iff.mp hW).symm ▸ hY1sub A hAY
          rw [Intersect_bunion hFT hAT]
          have hSA : SETFAM_1.Intersect T1.carrier (TARSKI.singleton A) = A := by
            apply TARSKI.extensionality; intro z; rw [mem_Intersect_iff hAT]
            exact ⟨fun hz => hz.2 A (mem_singleton_iff.mpr rfl),
              fun hz => ⟨mem_bool_iff.mp (hY1sub A hAY) z hz, fun W hW => (mem_singleton_iff.mp hW).symm ▸ hz⟩⟩
          rw [hSA]
          exact h1.2.2 _ A (Intersect_sub hFT) (mem_bool_iff.mp (hY1sub A hAY)) ih (mem_binter_iff.mp hAY).2)
    have hO2op : PRE_TOPC.isOpen T2 (SETFAM_1.Intersect T2.carrier Y2) :=
      FINSET_1.sch_Finite (A := Y2) (fun F => PRE_TOPC.isOpen T2 (SETFAM_1.Intersect T2.carrier F)) hY2fin
        (by rw [SETFAM_1.def9_empty]; exact h2.1)
        (fun A F hAY hFY ih => by
          have hFT : F ⊆ ZFMISC_1.bool T2.carrier := fun W hW => hY2sub W (hFY W hW)
          have hAT : TARSKI.singleton A ⊆ ZFMISC_1.bool T2.carrier := fun W hW => (mem_singleton_iff.mp hW).symm ▸ hY2sub A hAY
          rw [Intersect_bunion hFT hAT]
          have hSA : SETFAM_1.Intersect T2.carrier (TARSKI.singleton A) = A := by
            apply TARSKI.extensionality; intro z; rw [mem_Intersect_iff hAT]
            exact ⟨fun hz => hz.2 A (mem_singleton_iff.mpr rfl),
              fun hz => ⟨mem_bool_iff.mp (hY2sub A hAY) z hz, fun W hW => (mem_singleton_iff.mp hW).symm ▸ hz⟩⟩
          rw [hSA]
          exact h2.2.2 _ A (Intersect_sub hFT) (mem_bool_iff.mp (hY2sub A hAY)) ih (mem_binter_iff.mp hAY).2)
    have ⟨hpT, hpAll⟩ := (mem_Intersect_iff hYT).mp hpU
    have hp12 : p ∈ T1.carrier ∨ p ∈ T2.carrier := mem_bunion_iff.mp (hRef.2.1 ▸ hpT)
    exact Classical.byCases
      (fun hBoth : p ∈ T1.carrier ∧ p ∈ T2.carrier => by
        have hpI1 : p ∈ SETFAM_1.Intersect T1.carrier Y1 :=
          (mem_Intersect_iff hY1sub).mpr ⟨hBoth.1, fun W hW => hpAll W (mem_binter_iff.mp hW).1⟩
        have hpI2 : p ∈ SETFAM_1.Intersect T2.carrier Y2 :=
          (mem_Intersect_iff hY2sub).mpr ⟨hBoth.2, fun W hW => hpAll W (mem_binter_iff.mp hW).1⟩
        obtain ⟨a1, ha1B1, hpa1, ha1sub⟩ := (th31 h1 hB1 (Intersect_sub hY1sub)).mp hO1op p hpI1
        obtain ⟨a2, ha2B2, hpa2, ha2sub⟩ := (th31 h2 hB2 (Intersect_sub hY2sub)).mp hO2op p hpI2
        refine ⟨a1 ∩ a2, mem_bunion_iff.mpr (Or.inr ((SETFAM_1.def5 B1 B2 _).mpr ⟨a1, a2, ha1B1, ha2B2, rfl⟩)),
          mem_binter_iff.mpr ⟨hpa1, hpa2⟩, fun z hz => hUO z ?_⟩
        have ⟨hz1, hz2⟩ := mem_binter_iff.mp hz
        refine (mem_Intersect_iff hYT).mpr ⟨hRef.2.1.symm ▸ mem_bunion_iff.mpr (Or.inl (mem_bool_iff.mp (hB1.1 a1 ha1B1) z hz1)),
          fun W hWY => ?_⟩
        rcases mem_bunion_iff.mp (hY12 W hWY) with hW1 | hW2
        · exact ((mem_Intersect_iff hY1sub).mp (ha1sub z hz1)).2 W (mem_binter_iff.mpr ⟨hWY, hW1⟩)
        · exact ((mem_Intersect_iff hY2sub).mp (ha2sub z hz2)).2 W (mem_binter_iff.mpr ⟨hWY, hW2⟩))
      (fun hNotBoth => by
        rcases hp12 with hp1 | hp2
        · have hpnot2 : p ∉ T2.carrier := fun hp2 => hNotBoth ⟨hp1, hp2⟩
          have hY2empty : Y2 = ∅ := by
            apply TARSKI.extensionality; intro W
            exact ⟨fun hW => absurd (mem_bool_iff.mp (hY2sub W hW) p (hpAll W (mem_binter_iff.mp hW).1)) hpnot2,
              fun h => absurd h (not_mem_empty W)⟩
          have hpI1 : p ∈ SETFAM_1.Intersect T1.carrier Y1 :=
            (mem_Intersect_iff hY1sub).mpr ⟨hp1, fun W hW => hpAll W (mem_binter_iff.mp hW).1⟩
          obtain ⟨a1, ha1B1, hpa1, ha1sub⟩ := (th31 h1 hB1 (Intersect_sub hY1sub)).mp hO1op p hpI1
          refine ⟨a1, mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inl ha1B1))), hpa1, fun z hz => hUO z ?_⟩
          refine (mem_Intersect_iff hYT).mpr ⟨hRef.2.1.symm ▸ mem_bunion_iff.mpr (Or.inl (mem_bool_iff.mp (hB1.1 a1 ha1B1) z hz)),
            fun W hWY => ?_⟩
          rcases mem_bunion_iff.mp (hY12 W hWY) with hW1 | hW2
          · exact ((mem_Intersect_iff hY1sub).mp (ha1sub z hz)).2 W (mem_binter_iff.mpr ⟨hWY, hW1⟩)
          · exact absurd (hY2empty ▸ mem_binter_iff.mpr ⟨hWY, hW2⟩) (not_mem_empty W)
        · have hpnot1 : p ∉ T1.carrier := fun hp1 => hNotBoth ⟨hp1, hp2⟩
          have hY1empty : Y1 = ∅ := by
            apply TARSKI.extensionality; intro W
            exact ⟨fun hW => absurd (mem_bool_iff.mp (hY1sub W hW) p (hpAll W (mem_binter_iff.mp hW).1)) hpnot1,
              fun h => absurd h (not_mem_empty W)⟩
          have hpI2 : p ∈ SETFAM_1.Intersect T2.carrier Y2 :=
            (mem_Intersect_iff hY2sub).mpr ⟨hp2, fun W hW => hpAll W (mem_binter_iff.mp hW).1⟩
          obtain ⟨a2, ha2B2, hpa2, ha2sub⟩ := (th31 h2 hB2 (Intersect_sub hY2sub)).mp hO2op p hpI2
          refine ⟨a2, mem_bunion_iff.mpr (Or.inl (mem_bunion_iff.mpr (Or.inr ha2B2))), hpa2, fun z hz => hUO z ?_⟩
          refine (mem_Intersect_iff hYT).mpr ⟨hRef.2.1.symm ▸ mem_bunion_iff.mpr (Or.inr (mem_bool_iff.mp (hB2.1 a2 ha2B2) z hz)),
            fun W hWY => ?_⟩
          rcases mem_bunion_iff.mp (hY12 W hWY) with hW1 | hW2
          · exact absurd (hY1empty ▸ mem_binter_iff.mpr ⟨hWY, hW1⟩) (not_mem_empty W)
          · exact ((mem_Intersect_iff hY2sub).mp (ha2sub z hz)).2 W (mem_binter_iff.mpr ⟨hWY, hW2⟩))

/-- YELLOW_9:60: If T1.carrier = T2.carrier, then INTERSECTION(T1.topology, T2.topology) is a Basis of any Refinement T. -/
theorem th60 {T1 T2 T : PRE_TOPC.TopStruct.{u}} (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hcar : T1.carrier = T2.carrier) (hRef : isRefinement T1 T2 T) :
    CANTOR_1.isBasis T (SETFAM_1.familyIntersection T1.topology T2.topology) := by
  have hBas1 : CANTOR_1.isBasis T1 T1.topology := ⟨T1.topology_family, fun _ h => h, CANTOR_1.th1 T1.topology_family⟩
  have hBas2 : CANTOR_1.isBasis T2 T2.topology := ⟨T2.topology_family, fun _ h => h, CANTOR_1.th1 T2.topology_family⟩
  have h59 := th59 h1 h2 hRef hBas1 hBas2
  have hEq : T1.topology ∪ T2.topology ∪ SETFAM_1.familyIntersection T1.topology T2.topology =
      SETFAM_1.familyIntersection T1.topology T2.topology := by
    apply TARSKI.extensionality; intro U
    rw [mem_bunion_iff, mem_bunion_iff]
    constructor
    · rintro ((hU1 | hU2) | hI)
      · refine (SETFAM_1.def5 _ _ U).mpr ⟨U, T2.carrier, hU1, h2.1, ?_⟩
        apply TARSKI.extensionality; intro z; rw [mem_binter_iff]
        exact ⟨fun hz => ⟨hz, hcar ▸ mem_bool_iff.mp (T1.topology_family U hU1) z hz⟩, fun h => h.1⟩
      · refine (SETFAM_1.def5 _ _ U).mpr ⟨T1.carrier, U, h1.1, hU2, ?_⟩
        apply TARSKI.extensionality; intro z; rw [mem_binter_iff]
        exact ⟨fun hz => ⟨hcar.symm ▸ mem_bool_iff.mp (T2.topology_family U hU2) z hz, hz⟩, fun h => h.2⟩
      · exact hI
    · exact Or.inr
  rwa [hEq] at h59

/-- YELLOW_9:61: For two TopSpace augmentations T1, T2 of L, INTERSECTION(T1.topology, T2.topology) is a Basis of any Refinement T. -/
theorem th61 {L : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1.toTopStruct) (h2 : PRE_TOPC.isTopSpace T2.toTopStruct)
    (hAug1 : isTopAugmentation L T1) (hAug2 : isTopAugmentation L T2)
    (hRef : isRefinement T1.toTopStruct T2.toTopStruct T) :
    CANTOR_1.isBasis T (SETFAM_1.familyIntersection T1.topology T2.topology) :=
  th60 h1 h2 ((congrArg (fun S : ORDERS_2.RelStr => S.carrier) hAug1).trans (congrArg (fun S : ORDERS_2.RelStr => S.carrier) hAug2).symm) hRef

end YELLOW_9
