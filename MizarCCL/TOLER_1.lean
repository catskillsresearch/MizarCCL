module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.RELAT_2
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD1
public import MizarCCL.ORDERS_1
public import MizarCCL.EQREL_1

@[expose] public section

/-!
# TOLER_1 — Relations of Tolerance

Translation of `vendor/mml/toler_1.miz` (Krzysztof Hryniewiecki, 1990).

- All 40 numbered theorems (`th1`–`th40`, 0 canceled).
- All 4 definitions (`isTolSet` / `def1`, `isTolClassLike` / `def2`, `TolSets` / `def3`, `TolClasses` / `def4`),
  modes/synonyms `isTolClass`, `neighbourhood`, and redefinitions.
- Scheme `sch_ToleranceEx` (`TOLER_1:sch ToleranceEx`).
- Cluster registrations for empty relations and `T |_2 Y`.
-/

namespace TOLER_1

universe u

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem mem_dom_iff (R x : TarskiSet.{u}) :
    x ∈ RELAT_1.dom R ↔ ∃ y, TARSKI.pair x y ∈ R :=
  RELAT_1.dom_iff R x

private theorem mem_rng_iff (R y : TarskiSet.{u}) :
    y ∈ RELAT_1.rng R ↔ ∃ x, TARSKI.pair x y ∈ R :=
  RELAT_1.rng_iff R y

private theorem relOf_isRelation {X Y R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.isRelation R :=
  RELAT_1.subset_isRelation (RELAT_1.product_isRelation X Y) hR

private theorem tol_field {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    RELAT_1.field T = X := by
  apply eq_of_sub
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
    · exact RELSET_1.relationOf_defined hT.1 x hd
    · exact RELSET_1.relationOf_valued hT.1 x hr
  · intro x hx
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl (hT.2.1.symm ▸ hx))

/-! ## Registrations for empty relations and `R |_2 Y` -/

theorem empty_relation_properties :
    RELAT_2.isReflexive (∅ : TarskiSet.{u}) ∧
    RELAT_2.isIrreflexive (∅ : TarskiSet.{u}) ∧
    RELAT_2.isSymmetric (∅ : TarskiSet.{u}) ∧
    RELAT_2.isAntisymmetric (∅ : TarskiSet.{u}) ∧
    RELAT_2.isAsymmetric (∅ : TarskiSet.{u}) ∧
    RELAT_2.isConnected (∅ : TarskiSet.{u}) ∧
    RELAT_2.isStronglyConnected (∅ : TarskiSet.{u}) ∧
    RELAT_2.isTransitive (∅ : TarskiSet.{u}) := by
  have hf : RELAT_1.field (∅ : TarskiSet.{u}) = ∅ := by
    apply eq_of_mem; intro x; rw [RELAT_1.field, XBOOLE_0.def3, RELAT_1.th38.1, RELAT_1.th38.2]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · intro x _ _ hx; rw [hf] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim

/-- Redefinition `R |_2 Y` is a `Relation of Y, Y`. -/
theorem restrict2_isRelationOf (R Y : TarskiSet.{u}) :
    RELSET_1.isRelationOf (WELLORD1.restrict2 R Y) Y Y :=
  fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2

/-! ## Total relations and basic properties of Tolerances (`Th1`–`Th11`) -/

/-- `TOLER_1:1` (`Th1`) — `rng Total X = X`. -/
theorem th1 (X : TarskiSet.{u}) : RELAT_1.rng (EQREL_1.nabla X) = X := by
  apply eq_of_mem; intro y
  rw [mem_rng_iff]
  constructor
  · rintro ⟨x, h⟩; exact (ZFMISC_1.th87.mp h).2
  · intro hy; exact ⟨y, ZFMISC_1.th87.mpr ⟨hy, hy⟩⟩

/-- `TOLER_1:2` (`Th2`) — `x ∈ X ∧ y ∈ X → [x, y] ∈ Total X`. -/
theorem th2 {X x y : TarskiSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    TARSKI.pair x y ∈ EQREL_1.nabla X :=
  ZFMISC_1.th87.mpr ⟨hx, hy⟩

/-- `TOLER_1:3` (`Th3`) — `x ∈ field Total X ∧ y ∈ field Total X → [x, y] ∈ Total X`. -/
theorem th3 {X x y : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.field (EQREL_1.nabla X)) (hy : y ∈ RELAT_1.field (EQREL_1.nabla X)) :
    TARSKI.pair x y ∈ EQREL_1.nabla X := by
  rw [EQREL_1.nabla_field] at hx hy
  exact th2 hx hy

/-- `TOLER_1:4` (`Th4`) — `Total X is strongly_connected`. -/
theorem th4 (X : TarskiSet.{u}) : RELAT_2.isStronglyConnected (EQREL_1.nabla X) :=
  fun _ _ hx hy => Or.inl (th3 hx hy)

/-- `TOLER_1:5` (`Th5`) — `Total X is connected`. -/
theorem th5 (X : TarskiSet.{u}) : RELAT_2.isConnected (EQREL_1.nabla X) :=
  fun _ _ hx hy _ => Or.inl (th3 hx hy)

/-- `TOLER_1:6` (`Th6`) — For a Tolerance `T` of `X`, `rng T = X`. -/
theorem th6 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    RELAT_1.rng T = X := by
  apply eq_of_sub (RELSET_1.relationOf_valued hT.1)
  intro x hx
  have hxx : TARSKI.pair x x ∈ T := EQREL_1.th5 hT.1 hT.2.1 hT.2.2.1 hx
  exact (mem_rng_iff T x).mpr ⟨x, hxx⟩

/-- `TOLER_1:7` (`Th7`) — For a total reflexive relation `T` of `X`, `x ∈ X ↔ [x, x] ∈ T`. -/
theorem th7 {X T x : TarskiSet.{u}} (hR : RELSET_1.isRelationOf T X X)
    (ht : PARTFUN1.isTotal T X) (hrefl : RELAT_2.isReflexive T) :
    x ∈ X ↔ TARSKI.pair x x ∈ T :=
  ⟨EQREL_1.th5 hR ht hrefl, fun h => (EQREL_1.lm1 hR h).1⟩

/-- `TOLER_1:8` (`Th8`) — `T is_reflexive_in X`. -/
theorem th8 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    RELAT_2.isReflexiveIn T X :=
  fun _ hx => EQREL_1.th5 hT.1 hT.2.1 hT.2.2.1 hx

/-- `TOLER_1:9` (`Th9`) — `T is_symmetric_in X`. -/
theorem th9 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    RELAT_2.isSymmetricIn T X :=
  fun _ _ _ _ h => EQREL_1.th6 hT.1 hT.2.1 hT.2.2.2 h

/-- `TOLER_1:10` (`Th10`) — `R is symmetric → R |_2 Z is symmetric`. -/
theorem th10 {R Z : TarskiSet.{u}} (hsym : RELAT_2.isSymmetric R) :
    RELAT_2.isSymmetric (WELLORD1.restrict2 R Z) := by
  intro x y _ _ hxy
  have ⟨hR, hP⟩ := (XBOOLE_0.def4 _ _ _).mp hxy
  have ⟨hxZ, hyZ⟩ := ZFMISC_1.th87.mp hP
  have hxF : x ∈ RELAT_1.field R := (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((mem_dom_iff R x).mpr ⟨y, hR⟩))
  have hyF : y ∈ RELAT_1.field R := (XBOOLE_0.def3 _ _ y).mpr (Or.inr ((mem_rng_iff R y).mpr ⟨x, hR⟩))
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hsym x y hxF hyF hR, ZFMISC_1.th87.mpr ⟨hyZ, hxZ⟩⟩

/-- `TOLER_1:11` (`Th11`) — `Y ⊆ X → T |_2 Y is Tolerance of Y`. -/
theorem th11 {X Y T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (hsub : Y ⊆ X) :
    EQREL_1.isTolerance Y (WELLORD1.restrict2 T Y) := by
  have hrel : RELSET_1.isRelationOf (WELLORD1.restrict2 T Y) Y Y := restrict2_isRelationOf T Y
  have htot : PARTFUN1.isTotal (WELLORD1.restrict2 T Y) Y := by
    apply eq_of_sub (RELSET_1.relationOf_defined hrel)
    intro y hy
    exact (mem_dom_iff _ y).mpr ⟨y, (XBOOLE_0.def4 _ _ _).mpr ⟨th8 hT y (hsub y hy), ZFMISC_1.th87.mpr ⟨hy, hy⟩⟩⟩
  have hrefl : RELAT_2.isReflexive (WELLORD1.restrict2 T Y) := by
    intro y hy
    have hyY : y ∈ Y := by
      rcases (XBOOLE_0.def3 _ _ y).mp hy with hd | hr
      · exact RELSET_1.relationOf_defined hrel y hd
      · exact RELSET_1.relationOf_valued hrel y hr
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨th8 hT y (hsub y hyY), ZFMISC_1.th87.mpr ⟨hyY, hyY⟩⟩
  exact ⟨hrel, htot, hrefl, th10 hT.2.2.2⟩

/-! ## `TolSet` and `TolClass` (`Def1`–`Def2`, `Th12`–`Th22`) -/

/-- `TOLER_1:def 1` — `TolSet of T`. -/
def isTolSet (T Y : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ Y → y ∈ Y → TARSKI.pair x y ∈ T

/-- `TOLER_1:12` (`Th12`) — `∅ is TolSet of T`. -/
theorem th12 (T : TarskiSet.{u}) : isTolSet T (∅ : TarskiSet.{u}) :=
  fun x _ hx => ((XBOOLE_0.empty_iff x).mp hx).elim

/-- `TOLER_1:def 2` — `IT is TolClass-like` (with respect to Tolerance `T` of `X`). -/
def isTolClassLike (X T IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∉ IT → x ∈ X → ∃ y, y ∈ IT ∧ TARSKI.pair x y ∉ T

/-- `TOLER_1:mode TolClass` — a `TolClass-like` `TolSet of T`. -/
def isTolClass (X T Y : TarskiSet.{u}) : Prop :=
  isTolSet T Y ∧ isTolClassLike X T Y

/-- `TOLER_1:13` (`Th13`) — If `∅ is TolClass of T`, then `T = ∅`. -/
theorem th13 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (h : isTolClass X T (∅ : TarskiSet.{u})) : T = ∅ := by
  have hX : X = ∅ := eq_of_mem fun x =>
    ⟨fun hx => by
      obtain ⟨y, hy, _⟩ := h.2 x (fun hm => (XBOOLE_0.empty_iff x).mp hm) hx
      exact ((XBOOLE_0.empty_iff y).mp hy).elim,
     fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  apply eq_of_mem; intro z
  constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := relOf_isRelation hT.1 z hz
    have ha := (EQREL_1.lm1 hT.1 hz).1
    rw [hX] at ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

/-- `TOLER_1:14` (`Th14`) — `∅ is Tolerance of ∅`. -/
theorem th14 : EQREL_1.isTolerance (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) :=
  ⟨RELSET_1.th12 ∅ ∅, RELAT_1.th38.1, empty_relation_properties.1, empty_relation_properties.2.2.1⟩

/-- `TOLER_1:15` (`Th15`) — `[x, y] ∈ T → {x, y} is TolSet of T`. -/
theorem th15 {X T x y : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (hxy : TARSKI.pair x y ∈ T) : isTolSet T (TARSKI.upair x y) := by
  have ⟨hx, hy⟩ := EQREL_1.lm1 hT.1 hxy
  intro a b ha hb
  rcases (TARSKI.def2 x y a).mp ha with ha1 | ha2 <;>
  rcases (TARSKI.def2 x y b).mp hb with hb1 | hb2
  · rw [ha1, hb1]; exact th8 hT x hx
  · rw [ha1, hb2]; exact hxy
  · rw [ha2, hb1]; exact th9 hT x y hx hy hxy
  · rw [ha2, hb2]; exact th8 hT y hy

/-- `TOLER_1:16` (`Th16`) — `x ∈ X → {x} is TolSet of T`. -/
theorem th16 {X T x : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (hx : x ∈ X) :
    isTolSet T (TARSKI.singleton x) := by
  intro a b ha hb
  rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb]
  exact th8 hT x hx

/-- `TOLER_1:17` (`Th17`) — `Y is TolSet of T → Y ∩ Z is TolSet of T`. -/
theorem th17 {T Y Z : TarskiSet.{u}} (hY : isTolSet T Y) : isTolSet T (Y ∩ Z) :=
  fun x y hx hy => hY x y ((XBOOLE_0.def4 Y Z x).mp hx).1 ((XBOOLE_0.def4 Y Z y).mp hy).1

/-- `TOLER_1:18` (`Th18`) — `Y is TolSet of T → Y ⊆ X`. -/
theorem th18 {X T Y : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (hY : isTolSet T Y) :
    Y ⊆ X :=
  fun x hx => (EQREL_1.lm1 hT.1 (hY x x hx hx)).1

/-- `TOLER_1:19` (`Th19`) — Every `TolSet` `Y` of `T` is contained in some `TolClass` `Z` of `T`. -/
theorem th19 {X T Y : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (hY : isTolSet T Y) :
    ∃ Z, isTolClass X T Z ∧ Y ⊆ Z := by
  obtain ⟨F, hF⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun S => Y ⊆ S ∧ isTolSet T S)
  have hYF : Y ∈ F := (hF Y).mpr ⟨(ZFMISC_1.def1 X Y).mpr (th18 hT hY), fun _ h => h, hY⟩
  obtain ⟨R, hR_rel, hR⟩ := RELAT_1.sch_RelExistence F F (fun A B => A ⊆ B)
  have hRfld : RELAT_1.field R = F := by
    apply eq_of_sub
    · intro A hA
      rcases (XBOOLE_0.def3 _ _ A).mp hA with hd | hr
      · obtain ⟨B, hAB⟩ := (mem_dom_iff R A).mp hd; exact ((hR A B).mp hAB).1
      · obtain ⟨B, hBA⟩ := (mem_rng_iff R A).mp hr; exact ((hR B A).mp hBA).2.1
    · intro A hA
      exact (XBOOLE_0.def3 _ _ A).mpr (Or.inl ((mem_dom_iff R A).mpr ⟨A, (hR A A).mpr ⟨hA, hA, fun _ h => h⟩⟩))
  have hpart : ORDERS_1.partiallyOrders R F := by
    refine ⟨fun A hA => (hR A A).mpr ⟨hA, hA, fun _ h => h⟩,
      fun A B C hA hB hC hAB hBC => (hR A C).mpr ⟨hA, hC, XBOOLE_1.th1 ((hR A B).mp hAB).2.2 ((hR B C).mp hBC).2.2⟩,
      fun A B _ _ hAB hBA => eq_of_sub ((hR A B).mp hAB).2.2 ((hR B A).mp hBA).2.2⟩
  have hZorn : ORDERS_1.hasUpperZornProperty F R := by
    intro C hCF hlin
    by_cases hC0 : C = ∅
    · refine ⟨Y, hYF, fun A hA => ?_⟩
      rw [hC0] at hA; exact ((XBOOLE_0.empty_iff A).mp hA).elim
    · have hUsubX : TARSKI.union C ⊆ X := by
        intro x hx
        obtain ⟨A, hxA, hAC⟩ := (TARSKI.def4 C x).mp hx
        exact (ZFMISC_1.def1 X A).mp ((hF A).mp (hCF A hAC)).1 x hxA
      have hYsubU : Y ⊆ TARSKI.union C := by
        have hCne : ∃ A, A ∈ C := Classical.byContradiction fun hall =>
          hC0 (eq_of_mem fun A => ⟨fun h => (hall ⟨A, h⟩).elim, fun h => ((XBOOLE_0.empty_iff A).mp h).elim⟩)
        obtain ⟨A, hAC⟩ := hCne
        intro y hy
        exact (TARSKI.def4 C y).mpr ⟨A, ((hF A).mp (hCF A hAC)).2.1 y hy, hAC⟩
      have hUtol : isTolSet T (TARSKI.union C) := by
        intro a b ha hb
        obtain ⟨A, haA, hAC⟩ := (TARSKI.def4 C a).mp ha
        obtain ⟨B, hbB, hBC⟩ := (TARSKI.def4 C b).mp hb
        have hAtol := ((hF A).mp (hCF A hAC)).2.2
        have hBtol := ((hF B).mp (hCF B hBC)).2.2
        have hACfld : A ∈ RELAT_1.field (WELLORD1.restrict2 R C) :=
          (XBOOLE_0.def3 _ _ A).mpr (Or.inl ((mem_dom_iff _ A).mpr ⟨A, (XBOOLE_0.def4 _ _ _).mpr
            ⟨(hR A A).mpr ⟨hCF A hAC, hCF A hAC, fun _ h => h⟩, ZFMISC_1.th87.mpr ⟨hAC, hAC⟩⟩⟩))
        have hBCfld : B ∈ RELAT_1.field (WELLORD1.restrict2 R C) :=
          (XBOOLE_0.def3 _ _ B).mpr (Or.inl ((mem_dom_iff _ B).mpr ⟨B, (XBOOLE_0.def4 _ _ _).mpr
            ⟨(hR B B).mpr ⟨hCF B hBC, hCF B hBC, fun _ h => h⟩, ZFMISC_1.th87.mpr ⟨hBC, hBC⟩⟩⟩))
        by_cases hABeq : A = B
        · subst hABeq; exact hAtol a b haA hbB
        · rcases hlin.2.2.2 A B hACfld hBCfld hABeq with hAB | hBA
          · have hsub := ((hR A B).mp ((XBOOLE_0.def4 _ _ _).mp hAB).1).2.2
            exact hBtol a b (hsub a haA) hbB
          · have hsub := ((hR B A).mp ((XBOOLE_0.def4 _ _ _).mp hBA).1).2.2
            exact hAtol a b haA (hsub b hbB)
      have hUF : TARSKI.union C ∈ F := (hF _).mpr ⟨(ZFMISC_1.def1 X _).mpr hUsubX, hYsubU, hUtol⟩
      refine ⟨TARSKI.union C, hUF, fun A hAC => (hR A _).mpr ⟨hCF A hAC, hUF, fun x hxA => (TARSKI.def4 C x).mpr ⟨A, hxA, hAC⟩⟩⟩
  obtain ⟨Z, hZmax⟩ := ORDERS_1.th63 hpart hRfld hZorn
  have hZF : Z ∈ F := hRfld ▸ hZmax.1
  have ⟨hZX, hYZ, hZtol⟩ := (hF Z).mp hZF
  refine ⟨Z, ⟨hZtol, fun x hxZ hxX => ?_⟩, hYZ⟩
  exact Classical.byContradiction fun hnone => by
    have hall : ∀ y, y ∈ Z → TARSKI.pair x y ∈ T := fun y hy =>
      Classical.byContradiction fun hnot => hnone ⟨y, hy, hnot⟩
    let Z' := Z ∪ TARSKI.singleton x
    have hZ'tol : isTolSet T Z' := by
      intro a b ha hb
      rcases (XBOOLE_0.def3 Z _ a).mp ha with haZ | haS <;>
      rcases (XBOOLE_0.def3 Z _ b).mp hb with hbZ | hbS
      · exact hZtol a b haZ hbZ
      · rw [(TARSKI.def1 x b).mp hbS]
        exact th9 hT x a hxX ((ZFMISC_1.def1 X Z).mp hZX a haZ) (hall a haZ)
      · rw [(TARSKI.def1 x a).mp haS]
        exact hall b hbZ
      · rw [(TARSKI.def1 x a).mp haS, (TARSKI.def1 x b).mp hbS]
        exact th8 hT x hxX
    have hZ'X : Z' ⊆ X := by
      intro a ha
      rcases (XBOOLE_0.def3 Z _ a).mp ha with haZ | haS
      · exact (ZFMISC_1.def1 X Z).mp hZX a haZ
      · rw [(TARSKI.def1 x a).mp haS]; exact hxX
    have hZ'F : Z' ∈ F := (hF Z').mpr ⟨(ZFMISC_1.def1 X Z').mpr hZ'X,
      XBOOLE_1.th1 hYZ XBOOLE_1.th7, hZ'tol⟩
    have hZZ' : TARSKI.pair Z Z' ∈ R := (hR Z Z').mpr ⟨hZF, hZ'F, XBOOLE_1.th7⟩
    have hne : Z ≠ Z' := fun heq => by
      have hxZ' : x ∈ Z' := (XBOOLE_0.def3 Z _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl))
      rw [← heq] at hxZ'; exact hxZ hxZ'
    exact hZmax.2 ⟨Z', hRfld.symm ▸ hZ'F, hne.symm, hZZ'⟩

/-- `TOLER_1:20` (`Th20`) — `[x, y] ∈ T → ∃ Z, isTolClass X T Z ∧ x ∈ Z ∧ y ∈ Z`. -/
theorem th20 {X T x y : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (hxy : TARSKI.pair x y ∈ T) : ∃ Z, isTolClass X T Z ∧ x ∈ Z ∧ y ∈ Z := by
  obtain ⟨Z, hZ, hsub⟩ := th19 hT (th15 hT hxy)
  exact ⟨Z, hZ, hsub x ((TARSKI.def2 x y x).mpr (Or.inl rfl)), hsub y ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- `TOLER_1:21` (`Th21`) — `x ∈ X → ∃ Z, isTolClass X T Z ∧ x ∈ Z`. -/
theorem th21 {X T x : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (hx : x ∈ X) :
    ∃ Z, isTolClass X T Z ∧ x ∈ Z := by
  obtain ⟨Z, hZ, hsub⟩ := th19 hT (th16 hT hx)
  exact ⟨Z, hZ, hsub x ((TARSKI.def1 x x).mpr rfl)⟩

/-- `TOLER_1:22` (`Th22`) — `T ⊆ Total X`. -/
theorem th22 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    T ⊆ EQREL_1.nabla X := hT.1

/-- `TOLER_1:23` (`Th23`) — `id X ⊆ T`. -/
theorem th23 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    RELAT_1.id X ⊆ T := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := (RELAT_1.id_isRelation (X := X)) z hz
  have ⟨hx, heq⟩ := (RELAT_1.def10 X x y).mp hz
  rw [← heq]; exact th8 hT x hx

/-! ## Scheme `ToleranceEx` and Tolerance construction (`Th24`–`Th26`) -/

/-- `TOLER_1:sch ToleranceEx` — Existence of a Tolerance on `A` from a reflexive, symmetric predicate `P`. -/
theorem sch_ToleranceEx (A : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hrefl : ∀ x, x ∈ A → P x x)
    (hsym : ∀ x y, x ∈ A → y ∈ A → P x y → P y x) :
    ∃ T, EQREL_1.isTolerance A T ∧ ∀ x y, x ∈ A → y ∈ A → (TARSKI.pair x y ∈ T ↔ P x y) := by
  obtain ⟨T, hT_rel, hT⟩ := RELAT_1.sch_RelExistence A A P
  have hrel : RELSET_1.isRelationOf T A A := fun z hz => by
    obtain ⟨x, y, rfl⟩ := hT_rel z hz
    have ⟨hx, hy, _⟩ := (hT x y).mp hz
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have htot : PARTFUN1.isTotal T A := by
    apply eq_of_sub (RELSET_1.relationOf_defined hrel)
    intro x hx
    exact (mem_dom_iff T x).mpr ⟨x, (hT x x).mpr ⟨hx, hx, hrefl x hx⟩⟩
  have hTr : RELAT_2.isReflexive T := by
    intro x hx
    have hxA : x ∈ A := by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
      · exact RELSET_1.relationOf_defined hrel x hd
      · exact RELSET_1.relationOf_valued hrel x hr
    exact (hT x x).mpr ⟨hxA, hxA, hrefl x hxA⟩
  have hTs : RELAT_2.isSymmetric T := by
    intro x y _ _ hxy
    have ⟨hx, hy, hP⟩ := (hT x y).mp hxy
    exact (hT y x).mpr ⟨hy, hx, hsym x y hx hy hP⟩
  exact ⟨T, ⟨hrel, htot, hTr, hTs⟩, fun x y hx hy => ⟨fun h => ((hT x y).mp h).2.2, fun hP => (hT x y).mpr ⟨hx, hy, hP⟩⟩⟩

/-- `TOLER_1:24` (`Th24`) — For any family `Y`, there exists a Tolerance `T` on `union Y`
    making every `Z ∈ Y` a `TolSet of T`. -/
theorem th24 (Y : TarskiSet.{u}) :
    ∃ T, EQREL_1.isTolerance (TARSKI.union Y) T ∧ ∀ Z, Z ∈ Y → isTolSet T Z := by
  obtain ⟨T, hT, hP⟩ := sch_ToleranceEx (TARSKI.union Y) (fun x y => ∃ Z, Z ∈ Y ∧ x ∈ Z ∧ y ∈ Z)
    (fun x hx => by obtain ⟨Z, hxZ, hZY⟩ := (TARSKI.def4 Y x).mp hx; exact ⟨Z, hZY, hxZ, hxZ⟩)
    (fun _ _ _ _ ⟨Z, hZY, hxZ, hyZ⟩ => ⟨Z, hZY, hyZ, hxZ⟩)
  refine ⟨T, hT, fun Z hZY x y hx hy => ?_⟩
  exact (hP x y ((TARSKI.def4 Y x).mpr ⟨Z, hx, hZY⟩) ((TARSKI.def4 Y y).mpr ⟨Z, hy, hZY⟩)).mpr ⟨Z, hZY, hx, hy⟩

/-- `TOLER_1:25` (`Th25`) — Uniqueness of the Tolerance on `union Y` generated by `Y`. -/
theorem th25 {Y T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance (TARSKI.union Y) T) (hR : EQREL_1.isTolerance (TARSKI.union Y) R)
    (hTdef : ∀ x y, TARSKI.pair x y ∈ T ↔ ∃ Z, Z ∈ Y ∧ x ∈ Z ∧ y ∈ Z)
    (hRdef : ∀ x y, TARSKI.pair x y ∈ R ↔ ∃ Z, Z ∈ Y ∧ x ∈ Z ∧ y ∈ Z) :
    T = R := by
  apply eq_of_mem; intro z
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hT.1 z hz
    exact (hRdef x y).mpr ((hTdef x y).mp hz)
  · intro hz
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hR.1 z hz
    exact (hTdef x y).mpr ((hRdef x y).mp hz)

/-- `TOLER_1:26` (`Th26`) — Two Tolerances on `X` with the same `TolClass`es are equal. -/
theorem th26 {X T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance X T) (hR : EQREL_1.isTolerance X R)
    (h : ∀ Z, isTolClass X T Z ↔ isTolClass X R Z) : T = R := by
  apply eq_of_mem; intro z
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hT.1 z hz
    obtain ⟨Z, hZT, hxZ, hyZ⟩ := th20 hT hz
    exact ((h Z).mp hZT).1 x y hxZ hyZ
  · intro hz
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hR.1 z hz
    obtain ⟨Z, hZR, hxZ, hyZ⟩ := th20 hR hz
    exact ((h Z).mpr hZR).1 x y hxZ hyZ

/-! ## `neighbourhood`, `TolSets`, and `TolClasses` (`Def3`–`Def4`, `Th27`–`Th40`) -/

/-- Synonym `neighbourhood(x, T) = Class(T, x)`. -/
noncomputable def neighbourhood (x T : TarskiSet.{u}) : TarskiSet.{u} :=
  EQREL_1.Class T x

/-- `TOLER_1:27` (`Th27`) — `y ∈ neighbourhood(x, T) ↔ [x, y] ∈ T`. -/
theorem th27 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (x y : TarskiSet.{u}) :
    y ∈ neighbourhood x T ↔ TARSKI.pair x y ∈ T :=
  EQREL_1.th18 (relOf_isRelation hT.1) x y

/-- `TOLER_1:28` (`Th28`) — `neighbourhood(x, T) = union { Z | x ∈ Z ∧ Z is TolClass of T }`. -/
theorem th28 {X T Y x : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (hY : ∀ Z, Z ∈ Y ↔ x ∈ Z ∧ isTolClass X T Z) :
    neighbourhood x T = TARSKI.union Y := by
  apply eq_of_mem; intro y
  rw [th27 hT, TARSKI.def4]
  constructor
  · intro hxy
    obtain ⟨Z, hZ, hxZ, hyZ⟩ := th20 hT hxy
    exact ⟨Z, hyZ, (hY Z).mpr ⟨hxZ, hZ⟩⟩
  · rintro ⟨Z, hyZ, hZY⟩
    have ⟨hxZ, hZ⟩ := (hY Z).mp hZY
    exact hZ.1 x y hxZ hyZ

/-- `TOLER_1:29` (`Th29`) — `neighbourhood(x, T) = union { Z | x ∈ Z ∧ Z is TolSet of T }`. -/
theorem th29 {X T Y x : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (hY : ∀ Z, Z ∈ Y ↔ x ∈ Z ∧ isTolSet T Z) :
    neighbourhood x T = TARSKI.union Y := by
  apply eq_of_mem; intro y
  rw [th27 hT, TARSKI.def4]
  constructor
  · intro hxy
    exact ⟨TARSKI.upair x y, (TARSKI.def2 x y y).mpr (Or.inr rfl),
      (hY _).mpr ⟨(TARSKI.def2 x y x).mpr (Or.inl rfl), th15 hT hxy⟩⟩
  · rintro ⟨Z, hyZ, hZY⟩
    have ⟨hxZ, hZ⟩ := (hY Z).mp hZY
    exact hZ x y hxZ hyZ

/-- `TOLER_1:def 3` — `TolSets T = { Y ⊆ X | Y is TolSet of T }`. -/
noncomputable def TolSets (X T : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => isTolSet T Y))

theorem def3 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (Y : TarskiSet.{u}) :
    Y ∈ TolSets X T ↔ isTolSet T Y := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => isTolSet T Y)) Y
  rw [TolSets, hspec, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨th18 hT h, h⟩⟩

/-- `TOLER_1:def 4` — `TolClasses T = { Y ⊆ X | Y is TolClass of T }`. -/
noncomputable def TolClasses (X T : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => isTolClass X T Y))

theorem def4 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) (Y : TarskiSet.{u}) :
    Y ∈ TolClasses X T ↔ isTolClass X T Y := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => isTolClass X T Y)) Y
  rw [TolClasses, hspec, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨th18 hT h.1, h⟩⟩

/-- `TOLER_1:30` (`Th30`) — `TolClasses R ⊆ TolClasses T → R ⊆ T`. -/
theorem th30 {X T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance X T) (hR : EQREL_1.isTolerance X R)
    (hsub : TolClasses X R ⊆ TolClasses X T) : R ⊆ T := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := relOf_isRelation hR.1 z hz
  obtain ⟨Z, hZR, hxZ, hyZ⟩ := th20 hR hz
  have hZT : isTolClass X T Z := (def4 hT Z).mp (hsub Z ((def4 hR Z).mpr hZR))
  exact hZT.1 x y hxZ hyZ

/-- `TOLER_1:31` (`Th31`) — `TolClasses T = TolClasses R → T = R`. -/
theorem th31 {X T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance X T) (hR : EQREL_1.isTolerance X R)
    (heq : TolClasses X T = TolClasses X R) : T = R :=
  eq_of_sub (th30 hR hT (heq ▸ fun _ h => h)) (th30 hT hR (heq ▸ fun _ h => h))

/-- `TOLER_1:32` (`Th32`) — `union (TolClasses T) = X`. -/
theorem th32 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    TARSKI.union (TolClasses X T) = X := by
  apply eq_of_mem; intro x
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Z, hxZ, hZ⟩
    exact th18 hT ((def4 hT Z).mp hZ).1 x hxZ
  · intro hx
    obtain ⟨Z, hZ, hxZ⟩ := th21 hT hx
    exact ⟨Z, hxZ, (def4 hT Z).mpr hZ⟩

/-- `TOLER_1:33` (`Th33`) — `union (TolSets T) = X`. -/
theorem th33 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    TARSKI.union (TolSets X T) = X := by
  apply eq_of_mem; intro x
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Z, hxZ, hZ⟩
    exact th18 hT ((def3 hT Z).mp hZ) x hxZ
  · intro hx
    exact ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl, (def3 hT _).mpr (th16 hT hx)⟩

/-- `TOLER_1:34` (`Th34`) — If every `neighbourhood(x, T)` is a `TolSet of T`, then `T` is transitive. -/
theorem th34 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (h : ∀ x, x ∈ X → isTolSet T (neighbourhood x T)) : RELAT_2.isTransitive T := by
  intro x y z _ _ _ hxy hyz
  have ⟨hx, hy⟩ := EQREL_1.lm1 hT.1 hxy
  have hxn : x ∈ neighbourhood y T := (th27 hT y x).mpr (th9 hT x y hx hy hxy)
  have hzn : z ∈ neighbourhood y T := (th27 hT y z).mpr hyz
  exact h y hy x z hxn hzn

/-- `TOLER_1:35` (`Th35`) — If `T` is transitive, then every `neighbourhood(x, T)` is a `TolClass of T`. -/
theorem th35 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (htrans : RELAT_2.isTransitive T) :
    ∀ x, x ∈ X → isTolClass X T (neighbourhood x T) := by
  intro x hx
  have hfld := tol_field hT
  refine ⟨fun a b ha hb => ?_, fun y hyN _ => ?_⟩
  · have hxa := (th27 hT x a).mp ha
    have hxb := (th27 hT x b).mp hb
    have hax := th9 hT x a hx (EQREL_1.lm1 hT.1 hxa).2 hxa
    exact htrans a x b (hfld.symm ▸ (EQREL_1.lm1 hT.1 hxa).2) (hfld.symm ▸ hx) (hfld.symm ▸ (EQREL_1.lm1 hT.1 hxb).2) hax hxb
  · refine ⟨x, (th27 hT x x).mpr (th8 hT x hx), fun hyx => hyN ((th27 hT x y).mpr ?_)⟩
    exact th9 hT y x (EQREL_1.lm1 hT.1 hyx).1 hx hyx

/-- `TOLER_1:36` (`Th36`) — For `Y` a `TolClass of T` with `x ∈ Y`, `Y ⊆ neighbourhood(x, T)`. -/
theorem th36 {X T x Y : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T)
    (hY : isTolClass X T Y) (hx : x ∈ Y) : Y ⊆ neighbourhood x T :=
  fun y hy => (th27 hT x y).mpr (hY.1 x y hx hy)

/-- `TOLER_1:37` (`Th37`) — `TolSets R ⊆ TolSets T ↔ R ⊆ T`. -/
theorem th37 {X T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance X T) (hR : EQREL_1.isTolerance X R) :
    TolSets X R ⊆ TolSets X T ↔ R ⊆ T := by
  constructor
  · intro hsub z hz
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hR.1 z hz
    have hTpair : isTolSet T (TARSKI.upair x y) :=
      (def3 hT _).mp (hsub _ ((def3 hR _).mpr (th15 hR hz)))
    exact hTpair x y ((TARSKI.def2 x y x).mpr (Or.inl rfl)) ((TARSKI.def2 x y y).mpr (Or.inr rfl))
  · intro hsub Y hYR
    have hY := (def3 hR Y).mp hYR
    exact (def3 hT Y).mpr fun x y hx hy => hsub _ (hY x y hx hy)

/-- `TOLER_1:38` (`Th38`) — `TolClasses T ⊆ TolSets T`. -/
theorem th38 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    TolClasses X T ⊆ TolSets X T :=
  fun Y hY => (def3 hT Y).mpr ((def4 hT Y).mp hY).1

/-- `TOLER_1:39` (`Th39`) — If `neighbourhood(x, R) ⊆ neighbourhood(x, T)` for all `x ∈ X`, then `R ⊆ T`. -/
theorem th39 {X T R : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance X T) (hR : EQREL_1.isTolerance X R)
    (h : ∀ x, x ∈ X → neighbourhood x R ⊆ neighbourhood x T) : R ⊆ T := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := relOf_isRelation hR.1 z hz
  have hx := (EQREL_1.lm1 hR.1 hz).1
  exact (th27 hT x y).mp (h x hx y ((th27 hR x y).mpr hz))

/-- `TOLER_1:40` (`Th40`) — `T ⊆ T * T`. -/
theorem th40 {X T : TarskiSet.{u}} (hT : EQREL_1.isTolerance X T) :
    T ⊆ RELAT_1.comp T T := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := relOf_isRelation hT.1 z hz
  have hy := (EQREL_1.lm1 hT.1 hz).2
  exact (RELAT_1.def8 T T x y).mpr ⟨y, hz, th8 hT y hy⟩

end TOLER_1
