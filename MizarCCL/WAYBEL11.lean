module

public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_3
public import MizarCCL.YELLOW_6
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.FINSET_1

@[expose] public section

/-!
# WAYBEL11 — The Scott Topology

Translates Mizar article `WAYBEL11` (Grzegorz Bancerek, Compendium of Continuous Lattices Ch. II §1)
into standalone Lean 4 over `TarskiSet`.

Covers:
- Definitions 1–4, 6–8, 10–12: `isInaccessible`, `isClosedUnderDirectedSups`, `hasPropertyS`,
  `isScott`, `limInf`, `isSLimitOf`, `ScottConvergence`, `netStrOf`, `netStrSingleton`, `sigma`.
- Theorems `th1`–`th48` (all 48 theorems, 0 canceled), including Remark 1.4, Lemma 1.2,
  Examples 1.5, Proposition 1.6 corollary, Lemma 1.7, Theorem 1.8, Remark 1.9, and Proposition 1.10.
-/

namespace WAYBEL11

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

private theorem mem_bool_iff {X A : TarskiSet.{u}} : A ∈ ZFMISC_1.bool X ↔ A ⊆ X :=
  ZFMISC_1.def1 X A

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem fun_apply_mem {f A B x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B :=
  FUNCT_2.th5 hf hB hx

private theorem downarrowPt_sub (T : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    WAYBEL_0.downarrowPt T x ⊆ T.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

private theorem subset_theUniverseOf {X D : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf X)) (hDX : D ⊆ X) :
    D ∈ YELLOW_6.theUniverseOf X := by
  have hU := YELLOW_6.theUniverseOf_isUniverse hEx
  have hTC_mem : CLASSES1.theTransitiveClosureOf X ∈ YELLOW_6.theUniverseOf X := CLASSES1.th2 hEx
  have hD_sub_TC : D ⊆ CLASSES1.theTransitiveClosureOf X :=
    fun z hz => CLASSES1.th52 X z (hDX z hz)
  have hD_bool : D ∈ ZFMISC_1.bool (CLASSES1.theTransitiveClosureOf X) := mem_bool_iff.mpr hD_sub_TC
  exact hU.1.1 _ (hU.1.2.2.1 _ hTC_mem) D hD_bool

/-! ## Section 1: Coarser/Finer Sets and Directed Subsets (Th1–Th6) -/

/-- WAYBEL11:1: If Y is coarser than X in a complete lattice L, then inf X ≤ inf Y. -/
theorem th1 {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ L.carrier) (_hY : Y ⊆ L.carrier)
    (hco : YELLOW_4.isCoarserThan L Y X) :
    YELLOW_0.inf X L ≤[L] YELLOW_0.inf Y L := by
  have hInfX := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 X).2
  have hInfY := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 Y).2
  apply hInfY.2.2.1 _ hInfX.1
  intro y hyL hyY
  obtain ⟨x, hxL, hxX, hxy⟩ := hco y hyL hyY
  exact hP.2.1 _ _ _ hInfX.1 hxL hyL (hInfX.2.1 x hxL hxX) hxy

/-- WAYBEL11:2: If X is finer than Y in a complete lattice L, then sup X ≤ sup Y. -/
theorem th2 {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ L.carrier) (_hY : Y ⊆ L.carrier)
    (hfi : YELLOW_4.isFinerThan L X Y) :
    YELLOW_0.sup X L ≤[L] YELLOW_0.sup Y L := by
  have hSupX := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 X).1
  have hSupY := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 Y).1
  apply hSupX.2.2.1 _ hSupY.1
  intro x hxL hxX
  obtain ⟨y, hyL, hyY, hxy⟩ := hfi x hxL hxX
  exact hP.2.1 _ _ _ hxL hyL hSupY.1 hxy (hSupY.2.1 y hyL hyY)

/-- WAYBEL11:3: If A is upper and B is directed in T, then A ∩ B is directed. -/
theorem th3 {T : ORDERS_2.RelStr.{u}} {A B : TarskiSet.{u}}
    (hAup : WAYBEL_0.isUpper T A) (hBdir : WAYBEL_0.isDirected T B) :
    WAYBEL_0.isDirected T (A ∩ B) := by
  intro x y hxT hyT hxAB hyAB
  have ⟨hxA, hxB⟩ := mem_binter_iff.mp hxAB
  have ⟨_, hyB⟩ := mem_binter_iff.mp hyAB
  obtain ⟨z, hzT, hzB, hxz, hyz⟩ := hBdir x y hxT hyT hxB hyB
  exact ⟨z, hzT, mem_binter_iff.mpr ⟨hAup x z hxT hzT hxA hxz, hzB⟩, hxz, hyz⟩

/-- WAYBEL11:4: In a poset, every nonempty finite directed subset contains its supremum. -/
theorem th4 {T : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset T)
    {D : TarskiSet.{u}} (hDsub : D ⊆ T.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected T D) (hDfin : FINSET_1.isFinite D) :
    YELLOW_0.sup D T ∈ D := by
  have hexMax : ∃ m, m ∈ D ∧ ∀ x, x ∈ D → x ≤[T] m := by
    have hInd := FINSET_1.sch_Finite (A := D)
      (fun B => B ≠ (∅ : TarskiSet.{u}) → ∃ m, m ∈ D ∧ ∀ x, x ∈ B → x ≤[T] m) hDfin
      (fun hne => absurd rfl hne)
      (fun x B' hxD hB'sub ih _ =>
        Classical.byCases
          (fun hB0 : B' = (∅ : TarskiSet.{u}) => ⟨x, hxD, fun y hy => by
            rcases mem_bunion_iff.mp hy with hyB | hyS
            · exact absurd (hB0 ▸ hyB) (not_mem_empty y)
            · rw [mem_singleton_iff.mp hyS]; exact hP.1 x (hDsub x hxD)⟩)
          (fun hBne : B' ≠ (∅ : TarskiSet.{u}) => by
            obtain ⟨m, hmD, hmUB⟩ := ih hBne
            obtain ⟨z, hzT, hzD, hxz, hmz⟩ := hDdir x m (hDsub x hxD) (hDsub m hmD) hxD hmD
            refine ⟨z, hzD, fun y hy => ?_⟩
            rcases mem_bunion_iff.mp hy with hyB | hyS
            · exact hP.2.1 y m z (hDsub y (hB'sub y hyB)) (hDsub m hmD) hzT (hmUB y hyB) hmz
            · rw [mem_singleton_iff.mp hyS]; exact hxz))
    exact hInd hDne
  obtain ⟨m, hmD, hmUB⟩ := hexMax
  have hm_sup : m = YELLOW_0.sup D T :=
    ((YELLOW_0.th30 hP.2.2 (hDsub m hmD) D).mpr
      ⟨fun x _ hxD => hmUB x hxD, fun _ _ hb => hb m (hDsub m hmD) hmD⟩).1
  exact hm_sup ▸ hmD

/-- WAYBEL11:5: If A is upper and x ∉ A, then A misses downarrow x. -/
theorem th5 {T : ORDERS_2.RelStr.{u}} {x A : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hAsub : A ⊆ T.carrier) (hAup : WAYBEL_0.isUpper T A) (hxA : x ∉ A) :
    XBOOLE_0.misses A (WAYBEL_0.downarrowPt T x) := by
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy
    have ⟨hyA, hyD⟩ := mem_binter_iff.mp hy
    have hyx := (WAYBEL_0.th17 hx (hAsub y hyA)).mp hyD
    exact absurd (hAup y x (hAsub y hyA) hx hyA hyx) hxA
  · intro hy; exact absurd hy (not_mem_empty y)

/-- WAYBEL11:6: If A is lower and x ∈ A, then downarrow x ⊆ A. -/
theorem th6 {T : ORDERS_2.RelStr.{u}} {x A : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hAlow : WAYBEL_0.isLower T A) (hxA : x ∈ A) :
    WAYBEL_0.downarrowPt T x ⊆ A := by
  intro y hy
  have hyT : y ∈ T.carrier := downarrowPt_sub T x y hy
  exact hAlow x y hx hyT hxA ((WAYBEL_0.th17 hx hyT).mp hy)

/-! ## Section 2: Scott-Open and Scott-Closed Sets (Def1–Def4, Th7–Th16) -/

/-- WAYBEL11:def 1: S is inaccessible by directed joins. -/
def isInaccessible (T : ORDERS_2.RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected T D →
    YELLOW_0.sup D T ∈ S → XBOOLE_0.meets D S

/-- WAYBEL11:def 2: S is closed under directed sups. -/
def isClosedUnderDirectedSups (T : ORDERS_2.RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected T D →
    D ⊆ S → YELLOW_0.sup D T ∈ S

/-- WAYBEL11:def 3: S has property(S). -/
def hasPropertyS (T : ORDERS_2.RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected T D →
    YELLOW_0.sup D T ∈ S → ∃ y, y ∈ D ∧ ∀ x, x ∈ D → y ≤[T] x → x ∈ S

/-- WAYBEL11:def 4: A TopRelStr T is Scott iff its open sets are precisely the inaccessible upper subsets. -/
def isScott (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ S, S ⊆ T.carrier → (PRE_TOPC.isOpen T.toTopStruct S ↔ isInaccessible T.toRelStr S ∧ WAYBEL_0.isUpper T.toRelStr S)

/-- WAYBEL11:7 (Remark 1.4(i)): In an up-complete Scott poset, S is closed iff S is lower and closed under directed sups. -/
theorem th7 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {S : TarskiSet.{u}} (_hS : S ⊆ T.carrier) :
    PRE_TOPC.isClosed T.toTopStruct S ↔
      WAYBEL_0.isLower T.toRelStr S ∧ isClosedUnderDirectedSups T.toRelStr S := by
  have hcomp : T.carrier \ S ⊆ T.carrier := XBOOLE_1.th36
  have hO := hSc (T.carrier \ S) hcomp
  constructor
  · intro hCl
    have ⟨hInacc, hUp⟩ := hO.mp hCl
    refine ⟨fun x y hx hy hxS hyx => Classical.byContradiction fun hyS =>
        (mem_sdiff_iff.mp (hUp y x hy hx (mem_sdiff_iff.mpr ⟨hy, hyS⟩) hyx)).2 hxS,
      fun D hDsub hDne hDdir hDS => Classical.byContradiction fun hsupS => by
        have hEx := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup D hDsub hDne hDdir
        have hsupT : YELLOW_0.sup D T.toRelStr ∈ T.carrier := (YELLOW_0.def9 hEx).1
        obtain ⟨d, hdD, hdDiff⟩ := (XBOOLE_0.th3 D (T.carrier \ S)).mp
          (hInacc D hDsub hDne hDdir (mem_sdiff_iff.mpr ⟨hsupT, hsupS⟩))
        exact (mem_sdiff_iff.mp hdDiff).2 (hDS d hdD)⟩
  · rintro ⟨hLow, hClDir⟩
    apply hO.mpr
    refine ⟨fun D hDsub hDne hDdir hsupDiff => Classical.byContradiction fun hmiss => ?_,
      fun x y hx hy hxDiff hxy => mem_sdiff_iff.mpr ⟨hy, fun hyS =>
        (mem_sdiff_iff.mp hxDiff).2 (hLow y x hy hx hyS hxy)⟩⟩
    have hDS : D ⊆ S := fun d hd => Classical.byContradiction fun hdS =>
      hmiss ((XBOOLE_0.th3 D (T.carrier \ S)).mpr ⟨d, hd, mem_sdiff_iff.mpr ⟨hDsub d hd, hdS⟩⟩)
    exact (mem_sdiff_iff.mp hsupDiff).2 (hClDir D hDsub hDne hDdir hDS)

/-- WAYBEL11:8: For any element x of an up-complete poset T, downarrow x is directed and closed under directed sups. -/
theorem th8 {T : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset T) (hup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    WAYBEL_0.isDirected T (WAYBEL_0.downarrowPt T x) ∧
      isClosedUnderDirectedSups T (WAYBEL_0.downarrowPt T x) := by
  refine ⟨fun a b ha hb haD hbD => ⟨x, hx, (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx),
      (WAYBEL_0.th17 hx ha).mp haD, (WAYBEL_0.th17 hx hb).mp hbD⟩,
    fun D hDsub hDne hDdir hDsubDx => ?_⟩
  have hEx := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup D hDsub hDne hDdir
  have hSup := YELLOW_0.def9 hEx
  have hle : YELLOW_0.sup D T ≤[T] x :=
    hSup.2.2.1 x hx (fun d hdT hdD => (WAYBEL_0.th17 hx hdT).mp (hDsubDx d hdD))
  exact (WAYBEL_0.th17 hx hSup.1).mpr hle

/-- WAYBEL11:11: In an up-complete Scott poset, downarrow x is closed. -/
theorem th11 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr x) := by
  apply (th7 hP hup hSc (downarrowPt_sub T.toRelStr x)).mpr
  refine ⟨fun a b ha hb haD hba => (WAYBEL_0.th17 hx hb).mpr
      (hP.2.1 b a x hb ha hx hba ((WAYBEL_0.th17 hx ha).mp haD)),
    (th8 hP hup hx).2⟩

/-- WAYBEL11:9 (Remark 1.4(ii)): In an up-complete Scott TopLattice, Cl {x} = downarrow x. -/
theorem th9 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x) = WAYBEL_0.downarrowPt T.toRelStr x := by
  have hSx : TARSKI.singleton x ⊆ T.carrier := fun y hy => mem_singleton_iff.mp hy ▸ hx
  apply TARSKI.extensionality; intro y
  constructor
  · intro hyCl
    have hyT : y ∈ T.carrier := PRE_TOPC.Cl_isSubset T.toTopStruct _ y hyCl
    exact (PRE_TOPC.th15 hSx hyT).mp hyCl (WAYBEL_0.downarrowPt T.toRelStr x)
      (downarrowPt_sub T.toRelStr x) (th11 hP hup hSc hx)
      (fun z hz => (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx) |> fun h => (mem_singleton_iff.mp hz).symm ▸ h)
  · intro hyD
    have hyT : y ∈ T.carrier := downarrowPt_sub T.toRelStr x y hyD
    apply (PRE_TOPC.th15 hSx hyT).mpr
    intro C hCsub hCcl hSxC
    have hLow := ((th7 hP hup hSc hCsub).mp hCcl).1
    exact th6 hx hLow (hSxC x (mem_singleton_iff.mpr rfl)) y hyD

/-- WAYBEL11:10 (Remark 1.4(iii)): Every up-complete Scott TopLattice is T_0. -/
theorem th10 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) :
    ∀ x y, x ∈ T.carrier → y ∈ T.carrier → x ≠ y →
      ∃ O, O ⊆ T.carrier ∧ PRE_TOPC.isOpen T.toTopStruct O ∧
        ((x ∈ O ∧ y ∉ O) ∨ (y ∈ O ∧ x ∉ O)) := by
  intro x y hx hy hne
  exact Classical.byCases
    (fun hxy : x ≤[T.toRelStr] y => by
      have hnotyx : ¬ y ≤[T.toRelStr] x := fun hyx => hne (hP.2.2 x y hx hy hxy hyx)
      refine ⟨T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x, XBOOLE_1.th36, th11 hP hup hSc hx, Or.inr ⟨?_, ?_⟩⟩
      · exact mem_sdiff_iff.mpr ⟨hy, fun h => hnotyx ((WAYBEL_0.th17 hx hy).mp h)⟩
      · exact fun h => (mem_sdiff_iff.mp h).2 ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
    (fun hnotxy : ¬ x ≤[T.toRelStr] y => by
      refine ⟨T.carrier \ WAYBEL_0.downarrowPt T.toRelStr y, XBOOLE_1.th36, th11 hP hup hSc hy, Or.inl ⟨?_, ?_⟩⟩
      · exact mem_sdiff_iff.mpr ⟨hx, fun h => hnotxy ((WAYBEL_0.th17 hy hx).mp h)⟩
      · exact fun h => (mem_sdiff_iff.mp h).2 ((WAYBEL_0.th17 hy hy).mpr (hP.1 y hy)))

/-- WAYBEL11:12: In an up-complete Scott poset, (downarrow x)` is open. -/
theorem th12 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x) :=
  th11 hP hup hSc hx

/-- WAYBEL11:13: If A is upper and x ∉ A, then (downarrow x)` is open and A ⊆ (downarrow x)`. -/
theorem th13 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {x A : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hAsub : A ⊆ T.carrier) (hAup : WAYBEL_0.isUpper T.toRelStr A) (hxA : x ∉ A) :
    PRE_TOPC.isOpen T.toTopStruct (T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x) ∧
      A ⊆ T.carrier \ WAYBEL_0.downarrowPt T.toRelStr x := by
  refine ⟨th12 hP hup hSc hx, fun y hyA => mem_sdiff_iff.mpr ⟨hAsub y hyA, fun hyD => ?_⟩⟩
  have h0 : y ∈ A ∩ WAYBEL_0.downarrowPt T.toRelStr x := mem_binter_iff.mpr ⟨hyA, hyD⟩
  rw [th5 hx hAsub hAup hxA] at h0; exact not_mem_empty y h0

/-- WAYBEL11:14 (Remark 1.4(iv)): Every upper subset S is the intersection of a family of open sets. -/
theorem th14 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : isScott T) {S : TarskiSet.{u}}
    (hSsub : S ⊆ T.carrier) (hSup : WAYBEL_0.isUpper T.toRelStr S) :
    ∃ F, F ⊆ ZFMISC_1.bool T.carrier ∧ F ≠ (∅ : TarskiSet.{u}) ∧
      (∀ U, U ∈ F → PRE_TOPC.isOpen T.toTopStruct U) ∧
      S = SETFAM_1.meet F := by
  let F := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun U => PRE_TOPC.isOpen T.toTopStruct U ∧ S ⊆ U)
  have hTop_open : PRE_TOPC.isOpen T.toTopStruct T.carrier := by
    apply (hSc T.carrier (fun _ h => h)).mpr
    refine ⟨fun D hDsub hDne _ _ => let ⟨d, hd⟩ := XBOOLE_0.th7 hDne;
        (XBOOLE_0.th3 D T.carrier).mpr ⟨d, hd, hDsub d hd⟩,
      fun _ _ _ hy _ _ => hy⟩
  have hTopF : T.carrier ∈ F :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => h), hTop_open, hSsub⟩
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hTopF)
  refine ⟨F, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, hFne, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).2.1, ?_⟩
  apply TARSKI.extensionality; intro y
  rw [SETFAM_1.def1 hFne]
  constructor
  · intro hyS U hUF
    exact ((AXIOMS.sep_iff _ _ _).mp hUF).2.2 y hyS
  · intro hall
    have hyT : y ∈ T.carrier := hall T.carrier hTopF
    exact Classical.byContradiction fun hyS => by
      have ⟨hOp, hSub⟩ := th13 hP hup hSc hyT hSsub hSup hyS
      have hUF : T.carrier \ WAYBEL_0.downarrowPt T.toRelStr y ∈ F :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr XBOOLE_1.th36, hOp, hSub⟩
      exact (mem_sdiff_iff.mp (hall _ hUF)).2 ((WAYBEL_0.th17 hyT hyT).mpr (hP.1 y hyT))

/-- WAYBEL11:15 (Remark 1.4(v)): In a Scott TopLattice, S is open iff S is upper and has property(S). -/
theorem th15 {T : WAYBEL_9.TopRelStr.{u}} (hSc : isScott T) {S : TarskiSet.{u}} (hS : S ⊆ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct S ↔ WAYBEL_0.isUpper T.toRelStr S ∧ hasPropertyS T.toRelStr S := by
  rw [hSc S hS]
  constructor
  · rintro ⟨hInacc, hUp⟩
    refine ⟨hUp, fun D hDsub hDne hDdir hsupS => ?_⟩
    obtain ⟨y, hyD, hyS⟩ := (XBOOLE_0.th3 D S).mp (hInacc D hDsub hDne hDdir hsupS)
    exact ⟨y, hyD, fun x hxD hyx => hUp y x (hDsub y hyD) (hDsub x hxD) hyS hyx⟩
  · rintro ⟨hUp, hPropS⟩
    refine ⟨fun D hDsub hDne hDdir hsupS => ?_, hUp⟩
    obtain ⟨y, hyD, hyAll⟩ := hPropS D hDsub hDne hDdir hsupS
    obtain ⟨z, _, hzD, hyz, _⟩ := hDdir y y (hDsub y hyD) (hDsub y hyD) hyD hyD
    exact (XBOOLE_0.th3 D S).mpr ⟨z, hzD, hyAll z hzD hyz⟩

/-- WAYBEL11:16 (Remark 1.4(vii)): The family of all inaccessible upper subsets forms a TopSpace topology. -/
theorem th16 {T : ORDERS_2.RelStr.{u}} :
    let tau := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun S => isInaccessible T S ∧ WAYBEL_0.isUpper T S)
    PRE_TOPC.isTopSpace ⟨T.toOneSorted, tau, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1⟩ := by
  intro tau
  refine ⟨?_, ?_, ?_⟩
  · refine (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => h),
      fun D hDsub hDne _ _ => let ⟨d, hd⟩ := XBOOLE_0.th7 hDne; (XBOOLE_0.th3 D T.carrier).mpr ⟨d, hd, hDsub d hd⟩,
      fun _ _ _ hy _ _ => hy⟩
  · intro F _ hF
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨A, hxA, hAF⟩ := (TARSKI.def4 F x).mp hx
      exact (mem_bool_iff.mp ((AXIOMS.sep_iff _ _ _).mp (hF A hAF)).1) x hxA
    · intro D hDsub hDne hDdir hsupU
      obtain ⟨A, hsupA, hAF⟩ := (TARSKI.def4 F _).mp hsupU
      obtain ⟨d, hdD, hdA⟩ := (XBOOLE_0.th3 D A).mp (((AXIOMS.sep_iff _ _ _).mp (hF A hAF)).2.1 D hDsub hDne hDdir hsupA)
      exact (XBOOLE_0.th3 D _).mpr ⟨d, hdD, (TARSKI.def4 F d).mpr ⟨A, hdA, hAF⟩⟩
    · intro x y hx hy hxU hxy
      obtain ⟨A, hxA, hAF⟩ := (TARSKI.def4 F x).mp hxU
      exact (TARSKI.def4 F y).mpr ⟨A, ((AXIOMS.sep_iff _ _ _).mp (hF A hAF)).2.2 x y hx hy hxA hxy, hAF⟩
  · intro A B hAsub _ hA hB
    have ⟨hAin, hAup⟩ := ((AXIOMS.sep_iff _ _ _).mp hA).2
    have ⟨hBin, hBup⟩ := ((AXIOMS.sep_iff _ _ _).mp hB).2
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun x hx => hAsub x (mem_binter_iff.mp hx).1), ?_, ?_⟩
    · intro D hDsub hDne hDdir hsupAB
      have ⟨hsupA, hsupB⟩ := mem_binter_iff.mp hsupAB
      obtain ⟨a, haD, haA⟩ := (XBOOLE_0.th3 D A).mp (hAin D hDsub hDne hDdir hsupA)
      obtain ⟨b, hbD, hbB⟩ := (XBOOLE_0.th3 D B).mp (hBin D hDsub hDne hDdir hsupB)
      obtain ⟨c, hcT, hcD, hac, hbc⟩ := hDdir a b (hDsub a haD) (hDsub b hbD) haD hbD
      exact (XBOOLE_0.th3 D (A ∩ B)).mpr ⟨c, hcD, mem_binter_iff.mpr ⟨hAup a c (hDsub a haD) hcT haA hac,
        hBup b c (hDsub b hbD) hcT hbB hbc⟩⟩
    · intro x y hx hy hxAB hxy
      have ⟨hxA, hxB⟩ := mem_binter_iff.mp hxAB
      exact mem_binter_iff.mpr ⟨hAup x y hx hy hxA hxy, hBup x y hx hy hxB hxy⟩

/-! ## Section 3: lim_inf, S-limits, and Scott-Convergence (Def6–Def12, Th17–Th37) -/

/-- Helper: tail values { N.i | i ∈ N ∧ j ≤ i }. -/
noncomputable def tailSet {R : ORDERS_2.RelStr.{u}}
    (N : WAYBEL_0.NetStr R.toOneSorted) (j : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep R.carrier (fun z => ∃ i, i ∈ N.carrier ∧ j ≤[N.toRelStr] i ∧ FUNCT_1.apply N.mapping i = z)

/-- Helper: set of tail infima { inf { N.i | i ≥ j } | j ∈ N }. -/
noncomputable def tailInfs {R : ORDERS_2.RelStr.{u}}
    (N : WAYBEL_0.NetStr R.toOneSorted) : TarskiSet.{u} :=
  AXIOMS.sep R.carrier (fun y => ∃ j, j ∈ N.carrier ∧ y = YELLOW_0.inf (tailSet N j) R)

/-- WAYBEL11:def 6: lim_inf N = sup { inf { N.i | i ≥ j } | j ∈ N }. -/
noncomputable def limInf {R : ORDERS_2.RelStr.{u}} (N : WAYBEL_0.NetStr R.toOneSorted) : TarskiSet.{u} :=
  YELLOW_0.sup (tailInfs N) R

/-- WAYBEL11:def 7: p is an S-limit of N iff p ≤ lim_inf N. -/
def isSLimitOf {R : ORDERS_2.RelStr.{u}} (p : TarskiSet.{u}) (N : WAYBEL_0.NetStr R.toOneSorted) : Prop :=
  p ≤[R] limInf N

/-- WAYBEL11:def 8: Scott-Convergence R = { [N, p] ∈ [:NetUniv R, |R|:] | p is_S-limit_of N }. -/
noncomputable def ScottConvergence (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (YELLOW_6.NetUniv R.toOneSorted) R.carrier)
    (fun x => ∃ N : WAYBEL_0.NetStr R.toOneSorted, ∃ p,
      x = TARSKI.pair (YELLOW_6.encodeNetStr N) p ∧ isSLimitOf p N)

theorem ScottConvergence_isConvergenceClass (R : ORDERS_2.RelStr.{u}) :
    YELLOW_6.isConvergenceClass R.toOneSorted (ScottConvergence R) :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem def8 {R : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr R.toOneSorted} {p : TarskiSet.{u}}
    (hp : p ∈ R.carrier) :
    TARSKI.pair (YELLOW_6.encodeNetStr N) p ∈ ScottConvergence R ↔
      YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv R.toOneSorted ∧ isSLimitOf p N := by
  unfold ScottConvergence; rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hmem, N', p', heq, hlim⟩
    rcases XTUPLE_0.th1 heq with ⟨hNeq, rfl⟩
    rcases YELLOW_6.encodeNetStr_inj hNeq with ⟨hcar, hrel, hmap⟩
    have hNeq' : N = N' := by
      rcases N with ⟨⟨⟨c1⟩, r1, _⟩, m1, _⟩
      rcases N' with ⟨⟨⟨c2⟩, r2, _⟩, m2, _⟩
      simp only at hcar hrel hmap; subst hcar; subst hrel; subst hmap; rfl
    exact ⟨(ZFMISC_1.th87.mp hmem).1, hNeq' ▸ hlim⟩
  · rintro ⟨hNU, hlim⟩
    exact ⟨ZFMISC_1.th87.mpr ⟨hNU, hp⟩, N, p, rfl, hlim⟩

private theorem mem_tailSet_iff {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr R.toOneSorted} {j z : TarskiSet.{u}} :
    z ∈ tailSet N j ↔ ∃ i, i ∈ N.carrier ∧ j ≤[N.toRelStr] i ∧ FUNCT_1.apply N.mapping i = z := by
  unfold tailSet; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨i, hi, hji, hz⟩ => ⟨hz ▸ fun_apply_mem N.mapping_fn hRne hi, i, hi, hji, hz⟩⟩

private theorem mem_tailInfs_iff {R : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset R)
    (hc : LATTICE3.isCompletePoset R) {N : WAYBEL_0.NetStr R.toOneSorted} {y : TarskiSet.{u}} :
    y ∈ tailInfs N ↔ ∃ j, j ∈ N.carrier ∧ y = YELLOW_0.inf (tailSet N j) R := by
  unfold tailInfs; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨j, hj, hy⟩ => ⟨hy ▸ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1, j, hj, hy⟩⟩

/-- WAYBEL11:17: If p is an S-limit of N and N is eventually in downarrow q, then p ≤ q. -/
theorem th17 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {N : WAYBEL_0.NetStr R.toOneSorted} (hN : WAYBEL_0.isNet N) {p q : TarskiSet.{u}}
    (hp : p ∈ R.carrier) (hq : q ∈ R.carrier) (hlim : isSLimitOf p N)
    (hev : WAYBEL_0.isEventuallyIn N (WAYBEL_0.downarrowPt R q)) :
    p ≤[R] q := by
  obtain ⟨i0, hi0, hge⟩ := hev
  have hSup := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
  have hle_q : limInf N ≤[R] q := by
    change YELLOW_0.sup (tailInfs N) R ≤[R] q
    apply hSup.2.2.1 q hq
    intro y hyR hyTI
    obtain ⟨j, hj, rfl⟩ := (mem_tailInfs_iff hP hc).mp hyTI
    obtain ⟨k, hk, _, hi0k, hjk⟩ := hN.2.1 i0 j hi0 hj hi0 hj
    have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N j)).2
    have hNk_mem : FUNCT_1.apply N.mapping k ∈ tailSet N j :=
      (mem_tailSet_iff hRne).mpr ⟨k, hk, hjk, rfl⟩
    have hNk_R := fun_apply_mem N.mapping_fn hRne hk
    have hNk_le_q : FUNCT_1.apply N.mapping k ≤[R] q := (WAYBEL_0.th17 hq hNk_R).mp (hge k hk hi0k)
    exact hP.2.1 _ _ _ hyR hNk_R hq (hInf.2.1 _ hNk_R hNk_mem) hNk_le_q
  exact hP.2.1 _ _ _ hp hSup.1 hq hlim hle_q

/-- WAYBEL11:18: If N is eventually in uparrow q, then q ≤ lim_inf N. -/
theorem th18 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {N : WAYBEL_0.NetStr R.toOneSorted} {q : TarskiSet.{u}}
    (hq : q ∈ R.carrier) (hev : WAYBEL_0.isEventuallyIn N (WAYBEL_0.uparrowPt R q)) :
    q ≤[R] limInf N := by
  obtain ⟨i0, hi0, hge⟩ := hev
  have hSup := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
  have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N i0)).2
  have hq_le_inf : q ≤[R] YELLOW_0.inf (tailSet N i0) R := by
    apply hInf.2.2.1 q hq
    intro z hzR hzT
    obtain ⟨k, hk, hi0k, rfl⟩ := (mem_tailSet_iff hRne).mp hzT
    exact (WAYBEL_0.th18 hq hzR).mp (hge k hk hi0k)
  have hinf_mem : YELLOW_0.inf (tailSet N i0) R ∈ tailInfs N :=
    (mem_tailInfs_iff hP hc).mpr ⟨i0, hi0, rfl⟩
  change q ≤[R] YELLOW_0.sup (tailInfs N) R
  exact hP.2.1 _ _ _ hq hInf.1 hSup.1 hq_le_inf (hSup.2.1 _ hInf.1 hinf_mem)

/-- WAYBEL11:19: rng N.mapping = { N.i | i ∈ N.carrier }. -/
theorem th19 {L : STRUCT_0.OneSorted.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (N : WAYBEL_0.NetStr L) (z : TarskiSet.{u}) :
    z ∈ RELAT_1.rng N.mapping ↔ ∃ i, i ∈ N.carrier ∧ FUNCT_1.apply N.mapping i = z := by
  rw [FUNCT_1.def3 N.mapping_fn.1.1.2, N.mapping_fn.2.1 hLne]
  exact ⟨fun ⟨i, hi, hz⟩ => ⟨i, hi, hz.symm⟩, fun ⟨i, hi, hz⟩ => ⟨i, hi, hz.symm⟩⟩

/-- WAYBEL11:def 10: Net-Str(S, f) with carrier S, mapping f, and i ≤ j iff f.i ≤ f.j. -/
noncomputable def netStrOf {R : ORDERS_2.RelStr.{u}} (S f : TarskiSet.{u})
    (hf : FUNCT_2.isFunctionOf f S R.carrier) : WAYBEL_0.NetStr R.toOneSorted where
  carrier := S
  InternalRel := AXIOMS.sep (ZFMISC_1.product S S)
    (fun p => ∃ i j, p = TARSKI.pair i j ∧ FUNCT_1.apply f i ≤[R] FUNCT_1.apply f j)
  internalRel_rel := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  mapping := f
  mapping_fn := hf

theorem netStrOf_le_iff {R : ORDERS_2.RelStr.{u}} {S f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S R.carrier) {i j : TarskiSet.{u}} (hi : i ∈ S) (hj : j ∈ S) :
    i ≤[(netStrOf S f hf).toRelStr] j ↔ FUNCT_1.apply f i ≤[R] FUNCT_1.apply f j := by
  change TARSKI.pair i j ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, a, b, heq, hle⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact hle
  · intro hle; exact ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, i, j, rfl, hle⟩

/-- WAYBEL11:20: If rng f is directed and S is nonempty, then Net-Str(S, f) is a net (when R is transitive). -/
theorem th20 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isTransitive R) {S f : TarskiSet.{u}} (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S R.carrier) (hdir : WAYBEL_0.isDirected R (RELAT_1.rng f)) :
    WAYBEL_0.isNet (netStrOf S f hf) := by
  refine ⟨?_, ?_, fun h0 => hSne h0⟩
  · intro a b c ha hb hc hab hbc
    exact (netStrOf_le_iff hf ha hc).mpr
      (hTr _ _ _ (fun_apply_mem hf hRne ha) (fun_apply_mem hf hRne hb) (fun_apply_mem hf hRne hc)
        ((netStrOf_le_iff hf ha hb).mp hab) ((netStrOf_le_iff hf hb hc).mp hbc))
  · intro a b ha hb _ _
    have hfaR : FUNCT_1.apply f a ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.1.1.2).mpr ⟨a, (hf.2.1 hRne).symm ▸ ha, rfl⟩
    have hfbR : FUNCT_1.apply f b ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.1.1.2).mpr ⟨b, (hf.2.1 hRne).symm ▸ hb, rfl⟩
    obtain ⟨z, _, hzR, haz, hbz⟩ :=
      hdir _ _ (fun_apply_mem hf hRne ha) (fun_apply_mem hf hRne hb) hfaR hfbR
    obtain ⟨c, hcdom, hfc⟩ := (FUNCT_1.def3 hf.1.1.2).mp hzR
    have hcS : c ∈ S := (hf.2.1 hRne) ▸ hcdom
    exact ⟨c, hcS, hcS, (netStrOf_le_iff hf ha hcS).mpr (hfc ▸ haz),
      (netStrOf_le_iff hf hb hcS).mpr (hfc ▸ hbz)⟩

/-- WAYBEL11:21: Net-Str(S, f) is reflexive, transitive, and monotone. -/
theorem th21 {R : ORDERS_2.RelStr.{u}} (hRef : ORDERS_2.isReflexive R) (hTr : ORDERS_2.isTransitive R)
    {S f : TarskiSet.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S R.carrier) :
    ORDERS_2.isReflexive (netStrOf S f hf).toRelStr ∧
      ORDERS_2.isTransitive (netStrOf S f hf).toRelStr ∧
      WAYBEL_0.isMonotoneNet (netStrOf S f hf) := by
  refine ⟨fun i hi => (netStrOf_le_iff hf hi hi).mpr (hRef _ (fun_apply_mem hf hRne hi)),
    fun a b c ha hb hc hab hbc => (netStrOf_le_iff hf ha hc).mpr
      (hTr _ _ _ (fun_apply_mem hf hRne ha) (fun_apply_mem hf hRne hb) (fun_apply_mem hf hRne hc)
        ((netStrOf_le_iff hf ha hb).mp hab) ((netStrOf_le_iff hf hb hc).mp hbc)),
    fun a b ha hb hab => (netStrOf_le_iff hf ha hb).mp hab⟩

/-- WAYBEL11:22: For a monotone reflexive net N in a complete lattice R, lim_inf N = sup N. -/
theorem th22 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {N : WAYBEL_0.NetStr R.toOneSorted} (hRef : ORDERS_2.isReflexive N.toRelStr)
    (hMon : WAYBEL_0.isMonotoneNet N) :
    limInf N = WAYBEL_2.supNet N := by
  have hEq : tailInfs N = RELAT_1.rng N.mapping := by
    apply TARSKI.extensionality; intro y
    rw [mem_tailInfs_iff hP hc, th19 hRne N]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N j)).2
      have hNjR := fun_apply_mem N.mapping_fn hRne hj
      have hInfEq : YELLOW_0.inf (tailSet N j) R = FUNCT_1.apply N.mapping j := by
        apply hP.2.2 _ _ hInf.1 hNjR
        · exact hInf.2.1 _ hNjR ((mem_tailSet_iff hRne).mpr ⟨j, hj, hRef j hj, rfl⟩)
        · apply hInf.2.2.1 _ hNjR
          intro z _ hzT
          obtain ⟨i, hi, hji, rfl⟩ := (mem_tailSet_iff hRne).mp hzT
          exact hMon j i hj hi hji
      exact ⟨j, hj, hInfEq.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N j)).2
      have hNjR := fun_apply_mem N.mapping_fn hRne hj
      have hInfEq : YELLOW_0.inf (tailSet N j) R = FUNCT_1.apply N.mapping j := by
        apply hP.2.2 _ _ hInf.1 hNjR
        · exact hInf.2.1 _ hNjR ((mem_tailSet_iff hRne).mpr ⟨j, hj, hRef j hj, rfl⟩)
        · apply hInf.2.2.1 _ hNjR
          intro z _ hzT
          obtain ⟨i, hi, hji, rfl⟩ := (mem_tailSet_iff hRne).mp hzT
          exact hMon j i hj hi hji
      exact ⟨j, hj, hInfEq.symm⟩
  unfold limInf; rw [hEq]; rfl

/-- WAYBEL11:23: For a constant net N in a complete lattice R, the_value_of N = lim_inf N. -/
theorem th23 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {N : WAYBEL_0.NetStr R.toOneSorted} (hN : WAYBEL_0.isNet N) (hconst : YELLOW_6.isConstantNet N) :
    YELLOW_6.theValueOf N = limInf N := by
  have hval : ∀ i, i ∈ N.carrier → FUNCT_1.apply N.mapping i = YELLOW_6.theValueOf N :=
    fun i hi => YELLOW_6.th16 hRne hconst hi
  have hvR : YELLOW_6.theValueOf N ∈ R.carrier := by
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
    rw [← hval i0 hi0]; exact fun_apply_mem N.mapping_fn hRne hi0
  have hSupTI := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
  apply hP.2.2 _ _ hvR hSupTI.1
  · apply th18 hRne hP hc hvR
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
    exact ⟨i0, hi0, fun j hj _ => by
      show FUNCT_1.apply N.mapping j ∈ WAYBEL_0.uparrowPt R (YELLOW_6.theValueOf N)
      rw [hval j hj]; exact (WAYBEL_0.th18 hvR hvR).mpr (hP.1 _ hvR)⟩
  · apply th17 hRne hP hc hN hSupTI.1 hvR (hP.1 _ hSupTI.1)
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
    exact ⟨i0, hi0, fun j hj _ => by
      show FUNCT_1.apply N.mapping j ∈ WAYBEL_0.downarrowPt R (YELLOW_6.theValueOf N)
      rw [hval j hj]; exact (WAYBEL_0.th17 hvR hvR).mpr (hP.1 _ hvR)⟩

/-- WAYBEL11:24: For a constant net N in a complete lattice R, the_value_of N is an S-limit of N. -/
theorem th24 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {N : WAYBEL_0.NetStr R.toOneSorted} (hN : WAYBEL_0.isNet N) (hconst : YELLOW_6.isConstantNet N) :
    isSLimitOf (YELLOW_6.theValueOf N) N := by
  have hEq := th23 hRne hP hc hN hconst
  have hSupTI := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
  rw [isSLimitOf, ← hEq]; exact hP.1 _ (hEq ▸ hSupTI.1)

/-- WAYBEL11:def 11: Net-Str e — the singleton net on {e} with mapping id {e}. -/
noncomputable def netStrSingleton {S : STRUCT_0.OneSorted.{u}} {e : TarskiSet.{u}}
    (he : e ∈ S.carrier) : WAYBEL_0.NetStr S where
  carrier := TARSKI.singleton e
  InternalRel := TARSKI.singleton (TARSKI.pair e e)
  internalRel_rel := fun p hp => by
    rw [mem_singleton_iff.mp hp]; exact ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩
  mapping := RELAT_1.id (TARSKI.singleton e)
  mapping_fn :=
    ⟨⟨FUNCT_1.id_isFunction _, fun p hp => by
      obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation _) p hp
      have ⟨ha, hab⟩ := (RELAT_1.def10 _ a b).mp hp
      have hae := mem_singleton_iff.mp ha
      exact ZFMISC_1.th87.mpr ⟨ha, (hab ▸ hae) ▸ he⟩⟩,
     fun _ => RELAT_1.id_dom _, fun h0 => False.elim ((XBOOLE_0.empty_iff e).mp (h0 ▸ he))⟩

/-- WAYBEL11:25: Every element of Net-Str e equals e. -/
theorem th25 {S : STRUCT_0.OneSorted.{u}} {e x : TarskiSet.{u}} (he : e ∈ S.carrier)
    (hx : x ∈ (netStrSingleton he).carrier) : x = e :=
  mem_singleton_iff.mp hx

/-- WAYBEL11:26: (Net-Str e).x = e. -/
theorem th26 {S : STRUCT_0.OneSorted.{u}} {e x : TarskiSet.{u}} (he : e ∈ S.carrier)
    (hx : x ∈ (netStrSingleton he).carrier) : FUNCT_1.apply (netStrSingleton he).mapping x = e := by
  have hxe := mem_singleton_iff.mp hx
  subst hxe; exact FUNCT_1.th18 hx

/-- WAYBEL11:27: Net-Str e is eventually in X iff e ∈ X. -/
theorem th27 {S : STRUCT_0.OneSorted.{u}} {e X : TarskiSet.{u}} (he : e ∈ S.carrier) :
    WAYBEL_0.isEventuallyIn (netStrSingleton he) X ↔ e ∈ X := by
  constructor
  · rintro ⟨i, hi, hge⟩
    have hie := th25 he hi; subst hie
    have hle : i ≤[(netStrSingleton he).toRelStr] i := mem_singleton_iff.mpr rfl
    have h := hge i hi hle
    show i ∈ X
    rwa [show WAYBEL_0.netApply (netStrSingleton he) i = i from th26 he hi] at h
  · intro heX
    refine ⟨e, mem_singleton_iff.mpr rfl, fun j hj _ => ?_⟩
    show FUNCT_1.apply (netStrSingleton he).mapping j ∈ X
    rw [th26 he hj]; exact heX

private theorem netStrSingleton_isNet {S : STRUCT_0.OneSorted.{u}} {e : TarskiSet.{u}}
    (he : e ∈ S.carrier) : WAYBEL_0.isNet (netStrSingleton he) :=
  ⟨fun a _ c ha _ hc _ _ => by rw [th25 he ha, th25 he hc]; exact mem_singleton_iff.mpr rfl,
   fun a b ha hb _ _ => ⟨e, mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl,
     by rw [th25 he ha]; exact mem_singleton_iff.mpr rfl,
     by rw [th25 he hb]; exact mem_singleton_iff.mpr rfl⟩,
   fun h0 => by
     rw [STRUCT_0.isEmpty] at h0
     have hm : e ∈ (netStrSingleton he).carrier := mem_singleton_iff.mpr rfl
     rw [h0] at hm; exact not_mem_empty e hm⟩

/-- WAYBEL11:28: For a complete lattice S and e ∈ S, e = lim_inf (Net-Str e). -/
theorem th28 {S : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset S) (hc : LATTICE3.isCompletePoset S)
    {e : TarskiSet.{u}} (he : e ∈ S.carrier) :
    e = limInf (netStrSingleton (S := S.toOneSorted) he) := by
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty e (h0 ▸ he)
  have hNet := netStrSingleton_isNet (S := S.toOneSorted) he
  have hconst : YELLOW_6.isConstantNet (netStrSingleton (S := S.toOneSorted) he) := by
    intro a b ha hb
    have ha' : a ∈ (netStrSingleton (S := S.toOneSorted) he).carrier := by
      change a ∈ RELAT_1.dom (RELAT_1.id (TARSKI.singleton e)) at ha; rwa [RELAT_1.id_dom] at ha
    have hb' : b ∈ (netStrSingleton (S := S.toOneSorted) he).carrier := by
      change b ∈ RELAT_1.dom (RELAT_1.id (TARSKI.singleton e)) at hb; rwa [RELAT_1.id_dom] at hb
    rw [th26 he ha', th26 he hb']
  have hv : YELLOW_6.theValueOf (netStrSingleton (S := S.toOneSorted) he) = e := by
    have h : FUNCT_1.apply (netStrSingleton (S := S.toOneSorted) he).mapping e =
        YELLOW_6.theValueOf (netStrSingleton (S := S.toOneSorted) he) :=
      YELLOW_6.th16 hSne hconst (mem_singleton_iff.mpr rfl)
    rw [th26 he (mem_singleton_iff.mpr rfl)] at h; exact h.symm
  exact hv.symm.trans (th23 hSne hP hc hNet hconst)

/-- WAYBEL11:29: Net-Str e ∈ NetUniv S. -/
theorem th29 {S : STRUCT_0.OneSorted.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    {e : TarskiSet.{u}} (he : e ∈ S.carrier) :
    YELLOW_6.encodeNetStr (netStrSingleton he) ∈ YELLOW_6.NetUniv S := by
  apply (YELLOW_6.def11 hEx).mpr
  refine ⟨netStrSingleton he, netStrSingleton_isNet he, rfl, ?_⟩
  exact subset_theUniverseOf hEx (fun z hz => mem_singleton_iff.mp hz ▸ he)

/-- WAYBEL11:30: The set D = { inf { Z.k | k ≥ j } | j ∈ Z } is nonempty and directed in R. -/
theorem th30 {R : ORDERS_2.RelStr.{u}} (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset R) (hc : LATTICE3.isCompletePoset R)
    {Z : WAYBEL_0.NetStr R.toOneSorted} (hZ : WAYBEL_0.isNet Z) :
    tailInfs Z ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected R (tailInfs Z) := by
  constructor
  · obtain ⟨j0, hj0⟩ := XBOOLE_0.th7 hZ.2.2
    have hmem : YELLOW_0.inf (tailSet Z j0) R ∈ tailInfs Z := (mem_tailInfs_iff hP hc).mpr ⟨j0, hj0, rfl⟩
    intro h0; rw [h0] at hmem; exact not_mem_empty _ hmem
  · intro x y _ _ hxTI hyTI
    obtain ⟨j1, hj1, rfl⟩ := (mem_tailInfs_iff hP hc).mp hxTI
    obtain ⟨j2, hj2, rfl⟩ := (mem_tailInfs_iff hP hc).mp hyTI
    obtain ⟨j3, hj3, _, hj13, hj23⟩ := hZ.2.1 j1 j2 hj1 hj2 hj1 hj2
    have hInf3 := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Z j3)).2
    have hInf1 := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Z j1)).2
    have hInf2 := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Z j2)).2
    have hsub1 : tailSet Z j3 ⊆ tailSet Z j1 := fun z hz => by
      obtain ⟨k, hk, hj3k, rfl⟩ := (mem_tailSet_iff hRne).mp hz
      exact (mem_tailSet_iff hRne).mpr ⟨k, hk, hZ.1 j1 j3 k hj1 hj3 hk hj13 hj3k, rfl⟩
    have hsub2 : tailSet Z j3 ⊆ tailSet Z j2 := fun z hz => by
      obtain ⟨k, hk, hj3k, rfl⟩ := (mem_tailSet_iff hRne).mp hz
      exact (mem_tailSet_iff hRne).mpr ⟨k, hk, hZ.1 j2 j3 k hj2 hj3 hk hj23 hj3k, rfl⟩
    refine ⟨YELLOW_0.inf (tailSet Z j3) R, hInf3.1, (mem_tailInfs_iff hP hc).mpr ⟨j3, hj3, rfl⟩,
      hInf3.2.2.1 _ hInf1.1 (fun z hzR hz3 => hInf1.2.1 z hzR (hsub1 z hz3)),
      hInf3.2.2.1 _ hInf2.1 (fun z hzR hz3 => hInf2.2.1 z hzR (hsub2 z hz3))⟩

/-- WAYBEL11:31 (Lemma 1.2): S is open in ConvergenceSpace (Scott-Convergence L) iff S is inaccessible and upper. -/
theorem th31 {L : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) :
    PRE_TOPC.isOpen (YELLOW_6.ConvergenceSpace L.toOneSorted (ScottConvergence L)) S ↔
      isInaccessible L S ∧ WAYBEL_0.isUpper L S := by
  rw [YELLOW_6.th41 hS]
  constructor
  · intro hOpen
    have hUp : WAYBEL_0.isUpper L S := by
      intro x y hx hy hxS hxy
      let N := netStrSingleton (S := L.toOneSorted) hy
      have hNnet := netStrSingleton_isNet (S := L.toOneSorted) hy
      have hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted := th29 hEx hy
      have hSlim : isSLimitOf x N := by rw [isSLimitOf, ← th28 hP hc hy]; exact hxy
      have hev := hOpen x hxS N hNnet ((def8 hx).mpr ⟨hNU, hSlim⟩)
      exact (th27 hy).mp hev
    refine ⟨?_, hUp⟩
    intro D hDsub hDne hDdir hsupS
    have hIdFn : FUNCT_2.isFunctionOf (RELAT_1.id D) D L.carrier :=
      ⟨⟨FUNCT_1.id_isFunction D, fun p hp => by
        obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation D) p hp
        have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hp
        exact ZFMISC_1.th87.mpr ⟨ha, hDsub b (hab ▸ ha)⟩⟩,
       fun _ => RELAT_1.id_dom D, fun h0 => absurd h0 hLne⟩
    let N := netStrOf (R := L) D (RELAT_1.id D) hIdFn
    have hRng : RELAT_1.rng (RELAT_1.id D) = D := RELAT_1.id_rng D
    have hNnet : WAYBEL_0.isNet N := th20 hLne hP.2.1 hDne hIdFn (hRng.symm ▸ hDdir)
    have ⟨hNref, _, hNmon⟩ := th21 hP.1 hP.2.1 hLne hIdFn
    have hLimEq : limInf N = YELLOW_0.sup D L := by
      rw [th22 hLne hP hc hNref hNmon]; change YELLOW_0.sup (RELAT_1.rng (RELAT_1.id D)) L = _; rw [hRng]
    have hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted :=
      (YELLOW_6.def11 hEx).mpr ⟨N, hNnet, rfl, subset_theUniverseOf hEx hDsub⟩
    have hsupL : YELLOW_0.sup D L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1).1
    have hSlim : isSLimitOf (YELLOW_0.sup D L) N := by rw [isSLimitOf, hLimEq]; exact hP.1 _ hsupL
    obtain ⟨i0, hi0, hge⟩ := hOpen _ hsupS N hNnet ((def8 hsupL).mpr ⟨hNU, hSlim⟩)
    have hi0S : FUNCT_1.apply N.mapping i0 ∈ S := hge i0 hi0 (hNref i0 hi0)
    have hi0Eq : FUNCT_1.apply N.mapping i0 = i0 := FUNCT_1.th18 hi0
    rw [hi0Eq] at hi0S
    exact (XBOOLE_0.th3 D S).mpr ⟨i0, hi0, hi0S⟩
  · rintro ⟨hInacc, hUp⟩ p hpS N hNnet hNp
    have hSlim : isSLimitOf p N := ((def8 (hS p hpS)).mp hNp).2
    have hSupTI := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
    have hlimS : limInf N ∈ S := hUp p (limInf N) (hS p hpS) hSupTI.1 hpS hSlim
    have ⟨hTIne, hTIdir⟩ := th30 hLne hP hc hNnet
    have hTIsub : tailInfs N ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    obtain ⟨y, hyTI, hyS⟩ := (XBOOLE_0.th3 (tailInfs N) S).mp (hInacc (tailInfs N) hTIsub hTIne hTIdir hlimS)
    obtain ⟨j, hj, rfl⟩ := (mem_tailInfs_iff hP hc).mp hyTI
    have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N j)).2
    refine ⟨j, hj, fun k hk hjk => ?_⟩
    have hNkR := fun_apply_mem N.mapping_fn hLne hk
    have hle : YELLOW_0.inf (tailSet N j) L ≤[L] FUNCT_1.apply N.mapping k :=
      hInf.2.1 _ hNkR ((mem_tailSet_iff hLne).mpr ⟨k, hk, hjk, rfl⟩)
    exact hUp _ _ hInf.1 hNkR hyS hle

private theorem topStruct_ext {A B : PRE_TOPC.TopStruct.{u}}
    (hc : A.carrier = B.carrier) (ht : A.topology = B.topology) : A = B := by
  cases A with | mk s1 t1 f1 =>
    cases B with | mk s2 t2 f2 =>
      cases s1 with | mk c1 =>
        cases s2 with | mk c2 =>
          simp only at hc ht; subst hc; subst ht; rfl

/-- WAYBEL11:32: For a complete Scott TopLattice T, T.toTopStruct = ConvergenceSpace (Scott-Convergence T). -/
theorem th32 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr) (hSc : isScott T) :
    T.toTopStruct = YELLOW_6.ConvergenceSpace T.toRelStr.toOneSorted (ScottConvergence T.toRelStr) := by
  have hTopEq : T.topology = (YELLOW_6.ConvergenceSpace T.toRelStr.toOneSorted (ScottConvergence T.toRelStr)).topology := by
    apply TARSKI.extensionality; intro S
    constructor
    · intro hSOp
      have hSsub : S ⊆ T.toRelStr.carrier := mem_bool_iff.mp (T.topology_family S hSOp)
      exact (th31 (L := T.toRelStr) hEx hTne hP hc hSsub).mpr ((hSc S hSsub).mp hSOp)
    · intro hSOp
      have hSsub : S ⊆ T.toRelStr.carrier :=
        mem_bool_iff.mp (((AXIOMS.sep_iff _ _ S).mp hSOp).1)
      have hOpen : PRE_TOPC.isOpen (YELLOW_6.ConvergenceSpace T.toRelStr.toOneSorted (ScottConvergence T.toRelStr)) S := hSOp
      exact (hSc S hSsub).mpr ((th31 (L := T.toRelStr) hEx hTne hP hc hSsub).mp hOpen)
  exact topStruct_ext (YELLOW_6.ConvergenceSpace_carrier _ _).symm hTopEq

/-- WAYBEL11:33: If T.toTopStruct = ConvergenceSpace (Scott-Convergence T), then S is open iff inaccessible and upper. -/
theorem th33 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hEq : T.toTopStruct = YELLOW_6.ConvergenceSpace T.toRelStr.toOneSorted (ScottConvergence T.toRelStr))
    {S : TarskiSet.{u}} (hS : S ⊆ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct S ↔ isInaccessible T.toRelStr S ∧ WAYBEL_0.isUpper T.toRelStr S := by
  rw [hEq]; exact th31 hEx hTne hP hc hS

/-- WAYBEL11:34: If T.toTopStruct = ConvergenceSpace (Scott-Convergence T), then T is Scott. -/
theorem th34 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hEq : T.toTopStruct = YELLOW_6.ConvergenceSpace T.toRelStr.toOneSorted (ScottConvergence T.toRelStr)) :
    isScott T :=
  fun _ hS => th33 hEx hTne hP hc hEq hS

/-- WAYBEL11:35: Subnet value characterization for restricted nets (M = N"X). -/
theorem th35 {S : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr S} {X i : TarskiSet.{u}}
    (hsub : M.mapping = RELAT_1.restrict N.mapping X) (hiX : i ∈ X) :
    FUNCT_1.apply M.mapping i = FUNCT_1.apply N.mapping i := by
  rw [hsub]; exact FUNCT_1.th49 N.mapping_fn.1.1.2 hiX

/-- WAYBEL11:def 12: sigma L = the topology of ConvergenceSpace (Scott-Convergence L). -/
noncomputable def sigma (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  (YELLOW_6.ConvergenceSpace L.toOneSorted (ScottConvergence L)).topology

/-- WAYBEL11:36 (Examples 1.5(5)): In a continuous complete Scott TopLattice L, wayabove x is open. -/
theorem th36 {L : WAYBEL_9.TopRelStr.{u}} (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hCont : WAYBEL_3.isContinuous L.toRelStr)
    (hSc : isScott L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    PRE_TOPC.isOpen L.toTopStruct (WAYBEL_3.wayabove L.toRelStr x) := by
  have hP := hLat.2.2
  have hWsub : WAYBEL_3.wayabove L.toRelStr x ⊆ L.carrier := WAYBEL_3.wayabove_sub L.toRelStr x
  apply (hSc _ hWsub).mpr
  refine ⟨fun D hDsub hDne hDdir hsupW => ?_,
    fun a b ha hb haW hab => (WAYBEL_3.th8 hb).mpr
      (WAYBEL_3.th2 hP.2.1 hx hx ha hb (hP.1 x hx) ((WAYBEL_3.th8 ha).mp haW) hab)⟩
  have hsupL : YELLOW_0.sup D L.toRelStr ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1).1
  have hxw : WAYBEL_3.isWayBelow L.toRelStr x (YELLOW_0.sup D L.toRelStr) :=
    (WAYBEL_3.th8 hsupL).mp hsupW
  obtain ⟨d, hdL, hdD, hxd⟩ := (WAYBEL_4.th53 hLat hc hCont hx hsupL).mp hxw D hDsub hDne hDdir (hP.1 _ hsupL)
  exact (XBOOLE_0.th3 D _).mpr ⟨d, hdD, (WAYBEL_3.th8 hdL).mpr hxd⟩

/-- WAYBEL11:37: If T.topology = sigma T, then T is Scott. -/
theorem th37 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hEq : T.topology = sigma T.toRelStr) :
    isScott T := by
  apply th34 hEx hTne hP hc
  exact topStruct_ext (YELLOW_6.ConvergenceSpace_carrier _ _).symm hEq


/-! ## Section 4: Topologicality of Scott-Convergence, Lemma 1.7, Theorem 1.8, and Proposition 1.10 (Th38–Th48) -/

/-- Registration: For a continuous complete lattice L, Scott-Convergence L is topological. -/
theorem ScottConvergence_isTopological {L : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hCont : WAYBEL_3.isContinuous L) :
    YELLOW_6.isTopological L.toOneSorted hLne (ScottConvergence L) := by
  have hP := hLat.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (CONSTANTS)
    intro N hN hconst hNU
    have hval := th24 hLne hP hc hN hconst
    have hvL : YELLOW_6.theValueOf N ∈ L.carrier := by
      obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
      rw [← YELLOW_6.th16 hLne hconst hi0]; exact fun_apply_mem N.mapping_fn hLne hi0
    exact (def8 hvL).mpr ⟨hNU, hval⟩
  · -- (SUBNETS)
    intro N Y hYN hYU p hp hNp
    have hSlim : isSLimitOf p N := ((def8 hp).mp hNp).2
    rcases hYN with ⟨hYnet, hNnet, f, hf, hmap, hcof⟩
    have hSupN := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs N)).1
    have hSupY := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs Y)).1
    have hlim_le : limInf N ≤[L] limInf Y := by
      change YELLOW_0.sup (tailInfs N) L ≤[L] YELLOW_0.sup (tailInfs Y) L
      apply hSupN.2.2.1 _ hSupY.1
      intro y hyL hyTI
      obtain ⟨j, hj, rfl⟩ := (mem_tailInfs_iff hP hc).mp hyTI
      obtain ⟨k, hkY, hge⟩ := hcof j hj
      have hInfN := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet N j)).2
      have hInfY := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Y k)).2
      have hsub : tailSet Y k ⊆ tailSet N j := fun z hz => by
        obtain ⟨m, hmY, hkm, rfl⟩ := (mem_tailSet_iff hLne).mp hz
        refine (mem_tailSet_iff hLne).mpr ⟨FUNCT_1.apply f m, fun_apply_mem hf hNnet.2.2 hmY, hge m hmY hkm, ?_⟩
        rw [hmap, FUNCT_1.th13 hf.1.1.2 N.mapping_fn.1.1.2 ((hf.2.1 hNnet.2.2).symm ▸ hmY)]
      have hle_inf : YELLOW_0.inf (tailSet N j) L ≤[L] YELLOW_0.inf (tailSet Y k) L :=
        hInfY.2.2.1 _ hInfN.1 (fun z hzL hzY => hInfN.2.1 z hzL (hsub z hzY))
      have hmemY : YELLOW_0.inf (tailSet Y k) L ∈ tailInfs Y := (mem_tailInfs_iff hP hc).mpr ⟨k, hkY, rfl⟩
      exact hP.2.1 _ _ _ hInfN.1 hInfY.1 hSupY.1 hle_inf (hSupY.2.1 _ hInfY.1 hmemY)
    exact (def8 hp).mpr ⟨hYU, hP.2.1 _ _ _ hp hSupN.1 hSupY.1 hSlim hlim_le⟩
  · -- (DIVERGENCE)
    intro X hX p hp hXU hnotC
    have hnotLe : ¬ (p ≤[L] limInf X) := fun hle => hnotC ((def8 hp).mpr ⟨hXU, hle⟩)
    have hSupX := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs X)).1
    have hex_y : ∃ y, y ∈ L.carrier ∧ WAYBEL_3.isWayBelow L y p ∧ ¬ (y ≤[L] limInf X) :=
      Classical.byContradiction fun hno => hnotLe
        (WAYBEL_5.th17 hP hCont hp hSupX.1 fun y hyL hyp => Classical.byContradiction fun hny => hno ⟨y, hyL, hyp, hny⟩)
    obtain ⟨y, hyL, hyp, hynot⟩ := hex_y
    let C := AXIOMS.sep X.carrier (fun k => ¬ (y ≤[L] FUNCT_1.apply X.mapping k))
    have hCsub : C ⊆ X.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hcof : ∀ j, j ∈ X.carrier → ∃ k, k ∈ C ∧ j ≤[X.toRelStr] k := fun j hj =>
      Classical.byContradiction fun hno => by
        have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet X j)).2
        have hyle : y ≤[L] YELLOW_0.inf (tailSet X j) L := by
          apply hInf.2.2.1 y hyL
          intro z _ hzT
          obtain ⟨k, hk, hjk, rfl⟩ := (mem_tailSet_iff hLne).mp hzT
          exact Classical.byContradiction fun hny => hno ⟨k, (AXIOMS.sep_iff _ _ k).mpr ⟨hk, hny⟩, hjk⟩
        exact hynot (hP.2.1 _ _ _ hyL hInf.1 hSupX.1 hyle
          (hSupX.2.1 _ hInf.1 ((mem_tailInfs_iff hP hc).mpr ⟨j, hj, rfl⟩)))
    let Y : WAYBEL_0.NetStr L.toOneSorted :=
      { toRelStr := YELLOW_0.subrelstr X.toRelStr C
        mapping := RELAT_1.restrict X.mapping C
        mapping_fn :=
          ⟨⟨FUNCT_1.restrict_isFunction X.mapping_fn.1.1, fun q hq => by
            obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation X.mapping C) q hq
            have ⟨haC, hqX⟩ := (RELAT_1.def11 X.mapping C a b).mp hq
            exact ZFMISC_1.th87.mpr ⟨haC, (ZFMISC_1.th87.mp (X.mapping_fn.1.2 _ hqX)).2⟩⟩,
           fun _ => by
            rw [RELAT_1.th61, X.mapping_fn.2.1 hLne]
            apply TARSKI.extensionality; intro z; rw [mem_binter_iff]; exact ⟨fun h => h.2, fun h => ⟨hCsub z h, h⟩⟩,
           fun h0 => absurd h0 hLne⟩ }
    have hYle : ∀ a b, a ∈ C → b ∈ C → (a ≤[Y.toRelStr] b ↔ a ≤[X.toRelStr] b) := fun a b ha hb => by
      change TARSKI.pair a b ∈ X.InternalRel ∩ ZFMISC_1.product C C ↔ _
      rw [mem_binter_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩
    have hYnet : WAYBEL_0.isNet Y :=
      ⟨fun a b c ha hb hc' hab hbc =>
        (hYle a c ha hc').mpr (hX.1 a b c (hCsub a ha) (hCsub b hb) (hCsub c hc')
          ((hYle a b ha hb).mp hab) ((hYle b c hb hc').mp hbc)),
       fun a b ha hb _ _ => by
        obtain ⟨i0, hi0, _, hai0, hbi0⟩ := hX.2.1 a b (hCsub a ha) (hCsub b hb) (hCsub a ha) (hCsub b hb)
        obtain ⟨k, hkC, hi0k⟩ := hcof i0 hi0
        exact ⟨k, hkC, hkC, (hYle a k ha hkC).mpr (hX.1 a i0 k (hCsub a ha) hi0 (hCsub k hkC) hai0 hi0k),
          (hYle b k hb hkC).mpr (hX.1 b i0 k (hCsub b hb) hi0 (hCsub k hkC) hbi0 hi0k)⟩,
       fun h0 => by
        rw [STRUCT_0.isEmpty] at h0; change C = ∅ at h0
        obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hX.2.2
        obtain ⟨k, hkC, _⟩ := hcof i0 hi0
        rw [h0] at hkC; exact not_mem_empty k hkC⟩
    have hYX : YELLOW_6.isSubnet Y X := by
      have hinc : FUNCT_2.isFunctionOf (RELAT_1.id C) C X.carrier :=
        ⟨⟨FUNCT_1.id_isFunction C, fun q hq => by
          obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation C) q hq
          have ⟨ha, hab⟩ := (RELAT_1.def10 C a b).mp hq
          exact ZFMISC_1.th87.mpr ⟨ha, hCsub b (hab ▸ ha)⟩⟩,
         fun _ => RELAT_1.id_dom C, fun h0 => absurd h0 hX.2.2⟩
      refine ⟨hYnet, hX, RELAT_1.id C, hinc, ?_, fun m hm => ?_⟩
      · apply TARSKI.extensionality; intro q
        constructor
        · intro hq
          obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation X.mapping C) q hq
          have ⟨haC, hqX⟩ := (RELAT_1.def11 X.mapping C a b).mp hq
          exact (RELAT_1.def8 _ _ a b).mpr ⟨a, (RELAT_1.def10 C a a).mpr ⟨haC, rfl⟩, hqX⟩
        · intro hq
          obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) q hq
          obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hq
          have ⟨haC, hac⟩ := (RELAT_1.def10 C a c).mp h1; subst hac
          exact (RELAT_1.def11 X.mapping C a b).mpr ⟨haC, h2⟩
      · obtain ⟨k, hkC, hmk⟩ := hcof m hm
        refine ⟨k, hkC, fun q hq hkq => ?_⟩
        have hqC : q ∈ C := hq
        rw [FUNCT_1.th18 hqC]
        exact hX.1 m k q hm (hCsub k hkC) (hCsub q hq) hmk ((hYle k q hkC hq).mp hkq)
    have hYU : YELLOW_6.encodeNetStr Y ∈ YELLOW_6.NetUniv L.toOneSorted := by
      rcases (YELLOW_6.def11 hEx).mp hXU with ⟨X', _, hXeq, hX'car⟩
      have hXcar : X.carrier ∈ YELLOW_6.theUniverseOf L.carrier := (YELLOW_6.encodeNetStr_inj hXeq).1 ▸ hX'car
      have hU := YELLOW_6.theUniverseOf_isUniverse hEx
      have hCcar : C ∈ YELLOW_6.theUniverseOf L.carrier :=
        hU.1.1 _ (hU.1.2.2.1 _ hXcar) C (mem_bool_iff.mpr hCsub)
      exact (YELLOW_6.def11 hEx).mpr ⟨Y, hYnet, rfl, hCcar⟩
    refine ⟨Y, hYX, hYU, fun ⟨Z, hZY, hZp⟩ => ?_⟩
    have hSlimZ : isSLimitOf p Z := ((def8 hp).mp hZp).2
    have ⟨hTIne, hTIdir⟩ := th30 hLne hP hc hZY.1
    have hTIsub : tailInfs Z ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    obtain ⟨d, hdL, hdTI, hyd⟩ := (WAYBEL_4.th53 hLat hc hCont hyL hp).mp hyp (tailInfs Z) hTIsub hTIne hTIdir hSlimZ
    obtain ⟨j, hjZ, rfl⟩ := (mem_tailInfs_iff hP hc).mp hdTI
    obtain ⟨k, hkZ, _, hjk, _⟩ := hZY.1.2.1 j j hjZ hjZ hjZ hjZ
    have hInfZ := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Z j)).2
    have hZkL := fun_apply_mem Z.mapping_fn hLne hkZ
    have hy_le_Zk : y ≤[L] FUNCT_1.apply Z.mapping k :=
      hP.2.1 _ _ _ hyL hdL hZkL (WAYBEL_3.th1 hP.1 hP.2.2 hdL hyd)
        (hInfZ.2.1 _ hZkL ((mem_tailSet_iff hLne).mpr ⟨k, hkZ, hjk, rfl⟩))
    rcases hZY with ⟨_, _, g, hg, hZmap, _⟩
    have hgkC : FUNCT_1.apply g k ∈ C := fun_apply_mem hg hYnet.2.2 hkZ
    have hZeq : FUNCT_1.apply Z.mapping k = FUNCT_1.apply X.mapping (FUNCT_1.apply g k) := by
      rw [hZmap, FUNCT_1.th13 hg.1.1.2 Y.mapping_fn.1.1.2 ((hg.2.1 hYnet.2.2).symm ▸ hkZ)]
      exact FUNCT_1.th49 X.mapping_fn.1.1.2 hgkC
    rw [hZeq] at hy_le_Zk
    exact ((AXIOMS.sep_iff _ _ _).mp hgkC).2 hy_le_Zk
  · -- (ITERATED_LIMITS)
    intro X hX p hp hXp J hJ hJlim
    have ⟨hXU, hSlimX⟩ := (def8 hp).mp hXp
    have hJU : ∀ i, i ∈ X.carrier → FUNCT_1.apply J i ∈ YELLOW_6.NetUniv L.toOneSorted := fun i hi =>
      (ZFMISC_1.th87.mp (ScottConvergence_isConvergenceClass L _ (hJlim i hi))).1
    have hItU : YELLOW_6.encodeNetStr (YELLOW_6.Iterated X J hLne hJ) ∈ YELLOW_6.NetUniv L.toOneSorted :=
      YELLOW_6.th25 hEx hLne hX hJ hXU hJU
    have hSupIt := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs (YELLOW_6.Iterated X J hLne hJ))).1
    apply (def8 hp).mpr ⟨hItU, ?_⟩
    apply WAYBEL_5.th17 hP hCont hp hSupIt.1
    intro y hyL hyp
    -- y << p ≤ limInf X = sup (tailInfs X), so ∃ j0 ∈ X, y << inf (tailSet X j0)
    have ⟨hTIne, hTIdir⟩ := th30 hLne hP hc hX
    have hTIsub : tailInfs X ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    obtain ⟨d0, hd0L, hd0TI, hyd0⟩ :=
      (WAYBEL_4.th53 hLat hc hCont hyL hp).mp hyp (tailInfs X) hTIsub hTIne hTIdir hSlimX
    obtain ⟨j0, hj0, rfl⟩ := (mem_tailInfs_iff hP hc).mp hd0TI
    -- For every i ∈ X, pick ki ∈ (J i).carrier such that if j0 ≤ i then y ≤ inf (tailSet (J i) ki)
    have hC := PRALG_1.def13 hJ.1 (YELLOW_6.isNetSet_isOneSortedYielding hJ)
    have hPick : ∀ i, ∃ k, (i ∈ X.carrier → ∃ Ni : WAYBEL_0.NetStr L.toOneSorted,
        YELLOW_6.encodeNetStr Ni = FUNCT_1.apply J i ∧ k ∈ Ni.carrier ∧
        (j0 ≤[X.toRelStr] i → y ≤[L] YELLOW_0.inf (tailSet Ni k) L)) := fun i =>
      Classical.byCases
        (fun hi : i ∈ X.carrier => by
          obtain ⟨Ni, hNinet, hNiEq⟩ := (YELLOW_6.th24 hJ.1).mp hJ i hi
          exact Classical.byCases
            (fun hj0i : j0 ≤[X.toRelStr] i => by
              have hXiL := fun_apply_mem X.mapping_fn hLne hi
              have hInf0 := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet X j0)).2
              have hd0_le_Xi : YELLOW_0.inf (tailSet X j0) L ≤[L] FUNCT_1.apply X.mapping i :=
                hInf0.2.1 _ hXiL ((mem_tailSet_iff hLne).mpr ⟨i, hi, hj0i, rfl⟩)
              have hy_wb_Xi : WAYBEL_3.isWayBelow L y (FUNCT_1.apply X.mapping i) :=
                WAYBEL_3.th2 hP.2.1 hyL hyL hd0L hXiL (hP.1 y hyL) hyd0 hd0_le_Xi
              have hmem := hJlim i hi
              rw [← hNiEq] at hmem
              have hSlimNi : isSLimitOf (FUNCT_1.apply X.mapping i) Ni := ((def8 hXiL).mp hmem).2
              have ⟨hNiTIne, hNiTIdir⟩ := th30 hLne hP hc hNinet
              have hNiTIsub : tailInfs Ni ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
              obtain ⟨di, hdiL, hdiTI, hydi⟩ :=
                (WAYBEL_4.th53 hLat hc hCont hyL hXiL).mp hy_wb_Xi (tailInfs Ni) hNiTIsub hNiTIne hNiTIdir hSlimNi
              obtain ⟨ki, hki, rfl⟩ := (mem_tailInfs_iff hP hc).mp hdiTI
              exact ⟨ki, fun _ => ⟨Ni, hNiEq, hki, fun _ => WAYBEL_3.th1 hP.1 hP.2.2 hdiL hydi⟩⟩)
            (fun hnotle : ¬ (j0 ≤[X.toRelStr] i) => by
              obtain ⟨ki, hki⟩ := XBOOLE_0.th7 hNinet.2.2
              exact ⟨ki, fun _ => ⟨Ni, hNiEq, hki, fun h => absurd h hnotle⟩⟩))
        (fun hni => ⟨∅, fun hi => absurd hi hni⟩)
    let f := YELLOW_6.mkFunc X.carrier (fun i => Classical.choose (hPick i))
    have hf_mem : f ∈ (YELLOW_6.productNetSet X.carrier J).carrier := by
      rw [YELLOW_6.productNetSet_carrier hJ]
      refine (CARD_3.def5 hC.1.1 f).mpr ⟨f, (YELLOW_6.mkFunc_spec X.carrier _).1, rfl,
        (YELLOW_6.mkFunc_spec X.carrier _).2.1.trans hC.1.2.symm, fun i hi => ?_⟩
      have hiX : i ∈ X.carrier := hC.1.2 ▸ hi
      rw [(YELLOW_6.mkFunc_spec X.carrier _).2.2 i hiX]
      obtain ⟨Ni, hNiEq, hki, _⟩ := Classical.choose_spec (hPick i) hiX
      rw [YELLOW_6.th2 hJ.1 (YELLOW_6.isNetSet_isOneSortedYielding hJ) hiX hNiEq.symm]; exact hki
    let It := YELLOW_6.Iterated X J hLne hJ
    have hp0 : TARSKI.pair j0 f ∈ It.carrier := ZFMISC_1.th87.mpr ⟨hj0, hf_mem⟩
    have hInfIt := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet It (TARSKI.pair j0 f))).2
    have hyle : y ≤[L] YELLOW_0.inf (tailSet It (TARSKI.pair j0 f)) L := by
      apply hInfIt.2.2.1 y hyL
      intro z _ hzT
      obtain ⟨q, hqIt, hp0q, rfl⟩ := (mem_tailSet_iff hLne).mp hzT
      obtain ⟨i, g, hiX, hg, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hqIt
      have ⟨hj0i, hfg⟩ := YELLOW_3.th11.mpr hp0q
      obtain ⟨Ni, hNiEq, hki, hy_le_inf⟩ := Classical.choose_spec (hPick i) hiX
      have hy_inf := hy_le_inf hj0i
      -- From hfg : f ≤[productNetSet X J] g, get f.i ≤[Ni] g.i
      rcases (YELLOW_1.def4 hf_mem hg).mp hfg with ⟨f', g', _, _, hf'eq, hg'eq, hcoord⟩
      rw [hf'eq, hg'eq] at hcoord
      rcases hcoord i hiX with ⟨Ri, hRi, hfiRi, hgiRi, hleRi⟩
      have hRN := YELLOW_6.netSetRelStrs_apply hiX hNiEq
      have hReq : Ri.carrier = Ni.carrier ∧ Ri.InternalRel = Ni.InternalRel := XTUPLE_0.th1 (hRi.symm.trans hRN)
      have hfi_eq : FUNCT_1.apply f i = Classical.choose (hPick i) := (YELLOW_6.mkFunc_spec X.carrier _).2.2 i hiX
      have hki_le_gi : Classical.choose (hPick i) ≤[Ni.toRelStr] FUNCT_1.apply g i := by
        rw [← hfi_eq]; change TARSKI.pair _ _ ∈ Ni.InternalRel; rw [← hReq.2]; exact hleRi
      have hgiNi : FUNCT_1.apply g i ∈ Ni.carrier := hReq.1 ▸ hgiRi
      have hItVal : FUNCT_1.apply It.mapping (TARSKI.pair i g) = FUNCT_1.apply Ni.mapping (FUNCT_1.apply g i) :=
        YELLOW_6.th27 hLne hJ hiX hg hNiEq
      rw [hItVal]
      have hInfNi := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet Ni (Classical.choose (hPick i)))).2
      have hNigiL := fun_apply_mem Ni.mapping_fn hLne hgiNi
      exact hP.2.1 _ _ _ hyL hInfNi.1 hNigiL hy_inf
        (hInfNi.2.1 _ hNigiL ((mem_tailSet_iff hLne).mpr ⟨FUNCT_1.apply g i, hgiNi, hki_le_gi, rfl⟩))
    exact hP.2.1 _ _ _ hyL hInfIt.1 hSupIt.1 hyle
      (hSupIt.2.1 _ hInfIt.1 ((mem_tailInfs_iff hP hc).mpr ⟨TARSKI.pair j0 f, hp0, rfl⟩))

/-- WAYBEL11:38 (Corollary to Proposition 1.6): In a continuous complete Scott TopLattice T,
for N ∈ NetUniv T, x is an S-limit of N iff x ∈ Lim N. -/
theorem th38 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hSc : isScott T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier)
    {N : WAYBEL_0.NetStr T.toRelStr.toOneSorted}
    (hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv T.toRelStr.toOneSorted) :
    isSLimitOf x N ↔ x ∈ YELLOW_6.Lim (T := T.toTopStruct) N := by
  have hTopEq := th32 hEx hTne hLat.2.2 hc hSc
  have hConvEq : YELLOW_6.Convergence T.toTopStruct = ScottConvergence T.toRelStr := by
    rw [hTopEq]
    exact (YELLOW_6.th44 hEx hTne (ScottConvergence_isConvergenceClass T.toRelStr)).mpr
      (ScottConvergence_isTopological hEx hTne hLat hc hCont)
  have h1 := YELLOW_6.def19 (T := T.toTopStruct) (N := N) hEx hx
  have h2 := def8 (R := T.toRelStr) (N := N) hx
  rw [hConvEq] at h1
  constructor
  · intro hSlim; exact (h1.mp (h2.mpr ⟨hNU, hSlim⟩)).2
  · intro hxLim; exact (h2.mp (h1.mpr ⟨hNU, hxLim⟩)).2

/-- WAYBEL11:39 (Lemma 1.7): If Scott-Convergence L satisfies (ITERATED_LIMITS), then L is continuous. -/
theorem th39 {L : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hItLim : YELLOW_6.isIteratedLimits L.toOneSorted hLne (ScottConvergence L)) :
    WAYBEL_3.isContinuous L := by
  have hP := hLat.2.2
  have hlb : YELLOW_0.isLowerBounded L :=
    ⟨YELLOW_0.inf L.carrier L, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr (fun D _ _ _ => (YELLOW_0.th17 hc hP.2.2 D).1)
  apply WAYBEL_3.reg_continuous_of_approx ⟨hLat.2.1, hP⟩ hlb hup
  -- Prove isSatisfyingAxiomOfApproximation: ∀ x ∈ L, x = sup (waybelow L x) L
  intro x hx
  -- Let I = { D ⊆ L | D ≠ ∅ ∧ isDirected L D ∧ x ≤ sup D L }
  let I := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun D => D ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L D ∧ x ≤[L] YELLOW_0.sup D L)
  have hSx_mem : TARSKI.singleton x ∈ I := by
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun z hz => mem_singleton_iff.mp hz ▸ hx),
      fun h0 => not_mem_empty x (h0 ▸ mem_singleton_iff.mpr rfl),
      fun a b _ _ ha hb => ⟨x, hx, mem_singleton_iff.mpr rfl,
        (mem_singleton_iff.mp ha).symm ▸ hP.1 x hx, (mem_singleton_iff.mp hb).symm ▸ hP.1 x hx⟩, ?_⟩
    have hSup := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (TARSKI.singleton x)).1
    exact hSup.2.1 x hx (mem_singleton_iff.mpr rfl)
  have hIne : I ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hSx_mem)
  -- Net X on I with indiscrete relation I × I and mapping D ↦ sup D L
  let Xmap := WAYBEL_2.mkFunc I L.carrier (fun D => YELLOW_0.sup D L)
  have hXmem : ∀ D, D ∈ I → YELLOW_0.sup D L ∈ L.carrier := fun D _ =>
    (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1).1
  have hXfn : FUNCT_2.isFunctionOf Xmap I L.carrier := WAYBEL_2.mkFunc_isFunctionOf hXmem
  let X : WAYBEL_0.NetStr L.toOneSorted :=
    { carrier := I
      InternalRel := ZFMISC_1.product I I
      internalRel_rel := fun _ h => h
      mapping := Xmap
      mapping_fn := hXfn }
  have hXnet : WAYBEL_0.isNet X :=
    ⟨fun _ _ _ ha _ hc' _ _ => ZFMISC_1.th87.mpr ⟨ha, hc'⟩,
     fun _ _ ha hb _ _ => ⟨TARSKI.singleton x, hSx_mem, hSx_mem,
       ZFMISC_1.th87.mpr ⟨ha, hSx_mem⟩, ZFMISC_1.th87.mpr ⟨hb, hSx_mem⟩⟩,
     fun h0 => hIne h0⟩
  have hXU : YELLOW_6.encodeNetStr X ∈ YELLOW_6.NetUniv L.toOneSorted := by
    apply (YELLOW_6.def11 hEx).mpr
    refine ⟨X, hXnet, rfl, ?_⟩
    have hU := YELLOW_6.theUniverseOf_isUniverse hEx
    have hLcar : L.carrier ∈ YELLOW_6.theUniverseOf L.carrier := subset_theUniverseOf hEx (fun _ h => h)
    have hBool : ZFMISC_1.bool L.carrier ∈ YELLOW_6.theUniverseOf L.carrier := hU.1.2.2.1 _ hLcar
    exact hU.1.1 _ (hU.1.2.2.1 _ hBool) I (mem_bool_iff.mpr (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1))
  have hSlimX : isSLimitOf x X := by
    have hSupTI := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs X)).1
    have hInf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet X (TARSKI.singleton x))).2
    have hx_inf : x ≤[L] YELLOW_0.inf (tailSet X (TARSKI.singleton x)) L := by
      apply hInf.2.2.1 x hx
      intro z _ hzT
      obtain ⟨D, hDI, _, rfl⟩ := (mem_tailSet_iff hLne).mp hzT
      have hXD : FUNCT_1.apply X.mapping D = YELLOW_0.sup D L := WAYBEL_2.mkFunc_apply hXmem hDI
      rw [hXD]; exact ((AXIOMS.sep_iff _ _ D).mp hDI).2.2.2
    exact hP.2.1 _ _ _ hx hInf.1 hSupTI.1 hx_inf
      (hSupTI.2.1 _ hInf.1 ((mem_tailInfs_iff hP hc).mpr ⟨TARSKI.singleton x, hSx_mem, rfl⟩))
  -- For each D ∈ I, build the directed monotone net ND = Net-Str(D, id D)
  have hIdFn : ∀ D, D ⊆ L.carrier → FUNCT_2.isFunctionOf (RELAT_1.id D) D L.carrier := fun D hDsub =>
    ⟨⟨FUNCT_1.id_isFunction D, fun p hp => by
      obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation D) p hp
      have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hp
      exact ZFMISC_1.th87.mpr ⟨ha, hDsub b (hab ▸ ha)⟩⟩,
     fun _ => RELAT_1.id_dom D, fun h0 => absurd h0 hLne⟩
  let J := YELLOW_6.mkFunc I (fun D =>
    @dite _ (D ⊆ L.carrier) (Classical.propDecidable _)
      (fun hD => YELLOW_6.encodeNetStr (netStrOf (R := L) D (RELAT_1.id D) (hIdFn D hD)))
      (fun _ => ∅))
  have hJ : YELLOW_6.isNetSet I L.toOneSorted J :=
    (YELLOW_6.th24 ⟨(YELLOW_6.mkFunc_spec I _).1, (YELLOW_6.mkFunc_spec I _).2.1⟩).mpr fun D hDI => by
      have hDsub : D ⊆ L.carrier := mem_bool_iff.mp ((AXIOMS.sep_iff _ _ D).mp hDI).1
      have ⟨hDne, hDdir, _⟩ := ((AXIOMS.sep_iff _ _ D).mp hDI).2
      rw [(YELLOW_6.mkFunc_spec I _).2.2 D hDI, dite_eq_left hDsub]
      exact ⟨netStrOf (R := L) D (RELAT_1.id D) (hIdFn D hDsub),
        th20 hLne hP.2.1 hDne (hIdFn D hDsub) ((RELAT_1.id_rng D).symm ▸ hDdir), rfl⟩
  have hJlim : ∀ D, D ∈ I → TARSKI.pair (FUNCT_1.apply J D) (WAYBEL_0.netApply X D) ∈ ScottConvergence L := fun D hDI => by
    have hDsub : D ⊆ L.carrier := mem_bool_iff.mp ((AXIOMS.sep_iff _ _ D).mp hDI).1
    have ⟨hDne, hDdir, _⟩ := ((AXIOMS.sep_iff _ _ D).mp hDI).2
    let ND := netStrOf (R := L) D (RELAT_1.id D) (hIdFn D hDsub)
    have hNDnet : WAYBEL_0.isNet ND := th20 hLne hP.2.1 hDne (hIdFn D hDsub) ((RELAT_1.id_rng D).symm ▸ hDdir)
    have ⟨hNDref, _, hNDmon⟩ := th21 hP.1 hP.2.1 hLne (hIdFn D hDsub)
    have hNDU : YELLOW_6.encodeNetStr ND ∈ YELLOW_6.NetUniv L.toOneSorted :=
      (YELLOW_6.def11 hEx).mpr ⟨ND, hNDnet, rfl, subset_theUniverseOf hEx hDsub⟩
    have hXD : WAYBEL_0.netApply X D = YELLOW_0.sup D L := WAYBEL_2.mkFunc_apply hXmem hDI
    have hLimND : limInf ND = YELLOW_0.sup D L := by
      rw [th22 hLne hP hc hNDref hNDmon]; change YELLOW_0.sup (RELAT_1.rng (RELAT_1.id D)) L = _; rw [RELAT_1.id_rng D]
    rw [(YELLOW_6.mkFunc_spec I _).2.2 D hDI, dite_eq_left hDsub, hXD]
    exact (def8 (hXmem D hDI)).mpr ⟨hNDU, by rw [isSLimitOf, hLimND]; exact hP.1 _ (hXmem D hDI)⟩
  have hItLimRes := hItLim X hXnet x hx ((def8 hx).mpr ⟨hXU, hSlimX⟩) J hJ hJlim
  have hSlimIt : isSLimitOf x (YELLOW_6.Iterated X J hLne hJ) := ((def8 hx).mp hItLimRes).2
  -- Show every y ∈ tailInfs (Iterated X J) satisfies y ≪ x
  let It := YELLOW_6.Iterated X J hLne hJ
  have hTI_sub_wb : tailInfs It ⊆ WAYBEL_3.waybelow L x := by
    intro y hyTI
    obtain ⟨q, hqIt, rfl⟩ := (mem_tailInfs_iff hP hc).mp hyTI
    obtain ⟨D0, f, hD0I, hf, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hqIt
    have hInfQ := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (tailSet It (TARSKI.pair D0 f))).2
    apply (WAYBEL_3.th7 hInfQ.1).mpr
    intro D hDsub hDne hDdir hxD
    have hDI : D ∈ I := (AXIOMS.sep_iff _ _ D).mpr ⟨mem_bool_iff.mpr hDsub, hDne, hDdir, hxD⟩
    let ND := netStrOf (R := L) D (RELAT_1.id D) (hIdFn D hDsub)
    have hJDeq : YELLOW_6.encodeNetStr ND = FUNCT_1.apply J D := by
      rw [(YELLOW_6.mkFunc_spec I _).2.2 D hDI, dite_eq_left hDsub]
    have hC := PRALG_1.def13 hJ.1 (YELLOW_6.isNetSet_isOneSortedYielding hJ)
    have hf' : f ∈ CARD_3.product (PRALG_1.Carrier I J) := YELLOW_6.productNetSet_carrier hJ ▸ hf
    rcases (CARD_3.def5 hC.1.1 f).mp hf' with ⟨_, hf_fn, rfl, _, hfval⟩
    have hfD_mem : FUNCT_1.apply f D ∈ D := by
      have h1 := hfval D (hC.1.2.symm ▸ hDI)
      rw [YELLOW_6.th2 hJ.1 (YELLOW_6.isNetSet_isOneSortedYielding hJ) hDI hJDeq.symm] at h1
      exact h1
    -- (D0, f) ≤ (D, f) in It
    have hle_It : TARSKI.pair D0 f ≤[It.toRelStr] TARSKI.pair D f := by
      apply YELLOW_3.th11.mp
      refine ⟨ZFMISC_1.th87.mpr ⟨hD0I, hDI⟩, ?_⟩
      -- f ≤ f in productNetSet I J since every J(D') = Net-Str(D', id D') is reflexive
      refine (YELLOW_1.def4 hf hf).mpr ⟨f, f, hf_fn, hf_fn, rfl, rfl, fun D' hD'I => ?_⟩
      have hD'sub : D' ⊆ L.carrier := mem_bool_iff.mp ((AXIOMS.sep_iff _ _ D').mp hD'I).1
      let ND' := netStrOf (R := L) D' (RELAT_1.id D') (hIdFn D' hD'sub)
      have hJD'eq : YELLOW_6.encodeNetStr ND' = FUNCT_1.apply J D' := by
        rw [(YELLOW_6.mkFunc_spec I _).2.2 D' hD'I, dite_eq_left hD'sub]
      have hfD' : FUNCT_1.apply f D' ∈ ND'.carrier := by
        have h1 := hfval D' (hC.1.2.symm ▸ hD'I)
        rw [YELLOW_6.th2 hJ.1 (YELLOW_6.isNetSet_isOneSortedYielding hJ) hD'I hJD'eq.symm] at h1
        exact h1
      exact ⟨ND'.toRelStr, YELLOW_6.netSetRelStrs_apply hD'I hJD'eq, hfD', hfD',
        (th21 hP.1 hP.2.1 hLne (hIdFn D' hD'sub)).1 _ hfD'⟩
    have hItDf : FUNCT_1.apply It.mapping (TARSKI.pair D f) = FUNCT_1.apply f D := by
      have h1 := YELLOW_6.th27 hLne hJ hDI hf hJDeq
      exact h1.trans (FUNCT_1.th18 hfD_mem)
    have hfD_tail : FUNCT_1.apply f D ∈ tailSet It (TARSKI.pair D0 f) :=
      (mem_tailSet_iff hLne).mpr ⟨TARSKI.pair D f, ZFMISC_1.th87.mpr ⟨hDI, hf⟩, hle_It, hItDf⟩
    exact ⟨FUNCT_1.apply f D, hDsub _ hfD_mem, hfD_mem, hInfQ.2.1 _ (hDsub _ hfD_mem) hfD_tail⟩
  -- Hence x ≤ limInf It = sup (tailInfs It) ≤ sup (waybelow L x) ≤ x
  have hSupWB := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (WAYBEL_3.waybelow L x)).1
  have hSupTI := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (tailInfs It)).1
  have h1 : limInf It ≤[L] YELLOW_0.sup (WAYBEL_3.waybelow L x) L :=
    hSupTI.2.2.1 _ hSupWB.1 (fun y hyL hyTI => hSupWB.2.1 y hyL (hTI_sub_wb y hyTI))
  have h2 : YELLOW_0.sup (WAYBEL_3.waybelow L x) L ≤[L] x :=
    hSupWB.2.2.1 x hx (fun y hyL hyWB => WAYBEL_3.th1 hP.1 hP.2.2 hx ((WAYBEL_3.th7 hyL).mp hyWB))
  exact hP.2.2 x _ hx hSupWB.1 (hP.2.1 _ _ _ hx hSupTI.1 hSupWB.1 hSlimIt h1) h2

/-- WAYBEL11:40 (Theorem 1.8): For a complete Scott TopLattice T,
T is continuous iff Convergence T = Scott-Convergence T. -/
theorem th40 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hSc : isScott T) :
    WAYBEL_3.isContinuous T.toRelStr ↔ YELLOW_6.Convergence T.toTopStruct = ScottConvergence T.toRelStr := by
  have hTopEq := th32 hEx hTne hLat.2.2 hc hSc
  constructor
  · intro hCont
    rw [hTopEq]
    exact (YELLOW_6.th44 hEx hTne (ScottConvergence_isConvergenceClass T.toRelStr)).mpr
      (ScottConvergence_isTopological hEx hTne hLat hc hCont)
  · intro hConvEq
    have hTopSpace : PRE_TOPC.isTopSpace T.toTopStruct := by
      rw [hTopEq]; exact YELLOW_6.ConvergenceSpace_isTopSpace hTne
    have hTopConv := YELLOW_6.Convergence_isTopological hEx hTopSpace hTne
    rw [hConvEq] at hTopConv
    exact th39 hEx hTne hLat hc hTopConv.2.2.2

/-- WAYBEL11:41 (Remark 1.9): If S is upper and Open (∀ x ∈ S, ∃ y ∈ S, y ≪ x), then S is open. -/
theorem th41 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (_hc : LATTICE3.isCompletePoset T.toRelStr) (hSc : isScott T) {S : TarskiSet.{u}}
    (hSsub : S ⊆ T.carrier) (hSup : WAYBEL_0.isUpper T.toRelStr S)
    (hOpen : ∀ x, x ∈ S → ∃ y, y ∈ S ∧ WAYBEL_3.isWayBelow T.toRelStr y x) :
    PRE_TOPC.isOpen T.toTopStruct S := by
  apply (hSc S hSsub).mpr
  refine ⟨fun D hDsub hDne hDdir hsupS => ?_, hSup⟩
  obtain ⟨y, hyS, hyx⟩ := hOpen _ hsupS
  obtain ⟨d, hdT, hdD, hyd⟩ := hyx D hDsub hDne hDdir (hP.1 _ (hSsub _ hsupS))
  exact (XBOOLE_0.th3 D S).mpr ⟨d, hdD, hSup y d (hSsub y hyS) hdT hyS hyd⟩

/-- WAYBEL11:42: If S is upper and x ∈ S, then uparrow x ⊆ S. -/
theorem th42 {L : ORDERS_2.RelStr.{u}} {S x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hSup : WAYBEL_0.isUpper L S) (hxS : x ∈ S) :
    WAYBEL_0.uparrowPt L x ⊆ S := fun y hy => by
  have hyL : y ∈ L.carrier := ((AXIOMS.sep_iff _ _ y).mp hy).1
  exact hSup x y hx hyL hxS ((WAYBEL_0.th18 hx hyL).mp hy)

/-- WAYBEL11:43: In a continuous complete Scott TopLattice, if S is open and p ∈ S, then ∃ q ∈ S, q ≪ p. -/
theorem th43 {L : WAYBEL_9.TopRelStr.{u}} (_hP : ORDERS_2.isPoset L.toRelStr)
    (hCont : WAYBEL_3.isContinuous L.toRelStr) (hSc : isScott L)
    {p S : TarskiSet.{u}} (hp : p ∈ L.carrier) (hSsub : S ⊆ L.carrier)
    (hSop : PRE_TOPC.isOpen L.toTopStruct S) (hpS : p ∈ S) :
    ∃ q, q ∈ L.carrier ∧ q ∈ S ∧ WAYBEL_3.isWayBelow L.toRelStr q p := by
  have hInacc := ((hSc S hSsub).mp hSop).1
  have ⟨hWBne, hWBdir⟩ := hCont.1 p hp
  have hWBsub := WAYBEL_3.waybelow_sub L.toRelStr p
  have hsupEq : YELLOW_0.sup (WAYBEL_3.waybelow L.toRelStr p) L.toRelStr = p := (hCont.2.2 p hp).symm
  obtain ⟨q, hqWB, hqS⟩ := (XBOOLE_0.th3 _ S).mp (hInacc _ hWBsub hWBne hWBdir (hsupEq.symm ▸ hpS))
  exact ⟨q, hWBsub q hqWB, hqS, (WAYBEL_3.th7 (hWBsub q hqWB)).mp hqWB⟩

/-- WAYBEL11:44 (Proposition 1.10(i)): { wayabove q | q ≪ p } is a neighborhood basis at p. -/
theorem th44 {L : WAYBEL_9.TopRelStr.{u}} (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hCont : WAYBEL_3.isContinuous L.toRelStr)
    (hSc : isScott L) {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    let B := AXIOMS.sep (ZFMISC_1.bool L.carrier)
      (fun U => ∃ q, q ∈ L.carrier ∧ WAYBEL_3.isWayBelow L.toRelStr q p ∧ U = WAYBEL_3.wayabove L.toRelStr q)
    (∀ U, U ∈ B → PRE_TOPC.isOpen L.toTopStruct U ∧ p ∈ U) ∧
      (∀ O, O ⊆ L.carrier → PRE_TOPC.isOpen L.toTopStruct O → p ∈ O → ∃ U, U ∈ B ∧ U ⊆ O) := by
  intro B
  have hP := hLat.2.2
  refine ⟨fun U hUB => ?_, fun O hOsub hOop hpO => ?_⟩
  · obtain ⟨q, hqL, hqp, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUB).2
    exact ⟨th36 hLat hc hCont hSc hqL, (WAYBEL_3.th8 hp).mpr hqp⟩
  · obtain ⟨q, hqL, hqO, hqp⟩ := th43 hP hCont hSc hp hOsub hOop hpO
    have hWsub := WAYBEL_3.wayabove_sub L.toRelStr q
    refine ⟨WAYBEL_3.wayabove L.toRelStr q,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hWsub, q, hqL, hqp, rfl⟩,
      fun y hyW => ?_⟩
    have hyL := hWsub y hyW
    have hqy : q ≤[L.toRelStr] y := WAYBEL_3.th1 hP.1 hP.2.2 hyL ((WAYBEL_3.th8 hyL).mp hyW)
    exact ((hSc O hOsub).mp hOop).2 q y hqL hyL hqO hqy

/-- WAYBEL11:45: { wayabove x | x ∈ T } is a Basis of T (CANTOR_1.isBasis). -/
theorem th45 {T : WAYBEL_9.TopRelStr.{u}} (hLat : WAYBEL_0.isLATTICE T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr) (hCont : WAYBEL_3.isContinuous T.toRelStr)
    (hSc : isScott T) :
    let B := AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun U => ∃ x, x ∈ T.carrier ∧ U = WAYBEL_3.wayabove T.toRelStr x)
    CANTOR_1.isBasis T.toTopStruct B := by
  intro B
  have hP := hLat.2.2
  have hBsub : B ⊆ ZFMISC_1.bool T.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  refine ⟨hBsub, fun U hUB => ?_, fun O hOop => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUB).2
    exact th36 hLat hc hCont hSc hx
  · have hOsub : O ⊆ T.carrier := mem_bool_iff.mp (T.topology_family O hOop)
    apply (CANTOR_1.def1 hBsub).mpr
    refine ⟨AXIOMS.sep B (fun U => U ⊆ O),
      fun U hU => hBsub U ((AXIOMS.sep_iff _ _ U).mp hU).1,
      fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, ?_⟩
    apply TARSKI.extensionality; intro p
    rw [TARSKI.def4]
    constructor
    · intro hpO
      obtain ⟨q, hqT, hqO, hqp⟩ := th43 hP hCont hSc (hOsub p hpO) hOsub hOop hpO
      have hWsub := WAYBEL_3.wayabove_sub T.toRelStr q
      have hWB : WAYBEL_3.wayabove T.toRelStr q ∈ B :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hWsub, q, hqT, rfl⟩
      have hWO : WAYBEL_3.wayabove T.toRelStr q ⊆ O := fun y hyW => by
        have hyT := hWsub y hyW
        exact ((hSc O hOsub).mp hOop).2 q y hqT hyT hqO (WAYBEL_3.th1 hP.1 hP.2.2 hyT ((WAYBEL_3.th8 hyT).mp hyW))
      exact ⟨WAYBEL_3.wayabove T.toRelStr q, (WAYBEL_3.th8 (hOsub p hpO)).mpr hqp,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hWB, hWO⟩⟩
    · rintro ⟨U, hpU, hUF⟩
      exact ((AXIOMS.sep_iff _ _ U).mp hUF).2 p hpU

/-- WAYBEL11:46 (Proposition 1.10(ii)): For upper S in a continuous complete Scott TopLattice,
S is open iff ∀ x ∈ S, ∃ y ∈ S, y ≪ x. -/
theorem th46 {T : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hc : LATTICE3.isCompletePoset T.toRelStr) (hCont : WAYBEL_3.isContinuous T.toRelStr)
    (hSc : isScott T) {S : TarskiSet.{u}} (hSsub : S ⊆ T.carrier) (hSup : WAYBEL_0.isUpper T.toRelStr S) :
    PRE_TOPC.isOpen T.toTopStruct S ↔ ∀ x, x ∈ S → ∃ y, y ∈ S ∧ WAYBEL_3.isWayBelow T.toRelStr y x := by
  constructor
  · intro hSop x hxS
    obtain ⟨y, _, hyS, hyx⟩ := th43 hP hCont hSc (hSsub x hxS) hSsub hSop hxS
    exact ⟨y, hyS, hyx⟩
  · exact th41 hP hc hSc hSsub hSup

/-- WAYBEL11:47 (Proposition 1.10(iii)): In a continuous complete Scott TopLattice,
Int (uparrow p) = wayabove p. -/
theorem th47 {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hSc : isScott T) {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    TOPS_1.Int T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr p) = WAYBEL_3.wayabove T.toRelStr p := by
  have hP := hLat.2.2
  have hUsub : WAYBEL_0.uparrowPt T.toRelStr p ⊆ T.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hWsub := WAYBEL_3.wayabove_sub T.toRelStr p
  have hW_sub_U : WAYBEL_3.wayabove T.toRelStr p ⊆ WAYBEL_0.uparrowPt T.toRelStr p := fun y hyW => by
    have hyT := hWsub y hyW
    exact (WAYBEL_0.th18 hp hyT).mpr (WAYBEL_3.th1 hP.1 hP.2.2 hyT ((WAYBEL_3.th8 hyT).mp hyW))
  apply TARSKI.extensionality; intro x
  constructor
  · intro hxInt
    have hIsub := TOPS_1.Int_isSubset T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr p)
    have hIop := TOPS_1.Int_isOpen hTop (WAYBEL_0.uparrowPt T.toRelStr p)
    have hI_sub_U := TOPS_1.th16 hUsub
    obtain ⟨q, hqT, hqInt, hqx⟩ := th43 hP hCont hSc (hIsub x hxInt) hIsub hIop hxInt
    have hpq : p ≤[T.toRelStr] q := (WAYBEL_0.th18 hp hqT).mp (hI_sub_U q hqInt)
    exact (WAYBEL_3.th8 (hIsub x hxInt)).mpr
      (WAYBEL_3.th2 hP.2.1 hp hqT (hIsub x hxInt) (hIsub x hxInt) hpq hqx (hP.1 _ (hIsub x hxInt)))
  · intro hxW
    have hWop := th36 hLat hc hCont hSc hp
    have hW_eq_Int : TOPS_1.Int T.toTopStruct (WAYBEL_3.wayabove T.toRelStr p) = WAYBEL_3.wayabove T.toRelStr p :=
      (TOPS_1.th23 hTop hWsub).1 hWop
    exact TOPS_1.th19 hW_sub_U x (hW_eq_Int.symm ▸ hxW)

/-- WAYBEL11:48 (Proposition 1.10(iv)): In a continuous complete Scott TopLattice,
Int S = union { wayabove p | p ∈ T ∧ uparrow p ⊆ S }. -/
theorem th48 {T : WAYBEL_9.TopRelStr.{u}} (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hSc : isScott T) {S : TarskiSet.{u}} (hSsub : S ⊆ T.carrier) :
    TOPS_1.Int T.toTopStruct S =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier)
        (fun U => ∃ p, p ∈ T.carrier ∧ WAYBEL_0.uparrowPt T.toRelStr p ⊆ S ∧ U = WAYBEL_3.wayabove T.toRelStr p)) := by
  have hP := hLat.2.2
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def4]
  constructor
  · intro hxInt
    have hIsub := TOPS_1.Int_isSubset T.toTopStruct S
    have hIop := TOPS_1.Int_isOpen hTop S
    have hI_sub_S := TOPS_1.th16 hSsub
    obtain ⟨p, hpT, hpInt, hpx⟩ := th43 hP hCont hSc (hIsub x hxInt) hIsub hIop hxInt
    have hUp_sub_I : WAYBEL_0.uparrowPt T.toRelStr p ⊆ TOPS_1.Int T.toTopStruct S :=
      th42 hpT ((hSc _ hIsub).mp hIop).2 hpInt
    have hUp_sub_S : WAYBEL_0.uparrowPt T.toRelStr p ⊆ S := fun y hy => hI_sub_S y (hUp_sub_I y hy)
    exact ⟨WAYBEL_3.wayabove T.toRelStr p, (WAYBEL_3.th8 (hIsub x hxInt)).mpr hpx,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (WAYBEL_3.wayabove_sub T.toRelStr p), p, hpT, hUp_sub_S, rfl⟩⟩
  · rintro ⟨U, hxU, hUF⟩
    obtain ⟨p, hpT, hUpS, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUF).2
    have hxIntU : x ∈ TOPS_1.Int T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr p) := by
      rw [th47 hTop hLat hc hCont hSc hpT]; exact hxU
    exact TOPS_1.th19 hUpS x hxIntU

end WAYBEL11
