module

public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.TOPS_2

/-
Copyright (c) 1992-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# CANTOR_1 — Bases and Prebases of Topological Spaces, and the Cantor Set

1-1 Lean 4 translation of Mizar `CANTOR_1`
(Grzegorz Bancerek, 1992).

Translates all 7 definitions (`UniCl`, `isQuasiBasis`, `isBasis`,
`FinMeetCl`, `isQuasiPrebasis`, `isPrebasis`, `theCantorSet`),
registrations, and all 18 theorems (`th1`–`th18`).
-/

@[expose] public section

namespace CANTOR_1

universe u

open XBOOLE_0

/-! ## Local helpers -/

private theorem Intersect_mem_iff {X Y z : TarskiSet.{u}}
    (hY : Y ⊆ ZFMISC_1.bool X) :
    z ∈ SETFAM_1.Intersect X Y ↔ z ∈ X ∧ ∀ B, B ∈ Y → z ∈ B := by
  by_cases hE : Y = (∅ : TarskiSet.{u})
  · rw [(SETFAM_1.Intersect_spec X Y).2 hE]
    exact ⟨fun hz => ⟨hz, fun B hB => absurd (hE ▸ hB) (XBOOLE_0.empty_iff B).mp⟩, fun h => h.1⟩
  · rw [(SETFAM_1.Intersect_spec X Y).1 hE, SETFAM_1.def1 hE]
    constructor
    · intro h
      rcases XBOOLE_0.th7 hE with ⟨B0, hB0⟩
      exact ⟨(ZFMISC_1.def1 X B0).mp (hY B0 hB0) z (h B0 hB0), h⟩
    · exact fun h => h.2

private theorem Intersect_subset {X Y : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X Y ⊆ X :=
  fun _ hz => ((Intersect_mem_iff hY).mp hz).1

private theorem Intersect_union {X Y1 Y2 : TarskiSet.{u}}
    (h1 : Y1 ⊆ ZFMISC_1.bool X) (h2 : Y2 ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X (Y1 ∪ Y2) = SETFAM_1.Intersect X Y1 ∩ SETFAM_1.Intersect X Y2 := by
  have h12 : Y1 ∪ Y2 ⊆ ZFMISC_1.bool X := fun B hB =>
    ((XBOOLE_0.def3 Y1 Y2 B).mp hB).elim (h1 B) (h2 B)
  apply TARSKI.extensionality; intro z
  rw [XBOOLE_0.def4, Intersect_mem_iff h12, Intersect_mem_iff h1, Intersect_mem_iff h2]
  constructor
  · rintro ⟨hzX, hall⟩
    exact ⟨⟨hzX, fun B hB => hall B ((XBOOLE_0.def3 _ _ B).mpr (Or.inl hB))⟩,
      ⟨hzX, fun B hB => hall B ((XBOOLE_0.def3 _ _ B).mpr (Or.inr hB))⟩⟩
  · rintro ⟨⟨hzX, h1'⟩, ⟨_, h2'⟩⟩
    exact ⟨hzX, fun B hB => ((XBOOLE_0.def3 _ _ B).mp hB).elim (h1' B) (h2' B)⟩

private theorem Intersect_singleton {X B : TarskiSet.{u}} (hBX : B ⊆ X) :
    SETFAM_1.Intersect X (TARSKI.singleton B) = B := by
  have hsub : TARSKI.singleton B ⊆ ZFMISC_1.bool X := fun C hC =>
    (ZFMISC_1.def1 X C).mpr (((TARSKI.def1 B C).mp hC) ▸ hBX)
  apply TARSKI.extensionality; intro z
  rw [Intersect_mem_iff hsub]
  constructor
  · rintro ⟨_, h⟩; exact h B ((TARSKI.def1 B B).mpr rfl)
  · intro hz; exact ⟨hBX z hz, fun C hC => ((TARSKI.def1 B C).mp hC) ▸ hz⟩

/-! ## Union closure and bases (`Def1`–`Def2`, `CANTOR_1:1`–`3`) -/

/-- Mizar `CANTOR_1:def 1`: Union closure `UniCl(A)` of a subset-family `A` of `X`. -/
noncomputable def UniCl (X A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X) (fun x => ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ x = TARSKI.union Y)

theorem UniCl_isSubsetFamily (X A : TarskiSet.{u}) : UniCl X A ⊆ ZFMISC_1.bool X :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- Specification of `CANTOR_1:def 1`. -/
theorem def1 {X A x : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    x ∈ UniCl X A ↔ ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ x = TARSKI.union Y := by
  rw [UniCl, AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨Y, hYX, hYA, hx⟩ => ⟨?_, Y, hYX, hYA, hx⟩⟩
  rw [hx]
  exact (ZFMISC_1.def1 X _).mpr fun z hz => by
    rcases (TARSKI.def4 Y z).mp hz with ⟨B, hzB, hBY⟩
    exact (ZFMISC_1.def1 X B).mp (hA B (hYA B hBY)) z hzB

/-- Mizar `CANTOR_1:def 2`: `F is quasi_basis` for `X` iff `the topology of X ⊆ UniCl F`. -/
def isQuasiBasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  X.topology ⊆ UniCl X.carrier F

/-- Mizar `CANTOR_1` mode `Basis of X`: an open quasi-basis subset-family of `X`. -/
def isBasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool X.carrier ∧ TOPS_2.isOpenFamily X F ∧ isQuasiBasis X F

/-- Mizar `CANTOR_1:1`: `A ⊆ UniCl A`. -/
theorem th1 {X A : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    A ⊆ UniCl X A := by
  intro a ha
  refine (def1 hA).mpr ⟨TARSKI.singleton a, ?_, ?_, ?_⟩
  · intro b hb; rw [(TARSKI.def1 a b).mp hb]; exact hA a ha
  · intro b hb; rw [(TARSKI.def1 a b).mp hb]; exact ha
  · exact ZFMISC_1.th25.symm

/-- Mizar `CANTOR_1:3`: `the topology of S` is an open family. -/
theorem th3 (S : PRE_TOPC.TopStruct.{u}) :
    TOPS_2.isOpenFamily S S.topology :=
  fun _ h => h

/-- Mizar `CANTOR_1:2`: `the topology of S` is a `Basis` of `S`. -/
theorem th2 (S : PRE_TOPC.TopStruct.{u}) :
    isBasis S S.topology :=
  ⟨S.topology_family, th3 S, th1 S.topology_family⟩

/-! ## Finite-intersection closure (`Def3`, `CANTOR_1:4`–`15`) -/

/-- Mizar `CANTOR_1:def 3`: Finite-intersection closure `FinMeetCl(A)` of a subset-family `A` of `X`. -/
noncomputable def FinMeetCl (X A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X) (fun x =>
    ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ FINSET_1.isFinite Y ∧ x = SETFAM_1.Intersect X Y)

theorem FinMeetCl_isSubsetFamily (X A : TarskiSet.{u}) : FinMeetCl X A ⊆ ZFMISC_1.bool X :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- Specification of `CANTOR_1:def 3`. -/
theorem def3 {X A x : TarskiSet.{u}} :
    x ∈ FinMeetCl X A ↔
      ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ FINSET_1.isFinite Y ∧ x = SETFAM_1.Intersect X Y := by
  rw [FinMeetCl, AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨Y, hYX, hYA, hYfin, hx⟩ => ⟨?_, Y, hYX, hYA, hYfin, hx⟩⟩
  rw [hx]
  exact (ZFMISC_1.def1 X _).mpr (Intersect_subset hYX)

/-- Mizar `CANTOR_1:4`: `A ⊆ FinMeetCl A`. -/
theorem th4 {X A : TarskiSet.{u}} (hA : A ⊆ ZFMISC_1.bool X) :
    A ⊆ FinMeetCl X A := by
  intro a ha
  refine def3.mpr ⟨TARSKI.singleton a, ?_, ?_, FINSET_1.singleton_isFinite a, ?_⟩
  · intro b hb; rw [(TARSKI.def1 a b).mp hb]; exact hA a ha
  · intro b hb; rw [(TARSKI.def1 a b).mp hb]; exact ha
  · exact (Intersect_singleton ((ZFMISC_1.def1 X a).mp (hA a ha))).symm

/-- Mizar `CANTOR_1:5`: For a topological space `T`, `the topology of T = FinMeetCl (the topology of T)`. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    T.topology = FinMeetCl T.carrier T.topology := by
  apply TARSKI.extensionality; intro x
  constructor
  · exact th4 T.topology_family x
  · intro hx
    rcases def3.mp hx with ⟨Y, hYX, hYT, hYfin, rfl⟩
    let P : TarskiSet.{u} → Prop := fun Z =>
      Z ⊆ T.topology → SETFAM_1.Intersect T.carrier Z ∈ T.topology
    have hP : P Y := by
      apply FINSET_1.sch_Finite P hYfin
      · intro _; rw [(SETFAM_1.Intersect_spec T.carrier ∅).2 rfl]; exact hT.1
      · intro a Z haY _ ih hsub
        have hZT : Z ⊆ T.topology := fun b hb => hsub b ((XBOOLE_0.def3 _ _ b).mpr (Or.inl hb))
        have hZX : Z ⊆ ZFMISC_1.bool T.carrier := fun b hb => T.topology_family b (hZT b hb)
        have haT : a ∈ T.topology := hYT a haY
        have haX : a ⊆ T.carrier := (ZFMISC_1.def1 T.carrier a).mp (T.topology_family a haT)
        have hSingX : TARSKI.singleton a ⊆ ZFMISC_1.bool T.carrier := fun b hb =>
          (TARSKI.def1 a b).mp hb ▸ T.topology_family a haT
        rw [Intersect_union hZX hSingX, Intersect_singleton haX]
        exact hT.2.2 _ _ (Intersect_subset hZX) haX (ih hZT) haT
    exact hP hYT

/-- Mizar `CANTOR_1:6`: For a topological space `T`, `the topology of T = UniCl (the topology of T)`. -/
theorem th6 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    T.topology = UniCl T.carrier T.topology := by
  apply TARSKI.extensionality; intro x
  constructor
  · exact th1 T.topology_family x
  · intro hx
    rcases (def1 T.topology_family).mp hx with ⟨Y, hYX, hYT, rfl⟩
    exact hT.2.1 Y hYX hYT

/-- Mizar `CANTOR_1:7`: For a topological space `T`, `the topology of T = UniCl (FinMeetCl (the topology of T))`. -/
theorem th7 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    T.topology = UniCl T.carrier (FinMeetCl T.carrier T.topology) := by
  rw [← th5 hT]; exact th6 hT

/-- Mizar `CANTOR_1:8`: `X ∈ FinMeetCl X A`. -/
theorem th8 (X A : TarskiSet.{u}) :
    X ∈ FinMeetCl X A :=
  def3.mpr ⟨∅, fun _ h => absurd h (XBOOLE_0.empty_iff _).mp,
    fun _ h => absurd h (XBOOLE_0.empty_iff _).mp,
    FINSET_1.empty_isFinite, ((SETFAM_1.Intersect_spec X ∅).2 rfl).symm⟩

/-- Registration: `FinMeetCl X A` is non-empty. -/
theorem FinMeetCl_nonempty (X A : TarskiSet.{u}) :
    FinMeetCl X A ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff X).mp (h0 ▸ th8 X A)

/-- Mizar `CANTOR_1:9`: Monotonicity of `UniCl`. -/
theorem th9 {X A B : TarskiSet.{u}}
    (hA : A ⊆ ZFMISC_1.bool X) (hB : B ⊆ ZFMISC_1.bool X) (hAB : A ⊆ B) :
    UniCl X A ⊆ UniCl X B := by
  intro x hx
  rcases (def1 hA).mp hx with ⟨Y, hYX, hYA, rfl⟩
  exact (def1 hB).mpr ⟨Y, hYX, fun y hy => hAB y (hYA y hy), rfl⟩

/-- Mizar `CANTOR_1:10`: `Intersect { Intersect x | x ∈ R } = Intersect (union R)`. -/
theorem th10 {X R F : TarskiSet.{u}}
    (hR : R ⊆ ZFMISC_1.bool (ZFMISC_1.bool X))
    (hF : ∀ z, z ∈ F ↔ ∃ Y, Y ∈ R ∧ z = SETFAM_1.Intersect X Y) :
    SETFAM_1.Intersect X F = SETFAM_1.Intersect X (TARSKI.union R) := by
  have hFX : F ⊆ ZFMISC_1.bool X := by
    intro z hz
    rcases (hF z).mp hz with ⟨Y, hYR, rfl⟩
    exact (ZFMISC_1.def1 X _).mpr (Intersect_subset ((ZFMISC_1.def1 _ Y).mp (hR Y hYR)))
  have hURX : TARSKI.union R ⊆ ZFMISC_1.bool X := by
    intro B hB
    rcases (TARSKI.def4 R B).mp hB with ⟨Y, hBY, hYR⟩
    exact (ZFMISC_1.def1 _ Y).mp (hR Y hYR) B hBY
  apply TARSKI.extensionality; intro z
  rw [Intersect_mem_iff hFX, Intersect_mem_iff hURX]
  constructor
  · rintro ⟨hzX, hall⟩
    refine ⟨hzX, fun B hB => ?_⟩
    rcases (TARSKI.def4 R B).mp hB with ⟨Y, hBY, hYR⟩
    have hIY : SETFAM_1.Intersect X Y ∈ F := (hF _).mpr ⟨Y, hYR, rfl⟩
    exact ((Intersect_mem_iff ((ZFMISC_1.def1 _ Y).mp (hR Y hYR))).mp (hall _ hIY)).2 B hBY
  · rintro ⟨hzX, hall⟩
    refine ⟨hzX, fun B hB => ?_⟩
    rcases (hF B).mp hB with ⟨Y, hYR, rfl⟩
    exact (Intersect_mem_iff ((ZFMISC_1.def1 _ Y).mp (hR Y hYR))).mpr
      ⟨hzX, fun C hCY => hall C ((TARSKI.def4 R C).mpr ⟨Y, hCY, hYR⟩)⟩

/-- Mizar `CANTOR_1:11`: Idempotence `FinMeetCl A = FinMeetCl (FinMeetCl A)`. -/
theorem th11 {X A : TarskiSet.{u}} :
    FinMeetCl X A = FinMeetCl X (FinMeetCl X A) := by
  apply TARSKI.extensionality; intro x
  constructor
  · exact th4 (FinMeetCl_isSubsetFamily X A) x
  · intro hx
    rcases def3.mp hx with ⟨Y, hYX, hYFM, hYfin, rfl⟩
    let P : TarskiSet.{u} → Prop := fun Z =>
      Z ⊆ FinMeetCl X A → SETFAM_1.Intersect X Z ∈ FinMeetCl X A
    have hP : P Y := by
      apply FINSET_1.sch_Finite P hYfin
      · intro _; rw [(SETFAM_1.Intersect_spec X ∅).2 rfl]; exact th8 X A
      · intro a Z haY _ ih hsub
        have hZFM : Z ⊆ FinMeetCl X A := fun b hb => hsub b ((XBOOLE_0.def3 _ _ b).mpr (Or.inl hb))
        have hZX : Z ⊆ ZFMISC_1.bool X := fun b hb => FinMeetCl_isSubsetFamily X A b (hZFM b hb)
        have haFM : a ∈ FinMeetCl X A := hYFM a haY
        have haX : a ⊆ X := (ZFMISC_1.def1 X a).mp (FinMeetCl_isSubsetFamily X A a haFM)
        have hSingX : TARSKI.singleton a ⊆ ZFMISC_1.bool X := fun b hb =>
          (TARSKI.def1 a b).mp hb ▸ FinMeetCl_isSubsetFamily X A a haFM
        rcases def3.mp (ih hZFM) with ⟨Z1, hZ1X, hZ1A, hZ1fin, hZ1eq⟩
        rcases def3.mp haFM with ⟨Z2, hZ2X, hZ2A, hZ2fin, hZ2eq⟩
        rw [Intersect_union hZX hSingX, Intersect_singleton haX, hZ1eq, hZ2eq, ← Intersect_union hZ1X hZ2X]
        exact def3.mpr ⟨Z1 ∪ Z2, fun b hb => ((XBOOLE_0.def3 _ _ b).mp hb).elim (hZ1X b) (hZ2X b),
          fun b hb => ((XBOOLE_0.def3 _ _ b).mp hb).elim (hZ1A b) (hZ2A b),
          FINSET_1.th2 hZ1fin hZ2fin, rfl⟩
    exact hP hYFM

/-- Mizar `CANTOR_1:12`: `FinMeetCl A` is closed under binary intersection. -/
theorem th12 {X A a b : TarskiSet.{u}}
    (ha : a ∈ FinMeetCl X A) (hb : b ∈ FinMeetCl X A) :
    a ∩ b ∈ FinMeetCl X A := by
  rcases def3.mp ha with ⟨Y1, h1X, h1A, h1fin, rfl⟩
  rcases def3.mp hb with ⟨Y2, h2X, h2A, h2fin, rfl⟩
  rw [← Intersect_union h1X h2X]
  exact def3.mpr ⟨Y1 ∪ Y2, fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim (h1X z) (h2X z),
    fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim (h1A z) (h2A z),
    FINSET_1.th2 h1fin h2fin, rfl⟩

/-- Mizar `CANTOR_1:13`: `a ⊆ FinMeetCl A ∧ b ⊆ FinMeetCl A → INTERSECTION(a, b) ⊆ FinMeetCl A`. -/
theorem th13 {X A a b : TarskiSet.{u}}
    (ha : a ⊆ FinMeetCl X A) (hb : b ⊆ FinMeetCl X A) :
    SETFAM_1.familyIntersection a b ⊆ FinMeetCl X A := by
  intro z hz
  rcases ((SETFAM_1.familyIntersection_sep a b z).mp hz).2 with ⟨u, v, hu, hv, rfl⟩
  exact th12 (ha u hu) (hb v hv)

/-- Mizar `CANTOR_1:14`: Monotonicity of `FinMeetCl`. -/
theorem th14 {X A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    FinMeetCl X A ⊆ FinMeetCl X B := by
  intro x hx
  rcases def3.mp hx with ⟨Y, hYX, hYA, hYfin, rfl⟩
  exact def3.mpr ⟨Y, hYX, fun y hy => hAB y (hYA y hy), hYfin, rfl⟩

/-- Mizar `CANTOR_1:15`: `TopStruct (# X, UniCl FinMeetCl A #)` is `TopSpace-like`. -/
theorem th15 {X A : TarskiSet.{u}} :
    PRE_TOPC.isTopSpace
      { carrier := X
        topology := UniCl X (FinMeetCl X A)
        topology_family := UniCl_isSubsetFamily X (FinMeetCl X A) } := by
  have hFMsub := FinMeetCl_isSubsetFamily X A
  refine ⟨?_, ?_, ?_⟩
  · exact th1 hFMsub X (th8 X A)
  · intro F _ hF
    let G := AXIOMS.sep (FinMeetCl X A) (fun B => ∃ U, U ∈ F ∧ B ⊆ U)
    have hGFM : G ⊆ FinMeetCl X A := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
    have hGX : G ⊆ ZFMISC_1.bool X := fun B hB => hFMsub B (hGFM B hB)
    have heq : TARSKI.union F = TARSKI.union G := by
      apply TARSKI.extensionality; intro z
      rw [TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨U, hzU, hUF⟩
        rcases (def1 hFMsub).mp (hF U hUF) with ⟨Y, _, hYFM, hUeq⟩
        rw [hUeq] at hzU
        rcases (TARSKI.def4 Y z).mp hzU with ⟨B, hzB, hBY⟩
        have hBU : B ⊆ U := fun w hw => hUeq ▸ (TARSKI.def4 Y w).mpr ⟨B, hw, hBY⟩
        exact ⟨B, hzB, (AXIOMS.sep_iff _ _ B).mpr ⟨hYFM B hBY, U, hUF, hBU⟩⟩
      · rintro ⟨B, hzB, hBG⟩
        rcases ((AXIOMS.sep_iff _ _ B).mp hBG).2 with ⟨U, hUF, hBU⟩
        exact ⟨U, hBU z hzB, hUF⟩
    exact (def1 hFMsub).mpr ⟨G, hGX, hGFM, heq⟩
  · intro U V _ _ hU hV
    rcases (def1 hFMsub).mp hU with ⟨Y1, _, h1FM, rfl⟩
    rcases (def1 hFMsub).mp hV with ⟨Y2, _, h2FM, rfl⟩
    let G := SETFAM_1.familyIntersection Y1 Y2
    have hGFM : G ⊆ FinMeetCl X A := th13 h1FM h2FM
    have hGX : G ⊆ ZFMISC_1.bool X := fun B hB => hFMsub B (hGFM B hB)
    have heq : TARSKI.union Y1 ∩ TARSKI.union Y2 = TARSKI.union G := by
      apply TARSKI.extensionality; intro z
      rw [XBOOLE_0.def4, TARSKI.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨⟨B1, hz1, hB1⟩, ⟨B2, hz2, hB2⟩⟩
        have hmemG : B1 ∩ B2 ∈ G := by
          refine (SETFAM_1.familyIntersection_sep Y1 Y2 (B1 ∩ B2)).mpr ⟨?_, B1, B2, hB1, hB2, rfl⟩
          exact (ZFMISC_1.def1 _ _).mpr fun w hw =>
            (XBOOLE_0.def4 _ _ w).mpr
              ⟨(TARSKI.def4 Y1 w).mpr ⟨B1, ((XBOOLE_0.def4 B1 B2 w).mp hw).1, hB1⟩,
               (TARSKI.def4 Y2 w).mpr ⟨B2, ((XBOOLE_0.def4 B1 B2 w).mp hw).2, hB2⟩⟩
        exact ⟨B1 ∩ B2, (XBOOLE_0.def4 B1 B2 z).mpr ⟨hz1, hz2⟩, hmemG⟩
      · rintro ⟨B, hzB, hBG⟩
        rcases ((SETFAM_1.familyIntersection_sep Y1 Y2 B).mp hBG).2 with ⟨B1, B2, hB1, hB2, rfl⟩
        rcases (XBOOLE_0.def4 B1 B2 z).mp hzB with ⟨hz1, hz2⟩
        exact ⟨⟨B1, hz1, hB1⟩, ⟨B2, hz2, hB2⟩⟩
    exact (def1 hFMsub).mpr ⟨G, hGX, hGFM, heq⟩

/-! ## Prebases and the Cantor set (`Def4`–`Def5`, `CANTOR_1:16`–`18`) -/

/-- Mizar `CANTOR_1:def 4`: `F is quasi_prebasis` for `X` iff some `Basis` `G` of `X`
    satisfies `G ⊆ FinMeetCl F`. -/
def isQuasiPrebasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∃ G, isBasis X G ∧ G ⊆ FinMeetCl X.carrier F

/-- Mizar `CANTOR_1` mode `prebasis of X`: an open quasi-prebasis subset-family of `X`. -/
def isPrebasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool X.carrier ∧ TOPS_2.isOpenFamily X F ∧ isQuasiPrebasis X F

/-- Registration: `the topology of X` is a `prebasis` of `X`. -/
theorem topology_isPrebasis (X : PRE_TOPC.TopStruct.{u}) :
    isPrebasis X X.topology :=
  ⟨X.topology_family, th3 X, ⟨X.topology, th2 X, th4 X.topology_family⟩⟩

/-- Mizar `CANTOR_1:16`: `Y` is a `Basis` of `TopStruct (# X, UniCl Y #)`. -/
theorem th16 {X Y : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool X) :
    isBasis
      { carrier := X
        topology := UniCl X Y
        topology_family := UniCl_isSubsetFamily X Y } Y :=
  ⟨hY, th1 hY, fun _ h => h⟩

/-- Mizar `CANTOR_1:17`: Two topological spaces with the same carrier and a common prebasis are equal. -/
theorem th17 {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    {P : TarskiSet.{u}} (hcar : T1.carrier = T2.carrier)
    (hP1 : isPrebasis T1 P) (hP2 : isPrebasis T2 P) :
    T1 = T2 := by
  have htop1 : T1.topology = UniCl T1.carrier (FinMeetCl T1.carrier P) := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases hP1.2.2 with ⟨G, hGbasis, hGFM⟩
      exact th9 hGbasis.1 (FinMeetCl_isSubsetFamily T1.carrier P) hGFM x (hGbasis.2.2 x hx)
    · intro hx
      have hPsubTop : P ⊆ T1.topology := hP1.2.1
      have hFMsub : FinMeetCl T1.carrier P ⊆ T1.topology := by
        rw [th5 hT1]; exact th14 hPsubTop
      rw [th6 hT1]
      exact th9 (FinMeetCl_isSubsetFamily T1.carrier P) T1.topology_family hFMsub x hx
  have htop2 : T2.topology = UniCl T2.carrier (FinMeetCl T2.carrier P) := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases hP2.2.2 with ⟨G, hGbasis, hGFM⟩
      exact th9 hGbasis.1 (FinMeetCl_isSubsetFamily T2.carrier P) hGFM x (hGbasis.2.2 x hx)
    · intro hx
      have hPsubTop : P ⊆ T2.topology := hP2.2.1
      have hFMsub : FinMeetCl T2.carrier P ⊆ T2.topology := by
        rw [th5 hT2]; exact th14 hPsubTop
      rw [th6 hT2]
      exact th9 (FinMeetCl_isSubsetFamily T2.carrier P) T2.topology_family hFMsub x hx
  cases T1 with | mk os1 top1 tf1 =>
  cases os1 with | mk car1 =>
  cases T2 with | mk os2 top2 tf2 =>
  cases os2 with | mk car2 =>
  dsimp only at hcar htop1 htop2
  subst hcar
  have htop : top1 = top2 := htop1.trans htop2.symm
  subst htop
  rfl

/-- Mizar `CANTOR_1:18`: `Y` is a `prebasis` of `TopStruct (# X, UniCl FinMeetCl Y #)`. -/
theorem th18 {X Y : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool X) :
    isPrebasis
      { carrier := X
        topology := UniCl X (FinMeetCl X Y)
        topology_family := UniCl_isSubsetFamily X (FinMeetCl X Y) } Y := by
  have hFMsub := FinMeetCl_isSubsetFamily X Y
  refine ⟨hY, fun a ha => th1 hFMsub a (th4 hY a ha),
    ⟨FinMeetCl X Y, th16 hFMsub, fun _ h => h⟩⟩

/-- Canonical cylinder prebasis for the Cantor space `product (NAT --> {0, 1})`. -/
noncomputable def cantorPrebasis : TarskiSet.{u} :=
  let X := CARD_3.product (FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one))
  AXIOMS.sep (ZFMISC_1.bool X) (fun S =>
    ∃ N n, ORDINAL1.isNatural N ∧ ORDINAL1.isNatural n ∧
      ∀ F, F ∈ X → (F ∈ S ↔ FUNCT_1.apply F N = n))

/-- Mizar `CANTOR_1:def 5`: `the_Cantor_set` — the Cantor topological space on `{0, 1}^ℕ`. -/
noncomputable def theCantorSet : PRE_TOPC.TopStruct.{u} where
  carrier := CARD_3.product (FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one))
  topology := UniCl
    (CARD_3.product (FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one)))
    (FinMeetCl
      (CARD_3.product (FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one)))
      cantorPrebasis)
  topology_family := UniCl_isSubsetFamily _ _

theorem theCantorSet_isTopSpace : PRE_TOPC.isTopSpace (theCantorSet.{u}) :=
  th15

theorem theCantorSet_nonempty : (theCantorSet.{u}).carrier ≠ (∅ : TarskiSet.{u}) := by
  let f := FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one)
  have hf : FUNCT_1.isFunction f := FUNCOP_1.mapsTo_isFunction ORDINAL1.omega _
  apply CARD_3.product_nonempty hf
  intro h0
  rcases (RELAT_1.rng_iff f ∅).mp h0 with ⟨x, hx⟩
  have h1 := (FUNCT_1.th1 hf.2).mp hx
  have hdom : x ∈ ORDINAL1.omega := (FUNCOP_1.th13 ORDINAL1.omega _).1 ▸ h1.1
  have hval : FUNCT_1.apply f x = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one :=
    FUNCOP_1.th7 hdom
  have hpair0 : TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one = ∅ := hval.symm.trans h1.2.symm
  have hmem : (∅ : TarskiSet.{u}) ∈ TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one :=
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rw [hpair0] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

theorem theCantorSet_spec :
    theCantorSet.{u}.carrier =
      CARD_3.product (FUNCOP_1.mapsTo ORDINAL1.omega (TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one)) ∧
    ∃ P, isPrebasis theCantorSet.{u} P ∧
      ∀ S, S ⊆ theCantorSet.{u}.carrier →
        (S ∈ P ↔ ∃ N n, ORDINAL1.isNatural N ∧ ORDINAL1.isNatural n ∧
          ∀ F, F ∈ theCantorSet.{u}.carrier → (F ∈ S ↔ FUNCT_1.apply F N = n)) := by
  refine ⟨rfl, cantorPrebasis, th18 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1), ?_⟩
  intro S hS
  rw [cantorPrebasis, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ S).mpr hS, h⟩⟩

end CANTOR_1

