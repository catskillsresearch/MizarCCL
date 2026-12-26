module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_3
public import MizarCCL.TDLAT_3
public import MizarCCL.PCOMPS_1
public import MizarCCL.TMAP_1

@[expose] public section

/-!
# Mizar `TEX_1` — On Discrete and Almost Discrete Topological Spaces

Translation of Mizar Mathematical Library article `TEX_1` (Zbigniew Karno, 1993)
into standalone Lean 4 over `TarskiSet`.

Covers:
1. Properties of subsets of a topological space with modified topology (`th1`–`th7`).
2. Trivial / 1-element spaces, `cobool D` (`Def2`), anti-discrete spaces `ADTS(D)` (`Def3`),
   and characterizations of anti-discrete and discrete spaces (`th8`–`th19`).
3. Single-point spaces `STS(D, d0)` (`Def4`), their closed/open/boundary/dense subsets,
   characterizations by closure and interior, and modification to `1TopSp(D)` (`th20`–`th30`).
4. Characterizations of discrete and almost discrete spaces via dense, everywhere-dense,
   and closed-boundary subsets, plus existence of non-almost-discrete spaces (`th31`–`th37`).
-/

namespace TEX_1

universe u

open PRE_TOPC (TopStruct)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem topStruct_eq {X Y : TopStruct.{u}}
    (hc : X.carrier = Y.carrier) (ht : X.topology = Y.topology) : X = Y := by
  cases X with | mk o1 t1 tf1 =>
  cases Y with | mk o2 t2 tf2 =>
  cases o1 with | mk c1 =>
  cases o2 with | mk c2 =>
  simp only at hc ht
  subst hc; subst ht; rfl

private theorem empty_isOpen {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isOpen X (∅ : TarskiSet.{u}) := by
  have hu := hX.2.1 (∅ : TarskiSet.{u}) (fun _ h => (not_mem_empty _ h).elim)
    (fun _ h => (not_mem_empty _ h).elim)
  have heq : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    exact ⟨fun ⟨_, _, h⟩ => (not_mem_empty _ h).elim, fun h => (not_mem_empty _ h).elim⟩
  rwa [heq] at hu

private theorem isOpen_sub_carrier {X : TopStruct.{u}} {U : TarskiSet.{u}}
    (hU : PRE_TOPC.isOpen X U) : U ⊆ X.carrier :=
  (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U hU)

private theorem compl_sub {X : TopStruct.{u}} (A : TarskiSet.{u}) :
    PRE_TOPC.compl X.toOneSorted A ⊆ X.carrier :=
  fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1

private theorem sdiff_sdiff_self {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    X \ (X \ A) = A := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def5, XBOOLE_0.def5]
  exact ⟨fun ⟨hxX, hn⟩ => Classical.byContradiction fun hna => hn ⟨hxX, hna⟩,
         fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

private theorem dense_iff_meets_open {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    TOPS_1.isDense X A ↔
      ∀ U, U ⊆ X.carrier → PRE_TOPC.isOpen X U → U ≠ (∅ : TarskiSet.{u}) → XBOOLE_0.meets U A := by
  unfold TOPS_1.isDense
  constructor
  · intro hd U hU hUop hUne hmiss
    rcases XBOOLE_0.th7 hUne with ⟨x, hxU⟩
    have hsubC : A ⊆ PRE_TOPC.compl X.toOneSorted U :=
      fun z hz => (XBOOLE_0.sdiffSet_iff _ _ z).mpr ⟨hA z hz, fun hzU =>
        not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzU, hz⟩)⟩
    have hcl : PRE_TOPC.Cl X A ⊆ PRE_TOPC.compl X.toOneSorted U := by
      have hm := PRE_TOPC.th19 (T := X) hsubC
      have hCcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted U) := by
        unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hU]; exact hUop
      rwa [(PRE_TOPC.th22 (compl_sub U)).1 hCcl] at hm
    have hxCl : x ∈ PRE_TOPC.Cl X A := by rw [hd]; exact hU x hxU
    exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp (hcl x hxCl)).2 hxU
  · intro hall
    apply eq_of_sub (PRE_TOPC.Cl_isSubset X A)
    intro x hxX
    exact Classical.byContradiction fun hxNotCl => by
      let U := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A)
      have hUsub : U ⊆ X.carrier := compl_sub _
      have hUop : PRE_TOPC.isOpen X U :=
        (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X A)).2 hX PRE_TOPC.Cl_idempotent
      have hxU : x ∈ U := (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxX, hxNotCl⟩
      have hUne : U ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty x (he ▸ hxU)
      rcases XBOOLE_0.th7 (hall U hUsub hUop hUne) with ⟨z, hz⟩
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzU, hzA⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ z).mp hzU).2 (PRE_TOPC.th18 hA z hzA)

private theorem boundary_iff_compl_dense {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.isBoundary X A ↔ TOPS_1.isDense X (PRE_TOPC.compl X.toOneSorted A) :=
  Iff.rfl

private theorem boundary_iff_Int_empty {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.isBoundary X A ↔ TOPS_1.Int X A = (∅ : TarskiSet.{u}) := by
  rw [boundary_iff_compl_dense]
  unfold TOPS_1.isDense TOPS_1.Int
  constructor
  · intro hd
    rw [hd]
    apply TARSKI.extensionality; intro x
    rw [PRE_TOPC.compl, STRUCT_0.wholeSubset, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun ⟨h1, h2⟩ => (h2 h1).elim, fun h => (not_mem_empty x h).elim⟩
  · intro he
    apply eq_of_sub (PRE_TOPC.Cl_isSubset X _)
    intro x hxX
    exact Classical.byContradiction fun hnc =>
      not_mem_empty x (he ▸ (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxX, hnc⟩)

private theorem Cl_empty {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.Cl X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hcl : PRE_TOPC.isClosed X (∅ : TarskiSet.{u}) := by
    unfold PRE_TOPC.isClosed
    have he : PRE_TOPC.compl X.toOneSorted (∅ : TarskiSet.{u}) = X.carrier := by
      apply TARSKI.extensionality; intro x
      rw [PRE_TOPC.compl, STRUCT_0.wholeSubset, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
    rw [he]; exact hX.1
  exact (PRE_TOPC.th22 XBOOLE_1.th2).1 hcl

private theorem Int_whole {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TOPS_1.Int X X.carrier = X.carrier := by
  apply eq_of_sub (TOPS_1.Int_isSubset X _)
  exact TOPS_1.th24 hX (fun _ h => h) hX.1 (fun _ h => h)

private theorem isOpen_iff_Int_eq {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    PRE_TOPC.isOpen X A ↔ TOPS_1.Int X A = A :=
  ⟨fun hop => eq_of_sub (TOPS_1.th16 hA) (TOPS_1.th24 hX hA hop (fun _ h => h)),
   fun heq => heq ▸ TOPS_1.Int_isOpen hX A⟩

/-! ## 1. Properties of Subsets with Modified Topology (`Th1`–`Th7`) -/

/-- Mizar `TEX_1:1` (`Th1`): open sets of `X` remain open in `X modified_with_respect_to D`. -/
theorem th1 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (D : TarskiSet.{u})
    {B : TarskiSet.{u}} (hB : PRE_TOPC.isOpen X B) :
    PRE_TOPC.isOpen (TMAP_1.modifiedTop X D) B :=
  TMAP_1.th88 hX D B hB

/-- Mizar `TEX_1:2`: closed sets of `X` remain closed in `X modified_with_respect_to D`. -/
theorem th2 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (D : TarskiSet.{u})
    {B : TarskiSet.{u}} (hB : PRE_TOPC.isClosed X B) :
    PRE_TOPC.isClosed (TMAP_1.modifiedTop X D) B :=
  th1 hX D hB

/-- Mizar `TEX_1:3` (`Th3`): `D` is closed in `X modified_with_respect_to D``. -/
theorem th3 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (D : TarskiSet.{u}) :
    PRE_TOPC.isClosed (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) D :=
  TMAP_1.th94 hX (compl_sub D)

/-- Mizar `TEX_1:4` (`Th4`): if `D` is dense in `X`, then `D` is dense and open in
`X modified_with_respect_to D`. -/
theorem th4 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hd : TOPS_1.isDense X D) :
    TOPS_1.isDense (TMAP_1.modifiedTop X D) D ∧ PRE_TOPC.isOpen (TMAP_1.modifiedTop X D) D := by
  have hMod := TMAP_1.modifiedTop_isTopSpace hX D
  refine ⟨(dense_iff_meets_open hMod hD).mpr (fun U _ hUop hUne => ?_), TMAP_1.th94 hX hD⟩
  rcases TMAP_1.mem_extTopology_iff.mp hUop with ⟨H, _, hH, _, hHop, _, rfl⟩
  rcases XBOOLE_0.th7 hUne with ⟨x, hxU⟩
  rcases (XBOOLE_0.def3 _ _ x).mp hxU with hxH | hxGD
  · have hHne : H ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty x (he ▸ hxH)
    rcases XBOOLE_0.th7 ((dense_iff_meets_open hX hD).mp hd H hH hHop hHne) with ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzH, hzD⟩
    exact fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr
      ⟨(XBOOLE_0.def3 _ _ z).mpr (Or.inl hzH), hzD⟩)
  · rcases (XBOOLE_0.def4 _ _ x).mp hxGD with ⟨_, hxD⟩
    exact fun he => not_mem_empty x (he ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxU, hxD⟩)

/-- Mizar `TEX_1:5` (`Th5`): if `D ⊆ C` and `D` is dense in `X`, then `C` is everywhere dense in
`X modified_with_respect_to D`. -/
theorem th5 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D C : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hDC : D ⊆ C) (hd : TOPS_1.isDense X D) :
    TOPS_3.isEverywhereDense (TMAP_1.modifiedTop X D) C := by
  have hMod := TMAP_1.modifiedTop_isTopSpace hX D
  have h4 := th4 hX hD hd
  have hDint : D ⊆ TOPS_1.Int (TMAP_1.modifiedTop X D) C :=
    TOPS_1.th24 hMod hD h4.2 hDC
  have hcl : PRE_TOPC.Cl (TMAP_1.modifiedTop X D) D ⊆
      PRE_TOPC.Cl (TMAP_1.modifiedTop X D) (TOPS_1.Int (TMAP_1.modifiedTop X D) C) :=
    PRE_TOPC.th19 (T := TMAP_1.modifiedTop X D) hDint
  have h1 : X.carrier ⊆ PRE_TOPC.Cl (TMAP_1.modifiedTop X D) (TOPS_1.Int (TMAP_1.modifiedTop X D) C) := by
    have hdeq : PRE_TOPC.Cl (TMAP_1.modifiedTop X D) D = X.carrier := h4.1
    rwa [hdeq] at hcl
  exact eq_of_sub (PRE_TOPC.Cl_isSubset _ _) h1

/-- Mizar `TEX_1:6` (`Th6`): if `D` is boundary in `X`, then `D` is boundary and closed in
`X modified_with_respect_to D``. -/
theorem th6 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hb : TOPS_1.isBoundary X D) :
    TOPS_1.isBoundary (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) D ∧
    PRE_TOPC.isClosed (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) D := by
  have hd : TOPS_1.isDense X (PRE_TOPC.compl X.toOneSorted D) := boundary_iff_compl_dense.mp hb
  have h4 := th4 hX (compl_sub D) hd
  exact ⟨boundary_iff_compl_dense.mpr h4.1, h4.2⟩

/-- Mizar `TEX_1:7` (`Th7`): if `C ⊆ D` and `D` is boundary in `X`, then `C` is nowhere dense in
`X modified_with_respect_to D``. -/
theorem th7 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D C : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hCD : C ⊆ D) (hb : TOPS_1.isBoundary X D) :
    TOPS_1.isNowhereDense (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) C := by
  have hMod := TMAP_1.modifiedTop_isTopSpace hX (PRE_TOPC.compl X.toOneSorted D)
  have h6 := th6 hX hb
  have hClC : PRE_TOPC.Cl (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) C ⊆ D := by
    have hm := PRE_TOPC.th19 (T := TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) hCD
    rwa [(PRE_TOPC.th22 (T := TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) hD).1 h6.2] at hm
  rw [TOPS_1.isNowhereDense, boundary_iff_Int_empty]
  have hIntD : TOPS_1.Int (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) D = (∅ : TarskiSet.{u}) :=
    boundary_iff_Int_empty.mp h6.1
  apply eq_of_sub _ XBOOLE_1.th2
  intro x hx
  have hIntSub : TOPS_1.Int (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D))
      (PRE_TOPC.Cl (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) C) ⊆
      TOPS_1.Int (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted D)) D :=
    TOPS_1.th24 hMod (TOPS_1.Int_isSubset _ _) (TOPS_1.Int_isOpen hMod _)
      (fun z hz => hClC z (TOPS_1.th16 (PRE_TOPC.Cl_isSubset _ _) z hz))
  rw [← hIntD]
  exact hIntSub x hx

/-! ## 2. Trivial, Anti-Discrete, and Discrete Spaces (`Def2`–`Def3`, `Th8`–`Th19`) -/

/-- `Y` is a 1-element (singleton-carrier) `TopStruct`. -/
def isOneElement (Y : TopStruct.{u}) : Prop :=
  ∃ d, Y.carrier = TARSKI.singleton d

/-- Mizar `TEX_1:def 1` (redefinition of `trivial`): `Y` is trivial iff for all `d1, d2 ∈ Y`, `d1 = d2`. -/
def isTrivial (Y : TopStruct.{u}) : Prop :=
  ∀ d1 d2, d1 ∈ Y.carrier → d2 ∈ Y.carrier → d1 = d2

theorem isTrivial_iff_oneElement_of_nonempty {Y : TopStruct.{u}}
    (hne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    isTrivial Y ↔ isOneElement Y := by
  constructor
  · intro ht
    rcases XBOOLE_0.th7 hne with ⟨d, hd⟩
    refine ⟨d, TARSKI.extensionality fun x => ?_⟩
    rw [TARSKI.def1]
    exact ⟨fun hx => ht x d hx hd, fun h => h ▸ hd⟩
  · rintro ⟨d, hcar⟩ d1 d2 h1 h2
    rw [hcar, TARSKI.def1] at h1 h2
    exact h1.trans h2.symm

/-- Mizar `TEX_1:8`: a 1-element almost-discrete `TopStruct` with non-empty topology is `TopSpace-like`. -/
theorem th8 {Y : TopStruct.{u}} (h1 : isOneElement Y)
    (htne : Y.topology ≠ (∅ : TarskiSet.{u})) (had : TDLAT_3.isAlmostDiscrete Y) :
    PRE_TOPC.isTopSpace Y := by
  rcases h1 with ⟨d, hcar⟩
  have hsub_cases : ∀ A, A ⊆ Y.carrier → A = (∅ : TarskiSet.{u}) ∨ A = Y.carrier := by
    intro A hA
    by_cases hAne : A = (∅ : TarskiSet.{u})
    · exact Or.inl hAne
    · right
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      have hxd : x = d := (TARSKI.def1 d x).mp (hcar ▸ hA x hxA)
      apply eq_of_sub hA
      intro z hz
      have hzd : z = d := (TARSKI.def1 d z).mp (hcar ▸ hz)
      exact hzd.symm ▸ hxd ▸ hxA
  rcases XBOOLE_0.th7 htne with ⟨U0, hU0⟩
  have hU0sub : U0 ⊆ Y.carrier := (ZFMISC_1.def1 Y.carrier U0).mp (Y.topology_family U0 hU0)
  have hEmpAndWhole : (∅ : TarskiSet.{u}) ∈ Y.topology ∧ Y.carrier ∈ Y.topology := by
    rcases hsub_cases U0 hU0sub with rfl | rfl
    · have hW := had (∅ : TarskiSet.{u}) XBOOLE_1.th2 hU0
      have heq : Y.carrier \ (∅ : TarskiSet.{u}) = Y.carrier := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def5]
        exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
      exact ⟨hU0, heq ▸ hW⟩
    · have hE := had Y.carrier (fun _ h => h) hU0
      have heq : Y.carrier \ Y.carrier = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def5]
        exact ⟨fun ⟨h1, h2⟩ => (h2 h1).elim, fun h => (not_mem_empty x h).elim⟩
      exact ⟨heq ▸ hE, hU0⟩
  refine ⟨hEmpAndWhole.2, fun F hF _ => ?_, fun A B hA _ _ _ => ?_⟩
  · have hUsub : TARSKI.union F ⊆ Y.carrier := by
      intro x hx; rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
      exact (ZFMISC_1.def1 Y.carrier A).mp (hF A hAF) x hxA
    rcases hsub_cases _ hUsub with heq | heq <;> rw [heq]
    · exact hEmpAndWhole.1
    · exact hEmpAndWhole.2
  · have hIsub : A ∩ B ⊆ Y.carrier := fun x hx => hA x ((XBOOLE_0.def4 _ _ x).mp hx).1
    rcases hsub_cases _ hIsub with heq | heq <;> rw [heq]
    · exact hEmpAndWhole.1
    · exact hEmpAndWhole.2

/-- Cluster registration: every 1-element `TopSpace` is anti-discrete and discrete. -/
theorem oneElement_antiDiscrete_discrete {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (h1 : isOneElement Y) :
    TDLAT_3.isAntiDiscrete Y ∧ TDLAT_3.isDiscrete Y := by
  rcases h1 with ⟨d, hcar⟩
  have hsub_cases : ∀ A, A ⊆ Y.carrier → A = (∅ : TarskiSet.{u}) ∨ A = Y.carrier := by
    intro A hA
    by_cases hAne : A = (∅ : TarskiSet.{u})
    · exact Or.inl hAne
    · right
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      have hxd : x = d := (TARSKI.def1 d x).mp (hcar ▸ hA x hxA)
      apply eq_of_sub hA
      intro z hz
      have hzd : z = d := (TARSKI.def1 d z).mp (hcar ▸ hz)
      exact hzd.symm ▸ hxd ▸ hxA
  have hE : (∅ : TarskiSet.{u}) ∈ Y.topology := empty_isOpen hY
  have hW : Y.carrier ∈ Y.topology := hY.1
  constructor
  · apply TARSKI.extensionality; intro A
    rw [TARSKI.def2]
    exact ⟨fun hAt => hsub_cases A ((ZFMISC_1.def1 Y.carrier A).mp (Y.topology_family A hAt)),
           fun h => h.elim (· ▸ hE) (· ▸ hW)⟩
  · apply TARSKI.extensionality; intro A
    rw [ZFMISC_1.def1]
    exact ⟨fun hAt => (ZFMISC_1.def1 Y.carrier A).mp (Y.topology_family A hAt),
           fun hA => (hsub_cases A hA).elim (· ▸ hE) (· ▸ hW)⟩

/-- Cluster registration: a discrete and anti-discrete non-empty `TopSpace` is trivial. -/
theorem discrete_antiDiscrete_trivial {Y : TopStruct.{u}}
    (hd : TDLAT_3.isDiscrete Y) (ha : TDLAT_3.isAntiDiscrete Y) :
    isTrivial Y := by
  intro d1 d2 h1 h2
  have hsing : TARSKI.singleton d1 ∈ Y.topology := by
    rw [hd, ZFMISC_1.def1]
    intro x hx; rw [(TARSKI.def1 d1 x).mp hx]; exact h1
  rw [ha, TARSKI.def2] at hsing
  rcases hsing with hE | hW
  · exact (not_mem_empty d1 (hE ▸ (TARSKI.def1 d1 d1).mpr rfl)).elim
  · exact ((TARSKI.def1 d1 d2).mp (hW.symm ▸ h2)).symm

/-- Mizar `TEX_1:def 2`: `cobool D = {∅, D}`. -/
noncomputable def cobool (D : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.upair (∅ : TarskiSet.{u}) D

theorem cobool_nonempty (D : TarskiSet.{u}) : cobool D ≠ (∅ : TarskiSet.{u}) := fun he => by
  have h : (∅ : TarskiSet.{u}) ∈ cobool D := (TARSKI.def2 (∅ : TarskiSet.{u}) D (∅ : TarskiSet.{u})).mpr (Or.inl rfl)
  rw [he] at h
  exact not_mem_empty (∅ : TarskiSet.{u}) h

/-- Mizar `TEX_1:def 3`: anti-discrete topological space `ADTS(D) = TopStruct(# D, cobool D #)`. -/
noncomputable def ADTS (D : TarskiSet.{u}) : TopStruct.{u} where
  carrier := D
  topology := cobool D
  topology_family := fun A hA => by
    rw [ZFMISC_1.def1]
    rcases (TARSKI.def2 _ _ A).mp hA with rfl | rfl
    · exact XBOOLE_1.th2
    · exact fun _ h => h

theorem ADTS_antiDiscrete (D : TarskiSet.{u}) : TDLAT_3.isAntiDiscrete (ADTS D) := rfl

theorem ADTS_isTopSpace (D : TarskiSet.{u}) : PRE_TOPC.isTopSpace (ADTS D) := by
  refine ⟨(TARSKI.def2 _ _ D).mpr (Or.inr rfl), fun F _ hFt => ?_, fun A B _ _ hA hB => ?_⟩
  · by_cases hDF : D ∈ F
    · have heq : TARSKI.union F = D := by
        apply TARSKI.extensionality; intro x
        rw [TARSKI.def4]
        constructor
        · rintro ⟨A, hxA, hAF⟩
          rcases (TARSKI.def2 _ _ A).mp (hFt A hAF) with rfl | rfl
          · exact (not_mem_empty x hxA).elim
          · exact hxA
        · intro hxD; exact ⟨D, hxD, hDF⟩
      rw [heq]; exact (TARSKI.def2 _ _ D).mpr (Or.inr rfl)
    · have heq : TARSKI.union F = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro x
        rw [TARSKI.def4]
        constructor
        · rintro ⟨A, hxA, hAF⟩
          rcases (TARSKI.def2 _ _ A).mp (hFt A hAF) with rfl | rfl
          · exact (not_mem_empty x hxA).elim
          · exact (hDF hAF).elim
        · intro h; exact (not_mem_empty x h).elim
      rw [heq]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  · rcases (TARSKI.def2 _ _ A).mp hA with hAE | hAD
    · rw [hAE]
      have heq : (∅ : TarskiSet.{u}) ∩ B = (∅ : TarskiSet.{u}) :=
        eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) XBOOLE_1.th2
      rw [heq]; exact (TARSKI.def2 (∅ : TarskiSet.{u}) D (∅ : TarskiSet.{u})).mpr (Or.inl rfl)
    · rw [hAD]
      rcases (TARSKI.def2 _ _ B).mp hB with hBE | hBD
      · rw [hBE]
        have heq : D ∩ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
          eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) XBOOLE_1.th2
        rw [heq]; exact (TARSKI.def2 (∅ : TarskiSet.{u}) D (∅ : TarskiSet.{u})).mpr (Or.inl rfl)
      · rw [hBD]
        have heq : D ∩ D = D :=
          eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)
        rw [heq]; exact (TARSKI.def2 (∅ : TarskiSet.{u}) D D).mpr (Or.inr rfl)

/-- Mizar `TEX_1:9` (`Th9`): in an anti-discrete space, `Cl ∅ = ∅` and `A ≠ ∅ → Cl A = [#]X`. -/
theorem th9 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    (A = (∅ : TarskiSet.{u}) → PRE_TOPC.Cl X A = (∅ : TarskiSet.{u})) ∧
    (A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.Cl X A = X.carrier) := by
  refine ⟨fun h => h ▸ Cl_empty hX, fun hne => ?_⟩
  have hcl : PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) :=
    (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X A)).2 hX PRE_TOPC.Cl_idempotent
  have hcop : PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A) ∈ X.topology := hcl
  rw [had, TARSKI.def2] at hcop
  rcases hcop with hE | hW
  · have := PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset X A)
    rw [hE] at this
    rw [← this]
    apply TARSKI.extensionality; intro x
    rw [PRE_TOPC.compl, STRUCT_0.wholeSubset, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
  · exfalso
    rcases XBOOLE_0.th7 hne with ⟨x, hxA⟩
    have hxCl : x ∈ PRE_TOPC.Cl X A := PRE_TOPC.th18 hA x hxA
    have hxC : x ∈ PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A) := hW.symm ▸ hA x hxA
    exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp hxC).2 hxCl

/-- Mizar `TEX_1:10` (`Th10`): in an anti-discrete space, `A ≠ [#]X → Int A = ∅` and `Int [#]X = [#]X`. -/
theorem th10 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    (A ≠ X.carrier → TOPS_1.Int X A = (∅ : TarskiSet.{u})) ∧
    (A = X.carrier → TOPS_1.Int X A = X.carrier) := by
  refine ⟨fun hne => ?_, fun h => h ▸ Int_whole hX⟩
  have hop : TOPS_1.Int X A ∈ X.topology := TOPS_1.Int_isOpen hX A
  rw [had, TARSKI.def2] at hop
  rcases hop with hE | hW
  · exact hE
  · exfalso; apply hne
    exact eq_of_sub hA (hW ▸ TOPS_1.th16 hA)

/-- Mizar `TEX_1:11` (`Th11`): if `Cl A = [#]X` for every non-empty `A`, then `X` is anti-discrete. -/
theorem th11 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.Cl X A = X.carrier) :
    TDLAT_3.isAntiDiscrete X := by
  apply TARSKI.extensionality; intro U
  rw [TARSKI.def2]
  constructor
  · intro hUop
    have hUsub := isOpen_sub_carrier hUop
    by_cases hUW : U = X.carrier
    · exact Or.inr hUW
    · left
      have hCsub : PRE_TOPC.compl X.toOneSorted U ⊆ X.carrier := compl_sub U
      have hCne : PRE_TOPC.compl X.toOneSorted U ≠ (∅ : TarskiSet.{u}) :=
        (PRE_TOPC.th4 hUsub).mp hUW
      have hCcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted U) := by
        unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hUsub]; exact hUop
      have hCeq : PRE_TOPC.compl X.toOneSorted U = X.carrier := by
        rw [← (PRE_TOPC.th22 hCsub).1 hCcl, hall _ hCsub hCne]
      apply TARSKI.extensionality; intro x
      exact ⟨fun hxU => (((XBOOLE_0.sdiffSet_iff _ _ x).mp (hCeq.symm ▸ hUsub x hxU)).2 hxU).elim,
             fun h => (not_mem_empty x h).elim⟩
  · rintro (rfl | rfl)
    · exact empty_isOpen hX
    · exact hX.1

/-- Mizar `TEX_1:12` (`Th12`): if `Int A = ∅` for every `A ≠ [#]X`, then `X` is anti-discrete. -/
theorem th12 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → A ≠ X.carrier → TOPS_1.Int X A = (∅ : TarskiSet.{u})) :
    TDLAT_3.isAntiDiscrete X := by
  apply TARSKI.extensionality; intro U
  rw [TARSKI.def2]
  constructor
  · intro hUop
    have hUsub := isOpen_sub_carrier hUop
    by_cases hUW : U = X.carrier
    · exact Or.inr hUW
    · left
      rw [← (isOpen_iff_Int_eq hX hUsub).mp hUop]
      exact hall U hUsub hUW
  · rintro (rfl | rfl)
    · exact empty_isOpen hX
    · exact hX.1

/-- Mizar `TEX_1:13`: in an anti-discrete space, every non-empty subset is dense and every proper subset is boundary. -/
theorem th13 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    (A ≠ (∅ : TarskiSet.{u}) → TOPS_1.isDense X A) ∧
    (A ≠ X.carrier → TOPS_1.isBoundary X A) :=
  ⟨fun hne => (th9 hX had hA).2 hne,
   fun hne => boundary_iff_Int_empty.mpr ((th10 hX had hA).1 hne)⟩

/-- Mizar `TEX_1:14`: if every non-empty subset is dense, then `X` is anti-discrete. -/
theorem th14 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → A ≠ (∅ : TarskiSet.{u}) → TOPS_1.isDense X A) :
    TDLAT_3.isAntiDiscrete X :=
  th11 hX hall

/-- Mizar `TEX_1:15`: if every proper subset is boundary, then `X` is anti-discrete. -/
theorem th15 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → A ≠ X.carrier → TOPS_1.isBoundary X A) :
    TDLAT_3.isAntiDiscrete X :=
  th12 hX (fun A hA hne => boundary_iff_Int_empty.mp (hall A hA hne))

/-- Cluster registration: `1TopSp D` is discrete. -/
theorem oneTopSp_discrete (D : TarskiSet.{u}) : TDLAT_3.isDiscrete (PCOMPS_1.oneTopSp D) := rfl

/-- Mizar `TEX_1:16`: in a discrete space, `Cl A = A` and `Int A = A`. -/
theorem th16 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hd : TDLAT_3.isDiscrete X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    PRE_TOPC.Cl X A = A ∧ TOPS_1.Int X A = A := by
  have hop : PRE_TOPC.isOpen X A := by rw [PRE_TOPC.isOpen, hd, ZFMISC_1.def1]; exact hA
  have hcl : PRE_TOPC.isClosed X A := by
    rw [PRE_TOPC.isClosed, PRE_TOPC.isOpen, hd, ZFMISC_1.def1]; exact compl_sub A
  exact ⟨(PRE_TOPC.th22 hA).1 hcl, (isOpen_iff_Int_eq hX hA).mp hop⟩

/-- Mizar `TEX_1:17`: if `Cl A = A` for every `A ⊆ [#]X`, then `X` is discrete. -/
theorem th17 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → PRE_TOPC.Cl X A = A) :
    TDLAT_3.isDiscrete X := by
  apply TARSKI.extensionality; intro U
  rw [ZFMISC_1.def1]
  refine ⟨fun h => (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U h), fun hU => ?_⟩
  have hCsub : PRE_TOPC.compl X.toOneSorted U ⊆ X.carrier := compl_sub U
  have hCcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted U) :=
    (PRE_TOPC.th22 hCsub).2 hX (hall _ hCsub)
  unfold PRE_TOPC.isClosed at hCcl
  rwa [PRE_TOPC.th3 hU] at hCcl

/-- Mizar `TEX_1:18`: if `Int A = A` for every `A ⊆ [#]X`, then `X` is discrete. -/
theorem th18 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hall : ∀ A, A ⊆ X.carrier → TOPS_1.Int X A = A) :
    TDLAT_3.isDiscrete X := by
  apply TARSKI.extensionality; intro U
  rw [ZFMISC_1.def1]
  refine ⟨fun h => (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U h), fun hU => ?_⟩
  exact (isOpen_iff_Int_eq hX hU).mpr (hall U hU)

/-- Mizar `TEX_1:19` (`Th19`): `ADTS(D) = 1TopSp(D) ↔ ∃ d0 ∈ D, D = {d0}`. -/
theorem th19 {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u})) :
    ADTS D = PCOMPS_1.oneTopSp D ↔ ∃ d0, d0 ∈ D ∧ D = TARSKI.singleton d0 := by
  constructor
  · intro heq
    have hdis : TDLAT_3.isDiscrete (ADTS D) := by
      unfold TDLAT_3.isDiscrete; rw [heq]; rfl
    have htriv := discrete_antiDiscrete_trivial hdis (ADTS_antiDiscrete D)
    rcases (isTrivial_iff_oneElement_of_nonempty hDne).mp htriv with ⟨d0, hcar⟩
    have hcar' : D = TARSKI.singleton d0 := hcar
    exact ⟨d0, hcar' ▸ (TARSKI.def1 d0 d0).mpr rfl, hcar'⟩
  · rintro ⟨d0, _, hcar⟩
    have h := oneElement_antiDiscrete_discrete (PCOMPS_1.oneTopSp_isTopSpace D) ⟨d0, hcar⟩
    exact topStruct_eq rfl h.1.symm

/-! ## 3. Single-Point Spaces `STS(D, d0)` (`Def4`, `Th20`–`Th30`) -/

/-- Mizar `TEX_1:def 4`: `STS(D, d0)` has topology `bool D \ { A ⊆ D : d0 ∈ A ∧ A ≠ D }`. -/
noncomputable def STS (D d0 : TarskiSet.{u}) : TopStruct.{u} where
  carrier := D
  topology := AXIOMS.sep (ZFMISC_1.bool D) (fun A => ¬ (d0 ∈ A ∧ A ≠ D))
  topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem mem_STS_topology_iff {D d0 A : TarskiSet.{u}} :
    A ∈ (STS D d0).topology ↔ A ⊆ D ∧ (d0 ∈ A → A = D) := by
  unfold STS
  simp only
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  constructor
  · rintro ⟨hA, hnot⟩
    exact ⟨hA, fun hd0 => Classical.byContradiction fun hne => hnot ⟨hd0, hne⟩⟩
  · rintro ⟨hA, himp⟩
    exact ⟨hA, fun ⟨hd0, hne⟩ => hne (himp hd0)⟩

/-- Cluster registration: `STS(D, d0)` is `TopSpace-like`. -/
theorem STS_isTopSpace (D d0 : TarskiSet.{u}) : PRE_TOPC.isTopSpace (STS D d0) := by
  refine ⟨mem_STS_topology_iff.mpr ⟨fun _ h => h, fun _ => rfl⟩, ?_, ?_⟩
  · intro F hF hFt
    have hUsub : TARSKI.union F ⊆ D := by
      intro x hx; rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
      exact (ZFMISC_1.def1 D A).mp (hF A hAF) x hxA
    refine mem_STS_topology_iff.mpr ⟨hUsub, fun hd0 => ?_⟩
    rcases (TARSKI.def4 F d0).mp hd0 with ⟨A, hd0A, hAF⟩
    have hAD : A = D := (mem_STS_topology_iff.mp (hFt A hAF)).2 hd0A
    exact eq_of_sub hUsub (fun x hx => (TARSKI.def4 F x).mpr ⟨A, hAD ▸ hx, hAF⟩)
  · intro A B hA _ hAt hBt
    refine mem_STS_topology_iff.mpr ⟨fun x hx => hA x ((XBOOLE_0.def4 _ _ x).mp hx).1, fun hd0 => ?_⟩
    rcases (XBOOLE_0.def4 A B d0).mp hd0 with ⟨h1, h2⟩
    have hAD := (mem_STS_topology_iff.mp hAt).2 h1
    have hBD := (mem_STS_topology_iff.mp hBt).2 h2
    rw [hAD, hBD]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)

/-- Mizar `TEX_1:20` (`Th20`): closed subsets of `STS(D, d0)` are `∅` and all subsets containing `d0`. -/
theorem th20 {D d0 A : TarskiSet.{u}} (hd0 : d0 ∈ D) (hA : A ⊆ D) :
    (TARSKI.singleton d0 ⊆ A → PRE_TOPC.isClosed (STS D d0) A) ∧
    (A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isClosed (STS D d0) A → TARSKI.singleton d0 ⊆ A) := by
  constructor
  · intro hsub
    have hd0A : d0 ∈ A := hsub d0 ((TARSKI.def1 d0 d0).mpr rfl)
    refine mem_STS_topology_iff.mpr ⟨compl_sub (X := STS D d0) A, fun hd0C => ?_⟩
    exact (((XBOOLE_0.sdiffSet_iff _ _ d0).mp hd0C).2 hd0A).elim
  · intro hAne hcl
    have hcop := mem_STS_topology_iff.mp hcl
    intro x hx
    rw [(TARSKI.def1 d0 x).mp hx]
    exact Classical.byContradiction fun hnd0 => by
      have hd0C : d0 ∈ PRE_TOPC.compl (STS D d0).toOneSorted A :=
        (XBOOLE_0.sdiffSet_iff _ _ d0).mpr ⟨hd0, hnd0⟩
      have hCeq : PRE_TOPC.compl (STS D d0).toOneSorted A = D := hcop.2 hd0C
      rcases XBOOLE_0.th7 hAne with ⟨z, hzA⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ z).mp (hCeq.symm ▸ hA z hzA)).2 hzA

/-- Mizar `TEX_1:22` (`Th22`): open subsets of `STS(D, d0)` are `D` and all subsets of `D \ {d0}`. -/
theorem th22 {D d0 A : TarskiSet.{u}} (hA : A ⊆ D) :
    (A ⊆ D \ TARSKI.singleton d0 → PRE_TOPC.isOpen (STS D d0) A) ∧
    (A ≠ D → PRE_TOPC.isOpen (STS D d0) A → A ⊆ D \ TARSKI.singleton d0) := by
  constructor
  · intro hsub
    refine mem_STS_topology_iff.mpr ⟨hA, fun hd0A => ?_⟩
    exact (((XBOOLE_0.def5 _ _ d0).mp (hsub d0 hd0A)).2 ((TARSKI.def1 d0 d0).mpr rfl)).elim
  · intro hne hop x hxA
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨hA x hxA, fun hxd => ?_⟩
    have hd0A : d0 ∈ A := (TARSKI.def1 d0 x).mp hxd ▸ hxA
    exact hne ((mem_STS_topology_iff.mp hop).2 hd0A)

/-- Mizar `TEX_1:21` (`Th21`): if `D \ {d0} ≠ ∅`, then `{d0}` is the unique non-empty closed boundary subset of `STS(D, d0)`. -/
theorem th21 {D d0 A : TarskiSet.{u}} (hd0 : d0 ∈ D)
    (hne : D \ TARSKI.singleton d0 ≠ (∅ : TarskiSet.{u})) (hA : A ⊆ D) :
    (A = TARSKI.singleton d0 → PRE_TOPC.isClosed (STS D d0) A ∧ TOPS_1.isBoundary (STS D d0) A) ∧
    (A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isClosed (STS D d0) A → TOPS_1.isBoundary (STS D d0) A →
      A = TARSKI.singleton d0) := by
  have hT := STS_isTopSpace D d0
  constructor
  · rintro rfl
    refine ⟨(th20 hd0 hA).1 (fun _ h => h), boundary_iff_Int_empty.mpr ?_⟩
    have hIsub := TOPS_1.Int_isSubset (STS D d0) (TARSKI.singleton d0)
    have hIop := TOPS_1.Int_isOpen hT (TARSKI.singleton d0)
    have hIA := TOPS_1.th16 (GX := STS D d0) hA
    by_cases hID : TOPS_1.Int (STS D d0) (TARSKI.singleton d0) = D
    · exfalso
      rcases XBOOLE_0.th7 hne with ⟨x, hx⟩
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxD, hxnd0⟩
      exact hxnd0 (hIA x (hID.symm ▸ hxD))
    · have hsub := (th22 hIsub).2 hID hIop
      apply eq_of_sub _ XBOOLE_1.th2
      intro x hxI
      exact (((XBOOLE_0.def5 _ _ x).mp (hsub x hxI)).2 (hIA x hxI)).elim
  · intro hAne hAcl hAb
    have hd0A : TARSKI.singleton d0 ⊆ A := (th20 hd0 hA).2 hAne hAcl
    apply eq_of_sub _ hd0A
    intro x hxA
    exact Classical.byContradiction fun hxn => by
      have hxs : TARSKI.singleton x ⊆ D \ TARSKI.singleton d0 := by
        intro z hz; rw [(TARSKI.def1 x z).mp hz]
        exact (XBOOLE_0.def5 _ _ x).mpr ⟨hA x hxA, hxn⟩
      have hxop : PRE_TOPC.isOpen (STS D d0) (TARSKI.singleton x) :=
        (th22 (fun z hz => ((XBOOLE_0.def5 _ _ z).mp (hxs z hz)).1)).1 hxs
      have hxInt : x ∈ TOPS_1.Int (STS D d0) A :=
        TOPS_1.th24 hT (fun z hz => ((XBOOLE_0.def5 _ _ z).mp (hxs z hz)).1) hxop
          (fun z hz => (TARSKI.def1 x z).mp hz ▸ hxA) x ((TARSKI.def1 x x).mpr rfl)
      exact not_mem_empty x ((boundary_iff_Int_empty.mp hAb) ▸ hxInt)

/-- Mizar `TEX_1:23`: if `D \ {d0} ≠ ∅`, then `D \ {d0}` is the unique proper open dense subset of `STS(D, d0)`. -/
theorem th23 {D d0 A : TarskiSet.{u}} (hd0 : d0 ∈ D)
    (hne : D \ TARSKI.singleton d0 ≠ (∅ : TarskiSet.{u})) (hA : A ⊆ D) :
    (A = D \ TARSKI.singleton d0 → PRE_TOPC.isOpen (STS D d0) A ∧ TOPS_1.isDense (STS D d0) A) ∧
    (A ≠ D → PRE_TOPC.isOpen (STS D d0) A → TOPS_1.isDense (STS D d0) A →
      A = D \ TARSKI.singleton d0) := by
  have h21 := th21 hd0 hne (compl_sub (X := STS D d0) A)
  have hsing : TARSKI.singleton d0 ⊆ D := fun z hz => (TARSKI.def1 d0 z).mp hz ▸ hd0
  constructor
  · rintro rfl
    have hCeq : PRE_TOPC.compl (STS D d0).toOneSorted (D \ TARSKI.singleton d0) = TARSKI.singleton d0 :=
      sdiff_sdiff_self hsing
    have hp := h21.1 hCeq
    refine ⟨(th22 hA).1 (fun _ h => h), ?_⟩
    have hb := boundary_iff_compl_dense.mp hp.2
    rwa [PRE_TOPC.th3 (T := (STS D d0).toOneSorted) hA] at hb
  · intro hneD hAop hAd
    have hCne : PRE_TOPC.compl (STS D d0).toOneSorted A ≠ (∅ : TarskiSet.{u}) :=
      (PRE_TOPC.th4 (T := (STS D d0).toOneSorted) hA).mp hneD
    have hCcl : PRE_TOPC.isClosed (STS D d0) (PRE_TOPC.compl (STS D d0).toOneSorted A) := by
      unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 (T := (STS D d0).toOneSorted) hA]; exact hAop
    have hCb : TOPS_1.isBoundary (STS D d0) (PRE_TOPC.compl (STS D d0).toOneSorted A) := by
      rw [boundary_iff_compl_dense, PRE_TOPC.th3 (T := (STS D d0).toOneSorted) hA]
      exact hAd
    have hCeq := h21.2 hCne hCcl hCb
    have := PRE_TOPC.th3 (T := (STS D d0).toOneSorted) hA
    rw [hCeq] at this
    exact this.symm

/-- Mizar `TEX_1:24` (`Th24`): characterization of `STS(D, d0)` by its closed subsets. -/
theorem th24 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    {D d0 : TarskiSet.{u}} (hd0 : d0 ∈ D) :
    Y = STS D d0 ↔
      Y.carrier = D ∧
      ∀ A, A ⊆ Y.carrier →
        (TARSKI.singleton d0 ⊆ A → PRE_TOPC.isClosed Y A) ∧
        (A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isClosed Y A → TARSKI.singleton d0 ⊆ A) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun A hA => th20 hd0 hA⟩
  · rintro ⟨hcar, hall⟩
    apply topStruct_eq hcar
    apply TARSKI.extensionality; intro U
    rw [mem_STS_topology_iff]
    constructor
    · intro hUop
      have hUsub : U ⊆ D := hcar ▸ isOpen_sub_carrier hUop
      refine ⟨hUsub, fun hd0U => ?_⟩
      exact Classical.byContradiction fun hne => by
        have hCsub : PRE_TOPC.compl Y.toOneSorted U ⊆ Y.carrier := compl_sub U
        have hUsubY : U ⊆ Y.carrier := hcar.symm ▸ hUsub
        have hneY : U ≠ Y.carrier := hcar.symm ▸ hne
        have hCne : PRE_TOPC.compl Y.toOneSorted U ≠ (∅ : TarskiSet.{u}) :=
          (PRE_TOPC.th4 (T := Y.toOneSorted) hUsubY).mp hneY
        have hCcl : PRE_TOPC.isClosed Y (PRE_TOPC.compl Y.toOneSorted U) := by
          unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 (T := Y.toOneSorted) hUsubY]; exact hUop
        have hd0C := (hall _ hCsub).2 hCne hCcl d0 ((TARSKI.def1 d0 d0).mpr rfl)
        exact ((XBOOLE_0.sdiffSet_iff _ _ d0).mp hd0C).2 hd0U
    · rintro ⟨hUsub, himp⟩
      have hUsubY : U ⊆ Y.carrier := hcar.symm ▸ hUsub
      by_cases hUW : U = D
      · rw [hUW, ← hcar]; exact hY.1
      · have hnd0 : d0 ∉ U := fun h => hUW (himp h)
        have hCsub : PRE_TOPC.compl Y.toOneSorted U ⊆ Y.carrier := compl_sub U
        have hsingC : TARSKI.singleton d0 ⊆ PRE_TOPC.compl Y.toOneSorted U := by
          intro z hz; rw [(TARSKI.def1 d0 z).mp hz]
          have hd0Y : d0 ∈ Y.carrier := hcar.symm ▸ hd0
          exact (XBOOLE_0.sdiffSet_iff _ _ d0).mpr ⟨hd0Y, hnd0⟩
        have hCcl := (hall _ hCsub).1 hsingC
        unfold PRE_TOPC.isClosed at hCcl
        rwa [PRE_TOPC.th3 hUsubY] at hCcl

/-- Mizar `TEX_1:25` (`Th25`): characterization of `STS(D, d0)` by its open subsets. -/
theorem th25 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    {D d0 : TarskiSet.{u}} :
    Y = STS D d0 ↔
      Y.carrier = D ∧
      ∀ A, A ⊆ Y.carrier →
        (A ⊆ D \ TARSKI.singleton d0 → PRE_TOPC.isOpen Y A) ∧
        (A ≠ D → PRE_TOPC.isOpen Y A → A ⊆ D \ TARSKI.singleton d0) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun A hA => th22 hA⟩
  · rintro ⟨hcar, hall⟩
    apply topStruct_eq hcar
    apply TARSKI.extensionality; intro U
    rw [mem_STS_topology_iff]
    constructor
    · intro hUop
      have hUsub : U ⊆ D := hcar ▸ isOpen_sub_carrier hUop
      refine ⟨hUsub, fun hd0U => Classical.byContradiction fun hne => ?_⟩
      have hsub := (hall U (hcar.symm ▸ hUsub)).2 hne hUop
      exact ((XBOOLE_0.def5 _ _ d0).mp (hsub d0 hd0U)).2 ((TARSKI.def1 d0 d0).mpr rfl)
    · rintro ⟨hUsub, himp⟩
      by_cases hUW : U = D
      · rw [hUW, ← hcar]; exact hY.1
      · refine (hall U (hcar.symm ▸ hUsub)).1 (fun z hz => (XBOOLE_0.def5 _ _ z).mpr ⟨hUsub z hz, fun hzd => ?_⟩)
        exact hUW (himp ((TARSKI.def1 d0 z).mp hzd ▸ hz))

/-- Mizar `TEX_1:26`: characterization of `STS(D, d0)` by closure: `Cl A = A ∪ {d0}` for non-empty `A`. -/
theorem th26 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    {D d0 : TarskiSet.{u}} (hd0 : d0 ∈ D) :
    Y = STS D d0 ↔
      Y.carrier = D ∧
      ∀ A, A ⊆ Y.carrier → A ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.Cl Y A = A ∪ TARSKI.singleton d0 := by
  rw [th24 hY hd0]
  constructor
  · rintro ⟨hcar, hall⟩
    refine ⟨hcar, fun A hA hAne => ?_⟩
    have hUsub : A ∪ TARSKI.singleton d0 ⊆ Y.carrier := by
      intro z hz
      rcases (XBOOLE_0.def3 _ _ z).mp hz with hzA | hzd
      · exact hA z hzA
      · rw [(TARSKI.def1 d0 z).mp hzd, hcar]; exact hd0
    have hUcl : PRE_TOPC.isClosed Y (A ∪ TARSKI.singleton d0) :=
      (hall _ hUsub).1 (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz))
    have hClSub : PRE_TOPC.Cl Y A ⊆ A ∪ TARSKI.singleton d0 := by
      have hm := PRE_TOPC.th19 (T := Y) (fun z hz => (XBOOLE_0.def3 A (TARSKI.singleton d0) z).mpr (Or.inl hz))
      rwa [(PRE_TOPC.th22 hUsub).1 hUcl] at hm
    have hClNe : PRE_TOPC.Cl Y A ≠ (∅ : TarskiSet.{u}) := by
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      exact fun he => not_mem_empty x (he ▸ PRE_TOPC.th18 hA x hxA)
    have hClClosed : PRE_TOPC.isClosed Y (PRE_TOPC.Cl Y A) :=
      (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset Y A)).2 hY PRE_TOPC.Cl_idempotent
    have hd0Cl : TARSKI.singleton d0 ⊆ PRE_TOPC.Cl Y A :=
      (hall _ (PRE_TOPC.Cl_isSubset Y A)).2 hClNe hClClosed
    apply eq_of_sub hClSub
    intro z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with hzA | hzd
    · exact PRE_TOPC.th18 hA z hzA
    · exact hd0Cl z hzd
  · rintro ⟨hcar, hall⟩
    refine ⟨hcar, fun A hA => ⟨fun hsing => ?_, fun hAne hAcl => ?_⟩⟩
    · have hAne : A ≠ (∅ : TarskiSet.{u}) :=
        fun he => not_mem_empty d0 (he ▸ hsing d0 ((TARSKI.def1 d0 d0).mpr rfl))
      have hCeq : PRE_TOPC.Cl Y A = A := by
        rw [hall A hA hAne]
        exact eq_of_sub (fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim id (hsing z))
          (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
      exact (PRE_TOPC.th22 hA).2 hY hCeq
    · have hCeq : A = A ∪ TARSKI.singleton d0 :=
        ((PRE_TOPC.th22 hA).1 hAcl).symm.trans (hall A hA hAne)
      intro z hz
      rw [hCeq]
      exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz)

/-- Mizar `TEX_1:27`: characterization of `STS(D, d0)` by interior: `Int A = A \ {d0}` for `A ≠ D`. -/
theorem th27 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    {D d0 : TarskiSet.{u}} :
    Y = STS D d0 ↔
      Y.carrier = D ∧
      ∀ A, A ⊆ Y.carrier → A ≠ D → TOPS_1.Int Y A = A \ TARSKI.singleton d0 := by
  rw [th25 hY]
  constructor
  · rintro ⟨hcar, hall⟩
    refine ⟨hcar, fun A hA hneD => ?_⟩
    have hDsub : A \ TARSKI.singleton d0 ⊆ Y.carrier := fun z hz => hA z ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hDsub2 : A \ TARSKI.singleton d0 ⊆ D \ TARSKI.singleton d0 :=
      fun z hz => (XBOOLE_0.def5 _ _ z).mpr ⟨hcar ▸ hA z ((XBOOLE_0.def5 _ _ z).mp hz).1,
        ((XBOOLE_0.def5 _ _ z).mp hz).2⟩
    have hDop : PRE_TOPC.isOpen Y (A \ TARSKI.singleton d0) := (hall _ hDsub).1 hDsub2
    have h1 : A \ TARSKI.singleton d0 ⊆ TOPS_1.Int Y A :=
      TOPS_1.th24 hY hDsub hDop (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1)
    have hIsub := TOPS_1.Int_isSubset Y A
    have hIA := TOPS_1.th16 hA
    have hIneD : TOPS_1.Int Y A ≠ D := fun heq => hneD (eq_of_sub (hcar ▸ hA) (heq ▸ hIA))
    have hIsub2 := (hall _ hIsub).2 hIneD (TOPS_1.Int_isOpen hY A)
    apply eq_of_sub _ h1
    intro z hz
    exact (XBOOLE_0.def5 _ _ z).mpr ⟨hIA z hz, ((XBOOLE_0.def5 _ _ z).mp (hIsub2 z hz)).2⟩
  · rintro ⟨hcar, hall⟩
    refine ⟨hcar, fun A hA => ⟨fun hsub => ?_, fun hneD hAop => ?_⟩⟩
    · by_cases hAD : A = D
      · rw [hAD, ← hcar]; exact hY.1
      · apply (isOpen_iff_Int_eq hY hA).mpr
        rw [hall A hA hAD]
        exact eq_of_sub (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1)
          (fun z hz => (XBOOLE_0.def5 _ _ z).mpr ⟨hz, ((XBOOLE_0.def5 _ _ z).mp (hsub z hz)).2⟩)
    · have hIeq := (isOpen_iff_Int_eq hY hA).mp hAop
      rw [hall A hA hneD] at hIeq
      intro z hz
      rw [← hIeq] at hz
      exact (XBOOLE_0.def5 _ _ z).mpr ⟨hcar ▸ hA z ((XBOOLE_0.def5 _ _ z).mp hz).1,
        ((XBOOLE_0.def5 _ _ z).mp hz).2⟩

/-- Mizar `TEX_1:28`: `STS(D, d0) = ADTS(D) ↔ D = {d0}`. -/
theorem th28 {D d0 : TarskiSet.{u}} (hd0 : d0 ∈ D) :
    STS D d0 = ADTS D ↔ D = TARSKI.singleton d0 := by
  constructor
  · intro heq
    apply eq_of_sub _ (fun z hz => (TARSKI.def1 d0 z).mp hz ▸ hd0)
    intro x hxD
    exact Classical.byContradiction fun hxn => by
      have hxs : TARSKI.singleton x ⊆ D \ TARSKI.singleton d0 := by
        intro z hz; rw [(TARSKI.def1 x z).mp hz]
        exact (XBOOLE_0.def5 _ _ x).mpr ⟨hxD, hxn⟩
      have hxop : TARSKI.singleton x ∈ (STS D d0).topology :=
        (th22 (fun z hz => (TARSKI.def1 x z).mp hz ▸ hxD)).1 hxs
      rw [heq] at hxop
      rcases (TARSKI.def2 _ _ _).mp hxop with hE | hW
      · exact not_mem_empty x (hE ▸ (TARSKI.def1 x x).mpr rfl)
      · exact hxn ((TARSKI.def1 d0 x).mpr ((TARSKI.def1 x d0).mp (hW.symm ▸ hd0)).symm)
  · intro hcar
    have h1 := oneElement_antiDiscrete_discrete (STS_isTopSpace D d0) ⟨d0, hcar⟩
    exact topStruct_eq rfl h1.1

/-- Mizar `TEX_1:29`: `STS(D, d0) = 1TopSp(D) ↔ D = {d0}`. -/
theorem th29 {D d0 : TarskiSet.{u}} (hd0 : d0 ∈ D) :
    STS D d0 = PCOMPS_1.oneTopSp D ↔ D = TARSKI.singleton d0 := by
  constructor
  · intro heq
    have hsing : TARSKI.singleton d0 ∈ (STS D d0).topology := by
      rw [heq]; change TARSKI.singleton d0 ∈ ZFMISC_1.bool D
      rw [ZFMISC_1.def1]; intro z hz; rw [(TARSKI.def1 d0 z).mp hz]; exact hd0
    exact ((mem_STS_topology_iff.mp hsing).2 ((TARSKI.def1 d0 d0).mpr rfl)).symm
  · intro hcar
    have h1 := oneElement_antiDiscrete_discrete (STS_isTopSpace D d0) ⟨d0, hcar⟩
    exact topStruct_eq rfl h1.2

/-- Mizar `TEX_1:30`: `1TopSp(D) = STS(D, d0) modified_with_respect_to {d0}`. -/
theorem th30 {D d0 : TarskiSet.{u}} (_hd0 : d0 ∈ D) :
    PCOMPS_1.oneTopSp D = TMAP_1.modifiedTop (STS D d0) (TARSKI.singleton d0) := by
  apply topStruct_eq (by rfl)
  apply TARSKI.extensionality; intro U
  change U ∈ ZFMISC_1.bool D ↔ U ∈ TMAP_1.extTopology (STS D d0) (TARSKI.singleton d0)
  rw [ZFMISC_1.def1, TMAP_1.mem_extTopology_iff]
  constructor
  · intro hU
    by_cases hd0U : d0 ∈ U
    · have hHsub : U \ TARSKI.singleton d0 ⊆ D := fun z hz => hU z ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hHop : U \ TARSKI.singleton d0 ∈ (STS D d0).topology :=
        (th22 hHsub).1 (fun z hz => (XBOOLE_0.def5 _ _ z).mpr ⟨hU z ((XBOOLE_0.def5 _ _ z).mp hz).1,
          ((XBOOLE_0.def5 _ _ z).mp hz).2⟩)
      refine ⟨U \ TARSKI.singleton d0, D, hHsub, fun _ h => h, hHop,
        (STS_isTopSpace D d0).1, ?_⟩
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · intro hzU
        by_cases hzd : z ∈ TARSKI.singleton d0
        · exact Or.inr ⟨hU z hzU, hzd⟩
        · exact Or.inl ⟨hzU, hzd⟩
      · rintro (⟨hzU, _⟩ | ⟨_, hzd⟩)
        · exact hzU
        · rw [(TARSKI.def1 d0 z).mp hzd]; exact hd0U
    · have hUop : U ∈ (STS D d0).topology :=
        mem_STS_topology_iff.mpr ⟨hU, fun h => (hd0U h).elim⟩
      refine ⟨U, (∅ : TarskiSet.{u}), hU, XBOOLE_1.th2, hUop, empty_isOpen (STS_isTopSpace D d0), ?_⟩
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def3, XBOOLE_0.def4]
      exact ⟨fun hz => Or.inl hz, fun h => h.elim id (fun ⟨h0, _⟩ => (not_mem_empty z h0).elim)⟩
  · rintro ⟨H, G, hH, hG, _, _, rfl⟩ z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with hzH | hzG
    · exact hH z hzH
    · exact hG z ((XBOOLE_0.def4 _ _ z).mp hzG).1

/-! ## 4. Discrete and Almost Discrete Spaces (`Th31`–`Th37`) -/

/-- Mizar `TEX_1:def 5` (redefinition of `discrete`): `X` is discrete iff every non-empty subset is not boundary. -/
theorem discrete_iff_no_nonempty_boundary {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TDLAT_3.isDiscrete X ↔
      ∀ A, A ⊆ X.carrier → A ≠ (∅ : TarskiSet.{u}) → ¬ TOPS_1.isBoundary X A := by
  constructor
  · intro hd A hA hne hb
    have hI := (th16 hX hd hA).2
    rw [boundary_iff_Int_empty.mp hb] at hI
    exact hne hI.symm
  · intro hall
    apply th18 hX
    intro A hA
    apply eq_of_sub (TOPS_1.th16 hA)
    intro x hxA
    exact Classical.byContradiction fun hxni => by
      have hxs : TARSKI.singleton x ⊆ X.carrier := fun z hz => (TARSKI.def1 x z).mp hz ▸ hA x hxA
      have hxne : TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) :=
        fun he => not_mem_empty x (he ▸ (TARSKI.def1 x x).mpr rfl)
      apply hall (TARSKI.singleton x) hxs hxne
      rw [boundary_iff_Int_empty]
      apply eq_of_sub _ XBOOLE_1.th2
      intro z hz
      have hzx : z = x := (TARSKI.def1 x z).mp (TOPS_1.th16 hxs z hz)
      have hsub : TOPS_1.Int X (TARSKI.singleton x) ⊆ TOPS_1.Int X A :=
        TOPS_1.th24 hX (TOPS_1.Int_isSubset X _) (TOPS_1.Int_isOpen hX _)
          (fun w hw => (TARSKI.def1 x w).mp (TOPS_1.th16 hxs w hw) ▸ hxA)
      exact (hxni (hzx ▸ hsub z hz)).elim

/-- Mizar `TEX_1:31`: `X` is discrete iff no proper subset of `X` is dense. -/
theorem th31 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TDLAT_3.isDiscrete X ↔ ∀ A, A ⊆ X.carrier → A ≠ X.carrier → ¬ TOPS_1.isDense X A := by
  rw [discrete_iff_no_nonempty_boundary hX]
  constructor
  · intro hall A hA hne hd
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ (∅ : TarskiSet.{u}) := (PRE_TOPC.th4 hA).mp hne
    have hCb : TOPS_1.isBoundary X (PRE_TOPC.compl X.toOneSorted A) := by
      rw [boundary_iff_compl_dense, PRE_TOPC.th3 hA]; exact hd
    exact hall _ (compl_sub A) hCne hCb
  · intro hall A hA hAne hb
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ X.carrier := by
      intro heq
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp (heq.symm ▸ hA x hxA)).2 hxA
    exact hall _ (compl_sub A) hCne (boundary_iff_compl_dense.mp hb)

/-- Mizar `TEX_1:def 6` (redefinition of `almost_discrete`): `X` is almost discrete iff
no non-empty subset is nowhere dense. -/
theorem almostDiscrete_iff_no_nonempty_nowhereDense {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TDLAT_3.isAlmostDiscrete X ↔
      ∀ A, A ⊆ X.carrier → A ≠ (∅ : TarskiSet.{u}) → ¬ TOPS_1.isNowhereDense X A := by
  constructor
  · intro had A hA hAne hnd
    have hClClosed : PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) :=
      (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X A)).2 hX PRE_TOPC.Cl_idempotent
    have hClOpen : PRE_TOPC.isOpen X (PRE_TOPC.Cl X A) := by
      have hC := had _ (compl_sub _) hClClosed
      have heq : X.carrier \ PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A) = PRE_TOPC.Cl X A :=
        PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset X A)
      rwa [heq] at hC
    have hIntEq : TOPS_1.Int X (PRE_TOPC.Cl X A) = PRE_TOPC.Cl X A :=
      (isOpen_iff_Int_eq hX (PRE_TOPC.Cl_isSubset X A)).mp hClOpen
    rw [TOPS_1.isNowhereDense, boundary_iff_Int_empty, hIntEq] at hnd
    rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
    exact not_mem_empty x (hnd ▸ PRE_TOPC.th18 hA x hxA)
  · intro hall U hU hUop
    change PRE_TOPC.compl X.toOneSorted U ∈ X.topology
    have hCsub : PRE_TOPC.compl X.toOneSorted U ⊆ X.carrier := compl_sub U
    have hCcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted U) := by
      unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hU]; exact hUop
    -- Show Cl U = U, i.e., Cl U  U = ∅
    have hDiffEmpty : PRE_TOPC.Cl X U \ U = (∅ : TarskiSet.{u}) := by
      refine Classical.byContradiction fun hne => ?_
      have hDsub : PRE_TOPC.Cl X U \ U ⊆ X.carrier :=
        fun z hz => PRE_TOPC.Cl_isSubset X U z ((XBOOLE_0.def5 _ _ z).mp hz).1
      apply hall (PRE_TOPC.Cl X U \ U) hDsub hne
      rw [TOPS_1.isNowhereDense, boundary_iff_Int_empty]
      -- Cl (Cl U  U) ⊆ Cl U ∩ compl U = Cl U  U, and Int (Cl U  U) = ∅
      have hDcl : PRE_TOPC.isClosed X (PRE_TOPC.Cl X U \ U) := by
        have hEq : PRE_TOPC.Cl X U \ U = PRE_TOPC.Cl X U ∩ PRE_TOPC.compl X.toOneSorted U := by
          apply TARSKI.extensionality; intro z
          rw [XBOOLE_0.def5, XBOOLE_0.def4, PRE_TOPC.compl, STRUCT_0.wholeSubset, XBOOLE_0.sdiffSet_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, PRE_TOPC.Cl_isSubset X U z h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [hEq]
        unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
        have hU2 : XBOOLE_0.sdiffSet X.carrier (PRE_TOPC.Cl X U ∩ XBOOLE_0.sdiffSet X.carrier U) =
            PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X U) ∪ U := by
          apply TARSKI.extensionality; intro z
          simp only [XBOOLE_0.def4, XBOOLE_0.def3, PRE_TOPC.compl, STRUCT_0.wholeSubset, XBOOLE_0.sdiffSet_iff]
          exact ⟨fun ⟨hzX, hn⟩ => Classical.byCases (fun hzU => Or.inr hzU)
                   (fun hnzU => Or.inl ⟨hzX, fun hcl => hn ⟨hcl, hzX, hnzU⟩⟩),
                 fun h => h.elim (fun ⟨hzX, hncl⟩ => ⟨hzX, fun ⟨hcl, _⟩ => hncl hcl⟩)
                   (fun hzU => ⟨hU z hzU, fun ⟨_, _, hnzU⟩ => hnzU hzU⟩)⟩
        rw [hU2]
        have hOp1 : PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X U)) :=
          (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X U)).2 hX PRE_TOPC.Cl_idempotent
        have hUpair : TARSKI.union (TARSKI.upair (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X U)) U) =
            PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X U) ∪ U := by
          apply TARSKI.extensionality; intro z
          rw [TARSKI.def4, XBOOLE_0.def3]
          exact ⟨fun ⟨S, hzS, hS⟩ => (TARSKI.def2 _ _ S).mp hS |>.elim (· ▸ Or.inl hzS) (· ▸ Or.inr hzS),
                 fun h => h.elim (fun h1 => ⟨_, h1, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩)
                                 (fun h2 => ⟨_, h2, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩)⟩
        rw [← hUpair]
        refine hX.2.1 _ (fun S hS => ?_) (fun S hS => ?_)
        · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl
          · exact (ZFMISC_1.def1 _ _).mpr (compl_sub _)
          · exact (ZFMISC_1.def1 _ _).mpr hU
        · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl <;> assumption
      rw [(PRE_TOPC.th22 hDsub).1 hDcl]
      apply eq_of_sub _ XBOOLE_1.th2
      intro z hz
      have hV := TOPS_1.Int_isOpen hX (PRE_TOPC.Cl X U \ U)
      have hVsub := TOPS_1.Int_isSubset X (PRE_TOPC.Cl X U \ U)
      have hVD := TOPS_1.th16 hDsub
      have hVU : XBOOLE_0.misses (TOPS_1.Int X (PRE_TOPC.Cl X U \ U)) U := by
        apply eq_of_sub _ XBOOLE_1.th2
        intro w hw
        rcases (XBOOLE_0.def4 _ _ w).mp hw with ⟨hwI, hwU⟩
        exact (((XBOOLE_0.def5 _ _ w).mp (hVD w hwI)).2 hwU).elim
      have hUsubC : U ⊆ PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X (PRE_TOPC.Cl X U \ U)) :=
        fun w hw => (XBOOLE_0.sdiffSet_iff _ _ w).mpr ⟨hU w hw, fun hwI =>
          not_mem_empty w (hVU ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hwI, hw⟩)⟩
      have hClUC : PRE_TOPC.Cl X U ⊆ PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X (PRE_TOPC.Cl X U \ U)) := by
        have hm := PRE_TOPC.th19 (T := X) hUsubC
        have hCc : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X (PRE_TOPC.Cl X U \ U))) := by
          unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hVsub]; exact hV
        rwa [(PRE_TOPC.th22 (compl_sub _)).1 hCc] at hm
      exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp (hClUC z ((XBOOLE_0.def5 _ _ z).mp (hVD z hz)).1)).2 hz).elim
    have hClEq : PRE_TOPC.Cl X U = U := by
      apply eq_of_sub _ (PRE_TOPC.th18 hU)
      intro z hz
      exact Classical.byContradiction fun hnz =>
        not_mem_empty z (hDiffEmpty ▸ (XBOOLE_0.def5 _ _ z).mpr ⟨hz, hnz⟩)
    exact (PRE_TOPC.th22 hU).2 hX hClEq

/-- Mizar `TEX_1:32` (`Th32`): `X` is almost discrete iff no proper subset of `X` is everywhere dense. -/
theorem th32 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TDLAT_3.isAlmostDiscrete X ↔
      ∀ A, A ⊆ X.carrier → A ≠ X.carrier → ¬ TOPS_3.isEverywhereDense X A := by
  rw [almostDiscrete_iff_no_nonempty_nowhereDense hX]
  constructor
  · intro hall A hA hne hed
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ (∅ : TarskiSet.{u}) := (PRE_TOPC.th4 hA).mp hne
    apply hall _ (compl_sub A) hCne
    rw [TOPS_1.isNowhereDense, boundary_iff_compl_dense]
    have hIntEq : TOPS_1.Int X A = PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (PRE_TOPC.compl X.toOneSorted A)) := rfl
    rw [← hIntEq]
    exact hed
  · intro hall A hA hAne hnd
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ X.carrier := by
      intro heq
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp (heq.symm ▸ hA x hxA)).2 hxA
    apply hall _ (compl_sub A) hCne
    unfold TOPS_3.isEverywhereDense TOPS_1.Int
    rw [PRE_TOPC.th3 hA]
    exact boundary_iff_compl_dense.mp hnd

/-- Mizar `TEX_1:33` (`Th33`): `X` is not almost discrete iff there is a non-empty closed boundary subset. -/
theorem th33 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    ¬ TDLAT_3.isAlmostDiscrete X ↔
      ∃ A, A ⊆ X.carrier ∧ A ≠ (∅ : TarskiSet.{u}) ∧ TOPS_1.isBoundary X A ∧ PRE_TOPC.isClosed X A := by
  rw [almostDiscrete_iff_no_nonempty_nowhereDense hX]
  constructor
  · intro hnot
    have hex : ∃ A, A ⊆ X.carrier ∧ A ≠ (∅ : TarskiSet.{u}) ∧ TOPS_1.isNowhereDense X A :=
      Classical.byContradiction fun hno => hnot (fun A hA hne hnd => hno ⟨A, hA, hne, hnd⟩)
    rcases hex with ⟨A, hA, hAne, hnd⟩
    have hClNe : PRE_TOPC.Cl X A ≠ (∅ : TarskiSet.{u}) := by
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      exact fun he => not_mem_empty x (he ▸ PRE_TOPC.th18 hA x hxA)
    have hClClosed : PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) :=
      (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X A)).2 hX PRE_TOPC.Cl_idempotent
    exact ⟨PRE_TOPC.Cl X A, PRE_TOPC.Cl_isSubset X A, hClNe, hnd, hClClosed⟩
  · rintro ⟨A, hA, hAne, hAb, hAcl⟩ hall
    apply hall A hA hAne
    unfold TOPS_1.isNowhereDense
    rw [(PRE_TOPC.th22 hA).1 hAcl]
    exact hAb

/-- Mizar `TEX_1:34`: `X` is not almost discrete iff there is a proper open dense subset. -/
theorem th34 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    ¬ TDLAT_3.isAlmostDiscrete X ↔
      ∃ A, A ⊆ X.carrier ∧ A ≠ X.carrier ∧ TOPS_1.isDense X A ∧ PRE_TOPC.isOpen X A := by
  rw [th33 hX]
  constructor
  · rintro ⟨A, hA, hAne, hAb, hAcl⟩
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ X.carrier := by
      intro heq
      rcases XBOOLE_0.th7 hAne with ⟨x, hxA⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp (heq.symm ▸ hA x hxA)).2 hxA
    exact ⟨PRE_TOPC.compl X.toOneSorted A, compl_sub A, hCne, boundary_iff_compl_dense.mp hAb, hAcl⟩
  · rintro ⟨A, hA, hAne, hAd, hAop⟩
    have hCne : PRE_TOPC.compl X.toOneSorted A ≠ (∅ : TarskiSet.{u}) := (PRE_TOPC.th4 hA).mp hAne
    have hCb : TOPS_1.isBoundary X (PRE_TOPC.compl X.toOneSorted A) := by
      rw [boundary_iff_compl_dense, PRE_TOPC.th3 hA]; exact hAd
    have hCcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted A) := by
      unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hA]; exact hAop
    exact ⟨PRE_TOPC.compl X.toOneSorted A, compl_sub A, hCne, hCb, hCcl⟩

/-- Mizar `TEX_1:35` (`Th35`): `C \ {c0} ≠ ∅ ↔ STS(C, c0)` is not almost discrete. -/
theorem th35 {C c0 : TarskiSet.{u}} (hc0 : c0 ∈ C) :
    C \ TARSKI.singleton c0 ≠ (∅ : TarskiSet.{u}) ↔ ¬ TDLAT_3.isAlmostDiscrete (STS C c0) := by
  have hT := STS_isTopSpace C c0
  rw [th33 hT]
  constructor
  · intro hne
    have hsing : TARSKI.singleton c0 ⊆ C := fun z hz => (TARSKI.def1 c0 z).mp hz ▸ hc0
    have hsne : TARSKI.singleton c0 ≠ (∅ : TarskiSet.{u}) :=
      fun he => not_mem_empty c0 (he ▸ (TARSKI.def1 c0 c0).mpr rfl)
    have hp := (th21 hc0 hne hsing).1 rfl
    exact ⟨TARSKI.singleton c0, hsing, hsne, hp.2, hp.1⟩
  · rintro ⟨A, hA, hAne, hAb, hAcl⟩ he
    have hCeq : C = TARSKI.singleton c0 := by
      apply eq_of_sub _ (fun z hz => (TARSKI.def1 c0 z).mp hz ▸ hc0)
      intro x hxC
      exact Classical.byContradiction fun hxn =>
        not_mem_empty x (he ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxC, hxn⟩)
    have hdisc := (oneElement_antiDiscrete_discrete hT ⟨c0, hCeq⟩).2
    have hI := (th16 hT hdisc hA).2
    rw [boundary_iff_Int_empty.mp hAb] at hI
    exact hAne hI.symm

/-- Mizar `TEX_1:36`: if `A` is a non-empty boundary subset of `X`, then
`X modified_with_respect_to A`` is not almost discrete. -/
theorem th36 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAne : A ≠ (∅ : TarskiSet.{u})) (hAb : TOPS_1.isBoundary X A) :
    ¬ TDLAT_3.isAlmostDiscrete (TMAP_1.modifiedTop X (PRE_TOPC.compl X.toOneSorted A)) := by
  have hMod := TMAP_1.modifiedTop_isTopSpace hX (PRE_TOPC.compl X.toOneSorted A)
  rw [th33 hMod]
  have h6 := th6 hX hAb
  exact ⟨A, hA, hAne, h6.1, h6.2⟩

/-- Mizar `TEX_1:37`: if `A ≠ [#]X` is dense in `X`, then `X modified_with_respect_to A`
is not almost discrete. -/
theorem th37 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hne : A ≠ X.carrier) (hAd : TOPS_1.isDense X A) :
    ¬ TDLAT_3.isAlmostDiscrete (TMAP_1.modifiedTop X A) := by
  have hMod := TMAP_1.modifiedTop_isTopSpace hX A
  rw [th34 hMod]
  have h4 := th4 hX hA hAd
  exact ⟨A, hA, hne, h4.1, h4.2⟩

end TEX_1
