module
public import MizarCCL.AXIOMS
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
public import MizarCCL.FINSUB_1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.TOPS_3
public import MizarCCL.CANTOR_1
public import MizarCCL.COMPTS_1
public import MizarCCL.TSP_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.URYSOHN1
public import MizarCCL.PCOMPS_1

/-!
# Mizar YELLOW_8 — Sober Spaces and Local Bases

Translation of Mizar MML article YELLOW_8 (*Sober Spaces* / Baire spaces, irreducible closed sets,
sober spaces, cofinite topology, regular and locally compact spaces).

Covers all 6 definitions (Def1–Def6), all 28 theorems (th1–th28, 0 canceled), and registrations.
-/

@[expose] public section

namespace YELLOW_8

open PRE_TOPC (TopStruct)

private theorem subset_antisymm {A B : TarskiSet.{u}} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨hAB x, hBA x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem singleton_sub_iff {x A : TarskiSet.{u}} : TARSKI.singleton x ⊆ A ↔ x ∈ A :=
  ⟨fun h => h x (mem_singleton_iff.mpr rfl), fun hx _ hz => (mem_singleton_iff.mp hz) ▸ hx⟩

private theorem Cl_sub {X : TopStruct.{u}} {A : TarskiSet.{u}} : PRE_TOPC.Cl X A ⊆ X.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

private theorem compl_compl_eq {U A : TarskiSet.{u}} (hA : A ⊆ U) : U \ (U \ A) = A := by
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def5]
  exact ⟨fun ⟨hxU, hno⟩ => Classical.byContradiction fun h => hno ⟨hxU, h⟩,
    fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

private theorem isClosed_compl_of_open {Y : TopStruct.{u}} {G : TarskiSet.{u}}
    (hGY : G ⊆ Y.carrier) (hGop : PRE_TOPC.isOpen Y G) : PRE_TOPC.isClosed Y (Y.carrier \ G) := by
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  change PRE_TOPC.isOpen Y (Y.carrier \ (Y.carrier \ G))
  rw [compl_compl_eq hGY]; exact hGop

/-! ## Section 1: Finite subsets, COMPLEMENT, Intersect, bases, and Baire spaces (Th1–Th15, Def1–Def2) -/

/-- Mizar YELLOW_8:1 (Th1): Fin X is downward closed under inclusion. -/
theorem th1 {X A B : TarskiSet.{u}} (hA : A ∈ FINSUB_1.Fin X) (hBA : B ⊆ A) :
    B ∈ FINSUB_1.Fin X := by
  have hAfin : FINSET_1.isFinite A := FINSUB_1.mem_Fin_isFinite hA
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (FINSUB_1.th13 X A hA)
  have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
  have hBX : B ⊆ X := fun z hz => hAX z (hBA z hz)
  exact (FINSUB_1.def5 X B).mpr ⟨hBX, hBfin⟩

/-- Mizar YELLOW_8:2 (Th2): if F ⊆ Fin X, then meet F ∈ Fin X. -/
theorem th2 {X F : TarskiSet.{u}} (hF : F ⊆ FINSUB_1.Fin X) :
    SETFAM_1.meet F ∈ FINSUB_1.Fin X := by
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty]
    exact (FINSUB_1.def5 X _).mpr ⟨fun z hz => False.elim (not_mem_empty z hz), FINSET_1.empty_isFinite⟩
  · have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
      hFe (TARSKI.extensionality fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    rcases hex with ⟨A, hAF⟩
    exact th1 (hF A hAF) (SETFAM_1.th3 hAF)

/-- Mizar YELLOW_8:3 (Th3): F and COMPLEMENT F are equipotent. -/
theorem th3 {X F : TarskiSet.{u}} (hF : F ⊆ ZFMISC_1.bool X) :
    TARSKI.are_equipotent F (SETFAM_1.complement X F) := by
  let fn : TarskiSet.{u} → TarskiSet.{u} := fun A => X \ A
  have hval : ∀ A, A ∈ F → fn A ∈ SETFAM_1.complement X F := by
    intro A hAF
    have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF A hAF)
    have hfnX : fn A ⊆ X := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    rw [SETFAM_1.def7 hfnX]
    unfold SUBSET_1.compl
    change X \ (X \ A) ∈ F
    rw [compl_compl_eq hAX]; exact hAF
  let f := WAYBEL_2.mkFunc F (SETFAM_1.complement X F) fn
  have hf : FUNCT_2.isFunctionOf f F (SETFAM_1.complement X F) := WAYBEL_2.mkFunc_isFunctionOf hval
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · subst hFe
    have hce : SETFAM_1.complement X (∅ : TarskiSet.{u}) = ∅ := by
      apply TARSKI.extensionality; intro P
      constructor
      · intro hP; exact False.elim (not_mem_empty _ (((SETFAM_1.complement_sep X ∅).2 P).mp hP).2)
      · intro hP; exact False.elim (not_mem_empty P hP)
    rw [hce]; exact WELLORD2.are_equipotent_refl ∅
  · have hCne : SETFAM_1.complement X F ≠ (∅ : TarskiSet.{u}) := by
      have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
        hFe (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨A, hAF⟩
      exact fun he => not_mem_empty _ (he ▸ hval A hAF)
    have hdom : RELAT_1.dom f = F := hf.2.1 hCne
    have h11 : FUNCT_1.isOneToOne f := by
      intro x1 x2 hx1 hx2 heq
      have hx1F : x1 ∈ F := hdom ▸ hx1
      have hx2F : x2 ∈ F := hdom ▸ hx2
      rw [WAYBEL_2.mkFunc_apply hval hx1F, WAYBEL_2.mkFunc_apply hval hx2F] at heq
      have h1 : x1 ⊆ X := (ZFMISC_1.def1 X x1).mp (hF x1 hx1F)
      have h2 : x2 ⊆ X := (ZFMISC_1.def1 X x2).mp (hF x2 hx2F)
      rw [← compl_compl_eq h1, ← compl_compl_eq h2]
      exact congrArg (fun S => X \ S) heq
    have hrng : RELAT_1.rng f = SETFAM_1.complement X F := by
      apply subset_antisymm
      · intro y hy
        rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hpair⟩
        exact (ZFMISC_1.th87.mp (hf.1.2 (TARSKI.pair x y) hpair)).2
      · intro B hBC
        have hBX : B ⊆ X := (ZFMISC_1.def1 X B).mp ((SETFAM_1.complement_sep X F).1 B hBC)
        have hA : X \ B ∈ F := (SETFAM_1.def7 hBX).mp hBC
        have hAdom : X \ B ∈ RELAT_1.dom f := hdom.symm ▸ hA
        have hpair : TARSKI.pair (X \ B) B ∈ f := by
          have hp := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hAdom, rfl⟩
          rw [WAYBEL_2.mkFunc_apply hval hA] at hp
          change TARSKI.pair (X \ B) (X \ (X \ B)) ∈ f at hp
          rwa [compl_compl_eq hBX] at hp
        exact (RELAT_1.rng_iff f B).mpr ⟨X \ B, hpair⟩
    exact (WELLORD2.are_equipotent_fun F (SETFAM_1.complement X F)).mpr ⟨f, hf.1.1, h11, hdom, hrng⟩

/-- Mizar YELLOW_8:4 (Th4): equipotent sets preserve countability. -/
theorem th4 {X Y : TarskiSet.{u}} (heq : TARSKI.are_equipotent X Y)
    (hc : CARD_3.isCountable X) : CARD_3.isCountable Y := by
  unfold CARD_3.isCountable at *
  rw [← (CARD_1.th5 X Y).mp heq]; exact hc

/-- Mizar YELLOW_8:5: P' ∈ COMPLEMENT F ↔ P ∈ F (for P ⊆ X). -/
theorem th5 {X F P : TarskiSet.{u}} (hP : P ⊆ X) :
    SUBSET_1.compl X P ∈ SETFAM_1.complement X F ↔ P ∈ F := by
  have hPc : SUBSET_1.compl X P ⊆ X := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  rw [SETFAM_1.def7 hPc]
  unfold SUBSET_1.compl
  change X \ (X \ P) ∈ F ↔ P ∈ F
  rw [compl_compl_eq hP]

/-- Mizar YELLOW_8:6 (Th6): Intersect (COMPLEMENT F) = (union F)'. -/
theorem th6 {X F : TarskiSet.{u}} (hF : F ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X (SETFAM_1.complement X F) = SUBSET_1.compl X (TARSKI.union F) := by
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · subst hFe
    have hce : SETFAM_1.complement X (∅ : TarskiSet.{u}) = ∅ := by
      apply TARSKI.extensionality; intro P
      exact ⟨fun hP => False.elim (not_mem_empty _ (((SETFAM_1.complement_sep X ∅).2 P).mp hP).2),
        fun hP => False.elim (not_mem_empty P hP)⟩
    rw [hce, SETFAM_1.def9_empty]
    apply TARSKI.extensionality; intro x
    unfold SUBSET_1.compl
    simp only [XBOOLE_0.def5, TARSKI.def4]
    exact ⟨fun hx => ⟨hx, fun ⟨_, _, h⟩ => not_mem_empty _ h⟩, fun h => h.1⟩
  · have hCne : SETFAM_1.complement X F ≠ (∅ : TarskiSet.{u}) := by
      have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
        hFe (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨A, hAF⟩
      have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF A hAF)
      exact fun he => not_mem_empty _ (he ▸ (th5 hAX).mpr hAF)
    rw [SETFAM_1.def9 hCne]
    apply TARSKI.extensionality; intro x
    rw [SETFAM_1.def1 hCne]
    unfold SUBSET_1.compl
    simp only [XBOOLE_0.def5, TARSKI.def4]
    constructor
    · intro hall
      have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
        hFe (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨A0, hA0F⟩
      have hA0X : A0 ⊆ X := (ZFMISC_1.def1 X A0).mp (hF A0 hA0F)
      have hxX : x ∈ X := ((XBOOLE_0.def5 _ _ x).mp (hall (SUBSET_1.compl X A0) ((th5 hA0X).mpr hA0F))).1
      refine ⟨hxX, fun ⟨A, hxA, hAF⟩ => ?_⟩
      have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF A hAF)
      exact ((XBOOLE_0.def5 _ _ x).mp (hall (SUBSET_1.compl X A) ((th5 hAX).mpr hAF))).2 hxA
    · rintro ⟨hxX, hno⟩ B hBC
      have hBX : B ⊆ X := (ZFMISC_1.def1 X B).mp ((SETFAM_1.complement_sep X F).1 B hBC)
      have hAF : SUBSET_1.compl X B ∈ F := (SETFAM_1.def7 hBX).mp hBC
      exact Classical.byContradiction fun hnxB => hno ⟨SUBSET_1.compl X B, (XBOOLE_0.def5 _ _ x).mpr ⟨hxX, hnxB⟩, hAF⟩

/-- Mizar YELLOW_8:7 (Th7): union (COMPLEMENT F) = (Intersect F)'. -/
theorem th7 {X F : TarskiSet.{u}} (hF : F ⊆ ZFMISC_1.bool X) :
    TARSKI.union (SETFAM_1.complement X F) = SUBSET_1.compl X (SETFAM_1.Intersect X F) := by
  have hCF : SETFAM_1.complement X F ⊆ ZFMISC_1.bool X := SETFAM_1.complement_isSubsetFamily X F
  have h1 := th6 hCF
  rw [SETFAM_1.complement_involutive hF] at h1
  have hunX : TARSKI.union (SETFAM_1.complement X F) ⊆ X := by
    intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨B, hxB, hBC⟩
    exact (ZFMISC_1.def1 X B).mp (hCF B hBC) x hxB
  rw [h1]
  unfold SUBSET_1.compl
  exact (compl_compl_eq hunX).symm

/-- Mizar YELLOW_8:8: characterization of Cl B as the smallest closed superset of B. -/
theorem th8 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hAT : A ⊆ T.carrier) (hBA : B ⊆ A) (hAcl : PRE_TOPC.isClosed T A)
    (hmin : ∀ C, C ⊆ T.carrier → B ⊆ C → PRE_TOPC.isClosed T C → A ⊆ C) :
    A = PRE_TOPC.Cl T B := by
  have hBT : B ⊆ T.carrier := fun z hz => hAT z (hBA z hz)
  have hClCl : PRE_TOPC.isClosed T (PRE_TOPC.Cl T B) :=
    (PRE_TOPC.th22 Cl_sub).2 hT PRE_TOPC.Cl_idempotent
  have h1 : A ⊆ PRE_TOPC.Cl T B := hmin _ Cl_sub (PRE_TOPC.th18 hBT) hClCl
  have h2 : PRE_TOPC.Cl T B ⊆ A := by
    have hm := PRE_TOPC.th19 (T := T) hBA
    rwa [(PRE_TOPC.th22 hAT).1 hAcl] at hm
  exact subset_antisymm h1 h2

/-- Mizar YELLOW_8:9 (Th9): for a Basis B of T and open V, V = union { G ∈ B | G ⊆ V }. -/
theorem th9 {T : TopStruct.{u}} {B V : TarskiSet.{u}} (hB : CANTOR_1.isBasis T B)
    (hVop : PRE_TOPC.isOpen T V) :
    V = TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun G => G ∈ B ∧ G ⊆ V)) := by
  rcases (CANTOR_1.def1 hB.1).mp (hB.2.2 V hVop) with ⟨Y, _, hYB, hVY⟩
  apply subset_antisymm
  · intro x hxV
    rw [hVY, TARSKI.def4] at hxV
    rcases hxV with ⟨G, hxG, hGY⟩
    have hGB : G ∈ B := hYB G hGY
    have hGV : G ⊆ V := fun z hz => hVY.symm ▸ (TARSKI.def4 Y z).mpr ⟨G, hz, hGY⟩
    exact (TARSKI.def4 _ x).mpr ⟨G, hxG, (AXIOMS.sep_iff _ _ G).mpr ⟨hB.1 G hGB, hGB, hGV⟩⟩
  · intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨G, hxG, hGmem⟩
    exact ((AXIOMS.sep_iff _ _ G).mp hGmem).2.2 x hxG

/-- Mizar YELLOW_8:10 (Th10): every member of a Basis of T is open. -/
theorem th10 {T : TopStruct.{u}} {B S : TarskiSet.{u}} (hB : CANTOR_1.isBasis T B)
    (hSB : S ∈ B) : PRE_TOPC.isOpen T S :=
  hB.2.1 S hSB

/-- Mizar YELLOW_8:11: for a Basis B of a TopSpace T, Int V = union { G ∈ B | G ⊆ V }. -/
theorem th11 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {B V : TarskiSet.{u}}
    (hB : CANTOR_1.isBasis T B) (hVT : V ⊆ T.carrier) :
    TOPS_1.Int T V = TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun G => G ∈ B ∧ G ⊆ V)) := by
  rw [th9 hB (TOPS_1.Int_isOpen hT V)]
  congr 1
  apply TARSKI.extensionality; intro G
  simp only [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hGb, hGB, hGInt⟩
    exact ⟨hGb, hGB, fun z hz => TOPS_1.th16 hVT z (hGInt z hz)⟩
  · rintro ⟨hGb, hGB, hGV⟩
    have hGT : G ⊆ T.carrier := (ZFMISC_1.def1 T.carrier G).mp hGb
    exact ⟨hGb, hGB, TOPS_1.th24 hT hGT (th10 hB hGB) hGV⟩

/-- Mizar YELLOW_8:def 1: F is an x-quasi_basis in T. -/
def isQuasiBasisAt (T : TopStruct.{u}) (x F : TarskiSet.{u}) : Prop :=
  x ∈ SETFAM_1.Intersect T.carrier F ∧
  ∀ S, S ⊆ T.carrier → PRE_TOPC.isOpen T S → x ∈ S → ∃ V, V ∈ F ∧ V ⊆ S

/-- Mizar YELLOW_8 mode Basis of x: an open x-quasi_basis subset-family of T. -/
def isBasisAt (T : TopStruct.{u}) (x F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool T.carrier ∧ TOPS_2.isOpenFamily T F ∧ isQuasiBasisAt T x F

/-- Mizar YELLOW_8:12 (Th12): every V in a Basis of x is open and contains x. -/
theorem th12 {T : TopStruct.{u}} {x B V : TarskiSet.{u}} (hB : isBasisAt T x B) (hVB : V ∈ B) :
    PRE_TOPC.isOpen T V ∧ x ∈ V := by
  refine ⟨hB.2.1 V hVB, ?_⟩
  have hBne : B ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty V (he ▸ hVB)
  have hxMeet : x ∈ SETFAM_1.meet B := (SETFAM_1.def9 hBne) ▸ hB.2.2.1
  exact (SETFAM_1.def1 hBne).mp hxMeet V hVB

/-- Mizar YELLOW_8:13: for a Basis B of x and open V with x ∈ V, ∃ W ∈ B, W ⊆ V. -/
theorem th13 {T : TopStruct.{u}} {x B V : TarskiSet.{u}} (hB : isBasisAt T x B)
    (hVT : V ⊆ T.carrier) (hxV : x ∈ V) (hVop : PRE_TOPC.isOpen T V) :
    ∃ W, W ∈ B ∧ W ⊆ V :=
  hB.2.2.2 V hVT hVop hxV

/-- Mizar YELLOW_8:14: if P ⊆ T.topology and every x ∈ T has a Basis B ⊆ P, then P is a Basis of T. -/
theorem th14 {T : TopStruct.{u}} {P : TarskiSet.{u}} (hPtop : P ⊆ T.topology)
    (hloc : ∀ x, x ∈ T.carrier → ∃ B, isBasisAt T x B ∧ B ⊆ P) :
    CANTOR_1.isBasis T P := by
  have hPbool : P ⊆ ZFMISC_1.bool T.carrier := fun S hS => T.topology_family S (hPtop S hS)
  refine ⟨hPbool, hPtop, fun V hVop => ?_⟩
  have hVT : V ⊆ T.carrier := (ZFMISC_1.def1 T.carrier V).mp (T.topology_family V hVop)
  let Y := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun W => W ∈ P ∧ W ⊆ V)
  refine (CANTOR_1.def1 hPbool).mpr ⟨Y, fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1,
    fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.1, ?_⟩
  apply subset_antisymm
  · intro x hxV
    rcases hloc x (hVT x hxV) with ⟨B, hB, hBP⟩
    rcases th13 hB hVT hxV hVop with ⟨W, hWB, hWV⟩
    have hxW : x ∈ W := (th12 hB hWB).2
    have hWP : W ∈ P := hBP W hWB
    exact (TARSKI.def4 Y x).mpr ⟨W, hxW, (AXIOMS.sep_iff _ _ W).mpr ⟨hPbool W hWP, hWP, hWV⟩⟩
  · intro x hx
    rcases (TARSKI.def4 Y x).mp hx with ⟨W, hxW, hWY⟩
    exact ((AXIOMS.sep_iff _ _ W).mp hWY).2.2 x hxW

/-- Mizar YELLOW_8:def 2: T is a Baire space. -/
def isBaire (T : TopStruct.{u}) : Prop :=
  ∀ F, F ⊆ ZFMISC_1.bool T.carrier → CARD_3.isCountable F →
    (∀ S, S ∈ F → TOPS_3.isEverywhereDense T S) →
    TOPS_1.isDense T (SETFAM_1.Intersect T.carrier F)

/-- Helper: S is nowhere dense iff S' is everywhere dense. -/
private theorem nowhereDense_iff_compl_everywhereDense {T : TopStruct.{u}}
    (_hT : PRE_TOPC.isTopSpace T) {S : TarskiSet.{u}} (hST : S ⊆ T.carrier) :
    TOPS_1.isNowhereDense T S ↔ TOPS_3.isEverywhereDense T (SUBSET_1.compl T.carrier S) := by
  have h := TOPS_3.th40 (X := T) (A := S) hST
  unfold SUBSET_1.compl PRE_TOPC.compl STRUCT_0.wholeSubset at h
  exact h

/-- Mizar YELLOW_8:15: T is Baire iff every countable union of nowhere dense subsets is boundary. -/
theorem th15 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    isBaire T ↔
      ∀ F, F ⊆ ZFMISC_1.bool T.carrier → CARD_3.isCountable F →
        (∀ S, S ∈ F → TOPS_1.isNowhereDense T S) →
        TOPS_1.isBoundary T (TARSKI.union F) := by
  constructor
  · intro hBaire F hF hFc hFnd
    have hCFsub : SETFAM_1.complement T.carrier F ⊆ ZFMISC_1.bool T.carrier :=
      SETFAM_1.complement_isSubsetFamily T.carrier F
    have hCFc : CARD_3.isCountable (SETFAM_1.complement T.carrier F) := th4 (th3 hF) hFc
    have hCFed : ∀ S, S ∈ SETFAM_1.complement T.carrier F → TOPS_3.isEverywhereDense T S := by
      intro S hS
      have hST : S ⊆ T.carrier := (ZFMISC_1.def1 T.carrier S).mp (hCFsub S hS)
      have hScF : SUBSET_1.compl T.carrier S ∈ F := (SETFAM_1.def7 hST).mp hS
      have hScT : SUBSET_1.compl T.carrier S ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have h1 := (nowhereDense_iff_compl_everywhereDense hT hScT).mp (hFnd _ hScF)
      unfold SUBSET_1.compl at h1
      change TOPS_3.isEverywhereDense T (T.carrier \ (T.carrier \ S)) at h1
      rwa [compl_compl_eq hST] at h1
    have hdense := hBaire (SETFAM_1.complement T.carrier F) hCFsub hCFc hCFed
    rw [th6 hF] at hdense
    exact hdense
  · intro hBnd F hF hFc hFed
    have hCFsub : SETFAM_1.complement T.carrier F ⊆ ZFMISC_1.bool T.carrier :=
      SETFAM_1.complement_isSubsetFamily T.carrier F
    have hCFc : CARD_3.isCountable (SETFAM_1.complement T.carrier F) := th4 (th3 hF) hFc
    have hCFnd : ∀ S, S ∈ SETFAM_1.complement T.carrier F → TOPS_1.isNowhereDense T S := by
      intro S hS
      have hST : S ⊆ T.carrier := (ZFMISC_1.def1 T.carrier S).mp (hCFsub S hS)
      have hScF : SUBSET_1.compl T.carrier S ∈ F := (SETFAM_1.def7 hST).mp hS
      exact (nowhereDense_iff_compl_everywhereDense hT hST).mpr (hFed _ hScF)
    have hb := hBnd (SETFAM_1.complement T.carrier F) hCFsub hCFc hCFnd
    rw [th7 hF] at hb
    unfold TOPS_1.isBoundary at hb
    have hIntSub : SETFAM_1.Intersect T.carrier F ⊆ T.carrier := by
      by_cases hFe : F = (∅ : TarskiSet.{u})
      · rw [hFe, SETFAM_1.def9_empty]
      · rw [SETFAM_1.def9 hFe]
        have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
          hFe (TARSKI.extensionality fun z =>
            ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
        rcases hex with ⟨A, hAF⟩
        exact fun z hz => (ZFMISC_1.def1 T.carrier A).mp (hF A hAF) z (SETFAM_1.th3 hAF z hz)
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset SUBSET_1.compl at hb
    change TOPS_1.isDense T (T.carrier \ (T.carrier \ SETFAM_1.Intersect T.carrier F)) at hb
    rwa [compl_compl_eq hIntSub] at hb


/-! ## Section 2: Sober spaces (Def3–Def5, Th16–Th24) -/

/-- Mizar YELLOW_8:def 3: S is irreducible. -/
def isIrreducible (T : TopStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  S ≠ (∅ : TarskiSet.{u}) ∧ S ⊆ T.carrier ∧ PRE_TOPC.isClosed T S ∧
  ∀ S1 S2, S1 ⊆ T.carrier → S2 ⊆ T.carrier → PRE_TOPC.isClosed T S1 → PRE_TOPC.isClosed T S2 →
    S = S1 ∪ S2 → S1 = S ∨ S2 = S

/-- Mizar YELLOW_8:def 4: p is_dense_point_of S. -/
def isDensePointOf (T : TopStruct.{u}) (p S : TarskiSet.{u}) : Prop :=
  p ∈ S ∧ S ⊆ PRE_TOPC.Cl T (TARSKI.singleton p)

private theorem singleton_sub_carrier {T : TopStruct.{u}} {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    TARSKI.singleton p ⊆ T.carrier := singleton_sub_iff.mpr hp

private theorem singleton_ne_empty (p : TarskiSet.{u}) : TARSKI.singleton p ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty p (h ▸ mem_singleton_iff.mpr rfl)

private theorem union_sub_carrier {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) : A ∪ B ⊆ T.carrier :=
  XBOOLE_1.th8 hA hB

/-- Mizar YELLOW_8:16: a closed set with a dense point p equals Cl {p}. -/
theorem th16 {T : TopStruct.{u}} {S p : TarskiSet.{u}} (_hp : p ∈ T.carrier)
    (hScl : PRE_TOPC.isClosed T S) (hd : isDensePointOf T p S) :
    S = PRE_TOPC.Cl T (TARSKI.singleton p) := by
  have hpS : TARSKI.singleton p ⊆ S := singleton_sub_iff.mpr hd.1
  have hST : S ⊆ T.carrier := fun z hz => Cl_sub z (hd.2 z hz)
  have h := TOPS_1.th5 (GX := T) hST hScl hpS
  exact subset_antisymm hd.2 h

/-- Mizar YELLOW_8:17 (Th17): Cl {p} is irreducible. -/
theorem th17 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {p : TarskiSet.{u}}
    (hp : p ∈ T.carrier) : isIrreducible T (PRE_TOPC.Cl T (TARSKI.singleton p)) := by
  have hsing := singleton_sub_carrier hp
  have hpCl : p ∈ PRE_TOPC.Cl T (TARSKI.singleton p) :=
    PRE_TOPC.th18 hsing p (mem_singleton_iff.mpr rfl)
  refine ⟨?_, Cl_sub, (PRE_TOPC.th22 Cl_sub).2 hT PRE_TOPC.Cl_idempotent, ?_⟩
  · intro h; exact not_mem_empty p (h ▸ hpCl)
  · intro S1 S2 hS1 hS2 hS1cl hS2cl heq
    have hpU : p ∈ S1 ∪ S2 := heq ▸ hpCl
    have hsub1 : S1 ⊆ PRE_TOPC.Cl T (TARSKI.singleton p) := heq ▸ XBOOLE_1.th7
    have hsub2 : S2 ⊆ PRE_TOPC.Cl T (TARSKI.singleton p) :=
      heq ▸ fun x hx => (XBOOLE_0.def3 S1 S2 x).mpr (Or.inr hx)
    rcases (XBOOLE_0.def3 S1 S2 p).mp hpU with h | h
    · exact Or.inl (subset_antisymm hsub1 (TOPS_1.th5 hS1 hS1cl (singleton_sub_iff.mpr h)))
    · exact Or.inr (subset_antisymm hsub2 (TOPS_1.th5 hS2 hS2cl (singleton_sub_iff.mpr h)))

/-- Registration: an irreducible subset exists in a non-empty topological space. -/
theorem irreducible_exists {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ S, S ⊆ T.carrier ∧ isIrreducible T S := by
  rcases XBOOLE_0.th7 hne with ⟨p, hp⟩
  exact ⟨_, Cl_sub, th17 hT hp⟩

/-- Mizar YELLOW_8:def 5: T is sober. -/
def isSober (T : TopStruct.{u}) : Prop :=
  ∀ S, S ⊆ T.carrier → isIrreducible T S →
    ∃ p, p ∈ T.carrier ∧ isDensePointOf T p S ∧
      ∀ q, q ∈ T.carrier → isDensePointOf T q S → p = q

/-- Mizar YELLOW_8:18 (Th18): p is a dense point of Cl {p}. -/
theorem th18 {T : TopStruct.{u}} {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    isDensePointOf T p (PRE_TOPC.Cl T (TARSKI.singleton p)) :=
  ⟨PRE_TOPC.th18 (singleton_sub_carrier hp) p (mem_singleton_iff.mpr rfl), fun _ h => h⟩

/-- Mizar YELLOW_8:19 (Th19): p is a dense point of {p}. -/
theorem th19 {T : TopStruct.{u}} {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    isDensePointOf T p (TARSKI.singleton p) :=
  ⟨mem_singleton_iff.mpr rfl, PRE_TOPC.th18 (singleton_sub_carrier hp)⟩

private theorem diff_eq_inter_compl {U A B : TarskiSet.{u}} (hA : A ⊆ U) :
    A \ B = A ∩ (U \ B) := by
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def4, XBOOLE_0.def5]
  exact ⟨fun ⟨hxA, hxB⟩ => ⟨hxA, hA x hxA, hxB⟩, fun ⟨hxA, _, hxB⟩ => ⟨hxA, hxB⟩⟩

/-- Mizar YELLOW_8:20 (Th20): F \ G is closed when G is open and F is closed. -/
theorem th20 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {G F : TarskiSet.{u}}
    (hGT : G ⊆ T.carrier) (hFT : F ⊆ T.carrier)
    (hGop : PRE_TOPC.isOpen T G) (hFcl : PRE_TOPC.isClosed T F) :
    PRE_TOPC.isClosed T (F \ G) := by
  rw [diff_eq_inter_compl hFT]
  have hGc : PRE_TOPC.isClosed T (T.carrier \ G) := isClosed_compl_of_open hGT hGop
  exact TOPS_1.th8 hT hFcl hGc

/-- Mizar YELLOW_8:21 (Th21): an irreducible subset of a Hausdorff space is trivial. -/
theorem th21 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hH : PRE_TOPC.isT2 T)
    {S : TarskiSet.{u}} (hS : isIrreducible T S) : ZFMISC_1.isTrivial S := by
  have hneT : ¬ XBOOLE_0.isEmpty T.carrier := fun h =>
    hS.1 (TARSKI.extensionality fun z =>
      ⟨fun hz => False.elim ((XBOOLE_0.def1 _).mp h ⟨z, hS.2.1 z hz⟩),
        fun hz => False.elim (not_mem_empty z hz)⟩)
  have pt : ∀ x, x ∈ T.carrier → PRE_TOPC.isPoint x T.toOneSorted := fun x hx =>
    (SUBSET_1.isElement_iff_mem hneT).mpr hx
  apply Classical.byContradiction
  intro hntr
  rcases SUBSET_1.th45 hS.2.1 hntr with ⟨x, y, _, _, hxS, hyS, hxy⟩
  rcases hH x y (pt x (hS.2.1 x hxS)) (pt y (hS.2.1 y hyS)) hxy with
    ⟨W, V, hWT, hVT, hWop, hVop, hxW, hyV, hWV⟩
  have hS1 : S \ W ⊆ T.carrier := fun z hz => hS.2.1 z ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hS2 : S \ V ⊆ T.carrier := fun z hz => hS.2.1 z ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hS1cl : PRE_TOPC.isClosed T (S \ W) := th20 hT hWT hS.2.1 hWop hS.2.2.1
  have hS2cl : PRE_TOPC.isClosed T (S \ V) := th20 hT hVT hS.2.1 hVop hS.2.2.1
  have hne1 : S \ W ≠ S := fun h =>
    ((XBOOLE_0.def5 _ _ x).mp (h.symm ▸ hxS)).2 hxW
  have hne2 : S \ V ≠ S := fun h =>
    ((XBOOLE_0.def5 _ _ y).mp (h.symm ▸ hyS)).2 hyV
  have hunion : S = (S \ W) ∪ (S \ V) := by
    rw [← XBOOLE_1.th54, hWV]
    apply TARSKI.extensionality; intro z
    simp only [XBOOLE_0.def5]
    exact ⟨fun hz => ⟨hz, not_mem_empty z⟩, fun h => h.1⟩
  rcases hS.2.2.2 (S \ W) (S \ V) hS1 hS2 hS1cl hS2cl hunion with h | h
  · exact hne1 h
  · exact hne2 h

/-- Registration: irreducible subsets of Hausdorff spaces are trivial. -/
theorem irreducible_trivial_of_hausdorff {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hH : PRE_TOPC.isT2 T) {S : TarskiSet.{u}} (hS : isIrreducible T S) :
    ZFMISC_1.isTrivial S :=
  th21 hT hH hS

/-- Mizar YELLOW_8:22 (Th22): every Hausdorff space is sober. -/
theorem th22 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hH : PRE_TOPC.isT2 T)
    (_hne : T.carrier ≠ (∅ : TarskiSet.{u})) : isSober T := by
  intro S hST hS
  have htr := th21 hT hH hS
  have hSne : ¬ XBOOLE_0.isEmpty S := fun h => hS.1 (XBOOLE_0.empty_eq h)
  rcases SUBSET_1.th46 hSne htr with ⟨d, _, hSd⟩
  have hdS : d ∈ S := hSd ▸ mem_singleton_iff.mpr rfl
  have hdT : d ∈ T.carrier := hST d hdS
  refine ⟨d, hdT, ?_, ?_⟩
  · rw [hSd]; exact th19 hdT
  · intro q _ hq
    exact (mem_singleton_iff.mp (hSd ▸ hq.1)).symm

/-- Registration: Hausdorff spaces are sober. -/
theorem hausdorff_sober {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hH : PRE_TOPC.isT2 T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) : isSober T :=
  th22 hT hH hne

/-- Mizar YELLOW_8:23 (Th23): T is T_0 iff points with equal singleton closures are equal. -/
theorem th23 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT0 T ↔
      ∀ p q, p ∈ T.carrier → q ∈ T.carrier →
        PRE_TOPC.Cl T (TARSKI.singleton p) = PRE_TOPC.Cl T (TARSKI.singleton q) → p = q := by
  rw [TSP_1.isT0_iff_Cl_ne hT hne]
  constructor
  · intro h p q hp hq heq
    exact Classical.byContradiction fun hpq => h p q hp hq hpq heq
  · intro h p q hp hq hpq heq
    exact hpq (h p q hp hq heq)

/-- Mizar YELLOW_8:24 (Th24): every sober space is T_0. -/
theorem th24 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) (hs : isSober T) : PRE_TOPC.isT0 T := by
  refine (th23 hT hne).mpr ?_
  intro p q hp hq heq
  rcases hs _ Cl_sub (th17 hT hp) with ⟨r, _, _, huniq⟩
  have h1 : p = r := (huniq p hp (th18 hp)).symm
  have h2 : q = r := (huniq q hq (heq ▸ th18 hq)).symm
  exact h1.trans h2.symm

/-- Registration: sober spaces are T_0. -/
theorem sober_T0 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) (hs : isSober T) : PRE_TOPC.isT0 T :=
  th24 hT hne hs


/-! ## Section 3: The cofinite topology (Def6, Th25–Th26) -/

/-- The family {X} ∪ Fin X of closed sets of the cofinite topology. -/
noncomputable def cofinClosed (X : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.singleton X ∪ FINSUB_1.Fin X

private theorem cofinClosed_family (X : TarskiSet.{u}) :
    cofinClosed X ⊆ ZFMISC_1.bool X := by
  intro A hA
  rcases (XBOOLE_0.def3 _ _ A).mp hA with h | h
  · exact (mem_singleton_iff.mp h) ▸ (ZFMISC_1.def1 X X).mpr (fun _ hz => hz)
  · exact FINSUB_1.th13 X A h

/-- Mizar YELLOW_8:def 6: the cofinite topology on X. -/
noncomputable def CofinTop (X : TarskiSet.{u}) : TopStruct.{u} where
  carrier := X
  topology := SETFAM_1.complement X (cofinClosed X)
  topology_family := (SETFAM_1.complement_sep X _).1

theorem CofinTop_carrier (X : TarskiSet.{u}) : (CofinTop X).carrier = X := rfl

/-- Open sets of the cofinite topology are ∅ and the complements of finite sets. -/
private theorem cofin_open_iff {X G : TarskiSet.{u}} :
    G ∈ (CofinTop X).topology ↔
      G = (∅ : TarskiSet.{u}) ∨ (G ⊆ X ∧ SUBSET_1.compl X G ∈ FINSUB_1.Fin X) := by
  have htop : (CofinTop X).topology =
      SETFAM_1.complement X (TARSKI.singleton X) ∪
        SETFAM_1.complement X (FINSUB_1.Fin X) :=
    SETFAM_1.th39 (D := X) (F := TARSKI.singleton X) (G := FINSUB_1.Fin X)
      (fun A hA => (ZFMISC_1.th68 (A := X)) A hA) (FINSUB_1.th13 X)
  have hsing : SETFAM_1.complement X (TARSKI.singleton X) =
      TARSKI.singleton (∅ : TarskiSet.{u}) :=
    SETFAM_1.th40 (fun A hA => (ZFMISC_1.th68 (A := X)) A hA) rfl
  rw [htop, hsing]
  constructor
  · intro hG
    rcases (XBOOLE_0.def3 _ _ G).mp hG with h | h
    · exact Or.inl (mem_singleton_iff.mp h)
    · have hs := ((SETFAM_1.complement_sep X (FINSUB_1.Fin X)).2 G).mp h
      exact Or.inr ⟨(ZFMISC_1.def1 X G).mp hs.1, hs.2⟩
  · rintro (h | ⟨hGX, hfin⟩)
    · exact (XBOOLE_0.def3 _ _ G).mpr (Or.inl (mem_singleton_iff.mpr h))
    · exact (XBOOLE_0.def3 _ _ G).mpr (Or.inr
        (((SETFAM_1.complement_sep X (FINSUB_1.Fin X)).2 G).mpr
          ⟨(ZFMISC_1.def1 X G).mpr hGX, hfin⟩))

private theorem empty_mem_Fin (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X _).mpr ⟨fun z hz => False.elim (not_mem_empty z hz), FINSET_1.empty_isFinite⟩

private theorem compl_self (X : TarskiSet.{u}) : SUBSET_1.compl X X = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro z
  simp only [SUBSET_1.compl, XBOOLE_0.def5]
  exact ⟨fun h => False.elim (h.2 h.1), fun h => False.elim (not_mem_empty z h)⟩

private theorem compl_empty (X : TarskiSet.{u}) : SUBSET_1.compl X (∅ : TarskiSet.{u}) = X := by
  apply TARSKI.extensionality; intro z
  simp only [SUBSET_1.compl, XBOOLE_0.def5]
  exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty z⟩⟩

private theorem open_sub {X G : TarskiSet.{u}} (hG : G ∈ (CofinTop X).topology) : G ⊆ X := by
  rcases cofin_open_iff.mp hG with h | h
  · rw [h]; exact fun z hz => False.elim (not_mem_empty z hz)
  · exact h.1

/-- Registration: the cofinite topology is a topological space. -/
theorem CofinTop_isTopSpace (X : TarskiSet.{u}) : PRE_TOPC.isTopSpace (CofinTop X) := by
  refine ⟨?_, ?_, ?_⟩
  · refine cofin_open_iff.mpr (Or.inr ⟨fun _ h => h, ?_⟩)
    rw [show (CofinTop X).carrier = X from rfl, compl_self]
    exact empty_mem_Fin X
  · intro a _hafam hasub
    by_cases hall : ∀ G, G ∈ a → G = (∅ : TarskiSet.{u})
    · exact cofin_open_iff.mpr (Or.inl (by
      apply TARSKI.extensionality; intro z
      constructor
      · intro hz
        rcases (TARSKI.def4 a z).mp hz with ⟨G, hzG, hGa⟩
        exact False.elim (not_mem_empty z (hall G hGa ▸ hzG))
      · intro hz; exact False.elim (not_mem_empty z hz)))
    · refine cofin_open_iff.mpr (Or.inr ?_)
      have hex : ∃ G0, G0 ∈ a ∧ G0 ≠ (∅ : TarskiSet.{u}) := Classical.byContradiction fun hno =>
        hall fun G hGa => Classical.byContradiction fun hGne => hno ⟨G, hGa, hGne⟩
      rcases hex with ⟨G0, hG0a, hG0ne⟩
      have hG0 := hasub G0 hG0a
      have hG0fin : SUBSET_1.compl X G0 ∈ FINSUB_1.Fin X := by
        rcases cofin_open_iff.mp hG0 with h | h
        · exact False.elim (hG0ne h)
        · exact h.2
      have hunionX : TARSKI.union a ⊆ X := by
        intro z hz
        rcases (TARSKI.def4 a z).mp hz with ⟨G, hzG, hGa⟩
        exact open_sub (hasub G hGa) z hzG
      refine ⟨hunionX, th1 hG0fin ?_⟩
      intro z hz
      have hzc := (XBOOLE_0.def5 X _ z).mp hz
      refine (XBOOLE_0.def5 X G0 z).mpr ⟨hzc.1, fun hzG0 => hzc.2 ?_⟩
      exact (TARSKI.def4 a z).mpr ⟨G0, hzG0, hG0a⟩
  · intro a b _ha _hb hao hbo
    by_cases hab : a ∩ b = (∅ : TarskiSet.{u})
    · exact cofin_open_iff.mpr (Or.inl hab)
    · refine cofin_open_iff.mpr (Or.inr ?_)
      have hane : a ≠ (∅ : TarskiSet.{u}) := fun h => hab (TARSKI.extensionality fun z => ⟨fun hz => ((XBOOLE_0.def4 _ _ z).mp hz).1 |> (h ▸ ·), fun hz => False.elim (not_mem_empty z hz)⟩)
      have hbne : b ≠ (∅ : TarskiSet.{u}) := fun h => hab (TARSKI.extensionality fun z => ⟨fun hz => ((XBOOLE_0.def4 _ _ z).mp hz).2 |> (h ▸ ·), fun hz => False.elim (not_mem_empty z hz)⟩)
      have hafin : SUBSET_1.compl X a ∈ FINSUB_1.Fin X := by
        rcases cofin_open_iff.mp hao with h | h
        · exact False.elim (hane h)
        · exact h.2
      have hbfin : SUBSET_1.compl X b ∈ FINSUB_1.Fin X := by
        rcases cofin_open_iff.mp hbo with h | h
        · exact False.elim (hbne h)
        · exact h.2
      have haX := open_sub hao
      have hbX := open_sub hbo
      refine ⟨fun z hz => haX z ((XBOOLE_0.def4 a b z).mp hz).1, ?_⟩
      have hunion : SUBSET_1.compl X a ∪ SUBSET_1.compl X b ∈ FINSUB_1.Fin X :=
        ((FINSUB_1.th1 (FINSUB_1.Fin X)).mp (FINSUB_1.Fin_isPreBoolean X) _ _ hafin hbfin).1
      have heq : SUBSET_1.compl X (a ∩ b) = SUBSET_1.compl X a ∪ SUBSET_1.compl X b := by
        unfold SUBSET_1.compl; exact XBOOLE_1.th54
      rw [heq]; exact hunion


private theorem compl_mem_cofinClosed {X P : TarskiSet.{u}} (hPX : P ⊆ X)
    (h : SUBSET_1.compl X P ∈ (CofinTop X).topology) : P ∈ cofinClosed X := by
  have hc : SUBSET_1.compl X P ⊆ X := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hmem : SUBSET_1.compl X (SUBSET_1.compl X P) ∈ cofinClosed X :=
    (((SETFAM_1.complement_sep X (cofinClosed X)).2 _).mp h).2
  have heq : SUBSET_1.compl X (SUBSET_1.compl X P) = P := compl_compl_eq hPX
  exact heq ▸ hmem

private theorem mem_cofinClosed_compl {X P : TarskiSet.{u}} (hPX : P ⊆ X)
    (h : P ∈ cofinClosed X) : SUBSET_1.compl X P ∈ (CofinTop X).topology := by
  have hc : SUBSET_1.compl X P ⊆ X := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  refine ((SETFAM_1.complement_sep X (cofinClosed X)).2 _).mpr ⟨(ZFMISC_1.def1 X _).mpr hc, ?_⟩
  have heq : SUBSET_1.compl X (SUBSET_1.compl X P) = P := compl_compl_eq hPX
  rw [heq]; exact h

/-- Mizar YELLOW_8:25 (Th25): closed subsets of CofinTop X are X itself or finite. -/
theorem th25 {X P : TarskiSet.{u}} (hPX : P ⊆ X) :
    PRE_TOPC.isClosed (CofinTop X) P ↔ P = X ∨ FINSET_1.isFinite P := by
  constructor
  · intro hcl
    have hop : SUBSET_1.compl X P ∈ (CofinTop X).topology := hcl
    have hmem := compl_mem_cofinClosed hPX hop
    rcases (XBOOLE_0.def3 _ _ P).mp hmem with h | h
    · exact Or.inl (mem_singleton_iff.mp h)
    · exact Or.inr ((FINSUB_1.def5 X P).mp h).2
  · intro h
    have hmem : P ∈ cofinClosed X := by
      rcases h with h | h
      · exact (XBOOLE_0.def3 _ _ P).mpr (Or.inl (mem_singleton_iff.mpr h))
      · exact (XBOOLE_0.def3 _ _ P).mpr (Or.inr ((FINSUB_1.def5 X P).mpr ⟨hPX, h⟩))
    exact mem_cofinClosed_compl hPX hmem

/-- Mizar YELLOW_8:26 (Th26): in a T_1 space, Cl {p} = {p}. -/
theorem th26 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT1 : PRE_TOPC.isT1 T)
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    PRE_TOPC.Cl T (TARSKI.singleton p) = TARSKI.singleton p := by
  have hcl : PRE_TOPC.isClosed T (TARSKI.singleton p) :=
    (URYSOHN1.th19 hT hne).mp hT1 p hp
  exact (PRE_TOPC.th22 (singleton_sub_carrier hp)).1 hcl

/-- Registration: the cofinite topology on a non-empty set is T_1. -/
theorem CofinTop_T1 {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT1 (CofinTop X) := by
  refine (URYSOHN1.th19 (CofinTop_isTopSpace X) hne).mpr ?_
  intro p hp
  have hpX : p ∈ X := hp
  exact (th25 (singleton_sub_carrier (T := CofinTop X) hpX)).mpr (Or.inr (FINSET_1.lm1 p))

private theorem infinite_union_infinite {A B : TarskiSet.{u}} (h : FINSET_1.isInfinite (A ∪ B)) :
    FINSET_1.isInfinite A ∨ FINSET_1.isInfinite B := by
  apply Classical.byContradiction
  intro hno
  have hA : FINSET_1.isFinite A := Classical.byContradiction fun hA => hno (Or.inl hA)
  have hB : FINSET_1.isFinite B := Classical.byContradiction fun hB => hno (Or.inr hB)
  exact h (FINSET_1.union_isFinite hA hB)

/-- Registration: the cofinite topology on an infinite set is not sober. -/
theorem CofinTop_not_sober {X : TarskiSet.{u}} (hinf : FINSET_1.isInfinite X) :
    ¬ isSober (CofinTop X) := by
  intro hs
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => hinf (h ▸ FINSET_1.empty_isFinite)
  have hXT : X ⊆ (CofinTop X).carrier := fun _ h => h
  have hclosed : PRE_TOPC.isClosed (CofinTop X) X := (th25 (fun _ h => h)).mpr (Or.inl rfl)
  have hirr : isIrreducible (CofinTop X) X := by
    refine ⟨hXne, hXT, hclosed, ?_⟩
    intro S1 S2 hS1 hS2 hS1cl hS2cl heq
    apply Classical.byContradiction
    intro hno
    have hn1 : S1 ≠ X := fun h => hno (Or.inl h)
    have hn2 : S2 ≠ X := fun h => hno (Or.inr h)
    have hf1 : FINSET_1.isFinite S1 := ((th25 hS1).mp hS1cl).resolve_left hn1
    have hf2 : FINSET_1.isFinite S2 := ((th25 hS2).mp hS2cl).resolve_left hn2
    exact hinf (heq ▸ FINSET_1.union_isFinite hf1 hf2)
  rcases hs X hXT hirr with ⟨p, hp, hd, _⟩
  have hpX : p ∈ X := hp
  have hcl := th26 (CofinTop_isTopSpace X) hXne (CofinTop_T1 hXne) hpX
  have hsub : X ⊆ TARSKI.singleton p := hcl ▸ hd.2
  have hfin : FINSET_1.isFinite X := FINSET_1.subset_isFinite hsub (FINSET_1.lm1 p)
  exact hinf hfin

/-- Registration: a T_1 non-sober topological space exists. -/
theorem T1_non_sober_exists :
    ∃ T : TopStruct.{u}, T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T ∧
      PRE_TOPC.isT1 T ∧ ¬ isSober T := by
  rcases CARD_1.infinite_exists with ⟨X, hinf⟩
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => hinf (h ▸ FINSET_1.empty_isFinite)
  exact ⟨CofinTop X, hXne, CofinTop_isTopSpace X, CofinTop_T1 hXne, CofinTop_not_sober hinf⟩


/-! ## Section 4: More on regular spaces (Th27–Th28) -/

private theorem diff_sub_carrier (T : TopStruct.{u}) (A : TarskiSet.{u}) :
    T.carrier \ A ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1

private theorem carrier_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isClosed T T.carrier := by
  show T.carrier \ T.carrier ∈ T.topology
  have he : T.carrier \ T.carrier = (∅ : TarskiSet.{u}) := compl_self T.carrier
  rw [he]
  exact PRE_TOPC.th1 hT

private theorem Int_sub_carrier (T : TopStruct.{u}) (A : TarskiSet.{u}) :
    TOPS_1.Int T A ⊆ T.carrier := TOPS_1.Int_isSubset T A

/-- Mizar YELLOW_8:27 (Th27): regularity characterized by closed neighbourhoods inside Int P. -/
theorem th27 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isRegular T ↔
      ∀ p P, p ∈ T.carrier → P ⊆ T.carrier → p ∈ TOPS_1.Int T P →
        ∃ Q, Q ⊆ T.carrier ∧ PRE_TOPC.isClosed T Q ∧ Q ⊆ P ∧ p ∈ TOPS_1.Int T Q := by
  have hneT : ¬ XBOOLE_0.isEmpty T.carrier := fun h => hne (XBOOLE_0.empty_eq h)
  have pt : ∀ x, x ∈ T.carrier → PRE_TOPC.isPoint x T.toOneSorted := fun x hx =>
    (SUBSET_1.isElement_iff_mem hneT).mpr hx
  constructor
  · intro hreg p P hp hP hpInt
    by_cases hPc : P = T.carrier
    · refine ⟨T.carrier, fun _ h => h, carrier_isClosed hT, ?_, ?_⟩
      · rw [hPc]
      · rw [TOPS_1.th15 hT]; exact hp
    · have hIntT : TOPS_1.Int T P ⊆ T.carrier := Int_sub_carrier T P
      have hcomplClosed : PRE_TOPC.isClosed T (T.carrier \ TOPS_1.Int T P) :=
        isClosed_compl_of_open hIntT (TOPS_1.Int_isOpen hT P)
      have hcomplNe : T.carrier \ TOPS_1.Int T P ≠ (∅ : TarskiSet.{u}) := by
        intro he
        apply hPc
        have h1 : T.carrier ⊆ TOPS_1.Int T P := by
          intro z hz
          apply Classical.byContradiction
          intro hnz
          exact not_mem_empty z (he ▸ (XBOOLE_0.def5 _ _ z).mpr ⟨hz, hnz⟩)
        exact subset_antisymm hP (fun z hz => TOPS_1.th16 hP z (h1 z hz))
      have hpCompl : p ∈ T.carrier \ (T.carrier \ TOPS_1.Int T P) :=
        (XBOOLE_0.def5 _ _ p).mpr ⟨hp, fun h => ((XBOOLE_0.def5 _ _ p).mp h).2 hpInt⟩
      rcases hreg p (T.carrier \ TOPS_1.Int T P) (pt p hp) (diff_sub_carrier T _) hcomplClosed hpCompl with
        ⟨W, V, hWT, hVT, hWop, hVop, hpW, hCV, hWV⟩
      refine ⟨T.carrier \ V, diff_sub_carrier T V, isClosed_compl_of_open hVT hVop, ?_, ?_⟩
      · have h1 : T.carrier \ V ⊆ T.carrier \ (T.carrier \ TOPS_1.Int T P) :=
          (by
            intro z hz
            have hz' := (XBOOLE_0.def5 T.carrier V z).mp hz
            refine (XBOOLE_0.def5 _ _ z).mpr ⟨hz'.1, fun hzc => hz'.2 (hCV z hzc)⟩)
        have h2 : T.carrier \ (T.carrier \ TOPS_1.Int T P) = TOPS_1.Int T P := compl_compl_eq hIntT
        rw [h2] at h1
        exact fun z hz => TOPS_1.th16 hP z (h1 z hz)
      · have hWQ : W ⊆ T.carrier \ V := by
          intro z hz
          refine (XBOOLE_0.def5 _ _ z).mpr ⟨hWT z hz, fun hzV => ?_⟩
          exact not_mem_empty z (hWV ▸ (XBOOLE_0.def4 W V z).mpr ⟨hz, hzV⟩)
        exact TOPS_1.th24 hT hWT hWop hWQ p hpW
  · intro h p P hp hP hPcl hpP
    have hPopen : PRE_TOPC.isOpen T (T.carrier \ P) := hPcl
    have hpInt : p ∈ TOPS_1.Int T (T.carrier \ P) := by
      rw [(TOPS_1.th23 hT (diff_sub_carrier T P)).1 hPopen]
      exact hpP
    have hpT : p ∈ T.carrier := (SUBSET_1.isElement_iff_mem hneT).mp hp
    rcases h p (T.carrier \ P) hpT (diff_sub_carrier T P) hpInt with
      ⟨Q, hQT, hQcl, hQP, hpQ⟩
    refine ⟨TOPS_1.Int T Q, T.carrier \ Q, Int_sub_carrier T Q, diff_sub_carrier T Q,
      TOPS_1.Int_isOpen hT Q, hQcl, hpQ, ?_, ?_⟩
    · have h1 : T.carrier \ (T.carrier \ P) ⊆ T.carrier \ Q :=
        (by
          intro z hz
          have hz' := (XBOOLE_0.def5 T.carrier (T.carrier \ P) z).mp hz
          refine (XBOOLE_0.def5 _ _ z).mpr ⟨hz'.1, fun hzQ => hz'.2 (hQP z hzQ)⟩)
      rw [compl_compl_eq hP] at h1
      exact h1
    · apply TARSKI.extensionality; intro z
      constructor
      · intro hz
        have hz1 := ((XBOOLE_0.def4 _ _ z).mp hz).1
        have hz2 := ((XBOOLE_0.def4 _ _ z).mp hz).2
        have hzQ : z ∈ Q := TOPS_1.th16 hQT z hz1
        exact False.elim (((XBOOLE_0.def5 _ _ z).mp hz2).2 hzQ)
      · intro hz; exact False.elim (not_mem_empty z hz)

/-- Mizar YELLOW_8:28: a regular space is locally compact iff every point lies in the interior of a compact subset. -/
theorem th28 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) (hreg : PRE_TOPC.isRegular T) :
    WAYBEL_3.isLocallyCompact T ↔
      ∀ x, x ∈ T.carrier →
        ∃ Y, Y ⊆ T.carrier ∧ x ∈ TOPS_1.Int T Y ∧ COMPTS_1.isCompactSubset T Y := by
  constructor
  · intro hlc x hx
    have hcarOpen : PRE_TOPC.isOpen T T.carrier := hT.1
    rcases hlc x T.carrier hx (fun _ h => h) hcarOpen hx with ⟨Y, hYT, hxY, _, hYc⟩
    exact ⟨Y, hYT, hxY, hYc⟩
  · intro h x X hx hXT hXop hxX
    have hxIntX : x ∈ TOPS_1.Int T X := by
      rw [(TOPS_1.th23 hT hXT).1 hXop]; exact hxX
    rcases h x hx with ⟨Y, hYT, hxY, hYc⟩
    have hxInter : x ∈ TOPS_1.Int T X ∩ TOPS_1.Int T Y :=
      (XBOOLE_0.def4 _ _ x).mpr ⟨hxIntX, hxY⟩
    rw [TOPS_1.th17 hT] at hxInter
    rcases (th27 hT hne).mp hreg x (X ∩ Y) hx
        (fun z hz => hXT z ((XBOOLE_0.def4 _ _ z).mp hz).1) hxInter with
      ⟨Q, hQT, hQcl, hQXY, hxQ⟩
    refine ⟨Q, hQT, hxQ, ?_, ?_⟩
    · exact fun z hz => ((XBOOLE_0.def4 _ _ z).mp (hQXY z hz)).1
    · have hQY : Q ⊆ Y := fun z hz => ((XBOOLE_0.def4 _ _ z).mp (hQXY z hz)).2
      exact COMPTS_1.th9 hYT hYc hQY hQcl


/-! ## Section 5: Remaining registrations -/

/-- Registration: for every point x of T there is an open x-quasi_basis (a Basis of x). -/
theorem basisAt_exists {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x : TarskiSet.{u}}
    (hx : x ∈ T.carrier) : ∃ B, isBasisAt T x B := by
  let B := AXIOMS.sep T.topology (fun S => x ∈ S)
  have hmem : ∀ S, S ∈ B ↔ S ∈ T.topology ∧ x ∈ S := fun S => AXIOMS.sep_iff _ _ S
  have hBtop : B ⊆ T.topology := fun S hS => ((hmem S).mp hS).1
  have hBbool : B ⊆ ZFMISC_1.bool T.carrier := fun S hS => T.topology_family S (hBtop S hS)
  have hcarrierB : T.carrier ∈ B := (hmem _).mpr ⟨hT.1, hx⟩
  refine ⟨B, hBbool, hBtop, ?_, ?_⟩
  · have hBne : B ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty _ (he ▸ hcarrierB)
    rw [SETFAM_1.def9 hBne]
    refine (SETFAM_1.def1 hBne).mpr ?_
    intro S hS
    exact ((hmem S).mp hS).2
  · intro S _hST hSop hxS
    exact ⟨S, (hmem S).mpr ⟨hSop, hxS⟩, fun _ h => h⟩

/-- Registration: a sober non-empty topological space exists. -/
theorem sober_exists :
    ∃ T : TopStruct.{u}, T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T ∧ isSober T := by
  rcases PCOMPS_1.T2_nonempty_TopSpace_exists with ⟨T, hT, hne, hH⟩
  exact ⟨T, hne, hT, th22 hT hH hne⟩

end YELLOW_8
