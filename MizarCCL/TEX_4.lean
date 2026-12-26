module
public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.BORSUK_1
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_3
public import MizarCCL.TEX_1
public import MizarCCL.TEX_2

/-!
# Mizar TEX_4 — Maximal Anti-Discrete Subspaces of Topological Spaces

Translation of Mizar MML article TEX_4 (*Maximal Anti-Discrete Subspaces of Topological
Spaces* by Zbigniew Karno, 1994).

Covers all 18 definitions/redefinitions (Def1–Def18), all 89 theorems (th1–th89, 0 canceled),
and cluster registrations.
-/

@[expose] public section

namespace TEX_4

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

private theorem isOpen_compl_of_closed {Y : TopStruct.{u}} {F : TarskiSet.{u}}
    (hFcl : PRE_TOPC.isClosed Y F) : PRE_TOPC.isOpen Y (Y.carrier \ F) := hFcl

/-! ## Section 1: Closure and interior as meet/union of closed/open sets (Th1–Th3) -/

/-- Helper family: closed supersets of A in X. -/
noncomputable def closedSupersets (X : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun F => PRE_TOPC.isClosed X F ∧ A ⊆ F)

/-- Helper family: closed subsets of X containing x. -/
noncomputable def closedContaining (X : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun F => PRE_TOPC.isClosed X F ∧ x ∈ F)

/-- Helper family: open subsets of X contained in A. -/
noncomputable def openSubsets (X : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun G => PRE_TOPC.isOpen X G ∧ G ⊆ A)

/-- Helper family: open subsets of X containing x. -/
noncomputable def openContaining (X : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun G => PRE_TOPC.isOpen X G ∧ x ∈ G)

/-- Helper family: open supersets of A in X. -/
noncomputable def openSupersets (X : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun G => PRE_TOPC.isOpen X G ∧ A ⊆ G)

/-- Mizar TEX_4:1 (Th1): Cl A = meet { F ⊆ X | F closed ∧ A ⊆ F }. -/
theorem th1 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : PRE_TOPC.Cl X A = SETFAM_1.meet (closedSupersets X A) := by
  have hClMem : PRE_TOPC.Cl X A ∈ closedSupersets X A :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr Cl_sub,
      (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent, PRE_TOPC.th18 hAX⟩
  have hne : closedSupersets X A ≠ (∅ : TarskiSet.{u}) :=
    fun he => not_mem_empty _ (he ▸ hClMem)
  apply subset_antisymm
  · intro x hxCl
    rw [SETFAM_1.def1 hne]
    intro F hF
    rcases (AXIOMS.sep_iff _ _ F).mp hF with ⟨hFb, hFcl, hAF⟩
    have hFX : F ⊆ X.carrier := (ZFMISC_1.def1 X.carrier F).mp hFb
    have hm := PRE_TOPC.th19 (T := X) hAF
    rw [(PRE_TOPC.th22 hFX).1 hFcl] at hm
    exact hm x hxCl
  · exact SETFAM_1.th3 hClMem

/-- Mizar TEX_4:2 (Th2): Cl {x} = meet { F ⊆ X | F closed ∧ x ∈ F }. -/
theorem th2 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) :
    PRE_TOPC.Cl X (TARSKI.singleton x) = SETFAM_1.meet (closedContaining X x) := by
  rw [th1 hX (singleton_sub_iff.mpr hx)]
  congr 1
  apply TARSKI.extensionality; intro F
  simp only [closedSupersets, closedContaining, AXIOMS.sep_iff, singleton_sub_iff]

/-- Mizar TEX_4:3: Int A = union { G ⊆ X | G open ∧ G ⊆ A }. -/
theorem th3 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : TOPS_1.Int X A = TARSKI.union (openSubsets X A) := by
  have hIntSub : TOPS_1.Int X A ⊆ A := TOPS_1.th16 hAX
  have hIntX : TOPS_1.Int X A ⊆ X.carrier := fun z hz => hAX z (hIntSub z hz)
  have hIntMem : TOPS_1.Int X A ∈ openSubsets X A :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr hIntX, TOPS_1.Int_isOpen hX A, hIntSub⟩
  apply subset_antisymm
  · intro x hx
    exact (TARSKI.def4 _ x).mpr ⟨TOPS_1.Int X A, hx, hIntMem⟩
  · intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨G, hxG, hGmem⟩
    rcases (AXIOMS.sep_iff _ _ G).mp hGmem with ⟨hGb, hGop, hGA⟩
    have hGX : G ⊆ X.carrier := (ZFMISC_1.def1 X.carrier G).mp hGb
    exact TOPS_1.th24 hX hGX hGop hGA x hxG

/-! ## Section 2: Anti-discrete subsets (Def1–Def4, Th4–Th7) -/

/-- Mizar TEX_4:def 1: IT is an anti-discrete subset of Y. -/
def isAntiDiscreteSubset (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  ∀ x G, G ⊆ Y.carrier → PRE_TOPC.isOpen Y G → x ∈ G → x ∈ IT → IT ⊆ G

/-- Mizar TEX_4:def 3 (compatibility): A is anti-discrete iff every open G misses A or contains A. -/
theorem isAntiDiscreteSubset_iff_open {Y : TopStruct.{u}} {A : TarskiSet.{u}} :
    isAntiDiscreteSubset Y A ↔
      ∀ G, G ⊆ Y.carrier → PRE_TOPC.isOpen Y G → XBOOLE_0.misses A G ∨ A ⊆ G := by
  constructor
  · intro had G hGY hGop
    by_cases hm : XBOOLE_0.misses A G
    · exact Or.inl hm
    · right
      have hex : ∃ a, a ∈ A ∩ G := Classical.byContradiction fun hno =>
        hm (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨a, ha⟩
      rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨haA, haG⟩
      exact had a G hGY hGop haG haA
  · intro h x G hGY hGop hxG hxA
    rcases h G hGY hGop with hmiss | hsub
    · exact False.elim (not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hxG⟩))
    · exact hsub

/-- Mizar TEX_4:def 4 (compatibility): A ⊆ Y is anti-discrete iff every closed F misses A or contains A. -/
theorem isAntiDiscreteSubset_iff_closed {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hAY : A ⊆ Y.carrier) :
    isAntiDiscreteSubset Y A ↔
      ∀ F, F ⊆ Y.carrier → PRE_TOPC.isClosed Y F → XBOOLE_0.misses A F ∨ A ⊆ F := by
  rw [isAntiDiscreteSubset_iff_open]
  constructor
  · intro h F hFY hFcl
    have hGsub : Y.carrier \ F ⊆ Y.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    rcases h (Y.carrier \ F) hGsub (isOpen_compl_of_closed hFcl) with hmiss | hsub
    · right
      intro a haA
      exact Classical.byContradiction fun hnaF =>
        not_mem_empty a (hmiss ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haA, (XBOOLE_0.def5 _ _ a).mpr ⟨hAY a haA, hnaF⟩⟩)
    · left
      apply TARSKI.extensionality; intro a
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨haA, haF⟩ => False.elim (((XBOOLE_0.def5 _ _ a).mp (hsub a haA)).2 haF),
        fun ha => False.elim (not_mem_empty a ha)⟩
  · intro h G hGY hGop
    have hFsub : Y.carrier \ G ⊆ Y.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    rcases h (Y.carrier \ G) hFsub (isClosed_compl_of_open hGY hGop) with hmiss | hsub
    · right
      intro a haA
      exact Classical.byContradiction fun hnaG =>
        not_mem_empty a (hmiss ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haA, (XBOOLE_0.def5 _ _ a).mpr ⟨hAY a haA, hnaG⟩⟩)
    · left
      apply TARSKI.extensionality; intro a
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨haA, haG⟩ => False.elim (((XBOOLE_0.def5 _ _ a).mp (hsub a haA)).2 haG),
        fun ha => False.elim (not_mem_empty a ha)⟩

/-- Mizar TEX_4:def 2 (compatibility): A ⊆ Y is anti-discrete iff closed F containing x ∈ A contains A. -/
theorem isAntiDiscreteSubset_iff_closed_pt {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hAY : A ⊆ Y.carrier) :
    isAntiDiscreteSubset Y A ↔
      ∀ x F, F ⊆ Y.carrier → PRE_TOPC.isClosed Y F → x ∈ F → x ∈ A → A ⊆ F := by
  rw [isAntiDiscreteSubset_iff_closed hAY]
  constructor
  · intro h x F hFY hFcl hxF hxA
    rcases h F hFY hFcl with hmiss | hsub
    · exact False.elim (not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hxF⟩))
    · exact hsub
  · intro h F hFY hFcl
    by_cases hm : XBOOLE_0.misses A F
    · exact Or.inl hm
    · right
      have hex : ∃ a, a ∈ A ∩ F := Classical.byContradiction fun hno =>
        hm (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨a, ha⟩
      rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨haA, haF⟩
      exact h a F hFY hFcl haF haA

/-- Mizar TEX_4:4 (Th4): isAntiDiscreteSubset depends only on the underlying TopStruct. -/
theorem th4 {Y0 Y1 : TopStruct.{u}} {D0 D1 : TarskiSet.{u}}
    (heq : Y0 = Y1) (hD : D0 = D1) :
    isAntiDiscreteSubset Y0 D0 → isAntiDiscreteSubset Y1 D1 := by
  rw [heq, hD]; exact id

/-- Mizar TEX_4:5 (Th5): every subset of an anti-discrete subset is anti-discrete. -/
theorem th5 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hBA : B ⊆ A)
    (hA : isAntiDiscreteSubset Y A) : isAntiDiscreteSubset Y B := by
  intro x G hGY hGop hxG hxB
  have hAG := hA x G hGY hGop hxG (hBA x hxB)
  exact fun z hz => hAG z (hBA z hz)

/-- Mizar TEX_4:6 (Th6): every singleton {x} is anti-discrete. -/
theorem th6 {Y : TopStruct.{u}} (x : TarskiSet.{u}) :
    isAntiDiscreteSubset Y (TARSKI.singleton x) := by
  intro y G _ _ hyG hyx
  rw [mem_singleton_iff.mp hyx] at hyG
  exact singleton_sub_iff.mpr hyG

/-- Mizar TEX_4:7 (Th7): the empty subset is anti-discrete. -/
theorem th7 {Y : TopStruct.{u}} : isAntiDiscreteSubset Y (∅ : TarskiSet.{u}) :=
  fun x _ _ _ _ hx => False.elim (not_mem_empty x hx)

/-! ## Section 3: Anti-discrete set families, MaxADSF, and MaxADSet (Def5–Def10, Th8–Th27) -/

/-- Mizar TEX_4:def 5: IT is an anti-discrete set family of Y. -/
def isAntiDiscreteSetFamily (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  ∀ A, A ∈ IT → isAntiDiscreteSubset Y A

/-- Mizar TEX_4:8 (Th8): if an anti-discrete set family has non-empty meet, its union is anti-discrete. -/
theorem th8 {Y : TopStruct.{u}} {F : TarskiSet.{u}} (hF : isAntiDiscreteSetFamily Y F)
    (hmeet : SETFAM_1.meet F ≠ (∅ : TarskiSet.{u})) :
    isAntiDiscreteSubset Y (TARSKI.union F) := by
  have hFne : F ≠ (∅ : TarskiSet.{u}) := by
    intro he; apply hmeet; rw [he]; exact SETFAM_1.def1_empty
  have hexM : ∃ m, m ∈ SETFAM_1.meet F := Classical.byContradiction fun hno =>
    hmeet (TARSKI.extensionality fun z =>
      ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  rcases hexM with ⟨m, hm⟩
  have hmAll : ∀ A, A ∈ F → m ∈ A := (SETFAM_1.def1 hFne).mp hm
  intro x G hGY hGop hxG hxU
  rcases (TARSKI.def4 F x).mp hxU with ⟨A0, hxA0, hA0F⟩
  have hA0G : A0 ⊆ G := hF A0 hA0F x G hGY hGop hxG hxA0
  have hmG : m ∈ G := hA0G m (hmAll A0 hA0F)
  intro y hyU
  rcases (TARSKI.def4 F y).mp hyU with ⟨A1, hyA1, hA1F⟩
  exact hF A1 hA1F m G hGY hGop hmG (hmAll A1 hA1F) y hyA1

/-- Mizar TEX_4:9: the meet of an anti-discrete set family is anti-discrete. -/
theorem th9 {Y : TopStruct.{u}} {F : TarskiSet.{u}} (hF : isAntiDiscreteSetFamily Y F) :
    isAntiDiscreteSubset Y (SETFAM_1.meet F) := by
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty]; exact th7
  · have hex : ∃ A, A ∈ F := Classical.byContradiction fun hno =>
      hFe (TARSKI.extensionality fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    rcases hex with ⟨A, hAF⟩
    exact th5 (SETFAM_1.th3 hAF) (hF A hAF)

/-- Mizar TEX_4:def 6: MaxADSF(x) = { A ⊆ Y | A anti-discrete ∧ x ∈ A }. -/
noncomputable def MaxADSF (Y : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool Y.carrier) (fun A => isAntiDiscreteSubset Y A ∧ x ∈ A)

/-- Mizar TEX_4:10 (Th10): MaxADSF(x) is an anti-discrete set family. -/
theorem th10 {Y : TopStruct.{u}} (x : TarskiSet.{u}) :
    isAntiDiscreteSetFamily Y (MaxADSF Y x) :=
  fun _ hA => ((AXIOMS.sep_iff _ _ _).mp hA).2.1

/-- Mizar TEX_4:11 (Th11): for x ∈ Y, {x} = meet MaxADSF(x). -/
theorem th11 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    TARSKI.singleton x = SETFAM_1.meet (MaxADSF Y x) := by
  have hsMem : TARSKI.singleton x ∈ MaxADSF Y x :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 Y.carrier _).mpr (singleton_sub_iff.mpr hx),
      th6 x, mem_singleton_iff.mpr rfl⟩
  have hne : MaxADSF Y x ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty _ (he ▸ hsMem)
  apply subset_antisymm _ (SETFAM_1.th3 hsMem)
  intro z hz
  rw [mem_singleton_iff.mp hz, SETFAM_1.def1 hne]
  intro A hA
  exact ((AXIOMS.sep_iff _ _ A).mp hA).2.2

/-- Mizar TEX_4:12 (Th12): for x ∈ Y, {x} ⊆ union MaxADSF(x). -/
theorem th12 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    TARSKI.singleton x ⊆ TARSKI.union (MaxADSF Y x) := by
  rw [th11 hx]; exact SETFAM_1.th2

/-- Mizar TEX_4:13 (Th13): for x ∈ Y, union MaxADSF(x) is anti-discrete. -/
theorem th13 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    isAntiDiscreteSubset Y (TARSKI.union (MaxADSF Y x)) := by
  apply th8 (th10 x)
  rw [← th11 hx]
  exact fun he => not_mem_empty x (he ▸ mem_singleton_iff.mpr rfl)

/-- Mizar TEX_4:def 7: IT is a maximal anti-discrete subset of Y. -/
def isMaximalAntiDiscreteSubset (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  isAntiDiscreteSubset Y IT ∧ ∀ D, D ⊆ Y.carrier → isAntiDiscreteSubset Y D → IT ⊆ D → IT = D

/-- Mizar TEX_4:14: isMaximalAntiDiscreteSubset depends only on the underlying TopStruct. -/
theorem th14 {Y0 Y1 : TopStruct.{u}} {D0 D1 : TarskiSet.{u}}
    (heq : Y0 = Y1) (hD : D0 = D1) :
    isMaximalAntiDiscreteSubset Y0 D0 → isMaximalAntiDiscreteSubset Y1 D1 := by
  rw [heq, hD]; exact id

/-- Mizar TEX_4:15 (Th15): in a non-empty TopStruct Y, ∅ is not maximal_anti-discrete. -/
theorem th15 {Y : TopStruct.{u}} (hne : ¬ XBOOLE_0.isEmpty Y.carrier) :
    ¬ isMaximalAntiDiscreteSubset Y (∅ : TarskiSet.{u}) := by
  intro hmax
  have hex : ∃ x, x ∈ Y.carrier := Classical.byContradiction hne
  rcases hex with ⟨x, hx⟩
  have heq := hmax.2 (TARSKI.singleton x) (singleton_sub_iff.mpr hx) (th6 x)
    (fun z hz => False.elim (not_mem_empty z hz))
  exact not_mem_empty x (heq.symm ▸ mem_singleton_iff.mpr rfl)

/-- Mizar TEX_4:16 (Th16): a non-empty open anti-discrete subset is maximal_anti-discrete. -/
theorem th16 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier)
    (hne : ¬ XBOOLE_0.isEmpty A) (had : isAntiDiscreteSubset Y A) (hop : PRE_TOPC.isOpen Y A) :
    isMaximalAntiDiscreteSubset Y A := by
  refine ⟨had, fun D _ hDad hAD => subset_antisymm hAD ?_⟩
  have hex : ∃ a, a ∈ A := Classical.byContradiction hne
  rcases hex with ⟨a, haA⟩
  exact hDad a A hAY hop haA (hAD a haA)

/-- Mizar TEX_4:17 (Th17): a non-empty closed anti-discrete subset is maximal_anti-discrete. -/
theorem th17 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier)
    (hne : ¬ XBOOLE_0.isEmpty A) (had : isAntiDiscreteSubset Y A) (hcl : PRE_TOPC.isClosed Y A) :
    isMaximalAntiDiscreteSubset Y A := by
  refine ⟨had, fun D hDY hDad hAD => subset_antisymm hAD ?_⟩
  have hex : ∃ a, a ∈ A := Classical.byContradiction hne
  rcases hex with ⟨a, haA⟩
  exact (isAntiDiscreteSubset_iff_closed_pt hDY).mp hDad a A hAY hcl haA (hAD a haA)

/-- Mizar TEX_4:def 8: MaxADSet(x) = union MaxADSF(x). -/
noncomputable def MaxADSet (Y : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (MaxADSF Y x)

theorem MaxADSet_sub (Y : TopStruct.{u}) (x : TarskiSet.{u}) : MaxADSet Y x ⊆ Y.carrier := by
  intro z hz
  rcases (TARSKI.def4 _ z).mp hz with ⟨A, hzA, hAF⟩
  exact (ZFMISC_1.def1 Y.carrier A).mp ((AXIOMS.sep_iff _ _ A).mp hAF).1 z hzA

/-- Mizar TEX_4:18: {x} ⊆ MaxADSet(x). -/
theorem th18 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    TARSKI.singleton x ⊆ MaxADSet Y x := th12 hx

/-- Mizar TEX_4:19 (Th19): every anti-discrete subset D containing x is contained in MaxADSet(x). -/
theorem th19 {Y : TopStruct.{u}} {D x : TarskiSet.{u}} (hDY : D ⊆ Y.carrier)
    (hD : isAntiDiscreteSubset Y D) (hxD : x ∈ D) : D ⊆ MaxADSet Y x := by
  have hDmem : D ∈ MaxADSF Y x :=
    (AXIOMS.sep_iff _ _ D).mpr ⟨(ZFMISC_1.def1 Y.carrier D).mpr hDY, hD, hxD⟩
  intro z hz
  exact (TARSKI.def4 _ z).mpr ⟨D, hz, hDmem⟩

/-- Mizar TEX_4:20 (Th20): for x ∈ Y, MaxADSet(x) is maximal_anti-discrete. -/
theorem th20 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    isMaximalAntiDiscreteSubset Y (MaxADSet Y x) := by
  refine ⟨th13 hx, fun D hDY hDad hsub => subset_antisymm hsub ?_⟩
  exact th19 hDY hDad (hsub x (th18 hx x (mem_singleton_iff.mpr rfl)))

/-- Mizar TEX_4:21 (Th21): y ∈ MaxADSet(x) ↔ MaxADSet(y) = MaxADSet(x). -/
theorem th21 {Y : TopStruct.{u}} {x y : TarskiSet.{u}} (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
    y ∈ MaxADSet Y x ↔ MaxADSet Y y = MaxADSet Y x := by
  constructor
  · intro hyMx
    have h1 : MaxADSet Y x ⊆ MaxADSet Y y := th19 (MaxADSet_sub Y x) (th13 hx) hyMx
    exact ((th20 hx).2 (MaxADSet Y y) (MaxADSet_sub Y y) (th13 hy) h1).symm
  · intro heq
    rw [← heq]
    exact th18 hy y (mem_singleton_iff.mpr rfl)

/-- Mizar TEX_4:22 (Th22): MaxADSet(x) misses MaxADSet(y) or MaxADSet(x) = MaxADSet(y). -/
theorem th22 {Y : TopStruct.{u}} {x y : TarskiSet.{u}} (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
    XBOOLE_0.misses (MaxADSet Y x) (MaxADSet Y y) ∨ MaxADSet Y x = MaxADSet Y y := by
  by_cases hm : XBOOLE_0.misses (MaxADSet Y x) (MaxADSet Y y)
  · exact Or.inl hm
  · right
    have hex : ∃ z, z ∈ MaxADSet Y x ∩ MaxADSet Y y := Classical.byContradiction fun hno =>
      hm (TARSKI.extensionality fun w =>
        ⟨fun hw => False.elim (hno ⟨w, hw⟩), fun hw => False.elim (not_mem_empty w hw)⟩)
    rcases hex with ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzx, hzy⟩
    have hzY : z ∈ Y.carrier := MaxADSet_sub Y x z hzx
    rw [← (th21 hx hzY).mp hzx, (th21 hy hzY).mp hzy]

/-- Mizar TEX_4:23 (Th23): if F is closed and x ∈ F, then MaxADSet(x) ⊆ F. -/
theorem th23 {Y : TopStruct.{u}} {F x : TarskiSet.{u}} (hFY : F ⊆ Y.carrier)
    (hFcl : PRE_TOPC.isClosed Y F) (hxF : x ∈ F) : MaxADSet Y x ⊆ F :=
  (isAntiDiscreteSubset_iff_closed_pt (MaxADSet_sub Y x)).mp (th13 (hFY x hxF))
    x F hFY hFcl hxF (th18 (hFY x hxF) x (mem_singleton_iff.mpr rfl))

/-- Mizar TEX_4:24 (Th24): if G is open and x ∈ G, then MaxADSet(x) ⊆ G. -/
theorem th24 {Y : TopStruct.{u}} {G x : TarskiSet.{u}} (hGY : G ⊆ Y.carrier)
    (hGop : PRE_TOPC.isOpen Y G) (hxG : x ∈ G) : MaxADSet Y x ⊆ G :=
  th13 (hGY x hxG) x G hGY hGop hxG (th18 (hGY x hxG) x (mem_singleton_iff.mpr rfl))

/-- Mizar TEX_4:25: MaxADSet(x) ⊆ meet { F ⊆ Y | F closed ∧ x ∈ F } (when family non-empty). -/
theorem th25 {Y : TopStruct.{u}} {x : TarskiSet.{u}}
    (hne : closedContaining Y x ≠ (∅ : TarskiSet.{u})) :
    MaxADSet Y x ⊆ SETFAM_1.meet (closedContaining Y x) := by
  intro z hz
  rw [SETFAM_1.def1 hne]
  intro F hF
  rcases (AXIOMS.sep_iff _ _ F).mp hF with ⟨hFb, hFcl, hxF⟩
  exact th23 ((ZFMISC_1.def1 Y.carrier F).mp hFb) hFcl hxF z hz

/-- Mizar TEX_4:26: MaxADSet(x) ⊆ meet { G ⊆ Y | G open ∧ x ∈ G } (when family non-empty). -/
theorem th26 {Y : TopStruct.{u}} {x : TarskiSet.{u}}
    (hne : openContaining Y x ≠ (∅ : TarskiSet.{u})) :
    MaxADSet Y x ⊆ SETFAM_1.meet (openContaining Y x) := by
  intro z hz
  rw [SETFAM_1.def1 hne]
  intro G hG
  rcases (AXIOMS.sep_iff _ _ G).mp hG with ⟨hGb, hGop, hxG⟩
  exact th24 ((ZFMISC_1.def1 Y.carrier G).mp hGb) hGop hxG z hz

/-- Mizar TEX_4:def 9 (compatibility): in a non-empty TopStruct Y, A ⊆ Y is maximal_anti-discrete
    iff ∃ x ∈ A, A = MaxADSet(x). -/
theorem isMaximalAntiDiscreteSubset_iff_exists {Y : TopStruct.{u}}
    (hYne : ¬ XBOOLE_0.isEmpty Y.carrier) {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    isMaximalAntiDiscreteSubset Y A ↔ ∃ x, x ∈ A ∧ A = MaxADSet Y x := by
  constructor
  · intro hmax
    have hAne : A ≠ (∅ : TarskiSet.{u}) := fun he => th15 hYne (he ▸ hmax)
    have hex : ∃ x, x ∈ A := Classical.byContradiction fun hno =>
      hAne (TARSKI.extensionality fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    rcases hex with ⟨x, hxA⟩
    refine ⟨x, hxA, ?_⟩
    exact hmax.2 (MaxADSet Y x) (MaxADSet_sub Y x) (th13 (hAY x hxA)) (th19 hAY hmax.1 hxA)
  · rintro ⟨x, hxA, rfl⟩
    exact th20 (hAY x hxA)

/-- Mizar TEX_4:27 (Th27): if A ⊆ Y is maximal_anti-discrete and x ∈ A, then A = MaxADSet(x). -/
theorem th27 {Y : TopStruct.{u}} {A x : TarskiSet.{u}} (hAY : A ⊆ Y.carrier)
    (hxA : x ∈ A) (hmax : isMaximalAntiDiscreteSubset Y A) : A = MaxADSet Y x :=
  hmax.2 (MaxADSet Y x) (MaxADSet_sub Y x) (th13 (hAY x hxA)) (th19 hAY hmax.1 hxA)

/-- Mizar TEX_4:def 10 (compatibility): a non-empty A ⊆ Y is maximal_anti-discrete iff
    ∀ x ∈ A, A = MaxADSet(x). -/
theorem isMaximalAntiDiscreteSubset_iff_forall {Y : TopStruct.{u}}
    {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hAne : ¬ XBOOLE_0.isEmpty A) :
    isMaximalAntiDiscreteSubset Y A ↔ ∀ x, x ∈ A → A = MaxADSet Y x := by
  constructor
  · intro hmax x hxA; exact th27 hAY hxA hmax
  · intro hall
    have hex : ∃ a, a ∈ A := Classical.byContradiction hAne
    rcases hex with ⟨a, haA⟩
    rw [hall a haA]
    exact th20 (hAY a haA)

/-! ## Section 4: MaxADSet(A) for subsets and closure characterizations (Def11–Def15, Th28–Th50) -/

/-- Mizar TEX_4:def 11: MaxADSet(A) = union { MaxADSet(a) | a ∈ A }. -/
noncomputable def MaxADSetSub (Y : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (AXIOMS.sep (ZFMISC_1.bool Y.carrier) (fun S => ∃ a, a ∈ A ∧ S = MaxADSet Y a))

theorem mem_MaxADSetSub_iff {Y : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ MaxADSetSub Y A ↔ ∃ a, a ∈ A ∧ x ∈ MaxADSet Y a := by
  unfold MaxADSetSub
  rw [TARSKI.def4]
  constructor
  · rintro ⟨S, hxS, hSmem⟩
    rcases ((AXIOMS.sep_iff _ _ S).mp hSmem).2 with ⟨a, haA, rfl⟩
    exact ⟨a, haA, hxS⟩
  · rintro ⟨a, haA, hxMa⟩
    exact ⟨MaxADSet Y a, hxMa, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 Y.carrier _).mpr (MaxADSet_sub Y a), a, haA, rfl⟩⟩

theorem MaxADSetSub_sub (Y : TopStruct.{u}) (A : TarskiSet.{u}) :
    MaxADSetSub Y A ⊆ Y.carrier := by
  intro x hx
  rcases mem_MaxADSetSub_iff.mp hx with ⟨a, _, hxMa⟩
  exact MaxADSet_sub Y a x hxMa

/-- Mizar TEX_4:28 (Th28): MaxADSet(x) = MaxADSet({x}). -/
theorem th28 {Y : TopStruct.{u}} (x : TarskiSet.{u}) :
    MaxADSet Y x = MaxADSetSub Y (TARSKI.singleton x) := by
  apply TARSKI.extensionality; intro z
  rw [mem_MaxADSetSub_iff]
  exact ⟨fun hz => ⟨x, mem_singleton_iff.mpr rfl, hz⟩,
    fun ⟨a, hax, hz⟩ => (mem_singleton_iff.mp hax) ▸ hz⟩

/-- Mizar TEX_4:29 (Th29): if MaxADSet(x) meets MaxADSet(A), then MaxADSet(x) meets A. -/
theorem th29 {Y : TopStruct.{u}} {A x : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hx : x ∈ Y.carrier)
    (hmeet : XBOOLE_0.meets (MaxADSet Y x) (MaxADSetSub Y A)) :
    XBOOLE_0.meets (MaxADSet Y x) A := by
  intro hmiss
  apply hmeet
  apply TARSKI.extensionality; intro z
  simp only [XBOOLE_0.def4]
  constructor
  · rintro ⟨hzMx, hzMA⟩
    rcases mem_MaxADSetSub_iff.mp hzMA with ⟨a, haA, hzMa⟩
    have hmeet2 : ¬ XBOOLE_0.misses (MaxADSet Y x) (MaxADSet Y a) := fun hm =>
      not_mem_empty z (hm ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzMx, hzMa⟩)
    rcases th22 hx (hAY a haA) with hm | heq
    · exact False.elim (hmeet2 hm)
    · have haMx : a ∈ MaxADSet Y x := heq ▸ th18 (hAY a haA) a (mem_singleton_iff.mpr rfl)
      exact False.elim (not_mem_empty a (hmiss ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haMx, haA⟩))
  · intro hz; exact False.elim (not_mem_empty z hz)

/-- Mizar TEX_4:30 (Th30): if MaxADSet(x) meets MaxADSet(A), then MaxADSet(x) ⊆ MaxADSet(A). -/
theorem th30 {Y : TopStruct.{u}} {A x : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hx : x ∈ Y.carrier)
    (hmeet : XBOOLE_0.meets (MaxADSet Y x) (MaxADSetSub Y A)) :
    MaxADSet Y x ⊆ MaxADSetSub Y A := by
  have hmA := th29 hAY hx hmeet
  have hex : ∃ a, a ∈ MaxADSet Y x ∩ A := Classical.byContradiction fun hno =>
    hmA (TARSKI.extensionality fun z =>
      ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  rcases hex with ⟨a, ha⟩
  rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨haMx, haA⟩
  have heq : MaxADSet Y a = MaxADSet Y x := (th21 hx (hAY a haA)).mp haMx
  intro z hzMx
  exact mem_MaxADSetSub_iff.mpr ⟨a, haA, heq.symm ▸ hzMx⟩

/-- Mizar TEX_4:31 (Th31): A ⊆ B → MaxADSet(A) ⊆ MaxADSet(B). -/
theorem th31 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    MaxADSetSub Y A ⊆ MaxADSetSub Y B := by
  intro z hz
  rcases mem_MaxADSetSub_iff.mp hz with ⟨a, haA, hzMa⟩
  exact mem_MaxADSetSub_iff.mpr ⟨a, hAB a haA, hzMa⟩

/-- Mizar TEX_4:32 (Th32): A ⊆ MaxADSet(A). -/
theorem th32 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    A ⊆ MaxADSetSub Y A := by
  intro a haA
  exact mem_MaxADSetSub_iff.mpr ⟨a, haA, th18 (hAY a haA) a (mem_singleton_iff.mpr rfl)⟩

/-- Mizar TEX_4:33 (Th33): MaxADSet(A) = MaxADSet(MaxADSet(A)). -/
theorem th33 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    MaxADSetSub Y A = MaxADSetSub Y (MaxADSetSub Y A) := by
  apply subset_antisymm (th32 (MaxADSetSub_sub Y A))
  intro z hz
  rcases mem_MaxADSetSub_iff.mp hz with ⟨b, hbMA, hzMb⟩
  rcases mem_MaxADSetSub_iff.mp hbMA with ⟨a, haA, hbMa⟩
  have heq : MaxADSet Y b = MaxADSet Y a := (th21 (hAY a haA) (MaxADSet_sub Y a b hbMa)).mp hbMa
  exact mem_MaxADSetSub_iff.mpr ⟨a, haA, heq ▸ hzMb⟩

/-- Mizar TEX_4:34 (Th34): A ⊆ MaxADSet(B) → MaxADSet(A) ⊆ MaxADSet(B). -/
theorem th34 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hBY : B ⊆ Y.carrier)
    (h : A ⊆ MaxADSetSub Y B) : MaxADSetSub Y A ⊆ MaxADSetSub Y B := by
  rw [th33 hBY]; exact th31 h

/-- Mizar TEX_4:35 (Th35): B ⊆ MaxADSet(A) ∧ A ⊆ MaxADSet(B) → MaxADSet(A) = MaxADSet(B). -/
theorem th35 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier)
    (hBA : B ⊆ MaxADSetSub Y A) (hAB : A ⊆ MaxADSetSub Y B) :
    MaxADSetSub Y A = MaxADSetSub Y B :=
  subset_antisymm (th34 hBY hAB) (th34 hAY hBA)

/-- Mizar TEX_4:36: MaxADSet(A ∪ B) = MaxADSet(A) ∪ MaxADSet(B). -/
theorem th36 {Y : TopStruct.{u}} (A B : TarskiSet.{u}) :
    MaxADSetSub Y (A ∪ B) = MaxADSetSub Y A ∪ MaxADSetSub Y B := by
  apply TARSKI.extensionality; intro z
  simp only [mem_MaxADSetSub_iff, XBOOLE_0.def3]
  constructor
  · rintro ⟨a, haA | haB, hzMa⟩
    · exact Or.inl ⟨a, haA, hzMa⟩
    · exact Or.inr ⟨a, haB, hzMa⟩
  · rintro (⟨a, haA, hzMa⟩ | ⟨a, haB, hzMa⟩)
    · exact ⟨a, Or.inl haA, hzMa⟩
    · exact ⟨a, Or.inr haB, hzMa⟩

/-- Mizar TEX_4:37 (Th37): MaxADSet(A ∩ B) ⊆ MaxADSet(A) ∩ MaxADSet(B). -/
theorem th37 {Y : TopStruct.{u}} (A B : TarskiSet.{u}) :
    MaxADSetSub Y (A ∩ B) ⊆ MaxADSetSub Y A ∩ MaxADSetSub Y B := by
  intro z hz
  exact (XBOOLE_0.def4 _ _ z).mpr
    ⟨th31 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) z hz,
     th31 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) z hz⟩

/-- Mizar TEX_4:38 (Th38): if G is open and A ⊆ G, then MaxADSet(A) ⊆ G. -/
theorem th38 {Y : TopStruct.{u}} {G A : TarskiSet.{u}} (hGY : G ⊆ Y.carrier)
    (hGop : PRE_TOPC.isOpen Y G) (hAG : A ⊆ G) : MaxADSetSub Y A ⊆ G := by
  intro z hz
  rcases mem_MaxADSetSub_iff.mp hz with ⟨a, haA, hzMa⟩
  exact th24 hGY hGop (hAG a haA) z hzMa

/-- Mizar TEX_4:39 (Th39): MaxADSet(A) ⊆ meet { G open | A ⊆ G } when non-empty. -/
theorem th39 {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hne : openSupersets Y A ≠ (∅ : TarskiSet.{u})) :
    MaxADSetSub Y A ⊆ SETFAM_1.meet (openSupersets Y A) := by
  intro z hz
  rw [SETFAM_1.def1 hne]
  intro G hG
  rcases (AXIOMS.sep_iff _ _ G).mp hG with ⟨hGb, hGop, hAG⟩
  exact th38 ((ZFMISC_1.def1 Y.carrier G).mp hGb) hGop hAG z hz

/-- Mizar TEX_4:40 (Th40): if F is closed and A ⊆ F, then MaxADSet(A) ⊆ F. -/
theorem th40 {Y : TopStruct.{u}} {F A : TarskiSet.{u}} (hFY : F ⊆ Y.carrier)
    (hFcl : PRE_TOPC.isClosed Y F) (hAF : A ⊆ F) : MaxADSetSub Y A ⊆ F := by
  intro z hz
  rcases mem_MaxADSetSub_iff.mp hz with ⟨a, haA, hzMa⟩
  exact th23 hFY hFcl (hAF a haA) z hzMa

/-- Mizar TEX_4:41 (Th41): MaxADSet(A) ⊆ meet { F closed | A ⊆ F } when non-empty. -/
theorem th41 {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hne : closedSupersets Y A ≠ (∅ : TarskiSet.{u})) :
    MaxADSetSub Y A ⊆ SETFAM_1.meet (closedSupersets Y A) := by
  intro z hz
  rw [SETFAM_1.def1 hne]
  intro F hF
  rcases (AXIOMS.sep_iff _ _ F).mp hF with ⟨hFb, hFcl, hAF⟩
  exact th40 ((ZFMISC_1.def1 Y.carrier F).mp hFb) hFcl hAF z hz

/-- Mizar TEX_4:def 12 (compatibility): in a TopSpace X, A ⊆ X is anti-discrete iff
    ∀ x ∈ A, A ⊆ Cl {x}. -/
theorem isAntiDiscreteSubset_iff_sub_Cl_singleton {X : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isAntiDiscreteSubset X A ↔ ∀ x, x ∈ A → A ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  constructor
  · intro had x hxA
    have hClCl : PRE_TOPC.isClosed X (PRE_TOPC.Cl X (TARSKI.singleton x)) :=
      (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
    exact (isAntiDiscreteSubset_iff_closed_pt hAX).mp had x _ Cl_sub hClCl
      (PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX x hxA)) x (mem_singleton_iff.mpr rfl)) hxA
  · intro h
    rw [isAntiDiscreteSubset_iff_closed_pt hAX]
    intro x F hFX hFcl hxF hxA
    have h1 := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxF)
    rw [(PRE_TOPC.th22 hFX).1 hFcl] at h1
    exact fun z hzA => h1 z (h x hxA z hzA)

/-- Mizar TEX_4:def 13 (compatibility): in a TopSpace X, A ⊆ X is anti-discrete iff
    ∀ x ∈ A, Cl A = Cl {x}. -/
theorem isAntiDiscreteSubset_iff_Cl_eq_singleton {X : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isAntiDiscreteSubset X A ↔ ∀ x, x ∈ A → PRE_TOPC.Cl X A = PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [isAntiDiscreteSubset_iff_sub_Cl_singleton hX hAX]
  constructor
  · intro h x hxA
    have h1 : PRE_TOPC.Cl X A ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
      have hm := PRE_TOPC.th19 (T := X) (h x hxA)
      rwa [PRE_TOPC.Cl_idempotent] at hm
    exact subset_antisymm h1 (PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxA))
  · intro h x hxA
    rw [← h x hxA]
    exact PRE_TOPC.th18 hAX

/-- Mizar TEX_4:def 14 (compatibility): in a TopSpace X, A ⊆ X is anti-discrete iff
    ∀ x y ∈ A, Cl {x} = Cl {y}. -/
theorem isAntiDiscreteSubset_iff_Cl_singleton_eq {X : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isAntiDiscreteSubset X A ↔
      ∀ x y, x ∈ A → y ∈ A → PRE_TOPC.Cl X (TARSKI.singleton x) = PRE_TOPC.Cl X (TARSKI.singleton y) := by
  rw [isAntiDiscreteSubset_iff_sub_Cl_singleton hX hAX]
  constructor
  · intro h x y hxA hyA
    have hxy : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) := by
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr (h y hyA x hxA))
      rwa [PRE_TOPC.Cl_idempotent] at hm
    have hyx : PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr (h x hxA y hyA))
      rwa [PRE_TOPC.Cl_idempotent] at hm
    exact subset_antisymm hxy hyx
  · intro h x hxA y hyA
    rw [← h y x hyA hxA]
    exact PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX y hyA)) y (mem_singleton_iff.mpr rfl)

/-- Mizar TEX_4:42: if D ⊆ X is anti-discrete and Cl {x} ⊆ D, then D = Cl {x}. -/
theorem th42 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x D : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hDX : D ⊆ X.carrier) (hD : isAntiDiscreteSubset X D)
    (hsub : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ D) : D = PRE_TOPC.Cl X (TARSKI.singleton x) := by
  have hxD : x ∈ D := hsub x (PRE_TOPC.th18 (singleton_sub_iff.mpr hx) x (mem_singleton_iff.mpr rfl))
  exact subset_antisymm ((isAntiDiscreteSubset_iff_sub_Cl_singleton hX hDX).mp hD x hxD) hsub

/-- Mizar TEX_4:43: A ⊆ X is anti-discrete and closed iff ∀ x ∈ A, A = Cl {x}. -/
theorem th43 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) :
    (isAntiDiscreteSubset X A ∧ PRE_TOPC.isClosed X A) ↔
      ∀ x, x ∈ A → A = PRE_TOPC.Cl X (TARSKI.singleton x) := by
  constructor
  · rintro ⟨had, hcl⟩ x hxA
    rw [← (PRE_TOPC.th22 hAX).1 hcl]
    exact (isAntiDiscreteSubset_iff_Cl_eq_singleton hX hAX).mp had x hxA
  · intro h
    have had : isAntiDiscreteSubset X A :=
      (isAntiDiscreteSubset_iff_sub_Cl_singleton hX hAX).mpr fun x hxA => (h x hxA) ▸ fun _ hz => hz
    refine ⟨had, ?_⟩
    by_cases hAe : A = (∅ : TarskiSet.{u})
    · rw [hAe]; exact PRE_TOPC.emptySubset_isClosed hX
    · have hex : ∃ x, x ∈ A := Classical.byContradiction fun hno =>
        hAe (TARSKI.extensionality fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
      rcases hex with ⟨x, hxA⟩
      rw [h x hxA]
      exact (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent

/-- Mizar TEX_4:44: a non-open anti-discrete subset of a TopSpace is boundary. -/
theorem th44 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (had : isAntiDiscreteSubset X A) (hnop : ¬ PRE_TOPC.isOpen X A) :
    TOPS_1.isBoundary X A := by
  rw [TOPS_1.th48]
  apply TARSKI.extensionality; intro x
  constructor
  · intro hxInt
    have hIntSub : TOPS_1.Int X A ⊆ A := TOPS_1.th16 hAX
    have hIntX : TOPS_1.Int X A ⊆ X.carrier := fun z hz => hAX z (hIntSub z hz)
    have hAsubInt : A ⊆ TOPS_1.Int X A :=
      had x (TOPS_1.Int X A) hIntX (TOPS_1.Int_isOpen hX A) hxInt (hIntSub x hxInt)
    have heq : A = TOPS_1.Int X A := subset_antisymm hAsubInt hIntSub
    exact False.elim (hnop (heq ▸ TOPS_1.Int_isOpen hX A))
  · intro hx; exact False.elim (not_mem_empty x hx)

/-- Mizar TEX_4:45 (Th45): if Cl {x} = {x}, then {x} is maximal_anti-discrete. -/
theorem th45 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (h : PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton x) :
    isMaximalAntiDiscreteSubset X (TARSKI.singleton x) := by
  apply th17 (singleton_sub_iff.mpr hx) (fun he => he ⟨x, mem_singleton_iff.mpr rfl⟩) (th6 x)
  exact (PRE_TOPC.th22 (singleton_sub_iff.mpr hx)).2 hX h

/-- Mizar TEX_4:46 (Th46): in a TopSpace X, MaxADSet(x) ⊆ meet { G open | x ∈ G }. -/
theorem th46 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) : MaxADSet X x ⊆ SETFAM_1.meet (openContaining X x) := by
  apply th26
  have hmem : X.carrier ∈ openContaining X x :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hx⟩
  exact fun he => not_mem_empty _ (he ▸ hmem)

/-- Mizar TEX_4:47 (Th47): in a TopSpace X, MaxADSet(x) ⊆ meet { F closed | x ∈ F }. -/
theorem th47 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) : MaxADSet X x ⊆ SETFAM_1.meet (closedContaining X x) := by
  apply th25
  have hmem : X.carrier ∈ closedContaining X x :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h),
      PRE_TOPC.wholeSubset_isClosed hX, hx⟩
  exact fun he => not_mem_empty _ (he ▸ hmem)

/-- Mizar TEX_4:48 (Th48): in a TopSpace X, MaxADSet(x) ⊆ Cl {x}. -/
theorem th48 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) : MaxADSet X x ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [th2 hX hx]; exact th47 hX hx

/-- Mizar TEX_4:49 (Th49): in a TopSpace X, MaxADSet(x) = MaxADSet(y) ↔ Cl {x} = Cl {y}. -/
theorem th49 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    MaxADSet X x = MaxADSet X y ↔ PRE_TOPC.Cl X (TARSKI.singleton x) = PRE_TOPC.Cl X (TARSKI.singleton y) := by
  constructor
  · intro heq
    have hyMx : y ∈ MaxADSet X x := (th21 hx hy).mpr heq.symm
    have hxMx : x ∈ MaxADSet X x := th18 hx x (mem_singleton_iff.mpr rfl)
    exact (isAntiDiscreteSubset_iff_Cl_singleton_eq hX (MaxADSet_sub X x)).mp (th13 hx) x y hxMx hyMx
  · intro hcl
    have hp : isAntiDiscreteSubset X (TARSKI.upair x y) := by
      have hsub : TARSKI.upair x y ⊆ X.carrier := fun z hz => by
        rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption
      rw [isAntiDiscreteSubset_iff_Cl_singleton_eq hX hsub]
      intro u v hu hv
      rcases (TARSKI.def2 x y u).mp hu with hu' | hu' <;>
        rcases (TARSKI.def2 x y v).mp hv with hv' | hv'
      · rw [hu', hv']
      · rw [hu', hv']; exact hcl
      · rw [hu', hv']; exact hcl.symm
      · rw [hu', hv']
    have hsub : TARSKI.upair x y ⊆ X.carrier := fun z hz => by
      rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption
    have hupSub : TARSKI.upair x y ⊆ MaxADSet X x :=
      th19 hsub hp ((TARSKI.def2 x y x).mpr (Or.inl rfl))
    have hyMx : y ∈ MaxADSet X x := hupSub y ((TARSKI.def2 x y y).mpr (Or.inr rfl))
    exact ((th21 hx hy).mp hyMx).symm

/-- Mizar TEX_4:50: in a TopSpace X, MaxADSet(x) misses MaxADSet(y) ↔ Cl {x} ≠ Cl {y}. -/
theorem th50 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XBOOLE_0.misses (MaxADSet X x) (MaxADSet X y) ↔
      PRE_TOPC.Cl X (TARSKI.singleton x) ≠ PRE_TOPC.Cl X (TARSKI.singleton y) := by
  constructor
  · intro hmiss hcl
    have heq := (th49 hX hx hy).mpr hcl
    have hxIn : x ∈ MaxADSet X x ∩ MaxADSet X y :=
      (XBOOLE_0.def4 _ _ x).mpr ⟨th18 hx x (mem_singleton_iff.mpr rfl),
        heq ▸ th18 hx x (mem_singleton_iff.mpr rfl)⟩
    exact not_mem_empty x (hmiss ▸ hxIn)
  · intro hne
    rcases th22 hx hy with hmiss | heq
    · exact hmiss
    · exact False.elim (hne ((th49 hX hx hy).mp heq))

/-- Mizar TEX_4:def 15 (compatibility): in a TopSpace X,
    MaxADSet(x) = Cl {x} ∩ meet { G open | x ∈ G }. -/
theorem MaxADSet_eq_Cl_inter_openMeet {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    MaxADSet X x = PRE_TOPC.Cl X (TARSKI.singleton x) ∩ SETFAM_1.meet (openContaining X x) := by
  have hXmem : X.carrier ∈ openContaining X x :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hx⟩
  have hne : openContaining X x ≠ (∅ : TarskiSet.{u}) := fun he =>
    not_mem_empty _ (he ▸ hXmem)
  apply subset_antisymm
  · intro z hz
    exact (XBOOLE_0.def4 _ _ z).mpr ⟨th48 hX hx z hz, th46 hX hx z hz⟩
  · intro y hy
    rcases (XBOOLE_0.def4 _ _ y).mp hy with ⟨hyClx, hyMeet⟩
    have hyX : y ∈ X.carrier := Cl_sub y hyClx
    have hsub1 : PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hyClx)
      rwa [PRE_TOPC.Cl_idempotent] at hm
    have hxCly : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y) := Classical.byContradiction fun hnx => by
      have hGsub : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ X.carrier :=
        fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hGop : PRE_TOPC.isOpen X (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y)) :=
        (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hGmem : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ∈ openContaining X x :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr hGsub, hGop,
          (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnx⟩⟩
      have hyG : y ∈ X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) :=
        (SETFAM_1.def1 hne).mp hyMeet _ hGmem
      exact ((XBOOLE_0.def5 _ _ y).mp hyG).2
        (PRE_TOPC.th18 (singleton_sub_iff.mpr hyX) y (mem_singleton_iff.mpr rfl))
    have hsub2 : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) := by
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxCly)
      rwa [PRE_TOPC.Cl_idempotent] at hm
    have heq : MaxADSet X x = MaxADSet X y := (th49 hX hx hyX).mpr (subset_antisymm hsub2 hsub1)
    exact (th21 hx hyX).mpr heq.symm

/-! ## Section 5: Separation of MaxADSet(x) and properties of MaxADSet(A) in TopSpaces (Th51–Th65) -/

/-- Mizar TEX_4:51 (Th51): Cl {x} ⊆ Cl {y} ↔ meet {G open | y ∈ G} ⊆ meet {G open | x ∈ G}. -/
theorem th51 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) ↔
      SETFAM_1.meet (openContaining X y) ⊆ SETFAM_1.meet (openContaining X x) := by
  have hXmemx : X.carrier ∈ openContaining X x :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hx⟩
  have hnex : openContaining X x ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty _ (he ▸ hXmemx)
  have hXmemy : X.carrier ∈ openContaining X y :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hy⟩
  have hney : openContaining X y ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty _ (he ▸ hXmemy)
  constructor
  · intro hcl z hz
    rw [SETFAM_1.def1 hnex]
    intro G hG
    rcases (AXIOMS.sep_iff _ _ G).mp hG with ⟨hGb, hGop, hxG⟩
    have hGX : G ⊆ X.carrier := (ZFMISC_1.def1 X.carrier G).mp hGb
    have hyG : y ∈ G := Classical.byContradiction fun hnyG => by
      have hFsub : X.carrier \ G ⊆ X.carrier := fun w hw => ((XBOOLE_0.def5 _ _ w).mp hw).1
      have hFcl : PRE_TOPC.isClosed X (X.carrier \ G) := isClosed_compl_of_open hGX hGop
      have hyF : TARSKI.singleton y ⊆ X.carrier \ G :=
        singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ y).mpr ⟨hy, hnyG⟩)
      have hm := PRE_TOPC.th19 (T := X) hyF
      rw [(PRE_TOPC.th22 hFsub).1 hFcl] at hm
      have hxClx : x ∈ PRE_TOPC.Cl X (TARSKI.singleton x) :=
        PRE_TOPC.th18 (singleton_sub_iff.mpr hx) x (mem_singleton_iff.mpr rfl)
      exact ((XBOOLE_0.def5 _ _ x).mp (hm x (hcl x hxClx))).2 hxG
    have hGy : G ∈ openContaining X y := (AXIOMS.sep_iff _ _ G).mpr ⟨hGb, hGop, hyG⟩
    exact (SETFAM_1.def1 hney).mp hz G hGy
  · intro hmeet
    have hxCly : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y) := Classical.byContradiction fun hnx => by
      have hGsub : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ X.carrier :=
        fun w hw => ((XBOOLE_0.def5 _ _ w).mp hw).1
      have hGop : PRE_TOPC.isOpen X (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y)) :=
        (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hGx : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ∈ openContaining X x :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr hGsub, hGop,
          (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnx⟩⟩
      have hyMeet : y ∈ SETFAM_1.meet (openContaining X y) := by
        rw [SETFAM_1.def1 hney]; intro G hG; exact ((AXIOMS.sep_iff _ _ G).mp hG).2.2
      have hyG : y ∈ X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) :=
        (SETFAM_1.def1 hnex).mp (hmeet y hyMeet) _ hGx
      exact ((XBOOLE_0.def5 _ _ y).mp hyG).2
        (PRE_TOPC.th18 (singleton_sub_iff.mpr hy) y (mem_singleton_iff.mpr rfl))
    have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxCly)
    rwa [PRE_TOPC.Cl_idempotent] at hm

/-- Mizar TEX_4:52: Cl {x} ⊆ Cl {y} ↔ MaxADSet(y) ⊆ meet {G open | x ∈ G}. -/
theorem th52 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) ↔
      MaxADSet X y ⊆ SETFAM_1.meet (openContaining X x) := by
  have hXmemx : X.carrier ∈ openContaining X x :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hx⟩
  have hnex : openContaining X x ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty _ (he ▸ hXmemx)
  constructor
  · intro hcl z hz
    exact (th51 hX hx hy).mp hcl z (th46 hX hy z hz)
  · intro hsub
    have hxCly : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y) := Classical.byContradiction fun hnx => by
      have hGsub : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ X.carrier :=
        fun w hw => ((XBOOLE_0.def5 _ _ w).mp hw).1
      have hGop : PRE_TOPC.isOpen X (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y)) :=
        (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hGx : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) ∈ openContaining X x :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr hGsub, hGop,
          (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnx⟩⟩
      have hyMy : y ∈ MaxADSet X y := th18 hy y (mem_singleton_iff.mpr rfl)
      have hyG : y ∈ X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y) :=
        (SETFAM_1.def1 hnex).mp (hsub y hyMy) _ hGx
      exact ((XBOOLE_0.def5 _ _ y).mp hyG).2
        (PRE_TOPC.th18 (singleton_sub_iff.mpr hy) y (mem_singleton_iff.mpr rfl))
    have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxCly)
    rwa [PRE_TOPC.Cl_idempotent] at hm

/-- Mizar TEX_4:53 (Th53): MaxADSet(x) misses MaxADSet(y) iff they can be separated by an open set. -/
theorem th53 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XBOOLE_0.misses (MaxADSet X x) (MaxADSet X y) ↔
      (∃ V, V ⊆ X.carrier ∧ PRE_TOPC.isOpen X V ∧ MaxADSet X x ⊆ V ∧ XBOOLE_0.misses V (MaxADSet X y)) ∨
      (∃ W, W ⊆ X.carrier ∧ PRE_TOPC.isOpen X W ∧ XBOOLE_0.misses W (MaxADSet X x) ∧ MaxADSet X y ⊆ W) := by
  constructor
  · intro hmiss
    have hneCl : PRE_TOPC.Cl X (TARSKI.singleton x) ≠ PRE_TOPC.Cl X (TARSKI.singleton y) :=
      (th50 hX hx hy).mp hmiss
    by_cases h1 : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y)
    · -- Then Cl {y} is NOT ⊆ Cl {x}, so y ∉ Cl {x}; take W = X  Cl {x}
      right
      have hnyClx : y ∉ PRE_TOPC.Cl X (TARSKI.singleton x) := fun hyClx => by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hyClx)
        rw [PRE_TOPC.Cl_idempotent] at hm
        exact hneCl (subset_antisymm h1 hm)
      let W := X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton x)
      have hWX : W ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hWop : PRE_TOPC.isOpen X W := (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hyW : y ∈ W := (XBOOLE_0.def5 _ _ y).mpr ⟨hy, hnyClx⟩
      refine ⟨W, hWX, hWop, ?_, th24 hWX hWop hyW⟩
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨hzW, hzMx⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzW).2 (th48 hX hx z hzMx)),
        fun hz => False.elim (not_mem_empty z hz)⟩
    · -- x ∉ Cl {y}; take V = X  Cl {y}
      left
      have hnxCly : x ∉ PRE_TOPC.Cl X (TARSKI.singleton y) := fun hxCly => by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxCly)
        rw [PRE_TOPC.Cl_idempotent] at hm
        exact h1 hm
      let V := X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton y)
      have hVX : V ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hVop : PRE_TOPC.isOpen X V := (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hxV : x ∈ V := (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnxCly⟩
      refine ⟨V, hVX, hVop, th24 hVX hVop hxV, ?_⟩
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨hzV, hzMy⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzV).2 (th48 hX hy z hzMy)),
        fun hz => False.elim (not_mem_empty z hz)⟩
  · rintro (⟨V, _, _, hMxV, hVMy⟩ | ⟨W, _, _, hWMx, hMyW⟩)
    · apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨hzx, hzy⟩ => False.elim (not_mem_empty z (hVMy ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hMxV z hzx, hzy⟩)),
        fun hz => False.elim (not_mem_empty z hz)⟩
    · apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨hzx, hzy⟩ => False.elim (not_mem_empty z (hWMx ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hMyW z hzy, hzx⟩)),
        fun hz => False.elim (not_mem_empty z hz)⟩

/-- Mizar TEX_4:54: MaxADSet(x) misses MaxADSet(y) iff they can be separated by a closed set. -/
theorem th54 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XBOOLE_0.misses (MaxADSet X x) (MaxADSet X y) ↔
      (∃ E, E ⊆ X.carrier ∧ PRE_TOPC.isClosed X E ∧ MaxADSet X x ⊆ E ∧ XBOOLE_0.misses E (MaxADSet X y)) ∨
      (∃ F, F ⊆ X.carrier ∧ PRE_TOPC.isClosed X F ∧ XBOOLE_0.misses F (MaxADSet X x) ∧ MaxADSet X y ⊆ F) := by
  rw [th53 hX hx hy]
  constructor
  · rintro (⟨V, hVX, hVop, hMxV, hVMy⟩ | ⟨W, hWX, hWop, hWMx, hMyW⟩)
    · right
      refine ⟨X.carrier \ V, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isClosed_compl_of_open hVX hVop, ?_, ?_⟩
      · apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨hzCV, hzMx⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzCV).2 (hMxV z hzMx)),
          fun hz => False.elim (not_mem_empty z hz)⟩
      · intro z hzMy
        exact (XBOOLE_0.def5 _ _ z).mpr ⟨MaxADSet_sub X y z hzMy, fun hzV =>
          not_mem_empty z (hVMy ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzV, hzMy⟩)⟩
    · left
      refine ⟨X.carrier \ W, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isClosed_compl_of_open hWX hWop, ?_, ?_⟩
      · intro z hzMx
        exact (XBOOLE_0.def5 _ _ z).mpr ⟨MaxADSet_sub X x z hzMx, fun hzW =>
          not_mem_empty z (hWMx ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzW, hzMx⟩)⟩
      · apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨hzCW, hzMy⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzCW).2 (hMyW z hzMy)),
          fun hz => False.elim (not_mem_empty z hz)⟩
  · rintro (⟨E, hEX, hEcl, hMxE, hEMy⟩ | ⟨F, hFX, hFcl, hFMx, hMyF⟩)
    · right
      refine ⟨X.carrier \ E, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isOpen_compl_of_closed hEcl, ?_, ?_⟩
      · apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨hzCE, hzMx⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzCE).2 (hMxE z hzMx)),
          fun hz => False.elim (not_mem_empty z hz)⟩
      · intro z hzMy
        exact (XBOOLE_0.def5 _ _ z).mpr ⟨MaxADSet_sub X y z hzMy, fun hzE =>
          not_mem_empty z (hEMy ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzE, hzMy⟩)⟩
    · left
      refine ⟨X.carrier \ F, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isOpen_compl_of_closed hFcl, ?_, ?_⟩
      · intro z hzMx
        exact (XBOOLE_0.def5 _ _ z).mpr ⟨MaxADSet_sub X x z hzMx, fun hzF =>
          not_mem_empty z (hFMx ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzF, hzMx⟩)⟩
      · apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨hzCF, hzMy⟩ => False.elim (((XBOOLE_0.def5 _ _ z).mp hzCF).2 (hMyF z hzMy)),
          fun hz => False.elim (not_mem_empty z hz)⟩

/-- Mizar TEX_4:55 (Th55): in a TopSpace X, MaxADSet(A) ⊆ meet { G open | A ⊆ G }. -/
theorem th55 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : MaxADSetSub X A ⊆ SETFAM_1.meet (openSupersets X A) := by
  apply th39
  have hmem : X.carrier ∈ openSupersets X A :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h), hX.1, hAX⟩
  exact fun he => not_mem_empty _ (he ▸ hmem)

/-- Mizar TEX_4:56 (Th56): if P is open in X, then MaxADSet(P) = P. -/
theorem th56 {X : TopStruct.{u}} {P : TarskiSet.{u}} (hPX : P ⊆ X.carrier)
    (hPop : PRE_TOPC.isOpen X P) : MaxADSetSub X P = P :=
  subset_antisymm (th38 hPX hPop (fun _ h => h)) (th32 hPX)

/-- Mizar TEX_4:57: MaxADSet(Int A) = Int A. -/
theorem th57 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : MaxADSetSub X (TOPS_1.Int X A) = TOPS_1.Int X A :=
  th56 (fun z hz => hAX z (TOPS_1.th16 hAX z hz)) (TOPS_1.Int_isOpen hX A)

/-- Mizar TEX_4:58 (Th58): in a TopSpace X, MaxADSet(A) ⊆ meet { F closed | A ⊆ F }. -/
theorem th58 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : MaxADSetSub X A ⊆ SETFAM_1.meet (closedSupersets X A) := by
  apply th41
  have hmem : X.carrier ∈ closedSupersets X A :=
    (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ h => h),
      PRE_TOPC.wholeSubset_isClosed hX, hAX⟩
  exact fun he => not_mem_empty _ (he ▸ hmem)

/-- Mizar TEX_4:59 (Th59): in a TopSpace X, MaxADSet(A) ⊆ Cl A. -/
theorem th59 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : MaxADSetSub X A ⊆ PRE_TOPC.Cl X A := by
  rw [th1 hX hAX]; exact th58 hX hAX

/-- Mizar TEX_4:60 (Th60): if P is closed in X, then MaxADSet(P) = P. -/
theorem th60 {X : TopStruct.{u}} {P : TarskiSet.{u}} (hPX : P ⊆ X.carrier)
    (hPcl : PRE_TOPC.isClosed X P) : MaxADSetSub X P = P :=
  subset_antisymm (th40 hPX hPcl (fun _ h => h)) (th32 hPX)

/-- Mizar TEX_4:61: MaxADSet(Cl A) = Cl A. -/
theorem th61 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (A : TarskiSet.{u}) :
    MaxADSetSub X (PRE_TOPC.Cl X A) = PRE_TOPC.Cl X A :=
  th60 Cl_sub ((PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent)

/-- Mizar TEX_4:62: Cl (MaxADSet(A)) = Cl A. -/
theorem th62 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : PRE_TOPC.Cl X (MaxADSetSub X A) = PRE_TOPC.Cl X A := by
  have h1 : PRE_TOPC.Cl X (MaxADSetSub X A) ⊆ PRE_TOPC.Cl X A := by
    have hm := PRE_TOPC.th19 (T := X) (th59 hX hAX)
    rwa [PRE_TOPC.Cl_idempotent] at hm
  exact subset_antisymm h1 (PRE_TOPC.th19 (T := X) (th32 hAX))

/-- Mizar TEX_4:63: MaxADSet(A) = MaxADSet(B) → Cl A = Cl B. -/
theorem th63 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hBX : B ⊆ X.carrier)
    (h : MaxADSetSub X A = MaxADSetSub X B) : PRE_TOPC.Cl X A = PRE_TOPC.Cl X B := by
  rw [← th62 hX hAX, ← th62 hX hBX, h]

/-- Mizar TEX_4:64: if P or Q is closed, MaxADSet(P ∩ Q) = MaxADSet(P) ∩ MaxADSet(Q). -/
theorem th64 {X : TopStruct.{u}} {P Q : TarskiSet.{u}}
    (hPX : P ⊆ X.carrier) (hQX : Q ⊆ X.carrier)
    (hcl : PRE_TOPC.isClosed X P ∨ PRE_TOPC.isClosed X Q) :
    MaxADSetSub X (P ∩ Q) = MaxADSetSub X P ∩ MaxADSetSub X Q := by
  apply subset_antisymm (th37 P Q)
  intro z hz
  rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzMP, hzMQ⟩
  rcases hcl with hPcl | hQcl
  · rw [th60 hPX hPcl] at hzMP
    rcases mem_MaxADSetSub_iff.mp hzMQ with ⟨q, hqQ, hzMq⟩
    have hMqSubP : MaxADSet X q ⊆ P := by
      have h1 : MaxADSet X z = MaxADSet X q := (th21 (hQX q hqQ) (hPX z hzMP)).mp hzMq
      rw [← h1]; exact th23 hPX hPcl hzMP
    have hqP : q ∈ P := hMqSubP q (th18 (hQX q hqQ) q (mem_singleton_iff.mpr rfl))
    exact mem_MaxADSetSub_iff.mpr ⟨q, (XBOOLE_0.def4 _ _ q).mpr ⟨hqP, hqQ⟩, hzMq⟩
  · rw [th60 hQX hQcl] at hzMQ
    rcases mem_MaxADSetSub_iff.mp hzMP with ⟨p, hpP, hzMp⟩
    have hMpSubQ : MaxADSet X p ⊆ Q := by
      have h1 : MaxADSet X z = MaxADSet X p := (th21 (hPX p hpP) (hQX z hzMQ)).mp hzMp
      rw [← h1]; exact th23 hQX hQcl hzMQ
    have hpQ : p ∈ Q := hMpSubQ p (th18 (hPX p hpP) p (mem_singleton_iff.mpr rfl))
    exact mem_MaxADSetSub_iff.mpr ⟨p, (XBOOLE_0.def4 _ _ p).mpr ⟨hpP, hpQ⟩, hzMp⟩

/-- Mizar TEX_4:65: if P or Q is open, MaxADSet(P ∩ Q) = MaxADSet(P) ∩ MaxADSet(Q). -/
theorem th65 {X : TopStruct.{u}} {P Q : TarskiSet.{u}}
    (hPX : P ⊆ X.carrier) (hQX : Q ⊆ X.carrier)
    (hop : PRE_TOPC.isOpen X P ∨ PRE_TOPC.isOpen X Q) :
    MaxADSetSub X (P ∩ Q) = MaxADSetSub X P ∩ MaxADSetSub X Q := by
  apply subset_antisymm (th37 P Q)
  intro z hz
  rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzMP, hzMQ⟩
  rcases hop with hPop | hQop
  · rw [th56 hPX hPop] at hzMP
    rcases mem_MaxADSetSub_iff.mp hzMQ with ⟨q, hqQ, hzMq⟩
    have hMqSubP : MaxADSet X q ⊆ P := by
      have h1 : MaxADSet X z = MaxADSet X q := (th21 (hQX q hqQ) (hPX z hzMP)).mp hzMq
      rw [← h1]; exact th24 hPX hPop hzMP
    have hqP : q ∈ P := hMqSubP q (th18 (hQX q hqQ) q (mem_singleton_iff.mpr rfl))
    exact mem_MaxADSetSub_iff.mpr ⟨q, (XBOOLE_0.def4 _ _ q).mpr ⟨hqP, hqQ⟩, hzMq⟩
  · rw [th56 hQX hQop] at hzMQ
    rcases mem_MaxADSetSub_iff.mp hzMP with ⟨p, hpP, hzMp⟩
    have hMpSubQ : MaxADSet X p ⊆ Q := by
      have h1 : MaxADSet X z = MaxADSet X p := (th21 (hPX p hpP) (hQX z hzMQ)).mp hzMp
      rw [← h1]; exact th24 hQX hQop hzMQ
    have hpQ : p ∈ Q := hMpSubQ p (th18 (hPX p hpP) p (mem_singleton_iff.mpr rfl))
    exact mem_MaxADSetSub_iff.mpr ⟨p, (XBOOLE_0.def4 _ _ p).mpr ⟨hpP, hpQ⟩, hzMp⟩

/-! ## Section 6: Anti-discrete subspaces, MaxADSspace(x), and MaxADSspace(A) (Def16–Def18, Th66–Th89) -/

/-- Mizar TEX_4:66 (Th66): if a subspace Y0 of Y is anti-discrete, its carrier A is an anti-discrete subset of Y. -/
theorem th66 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {A : TarskiSet.{u}}
    (hA : A = Y0.carrier) (had : TDLAT_3.isAntiDiscrete Y0) : isAntiDiscreteSubset Y A := by
  subst hA
  rw [isAntiDiscreteSubset_iff_open]
  intro G hGY hGop
  have hAGsub : Y0.carrier ∩ G ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1
  have hAGop : PRE_TOPC.isOpen Y0 (Y0.carrier ∩ G) :=
    (hsub.2 _ hAGsub).mpr ⟨G, hGY, hGop, by rw [XBOOLE_0.inter_comm]⟩
  have hY0top : PRE_TOPC.isTopSpace Y0 := TDLAT_3.antiDiscrete_isTopSpace had
  rcases (TDLAT_3.th18 hY0top).mp had _ hAGsub hAGop with hemp | hfull
  · exact Or.inl hemp
  · right
    intro z hz
    exact ((XBOOLE_0.def4 _ _ z).mp (hfull.symm ▸ hz)).2

/-- Mizar TEX_4:67 (Th67): if Y0 is a TopSpace-like subspace of Y whose carrier A is an
    anti-discrete subset of Y, then Y0 is anti-discrete. -/
theorem th67 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (hY0top : PRE_TOPC.isTopSpace Y0) {A : TarskiSet.{u}} (hA : A = Y0.carrier)
    (had : isAntiDiscreteSubset Y A) : TDLAT_3.isAntiDiscrete Y0 := by
  subst hA
  rw [TDLAT_3.th18 hY0top]
  intro P hP hPop
  rcases (hsub.2 P hP).mp hPop with ⟨G, hGY, hGop, hGP⟩
  rcases isAntiDiscreteSubset_iff_open.mp had G hGY hGop with hmiss | hsubG
  · left
    rw [hGP, XBOOLE_0.inter_comm]; exact hmiss
  · right
    rw [hGP, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 hsubG

/-- Mizar TEX_4:68: if Y0 misses or is a subspace of every open subspace X0 of X,
    then Y0 is anti-discrete. -/
theorem th68 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hsubY : PRE_TOPC.isSubSpace Y0 X)
    (h : ∀ X0 : TopStruct.{u}, TSEP_1.isOpenSubSpace X X0 →
      TSEP_1.missesSubSpace Y0.toOneSorted X0.toOneSorted ∨ PRE_TOPC.isSubSpace Y0 X0) :
    TDLAT_3.isAntiDiscrete Y0 := by
  apply th67 hsubY (PRE_TOPC.subSpace_isTopSpace hX hsubY) rfl
  rw [isAntiDiscreteSubset_iff_open]
  intro G hGX hGop
  let X0 := PRE_TOPC.restrictTop X G
  have hX0sub : PRE_TOPC.isSubSpace X0 X := PRE_TOPC.restrictTop_isSubSpace hGX
  have hX0car : X0.carrier = G := PRE_TOPC.restrictTop_carrier X G
  have hX0op : TSEP_1.isOpenSubSpace X X0 := fun A _ hA => by rw [hA, hX0car]; exact hGop
  rcases h X0 hX0op with hmiss | hsub0
  · left; exact hX0car ▸ hmiss
  · right; exact hX0car ▸ hsub0.1

/-- Mizar TEX_4:69: if Y0 misses or is a subspace of every closed subspace X0 of X,
    then Y0 is anti-discrete. -/
theorem th69 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hsubY : PRE_TOPC.isSubSpace Y0 X)
    (h : ∀ X0 : TopStruct.{u}, BORSUK_1.isClosedSubSpace X X0 →
      TSEP_1.missesSubSpace Y0.toOneSorted X0.toOneSorted ∨ PRE_TOPC.isSubSpace Y0 X0) :
    TDLAT_3.isAntiDiscrete Y0 := by
  apply th67 hsubY (PRE_TOPC.subSpace_isTopSpace hX hsubY) rfl
  rw [isAntiDiscreteSubset_iff_closed hsubY.1]
  intro F hFX hFcl
  let X0 := PRE_TOPC.restrictTop X F
  have hX0sub : PRE_TOPC.isSubSpace X0 X := PRE_TOPC.restrictTop_isSubSpace hFX
  have hX0car : X0.carrier = F := PRE_TOPC.restrictTop_carrier X F
  have hX0cl : BORSUK_1.isClosedSubSpace X X0 := ⟨hX0sub, hX0car.symm ▸ hFcl⟩
  rcases h X0 hX0cl with hmiss | hsub0
  · left; exact hX0car ▸ hmiss
  · right; exact hX0car ▸ hsub0.1

/-- Mizar TEX_4:70: an anti-discrete subspace Y0 of X misses or is a subspace of every open subspace X0. -/
theorem th70 {X Y0 X0 : TopStruct.{u}} (hsubY : PRE_TOPC.isSubSpace Y0 X)
    (had : TDLAT_3.isAntiDiscrete Y0) (hX0sub : PRE_TOPC.isSubSpace X0 X)
    (hX0op : TSEP_1.isOpenSubSpace X X0) :
    TSEP_1.missesSubSpace Y0.toOneSorted X0.toOneSorted ∨ PRE_TOPC.isSubSpace Y0 X0 := by
  have hYad : isAntiDiscreteSubset X Y0.carrier := th66 hsubY rfl had
  rcases isAntiDiscreteSubset_iff_open.mp hYad X0.carrier hX0sub.1 (hX0op X0.carrier hX0sub.1 rfl) with hmiss | hsub0
  · exact Or.inl hmiss
  · exact Or.inr ((TSEP_1.th4 hsubY hX0sub).mp hsub0)

/-- Mizar TEX_4:71: an anti-discrete subspace Y0 of X misses or is a subspace of every closed subspace X0. -/
theorem th71 {X Y0 X0 : TopStruct.{u}} (hsubY : PRE_TOPC.isSubSpace Y0 X)
    (had : TDLAT_3.isAntiDiscrete Y0) (hX0cl : BORSUK_1.isClosedSubSpace X X0) :
    TSEP_1.missesSubSpace Y0.toOneSorted X0.toOneSorted ∨ PRE_TOPC.isSubSpace Y0 X0 := by
  have hYad : isAntiDiscreteSubset X Y0.carrier := th66 hsubY rfl had
  rcases (isAntiDiscreteSubset_iff_closed hsubY.1).mp hYad X0.carrier hX0cl.1.1 hX0cl.2 with hmiss | hsub0
  · exact Or.inl hmiss
  · exact Or.inr ((TSEP_1.th4 hsubY hX0cl.1).mp hsub0)

/-- Mizar TEX_4:def 16: IT is a maximal anti-discrete subspace of Y. -/
def isMaximalAntiDiscreteSubSpace (Y IT : TopStruct.{u}) : Prop :=
  TDLAT_3.isAntiDiscrete IT ∧
    ∀ Y0 : TopStruct.{u}, PRE_TOPC.isSubSpace Y0 Y → TDLAT_3.isAntiDiscrete Y0 →
      IT.carrier ⊆ Y0.carrier → IT.carrier = Y0.carrier

/-- Mizar TEX_4:72 (Th72): for a subspace Y0 of a TopSpace X with carrier A,
    Y0 is maximal_anti-discrete iff A is maximal_anti-discrete. -/
theorem th72 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hsubY : PRE_TOPC.isSubSpace Y0 X)
    {A : TarskiSet.{u}} (hA : A = Y0.carrier) :
    isMaximalAntiDiscreteSubSpace X Y0 ↔ isMaximalAntiDiscreteSubset X A := by
  subst hA
  constructor
  · rintro ⟨had0, hmax0⟩
    refine ⟨th66 hsubY rfl had0, fun D hDX hDad hYD => ?_⟩
    let Z0 := PRE_TOPC.restrictTop X D
    have hZsub : PRE_TOPC.isSubSpace Z0 X := PRE_TOPC.restrictTop_isSubSpace hDX
    have hZcar : Z0.carrier = D := PRE_TOPC.restrictTop_carrier X D
    have hZad : TDLAT_3.isAntiDiscrete Z0 :=
      th67 hZsub (PRE_TOPC.subSpace_isTopSpace hX hZsub) hZcar.symm hDad
    rw [← hZcar]
    exact hmax0 Z0 hZsub hZad (hZcar.symm ▸ hYD)
  · rintro ⟨hAad, hAmax⟩
    refine ⟨th67 hsubY (PRE_TOPC.subSpace_isTopSpace hX hsubY) rfl hAad, fun Z0 hZsub hZad hYZ => ?_⟩
    exact hAmax Z0.carrier hZsub.1 (th66 hZsub rfl hZad) hYZ

/-- Mizar TEX_4:def 17: MaxADSspace(x) is the strict subspace of Y with carrier MaxADSet(x). -/
noncomputable def MaxADSspace (Y : TopStruct.{u}) (x : TarskiSet.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop Y (MaxADSet Y x)

theorem MaxADSspace_carrier (Y : TopStruct.{u}) (x : TarskiSet.{u}) :
    (MaxADSspace Y x).carrier = MaxADSet Y x :=
  PRE_TOPC.restrictTop_carrier Y (MaxADSet Y x)

theorem MaxADSspace_isSubSpace (Y : TopStruct.{u}) (x : TarskiSet.{u}) :
    PRE_TOPC.isSubSpace (MaxADSspace Y x) Y :=
  PRE_TOPC.restrictTop_isSubSpace (MaxADSet_sub Y x)

theorem MaxADSspace_isMaximalAntiDiscrete {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    isMaximalAntiDiscreteSubSpace X (MaxADSspace X x) :=
  (th72 hX (MaxADSspace_isSubSpace X x) (MaxADSspace_carrier X x).symm).mpr (th20 hx)

/-- Mizar TEX_4:73: Sspace(x) is a subspace of MaxADSspace(x). -/
theorem th73 {Y : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ Y.carrier) :
    PRE_TOPC.isSubSpace (TEX_2.Sspace Y x) (MaxADSspace Y x) := by
  apply (TSEP_1.th4 (TEX_2.Sspace_isSubSpace hx) (MaxADSspace_isSubSpace Y x)).mp
  rw [TEX_2.Sspace_carrier, MaxADSspace_carrier]
  exact th18 hx

/-- Mizar TEX_4:74: y ∈ MaxADSspace(x) ↔ MaxADSspace(y) = MaxADSspace(x). -/
theorem th74 {Y : TopStruct.{u}} {x y : TarskiSet.{u}} (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
    y ∈ (MaxADSspace Y x).carrier ↔ MaxADSspace Y y = MaxADSspace Y x := by
  rw [MaxADSspace_carrier, th21 hx hy]
  constructor
  · intro heq; unfold MaxADSspace; rw [heq]
  · intro heq; rw [← MaxADSspace_carrier Y y, ← MaxADSspace_carrier Y x, heq]

/-- Mizar TEX_4:75: MaxADSspace(x) misses MaxADSspace(y) or MaxADSspace(x) = MaxADSspace(y). -/
theorem th75 {Y : TopStruct.{u}} {x y : TarskiSet.{u}} (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
    XBOOLE_0.misses (MaxADSspace Y x).carrier (MaxADSspace Y y).carrier ∨
    MaxADSspace Y x = MaxADSspace Y y := by
  rw [MaxADSspace_carrier, MaxADSspace_carrier]
  rcases th22 hx hy with hmiss | heq
  · exact Or.inl hmiss
  · right; unfold MaxADSspace; rw [heq]

/-- Mizar TEX_4:76: if X0 is a closed subspace of X and x ∈ X0, then MaxADSspace(x) is a subspace of X0. -/
theorem th76 {X X0 : TopStruct.{u}} {x : TarskiSet.{u}}
    (hX0cl : BORSUK_1.isClosedSubSpace X X0) (hx0 : x ∈ X0.carrier) :
    PRE_TOPC.isSubSpace (MaxADSspace X x) X0 := by
  apply (TSEP_1.th4 (MaxADSspace_isSubSpace X x) hX0cl.1).mp
  rw [MaxADSspace_carrier]
  exact th23 hX0cl.1.1 hX0cl.2 hx0

/-- Mizar TEX_4:77: if X0 is an open subspace of X and x ∈ X0, then MaxADSspace(x) is a subspace of X0. -/
theorem th77 {X X0 : TopStruct.{u}} {x : TarskiSet.{u}}
    (hX0sub : PRE_TOPC.isSubSpace X0 X) (hX0op : TSEP_1.isOpenSubSpace X X0)
    (hx0 : x ∈ X0.carrier) :
    PRE_TOPC.isSubSpace (MaxADSspace X x) X0 := by
  apply (TSEP_1.th4 (MaxADSspace_isSubSpace X x) hX0sub).mp
  rw [MaxADSspace_carrier]
  exact th24 hX0sub.1 (hX0op X0.carrier hX0sub.1 rfl) hx0

/-- Mizar TEX_4:78: if Cl {x} = {x}, then Sspace(x) is maximal_anti-discrete. -/
theorem th78 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (h : PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton x) :
    isMaximalAntiDiscreteSubSpace X (TEX_2.Sspace X x) :=
  (th72 hX (TEX_2.Sspace_isSubSpace hx) (TEX_2.Sspace_carrier X x).symm).mpr (th45 hX hx h)

/-- Mizar TEX_4:79: A is a subset of Sspace(A) (= Y|A). -/
theorem th79 {Y : TopStruct.{u}} (A : TarskiSet.{u}) :
    A ⊆ (PRE_TOPC.restrictTop Y A).carrier := by
  intro _ h; rw [PRE_TOPC.restrictTop_carrier]; exact h

/-- Mizar TEX_4:80: if A ⊆ Y0 for a subspace Y0 of Y, then Y|A is a subspace of Y0. -/
theorem th80 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {A : TarskiSet.{u}}
    (hAY0 : A ⊆ Y0.carrier) : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop Y A) Y0 := by
  have hAY : A ⊆ Y.carrier := fun z hz => hsub.1 z (hAY0 z hz)
  apply (TSEP_1.th4 (PRE_TOPC.restrictTop_isSubSpace hAY) hsub).mp
  rw [PRE_TOPC.restrictTop_carrier]; exact hAY0

/-- Mizar TEX_4:def 18: MaxADSspace(A) is the strict subspace of Y with carrier MaxADSet(A). -/
noncomputable def MaxADSspaceSub (Y : TopStruct.{u}) (A : TarskiSet.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop Y (MaxADSetSub Y A)

theorem MaxADSspaceSub_carrier (Y : TopStruct.{u}) (A : TarskiSet.{u}) :
    (MaxADSspaceSub Y A).carrier = MaxADSetSub Y A :=
  PRE_TOPC.restrictTop_carrier Y (MaxADSetSub Y A)

theorem MaxADSspaceSub_isSubSpace (Y : TopStruct.{u}) (A : TarskiSet.{u}) :
    PRE_TOPC.isSubSpace (MaxADSspaceSub Y A) Y :=
  PRE_TOPC.restrictTop_isSubSpace (MaxADSetSub_sub Y A)

/-- Mizar TEX_4:81: A ⊆ MaxADSspace(A). -/
theorem th81 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    A ⊆ (MaxADSspaceSub Y A).carrier := by
  rw [MaxADSspaceSub_carrier]; exact th32 hAY

/-- Mizar TEX_4:82: Y|A is a subspace of MaxADSspace(A). -/
theorem th82 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop Y A) (MaxADSspaceSub Y A) :=
  th80 (MaxADSspaceSub_isSubSpace Y A) (th81 hAY)

/-- Mizar TEX_4:83: MaxADSspace(x) = MaxADSspace({x}). -/
theorem th83 {Y : TopStruct.{u}} (x : TarskiSet.{u}) :
    MaxADSspace Y x = MaxADSspaceSub Y (TARSKI.singleton x) := by
  unfold MaxADSspace MaxADSspaceSub
  rw [th28 x]

/-- Mizar TEX_4:84: A ⊆ B → MaxADSspace(A) is a subspace of MaxADSspace(B). -/
theorem th84 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    PRE_TOPC.isSubSpace (MaxADSspaceSub Y A) (MaxADSspaceSub Y B) := by
  apply (TSEP_1.th4 (MaxADSspaceSub_isSubSpace Y A) (MaxADSspaceSub_isSubSpace Y B)).mp
  rw [MaxADSspaceSub_carrier, MaxADSspaceSub_carrier]
  exact th31 hAB

/-- Mizar TEX_4:85: MaxADSspace(A) = MaxADSspace(MaxADSet(A)). -/
theorem th85 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    MaxADSspaceSub Y A = MaxADSspaceSub Y (MaxADSetSub Y A) := by
  unfold MaxADSspaceSub
  rw [← th33 hAY]

/-- Mizar TEX_4:86: A ⊆ MaxADSspace(B) → MaxADSspace(A) is a subspace of MaxADSspace(B). -/
theorem th86 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hBY : B ⊆ Y.carrier)
    (h : A ⊆ (MaxADSspaceSub Y B).carrier) :
    PRE_TOPC.isSubSpace (MaxADSspaceSub Y A) (MaxADSspaceSub Y B) := by
  rw [MaxADSspaceSub_carrier] at h
  apply (TSEP_1.th4 (MaxADSspaceSub_isSubSpace Y A) (MaxADSspaceSub_isSubSpace Y B)).mp
  rw [MaxADSspaceSub_carrier, MaxADSspaceSub_carrier]
  exact th34 hBY h

/-- Mizar TEX_4:87: B ⊆ MaxADSspace(A) ∧ A ⊆ MaxADSspace(B) ↔ MaxADSspace(A) = MaxADSspace(B). -/
theorem th87 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier) :
    (B ⊆ (MaxADSspaceSub Y A).carrier ∧ A ⊆ (MaxADSspaceSub Y B).carrier) ↔
      MaxADSspaceSub Y A = MaxADSspaceSub Y B := by
  rw [MaxADSspaceSub_carrier, MaxADSspaceSub_carrier]
  constructor
  · rintro ⟨hBA, hAB⟩
    unfold MaxADSspaceSub; rw [th35 hAY hBY hBA hAB]
  · intro heq
    have hcar : MaxADSetSub Y A = MaxADSetSub Y B := by
      rw [← MaxADSspaceSub_carrier Y A, ← MaxADSspaceSub_carrier Y B, heq]
    exact ⟨hcar.symm ▸ th32 hBY, hcar ▸ th32 hAY⟩

/-- Mizar TEX_4:88: if X0 is an open subspace of X and A ⊆ X0, then MaxADSspace(A) is a subspace of X0. -/
theorem th88 {X X0 : TopStruct.{u}} {A : TarskiSet.{u}}
    (hX0sub : PRE_TOPC.isSubSpace X0 X) (hX0op : TSEP_1.isOpenSubSpace X X0)
    (hAX0 : A ⊆ X0.carrier) :
    PRE_TOPC.isSubSpace (MaxADSspaceSub X A) X0 := by
  apply (TSEP_1.th4 (MaxADSspaceSub_isSubSpace X A) hX0sub).mp
  rw [MaxADSspaceSub_carrier]
  exact th38 hX0sub.1 (hX0op X0.carrier hX0sub.1 rfl) hAX0

/-- Mizar TEX_4:89: if X0 is a closed subspace of X and A ⊆ X0, then MaxADSspace(A) is a subspace of X0. -/
theorem th89 {X X0 : TopStruct.{u}} {A : TarskiSet.{u}}
    (hX0cl : BORSUK_1.isClosedSubSpace X X0) (hAX0 : A ⊆ X0.carrier) :
    PRE_TOPC.isSubSpace (MaxADSspaceSub X A) X0 := by
  apply (TSEP_1.th4 (MaxADSspaceSub_isSubSpace X A) hX0cl.1).mp
  rw [MaxADSspaceSub_carrier]
  exact th40 hX0cl.1.1 hX0cl.2 hAX0

end TEX_4
