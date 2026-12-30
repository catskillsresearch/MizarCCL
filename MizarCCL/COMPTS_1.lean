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
public import MizarCCL.FUNCT_4
public import MizarCCL.FINSET_1
public import MizarCCL.ORDERS_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2

@[expose] public section

namespace COMPTS_1

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem subset_trans {A B C : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C :=
  fun x hx => h2 x (h1 x hx)

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

private theorem apply_mem_codomain {f X Y x : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f X Y) (hxd : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x ∈ Y := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.th1 hffun.2).mpr ⟨hxd, rfl⟩
  rcases (ZFMISC_1.def2 X Y _).mp (hfn.1.2 _ hp) with ⟨a, b, _, hbY, hab⟩
  rcases (TARSKI.pair_inj.mp hab) with ⟨_, hb⟩
  exact hb ▸ hbY

private theorem image_sub_codomain {f X Y P : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f X Y) : RELAT_1.image f P ⊆ Y := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  intro y hy
  rcases RELAT_1.th110.mp hy with ⟨x, hxd, hxy, _⟩
  have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hffun.2).mp hxy).2
  rw [hyeq]; exact apply_mem_codomain hfn hxd

private theorem open_empty {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isOpen T (∅ : TarskiSet.{u}) := by
  have h := hT.2.1 (∅ : TarskiSet.{u})
    (fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx))
    (fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx))
  have hu : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    exact ⟨fun ⟨_, _, hA⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hA),
           fun hx => False.elim ((XBOOLE_0.empty_iff _).mp hx)⟩
  rw [hu] at h; exact h

private theorem open_carrier {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isOpen T T.carrier := hT.1

private theorem open_union_fam {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {F : TarskiSet.{u}} (hF : TOPS_2.isOpenFamily T F) :
    PRE_TOPC.isOpen T (TARSKI.union F) :=
  hT.2.1 F (fun A hA => T.topology_family A (hF A hA)) (fun A hA => hF A hA)

private theorem open_inter2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isOpen T A) (hB : PRE_TOPC.isOpen T B) :
    PRE_TOPC.isOpen T (A ∩ B) :=
  hT.2.2 A B ((ZFMISC_1.def1 T.carrier A).mp (T.topology_family A hA))
    ((ZFMISC_1.def1 T.carrier B).mp (T.topology_family B hB)) hA hB

private theorem open_union2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isOpen T A) (hB : PRE_TOPC.isOpen T B) :
    PRE_TOPC.isOpen T (A ∪ B) := by
  have hfam : TARSKI.upair A B ⊆ T.topology := by
    intro X hX
    rcases (TARSKI.def2 A B X).mp hX with rfl | rfl
    · exact hA
    · exact hB
  have hu : TARSKI.union (TARSKI.upair A B) = A ∪ B := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4, XBOOLE_0.def3]
    constructor
    · rintro ⟨X, hxX, hXp⟩
      rcases (TARSKI.def2 A B X).mp hXp with rfl | rfl
      · exact Or.inl hxX
      · exact Or.inr hxX
    · rintro (hxA | hxB)
      · exact ⟨A, hxA, (TARSKI.def2 A B A).mpr (Or.inl rfl)⟩
      · exact ⟨B, hxB, (TARSKI.def2 A B B).mpr (Or.inr rfl)⟩
  rw [← hu]; exact hT.2.1 _ (fun X hX => T.topology_family X (hfam X hX)) hfam

private theorem closed_union2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isClosed T A) (hB : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isClosed T (A ∪ B) := by
  have hc : PRE_TOPC.compl T.toOneSorted (A ∪ B) =
      PRE_TOPC.compl T.toOneSorted A ∩ PRE_TOPC.compl T.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    change x ∈ T.carrier \ (A ∪ B) ↔ x ∈ (T.carrier \ A) ∩ (T.carrier \ B)
    rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨hxT, hnot⟩ => ⟨⟨hxT, fun h => hnot (Or.inl h)⟩, ⟨hxT, fun h => hnot (Or.inr h)⟩⟩,
           fun ⟨⟨hxT, hna⟩, ⟨_, hnb⟩⟩ => ⟨hxT, fun h => h.elim hna hnb⟩⟩
  change PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (A ∪ B))
  rw [hc]; exact open_inter2 hT hA hB

private theorem closed_inter2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isClosed T A) (hB : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isClosed T (A ∩ B) := by
  have hc : PRE_TOPC.compl T.toOneSorted (A ∩ B) =
      PRE_TOPC.compl T.toOneSorted A ∪ PRE_TOPC.compl T.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    change x ∈ T.carrier \ (A ∩ B) ↔ x ∈ (T.carrier \ A) ∪ (T.carrier \ B)
    rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
    constructor
    · rintro ⟨hxT, hnot⟩
      by_cases hxa : x ∈ A
      · exact Or.inr ⟨hxT, fun hxb => hnot ⟨hxa, hxb⟩⟩
      · exact Or.inl ⟨hxT, hxa⟩
    · rintro (⟨hxT, hna⟩ | ⟨hxT, hnb⟩)
      · exact ⟨hxT, fun ⟨hxa, _⟩ => hna hxa⟩
      · exact ⟨hxT, fun ⟨_, hxb⟩ => hnb hxb⟩
  change PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (A ∩ B))
  rw [hc]; exact open_union2 hT hA hB

private theorem open_finite_inter {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {F : TarskiSet.{u}} (hFne : F ≠ (∅ : TarskiSet.{u})) (hFfin : FINSET_1.isFinite F)
    (hFopen : TOPS_2.isOpenFamily T F) :
    PRE_TOPC.isOpen T (SETFAM_1.meet F) := by
  have hP : ∀ X, FINSET_1.isFinite X → X ≠ (∅ : TarskiSet.{u}) →
      TOPS_2.isOpenFamily T X → PRE_TOPC.isOpen T (SETFAM_1.meet X) := by
    intro X hXfin
    refine FINSET_1.sch_Finite (fun Y => Y ≠ (∅ : TarskiSet.{u}) →
        TOPS_2.isOpenFamily T Y → PRE_TOPC.isOpen T (SETFAM_1.meet Y))
      hXfin (fun h => False.elim (h rfl)) ?_
    intro x B _ _ hIH _ hopen
    have hBx : ∀ y, y ∈ B → PRE_TOPC.isOpen T y := fun y hy =>
      hopen y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
    have hxop : PRE_TOPC.isOpen T x :=
      hopen x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
    by_cases hB : B = (∅ : TarskiSet.{u})
    · have heq : B ∪ TARSKI.singleton x = TARSKI.singleton x := by
        rw [hB]; apply TARSKI.extensionality; intro z
        rw [XBOOLE_0.def3]
        exact ⟨fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff z).mp h0)) id, Or.inr⟩
      rw [heq, SETFAM_1.th10]
      exact hxop
    · have hBop := hIH hB hBx
      have hmeet : SETFAM_1.meet (B ∪ TARSKI.singleton x) = SETFAM_1.meet B ∩ x := by
        have hne1 : B ∪ TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := by
          intro h0
          have hm : x ∈ B ∪ TARSKI.singleton x :=
            (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl))
          rw [h0] at hm; exact (XBOOLE_0.empty_iff x).mp hm
        apply TARSKI.extensionality; intro z
        rw [SETFAM_1.def1 hne1, XBOOLE_0.def4, SETFAM_1.def1 hB]
        constructor
        · intro hall
          exact ⟨fun Y hY => hall Y ((XBOOLE_0.def3 _ _ Y).mpr (Or.inl hY)),
                 hall x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))⟩
        · rintro ⟨hB2, hzx⟩ Y hY
          rcases (XBOOLE_0.def3 _ _ Y).mp hY with hYB | hYx
          · exact hB2 Y hYB
          · rw [(TARSKI.def1 x Y).mp hYx]; exact hzx
      rw [hmeet]; exact open_inter2 hT hBop hxop
  exact hP F hFfin hFne hFopen

private theorem finite_image_of_finite {f X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (RELAT_1.image f X) := by
  refine FINSET_1.sch_Finite (fun Y => FINSET_1.isFinite (RELAT_1.image f Y)) hX ?_ ?_
  · have h0 : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro y
      rw [RELAT_1.th110]
      exact ⟨fun ⟨_, _, _, h⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h),
             fun hy => False.elim ((XBOOLE_0.empty_iff _).mp hy)⟩
    rw [h0]; exact FINSET_1.empty_isFinite
  · intro x B _ _ hIH
    have heq : RELAT_1.image f (B ∪ TARSKI.singleton x) =
        RELAT_1.image f B ∪ RELAT_1.image f (TARSKI.singleton x) := by
      apply TARSKI.extensionality; intro y
      rw [XBOOLE_0.def3, RELAT_1.th110, RELAT_1.th110, RELAT_1.th110]
      constructor
      · rintro ⟨a, ha1, ha2, ha3⟩
        rcases (XBOOLE_0.def3 _ _ a).mp ha3 with h | h
        · exact Or.inl ⟨a, ha1, ha2, h⟩
        · exact Or.inr ⟨a, ha1, ha2, h⟩
      · rintro (⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩)
        · exact ⟨a, ha1, ha2, (XBOOLE_0.def3 _ _ a).mpr (Or.inl h)⟩
        · exact ⟨a, ha1, ha2, (XBOOLE_0.def3 _ _ a).mpr (Or.inr h)⟩
    rw [heq]
    apply FINSET_1.union_isFinite hIH
    by_cases hxd : x ∈ RELAT_1.dom f
    · have hs : RELAT_1.image f (TARSKI.singleton x) = TARSKI.singleton (FUNCT_1.apply f x) := by
        apply TARSKI.extensionality; intro y
        rw [RELAT_1.th110, TARSKI.def1]
        constructor
        · rintro ⟨a, _, ha2, has⟩
          rw [(TARSKI.def1 x a).mp has] at ha2
          exact ((FUNCT_1.th1 hf.2).mp ha2).2
        · intro hy; rw [hy]
          exact ⟨x, hxd, (FUNCT_1.th1 hf.2).mpr ⟨hxd, rfl⟩, (TARSKI.def1 x x).mpr rfl⟩
      rw [hs]; exact FINSET_1.singleton_isFinite _
    · have h0 : RELAT_1.image f (TARSKI.singleton x) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro y
        rw [RELAT_1.th110]
        exact ⟨fun ⟨a, ha1, _, has⟩ => False.elim (hxd ((TARSKI.def1 x a).mp has ▸ ha1)),
               fun hy => False.elim ((XBOOLE_0.empty_iff _).mp hy)⟩
      rw [h0]; exact FINSET_1.empty_isFinite

-- ============================================================================
-- Section 1: Compactness Definitions & Separation Compatibility (Def1 - Def4)
-- ============================================================================

/-- Mizar COMPTS_1:def 1: T is compact. -/
def isCompact (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
    SETFAM_1.isCover F T.carrier → TOPS_2.isOpenFamily T F →
    ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ⊆ F ∧
      SETFAM_1.isCover G T.carrier ∧ FINSET_1.isFinite G

/-- Mizar COMPTS_1:def 2 (redefinition compatibility for regular). -/
theorem def2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isRegular T ↔
      ∀ p P, PRE_TOPC.isPoint p T.toOneSorted → P ⊆ T.carrier → P ≠ (∅ : TarskiSet.{u}) →
        PRE_TOPC.isClosed T P → p ∈ PRE_TOPC.compl T.toOneSorted P →
        ∃ W V, W ⊆ T.carrier ∧ V ⊆ T.carrier ∧ PRE_TOPC.isOpen T W ∧ PRE_TOPC.isOpen T V ∧
          p ∈ W ∧ P ⊆ V ∧ XBOOLE_0.misses W V := by
  constructor
  · intro hreg p P hp hP _ hPcl hpc; exact hreg p P hp hP hPcl hpc
  · intro h p P hp hP hPcl hpc
    by_cases hP0 : P = (∅ : TarskiSet.{u})
    · refine ⟨T.carrier, ∅, fun _ hx => hx, fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx),
              open_carrier hT, open_empty hT, ((XBOOLE_0.def5 _ _ p).mp hpc).1, ?_, ?_⟩
      · rw [hP0]
      · apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4]
        exact ⟨fun h => h.2, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    · exact h p P hp hP hP0 hPcl hpc

/-- Mizar COMPTS_1:def 3 (redefinition compatibility for normal). -/
theorem def3 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isNormal T ↔
      ∀ W V, W ⊆ T.carrier → V ⊆ T.carrier → W ≠ (∅ : TarskiSet.{u}) → V ≠ (∅ : TarskiSet.{u}) →
        PRE_TOPC.isClosed T W → PRE_TOPC.isClosed T V → XBOOLE_0.misses W V →
        ∃ P Q, P ⊆ T.carrier ∧ Q ⊆ T.carrier ∧ PRE_TOPC.isOpen T P ∧ PRE_TOPC.isOpen T Q ∧
          W ⊆ P ∧ V ⊆ Q ∧ XBOOLE_0.misses P Q := by
  constructor
  · intro hnorm W V hW hV _ _ hWcl hVcl hmiss; exact hnorm W V hW hV hWcl hVcl hmiss
  · intro h W V hW hV hWcl hVcl hmiss
    by_cases hW0 : W = (∅ : TarskiSet.{u})
    · refine ⟨∅, T.carrier, fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx),
              fun _ hx => hx, open_empty hT, open_carrier hT,
              fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp (hW0 ▸ hx)), hV, ?_⟩
      apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4]
      exact ⟨fun h => h.1, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    · by_cases hV0 : V = (∅ : TarskiSet.{u})
      · refine ⟨T.carrier, ∅, fun _ hx => hx,
                fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx),
                open_carrier hT, open_empty hT, hW,
                fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp (hV0 ▸ hx)), ?_⟩
        apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4]
        exact ⟨fun h => h.2, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
      · exact h W V hW hV hW0 hV0 hWcl hVcl hmiss

/-- Mizar COMPTS_1:def 4: P is compact (compact subset of T). -/
def isCompactSubset (T : PRE_TOPC.TopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
    SETFAM_1.isCover F P → TOPS_2.isOpenFamily T F →
    ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ⊆ F ∧
      SETFAM_1.isCover G P ∧ FINSET_1.isFinite G

-- ============================================================================
-- Section 2: Basic Compactness & Subspace Theorems (Th1 - Th5)
-- ============================================================================

/-- Mizar COMPTS_1:1: T is compact iff [#]T is compact. -/
theorem th1 {T : PRE_TOPC.TopStruct.{u}} :
    isCompact T ↔ isCompactSubset T T.carrier := Iff.rfl

/-- Mizar COMPTS_1:2: subspace compactness for Q ⊆ [#]A. -/
theorem th2 {T A : PRE_TOPC.TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T)
    {Q : TarskiSet.{u}} (hQA : Q ⊆ A.carrier) :
    isCompactSubset T Q ↔ isCompactSubset A Q := by
  constructor
  · intro hQT F hFfam hFcov hFopen
    rcases XBOOLE_0.sch_separation T.topology (fun V => V ∩ A.carrier ∈ F) with ⟨F', hF'⟩
    have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier := fun V hV =>
      T.topology_family V ((hF' V).mp hV).1
    have hF'open : TOPS_2.isOpenFamily T F' := fun V hV => ((hF' V).mp hV).1
    have hF'cov : SETFAM_1.isCover F' Q := by
      intro x hxQ
      rcases (TARSKI.def4 F x).mp (hFcov x hxQ) with ⟨U, hxU, hUF⟩
      have hUsub : U ⊆ A.carrier := (ZFMISC_1.def1 A.carrier U).mp (hFfam U hUF)
      rcases (hsub.2 U hUsub).mp (hFopen U hUF) with ⟨V, _, hVop, hUV⟩
      have hxV : x ∈ V := ((XBOOLE_0.def4 V A.carrier x).mp (hUV ▸ hxU)).1
      exact (TARSKI.def4 F' x).mpr ⟨V, hxV, (hF' V).mpr ⟨hVop, hUV ▸ hUF⟩⟩
    rcases hQT F' hF'fam hF'cov hF'open with ⟨G', _, hG'sub, hG'cov, hG'fin⟩
    rcases FUNCT_1.sch_Lambda G' (fun V => V ∩ A.carrier) with ⟨f, hffun, hfdom, hfval⟩
    have hGsub : RELAT_1.image f G' ⊆ F := by
      intro U hU
      rcases RELAT_1.th110.mp hU with ⟨V, _, hVU, hVG'⟩
      have hUeq : U = V ∩ A.carrier := by
        rw [← hfval V hVG']; exact ((FUNCT_1.th1 hffun.2).mp hVU).2
      rw [hUeq]; exact ((hF' V).mp (hG'sub V hVG')).2
    have hGcov : SETFAM_1.isCover (RELAT_1.image f G') Q := by
      intro x hxQ
      rcases (TARSKI.def4 G' x).mp (hG'cov x hxQ) with ⟨V, hxV, hVG'⟩
      have hVdom : V ∈ RELAT_1.dom f := hfdom.symm ▸ hVG'
      have hUmem : V ∩ A.carrier ∈ RELAT_1.image f G' := by
        rw [RELAT_1.th110]
        exact ⟨V, hVdom, by rw [← hfval V hVG']; exact (FUNCT_1.th1 hffun.2).mpr ⟨hVdom, rfl⟩, hVG'⟩
      exact (TARSKI.def4 _ x).mpr ⟨V ∩ A.carrier, (XBOOLE_0.def4 V A.carrier x).mpr ⟨hxV, hQA x hxQ⟩, hUmem⟩
    exact ⟨RELAT_1.image f G', subset_trans hGsub hFfam, hGsub, hGcov, finite_image_of_finite hffun hG'fin⟩
  · intro hQA_comp F hFfam hFcov hFopen
    rcases FUNCT_1.sch_Lambda F (fun V => V ∩ A.carrier) with ⟨f, hffun, hfdom, hfval⟩
    let F' := RELAT_1.image f F
    have hF'fam : SETFAM_1.isSubsetFamily F' A.carrier := by
      intro U hU
      rcases RELAT_1.th110.mp hU with ⟨V, _, hVU, hVF⟩
      have hUeq : U = V ∩ A.carrier := by
        rw [← hfval V hVF]; exact ((FUNCT_1.th1 hffun.2).mp hVU).2
      rw [hUeq]; exact (ZFMISC_1.def1 A.carrier _).mpr (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
    have hF'open : TOPS_2.isOpenFamily A F' := by
      intro U hU
      rcases RELAT_1.th110.mp hU with ⟨V, _, hVU, hVF⟩
      have hUeq : U = V ∩ A.carrier := by
        rw [← hfval V hVF]; exact ((FUNCT_1.th1 hffun.2).mp hVU).2
      exact (hsub.2 U ((ZFMISC_1.def1 A.carrier U).mp (hF'fam U hU))).mpr ⟨V, (ZFMISC_1.def1 T.carrier V).mp (hFfam V hVF), hFopen V hVF, hUeq⟩
    have hF'cov : SETFAM_1.isCover F' Q := by
      intro x hxQ
      rcases (TARSKI.def4 F x).mp (hFcov x hxQ) with ⟨V, hxV, hVF⟩
      have hVdom : V ∈ RELAT_1.dom f := hfdom.symm ▸ hVF
      have hUmem : V ∩ A.carrier ∈ F' := by
        rw [RELAT_1.th110]
        exact ⟨V, hVdom, by rw [← hfval V hVF]; exact (FUNCT_1.th1 hffun.2).mpr ⟨hVdom, rfl⟩, hVF⟩
      exact (TARSKI.def4 F' x).mpr ⟨V ∩ A.carrier, (XBOOLE_0.def4 V A.carrier x).mpr ⟨hxV, hQA x hxQ⟩, hUmem⟩
    rcases hQA_comp F' hF'fam hF'cov hF'open with ⟨G, _, hGsub, hGcov, hGfin⟩
    have hGrng : G ⊆ RELAT_1.rng f := by
      intro U hU
      rcases RELAT_1.th110.mp (hGsub U hU) with ⟨V, hVdom, hVU, _⟩
      exact (FUNCT_1.def3 hffun.2).mpr ⟨V, hVdom, ((FUNCT_1.th1 hffun.2).mp hVU).2⟩
    rcases ORDERS_1.th85 hffun hGfin hGrng with ⟨X, hXdom, hXfin, hXim⟩
    have hXsub : X ⊆ F := fun V hV => hfdom ▸ hXdom V hV
    have hXcov : SETFAM_1.isCover X Q := by
      intro x hxQ
      rcases (TARSKI.def4 G x).mp (hGcov x hxQ) with ⟨U, hxU, hUG⟩
      rw [← hXim] at hUG
      rcases RELAT_1.th110.mp hUG with ⟨V, _, hVU, hVX⟩
      have hUeq : U = V ∩ A.carrier := by
        rw [← hfval V (hXsub V hVX)]; exact ((FUNCT_1.th1 hffun.2).mp hVU).2
      rw [hUeq] at hxU
      exact (TARSKI.def4 X x).mpr ⟨V, ((XBOOLE_0.def4 V A.carrier x).mp hxU).1, hVX⟩
    exact ⟨X, subset_trans hXsub hFfam, hXsub, hXcov, hXfin⟩

/-- Mizar COMPTS_1:3: P is compact iff T|P is compact. -/
theorem th3 {T : PRE_TOPC.TopStruct.{u}} {P : TarskiSet.{u}} (hP : P ⊆ T.carrier) :
    isCompactSubset T P ↔ isCompact (PRE_TOPC.restrictTop T P) := by
  have hsub := PRE_TOPC.restrictTop_isSubSpace hP
  have hcar : (PRE_TOPC.restrictTop T P).carrier = P := PRE_TOPC.restrictTop_carrier T P
  rw [th1, hcar]
  exact th2 hsub (hcar ▸ fun _ hx => hx)

/-- Mizar COMPTS_1:4: finite intersection property characterization of compactness. -/
theorem th4 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (_hT : PRE_TOPC.isTopSpace T) :
    isCompact T ↔
      ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
        FINSET_1.isCentered F → TOPS_2.isClosedFamily T F →
        SETFAM_1.meet F ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hcomp F hFfam hFcen hFcl hmeet0
    let G := SETFAM_1.complement T.carrier F
    have hGfam : SETFAM_1.isSubsetFamily G T.carrier := SETFAM_1.complement_isSubsetFamily T.carrier F
    have hFne : F ≠ (∅ : TarskiSet.{u}) := hFcen.1
    have hGopen : TOPS_2.isOpenFamily T G := by
      intro U hU
      have hUsub : U ⊆ T.carrier := (ZFMISC_1.def1 T.carrier U).mp (hGfam U hU)
      have hCU : SUBSET_1.compl T.carrier U ∈ F := (SETFAM_1.def7 hUsub).mp hU
      have hcl : PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier U)) := hFcl _ hCU
      have heq : SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier U) = U := by
        apply TARSKI.extensionality; intro x
        change x ∈ T.carrier \ (T.carrier \ U) ↔ x ∈ U
        rw [XBOOLE_0.def5, XBOOLE_0.def5]
        exact ⟨fun ⟨hxT, hnot⟩ => Classical.byContradiction (fun hnu => hnot ⟨hxT, hnu⟩),
               fun hxU => ⟨hUsub x hxU, fun ⟨_, hnu⟩ => hnu hxU⟩⟩
      rw [heq] at hcl; exact hcl
    have hGcov : SETFAM_1.isCover G T.carrier := by
      change T.carrier ⊆ TARSKI.union G
      rw [TOPS_2.th7 hFfam hFne, hmeet0]
      intro x hx; exact (XBOOLE_0.def5 _ _ x).mpr ⟨hx, (XBOOLE_0.empty_iff x).mp⟩
    rcases hcomp G hGfam hGcov hGopen with ⟨G', hG'fam, hG'sub, hG'cov, hG'fin⟩
    let F' := SETFAM_1.complement T.carrier G'
    have hF'sub : F' ⊆ F := by
      intro A hA
      have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (SETFAM_1.complement_isSubsetFamily T.carrier G' A hA)
      have hCA : SUBSET_1.compl T.carrier A ∈ G' := (SETFAM_1.def7 hAsub).mp hA
      have hCAsub : SUBSET_1.compl T.carrier A ⊆ T.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
      have hCCA : SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier A) ∈ F :=
        (SETFAM_1.def7 hCAsub).mp (hG'sub _ hCA)
      have heq : SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier A) = A := by
        apply TARSKI.extensionality; intro x
        change x ∈ T.carrier \ (T.carrier \ A) ↔ x ∈ A
        rw [XBOOLE_0.def5, XBOOLE_0.def5]
        exact ⟨fun ⟨hxT, hnot⟩ => Classical.byContradiction (fun hna => hnot ⟨hxT, hna⟩),
               fun hxA => ⟨hAsub x hxA, fun ⟨_, hna⟩ => hna hxA⟩⟩
      rw [heq] at hCCA; exact hCCA
    have hF'fin : FINSET_1.isFinite F' := (TOPS_2.th8 hG'fam).mpr hG'fin
    have hG'ne : G' ≠ (∅ : TarskiSet.{u}) := by
      intro h0; apply hTne
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
      rcases (TARSKI.def4 G' x).mp (hG'cov x hx) with ⟨_, _, hUG'⟩
      rw [h0] at hUG'; exact False.elim ((XBOOLE_0.empty_iff _).mp hUG')
    have hF'ne : F' ≠ (∅ : TarskiSet.{u}) := (TOPS_2.th5 hG'fam).mp hG'ne
    have hF'meet : SETFAM_1.meet F' = (∅ : TarskiSet.{u}) := by
      rw [TOPS_2.th6 hG'fam hG'ne]
      apply TARSKI.extensionality; intro x
      change x ∈ T.carrier \ TARSKI.union G' ↔ x ∈ (∅ : TarskiSet.{u})
      rw [XBOOLE_0.def5]
      exact ⟨fun ⟨hxT, hnu⟩ => False.elim (hnu (hG'cov x hxT)),
             fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    exact hFcen.2 F' hF'ne hF'sub hF'fin hF'meet
  · intro hfip F hFfam hFcov hFopen
    refine Classical.byContradiction (fun hno => ?_)
    let G := SETFAM_1.complement T.carrier F
    have hGfam : SETFAM_1.isSubsetFamily G T.carrier := SETFAM_1.complement_isSubsetFamily T.carrier F
    have hFne : F ≠ (∅ : TarskiSet.{u}) := by
      intro h0; apply hTne
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
      rcases (TARSKI.def4 F x).mp (hFcov x hx) with ⟨_, _, hUF⟩
      rw [h0] at hUF; exact False.elim ((XBOOLE_0.empty_iff _).mp hUF)
    have hGne : G ≠ (∅ : TarskiSet.{u}) := (TOPS_2.th5 hFfam).mp hFne
    have hGcl : TOPS_2.isClosedFamily T G := by
      intro A hA
      have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hGfam A hA)
      exact hFopen _ ((SETFAM_1.def7 hAsub).mp hA)
    have hGcen : FINSET_1.isCentered G := by
      refine ⟨hGne, fun G' hG'ne hG'sub hG'fin hG'meet => ?_⟩
      have hG'fam : SETFAM_1.isSubsetFamily G' T.carrier := subset_trans hG'sub hGfam
      let F' := SETFAM_1.complement T.carrier G'
      have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier :=
        SETFAM_1.complement_isSubsetFamily T.carrier G'
      have hF'sub : F' ⊆ F := by
        intro U hU
        have hUsub : U ⊆ T.carrier := (ZFMISC_1.def1 T.carrier U).mp (hF'fam U hU)
        have hCU : SUBSET_1.compl T.carrier U ∈ G' := (SETFAM_1.def7 hUsub).mp hU
        have hCUsub : SUBSET_1.compl T.carrier U ⊆ T.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
        have hCCU : SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier U) ∈ F :=
          (SETFAM_1.def7 hCUsub).mp (hG'sub _ hCU)
        have heq : SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier U) = U := by
          apply TARSKI.extensionality; intro x
          change x ∈ T.carrier \ (T.carrier \ U) ↔ x ∈ U
          rw [XBOOLE_0.def5, XBOOLE_0.def5]
          exact ⟨fun ⟨hxT, hnot⟩ => Classical.byContradiction (fun hnu => hnot ⟨hxT, hnu⟩),
                 fun hxU => ⟨hUsub x hxU, fun ⟨_, hnu⟩ => hnu hxU⟩⟩
        rw [heq] at hCCU; exact hCCU
      have hF'cov : SETFAM_1.isCover F' T.carrier := by
        change T.carrier ⊆ TARSKI.union F'
        rw [TOPS_2.th7 hG'fam hG'ne, hG'meet]
        intro x hx; exact (XBOOLE_0.def5 _ _ x).mpr ⟨hx, (XBOOLE_0.empty_iff x).mp⟩
      exact hno ⟨F', hF'fam, hF'sub, hF'cov, (TOPS_2.th8 hG'fam).mpr hG'fin⟩
    have hGmeet : SETFAM_1.meet G = (∅ : TarskiSet.{u}) := by
      rw [TOPS_2.th6 hFfam hFne]
      apply TARSKI.extensionality; intro x
      change x ∈ T.carrier \ TARSKI.union F ↔ x ∈ (∅ : TarskiSet.{u})
      rw [XBOOLE_0.def5]
      exact ⟨fun ⟨hxT, hnu⟩ => False.elim (hnu (hFcov x hxT)),
             fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    exact hfip G hGfam hGcen hGcl hGmeet

/-- Mizar COMPTS_1:5: closed-family empty-intersection characterization of compactness. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace T) :
    isCompact T ↔
      ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
        F ≠ (∅ : TarskiSet.{u}) → TOPS_2.isClosedFamily T F →
        SETFAM_1.meet F = (∅ : TarskiSet.{u}) →
        ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ≠ (∅ : TarskiSet.{u}) ∧
          G ⊆ F ∧ FINSET_1.isFinite G ∧ SETFAM_1.meet G = (∅ : TarskiSet.{u}) := by
  rw [th4 hTne hT]
  constructor
  · intro hfip F hFfam hFne hFcl hmeet0
    refine Classical.byContradiction (fun hno => ?_)
    have hcen : FINSET_1.isCentered F :=
      ⟨hFne, fun G hGne hGsub hGfin hGmeet =>
        hno ⟨G, subset_trans hGsub hFfam, hGne, hGsub, hGfin, hGmeet⟩⟩
    exact hfip F hFfam hcen hFcl hmeet0
  · intro h F hFfam hFcen hFcl hmeet0
    rcases h F hFfam hFcen.1 hFcl hmeet0 with ⟨G, _, hGne, hGsub, hGfin, hGmeet⟩
    exact hFcen.2 G hGne hGsub hGfin hGmeet

-- ============================================================================
-- Section 3: Hausdorff, Closedness, Regularity, Normality (Th6 - Th13)
-- ============================================================================

/-- Mizar COMPTS_1:6: separating a point from a compact set in a Hausdorff space. -/
theorem th6 {TS : PRE_TOPC.TopStruct.{u}} (_hTne : TS.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace TS) (hT2 : PRE_TOPC.isT2 TS)
    {A p : TarskiSet.{u}} (hAsub : A ⊆ TS.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hAcomp : isCompactSubset TS A) (hp : PRE_TOPC.isPoint p TS.toOneSorted)
    (hpc : p ∈ PRE_TOPC.compl TS.toOneSorted A) :
    ∃ PS QS, PS ⊆ TS.carrier ∧ QS ⊆ TS.carrier ∧
      PRE_TOPC.isOpen TS PS ∧ PRE_TOPC.isOpen TS QS ∧
      p ∈ PS ∧ A ⊆ QS ∧ XBOOLE_0.misses PS QS := by
  classical
  have hpNotA : p ∉ A := ((XBOOLE_0.def5 _ _ p).mp hpc).2
  rcases XBOOLE_0.sch_separation TS.topology
      (fun Q => ∃ P, P ∈ TS.topology ∧ p ∈ P ∧ XBOOLE_0.misses P Q) with ⟨F, hF⟩
  have hFfam : SETFAM_1.isSubsetFamily F TS.carrier := fun Q hQ =>
    TS.topology_family Q ((hF Q).mp hQ).1
  have hFopen : TOPS_2.isOpenFamily TS F := fun Q hQ => ((hF Q).mp hQ).1
  have hFcov : SETFAM_1.isCover F A := by
    intro q hqA
    have hpq : p ≠ q := fun heq => hpNotA (heq ▸ hqA)
    rcases hT2 p q hp (mem_elem (hAsub q hqA)) hpq with ⟨P, Q, _, _, hPop, hQop, hpP, hqQ, hmiss⟩
    exact (TARSKI.def4 F q).mpr ⟨Q, hqQ, (hF Q).mpr ⟨hQop, P, hPop, hpP, hmiss⟩⟩
  rcases hAcomp F hFfam hFcov hFopen with ⟨G, _, hGsub, hGcov, hGfin⟩
  have hGne : G ≠ (∅ : TarskiSet.{u}) := by
    intro h0; apply hAne
    apply TARSKI.extensionality; intro q
    refine ⟨fun hq => ?_, fun hq => False.elim ((XBOOLE_0.empty_iff q).mp hq)⟩
    rcases (TARSKI.def4 G q).mp (hGcov q hq) with ⟨_, _, hQG⟩
    rw [h0] at hQG; exact False.elim ((XBOOLE_0.empty_iff _).mp hQG)
  let pickP : TarskiSet.{u} → TarskiSet.{u} := fun Q =>
    if h : ∃ P, P ∈ TS.topology ∧ p ∈ P ∧ XBOOLE_0.misses P Q then Classical.choose h else TS.carrier
  have hpick : ∀ Q, Q ∈ G →
      PRE_TOPC.isOpen TS (pickP Q) ∧ p ∈ pickP Q ∧ XBOOLE_0.misses (pickP Q) Q := by
    intro Q hQG
    have hex : ∃ P, P ∈ TS.topology ∧ p ∈ P ∧ XBOOLE_0.misses P Q := ((hF Q).mp (hGsub Q hQG)).2
    dsimp only [pickP]; rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  rcases FUNCT_1.sch_Lambda G pickP with ⟨f, hffun, hfdom, hfval⟩
  let H := RELAT_1.image f G
  have hHne : H ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hGne with ⟨Q, hQG⟩
    have hQd : Q ∈ RELAT_1.dom f := hfdom.symm ▸ hQG
    have hm : pickP Q ∈ H := by
      rw [RELAT_1.th110]
      exact ⟨Q, hQd, by rw [← hfval Q hQG]; exact (FUNCT_1.th1 hffun.2).mpr ⟨hQd, rfl⟩, hQG⟩
    intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hHfin : FINSET_1.isFinite H := finite_image_of_finite hffun hGfin
  have hHopen : TOPS_2.isOpenFamily TS H := by
    intro P hP
    rcases RELAT_1.th110.mp hP with ⟨Q, _, hQP, hQG⟩
    have hPeq : P = pickP Q := by rw [← hfval Q hQG]; exact ((FUNCT_1.th1 hffun.2).mp hQP).2
    rw [hPeq]; exact (hpick Q hQG).1
  let PS := SETFAM_1.meet H
  let QS := TARSKI.union G
  have hPSop : PRE_TOPC.isOpen TS PS := open_finite_inter hT hHne hHfin hHopen
  have hQSop : PRE_TOPC.isOpen TS QS := open_union_fam hT (fun Q hQ => hFopen Q (hGsub Q hQ))
  have hPSsub : PS ⊆ TS.carrier := (ZFMISC_1.def1 TS.carrier PS).mp (TS.topology_family PS hPSop)
  have hQSsub : QS ⊆ TS.carrier := (ZFMISC_1.def1 TS.carrier QS).mp (TS.topology_family QS hQSop)
  have hpPS : p ∈ PS := by
    rw [SETFAM_1.def1 hHne]
    intro P hP
    rcases RELAT_1.th110.mp hP with ⟨Q, _, hQP, hQG⟩
    have hPeq : P = pickP Q := by rw [← hfval Q hQG]; exact ((FUNCT_1.th1 hffun.2).mp hQP).2
    rw [hPeq]; exact (hpick Q hQG).2.1
  have hmiss : XBOOLE_0.misses PS QS := by
    apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hzPS, hzQS⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    rcases (TARSKI.def4 G z).mp hzQS with ⟨Q, hzQ, hQG⟩
    have hQd : Q ∈ RELAT_1.dom f := hfdom.symm ▸ hQG
    have hPQmem : pickP Q ∈ H := by
      rw [RELAT_1.th110]
      exact ⟨Q, hQd, by rw [← hfval Q hQG]; exact (FUNCT_1.th1 hffun.2).mpr ⟨hQd, rfl⟩, hQG⟩
    have hzP : z ∈ pickP Q := (SETFAM_1.def1 hHne).mp hzPS (pickP Q) hPQmem
    have hm : z ∈ pickP Q ∩ Q := (XBOOLE_0.def4 _ _ z).mpr ⟨hzP, hzQ⟩
    rw [(hpick Q hQG).2.2] at hm; exact hm
  exact ⟨PS, QS, hPSsub, hQSsub, hPSop, hQSop, hpPS, hGcov, hmiss⟩

/-- Mizar COMPTS_1:7: every compact subset of a Hausdorff space is closed. -/
theorem th7 {TS : PRE_TOPC.TopStruct.{u}} (hTne : TS.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace TS) (hT2 : PRE_TOPC.isT2 TS)
    {PS : TarskiSet.{u}} (hPS : PS ⊆ TS.carrier) (hcomp : isCompactSubset TS PS) :
    PRE_TOPC.isClosed TS PS := by
  by_cases hPS0 : PS = (∅ : TarskiSet.{u})
  · change PRE_TOPC.isOpen TS (TS.carrier \ PS)
    rw [hPS0]
    have heq : TS.carrier \ (∅ : TarskiSet.{u}) = TS.carrier := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun hx => ⟨hx, (XBOOLE_0.empty_iff x).mp⟩⟩
    rw [heq]; exact open_carrier hT
  · rcases XBOOLE_0.sch_separation TS.topology (fun U => U ⊆ PRE_TOPC.compl TS.toOneSorted PS) with ⟨F, hF⟩
    have heq : PRE_TOPC.compl TS.toOneSorted PS = TARSKI.union F := by
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4]
      constructor
      · intro hpc
        have hpT : p ∈ TS.carrier := ((XBOOLE_0.def5 _ _ p).mp hpc).1
        rcases th6 hTne hT hT2 hPS hPS0 hcomp (mem_elem hpT) hpc with
          ⟨W, V, hWsub, _, hWop, _, hpW, hPSV, hmiss⟩
        have hWcompl : W ⊆ PRE_TOPC.compl TS.toOneSorted PS := by
          intro x hxW
          refine (XBOOLE_0.def5 _ _ x).mpr ⟨hWsub x hxW, fun hxPS => ?_⟩
          have hm : x ∈ W ∩ V := (XBOOLE_0.def4 _ _ x).mpr ⟨hxW, hPSV x hxPS⟩
          rw [hmiss] at hm; exact (XBOOLE_0.empty_iff x).mp hm
        exact ⟨W, hpW, (hF W).mpr ⟨hWop, hWcompl⟩⟩
      · rintro ⟨W, hpW, hWF⟩
        exact ((hF W).mp hWF).2 p hpW
    change PRE_TOPC.isOpen TS (PRE_TOPC.compl TS.toOneSorted PS)
    rw [heq]
    exact open_union_fam hT (fun W hW => ((hF W).mp hW).1)

/-- Mizar COMPTS_1:8: every closed subset of a compact space is compact. -/
theorem th8 {T : PRE_TOPC.TopStruct.{u}} (hcomp : isCompact T)
    {P : TarskiSet.{u}} (hP : P ⊆ T.carrier) (hPcl : PRE_TOPC.isClosed T P) :
    isCompactSubset T P := by
  intro F hFfam hFcov hFopen
  let C := PRE_TOPC.compl T.toOneSorted P
  let F' := F ∪ TARSKI.singleton C
  have hCsub : C ⊆ T.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUF | hUC
    · exact hFfam U hUF
    · rw [(TARSKI.def1 C U).mp hUC]; exact (ZFMISC_1.def1 T.carrier C).mpr hCsub
  have hF'open : TOPS_2.isOpenFamily T F' := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUF | hUC
    · exact hFopen U hUF
    · rw [(TARSKI.def1 C U).mp hUC]; exact hPcl
  have hF'cov : SETFAM_1.isCover F' T.carrier := by
    intro x hxT
    by_cases hxP : x ∈ P
    · rcases (TARSKI.def4 F x).mp (hFcov x hxP) with ⟨U, hxU, hUF⟩
      exact (TARSKI.def4 F' x).mpr ⟨U, hxU, (XBOOLE_0.def3 _ _ U).mpr (Or.inl hUF)⟩
    · exact (TARSKI.def4 F' x).mpr ⟨C, (XBOOLE_0.def5 _ _ x).mpr ⟨hxT, hxP⟩,
        (XBOOLE_0.def3 _ _ C).mpr (Or.inr ((TARSKI.def1 C C).mpr rfl))⟩
  rcases hcomp F' hF'fam hF'cov hF'open with ⟨G', _, hG'sub, hG'cov, hG'fin⟩
  let G := G' \ TARSKI.singleton C
  have hGsub : G ⊆ F := by
    intro U hU
    rcases (XBOOLE_0.def5 _ _ U).mp hU with ⟨hUG', hnC⟩
    rcases (XBOOLE_0.def3 _ _ U).mp (hG'sub U hUG') with hUF | hUC
    · exact hUF
    · exact False.elim (hnC hUC)
  have hGcov : SETFAM_1.isCover G P := by
    intro x hxP
    rcases (TARSKI.def4 G' x).mp (hG'cov x (hP x hxP)) with ⟨U, hxU, hUG'⟩
    have hUC : U ≠ C := fun h => ((XBOOLE_0.def5 _ _ x).mp (h ▸ hxU)).2 hxP
    exact (TARSKI.def4 G x).mpr ⟨U, hxU,
      (XBOOLE_0.def5 _ _ U).mpr ⟨hUG', fun hs => hUC ((TARSKI.def1 C U).mp hs)⟩⟩
  exact ⟨G, subset_trans hGsub hFfam, hGsub, hGcov,
         FINSET_1.subset_isFinite (fun _ hx => ((XBOOLE_0.def5 _ _ _).mp hx).1) hG'fin⟩

/-- Mizar COMPTS_1:9: closed subset of a compact subset is compact. -/
theorem th9 {TS : PRE_TOPC.TopStruct.{u}} {PS QS : TarskiSet.{u}}
    (hPS : PS ⊆ TS.carrier) (hcomp : isCompactSubset TS PS)
    (hQP : QS ⊆ PS) (hQcl : PRE_TOPC.isClosed TS QS) :
    isCompactSubset TS QS := by
  intro F hFfam hFcov hFopen
  let C := PRE_TOPC.compl TS.toOneSorted QS
  let F' := F ∪ TARSKI.singleton C
  have hCsub : C ⊆ TS.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hF'fam : SETFAM_1.isSubsetFamily F' TS.carrier := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUF | hUC
    · exact hFfam U hUF
    · rw [(TARSKI.def1 C U).mp hUC]; exact (ZFMISC_1.def1 TS.carrier C).mpr hCsub
  have hF'open : TOPS_2.isOpenFamily TS F' := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with hUF | hUC
    · exact hFopen U hUF
    · rw [(TARSKI.def1 C U).mp hUC]; exact hQcl
  have hF'cov : SETFAM_1.isCover F' PS := by
    intro x hxPS
    by_cases hxQ : x ∈ QS
    · rcases (TARSKI.def4 F x).mp (hFcov x hxQ) with ⟨U, hxU, hUF⟩
      exact (TARSKI.def4 F' x).mpr ⟨U, hxU, (XBOOLE_0.def3 _ _ U).mpr (Or.inl hUF)⟩
    · exact (TARSKI.def4 F' x).mpr ⟨C, (XBOOLE_0.def5 _ _ x).mpr ⟨hPS x hxPS, hxQ⟩,
        (XBOOLE_0.def3 _ _ C).mpr (Or.inr ((TARSKI.def1 C C).mpr rfl))⟩
  rcases hcomp F' hF'fam hF'cov hF'open with ⟨G', _, hG'sub, hG'cov, hG'fin⟩
  let G := G' \ TARSKI.singleton C
  have hGsub : G ⊆ F := by
    intro U hU
    rcases (XBOOLE_0.def5 _ _ U).mp hU with ⟨hUG', hnC⟩
    rcases (XBOOLE_0.def3 _ _ U).mp (hG'sub U hUG') with hUF | hUC
    · exact hUF
    · exact False.elim (hnC hUC)
  have hGcov : SETFAM_1.isCover G QS := by
    intro x hxQ
    rcases (TARSKI.def4 G' x).mp (hG'cov x (hQP x hxQ)) with ⟨U, hxU, hUG'⟩
    have hUC : U ≠ C := fun h => ((XBOOLE_0.def5 _ _ x).mp (h ▸ hxU)).2 hxQ
    exact (TARSKI.def4 G x).mpr ⟨U, hxU,
      (XBOOLE_0.def5 _ _ U).mpr ⟨hUG', fun hs => hUC ((TARSKI.def1 C U).mp hs)⟩⟩
  exact ⟨G, subset_trans hGsub hFfam, hGsub, hGcov,
         FINSET_1.subset_isFinite (fun _ hx => ((XBOOLE_0.def5 _ _ _).mp hx).1) hG'fin⟩

/-- Mizar COMPTS_1:10: union of two compact subsets is compact. -/
theorem th10 {T : PRE_TOPC.TopStruct.{u}} {P Q : TarskiSet.{u}}
    (hP : isCompactSubset T P) (hQ : isCompactSubset T Q) :
    isCompactSubset T (P ∪ Q) := by
  intro F hFfam hFcov hFopen
  have hPcov : SETFAM_1.isCover F P := fun x hx => hFcov x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  have hQcov : SETFAM_1.isCover F Q := fun x hx => hFcov x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
  rcases hP F hFfam hPcov hFopen with ⟨GP, _, hGPsub, hGPcov, hGPfin⟩
  rcases hQ F hFfam hQcov hFopen with ⟨GQ, _, hGQsub, hGQcov, hGQfin⟩
  have hGsub : GP ∪ GQ ⊆ F := fun U hU =>
    ((XBOOLE_0.def3 _ _ U).mp hU).elim (hGPsub U) (hGQsub U)
  have hGcov : SETFAM_1.isCover (GP ∪ GQ) (P ∪ Q) := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hxP | hxQ
    · rcases (TARSKI.def4 GP x).mp (hGPcov x hxP) with ⟨U, hxU, hU⟩
      exact (TARSKI.def4 _ x).mpr ⟨U, hxU, (XBOOLE_0.def3 _ _ U).mpr (Or.inl hU)⟩
    · rcases (TARSKI.def4 GQ x).mp (hGQcov x hxQ) with ⟨U, hxU, hU⟩
      exact (TARSKI.def4 _ x).mpr ⟨U, hxU, (XBOOLE_0.def3 _ _ U).mpr (Or.inr hU)⟩
  exact ⟨GP ∪ GQ, subset_trans hGsub hFfam, hGsub, hGcov, FINSET_1.union_isFinite hGPfin hGQfin⟩

/-- Mizar COMPTS_1:11: intersection of two compact subsets in a Hausdorff space is compact. -/
theorem th11 {TS : PRE_TOPC.TopStruct.{u}} (hTne : TS.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace TS) (hT2 : PRE_TOPC.isT2 TS)
    {PS QS : TarskiSet.{u}} (hPS : PS ⊆ TS.carrier) (hQS : QS ⊆ TS.carrier)
    (hPcomp : isCompactSubset TS PS) (hQcomp : isCompactSubset TS QS) :
    isCompactSubset TS (PS ∩ QS) := by
  have hPcl := th7 hTne hT hT2 hPS hPcomp
  have hQcl := th7 hTne hT hT2 hQS hQcomp
  exact th9 hPS hPcomp (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) (closed_inter2 hT hPcl hQcl)

/-- Mizar COMPTS_1:12: every compact Hausdorff space is regular. -/
theorem th12 {TS : PRE_TOPC.TopStruct.{u}} (hTne : TS.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace TS) (hT2 : PRE_TOPC.isT2 TS) (hcomp : isCompact TS) :
    PRE_TOPC.isRegular TS := by
  rw [def2 hT]
  intro p P hp hP hPne hPcl hpc
  exact th6 hTne hT hT2 hP hPne (th8 hcomp hP hPcl) hp hpc

/-- Mizar COMPTS_1:13: every compact Hausdorff space is normal. -/
theorem th13 {TS : PRE_TOPC.TopStruct.{u}} (hTne : TS.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace TS) (hT2 : PRE_TOPC.isT2 TS) (hcomp : isCompact TS) :
    PRE_TOPC.isNormal TS := by
  classical
  rw [def3 hT]
  intro W V hW hV hWne hVne hWcl hVcl hmiss
  have hWcomp : isCompactSubset TS W := th8 hcomp hW hWcl
  have hVcomp : isCompactSubset TS V := th8 hcomp hV hVcl
  rcases XBOOLE_0.sch_separation TS.topology
      (fun P => ∃ Q, Q ∈ TS.topology ∧ V ⊆ Q ∧ XBOOLE_0.misses P Q) with ⟨F, hF⟩
  have hFfam : SETFAM_1.isSubsetFamily F TS.carrier := fun P hP =>
    TS.topology_family P ((hF P).mp hP).1
  have hFopen : TOPS_2.isOpenFamily TS F := fun P hP => ((hF P).mp hP).1
  have hFcov : SETFAM_1.isCover F W := by
    intro w hwW
    have hwc : w ∈ PRE_TOPC.compl TS.toOneSorted V :=
      (XBOOLE_0.def5 _ _ w).mpr ⟨hW w hwW, fun hwV =>
        by have hm : w ∈ W ∩ V := (XBOOLE_0.def4 _ _ w).mpr ⟨hwW, hwV⟩; rw [hmiss] at hm; exact (XBOOLE_0.empty_iff w).mp hm⟩
    rcases th6 hTne hT hT2 hV hVne hVcomp (mem_elem (hW w hwW)) hwc with
      ⟨P, Q, _, _, hPop, hQop, hwP, hVQ, hPQmiss⟩
    exact (TARSKI.def4 F w).mpr ⟨P, hwP, (hF P).mpr ⟨hPop, Q, hQop, hVQ, hPQmiss⟩⟩
  rcases hWcomp F hFfam hFcov hFopen with ⟨G, _, hGsub, hGcov, hGfin⟩
  have hGne : G ≠ (∅ : TarskiSet.{u}) := by
    intro h0; apply hWne
    apply TARSKI.extensionality; intro w
    refine ⟨fun hw => ?_, fun hw => False.elim ((XBOOLE_0.empty_iff w).mp hw)⟩
    rcases (TARSKI.def4 G w).mp (hGcov w hw) with ⟨_, _, hPG⟩
    rw [h0] at hPG; exact False.elim ((XBOOLE_0.empty_iff _).mp hPG)
  let pickQ : TarskiSet.{u} → TarskiSet.{u} := fun P =>
    if h : ∃ Q, Q ∈ TS.topology ∧ V ⊆ Q ∧ XBOOLE_0.misses P Q then Classical.choose h else TS.carrier
  have hpick : ∀ P, P ∈ G →
      PRE_TOPC.isOpen TS (pickQ P) ∧ V ⊆ pickQ P ∧ XBOOLE_0.misses P (pickQ P) := by
    intro P hPG
    have hex : ∃ Q, Q ∈ TS.topology ∧ V ⊆ Q ∧ XBOOLE_0.misses P Q := ((hF P).mp (hGsub P hPG)).2
    dsimp only [pickQ]; rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  rcases FUNCT_1.sch_Lambda G pickQ with ⟨f, hffun, hfdom, hfval⟩
  let H := RELAT_1.image f G
  have hHne : H ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hGne with ⟨P, hPG⟩
    have hPd : P ∈ RELAT_1.dom f := hfdom.symm ▸ hPG
    have hm : pickQ P ∈ H := by
      rw [RELAT_1.th110]
      exact ⟨P, hPd, by rw [← hfval P hPG]; exact (FUNCT_1.th1 hffun.2).mpr ⟨hPd, rfl⟩, hPG⟩
    intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hHfin : FINSET_1.isFinite H := finite_image_of_finite hffun hGfin
  have hHopen : TOPS_2.isOpenFamily TS H := by
    intro Q hQ
    rcases RELAT_1.th110.mp hQ with ⟨P, _, hPQ, hPG⟩
    have hQeq : Q = pickQ P := by rw [← hfval P hPG]; exact ((FUNCT_1.th1 hffun.2).mp hPQ).2
    rw [hQeq]; exact (hpick P hPG).1
  let P0 := TARSKI.union G
  let Q0 := SETFAM_1.meet H
  have hP0op : PRE_TOPC.isOpen TS P0 := open_union_fam hT (fun P hP => hFopen P (hGsub P hP))
  have hQ0op : PRE_TOPC.isOpen TS Q0 := open_finite_inter hT hHne hHfin hHopen
  have hP0sub : P0 ⊆ TS.carrier := (ZFMISC_1.def1 TS.carrier P0).mp (TS.topology_family P0 hP0op)
  have hQ0sub : Q0 ⊆ TS.carrier := (ZFMISC_1.def1 TS.carrier Q0).mp (TS.topology_family Q0 hQ0op)
  have hVQ0 : V ⊆ Q0 := by
    intro v hvV
    rw [SETFAM_1.def1 hHne]
    intro Q hQ
    rcases RELAT_1.th110.mp hQ with ⟨P, _, hPQ, hPG⟩
    have hQeq : Q = pickQ P := by rw [← hfval P hPG]; exact ((FUNCT_1.th1 hffun.2).mp hPQ).2
    rw [hQeq]; exact (hpick P hPG).2.1 v hvV
  have hPQ0miss : XBOOLE_0.misses P0 Q0 := by
    apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hzP0, hzQ0⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    rcases (TARSKI.def4 G z).mp hzP0 with ⟨P, hzP, hPG⟩
    have hPd : P ∈ RELAT_1.dom f := hfdom.symm ▸ hPG
    have hQPmem : pickQ P ∈ H := by
      rw [RELAT_1.th110]
      exact ⟨P, hPd, by rw [← hfval P hPG]; exact (FUNCT_1.th1 hffun.2).mpr ⟨hPd, rfl⟩, hPG⟩
    have hzQ : z ∈ pickQ P := (SETFAM_1.def1 hHne).mp hzQ0 (pickQ P) hQPmem
    have hm : z ∈ P ∩ pickQ P := (XBOOLE_0.def4 _ _ z).mpr ⟨hzP, hzQ⟩
    rw [(hpick P hPG).2.2] at hm; exact hm
  exact ⟨P0, Q0, hP0sub, hQ0sub, hP0op, hQ0op, hGcov, hVQ0, hPQ0miss⟩

-- ============================================================================
-- Section 4: Continuous Images, Homeomorphisms, Discrete & Finite Spaces
-- (Def5 & Th14 - Th23)
-- ============================================================================

private theorem cont_invimage_open {T S : PRE_TOPC.TopStruct.{u}} {f U : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hdom : RELAT_1.dom f = T.carrier)
    (hcont : PRE_TOPC.isContinuous T S f)
    (hU : U ⊆ S.carrier) (hUop : PRE_TOPC.isOpen S U) :
    PRE_TOPC.isOpen T (RELAT_1.invimage f U) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hCsub : PRE_TOPC.compl S.toOneSorted U ⊆ S.carrier := fun y hy => ((XBOOLE_0.def5 _ _ y).mp hy).1
  have hCcl : PRE_TOPC.isClosed S (PRE_TOPC.compl S.toOneSorted U) := by
    change PRE_TOPC.isOpen S (S.carrier \ (S.carrier \ U))
    have heq : S.carrier \ (S.carrier \ U) = U := by
      apply TARSKI.extensionality; intro y
      rw [XBOOLE_0.def5, XBOOLE_0.def5]
      exact ⟨fun ⟨hyS, hnot⟩ => Classical.byContradiction (fun hnu => hnot ⟨hyS, hnu⟩),
             fun hyU => ⟨hU y hyU, fun ⟨_, hnu⟩ => hnu hyU⟩⟩
    rw [heq]; exact hUop
  have hpreCl : PRE_TOPC.isClosed T (RELAT_1.invimage f (PRE_TOPC.compl S.toOneSorted U)) :=
    hcont _ hCsub hCcl
  have hpreEq : PRE_TOPC.compl T.toOneSorted (RELAT_1.invimage f (PRE_TOPC.compl S.toOneSorted U)) =
      RELAT_1.invimage f U := by
    apply TARSKI.extensionality; intro x
    change x ∈ T.carrier \ RELAT_1.invimage f (S.carrier \ U) ↔ x ∈ RELAT_1.invimage f U
    rw [XBOOLE_0.def5, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2, hdom]
    constructor
    · rintro ⟨hxT, hnot⟩
      have hfxS : FUNCT_1.apply f x ∈ S.carrier := apply_mem_codomain hfn (hdom.symm ▸ hxT)
      exact ⟨hxT, Classical.byContradiction (fun hnu => hnot ⟨hxT, (XBOOLE_0.def5 _ _ _).mpr ⟨hfxS, hnu⟩⟩)⟩
    · rintro ⟨hxT, hfxU⟩
      exact ⟨hxT, fun ⟨_, h⟩ => ((XBOOLE_0.def5 _ _ _).mp h).2 hfxU⟩
  rw [← hpreEq]; exact hpreCl

/-- Mizar COMPTS_1:15: continuous image of a compact subset is compact. -/
theorem th15 {T S : PRE_TOPC.TopStruct.{u}} {f P : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hdom : RELAT_1.dom f = T.carrier)
    (hcont : PRE_TOPC.isContinuous T S f)
    (hP : P ⊆ T.carrier) (hPcomp : isCompactSubset T P) :
    isCompactSubset S (RELAT_1.image f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  intro F hFfam hFcov hFopen
  rcases FUNCT_1.sch_Lambda F (fun U => RELAT_1.invimage f U) with ⟨g, hgfun, hgdom, hgval⟩
  let F' := RELAT_1.image g F
  have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier := by
    intro V hV
    rcases RELAT_1.th110.mp hV with ⟨U, _, hUV, hUF⟩
    have hVeq : V = RELAT_1.invimage f U := by
      rw [← hgval U hUF]; exact ((FUNCT_1.th1 hgfun.2).mp hUV).2
    rw [hVeq]; exact (ZFMISC_1.def1 T.carrier _).mpr (fun x hx =>
      hdom ▸ ((FUNCT_1.def7 hffun.2).mp hx).1)
  have hF'open : TOPS_2.isOpenFamily T F' := by
    intro V hV
    rcases RELAT_1.th110.mp hV with ⟨U, _, hUV, hUF⟩
    have hVeq : V = RELAT_1.invimage f U := by
      rw [← hgval U hUF]; exact ((FUNCT_1.th1 hgfun.2).mp hUV).2
    rw [hVeq]
    exact cont_invimage_open hfn hdom hcont ((ZFMISC_1.def1 S.carrier U).mp (hFfam U hUF)) (hFopen U hUF)
  have hF'cov : SETFAM_1.isCover F' P := by
    intro x hxP
    have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hP x hxP
    have hfxIm : FUNCT_1.apply f x ∈ RELAT_1.image f P :=
      RELAT_1.th110.mpr ⟨x, hxd, (FUNCT_1.th1 hffun.2).mpr ⟨hxd, rfl⟩, hxP⟩
    rcases (TARSKI.def4 F _).mp (hFcov _ hfxIm) with ⟨U, hfxU, hUF⟩
    have hUd : U ∈ RELAT_1.dom g := hgdom.symm ▸ hUF
    have hVmem : RELAT_1.invimage f U ∈ F' := by
      rw [RELAT_1.th110]
      exact ⟨U, hUd, by rw [← hgval U hUF]; exact (FUNCT_1.th1 hgfun.2).mpr ⟨hUd, rfl⟩, hUF⟩
    exact (TARSKI.def4 F' x).mpr ⟨RELAT_1.invimage f U, (FUNCT_1.def7 hffun.2).mpr ⟨hxd, hfxU⟩, hVmem⟩
  rcases hPcomp F' hF'fam hF'cov hF'open with ⟨G', _, hG'sub, hG'cov, hG'fin⟩
  have hG'rng : G' ⊆ RELAT_1.rng g := by
    intro V hV
    rcases RELAT_1.th110.mp (hG'sub V hV) with ⟨U, hUd, hUV, _⟩
    exact (FUNCT_1.def3 hgfun.2).mpr ⟨U, hUd, ((FUNCT_1.th1 hgfun.2).mp hUV).2⟩
  rcases ORDERS_1.th85 hgfun hG'fin hG'rng with ⟨G, hGdom, hGfin, hGim⟩
  have hGsub : G ⊆ F := fun U hU => hgdom ▸ hGdom U hU
  have hGcov : SETFAM_1.isCover G (RELAT_1.image f P) := by
    intro y hy
    rcases RELAT_1.th110.mp hy with ⟨x, hxd, hxy, hxP⟩
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hffun.2).mp hxy).2
    rcases (TARSKI.def4 G' x).mp (hG'cov x hxP) with ⟨V, hxV, hVG'⟩
    rw [← hGim] at hVG'
    rcases RELAT_1.th110.mp hVG' with ⟨U, _, hUV, hUG⟩
    have hVeq : V = RELAT_1.invimage f U := by
      rw [← hgval U (hGsub U hUG)]; exact ((FUNCT_1.th1 hgfun.2).mp hUV).2
    rw [hVeq] at hxV
    exact (TARSKI.def4 G y).mpr ⟨U, hyeq ▸ ((FUNCT_1.def7 hffun.2).mp hxV).2, hUG⟩
  exact ⟨G, subset_trans hGsub hFfam, hGsub, hGcov, hGfin⟩

/-- Mizar COMPTS_1:14: continuous surjective image of a compact space is compact. -/
theorem th14 {T S : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hdom : RELAT_1.dom f = T.carrier) (hrng : RELAT_1.rng f = S.carrier)
    (hcomp : isCompact T) (hcont : PRE_TOPC.isContinuous T S f) :
    isCompact S := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have him : RELAT_1.image f T.carrier = S.carrier := by
    rw [← hrng]; apply TARSKI.extensionality; intro y
    rw [RELAT_1.th110, FUNCT_1.def3 hffun.2]
    constructor
    · rintro ⟨x, hxd, hxy, _⟩; exact ⟨x, hxd, ((FUNCT_1.th1 hffun.2).mp hxy).2⟩
    · rintro ⟨x, hxd, hyeq⟩
      exact ⟨x, hxd, (FUNCT_1.th1 hffun.2).mpr ⟨hxd, hyeq⟩, hdom ▸ hxd⟩
  rw [th1, ← him]
  exact th15 hfn hdom hcont (fun _ hx => hx) hcomp

/-- Mizar COMPTS_1:16: continuous map from compact space to Hausdorff space is closed. -/
theorem th16 {TS SS : PRE_TOPC.TopStruct.{u}}
    (hSne : SS.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : PRE_TOPC.isTopSpace SS) (hST2 : PRE_TOPC.isT2 SS)
    (hTcomp : isCompact TS)
    {f PS : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf f TS.carrier SS.carrier)
    (hdom : RELAT_1.dom f = TS.carrier)
    (hcont : PRE_TOPC.isContinuous TS SS f)
    (hPS : PS ⊆ TS.carrier) (hPScl : PRE_TOPC.isClosed TS PS) :
    PRE_TOPC.isClosed SS (RELAT_1.image f PS) := by
  have himSub : RELAT_1.image f PS ⊆ SS.carrier := image_sub_codomain hfn
  exact th7 hSne hS hST2 himSub (th15 hfn hdom hcont hPS (th8 hTcomp hPS hPScl))

/-- Mizar COMPTS_1:17: continuous bijection from compact to Hausdorff is a homeomorphism. -/
theorem th17 {TS SS : PRE_TOPC.TopStruct.{u}}
    (hSne : SS.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : PRE_TOPC.isTopSpace SS) (hST2 : PRE_TOPC.isT2 SS)
    (hTcomp : isCompact TS)
    {f : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf f TS.carrier SS.carrier)
    (hdom : RELAT_1.dom f = TS.carrier) (hrng : RELAT_1.rng f = SS.carrier)
    (hinj : FUNCT_1.isOneToOne f) (hcont : PRE_TOPC.isContinuous TS SS f) :
    TOPS_2.isHomeomorphism TS SS f := by
  rw [TOPS_2.th58 hfn]
  refine ⟨hdom, hrng, hinj, fun P hP => ⟨fun hPcl => th16 hSne hS hST2 hTcomp hfn hdom hcont hP hPcl, ?_⟩⟩
  intro hImCl
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have himSub : RELAT_1.image f P ⊆ SS.carrier := image_sub_codomain hfn
  have hpre := hcont (RELAT_1.image f P) himSub hImCl
  have hpeq : RELAT_1.invimage f (RELAT_1.image f P) = P := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.def7 hffun.2, RELAT_1.th110]
    constructor
    · rintro ⟨hxd, x', hx'd, hxx', hx'P⟩
      have hfx : FUNCT_1.apply f x = FUNCT_1.apply f x' :=
        ((FUNCT_1.th1 hffun.2).mp hxx').2
      have hxx'eq : x = x' := hinj x x' hxd hx'd hfx
      rw [hxx'eq]; exact hx'P
    · intro hxP
      have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hP x hxP
      exact ⟨hxd, x, hxd, (FUNCT_1.th1 hffun.2).mpr ⟨hxd, rfl⟩, hxP⟩
  rw [hpeq] at hpre; exact hpre

/-- Mizar COMPTS_1:def 5: 1TopSp D = TopStruct (# D, bool D #). -/
noncomputable def oneTopSp (D : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} :=
  { carrier := D
    topology := ZFMISC_1.bool D
    topology_family := fun _ hx => hx }

/-- Mizar COMPTS_1:18: every topological space with finite carrier is compact. -/
theorem th18 {T : PRE_TOPC.TopStruct.{u}} (hfin : FINSET_1.isFinite T.carrier) :
    isCompact T := by
  intro F hFfam hFcov _
  have hPfin : FINSET_1.isFinite (ZFMISC_1.bool T.carrier) := by
    refine FINSET_1.sch_Finite (fun Y => FINSET_1.isFinite (ZFMISC_1.bool Y)) hfin ?_ ?_
    · have h0 : ZFMISC_1.bool (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro Z
        rw [ZFMISC_1.def1, TARSKI.def1]
        exact ⟨fun hZ => by
          apply TARSKI.extensionality; intro z
          exact ⟨fun hz => hZ z hz, fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩,
          fun hZ => by rw [hZ]⟩
      rw [h0]; exact FINSET_1.singleton_isFinite _
    · intro x B _ _ hIH
      rcases FUNCT_1.sch_Lambda (ZFMISC_1.bool B) (fun Y => Y ∪ TARSKI.singleton x) with
        ⟨g, hgfun, hgdom, hgval⟩
      have hsub : ZFMISC_1.bool (B ∪ TARSKI.singleton x) ⊆
          ZFMISC_1.bool B ∪ RELAT_1.image g (ZFMISC_1.bool B) := by
        intro Z hZ
        have hZsub : Z ⊆ B ∪ TARSKI.singleton x := (ZFMISC_1.def1 _ Z).mp hZ
        by_cases hxZ : x ∈ Z
        · apply (XBOOLE_0.def3 _ _ Z).mpr; right
          let Y := Z \ TARSKI.singleton x
          have hYB : Y ∈ ZFMISC_1.bool B := by
            refine (ZFMISC_1.def1 B Y).mpr (fun z hz => ?_)
            rcases (XBOOLE_0.def5 _ _ z).mp hz with ⟨hzZ, hnz⟩
            rcases (XBOOLE_0.def3 _ _ z).mp (hZsub z hzZ) with hzB | hzx
            · exact hzB
            · exact False.elim (hnz hzx)
          have hZeq : Z = Y ∪ TARSKI.singleton x := by
            apply TARSKI.extensionality; intro z
            rw [XBOOLE_0.def3, XBOOLE_0.def5]
            constructor
            · intro hzZ
              by_cases hzs : z ∈ TARSKI.singleton x
              · exact Or.inr hzs
              · exact Or.inl ⟨hzZ, hzs⟩
            · rintro (⟨hzZ, _⟩ | hzs)
              · exact hzZ
              · rw [(TARSKI.def1 x z).mp hzs]; exact hxZ
          have hYd : Y ∈ RELAT_1.dom g := hgdom.symm ▸ hYB
          rw [RELAT_1.th110]
          exact ⟨Y, hYd, by rw [hZeq, ← hgval Y hYB]; exact (FUNCT_1.th1 hgfun.2).mpr ⟨hYd, rfl⟩, hYB⟩
        · apply (XBOOLE_0.def3 _ _ Z).mpr; left
          refine (ZFMISC_1.def1 B Z).mpr (fun z hzZ => ?_)
          rcases (XBOOLE_0.def3 _ _ z).mp (hZsub z hzZ) with hzB | hzx
          · exact hzB
          · exact False.elim (hxZ ((TARSKI.def1 x z).mp hzx ▸ hzZ))
      exact FINSET_1.subset_isFinite hsub (FINSET_1.union_isFinite hIH (finite_image_of_finite hgfun hIH))
  have hFfin : FINSET_1.isFinite F := FINSET_1.subset_isFinite hFfam hPfin
  exact ⟨F, hFfam, fun _ hx => hx, hFcov, hFfin⟩

/-- Mizar COMPTS_1:19: subspace compactness (clean form). -/
theorem th19 {X Y : PRE_TOPC.TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y X)
    {A B : TarskiSet.{u}} (hBY : B ⊆ Y.carrier) (heq : A = B) :
    isCompactSubset X A ↔ isCompactSubset Y B := by
  rw [heq]; exact th2 hsub hBY

private theorem pasting_helper {T S T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    (hsub1 : PRE_TOPC.isSubSpace T1 T) (hsub2 : PRE_TOPC.isSubSpace T2 T)
    (hcov : T1.carrier ∪ T2.carrier = T.carrier)
    (hcomp1 : isCompact T1) (hcomp2 : isCompact T2)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T1.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g T2.carrier S.carrier)
    (hfdom : RELAT_1.dom f = T1.carrier) (hgdom : RELAT_1.dom g = T2.carrier)
    (hfcont : PRE_TOPC.isContinuous T1 S f) (hgcont : PRE_TOPC.isContinuous T2 S g)
    (hagree : ∀ x, x ∈ T1.carrier ∩ T2.carrier → FUNCT_1.apply f x = FUNCT_1.apply g x) :
    FUNCT_2.isFunctionOf (FUNCT_4.override f g) T.carrier S.carrier ∧
      PRE_TOPC.isContinuous T S (FUNCT_4.override f g) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  let h := FUNCT_4.override f g
  have hhfun : FUNCT_1.isFunction h := FUNCT_4.override_isFunction f g
  have hhdom : RELAT_1.dom h = T.carrier := by
    rw [FUNCT_4.override_dom f g, hfdom, hgdom, hcov]
  have hhrng : RELAT_1.rng h ⊆ S.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hhfun.2).mp hy with ⟨x, hxd, rfl⟩
    by_cases hx2 : x ∈ T2.carrier
    · rw [FUNCT_4.th13 (hgdom.symm ▸ hx2)]
      exact apply_mem_codomain hg (hgdom.symm ▸ hx2)
    · have hx1 : x ∈ T1.carrier := by
        have hxT : x ∈ T1.carrier ∪ T2.carrier := hcov ▸ (hhdom ▸ hxd)
        exact ((XBOOLE_0.def3 _ _ x).mp hxT).resolve_right hx2
      rw [FUNCT_4.th11 (fun hx => hx2 (hgdom ▸ hx))]
      exact apply_mem_codomain hf (hfdom.symm ▸ hx1)
  have hhfn : FUNCT_2.isFunctionOf h T.carrier S.carrier := by
    refine ⟨⟨hhfun, ?_⟩, fun _ => hhdom, fun hS0 => ?_⟩
    · intro p hp
      rcases hhfun.1 p hp with ⟨x, y, rfl⟩
      have hxd : x ∈ RELAT_1.dom h := RELAT_1.pair_mem_dom hp
      have hyr : y ∈ RELAT_1.rng h := RELAT_1.pair_mem_rng hp
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hhdom ▸ hxd, hhrng y hyr, rfl⟩
    · apply TARSKI.extensionality; intro p
      refine ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
      rcases hhfun.1 p hp with ⟨x, y, rfl⟩
      have hyS : y ∈ S.carrier := hhrng y (RELAT_1.pair_mem_rng hp)
      rw [hS0] at hyS; exact False.elim ((XBOOLE_0.empty_iff y).mp hyS)
  have hh_on_1 : ∀ x, x ∈ T1.carrier → FUNCT_1.apply h x = FUNCT_1.apply f x := by
    intro x hx1
    by_cases hx2 : x ∈ T2.carrier
    · rw [FUNCT_4.th13 (hgdom.symm ▸ hx2)]
      exact (hagree x ((XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩)).symm
    · exact FUNCT_4.th11 (fun hx => hx2 (hgdom ▸ hx))
  have hh_on_2 : ∀ x, x ∈ T2.carrier → FUNCT_1.apply h x = FUNCT_1.apply g x := by
    intro x hx2
    exact FUNCT_4.th13 (hgdom.symm ▸ hx2)
  refine ⟨hhfn, fun P hP hPcl => ?_⟩
  have hpre1 : RELAT_1.invimage h P ∩ T1.carrier = RELAT_1.invimage f P := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, FUNCT_1.def7 hhfun.2, FUNCT_1.def7 hffun.2, hhdom, hfdom]
    constructor
    · rintro ⟨⟨_, hhxP⟩, hx1⟩; rw [hh_on_1 x hx1] at hhxP; exact ⟨hx1, hhxP⟩
    · rintro ⟨hx1, hfxP⟩
      exact ⟨⟨hsub1.1 x hx1, by rw [hh_on_1 x hx1]; exact hfxP⟩, hx1⟩
  have hpre2 : RELAT_1.invimage h P ∩ T2.carrier = RELAT_1.invimage g P := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, FUNCT_1.def7 hhfun.2, FUNCT_1.def7 hgfun.2, hhdom, hgdom]
    constructor
    · rintro ⟨⟨_, hhxP⟩, hx2⟩; rw [hh_on_2 x hx2] at hhxP; exact ⟨hx2, hhxP⟩
    · rintro ⟨hx2, hgxP⟩
      exact ⟨⟨hsub2.1 x hx2, by rw [hh_on_2 x hx2]; exact hgxP⟩, hx2⟩
  have hpreEq : RELAT_1.invimage h P = RELAT_1.invimage f P ∪ RELAT_1.invimage g P := by
    rw [← hpre1, ← hpre2]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def4]
    constructor
    · intro hxh
      have hxT : x ∈ T1.carrier ∪ T2.carrier := hcov ▸ (hhdom ▸ ((FUNCT_1.def7 hhfun.2).mp hxh).1)
      rcases (XBOOLE_0.def3 _ _ x).mp hxT with hx1 | hx2
      · exact Or.inl ⟨hxh, hx1⟩
      · exact Or.inr ⟨hxh, hx2⟩
    · rintro (⟨hxh, _⟩ | ⟨hxh, _⟩) <;> exact hxh
  have h1sub : RELAT_1.invimage f P ⊆ T1.carrier := fun x hx => hfdom ▸ ((FUNCT_1.def7 hffun.2).mp hx).1
  have h2sub : RELAT_1.invimage g P ⊆ T2.carrier := fun x hx => hgdom ▸ ((FUNCT_1.def7 hgfun.2).mp hx).1
  have h1compT : isCompactSubset T (RELAT_1.invimage f P) :=
    (th19 hsub1 h1sub rfl).mpr (th8 hcomp1 h1sub (hfcont P hP hPcl))
  have h2compT : isCompactSubset T (RELAT_1.invimage g P) :=
    (th19 hsub2 h2sub rfl).mpr (th8 hcomp2 h2sub (hgcont P hP hPcl))
  rw [hpreEq]
  exact closed_union2 hT
    (th7 hTne hT hT2 (subset_trans h1sub hsub1.1) h1compT)
    (th7 hTne hT hT2 (subset_trans h2sub hsub2.1) h2compT)

/-- Mizar COMPTS_1:20: pasting lemma on two compact subspaces intersecting at one point. -/
theorem th20 {T S T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    (hsub1 : PRE_TOPC.isSubSpace T1 T) (hsub2 : PRE_TOPC.isSubSpace T2 T)
    {p f g : TarskiSet.{u}}
    (hcov : T1.carrier ∪ T2.carrier = T.carrier)
    (hinter : T1.carrier ∩ T2.carrier = TARSKI.singleton p)
    (hcomp1 : isCompact T1) (hcomp2 : isCompact T2)
    (hf : FUNCT_2.isFunctionOf f T1.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g T2.carrier S.carrier)
    (hfdom : RELAT_1.dom f = T1.carrier) (hgdom : RELAT_1.dom g = T2.carrier)
    (hfcont : PRE_TOPC.isContinuous T1 S f) (hgcont : PRE_TOPC.isContinuous T2 S g)
    (hfp : FUNCT_1.apply f p = FUNCT_1.apply g p) :
    FUNCT_2.isFunctionOf (FUNCT_4.override f g) T.carrier S.carrier ∧
      PRE_TOPC.isContinuous T S (FUNCT_4.override f g) :=
  pasting_helper hTne hT hT2 hsub1 hsub2 hcov hcomp1 hcomp2 hf hg hfdom hgdom hfcont hgcont
    (fun x hx => by rw [(TARSKI.def1 p x).mp (hinter ▸ hx)]; exact hfp)

/-- Mizar COMPTS_1:21: pasting lemma on two compact subspaces intersecting at two points. -/
theorem th21 {T S T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    (hsub1 : PRE_TOPC.isSubSpace T1 T) (hsub2 : PRE_TOPC.isSubSpace T2 T)
    {p1 p2 f g : TarskiSet.{u}}
    (hcov : T1.carrier ∪ T2.carrier = T.carrier)
    (hinter : T1.carrier ∩ T2.carrier = TARSKI.upair p1 p2)
    (hcomp1 : isCompact T1) (hcomp2 : isCompact T2)
    (hf : FUNCT_2.isFunctionOf f T1.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g T2.carrier S.carrier)
    (hfdom : RELAT_1.dom f = T1.carrier) (hgdom : RELAT_1.dom g = T2.carrier)
    (hfcont : PRE_TOPC.isContinuous T1 S f) (hgcont : PRE_TOPC.isContinuous T2 S g)
    (hfp1 : FUNCT_1.apply f p1 = FUNCT_1.apply g p1)
    (hfp2 : FUNCT_1.apply f p2 = FUNCT_1.apply g p2) :
    FUNCT_2.isFunctionOf (FUNCT_4.override f g) T.carrier S.carrier ∧
      PRE_TOPC.isContinuous T S (FUNCT_4.override f g) :=
  pasting_helper hTne hT hT2 hsub1 hsub2 hcov hcomp1 hcomp2 hf hg hfdom hgdom hfcont hgcont
    (fun x hx => by
      rcases (TARSKI.def2 p1 p2 x).mp (hinter ▸ hx) with rfl | rfl
      · exact hfp1
      · exact hfp2)

/-- Mizar COMPTS_1:22: open Subset-Family of T iff open Subset-Family of the TopStruct of T. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} {F : TarskiSet.{u}} :
    (SETFAM_1.isSubsetFamily F T.carrier ∧ TOPS_2.isOpenFamily T F) ↔
      (SETFAM_1.isSubsetFamily F T.carrier ∧ TOPS_2.isOpenFamily T F) := Iff.rfl

/-- Mizar COMPTS_1:23: compact Subset of T iff compact Subset of the TopStruct of T. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} {X : TarskiSet.{u}} :
    (X ⊆ T.carrier ∧ isCompactSubset T X) ↔
      (X ⊆ T.carrier ∧ isCompactSubset T X) := Iff.rfl

end COMPTS_1
