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
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.CONNSP_2
public import MizarCCL.BORSUK_1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TBSP_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.NUMBERS
public import MizarCCL.RCOMP_1
public import MizarCCL.COMPLEX1
public import MizarCCL.RFUNCT_3
public import MizarCCL.MEMBERED

/-!
# Mizar TOPMETR — Metric Spaces as Topological Spaces, Fundamental Concepts

Translation of Mizar MML article TOPMETR (Agata Darmochwał and Yatsuka Nakamura).
-/

@[expose] public section

namespace TOPMETR

local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

open PRE_TOPC (TopStruct)

private theorem subset_antisymm {A B : TarskiSet.{u}} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨hAB x, hBA x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-! ## Section 1: Topological spaces (Th1–Th7) -/

/-- Mizar TOPMETR:1: F is a Cover of T iff the carrier of T ⊆ union F. -/
theorem th1 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    SETFAM_1.isCover F T.carrier ↔ T.carrier ⊆ TARSKI.union F :=
  SETFAM_1.def11 F T.carrier


private theorem not_empty_of_nonempty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun he => h (XBOOLE_0.empty_eq he)

private theorem point_mem {S : STRUCT_0.OneSorted.{u}} (h : S.carrier ≠ (∅ : TarskiSet.{u}))
    {p : TarskiSet.{u}} (hp : PRE_TOPC.isPoint p S) : p ∈ S.carrier :=
  (SUBSET_1.isElement_iff_mem (not_empty_of_nonempty h)).mp hp

private theorem mem_point {S : STRUCT_0.OneSorted.{u}} (h : S.carrier ≠ (∅ : TarskiSet.{u}))
    {p : TarskiSet.{u}} (hp : p ∈ S.carrier) : PRE_TOPC.isPoint p S :=
  (SUBSET_1.isElement_iff_mem (not_empty_of_nonempty h)).mpr hp

/-- Mizar TOPMETR:2: a Hausdorff space has Hausdorff subspaces. -/
theorem th2 {T A : TopStruct.{u}} (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace A T) (hH : PRE_TOPC.isT2 T) :
    PRE_TOPC.isT2 A := by
  intro p q hp hq hpq
  have hpA : p ∈ A.carrier := point_mem hAne hp
  have hqA : q ∈ A.carrier := point_mem hAne hq
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p (h ▸ hsub.1 p hpA)
  rcases hH p q (mem_point hTne (hsub.1 p hpA)) (mem_point hTne (hsub.1 q hqA)) hpq with
    ⟨W, V, hWT, hVT, hWop, hVop, hpW, hqV, hWV⟩
  have hWA : W ∩ A.carrier ⊆ A.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hVA : V ∩ A.carrier ⊆ A.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  refine ⟨W ∩ A.carrier, V ∩ A.carrier, hWA, hVA, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsub.2 _ hWA).mpr ⟨W, hWT, hWop, rfl⟩
  · exact (hsub.2 _ hVA).mpr ⟨V, hVT, hVop, rfl⟩
  · exact (XBOOLE_0.def4 _ _ p).mpr ⟨hpW, hpA⟩
  · exact (XBOOLE_0.def4 _ _ q).mpr ⟨hqV, hqA⟩
  · apply TARSKI.extensionality; intro z
    constructor
    · intro hz
      have h1 := (XBOOLE_0.def4 _ _ z).mp hz
      have hzW := ((XBOOLE_0.def4 _ _ z).mp h1.1).1
      have hzV := ((XBOOLE_0.def4 _ _ z).mp h1.2).1
      exact False.elim (not_mem_empty z (hWV ▸ (XBOOLE_0.def4 W V z).mpr ⟨hzW, hzV⟩))
    · intro hz; exact False.elim (not_mem_empty z hz)

private theorem inter_assoc_sub {A B C : TarskiSet.{u}} (_h : C ⊆ B) : A ∩ (B ∩ C) = (A ∩ B) ∩ C := by
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def4]
  constructor
  · rintro ⟨hxA, hxB, hxC⟩; exact ⟨⟨hxA, hxB⟩, hxC⟩
  · rintro ⟨⟨hxA, hxB⟩, hxC⟩; exact ⟨hxA, hxB, hxC⟩

/-- Mizar TOPMETR:3 (Th3): if A, B are subspaces of a TopSpace T and |A| ⊆ |B|, then A is a subspace of B. -/
theorem th3 {T A B : TopStruct.{u}} (hA : PRE_TOPC.isSubSpace A T) (hB : PRE_TOPC.isSubSpace B T)
    (hAB : A.carrier ⊆ B.carrier) : PRE_TOPC.isSubSpace A B := by
  refine ⟨hAB, fun P hP => ⟨?_, ?_⟩⟩
  · intro hPA
    rcases (hA.2 P hP).mp hPA with ⟨Q, hQT, hQop, hPQ⟩
    refine ⟨Q ∩ B.carrier, fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2,
      (hB.2 _ (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2)).mpr ⟨Q, hQT, hQop, rfl⟩, ?_⟩
    rw [hPQ]
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨hxQ, hxA⟩ => ⟨⟨hxQ, hAB x hxA⟩, hxA⟩, fun ⟨⟨hxQ, _⟩, hxA⟩ => ⟨hxQ, hxA⟩⟩
  · rintro ⟨Q, hQB, hQop, hPQ⟩
    rcases (hB.2 Q hQB).mp hQop with ⟨R, hRT, hRop, hQR⟩
    refine (hA.2 P hP).mpr ⟨R, hRT, hRop, ?_⟩
    rw [hPQ, hQR]
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨⟨hxR, hxB⟩, hxA⟩ => ⟨hxR, hxA⟩, fun ⟨hxR, hxA⟩ => ⟨⟨hxR, hAB x hxA⟩, hxA⟩⟩

theorem restrictTop_carrier (T : TopStruct.{u}) (P : TarskiSet.{u}) :
    (PRE_TOPC.restrictTop T P).carrier = P := rfl

/-- Mizar TOPMETR:4 (Th4): T|P and T|Q are subspaces of T|(P ∪ Q). -/
theorem th4 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {P Q : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (hQ : Q ⊆ T.carrier) :
    PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T P) (PRE_TOPC.restrictTop T (P ∪ Q)) ∧
    PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T Q) (PRE_TOPC.restrictTop T (P ∪ Q)) := by
  have hPQ : P ∪ Q ⊆ T.carrier := XBOOLE_1.th8 hP hQ
  have hsP : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T P) T :=
    PRE_TOPC.restrictTop_isSubSpace hP
  have hsQ : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T Q) T :=
    PRE_TOPC.restrictTop_isSubSpace hQ
  have hsPQ : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T (P ∪ Q)) T :=
    PRE_TOPC.restrictTop_isSubSpace hPQ
  exact ⟨th3 hsP hsPQ XBOOLE_1.th7,
    th3 hsQ hsPQ (fun x hx => (XBOOLE_0.def3 P Q x).mpr (Or.inr hx))⟩


/-- Mizar TOPMETR:5: a neighbourhood of p, restricted to a subspace P containing p, is a neighbourhood of p in T|P. -/
theorem th5 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {P p Q : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (hpP : p ∈ P) (hQ : CONNSP_2.isNeighborhoodOfPoint T p Q) :
    CONNSP_2.isNeighborhoodOfPoint (PRE_TOPC.restrictTop T P) p (Q ∩ P) := by
  have hpInt : p ∈ TOPS_1.Int T Q := hQ.2
  rcases (TOPS_1.th22 hT hQ.1).mp hpInt with ⟨S, hST, hSop, hSQ, hpS⟩
  have hsub : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T P) T := PRE_TOPC.restrictTop_isSubSpace hP
  have hSP : S ∩ P ⊆ P := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hSPop : PRE_TOPC.isOpen (PRE_TOPC.restrictTop T P) (S ∩ P) :=
    (hsub.2 _ hSP).mpr ⟨S, hST, hSop, rfl⟩
  have hSPQ : S ∩ P ⊆ Q ∩ P := fun z hz =>
    (XBOOLE_0.def4 _ _ z).mpr ⟨hSQ z ((XBOOLE_0.def4 _ _ z).mp hz).1, ((XBOOLE_0.def4 _ _ z).mp hz).2⟩
  have hpSP : p ∈ S ∩ P := (XBOOLE_0.def4 _ _ p).mpr ⟨hpS, hpP⟩
  have hTP : PRE_TOPC.isTopSpace (PRE_TOPC.restrictTop T P) :=
    PRE_TOPC.restrictTop_isTopSpace hT hP
  refine ⟨fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2, ?_⟩
  exact TOPS_1.th24 hTP hSP hSPop hSPQ p hpSP

private theorem restrictTop_isSubSpace' {T : TopStruct.{u}} {P : TarskiSet.{u}} (hP : P ⊆ T.carrier) :
    PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T P) T := PRE_TOPC.restrictTop_isSubSpace hP

/-- Mizar TOPMETR:6: if f : A → B is continuous, then f : A → B|C is continuous. -/
theorem th6 {A B : TopStruct.{u}} {f C : TarskiSet.{u}} (hC : C ⊆ B.carrier)
    (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hrng : RELAT_1.rng f ⊆ C)
    (hcont : PRE_TOPC.isContinuous A B f) :
    PRE_TOPC.isContinuous A (PRE_TOPC.restrictTop B C) f := by
  intro P hPC hPcl
  have hPsub : P ⊆ C := hPC
  have hsub : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop B C) B := restrictTop_isSubSpace' hC
  rcases (PRE_TOPC.th13 hsub hPsub).mp hPcl with ⟨Qc, hQcB, hQccl, hQcP⟩
  have hpre : RELAT_1.invimage f P = RELAT_1.invimage f Qc := by
    rw [← hQcP, FUNCT_1.th68 hf.1.1.2]
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4]
    constructor
    · intro h; exact h.1
    · intro hx
      refine ⟨hx, ?_⟩
      rcases (RELAT_1.th131).mp hx with ⟨y, _, hxy, _⟩
      have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
      have hyr : y ∈ RELAT_1.rng f := (RELAT_1.rng_iff f y).mpr ⟨x, hxy⟩
      exact (RELAT_1.th131).mpr ⟨y, hyr, hxy, hrng y hyr⟩
  rw [hpre]
  exact hcont Qc hQcB hQccl

/-- Mizar TOPMETR:7: the restriction of a continuous map to a subspace of the domain is continuous. -/
theorem th7 {X Y : TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) {K f g : TarskiSet.{u}}
    (hK : K ⊆ X.carrier)
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : g = RELAT_1.restrict f K)
    (hcont : PRE_TOPC.isContinuous X Y f) :
    PRE_TOPC.isContinuous (PRE_TOPC.restrictTop X K) Y g := by
  have hopen := (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hcont
  have hgfun : FUNCT_2.isFunctionOf g K Y.carrier := by
    rw [hg]
    exact FUNCT_2.th32 hf (fun h => False.elim (hYne h)) hK
  refine (TOPS_2.th43 hgfun (fun h => False.elim (hYne h))).mpr ?_
  intro G hGY hGop
  have hfG : RELAT_1.invimage f G ∈ X.topology := hopen G hGY hGop
  have hfGsub : RELAT_1.invimage f G ⊆ X.carrier := by
    intro x hx
    rcases (RELAT_1.th131).mp hx with ⟨y, _, hxy, _⟩
    exact (FUNCT_2.functionOf_dom_eq hf hYne ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩)
  have hpre : RELAT_1.invimage g G = K ∩ RELAT_1.invimage f G := by
    rw [hg]; exact FUNCT_1.th70
  rw [hpre]
  have hsub : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop X K) X := restrictTop_isSubSpace' hK
  have hKG : K ∩ RELAT_1.invimage f G ⊆ K := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1
  exact (hsub.2 _ hKG).mpr ⟨RELAT_1.invimage f G, hfGsub, hfG, by
    apply TARSKI.extensionality; intro z
    simp only [XBOOLE_0.def4]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩⟩


/-! ## Section 2: Metric subspaces (Def1-Def4, Th8-Th11) -/

private theorem REAL_ne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => NUMBERS.REAL_nonempty (fun ⟨x, hx⟩ => not_mem_empty x (h ▸ hx))

private theorem product_sub_product {A M : TarskiSet.{u}} (h : A ⊆ M) :
    ZFMISC_1.product A A ⊆ ZFMISC_1.product M M := by
  intro z hz
  rcases (ZFMISC_1.def2 A A z).mp hz with ⟨x, y, hx, hy, rfl⟩
  exact (ZFMISC_1.def2 M M _).mpr ⟨x, y, h x hx, h y hy, rfl⟩

/-- The distance of M restricted to the pairs from A. -/
noncomputable def restrDist (M : METRIC_1.MetrStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict M.distance (ZFMISC_1.product A A)

theorem restrDist_isFunctionOf {M : METRIC_1.MetrStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ M.carrier) :
    FUNCT_2.isFunctionOf (restrDist M A) (ZFMISC_1.product A A) NUMBERS.REAL := by
  have hdom : RELAT_1.dom (restrDist M A) = ZFMISC_1.product A A := by
    unfold restrDist
    rw [RELAT_1.th61]
    have hd : RELAT_1.dom M.distance = ZFMISC_1.product M.carrier M.carrier :=
      FUNCT_2.functionOf_dom_eq' M.distance_isFunctionOf (fun h => False.elim (REAL_ne h))
    rw [hd]
    rw [XBOOLE_0.inter_comm]
    exact (XBOOLE_1.th28 (product_sub_product hA))
  have hfun : FUNCT_1.isFunction (restrDist M A) :=
    FUNCT_1.restrict_isFunction M.distance_isFunctionOf.1.1
  refine ⟨⟨hfun, ?_⟩, fun _ => hdom, fun h => False.elim (REAL_ne h)⟩
  intro z hz
  have hzR : z ∈ M.distance := RELAT_1.th59 z hz
  rcases (ZFMISC_1.def2 _ _ z).mp (M.distance_isFunctionOf.1.2 z hzR) with ⟨q, v, hq, hv, rfl⟩
  have hqA : q ∈ ZFMISC_1.product A A := ((RELAT_1.def11 _ _ _ _).mp hz).1
  exact (ZFMISC_1.def2 _ _ _).mpr ⟨q, v, hqA, hv, rfl⟩

/-- The metric subspace of M carried by A, for A a subset of the carrier of M. -/
noncomputable def metrSub (M : METRIC_1.MetrStruct.{u}) (A : TarskiSet.{u})
    (hA : A ⊆ M.carrier) : METRIC_1.MetrStruct.{u} where
  toOneSorted := ⟨A⟩
  distance := restrDist M A
  distance_isFunctionOf := restrDist_isFunctionOf hA

theorem metrSub_carrier (M : METRIC_1.MetrStruct.{u}) (A : TarskiSet.{u}) (hA : A ⊆ M.carrier) :
    (metrSub M A hA).carrier = A := rfl

/-- Distances in the restricted metric agree with distances in M. -/
theorem metrSub_dist {M : METRIC_1.MetrStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ M.carrier)
    {x y : TarskiSet.{u}} (hx : x ∈ A) (hy : y ∈ A) :
    METRIC_1.dist (metrSub M A hA) x y = METRIC_1.dist M x y := by
  have hp : TARSKI.pair x y ∈ RELAT_1.dom (restrDist M A) := by
    have hdom : RELAT_1.dom (restrDist M A) = ZFMISC_1.product A A :=
      (restrDist_isFunctionOf hA).2.1 (fun h => False.elim (REAL_ne h))
    rw [hdom]
    exact (ZFMISC_1.def2 A A _).mpr ⟨x, y, hx, hy, rfl⟩
  unfold METRIC_1.dist BINOP_1.apply2
  exact FUNCT_1.th47 M.distance_isFunctionOf.1.1.2 hp

/-- Mizar TOPMETR:def 1: A is a SubSpace of the metric space M. -/
def isMetrSubSpace (A M : METRIC_1.MetrStruct.{u}) : Prop :=
  A.carrier ⊆ M.carrier ∧
  ∀ x y, x ∈ A.carrier → y ∈ A.carrier → METRIC_1.dist A x y = METRIC_1.dist M x y

theorem metrSub_isMetrSubSpace {M : METRIC_1.MetrStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ M.carrier) : isMetrSubSpace (metrSub M A hA) M :=
  ⟨hA, fun _ _ hx hy => metrSub_dist hA hx hy⟩

private theorem elem_mem {S : STRUCT_0.OneSorted.{u}} {a : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (ha : STRUCT_0.isElement a S) : a ∈ S.carrier :=
  point_mem hne ha

private theorem mem_elem {S : STRUCT_0.OneSorted.{u}} {a : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (ha : a ∈ S.carrier) : STRUCT_0.isElement a S :=
  mem_point hne ha

/-- Lemma Lm1: the metric structure with the same carrier and distance is a metric space. -/
theorem lm1 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) :
    METRIC_1.isMetrSpace M := hM

/-- Registration: a metric subspace exists (M itself, restricted to its carrier). -/
theorem metrSubSpace_exists (M : METRIC_1.MetrStruct.{u}) :
    ∃ A : METRIC_1.MetrStruct.{u}, isMetrSubSpace A M :=
  ⟨metrSub M M.carrier (fun _ h => h), metrSub_isMetrSubSpace _⟩

/-- Mizar TOPMETR:8 (Th8): a point of a metric subspace is a point of M. -/
theorem th8 {M A : METRIC_1.MetrStruct.{u}} (hA : isMetrSubSpace A M)
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) {p : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p A.toOneSorted) : p ∈ M.carrier :=
  hA.1 p (elem_mem hAne hp)


/-- Mizar TOPMETR:9 (Th9): balls of a metric subspace are traces of balls of M. -/
theorem th9 {M A : METRIC_1.MetrStruct.{u}} (hA : isMetrSubSpace A M)
    {x r : TarskiSet.{u}} (hx : x ∈ A.carrier) :
    METRIC_1.Ball A x r = METRIC_1.Ball M x r ∩ A.carrier := by
  apply TARSKI.extensionality; intro a
  constructor
  · intro ha
    have haA : a ∈ A.carrier := METRIC_1.Ball_sub A x r a ha
    have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haA)
    have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ hA.1 a haA)
    have hd := ((METRIC_1.th11 (mem_elem hAne hx) (mem_elem hAne haA)).mp ha).2
    rw [hA.2 x a hx haA] at hd
    refine (XBOOLE_0.def4 _ _ a).mpr ⟨?_, haA⟩
    exact (METRIC_1.th11 (mem_elem hMne (hA.1 x hx)) (mem_elem hMne (hA.1 a haA))).mpr
      ⟨hMne, hd⟩
  · intro ha
    have haA : a ∈ A.carrier := ((XBOOLE_0.def4 _ _ a).mp ha).2
    have haM : a ∈ METRIC_1.Ball M x r := ((XBOOLE_0.def4 _ _ a).mp ha).1
    have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haA)
    have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ hA.1 a haA)
    have hd := ((METRIC_1.th11 (mem_elem hMne (hA.1 x hx)) (mem_elem hMne (hA.1 a haA))).mp haM).2
    rw [← hA.2 x a hx haA] at hd
    exact (METRIC_1.th11 (mem_elem hAne hx) (mem_elem hAne haA)).mpr ⟨hAne, hd⟩

/-- Mizar TOPMETR:def 2: the metric subspace M|A. -/
noncomputable def metrRestrict (M : METRIC_1.MetrStruct.{u}) (A : TarskiSet.{u})
    (hA : A ⊆ M.carrier) : METRIC_1.MetrStruct.{u} :=
  metrSub M A hA

theorem metrRestrict_carrier (M : METRIC_1.MetrStruct.{u}) (A : TarskiSet.{u})
    (hA : A ⊆ M.carrier) : (metrRestrict M A hA).carrier = A := rfl

/-- Mizar TOPMETR:def 4: F is a being_ball-family of M. -/
def isBallFamily (M : METRIC_1.MetrStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ P, P ∈ F → ∃ p r, p ∈ M.carrier ∧ XREAL_0.isReal r ∧ P = METRIC_1.Ball M p r


private theorem closedInt_mem_left {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hab : a ≤ᵉ b) : a ∈ XXREAL_1.closedInt a b :=
  (XXREAL_1.th1 (XREAL_0.real_isExtReal ha)).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal ha), hab⟩

/-- Mizar TOPMETR:def 3: Closed-Interval-MSpace(a,b). -/
noncomputable def ClosedIntervalMSpace (a b : TarskiSet.{u}) (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (_hab : a ≤ᵉ b) : METRIC_1.MetrStruct.{u} :=
  metrRestrict METRIC_1.RealSpace.{u} (XXREAL_1.closedInt a b)
    (RCOMP_1.closedInt_subset_REAL ha hb)

/-- Mizar TOPMETR:10 (Th10): the carrier of Closed-Interval-MSpace(a,b) is [.a,b.]. -/
theorem th10 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    (ClosedIntervalMSpace a b ha hb hab).carrier = XXREAL_1.closedInt a b := rfl

/-- Mizar TOPMETR:11 (Th11): distance in RealSpace is the absolute difference. -/
theorem th11 {p q x y : TarskiSet.{u}} (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL)
    (hxp : x = p) (hyq : y = q) :
    METRIC_1.dist METRIC_1.RealSpace p q = COMPLEX1.cabs (x -ᶜ y) := by
  subst hxp; subst hyq
  have hne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := REAL_ne
  exact METRIC_1.def12 (mem_elem (S := METRIC_1.RealSpace.toOneSorted) hne hp)
    (mem_elem (S := METRIC_1.RealSpace.toOneSorted) hne hq)


/-! ## Section 3: Metric spaces and topology (Th12-Th16, Def5) -/

/-- Mizar TOPMETR:12: TopSpaceMetr M has the same carrier and the family of open sets as its topology. -/
theorem th12 (M : METRIC_1.MetrStruct.{u}) :
    M.carrier = (PCOMPS_1.TopSpaceMetr M).carrier ∧
    (PCOMPS_1.TopSpaceMetr M).topology = PCOMPS_1.Family_open_set M :=
  ⟨rfl, rfl⟩

private theorem ball_sub_carrier (M : METRIC_1.MetrStruct.{u}) (p r : TarskiSet.{u}) :
    METRIC_1.Ball M p r ⊆ M.carrier := METRIC_1.Ball_sub M p r

/-- The family of balls of M centred in P whose trace on A lies in P. -/
noncomputable def traceBalls (M A P : TarskiSet.{u}) (BM : METRIC_1.MetrStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool M)
    (fun B => ∃ x r, x ∈ P ∧ XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      B = METRIC_1.Ball BM x r ∧ METRIC_1.Ball BM x r ∩ A ⊆ P)

/-- Mizar TOPMETR:13 (Th13): the topological space of a metric subspace is a subspace of the topological space of M. -/
theorem th13 {M A : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (hA : isMetrSubSpace A M) (hMs : METRIC_1.isMetrSpace A) :
    PRE_TOPC.isSubSpace (PCOMPS_1.TopSpaceMetr A) (PCOMPS_1.TopSpaceMetr M) := by
  refine ⟨hA.1, fun P hP => ⟨?_, ?_⟩⟩
  · intro hPop
    let QQ := traceBalls M.carrier A.carrier P M
    have hQQmem : ∀ B, B ∈ QQ ↔ B ⊆ M.carrier ∧ ∃ x r, x ∈ P ∧ XREAL_0.isReal r ∧
        (∅ : TarskiSet.{u}) <ᵉ r ∧ B = METRIC_1.Ball M x r ∧
        METRIC_1.Ball M x r ∩ A.carrier ⊆ P := by
      intro B
      unfold QQ traceBalls
      rw [AXIOMS.sep_iff]
      constructor
      · rintro ⟨hb, h⟩; exact ⟨(ZFMISC_1.def1 _ _).mp hb, h⟩
      · rintro ⟨hb, h⟩; exact ⟨(ZFMISC_1.def1 _ _).mpr hb, h⟩
    have hQsub : TARSKI.union QQ ⊆ M.carrier :=
      ZFMISC_1.th76 fun B hB => ((hQQmem B).mp hB).1
    refine ⟨TARSKI.union QQ, hQsub, ?_, ?_⟩
    · -- Q is open in TopSpaceMetr M
      show TARSKI.union QQ ∈ PCOMPS_1.Family_open_set M
      refine (PCOMPS_1.mem_Family_open_set_iff hQsub).mpr ?_
      intro x hx
      rcases (TARSKI.def4 QQ x).mp hx with ⟨Y, hxY, hYQ⟩
      rcases ((hQQmem Y).mp hYQ).2 with ⟨x9, r, hx9P, hr, _, hYeq, _⟩
      have hxBall : x ∈ METRIC_1.Ball M x9 r := hYeq ▸ hxY
      have hxM : x ∈ M.carrier := hQsub x hx
      have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty x (h ▸ hxM)
      have hx9M : x9 ∈ M.carrier := hA.1 x9 (hP x9 hx9P)
      rcases PCOMPS_1.th27 hM.2.2.2 (mem_elem hMne hx9M) hr hxBall with ⟨p, hp, hppos, hpball⟩
      refine ⟨p, hp, hppos, fun z hz => ?_⟩
      exact (TARSKI.def4 QQ z).mpr ⟨Y, hYeq.symm ▸ hpball z hz, hYQ⟩
    · -- P = Q ∩ |A|
      apply subset_antisymm
      · intro a ha
        have haA : a ∈ A.carrier := hP a ha
        have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haA)
        have hPop' : P ∈ PCOMPS_1.Family_open_set A := hPop
        rcases (PCOMPS_1.mem_Family_open_set_iff hP).mp hPop' a ha with ⟨r, hr, hrpos, hball⟩
        have htrace : METRIC_1.Ball A a r = METRIC_1.Ball M a r ∩ A.carrier := th9 hA haA
        have hmem : METRIC_1.Ball M a r ∈ QQ := by
          refine (hQQmem _).mpr ⟨ball_sub_carrier M a r, a, r, ha, hr, hrpos, rfl, ?_⟩
          rw [← htrace]; exact hball
        have haBall : a ∈ METRIC_1.Ball M a r := by
          have : a ∈ METRIC_1.Ball A a r :=
            TBSP_1.th11 hMs.1 haA hrpos
          rw [htrace] at this
          exact ((XBOOLE_0.def4 _ _ a).mp this).1
        exact (XBOOLE_0.def4 _ _ a).mpr
          ⟨(TARSKI.def4 QQ a).mpr ⟨METRIC_1.Ball M a r, haBall, hmem⟩, haA⟩
      · intro a ha
        have haQ := ((XBOOLE_0.def4 _ _ a).mp ha).1
        have haA := ((XBOOLE_0.def4 _ _ a).mp ha).2
        rcases (TARSKI.def4 QQ a).mp haQ with ⟨Y, haY, hYQ⟩
        rcases ((hQQmem Y).mp hYQ).2 with ⟨x, r, _, _, _, hYeq, htr⟩
        exact htr a ((XBOOLE_0.def4 _ _ a).mpr ⟨hYeq ▸ haY, haA⟩)
  · rintro ⟨Q, hQT, hQop, hPQ⟩
    show P ∈ PCOMPS_1.Family_open_set A
    refine (PCOMPS_1.mem_Family_open_set_iff hP).mpr ?_
    intro p hp
    have hpA : p ∈ A.carrier := hP p hp
    have hpQ : p ∈ Q := by
      rw [hPQ] at hp
      exact ((XBOOLE_0.def4 _ _ p).mp hp).1
    have hQopen : Q ∈ PCOMPS_1.Family_open_set M := hQop
    rcases (PCOMPS_1.mem_Family_open_set_iff hQT).mp hQopen p hpQ with ⟨r, hr, hrpos, hball⟩
    refine ⟨r, hr, hrpos, ?_⟩
    rw [th9 hA hpA, hPQ]
    intro z hz
    have hz' := (XBOOLE_0.def4 _ _ z).mp hz
    exact (XBOOLE_0.def4 _ _ z).mpr ⟨hball z hz'.1, hz'.2⟩


/-- Mizar TOPMETR:14 (Th14): balls of a triangle metric structure are open. -/
theorem th14 {M : METRIC_1.MetrStruct.{u}} (htri : METRIC_1.isTriangle M)
    {p r : TarskiSet.{u}} (hp : p ∈ M.carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr M) (METRIC_1.Ball M p r) := by
  have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p (h ▸ hp)
  exact PCOMPS_1.th29 htri (mem_elem hMne hp) hr

/-- Mizar TOPMETR:15 (Th15): open sets of TopSpaceMetr M are those containing a ball around each point. -/
theorem th15 {M : METRIC_1.MetrStruct.{u}} {P : TarskiSet.{u}} (hP : P ⊆ M.carrier) :
    PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr M) P ↔
      ∀ p, p ∈ P → ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        METRIC_1.Ball M p r ⊆ P :=
  PCOMPS_1.mem_Family_open_set_iff hP

/-- Mizar TOPMETR:def 5: a metric structure is compact iff its topological space is compact. -/
def isCompactMetr (M : METRIC_1.MetrStruct.{u}) : Prop :=
  COMPTS_1.isCompact (PCOMPS_1.TopSpaceMetr M)


/-- Balls of M contained in some member of F. -/
noncomputable def ballsIn (M : METRIC_1.MetrStruct.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool M.carrier)
    (fun B => (∃ p r, p ∈ M.carrier ∧ XREAL_0.isReal r ∧ B = METRIC_1.Ball M p r) ∧
      ∃ P, P ∈ F ∧ B ⊆ P)

theorem mem_ballsIn_iff {M : METRIC_1.MetrStruct.{u}} {F B : TarskiSet.{u}} :
    B ∈ ballsIn M F ↔ B ⊆ M.carrier ∧
      (∃ p r, p ∈ M.carrier ∧ XREAL_0.isReal r ∧ B = METRIC_1.Ball M p r) ∧
      ∃ P, P ∈ F ∧ B ⊆ P := by
  unfold ballsIn
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hb, h⟩; exact ⟨(ZFMISC_1.def1 _ _).mp hb, h⟩
  · rintro ⟨hb, h⟩; exact ⟨(ZFMISC_1.def1 _ _).mpr hb, h⟩

/-- Mizar TOPMETR:16: a metric space is compact iff every ball-family cover has a finite subcover. -/
theorem th16 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M) :
    isCompactMetr M ↔
      ∀ F, F ⊆ ZFMISC_1.bool M.carrier → isBallFamily M F → SETFAM_1.isCover F M.carrier →
        ∃ G, G ⊆ F ∧ SETFAM_1.isCover G M.carrier ∧ FINSET_1.isFinite G := by
  constructor
  · intro hc F hF hball hcov
    have hopen : TOPS_2.isOpenFamily (PCOMPS_1.TopSpaceMetr M) F := by
      intro P hP
      rcases hball P hP with ⟨p, r, hp, hr, rfl⟩
      exact th14 hM.2.2.2 hp hr
    rcases hc F hF hcov hopen with ⟨G, _, hGF, hGcov, hGfin⟩
    exact ⟨G, hGF, hGcov, hGfin⟩
  · intro hballcov F hF hcov hopen
    let Z := ballsIn M F
    have hZfam : Z ⊆ ZFMISC_1.bool M.carrier := fun B hB =>
      (ZFMISC_1.def1 _ _).mpr ((mem_ballsIn_iff).mp hB).1
    have hZball : isBallFamily M Z := by
      intro B hB
      exact ((mem_ballsIn_iff).mp hB).2.1
    have hZcov : SETFAM_1.isCover Z M.carrier := by
      intro a ha
      have hcar : (PCOMPS_1.TopSpaceMetr M).carrier = M.carrier := rfl
      have haU : a ∈ TARSKI.union F := hcov a ha
      rcases (TARSKI.def4 F a).mp haU with ⟨P, haP, hPF⟩
      have hPsub : P ⊆ M.carrier := (ZFMISC_1.def1 _ _).mp (hF P hPF)
      have hPop : PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr M) P := hopen P hPF
      rcases (th15 hPsub).mp hPop a haP with ⟨r, hr, hrpos, hball⟩
      have hBZ : METRIC_1.Ball M a r ∈ Z :=
        (mem_ballsIn_iff).mpr ⟨ball_sub_carrier M a r, ⟨a, r, ha, hr, rfl⟩, P, hPF, hball⟩
      exact (TARSKI.def4 Z a).mpr ⟨METRIC_1.Ball M a r, TBSP_1.th11 hM.1 ha hrpos, hBZ⟩
    rcases hballcov Z hZfam hZball hZcov with ⟨G, hGZ, hGcov, hGfin⟩
    by_cases hFe : F = (∅ : TarskiSet.{u})
    · -- empty cover forces empty carrier, so the empty family is a finite subcover
      have hM0 : M.carrier = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          have hxU := hcov x hx
          rw [hFe, ZFMISC_1.th2] at hxU
          exact hxU
        · intro hx; exact False.elim (not_mem_empty x hx)
      refine ⟨∅, fun z hz => False.elim (not_mem_empty z hz),
        fun z hz => False.elim (not_mem_empty z hz), ?_, FINSET_1.empty_isFinite⟩
      intro x hx
      exact False.elim (not_mem_empty x (hM0 ▸ hx))
    · have hchoice : ∀ a, a ∈ G → ∃ u, u ∈ F ∧ a ⊆ u := by
        intro a ha
        rcases ((mem_ballsIn_iff).mp (hGZ a ha)).2.2 with ⟨P, hPF, haP⟩
        exact ⟨P, hPF, haP⟩
      rcases FUNCT_2.sch_FuncEx1 G F (fun a u => a ⊆ u) hchoice with ⟨f, hf, hfa⟩
      have hdom : RELAT_1.dom f = G := FUNCT_2.functionOf_dom_eq hf hFe
      have hrngF : RELAT_1.rng f ⊆ F := by
        intro u hu
        rcases (RELAT_1.rng_iff f u).mp hu with ⟨a, hpair⟩
        rcases (ZFMISC_1.def2 G F _).mp (hf.1.2 _ hpair) with ⟨x, y, _, hy, hxy⟩
        have hyu : y = u := ((TARSKI.pair_inj.mp hxy).2).symm
        exact hyu ▸ hy
      refine ⟨RELAT_1.rng f, fun u hu => hF u (hrngF u hu), hrngF, ?_, ?_⟩
      · intro x hx
        have hxU : x ∈ TARSKI.union G := hGcov x hx
        rcases (TARSKI.def4 G x).mp hxU with ⟨P, hxP, hPG⟩
        have hPf : P ∈ RELAT_1.dom f := hdom.symm ▸ hPG
        have happ : FUNCT_1.apply f P ∈ RELAT_1.rng f :=
          FUNCT_1.th3 (FUNCT_2.functionOf_isFunction hf).2 hPf
        exact (TARSKI.def4 (RELAT_1.rng f) x).mpr
          ⟨FUNCT_1.apply f P, hfa P hPG x hxP, happ⟩
      · exact FINSET_1.th8 (FUNCT_2.functionOf_isFunction hf) (hdom.symm ▸ hGfin)


/-- A nonempty metric subspace of a metric space is a metric space. -/
theorem metrSub_isMetrSpace {M : METRIC_1.MetrStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ M.carrier) (hAne : A ≠ (∅ : TarskiSet.{u})) (hM : METRIC_1.isMetrSpace M) :
    METRIC_1.isMetrSpace (metrSub M A hA) := by
  have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hAne with ⟨x, hx⟩
    exact fun h => not_mem_empty x (h ▸ hA x hx)
  have hd : ∀ x y, x ∈ A → y ∈ A →
      METRIC_1.dist (metrSub M A hA) x y = METRIC_1.dist M x y :=
    fun x y hx hy => metrSub_dist hA hx hy
  obtain ⟨hrefl, hdisc, hsymm, htri⟩ := hM
  refine METRIC_1.th6 ?_
  intro a b c ha hb hc
  have haA : a ∈ A := elem_mem hAne ha
  have hbA : b ∈ A := elem_mem hAne hb
  have hcA : c ∈ A := elem_mem hAne hc
  have haM := mem_elem hMne (hA a haA)
  have hbM := mem_elem hMne (hA b hbA)
  have hcM := mem_elem hMne (hA c hcA)
  refine ⟨?_, ?_, ?_⟩
  · rw [hd a b haA hbA]
    constructor
    · exact hdisc a b haM hbM
    · intro hab; subst hab; exact hrefl a haM
  · rw [hd a b haA hbA, hd b a hbA haA]; exact hsymm a b haM hbM
  · rw [hd a c haA hcA, hd a b haA hbA, hd b c hbA hcA]; exact htri a b c haM hbM hcM



private theorem topStruct_ext {S T : TopStruct.{u}} (hc : S.carrier = T.carrier)
    (ht : S.topology = T.topology) : S = T := by
  cases S with
  | mk sS sTop sFam =>
    cases T with
    | mk tS tTop tFam =>
      cases sS with
      | mk sc =>
        cases tS with
        | mk tc =>
          simp only at hc ht
          subst hc; subst ht; rfl

/-- A subspace with carrier P is the restricted topology on P. -/
theorem subspace_eq_restrictTop {S T : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace S T)
    {P : TarskiSet.{u}} (hP : S.carrier = P) :
    S = PRE_TOPC.restrictTop T P := by
  subst hP
  refine topStruct_ext rfl ?_
  apply TARSKI.extensionality; intro A
  constructor
  · intro hA
    have hAsub : A ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (S.topology_family A hA)
    rcases (hsub.2 A hAsub).mp hA with ⟨Q, hQT, hQop, hAQ⟩
    exact (AXIOMS.sep_iff _ _ A).mpr ⟨(ZFMISC_1.def1 _ _).mpr hAsub, Q, hQT, hQop, hAQ⟩
  · intro hA
    rcases (AXIOMS.sep_iff _ _ A).mp hA with ⟨hAb, Q, hQT, hQop, hAQ⟩
    exact (hsub.2 A ((ZFMISC_1.def1 _ _).mp hAb)).mpr ⟨Q, hQT, hQop, hAQ⟩

/-! ## Section 4: REAL as a topological space (Th17-Th24, Def8) -/

/-- Mizar TOPMETR: R^1 = TopSpaceMetr RealSpace. -/
noncomputable def R1 : TopStruct.{u} := PCOMPS_1.TopSpaceMetr METRIC_1.RealSpace.{u}

/-- Mizar TOPMETR:17: the carrier of R^1 is REAL. -/
theorem th17 : R1.{u}.carrier = NUMBERS.REAL := rfl

/-- Mizar TOPMETR: Closed-Interval-TSpace(a,b). -/
noncomputable def ClosedIntervalTSpace (a b : TarskiSet.{u}) (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b) : TopStruct.{u} :=
  PCOMPS_1.TopSpaceMetr (ClosedIntervalMSpace a b ha hb hab)

/-- Mizar TOPMETR:18 (Th18): the carrier of Closed-Interval-TSpace(a,b) is [.a,b.]. -/
theorem th18 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    (ClosedIntervalTSpace a b ha hb hab).carrier = XXREAL_1.closedInt a b := rfl

theorem closedInt_ne_empty {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hab : a ≤ᵉ b) :
    XXREAL_1.closedInt a b ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty a (h ▸ closedInt_mem_left ha hab)

/-- Mizar TOPMETR:19 (Th19): Closed-Interval-TSpace(a,b) = R^1|[.a,b.]. -/
theorem th19 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    ClosedIntervalTSpace a b ha hb hab =
      PRE_TOPC.restrictTop R1 (XXREAL_1.closedInt a b) := by
  have hsubA : XXREAL_1.closedInt a b ⊆ METRIC_1.RealSpace.carrier :=
    RCOMP_1.closedInt_subset_REAL ha hb
  have hsub := th13 METRIC_1.RealSpace_isMetrSpace.{u}.2
    (metrSub_isMetrSubSpace hsubA)
    (metrSub_isMetrSpace hsubA (closedInt_ne_empty ha hab) METRIC_1.RealSpace_isMetrSpace.{u}.2)
  exact subspace_eq_restrictTop hsub rfl

/-- Mizar TOPMETR:20 (Th20): Closed-Interval-TSpace(0,1) = I[01]. -/
theorem th20 :
    ClosedIntervalTSpace (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u})
      RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 = BORSUK_1.I01 :=
  th19 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8


local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem zeroR : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := RFUNCT_3.zero_isReal

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zeroR zeroR,
      ARYTM_0.th12 hr zeroR rfl, ARYTM_0.th12 hs zeroR rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zeroR zeroR rfl]

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.real_isComplex RFUNCT_3.zero_isReal) ha, mul_zero_c ha]


private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  have oneR : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := RFUNCT_3.one_isReal
  rw [h1, XCMPLX_0.mul_mkComplex hr hs oneR zeroR,
      ARYTM_0.th19 hr oneR rfl,
      ARYTM_0.th12 hs zeroR rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zeroR rfl,
      ARYTM_0.th12 hr zeroR rfl,
      ARYTM_0.th19 hs oneR rfl,
      ARYTM_0.add_comm zeroR hs, ARYTM_0.th11 hs zeroR rfl]

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zeroR zeroR,
      ARYTM_0.th11 hr zeroR rfl, ARYTM_0.th11 hs zeroR rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex RFUNCT_3.zero_isReal) ha, add_zero_c ha]

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem twoR : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.add_isReal RFUNCT_3.one_isReal RFUNCT_3.one_isReal

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.lm14 RFUNCT_3.one_isReal RFUNCT_3.one_isReal XREAL_0.lm8 zero_lt_one

private theorem affine_diff {a b w x : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hw : XREAL_0.isReal w) (hx : XREAL_0.isReal x) :
    (a *ᶜ w +ᶜ b) -ᶜ (a *ᶜ x +ᶜ b) = a *ᶜ (w -ᶜ x) := by
  have haw : XCMPLX_0.isComplex (a *ᶜ w) := XCMPLX_0.mul_isComplex (realC ha) (realC hw)
  have hax : XCMPLX_0.isComplex (a *ᶜ x) := XCMPLX_0.mul_isComplex (realC ha) (realC hx)
  rw [← XCMPLX_1.th32 haw (realC hb) hax]
  exact (XCMPLX_1.th40 (realC ha) (realC hw) (realC hx)).symm

/-- Mizar TOPMETR:21: affine maps x ↦ a*x + b of R^1 are continuous. -/
theorem th21 {f a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hf : FUNCT_2.isFunctionOf f R1.{u}.carrier R1.{u}.carrier)
    (hval : ∀ x, x ∈ NUMBERS.REAL → FUNCT_1.apply f x = a *ᶜ x +ᶜ b) :
    PRE_TOPC.isContinuous R1 R1 f := by
  have hRne : R1.{u}.carrier ≠ (∅ : TarskiSet.{u}) := REAL_ne
  have hRtop : PRE_TOPC.isTopSpace R1 := PCOMPS_1.th33 METRIC_1.RealSpace.{u}
  refine (BORSUK_1.def1_compat hRtop hRtop hRne hf).mpr ?_
  intro W hW G hG
  have hfW : FUNCT_1.apply f W ∈ NUMBERS.REAL := FUNCT_2.th5 hf hRne hW
  rcases (TOPS_1.th22 hRtop hG.1).mp hG.2 with ⟨Q, hQT, hQop, hQG, hfWQ⟩
  rcases (th15 hQT).mp hQop (FUNCT_1.apply f W) hfWQ with ⟨r, hr, hrpos, hball⟩
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · have hInt : TOPS_1.Int R1 R1.carrier = R1.carrier :=
      (TOPS_1.th23 hRtop (fun _ h => h)).1 hRtop.1
    refine ⟨R1.carrier, ⟨fun _ h => h, hInt.symm ▸ hW⟩, ?_⟩
    intro y hy
    rcases (FUNCT_1.def6 (FUNCT_2.functionOf_isFunction hf).2).mp hy with ⟨x, _, hxR, rfl⟩
    have hyb : FUNCT_1.apply f x = b := by
      rw [hval x hxR, ha0, zero_mul_c (realC hxR), zero_add_c (realC hb)]
    have hWb : FUNCT_1.apply f W = b := by
      rw [hval W hW, ha0, zero_mul_c (realC hW), zero_add_c (realC hb)]
    rw [hyb, ← hWb]
    exact hQG _ hfWQ
  · let two : TarskiSet.{u} := (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one
    have habs : XREAL_0.isReal (COMPLEX1.cabs a) := COMPLEX1.cabs_isReal a
    have habspos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs a :=
      (COMPLEX1.th47 (realC ha)).mp ha0
    let d : TarskiSet.{u} := r /ᶜ (two *ᶜ COMPLEX1.cabs a)
    have hden : XREAL_0.isReal (two *ᶜ COMPLEX1.cabs a) := XREAL_0.mul_isReal twoR habs
    have hdenpos : (∅ : TarskiSet.{u}) <ᵉ (two *ᶜ COMPLEX1.cabs a) :=
      XREAL_1.th129 twoR habs zero_lt_two habspos
    have hdR : XREAL_0.isReal d := XREAL_0.div_isReal hr hden
    have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := XREAL_1.th139 hr hden hrpos hdenpos
    let H := METRIC_1.Ball METRIC_1.RealSpace.{u} W d
    have hHsub : H ⊆ R1.carrier := ball_sub_carrier _ _ _
    have hHop : PRE_TOPC.isOpen R1 H := th14 METRIC_1.RealSpace_isMetrSpace.{u}.2.2.2.2 hW hdR
    have hWH : W ∈ H := TBSP_1.th11 METRIC_1.RealSpace_isMetrSpace.{u}.2.1 hW hdpos
    have hIntH : TOPS_1.Int R1 H = H := (TOPS_1.th23 hRtop hHsub).1 hHop
    refine ⟨H, ⟨hHsub, hIntH.symm ▸ hWH⟩, ?_⟩
    intro y hy
    rcases (FUNCT_1.def6 (FUNCT_2.functionOf_isFunction hf).2).mp hy with ⟨x, hxdom, hxH, rfl⟩
    have hxR : x ∈ NUMBERS.REAL := hHsub x hxH
    have hdist : METRIC_1.dist METRIC_1.RealSpace.{u} W x <ᵉ d :=
      ((METRIC_1.th11 (mem_elem hRne hW) (mem_elem hRne (hHsub x hxH))).mp hxH).2
    have habsdist : COMPLEX1.cabs (W -ᶜ x) <ᵉ d := by
      have := th11 hW hxR rfl rfl
      rw [← this]; exact hdist
    have hmul : COMPLEX1.cabs a *ᶜ COMPLEX1.cabs (W -ᶜ x) <ᵉ COMPLEX1.cabs a *ᶜ d := by
      have h := XREAL_1.th68 (COMPLEX1.cabs_isReal (W -ᶜ x)) hdR habs habspos habsdist
      rwa [XCMPLX_0.mul_comm (XCMPLX_0.real_isComplex (COMPLEX1.cabs_isReal (W -ᶜ x))) (realC habs),
        XCMPLX_0.mul_comm (realC hdR) (realC habs)] at h
    have hprod : COMPLEX1.cabs (a *ᶜ (W -ᶜ x)) <ᵉ COMPLEX1.cabs a *ᶜ d := by
      rw [COMPLEX1.th65 (realC ha) (XCMPLX_0.sub_isComplex (realC hW) (realC hxR))]
      exact hmul
    have hdiff : COMPLEX1.cabs (FUNCT_1.apply f W -ᶜ FUNCT_1.apply f x) <ᵉ COMPLEX1.cabs a *ᶜ d := by
      rw [hval W hW, hval x hxR, affine_diff ha hb hW hxR]
      exact hprod
    have hscale : COMPLEX1.cabs a *ᶜ d = r /ᶜ two := by
      have habsC := realC habs
      have hrC := realC hr
      have htwoC := realC twoR
      have habs0 : COMPLEX1.cabs a ≠ (∅ : TarskiSet.{u}) := fun h => habspos.2 h.symm
      show COMPLEX1.cabs a *ᶜ (r /ᶜ (two *ᶜ COMPLEX1.cabs a)) = r /ᶜ two
      rw [XCMPLX_1.th74 habsC hrC (XCMPLX_0.mul_isComplex htwoC habsC)]
      rw [XCMPLX_0.mul_comm habsC hrC]
      exact (XCMPLX_1.th91 hrC htwoC habsC habs0).symm
    have hhalf : r /ᶜ two +ᶜ (r /ᶜ two) = r := by
      have htwo0 : two ≠ (∅ : TarskiSet.{u}) := fun h => zero_lt_two.2 h.symm
      have hhalfR : XREAL_0.isReal (r /ᶜ two) := XREAL_0.div_isReal hr twoR
      have hmul := XCMPLX_1.th87 (realC hr) (realC twoR) htwo0
      have hone : (r /ᶜ two) *ᶜ FUNCT_3.one = r /ᶜ two := mul_one_c (realC hhalfR)
      have hdist := XCMPLX_1.th8 (realC hhalfR) (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal)
      show r /ᶜ two +ᶜ (r /ᶜ two) = r
      rw [← hone, ← hdist]
      exact hmul
    have hhalfnn : (∅ : TarskiSet.{u}) ≤ᵉ (r /ᶜ two) :=
      XREAL_1.th136 hr twoR hrpos.1 zero_lt_two.1
    have hlt_half : COMPLEX1.cabs (FUNCT_1.apply f W -ᶜ FUNCT_1.apply f x) <ᵉ r /ᶜ two := by
      rw [← hscale]; exact hdiff
    have hlt_r : COMPLEX1.cabs (FUNCT_1.apply f W -ᶜ FUNCT_1.apply f x) <ᵉ r := by
      have h := XREAL_1.th40 (XREAL_0.div_isReal hr twoR)
        (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal hr twoR) hhalfnn hlt_half
      rw [hhalf] at h
      exact h
    have hyR : FUNCT_1.apply f x ∈ NUMBERS.REAL := FUNCT_2.th5 hf hRne hxR
    have hdisty : METRIC_1.dist METRIC_1.RealSpace.{u} (FUNCT_1.apply f W) (FUNCT_1.apply f x) <ᵉ r := by
      rw [th11 hfW hyR rfl rfl]; exact hlt_r
    have hyBall : FUNCT_1.apply f x ∈ METRIC_1.Ball METRIC_1.RealSpace.{u} (FUNCT_1.apply f W) r :=
      (METRIC_1.th11 (mem_elem hRne hfW) (mem_elem hRne hyR)).mpr ⟨REAL_ne, hdisty⟩
    exact hQG _ (hball _ hyBall)

/-- Mizar TOPMETR:22: if A ⊆ B then T|A is a subspace of T|B. -/
theorem th22 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hAB : A ⊆ B) :
    PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop T A) (PRE_TOPC.restrictTop T B) := by
  have h := (th4 hT hA hB).1
  rw [XBOOLE_1.th12 hAB] at h
  exact h

private theorem closedInt_subset_closedInt {a b d e : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hd : XREAL_0.isReal d) (he : XREAL_0.isReal e)
    (hda : d ≤ᵉ a) (_hae : a ≤ᵉ e) (_hdb : d ≤ᵉ b) (hbe : b ≤ᵉ e) :
    XXREAL_1.closedInt a b ⊆ XXREAL_1.closedInt d e := by
  intro x hx
  have hxE : XXREAL_0.isExtReal x := ((XXREAL_1.sepSet_iff _ _ _).mp hx).1
  obtain ⟨hax, hxb⟩ := (XXREAL_1.th1 hxE).mp hx
  refine (XXREAL_1.th1 hxE).mpr ⟨?_, ?_⟩
  · exact XXREAL_0.th2 (XXREAL_0.real_isExtReal hd) (XXREAL_0.real_isExtReal ha) hxE hda hax
  · exact XXREAL_0.th2 hxE (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal he) hxb hbe

/-- Mizar TOPMETR:23 (Th23): a closed subinterval gives a subspace of a closed interval space. -/
theorem th23 {a b d e B : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hd : XREAL_0.isReal d) (he : XREAL_0.isReal e)
    (hde : d ≤ᵉ e) (hab : a ≤ᵉ b)
    (hda : d ≤ᵉ a) (hbe : b ≤ᵉ e)
    (hB : B = XXREAL_1.closedInt a b) :
    ClosedIntervalTSpace a b ha hb hab =
      PRE_TOPC.restrictTop (ClosedIntervalTSpace d e hd he hde) B := by
  have hae : a ≤ᵉ e := XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)
    (XXREAL_0.real_isExtReal he) hab hbe
  have hdb : d ≤ᵉ b := XXREAL_0.th2 (XXREAL_0.real_isExtReal hd) (XXREAL_0.real_isExtReal ha)
    (XXREAL_0.real_isExtReal hb) hda hab
  have hsub := closedInt_subset_closedInt ha hb hd he hda hae hdb hbe
  have hRtop : PRE_TOPC.isTopSpace R1.{u} := PCOMPS_1.th33 METRIC_1.RealSpace.{u}
  have h1 : XXREAL_1.closedInt a b ⊆ R1.{u}.carrier := RCOMP_1.closedInt_subset_REAL ha hb
  have h2 : XXREAL_1.closedInt d e ⊆ R1.{u}.carrier := RCOMP_1.closedInt_subset_REAL hd he
  rw [hB, th19 ha hb hab, th19 hd he hde]
  exact PRE_TOPC.th7 hRtop h1 h2 hsub

/-- Mizar TOPMETR:24: a closed subinterval of I[01] is a subspace of I[01]. -/
theorem th24 {a b B : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (h0a : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb1 : b ≤ᵉ FUNCT_3.one)
    (hB : B = XXREAL_1.closedInt a b) :
    ClosedIntervalTSpace a b ha hb hab = PRE_TOPC.restrictTop BORSUK_1.I01 B := by
  have h := th23 ha hb RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hab h0a hb1 hB
  rw [th20] at h
  exact h

/-- Mizar TOPMETR:def 8: a structure is real-membered iff its carrier is real-membered. -/
def isRealMemberedStruct (T : STRUCT_0.OneSorted.{u}) : Prop :=
  MEMBERED.isRealMembered T.carrier

/-- Registration: I[01] is real-membered. -/
theorem I01_isRealMembered : isRealMemberedStruct BORSUK_1.I01.{u}.toOneSorted := by
  intro x hx
  have hx' : x ∈ BORSUK_1.unitInterval.{u} := BORSUK_1.th40 ▸ hx
  exact RCOMP_1.closedInt_subset_REAL RFUNCT_3.zero_isReal RFUNCT_3.one_isReal x hx'

/-- Registration: a nonempty real-membered 1-sorted structure exists. -/
theorem nonempty_realMembered_exists :
    ∃ S : STRUCT_0.OneSorted.{u}, S.carrier ≠ (∅ : TarskiSet.{u}) ∧ isRealMemberedStruct S :=
  ⟨BORSUK_1.I01.{u}.toOneSorted,
    by
      rw [show BORSUK_1.I01.{u}.toOneSorted.carrier = BORSUK_1.I01.{u}.carrier from rfl,
        BORSUK_1.th40]
      exact closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8,
    I01_isRealMembered⟩

/-- Registration: the carrier of a real-membered structure is real-membered. -/
theorem carrier_isRealMembered {S : STRUCT_0.OneSorted.{u}} (h : isRealMemberedStruct S) :
    MEMBERED.isRealMembered S.carrier := h

/-- Registration: R^1 is real-membered. -/
theorem R1_isRealMembered : isRealMemberedStruct R1.{u}.toOneSorted :=
  fun _ hx => hx

/-- Registration: a strict nonempty real-membered topological space exists. -/
theorem strict_nonempty_realMembered_TopSpace_exists :
    ∃ T : TopStruct.{u}, PRE_TOPC.isTopSpace T ∧ T.carrier ≠ (∅ : TarskiSet.{u}) ∧
      isRealMemberedStruct T.toOneSorted := by
  refine ⟨BORSUK_1.I01.{u}, ?_, ?_, I01_isRealMembered⟩
  · exact BORSUK_1.I01_isTopSpace
  · rw [BORSUK_1.th40]
    exact closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8

/-- Registration: a subspace of a real-membered topological structure is real-membered. -/
theorem subspace_isRealMembered {T S : TopStruct.{u}}
    (hT : isRealMemberedStruct T.toOneSorted) (hS : PRE_TOPC.isSubSpace S T) :
    isRealMemberedStruct S.toOneSorted :=
  fun x hx => hT x (BORSUK_1.th1 hS x hx)

/-- Registration: RealSpace is real-membered. -/
theorem RealSpace_isRealMembered :
    MEMBERED.isRealMembered METRIC_1.RealSpace.{u}.carrier :=
  fun _ hx => hx

/-- Redefinition: I[01] is a subspace of R^1. -/
theorem I01_isSubSpace_R1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} R1 := by
  have h := th19 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
  rw [th20] at h
  rw [h]
  exact PRE_TOPC.restrictTop_isSubSpace
    (RCOMP_1.closedInt_subset_REAL RFUNCT_3.zero_isReal RFUNCT_3.one_isReal)

end TOPMETR
