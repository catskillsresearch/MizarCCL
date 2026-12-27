module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_5
public import MizarCCL.YELLOW_6
public import MizarCCL.YELLOW_7
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL13
public import MizarCCL.WAYBEL14

/-!
# WAYBEL15: More on the Algebraic and Arithmetic Lattices

Faithful Lean 4 translation of Mizar's `WAYBEL15` (`vendor/mml/waybel15.miz`,
by Robert Milewski, 1997).
-/

@[expose] public section

namespace WAYBEL15

open ORDERS_2

private theorem ne_empty_of_mem {A x : TarskiSet.{u}} (hx : x ∈ A) :
    A ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem comp_isFunctionOf {X Y Z f g : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hZ : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) :=
    ⟨RELAT_1.comp_isRelation f g, FUNCT_1.comp_isFunctionLike hf.1.1.2 hg.1.1.2⟩
  have hdomf : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hY
  have hdomg : RELAT_1.dom g = Y := FUNCT_2.functionOf_dom_eq hg hZ
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = X := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨z, hxz⟩
      rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, hxy, _⟩
      exact hdomf ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hxdom : x ∈ RELAT_1.dom f := hdomf.symm ▸ hx
      have hfxY : FUNCT_1.apply f x ∈ Y := FUNCT_2.th5 hf hY hx
      have hfxdom : FUNCT_1.apply f x ∈ RELAT_1.dom g := hdomg.symm ▸ hfxY
      exact (RELAT_1.dom_iff _ x).mpr ⟨FUNCT_1.apply g (FUNCT_1.apply f x),
        (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x,
          ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdom, rfl⟩),
          ((FUNCT_1.th1 hg.1.1.2).mpr ⟨hfxdom, rfl⟩)⟩⟩
  refine FUNCT_2.functionOf_of hfn hdom fun z hz => ?_
  rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
  rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, _, hyz⟩
  exact FUNCT_2.functionOf_rng_sub hg z ((RELAT_1.rng_iff g z).mpr ⟨y, hyz⟩)

private theorem subrelstr_isSubRelStr {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    YELLOW_0.isSubRelStr L (YELLOW_0.subrelstr L X) :=
  ⟨hX, fun _ hp => ((XBOOLE_0.def4 _ _ _).mp hp).1⟩

private theorem subrelstr_isFull (L : RelStr.{u}) (X : TarskiSet.{u}) :
    YELLOW_0.isFull L (YELLOW_0.subrelstr L X) :=
  rfl

private theorem downarrowPt_isIdeal {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {y : TarskiSet.{u}} (hy : y ∈ L.carrier) :
    WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L y) := by
  have hsub : WAYBEL_0.downarrowPt L y ⊆ L.carrier := fun x hx => by
    unfold WAYBEL_0.downarrowPt WAYBEL_0.downarrow at hx
    exact ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hne : WAYBEL_0.downarrowPt L y ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem ((WAYBEL_0.th17 hy hy).mpr (hP.1 y hy))
  have hlow : WAYBEL_0.isLower L (WAYBEL_0.downarrowPt L y) := by
    intro x z hx hz hxD hzx
    have hxy : ORDERS_2.le L x y := (WAYBEL_0.th17 hy hx).mp hxD
    exact (WAYBEL_0.th17 hy hz).mpr (hP.2.1 z x y hz hx hy hzx hxy)
  have hdir : WAYBEL_0.isDirected L (WAYBEL_0.downarrowPt L y) := by
    intro a b ha hb haD hbD
    exact ⟨y, hy, (WAYBEL_0.th17 hy hy).mpr (hP.1 y hy),
      (WAYBEL_0.th17 hy ha).mp haD, (WAYBEL_0.th17 hy hb).mp hbD⟩
  exact ⟨hsub, hne, hlow, hdir⟩

-- =========================================================================
-- Section 1: Preliminaries (Th1–Th11, Lm1–Lm2, BoolePoset_isArithmetic)
-- =========================================================================

/-- `WAYBEL15:1` (`Th1`) — transitivity of being a full sub-RelStr. -/
theorem th1 {R S T : RelStr.{u}}
    (hS : YELLOW_0.isSubRelStr R S) (hSfull : YELLOW_0.isFull R S)
    (hT : YELLOW_0.isSubRelStr S T) (hTfull : YELLOW_0.isFull S T) :
    YELLOW_0.isSubRelStr R T ∧ YELLOW_0.isFull R T := by
  refine ⟨YELLOW_6.th7 hS hT, ?_⟩
  unfold YELLOW_0.isFull at hSfull hTfull ⊢
  rw [hTfull, hSfull]
  exact WELLORD1.th22 hT.1 R.InternalRel

/-- `WAYBEL15:Lm1` — composition of onto functions is onto. -/
theorem lm1 {X Y Z f g : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hZ : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hfo : FUNCT_2.isOnto f Y) (hgo : FUNCT_2.isOnto g Z) :
    FUNCT_2.isOnto (RELAT_1.comp f g) Z :=
  FUNCT_2.th27 hf hg hY hZ hfo hgo

/-- `WAYBEL15:2` (`Th2`) — `uparrow a` in `BoolePoset X` is `{Y ⊆ X : a ⊆ Y}`. -/
theorem th2 {X a : TarskiSet.{u}} (ha : a ∈ (YELLOW_1.BoolePoset X).carrier) :
    WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) a =
      AXIOMS.sep (ZFMISC_1.bool X) (fun Y => a ⊆ Y) := by
  apply TARSKI.extensionality
  intro x
  rw [AXIOMS.sep_iff]
  constructor
  · intro hx
    have hxC : x ∈ (YELLOW_1.BoolePoset X).carrier := by
      unfold WAYBEL_0.uparrowPt WAYBEL_0.uparrow at hx
      exact ((AXIOMS.sep_iff _ _ _).mp hx).1
    have hle : ORDERS_2.le (YELLOW_1.BoolePoset X) a x :=
      (WAYBEL_0.th18 ha hxC).mp hx
    exact ⟨(ZFMISC_1.def1 X x).mpr ((WAYBEL_8.th26).mp hxC), (YELLOW_1.th2 ha hxC).mp hle⟩
  · rintro ⟨hxB, hax⟩
    have hxC : x ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr ((ZFMISC_1.def1 X x).mp hxB)
    exact (WAYBEL_0.th18 ha hxC).mpr ((YELLOW_1.th2 ha hxC).mpr hax)

/-- `WAYBEL15:3` (`Th3`) — in an upper-bounded antisymmetric RelStr, `Top L ≤ a → a = Top L`. -/
theorem th3 {L : RelStr.{u}}
    (hub : YELLOW_0.isUpperBounded L) (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hanti : ORDERS_2.isAntisymmetric L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier)
    (hle : ORDERS_2.le L (YELLOW_0.Top L) a) :
    a = YELLOW_0.Top L := by
  have h43 := YELLOW_0.th43 hub hanti
  have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 h43.1).1
  have ha_le : ORDERS_2.le L a (YELLOW_0.Top L) := YELLOW_0.th45 hub hanti ha
  exact hanti a (YELLOW_0.Top L) ha htop ha_le hle

/-- `WAYBEL15:4` (`Th4`) — if `g : S → T` is onto and `[g, d]` is Galois, then `T` and `Image d` are isomorphic. -/
theorem th4 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {g d : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hgo : FUNCT_2.isOnto g T.carrier)
    (hgal : WAYBEL_1.isGalois S T (TARSKI.pair g d)) :
    WAYBEL_1.areIsomorphic T (YELLOW_2.Image S d) := by
  have hd_inj : FUNCT_1.isOneToOne d :=
    (WAYBEL_1.th24 hSne hTne hPS hPT hg hd hgal).mp hgo
  have hcorestr_eq : WAYBEL_1.corestr S d = d := WAYBEL_1.th30 hd.1.1.1
  have hcorestr_fn : FUNCT_2.isFunctionOf (WAYBEL_1.corestr S d) T.carrier (YELLOW_2.Image S d).carrier :=
    WAYBEL_1.corestr_isFunctionOf hTne hSne hd
  have hgal8 := (WAYBEL_1.th8 hg hd).mp hgal
  have hg_mono : ORDERS_3.isMonotone S T g := hgal8.1
  have hd_mono : ORDERS_3.isMonotone T S d := hgal8.2.1
  have hgd_id : RELAT_1.comp d g = RELAT_1.id T.carrier :=
    WAYBEL_1.th23 hSne hTne hg hd (fun t ht => WAYBEL_1.th22 hSne hTne hPS hPT hg hd hgal hgo ht)
  have hdom_d : RELAT_1.dom d = T.carrier := FUNCT_2.functionOf_dom_eq hd hSne
  have hImg_sub : YELLOW_0.isSubRelStr S (YELLOW_2.Image S d) :=
    subrelstr_isSubRelStr (FUNCT_2.functionOf_rng_sub hd)
  have hImg_full : YELLOW_0.isFull S (YELLOW_2.Image S d) :=
    subrelstr_isFull S (RELAT_1.rng d)
  have hImg_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image S d).toOneSorted :=
    YELLOW_2.Image_nonempty hTne hSne hd
  refine ⟨WAYBEL_1.corestr S d, hcorestr_fn, ?_⟩
  rw [WAYBEL_0.th66 hTne hImg_ne hcorestr_fn]
  refine ⟨hcorestr_eq.symm ▸ hd_inj, ?_, ?_⟩
  · rw [hcorestr_eq]; rfl
  · intro x y hx hy
    have hdx_img : FUNCT_1.apply d x ∈ (YELLOW_2.Image S d).carrier := by
      have h1 := FUNCT_2.th5 hcorestr_fn hImg_ne hx
      rwa [hcorestr_eq] at h1
    have hdy_img : FUNCT_1.apply d y ∈ (YELLOW_2.Image S d).carrier := by
      have h1 := FUNCT_2.th5 hcorestr_fn hImg_ne hy
      rwa [hcorestr_eq] at h1
    rw [hcorestr_eq]
    constructor
    · intro hxy
      exact YELLOW_0.th60 hImg_full (hd_mono x y hx hy hxy) hdx_img hdy_img
    · intro hdxy
      have hds : ORDERS_2.le S (FUNCT_1.apply d x) (FUNCT_1.apply d y) :=
        YELLOW_0.th59 hImg_sub hdxy
      have hgds : ORDERS_2.le T (FUNCT_1.apply g (FUNCT_1.apply d x)) (FUNCT_1.apply g (FUNCT_1.apply d y)) :=
        hg_mono _ _ (FUNCT_2.th5 hd hSne hx) (FUNCT_2.th5 hd hSne hy) hds
      have hx_dom : x ∈ RELAT_1.dom d := hdom_d.symm ▸ hx
      have hy_dom : y ∈ RELAT_1.dom d := hdom_d.symm ▸ hy
      rw [← FUNCT_1.th13 hd.1.1.2 hg.1.1.2 hx_dom, ← FUNCT_1.th13 hd.1.1.2 hg.1.1.2 hy_dom,
          hgd_id, FUNCT_1.th18 hx, FUNCT_1.th18 hy] at hgds
      exact hgds

/-- `WAYBEL15:5` (`Th5`) — composition of Galois connections is a Galois connection. -/
theorem th5 {L1 L2 L3 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted)
    (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (h3ne : ¬ STRUCT_0.isEmpty L3.toOneSorted)
    (_hP1 : ORDERS_2.isPoset L1) (_hP2 : ORDERS_2.isPoset L2) (_hP3 : ORDERS_2.isPoset L3)
    {g1 g2 d1 d2 : TarskiSet.{u}}
    (hg1 : FUNCT_2.isFunctionOf g1 L1.carrier L2.carrier)
    (hg2 : FUNCT_2.isFunctionOf g2 L2.carrier L3.carrier)
    (hd1 : FUNCT_2.isFunctionOf d1 L2.carrier L1.carrier)
    (hd2 : FUNCT_2.isFunctionOf d2 L3.carrier L2.carrier)
    (hgal1 : WAYBEL_1.isGalois L1 L2 (TARSKI.pair g1 d1))
    (hgal2 : WAYBEL_1.isGalois L2 L3 (TARSKI.pair g2 d2)) :
    WAYBEL_1.isGalois L1 L3 (TARSKI.pair (RELAT_1.comp g1 g2) (RELAT_1.comp d2 d1)) := by
  have hg_comp : FUNCT_2.isFunctionOf (RELAT_1.comp g1 g2) L1.carrier L3.carrier :=
    comp_isFunctionOf h2ne h3ne hg1 hg2
  have hd_comp : FUNCT_2.isFunctionOf (RELAT_1.comp d2 d1) L3.carrier L1.carrier :=
    comp_isFunctionOf h2ne h1ne hd2 hd1
  have h1 := (WAYBEL_1.th8 hg1 hd1).mp hgal1
  have h2 := (WAYBEL_1.th8 hg2 hd2).mp hgal2
  rw [WAYBEL_1.th8 hg_comp hd_comp]
  refine ⟨YELLOW_2.th12 h2ne hg1 hg2 h1.1 h2.1, YELLOW_2.th12 h2ne hd2 hd1 h2.2.1 h1.2.1, ?_⟩
  intro s t hs ht
  have hdom_g1 : t ∈ RELAT_1.dom g1 := (FUNCT_2.functionOf_dom_eq hg1 h2ne).symm ▸ ht
  have hdom_d2 : s ∈ RELAT_1.dom d2 := (FUNCT_2.functionOf_dom_eq hd2 h2ne).symm ▸ hs
  rw [FUNCT_1.th13 hg1.1.1.2 hg2.1.1.2 hdom_g1, FUNCT_1.th13 hd2.1.1.2 hd1.1.1.2 hdom_d2]
  have h12 := (h2.2.2 s (FUNCT_1.apply g1 t) hs (FUNCT_2.th5 hg1 h2ne ht))
  have h21 := (h1.2.2 (FUNCT_1.apply d2 s) t (FUNCT_2.th5 hd2 h2ne hs) ht)
  exact h12.trans h21

/-- `WAYBEL15:6` (`Th6`) — an order isomorphism and its inverse form Galois connections in both directions. -/
theorem th6 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (_hP1 : ORDERS_2.isPoset L1) (_hP2 : ORDERS_2.isPoset L2)
    {f f1 : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hf1 : FUNCT_2.isFunctionOf f1 L2.carrier L1.carrier)
    (hinv : f1 = FUNCT_1.inv f)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f) :
    WAYBEL_1.isGalois L1 L2 (TARSKI.pair f f1) ∧
    WAYBEL_1.isGalois L2 L1 (TARSKI.pair f1 f) := by
  have hiso66 := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hf_inj : FUNCT_1.isOneToOne f := hiso66.1
  have hf_rng : RELAT_1.rng f = L2.carrier := hiso66.2.1
  have hf_dom : RELAT_1.dom f = L1.carrier := FUNCT_2.functionOf_dom_eq hf h2ne
  have hf1_dom : RELAT_1.dom f1 = L2.carrier := FUNCT_2.functionOf_dom_eq hf1 h1ne
  have hf1_iso : WAYBEL_0.isIsomorphic L2 L1 f1 :=
    hinv ▸ WAYBEL_0.th68 h1ne h2ne hf hiso
  have hf_mono : ORDERS_3.isMonotone L1 L2 f :=
    fun x y hx hy hxy => (hiso66.2.2 x y hx hy).mp hxy
  have hf1_mono : ORDERS_3.isMonotone L2 L1 f1 := by
    have h66' := (WAYBEL_0.th66 h2ne h1ne hf1).mp hf1_iso
    exact fun x y hx hy hxy => (h66'.2.2 x y hx hy).mp hxy
  have hf1f : ∀ s, s ∈ L1.carrier → FUNCT_1.apply f1 (FUNCT_1.apply f s) = s := by
    intro s hs
    have hsdom : s ∈ RELAT_1.dom f := hf_dom.symm ▸ hs
    rw [← FUNCT_1.th13 hf.1.1.2 hf1.1.1.2 hsdom, hinv]
    exact (FUNCT_1.th34 hf.1.1 hf_inj hsdom).2
  have hff1 : ∀ t, t ∈ L2.carrier → FUNCT_1.apply f (FUNCT_1.apply f1 t) = t := by
    intro t ht
    have htrng : t ∈ RELAT_1.rng f := hf_rng.symm ▸ ht
    have htdom : t ∈ RELAT_1.dom f1 := hf1_dom.symm ▸ ht
    rw [← FUNCT_1.th13 hf1.1.1.2 hf.1.1.2 htdom, hinv]
    exact (FUNCT_1.th35 hf.1.1 hf_inj htrng).2
  constructor
  · rw [WAYBEL_1.th8 hf hf1]
    refine ⟨hf_mono, hf1_mono, fun t s ht hs => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := hf1_mono t (FUNCT_1.apply f s) ht (FUNCT_2.th5 hf h2ne hs) h
      rwa [hf1f s hs] at h1
    · have h1 := hf_mono (FUNCT_1.apply f1 t) s (FUNCT_2.th5 hf1 h1ne ht) hs h
      rwa [hff1 t ht] at h1
  · rw [WAYBEL_1.th8 hf1 hf]
    refine ⟨hf1_mono, hf_mono, fun s t hs ht => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := hf_mono s (FUNCT_1.apply f1 t) hs (FUNCT_2.th5 hf1 h1ne ht) h
      rwa [hff1 t ht] at h1
    · have h1 := hf1_mono (FUNCT_1.apply f s) t (FUNCT_2.th5 hf h2ne hs) ht h
      rwa [hf1f s hs] at h1

/-- `WAYBEL15:7` (`Th7`) — `BoolePoset X` is arithmetic. -/
theorem th7 (X : TarskiSet.{u}) :
    WAYBEL_8.isArithmetic (YELLOW_1.BoolePoset X) := by
  have hBne : (YELLOW_1.BoolePoset X).carrier ≠ (∅ : TarskiSet.{u}) :=
    (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hWinf : LATTICE3.withInfima (YELLOW_1.BoolePoset X) := by
    refine ⟨hBne, fun x y hx hy => ?_⟩
    have hxyB : (x ∩ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr (XBOOLE_1.th1 (XBOOLE_1.th17) ((WAYBEL_8.th26).mp hx))
    refine ⟨x ∩ y, hxyB,
      (YELLOW_1.th2 hxyB hx).mpr XBOOLE_1.th17,
      (YELLOW_1.th2 hxyB hy).mpr (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2),
      fun z hz hzx hzy => (YELLOW_1.th2 hz hxyB).mpr (XBOOLE_1.th19 ((YELLOW_1.th2 hz hx).mp hzx) ((YELLOW_1.th2 hz hy).mp hzy))⟩
  have hWsup : LATTICE3.withSuprema (YELLOW_1.BoolePoset X) := by
    refine ⟨hBne, fun x y hx hy => ?_⟩
    have hxyB : (x ∪ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr (XBOOLE_1.th8 ((WAYBEL_8.th26).mp hx) ((WAYBEL_8.th26).mp hy))
    refine ⟨x ∪ y, hxyB,
      (YELLOW_1.th2 hx hxyB).mpr XBOOLE_1.th7,
      (YELLOW_1.th2 hy hxyB).mpr (fun _ hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)),
      fun z hz hxz hyz => (YELLOW_1.th2 hxyB hz).mpr (XBOOLE_1.th8 ((YELLOW_1.th2 hx hz).mp hxz) ((YELLOW_1.th2 hy hz).mp hyz))⟩
  have hL : WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset X) := ⟨hWinf, hWsup, hP⟩
  have halg := WAYBEL_8.th31 X
  have hsub := WAYBEL_8.CompactSublatt_isSubRelStr (YELLOW_1.BoolePoset X)
  have hfull := WAYBEL_8.CompactSublatt_isFull (YELLOW_1.BoolePoset X)
  have hCne : ¬ STRUCT_0.isEmpty (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)).toOneSorted := by
    have h0B : (∅ : TarskiSet.{u}) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr XBOOLE_1.th2
    exact ne_empty_of_mem ((WAYBEL_8.mem_CompactSublatt).mpr ⟨h0B, (WAYBEL_8.th28 h0B).mp FINSET_1.empty_isFinite⟩)
  refine (WAYBEL_8.th19 hL halg hBne).mpr ?_
  have hCP : ORDERS_2.isPoset (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)) :=
    ⟨fun x hx => YELLOW_0.th60 hfull (hP.1 x (hsub.1 x hx)) hx hx,
     fun x y z hx hy hz hxy hyz => YELLOW_0.th60 hfull
       (hP.2.1 x y z (hsub.1 x hx) (hsub.1 y hy) (hsub.1 z hz) (YELLOW_0.th59 hsub hxy) (YELLOW_0.th59 hsub hyz)) hx hz,
     fun x y hx hy hxy hyx => hP.2.2 x y (hsub.1 x hx) (hsub.1 y hy) (YELLOW_0.th59 hsub hxy) (YELLOW_0.th59 hsub hyx)⟩
  have hCSup : LATTICE3.withSuprema (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)) := by
    refine ⟨hCne, fun x y hx hy => ?_⟩
    have hxB : x ∈ (YELLOW_1.BoolePoset X).carrier := hsub.1 x hx
    have hyB : y ∈ (YELLOW_1.BoolePoset X).carrier := hsub.1 y hy
    have hxfin : FINSET_1.isFinite x := (WAYBEL_8.th28 hxB).mpr ((WAYBEL_8.mem_CompactSublatt).mp hx).2
    have hyfin : FINSET_1.isFinite y := (WAYBEL_8.th28 hyB).mpr ((WAYBEL_8.mem_CompactSublatt).mp hy).2
    have hxyB : (x ∪ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr (XBOOLE_1.th8 ((WAYBEL_8.th26).mp hxB) ((WAYBEL_8.th26).mp hyB))
    have hxy_comp : (x ∪ y) ∈ (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)).carrier :=
      (WAYBEL_8.mem_CompactSublatt).mpr ⟨hxyB, (WAYBEL_8.th28 hxyB).mp (FINSET_1.union_isFinite hxfin hyfin)⟩
    refine ⟨x ∪ y, hxy_comp,
      YELLOW_0.th60 hfull ((YELLOW_1.th2 hxB hxyB).mpr XBOOLE_1.th7) hx hxy_comp,
      YELLOW_0.th60 hfull ((YELLOW_1.th2 hyB hxyB).mpr (fun _ hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz))) hy hxy_comp,
      fun z hz hxz hyz => YELLOW_0.th60 hfull ((YELLOW_1.th2 hxyB (hsub.1 z hz)).mpr
        (XBOOLE_1.th8 ((YELLOW_1.th2 hxB (hsub.1 z hz)).mp (YELLOW_0.th59 hsub hxz))
          ((YELLOW_1.th2 hyB (hsub.1 z hz)).mp (YELLOW_0.th59 hsub hyz)))) hxy_comp hz⟩
  refine ⟨?_, hCSup, hCP⟩
  refine ⟨hCne, fun x y hx hy => ?_⟩
  have hxB : x ∈ (YELLOW_1.BoolePoset X).carrier := hsub.1 x hx
  have hyB : y ∈ (YELLOW_1.BoolePoset X).carrier := hsub.1 y hy
  have hxfin : FINSET_1.isFinite x :=
    (WAYBEL_8.th28 hxB).mpr ((WAYBEL_8.mem_CompactSublatt).mp hx).2
  have hxy_sub_x : (x ∩ y) ⊆ x := XBOOLE_1.th17
  have hxy_sub_y : (x ∩ y) ⊆ y := fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hxyB : (x ∩ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
    (WAYBEL_8.th26).mpr (XBOOLE_1.th1 hxy_sub_x ((WAYBEL_8.th26).mp hxB))
  have hxy_fin : FINSET_1.isFinite (x ∩ y) :=
    FINSET_1.subset_isFinite hxy_sub_x hxfin
  have hxy_comp : (x ∩ y) ∈ (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)).carrier :=
    (WAYBEL_8.mem_CompactSublatt).mpr ⟨hxyB, (WAYBEL_8.th28 hxyB).mp hxy_fin⟩
  refine ⟨x ∩ y, hxy_comp,
    YELLOW_0.th60 hfull ((YELLOW_1.th2 hxyB hxB).mpr hxy_sub_x) hxy_comp hx,
    YELLOW_0.th60 hfull ((YELLOW_1.th2 hxyB hyB).mpr hxy_sub_y) hxy_comp hy,
    fun z hz hzx hzy => YELLOW_0.th60 hfull ((YELLOW_1.th2 (hsub.1 z hz) hxyB).mpr
      (XBOOLE_1.th19 ((YELLOW_1.th2 (hsub.1 z hz) hxB).mp (YELLOW_0.th59 hsub hzx))
        ((YELLOW_1.th2 (hsub.1 z hz) hyB).mp (YELLOW_0.th59 hsub hzy)))) hz hxy_comp⟩

/-- Cluster registration: `BoolePoset X` is arithmetic. -/
theorem BoolePoset_isArithmetic (X : TarskiSet.{u}) :
    WAYBEL_8.isArithmetic (YELLOW_1.BoolePoset X) :=
  th7 X

/-- `WAYBEL15:8` (`Th8`) — an order isomorphism maps `waybelow x` onto `waybelow (f.x)`. -/
theorem th8 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (huc1 : WAYBEL_0.isUpComplete L1) (huc2 : WAYBEL_0.isUpComplete L2)
    {f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) :
    RELAT_1.image f (WAYBEL_3.waybelow L1 x) =
      WAYBEL_3.waybelow L2 (FUNCT_1.apply f x) := by
  have h66 := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hf_dom : RELAT_1.dom f = L1.carrier := FUNCT_2.functionOf_dom_eq hf h2ne
  apply TARSKI.extensionality
  intro z
  constructor
  · intro hz
    rcases (FUNCT_1.def6 hf.1.1.2).mp hz with ⟨v, hvdom, hvwb, rfl⟩
    have hv : v ∈ L1.carrier := hf_dom ▸ hvdom
    have hvwb' : WAYBEL_3.isWayBelow L1 v x := (WAYBEL_3.th7 hv).mp hvwb
    have hfv : FUNCT_1.apply f v ∈ L2.carrier := FUNCT_2.th5 hf h2ne hv
    exact (WAYBEL_3.th7 hfv).mpr
      ((WAYBEL13.th27 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso hv hx).mp hvwb')
  · intro hz
    have hzC : z ∈ L2.carrier := WAYBEL_3.waybelow_sub L2 (FUNCT_1.apply f x) _ hz
    have hzwb : WAYBEL_3.isWayBelow L2 z (FUNCT_1.apply f x) := (WAYBEL_3.th7 hzC).mp hz
    have hzrng : z ∈ RELAT_1.rng f := h66.2.1.symm ▸ hzC
    rcases (FUNCT_1.def3 hf.1.1.2).mp hzrng with ⟨v, hvdom, rfl⟩
    have hv : v ∈ L1.carrier := hf_dom ▸ hvdom
    have hvwb : WAYBEL_3.isWayBelow L1 v x :=
      (WAYBEL13.th27 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso hv hx).mpr hzwb
    exact (FUNCT_1.def6 hf.1.1.2).mpr ⟨v, hvdom, (WAYBEL_3.th7 hv).mpr hvwb, rfl⟩

/-- `WAYBEL15:9` (`Th9`) — continuity is preserved by order isomorphism. -/
theorem th9 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (hiso : WAYBEL_1.areIsomorphic L1 L2)
    (hcont1 : WAYBEL_3.isContinuous L1) :
    WAYBEL_3.isContinuous L2 := by
  have huc1 : WAYBEL_0.isUpComplete L1 := hcont1.2.1
  have huc2 : WAYBEL_0.isUpComplete L2 := WAYBEL13.th30 h1ne h2ne hP1 hP2 hiso huc1
  obtain ⟨f, hf, hfiso⟩ := hiso
  have h66 := (WAYBEL_0.th66 h1ne h2ne hf).mp hfiso
  have hf_dom : RELAT_1.dom f = L1.carrier := FUNCT_2.functionOf_dom_eq hf h2ne
  have hsup_pres : WAYBEL_0.isSupsPreserving L1 L2 f :=
    (WAYBEL13.th20 h1ne h2ne hP1.2.2 hP2.2.2 hf hfiso).2
  refine ⟨?_, huc2, ?_⟩
  · intro y hy
    have hyrng : y ∈ RELAT_1.rng f := h66.2.1.symm ▸ hy
    rcases (FUNCT_1.def3 hf.1.1.2).mp hyrng with ⟨x, hxdom, rfl⟩
    have hx : x ∈ L1.carrier := hf_dom ▸ hxdom
    have hwbx := hcont1.1 x hx
    rw [← th8 h1ne h2ne hP1 hP2 huc1 huc2 hf hfiso hx]
    have hne : RELAT_1.image f (WAYBEL_3.waybelow L1 x) ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨w, hw⟩ := XBOOLE_0.th7 hwbx.1
      have hwC : w ∈ L1.carrier := WAYBEL_3.waybelow_sub L1 x _ hw
      exact ne_empty_of_mem ((FUNCT_1.def6 hf.1.1.2).mpr ⟨w, hf_dom.symm ▸ hwC, hw, rfl⟩)
    have hmono : ORDERS_3.isMonotone L1 L2 f :=
      fun a b ha hb hab => (h66.2.2 a b ha hb).mp hab
    exact ⟨hne, YELLOW_2.th15 h2ne hf (WAYBEL_3.waybelow_sub L1 x) hwbx.2 hmono⟩
  · intro y hy
    have hyrng : y ∈ RELAT_1.rng f := h66.2.1.symm ▸ hy
    rcases (FUNCT_1.def3 hf.1.1.2).mp hyrng with ⟨x, hxdom, rfl⟩
    have hx : x ∈ L1.carrier := hf_dom ▸ hxdom
    have hwbx := hcont1.1 x hx
    have hex1 : YELLOW_0.exSupOf (WAYBEL_3.waybelow L1 x) L1 := by
      obtain ⟨a, ha, hub, hmin⟩ := huc1 (WAYBEL_3.waybelow L1 x) (WAYBEL_3.waybelow_sub L1 x) hwbx.1 hwbx.2
      exact ⟨a, ha, hub, hmin, fun c hc hcub hcmin => hP1.2.2 c a hc ha (hcmin a ha hub) (hmin c hc hcub)⟩
    have hpres := hsup_pres (WAYBEL_3.waybelow L1 x) (WAYBEL_3.waybelow_sub L1 x) hex1
    rw [← th8 h1ne h2ne hP1 hP2 huc1 huc2 hf hfiso hx, hpres.2, ← hcont1.2.2 x hx]

/-- `WAYBEL15:10` (`Th10`) — being arithmetic is preserved by order isomorphism of lower-bounded lattices. -/
theorem th10 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hL1 : WAYBEL_0.isLATTICE L1) (hL2 : WAYBEL_0.isLATTICE L2)
    (hlb1 : YELLOW_0.isLowerBounded L1)
    (hiso : WAYBEL_1.areIsomorphic L1 L2)
    (harith1 : WAYBEL_8.isArithmetic L1) :
    WAYBEL_8.isArithmetic L2 := by
  have halg2 : WAYBEL_8.isAlgebraic L2 :=
    WAYBEL13.th32 h1ne h2ne hL1.2.2 hL2.2.2 hL1.2.1 hL2.2.1 hlb1 hiso harith1.1
  refine ⟨halg2, ?_⟩
  obtain ⟨f, hf, hfiso⟩ := hiso
  have hg_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) L2.carrier L1.carrier :=
    (WAYBEL_0.th67 h1ne h2ne hf hfiso).1
  have hg_iso : WAYBEL_0.isIsomorphic L2 L1 (FUNCT_1.inv f) :=
    WAYBEL_0.th68 h1ne h2ne hf hfiso
  have huc1 : WAYBEL_0.isUpComplete L1 := harith1.1.2.1
  have huc2 : WAYBEL_0.isUpComplete L2 := halg2.2.1
  have hg_infs : WAYBEL_0.isInfsPreserving L2 L1 (FUNCT_1.inv f) :=
    (WAYBEL13.th20 h2ne h1ne hL2.2.2.2.2 hL1.2.2.2.2 hg_fn hg_iso).1
  have hdom_g : RELAT_1.dom (FUNCT_1.inv f) = L2.carrier := FUNCT_2.functionOf_dom_eq hg_fn h1ne
  intro x2 y2 hx2 hy2 hex2
  have hx2' := (WAYBEL_8.mem_CompactSublatt).mp hx2
  have hy2' := (WAYBEL_8.mem_CompactSublatt).mp hy2
  have hgx2_comp : WAYBEL_3.isCompact L1 (FUNCT_1.apply (FUNCT_1.inv f) x2) :=
    (WAYBEL13.th28 h2ne h1ne hL2.2.2 hL1.2.2 huc2 huc1 hg_fn hg_iso hx2'.1).mp hx2'.2
  have hgy2_comp : WAYBEL_3.isCompact L1 (FUNCT_1.apply (FUNCT_1.inv f) y2) :=
    (WAYBEL13.th28 h2ne h1ne hL2.2.2 hL1.2.2 huc2 huc1 hg_fn hg_iso hy2'.1).mp hy2'.2
  have hgx2_mem : FUNCT_1.apply (FUNCT_1.inv f) x2 ∈ (WAYBEL_8.CompactSublatt L1).carrier :=
    (WAYBEL_8.mem_CompactSublatt).mpr ⟨FUNCT_2.th5 hg_fn h1ne hx2'.1, hgx2_comp⟩
  have hgy2_mem : FUNCT_1.apply (FUNCT_1.inv f) y2 ∈ (WAYBEL_8.CompactSublatt L1).carrier :=
    (WAYBEL_8.mem_CompactSublatt).mpr ⟨FUNCT_2.th5 hg_fn h1ne hy2'.1, hgy2_comp⟩
  have hpair_sub : TARSKI.upair x2 y2 ⊆ L2.carrier := fun z hz => by
    rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · exact hx2'.1
    · exact hy2'.1
  have hpres := hg_infs (TARSKI.upair x2 y2) hpair_sub hex2
  have himg_pair : RELAT_1.image (FUNCT_1.inv f) (TARSKI.upair x2 y2) =
      TARSKI.upair (FUNCT_1.apply (FUNCT_1.inv f) x2) (FUNCT_1.apply (FUNCT_1.inv f) y2) :=
    FUNCT_1.th60 hg_fn.1.1.2 (hdom_g.symm ▸ hx2'.1) (hdom_g.symm ▸ hy2'.1)
  have hex1 : YELLOW_0.exInfOf (TARSKI.upair (FUNCT_1.apply (FUNCT_1.inv f) x2) (FUNCT_1.apply (FUNCT_1.inv f) y2)) L1 :=
    himg_pair ▸ hpres.1
  have hinf1_mem : YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (FUNCT_1.inv f) x2) (FUNCT_1.apply (FUNCT_1.inv f) y2)) L1 ∈
      (WAYBEL_8.CompactSublatt L1).carrier :=
    harith1.2 _ _ hgx2_mem hgy2_mem hex1
  have hinf1_comp : WAYBEL_3.isCompact L1
      (YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (FUNCT_1.inv f) x2) (FUNCT_1.apply (FUNCT_1.inv f) y2)) L1) :=
    ((WAYBEL_8.mem_CompactSublatt).mp hinf1_mem).2
  have hinf2_C : YELLOW_0.inf (TARSKI.upair x2 y2) L2 ∈ L2.carrier :=
    (YELLOW_0.def10 hex2).1
  have hg_inf2_eq : FUNCT_1.apply (FUNCT_1.inv f) (YELLOW_0.inf (TARSKI.upair x2 y2) L2) =
      YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply (FUNCT_1.inv f) x2) (FUNCT_1.apply (FUNCT_1.inv f) y2)) L1 := by
    rw [← himg_pair, ← hpres.2]
  have hinf2_comp : WAYBEL_3.isCompact L2 (YELLOW_0.inf (TARSKI.upair x2 y2) L2) :=
    (WAYBEL13.th28 h2ne h1ne hL2.2.2 hL1.2.2 huc2 huc1 hg_fn hg_iso hinf2_C).mpr
      (hg_inf2_eq.symm ▸ hinf1_comp)
  exact (WAYBEL_8.mem_CompactSublatt).mpr ⟨hinf2_C, hinf2_comp⟩

/-- `WAYBEL15:Lm2` — every lower-bounded continuous lattice is the inf- and directed-sup-preserving onto image of an arithmetic lower-bounded lattice (`InclPoset (Ids L)` via `SupMap L`). -/
theorem lm2 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) :
    ∃ A g,
      ¬ STRUCT_0.isEmpty A.toOneSorted ∧
      WAYBEL_0.isLATTICE A ∧ YELLOW_0.isLowerBounded A ∧ WAYBEL_8.isArithmetic A ∧
      FUNCT_2.isFunctionOf g A.carrier L.carrier ∧
      FUNCT_2.isOnto g L.carrier ∧
      WAYBEL_0.isInfsPreserving A L g ∧
      WAYBEL_0.isDirectedSupsPreserving A L g := by
  let A := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  have hAne : ¬ STRUCT_0.isEmpty A.toOneSorted := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    exact ne_empty_of_mem ((YELLOW_2.th41).mpr (downarrowPt_isIdeal hL.2.2 hx))
  have hAP : ORDERS_2.isPoset A :=
    ⟨fun I hI => YELLOW_1.InclPoset_le.mpr ⟨hI, hI, fun _ h => h⟩,
     fun I J K _ _ _ hIJ hJK => YELLOW_1.InclPoset_le.mpr
       ⟨(YELLOW_1.InclPoset_le.mp hIJ).1, (YELLOW_1.InclPoset_le.mp hJK).2.1,
        XBOOLE_1.th1 (YELLOW_1.InclPoset_le.mp hIJ).2.2 (YELLOW_1.InclPoset_le.mp hJK).2.2⟩,
     fun I J _ _ hIJ hJI => XBOOLE_0.def10.mpr ⟨(YELLOW_1.InclPoset_le.mp hIJ).2.2, (YELLOW_1.InclPoset_le.mp hJI).2.2⟩⟩
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th42 hlb hL.2.2.2.2).1).1
  have hAlb : YELLOW_0.isLowerBounded A := by
    refine ⟨WAYBEL_0.downarrowPt L (YELLOW_0.Bottom L),
      (YELLOW_2.th41).mpr (downarrowPt_isIdeal hL.2.2 hbot_mem), fun I hI _ => ?_⟩
    have hIid : WAYBEL_0.isIdeal L I := (YELLOW_2.th41).mp hI
    refine YELLOW_1.InclPoset_le.mpr ⟨(YELLOW_2.th41).mpr (downarrowPt_isIdeal hL.2.2 hbot_mem), hI, fun x hx => ?_⟩
    have hxC : x ∈ L.carrier := (downarrowPt_isIdeal hL.2.2 hbot_mem).1 x hx
    have hx_le : ORDERS_2.le L x (YELLOW_0.Bottom L) := (WAYBEL_0.th17 hbot_mem hxC).mp hx
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hIid.2.1
    have hyC : y ∈ L.carrier := hIid.1 y hy
    have hbot_le_y : ORDERS_2.le L (YELLOW_0.Bottom L) y := YELLOW_0.th44 hlb hL.2.2.2.2 hyC
    exact hIid.2.2.1 y x hyC hxC hy (hL.2.2.2.1 x (YELLOW_0.Bottom L) y hxC hbot_mem hyC hx_le hbot_le_y)
  have hAWinf : LATTICE3.withInfima A := by
    refine ⟨hAne, fun I J hI hJ => ?_⟩
    have hIid := (YELLOW_2.th41).mp hI
    have hJid := (YELLOW_2.th41).mp hJ
    have hbot_in_I : YELLOW_0.Bottom L ∈ I := by
      obtain ⟨y, hy⟩ := XBOOLE_0.th7 hIid.2.1
      exact hIid.2.2.1 y _ (hIid.1 y hy) hbot_mem hy (YELLOW_0.th44 hlb hL.2.2.2.2 (hIid.1 y hy))
    have hbot_in_J : YELLOW_0.Bottom L ∈ J := by
      obtain ⟨y, hy⟩ := XBOOLE_0.th7 hJid.2.1
      exact hJid.2.2.1 y _ (hJid.1 y hy) hbot_mem hy (YELLOW_0.th44 hlb hL.2.2.2.2 (hJid.1 y hy))
    have hIJ_id : WAYBEL_0.isIdeal L (I ∩ J) := by
      refine ⟨XBOOLE_1.th1 XBOOLE_1.th17 hIid.1,
        ne_empty_of_mem ((XBOOLE_0.def4 _ _ _).mpr ⟨hbot_in_I, hbot_in_J⟩), ?_, ?_⟩
      · intro x z hx hz hxIJ hzx
        have hx' := (XBOOLE_0.def4 _ _ _).mp hxIJ
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hIid.2.2.1 x z hx hz hx'.1 hzx, hJid.2.2.1 x z hx hz hx'.2 hzx⟩
      · intro a b ha hb haIJ hbIJ
        have ha' := (XBOOLE_0.def4 _ _ _).mp haIJ
        have hb' := (XBOOLE_0.def4 _ _ _).mp hbIJ
        obtain ⟨u, huC, huI, hau, hbu⟩ := hIid.2.2.2 a b ha hb ha'.1 hb'.1
        obtain ⟨v, hvC, hvJ, hav, hbv⟩ := hJid.2.2.2 a b ha hb ha'.2 hb'.2
        obtain ⟨m, hmC, hmu, hmv, hmax⟩ := hL.1.2 u v huC hvC
        exact ⟨m, hmC, (XBOOLE_0.def4 _ _ _).mpr ⟨hIid.2.2.1 u m huC hmC huI hmu, hJid.2.2.1 v m hvC hmC hvJ hmv⟩,
          hmax a ha hau hav, hmax b hb hbu hbv⟩
    have hIJ_mem : (I ∩ J) ∈ A.carrier := (YELLOW_2.th41).mpr hIJ_id
    refine ⟨I ∩ J, hIJ_mem,
      YELLOW_1.InclPoset_le.mpr ⟨hIJ_mem, hI, XBOOLE_1.th17⟩,
      YELLOW_1.InclPoset_le.mpr ⟨hIJ_mem, hJ, fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2⟩,
      fun K hK hKI hKJ => YELLOW_1.InclPoset_le.mpr ⟨hK, hIJ_mem,
        XBOOLE_1.th19 (YELLOW_1.InclPoset_le.mp hKI).2.2 (YELLOW_1.InclPoset_le.mp hKJ).2.2⟩⟩
  have hAWsup : LATTICE3.withSuprema A := by
    refine ⟨hAne, fun I J hI hJ => ?_⟩
    have hIid := (YELLOW_2.th41).mp hI
    have hJid := (YELLOW_2.th41).mp hJ
    -- Actually, closure under binary joins of I ∪ J:
    let K := AXIOMS.sep L.carrier (fun z => ∃ a b, a ∈ I ∧ b ∈ J ∧
      ∃ j, j ∈ L.carrier ∧ ORDERS_2.le L a j ∧ ORDERS_2.le L b j ∧
        (∀ u, u ∈ L.carrier → ORDERS_2.le L a u → ORDERS_2.le L b u → ORDERS_2.le L j u) ∧
        ORDERS_2.le L z j)
    have hK_id : WAYBEL_0.isIdeal L K := by
      have hKsub : K ⊆ L.carrier := fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
      obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hIid.2.1
      obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hJid.2.1
      obtain ⟨j0, hj0C, ha0j0, hb0j0, hj0min⟩ := hL.2.1.2 a0 b0 (hIid.1 a0 ha0) (hJid.1 b0 hb0)
      have hKne : K ≠ (∅ : TarskiSet.{u}) :=
        ne_empty_of_mem ((AXIOMS.sep_iff _ _ _).mpr ⟨hj0C, a0, b0, ha0, hb0, j0, hj0C, ha0j0, hb0j0, hj0min, hL.2.2.1 j0 hj0C⟩)
      refine ⟨hKsub, hKne, ?_, ?_⟩
      · intro x z hx hz hxK hzx
        rcases ((AXIOMS.sep_iff _ _ _).mp hxK).2 with ⟨a, b, ha, hb, j, hjC, haj, hbj, hjmin, hxj⟩
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hz, a, b, ha, hb, j, hjC, haj, hbj, hjmin,
          hL.2.2.2.1 z x j hz hx hjC hzx hxj⟩
      · intro x y hx hy hxK hyK
        rcases ((AXIOMS.sep_iff _ _ _).mp hxK).2 with ⟨a1, b1, ha1, hb1, j1, hj1C, ha1j1, hb1j1, hj1min, hxj1⟩
        rcases ((AXIOMS.sep_iff _ _ _).mp hyK).2 with ⟨a2, b2, ha2, hb2, j2, hj2C, ha2j2, hb2j2, hj2min, hyj2⟩
        obtain ⟨a3, ha3C, ha3I, ha13, ha23⟩ := hIid.2.2.2 a1 a2 (hIid.1 a1 ha1) (hIid.1 a2 ha2) ha1 ha2
        obtain ⟨b3, hb3C, hb3J, hb13, hb23⟩ := hJid.2.2.2 b1 b2 (hJid.1 b1 hb1) (hJid.1 b2 hb2) hb1 hb2
        obtain ⟨j3, hj3C, ha3j3, hb3j3, hj3min⟩ := hL.2.1.2 a3 b3 ha3C hb3C
        have hj13 : ORDERS_2.le L j1 j3 :=
          hj1min j3 hj3C (hL.2.2.2.1 a1 a3 j3 (hIid.1 a1 ha1) ha3C hj3C ha13 ha3j3)
            (hL.2.2.2.1 b1 b3 j3 (hJid.1 b1 hb1) hb3C hj3C hb13 hb3j3)
        have hj23 : ORDERS_2.le L j2 j3 :=
          hj2min j3 hj3C (hL.2.2.2.1 a2 a3 j3 (hIid.1 a2 ha2) ha3C hj3C ha23 ha3j3)
            (hL.2.2.2.1 b2 b3 j3 (hJid.1 b2 hb2) hb3C hj3C hb23 hb3j3)
        exact ⟨j3, hj3C,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hj3C, a3, b3, ha3I, hb3J, j3, hj3C, ha3j3, hb3j3, hj3min, hL.2.2.1 j3 hj3C⟩,
          hL.2.2.2.1 x j1 j3 hx hj1C hj3C hxj1 hj13,
          hL.2.2.2.1 y j2 j3 hy hj2C hj3C hyj2 hj23⟩
    have hK_mem : K ∈ A.carrier := (YELLOW_2.th41).mpr hK_id
    obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hIid.2.1
    obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hJid.2.1
    refine ⟨K, hK_mem, ?_, ?_, ?_⟩
    · refine YELLOW_1.InclPoset_le.mpr ⟨hI, hK_mem, fun a ha => ?_⟩
      obtain ⟨j, hjC, haj, hbj, hjmin⟩ := hL.2.1.2 a b0 (hIid.1 a ha) (hJid.1 b0 hb0)
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hIid.1 a ha, a, b0, ha, hb0, j, hjC, haj, hbj, hjmin, haj⟩
    · refine YELLOW_1.InclPoset_le.mpr ⟨hJ, hK_mem, fun b hb => ?_⟩
      obtain ⟨j, hjC, haj, hbj, hjmin⟩ := hL.2.1.2 a0 b (hIid.1 a0 ha0) (hJid.1 b hb)
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hJid.1 b hb, a0, b, ha0, hb, j, hjC, haj, hbj, hjmin, hbj⟩
    · intro M hM hIM hJM
      have hMid := (YELLOW_2.th41).mp hM
      refine YELLOW_1.InclPoset_le.mpr ⟨hK_mem, hM, fun z hz => ?_⟩
      rcases (AXIOMS.sep_iff _ _ _).mp hz with ⟨hzC, a, b, ha, hb, j, hjC, haj, hbj, hjmin, hzj⟩
      have haM : a ∈ M := (YELLOW_1.InclPoset_le.mp hIM).2.2 a ha
      have hbM : b ∈ M := (YELLOW_1.InclPoset_le.mp hJM).2.2 b hb
      obtain ⟨u, huC, huM, hau, hbu⟩ := hMid.2.2.2 a b (hIid.1 a ha) (hJid.1 b hb) haM hbM
      exact hMid.2.2.1 u z huC hzC huM (hL.2.2.2.1 z j u hzC hjC huC hzj (hjmin u huC hau hbu))
  have hAL : WAYBEL_0.isLATTICE A := ⟨hAWinf, hAWsup, hAP⟩
  have hAarith : WAYBEL_8.isArithmetic A := WAYBEL13.th14 hLne hL hlb
  have hg_fn : FUNCT_2.isFunctionOf (YELLOW_2.SupMap L) A.carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hL.2.2 hcont.2.1
  have h33 := WAYBEL13.th33 hLne ⟨hL.2.1, hL.2.2⟩ hlb hcont
  have hg_dom : RELAT_1.dom (YELLOW_2.SupMap L) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hg_fn hLne
  have hg_onto : FUNCT_2.isOnto (YELLOW_2.SupMap L) L.carrier := by
    apply TARSKI.extensionality
    intro y
    constructor
    · intro hy; exact FUNCT_2.functionOf_rng_sub hg_fn y hy
    · intro hy
      have hdy_ideal : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L y) :=
        downarrowPt_isIdeal hL.2.2 hy
      have hdy_mem : WAYBEL_0.downarrowPt L y ∈ A.carrier :=
        (YELLOW_2.th41).mpr hdy_ideal
      have hdy_dom : WAYBEL_0.downarrowPt L y ∈ RELAT_1.dom (YELLOW_2.SupMap L) :=
        hg_dom.symm ▸ hdy_mem
      have hval : FUNCT_1.apply (YELLOW_2.SupMap L) (WAYBEL_0.downarrowPt L y) = y := by
        rw [YELLOW_2.SupMap_apply hLne hL.2.2 hcont.2.1 hdy_ideal]
        exact (WAYBEL_0.th34 hL.2.2 hy).2
      exact (FUNCT_1.def3 hg_fn.1.1.2).mpr ⟨WAYBEL_0.downarrowPt L y, hdy_dom, hval.symm⟩
  have hg_dsup : WAYBEL_0.isDirectedSupsPreserving A L (YELLOW_2.SupMap L) :=
    fun X hX _ _ hex => h33.2 X hX hex
  exact ⟨A, YELLOW_2.SupMap L, hAne, hAL, hAlb, hAarith, hg_fn, hg_onto, h33.1, hg_dsup⟩

/-- `WAYBEL15:11` (`Th11`) — composition of directed-sups-preserving maps is directed-sups-preserving. -/
theorem th11 {L1 L2 L3 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted)
    (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (_h3ne : ¬ STRUCT_0.isEmpty L3.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2) (_hP3 : ORDERS_2.isPoset L3)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hg : FUNCT_2.isFunctionOf g L2.carrier L3.carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving L1 L2 f)
    (hgd : WAYBEL_0.isDirectedSupsPreserving L2 L3 g) :
    WAYBEL_0.isDirectedSupsPreserving L1 L3 (RELAT_1.comp f g) := by
  have hf_mono : ORDERS_3.isMonotone L1 L2 f :=
    WAYBEL_0.th72 h1ne h2ne hP1 hP2 hf (fun I hI => hfd I hI.1 hI.2.1 hI.2.2.2)
  have hf_dom : RELAT_1.dom f = L1.carrier := FUNCT_2.functionOf_dom_eq hf h2ne
  intro X hX hXne hXdir hex1
  have himg_sub : RELAT_1.image f X ⊆ L2.carrier := fun y hy => by
    rcases (FUNCT_1.def6 hf.1.1.2).mp hy with ⟨x, hxdom, _, rfl⟩
    exact FUNCT_2.th5 hf h2ne (hf_dom ▸ hxdom)
  have himg_ne : RELAT_1.image f X ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
    exact ne_empty_of_mem ((FUNCT_1.def6 hf.1.1.2).mpr ⟨x, hf_dom.symm ▸ hX x hx, hx, rfl⟩)
  have himg_dir : WAYBEL_0.isDirected L2 (RELAT_1.image f X) :=
    YELLOW_2.th15 h2ne hf hX hXdir hf_mono
  have hpf := hfd X hX hXne hXdir hex1
  have hpg := hgd (RELAT_1.image f X) himg_sub himg_ne himg_dir hpf.1
  have hsup_mem : YELLOW_0.sup X L1 ∈ L1.carrier := (YELLOW_0.def9 hex1).1
  have himg_comp : RELAT_1.image (RELAT_1.comp f g) X = RELAT_1.image g (RELAT_1.image f X) :=
    RELAT_1.th126
  rw [himg_comp]
  refine ⟨hpg.1, ?_⟩
  rw [hpg.2, hpf.2, FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hf_dom.symm ▸ hsup_mem)]


-- =========================================================================
-- Section 2: Maps Preserving Sup's and Inf's (Th12–Th18, Lm3–Lm4)
-- =========================================================================

private theorem BoolePoset_isLATTICE (X : TarskiSet.{u}) :
    WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset X) := by
  have hBne := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  refine ⟨⟨hBne, fun x y hx hy => ?_⟩, ⟨hBne, fun x y hx hy => ?_⟩, hP⟩
  · have hxyB : (x ∩ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr (XBOOLE_1.th1 XBOOLE_1.th17 ((WAYBEL_8.th26).mp hx))
    exact ⟨x ∩ y, hxyB, (YELLOW_1.th2 hxyB hx).mpr XBOOLE_1.th17,
      (YELLOW_1.th2 hxyB hy).mpr (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2),
      fun z hz hzx hzy => (YELLOW_1.th2 hz hxyB).mpr (XBOOLE_1.th19 ((YELLOW_1.th2 hz hx).mp hzx) ((YELLOW_1.th2 hz hy).mp hzy))⟩
  · have hxyB : (x ∪ y) ∈ (YELLOW_1.BoolePoset X).carrier :=
      (WAYBEL_8.th26).mpr (XBOOLE_1.th8 ((WAYBEL_8.th26).mp hx) ((WAYBEL_8.th26).mp hy))
    exact ⟨x ∪ y, hxyB, (YELLOW_1.th2 hx hxyB).mpr XBOOLE_1.th7,
      (YELLOW_1.th2 hy hxyB).mpr (fun _ hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)),
      fun z hz hxz hyz => (YELLOW_1.th2 hxyB hz).mpr (XBOOLE_1.th8 ((YELLOW_1.th2 hx hz).mp hxz) ((YELLOW_1.th2 hy hz).mp hyz))⟩

private theorem full_subrelstr_isPoset {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : YELLOW_0.isSubRelStr L S) (hSf : YELLOW_0.isFull L S) :
    ORDERS_2.isPoset S :=
  ⟨fun x hx => YELLOW_0.th60 hSf (hP.1 x (hS.1 x hx)) hx hx,
   fun x y z hx hy hz hxy hyz => YELLOW_0.th60 hSf
     (hP.2.1 x y z (hS.1 x hx) (hS.1 y hy) (hS.1 z hz) (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyz)) hx hz,
   fun x y hx hy hxy hyx => hP.2.2 x y (hS.1 x hx) (hS.1 y hy) (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyx)⟩

private theorem exSupOf_of_complete {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    YELLOW_0.exSupOf X L := by
  obtain ⟨a, ha, hub, hmin⟩ := hc X
  exact ⟨a, ha, hub, hmin, fun c hcC hcub hcmin => hP.2.2 c a hcC ha (hcmin a ha hub) (hmin c hcC hcub)⟩

/-- `WAYBEL15:12` (`Th12`) — `(inclusion f).:X = X` for `X ⊆ Image f`. -/
theorem th12 {_L1 L2 : RelStr.{u}} {f X : TarskiSet.{u}}
    (hX : X ⊆ (YELLOW_2.Image L2 f).carrier) :
    RELAT_1.image (WAYBEL_1.inclusion L2 f) X = X := by
  unfold WAYBEL_1.inclusion
  exact FUNCT_1.th92 hX

/-- `WAYBEL15:13` (`Th13`) — if `c : BoolePoset X → BoolePoset X` is idempotent and directed-sups-preserving, then `inclusion c` is directed-sups-preserving. -/
theorem th13 {X c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier)
    (hid : QUANTAL1.isIdempotent c)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c) :
    WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image (YELLOW_1.BoolePoset X) c)
      (YELLOW_1.BoolePoset X) (WAYBEL_1.inclusion (YELLOW_1.BoolePoset X) c) := by
  let B := YELLOW_1.BoolePoset X
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBP : ORDERS_2.isPoset B := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete X
  have hsub : YELLOW_0.isSubRelStr B (YELLOW_2.Image B c) :=
    subrelstr_isSubRelStr (FUNCT_2.functionOf_rng_sub hc)
  have hfull : YELLOW_0.isFull B (YELLOW_2.Image B c) := subrelstr_isFull B (RELAT_1.rng c)
  have hdomc : RELAT_1.dom c = B.carrier := FUNCT_2.functionOf_dom_eq hc hBne
  intro Y hY hYne hYdir hexY
  have hY9 : Y ⊆ B.carrier ∧ WAYBEL_0.isDirected B Y :=
    (YELLOW_2.th7 hsub).1 ⟨hY, hYdir⟩
  have hexB : YELLOW_0.exSupOf Y B := exSupOf_of_complete hBP hBC Y
  have hpres := hdsp Y hY9.1 hYne hY9.2 hexB
  have hsupB_mem : YELLOW_0.sup Y B ∈ B.carrier := (YELLOW_0.def9 hexB).1
  have hcsup_rng : FUNCT_1.apply c (YELLOW_0.sup Y B) ∈ RELAT_1.rng c :=
    (FUNCT_1.def3 hc.1.1.2).mpr ⟨YELLOW_0.sup Y B, hdomc.symm ▸ hsupB_mem, rfl⟩
  have himgY_eq : RELAT_1.image c Y = Y := YELLOW_2.th20 hBne hc hid hY
  have hsupB_img : YELLOW_0.sup Y B ∈ (YELLOW_2.Image B c).carrier := by
    change YELLOW_0.sup Y B ∈ RELAT_1.rng c
    rw [← himgY_eq, hpres.2]
    exact hcsup_rng
  have hsup_eq : YELLOW_0.sup Y (YELLOW_2.Image B c) = YELLOW_0.sup Y B := by
    have hdefB := YELLOW_0.def9 hexB
    have hdefI := YELLOW_0.def9 hexY
    apply hBP.2.2 _ _ (hsub.1 _ hdefI.1) hdefB.1
    · exact YELLOW_0.th59 hsub (hdefI.2.2.1 (YELLOW_0.sup Y B) hsupB_img
        (fun a haC haY => YELLOW_0.th60 hfull (hdefB.2.1 a (hsub.1 a haC) haY) haC hsupB_img))
    · exact hdefB.2.2.1 (YELLOW_0.sup Y (YELLOW_2.Image B c)) (hsub.1 _ hdefI.1)
        (fun a _ haY => YELLOW_0.th59 hsub (hdefI.2.1 a (hY a haY) haY))
  rw [@th12 B B c Y hY]
  refine ⟨hexB, ?_⟩
  rw [← hsup_eq]
  unfold WAYBEL_1.inclusion
  exact (FUNCT_1.th18 (YELLOW_0.def9 hexY).1).symm

/-- `WAYBEL15:Lm3` — if `L` is an inf- and directed-sup-preserving onto image of an algebraic lower-bounded lattice `A`, then `L` is isomorphic to `Image p` for a directed-sups-preserving projection `p` on `BoolePoset X` for some non-empty `X`. -/
theorem lm3 {L A : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (_hlbL : YELLOW_0.isLowerBounded L)
    (hAne : ¬ STRUCT_0.isEmpty A.toOneSorted)
    (hA : WAYBEL_0.isLATTICE A) (hlbA : YELLOW_0.isLowerBounded A)
    (hAalg : WAYBEL_8.isAlgebraic A)
    {g : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g A.carrier L.carrier)
    (hgo : FUNCT_2.isOnto g L.carrier)
    (hginfs : WAYBEL_0.isInfsPreserving A L g)
    (hgdsup : WAYBEL_0.isDirectedSupsPreserving A L g) :
    ∃ X p, X ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_2.isFunctionOf p (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
      WAYBEL_1.isProjection (YELLOW_1.BoolePoset X) p ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) p ∧
      WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) p) := by
  have hAC : LATTICE3.isCompletePoset A :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hA.2.2 hA.2.1 hlbA hAalg.2.1
  have hg_ua : WAYBEL_1.isUpperAdjoint A L g :=
    ((WAYBEL_1.th16 hAne hLne hA.2.2 hL.2.2 hAC hg).mp hginfs).2
  obtain ⟨d, hd, hgal⟩ := hg_ua
  have hgal8 := (WAYBEL_1.th8 hg hd).mp hgal
  let k := RELAT_1.comp g d
  have hk_fn : FUNCT_2.isFunctionOf k A.carrier A.carrier :=
    comp_isFunctionOf hLne hAne hg hd
  have hk_mono : ORDERS_3.isMonotone A A k := YELLOW_2.th12 hLne hg hd hgal8.1 hgal8.2.1
  have hk_ker : WAYBEL_1.isKernel A k :=
    WAYBEL_1.th41 hAne hA.2.2 hk_mono ⟨L, hLne, hL.2.2, g, d, hg, hd, hgal, rfl⟩
  have hd_sups : WAYBEL_0.isSupsPreserving L A d :=
    WAYBEL_1.th13 hAne hLne hA.2.2 hL.2.2 hd ⟨g, hg, hgal⟩
  have hd_dsup : WAYBEL_0.isDirectedSupsPreserving L A d :=
    fun X hX _ _ hex => hd_sups X hX hex
  have hk_dsup : WAYBEL_0.isDirectedSupsPreserving A A k :=
    th11 hAne hLne hAne hA.2.2 hL.2.2 hA.2.2 hg hd hgdsup hd_dsup
  obtain ⟨X, hXne, c, hc, hc_clo, hc_dsup, hAiso⟩ :=
    (WAYBEL13.th35 hAne hA hlbA).1 hAalg
  let B := YELLOW_1.BoolePoset X
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBP : ORDERS_2.isPoset B := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hImgc_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image B c).toOneSorted :=
    YELLOW_2.Image_nonempty hBne hBne hc
  have hImgc_sub : YELLOW_0.isSubRelStr B (YELLOW_2.Image B c) :=
    subrelstr_isSubRelStr (FUNCT_2.functionOf_rng_sub hc)
  have hImgc_full : YELLOW_0.isFull B (YELLOW_2.Image B c) := subrelstr_isFull B (RELAT_1.rng c)
  have hImgc_P : ORDERS_2.isPoset (YELLOW_2.Image B c) :=
    full_subrelstr_isPoset hBP hImgc_sub hImgc_full
  obtain ⟨f, hf, hfiso⟩ := hAiso
  let f1 := FUNCT_1.inv f
  have hf1 : FUNCT_2.isFunctionOf f1 (YELLOW_2.Image B c).carrier A.carrier :=
    (WAYBEL_0.th67 hAne hImgc_ne hf hfiso).1
  have hf1_iso : WAYBEL_0.isIsomorphic (YELLOW_2.Image B c) A f1 :=
    WAYBEL_0.th68 hAne hImgc_ne hf hfiso
  have hcorestr_c_fn : FUNCT_2.isFunctionOf (WAYBEL_1.corestr B c) B.carrier (YELLOW_2.Image B c).carrier :=
    WAYBEL_1.corestr_isFunctionOf hBne hBne hc
  have hinc_c_fn : FUNCT_2.isFunctionOf (WAYBEL_1.inclusion B c) (YELLOW_2.Image B c).carrier B.carrier :=
    WAYBEL_1.inclusion_isFunctionOf hBne hc
  -- In diagram order: p = corestr c ; f1 ; k ; f ; inclusion c
  let p := RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) f) (WAYBEL_1.inclusion B c)
  have hcf1 : FUNCT_2.isFunctionOf (RELAT_1.comp (WAYBEL_1.corestr B c) f1) B.carrier A.carrier :=
    comp_isFunctionOf hImgc_ne hAne hcorestr_c_fn hf1
  have hcf1k : FUNCT_2.isFunctionOf (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) B.carrier A.carrier :=
    comp_isFunctionOf hAne hAne hcf1 hk_fn
  have hcf1kf : FUNCT_2.isFunctionOf (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) f) B.carrier (YELLOW_2.Image B c).carrier :=
    comp_isFunctionOf hAne hImgc_ne hcf1k hf
  have hp_fn : FUNCT_2.isFunctionOf p B.carrier B.carrier :=
    comp_isFunctionOf hImgc_ne hBne hcf1kf hinc_c_fn
  -- Monotonicity of p
  have hcorestr_c_sups : WAYBEL_0.isSupsPreserving B (YELLOW_2.Image B c) (WAYBEL_1.corestr B c) :=
    (WAYBEL_1.th55 hBne hBP hc hc_clo).1
  have hcorestr_c_dsup : WAYBEL_0.isDirectedSupsPreserving B (YELLOW_2.Image B c) (WAYBEL_1.corestr B c) :=
    fun Y hY _ _ hex => hcorestr_c_sups Y hY hex
  have hcorestr_c_mono : ORDERS_3.isMonotone B (YELLOW_2.Image B c) (WAYBEL_1.corestr B c) := by
    intro x y hx hy hxy
    have hcx : FUNCT_1.apply (WAYBEL_1.corestr B c) x ∈ (YELLOW_2.Image B c).carrier :=
      FUNCT_2.th5 hcorestr_c_fn hImgc_ne hx
    have hcy : FUNCT_1.apply (WAYBEL_1.corestr B c) y ∈ (YELLOW_2.Image B c).carrier :=
      FUNCT_2.th5 hcorestr_c_fn hImgc_ne hy
    rw [WAYBEL_1.th30 hc.1.1.1] at hcx hcy ⊢
    exact YELLOW_0.th60 hImgc_full (hc_clo.1.2 x y hx hy hxy) hcx hcy
  have hinc_c_mono : ORDERS_3.isMonotone (YELLOW_2.Image B c) B (WAYBEL_1.inclusion B c) := by
    intro x y hx hy hxy
    unfold WAYBEL_1.inclusion
    rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
    exact YELLOW_0.th59 hImgc_sub hxy
  have hf_mono : ORDERS_3.isMonotone A (YELLOW_2.Image B c) f :=
    fun x y hx hy hxy => ((WAYBEL_0.th66 hAne hImgc_ne hf).mp hfiso).2.2 x y hx hy |>.mp hxy
  have hf1_mono : ORDERS_3.isMonotone (YELLOW_2.Image B c) A f1 :=
    fun x y hx hy hxy => ((WAYBEL_0.th66 hImgc_ne hAne hf1).mp hf1_iso).2.2 x y hx hy |>.mp hxy
  have hp_mono : ORDERS_3.isMonotone B B p :=
    YELLOW_2.th12 hImgc_ne hcf1kf hinc_c_fn
      (YELLOW_2.th12 hAne hcf1k hf
        (YELLOW_2.th12 hAne hcf1 hk_fn
          (YELLOW_2.th12 hImgc_ne hcorestr_c_fn hf1 hcorestr_c_mono hf1_mono)
          hk_mono)
        hf_mono)
      hinc_c_mono
  -- Idempotence of p: p ; p = p
  have hf_f1 : RELAT_1.comp f f1 = RELAT_1.id A.carrier := by
    have h66 := (WAYBEL_0.th66 hAne hImgc_ne hf).mp hfiso
    have hdomf : RELAT_1.dom f = A.carrier := FUNCT_2.functionOf_dom_eq hf hImgc_ne
    rw [← hdomf]
    exact (FUNCT_1.th39 hf.1.1 h66.1).1
  have hinc_cor : RELAT_1.comp (WAYBEL_1.inclusion B c) (WAYBEL_1.corestr B c) =
      RELAT_1.id (YELLOW_2.Image B c).carrier :=
    WAYBEL_1.th33 hBne hc hc_clo.1.1
  have hp_idem : QUANTAL1.isIdempotent p := by
    change RELAT_1.comp p p = p
    -- Check pointwise on B.carrier since both are functions B → B
    have hpp_fn : FUNCT_2.isFunctionOf (RELAT_1.comp p p) B.carrier B.carrier :=
      comp_isFunctionOf hBne hBne hp_fn hp_fn
    have hdom_pp : RELAT_1.dom (RELAT_1.comp p p) = B.carrier := FUNCT_2.functionOf_dom_eq hpp_fn hBne
    have hdom_p : RELAT_1.dom p = B.carrier := FUNCT_2.functionOf_dom_eq hp_fn hBne
    apply FUNCT_1.th2 hpp_fn.1.1 hp_fn.1.1 (hdom_pp.trans hdom_p.symm)
    intro x hxdom
    have hx : x ∈ B.carrier := hdom_pp ▸ hxdom
    have hpx_dom : x ∈ RELAT_1.dom p := hdom_p.symm ▸ hx
    have hcor_dom : x ∈ RELAT_1.dom (WAYBEL_1.corestr B c) :=
      (FUNCT_2.functionOf_dom_eq hcorestr_c_fn hImgc_ne).symm ▸ hx
    have hcf1_dom : x ∈ RELAT_1.dom (RELAT_1.comp (WAYBEL_1.corestr B c) f1) :=
      (FUNCT_2.functionOf_dom_eq hcf1 hAne).symm ▸ hx
    have hcf1k_dom : x ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) :=
      (FUNCT_2.functionOf_dom_eq hcf1k hAne).symm ▸ hx
    have hcf1kf_dom : x ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) f) :=
      (FUNCT_2.functionOf_dom_eq hcf1kf hImgc_ne).symm ▸ hx
    -- Evaluate apply p x = f (k (f1 (corestr c x)))
    have hp_eval : ∀ z, z ∈ B.carrier →
        FUNCT_1.apply p z = FUNCT_1.apply f (FUNCT_1.apply k (FUNCT_1.apply f1 (FUNCT_1.apply (WAYBEL_1.corestr B c) z))) := by
      intro z hz
      have hz1 : z ∈ RELAT_1.dom (WAYBEL_1.corestr B c) := (FUNCT_2.functionOf_dom_eq hcorestr_c_fn hImgc_ne).symm ▸ hz
      have hz2 : z ∈ RELAT_1.dom (RELAT_1.comp (WAYBEL_1.corestr B c) f1) := (FUNCT_2.functionOf_dom_eq hcf1 hAne).symm ▸ hz
      have hz3 : z ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) := (FUNCT_2.functionOf_dom_eq hcf1k hAne).symm ▸ hz
      have hz4 : z ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) f) := (FUNCT_2.functionOf_dom_eq hcf1kf hImgc_ne).symm ▸ hz
      have hval4_mem : FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) k) f) z ∈ (YELLOW_2.Image B c).carrier :=
        FUNCT_2.th5 hcf1kf hImgc_ne hz
      change FUNCT_1.apply (RELAT_1.comp _ (WAYBEL_1.inclusion B c)) z = _
      rw [FUNCT_1.th13 hcf1kf.1.1.2 hinc_c_fn.1.1.2 hz4]
      unfold WAYBEL_1.inclusion
      rw [FUNCT_1.th18 hval4_mem,
          FUNCT_1.th13 hcf1k.1.1.2 hf.1.1.2 hz3,
          FUNCT_1.th13 hcf1.1.1.2 hk_fn.1.1.2 hz2,
          FUNCT_1.th13 hcorestr_c_fn.1.1.2 hf1.1.1.2 hz1]
    have hpx_mem : FUNCT_1.apply p x ∈ B.carrier := FUNCT_2.th5 hp_fn hBne hx
    rw [FUNCT_1.th13 hp_fn.1.1.2 hp_fn.1.1.2 hpx_dom, hp_eval _ hpx_mem, hp_eval x hx]
    let a := FUNCT_1.apply f1 (FUNCT_1.apply (WAYBEL_1.corestr B c) x)
    have ha_mem : a ∈ A.carrier := FUNCT_2.th5 hf1 hAne (FUNCT_2.th5 hcorestr_c_fn hImgc_ne hx)
    have hka_mem : FUNCT_1.apply k a ∈ A.carrier := FUNCT_2.th5 hk_fn hAne ha_mem
    have hfka_img : FUNCT_1.apply f (FUNCT_1.apply k a) ∈ (YELLOW_2.Image B c).carrier :=
      FUNCT_2.th5 hf hImgc_ne hka_mem
    have hcor_fix : FUNCT_1.apply (WAYBEL_1.corestr B c) (FUNCT_1.apply f (FUNCT_1.apply k a)) =
        FUNCT_1.apply f (FUNCT_1.apply k a) := by
      have hinc_dom : FUNCT_1.apply f (FUNCT_1.apply k a) ∈ RELAT_1.dom (WAYBEL_1.inclusion B c) :=
        (FUNCT_2.functionOf_dom_eq hinc_c_fn hBne).symm ▸ hfka_img
      have h1 := FUNCT_1.th13 hinc_c_fn.1.1.2 hcorestr_c_fn.1.1.2 hinc_dom
      rw [hinc_cor, FUNCT_1.th18 hfka_img] at h1
      unfold WAYBEL_1.inclusion at h1
      rw [FUNCT_1.th18 hfka_img] at h1
      exact h1.symm
    have hf1f_ka : FUNCT_1.apply f1 (FUNCT_1.apply f (FUNCT_1.apply k a)) = FUNCT_1.apply k a := by
      have hdomf_ka : FUNCT_1.apply k a ∈ RELAT_1.dom f :=
        (FUNCT_2.functionOf_dom_eq hf hImgc_ne).symm ▸ hka_mem
      rw [← FUNCT_1.th13 hf.1.1.2 hf1.1.1.2 hdomf_ka, hf_f1, FUNCT_1.th18 hka_mem]
    have hkk_a : FUNCT_1.apply k (FUNCT_1.apply k a) = FUNCT_1.apply k a := by
      have hdomk_a : a ∈ RELAT_1.dom k := (FUNCT_2.functionOf_dom_eq hk_fn hAne).symm ▸ ha_mem
      rw [← FUNCT_1.th13 hk_fn.1.1.2 hk_fn.1.1.2 hdomk_a]
      change FUNCT_1.apply (RELAT_1.comp k k) a = FUNCT_1.apply k a
      rw [hk_ker.1.1]
    rw [hcor_fix, hf1f_ka, hkk_a]
  -- Directed-sups-preserving of p
  have hf_dsup : WAYBEL_0.isDirectedSupsPreserving A (YELLOW_2.Image B c) f :=
    fun Y hY _ _ hex => (WAYBEL13.th20 hAne hImgc_ne hA.2.2.2.2 hImgc_P.2.2 hf hfiso).2 Y hY hex
  have hf1_dsup : WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image B c) A f1 :=
    fun Y hY _ _ hex => (WAYBEL13.th20 hImgc_ne hAne hImgc_P.2.2 hA.2.2.2.2 hf1 hf1_iso).2 Y hY hex
  have hinc_dsup : WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image B c) B (WAYBEL_1.inclusion B c) :=
    th13 hc hc_clo.1.1 hc_dsup
  have hp_dsup : WAYBEL_0.isDirectedSupsPreserving B B p :=
    th11 hBne hImgc_ne hBne hBP hImgc_P hBP hcf1kf hinc_c_fn
      (th11 hBne hAne hImgc_ne hBP hA.2.2 hImgc_P hcf1k hf
        (th11 hBne hAne hAne hBP hA.2.2 hA.2.2 hcf1 hk_fn
          (th11 hBne hImgc_ne hAne hBP hImgc_P hA.2.2 hcorestr_c_fn hf1 hcorestr_c_dsup hf1_dsup)
          hk_dsup)
        hf_dsup)
      hinc_dsup
  -- L is isomorphic to Image p: [f1 ; g, d ; f] is Galois and f1 ; g is onto, so L ≅ Image (d ; f) = Image p
  have hf1_onto : FUNCT_2.isOnto f1 A.carrier :=
    ((WAYBEL_0.th66 hImgc_ne hAne hf1).mp hf1_iso).2.1
  have hcor_onto : FUNCT_2.isOnto (WAYBEL_1.corestr B c) (YELLOW_2.Image B c).carrier := by
    rw [WAYBEL_1.th30 hc.1.1.1]; rfl
  have hf1g_onto : FUNCT_2.isOnto (RELAT_1.comp f1 g) L.carrier :=
    lm1 hAne hLne hf1 hg hf1_onto hgo
  have hcf1g_onto : FUNCT_2.isOnto (RELAT_1.comp (WAYBEL_1.corestr B c) (RELAT_1.comp f1 g)) L.carrier :=
    lm1 hImgc_ne hLne hcorestr_c_fn (comp_isFunctionOf hAne hLne hf1 hg) hcor_onto hf1g_onto
  have hgal_f1f : WAYBEL_1.isGalois (YELLOW_2.Image B c) A (TARSKI.pair f1 f) :=
    (th6 hAne hImgc_ne hA.2.2 hImgc_P hf hf1 rfl hfiso).2
  have hgal_comp : WAYBEL_1.isGalois (YELLOW_2.Image B c) L (TARSKI.pair (RELAT_1.comp f1 g) (RELAT_1.comp d f)) :=
    th5 hImgc_ne hAne hLne hImgc_P hA.2.2 hL.2.2 hf1 hg hf hd hgal_f1f hgal
  have hL_iso_df : WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_2.Image B c) (RELAT_1.comp d f)) :=
    th4 hImgc_ne hLne hImgc_P hL.2.2 (comp_isFunctionOf hAne hLne hf1 hg) (comp_isFunctionOf hAne hImgc_ne hd hf) hf1g_onto hgal_comp
  -- Show Image (Image B c) (d ; f) = Image B p
  have hrng_eq : RELAT_1.rng (RELAT_1.comp d f) = RELAT_1.rng p := by
    have hdf_fn : FUNCT_2.isFunctionOf (RELAT_1.comp d f) L.carrier (YELLOW_2.Image B c).carrier :=
      comp_isFunctionOf hAne hImgc_ne hd hf
    have hdf_inc_eq : RELAT_1.comp (RELAT_1.comp d f) (WAYBEL_1.inclusion B c) = RELAT_1.comp d f := by
      have h1_fn := comp_isFunctionOf hImgc_ne hBne hdf_fn hinc_c_fn
      have hdom1 : RELAT_1.dom (RELAT_1.comp (RELAT_1.comp d f) (WAYBEL_1.inclusion B c)) = L.carrier :=
        FUNCT_2.functionOf_dom_eq h1_fn hBne
      have hdom2 : RELAT_1.dom (RELAT_1.comp d f) = L.carrier := FUNCT_2.functionOf_dom_eq hdf_fn hImgc_ne
      apply FUNCT_1.th2 h1_fn.1.1 hdf_fn.1.1 (hdom1.trans hdom2.symm)
      intro z hzdom
      have hz : z ∈ L.carrier := hdom1 ▸ hzdom
      have hzdf : z ∈ RELAT_1.dom (RELAT_1.comp d f) := hdom2.symm ▸ hz
      rw [FUNCT_1.th13 hdf_fn.1.1.2 hinc_c_fn.1.1.2 hzdf]
      unfold WAYBEL_1.inclusion
      exact FUNCT_1.th18 (FUNCT_2.th5 hdf_fn hImgc_ne hz)
    have hp_factor : p = RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) (RELAT_1.comp f1 g)) (RELAT_1.comp d f) := by
      rw [← hdf_inc_eq]
      change RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (WAYBEL_1.corestr B c) f1) (RELAT_1.comp g d)) f) (WAYBEL_1.inclusion B c) = _
      simp only [RELAT_1.th36]
    rw [hp_factor]
    have hdom_df : RELAT_1.dom (RELAT_1.comp d f) = L.carrier := FUNCT_2.functionOf_dom_eq hdf_fn hImgc_ne
    have hrng_cf1g : RELAT_1.rng (RELAT_1.comp (WAYBEL_1.corestr B c) (RELAT_1.comp f1 g)) = L.carrier := hcf1g_onto
    exact (RELAT_1.th28 (fun _ h => (hdom_df.trans hrng_cf1g.symm) ▸ h)).symm
  have hImg_eq : YELLOW_2.Image (YELLOW_2.Image B c) (RELAT_1.comp d f) = YELLOW_2.Image B p := by
    apply ORDERS_3.encodeRelStr_inj
    unfold ORDERS_3.encodeRelStr YELLOW_2.Image YELLOW_0.subrelstr
    dsimp only
    rw [hrng_eq]
    have hsub_rng : RELAT_1.rng p ⊆ RELAT_1.rng c := by
      rw [← hrng_eq]
      exact FUNCT_2.functionOf_rng_sub (comp_isFunctionOf hAne hImgc_ne hd hf)
    rw [WELLORD1.th22 hsub_rng B.InternalRel]
  rw [hImg_eq] at hL_iso_df
  exact ⟨X, p, hXne, hp_fn, ⟨hp_idem, hp_mono⟩, hp_dsup, hL_iso_df⟩

/-- `WAYBEL15:14` (`Th14`, Theorem 2.10) — the image of a directed-sups-preserving kernel on a continuous complete lattice is a continuous lattice. -/
theorem th14 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L p)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L p) :
    WAYBEL_0.isLATTICE (YELLOW_2.Image L p) ∧
    LATTICE3.isCompletePoset (YELLOW_2.Image L p) ∧
    WAYBEL_3.isContinuous (YELLOW_2.Image L p) := by
  have hImg_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image L p).toOneSorted :=
    YELLOW_2.Image_nonempty hLne hLne hp
  have hImg_sub : YELLOW_0.isSubRelStr L (YELLOW_2.Image L p) :=
    subrelstr_isSubRelStr (FUNCT_2.functionOf_rng_sub hp)
  have hImg_full : YELLOW_0.isFull L (YELLOW_2.Image L p) := subrelstr_isFull L (RELAT_1.rng p)
  have hImg_P : ORDERS_2.isPoset (YELLOW_2.Image L p) :=
    full_subrelstr_isPoset hL.2.2 hImg_sub hImg_full
  have hImg_C : LATTICE3.isCompletePoset (YELLOW_2.Image L p) :=
    WAYBEL_1.th54 hLne hL.2.2 hLC hp hker.1
  have hcor_fn : FUNCT_2.isFunctionOf (WAYBEL_1.corestr L p) L.carrier (YELLOW_2.Image L p).carrier :=
    WAYBEL_1.corestr_isFunctionOf hLne hLne hp
  have hcor_eq : WAYBEL_1.corestr L p = p := WAYBEL_1.th30 hp.1.1.1
  have hcor_onto : FUNCT_2.isOnto (WAYBEL_1.corestr L p) (YELLOW_2.Image L p).carrier := by
    rw [hcor_eq]; rfl
  have hcor_infs : WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L p) (WAYBEL_1.corestr L p) :=
    (WAYBEL_1.th56 hLne hL.2.2 hp hker).1
  have hsups_inh : YELLOW_0.isSupsInheriting L (YELLOW_2.Image L p) :=
    (WAYBEL_1.th53 hLne hL.2.2 hp).2 hker
  have hcor_dsup : WAYBEL_0.isDirectedSupsPreserving L (YELLOW_2.Image L p) (WAYBEL_1.corestr L p) := by
    intro X hX hXne hXdir hexX
    have hpres := hdsp X hX hXne hXdir hexX
    have hex_img_I : YELLOW_0.exSupOf (RELAT_1.image (WAYBEL_1.corestr L p) X) (YELLOW_2.Image L p) :=
      exSupOf_of_complete hImg_P hImg_C _
    refine ⟨hex_img_I, ?_⟩
    rw [hcor_eq]
    have hpx_sub : RELAT_1.image p X ⊆ (YELLOW_2.Image L p).carrier := fun y hy => by
      rcases (FUNCT_1.def6 hp.1.1.2).mp hy with ⟨x, hxdom, _, rfl⟩
      exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hxdom, rfl⟩
    have hex_px_L : YELLOW_0.exSupOf (RELAT_1.image p X) L := exSupOf_of_complete hL.2.2 hLC _
    have hsupL_mem : YELLOW_0.sup (RELAT_1.image p X) L ∈ (YELLOW_2.Image L p).carrier :=
      hsups_inh (RELAT_1.image p X) hpx_sub hex_px_L
    have hdefL := YELLOW_0.def9 hex_px_L
    have hdefI := YELLOW_0.def9 (hcor_eq ▸ hex_img_I)
    have hsup_eq : YELLOW_0.sup (RELAT_1.image p X) (YELLOW_2.Image L p) = YELLOW_0.sup (RELAT_1.image p X) L := by
      apply hL.2.2.2.2 _ _ (hImg_sub.1 _ hdefI.1) hdefL.1
      · exact YELLOW_0.th59 hImg_sub (hdefI.2.2.1 _ hsupL_mem
          (fun a haC haX => YELLOW_0.th60 hImg_full (hdefL.2.1 a (hImg_sub.1 a haC) haX) haC hsupL_mem))
      · exact hdefL.2.2.1 _ (hImg_sub.1 _ hdefI.1)
          (fun a _ haX => YELLOW_0.th59 hImg_sub (hdefI.2.1 a (hpx_sub a haX) haX))
    rw [hsup_eq, hpres.2]
  exact WAYBEL_5.thm27_iii hLne hL hLC hLcont hImg_ne hImg_P hcor_fn hcor_infs hcor_dsup hcor_onto

/-- `WAYBEL15:15` (`Th15`, Theorem 2.14) — the image of a directed-sups-preserving projection on a continuous complete lattice is a continuous lattice. -/
theorem th15 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    {p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p L.carrier L.carrier)
    (hproj : WAYBEL_1.isProjection L p)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L p) :
    WAYBEL_0.isLATTICE (YELLOW_2.Image L p) ∧
    LATTICE3.isCompletePoset (YELLOW_2.Image L p) ∧
    WAYBEL_3.isContinuous (YELLOW_2.Image L p) := by
  let Lk := AXIOMS.sep L.carrier (fun k => ORDERS_2.le L (FUNCT_1.apply p k) k)
  let SLk := YELLOW_0.subrelstr L Lk
  have hLk_sub : Lk ⊆ L.carrier := fun _ hk => ((AXIOMS.sep_iff _ _ _).mp hk).1
  have hLk_ne : Lk ≠ (∅ : TarskiSet.{u}) := ((WAYBEL_1.th43 hLne hL.2.2 hp hproj).2).2
  have hSLk_sub : YELLOW_0.isSubRelStr L SLk := subrelstr_isSubRelStr hLk_sub
  have hSLk_full : YELLOW_0.isFull L SLk := subrelstr_isFull L Lk
  have hSLk_infs : YELLOW_0.isInfsInheriting L SLk :=
    WAYBEL_1.th50 hLne hL.2.2 hp hproj.2 rfl
  have hSLk_dsup : WAYBEL_0.isDirectedSupsInheriting L SLk :=
    ((WAYBEL_1.th52 hLne hL.2.2 hp hproj rfl).2 hdsp).1
  have hSLk_res := WAYBEL_5.thm27_ii hLne hL hLC hLcont ⟨hSLk_sub, hSLk_full, hLk_ne, hSLk_infs, hSLk_dsup⟩
  let pk := RELAT_1.restrict p Lk
  have hpk_fn : FUNCT_2.isFunctionOf pk SLk.carrier SLk.carrier :=
    WAYBEL_1.th46 hLne hL.2.2 hp hproj rfl
  have hpk_ker : WAYBEL_1.isKernel SLk pk :=
    WAYBEL_1.th48 hLne hL.2.2 hp hproj rfl
  have hpk_dsup : WAYBEL_0.isDirectedSupsPreserving SLk SLk pk := by
    intro X hX hXne hXdir hexX
    have hX9 : X ⊆ L.carrier ∧ WAYBEL_0.isDirected L X := (YELLOW_2.th7 hSLk_sub).1 ⟨hX, hXdir⟩
    have hexL : YELLOW_0.exSupOf X L := exSupOf_of_complete hL.2.2 hLC X
    have hpres := hdsp X hX9.1 hXne hX9.2 hexL
    have himg_eq : RELAT_1.image pk X = RELAT_1.image p X := RELAT_1.th129 hX
    have hex_pk : YELLOW_0.exSupOf (RELAT_1.image pk X) SLk :=
      exSupOf_of_complete hSLk_res.1.2.2 hSLk_res.2.1 _
    refine ⟨hex_pk, ?_⟩
    have hsupX_eq : YELLOW_0.sup X SLk = YELLOW_0.sup X L :=
      (WAYBEL_0.th7 hL.2.2.2.1 hSLk_sub hSLk_full hSLk_dsup hX hXdir hXne hexL).2
    have hpkX_sub : RELAT_1.image pk X ⊆ SLk.carrier := fun y hy => by
      rcases (FUNCT_1.def6 hpk_fn.1.1.2).mp hy with ⟨x, hxdom, _, rfl⟩
      exact FUNCT_2.th5 hpk_fn hLk_ne ((FUNCT_2.functionOf_dom_eq hpk_fn hLk_ne) ▸ hxdom)
    have hpkX_ne : RELAT_1.image pk X ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
      have hxdom : x ∈ RELAT_1.dom pk := (FUNCT_2.functionOf_dom_eq hpk_fn hLk_ne).symm ▸ hX x hx
      exact ne_empty_of_mem ((FUNCT_1.def6 hpk_fn.1.1.2).mpr ⟨x, hxdom, hx, rfl⟩)
    have hpkX_dir : WAYBEL_0.isDirected SLk (RELAT_1.image pk X) :=
      YELLOW_2.th15 (show ¬ STRUCT_0.isEmpty SLk.toOneSorted from hLk_ne) hpk_fn hX hXdir hpk_ker.1.2
    have hex_pX_L : YELLOW_0.exSupOf (RELAT_1.image pk X) L := exSupOf_of_complete hL.2.2 hLC _
    have hsup_pkX_eq : YELLOW_0.sup (RELAT_1.image pk X) SLk = YELLOW_0.sup (RELAT_1.image pk X) L :=
      (WAYBEL_0.th7 hL.2.2.2.1 hSLk_sub hSLk_full hSLk_dsup hpkX_sub hpkX_dir hpkX_ne hex_pX_L).2
    have hsupX_mem : YELLOW_0.sup X SLk ∈ Lk := (YELLOW_0.def9 hexX).1
    have hsupX_dom : YELLOW_0.sup X SLk ∈ RELAT_1.dom pk :=
      (FUNCT_2.functionOf_dom_eq hpk_fn hLk_ne).symm ▸ hsupX_mem
    rw [hsup_pkX_eq, himg_eq, hpres.2, ← hsupX_eq]
    exact (FUNCT_1.th47 hp.1.1.2 hsupX_dom).symm
  have hrng_eq : RELAT_1.rng pk = RELAT_1.rng p :=
    (WAYBEL_1.th44 hLne hL.2.2 hp hproj).2
  have hImg_eq : YELLOW_2.Image SLk pk = YELLOW_2.Image L p := by
    apply ORDERS_3.encodeRelStr_inj
    unfold ORDERS_3.encodeRelStr YELLOW_2.Image YELLOW_0.subrelstr
    dsimp only
    rw [hrng_eq]
    have hrng_sub : RELAT_1.rng p ⊆ Lk := by
      rw [← hrng_eq]
      exact FUNCT_2.functionOf_rng_sub hpk_fn
    dsimp only [SLk, YELLOW_0.subrelstr]
    rw [WELLORD1.th22 hrng_sub L.InternalRel]
  rw [← hImg_eq]
  exact th14 (show ¬ STRUCT_0.isEmpty SLk.toOneSorted from hLk_ne) hSLk_res.1 hSLk_res.2.1 hSLk_res.2.2 hpk_fn hpk_ker hpk_dsup

/-- `WAYBEL15:Lm4` — if `L` is isomorphic to `Image p` for a directed-sups-preserving projection `p` on `BoolePoset X`, then `L` is continuous. -/
theorem lm4 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hL : WAYBEL_0.isLATTICE L)
    {X p : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier)
    (hproj : WAYBEL_1.isProjection (YELLOW_1.BoolePoset X) p)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) p)
    (hiso : WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) p)) :
    WAYBEL_3.isContinuous L := by
  let B := YELLOW_1.BoolePoset X
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBL : WAYBEL_0.isLATTICE B := BoolePoset_isLATTICE X
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete X
  have hBcont : WAYBEL_3.isContinuous B := WAYBEL_8.algebraic_isContinuous hBL (WAYBEL_8.th31 X)
  have hImg_res := th15 hBne hBL hBC hBcont hp hproj hdsp
  have hImg_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image B p).toOneSorted :=
    YELLOW_2.Image_nonempty hBne hBne hp
  exact th9 hImg_ne hLne hImg_res.1.2.2 hL.2.2 (WAYBEL_1.th6 hLne hImg_ne hiso) hImg_res.2.2

/-- `WAYBEL15:16` (`Th16`, Theorem 4.16 (1) ↔ (2)) — a lower-bounded lattice `L` is continuous iff it is the inf- and directed-sup-preserving onto image of an arithmetic lower-bounded lattice. -/
theorem th16 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_3.isContinuous L ↔
      ∃ A g,
        ¬ STRUCT_0.isEmpty A.toOneSorted ∧
        WAYBEL_0.isLATTICE A ∧ YELLOW_0.isLowerBounded A ∧ WAYBEL_8.isArithmetic A ∧
        FUNCT_2.isFunctionOf g A.carrier L.carrier ∧
        FUNCT_2.isOnto g L.carrier ∧
        WAYBEL_0.isInfsPreserving A L g ∧
        WAYBEL_0.isDirectedSupsPreserving A L g := by
  constructor
  · exact lm2 hLne hL hlb
  · rintro ⟨A, g, hAne, hAL, hAlb, hAarith, hg, hgo, hginfs, hgdsup⟩
    obtain ⟨X, p, _, hp, hproj, hdsp, hiso⟩ :=
      lm3 hLne hL hlb hAne hAL hAlb hAarith.1 hg hgo hginfs hgdsup
    exact lm4 hLne hL hp hproj hdsp hiso

/-- `WAYBEL15:17` (`Th17`, Theorem 4.16 (1) ↔ (3)) — a lower-bounded lattice `L` is continuous iff it is the inf- and directed-sup-preserving onto image of an algebraic lower-bounded lattice. -/
theorem th17 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_3.isContinuous L ↔
      ∃ A g,
        ¬ STRUCT_0.isEmpty A.toOneSorted ∧
        WAYBEL_0.isLATTICE A ∧ YELLOW_0.isLowerBounded A ∧ WAYBEL_8.isAlgebraic A ∧
        FUNCT_2.isFunctionOf g A.carrier L.carrier ∧
        FUNCT_2.isOnto g L.carrier ∧
        WAYBEL_0.isInfsPreserving A L g ∧
        WAYBEL_0.isDirectedSupsPreserving A L g := by
  constructor
  · intro hcont
    obtain ⟨A, g, hAne, hAL, hAlb, hAarith, hg, hgo, hginfs, hgdsup⟩ := lm2 hLne hL hlb hcont
    exact ⟨A, g, hAne, hAL, hAlb, hAarith.1, hg, hgo, hginfs, hgdsup⟩
  · rintro ⟨A, g, hAne, hAL, hAlb, hAalg, hg, hgo, hginfs, hgdsup⟩
    obtain ⟨X, p, _, hp, hproj, hdsp, hiso⟩ :=
      lm3 hLne hL hlb hAne hAL hAlb hAalg hg hgo hginfs hgdsup
    exact lm4 hLne hL hp hproj hdsp hiso

/-- `WAYBEL15:18` (`Th18`, Theorem 4.16 (1) ↔ (4)) — a lower-bounded lattice `L` is continuous iff it is isomorphic to the image of a directed-sups-preserving projection on `BoolePoset X`. -/
theorem th18 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    (WAYBEL_3.isContinuous L →
      ∃ X p, X ≠ (∅ : TarskiSet.{u}) ∧
        FUNCT_2.isFunctionOf p (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
        WAYBEL_1.isProjection (YELLOW_1.BoolePoset X) p ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) p ∧
        WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) p)) ∧
    ((∃ X p,
        FUNCT_2.isFunctionOf p (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
        WAYBEL_1.isProjection (YELLOW_1.BoolePoset X) p ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) p ∧
        WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) p)) →
      WAYBEL_3.isContinuous L) := by
  constructor
  · intro hcont
    obtain ⟨A, g, hAne, hAL, hAlb, hAarith, hg, hgo, hginfs, hgdsup⟩ := lm2 hLne hL hlb hcont
    exact lm3 hLne hL hlb hAne hAL hAlb hAarith.1 hg hgo hginfs hgdsup
  · rintro ⟨X, p, hp, hproj, hdsp, hiso⟩
    exact lm4 hLne hL hp hproj hdsp hiso


-- =========================================================================
-- Section 3: Atoms Elements (Th19–Th26, Def1–Def2, atom_isCoPrime, Lm5–Lm6)
-- =========================================================================

/-- `WAYBEL15:19` (`Th19`) — `x ∈ PRIME (L opp) ↔ x is co-prime`. -/
theorem th19 {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ WAYBEL_6.PRIME (YELLOW_7.opp L) ↔ WAYBEL_6.isCoPrime L x := by
  have hxopp : x ∈ (YELLOW_7.opp L).carrier := hx
  rw [WAYBEL_6.mem_PRIME]
  exact ⟨fun h => h.2, fun h => ⟨hxopp, h⟩⟩

/-- `WAYBEL15:def 1` (`Def1`) — an element `a` is an atom if `Bottom L < a` and no `b` lies strictly between `Bottom L` and `a`. -/
def isAtom (L : RelStr.{u}) (a : TarskiSet.{u}) : Prop :=
  ORDERS_2.lt L (YELLOW_0.Bottom L) a ∧
    ∀ b, b ∈ L.carrier → ORDERS_2.lt L (YELLOW_0.Bottom L) b → ORDERS_2.le L b a → b = a

/-- `WAYBEL15:def 2` (`Def2`) — `ATOM L` is the set of all atoms of `L`. -/
noncomputable def ATOM (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => isAtom L x)

theorem ATOM_sub (L : RelStr.{u}) : ATOM L ⊆ L.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem mem_ATOM {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ ATOM L ↔ isAtom L x := by
  unfold ATOM
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- `WAYBEL15:20` (`Th20`) — in a Boolean lattice, `a` is an atom iff `a` is co-prime and `a ≠ Bottom L`. -/
theorem th20 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    isAtom L a ↔ WAYBEL_6.isCoPrime L a ∧ a ≠ YELLOW_0.Bottom L := by
  have hL : WAYBEL_0.isLATTICE L := hB.1
  have hP : ORDERS_2.isPoset L := hL.2.2
  have hlb : YELLOW_0.isLowerBounded L := hB.2.1.1
  have hub : YELLOW_0.isUpperBounded L := hB.2.1.2
  have hdist : WAYBEL_1.isDistributive L := hB.2.2.1
  have hcomp : WAYBEL_1.isComplemented L := hB.2.2.2
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
  constructor
  · intro hat
    refine ⟨?_, fun h => hat.1.2 h.symm⟩
    rw [WAYBEL14.th14 hP hL.2.1 ha]
    intro x y hx hy hle
    by_cases hax : ORDERS_2.le L a x
    · exact Or.inl hax
    · right
      have hmx_mem : LATTICE3.posetMeet L a x ∈ L.carrier := (LATTICE3.posetMeet_spec hL.1 ha hx).1
      have hmx_le_a : ORDERS_2.le L (LATTICE3.posetMeet L a x) a := (LATTICE3.posetMeet_spec hL.1 ha hx).2.1
      have hmx_ne_a : LATTICE3.posetMeet L a x ≠ a := fun heq =>
        hax ((YELLOW_0.th25 hP.2.2 hP.1 hL.1 ha hx).mp heq.symm)
      have hmx_eq_bot : LATTICE3.posetMeet L a x = YELLOW_0.Bottom L := by
        apply Classical.byContradiction; intro hne
        have hlt : ORDERS_2.lt L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L a x) :=
          ⟨YELLOW_0.th44 hlb hP.2.2 hmx_mem, fun heq => hne heq.symm⟩
        exact hmx_ne_a (hat.2 _ hmx_mem hlt hmx_le_a)
      have hmy_mem : LATTICE3.posetMeet L a y ∈ L.carrier := (LATTICE3.posetMeet_spec hL.1 ha hy).1
      have hxy_mem : LATTICE3.posetJoin L x y ∈ L.carrier := (LATTICE3.posetJoin_spec hL.2.1 hx hy).1
      have ha_eq : a = LATTICE3.posetMeet L a y := by
        calc a = LATTICE3.posetMeet L a (LATTICE3.posetJoin L x y) :=
              (YELLOW_0.th25 hP.2.2 hP.1 hL.1 ha hxy_mem).mpr hle
          _ = LATTICE3.posetJoin L (LATTICE3.posetMeet L a x) (LATTICE3.posetMeet L a y) :=
              hdist a x y ha hx hy
          _ = LATTICE3.posetJoin L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L a y) := by rw [hmx_eq_bot]
          _ = LATTICE3.posetMeet L a y := by
              exact (WAYBEL_1.th3 hlb hP.2.2 hmy_mem).2 hL.2.1 hP.1 hP.2.1
      exact (YELLOW_0.th25 hP.2.2 hP.1 hL.1 ha hy).mp ha_eq
  · rintro ⟨hcp, hne⟩
    refine ⟨⟨YELLOW_0.th44 hlb hP.2.2 ha, fun heq => hne heq.symm⟩, ?_⟩
    intro b hb hlt hba
    obtain ⟨c, hc, hcb⟩ := hcomp b hb
    have hbc_bot : LATTICE3.posetMeet L b c = YELLOW_0.Bottom L := hcb.2
    have hbc_top : LATTICE3.posetJoin L b c = YELLOW_0.Top L := hcb.1
    have hnot_ac : ¬ ORDERS_2.le L a c := by
      intro hac
      have hbc : ORDERS_2.le L b c := hP.2.1 b a c hb ha hc hba hac
      have hmbc : LATTICE3.posetMeet L b c = b := ((YELLOW_0.th25 hP.2.2 hP.1 hL.1 hb hc).mpr hbc).symm
      exact hlt.2 (hbc_bot.symm.trans hmbc)
    have ha_le_join : ORDERS_2.le L a (LATTICE3.posetJoin L b c) := by
      rw [hbc_top]
      exact YELLOW_0.th45 hub hP.2.2 ha
    have hab : ORDERS_2.le L a b := by
      rcases ((WAYBEL14.th14 hP hL.2.1 ha).mp hcp b c hb hc ha_le_join) with h | h
      · exact h
      · exact (hnot_ac h).elim
    exact hP.2.2 b a hb ha hba hab

/-- Cluster registration: in a Boolean lattice, every atom is co-prime. -/
theorem atom_isCoPrime {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) (hat : isAtom L a) :
    WAYBEL_6.isCoPrime L a :=
  ((th20 hB ha).mp hat).1

/-- `WAYBEL15:21` (`Th21`) — in a Boolean lattice, `ATOM L = PRIME (L opp)  {Bottom L}`. -/
theorem th21 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L) :
    ATOM L = (WAYBEL_6.PRIME (YELLOW_7.opp L)) \ (TARSKI.singleton (YELLOW_0.Bottom L)) := by
  apply TARSKI.extensionality
  intro x
  rw [XBOOLE_0.def5, TARSKI.def1]
  constructor
  · intro hx
    have hxC : x ∈ L.carrier := ATOM_sub L x hx
    have hat : isAtom L x := (mem_ATOM hxC).mp hx
    have h20 := (th20 hB hxC).mp hat
    exact ⟨(th19 hxC).mpr h20.1, h20.2⟩
  · rintro ⟨hxp, hxne⟩
    have hxC : x ∈ L.carrier := WAYBEL_6.PRIME_sub (YELLOW_7.opp L) x hxp
    have hcp : WAYBEL_6.isCoPrime L x := (th19 hxC).mp hxp
    exact (mem_ATOM hxC).mpr ((th20 hB hxC).mpr ⟨hcp, hxne⟩)

/-- `WAYBEL15:22` (`Th22`) — in a Boolean lattice, for an atom `a`, `a ≤ x ↔ ¬(a ≤ 'not' x)`. -/
theorem th22 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L)
    {x a : TarskiSet.{u}} (hx : x ∈ L.carrier) (ha : a ∈ L.carrier) (hat : isAtom L a) :
    ORDERS_2.le L a x ↔ ¬ ORDERS_2.le L a (WAYBEL_1.neg L x) := by
  have hL : WAYBEL_0.isLATTICE L := hB.1
  have hP : ORDERS_2.isPoset L := hL.2.2
  have hlb : YELLOW_0.isLowerBounded L := hB.2.1.1
  have hub : YELLOW_0.isUpperBounded L := hB.2.1.2
  have hnx : WAYBEL_1.neg L x ∈ L.carrier :=
    WAYBEL_1.neg_mem (WAYBEL_1.Boolean_isHeyting hB) hlb hx
  have h34 := YELLOW_5.th34 hB hx
  constructor
  · intro hax hanx
    have hbot_eq : a = YELLOW_0.Bottom L := by
      have ha_join_bot : LATTICE3.posetJoin L a (YELLOW_0.Bottom L) = a := by
        have hbot : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
        have hJ := LATTICE3.posetJoin_spec hL.2.1 ha hbot
        exact hP.2.2 _ _ hJ.1 ha (hJ.2.2.2 a ha (hP.1 a ha) (YELLOW_0.th44 hlb hP.2.2 ha)) hJ.2.1
      calc a = LATTICE3.posetJoin L a (YELLOW_0.Bottom L) := ha_join_bot.symm
        _ = LATTICE3.posetJoin L a (LATTICE3.posetMeet L x (WAYBEL_1.neg L x)) := by rw [h34.1]
        _ = LATTICE3.posetMeet L (LATTICE3.posetJoin L a x) (LATTICE3.posetJoin L a (WAYBEL_1.neg L x)) :=
            ((WAYBEL_1.th5 hL).mp hB.2.2.1 a x (WAYBEL_1.neg L x) ha hx hnx)
        _ = LATTICE3.posetMeet L x (LATTICE3.posetJoin L a (WAYBEL_1.neg L x)) := by
            have hax_eq : LATTICE3.posetJoin L a x = x := by
              have hJ := LATTICE3.posetJoin_spec hL.2.1 ha hx
              exact hP.2.2 _ _ hJ.1 hx (hJ.2.2.2 x hx hax (hP.1 x hx)) hJ.2.2.1
            rw [hax_eq]
        _ = LATTICE3.posetMeet L x (WAYBEL_1.neg L x) := by
            have hanx_eq : LATTICE3.posetJoin L a (WAYBEL_1.neg L x) = WAYBEL_1.neg L x := by
              have hJ := LATTICE3.posetJoin_spec hL.2.1 ha hnx
              exact hP.2.2 _ _ hJ.1 hnx (hJ.2.2.2 _ hnx hanx (hP.1 _ hnx)) hJ.2.2.1
            rw [hanx_eq]
        _ = YELLOW_0.Bottom L := h34.1
    exact ((th20 hB ha).mp hat).2 hbot_eq
  · intro hnot
    have htop_le : ORDERS_2.le L a (LATTICE3.posetJoin L x (WAYBEL_1.neg L x)) := by
      rw [h34.2]
      exact YELLOW_0.th45 hub hP.2.2 ha
    have hcp : WAYBEL_6.isCoPrime L a := atom_isCoPrime hB ha hat
    rcases ((WAYBEL14.th14 hP hL.2.1 ha).mp hcp x (WAYBEL_1.neg L x) hx hnx htop_le) with h | h
    · exact h
    · exact (hnot h).elim

/-- `WAYBEL15:23` (`Th23`) — infinite distributivity in a complete Boolean lattice. -/
theorem th23 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L)
    {X x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup X L) =
      YELLOW_0.sup (AXIOMS.sep L.carrier (fun z => ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet L x y)) L := by
  have hH : WAYBEL_1.isHeyting L := WAYBEL_1.Boolean_isHeyting hB
  exact (WAYBEL_1.th64 hLne hB.1.2.2 hC).mp hH.2 X x hX hx

/-- `WAYBEL15:24` (`Th24`) — distinct atoms have meet equal to `Bottom L`. -/
theorem th24 {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (hwi : LATTICE3.withInfima L)
    (hanti : ORDERS_2.isAntisymmetric L) (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hatx : isAtom L x) (haty : isAtom L y) (hne : x ≠ y) :
    LATTICE3.posetMeet L x y = YELLOW_0.Bottom L := by
  apply Classical.byContradiction; intro hmne
  have hm_spec := LATTICE3.posetMeet_spec hwi hx hy
  have hlt : ORDERS_2.lt L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L x y) :=
    ⟨YELLOW_0.th44 hlb hanti hm_spec.1, fun heq => hmne heq.symm⟩
  have h1 : LATTICE3.posetMeet L x y = x := hatx.2 _ hm_spec.1 hlt hm_spec.2.1
  have h2 : LATTICE3.posetMeet L x y = y := haty.2 _ hm_spec.1 hlt hm_spec.2.2.1
  exact hne (h1.symm.trans h2)

/-- `WAYBEL15:25` (`Th25`) — in a complete Boolean lattice, for `A ⊆ ATOM L`, `x ∈ A ↔ isAtom L x ∧ x ≤ sup A`. -/
theorem th25 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L)
    {x A : TarskiSet.{u}} (hx : x ∈ L.carrier) (hA : A ⊆ ATOM L) :
    x ∈ A ↔ isAtom L x ∧ ORDERS_2.le L x (YELLOW_0.sup A L) := by
  have hP : ORDERS_2.isPoset L := hB.1.2.2
  have hA_sub : A ⊆ L.carrier := XBOOLE_1.th1 hA (ATOM_sub L)
  have hexA : YELLOW_0.exSupOf A L := exSupOf_of_complete hP hC A
  constructor
  · intro hxA
    exact ⟨(mem_ATOM hx).mp (hA x hxA), (YELLOW_0.def9 hexA).2.1 x hx hxA⟩
  · rintro ⟨hatx, hle⟩
    apply Classical.byContradiction; intro hnotA
    let S := AXIOMS.sep L.carrier (fun z => ∃ y, y ∈ L.carrier ∧ y ∈ A ∧ z = LATTICE3.posetMeet L x y)
    have hbot : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hB.2.1.1 hP.2.2).1).1
    have hS_le_bot : LATTICE3.isSetLEThan L S (YELLOW_0.Bottom L) := by
      intro b _ hbS
      rcases ((AXIOMS.sep_iff _ _ _).mp hbS).2 with ⟨y, hyC, hyA, rfl⟩
      have haty : isAtom L y := (mem_ATOM hyC).mp (hA y hyA)
      have hxy_ne : x ≠ y := fun heq => hnotA (heq ▸ hyA)
      rw [th24 hB.2.1.1 hB.1.1 hP.2.2 hLne hx hyC hatx haty hxy_ne]
      exact hP.1 _ hbot
    have hexS : YELLOW_0.exSupOf S L := exSupOf_of_complete hP hC S
    have hsupS_le_bot : ORDERS_2.le L (YELLOW_0.sup S L) (YELLOW_0.Bottom L) :=
      (YELLOW_0.def9 hexS).2.2.1 (YELLOW_0.Bottom L) hbot hS_le_bot
    have hsupA_mem : YELLOW_0.sup A L ∈ L.carrier := (YELLOW_0.def9 hexA).1
    have hx_eq_supS : x = YELLOW_0.sup S L := by
      calc x = LATTICE3.posetMeet L x (YELLOW_0.sup A L) :=
            (YELLOW_0.th25 hP.2.2 hP.1 hB.1.1 hx hsupA_mem).mpr hle
        _ = YELLOW_0.sup S L := th23 hLne hB hC hA_sub hx
    have hx_le_bot : ORDERS_2.le L x (YELLOW_0.Bottom L) := hx_eq_supS.symm ▸ hsupS_le_bot
    exact ((th20 hB hx).mp hatx).2 (YELLOW_5.th19 hP.2.2 hB.2.1.1 hx hx_le_bot)

/-- `WAYBEL15:26` (`Th26`) — in a complete Boolean lattice, for `X, Y ⊆ ATOM L`, `X ⊆ Y ↔ sup X ≤ sup Y`. -/
theorem th26 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L)
    {X Y : TarskiSet.{u}} (hX : X ⊆ ATOM L) (hY : Y ⊆ ATOM L) :
    X ⊆ Y ↔ ORDERS_2.le L (YELLOW_0.sup X L) (YELLOW_0.sup Y L) := by
  have hP : ORDERS_2.isPoset L := hB.1.2.2
  have hexX : YELLOW_0.exSupOf X L := exSupOf_of_complete hP hC X
  have hexY : YELLOW_0.exSupOf Y L := exSupOf_of_complete hP hC Y
  constructor
  · intro hXY
    exact YELLOW_0.th34 hXY hexX hexY
  · intro hle z hz
    have hzC : z ∈ L.carrier := ATOM_sub L z (hX z hz)
    have hsupX_mem : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 hexX).1
    have hsupY_mem : YELLOW_0.sup Y L ∈ L.carrier := (YELLOW_0.def9 hexY).1
    have hz_le_X : ORDERS_2.le L z (YELLOW_0.sup X L) := (YELLOW_0.def9 hexX).2.1 z hzC hz
    have hz_le_Y : ORDERS_2.le L z (YELLOW_0.sup Y L) := hP.2.1 z _ _ hzC hsupX_mem hsupY_mem hz_le_X hle
    exact (th25 hLne hB hC hzC hY).mpr ⟨(mem_ATOM hzC).mp (hX z hz), hz_le_Y⟩

/-- `WAYBEL15:Lm5` — every completely-distributive complete Boolean lattice is atomic (every element is the sup of a set of atoms). -/
theorem lm5 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L)
    (hcd : WAYBEL_5.isCompletelyDistributive L) :
    LATTICE3.isCompletePoset L ∧
    ∀ x, x ∈ L.carrier → ∃ X, X ⊆ ATOM L ∧ x = YELLOW_0.sup X L := by
  refine ⟨hC, fun x hx => ?_⟩
  have hP : ORDERS_2.isPoset L := hB.1.2.2
  have h38 := ((WAYBEL_6.th38 hLne hB.1 hC).mp hcd).2 x hx
  obtain ⟨X1, hX1_sub, hx_eq, hX1_cp⟩ := h38
  let X := X1 \ (TARSKI.singleton (YELLOW_0.Bottom L))
  have hX_sub_ATOM : X ⊆ ATOM L := fun z hz => by
    have hz' := (XBOOLE_0.def5 _ _ _).mp hz
    have hzC : z ∈ L.carrier := hX1_sub z hz'.1
    have hzne : z ≠ YELLOW_0.Bottom L := fun h => hz'.2 ((TARSKI.def1 _ _).mpr h)
    exact (mem_ATOM hzC).mpr ((th20 hB hzC).mpr ⟨hX1_cp z hz'.1, hzne⟩)
  have hexX1 : YELLOW_0.exSupOf X1 L := exSupOf_of_complete hP hC X1
  have hexX : YELLOW_0.exSupOf X L := exSupOf_of_complete hP hC X
  have hdefX1 := YELLOW_0.def9 hexX1
  have hdefX := YELLOW_0.def9 hexX
  have hx_ub : LATTICE3.isSetLEThan L X x := fun c hc hcX =>
    hx_eq.symm ▸ hdefX1.2.1 c hc ((XBOOLE_0.def5 _ _ _).mp hcX).1
  have hx_min : ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L x b := by
    intro b hb hXb
    have hX1b : LATTICE3.isSetLEThan L X1 b := fun c hc hcX1 => by
      by_cases hcb : c = YELLOW_0.Bottom L
      · rw [hcb]; exact YELLOW_0.th44 hB.2.1.1 hP.2.2 hb
      · exact hXb c hc ((XBOOLE_0.def5 _ _ _).mpr ⟨hcX1, fun h => hcb ((TARSKI.def1 _ _).mp h)⟩)
    exact hx_eq.symm ▸ hdefX1.2.2.1 b hb hX1b
  exact ⟨X, hX_sub_ATOM, hdefX.2.2.2 x hx hx_ub hx_min⟩

/-- `WAYBEL15:Lm6` — every complete atomic Boolean lattice is isomorphic to `BoolePoset (ATOM L)`. -/
theorem lm6 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L)
    (hatomic : ∀ x, x ∈ L.carrier → ∃ X, X ⊆ ATOM L ∧ x = YELLOW_0.sup X L) :
    ∃ Y, WAYBEL_1.areIsomorphic L (YELLOW_1.BoolePoset Y) := by
  let Y := ATOM L
  let B := YELLOW_1.BoolePoset Y
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset Y).1
  have hP : ORDERS_2.isPoset L := hB.1.2.2
  let f := AXIOMS.sep (ZFMISC_1.product B.carrier L.carrier)
    (fun p => ∃ z, z ∈ B.carrier ∧ p = TARSKI.pair z (YELLOW_0.sup z L))
  have hf_rel : RELAT_1.isRelation f := fun p hp => by
    rcases (ZFMISC_1.def2 _ _ _).mp ((AXIOMS.sep_iff _ _ _).mp hp).1 with ⟨a, b, _, _, rfl⟩
    exact ⟨a, b, rfl⟩
  have hf_fl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨z1, _, heq1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨z2, _, heq2⟩
    have hp1 := XTUPLE_0.th1 heq1
    have hp2 := XTUPLE_0.th1 heq2
    rw [hp1.2, hp2.2, ← hp1.1, hp2.1]
  have hf_dom : RELAT_1.dom f = B.carrier := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      rcases (RELAT_1.dom_iff f z).mp hz with ⟨y, hzy⟩
      exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hzy).1).1
    · intro hz
      have hsup_mem : YELLOW_0.sup z L ∈ L.carrier := (YELLOW_0.def9 (exSupOf_of_complete hP hC z)).1
      exact (RELAT_1.dom_iff f z).mpr ⟨YELLOW_0.sup z L,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hz, hsup_mem⟩, z, hz, rfl⟩⟩
  have hf_fn : FUNCT_2.isFunctionOf f B.carrier L.carrier :=
    FUNCT_2.functionOf_of ⟨hf_rel, hf_fl⟩ hf_dom fun y hy => by
      rcases (RELAT_1.rng_iff f y).mp hy with ⟨z, hzy⟩
      exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hzy).1).2
  have hf_apply : ∀ z, z ∈ B.carrier → FUNCT_1.apply f z = YELLOW_0.sup z L := by
    intro z hz
    have hsup_mem : YELLOW_0.sup z L ∈ L.carrier := (YELLOW_0.def9 (exSupOf_of_complete hP hC z)).1
    have hmem : TARSKI.pair z (YELLOW_0.sup z L) ∈ f :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hz, hsup_mem⟩, z, hz, rfl⟩
    exact (((FUNCT_1.th1 hf_fl).mp hmem).2).symm
  have hf_inj : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    have hx1B : x1 ∈ B.carrier := hf_dom ▸ hx1
    have hx2B : x2 ∈ B.carrier := hf_dom ▸ hx2
    rw [hf_apply x1 hx1B, hf_apply x2 hx2B] at heq
    have hx1A : x1 ⊆ ATOM L := (WAYBEL_8.th26).mp hx1B
    have hx2A : x2 ⊆ ATOM L := (WAYBEL_8.th26).mp hx2B
    have hsup_mem : YELLOW_0.sup x2 L ∈ L.carrier := (YELLOW_0.def9 (exSupOf_of_complete hP hC x2)).1
    exact XBOOLE_0.def10.mpr
      ⟨(th26 hLne hB hC hx1A hx2A).mpr (by rw [heq]; exact hP.1 _ hsup_mem),
       (th26 hLne hB hC hx2A hx1A).mpr (by rw [heq]; exact hP.1 _ hsup_mem)⟩
  have hf_rng : RELAT_1.rng f = L.carrier := by
    apply TARSKI.extensionality
    intro k
    constructor
    · exact fun hk => FUNCT_2.functionOf_rng_sub hf_fn k hk
    · intro hk
      obtain ⟨K, hKA, rfl⟩ := hatomic k hk
      have hKB : K ∈ B.carrier := (WAYBEL_8.th26).mpr hKA
      exact (FUNCT_1.def3 hf_fl).mpr ⟨K, hf_dom.symm ▸ hKB, (hf_apply K hKB).symm⟩
  have hf_iso : WAYBEL_0.isIsomorphic B L f := by
    rw [WAYBEL_0.th66 hBne hLne hf_fn]
    refine ⟨hf_inj, hf_rng, fun z v hz hv => ?_⟩
    rw [hf_apply z hz, hf_apply v hv, YELLOW_1.th2 hz hv]
    exact th26 hLne hB hC ((WAYBEL_8.th26).mp hz) ((WAYBEL_8.th26).mp hv)
  exact ⟨Y, WAYBEL_1.th6 hBne hLne ⟨f, hf_fn, hf_iso⟩⟩

-- =========================================================================
-- Section 4: More on the Boolean Lattice (Th27–Th32, Theorem 4.18)
-- =========================================================================

private theorem boolean_opp_continuous {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hB : WAYBEL_1.isBoolean L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_3.isContinuous (YELLOW_7.opp L) := by
  have hP := hB.1.2.2
  have hPopp : ORDERS_2.isPoset (YELLOW_7.opp L) :=
    ⟨fun x hx => YELLOW_7.th1.mpr (hP.1 x hx),
     fun x y z hx hy hz hxy hyz => YELLOW_7.th1.mpr
       (hP.2.1 z y x hz hy hx (YELLOW_7.th1.mp hyz) (YELLOW_7.th1.mp hxy)),
     fun x y hx hy hxy hyx => hP.2.2 x y hx hy (YELLOW_7.th1.mp hyx) (YELLOW_7.th1.mp hxy)⟩
  exact th9 hLne hLne hP hPopp (YELLOW_7.th38 hB) hcont

/-- `WAYBEL15:27` (`Th27`, Theorem 4.18 (1) ↔ (2)) — a Boolean lattice is arithmetic iff it is isomorphic to `BoolePoset X` for some `X`. -/
theorem th27 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔ ∃ X, WAYBEL_1.areIsomorphic L (YELLOW_1.BoolePoset X) := by
  constructor
  · intro harith
    have hcont : WAYBEL_3.isContinuous L := WAYBEL_8.algebraic_isContinuous hB.1 harith.1
    have hC : LATTICE3.isCompletePoset L :=
      WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hB.1.2.2 hB.1.2.1 hB.2.1.1 harith.1.2.1
    have hcd : WAYBEL_5.isCompletelyDistributive L :=
      (WAYBEL_6.th39 hLne hB.1 hC).mpr ⟨hB.2.2.1, hcont, boolean_opp_continuous hLne hB hcont⟩
    exact lm6 hLne hB hC (lm5 hLne hB hC hcd).2
  · rintro ⟨X, hiso⟩
    have hBne := (YELLOW_1.BoolePoset_nonempty_poset X).1
    have hBL := BoolePoset_isLATTICE X
    have hBlb : YELLOW_0.isLowerBounded (YELLOW_1.BoolePoset X) :=
      WAYBEL_5.complete_lowerBounded (YELLOW_1.BoolePoset_complete X)
    exact th10 hBne hLne hBL hB.1 hBlb (WAYBEL_1.th6 hLne hBne hiso) (th7 X)

/-- `WAYBEL15:28` (`Th28`, Theorem 4.18 (2) ↔ (3)) — a Boolean lattice is arithmetic iff it is algebraic. -/
theorem th28 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔ WAYBEL_8.isAlgebraic L := by
  constructor
  · exact fun h => h.1
  · intro halg
    have hcont : WAYBEL_3.isContinuous L := WAYBEL_8.algebraic_isContinuous hB.1 halg
    have hC : LATTICE3.isCompletePoset L :=
      WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hB.1.2.2 hB.1.2.1 hB.2.1.1 halg.2.1
    have hcd : WAYBEL_5.isCompletelyDistributive L :=
      (WAYBEL_6.th39 hLne hB.1 hC).mpr ⟨hB.2.2.1, hcont, boolean_opp_continuous hLne hB hcont⟩
    exact (th27 hLne hB).mpr (lm6 hLne hB hC (lm5 hLne hB hC hcd).2)

/-- `WAYBEL15:29` (`Th29`, Theorem 4.18 (2) ↔ (4)) — a Boolean lattice is arithmetic iff it is continuous. -/
theorem th29 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔ WAYBEL_3.isContinuous L := by
  constructor
  · exact fun h => WAYBEL_8.algebraic_isContinuous hB.1 h.1
  · intro hcont
    have hC : LATTICE3.isCompletePoset L :=
      WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hB.1.2.2 hB.1.2.1 hB.2.1.1 hcont.2.1
    have hcd : WAYBEL_5.isCompletelyDistributive L :=
      (WAYBEL_6.th39 hLne hB.1 hC).mpr ⟨hB.2.2.1, hcont, boolean_opp_continuous hLne hB hcont⟩
    exact (th27 hLne hB).mpr (lm6 hLne hB hC (lm5 hLne hB hC hcd).2)

/-- `WAYBEL15:30` (`Th30`, Theorem 4.18 (2) ↔ (5)) — a Boolean lattice is arithmetic iff `L` and `L opp` are both continuous. -/
theorem th30 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔ WAYBEL_3.isContinuous L ∧ WAYBEL_3.isContinuous (YELLOW_7.opp L) := by
  constructor
  · intro harith
    have hcont : WAYBEL_3.isContinuous L := WAYBEL_8.algebraic_isContinuous hB.1 harith.1
    exact ⟨hcont, boolean_opp_continuous hLne hB hcont⟩
  · rintro ⟨hcont, _⟩
    exact (th29 hLne hB).mpr hcont

/-- `WAYBEL15:31` (`Th31`, Theorem 4.18 (2) ↔ (6)) — a complete Boolean lattice is arithmetic iff it is completely distributive. -/
theorem th31 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_8.isArithmetic L ↔ WAYBEL_5.isCompletelyDistributive L := by
  constructor
  · intro harith
    have hcont : WAYBEL_3.isContinuous L := WAYBEL_8.algebraic_isContinuous hB.1 harith.1
    exact (WAYBEL_6.th39 hLne hB.1 hC).mpr ⟨hB.2.2.1, hcont, boolean_opp_continuous hLne hB hcont⟩
  · intro hcd
    exact (th27 hLne hB).mpr (lm6 hLne hB hC (lm5 hLne hB hC hcd).2)

/-- `WAYBEL15:32` (`Th32`, Theorem 4.18 (2) ↔ (7)) — a Boolean lattice is arithmetic iff it is complete and atomic. -/
theorem th32 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔
      LATTICE3.isCompletePoset L ∧ ∀ x, x ∈ L.carrier → ∃ X, X ⊆ ATOM L ∧ x = YELLOW_0.sup X L := by
  constructor
  · intro harith
    have hcont : WAYBEL_3.isContinuous L := WAYBEL_8.algebraic_isContinuous hB.1 harith.1
    have hC : LATTICE3.isCompletePoset L :=
      WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hB.1.2.2 hB.1.2.1 hB.2.1.1 harith.1.2.1
    have hcd : WAYBEL_5.isCompletelyDistributive L :=
      (WAYBEL_6.th39 hLne hB.1 hC).mpr ⟨hB.2.2.1, hcont, boolean_opp_continuous hLne hB hcont⟩
    exact lm5 hLne hB hC hcd
  · rintro ⟨hC, hatomic⟩
    exact (th27 hLne hB).mpr (lm6 hLne hB hC hatomic)

end WAYBEL15
