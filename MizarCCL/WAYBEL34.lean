module
public import MizarCCL.YELLOW21
public import MizarCCL.YELLOW_7
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL29
public import MizarCCL.FUNCTOR1
public import MizarCCL.WAYBEL15
public import MizarCCL.WAYBEL20
public import MizarCCL.WAYBEL10

@[expose] public section

/-!
# WAYBEL34 — Duality Based on Galois Connection. Part I

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL34
("Duality Based on Galois Connection. Part I").
-/

namespace WAYBEL34

universe u

open ORDERS_2 (RelStr)
open ALTCAT_1 (AltCatStr homSet)

/-- A complete lattice. -/
def isCL (L : RelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE L ∧ LATTICE3.isCompletePoset L

theorem const_functionOf {A B b : TarskiSet.{u}} (hb : b ∈ B) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A b) A B := by
  refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction A b) (FUNCOP_1.th13 A b).1 ?_
  intro z hz
  have e := (TARSKI.singleton_iff _ _).mp ((FUNCOP_1.th13 A b).2 z hz)
  exact e ▸ hb

theorem id_functionOf (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id A) A A :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction A) RELAT_1.th45.1
    (fun _ h => (RELAT_1.th45 (X := A)).2 ▸ h)

theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdomf : RELAT_1.dom f = A := FUNCT_2.functionOf_dom_eq hf hBne
  have hdomg : RELAT_1.dom g = B := FUNCT_2.functionOf_dom_eq hg hCne
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ B := FUNCT_2.th5 hf hBne hx
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr
        ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hx, rfl⟩,
          (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg.symm ▸ hfx, rfl⟩⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := fun z hz => by
    obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng



/-- Cluster registration: there exists a Galois connection between complete lattices. -/
theorem reg_exists_Galois {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T) :
    ∃ c, WAYBEL_1.isConnection S T c ∧ WAYBEL_1.isGalois S T c := by
  obtain ⟨top, htop, htopu, _⟩ := hT.2 T.carrier
  obtain ⟨bot, hbot, _, hbotl⟩ := hS.2 (∅ : TarskiSet.{u})
  let g := FUNCOP_1.mapsTo S.carrier top
  let d := FUNCOP_1.mapsTo T.carrier bot
  have hg : FUNCT_2.isFunctionOf g S.carrier T.carrier := const_functionOf htop
  have hd : FUNCT_2.isFunctionOf d T.carrier S.carrier := const_functionOf hbot
  refine ⟨TARSKI.pair g d, ⟨g, d, hg, hd, rfl⟩, g, d, hg, hd, rfl, ?_, ?_, ?_⟩
  · intro x y hx hy _
    change ORDERS_2.le T (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) x)
      (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) y)
    rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]
    exact hT.1.2.2.1 top htop
  · intro x y hx hy _
    change ORDERS_2.le S (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) x)
      (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) y)
    rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]
    exact hS.1.2.2.1 bot hbot
  · intro t s ht hs
    change ORDERS_2.le T t (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) s) ↔
      ORDERS_2.le S (FUNCT_1.apply (FUNCOP_1.mapsTo _ _) t) s
    rw [FUNCOP_1.th7 hs, FUNCOP_1.th7 ht]
    exact ⟨fun _ => hbotl s hs (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)),
      fun _ => htopu t ht ht⟩

theorem th1 {S T S9 T9 : RelStr.{u}} (hS : S = S9) (hT : T = T9)
    {c c9 : TarskiSet.{u}} (hc : c = c9)
    (h : WAYBEL_1.isGalois S T c) : WAYBEL_1.isGalois S9 T9 c9 := by
  subst hS hT hc
  exact h

/-- WAYBEL34:def 1 — the lower adjoint of an
infimum-preserving map. -/
noncomputable def LowerAdj (S T : RelStr.{u}) (g : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : ∃ d, FUNCT_2.isFunctionOf d T.carrier S.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair g d)
  then Classical.choose h else ∅

/-- WAYBEL34:def 2 — the upper adjoint of a supremum-preserving map. -/
noncomputable def UpperAdj (T S : RelStr.{u}) (d : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : ∃ g, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair g d)
  then Classical.choose h else ∅

theorem def1 {S T : RelStr.{u}} (hS : isCL S) (hT : WAYBEL_0.isLATTICE T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    FUNCT_2.isFunctionOf (LowerAdj S T g) T.carrier S.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair g (LowerAdj S T g)) := by
  obtain ⟨d, hd, hgal, _⟩ :=
    WAYBEL_1.th14 hS.1.1.1 hT.1.1 hS.1.2.2 hT.2.2 hS.2 hg hi
  have h : ∃ d, FUNCT_2.isFunctionOf d T.carrier S.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair g d) := ⟨d, hd, hgal⟩
  unfold LowerAdj
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem def2 {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hi : WAYBEL_0.isSupsPreserving T S d) :
    FUNCT_2.isFunctionOf (UpperAdj T S d) S.carrier T.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair (UpperAdj T S d) d) := by
  obtain ⟨g, hg, hgal, _⟩ :=
    WAYBEL_1.th15 hS.1.1 hT.1.1.1 hS.2.2 hT.1.2.2 hT.2 hd hi
  have h : ∃ g, FUNCT_2.isFunctionOf g S.carrier T.carrier ∧
      WAYBEL_1.isGalois S T (TARSKI.pair g d) := ⟨g, hg, hgal⟩
  unfold UpperAdj
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem lowerAdj_unique {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S)
    (hT : WAYBEL_0.isLATTICE T) {g d e : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (he : FUNCT_2.isFunctionOf e T.carrier S.carrier)
    (h1 : WAYBEL_1.isGalois S T (TARSKI.pair g d))
    (h2 : WAYBEL_1.isGalois S T (TARSKI.pair g e)) : d = e := by
  apply FUNCT_2.th63 hd he
  intro t ht
  have a := ((WAYBEL_1.th10 hS.1.1 hT.1.1 hS.2.2 hT.2.2 hg hd).mp h1).2 t ht
  have b := ((WAYBEL_1.th10 hS.1.1 hT.1.1 hS.2.2 hT.2.2 hg he).mp h2).2 t ht
  exact a.2.1.trans b.2.1.symm

theorem upperAdj_unique {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S)
    (hT : WAYBEL_0.isLATTICE T) {g d e : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (he : FUNCT_2.isFunctionOf e S.carrier T.carrier)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (h1 : WAYBEL_1.isGalois S T (TARSKI.pair g d))
    (h2 : WAYBEL_1.isGalois S T (TARSKI.pair e d)) : g = e := by
  apply FUNCT_2.th63 hg he
  intro s hs
  have a := ((WAYBEL_1.th11 hS.1.1 hT.1.1 hS.2.2 hT.2.2 hg hd).mp h1).2 s hs
  have b := ((WAYBEL_1.th11 hS.1.1 hT.1.1 hS.2.2 hT.2.2 he hd).mp h2).2 s hs
  exact a.2.1.trans b.2.1.symm

theorem LowerAdj_eq {S T : RelStr.{u}} (hS : isCL S) (hT : WAYBEL_0.isLATTICE T)
    {g d : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (h : WAYBEL_1.isGalois S T (TARSKI.pair g d)) : LowerAdj S T g = d :=
  lowerAdj_unique hS.1 hT hg (def1 hS hT hg hi).1 hd (def1 hS hT hg hi).2 h

theorem UpperAdj_eq {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S) (hT : isCL T)
    {g d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hi : WAYBEL_0.isSupsPreserving T S d)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (h : WAYBEL_1.isGalois S T (TARSKI.pair g d)) : UpperAdj T S d = g :=
  upperAdj_unique hS hT.1 (def2 hS hT hd hi).1 hg hd (def2 hS hT hd hi).2 h

theorem lm1 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    ORDERS_3.isMonotone T S (LowerAdj S T g) ∧
      WAYBEL_1.isLowerAdjoint S T (LowerAdj S T g) ∧
      WAYBEL_0.isSupsPreserving T S (LowerAdj S T g) := by
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  have hl : WAYBEL_1.isLowerAdjoint S T (LowerAdj S T g) := ⟨g, hg, hgal⟩
  exact ⟨((WAYBEL_1.th8 hg hd).mp hgal).2.1, hl,
    WAYBEL_1.th13 hS.1.1.1 hT.1.1.1 hS.1.2.2 hT.1.2.2 hd hl⟩

theorem lm2 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isSupsPreserving S T g) :
    ORDERS_3.isMonotone T S (UpperAdj S T g) ∧
      WAYBEL_1.isUpperAdjoint T S (UpperAdj S T g) ∧
      WAYBEL_0.isInfsPreserving T S (UpperAdj S T g) := by
  obtain ⟨hd, hgal⟩ := def2 hT.1 hS hg hi
  have hl : WAYBEL_1.isUpperAdjoint T S (UpperAdj S T g) := ⟨g, hg, hgal⟩
  exact ⟨((WAYBEL_1.th8 hd hg).mp hgal).1, hl,
    WAYBEL_1.th12 hT.1.1.1 hS.1.1.1 hT.1.2.2 hS.1.2.2 hd hl⟩

/-- Cluster registration: a lower adjoint is lower-adjoint. -/
theorem reg_LowerAdj {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    WAYBEL_1.isLowerAdjoint S T (LowerAdj S T g) :=
  (lm1 hS hT hg hi).2.1

/-- Cluster registration: an upper adjoint is upper-adjoint. -/
theorem reg_UpperAdj {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hi : WAYBEL_0.isSupsPreserving T S d) :
    WAYBEL_1.isUpperAdjoint S T (UpperAdj T S d) :=
  (lm2 hT hS hd hi).2.1

theorem th2 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g t : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) (ht : t ∈ T.carrier) :
    FUNCT_1.apply (LowerAdj S T g) t =
      YELLOW_0.inf (RELAT_1.invimage g (WAYBEL_0.uparrowPt T t)) S := by
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  exact (((WAYBEL_1.th10 hS.1.1.1 hT.1.1.1 hS.1.2.2 hT.1.2.2 hg hd).mp hgal).2 t ht).2.1

theorem th3 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d s : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hi : WAYBEL_0.isSupsPreserving T S d) (hs : s ∈ S.carrier) :
    FUNCT_1.apply (UpperAdj T S d) s =
      YELLOW_0.sup (RELAT_1.invimage d (WAYBEL_0.downarrowPt S s)) T := by
  obtain ⟨hg, hgal⟩ := def2 hS.1 hT hd hi
  exact (((WAYBEL_1.th11 hS.1.1.1 hT.1.1.1 hS.1.2.2 hT.1.2.2 hg hd).mp hgal).2 s hs).2.1

/-- WAYBEL34 — the same function viewed as a map between opposite structures. -/
def oppFun (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem oppFun_functionOf {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    oppFun f = f ∧
      FUNCT_2.isFunctionOf (oppFun f) (YELLOW_7.opp S).carrier (YELLOW_7.opp T).carrier :=
  ⟨rfl, hf⟩

theorem opp_isCL {L : RelStr.{u}} (h : isCL L) : isCL (YELLOW_7.opp L) := by
  have hc := (YELLOW_7.th17 h.1.1.1).mp h.2
  have hp := LATTICE3.dualRelStr_isPoset h.1.2.2
  exact ⟨⟨(LATTICE3.th12 hc).2, (LATTICE3.th12 hc).1, hp⟩, hc⟩

/-- Cluster registration: the opposite of an infimum-preserving map is a lower adjoint. -/
theorem reg_opp_infs {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    WAYBEL_1.isLowerAdjoint (YELLOW_7.opp T) (YELLOW_7.opp S) (oppFun g) := by
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  exact ⟨LowerAdj S T g, hd, (YELLOW_7.th44 hg hd).mp hgal⟩

/-- Cluster registration: the opposite of a supremum-preserving map is an upper adjoint. -/
theorem reg_opp_sups {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d S.carrier T.carrier)
    (hi : WAYBEL_0.isSupsPreserving S T d) :
    WAYBEL_1.isUpperAdjoint (YELLOW_7.opp S) (YELLOW_7.opp T) (oppFun d) := by
  obtain ⟨hg, hgal⟩ := def2 hT.1 hS hd hi
  exact ⟨UpperAdj S T d, hg, (YELLOW_7.th44 hg hd).mp hgal⟩

theorem opp_sups {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    WAYBEL_0.isSupsPreserving (YELLOW_7.opp S) (YELLOW_7.opp T) g :=
  WAYBEL_1.th13 (opp_isCL hT).1.1.1 (opp_isCL hS).1.1.1
    (opp_isCL hT).1.2.2 (opp_isCL hS).1.2.2 hg (reg_opp_infs hS hT hg hi)

theorem opp_infs {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d S.carrier T.carrier)
    (hi : WAYBEL_0.isSupsPreserving S T d) :
    WAYBEL_0.isInfsPreserving (YELLOW_7.opp S) (YELLOW_7.opp T) d :=
  WAYBEL_1.th12 (opp_isCL hS).1.1.1 (opp_isCL hT).1.1.1
    (opp_isCL hS).1.2.2 (opp_isCL hT).1.2.2 hd (reg_opp_sups hS hT hd hi)

theorem th4 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    LowerAdj S T g = UpperAdj (YELLOW_7.opp S) (YELLOW_7.opp T) (oppFun g) := by
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  exact (UpperAdj_eq (opp_isCL hT).1 (opp_isCL hS) hg (opp_sups hS hT hg hi) hd
    ((YELLOW_7.th44 hg hd).mp hgal)).symm

theorem th5 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d S.carrier T.carrier)
    (hi : WAYBEL_0.isSupsPreserving S T d) :
    LowerAdj (YELLOW_7.opp S) (YELLOW_7.opp T) (oppFun d) = UpperAdj S T d := by
  obtain ⟨hg, hgal⟩ := def2 hT.1 hS hd hi
  exact LowerAdj_eq (opp_isCL hS) (opp_isCL hT).1 hd (opp_infs hS hT hd hi) hg
    ((YELLOW_7.th44 hg hd).mp hgal)

theorem th6 (L : RelStr.{u}) :
    WAYBEL_1.isGalois L L (TARSKI.pair (RELAT_1.id L.carrier) (RELAT_1.id L.carrier)) := by
  refine ⟨_, _, id_functionOf _, id_functionOf _, rfl, ?_, ?_, ?_⟩
  · intro x y hx hy h
    rwa [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  · intro x y hx hy h
    rwa [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  · intro t s ht hs
    rw [FUNCT_1.th18 hs, FUNCT_1.th18 ht]

theorem th7 {L : RelStr.{u}} (hL : isCL L) :
    LowerAdj L L (RELAT_1.id L.carrier) = RELAT_1.id L.carrier ∧
      UpperAdj L L (RELAT_1.id L.carrier) = RELAT_1.id L.carrier :=
  ⟨LowerAdj_eq hL hL.1 (id_functionOf _) WAYBEL10.id_isSups_infs_preserving.2
      (id_functionOf _) (th6 L),
   UpperAdj_eq hL.1 hL (id_functionOf _) WAYBEL10.id_isSups_infs_preserving.1
      (id_functionOf _) (th6 L)⟩

theorem th8 {L1 L2 L3 : RelStr.{u}} (h1 : isCL L1) (h2 : isCL L2) (h3 : isCL L3)
    {g1 g2 : TarskiSet.{u}}
    (hg1 : FUNCT_2.isFunctionOf g1 L1.carrier L2.carrier)
    (hg2 : FUNCT_2.isFunctionOf g2 L2.carrier L3.carrier)
    (hi1 : WAYBEL_0.isInfsPreserving L1 L2 g1)
    (hi2 : WAYBEL_0.isInfsPreserving L2 L3 g2) :
    LowerAdj L1 L3 (RELAT_1.comp g1 g2) =
      RELAT_1.comp (LowerAdj L2 L3 g2) (LowerAdj L1 L2 g1) := by
  obtain ⟨d1, a1⟩ := def1 h1 h2.1 hg1 hi1
  obtain ⟨d2, a2⟩ := def1 h2 h3.1 hg2 hi2
  exact LowerAdj_eq h1 h3.1
    (comp_isFunctionOf h2.1.1.1 h3.1.1.1 hg1 hg2)
    (WAYBEL20.th25 h2.1.1.1 h3.1.1.1 hg1 hg2 hi1 hi2)
    (comp_isFunctionOf h2.1.1.1 h1.1.1.1 d2 d1)
    (WAYBEL15.th5 h1.1.1.1 h2.1.1.1 h3.1.1.1 h1.1.2.2 h2.1.2.2 h3.1.2.2
      hg1 hg2 d1 d2 a1 a2)

theorem th9 {L1 L2 L3 : RelStr.{u}} (h1 : isCL L1) (h2 : isCL L2) (h3 : isCL L3)
    {d1 d2 : TarskiSet.{u}}
    (hd1 : FUNCT_2.isFunctionOf d1 L1.carrier L2.carrier)
    (hd2 : FUNCT_2.isFunctionOf d2 L2.carrier L3.carrier)
    (hi1 : WAYBEL_0.isSupsPreserving L1 L2 d1)
    (hi2 : WAYBEL_0.isSupsPreserving L2 L3 d2) :
    UpperAdj L1 L3 (RELAT_1.comp d1 d2) =
      RELAT_1.comp (UpperAdj L2 L3 d2) (UpperAdj L1 L2 d1) := by
  obtain ⟨u1, a1⟩ := def2 h2.1 h1 hd1 hi1
  obtain ⟨u2, a2⟩ := def2 h3.1 h2 hd2 hi2
  exact UpperAdj_eq h3.1 h1
    (comp_isFunctionOf h2.1.1.1 h3.1.1.1 hd1 hd2)
    (WAYBEL20.th27 h2.1.1.1 h3.1.1.1 hd1 hd2 hi1 hi2)
    (comp_isFunctionOf h2.1.1.1 h1.1.1.1 u2 u1)
    (WAYBEL15.th5 h3.1.1.1 h2.1.1.1 h1.1.1.1 h3.1.2.2 h2.1.2.2 h1.1.2.2
      u2 u1 hd2 hd1 a2 a1)

theorem th10 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    UpperAdj T S (LowerAdj S T g) = g :=
  UpperAdj_eq hS.1 hT (def1 hS hT.1 hg hi).1 (lm1 hS hT hg hi).2.2 hg
    (def1 hS hT.1 hg hi).2

theorem th11 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d S.carrier T.carrier)
    (hi : WAYBEL_0.isSupsPreserving S T d) :
    LowerAdj T S (UpperAdj S T d) = d :=
  LowerAdj_eq hT hS.1 (def2 hT.1 hS hd hi).1 (lm2 hS hT hd hi).2.2 hd
    (def2 hT.1 hS hd hi).2

theorem th12 {C : AltCatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : f ∈ FUNCT_1.apply C.Arrows (TARSKI.pair a b)) :
    a ∈ C.carrier ∧ b ∈ C.carrier ∧ f ∈ homSet C.toAltGraph a b := by
  have hdom : TARSKI.pair a b ∈ RELAT_1.dom C.Arrows := by
    apply Classical.byContradiction
    intro hn
    rw [FUNCT_1.apply_of_not_mem hn] at hf
    exact (XBOOLE_0.empty_iff f).mp hf
  have hd : RELAT_1.dom C.Arrows = ZFMISC_1.product C.carrier C.carrier :=
    C.arrows_mss.2
  rw [hd] at hdom
  obtain ⟨ha, hb⟩ := ZFMISC_1.th87.mp hdom
  exact ⟨ha, hb, hf⟩


theorem funcs_functionOf {f X Y : TarskiSet.{u}} (h : f ∈ FUNCT_2.Funcs X Y) :
    FUNCT_2.isFunctionOf f X Y := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp h
  exact FUNCT_2.functionOf_of hg hd hr

theorem functionOf_funcs {f X Y : TarskiSet.{u}} (hY : Y ≠ (∅ : TarskiSet.{u}))
    (h : FUNCT_2.isFunctionOf f X Y) : f ∈ FUNCT_2.Funcs X Y :=
  FUNCT_2.th8 h (fun e => False.elim (hY e))

/-- A category of complete lattices with a specified class of morphisms. -/
def isCLCategory (W : TarskiSet.{u}) (P : RelStr.{u} → RelStr.{u} → TarskiSet.{u} → Prop)
    (C : AltCatStr.{u}) : Prop :=
  ALTCAT_3.isCategory C ∧ YELLOW21.isLatticeWise C ∧
    (∀ x, x ∈ C.carrier ↔ YELLOW21.isEncodedLattice x ∧
      LATTICE3.isCompletePoset (YELLOW21.latt x) ∧ (YELLOW21.latt x).carrier ∈ W) ∧
    ∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
      f ∈ ORDERS_3.MonFuncs (YELLOW21.latt a) (YELLOW21.latt b) →
      (f ∈ homSet C.toAltGraph a b ↔ P (YELLOW21.latt a) (YELLOW21.latt b) f)

theorem CLCategory_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (P : RelStr.{u} → RelStr.{u} → TarskiSet.{u} → Prop)
    (hcomp : ∀ A B C f g, isCL A → isCL B → isCL C →
      FUNCT_2.isFunctionOf f A.carrier B.carrier →
      FUNCT_2.isFunctionOf g B.carrier C.carrier →
      P A B f → P B C g → P A C (RELAT_1.comp f g))
    (hid : ∀ A, isCL A → P A A (RELAT_1.id A.carrier)) :
    ∃ C : AltCatStr.{u}, isCLCategory W P C := by
  apply YELLOW21.sch_CLCatEx2 W (fun x => LATTICE3.isCompletePoset (YELLOW21.latt x))
    (fun a b f => P (YELLOW21.latt a) (YELLOW21.latt b) f)
  · obtain ⟨x, hx⟩ := XBOOLE_0.th7 (YELLOW21.def11 hW).1
    exact ⟨x, ((YELLOW21.def10 hW).2.2.1 x).mp ((YELLOW21.def11 hW).2.1.1.1 x hx)⟩
  · intro a b c f g ha hb hc hca hcb hcc hf hg hp hq
    exact hcomp _ _ _ f g ⟨ha.2, hca⟩ ⟨hb.2, hcb⟩ ⟨hc.2, hcc⟩
      (funcs_functionOf hf) (funcs_functionOf hg) hp hq
  · intro a ha hc
    exact hid _ ⟨ha.2, hc⟩

theorem INF_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ C : AltCatStr.{u}, isCLCategory W WAYBEL_0.isInfsPreserving C :=
  CLCategory_exists hW _ (fun _ _ _ _ _ _ hB hC hf hg hp hq =>
    WAYBEL20.th25 hB.1.1.1 hC.1.1.1 hf hg hp hq)
    (fun _ _ => WAYBEL10.id_isSups_infs_preserving.2)

theorem SUP_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ C : AltCatStr.{u}, isCLCategory W WAYBEL_0.isSupsPreserving C :=
  CLCategory_exists hW _ (fun _ _ _ _ _ _ hB hC hf hg hp hq =>
    WAYBEL20.th27 hB.1.1.1 hC.1.1.1 hf hg hp hq)
    (fun _ _ => WAYBEL10.id_isSups_infs_preserving.1)

/-- WAYBEL34:def 4 — complete lattices and infimum-preserving maps. -/
noncomputable def INF_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (INF_exists hW)

theorem def4 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    isCLCategory W WAYBEL_0.isInfsPreserving (INF_category W hW) :=
  Classical.choose_spec (INF_exists hW)

/-- WAYBEL34:def 5 — complete lattices and supremum-preserving maps. -/
noncomputable def SUP_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (SUP_exists hW)

theorem def5 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    isCLCategory W WAYBEL_0.isSupsPreserving (SUP_category W hW) :=
  Classical.choose_spec (SUP_exists hW)

theorem obj_isCL {W : TarskiSet.{u}} {P : RelStr.{u} → RelStr.{u} → TarskiSet.{u} → Prop}
    {C : AltCatStr.{u}} (hC : isCLCategory W P C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    isCL (YELLOW21.latt a) :=
  ⟨((hC.2.2.1 a).mp ha).1.2, ((hC.2.2.1 a).mp ha).2.1⟩

theorem INF_hom {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (INF_category W hW).carrier)
    (hb : b ∈ (INF_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (INF_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  have hC := def4 hW
  have hA := obj_isCL hC ha
  have hB := obj_isCL hC hb
  constructor
  · intro hf
    have hm := hC.2.1.2.2.2 a b ha hb f hf
    exact ⟨funcs_functionOf ((ORDERS_3.MonFuncs_mem _ _ _).mp hm).1,
      (hC.2.2.2 a b f ha hb hm).mp hf⟩
  · rintro ⟨hf, hp⟩
    have hm := ((WAYBEL_1.th16 hA.1.1.1 hB.1.1.1 hA.1.2.2 hB.1.2.2 hA.2 hf).mp hp).1
    have hmf := (ORDERS_3.MonFuncs_mem _ _ _).mpr ⟨functionOf_funcs hB.1.1.1 hf, hm⟩
    exact (hC.2.2.2 a b f ha hb hmf).mpr hp

theorem SUP_hom {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (SUP_category W hW).carrier)
    (hb : b ∈ (SUP_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (SUP_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  have hC := def5 hW
  have hA := obj_isCL hC ha
  have hB := obj_isCL hC hb
  constructor
  · intro hf
    have hm := hC.2.1.2.2.2 a b ha hb f hf
    exact ⟨funcs_functionOf ((ORDERS_3.MonFuncs_mem _ _ _).mp hm).1,
      (hC.2.2.2 a b f ha hb hm).mp hf⟩
  · rintro ⟨hf, hp⟩
    have hm := ((WAYBEL_1.th17 hB.1.1.1 hA.1.1.1 hB.1.2.2 hA.1.2.2 hA.2 hf).mp hp).1
    have hmf := (ORDERS_3.MonFuncs_mem _ _ _).mpr ⟨functionOf_funcs hB.1.1.1 hf, hm⟩
    exact (hC.2.2.2 a b f ha hb hmf).mpr hp

theorem lm3 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier) :
    f ∈ homSet (INF_category W hW).toAltGraph a b ↔
      a ∈ (INF_category W hW).carrier ∧ b ∈ (INF_category W hW).carrier ∧
      LATTICE3.isCompletePoset (YELLOW21.latt a) ∧
      LATTICE3.isCompletePoset (YELLOW21.latt b) ∧
      WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  constructor
  · intro h
    obtain ⟨ha, hb, _⟩ := th12 h
    exact ⟨ha, hb, (obj_isCL (def4 hW) ha).2, (obj_isCL (def4 hW) hb).2,
      ((INF_hom hW ha hb f).mp h).2⟩
  · rintro ⟨ha, hb, _, _, hp⟩
    exact (INF_hom hW ha hb f).mpr ⟨hf, hp⟩

theorem lm4 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier) :
    f ∈ homSet (SUP_category W hW).toAltGraph a b ↔
      a ∈ (SUP_category W hW).carrier ∧ b ∈ (SUP_category W hW).carrier ∧
      LATTICE3.isCompletePoset (YELLOW21.latt a) ∧
      LATTICE3.isCompletePoset (YELLOW21.latt b) ∧
      WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  constructor
  · intro h
    obtain ⟨ha, hb, _⟩ := th12 h
    exact ⟨ha, hb, (obj_isCL (def5 hW) ha).2, (obj_isCL (def5 hW) hb).2,
      ((SUP_hom hW ha hb f).mp h).2⟩
  · rintro ⟨ha, hb, _, _, hp⟩
    exact (SUP_hom hW ha hb f).mpr ⟨hf, hp⟩

/-- Cluster registration: the INF category consists of complete lattices. -/
theorem reg_INF_complete {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW21.isWithCompleteLattices (INF_category W hW) :=
  ⟨(def4 hW).2.1, fun _ ha => (obj_isCL (def4 hW) ha).2⟩

/-- Cluster registration: the SUP category consists of complete lattices. -/
theorem reg_SUP_complete {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW21.isWithCompleteLattices (SUP_category W hW) :=
  ⟨(def5 hW).2.1, fun _ ha => (obj_isCL (def5 hW) ha).2⟩

theorem encode_obj {W : TarskiSet.{u}} {P : RelStr.{u} → RelStr.{u} → TarskiSet.{u} → Prop}
    {C : AltCatStr.{u}} (hC : isCLCategory W P C) (L : RelStr.{u})
    (hL : WAYBEL_0.isLATTICE L) :
    ORDERS_3.encodeRelStr L ∈ C.carrier ↔ LATTICE3.isCompletePoset L ∧ L.carrier ∈ W := by
  rw [hC.2.2.1]
  have e : YELLOW21.latt (ORDERS_3.encodeRelStr L) = L := ORDERS_3.decode_encode L
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨⟨⟨L, rfl⟩, by rw [ORDERS_3.decode_encode]; exact hL⟩, h⟩⟩

theorem th13 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) :
    ORDERS_3.encodeRelStr L ∈ (INF_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ L.carrier ∈ W :=
  encode_obj (def4 hW) L hL

theorem th14 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (INF_category W hW).carrier)
    (hb : b ∈ (INF_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (INF_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f :=
  INF_hom hW ha hb f

theorem th15 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) :
    ORDERS_3.encodeRelStr L ∈ (SUP_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ L.carrier ∈ W :=
  encode_obj (def5 hW) L hL

theorem th16 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (SUP_category W hW).carrier)
    (hb : b ∈ (SUP_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (SUP_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f :=
  SUP_hom hW ha hb f

theorem th17 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (INF_category W hW).carrier = (SUP_category W hW).carrier :=
  TARSKI.th1 (fun x => ((def4 hW).2.2.1 x).trans ((def5 hW).2.2.1 x).symm)


theorem INF_nonempty {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (INF_category W hW).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (YELLOW21.def11 hW).1
  have hx' := ((YELLOW21.def10 hW).2.2.1 x).mp ((YELLOW21.def11 hW).2.1.1.1 x hx)
  intro e
  have := ((def4 hW).2.2.1 x).mpr hx'
  rw [e] at this
  exact (XBOOLE_0.empty_iff x).mp this

theorem SUP_nonempty {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (SUP_category W hW).carrier ≠ (∅ : TarskiSet.{u}) := by
  rw [← th17 hW]
  exact INF_nonempty hW

theorem toSUP {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a : TarskiSet.{u}} (ha : a ∈ (INF_category W hW).carrier) :
    a ∈ (SUP_category W hW).carrier := (th17 hW) ▸ ha

theorem toINF {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a : TarskiSet.{u}} (ha : a ∈ (SUP_category W hW).carrier) :
    a ∈ (INF_category W hW).carrier := (th17 hW).symm ▸ ha

theorem cat_id {C : AltCatStr.{u}} (hC : ALTCAT_3.isCategory C)
    (hL : YELLOW21.isLatticeWise C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    ALTCAT_1.idm C a = RELAT_1.id (YELLOW21.latt a).carrier := by
  have e := YELLOW21.th2 hC hL.2.1 (YELLOW21.reg_latticeWise_concrete hC hL).2 ha
  rwa [(YELLOW21.latt_redef hL ha).2.2] at e

theorem LowerAdjFunctor_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ G : FUNCTOR0.FunctorStr (INF_category W hW).toAltGraph (SUP_category W hW).toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧
      (∀ a, a ∈ (INF_category W hW).carrier → FUNCTOR0.objMap G.toBimapStr a = a) ∧
      ∀ a b, a ∈ (INF_category W hW).carrier → b ∈ (INF_category W hW).carrier →
        homSet (INF_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (INF_category W hW).toAltGraph a b →
          FUNCTOR0.morphMap G a b f = LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f := by
  have hI := def4 hW
  have hS := def5 hW
  have hm : ∀ a b f, a ∈ (INF_category W hW).carrier → b ∈ (INF_category W hW).carrier →
      f ∈ homSet (INF_category W hW).toAltGraph a b →
      LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f ∈
        homSet (SUP_category W hW).toAltGraph b a := by
    intro a b f ha hb hf
    obtain ⟨h1, h2⟩ := (INF_hom hW ha hb f).mp hf
    exact (SUP_hom hW (toSUP hW hb) (toSUP hW ha) _).mpr
      ⟨(def1 (obj_isCL hI ha) (obj_isCL hI hb).1 h1 h2).1,
        (lm1 (obj_isCL hI ha) (obj_isCL hI hb) h1 h2).2.2⟩
  apply YELLOW18.sch_ContravariantFunctorLambda (INF_nonempty hW) (SUP_nonempty hW)
    hI.1 hS.1 (fun a => a) (fun a b f => LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f)
    (fun _ ha => toSUP hW ha)
  · intro a b ha hb _ f hf
    exact hm a b f ha hb hf
  · intro a b c ha hb hc _ _ f g hf hg
    obtain ⟨f1, f2⟩ := (INF_hom hW ha hb f).mp hf
    obtain ⟨g1, g2⟩ := (INF_hom hW hb hc g).mp hg
    rw [YELLOW21.th3 hI.1 hI.2.1 ha hb hc hf hg,
      YELLOW21.th3 hS.1 hS.2.1 (toSUP hW hc) (toSUP hW hb) (toSUP hW ha)
        (hm b c g hb hc hg) (hm a b f ha hb hf)]
    exact th8 (obj_isCL hI ha) (obj_isCL hI hb) (obj_isCL hI hc) f1 g1 f2 g2
  · intro a ha
    rw [cat_id hI.1 hI.2.1 ha, cat_id hS.1 hS.2.1 (toSUP hW ha)]
    exact (th7 (obj_isCL hI ha)).1

/-- WAYBEL34:def 6 — the contravariant functor sending infimum-preserving maps to
their lower adjoints. -/
noncomputable def LowerAdjFunctor {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.FunctorStr (INF_category W hW).toAltGraph (SUP_category W hW).toAltGraph :=
  Classical.choose (LowerAdjFunctor_exists hW)

theorem def6 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.isFunctor (LowerAdjFunctor hW) ∧ FUNCTOR0.isContravariantFunctor (LowerAdjFunctor hW) ∧
      (∀ a, a ∈ (INF_category W hW).carrier →
        FUNCTOR0.objMap (LowerAdjFunctor hW).toBimapStr a = a) ∧
      ∀ a b, a ∈ (INF_category W hW).carrier → b ∈ (INF_category W hW).carrier →
        homSet (INF_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (INF_category W hW).toAltGraph a b →
          FUNCTOR0.morphMap (LowerAdjFunctor hW) a b f =
            LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f :=
  Classical.choose_spec (LowerAdjFunctor_exists hW)

theorem UpperAdjFunctor_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ G : FUNCTOR0.FunctorStr (SUP_category W hW).toAltGraph (INF_category W hW).toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧
      (∀ a, a ∈ (SUP_category W hW).carrier → FUNCTOR0.objMap G.toBimapStr a = a) ∧
      ∀ a b, a ∈ (SUP_category W hW).carrier → b ∈ (SUP_category W hW).carrier →
        homSet (SUP_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (SUP_category W hW).toAltGraph a b →
          FUNCTOR0.morphMap G a b f = UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f := by
  have hI := def4 hW
  have hS := def5 hW
  have hm : ∀ a b f, a ∈ (SUP_category W hW).carrier → b ∈ (SUP_category W hW).carrier →
      f ∈ homSet (SUP_category W hW).toAltGraph a b →
      UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f ∈
        homSet (INF_category W hW).toAltGraph b a := by
    intro a b f ha hb hf
    obtain ⟨h1, h2⟩ := (SUP_hom hW ha hb f).mp hf
    exact (INF_hom hW (toINF hW hb) (toINF hW ha) _).mpr
      ⟨(def2 (obj_isCL hS hb).1 (obj_isCL hS ha) h1 h2).1,
        (lm2 (obj_isCL hS ha) (obj_isCL hS hb) h1 h2).2.2⟩
  apply YELLOW18.sch_ContravariantFunctorLambda (SUP_nonempty hW) (INF_nonempty hW)
    hS.1 hI.1 (fun a => a) (fun a b f => UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f)
    (fun _ ha => toINF hW ha)
  · intro a b ha hb _ f hf
    exact hm a b f ha hb hf
  · intro a b c ha hb hc _ _ f g hf hg
    obtain ⟨f1, f2⟩ := (SUP_hom hW ha hb f).mp hf
    obtain ⟨g1, g2⟩ := (SUP_hom hW hb hc g).mp hg
    rw [YELLOW21.th3 hS.1 hS.2.1 ha hb hc hf hg,
      YELLOW21.th3 hI.1 hI.2.1 (toINF hW hc) (toINF hW hb) (toINF hW ha)
        (hm b c g hb hc hg) (hm a b f ha hb hf)]
    exact th9 (obj_isCL hS ha) (obj_isCL hS hb) (obj_isCL hS hc) f1 g1 f2 g2
  · intro a ha
    rw [cat_id hS.1 hS.2.1 ha, cat_id hI.1 hI.2.1 (toINF hW ha)]
    exact (th7 (obj_isCL hS ha)).2

/-- WAYBEL34:def 7 — the contravariant functor sending supremum-preserving maps to
their upper adjoints. -/
noncomputable def UpperAdjFunctor {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.FunctorStr (SUP_category W hW).toAltGraph (INF_category W hW).toAltGraph :=
  Classical.choose (UpperAdjFunctor_exists hW)

theorem def7 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.isFunctor (UpperAdjFunctor hW) ∧ FUNCTOR0.isContravariantFunctor (UpperAdjFunctor hW) ∧
      (∀ a, a ∈ (SUP_category W hW).carrier →
        FUNCTOR0.objMap (UpperAdjFunctor hW).toBimapStr a = a) ∧
      ∀ a b, a ∈ (SUP_category W hW).carrier → b ∈ (SUP_category W hW).carrier →
        homSet (SUP_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (SUP_category W hW).toAltGraph a b →
          FUNCTOR0.morphMap (UpperAdjFunctor hW) a b f =
            UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f :=
  Classical.choose_spec (UpperAdjFunctor_exists hW)

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => (XBOOLE_0.empty_iff x).mp (he ▸ h)

/-- Cluster registration: the lower-adjoint functor is bijective. -/
theorem reg_LowerAdjFunctor_bijective {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.isBijective (LowerAdjFunctor hW) := by
  obtain ⟨hF, hFc, hFo, hFm⟩ := def6 hW
  apply YELLOW18.sch_ContraBijectiveSch (INF_nonempty hW) (SUP_nonempty hW)
    (def4 hW).1 (def5 hW).1 hF hFc (fun a => a)
    (fun a b f => LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f) hFo hFm
  · intro a b _ _ e
    exact e
  · intro a b ha hb _ f g hf hg e
    obtain ⟨f1, f2⟩ := (INF_hom hW ha hb f).mp hf
    obtain ⟨g1, g2⟩ := (INF_hom hW ha hb g).mp hg
    have e' : LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f =
        LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) g := e
    rw [← th10 (obj_isCL (def4 hW) ha) (obj_isCL (def4 hW) hb) f1 f2,
      ← th10 (obj_isCL (def4 hW) ha) (obj_isCL (def4 hW) hb) g1 g2, e']
  · intro a b ha hb _ f hf
    obtain ⟨f1, f2⟩ := (SUP_hom hW ha hb f).mp hf
    have hA := obj_isCL (def5 hW) ha
    have hB := obj_isCL (def5 hW) hb
    have hg := (INF_hom hW (toINF hW hb) (toINF hW ha)
      (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f)).mpr
      ⟨(def2 hB.1 hA f1 f2).1, (lm2 hA hB f1 f2).2.2⟩
    exact ⟨b, a, _, toINF hW hb, toINF hW ha, mem_ne hg, hg, rfl, rfl,
      (th11 hA hB f1 f2).symm⟩

/-- Cluster registration: the upper-adjoint functor is bijective. -/
theorem reg_UpperAdjFunctor_bijective {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.isBijective (UpperAdjFunctor hW) := by
  obtain ⟨hF, hFc, hFo, hFm⟩ := def7 hW
  apply YELLOW18.sch_ContraBijectiveSch (SUP_nonempty hW) (INF_nonempty hW)
    (def5 hW).1 (def4 hW).1 hF hFc (fun a => a)
    (fun a b f => UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f) hFo hFm
  · intro a b _ _ e
    exact e
  · intro a b ha hb _ f g hf hg e
    obtain ⟨f1, f2⟩ := (SUP_hom hW ha hb f).mp hf
    obtain ⟨g1, g2⟩ := (SUP_hom hW ha hb g).mp hg
    have e' : UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f =
        UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) g := e
    rw [← th11 (obj_isCL (def5 hW) ha) (obj_isCL (def5 hW) hb) f1 f2,
      ← th11 (obj_isCL (def5 hW) ha) (obj_isCL (def5 hW) hb) g1 g2, e']
  · intro a b ha hb _ f hf
    obtain ⟨f1, f2⟩ := (INF_hom hW ha hb f).mp hf
    have hA := obj_isCL (def4 hW) ha
    have hB := obj_isCL (def4 hW) hb
    have hg := (SUP_hom hW (toSUP hW hb) (toSUP hW ha)
      (LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f)).mpr
      ⟨(def1 hA hB.1 f1 f2).1, (lm1 hA hB f1 f2).2.2⟩
    exact ⟨b, a, _, toSUP hW hb, toSUP hW ha, mem_ne hg, hg, rfl, rfl,
      (th10 hA hB f1 f2).symm⟩


theorem th18 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.invFunctor (INF_nonempty hW) (SUP_nonempty hW)
        (LowerAdjFunctor hW) (reg_LowerAdjFunctor_bijective hW) = UpperAdjFunctor hW ∧
    FUNCTOR0.invFunctor (SUP_nonempty hW) (INF_nonempty hW)
        (UpperAdjFunctor hW) (reg_UpperAdjFunctor_bijective hW) = LowerAdjFunctor hW := by
  obtain ⟨hL, hLc, hLo, hLm⟩ := def6 hW
  obtain ⟨hU, hUc, hUo, hUm⟩ := def7 hW
  constructor
  · symm
    apply YELLOW20.th7 (INF_nonempty hW) (SUP_nonempty hW) (def4 hW).1 (def5 hW).1
      _ hL hLc _ _ hU hUc
    · intro b hb
      rw [hUo b hb, hLo b (toINF hW hb)]
    · intro a b ha hb hab f hf
      rw [hUo a ha, hUo b hb, hUm a b ha hb hab f hf]
      obtain ⟨f1, f2⟩ := (SUP_hom hW ha hb f).mp hf
      have hA := obj_isCL (def5 hW) ha
      have hB := obj_isCL (def5 hW) hb
      have hg := (INF_hom hW (toINF hW hb) (toINF hW ha)
        (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f)).mpr
        ⟨(def2 hB.1 hA f1 f2).1, (lm2 hA hB f1 f2).2.2⟩
      rw [hLm b a (toINF hW hb) (toINF hW ha) (mem_ne hg) _ hg]
      exact th11 hA hB f1 f2
  · symm
    apply YELLOW20.th7 (SUP_nonempty hW) (INF_nonempty hW) (def5 hW).1 (def4 hW).1
      _ hU hUc _ _ hL hLc
    · intro b hb
      rw [hLo b hb, hUo b (toSUP hW hb)]
    · intro a b ha hb hab f hf
      rw [hLo a ha, hLo b hb, hLm a b ha hb hab f hf]
      obtain ⟨f1, f2⟩ := (INF_hom hW ha hb f).mp hf
      have hA := obj_isCL (def4 hW) ha
      have hB := obj_isCL (def4 hW) hb
      have hg := (SUP_hom hW (toSUP hW hb) (toSUP hW ha)
        (LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f)).mpr
        ⟨(def1 hA hB.1 f1 f2).1, (lm1 hA hB f1 f2).2.2⟩
      rw [hUm b a (toSUP hW hb) (toSUP hW ha) (mem_ne hg) _ hg]
      exact th10 hA hB f1 f2

theorem th19 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.compFunctor (SUP_nonempty hW) (INF_nonempty hW) (SUP_nonempty hW)
        (LowerAdjFunctor hW) (UpperAdjFunctor hW) (def7 hW).1.1 =
      FUNCTOR0.idFunctor (SUP_category W hW).toAltGraph ∧
    FUNCTOR0.compFunctor (INF_nonempty hW) (SUP_nonempty hW) (INF_nonempty hW)
        (UpperAdjFunctor hW) (LowerAdjFunctor hW) (def6 hW).1.1 =
      FUNCTOR0.idFunctor (INF_category W hW).toAltGraph :=
  ⟨FUNCTOR1.th18 _ _ _ _ _ _ (th18 hW).1.symm,
   FUNCTOR1.th18 _ _ _ _ _ _ (th18 hW).2.symm⟩

theorem th20 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    FUNCTOR0.areAntiIsomorphic (INF_category W hW) (SUP_category W hW) :=
  ⟨LowerAdjFunctor hW, (def6 hW).1, reg_LowerAdjFunctor_bijective hW, (def6 hW).2.1⟩


theorem image_mem {S T : RelStr.{u}} {f X y : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hX : X ⊆ S.carrier) :
    y ∈ RELAT_1.image f X ↔ ∃ x, x ∈ X ∧ y = FUNCT_1.apply f x := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hx⟩
    exact ⟨x, hx, ((FUNCT_1.th1 hf.1.1.2).mp hxy).2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr
      ⟨(FUNCT_2.functionOf_dom_eq hf hT).symm ▸ hX x hx, rfl⟩, hx⟩

theorem image_sub {S T : RelStr.{u}} {f X : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hX : X ⊆ S.carrier) :
    RELAT_1.image f X ⊆ T.carrier := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (image_mem hT hf hX).mp hy
  exact FUNCT_2.th5 hf hT (hX x hx)

theorem galois_props {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    ORDERS_3.isMonotone S T g ∧
    ORDERS_3.isMonotone T S (LowerAdj S T g) ∧
    (∀ t s, t ∈ T.carrier → s ∈ S.carrier →
      (ORDERS_2.le T t (FUNCT_1.apply g s) ↔
        ORDERS_2.le S (FUNCT_1.apply (LowerAdj S T g) t) s)) ∧
    (∀ s, s ∈ S.carrier →
      ORDERS_2.le S (FUNCT_1.apply (LowerAdj S T g) (FUNCT_1.apply g s)) s) ∧
    (∀ t, t ∈ T.carrier →
      ORDERS_2.le T t (FUNCT_1.apply g (FUNCT_1.apply (LowerAdj S T g) t))) := by
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  obtain ⟨h1, h2, h3⟩ := (WAYBEL_1.th8 hg hd).mp hgal
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro s hs
    exact (h3 _ _ (FUNCT_2.th5 hg hT.1.1.1 hs) hs).mp
      (hT.1.2.2.1 _ (FUNCT_2.th5 hg hT.1.1.1 hs))
  · intro t ht
    exact (h3 _ _ ht (FUNCT_2.th5 hd hS.1.1.1 ht)).mpr
      (hS.1.2.2.1 _ (FUNCT_2.th5 hd hS.1.1.1 ht))

theorem th21 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    WAYBEL_0.isDirectedSupsPreserving S T g ↔
      ∀ X Y : WAYBEL_9.TopRelStr.{u},
        YELLOW_9.isTopAugmentation T X → WAYBEL11.isScott X →
        YELLOW_9.isTopAugmentation S Y → WAYBEL11.isScott Y →
        ∀ V, V ⊆ X.carrier → PRE_TOPC.isOpen X.toTopStruct V →
          PRE_TOPC.isOpen Y.toTopStruct
            (WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V)) := by
  obtain ⟨hgm, _, hgal, hdg, hgd⟩ := galois_props hS hT hg hi
  let d := LowerAdj S T g
  have hd : FUNCT_2.isFunctionOf d T.carrier S.carrier := (def1 hS hT.1 hg hi).1
  have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := hS.1.1.1
  have hTn : T.carrier ≠ (∅ : TarskiSet.{u}) := hT.1.1.1
  have hup : ∀ A, WAYBEL_0.isUpper S (WAYBEL_0.uparrow S A) := by
    intro A x y hx hy hxa hxy
    obtain ⟨z, hz, hzx, hzA⟩ := (WAYBEL_0.def16 hx).mp hxa
    exact (WAYBEL_0.def16 hy).mpr ⟨z, hz, hS.1.2.2.2.1 z x y hz hx hy hzx hxy, hzA⟩
  constructor
  · intro hdir X Y hX hXs hY hYs V hV hVo
    change X.toRelStr = T at hX
    change Y.toRelStr = S at hY
    have hVT : V ⊆ T.carrier := by rw [← hX]; exact hV
    have hVsc : WAYBEL11.isInaccessible T V ∧ WAYBEL_0.isUpper T V := by
      have := (hXs V hV).mp hVo
      rwa [hX] at this
    have hYS : WAYBEL_0.uparrow S (RELAT_1.image d V) ⊆ Y.carrier := by
      change _ ⊆ Y.toRelStr.carrier
      rw [hY]
      exact WAYBEL_0.uparrow_sub _ _
    apply (hYs _ hYS).mpr
    rw [hY]
    refine ⟨?_, hup _⟩
    intro D hD hDn hDd hsup
    have hs := YELLOW_0.def9 (YELLOW_0.th17 hS.2 hS.1.2.2.2.2 D).1
    obtain ⟨y, hy, hys, hyd⟩ := (WAYBEL_0.def16 hs.1).mp hsup
    obtain ⟨u, hu, rfl⟩ := (image_mem hSn hd hVT).mp hyd
    have huT := hVT u hu
    have h1 : ORDERS_2.le T u (FUNCT_1.apply g (YELLOW_0.sup D S)) :=
      (hgal u _ huT hs.1).mpr hys
    have hpres := hdir D hD hDn hDd (YELLOW_0.th17 hS.2 hS.1.2.2.2.2 D).1
    have hgs : YELLOW_0.sup (RELAT_1.image g D) T ∈ V := by
      rw [hpres.2]
      exact hVsc.2 u _ huT (FUNCT_2.th5 hg hTn hs.1) hu h1
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDn
    have hgne : RELAT_1.image g D ≠ (∅ : TarskiSet.{u}) :=
      mem_ne ((image_mem hTn hg hD).mpr ⟨x, hx, rfl⟩)
    have hgdir := YELLOW_2.th15 hT.1.1.1 hg hD hDd hgm
    obtain ⟨z, hz, hzV⟩ := (XBOOLE_0.th3 _ _).mp
      (hVsc.1 _ (image_sub hTn hg hD) hgne hgdir hgs)
    obtain ⟨w, hw, rfl⟩ := (image_mem hTn hg hD).mp hz
    have hwS := hD w hw
    apply (XBOOLE_0.th3 _ _).mpr
    refine ⟨w, hw, (WAYBEL_0.def16 hwS).mpr ?_⟩
    exact ⟨FUNCT_1.apply d (FUNCT_1.apply g w),
      FUNCT_2.th5 hd hSn (hVT _ hzV), hdg w hwS,
      (image_mem hSn hd hVT).mpr ⟨_, hzV, rfl⟩⟩
  · intro hall D hD hDn hDd hex
    have hs := YELLOW_0.def9 hex
    have ht := YELLOW_0.def9 (YELLOW_0.th17 hT.2 hT.1.2.2.2.2 (RELAT_1.image g D)).1
    refine ⟨(YELLOW_0.th17 hT.2 hT.1.2.2.2.2 _).1, ?_⟩
    apply hT.1.2.2.2.2 _ _ ht.1 (FUNCT_2.th5 hg hTn hs.1)
    · exact WAYBEL17.th15 hTn hD hg hgm hex (YELLOW_0.th17 hT.2 hT.1.2.2.2.2 _).1
    · apply Classical.byContradiction
      intro hnot
      obtain ⟨X, hX, hXs⟩ := WAYBEL29.reg_exists_Scott_TopAugmentation T
      obtain ⟨Y, hY, hYs⟩ := WAYBEL29.reg_exists_Scott_TopAugmentation S
      let m := YELLOW_0.sup (RELAT_1.image g D) T
      let U := T.carrier \ WAYBEL_0.downarrowPt T m
      have hUT : U ⊆ T.carrier := fun x hx => ((XBOOLE_0.def5 _ _ _).mp hx).1
      have hUX : U ⊆ X.carrier := by
        change U ⊆ X.toRelStr.carrier
        change X.toRelStr = T at hX
        rwa [hX]
      have hUo : PRE_TOPC.isOpen X.toTopStruct U := by
        apply (hXs U hUX).mpr
        change X.toRelStr = T at hX
        rw [hX]
        constructor
        · intro E hE _ _ hEU
          apply Classical.byContradiction
          intro hnone
          have he := YELLOW_0.def9 (YELLOW_0.th17 hT.2 hT.1.2.2.2.2 E).1
          have hle : ORDERS_2.le T (YELLOW_0.sup E T) m := by
            apply he.2.2.1 m ht.1
            intro e heT heE
            apply Classical.byContradiction
            intro hen
            apply hnone
            apply (XBOOLE_0.th3 _ _).mpr
            exact ⟨e, heE, (XBOOLE_0.def5 _ _ _).mpr
              ⟨heT, fun h => hen ((WAYBEL_0.th17 ht.1 heT).mp h)⟩⟩
          exact ((XBOOLE_0.def5 _ _ _).mp hEU).2 ((WAYBEL_0.th17 ht.1 he.1).mpr hle)
        · intro x y hx hy hxU hxy
          apply (XBOOLE_0.def5 _ _ _).mpr
          refine ⟨hy, ?_⟩
          intro hym
          apply ((XBOOLE_0.def5 _ _ _).mp hxU).2
          apply (WAYBEL_0.th17 ht.1 hx).mpr
          exact hT.1.2.2.2.1 x y m hx hy ht.1 hxy ((WAYBEL_0.th17 ht.1 hy).mp hym)
      have hopen := hall X Y hX hXs hY hYs U hUX hUo
      have hYS : WAYBEL_0.uparrow S (RELAT_1.image d U) ⊆ Y.carrier := by
        intro z hz
        have e : Y.carrier = S.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hY
        exact Eq.mpr (congrArg (fun A : TarskiSet.{u} => z ∈ A) e)
          (WAYBEL_0.uparrow_sub S _ z hz)
      have hin := ((hYs _ hYS).mp hopen).1
      change Y.toRelStr = S at hY
      rw [hY] at hin
      have hgs := FUNCT_2.th5 hg hTn hs.1
      have hgsU : FUNCT_1.apply g (YELLOW_0.sup D S) ∈ U :=
        (XBOOLE_0.def5 _ _ _).mpr ⟨hgs, fun h => hnot ((WAYBEL_0.th17 ht.1 hgs).mp h)⟩
      have hsin : YELLOW_0.sup D S ∈ WAYBEL_0.uparrow S (RELAT_1.image d U) :=
        (WAYBEL_0.def16 hs.1).mpr ⟨_, FUNCT_2.th5 hd hSn hgs, hdg _ hs.1,
          (image_mem hSn hd hUT).mpr ⟨_, hgsU, rfl⟩⟩
      obtain ⟨x, hxD, hxu⟩ := (XBOOLE_0.th3 _ _).mp (hin D hD hDn hDd hsin)
      have hxS := hD x hxD
      obtain ⟨y, hy, hyx, hyi⟩ := (WAYBEL_0.def16 hxS).mp hxu
      obtain ⟨u, hu, rfl⟩ := (image_mem hSn hd hUT).mp hyi
      have huT := hUT u hu
      have h1 : ORDERS_2.le T u (FUNCT_1.apply g x) :=
        (hgal u x huT hxS).mpr hyx
      have hgx := FUNCT_2.th5 hg hTn hxS
      have h2 : ORDERS_2.le T (FUNCT_1.apply g x) m :=
        ht.2.1 _ hgx ((image_mem hTn hg hD).mpr ⟨x, hxD, rfl⟩)
      exact ((XBOOLE_0.def5 _ _ _).mp hu).2
        ((WAYBEL_0.th17 ht.1 huT).mpr (hT.1.2.2.2.1 u _ m huT hgx ht.1 h1 h2))

theorem sup_spec {L : RelStr.{u}} (hL : isCL L) (X : TarskiSet.{u}) :
    YELLOW_0.sup X L ∈ L.carrier ∧ LATTICE3.isSetLEThan L X (YELLOW_0.sup X L) ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L (YELLOW_0.sup X L) a) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isSetLEThan L X c →
      (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L c a) →
        c = YELLOW_0.sup X L :=
  YELLOW_0.def9 (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 X).1

theorem inf_spec {L : RelStr.{u}} (hL : isCL L) (X : TarskiSet.{u}) :
    YELLOW_0.inf X L ∈ L.carrier ∧ LATTICE3.isLEThan L (YELLOW_0.inf X L) X ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a (YELLOW_0.inf X L)) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isLEThan L c X →
      (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a c) →
        c = YELLOW_0.inf X L :=
  YELLOW_0.def10 (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 X).2

theorem image_ne {S T : RelStr.{u}} {f X : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hX : X ⊆ S.carrier)
    (hne : X ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.image f X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  exact mem_ne ((image_mem hT hf hX).mpr ⟨x, hx, rfl⟩)

/-- WAYBEL34:def 8 — a map preserving the way-below relation. -/
def isWaybelowPreserving (S T : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ S.carrier → y ∈ S.carrier → WAYBEL_3.isWayBelow S x y →
    WAYBEL_3.isWayBelow T (FUNCT_1.apply f x) (FUNCT_1.apply f y)

theorem th22 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    (hdir : WAYBEL_0.isDirectedSupsPreserving S T g) :
    isWaybelowPreserving T S (LowerAdj S T g) := by
  obtain ⟨hgm, _, hgal, _, _⟩ := galois_props hS hT hg hi
  intro x y hx hy hxy D hD hDn hDd hle
  have hs := (sup_spec hS D).1
  have h1 := (hgal y _ hy hs).mpr hle
  have hp := hdir D hD hDn hDd (YELLOW_0.th17 hS.2 hS.1.2.2.2.2 D).1
  rw [← hp.2] at h1
  obtain ⟨z, _, hz, hxz⟩ := hxy _ (image_sub hT.1.1.1 hg hD)
    (image_ne hT.1.1.1 hg hD hDn) (YELLOW_2.th15 hT.1.1.1 hg hD hDd hgm) h1
  obtain ⟨s, hsD, rfl⟩ := (image_mem hT.1.1.1 hg hD).mp hz
  exact ⟨s, hD s hsD, hsD, (hgal x s hx (hD s hsD)).mp hxz⟩

theorem th23 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    (hTc : WAYBEL_3.isContinuous T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    (hw : isWaybelowPreserving T S (LowerAdj S T g)) :
    WAYBEL_0.isDirectedSupsPreserving S T g := by
  obtain ⟨hgm, _, hgal, hdg, _⟩ := galois_props hS hT hg hi
  intro D hD hDn hDd _
  have hd := (def1 hS hT.1 hg hi).1
  have hs := sup_spec hS D
  have ht := sup_spec hT (RELAT_1.image g D)
  have hgs := FUNCT_2.th5 hg hT.1.1.1 hs.1
  refine ⟨(YELLOW_0.th17 hT.2 hT.1.2.2.2.2 _).1, ?_⟩
  apply hT.1.2.2.2.2 _ _ ht.1 hgs
  · exact WAYBEL17.th15 hT.1.1.1 hD hg hgm
      (YELLOW_0.th17 hS.2 hS.1.2.2.2.2 D).1 (YELLOW_0.th17 hT.2 hT.1.2.2.2.2 _).1
  · rw [hTc.2.2 _ hgs]
    apply (sup_spec hT _).2.2.1 _ ht.1
    intro t htT htw
    have hwb : WAYBEL_3.isWayBelow T t (FUNCT_1.apply g (YELLOW_0.sup D S)) :=
      ((AXIOMS.sep_iff _ _ _).mp htw).2
    have h2 := hw t _ htT hgs hwb
    obtain ⟨x, hxS, hxD, hdx⟩ := h2 D hD hDn hDd (hdg _ hs.1)
    have h3 := (hgal t x htT hxS).mpr hdx
    have hgx := FUNCT_2.th5 hg hT.1.1.1 hxS
    exact hT.1.2.2.2.1 t _ _ htT hgx ht.1 h3
      (ht.2.1 _ hgx ((image_mem hT.1.1.1 hg hD).mpr ⟨x, hxD, rfl⟩))

theorem aug_carrier {R : RelStr.{u}} {X : WAYBEL_9.TopRelStr.{u}}
    (hX : YELLOW_9.isTopAugmentation R X) : X.carrier = R.carrier :=
  congrArg (fun A : RelStr.{u} => A.carrier) hX

theorem scott_iff {R : RelStr.{u}} {X : WAYBEL_9.TopRelStr.{u}}
    (hX : YELLOW_9.isTopAugmentation R X) (hXs : WAYBEL11.isScott X)
    {V : TarskiSet.{u}} (hV : V ⊆ R.carrier) :
    PRE_TOPC.isOpen X.toTopStruct V ↔ WAYBEL11.isInaccessible R V ∧ WAYBEL_0.isUpper R V := by
  change X.toRelStr = R at hX
  subst hX
  exact hXs V hV

theorem rng_mem {S T : RelStr.{u}} {f y : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    y ∈ RELAT_1.rng f ↔ ∃ x, x ∈ S.carrier ∧ y = FUNCT_1.apply f x := by
  constructor
  · intro hy
    obtain ⟨x, hx, he⟩ := YELLOW_2.th10 hT hf hy
    exact ⟨x, hx, he.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact (RELAT_1.rng_iff _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr
      ⟨(FUNCT_2.functionOf_dom_eq hf hT).symm ▸ hx, rfl⟩⟩

theorem rng_sub {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    RELAT_1.rng f ⊆ T.carrier := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (rng_mem hT hf).mp hy
  exact FUNCT_2.th5 hf hT hx

theorem image_rng {f X : TarskiSet.{u}} : RELAT_1.image f X ⊆ RELAT_1.rng f := by
  intro y hy
  obtain ⟨x, hx, _⟩ := (RELAT_1.def13 f X y).mp hy
  exact (RELAT_1.rng_iff f y).mpr ⟨x, hx⟩

theorem image_full {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    YELLOW_0.isSubRelStr T (YELLOW_2.Image T f) ∧ YELLOW_0.isFull T (YELLOW_2.Image T f) := by
  have h := YELLOW_0.def15 (L := T) (rng_sub hT hf)
  exact ⟨h.1, h.2.1⟩

/-- WAYBEL34:def 9 — a relatively open map, open onto its image. -/
def isRelativelyOpen (S T : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ V, V ⊆ S.carrier → PRE_TOPC.isOpen S V →
    PRE_TOPC.isOpen (PRE_TOPC.restrictTop T (RELAT_1.rng f)) (RELAT_1.image f V)

theorem th24 (X Y : PRE_TOPC.TopStruct.{u}) (d : TarskiSet.{u}) :
    isRelativelyOpen X Y d ↔
      T_0TOPSP.isOpenMap X (WAYBEL18.Image Y d) (WAYBEL18.corestr d) :=
  Iff.rfl

theorem th25 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    {X : WAYBEL_9.TopRelStr.{u}} (hX : YELLOW_9.isTopAugmentation T X)
    (hXs : WAYBEL11.isScott X) {V : TarskiSet.{u}} (hV : V ⊆ X.carrier)
    (hVo : PRE_TOPC.isOpen X.toTopStruct V) :
    RELAT_1.image (LowerAdj S T g) V =
      RELAT_1.rng (LowerAdj S T g) ∩ WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V) := by
  obtain ⟨_, _, hgal, _, hgd⟩ := galois_props hS hT hg hi
  let d := LowerAdj S T g
  have hd : FUNCT_2.isFunctionOf d T.carrier S.carrier := (def1 hS hT.1 hg hi).1
  have hVT : V ⊆ T.carrier := (aug_carrier hX) ▸ hV
  have hupper := ((scott_iff hX hXs hVT).mp hVo).2
  apply TARSKI.th1
  intro t
  rw [XBOOLE_0.def4]
  constructor
  · intro ht
    have htS := image_sub hS.1.1.1 hd hVT t ht
    exact ⟨image_rng t ht, (WAYBEL_0.def16 htS).mpr ⟨t, htS, hS.1.2.2.1 t htS, ht⟩⟩
  · rintro ⟨htr, htu⟩
    obtain ⟨v, hv, rfl⟩ := (rng_mem hS.1.1.1 hd).mp htr
    have hdv := FUNCT_2.th5 hd hS.1.1.1 hv
    obtain ⟨x, hxS, hxt, hxi⟩ := (WAYBEL_0.def16 hdv).mp htu
    obtain ⟨u, hu, rfl⟩ := (image_mem hS.1.1.1 hd hVT).mp hxi
    have huT := hVT u hu
    let w := YELLOW_0.sup (TARSKI.upair u v) T
    have hw := sup_spec hT (TARSKI.upair u v)
    have huw : ORDERS_2.le T u w :=
      hw.2.1 u huT ((TARSKI.def2 u v u).mpr (Or.inl rfl))
    have hvw : ORDERS_2.le T v w :=
      hw.2.1 v hv ((TARSKI.def2 u v v).mpr (Or.inr rfl))
    have hwV : w ∈ V := hupper u w huT hw.1 hu huw
    have hdw := FUNCT_2.th5 hd hS.1.1.1 hw.1
    have hdm := (lm1 hS hT hg hi).1
    have hle : ORDERS_2.le S (FUNCT_1.apply d w) (FUNCT_1.apply d v) := by
      apply (hgal w _ hw.1 hdv).mp
      apply hw.2.2.1 _ (FUNCT_2.th5 hg hT.1.1.1 hdv)
      intro z hz hzp
      rcases (TARSKI.def2 u v z).mp hzp with rfl | rfl
      · exact (hgal z _ hz hdv).mpr hxt
      · exact hgd z hz
    have heq := hS.1.2.2.2.2 _ _ hdv hdw (hdm v w hv hw.1 hvw) hle
    exact (image_mem hS.1.1.1 hd hVT).mpr ⟨w, hwV, heq⟩

theorem th26 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    {X Y : WAYBEL_9.TopRelStr.{u}}
    (hX : YELLOW_9.isTopAugmentation T X) (hXs : WAYBEL11.isScott X)
    (hY : YELLOW_9.isTopAugmentation S Y)
    (hall : ∀ V, V ⊆ X.carrier → PRE_TOPC.isOpen X.toTopStruct V →
      PRE_TOPC.isOpen Y.toTopStruct
        (WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V)))
    {d : TarskiSet.{u}} (he : d = LowerAdj S T g) :
    isRelativelyOpen X.toTopStruct Y.toTopStruct d := by
  subst he
  intro V hV hVo
  let A := WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V)
  have hA : A ⊆ Y.carrier := by
    rw [aug_carrier hY]
    exact WAYBEL_0.uparrow_sub _ _
  have heq := th25 hS hT hg hi hX hXs hV hVo
  change RELAT_1.image (LowerAdj S T g) V ∈
    AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng (LowerAdj S T g))) _
  apply (AXIOMS.sep_iff _ _ _).mpr
  refine ⟨(ZFMISC_1.def1 _ _).mpr image_rng, A, hA, hall V hV hVo, ?_⟩
  apply TARSKI.th1
  intro z
  rw [heq, XBOOLE_0.def4, XBOOLE_0.def4]
  exact and_comm

/-- Cluster registration: the image of a supremum-preserving map is complete. -/
theorem reg_Image_sups {X Y : RelStr.{u}} (hX : isCL X) (hY : isCL Y)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hs : WAYBEL_0.isSupsPreserving X Y f) : isCL (YELLOW_2.Image Y f) :=
  YELLOW_2.th34 hX.1.1.1 hY.1.1.1 hX.1.2.2 hX.2 hY.1.2.2 hY.2 hf (Or.inl hs)

theorem th27 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g)
    {X Y Z : WAYBEL_9.TopRelStr.{u}}
    (hX : YELLOW_9.isTopAugmentation T X)
    (hY : YELLOW_9.isTopAugmentation S Y) (hYs : WAYBEL11.isScott Y)
    (hZ : YELLOW_9.isTopAugmentation (YELLOW_2.Image S (LowerAdj S T g)) Z)
    (hZs : WAYBEL11.isScott Z)
    {d d9 : TarskiSet.{u}} (he : d = LowerAdj S T g) (he9 : d9 = d)
    (hrel : isRelativelyOpen X.toTopStruct Y.toTopStruct d) :
    T_0TOPSP.isOpenMap X.toTopStruct Z.toTopStruct d9 := by
  subst he9
  subst he
  let d := LowerAdj S T g
  let I := YELLOW_2.Image S d
  have hd : FUNCT_2.isFunctionOf d T.carrier S.carrier := (def1 hS hT.1 hg hi).1
  obtain ⟨hsub, hfull⟩ := image_full hS.1.1.1 hd
  have hinh := YELLOW_2.th32 hT.1.2.2 hT.2 hS.1.1.1 hd (lm1 hS hT hg hi).2.2
  intro V hV hVo
  have hVT : V ⊆ T.carrier := (aug_carrier hX) ▸ hV
  have hopen := hrel V hV hVo
  change RELAT_1.image d V ∈ AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng d)) _ at hopen
  obtain ⟨_, C, hC, hCo, hAC⟩ := (AXIOMS.sep_iff _ _ _).mp hopen
  have hCS : C ⊆ S.carrier := (aug_carrier hY) ▸ hC
  have hCs := (scott_iff hY hYs hCS).mp hCo
  have hAI : RELAT_1.image d V ⊆ I.carrier := image_rng
  apply (scott_iff hZ hZs hAI).mpr
  have hmem : ∀ z, z ∈ RELAT_1.image d V ↔ z ∈ C ∧ z ∈ I.carrier := by
    intro z
    rw [hAC, XBOOLE_0.def4]
    rfl
  constructor
  · intro D hD hDn hDd hsup
    obtain ⟨hDS, hDdir⟩ := (YELLOW_2.th7 hsub).1 ⟨hD, hDd⟩
    have hDI : YELLOW_0.sup D S ∈ I.carrier :=
      hinh D hD (YELLOW_0.th17 hS.2 hS.1.2.2.2.2 D).1
    have heq := YELLOW_0.th68 hS.2 hS.1.2.2.2.1 hS.1.2.2.2.2 hsub hfull hD hDI
    change YELLOW_0.sup D I ∈ RELAT_1.image d V at hsup
    rw [heq] at hsup
    obtain ⟨z, hzD, hzC⟩ := (XBOOLE_0.th3 _ _).mp
      (hCs.1 D hDS hDn hDdir ((hmem _).mp hsup).1)
    exact (XBOOLE_0.th3 _ _).mpr ⟨z, hzD, (hmem z).mpr ⟨hzC, hD z hzD⟩⟩
  · intro x y hx hy hxa hxy
    have hxC := ((hmem x).mp hxa).1
    exact (hmem y).mpr ⟨hCs.2 x y (hsub.1 x hx) (hsub.1 y hy) hxC
      (YELLOW_0.th59 hsub hxy), hy⟩

theorem th28 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) (hinj : FUNCT_1.isOneToOne g)
    {X Y : WAYBEL_9.TopRelStr.{u}}
    (hX : YELLOW_9.isTopAugmentation T X) (hXs : WAYBEL11.isScott X)
    (hY : YELLOW_9.isTopAugmentation S Y) (hYs : WAYBEL11.isScott Y)
    {d : TarskiSet.{u}} (he : d = LowerAdj S T g) :
    WAYBEL_0.isDirectedSupsPreserving S T g ↔
      T_0TOPSP.isOpenMap X.toTopStruct Y.toTopStruct d := by
  subst he
  obtain ⟨hd, hgal⟩ := def1 hS hT.1 hg hi
  have honto : RELAT_1.rng (LowerAdj S T g) = S.carrier :=
    (WAYBEL_1.th27 hS.1.1.1 hT.1.1.1 hS.1.2.2 hT.1.2.2 hg hd hgal).mp hinj
  constructor
  · intro hdir V hV hVo
    have heq := th25 hS hT hg hi hX hXs hV hVo
    have hsub := WAYBEL_0.uparrow_sub S (RELAT_1.image (LowerAdj S T g) V)
    have e : RELAT_1.image (LowerAdj S T g) V =
        WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V) := by
      apply TARSKI.th1
      intro z
      constructor
      · intro hz
        have hz' := Eq.mp (congrArg (fun A : TarskiSet.{u} => z ∈ A) heq) hz
        exact ((XBOOLE_0.def4 _ _ _).mp hz').2
      · intro hz
        have hz' : z ∈ RELAT_1.rng (LowerAdj S T g) ∩
            WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V) :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨honto.symm ▸ hsub z hz, hz⟩
        exact Eq.mpr (congrArg (fun A : TarskiSet.{u} => z ∈ A) heq) hz'
    rw [e]
    exact (th21 hS hT hg hi).mp hdir X Y hX hXs hY hYs V hV hVo
  · intro hopen
    apply (th21 hS hT hg hi).mpr
    intro X9 Y9 hX9 hX9s hY9 hY9s V hV hVo
    have hVT : V ⊆ T.carrier := (aug_carrier hX9) ▸ hV
    have hVX : V ⊆ X.carrier := (aug_carrier hX).symm ▸ hVT
    have hVopen : PRE_TOPC.isOpen X.toTopStruct V :=
      (scott_iff hX hXs hVT).mpr ((scott_iff hX9 hX9s hVT).mp hVo)
    have him := hopen V hVX hVopen
    have hIS := image_sub hS.1.1.1 hd hVT
    have hsc := (scott_iff hY hYs hIS).mp him
    have e : WAYBEL_0.uparrow S (RELAT_1.image (LowerAdj S T g) V) =
        RELAT_1.image (LowerAdj S T g) V := by
      apply TARSKI.th1
      intro z
      constructor
      · intro hz
        have hzS := WAYBEL_0.uparrow_sub _ _ z hz
        obtain ⟨y, hy, hyz, hyi⟩ := (WAYBEL_0.def16 hzS).mp hz
        exact hsc.2 y z hy hzS hyi hyz
      · intro hz
        have hzS := hIS z hz
        exact (WAYBEL_0.def16 hzS).mpr ⟨z, hzS, hS.1.2.2.1 z hzS, hz⟩
    rw [e]
    exact (scott_iff hY9 hY9s hIS).mpr hsc

/-- Cluster registration: the image of a projection is complete. -/
theorem reg_Image_projection {X : RelStr.{u}} (hX : isCL X)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier X.carrier)
    (hp : WAYBEL_1.isProjection X f) : LATTICE3.isCompletePoset (YELLOW_2.Image X f) :=
  WAYBEL_1.th54 hX.1.1.1 hX.1.2.2 hX.2 hf hp

theorem kernel_image_isCL {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k) : isCL (YELLOW_2.Image L k) := by
  obtain ⟨hs, hf⟩ := image_full hL.1.1.1 hk
  exact YELLOW_2.th31 hL.1.2.2 hL.2 (YELLOW_2.Image_nonempty hL.1.1.1 hL.1.1.1 hk)
    hs hf ((WAYBEL_1.th53 hL.1.1.1 hL.1.2.2 hk).2 hker)

theorem closure_image_isCL {L : RelStr.{u}} (hL : isCL L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) : isCL (YELLOW_2.Image L c) := by
  obtain ⟨hs, hf⟩ := image_full hL.1.1.1 hc
  exact YELLOW_2.th30 hL.1.2.2 hL.2 (YELLOW_2.Image_nonempty hL.1.1.1 hL.1.1.1 hc)
    hs hf ((WAYBEL_1.th53 hL.1.1.1 hL.1.2.2 hc).1 hclo)

theorem inclusion_image {L L1 : RelStr.{u}} (hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    {f X : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L.carrier)
    (hX : X ⊆ (YELLOW_2.Image L f).carrier) :
    RELAT_1.image (WAYBEL_1.inclusion L f) X = X := by
  have hi := WAYBEL_1.inclusion_isFunctionOf (L2 := L) hL hf
  apply TARSKI.th1
  intro y
  rw [image_mem (S := YELLOW_2.Image L f) (T := L) hL hi hX]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change FUNCT_1.apply (RELAT_1.id _) x ∈ X
    rw [FUNCT_1.th18 (hX x hx)]
    exact hx
  · intro hy
    refine ⟨y, hy, ?_⟩
    exact (FUNCT_1.th18 (hX y hy)).symm

theorem th29 {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k) :
    WAYBEL_0.isInfsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) ∧
    WAYBEL_0.isSupsPreserving (YELLOW_2.Image L k) L (WAYBEL_1.inclusion L k) ∧
    LowerAdj L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) = WAYBEL_1.inclusion L k ∧
    UpperAdj (YELLOW_2.Image L k) L (WAYBEL_1.inclusion L k) = WAYBEL_1.corestr L k := by
  have hI := kernel_image_isCL hL hk hker
  have hc := WAYBEL_1.corestr_isFunctionOf hL.1.1.1 hL.1.1.1 hk
  have hi := WAYBEL_1.inclusion_isFunctionOf hL.1.1.1 hk
  have hg := WAYBEL_1.th39 hL.1.1.1 hL.1.2.2 hk hker
  have h1 := WAYBEL_1.th12 hL.1.1.1 hI.1.1.1 hL.1.2.2 hI.1.2.2 hc ⟨_, hi, hg⟩
  have h2 := WAYBEL_1.th13 hL.1.1.1 hI.1.1.1 hL.1.2.2 hI.1.2.2 hi ⟨_, hc, hg⟩
  exact ⟨h1, h2, LowerAdj_eq hL hI.1 hc h1 hi hg, UpperAdj_eq hL.1 hI hi h2 hc hg⟩

theorem th30 {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k) :
    WAYBEL_0.isDirectedSupsPreserving L L k ↔
      WAYBEL_0.isDirectedSupsPreserving L (YELLOW_2.Image L k) (WAYBEL_1.corestr L k) := by
  rw [WAYBEL_1.th30 hk.1.1.1]
  have hI := kernel_image_isCL hL hk hker
  obtain ⟨hs, hf⟩ := image_full hL.1.1.1 hk
  have hinh := (WAYBEL_1.th53 hL.1.1.1 hL.1.2.2 hk).2 hker
  have heq : ∀ D, D ⊆ L.carrier →
      YELLOW_0.sup (RELAT_1.image k D) (YELLOW_2.Image L k) =
        YELLOW_0.sup (RELAT_1.image k D) L := by
    intro D hD
    have hsub : RELAT_1.image k D ⊆ (YELLOW_2.Image L k).carrier := image_rng
    exact YELLOW_0.th68 hL.2 hL.1.2.2.2.1 hL.1.2.2.2.2 hs hf hsub
      (hinh _ hsub (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 _).1)
  constructor
  · intro h D hD hDn hDd _
    refine ⟨(YELLOW_0.th17 hI.2 hI.1.2.2.2.2 _).1, ?_⟩
    rw [heq D hD]
    exact (h D hD hDn hDd (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 _).1).2
  · intro h D hD hDn hDd _
    refine ⟨(YELLOW_0.th17 hL.2 hL.1.2.2.2.2 _).1, ?_⟩
    rw [← heq D hD]
    exact (h D hD hDn hDd (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 _).1).2

theorem th31 {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k) :
    WAYBEL_0.isDirectedSupsPreserving L L k ↔
      ∀ X Y : WAYBEL_9.TopRelStr.{u},
        YELLOW_9.isTopAugmentation (YELLOW_2.Image L k) X → WAYBEL11.isScott X →
        YELLOW_9.isTopAugmentation L Y → WAYBEL11.isScott Y →
        ∀ V, V ⊆ X.carrier → PRE_TOPC.isOpen X.toTopStruct V →
          PRE_TOPC.isOpen Y.toTopStruct (WAYBEL_0.uparrow L V) := by
  have hI := kernel_image_isCL hL hk hker
  obtain ⟨h1, _, h3, _⟩ := th29 hL hk hker
  rw [th30 hL hk hker,
    th21 hL hI (WAYBEL_1.corestr_isFunctionOf hL.1.1.1 hL.1.1.1 hk) h1, h3]
  have heq : ∀ X : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation (YELLOW_2.Image L k) X →
      ∀ V, V ⊆ X.carrier → RELAT_1.image (WAYBEL_1.inclusion L k) V = V := by
    intro X hX V hV
    exact inclusion_image hL.1.1.1 hk ((aug_carrier hX) ▸ hV)
  constructor
  · intro h X Y hX hXs hY hYs V hV hVo
    have := h X Y hX hXs hY hYs V hV hVo
    rwa [heq X hX V hV] at this
  · intro h X Y hX hXs hY hYs V hV hVo
    rw [heq X hX V hV]
    exact h X Y hX hXs hY hYs V hV hVo

theorem th32 {L S : RelStr.{u}} (hL : isCL L)
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S)
    (hinh : YELLOW_0.isSupsInheriting L S)
    {x y : TarskiSet.{u}} (hx : x ∈ S.carrier)
    (hxy : WAYBEL_3.isWayBelow L x y) : WAYBEL_3.isWayBelow S x y := by
  intro D hD hDn hDd hle
  obtain ⟨hDL, hDdir⟩ := (YELLOW_2.th7 hS).1 ⟨hD, hDd⟩
  have heq := YELLOW_0.th68 hL.2 hL.1.2.2.2.1 hL.1.2.2.2.2 hS hf hD
    (hinh D hD (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 D).1)
  rw [heq] at hle
  obtain ⟨d, _, hd, hxd⟩ := hxy D hDL hDn hDdir (YELLOW_0.th59 hS hle)
  exact ⟨d, hD d hd, hd, YELLOW_0.th60 hf hxd hx (hD d hd)⟩

theorem th33 {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k)
    (hdir : WAYBEL_0.isDirectedSupsPreserving L L k)
    {x y : TarskiSet.{u}} (hx : x ∈ (YELLOW_2.Image L k).carrier)
    (hy : y ∈ (YELLOW_2.Image L k).carrier) :
    WAYBEL_3.isWayBelow L x y ↔ WAYBEL_3.isWayBelow (YELLOW_2.Image L k) x y := by
  obtain ⟨hs, hf⟩ := image_full hL.1.1.1 hk
  constructor
  · exact th32 hL hs hf ((WAYBEL_1.th53 hL.1.1.1 hL.1.2.2 hk).2 hker) hx
  · intro h
    obtain ⟨h1, _, h3, _⟩ := th29 hL hk hker
    have hw := th22 hL (kernel_image_isCL hL hk hker)
      (WAYBEL_1.corestr_isFunctionOf hL.1.1.1 hL.1.1.1 hk) h1 ((th30 hL hk hker).mp hdir)
    have := hw x y hx hy h
    rw [h3] at this
    change WAYBEL_3.isWayBelow L (FUNCT_1.apply (RELAT_1.id _) x)
      (FUNCT_1.apply (RELAT_1.id _) y) at this
    rwa [FUNCT_1.th18 hx, FUNCT_1.th18 hy] at this

theorem th34 {L : RelStr.{u}} (hL : isCL L)
    {k : TarskiSet.{u}} (hk : FUNCT_2.isFunctionOf k L.carrier L.carrier)
    (hker : WAYBEL_1.isKernel L k)
    (hcont : WAYBEL_3.isContinuous (YELLOW_2.Image L k))
    (hiff : ∀ x y, x ∈ (YELLOW_2.Image L k).carrier → y ∈ (YELLOW_2.Image L k).carrier →
      (WAYBEL_3.isWayBelow L x y ↔ WAYBEL_3.isWayBelow (YELLOW_2.Image L k) x y)) :
    WAYBEL_0.isDirectedSupsPreserving L L k := by
  obtain ⟨h1, _, h3, _⟩ := th29 hL hk hker
  apply (th30 hL hk hker).mpr
  apply th23 hL (kernel_image_isCL hL hk hker) hcont
    (WAYBEL_1.corestr_isFunctionOf hL.1.1.1 hL.1.1.1 hk) h1
  intro x y hx hy hxy
  rw [h3]
  change WAYBEL_3.isWayBelow L (FUNCT_1.apply (RELAT_1.id _) x)
    (FUNCT_1.apply (RELAT_1.id _) y)
  rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  exact (hiff x y hx hy).mpr hxy

theorem th35 {L : RelStr.{u}} (hL : isCL L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) :
    WAYBEL_0.isSupsPreserving L (YELLOW_2.Image L c) (WAYBEL_1.corestr L c) ∧
    WAYBEL_0.isInfsPreserving (YELLOW_2.Image L c) L (WAYBEL_1.inclusion L c) ∧
    UpperAdj L (YELLOW_2.Image L c) (WAYBEL_1.corestr L c) = WAYBEL_1.inclusion L c ∧
    LowerAdj (YELLOW_2.Image L c) L (WAYBEL_1.inclusion L c) = WAYBEL_1.corestr L c := by
  have hI := closure_image_isCL hL hc hclo
  have hq := WAYBEL_1.corestr_isFunctionOf hL.1.1.1 hL.1.1.1 hc
  have hi := WAYBEL_1.inclusion_isFunctionOf hL.1.1.1 hc
  have hg := WAYBEL_1.th36 hL.1.1.1 hL.1.2.2 hc hclo
  have h1 := WAYBEL_1.th13 hI.1.1.1 hL.1.1.1 hI.1.2.2 hL.1.2.2 hq ⟨_, hi, hg⟩
  have h2 := WAYBEL_1.th12 hI.1.1.1 hL.1.1.1 hI.1.2.2 hL.1.2.2 hi ⟨_, hq, hg⟩
  exact ⟨h1, h2, UpperAdj_eq hI.1 hL hq h1 hi hg, LowerAdj_eq hI hL.1 hi h2 hq hg⟩

theorem th36 {L : RelStr.{u}} (hL : isCL L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) :
    WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L c) ↔
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_2.Image L c) L (WAYBEL_1.inclusion L c) := by
  have hI := closure_image_isCL hL hc hclo
  obtain ⟨hs, hf⟩ := image_full hL.1.1.1 hc
  constructor
  · intro h D hD hDn hDd _
    rw [inclusion_image hL.1.1.1 hc hD]
    have hm := h D hD hDd hDn (YELLOW_0.th17 hL.2 hL.1.2.2.2.2 D).1
    refine ⟨(YELLOW_0.th17 hL.2 hL.1.2.2.2.2 D).1, ?_⟩
    change YELLOW_0.sup D L = FUNCT_1.apply (RELAT_1.id _) (YELLOW_0.sup D (YELLOW_2.Image L c))
    rw [FUNCT_1.th18 (sup_spec hI D).1]
    exact (YELLOW_0.th68 hL.2 hL.1.2.2.2.1 hL.1.2.2.2.2 hs hf hD hm).symm
  · intro h D hD hDd hDn _
    have hp := h D hD hDn hDd (YELLOW_0.th17 hI.2 hI.1.2.2.2.2 D).1
    rw [inclusion_image hL.1.1.1 hc hD] at hp
    rw [hp.2]
    change FUNCT_1.apply (RELAT_1.id _) (YELLOW_0.sup D (YELLOW_2.Image L c)) ∈ _
    rw [FUNCT_1.th18 (sup_spec hI D).1]
    exact (sup_spec hI D).1

theorem th37 {L : RelStr.{u}} (hL : isCL L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) :
    WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L c) ↔
      ∀ X Y : WAYBEL_9.TopRelStr.{u},
        YELLOW_9.isTopAugmentation (YELLOW_2.Image L c) X → WAYBEL11.isScott X →
        YELLOW_9.isTopAugmentation L Y → WAYBEL11.isScott Y →
        ∀ f, f = c → T_0TOPSP.isOpenMap Y.toTopStruct X.toTopStruct f := by
  have hI := closure_image_isCL hL hc hclo
  obtain ⟨_, h2, _, h4⟩ := th35 hL hc hclo
  have hi := WAYBEL_1.inclusion_isFunctionOf hL.1.1.1 hc
  have hinj := (WAYBEL_1.lm4 (L2 := L) hc).1
  have heq : c = LowerAdj (YELLOW_2.Image L c) L (WAYBEL_1.inclusion L c) :=
    (WAYBEL_1.th30 hc.1.1.1).symm.trans h4.symm
  rw [th36 hL hc hclo]
  constructor
  · intro h X Y hX hXs hY hYs f hf
    subst hf
    exact (th28 hI hL hi h2 hinj hY hYs hX hXs heq).mp h
  · intro h
    obtain ⟨X, hX, hXs⟩ := WAYBEL29.reg_exists_Scott_TopAugmentation (YELLOW_2.Image L c)
    obtain ⟨Y, hY, hYs⟩ := WAYBEL29.reg_exists_Scott_TopAugmentation L
    exact (th28 hI hL hi h2 hinj hY hYs hX hXs heq).mpr (h X Y hX hXs hY hYs c rfl)

theorem th38 {L : RelStr.{u}} (hL : isCL L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c)
    (h : WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L c)) :
    isWaybelowPreserving L (YELLOW_2.Image L c) (WAYBEL_1.corestr L c) := by
  obtain ⟨_, h2, _, h4⟩ := th35 hL hc hclo
  rw [← h4]
  exact th22 (closure_image_isCL hL hc hclo) hL
    (WAYBEL_1.inclusion_isFunctionOf hL.1.1.1 hc) h2 ((th36 hL hc hclo).mp h)

theorem th39 {L : RelStr.{u}} (hL : isCL L) (hLc : WAYBEL_3.isContinuous L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c)
    (h : isWaybelowPreserving L (YELLOW_2.Image L c) (WAYBEL_1.corestr L c)) :
    WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L c) := by
  obtain ⟨_, h2, _, h4⟩ := th35 hL hc hclo
  apply (th36 hL hc hclo).mpr
  apply th23 (closure_image_isCL hL hc hclo) hL hLc
    (WAYBEL_1.inclusion_isFunctionOf hL.1.1.1 hc) h2
  rwa [h4]

theorem INF_SC_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (INF_category W hW) B ∧
      (∀ a, a ∈ (INF_category W hW).carrier → (a ∈ B.carrier ↔ True)) ∧
      ∀ a b, a ∈ (INF_category W hW).carrier → b ∈ (INF_category W hW).carrier →
        a ∈ B.carrier → b ∈ B.carrier →
        homSet (INF_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (INF_category W hW).toAltGraph a b →
          (f ∈ homSet B.toAltGraph a b ↔
            WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f) := by
  have hI := def4 hW
  apply YELLOW18.sch_SubcategoryEx (INF_nonempty hW) hI.1 (fun _ => True)
    (fun a b f => WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f)
  · obtain ⟨a, ha⟩ := XBOOLE_0.th7 (INF_nonempty hW)
    exact ⟨a, ha, trivial⟩
  · intro a b c ha hb hc _ _ _ _ _ f g hf hg hpf hpg
    rw [YELLOW21.th3 hI.1 hI.2.1 ha hb hc hf hg]
    have hA := obj_isCL hI ha
    exact WAYBEL20.th28 (obj_isCL hI hb).1.1.1 (obj_isCL hI hc).1.1.1
      hA.1.2.2.1 hA.1.2.2.2.2 ((INF_hom hW ha hb f).mp hf).1
      ((INF_hom hW hb hc g).mp hg).1 hpf hpg
  · intro a ha _
    rw [cat_id hI.1 hI.2.1 ha]
    exact WAYBEL22.th4

/-- WAYBEL34:def 10 — complete lattices and Scott-continuous infimum-preserving maps. -/
noncomputable def INF_SC_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (INF_SC_exists hW)

theorem def10 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (INF_SC_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (INF_category W hW) (INF_SC_category W hW) ∧
      (∀ a, a ∈ (INF_category W hW).carrier → a ∈ (INF_SC_category W hW).carrier) ∧
      ∀ a b, a ∈ (INF_category W hW).carrier → b ∈ (INF_category W hW).carrier →
        a ∈ (INF_SC_category W hW).carrier → b ∈ (INF_SC_category W hW).carrier →
        homSet (INF_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (INF_category W hW).toAltGraph a b →
          (f ∈ homSet (INF_SC_category W hW).toAltGraph a b ↔
            WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f) := by
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (INF_SC_exists hW)
  exact ⟨h1, h2, fun a ha => (h3 a ha).mpr trivial, h4⟩

theorem SUP_SO_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (SUP_category W hW) B ∧
      (∀ a, a ∈ (SUP_category W hW).carrier → (a ∈ B.carrier ↔ True)) ∧
      ∀ a b, a ∈ (SUP_category W hW).carrier → b ∈ (SUP_category W hW).carrier →
        a ∈ B.carrier → b ∈ B.carrier →
        homSet (SUP_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (SUP_category W hW).toAltGraph a b →
          (f ∈ homSet B.toAltGraph a b ↔
            WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
              (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f)) := by
  have hS := def5 hW
  apply YELLOW18.sch_SubcategoryEx (SUP_nonempty hW) hS.1 (fun _ => True)
    (fun a b f => WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
      (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f))
  · obtain ⟨a, ha⟩ := XBOOLE_0.th7 (SUP_nonempty hW)
    exact ⟨a, ha, trivial⟩
  · intro a b c ha hb hc _ _ _ _ _ f g hf hg hpf hpg
    rw [YELLOW21.th3 hS.1 hS.2.1 ha hb hc hf hg]
    obtain ⟨f1, f2⟩ := (SUP_hom hW ha hb f).mp hf
    obtain ⟨g1, g2⟩ := (SUP_hom hW hb hc g).mp hg
    have hA := obj_isCL hS ha
    have hB := obj_isCL hS hb
    have hC := obj_isCL hS hc
    change WAYBEL_0.isDirectedSupsPreserving _ _
      (UpperAdj (YELLOW21.latt a) (YELLOW21.latt c) (RELAT_1.comp f g))
    rw [th9 hA hB hC f1 g1 f2 g2]
    exact WAYBEL20.th28 hB.1.1.1 hA.1.1.1 hC.1.2.2.1 hC.1.2.2.2.2
      (def2 hC.1 hB g1 g2).1 (def2 hB.1 hA f1 f2).1 hpg hpf
  · intro a ha _
    rw [cat_id hS.1 hS.2.1 ha, (th7 (obj_isCL hS ha)).2]
    exact WAYBEL22.th4

/-- WAYBEL34:def 11 — complete lattices and supremum-preserving maps whose upper
adjoints preserve directed suprema. -/
noncomputable def SUP_SO_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (SUP_SO_exists hW)

theorem def11 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (SUP_SO_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (SUP_category W hW) (SUP_SO_category W hW) ∧
      (∀ a, a ∈ (SUP_category W hW).carrier → a ∈ (SUP_SO_category W hW).carrier) ∧
      ∀ a b, a ∈ (SUP_category W hW).carrier → b ∈ (SUP_category W hW).carrier →
        a ∈ (SUP_SO_category W hW).carrier → b ∈ (SUP_SO_category W hW).carrier →
        homSet (SUP_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet (SUP_category W hW).toAltGraph a b →
          (f ∈ homSet (SUP_SO_category W hW).toAltGraph a b ↔
            WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
              (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f)) := by
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (SUP_SO_exists hW)
  exact ⟨h1, h2, fun a ha => (h3 a ha).mpr trivial, h4⟩

theorem th43 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) :
    ORDERS_3.encodeRelStr L ∈ (INF_SC_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ L.carrier ∈ W := by
  rw [← th13 hW L hL]
  exact ⟨(def10 hW).2.1.1.1 _, (def10 hW).2.2.1 _⟩

theorem th44 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (INF_SC_category W hW).carrier)
    (hb : b ∈ (INF_SC_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (INF_SC_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  have h := def10 hW
  have ha' := h.2.1.1.1 a ha
  have hb' := h.2.1.1.1 b hb
  constructor
  · intro hf
    have hf' := ALTCAT_2.th31 h.2.1.1 ha hb f hf
    obtain ⟨h1, h2⟩ := (INF_hom hW ha' hb' f).mp hf'
    exact ⟨h1, h2, (h.2.2.2 a b ha' hb' ha hb (mem_ne hf') f hf').mp hf⟩
  · rintro ⟨h1, h2, h3⟩
    have hf := (INF_hom hW ha' hb' f).mpr ⟨h1, h2⟩
    exact (h.2.2.2 a b ha' hb' ha hb (mem_ne hf) f hf).mpr h3

theorem th45 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) :
    ORDERS_3.encodeRelStr L ∈ (SUP_SO_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ L.carrier ∈ W := by
  rw [← th15 hW L hL]
  exact ⟨(def11 hW).2.1.1.1 _, (def11 hW).2.2.1 _⟩

theorem th46 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (SUP_SO_category W hW).carrier)
    (hb : b ∈ (SUP_SO_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (SUP_SO_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
          (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f) := by
  have h := def11 hW
  have ha' := h.2.1.1.1 a ha
  have hb' := h.2.1.1.1 b hb
  constructor
  · intro hf
    have hf' := ALTCAT_2.th31 h.2.1.1 ha hb f hf
    obtain ⟨h1, h2⟩ := (SUP_hom hW ha' hb' f).mp hf'
    exact ⟨h1, h2, (h.2.2.2 a b ha' hb' ha hb (mem_ne hf') f hf').mp hf⟩
  · rintro ⟨h1, h2, h3⟩
    have hf := (SUP_hom hW ha' hb' f).mpr ⟨h1, h2⟩
    exact (h.2.2.2 a b ha' hb' ha hb (mem_ne hf) f hf).mpr h3

theorem UPS_nonempty {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (YELLOW21.UPS_category W hW).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (YELLOW21.def11 hW).1
  exact mem_ne ((YELLOW21.def11 hW).2.1.1.1 x hx)

theorem INF_UPS_sameComp {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.haveTheSameComposition (INF_category W hW) (YELLOW21.UPS_category W hW) := by
  have hI := def4 hW
  have hU := YELLOW21.def10 hW
  apply (YELLOW20.th11 (INF_nonempty hW) hI.1.1 (UPS_nonempty hW) hU.1.1).mpr
  intro a b c ha hb hc _ _ ha' hb' hc' _ _ f g hf hf' hg hg'
  rw [YELLOW21.th3 hI.1 hI.2.1 ha hb hc hf hg,
    YELLOW21.th3 hU.1 hU.2.1 ha' hb' hc' hf' hg']

theorem th47 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    INF_SC_category W hW =
      YELLOW20.IntersectCat (INF_category W hW) (YELLOW21.UPS_category W hW)
        (INF_UPS_sameComp hW) := by
  have hI := def4 hW
  have hU := YELLOW21.def10 hW
  let J := YELLOW20.IntersectCat (INF_category W hW) (YELLOW21.UPS_category W hW)
    (INF_UPS_sameComp hW)
  have hJobj : ∀ a, a ∈ (INF_category W hW).carrier → a ∈ J.carrier := by
    intro a ha
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨ha, ((hU.2.2.1 a).mpr ((hI.2.2.1 a).mp ha))⟩
  have hJne : J.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 (INF_nonempty hW)
    exact mem_ne (hJobj a ha)
  have hJsub : ALTCAT_2.isSubcategory (INF_category W hW) J := by
    apply YELLOW20.th25 (INF_nonempty hW) hI.1 (UPS_nonempty hW) hU.1 _ hJne
    intro o ho ho'
    rw [cat_id hI.1 hI.2.1 ho, cat_id hU.1 hU.2.1 ho']
  have h := def10 hW
  apply YELLOW20.sch_SubcategoryUniq (INF_nonempty hW) hI.1 h.1 h.2.1 hJne hJsub
    (fun _ => True)
    (fun a b f => WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f)
  · exact fun a ha => ⟨fun _ => trivial, fun _ => h.2.2.1 a ha⟩
  · exact h.2.2.2
  · exact fun a ha => ⟨fun _ => trivial, fun _ => hJobj a ha⟩
  · intro a b ha hb haJ hbJ _ f hf
    change f ∈ homSet (YELLOW20.IntersectCat _ _ _).toAltGraph a b ↔ _
    rw [YELLOW20.th21 _ haJ hbJ, XBOOLE_0.def4]
    have haU := ((XBOOLE_0.def4 _ _ _).mp haJ).2
    have hbU := ((XBOOLE_0.def4 _ _ _).mp hbJ).2
    rw [YELLOW21.th15 hW haU hbU f]
    constructor
    · exact fun hh => hh.2.2
    · intro hd
      exact ⟨hf, functionOf_funcs (obj_isCL hI hb).1.1.1 ((INF_hom hW ha hb f).mp hf).1, hd⟩

theorem continuous_object_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ x, x ∈ (INF_category W hW).carrier ∧ WAYBEL_3.isContinuous (YELLOW21.latt x) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (YELLOW21.def11 hW).1
  have hu := (YELLOW21.def11 hW).2.1.1.1 x hx
  exact ⟨x, ((def4 hW).2.2.1 x).mpr (((YELLOW21.def10 hW).2.2.1 x).mp hu),
    ((YELLOW21.def11 hW).2.2.2 x hu).mp hx⟩

theorem CL_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (INF_SC_category W hW) B ∧
      ALTCAT_2.isFull (INF_SC_category W hW) B ∧
      ∀ a, a ∈ (INF_SC_category W hW).carrier →
        (a ∈ B.carrier ↔ WAYBEL_3.isContinuous (YELLOW21.latt a)) := by
  obtain ⟨x, hx, hc⟩ := continuous_object_exists hW
  exact YELLOW20.sch_FullSubcategoryEx (def10 hW).1
    (YELLOW21.subcategory_isCategory (def4 hW).1 (def10 hW).2.1)
    (fun a => WAYBEL_3.isContinuous (YELLOW21.latt a))
    ⟨x, (def10 hW).2.2.1 x hx, hc⟩

/-- WAYBEL34:def 12 — continuous complete lattices and Scott-continuous
infimum-preserving maps. -/
noncomputable def CL_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (CL_exists hW)

theorem def12 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (CL_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (INF_SC_category W hW) (CL_category W hW) ∧
      ALTCAT_2.isFull (INF_SC_category W hW) (CL_category W hW) ∧
      ∀ a, a ∈ (INF_SC_category W hW).carrier →
        (a ∈ (CL_category W hW).carrier ↔ WAYBEL_3.isContinuous (YELLOW21.latt a)) :=
  Classical.choose_spec (CL_exists hW)

/-- Cluster registration: the CL category consists of complete lattices. -/
theorem reg_CL_complete {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW21.isWithCompleteLattices (CL_category W hW) :=
  YELLOW21.reg_subcategory_withCompleteLattices
    (YELLOW21.subcategory_isCategory (def4 hW).1 (def10 hW).2.1) (def12 hW).2.1
    (YELLOW21.reg_subcategory_withCompleteLattices (def4 hW).1 (def10 hW).2.1
      (reg_INF_complete hW))

theorem th48 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) (hLW : L.carrier ∈ W) :
    ORDERS_3.encodeRelStr L ∈ (CL_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L := by
  have e : YELLOW21.latt (ORDERS_3.encodeRelStr L) = L := ORDERS_3.decode_encode L
  constructor
  · intro h
    have hu := (def12 hW).2.1.1.1 _ h
    have hc := ((def12 hW).2.2.2 _ hu).mp h
    rw [e] at hc
    exact ⟨((th43 hW L hL).mp hu).1, hc⟩
  · rintro ⟨h1, h2⟩
    apply ((def12 hW).2.2.2 _ ((th43 hW L hL).mpr ⟨h1, hLW⟩)).mpr
    rwa [e]

theorem th49 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (CL_category W hW).carrier)
    (hb : b ∈ (CL_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (CL_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f := by
  rw [← ALTCAT_2.th28 (def12 hW).2.1.1 (def12 hW).2.2.1 ha hb]
  exact th44 hW ((def12 hW).2.1.1.1 a ha) ((def12 hW).2.1.1.1 b hb) f

theorem CL_opp_exists {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (SUP_SO_category W hW) B ∧
      ALTCAT_2.isFull (SUP_SO_category W hW) B ∧
      ∀ a, a ∈ (SUP_SO_category W hW).carrier →
        (a ∈ B.carrier ↔ WAYBEL_3.isContinuous (YELLOW21.latt a)) := by
  obtain ⟨x, hx, hc⟩ := continuous_object_exists hW
  exact YELLOW20.sch_FullSubcategoryEx (def11 hW).1
    (YELLOW21.subcategory_isCategory (def5 hW).1 (def11 hW).2.1)
    (fun a => WAYBEL_3.isContinuous (YELLOW21.latt a))
    ⟨x, (def11 hW).2.2.1 x (toSUP hW hx), hc⟩

/-- WAYBEL34:def 13 — the dual category of continuous complete lattices. -/
noncomputable def CL_opp_category (W : TarskiSet.{u}) (hW : YELLOW21.hasNonemptyElement W) :
    AltCatStr.{u} := Classical.choose (CL_opp_exists hW)

theorem def13 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    (CL_opp_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (SUP_SO_category W hW) (CL_opp_category W hW) ∧
      ALTCAT_2.isFull (SUP_SO_category W hW) (CL_opp_category W hW) ∧
      ∀ a, a ∈ (SUP_SO_category W hW).carrier →
        (a ∈ (CL_opp_category W hW).carrier ↔ WAYBEL_3.isContinuous (YELLOW21.latt a)) :=
  Classical.choose_spec (CL_opp_exists hW)

theorem th50 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (L : RelStr.{u}) (hL : WAYBEL_0.isLATTICE L) (hLW : L.carrier ∈ W) :
    ORDERS_3.encodeRelStr L ∈ (CL_opp_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L := by
  have e : YELLOW21.latt (ORDERS_3.encodeRelStr L) = L := ORDERS_3.decode_encode L
  constructor
  · intro h
    have hu := (def13 hW).2.1.1.1 _ h
    have hc := ((def13 hW).2.2.2 _ hu).mp h
    rw [e] at hc
    exact ⟨((th45 hW L hL).mp hu).1, hc⟩
  · rintro ⟨h1, h2⟩
    apply ((def13 hW).2.2.2 _ ((th45 hW L hL).mpr ⟨h1, hLW⟩)).mpr
    rwa [e]

theorem th51 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (CL_opp_category W hW).carrier)
    (hb : b ∈ (CL_opp_category W hW).carrier) (f : TarskiSet.{u}) :
    f ∈ homSet (CL_opp_category W hW).toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
        WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
          (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f) := by
  rw [← ALTCAT_2.th28 (def13 hW).2.1.1 (def13 hW).2.2.1 ha hb]
  exact th46 hW ((def13 hW).2.1.1.1 a ha) ((def13 hW).2.1.1.1 b hb) f

theorem antiIso_of_adjoints {A B A' B' : AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hA'ne : A'.carrier ≠ (∅ : TarskiSet.{u})) (hB'ne : B'.carrier ≠ (∅ : TarskiSet.{u}))
    (hA' : ALTCAT_3.isCategory A') (hB' : ALTCAT_3.isCategory B')
    (hLA : YELLOW21.isLatticeWise A') (hLB : YELLOW21.isLatticeWise B')
    (hsubA : ALTCAT_2.isSubcategory A A') (hsubB : ALTCAT_2.isSubcategory B B')
    (M N : RelStr.{u} → RelStr.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hobj : ∀ a, a ∈ A'.carrier ↔ a ∈ B'.carrier)
    (hCL : ∀ a, a ∈ A'.carrier → isCL (YELLOW21.latt a))
    (hM : ∀ a b f, a ∈ A'.carrier → b ∈ A'.carrier →
      f ∈ homSet A'.toAltGraph a b →
        M (YELLOW21.latt a) (YELLOW21.latt b) f ∈ homSet B'.toAltGraph b a)
    (hN : ∀ a b f, a ∈ B'.carrier → b ∈ B'.carrier →
      f ∈ homSet B'.toAltGraph a b →
        N (YELLOW21.latt a) (YELLOW21.latt b) f ∈ homSet A'.toAltGraph b a ∧
        M (YELLOW21.latt b) (YELLOW21.latt a) (N (YELLOW21.latt a) (YELLOW21.latt b) f) = f)
    (hinj : ∀ a b f g, a ∈ A'.carrier → b ∈ A'.carrier →
      f ∈ homSet A'.toAltGraph a b → g ∈ homSet A'.toAltGraph a b →
      M (YELLOW21.latt a) (YELLOW21.latt b) f =
        M (YELLOW21.latt a) (YELLOW21.latt b) g → f = g)
    (hcomp : ∀ a b c f g, a ∈ A'.carrier → b ∈ A'.carrier → c ∈ A'.carrier →
      f ∈ homSet A'.toAltGraph a b → g ∈ homSet A'.toAltGraph b c →
      M (YELLOW21.latt a) (YELLOW21.latt c) (RELAT_1.comp f g) =
        RELAT_1.comp (M (YELLOW21.latt b) (YELLOW21.latt c) g)
          (M (YELLOW21.latt a) (YELLOW21.latt b) f))
    (hid : ∀ L : RelStr.{u}, isCL L → M L L (RELAT_1.id L.carrier) = RELAT_1.id L.carrier)
    (hFo : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = a)
    (hFm : ∀ a b, a ∈ A'.carrier → b ∈ A'.carrier →
      ∀ f, f ∈ homSet A'.toAltGraph a b →
        FUNCTOR0.morphMap F a b f = M (YELLOW21.latt a) (YELLOW21.latt b) f) :
    YELLOW20.areAntiIsomorphicUnder F A' B' := by
  obtain ⟨G, hG, hGc, hGo, hGm⟩ := YELLOW18.sch_ContravariantFunctorLambda
    hA'ne hB'ne hA' hB' (fun a => a)
    (fun a b f => M (YELLOW21.latt a) (YELLOW21.latt b) f)
    (fun a ha => (hobj a).mp ha)
    (fun a b ha hb _ f hf => hM a b f ha hb hf)
    (by
      intro a b c ha hb hc _ _ f g hf hg
      rw [YELLOW21.th3 hA' hLA ha hb hc hf hg,
        YELLOW21.th3 hB' hLB ((hobj c).mp hc) ((hobj b).mp hb) ((hobj a).mp ha)
          (hM b c g hb hc hg) (hM a b f ha hb hf)]
      exact hcomp a b c f g ha hb hc hf hg)
    (by
      intro a ha
      rw [cat_id hA' hLA ha, cat_id hB' hLB ((hobj a).mp ha)]
      exact hid _ (hCL a ha))
  refine ⟨hsubA, hsubB, G, hG, hGc, ?_, ?_, ?_⟩
  · apply YELLOW18.sch_ContraBijectiveSch hA'ne hB'ne hA' hB' hG hGc (fun a => a)
      (fun a b f => M (YELLOW21.latt a) (YELLOW21.latt b) f) hGo hGm
    · intro a b _ _ e
      exact e
    · intro a b ha hb _ f g hf hg e
      exact hinj a b f g ha hb hf hg e
    · intro a b ha hb _ f hf
      obtain ⟨hg, he⟩ := hN a b f ha hb hf
      exact ⟨b, a, _, (hobj b).mpr hb, (hobj a).mpr ha, mem_ne hg, hg, rfl, rfl, he.symm⟩
  · intro a ha
    rw [hGo a ha, hFo a (hsubA.1.1 a ha)]
  · intro a b ha hb hab f hf
    rw [hGm a b ha hb hab f hf, hFm a b ha hb f hf]

/-- A subcategory of the INF category on a selected collection of objects,
retaining the Scott-continuous morphisms. -/
def isINFRestriction {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (P : RelStr.{u} → Prop) (A : AltCatStr.{u}) : Prop :=
  A.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_2.isSubcategory (INF_category W hW) A ∧
  (∀ a, a ∈ A.carrier ↔ a ∈ (INF_category W hW).carrier ∧ P (YELLOW21.latt a)) ∧
  ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
    (f ∈ homSet A.toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
      WAYBEL_0.isInfsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f)

/-- The corresponding subcategory of the SUP category. -/
def isSUPRestriction {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    (P : RelStr.{u} → Prop) (B : AltCatStr.{u}) : Prop :=
  B.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_2.isSubcategory (SUP_category W hW) B ∧
  (∀ a, a ∈ B.carrier ↔ a ∈ (SUP_category W hW).carrier ∧ P (YELLOW21.latt a)) ∧
  ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
    (f ∈ homSet B.toAltGraph a b ↔
      FUNCT_2.isFunctionOf f (YELLOW21.latt a).carrier (YELLOW21.latt b).carrier ∧
      WAYBEL_0.isSupsPreserving (YELLOW21.latt a) (YELLOW21.latt b) f ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW21.latt b) (YELLOW21.latt a)
        (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f))

theorem restrictions_antiIso {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W)
    {P : RelStr.{u} → Prop} {A B : AltCatStr.{u}}
    (hA : isINFRestriction hW P A) (hB : isSUPRestriction hW P B) :
    YELLOW20.areAntiIsomorphicUnder (LowerAdjFunctor hW) A B ∧
    YELLOW20.areAntiIsomorphicUnder (UpperAdjFunctor hW) B A := by
  obtain ⟨hAn, hAs, hAo, hAh⟩ := hA
  obtain ⟨hBn, hBs, hBo, hBh⟩ := hB
  have hAc := YELLOW21.subcategory_isCategory (def4 hW).1 hAs
  have hBc := YELLOW21.subcategory_isCategory (def5 hW).1 hBs
  have hAL := YELLOW21.reg_subcategory_latticeWise (def4 hW).1 hAs (def4 hW).2.1
  have hBL := YELLOW21.reg_subcategory_latticeWise (def5 hW).1 hBs (def5 hW).2.1
  have hobj : ∀ a, a ∈ A.carrier ↔ a ∈ B.carrier := by
    intro a
    rw [hAo, hBo]
    exact ⟨fun h => ⟨toSUP hW h.1, h.2⟩, fun h => ⟨toINF hW h.1, h.2⟩⟩
  have hCL : ∀ a, a ∈ A.carrier → isCL (YELLOW21.latt a) :=
    fun a ha => obj_isCL (def4 hW) ((hAo a).mp ha).1
  have hCLB : ∀ a, a ∈ B.carrier → isCL (YELLOW21.latt a) :=
    fun a ha => hCL a ((hobj a).mpr ha)
  have hM : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ homSet A.toAltGraph a b →
        LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f ∈ homSet B.toAltGraph b a := by
    intro a b f ha hb hf
    obtain ⟨h1, h2, h3⟩ := (hAh a b f ha hb).mp hf
    apply (hBh b a _ ((hobj b).mp hb) ((hobj a).mp ha)).mpr
    refine ⟨(def1 (hCL a ha) (hCL b hb).1 h1 h2).1,
      (lm1 (hCL a ha) (hCL b hb) h1 h2).2.2, ?_⟩
    rwa [th10 (hCL a ha) (hCL b hb) h1 h2]
  have hN : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ homSet B.toAltGraph a b →
        UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f ∈ homSet A.toAltGraph b a := by
    intro a b f ha hb hf
    obtain ⟨h1, h2, h3⟩ := (hBh a b f ha hb).mp hf
    exact (hAh b a _ ((hobj b).mpr hb) ((hobj a).mpr ha)).mpr
      ⟨(def2 (hCLB b hb).1 (hCLB a ha) h1 h2).1,
        (lm2 (hCLB a ha) (hCLB b hb) h1 h2).2.2, h3⟩
  have hUL : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ homSet A.toAltGraph a b →
      UpperAdj (YELLOW21.latt b) (YELLOW21.latt a)
        (LowerAdj (YELLOW21.latt a) (YELLOW21.latt b) f) = f := by
    intro a b f ha hb hf
    obtain ⟨h1, h2, _⟩ := (hAh a b f ha hb).mp hf
    exact th10 (hCL a ha) (hCL b hb) h1 h2
  have hLU : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ homSet B.toAltGraph a b →
      LowerAdj (YELLOW21.latt b) (YELLOW21.latt a)
        (UpperAdj (YELLOW21.latt a) (YELLOW21.latt b) f) = f := by
    intro a b f ha hb hf
    obtain ⟨h1, h2, _⟩ := (hBh a b f ha hb).mp hf
    exact th11 (hCLB a ha) (hCLB b hb) h1 h2
  constructor
  · apply antiIso_of_adjoints hAn hBn hAc hBc hAL hBL hAs hBs LowerAdj UpperAdj
      hobj hCL hM
    · intro a b f ha hb hf
      exact ⟨hN a b f ha hb hf, hLU a b f ha hb hf⟩
    · intro a b f g ha hb hf hg e
      rw [← hUL a b f ha hb hf, ← hUL a b g ha hb hg, e]
    · intro a b c f g ha hb hc hf hg
      obtain ⟨f1, f2, _⟩ := (hAh a b f ha hb).mp hf
      obtain ⟨g1, g2, _⟩ := (hAh b c g hb hc).mp hg
      exact th8 (hCL a ha) (hCL b hb) (hCL c hc) f1 g1 f2 g2
    · exact fun L hL => (th7 hL).1
    · exact (def6 hW).2.2.1
    · intro a b ha hb f hf
      have hf' := ALTCAT_2.th31 hAs.1 ha hb f hf
      exact (def6 hW).2.2.2 a b (hAs.1.1 a ha) (hAs.1.1 b hb) (mem_ne hf') f hf'
  · apply antiIso_of_adjoints hBn hAn hBc hAc hBL hAL hBs hAs UpperAdj LowerAdj
      (fun a => (hobj a).symm) hCLB hN
    · intro a b f ha hb hf
      exact ⟨hM a b f ha hb hf, hUL a b f ha hb hf⟩
    · intro a b f g ha hb hf hg e
      rw [← hLU a b f ha hb hf, ← hLU a b g ha hb hg, e]
    · intro a b c f g ha hb hc hf hg
      obtain ⟨f1, f2, _⟩ := (hBh a b f ha hb).mp hf
      obtain ⟨g1, g2, _⟩ := (hBh b c g hb hc).mp hg
      exact th9 (hCLB a ha) (hCLB b hb) (hCLB c hc) f1 g1 f2 g2
    · exact fun L hL => (th7 hL).2
    · exact (def7 hW).2.2.1
    · intro a b ha hb f hf
      have hf' := ALTCAT_2.th31 hBs.1 ha hb f hf
      exact (def7 hW).2.2.2 a b (hBs.1.1 a ha) (hBs.1.1 b hb) (mem_ne hf') f hf'

theorem SC_SO_antiIso {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (LowerAdjFunctor hW)
        (INF_SC_category W hW) (SUP_SO_category W hW) ∧
    YELLOW20.areAntiIsomorphicUnder (UpperAdjFunctor hW)
        (SUP_SO_category W hW) (INF_SC_category W hW) := by
  apply restrictions_antiIso hW (P := fun _ => True)
  · refine ⟨(def10 hW).1, (def10 hW).2.1, ?_, fun _ _ f ha hb => th44 hW ha hb f⟩
    intro a
    exact ⟨fun h => ⟨(def10 hW).2.1.1.1 a h, trivial⟩,
      fun h => (def10 hW).2.2.1 a h.1⟩
  · refine ⟨(def11 hW).1, (def11 hW).2.1, ?_, fun _ _ f ha hb => th46 hW ha hb f⟩
    intro a
    exact ⟨fun h => ⟨(def11 hW).2.1.1.1 a h, trivial⟩,
      fun h => (def11 hW).2.2.1 a h.1⟩

theorem th52 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (LowerAdjFunctor hW)
      (INF_SC_category W hW) (SUP_SO_category W hW) :=
  (SC_SO_antiIso hW).1

theorem th53 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (UpperAdjFunctor hW)
      (SUP_SO_category W hW) (INF_SC_category W hW) :=
  (SC_SO_antiIso hW).2

theorem CL_antiIso {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (LowerAdjFunctor hW)
        (CL_category W hW) (CL_opp_category W hW) ∧
    YELLOW20.areAntiIsomorphicUnder (UpperAdjFunctor hW)
        (CL_opp_category W hW) (CL_category W hW) := by
  apply restrictions_antiIso hW (P := WAYBEL_3.isContinuous)
  · refine ⟨(def12 hW).1,
      ALTCAT_4.th36 (def4 hW).1.2.2 (def10 hW).2.1 (def12 hW).2.1, ?_,
      fun _ _ f ha hb => th49 hW ha hb f⟩
    intro a
    constructor
    · intro h
      have h1 := (def12 hW).2.1.1.1 a h
      exact ⟨(def10 hW).2.1.1.1 a h1, ((def12 hW).2.2.2 a h1).mp h⟩
    · rintro ⟨h1, h2⟩
      exact ((def12 hW).2.2.2 a ((def10 hW).2.2.1 a h1)).mpr h2
  · refine ⟨(def13 hW).1,
      ALTCAT_4.th36 (def5 hW).1.2.2 (def11 hW).2.1 (def13 hW).2.1, ?_,
      fun _ _ f ha hb => th51 hW ha hb f⟩
    intro a
    constructor
    · intro h
      have h1 := (def13 hW).2.1.1.1 a h
      exact ⟨(def11 hW).2.1.1.1 a h1, ((def13 hW).2.2.2 a h1).mp h⟩
    · rintro ⟨h1, h2⟩
      exact ((def13 hW).2.2.2 a ((def11 hW).2.2.1 a h1)).mpr h2

theorem th54 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (LowerAdjFunctor hW)
      (CL_category W hW) (CL_opp_category W hW) :=
  (CL_antiIso hW).1

theorem th55 {W : TarskiSet.{u}} (hW : YELLOW21.hasNonemptyElement W) :
    YELLOW20.areAntiIsomorphicUnder (UpperAdjFunctor hW)
      (CL_opp_category W hW) (CL_category W hW) :=
  (CL_antiIso hW).2

theorem const_image {S T : RelStr.{u}} {t X : TarskiSet.{u}} (ht : t ∈ T.carrier)
    (hX : X ⊆ S.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.image (FUNCOP_1.mapsTo S.carrier t) X = TARSKI.singleton t := by
  have hf := const_functionOf (A := S.carrier) ht
  apply TARSKI.th1
  intro y
  rw [image_mem (S := S) (T := T) (mem_ne ht) hf hX, TARSKI.singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact FUNCOP_1.th7 (hX x hx)
  · intro hy
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    exact ⟨x, hx, hy.trans (FUNCOP_1.th7 (hX x hx)).symm⟩

theorem image_empty (f : TarskiSet.{u}) :
    RELAT_1.image f (∅ : TarskiSet.{u}) = ∅ := by
  apply TARSKI.th1
  intro y
  constructor
  · intro hy
    obtain ⟨x, _, hx⟩ := (RELAT_1.def13 _ _ _).mp hy
    exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  · intro hy
    exact False.elim ((XBOOLE_0.empty_iff y).mp hy)

theorem th40 {S T : RelStr.{u}} (hr : ORDERS_2.isReflexive T)
    (ha : ORDERS_2.isAntisymmetric T) {t X : TarskiSet.{u}} (ht : t ∈ T.carrier)
    (hX : X ⊆ S.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.preservesSupOf S T (FUNCOP_1.mapsTo S.carrier t) X ∧
    WAYBEL_0.preservesInfOf S T (FUNCOP_1.mapsTo S.carrier t) X := by
  constructor
  · intro h
    rw [const_image ht hX hne, FUNCOP_1.th7 (YELLOW_0.def9 h).1]
    exact ⟨(YELLOW_0.th38 hr ha ht).1, (YELLOW_0.th39 hr ha ht).1⟩
  · intro h
    rw [const_image ht hX hne, FUNCOP_1.th7 (YELLOW_0.def10 h).1]
    exact ⟨(YELLOW_0.th38 hr ha ht).2, (YELLOW_0.th39 hr ha ht).2⟩

theorem th41 {S T : RelStr.{u}} (hl : YELLOW_0.isLowerBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    WAYBEL_0.isSupsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T)) := by
  have hb := YELLOW_0.th42 hl ha
  have hbt : YELLOW_0.Bottom T ∈ T.carrier := (YELLOW_0.def9 hb.1).1
  intro X hX h
  by_cases hne : X = (∅ : TarskiSet.{u})
  · subst hne
    rw [image_empty, FUNCOP_1.th7 (YELLOW_0.def9 h).1]
    exact ⟨hb.1, rfl⟩
  · exact (th40 hr ha hbt hX hne).1 h

theorem th42 {S T : RelStr.{u}} (hu : YELLOW_0.isUpperBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    WAYBEL_0.isInfsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)) := by
  have hb := YELLOW_0.th43 hu ha
  have hbt : YELLOW_0.Top T ∈ T.carrier := (YELLOW_0.def10 hb.1).1
  intro X hX h
  by_cases hne : X = (∅ : TarskiSet.{u})
  · subst hne
    rw [image_empty, FUNCOP_1.th7 (YELLOW_0.def10 h).1]
    exact ⟨hb.1, rfl⟩
  · exact (th40 hr ha hbt hX hne).2 h

/-- Cluster registration: the constant top map preserves directed suprema and infima. -/
theorem reg_const_Top {S T : RelStr.{u}} (hu : YELLOW_0.isUpperBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    WAYBEL_0.isDirectedSupsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)) ∧
    WAYBEL_0.isInfsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)) := by
  have ht : YELLOW_0.Top T ∈ T.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th43 hu ha).1).1
  exact ⟨fun _ hX hne _ => (th40 hr ha ht hX hne).1, th42 hu hr ha⟩

/-- Cluster registration: the constant bottom map preserves filtered infima and suprema. -/
theorem reg_const_Bottom {S T : RelStr.{u}} (hl : YELLOW_0.isLowerBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    WAYBEL_0.isFilteredInfsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T)) ∧
    WAYBEL_0.isSupsPreserving S T (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T)) := by
  have ht : YELLOW_0.Bottom T ∈ T.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1
  exact ⟨fun _ hX hne _ => (th40 hr ha ht hX hne).2, th41 hl hr ha⟩

/-- Cluster registration: existence of a directed-supremum-preserving and
infimum-preserving map into an upper-bounded structure. -/
theorem reg_exists_directedSups_infs {S T : RelStr.{u}} (hu : YELLOW_0.isUpperBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving S T f ∧ WAYBEL_0.isInfsPreserving S T f :=
  ⟨_, const_functionOf (YELLOW_0.def10 (YELLOW_0.th43 hu ha).1).1,
    reg_const_Top hu hr ha⟩

/-- Cluster registration: existence of a filtered-infimum-preserving and
supremum-preserving map into a lower-bounded structure. -/
theorem reg_exists_filteredInfs_sups {S T : RelStr.{u}} (hl : YELLOW_0.isLowerBounded T)
    (hr : ORDERS_2.isReflexive T) (ha : ORDERS_2.isAntisymmetric T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
      WAYBEL_0.isFilteredInfsPreserving S T f ∧ WAYBEL_0.isSupsPreserving S T f :=
  ⟨_, const_functionOf (YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1,
    reg_const_Bottom hl hr ha⟩

/-- WAYBEL34:def 14 — a map preserving compact elements. -/
def isCompactPreserving (S T : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ s, s ∈ S.carrier → WAYBEL_3.isCompact S s →
    WAYBEL_3.isCompact T (FUNCT_1.apply f s)

theorem th56 {S T : RelStr.{u}} {d : TarskiSet.{u}}
    (h : isWaybelowPreserving T S d) : isCompactPreserving T S d :=
  fun s hs hc => h s s hs hs hc

theorem th57 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hs : WAYBEL_0.isSupsPreserving T S d) (halg : WAYBEL_8.isAlgebraic T)
    (hc : isCompactPreserving T S d) : isWaybelowPreserving T S d := by
  have hm := ((WAYBEL_1.th17 hS.1.1.1 hT.1.1.1 hS.1.2.2 hT.1.2.2 hT.2 hd).mp hs).1
  intro x y hx hy hxy
  obtain ⟨k, hk, hxk, hky⟩ := ((WAYBEL_8.th7 hT.1).mp halg).2 x y hx hy hxy
  obtain ⟨hkT, hkc⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
  exact WAYBEL_3.th2 hS.1.2.2.2.1
    (FUNCT_2.th5 hd hS.1.1.1 hx) (FUNCT_2.th5 hd hS.1.1.1 hkT)
    (FUNCT_2.th5 hd hS.1.1.1 hkT) (FUNCT_2.th5 hd hS.1.1.1 hy)
    (hm x k hx hkT hxk) (hc k hkT hkc) (hm k y hkT hy hky)

theorem th58 {R S T : RelStr.{u}}
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f R.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (h1 : WAYBEL_0.preservesSupOf R S f X)
    (h2 : WAYBEL_0.preservesSupOf S T g (RELAT_1.image f X)) :
    WAYBEL_0.preservesSupOf R T (RELAT_1.comp f g) X := by
  intro hex
  obtain ⟨h3, h4⟩ := h1 hex
  obtain ⟨h5, h6⟩ := h2 h3
  rw [RELAT_1.th126]
  refine ⟨h5, ?_⟩
  rw [h6, h4, FUNCT_1.th13 hf.1.1.2 hg.1.1.2]
  rw [FUNCT_2.functionOf_dom_eq hf hSn]
  exact (YELLOW_0.def9 hex).1

theorem empty_sub (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ⊆ A :=
  fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)

theorem upair_sub {A x y : TarskiSet.{u}} (hx : x ∈ A) (hy : y ∈ A) :
    TARSKI.upair x y ⊆ A :=
  fun _ hw => ((TARSKI.def2 x y _).mp hw).elim (fun e => e ▸ hx) (fun e => e ▸ hy)

/-- WAYBEL34:def 15 — a map preserving suprema of finite sets. -/
def isFiniteSupsPreserving (S T : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → FINSET_1.isFinite X → WAYBEL_0.preservesSupOf S T f X

/-- WAYBEL34:def 16 — a map preserving the supremum of the empty set. -/
def isBottomPreserving (S T : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  WAYBEL_0.preservesSupOf S T f ∅

theorem th59 {R S T : RelStr.{u}}
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u})) {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f R.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (h1 : isFiniteSupsPreserving R S f) (h2 : isFiniteSupsPreserving S T g) :
    isFiniteSupsPreserving R T (RELAT_1.comp f g) :=
  fun _ hX hfin => th58 hSn hf hg (h1 _ hX hfin)
    (h2 _ (image_sub hSn hf hX) (FINSET_1.image_isFinite hf.1.1 hfin))

/-- WAYBEL34:def 17 — bottom preservation as preservation of the bottom element. -/
theorem def17 {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (hS : YELLOW_0.isLowerBounded S) (hT : YELLOW_0.isLowerBounded T)
    (haS : ORDERS_2.isAntisymmetric S) (haT : ORDERS_2.isAntisymmetric T) :
    isBottomPreserving S T f ↔
      FUNCT_1.apply f (YELLOW_0.Bottom S) = YELLOW_0.Bottom T := by
  constructor
  · intro h
    have := (h (YELLOW_0.th42 hS haS).1).2
    rw [image_empty] at this
    exact this.symm
  · intro h _
    rw [image_empty]
    exact ⟨(YELLOW_0.th42 hT haT).1, h.symm⟩

/-- WAYBEL34:def 18 — a substructure closed under finite suprema. -/
def isFiniteSupsInheriting (L S : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → FINSET_1.isFinite X →
    YELLOW_0.exSupOf X L → YELLOW_0.sup X L ∈ S.carrier

/-- WAYBEL34:def 19 — a substructure containing the bottom element. -/
def isBottomInheriting (L S : RelStr.{u}) : Prop :=
  YELLOW_0.Bottom L ∈ S.carrier

/-- Cluster registration: supremum-preserving maps preserve bottom. -/
theorem reg_sups_bottomPreserving {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (h : WAYBEL_0.isSupsPreserving S T f) : isBottomPreserving S T f :=
  h _ (empty_sub _)

/-- Cluster registration: finite-supremum-inheriting substructures inherit bottom and joins. -/
theorem reg_finiteSupsInheriting {L S : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    (h : isFiniteSupsInheriting L S) :
    isBottomInheriting L S ∧ YELLOW_0.isJoinInheriting L S :=
  ⟨h _ (empty_sub _) FINSET_1.empty_isFinite (YELLOW_0.th42 hl ha).1,
   fun x y hx hy => h _ (upair_sub hx hy) (FINSET_1.upair_isFinite x y)⟩

/-- Cluster registration: supremum-inheriting substructures inherit finite suprema. -/
theorem reg_supsInheriting_finite {L S : RelStr.{u}}
    (h : YELLOW_0.isSupsInheriting L S) : isFiniteSupsInheriting L S :=
  fun X hX _ => h X hX

/-- Cluster registration: existence of a supremum-preserving map into a lower-bounded poset. -/
theorem reg_exists_supsPreserving {S T : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded T) (hT : ORDERS_2.isPoset T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧ WAYBEL_0.isSupsPreserving S T f :=
  ⟨_, const_functionOf (YELLOW_0.def9 (YELLOW_0.th42 hl hT.2.2).1).1,
    th41 hl hT.1 hT.2.2⟩

/-- Cluster registration: a bottom-inheriting full substructure is nonempty and lower-bounded. -/
theorem reg_bottomInheriting {L S : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S)
    (hb : isBottomInheriting L S) :
    S.carrier ≠ (∅ : TarskiSet.{u}) ∧ YELLOW_0.isLowerBounded S := by
  refine ⟨mem_ne hb, YELLOW_0.Bottom L, hb, ?_⟩
  intro y hy _
  exact YELLOW_0.th60 hf (YELLOW_0.th44 hl ha (hS.1 y hy)) hb hy

/-- Cluster registration: existence of a full substructure inheriting suprema and bottom. -/
theorem reg_exists_supsInheriting {L : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    ∃ S : RelStr.{u}, YELLOW_0.isSubRelStr L S ∧ YELLOW_0.isFull L S ∧
      S.carrier ≠ (∅ : TarskiSet.{u}) ∧ YELLOW_0.isSupsInheriting L S ∧
      isFiniteSupsInheriting L S ∧ isBottomInheriting L S := by
  have hb : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1
  have hsub : L.carrier ⊆ L.carrier := fun _ h => h
  obtain ⟨h1, h2, _⟩ := YELLOW_0.def15 (L := L) hsub
  refine ⟨YELLOW_0.subrelstr L L.carrier, h1, h2, mem_ne hb, ?_, ?_, hb⟩
  · intro X _ h
    exact (YELLOW_0.def9 h).1
  · intro X _ _ h
    exact (YELLOW_0.def9 h).1

theorem th60 {L S : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S)
    (hb : isBottomInheriting L S) :
    YELLOW_0.Bottom S = YELLOW_0.Bottom L := by
  have hSla := (reg_bottomInheriting hl ha hS hf hb).2
  have haS : ORDERS_2.isAntisymmetric S := by
    exact YELLOW_0.subRelStr_isAntisymmetric hS ha
  have hs := YELLOW_0.def9 (YELLOW_0.th42 hSla haS).1
  have h1 : ORDERS_2.le L (YELLOW_0.Bottom S) (YELLOW_0.Bottom L) :=
    YELLOW_0.th59 hS (YELLOW_0.th44 hSla haS hb)
  have h2 : ORDERS_2.le L (YELLOW_0.Bottom L) (YELLOW_0.Bottom S) :=
    YELLOW_0.th44 hl ha (hS.1 _ hs.1)
  exact ha _ _ (hS.1 _ hs.1) (hS.1 _ hb) h1 h2

theorem insert_upper_iff {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {B x : TarskiSet.{u}} (_hB : B ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hex : YELLOW_0.exSupOf B L) {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    LATTICE3.isSetLEThan L (B ∪ TARSKI.singleton x) a ↔
      LATTICE3.isSetLEThan L (TARSKI.upair (YELLOW_0.sup B L) x) a := by
  have hs := YELLOW_0.def9 hex
  constructor
  · intro h z _ hz
    rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · apply hs.2.2.1 a ha
      intro y hy hyB
      exact h y hy ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hyB))
    · exact h z hx ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl)))
  · intro h z hz hzin
    rcases (XBOOLE_0.def3 _ _ _).mp hzin with hzB | hzx
    · exact hL.2.1 z _ a hz hs.1 ha (hs.2.1 z hz hzB)
        (h _ hs.1 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
    · have e := (TARSKI.singleton_iff _ _).mp hzx
      subst e
      exact h _ hx ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))

theorem pair_exSup {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hsup : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.exSupOf (TARSKI.upair x y) L := by
  obtain ⟨z, hz, hxz, hyz, hl⟩ := hsup.2 x y hx hy
  apply (YELLOW_0.th15 hL.2.2 _).mpr
  refine ⟨z, hz, ?_, ?_⟩
  · intro w _ hw
    rcases (TARSKI.def2 _ _ _).mp hw with rfl | rfl
    · exact hxz
    · exact hyz
  · intro b hb h
    exact hl b hb (h x hx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
      (h y hy ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))

theorem insert_sup {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hsup : LATTICE3.withSuprema L)
    {B x : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hex : YELLOW_0.exSupOf B L) :
    YELLOW_0.exSupOf (B ∪ TARSKI.singleton x) L ∧
      YELLOW_0.sup (B ∪ TARSKI.singleton x) L =
        YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup B L) x) L := by
  have hp := pair_exSup hL hsup (YELLOW_0.def9 hex).1 hx
  have hi : ∀ a, a ∈ L.carrier →
      (LATTICE3.isSetLEThan L (TARSKI.upair (YELLOW_0.sup B L) x) a ↔
        LATTICE3.isSetLEThan L (B ∪ TARSKI.singleton x) a) :=
    fun _ ha => (insert_upper_iff hL hB hx hex ha).symm
  exact ⟨YELLOW_0.th46 hi hp, (YELLOW_0.th47 hp hi).symm⟩

/-- Cluster registration: bottom- and join-inheriting full substructures inherit finite suprema. -/
theorem reg_bottom_join_finiteSups {L S : RelStr.{u}}
    (hL : ORDERS_2.isPoset L) (hsup : LATTICE3.withSuprema L)
    (hl : YELLOW_0.isLowerBounded L)
    (hS : YELLOW_0.isSubRelStr L S)
    (hb : isBottomInheriting L S) (hj : YELLOW_0.isJoinInheriting L S) :
    isFiniteSupsInheriting L S := by
  intro X hX hfin _
  have hall : YELLOW_0.exSupOf X L ∧ YELLOW_0.sup X L ∈ S.carrier := by
    apply FINSET_1.sch_Finite
      (fun B => YELLOW_0.exSupOf B L ∧ YELLOW_0.sup B L ∈ S.carrier) hfin
    · exact ⟨(YELLOW_0.th42 hl hL.2.2).1, hb⟩
    · intro x B hx hB ih
      have hxS := hX x hx
      have hBL : B ⊆ L.carrier := fun y hy => hS.1 y (hX y (hB y hy))
      obtain ⟨h1, h2⟩ := insert_sup hL hsup hBL (hS.1 x hxS) ih.1
      refine ⟨h1, ?_⟩
      rw [h2]
      exact hj _ _ ih.2 hxS (pair_exSup hL hsup (YELLOW_0.def9 ih.1).1 (hS.1 x hxS))
  exact hall.2

theorem th61 {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (h : isFiniteSupsPreserving S T f) :
    WAYBEL_0.isJoinPreserving S T f ∧ isBottomPreserving S T f :=
  ⟨fun x y hx hy => h _ (upair_sub hx hy) (FINSET_1.upair_isFinite x y),
   h _ (empty_sub _) FINSET_1.empty_isFinite⟩

theorem image_insert {S T : RelStr.{u}} {f B x : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (_hB : B ⊆ S.carrier) (hx : x ∈ S.carrier) :
    RELAT_1.image f (B ∪ TARSKI.singleton x) =
      RELAT_1.image f B ∪ TARSKI.singleton (FUNCT_1.apply f x) := by
  rw [RELAT_1.th120]
  congr 1
  have hs : TARSKI.singleton x ⊆ S.carrier :=
    fun y hy => (TARSKI.singleton_iff _ _).mp hy ▸ hx
  apply TARSKI.th1
  intro y
  rw [image_mem hT hf hs, TARSKI.singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [(TARSKI.singleton_iff _ _).mp hz]
  · intro h
    exact ⟨x, (TARSKI.singleton_iff _ _).mpr rfl, h⟩

theorem finite_exSup {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hsup : LATTICE3.withSuprema L) (hl : YELLOW_0.isLowerBounded L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hfin : FINSET_1.isFinite X) :
    YELLOW_0.exSupOf X L := by
  by_cases he : X = (∅ : TarskiSet.{u})
  · subst he
    exact (YELLOW_0.th42 hl hL.2.2).1
  · exact (YELLOW_0.th54 hsup.1 hL.1 hL.2.1 hL.2.2).mp hsup X hfin he hX

theorem th62 {S T : RelStr.{u}}
    (hS : ORDERS_2.isPoset S) (hT : ORDERS_2.isPoset T)
    (hSs : LATTICE3.withSuprema S) (hTs : LATTICE3.withSuprema T)
    (hSl : YELLOW_0.isLowerBounded S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hj : WAYBEL_0.isJoinPreserving S T f) (hb : isBottomPreserving S T f) :
    isFiniteSupsPreserving S T f := by
  intro X hX hfin
  have hall : YELLOW_0.exSupOf X S ∧ WAYBEL_0.preservesSupOf S T f X := by
    apply FINSET_1.sch_Finite
      (fun B => YELLOW_0.exSupOf B S ∧ WAYBEL_0.preservesSupOf S T f B) hfin
    · exact ⟨(YELLOW_0.th42 hSl hS.2.2).1, hb⟩
    · intro x B hx hBX ih
      have hxS := hX x hx
      have hB : B ⊆ S.carrier := fun y hy => hX y (hBX y hy)
      obtain ⟨h1, h2⟩ := insert_sup hS hSs hB hxS ih.1
      refine ⟨h1, ?_⟩
      intro _
      obtain ⟨h3, h4⟩ := ih.2 ih.1
      have hsS := (YELLOW_0.def9 ih.1).1
      have hp := hj _ _ hsS hxS (pair_exSup hS hSs hsS hxS)
      obtain ⟨h5, h6⟩ := insert_sup hT hTs (image_sub hTs.1 hf hB) (FUNCT_2.th5 hf hTs.1 hxS) h3
      rw [image_insert hTs.1 hf hB hxS]
      refine ⟨h5, ?_⟩
      rw [h6, h4, h2]
      have him : RELAT_1.image f (TARSKI.upair (YELLOW_0.sup B S) x) =
          TARSKI.upair (FUNCT_1.apply f (YELLOW_0.sup B S)) (FUNCT_1.apply f x) := by
        apply TARSKI.th1
        intro y
        rw [image_mem hTs.1 hf (upair_sub hsS hxS), TARSKI.def2]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨_, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), rfl⟩
          · exact ⟨_, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), rfl⟩
      rw [← him]
      exact hp.2
  exact hall.2

/-- Cluster registration: supremum-preserving maps preserve finite suprema. -/
theorem reg_sups_finiteSups {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (h : WAYBEL_0.isSupsPreserving S T f) : isFiniteSupsPreserving S T f :=
  fun X hX _ => h X hX

/-- Cluster registration: finite-supremum-preserving maps preserve joins and bottom. -/
theorem reg_finiteSups_join_bottom {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (h : isFiniteSupsPreserving S T f) :
    WAYBEL_0.isJoinPreserving S T f ∧ isBottomPreserving S T f :=
  th61 h

/-- Cluster registration: existence of a map preserving all and finite suprema. -/
theorem reg_exists_sups_finiteSups {S T : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded T) (hr : ORDERS_2.isReflexive T)
    (ha : ORDERS_2.isAntisymmetric T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
      WAYBEL_0.isSupsPreserving S T f ∧ isFiniteSupsPreserving S T f :=
  ⟨_, const_functionOf (YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1,
    th41 hl hr ha, reg_sups_finiteSups (th41 hl hr ha)⟩

theorem compact_bottom {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) :
    isBottomInheriting L (WAYBEL_8.CompactSublatt L) :=
  WAYBEL_8.mem_CompactSublatt.mpr
    ⟨(YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1, WAYBEL_3.th4 ha hl _⟩

/-- Cluster registration: the substructure of compact elements is lower-bounded. -/
theorem reg_CompactSublatt_lowerBounded {L : RelStr.{u}}
    (hl : YELLOW_0.isLowerBounded L) (hL : ORDERS_2.isPoset L) :
    YELLOW_0.isLowerBounded (WAYBEL_8.CompactSublatt L) :=
  (reg_bottomInheriting hl hL.2.2 (WAYBEL_8.CompactSublatt_isSubRelStr L)
    (WAYBEL_8.CompactSublatt_isFull L) (compact_bottom hl hL.2.2)).2

theorem th63 {S T S9 T9 : RelStr.{u}} {f : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hS9 : YELLOW_0.isSubRelStr S S9)
    (himg : RELAT_1.image f S9.carrier ⊆ T9.carrier) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict f S9.carrier) S9.carrier T9.carrier :=
  FUNCT_2.th101 hT hf hS9.1 himg

theorem restrict_image {f A X : TarskiSet.{u}} (hX : X ⊆ A) :
    RELAT_1.image (RELAT_1.restrict f A) X = RELAT_1.image f X := by
  apply TARSKI.th1
  intro y
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨x, hx, hxX⟩
    exact ⟨x, ((RELAT_1.def11 _ _ _ _).mp hx).2, hxX⟩
  · rintro ⟨x, hx, hxX⟩
    exact ⟨x, (RELAT_1.def11 _ _ _ _).mpr ⟨hX x hxX, hx⟩, hxX⟩

theorem restrict_preservesSup {S T S9 T9 : RelStr.{u}} {f X : TarskiSet.{u}}
    (hS : ORDERS_2.isPoset S) (hT : ORDERS_2.isPoset T)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hS9 : YELLOW_0.isSubRelStr S S9) (hS9f : YELLOW_0.isFull S S9)
    (hT9 : YELLOW_0.isSubRelStr T T9) (hT9f : YELLOW_0.isFull T T9)
    (hX : X ⊆ S9.carrier)
    (hex : YELLOW_0.exSupOf X S)
    (hSi : YELLOW_0.sup X S ∈ S9.carrier)
    (hXT : RELAT_1.image f X ⊆ T9.carrier)
    (hTi : YELLOW_0.sup (RELAT_1.image f X) T ∈ T9.carrier)
    (hp : WAYBEL_0.preservesSupOf S T f X) :
    WAYBEL_0.preservesSupOf S9 T9 (RELAT_1.restrict f S9.carrier) X := by
  intro _
  obtain ⟨h1, h2⟩ := hp hex
  have eS := YELLOW_0.th64 hS.2.1 hS9 hS9f hX hex hSi
  have eT := YELLOW_0.th64 hT.2.1 hT9 hT9f hXT h1 hTi
  rw [restrict_image hX, eS.2, FUNCT_1.th49 hf.1.1.2 hSi]
  exact ⟨eT.1, eT.2.trans h2⟩

theorem th64 {S T S9 T9 : RelStr.{u}} {f g : TarskiSet.{u}}
    (hS : WAYBEL_0.isLATTICE S) (hT : WAYBEL_0.isLATTICE T)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hj : WAYBEL_0.isJoinPreserving S T f)
    (hS9 : YELLOW_0.isSubRelStr S S9) (hS9f : YELLOW_0.isFull S S9)
    (hT9 : YELLOW_0.isSubRelStr T T9) (hT9f : YELLOW_0.isFull T T9)
    (hS9j : YELLOW_0.isJoinInheriting S S9) (hT9j : YELLOW_0.isJoinInheriting T T9)
    (hg : FUNCT_2.isFunctionOf g S9.carrier T9.carrier)
    (he : g = RELAT_1.restrict f S9.carrier) :
    WAYBEL_0.isJoinPreserving S9 T9 g := by
  subst he
  intro x y hx hy _
  have hxS := hS9.1 x hx
  have hyS := hS9.1 y hy
  have hX := upair_sub hx hy
  have hex := pair_exSup hS.2.2 hS.2.1 hxS hyS
  have hp := hj x y hxS hyS
  obtain ⟨h1, _⟩ := hp hex
  have hXT : RELAT_1.image f (TARSKI.upair x y) ⊆ T9.carrier := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (image_mem hT.1.1 hf (upair_sub hxS hyS)).mp hz
    have hw9 := hX w hw
    have hT9n : T9.carrier ≠ (∅ : TarskiSet.{u}) := by
      intro e
      have hr := hg.1.2
      have hpair : TARSKI.pair w (FUNCT_1.apply (RELAT_1.restrict f S9.carrier) w) ∈
          RELAT_1.restrict f S9.carrier := by
        apply (RELAT_1.def11 _ _ _ _).mpr
        exact ⟨hw9, (FUNCT_1.th1 hf.1.1.2).mpr
          ⟨(FUNCT_2.functionOf_dom_eq hf hT.1.1).symm ▸ hS9.1 w hw9, FUNCT_1.th49 hf.1.1.2 hw9⟩⟩
      have := (ZFMISC_1.th87.mp (hr _ hpair)).2
      rw [e] at this
      exact (XBOOLE_0.empty_iff _).mp this
    rw [← FUNCT_1.th49 hf.1.1.2 hw9]
    exact FUNCT_2.th5 hg hT9n hw9
  have hTi : YELLOW_0.sup (RELAT_1.image f (TARSKI.upair x y)) T ∈ T9.carrier := by
    have him : RELAT_1.image f (TARSKI.upair x y) =
        TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
      apply TARSKI.th1
      intro z
      rw [image_mem hT.1.1 hf (upair_sub hxS hyS), TARSKI.def2]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (TARSKI.def2 _ _ _).mp hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), rfl⟩
        · exact ⟨y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), rfl⟩
    have hfx := hXT _ ((image_mem hT.1.1 hf (upair_sub hxS hyS)).mpr
      ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), rfl⟩)
    have hfy := hXT _ ((image_mem hT.1.1 hf (upair_sub hxS hyS)).mpr
      ⟨y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), rfl⟩)
    rw [him]
    apply hT9j _ _ hfx hfy
    rwa [← him]
  exact restrict_preservesSup hS.2.2 hT.2.2 hf hS9 hS9f hT9 hT9f hX hex
    (hS9j x y hx hy hex) hXT hTi hp
    (YELLOW_0.th64 hS.2.2.2.1 hS9 hS9f hX hex (hS9j x y hx hy hex)).1

theorem th65 {S T S9 T9 : RelStr.{u}} {f g : TarskiSet.{u}}
    (hS : WAYBEL_0.isLATTICE S) (hT : WAYBEL_0.isLATTICE T)
    (hSl : YELLOW_0.isLowerBounded S)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hfin : isFiniteSupsPreserving S T f)
    (hS9 : YELLOW_0.isSubRelStr S S9) (hS9f : YELLOW_0.isFull S S9)
    (hT9 : YELLOW_0.isSubRelStr T T9) (hT9f : YELLOW_0.isFull T T9)
    (hS9i : isFiniteSupsInheriting S S9) (hT9i : isFiniteSupsInheriting T T9)
    (hg : FUNCT_2.isFunctionOf g S9.carrier T9.carrier)
    (he : g = RELAT_1.restrict f S9.carrier) :
    isFiniteSupsPreserving S9 T9 g := by
  subst he
  intro X hX hXfin _
  have hXS : X ⊆ S.carrier := fun x hx => hS9.1 x (hX x hx)
  have hex := finite_exSup hS.2.2 hS.2.1 hSl hXS hXfin
  have hp := hfin X hXS hXfin
  have hXT : RELAT_1.image f X ⊆ T9.carrier := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (image_mem hT.1.1 hf hXS).mp hz
    have hw9 := hX w hw
    have hpair : TARSKI.pair w (FUNCT_1.apply (RELAT_1.restrict f S9.carrier) w) ∈
        RELAT_1.restrict f S9.carrier := by
      apply (RELAT_1.def11 _ _ _ _).mpr
      exact ⟨hw9, (FUNCT_1.th1 hf.1.1.2).mpr
        ⟨(FUNCT_2.functionOf_dom_eq hf hT.1.1).symm ▸ hS9.1 w hw9, FUNCT_1.th49 hf.1.1.2 hw9⟩⟩
    have hm := (ZFMISC_1.th87.mp (hg.1.2 _ hpair)).2
    rwa [FUNCT_1.th49 hf.1.1.2 hw9] at hm
  exact restrict_preservesSup hS.2.2 hT.2.2 hf hS9 hS9f hT9 hT9f hX hex
    (hS9i X hX hXfin hex) hXT
    (hT9i _ hXT (FINSET_1.image_isFinite hf.1.1 hXfin) (hp hex).1) hp (by
      have e := YELLOW_0.th64 hS.2.2.2.1 hS9 hS9f hX hex (hS9i X hX hXfin hex)
      exact e.1)

/-- Cluster registration: compact elements inherit finite suprema. -/
theorem reg_CompactSublatt_finiteSups {L : RelStr.{u}} (hL : isCL L) :
    isFiniteSupsInheriting L (WAYBEL_8.CompactSublatt L) := by
  have hl := (YELLOW_0.complete_isBounded hL.2).1
  obtain ⟨hj, hb⟩ := WAYBEL_8.th3 hL.1.2.2 hL.1.2.1 hl
  exact reg_bottom_join_finiteSups hL.1.2.2 hL.1.2.1 hl
    (WAYBEL_8.CompactSublatt_isSubRelStr L) hb hj

theorem th66 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    {d : TarskiSet.{u}} (hd : FUNCT_2.isFunctionOf d T.carrier S.carrier)
    (hs : WAYBEL_0.isSupsPreserving T S d) :
    isCompactPreserving T S d ↔
      FUNCT_2.isFunctionOf (RELAT_1.restrict d (WAYBEL_8.CompactSublatt T).carrier)
        (WAYBEL_8.CompactSublatt T).carrier (WAYBEL_8.CompactSublatt S).carrier ∧
      isFiniteSupsPreserving (WAYBEL_8.CompactSublatt T) (WAYBEL_8.CompactSublatt S)
        (RELAT_1.restrict d (WAYBEL_8.CompactSublatt T).carrier) := by
  constructor
  · intro hc
    have himg : RELAT_1.image d (WAYBEL_8.CompactSublatt T).carrier ⊆
        (WAYBEL_8.CompactSublatt S).carrier := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (image_mem hS.1.1.1 hd
        (WAYBEL_8.CompactSublatt_isSubRelStr T).1).mp hy
      obtain ⟨hxT, hxc⟩ := WAYBEL_8.mem_CompactSublatt.mp hx
      exact WAYBEL_8.mem_CompactSublatt.mpr ⟨FUNCT_2.th5 hd hS.1.1.1 hxT, hc x hxT hxc⟩
    have hg := th63 hS.1.1.1 hd (WAYBEL_8.CompactSublatt_isSubRelStr T) himg
    exact ⟨hg, th65 hT.1 hS.1 (YELLOW_0.complete_isBounded hT.2).1 hd
      (reg_sups_finiteSups hs)
      (WAYBEL_8.CompactSublatt_isSubRelStr T) (WAYBEL_8.CompactSublatt_isFull T)
      (WAYBEL_8.CompactSublatt_isSubRelStr S) (WAYBEL_8.CompactSublatt_isFull S)
      (reg_CompactSublatt_finiteSups hT) (reg_CompactSublatt_finiteSups hS) hg rfl⟩
  · rintro ⟨hg, _⟩ x hx hxc
    have hxC := WAYBEL_8.mem_CompactSublatt.mpr ⟨hx, hxc⟩
    have hne := WAYBEL_8.CompactSublatt_nonempty
      (YELLOW_0.complete_isBounded hS.2).1 hS.1.2.2.2.2
    have hm := FUNCT_2.th5 hg hne hxC
    rw [FUNCT_1.th49 hd.1.1.2 hxC] at hm
    exact (WAYBEL_8.mem_CompactSublatt.mp hm).2

theorem th67 {S T : RelStr.{u}} (hS : isCL S) (hT : isCL T)
    (halg : WAYBEL_8.isAlgebraic T)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : WAYBEL_0.isInfsPreserving S T g) :
    WAYBEL_0.isDirectedSupsPreserving S T g ↔
      FUNCT_2.isFunctionOf
        (RELAT_1.restrict (LowerAdj S T g) (WAYBEL_8.CompactSublatt T).carrier)
        (WAYBEL_8.CompactSublatt T).carrier (WAYBEL_8.CompactSublatt S).carrier ∧
      isFiniteSupsPreserving (WAYBEL_8.CompactSublatt T) (WAYBEL_8.CompactSublatt S)
        (RELAT_1.restrict (LowerAdj S T g) (WAYBEL_8.CompactSublatt T).carrier) := by
  have hd := (def1 hS hT.1 hg hi).1
  have hs := (lm1 hS hT hg hi).2.2
  rw [← th66 hS hT hd hs]
  constructor
  · intro h
    exact th56 (th22 hS hT hg hi h)
  · intro h
    exact th23 hS hT ((WAYBEL_8.th7 hT.1).mp halg).1 hg hi (th57 hS hT hd hs halg h)

end WAYBEL34
