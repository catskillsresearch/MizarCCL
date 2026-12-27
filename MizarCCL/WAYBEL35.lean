module
public import MizarCCL.WAYBEL34
public import MizarCCL.WAYBEL_4
public import MizarCCL.LATTICE7

@[expose] public section

/-!
# WAYBEL35 — Morphisms Into Chains, Part I

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL35
("Morphisms Into Chains, Part I").
-/

namespace WAYBEL35

universe u

open ORDERS_2 (RelStr)

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => (XBOOLE_0.empty_iff x).mp (he ▸ h)

theorem lm1 {x y X : TarskiSet.{u}} (h : y ∈ TARSKI.singleton x ∪ X) :
    y = x ∨ y ∈ X :=
  ((XBOOLE_0.def3 _ _ _).mp h).elim (fun e => Or.inl ((TARSKI.singleton_iff _ _).mp e)) Or.inr

theorem rel_mem {L : RelStr.{u}} {R x y : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R L.carrier L.carrier)
    (h : TARSKI.pair x y ∈ R) : x ∈ L.carrier ∧ y ∈ L.carrier :=
  ZFMISC_1.th87.mp (hR _ h)

theorem bottom_mem {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hl ha).1).1

theorem intRel_aux1 (L : RelStr.{u}) : WAYBEL_4.isAuxiliary1 L L.InternalRel :=
  ⟨L.internalRel_rel, fun _ _ _ _ h => h⟩

theorem intRel_aux2 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) :
    WAYBEL_4.isAuxiliary2 L L.InternalRel :=
  ⟨L.internalRel_rel, fun x y z u hx hy hz hu hux hxy hyz =>
    ht u x z hu hx hz hux (ht x y z hx hy hz hxy hyz)⟩

/-- Cluster registration: existence of an auxiliary(i) relation. -/
theorem reg_exists_aux1 (L : RelStr.{u}) :
    ∃ R, WAYBEL_4.isAuxiliary1 L R :=
  ⟨_, intRel_aux1 L⟩

/-- Cluster registration: existence of an auxiliary(i) and auxiliary(ii) relation. -/
theorem reg_exists_aux12 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) :
    ∃ R, WAYBEL_4.isAuxiliary1 L R ∧ WAYBEL_4.isAuxiliary2 L R :=
  ⟨_, intRel_aux1 L, intRel_aux2 ht⟩

/-- Cluster registration: existence of an auxiliary(iii) relation. -/
theorem reg_exists_aux3 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) :
    ∃ R, WAYBEL_4.isAuxiliary3 L R :=
  ⟨L.InternalRel, L.internalRel_rel, fun _ _ z hx hy hz hxz hyz =>
    (LATTICE3.posetJoin_spec hS hx hy).2.2.2 z hz hxz hyz⟩

theorem intRel_aux4 {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : WAYBEL_4.isAuxiliary4 L L.InternalRel :=
  ⟨L.internalRel_rel, fun _ hx => YELLOW_0.th44 hl ha hx⟩

/-- Cluster registration: existence of an auxiliary(iv) relation. -/
theorem reg_exists_aux4 {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) :
    ∃ R, WAYBEL_4.isAuxiliary4 L R :=
  ⟨_, intRel_aux4 hl ha⟩

/-- WAYBEL35:def 1 — an extra-order. -/
def isExtraOrder (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  WAYBEL_4.isAuxiliary1 L R ∧ WAYBEL_4.isAuxiliary2 L R ∧ WAYBEL_4.isAuxiliary4 L R

/-- Cluster registration: extra-orders satisfy auxiliary conditions (i), (ii), and (iv). -/
theorem reg_extraOrder_aux {L : RelStr.{u}} {R : TarskiSet.{u}}
    (h : isExtraOrder L R) :
    WAYBEL_4.isAuxiliary1 L R ∧ WAYBEL_4.isAuxiliary2 L R ∧ WAYBEL_4.isAuxiliary4 L R := h

/-- Cluster registration: auxiliary conditions (i), (ii), and (iv) give an extra-order. -/
theorem reg_aux_extraOrder {L : RelStr.{u}} {R : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (h4 : WAYBEL_4.isAuxiliary4 L R) : isExtraOrder L R :=
  ⟨h1, h2, h4⟩

/-- Cluster registration: an extra-order satisfying auxiliary(iii) is auxiliary. -/
theorem reg_extraOrder_auxiliary {L : RelStr.{u}} {R : TarskiSet.{u}}
    (h : isExtraOrder L R) (h3 : WAYBEL_4.isAuxiliary3 L R) :
    WAYBEL_4.isAuxiliary L R :=
  ⟨h.1, h.2.1, h3, h.2.2⟩

/-- Cluster registration: every auxiliary relation is an extra-order. -/
theorem reg_auxiliary_extraOrder {L : RelStr.{u}} {R : TarskiSet.{u}}
    (h : WAYBEL_4.isAuxiliary L R) : isExtraOrder L R :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Cluster registration: existence of an extra-order. -/
theorem reg_exists_extraOrder {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L) :
    ∃ R, isExtraOrder L R :=
  ⟨_, intRel_aux1 L, intRel_aux2 ht, intRel_aux4 hl ha⟩

theorem below_mem_LOWER {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {R x : TarskiSet.{u}} (h2 : WAYBEL_4.isAuxiliary2 L R) (hx : x ∈ L.carrier) :
    WAYBEL_4.ARBelow L.carrier R x ∈ LATTICE7.LOWER L := by
  apply (LATTICE7.def7 L _).mpr
  refine ⟨WAYBEL_4.ARBelow_sub, ?_⟩
  intro a b ha hb haR hba
  exact WAYBEL_4.mem_ARBelow.mpr
    ⟨hb, h2.2 a x x b ha hx hx hb hba (WAYBEL_4.mem_ARBelow.mp haR).2 (hr x hx)⟩

/-- WAYBEL35:def 2 — the map sending each element to the lower set of elements
related to it by R. -/
noncomputable def LowerMap (L : RelStr.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  WAYBEL_2.mkFunc L.carrier (YELLOW_1.InclPoset (LATTICE7.LOWER L)).carrier
    (fun x => WAYBEL_4.ARBelow L.carrier R x)

theorem def2 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R : TarskiSet.{u}} (h2 : WAYBEL_4.isAuxiliary2 L R) :
    FUNCT_2.isFunctionOf (LowerMap L R) L.carrier
      (YELLOW_1.InclPoset (LATTICE7.LOWER L)).carrier ∧
    ∀ x, x ∈ L.carrier →
      FUNCT_1.apply (LowerMap L R) x = WAYBEL_4.ARBelow L.carrier R x :=
  ⟨WAYBEL_2.mkFunc_isFunctionOf (fun _ hx => below_mem_LOWER hL.1 h2 hx),
   fun _ hx => WAYBEL_2.mkFunc_apply (fun _ hy => below_mem_LOWER hL.1 h2 hy) hx⟩

/-- Cluster registration: the lower map is monotone. -/
theorem reg_LowerMap_monotone {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R : TarskiSet.{u}} (h2 : WAYBEL_4.isAuxiliary2 L R) :
    ORDERS_3.isMonotone L (YELLOW_1.InclPoset (LATTICE7.LOWER L)) (LowerMap L R) := by
  intro x y hx hy hxy
  rw [(def2 hL h2).2 x hx, (def2 hL h2).2 y hy]
  apply YELLOW_1.InclPoset_le.mpr
  refine ⟨below_mem_LOWER hL.1 h2 hx, below_mem_LOWER hL.1 h2 hy, ?_⟩
  intro z hz
  obtain ⟨hzL, hzx⟩ := WAYBEL_4.mem_ARBelow.mp hz
  exact WAYBEL_4.mem_ARBelow.mpr
    ⟨hzL, h2.2 z x y z hzL hx hy hzL (hL.1 z hzL) hzx hxy⟩

/-- WAYBEL35:def 3 — a chain with respect to a relation. -/
def isStrictChain (L : TarskiSet.{u}) (R C : TarskiSet.{u}) : Prop :=
  C ⊆ L ∧ ∀ x y, x ∈ C → y ∈ C →
    TARSKI.pair x y ∈ R ∨ x = y ∨ TARSKI.pair y x ∈ R

theorem th1 {L R C : TarskiSet.{u}} (hC : C ⊆ L) (ht : ZFMISC_1.isTrivial C) :
    isStrictChain L R C :=
  ⟨hC, fun x y hx hy => Or.inr (Or.inl (ht x y hx hy))⟩

/-- Cluster registration: existence of a one-element strict chain. -/
theorem reg_exists_oneElement_chain {L R : TarskiSet.{u}}
    (hL : L ≠ (∅ : TarskiSet.{u})) :
    ∃ C x, isStrictChain L R C ∧ C = TARSKI.singleton x := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hL
  refine ⟨TARSKI.singleton x, x, th1 ?_ ?_, rfl⟩
  · intro y hy
    exact (TARSKI.singleton_iff _ _).mp hy ▸ hx
  · intro a b ha hb
    exact ((TARSKI.singleton_iff _ _).mp ha).trans ((TARSKI.singleton_iff _ _).mp hb).symm

theorem th2 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {R C x y : TarskiSet.{u}} (hR : WAYBEL_4.isAuxiliary1 L R)
    (hC : isStrictChain L.carrier R C)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : ORDERS_2.lt L x y) :
    TARSKI.pair x y ∈ R := by
  rcases hC.2 x y hxC hyC with h | h | h
  · exact h
  · exact False.elim (hxy.2 h)
  · exact False.elim (hxy.2 (ha x y hx hy hxy.1 (hR.2 y x hy hx h)))

theorem th3 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {R x y : TarskiSet.{u}} (hR : WAYBEL_4.isAuxiliary1 L R)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : TARSKI.pair x y ∈ R) (hyx : TARSKI.pair y x ∈ R) : x = y :=
  ha x y hx hy (hR.2 x y hx hy hxy) (hR.2 y x hy hx hyx)

theorem th5 {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L)
    {R C : TarskiSet.{u}} (hR : WAYBEL_4.isAuxiliary4 L R)
    (hC : isStrictChain L.carrier R C) :
    isStrictChain L.carrier R (C ∪ TARSKI.singleton (YELLOW_0.Bottom L)) := by
  constructor
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hx | hx
    · exact hC.1 x hx
    · exact (TARSKI.singleton_iff _ _).mp hx ▸ bottom_mem hl ha
  · intro x y hx hy
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hx | hx
    · rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
      · exact hC.2 x y hx hy
      · have e := (TARSKI.singleton_iff _ _).mp hy
        subst e
        exact Or.inr (Or.inr (hR.2 x (hC.1 x hx)))
    · have e := (TARSKI.singleton_iff _ _).mp hx
      subst e
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
      · exact Or.inl (hR.2 y (hC.1 y hy))
      · exact Or.inr (Or.inl ((TARSKI.singleton_iff _ _).mp hy).symm)

theorem th4 {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L)
    {R x : TarskiSet.{u}} (hx : x ∈ L.carrier) (hR : WAYBEL_4.isAuxiliary4 L R) :
    isStrictChain L.carrier R (TARSKI.upair (YELLOW_0.Bottom L) x) := by
  have hs : isStrictChain L.carrier R (TARSKI.singleton x) :=
    th1 (fun y hy => (TARSKI.singleton_iff _ _).mp hy ▸ hx)
      (fun a b ha' hb' =>
        ((TARSKI.singleton_iff _ _).mp ha').trans ((TARSKI.singleton_iff _ _).mp hb').symm)
  have h := th5 hl ha hR hs
  have e : TARSKI.upair (YELLOW_0.Bottom L) x =
      TARSKI.singleton x ∪ TARSKI.singleton (YELLOW_0.Bottom L) := by
    apply TARSKI.th1
    intro z
    rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.singleton_iff, TARSKI.singleton_iff]
    exact or_comm
  rwa [e]

/-- WAYBEL35:def 4 — a maximal strict chain. -/
def isMaximalChain (L R C : TarskiSet.{u}) : Prop :=
  ∀ D, isStrictChain L R D → C ⊆ D → C = D

/-- WAYBEL35:def 5 — the set of strict chains extending C. -/
noncomputable def StrictChains (L R C : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L) (fun D => isStrictChain L R D ∧ C ⊆ D)

theorem def5 {L R C D : TarskiSet.{u}} :
    D ∈ StrictChains L R C ↔ isStrictChain L R D ∧ C ⊆ D := by
  rw [StrictChains, AXIOMS.sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- Cluster registration: the strict chains extending a strict chain are nonempty. -/
theorem reg_StrictChains_nonempty {L R C : TarskiSet.{u}}
    (hC : isStrictChain L R C) : StrictChains L R C ≠ (∅ : TarskiSet.{u}) :=
  mem_ne (def5.mpr ⟨hC, fun _ h => h⟩)

/-- WAYBEL35 — synonym: inductive with respect to a relation. -/
def isInductiveWrt (X R : TarskiSet.{u}) : Prop :=
  ORDERS_1.hasUpperZornProperty X R

theorem th6 {L R C : TarskiSet.{u}} (hC : isStrictChain L R C) :
    isInductiveWrt (StrictChains L R C) (WELLORD2.RelIncl (StrictChains L R C)) ∧
    ∃ D, ORDERS_1.isMaximalIn D (WELLORD2.RelIncl (StrictChains L R C)) ∧ C ⊆ D := by
  let X := StrictChains L R C
  have hZ : ORDERS_1.hasUpperZornProperty X (WELLORD2.RelIncl X) := by
    intro Y hY hlin
    by_cases he : Y = (∅ : TarskiSet.{u})
    · refine ⟨C, def5.mpr ⟨hC, fun _ h => h⟩, ?_⟩
      intro y hy
      rw [he] at hy
      exact False.elim ((XBOOLE_0.empty_iff y).mp hy)
    · let Q := WELLORD1.restrict2 (WELLORD2.RelIncl X) Y
      have hfield : ∀ A, A ∈ Y → A ∈ RELAT_1.field Q := by
        intro A hA
        have hp : TARSKI.pair A A ∈ Q :=
          (WELLORD1.restrict2_iff _ _ _ _).mpr
            ⟨(WELLORD2.RelIncl_char X A A).mpr ⟨hY A hA, hY A hA, fun _ h => h⟩, hA, hA⟩
        exact (RELAT_1.th15 hp).1
      have hconn := (RELAT_2.def14 Q).mp hlin.2.2.2
      have hcomp : ∀ A B, A ∈ Y → B ∈ Y → A ⊆ B ∨ B ⊆ A := by
        intro A B hA hB
        by_cases hab : A = B
        · subst hab
          exact Or.inl (fun _ h => h)
        · rcases hconn A B (hfield A hA) (hfield B hB) hab with h | h
          · exact Or.inl ((WELLORD2.RelIncl_char X A B).mp
              ((WELLORD1.restrict2_iff _ _ _ _).mp h).1).2.2
          · exact Or.inr ((WELLORD2.RelIncl_char X B A).mp
              ((WELLORD1.restrict2_iff _ _ _ _).mp h).1).2.2
      have hU : TARSKI.union Y ∈ X := by
        apply def5.mpr
        constructor
        · constructor
          · intro z hz
            obtain ⟨A, hzA, hA⟩ := (TARSKI.def4 Y z).mp hz
            exact (def5.mp (hY A hA)).1.1 z hzA
          · intro x y hx hy
            obtain ⟨A, hxA, hA⟩ := (TARSKI.def4 Y x).mp hx
            obtain ⟨B, hyB, hB⟩ := (TARSKI.def4 Y y).mp hy
            rcases hcomp A B hA hB with h | h
            · exact (def5.mp (hY B hB)).1.2 x y (h x hxA) hyB
            · exact (def5.mp (hY A hA)).1.2 x y hxA (h y hyB)
        · obtain ⟨A, hA⟩ := XBOOLE_0.th7 he
          intro c hc
          exact (TARSKI.def4 Y c).mpr ⟨A, (def5.mp (hY A hA)).2 c hc, hA⟩
      refine ⟨TARSKI.union Y, hU, ?_⟩
      intro A hA
      exact (WELLORD2.RelIncl_char X A _).mpr
        ⟨hY A hA, hU, fun z hz => (TARSKI.def4 Y z).mpr ⟨A, hz, hA⟩⟩
  have hpart : ORDERS_1.partiallyOrders (WELLORD2.RelIncl X) X := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (WELLORD2.RelIncl_char X x x).mpr ⟨hx, hx, fun _ h => h⟩
    · intro x y z _ _ _ hxy hyz
      obtain ⟨hx, _, h1⟩ := (WELLORD2.RelIncl_char X x y).mp hxy
      obtain ⟨_, hz, h2⟩ := (WELLORD2.RelIncl_char X y z).mp hyz
      exact (WELLORD2.RelIncl_char X x z).mpr ⟨hx, hz, fun a ha => h2 a (h1 a ha)⟩
    · intro x y _ _ hxy hyx
      exact TARSKI.th1 (fun a =>
        ⟨((WELLORD2.RelIncl_char X x y).mp hxy).2.2 a,
         ((WELLORD2.RelIncl_char X y x).mp hyx).2.2 a⟩)
  obtain ⟨D, hD⟩ := ORDERS_1.th63 hpart (WELLORD2.RelIncl_field X) hZ
  have hDX : D ∈ X := (WELLORD2.RelIncl_field X) ▸ hD.1
  exact ⟨hZ, D, hD, (def5.mp hDX).2⟩

theorem th7 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {C X : TarskiSet.{u}} (hC : C ⊆ L.carrier) (hX : X ⊆ C)
    (hex : YELLOW_0.exSupOf X L) (hm : YELLOW_0.sup X L ∈ C) :
    YELLOW_0.exSupOf X (YELLOW_0.subrelstr L C) ∧
      YELLOW_0.sup X L = YELLOW_0.sup X (YELLOW_0.subrelstr L C) := by
  obtain ⟨h1, h2, _⟩ := YELLOW_0.def15 (L := L) hC
  have h := YELLOW_0.th64 ht h1 h2 hX hex hm
  exact ⟨h.1, h.2.symm⟩

theorem lm2 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C X : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hX : X ⊆ C)
    (hex : YELLOW_0.exSupOf X L) (hmax : isMaximalChain L.carrier R C)
    (hnot : YELLOW_0.sup X L ∉ C) :
    ∃ cs, cs ∈ L.carrier ∧ cs ∈ C ∧
      ORDERS_2.lt L (YELLOW_0.sup X L) cs ∧
      TARSKI.pair (YELLOW_0.sup X L) cs ∉ R ∧
      LATTICE3.isSetLEThan (YELLOW_0.subrelstr L C) X cs ∧
      ∀ a, a ∈ C → LATTICE3.isSetLEThan (YELLOW_0.subrelstr L C) X a →
        ORDERS_2.le (YELLOW_0.subrelstr L C) cs a := by
  let s := YELLOW_0.sup X L
  have hs := YELLOW_0.def9 hex
  have hsL : s ∈ L.carrier := hs.1
  obtain ⟨hsub, hfull, _⟩ := YELLOW_0.def15 (L := L) hC.1
  have hincomp : ∃ a, a ∈ C ∧ TARSKI.pair a s ∉ R ∧ TARSKI.pair s a ∉ R := by
    apply Classical.byContradiction
    intro hn
    have hall : ∀ a, a ∈ C → TARSKI.pair a s ∈ R ∨ TARSKI.pair s a ∈ R := by
      intro a ha
      apply Classical.byContradiction
      intro h
      exact hn ⟨a, ha, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    have hchain : isStrictChain L.carrier R (C ∪ TARSKI.singleton s) := by
      constructor
      · intro z hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
        · exact hC.1 z hz
        · exact (TARSKI.singleton_iff _ _).mp hz ▸ hsL
      · intro x y hx hy
        rcases (XBOOLE_0.def3 _ _ _).mp hx with hx | hx
        · rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
          · exact hC.2 x y hx hy
          · have e := (TARSKI.singleton_iff _ _).mp hy
            subst e
            rcases hall x hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · have e := (TARSKI.singleton_iff _ _).mp hx
          subst e
          rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
          · rcases hall y hy with h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
          · exact Or.inr (Or.inl ((TARSKI.singleton_iff _ _).mp hy).symm)
    have e := hmax _ hchain (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
    apply hnot
    change s ∈ C
    rw [e]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl))
  obtain ⟨a, haC, has, hsa⟩ := hincomp
  have haL := hC.1 a haC
  have hub : LATTICE3.isSetLEThan L X a := by
    intro x hxL hxX
    have hxC := hX x hxX
    rcases hC.2 a x haC hxC with h | h | h
    · exact False.elim (has (h2.2 a x s a haL hxL hsL haL (hL.1 a haL) h
        (hs.2.1 x hxL hxX)))
    · exact h ▸ hL.1 a haL
    · exact h1.2 x a hxL haL h
  have hsaL : ORDERS_2.le L s a := hs.2.2.1 a haL hub
  refine ⟨a, haL, haC, ⟨hsaL, fun e => hnot (show s ∈ C from Eq.mpr (congrArg (fun z => z ∈ C) e) haC)⟩,
    hsa, ?_, ?_⟩
  · intro x hxC hxX
    have hxL := hC.1 x hxC
    exact YELLOW_0.th60 hfull
      (hL.2.1 x s a hxL hsL haL (hs.2.1 x hxL hxX) hsaL) hxC haC
  · intro b hbC hb
    have hbL := hC.1 b hbC
    have hsb : ORDERS_2.le L s b :=
      hs.2.2.1 b hbL ((YELLOW_0.th62 hsub hX b).2 hb)
    apply YELLOW_0.th60 hfull _ haC hbC
    rcases hC.2 a b haC hbC with h | h | h
    · exact h1.2 a b haL hbL h
    · exact h ▸ hL.1 a haL
    · exact False.elim (hsa (h2.2 b a a s hbL haL haL hsL hsb h (hL.1 a haL)))

theorem th8 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C X : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hX : X ⊆ C)
    (hex : YELLOW_0.exSupOf X L) (hmax : isMaximalChain L.carrier R C) :
    YELLOW_0.exSupOf X (YELLOW_0.subrelstr L C) := by
  by_cases hm : YELLOW_0.sup X L ∈ C
  · exact (th7 hL.2.1 hC.1 hX hex hm).1
  · obtain ⟨cs, _, hcs, _, _, hub, hl⟩ := lm2 hL h1 h2 hC hX hex hmax hm
    obtain ⟨hs, _, _⟩ := YELLOW_0.def15 (L := L) hC.1
    exact (YELLOW_0.th15 (YELLOW_0.subRelStr_isAntisymmetric hs hL.2.2) X).mpr
      ⟨cs, hcs, hub, hl⟩

theorem th9 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C X : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hX : X ⊆ C)
    (hinf : YELLOW_0.exInfOf (WAYBEL_0.uparrowPt L (YELLOW_0.sup X L) ∩ C) L)
    (hex : YELLOW_0.exSupOf X L) (hmax : isMaximalChain L.carrier R C) :
    YELLOW_0.sup X (YELLOW_0.subrelstr L C) =
        YELLOW_0.inf (WAYBEL_0.uparrowPt L (YELLOW_0.sup X L) ∩ C) L ∧
    (YELLOW_0.sup X L ∉ C →
      ORDERS_2.lt L (YELLOW_0.sup X L)
        (YELLOW_0.inf (WAYBEL_0.uparrowPt L (YELLOW_0.sup X L) ∩ C) L)) := by
  let s := YELLOW_0.sup X L
  let U := WAYBEL_0.uparrowPt L s ∩ C
  have hs := YELLOW_0.def9 hex
  have hsL : s ∈ L.carrier := hs.1
  have hi := YELLOW_0.def10 hinf
  obtain ⟨hsub, _, _⟩ := YELLOW_0.def15 (L := L) hC.1
  have hUmem : ∀ b, b ∈ U ↔ b ∈ L.carrier ∧ ORDERS_2.le L s b ∧ b ∈ C := by
    intro b
    rw [XBOOLE_0.def4]
    constructor
    · rintro ⟨hb, hbC⟩
      have hbL := hC.1 b hbC
      exact ⟨hbL, (WAYBEL_0.th18 hsL hbL).mp hb, hbC⟩
    · rintro ⟨hbL, hsb, hbC⟩
      exact ⟨(WAYBEL_0.th18 hsL hbL).mpr hsb, hbC⟩
  have hleast : ∀ c, c ∈ L.carrier → c ∈ U →
      (∀ b, b ∈ U → ORDERS_2.le L c b) →
      YELLOW_0.inf U L = c := by
    intro c hc hcU hlow
    symm
    apply hi.2.2.2 c hc
    · intro b _ hb
      exact hlow b hb
    · intro a ha hla
      exact hla c hc hcU
  by_cases hm : s ∈ C
  · have e := (th7 hL.2.1 hC.1 hX hex hm).2
    have hsU : s ∈ U := (hUmem s).mpr ⟨hsL, hL.1 s hsL, hm⟩
    have ei := hleast s hsL hsU (fun b hb => ((hUmem b).mp hb).2.1)
    exact ⟨e.symm.trans ei.symm, fun hn => False.elim (hn hm)⟩
  · obtain ⟨cs, hcsL, hcsC, hlt, _, hub, hl⟩ := lm2 hL h1 h2 hC hX hex hmax hm
    have hcsU : cs ∈ U := (hUmem cs).mpr ⟨hcsL, hlt.1, hcsC⟩
    have ei := hleast cs hcsL hcsU (by
      intro b hb
      obtain ⟨hbL, hsb, hbC⟩ := (hUmem b).mp hb
      have hbub : LATTICE3.isSetLEThan (YELLOW_0.subrelstr L C) X b := by
        intro x hxC hxX
        obtain ⟨_, hfull, _⟩ := YELLOW_0.def15 (L := L) hC.1
        exact YELLOW_0.th60 hfull
          (hL.2.1 x s b (hC.1 x hxC) hsL hbL (hs.2.1 x (hC.1 x hxC) hxX) hsb)
          hxC hbC
      exact YELLOW_0.th59 hsub (hl b hbC hbub))
    have h8 := YELLOW_0.def9 (th8 hL h1 h2 hC hX hex hmax)
    have e8 : cs = YELLOW_0.sup X (YELLOW_0.subrelstr L C) :=
      h8.2.2.2 cs hcsC hub hl
    exact ⟨e8.symm.trans ei.symm, fun _ => by
      change ORDERS_2.lt L s (YELLOW_0.inf U L)
      rwa [ei]⟩

theorem th10 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {R C : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hmax : isMaximalChain L.carrier R C) :
    LATTICE3.isCompletePoset (YELLOW_0.subrelstr L C) :=
  YELLOW_0.th53 (fun X hX =>
    th8 hL h1 h2 hC hX (YELLOW_0.th17 hc hL.2.2 X).1 hmax)

theorem th11 {L : RelStr.{u}} (hl : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {R C : TarskiSet.{u}}
    (hR : WAYBEL_4.isAuxiliary4 L R)
    (hC : isStrictChain L.carrier R C) (hmax : isMaximalChain L.carrier R C) :
    YELLOW_0.Bottom L ∈ C := by
  have e := hmax _ (th5 hl ha hR hC)
    (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
  rw [e]
  exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl))

theorem th12 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hu : YELLOW_0.isUpperBounded L) {R C m : TarskiSet.{u}}
    (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hm : m ∈ L.carrier)
    (hmax : isMaximalChain L.carrier R C) (hM : WAYBEL_1.isMaximumOf L m C)
    (hmt : TARSKI.pair m (YELLOW_0.Top L) ∈ R) :
    TARSKI.pair (YELLOW_0.Top L) (YELLOW_0.Top L) ∈ R ∧ m = YELLOW_0.Top L := by
  let t := YELLOW_0.Top L
  have ht : t ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hu hL.2.2).1).1
  have hcs := YELLOW_0.def9 hM.1
  have hct : ∀ c, c ∈ C → TARSKI.pair c t ∈ R := by
    intro c hc
    have hcL := hC.1 c hc
    apply h2.2 m t t c hm ht ht hcL _ hmt (hL.1 t ht)
    rw [hM.2.1]
    exact hcs.2.1 c hcL hc
  have hchain : isStrictChain L.carrier R (C ∪ TARSKI.singleton t) := by
    constructor
    · intro z hz
      rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
      · exact hC.1 z hz
      · exact (TARSKI.singleton_iff _ _).mp hz ▸ ht
    · intro x y hx hy
      rcases (XBOOLE_0.def3 _ _ _).mp hx with hx | hx
      · rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
        · exact hC.2 x y hx hy
        · have e := (TARSKI.singleton_iff _ _).mp hy
          subst e
          exact Or.inl (hct x hx)
      · have e := (TARSKI.singleton_iff _ _).mp hx
        subst e
        rcases (XBOOLE_0.def3 _ _ _).mp hy with hy | hy
        · exact Or.inr (Or.inr (hct y hy))
        · exact Or.inr (Or.inl ((TARSKI.singleton_iff _ _).mp hy).symm)
  have e := hmax _ hchain (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
  have htC : t ∈ C := by
    rw [e]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl))
  have htm : ORDERS_2.le L t m := by
    rw [hM.2.1]
    exact hcs.2.1 t ht htC
  have heq : m = t := hL.2.2 m t hm ht (YELLOW_0.th45 hu hL.2.2 hm) htm
  refine ⟨?_, heq⟩
  change TARSKI.pair t t ∈ R
  exact Eq.mp (congrArg (fun z => TARSKI.pair z t ∈ R) heq) hmt

/-- WAYBEL35:def 6 — strong interpolation within a set. -/
def satisfiesSICOn (L : RelStr.{u}) (R C : TarskiSet.{u}) : Prop :=
  ∀ x z, x ∈ L.carrier → z ∈ L.carrier →
    x ∈ C → z ∈ C → TARSKI.pair x z ∈ R → x ≠ z →
    ∃ y, y ∈ L.carrier ∧ y ∈ C ∧ TARSKI.pair x y ∈ R ∧
      TARSKI.pair y z ∈ R ∧ x ≠ y

/-- WAYBEL35:def 7 — a chain satisfying strong interpolation. -/
def isSatisfyingSIC (L : RelStr.{u}) (R C : TarskiSet.{u}) : Prop :=
  satisfiesSICOn L R C

theorem th13 {L : RelStr.{u}} {C R : TarskiSet.{u}}
    (hR : WAYBEL_4.isAuxiliary1 L R) (hSI : satisfiesSICOn L R C)
    {x z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxC : x ∈ C) (hzC : z ∈ C) (hxz : TARSKI.pair x z ∈ R) (hne : x ≠ z) :
    ∃ y, y ∈ L.carrier ∧ y ∈ C ∧ TARSKI.pair x y ∈ R ∧
      TARSKI.pair y z ∈ R ∧ ORDERS_2.lt L x y := by
  obtain ⟨y, hy, hyC, hxy, hyz, hne'⟩ := hSI x z hx hz hxC hzC hxz hne
  exact ⟨y, hy, hyC, hxy, hyz, hR.2 x y hx hy hxy, hne'⟩

/-- Cluster registration: a trivial strict chain satisfies strong interpolation. -/
theorem reg_trivial_satisfyingSIC {L : RelStr.{u}} {R C : TarskiSet.{u}}
    (ht : ZFMISC_1.isTrivial C) : isSatisfyingSIC L R C :=
  fun x z _ _ hx hz _ hne => False.elim (hne (ht x z hx hz))

/-- Cluster registration: existence of a one-element strict chain in a nonempty structure. -/
theorem reg_exists_oneElement_chain_relstr {L : RelStr.{u}} {R : TarskiSet.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ C x, isStrictChain L.carrier R C ∧ C = TARSKI.singleton x :=
  reg_exists_oneElement_chain hL

theorem th14 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C) (hmax : isMaximalChain L.carrier R C)
    (hSI : WAYBEL_4.isSatisfyingSI L R) : satisfiesSICOn L R C := by
  intro x z hx hz hxC hzC hxz hne
  obtain ⟨y, hy, hxy, hyz, hxyne⟩ := hSI x z hx hz hxz hne
  apply Classical.byContradiction
  intro hn
  have hcomp : ∀ a, a ∈ C →
      TARSKI.pair a y ∈ R ∨ TARSKI.pair y a ∈ R := by
    intro a ha
    have haL := hC.1 a ha
    by_cases hxa : TARSKI.pair x a ∈ R
    · by_cases haz : TARSKI.pair a z ∈ R
      · by_cases e : x = a
        · subst e
          exact Or.inl hxy
        · exact False.elim (hn ⟨a, haL, ha, hxa, haz, e⟩)
      · rcases hC.2 a z ha hzC with h | h | h
        · exact False.elim (haz h)
        · subst h
          exact Or.inr hyz
        · exact Or.inr (h2.2 y z a y hy hz haL hy (hL.1 y hy) hyz
            (h1.2 z a hz haL h))
    · rcases hC.2 x a hxC ha with h | h | h
      · exact False.elim (hxa h)
      · subst h
        exact Or.inl hxy
      · exact Or.inl (h2.2 x y y a hx hy hy haL
          (h1.2 a x haL hx h) hxy (hL.1 y hy))
  have hchain : isStrictChain L.carrier R (C ∪ TARSKI.singleton y) := by
    constructor
    · intro a ha
      rcases (XBOOLE_0.def3 _ _ _).mp ha with ha | ha
      · exact hC.1 a ha
      · exact (TARSKI.singleton_iff _ _).mp ha ▸ hy
    · intro a b ha hb
      rcases (XBOOLE_0.def3 _ _ _).mp ha with ha | ha
      · rcases (XBOOLE_0.def3 _ _ _).mp hb with hb | hb
        · exact hC.2 a b ha hb
        · have e := (TARSKI.singleton_iff _ _).mp hb
          rw [e]
          exact (hcomp a ha).elim Or.inl (fun h => Or.inr (Or.inr h))
      · have e := (TARSKI.singleton_iff _ _).mp ha
        subst e
        rcases (XBOOLE_0.def3 _ _ _).mp hb with hb | hb
        · exact (hcomp b hb).elim (fun h => Or.inr (Or.inr h)) Or.inl
        · exact Or.inr (Or.inl ((TARSKI.singleton_iff _ _).mp hb).symm)
  have e := hmax _ hchain (fun a ha => (XBOOLE_0.def3 _ _ _).mpr (Or.inl ha))
  apply hn
  refine ⟨y, hy, ?_, hxy, hyz, hxyne⟩
  rw [e]
  exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl))

/-- WAYBEL35:def 8 — elements of C related to y by R. -/
noncomputable def SetBelow (R C y : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.invimage R (TARSKI.singleton y) ∩ C

theorem th15 {R C x y : TarskiSet.{u}} :
    x ∈ SetBelow R C y ↔ TARSKI.pair x y ∈ R ∧ x ∈ C := by
  rw [SetBelow, XBOOLE_0.def4, RELAT_1.def14]
  constructor
  · rintro ⟨⟨a, ha, hay⟩, hx⟩
    exact ⟨(TARSKI.singleton_iff _ _).mp hay ▸ ha, hx⟩
  · rintro ⟨ha, hx⟩
    exact ⟨⟨y, ha, (TARSKI.singleton_iff _ _).mpr rfl⟩, hx⟩

/-- WAYBEL35 — redefinition: SetBelow is a subset of the carrier. -/
theorem SetBelow_sub {L : RelStr.{u}} {R : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R L.carrier L.carrier) (C y : TarskiSet.{u}) :
    SetBelow R C y ⊆ L.carrier :=
  fun _ hx => (rel_mem hR (th15.mp hx).1).1

theorem th16 {L : RelStr.{u}} {R C y : TarskiSet.{u}}
    (hR : WAYBEL_4.isAuxiliary1 L R) (hy : y ∈ L.carrier) :
    LATTICE3.isSetLEThan L (SetBelow R C y) y :=
  fun b hb hbS => hR.2 b y hb hy (th15.mp hbS).1

theorem th17 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {R C x y : TarskiSet.{u}} (hR : WAYBEL_4.isAuxiliary2 L R)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : ORDERS_2.le L x y) :
    SetBelow R C x ⊆ SetBelow R C y := by
  intro a ha
  obtain ⟨hax, haC⟩ := th15.mp ha
  have haL := (rel_mem hR.1 hax).1
  exact th15.mpr ⟨hR.2 a x y a haL hx hy haL (hr a haL) hax hxy, haC⟩

theorem th18 {L : RelStr.{u}} {R C x : TarskiSet.{u}}
    (hR : WAYBEL_4.isAuxiliary1 L R) (hx : x ∈ L.carrier)
    (hxC : x ∈ C) (hxx : TARSKI.pair x x ∈ R)
    (hex : YELLOW_0.exSupOf (SetBelow R C x) L) :
    x = YELLOW_0.sup (SetBelow R C x) L :=
  (YELLOW_0.def9 hex).2.2.2 x hx (th16 hR hx)
    (fun _ _ h => h x hx (th15.mpr ⟨hxx, hxC⟩))

/-- WAYBEL35:def 9 — a subset closed under existing suprema. -/
def isSupClosed (L : RelStr.{u}) (C : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ C → YELLOW_0.exSupOf X L →
    YELLOW_0.sup X L = YELLOW_0.sup X (YELLOW_0.subrelstr L C)

theorem th19 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {R C p q : TarskiSet.{u}}
    (hR : isExtraOrder L R) (hC : isStrictChain L.carrier R C)
    (hSI : isSatisfyingSIC L R C)
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (hpC : p ∈ C) (hqC : q ∈ C) (hpq : ORDERS_2.lt L p q) :
    ∃ y, y ∈ L.carrier ∧ ORDERS_2.lt L p y ∧ TARSKI.pair y q ∈ R ∧
      y = YELLOW_0.sup (SetBelow R C y) L := by
  have h1 := hR.1
  have h2 := hR.2.1
  have hpqR := th2 hL.2.2 h1 hC hp hq hpC hqC hpq
  obtain ⟨w, hw, hwC, hpw, hwq, hpwlt⟩ := th13 h1 hSI hp hq hpC hqC hpqR hpq.2
  obtain ⟨x1, hx1, hx1C, _, hx1w, hpx1⟩ :=
    th13 h1 hSI hp hw hpC hwC hpw hpwlt.2
  have hnext : ∀ x, x ∈ SetBelow R C w →
      ∃ y, y ∈ SetBelow R C w ∧ TARSKI.pair x y ∈ R := by
    intro x hx
    obtain ⟨hxw, hxC⟩ := th15.mp hx
    by_cases e : x = w
    · subst e
      exact ⟨x, hx, hxw⟩
    · obtain ⟨y, _, hyC, hxy, hyw, _⟩ :=
        hSI x w (hC.1 x hxC) hw hxC hwC hxw e
      exact ⟨y, th15.mpr ⟨hyw, hyC⟩, hxy⟩
  let D := {x : TarskiSet.{u} // x ∈ SetBelow R C w}
  let next : D → D := fun x =>
    ⟨Classical.choose (hnext x.1 x.2), (Classical.choose_spec (hnext x.1 x.2)).1⟩
  let f : Nat → D := Nat.rec ⟨x1, th15.mpr ⟨hx1w, hx1C⟩⟩ (fun _ prev => next prev)
  have hfstep : ∀ n, TARSKI.pair (f n).1 (f (n + 1)).1 ∈ R :=
    fun n => (Classical.choose_spec (hnext (f n).1 (f n).2)).2
  have hfL : ∀ n, (f n).1 ∈ L.carrier :=
    fun n => hC.1 _ (th15.mp (f n).2).2
  let F := AXIOMS.sep L.carrier (fun z => ∃ n : Nat, z = (f n).1)
  have hF : ∀ z, z ∈ F ↔ ∃ n : Nat, z = (f n).1 := by
    intro z
    rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun ⟨n, e⟩ => ⟨e ▸ hfL n, n, e⟩⟩
  let y := YELLOW_0.sup F L
  have hyS := YELLOW_0.def9 (YELLOW_0.th17 hc hL.2.2 F).1
  have hy : y ∈ L.carrier := hyS.1
  have hfy : ∀ n, ORDERS_2.le L (f n).1 y :=
    fun n => hyS.2.1 _ (hfL n) ((hF _).mpr ⟨n, rfl⟩)
  have hx1y : ORDERS_2.le L x1 y := hfy 0
  have hpy : ORDERS_2.le L p y := hL.2.1 p x1 y hp hx1 hy hpx1.1 hx1y
  have hpyne : p ≠ y := by
    intro e
    apply hpx1.2
    apply hL.2.2 p x1 hp hx1 hpx1.1
    exact Eq.mp (congrArg (fun z => ORDERS_2.le L x1 z) e.symm) hx1y
  have hyw : ORDERS_2.le L y w := by
    apply hyS.2.2.1 w hw
    intro z hz hzF
    obtain ⟨n, rfl⟩ := (hF z).mp hzF
    exact h1.2 _ w hz hw (th15.mp (f n).2).1
  have hyq : TARSKI.pair y q ∈ R :=
    h2.2 w q q y hw hq hq hy hyw hwq (hL.1 q hq)
  refine ⟨y, hy, ⟨hpy, hpyne⟩, hyq, ?_⟩
  apply (YELLOW_0.def9 (YELLOW_0.th17 hc hL.2.2 (SetBelow R C y)).1).2.2.2
    y hy (th16 h1 hy)
  intro a ha hub
  apply hyS.2.2.1 a ha
  intro z hz hzF
  obtain ⟨n, rfl⟩ := (hF z).mp hzF
  apply hub _ hz
  exact th15.mpr ⟨h2.2 _ _ y _ hz (hfL (n + 1)) hy hz
    (hL.1 _ hz) (hfstep n) (hfy (n + 1)), (th15.mp (f n).2).2⟩

theorem th20 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C : TarskiSet.{u}} (hR : isExtraOrder L R)
    (hC : isStrictChain L.carrier R C) (hcl : isSupClosed L C)
    (hex : ∀ c, c ∈ L.carrier → c ∈ C → YELLOW_0.exSupOf (SetBelow R C c) L)
    (hSI : satisfiesSICOn L R C) :
    ∀ c, c ∈ L.carrier → c ∈ C → c = YELLOW_0.sup (SetBelow R C c) L := by
  intro c hc hcC
  let X := SetBelow R C c
  let d := YELLOW_0.sup X L
  have hX : X ⊆ C := fun _ hx => (th15.mp hx).2
  have hd := YELLOW_0.def9 (hex c hc hcC)
  have hdL : d ∈ L.carrier := hd.1
  have hdc : ORDERS_2.le L d c := hd.2.2.1 c hc (th16 hR.1 hc)
  by_cases e : c = d
  · exact e
  exfalso
  by_cases hdC : d ∈ C
  · have hdcR := th2 hL.2.2 hR.1 hC hdL hc hdC hcC ⟨hdc, Ne.symm e⟩
    obtain ⟨y, hy, hyC, _, hyc, hdy⟩ := th13 hR.1 hSI hdL hc hdC hcC hdcR (Ne.symm e)
    have hyd : ORDERS_2.le L y d := hd.2.1 y hy (th15.mpr ⟨hyc, hyC⟩)
    exact hdy.2 (hL.2.2 d y hdL hy hdy.1 hyd)
  · obtain ⟨hsub, hfull, hcar⟩ := YELLOW_0.def15 (L := L) hC.1
    have hcub : LATTICE3.isSetLEThan (YELLOW_0.subrelstr L C) X c := by
      intro x hx hxX
      exact YELLOW_0.th60 hfull (th16 hR.1 hc x (hC.1 x hx) hxX) hx hcC
    have hleast : ∀ b, b ∈ (YELLOW_0.subrelstr L C).carrier →
        LATTICE3.isSetLEThan (YELLOW_0.subrelstr L C) X b →
        ORDERS_2.le (YELLOW_0.subrelstr L C) c b := by
      intro b hb hbub
      have hbC : b ∈ C := hcar ▸ hb
      have hbL := hC.1 b hbC
      have hdb : ORDERS_2.le L d b :=
        hd.2.2.1 b hbL ((YELLOW_0.th62 hsub hX b).2 hbub)
      apply YELLOW_0.th60 hfull _ hcC hbC
      rcases hC.2 c b hcC hbC with h | h | h
      · exact hR.1.2 c b hc hbL h
      · exact h ▸ hL.1 c hc
      · have hbX : b ∈ X := th15.mpr ⟨h, hbC⟩
        have hbd : ORDERS_2.le L b d := hd.2.1 b hbL hbX
        have ebd : b = d := hL.2.2 b d hbL hdL hbd hdb
        exact False.elim (hdC (ebd ▸ hbC))
    have hexS := (YELLOW_0.th15 (YELLOW_0.subRelStr_isAntisymmetric hsub hL.2.2) X).mpr
      ⟨c, hcC, hcub, hleast⟩
    have ec : c = YELLOW_0.sup X (YELLOW_0.subrelstr L C) :=
      (YELLOW_0.def9 hexS).2.2.2 c hcC hcub hleast
    exact e (ec.trans (hcl X hX (hex c hc hcC)).symm)

theorem th21 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) {R C : TarskiSet.{u}}
    (hR : WAYBEL_4.isAuxiliary1 L R) (hC : isStrictChain L.carrier R C)
    (h : ∀ c, c ∈ L.carrier → c ∈ C →
      YELLOW_0.exSupOf (SetBelow R C c) L ∧ c = YELLOW_0.sup (SetBelow R C c) L) :
    satisfiesSICOn L R C := by
  intro x z hx hz hxC hzC hxz hne
  by_cases hex : ∃ y, y ∈ SetBelow R C z ∧ ORDERS_2.lt L x y
  · obtain ⟨y, hy, hxy⟩ := hex
    obtain ⟨hyz, hyC⟩ := th15.mp hy
    have hyL := hC.1 y hyC
    exact ⟨y, hyL, hyC, th2 ha hR hC hx hyL hxC hyC hxy, hyz, hxy.2⟩
  · exfalso
    have hub : LATTICE3.isSetLEThan L (SetBelow R C z) x := by
      intro b hb hbS
      have hbC := (th15.mp hbS).2
      rcases hC.2 x b hxC hbC with hxb | hxb | hbx
      · by_cases e : x = b
        · exact e ▸ hr x hx
        · exact False.elim (hex ⟨b, hbS, hR.2 x b hx hb hxb, e⟩)
      · exact hxb ▸ hr x hx
      · exact hR.2 b x hb hx hbx
    have ex := (YELLOW_0.def9 (h z hz hzC).1).2.2.2 x hx hub
      (fun a _ hua => hua x hx (th15.mpr ⟨hxz, hxC⟩))
    exact hne (ex.trans (h z hz hzC).2.symm)

/-- WAYBEL35:def 10 — elements equal to the supremum of the elements of C
related to them by R. -/
noncomputable def SupBelow (L : RelStr.{u}) (R C : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => y = YELLOW_0.sup (SetBelow R C y) L)

theorem def10 {L : RelStr.{u}} {R C y : TarskiSet.{u}} :
    y ∈ SupBelow L R C ↔ y ∈ L.carrier ∧ y = YELLOW_0.sup (SetBelow R C y) L :=
  AXIOMS.sep_iff _ _ _

theorem def10_of_exists {L : RelStr.{u}} {R C y : TarskiSet.{u}}
    (hex : ∀ z, YELLOW_0.exSupOf (SetBelow R C z) L) :
    y ∈ SupBelow L R C ↔ y = YELLOW_0.sup (SetBelow R C y) L :=
  ⟨fun h => (def10.mp h).2,
   fun h => def10.mpr ⟨h ▸ (YELLOW_0.def9 (hex y)).1, h⟩⟩

/-- WAYBEL35 — redefinition: SupBelow is a subset of the carrier. -/
theorem SupBelow_sub (L : RelStr.{u}) (R C : TarskiSet.{u}) :
    SupBelow L R C ⊆ L.carrier :=
  fun _ h => (def10.mp h).1

theorem th22 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {R C : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hC : isStrictChain L.carrier R C)
    (hex : ∀ c, c ∈ L.carrier → YELLOW_0.exSupOf (SetBelow R C c) L) :
    isStrictChain L.carrier R (SupBelow L R C) := by
  refine ⟨SupBelow_sub L R C, ?_⟩
  have key : ∀ a b x, a ∈ SupBelow L R C → b ∈ SupBelow L R C →
      x ∈ C → TARSKI.pair x a ∈ R → TARSKI.pair x b ∉ R →
      TARSKI.pair b a ∈ R := by
    intro a b x ha hb hxC hxa hxb
    have haL := SupBelow_sub L R C a ha
    have hbL := SupBelow_sub L R C b hb
    have hxL := hC.1 x hxC
    have hub : LATTICE3.isSetLEThan L (SetBelow R C b) x := by
      intro y hy hyS
      obtain ⟨hyb, hyC⟩ := th15.mp hyS
      rcases hC.2 y x hyC hxC with h | h | h
      · exact h1.2 y x hy hxL h
      · exact h ▸ hr y hy
      · exact False.elim (hxb (h2.2 y b b x hy hbL hbL hxL
          (h1.2 x y hxL hy h) hyb (hr b hbL)))
    have hbx : ORDERS_2.le L b x := by
      rw [(def10.mp hb).2]
      exact (YELLOW_0.def9 (hex b hbL)).2.2.1 x hxL hub
    exact h2.2 x a a b hxL haL haL hbL hbx hxa (hr a haL)
  intro a b ha hb
  by_cases e : a = b
  · exact Or.inr (Or.inl e)
  · have hdiff : ∃ x, x ∈ C ∧
        ((TARSKI.pair x a ∈ R ∧ TARSKI.pair x b ∉ R) ∨
         (TARSKI.pair x b ∈ R ∧ TARSKI.pair x a ∉ R)) := by
      apply Classical.byContradiction
      intro hn
      apply e
      have es : SetBelow R C a = SetBelow R C b := by
        apply TARSKI.th1
        intro x
        rw [th15, th15]
        constructor
        · rintro ⟨hxa, hxC⟩
          refine ⟨?_, hxC⟩
          exact Classical.byContradiction (fun h => hn ⟨x, hxC, Or.inl ⟨hxa, h⟩⟩)
        · rintro ⟨hxb, hxC⟩
          refine ⟨?_, hxC⟩
          exact Classical.byContradiction (fun h => hn ⟨x, hxC, Or.inr ⟨hxb, h⟩⟩)
      exact (def10.mp ha).2.trans
        ((congrArg (fun S => YELLOW_0.sup S L) es).trans (def10.mp hb).2.symm)
    obtain ⟨x, hxC, h | h⟩ := hdiff
    · exact Or.inr (Or.inr (key a b x ha hb hxC h.1 h.2))
    · exact Or.inl (key b a x hb ha hxC h.1 h.2)

theorem th23 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    {R C : TarskiSet.{u}}
    (h1 : WAYBEL_4.isAuxiliary1 L R) (h2 : WAYBEL_4.isAuxiliary2 L R)
    (hex : ∀ c, c ∈ L.carrier → YELLOW_0.exSupOf (SetBelow R C c) L) :
    isSupClosed L (SupBelow L R C) := by
  intro X hX hXs
  let s := YELLOW_0.sup X L
  have hs := YELLOW_0.def9 hXs
  have hsL : s ∈ L.carrier := hs.1
  let t := YELLOW_0.sup (SetBelow R C s) L
  have ht := YELLOW_0.def9 (hex s hsL)
  have htL : t ∈ L.carrier := ht.1
  have hst : ORDERS_2.le L s t := by
    apply hs.2.2.1 t htL
    intro x hx hxX
    have hxs := hs.2.1 x hx hxX
    have hm := YELLOW_0.th34 (th17 (C := C) hL.1 h2 hx hsL hxs) (hex x hx) (hex s hsL)
    exact Eq.mpr (congrArg (fun z => ORDERS_2.le L z t) (def10.mp (hX x hxX)).2) hm
  have hts : ORDERS_2.le L t s := ht.2.2.1 s hsL (th16 h1 hsL)
  have e : s = t := hL.2.2 s t hsL htL hst hts
  exact (th7 hL.2.1 (SupBelow_sub L R C) hX hXs (def10.mpr ⟨hsL, e⟩)).2

/-- The elements of SupBelow related to d by R. -/
noncomputable def SupBelowBelow (L : RelStr.{u}) (R C d : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun b => b ∈ SupBelow L R C ∧ TARSKI.pair b d ∈ R)

theorem mem_SupBelowBelow {L : RelStr.{u}} {R C d b : TarskiSet.{u}} :
    b ∈ SupBelowBelow L R C d ↔ b ∈ SupBelow L R C ∧ TARSKI.pair b d ∈ R := by
  rw [SupBelowBelow, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨SupBelow_sub L R C b h.1, h⟩⟩

theorem th24 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {R C d : TarskiSet.{u}}
    (hR : isExtraOrder L R) (hC : isStrictChain L.carrier R C)
    (hSI : isSatisfyingSIC L R C)
    (hd : d ∈ L.carrier) (hdS : d ∈ SupBelow L R C) :
    d = YELLOW_0.sup (SupBelowBelow L R C d) L := by
  have h1 := hR.1
  have h2 := hR.2.1
  let F := SupBelowBelow L R C d
  let p := YELLOW_0.sup F L
  have hpS := YELLOW_0.def9 (YELLOW_0.th17 hc hL.2.2 F).1
  have hp : p ∈ L.carrier := hpS.1
  have hFub : LATTICE3.isSetLEThan L F d :=
    fun b hb hbF => h1.2 b d hb hd (mem_SupBelowBelow.mp hbF).2
  have hpd : ORDERS_2.le L p d := hpS.2.2.1 d hd hFub
  by_cases e : d = p
  · exact e
  exfalso
  have hdS' := YELLOW_0.def9 (YELLOW_0.th17 hc hL.2.2 (SetBelow R C d)).1
  have hde : d = YELLOW_0.sup (SetBelow R C d) L := (def10.mp hdS).2
  have hexcc : ∃ cc, cc ∈ L.carrier ∧ cc ∈ C ∧
      TARSKI.pair cc d ∈ R ∧ ¬ ORDERS_2.le L cc p := by
    apply Classical.byContradiction
    intro hn
    apply e
    apply hL.2.2 d p hd hp _ hpd
    rw [hde]
    apply hdS'.2.2.1 p hp
    intro b hb hbS
    obtain ⟨hbd, hbC⟩ := th15.mp hbS
    exact Classical.byContradiction (fun h => hn ⟨b, hb, hbC, hbd, h⟩)
  obtain ⟨cc, hcc, hccC, hccd, hccp⟩ := hexcc
  by_cases hrefl : TARSKI.pair cc cc ∈ R
  · have hccS : cc ∈ SupBelow L R C :=
      def10.mpr ⟨hcc, th18 h1 hcc hccC hrefl (YELLOW_0.th17 hc hL.2.2 _).1⟩
    exact hccp (hpS.2.1 cc hcc (mem_SupBelowBelow.mpr ⟨hccS, hccd⟩))
  · have hexcs : ∃ cs, cs ∈ L.carrier ∧ cs ∈ C ∧
        ORDERS_2.lt L cc cs ∧ TARSKI.pair cs d ∈ R := by
      apply Classical.byContradiction
      intro hn
      apply hrefl
      have hub : LATTICE3.isSetLEThan L (SetBelow R C d) cc := by
        intro b hb hbS
        obtain ⟨hbd, hbC⟩ := th15.mp hbS
        rcases hC.2 cc b hccC hbC with h | h | h
        · by_cases eb : cc = b
          · exact eb ▸ hL.1 cc hcc
          · exact False.elim (hn ⟨b, hb, hbC, ⟨h1.2 cc b hcc hb h, eb⟩, hbd⟩)
        · exact h ▸ hL.1 cc hcc
        · exact h1.2 b cc hb hcc h
      have hdcc : ORDERS_2.le L d cc := by
        rw [hde]
        exact hdS'.2.2.1 cc hcc hub
      have ecc : cc = d := hL.2.2 cc d hcc hd (h1.2 cc d hcc hd hccd) hdcc
      exact Eq.mp (congrArg (fun z => TARSKI.pair cc z ∈ R) ecc.symm) hccd
    obtain ⟨cs, hcs, hcsC, hcccs, hcsd⟩ := hexcs
    obtain ⟨y, hy, hccy, hycs, hye⟩ :=
      th19 hL hc hR hC hSI hcc hcs hccC hcsC hcccs
    have hyd : TARSKI.pair y d ∈ R :=
      h2.2 cs d d y hcs hd hd hy (h1.2 y cs hy hcs hycs) hcsd (hL.1 d hd)
    have hyp : ORDERS_2.le L y p :=
      hpS.2.1 y hy (mem_SupBelowBelow.mpr ⟨def10.mpr ⟨hy, hye⟩, hyd⟩)
    exact hccp (hL.2.1 cc y p hcc hy hp hccy.1 hyp)

theorem th25 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {R C : TarskiSet.{u}}
    (hR : isExtraOrder L R) (hC : isStrictChain L.carrier R C)
    (hSI : isSatisfyingSIC L R C) :
    satisfiesSICOn L R (SupBelow L R C) := by
  intro c d hcL hd hcS hdS hcd hne
  have hchain := th22 hL.1 hR.1 hR.2.1 hC
    (fun z _ => (YELLOW_0.th17 hc hL.2.2 (SetBelow R C z)).1)
  have hdS' := YELLOW_0.def9 (YELLOW_0.th17 hc hL.2.2 (SupBelowBelow L R C d)).1
  have hde := th24 hL hc hR hC hSI hd hdS
  have hex : ∃ y, y ∈ SupBelowBelow L R C d ∧ ¬ ORDERS_2.le L y c := by
    apply Classical.byContradiction
    intro hn
    have hub : LATTICE3.isSetLEThan L (SupBelowBelow L R C d) c := by
      intro y _ hy
      exact Classical.byContradiction (fun h => hn ⟨y, hy, h⟩)
    have hdc : ORDERS_2.le L d c := by
      rw [hde]
      exact hdS'.2.2.1 c hcL hub
    exact hne (hL.2.2 c d hcL hd (hR.1.2 c d hcL hd hcd) hdc)
  obtain ⟨y, hyF, hyc⟩ := hex
  obtain ⟨hyS, hyd⟩ := mem_SupBelowBelow.mp hyF
  have hy := SupBelow_sub L R C y hyS
  rcases hchain.2 c y hcS hyS with h | h | h
  · exact ⟨y, hy, hyS, h, hyd, fun e => hyc (e ▸ hL.1 c hcL)⟩
  · exact False.elim (hyc (h ▸ hL.1 c hcL))
  · exact False.elim (hyc (hR.1.2 y c hy hcL h))

theorem th26 {L : RelStr.{u}} (hL : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) {R C a b : TarskiSet.{u}}
    (hR : isExtraOrder L R) (hC : isStrictChain L.carrier R C)
    (hSI : isSatisfyingSIC L R C)
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (haC : a ∈ C) (hbC : b ∈ C) (hab : ORDERS_2.lt L a b) :
    ∃ d, d ∈ L.carrier ∧ d ∈ SupBelow L R C ∧
      ORDERS_2.lt L a d ∧ TARSKI.pair d b ∈ R := by
  obtain ⟨d, hd, had, hdb, he⟩ := th19 hL hc hR hC hSI ha hb haC hbC hab
  exact ⟨d, hd, def10.mpr ⟨hd, he⟩, had, hdb⟩

end WAYBEL35
