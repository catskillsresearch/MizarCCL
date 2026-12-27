module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_2
public import MizarCCL.COMPTS_1
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.ORDERS_3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_5
public import MizarCCL.YELLOW_6
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL10
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL17
public import MizarCCL.WAYBEL19
public import MizarCCL.WEIERSTR
public import MizarCCL.WAYBEL20

/-!
# WAYBEL21 — Lawson Topology in Continuous Lattices

Full 1-to-1 translation of Mizar article `WAYBEL21` (*Lawson Topology in Continuous Lattices*,
by Grzegorz Bancerek) into standalone Lean 4 (`TarskiSet`).
-/

@[expose] public section

namespace WAYBEL21

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem image_empty (f : TarskiSet.{u}) :
    RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro y
  exact ⟨fun h => let ⟨x, _, _, hx⟩ := RELAT_1.th110.mp h; (not_mem_empty x hx).elim,
    fun h => (not_mem_empty y h).elim⟩


/-! ### Semilattice homomorphism and inheritance -/

/-- Mizar `WAYBEL21:def 1` (`SemilatticeHomomorphism of S, T`) —
    a function `f : S → T` preserving infima of all finite subsets of `S`. -/
def isSemilatticeHomomorphism (S T : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
  ∀ X, X ⊆ S.carrier → FINSET_1.isFinite X → WAYBEL_0.preservesInfOf S T f X

/-- Existence for `Def1`: when `S is upper-bounded → T is upper-bounded`,
    the constant map `S → Top T` (when `T` is upper-bounded) or any constant map
    is a `SemilatticeHomomorphism of S, T`. -/
theorem exists_SemilatticeHomomorphism {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (_hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T)
    (hUB : YELLOW_0.isUpperBounded S → YELLOW_0.isUpperBounded T) :
    ∃ f, isSemilatticeHomomorphism S T f := by
  by_cases hSub : YELLOW_0.isUpperBounded S
  · have hTub := hUB hSub
    have htop_mem : YELLOW_0.Top T ∈ T.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th43 hTub hTP.2.2).1).1
    let f := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)
    have hf_fo : FUNCT_2.isFunctionOf f S.carrier T.carrier :=
      FUNCOP_1.mapsTo_isFunctionOf_element hTne (Or.inr ⟨fun h => h ⟨_, htop_mem⟩, htop_mem⟩)
    refine ⟨f, hf_fo, fun X hX _ hexX => ?_⟩
    by_cases hXe : X = (∅ : TarskiSet.{u})
    · subst hXe
      have himg : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := image_empty f
      rw [himg]
      have hexT := (YELLOW_0.th43 hTub hTP.2.2).1
      refine ⟨hexT, ?_⟩
      exact (FUNCOP_1.th7 (YELLOW_0.def10 hexX).1).symm
    · obtain ⟨a, haX⟩ := XBOOLE_0.th7 hXe
      have himg : RELAT_1.image f X = TARSKI.singleton (YELLOW_0.Top T) := by
        apply TARSKI.th1; intro y
        rw [FUNCT_1.def6 hf_fo.1.1.2, TARSKI.def1]
        constructor
        · rintro ⟨x, hxd, _, rfl⟩
          exact FUNCOP_1.th7 ((hf_fo.2.1 hTne) ▸ hxd)
        · rintro rfl
          exact ⟨a, (hf_fo.2.1 hTne).symm ▸ hX a haX, haX, (FUNCOP_1.th7 (hX a haX)).symm⟩
      rw [himg]
      refine ⟨(YELLOW_0.th38 hTP.1 hTP.2.2 htop_mem).2, ?_⟩
      rw [(YELLOW_0.th39 hTP.1 hTP.2.2 htop_mem).2, FUNCOP_1.th7 (YELLOW_0.def10 hexX).1]
  · obtain ⟨t, ht⟩ := XBOOLE_0.th7 hTne
    let f := FUNCOP_1.mapsTo S.carrier t
    have hf_fo : FUNCT_2.isFunctionOf f S.carrier T.carrier :=
      FUNCOP_1.mapsTo_isFunctionOf_element hTne (Or.inr ⟨fun h => h ⟨_, ht⟩, ht⟩)
    refine ⟨f, hf_fo, fun X hX _ hexX => ?_⟩
    by_cases hXe : X = (∅ : TarskiSet.{u})
    · subst hXe
      have hSub' : YELLOW_0.isUpperBounded S := by
        obtain ⟨u, hu, _, hgr, _⟩ := hexX
        exact ⟨u, hu, fun b hb _ => hgr b hb (fun _ _ h => (not_mem_empty _ h).elim)⟩
      exact False.elim (hSub hSub')
    · obtain ⟨a, haX⟩ := XBOOLE_0.th7 hXe
      have himg : RELAT_1.image f X = TARSKI.singleton t := by
        apply TARSKI.th1; intro y
        rw [FUNCT_1.def6 hf_fo.1.1.2, TARSKI.def1]
        constructor
        · rintro ⟨x, hxd, _, rfl⟩
          exact FUNCOP_1.th7 ((hf_fo.2.1 hTne) ▸ hxd)
        · rintro rfl
          exact ⟨a, (hf_fo.2.1 hTne).symm ▸ hX a haX, haX, (FUNCOP_1.th7 (hX a haX)).symm⟩
      rw [himg]
      refine ⟨(YELLOW_0.th38 hTP.1 hTP.2.2 ht).2, ?_⟩
      rw [(YELLOW_0.th39 hTP.1 hTP.2.2 ht).2, FUNCOP_1.th7 (YELLOW_0.def10 hexX).1]

/-- Cluster registration: `meet-preserving → monotone` for functions between semilattices. -/
theorem reg_meetPreserving_monotone {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : WAYBEL_0.isSemilattice S) (_hT : WAYBEL_0.isSemilattice T)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S T f) :
    ORDERS_3.isMonotone S T f := by
  intro x y hx hy hxy
  have hSinf := hS.1.2 x y hx hy
  have hexS : YELLOW_0.exInfOf (TARSKI.upair x y) S := by
    obtain ⟨m, hm, hmx, hmy, hgr⟩ := hSinf
    refine ⟨m, hm, fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hmx) (· ▸ hmy),
      fun b hb hbL => hgr b hb (hbL x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
        (hbL y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl))),
      fun c hc hcL hcg => hS.2.2.2 _ _ hc hm
        (hgr c hc (hcL x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
          (hcL y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl))))
        (hcg m hm (fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hmx) (· ▸ hmy)))⟩
  have hinf_xy : YELLOW_0.inf (TARSKI.upair x y) S = x := by
    have hd := YELLOW_0.def10 hexS
    apply hS.2.2.2 _ _ hd.1 hx
    · exact hd.2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl))
    · exact hd.2.2.1 x hx fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (fun e => e ▸ hS.2.1 x hx) (fun e => e ▸ hxy)
  have hpres := hmp x y hx hy hexS
  have hfy : FUNCT_1.apply f y ∈ T.carrier :=
    (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hy)))).2
  have hfy_img : FUNCT_1.apply f y ∈ RELAT_1.image f (TARSKI.upair x y) :=
    (FUNCT_1.def6 hf.1.1.2).mpr ⟨y, (hf.2.1 hTne).symm ▸ hy, (TARSKI.def2 x y y).mpr (Or.inr rfl), rfl⟩
  have hle := (YELLOW_0.def10 hpres.1).2.1 _ hfy hfy_img
  rwa [hpres.2, hinf_xy] at hle

/-- Cluster registration: `SemilatticeHomomorphism → meet-preserving`. -/
theorem reg_semilatticeHom_meetPreserving {S T : ORDERS_2.RelStr.{u}}
    {f : TarskiSet.{u}} (hf : isSemilatticeHomomorphism S T f) :
    WAYBEL_0.isMeetPreserving S T f := by
  intro x y hx hy
  refine hf.2 (TARSKI.upair x y) (fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)) ?_
  exact FINSET_1.upair_isFinite x y

/-- Mizar `WAYBEL21:1` — a `SemilatticeHomomorphism` between upper-bounded semilattices
    preserves `Top`: `f.(Top S) = Top T`. -/
theorem th1 {S T : ORDERS_2.RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSub : YELLOW_0.isUpperBounded S)
    {f : TarskiSet.{u}} (hf : isSemilatticeHomomorphism S T f) :
    FUNCT_1.apply f (YELLOW_0.Top S) = YELLOW_0.Top T := by
  have hexS : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) S := (YELLOW_0.th43 hSub hSP.2.2).1
  have hpres := hf.2 (∅ : TarskiSet.{u}) (fun _ h => (not_mem_empty _ h).elim) FINSET_1.empty_isFinite hexS
  have himg : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := image_empty f
  have heq := hpres.2
  rw [himg] at heq
  exact heq.symm

/-- Mizar `WAYBEL21:2` — a meet-preserving function between semilattices preserves
    infima of all finite non-empty subsets. -/
theorem th2 {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : WAYBEL_0.isSemilattice S) (hT : WAYBEL_0.isSemilattice T)
    {f X : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S T f)
    (hXsub : X ⊆ S.carrier) (hXfin : FINSET_1.isFinite X) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.preservesInfOf S T f X := by
  have hP : ∀ A, A ⊆ S.carrier → FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_0.preservesInfOf S T f A := by
    intro A hAsub hAfin
    refine FINSET_1.sch_Finite
      (fun B => B ⊆ S.carrier → B ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.preservesInfOf S T f B)
      hAfin (fun _ hne => False.elim (hne rfl))
      (fun x B _ hBA hIH hB'sub _ => ?_) hAsub
    intro hexB'
    by_cases hBe : B = (∅ : TarskiSet.{u})
    · subst hBe
      have hsing : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton x = TARSKI.singleton x := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (not_mem_empty z).elim id, Or.inr⟩
      have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
      have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hxS)))).2
      have himg : RELAT_1.image f (TARSKI.singleton x) = TARSKI.singleton (FUNCT_1.apply f x) := by
        apply TARSKI.th1; intro y
        rw [FUNCT_1.def6 hf.1.1.2, TARSKI.def1]
        constructor
        · rintro ⟨a, _, ha, rfl⟩; rw [(TARSKI.def1 x a).mp ha]
        · rintro rfl; exact ⟨x, (hf.2.1 hTne).symm ▸ hxS, (TARSKI.def1 x x).mpr rfl, rfl⟩
      rw [hsing, himg]
      refine ⟨(YELLOW_0.th38 hT.2.1 hT.2.2.2 hfxT).2, ?_⟩
      rw [(YELLOW_0.th39 hT.2.1 hT.2.2.2 hfxT).2, (YELLOW_0.th39 hS.2.1 hS.2.2.2 hxS).2]
    · have hBsub : B ⊆ S.carrier := fun z hz => hB'sub z ((XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
      have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
      have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
      have hexB : YELLOW_0.exInfOf B S := (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 B hBfin hBe hBsub
      have hpresB := hIH hBsub hBe hexB
      have hinfB_S : YELLOW_0.inf B S ∈ S.carrier := (YELLOW_0.def10 hexB).1
      -- inf (B ∪ {x}) = inf {inf B, x}
      have hex2 : YELLOW_0.exInfOf (TARSKI.upair (YELLOW_0.inf B S) x) S := by
        obtain ⟨m, hm, hm1, hm2, hgr⟩ := hS.1.2 (YELLOW_0.inf B S) x hinfB_S hxS
        refine ⟨m, hm, fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2),
          fun b hb hbL => hgr b hb (hbL _ hinfB_S ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
            (hbL x hxS ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))),
          fun c hc hcL hcg => hS.2.2.2 _ _ hc hm
            (hgr c hc (hcL _ hinfB_S ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
              (hcL x hxS ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))
            (hcg m hm (fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2)))⟩
      have hpres2 := hmp (YELLOW_0.inf B S) x hinfB_S hxS hex2
      have hinf_eq : YELLOW_0.inf (B ∪ TARSKI.singleton x) S =
          YELLOW_0.inf (TARSKI.upair (YELLOW_0.inf B S) x) S := by
        have hd1 := YELLOW_0.def10 hexB'
        have hd2 := YELLOW_0.def10 hex2
        apply hS.2.2.2 _ _ hd1.1 hd2.1
        · apply hd2.2.2.1 _ hd1.1
          intro z hzS hzU
          rcases (TARSKI.def2 _ _ z).mp hzU with hz | hz
          · rw [hz]; exact (YELLOW_0.def10 hexB).2.2.1 _ hd1.1 fun b hbS hbB =>
              hd1.2.1 b hbS ((XBOOLE_0.def3 _ _ b).mpr (Or.inl hbB))
          · rw [hz]; exact hd1.2.1 x hxS ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        · apply hd1.2.2.1 _ hd2.1
          intro z hzS hzU
          rcases (XBOOLE_0.def3 _ _ z).mp hzU with hzB | hzx
          · exact hS.2.2.1 _ _ _ hd2.1 hinfB_S hzS
              (hd2.2.1 _ hinfB_S ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
              ((YELLOW_0.def10 hexB).2.1 z hzS hzB)
          · rw [(TARSKI.def1 x z).mp hzx]
            exact hd2.2.1 x hxS ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
      have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hxS)))).2
      have hfinfB_T : FUNCT_1.apply f (YELLOW_0.inf B S) ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hinfB_S)))).2
      have hfinf_T : FUNCT_1.apply f (YELLOW_0.inf (B ∪ TARSKI.singleton x) S) ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ (YELLOW_0.def10 hexB').1)))).2
      -- Show f.(inf (B ∪ {x})) is the inf of f.:(B ∪ {x}) in T
      have hle_all : LATTICE3.isLEThan T (FUNCT_1.apply f (YELLOW_0.inf (B ∪ TARSKI.singleton x) S))
          (RELAT_1.image f (B ∪ TARSKI.singleton x)) := by
        intro y hyT hyImg
        obtain ⟨a, had, haU, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hyImg
        have haS : a ∈ S.carrier := (hf.2.1 hTne) ▸ had
        rw [hinf_eq, ← hpres2.2]
        rcases (XBOOLE_0.def3 _ _ a).mp haU with haB | hax
        · have hfa_imgB : FUNCT_1.apply f a ∈ RELAT_1.image f B :=
            (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, had, haB, rfl⟩
          have h1 : ORDERS_2.le T (YELLOW_0.inf (RELAT_1.image f (TARSKI.upair (YELLOW_0.inf B S) x)) T)
              (FUNCT_1.apply f (YELLOW_0.inf B S)) :=
            (YELLOW_0.def10 hpres2.1).2.1 _ hfinfB_T
              ((FUNCT_1.def6 hf.1.1.2).mpr ⟨YELLOW_0.inf B S, (hf.2.1 hTne).symm ▸ hinfB_S,
                (TARSKI.def2 _ _ _).mpr (Or.inl rfl), rfl⟩)
          have h2 : ORDERS_2.le T (FUNCT_1.apply f (YELLOW_0.inf B S)) (FUNCT_1.apply f a) := by
            rw [← hpresB.2]; exact (YELLOW_0.def10 hpresB.1).2.1 _ hyT hfa_imgB
          exact hT.2.2.1 _ _ _ (YELLOW_0.def10 hpres2.1).1 hfinfB_T hyT h1 h2
        · rw [(TARSKI.def1 x a).mp hax]
          exact (YELLOW_0.def10 hpres2.1).2.1 _ hfxT
            ((FUNCT_1.def6 hf.1.1.2).mpr ⟨x, (hf.2.1 hTne).symm ▸ hxS,
              (TARSKI.def2 _ _ _).mpr (Or.inr rfl), rfl⟩)
      have hgr_all : ∀ b, b ∈ T.carrier →
          LATTICE3.isLEThan T b (RELAT_1.image f (B ∪ TARSKI.singleton x)) →
          ORDERS_2.le T b (FUNCT_1.apply f (YELLOW_0.inf (B ∪ TARSKI.singleton x) S)) := by
        intro b hbT hbL
        rw [hinf_eq, ← hpres2.2]
        apply (YELLOW_0.def10 hpres2.1).2.2.1 b hbT
        intro y hyT hyImg
        obtain ⟨a, _, haU, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hyImg
        rcases (TARSKI.def2 _ _ a).mp haU with ha | ha
        · rw [ha, ← hpresB.2]
          apply (YELLOW_0.def10 hpresB.1).2.2.1 b hbT
          intro z hzT hzImgB
          obtain ⟨u, hud, huB, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hzImgB
          exact hbL _ hzT ((FUNCT_1.def6 hf.1.1.2).mpr ⟨u, hud, (XBOOLE_0.def3 _ _ u).mpr (Or.inl huB), rfl⟩)
        · rw [ha]; exact hbL _ hfxT ((FUNCT_1.def6 hf.1.1.2).mpr ⟨x, (hf.2.1 hTne).symm ▸ hxS,
            (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)), rfl⟩)
      have hexT : YELLOW_0.exInfOf (RELAT_1.image f (B ∪ TARSKI.singleton x)) T :=
        ⟨_, hfinf_T, hle_all, hgr_all, fun c hc hcL hcg =>
          hT.2.2.2 _ _ hc hfinf_T (hgr_all c hc hcL) (hcg _ hfinf_T hle_all)⟩
      refine ⟨hexT, ?_⟩
      have hd := YELLOW_0.def10 hexT
      exact hT.2.2.2 _ _ hd.1 hfinf_T (hgr_all _ hd.1 hd.2.1) (hd.2.2.1 _ hfinf_T hle_all)
  exact hP X hXsub hXfin hXne

/-- Mizar `WAYBEL21:3` — a meet-preserving function between upper-bounded semilattices
    with `f.(Top S) = Top T` is a `SemilatticeHomomorphism`. -/
theorem th3 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : WAYBEL_0.isSemilattice S) (hT : WAYBEL_0.isSemilattice T)
    (_hSub : YELLOW_0.isUpperBounded S) (hTub : YELLOW_0.isUpperBounded T)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S T f)
    (htop : FUNCT_1.apply f (YELLOW_0.Top S) = YELLOW_0.Top T) :
    isSemilatticeHomomorphism S T f := by
  refine ⟨hf, fun X hXsub hXfin => ?_⟩
  by_cases hXe : X = (∅ : TarskiSet.{u})
  · subst hXe
    intro _
    have himg : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := image_empty f
    rw [himg]
    exact ⟨(YELLOW_0.th43 hTub hT.2.2.2).1, htop.symm⟩
  · exact th2 hSne hTne hS hT hf hmp hXsub hXfin hXe

/-- Mizar `WAYBEL21:4` — a meet-preserving function between semilattices that preserves
    infima of all filtered non-empty subsets preserves infima of all non-empty subsets. -/
theorem th4 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : WAYBEL_0.isSemilattice S) (hT : WAYBEL_0.isSemilattice T)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S T f)
    (hfilt : ∀ X, X ⊆ S.carrier → X ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isFiltered S X →
      WAYBEL_0.preservesInfOf S T f X)
    {X : TarskiSet.{u}} (hXsub : X ⊆ S.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.preservesInfOf S T f X := by
  intro hexX
  let Z := AXIOMS.sep S.carrier (fun z =>
    ∃ Y, Y ⊆ X ∧ FINSET_1.isFinite Y ∧ Y ≠ (∅ : TarskiSet.{u}) ∧
      YELLOW_0.exInfOf Y S ∧ z = YELLOW_0.inf Y S)
  have hZsub : Z ⊆ S.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hXsubZ : X ⊆ Z := by
    intro x hxX
    have hxS : x ∈ S.carrier := hXsub x hxX
    refine (AXIOMS.sep_iff _ _ x).mpr ⟨hxS, TARSKI.singleton x,
      fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hxX,
      FINSET_1.singleton_isFinite x,
      fun he => not_mem_empty x (he ▸ (TARSKI.def1 x x).mpr rfl),
      (YELLOW_0.th38 hS.2.1 hS.2.2.2 hxS).2,
      ((YELLOW_0.th39 hS.2.1 hS.2.2.2 hxS).2).symm⟩
  have hZne : Z ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hXne
    intro he; have hm := hXsubZ a ha; rw [he] at hm; exact not_mem_empty _ hm
  have hZfilt : WAYBEL_0.isFiltered S Z := by
    intro z1 z2 hz1S hz2S hz1Z hz2Z
    obtain ⟨Y1, hY1X, hY1fin, hY1ne, hexY1, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz1Z).2
    obtain ⟨Y2, hY2X, hY2fin, hY2ne, hexY2, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz2Z).2
    let Y := Y1 ∪ Y2
    have hYX : Y ⊆ X := fun u hu => ((XBOOLE_0.def3 _ _ u).mp hu).elim (hY1X u) (hY2X u)
    have hYS : Y ⊆ S.carrier := fun u hu => hXsub u (hYX u hu)
    have hYfin : FINSET_1.isFinite Y := FINSET_1.union_isFinite hY1fin hY2fin
    have hYne : Y ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hY1ne
      intro he; have hm : a ∈ Y := (XBOOLE_0.def3 _ _ a).mpr (Or.inl ha); rw [he] at hm; exact not_mem_empty _ hm
    have hexY : YELLOW_0.exInfOf Y S := (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 Y hYfin hYne hYS
    have hinfY_S : YELLOW_0.inf Y S ∈ S.carrier := (YELLOW_0.def10 hexY).1
    refine ⟨YELLOW_0.inf Y S, hinfY_S,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hinfY_S, Y, hYX, hYfin, hYne, hexY, rfl⟩, ?_, ?_⟩
    · exact (YELLOW_0.def10 hexY1).2.2.1 _ hinfY_S fun u huS hu1 =>
        (YELLOW_0.def10 hexY).2.1 u huS ((XBOOLE_0.def3 _ _ u).mpr (Or.inl hu1))
    · exact (YELLOW_0.def10 hexY2).2.2.1 _ hinfY_S fun u huS hu2 =>
        (YELLOW_0.def10 hexY).2.1 u huS ((XBOOLE_0.def3 _ _ u).mpr (Or.inr hu2))
  -- Show inf X is also the inf of Z
  have hinfX_S : YELLOW_0.inf X S ∈ S.carrier := (YELLOW_0.def10 hexX).1
  have hinfX_leZ : LATTICE3.isLEThan S (YELLOW_0.inf X S) Z := by
    intro z _ hzZ
    obtain ⟨Y, hYX, _, _, hexY, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzZ).2
    exact (YELLOW_0.def10 hexY).2.2.1 _ hinfX_S fun u huS huY =>
      (YELLOW_0.def10 hexX).2.1 u huS (hYX u huY)
  have hinfX_grZ : ∀ b, b ∈ S.carrier → LATTICE3.isLEThan S b Z →
      ORDERS_2.le S b (YELLOW_0.inf X S) := fun b hbS hbZ =>
    (YELLOW_0.def10 hexX).2.2.1 b hbS fun u huS huX => hbZ u huS (hXsubZ u huX)
  have hexZ : YELLOW_0.exInfOf Z S :=
    ⟨_, hinfX_S, hinfX_leZ, hinfX_grZ, fun c hc hcL hcg =>
      hS.2.2.2 _ _ hc hinfX_S (hinfX_grZ c hc hcL) (hcg _ hinfX_S hinfX_leZ)⟩
  have hinfZ_eq : YELLOW_0.inf Z S = YELLOW_0.inf X S := by
    have hd := YELLOW_0.def10 hexZ
    exact hS.2.2.2 _ _ hd.1 hinfX_S (hinfX_grZ _ hd.1 hd.2.1) (hd.2.2.1 _ hinfX_S hinfX_leZ)
  have hpresZ := hfilt Z hZsub hZne hZfilt hexZ
  have hfinfX_T : FUNCT_1.apply f (YELLOW_0.inf X S) ∈ T.carrier :=
    (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hinfX_S)))).2
  have hle_imgX : LATTICE3.isLEThan T (FUNCT_1.apply f (YELLOW_0.inf X S)) (RELAT_1.image f X) := by
    intro y hyT hyImg
    have hyImgZ : y ∈ RELAT_1.image f Z := RELAT_1.th123 hXsubZ y hyImg
    rw [← hinfZ_eq, ← hpresZ.2]
    exact (YELLOW_0.def10 hpresZ.1).2.1 y hyT hyImgZ
  have hgr_imgX : ∀ b, b ∈ T.carrier → LATTICE3.isLEThan T b (RELAT_1.image f X) →
      ORDERS_2.le T b (FUNCT_1.apply f (YELLOW_0.inf X S)) := by
    intro b hbT hbX
    rw [← hinfZ_eq, ← hpresZ.2]
    apply (YELLOW_0.def10 hpresZ.1).2.2.1 b hbT
    intro y hyT hyImgZ
    obtain ⟨z, _, hzZ, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hyImgZ
    obtain ⟨Y, hYX, hYfin, hYne, hexY, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzZ).2
    have hpresY := th2 hSne hTne hS hT hf hmp (fun u hu => hXsub u (hYX u hu)) hYfin hYne hexY
    rw [← hpresY.2]
    exact (YELLOW_0.def10 hpresY.1).2.2.1 b hbT fun w hwT hwY =>
      hbX w hwT (RELAT_1.th123 hYX w hwY)
  have hex_imgX : YELLOW_0.exInfOf (RELAT_1.image f X) T :=
    ⟨_, hfinfX_T, hle_imgX, hgr_imgX, fun c hc hcL hcg =>
      hT.2.2.2 _ _ hc hfinfX_T (hgr_imgX c hc hcL) (hcg _ hfinfX_T hle_imgX)⟩
  refine ⟨hex_imgX, ?_⟩
  have hd := YELLOW_0.def10 hex_imgX
  exact hT.2.2.2 _ _ hd.1 hfinfX_T (hgr_imgX _ hd.1 hd.2.1) (hd.2.2.1 _ hfinfX_T hle_imgX)

/-- Mizar `WAYBEL21:5` — an infs-preserving function between semilattices is a `SemilatticeHomomorphism`. -/
theorem th5 {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hinfs : WAYBEL_0.isInfsPreserving S T f) :
    isSemilatticeHomomorphism S T f :=
  ⟨hf, fun X hX _ => hinfs X hX⟩

/-- Mizar `WAYBEL21:6` — `isInfsPreserving` and `isDirectedSupsPreserving` depend only
    on the underlying `RelStr`. -/
theorem th6 {S1 T1 S2 T2 : ORDERS_2.RelStr.{u}}
    (hS : S1 = S2) (hT : T1 = T2) {f1 f2 : TarskiSet.{u}} (hf : f1 = f2) :
    (WAYBEL_0.isInfsPreserving S1 T1 f1 → WAYBEL_0.isInfsPreserving S2 T2 f2) ∧
    (WAYBEL_0.isDirectedSupsPreserving S1 T1 f1 → WAYBEL_0.isDirectedSupsPreserving S2 T2 f2) := by
  subst hS; subst hT; subst hf; exact ⟨id, id⟩

/-- Mizar `WAYBEL21:7` — `isSupsPreserving` and `isFilteredInfsPreserving` depend only
    on the underlying `RelStr`. -/
theorem th7 {S1 T1 S2 T2 : ORDERS_2.RelStr.{u}}
    (hS : S1 = S2) (hT : T1 = T2) {f1 f2 : TarskiSet.{u}} (hf : f1 = f2) :
    (WAYBEL_0.isSupsPreserving S1 T1 f1 → WAYBEL_0.isSupsPreserving S2 T2 f2) ∧
    (WAYBEL_0.isFilteredInfsPreserving S1 T1 f1 → WAYBEL_0.isFilteredInfsPreserving S2 T2 f2) := by
  subst hS; subst hT; subst hf; exact ⟨id, id⟩

/-- Mizar `WAYBEL21:8` — for an infs-inheriting full non-empty `SubRelStr S` of a complete lattice `T`,
    `incl(S, T) = id S.carrier` is infs-preserving. -/
theorem th8 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hii : YELLOW_0.isInfsInheriting T S) :
    WAYBEL_0.isInfsPreserving S T (RELAT_1.id S.carrier) := by
  intro X hX hexXS
  have hXT : X ⊆ T.carrier := fun z hz => hSub.1 z (hX z hz)
  have himg : RELAT_1.image (RELAT_1.id S.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction S.carrier).2]
    constructor
    · rintro ⟨x, hxd, hxX, rfl⟩
      rw [FUNCT_1.th18 ((RELAT_1.th45 (X := S.carrier)).1 ▸ hxd)]; exact hxX
    · intro hyX
      exact ⟨y, (RELAT_1.th45 (X := S.carrier)).1.symm ▸ hX y hyX, hyX, (FUNCT_1.th18 (hX y hyX)).symm⟩
  have hexXT := (YELLOW_0.th17 hTC hTP.2.2 X).2
  have h63 := YELLOW_0.th63 hTP.2.1 hSub hFull hX hexXT (hii X hX hexXT)
  rw [himg, FUNCT_1.th18 (YELLOW_0.def10 hexXS).1]
  exact ⟨hexXT, h63.2.symm⟩

/-- Mizar `WAYBEL21:9` — for a sups-inheriting full non-empty `SubRelStr S` of a complete lattice `T`,
    `incl(S, T) = id S.carrier` is sups-preserving. -/
theorem th9 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hsi : YELLOW_0.isSupsInheriting T S) :
    WAYBEL_0.isSupsPreserving S T (RELAT_1.id S.carrier) := by
  intro X hX hexXS
  have himg : RELAT_1.image (RELAT_1.id S.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction S.carrier).2]
    constructor
    · rintro ⟨x, hxd, hxX, rfl⟩
      rw [FUNCT_1.th18 ((RELAT_1.th45 (X := S.carrier)).1 ▸ hxd)]; exact hxX
    · intro hyX
      exact ⟨y, (RELAT_1.th45 (X := S.carrier)).1.symm ▸ hX y hyX, hyX, (FUNCT_1.th18 (hX y hyX)).symm⟩
  have hexXT := (YELLOW_0.th17 hTC hTP.2.2 X).1
  have h64 := YELLOW_0.th64 hTP.2.1 hSub hFull hX hexXT (hsi X hX hexXT)
  rw [himg, FUNCT_1.th18 (YELLOW_0.def9 hexXS).1]
  exact ⟨hexXT, h64.2.symm⟩

/-- Mizar `WAYBEL21:10` — for a directed-sups-inheriting full non-empty `SubRelStr S` of an
    up-complete poset `T`, `incl(S, T) = id S.carrier` is directed-sups-preserving. -/
theorem th10 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting T S) :
    WAYBEL_0.isDirectedSupsPreserving S T (RELAT_1.id S.carrier) := by
  intro X hX hXne hXdir hexXS
  have himg : RELAT_1.image (RELAT_1.id S.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction S.carrier).2]
    constructor
    · rintro ⟨x, hxd, hxX, rfl⟩
      rw [FUNCT_1.th18 ((RELAT_1.th45 (X := S.carrier)).1 ▸ hxd)]; exact hxX
    · intro hyX
      exact ⟨y, (RELAT_1.th45 (X := S.carrier)).1.symm ▸ hX y hyX, hyX, (FUNCT_1.th18 (hX y hyX)).symm⟩
  have hXT : X ⊆ T.carrier := fun z hz => hSub.1 z (hX z hz)
  have hXdirT : WAYBEL_0.isDirected T X := ((YELLOW_2.th7 hSub).1 ⟨hX, hXdir⟩).2
  obtain ⟨s, hsT, hsU, hsL⟩ := hTup X hXT hXne hXdirT
  have hexXT : YELLOW_0.exSupOf X T :=
    ⟨s, hsT, hsU, hsL, fun c hc hcU hcg => hTP.2.2 _ _ hc hsT (hcg s hsT hsU) (hsL c hc hcU)⟩
  have h64 := YELLOW_0.th64 hTP.2.1 hSub hFull hX hexXT (hdsi X hX hXdir hXne hexXT)
  rw [himg, FUNCT_1.th18 (YELLOW_0.def9 hexXS).1]
  exact ⟨hexXT, h64.2.symm⟩

/-- Mizar `WAYBEL21:11` — for a filtered-infs-inheriting full non-empty `SubRelStr S` of a
    complete lattice `T`, `incl(S, T) = id S.carrier` is filtered-infs-preserving. -/
theorem th11 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hfii : WAYBEL_0.isFilteredInfsInheriting T S) :
    WAYBEL_0.isFilteredInfsPreserving S T (RELAT_1.id S.carrier) := by
  intro X hX hXne hXfilt hexXS
  have himg : RELAT_1.image (RELAT_1.id S.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction S.carrier).2]
    constructor
    · rintro ⟨x, hxd, hxX, rfl⟩
      rw [FUNCT_1.th18 ((RELAT_1.th45 (X := S.carrier)).1 ▸ hxd)]; exact hxX
    · intro hyX
      exact ⟨y, (RELAT_1.th45 (X := S.carrier)).1.symm ▸ hX y hyX, hyX, (FUNCT_1.th18 (hX y hyX)).symm⟩
  have hexXT := (YELLOW_0.th17 hTC hTP.2.2 X).2
  have h63 := YELLOW_0.th63 hTP.2.1 hSub hFull hX hexXT (hfii X hX hXfilt hXne hexXT)
  rw [himg, FUNCT_1.th18 (YELLOW_0.def10 hexXS).1]
  exact ⟨hexXT, h63.2.symm⟩

/-- Mizar `WAYBEL21:12` — `isSubRelStr` and `isFull` depend only on the underlying `RelStr`. -/
theorem th12 {T1 T2 R S : ORDERS_2.RelStr.{u}}
    (hT : T1 = T2) (hS : S = R) (hSub : YELLOW_0.isSubRelStr T1 S) :
    YELLOW_0.isSubRelStr T2 R ∧ (YELLOW_0.isFull T1 S → YELLOW_0.isFull T2 R) := by
  subst hT; subst hS; exact ⟨hSub, id⟩

/-- Mizar `WAYBEL21:13` — every `RelStr T` is an infs-inheriting, sups-inheriting, full `SubRelStr` of itself. -/
theorem th13 (T : ORDERS_2.RelStr.{u}) :
    YELLOW_0.isSubRelStr T T ∧ YELLOW_0.isFull T T ∧
    YELLOW_0.isInfsInheriting T T ∧ YELLOW_0.isSupsInheriting T T := by
  refine ⟨⟨fun _ h => h, fun _ h => h⟩, ?_, fun _ _ hex => (YELLOW_0.def10 hex).1,
    fun _ _ hex => (YELLOW_0.def9 hex).1⟩
  apply TARSKI.th1; intro p
  unfold WELLORD1.restrict2; rw [XBOOLE_0.def4]
  exact ⟨fun hp => ⟨hp, T.internalRel_rel p hp⟩, fun h => h.1⟩

/-- Cluster registration: existence of a complete `CLSubFrame` of any complete lattice (`T` itself). -/
theorem reg_exists_complete_CLSubFrame {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTC : LATTICE3.isCompletePoset T) :
    ∃ S : ORDERS_2.RelStr.{u}, LATTICE3.isCompletePoset S ∧ WAYBEL_5.isCLSubFrame T S := by
  have h13 := th13 T
  exact ⟨T, hTC, h13.1, h13.2.1, hTne, h13.2.2.1, fun X hX _ _ hex => h13.2.2.2 X hX hex⟩

/-- Mizar `WAYBEL21:14` — a full non-empty `SubRelStr S` of a semilattice `T` is
    `meet-inheriting` iff `inf(X, T) ∈ S` for every finite non-empty `X ⊆ S`. -/
theorem th14 {T S : ORDERS_2.RelStr.{u}}
    (hT : WAYBEL_0.isSemilattice T)
    (hSub : YELLOW_0.isSubRelStr T S) :
    YELLOW_0.isMeetInheriting T S ↔
      ∀ X, X ⊆ S.carrier → FINSET_1.isFinite X → X ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.inf X T ∈ S.carrier := by
  constructor
  · intro hmi X hXsub hXfin hXne
    have hP : ∀ A, FINSET_1.isFinite A → A ⊆ S.carrier → A ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.exInfOf A T ∧ YELLOW_0.inf A T ∈ S.carrier := by
      intro A hAfin
      refine FINSET_1.sch_Finite
        (fun B => B ⊆ S.carrier → B ≠ (∅ : TarskiSet.{u}) →
          YELLOW_0.exInfOf B T ∧ YELLOW_0.inf B T ∈ S.carrier)
        hAfin (fun _ hne => False.elim (hne rfl))
        (fun x B _ _ hIH hB'sub _ => ?_)
      by_cases hBe : B = (∅ : TarskiSet.{u})
      · subst hBe
        have hsing : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton x = TARSKI.singleton x := by
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (not_mem_empty z).elim id, Or.inr⟩
        have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        rw [hsing]
        exact ⟨(YELLOW_0.th38 hT.2.1 hT.2.2.2 (hSub.1 x hxS)).2,
          by rw [(YELLOW_0.th39 hT.2.1 hT.2.2.2 (hSub.1 x hxS)).2]; exact hxS⟩
      · have hBsub : B ⊆ S.carrier := fun z hz => hB'sub z ((XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
        have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        obtain ⟨hexB, hinfB_S⟩ := hIH hBsub hBe
        have hxT := hSub.1 x hxS
        have hinfB_T := hSub.1 _ hinfB_S
        obtain ⟨m, hmT, hm1, hm2, hgr⟩ := hT.1.2 (YELLOW_0.inf B T) x hinfB_T hxT
        have hex2 : YELLOW_0.exInfOf (TARSKI.upair (YELLOW_0.inf B T) x) T :=
          ⟨m, hmT, fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2),
           fun b hb hbL => hgr b hb (hbL _ hinfB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
             (hbL x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))),
           fun c hc hcL hcg => hT.2.2.2 _ _ hc hmT
             (hgr c hc (hcL _ hinfB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
               (hcL x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))
             (hcg m hmT (fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2)))⟩
        have hinf2_S : YELLOW_0.inf (TARSKI.upair (YELLOW_0.inf B T) x) T ∈ S.carrier :=
          hmi (YELLOW_0.inf B T) x hinfB_S hxS hex2
        have hinf2_T := hSub.1 _ hinf2_S
        have hU_le : LATTICE3.isLEThan T (YELLOW_0.inf (TARSKI.upair (YELLOW_0.inf B T) x) T)
            (B ∪ TARSKI.singleton x) := by
          intro z hzT hzU
          rcases (XBOOLE_0.def3 _ _ z).mp hzU with hzB | hzx
          · exact hT.2.2.1 _ _ _ hinf2_T hinfB_T hzT
              ((YELLOW_0.def10 hex2).2.1 _ hinfB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
              ((YELLOW_0.def10 hexB).2.1 z hzT hzB)
          · rw [(TARSKI.def1 x z).mp hzx]
            exact (YELLOW_0.def10 hex2).2.1 x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
        have hU_gr : ∀ b, b ∈ T.carrier → LATTICE3.isLEThan T b (B ∪ TARSKI.singleton x) →
            ORDERS_2.le T b (YELLOW_0.inf (TARSKI.upair (YELLOW_0.inf B T) x) T) := by
          intro b hbT hbU
          apply (YELLOW_0.def10 hex2).2.2.1 b hbT
          intro z _ hz2
          rcases (TARSKI.def2 _ _ z).mp hz2 with hz | hz
          · rw [hz]; exact (YELLOW_0.def10 hexB).2.2.1 b hbT fun u huT huB =>
              hbU u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inl huB))
          · rw [hz]; exact hbU x hxT ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        have hexU : YELLOW_0.exInfOf (B ∪ TARSKI.singleton x) T :=
          ⟨_, hinf2_T, hU_le, hU_gr, fun c hc hcL hcg =>
            hT.2.2.2 _ _ hc hinf2_T (hU_gr c hc hcL) (hcg _ hinf2_T hU_le)⟩
        have hinfU_eq : YELLOW_0.inf (B ∪ TARSKI.singleton x) T =
            YELLOW_0.inf (TARSKI.upair (YELLOW_0.inf B T) x) T := by
          have hd := YELLOW_0.def10 hexU
          exact hT.2.2.2 _ _ hd.1 hinf2_T (hU_gr _ hd.1 hd.2.1) (hd.2.2.1 _ hinf2_T hU_le)
        exact ⟨hexU, hinfU_eq.symm ▸ hinf2_S⟩
    exact (hP X hXfin hXsub hXne).2
  · intro h x y hxS hyS _
    exact h (TARSKI.upair x y)
      (fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hxS) (· ▸ hyS))
      (FINSET_1.upair_isFinite x y)
      (fun he => not_mem_empty x (he ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl)))

/-- Mizar `WAYBEL21:15` — a full non-empty `SubRelStr S` of a sup-semilattice `T` is
    `join-inheriting` iff `sup(X, T) ∈ S` for every finite non-empty `X ⊆ S`. -/
theorem th15 {T S : ORDERS_2.RelStr.{u}}
    (hT : WAYBEL_0.isSupSemilattice T)
    (hSub : YELLOW_0.isSubRelStr T S) :
    YELLOW_0.isJoinInheriting T S ↔
      ∀ X, X ⊆ S.carrier → FINSET_1.isFinite X → X ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.sup X T ∈ S.carrier := by
  constructor
  · intro hji X hXsub hXfin hXne
    have hP : ∀ A, FINSET_1.isFinite A → A ⊆ S.carrier → A ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.exSupOf A T ∧ YELLOW_0.sup A T ∈ S.carrier := by
      intro A hAfin
      refine FINSET_1.sch_Finite
        (fun B => B ⊆ S.carrier → B ≠ (∅ : TarskiSet.{u}) →
          YELLOW_0.exSupOf B T ∧ YELLOW_0.sup B T ∈ S.carrier)
        hAfin (fun _ hne => False.elim (hne rfl))
        (fun x B _ _ hIH hB'sub _ => ?_)
      by_cases hBe : B = (∅ : TarskiSet.{u})
      · subst hBe
        have hsing : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton x = TARSKI.singleton x := by
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (not_mem_empty z).elim id, Or.inr⟩
        have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        rw [hsing]
        exact ⟨(YELLOW_0.th38 hT.2.1 hT.2.2.2 (hSub.1 x hxS)).1,
          by rw [(YELLOW_0.th39 hT.2.1 hT.2.2.2 (hSub.1 x hxS)).1]; exact hxS⟩
      · have hBsub : B ⊆ S.carrier := fun z hz => hB'sub z ((XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
        have hxS : x ∈ S.carrier := hB'sub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        obtain ⟨hexB, hsupB_S⟩ := hIH hBsub hBe
        have hxT := hSub.1 x hxS
        have hsupB_T := hSub.1 _ hsupB_S
        obtain ⟨m, hmT, hm1, hm2, hgr⟩ := hT.1.2 (YELLOW_0.sup B T) x hsupB_T hxT
        have hex2 : YELLOW_0.exSupOf (TARSKI.upair (YELLOW_0.sup B T) x) T :=
          ⟨m, hmT, fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2),
           fun b hb hbU => hgr b hb (hbU _ hsupB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
             (hbU x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))),
           fun c hc hcU hcg => hT.2.2.2 _ _ hc hmT
             (hcg m hmT (fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm1) (· ▸ hm2)))
             (hgr c hc (hcU _ hsupB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
               (hcU x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))))⟩
        have hsup2_S : YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup B T) x) T ∈ S.carrier :=
          hji (YELLOW_0.sup B T) x hsupB_S hxS hex2
        have hsup2_T := hSub.1 _ hsup2_S
        have hU_le : LATTICE3.isSetLEThan T (B ∪ TARSKI.singleton x)
            (YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup B T) x) T) := by
          intro z hzT hzU
          rcases (XBOOLE_0.def3 _ _ z).mp hzU with hzB | hzx
          · exact hT.2.2.1 _ _ _ hzT hsupB_T hsup2_T
              ((YELLOW_0.def9 hexB).2.1 z hzT hzB)
              ((YELLOW_0.def9 hex2).2.1 _ hsupB_T ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
          · rw [(TARSKI.def1 x z).mp hzx]
            exact (YELLOW_0.def9 hex2).2.1 x hxT ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
        have hU_gr : ∀ b, b ∈ T.carrier → LATTICE3.isSetLEThan T (B ∪ TARSKI.singleton x) b →
            ORDERS_2.le T (YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup B T) x) T) b := by
          intro b hbT hbU
          apply (YELLOW_0.def9 hex2).2.2.1 b hbT
          intro z _ hz2
          rcases (TARSKI.def2 _ _ z).mp hz2 with hz | hz
          · rw [hz]; exact (YELLOW_0.def9 hexB).2.2.1 b hbT fun u huT huB =>
              hbU u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inl huB))
          · rw [hz]; exact hbU x hxT ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        have hexU : YELLOW_0.exSupOf (B ∪ TARSKI.singleton x) T :=
          ⟨_, hsup2_T, hU_le, hU_gr, fun c hc hcU hcg =>
            hT.2.2.2 _ _ hc hsup2_T (hcg _ hsup2_T hU_le) (hU_gr c hc hcU)⟩
        have hsupU_eq : YELLOW_0.sup (B ∪ TARSKI.singleton x) T =
            YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup B T) x) T := by
          have hd := YELLOW_0.def9 hexU
          exact hT.2.2.2 _ _ hd.1 hsup2_T (hd.2.2.1 _ hsup2_T hU_le) (hU_gr _ hd.1 hd.2.1)
        exact ⟨hexU, hsupU_eq.symm ▸ hsup2_S⟩
    exact (hP X hXfin hXsub hXne).2
  · intro h x y hxS hyS _
    exact h (TARSKI.upair x y)
      (fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hxS) (· ▸ hyS))
      (FINSET_1.upair_isFinite x y)
      (fun he => not_mem_empty x (he ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl)))

/-- Mizar `WAYBEL21:16` — a meet-inheriting, filtered-infs-inheriting full non-empty `SubRelStr S`
    of an upper-bounded semilattice `T` containing `Top T` is `infs-inheriting`. -/
theorem th16 {T S : ORDERS_2.RelStr.{u}}
    (hT : WAYBEL_0.isSemilattice T) (_hTub : YELLOW_0.isUpperBounded T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hmi : YELLOW_0.isMeetInheriting T S) (htop : YELLOW_0.Top T ∈ S.carrier)
    (hfii : WAYBEL_0.isFilteredInfsInheriting T S) :
    YELLOW_0.isInfsInheriting T S := by
  intro A hA hexA
  by_cases hAe : A = (∅ : TarskiSet.{u})
  · subst hAe; exact htop
  · let F := AXIOMS.sep S.carrier (fun z =>
      ∃ Y, Y ⊆ A ∧ FINSET_1.isFinite Y ∧ Y ≠ (∅ : TarskiSet.{u}) ∧
        YELLOW_0.exInfOf Y T ∧ z = YELLOW_0.inf Y T)
    have hFsub : F ⊆ S.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hAsubF : A ⊆ F := by
      intro a haA
      have haS := hA a haA
      have haT := hSub.1 a haS
      exact (AXIOMS.sep_iff _ _ a).mpr ⟨haS, TARSKI.singleton a,
        fun z hz => ((TARSKI.def1 a z).mp hz).symm ▸ haA,
        FINSET_1.singleton_isFinite a,
        fun he => not_mem_empty a (he ▸ (TARSKI.def1 a a).mpr rfl),
        (YELLOW_0.th38 hT.2.1 hT.2.2.2 haT).2,
        ((YELLOW_0.th39 hT.2.1 hT.2.2.2 haT).2).symm⟩
    have hFne : F ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAe
      intro he; have hm := hAsubF a ha; rw [he] at hm; exact not_mem_empty _ hm
    have hFfilt : WAYBEL_0.isFiltered S F := by
      intro z1 z2 hz1S hz2S hz1F hz2F
      obtain ⟨Y1, hY1A, hY1fin, hY1ne, hexY1, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz1F).2
      obtain ⟨Y2, hY2A, hY2fin, hY2ne, hexY2, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz2F).2
      let Y := Y1 ∪ Y2
      have hYA : Y ⊆ A := fun u hu => ((XBOOLE_0.def3 _ _ u).mp hu).elim (hY1A u) (hY2A u)
      have hYS : Y ⊆ S.carrier := fun u hu => hA u (hYA u hu)
      have hYT : Y ⊆ T.carrier := fun u hu => hSub.1 u (hYS u hu)
      have hYfin : FINSET_1.isFinite Y := FINSET_1.union_isFinite hY1fin hY2fin
      have hYne : Y ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨a, ha⟩ := XBOOLE_0.th7 hY1ne
        intro he; have hm : a ∈ Y := (XBOOLE_0.def3 _ _ a).mpr (Or.inl ha); rw [he] at hm; exact not_mem_empty _ hm
      have hexY : YELLOW_0.exInfOf Y T := (YELLOW_0.th55 hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2).mp hT.1 Y hYfin hYne hYT
      have hinfY_S : YELLOW_0.inf Y T ∈ S.carrier := (th14 hT hSub).mp hmi Y hYS hYfin hYne
      refine ⟨YELLOW_0.inf Y T, hinfY_S,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hinfY_S, Y, hYA, hYfin, hYne, hexY, rfl⟩, ?_, ?_⟩
      · exact YELLOW_0.th60 hFull
          ((YELLOW_0.def10 hexY1).2.2.1 _ (hSub.1 _ hinfY_S) fun u huT hu1 =>
            (YELLOW_0.def10 hexY).2.1 u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inl hu1))) hinfY_S hz1S
      · exact YELLOW_0.th60 hFull
          ((YELLOW_0.def10 hexY2).2.2.1 _ (hSub.1 _ hinfY_S) fun u huT hu2 =>
            (YELLOW_0.def10 hexY).2.1 u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inr hu2))) hinfY_S hz2S
    have hinfA_T := (YELLOW_0.def10 hexA).1
    have hleF : LATTICE3.isLEThan T (YELLOW_0.inf A T) F := by
      intro z _ hzF
      obtain ⟨Y, hYA, _, _, hexY, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzF).2
      exact (YELLOW_0.def10 hexY).2.2.1 _ hinfA_T fun u huT huY =>
        (YELLOW_0.def10 hexA).2.1 u huT (hYA u huY)
    have hgrF : ∀ b, b ∈ T.carrier → LATTICE3.isLEThan T b F → ORDERS_2.le T b (YELLOW_0.inf A T) :=
      fun b hbT hbF => (YELLOW_0.def10 hexA).2.2.1 b hbT fun u huT huA => hbF u huT (hAsubF u huA)
    have hexF : YELLOW_0.exInfOf F T :=
      ⟨_, hinfA_T, hleF, hgrF, fun c hc hcL hcg =>
        hT.2.2.2 _ _ hc hinfA_T (hgrF c hc hcL) (hcg _ hinfA_T hleF)⟩
    have hinfF_eq : YELLOW_0.inf F T = YELLOW_0.inf A T := by
      have hd := YELLOW_0.def10 hexF
      exact hT.2.2.2 _ _ hd.1 hinfA_T (hgrF _ hd.1 hd.2.1) (hd.2.2.1 _ hinfA_T hleF)
    rw [← hinfF_eq]
    exact hfii F hFsub hFfilt hFne hexF

/-- Mizar `WAYBEL21:17` — a join-inheriting, directed-sups-inheriting full non-empty `SubRelStr S`
    of a lower-bounded sup-semilattice `T` containing `Bottom T` is `sups-inheriting`. -/
theorem th17 {T S : ORDERS_2.RelStr.{u}}
    (hT : WAYBEL_0.isSupSemilattice T) (_hTlb : YELLOW_0.isLowerBounded T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hji : YELLOW_0.isJoinInheriting T S) (hbot : YELLOW_0.Bottom T ∈ S.carrier)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting T S) :
    YELLOW_0.isSupsInheriting T S := by
  intro A hA hexA
  by_cases hAe : A = (∅ : TarskiSet.{u})
  · subst hAe; exact hbot
  · let F := AXIOMS.sep S.carrier (fun z =>
      ∃ Y, Y ⊆ A ∧ FINSET_1.isFinite Y ∧ Y ≠ (∅ : TarskiSet.{u}) ∧
        YELLOW_0.exSupOf Y T ∧ z = YELLOW_0.sup Y T)
    have hFsub : F ⊆ S.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hAsubF : A ⊆ F := by
      intro a haA
      have haS := hA a haA
      have haT := hSub.1 a haS
      exact (AXIOMS.sep_iff _ _ a).mpr ⟨haS, TARSKI.singleton a,
        fun z hz => ((TARSKI.def1 a z).mp hz).symm ▸ haA,
        FINSET_1.singleton_isFinite a,
        fun he => not_mem_empty a (he ▸ (TARSKI.def1 a a).mpr rfl),
        (YELLOW_0.th38 hT.2.1 hT.2.2.2 haT).1,
        ((YELLOW_0.th39 hT.2.1 hT.2.2.2 haT).1).symm⟩
    have hFne : F ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAe
      intro he; have hm := hAsubF a ha; rw [he] at hm; exact not_mem_empty _ hm
    have hFdir : WAYBEL_0.isDirected S F := by
      intro z1 z2 hz1S hz2S hz1F hz2F
      obtain ⟨Y1, hY1A, hY1fin, hY1ne, hexY1, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz1F).2
      obtain ⟨Y2, hY2A, hY2fin, hY2ne, hexY2, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz2F).2
      let Y := Y1 ∪ Y2
      have hYA : Y ⊆ A := fun u hu => ((XBOOLE_0.def3 _ _ u).mp hu).elim (hY1A u) (hY2A u)
      have hYS : Y ⊆ S.carrier := fun u hu => hA u (hYA u hu)
      have hYT : Y ⊆ T.carrier := fun u hu => hSub.1 u (hYS u hu)
      have hYfin : FINSET_1.isFinite Y := FINSET_1.union_isFinite hY1fin hY2fin
      have hYne : Y ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨a, ha⟩ := XBOOLE_0.th7 hY1ne
        intro he; have hm : a ∈ Y := (XBOOLE_0.def3 _ _ a).mpr (Or.inl ha); rw [he] at hm; exact not_mem_empty _ hm
      have hexY : YELLOW_0.exSupOf Y T := (YELLOW_0.th54 hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2).mp hT.1 Y hYfin hYne hYT
      have hsupY_S : YELLOW_0.sup Y T ∈ S.carrier := (th15 hT hSub).mp hji Y hYS hYfin hYne
      refine ⟨YELLOW_0.sup Y T, hsupY_S,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hsupY_S, Y, hYA, hYfin, hYne, hexY, rfl⟩, ?_, ?_⟩
      · exact YELLOW_0.th60 hFull
          ((YELLOW_0.def9 hexY1).2.2.1 _ (hSub.1 _ hsupY_S) fun u huT hu1 =>
            (YELLOW_0.def9 hexY).2.1 u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inl hu1))) hz1S hsupY_S
      · exact YELLOW_0.th60 hFull
          ((YELLOW_0.def9 hexY2).2.2.1 _ (hSub.1 _ hsupY_S) fun u huT hu2 =>
            (YELLOW_0.def9 hexY).2.1 u huT ((XBOOLE_0.def3 _ _ u).mpr (Or.inr hu2))) hz2S hsupY_S
    have hsupA_T := (YELLOW_0.def9 hexA).1
    have hleF : LATTICE3.isSetLEThan T F (YELLOW_0.sup A T) := by
      intro z _ hzF
      obtain ⟨Y, hYA, _, _, hexY, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzF).2
      exact (YELLOW_0.def9 hexY).2.2.1 _ hsupA_T fun u huT huY =>
        (YELLOW_0.def9 hexA).2.1 u huT (hYA u huY)
    have hgrF : ∀ b, b ∈ T.carrier → LATTICE3.isSetLEThan T F b → ORDERS_2.le T (YELLOW_0.sup A T) b :=
      fun b hbT hbF => (YELLOW_0.def9 hexA).2.2.1 b hbT fun u huT huA => hbF u huT (hAsubF u huA)
    have hexF : YELLOW_0.exSupOf F T :=
      ⟨_, hsupA_T, hleF, hgrF, fun c hc hcU hcg =>
        hT.2.2.2 _ _ hc hsupA_T (hcg _ hsupA_T hleF) (hgrF c hc hcU)⟩
    have hsupF_eq : YELLOW_0.sup F T = YELLOW_0.sup A T := by
      have hd := YELLOW_0.def9 hexF
      exact hT.2.2.2 _ _ hd.1 hsupA_T (hd.2.2.1 _ hsupA_T hleF) (hgrF _ hd.1 hd.2.1)
    rw [← hsupF_eq]
    exact hdsi F hFsub hFdir hFne hexF

/-- Mizar `WAYBEL21:18` — an infs-inheriting full non-empty `SubRelStr S` of a complete lattice `T`
    is complete. -/
theorem th18 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hii : YELLOW_0.isInfsInheriting T S) :
    LATTICE3.isCompletePoset S :=
  (YELLOW_2.th30 hTP hTC hSne hSub hFull hii).2

/-- Mizar `WAYBEL21:19` — a sups-inheriting full non-empty `SubRelStr S` of a complete lattice `T`
    is complete. -/
theorem th19 {T S : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    (hSub : YELLOW_0.isSubRelStr T S) (hFull : YELLOW_0.isFull T S)
    (hsi : YELLOW_0.isSupsInheriting T S) :
    LATTICE3.isCompletePoset S := by
  intro X
  let X' := X ∩ S.carrier
  have hX'sub : X' ⊆ S.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hexT := (YELLOW_0.th17 hTC hTP.2.2 X').1
  have h64 := YELLOW_0.th64 hTP.2.1 hSub hFull hX'sub hexT (hsi X' hX'sub hexT)
  have hd := YELLOW_0.def9 h64.1
  refine ⟨YELLOW_0.sup X' S, hd.1, fun a haS haX => hd.2.1 a haS ((XBOOLE_0.def4 _ _ a).mpr ⟨haX, haS⟩),
    fun b hbS hbU => hd.2.2.1 b hbS fun a haS haX' => hbU a haS ((XBOOLE_0.def4 _ _ a).mp haX').1⟩

/-- Mizar `WAYBEL21:20` — `isInfsInheriting` transfers across equal `RelStr` and equal carrier. -/
theorem th20 {T1 T2 S1 S2 : ORDERS_2.RelStr.{u}}
    (hT : T1 = T2) (hF1 : YELLOW_0.isFull T1 S1) (hF2 : YELLOW_0.isFull T2 S2)
    (hcar : S1.carrier = S2.carrier) :
    YELLOW_0.isInfsInheriting T1 S1 → YELLOW_0.isInfsInheriting T2 S2 := by
  subst hT
  have heq : S1 = S2 := YELLOW_0.th57 hF1 hF2 hcar
  subst heq; exact id

/-- Mizar `WAYBEL21:21` — `isSupsInheriting` transfers across equal `RelStr` and equal carrier. -/
theorem th21 {T1 T2 S1 S2 : ORDERS_2.RelStr.{u}}
    (hT : T1 = T2) (hF1 : YELLOW_0.isFull T1 S1) (hF2 : YELLOW_0.isFull T2 S2)
    (hcar : S1.carrier = S2.carrier) :
    YELLOW_0.isSupsInheriting T1 S1 → YELLOW_0.isSupsInheriting T2 S2 := by
  subst hT
  have heq : S1 = S2 := YELLOW_0.th57 hF1 hF2 hcar
  subst heq; exact id

/-- Mizar `WAYBEL21:22` — `isDirectedSupsInheriting` transfers across equal `RelStr` and equal carrier. -/
theorem th22 {T1 T2 S1 S2 : ORDERS_2.RelStr.{u}}
    (hT : T1 = T2) (hF1 : YELLOW_0.isFull T1 S1) (hF2 : YELLOW_0.isFull T2 S2)
    (hcar : S1.carrier = S2.carrier) :
    WAYBEL_0.isDirectedSupsInheriting T1 S1 → WAYBEL_0.isDirectedSupsInheriting T2 S2 := by
  subst hT
  have heq : S1 = S2 := YELLOW_0.th57 hF1 hF2 hcar
  subst heq; exact id

/-- Mizar `WAYBEL21:23` — `isFilteredInfsInheriting` transfers across equal `RelStr` and equal carrier. -/
theorem th23 {T1 T2 S1 S2 : ORDERS_2.RelStr.{u}}
    (hT : T1 = T2) (hF1 : YELLOW_0.isFull T1 S1) (hF2 : YELLOW_0.isFull T2 S2)
    (hcar : S1.carrier = S2.carrier) :
    WAYBEL_0.isFilteredInfsInheriting T1 S1 → WAYBEL_0.isFilteredInfsInheriting T2 S2 := by
  subst hT
  have heq : S1 = S2 := YELLOW_0.th57 hF1 hF2 hcar
  subst heq; exact id


/-! ### Nets and limits -/

/-- Mizar `WAYBEL21:24` — for a continuous function `f : S → T` between non-empty `TopSpace`s
    and a net `N` of `S`, `f.:(Lim N) ⊆ Lim (f * N)`. -/
theorem th24 {S T : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S) (hTtop : PRE_TOPC.isTopSpace T)
    {N : WAYBEL_0.NetStr S.toOneSorted} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S T f) :
    RELAT_1.image f (YELLOW_6.Lim N) ⊆ YELLOW_6.Lim (WAYBEL_9.compNet hSne hTne hf N) := by
  intro y hy
  obtain ⟨x, hxd, hxLim, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy
  have hxS : x ∈ S.carrier := (hf.2.1 hTne) ▸ hxd
  have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
    (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 hxd))).2
  refine YELLOW_6.def15.mpr ⟨hfxT, fun V hV => ?_⟩
  -- V is a neighborhood of f.x in T, so f.x ∈ Int V ⊆ V, Int V open in T
  have hInt_open : PRE_TOPC.isOpen T (TOPS_1.Int T V) := TOPS_1.Int_isOpen hTtop V
  have hfx_Int : FUNCT_1.apply f x ∈ TOPS_1.Int T V := hV.2
  have hInt_sub : TOPS_1.Int T V ⊆ V := fun z hz => TOPS_1.th16 hV.1 z hz
  have hInt_T : TOPS_1.Int T V ⊆ T.carrier := fun z hz => hV.1 z (hInt_sub z hz)
  -- Preimage U = f⁻¹(Int V) is open in S and contains x
  let U := RELAT_1.invimage f (TOPS_1.Int T V)
  have hU_sub : U ⊆ S.carrier := fun z hz => (hf.2.1 hTne) ▸ ((FUNCT_1.def7 hf.1.1.2).mp hz).1
  have hU_open : PRE_TOPC.isOpen S U := by
    -- By continuity, preimage of closed set (T  Int V) is closed, so preimage of Int V is open
    have hclT : PRE_TOPC.isClosed T (T.carrier \ TOPS_1.Int T V) := by
      show PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ TOPS_1.Int T V))
      have heq : T.carrier \ (T.carrier \ TOPS_1.Int T V) = TOPS_1.Int T V := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def5, XBOOLE_0.def5]
        exact ⟨fun ⟨hzT, h⟩ => Classical.byContradiction fun hn => h ⟨hzT, hn⟩,
          fun hz => ⟨hInt_T z hz, fun h => h.2 hz⟩⟩
      rwa [heq]
    have hclS : PRE_TOPC.isClosed S (RELAT_1.invimage f (T.carrier \ TOPS_1.Int T V)) :=
      hcont _ (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1) hclT
    have heq : S.carrier \ RELAT_1.invimage f (T.carrier \ TOPS_1.Int T V) = U := by
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def5, FUNCT_1.def7 hf.1.1.2, FUNCT_1.def7 hf.1.1.2]
      constructor
      · intro ⟨hzS, hnot⟩
        have hzd : z ∈ RELAT_1.dom f := (hf.2.1 hTne).symm ▸ hzS
        have hfzT : FUNCT_1.apply f z ∈ T.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 hzd))).2
        refine ⟨hzd, Classical.byContradiction fun hn => hnot ⟨hzd, (XBOOLE_0.def5 _ _ _).mpr ⟨hfzT, hn⟩⟩⟩
      · intro ⟨hzd, hfz⟩
        exact ⟨(hf.2.1 hTne) ▸ hzd, fun ⟨_, h⟩ => ((XBOOLE_0.def5 _ _ _).mp h).2 hfz⟩
    rw [← heq]
    exact hclS
  have hxU : x ∈ U := (FUNCT_1.def7 hf.1.1.2).mpr ⟨hxd, hfx_Int⟩
  have hUnbhd : CONNSP_2.isNeighborhoodOfPoint S x U :=
    ⟨hU_sub, ((TOPS_1.th23 hStop hU_sub).1 hU_open).symm ▸ hxU⟩
  obtain ⟨i, hiN, hiU⟩ := (YELLOW_6.def15.mp hxLim).2 U hUnbhd
  refine ⟨i, hiN, fun j hjN hij => ?_⟩
  have hNjU := hiU j hjN hij
  have hNj_dom : j ∈ RELAT_1.dom (RELAT_1.comp N.mapping f) := by
    have hjd : j ∈ RELAT_1.dom N.mapping := (N.mapping_fn.2.1 hSne).symm ▸ hjN
    have hNjS : FUNCT_1.apply N.mapping j ∈ S.carrier :=
      (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 hjd))).2
    have hfd : FUNCT_1.apply N.mapping j ∈ RELAT_1.dom f := (hf.2.1 hTne).symm ▸ hNjS
    exact (RELAT_1.dom_iff _ j).mpr ⟨FUNCT_1.apply f (FUNCT_1.apply N.mapping j),
      (RELAT_1.def8 _ _ j _).mpr ⟨FUNCT_1.apply N.mapping j, FUNCT_1.def2.1 hjd, FUNCT_1.def2.1 hfd⟩⟩
  change FUNCT_1.apply (RELAT_1.comp N.mapping f) j ∈ V
  rw [FUNCT_1.th12 N.mapping_fn.1.1.2 hf.1.1.2 hNj_dom]
  exact hInt_sub _ ((FUNCT_1.def7 hf.1.1.2).mp hNjU).2

/-- Mizar `WAYBEL21:def 2` — compatibility of `isAntitoneNet`:
    `N is antitone ↔ ∀ i j ∈ N, i ≤ j → N.j ≤ N.i`. -/
theorem def2 {T : ORDERS_2.RelStr.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T.toOneSorted} :
    WAYBEL_0.isAntitoneNet N ↔
      ∀ i j, i ∈ N.carrier → j ∈ N.carrier → ORDERS_2.le N.toRelStr i j →
        ORDERS_2.le T (FUNCT_1.apply N.mapping j) (FUNCT_1.apply N.mapping i) :=
  Iff.rfl

/-- Cluster registration: `{x} opp+id` is transitive, directed, monotone, and antitone. -/
theorem reg_singleton_oppPlusId {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hr : ORDERS_2.isReflexive T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    let hX : TARSKI.singleton x ⊆ T.carrier := fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
    let N := YELLOW_9.oppPlusId hTne hX
    ORDERS_2.isTransitive N.toRelStr ∧ WAYBEL_0.isDirected N.toRelStr N.carrier ∧
    WAYBEL_0.isMonotoneNet N ∧ WAYBEL_0.isAntitoneNet N := by
  intro hX N
  have hle : ∀ i j, i ∈ N.carrier → j ∈ N.carrier → ORDERS_2.le N.toRelStr i j := by
    intro i j hi hj
    have hei : i = x := (TARSKI.def1 x i).mp hi
    have hej : j = x := (TARSKI.def1 x j).mp hj
    rw [hei, hej]
    show TARSKI.pair x x ∈ RELAT_1.converse (YELLOW_0.subrelstr T (TARSKI.singleton x)).InternalRel
    rw [RELAT_1.def7]
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hr x hx, ZFMISC_1.th87.mpr ⟨(TARSKI.def1 x x).mpr rfl, (TARSKI.def1 x x).mpr rfl⟩⟩
  refine ⟨fun _ _ _ ha _ hc _ _ => hle _ _ ha hc,
    fun a b ha _ _ _ => ⟨a, ha, ha, hle a a ha ha, hle b a (by assumption) ha⟩,
    fun i j hi hj _ => ?_, fun i j hi hj _ => ?_⟩
  · have hei : i = x := (TARSKI.def1 x i).mp hi
    have hej : j = x := (TARSKI.def1 x j).mp hj
    change ORDERS_2.le T (FUNCT_1.apply N.mapping i) (FUNCT_1.apply N.mapping j)
    rw [(YELLOW_9.th7 hTne hX).2 i hi, (YELLOW_9.th7 hTne hX).2 j hj, hei, hej]; exact hr x hx
  · have hei : i = x := (TARSKI.def1 x i).mp hi
    have hej : j = x := (TARSKI.def1 x j).mp hj
    change ORDERS_2.le T (FUNCT_1.apply N.mapping j) (FUNCT_1.apply N.mapping i)
    rw [(YELLOW_9.th7 hTne hX).2 i hi, (YELLOW_9.th7 hTne hX).2 j hj, hei, hej]; exact hr x hx

/-- Cluster registration: existence of a monotone, antitone, reflexive net of any non-empty reflexive `RelStr`. -/
theorem reg_exists_monotone_antitone_net {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hr : ORDERS_2.isReflexive T) :
    ∃ N : WAYBEL_0.NetStr T.toOneSorted,
      WAYBEL_0.isNet N ∧ ORDERS_2.isReflexive N.toRelStr ∧
      WAYBEL_0.isMonotoneNet N ∧ WAYBEL_0.isAntitoneNet N := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hTne
  have hX : TARSKI.singleton x ⊆ T.carrier := fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
  have hreg := reg_singleton_oppPlusId hTne hr hx
  refine ⟨YELLOW_9.oppPlusId hTne hX, ⟨hreg.1, hreg.2.1, fun h => not_mem_empty x (h ▸ (TARSKI.def1 x x).mpr rfl)⟩,
    fun i hi => by
      have hei : i = x := (TARSKI.def1 x i).mp hi
      rw [hei]
      show TARSKI.pair x x ∈ RELAT_1.converse (YELLOW_0.subrelstr T (TARSKI.singleton x)).InternalRel
      rw [RELAT_1.def7]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hr x hx, ZFMISC_1.th87.mpr ⟨(TARSKI.def1 x x).mpr rfl, (TARSKI.def1 x x).mpr rfl⟩⟩,
    hreg.2.2.1, hreg.2.2.2⟩

/-- Cluster registration: `F opp+id` is antitone for any non-empty subset `F` of `T`. -/
theorem reg_oppPlusId_antitone {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {F : TarskiSet.{u}} (hF : F ⊆ T.carrier) :
    WAYBEL_0.isAntitoneNet (YELLOW_9.oppPlusId hTne hF) := by
  intro i j hi hj hij
  change ORDERS_2.le T (FUNCT_1.apply (YELLOW_9.oppPlusId hTne hF).mapping j)
    (FUNCT_1.apply (YELLOW_9.oppPlusId hTne hF).mapping i)
  rw [(YELLOW_9.th7 hTne hF).2 i hi, (YELLOW_9.th7 hTne hF).2 j hj]
  have h1 : TARSKI.pair j i ∈ (YELLOW_0.subrelstr T F).InternalRel := (RELAT_1.def7 _ _ _).mp hij
  exact ((XBOOLE_0.def4 _ _ _).mp h1).1

/-- Cluster registration: for monotone `f : S → T` and antitone `N`, `f * N` is antitone. -/
theorem reg_compNet_antitone {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmono : ORDERS_3.isMonotone S T f)
    {N : WAYBEL_0.NetStr S.toOneSorted} (hant : WAYBEL_0.isAntitoneNet N) :
    WAYBEL_0.isAntitoneNet (WAYBEL_9.compNet hSne hTne hf N) := by
  intro i j hi hj hij
  have hid : i ∈ RELAT_1.dom N.mapping := (N.mapping_fn.2.1 hSne).symm ▸ hi
  have hjd : j ∈ RELAT_1.dom N.mapping := (N.mapping_fn.2.1 hSne).symm ▸ hj
  have hNiS : FUNCT_1.apply N.mapping i ∈ S.carrier := (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 hid))).2
  have hNjS : FUNCT_1.apply N.mapping j ∈ S.carrier := (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 hjd))).2
  have hcd_i : i ∈ RELAT_1.dom (RELAT_1.comp N.mapping f) :=
    (RELAT_1.dom_iff _ i).mpr ⟨FUNCT_1.apply f (FUNCT_1.apply N.mapping i),
      (RELAT_1.def8 _ _ i _).mpr ⟨FUNCT_1.apply N.mapping i, FUNCT_1.def2.1 hid,
        FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hNiS)⟩⟩
  have hcd_j : j ∈ RELAT_1.dom (RELAT_1.comp N.mapping f) :=
    (RELAT_1.dom_iff _ j).mpr ⟨FUNCT_1.apply f (FUNCT_1.apply N.mapping j),
      (RELAT_1.def8 _ _ j _).mpr ⟨FUNCT_1.apply N.mapping j, FUNCT_1.def2.1 hjd,
        FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hNjS)⟩⟩
  change ORDERS_2.le T (FUNCT_1.apply (RELAT_1.comp N.mapping f) j)
    (FUNCT_1.apply (RELAT_1.comp N.mapping f) i)
  rw [FUNCT_1.th12 N.mapping_fn.1.1.2 hf.1.1.2 hcd_i, FUNCT_1.th12 N.mapping_fn.1.1.2 hf.1.1.2 hcd_j]
  exact hmono _ _ hNjS hNiS (hant i j hi hj hij)

/-- Mizar `WAYBEL21:25` — for a net `N` in a complete lattice `S`,
    `{ inf { N.i | i ≥ j } | j ∈ N }` is a directed non-empty subset of `S`. -/
theorem th25 {S : ORDERS_2.RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S)
    {N : WAYBEL_0.NetStr S.toOneSorted} (hN : WAYBEL_0.isNet N) :
    WAYBEL11.tailInfs N ⊆ S.carrier ∧
    WAYBEL11.tailInfs N ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isDirected S (WAYBEL11.tailInfs N) := by
  have hsub : WAYBEL11.tailInfs N ⊆ S.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
  have hne : WAYBEL11.tailInfs N ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j, hj⟩ := XBOOLE_0.th7 hN.2.2
    have hinf_mem : YELLOW_0.inf (WAYBEL11.tailSet N j) S ∈ S.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hSC hSP.2.2 _).2).1
    have hm : YELLOW_0.inf (WAYBEL11.tailSet N j) S ∈ WAYBEL11.tailInfs N :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hinf_mem, j, hj, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  have hdir : WAYBEL_0.isDirected S (WAYBEL11.tailInfs N) := by
    intro x y _ _ hx hy
    obtain ⟨j1, hj1, rfl⟩ := ((AXIOMS.sep_iff _ _ x).mp hx).2
    obtain ⟨j2, hj2, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hy).2
    obtain ⟨j3, hj3, _, h13, h23⟩ := hN.2.1 j1 j2 hj1 hj2 hj1 hj2
    have hex1 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j1)).2
    have hex2 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j2)).2
    have hex3 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j3)).2
    have h3S := (YELLOW_0.def10 hex3).1
    refine ⟨YELLOW_0.inf (WAYBEL11.tailSet N j3) S, h3S,
      (AXIOMS.sep_iff _ _ _).mpr ⟨h3S, j3, hj3, rfl⟩, ?_, ?_⟩
    · apply (YELLOW_0.def10 hex3).2.2.1 _ (YELLOW_0.def10 hex1).1
      intro z hzS hz3
      obtain ⟨i, hiN, hj3i, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hz3).2
      exact (YELLOW_0.def10 hex1).2.1 _ hzS
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hzS, i, hiN, hN.1 j1 j3 i hj1 hj3 hiN h13 hj3i, rfl⟩)
    · apply (YELLOW_0.def10 hex3).2.2.1 _ (YELLOW_0.def10 hex2).1
      intro z hzS hz3
      obtain ⟨i, hiN, hj3i, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hz3).2
      exact (YELLOW_0.def10 hex2).2.1 _ hzS
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hzS, i, hiN, hN.1 j2 j3 i hj2 hj3 hiN h23 hj3i, rfl⟩)
  exact ⟨hsub, hne, hdir⟩

/-- Mizar `WAYBEL21:26` — for a monotone reflexive net `N` in a non-empty poset `S`,
    `{ inf { N.i | i ≥ j } | j ∈ N }` is a directed non-empty subset of `S`. -/
theorem th26 {S : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSP : ORDERS_2.isPoset S)
    {N : WAYBEL_0.NetStr S.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hNr : ORDERS_2.isReflexive N.toRelStr) (hNmono : WAYBEL_0.isMonotoneNet N) :
    WAYBEL11.tailInfs N ⊆ S.carrier ∧
    WAYBEL11.tailInfs N ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isDirected S (WAYBEL11.tailInfs N) := by
  have hinf_eq : ∀ j, j ∈ N.carrier → YELLOW_0.inf (WAYBEL11.tailSet N j) S = FUNCT_1.apply N.mapping j := by
    intro j hj
    have hNjS : FUNCT_1.apply N.mapping j ∈ S.carrier :=
      (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hSne).symm ▸ hj)))).2
    have hNj_mem : FUNCT_1.apply N.mapping j ∈ WAYBEL11.tailSet N j :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hNjS, j, hj, hNr j hj, rfl⟩
    have hle : LATTICE3.isLEThan S (FUNCT_1.apply N.mapping j) (WAYBEL11.tailSet N j) := by
      intro z _ hz
      obtain ⟨i, hiN, hji, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hz).2
      exact hNmono j i hj hiN hji
    have hgr : ∀ b, b ∈ S.carrier → LATTICE3.isLEThan S b (WAYBEL11.tailSet N j) →
        ORDERS_2.le S b (FUNCT_1.apply N.mapping j) := fun b hbS hbL => hbL _ hNjS hNj_mem
    have hex : YELLOW_0.exInfOf (WAYBEL11.tailSet N j) S :=
      ⟨_, hNjS, hle, hgr, fun c hc hcL hcg => hSP.2.2 _ _ hc hNjS (hgr c hc hcL) (hcg _ hNjS hle)⟩
    have hd := YELLOW_0.def10 hex
    exact hSP.2.2 _ _ hd.1 hNjS (hgr _ hd.1 hd.2.1) (hd.2.2.1 _ hNjS hle)
  refine ⟨fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := XBOOLE_0.th7 hN.2.2
    have hNjS : FUNCT_1.apply N.mapping j ∈ S.carrier :=
      (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hSne).symm ▸ hj)))).2
    have hm : YELLOW_0.inf (WAYBEL11.tailSet N j) S ∈ WAYBEL11.tailInfs N :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(hinf_eq j hj).symm ▸ hNjS, j, hj, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  · intro x y _ _ hx hy
    obtain ⟨j1, hj1, rfl⟩ := ((AXIOMS.sep_iff _ _ x).mp hx).2
    obtain ⟨j2, hj2, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hy).2
    obtain ⟨j3, hj3, _, h13, h23⟩ := hN.2.1 j1 j2 hj1 hj2 hj1 hj2
    have hNj3S : FUNCT_1.apply N.mapping j3 ∈ S.carrier :=
      (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hSne).symm ▸ hj3)))).2
    refine ⟨YELLOW_0.inf (WAYBEL11.tailSet N j3) S, (hinf_eq j3 hj3).symm ▸ hNj3S,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(hinf_eq j3 hj3).symm ▸ hNj3S, j3, hj3, rfl⟩, ?_, ?_⟩
    · rw [hinf_eq j1 hj1, hinf_eq j3 hj3]; exact hNmono j1 j3 hj1 hj3 h13
    · rw [hinf_eq j2 hj2, hinf_eq j3 hj3]; exact hNmono j2 j3 hj2 hj3 h23

/-- Mizar `WAYBEL21:27` — if `rng N.mapping ⊆ X` for a non-empty `NetStr N`,
    then `N is_eventually_in X`. -/
theorem th27 {S : STRUCT_0.OneSorted.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr S} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hrng : RELAT_1.rng N.mapping ⊆ X) :
    WAYBEL_0.isEventuallyIn N X := by
  obtain ⟨i, hi⟩ := XBOOLE_0.th7 hNne
  refine ⟨i, hi, fun j hj _ => hrng _ ((FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, (N.mapping_fn.2.1 hSne).symm ▸ hj, rfl⟩)⟩

/-- Mizar `WAYBEL21:28` — for a filtered non-empty subset `F` of an `/\-complete` poset `R`
    (here a complete poset), `lim_inf (F opp+id) = inf F`. -/
theorem th28 {R : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hRP : ORDERS_2.isPoset R) (hRC : LATTICE3.isCompletePoset R)
    {F : TarskiSet.{u}} (hF : F ⊆ R.carrier) (hFne : F ≠ (∅ : TarskiSet.{u}))
    (hFfilt : WAYBEL_0.isFiltered R F) :
    WAYBEL11.limInf (YELLOW_9.oppPlusId hRne hF) = YELLOW_0.inf F R := by
  let N := YELLOW_9.oppPlusId hRne hF
  have htail_inf : ∀ j, j ∈ F → YELLOW_0.inf (WAYBEL11.tailSet N j) R = YELLOW_0.inf F R := by
    intro j hjF
    have hexF := (YELLOW_0.th17 hRC hRP.2.2 F).2
    have hexT := (YELLOW_0.th17 hRC hRP.2.2 (WAYBEL11.tailSet N j)).2
    apply hRP.2.2 _ _ (YELLOW_0.def10 hexT).1 (YELLOW_0.def10 hexF).1
    · apply (YELLOW_0.def10 hexF).2.2.1 _ (YELLOW_0.def10 hexT).1
      intro x hxR hxF
      obtain ⟨z, hzR, hzF, hzx, hzj⟩ := hFfilt x j hxR (hF j hjF) hxF hjF
      have hji : ORDERS_2.le N.toRelStr j z := by
        show TARSKI.pair j z ∈ RELAT_1.converse (YELLOW_0.subrelstr R F).InternalRel
        rw [RELAT_1.def7]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hzj, ZFMISC_1.th87.mpr ⟨hzF, hjF⟩⟩
      have hz_tail : z ∈ WAYBEL11.tailSet N j :=
        (AXIOMS.sep_iff _ _ z).mpr ⟨hzR, z, hzF, hji, (YELLOW_9.th7 hRne hF).2 z hzF⟩
      exact hRP.2.1 _ _ _ (YELLOW_0.def10 hexT).1 hzR hxR
        ((YELLOW_0.def10 hexT).2.1 z hzR hz_tail) hzx
    · apply (YELLOW_0.def10 hexT).2.2.1 _ (YELLOW_0.def10 hexF).1
      intro x hxR hxT
      obtain ⟨i, hiF, _, rfl⟩ := ((AXIOMS.sep_iff _ _ x).mp hxT).2
      rw [(YELLOW_9.th7 hRne hF).2 i hiF]
      exact (YELLOW_0.def10 hexF).2.1 i (hF i hiF) hiF
  have hTI : WAYBEL11.tailInfs N = TARSKI.singleton (YELLOW_0.inf F R) := by
    apply TARSKI.th1; intro y
    unfold WAYBEL11.tailInfs; rw [AXIOMS.sep_iff, TARSKI.def1]
    constructor
    · rintro ⟨_, j, hjF, rfl⟩; exact htail_inf j hjF
    · rintro rfl
      obtain ⟨j, hjF⟩ := XBOOLE_0.th7 hFne
      exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hRC hRP.2.2 F).2).1, j, hjF, (htail_inf j hjF).symm⟩
  unfold WAYBEL11.limInf
  rw [hTI]
  exact (YELLOW_0.th39 hRP.1 hRP.2.2 (YELLOW_0.def10 (YELLOW_0.th17 hRC hRP.2.2 F).2).1).1

/-- Mizar `WAYBEL21:29` — for monotone `f : S → T` and non-empty filtered `X ⊆ S`,
    `lim_inf (f * (X opp+id)) = inf (f.:X)`. -/
theorem th29 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {X f : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hXfilt : WAYBEL_0.isFiltered S X)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmono : ORDERS_3.isMonotone S T f) :
    WAYBEL11.limInf (R := T) (WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId hSne hX)) =
      YELLOW_0.inf (RELAT_1.image f X) T := by
  let N := WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId hSne hX)
  have hNapp : ∀ i, i ∈ X → FUNCT_1.apply N.mapping i = FUNCT_1.apply f i := by
    intro i hiX
    have hid : i ∈ RELAT_1.dom (YELLOW_9.oppPlusId hSne hX).mapping :=
      ((YELLOW_9.oppPlusId hSne hX).mapping_fn.2.1 hSne).symm ▸ hiX
    have hfd : FUNCT_1.apply (YELLOW_9.oppPlusId hSne hX).mapping i ∈ RELAT_1.dom f := by
      rw [(YELLOW_9.th7 hSne hX).2 i hiX]; exact (hf.2.1 hTne).symm ▸ hX i hiX
    have hcd : i ∈ RELAT_1.dom N.mapping :=
      (RELAT_1.dom_iff _ i).mpr ⟨FUNCT_1.apply f (FUNCT_1.apply (YELLOW_9.oppPlusId hSne hX).mapping i),
        (RELAT_1.def8 _ _ i _).mpr ⟨_, FUNCT_1.def2.1 hid, FUNCT_1.def2.1 hfd⟩⟩
    change FUNCT_1.apply (RELAT_1.comp (YELLOW_9.oppPlusId hSne hX).mapping f) i = _
    rw [FUNCT_1.th12 (YELLOW_9.oppPlusId hSne hX).mapping_fn.1.1.2 hf.1.1.2 hcd, (YELLOW_9.th7 hSne hX).2 i hiX]
  have htail_inf : ∀ j, j ∈ X → YELLOW_0.inf (WAYBEL11.tailSet N j) T = YELLOW_0.inf (RELAT_1.image f X) T := by
    intro j hjX
    have hexF := (YELLOW_0.th17 hTC hTP.2.2 (RELAT_1.image f X)).2
    have hexT := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailSet N j)).2
    apply hTP.2.2 _ _ (YELLOW_0.def10 hexT).1 (YELLOW_0.def10 hexF).1
    · apply (YELLOW_0.def10 hexF).2.2.1 _ (YELLOW_0.def10 hexT).1
      intro y hyT hyImg
      obtain ⟨x, _, hxX, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hyImg
      obtain ⟨z, hzS, hzX, hzx, hzj⟩ := hXfilt x j (hX x hxX) (hX j hjX) hxX hjX
      have hfzT : FUNCT_1.apply f z ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hzS)))).2
      have hji : ORDERS_2.le N.toRelStr j z := by
        show TARSKI.pair j z ∈ RELAT_1.converse (YELLOW_0.subrelstr S X).InternalRel
        rw [RELAT_1.def7]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hzj, ZFMISC_1.th87.mpr ⟨hzX, hjX⟩⟩
      have hfz_tail : FUNCT_1.apply f z ∈ WAYBEL11.tailSet N j :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hfzT, z, hzX, hji, hNapp z hzX⟩
      exact hTP.2.1 _ _ _ (YELLOW_0.def10 hexT).1 hfzT hyT
        ((YELLOW_0.def10 hexT).2.1 _ hfzT hfz_tail) (hmono z x hzS (hX x hxX) hzx)
    · apply (YELLOW_0.def10 hexT).2.2.1 _ (YELLOW_0.def10 hexF).1
      intro y hyT hyTail
      obtain ⟨i, hiX, _, hyeq⟩ := ((AXIOMS.sep_iff _ _ y).mp hyTail).2
      have hyf : y = FUNCT_1.apply f i := hyeq.symm.trans (hNapp i hiX)
      rw [hyf] at hyT ⊢
      exact (YELLOW_0.def10 hexF).2.1 _ hyT
        ((FUNCT_1.def6 hf.1.1.2).mpr ⟨i, (hf.2.1 hTne).symm ▸ hX i hiX, hiX, rfl⟩)
  have hTI : WAYBEL11.tailInfs N = TARSKI.singleton (YELLOW_0.inf (RELAT_1.image f X) T) := by
    apply TARSKI.th1; intro y
    unfold WAYBEL11.tailInfs; rw [AXIOMS.sep_iff, TARSKI.def1]
    constructor
    · rintro ⟨_, j, hjX, rfl⟩; exact htail_inf j hjX
    · rintro rfl
      obtain ⟨j, hjX⟩ := XBOOLE_0.th7 hXne
      exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hTC hTP.2.2 _).2).1, j, hjX, (htail_inf j hjX).symm⟩
  unfold WAYBEL11.limInf
  rw [hTI]
  exact (YELLOW_0.th39 hTP.1 hTP.2.2 (YELLOW_0.def10 (YELLOW_0.th17 hTC hTP.2.2 _).2).1).1

/-- Mizar `WAYBEL21:30` — for monotone `f : S → T`, non-empty filtered `X ⊆ S`, and `Y = f.:X`,
    `f * (X opp+id)` is a subnet of `Y opp+id`. -/
theorem th30 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSt : ORDERS_2.isTransitive S) (hTt : ORDERS_2.isTransitive T)
    {X Y f : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hXfilt : WAYBEL_0.isFiltered S X)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hmono : ORDERS_3.isMonotone S T f)
    (hY : Y ⊆ T.carrier) (hYeq : Y = RELAT_1.image f X) :
    YELLOW_6.isSubnet (WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId hSne hX))
      (YELLOW_9.oppPlusId hTne hY) := by
  have hYne : Y ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
    have hm : FUNCT_1.apply f x ∈ Y := hYeq.symm ▸
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨x, (hf.2.1 hTne).symm ▸ hX x hx, hx, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  have hYfilt : WAYBEL_0.isFiltered T Y := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨x1, _, hx1, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp (hYeq ▸ hy1)
    obtain ⟨x2, _, hx2, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp (hYeq ▸ hy2)
    obtain ⟨x3, hx3S, hx3X, h31, h32⟩ := hXfilt x1 x2 (hX x1 hx1) (hX x2 hx2) hx1 hx2
    have hfx3Y : FUNCT_1.apply f x3 ∈ Y := hYeq.symm ▸
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨x3, (hf.2.1 hTne).symm ▸ hx3S, hx3X, rfl⟩
    exact ⟨FUNCT_1.apply f x3, hY _ hfx3Y, hfx3Y, hmono x3 x1 hx3S (hX x1 hx1) h31,
      hmono x3 x2 hx3S (hX x2 hx2) h32⟩
  have hNetX : WAYBEL_0.isNet (WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId hSne hX)) := by
    refine ⟨?_, ?_, hXne⟩
    · intro a b c ha hb hc hab hbc
      have hba : ORDERS_2.le S b a := ((XBOOLE_0.def4 _ _ _).mp ((RELAT_1.def7 _ _ _).mp hab)).1
      have hcb : ORDERS_2.le S c b := ((XBOOLE_0.def4 _ _ _).mp ((RELAT_1.def7 _ _ _).mp hbc)).1
      show TARSKI.pair a c ∈ RELAT_1.converse (YELLOW_0.subrelstr S X).InternalRel
      rw [RELAT_1.def7]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hSt c b a (hX c hc) (hX b hb) (hX a ha) hcb hba, ZFMISC_1.th87.mpr ⟨hc, ha⟩⟩
    · intro a b ha hb _ _
      obtain ⟨c, _, hcX, hca, hcb⟩ := hXfilt a b (hX a ha) (hX b hb) ha hb
      refine ⟨c, hcX, hcX, ?_, ?_⟩
      · show TARSKI.pair a c ∈ RELAT_1.converse (YELLOW_0.subrelstr S X).InternalRel
        rw [RELAT_1.def7]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hca, ZFMISC_1.th87.mpr ⟨hcX, ha⟩⟩
      · show TARSKI.pair b c ∈ RELAT_1.converse (YELLOW_0.subrelstr S X).InternalRel
        rw [RELAT_1.def7]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hcb, ZFMISC_1.th87.mpr ⟨hcX, hb⟩⟩
  have hNetY : WAYBEL_0.isNet (YELLOW_9.oppPlusId hTne hY) := by
    refine ⟨?_, ?_, hYne⟩
    · intro a b c ha hb hc hab hbc
      have hba : ORDERS_2.le T b a := ((XBOOLE_0.def4 _ _ _).mp ((RELAT_1.def7 _ _ _).mp hab)).1
      have hcb : ORDERS_2.le T c b := ((XBOOLE_0.def4 _ _ _).mp ((RELAT_1.def7 _ _ _).mp hbc)).1
      show TARSKI.pair a c ∈ RELAT_1.converse (YELLOW_0.subrelstr T Y).InternalRel
      rw [RELAT_1.def7]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hTt c b a (hY c hc) (hY b hb) (hY a ha) hcb hba, ZFMISC_1.th87.mpr ⟨hc, ha⟩⟩
    · intro a b ha hb _ _
      obtain ⟨c, _, hcY, hca, hcb⟩ := hYfilt a b (hY a ha) (hY b hb) ha hb
      refine ⟨c, hcY, hcY, ?_, ?_⟩
      · show TARSKI.pair a c ∈ RELAT_1.converse (YELLOW_0.subrelstr T Y).InternalRel
        rw [RELAT_1.def7]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hca, ZFMISC_1.th87.mpr ⟨hcY, ha⟩⟩
      · show TARSKI.pair b c ∈ RELAT_1.converse (YELLOW_0.subrelstr T Y).InternalRel
        rw [RELAT_1.def7]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hcb, ZFMISC_1.th87.mpr ⟨hcY, hb⟩⟩
  let e := RELAT_1.restrict f X
  have he_dom : RELAT_1.dom e = X := by
    rw [RELAT_1.th61, hf.2.1 hTne, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hX
  have he_fo : FUNCT_2.isFunctionOf e X Y := by
    refine ⟨⟨FUNCT_1.restrict_isFunction hf.1.1, fun p hp => ?_⟩,
      ⟨fun _ => he_dom, fun h => False.elim (hYne h)⟩⟩
    obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation f X) p hp
    have ⟨haX, hab⟩ := (RELAT_1.def11 f X a b).mp hp
    have hb : b = FUNCT_1.apply f a := (FUNCT_1.apply_of_mem hf.1.1.2 hab).symm
    exact ZFMISC_1.th87.mpr ⟨haX, hb ▸ hYeq.symm ▸
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, (hf.2.1 hTne).symm ▸ hX a haX, haX, rfl⟩⟩
  have hmap : (WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId hSne hX)).mapping =
      RELAT_1.comp e (YELLOW_9.oppPlusId hTne hY).mapping := by
    apply TARSKI.th1; intro p
    change p ∈ RELAT_1.comp (RELAT_1.id X) f ↔ p ∈ RELAT_1.comp e (RELAT_1.id Y)
    constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
      obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
      have ⟨haX, hac⟩ := (RELAT_1.def10 X a c).mp h1
      subst hac
      have hbY : b ∈ Y := hYeq.symm ▸ (FUNCT_1.def6 hf.1.1.2).mpr
        ⟨a, (hf.2.1 hTne).symm ▸ hX a haX, haX, (FUNCT_1.apply_of_mem hf.1.1.2 h2).symm⟩
      exact (RELAT_1.def8 _ _ a b).mpr ⟨b, (RELAT_1.def11 f X a b).mpr ⟨haX, h2⟩,
        (RELAT_1.def10 Y b b).mpr ⟨hbY, rfl⟩⟩
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
      obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
      have ⟨haX, h1'⟩ := (RELAT_1.def11 f X a c).mp h1
      have ⟨_, hcb⟩ := (RELAT_1.def10 Y c b).mp h2
      subst hcb
      exact (RELAT_1.def8 _ _ a c).mpr ⟨a, (RELAT_1.def10 X a a).mpr ⟨haX, rfl⟩, h1'⟩
  refine ⟨hNetX, hNetY, e, he_fo, hmap, fun m hmY => ?_⟩
  have hmY' : m ∈ RELAT_1.image f X := hYeq ▸ hmY
  obtain ⟨n, _, hnX, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hmY'
  refine ⟨n, hnX, fun p hpX hnp => ?_⟩
  have hpn : ORDERS_2.le S p n := ((XBOOLE_0.def4 _ _ _).mp ((RELAT_1.def7 _ _ _).mp hnp)).1
  have hep : FUNCT_1.apply e p = FUNCT_1.apply f p := FUNCT_1.th47 hf.1.1.2 (he_dom.symm ▸ hpX)
  rw [hep]
  have hfpY : FUNCT_1.apply f p ∈ Y := hYeq.symm ▸
    (FUNCT_1.def6 hf.1.1.2).mpr ⟨p, (hf.2.1 hTne).symm ▸ hX p hpX, hpX, rfl⟩
  show TARSKI.pair (FUNCT_1.apply f n) (FUNCT_1.apply f p) ∈ RELAT_1.converse (YELLOW_0.subrelstr T Y).InternalRel
  rw [RELAT_1.def7]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hmono p n (hX p hpX) (hX n hnX) hpn, ZFMISC_1.th87.mpr ⟨hfpY, hmY⟩⟩

/-- Mizar `WAYBEL21:31` — under the assumptions of `th30`, `Lim (Y opp+id) ⊆ Lim (f * (X opp+id))`. -/
theorem th31 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSt : ORDERS_2.isTransitive S.toRelStr) (hTt : ORDERS_2.isTransitive T.toRelStr)
    {X Y f : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hXfilt : WAYBEL_0.isFiltered S.toRelStr X)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hmono : ORDERS_3.isMonotone S.toRelStr T.toRelStr f)
    (hY : Y ⊆ T.carrier) (hYeq : Y = RELAT_1.image f X) :
    YELLOW_6.Lim (T := T.toTopStruct) (YELLOW_9.oppPlusId (R := T.toRelStr) hTne hY) ⊆
      YELLOW_6.Lim (T := T.toTopStruct)
        (WAYBEL_9.compNet hSne hTne hf (YELLOW_9.oppPlusId (R := S.toRelStr) hSne hX)) :=
  YELLOW_6.th32 hTne (th30 hSne hTne hSt hTt hX hXne hXfilt hf hmono hY hYeq)

/-- Mizar `WAYBEL21:32` — `Net-Str D` has mapping `id D`, carrier `D`, and is a full `SubRelStr` of `S`. -/
theorem th32 {S : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) :
    (WAYBEL17.NetStrSubset hDS).mapping = RELAT_1.id D ∧
    (WAYBEL17.NetStrSubset hDS).carrier = D ∧
    YELLOW_0.isSubRelStr S (WAYBEL17.NetStrSubset hDS).toRelStr ∧
    YELLOW_0.isFull S (WAYBEL17.NetStrSubset hDS).toRelStr :=
  ⟨rfl, rfl, ⟨hDS, fun _ hp => ((XBOOLE_0.def4 _ _ _).mp hp).1⟩, rfl⟩

/-- Mizar `WAYBEL21:33` — for monotone `f : S → T` between up-complete posets and
    non-empty directed `D ⊆ S`, `lim_inf (f * Net-Str D) = sup (f.:D)`. -/
theorem th33 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSr : ORDERS_2.isReflexive S) (hTP : ORDERS_2.isPoset T) (_hTup : WAYBEL_0.isUpComplete T)
    {D f : TarskiSet.{u}} (hDS : D ⊆ S.carrier) (_hDne : D ≠ (∅ : TarskiSet.{u}))
    (_hDdir : WAYBEL_0.isDirected S D)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hmono : ORDERS_3.isMonotone S T f) :
    WAYBEL11.limInf (R := T) (WAYBEL_9.compNet hSne hTne hf (WAYBEL17.NetStrSubset hDS)) =
      YELLOW_0.sup (RELAT_1.image f D) T := by
  let N := WAYBEL_9.compNet hSne hTne hf (WAYBEL17.NetStrSubset hDS)
  have hNapp : ∀ i, i ∈ D → FUNCT_1.apply N.mapping i = FUNCT_1.apply f i := by
    intro i hiD
    have hid : i ∈ RELAT_1.dom (WAYBEL17.NetStrSubset hDS).mapping :=
      ((WAYBEL17.NetStrSubset hDS).mapping_fn.2.1 hSne).symm ▸ hiD
    have hfd : FUNCT_1.apply (WAYBEL17.NetStrSubset hDS).mapping i ∈ RELAT_1.dom f := by
      show FUNCT_1.apply (RELAT_1.id D) i ∈ RELAT_1.dom f; rw [FUNCT_1.th18 hiD]; exact (hf.2.1 hTne).symm ▸ hDS i hiD
    have hcd : i ∈ RELAT_1.dom N.mapping :=
      (RELAT_1.dom_iff _ i).mpr ⟨_, (RELAT_1.def8 _ _ i _).mpr ⟨_, FUNCT_1.def2.1 hid, FUNCT_1.def2.1 hfd⟩⟩
    change FUNCT_1.apply (RELAT_1.comp (WAYBEL17.NetStrSubset hDS).mapping f) i = _
    rw [FUNCT_1.th12 (WAYBEL17.NetStrSubset hDS).mapping_fn.1.1.2 hf.1.1.2 hcd]; exact congrArg (FUNCT_1.apply f) (FUNCT_1.th18 hiD)
  have htail_inf : ∀ j, j ∈ D → YELLOW_0.inf (WAYBEL11.tailSet N j) T = FUNCT_1.apply f j := by
    intro j hjD
    have hfjT : FUNCT_1.apply f j ∈ T.carrier :=
      (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hDS j hjD)))).2
    have hjj : ORDERS_2.le N.toRelStr j j :=
      (WAYBEL17.NetStrSubset_le_iff hDS hjD hjD).mpr (hSr j (hDS j hjD))
    have hfj_mem : FUNCT_1.apply f j ∈ WAYBEL11.tailSet N j :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hfjT, j, hjD, hjj, hNapp j hjD⟩
    have hle : LATTICE3.isLEThan T (FUNCT_1.apply f j) (WAYBEL11.tailSet N j) := by
      intro y _ hy
      obtain ⟨i, hiD, hji, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hy).2
      rw [hNapp i hiD]
      exact hmono j i (hDS j hjD) (hDS i hiD) ((WAYBEL17.NetStrSubset_le_iff hDS hjD hiD).mp hji)
    have hgr : ∀ b, b ∈ T.carrier → LATTICE3.isLEThan T b (WAYBEL11.tailSet N j) →
        ORDERS_2.le T b (FUNCT_1.apply f j) := fun b hbT hbL => hbL _ hfjT hfj_mem
    have hex : YELLOW_0.exInfOf (WAYBEL11.tailSet N j) T :=
      ⟨_, hfjT, hle, hgr, fun c hc hcL hcg => hTP.2.2 _ _ hc hfjT (hgr c hc hcL) (hcg _ hfjT hle)⟩
    have hd := YELLOW_0.def10 hex
    exact hTP.2.2 _ _ hd.1 hfjT (hgr _ hd.1 hd.2.1) (hd.2.2.1 _ hfjT hle)
  have hTI : WAYBEL11.tailInfs N = RELAT_1.image f D := by
    apply TARSKI.th1; intro y
    unfold WAYBEL11.tailInfs; rw [AXIOMS.sep_iff, FUNCT_1.def6 hf.1.1.2]
    constructor
    · rintro ⟨_, j, hjD, rfl⟩
      exact ⟨j, (hf.2.1 hTne).symm ▸ hDS j hjD, hjD, htail_inf j hjD⟩
    · rintro ⟨j, _, hjD, rfl⟩
      have hfjT : FUNCT_1.apply f j ∈ T.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 ((hf.2.1 hTne).symm ▸ hDS j hjD)))).2
      exact ⟨hfjT, j, hjD, (htail_inf j hjD).symm⟩
  unfold WAYBEL11.limInf
  rw [hTI]

/-- Mizar `WAYBEL21:34` — in `Net-Str D`, `i ≤ j ↔ (Net-Str D).i ≤ (Net-Str D).j`. -/
theorem th34 {S : ORDERS_2.RelStr.{u}} {D i j : TarskiSet.{u}}
    (hDS : D ⊆ S.carrier) (hi : i ∈ D) (hj : j ∈ D) :
    ORDERS_2.le (WAYBEL17.NetStrSubset hDS).toRelStr i j ↔
      ORDERS_2.le S (FUNCT_1.apply (WAYBEL17.NetStrSubset hDS).mapping i)
        (FUNCT_1.apply (WAYBEL17.NetStrSubset hDS).mapping j) := by
  change ORDERS_2.le (WAYBEL17.NetStrSubset hDS).toRelStr i j ↔ ORDERS_2.le S (FUNCT_1.apply (RELAT_1.id D) i) (FUNCT_1.apply (RELAT_1.id D) j); rw [FUNCT_1.th18 hi, FUNCT_1.th18 hj]
  exact WAYBEL17.NetStrSubset_le_iff hDS hi hj

/-- Mizar `WAYBEL21:35` — for a Lawson complete `TopLattice T` and directed non-empty `D ⊆ T`,
    `sup D ∈ Lim (Net-Str D)`. -/
theorem th35 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : WAYBEL19.isLawson T)
    {D : TarskiSet.{u}} (hDT : D ⊆ T.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected T.toRelStr D) :
    YELLOW_0.sup D T.toRelStr ∈ YELLOW_6.Lim (T := T.toTopStruct) (WAYBEL17.NetStrSubset (S := T.toRelStr) hDT) := by
  have hK : CANTOR_1.isPrebasis T.toTopStruct (WAYBEL11.sigma T.toRelStr ∪ WAYBEL19.lowerSubbasis T.toRelStr) :=
    WAYBEL19.th30 hEx hTne hTtop hTlat hTc hLaw
  have hN : WAYBEL_0.isNet (WAYBEL17.NetStrSubset (S := T.toRelStr) hDT) := by
    refine ⟨WAYBEL17.NetStrSubset_transitive hTlat.2.2.2.1 hDT, ?_, hDne⟩
    intro a b ha hb _ _
    obtain ⟨c, _, hcD, hac, hbc⟩ := hDdir a b (hDT a ha) (hDT b hb) ha hb
    exact ⟨c, hcD, hcD, (WAYBEL17.NetStrSubset_le_iff hDT ha hcD).mpr hac,
      (WAYBEL17.NetStrSubset_le_iff hDT hb hcD).mpr hbc⟩
  have hsupT : YELLOW_0.sup D T.toRelStr ∈ T.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hTc hTlat.2.2.2.2 D).1).1
  refine WAYBEL19.th25 hTtop hK hN hsupT fun A hAT hsupA hAK => ?_
  have hAopen : PRE_TOPC.isOpen T.toTopStruct A := hK.2.1 A hAK
  have hApropS : WAYBEL11.hasPropertyS T.toRelStr A :=
    WAYBEL19.th36 hEx hTne hTtop hTlat hTc hLaw hAT hAopen
  obtain ⟨y, hyD, hyA⟩ := hApropS D hDT hDne hDdir hsupA
  refine ⟨y, hyD, fun j hjD hyj => ?_⟩
  change FUNCT_1.apply (RELAT_1.id D) j ∈ A
  rw [FUNCT_1.th18 (X := D) hjD]
  exact hyA j hjD ((WAYBEL17.NetStrSubset_le_iff hDT hyD hjD).mp hyj)

/-- Mizar `WAYBEL21:def 3` (`Embedding of M, N`) — a subnet embedding function `e : M → N`. -/
def isEmbedding {T : STRUCT_0.OneSorted.{u}} (M N : WAYBEL_0.NetStr T) (e : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf e M.carrier N.carrier ∧
  M.mapping = RELAT_1.comp e N.mapping ∧
  ∀ m, m ∈ N.carrier → ∃ n, n ∈ M.carrier ∧
    ∀ p, p ∈ M.carrier → ORDERS_2.le M.toRelStr n p → ORDERS_2.le N.toRelStr m (FUNCT_1.apply e p)

/-- Existence for `Def3`: if `M` is a subnet of `N`, there exists an `Embedding of M, N`. -/
theorem exists_Embedding {T : STRUCT_0.OneSorted.{u}} {M N : WAYBEL_0.NetStr T}
    (hsub : YELLOW_6.isSubnet M N) : ∃ e, isEmbedding M N e :=
  hsub.2.2

/-- Mizar `WAYBEL21:36` — for an embedding `e` of `M` in `N`, `M.i = N.(e.i)`. -/
theorem th36 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {M N : WAYBEL_0.NetStr T} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    {e i : TarskiSet.{u}} (he : isEmbedding M N e) (hi : i ∈ M.carrier) :
    FUNCT_1.apply M.mapping i = FUNCT_1.apply N.mapping (FUNCT_1.apply e i) := by
  have hid : i ∈ RELAT_1.dom e := (he.1.2.1 hNne).symm ▸ hi
  have hei : FUNCT_1.apply e i ∈ N.carrier := (ZFMISC_1.th87.mp (he.1.1.2 _ (FUNCT_1.def2.1 hid))).2
  have hNd : FUNCT_1.apply e i ∈ RELAT_1.dom N.mapping := (N.mapping_fn.2.1 hTne).symm ▸ hei
  have hcd : i ∈ RELAT_1.dom (RELAT_1.comp e N.mapping) :=
    (RELAT_1.dom_iff _ i).mpr ⟨_, (RELAT_1.def8 _ _ i _).mpr ⟨_, FUNCT_1.def2.1 hid, FUNCT_1.def2.1 hNd⟩⟩
  rw [he.2.1]
  exact FUNCT_1.th12 he.1.1.1.2 N.mapping_fn.1.1.2 hcd

/-- Mizar `WAYBEL21:37` — if `M` is a subnet of `N` in a complete lattice `T`,
    then `lim_inf N ≤ lim_inf M`. -/
theorem th37 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {N M : WAYBEL_0.NetStr T.toOneSorted} (hsub : YELLOW_6.isSubnet M N) :
    ORDERS_2.le T (WAYBEL11.limInf N) (WAYBEL11.limInf M) := by
  obtain ⟨e, he⟩ := exists_Embedding hsub
  have hexN := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailInfs N)).1
  have hexM := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailInfs M)).1
  apply (YELLOW_0.def9 hexN).2.2.1 _ (YELLOW_0.def9 hexM).1
  intro y _ hyN
  obtain ⟨m, hmN, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hyN).2
  obtain ⟨n, hnM, hn_spec⟩ := he.2.2 m hmN
  have hex_m := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailSet N m)).2
  have hex_n := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailSet M n)).2
  have hle_mn : ORDERS_2.le T (YELLOW_0.inf (WAYBEL11.tailSet N m) T)
      (YELLOW_0.inf (WAYBEL11.tailSet M n) T) := by
    apply (YELLOW_0.def10 hex_n).2.2.1 _ (YELLOW_0.def10 hex_m).1
    intro z hzT hzM
    obtain ⟨p, hpM, hnp, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzM).2
    have hmep := hn_spec p hpM hnp
    have hepN : FUNCT_1.apply e p ∈ N.carrier :=
      (ZFMISC_1.th87.mp (he.1.1.2 _ (FUNCT_1.def2.1 ((he.1.2.1 hsub.2.1.2.2).symm ▸ hpM)))).2
    rw [th36 hTne hsub.2.1.2.2 he hpM] at hzT ⊢
    exact (YELLOW_0.def10 hex_m).2.1 _ hzT
      ((AXIOMS.sep_iff _ _ _).mpr ⟨hzT, FUNCT_1.apply e p, hepN, hmep, rfl⟩)
  exact hTP.2.1 _ _ _ (YELLOW_0.def10 hex_m).1 (YELLOW_0.def10 hex_n).1 (YELLOW_0.def9 hexM).1
    hle_mn ((YELLOW_0.def9 hexM).2.1 _ (YELLOW_0.def10 hex_n).1
      ((AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 hex_n).1, n, hnM, rfl⟩))

/-- Mizar `WAYBEL21:38` — equality criterion for `lim_inf N = lim_inf M` of a subnet `M` of `N`. -/
theorem th38 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {N M : WAYBEL_0.NetStr T.toOneSorted} (hsub : YELLOW_6.isSubnet M N)
    {e : TarskiSet.{u}} (he : isEmbedding M N e)
    (hcrit : ∀ i j, i ∈ N.carrier → j ∈ M.carrier →
      ORDERS_2.le N.toRelStr (FUNCT_1.apply e j) i →
      ∃ j', j' ∈ M.carrier ∧ ORDERS_2.le M.toRelStr j j' ∧
        ORDERS_2.le T (FUNCT_1.apply M.mapping j') (FUNCT_1.apply N.mapping i)) :
    WAYBEL11.limInf N = WAYBEL11.limInf M := by
  have hexN := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailInfs N)).1
  have hexM := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailInfs M)).1
  apply hTP.2.2 _ _ (YELLOW_0.def9 hexN).1 (YELLOW_0.def9 hexM).1
    (th37 hTne hTP hTC hsub)
  apply (YELLOW_0.def9 hexM).2.2.1 _ (YELLOW_0.def9 hexN).1
  intro y _ hyM
  obtain ⟨j, hjM, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hyM).2
  have hejN : FUNCT_1.apply e j ∈ N.carrier :=
    (ZFMISC_1.th87.mp (he.1.1.2 _ (FUNCT_1.def2.1 ((he.1.2.1 hsub.2.1.2.2).symm ▸ hjM)))).2
  have hex_j := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailSet M j)).2
  have hex_ej := (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailSet N (FUNCT_1.apply e j))).2
  have hle : ORDERS_2.le T (YELLOW_0.inf (WAYBEL11.tailSet M j) T)
      (YELLOW_0.inf (WAYBEL11.tailSet N (FUNCT_1.apply e j)) T) := by
    apply (YELLOW_0.def10 hex_ej).2.2.1 _ (YELLOW_0.def10 hex_j).1
    intro z hzT hzN
    obtain ⟨i, hiN, heji, rfl⟩ := ((AXIOMS.sep_iff _ _ z).mp hzN).2
    obtain ⟨j', hj'M, hjj', hMj'Ni⟩ := hcrit i j hiN hjM heji
    have hMj'T : FUNCT_1.apply M.mapping j' ∈ T.carrier :=
      (ZFMISC_1.th87.mp (M.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((M.mapping_fn.2.1 hTne).symm ▸ hj'M)))).2
    exact hTP.2.1 _ _ _ (YELLOW_0.def10 hex_j).1 hMj'T hzT
      ((YELLOW_0.def10 hex_j).2.1 _ hMj'T ((AXIOMS.sep_iff _ _ _).mpr ⟨hMj'T, j', hj'M, hjj', rfl⟩))
      hMj'Ni
  exact hTP.2.1 _ _ _ (YELLOW_0.def10 hex_j).1 (YELLOW_0.def10 hex_ej).1 (YELLOW_0.def9 hexN).1
    hle ((YELLOW_0.def9 hexN).2.1 _ (YELLOW_0.def10 hex_ej).1
      ((AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 hex_ej).1, FUNCT_1.apply e j, hejN, rfl⟩))

/-- Mizar `WAYBEL21:39` — a cofinal full non-empty `SubNetStr M` of a net `N` is a subnet of `N`
    with embedding `incl(M, N) = id M.carrier`. -/
theorem th39 {T : ORDERS_2.RelStr.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N M : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : YELLOW_0.isSubRelStr N.toRelStr M.toRelStr)
    (hFull : YELLOW_0.isFull N.toRelStr M.toRelStr)
    (hMap : M.mapping = RELAT_1.restrict N.mapping M.carrier)
    (hcof : ∀ i, i ∈ N.carrier → ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ j ∈ M.carrier) :
    YELLOW_6.isSubnet M N ∧ isEmbedding M N (RELAT_1.id M.carrier) := by
  have hMnet : WAYBEL_0.isNet M := by
    refine ⟨fun a b c ha hb hc hab hbc =>
      YELLOW_0.th60 hFull (hN.1 a b c (hSub.1 a ha) (hSub.1 b hb) (hSub.1 c hc)
        (YELLOW_0.th59 hSub hab) (YELLOW_0.th59 hSub hbc)) ha hc,
      fun a b ha hb _ _ => by
        obtain ⟨k, hkN, _, hak, hbk⟩ := hN.2.1 a b (hSub.1 a ha) (hSub.1 b hb) (hSub.1 a ha) (hSub.1 b hb)
        obtain ⟨j, hjN, hkj, hjM⟩ := hcof k hkN
        exact ⟨j, hjM, hjM,
          YELLOW_0.th60 hFull (hN.1 a k j (hSub.1 a ha) hkN hjN hak hkj) ha hjM,
          YELLOW_0.th60 hFull (hN.1 b k j (hSub.1 b hb) hkN hjN hbk hkj) hb hjM⟩,
      hMne⟩
  have hid_fo : FUNCT_2.isFunctionOf (RELAT_1.id M.carrier) M.carrier N.carrier := by
    refine ⟨⟨FUNCT_1.id_isFunction M.carrier, fun p hp => ?_⟩,
      ⟨fun _ => (RELAT_1.th45 (X := M.carrier)).1, fun h => False.elim (hN.2.2 h)⟩⟩
    obtain ⟨a, b, rfl⟩ := (FUNCT_1.id_isFunction M.carrier).1 p hp
    have ⟨haM, hab⟩ := (RELAT_1.def10 M.carrier a b).mp hp
    exact ZFMISC_1.th87.mpr ⟨haM, hab ▸ hSub.1 a haM⟩
  have hcomp : M.mapping = RELAT_1.comp (RELAT_1.id M.carrier) N.mapping := by
    rw [hMap]
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation N.mapping M.carrier) p hp
      have ⟨haM, hab⟩ := (RELAT_1.def11 N.mapping M.carrier a b).mp hp
      exact (RELAT_1.def8 _ _ a b).mpr ⟨a, (RELAT_1.def10 M.carrier a a).mpr ⟨haM, rfl⟩, hab⟩
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
      obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
      have ⟨haM, hac⟩ := (RELAT_1.def10 M.carrier a c).mp h1
      subst hac
      exact (RELAT_1.def11 N.mapping M.carrier a b).mpr ⟨haM, h2⟩
  have hemb : isEmbedding M N (RELAT_1.id M.carrier) := by
    refine ⟨hid_fo, hcomp, fun m hmN => ?_⟩
    obtain ⟨n, hnN, hmn, hnM⟩ := hcof m hmN
    refine ⟨n, hnM, fun p hpM hnp => ?_⟩
    rw [FUNCT_1.th18 hpM]
    exact hN.1 m n p hmN hnN (hSub.1 p hpM) hmn (YELLOW_0.th59 hSub hnp)
  exact ⟨⟨hMnet, hN, RELAT_1.id M.carrier, hemb⟩, hemb⟩

/-- Mizar `WAYBEL21:40` — for any net `N` and `i ∈ N`, `N|i` is a subnet of `N`
    with embedding `id (N|i).carrier`. -/
theorem th40 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    YELLOW_6.isSubnet (WAYBEL_9.truncateNet N i) N ∧
    isEmbedding (WAYBEL_9.truncateNet N i) N (RELAT_1.id (WAYBEL_9.truncateNet N i).carrier) := by
  let C := AXIOMS.sep N.carrier (fun y => ORDERS_2.le N.toRelStr i y)
  have hCsub : C ⊆ N.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
  have hfull := YELLOW_0.th56 (L := N.toRelStr) hCsub
  have hcof : ∀ m, m ∈ N.carrier → ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr m j ∧ j ∈ C := by
    intro m hmN
    obtain ⟨j, hjN, _, hmj, hij⟩ := hN.2.1 m i hmN hi hmN hi
    exact ⟨j, hjN, hmj, (AXIOMS.sep_iff _ _ j).mpr ⟨hjN, hij⟩⟩
  have hCne : C ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j, _, _, hjC⟩ := hcof i hi
    intro he; rw [he] at hjC; exact not_mem_empty _ hjC
  exact th39 hTne hN hCne hfull.1 hfull.2 rfl hcof

/-- Mizar `WAYBEL21:41` — for any net `N` in a complete lattice `T` and `i ∈ N`,
    `lim_inf (N|i) = lim_inf N`. -/
theorem th41 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    WAYBEL11.limInf (WAYBEL_9.truncateNet N i) = WAYBEL11.limInf N := by
  have h40 := th40 hTne hN hi
  have hfull := YELLOW_0.th56 (L := N.toRelStr)
    (fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1 : (WAYBEL_9.truncateNet N i).carrier ⊆ N.carrier)
  refine (th38 hTne hTP hTC h40.1 h40.2 fun k j hkN hjM hjk => ?_).symm
  rw [FUNCT_1.th18 hjM] at hjk
  have hij : ORDERS_2.le N.toRelStr i j := ((AXIOMS.sep_iff _ _ j).mp hjM).2
  have hik : ORDERS_2.le N.toRelStr i k := hN.1 i j k hi (hfull.1.1 j hjM) hkN hij hjk
  have hkM : k ∈ (WAYBEL_9.truncateNet N i).carrier := (AXIOMS.sep_iff _ _ k).mpr ⟨hkN, hik⟩
  have hMk : FUNCT_1.apply (WAYBEL_9.truncateNet N i).mapping k = FUNCT_1.apply N.mapping k :=
    FUNCT_1.th47 N.mapping_fn.1.1.2 (((WAYBEL_9.truncateNet N i).mapping_fn.2.1 hTne).symm ▸ hkM)
  have hNkT : FUNCT_1.apply N.mapping k ∈ T.carrier :=
    (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hTne).symm ▸ hkN)))).2
  exact ⟨k, hkM, YELLOW_0.th60 hfull.2 hjk hjM hkM, hMk.symm ▸ hTP.1 _ hNkT⟩

/-- Mizar `WAYBEL21:42` — if `N is_eventually_in X`, there exists `i ∈ N` with
    `N.i ∈ X` and `rng (N|i).mapping ⊆ X`. -/
theorem th42 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {X : TarskiSet.{u}} (hev : WAYBEL_0.isEventuallyIn N X) :
    ∃ i, i ∈ N.carrier ∧ FUNCT_1.apply N.mapping i ∈ X ∧
      RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping ⊆ X := by
  obtain ⟨i0, hi0N, hi0X⟩ := hev
  obtain ⟨i, hiN, _, hi0i, _⟩ := hN.2.1 i0 i0 hi0N hi0N hi0N hi0N
  refine ⟨i, hiN, hi0X i hiN hi0i, fun y hy => ?_⟩
  obtain ⟨j, hjd, rfl⟩ := (FUNCT_1.def3 (WAYBEL_9.truncateNet N i).mapping_fn.1.1.2).mp hy
  have hjM : j ∈ (WAYBEL_9.truncateNet N i).carrier :=
    ((WAYBEL_9.truncateNet N i).mapping_fn.2.1 hTne) ▸ hjd
  have ⟨hjN, hij⟩ := (AXIOMS.sep_iff _ _ j).mp hjM
  have hMj : FUNCT_1.apply (WAYBEL_9.truncateNet N i).mapping j = FUNCT_1.apply N.mapping j :=
    FUNCT_1.th47 N.mapping_fn.1.1.2 hjd
  rw [hMj]
  exact hi0X j hjN (hN.1 i0 i j hi0N hiN hjN hi0i hij)

/-- Mizar `WAYBEL21:43` — for an eventually-filtered net `N` in `T`,
    `rng N.mapping` is a filtered non-empty subset of `T`. -/
theorem th43 {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hef : WAYBEL_0.isEventuallyFiltered N) :
    RELAT_1.rng N.mapping ⊆ T.carrier ∧
    RELAT_1.rng N.mapping ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isFiltered T (RELAT_1.rng N.mapping) := by
  have hsub : RELAT_1.rng N.mapping ⊆ T.carrier := FUNCT_2.functionOf_rng_sub N.mapping_fn
  have hne : RELAT_1.rng N.mapping ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨i, hi⟩ := XBOOLE_0.th7 hN.2.2
    have hm : FUNCT_1.apply N.mapping i ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨i, (N.mapping_fn.2.1 hTne).symm ▸ hi, rfl⟩
    intro he; rw [he] at hm; exact not_mem_empty _ hm
  have hfilt : WAYBEL_0.isFiltered T (RELAT_1.rng N.mapping) := by
    intro x y _ _ hx hy
    obtain ⟨i1, hi1d, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hx
    obtain ⟨i2, hi2d, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hy
    have hi1N : i1 ∈ N.carrier := (N.mapping_fn.2.1 hTne) ▸ hi1d
    have hi2N : i2 ∈ N.carrier := (N.mapping_fn.2.1 hTne) ▸ hi2d
    obtain ⟨j1, hj1N, hj1⟩ := hef i1 hi1N
    obtain ⟨j2, hj2N, hj2⟩ := hef i2 hi2N
    obtain ⟨k, hkN, _, h1k, h2k⟩ := hN.2.1 j1 j2 hj1N hj2N hj1N hj2N
    have hNk_rng : FUNCT_1.apply N.mapping k ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨k, (N.mapping_fn.2.1 hTne).symm ▸ hkN, rfl⟩
    obtain ⟨_, _, heq1, hle1⟩ := ((AXIOMS.sep_iff _ _ _).mp (hj1 k hkN h1k)).2
    obtain ⟨_, _, heq2, hle2⟩ := ((AXIOMS.sep_iff _ _ _).mp (hj2 k hkN h2k)).2
    exact ⟨FUNCT_1.apply N.mapping k, hsub _ hNk_rng, hNk_rng,
      by change ORDERS_2.le T (WAYBEL_0.netApply N k) (WAYBEL_0.netApply N i1); rw [heq1]; exact hle1,
      by change ORDERS_2.le T (WAYBEL_0.netApply N k) (WAYBEL_0.netApply N i2); rw [heq2]; exact hle2⟩
  exact ⟨hsub, hne, hfilt⟩

private theorem exists_Scott_TopAugmentation (R : ORDERS_2.RelStr.{u}) :
    ∃ S : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation R S ∧ PRE_TOPC.isTopSpace S.toTopStruct ∧ WAYBEL11.isScott S := by
  let tau := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun A => WAYBEL11.isInaccessible R A ∧ WAYBEL_0.isUpper R A)
  let S : WAYBEL_9.TopRelStr.{u} :=
    { carrier := R.carrier
      InternalRel := R.InternalRel
      internalRel_rel := R.internalRel_rel
      topology := tau
      topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1 }
  have hTop : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := R)
  have hSc : WAYBEL11.isScott S := fun A hA => by
    show A ∈ tau ↔ _
    rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 R.carrier A).mpr hA, h⟩⟩
  exact ⟨S, rfl, hTop, hSc⟩


private theorem relStr_carrier_eq {R1 R2 : ORDERS_2.RelStr.{u}} (h : R1 = R2) :
    R1.carrier = R2.carrier := by cases h; rfl

private theorem hasTarskiClass_of_subset {X Y : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass Y) (hXY : X ⊆ Y) :
    CLASSES1.hasTarskiClass X := by
  obtain ⟨B, hBY, hBt⟩ := hEx
  exact ⟨B, hBt.1 Y X hBY hXY, hBt⟩

private theorem netStrSubset_isNet {R : ORDERS_2.RelStr.{u}}
    (hRP : ORDERS_2.isPoset R) {D : TarskiSet.{u}} (hDS : D ⊆ R.carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected R D) :
    WAYBEL_0.isNet (WAYBEL17.NetStrSubset hDS) := by
  have hc := WAYBEL17.NetStrSubset_clusters hRP.1 hDS hDne hDdir
  exact ⟨WAYBEL17.NetStrSubset_transitive hRP.2.1 hDS, hc.2.1, hc.1⟩

private theorem oppPlusId_isNet {R : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hRt : ORDERS_2.isTransitive R)
    {F : TarskiSet.{u}} (hF : F ⊆ R.carrier) (hFne : F ≠ (∅ : TarskiSet.{u}))
    (hFfil : WAYBEL_0.isFiltered R F) :
    WAYBEL_0.isNet (YELLOW_9.oppPlusId (R := R) hRne hF) := by
  have hle : ∀ x y, x ∈ F → y ∈ F →
      (ORDERS_2.le (YELLOW_9.oppPlusId (R := R) hRne hF).toRelStr x y ↔ ORDERS_2.le R y x) := by
    intro x y hx hy
    change ORDERS_2.le (YELLOW_7.opp (YELLOW_0.subrelstr R F)) x y ↔ _
    rw [YELLOW_7.th1]
    exact ⟨fun h => YELLOW_0.th59 (YELLOW_0.th56 hF).1 h,
      fun h => YELLOW_0.th60 (YELLOW_0.th56 hF).2 h hy hx⟩
  refine ⟨?_, ?_, hFne⟩
  · intro x y z hx hy hz hxy hyz
    exact (hle x z hx hz).mpr (hRt z y x (hF z hz) (hF y hy) (hF x hx)
      ((hle y z hy hz).mp hyz) ((hle x y hx hy).mp hxy))
  · intro x y hx hy _ _
    obtain ⟨z, _, hzF, hzx, hzy⟩ := hFfil x y (hF x hx) (hF y hy) hx hy
    exact ⟨z, hzF, hzF, (hle x z hx hzF).mpr hzx, (hle y z hy hzF).mpr hzy⟩

private theorem id_isFunctionOf {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X Y := by
  refine ⟨⟨FUNCT_1.id_isFunction X, fun p hp => ?_⟩, fun _ => RELAT_1.th45.1, fun hY => ?_⟩
  · obtain ⟨x, y, rfl⟩ := RELAT_1.id_isRelation X p hp
    obtain ⟨hx, rfl⟩ := (RELAT_1.def10 X x y).mp hp
    exact ZFMISC_1.th87.mpr ⟨hx, hXY x hx⟩
  · apply TARSKI.th1; intro p; constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := RELAT_1.id_isRelation X p hp
      obtain ⟨hx, _⟩ := (RELAT_1.def10 X x y).mp hp
      exact False.elim (not_mem_empty x (hY ▸ hXY x hx))
    · intro hp; exact False.elim (not_mem_empty p hp)

private theorem completePoset_isUpComplete {R : ORDERS_2.RelStr.{u}}
    (hRP : ORDERS_2.isPoset R) (hRC : LATTICE3.isCompletePoset R) :
    WAYBEL_0.isUpComplete R := fun D _ _ _ => by
  have h := YELLOW_0.def9 (YELLOW_0.th17 hRC hRP.2.2 D).1
  exact ⟨YELLOW_0.sup D R, h.1, h.2.1, h.2.2.1⟩

private theorem completePoset_isUpperBounded {R : ORDERS_2.RelStr.{u}}
    (hRP : ORDERS_2.isPoset R) (hRC : LATTICE3.isCompletePoset R) :
    YELLOW_0.isUpperBounded R := by
  have h := YELLOW_0.def9 (YELLOW_0.th17 hRC hRP.2.2 R.carrier).1
  exact ⟨YELLOW_0.sup R.carrier R, h.1, h.2.1⟩

private theorem Intersect_sub_univ {X S : TarskiSet.{u}} (hS : S ⊆ ZFMISC_1.bool X) :
    SETFAM_1.Intersect X S ⊆ X := by
  by_cases h0 : S = (∅ : TarskiSet.{u})
  · rw [h0, SETFAM_1.def9_empty]
  · rw [SETFAM_1.def9 h0]
    intro z hz
    obtain ⟨A, hAS⟩ := XBOOLE_0.th7 h0
    exact (ZFMISC_1.def1 X A).mp (hS A hAS) z ((SETFAM_1.def1 h0).mp hz A hAS)

private theorem exists_lower_TopAugmentation (R : ORDERS_2.RelStr.{u}) :
    ∃ L : WAYBEL_9.TopRelStr.{u},
      YELLOW_9.isTopAugmentation R L ∧ PRE_TOPC.isTopSpace L.toTopStruct ∧ WAYBEL19.isLower L := by
  let K := WAYBEL19.lowerSubbasis R
  have hKsub : K ⊆ ZFMISC_1.bool R.carrier := WAYBEL19.lowerSubbasis_sub_bool R
  let F := CANTOR_1.FinMeetCl R.carrier K
  let tau := CANTOR_1.UniCl R.carrier F
  have htauFam : tau ⊆ ZFMISC_1.bool R.carrier := CANTOR_1.UniCl_isSubsetFamily R.carrier F
  have hFsub : F ⊆ ZFMISC_1.bool R.carrier := CANTOR_1.FinMeetCl_isSubsetFamily R.carrier K
  let L : WAYBEL_9.TopRelStr.{u} :=
    { carrier := R.carrier
      InternalRel := R.InternalRel
      internalRel_rel := R.internalRel_rel
      topology := tau
      topology_family := htauFam }
  have hcarMemF : R.carrier ∈ F := (AXIOMS.sep_iff _ _ _).mpr
    ⟨(ZFMISC_1.def1 _ _).mpr (fun _ hx => hx), ∅,
      fun _ h => False.elim (not_mem_empty _ h),
      fun _ h => False.elim (not_mem_empty _ h),
      FINSET_1.empty_isFinite, (SETFAM_1.def9_empty R.carrier).symm⟩
  have hcarMem : R.carrier ∈ tau := (AXIOMS.sep_iff _ _ _).mpr
    ⟨(ZFMISC_1.def1 _ _).mpr (fun _ hx => hx), TARSKI.singleton R.carrier,
      fun _ h => ((TARSKI.def1 _ _).mp h) ▸ hFsub _ hcarMemF,
      fun _ h => ((TARSKI.def1 _ _).mp h) ▸ hcarMemF,
      TARSKI.th1 fun z => by
        rw [TARSKI.def4]; constructor
        · intro hz; exact ⟨R.carrier, hz, (TARSKI.def1 _ _).mpr rfl⟩
        · rintro ⟨B, hzB, hB⟩; exact ((TARSKI.def1 _ _).mp hB) ▸ hzB⟩
  have hTop : PRE_TOPC.isTopSpace L.toTopStruct := by
    refine ⟨hcarMem, ?_, ?_⟩
    · intro A _ hAtau
      have hUsub : TARSKI.union A ⊆ R.carrier := fun z hz => by
        obtain ⟨B, hzB, hBA⟩ := (TARSKI.def4 A z).mp hz
        exact (ZFMISC_1.def1 _ _).mp (htauFam B (hAtau B hBA)) z hzB
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUsub, ?_⟩
      let G := AXIOMS.sep F (fun C => ∃ B, B ∈ A ∧ C ⊆ B)
      refine ⟨G, fun C hC => hFsub C ((AXIOMS.sep_iff _ _ _).mp hC).1,
        fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, TARSKI.th1 fun z => ?_⟩
      rw [TARSKI.def4, TARSKI.def4]; constructor
      · rintro ⟨B, hzB, hBA⟩
        obtain ⟨_, Y, _, hYF, hBeq⟩ := (AXIOMS.sep_iff _ _ _).mp (hAtau B hBA)
        obtain ⟨C, hzC, hCY⟩ := (TARSKI.def4 Y z).mp (hBeq ▸ hzB)
        refine ⟨C, hzC, (AXIOMS.sep_iff _ _ _).mpr ⟨hYF C hCY, B, hBA, fun w hw => ?_⟩⟩
        rw [hBeq]; exact (TARSKI.def4 Y w).mpr ⟨C, hw, hCY⟩
      · rintro ⟨C, hzC, hCG⟩
        obtain ⟨_, B, hBA, hCB⟩ := (AXIOMS.sep_iff _ _ _).mp hCG
        exact ⟨B, hCB z hzC, hBA⟩
    · intro P Q _ _ hPtau hQtau
      have hPQsub : P ∩ Q ⊆ R.carrier := fun z hz =>
        (ZFMISC_1.def1 _ _).mp (htauFam P hPtau) z ((XBOOLE_0.def4 _ _ z).mp hz).1
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hPQsub, ?_⟩
      obtain ⟨_, Y1, _, hY1F, hPeq⟩ := (AXIOMS.sep_iff _ _ _).mp hPtau
      obtain ⟨_, Y2, _, hY2F, hQeq⟩ := (AXIOMS.sep_iff _ _ _).mp hQtau
      let G := AXIOMS.sep F (fun C => C ⊆ P ∩ Q)
      refine ⟨G, fun C hC => hFsub C ((AXIOMS.sep_iff _ _ _).mp hC).1,
        fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, TARSKI.th1 fun z => ?_⟩
      rw [XBOOLE_0.def4, TARSKI.def4]; constructor
      · rintro ⟨hzP, hzQ⟩
        obtain ⟨C1, hzC1, hC1⟩ := (TARSKI.def4 Y1 z).mp (hPeq ▸ hzP)
        obtain ⟨C2, hzC2, hC2⟩ := (TARSKI.def4 Y2 z).mp (hQeq ▸ hzQ)
        obtain ⟨_, S1, hS1b, hS1K, hS1fin, hC1eq⟩ := (AXIOMS.sep_iff _ _ _).mp (hY1F C1 hC1)
        obtain ⟨_, S2, hS2b, hS2K, hS2fin, hC2eq⟩ := (AXIOMS.sep_iff _ _ _).mp (hY2F C2 hC2)
        have hS12b : S1 ∪ S2 ⊆ ZFMISC_1.bool R.carrier :=
          fun U hU => ((XBOOLE_0.def3 _ _ U).mp hU).elim (hS1b U) (hS2b U)
        have hC12F : C1 ∩ C2 ∈ F := by
          refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun w hw =>
            (ZFMISC_1.def1 _ _).mp (hFsub C1 (hY1F C1 hC1)) w ((XBOOLE_0.def4 _ _ w).mp hw).1),
            S1 ∪ S2, hS12b,
            fun U hU => ((XBOOLE_0.def3 _ _ U).mp hU).elim (hS1K U) (hS2K U),
            FINSET_1.union_isFinite hS1fin hS2fin, TARSKI.th1 fun w => ?_⟩
          rw [XBOOLE_0.def4, hC1eq, hC2eq]
          constructor
          · rintro ⟨hw1, hw2⟩
            have hwR : w ∈ R.carrier := Intersect_sub_univ hS1b w hw1
            refine (SETFAM_1.th43 hS12b hwR).mpr fun U hU => ?_
            rcases (XBOOLE_0.def3 _ _ U).mp hU with hU1 | hU2
            · exact (SETFAM_1.th43 hS1b hwR).mp hw1 U hU1
            · exact (SETFAM_1.th43 hS2b hwR).mp hw2 U hU2
          · intro hw12
            have hwR : w ∈ R.carrier := Intersect_sub_univ hS12b w hw12
            have hall := (SETFAM_1.th43 hS12b hwR).mp hw12
            exact ⟨(SETFAM_1.th43 hS1b hwR).mpr fun U hU => hall U ((XBOOLE_0.def3 _ _ U).mpr (Or.inl hU)),
                   (SETFAM_1.th43 hS2b hwR).mpr fun U hU => hall U ((XBOOLE_0.def3 _ _ U).mpr (Or.inr hU))⟩
        refine ⟨C1 ∩ C2, (XBOOLE_0.def4 _ _ z).mpr ⟨hzC1, hzC2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hC12F, fun w hw => (XBOOLE_0.def4 _ _ w).mpr
            ⟨hPeq.symm ▸ (TARSKI.def4 Y1 w).mpr ⟨C1, ((XBOOLE_0.def4 _ _ w).mp hw).1, hC1⟩,
             hQeq.symm ▸ (TARSKI.def4 Y2 w).mpr ⟨C2, ((XBOOLE_0.def4 _ _ w).mp hw).2, hC2⟩⟩⟩⟩
      · rintro ⟨C, hzC, hCG⟩
        exact (XBOOLE_0.def4 _ _ z).mp (((AXIOMS.sep_iff _ _ _).mp hCG).2 z hzC)
  have hlo : WAYBEL19.isLower L := by
    refine ⟨hKsub, ?_, ?_⟩
    · intro U hU
      have hsng_b : TARSKI.singleton U ⊆ ZFMISC_1.bool R.carrier :=
        fun W hW => ((TARSKI.def1 _ _).mp hW) ▸ hKsub U hU
      have hUF : U ∈ F := (AXIOMS.sep_iff _ _ _).mpr ⟨hKsub U hU, TARSKI.singleton U,
        hsng_b, fun W hW => ((TARSKI.def1 _ _).mp hW) ▸ hU,
        FINSET_1.singleton_isFinite U, TARSKI.th1 fun z => by
          constructor
          · intro hz
            have hzR : z ∈ R.carrier := (ZFMISC_1.def1 _ _).mp (hKsub U hU) z hz
            exact (SETFAM_1.th43 hsng_b hzR).mpr fun W hW => ((TARSKI.def1 _ _).mp hW) ▸ hz
          · intro hz
            have hzR : z ∈ R.carrier := Intersect_sub_univ hsng_b z hz
            exact (SETFAM_1.th43 hsng_b hzR).mp hz U ((TARSKI.def1 _ _).mpr rfl)⟩
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hKsub U hU, TARSKI.singleton U,
        hsng_b, fun V hV => ((TARSKI.def1 _ _).mp hV) ▸ hUF,
        TARSKI.th1 fun z => by
          rw [TARSKI.def4]; constructor
          · intro hz; exact ⟨U, hz, (TARSKI.def1 _ _).mpr rfl⟩
          · rintro ⟨V, hzV, hV⟩; exact ((TARSKI.def1 _ _).mp hV) ▸ hzV⟩
    · refine ⟨F, ⟨hFsub, ?_, fun _ h => h⟩, fun _ h => h⟩
      intro U hU
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hFsub U hU, TARSKI.singleton U,
        fun V hV => ((TARSKI.def1 _ _).mp hV) ▸ hFsub U hU,
        fun V hV => ((TARSKI.def1 _ _).mp hV) ▸ hU,
        TARSKI.th1 fun z => by
          rw [TARSKI.def4]; constructor
          · intro hz; exact ⟨U, hz, (TARSKI.def1 _ _).mpr rfl⟩
          · rintro ⟨V, hzV, hV⟩; exact ((TARSKI.def1 _ _).mp hV) ▸ hzV⟩
  exact ⟨L, rfl, hTop, hlo⟩

/-- Mizar `WAYBEL21:44` (Lemma 1.7, WAYBEL19:44 revised) — for an eventually-filtered net `N`
    in a Lawson complete `TopLattice T`, `Lim N = {inf (rng N.mapping)}`. -/
theorem th44 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : WAYBEL19.isLawson T)
    {N : WAYBEL_0.NetStr T.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hef : WAYBEL_0.isEventuallyFiltered (L := T.toRelStr) N) :
    YELLOW_6.Lim (T := T.toTopStruct) N =
      TARSKI.singleton (YELLOW_0.inf (RELAT_1.rng N.mapping) T.toRelStr) := by
  let F := RELAT_1.rng N.mapping
  have ⟨hFsub, _, _⟩ := th43 hTne hN hef
  have hexF := (YELLOW_0.th17 hTc hTlat.2.2.2.2 F).2
  have hinfF_T : YELLOW_0.inf F T.toRelStr ∈ T.carrier := (YELLOW_0.def10 hexF).1
  have hTne' : ¬ STRUCT_0.isEmpty T.toRelStr.toOneSorted := hTne
  apply TARSKI.th1; intro p
  rw [TARSKI.def1]
  constructor
  · intro hpLim
    have hpT : p ∈ T.carrier := (YELLOW_6.def15.mp hpLim).1
    have hp_le : ORDERS_2.le T.toRelStr p (YELLOW_0.inf F T.toRelStr) := by
      apply (YELLOW_0.def10 hexF).2.2.1 p hpT
      intro u huT huF
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp huF
      have hiN : i ∈ N.carrier := (N.mapping_fn.2.1 hTne) ▸ hid
      obtain ⟨ii, hiiN, hii_le⟩ := (WAYBEL_0.sch_HoldsEventually hTne' N _).mp (hef i hiN)
      have hcl_dn : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply N.mapping i)) :=
        (WAYBEL19.th38 hEx hTne hTtop hTlat hTc hLaw huT).2.1
      have hCl_eq : PRE_TOPC.Cl T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply N.mapping i)) =
          WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply N.mapping i) :=
        (PRE_TOPC.th22 (fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1)).1 hcl_dn
      have hev : WAYBEL_0.isEventuallyIn N (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply N.mapping i)) := by
        refine ⟨ii, hiiN, fun j hjN hiij => ?_⟩
        have hNjT : FUNCT_1.apply N.mapping j ∈ T.carrier :=
          (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hTne).symm ▸ hjN)))).2
        exact (WAYBEL_0.th17 huT hNjT).mpr (hii_le j hjN hiij)
      have hp_dn : p ∈ WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply N.mapping i) :=
        hCl_eq ▸ WAYBEL19.th26 hTtop hN hev p hpLim
      exact (WAYBEL_0.th17 huT hpT).mp hp_dn
    have hinf_le : ORDERS_2.le T.toRelStr (YELLOW_0.inf F T.toRelStr) p := by
      have hF_up : F ⊆ WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr) := fun u huF =>
        (WAYBEL_0.th18 hinfF_T (hFsub u huF)).mpr ((YELLOW_0.def10 hexF).2.1 u (hFsub u huF) huF)
      have hcl_up : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr)) :=
        (WAYBEL19.th38 hEx hTne hTtop hTlat hTc hLaw hinfF_T).1
      have hCl_up : PRE_TOPC.Cl T.toTopStruct (WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr)) =
          WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr) :=
        (PRE_TOPC.th22 (fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1)).1 hcl_up
      have hp_clF : p ∈ PRE_TOPC.Cl T.toTopStruct F := WAYBEL_9.th24 hTtop hTne hN hpLim
      have hp_up : p ∈ WAYBEL_0.uparrowPt T.toRelStr (YELLOW_0.inf F T.toRelStr) :=
        hCl_up ▸ PRE_TOPC.th19 hF_up p hp_clF
      exact (WAYBEL_0.th18 hinfF_T hpT).mp hp_up
    exact hTlat.2.2.2.2 p _ hpT hinfF_T hp_le hinf_le
  · rintro rfl
    have hK : CANTOR_1.isPrebasis T.toTopStruct (WAYBEL11.sigma T.toRelStr ∪ WAYBEL19.lowerSubbasis T.toRelStr) :=
      WAYBEL19.th30 hEx hTne hTtop hTlat hTc hLaw
    refine WAYBEL19.th25 hTtop hK hN hinfF_T fun A hAT hinfA hAK => ?_
    rcases (XBOOLE_0.def3 _ _ A).mp hAK with hAsig | hAlow
    · have hAup : WAYBEL_0.isUpper T.toRelStr A := by
        obtain ⟨S, hSaug, _, hSsc⟩ := exists_Scott_TopAugmentation T.toRelStr
        have hScar : S.carrier = T.carrier := relStr_carrier_eq hSaug
        have hSeq : S.topology = WAYBEL11.sigma T.toRelStr :=
          YELLOW_9.th51 hEx hTne hTlat.2.2 hTc hSaug hSsc
        have hAopS : PRE_TOPC.isOpen S.toTopStruct A := by
          change A ∈ S.topology; rw [hSeq]; exact hAsig
        have hAupS : WAYBEL_0.isUpper S.toRelStr A :=
          ((WAYBEL11.th15 hSsc (hScar.symm ▸ hAT)).mp hAopS).1
        exact hSaug ▸ hAupS
      obtain ⟨i, hiN⟩ := XBOOLE_0.th7 hN.2.2
      refine ⟨i, hiN, fun j hjN _ => ?_⟩
      have hNjF : FUNCT_1.apply N.mapping j ∈ F :=
        (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, (N.mapping_fn.2.1 hTne).symm ▸ hjN, rfl⟩
      exact hAup _ _ hinfF_T (hFsub _ hNjF) hinfA ((YELLOW_0.def10 hexF).2.1 _ (hFsub _ hNjF) hNjF)
    · obtain ⟨x, hxT, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hAlow).2
      have hnotle : ¬ ORDERS_2.le T.toRelStr x (YELLOW_0.inf F T.toRelStr) := fun hle =>
        ((XBOOLE_0.def5 _ _ _).mp hinfA).2 ((WAYBEL_0.th18 hxT hinfF_T).mpr hle)
      have hex_y : ∃ y, y ∈ F ∧ ¬ ORDERS_2.le T.toRelStr x y := by
        apply Classical.byContradiction; intro hall
        apply hnotle
        apply (YELLOW_0.def10 hexF).2.2.1 x hxT
        intro y _ hyF
        exact Classical.byContradiction fun hn => hall ⟨y, hyF, hn⟩
      obtain ⟨y, hyF, hnotxy⟩ := hex_y
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hyF
      have hiN : i ∈ N.carrier := (N.mapping_fn.2.1 hTne) ▸ hid
      obtain ⟨ii, hiiN, hii_le⟩ := (WAYBEL_0.sch_HoldsEventually hTne' N _).mp (hef i hiN)
      refine ⟨ii, hiiN, fun j hjN hiij => ?_⟩
      have hNjT : FUNCT_1.apply N.mapping j ∈ T.carrier :=
        (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ (FUNCT_1.def2.1 ((N.mapping_fn.2.1 hTne).symm ▸ hjN)))).2
      refine (XBOOLE_0.def5 _ _ _).mpr ⟨hNjT, fun hup => hnotxy ?_⟩
      exact hTlat.2.2.2.1 x _ _ hxT hNjT (hFsub _ hyF)
        ((WAYBEL_0.th18 hxT hNjT).mp hup) (hii_le j hjN hiij)

private theorem scott_cont_iff_dsp {S T Ss Ts : WAYBEL_9.TopRelStr.{u}}
    (hSsaug : YELLOW_9.isTopAugmentation S.toRelStr Ss)
    (hTsaug : YELLOW_9.isTopAugmentation T.toRelStr Ts)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSssc : WAYBEL11.isScott Ss) (hTssc : WAYBEL11.isScott Ts)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous Ss.toTopStruct Ts.toTopStruct f ↔
      WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f := by
  have hSscar : Ss.carrier = S.carrier := relStr_carrier_eq hSsaug
  have hTscar : Ts.carrier = T.carrier := relStr_carrier_eq hTsaug
  have hSlatS : WAYBEL_0.isLATTICE Ss.toRelStr := hSsaug.symm ▸ hSlat
  have hTlatT : WAYBEL_0.isLATTICE Ts.toRelStr := hTsaug.symm ▸ hTlat
  have hScS : LATTICE3.isCompletePoset Ss.toRelStr := hSsaug.symm ▸ hSc
  have hTcT : LATTICE3.isCompletePoset Ts.toRelStr := hTsaug.symm ▸ hTc
  have h := WAYBEL17.th22 (hSscar.symm ▸ hSne) (hTscar.symm ▸ hTne)
    hSlatS.2.2 hScS hSlatS.1 (completePoset_isUpComplete hSlatS.2.2 hScS) hSssc
    hTlatT.2.2 hTcT hTlatT.1 (completePoset_isUpComplete hTlatT.2.2 hTcT) hTssc
    (hSscar.symm ▸ hTscar.symm ▸ hf)
  rw [hSsaug, hTsaug] at h
  exact h

private theorem compNet_oppPlusId_rng {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f F : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hFS : F ⊆ S.carrier) :
    RELAT_1.rng (WAYBEL_9.compNet (S := S.toOneSorted) (T := T.toOneSorted) hSne hTne hf
      (YELLOW_9.oppPlusId (R := S) hSne hFS)).mapping = RELAT_1.image f F := by
  let N := YELLOW_9.oppPlusId (R := S) hSne hFS
  apply TARSKI.th1; intro z
  rw [RELAT_1.rng_iff, FUNCT_1.def6 hf.1.1.2]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hxu, huz⟩ := (RELAT_1.def8 _ _ _ _).mp hx
    have hdom_eq : RELAT_1.dom N.mapping = F := (N.mapping_fn.2.1 hSne).trans (YELLOW_9.th7 hSne hFS).1
    have hxF : x ∈ F := hdom_eq ▸ (RELAT_1.dom_iff _ _).mpr ⟨u, hxu⟩
    have hux : u = x := by
      have := (FUNCT_1.th1 N.mapping_fn.1.1.2).mp hxu
      rw [this.2]
      exact (YELLOW_9.th7 hSne hFS).2 x hxF
    rw [hux] at huz
    exact ⟨x, (hf.2.1 hTne).symm ▸ hFS x hxF, hxF, ((FUNCT_1.th1 hf.1.1.2).mp huz).2⟩
  · rintro ⟨x, hxdom, hxF, rfl⟩
    have hxdomN : x ∈ RELAT_1.dom N.mapping := ((N.mapping_fn.2.1 hSne).trans (YELLOW_9.th7 hSne hFS).1).symm ▸ hxF
    have hxx : TARSKI.pair x x ∈ N.mapping := by
      have h := FUNCT_1.def2.1 hxdomN
      rwa [(YELLOW_9.th7 hSne hFS).2 x hxF] at h
    exact ⟨x, (RELAT_1.def8 _ _ _ _).mpr ⟨x, hxx, FUNCT_1.def2.1 hxdom⟩⟩

private theorem lawson_cont_filtered_inf {S T : WAYBEL_9.TopRelStr.{u}}
    (hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hExT : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSlaw : WAYBEL19.isLawson S) (hTlaw : WAYBEL19.isLawson T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmono : ORDERS_3.isMonotone S.toRelStr T.toRelStr f)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f)
    {F : TarskiSet.{u}} (hFS : F ⊆ S.carrier) (hFne : F ≠ (∅ : TarskiSet.{u}))
    (hFfil : WAYBEL_0.isFiltered S.toRelStr F) :
    WAYBEL_0.preservesInfOf S.toRelStr T.toRelStr f F := by
  intro _
  constructor
  · exact (YELLOW_0.th17 hTc hTlat.2.2.2.2 (RELAT_1.image f F)).2
  let N := YELLOW_9.oppPlusId (R := S.toRelStr) hSne hFS
  have hLimF : YELLOW_6.Lim (T := S.toTopStruct) N =
      TARSKI.singleton (YELLOW_0.inf F S.toRelStr) :=
    WAYBEL19.th43 (T := S) hExS hSne hStop hSlat hSc hSlaw hFS hFne hFfil
  have hNnet : WAYBEL_0.isNet N := oppPlusId_isNet (R := S.toRelStr) hSne hSlat.2.2.2.1 hFS hFne hFfil
  have hsub := th24 (S := S.toTopStruct) (T := T.toTopStruct) (N := N) hSne hTne hStop hTtop hf hcont
  rw [hLimF] at hsub
  have hinfS : YELLOW_0.inf F S.toRelStr ∈ S.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th17 hSc hSlat.2.2.2.2 F).2).1
  let M : WAYBEL_0.NetStr T.toRelStr.toOneSorted := WAYBEL_9.compNet (S := S.toRelStr.toOneSorted) (T := T.toRelStr.toOneSorted) hSne hTne hf N
  have hf_inf_mem : FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr) ∈
      YELLOW_6.Lim (T := T.toTopStruct) M :=
    hsub (FUNCT_1.apply f (YELLOW_0.inf F S.toRelStr))
      ((FUNCT_1.def6 hf.1.1.2).mpr ⟨YELLOW_0.inf F S.toRelStr,
        (hf.2.1 hTne).symm ▸ hinfS, (TARSKI.def1 _ _).mpr rfl, rfl⟩)
  have hN_anti : WAYBEL_0.isAntitoneNet (L := S.toRelStr) N :=
    reg_oppPlusId_antitone (T := S.toRelStr) hSne hFS
  have hfN_anti : WAYBEL_0.isAntitoneNet (L := T.toRelStr) M :=
    reg_compNet_antitone (S := S.toRelStr) (T := T.toRelStr) hSne hTne hf hmono hN_anti
  have hTne' : ¬ STRUCT_0.isEmpty T.toRelStr.toOneSorted := hTne
  have hfN_ef : WAYBEL_0.isEventuallyFiltered (L := T.toRelStr) M := by
    intro i hi
    exact (WAYBEL_0.sch_HoldsEventually (L := T.toRelStr) hTne' M _).mpr ⟨i, hi, fun j hj hij => hfN_anti i j hi hj hij⟩
  have hMnet : WAYBEL_0.isNet M := hNnet
  have hLimComp := th44 (T := T) hExT hTne hTtop hTlat hTc hTlaw (N := M) hMnet hfN_ef
  have hrngEq : RELAT_1.rng M.mapping = RELAT_1.image f F :=
    compNet_oppPlusId_rng (S := S.toRelStr) (T := T.toRelStr) hSne hTne hf hFS
  rw [hLimComp, hrngEq] at hf_inf_mem
  exact ((TARSKI.def1 _ _).mp hf_inf_mem).symm

private theorem lawson_cont_implies_scott_cont {S T Ss Ts : WAYBEL_9.TopRelStr.{u}}
    (hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hExT : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSlaw : WAYBEL19.isLawson S) (hTlaw : WAYBEL19.isLawson T)
    (hSsaug : YELLOW_9.isTopAugmentation S.toRelStr Ss) (hSssc : WAYBEL11.isScott Ss)
    (hTsaug : YELLOW_9.isTopAugmentation T.toRelStr Ts) (hTssc : WAYBEL11.isScott Ts)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmono : ORDERS_3.isMonotone S.toRelStr T.toRelStr f)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f) :
    PRE_TOPC.isContinuous Ss.toTopStruct Ts.toTopStruct f := by
  have hSscar : Ss.carrier = S.carrier := relStr_carrier_eq hSsaug
  have hTscar : Ts.carrier = T.carrier := relStr_carrier_eq hTsaug
  have hf_SsTs : FUNCT_2.isFunctionOf f Ss.carrier Ts.carrier := by rw [hSscar, hTscar]; exact hf
  have hTsne : Ts.carrier ≠ (∅ : TarskiSet.{u}) := by rw [hTscar]; exact hTne
  have hSsne : Ss.carrier ≠ (∅ : TarskiSet.{u}) := by rw [hSscar]; exact hSne
  have hExSs : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf Ss.carrier) := by rw [hSscar]; exact hExS
  have hExTs : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf Ts.carrier) := by rw [hTscar]; exact hExT
  have hSlatSs : WAYBEL_0.isLATTICE Ss.toRelStr := by rw [hSsaug]; exact hSlat
  have hTlatTs : WAYBEL_0.isLATTICE Ts.toRelStr := by rw [hTsaug]; exact hTlat
  have hScSs : LATTICE3.isCompletePoset Ss.toRelStr := by rw [hSsaug]; exact hSc
  have hTcTs : LATTICE3.isCompletePoset Ts.toRelStr := by rw [hTsaug]; exact hTc
  refine (TOPS_2.th43 (X := Ss.toTopStruct) (Y := Ts.toTopStruct) hf_SsTs (fun h => False.elim (hTsne h))).mpr ?_
  intro P hPTs hPop
  have hPT : P ⊆ T.carrier := by rw [← hTscar]; exact hPTs
  have hPopT : PRE_TOPC.isOpen T.toTopStruct P :=
    WAYBEL19.th37 hExTs hTsne hTlatTs hTcTs hTssc hTtop hTsaug.symm hTlaw hPop
  have hinv_opT : PRE_TOPC.isOpen S.toTopStruct (RELAT_1.invimage f P) :=
    (TOPS_2.th43 (X := S.toTopStruct) (Y := T.toTopStruct) hf (fun h => False.elim (hTne h))).mp hcont P hPT hPopT
  have hPupTs : WAYBEL_0.isUpper Ts.toRelStr P := ((WAYBEL11.th15 hTssc hPTs).mp hPop).1
  have hPupT : WAYBEL_0.isUpper T.toRelStr P := by rw [← hTsaug]; exact hPupTs
  have hinv_upS : WAYBEL_0.isUpper S.toRelStr (RELAT_1.invimage f P) := by
    intro x y hx hy hxinv hxy
    have hfxP : FUNCT_1.apply f x ∈ P := ((FUNCT_1.def7 hf.1.1.2).mp hxinv).2
    have hfxy : ORDERS_2.le T.toRelStr (FUNCT_1.apply f x) (FUNCT_1.apply f y) := hmono x y hx hy hxy
    have hfyP : FUNCT_1.apply f y ∈ P := hPupT _ _ (FUNCT_2.th5 hf hTne hx) (FUNCT_2.th5 hf hTne hy) hfxP hfxy
    exact (FUNCT_1.def7 hf.1.1.2).mpr ⟨(hf.2.1 hTne).symm ▸ hy, hfyP⟩
  have hinvS : RELAT_1.invimage f P ⊆ S.carrier := fun z hz =>
    (hf.2.1 hTne) ▸ ((FUNCT_1.def7 hf.1.1.2).mp hz).1
  exact WAYBEL19.th41 hExSs hSsne hSlatSs hScSs hSssc hStop hSsaug.symm hSlaw hinvS hinv_upS hinv_opT

/-- Mizar `WAYBEL21:45` (1.8. THEOREM, (1) <=> (2), generalized, p. 145) — for Lawson complete
`TopLattice`s `S, T` and a meet-preserving function `f : S → T`, `f` is continuous iff `f` is
directed-sups-preserving and preserves the inf of every non-empty subset `X ⊆ S`. -/
theorem th45 {S T : WAYBEL_9.TopRelStr.{u}}
    (hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hExT : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSlaw : WAYBEL19.isLawson S) (hTlaw : WAYBEL19.isLawson T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f ∧
        ∀ X, X ⊆ S.carrier → X ≠ (∅ : TarskiSet.{u}) →
          WAYBEL_0.preservesInfOf S.toRelStr T.toRelStr f X := by
  obtain ⟨Ss, hSsaug, _, hSssc⟩ := exists_Scott_TopAugmentation S.toRelStr
  obtain ⟨Ts, hTsaug, _, hTssc⟩ := exists_Scott_TopAugmentation T.toRelStr
  obtain ⟨Sl, hSlaug, hSltop, hSllo⟩ := exists_lower_TopAugmentation S.toRelStr
  obtain ⟨Tl, hTlaug, hTltop, hTllo⟩ := exists_lower_TopAugmentation T.toRelStr
  have hSscar : Ss.carrier = S.carrier := relStr_carrier_eq hSsaug
  have hTscar : Ts.carrier = T.carrier := relStr_carrier_eq hTsaug
  have hSlcar : Sl.carrier = S.carrier := relStr_carrier_eq hSlaug
  have hTlcar : Tl.carrier = T.carrier := relStr_carrier_eq hTlaug
  have hRefS : YELLOW_9.isRefinement Ss.toTopStruct Sl.toTopStruct S.toTopStruct :=
    (WAYBEL19.th29 (R := S.toRelStr) (LL := Sl) (S := Ss) (T := S) hExS hSne hSlat hSc hSltop hSlaug hSllo hSsaug hSssc hStop rfl).mp hSlaw
  have hRefT : YELLOW_9.isRefinement Ts.toTopStruct Tl.toTopStruct T.toTopStruct :=
    (WAYBEL19.th29 (R := T.toRelStr) (LL := Tl) (S := Ts) (T := T) hExT hTne hTlat hTc hTltop hTlaug hTllo hTsaug hTssc hTtop rfl).mp hTlaw
  have hSscont_iff := scott_cont_iff_dsp hSsaug hTsaug hSne hTne hSlat hTlat hSc hTc hSssc hTssc hf
  have hmono : ORDERS_3.isMonotone S.toRelStr T.toRelStr f :=
    reg_meetPreserving_monotone hSne hTne ⟨hSlat.1, hSlat.2.2⟩ ⟨hTlat.1, hTlat.2.2⟩ hf hmp
  constructor
  · intro hcont
    have hSs_cont := lawson_cont_implies_scott_cont hExS hExT hSne hTne hStop hTtop hSlat hTlat
      hSc hTc hSlaw hTlaw hSsaug hSssc hTsaug hTssc hf hmono hcont
    constructor
    · exact hSscont_iff.mp hSs_cont
    · intro X hXS hXne
      exact th4 hSne hTne ⟨hSlat.1, hSlat.2.2⟩ ⟨hTlat.1, hTlat.2.2⟩ hf hmp
        (fun F hFS hFne hFfil => lawson_cont_filtered_inf hExS hExT hSne hTne hStop hTtop hSlat hTlat hSc hTc hSlaw hTlaw hf hmono hcont hFS hFne hFfil)
        hXS hXne
  · rintro ⟨hdsp, hpres⟩
    have hf_SsTs : FUNCT_2.isFunctionOf f Ss.carrier Ts.carrier := by rw [hSscar, hTscar]; exact hf
    have hf_SlTl : FUNCT_2.isFunctionOf f Sl.carrier Tl.carrier := by rw [hSlcar, hTlcar]; exact hf
    have hTsne : Ts.carrier ≠ (∅ : TarskiSet.{u}) := by rw [hTscar]; exact hTne
    have hTlne : Tl.carrier ≠ (∅ : TarskiSet.{u}) := by rw [hTlcar]; exact hTne
    have hSlne : Sl.carrier ≠ (∅ : TarskiSet.{u}) := by rw [hSlcar]; exact hSne
    have hSlatSl : WAYBEL_0.isLATTICE Sl.toRelStr := by rw [hSlaug]; exact hSlat
    have hTlatTl : WAYBEL_0.isLATTICE Tl.toRelStr := by rw [hTlaug]; exact hTlat
    have hScSl : LATTICE3.isCompletePoset Sl.toRelStr := by rw [hSlaug]; exact hSc
    have hTcTl : LATTICE3.isCompletePoset Tl.toRelStr := by rw [hTlaug]; exact hTc
    have hSs_cont : PRE_TOPC.isContinuous Ss.toTopStruct Ts.toTopStruct f := hSscont_iff.mpr hdsp
    have hpres' : ∀ X, X ⊆ Sl.carrier → X ≠ (∅ : TarskiSet.{u}) →
        WAYBEL_0.preservesInfOf Sl.toRelStr Tl.toRelStr f X := by
      intro X hXSl hXne
      have h := hpres X (by rw [← hSlcar]; exact hXSl) hXne
      rw [hSlaug, hTlaug]; exact h
    have hSl_cont : PRE_TOPC.isContinuous Sl.toTopStruct Tl.toTopStruct f :=
      WAYBEL19.th8 (S := Sl) (T := Tl) hSltop hTltop hSlne hTlne hSllo hTllo hSlatSl hTlatTl hScSl hTcTl hf_SlTl hpres'
    exact WAYBEL19.th24 hRefS hRefT hTsne hTlne hTne hf_SsTs hf_SlTl hf hSs_cont hSl_cont

/-- Mizar `WAYBEL21:46` (1.8. THEOREM, (1) <=> (2), p. 145) — for Lawson complete `TopLattice`s
`S, T` and a `SemilatticeHomomorphism f : S → T`, `f` is continuous iff `f` is infs-preserving
and directed-sups-preserving. -/
theorem th46 {S T : WAYBEL_9.TopRelStr.{u}}
    (hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hExT : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSlaw : WAYBEL19.isLawson S) (hTlaw : WAYBEL19.isLawson T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hsemi : isSemilatticeHomomorphism S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      WAYBEL_0.isInfsPreserving S.toRelStr T.toRelStr f ∧
        WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f := by
  have hmp : WAYBEL_0.isMeetPreserving S.toRelStr T.toRelStr f :=
    reg_semilatticeHom_meetPreserving hsemi
  rw [th45 hExS hExT hSne hTne hStop hTtop hSlat hTlat hSc hTc hSlaw hTlaw hf hmp]
  constructor
  · rintro ⟨hdsp, hpres⟩
    refine ⟨?_, hdsp⟩
    intro X hXS
    by_cases hXne : X = (∅ : TarskiSet.{u})
    · subst hXne; exact hsemi.2 ∅ hXS FINSET_1.empty_isFinite
    · exact hpres X hXS hXne
  · rintro ⟨hinfs, hdsp⟩
    exact ⟨hdsp, fun X hXS _ => hinfs X hXS⟩

/-- Mizar `WAYBEL21:def 4` — `f is lim_infs-preserving` means for every net `N` of `S`,
`f.(lim_inf N) = lim_inf (f * N)`. -/
def isLimInfsPreserving {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) : Prop :=
  ∀ N : WAYBEL_0.NetStr.{u} S.toOneSorted, WAYBEL_0.isNet N →
    FUNCT_1.apply f (WAYBEL11.limInf (R := S) N) =
      WAYBEL11.limInf (R := T) (WAYBEL_9.compNet hSne hTne hf N)

/-- Mizar `WAYBEL21:47` (1.8. THEOREM, (1) <=> (3), p. 145) — for Lawson complete `TopLattice`s
`S, T` and a `SemilatticeHomomorphism f : S → T`, `f` is continuous iff `f` is
`lim_infs-preserving`. -/
theorem th47 {S T : WAYBEL_9.TopRelStr.{u}}
    (hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hExT : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hStop : PRE_TOPC.isTopSpace S.toTopStruct) (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hSlat : WAYBEL_0.isLATTICE S.toRelStr) (hTlat : WAYBEL_0.isLATTICE T.toRelStr)
    (hSc : LATTICE3.isCompletePoset S.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hSlaw : WAYBEL19.isLawson S) (hTlaw : WAYBEL19.isLawson T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hsemi : isSemilatticeHomomorphism S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      isLimInfsPreserving (S := S.toRelStr) (T := T.toRelStr) hSne hTne hf := by
  rw [th46 hExS hExT hSne hTne hStop hTtop hSlat hTlat hSc hTc hSlaw hTlaw hf hsemi]
  have hmp : WAYBEL_0.isMeetPreserving S.toRelStr T.toRelStr f :=
    reg_semilatticeHom_meetPreserving hsemi
  have hmono : ORDERS_3.isMonotone S.toRelStr T.toRelStr f :=
    reg_meetPreserving_monotone hSne hTne ⟨hSlat.1, hSlat.2.2⟩ ⟨hTlat.1, hTlat.2.2⟩ hf hmp
  constructor
  · rintro ⟨hinfs, hdsp⟩ N hN
    let M : WAYBEL_0.NetStr T.toRelStr.toOneSorted :=
      WAYBEL_9.compNet (S := S.toRelStr.toOneSorted) (T := T.toRelStr.toOneSorted) hSne hTne hf N
    have hXdir := th25 hSlat.2.2 hSc hN
    have htail_img : ∀ j, j ∈ N.carrier →
        RELAT_1.image f (WAYBEL11.tailSet (R := S.toRelStr) N j) = WAYBEL11.tailSet (R := T.toRelStr) M j := by
      intro j hj
      apply TARSKI.th1; intro z
      unfold WAYBEL11.tailSet
      rw [FUNCT_1.def6 hf.1.1.2, AXIOMS.sep_iff]
      constructor
      · rintro ⟨x, _, hxT, rfl⟩
        obtain ⟨hxS, i, hi, hji, rfl⟩ := (AXIOMS.sep_iff _ _ x).mp hxT
        have hcd : i ∈ RELAT_1.dom M.mapping := (M.mapping_fn.2.1 hTne).symm ▸ hi
        refine ⟨FUNCT_2.th5 hf hTne hxS, i, hi, hji, ?_⟩
        change FUNCT_1.apply (RELAT_1.comp N.mapping f) i = FUNCT_1.apply f (FUNCT_1.apply N.mapping i)
        exact FUNCT_1.th12 N.mapping_fn.1.1.2 hf.1.1.2 hcd
      · rintro ⟨_, i, hi, hji, rfl⟩
        have hNiS : FUNCT_1.apply N.mapping i ∈ S.carrier := FUNCT_2.th5 N.mapping_fn hSne hi
        have hcd : i ∈ RELAT_1.dom M.mapping := (M.mapping_fn.2.1 hTne).symm ▸ hi
        refine ⟨FUNCT_1.apply N.mapping i, (hf.2.1 hTne).symm ▸ hNiS,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hNiS, i, hi, hji, rfl⟩, ?_⟩
        change FUNCT_1.apply (RELAT_1.comp N.mapping f) i = FUNCT_1.apply f (FUNCT_1.apply N.mapping i)
        exact FUNCT_1.th12 N.mapping_fn.1.1.2 hf.1.1.2 hcd
    have hfX_eq : RELAT_1.image f (WAYBEL11.tailInfs (R := S.toRelStr) N) = WAYBEL11.tailInfs (R := T.toRelStr) M := by
      apply TARSKI.th1; intro z
      unfold WAYBEL11.tailInfs
      rw [FUNCT_1.def6 hf.1.1.2, AXIOMS.sep_iff]
      constructor
      · rintro ⟨x, _, hxX, rfl⟩
        obtain ⟨hxS, j, hj, rfl⟩ := (AXIOMS.sep_iff _ _ x).mp hxX
        have htailS : WAYBEL11.tailSet (R := S.toRelStr) N j ⊆ S.carrier := fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1
        have hpres := hinfs (WAYBEL11.tailSet (R := S.toRelStr) N j) htailS (YELLOW_0.th17 hSc hSlat.2.2.2.2 _).2
        refine ⟨FUNCT_2.th5 hf hTne hxS, j, hj, ?_⟩
        rw [← hpres.2, htail_img j hj]
      · rintro ⟨_, j, hj, rfl⟩
        have htailS : WAYBEL11.tailSet (R := S.toRelStr) N j ⊆ S.carrier := fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1
        have hpres := hinfs (WAYBEL11.tailSet (R := S.toRelStr) N j) htailS (YELLOW_0.th17 hSc hSlat.2.2.2.2 _).2
        have hinfS : YELLOW_0.inf (WAYBEL11.tailSet (R := S.toRelStr) N j) S.toRelStr ∈ S.carrier :=
          (YELLOW_0.def10 (YELLOW_0.th17 hSc hSlat.2.2.2.2 _).2).1
        refine ⟨YELLOW_0.inf (WAYBEL11.tailSet (R := S.toRelStr) N j) S.toRelStr, (hf.2.1 hTne).symm ▸ hinfS,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hinfS, j, hj, rfl⟩, ?_⟩
        rw [← htail_img j hj, hpres.2]
    have hpresX := hdsp (WAYBEL11.tailInfs (R := S.toRelStr) N) hXdir.1 hXdir.2.1 hXdir.2.2 (YELLOW_0.th17 hSc hSlat.2.2.2.2 _).1
    show FUNCT_1.apply f (YELLOW_0.sup (WAYBEL11.tailInfs (R := S.toRelStr) N) S.toRelStr) =
      YELLOW_0.sup (WAYBEL11.tailInfs (R := T.toRelStr) M) T.toRelStr
    rw [← hpresX.2, hfX_eq]
  · intro hlim
    have hdsp : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f := by
      intro D hDS hDne hDdir _
      refine ⟨(YELLOW_0.th17 hTc hTlat.2.2.2.2 (RELAT_1.image f D)).1, ?_⟩
      have h1 := WAYBEL17.th10 hSlat.2.2 (completePoset_isUpComplete hSlat.2.2 hSc) hSne hDS hDne hDdir
      have h2 := hlim (WAYBEL17.NetStrSubset hDS) (netStrSubset_isNet hSlat.2.2 hDS hDne hDdir)
      have h3 := th33 hSne hTne hSlat.2.2.1 hTlat.2.2 (completePoset_isUpComplete hTlat.2.2 hTc)
        hDS hDne hDdir hf hmono
      rw [← h1, h2, h3]
    have hfil : WAYBEL_0.isFilteredInfsPreserving S.toRelStr T.toRelStr f := by
      intro F hFS hFne hFfil _
      refine ⟨(YELLOW_0.th17 hTc hTlat.2.2.2.2 (RELAT_1.image f F)).2, ?_⟩
      have h1 := th28 hSne hSlat.2.2 hSc hFS hFne hFfil
      have h2 := hlim (YELLOW_9.oppPlusId (R := S.toRelStr) hSne hFS)
        (oppPlusId_isNet hSne hSlat.2.2.2.1 hFS hFne hFfil)
      have h3 := th29 hSne hTne hTlat.2.2 hTc hFS hFne hFfil hf hmono
      rw [← h1, h2, h3]
    have hTne' : ¬ STRUCT_0.isEmpty T.toRelStr.toOneSorted := hTne
    have hinfs : WAYBEL_0.isInfsPreserving S.toRelStr T.toRelStr f :=
      WAYBEL_0.th71 hTne' ⟨hSlat.1, hSlat.2.2⟩ hTlat.2.2 hf
        (fun Y hYfin hYS => hsemi.2 Y hYS hYfin) hfil
    exact ⟨hinfs, hdsp⟩

/-- Mizar `WAYBEL21:48` (1.11. THEOREM, (1) => (2a), p. 147) — for a Lawson complete continuous
`TopLattice T` and a meet-inheriting full non-empty `SubRelStr S` of `T` with `Top T ∈ S` and
`S.carrier` closed in `T`, `S` is infs-inheriting. -/
theorem th48 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (_hCont : WAYBEL_3.isContinuous T.toRelStr) (hTlaw : WAYBEL19.isLawson T)
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S) (hFull : YELLOW_0.isFull T.toRelStr S)
    (hmi : YELLOW_0.isMeetInheriting T.toRelStr S)
    (htopS : YELLOW_0.Top T.toRelStr ∈ S.carrier)
    (hXcl : PRE_TOPC.isClosed T.toTopStruct S.carrier) :
    YELLOW_0.isInfsInheriting T.toRelStr S := by
  have hTub : YELLOW_0.isUpperBounded T.toRelStr := completePoset_isUpperBounded hTlat.2.2 hTc
  refine th16 ⟨hTlat.1, hTlat.2.2⟩ hTub hSub hFull hmi htopS ?_
  intro Y hYS hYfil hYne _
  have hYT : Y ⊆ T.carrier := fun z hz => hSub.1 z (hYS z hz)
  have hYfilT : WAYBEL_0.isFiltered T.toRelStr Y := ((YELLOW_2.th7 hSub).2 ⟨hYS, hYfil⟩).2
  have hNnet := oppPlusId_isNet hTne hTlat.2.2.2.1 hYT hYne hYfilT
  have hLim := WAYBEL19.th43 hEx hTne hTtop hTlat hTc hTlaw hYT hYne hYfilT
  have hrng : RELAT_1.rng (YELLOW_9.oppPlusId (R := T.toRelStr) hTne hYT).mapping ⊆ S.carrier := by
    show RELAT_1.rng (RELAT_1.id Y) ⊆ S.carrier
    rw [RELAT_1.th45.2]; exact hYS
  have hev := th27 hTne hNnet.2.2 hrng
  have hLimSub : YELLOW_6.Lim (T := T.toTopStruct) (YELLOW_9.oppPlusId (R := T.toRelStr) hTne hYT) ⊆
      PRE_TOPC.Cl T.toTopStruct S.carrier := WAYBEL19.th26 hTtop hNnet hev
  rw [hLim, (PRE_TOPC.th22 hSub.1).1 hXcl] at hLimSub
  exact hLimSub _ ((TARSKI.def1 _ _).mpr rfl)

/-- Mizar `WAYBEL21:49` (1.11. THEOREM, (1) => (2b), p. 147) — for a Lawson complete continuous
`TopLattice T` and a full non-empty `SubRelStr S` of `T` whose carrier is closed in `T`, `S` is
directed-sups-inheriting. -/
theorem th49 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (_hCont : WAYBEL_3.isContinuous T.toRelStr) (hTlaw : WAYBEL19.isLawson T)
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S)
    (hXcl : PRE_TOPC.isClosed T.toTopStruct S.carrier) :
    WAYBEL_0.isDirectedSupsInheriting T.toRelStr S := by
  intro Y hYS hYdir hYne _
  have hYT : Y ⊆ T.toRelStr.carrier := fun z hz => hSub.1 z (hYS z hz)
  have hYdirT : WAYBEL_0.isDirected T.toRelStr Y := ((YELLOW_2.th7 hSub).1 ⟨hYS, hYdir⟩).2
  have hNnet := netStrSubset_isNet hTlat.2.2 hYT hYne hYdirT
  have hrng : RELAT_1.rng (WAYBEL17.NetStrSubset hYT).mapping ⊆ S.carrier := by
    rw [(th32 hYT).1, RELAT_1.th45.2]; exact hYS
  have hev := th27 hTne hNnet.2.2 hrng
  have hLimSub : YELLOW_6.Lim (T := T.toTopStruct) (WAYBEL17.NetStrSubset hYT) ⊆
      PRE_TOPC.Cl T.toTopStruct S.carrier := WAYBEL19.th26 hTtop hNnet hev
  rw [(PRE_TOPC.th22 hSub.1).1 hXcl] at hLimSub
  exact hLimSub _ (th35 hEx hTne hTtop hTlat hTc hTlaw hYT hYne hYdirT)

/-- Mizar `WAYBEL21:50` (1.11. THEOREM, (2) => (1), p. 147) — for a Lawson complete continuous
`TopLattice T` and an infs-inheriting directed-sups-inheriting full non-empty `SubRelStr S` of `T`,
`S.carrier` is closed in `T`. -/
theorem th50 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hTlaw : WAYBEL19.isLawson T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S) (hFull : YELLOW_0.isFull T.toRelStr S)
    (hii : YELLOW_0.isInfsInheriting T.toRelStr S)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting T.toRelStr S) :
    ∃ X, X ⊆ T.carrier ∧ X = S.carrier ∧ PRE_TOPC.isClosed T.toTopStruct X := by
  refine ⟨S.carrier, hSub.1, rfl, ?_⟩
  have hSpos : ORDERS_2.isPoset S :=
    ⟨fun x hx => YELLOW_0.th60 hFull (hTlat.2.2.1 x (hSub.1 x hx)) hx hx,
     fun x y z hx hy hz hxy hyz =>
       YELLOW_0.th60 hFull (hTlat.2.2.2.1 x y z (hSub.1 x hx) (hSub.1 y hy) (hSub.1 z hz)
         (YELLOW_0.th59 hSub hxy) (YELLOW_0.th59 hSub hyz)) hx hz,
     fun x y hx hy hxy hyx =>
       hTlat.2.2.2.2 x y (hSub.1 x hx) (hSub.1 y hy) (YELLOW_0.th59 hSub hxy) (YELLOW_0.th59 hSub hyx)⟩
  have hSc : LATTICE3.isCompletePoset S := th18 hTlat.2.2 hTc hSne hSub hFull hii
  have hSlat : WAYBEL_0.isLATTICE S :=
    ⟨⟨hSne, fun x y hx hy => by
       have h := YELLOW_0.def10 (YELLOW_0.th17 hSc hSpos.2.2 (TARSKI.upair x y)).2
       exact ⟨YELLOW_0.inf (TARSKI.upair x y) S, h.1,
         h.2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
         h.2.1 y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
         fun z hz hzx hzy => h.2.2.1 z hz fun w _ hw =>
           ((TARSKI.def2 x y w).mp hw).elim (· ▸ hzx) (· ▸ hzy)⟩⟩,
     ⟨hSne, fun x y hx hy => by
       have h := YELLOW_0.def9 (YELLOW_0.th17 hSc hSpos.2.2 (TARSKI.upair x y)).1
       exact ⟨YELLOW_0.sup (TARSKI.upair x y) S, h.1,
         h.2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
         h.2.1 y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
         fun z hz hxz hyz => h.2.2.1 z hz fun w _ hw =>
           ((TARSKI.def2 x y w).mp hw).elim (· ▸ hxz) (· ▸ hyz)⟩⟩,
     hSpos⟩
  obtain ⟨SL, hSLaug, hSLtop, hSLlaw⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := S)
  have hSLcar : SL.carrier = S.carrier := relStr_carrier_eq hSLaug
  have hExS : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf SL.carrier) :=
    hasTarskiClass_of_subset hEx (CLASSES1.th58 (hSLcar ▸ hSub.1))
  have hSLcomp : COMPTS_1.isCompactSubset SL.toTopStruct SL.carrier :=
    COMPTS_1.th1.mp (WAYBEL19.Lawson_isT1_isCompact hExS (hSLcar.symm ▸ hSne) hSLtop
      (hSLaug.symm ▸ hSlat) (hSLaug.symm ▸ hSc) hSLlaw).2
  have hf : FUNCT_2.isFunctionOf (RELAT_1.id SL.carrier) SL.carrier T.carrier :=
    id_isFunctionOf (hSLcar ▸ hSub.1)
  have hinfs : WAYBEL_0.isInfsPreserving SL.toRelStr T.toRelStr (RELAT_1.id SL.carrier) := by
    have h := th8 hTlat.2.2 hTc hSub hFull hii
    rw [hSLaug, hSLcar]; exact h
  have hdsp : WAYBEL_0.isDirectedSupsPreserving SL.toRelStr T.toRelStr (RELAT_1.id SL.carrier) := by
    have h := th10 hTlat.2.2 (completePoset_isUpComplete hTlat.2.2 hTc) hSub hFull hdsi
    rw [hSLaug, hSLcar]; exact h
  have hsemi : isSemilatticeHomomorphism SL.toRelStr T.toRelStr (RELAT_1.id SL.carrier) :=
    th5 hf hinfs
  have hcont : PRE_TOPC.isContinuous SL.toTopStruct T.toTopStruct (RELAT_1.id SL.carrier) :=
    (th46 hExS hEx (hSLcar.symm ▸ hSne) hTne hSLtop hTtop
      (hSLaug.symm ▸ hSlat) hTlat (hSLaug.symm ▸ hSc) hTc hSLlaw hTlaw hf hsemi).mpr
      ⟨hinfs, hdsp⟩
  have himg_comp : COMPTS_1.isCompactSubset T.toTopStruct (RELAT_1.image (RELAT_1.id SL.carrier) SL.carrier) :=
    WEIERSTR.th8 hTne hf (fun _ hx => hx) hSLcomp hcont
  have himg_eq : RELAT_1.image (RELAT_1.id SL.carrier) SL.carrier = S.carrier := by
    rw [FUNCT_1.th92 (fun _ hx => hx), hSLcar]
  rw [himg_eq] at himg_comp
  have hT2 : PRE_TOPC.isT2 T.toTopStruct :=
    WAYBEL19.Lawson_isHausdorff hEx hTne hTtop hTlat hTc hCont hTlaw
  exact COMPTS_1.th7 hTne hTtop hT2 hSub.1 himg_comp

/-- Mizar `WAYBEL21:51` (1.11. THEOREM, (2) => (3+), p. 147) — for a Lawson complete continuous
`TopLattice T` and an infs-inheriting directed-sups-inheriting full non-empty `SubRelStr S` of `T`,
every net `N` of `T` that is eventually in `S.carrier` has `lim_inf N ∈ S.carrier`. -/
theorem th51 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (_hCont : WAYBEL_3.isContinuous T.toRelStr) (_hTlaw : WAYBEL19.isLawson T)
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S) (hFull : YELLOW_0.isFull T.toRelStr S)
    (hii : YELLOW_0.isInfsInheriting T.toRelStr S)
    (hdsi : WAYBEL_0.isDirectedSupsInheriting T.toRelStr S)
    {N : WAYBEL_0.NetStr.{u} T.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hev : WAYBEL_0.isEventuallyIn N S.carrier) :
    WAYBEL11.limInf (R := T.toRelStr) N ∈ S.carrier := by
  obtain ⟨a, ha, _, hrng⟩ := th42 (T := T.toRelStr) hTne hN hev
  let Na := WAYBEL_9.truncateNet N a
  have hNa : WAYBEL_0.isNet Na := (th40 hTne hN ha).1.1
  have hiN_dir := th25 hTlat.2.2 hTc hNa
  have hiN_subS : WAYBEL11.tailInfs Na ⊆ S.carrier := by
    intro z hz
    obtain ⟨_, j, hj, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
    have htail_subS : WAYBEL11.tailSet Na j ⊆ S.carrier := by
      intro u hu
      obtain ⟨_, i, hi, _, rfl⟩ := (AXIOMS.sep_iff _ _ u).mp hu
      exact hrng _ ((RELAT_1.rng_iff _ _).mpr ⟨i, FUNCT_1.def2.1 ((Na.mapping_fn.2.1 hTne).symm ▸ hi)⟩)
    exact hii (WAYBEL11.tailSet Na j) htail_subS (YELLOW_0.th17 hTc hTlat.2.2.2.2 _).2
  have hiN_dirS : WAYBEL_0.isDirected S (WAYBEL11.tailInfs Na) :=
    (WAYBEL10.th23 hSub hFull hiN_subS).1 hiN_dir.2.2
  have hsup_mem : YELLOW_0.sup (WAYBEL11.tailInfs Na) T.toRelStr ∈ S.carrier :=
    hdsi (WAYBEL11.tailInfs Na) hiN_subS hiN_dirS hiN_dir.2.1 (YELLOW_0.th17 hTc hTlat.2.2.2.2 _).1
  rw [← th41 hTne hTlat.2.2 hTc hN ha]
  exact hsup_mem

/-- Mizar `WAYBEL21:52` (1.11. THEOREM, (3) => (2a), p. 147) — for a Lawson complete continuous
`TopLattice T` and a meet-inheriting full non-empty `SubRelStr S` of `T` with `Top T ∈ S`, if
every net of `T` with range in `S` has `lim_inf N ∈ S`, then `S` is infs-inheriting. -/
theorem th52 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (_hCont : WAYBEL_3.isContinuous T.toRelStr) (_hTlaw : WAYBEL19.isLawson T)
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S) (hFull : YELLOW_0.isFull T.toRelStr S)
    (hmi : YELLOW_0.isMeetInheriting T.toRelStr S)
    (htopS : YELLOW_0.Top T.toRelStr ∈ S.carrier)
    (hlim : ∀ N : WAYBEL_0.NetStr.{u} T.toRelStr.toOneSorted, WAYBEL_0.isNet N →
      RELAT_1.rng N.mapping ⊆ S.carrier → WAYBEL11.limInf (R := T.toRelStr) N ∈ S.carrier) :
    YELLOW_0.isInfsInheriting T.toRelStr S := by
  have hTub : YELLOW_0.isUpperBounded T.toRelStr := completePoset_isUpperBounded hTlat.2.2 hTc
  refine th16 ⟨hTlat.1, hTlat.2.2⟩ hTub hSub hFull hmi htopS ?_
  intro Y hYS hYfil hYne _
  have hYT : Y ⊆ T.toRelStr.carrier := fun z hz => hSub.1 z (hYS z hz)
  have hYfilT : WAYBEL_0.isFiltered T.toRelStr Y := ((YELLOW_2.th7 hSub).2 ⟨hYS, hYfil⟩).2
  have hNnet := oppPlusId_isNet hTne hTlat.2.2.2.1 hYT hYne hYfilT
  have hrng : RELAT_1.rng (YELLOW_9.oppPlusId (R := T.toRelStr) hTne hYT).mapping ⊆ S.carrier := by
    show RELAT_1.rng (RELAT_1.id Y) ⊆ S.carrier
    rw [RELAT_1.th45.2]; exact hYS
  have hmem := hlim _ hNnet hrng
  rwa [th28 hTne hTlat.2.2 hTc hYT hYne hYfilT] at hmem

/-- Mizar `WAYBEL21:53` (1.11. THEOREM, (3) => (2b), p. 147) — for a Lawson complete continuous
`TopLattice T` and a full non-empty `SubRelStr S` of `T`, if every net of `T` with range in `S`
has `lim_inf N ∈ S`, then `S` is directed-sups-inheriting. -/
theorem th53 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (_hCont : WAYBEL_3.isContinuous T.toRelStr) (_hTlaw : WAYBEL19.isLawson T)
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S)
    (hlim : ∀ N : WAYBEL_0.NetStr.{u} T.toRelStr.toOneSorted, WAYBEL_0.isNet N →
      RELAT_1.rng N.mapping ⊆ S.carrier → WAYBEL11.limInf (R := T.toRelStr) N ∈ S.carrier) :
    WAYBEL_0.isDirectedSupsInheriting T.toRelStr S := by
  intro Y hYS hYdir hYne _
  have hYT : Y ⊆ T.toRelStr.carrier := fun z hz => hSub.1 z (hYS z hz)
  have hYdirT : WAYBEL_0.isDirected T.toRelStr Y := ((YELLOW_2.th7 hSub).1 ⟨hYS, hYdir⟩).2
  have hNnet := netStrSubset_isNet hTlat.2.2 hYT hYne hYdirT
  have hrng : RELAT_1.rng (WAYBEL17.NetStrSubset hYT).mapping ⊆ S.carrier := by
    rw [(th32 hYT).1, RELAT_1.th45.2]; exact hYS
  have hmem := hlim _ hNnet hrng
  rwa [WAYBEL17.th10 hTlat.2.2 (completePoset_isUpComplete hTlat.2.2 hTc) hTne hYT hYne hYdirT] at hmem

/-- Mizar `WAYBEL21:54` (1.11. THEOREM, (1) <=> (3+), p. 147) — for a Lawson complete continuous
`TopLattice T` and a meet-inheriting full non-empty `SubRelStr S` of `T` with `X = S.carrier`
and `Top T ∈ X`, `X` is closed iff every net `N` of `T` eventually in `X` has `lim_inf N ∈ X`. -/
theorem th54 {T : WAYBEL_9.TopRelStr.{u}} {S : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hTlaw : WAYBEL19.isLawson T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : YELLOW_0.isSubRelStr T.toRelStr S) (hFull : YELLOW_0.isFull T.toRelStr S)
    (hmi : YELLOW_0.isMeetInheriting T.toRelStr S)
    (hXeq : X = S.carrier) (htopX : YELLOW_0.Top T.toRelStr ∈ X) :
    PRE_TOPC.isClosed T.toTopStruct X ↔
      ∀ N : WAYBEL_0.NetStr.{u} T.toRelStr.toOneSorted, WAYBEL_0.isNet N →
        WAYBEL_0.isEventuallyIn N X → WAYBEL11.limInf (R := T.toRelStr) N ∈ X := by
  subst hXeq
  constructor
  · intro hcl N hN hev
    have hii := th48 hEx hTne hTtop hTlat hTc hCont hTlaw hSub hFull hmi htopX hcl
    have hdsi := th49 hEx hTne hTtop hTlat hTc hCont hTlaw hSub hcl
    exact th51 hTne hTlat hTc hCont hTlaw hSub hFull hii hdsi hN hev
  · intro hlim
    have hrng_lim : ∀ N : WAYBEL_0.NetStr.{u} T.toRelStr.toOneSorted, WAYBEL_0.isNet N →
        RELAT_1.rng N.mapping ⊆ S.carrier → WAYBEL11.limInf (R := T.toRelStr) N ∈ S.carrier :=
      fun N hN hrng => hlim N hN (th27 hTne hN.2.2 hrng)
    have hii := th52 hTne hTlat hTc hCont hTlaw hSub hFull hmi htopX hrng_lim
    have hdsi := th53 hTne hTlat hTc hCont hTlaw hSub hrng_lim
    obtain ⟨Y, _, hYeq, hYcl⟩ := th50 hEx hTne hTtop hTlat hTc hCont hTlaw hSne hSub hFull hii hdsi
    exact hYeq ▸ hYcl

end WAYBEL21
