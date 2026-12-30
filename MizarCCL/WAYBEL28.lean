module
public import MizarCCL.WAYBEL27
public import MizarCCL.YELLOW_6
public import MizarCCL.WAYBEL11

@[expose] public section

/-!
# WAYBEL28 — Lim-inf Convergence

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL28
("Lim-inf Convergence", by Bartłomiej Skorulski, January 6, 2000).
-/

namespace WAYBEL28

universe u

open WAYBEL26 (lam lam_spec lam_apply lam_isFunctionOf)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

theorem complete_nonempty {L : ORDERS_2.RelStr.{u}}
    (hC : LATTICE3.isCompletePoset L) : L.carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
  exact mem_ne ha

theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdomf := FUNCT_2.functionOf_dom_eq hf hBne
  have hdomg := FUNCT_2.functionOf_dom_eq hg hCne
  apply FUNCT_2.functionOf_of hfn
  · apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact hdomf ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hfx := FUNCT_2.th5 hf hBne hx
      exact ⟨_, (RELAT_1.def8 f g x _).mpr
        ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hx, rfl⟩,
          (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg.symm ▸ hfx, rfl⟩⟩⟩
  · intro z hz
    obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2

private theorem inf_spec {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    YELLOW_0.inf X L ∈ L.carrier ∧ LATTICE3.isLEThan L (YELLOW_0.inf X L) X ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a (YELLOW_0.inf X L)) :=
  let h := YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 X).2
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem sup_spec {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    YELLOW_0.sup X L ∈ L.carrier ∧ LATTICE3.isSetLEThan L X (YELLOW_0.sup X L) ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L (YELLOW_0.sup X L) a) :=
  let h := YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 X).1
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem tail_mem {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) {j z : TarskiSet.{u}} :
    z ∈ WAYBEL11.tailSet N j ↔
      ∃ i, i ∈ N.carrier ∧ ORDERS_2.le N.toRelStr j i ∧ FUNCT_1.apply N.mapping i = z := by
  unfold WAYBEL11.tailSet
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨i, hi, hji, hz⟩ =>
    ⟨hz ▸ FUNCT_2.th5 N.mapping_fn hL hi, i, hi, hji, hz⟩⟩

private theorem tailinf_mem {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {j : TarskiSet.{u}} (hj : j ∈ N.carrier) :
    YELLOW_0.inf (WAYBEL11.tailSet N j) L ∈ WAYBEL11.tailInfs N :=
  (AXIOMS.sep_iff _ _ _).mpr ⟨(inf_spec hP hC _).1, j, hj, rfl⟩

private theorem tailinf_le_lim {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {j : TarskiSet.{u}} (hj : j ∈ N.carrier) :
    ORDERS_2.le L (YELLOW_0.inf (WAYBEL11.tailSet N j) L) (WAYBEL11.limInf N) :=
  (sup_spec hP hC _).2.1 _ (inf_spec hP hC _).1 (tailinf_mem hP hC hj)

private theorem lim_mem {L : ORDERS_2.RelStr.{u}} (N : WAYBEL_0.NetStr L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL11.limInf N ∈ L.carrier := (sup_spec hP hC _).1

private theorem le_lim {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {j x : TarskiSet.{u}} (hj : j ∈ N.carrier) (hx : x ∈ L.carrier)
    (h : ∀ i, i ∈ N.carrier → ORDERS_2.le N.toRelStr j i →
      ORDERS_2.le L x (FUNCT_1.apply N.mapping i)) :
    ORDERS_2.le L x (WAYBEL11.limInf N) := by
  apply hP.2.1 _ _ _ hx (inf_spec hP hC _).1 (lim_mem N hP hC)
  · apply (inf_spec hP hC _).2.2 x hx
    intro z _ hz
    obtain ⟨i, hi, hji, rfl⟩ := (tail_mem (complete_nonempty hC)).mp hz
    exact h i hi hji
  · exact tailinf_le_lim hP hC hj

private theorem lim_le {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (h : ∀ j, j ∈ N.carrier → ORDERS_2.le L (YELLOW_0.inf (WAYBEL11.tailSet N j) L) x) :
    ORDERS_2.le L (WAYBEL11.limInf N) x := by
  apply (sup_spec hP hC _).2.2 x hx
  intro y _ hy
  obtain ⟨j, hj, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hy).2
  exact h j hj

theorem th1 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N) :
    ORDERS_2.le L (WAYBEL_9.netInf N) (WAYBEL11.limInf N) := by
  obtain ⟨j, hj⟩ := XBOOLE_0.th7 hN.2.2
  apply le_lim hP hC hj (inf_spec hP hC _).1
  intro i hi _
  apply (inf_spec hP hC _).2.1 _ (FUNCT_2.th5 N.mapping_fn (complete_nonempty hC) hi)
  exact (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr
    ⟨i, (FUNCT_2.functionOf_dom_eq N.mapping_fn (complete_nonempty hC)).symm ▸ hi, rfl⟩

theorem th2 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N)
    (h : ∀ M, YELLOW_6.isSubnet M N → x = WAYBEL11.limInf (R := L) M) :
    x = WAYBEL11.limInf N ∧
      ∀ M, YELLOW_6.isSubnet M N → ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) x := by
  refine ⟨h N (YELLOW_6.th14 (complete_nonempty hC) hN), ?_⟩
  intro M hM
  rw [h M hM]
  exact th1 hP hC hM.1

theorem th3 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N)
    (hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted)
    (h : ∀ M, YELLOW_6.isSubnet M N →
      YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted → x = WAYBEL11.limInf (R := L) M) :
    x = WAYBEL11.limInf N ∧
      ∀ M, YELLOW_6.isSubnet M N →
        YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted →
        ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) x := by
  refine ⟨h N (YELLOW_6.th14 (complete_nonempty hC) hN) hNU, ?_⟩
  intro M hM hMU
  rw [h M hM hMU]
  exact th1 hP hC hM.1

/-- WAYBEL28:def 1 — a self-map whose values are greater than or equal to their arguments. -/
def isGreaterOrEqualToId (N : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ j, j ∈ N.carrier → ORDERS_2.le N j (FUNCT_1.apply f j)

theorem th4 {N : ORDERS_2.RelStr.{u}} (hN : ORDERS_2.isReflexive N) :
    isGreaterOrEqualToId N (RELAT_1.id N.carrier) := by
  intro j hj
  rw [FUNCT_1.id_apply hj]
  exact hN j hj

theorem th5 {N : ORDERS_2.RelStr.{u}} (hN : WAYBEL_0.isDirectedRelStr N)
    {x y : TarskiSet.{u}} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    ∃ z, z ∈ N.carrier ∧ ORDERS_2.le N x z ∧ ORDERS_2.le N y z := by
  obtain ⟨z, hz, _, hxz, hyz⟩ := hN x y hx hy hx hy
  exact ⟨z, hz, hxz, hyz⟩

theorem reg_exists_directed_greaterOrEqualToId {N : ORDERS_2.RelStr.{u}}
    (hN : WAYBEL_0.isDirectedRelStr N) :
    ∃ f, FUNCT_2.isFunctionOf f N.carrier N.carrier ∧ isGreaterOrEqualToId N f := by
  classical
  let F := fun x => if hx : x ∈ N.carrier then Classical.choose (th5 hN hx hx) else x
  have hF : ∀ x, x ∈ N.carrier → F x ∈ N.carrier ∧ ORDERS_2.le N x (F x) := by
    intro x hx
    have h := Classical.choose_spec (th5 hN hx hx)
    simp only [F, dite_eq_left hx]
    exact ⟨h.1, h.2.1⟩
  refine ⟨lam N.carrier F, lam_isFunctionOf (fun x hx => (hF x hx).1), ?_⟩
  intro j hj
  rw [lam_apply hj]
  exact (hF j hj).2

private theorem id_function (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction X) (RELAT_1.id_dom X)
    (fun _ h => (RELAT_1.id_rng X) ▸ h)

theorem reg_exists_reflexive_greaterOrEqualToId {N : ORDERS_2.RelStr.{u}}
    (hN : ORDERS_2.isReflexive N) :
    ∃ f, FUNCT_2.isFunctionOf f N.carrier N.carrier ∧ isGreaterOrEqualToId N f :=
  ⟨RELAT_1.id N.carrier, id_function _, th4 hN⟩

/-- WAYBEL28:def 2 — reindexing a net by a self-map of its index set. -/
noncomputable def reindex {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : N.carrier ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f N.carrier N.carrier) :
    WAYBEL_0.NetStr L where
  toRelStr := N.toRelStr
  mapping := RELAT_1.comp f N.mapping
  mapping_fn := comp_isFunctionOf hN hL hf N.mapping_fn

theorem def2 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : N.carrier ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f N.carrier N.carrier) :
    (reindex hL N hN f hf).toRelStr = N.toRelStr ∧
      (reindex hL N hN f hf).mapping = RELAT_1.comp f N.mapping ∧
      (reindex hL N hN f hf).carrier ≠ (∅ : TarskiSet.{u}) :=
  ⟨rfl, rfl, hN⟩

theorem th6 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : N.carrier ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f N.carrier N.carrier) :
    (reindex hL N hN f hf).carrier = N.carrier := rfl

/-- The net structure on a relational structure with a given mapping. -/
def mkNet {L : STRUCT_0.OneSorted.{u}} (N : ORDERS_2.RelStr.{u})
    (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f N.carrier L.carrier) :
    WAYBEL_0.NetStr L :=
  { toRelStr := N, mapping := f, mapping_fn := hf }

theorem th7 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : N.carrier ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f N.carrier N.carrier) :
    reindex hL N hN f hf =
      mkNet N.toRelStr (RELAT_1.comp f N.mapping) (comp_isFunctionOf hN hL hf N.mapping_fn) := rfl

theorem th8 {L : STRUCT_0.OneSorted.{u}} {N : ORDERS_2.RelStr.{u}}
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f N.carrier L.carrier)
    (ht : ORDERS_2.isTransitive N) (hd : WAYBEL_0.isDirectedRelStr N)
    (hne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isNet (mkNet N f hf) :=
  ⟨ht, hd, hne⟩

theorem reg_mkNet {L : STRUCT_0.OneSorted.{u}} {N : ORDERS_2.RelStr.{u}}
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f N.carrier L.carrier)
    (ht : ORDERS_2.isTransitive N) (hd : WAYBEL_0.isDirectedRelStr N)
    (hne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    ORDERS_2.isTransitive (mkNet N f hf).toRelStr ∧
      WAYBEL_0.isDirectedRelStr (mkNet N f hf).toRelStr ∧
      (mkNet N f hf).carrier ≠ (∅ : TarskiSet.{u}) :=
  ⟨ht, hd, hne⟩

theorem th9 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : WAYBEL_0.isNet N)
    (p : TarskiSet.{u}) (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier) :
    WAYBEL_0.isNet (reindex hL N hN.2.2 p hp) := hN

theorem reg_reindex {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : WAYBEL_0.isNet N)
    (p : TarskiSet.{u}) (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier) :
    ORDERS_2.isTransitive (reindex hL N hN.2.2 p hp).toRelStr ∧
      WAYBEL_0.isDirectedRelStr (reindex hL N hN.2.2 p hp).toRelStr :=
  ⟨hN.1, hN.2.1⟩

theorem th10 {L : STRUCT_0.OneSorted.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : WAYBEL_0.isNet N)
    (p : TarskiSet.{u}) (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier)
    (hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L) :
    YELLOW_6.encodeNetStr (reindex hL N hN.2.2 p hp) ∈ YELLOW_6.NetUniv L := by
  obtain ⟨M, _, he, hM⟩ := (YELLOW_6.def11 hEx).mp hNU
  have hc := (YELLOW_6.encodeNetStr_inj he).1
  exact (YELLOW_6.def11 hEx).mpr ⟨reindex hL N hN.2.2 p hp, hN, rfl, hc ▸ hM⟩

theorem th11 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) {N M : WAYBEL_0.NetStr L}
    (hN : WAYBEL_0.isNet N) (he : N = M) : YELLOW_6.isSubnet M N := by
  subst M
  exact YELLOW_6.th14 hL hN

theorem th12 {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : WAYBEL_0.isNet N)
    (p : TarskiSet.{u}) (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier)
    (hpg : isGreaterOrEqualToId N.toRelStr p) :
    YELLOW_6.isSubnet (reindex hL N hN.2.2 p hp) N := by
  refine ⟨hN, hN, p, hp, rfl, ?_⟩
  intro m hm
  refine ⟨m, hm, ?_⟩
  intro q hq hmq
  exact hN.1 _ _ _ hm hq (FUNCT_2.th5 hp hN.2.2 hq) hmq (hpg q hq)

/-- WAYBEL28: redefinition — reindexing by an expansive map gives a subnet. -/
theorem def_reindex_redef {L : STRUCT_0.OneSorted.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr L)
    (hN : WAYBEL_0.isNet N)
    (p : TarskiSet.{u}) (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier)
    (hpg : isGreaterOrEqualToId N.toRelStr p) :
    YELLOW_6.isSubnet (reindex hL N hN.2.2 p hp) N :=
  th12 hL N hN p hp hpg

theorem th13 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N)
    (hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted)
    (h : x = WAYBEL11.limInf N ∧
      ∀ M, YELLOW_6.isSubnet M N →
        YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted →
        ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) x) :
    x = WAYBEL11.limInf N ∧
      ∀ p (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier),
        isGreaterOrEqualToId N.toRelStr p →
        ORDERS_2.le L (WAYBEL_9.netInf (reindex (complete_nonempty hC) N hN.2.2 p hp)) x :=
  ⟨h.1, fun p hp hpg => h.2 _
    (th12 (complete_nonempty hC) N hN p hp hpg)
    (th10 hEx (complete_nonempty hC) N hN p hp hNU)⟩

private theorem subnet_lim_le {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {N M : WAYBEL_0.NetStr L.toOneSorted} (hsub : YELLOW_6.isSubnet M N) :
    ORDERS_2.le L (WAYBEL11.limInf N) (WAYBEL11.limInf M) := by
  obtain ⟨hM, _, f, hf, hmap, hcof⟩ := hsub
  have hL := complete_nonempty hC
  apply lim_le hP hC (lim_mem M hP hC)
  intro j hj
  obtain ⟨k, hk, hkc⟩ := hcof j hj
  apply le_lim hP hC hk (inf_spec hP hC _).1
  intro m hm hkm
  rw [hmap, FUNCT_1.th13 hf.1.1.2 N.mapping_fn.1.1.2
    ((FUNCT_2.functionOf_dom_eq hf hsub_ne).symm ▸ hm)]
  · exact (inf_spec hP hC _).2.1 _
      (FUNCT_2.th5 N.mapping_fn hL (FUNCT_2.th5 hf hsub_ne hm))
      ((tail_mem hL).mpr ⟨_, FUNCT_2.th5 hf hsub_ne hm, hkc m hm hkm, rfl⟩)
where
  hsub_ne := hsub.2.1.2.2

theorem th14 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N)
    (h : x = WAYBEL11.limInf N ∧
      ∀ p (hp : FUNCT_2.isFunctionOf p N.carrier N.carrier),
        isGreaterOrEqualToId N.toRelStr p →
        ORDERS_2.le L (WAYBEL_9.netInf (reindex (complete_nonempty hC) N hN.2.2 p hp)) x) :
    ∀ M, YELLOW_6.isSubnet M N → x = WAYBEL11.limInf (R := L) M := by
  classical
  intro M hMN
  have hL := complete_nonempty hC
  have hx : x ∈ L.carrier := h.1.symm ▸ lim_mem N hP hC
  have hlow : ORDERS_2.le L x (WAYBEL11.limInf M) :=
    h.1.symm ▸ subnet_lim_le hP hC hMN
  obtain ⟨hM, _, f, hf, hmap, hcof⟩ := hMN
  apply hP.2.2 _ _ hx (lim_mem M hP hC) hlow
  apply lim_le hP hC hx
  intro k0 hk0
  have hex : ∀ j, j ∈ N.carrier → ∃ v, v ∈ M.carrier ∧
      ORDERS_2.le M.toRelStr k0 v ∧ ORDERS_2.le N.toRelStr j (FUNCT_1.apply f v) := by
    intro j hj
    obtain ⟨w, hw, hwc⟩ := hcof j hj
    obtain ⟨v, hv, hkv, hwv⟩ := th5 hM.2.1 hk0 hw
    exact ⟨v, hv, hkv, hwc v hv hwv⟩
  let G := fun j => if hj : j ∈ N.carrier then Classical.choose (hex j hj) else j
  have hG : ∀ j, j ∈ N.carrier → G j ∈ M.carrier ∧
      ORDERS_2.le M.toRelStr k0 (G j) ∧ ORDERS_2.le N.toRelStr j (FUNCT_1.apply f (G j)) := by
    intro j hj
    simp only [G, dite_eq_left hj]
    exact Classical.choose_spec (hex j hj)
  let g := lam N.carrier G
  let p := RELAT_1.comp g f
  have hg : FUNCT_2.isFunctionOf g N.carrier M.carrier :=
    lam_isFunctionOf (fun j hj => (hG j hj).1)
  have hp : FUNCT_2.isFunctionOf p N.carrier N.carrier :=
    comp_isFunctionOf hM.2.2 hN.2.2 hg hf
  have hpg : isGreaterOrEqualToId N.toRelStr p := by
    intro j hj
    change ORDERS_2.le N.toRelStr j (FUNCT_1.apply (RELAT_1.comp g f) j)
    rw [FUNCT_1.th13 hg.1.1.2 hf.1.1.2
      ((FUNCT_2.functionOf_dom_eq hg hM.2.2).symm ▸ hj)]
    rw [show FUNCT_1.apply g j = G j from lam_apply hj]
    exact (hG j hj).2.2
  let Q := reindex hL N hN.2.2 p hp
  have hQx : ORDERS_2.le L (WAYBEL_9.netInf Q) x := h.2 p hp hpg
  apply hP.2.1 _ _ _ (inf_spec hP hC _).1 (inf_spec hP hC _).1 hx _ hQx
  apply (inf_spec hP hC _).2.2 _ (inf_spec hP hC _).1
  intro y hy hyQ
  obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 Q.mapping_fn.1.1.2).mp hyQ
  have hjN : j ∈ N.carrier := (FUNCT_2.functionOf_dom_eq Q.mapping_fn hL) ▸ hj
  have he : FUNCT_1.apply Q.mapping j = FUNCT_1.apply M.mapping (G j) := by
    change FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp g f) N.mapping) j = _
    rw [RELAT_1.th36, ← hmap]
    rw [FUNCT_1.th13 hg.1.1.2 M.mapping_fn.1.1.2
      ((FUNCT_2.functionOf_dom_eq hg hM.2.2).symm ▸ hjN)]
    rw [show FUNCT_1.apply g j = G j from lam_apply hjN]
  rw [he]
  exact (inf_spec hP hC _).2.1 _ (FUNCT_2.th5 M.mapping_fn hL (hG j hjN).1)
    ((tail_mem hL).mpr ⟨G j, (hG j hjN).1, (hG j hjN).2.1, rfl⟩)

private theorem net_encode_eq {L : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr L}
    (h : YELLOW_6.encodeNetStr N = YELLOW_6.encodeNetStr M) : N = M := by
  rcases YELLOW_6.encodeNetStr_inj h with ⟨hcar, hrel, hmap⟩
  rcases N with ⟨⟨⟨c1⟩, r1, _⟩, m1, _⟩
  rcases M with ⟨⟨⟨c2⟩, r2, _⟩, m2, _⟩
  simp only at hcar hrel hmap
  subst hcar; subst hrel; subst hmap
  rfl

/-- WAYBEL28:def 3 — convergence of a net and all its subnets in the liminf sense. -/
noncomputable def limInfConvergence (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (YELLOW_6.NetUniv L.toOneSorted) L.carrier)
    (fun z => ∃ N : WAYBEL_0.NetStr L.toOneSorted, ∃ x,
      z = TARSKI.pair (YELLOW_6.encodeNetStr N) x ∧
      ∀ M, YELLOW_6.isSubnet M N → x = WAYBEL11.limInf (R := L) M)

theorem limInfConvergence_isConvergenceClass (L : ORDERS_2.RelStr.{u}) :
    YELLOW_6.isConvergenceClass L.toOneSorted (limInfConvergence L) :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem def3 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) :
    TARSKI.pair (YELLOW_6.encodeNetStr N) x ∈ limInfConvergence L ↔
      YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted ∧
      ∀ M, YELLOW_6.isSubnet M N → x = WAYBEL11.limInf (R := L) M := by
  unfold limInfConvergence
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hm, N', x', he, h⟩
    obtain ⟨hN, rfl⟩ := XTUPLE_0.th1 he
    have := net_encode_eq hN
    subst N'
    exact ⟨(ZFMISC_1.th87.mp hm).1, h⟩
  · rintro ⟨hN, h⟩
    exact ⟨ZFMISC_1.th87.mpr ⟨hN, hx⟩, N, x, rfl, h⟩

theorem th15 {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N) (hx : x ∈ L.carrier)
    (hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L.toOneSorted) :
    TARSKI.pair (YELLOW_6.encodeNetStr N) x ∈ limInfConvergence L ↔
      ∀ M, YELLOW_6.isSubnet M N →
        YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted →
        x = WAYBEL11.limInf (R := L) M := by
  rw [def3 hx]
  constructor
  · intro h M hM _
    exact h.2 M hM
  · intro h
    exact ⟨hNU, th14 hP hC hN (th13 hEx hC hN hNU (th3 hP hC hN hNU h))⟩

theorem th16 {L : ORDERS_2.RelStr.{u}} {N M : WAYBEL_0.NetStr L.toOneSorted}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hN : YELLOW_6.isConstantNet N) (hMN : YELLOW_6.isSubnet M N) :
    YELLOW_6.isConstantNet M ∧ YELLOW_6.theValueOf N = YELLOW_6.theValueOf M := by
  obtain ⟨hM, hNn, f, hf, hmap, _⟩ := hMN
  have hMd := FUNCT_2.functionOf_dom_eq M.mapping_fn hL
  have hNd := FUNCT_2.functionOf_dom_eq N.mapping_fn hL
  have hval : ∀ i, i ∈ RELAT_1.dom M.mapping →
      FUNCT_1.apply M.mapping i = FUNCT_1.apply N.mapping (FUNCT_1.apply f i) ∧
      FUNCT_1.apply f i ∈ RELAT_1.dom N.mapping := by
    intro i hi
    have hiM : i ∈ M.carrier := hMd ▸ hi
    constructor
    · rw [hmap]
      exact FUNCT_1.th13 hf.1.1.2 N.mapping_fn.1.1.2
        ((FUNCT_2.functionOf_dom_eq hf hNn.2.2).symm ▸ hiM)
    · rw [hNd]
      exact FUNCT_2.th5 hf hNn.2.2 hiM
  have hMc : YELLOW_6.isConstantNet M := by
    intro i j hi hj
    rw [(hval i hi).1, (hval j hj).1]
    exact hN _ _ (hval i hi).2 (hval j hj).2
  refine ⟨hMc, ?_⟩
  obtain ⟨i, hi⟩ := XBOOLE_0.th7 hM.2.2
  have hiM : i ∈ RELAT_1.dom M.mapping := hMd.symm ▸ hi
  obtain ⟨a, ha, hNa⟩ := FUNCT_1.the_value_of_spec (f := N.mapping) (hNd.symm ▸ hNn.2.2)
  obtain ⟨b, hb, hMb⟩ := FUNCT_1.the_value_of_spec (f := M.mapping) (mem_ne hiM)
  change FUNCT_1.the_value_of N.mapping = FUNCT_1.the_value_of M.mapping
  rw [hNa, hMb, hN a _ ha (hval i hiM).2, ← (hval i hiM).1]
  exact hMc i b hiM hb

/-- WAYBEL28:def 4 — the topology induced by liminf convergence. -/
noncomputable def xi (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  (YELLOW_6.ConvergenceSpace L.toOneSorted (limInfConvergence L)).topology

theorem def4 (L : ORDERS_2.RelStr.{u}) :
    xi L = (YELLOW_6.ConvergenceSpace L.toOneSorted (limInfConvergence L)).topology ∧
      xi L ⊆ ZFMISC_1.bool L.carrier :=
  ⟨rfl, fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1⟩

theorem th17 {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    YELLOW_6.isConstants L.toOneSorted (limInfConvergence L) := by
  intro N hN hc hNU
  have hL := complete_nonempty hC
  have hv : YELLOW_6.theValueOf N ∈ L.carrier :=
    (WAYBEL11.th23 hL hP hC hN hc).symm ▸ lim_mem N hP hC
  apply (def3 hv).mpr
  refine ⟨hNU, ?_⟩
  intro M hM
  obtain ⟨hMc, he⟩ := th16 hL hc hM
  exact he.trans (WAYBEL11.th23 hL hP hC hM.1 hMc)

theorem th18 (L : ORDERS_2.RelStr.{u}) :
    YELLOW_6.isSubnets L.toOneSorted (limInfConvergence L) := by
  intro N Y hYN hYU p hp hNp
  apply (def3 hp).mpr
  exact ⟨hYU, fun M hM => ((def3 hp).mp hNp).2 M (YELLOW_6.th15 hM hYN)⟩

theorem th20 {L : ORDERS_2.RelStr.{u}} {N x : TarskiSet.{u}}
    (h : TARSKI.pair N x ∈ limInfConvergence L) :
    N ∈ YELLOW_6.NetUniv L.toOneSorted :=
  (ZFMISC_1.th87.mp (limInfConvergence_isConvergenceClass L _ h)).1

theorem th21 {L : STRUCT_0.OneSorted.{u}} {C1 C2 : TarskiSet.{u}} (h : C1 ⊆ C2) :
    (YELLOW_6.ConvergenceSpace L C2).topology ⊆ (YELLOW_6.ConvergenceSpace L C1).topology := by
  intro A hA
  obtain ⟨hAb, hAc⟩ := (AXIOMS.sep_iff _ _ _).mp hA
  exact (AXIOMS.sep_iff _ _ _).mpr
    ⟨hAb, fun p hp N hN hNp => hAc p hp N hN (h _ hNp)⟩

theorem th22 {L : ORDERS_2.RelStr.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hR : ORDERS_2.isReflexive L) :
    limInfConvergence L ⊆ WAYBEL11.ScottConvergence L := by
  intro z hz
  obtain ⟨hm, N, x, rfl, h⟩ := (AXIOMS.sep_iff _ _ _).mp hz
  obtain ⟨hNU, hx⟩ := ZFMISC_1.th87.mp hm
  obtain ⟨M, hM, he, _⟩ := ((AXIOMS.sep_iff _ _ _).mp hNU).2
  have hMN := net_encode_eq he
  subst M
  apply (WAYBEL11.def8 hx).mpr
  refine ⟨hNU, ?_⟩
  change ORDERS_2.le L x (WAYBEL11.limInf N)
  rw [h N (YELLOW_6.th14 hL hM)]
  exact hR _ (h N (YELLOW_6.th14 hL hM) ▸ hx)

theorem th19 {L : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) :
    YELLOW_6.isDivergence L.toOneSorted (limInfConvergence L) := by
  classical
  have hP := hL.2.2
  have hLn := complete_nonempty hC
  intro N hN x hx hNU hnot
  by_cases he : x = WAYBEL11.limInf N
  · have hbad : ¬ ∀ M, YELLOW_6.isSubnet M N →
        YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted →
        ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) x := by
      intro hall
      apply hnot
      exact (def3 hx).mpr ⟨hNU, th14 hP hC hN (th13 hEx hC hN hNU ⟨he, hall⟩)⟩
    obtain ⟨M, hM⟩ := Classical.not_forall.mp hbad
    have hMN : YELLOW_6.isSubnet M N := Classical.byContradiction (fun hn => hM (fun h => False.elim (hn h)))
    have hMU : YELLOW_6.encodeNetStr M ∈ YELLOW_6.NetUniv L.toOneSorted :=
      Classical.byContradiction (fun hn => hM (fun _ h => False.elim (hn h)))
    have hMx : ¬ ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) x :=
      fun h => hM (fun _ _ => h)
    refine ⟨M, hMN, hMU, ?_⟩
    rintro ⟨Z, hZM, hZ⟩
    have hzx := ((def3 hx).mp hZ).2 Z (YELLOW_6.th14 hLn hZM.1)
    have h1 := th1 hP hC hMN.1
    have h2 := subnet_lim_le hP hC hZM
    apply hMx
    rw [hzx]
    exact hP.2.1 _ _ _ (inf_spec hP hC _).1 (lim_mem M hP hC) (lim_mem Z hP hC) h1 h2
  · by_cases hle : ORDERS_2.le L x (WAYBEL11.limInf N)
    · refine ⟨N, YELLOW_6.th14 hLn hN, hNU, ?_⟩
      rintro ⟨Z, hZN, hZ⟩
      have hzx := ((def3 hx).mp hZ).2 Z (YELLOW_6.th14 hLn hZN.1)
      have h2 := subnet_lim_le hP hC hZN
      rw [← hzx] at h2
      exact he (hP.2.2 _ _ hx (lim_mem N hP hC) hle h2)
    · have hdiv := (WAYBEL11.ScottConvergence_isTopological hEx hLn hL hC hcont).2.2.1
      have hns : TARSKI.pair (YELLOW_6.encodeNetStr N) x ∉ WAYBEL11.ScottConvergence L :=
        fun h => hle ((WAYBEL11.def8 hx).mp h).2
      obtain ⟨M, hMN, hMU, hno⟩ := hdiv N hN x hx hNU hns
      refine ⟨M, hMN, hMU, ?_⟩
      rintro ⟨Z, hZM, hZ⟩
      exact hno ⟨Z, hZM, th22 hLn hP.1 _ hZ⟩

theorem th23 {X Y : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf Y))
    (hXY : X ⊆ Y) : X ∈ YELLOW_6.theUniverseOf Y := by
  have h := (CLASSES1.def4 hEx).1
  exact h.2.1 _ _ h.1 (fun z hz => CLASSES1.th52 Y z (hXY z hz))

private theorem subset_net {L : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (ht : ORDERS_2.isTransitive L) (hr : ORDERS_2.isReflexive L)
    (hD : D ⊆ L.carrier) (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected L D) :
    WAYBEL_0.isNet (WAYBEL17.NetStrSubset hD) := by
  have hc := WAYBEL17.NetStrSubset_clusters hr hD hDn hDd
  exact ⟨WAYBEL17.NetStrSubset_transitive ht hD, hc.2.1, hc.1⟩

theorem th24 {L : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (ht : ORDERS_2.isTransitive L) (hr : ORDERS_2.isReflexive L)
    (hD : D ⊆ L.carrier) (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected L D) :
    YELLOW_6.encodeNetStr (WAYBEL17.NetStrSubset hD) ∈ YELLOW_6.NetUniv L.toOneSorted :=
  (YELLOW_6.def11 hEx).mpr
    ⟨WAYBEL17.NetStrSubset hD, subset_net ht hr hD hDn hDd, rfl, th23 hEx hD⟩

theorem th25 {L : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hD : D ⊆ L.carrier) (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected L D) :
    ∀ M, YELLOW_6.isSubnet M (WAYBEL17.NetStrSubset hD) →
      WAYBEL11.limInf M = YELLOW_0.sup D L := by
  have hL := complete_nonempty hC
  have hN := subset_net hP.2.1 hP.1 hD hDn hDd
  have hu : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun X _ _ _ => (YELLOW_0.th17 hC hP.2.2 X).1
  have hs := sup_spec hP hC D
  have hlim := WAYBEL17.th10 hP hu hL hD hDn hDd
  have hbound : ∀ M, YELLOW_6.isSubnet M (WAYBEL17.NetStrSubset hD) →
      ORDERS_2.le L (WAYBEL_9.netInf (L := L) M) (YELLOW_0.sup D L) := by
    intro M hM
    obtain ⟨hMn, _, f, hf, hmap, _⟩ := hM
    obtain ⟨i, hi⟩ := XBOOLE_0.th7 hMn.2.2
    have hfi : FUNCT_1.apply f i ∈ D := FUNCT_2.th5 hf hDn hi
    have he : FUNCT_1.apply M.mapping i = FUNCT_1.apply f i := by
      rw [hmap, FUNCT_1.th13 hf.1.1.2 (WAYBEL17.NetStrSubset hD).mapping_fn.1.1.2
        ((FUNCT_2.functionOf_dom_eq hf hDn).symm ▸ hi)]
      exact WAYBEL17.NetStrSubset_apply hD hfi
    have hmi := FUNCT_2.th5 M.mapping_fn hL hi
    apply hP.2.1 _ _ _ (inf_spec hP hC _).1 hmi hs.1
    · apply (inf_spec hP hC _).2.1 _ hmi
      exact (FUNCT_1.def3 M.mapping_fn.1.1.2).mpr
        ⟨i, (FUNCT_2.functionOf_dom_eq M.mapping_fn hL).symm ▸ hi, rfl⟩
    · rw [he]
      exact hs.2.1 _ (hD _ hfi) hfi
  have h14 := th14 hP hC hN (x := YELLOW_0.sup D L)
    ⟨hlim.symm, fun p hp hpg => hbound _ (th12 hL _ hN p hp hpg)⟩
  exact fun M hM => (h14 M hM).symm

theorem th26 {L : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hD : D ⊆ L.carrier) (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected L D) :
    TARSKI.pair (YELLOW_6.encodeNetStr (WAYBEL17.NetStrSubset hD)) (YELLOW_0.sup D L)
      ∈ limInfConvergence L :=
  (def3 (sup_spec hP hC D).1).mpr
    ⟨th24 hEx hP.2.1 hP.1 hD hDn hDd,
      fun M hM => (th25 hP hC hD hDn hDd M hM).symm⟩

theorem th27 {L : ORDERS_2.RelStr.{u}} {U : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hU : U ∈ xi L) : WAYBEL11.hasPropertyS L U := by
  intro D hD hDn hDd hsup
  have h := ((AXIOMS.sep_iff _ _ _).mp hU).2
  obtain ⟨y, hy, hev⟩ := h _ hsup (WAYBEL17.NetStrSubset hD)
    (subset_net hP.2.1 hP.1 hD hDn hDd) (th26 hEx hP hC hD hDn hDd)
  refine ⟨y, hy, ?_⟩
  intro x hx hyx
  have := hev x hx ((WAYBEL17.NetStrSubset_le_iff hD hy hx).mpr hyx)
  change WAYBEL_0.netApply (WAYBEL17.NetStrSubset hD) x ∈ U at this
  rwa [WAYBEL17.NetStrSubset_apply hD hx] at this

theorem th28 {L : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hr : ORDERS_2.isReflexive L)
    (hA : A ∈ WAYBEL11.sigma L) : A ∈ xi L :=
  th21 (th22 hL hr) A hA

theorem th29 {L : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hA : A ⊆ L.carrier) (hAu : WAYBEL_0.isUpper L A)
    (hAx : A ∈ xi L) : A ∈ WAYBEL11.sigma L := by
  apply (WAYBEL11.th31 hEx (complete_nonempty hC) hP hC hA).mpr
  refine ⟨?_, hAu⟩
  intro D hD hDn hDd hs
  obtain ⟨y, hy, hyA⟩ := th27 hEx hP hC hAx D hD hDn hDd hs
  exact (XBOOLE_0.th3 D A).mpr ⟨y, hy, hyA y hy (hP.1 y (hD y hy))⟩

theorem th30 {L : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (_hA : A ⊆ L.carrier) (hAl : WAYBEL_0.isLower L A) :
    PRE_TOPC.compl L.toOneSorted A ∈ xi L ↔ WAYBEL11.isClosedUnderDirectedSups L A := by
  let B := PRE_TOPC.compl L.toOneSorted A
  have hB : ∀ x, x ∈ B ↔ x ∈ L.carrier ∧ x ∉ A := XBOOLE_0.sdiffSet_spec _ _
  have hBs : B ⊆ L.carrier := fun x hx => ((hB x).mp hx).1
  have hBu : WAYBEL_0.isUpper L B := by
    intro x y hx hy hxB hxy
    refine (hB y).mpr ⟨hy, ?_⟩
    intro hyA
    exact ((hB x).mp hxB).2 (hAl y x hy hx hyA hxy)
  constructor
  · intro hBx D hD hDn hDd hDA
    apply Classical.byContradiction
    intro hn
    have hsB : YELLOW_0.sup D L ∈ B := (hB _).mpr ⟨(sup_spec hP hC D).1, hn⟩
    have hsig := th29 hEx hP hC hBs hBu hBx
    have hi := ((WAYBEL11.th31 hEx (complete_nonempty hC) hP hC hBs).mp hsig).1
    obtain ⟨z, hzD, hzB⟩ := (XBOOLE_0.th3 D B).mp (hi D hD hDn hDd hsB)
    exact ((hB z).mp hzB).2 (hDA z hzD)
  · intro hc
    apply th28 (complete_nonempty hC) hP.1
    apply (WAYBEL11.th31 hEx (complete_nonempty hC) hP hC hBs).mpr
    refine ⟨?_, hBu⟩
    intro D hD hDn hDd hs
    apply Classical.byContradiction
    intro hn
    have hDA : D ⊆ A := by
      intro z hz
      apply Classical.byContradiction
      intro hzA
      exact hn ((XBOOLE_0.th3 D B).mpr ⟨z, hz, (hB z).mpr ⟨hD z hz, hzA⟩⟩)
    exact ((hB _).mp hs).2 (hc D hD hDn hDd hDA)

end WAYBEL28
