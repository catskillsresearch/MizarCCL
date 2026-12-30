module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.PARTFUN1
public import MizarCCL.CLASSES2
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1
public import MizarCCL.CAT_2
public import MizarCCL.OPPCAT_1

/-!
# MizarCCL.ENS_1 — Category Ens

Formalization of Mizar MML article ENS_1 (Czeslaw Bylinski, 1991):
mappings Funcs(V), Maps(V), Maps(A, B), id$ A, m2 * m1, category Ens(V),
initial/terminal objects, monic/epi characterizations, full subcategories,
and covariant/contravariant/bi-hom functors hom?-(V, a), hom-?(V, a), hom??(V, C)
(all 26 active definitions, 6 registrations, and all 65 active theorems th1..th20, th22..th66;
def12 and th21 canceled in MML).
-/

@[expose] public section

namespace ENS_1

attribute [local instance] Classical.propDecidable

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)

private theorem fn_dom_of {f A B : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) : RELAT_1.dom f = A := by
  by_cases hB : B = (∅ : TarskiSet.{u})
  · have hA : A = (∅ : TarskiSet.{u}) := hBA hB
    rw [hA]
    apply TARSKI.extensionality; intro x
    exact ⟨fun hx => by
      rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hy⟩
      have hp := (ZFMISC_1.th87).mp (hf.1.2 _ hy)
      rw [hB] at hp; exact False.elim ((XBOOLE_0.empty_iff y).mp hp.2),
      fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  · exact hf.2.1 hB

private theorem fn_apply_mem {f A B x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hd : x ∈ RELAT_1.dom f := (fn_dom_of hf hBA).symm ▸ hx
  have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (@FUNCT_1.def2 f x).1 hd
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hp)).2

private theorem fn_isFunctionOf_of {f A B : TarskiSet.{u}} (hfn : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = A) (hrng : RELAT_1.rng f ⊆ B) : FUNCT_2.isFunctionOf f A B :=
  FUNCT_2.functionOf_of hfn hdom hrng

private theorem id_isFunctionOf (A : TarskiSet.{u}) : FUNCT_2.isFunctionOf (RELAT_1.id A) A A :=
  fn_isFunctionOf_of (FUNCT_1.id_isFunction A) (@RELAT_1.th45 A).1 (by rw [(@RELAT_1.th45 A).2])

private theorem comp_isFunctionOf {f g A B C : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u}))
    (hCB : C = (∅ : TarskiSet.{u}) → B = (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hf.1.1.2, fn_dom_of hf hBA, fn_dom_of hg hCB]
    exact ⟨fun h => h.1, fun hx => ⟨hx, fn_apply_mem hf hBA hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := by
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    rcases (RELAT_1.def8 f g x y).mp hxy with ⟨z, _, hzy⟩
    exact ((ZFMISC_1.th87).mp (hg.1.2 _ hzy)).2
  exact fn_isFunctionOf_of hfn hdom hrng

theorem mkFn_isFunctionOf {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, x ∈ A → F x ∈ B) :
    ∃ f, FUNCT_2.isFunctionOf f A B ∧ ∀ x, x ∈ A → FUNCT_1.apply f x = F x := by
  rcases FUNCT_1.sch_Lambda A F with ⟨f, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng f ⊆ B := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨x, hx, rfl⟩
    rw [hdom] at hx
    rw [happ x hx]; exact hF x hx
  exact ⟨f, fn_isFunctionOf_of hfn hdom hrng, happ⟩

-- ============================================================================
-- Mappings: Funcs(V), Maps(V), Maps(A, B), id$ A, m2 * m1 (Def1 - Def8, Th1 - Th20)
-- ============================================================================

/-- Mizar ENS_1:def 1: Funcs(V) = union { Funcs(A, B) | A, B ∈ V }. -/
noncomputable def FuncsV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union V) (TARSKI.union V)))
    (fun f => ∃ A B, A ∈ V ∧ B ∈ V ∧ (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧
      FUNCT_2.isFunctionOf f A B)

/-- Mizar ENS_1:1: f ∈ Funcs(V) ↔ ∃ A B ∈ V, (B = ∅ → A = ∅) ∧ f : A → B. -/
theorem th1 {V f : TarskiSet.{u}} :
    f ∈ FuncsV V ↔ ∃ A B, A ∈ V ∧ B ∈ V ∧ (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧
      FUNCT_2.isFunctionOf f A B := by
  unfold FuncsV; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨A, B, hAV, hBV, hBA, hf⟩
    refine ⟨(ZFMISC_1.def1 _ f).mpr ?_, A, B, hAV, hBV, hBA, hf⟩
    intro p hp
    rcases hf.1.1.1 p hp with ⟨x, y, rfl⟩
    rcases (ZFMISC_1.th87).mp (hf.1.2 _ hp) with ⟨hxA, hyB⟩
    exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def4 V x).mpr ⟨A, hxA, hAV⟩, (TARSKI.def4 V y).mpr ⟨B, hyB, hBV⟩⟩

/-- Registration 1: Funcs(V) is functional and non-empty (for V ≠ ∅). -/
theorem FuncsV_isFunctional (V : TarskiSet.{u}) : FUNCT_1.isFunctional (FuncsV V) := by
  intro f hf
  rcases th1.mp hf with ⟨_, _, _, _, _, hfn⟩
  exact hfn.1.1

theorem FuncsV_nonempty {V : TarskiSet.{u}} (hV : V ≠ (∅ : TarskiSet.{u})) :
    FuncsV V ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hV with ⟨A, hA⟩
  exact ne_empty_of_mem (th1.mpr ⟨A, A, hA, hA, id, id_isFunctionOf A⟩)

/-- Mizar ENS_1:2: Funcs(A, B) ⊆ Funcs(V) for A, B ∈ V. -/
theorem th2 {V A B : TarskiSet.{u}} (hA : A ∈ V) (hB : B ∈ V) :
    FUNCT_2.Funcs A B ⊆ FuncsV V := by
  intro f hf
  rcases (FUNCT_2.def2 A B f).mp hf with ⟨g, hfn, rfl, hdom, hrng⟩
  have hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u}) := by
    intro hB0; apply TARSKI.extensionality; intro x
    exact ⟨fun hx => by
      have hy : FUNCT_1.apply f x ∈ B := hrng _ ((FUNCT_1.def3 hfn.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)
      rw [hB0] at hy; exact False.elim ((XBOOLE_0.empty_iff _).mp hy), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  exact th1.mpr ⟨A, B, hA, hB, hBA, fn_isFunctionOf_of hfn hdom hrng⟩

/-- Mizar ENS_1:3: W ⊆ V → Funcs(W) ⊆ Funcs(V). -/
theorem th3 {V W : TarskiSet.{u}} (hW : W ⊆ V) : FuncsV W ⊆ FuncsV V := by
  intro f hf
  rcases th1.mp hf with ⟨A, B, hAW, hBW, hBA, hfn⟩
  exact th1.mpr ⟨A, B, hW A hAW, hW B hBW, hBA, hfn⟩

/-- Mizar ENS_1:def 2: Maps(V) = { [[A, B], f] | A, B ∈ V, (B = ∅ → A = ∅), f : A → B }. -/
noncomputable def MapsV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product V V) (FuncsV V))
    (fun m => ∃ A B f, A ∈ V ∧ B ∈ V ∧ (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧
      FUNCT_2.isFunctionOf f A B ∧ m = TARSKI.pair (TARSKI.pair A B) f)

theorem mem_MapsV_iff {V m : TarskiSet.{u}} :
    m ∈ MapsV V ↔ ∃ A B f, A ∈ V ∧ B ∈ V ∧ (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧
      FUNCT_2.isFunctionOf f A B ∧ m = TARSKI.pair (TARSKI.pair A B) f := by
  unfold MapsV; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨A, B, f, hAV, hBV, hBA, hf, rfl⟩
    exact ⟨(ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hAV, hBV⟩, th1.mpr ⟨A, B, hAV, hBV, hBA, hf⟩⟩,
           A, B, f, hAV, hBV, hBA, hf, rfl⟩

/-- Registration 2: Maps(V) is non-empty when V ≠ ∅. -/
theorem MapsV_nonempty {V : TarskiSet.{u}} (hV : V ≠ (∅ : TarskiSet.{u})) :
    MapsV V ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hV with ⟨A, hA⟩
  exact ne_empty_of_mem (mem_MapsV_iff.mpr ⟨A, A, RELAT_1.id A, hA, hA, id, id_isFunctionOf A, rfl⟩)

/-- Mizar ENS_1:4: every m ∈ Maps(V) has the form [[A, B], f] with f : A → B. -/
theorem th4 {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    ∃ f A B, A ∈ V ∧ B ∈ V ∧ m = TARSKI.pair (TARSKI.pair A B) f ∧
      (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧ FUNCT_2.isFunctionOf f A B := by
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, hA, hB, hBA, hf, rfl⟩
  exact ⟨f, A, B, hA, hB, rfl, hBA, hf⟩

/-- Mizar ENS_1:5: [[A, B], f] ∈ Maps(V). -/
theorem th5 {V A B f : TarskiSet.{u}} (hA : A ∈ V) (hB : B ∈ V)
    (hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f A B) :
    TARSKI.pair (TARSKI.pair A B) f ∈ MapsV V :=
  mem_MapsV_iff.mpr ⟨A, B, f, hA, hB, hBA, hf, rfl⟩

/-- Mizar ENS_1:6: Maps(V) ⊆ [:[:V, V:], Funcs(V):]. -/
theorem th6 (V : TarskiSet.{u}) :
    MapsV V ⊆ ZFMISC_1.product (ZFMISC_1.product V V) (FuncsV V) :=
  fun m hm => ((AXIOMS.sep_iff _ _ m).mp hm).1

/-- Mizar ENS_1:7: W ⊆ V → Maps(W) ⊆ Maps(V). -/
theorem th7 {V W : TarskiSet.{u}} (hW : W ⊆ V) : MapsV W ⊆ MapsV V := by
  intro m hm
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, hA, hB, hBA, hf, rfl⟩
  exact mem_MapsV_iff.mpr ⟨A, B, f, hW A hA, hW B hB, hBA, hf, rfl⟩

/-- Registration 3: m`2 is a Function for m ∈ Maps(V). -/
theorem mapFun_isFunction {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    FUNCT_1.isFunction (XTUPLE_0.snd m) := by
  rcases mem_MapsV_iff.mp hm with ⟨_, _, f, _, _, _, hf, rfl⟩
  rw [XTUPLE_0.snd_pair]; exact hf.1.1

/-- Mizar ENS_1:def 3: dom m = m`1`1. -/
noncomputable def mapDom (m : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.fst (XTUPLE_0.fst m)

/-- Mizar ENS_1:def 4: cod m = m`1`2. -/
noncomputable def mapCod (m : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.snd (XTUPLE_0.fst m)

theorem mapDom_mem {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) : mapDom m ∈ V := by
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, hA, _, _, _, rfl⟩
  unfold mapDom; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]; exact hA

theorem mapCod_mem {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) : mapCod m ∈ V := by
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, _, hB, _, _, rfl⟩
  unfold mapCod; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hB

/-- Mizar ENS_1:8: m = [[dom m, cod m], m`2]. -/
theorem th8 {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    m = TARSKI.pair (TARSKI.pair (mapDom m) (mapCod m)) (XTUPLE_0.snd m) := by
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, _, _, _, _, rfl⟩
  unfold mapDom mapCod
  rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

/-- Mizar ENS_1:9: (cod m ≠ ∅ ∨ dom m = ∅) ∧ m`2 is Function of dom m, cod m. -/
theorem th9 {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    (mapCod m ≠ (∅ : TarskiSet.{u}) ∨ mapDom m = (∅ : TarskiSet.{u})) ∧
      FUNCT_2.isFunctionOf (XTUPLE_0.snd m) (mapDom m) (mapCod m) := by
  rcases mem_MapsV_iff.mp hm with ⟨A, B, f, _, _, hBA, hf, rfl⟩
  unfold mapDom mapCod
  rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
  refine ⟨?_, hf⟩
  by_cases hB : B = (∅ : TarskiSet.{u})
  · exact Or.inr (hBA hB)
  · exact Or.inl hB

/-- Mizar ENS_1:10: [[A, B], f] ∈ Maps(V) → (B = ∅ → A = ∅) ∧ f is Function of A, B. -/
theorem th10 {V A B f : TarskiSet.{u}} (hm : TARSKI.pair (TARSKI.pair A B) f ∈ MapsV V) :
    (B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u})) ∧ FUNCT_2.isFunctionOf f A B := by
  rcases th9 hm with ⟨h1, h2⟩
  unfold mapDom mapCod at h1 h2
  rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
  rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at h2
  exact ⟨fun hB0 => h1.elim (fun hne => False.elim (hne hB0)) id, h2⟩

/-- Mizar ENS_1:def 5: id$ A = [[A, A], id A]. -/
noncomputable def idMap (A : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair A A) (RELAT_1.id A)

theorem idMap_mem {V A : TarskiSet.{u}} (hA : A ∈ V) : idMap A ∈ MapsV V :=
  th5 hA hA id (id_isFunctionOf A)

/-- Mizar ENS_1:11: (id$ A)`2 = id A ∧ dom (id$ A) = A ∧ cod (id$ A) = A. -/
theorem th11 (A : TarskiSet.{u}) :
    XTUPLE_0.snd (idMap A) = RELAT_1.id A ∧ mapDom (idMap A) = A ∧ mapCod (idMap A) = A := by
  unfold idMap mapDom mapCod
  rw [XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨rfl, rfl, rfl⟩

/-- Mizar ENS_1:def 6: m2 * m1 = [[dom m1, cod m2], m2`2 * m1`2] (when cod m1 = dom m2). -/
noncomputable def compMap (m2 m1 : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (mapDom m1) (mapCod m2)) (RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2))

theorem compMap_mem {V m1 m2 : TarskiSet.{u}} (h1 : m1 ∈ MapsV V) (h2 : m2 ∈ MapsV V)
    (hcd : mapCod m1 = mapDom m2) : compMap m2 m1 ∈ MapsV V := by
  rcases th9 h1 with ⟨hc1, hf1⟩
  rcases th9 h2 with ⟨hc2, hf2⟩
  have hBA : mapCod m1 = (∅ : TarskiSet.{u}) → mapDom m1 = (∅ : TarskiSet.{u}) :=
    fun h0 => hc1.elim (fun h => False.elim (h h0)) id
  have hCB : mapCod m2 = (∅ : TarskiSet.{u}) → mapDom m2 = (∅ : TarskiSet.{u}) :=
    fun h0 => hc2.elim (fun h => False.elim (h h0)) id
  rw [hcd] at hf1 hBA
  exact th5 (mapDom_mem h1) (mapCod_mem h2) (fun h0 => hBA (hCB h0))
    (comp_isFunctionOf hf1 hf2 hBA hCB)

/-- Mizar ENS_1:12: dom m2 = cod m1 → (m2 * m1)`2 = m2`2 * m1`2 ∧ dom(m2*m1) = dom m1 ∧ cod(m2*m1) = cod m2. -/
theorem th12 (m1 m2 : TarskiSet.{u}) :
    XTUPLE_0.snd (compMap m2 m1) = RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2) ∧
      mapDom (compMap m2 m1) = mapDom m1 ∧ mapCod (compMap m2 m1) = mapCod m2 := by
  unfold compMap mapDom mapCod
  rw [XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨rfl, rfl, rfl⟩

/-- Mizar ENS_1:13: associativity m3 * (m2 * m1) = (m3 * m2) * m1. -/
theorem th13 (m1 m2 m3 : TarskiSet.{u}) :
    compMap m3 (compMap m2 m1) = compMap (compMap m3 m2) m1 := by
  unfold compMap mapDom mapCod
  rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair,
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  congr 1
  exact @RELAT_1.th36 (XTUPLE_0.snd m1) (XTUPLE_0.snd m2) (XTUPLE_0.snd m3)

/-- Mizar ENS_1:14: m * (id$ dom m) = m ∧ (id$ cod m) * m = m. -/
theorem th14 {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    compMap m (idMap (mapDom m)) = m ∧ compMap (idMap (mapCod m)) m = m := by
  rcases th9 hm with ⟨hc, hf⟩
  have hBA : mapCod m = (∅ : TarskiSet.{u}) → mapDom m = (∅ : TarskiSet.{u}) :=
    fun h0 => hc.elim (fun h => False.elim (h h0)) id
  have hdom : RELAT_1.dom (XTUPLE_0.snd m) = mapDom m := fn_dom_of hf hBA
  have hrng : RELAT_1.rng (XTUPLE_0.snd m) ⊆ mapCod m := by
    intro y hy; rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hf.1.2 _ hxy)).2
  constructor
  · unfold compMap
    rw [(th11 (mapDom m)).1, (th11 (mapDom m)).2.1]
    have hcomp : RELAT_1.comp (RELAT_1.id (mapDom m)) (XTUPLE_0.snd m) = XTUPLE_0.snd m := by
      rw [← hdom]; exact RELAT_1.th51 hf.1.1.1 (fun _ h => h)
    rw [hcomp]; exact (th8 hm).symm
  · unfold compMap
    rw [(th11 (mapCod m)).1, (th11 (mapCod m)).2.2]
    have hcomp : RELAT_1.comp (XTUPLE_0.snd m) (RELAT_1.id (mapCod m)) = XTUPLE_0.snd m :=
      RELAT_1.th53 hf.1.1.1 hrng
    rw [hcomp]; exact (th8 hm).symm

/-- Mizar ENS_1:def 7: Maps(A, B) = { [[A, B], f] | f ∈ Funcs(A, B) }. -/
noncomputable def MapsAB (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (TARSKI.singleton (TARSKI.pair A B)) (FUNCT_2.Funcs A B))
    (fun m => ∃ f, f ∈ FUNCT_2.Funcs A B ∧ m = TARSKI.pair (TARSKI.pair A B) f)

/-- Mizar ENS_1:15: f : A → B ∧ (B = ∅ → A = ∅) → [[A, B], f] ∈ Maps(A, B). -/
theorem th15 {A B f : TarskiSet.{u}} (hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) :
    TARSKI.pair (TARSKI.pair A B) f ∈ MapsAB A B := by
  have hrng : RELAT_1.rng f ⊆ B := by
    intro y hy; rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hf.1.2 _ hxy)).2
  have hfF : f ∈ FUNCT_2.Funcs A B := (FUNCT_2.def2 A B f).mpr ⟨f, hf.1.1, rfl, fn_dom_of hf hBA, hrng⟩
  unfold MapsAB; rw [AXIOMS.sep_iff]
  exact ⟨(ZFMISC_1.th87).mpr ⟨(TARSKI.def1 _ _).mpr rfl, hfF⟩, f, hfF, rfl⟩

/-- Mizar ENS_1:16: m ∈ Maps(A, B) → m = [[A, B], m`2]. -/
theorem th16 {A B m : TarskiSet.{u}} (hm : m ∈ MapsAB A B) :
    m = TARSKI.pair (TARSKI.pair A B) (XTUPLE_0.snd m) := by
  rcases ((AXIOMS.sep_iff _ _ m).mp hm).2 with ⟨f, _, rfl⟩
  rw [XTUPLE_0.snd_pair]

/-- Mizar ENS_1:17: Maps(A, B) ⊆ Maps(V) for A, B ∈ V. -/
theorem th17 {V A B : TarskiSet.{u}} (hA : A ∈ V) (hB : B ∈ V) :
    MapsAB A B ⊆ MapsV V := by
  intro m hm
  rcases ((AXIOMS.sep_iff _ _ m).mp hm).2 with ⟨f, hfF, rfl⟩
  rcases th1.mp (th2 hA hB f hfF) with ⟨_, _, _, _, _, _⟩
  rcases (FUNCT_2.def2 A B f).mp hfF with ⟨g, hfn, rfl, hdom, hrng⟩
  have hBA : B = (∅ : TarskiSet.{u}) → A = (∅ : TarskiSet.{u}) := by
    intro hB0; apply TARSKI.extensionality; intro x
    exact ⟨fun hx => by
      have hy : FUNCT_1.apply f x ∈ B := hrng _ ((FUNCT_1.def3 hfn.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)
      rw [hB0] at hy; exact False.elim ((XBOOLE_0.empty_iff _).mp hy), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  exact th5 hA hB hBA (fn_isFunctionOf_of hfn hdom hrng)

/-- Mizar ENS_1:18: Maps(V) = union { Maps(A, B) | A, B ∈ V } (elementwise characterization). -/
theorem th18 {V m : TarskiSet.{u}} :
    m ∈ MapsV V ↔ ∃ A B, A ∈ V ∧ B ∈ V ∧ m ∈ MapsAB A B := by
  constructor
  · intro hm
    rcases th4 hm with ⟨f, A, B, hA, hB, rfl, hBA, hf⟩
    exact ⟨A, B, hA, hB, th15 hBA hf⟩
  · rintro ⟨A, B, hA, hB, hm⟩
    exact th17 hA hB m hm

/-- Mizar ENS_1:19: m ∈ Maps(A, B) ↔ dom m = A ∧ cod m = B (for m ∈ Maps(V)). -/
theorem th19 {V A B m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    m ∈ MapsAB A B ↔ mapDom m = A ∧ mapCod m = B := by
  constructor
  · intro h
    rcases ((AXIOMS.sep_iff _ _ m).mp h).2 with ⟨f, _, rfl⟩
    unfold mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases th9 hm with ⟨hc, hf⟩
    have hBA : mapCod m = (∅ : TarskiSet.{u}) → mapDom m = (∅ : TarskiSet.{u}) :=
      fun h0 => hc.elim (fun h => False.elim (h h0)) id
    have h := th15 hBA hf
    rwa [← th8 hm] at h

/-- Mizar ENS_1:20: m ∈ Maps(A, B) → m`2 ∈ Funcs(A, B). -/
theorem th20 {A B m : TarskiSet.{u}} (hm : m ∈ MapsAB A B) :
    XTUPLE_0.snd m ∈ FUNCT_2.Funcs A B := by
  rcases ((AXIOMS.sep_iff _ _ m).mp hm).2 with ⟨f, hfF, rfl⟩
  rw [XTUPLE_0.snd_pair]; exact hfF

/-- Mizar ENS_1:def 8: m is surjective iff rng (m`2) = cod m. -/
def mapIsSurjective (m : TarskiSet.{u}) : Prop :=
  RELAT_1.rng (XTUPLE_0.snd m) = mapCod m

-- ============================================================================
-- Category Ens(V) (Def9 - Def17, Th22 - Th40; Def12 and Th21 canceled)
-- ============================================================================

/-- Mizar ENS_1:def 9: fDom V : Maps(V) → V, (fDom V).m = dom m. -/
noncomputable def fDom (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapDom) (fun _ hm => mapDom_mem hm))

theorem fDom_isFunctionOf (V : TarskiSet.{u}) : FUNCT_2.isFunctionOf (fDom V) (MapsV V) V :=
  (Classical.choose_spec (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapDom) (fun _ hm => mapDom_mem hm))).1

theorem fDom_apply {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) : FUNCT_1.apply (fDom V) m = mapDom m :=
  (Classical.choose_spec (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapDom) (fun _ hm => mapDom_mem hm))).2 m hm

/-- Mizar ENS_1:def 10: fCod V : Maps(V) → V, (fCod V).m = cod m. -/
noncomputable def fCod (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapCod) (fun _ hm => mapCod_mem hm))

theorem fCod_isFunctionOf (V : TarskiSet.{u}) : FUNCT_2.isFunctionOf (fCod V) (MapsV V) V :=
  (Classical.choose_spec (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapCod) (fun _ hm => mapCod_mem hm))).1

theorem fCod_apply {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) : FUNCT_1.apply (fCod V) m = mapCod m :=
  (Classical.choose_spec (mkFn_isFunctionOf (A := MapsV V) (B := V) (F := mapCod) (fun _ hm => mapCod_mem hm))).2 m hm

noncomputable def fCompDom (V : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (MapsV V) (MapsV V))
    (fun p => mapDom (XTUPLE_0.fst p) = mapCod (XTUPLE_0.snd p))

/-- Mizar ENS_1:def 11: fComp V : PartFunc of [:Maps(V), Maps(V):], Maps(V). -/
noncomputable def fComp (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (fCompDom V)
    (fun p => compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem fComp_isPartFunc (V : TarskiSet.{u}) :
    PARTFUN1.isPartFunc (fComp V) (ZFMISC_1.product (MapsV V) (MapsV V)) (MapsV V) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (fCompDom V)
    (fun p => compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  refine ⟨hspec.1, ?_⟩
  intro z hz
  rcases hspec.1.1 z hz with ⟨p, y, rfl⟩
  have hpD : p ∈ fCompDom V := hspec.2.1 ▸ (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
  have hy : y = compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p) :=
    (hspec.1.2 p y _ hz ((@FUNCT_1.def2 _ p).1 (hspec.2.1.symm ▸ hpD))).trans (hspec.2.2 p hpD)
  rcases (AXIOMS.sep_iff _ _ p).mp hpD with ⟨hpProd, hdc⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hpProd with ⟨m2, m1, hm2, hm1, rfl⟩
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hdc hy
  rw [hy]
  exact (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hm2, hm1⟩, compMap_mem hm1 hm2 hdc.symm⟩

theorem fComp_dom_iff {V m1 m2 : TarskiSet.{u}} (h1 : m1 ∈ MapsV V) (h2 : m2 ∈ MapsV V) :
    TARSKI.pair m2 m1 ∈ RELAT_1.dom (fComp V) ↔ mapDom m2 = mapCod m1 := by
  unfold fComp
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (fCompDom V)
    (fun p => compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  rw [hspec.2.1]; unfold fCompDom; rw [AXIOMS.sep_iff, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨h2, h1⟩, h⟩⟩

theorem fComp_apply {V m1 m2 : TarskiSet.{u}} (h1 : m1 ∈ MapsV V) (h2 : m2 ∈ MapsV V)
    (hdc : mapDom m2 = mapCod m1) :
    FUNCT_1.apply (fComp V) (TARSKI.pair m2 m1) = compMap m2 m1 := by
  unfold fComp
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (fCompDom V)
    (fun p => compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hp : TARSKI.pair m2 m1 ∈ fCompDom V :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨h2, h1⟩, by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hdc⟩
  rw [hspec.2.2 _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar ENS_1:def 13: Category structure Ens(V). (Def12 is canceled in MML.) -/
noncomputable def Ens (V : TarskiSet.{u}) : CAT_1.CatStr.{u} where
  carrier := V
  carrier' := MapsV V
  Source := fDom V
  source_fun := fDom_isFunctionOf V
  Target := fCod V
  target_fun := fCod_isFunctionOf V
  Comp := fComp V
  hComp := fComp_isPartFunc V

private theorem Ens_dom {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    CAT_1.dom (Ens V) m = mapDom m := by
  have hV : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (mapDom_mem hm)
  have hne : ¬ STRUCT_0.isEmpty (Ens V).toOneSorted := hV
  have hnv : ¬ STRUCT_0.isVoid (Ens V).toTwoSorted := ne_empty_of_mem hm
  rw [CAT_1.dom, GRAPH_1.def1 hnv hne]
  exact fDom_apply hm

private theorem Ens_cod {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) :
    CAT_1.cod (Ens V) m = mapCod m := by
  have hV : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (mapDom_mem hm)
  have hne : ¬ STRUCT_0.isEmpty (Ens V).toOneSorted := hV
  have hnv : ¬ STRUCT_0.isVoid (Ens V).toTwoSorted := ne_empty_of_mem hm
  rw [CAT_1.cod, GRAPH_1.def2 hnv hne]
  exact fCod_apply hm

/-- Registration 4: Ens(V) is a Category for any non-empty set V. -/
theorem Ens_isCategory {V : TarskiSet.{u}} (hV : V ≠ (∅ : TarskiSet.{u})) :
    CAT_1.isCategory (Ens V) := by
  refine ⟨hV, MapsV_nonempty hV, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    rw [Ens_dom hg, Ens_cod hf]
    exact fComp_dom_iff hf hg
  · intro f g hf hg hdc
    rw [Ens_dom hg, Ens_cod hf] at hdc
    have hgf : CAT_1.comp (Ens V) g f = compMap g f := fComp_apply hf hg hdc
    have hgfM : compMap g f ∈ MapsV V := compMap_mem hf hg hdc.symm
    rw [hgf, Ens_dom hgfM, Ens_dom hf, Ens_cod hgfM, Ens_cod hg,
        (th12 f g).2.1, (th12 f g).2.2]
    exact ⟨rfl, rfl⟩
  · intro f g h hf hg hh hhg hgf
    rw [Ens_dom hh, Ens_cod hg] at hhg
    rw [Ens_dom hg, Ens_cod hf] at hgf
    have hgfM : compMap g f ∈ MapsV V := compMap_mem hf hg hgf.symm
    have hhgM : compMap h g ∈ MapsV V := compMap_mem hg hh hhg.symm
    have h1 : CAT_1.comp (Ens V) g f = compMap g f := fComp_apply hf hg hgf
    have h2 : CAT_1.comp (Ens V) h g = compMap h g := fComp_apply hg hh hhg
    change FUNCT_1.apply (fComp V) (TARSKI.pair h (CAT_1.comp (Ens V) g f)) =
           FUNCT_1.apply (fComp V) (TARSKI.pair (CAT_1.comp (Ens V) h g) f)
    rw [h1, h2, fComp_apply hgfM hh (by rw [(th12 f g).2.2]; exact hhg),
        fComp_apply hf hhgM (by rw [(th12 g h).2.1]; exact hgf)]
    exact th13 f g h
  · intro b hb
    have hi : idMap b ∈ CAT_1.Hom (Ens V) b b :=
      CAT_1.mem_Hom.mpr ⟨idMap_mem hb, (Ens_dom (idMap_mem hb)).trans (th11 b).2.1,
        (Ens_cod (idMap_mem hb)).trans (th11 b).2.2⟩
    exact ne_empty_of_mem hi
  · intro a ha
    have hia : CAT_1.isMorphismOf (Ens V) a a (idMap a) :=
      CAT_1.mem_Hom.mpr ⟨idMap_mem ha, (Ens_dom (idMap_mem ha)).trans (th11 a).2.1,
        (Ens_cod (idMap_mem ha)).trans (th11 a).2.2⟩
    refine ⟨idMap a, hia, fun b _ => ⟨?_, ?_⟩⟩
    · intro g hg
      rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, _⟩
      rw [Ens_dom hgM] at hgDom
      have hcomp : CAT_1.comp (Ens V) g (idMap a) = compMap g (idMap a) :=
        fComp_apply (idMap_mem ha) hgM (by rw [(th11 a).2.2]; exact hgDom)
      rw [hcomp, ← hgDom]; exact (th14 hgM).1
    · intro f hf
      rcases CAT_1.mem_Hom.mp hf with ⟨hfM, _, hfCod⟩
      rw [Ens_cod hfM] at hfCod
      have hcomp : CAT_1.comp (Ens V) (idMap a) f = compMap (idMap a) f :=
        fComp_apply hfM (idMap_mem ha) (by rw [(th11 a).2.1]; exact hfCod.symm)
      rw [hcomp, ← hfCod]; exact (th14 hfM).2

-- Mizar ENS_1:21 is canceled in MML.

/-- Mizar ENS_1:22 & def 14: A ∈ V is an Object of Ens(V). -/
theorem th22 {V A : TarskiSet.{u}} (hA : A ∈ V) : A ∈ (Ens V).carrier := hA
def objOf (A : TarskiSet.{u}) : TarskiSet.{u} := A

/-- Mizar ENS_1:23 & def 15: a ∈ (Ens V).carrier is an Element of V. -/
theorem th23 {V a : TarskiSet.{u}} (ha : a ∈ (Ens V).carrier) : a ∈ V := ha
def elemOf (a : TarskiSet.{u}) : TarskiSet.{u} := a

/-- Mizar ENS_1:24 & def 16: m ∈ Maps(V) is a Morphism of Ens(V). -/
theorem th24 {V m : TarskiSet.{u}} (hm : m ∈ MapsV V) : m ∈ (Ens V).carrier' := hm
def morOf (m : TarskiSet.{u}) : TarskiSet.{u} := m

/-- Mizar ENS_1:25 & def 17: f ∈ (Ens V).carrier' is an Element of Maps(V). -/
theorem th25 {V f : TarskiSet.{u}} (hf : f ∈ (Ens V).carrier') : f ∈ MapsV V := hf
def mapOf (f : TarskiSet.{u}) : TarskiSet.{u} := f

/-- Mizar ENS_1:26: dom f = mapDom f ∧ cod f = mapCod f. -/
theorem th26 {V f : TarskiSet.{u}} (hf : f ∈ (Ens V).carrier') :
    CAT_1.dom (Ens V) f = mapDom f ∧ CAT_1.cod (Ens V) f = mapCod f :=
  ⟨Ens_dom hf, Ens_cod hf⟩

/-- Mizar ENS_1:27: Hom_{Ens(V)}(a, b) = Maps(a, b). -/
theorem th27 {V a b : TarskiSet.{u}} (ha : a ∈ V) (hb : b ∈ V) :
    CAT_1.Hom (Ens V) a b = MapsAB a b := by
  apply TARSKI.extensionality; intro m
  rw [CAT_1.mem_Hom]
  constructor
  · rintro ⟨hm, hdom, hcod⟩
    rw [th19 hm]
    exact ⟨(Ens_dom hm).symm.trans hdom, (Ens_cod hm).symm.trans hcod⟩
  · intro hm
    have hmV := th17 ha hb m hm
    rcases (th19 hmV).mp hm with ⟨hd, hc⟩
    exact ⟨hmV, (Ens_dom hmV).trans hd, (Ens_cod hmV).trans hc⟩

/-- Mizar ENS_1:28: dom g = cod f → g (*) f = compMap g f. -/
theorem th28 {V f g : TarskiSet.{u}} (hf : f ∈ (Ens V).carrier') (hg : g ∈ (Ens V).carrier')
    (hdc : CAT_1.dom (Ens V) g = CAT_1.cod (Ens V) f) :
    CAT_1.comp (Ens V) g f = compMap g f := by
  rw [(th26 hg).1, (th26 hf).2] at hdc
  exact fComp_apply hf hg hdc

/-- Mizar ENS_1:29: id_{Ens(V)} a = id$ a. -/
theorem th29 {V a : TarskiSet.{u}} (hV : V ≠ (∅ : TarskiSet.{u})) (ha : a ∈ V) :
    CAT_1.idM (Ens V) a = idMap a := by
  have hE := Ens_isCategory hV
  have hia : CAT_1.isMorphismOf (Ens V) a a (idMap a) := by
    rw [CAT_1.isMorphismOf, th27 ha ha]; exact th15 id (id_isFunctionOf a)
  refine (CAT_1.idM_unique hE.2.2.2.2.2.2 ha hia ?_).symm
  intro b _
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, _⟩
    have hdom : mapDom g = a := (Ens_dom hgM).symm.trans hgDom
    rw [th28 (idMap_mem ha) hgM (by rw [(th26 hgM).1, (th26 (idMap_mem ha)).2, (th11 a).2.2, hdom]),
        ← hdom]
    exact (th14 hgM).1
  · rcases CAT_1.mem_Hom.mp hf with ⟨hfM, _, hfCod⟩
    have hcod : mapCod f = a := (Ens_cod hfM).symm.trans hfCod
    rw [th28 hfM (idMap_mem ha) (by rw [(th26 (idMap_mem ha)).1, (th26 hfM).2, (th11 a).2.1, hcod]),
        ← hcod]
    exact (th14 hfM).2

/-- Mizar ENS_1:30: a = ∅ → a is initial in Ens(V). -/
theorem th30 {V a : TarskiSet.{u}} (ha : a ∈ V) (ha0 : a = (∅ : TarskiSet.{u})) :
    CAT_1.isInitial (Ens V) a := by
  intro b hb
  have h0fn : FUNCT_2.isFunctionOf (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) b :=
    fn_isFunctionOf_of FUNCT_1.empty_isFunction RELAT_1.th38.1 (fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.2 ▸ h)))
  have hmem : TARSKI.pair (TARSKI.pair a b) (∅ : TarskiSet.{u}) ∈ CAT_1.Hom (Ens V) a b := by
    rw [th27 ha hb, ha0]; exact th15 (fun _ => rfl) h0fn
  refine ⟨TARSKI.pair (TARSKI.pair a b) (∅ : TarskiSet.{u}), hmem, fun m hm => ?_⟩
  rw [CAT_1.isMorphismOf, th27 ha hb, ha0] at hm
  rcases ((AXIOMS.sep_iff _ _ m).mp hm).2 with ⟨f, hfF, rfl⟩
  rcases (FUNCT_2.def2 (∅ : TarskiSet.{u}) b f).mp hfF with ⟨g, hfn, rfl, hdom, _⟩
  have hf0 : f = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z
    exact ⟨fun hz => by
      rcases hfn.1 z hz with ⟨x, y, rfl⟩
      have hx : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
      rw [hdom] at hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx),
      fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩
  rw [ha0, hf0]

/-- Mizar ENS_1:31: ∅ ∈ V ∧ a is initial in Ens(V) → a = ∅. -/
theorem th31 {V a : TarskiSet.{u}} (h0 : (∅ : TarskiSet.{u}) ∈ V) (ha : a ∈ V)
    (hinit : CAT_1.isInitial (Ens V) a) : a = (∅ : TarskiSet.{u}) := by
  rcases hinit (∅ : TarskiSet.{u}) h0 with ⟨m, hm, _⟩
  rw [CAT_1.isMorphismOf, th27 ha h0] at hm
  have hmV := th17 ha h0 m hm
  rcases (th19 hmV).mp hm with ⟨hd, hc⟩
  rcases (th9 hmV).1 with hne | h0'
  · exact False.elim (hne hc)
  · exact hd.symm.trans h0'

/-- Mizar ENS_1:32: for a Universe W, initial object in Ens(W) equals ∅. -/
theorem th32 {W a : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (ha : a ∈ W)
    (hinit : CAT_1.isInitial (Ens W) a) : a = (∅ : TarskiSet.{u}) :=
  th31 (CLASSES2.th56 hW) ha hinit

/-- Mizar ENS_1:33: (∃ x, a = {x}) → a is terminal in Ens(V). -/
theorem th33 {V a : TarskiSet.{u}} (ha : a ∈ V) (hsing : ∃ x, a = TARSKI.singleton x) :
    CAT_1.isTerminal (Ens V) a := by
  rcases hsing with ⟨x, rfl⟩
  intro b hb
  have hfn := FUNCOP_1.mapsTo_isFunction b x
  have hdom := FUNCOP_1.mapsTo_dom b x
  have hrng : RELAT_1.rng (FUNCOP_1.mapsTo b x) ⊆ TARSKI.singleton x := by
    intro y hy; rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz; rw [FUNCOP_1.th7 hz]; exact (TARSKI.def1 x x).mpr rfl
  have hbV : b ∈ V := hb
  have hmem : TARSKI.pair (TARSKI.pair b (TARSKI.singleton x)) (FUNCOP_1.mapsTo b x) ∈ CAT_1.Hom (Ens V) b (TARSKI.singleton x) := by
    rw [th27 hbV ha]
    exact th15 (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp (h0 ▸ (TARSKI.def1 x x).mpr rfl)))
         (fn_isFunctionOf_of hfn hdom hrng)
  refine ⟨TARSKI.pair (TARSKI.pair b (TARSKI.singleton x)) (FUNCOP_1.mapsTo b x), hmem, fun m hm => ?_⟩
  rw [CAT_1.isMorphismOf, th27 hbV ha] at hm
  rcases ((AXIOMS.sep_iff _ _ m).mp hm).2 with ⟨f, hfF, rfl⟩
  rcases (FUNCT_2.def2 b (TARSKI.singleton x) f).mp hfF with ⟨g, hffn, rfl, hfdom, hfrng⟩
  have hfeq : f = FUNCOP_1.mapsTo b x := by
    refine FUNCT_1.th2 hffn hfn (hfdom.trans hdom.symm) (fun z hz => ?_)
    rw [hfdom] at hz
    rw [FUNCOP_1.th7 hz]
    exact (TARSKI.def1 x _).mp (hfrng _ ((FUNCT_1.def3 hffn.2).mpr ⟨z, hfdom.symm ▸ hz, rfl⟩))
  rw [hfeq]

/-- Mizar ENS_1:34: V ≠ {∅} ∧ a is terminal in Ens(V) → ∃ x, a = {x}. -/
theorem th34 {V a : TarskiSet.{u}} (hVne : V ≠ (∅ : TarskiSet.{u}))
    (hVnot : V ≠ TARSKI.singleton (∅ : TarskiSet.{u})) (ha : a ∈ V)
    (hterm : CAT_1.isTerminal (Ens V) a) : ∃ x, a = TARSKI.singleton x := by
  -- There exists B ∈ V with B ≠ ∅
  have hexB : ∃ B, B ∈ V ∧ B ≠ (∅ : TarskiSet.{u}) := by
    apply Classical.byContradiction; intro hno
    apply hVnot; apply TARSKI.extensionality; intro B
    rw [TARSKI.def1]
    constructor
    · intro hBV; apply Classical.byContradiction; intro hBne; exact hno ⟨B, hBV, hBne⟩
    · intro hB0; subst hB0
      rcases XBOOLE_0.th7 hVne with ⟨C, hCV⟩
      have hC0 : C = (∅ : TarskiSet.{u}) := Classical.byContradiction fun hCne => hno ⟨C, hCV, hCne⟩
      exact hC0 ▸ hCV
  rcases hexB with ⟨B, hBV, hBne⟩
  rcases XBOOLE_0.th7 hBne with ⟨b0, hb0⟩
  rcases hterm B hBV with ⟨m0, hm0, huniq⟩
  rw [CAT_1.isMorphismOf, th27 hBV ha] at hm0
  have huniq' : ∀ m, m ∈ MapsAB B a → m0 = m := fun m hm => huniq m (by rw [CAT_1.isMorphismOf, th27 hBV ha]; exact hm)
  -- a ≠ ∅ since there is a map B → a with B ≠ ∅
  have hane : a ≠ (∅ : TarskiSet.{u}) := by
    intro ha0
    have hmV := th17 hBV ha m0 hm0
    rcases (th19 hmV).mp hm0 with ⟨hd, hc⟩
    rcases (th9 hmV).1 with hne | h0
    · exact hne (hc.trans ha0)
    · exact hBne (hd.symm.trans h0)
  rcases XBOOLE_0.th7 hane with ⟨x0, hx0⟩
  refine ⟨x0, ?_⟩
  apply TARSKI.extensionality; intro y
  rw [TARSKI.def1]
  constructor
  · intro hya
    -- Constant maps B → a with values x0 and y must both equal m0
    have hmk : ∀ z, z ∈ a → TARSKI.pair (TARSKI.pair B a) (FUNCOP_1.mapsTo B z) ∈ MapsAB B a := by
      intro z hza
      have hfn := FUNCOP_1.mapsTo_isFunction B z
      have hdom := FUNCOP_1.mapsTo_dom B z
      have hrng : RELAT_1.rng (FUNCOP_1.mapsTo B z) ⊆ a := by
        intro w hw; rcases (FUNCT_1.def3 hfn.2).mp hw with ⟨u, hu, rfl⟩
        rw [hdom] at hu; rw [FUNCOP_1.th7 hu]; exact hza
      exact th15 (fun h0 => False.elim (hane h0)) (fn_isFunctionOf_of hfn hdom hrng)
    have heq := (huniq' _ (hmk y hya)).symm.trans (huniq' _ (hmk x0 hx0))
    have hfeq : FUNCOP_1.mapsTo B y = FUNCOP_1.mapsTo B x0 := (XTUPLE_0.th1 heq).2
    have happ := congrArg (fun f => FUNCT_1.apply f b0) hfeq
    rw [FUNCOP_1.th7 hb0, FUNCOP_1.th7 hb0] at happ
    exact happ
  · intro h; rw [h]; exact hx0

/-- Mizar ENS_1:35: for a Universe W, terminal object in Ens(W) is a singleton. -/
theorem th35 {W a : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (ha : a ∈ W)
    (hterm : CAT_1.isTerminal (Ens W) a) : ∃ x, a = TARSKI.singleton x := by
  have h0W : (∅ : TarskiSet.{u}) ∈ W := CLASSES2.th56 hW
  have h1W : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ W := CLASSES2.th57 hW h0W
  have hWnot : W ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := by
    intro hEq
    have h1 : TARSKI.singleton (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
      (TARSKI.def1 (∅ : TarskiSet.{u}) _).mp (hEq ▸ h1W)
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [h1] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  exact th34 (ne_empty_of_mem h0W) hWnot ha hterm

/-- Mizar ENS_1:36: in Ens(V), f : a → b is monic iff f`2 is one-to-one. -/
theorem th36 {V a b f : TarskiSet.{u}} (ha : a ∈ V) (hb : b ∈ V)
    (hf : CAT_1.isMorphismOf (Ens V) a b f) :
    CAT_1.isMonic (Ens V) a b f ↔ FUNCT_1.isOneToOne (XTUPLE_0.snd f) := by
  have hfM : f ∈ MapsV V := (CAT_1.mem_Hom.mp hf).1
  have hfAB : f ∈ MapsAB a b := (th27 ha hb) ▸ hf
  rcases th9 hfM with ⟨hcf, hffn⟩
  rcases (th19 hfM).mp hfAB with ⟨hfdom, hfcod⟩
  rw [hfdom, hfcod] at hffn hcf
  have hba : b = (∅ : TarskiSet.{u}) → a = (∅ : TarskiSet.{u}) :=
    fun h0 => hcf.elim (fun h => False.elim (h h0)) id
  have hfdom_eq : RELAT_1.dom (XTUPLE_0.snd f) = a := fn_dom_of hffn hba
  constructor
  · intro hmonic
    refine (FUNCT_1.def4 (XTUPLE_0.snd f)).mpr (fun x1 x2 hx1 hx2 hfx => ?_)
    rw [hfdom_eq] at hx1 hx2
    have hane : a ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx1
    -- Constant maps g1, g2 : a → a with values x1, x2
    have hmk : ∀ z, z ∈ a → TARSKI.pair (TARSKI.pair a a) (FUNCOP_1.mapsTo a z) ∈ CAT_1.Hom (Ens V) a a := by
      intro z hza
      rw [th27 ha ha]
      have hfn := FUNCOP_1.mapsTo_isFunction a z
      have hdom := FUNCOP_1.mapsTo_dom a z
      have hrng : RELAT_1.rng (FUNCOP_1.mapsTo a z) ⊆ a := by
        intro w hw; rcases (FUNCT_1.def3 hfn.2).mp hw with ⟨u, hu, rfl⟩
        rw [hdom] at hu; rw [FUNCOP_1.th7 hu]; exact hza
      exact th15 (fun h0 => False.elim (hane h0)) (fn_isFunctionOf_of hfn hdom hrng)
    let g1 := TARSKI.pair (TARSKI.pair a a) (FUNCOP_1.mapsTo a x1)
    let g2 := TARSKI.pair (TARSKI.pair a a) (FUNCOP_1.mapsTo a x2)
    have hg1 := hmk x1 hx1
    have hg2 := hmk x2 hx2
    have hcomp_eq : CAT_1.comp (Ens V) f g1 = CAT_1.comp (Ens V) f g2 := by
      have hcd1 : CAT_1.dom (Ens V) f = CAT_1.cod (Ens V) g1 :=
        (CAT_1.mem_Hom.mp hf).2.1.trans (CAT_1.mem_Hom.mp hg1).2.2.symm
      have hcd2 : CAT_1.dom (Ens V) f = CAT_1.cod (Ens V) g2 :=
        (CAT_1.mem_Hom.mp hf).2.1.trans (CAT_1.mem_Hom.mp hg2).2.2.symm
      rw [th28 (CAT_1.mem_Hom.mp hg1).1 hfM hcd1, th28 (CAT_1.mem_Hom.mp hg2).1 hfM hcd2]
      unfold compMap mapDom mapCod
      rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair,
          XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
      congr 1
      have hc1 := FUNCT_1.comp_isFunction (FUNCOP_1.mapsTo_isFunction a x1) hffn.1.1
      have hc2 := FUNCT_1.comp_isFunction (FUNCOP_1.mapsTo_isFunction a x2) hffn.1.1
      have hd1 : RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo a x1) (XTUPLE_0.snd f)) = a := by
        apply TARSKI.extensionality; intro u
        rw [FUNCT_1.th11 (FUNCOP_1.mapsTo_isFunction a x1).2, FUNCOP_1.mapsTo_dom, hfdom_eq]
        exact ⟨fun h => h.1, fun hu => ⟨hu, by rw [FUNCOP_1.th7 hu]; exact hx1⟩⟩
      have hd2 : RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo a x2) (XTUPLE_0.snd f)) = a := by
        apply TARSKI.extensionality; intro u
        rw [FUNCT_1.th11 (FUNCOP_1.mapsTo_isFunction a x2).2, FUNCOP_1.mapsTo_dom, hfdom_eq]
        exact ⟨fun h => h.1, fun hu => ⟨hu, by rw [FUNCOP_1.th7 hu]; exact hx2⟩⟩
      refine FUNCT_1.th2 hc1 hc2 (hd1.trans hd2.symm) (fun u hu => ?_)
      rw [hd1] at hu
      rw [FUNCT_1.th12 (FUNCOP_1.mapsTo_isFunction a x1).2 hffn.1.1.2 (hd1.symm ▸ hu),
          FUNCT_1.th12 (FUNCOP_1.mapsTo_isFunction a x2).2 hffn.1.1.2 (hd2.symm ▸ hu),
          FUNCOP_1.th7 hu, FUNCOP_1.th7 hu, hfx]
    have hg_eq := hmonic.2 a ha g1 g2 hg1 hg2 hcomp_eq
    have hfeq : FUNCOP_1.mapsTo a x1 = FUNCOP_1.mapsTo a x2 := (XTUPLE_0.th1 hg_eq).2
    have happ := congrArg (fun k => FUNCT_1.apply k x1) hfeq
    rw [FUNCOP_1.th7 hx1, FUNCOP_1.th7 hx1] at happ
    exact happ
  · intro hinj; refine ⟨hf, fun c hc g1 g2 hg1 hg2 hcomp => ?_⟩
    have hg1M := (CAT_1.mem_Hom.mp hg1).1
    have hg2M := (CAT_1.mem_Hom.mp hg2).1
    have hg1ca : g1 ∈ MapsAB c a := (th27 hc ha) ▸ hg1
    have hg2ca : g2 ∈ MapsAB c a := (th27 hc ha) ▸ hg2
    rcases (th19 hg1M).mp hg1ca with ⟨hg1d, hg1c⟩
    rcases (th19 hg2M).mp hg2ca with ⟨hg2d, hg2c⟩
    have hcd1 : CAT_1.dom (Ens V) f = CAT_1.cod (Ens V) g1 :=
      (CAT_1.mem_Hom.mp hf).2.1.trans (CAT_1.mem_Hom.mp hg1).2.2.symm
    have hcd2 : CAT_1.dom (Ens V) f = CAT_1.cod (Ens V) g2 :=
      (CAT_1.mem_Hom.mp hf).2.1.trans (CAT_1.mem_Hom.mp hg2).2.2.symm
    rw [th28 hg1M hfM hcd1, th28 hg2M hfM hcd2] at hcomp
    have hfeq : RELAT_1.comp (XTUPLE_0.snd g1) (XTUPLE_0.snd f) =
                RELAT_1.comp (XTUPLE_0.snd g2) (XTUPLE_0.snd f) := (XTUPLE_0.th1 hcomp).2
    rcases th9 hg1M with ⟨hc1, hfn1⟩
    rcases th9 hg2M with ⟨hc2, hfn2⟩
    rw [hg1d, hg1c] at hfn1 hc1; rw [hg2d, hg2c] at hfn2 hc2
    have hca1 : a = (∅ : TarskiSet.{u}) → c = (∅ : TarskiSet.{u}) := fun h0 => hc1.elim (fun h => False.elim (h h0)) id
    have hd1 : RELAT_1.dom (XTUPLE_0.snd g1) = c := fn_dom_of hfn1 hca1
    have hd2 : RELAT_1.dom (XTUPLE_0.snd g2) = c := fn_dom_of hfn2 hca1
    have hgeq : XTUPLE_0.snd g1 = XTUPLE_0.snd g2 := by
      refine FUNCT_1.th2 hfn1.1.1 hfn2.1.1 (hd1.trans hd2.symm) (fun x hx => ?_)
      rw [hd1] at hx
      have hy1 : FUNCT_1.apply (XTUPLE_0.snd g1) x ∈ a := fn_apply_mem hfn1 hca1 hx
      have hy2 : FUNCT_1.apply (XTUPLE_0.snd g2) x ∈ a := fn_apply_mem hfn2 hca1 hx
      have hdx1 : x ∈ RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd g1) (XTUPLE_0.snd f)) :=
        (FUNCT_1.th11 hfn1.1.1.2).mpr ⟨hd1.symm ▸ hx, hfdom_eq.symm ▸ hy1⟩
      have hdx2 : x ∈ RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd g2) (XTUPLE_0.snd f)) :=
        (FUNCT_1.th11 hfn2.1.1.2).mpr ⟨hd2.symm ▸ hx, hfdom_eq.symm ▸ hy2⟩
      have happ := congrArg (fun k => FUNCT_1.apply k x) hfeq
      rw [FUNCT_1.th12 hfn1.1.1.2 hffn.1.1.2 hdx1, FUNCT_1.th12 hfn2.1.1.2 hffn.1.1.2 hdx2] at happ
      exact (FUNCT_1.def4 (XTUPLE_0.snd f)).mp hinj _ _ (hfdom_eq.symm ▸ hy1) (hfdom_eq.symm ▸ hy2) happ
    rw [th8 hg1M, th8 hg2M, hg1d, hg1c, hg2d, hg2c, hgeq]

/-- Mizar ENS_1:37: f is epi ∧ (∃ A ∈ V with ≥ 2 elements) → f is surjective. -/
theorem th37 {V a b f : TarskiSet.{u}} (ha : a ∈ V) (hb : b ∈ V)
    (hf : CAT_1.isMorphismOf (Ens V) a b f) (hepi : CAT_1.isEpi (Ens V) a b f)
    (h2 : ∃ A, A ∈ V ∧ ∃ x1 x2, x1 ∈ A ∧ x2 ∈ A ∧ x1 ≠ x2) :
    mapIsSurjective f := by
  rcases h2 with ⟨A, hAV, x1, x2, hx1, hx2, hx12⟩
  have hfM := (CAT_1.mem_Hom.mp hf).1
  have hfAB : f ∈ MapsAB a b := (th27 ha hb) ▸ hf
  rcases th9 hfM with ⟨hcf, hffn⟩
  rcases (th19 hfM).mp hfAB with ⟨hfdom, hfcod⟩
  rw [hfdom, hfcod] at hffn hcf
  have hba : b = (∅ : TarskiSet.{u}) → a = (∅ : TarskiSet.{u}) :=
    fun h0 => hcf.elim (fun h => False.elim (h h0)) id
  have hfdom_eq : RELAT_1.dom (XTUPLE_0.snd f) = a := fn_dom_of hffn hba
  unfold mapIsSurjective; rw [hfcod]
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy; rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hffn.1.2 _ hxy)).2
  · intro hyb
    apply Classical.byContradiction; intro hynot
    -- Define g1 = const x1 on b, and g2 = x1 on rng(f`2), x2 elsewhere on b
    have hAne : A ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx1
    rcases mkFn_isFunctionOf (A := b) (B := A)
      (F := fun z => if z ∈ RELAT_1.rng (XTUPLE_0.snd f) then x1 else x2)
      (fun z _ => by split; exact hx1; exact hx2) with ⟨k2, hk2fn, hk2app⟩
    have hk1fn : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo b x1) b A :=
      fn_isFunctionOf_of (FUNCOP_1.mapsTo_isFunction b x1) (FUNCOP_1.mapsTo_dom b x1)
        (fun w hw => by rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction b x1).2).mp hw with ⟨u, hu, rfl⟩
                        rw [FUNCOP_1.mapsTo_dom] at hu; rw [FUNCOP_1.th7 hu]; exact hx1)
    let g1 := TARSKI.pair (TARSKI.pair b A) (FUNCOP_1.mapsTo b x1)
    let g2 := TARSKI.pair (TARSKI.pair b A) k2
    have hg1 : CAT_1.isMorphismOf (Ens V) b A g1 := by rw [CAT_1.isMorphismOf, th27 hb hAV]; exact th15 (fun h0 => False.elim (hAne h0)) hk1fn
    have hg2 : CAT_1.isMorphismOf (Ens V) b A g2 := by rw [CAT_1.isMorphismOf, th27 hb hAV]; exact th15 (fun h0 => False.elim (hAne h0)) hk2fn
    have hcomp_eq : CAT_1.comp (Ens V) g1 f = CAT_1.comp (Ens V) g2 f := by
      have hcd1 : CAT_1.dom (Ens V) g1 = CAT_1.cod (Ens V) f :=
        (CAT_1.mem_Hom.mp hg1).2.1.trans (CAT_1.mem_Hom.mp hf).2.2.symm
      have hcd2 : CAT_1.dom (Ens V) g2 = CAT_1.cod (Ens V) f :=
        (CAT_1.mem_Hom.mp hg2).2.1.trans (CAT_1.mem_Hom.mp hf).2.2.symm
      rw [th28 hfM (CAT_1.mem_Hom.mp hg1).1 hcd1, th28 hfM (CAT_1.mem_Hom.mp hg2).1 hcd2]
      unfold compMap mapDom mapCod
      rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair,
          XTUPLE_0.snd_pair]
      congr 1
      have hc1 := FUNCT_1.comp_isFunction hffn.1.1 hk1fn.1.1
      have hc2 := FUNCT_1.comp_isFunction hffn.1.1 hk2fn.1.1
      have hd1 : RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd f) (FUNCOP_1.mapsTo b x1)) = a := by
        apply TARSKI.extensionality; intro u
        rw [FUNCT_1.th11 hffn.1.1.2, hfdom_eq, FUNCOP_1.mapsTo_dom]
        exact ⟨fun h => h.1, fun hu => ⟨hu, fn_apply_mem hffn hba hu⟩⟩
      have hd2 : RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd f) k2) = a := by
        apply TARSKI.extensionality; intro u
        rw [FUNCT_1.th11 hffn.1.1.2, hfdom_eq, hk2fn.2.1 hAne]
        exact ⟨fun h => h.1, fun hu => ⟨hu, fn_apply_mem hffn hba hu⟩⟩
      refine FUNCT_1.th2 hc1 hc2 (hd1.trans hd2.symm) (fun u hu => ?_)
      rw [hd1] at hu
      have hfu : FUNCT_1.apply (XTUPLE_0.snd f) u ∈ b := fn_apply_mem hffn hba hu
      have hfuR : FUNCT_1.apply (XTUPLE_0.snd f) u ∈ RELAT_1.rng (XTUPLE_0.snd f) :=
        (FUNCT_1.def3 hffn.1.1.2).mpr ⟨u, hfdom_eq.symm ▸ hu, rfl⟩
      rw [FUNCT_1.th12 hffn.1.1.2 hk1fn.1.1.2 (hd1.symm ▸ hu),
          FUNCT_1.th12 hffn.1.1.2 hk2fn.1.1.2 (hd2.symm ▸ hu),
          FUNCOP_1.th7 hfu, hk2app _ hfu, ite_eq_left hfuR]
    have hg_eq := hepi.2 A hAV g1 g2 hg1 hg2 hcomp_eq
    have hkeq : FUNCOP_1.mapsTo b x1 = k2 := (XTUPLE_0.th1 hg_eq).2
    have happ := congrArg (fun k => FUNCT_1.apply k y) hkeq
    rw [FUNCOP_1.th7 hyb, hk2app y hyb, ite_eq_right hynot] at happ
    exact hx12 happ

/-- Mizar ENS_1:38: f is surjective → f is epi in Ens(V). -/
theorem th38 {V a b f : TarskiSet.{u}} (ha : a ∈ V) (hb : b ∈ V)
    (hf : CAT_1.isMorphismOf (Ens V) a b f) (hsurj : mapIsSurjective f) :
    CAT_1.isEpi (Ens V) a b f := by
  have hfM := (CAT_1.mem_Hom.mp hf).1
  have hfAB : f ∈ MapsAB a b := (th27 ha hb) ▸ hf
  rcases th9 hfM with ⟨hcf, hffn⟩
  rcases (th19 hfM).mp hfAB with ⟨hfdom, hfcod⟩
  rw [hfdom, hfcod] at hffn hcf
  have hrng_eq : RELAT_1.rng (XTUPLE_0.snd f) = b := hfcod ▸ hsurj
  refine ⟨hf, fun c hc g1 g2 hg1 hg2 hcomp => ?_⟩
  have hg1M := (CAT_1.mem_Hom.mp hg1).1
  have hg2M := (CAT_1.mem_Hom.mp hg2).1
  have hg1bc : g1 ∈ MapsAB b c := (th27 hb hc) ▸ hg1
  have hg2bc : g2 ∈ MapsAB b c := (th27 hb hc) ▸ hg2
  rcases (th19 hg1M).mp hg1bc with ⟨hg1d, hg1c⟩
  rcases (th19 hg2M).mp hg2bc with ⟨hg2d, hg2c⟩
  have hcd1 : CAT_1.dom (Ens V) g1 = CAT_1.cod (Ens V) f :=
    (CAT_1.mem_Hom.mp hg1).2.1.trans (CAT_1.mem_Hom.mp hf).2.2.symm
  have hcd2 : CAT_1.dom (Ens V) g2 = CAT_1.cod (Ens V) f :=
    (CAT_1.mem_Hom.mp hg2).2.1.trans (CAT_1.mem_Hom.mp hf).2.2.symm
  rw [th28 hfM hg1M hcd1, th28 hfM hg2M hcd2] at hcomp
  have hfeq : RELAT_1.comp (XTUPLE_0.snd f) (XTUPLE_0.snd g1) =
              RELAT_1.comp (XTUPLE_0.snd f) (XTUPLE_0.snd g2) := (XTUPLE_0.th1 hcomp).2
  rcases th9 hg1M with ⟨hc1, hfn1⟩
  rcases th9 hg2M with ⟨hc2, hfn2⟩
  rw [hg1d, hg1c] at hfn1 hc1; rw [hg2d, hg2c] at hfn2 hc2
  have hcb : c = (∅ : TarskiSet.{u}) → b = (∅ : TarskiSet.{u}) := fun h0 => hc1.elim (fun h => False.elim (h h0)) id
  have hd1 : RELAT_1.dom (XTUPLE_0.snd g1) = b := fn_dom_of hfn1 hcb
  have hd2 : RELAT_1.dom (XTUPLE_0.snd g2) = b := fn_dom_of hfn2 hcb
  have hgeq : XTUPLE_0.snd g1 = XTUPLE_0.snd g2 := by
    refine FUNCT_1.th2 hfn1.1.1 hfn2.1.1 (hd1.trans hd2.symm) (fun y hy => ?_)
    rw [hd1, ← hrng_eq] at hy
    rcases (FUNCT_1.def3 hffn.1.1.2).mp hy with ⟨x, hx, hfx⟩
    have hyb : FUNCT_1.apply (XTUPLE_0.snd f) x ∈ b := hrng_eq ▸ (hfx.symm ▸ hy)
    have hdx1 : x ∈ RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd f) (XTUPLE_0.snd g1)) :=
      (FUNCT_1.th11 hffn.1.1.2).mpr ⟨hx, hd1.symm ▸ hyb⟩
    have hdx2 : x ∈ RELAT_1.dom (RELAT_1.comp (XTUPLE_0.snd f) (XTUPLE_0.snd g2)) :=
      (FUNCT_1.th11 hffn.1.1.2).mpr ⟨hx, hd2.symm ▸ hyb⟩
    have happ := congrArg (fun k => FUNCT_1.apply k x) hfeq
    rw [FUNCT_1.th12 hffn.1.1.2 hfn1.1.1.2 hdx1, FUNCT_1.th12 hffn.1.1.2 hfn2.1.1.2 hdx2] at happ
    rw [hfx]; exact happ
  rw [th8 hg1M, th8 hg2M, hg1d, hg1c, hg2d, hg2c, hgeq]

/-- Mizar ENS_1:39: for a Universe W, f is epi in Ens(W) → f is surjective. -/
theorem th39 {W a b f : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (ha : a ∈ W) (hb : b ∈ W) (hf : CAT_1.isMorphismOf (Ens W) a b f)
    (hepi : CAT_1.isEpi (Ens W) a b f) : mapIsSurjective f := by
  have h0W : (∅ : TarskiSet.{u}) ∈ W := CLASSES2.th56 hW
  have h1W : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ W := CLASSES2.th57 hW h0W
  have h2W : TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) ∈ W :=
    (CLASSES2.th58 hW h0W h1W).1
  have h01ne : (∅ : TarskiSet.{u}) ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  exact th37 ha hb hf hepi ⟨TARSKI.upair ∅ (TARSKI.singleton ∅), h2W, ∅, TARSKI.singleton ∅,
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl), (TARSKI.def2 _ _ _).mpr (Or.inr rfl), h01ne⟩

/-- Mizar ENS_1:40: W ⊆ V (W ≠ ∅) → Ens(W) is a full Subcategory of Ens(V). -/
theorem th40 {V W : TarskiSet.{u}} (hWne : W ≠ (∅ : TarskiSet.{u})) (hWV : W ⊆ V) :
    CAT_2.isFullSubcategory (Ens W) (Ens V) := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hWne with ⟨w, hw⟩; exact ne_empty_of_mem (hWV w hw)
  have hsub : CAT_2.isSubcategory (Ens W) (Ens V) := by
    refine ⟨Ens_isCategory hWne, hWV, ?_, ?_, ?_⟩
    · intro a b ha hb
      have haW : a ∈ W := ha
      have hbW : b ∈ W := hb
      rw [th27 haW hbW, th27 (hWV a haW) (hWV b hbW)]
    · intro p hp
      change p ∈ fComp W at hp
      unfold fComp at hp
      have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (fCompDom W)
        (fun p => compMap (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
      rcases hspec.1.1 p hp with ⟨q, y, rfl⟩
      have hqD : q ∈ fCompDom W := hspec.2.1 ▸ (RELAT_1.dom_iff _ q).mpr ⟨y, hp⟩
      have hy : y = compMap (XTUPLE_0.fst q) (XTUPLE_0.snd q) :=
        (hspec.1.2 q y _ hp ((@FUNCT_1.def2 _ q).1 (hspec.2.1.symm ▸ hqD))).trans (hspec.2.2 q hqD)
      rcases (AXIOMS.sep_iff _ _ q).mp hqD with ⟨hqP, hdc⟩
      rcases (ZFMISC_1.def2 _ _ q).mp hqP with ⟨m2, m1, hm2, hm1, rfl⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hdc hy
      have hm1V := th7 hWV m1 hm1
      have hm2V := th7 hWV m2 hm2
      have hdomV : TARSKI.pair m2 m1 ∈ RELAT_1.dom (fComp V) := (fComp_dom_iff hm1V hm2V).mpr hdc
      have happV : FUNCT_1.apply (fComp V) (TARSKI.pair m2 m1) = compMap m2 m1 := fComp_apply hm1V hm2V hdc
      change TARSKI.pair (TARSKI.pair m2 m1) y ∈ fComp V
      rw [hy, ← happV]
      exact (@FUNCT_1.def2 (fComp V) (TARSKI.pair m2 m1)).1 hdomV
    · intro a ha
      have haW : a ∈ W := ha
      rw [th29 hWne haW, th29 hVne (hWV a haW)]
  refine ⟨hsub, fun a b ha hb => ?_⟩
  have haW : a ∈ W := ha
  have hbW : b ∈ W := hb
  rw [th27 haW hbW, th27 (hWV a haW) (hWV b hbW)]

-- ============================================================================
-- Hom-Functors (Def18 - Def27, Th41 - Th66)
-- ============================================================================

/-- Mizar ENS_1:def 18: Hom(C) = { Hom(a, b) | a, b ∈ C.carrier }. -/
noncomputable def HomSet (C : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool C.carrier') (fun H => ∃ a b, a ∈ C.carrier ∧ b ∈ C.carrier ∧ H = CAT_1.Hom C a b)

/-- Mizar ENS_1:41: Hom(a, b) ∈ Hom(C). -/
theorem th41 {C : CAT_1.CatStr.{u}} {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    CAT_1.Hom C a b ∈ HomSet C :=
  (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (CAT_1.Hom_subset C a b), a, b, ha, hb, rfl⟩

/-- Registration 5: Hom(C) is non-empty for any non-empty CatStr C. -/
theorem HomSet_nonempty {C : CAT_1.CatStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted) :
    HomSet C ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hCne with ⟨a, ha⟩
  exact ne_empty_of_mem (th41 ha ha)

/-- Mizar ENS_1:42: (Hom(a, cod f) = ∅ → Hom(a, dom f) = ∅) ∧ (Hom(dom f, a) = ∅ → Hom(cod f, a) = ∅). -/
theorem th42 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    (CAT_1.Hom C a (CAT_1.cod C f) = (∅ : TarskiSet.{u}) → CAT_1.Hom C a (CAT_1.dom C f) = (∅ : TarskiSet.{u})) ∧
    (CAT_1.Hom C (CAT_1.dom C f) a = (∅ : TarskiSet.{u}) → CAT_1.Hom C (CAT_1.cod C f) a = (∅ : TarskiSet.{u})) := by
  constructor
  · intro h0; apply TARSKI.extensionality; intro g
    refine ⟨fun hg => ?_, fun hg => False.elim ((XBOOLE_0.empty_iff g).mp hg)⟩
    rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, hgCod⟩
    have hdom : TARSKI.pair f g ∈ RELAT_1.dom C.Comp := (hC.2.2.1 g f hgM hf).mpr hgCod.symm
    have hfg := CAT_1.comp_mem hdom
    have htr := hC.2.2.2.1 g f hgM hf hgCod.symm
    have hm : CAT_1.comp C f g ∈ CAT_1.Hom C a (CAT_1.cod C f) :=
      CAT_1.mem_Hom.mpr ⟨hfg, htr.1.trans hgDom, htr.2⟩
    rw [h0] at hm; exact False.elim ((XBOOLE_0.empty_iff _).mp hm)
  · intro h0; apply TARSKI.extensionality; intro g
    refine ⟨fun hg => ?_, fun hg => False.elim ((XBOOLE_0.empty_iff g).mp hg)⟩
    rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, hgCod⟩
    have hdom : TARSKI.pair g f ∈ RELAT_1.dom C.Comp := (hC.2.2.1 f g hf hgM).mpr hgDom
    have hgf := CAT_1.comp_mem hdom
    have htr := hC.2.2.2.1 f g hf hgM hgDom
    have hm : CAT_1.comp C g f ∈ CAT_1.Hom C (CAT_1.dom C f) a :=
      CAT_1.mem_Hom.mpr ⟨hgf, htr.1, htr.2.trans hgCod⟩
    rw [h0] at hm; exact False.elim ((XBOOLE_0.empty_iff _).mp hm)

/-- Mizar ENS_1:def 19: hom(a, f) : Hom(a, dom f) → Hom(a, cod f), g ↦ f (*) g. -/
noncomputable def homLeft (C : CAT_1.CatStr.{u}) (a f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (CAT_1.Hom C a (CAT_1.dom C f)) (fun g => CAT_1.comp C f g))

theorem homLeft_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    FUNCT_2.isFunctionOf (homLeft C a f) (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C a (CAT_1.dom C f)) (fun g => CAT_1.comp C f g))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨g, hg, rfl⟩
  rw [hspec.2.1] at hg; rw [hspec.2.2 g hg]
  rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, hgCod⟩
  have htr := hC.2.2.2.1 g f hgM hf hgCod.symm
  exact CAT_1.mem_Hom.mpr ⟨CAT_1.comp_mem ((hC.2.2.1 g f hgM hf).mpr hgCod.symm), htr.1.trans hgDom, htr.2⟩

theorem homLeft_apply (C : CAT_1.CatStr.{u}) {a f g : TarskiSet.{u}}
    (hg : g ∈ CAT_1.Hom C a (CAT_1.dom C f)) :
    FUNCT_1.apply (homLeft C a f) g = CAT_1.comp C f g :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C a (CAT_1.dom C f)) (fun g => CAT_1.comp C f g))).2.2 g hg

/-- Mizar ENS_1:def 20: hom(f, a) : Hom(cod f, a) → Hom(dom f, a), g ↦ g (*) f. -/
noncomputable def homRight (C : CAT_1.CatStr.{u}) (f a : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) a) (fun g => CAT_1.comp C g f))

theorem homRight_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f a : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    FUNCT_2.isFunctionOf (homRight C f a) (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) a) (fun g => CAT_1.comp C g f))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨g, hg, rfl⟩
  rw [hspec.2.1] at hg; rw [hspec.2.2 g hg]
  rcases CAT_1.mem_Hom.mp hg with ⟨hgM, hgDom, hgCod⟩
  have htr := hC.2.2.2.1 f g hf hgM hgDom
  exact CAT_1.mem_Hom.mpr ⟨CAT_1.comp_mem ((hC.2.2.1 f g hf hgM).mpr hgDom), htr.1, htr.2.trans hgCod⟩

theorem homRight_apply (C : CAT_1.CatStr.{u}) {f a g : TarskiSet.{u}}
    (hg : g ∈ CAT_1.Hom C (CAT_1.cod C f) a) :
    FUNCT_1.apply (homRight C f a) g = CAT_1.comp C g f :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) a) (fun g => CAT_1.comp C g f))).2.2 g hg

/-- Mizar ENS_1:43: hom(a, id c) = id Hom(a, c). -/
theorem th43 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a c : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hc : c ∈ C.carrier) :
    homLeft C a (CAT_1.idM C c) = RELAT_1.id (CAT_1.Hom C a c) := by
  have hid := CAT_1.idM_spec hC.2.2.2.2.2.2 hc
  have hidM := CAT_1.mem_Hom.mp hid.1
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C a (CAT_1.dom C (CAT_1.idM C c))) (fun g => CAT_1.comp C (CAT_1.idM C c) g))
  have hdom : RELAT_1.dom (homLeft C a (CAT_1.idM C c)) = CAT_1.Hom C a c := by
    unfold homLeft; rw [hspec.2.1, hidM.2.1]
  refine FUNCT_1.th2 hspec.1 (FUNCT_1.id_isFunction _) (hdom.trans (@RELAT_1.th45 _).1.symm) (fun g hg => ?_)
  rw [hdom] at hg
  rw [homLeft_apply C (hidM.2.1.symm ▸ hg), FUNCT_1.th18 hg]
  exact (hid.2 a ha).2 g hg

/-- Mizar ENS_1:44: hom(id c, a) = id Hom(c, a). -/
theorem th44 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a c : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hc : c ∈ C.carrier) :
    homRight C (CAT_1.idM C c) a = RELAT_1.id (CAT_1.Hom C c a) := by
  have hid := CAT_1.idM_spec hC.2.2.2.2.2.2 hc
  have hidM := CAT_1.mem_Hom.mp hid.1
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C (CAT_1.idM C c)) a) (fun g => CAT_1.comp C g (CAT_1.idM C c)))
  have hdom : RELAT_1.dom (homRight C (CAT_1.idM C c) a) = CAT_1.Hom C c a := by
    unfold homRight; rw [hspec.2.1, hidM.2.2]
  refine FUNCT_1.th2 hspec.1 (FUNCT_1.id_isFunction _) (hdom.trans (@RELAT_1.th45 _).1.symm) (fun g hg => ?_)
  rw [hdom] at hg
  rw [homRight_apply C (hidM.2.2.symm ▸ hg), FUNCT_1.th18 hg]
  exact (hid.2 a ha).1 g hg

/-- Mizar ENS_1:45: dom g = cod f → hom(a, g (*) f) = hom(a, g) * hom(a, f). -/
theorem th45 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdc : CAT_1.dom C g = CAT_1.cod C f) :
    homLeft C a (CAT_1.comp C g f) = RELAT_1.comp (homLeft C a f) (homLeft C a g) := by
  have hgf := CAT_1.comp_mem ((hC.2.2.1 f g hf hg).mpr hdc)
  have htr := hC.2.2.2.1 f g hf hg hdc
  have hfn_gf := (homLeft_isFunctionOf hC hgf (a := a)).1.1
  have hfn_f := (homLeft_isFunctionOf hC hf (a := a)).1.1
  have hfn_g := (homLeft_isFunctionOf hC hg (a := a)).1.1
  have hd_gf : RELAT_1.dom (homLeft C a (CAT_1.comp C g f)) = CAT_1.Hom C a (CAT_1.dom C f) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1.trans (by rw [htr.1])
  have hd_f : RELAT_1.dom (homLeft C a f) = CAT_1.Hom C a (CAT_1.dom C f) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_g : RELAT_1.dom (homLeft C a g) = CAT_1.Hom C a (CAT_1.dom C g) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_comp : RELAT_1.dom (RELAT_1.comp (homLeft C a f) (homLeft C a g)) = CAT_1.Hom C a (CAT_1.dom C f) := by
    apply TARSKI.extensionality; intro h
    rw [FUNCT_1.th11 hfn_f.2, hd_f, hd_g, hdc]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fn_apply_mem (homLeft_isFunctionOf hC hf) (th42 hC hf).1 hh⟩⟩
  refine FUNCT_1.th2 hfn_gf (FUNCT_1.comp_isFunction hfn_f hfn_g) (hd_gf.trans hd_comp.symm) (fun h hh => ?_)
  rw [hd_gf] at hh
  have hfh : CAT_1.comp C f h ∈ CAT_1.Hom C a (CAT_1.dom C g) := by
    rw [← homLeft_apply C hh, hdc]; exact fn_apply_mem (homLeft_isFunctionOf hC hf) (th42 hC hf).1 hh
  rw [homLeft_apply C (htr.1.symm ▸ hh), FUNCT_1.th12 hfn_f.2 hfn_g.2 (hd_comp.symm ▸ hh),
      homLeft_apply C hh, homLeft_apply C hfh]
  rcases CAT_1.mem_Hom.mp hh with ⟨hhM, _, hhCod⟩
  exact (hC.2.2.2.2.1 h f g hhM hf hg hdc hhCod.symm).symm

/-- Mizar ENS_1:46: dom g = cod f → hom(g (*) f, a) = hom(f, a) * hom(g, a). -/
theorem th46 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdc : CAT_1.dom C g = CAT_1.cod C f) :
    homRight C (CAT_1.comp C g f) a = RELAT_1.comp (homRight C g a) (homRight C f a) := by
  have hgf := CAT_1.comp_mem ((hC.2.2.1 f g hf hg).mpr hdc)
  have htr := hC.2.2.2.1 f g hf hg hdc
  have hfn_gf := (homRight_isFunctionOf hC hgf (a := a)).1.1
  have hfn_f := (homRight_isFunctionOf hC hf (a := a)).1.1
  have hfn_g := (homRight_isFunctionOf hC hg (a := a)).1.1
  have hd_gf : RELAT_1.dom (homRight C (CAT_1.comp C g f) a) = CAT_1.Hom C (CAT_1.cod C g) a :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1.trans (by rw [htr.2])
  have hd_f : RELAT_1.dom (homRight C f a) = CAT_1.Hom C (CAT_1.cod C f) a :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_g : RELAT_1.dom (homRight C g a) = CAT_1.Hom C (CAT_1.cod C g) a :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_comp : RELAT_1.dom (RELAT_1.comp (homRight C g a) (homRight C f a)) = CAT_1.Hom C (CAT_1.cod C g) a := by
    apply TARSKI.extensionality; intro h
    rw [FUNCT_1.th11 hfn_g.2, hd_g, hd_f, ← hdc]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fn_apply_mem (homRight_isFunctionOf hC hg) (th42 hC hg).2 hh⟩⟩
  refine FUNCT_1.th2 hfn_gf (FUNCT_1.comp_isFunction hfn_g hfn_f) (hd_gf.trans hd_comp.symm) (fun h hh => ?_)
  rw [hd_gf] at hh
  have hhg : CAT_1.comp C h g ∈ CAT_1.Hom C (CAT_1.cod C f) a := by
    rw [← homRight_apply C hh, ← hdc]; exact fn_apply_mem (homRight_isFunctionOf hC hg) (th42 hC hg).2 hh
  rw [homRight_apply C (htr.2.symm ▸ hh), FUNCT_1.th12 hfn_g.2 hfn_f.2 (hd_comp.symm ▸ hh),
      homRight_apply C hh, homRight_apply C hhg]
  rcases CAT_1.mem_Hom.mp hh with ⟨hhM, hhDom, _⟩
  exact hC.2.2.2.2.1 f g h hf hg hhM hhDom hdc

/-- Mizar ENS_1:47: [[Hom(a, dom f), Hom(a, cod f)], hom(a, f)] ∈ Maps(Hom(C)). -/
theorem th47 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hf : f ∈ C.carrier') :
    TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f)))
      (homLeft C a f) ∈ MapsV (HomSet C) :=
  th5 (th41 ha (CAT_1.dom_mem hC.1 hf)) (th41 ha (CAT_1.cod_mem hC.1 hf)) (th42 hC hf).1 (homLeft_isFunctionOf hC hf)

/-- Mizar ENS_1:48: [[Hom(cod f, a), Hom(dom f, a)], hom(f, a)] ∈ Maps(Hom(C)). -/
theorem th48 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hf : f ∈ C.carrier') :
    TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a))
      (homRight C f a) ∈ MapsV (HomSet C) :=
  th5 (th41 (CAT_1.cod_mem hC.1 hf) ha) (th41 (CAT_1.dom_mem hC.1 hf) ha) (th42 hC hf).2 (homRight_isFunctionOf hC hf)

/-- Mizar ENS_1:def 21: hom?-(a) : C.carrier' → Maps(Hom(C)). -/
noncomputable def homCov (C : CAT_1.CatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f))) (homLeft C a f)))

theorem homCov_apply (C : CAT_1.CatStr.{u}) {a f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    FUNCT_1.apply (homCov C a) f =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f))) (homLeft C a f) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f))) (homLeft C a f)))).2.2 f hf

theorem homCov_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    FUNCT_2.isFunctionOf (homCov C a) C.carrier' (MapsV (HomSet C)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f))) (homLeft C a f)))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨f, hf, rfl⟩
  rw [hspec.2.1] at hf; rw [hspec.2.2 f hf]
  exact th47 hC ha hf

/-- Mizar ENS_1:def 22: hom-?(a) : C.carrier' → Maps(Hom(C)). -/
noncomputable def homContra (C : CAT_1.CatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a)) (homRight C f a)))

theorem homContra_apply (C : CAT_1.CatStr.{u}) {a f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    FUNCT_1.apply (homContra C a) f =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a)) (homRight C f a) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a)) (homRight C f a)))).2.2 f hf

theorem homContra_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    FUNCT_2.isFunctionOf (homContra C a) C.carrier' (MapsV (HomSet C)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda C.carrier'
    (fun f => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a)) (homRight C f a)))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨f, hf, rfl⟩
  rw [hspec.2.1] at hf; rw [hspec.2.2 f hf]
  exact th48 hC ha hf

/-- Mizar ENS_1:49: Hom(C) ⊆ V → hom?-(a) is a Functor of C, Ens(V). -/
theorem th49 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    CAT_1.isFunctor C (Ens V) (homCov C a) := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hHV _ (th41 ha ha))
  have hfn0 := homCov_isFunctionOf hC ha
  have hfn : FUNCT_2.isFunctionOf (homCov C a) C.carrier' (MapsV V) :=
    fn_isFunctionOf_of hfn0.1.1 (hfn0.2.1 (MapsV_nonempty (HomSet_nonempty hC.1)))
      (fun y hy => th7 hHV y (by rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩; exact ((ZFMISC_1.th87).mp (hfn0.1.2 _ hxy)).2))
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro c hc
    have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    refine ⟨CAT_1.Hom C a c, hHV _ (th41 ha hc), ?_⟩
    rw [homCov_apply C hid.1, hid.2.1, hid.2.2, th43 hC ha hc, th29 hVne (hHV _ (th41 ha hc))]
    rfl
  · intro f hf
    have hdm := CAT_1.dom_mem hC.1 hf
    have hcm := CAT_1.cod_mem hC.1 hf
    have hidD := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdm).1
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcm).1
    have hfM : FUNCT_1.apply (homCov C a) f ∈ MapsV V := th7 hHV _ (by rw [homCov_apply C hf]; exact th47 hC ha hf)
    rw [homCov_apply C hidD.1, homCov_apply C hidC.1, hidD.2.1, hidD.2.2, hidC.2.1, hidC.2.2,
        th43 hC ha hdm, th43 hC ha hcm, (th26 hfM).1, (th26 hfM).2, homCov_apply C hf]
    unfold mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        th29 hVne (hHV _ (th41 ha hdm)), th29 hVne (hHV _ (th41 ha hcm))]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdom
    have hdc := (hC.2.2.1 f g hf hg).mp hdom
    have hgf := CAT_1.comp_mem hdom
    have htr := hC.2.2.2.1 f g hf hg hdc
    have hfM : FUNCT_1.apply (homCov C a) f ∈ MapsV V := th7 hHV _ (by rw [homCov_apply C hf]; exact th47 hC ha hf)
    have hgM : FUNCT_1.apply (homCov C a) g ∈ MapsV V := th7 hHV _ (by rw [homCov_apply C hg]; exact th47 hC ha hg)
    have hdcE : CAT_1.dom (Ens V) (FUNCT_1.apply (homCov C a) g) = CAT_1.cod (Ens V) (FUNCT_1.apply (homCov C a) f) := by
      rw [(th26 hgM).1, (th26 hfM).2, homCov_apply C hg, homCov_apply C hf]
      unfold mapDom mapCod; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hdc]
    rw [th28 hfM hgM hdcE, homCov_apply C hgf, homCov_apply C hg, homCov_apply C hf]
    unfold compMap mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.snd_pair, htr.1, htr.2, th45 hC hf hg hdc]

/-- Mizar ENS_1:50: Hom(C) ⊆ V → hom-?(a) is a Contravariant_Functor of C, Ens(V). -/
theorem th50 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    OPPCAT_1.isContravariantFunctor C (Ens V) (homContra C a) := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hHV _ (th41 ha ha))
  have hfn0 := homContra_isFunctionOf hC ha
  have hfn : FUNCT_2.isFunctionOf (homContra C a) C.carrier' (MapsV V) :=
    fn_isFunctionOf_of hfn0.1.1 (hfn0.2.1 (MapsV_nonempty (HomSet_nonempty hC.1)))
      (fun y hy => th7 hHV y (by rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩; exact ((ZFMISC_1.th87).mp (hfn0.1.2 _ hxy)).2))
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro c hc
    have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    refine ⟨CAT_1.Hom C c a, hHV _ (th41 hc ha), ?_⟩
    rw [homContra_apply C hid.1, hid.2.1, hid.2.2, th44 hC ha hc, th29 hVne (hHV _ (th41 hc ha))]
    rfl
  · intro f hf
    have hdm := CAT_1.dom_mem hC.1 hf
    have hcm := CAT_1.cod_mem hC.1 hf
    have hidD := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdm).1
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcm).1
    have hfM : FUNCT_1.apply (homContra C a) f ∈ MapsV V := th7 hHV _ (by rw [homContra_apply C hf]; exact th48 hC ha hf)
    rw [homContra_apply C hidD.1, homContra_apply C hidC.1, hidD.2.1, hidD.2.2, hidC.2.1, hidC.2.2,
        th44 hC ha hdm, th44 hC ha hcm, (th26 hfM).1, (th26 hfM).2, homContra_apply C hf]
    unfold mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        th29 hVne (hHV _ (th41 hdm ha)), th29 hVne (hHV _ (th41 hcm ha))]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdc
    have hgf := CAT_1.comp_mem ((hC.2.2.1 f g hf hg).mpr hdc)
    have htr := hC.2.2.2.1 f g hf hg hdc
    have hfM : FUNCT_1.apply (homContra C a) f ∈ MapsV V := th7 hHV _ (by rw [homContra_apply C hf]; exact th48 hC ha hf)
    have hgM : FUNCT_1.apply (homContra C a) g ∈ MapsV V := th7 hHV _ (by rw [homContra_apply C hg]; exact th48 hC ha hg)
    have hdcE : CAT_1.dom (Ens V) (FUNCT_1.apply (homContra C a) f) = CAT_1.cod (Ens V) (FUNCT_1.apply (homContra C a) g) := by
      rw [(th26 hfM).1, (th26 hgM).2, homContra_apply C hf, homContra_apply C hg]
      unfold mapDom mapCod; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hdc]
    rw [th28 hgM hfM hdcE, homContra_apply C hgf, homContra_apply C hg, homContra_apply C hf]
    unfold compMap mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.snd_pair, htr.1, htr.2, th46 hC hf hg hdc]

/-- Mizar ENS_1:51: Hom(dom f, cod f') = ∅ → Hom(cod f, dom f') = ∅. -/
theorem th51 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f f' : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hf' : f' ∈ C.carrier') :
    CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C f') = (∅ : TarskiSet.{u}) →
      CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C f') = (∅ : TarskiSet.{u}) := by
  intro h0
  exact (th42 hC hf).2 ((th42 hC hf').1 h0)

/-- Mizar ENS_1:def 23: hom(f, g) : Hom(cod f, dom g) → Hom(dom f, cod g), h ↦ (g (*) h) (*) f. -/
noncomputable def homBi (C : CAT_1.CatStr.{u}) (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
    (fun h => CAT_1.comp C (CAT_1.comp C g h) f))

theorem homBi_apply (C : CAT_1.CatStr.{u}) {f g h : TarskiSet.{u}}
    (hh : h ∈ CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g)) :
    FUNCT_1.apply (homBi C f g) h = CAT_1.comp C (CAT_1.comp C g h) f :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
    (fun h => CAT_1.comp C (CAT_1.comp C g h) f))).2.2 h hh

theorem homBi_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    FUNCT_2.isFunctionOf (homBi C f g) (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
      (CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C g)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
    (fun h => CAT_1.comp C (CAT_1.comp C g h) f))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨h, hh, rfl⟩
  rw [hspec.2.1] at hh; rw [hspec.2.2 h hh]
  rcases CAT_1.mem_Hom.mp hh with ⟨hhM, hhDom, hhCod⟩
  have hgh := CAT_1.comp_mem ((hC.2.2.1 h g hhM hg).mpr hhCod.symm)
  have htr1 := hC.2.2.2.1 h g hhM hg hhCod.symm
  have htr2 := hC.2.2.2.1 f (CAT_1.comp C g h) hf hgh (htr1.1.trans hhDom)
  exact CAT_1.mem_Hom.mpr ⟨CAT_1.comp_mem ((hC.2.2.1 f _ hf hgh).mpr (htr1.1.trans hhDom)), htr2.1, htr2.2.trans htr1.2⟩

/-- Mizar ENS_1:52: [[Hom(cod f, dom g), Hom(dom f, cod g)], hom(f, g)] ∈ Maps(Hom(C)). -/
theorem th52 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
                             (CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C g)))
      (homBi C f g) ∈ MapsV (HomSet C) :=
  th5 (th41 (CAT_1.cod_mem hC.1 hf) (CAT_1.dom_mem hC.1 hg))
      (th41 (CAT_1.dom_mem hC.1 hf) (CAT_1.cod_mem hC.1 hg))
      (th51 hC hf hg) (homBi_isFunctionOf hC hf hg)

/-- Mizar ENS_1:53: hom(id a, f) = hom(a, f) ∧ hom(f, id a) = hom(f, a). -/
theorem th53 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hf : f ∈ C.carrier') :
    homBi C (CAT_1.idM C a) f = homLeft C a f ∧ homBi C f (CAT_1.idM C a) = homRight C f a := by
  have hid := CAT_1.idM_spec hC.2.2.2.2.2.2 ha
  have hidM := CAT_1.mem_Hom.mp hid.1
  constructor
  · have hfn1 := (homBi_isFunctionOf hC hidM.1 hf).1.1
    have hfn2 := (homLeft_isFunctionOf hC hf (a := a)).1.1
    have hd1 : RELAT_1.dom (homBi C (CAT_1.idM C a) f) = CAT_1.Hom C a (CAT_1.dom C f) :=
      (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1.trans (by rw [hidM.2.2])
    have hd2 : RELAT_1.dom (homLeft C a f) = CAT_1.Hom C a (CAT_1.dom C f) :=
      (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
    refine FUNCT_1.th2 hfn1 hfn2 (hd1.trans hd2.symm) (fun h hh => ?_)
    rw [hd1] at hh
    rw [homBi_apply C (hidM.2.2.symm ▸ hh), homLeft_apply C hh]
    have hfh : CAT_1.comp C f h ∈ CAT_1.Hom C a (CAT_1.cod C f) := by
      rw [← homLeft_apply C hh]; exact fn_apply_mem (homLeft_isFunctionOf hC hf) (th42 hC hf).1 hh
    exact (hid.2 (CAT_1.cod C f) (CAT_1.cod_mem hC.1 hf)).1 _ hfh
  · have hfn1 := (homBi_isFunctionOf hC hf hidM.1).1.1
    have hfn2 := (homRight_isFunctionOf hC hf (a := a)).1.1
    have hd1 : RELAT_1.dom (homBi C f (CAT_1.idM C a)) = CAT_1.Hom C (CAT_1.cod C f) a :=
      (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1.trans (by rw [hidM.2.1])
    have hd2 : RELAT_1.dom (homRight C f a) = CAT_1.Hom C (CAT_1.cod C f) a :=
      (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
    refine FUNCT_1.th2 hfn1 hfn2 (hd1.trans hd2.symm) (fun h hh => ?_)
    rw [hd1] at hh
    rw [homBi_apply C (hidM.2.1.symm ▸ hh), homRight_apply C hh,
        (hid.2 (CAT_1.cod C f) (CAT_1.cod_mem hC.1 hf)).2 h hh]

/-- Mizar ENS_1:54: hom(id a, id b) = id Hom(a, b). -/
theorem th54 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    homBi C (CAT_1.idM C a) (CAT_1.idM C b) = RELAT_1.id (CAT_1.Hom C a b) := by
  have hidb := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hb).1).1
  rw [(th53 hC ha hidb).1, th43 hC ha hb]

/-- Mizar ENS_1:55: hom(f, g) = hom(dom f, g) * hom(f, dom g). -/
theorem th55 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    homBi C f g = RELAT_1.comp (homRight C f (CAT_1.dom C g)) (homLeft C (CAT_1.dom C f) g) := by
  have hfn_bi := (homBi_isFunctionOf hC hf hg).1.1
  have hfn_r := (homRight_isFunctionOf hC hf (a := CAT_1.dom C g)).1.1
  have hfn_l := (homLeft_isFunctionOf hC hg (a := CAT_1.dom C f)).1.1
  have hd_bi : RELAT_1.dom (homBi C f g) = CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_r : RELAT_1.dom (homRight C f (CAT_1.dom C g)) = CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_l : RELAT_1.dom (homLeft C (CAT_1.dom C f) g) = CAT_1.Hom C (CAT_1.dom C f) (CAT_1.dom C g) :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_comp : RELAT_1.dom (RELAT_1.comp (homRight C f (CAT_1.dom C g)) (homLeft C (CAT_1.dom C f) g)) =
                 CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g) := by
    apply TARSKI.extensionality; intro h
    rw [FUNCT_1.th11 hfn_r.2, hd_r, hd_l]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fn_apply_mem (homRight_isFunctionOf hC hf) (th42 hC hf).2 hh⟩⟩
  refine FUNCT_1.th2 hfn_bi (FUNCT_1.comp_isFunction hfn_r hfn_l) (hd_bi.trans hd_comp.symm) (fun h hh => ?_)
  rw [hd_bi] at hh
  have hhf : CAT_1.comp C h f ∈ CAT_1.Hom C (CAT_1.dom C f) (CAT_1.dom C g) := by
    rw [← homRight_apply C hh]; exact fn_apply_mem (homRight_isFunctionOf hC hf) (th42 hC hf).2 hh
  rw [homBi_apply C hh, FUNCT_1.th12 hfn_r.2 hfn_l.2 (hd_comp.symm ▸ hh),
      homRight_apply C hh, homLeft_apply C hhf]
  rcases CAT_1.mem_Hom.mp hh with ⟨hhM, hhDom, hhCod⟩
  exact (hC.2.2.2.2.1 f h g hf hhM hg hhCod.symm hhDom).symm

/-- Mizar ENS_1:56: cod g = dom f ∧ dom g' = cod f' → hom(f (*) g, g' (*) f') = hom(g, g') * hom(f, f'). -/
theorem th56 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f g f' g' : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hf' : f' ∈ C.carrier') (hg' : g' ∈ C.carrier')
    (h1 : CAT_1.cod C g = CAT_1.dom C f) (h2 : CAT_1.dom C g' = CAT_1.cod C f') :
    homBi C (CAT_1.comp C f g) (CAT_1.comp C g' f') = RELAT_1.comp (homBi C f f') (homBi C g g') := by
  have hfg := CAT_1.comp_mem ((hC.2.2.1 g f hg hf).mpr h1.symm)
  have hg'f' := CAT_1.comp_mem ((hC.2.2.1 f' g' hf' hg').mpr h2)
  have htr1 := hC.2.2.2.1 g f hg hf h1.symm
  have htr2 := hC.2.2.2.1 f' g' hf' hg' h2
  have hfn_lhs := (homBi_isFunctionOf hC hfg hg'f').1.1
  have hfn_1 := (homBi_isFunctionOf hC hf hf').1.1
  have hfn_2 := (homBi_isFunctionOf hC hg hg').1.1
  have hd_lhs : RELAT_1.dom (homBi C (CAT_1.comp C f g) (CAT_1.comp C g' f')) =
                CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C f') :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1.trans (by rw [htr1.2, htr2.1])
  have hd_1 : RELAT_1.dom (homBi C f f') = CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C f') :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_2 : RELAT_1.dom (homBi C g g') = CAT_1.Hom C (CAT_1.cod C g) (CAT_1.dom C g') :=
    (Classical.choose_spec (FUNCT_1.sch_Lambda _ _)).2.1
  have hd_comp : RELAT_1.dom (RELAT_1.comp (homBi C f f') (homBi C g g')) =
                 CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C f') := by
    apply TARSKI.extensionality; intro h
    rw [FUNCT_1.th11 hfn_1.2, hd_1, hd_2, h1, h2]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fn_apply_mem (homBi_isFunctionOf hC hf hf') (th51 hC hf hf') hh⟩⟩
  refine FUNCT_1.th2 hfn_lhs (FUNCT_1.comp_isFunction hfn_1 hfn_2) (hd_lhs.trans hd_comp.symm) (fun h hh => ?_)
  rw [hd_lhs] at hh
  have hmid : CAT_1.comp C (CAT_1.comp C f' h) f ∈ CAT_1.Hom C (CAT_1.cod C g) (CAT_1.dom C g') := by
    rw [← homBi_apply C hh, h1, h2]; exact fn_apply_mem (homBi_isFunctionOf hC hf hf') (th51 hC hf hf') hh
  rw [homBi_apply C (by rw [htr1.2, htr2.1]; exact hh),
      FUNCT_1.th12 hfn_1.2 hfn_2.2 (hd_comp.symm ▸ hh),
      homBi_apply C hh, homBi_apply C hmid]
  rcases CAT_1.mem_Hom.mp hh with ⟨hhM, hhDom, hhCod⟩
  have hf'h := CAT_1.comp_mem ((hC.2.2.1 h f' hhM hf').mpr hhCod.symm)
  have htr_f'h := hC.2.2.2.1 h f' hhM hf' hhCod.symm
  have hg'f'h_eq : CAT_1.comp C (CAT_1.comp C g' f') h = CAT_1.comp C g' (CAT_1.comp C f' h) :=
    (hC.2.2.2.2.1 h f' g' hhM hf' hg' h2 hhCod.symm).symm
  have hg'_f'h := CAT_1.comp_mem ((hC.2.2.1 _ g' hf'h hg').mpr (h2.trans htr_f'h.2.symm))
  have htr_g'_f'h := hC.2.2.2.1 _ g' hf'h hg' (h2.trans htr_f'h.2.symm)
  rw [hg'f'h_eq,
      hC.2.2.2.2.1 g f _ hg hf hg'_f'h (htr_g'_f'h.1.trans (htr_f'h.1.trans hhDom)) h1.symm,
      hC.2.2.2.2.1 f _ g' hf hf'h hg' (h2.trans htr_f'h.2.symm) (htr_f'h.1.trans hhDom)]

/-- Mizar ENS_1:def 24: hom??(C) : [:C, C:].carrier' → Maps(Hom(C)). -/
noncomputable def homBifunctor (C : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product C.carrier' C.carrier')
    (fun p => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C (XTUPLE_0.fst p)) (CAT_1.dom C (XTUPLE_0.snd p)))
                                       (CAT_1.Hom C (CAT_1.dom C (XTUPLE_0.fst p)) (CAT_1.cod C (XTUPLE_0.snd p))))
      (homBi C (XTUPLE_0.fst p) (XTUPLE_0.snd p))))

theorem homBifunctor_apply (C : CAT_1.CatStr.{u}) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    FUNCT_1.apply (homBifunctor C) (TARSKI.pair f g) =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
                               (CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C g)))
        (homBi C f g) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product C.carrier' C.carrier')
    (fun p => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C (XTUPLE_0.fst p)) (CAT_1.dom C (XTUPLE_0.snd p)))
                                       (CAT_1.Hom C (CAT_1.dom C (XTUPLE_0.fst p)) (CAT_1.cod C (XTUPLE_0.snd p))))
      (homBi C (XTUPLE_0.fst p) (XTUPLE_0.snd p))))
  unfold homBifunctor
  rw [hspec.2.2 _ ((ZFMISC_1.th87).mpr ⟨hf, hg⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem homBifunctor_isFunctionOf {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    FUNCT_2.isFunctionOf (homBifunctor C) (ZFMISC_1.product C.carrier' C.carrier') (MapsV (HomSet C)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product C.carrier' C.carrier')
    (fun p => TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C (XTUPLE_0.fst p)) (CAT_1.dom C (XTUPLE_0.snd p)))
                                       (CAT_1.Hom C (CAT_1.dom C (XTUPLE_0.fst p)) (CAT_1.cod C (XTUPLE_0.snd p))))
      (homBi C (XTUPLE_0.fst p) (XTUPLE_0.snd p))))
  refine fn_isFunctionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨p, hp, rfl⟩
  rw [hspec.2.1] at hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
  rw [hspec.2.2 _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th52 hC hf hg

/-- Mizar ENS_1:57: hom?-(a) = (curry (hom??(C))).(id a) ∧ hom-?(a) = (curry' (hom??(C))).(id a). -/
theorem th57 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    homCov C a = FUNCT_1.apply (FUNCT_5.curry (homBifunctor C)) (CAT_1.idM C a) ∧
      homContra C a = FUNCT_1.apply (FUNCT_5.curry' (homBifunctor C)) (CAT_1.idM C a) := by
  have hMne := MapsV_nonempty (HomSet_nonempty hC.1)
  have hbi := homBifunctor_isFunctionOf hC
  have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 ha).1
  have hPne : ZFMISC_1.product C.carrier' C.carrier' ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem ((ZFMISC_1.th87).mpr ⟨hid.1, hid.1⟩)
  constructor
  · have hcov := homCov_isFunctionOf hC ha
    have hdom_c : CAT_1.idM C a ∈ RELAT_1.dom (FUNCT_5.curry (homBifunctor C)) := by
      rw [(FUNCT_5.th24 hPne (hbi.2.1 hMne)).1]; exact hid.1
    have hfn_r := FUNCT_5.th30 hdom_c
    have hd_r : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry (homBifunctor C)) (CAT_1.idM C a)) = C.carrier' := by
      rw [(FUNCT_5.th31 hbi.1.1 hdom_c rfl).1]
      apply TARSKI.extensionality; intro f
      rw [FUNCT_5.currySliceDom_iff, hbi.2.1 hMne, ZFMISC_1.th87]
      exact ⟨fun h => h.2, fun hf => ⟨hid.1, hf⟩⟩
    refine FUNCT_1.th2 hcov.1.1 hfn_r ((hcov.2.1 hMne).trans hd_r.symm) (fun f hf => ?_)
    rw [hcov.2.1 hMne] at hf
    rw [homCov_apply C hf, ← FUNCT_5.th69 hMne hbi hid.1 hf, homBifunctor_apply C hid.1 hf,
        hid.2.1, hid.2.2, (th53 hC ha hf).1]
  · have hcon := homContra_isFunctionOf hC ha
    rcases FUNCT_5.th32 hbi.1.1 hPne (hbi.2.1 hMne) hid.1 with ⟨g, hgfn, hgeq, hgdom, _⟩
    rw [hgeq]
    refine FUNCT_1.th2 hcon.1.1 hgfn ((hcon.2.1 hMne).trans hgdom.symm) (fun f hf => ?_)
    rw [hcon.2.1 hMne] at hf
    rw [homContra_apply C hf, ← hgeq, ← FUNCT_5.th70 hMne hbi hf hid.1, homBifunctor_apply C hf hid.1,
        hid.2.1, hid.2.2, (th53 hC ha hf).2]

/-- Mizar ENS_1:58: Hom(C) ⊆ V → hom??(C) is a Functor of [:C opp, C:], Ens(V). -/
theorem th58 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) :
    CAT_1.isFunctor (CAT_2.prodCat (OPPCAT_1.oppCat_isCategory hC) hC) (Ens V) (homBifunctor C) := by
  have hCopp := OPPCAT_1.oppCat_isCategory hC
  have hVne : V ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 (HomSet_nonempty hC.1) with ⟨H, hH⟩; exact ne_empty_of_mem (hHV H hH)
  have hMne := MapsV_nonempty (HomSet_nonempty hC.1)
  have hbi0 := homBifunctor_isFunctionOf hC
  have hfn : FUNCT_2.isFunctionOf (homBifunctor C)
      (CAT_2.prodCat hCopp hC).carrier' (MapsV V) :=
    fn_isFunctionOf_of hbi0.1.1 (hbi0.2.1 hMne)
      (fun y hy => th7 hHV y (by rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩; exact ((ZFMISC_1.th87).mp (hbi0.1.2 _ hxy)).2))
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro ab hab
    rcases (ZFMISC_1.def2 _ _ ab).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hida := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 ha).1)
    have hidb := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hb).1)
    refine ⟨CAT_1.Hom C a b, hHV _ (th41 ha hb), ?_⟩
    rw [CAT_2.th31 hCopp hC ha hb, ← OPPCAT_1.th20 hC ha, homBifunctor_apply C hida.1 hidb.1,
        hida.2.1, hida.2.2, hidb.2.1, hidb.2.2, th54 hC ha hb, th29 hVne (hHV _ (th41 ha hb))]
    rfl
  · intro fg hfg
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    have hdmf := CAT_1.dom_mem hC.1 hf
    have hcmf := CAT_1.cod_mem hC.1 hf
    have hdmg := CAT_1.dom_mem hC.1 hg
    have hcmg := CAT_1.cod_mem hC.1 hg
    have hfgM : FUNCT_1.apply (homBifunctor C) (TARSKI.pair f g) ∈ MapsV V :=
      th7 hHV _ (by rw [homBifunctor_apply C hf hg]; exact th52 hC hf hg)
    rw [(CAT_2.th28 hCopp hC hf hg).1, (CAT_2.th28 hCopp hC hf hg).2,
        OPPCAT_1.oppCat_dom hC hf, OPPCAT_1.oppCat_cod hC hf,
        CAT_2.th31 hCopp hC hcmf hdmg, CAT_2.th31 hCopp hC hdmf hcmg,
        ← OPPCAT_1.th20 hC hcmf, ← OPPCAT_1.th20 hC hdmf,
        (th26 hfgM).1, (th26 hfgM).2, homBifunctor_apply C hf hg]
    have h1 := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcmf).1
    have h2 := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdmg).1
    have h3 := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdmf).1
    have h4 := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcmg).1
    rw [homBifunctor_apply C h1.1 h2.1, homBifunctor_apply C h3.1 h4.1,
        h1.2.1, h1.2.2, h2.2.1, h2.2.2, h3.2.1, h3.2.2, h4.2.1, h4.2.2,
        th54 hC hcmf hdmg, th54 hC hdmf hcmg]
    unfold mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        th29 hVne (hHV _ (th41 hcmf hdmg)), th29 hVne (hHV _ (th41 hdmf hcmg))]
    exact ⟨rfl, rfl⟩
  · intro fg1 fg2 hfg1 hfg2 hdom
    have hP := CAT_2.prodCat_isCategory hCopp hC
    have hdc := (hP.2.2.1 fg1 fg2 hfg1 hfg2).mp hdom
    rcases (ZFMISC_1.def2 _ _ fg1).mp hfg1 with ⟨f, f', hf, hf', rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg2).mp hfg2 with ⟨g, g', hg, hg', rfl⟩
    rw [(CAT_2.th28 hCopp hC hg hg').1, (CAT_2.th28 hCopp hC hf hf').2] at hdc
    rcases XTUPLE_0.th1 hdc with ⟨hd1, hd2⟩
    rw [OPPCAT_1.oppCat_dom hC hg, OPPCAT_1.oppCat_cod hC hf] at hd1
    have hcompP : CAT_1.comp (CAT_2.prodCat hCopp hC) (TARSKI.pair g g') (TARSKI.pair f f') =
                  TARSKI.pair (CAT_1.comp C f g) (CAT_1.comp C g' f') := by
      have hdo : CAT_1.dom (OPPCAT_1.oppCat C) g = CAT_1.cod (OPPCAT_1.oppCat C) f := by
        rw [OPPCAT_1.oppCat_dom hC hg, OPPCAT_1.oppCat_cod hC hf]; exact hd1
      rw [CAT_2.th29 hCopp hC hf hg hf' hg' hdo hd2, OPPCAT_1.oppCat_comp_eq hC hf hg hdo]
    have hfg := CAT_1.comp_mem ((hC.2.2.1 g f hg hf).mpr hd1.symm)
    have hg'f' := CAT_1.comp_mem ((hC.2.2.1 f' g' hf' hg').mpr hd2)
    have htr1 := hC.2.2.2.1 g f hg hf hd1.symm
    have htr2 := hC.2.2.2.1 f' g' hf' hg' hd2
    have hM1 : FUNCT_1.apply (homBifunctor C) (TARSKI.pair f f') ∈ MapsV V :=
      th7 hHV _ (by rw [homBifunctor_apply C hf hf']; exact th52 hC hf hf')
    have hM2 : FUNCT_1.apply (homBifunctor C) (TARSKI.pair g g') ∈ MapsV V :=
      th7 hHV _ (by rw [homBifunctor_apply C hg hg']; exact th52 hC hg hg')
    have hdcE : CAT_1.dom (Ens V) (FUNCT_1.apply (homBifunctor C) (TARSKI.pair g g')) =
                CAT_1.cod (Ens V) (FUNCT_1.apply (homBifunctor C) (TARSKI.pair f f')) := by
      rw [(th26 hM2).1, (th26 hM1).2, homBifunctor_apply C hg hg', homBifunctor_apply C hf hf']
      unfold mapDom mapCod
      rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hd1, hd2]
    rw [hcompP, th28 hM1 hM2 hdcE, homBifunctor_apply C hfg hg'f',
        homBifunctor_apply C hg hg', homBifunctor_apply C hf hf']
    unfold compMap mapDom mapCod
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.snd_pair, htr1.1, htr1.2, htr2.1, htr2.2,
        th56 hC hf hg hf' hg' hd1 hd2]

/-- Mizar ENS_1:def 25: hom?-(V, a) = hom?-(a). -/
noncomputable abbrev homCovF (C : CAT_1.CatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} := homCov C a

/-- Mizar ENS_1:def 26: hom-?(V, a) = hom-?(a). -/
noncomputable abbrev homContraF (C : CAT_1.CatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} := homContra C a

/-- Mizar ENS_1:def 27: hom??(V, C) = hom??(C). -/
noncomputable abbrev homBifunctorF (C : CAT_1.CatStr.{u}) : TarskiSet.{u} := homBifunctor C

/-- Mizar ENS_1:59: (hom?-(V, a)).f = [[Hom(a, dom f), Hom(a, cod f)], hom(a, f)]. -/
theorem th59 (C : CAT_1.CatStr.{u}) {a f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    FUNCT_1.apply (homCovF C a) f =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C a (CAT_1.dom C f)) (CAT_1.Hom C a (CAT_1.cod C f))) (homLeft C a f) :=
  homCov_apply C hf

/-- Mizar ENS_1:60: (Obj (hom?-(V, a))).b = Hom(a, b). -/
theorem th60 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C (Ens V) (homCovF C a)) b = CAT_1.Hom C a b := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hHV _ (th41 ha hb))
  have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hb).1
  refine CAT_1.th67 (Ens_isCategory hVne) (th49 hC hHV ha) hb (hHV _ (th41 ha hb)) ?_
  rw [homCov_apply C hid.1, hid.2.1, hid.2.2, th43 hC ha hb, th29 hVne (hHV _ (th41 ha hb))]
  rfl

/-- Mizar ENS_1:61: (hom-?(V, a)).f = [[Hom(cod f, a), Hom(dom f, a)], hom(f, a)]. -/
theorem th61 (C : CAT_1.CatStr.{u}) {a f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    FUNCT_1.apply (homContraF C a) f =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) a) (CAT_1.Hom C (CAT_1.dom C f) a)) (homRight C f a) :=
  homContra_apply C hf

/-- Mizar ENS_1:62: (Obj (hom-?(V, a))).b = Hom(b, a). -/
theorem th62 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (OPPCAT_1.oppCat C) (Ens V) (homContraF C a)) b = CAT_1.Hom C b a := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hHV _ (th41 hb ha))
  have hCopp := OPPCAT_1.oppCat_isCategory hC
  have hF : CAT_1.isFunctor (OPPCAT_1.oppCat C) (Ens V) (homContraF C a) := by
    have hc := th50 hC hHV ha
    refine ⟨hc.1, ?_, ?_, ?_⟩
    · intro c hcC
      rcases hc.2.1 c hcC with ⟨d, hd, heq⟩
      exact ⟨d, hd, by rw [← OPPCAT_1.th20 hC hcC]; exact heq⟩
    · intro f hf
      have h := hc.2.2.1 f hf
      rw [OPPCAT_1.oppCat_dom hC hf, OPPCAT_1.oppCat_cod hC hf, ← OPPCAT_1.th20 hC (CAT_1.cod_mem hC.1 hf),
          ← OPPCAT_1.th20 hC (CAT_1.dom_mem hC.1 hf)]
      exact ⟨h.2, h.1⟩
    · intro f g hf hg hdom
      have hdo := (hCopp.2.2.1 f g hf hg).mp hdom
      have hdc : CAT_1.dom C f = CAT_1.cod C g := by
        rw [OPPCAT_1.oppCat_dom hC hg, OPPCAT_1.oppCat_cod hC hf] at hdo; exact hdo.symm
      rw [OPPCAT_1.oppCat_comp_eq hC hf hg hdo]
      exact hc.2.2.2 g f hg hf hdc
  have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hb).1
  refine CAT_1.th67 (Ens_isCategory hVne) hF hb (hHV _ (th41 hb ha)) ?_
  rw [← OPPCAT_1.th20 hC hb, homContra_apply C hid.1, hid.2.1, hid.2.2, th44 hC ha hb,
      th29 hVne (hHV _ (th41 hb ha))]
  rfl

/-- Mizar ENS_1:63: hom??(V, C).[f opp, g] = [[Hom(cod f, dom g), Hom(dom f, cod g)], hom(f, g)]. -/
theorem th63 (C : CAT_1.CatStr.{u}) {f g : TarskiSet.{u}} (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    FUNCT_1.apply (homBifunctorF C) (TARSKI.pair f g) =
      TARSKI.pair (TARSKI.pair (CAT_1.Hom C (CAT_1.cod C f) (CAT_1.dom C g))
                               (CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C g)))
        (homBi C f g) :=
  homBifunctor_apply C hf hg

/-- Mizar ENS_1:64: (Obj (hom??(V, C))).[a opp, b] = Hom(a, b). -/
theorem th64 {V : TarskiSet.{u}} {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hHV : HomSet C ⊆ V) {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (CAT_2.prodCat (OPPCAT_1.oppCat_isCategory hC) hC) (Ens V) (homBifunctorF C))
      (TARSKI.pair a b) = CAT_1.Hom C a b := by
  have hVne : V ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hHV _ (th41 ha hb))
  have hCopp := OPPCAT_1.oppCat_isCategory hC
  have hida := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 ha).1
  have hidb := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hb).1
  refine CAT_1.th67 (Ens_isCategory hVne) (th58 hC hHV) ((ZFMISC_1.th87).mpr ⟨ha, hb⟩) (hHV _ (th41 ha hb)) ?_
  rw [CAT_2.th31 hCopp hC ha hb, ← OPPCAT_1.th20 hC ha, homBifunctor_apply C hida.1 hidb.1,
      hida.2.1, hida.2.2, hidb.2.1, hidb.2.2, th54 hC ha hb, th29 hVne (hHV _ (th41 ha hb))]
  rfl

/-- Mizar ENS_1:65: hom??(V, C) ?- (a opp) = hom?-(V, a). -/
theorem th65 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    FUNCT_1.apply (FUNCT_5.curry (homBifunctorF C)) (CAT_1.idM (OPPCAT_1.oppCat C) a) = homCovF C a := by
  rw [← OPPCAT_1.th20 hC ha]
  exact (th57 hC ha).1.symm

/-- Mizar ENS_1:66: hom??(V, C) -? a = hom-?(V, a). -/
theorem th66 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    FUNCT_1.apply (FUNCT_5.curry' (homBifunctorF C)) (CAT_1.idM C a) = homContraF C a :=
  (th57 hC ha).2.symm

end ENS_1

end
