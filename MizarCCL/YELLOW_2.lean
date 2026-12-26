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
public import MizarCCL.WELLORD1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.WAYBEL_0
public import MizarCCL.QUANTAL1

@[expose] public section

/-!
# YELLOW_2: Complete Lattices (CCL Chapter 0, Section 2)

Translation of Mizar MML article `YELLOW_2` (index 239 of 368).
Covers basic order and subrelstr facts, pointwise order on functions, image
subrelstrs, monotone/idempotent maps, characterizations of complete lattices,
the Knaster-Tarski fixed-point theorem, infs/sups-inheriting sublattices,
the lattice of ideals `InclPoset (Ids L)`, `SupMap`, `IdsMap`, and
indexed suprema/infima.
-/

namespace YELLOW_2

universe u

open ORDERS_2 (RelStr)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem not_xboole_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun h =>
  hne (TARSKI.extensionality fun w => ⟨fun hw => (h ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun w =>
    ⟨fun hw => (h ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem full_subrelstr_isPoset {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hS : YELLOW_0.isSubRelStr L S) (hSf : YELLOW_0.isFull L S) :
    ORDERS_2.isPoset S :=
  ⟨fun x hx => YELLOW_0.th60 hSf (hP.1 x (hS.1 x hx)) hx hx,
   fun x y z hx hy hz hxy hyz =>
     YELLOW_0.th60 hSf (hP.2.1 x y z (hS.1 x hx) (hS.1 y hy) (hS.1 z hz)
       (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyz)) hx hz,
   fun x y hx hy hxy hyx =>
     hP.2.2 x y (hS.1 x hx) (hS.1 y hy) (YELLOW_0.th59 hS hxy) (YELLOW_0.th59 hS hyx)⟩

private theorem subrelstr_isSubRelStr {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    YELLOW_0.isSubRelStr L (YELLOW_0.subrelstr L X) :=
  ⟨hX, fun p hp => ((XBOOLE_0.def4 L.InternalRel (ZFMISC_1.product X X) p).mp hp).1⟩

private theorem subrelstr_isFull (L : RelStr.{u}) (X : TarskiSet.{u}) :
    YELLOW_0.isFull L (YELLOW_0.subrelstr L X) := rfl

private theorem sup_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 h).1

private theorem inf_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf X L ∈ L.carrier := (YELLOW_0.def10 h).1

private theorem posetJoin_mem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetJoin L a b ∈ L.carrier := (LATTICE3.posetJoin_spec hS ha hb).1

private theorem posetMeet_mem {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetMeet L a b ∈ L.carrier := (LATTICE3.posetMeet_spec hI ha hb).1

private theorem fun_rng_sub {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.rng f ⊆ B := fun y hy => by
  obtain ⟨x, hp⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hp)).2

private theorem fun_dom_eq {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = A :=
  ((FUNCT_2.def1 f A B).mp hf.2).1 hB

private theorem fun_apply_mem {A B f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hxdom : x ∈ RELAT_1.dom f := (fun_dom_eq hf hB) ▸ hx
  have hrng : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hxdom, rfl⟩
  exact fun_rng_sub hf _ hrng

/-! ## Basic Facts -/

/-- Mizar `YELLOW_2:1`: `X ⊆ downarrow x ↔ X is_<=_than x`. -/
theorem th1 {L : RelStr.{u}} {x X : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hX : X ⊆ L.carrier) :
    X ⊆ WAYBEL_0.downarrowPt L x ↔ LATTICE3.isSetLEThan L X x := by
  constructor
  · intro hsub b hbL hbX
    exact (WAYBEL_0.th17 hx hbL).mp (hsub b hbX)
  · intro hle b hbX
    exact (WAYBEL_0.th17 hx (hX b hbX)).mpr (hle b (hX b hbX) hbX)

/-- Mizar `YELLOW_2:2`: `X ⊆ uparrow x ↔ x is_<=_than X`. -/
theorem th2 {L : RelStr.{u}} {x X : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hX : X ⊆ L.carrier) :
    X ⊆ WAYBEL_0.uparrowPt L x ↔ LATTICE3.isLEThan L x X := by
  constructor
  · intro hsub b hbL hbX
    exact (WAYBEL_0.th18 hx hbL).mp (hsub b hbX)
  · intro hle b hbX
    exact (WAYBEL_0.th18 hx (hX b hbX)).mpr (hle b (hX b hbX) hbX)

/-- Mizar `YELLOW_2:3`: supremum of a union equals join of suprema. -/
theorem th3 {L : RelStr.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {X Y : TarskiSet.{u}}
    (hexX : YELLOW_0.exSupOf X L) (hexY : YELLOW_0.exSupOf Y L) :
    YELLOW_0.exSupOf (X ∪ Y) L ∧
      YELLOW_0.sup (X ∪ Y) L = LATTICE3.posetJoin L (YELLOW_0.sup X L) (YELLOW_0.sup Y L) := by
  have hXm := sup_mem hexX
  have hYm := sup_mem hexY
  have hsX := (YELLOW_0.th30 ha hXm X).mp ⟨rfl, hexX⟩
  have hsY := (YELLOW_0.th30 ha hYm Y).mp ⟨rfl, hexY⟩
  have hJm := posetJoin_mem hS hXm hYm
  have hJchar := (YELLOW_0.th22 ha hS hXm hYm hJm).mp rfl
  have hleXY : LATTICE3.isSetLEThan L (X ∪ Y)
      (LATTICE3.posetJoin L (YELLOW_0.sup X L) (YELLOW_0.sup Y L)) := by
    intro b hbL hbU
    rcases (XBOOLE_0.def3 X Y b).mp hbU with hbX | hbY
    · exact ht b (YELLOW_0.sup X L) _ hbL hXm hJm (hsX.1 b hbL hbX) hJchar.1
    · exact ht b (YELLOW_0.sup Y L) _ hbL hYm hJm (hsY.1 b hbL hbY) hJchar.2.1
  have hleast : ∀ c, c ∈ L.carrier → LATTICE3.isSetLEThan L (X ∪ Y) c →
      ORDERS_2.le L (LATTICE3.posetJoin L (YELLOW_0.sup X L) (YELLOW_0.sup Y L)) c := by
    intro c hcL hcU
    have hcX : ORDERS_2.le L (YELLOW_0.sup X L) c :=
      hsX.2 c hcL fun b hbL hbX => hcU b hbL ((XBOOLE_0.def3 X Y b).mpr (Or.inl hbX))
    have hcY : ORDERS_2.le L (YELLOW_0.sup Y L) c :=
      hsY.2 c hcL fun b hbL hbY => hcU b hbL ((XBOOLE_0.def3 X Y b).mpr (Or.inr hbY))
    exact hJchar.2.2 c hcL hcX hcY
  have hres := (YELLOW_0.th30 ha hJm (X ∪ Y)).mpr ⟨hleXY, hleast⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `YELLOW_2:4`: infimum of a union equals meet of infima. -/
theorem th4 {L : RelStr.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {X Y : TarskiSet.{u}}
    (hexX : YELLOW_0.exInfOf X L) (hexY : YELLOW_0.exInfOf Y L) :
    YELLOW_0.exInfOf (X ∪ Y) L ∧
      YELLOW_0.inf (X ∪ Y) L = LATTICE3.posetMeet L (YELLOW_0.inf X L) (YELLOW_0.inf Y L) := by
  have hXm := inf_mem hexX
  have hYm := inf_mem hexY
  have hiX := (YELLOW_0.th31 ha hXm X).mp ⟨rfl, hexX⟩
  have hiY := (YELLOW_0.th31 ha hYm Y).mp ⟨rfl, hexY⟩
  have hMm := posetMeet_mem hI hXm hYm
  have hMchar := (YELLOW_0.th23 ha hI hXm hYm hMm).mp rfl
  have hleXY : LATTICE3.isLEThan L
      (LATTICE3.posetMeet L (YELLOW_0.inf X L) (YELLOW_0.inf Y L)) (X ∪ Y) := by
    intro b hbL hbU
    rcases (XBOOLE_0.def3 X Y b).mp hbU with hbX | hbY
    · exact ht _ (YELLOW_0.inf X L) b hMm hXm hbL hMchar.1 (hiX.1 b hbL hbX)
    · exact ht _ (YELLOW_0.inf Y L) b hMm hYm hbL hMchar.2.1 (hiY.1 b hbL hbY)
  have hgreatest : ∀ c, c ∈ L.carrier → LATTICE3.isLEThan L c (X ∪ Y) →
      ORDERS_2.le L c (LATTICE3.posetMeet L (YELLOW_0.inf X L) (YELLOW_0.inf Y L)) := by
    intro c hcL hcU
    have hcX : ORDERS_2.le L c (YELLOW_0.inf X L) :=
      hiX.2 c hcL fun b hbL hbX => hcU b hbL ((XBOOLE_0.def3 X Y b).mpr (Or.inl hbX))
    have hcY : ORDERS_2.le L c (YELLOW_0.inf Y L) :=
      hiY.2 c hcL fun b hbL hbY => hcU b hbL ((XBOOLE_0.def3 X Y b).mpr (Or.inr hbY))
    exact hMchar.2.2 c hcL hcX hcY
  have hres := (YELLOW_0.th31 ha hMm (X ∪ Y)).mpr ⟨hleXY, hgreatest⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `YELLOW_2:5` (`Th5`): monotonicity of `R |_2 X`. -/
theorem th5 {R X Y : TarskiSet.{u}} (hsub : X ⊆ Y) :
    WELLORD1.restrict2 R X ⊆ WELLORD1.restrict2 R Y := by
  intro p hp
  have h1 := (XBOOLE_0.def4 R (ZFMISC_1.product X X) p).mp hp
  have h2 := ZFMISC_1.th96 hsub hsub p h1.2
  exact (XBOOLE_0.def4 R (ZFMISC_1.product Y Y) p).mpr ⟨h1.1, h2⟩

/-- Mizar `YELLOW_2:6`: full subrelstrs with nested carriers have nested internal relations. -/
theorem th6 {L S T : RelStr.{u}}
    (hSf : YELLOW_0.isFull L S) (hTf : YELLOW_0.isFull L T)
    (hsub : S.carrier ⊆ T.carrier) : S.InternalRel ⊆ T.InternalRel := by
  rw [hSf, hTf]
  exact th5 hsub

/-- Mizar `YELLOW_2:7` (`Th7`): directed/filtered subsets of a subrelstr are directed/filtered in `L`. -/
theorem th7 {L S : RelStr.{u}} (hS : YELLOW_0.isSubRelStr L S) {X : TarskiSet.{u}} :
    ((X ⊆ S.carrier ∧ WAYBEL_0.isDirected S X) → X ⊆ L.carrier ∧ WAYBEL_0.isDirected L X) ∧
    ((X ⊆ S.carrier ∧ WAYBEL_0.isFiltered S X) → X ⊆ L.carrier ∧ WAYBEL_0.isFiltered L X) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hX, hd⟩
    refine ⟨XBOOLE_1.th1 hX hS.1, fun x y _ _ hxX hyX => ?_⟩
    obtain ⟨z, hzS, hzX, hxz, hyz⟩ := hd x y (hX x hxX) (hX y hyX) hxX hyX
    exact ⟨z, hS.1 z hzS, hzX, YELLOW_0.th59 hS hxz, YELLOW_0.th59 hS hyz⟩
  · rintro ⟨hX, hf⟩
    refine ⟨XBOOLE_1.th1 hX hS.1, fun x y _ _ hxX hyX => ?_⟩
    obtain ⟨z, hzS, hzX, hzx, hzy⟩ := hf x y (hX x hxX) (hX y hyX) hxX hyX
    exact ⟨z, hS.1 z hzS, hzX, YELLOW_0.th59 hS hzx, YELLOW_0.th59 hS hzy⟩

/-- Mizar `YELLOW_2:8`: directed/filtered subsets transfer between nested full subrelstrs. -/
theorem th8 {L S T : RelStr.{u}}
    (hSf : YELLOW_0.isFull L S) (hTf : YELLOW_0.isFull L T)
    (hsub : S.carrier ⊆ T.carrier) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    X ⊆ T.carrier ∧
      (WAYBEL_0.isFiltered S X → WAYBEL_0.isFiltered T X) ∧
      (WAYBEL_0.isDirected S X → WAYBEL_0.isDirected T X) := by
  have hrel : S.InternalRel ⊆ T.InternalRel := th6 hSf hTf hsub
  refine ⟨XBOOLE_1.th1 hX hsub, ?_, ?_⟩
  · intro hf x y _ _ hxX hyX
    obtain ⟨z, hzS, hzX, hzx, hzy⟩ := hf x y (hX x hxX) (hX y hyX) hxX hyX
    exact ⟨z, hsub z hzS, hzX, hrel _ hzx, hrel _ hzy⟩
  · intro hd x y _ _ hxX hyX
    obtain ⟨z, hzS, hzX, hxz, hyz⟩ := hd x y (hX x hxX) (hX y hyX) hxX hyX
    exact ⟨z, hsub z hzS, hzX, hrel _ hxz, hrel _ hyz⟩

/-! ## Pointwise Order on Functions and Image SubRelStr -/

/-- Mizar `YELLOW_2:def 1` (`Def1`): pointwise order `f <= g` for functions `J → L.carrier`. -/
def funcLe (J : TarskiSet.{u}) (L : RelStr.{u}) (f g : TarskiSet.{u}) : Prop :=
  ∀ j, j ∈ J → ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧
    a = FUNCT_1.apply f j ∧ b = FUNCT_1.apply g j ∧ ORDERS_2.le L a b

/-- Mizar `YELLOW_2:9`: pointwise order between functions `L → M`. -/
theorem th9 {L M : RelStr.{u}} (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hg : FUNCT_2.isFunctionOf g L.carrier M.carrier) :
    funcLe L.carrier M f g ↔
      ∀ x, x ∈ L.carrier → ORDERS_2.le M (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  constructor
  · intro h x hx
    obtain ⟨a, b, _, _, rfl, rfl, hab⟩ := h x hx
    exact hab
  · intro h x hx
    exact ⟨FUNCT_1.apply f x, FUNCT_1.apply g x,
      fun_apply_mem hf hMne hx, fun_apply_mem hg hMne hx, rfl, rfl, h x hx⟩

/-- Mizar `YELLOW_2:def 2`: `Image f = subrelstr (rng f)`. -/
noncomputable def Image (M : RelStr.{u}) (f : TarskiSet.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr M (RELAT_1.rng f)

/-- Mizar `YELLOW_2:10`: every element of `Image f` is `f.x` for some `x ∈ L`. -/
theorem th10 {L M : RelStr.{u}} (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hy : y ∈ (Image M f).carrier) :
    ∃ x, x ∈ L.carrier ∧ FUNCT_1.apply f x = y := by
  obtain ⟨x, hxdom, hxy⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
  rw [fun_dom_eq hf hMne] at hxdom
  exact ⟨x, hxdom, hxy.symm⟩

/-- Cluster registration: `subrelstr X` is non-empty for non-empty `X`. -/
theorem subrelstr_nonempty {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ STRUCT_0.isEmpty (YELLOW_0.subrelstr L X).toOneSorted := hX

/-- Cluster registration: `Image f` is non-empty when `L` and `M` are non-empty. -/
theorem Image_nonempty {L M : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier) :
    ¬ STRUCT_0.isEmpty (Image M f).toOneSorted := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hLne
  intro hemp
  have hmem : FUNCT_1.apply f x ∈ (Image M f).carrier :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (fun_dom_eq hf hMne) ▸ hx, rfl⟩
  rw [hemp] at hmem
  exact not_mem_empty _ hmem

/-! ## Monotone and Idempotent Functions -/

/-- Mizar `YELLOW_2:11`: `id L` is monotone. -/
theorem th11 (L : RelStr.{u}) :
    ORDERS_3.isMonotone L L (RELAT_1.id L.carrier) := by
  intro x y hx hy hxy
  rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  exact hxy

/-- Mizar `YELLOW_2:12`: composition of monotone functions is monotone. -/
theorem th12 {L M N : RelStr.{u}}
    (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hg : FUNCT_2.isFunctionOf g M.carrier N.carrier)
    (hfm : ORDERS_3.isMonotone L M f) (hgm : ORDERS_3.isMonotone M N g) :
    ORDERS_3.isMonotone L N (RELAT_1.comp f g) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hMne
  intro x y hx hy hxy
  rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hx), FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hy)]
  exact hgm (FUNCT_1.apply f x) (FUNCT_1.apply f y)
    (fun_apply_mem hf hMne hx) (fun_apply_mem hf hMne hy) (hfm x y hx hy hxy)

/-- Mizar `YELLOW_2:13`: monotone function preserves lower bounds. -/
theorem th13 {L M : RelStr.{u}}
    (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f X x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (_hX : X ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hfm : ORDERS_3.isMonotone L M f) (hle : LATTICE3.isLEThan L x X) :
    LATTICE3.isLEThan M (FUNCT_1.apply f x) (RELAT_1.image f X) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hMne
  intro b _ hbIm
  obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 f X b).mp hbIm
  have hadom : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨b, hap⟩
  have haL : a ∈ L.carrier := hdomf ▸ hadom
  have hfa : FUNCT_1.apply f a = b := ((FUNCT_1.th1 hf.1.1.2).mp hap).2.symm
  rw [← hfa]
  exact hfm x a hx haL (hle a haL haX)

/-- Mizar `YELLOW_2:14`: monotone function preserves upper bounds. -/
theorem th14 {L M : RelStr.{u}}
    (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f X x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (_hX : X ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hfm : ORDERS_3.isMonotone L M f) (hle : LATTICE3.isSetLEThan L X x) :
    LATTICE3.isSetLEThan M (RELAT_1.image f X) (FUNCT_1.apply f x) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hMne
  intro b _ hbIm
  obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 f X b).mp hbIm
  have hadom : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨b, hap⟩
  have haL : a ∈ L.carrier := hdomf ▸ hadom
  have hfa : FUNCT_1.apply f a = b := ((FUNCT_1.th1 hf.1.1.2).mp hap).2.symm
  rw [← hfa]
  exact hfm a x haL hx (hle a haL haX)

/-- Mizar `YELLOW_2:15`: monotone image of a directed subset is directed. -/
theorem th15 {S T : RelStr.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {f X : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (_hX : X ⊆ S.carrier) (hd : WAYBEL_0.isDirected S X)
    (hfm : ORDERS_3.isMonotone S T f) :
    WAYBEL_0.isDirected T (RELAT_1.image f X) := by
  have hdomf : RELAT_1.dom f = S.carrier := fun_dom_eq hf hTne
  intro a b _ _ haIm hbIm
  obtain ⟨x, hxp, hxX⟩ := (RELAT_1.def13 f X a).mp haIm
  obtain ⟨y, hyp, hyX⟩ := (RELAT_1.def13 f X b).mp hbIm
  have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨a, hxp⟩
  have hydom : y ∈ RELAT_1.dom f := (RELAT_1.dom_iff f y).mpr ⟨b, hyp⟩
  have hxS : x ∈ S.carrier := hdomf ▸ hxdom
  have hyS : y ∈ S.carrier := hdomf ▸ hydom
  have hfx : FUNCT_1.apply f x = a := ((FUNCT_1.th1 hf.1.1.2).mp hxp).2.symm
  have hfy : FUNCT_1.apply f y = b := ((FUNCT_1.th1 hf.1.1.2).mp hyp).2.symm
  obtain ⟨z, hzS, hzX, hxz, hyz⟩ := hd x y hxS hyS hxX hyX
  have hzdom : z ∈ RELAT_1.dom f := hdomf ▸ hzS
  have hzp : TARSKI.pair z (FUNCT_1.apply f z) ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hzdom, rfl⟩
  refine ⟨FUNCT_1.apply f z, fun_apply_mem hf hTne hzS,
    (RELAT_1.def13 f X _).mpr ⟨z, hzp, hzX⟩, ?_, ?_⟩
  · rw [← hfx]; exact hfm x z hxS hzS hxz
  · rw [← hfy]; exact hfm y z hyS hzS hyz

/-- Mizar `YELLOW_2:16` (`Th16`): directed-sups-preserving self-map on a `with_suprema Poset` is monotone. -/
theorem th16 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (_hS : LATTICE3.withSuprema L)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L f) :
    ORDERS_3.isMonotone L L f := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hLne
  intro x y hx hy hxy
  let X := TARSKI.upair x y
  have hXsub : X ⊆ L.carrier := fun z hz =>
    ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => by
    have hxX : x ∈ X := (TARSKI.def2 x y x).mpr (Or.inl rfl)
    rw [h] at hxX; exact not_mem_empty x hxX
  have hXdir : WAYBEL_0.isDirected L X := by
    intro a b _ _ haX hbX
    refine ⟨y, hy, (TARSKI.def2 x y y).mpr (Or.inr rfl), ?_, ?_⟩
    · rcases (TARSKI.def2 x y a).mp haX with ha | ha
      · rw [ha]; exact hxy
      · rw [ha]; exact hP.1 y hy
    · rcases (TARSKI.def2 x y b).mp hbX with hb | hb
      · rw [hb]; exact hxy
      · rw [hb]; exact hP.1 y hy
  have hsupX : y = YELLOW_0.sup X L ∧ YELLOW_0.exSupOf X L := by
    apply (YELLOW_0.th30 hP.2.2 hy X).mpr
    refine ⟨fun z _ hzX => ?_, fun b _ hbU => hbU y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩
    rcases (TARSKI.def2 x y z).mp hzX with hz | hz
    · rw [hz]; exact hxy
    · rw [hz]; exact hP.1 y hy
  have hpres := hdsp X hXsub hXne hXdir hsupX.2
  have hsupIm := (YELLOW_0.th30 hP.2.2 (sup_mem hpres.1) (RELAT_1.image f X)).mp ⟨rfl, hpres.1⟩
  have hfxIm : FUNCT_1.apply f x ∈ RELAT_1.image f X :=
    (RELAT_1.def13 f X _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hx, rfl⟩,
      (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
  have hle := hsupIm.1 (FUNCT_1.apply f x) (fun_apply_mem hf hLne hx) hfxIm
  rw [hpres.2, ← hsupX.1] at hle
  exact hle

/-- Mizar `YELLOW_2:17`: filtered-infs-preserving self-map on a `with_infima Poset` is monotone. -/
theorem th17 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (_hI : LATTICE3.withInfima L)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hfip : WAYBEL_0.isFilteredInfsPreserving L L f) :
    ORDERS_3.isMonotone L L f := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hLne
  intro x y hx hy hxy
  let X := TARSKI.upair x y
  have hXsub : X ⊆ L.carrier := fun z hz =>
    ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => by
    have hxX : x ∈ X := (TARSKI.def2 x y x).mpr (Or.inl rfl)
    rw [h] at hxX; exact not_mem_empty x hxX
  have hXfil : WAYBEL_0.isFiltered L X := by
    intro a b _ _ haX hbX
    refine ⟨x, hx, (TARSKI.def2 x y x).mpr (Or.inl rfl), ?_, ?_⟩
    · rcases (TARSKI.def2 x y a).mp haX with ha | ha
      · rw [ha]; exact hP.1 x hx
      · rw [ha]; exact hxy
    · rcases (TARSKI.def2 x y b).mp hbX with hb | hb
      · rw [hb]; exact hP.1 x hx
      · rw [hb]; exact hxy
  have hinfX : x = YELLOW_0.inf X L ∧ YELLOW_0.exInfOf X L := by
    apply (YELLOW_0.th31 hP.2.2 hx X).mpr
    refine ⟨fun z _ hzX => ?_, fun b _ hbL => hbL x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl))⟩
    rcases (TARSKI.def2 x y z).mp hzX with hz | hz
    · rw [hz]; exact hP.1 x hx
    · rw [hz]; exact hxy
  have hpres := hfip X hXsub hXne hXfil hinfX.2
  have hinfIm := (YELLOW_0.th31 hP.2.2 (inf_mem hpres.1) (RELAT_1.image f X)).mp ⟨rfl, hpres.1⟩
  have hfyIm : FUNCT_1.apply f y ∈ RELAT_1.image f X :=
    (RELAT_1.def13 f X _).mpr ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hy, rfl⟩,
      (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
  have hle := hinfIm.1 (FUNCT_1.apply f y) (fun_apply_mem hf hLne hy) hfyIm
  rw [hpres.2, ← hinfX.1] at hle
  exact hle

/-- Mizar `YELLOW_2:18`: idempotent function satisfies `f.(f.x) = f.x`. -/
theorem th18 {S : STRUCT_0.OneSorted.{u}} (hSne : ¬ STRUCT_0.isEmpty S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier S.carrier)
    (hid : QUANTAL1.isIdempotent f) {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    FUNCT_1.apply f (FUNCT_1.apply f x) = FUNCT_1.apply f x := by
  have hxdom : x ∈ RELAT_1.dom f := (fun_dom_eq hf hSne) ▸ hx
  have hcomp := FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hxdom
  rw [hid] at hcomp
  exact hcomp.symm

/-- Mizar `YELLOW_2:19` (`Th19`): range of an idempotent function is its fixed-point set. -/
theorem th19 {S : STRUCT_0.OneSorted.{u}} (hSne : ¬ STRUCT_0.isEmpty S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier S.carrier)
    (hid : QUANTAL1.isIdempotent f) :
    RELAT_1.rng f = AXIOMS.sep S.carrier (fun x => x = FUNCT_1.apply f x) := by
  have hdomf : RELAT_1.dom f = S.carrier := fun_dom_eq hf hSne
  apply TARSKI.extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    have hxS : x ∈ S.carrier := hdomf ▸ hxdom
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨fun_apply_mem hf hSne hxS, (th18 hSne hf hid hxS).symm⟩
  · intro hy
    obtain ⟨hyS, hyeq⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨y, hdomf ▸ hyS, hyeq⟩

/-- Mizar `YELLOW_2:20` (`Th20`): idempotent function fixes subsets of its range. -/
theorem th20 {S : STRUCT_0.OneSorted.{u}} (hSne : ¬ STRUCT_0.isEmpty S)
    {f X : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier S.carrier)
    (hid : QUANTAL1.isIdempotent f) (hX : X ⊆ RELAT_1.rng f) :
    RELAT_1.image f X = X := by
  have hdomf : RELAT_1.dom f = S.carrier := fun_dom_eq hf hSne
  have hrng := th19 hSne hf hid
  apply TARSKI.extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxp, hxX⟩ := (RELAT_1.def13 f X y).mp hy
    have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxp⟩
    have hfx : FUNCT_1.apply f x = y := ((FUNCT_1.th1 hf.1.1.2).mp hxp).2.symm
    have hxrng : x ∈ AXIOMS.sep S.carrier (fun z => z = FUNCT_1.apply f z) := hrng ▸ hX x hxX
    have hxfix : x = FUNCT_1.apply f x := ((AXIOMS.sep_iff _ _ _).mp hxrng).2
    rw [← hfx, ← hxfix]
    exact hxX
  · intro hyX
    have hyrng : y ∈ AXIOMS.sep S.carrier (fun z => z = FUNCT_1.apply f z) := hrng ▸ hX y hyX
    obtain ⟨hyS, hyfix⟩ := (AXIOMS.sep_iff _ _ _).mp hyrng
    have hydom : y ∈ RELAT_1.dom f := hdomf ▸ hyS
    have hyp : TARSKI.pair y y ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hydom, hyfix⟩
    exact (RELAT_1.def13 f X y).mpr ⟨y, hyp, hyX⟩

/-- Mizar `YELLOW_2:21`: `id L` is idempotent. -/
theorem th21 (L : RelStr.{u}) :
    QUANTAL1.isIdempotent (RELAT_1.id L.carrier) := by
  unfold QUANTAL1.isIdempotent
  rw [FUNCT_1.th22]
  congr 1
  exact TARSKI.extensionality fun w => ⟨fun h => ((XBOOLE_0.def4 _ _ w).mp h).1, fun h => (XBOOLE_0.def4 _ _ w).mpr ⟨h, h⟩⟩

/-! ## Complete Lattices (CCL Chapter 0, Section 2, pp. 8–9) -/

/-- Mizar `YELLOW_2:22` (`Th22`): in a complete lattice, `a ∈ X → a ≤ sup X ∧ inf X ≤ a`. -/
theorem th22 {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {a X : TarskiSet.{u}} (ham : a ∈ L.carrier) (haX : a ∈ X) :
    ORDERS_2.le L a (YELLOW_0.sup X L) ∧ ORDERS_2.le L (YELLOW_0.inf X L) a := by
  have hex := YELLOW_0.th17 hc ha X
  have hs := (YELLOW_0.th32 hc ha (sup_mem hex.1) X).mp rfl
  have hi := (YELLOW_0.th33 hc ha (inf_mem hex.2) X).mp rfl
  exact ⟨hs.1 a ham haX, hi.1 a ham haX⟩

/-- Mizar `YELLOW_2:23` (`Th23`): every set has a sup iff every set has an inf. -/
theorem th23 {L : RelStr.{u}} (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) :
    (∀ X, YELLOW_0.exSupOf X L) ↔ (∀ Y, YELLOW_0.exInfOf Y L) := by
  constructor
  · intro hsup Y
    let X := AXIOMS.sep L.carrier (fun x => LATTICE3.isLEThan L x Y)
    obtain ⟨a, haL, hXa, hleast, huniq⟩ := hsup X
    refine ⟨a, haL, ?_, ?_, ?_⟩
    · intro y hyL hyY
      apply hleast y hyL
      intro x hxL hxX
      exact ((AXIOMS.sep_iff _ _ _).mp hxX).2 y hyL hyY
    · intro b hbL hbY
      exact hXa b hbL ((AXIOMS.sep_iff _ _ _).mpr ⟨hbL, hbY⟩)
    · intro a' ha'L ha'Y ha'gr
      apply huniq a' ha'L
      · intro x hxL hxX
        exact ha'gr x hxL ((AXIOMS.sep_iff _ _ _).mp hxX).2
      · intro b hbL hbX
        exact hbX a' ha'L ((AXIOMS.sep_iff _ _ _).mpr ⟨ha'L, ha'Y⟩)
  · intro hinf X
    let Y := AXIOMS.sep L.carrier (fun y => LATTICE3.isSetLEThan L X y)
    obtain ⟨a, haL, haY, hgreat, huniq⟩ := hinf Y
    refine ⟨a, haL, ?_, ?_, ?_⟩
    · intro x hxL hxX
      apply hgreat x hxL
      intro y hyL hyY
      exact ((AXIOMS.sep_iff _ _ _).mp hyY).2 x hxL hxX
    · intro b hbL hbX
      exact haY b hbL ((AXIOMS.sep_iff _ _ _).mpr ⟨hbL, hbX⟩)
    · intro a' ha'L hXa' ha'le
      apply huniq a' ha'L
      · intro y hyL hyY
        exact ha'le y hyL ((AXIOMS.sep_iff _ _ _).mp hyY).2
      · intro b hbL hbY
        exact hbY a' ha'L ((AXIOMS.sep_iff _ _ _).mpr ⟨ha'L, hXa'⟩)

/-- Mizar `YELLOW_2:24` (`Th24`, Proposition 2.2(i) variant 1): all sups exist → complete. -/
theorem th24 {L : RelStr.{u}} (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hsup : ∀ X, YELLOW_0.exSupOf X L) :
    LATTICE3.isCompletePoset L := by
  intro X
  obtain ⟨a, haL, hXa, hleast, _⟩ := hsup X
  exact ⟨a, haL, hXa, hleast⟩

/-- Mizar `YELLOW_2:25` (`Th25`, Proposition 2.2(i) variant 2): all infs exist → complete. -/
theorem th25 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hinf : ∀ X, YELLOW_0.exInfOf X L) :
    LATTICE3.isCompletePoset L :=
  th24 hLne ((th23 hLne).mpr hinf)

/-- Mizar `YELLOW_2:26` (`Th26`): infs for subsets of `L` give infs for all sets `X`. -/
theorem th26 {L : RelStr.{u}} (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hsub : ∀ A, A ⊆ L.carrier → YELLOW_0.exInfOf A L) (X : TarskiSet.{u}) :
    YELLOW_0.exInfOf X L ∧ YELLOW_0.inf X L = YELLOW_0.inf (X ∩ L.carrier) L := by
  have hiff : ∀ c, LATTICE3.isLEThan L c X ↔ LATTICE3.isLEThan L c (X ∩ L.carrier) := by
    intro c
    constructor
    · intro h b hbL hbI
      exact h b hbL ((XBOOLE_0.def4 X L.carrier b).mp hbI).1
    · intro h b hbL hbX
      exact h b hbL ((XBOOLE_0.def4 X L.carrier b).mpr ⟨hbX, hbL⟩)
  have hexI : YELLOW_0.exInfOf (X ∩ L.carrier) L :=
    hsub (X ∩ L.carrier) (fun b hb => ((XBOOLE_0.def4 X L.carrier b).mp hb).2)
  have hexX : YELLOW_0.exInfOf X L := by
    obtain ⟨a, haL, haI, hgr, huniq⟩ := hexI
    exact ⟨a, haL, (hiff a).mpr haI, fun b hbL hbX => hgr b hbL ((hiff b).mp hbX),
      fun a' ha'L ha'X ha'gr => huniq a' ha'L ((hiff a').mp ha'X)
        (fun b hbL hbI => ha'gr b hbL ((hiff b).mpr hbI))⟩
  have heq : YELLOW_0.inf X L = YELLOW_0.inf (X ∩ L.carrier) L := by
    obtain ⟨h1, h2, h3, _⟩ := YELLOW_0.def10 hexX
    obtain ⟨_, _, _, huniq⟩ := YELLOW_0.def10 hexI
    exact huniq _ h1 ((hiff _).mp h2) (fun b hbL hbI => h3 b hbL ((hiff b).mpr hbI))
  exact ⟨hexX, heq⟩

/-- Mizar `YELLOW_2:27`: sups for subsets of `L` give sups for all sets `X`. -/
theorem th27 {L : RelStr.{u}} (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hsub : ∀ A, A ⊆ L.carrier → YELLOW_0.exSupOf A L) (X : TarskiSet.{u}) :
    YELLOW_0.exSupOf X L ∧ YELLOW_0.sup X L = YELLOW_0.sup (X ∩ L.carrier) L := by
  have hiff : ∀ c, LATTICE3.isSetLEThan L X c ↔ LATTICE3.isSetLEThan L (X ∩ L.carrier) c := by
    intro c
    constructor
    · intro h b hbL hbI
      exact h b hbL ((XBOOLE_0.def4 X L.carrier b).mp hbI).1
    · intro h b hbL hbX
      exact h b hbL ((XBOOLE_0.def4 X L.carrier b).mpr ⟨hbX, hbL⟩)
  have hexI : YELLOW_0.exSupOf (X ∩ L.carrier) L :=
    hsub (X ∩ L.carrier) (fun b hb => ((XBOOLE_0.def4 X L.carrier b).mp hb).2)
  have hexX : YELLOW_0.exSupOf X L := by
    obtain ⟨a, haL, hIa, hle, huniq⟩ := hexI
    exact ⟨a, haL, (hiff a).mpr hIa, fun b hbL hbX => hle b hbL ((hiff b).mp hbX),
      fun a' ha'L hXa' ha'le => huniq a' ha'L ((hiff a').mp hXa')
        (fun b hbL hbI => ha'le b hbL ((hiff b).mpr hbI))⟩
  have heq : YELLOW_0.sup X L = YELLOW_0.sup (X ∩ L.carrier) L := by
    obtain ⟨h1, h2, h3, _⟩ := YELLOW_0.def9 hexX
    obtain ⟨_, _, _, huniq⟩ := YELLOW_0.def9 hexI
    exact huniq _ h1 ((hiff _).mp h2) (fun b hbL hbI => h3 b hbL ((hiff b).mpr hbI))
  exact ⟨hexX, heq⟩

/-- Mizar `YELLOW_2:28` (`Th28`, Proposition 2.2(i) variant 3): all subset infs exist → complete. -/
theorem th28 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hsub : ∀ A, A ⊆ L.carrier → YELLOW_0.exInfOf A L) :
    LATTICE3.isCompletePoset L :=
  th25 hLne (fun X => (th26 hLne hsub X).1)

/-- Cluster registration: an up-complete, `/\`-complete, upper-bounded non-empty Poset is complete. -/
theorem upComplete_meetComplete_upperBounded_isComplete {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L)
    (_hup : WAYBEL_0.isUpComplete L)
    (hmc : WAYBEL_0.isMeetComplete L)
    (hub : YELLOW_0.isUpperBounded L) :
    LATTICE3.isCompletePoset L := by
  apply th24 hLne
  intro X
  let U := AXIOMS.sep L.carrier (fun u => LATTICE3.isSetLEThan L X u)
  have hUsub : U ⊆ L.carrier := fun u hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
  obtain ⟨top, htopL, htopU⟩ := hub
  have hUne : U ≠ (∅ : TarskiSet.{u}) := fun h => by
    have hmem : top ∈ U := (AXIOMS.sep_iff _ _ _).mpr
      ⟨htopL, fun x hxL _ => htopU x hxL hxL⟩
    rw [h] at hmem
    exact not_mem_empty top hmem
  have hexU : YELLOW_0.exInfOf U L := (WAYBEL_0.th76 hP.1 hP.2.2).mp hmc U hUsub hUne
  obtain ⟨a, haL, haU, hgr, huniq⟩ := hexU
  refine ⟨a, haL, ?_, ?_, ?_⟩
  · intro x hxL hxX
    exact hgr x hxL fun u huL huU => ((AXIOMS.sep_iff _ _ _).mp huU).2 x hxL hxX
  · intro b hbL hbX
    exact haU b hbL ((AXIOMS.sep_iff _ _ _).mpr ⟨hbL, hbX⟩)
  · intro a' ha'L hXa' ha'le
    exact huniq a' ha'L
      (fun u huL huU => ha'le u huL ((AXIOMS.sep_iff _ _ _).mp huU).2)
      (fun b hbL hbU => hbU a' ha'L ((AXIOMS.sep_iff _ _ _).mpr ⟨ha'L, hXa'⟩))

/-- Mizar `YELLOW_2:29` (`Th29`, Theorem 2.3 — Knaster-Tarski Fixed-Point Theorem):
the fixed-point subrelstr of a monotone self-map on a complete lattice is a complete lattice. -/
theorem th29 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L)
    {f M : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hfm : ORDERS_3.isMonotone L L f)
    (hM : M = AXIOMS.sep L.carrier (fun x => x = FUNCT_1.apply f x)) :
    ¬ STRUCT_0.isEmpty (YELLOW_0.subrelstr L M).toOneSorted ∧
      WAYBEL_0.isLATTICE (YELLOW_0.subrelstr L M) ∧
      LATTICE3.isCompletePoset (YELLOW_0.subrelstr L M) := by
  let S := YELLOW_0.subrelstr L M
  have hMsub : M ⊆ L.carrier := by
    rw [hM]; exact fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hSsub : YELLOW_0.isSubRelStr L S := subrelstr_isSubRelStr hMsub
  have hSfull : YELLOW_0.isFull L S := subrelstr_isFull L M
  have hSP : ORDERS_2.isPoset S :=
    full_subrelstr_isPoset hP hSsub hSfull
  -- Key claim: for every X ⊆ M, let Y = {y ∈ L | X ≤ f(y) ∧ f(y) ≤ y}; then inf Y ∈ M and is sup_S X
  have hsupAll : ∀ X, X ⊆ S.carrier → ∃ m, m ∈ S.carrier ∧
      LATTICE3.isSetLEThan S X m ∧
      (∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S X b → ORDERS_2.le S m b) := by
    intro X hX
    let Y := AXIOMS.sep L.carrier (fun y =>
      LATTICE3.isSetLEThan L X (FUNCT_1.apply f y) ∧ ORDERS_2.le L (FUNCT_1.apply f y) y)
    have hexY := (YELLOW_0.th17 hc hP.2.2 Y).2
    let m := YELLOW_0.inf Y L
    have hmL : m ∈ L.carrier := inf_mem hexY
    have hfmL : FUNCT_1.apply f m ∈ L.carrier := fun_apply_mem hf hLne hmL
    have hiY := (YELLOW_0.th33 hc hP.2.2 hmL Y).mp rfl
    have hfm_le_m : ORDERS_2.le L (FUNCT_1.apply f m) m := by
      apply hiY.2 (FUNCT_1.apply f m) hfmL
      intro y hyL hyY
      have hmy : ORDERS_2.le L m y := hiY.1 y hyL hyY
      have hfmy : ORDERS_2.le L (FUNCT_1.apply f m) (FUNCT_1.apply f y) := hfm m y hmL hyL hmy
      have hfyy : ORDERS_2.le L (FUNCT_1.apply f y) y := ((AXIOMS.sep_iff _ _ _).mp hyY).2.2
      exact hP.2.1 _ _ _ hfmL (fun_apply_mem hf hLne hyL) hyL hfmy hfyy
    have hX_le_m : LATTICE3.isSetLEThan L X m := by
      intro x hxL hxX
      apply hiY.2 x hxL
      intro y hyL hyY
      have hycond := ((AXIOMS.sep_iff _ _ _).mp hyY).2
      exact hP.2.1 x (FUNCT_1.apply f y) y hxL (fun_apply_mem hf hLne hyL) hyL
        (hycond.1 x hxL hxX) hycond.2
    have hX_le_fm : LATTICE3.isSetLEThan L X (FUNCT_1.apply f m) := by
      intro x hxL hxX
      have hxM : x ∈ AXIOMS.sep L.carrier (fun z => z = FUNCT_1.apply f z) := hM ▸ hX x hxX
      have hxfix : x = FUNCT_1.apply f x := ((AXIOMS.sep_iff _ _ _).mp hxM).2
      rw [hxfix]
      exact hfm x m hxL hmL (hX_le_m x hxL hxX)
    have hfm_in_Y : FUNCT_1.apply f m ∈ Y := by
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hfmL, ?_, hfm _ _ hfmL hmL hfm_le_m⟩
      intro x hxL hxX
      have hxM : x ∈ AXIOMS.sep L.carrier (fun z => z = FUNCT_1.apply f z) := hM ▸ hX x hxX
      have hxfix : x = FUNCT_1.apply f x := ((AXIOMS.sep_iff _ _ _).mp hxM).2
      rw [hxfix]
      exact hfm x (FUNCT_1.apply f m) hxL hfmL (hX_le_fm x hxL hxX)
    have hm_le_fm : ORDERS_2.le L m (FUNCT_1.apply f m) := hiY.1 _ hfmL hfm_in_Y
    have hmfix : m = FUNCT_1.apply f m := hP.2.2 m (FUNCT_1.apply f m) hmL hfmL hm_le_fm hfm_le_m
    have hmM : m ∈ S.carrier := by
      change m ∈ M; rw [hM]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hmL, hmfix⟩
    refine ⟨m, hmM, ?_, ?_⟩
    · intro x hxS hxX
      exact YELLOW_0.th60 hSfull (hX_le_m x (hMsub x hxS) hxX) hxS hmM
    · intro b hbS hbX
      have hbL : b ∈ L.carrier := hMsub b hbS
      have hbM : b ∈ AXIOMS.sep L.carrier (fun z => z = FUNCT_1.apply f z) := hM ▸ hbS
      have hbfix : b = FUNCT_1.apply f b := ((AXIOMS.sep_iff _ _ _).mp hbM).2
      have hbY : b ∈ Y := by
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨hbL, ?_, hbfix ▸ hP.1 b hbL⟩
        intro x _ hxX
        rw [← hbfix]
        exact YELLOW_0.th59 hSsub (hbX x (hX x hxX) hxX)
      exact YELLOW_0.th60 hSfull (hiY.1 b hbL hbY) hmM hbS
  have hSne : ¬ STRUCT_0.isEmpty S.toOneSorted := by
    obtain ⟨m, hmS, _, _⟩ := hsupAll ∅ XBOOLE_1.th2
    intro hemp
    rw [hemp] at hmS
    exact not_mem_empty m hmS
  have hSc : LATTICE3.isCompletePoset S := by
    apply th24 hSne
    intro X
    apply (th27 hSne (fun A hA => ?_) X).1
    obtain ⟨m, hmS, hAm, hleast⟩ := hsupAll A hA
    exact ⟨m, hmS, hAm, hleast, fun a' ha'S hAa' ha'le =>
      hSP.2.2 a' m ha'S hmS (ha'le m hmS hAm) (hleast a' ha'S hAa')⟩
  have hSsup : LATTICE3.withSuprema S := ⟨hSne, fun x y hx hy => by
    obtain ⟨m, hmS, hxy, hleast⟩ := hsupAll (TARSKI.upair x y)
      (fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy))
    exact ⟨m, hmS, hxy x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hxy y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun c hc hxc hyc => hleast c hc fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (· ▸ hxc) (· ▸ hyc)⟩⟩
  have hSinf : LATTICE3.withInfima S := ⟨hSne, fun x y hx hy => by
    have hexI := (YELLOW_0.th17 hSc hSP.2.2 (TARSKI.upair x y)).2
    obtain ⟨m, hmS, hxy, hgr, _⟩ := hexI
    exact ⟨m, hmS, hxy x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hxy y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun c hc hcx hcy => hgr c hc fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (· ▸ hcx) (· ▸ hcy)⟩⟩
  exact ⟨hSne, ⟨hSinf, hSsup, hSP⟩, hSc⟩

/-- Helper: a complete non-empty Poset is a LATTICE. -/
private theorem complete_poset_isLATTICE {S : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hP : ORDERS_2.isPoset S) (hc : LATTICE3.isCompletePoset S) :
    WAYBEL_0.isLATTICE S := by
  refine ⟨⟨hSne, fun x y hx hy => ?_⟩, ⟨hSne, fun x y hx hy => ?_⟩, hP⟩
  · obtain ⟨m, hmS, hxy, hgr, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair x y)).2
    exact ⟨m, hmS, hxy x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hxy y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun c hcS hcx hcy => hgr c hcS fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (· ▸ hcx) (· ▸ hcy)⟩
  · obtain ⟨m, hmS, hxy, hle, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair x y)).1
    exact ⟨m, hmS, hxy x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hxy y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun c hcS hxc hyc => hle c hcS fun z _ hz =>
        ((TARSKI.def2 x y z).mp hz).elim (· ▸ hxc) (· ▸ hyc)⟩

/-- Mizar `YELLOW_2:30` (`Th30`): an infs-inheriting non-empty full SubRelStr of a complete lattice is a complete lattice. -/
theorem th30 {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hS : YELLOW_0.isSubRelStr L S) (hSf : YELLOW_0.isFull L S)
    (hii : YELLOW_0.isInfsInheriting L S) :
    WAYBEL_0.isLATTICE S ∧ LATTICE3.isCompletePoset S := by
  have hSP : ORDERS_2.isPoset S :=
    full_subrelstr_isPoset hP hS hSf
  have hSc : LATTICE3.isCompletePoset S := by
    apply th28 hSne
    intro A hA
    have hexL := (YELLOW_0.th17 hc hP.2.2 A).2
    exact (YELLOW_0.th63 hP.2.1 hS hSf hA hexL (hii A hA hexL)).1
  exact ⟨complete_poset_isLATTICE hSne hSP hSc, hSc⟩

/-- Mizar `YELLOW_2:31` (`Th31`): a sups-inheriting non-empty full SubRelStr of a complete lattice is a complete lattice. -/
theorem th31 {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hS : YELLOW_0.isSubRelStr L S) (hSf : YELLOW_0.isFull L S)
    (hsi : YELLOW_0.isSupsInheriting L S) :
    WAYBEL_0.isLATTICE S ∧ LATTICE3.isCompletePoset S := by
  have hSP : ORDERS_2.isPoset S :=
    full_subrelstr_isPoset hP hS hSf
  have hSc : LATTICE3.isCompletePoset S :=
    YELLOW_0.supsInheriting_isComplete hc hP.2.2 hP.2.1 hS hSf hsi
  exact ⟨complete_poset_isLATTICE hSne hSP hSc, hSc⟩

/-- Mizar `YELLOW_2:32` (`Th32`, Remark 2.4 Part I variant 1): image of a sups-preserving map is sups-inheriting. -/
theorem th32 {L M : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hsp : WAYBEL_0.isSupsPreserving L M f) :
    YELLOW_0.isSupsInheriting M (Image M f) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hMne
  intro X hX _
  let Y := RELAT_1.invimage f X
  have hYsub : Y ⊆ L.carrier := fun y hy => by
    obtain ⟨_, hpy, _⟩ := (RELAT_1.def14 f X y).mp hy
    exact hdomf ▸ (RELAT_1.dom_iff f y).mpr ⟨_, hpy⟩
  have hImY : RELAT_1.image f Y = X := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨y, hyp, hyY⟩ := (RELAT_1.def13 f Y z).mp hz
      obtain ⟨z', hpy', hz'X⟩ := (RELAT_1.def14 f X y).mp hyY
      have hydom : y ∈ RELAT_1.dom f := (RELAT_1.dom_iff f y).mpr ⟨z, hyp⟩
      have heq1 : z = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyp).2
      have heq2 : z' = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hpy').2
      rw [heq1, ← heq2]; exact hz'X
    · intro hzX
      obtain ⟨y, hydom, hfy⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hX z hzX)
      have hyp : TARSKI.pair y z ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hydom, hfy⟩
      have hyY : y ∈ Y := (RELAT_1.def14 f X y).mpr ⟨z, hyp, hzX⟩
      exact (RELAT_1.def13 f Y z).mpr ⟨y, hyp, hyY⟩
  have hexY := (YELLOW_0.th17 hc hP.2.2 Y).1
  have hpres := hsp Y hYsub hexY
  rw [hImY] at hpres
  rw [hpres.2]
  exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨YELLOW_0.sup Y L, hdomf ▸ sup_mem hexY, rfl⟩

/-- Mizar `YELLOW_2:33` (`Th33`, Remark 2.4 Part I variant 2): image of an infs-preserving map is infs-inheriting. -/
theorem th33 {L M : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hip : WAYBEL_0.isInfsPreserving L M f) :
    YELLOW_0.isInfsInheriting M (Image M f) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hMne
  intro X hX _
  let Y := RELAT_1.invimage f X
  have hYsub : Y ⊆ L.carrier := fun y hy => by
    obtain ⟨_, hpy, _⟩ := (RELAT_1.def14 f X y).mp hy
    exact hdomf ▸ (RELAT_1.dom_iff f y).mpr ⟨_, hpy⟩
  have hImY : RELAT_1.image f Y = X := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨y, hyp, hyY⟩ := (RELAT_1.def13 f Y z).mp hz
      obtain ⟨z', hpy', hz'X⟩ := (RELAT_1.def14 f X y).mp hyY
      have hydom : y ∈ RELAT_1.dom f := (RELAT_1.dom_iff f y).mpr ⟨z, hyp⟩
      have heq1 : z = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyp).2
      have heq2 : z' = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hpy').2
      rw [heq1, ← heq2]; exact hz'X
    · intro hzX
      obtain ⟨y, hydom, hfy⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hX z hzX)
      have hyp : TARSKI.pair y z ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hydom, hfy⟩
      have hyY : y ∈ Y := (RELAT_1.def14 f X y).mpr ⟨z, hyp, hzX⟩
      exact (RELAT_1.def13 f Y z).mpr ⟨y, hyp, hyY⟩
  have hexY := (YELLOW_0.th17 hc hP.2.2 Y).2
  have hpres := hip Y hYsub hexY
  rw [hImY] at hpres
  rw [hpres.2]
  exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨YELLOW_0.inf Y L, hdomf ▸ inf_mem hexY, rfl⟩

/-- Mizar `YELLOW_2:34` (Remark 2.4 Part II): image of a sups-preserving or infs-preserving map between complete lattices is a complete lattice. -/
theorem th34 {L M : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hMne : ¬ STRUCT_0.isEmpty M.toOneSorted)
    (hPL : ORDERS_2.isPoset L) (hcL : LATTICE3.isCompletePoset L)
    (hPM : ORDERS_2.isPoset M) (hcM : LATTICE3.isCompletePoset M)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier M.carrier)
    (hpres : WAYBEL_0.isSupsPreserving L M f ∨ WAYBEL_0.isInfsPreserving L M f) :
    WAYBEL_0.isLATTICE (Image M f) ∧ LATTICE3.isCompletePoset (Image M f) := by
  have hImne := Image_nonempty hLne hMne hf
  have hImsub : YELLOW_0.isSubRelStr M (Image M f) := subrelstr_isSubRelStr (fun_rng_sub hf)
  have hImfull : YELLOW_0.isFull M (Image M f) := subrelstr_isFull M (RELAT_1.rng f)
  rcases hpres with hsp | hip
  · exact th31 hPM hcM hImne hImsub hImfull (th32 hPL hcL hMne hf hsp)
  · exact th30 hPM hcM hImne hImsub hImfull (th33 hPL hcL hMne hf hip)

/-- Mizar `YELLOW_2:35` (Remark 2.5): image of an idempotent directed-sups-preserving self-map on a complete lattice. -/
theorem th35 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L.carrier L.carrier)
    (hid : QUANTAL1.isIdempotent f) (hdsp : WAYBEL_0.isDirectedSupsPreserving L L f) :
    WAYBEL_0.isDirectedSupsInheriting L (Image L f) ∧
      WAYBEL_0.isLATTICE (Image L f) ∧ LATTICE3.isCompletePoset (Image L f) := by
  have hdomf : RELAT_1.dom f = L.carrier := fun_dom_eq hf hLne
  have hS : LATTICE3.withSuprema L := (complete_poset_isLATTICE hLne hP hc).2.1
  have hfm : ORDERS_3.isMonotone L L f := th16 hLne hP hS hf hdsp
  have hdsu : WAYBEL_0.isDirectedSupsInheriting L (Image L f) := by
    intro X hX hXdir hXne hexX
    have hXdirL := (th7 (subrelstr_isSubRelStr (fun_rng_sub hf))).1 ⟨hX, hXdir⟩
    have hpres := hdsp X hXdirL.1 hXne hXdirL.2 hexX
    rw [th20 hLne hf hid hX] at hpres
    rw [hpres.2]
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨YELLOW_0.sup X L, hdomf ▸ sup_mem hexX, rfl⟩
  have hfp := th29 hLne hP hc hf hfm (th19 hLne hf hid)
  exact ⟨hdsu, hfp.2⟩

/-! ## Ideals and the Complete Lattice `InclPoset (Ids L)` -/

/-- Mizar `YELLOW_2:36` (`Th36`): intersection of a family of lower sets is lower. -/
theorem th36 {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F L.carrier)
    (hlow : ∀ X, X ⊆ L.carrier → X ∈ F → WAYBEL_0.isLower L X) :
    SETFAM_1.meet F ⊆ L.carrier ∧ WAYBEL_0.isLower L (SETFAM_1.meet F) := by
  refine ⟨SETFAM_1.meet_isSubset hF, fun x y hxL hyL hxM hyx => ?_⟩
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty] at hxM; exact (not_mem_empty x hxM).elim
  · refine (SETFAM_1.def1 hFe).mpr fun X hXF => ?_
    have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 L.carrier X).mp (hF X hXF)
    exact hlow X hXsub hXF x y hxL hyL ((SETFAM_1.def1 hFe).mp hxM X hXF) hyx

/-- Mizar `YELLOW_2:37`: intersection of a family of upper sets is upper. -/
theorem th37 {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F L.carrier)
    (hup : ∀ X, X ⊆ L.carrier → X ∈ F → WAYBEL_0.isUpper L X) :
    SETFAM_1.meet F ⊆ L.carrier ∧ WAYBEL_0.isUpper L (SETFAM_1.meet F) := by
  refine ⟨SETFAM_1.meet_isSubset hF, fun x y hxL hyL hxM hxy => ?_⟩
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty] at hxM; exact (not_mem_empty x hxM).elim
  · refine (SETFAM_1.def1 hFe).mpr fun X hXF => ?_
    have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 L.carrier X).mp (hF X hXF)
    exact hup X hXsub hXF x y hxL hyL ((SETFAM_1.def1 hFe).mp hxM X hXF) hxy

/-- Mizar `YELLOW_2:38` (`Th38`): intersection of lower directed sets in a `with_suprema antisymmetric` RelStr is directed. -/
theorem th38 {L : RelStr.{u}}
    (hS : LATTICE3.withSuprema L) (ha : ORDERS_2.isAntisymmetric L)
    {F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F L.carrier)
    (hld : ∀ X, X ⊆ L.carrier → X ∈ F → WAYBEL_0.isLower L X ∧ WAYBEL_0.isDirected L X) :
    SETFAM_1.meet F ⊆ L.carrier ∧ WAYBEL_0.isDirected L (SETFAM_1.meet F) := by
  refine ⟨SETFAM_1.meet_isSubset hF, fun x y hxL hyL hxM hyM => ?_⟩
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty] at hxM; exact (not_mem_empty x hxM).elim
  · have hJm := posetJoin_mem hS hxL hyL
    have hJc := (YELLOW_0.th22 ha hS hxL hyL hJm).mp rfl
    refine ⟨LATTICE3.posetJoin L x y, hJm, (SETFAM_1.def1 hFe).mpr fun X hXF => ?_, hJc.1, hJc.2.1⟩
    have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 L.carrier X).mp (hF X hXF)
    obtain ⟨hlow, hdir⟩ := hld X hXsub hXF
    obtain ⟨z, hzL, hzX, hxz, hyz⟩ :=
      hdir x y hxL hyL ((SETFAM_1.def1 hFe).mp hxM X hXF) ((SETFAM_1.def1 hFe).mp hyM X hXF)
    exact hlow z _ hzL hJm hzX (hJc.2.2 z hzL hxz hyz)

/-- Mizar `YELLOW_2:39`: intersection of upper filtered sets in a `with_infima antisymmetric` RelStr is filtered. -/
theorem th39 {L : RelStr.{u}}
    (hI : LATTICE3.withInfima L) (ha : ORDERS_2.isAntisymmetric L)
    {F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F L.carrier)
    (huf : ∀ X, X ⊆ L.carrier → X ∈ F → WAYBEL_0.isUpper L X ∧ WAYBEL_0.isFiltered L X) :
    SETFAM_1.meet F ⊆ L.carrier ∧ WAYBEL_0.isFiltered L (SETFAM_1.meet F) := by
  refine ⟨SETFAM_1.meet_isSubset hF, fun x y hxL hyL hxM hyM => ?_⟩
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty] at hxM; exact (not_mem_empty x hxM).elim
  · have hMm := posetMeet_mem hI hxL hyL
    have hMc := (YELLOW_0.th23 ha hI hxL hyL hMm).mp rfl
    refine ⟨LATTICE3.posetMeet L x y, hMm, (SETFAM_1.def1 hFe).mpr fun X hXF => ?_, hMc.1, hMc.2.1⟩
    have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 L.carrier X).mp (hF X hXF)
    obtain ⟨hup, hfil⟩ := huf X hXsub hXF
    obtain ⟨z, hzL, hzX, hzx, hzy⟩ :=
      hfil x y hxL hyL ((SETFAM_1.def1 hFe).mp hxM X hXF) ((SETFAM_1.def1 hFe).mp hyM X hXF)
    exact hup z _ hzL hMm hzX (hMc.2.2 z hzL hzx hzy)

/-- Mizar `YELLOW_2:40` (`Th40`): intersection of two ideals in a `with_infima Poset` is an ideal. -/
theorem th40 {L : RelStr.{u}}
    (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L)
    {I J : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) (hJd : WAYBEL_0.isIdeal L J) :
    WAYBEL_0.isIdeal L (I ∩ J) := by
  have hsub : I ∩ J ⊆ L.carrier := fun x hx => hId.1 x ((XBOOLE_0.def4 I J x).mp hx).1
  have hne : I ∩ J ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, haI⟩ := exists_mem_of_ne_empty hId.2.1
    obtain ⟨b, hbJ⟩ := exists_mem_of_ne_empty hJd.2.1
    have haL := hId.1 a haI
    have hbL := hJd.1 b hbJ
    have hMm := posetMeet_mem hI haL hbL
    have hMc := (YELLOW_0.th23 hP.2.2 hI haL hbL hMm).mp rfl
    have hmem : LATTICE3.posetMeet L a b ∈ I ∩ J :=
      (XBOOLE_0.def4 I J _).mpr ⟨hId.2.2.1 a _ haL hMm haI hMc.1, hJd.2.2.1 b _ hbL hMm hbJ hMc.2.1⟩
    intro hemp; rw [hemp] at hmem; exact not_mem_empty _ hmem
  have hlow : WAYBEL_0.isLower L (I ∩ J) := fun x y hxL hyL hxIJ hyx =>
    (XBOOLE_0.def4 I J y).mpr
      ⟨hId.2.2.1 x y hxL hyL ((XBOOLE_0.def4 I J x).mp hxIJ).1 hyx,
       hJd.2.2.1 x y hxL hyL ((XBOOLE_0.def4 I J x).mp hxIJ).2 hyx⟩
  have hdir : WAYBEL_0.isDirected L (I ∩ J) := by
    intro x y hxL hyL hxIJ hyIJ
    obtain ⟨zI, hzIL, hzII, hxzI, hyzI⟩ :=
      hId.2.2.2 x y hxL hyL ((XBOOLE_0.def4 I J x).mp hxIJ).1 ((XBOOLE_0.def4 I J y).mp hyIJ).1
    obtain ⟨zJ, hzJL, hzJJ, hxzJ, hyzJ⟩ :=
      hJd.2.2.2 x y hxL hyL ((XBOOLE_0.def4 I J x).mp hxIJ).2 ((XBOOLE_0.def4 I J y).mp hyIJ).2
    have hMm := posetMeet_mem hI hzIL hzJL
    have hMc := (YELLOW_0.th23 hP.2.2 hI hzIL hzJL hMm).mp rfl
    refine ⟨LATTICE3.posetMeet L zI zJ, hMm, ?_, hMc.2.2 x hxL hxzI hxzJ, hMc.2.2 y hyL hyzI hyzJ⟩
    exact (XBOOLE_0.def4 I J _).mpr
      ⟨hId.2.2.1 zI _ hzIL hMm hzII hMc.1, hJd.2.2.1 zJ _ hzJL hMm hzJJ hMc.2.1⟩
  exact ⟨hsub, hne, hlow, hdir⟩

/-- Cluster registration: `Ids L` is non-empty for a non-empty reflexive transitive `RelStr`. -/
theorem Ids_nonempty {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L) :
    WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hxL⟩ := exists_mem_of_ne_empty hLne
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hr hxL
  have hsub : WAYBEL_0.downarrowPt L x ⊆ L.carrier := WAYBEL_0.downarrow_sub L _
  have hid : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L x) :=
    ⟨hsub, hd.1, WAYBEL_0.downarrow_isLower ht _, hd.2⟩
  have hmem : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr hsub, hid⟩
  intro hemp; rw [hemp] at hmem; exact not_mem_empty _ hmem

/-- Mizar `YELLOW_2:41` (`Th41`): elements of `InclPoset (Ids L)` are precisely the ideals of `L`. -/
theorem th41 {L : RelStr.{u}} {x : TarskiSet.{u}} :
    x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier ↔ WAYBEL_0.isIdeal L x := by
  change x ∈ WAYBEL_0.Ids L ↔ WAYBEL_0.isIdeal L x
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ _).mp hx).2
  · intro hid; exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier x).mpr hid.1, hid⟩

/-- Mizar `YELLOW_2:42` (`Th42`): members of an element of `InclPoset (Ids L)` are elements of `L`. -/
theorem th42 {L : RelStr.{u}} {I x : TarskiSet.{u}}
    (hI : I ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) (hx : x ∈ I) :
    x ∈ L.carrier :=
  (th41.mp hI).1 x hx

/-- Mizar `YELLOW_2:43`: meet in `InclPoset (Ids L)` is set intersection. -/
theorem th43 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier)
    (hy : y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    LATTICE3.posetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) x y = x ∩ y :=
  YELLOW_1.th9 (Ids_nonempty hLne hP.1 hP.2.1) hx hy
    (th41.mpr (th40 hI hP (th41.mp hx) (th41.mp hy)))

/-- Cluster registration: `InclPoset (Ids L)` has infima when `L` is a `with_infima Poset`. -/
theorem InclPoset_Ids_withInfima {L : RelStr.{u}}
    (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L) :
    LATTICE3.withInfima (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) :=
  ⟨Ids_nonempty hI.1 hP.1 hP.2.1, fun a b ha hb => by
  have hab : a ∩ b ∈ WAYBEL_0.Ids L := th41.mpr (th40 hI hP (th41.mp ha) (th41.mp hb))
  refine ⟨a ∩ b, hab, YELLOW_1.InclPoset_le.mpr ⟨hab, ha, XBOOLE_1.th17⟩,
    YELLOW_1.InclPoset_le.mpr ⟨hab, hb, fun w hw => ((XBOOLE_0.def4 a b w).mp hw).2⟩,
    fun c hc hca hcb => YELLOW_1.InclPoset_le.mpr ⟨hc, hab, fun w hw =>
      (XBOOLE_0.def4 a b w).mpr ⟨(YELLOW_1.InclPoset_le.mp hca).2.2 w hw,
        (YELLOW_1.InclPoset_le.mp hcb).2.2 w hw⟩⟩⟩⟩

/-- Mizar `YELLOW_2:44` (`Th44`): join of two ideals in `InclPoset (Ids L)` for a `with_suprema Poset`. -/
theorem th44 {L : RelStr.{u}}
    (hS : LATTICE3.withSuprema L) (hP : ORDERS_2.isPoset L)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier)
    (hy : y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    ∃ Z, Z ⊆ L.carrier ∧
      Z = AXIOMS.sep L.carrier (fun z => z ∈ x ∨ z ∈ y ∨
        ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧ a ∈ x ∧ b ∈ y ∧ z = LATTICE3.posetJoin L a b) ∧
      YELLOW_0.exSupOf (TARSKI.upair x y) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.sup (TARSKI.upair x y) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) = WAYBEL_0.downarrow L Z := by
  let Z := AXIOMS.sep L.carrier (fun z => z ∈ x ∨ z ∈ y ∨
    ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧ a ∈ x ∧ b ∈ y ∧ z = LATTICE3.posetJoin L a b)
  have hZsub : Z ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hxId := th41.mp hx
  have hyId := th41.mp hy
  have hxZ : x ⊆ Z := fun a ha => (AXIOMS.sep_iff _ _ _).mpr ⟨hxId.1 a ha, Or.inl ha⟩
  have hyZ : y ⊆ Z := fun b hb => (AXIOMS.sep_iff _ _ _).mpr ⟨hyId.1 b hb, Or.inr (Or.inl hb)⟩
  -- Show downarrow L Z is an ideal
  have hDZsub : WAYBEL_0.downarrow L Z ⊆ L.carrier := WAYBEL_0.downarrow_sub L Z
  have hDZne : WAYBEL_0.downarrow L Z ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := exists_mem_of_ne_empty hxId.2.1
    intro hemp
    have hmem : a ∈ WAYBEL_0.downarrow L Z :=
      (WAYBEL_0.def15 (hxId.1 a ha)).mpr ⟨a, hxId.1 a ha, hP.1 a (hxId.1 a ha), hxZ a ha⟩
    rw [hemp] at hmem; exact not_mem_empty a hmem
  have hDZlow : WAYBEL_0.isLower L (WAYBEL_0.downarrow L Z) := WAYBEL_0.downarrow_isLower hP.2.1 Z
  -- Key helper: any element of Z is ≤ some a ⊔ b with a ∈ x, b ∈ y
  have hZ_to_join : ∀ z, z ∈ Z → ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧ a ∈ x ∧ b ∈ y ∧
      ORDERS_2.le L z (LATTICE3.posetJoin L a b) := by
    intro z hz
    obtain ⟨hzL, hcase⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    rcases hcase with hzx | hzy | ⟨a, b, haL, hbL, hax, hby, rfl⟩
    · obtain ⟨b, hby⟩ := exists_mem_of_ne_empty hyId.2.1
      have hbL := hyId.1 b hby
      have hJm := posetJoin_mem hS hzL hbL
      exact ⟨z, b, hzL, hbL, hzx, hby, ((YELLOW_0.th22 hP.2.2 hS hzL hbL hJm).mp rfl).1⟩
    · obtain ⟨a, hax⟩ := exists_mem_of_ne_empty hxId.2.1
      have haL := hxId.1 a hax
      have hJm := posetJoin_mem hS haL hzL
      exact ⟨a, z, haL, hzL, hax, hzy, ((YELLOW_0.th22 hP.2.2 hS haL hzL hJm).mp rfl).2.1⟩
    · have hJm := posetJoin_mem hS haL hbL
      exact ⟨a, b, haL, hbL, hax, hby, hP.1 _ hJm⟩
  have hDZdir : WAYBEL_0.isDirected L (WAYBEL_0.downarrow L Z) := by
    intro u v huL hvL huDZ hvDZ
    obtain ⟨z1, hz1L, huz1, hz1Z⟩ := (WAYBEL_0.def15 huL).mp huDZ
    obtain ⟨z2, hz2L, hvz2, hz2Z⟩ := (WAYBEL_0.def15 hvL).mp hvDZ
    obtain ⟨a1, b1, ha1L, hb1L, ha1x, hb1y, hz1j⟩ := hZ_to_join z1 hz1Z
    obtain ⟨a2, b2, ha2L, hb2L, ha2x, hb2y, hz2j⟩ := hZ_to_join z2 hz2Z
    obtain ⟨a, haL, hax, ha1a, ha2a⟩ := hxId.2.2.2 a1 a2 ha1L ha2L ha1x ha2x
    obtain ⟨b, hbL, hby, hb1b, hb2b⟩ := hyId.2.2.2 b1 b2 hb1L hb2L hb1y hb2y
    have hJm := posetJoin_mem hS haL hbL
    have hJc := (YELLOW_0.th22 hP.2.2 hS haL hbL hJm).mp rfl
    have hJ1m := posetJoin_mem hS ha1L hb1L
    have hJ1c := (YELLOW_0.th22 hP.2.2 hS ha1L hb1L hJ1m).mp rfl
    have hJ2m := posetJoin_mem hS ha2L hb2L
    have hJ2c := (YELLOW_0.th22 hP.2.2 hS ha2L hb2L hJ2m).mp rfl
    have hj1j : ORDERS_2.le L (LATTICE3.posetJoin L a1 b1) (LATTICE3.posetJoin L a b) :=
      hJ1c.2.2 _ hJm (hP.2.1 a1 a _ ha1L haL hJm ha1a hJc.1) (hP.2.1 b1 b _ hb1L hbL hJm hb1b hJc.2.1)
    have hj2j : ORDERS_2.le L (LATTICE3.posetJoin L a2 b2) (LATTICE3.posetJoin L a b) :=
      hJ2c.2.2 _ hJm (hP.2.1 a2 a _ ha2L haL hJm ha2a hJc.1) (hP.2.1 b2 b _ hb2L hbL hJm hb2b hJc.2.1)
    have hJZ : LATTICE3.posetJoin L a b ∈ Z :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hJm, Or.inr (Or.inr ⟨a, b, haL, hbL, hax, hby, rfl⟩)⟩
    refine ⟨LATTICE3.posetJoin L a b, hJm,
      (WAYBEL_0.def15 hJm).mpr ⟨_, hJm, hP.1 _ hJm, hJZ⟩,
      hP.2.1 u z1 _ huL hz1L hJm huz1 (hP.2.1 z1 _ _ hz1L hJ1m hJm hz1j hj1j),
      hP.2.1 v z2 _ hvL hz2L hJm hvz2 (hP.2.1 z2 _ _ hz2L hJ2m hJm hz2j hj2j)⟩
  have hDZid : WAYBEL_0.downarrow L Z ∈ WAYBEL_0.Ids L :=
    th41.mpr ⟨hDZsub, hDZne, hDZlow, hDZdir⟩
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hsup : WAYBEL_0.downarrow L Z = YELLOW_0.sup (TARSKI.upair x y) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.exSupOf (TARSKI.upair x y) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    apply (YELLOW_0.th30 hPids.2.2 hDZid (TARSKI.upair x y)).mpr
    refine ⟨?_, ?_⟩
    · intro w hwI hwXY
      rcases (TARSKI.def2 x y w).mp hwXY with rfl | rfl
      · exact YELLOW_1.InclPoset_le.mpr ⟨hx, hDZid, fun a ha =>
          (WAYBEL_0.def15 (hxId.1 a ha)).mpr ⟨a, hxId.1 a ha, hP.1 a (hxId.1 a ha), hxZ a ha⟩⟩
      · exact YELLOW_1.InclPoset_le.mpr ⟨hy, hDZid, fun b hb =>
          (WAYBEL_0.def15 (hyId.1 b hb)).mpr ⟨b, hyId.1 b hb, hP.1 b (hyId.1 b hb), hyZ b hb⟩⟩
    · intro I hI hXYI
      have hIid := th41.mp hI
      have hxI : x ⊆ I := (YELLOW_1.InclPoset_le.mp (hXYI x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))).2.2
      have hyI : y ⊆ I := (YELLOW_1.InclPoset_le.mp (hXYI y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))).2.2
      refine YELLOW_1.InclPoset_le.mpr ⟨hDZid, hI, fun w hwDZ => ?_⟩
      obtain ⟨z, hzL, hwz, hzZ⟩ := (WAYBEL_0.def15 (hDZsub w hwDZ)).mp hwDZ
      have hzI : z ∈ I := by
        rcases ((AXIOMS.sep_iff _ _ _).mp hzZ).2 with hzx | hzy | ⟨a, b, haL, hbL, hax, hby, rfl⟩
        · exact hxI z hzx
        · exact hyI z hzy
        · obtain ⟨c, hcL, hcI, hac, hbc⟩ := hIid.2.2.2 a b haL hbL (hxI a hax) (hyI b hby)
          have hJm := posetJoin_mem hS haL hbL
          have hJc := (YELLOW_0.th22 hP.2.2 hS haL hbL hJm).mp rfl
          exact hIid.2.2.1 c _ hcL hJm hcI (hJc.2.2 c hcL hac hbc)
      exact hIid.2.2.1 z w hzL (hDZsub w hwDZ) hzI hwz
  exact ⟨Z, hZsub, rfl, hsup.2, hsup.1.symm⟩

/-- Cluster registration: `InclPoset (Ids L)` has suprema when `L` is a `with_suprema Poset`. -/
theorem InclPoset_Ids_withSuprema {L : RelStr.{u}}
    (hS : LATTICE3.withSuprema L) (hP : ORDERS_2.isPoset L) :
    LATTICE3.withSuprema (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) :=
  ⟨Ids_nonempty hS.1 hP.1 hP.2.1, fun x y hx hy => by
  obtain ⟨_, _, _, hex, _⟩ := th44 hS hP hx hy
  obtain ⟨m, hmI, hxy, hle, _⟩ := hex
  exact ⟨m, hmI, hxy x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hxy y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun c hc hxc hyc => hle c hc fun z _ hz =>
      ((TARSKI.def2 x y z).mp hz).elim (· ▸ hxc) (· ▸ hyc)⟩⟩

/-- Mizar `YELLOW_2:45` (`Th45`): intersection of a non-empty family of ideals in a lower-bounded sup-semilattice is an ideal. -/
theorem th45 {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (hss : WAYBEL_0.isSupSemilattice L)
    {X : TarskiSet.{u}} (hX : X ⊆ WAYBEL_0.Ids L) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isIdeal L (SETFAM_1.meet X) := by
  have hF : SETFAM_1.isSubsetFamily X L.carrier := fun I hIX =>
    (ZFMISC_1.def1 L.carrier I).mpr (th41.mp (hX I hIX)).1
  have hlow := th36 hF (fun I _ hIX => (th41.mp (hX I hIX)).2.2.1)
  have hdir := th38 hss.1 hss.2.2.2 hF (fun I _ hIX =>
    ⟨(th41.mp (hX I hIX)).2.2.1, (th41.mp (hX I hIX)).2.2.2⟩)
  obtain ⟨bot, hbotL, hbotle⟩ := hlb
  have hbotM : bot ∈ SETFAM_1.meet X := by
    refine (SETFAM_1.def1 hXne).mpr fun I hIX => ?_
    have hIid := th41.mp (hX I hIX)
    obtain ⟨a, haI⟩ := exists_mem_of_ne_empty hIid.2.1
    exact hIid.2.2.1 a bot (hIid.1 a haI) hbotL haI (hbotle a (hIid.1 a haI) (hIid.1 a haI))
  have hne : SETFAM_1.meet X ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at hbotM; exact not_mem_empty bot hbotM
  exact ⟨hlow.1, hne, hlow.2, hdir.2⟩

/-- Mizar `YELLOW_2:46` (`Th46`): infimum of a non-empty subset of `InclPoset (Ids L)` is `meet A`. -/
theorem th46 {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (hss : WAYBEL_0.isSupSemilattice L)
    {A : TarskiSet.{u}} (hA : A ⊆ WAYBEL_0.Ids L) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.exInfOf A (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.inf A (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) = SETFAM_1.meet A := by
  have hMid : SETFAM_1.meet A ∈ WAYBEL_0.Ids L := th41.mpr (th45 hlb hss hA hAne)
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hres := (YELLOW_0.th31 hPids.2.2 hMid A).mpr
    ⟨fun I hI hIA => YELLOW_1.InclPoset_le.mpr ⟨hMid, hI, SETFAM_1.th3 hIA⟩,
     fun B hB hBA => YELLOW_1.InclPoset_le.mpr ⟨hB, hMid,
       SETFAM_1.th5 hAne fun I hIA => (YELLOW_1.InclPoset_le.mp (hBA I (hA I hIA) hIA)).2.2⟩⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `YELLOW_2:47` (`Th47`): infimum of `∅` in `InclPoset (Ids L)` is `L.carrier`. -/
theorem th47 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hS : LATTICE3.withSuprema L) (hP : ORDERS_2.isPoset L) :
    YELLOW_0.exInfOf (∅ : TarskiSet.{u}) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.inf (∅ : TarskiSet.{u}) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) = L.carrier := by
  have hLid : L.carrier ∈ WAYBEL_0.Ids L := by
    refine th41.mpr ⟨fun _ hx => hx, hLne, fun _ _ _ hyL _ _ => hyL, fun x y hxL hyL _ _ => ?_⟩
    have hJm := posetJoin_mem hS hxL hyL
    have hJc := (YELLOW_0.th22 hP.2.2 hS hxL hyL hJm).mp rfl
    exact ⟨LATTICE3.posetJoin L x y, hJm, hJm, hJc.1, hJc.2.1⟩
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hres := (YELLOW_0.th31 hPids.2.2 hLid (∅ : TarskiSet.{u})).mpr
    ⟨fun _ _ h => (not_mem_empty _ h).elim,
     fun B hB _ => YELLOW_1.InclPoset_le.mpr ⟨hB, hLid, (th41.mp hB).1⟩⟩
  exact ⟨hres.2, hres.1.symm⟩

/-- Mizar `YELLOW_2:48` (`Th48`): `InclPoset (Ids L)` is complete for a lower-bounded sup-semilattice. -/
theorem th48 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hlb : YELLOW_0.isLowerBounded L) (hss : WAYBEL_0.isSupSemilattice L) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
  have hne := Ids_nonempty hLne hss.2.1 hss.2.2.1
  apply th28 (YELLOW_1.InclPoset_nonempty hne)
  intro A hA
  by_cases hAe : A = (∅ : TarskiSet.{u})
  · rw [hAe]; exact (th47 hLne hss.1 hss.2).1
  · exact (th46 hlb hss hA hAe).1

/-! ## `SupMap`, `IdsMap`, and Indexed Suprema/Infima -/

/-- Mizar `YELLOW_2:def 3` (`Def3`): `SupMap L : InclPoset (Ids L) → L`, `I ↦ sup I L`. -/
noncomputable def SupMap (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (WAYBEL_0.Ids L) L.carrier)
    (fun p => ∃ I, I ∈ WAYBEL_0.Ids L ∧ p = TARSKI.pair I (YELLOW_0.sup I L))

theorem SupMap_isFunctionOf {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L) :
    FUNCT_2.isFunctionOf (SupMap L) (WAYBEL_0.Ids L) L.carrier := by
  have hrel : RELAT_1.isRelation (SupMap L) := fun p hp => by
    obtain ⟨I, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨I, YELLOW_0.sup I L, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (SupMap L) := by
    intro x y1 y2 h1 h2
    obtain ⟨I1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨I2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    have hx1 : x = I1 := (XTUPLE_0.th1 hp1).1
    have hy1 : y1 = YELLOW_0.sup I1 L := (XTUPLE_0.th1 hp1).2
    have hx2 : x = I2 := (XTUPLE_0.th1 hp2).1
    have hy2 : y2 = YELLOW_0.sup I2 L := (XTUPLE_0.th1 hp2).2
    rw [hy1, hy2, ← hx1, hx2]
  have hdom : RELAT_1.dom (SupMap L) = WAYBEL_0.Ids L := by
    apply TARSKI.extensionality
    intro I
    constructor
    · intro hI
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ I).mp hI
      obtain ⟨I', hI'm, hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hI'm
    · intro hI
      have hIid := th41.mp hI
      have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIid.1 hIid.2.1 hIid.2.2.2
      have hsupm := sup_mem hexI
      exact (RELAT_1.dom_iff _ I).mpr ⟨YELLOW_0.sup I L,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hI, hsupm⟩, I, hI, rfl⟩⟩
  have hrf : RELSET_1.isRelationOf (SupMap L) (WAYBEL_0.Ids L) L.carrier := fun p hp =>
    ((AXIOMS.sep_iff _ _ _).mp hp).1
  refine ⟨⟨⟨hrel, hfl⟩, hrf⟩, (FUNCT_2.def1 (SupMap L) (WAYBEL_0.Ids L) L.carrier).mpr
    ⟨fun _ => hdom, fun hemp => (hLne hemp).elim⟩⟩

theorem SupMap_apply {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    FUNCT_1.apply (SupMap L) I = YELLOW_0.sup I L := by
  have hf := SupMap_isFunctionOf hLne hP hup
  have hIm : I ∈ WAYBEL_0.Ids L := th41.mpr hI
  have hdom : I ∈ RELAT_1.dom (SupMap L) := (fun_dom_eq hf hLne) ▸ hIm
  have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hI.1 hI.2.1 hI.2.2.2
  have hp : TARSKI.pair I (YELLOW_0.sup I L) ∈ SupMap L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hIm, sup_mem hexI⟩, I, hIm, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hp).2.symm

/-- Mizar `YELLOW_2:49` (`Th49`): domain and range of `SupMap L`. -/
theorem th49 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L) :
    RELAT_1.dom (SupMap L) = WAYBEL_0.Ids L ∧ RELAT_1.rng (SupMap L) ⊆ L.carrier := by
  have hf := SupMap_isFunctionOf hLne hP hup
  exact ⟨fun_dom_eq hf hLne, fun_rng_sub hf⟩

/-- Mizar `YELLOW_2:50`: `x ∈ dom (SupMap L) ↔ x is Ideal of L`. -/
theorem th50 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    {x : TarskiSet.{u}} :
    x ∈ RELAT_1.dom (SupMap L) ↔ WAYBEL_0.isIdeal L x := by
  rw [(th49 hLne hP hup).1]
  exact th41

/-- Mizar `YELLOW_2:51` (`Th51`): `SupMap L` is monotone for an up-complete non-empty Poset. -/
theorem th51 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (SupMap L) := by
  intro I J hI hJ hIJ
  have hIid := th41.mp hI
  have hJid := th41.mp hJ
  have hsub : I ⊆ J := (YELLOW_1.InclPoset_le.mp hIJ).2.2
  rw [SupMap_apply hLne hP hup hIid, SupMap_apply hLne hP hup hJid]
  have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIid.1 hIid.2.1 hIid.2.2.2
  have hexJ := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup J hJid.1 hJid.2.1 hJid.2.2.2
  have hsI := (YELLOW_0.th30 hP.2.2 (sup_mem hexI) I).mp ⟨rfl, hexI⟩
  have hsJ := (YELLOW_0.th30 hP.2.2 (sup_mem hexJ) J).mp ⟨rfl, hexJ⟩
  exact hsI.2 (YELLOW_0.sup J L) (sup_mem hexJ)
    (fun a haL haI => hsJ.1 a haL (hsub a haI))

/-- Mizar `YELLOW_2:def 4` (`Def4`): `IdsMap L : L → InclPoset (Ids L)`, `x ↦ downarrow x`. -/
noncomputable def IdsMap (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product L.carrier (WAYBEL_0.Ids L))
    (fun p => ∃ x, x ∈ L.carrier ∧ p = TARSKI.pair x (WAYBEL_0.downarrowPt L x))

theorem IdsMap_isFunctionOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) :
    FUNCT_2.isFunctionOf (IdsMap L) L.carrier (WAYBEL_0.Ids L) := by
  have hrel : RELAT_1.isRelation (IdsMap L) := fun p hp => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨x, WAYBEL_0.downarrowPt L x, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (IdsMap L) := by
    intro x y1 y2 h1 h2
    obtain ⟨x1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    have hx1 : x = x1 := (XTUPLE_0.th1 hp1).1
    have hy1 : y1 = WAYBEL_0.downarrowPt L x1 := (XTUPLE_0.th1 hp1).2
    have hx2 : x = x2 := (XTUPLE_0.th1 hp2).1
    have hy2 : y2 = WAYBEL_0.downarrowPt L x2 := (XTUPLE_0.th1 hp2).2
    rw [hy1, hy2, ← hx1, hx2]
  have hdom : RELAT_1.dom (IdsMap L) = L.carrier := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      obtain ⟨x', hx'm, hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hx'm
    · intro hx
      have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
      have hdm : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
        th41.mpr ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩
      exact (RELAT_1.dom_iff _ x).mpr ⟨WAYBEL_0.downarrowPt L x,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hdm⟩, x, hx, rfl⟩⟩
  have hrf : RELSET_1.isRelationOf (IdsMap L) L.carrier (WAYBEL_0.Ids L) := fun p hp =>
    ((AXIOMS.sep_iff _ _ _).mp hp).1
  refine ⟨⟨⟨hrel, hfl⟩, hrf⟩, (FUNCT_2.def1 (IdsMap L) L.carrier (WAYBEL_0.Ids L)).mpr
    ⟨fun _ => hdom, fun hemp => by
      apply TARSKI.extensionality
      intro p
      constructor
      · intro hp
        obtain ⟨x, hx, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
        have hmem := (ZFMISC_1.th87.mp (hrf _ hp)).2
        rw [hemp] at hmem; exact (not_mem_empty _ hmem).elim
      · intro hp; exact (not_mem_empty p hp).elim⟩⟩

theorem IdsMap_apply {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    FUNCT_1.apply (IdsMap L) x = WAYBEL_0.downarrowPt L x := by
  have hf := IdsMap_isFunctionOf hP
  have hne := Ids_nonempty hLne hP.1 hP.2.1
  have hdom : x ∈ RELAT_1.dom (IdsMap L) := (fun_dom_eq hf hne) ▸ hx
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hdm : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    th41.mpr ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩
  have hp : TARSKI.pair x (WAYBEL_0.downarrowPt L x) ∈ IdsMap L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hdm⟩, x, hx, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hp).2.symm

/-- Mizar `YELLOW_2:52` (`Th52`): `IdsMap L` is monotone. -/
theorem th52 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hP : ORDERS_2.isPoset L) :
    ORDERS_3.isMonotone L (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (IdsMap L) := by
  intro x y hx hy hxy
  rw [IdsMap_apply hLne hP hx, IdsMap_apply hLne hP hy]
  have hdx := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hdy := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hy
  have hdxm : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    th41.mpr ⟨WAYBEL_0.downarrow_sub L _, hdx.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hdx.2⟩
  have hdym : WAYBEL_0.downarrowPt L y ∈ WAYBEL_0.Ids L :=
    th41.mpr ⟨WAYBEL_0.downarrow_sub L _, hdy.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hdy.2⟩
  refine YELLOW_1.InclPoset_le.mpr ⟨hdxm, hdym, fun z hz => ?_⟩
  have hzL : z ∈ L.carrier := WAYBEL_0.downarrow_sub L _ z hz
  exact (WAYBEL_0.th17 hy hzL).mpr (hP.2.1 z x y hzL hx hy ((WAYBEL_0.th17 hx hzL).mp hz) hxy)

/-- Mizar `YELLOW_2:def 5`: `\/(F, L) = "\/"(rng F, L)` (synonym `Sup F`). -/
noncomputable def relSup (F : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  YELLOW_0.sup (RELAT_1.rng F) L

/-- Mizar `YELLOW_2:def 6`: `//\(F, L) = "/\"(rng F, L)` (synonym `Inf F`). -/
noncomputable def relInf (F : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  YELLOW_0.inf (RELAT_1.rng F) L

/-- Mizar `YELLOW_2:53`: `F.j ≤ Sup F ∧ Inf F ≤ F.j`. -/
theorem th53 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {J F j : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F J L.carrier) (hj : j ∈ J) :
    ORDERS_2.le L (FUNCT_1.apply F j) (relSup F L) ∧
      ORDERS_2.le L (relInf F L) (FUNCT_1.apply F j) := by
  have hjdom : j ∈ RELAT_1.dom F := (fun_dom_eq hF hLne) ▸ hj
  have hmem : FUNCT_1.apply F j ∈ RELAT_1.rng F :=
    (FUNCT_1.def3 hF.1.1.2).mpr ⟨j, hjdom, rfl⟩
  exact th22 hc ha (fun_apply_mem hF hLne hj) hmem

/-- Mizar `YELLOW_2:54`: `(∀ j ∈ J, F.j ≤ a) → Sup F ≤ a`. -/
theorem th54 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {J F a : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F J L.carrier) (ham : a ∈ L.carrier)
    (hle : ∀ j, j ∈ J → ORDERS_2.le L (FUNCT_1.apply F j) a) :
    ORDERS_2.le L (relSup F L) a := by
  have hex := (YELLOW_0.th17 hc ha (RELAT_1.rng F)).1
  have hs := (YELLOW_0.th32 hc ha (sup_mem hex) (RELAT_1.rng F)).mp rfl
  apply hs.2 a ham
  intro c _ hcR
  obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hcR
  exact hle j ((fun_dom_eq hF hLne) ▸ hjdom)

/-- Mizar `YELLOW_2:55`: `(∀ j ∈ J, a ≤ F.j) → a ≤ Inf F`. -/
theorem th55 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {J F a : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F J L.carrier) (ham : a ∈ L.carrier)
    (hle : ∀ j, j ∈ J → ORDERS_2.le L a (FUNCT_1.apply F j)) :
    ORDERS_2.le L a (relInf F L) := by
  have hex := (YELLOW_0.th17 hc ha (RELAT_1.rng F)).2
  have hi := (YELLOW_0.th33 hc ha (inf_mem hex) (RELAT_1.rng F)).mp rfl
  apply hi.2 a ham
  intro c _ hcR
  obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hcR
  exact hle j ((fun_dom_eq hF hLne) ▸ hjdom)

end YELLOW_2
