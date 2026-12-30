module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_7
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.PRALG_1
public import MizarCCL.MONOID_0
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.CANTOR_1
public import MizarCCL.TMAP_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_8
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL18
public import MizarCCL.WAYBEL24

/-!
# YELLOW14: Some Properties of Isomorphism between Relational Structures. On the Product of Topological Spaces

Full 1-to-1 Lean 4 translation of Mizar MML article `YELLOW14`
by Jarosław Gryko and Artur Korniłowicz.
-/

@[expose] public section

namespace YELLOW14

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => not_mem_empty x (h0 ▸ hx)

private theorem ne_to_not_isEmpty {S : STRUCT_0.OneSorted.{u}} (h : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ¬ STRUCT_0.isEmpty S := h

private theorem eq_empty_to_isEmpty {S : STRUCT_0.OneSorted.{u}} (h : S.carrier = (∅ : TarskiSet.{u})) :
    STRUCT_0.isEmpty S := h

private theorem isEmpty_to_eq_empty {S : STRUCT_0.OneSorted.{u}} (h : STRUCT_0.isEmpty S) :
    S.carrier = (∅ : TarskiSet.{u}) := h

private theorem mk_point {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isPoint x T.toOneSorted :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

private theorem cl_mem_iff {T : PRE_TOPC.TopStruct.{u}} {A x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∀ G, G ⊆ T.carrier → PRE_TOPC.isOpen T G → x ∈ G → ∃ y, y ∈ A ∧ y ∈ G := by
  rw [PRE_TOPC.th24 (mk_point hx)]
  constructor
  · intro ⟨_, hall⟩ G hGT hGo hxG
    have hnm := hall G hGT hGo hxG
    exact Classical.byContradiction fun hnone => hnm (TARSKI.th1 fun z => by
      rw [XBOOLE_0.def4]
      exact ⟨fun ⟨hzA, hzG⟩ => False.elim (hnone ⟨z, hzA, hzG⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  · intro hall
    refine ⟨ne_to_not_isEmpty (mem_ne hx), fun G hGT hGo hxG hmiss => ?_⟩
    obtain ⟨y, hyA, hyG⟩ := hall G hGT hGo hxG
    exact not_mem_empty y (hmiss ▸ (XBOOLE_0.def4 A G y).mpr ⟨hyA, hyG⟩)

/-! ## Section 1: Preliminaries (`Th1`–`Th8`, `Def1`–`Def3`, Clusters) -/

/-- `YELLOW14:1` — `bool 1 = {0, 1}`. -/
theorem th1 :
    ZFMISC_1.bool (CARD_1.num1.{u}) =
      TARSKI.upair (CARD_1.num0.{u}) (CARD_1.num1.{u}) := by
  rw [CARD_1.th49, ZFMISC_1.th24]
  rfl

/-- `YELLOW14:2` — for `Y ⊆ X`, `rng ((id X)|Y) = Y`. -/
theorem th2 {X Y : TarskiSet.{u}} (hY : Y ⊆ X) :
    RELAT_1.rng (RELAT_1.restrict (RELAT_1.id X) Y) = Y := by
  apply TARSKI.th1; intro y
  rw [RELAT_1.rng_iff]
  constructor
  · rintro ⟨x, hxy⟩
    have ⟨hxY, hid⟩ := (RELAT_1.def11 (RELAT_1.id X) Y x y).mp hxy
    have ⟨_, hEq⟩ := (RELAT_1.def10 X x y).mp hid
    exact hEq ▸ hxY
  · intro hyY
    exact ⟨y, (RELAT_1.def11 (RELAT_1.id X) Y y y).mpr ⟨hyY, (RELAT_1.def10 X y y).mpr ⟨hY y hyY, rfl⟩⟩⟩

/-- `YELLOW14:3` — if `S` is empty and `f : S → T` has `rng f = T.carrier`, then `T` is empty. -/
theorem th3 {S T : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hSe : S.carrier = (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hrng : RELAT_1.rng f = T.carrier) :
    T.carrier = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro y
  constructor
  · intro hy
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp (hrng.symm ▸ hy)
    have ⟨hxS, _⟩ := ZFMISC_1.th87.mp (hf.1.2 _ hxy)
    exact False.elim (not_mem_empty x (hSe ▸ hxS))
  · intro hy; exact False.elim (not_mem_empty y hy)

/-- `YELLOW14:4` — if `T` is empty and `f : S → T` has `dom f = S.carrier`, then `S` is empty. -/
theorem th4 {S T : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hTe : T.carrier = (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hdom : RELAT_1.dom f = S.carrier) :
    S.carrier = (∅ : TarskiSet.{u}) := by
  have hf0 : f = (∅ : TarskiSet.{u}) := hf.2.2 hTe
  rw [← hdom, hf0]
  apply TARSKI.th1; intro x
  rw [RELAT_1.dom_iff]
  exact ⟨fun ⟨_, h⟩ => False.elim (not_mem_empty _ h), fun h => False.elim (not_mem_empty x h)⟩

/-- `YELLOW14:5` — if `S` is non-empty and `f : S → T` has `dom f = S.carrier`, then `T` is non-empty. -/
theorem th5 {S T : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hdom : RELAT_1.dom f = S.carrier) :
    T.carrier ≠ (∅ : TarskiSet.{u}) :=
  fun hTe => hSne (th4 hTe hf hdom)

/-- `YELLOW14:6` — if `T` is non-empty and `f : S → T` has `rng f = T.carrier`, then `S` is non-empty. -/
theorem th6 {S T : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hrng : RELAT_1.rng f = T.carrier) :
    S.carrier ≠ (∅ : TarskiSet.{u}) :=
  fun hSe => hTne (th3 hSe hf hrng)

/-- `YELLOW14:def 1` (redefinition) — `f` is `directed-sups-preserving` iff
for every non-empty directed `X ⊆ S`, `f preserves_sup_of X`. -/
theorem def1_redef {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}} :
    WAYBEL_0.isDirectedSupsPreserving S T f ↔
      ∀ X, X ⊆ S.carrier → X ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected S X →
        WAYBEL_0.preservesSupOf S T f X :=
  Iff.rfl

/-- `YELLOW14:def 2` — a `NetStr` is `Function-yielding` iff its mapping is `Function-yielding`. -/
def isFunctionYieldingNet {R : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr R) : Prop :=
  FUNCOP_1.isFunctionYielding N.mapping

/-- Cluster registration: existence of a non-empty `constituted-Functions` `1-sorted`. -/
theorem reg_exists_nonempty_constitutedFunctions_OneSorted :
    ∃ R : STRUCT_0.OneSorted.{u}, R.carrier ≠ (∅ : TarskiSet.{u}) ∧ MONOID_0.isConstitutedFunctions R := by
  let R : STRUCT_0.OneSorted.{u} := ⟨TARSKI.singleton (∅ : TarskiSet.{u})⟩
  refine ⟨R, mem_ne ((TARSKI.def1 _ _).mpr rfl), fun a ha => ?_⟩
  have ha0 : a = (∅ : TarskiSet.{u}) := by
    rcases ha with ⟨_, h0⟩ | ⟨_, hmem⟩
    · exact TARSKI.th1 (fun z => ⟨fun hz => False.elim (h0 ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    · exact (TARSKI.def1 _ _).mp hmem
  subst ha0
  exact ⟨fun p hp => False.elim (not_mem_empty p hp), fun _ _ _ h1 _ => False.elim (not_mem_empty _ h1)⟩

/-- Cluster registration: existence of a non-empty `constituted-Functions` `RelStr`. -/
theorem reg_exists_nonempty_constitutedFunctions_RelStr :
    ∃ R : ORDERS_2.RelStr.{u}, R.carrier ≠ (∅ : TarskiSet.{u}) ∧ MONOID_0.isConstitutedFunctions R.toOneSorted := by
  let R : ORDERS_2.RelStr.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      InternalRel := (∅ : TarskiSet.{u})
      internalRel_rel := fun _ hp => False.elim (not_mem_empty _ hp) }
  refine ⟨R, mem_ne ((TARSKI.def1 _ _).mpr rfl), fun a ha => ?_⟩
  have ha0 : a = (∅ : TarskiSet.{u}) := by
    rcases ha with ⟨_, h0⟩ | ⟨_, hmem⟩
    · exact TARSKI.th1 (fun z => ⟨fun hz => False.elim (h0 ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    · exact (TARSKI.def1 _ _).mp hmem
  subst ha0
  exact ⟨fun p hp => False.elim (not_mem_empty p hp), fun _ _ _ h1 _ => False.elim (not_mem_empty _ h1)⟩

/-- Cluster registration: any `NetStr` over a `constituted-Functions` `1-sorted` is `Function-yielding`. -/
theorem reg_constitutedFunctions_NetStr_functionYielding {R : STRUCT_0.OneSorted.{u}}
    (hcf : MONOID_0.isConstitutedFunctions R) (N : WAYBEL_0.NetStr R) :
    isFunctionYieldingNet N := by
  intro x hx
  have hmem : FUNCT_1.apply N.mapping x ∈ RELAT_1.rng N.mapping :=
    (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨x, hx, rfl⟩
  have hR : FUNCT_1.apply N.mapping x ∈ R.carrier := by
    obtain ⟨w, hwx⟩ := (RELAT_1.rng_iff _ _).mp hmem
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hwx)).2
  exact hcf _ (Or.inr ⟨fun h0 => h0 ⟨_, hR⟩, hR⟩)

/-- Cluster registration: existence of a non-empty `Function-yielding` `NetStr` over a non-empty
`constituted-Functions` `1-sorted`. -/
theorem reg_exists_nonempty_functionYielding_NetStr {R : STRUCT_0.OneSorted.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hcf : MONOID_0.isConstitutedFunctions R) :
    ∃ N : WAYBEL_0.NetStr R, N.carrier ≠ (∅ : TarskiSet.{u}) ∧ isFunctionYieldingNet N := by
  obtain ⟨r0, hr0⟩ := XBOOLE_0.th7 hRne
  let X := TARSKI.singleton (∅ : TarskiSet.{u})
  let N : WAYBEL_0.NetStr R :=
    { carrier := X
      InternalRel := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
      internalRel_rel := fun p hp => by
        rw [(TARSKI.def1 _ p).mp hp]
        exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
      mapping := FUNCOP_1.mapsTo X r0
      mapping_fn := FUNCOP_1.th45 X R.carrier r0 hr0 }
  exact ⟨N, mem_ne ((TARSKI.def1 _ _).mpr rfl), reg_constitutedFunctions_NetStr_functionYielding hcf N⟩

/-- Cluster registration: existence of a `Function-yielding` net over a non-empty
`constituted-Functions` `1-sorted`. -/
theorem reg_exists_functionYielding_net {R : STRUCT_0.OneSorted.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hcf : MONOID_0.isConstitutedFunctions R) :
    ∃ N : WAYBEL_0.NetStr R,
      N.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ORDERS_2.isReflexive N.toRelStr ∧
      ORDERS_2.isTransitive N.toRelStr ∧
      WAYBEL_0.isDirected N.toRelStr N.carrier ∧
      isFunctionYieldingNet N := by
  obtain ⟨r0, hr0⟩ := XBOOLE_0.th7 hRne
  let X := TARSKI.singleton (∅ : TarskiSet.{u})
  let N : WAYBEL_0.NetStr R :=
    { carrier := X
      InternalRel := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
      internalRel_rel := fun p hp => by
        rw [(TARSKI.def1 _ p).mp hp]
        exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
      mapping := FUNCOP_1.mapsTo X r0
      mapping_fn := FUNCOP_1.th45 X R.carrier r0 hr0 }
  have href : ORDERS_2.isReflexive N.toRelStr := fun x hx => by
    have hx0 := (TARSKI.def1 _ x).mp hx; subst hx0
    exact (TARSKI.def1 _ _).mpr rfl
  have htr : ORDERS_2.isTransitive N.toRelStr := fun x _ z hx _ hz _ _ => by
    have hx0 := (TARSKI.def1 _ x).mp hx; have hz0 := (TARSKI.def1 _ z).mp hz
    subst hx0; subst hz0; exact (TARSKI.def1 _ _).mpr rfl
  have hdir : WAYBEL_0.isDirected N.toRelStr N.carrier := fun x y hx hy _ _ => by
    have hx0 := (TARSKI.def1 _ x).mp hx; have hy0 := (TARSKI.def1 _ y).mp hy
    subst hx0; subst hy0
    exact ⟨(∅ : TarskiSet.{u}), hx, hx, (TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
  exact ⟨N, mem_ne ((TARSKI.def1 _ _).mpr rfl), href, htr, hdir,
    reg_constitutedFunctions_NetStr_functionYielding hcf N⟩

/-- Cluster registration: `rng N.mapping` (and `rng (netmap N)`) is non-empty for non-empty `S, N`. -/
theorem reg_rng_mapping_nonempty {S : STRUCT_0.OneSorted.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr S)
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng N.mapping ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hNne
  have hdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hSne
  exact mem_ne ((FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)

theorem reg_rng_netmap_nonempty {S : STRUCT_0.OneSorted.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (N : WAYBEL_0.NetStr S)
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (WAYBEL_0.netmap N) ≠ (∅ : TarskiSet.{u}) :=
  reg_rng_mapping_nonempty hSne N hNne

/-- `YELLOW14:7` — if `g ≤ h` (pointwise) and `f : B → C` is monotone, then `f * g ≤ f * h`. -/
theorem th7 {A B C : ORDERS_2.RelStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {f g h : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f B.carrier C.carrier)
    (hg : FUNCT_2.isFunctionOf g A.carrier B.carrier)
    (hh : FUNCT_2.isFunctionOf h A.carrier B.carrier)
    (hgh : YELLOW_2.funcLe A.carrier B g h) (hfmon : ORDERS_3.isMonotone B C f) :
    YELLOW_2.funcLe A.carrier C (RELAT_1.comp g f) (RELAT_1.comp h f) := by
  have hgdom : RELAT_1.dom g = A.carrier := FUNCT_2.functionOf_dom_eq hg hBne
  have hhdom : RELAT_1.dom h = A.carrier := FUNCT_2.functionOf_dom_eq hh hBne
  intro x hx
  obtain ⟨a, b, ha, hb, haeq, hbeq, hab⟩ := hgh x hx
  refine ⟨FUNCT_1.apply f a, FUNCT_1.apply f b, FUNCT_2.th5 hf hCne ha, FUNCT_2.th5 hf hCne hb, ?_, ?_,
    hfmon a b ha hb hab⟩
  · rw [haeq, FUNCT_1.th13 hg.1.1.2 hf.1.1.2 (hgdom.symm ▸ hx)]
  · rw [hbeq, FUNCT_1.th13 hh.1.1.2 hf.1.1.2 (hhdom.symm ▸ hx)]

/-- `YELLOW14:8` — in `ContMaps(S, T)`, `x ≤ y ↔ f ≤ g` (pointwise `YELLOW_2.funcLe`). -/
theorem th8 {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : f ∈ (WAYBEL24.ContMaps S T).carrier) (hg : g ∈ (WAYBEL24.ContMaps S T).carrier) :
    ORDERS_2.le (WAYBEL24.ContMaps S T) f g ↔ YELLOW_2.funcLe S.carrier T.toRelStr f g := by
  have hffn := ((WAYBEL24.def3 (S := S) hTne).2.2 f).mp hf
  have hgfn := ((WAYBEL24.def3 (S := S) hTne).2.2 g).mp hg
  rw [WAYBEL24.th20 hTne hf hg]
  constructor
  · intro hall i hi
    exact ⟨FUNCT_1.apply f i, FUNCT_1.apply g i, FUNCT_2.th5 hffn.1 hTne hi, FUNCT_2.th5 hgfn.1 hTne hi,
      rfl, rfl, hall i hi⟩
  · intro hle i hi
    obtain ⟨a, b, _, _, rfl, rfl, hab⟩ := hle i hi
    exact hab

/-- `YELLOW14:def 3` (redefinition) — for `f ∈ (R |^ I).carrier` and `i ∈ I`, `f.i ∈ R.carrier`. -/
theorem def3_redef {I : TarskiSet.{u}} {R : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {f i : TarskiSet.{u}} (hf : f ∈ (YELLOW_1.powerRelStr I R).carrier) (hi : i ∈ I) :
    FUNCT_1.apply f i ∈ R.carrier :=
  FUNCT_2.th5 ((WAYBEL24.th19 hRne).mp hf) hRne hi

/-! ## Section 2: Some Properties of Isomorphism between Relational Structures (`Th9`–`Th17`) -/

/-- `YELLOW14:9` & registration — an isomorphic function `S → T` is onto (`rng f = T.carrier`). -/
theorem th9 {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) :
    RELAT_1.rng f = T.carrier := by
  rcases hiso with ⟨hSne, hTne, h11, hmon, hinvfn, hinvmon⟩ | ⟨hSe, hTe⟩
  · exact ((WAYBEL_0.th66 hSne hTne hf).mp (Or.inl ⟨hSne, hTne, h11, hmon, hinvfn, hinvmon⟩)).2.1
  · have hS0 : S.carrier = (∅ : TarskiSet.{u}) := isEmpty_to_eq_empty hSe
    have hT0 : T.carrier = (∅ : TarskiSet.{u}) := isEmpty_to_eq_empty hTe
    rw [hT0]
    apply TARSKI.th1; intro y
    rw [RELAT_1.rng_iff]
    exact ⟨fun ⟨_, hxy⟩ => False.elim (not_mem_empty _ (hS0 ▸ (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1)),
      fun hy => False.elim (not_mem_empty y hy)⟩

/-- `YELLOW14:10` — if `f : S → T` is isomorphic, then `f⁻¹ : T → S` is isomorphic. -/
theorem th10 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) :
    WAYBEL_0.isIsomorphic T S (FUNCT_1.inv f) := by
  have hS : ¬ STRUCT_0.isEmpty S.toOneSorted := ne_to_not_isEmpty hSne
  have hT : ¬ STRUCT_0.isEmpty T.toOneSorted := ne_to_not_isEmpty hTne
  rcases hiso with ⟨_, _, h11, hmon, hinvfn, hinvmon⟩ | ⟨hSe, _⟩
  · have hinv_inv : FUNCT_1.inv (FUNCT_1.inv f) = f := FUNCT_1.th43 hf.1.1 h11
    have hinv_11 : FUNCT_1.isOneToOne (FUNCT_1.inv f) := FUNCT_1.th40 hf.1.1 h11
    exact Or.inl ⟨hT, hS, hinv_11, hinvmon, by rw [hinv_inv]; exact hf, by rw [hinv_inv]; exact hmon⟩
  · exact False.elim (hS hSe)

/-- Helper: `f (f⁻¹ y) = y` and `f⁻¹ (f x) = x` for non-empty order isomorphism. -/
private theorem iso_inv_cancel {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) :
    FUNCT_1.isOneToOne f ∧ RELAT_1.rng f = T.carrier ∧
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier ∧
    ORDERS_3.isMonotone S T f ∧ ORDERS_3.isMonotone T S (FUNCT_1.inv f) ∧
    (∀ x, x ∈ S.carrier → FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f x) = x) ∧
    (∀ y, y ∈ T.carrier → FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y) = y) := by
  have hS : ¬ STRUCT_0.isEmpty S.toOneSorted := ne_to_not_isEmpty hSne
  have hT : ¬ STRUCT_0.isEmpty T.toOneSorted := ne_to_not_isEmpty hTne
  have h66 := (WAYBEL_0.th66 hS hT hf).mp hiso
  rcases hiso with ⟨_, _, h11, hmon, hinvfn, hinvmon⟩ | ⟨hSe, _⟩
  · have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
    refine ⟨h11, h66.2.1, hinvfn, hmon, hinvmon, ?_, ?_⟩
    · intro x hx; exact (FUNCT_1.th34 hf.1.1 h11 (hfdom.symm ▸ hx)).1
    · intro y hy; exact (FUNCT_1.th35 hf.1.1 h11 (h66.2.1.symm ▸ hy)).1
  · exact False.elim (hS hSe)

/-- `YELLOW14:11` — `with_infima` is preserved by isomorphism. -/
theorem th11 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic S T) (hSi : LATTICE3.withInfima S) :
    LATTICE3.withInfima T := by
  obtain ⟨f, hf, hfi⟩ := hiso
  obtain ⟨_, _, hinvfn, hmon, hinvmon, _, hfg⟩ := iso_inv_cancel hSne hTne hf hfi
  refine ⟨ne_to_not_isEmpty hTne, fun x y hx hy => ?_⟩
  have hgx : FUNCT_1.apply (FUNCT_1.inv f) x ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hx
  have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hy
  obtain ⟨z, hzS, hzx, hzy, hgl⟩ := hSi.2 _ _ hgx hgy
  refine ⟨FUNCT_1.apply f z, FUNCT_2.th5 hf hTne hzS,
    hfg x hx ▸ hmon z _ hzS hgx hzx,
    hfg y hy ▸ hmon z _ hzS hgy hzy,
    fun c hc hcx hcy => ?_⟩
  have hgc : FUNCT_1.apply (FUNCT_1.inv f) c ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hc
  exact hfg c hc ▸ hmon _ z hgc hzS (hgl _ hgc (hinvmon c x hc hx hcx) (hinvmon c y hc hy hcy))

/-- `YELLOW14:12` — `with_suprema` is preserved by isomorphism. -/
theorem th12 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic S T) (hSs : LATTICE3.withSuprema S) :
    LATTICE3.withSuprema T := by
  obtain ⟨f, hf, hfi⟩ := hiso
  obtain ⟨_, _, hinvfn, hmon, hinvmon, _, hfg⟩ := iso_inv_cancel hSne hTne hf hfi
  refine ⟨ne_to_not_isEmpty hTne, fun x y hx hy => ?_⟩
  have hgx : FUNCT_1.apply (FUNCT_1.inv f) x ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hx
  have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hy
  obtain ⟨z, hzS, hxz, hyz, hlub⟩ := hSs.2 _ _ hgx hgy
  refine ⟨FUNCT_1.apply f z, FUNCT_2.th5 hf hTne hzS,
    hfg x hx ▸ hmon _ z hgx hzS hxz,
    hfg y hy ▸ hmon _ z hgy hzS hyz,
    fun c hc hxc hyc => ?_⟩
  have hgc : FUNCT_1.apply (FUNCT_1.inv f) c ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hc
  exact hfg c hc ▸ hmon z _ hzS hgc (hlub _ hgc (hinvmon x c hx hc hxc) (hinvmon y c hy hc hyc))

/-- `YELLOW14:13` & registration — an empty `RelStr` is bounded (in the Mizar `Element of L` sense:
`∅` is an `Element of L` that is both a lower and upper bound of `L.carrier`). -/
theorem th13 {L : ORDERS_2.RelStr.{u}} (hLe : L.carrier = (∅ : TarskiSet.{u})) :
    (∃ b, STRUCT_0.isElement b L.toOneSorted ∧ LATTICE3.isLEThan L b L.carrier) ∧
    (∃ b, STRUCT_0.isElement b L.toOneSorted ∧ LATTICE3.isSetLEThan L L.carrier b) :=
  ⟨⟨(∅ : TarskiSet.{u}), Or.inl ⟨fun ⟨z, hz⟩ => not_mem_empty z (hLe ▸ hz), fun ⟨z, hz⟩ => not_mem_empty z hz⟩,
    fun _ h _ => False.elim (not_mem_empty _ (hLe ▸ h))⟩,
   ⟨(∅ : TarskiSet.{u}), Or.inl ⟨fun ⟨z, hz⟩ => not_mem_empty z (hLe ▸ hz), fun ⟨z, hz⟩ => not_mem_empty z hz⟩,
    fun _ h _ => False.elim (not_mem_empty _ (hLe ▸ h))⟩⟩

/-- `YELLOW14:14` — `lower-bounded` is preserved by isomorphism. -/
theorem th14 {S T : ORDERS_2.RelStr.{u}}
    (hiso : WAYBEL_1.areIsomorphic S T) (hSlb : YELLOW_0.isLowerBounded S) :
    YELLOW_0.isLowerBounded T := by
  obtain ⟨b, hbS, hble⟩ := hSlb
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hbS
  obtain ⟨f, hf, hfi⟩ := hiso
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases hfi with ⟨_, hT, _, _, _, _⟩ | ⟨hSe, _⟩
    · exact hT
    · exact False.elim (hSne (isEmpty_to_eq_empty hSe))
  obtain ⟨_, _, hinvfn, hmon, _, _, hfg⟩ := iso_inv_cancel hSne hTne hf hfi
  refine ⟨FUNCT_1.apply f b, FUNCT_2.th5 hf hTne hbS, fun y hy _ => ?_⟩
  have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hy
  exact hfg y hy ▸ hmon b _ hbS hgy (hble _ hgy hgy)

/-- `YELLOW14:15` — `upper-bounded` is preserved by isomorphism. -/
theorem th15 {S T : ORDERS_2.RelStr.{u}}
    (hiso : WAYBEL_1.areIsomorphic S T) (hSub : YELLOW_0.isUpperBounded S) :
    YELLOW_0.isUpperBounded T := by
  obtain ⟨b, hbS, hble⟩ := hSub
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne hbS
  obtain ⟨f, hf, hfi⟩ := hiso
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases hfi with ⟨_, hT, _, _, _, _⟩ | ⟨hSe, _⟩
    · exact hT
    · exact False.elim (hSne (isEmpty_to_eq_empty hSe))
  obtain ⟨_, _, hinvfn, hmon, _, _, hfg⟩ := iso_inv_cancel hSne hTne hf hfi
  refine ⟨FUNCT_1.apply f b, FUNCT_2.th5 hf hTne hbS, fun y hy _ => ?_⟩
  have hgy : FUNCT_1.apply (FUNCT_1.inv f) y ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hy
  exact hfg y hy ▸ hmon _ b hgy hbS (hble _ hgy hgy)

/-- `YELLOW14:16` — if `f : S → T` is isomorphic and `ex_sup_of A, S`, then `ex_sup_of f.:A, T`. -/
theorem th16 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A f : TarskiSet.{u}} (hA : A ⊆ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) (hex : YELLOW_0.exSupOf A S) :
    YELLOW_0.exSupOf (RELAT_1.image f A) T := by
  obtain ⟨s, hsS, hub, hlub, huniq⟩ := hex
  obtain ⟨_, _, hinvfn, hmon, hinvmon, hgf, hfg⟩ := iso_inv_cancel hSne hTne hf hiso
  have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hfsT : FUNCT_1.apply f s ∈ T.carrier := FUNCT_2.th5 hf hTne hsS
  have h_ub : ∀ y, y ∈ T.carrier → y ∈ RELAT_1.image f A → ORDERS_2.le T y (FUNCT_1.apply f s) := by
    intro y _ hy
    obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
    rw [hyeq]; exact hmon x s (hA x hxA) hsS (hub x (hA x hxA) hxA)
  have h_lub : ∀ b, b ∈ T.carrier →
      (∀ y, y ∈ T.carrier → y ∈ RELAT_1.image f A → ORDERS_2.le T y b) →
      ORDERS_2.le T (FUNCT_1.apply f s) b := by
    intro b hbT hbu
    have hgb : FUNCT_1.apply (FUNCT_1.inv f) b ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hbT
    have hsgb : ORDERS_2.le S s (FUNCT_1.apply (FUNCT_1.inv f) b) := hlub _ hgb (fun x hxS hxA => by
      have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f A :=
        (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxS, rfl⟩, hxA⟩
      exact hgf x hxS ▸ hinvmon _ b (FUNCT_2.th5 hf hTne hxS) hbT (hbu _ (FUNCT_2.th5 hf hTne hxS) hfx_im))
    exact hfg b hbT ▸ hmon s _ hsS hgb hsgb
  refine ⟨FUNCT_1.apply f s, hfsT, h_ub, h_lub, fun c hcT hcu hcl => ?_⟩
  have hgc : FUNCT_1.apply (FUNCT_1.inv f) c ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hcT
  have hgc_eq : FUNCT_1.apply (FUNCT_1.inv f) c = s := huniq _ hgc (fun x hxS hxA => by
    have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f A :=
      (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxS, rfl⟩, hxA⟩
    exact hgf x hxS ▸ hinvmon _ c (FUNCT_2.th5 hf hTne hxS) hcT (hcu _ (FUNCT_2.th5 hf hTne hxS) hfx_im))
    (fun b hbS hbu => by
      have hfbT : FUNCT_1.apply f b ∈ T.carrier := FUNCT_2.th5 hf hTne hbS
      have h1 := hcl _ hfbT (fun y _ hy => by
        obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
        have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
        rw [hyeq]; exact hmon x b (hA x hxA) hbS (hbu x (hA x hxA) hxA))
      exact hgf b hbS ▸ hinvmon c _ hcT hfbT h1)
  rw [← hfg c hcT, hgc_eq]

/-- `YELLOW14:17` — if `f : S → T` is isomorphic and `ex_inf_of A, S`, then `ex_inf_of f.:A, T`. -/
theorem th17 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A f : TarskiSet.{u}} (hA : A ⊆ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) (hex : YELLOW_0.exInfOf A S) :
    YELLOW_0.exInfOf (RELAT_1.image f A) T := by
  obtain ⟨s, hsS, hlb, hglb, huniq⟩ := hex
  obtain ⟨_, _, hinvfn, hmon, hinvmon, hgf, hfg⟩ := iso_inv_cancel hSne hTne hf hiso
  have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hfsT : FUNCT_1.apply f s ∈ T.carrier := FUNCT_2.th5 hf hTne hsS
  have h_lb : ∀ y, y ∈ T.carrier → y ∈ RELAT_1.image f A → ORDERS_2.le T (FUNCT_1.apply f s) y := by
    intro y _ hy
    obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
    rw [hyeq]; exact hmon s x hsS (hA x hxA) (hlb x (hA x hxA) hxA)
  have h_glb : ∀ b, b ∈ T.carrier →
      (∀ y, y ∈ T.carrier → y ∈ RELAT_1.image f A → ORDERS_2.le T b y) →
      ORDERS_2.le T b (FUNCT_1.apply f s) := by
    intro b hbT hbl
    have hgb : FUNCT_1.apply (FUNCT_1.inv f) b ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hbT
    have hgbs : ORDERS_2.le S (FUNCT_1.apply (FUNCT_1.inv f) b) s := hglb _ hgb (fun x hxS hxA => by
      have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f A :=
        (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxS, rfl⟩, hxA⟩
      exact hgf x hxS ▸ hinvmon b _ hbT (FUNCT_2.th5 hf hTne hxS) (hbl _ (FUNCT_2.th5 hf hTne hxS) hfx_im))
    exact hfg b hbT ▸ hmon _ s hgb hsS hgbs
  refine ⟨FUNCT_1.apply f s, hfsT, h_lb, h_glb, fun c hcT hcl hcg => ?_⟩
  have hgc : FUNCT_1.apply (FUNCT_1.inv f) c ∈ S.carrier := FUNCT_2.th5 hinvfn hSne hcT
  have hgc_eq : FUNCT_1.apply (FUNCT_1.inv f) c = s := huniq _ hgc (fun x hxS hxA => by
    have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f A :=
      (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxS, rfl⟩, hxA⟩
    exact hgf x hxS ▸ hinvmon c _ hcT (FUNCT_2.th5 hf hTne hxS) (hcl _ (FUNCT_2.th5 hf hTne hxS) hfx_im))
    (fun b hbS hbl => by
      have hfbT : FUNCT_1.apply f b ∈ T.carrier := FUNCT_2.th5 hf hTne hbS
      have h1 := hcg _ hfbT (fun y _ hy => by
        obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
        have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
        rw [hyeq]; exact hmon b x hbS (hA x hxA) (hbl x (hA x hxA) hxA))
      exact hgf b hbS ▸ hinvmon _ c hfbT hcT h1)
  rw [← hfg c hcT, hgc_eq]

/-! ## Section 3: On the Product of Topological Spaces (`Th18`–`Th38`) -/

/-- `YELLOW14:18` — if `S, T` are homeomorphic (or have a bijection `dom f = S ∧ rng f = T`),
then `S` is empty iff `T` is empty. -/
theorem th18 {S T : PRE_TOPC.TopStruct.{u}}
    (h : T_0TOPSP.areHomeomorphic S T ∨
      ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧ RELAT_1.dom f = S.carrier ∧ RELAT_1.rng f = T.carrier) :
    S.carrier = (∅ : TarskiSet.{u}) ↔ T.carrier = (∅ : TarskiSet.{u}) := by
  rcases h with ⟨f, hhom⟩ | ⟨f, hf, hdom, hrng⟩
  · exact ⟨fun hSe => th3 hSe hhom.1 hhom.2.2.1, fun hTe => th4 hTe hhom.1 hhom.2.1⟩
  · exact ⟨fun hSe => th3 hSe hf hrng, fun hTe => th4 hTe hf hdom⟩

/-- Helper: `id T.carrier` is a homeomorphism `T → T`. -/
private theorem id_isHomeomorphism (T : PRE_TOPC.TopStruct.{u}) :
    TOPS_2.isHomeomorphism T T (RELAT_1.id T.carrier) := by
  have hfn : FUNCT_2.isFunctionOf (RELAT_1.id T.carrier) T.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction T.carrier)
      (RELAT_1.th45 (X := T.carrier)).1 (by rw [(RELAT_1.th45 (X := T.carrier)).2])
  have h11 : FUNCT_1.isOneToOne (RELAT_1.id T.carrier) := by
    intro x y hx hy heq
    have hxT : x ∈ T.carrier := (RELAT_1.th45 (X := T.carrier)).1 ▸ hx
    have hyT : y ∈ T.carrier := (RELAT_1.th45 (X := T.carrier)).1 ▸ hy
    rw [FUNCT_1.th18 hxT, FUNCT_1.th18 hyT] at heq; exact heq
  have hinv_id : ∀ A, A ⊆ T.carrier → RELAT_1.invimage (RELAT_1.id T.carrier) A = A := by
    intro A hA; apply TARSKI.th1; intro x
    rw [RELAT_1.def14]
    constructor
    · rintro ⟨y, hxy, hyA⟩; exact ((RELAT_1.def10 T.carrier x y).mp hxy).2 ▸ hyA
    · intro hxA; exact ⟨x, (RELAT_1.def10 T.carrier x x).mpr ⟨hA x hxA, rfl⟩, hxA⟩
  have hcont : PRE_TOPC.isContinuous T T (RELAT_1.id T.carrier) := fun P hP hPcl => by
    rw [hinv_id P hP]; exact hPcl
  have hinv_eq : FUNCT_1.inv (RELAT_1.id T.carrier) = RELAT_1.id T.carrier := by
    have hinv_dom : RELAT_1.dom (FUNCT_1.inv (RELAT_1.id T.carrier)) = T.carrier :=
      (RELAT_1.th20 (R := RELAT_1.id T.carrier)).1.symm.trans (RELAT_1.th45 (X := T.carrier)).2
    apply FUNCT_1.th2 (FUNCT_1.inv_isFunction (FUNCT_1.id_isFunction T.carrier) h11) (FUNCT_1.id_isFunction T.carrier)
      (hinv_dom.trans (RELAT_1.th45 (X := T.carrier)).1.symm)
    intro x hx
    have hxT : x ∈ T.carrier := hinv_dom ▸ hx
    have h1 := (FUNCT_1.th34 (FUNCT_1.id_isFunction T.carrier) h11 ((RELAT_1.th45 (X := T.carrier)).1.symm ▸ hxT)).1
    rw [FUNCT_1.th18 hxT] at h1 ⊢
    exact h1
  exact ⟨hfn, (RELAT_1.th45 (X := T.carrier)).1, (RELAT_1.th45 (X := T.carrier)).2, h11, hcont, by rw [hinv_eq]; exact hcont⟩

/-- `YELLOW14:19` — `T` is homeomorphic to `T`. -/
theorem th19 (T : PRE_TOPC.TopStruct.{u}) :
    T_0TOPSP.areHomeomorphic T T :=
  ⟨RELAT_1.id T.carrier, id_isHomeomorphism T⟩

/-- Cluster registration: in a Scott reflexive non-empty `TopRelStr`,
`open ↔ inaccessible ∧ upper`. -/
theorem reg_scott_open_iff {T : WAYBEL_9.TopRelStr.{u}}
    (hSc : WAYBEL11.isScott T) {U : TarskiSet.{u}} (hU : U ⊆ T.carrier) :
    PRE_TOPC.isOpen T.toTopStruct U ↔ WAYBEL11.isInaccessible T.toRelStr U ∧ WAYBEL_0.isUpper T.toRelStr U :=
  hSc U hU

/-- `YELLOW14:20` — if `X = {x}` and `Cl X ⊆ Cl Y`, then `x ∈ Cl Y`. -/
theorem th20 {T : PRE_TOPC.TopStruct.{u}}
    {x X Y : TarskiSet.{u}} (hx : x ∈ T.carrier) (hX : X = TARSKI.singleton x)
    (hsub : PRE_TOPC.Cl T X ⊆ PRE_TOPC.Cl T Y) :
    x ∈ PRE_TOPC.Cl T Y := by
  have hxX : x ∈ X := hX ▸ (TARSKI.def1 x x).mpr rfl
  have hXsub : X ⊆ T.carrier := fun z hz => ((TARSKI.def1 x z).mp (hX ▸ hz)) ▸ hx
  exact hsub x (PRE_TOPC.th18 hXsub x hxX)

/-- `YELLOW14:21` — if `x ∈ Cl {y}`, `V` is open, and `x ∈ V`, then `y ∈ V`. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}}
    {x y V : TarskiSet.{u}} (hx : x ∈ T.carrier)
    (hxCl : x ∈ PRE_TOPC.Cl T (TARSKI.singleton y))
    (hVT : V ⊆ T.carrier) (hVo : PRE_TOPC.isOpen T V) (hxV : x ∈ V) :
    y ∈ V := by
  obtain ⟨z, hzy, hzV⟩ := (cl_mem_iff hx).mp hxCl V hVT hVo hxV
  exact ((TARSKI.def1 y z).mp hzy) ▸ hzV

/-- `YELLOW14:22` — if every open `V` containing `x` also contains `y`, then `Cl {x} ⊆ Cl {y}`. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}} (_hx : x ∈ T.carrier) (_hy : y ∈ T.carrier)
    (hopen : ∀ V, V ⊆ T.carrier → PRE_TOPC.isOpen T V → x ∈ V → y ∈ V) :
    PRE_TOPC.Cl T (TARSKI.singleton x) ⊆ PRE_TOPC.Cl T (TARSKI.singleton y) := by
  intro z hzCl
  have hzT : z ∈ T.carrier := PRE_TOPC.Cl_isSubset T _ z hzCl
  refine (cl_mem_iff hzT).mpr fun V hVT hVo hzV => ?_
  have hxV : x ∈ V := th21 hzT hzCl hVT hVo hzV
  exact ⟨y, (TARSKI.def1 y y).mpr rfl, hopen V hVT hVo hxV⟩

/-- `YELLOW14:23` — irreducibility depends only on the `TopStruct`. -/
theorem th23 {S T : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}}
    (heq : S = T) (hirr : YELLOW_8.isIrreducible S A) :
    YELLOW_8.isIrreducible T A := heq ▸ hirr

/-- `YELLOW14:24` — `is_dense_point_of` depends only on the `TopStruct`. -/
theorem th24 {S T : PRE_TOPC.TopStruct.{u}} {a A : TarskiSet.{u}}
    (heq : S = T) (hd : YELLOW_8.isDensePointOf S a A) :
    YELLOW_8.isDensePointOf T a A := heq ▸ hd

/-- `YELLOW14:25` — subset compactness depends only on the `TopStruct`. -/
theorem th25 {S T : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}}
    (heq : S = T) (hc : COMPTS_1.isCompactSubset S A) :
    COMPTS_1.isCompactSubset T A := heq ▸ hc

/-- `YELLOW14:26` — sobriety depends only on the `TopStruct`. -/
theorem th26 {S T : PRE_TOPC.TopStruct.{u}}
    (heq : S = T) (hs : YELLOW_8.isSober S) :
    YELLOW_8.isSober T := heq ▸ hs

/-- `YELLOW14:27` — local compactness depends only on the `TopStruct`. -/
theorem th27 {S T : PRE_TOPC.TopStruct.{u}}
    (heq : S = T) (hlc : WAYBEL_3.isLocallyCompact S) :
    WAYBEL_3.isLocallyCompact T := heq ▸ hlc

/-- `YELLOW14:28` — compactness depends only on the `TopStruct`. -/
theorem th28 {S T : PRE_TOPC.TopStruct.{u}}
    (heq : S = T) (hc : COMPTS_1.isCompact S) :
    COMPTS_1.isCompact T := heq ▸ hc

/-- Helper: constant `TopStruct`-yielding family `I --> encodeTopStruct T`. -/
private theorem constTop_manySorted (I : TarskiSet.{u}) (T : PRE_TOPC.TopStruct.{u}) :
    PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) ∧
    WAYBEL18.isTopStructYielding (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) ∧
    ∀ i, i ∈ I → WAYBEL18.topAt (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i = T := by
  let J := FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)
  have hms : PBOOLE.isManySortedSet I J := ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hty : WAYBEL18.isTopStructYielding J := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hms.1.2).mp hv
    exact ⟨T, FUNCOP_1.th7 (hms.2 ▸ hi)⟩
  refine ⟨hms, hty, fun i hi => ?_⟩
  have hJi : FUNCT_1.apply J i = WAYBEL18.encodeTopStruct T := FUNCOP_1.th7 hi
  have hex : ∃ S : PRE_TOPC.TopStruct.{u}, FUNCT_1.apply J i = WAYBEL18.encodeTopStruct S := ⟨T, hJi⟩
  have hspec : FUNCT_1.apply J i = WAYBEL18.encodeTopStruct (WAYBEL18.topAt J i) := by
    unfold WAYBEL18.topAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  exact WAYBEL18.encodeTopStruct_inj (hspec.symm.trans hJi)

/-- `YELLOW14:def 4` (redefinition) — for `x ∈ product (I --> T)` and `i ∈ I`, `x.i ∈ T.carrier`. -/
theorem def4_redef {I : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    {x i : TarskiSet.{u}}
    (hx : x ∈ (WAYBEL18.productTop I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T))).carrier)
    (hi : i ∈ I) :
    FUNCT_1.apply x i ∈ T.carrier := by
  have ⟨hms, hty, _⟩ := constTop_manySorted I T
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hms.1 hty
  have hC := (PRALG_1.def13 hms h1s).1
  have ⟨_, hxapp⟩ := (CARD_3.th9 hC.1 (WAYBEL18.productTop_constitutedFunctions hms hty hx).1).mp hx
  have hmem := hxapp i (hC.2.symm ▸ hi)
  obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 i hi
  have hJi : FUNCT_1.apply (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i = WAYBEL18.encodeTopStruct T :=
    FUNCOP_1.th7 hi
  have hSc : S.carrier = T.carrier := (XTUPLE_0.th1 (hSj.symm.trans hJi)).1
  exact hSc ▸ hSeq ▸ hmem

/-- Helper: `(Carrier I J).i = (topAt J i).carrier`. -/
private theorem carrier_topAt_eq {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hTop : WAYBEL18.isTopStructYielding J) (hi : i ∈ I) :
    FUNCT_1.apply (PRALG_1.Carrier I J) i = (WAYBEL18.topAt J i).carrier := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hJ h1s).2 i hi
  have hv : FUNCT_1.apply J i ∈ RELAT_1.rng J := (FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩
  have hJS : FUNCT_1.apply J i = WAYBEL18.encodeTopStruct (WAYBEL18.topAt J i) := by
    unfold WAYBEL18.topAt; rw [dite_eq_left (hTop _ hv)]; exact Classical.choose_spec (hTop _ hv)
  exact hSeq.trans (XTUPLE_0.th1 (hSj.symm.trans hJS)).1

/-- Helper: a cylinder `product (update (Carrier M J) i V)` is a subset of `(productTop M J).carrier`
and is open in `productTop M J`, with membership `z ∈ U ↔ z.i ∈ V`. -/
private theorem cylinder_spec {M J i V : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet M J) (hTop : WAYBEL18.isTopStructYielding J)
    (hi : i ∈ M) (hVT : V ⊆ (WAYBEL18.topAt J i).carrier) (hVo : PRE_TOPC.isOpen (WAYBEL18.topAt J i) V) :
    let U := CARD_3.product (FUNCT_7.update (PRALG_1.Carrier M J) i V)
    U ⊆ (WAYBEL18.productTop M J).carrier ∧
    PRE_TOPC.isOpen (WAYBEL18.productTop M J) U ∧
    ∀ z, z ∈ (WAYBEL18.productTop M J).carrier → (z ∈ U ↔ FUNCT_1.apply z i ∈ V) := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hC := (PRALG_1.def13 hJ h1s).1
  have hupd_fn : FUNCT_1.isFunction (FUNCT_7.update (PRALG_1.Carrier M J) i V) :=
    FUNCT_7.update_isFunction hC.1
  have hupd_dom : RELAT_1.dom (FUNCT_7.update (PRALG_1.Carrier M J) i V) = M :=
    (FUNCT_7.th30 hC.1).trans hC.2
  have hUsub : CARD_3.product (FUNCT_7.update (PRALG_1.Carrier M J) i V) ⊆ (WAYBEL18.productTop M J).carrier := by
    intro f hf
    obtain ⟨g, hgf, rfl, hgdom, hgapp⟩ := (CARD_3.def5 hupd_fn f).mp hf
    refine (CARD_3.th9 hC.1 hgf).mpr ⟨hgdom.trans (hupd_dom.trans hC.2.symm), fun j hj => ?_⟩
    have hjM : j ∈ M := hC.2 ▸ hj
    have hfj := hgapp j (hupd_dom.symm ▸ hjM)
    by_cases hji : j = i
    · subst hji; rw [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hjM)] at hfj
      exact (carrier_topAt_eq hJ hTop hjM).symm ▸ hVT _ hfj
    · rwa [FUNCT_7.th32 hC.1 (Ne.symm hji)] at hfj
  have hUo : PRE_TOPC.isOpen (WAYBEL18.productTop M J) (CARD_3.product (FUNCT_7.update (PRALG_1.Carrier M J) i V)) :=
    CANTOR_1.th1 (CANTOR_1.FinMeetCl_isSubsetFamily _ _) _
      (CANTOR_1.th4 (WAYBEL18.productPrebasis_family M J) _
        ((WAYBEL18.def2 hUsub).mpr ⟨i, hi, V, hVT, hVo, rfl⟩))
  refine ⟨hUsub, hUo, fun z hz => ?_⟩
  have ⟨hzfn, hzdom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hz
  constructor
  · intro hzU
    have h1 := ((CARD_3.th9 hupd_fn hzfn).mp hzU).2 i (hupd_dom.symm ▸ hi)
    rwa [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hi)] at h1
  · intro hziV
    refine (CARD_3.th9 hupd_fn hzfn).mpr ⟨hzdom.trans hupd_dom.symm, fun j hj => ?_⟩
    have hjM : j ∈ M := hupd_dom ▸ hj
    by_cases hji : j = i
    · subst hji; rw [FUNCT_7.th31 hC.1 (hC.2.symm ▸ hjM)]; exact hziV
    · rw [FUNCT_7.th32 hC.1 (Ne.symm hji)]; exact ((CARD_3.th9 hC.1 hzfn).mp hz).2 j (hC.2.symm ▸ hjM)

/-- `YELLOW14:29` — in `product J`, `x ∈ Cl {y} ↔ ∀ i ∈ M, x.i ∈ Cl {y.i}`. -/
theorem th29 {M J x y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet M J) (hTop : WAYBEL18.isTopStructYielding J)
    (_hNE : WAYBEL18.isNonEmptyTopYielding J)
    (_hTS : ∀ i, i ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt J i))
    (hx : x ∈ (WAYBEL18.productTop M J).carrier) (hy : y ∈ (WAYBEL18.productTop M J).carrier) :
    x ∈ PRE_TOPC.Cl (WAYBEL18.productTop M J) (TARSKI.singleton y) ↔
      ∀ i, i ∈ M → FUNCT_1.apply x i ∈ PRE_TOPC.Cl (WAYBEL18.topAt J i) (TARSKI.singleton (FUNCT_1.apply y i)) := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hC := (PRALG_1.def13 hJ h1s).1
  have ⟨hxfn, _⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hx
  have hxi : ∀ i, i ∈ M → FUNCT_1.apply x i ∈ (WAYBEL18.topAt J i).carrier := fun i hi =>
    carrier_topAt_eq hJ hTop hi ▸ ((CARD_3.th9 hC.1 hxfn).mp hx).2 i (hC.2.symm ▸ hi)
  constructor
  · intro hxCl i hi
    refine (cl_mem_iff (hxi i hi)).mpr fun V hVT hVo hxiV => ?_
    have ⟨hUsub, hUo, hUmem⟩ := cylinder_spec hJ hTop hi hVT hVo
    have hyU : y ∈ CARD_3.product (FUNCT_7.update (PRALG_1.Carrier M J) i V) :=
      th21 hx hxCl hUsub hUo ((hUmem x hx).mpr hxiV)
    exact ⟨FUNCT_1.apply y i, (TARSKI.def1 _ _).mpr rfl, (hUmem y hy).mp hyU⟩
  · intro hall
    refine (cl_mem_iff hx).mpr fun W _ hWo hxW => ?_
    obtain ⟨Y, _, hYFM, rfl⟩ := (CANTOR_1.def1 (CANTOR_1.FinMeetCl_isSubsetFamily _ _)).mp hWo
    obtain ⟨B, hxB, hBY⟩ := (TARSKI.def4 Y x).mp hxW
    obtain ⟨Z, _, hZsub, _, rfl⟩ := CANTOR_1.def3.mp (hYFM B hBY)
    have hyB : y ∈ SETFAM_1.Intersect (WAYBEL18.productTop M J).carrier Z := by
      by_cases hZe : Z = (∅ : TarskiSet.{u})
      · subst hZe; unfold SETFAM_1.Intersect; rw [(Classical.choose_spec (show ∃ Z, ((∅ : TarskiSet.{u}) ≠ ∅ → Z = SETFAM_1.meet ∅) ∧ ((∅ : TarskiSet.{u}) = ∅ → Z = (WAYBEL18.productTop M J).carrier) from ⟨_, fun h => False.elim (h rfl), fun _ => rfl⟩)).2 rfl]; exact hy
      · rw [SETFAM_1.def9 hZe] at hxB ⊢
        refine (SETFAM_1.def1 hZe).mpr fun U hUZ => ?_
        have hxU : x ∈ U := (SETFAM_1.def1 hZe).mp hxB U hUZ
        have hUpre : U ∈ WAYBEL18.productPrebasis M J := hZsub U hUZ
        have hUsub : U ⊆ (WAYBEL18.productTop M J).carrier :=
          (ZFMISC_1.def1 _ U).mp (WAYBEL18.productPrebasis_family M J U hUpre)
        obtain ⟨i, hi, V, hVT, hVo, rfl⟩ := (WAYBEL18.def2 hUsub).mp hUpre
        have ⟨_, _, hUmem⟩ := cylinder_spec hJ hTop hi hVT hVo
        have hyiV : FUNCT_1.apply y i ∈ V := th21 (hxi i hi) (hall i hi) hVT hVo ((hUmem x hx).mp hxU)
        exact (hUmem y hy).mpr hyiV
    exact ⟨y, (TARSKI.def1 y y).mpr rfl, (TARSKI.def4 Y y).mpr ⟨_, hyB, hBY⟩⟩

/-- `YELLOW14:30` — in `product (M --> T)`, `x ∈ Cl {y} ↔ ∀ i ∈ M, x.i ∈ Cl {y.i}`. -/
theorem th30 {M : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))).carrier)
    (hy : y ∈ (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))).carrier) :
    x ∈ PRE_TOPC.Cl (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))) (TARSKI.singleton y) ↔
      ∀ i, i ∈ M → FUNCT_1.apply x i ∈ PRE_TOPC.Cl T (TARSKI.singleton (FUNCT_1.apply y i)) := by
  have ⟨hms, hty, htop⟩ := constTop_manySorted M T
  have hNE : WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)) := by
    intro v hv S hS
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hms.1.2).mp hv
    have hST : S = T := WAYBEL18.encodeTopStruct_inj (hS.symm.trans (FUNCOP_1.th7 (hms.2 ▸ hi)))
    exact hST ▸ hTne
  have hTS : ∀ i, i ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)) i) :=
    fun i hi => by rw [htop i hi]; exact hT
  rw [th29 hms hty hNE hTS hx hy]
  exact ⟨fun hall i hi => by have := hall i hi; rwa [htop i hi] at this,
         fun hall i hi => by rw [htop i hi]; exact hall i hi⟩

/-- `YELLOW14:31` — in `product J`, `pi(Cl {x}, i) = Cl {x.i}`. -/
theorem th31 {M i J x : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet M J) (hTop : WAYBEL18.isTopStructYielding J)
    (hNE : WAYBEL18.isNonEmptyTopYielding J)
    (hTS : ∀ j, j ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt J j))
    (hi : i ∈ M) (hx : x ∈ (WAYBEL18.productTop M J).carrier) :
    CARD_3.pi (PRE_TOPC.Cl (WAYBEL18.productTop M J) (TARSKI.singleton x)) i =
      PRE_TOPC.Cl (WAYBEL18.topAt J i) (TARSKI.singleton (FUNCT_1.apply x i)) := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hC := (PRALG_1.def13 hJ h1s).1
  have ⟨hxfn, hxdom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hx
  have hxi : ∀ j, j ∈ M → FUNCT_1.apply x j ∈ (WAYBEL18.topAt J j).carrier := fun j hj =>
    carrier_topAt_eq hJ hTop hj ▸ ((CARD_3.th9 hC.1 hxfn).mp hx).2 j (hC.2.symm ▸ hj)
  apply TARSKI.th1; intro z
  rw [CARD_3.def6]
  constructor
  · rintro ⟨f, _, hfCl, rfl⟩
    have hfP : f ∈ (WAYBEL18.productTop M J).carrier := PRE_TOPC.Cl_isSubset _ _ f hfCl
    exact (th29 hJ hTop hNE hTS hfP hx).mp hfCl i hi
  · intro hzCl
    have hzT : z ∈ (WAYBEL18.topAt J i).carrier := PRE_TOPC.Cl_isSubset _ _ z hzCl
    let f := FUNCT_7.update x i z
    have hffn : FUNCT_1.isFunction f := FUNCT_7.update_isFunction hxfn
    have hfdom : RELAT_1.dom f = M := (FUNCT_7.th30 hxfn).trans hxdom
    have hfP : f ∈ (WAYBEL18.productTop M J).carrier := by
      refine (CARD_3.th9 hC.1 hffn).mpr ⟨hfdom.trans hC.2.symm, fun j hj => ?_⟩
      have hjM : j ∈ M := hC.2 ▸ hj
      by_cases hji : j = i
      · subst hji; dsimp only [f]; rw [FUNCT_7.th31 hxfn (hxdom.symm ▸ hjM)]; exact (carrier_topAt_eq hJ hTop hjM).symm ▸ hzT
      · dsimp only [f]; rw [FUNCT_7.th32 hxfn (Ne.symm hji)]; exact ((CARD_3.th9 hC.1 hxfn).mp hx).2 j hj
    have hfCl : f ∈ PRE_TOPC.Cl (WAYBEL18.productTop M J) (TARSKI.singleton x) := by
      refine (th29 hJ hTop hNE hTS hfP hx).mpr fun j hj => ?_
      by_cases hji : j = i
      · subst hji; dsimp only [f]; rw [FUNCT_7.th31 hxfn (hxdom.symm ▸ hj)]; exact hzCl
      · dsimp only [f]; rw [FUNCT_7.th32 hxfn (Ne.symm hji)]
        exact PRE_TOPC.th18 (T := WAYBEL18.topAt J j) (fun w hw => ((TARSKI.def1 _ w).mp hw) ▸ hxi j hj)
          _ ((TARSKI.def1 _ _).mpr rfl)
    exact ⟨f, hffn, hfCl, (FUNCT_7.th31 hxfn (hxdom.symm ▸ hi)).symm⟩

/-- `YELLOW14:32` — in `product (M --> T)`, `pi(Cl {x}, i) = Cl {x.i}`. -/
theorem th32 {M i : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hi : i ∈ M) {x : TarskiSet.{u}}
    (hx : x ∈ (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))).carrier) :
    CARD_3.pi (PRE_TOPC.Cl (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))) (TARSKI.singleton x)) i =
      PRE_TOPC.Cl T (TARSKI.singleton (FUNCT_1.apply x i)) := by
  have ⟨hms, hty, htop⟩ := constTop_manySorted M T
  have hNE : WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)) := by
    intro v hv S hS
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hms.1.2).mp hv
    have hST : S = T := WAYBEL18.encodeTopStruct_inj (hS.symm.trans (FUNCOP_1.th7 (hms.2 ▸ hj)))
    exact hST ▸ hTne
  have hTS : ∀ j, j ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)) j) :=
    fun j hj => by rw [htop j hj]; exact hT
  rw [th31 hms hty hNE hTS hi hx, htop i hi]

/-- `YELLOW14:33` — if `id X : X → Y` and `id X : Y → X` are both continuous, then `X = Y`. -/
theorem th33 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier X.carrier)
    (hfeq : f = RELAT_1.id X.carrier) (hgeq : g = RELAT_1.id X.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) (hgc : PRE_TOPC.isContinuous Y X g) :
    X = Y := by
  have hcar : X.carrier = Y.carrier := by
    have hdomg : RELAT_1.dom g = Y.carrier := FUNCT_2.functionOf_dom_eq hg hXne
    rw [hgeq, (RELAT_1.th45 (X := X.carrier)).1] at hdomg
    exact hdomg
  have hinv_id : ∀ A, A ⊆ X.carrier → RELAT_1.invimage (RELAT_1.id X.carrier) A = A := by
    intro A hA; apply TARSKI.th1; intro x
    rw [RELAT_1.def14]
    constructor
    · rintro ⟨y, hxy, hyA⟩; exact ((RELAT_1.def10 X.carrier x y).mp hxy).2 ▸ hyA
    · intro hxA; exact ⟨x, (RELAT_1.def10 X.carrier x x).mpr ⟨hA x hxA, rfl⟩, hxA⟩
  have htop : X.topology = Y.topology := by
    apply TARSKI.th1; intro U
    constructor
    · intro hUX
      have hUsub : U ⊆ X.carrier := (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U hUX)
      have h1 := (TOPS_2.th43 hg (fun h => False.elim (hXne h))).mp hgc U hUsub hUX
      rwa [hgeq, hinv_id U hUsub] at h1
    · intro hUY
      have hUsub : U ⊆ Y.carrier := (ZFMISC_1.def1 Y.carrier U).mp (Y.topology_family U hUY)
      have h1 := (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc U hUsub hUY
      rwa [hfeq, hinv_id U (hcar ▸ hUsub)] at h1
  cases X with | mk X1 Xt Xf =>
  cases Y with | mk Y1 Yt Yf =>
  cases X1; cases Y1
  simp only at hcar htop; subst hcar; subst htop; rfl

/-- `YELLOW14:34` — if `corestr f : X → Image Y f` is continuous, then `f : X → Y` is continuous. -/
theorem th34 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hc : PRE_TOPC.isContinuous X (WAYBEL18.Image Y f) (WAYBEL18.corestr f)) :
    PRE_TOPC.isContinuous X Y f := by
  have hcf := WAYBEL18.corestr_isFunctionOf (X := X.toOneSorted) hYne hf
  have hIne := WAYBEL18.Image_nonempty (X := X.toOneSorted) hXne hYne hf
  rw [TOPS_2.th43 hf (fun h => False.elim (hYne h))]
  intro Q hQ hQo
  have hQr_sub : Q ∩ RELAT_1.rng f ⊆ (WAYBEL18.Image Y f).carrier :=
    fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hQr_open : PRE_TOPC.isOpen (WAYBEL18.Image Y f) (Q ∩ RELAT_1.rng f) :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hQr_sub, Q, hQ, hQo, rfl⟩
  have h1 := (TOPS_2.th43 hcf (fun h => False.elim (hIne h))).mp hc _ hQr_sub hQr_open
  have hinv : RELAT_1.invimage (WAYBEL18.corestr f) (Q ∩ RELAT_1.rng f) = RELAT_1.invimage f Q := by
    apply TARSKI.th1; intro x
    rw [WAYBEL18.corestr, RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨y, hxy, hy⟩; exact ⟨y, hxy, ((XBOOLE_0.def4 _ _ _).mp hy).1⟩
    · rintro ⟨y, hxy, hyQ⟩
      exact ⟨y, hxy, (XBOOLE_0.def4 _ _ _).mpr ⟨hyQ, (RELAT_1.rng_iff f y).mpr ⟨x, hxy⟩⟩⟩
  rwa [hinv] at h1

/-- Cluster registration: `incl Y` is continuous for a subspace `Y` of `X`. -/
theorem reg_incl_continuous {X Y : PRE_TOPC.TopStruct.{u}}
    (hsub : PRE_TOPC.isSubSpace Y X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (_hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isContinuous Y X (TMAP_1.incl Y) :=
  TMAP_1.th87 hXne hsub

/-- `YELLOW14:35` — if `f : T → T` satisfies `f * f = f`, then `corestr f * incl (Image f) = id (Image f)`. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier)
    (hidem : RELAT_1.comp f f = f) :
    RELAT_1.comp (TMAP_1.incl (WAYBEL18.Image T f)) (WAYBEL18.corestr f) =
      RELAT_1.id (WAYBEL18.Image T f).carrier := by
  have hfdom : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hsub : (WAYBEL18.Image T f).carrier ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hcomp_fn : FUNCT_1.isFunction (RELAT_1.comp (TMAP_1.incl (WAYBEL18.Image T f)) (WAYBEL18.corestr f)) :=
    FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction _) hf.1.1
  have hcomp_dom : RELAT_1.dom (RELAT_1.comp (TMAP_1.incl (WAYBEL18.Image T f)) (WAYBEL18.corestr f)) =
      (WAYBEL18.Image T f).carrier := by
    apply TARSKI.th1; intro x
    unfold TMAP_1.incl WAYBEL18.corestr
    rw [FUNCT_1.th11 (FUNCT_1.id_isFunction _).2, (RELAT_1.th45 (X := (WAYBEL18.Image T f).carrier)).1]
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · intro hx; refine ⟨hx, ?_⟩
      rw [FUNCT_1.th18 hx, hfdom]; exact hsub x hx
  refine FUNCT_1.th2 hcomp_fn (FUNCT_1.id_isFunction _)
    (hcomp_dom.trans (RELAT_1.th45 (X := (WAYBEL18.Image T f).carrier)).1.symm) (fun y hy => ?_)
  have hyI : y ∈ (WAYBEL18.Image T f).carrier := hcomp_dom ▸ hy
  rw [FUNCT_1.th18 hyI]
  have hyId : y ∈ RELAT_1.dom (TMAP_1.incl (WAYBEL18.Image T f)) :=
    (RELAT_1.th45 (X := (WAYBEL18.Image T f).carrier)).1.symm ▸ hyI
  unfold TMAP_1.incl at hyId; unfold TMAP_1.incl WAYBEL18.corestr
  rw [FUNCT_1.th13 (FUNCT_1.id_isFunction _).2 hf.1.1.2 hyId, FUNCT_1.th18 hyI]
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hyI
  rw [← FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hxdom, hidem]

/-- `YELLOW14:36` — `corestr (incl W) : W → Image Y (incl W)` is a homeomorphism. -/
theorem th36 {Y W : PRE_TOPC.TopStruct.{u}}
    (hsub : PRE_TOPC.isSubSpace W Y) :
    TOPS_2.isHomeomorphism W (WAYBEL18.Image Y (TMAP_1.incl W)) (WAYBEL18.corestr (TMAP_1.incl W)) := by
  have htop_eq : (WAYBEL18.Image Y (TMAP_1.incl W)) = W := by
    cases W with | mk W1 Wt Wf =>
    cases W1 with | mk Wc =>
    have hsub' : Wt = AXIOMS.sep (ZFMISC_1.bool Wc) (fun P => ∃ Q, Q ⊆ Y.carrier ∧ Q ∈ Y.topology ∧ P = Q ∩ Wc) := by
      apply TARSKI.th1; intro P
      rw [AXIOMS.sep_iff]
      constructor
      · intro hP
        have hPsub : P ⊆ Wc := (ZFMISC_1.def1 Wc P).mp (Wf P hP)
        obtain ⟨Q, hQ, hQo, hPQ⟩ := (hsub.2 P hPsub).mp hP
        exact ⟨(ZFMISC_1.def1 Wc P).mpr hPsub, Q, hQ, hQo, hPQ⟩
      · rintro ⟨hPb, Q, hQ, hQo, hPQ⟩
        exact (hsub.2 P ((ZFMISC_1.def1 Wc P).mp hPb)).mpr ⟨Q, hQ, hQo, hPQ⟩
    have hrng : RELAT_1.rng (TMAP_1.incl ⟨⟨Wc⟩, Wt, Wf⟩) = Wc := (RELAT_1.th45 (X := Wc)).2
    unfold WAYBEL18.Image
    rw [hrng]
    unfold PRE_TOPC.restrictTop
    simp only [← hsub']
  rw [htop_eq, WAYBEL18.corestr, TMAP_1.incl]
  exact id_isHomeomorphism W

/-- `YELLOW14:37` — product of `T_0` topological spaces is `T_0`. -/
theorem th37 {M J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet M J) (hTop : WAYBEL18.isTopStructYielding J)
    (_hNE : WAYBEL18.isNonEmptyTopYielding J)
    (_hTS : ∀ i, i ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt J i))
    (hT0 : ∀ i, i ∈ M → PRE_TOPC.isT0 (WAYBEL18.topAt J i)) :
    PRE_TOPC.isT0 (WAYBEL18.productTop M J) := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hC := (PRALG_1.def13 hJ h1s).1
  intro x y hxpt hypt hsame
  rcases hxpt with ⟨hPe, hx0⟩ | ⟨_, hx⟩
  · rcases hypt with ⟨_, hy0⟩ | ⟨hPne, _⟩
    · exact (TARSKI.th1 fun z => ⟨fun hz => False.elim (hx0 ⟨z, hz⟩), fun hz => False.elim (hy0 ⟨z, hz⟩)⟩)
    · exact False.elim (hPne hPe)
  · rcases hypt with ⟨hPe, _⟩ | ⟨_, hy⟩
    · exact False.elim (hPe ⟨x, hx⟩)
    · have ⟨hxfn, hxdom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hx
      have ⟨hyfn, hydom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hy
      refine FUNCT_1.th2 hxfn hyfn (hxdom.trans hydom.symm) (fun i hi => ?_)
      have hiM : i ∈ M := hxdom ▸ hi
      have hxi : FUNCT_1.apply x i ∈ (WAYBEL18.topAt J i).carrier :=
        carrier_topAt_eq hJ hTop hiM ▸ ((CARD_3.th9 hC.1 hxfn).mp hx).2 i (hC.2.symm ▸ hiM)
      have hyi : FUNCT_1.apply y i ∈ (WAYBEL18.topAt J i).carrier :=
        carrier_topAt_eq hJ hTop hiM ▸ ((CARD_3.th9 hC.1 hyfn).mp hy).2 i (hC.2.symm ▸ hiM)
      refine hT0 i hiM _ _ (mk_point hxi) (mk_point hyi) (fun V hVT hVo => ?_)
      have ⟨hUsub, hUo, hUmem⟩ := cylinder_spec hJ hTop hiM hVT hVo
      rw [← hUmem x hx, ← hUmem y hy]
      exact hsame _ hUsub hUo

/-- Cluster registration: `product (I --> T)` is `T_0` for a non-empty `T_0` `TopSpace`. -/
theorem reg_productConst_T0 {I : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) (hT0 : PRE_TOPC.isT0 T) :
    PRE_TOPC.isT0 (WAYBEL18.productTop I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T))) := by
  have ⟨hms, hty, htop⟩ := constTop_manySorted I T
  have hNE : WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) := by
    intro v hv S hS
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hms.1.2).mp hv
    have hST : S = T := WAYBEL18.encodeTopStruct_inj (hS.symm.trans (FUNCOP_1.th7 (hms.2 ▸ hj)))
    exact hST ▸ hTne
  have hTS : ∀ i, i ∈ I → PRE_TOPC.isTopSpace (WAYBEL18.topAt (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i) :=
    fun i hi => by rw [htop i hi]; exact hT
  have hT0' : ∀ i, i ∈ I → PRE_TOPC.isT0 (WAYBEL18.topAt (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i) :=
    fun i hi => by rw [htop i hi]; exact hT0
  exact th37 hms hty hNE hTS hT0'

/-- `YELLOW14:38` — product of `T_1` topological spaces is `T_1`. -/
theorem th38 {M J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet M J) (hTop : WAYBEL18.isTopStructYielding J)
    (_hNE : WAYBEL18.isNonEmptyTopYielding J)
    (_hTS : ∀ i, i ∈ M → PRE_TOPC.isTopSpace (WAYBEL18.topAt J i))
    (hT1 : ∀ i, i ∈ M → PRE_TOPC.isT1 (WAYBEL18.topAt J i)) :
    PRE_TOPC.isT1 (WAYBEL18.productTop M J) := by
  have h1s := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hJ.1 hTop
  have hC := (PRALG_1.def13 hJ h1s).1
  intro x y hxpt hypt hne
  rcases hxpt with ⟨hPe, hx0⟩ | ⟨_, hx⟩
  · rcases hypt with ⟨_, hy0⟩ | ⟨hPne, _⟩
    · exact False.elim (hne (TARSKI.th1 fun z => ⟨fun hz => False.elim (hx0 ⟨z, hz⟩), fun hz => False.elim (hy0 ⟨z, hz⟩)⟩))
    · exact False.elim (hPne hPe)
  · rcases hypt with ⟨hPe, _⟩ | ⟨_, hy⟩
    · exact False.elim (hPe ⟨x, hx⟩)
    · have ⟨hxfn, hxdom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hx
      have ⟨hyfn, hydom⟩ := WAYBEL18.productTop_constitutedFunctions hJ hTop hy
      have hex : ∃ i, i ∈ M ∧ FUNCT_1.apply x i ≠ FUNCT_1.apply y i :=
        Classical.byContradiction fun hall => hne (FUNCT_1.th2 hxfn hyfn (hxdom.trans hydom.symm) (fun i hi =>
          Classical.byContradiction fun hneq => hall ⟨i, hxdom ▸ hi, hneq⟩))
      obtain ⟨i, hi, hxyi⟩ := hex
      have hxi : FUNCT_1.apply x i ∈ (WAYBEL18.topAt J i).carrier :=
        carrier_topAt_eq hJ hTop hi ▸ ((CARD_3.th9 hC.1 hxfn).mp hx).2 i (hC.2.symm ▸ hi)
      have hyi : FUNCT_1.apply y i ∈ (WAYBEL18.topAt J i).carrier :=
        carrier_topAt_eq hJ hTop hi ▸ ((CARD_3.th9 hC.1 hyfn).mp hy).2 i (hC.2.symm ▸ hi)
      obtain ⟨V, hVT, hVo, hxiV, hyiC⟩ := hT1 i hi _ _ (mk_point hxi) (mk_point hyi) hxyi
      have hyiV : FUNCT_1.apply y i ∉ V := ((XBOOLE_0.def5 _ _ _).mp hyiC).2
      have ⟨hUsub, hUo, hUmem⟩ := cylinder_spec hJ hTop hi hVT hVo
      exact ⟨_, hUsub, hUo, (hUmem x hx).mpr hxiV,
        (XBOOLE_0.def5 _ _ _).mpr ⟨hy, fun hyU => hyiV ((hUmem y hy).mp hyU)⟩⟩

/-- Cluster registration: `product (I --> T)` is `T_1` for a non-empty `T_1` `TopSpace`. -/
theorem reg_productConst_T1 {I : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) (hT1 : PRE_TOPC.isT1 T) :
    PRE_TOPC.isT1 (WAYBEL18.productTop I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T))) := by
  have ⟨hms, hty, htop⟩ := constTop_manySorted I T
  have hNE : WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) := by
    intro v hv S hS
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hms.1.2).mp hv
    have hST : S = T := WAYBEL18.encodeTopStruct_inj (hS.symm.trans (FUNCOP_1.th7 (hms.2 ▸ hj)))
    exact hST ▸ hTne
  have hTS : ∀ i, i ∈ I → PRE_TOPC.isTopSpace (WAYBEL18.topAt (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i) :=
    fun i hi => by rw [htop i hi]; exact hT
  have hT1' : ∀ i, i ∈ I → PRE_TOPC.isT1 (WAYBEL18.topAt (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct T)) i) :=
    fun i hi => by rw [htop i hi]; exact hT1
  exact th38 hms hty hNE hTS hT1'

end YELLOW14
