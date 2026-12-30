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
public import MizarCCL.FUNCT_5
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.MONOID_0
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.PRALG_1
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_2
public import MizarCCL.YELLOW_3
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL10
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL17

/-!
# WAYBEL24: Scott-Continuous Functions, Part II

Full 1-to-1 Lean 4 translation of Mizar MML article `WAYBEL24`
("Scott-Continuous Functions, Part II" by Bartłomiej Skorulski).
-/

@[expose] public section

namespace WAYBEL24

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => not_mem_empty x (h0 ▸ hx)

private theorem mem_Funcs_iff {f X Y : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    f ∈ FUNCT_2.Funcs X Y ↔ FUNCT_2.isFunctionOf f X Y :=
  ⟨fun h => FUNCT_2.th66 h, fun h => FUNCT_2.th8 h (fun h0 => False.elim (hYne h0))⟩

private theorem powerRelStr_carrier_iff {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}} :
    f ∈ (YELLOW_1.powerRelStr S T).carrier ↔ FUNCT_2.isFunctionOf f S T.carrier := by
  rw [← YELLOW_1.th28 S T]
  exact mem_Funcs_iff hTne

private theorem powerRelStr_le_iff_apply {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    {f g : TarskiSet.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr S T).carrier) (hg : g ∈ (YELLOW_1.powerRelStr S T).carrier) :
    ORDERS_2.le (YELLOW_1.powerRelStr S T) f g ↔
      ∀ i, i ∈ S → ORDERS_2.le T (FUNCT_1.apply f i) (FUNCT_1.apply g i) :=
  YELLOW_1.powerRelStr_le_iff hf hg

private theorem prod_mem_iff {R S : ORDERS_2.RelStr.{u}} {p : TarskiSet.{u}} :
    p ∈ (YELLOW_3.prodRelStr R S).carrier ↔
      ∃ a b, a ∈ R.carrier ∧ b ∈ S.carrier ∧ p = TARSKI.pair a b := by
  change p ∈ ZFMISC_1.product R.carrier S.carrier ↔ _
  constructor
  · intro hp
    obtain ⟨a, b, ha, hb, hEq⟩ := (ZFMISC_1.def2 R.carrier S.carrier p).mp hp
    exact ⟨a, b, ha, hb, hEq⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨ha, hb⟩

private theorem prod_le_iff {R S : ORDERS_2.RelStr.{u}} {a1 a2 b1 b2 : TarskiSet.{u}} :
    ORDERS_2.le (YELLOW_3.prodRelStr R S) (TARSKI.pair a1 b1) (TARSKI.pair a2 b2) ↔
      ORDERS_2.le R a1 a2 ∧ ORDERS_2.le S b1 b2 :=
  (YELLOW_3.th11 (S1 := R) (S2 := S) (a := a1) (b := b1) (c := a2) (d := b2)).symm

private theorem sup_spec {L : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup X L ∈ L.carrier ∧
    (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y (YELLOW_0.sup X L)) ∧
    (∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y b) →
      ORDERS_2.le L (YELLOW_0.sup X L) b) := by
  have h := YELLOW_0.def9 hex
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem inf_spec {L : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf X L ∈ L.carrier ∧
    (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L (YELLOW_0.inf X L) y) ∧
    (∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L b y) →
      ORDERS_2.le L b (YELLOW_0.inf X L)) := by
  have h := YELLOW_0.def10 hex
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem mk_exSupOf {L : ORDERS_2.RelStr.{u}} (hA : ORDERS_2.isAntisymmetric L)
    {X s : TarskiSet.{u}} (hs : s ∈ L.carrier)
    (hub : ∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y s)
    (hlub : ∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y b) → ORDERS_2.le L s b) :
    YELLOW_0.exSupOf X L :=
  ⟨s, hs, hub, hlub, fun c hc hcu hcl => hA c s hc hs (hcl s hs hub) (hlub c hc hcu)⟩

private theorem mk_exInfOf {L : ORDERS_2.RelStr.{u}} (hA : ORDERS_2.isAntisymmetric L)
    {X s : TarskiSet.{u}} (hs : s ∈ L.carrier)
    (hlb : ∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L s y)
    (hglb : ∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L b y) → ORDERS_2.le L b s) :
    YELLOW_0.exInfOf X L :=
  ⟨s, hs, hlb, hglb, fun c hc hcl hcg => hA c s hc hs (hglb c hc hcl) (hcg s hs hlb)⟩

private theorem sup_eq_of_isLub {L : ORDERS_2.RelStr.{u}} (hA : ORDERS_2.isAntisymmetric L)
    {X s : TarskiSet.{u}} (hs : s ∈ L.carrier)
    (hub : ∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y s)
    (hlub : ∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L y b) → ORDERS_2.le L s b) :
    YELLOW_0.sup X L = s := by
  have hex : YELLOW_0.exSupOf X L := mk_exSupOf hA hs hub hlub
  have hs' := sup_spec hex
  exact hA _ _ hs'.1 hs (hs'.2.2 s hs hub) (hlub _ hs'.1 hs'.2.1)

private theorem inf_eq_of_isGlb {L : ORDERS_2.RelStr.{u}} (hA : ORDERS_2.isAntisymmetric L)
    {X s : TarskiSet.{u}} (hs : s ∈ L.carrier)
    (hlb : ∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L s y)
    (hglb : ∀ b, b ∈ L.carrier → (∀ y, y ∈ L.carrier → y ∈ X → ORDERS_2.le L b y) → ORDERS_2.le L b s) :
    YELLOW_0.inf X L = s := by
  have hex : YELLOW_0.exInfOf X L := mk_exInfOf hA hs hlb hglb
  have hs' := inf_spec hex
  exact hA _ _ hs'.1 hs (hglb _ hs'.1 hs'.2.1) (hs'.2.2 s hs hlb)

/-! ## Section 1: Monotone maps, `Bottom`/`Top` of `MonMaps`, Schemes, and `Proj` (`Th1`–`Th19`) -/

/-- `WAYBEL24:1` — for up-complete Scott TopLattices `S, T` and `M ⊆ SCMaps(S, T)`,
if `ex_sup_of M (SCMaps(S, T))` then `sup M (SCMaps(S, T))` is a continuous function `S → T`. -/
theorem th1 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {M : TarskiSet.{u}} (_hM : M ⊆ (WAYBEL17.SCMaps S T).carrier)
    (hex : YELLOW_0.exSupOf M (WAYBEL17.SCMaps S T)) :
    FUNCT_2.isFunctionOf (YELLOW_0.sup M (WAYBEL17.SCMaps S T)) S.carrier T.carrier ∧
      PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct (YELLOW_0.sup M (WAYBEL17.SCMaps S T)) := by
  have hmem : YELLOW_0.sup M (WAYBEL17.SCMaps S T) ∈ (WAYBEL17.SCMaps S T).carrier := (sup_spec hex).1
  have hpair := (AXIOMS.sep_iff _ _ _).mp hmem
  have hfn : FUNCT_2.isFunctionOf (YELLOW_0.sup M (WAYBEL17.SCMaps S T)) S.carrier T.carrier :=
    (mem_Funcs_iff hTne).mp (((YELLOW_1.def6 S.toRelStr T.toRelStr).2.2 _).mp hpair.1).1
  exact ⟨hfn, (WAYBEL17.def2 hSP hSup hSSc hTP hTup hTSc hTne hfn).mp hmem⟩

/-- Cluster registration: constant function between reflexive `RelStr`s is monotone. -/
theorem reg_const_monotone {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hconst : FUNCT_1.isConstant f) :
    ORDERS_3.isMonotone S T f := by
  intro x y hx hy _
  have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have heq : FUNCT_1.apply f x = FUNCT_1.apply f y :=
    FUNCT_1.def10.mp hconst x y (hfdom.symm ▸ hx) (hfdom.symm ▸ hy)
  rw [heq]
  exact hTr _ (FUNCT_2.th5 hf hTne hy)

/-- Cluster registration: `S --> a` is monotone. -/
theorem reg_mapsTo_monotone {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTr : ORDERS_2.isReflexive T)
    {a : TarskiSet.{u}} (ha : a ∈ T.carrier) :
    ORDERS_3.isMonotone S T (FUNCOP_1.mapsTo S.carrier a) := by
  intro x y hx hy _
  rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]
  exact hTr a ha

/-- `WAYBEL24:2` — `Bottom MonMaps(S, T) = S --> Bottom T`. -/
theorem th2 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTlb : YELLOW_0.isLowerBounded T) :
    YELLOW_0.Bottom (YELLOW_1.MonMaps S T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T) := by
  have hbotT_ex : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) T := by
    obtain ⟨b, hb, hble⟩ := hTlb
    exact mk_exSupOf hTa hb (fun _ _ h => False.elim (not_mem_empty _ h)) (fun c hc _ => hble c hc hc)
  have hbotT_mem : YELLOW_0.Bottom T ∈ T.carrier := (sup_spec hbotT_ex).1
  have hbotT_le : ∀ y, y ∈ T.carrier → ORDERS_2.le T (YELLOW_0.Bottom T) y := fun y hy =>
    (sup_spec hbotT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T)
  have hc_fn : FUNCT_2.isFunctionOf c S.carrier T.carrier := FUNCOP_1.th45 S.carrier T.carrier _ hbotT_mem
  have hc_mon : ORDERS_3.isMonotone S T c := reg_mapsTo_monotone hSne hTr hbotT_mem
  have hc_mem : c ∈ (YELLOW_1.MonMaps S T).carrier :=
    ((YELLOW_1.def6 S T).2.2 c).mpr ⟨(mem_Funcs_iff hTne).mpr hc_fn, hc_mon⟩
  have hManti : ORDERS_2.isAntisymmetric (YELLOW_1.MonMaps S T) := by
    intro f g hf hg hfg hgf
    have hfP : f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 f hf
    have hgP : g ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 g hg
    have hfFn : FUNCT_2.isFunctionOf f S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hfP
    have hgFn : FUNCT_2.isFunctionOf g S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hgP
    have hfg' := (powerRelStr_le_iff_apply hfP hgP).mp ((YELLOW_1.def6 S T).1.2 _ hfg)
    have hgf' := (powerRelStr_le_iff_apply hgP hfP).mp ((YELLOW_1.def6 S T).1.2 _ hgf)
    refine FUNCT_1.th2 hfFn.1.1 hgFn.1.1
      ((FUNCT_2.functionOf_dom_eq hfFn hTne).trans (FUNCT_2.functionOf_dom_eq hgFn hTne).symm) (fun x hx => ?_)
    have hxS : x ∈ S.carrier := (FUNCT_2.functionOf_dom_eq hfFn hTne) ▸ hx
    exact hTa _ _ (FUNCT_2.th5 hfFn hTne hxS) (FUNCT_2.th5 hgFn hTne hxS) (hfg' x hxS) (hgf' x hxS)
  refine sup_eq_of_isLub hManti hc_mem (fun _ _ h => False.elim (not_mem_empty _ h)) (fun b hb _ => ?_)
  have hcP : c ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 c hc_mem
  have hbP : b ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 b hb
  have hbFn : FUNCT_2.isFunctionOf b S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hbP
  have hleP : ORDERS_2.le (YELLOW_1.powerRelStr S.carrier T) c b :=
    (powerRelStr_le_iff_apply hcP hbP).mpr (fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]; exact hbotT_le _ (FUNCT_2.th5 hbFn hTne hi))
  have hfull := (YELLOW_1.def6 S T).2.1
  change TARSKI.pair c b ∈ (YELLOW_1.MonMaps S T).InternalRel
  rw [hfull]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hleP, ZFMISC_1.th87.mpr ⟨hc_mem, hb⟩⟩

/-- `WAYBEL24:3` — `Top MonMaps(S, T) = S --> Top T`. -/
theorem th3 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTub : YELLOW_0.isUpperBounded T) :
    YELLOW_0.Top (YELLOW_1.MonMaps S T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T) := by
  have htopT_ex : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) T := by
    obtain ⟨b, hb, hble⟩ := hTub
    exact mk_exInfOf hTa hb (fun _ _ h => False.elim (not_mem_empty _ h)) (fun c hc _ => hble c hc hc)
  have htopT_mem : YELLOW_0.Top T ∈ T.carrier := (inf_spec htopT_ex).1
  have hle_topT : ∀ y, y ∈ T.carrier → ORDERS_2.le T y (YELLOW_0.Top T) := fun y hy =>
    (inf_spec htopT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)
  have hc_fn : FUNCT_2.isFunctionOf c S.carrier T.carrier := FUNCOP_1.th45 S.carrier T.carrier _ htopT_mem
  have hc_mon : ORDERS_3.isMonotone S T c := reg_mapsTo_monotone hSne hTr htopT_mem
  have hc_mem : c ∈ (YELLOW_1.MonMaps S T).carrier :=
    ((YELLOW_1.def6 S T).2.2 c).mpr ⟨(mem_Funcs_iff hTne).mpr hc_fn, hc_mon⟩
  have hManti : ORDERS_2.isAntisymmetric (YELLOW_1.MonMaps S T) := by
    intro f g hf hg hfg hgf
    have hfP : f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 f hf
    have hgP : g ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 g hg
    have hfFn : FUNCT_2.isFunctionOf f S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hfP
    have hgFn : FUNCT_2.isFunctionOf g S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hgP
    have hfg' := (powerRelStr_le_iff_apply hfP hgP).mp ((YELLOW_1.def6 S T).1.2 _ hfg)
    have hgf' := (powerRelStr_le_iff_apply hgP hfP).mp ((YELLOW_1.def6 S T).1.2 _ hgf)
    refine FUNCT_1.th2 hfFn.1.1 hgFn.1.1
      ((FUNCT_2.functionOf_dom_eq hfFn hTne).trans (FUNCT_2.functionOf_dom_eq hgFn hTne).symm) (fun x hx => ?_)
    have hxS : x ∈ S.carrier := (FUNCT_2.functionOf_dom_eq hfFn hTne) ▸ hx
    exact hTa _ _ (FUNCT_2.th5 hfFn hTne hxS) (FUNCT_2.th5 hgFn hTne hxS) (hfg' x hxS) (hgf' x hxS)
  refine inf_eq_of_isGlb hManti hc_mem (fun _ _ h => False.elim (not_mem_empty _ h)) (fun b hb _ => ?_)
  have hcP : c ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 c hc_mem
  have hbP : b ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (YELLOW_1.def6 S T).1.1 b hb
  have hbFn : FUNCT_2.isFunctionOf b S.carrier T.carrier := (powerRelStr_carrier_iff hTne).mp hbP
  have hleP : ORDERS_2.le (YELLOW_1.powerRelStr S.carrier T) b c :=
    (powerRelStr_le_iff_apply hbP hcP).mpr (fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]; exact hle_topT _ (FUNCT_2.th5 hbFn hTne hi))
  have hfull := (YELLOW_1.def6 S T).2.1
  change TARSKI.pair b c ∈ (YELLOW_1.MonMaps S T).InternalRel
  rw [hfull]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hleP, ZFMISC_1.th87.mpr ⟨hb, hc_mem⟩⟩

/-- `WAYBEL24:sch FuncFraenkelSL` — `f.:{A(x) | x ∈ B, P x} = {f.(A(x)) | x ∈ B, P x}`. -/
theorem sch_FuncFraenkelSL {B C : ORDERS_2.RelStr.{u}}
    (A : TarskiSet.{u} → TarskiSet.{u}) (hA : ∀ x, x ∈ B.carrier → A x ∈ C.carrier)
    {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hdom : C.carrier ⊆ RELAT_1.dom f)
    (P : TarskiSet.{u} → Prop) :
    RELAT_1.image f (AXIOMS.sep C.carrier (fun y => ∃ x, x ∈ B.carrier ∧ P x ∧ y = A x)) =
      AXIOMS.sep (RELAT_1.rng f) (fun z => ∃ x, x ∈ B.carrier ∧ P x ∧ z = FUNCT_1.apply f (A x)) := by
  apply TARSKI.th1; intro z
  rw [RELAT_1.def13, AXIOMS.sep_iff]
  constructor
  · rintro ⟨y, hyz, hyS⟩
    obtain ⟨_, x, hxB, hPx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hyS
    have hzeq : z = FUNCT_1.apply f (A x) := ((FUNCT_1.th1 hf.2).mp hyz).2
    have hzrng : z ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.2).mpr ⟨A x, hdom _ (hA x hxB), hzeq⟩
    exact ⟨hzrng, x, hxB, hPx, hzeq⟩
  · rintro ⟨_, x, hxB, hPx, rfl⟩
    have hAxC : A x ∈ C.carrier := hA x hxB
    exact ⟨A x, (FUNCT_1.th1 hf.2).mpr ⟨hdom _ hAxC, rfl⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hAxC, x, hxB, hPx, rfl⟩⟩

/-- `WAYBEL24:sch Fraenkel6A` — Fraenkel set equality under equivalent predicates `P ↔ Q`. -/
theorem sch_Fraenkel6A {B : ORDERS_2.RelStr.{u}} (U : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u}) (P Q : TarskiSet.{u} → Prop)
    (hPQ : ∀ v, v ∈ B.carrier → (P v ↔ Q v)) :
    AXIOMS.sep U (fun y => ∃ v, v ∈ B.carrier ∧ P v ∧ y = F v) =
      AXIOMS.sep U (fun y => ∃ v, v ∈ B.carrier ∧ Q v ∧ y = F v) := by
  apply TARSKI.th1; intro y
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  exact ⟨fun ⟨hyU, v, hvB, hPv, hEq⟩ => ⟨hyU, v, hvB, (hPQ v hvB).mp hPv, hEq⟩,
    fun ⟨hyU, v, hvB, hQv, hEq⟩ => ⟨hyU, v, hvB, (hPQ v hvB).mpr hQv, hEq⟩⟩

/-- `WAYBEL24:4` — for complete LATTICEs `S, T` and monotone `f : S → T`, `f.x = sup (f.:downarrow x)`. -/
theorem th4 {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T) (_hTC : LATTICE3.isCompletePoset T)
    {f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) (hx : x ∈ S.carrier) :
    FUNCT_1.apply f x = YELLOW_0.sup (RELAT_1.image f (WAYBEL_0.downarrowPt S x)) T := by
  have hfxT : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hf hTne hx
  have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  symm
  refine sup_eq_of_isLub hTP.2.2 hfxT (fun y _ hy => ?_) (fun b hb hbu => ?_)
  · obtain ⟨w, hwy, hwD⟩ := (RELAT_1.def13 f _ y).mp hy
    have hwS : w ∈ S.carrier := WAYBEL_0.downarrow_sub S (TARSKI.singleton x) w hwD
    have hwx : ORDERS_2.le S w x := (WAYBEL_0.th17 hx hwS).mp hwD
    have hyeq : y = FUNCT_1.apply f w := ((FUNCT_1.th1 hf.1.1.2).mp hwy).2
    rw [hyeq]; exact hmon w x hwS hx hwx
  · have hxD : x ∈ WAYBEL_0.downarrowPt S x :=
      (WAYBEL_0.th17 hx hx).mpr (hSP.1 x hx)
    have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f (WAYBEL_0.downarrowPt S x) :=
      (RELAT_1.def13 f _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, rfl⟩, hxD⟩
    exact hbu _ hfxT hfx_im

/-- `WAYBEL24:5` — `f.x = sup ({f.w | w ∈ S, w ≤ x}, T)`. -/
theorem th5 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) (hx : x ∈ S.carrier) :
    FUNCT_1.apply f x =
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w x ∧ y = FUNCT_1.apply f w)) T := by
  have heq : RELAT_1.image f (WAYBEL_0.downarrowPt S x) =
      AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w x ∧ y = FUNCT_1.apply f w) := by
    have hfdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
    apply TARSKI.th1; intro y
    rw [RELAT_1.def13, AXIOMS.sep_iff]
    constructor
    · rintro ⟨w, hwy, hwD⟩
      have hwS : w ∈ S.carrier := WAYBEL_0.downarrow_sub S (TARSKI.singleton x) w hwD
      have hwx : ORDERS_2.le S w x := (WAYBEL_0.th17 hx hwS).mp hwD
      have hyeq : y = FUNCT_1.apply f w := ((FUNCT_1.th1 hf.1.1.2).mp hwy).2
      exact ⟨hyeq ▸ FUNCT_2.th5 hf hTne hwS, w, hwS, hwx, hyeq⟩
    · rintro ⟨_, w, hwS, hwx, rfl⟩
      exact ⟨w, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hwS, rfl⟩,
        (WAYBEL_0.th17 hx hwS).mpr hwx⟩
  rw [← heq]
  exact th4 hSne hTne hSP hTP hTC hf hmon hx

/-- `WAYBEL24:6` — if `ex_sup_of F (T |^ S.carrier)`, then `sup F` is a function `S → T`. -/
theorem th6 {S T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {F : TarskiSet.{u}} (_hF : F ⊆ (YELLOW_1.powerRelStr S.carrier T).carrier)
    (hex : YELLOW_0.exSupOf F (YELLOW_1.powerRelStr S.carrier T)) :
    FUNCT_2.isFunctionOf (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) S.carrier T.carrier :=
  (powerRelStr_carrier_iff hTne).mp (sup_spec hex).1

/-- `WAYBEL24:def 1` — `Proj(f, x) := (curry f).x : X2 → Y`. -/
noncomputable def Proj1 (f x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_5.curry f) x

theorem Proj1_isFunctionOf {X1 X2 Y : ORDERS_2.RelStr.{u}}
    (_hX1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (hX2ne : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr X1 X2).carrier Y.carrier)
    (hx : x ∈ X1.carrier) :
    FUNCT_2.isFunctionOf (Proj1 f x) X2.carrier Y.carrier := by
  have hfdom : RELAT_1.dom f = ZFMISC_1.product X1.carrier X2.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  have hslice_dom : FUNCT_5.currySliceDom f x = X2.carrier := by
    apply TARSKI.th1; intro y
    rw [FUNCT_5.currySliceDom_iff, hfdom, ZFMISC_1.th87]
    exact ⟨fun h => h.2, fun hy => ⟨hx, hy⟩⟩
  have hx_p1 : x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) := by
    obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hX2ne
    exact (XTUPLE_0.def4 _ x).mpr ⟨y0, hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy0⟩⟩
  obtain ⟨g, hgfn, hgeq, hgdom, hgapp⟩ := (FUNCT_5.def1 f).2 x hx_p1
  have hproj_eq : Proj1 f x = g := hgeq
  rw [hproj_eq]
  refine ⟨⟨hgfn, fun p hp => ?_⟩, fun _ => hgdom.trans hslice_dom, fun h0 => False.elim (hYne h0)⟩
  obtain ⟨y, z, rfl⟩ := hgfn.1 p hp
  have ⟨hy, hz⟩ := (FUNCT_1.th1 hgfn.2).mp hp
  have hy2 : y ∈ X2.carrier := hslice_dom ▸ hgdom ▸ hy
  have hz_eq : z = FUNCT_1.apply f (TARSKI.pair x y) := hz.trans (hgapp y hy)
  exact ZFMISC_1.th87.mpr ⟨hy2, hz_eq ▸ FUNCT_2.th5 hf hYne (ZFMISC_1.th87.mpr ⟨hx, hy2⟩)⟩

/-- `WAYBEL24:7` — `(Proj(f, x)).y = f.(x, y)`. -/
theorem th7 {X1 X2 Y : ORDERS_2.RelStr.{u}}
    (_hX1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (_hX2ne : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr X1 X2).carrier Y.carrier)
    (hx : x ∈ X1.carrier) (hy : y ∈ X2.carrier) :
    FUNCT_1.apply (Proj1 f x) y = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hfdom : RELAT_1.dom f = ZFMISC_1.product X1.carrier X2.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  have hx_p1 : x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) :=
    (XTUPLE_0.def4 _ x).mpr ⟨y, hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩
  obtain ⟨g, _, hgeq, hgdom, hgapp⟩ := (FUNCT_5.def1 f).2 x hx_p1
  change FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry f) x) y = _
  rw [hgeq]
  have hy_s : y ∈ RELAT_1.dom g :=
    hgdom.symm ▸ (FUNCT_5.currySliceDom_iff f x y).mpr (hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  exact hgapp y hy_s

/-- `WAYBEL24:def 2` — `Proj(f, y) := (curry' f).y : X1 → Y`. -/
noncomputable def Proj2 (f y : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_5.curry' f) y

theorem Proj2_isFunctionOf {X1 X2 Y : ORDERS_2.RelStr.{u}}
    (hX1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (_hX2ne : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr X1 X2).carrier Y.carrier)
    (hy : y ∈ X2.carrier) :
    FUNCT_2.isFunctionOf (Proj2 f y) X1.carrier Y.carrier := by
  have hfdom : RELAT_1.dom f = ZFMISC_1.product X1.carrier X2.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  have hsw_dom : RELAT_1.dom (FUNCT_4.swapDom f) = ZFMISC_1.product X2.carrier X1.carrier := by
    apply TARSKI.th1; intro p
    rw [(FUNCT_4.def2 f).1]
    constructor
    · rintro ⟨a, b, rfl, hab⟩
      have ⟨ha, hb⟩ := ZFMISC_1.th87.mp (hfdom ▸ hab)
      exact ZFMISC_1.th87.mpr ⟨hb, ha⟩
    · intro hp
      obtain ⟨b, a, hb, ha, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
      exact ⟨a, b, rfl, hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩
  have hslice_dom : FUNCT_5.currySliceDom (FUNCT_4.swapDom f) y = X1.carrier := by
    apply TARSKI.th1; intro x
    rw [FUNCT_5.currySliceDom_iff, hsw_dom, ZFMISC_1.th87]
    exact ⟨fun h => h.2, fun hx => ⟨hy, hx⟩⟩
  have hy_p1 : y ∈ XTUPLE_0.proj1 (RELAT_1.dom (FUNCT_4.swapDom f)) := by
    obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hX1ne
    exact (XTUPLE_0.def4 _ y).mpr ⟨x0, hsw_dom.symm ▸ ZFMISC_1.th87.mpr ⟨hy, hx0⟩⟩
  obtain ⟨g, hgfn, hgeq, hgdom, _⟩ := (FUNCT_5.def1 (FUNCT_4.swapDom f)).2 y hy_p1
  have hproj_eq : Proj2 f y = g := hgeq
  rw [hproj_eq]
  refine ⟨⟨hgfn, fun p hp => ?_⟩, fun _ => hgdom.trans hslice_dom, fun h0 => False.elim (hYne h0)⟩
  obtain ⟨x, z, rfl⟩ := hgfn.1 p hp
  have ⟨hx, hz⟩ := (FUNCT_1.th1 hgfn.2).mp hp
  have hx1 : x ∈ X1.carrier := hslice_dom ▸ hgdom ▸ hx
  have hz_eq : z = FUNCT_1.apply f (TARSKI.pair x y) := by
    rw [hz, ← hproj_eq]; unfold Proj2
    exact (FUNCT_5.th70 hYne hf hx1 hy).symm
  exact ZFMISC_1.th87.mpr ⟨hx1, hz_eq ▸ FUNCT_2.th5 hf hYne (ZFMISC_1.th87.mpr ⟨hx1, hy⟩)⟩

/-- `WAYBEL24:8` — `(Proj(f, y)).x = f.(x, y)`. -/
theorem th8 {X1 X2 Y : ORDERS_2.RelStr.{u}}
    (_hX1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (_hX2ne : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr X1 X2).carrier Y.carrier)
    (hx : x ∈ X1.carrier) (hy : y ∈ X2.carrier) :
    FUNCT_1.apply (Proj2 f y) x = FUNCT_1.apply f (TARSKI.pair x y) :=
  (FUNCT_5.th70 hYne hf hx hy).symm

/-- `WAYBEL24:9` — `Proj(f, a).b = Proj(f, b).a`. -/
theorem th9 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f a b : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hb : b ∈ S.carrier) :
    FUNCT_1.apply (Proj1 f a) b = FUNCT_1.apply (Proj2 f b) a := by
  rw [th7 hRne hSne hTne hf ha hb, th8 hRne hSne hTne hf ha hb]

/-- Cluster registration: existence of an antitone function `S → T` for reflexive `T`. -/
theorem reg_antitone_exists {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧ WAYBEL_0.isAntitone S T f := by
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 hTne
  refine ⟨FUNCOP_1.mapsTo S.carrier t0, FUNCOP_1.th45 S.carrier T.carrier t0 ht0, fun x y hx hy _ => ?_⟩
  rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]; exact hTr t0 ht0

/-- `WAYBEL24:10` — if `f : [:R, S:] → T` is monotone, then `Proj(f, a)` and `Proj(f, b)` are monotone. -/
theorem th10 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f a b : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hb : b ∈ S.carrier)
    (hmon : ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f) :
    ORDERS_3.isMonotone S T (Proj1 f a) ∧ ORDERS_3.isMonotone R T (Proj2 f b) := by
  constructor
  · intro x y hx hy hxy
    rw [th7 hRne hSne hTne hf ha hx, th7 hRne hSne hTne hf ha hy]
    exact hmon (TARSKI.pair a x) (TARSKI.pair a y)
      (prod_mem_iff.mpr ⟨a, x, ha, hx, rfl⟩) (prod_mem_iff.mpr ⟨a, y, ha, hy, rfl⟩)
      (prod_le_iff.mpr ⟨hRr a ha, hxy⟩)
  · intro x y hx hy hxy
    rw [th8 hRne hSne hTne hf hx hb, th8 hRne hSne hTne hf hy hb]
    exact hmon (TARSKI.pair x b) (TARSKI.pair y b)
      (prod_mem_iff.mpr ⟨x, b, hx, hb, rfl⟩) (prod_mem_iff.mpr ⟨y, b, hy, hb, rfl⟩)
      (prod_le_iff.mpr ⟨hxy, hSr b hb⟩)

/-- `WAYBEL24:11` — if `f : [:R, S:] → T` is antitone, then `Proj(f, a)` and `Proj(f, b)` are antitone. -/
theorem th11 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f a b : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hb : b ∈ S.carrier)
    (hant : WAYBEL_0.isAntitone (YELLOW_3.prodRelStr R S) T f) :
    WAYBEL_0.isAntitone S T (Proj1 f a) ∧ WAYBEL_0.isAntitone R T (Proj2 f b) := by
  constructor
  · intro x y hx hy hxy
    rw [th7 hRne hSne hTne hf ha hx, th7 hRne hSne hTne hf ha hy]
    exact hant (TARSKI.pair a x) (TARSKI.pair a y)
      (prod_mem_iff.mpr ⟨a, x, ha, hx, rfl⟩) (prod_mem_iff.mpr ⟨a, y, ha, hy, rfl⟩)
      (prod_le_iff.mpr ⟨hRr a ha, hxy⟩)
  · intro x y hx hy hxy
    rw [th8 hRne hSne hTne hf hx hb, th8 hRne hSne hTne hf hy hb]
    exact hant (TARSKI.pair x b) (TARSKI.pair y b)
      (prod_mem_iff.mpr ⟨x, b, hx, hb, rfl⟩) (prod_mem_iff.mpr ⟨y, b, hy, hb, rfl⟩)
      (prod_le_iff.mpr ⟨hxy, hSr b hb⟩)

/-- Cluster registrations for `Proj1`/`Proj2` preserving monotone and antitone. -/
theorem reg_Proj1_monotone {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f a : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hmon : ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f) :
    ORDERS_3.isMonotone S T (Proj1 f a) := by
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hSne
  exact (th10 hRne hSne hTne hRr hSr hf ha hb hmon).1

theorem reg_Proj2_monotone {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f b : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hb : b ∈ S.carrier) (hmon : ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f) :
    ORDERS_3.isMonotone R T (Proj2 f b) := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hRne
  exact (th10 hRne hSne hTne hRr hSr hf ha hb hmon).2

theorem reg_Proj1_antitone {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f a : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hant : WAYBEL_0.isAntitone (YELLOW_3.prodRelStr R S) T f) :
    WAYBEL_0.isAntitone S T (Proj1 f a) := by
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hSne
  exact (th11 hRne hSne hTne hRr hSr hf ha hb hant).1

theorem reg_Proj2_antitone {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRr : ORDERS_2.isReflexive R) (hSr : ORDERS_2.isReflexive S)
    {f b : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hb : b ∈ S.carrier) (hant : WAYBEL_0.isAntitone (YELLOW_3.prodRelStr R S) T f) :
    WAYBEL_0.isAntitone R T (Proj2 f b) := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hRne
  exact (th11 hRne hSne hTne hRr hSr hf ha hb hant).2

/-- `WAYBEL24:12` — separate monotonicity implies joint monotonicity. -/
theorem th12 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTt : ORDERS_2.isTransitive T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hsep : ∀ a b, a ∈ R.carrier → b ∈ S.carrier →
      ORDERS_3.isMonotone S T (Proj1 f a) ∧ ORDERS_3.isMonotone R T (Proj2 f b)) :
    ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f := by
  intro p q hp hq hpq
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := prod_mem_iff.mp hp
  obtain ⟨a2, b2, ha2, hb2, rfl⟩ := prod_mem_iff.mp hq
  obtain ⟨ha, hb⟩ := prod_le_iff.mp hpq
  have h1 : ORDERS_2.le T (FUNCT_1.apply f (TARSKI.pair a1 b1)) (FUNCT_1.apply f (TARSKI.pair a1 b2)) := by
    rw [← th7 hRne hSne hTne hf ha1 hb1, ← th7 hRne hSne hTne hf ha1 hb2]
    exact (hsep a1 b1 ha1 hb1).1 b1 b2 hb1 hb2 hb
  have h2 : ORDERS_2.le T (FUNCT_1.apply f (TARSKI.pair a1 b2)) (FUNCT_1.apply f (TARSKI.pair a2 b2)) := by
    rw [← th8 hRne hSne hTne hf ha1 hb2, ← th8 hRne hSne hTne hf ha2 hb2]
    exact (hsep a1 b2 ha1 hb2).2 a1 a2 ha1 ha2 ha
  exact hTt _ _ _ (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a1, b1, ha1, hb1, rfl⟩))
    (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a1, b2, ha1, hb2, rfl⟩))
    (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a2, b2, ha2, hb2, rfl⟩)) h1 h2

/-- `WAYBEL24:13` — separate antitonicity implies joint antitonicity. -/
theorem th13 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTt : ORDERS_2.isTransitive T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hsep : ∀ a b, a ∈ R.carrier → b ∈ S.carrier →
      WAYBEL_0.isAntitone S T (Proj1 f a) ∧ WAYBEL_0.isAntitone R T (Proj2 f b)) :
    WAYBEL_0.isAntitone (YELLOW_3.prodRelStr R S) T f := by
  intro p q hp hq hpq
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := prod_mem_iff.mp hp
  obtain ⟨a2, b2, ha2, hb2, rfl⟩ := prod_mem_iff.mp hq
  obtain ⟨ha, hb⟩ := prod_le_iff.mp hpq
  have h1 : ORDERS_2.le T (FUNCT_1.apply f (TARSKI.pair a2 b2)) (FUNCT_1.apply f (TARSKI.pair a1 b2)) := by
    rw [← th8 hRne hSne hTne hf ha2 hb2, ← th8 hRne hSne hTne hf ha1 hb2]
    exact (hsep a1 b2 ha1 hb2).2 a1 a2 ha1 ha2 ha
  have h2 : ORDERS_2.le T (FUNCT_1.apply f (TARSKI.pair a1 b2)) (FUNCT_1.apply f (TARSKI.pair a1 b1)) := by
    rw [← th7 hRne hSne hTne hf ha1 hb2, ← th7 hRne hSne hTne hf ha1 hb1]
    exact (hsep a1 b1 ha1 hb1).1 b1 b2 hb1 hb2 hb
  exact hTt _ _ _ (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a2, b2, ha2, hb2, rfl⟩))
    (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a1, b2, ha1, hb2, rfl⟩))
    (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a1, b1, ha1, hb1, rfl⟩)) h1 h2

/-- `WAYBEL24:14` — `Proj(f, b).:X = f.:[:X, {b}:]`. -/
theorem th14 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f b X : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hb : b ∈ S.carrier) (hX : X ⊆ R.carrier) :
    RELAT_1.image (Proj2 f b) X = RELAT_1.image f (ZFMISC_1.product X (TARSKI.singleton b)) := by
  have hp2 := Proj2_isFunctionOf hRne hSne hTne hf hb
  have hp2dom : RELAT_1.dom (Proj2 f b) = R.carrier := FUNCT_2.functionOf_dom_eq hp2 hTne
  have hfdom : RELAT_1.dom f = ZFMISC_1.product R.carrier S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  apply TARSKI.th1; intro z
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨x, hxz, hxX⟩
    have hxR : x ∈ R.carrier := hX x hxX
    have hzeq : z = FUNCT_1.apply f (TARSKI.pair x b) :=
      (((FUNCT_1.th1 hp2.1.1.2).mp hxz).2).trans (th8 hRne hSne hTne hf hxR hb)
    exact ⟨TARSKI.pair x b, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hxR, hb⟩, hzeq⟩,
      ZFMISC_1.th87.mpr ⟨hxX, (TARSKI.def1 b b).mpr rfl⟩⟩
  · rintro ⟨p, hpz, hpP⟩
    obtain ⟨x, y, hxX, hyb, rfl⟩ := (ZFMISC_1.def2 X (TARSKI.singleton b) p).mp hpP
    have hy_eq : y = b := (TARSKI.def1 b y).mp hyb
    subst hy_eq
    have hxR : x ∈ R.carrier := hX x hxX
    have hzeq : z = FUNCT_1.apply (Proj2 f y) x :=
      (((FUNCT_1.th1 hf.1.1.2).mp hpz).2).trans (th8 hRne hSne hTne hf hxR hb).symm
    exact ⟨x, (FUNCT_1.th1 hp2.1.1.2).mpr ⟨hp2dom.symm ▸ hxR, hzeq⟩, hxX⟩

/-- `WAYBEL24:15` — `Proj(f, b).:X = f.:[:{b}, X:]`. -/
theorem th15 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f b X : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hb : b ∈ R.carrier) (hX : X ⊆ S.carrier) :
    RELAT_1.image (Proj1 f b) X = RELAT_1.image f (ZFMISC_1.product (TARSKI.singleton b) X) := by
  have hp1 := Proj1_isFunctionOf hRne hSne hTne hf hb
  have hp1dom : RELAT_1.dom (Proj1 f b) = S.carrier := FUNCT_2.functionOf_dom_eq hp1 hTne
  have hfdom : RELAT_1.dom f = ZFMISC_1.product R.carrier S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  apply TARSKI.th1; intro z
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨x, hxz, hxX⟩
    have hxS : x ∈ S.carrier := hX x hxX
    have hzeq : z = FUNCT_1.apply f (TARSKI.pair b x) :=
      (((FUNCT_1.th1 hp1.1.1.2).mp hxz).2).trans (th7 hRne hSne hTne hf hb hxS)
    exact ⟨TARSKI.pair b x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hb, hxS⟩, hzeq⟩,
      ZFMISC_1.th87.mpr ⟨(TARSKI.def1 b b).mpr rfl, hxX⟩⟩
  · rintro ⟨p, hpz, hpP⟩
    obtain ⟨y, x, hyb, hxX, rfl⟩ := (ZFMISC_1.def2 (TARSKI.singleton b) X p).mp hpP
    have hy_eq : y = b := (TARSKI.def1 b y).mp hyb
    subst hy_eq
    have hxS : x ∈ S.carrier := hX x hxX
    have hzeq : z = FUNCT_1.apply (Proj1 f y) x :=
      (((FUNCT_1.th1 hf.1.1.2).mp hpz).2).trans (th7 hRne hSne hTne hf hb hxS).symm
    exact ⟨x, (FUNCT_1.th1 hp1.1.1.2).mpr ⟨hp1dom.symm ▸ hxS, hzeq⟩, hxX⟩

/-- `WAYBEL24:16` (Lemma 2.9, (1) ⇒ (2)) — if `f : [:R, S:] → T` preserves directed sups,
then `Proj(f, a)` and `Proj(f, b)` preserve directed sups. -/
theorem th16 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRP : ORDERS_2.isPoset R) (hSP : ORDERS_2.isPoset S)
    {f a b : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (ha : a ∈ R.carrier) (hb : b ∈ S.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr R S) T f) :
    WAYBEL_0.isDirectedSupsPreserving S T (Proj1 f a) ∧
    WAYBEL_0.isDirectedSupsPreserving R T (Proj2 f b) := by
  constructor
  · intro D hDS hDne hDdir hexD
    let P := ZFMISC_1.product (TARSKI.singleton a) D
    have hPsub : P ⊆ (YELLOW_3.prodRelStr R S).carrier := fun p hp => by
      obtain ⟨x, y, hxa, hyD, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
      exact prod_mem_iff.mpr ⟨x, y, ((TARSKI.def1 a x).mp hxa) ▸ ha, hDS y hyD, rfl⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
      exact mem_ne (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hd0⟩)
    have hPdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr R S) P := by
      intro p1 p2 _ _ hp1 hp2
      obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ p1).mp hp1
      obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ p2).mp hp2
      rw [(TARSKI.def1 a x1).mp hx1, (TARSKI.def1 a x2).mp hx2]
      obtain ⟨y3, hy3S, hy3D, h13, h23⟩ := hDdir y1 y2 (hDS y1 hy1) (hDS y2 hy2) hy1 hy2
      exact ⟨TARSKI.pair a y3, prod_mem_iff.mpr ⟨a, y3, ha, hy3S, rfl⟩,
        ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hy3D⟩,
        prod_le_iff.mpr ⟨hRP.1 a ha, h13⟩, prod_le_iff.mpr ⟨hRP.1 a ha, h23⟩⟩
    have hsupD := sup_spec hexD
    have hPa : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr R S) :=
      YELLOW_3.prodRelStr_antisymmetric hRP.2.2 hSP.2.2
    have hexP : YELLOW_0.exSupOf P (YELLOW_3.prodRelStr R S) := by
      refine mk_exSupOf hPa (prod_mem_iff.mpr ⟨a, _, ha, hsupD.1, rfl⟩)
        (fun p _ hpP => ?_) (fun c hc hcu => ?_)
      · obtain ⟨x, y, hxa, hyD, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
        rw [(TARSKI.def1 a x).mp hxa]
        exact prod_le_iff.mpr ⟨hRP.1 a ha, hsupD.2.1 y (hDS y hyD) hyD⟩
      · obtain ⟨c1, c2, hc1, hc2, rfl⟩ := prod_mem_iff.mp hc
        obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
        have hac1 : ORDERS_2.le R a c1 :=
          (prod_le_iff.mp (hcu (TARSKI.pair a d0) (prod_mem_iff.mpr ⟨a, d0, ha, hDS d0 hd0, rfl⟩)
            (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hd0⟩))).1
        have hsc2 : ORDERS_2.le S (YELLOW_0.sup D S) c2 := hsupD.2.2 c2 hc2 (fun y hyS hyD =>
          (prod_le_iff.mp (hcu (TARSKI.pair a y) (prod_mem_iff.mpr ⟨a, y, ha, hyS, rfl⟩)
            (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hyD⟩))).2)
        exact prod_le_iff.mpr ⟨hac1, hsc2⟩
    have hsupP_eq : YELLOW_0.sup P (YELLOW_3.prodRelStr R S) = TARSKI.pair a (YELLOW_0.sup D S) := by
      have hPa : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr R S) :=
        YELLOW_3.prodRelStr_antisymmetric hRP.2.2 hSP.2.2
      exact sup_eq_of_isLub hPa (prod_mem_iff.mpr ⟨a, _, ha, hsupD.1, rfl⟩)
        (fun p _ hpP => by
          obtain ⟨x, y, hxa, hyD, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
          rw [(TARSKI.def1 a x).mp hxa]; exact prod_le_iff.mpr ⟨hRP.1 a ha, hsupD.2.1 y (hDS y hyD) hyD⟩)
        (fun c hc hcu => by
          obtain ⟨c1, c2, hc1, hc2, rfl⟩ := prod_mem_iff.mp hc
          obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
          have hac1 := (prod_le_iff.mp (hcu (TARSKI.pair a d0) (prod_mem_iff.mpr ⟨a, d0, ha, hDS d0 hd0, rfl⟩)
            (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hd0⟩))).1
          have hsc2 := hsupD.2.2 c2 hc2 (fun y hyS hyD =>
            (prod_le_iff.mp (hcu (TARSKI.pair a y) (prod_mem_iff.mpr ⟨a, y, ha, hyS, rfl⟩)
              (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 a a).mpr rfl, hyD⟩))).2)
          exact prod_le_iff.mpr ⟨hac1, hsc2⟩)
    obtain ⟨hexIm, hEqIm⟩ := hdsp P hPsub hPne hPdir hexP
    rw [th15 hRne hSne hTne hf ha hDS]
    refine ⟨hexIm, ?_⟩
    rw [hEqIm, hsupP_eq, th7 hRne hSne hTne hf ha hsupD.1]
  · intro D hDR hDne hDdir hexD
    let P := ZFMISC_1.product D (TARSKI.singleton b)
    have hPsub : P ⊆ (YELLOW_3.prodRelStr R S).carrier := fun p hp => by
      obtain ⟨x, y, hxD, hyb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
      exact prod_mem_iff.mpr ⟨x, y, hDR x hxD, ((TARSKI.def1 b y).mp hyb) ▸ hb, rfl⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
      exact mem_ne (ZFMISC_1.th87.mpr ⟨hd0, (TARSKI.def1 b b).mpr rfl⟩)
    have hPdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr R S) P := by
      intro p1 p2 _ _ hp1 hp2
      obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ p1).mp hp1
      obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ p2).mp hp2
      rw [(TARSKI.def1 b y1).mp hy1, (TARSKI.def1 b y2).mp hy2]
      obtain ⟨x3, hx3R, hx3D, h13, h23⟩ := hDdir x1 x2 (hDR x1 hx1) (hDR x2 hx2) hx1 hx2
      exact ⟨TARSKI.pair x3 b, prod_mem_iff.mpr ⟨x3, b, hx3R, hb, rfl⟩,
        ZFMISC_1.th87.mpr ⟨hx3D, (TARSKI.def1 b b).mpr rfl⟩,
        prod_le_iff.mpr ⟨h13, hSP.1 b hb⟩, prod_le_iff.mpr ⟨h23, hSP.1 b hb⟩⟩
    have hsupD := sup_spec hexD
    have hPa : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr R S) :=
      YELLOW_3.prodRelStr_antisymmetric hRP.2.2 hSP.2.2
    have hP_ub : ∀ p, p ∈ (YELLOW_3.prodRelStr R S).carrier → p ∈ P →
        ORDERS_2.le (YELLOW_3.prodRelStr R S) p (TARSKI.pair (YELLOW_0.sup D R) b) := fun p _ hpP => by
      obtain ⟨x, y, hxD, hyb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpP
      rw [(TARSKI.def1 b y).mp hyb]
      exact prod_le_iff.mpr ⟨hsupD.2.1 x (hDR x hxD) hxD, hSP.1 b hb⟩
    have hP_lub : ∀ c, c ∈ (YELLOW_3.prodRelStr R S).carrier →
        (∀ p, p ∈ (YELLOW_3.prodRelStr R S).carrier → p ∈ P → ORDERS_2.le (YELLOW_3.prodRelStr R S) p c) →
        ORDERS_2.le (YELLOW_3.prodRelStr R S) (TARSKI.pair (YELLOW_0.sup D R) b) c := fun c hc hcu => by
      obtain ⟨c1, c2, hc1, hc2, rfl⟩ := prod_mem_iff.mp hc
      obtain ⟨d0, hd0⟩ := XBOOLE_0.th7 hDne
      have hbc2 := (prod_le_iff.mp (hcu (TARSKI.pair d0 b) (prod_mem_iff.mpr ⟨d0, b, hDR d0 hd0, hb, rfl⟩)
        (ZFMISC_1.th87.mpr ⟨hd0, (TARSKI.def1 b b).mpr rfl⟩))).2
      have hsc1 := hsupD.2.2 c1 hc1 (fun x hxR hxD =>
        (prod_le_iff.mp (hcu (TARSKI.pair x b) (prod_mem_iff.mpr ⟨x, b, hxR, hb, rfl⟩)
          (ZFMISC_1.th87.mpr ⟨hxD, (TARSKI.def1 b b).mpr rfl⟩))).1)
      exact prod_le_iff.mpr ⟨hsc1, hbc2⟩
    have hexP : YELLOW_0.exSupOf P (YELLOW_3.prodRelStr R S) :=
      mk_exSupOf hPa (prod_mem_iff.mpr ⟨_, b, hsupD.1, hb, rfl⟩) hP_ub hP_lub
    have hsupP_eq : YELLOW_0.sup P (YELLOW_3.prodRelStr R S) = TARSKI.pair (YELLOW_0.sup D R) b :=
      sup_eq_of_isLub hPa (prod_mem_iff.mpr ⟨_, b, hsupD.1, hb, rfl⟩) hP_ub hP_lub
    obtain ⟨hexIm, hEqIm⟩ := hdsp P hPsub hPne hPdir hexP
    rw [th14 hRne hSne hTne hf hb hDR]
    refine ⟨hexIm, ?_⟩
    rw [hEqIm, hsupP_eq, th8 hRne hSne hTne hf hsupD.1 hb]

/-- `WAYBEL24:17` — for monotone `f : [:R, S:] → T`, directed `X ⊆ [:R, S:]`, `a ∈ proj1 X`,
`b ∈ proj2 X`, if `ex_sup_of (f.:X) T` then `f.(a, b) ≤ sup (f.:X)`. -/
theorem th17 {R S T : ORDERS_2.RelStr.{u}}
    (_hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTt : ORDERS_2.isTransitive T)
    {f a b X : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hmon : ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f)
    (ha : a ∈ R.carrier) (hb : b ∈ S.carrier)
    (hX : X ⊆ (YELLOW_3.prodRelStr R S).carrier) (hXdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr R S) X)
    (hex : YELLOW_0.exSupOf (RELAT_1.image f X) T)
    (hap1 : a ∈ XTUPLE_0.proj1 X) (hbp2 : b ∈ XTUPLE_0.proj2 X) :
    ORDERS_2.le T (FUNCT_1.apply f (TARSKI.pair a b)) (YELLOW_0.sup (RELAT_1.image f X) T) := by
  obtain ⟨y1, hy1⟩ := (XTUPLE_0.def4 X a).mp hap1
  obtain ⟨x2, hx2⟩ := (XTUPLE_0.def5 X b).mp hbp2
  obtain ⟨z, _, hzX, h1z, h2z⟩ := hXdir (TARSKI.pair a y1) (TARSKI.pair x2 b) (hX _ hy1) (hX _ hx2) hy1 hx2
  obtain ⟨c1, c2, hc1, hc2, rfl⟩ := prod_mem_iff.mp (hX z hzX)
  have hab_le : ORDERS_2.le (YELLOW_3.prodRelStr R S) (TARSKI.pair a b) (TARSKI.pair c1 c2) :=
    prod_le_iff.mpr ⟨(prod_le_iff.mp h1z).1, (prod_le_iff.mp h2z).2⟩
  have h1 := hmon (TARSKI.pair a b) (TARSKI.pair c1 c2)
    (prod_mem_iff.mpr ⟨a, b, ha, hb, rfl⟩) (prod_mem_iff.mpr ⟨c1, c2, hc1, hc2, rfl⟩) hab_le
  have hfdom : RELAT_1.dom f = ZFMISC_1.product R.carrier S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hfc_im : FUNCT_1.apply f (TARSKI.pair c1 c2) ∈ RELAT_1.image f X :=
    (RELAT_1.def13 f X _).mpr ⟨TARSKI.pair c1 c2,
      (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ ZFMISC_1.th87.mpr ⟨hc1, hc2⟩, rfl⟩, hzX⟩
  have h2 := (sup_spec hex).2.1 _ (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨c1, c2, hc1, hc2, rfl⟩)) hfc_im
  exact hTt _ _ _ (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨a, b, ha, hb, rfl⟩))
    (FUNCT_2.th5 hf hTne (prod_mem_iff.mpr ⟨c1, c2, hc1, hc2, rfl⟩)) (sup_spec hex).1 h1 h2

/-- `WAYBEL24:18` (Lemma 2.9, (2) ⇒ (1)) — for complete LATTICEs `R, S, T`, separate
directed-sup preservation implies joint directed-sup preservation. -/
theorem th18 {R S T : ORDERS_2.RelStr.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hRP : ORDERS_2.isPoset R) (hRC : LATTICE3.isCompletePoset R)
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S)
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hsep : ∀ a b, a ∈ R.carrier → b ∈ S.carrier →
      WAYBEL_0.isDirectedSupsPreserving S T (Proj1 f a) ∧
      WAYBEL_0.isDirectedSupsPreserving R T (Proj2 f b)) :
    WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr R S) T f := by
  have hsepMon : ∀ a b, a ∈ R.carrier → b ∈ S.carrier →
      ORDERS_3.isMonotone S T (Proj1 f a) ∧ ORDERS_3.isMonotone R T (Proj2 f b) := fun a b ha hb =>
    ⟨WAYBEL17.th3 hSP.1 hSP.2.2 hTne (Proj1_isFunctionOf hRne hSne hTne hf ha) (hsep a b ha hb).1,
     WAYBEL17.th3 hRP.1 hRP.2.2 hTne (Proj2_isFunctionOf hRne hSne hTne hf hb) (hsep a b ha hb).2⟩
  have hmon : ORDERS_3.isMonotone (YELLOW_3.prodRelStr R S) T f :=
    th12 hRne hSne hTne hTP.2.1 hf hsepMon
  intro X hX hXne hXdir hexX
  have hexIm : YELLOW_0.exSupOf (RELAT_1.image f X) T := (YELLOW_0.th17 hTC hTP.2.2 _).1
  refine ⟨hexIm, ?_⟩
  let X1 := XTUPLE_0.proj1 X
  let X2 := XTUPLE_0.proj2 X
  have hX1sub : X1 ⊆ R.carrier := fun a ha => by
    obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha
    exact (ZFMISC_1.th87.mp (hX _ hab)).1
  have hX2sub : X2 ⊆ S.carrier := fun b hb => by
    obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb
    exact (ZFMISC_1.th87.mp (hX _ hab)).2
  obtain ⟨p0, hp0X⟩ := XBOOLE_0.th7 hXne
  obtain ⟨a0, b0, _, _, hp0eq⟩ := prod_mem_iff.mp (hX p0 hp0X)
  have hX1ne : X1 ≠ (∅ : TarskiSet.{u}) := mem_ne ((XTUPLE_0.def4 X a0).mpr ⟨b0, hp0eq ▸ hp0X⟩)
  have hX2ne : X2 ≠ (∅ : TarskiSet.{u}) := mem_ne ((XTUPLE_0.def5 X b0).mpr ⟨a0, hp0eq ▸ hp0X⟩)
  have hX1dir : WAYBEL_0.isDirected R X1 := fun a1 a2 _ _ ha1 ha2 => by
    obtain ⟨b1, h1⟩ := (XTUPLE_0.def4 X a1).mp ha1
    obtain ⟨b2, h2⟩ := (XTUPLE_0.def4 X a2).mp ha2
    obtain ⟨z, _, hzX, h1z, h2z⟩ := hXdir _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨c1, c2, hc1, _, rfl⟩ := prod_mem_iff.mp (hX z hzX)
    exact ⟨c1, hc1, (XTUPLE_0.def4 X c1).mpr ⟨c2, hzX⟩, (prod_le_iff.mp h1z).1, (prod_le_iff.mp h2z).1⟩
  have hX2dir : WAYBEL_0.isDirected S X2 := fun b1 b2 _ _ hb1 hb2 => by
    obtain ⟨a1, h1⟩ := (XTUPLE_0.def5 X b1).mp hb1
    obtain ⟨a2, h2⟩ := (XTUPLE_0.def5 X b2).mp hb2
    obtain ⟨z, _, hzX, h1z, h2z⟩ := hXdir _ _ (hX _ h1) (hX _ h2) h1 h2
    obtain ⟨c1, c2, _, hc2, rfl⟩ := prod_mem_iff.mp (hX z hzX)
    exact ⟨c2, hc2, (XTUPLE_0.def5 X c2).mpr ⟨c1, hzX⟩, (prod_le_iff.mp h1z).2, (prod_le_iff.mp h2z).2⟩
  have hexX1 : YELLOW_0.exSupOf X1 R := (YELLOW_0.th17 hRC hRP.2.2 X1).1
  have hexX2 : YELLOW_0.exSupOf X2 S := (YELLOW_0.th17 hSC hSP.2.2 X2).1
  have hs1 := sup_spec hexX1
  have hs2 := sup_spec hexX2
  have hsupX_eq : YELLOW_0.sup X (YELLOW_3.prodRelStr R S) = TARSKI.pair (YELLOW_0.sup X1 R) (YELLOW_0.sup X2 S) := by
    have hPa := YELLOW_3.prodRelStr_antisymmetric hRP.2.2 hSP.2.2
    refine sup_eq_of_isLub hPa (prod_mem_iff.mpr ⟨_, _, hs1.1, hs2.1, rfl⟩) (fun p _ hpX => ?_) (fun c hc hcu => ?_)
    · obtain ⟨a, b, ha, hb, rfl⟩ := prod_mem_iff.mp (hX p hpX)
      exact prod_le_iff.mpr ⟨hs1.2.1 a ha ((XTUPLE_0.def4 X a).mpr ⟨b, hpX⟩),
        hs2.2.1 b hb ((XTUPLE_0.def5 X b).mpr ⟨a, hpX⟩)⟩
    · obtain ⟨c1, c2, hc1, hc2, rfl⟩ := prod_mem_iff.mp hc
      exact prod_le_iff.mpr
        ⟨hs1.2.2 c1 hc1 (fun a _ ha1 => by
            obtain ⟨b, hab⟩ := (XTUPLE_0.def4 X a).mp ha1
            exact (prod_le_iff.mp (hcu _ (hX _ hab) hab)).1),
         hs2.2.2 c2 hc2 (fun b _ hb2 => by
            obtain ⟨a, hab⟩ := (XTUPLE_0.def5 X b).mp hb2
            exact (prod_le_iff.mp (hcu _ (hX _ hab) hab)).2)⟩
  have hfdom : RELAT_1.dom f = ZFMISC_1.product R.carrier S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hsIm := sup_spec hexIm
  have hle1 : ORDERS_2.le T (YELLOW_0.sup (RELAT_1.image f X) T)
      (FUNCT_1.apply f (YELLOW_0.sup X (YELLOW_3.prodRelStr R S))) := by
    have hsupX := sup_spec hexX
    refine hsIm.2.2 _ (FUNCT_2.th5 hf hTne hsupX.1) (fun y _ hy => ?_)
    obtain ⟨p, hpy, hpX⟩ := (RELAT_1.def13 f X y).mp hy
    have hyeq : y = FUNCT_1.apply f p := ((FUNCT_1.th1 hf.1.1.2).mp hpy).2
    rw [hyeq]
    exact hmon p _ (hX p hpX) hsupX.1 (hsupX.2.1 p (hX p hpX) hpX)
  have hle2 : ORDERS_2.le T (FUNCT_1.apply f (YELLOW_0.sup X (YELLOW_3.prodRelStr R S)))
      (YELLOW_0.sup (RELAT_1.image f X) T) := by
    rw [hsupX_eq]
    have hstep1 := ((hsep (YELLOW_0.sup X1 R) b0 hs1.1 (hX2sub b0 ((XTUPLE_0.def5 X b0).mpr ⟨a0, hp0eq ▸ hp0X⟩))).1 X2 hX2sub hX2ne hX2dir hexX2)
    rw [← th7 hRne hSne hTne hf hs1.1 hs2.1, ← hstep1.2]
    refine (sup_spec hstep1.1).2.2 _ hsIm.1 (fun y _ hy => ?_)
    obtain ⟨b, hby, hbX2⟩ := (RELAT_1.def13 _ X2 y).mp hy
    have hp1 := Proj1_isFunctionOf hRne hSne hTne hf hs1.1
    have hyeq : y = FUNCT_1.apply f (TARSKI.pair (YELLOW_0.sup X1 R) b) :=
      (((FUNCT_1.th1 hp1.1.1.2).mp hby).2).trans (th7 hRne hSne hTne hf hs1.1 (hX2sub b hbX2))
    rw [hyeq, ← th8 hRne hSne hTne hf hs1.1 (hX2sub b hbX2)]
    have hstep2 := ((hsep a0 b (hX1sub a0 ((XTUPLE_0.def4 X a0).mpr ⟨b0, hp0eq ▸ hp0X⟩)) (hX2sub b hbX2)).2 X1 hX1sub hX1ne hX1dir hexX1)
    rw [← hstep2.2]
    refine (sup_spec hstep2.1).2.2 _ hsIm.1 (fun z _ hz => ?_)
    obtain ⟨a, haz, haX1⟩ := (RELAT_1.def13 _ X1 z).mp hz
    have hp2 := Proj2_isFunctionOf hRne hSne hTne hf (hX2sub b hbX2)
    have hzeq : z = FUNCT_1.apply f (TARSKI.pair a b) :=
      (((FUNCT_1.th1 hp2.1.1.2).mp haz).2).trans (th8 hRne hSne hTne hf (hX1sub a haX1) (hX2sub b hbX2))
    rw [hzeq]
    exact th17 hRne hSne hTne hTP.2.1 hf hmon (hX1sub a haX1) (hX2sub b hbX2) hX hXdir hexIm haX1 hbX2
  exact hTP.2.2 _ _ hsIm.1 (FUNCT_2.th5 hf hTne (sup_spec hexX).1) hle1 hle2

/-- `WAYBEL24:19` — `f ∈ (T |^ S).carrier ↔ f is Function of S, T.carrier`. -/
theorem th19 {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} :
    f ∈ (YELLOW_1.powerRelStr S T).carrier ↔ FUNCT_2.isFunctionOf f S T.carrier :=
  powerRelStr_carrier_iff hTne


/-! ## Section 2: The Poset of Continuous Maps (`Def3`, `Th20`–`Th38`, `Lm1`, Clusters) -/

/-- `WAYBEL24:def 3` — `ContMaps(S, T)`, the full subposet of `T |^ S.carrier`
consisting of continuous functions `S → T`. -/
noncomputable def ContMaps (S : PRE_TOPC.TopStruct.{u}) (T : WAYBEL_9.TopRelStr.{u}) :
    ORDERS_2.RelStr.{u} :=
  YELLOW_0.subrelstr (YELLOW_1.powerRelStr S.carrier T.toRelStr)
    (AXIOMS.sep (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier
      (fun f => PRE_TOPC.isContinuous S T.toTopStruct f))

theorem def3 {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr S.carrier T.toRelStr) (ContMaps S T) ∧
    YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T.toRelStr) (ContMaps S T) ∧
    ∀ x, x ∈ (ContMaps S T).carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ PRE_TOPC.isContinuous S T.toTopStruct x := by
  have hsub : AXIOMS.sep (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier
      (fun f => PRE_TOPC.isContinuous S T.toTopStruct f) ⊆
      (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hd := YELLOW_0.def15 hsub
  refine ⟨hd.1, hd.2.1, fun x => ?_⟩
  change x ∈ (YELLOW_0.subrelstr (YELLOW_1.powerRelStr S.carrier T.toRelStr) _).carrier ↔ _
  rw [hd.2.2, AXIOMS.sep_iff, powerRelStr_carrier_iff hTne]; rfl

theorem def3_unique {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A1 A2 : ORDERS_2.RelStr.{u}}
    (h1f : YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T.toRelStr) A1)
    (h1c : ∀ x, x ∈ A1.carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ PRE_TOPC.isContinuous S T.toTopStruct x)
    (h2f : YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T.toRelStr) A2)
    (h2c : ∀ x, x ∈ A2.carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ PRE_TOPC.isContinuous S T.toTopStruct x) :
    A1 = A2 := by
  have hceq : A1.carrier = A2.carrier := by
    apply TARSKI.th1; intro x; rw [h1c, h2c]
  exact YELLOW_0.th57 h1f h2f hceq

/-- Helper: any constant function `S --> t0` between topological spaces is continuous. -/
private theorem const_isContinuous {S T : PRE_TOPC.TopStruct.{u}}
    (hSTop : PRE_TOPC.isTopSpace S) (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {t0 : TarskiSet.{u}} (ht0 : t0 ∈ T.carrier) :
    PRE_TOPC.isContinuous S T (FUNCOP_1.mapsTo S.carrier t0) := by
  have hf : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo S.carrier t0) S.carrier T.carrier :=
    FUNCOP_1.th45 S.carrier T.carrier t0 ht0
  have hfdom : RELAT_1.dom (FUNCOP_1.mapsTo S.carrier t0) = S.carrier := (FUNCOP_1.th13 S.carrier t0).1
  intro P _ _
  by_cases htP : t0 ∈ P
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = S.carrier := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨_, hxy, _⟩; exact hfdom ▸ ((FUNCT_1.th1 hf.1.1.2).mp hxy).1
      · intro hx
        exact ⟨t0, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, (FUNCOP_1.th7 hx).symm⟩, htP⟩
    rw [hinv]
    change (S.carrier \ S.carrier) ∈ S.topology
    have h0 : S.carrier \ S.carrier = (∅ : TarskiSet.{u}) := XBOOLE_1.th37.mpr (fun _ h => h)
    rw [h0]
    exact PRE_TOPC.th1 hSTop
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨y, hxy, hyP⟩
        have ⟨hx, hy⟩ := (FUNCT_1.th1 hf.1.1.2).mp hxy
        have hyt0 : y = t0 := hy.trans (FUNCOP_1.th7 (hfdom ▸ hx))
        exact False.elim (htP (hyt0 ▸ hyP))
      · intro hx; exact False.elim (not_mem_empty x hx)
    rw [hinv]
    change (S.carrier \ (∅ : TarskiSet.{u})) ∈ S.topology
    have h0 : S.carrier \ (∅ : TarskiSet.{u}) = S.carrier := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun hz => ⟨hz, not_mem_empty z⟩⟩
    rw [h0]
    exact hSTop.1

/-- Cluster registration: `ContMaps(S, T)` is non-empty. -/
theorem reg_ContMaps_nonempty {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hSTop : PRE_TOPC.isTopSpace S) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    (ContMaps S T).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 hTne
  have hmem : FUNCOP_1.mapsTo S.carrier t0 ∈ (ContMaps S T).carrier :=
    ((def3 hTne).2.2 _).mpr ⟨FUNCOP_1.th45 S.carrier T.carrier t0 ht0, const_isContinuous hSTop hTne ht0⟩
  exact mem_ne hmem

/-- Cluster registration: `ContMaps(S, T)` is `constituted-Functions`. -/
theorem reg_ContMaps_constitutedFunctions {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    MONOID_0.isConstitutedFunctions (ContMaps S T).toOneSorted := fun a ha => by
  rcases ha with ⟨_, ha0⟩ | ⟨_, haC⟩
  · have hEq : a = (∅ : TarskiSet.{u}) := TARSKI.th1 (fun z => ⟨fun hz => False.elim (ha0 ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    subst hEq
    exact ⟨fun p hp => False.elim (not_mem_empty p hp), fun _ _ _ h1 _ => False.elim (not_mem_empty _ h1)⟩
  · exact (((def3 (S := S) hTne).2.2 a).mp haC).1.1.1

/-- `WAYBEL24:20` — in `ContMaps(S, T)`, `x ≤ y ↔ ∀ i ∈ S, x.i ≤ y.i`. -/
theorem th20 {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ (ContMaps S T).carrier) (hy : y ∈ (ContMaps S T).carrier) :
    ORDERS_2.le (ContMaps S T) x y ↔
      ∀ i, i ∈ S.carrier → ORDERS_2.le T.toRelStr (FUNCT_1.apply x i) (FUNCT_1.apply y i) := by
  have hd := def3 (S := S) hTne
  have hxP : x ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier := hd.1.1 x hx
  have hyP : y ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier := hd.1.1 y hy
  have hle : ORDERS_2.le (ContMaps S T) x y ↔ ORDERS_2.le (YELLOW_1.powerRelStr S.carrier T.toRelStr) x y := by
    change TARSKI.pair x y ∈ (ContMaps S T).InternalRel ↔ _
    rw [hd.2.1]; change TARSKI.pair x y ∈ _ ∩ _ ↔ _; rw [XBOOLE_0.def4]
    exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩
  rw [hle, powerRelStr_le_iff_apply hxP hyP]

/-- `WAYBEL24:21` — `x` is a continuous function `S → T` iff `x ∈ (ContMaps S T).carrier`. -/
theorem th21 {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {x : TarskiSet.{u}} :
    (FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ PRE_TOPC.isContinuous S T.toTopStruct x) ↔
      x ∈ (ContMaps S T).carrier :=
  ((def3 hTne).2.2 x).symm

/-- Helper: `T |^ S` is reflexive / transitive / antisymmetric when `T` is. -/
private theorem powerRelStr_reflexive {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTr : ORDERS_2.isReflexive T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ORDERS_2.isReflexive (YELLOW_1.powerRelStr S T) := fun _ hf =>
  (powerRelStr_le_iff_apply hf hf).mpr fun _ hi =>
    hTr _ (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hf) hTne hi)

private theorem powerRelStr_transitive {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTt : ORDERS_2.isTransitive T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ORDERS_2.isTransitive (YELLOW_1.powerRelStr S T) := fun _ _ _ hf hg hh hfg hgh =>
  (powerRelStr_le_iff_apply hf hh).mpr fun i hi =>
    hTt _ _ _
      (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hf) hTne hi)
      (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hg) hTne hi)
      (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hh) hTne hi)
      ((powerRelStr_le_iff_apply hf hg).mp hfg i hi)
      ((powerRelStr_le_iff_apply hg hh).mp hgh i hi)

private theorem powerRelStr_antisymmetric {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTa : ORDERS_2.isAntisymmetric T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ORDERS_2.isAntisymmetric (YELLOW_1.powerRelStr S T) := fun f g hf hg hfg hgf => by
  have hffn := (powerRelStr_carrier_iff hTne).mp hf
  have hgfn := (powerRelStr_carrier_iff hTne).mp hg
  refine FUNCT_1.th2 hffn.1.1 hgfn.1.1
    ((FUNCT_2.functionOf_dom_eq hffn hTne).trans (FUNCT_2.functionOf_dom_eq hgfn hTne).symm)
    (fun i hi => ?_)
  have hiS : i ∈ S := (FUNCT_2.functionOf_dom_eq hffn hTne) ▸ hi
  exact hTa _ _ (FUNCT_2.th5 hffn hTne hiS) (FUNCT_2.th5 hgfn hTne hiS)
    ((powerRelStr_le_iff_apply hf hg).mp hfg i hiS)
    ((powerRelStr_le_iff_apply hg hf).mp hgf i hiS)

/-- Cluster registration: `ContMaps(S, T)` is reflexive. -/
theorem reg_ContMaps_reflexive {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTr : ORDERS_2.isReflexive T.toRelStr) :
    ORDERS_2.isReflexive (ContMaps S T) :=
  YELLOW_0.full_isReflexive (def3 hTne).1 (def3 hTne).2.1 (powerRelStr_reflexive hTr hTne)

/-- Cluster registration: `ContMaps(S, T)` is transitive. -/
theorem reg_ContMaps_transitive {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTt : ORDERS_2.isTransitive T.toRelStr) :
    ORDERS_2.isTransitive (ContMaps S T) :=
  YELLOW_0.full_isTransitive (def3 hTne).1 (def3 hTne).2.1 (powerRelStr_transitive hTt hTne)

/-- Cluster registration: `ContMaps(S, T)` is antisymmetric. -/
theorem reg_ContMaps_antisymmetric {S : PRE_TOPC.TopStruct.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTa : ORDERS_2.isAntisymmetric T.toRelStr) :
    ORDERS_2.isAntisymmetric (ContMaps S T) :=
  YELLOW_0.subRelStr_isAntisymmetric (def3 hTne).1 (powerRelStr_antisymmetric hTa hTne)

/-- Cluster registration: `T |^ S` is `constituted-Functions`. -/
theorem reg_powerRelStr_constitutedFunctions {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    MONOID_0.isConstitutedFunctions (YELLOW_1.powerRelStr S T).toOneSorted := fun a ha => by
  rcases ha with ⟨_, ha0⟩ | ⟨_, haC⟩
  · have hEq : a = (∅ : TarskiSet.{u}) := TARSKI.th1 (fun z => ⟨fun hz => False.elim (ha0 ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    subst hEq
    exact ⟨fun p hp => False.elim (not_mem_empty p hp), fun _ _ _ h1 _ => False.elim (not_mem_empty _ h1)⟩
  · exact ((powerRelStr_carrier_iff (S := S) hTne).mp haC).1.1

/-- Helper: pointwise sup in `T |^ S`. -/
private theorem powerRelStr_sup_apply {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hSne : S ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {F : TarskiSet.{u}} (hF : F ⊆ (YELLOW_1.powerRelStr S T).carrier)
    {i : TarskiSet.{u}} (hi : i ∈ S) :
    FUNCT_1.apply (YELLOW_0.sup F (YELLOW_1.powerRelStr S T)) i =
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f i)) T := by
  let g := PBOOLE.msLambda S (fun s =>
    YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f s)) T)
  have hg_ms := PBOOLE.msLambda_isManySortedSet S (fun s =>
    YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f s)) T)
  have hg_fn : FUNCT_2.isFunctionOf g S T.carrier := by
    refine ⟨⟨hg_ms.1, fun p hp => ?_⟩, fun _ => hg_ms.2, fun h0 => False.elim (hTne h0)⟩
    obtain ⟨s, y, rfl⟩ := hg_ms.1.1 p hp
    have ⟨hsdom, hyEq⟩ := (FUNCT_1.th1 hg_ms.1.2).mp hp
    have hs : s ∈ S := hg_ms.2 ▸ hsdom
    refine ZFMISC_1.th87.mpr ⟨hs, ?_⟩
    rw [hyEq, PBOOLE.msLambda_apply _ hs]
    exact (sup_spec (YELLOW_0.th17 hTC hTP.2.2 _).1).1
  have hg_mem : g ∈ (YELLOW_1.powerRelStr S T).carrier := (powerRelStr_carrier_iff hTne).mpr hg_fn
  have hPa : ORDERS_2.isAntisymmetric (YELLOW_1.powerRelStr S T) := powerRelStr_antisymmetric hTP.2.2 hTne
  have hsup_eq : YELLOW_0.sup F (YELLOW_1.powerRelStr S T) = g := by
    refine sup_eq_of_isLub hPa hg_mem (fun f hfP hfF => ?_) (fun b hbP hbu => ?_)
    · refine (powerRelStr_le_iff_apply hfP hg_mem).mpr fun s hs => ?_
      rw [PBOOLE.msLambda_apply _ hs]
      have hf_s : FUNCT_1.apply f s ∈ T.carrier := FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hfP) hTne hs
      exact (sup_spec (YELLOW_0.th17 hTC hTP.2.2 _).1).2.1 _ hf_s
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hf_s, f, hfP, hfF, rfl⟩)
    · refine (powerRelStr_le_iff_apply hg_mem hbP).mpr fun s hs => ?_
      rw [PBOOLE.msLambda_apply _ hs]
      have hb_s : FUNCT_1.apply b s ∈ T.carrier := FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hbP) hTne hs
      refine (sup_spec (YELLOW_0.th17 hTC hTP.2.2 _).1).2.2 _ hb_s (fun y _ hy => ?_)
      obtain ⟨_, f, hfP, hfF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
      exact (powerRelStr_le_iff_apply hfP hbP).mp (hbu f hfP hfF) s hs
  have _ := hSne; have _ := hF
  rw [hsup_eq, PBOOLE.msLambda_apply _ hi]

/-- Helper: pointwise inf in `T |^ S`. -/
private theorem powerRelStr_inf_apply {S : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {F : TarskiSet.{u}} {i : TarskiSet.{u}} (hi : i ∈ S) :
    FUNCT_1.apply (YELLOW_0.inf F (YELLOW_1.powerRelStr S T)) i =
      YELLOW_0.inf (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f i)) T := by
  let g := PBOOLE.msLambda S (fun s =>
    YELLOW_0.inf (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f s)) T)
  have hg_ms := PBOOLE.msLambda_isManySortedSet S (fun s =>
    YELLOW_0.inf (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f s)) T)
  have hg_fn : FUNCT_2.isFunctionOf g S T.carrier := by
    refine ⟨⟨hg_ms.1, fun p hp => ?_⟩, fun _ => hg_ms.2, fun h0 => False.elim (hTne h0)⟩
    obtain ⟨s, y, rfl⟩ := hg_ms.1.1 p hp
    have ⟨hsdom, hyEq⟩ := (FUNCT_1.th1 hg_ms.1.2).mp hp
    have hs : s ∈ S := hg_ms.2 ▸ hsdom
    refine ZFMISC_1.th87.mpr ⟨hs, ?_⟩
    rw [hyEq, PBOOLE.msLambda_apply _ hs]
    exact (inf_spec (YELLOW_0.th17 hTC hTP.2.2 _).2).1
  have hg_mem : g ∈ (YELLOW_1.powerRelStr S T).carrier := (powerRelStr_carrier_iff hTne).mpr hg_fn
  have hPa : ORDERS_2.isAntisymmetric (YELLOW_1.powerRelStr S T) := powerRelStr_antisymmetric hTP.2.2 hTne
  have hinf_eq : YELLOW_0.inf F (YELLOW_1.powerRelStr S T) = g := by
    refine inf_eq_of_isGlb hPa hg_mem (fun f hfP hfF => ?_) (fun b hbP hbl => ?_)
    · refine (powerRelStr_le_iff_apply hg_mem hfP).mpr fun s hs => ?_
      rw [PBOOLE.msLambda_apply _ hs]
      have hf_s : FUNCT_1.apply f s ∈ T.carrier := FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hfP) hTne hs
      exact (inf_spec (YELLOW_0.th17 hTC hTP.2.2 _).2).2.1 _ hf_s
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hf_s, f, hfP, hfF, rfl⟩)
    · refine (powerRelStr_le_iff_apply hbP hg_mem).mpr fun s hs => ?_
      rw [PBOOLE.msLambda_apply _ hs]
      have hb_s : FUNCT_1.apply b s ∈ T.carrier := FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hbP) hTne hs
      refine (inf_spec (YELLOW_0.th17 hTC hTP.2.2 _).2).2.2 _ hb_s (fun y _ hy => ?_)
      obtain ⟨_, f, hfP, hfF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
      exact (powerRelStr_le_iff_apply hbP hfP).mp (hbl f hfP hfF) s hs
  rw [hinf_eq, PBOOLE.msLambda_apply _ hi]

/-- `WAYBEL24:22` — for `h = sup({f, g}, T |^ S)`, `h.i = sup({f.i, g.i}, T)`. -/
theorem th22 {S : STRUCT_0.OneSorted.{u}} {T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f g h i : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : i ∈ S.carrier)
    (hh : h = YELLOW_0.sup (TARSKI.upair f g) (YELLOW_1.powerRelStr S.carrier T)) :
    FUNCT_1.apply h i = YELLOW_0.sup (TARSKI.upair (FUNCT_1.apply f i) (FUNCT_1.apply g i)) T := by
  have hfP : f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (powerRelStr_carrier_iff hTne).mpr hf
  have hgP : g ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (powerRelStr_carrier_iff hTne).mpr hg
  have hsub : TARSKI.upair f g ⊆ (YELLOW_1.powerRelStr S.carrier T).carrier := fun z hz =>
    ((TARSKI.def2 f g z).mp hz).elim (· ▸ hfP) (· ▸ hgP)
  rw [hh, powerRelStr_sup_apply hSne hTne hTP hTC hsub hi]
  congr 1
  apply TARSKI.th1; intro y
  rw [AXIOMS.sep_iff, TARSKI.def2]
  constructor
  · rintro ⟨_, k, _, hk, rfl⟩
    exact ((TARSKI.def2 f g k).mp hk).elim (fun h1 => Or.inl (h1 ▸ rfl)) (fun h2 => Or.inr (h2 ▸ rfl))
  · rintro (rfl | rfl)
    · exact ⟨FUNCT_2.th5 hf hTne hi, f, hfP, (TARSKI.def2 f g f).mpr (Or.inl rfl), rfl⟩
    · exact ⟨FUNCT_2.th5 hg hTne hi, g, hgP, (TARSKI.def2 f g g).mpr (Or.inr rfl), rfl⟩

/-- `WAYBEL24:23` — in `product I J` of complete lattices, `(inf X).i = inf (pi(X, i)) (J.i)`. -/
theorem th23 {I J X i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : WAYBEL_3.isNonEmptyYielding J) (hRF : WAYBEL_3.isReflexiveYielding J)
    (hCL : ∀ j, j ∈ I → WAYBEL_0.isLATTICE (WAYBEL_3.relAt J j) ∧ LATTICE3.isCompletePoset (WAYBEL_3.relAt J j))
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.inf X (YELLOW_1.product I J)) i =
      YELLOW_0.inf (CARD_3.pi X i) (WAYBEL_3.relAt J i) := by
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hJ.1 hRY
  have hC := (PRALG_1.def13 hJ h1s).1
  let F : TarskiSet.{u} → TarskiSet.{u} := fun j => YELLOW_0.inf (CARD_3.pi X j) (WAYBEL_3.relAt J j)
  have hF : ∀ j, j ∈ I → F j ∈ (WAYBEL_3.relAt J j).carrier := fun j hj =>
    (inf_spec (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).2).1
  let U := TARSKI.union (RELAT_1.rng (PRALG_1.Carrier I J))
  have hCeq : ∀ j, j ∈ I → FUNCT_1.apply (PRALG_1.Carrier I J) j = (WAYBEL_3.relAt J j).carrier := by
    intro j hj
    obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hJ h1s).2 j hj
    have hv : FUNCT_1.apply J j ∈ RELAT_1.rng J := (FUNCT_1.def3 hJ.1.2).mpr ⟨j, hJ.2.symm ▸ hj, rfl⟩
    have hJS : FUNCT_1.apply J j = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J j) := by
      unfold WAYBEL_3.relAt
      rw [dite_eq_left (hRY _ hv)]
      exact Classical.choose_spec (hRY _ hv)
    have hpair : TARSKI.pair (WAYBEL_3.relAt J j).carrier (WAYBEL_3.relAt J j).InternalRel =
        TARSKI.pair S.carrier _ := hJS.symm.trans hSj
    exact hSeq.trans (XTUPLE_0.th1 hpair).1.symm
  have hFU : ∀ j, j ∈ I → F j ∈ U := fun j hj => by
    have hCj : FUNCT_1.apply (PRALG_1.Carrier I J) j ∈ RELAT_1.rng (PRALG_1.Carrier I J) :=
      (FUNCT_1.def3 hC.1.2).mpr ⟨j, hC.2.symm ▸ hj, rfl⟩
    exact (TARSKI.def4 _ _).mpr ⟨_, (hCeq j hj).symm ▸ hF j hj, hCj⟩
  let s := WAYBEL_2.mkFunc I U F
  have hsfn := WAYBEL_2.mkFunc_isFunctionOf hFU
  have hsdom : RELAT_1.dom s = I := by
    apply TARSKI.th1; intro j
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨_, hp⟩
      obtain ⟨x, hxI, hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hxI
    · intro hj
      exact ⟨F j, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hj, hFU j hj⟩, j, hj, rfl⟩⟩
  have hsC : s ∈ (YELLOW_1.product I J).carrier := by
    refine (CARD_3.th9 hC.1 hsfn.1.1).mpr ⟨by rw [hsdom, hC.2], fun j hj => ?_⟩
    rw [hC.2] at hj
    rw [WAYBEL_2.mkFunc_apply hFU hj, hCeq j hj]
    exact hF j hj
  have hPa : ORDERS_2.isAntisymmetric (YELLOW_1.product I J) :=
    WAYBEL_3.th30 hJ hRY (fun j hj => (hCL j hj).1.2.2.2.2)
  have hpi : ∀ j y, y ∈ CARD_3.pi X j ↔ ∃ f, f ∈ X ∧ y = FUNCT_1.apply f j := fun j y => by
    rw [CARD_3.def6]
    exact ⟨fun ⟨f, _, hfX, heq⟩ => ⟨f, hfX, heq⟩,
      fun ⟨f, hfX, heq⟩ => ⟨f, ((WAYBEL_3.th27 hJ hRY).mp (hXsub f hfX)).1, hfX, heq⟩⟩
  have hinf_eq : YELLOW_0.inf X (YELLOW_1.product I J) = s := by
    refine inf_eq_of_isGlb hPa hsC (fun f hfC hfX => ?_) (fun b hbC hbl => ?_)
    · refine (WAYBEL_3.th28 hJ hRY hsC hfC).mpr fun j hj => ?_
      rw [WAYBEL_2.mkFunc_apply hFU hj]
      have hex := (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).2
      exact (inf_spec hex).2.1 _ (((WAYBEL_3.th27 hJ hRY).mp hfC).2.2 j hj)
        ((hpi j _).mpr ⟨f, hfX, rfl⟩)
    · refine (WAYBEL_3.th28 hJ hRY hbC hsC).mpr fun j hj => ?_
      rw [WAYBEL_2.mkFunc_apply hFU hj]
      have hex := (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).2
      refine (inf_spec hex).2.2 _ (((WAYBEL_3.th27 hJ hRY).mp hbC).2.2 j hj) (fun y _ hypi => ?_)
      obtain ⟨f, hfX, rfl⟩ := (hpi j y).mp hypi
      exact (WAYBEL_3.th28 hJ hRY hbC (hXsub f hfX)).mp (hbl f (hXsub f hfX) hfX) j hj
  have _ := hNE; have _ := hRF
  rw [hinf_eq, WAYBEL_2.mkFunc_apply hFU hi]

/-- `WAYBEL24:24` — for `h = inf({f, g}, T |^ S)`, `h.i = inf({f.i, g.i}, T)`. -/
theorem th24 {S : STRUCT_0.OneSorted.{u}} {T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f g h i : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hi : i ∈ S.carrier)
    (hh : h = YELLOW_0.inf (TARSKI.upair f g) (YELLOW_1.powerRelStr S.carrier T)) :
    FUNCT_1.apply h i = YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply f i) (FUNCT_1.apply g i)) T := by
  have hfP : f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (powerRelStr_carrier_iff hTne).mpr hf
  have hgP : g ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := (powerRelStr_carrier_iff hTne).mpr hg
  rw [hh, powerRelStr_inf_apply hTne hTP hTC hi]
  congr 1
  apply TARSKI.th1; intro y
  rw [AXIOMS.sep_iff, TARSKI.def2]
  constructor
  · rintro ⟨_, k, _, hk, rfl⟩
    exact ((TARSKI.def2 f g k).mp hk).elim (fun h1 => Or.inl (h1 ▸ rfl)) (fun h2 => Or.inr (h2 ▸ rfl))
  · rintro (rfl | rfl)
    · exact ⟨FUNCT_2.th5 hf hTne hi, f, hfP, (TARSKI.def2 f g f).mpr (Or.inl rfl), rfl⟩
    · exact ⟨FUNCT_2.th5 hg hTne hi, g, hgP, (TARSKI.def2 f g g).mpr (Or.inr rfl), rfl⟩

/-- `WAYBEL24:25` — for `F ⊆ T |^ S`, `(sup F).i = sup({f.i | f ∈ F}, T)`. -/
theorem th25 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {F i : TarskiSet.{u}} (hF : F ⊆ (YELLOW_1.powerRelStr S.carrier T).carrier)
    (_hFne : F ≠ (∅ : TarskiSet.{u})) (hi : i ∈ S.carrier) :
    FUNCT_1.apply (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) i =
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f i)) T :=
  powerRelStr_sup_apply hSne hTne hTP hTC hF hi

/-- `WAYBEL24:26` — for `F ⊆ ContMaps(S, T)`, `(sup(F, T |^ S)).i = sup({f.i | f ∈ F}, T)`. -/
theorem th26 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    {F i : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier)
    (_hFne : F ≠ (∅ : TarskiSet.{u})) (hi : i ∈ S.carrier) :
    FUNCT_1.apply (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) i =
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ f ∈ F ∧ y = FUNCT_1.apply f i)) T.toRelStr :=
  powerRelStr_sup_apply hSne hTne hTP hTC (fun f hf => (def3 (S := S.toTopStruct) hTne).1.1 f (hF f hf)) hi

/-- `WAYBEL24:27` — `(sup F).:D = { sup({f.i | f ∈ F}, T) | i ∈ D }` for `F ⊆ T |^ S`. -/
theorem th27 {S T : ORDERS_2.RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {F D : TarskiSet.{u}} (hF : F ⊆ (YELLOW_1.powerRelStr S.carrier T).carrier)
    (hFne : F ≠ (∅ : TarskiSet.{u})) (hD : D ⊆ S.carrier) (_hDne : D ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.image (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) D =
      AXIOMS.sep T.carrier (fun y => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧
        y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T).carrier ∧ f ∈ F ∧ z = FUNCT_1.apply f i)) T) := by
  have hexF : YELLOW_0.exSupOf F (YELLOW_1.powerRelStr S.carrier T) :=
    (YELLOW_0.th17 (WAYBEL17.powerRelStr_complete hSne hTne hTP hTC)
      (powerRelStr_antisymmetric hTP.2.2 hTne) F).1
  have hsupFn : FUNCT_2.isFunctionOf (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) S.carrier T.carrier :=
    (powerRelStr_carrier_iff hTne).mp (sup_spec hexF).1
  have hsupDom : RELAT_1.dom (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) = S.carrier :=
    FUNCT_2.functionOf_dom_eq hsupFn hTne
  apply TARSKI.th1; intro y
  rw [RELAT_1.def13, AXIOMS.sep_iff]
  constructor
  · rintro ⟨i, hiy, hiD⟩
    have hiS : i ∈ S.carrier := hD i hiD
    have hyEq : y = FUNCT_1.apply (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T)) i :=
      ((FUNCT_1.th1 hsupFn.1.1.2).mp hiy).2
    refine ⟨hyEq ▸ FUNCT_2.th5 hsupFn hTne hiS, i, hiS, hiD, hyEq.trans (th25 hSne hTne hTP hTC hF hFne hiS)⟩
  · rintro ⟨_, i, hiS, hiD, rfl⟩
    refine ⟨i, (FUNCT_1.th1 hsupFn.1.1.2).mpr ⟨hsupDom.symm ▸ hiS, (th25 hSne hTne hTP hTC hF hFne hiS).symm⟩, hiD⟩

/-- `WAYBEL24:28` — `(sup(F, T |^ S)).:D = { sup({f.i | f ∈ F}, T) | i ∈ D }` for `F ⊆ ContMaps(S, T)`. -/
theorem th28 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    {F D : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier)
    (hFne : F ≠ (∅ : TarskiSet.{u})) (hD : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.image (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) D =
      AXIOMS.sep T.carrier (fun y => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧
        y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ f ∈ F ∧ z = FUNCT_1.apply f i)) T.toRelStr) :=
  th27 (S := S.toRelStr) (T := T.toRelStr) hSne hTne hTP hTC (fun f hf => (def3 (S := S.toTopStruct) hTne).1.1 f (hF f hf)) hFne hD hDne

/-- `WAYBEL24:Lm1` — for `D ⊆ S.carrier`, `D = { i ∈ S.carrier | i ∈ D }`. -/
theorem lm1 {S : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}} (hD : D ⊆ S.carrier) :
    D = AXIOMS.sep S.carrier (fun i => i ∈ D) := by
  apply TARSKI.th1; intro i
  rw [AXIOMS.sep_iff]
  exact ⟨fun hi => ⟨hD i hi, hi⟩, fun h => h.2⟩

/-- `WAYBEL24:29` — for complete Scott TopLattices `S, T` and `F ⊆ ContMaps(S, T)`,
`sup(F, T |^ S)` is a monotone function `S → T`. -/
theorem th29 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {F : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier) (hFne : F ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) S.carrier T.carrier ∧
    ORDERS_3.isMonotone S.toRelStr T.toRelStr (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) := by
  have hFP : F ⊆ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier :=
    fun f hf => (def3 hTne).1.1 f (hF f hf)
  have hexF : YELLOW_0.exSupOf F (YELLOW_1.powerRelStr S.carrier T.toRelStr) :=
    (YELLOW_0.th17 (WAYBEL17.powerRelStr_complete hSne hTne hTP hTC)
      (powerRelStr_antisymmetric hTP.2.2 hTne) F).1
  have hsupFn : FUNCT_2.isFunctionOf (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) S.carrier T.carrier :=
    (powerRelStr_carrier_iff hTne).mp (sup_spec hexF).1
  refine ⟨hsupFn, fun x y hx hy hxy => ?_⟩
  rw [th26 hSne hTne hTP hTC hF hFne hx, th26 hSne hTne hTP hTC hF hFne hy]
  have hexX := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ f ∈ F ∧ z = FUNCT_1.apply f x))).1
  have hexY := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ f, f ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ f ∈ F ∧ z = FUNCT_1.apply f y))).1
  refine (sup_spec hexX).2.2 _ (sup_spec hexY).1 (fun z _ hz => ?_)
  obtain ⟨_, f, hfP, hfF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
  have ⟨hffn, hfcont⟩ := ((def3 hTne).2.2 f).mp (hF f hfF)
  have hfmon : ORDERS_3.isMonotone S.toRelStr T.toRelStr f :=
    WAYBEL17.th4 hSP hSup hSSc hTP hTup hTSc hTne hffn hfcont
  have hfy : FUNCT_1.apply f y ∈ T.carrier := FUNCT_2.th5 hffn hTne hy
  exact hTP.2.1 _ _ _ (FUNCT_2.th5 hffn hTne hx) hfy (sup_spec hexY).1
    (hfmon x y hx hy hxy)
    ((sup_spec hexY).2.1 _ hfy ((AXIOMS.sep_iff _ _ _).mpr ⟨hfy, f, hfP, hfF, rfl⟩))

/-- `WAYBEL24:30` — interchange of iterated suprema:
`sup_{g ∈ F} sup_{i ∈ D} g.i = sup_{i ∈ D} sup_{g ∈ F} g.i`. -/
theorem th30 {S T : WAYBEL_9.TopRelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    {F D : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier)
    (hD : D ⊆ S.carrier) :
    YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧
      y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i)) T.toRelStr)) T.toRelStr =
    YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧
      y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧ z = FUNCT_1.apply g i)) T.toRelStr)) T.toRelStr := by
  let LHS_set := AXIOMS.sep T.carrier (fun y => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧
      y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i)) T.toRelStr)
  let RHS_set := AXIOMS.sep T.carrier (fun y => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧
      y = YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧ z = FUNCT_1.apply g i)) T.toRelStr)
  have hexL := (YELLOW_0.th17 hTC hTP.2.2 LHS_set).1
  have hexR := (YELLOW_0.th17 hTC hTP.2.2 RHS_set).1
  have hLR : ORDERS_2.le T.toRelStr (YELLOW_0.sup LHS_set T.toRelStr) (YELLOW_0.sup RHS_set T.toRelStr) := by
    refine (sup_spec hexL).2.2 _ (sup_spec hexR).1 (fun y _ hy => ?_)
    obtain ⟨_, g, hgP, hgF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    have hgfn := (powerRelStr_carrier_iff hTne).mp hgP
    have hexG := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i))).1
    refine (sup_spec hexG).2.2 _ (sup_spec hexR).1 (fun z _ hz => ?_)
    obtain ⟨_, i, hiS, hiD, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    have hexI := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧ z = FUNCT_1.apply g i))).1
    have hgi : FUNCT_1.apply g i ∈ T.carrier := FUNCT_2.th5 hgfn hTne hiS
    have h1 := (sup_spec hexI).2.1 _ hgi ((AXIOMS.sep_iff _ _ _).mpr ⟨hgi, g, hgP, hgF, rfl⟩)
    have h2 := (sup_spec hexR).2.1 _ (sup_spec hexI).1 ((AXIOMS.sep_iff _ _ _).mpr ⟨(sup_spec hexI).1, i, hiS, hiD, rfl⟩)
    exact hTP.2.1 _ _ _ hgi (sup_spec hexI).1 (sup_spec hexR).1 h1 h2
  have hRL : ORDERS_2.le T.toRelStr (YELLOW_0.sup RHS_set T.toRelStr) (YELLOW_0.sup LHS_set T.toRelStr) := by
    refine (sup_spec hexR).2.2 _ (sup_spec hexL).1 (fun y _ hy => ?_)
    obtain ⟨_, i, hiS, hiD, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    have hexI := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier ∧ g ∈ F ∧ z = FUNCT_1.apply g i))).1
    refine (sup_spec hexI).2.2 _ (sup_spec hexL).1 (fun z _ hz => ?_)
    obtain ⟨_, g, hgP, hgF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    have hgfn := (powerRelStr_carrier_iff hTne).mp hgP
    have hexG := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i))).1
    have hgi : FUNCT_1.apply g i ∈ T.carrier := FUNCT_2.th5 hgfn hTne hiS
    have h1 := (sup_spec hexG).2.1 _ hgi ((AXIOMS.sep_iff _ _ _).mpr ⟨hgi, i, hiS, hiD, rfl⟩)
    have h2 := (sup_spec hexL).2.1 _ (sup_spec hexG).1 ((AXIOMS.sep_iff _ _ _).mpr ⟨(sup_spec hexG).1, g, hgP, hgF, rfl⟩)
    exact hTP.2.1 _ _ _ hgi (sup_spec hexG).1 (sup_spec hexL).1 h1 h2
  have _ := hF; have _ := hD
  exact hTP.2.2 _ _ (sup_spec hexL).1 (sup_spec hexR).1 hLR hRL

/-- `WAYBEL24:31` — for complete Scott TopLattices `S, T`, `F ⊆ ContMaps(S, T)`,
and directed `D ⊆ S`, `sup((sup F).:D, T) = (sup F).(sup D)`. -/
theorem th31 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {F D : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier) (hFne : F ≠ (∅ : TarskiSet.{u}))
    (hD : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected S.toRelStr D) :
    YELLOW_0.sup (RELAT_1.image (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) D) T.toRelStr =
      FUNCT_1.apply (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) (YELLOW_0.sup D S.toRelStr) := by
  have hexD : YELLOW_0.exSupOf D S.toRelStr := (YELLOW_0.th17 hSC hSP.2.2 D).1
  have hsupD_mem : YELLOW_0.sup D S.toRelStr ∈ S.carrier := (sup_spec hexD).1
  rw [th28 hSne hTne hTP hTC hF hFne hD hDne,
      ← th30 hSne hTne hTP hTC hF hD,
      th26 hSne hTne hTP hTC hF hFne hsupD_mem]
  congr 1
  apply TARSKI.th1; intro y
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  have hEq : ∀ g, g ∈ (YELLOW_1.powerRelStr S.carrier T.toRelStr).carrier → g ∈ F →
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i)) T.toRelStr =
        FUNCT_1.apply g (YELLOW_0.sup D S.toRelStr) := by
    intro g _ hgF
    have ⟨hgfn, hgcont⟩ := ((def3 hTne).2.2 g).mp (hF g hgF)
    have hgdsp := WAYBEL17.continuous_isDirectedSupsPreserving hSne hTne hSP hSC hSI hSup hSSc
      hTP hTC hTI hTup hTSc hgfn hgcont
    have hgdom : RELAT_1.dom g = S.carrier := FUNCT_2.functionOf_dom_eq hgfn hTne
    have himg : AXIOMS.sep T.carrier (fun z => ∃ i, i ∈ S.carrier ∧ i ∈ D ∧ z = FUNCT_1.apply g i) =
        RELAT_1.image g D := by
      apply TARSKI.th1; intro z
      rw [AXIOMS.sep_iff, RELAT_1.def13]
      constructor
      · rintro ⟨_, i, hiS, hiD, rfl⟩
        exact ⟨i, (FUNCT_1.th1 hgfn.1.1.2).mpr ⟨hgdom.symm ▸ hiS, rfl⟩, hiD⟩
      · rintro ⟨i, hiz, hiD⟩
        have hzeq : z = FUNCT_1.apply g i := ((FUNCT_1.th1 hgfn.1.1.2).mp hiz).2
        exact ⟨hzeq ▸ FUNCT_2.th5 hgfn hTne (hD i hiD), i, hD i hiD, hiD, hzeq⟩
    rw [himg]
    exact (hgdsp D hD hDne hDdir hexD).2
  constructor
  · rintro ⟨hyT, g, hgP, hgF, rfl⟩
    exact ⟨hyT, g, hgP, hgF, hEq g hgP hgF⟩
  · rintro ⟨hyT, g, hgP, hgF, rfl⟩
    exact ⟨hyT, g, hgP, hgF, (hEq g hgP hgF).symm⟩

/-- `WAYBEL24:32` — for complete Scott TopLattices `S, T` and non-empty `F ⊆ ContMaps(S, T)`,
`sup(F, T |^ S) ∈ (ContMaps S T).carrier`. -/
theorem th32 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {F : TarskiSet.{u}} (hF : F ⊆ (ContMaps S.toTopStruct T).carrier) (hFne : F ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr) ∈ (ContMaps S.toTopStruct T).carrier := by
  have hsupFn := (th29 hSne hTne hSP hSup hSSc hTP hTC hTup hTSc hF hFne).1
  have hdsp : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr
      (YELLOW_0.sup F (YELLOW_1.powerRelStr S.carrier T.toRelStr)) := by
    intro D hD hDne hDdir _
    exact ⟨(YELLOW_0.th17 hTC hTP.2.2 _).1,
      th31 hSne hTne hSP hSC hSI hSup hSSc hTP hTC hTI hTup hTSc hF hFne hD hDne hDdir⟩
  have hcont := WAYBEL17.directedSupsPreserving_isContinuous hTne hSP hSup hSSc hTP hTup hTSc hsupFn hdsp
  exact ((def3 hTne).2.2 _).mpr ⟨hsupFn, hcont⟩

/-- `WAYBEL24:33` — `Bottom (T |^ S.carrier) = S --> Bottom T`. -/
theorem th33 {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTa : ORDERS_2.isAntisymmetric T) (hTlb : YELLOW_0.isLowerBounded T) :
    YELLOW_0.Bottom (YELLOW_1.powerRelStr S.carrier T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T) := by
  have hbotT_ex : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) T := by
    obtain ⟨b, hb, hble⟩ := hTlb
    exact mk_exSupOf hTa hb (fun _ _ h => False.elim (not_mem_empty _ h)) (fun c hc _ => hble c hc hc)
  have hbotT_mem : YELLOW_0.Bottom T ∈ T.carrier := (sup_spec hbotT_ex).1
  have hbotT_le : ∀ y, y ∈ T.carrier → ORDERS_2.le T (YELLOW_0.Bottom T) y := fun y hy =>
    (sup_spec hbotT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T)
  have hc_mem : c ∈ (YELLOW_1.powerRelStr S.carrier T).carrier :=
    (powerRelStr_carrier_iff hTne).mpr (FUNCOP_1.th45 S.carrier T.carrier _ hbotT_mem)
  exact sup_eq_of_isLub (powerRelStr_antisymmetric hTa hTne) hc_mem
    (fun _ _ h => False.elim (not_mem_empty _ h))
    (fun g hg _ => (powerRelStr_le_iff_apply hc_mem hg).mpr fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]
      exact hbotT_le _ (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hg) hTne hi))

/-- `WAYBEL24:34` — `Top (T |^ S.carrier) = S --> Top T`. -/
theorem th34 {S T : ORDERS_2.RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTa : ORDERS_2.isAntisymmetric T) (hTub : YELLOW_0.isUpperBounded T) :
    YELLOW_0.Top (YELLOW_1.powerRelStr S.carrier T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T) := by
  have htopT_ex : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) T := by
    obtain ⟨b, hb, hble⟩ := hTub
    exact mk_exInfOf hTa hb (fun _ _ h => False.elim (not_mem_empty _ h)) (fun c hc _ => hble c hc hc)
  have htopT_mem : YELLOW_0.Top T ∈ T.carrier := (inf_spec htopT_ex).1
  have hle_topT : ∀ y, y ∈ T.carrier → ORDERS_2.le T y (YELLOW_0.Top T) := fun y hy =>
    (inf_spec htopT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)
  have hc_mem : c ∈ (YELLOW_1.powerRelStr S.carrier T).carrier :=
    (powerRelStr_carrier_iff hTne).mpr (FUNCOP_1.th45 S.carrier T.carrier _ htopT_mem)
  exact inf_eq_of_isGlb (powerRelStr_antisymmetric hTa hTne) hc_mem
    (fun _ _ h => False.elim (not_mem_empty _ h))
    (fun g hg _ => (powerRelStr_le_iff_apply hg hc_mem).mpr fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]
      exact hle_topT _ (FUNCT_2.th5 ((powerRelStr_carrier_iff hTne).mp hg) hTne hi))

/-- Cluster registration: `S --> a` is `directed-sups-preserving`. -/
theorem reg_mapsTo_directedSupsPreserving {S T : ORDERS_2.RelStr.{u}}
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {a : TarskiSet.{u}} (ha : a ∈ T.carrier) :
    WAYBEL_0.isDirectedSupsPreserving S T (FUNCOP_1.mapsTo S.carrier a) := by
  intro X hXS hXne _ hexX
  have hf := FUNCOP_1.mapsTo_isFunction S.carrier a
  have hfdom : RELAT_1.dom (FUNCOP_1.mapsTo S.carrier a) = S.carrier := (FUNCOP_1.th13 S.carrier a).1
  have himg : RELAT_1.image (FUNCOP_1.mapsTo S.carrier a) X = TARSKI.singleton a := by
    apply TARSKI.th1; intro b
    rw [RELAT_1.def13, TARSKI.def1]
    constructor
    · rintro ⟨x, hxb, hxX⟩
      have ⟨_, hbeq⟩ := (FUNCT_1.th1 hf.2).mp hxb
      exact hbeq.trans (FUNCOP_1.th7 (hXS x hxX))
    · rintro rfl
      obtain ⟨n, hnX⟩ := XBOOLE_0.th7 hXne
      exact ⟨n, (FUNCT_1.th1 hf.2).mpr ⟨hfdom.symm ▸ hXS n hnX, (FUNCOP_1.th7 (hXS n hnX)).symm⟩, hnX⟩
  refine ⟨(YELLOW_0.th17 hTC hTP.2.2 _).1, ?_⟩
  rw [himg, (YELLOW_0.th39 hTP.1 hTP.2.2 ha).1, FUNCOP_1.th7 (sup_spec hexX).1]

/-- `WAYBEL24:35` (Lemma 2.4, p. 115) — for complete Scott TopLattices `S, T`,
`ContMaps(S, T)` is a `sups-inheriting` SubRelStr of `T |^ S.carrier`. -/
theorem th35 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T) :
    YELLOW_0.isSupsInheriting (YELLOW_1.powerRelStr S.carrier T.toRelStr) (ContMaps S.toTopStruct T) := by
  intro X hX _
  by_cases hXne : X = (∅ : TarskiSet.{u})
  · subst hXne
    have hTlb : YELLOW_0.isLowerBounded T.toRelStr := by
      have hex := (YELLOW_0.th17 hTC hTP.2.2 (∅ : TarskiSet.{u})).1
      exact ⟨YELLOW_0.sup (∅ : TarskiSet.{u}) T.toRelStr, (sup_spec hex).1,
        fun c hc _ => (sup_spec hex).2.2 c hc (fun _ _ h => False.elim (not_mem_empty _ h))⟩
    have hbotEq : YELLOW_0.sup (∅ : TarskiSet.{u}) (YELLOW_1.powerRelStr S.carrier T.toRelStr) =
        FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T.toRelStr) :=
      th33 (S := S.toRelStr) (T := T.toRelStr) hSne hTne hTP.2.2 hTlb
    rw [hbotEq]
    have hbotT : YELLOW_0.Bottom T.toRelStr ∈ T.carrier :=
      (sup_spec (YELLOW_0.th17 hTC hTP.2.2 (∅ : TarskiSet.{u})).1).1
    have hfn : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T.toRelStr)) S.carrier T.carrier :=
      FUNCOP_1.th45 S.carrier T.carrier _ hbotT
    have hcont := WAYBEL17.directedSupsPreserving_isContinuous hTne hSP hSup hSSc hTP hTup hTSc hfn
      (reg_mapsTo_directedSupsPreserving hTP hTC hbotT)
    exact ((def3 hTne).2.2 _).mpr ⟨hfn, hcont⟩
  · exact th32 hSne hTne hSP hSC hSI hSup hSSc hTP hTC hTI hTup hTSc hX hXne

/-- Cluster registration: `ContMaps(S, T)` is a complete LATTICE for complete Scott TopLattices `S, T`. -/
theorem reg_ContMaps_complete {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T) :
    WAYBEL_0.isLATTICE (ContMaps S.toTopStruct T) ∧ LATTICE3.isCompletePoset (ContMaps S.toTopStruct T) := by
  have hP : ORDERS_2.isPoset (YELLOW_1.powerRelStr S.carrier T.toRelStr) :=
    ⟨powerRelStr_reflexive hTP.1 hTne, powerRelStr_transitive hTP.2.1 hTne, powerRelStr_antisymmetric hTP.2.2 hTne⟩
  have hPC : LATTICE3.isCompletePoset (YELLOW_1.powerRelStr S.carrier T.toRelStr) :=
    WAYBEL17.powerRelStr_complete hSne hTne hTP hTC
  have hne : (ContMaps S.toTopStruct T).carrier ≠ (∅ : TarskiSet.{u}) :=
    reg_ContMaps_nonempty hSTop hTne
  have hd := def3 (S := S.toTopStruct) hTne
  have hsi := th35 hSne hTne hSP hSC hSI hSup hSSc hTP hTC hTI hTup hTSc
  exact YELLOW_2.th31 hP hPC hne hd.1 hd.2.1 hsi

/-- `WAYBEL24:36` — `Bottom (ContMaps(S, T)) = S --> Bottom T`. -/
theorem th36 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T) :
    YELLOW_0.Bottom (ContMaps S.toTopStruct T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T.toRelStr) := by
  have hbotT_ex := (YELLOW_0.th17 hTC hTP.2.2 (∅ : TarskiSet.{u})).1
  have hbotT_mem : YELLOW_0.Bottom T.toRelStr ∈ T.carrier := (sup_spec hbotT_ex).1
  have hbotT_le : ∀ y, y ∈ T.carrier → ORDERS_2.le T.toRelStr (YELLOW_0.Bottom T.toRelStr) y := fun y hy =>
    (sup_spec hbotT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Bottom T.toRelStr)
  have hc_fn : FUNCT_2.isFunctionOf c S.carrier T.carrier := FUNCOP_1.th45 S.carrier T.carrier _ hbotT_mem
  have hc_cont := WAYBEL17.directedSupsPreserving_isContinuous hTne hSP hSup hSSc hTP hTup hTSc hc_fn
    (reg_mapsTo_directedSupsPreserving hTP hTC hbotT_mem)
  have hc_mem : c ∈ (ContMaps S.toTopStruct T).carrier := ((def3 hTne).2.2 c).mpr ⟨hc_fn, hc_cont⟩
  have _ := hSne
  exact sup_eq_of_isLub (reg_ContMaps_antisymmetric hTne hTP.2.2) hc_mem
    (fun _ _ h => False.elim (not_mem_empty _ h))
    (fun g hg _ => (th20 hTne hc_mem hg).mpr fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]
      exact hbotT_le _ (FUNCT_2.th5 (((def3 hTne).2.2 g).mp hg).1 hTne hi))

/-- `WAYBEL24:37` — `Top (ContMaps(S, T)) = S --> Top T`. -/
theorem th37 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T) :
    YELLOW_0.Top (ContMaps S.toTopStruct T) = FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T.toRelStr) := by
  have htopT_ex := (YELLOW_0.th17 hTC hTP.2.2 (∅ : TarskiSet.{u})).2
  have htopT_mem : YELLOW_0.Top T.toRelStr ∈ T.carrier := (inf_spec htopT_ex).1
  have hle_topT : ∀ y, y ∈ T.carrier → ORDERS_2.le T.toRelStr y (YELLOW_0.Top T.toRelStr) := fun y hy =>
    (inf_spec htopT_ex).2.2 y hy (fun _ _ h => False.elim (not_mem_empty _ h))
  let c := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T.toRelStr)
  have hc_fn : FUNCT_2.isFunctionOf c S.carrier T.carrier := FUNCOP_1.th45 S.carrier T.carrier _ htopT_mem
  have hc_cont := WAYBEL17.directedSupsPreserving_isContinuous hTne hSP hSup hSSc hTP hTup hTSc hc_fn
    (reg_mapsTo_directedSupsPreserving hTP hTC htopT_mem)
  have hc_mem : c ∈ (ContMaps S.toTopStruct T).carrier := ((def3 hTne).2.2 c).mpr ⟨hc_fn, hc_cont⟩
  have _ := hSne
  exact inf_eq_of_isGlb (reg_ContMaps_antisymmetric hTne hTP.2.2) hc_mem
    (fun _ _ h => False.elim (not_mem_empty _ h))
    (fun g hg _ => (th20 hTne hg hc_mem).mpr fun i hi => by
      dsimp only [c]; rw [FUNCOP_1.th7 hi]
      exact hle_topT _ (FUNCT_2.th5 (((def3 hTne).2.2 g).mp hg).1 hTne hi))

/-- `WAYBEL24:38` — `WAYBEL17.SCMaps S T = ContMaps S T` for complete Scott TopLattices. -/
theorem th38 {S T : WAYBEL_9.TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T) :
    WAYBEL17.SCMaps S T = ContMaps S.toTopStruct T := by
  have hcar : (WAYBEL17.SCMaps S T).carrier = (ContMaps S.toTopStruct T).carrier := by
    apply TARSKI.th1; intro x
    rw [(def3 hTne).2.2 x]
    constructor
    · intro hx
      have hp := (AXIOMS.sep_iff _ _ _).mp hx
      have hfn : FUNCT_2.isFunctionOf x S.carrier T.carrier :=
        (mem_Funcs_iff hTne).mp (((YELLOW_1.def6 S.toRelStr T.toRelStr).2.2 x).mp hp.1).1
      exact ⟨hfn, hp.2⟩
    · rintro ⟨hfn, hcont⟩
      exact (WAYBEL17.def2 hSP hSup hSSc hTP hTup hTSc hTne hfn).mpr hcont
  have hfull1 : YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T.toRelStr) (WAYBEL17.SCMaps S T) := by
    change (WAYBEL17.SCMaps S T).InternalRel =
      (YELLOW_1.powerRelStr S.carrier T.toRelStr).InternalRel ∩
        ZFMISC_1.product (WAYBEL17.SCMaps S T).carrier (WAYBEL17.SCMaps S T).carrier
    apply TARSKI.th1; intro p
    unfold WAYBEL17.SCMaps; dsimp only
    rw [XBOOLE_0.def4, XBOOLE_0.def4]
    constructor
    · rintro ⟨hM, hP⟩
      exact ⟨(YELLOW_1.def6 S.toRelStr T.toRelStr).1.2 p hM, hP⟩
    · rintro ⟨hPw, hP⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hP
      have hxM := ((AXIOMS.sep_iff _ _ _).mp hx).1
      have hyM := ((AXIOMS.sep_iff _ _ _).mp hy).1
      have hMrel : TARSKI.pair x y ∈ (YELLOW_1.MonMaps S.toRelStr T.toRelStr).InternalRel := by
        rw [(YELLOW_1.def6 S.toRelStr T.toRelStr).2.1]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hPw, ZFMISC_1.th87.mpr ⟨hxM, hyM⟩⟩
      exact ⟨hMrel, hP⟩
  exact YELLOW_0.th57 hfull1 (def3 hTne).2.1 hcar

end WAYBEL24
