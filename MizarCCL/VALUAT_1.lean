module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSEQ_1
public import MizarCCL.XBOOLEAN
public import MizarCCL.MARGREL1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2
public import MizarCCL.QC_LANG3
public import MizarCCL.CQC_LANG

@[expose] public section

namespace VALUAT_1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================
-- Valuations_in(Al, A) (Def1, Th1)
-- ============================================================

/-- `VALUAT_1:def 1` — `Valuations_in(Al, A) = Funcs(bound_QC-variables(Al), A)`. -/
noncomputable def ValuationsIn (Al A : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs (QC_LANG1.boundQCVariables Al) A

theorem ValuationsIn_nonempty {Al A : TarskiSet.{u}} (hA : A ≠ ∅) :
    ValuationsIn Al A ≠ ∅ :=
  FUNCT_2.Funcs_nonempty_of_ne_cod (QC_LANG1.boundQCVariables Al) A hA

/-- `VALUAT_1:1` (`Th1`) — Every element of `Valuations_in(Al, A)` is a function
    from `bound_QC-variables(Al)` to `A`. -/
theorem th1 {Al A x : TarskiSet.{u}} (hA : A ≠ ∅) (hx : x ∈ ValuationsIn Al A) :
    FUNCT_2.isFunctionOf x (QC_LANG1.boundQCVariables Al) A := by
  obtain ⟨f, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 _ _ x).mp hx
  refine ⟨⟨hfun, fun p hp => ?_⟩, ⟨fun _ => hdom, fun h0 => False.elim (hA h0)⟩⟩
  obtain ⟨u, v, rfl⟩ := hfun.1 p hp
  exact (ZFMISC_1.def2 _ _ _).mpr
    ⟨u, v, hdom ▸ RELAT_1.pair_mem_dom hp, hrng _ (RELAT_1.pair_mem_rng hp), rfl⟩

theorem ValuationsIn_isFunctionDomain {Al A : TarskiSet.{u}} (hA : A ≠ ∅) :
    FUNCT_2.isFunctionDomain (ValuationsIn Al A) (QC_LANG1.boundQCVariables Al) A := by
  refine ⟨ValuationsIn_nonempty hA, fun f hf => th1 hA hf⟩

private theorem mem_Funcs_of_isFunctionOf {f X Y : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hf : FUNCT_2.isFunctionOf f X Y) :
    f ∈ FUNCT_2.Funcs X Y := by
  refine (FUNCT_2.def2 X Y f).mpr ⟨f, hf.1.1, rfl, hf.2.1 hY, fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := (RELAT_1.rng_iff f y).mp hy
  obtain ⟨_, _, _, hv, heq⟩ := (ZFMISC_1.def2 X Y _).mp (hf.1.2 _ hu)
  have ⟨_, hvy⟩ := TARSKI.pair_inj.mp heq
  exact hvy ▸ hv

private theorem isFunctionOf_of_mem_Funcs {f X Y : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hf : f ∈ FUNCT_2.Funcs X Y) :
    FUNCT_2.isFunctionOf f X Y := by
  obtain ⟨g, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 X Y f).mp hf
  refine ⟨⟨hfun, fun p hp => ?_⟩, ⟨fun _ => hdom, fun h0 => False.elim (hY h0)⟩⟩
  obtain ⟨u, v, rfl⟩ := hfun.1 p hp
  exact (ZFMISC_1.def2 X Y _).mpr
    ⟨u, v, hdom ▸ RELAT_1.pair_mem_dom hp, hrng _ (RELAT_1.pair_mem_rng hp), rfl⟩

private theorem apply_mem_BOOLEAN {X f v : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN) (hv : v ∈ X) :
    FUNCT_1.apply f v ∈ MARGREL1.BOOLEAN :=
  FUNCT_2.th5 (isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty hf) MARGREL1.BOOLEAN_nonempty hv

private theorem apply_bool_cases {X f v : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN) (hv : v ∈ X) :
    FUNCT_1.apply f v = XBOOLEAN.FALSE ∨ FUNCT_1.apply f v = XBOOLEAN.TRUE :=
  (MARGREL1.def12 _).mpr (apply_mem_BOOLEAN hf hv)

-- ============================================================
-- FOR_ALL(x, p) (Def2, Th2 - Th3)
-- ============================================================

/-- Helper set `{p.v' : v' ∈ Valuations_in(Al, A), ∀ y ≠ x, v'.y = v.y}`. -/
noncomputable def forAllVals (Al A x p v : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep MARGREL1.BOOLEAN
    (fun b => ∃ v', v' ∈ ValuationsIn Al A ∧
      (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply v' y = FUNCT_1.apply v y) ∧
      FUNCT_1.apply p v' = b)

/-- `VALUAT_1:def 2` — `FOR_ALL(x, p)`. -/
noncomputable def FOR_ALL (Al A x p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ValuationsIn Al A)
    (fun v => MARGREL1.ALL (forAllVals Al A x p v)))

theorem FOR_ALL_mem {Al A x p : TarskiSet.{u}} :
    FOR_ALL Al A x p ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda (ValuationsIn Al A) (fun v => MARGREL1.ALL (forAllVals Al A x p v)))
  refine (FUNCT_2.def2 _ _ _).mpr ⟨FOR_ALL Al A x p, hspec.1, rfl, hspec.2.1, fun b hb => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hb
  have hv' : v ∈ ValuationsIn Al A := hspec.2.1 ▸ hv
  rw [hspec.2.2 v hv']
  exact MARGREL1.ALL_mem_BOOLEAN _

theorem def2 {Al A x p v : TarskiSet.{u}} (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (FOR_ALL Al A x p) v = MARGREL1.ALL (forAllVals Al A x p v) :=
  (Classical.choose_spec
    (FUNCT_1.sch_Lambda (ValuationsIn Al A) (fun v => MARGREL1.ALL (forAllVals Al A x p v)))).2.2 v hv

theorem FOR_ALL_unique {Al A x p f : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN)
    (h : ∀ v, v ∈ ValuationsIn Al A → FUNCT_1.apply f v = MARGREL1.ALL (forAllVals Al A x p v)) :
    f = FOR_ALL Al A x p := by
  have hf1 := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty hf
  have hf2 := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (FOR_ALL_mem (Al := Al) (A := A) (x := x) (p := p))
  exact FUNCT_1.th2 hf1.1.1 hf2.1.1
    (by rw [hf1.2.1 MARGREL1.BOOLEAN_nonempty, hf2.2.1 MARGREL1.BOOLEAN_nonempty])
    fun v hv => by
      have hv' : v ∈ ValuationsIn Al A := hf1.2.1 MARGREL1.BOOLEAN_nonempty ▸ hv
      rw [h v hv', def2 hv']

/-- `VALUAT_1:2` (`Th2`) — `FOR_ALL(x, p).v = FALSE ↔ ∃ v1, p.v1 = FALSE ∧ ∀ y ≠ x, v1.y = v.y`. -/
theorem th2 {Al A x p v : TarskiSet.{u}}
    (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (FOR_ALL Al A x p) v = XBOOLEAN.FALSE ↔
      ∃ v1, v1 ∈ ValuationsIn Al A ∧ FUNCT_1.apply p v1 = XBOOLEAN.FALSE ∧
        ∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply v1 y = FUNCT_1.apply v y := by
  rw [def2 hv, ← (MARGREL1.th17 _).2, forAllVals, AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, v1, hv1, hagree, hp1⟩
    exact ⟨v1, hv1, hp1, hagree⟩
  · rintro ⟨v1, hv1, hp1, hagree⟩
    exact ⟨MARGREL1.FALSE_mem_BOOLEAN, v1, hv1, hagree, hp1⟩

/-- `VALUAT_1:3` (`Th3`) — `FOR_ALL(x, p).v = TRUE ↔ ∀ v1, (∀ y ≠ x, v1.y = v.y) → p.v1 = TRUE`. -/
theorem th3 {Al A x p v : TarskiSet.{u}}
    (hp : p ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN)
    (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (FOR_ALL Al A x p) v = XBOOLEAN.TRUE ↔
      ∀ v1, v1 ∈ ValuationsIn Al A →
        (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply v1 y = FUNCT_1.apply v y) →
        FUNCT_1.apply p v1 = XBOOLEAN.TRUE := by
  rw [def2 hv, ← (MARGREL1.th17 _).1, forAllVals, AXIOMS.sep_iff]
  constructor
  · intro hnot v1 hv1 hagree
    rcases apply_bool_cases hp hv1 with hF | hT
    · exact False.elim (hnot ⟨MARGREL1.FALSE_mem_BOOLEAN, v1, hv1, hagree, hF⟩)
    · exact hT
  · rintro hall ⟨_, v1, hv1, hagree, hF⟩
    exact XBOOLEAN.FALSE_ne_TRUE (hF.symm.trans (hall v1 hv1 hagree))

-- ============================================================
-- Valuation on variable lists `v *' ll` and `ll 'in' r` (Def3 - Def4)
-- ============================================================

/-- `VALUAT_1:def 3` — `v *' ll = v * ll` (composition `RELAT_1.comp ll v`). -/
noncomputable def valList (v ll : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp ll v

theorem valList_isFinSequenceOf {Al A k ll v : TarskiSet.{u}}
    (hA : A ≠ ∅) (hk : ORDINAL1.isNatural k)
    (hll : CQC_LANG.isCQCVariableList k Al ll) (hv : v ∈ ValuationsIn Al A) :
    FINSEQ_1.isFinSequenceOf A (valList v ll) := by
  have hvf := th1 hA hv
  have hdom_v : RELAT_1.dom v = QC_LANG1.boundQCVariables Al := hvf.2.1 hA
  have hfun : FUNCT_1.isFunction (valList v ll) := FUNCT_1.comp_isFunction hll.1.1.1.1 hvf.1.1
  have hdom : RELAT_1.dom (valList v ll) = FINSEQ_1.Seg k := by
    apply TARSKI.th1; intro i
    rw [valList, FUNCT_1.th11 hll.1.1.1.1.2, ← FINSEQ_1.def3 hll.1.1.1, hll.1.2]
    constructor
    · exact And.left
    · intro hi
      have him : i ∈ RELAT_1.dom ll := by rw [← FINSEQ_1.def3 hll.1.1.1, hll.1.2]; exact hi
      exact ⟨hi, hdom_v.symm ▸ hll.2 _ (FUNCT_1.th3 hll.1.1.1.1.2 him)⟩
  refine ⟨⟨hfun, ⟨k, hk, hdom⟩⟩, fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ y).mp hy
  obtain ⟨w, _, hwv⟩ := (RELAT_1.def8 ll v u y).mp hu
  obtain ⟨_, _, _, hyA, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (hvf.1.2 _ hwv)
  exact (TARSKI.pair_inj.mp heq).2 ▸ hyA

theorem def3 {Al A k ll v : TarskiSet.{u}}
    (hA : A ≠ ∅) (hk : ORDINAL1.isNatural k)
    (hll : CQC_LANG.isCQCVariableList k Al ll) (hv : v ∈ ValuationsIn Al A) :
    FINSEQ_1.len (valList v ll) = k ∧
    ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ k →
      FUNCT_1.apply (valList v ll) i = FUNCT_1.apply v (FUNCT_1.apply ll i) := by
  have hfs := valList_isFinSequenceOf hA hk hll hv
  have hvf := th1 hA hv
  have hdom_v : RELAT_1.dom v = QC_LANG1.boundQCVariables Al := hvf.2.1 hA
  have hdom : RELAT_1.dom (valList v ll) = FINSEQ_1.Seg k := by
    apply TARSKI.th1; intro i
    rw [valList, FUNCT_1.th11 hll.1.1.1.1.2, ← FINSEQ_1.def3 hll.1.1.1, hll.1.2]
    constructor
    · exact And.left
    · intro hi
      have him : i ∈ RELAT_1.dom ll := by rw [← FINSEQ_1.def3 hll.1.1.1, hll.1.2]; exact hi
      exact ⟨hi, hdom_v.symm ▸ hll.2 _ (FUNCT_1.th3 hll.1.1.1.1.2 him)⟩
  refine ⟨FINSEQ_1.len_eq_of_dom hfs.1 hk hdom, fun i hi h1 hik => ?_⟩
  have hid : i ∈ RELAT_1.dom (valList v ll) := by rw [hdom]; exact (FINSEQ_1.th1 hi).mpr ⟨h1, hik⟩
  exact FUNCT_1.th12 hll.1.1.1.1.2 hvf.1.1.2 hid

/-- `VALUAT_1:def 4` — `ll 'in' r`: Boolean function `v ↦ (v *' ll ∈ r)`. -/
noncomputable def listInRel (Al A ll r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ValuationsIn Al A)
    (fun v => @ite _ (valList v ll ∈ r) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE))

theorem listInRel_mem {Al A ll r : TarskiSet.{u}} :
    listInRel Al A ll r ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ValuationsIn Al A)
    (fun v => @ite _ (valList v ll ∈ r) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE))
  refine (FUNCT_2.def2 _ _ _).mpr ⟨listInRel Al A ll r, hspec.1, rfl, hspec.2.1, fun b hb => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hb
  have hv' : v ∈ ValuationsIn Al A := hspec.2.1 ▸ hv
  rw [hspec.2.2 v hv']
  by_cases h : valList v ll ∈ r
  · rw [ite_eq_left h]; exact MARGREL1.TRUE_mem_BOOLEAN
  · rw [ite_eq_right h]; exact MARGREL1.FALSE_mem_BOOLEAN

theorem def4 {Al A ll r v : TarskiSet.{u}} (hv : v ∈ ValuationsIn Al A) :
    (valList v ll ∈ r ↔ FUNCT_1.apply (listInRel Al A ll r) v = XBOOLEAN.TRUE) ∧
    (valList v ll ∉ r ↔ FUNCT_1.apply (listInRel Al A ll r) v = XBOOLEAN.FALSE) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ValuationsIn Al A)
    (fun v => @ite _ (valList v ll ∈ r) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE))
  rw [show listInRel Al A ll r = Classical.choose _ from rfl, hspec.2.2 v hv]
  by_cases h : valList v ll ∈ r
  · rw [ite_eq_left h]
    exact ⟨⟨fun _ => rfl, fun _ => h⟩, ⟨fun hn => False.elim (hn h), fun heq => False.elim (XBOOLEAN.TRUE_ne_FALSE heq)⟩⟩
  · rw [ite_eq_right h]
    exact ⟨⟨fun hm => False.elim (h hm), fun heq => False.elim (XBOOLEAN.FALSE_ne_TRUE heq)⟩, ⟨fun _ => rfl, fun _ => h⟩⟩

-- ============================================================
-- Interpretation of Al, D (Def5) and Valid(p, J) (Def6, Th4 - Th15)
-- ============================================================

/-- `VALUAT_1:def 5` — `mode interpretation of Al, D`. -/
def isInterpretation (Al D J : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf J (QC_LANG1.QCPredSymbols Al) (MARGREL1.relationsOn D) ∧
  ∀ P r, P ∈ QC_LANG1.QCPredSymbols Al → r ∈ MARGREL1.relationsOn D →
    FUNCT_1.apply J P = r →
    r = MARGREL1.emptyRel D ∨ QC_LANG1.theArityOf P = MARGREL1.theArityOf r

theorem exists_interpretation {Al D : TarskiSet.{u}} :
    ∃ J, isInterpretation Al D J := by
  let J := FUNCOP_1.mapsTo (QC_LANG1.QCPredSymbols Al) (MARGREL1.emptyRel D)
  have hfun := FUNCOP_1.mapsTo_isFunction (QC_LANG1.QCPredSymbols Al) (MARGREL1.emptyRel D)
  have hdom := FUNCOP_1.mapsTo_dom (QC_LANG1.QCPredSymbols Al) (MARGREL1.emptyRel D)
  have hJof : FUNCT_2.isFunctionOf J (QC_LANG1.QCPredSymbols Al) (MARGREL1.relationsOn D) := by
    refine ⟨⟨hfun, fun p hp => ?_⟩,
      ⟨fun _ => hdom, fun h0 => False.elim (MARGREL1.relationsOn_nonempty D h0)⟩⟩
    obtain ⟨u, v, rfl⟩ := hfun.1 p hp
    have hu : u ∈ QC_LANG1.QCPredSymbols Al := hdom ▸ RELAT_1.pair_mem_dom hp
    have hv : v = MARGREL1.emptyRel D := by
      have hpair := (FUNCT_1.def2 (f := J) (x := u)).1 (hdom.symm ▸ hu)
      rw [hfun.2 u v _ hp hpair, FUNCOP_1.th7 hu]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hu, hv ▸ (MARGREL1.def9 D).1, rfl⟩
  exact ⟨J, hJof, fun P r hP _ hr => Or.inl (hr.symm.trans (FUNCOP_1.th7 hP))⟩

-- Helper: Boolean function space `Funcs(Valuations_in(Al, A), BOOLEAN)` is closed under
-- constant TRUE, listInRel, fnot, fand, FOR_ALL.
private theorem constTRUE_mem (Al A : TarskiSet.{u}) :
    FUNCOP_1.mapsTo (ValuationsIn Al A) XBOOLEAN.TRUE ∈
      FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN := by
  refine (FUNCT_2.def2 _ _ _).mpr
    ⟨_, FUNCOP_1.mapsTo_isFunction _ _, rfl, FUNCOP_1.mapsTo_dom _ _, fun y hy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy
  rw [FUNCOP_1.th7 (FUNCOP_1.mapsTo_dom (ValuationsIn Al A) XBOOLEAN.TRUE ▸ hv)]
  exact MARGREL1.TRUE_mem_BOOLEAN

private theorem fnot_mem_Funcs {X f : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN) :
    MARGREL1.fnot f ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN := by
  have hfo := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty hf
  have hdom_f : RELAT_1.dom f = X := hfo.2.1 MARGREL1.BOOLEAN_nonempty
  have hbv : MARGREL1.isBooleanValued f := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hfo.1.1.2).mp hy
    exact apply_mem_BOOLEAN hf (hdom_f ▸ hu)
  exact (FUNCT_2.def2 _ _ _).mpr ⟨_, MARGREL1.fnot_isFunction f, rfl,
    (MARGREL1.def17 f).1.trans hdom_f, MARGREL1.fnot_isBooleanValued hfo.1.1 hbv⟩

private theorem fand_mem_Funcs {X f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN)
    (hg : g ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN) :
    MARGREL1.fand f g ∈ FUNCT_2.Funcs X MARGREL1.BOOLEAN := by
  have hfo := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty hf
  have hgo := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty hg
  have hdom_f : RELAT_1.dom f = X := hfo.2.1 MARGREL1.BOOLEAN_nonempty
  have hdom_g : RELAT_1.dom g = X := hgo.2.1 MARGREL1.BOOLEAN_nonempty
  have hbv_f : MARGREL1.isBooleanValued f := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hfo.1.1.2).mp hy
    exact apply_mem_BOOLEAN hf (hdom_f ▸ hu)
  have hbv_g : MARGREL1.isBooleanValued g := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hgo.1.1.2).mp hy
    exact apply_mem_BOOLEAN hg (hdom_g ▸ hu)
  have hdom : RELAT_1.dom (MARGREL1.fand f g) = X := by
    rw [(MARGREL1.def18 f g).1, hdom_f, hdom_g]
    exact TARSKI.th1 fun z => by rw [XBOOLE_0.def4]; exact ⟨And.left, fun h => ⟨h, h⟩⟩
  exact (FUNCT_2.def2 _ _ _).mpr ⟨_, MARGREL1.fand_isFunction f g, rfl, hdom,
    MARGREL1.fand_isBooleanValued hfo.1.1 hgo.1.1 hbv_f hbv_g⟩

/-- Predicate characterizing the valuation recursion function `F` for `Valid(-, J)`. -/
def isValidFunc (Al A J F : TarskiSet.{u}) : Prop :=
  CQC_LANG.isCQCRecFunc Al (FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN)
    (FUNCOP_1.mapsTo (ValuationsIn Al A) XBOOLEAN.TRUE)
    (fun _ P ll => listInRel Al A ll (FUNCT_1.apply J P))
    MARGREL1.fnot MARGREL1.fand (FOR_ALL Al A) F

theorem validFunc_exists {Al A J : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    ∃ F, isValidFunc Al A J F :=
  CQC_LANG.sch_CQCFuncEx hAl
    (FUNCT_2.Funcs_nonempty_of_ne_cod _ _ MARGREL1.BOOLEAN_nonempty)
    (constTRUE_mem Al A)
    (fun _ _ _ _ _ _ => listInRel_mem)
    (fun _ hy => fnot_mem_Funcs hy)
    (fun _ _ h1 h2 => fand_mem_Funcs h1 h2)
    (fun _ _ _ _ => FOR_ALL_mem)

theorem validFunc_unique {Al A J F1 F2 : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (h1 : isValidFunc Al A J F1) (h2 : isValidFunc Al A J F2) :
    F1 = F2 :=
  CQC_LANG.sch_CQCFuncUniq hAl (FUNCT_2.Funcs_nonempty_of_ne_cod _ _ MARGREL1.BOOLEAN_nonempty) h1 h2

/-- `VALUAT_1:def 6` — `Valid(p, J)`. -/
noncomputable def Valid (Al A J p : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if hAl : QC_LANG1.isQCAlphabet Al then
    FUNCT_1.apply (Classical.choose (validFunc_exists (A := A) (J := J) hAl)) p
  else ∅

theorem Valid_mem {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J p ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN := by
  classical
  unfold Valid; rw [dite_eq_left hAl]
  exact FUNCT_2.th5 (Classical.choose_spec (validFunc_exists (A := A) (J := J) hAl)).1
    (FUNCT_2.Funcs_nonempty_of_ne_cod _ _ MARGREL1.BOOLEAN_nonempty) hp

theorem def6 {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    ∃ F, isValidFunc Al A J F ∧ Valid Al A J p = FUNCT_1.apply F p := by
  classical
  refine ⟨Classical.choose (validFunc_exists (A := A) (J := J) hAl),
    Classical.choose_spec (validFunc_exists (A := A) (J := J) hAl), ?_⟩
  unfold Valid; rw [dite_eq_left hAl]

/-- `VALUAT_1:4` (`Th4`) — `Valid(VERUM(Al), J) = Valuations_in(Al, A) --> TRUE`. -/
theorem th4 {Al A J : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    Valid Al A J (QC_LANG1.VERUM Al) = FUNCOP_1.mapsTo (ValuationsIn Al A) XBOOLEAN.TRUE := by
  obtain ⟨F, hF, hV⟩ := def6 (A := A) (J := J) (p := QC_LANG1.VERUM Al) hAl
  rw [hV, hF.2.1]

/-- `VALUAT_1:5` (`Th5`) — `Valid(VERUM(Al), J).v = TRUE`. -/
theorem th5 {Al A J v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (Valid Al A J (QC_LANG1.VERUM Al)) v = XBOOLEAN.TRUE := by
  rw [th4 hAl, FUNCOP_1.th7 hv]

/-- `VALUAT_1:6` (`Th6`) — `Valid(P!ll, J) = ll 'in' (J.P)`. -/
theorem th6 {Al A J k P ll : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k Al)
    (hll : CQC_LANG.isCQCVariableList k Al ll) :
    Valid Al A J (QC_LANG1.predApp P ll) = listInRel Al A ll (FUNCT_1.apply J P) := by
  obtain ⟨F, hF, hV⟩ := def6 (A := A) (J := J) (p := QC_LANG1.predApp P ll) hAl
  rw [hV, hF.2.2.1 k P ll hk hP hll]

/-- `VALUAT_1:7` (`Th7`) — `p = P!ll ∧ r = J.P → (v *' ll ∈ r ↔ Valid(p, J).v = TRUE)`. -/
theorem th7 {Al A J k P ll p r v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k Al)
    (hll : CQC_LANG.isCQCVariableList k Al ll) (hv : v ∈ ValuationsIn Al A)
    (hp : p = QC_LANG1.predApp P ll) (hr : r = FUNCT_1.apply J P) :
    valList v ll ∈ r ↔ FUNCT_1.apply (Valid Al A J p) v = XBOOLEAN.TRUE := by
  rw [hp, hr, th6 hAl hk hP hll]
  exact (def4 hv).1

/-- `VALUAT_1:8` (`Th8`) — `p = P!ll ∧ r = J.P → (v *' ll ∉ r ↔ Valid(p, J).v = FALSE)`. -/
theorem th8 {Al A J k P ll p r v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k Al)
    (hll : CQC_LANG.isCQCVariableList k Al ll) (hv : v ∈ ValuationsIn Al A)
    (hp : p = QC_LANG1.predApp P ll) (hr : r = FUNCT_1.apply J P) :
    valList v ll ∉ r ↔ FUNCT_1.apply (Valid Al A J p) v = XBOOLEAN.FALSE := by
  rw [hp, hr, th6 hAl hk hP hll]
  exact (def4 hv).2

/-- `VALUAT_1:9` (`Th9`) — `Valid('not' p, J) = 'not' Valid(p, J)`. -/
theorem th9 {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J (QC_LANG1.negForm p) = MARGREL1.fnot (Valid Al A J p) := by
  obtain ⟨F, hF, hV⟩ := def6 (A := A) (J := J) (p := QC_LANG1.negForm p) hAl
  obtain ⟨F', hF', hVp⟩ := def6 (A := A) (J := J) (p := p) hAl
  have heq : F = F' := validFunc_unique hAl hF hF'
  rw [hV, hVp, ← heq, hF.2.2.2.1 p hp]

/-- `VALUAT_1:10` (`Th10`) — `Valid('not' p, J).v = 'not' (Valid(p, J).v)`. -/
theorem th10 {Al A J p v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (Valid Al A J (QC_LANG1.negForm p)) v =
      XBOOLEAN.bnot (FUNCT_1.apply (Valid Al A J p) v) := by
  rw [th9 hAl hp]
  have hdom := (isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (Valid_mem (A := A) (J := J) hAl hp)).2.1
    MARGREL1.BOOLEAN_nonempty
  exact (MARGREL1.def17 _).2 v (hdom.symm ▸ hv)

/-- `VALUAT_1:11` (`Th11`) — `Valid(p '&' q, J) = Valid(p, J) '&' Valid(q, J)`. -/
theorem th11 {Al A J p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J (QC_LANG1.conjForm p q) = MARGREL1.fand (Valid Al A J p) (Valid Al A J q) := by
  obtain ⟨F, hF, hV⟩ := def6 (A := A) (J := J) (p := QC_LANG1.conjForm p q) hAl
  obtain ⟨F1, hF1, hVp⟩ := def6 (A := A) (J := J) (p := p) hAl
  obtain ⟨F2, hF2, hVq⟩ := def6 (A := A) (J := J) (p := q) hAl
  rw [hV, hVp, hVq, validFunc_unique hAl hF1 hF, validFunc_unique hAl hF2 hF, hF.2.2.2.2.1 p q hp hq]

/-- `VALUAT_1:12` (`Th12`) — `Valid(p '&' q, J).v = Valid(p, J).v '&' Valid(q, J).v`. -/
theorem th12 {Al A J p q v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (Valid Al A J (QC_LANG1.conjForm p q)) v =
      XBOOLEAN.band (FUNCT_1.apply (Valid Al A J p) v) (FUNCT_1.apply (Valid Al A J q) v) := by
  rw [th11 hAl hp hq]
  have hdp := (isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (Valid_mem (A := A) (J := J) hAl hp)).2.1
    MARGREL1.BOOLEAN_nonempty
  have hdq := (isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (Valid_mem (A := A) (J := J) hAl hq)).2.1
    MARGREL1.BOOLEAN_nonempty
  have hdom : v ∈ RELAT_1.dom (MARGREL1.fand (Valid Al A J p) (Valid Al A J q)) := by
    rw [(MARGREL1.def18 _ _).1, hdp, hdq, XBOOLE_0.def4]; exact ⟨hv, hv⟩
  exact (MARGREL1.def18 _ _).2 v hdom

/-- `VALUAT_1:13` (`Th13`) — `Valid(All(x, p), J) = FOR_ALL(x, Valid(p, J))`. -/
theorem th13 {Al A J x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J (QC_LANG1.allForm x p) = FOR_ALL Al A x (Valid Al A J p) := by
  obtain ⟨F, hF, hV⟩ := def6 (A := A) (J := J) (p := QC_LANG1.allForm x p) hAl
  obtain ⟨F1, hF1, hVp⟩ := def6 (A := A) (J := J) (p := p) hAl
  rw [hV, hVp, validFunc_unique hAl hF1 hF, hF.2.2.2.2.2 x p hx hp]

/-- `VALUAT_1:14` (`Th14`) — `Valid(p '&' 'not' p, J).v = FALSE`. -/
theorem th14 {Al A J p v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (Valid Al A J (QC_LANG1.conjForm p (QC_LANG1.negForm p))) v = XBOOLEAN.FALSE := by
  have hnp := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  rw [th12 hAl hp hnp hv, th10 hAl hp hv]
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hp) hv with h | h <;>
    rw [h]
  · rw [XBOOLEAN.bnot_FALSE, XBOOLEAN.band_FALSE_TRUE]
  · rw [XBOOLEAN.bnot_TRUE, XBOOLEAN.band_TRUE_FALSE]

/-- `VALUAT_1:15` (`Th15`) — `Valid('not' (p '&' 'not' p), J).v = TRUE`. -/
theorem th15 {Al A J p v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hv : v ∈ ValuationsIn Al A) :
    FUNCT_1.apply (Valid Al A J (QC_LANG1.negForm (QC_LANG1.conjForm p (QC_LANG1.negForm p)))) v =
      XBOOLEAN.TRUE := by
  have hnp := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  have hc := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al p hp) (CQC_LANG.CQCWFF_subset Al _ hnp)).mpr ⟨hp, hnp⟩
  rw [th10 hAl hc hv, th14 hAl hp hv, XBOOLEAN.bnot_FALSE]

-- ============================================================
-- Satisfiability `J, v |= p` and validity `J |= p` (Def7 - Def8, Th16 - Th25)
-- ============================================================

/-- `VALUAT_1:def 7` — `J, v |= p` means `Valid(p, J).v = TRUE`. -/
def satisfies (Al A J v p : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply (Valid Al A J p) v = XBOOLEAN.TRUE

/-- `VALUAT_1:16` (`Th16`) -/
theorem th16 {Al A J v k P ll : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k Al)
    (hll : CQC_LANG.isCQCVariableList k Al ll) :
    satisfies Al A J v (QC_LANG1.predApp P ll) ↔
      FUNCT_1.apply (listInRel Al A ll (FUNCT_1.apply J P)) v = XBOOLEAN.TRUE := by
  unfold satisfies; rw [th6 hAl hk hP hll]

/-- `VALUAT_1:17` (`Th17`) — `J, v |= 'not' p ↔ ¬(J, v |= p)`. -/
theorem th17 {Al A J v p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG1.negForm p) ↔ ¬ satisfies Al A J v p := by
  unfold satisfies
  rw [th10 hAl hp hv]
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hp) hv with h | h <;> rw [h]
  · rw [XBOOLEAN.bnot_FALSE]
    exact ⟨fun _ => XBOOLEAN.FALSE_ne_TRUE, fun _ => rfl⟩
  · rw [XBOOLEAN.bnot_TRUE]
    exact ⟨fun h0 => False.elim (XBOOLEAN.FALSE_ne_TRUE h0), fun hn => False.elim (hn rfl)⟩

/-- `VALUAT_1:18` (`Th18`) — `J, v |= p '&' q ↔ J, v |= p ∧ J, v |= q`. -/
theorem th18 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG1.conjForm p q) ↔ satisfies Al A J v p ∧ satisfies Al A J v q := by
  unfold satisfies
  rw [th12 hAl hp hq hv]
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hp) hv with hpv | hpv <;>
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hq) hv with hqv | hqv <;>
    rw [hpv, hqv]
  · rw [XBOOLEAN.band_FALSE_FALSE]; exact ⟨fun h => False.elim (XBOOLEAN.FALSE_ne_TRUE h), fun h => h.1⟩
  · rw [XBOOLEAN.band_FALSE_TRUE]; exact ⟨fun h => False.elim (XBOOLEAN.FALSE_ne_TRUE h), fun h => h.1⟩
  · rw [XBOOLEAN.band_TRUE_FALSE]; exact ⟨fun h => False.elim (XBOOLEAN.FALSE_ne_TRUE h), fun h => h.2⟩
  · rw [XBOOLEAN.band_TRUE_TRUE]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- `VALUAT_1:19` (`Th19`) — `J, v |= All(x, p) ↔ FOR_ALL(x, Valid(p, J)).v = TRUE`. -/
theorem th19 {Al A J v x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al) :
    satisfies Al A J v (QC_LANG1.allForm x p) ↔
      FUNCT_1.apply (FOR_ALL Al A x (Valid Al A J p)) v = XBOOLEAN.TRUE := by
  unfold satisfies; rw [th13 hAl hx hp]

/-- `VALUAT_1:20` (`Th20`) -/
theorem th20 {Al A J v x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG1.allForm x p) ↔
      ∀ v1, v1 ∈ ValuationsIn Al A →
        (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply v1 y = FUNCT_1.apply v y) →
        FUNCT_1.apply (Valid Al A J p) v1 = XBOOLEAN.TRUE := by
  rw [th19 hAl hx hp, th3 (Valid_mem hAl hp) hv]

/-- `VALUAT_1:21` (`Th21`) — `Valid('not' 'not' p, J) = Valid(p, J)`. -/
theorem th21 {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J (QC_LANG1.negForm (QC_LANG1.negForm p)) = Valid Al A J p := by
  have hnp := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  rw [th9 hAl hnp, th9 hAl hp]
  have hfo := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (Valid_mem (A := A) (J := J) hAl hp)
  have hbv : MARGREL1.isBooleanValued (Valid Al A J p) := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hfo.1.1.2).mp hy
    exact apply_mem_BOOLEAN (Valid_mem hAl hp) (hfo.2.1 MARGREL1.BOOLEAN_nonempty ▸ hu)
  exact MARGREL1.fnot_involutive hfo.1.1 hbv

/-- `VALUAT_1:22` (`Th22`) — `Valid(p '&' p, J) = Valid(p, J)`. -/
theorem th22 {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    Valid Al A J (QC_LANG1.conjForm p p) = Valid Al A J p := by
  rw [th11 hAl hp hp]
  have hfo := isFunctionOf_of_mem_Funcs MARGREL1.BOOLEAN_nonempty (Valid_mem (A := A) (J := J) hAl hp)
  have hbv : MARGREL1.isBooleanValued (Valid Al A J p) := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hfo.1.1.2).mp hy
    exact apply_mem_BOOLEAN (Valid_mem hAl hp) (hfo.2.1 MARGREL1.BOOLEAN_nonempty ▸ hu)
  exact MARGREL1.fand_idem hfo.1.1 hbv

/-- `VALUAT_1:23` (`Th23`) — `J, v |= p => q ↔ Valid(p, J).v = FALSE ∨ Valid(q, J).v = TRUE`. -/
theorem th23 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm p q) ↔
      FUNCT_1.apply (Valid Al A J p) v = XBOOLEAN.FALSE ∨
      FUNCT_1.apply (Valid Al A J q) v = XBOOLEAN.TRUE := by
  have hnq := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al q hq)).mpr hq
  have hc := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al p hp) (CQC_LANG.CQCWFF_subset Al _ hnq)).mpr ⟨hp, hnq⟩
  unfold QC_LANG2.impForm
  rw [th17 hAl hc hv, th18 hAl hp hnq hv, th17 hAl hq hv]
  unfold satisfies
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hp) hv with hpv | hpv <;>
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hq) hv with hqv | hqv <;>
    rw [hpv, hqv]
  · exact ⟨fun _ => Or.inl rfl, fun _ h => XBOOLEAN.FALSE_ne_TRUE h.1⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ h => h.2 rfl⟩
  · exact ⟨fun h => False.elim (h ⟨rfl, XBOOLEAN.FALSE_ne_TRUE⟩),
      fun h => h.elim (fun h0 => False.elim (XBOOLEAN.TRUE_ne_FALSE h0)) (fun h0 => False.elim (XBOOLEAN.FALSE_ne_TRUE h0))⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ h => h.2 rfl⟩

/-- `VALUAT_1:24` (`Th24`) — `J, v |= p => q ↔ (J, v |= p → J, v |= q)`. -/
theorem th24 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm p q) ↔
      (satisfies Al A J v p → satisfies Al A J v q) := by
  rw [th23 hAl hp hq hv]
  unfold satisfies
  rcases apply_bool_cases (Valid_mem (A := A) (J := J) hAl hp) hv with hpv | hpv <;>
    rw [hpv]
  · exact ⟨fun _ h => False.elim (XBOOLEAN.FALSE_ne_TRUE h), fun _ => Or.inl rfl⟩
  · exact ⟨fun h _ => h.elim (fun h0 => False.elim (XBOOLEAN.TRUE_ne_FALSE h0)) id,
      fun h => Or.inr (h rfl)⟩

/-- `VALUAT_1:25` (`Th25`) — `FOR_ALL(x, p).v = TRUE → p.v = TRUE`. -/
theorem th25 {Al A x p v : TarskiSet.{u}}
    (hp : p ∈ FUNCT_2.Funcs (ValuationsIn Al A) MARGREL1.BOOLEAN)
    (hv : v ∈ ValuationsIn Al A)
    (h : FUNCT_1.apply (FOR_ALL Al A x p) v = XBOOLEAN.TRUE) :
    FUNCT_1.apply p v = XBOOLEAN.TRUE :=
  (th3 hp hv).mp h v hv (fun _ _ _ => rfl)

/-- `VALUAT_1:def 8` — `J |= p` means `∀ v ∈ Valuations_in(Al, A), J, v |= p`. -/
def models (Al A J p : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ ValuationsIn Al A → satisfies Al A J v p

-- ============================================================
-- Valuation update, coincidence, substitution, and soundness (Th26 - Th47)
-- ============================================================

/-- `VALUAT_1:26` (`Th26`) — Updating valuation `V1` at `Y` to `V2.Z`. -/
theorem th26 {Al A Y Z V1 V2 : TarskiSet.{u}} (hA : A ≠ ∅)
    (hY : Y ∈ QC_LANG1.boundQCVariables Al) (hZ : Z ∈ QC_LANG1.boundQCVariables Al)
    (hV1 : V1 ∈ ValuationsIn Al A) (hV2 : V2 ∈ ValuationsIn Al A) :
    ∃ v, v ∈ ValuationsIn Al A ∧
      (∀ x, x ∈ QC_LANG1.boundQCVariables Al → x ≠ Y → FUNCT_1.apply v x = FUNCT_1.apply V1 x) ∧
      FUNCT_1.apply v Y = FUNCT_1.apply V2 Z := by
  let a := FUNCT_1.apply V2 Z
  have ha : a ∈ A := FUNCT_2.th5 (th1 hA hV2) hA hZ
  have h1f := th1 hA hV1
  let v := FUNCT_4.override V1 (FUNCOP_1.dotArrow Y a)
  have hdot := FUNCOP_1.dotArrow_isFunction Y a
  have hdot_dom : RELAT_1.dom (FUNCOP_1.dotArrow Y a) = TARSKI.singleton Y := by
    rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
  have hvfun : FUNCT_1.isFunction v := FUNCT_4.override_isFunction V1 (FUNCOP_1.dotArrow Y a)
  have hvdom : RELAT_1.dom v = QC_LANG1.boundQCVariables Al := by
    rw [FUNCT_4.override_dom V1 (FUNCOP_1.dotArrow Y a), h1f.2.1 hA, hdot_dom]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim id (fun hxy => hxy ▸ hY), Or.inl⟩
  have hvrng : RELAT_1.rng v ⊆ A := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hvfun.2).mp hy
    have hu' : u ∈ QC_LANG1.boundQCVariables Al := hvdom ▸ hu
    by_cases huy : u = Y
    · rw [huy, FUNCT_4.th13 (hdot_dom.symm ▸ (TARSKI.def1 Y Y).mpr rfl),
        FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 ((TARSKI.def1 Y Y).mpr rfl)]
      exact ha
    · have hnot : u ∉ RELAT_1.dom (FUNCOP_1.dotArrow Y a) := by
        rw [hdot_dom, TARSKI.def1]; exact huy
      rw [FUNCT_4.th11 hnot]
      exact FUNCT_2.th5 h1f hA hu'
  have hvmem : v ∈ ValuationsIn Al A :=
    (FUNCT_2.def2 _ _ _).mpr ⟨v, hvfun, rfl, hvdom, hvrng⟩
  refine ⟨v, hvmem, fun x _ hxy => ?_, ?_⟩
  · have hnot : x ∉ RELAT_1.dom (FUNCOP_1.dotArrow Y a) := by
      rw [hdot_dom, TARSKI.def1]; exact hxy
    exact FUNCT_4.th11 hnot
  · rw [FUNCT_4.th13 (hdot_dom.symm ▸ (TARSKI.def1 Y Y).mpr rfl),
      FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 ((TARSKI.def1 Y Y).mpr rfl)]

/-- `VALUAT_1:27` (`Th27`) — Coincidence lemma: if `x ∉ still_not-bound_in p`,
    then valuations agreeing off `x` give the same truth value to `p`. -/
theorem th27 {Al A J p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hA : A ≠ ∅) (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    ∀ v w, v ∈ ValuationsIn Al A → w ∈ ValuationsIn Al A →
      (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply w y = FUNCT_1.apply v y) →
      FUNCT_1.apply (Valid Al A J p) v = FUNCT_1.apply (Valid Al A J p) w := by
  revert hnb
  refine CQC_LANG.sch_CQCInd
    (P := fun p => x ∉ QC_LANG1.stillNotBoundIn Al p →
      ∀ v w, v ∈ ValuationsIn Al A → w ∈ ValuationsIn Al A →
        (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply w y = FUNCT_1.apply v y) →
        FUNCT_1.apply (Valid Al A J p) v = FUNCT_1.apply (Valid Al A J p) w)
    hAl ?_ ?_ ?_ ?_ ?_ p hp
  · -- VERUM
    intro _ v w hv hw _
    rw [th5 hAl hv, th5 hAl hw]
  · -- Atomic P!ll
    intro k P ll hk hP hll hnb v w hv hw hagree
    rw [th6 hAl hk hP hll]
    have hvl_eq : valList v ll = valList w ll := by
      have hvf := valList_isFinSequenceOf hA hk hll hv
      have hwf := valList_isFinSequenceOf hA hk hll hw
      have ⟨hlen_v, happ_v⟩ := def3 hA hk hll hv
      have ⟨hlen_w, happ_w⟩ := def3 hA hk hll hw
      refine FUNCT_1.th2 hvf.1.1 hwf.1.1 (by rw [← FINSEQ_1.def3 hvf.1, ← FINSEQ_1.def3 hwf.1, hlen_v, hlen_w]) ?_
      intro i hi
      rw [← FINSEQ_1.def3 hvf.1, hlen_v] at hi
      have hi_nat := (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp hi).1
      have ⟨h1i, hik⟩ := (FINSEQ_1.th1 hi_nat).mp hi
      rw [happ_v i hi_nat h1i hik, happ_w i hi_nat h1i hik]
      have hdom_ll : i ∈ RELAT_1.dom ll := by
        rw [← FINSEQ_1.def3 hll.1.1.1, hll.1.2]; exact hi
      have hlli_bd : FUNCT_1.apply ll i ∈ QC_LANG1.boundQCVariables Al :=
        hll.2 _ (FUNCT_1.th3 hll.1.1.1.1.2 hdom_ll)
      have hne : x ≠ FUNCT_1.apply ll i := by
        intro heq
        apply hnb
        rw [QC_LANG3.th5 hAl hk hP hll.1, QC_LANG1.mem_stillNotBoundInList]
        exact ⟨hx, i, hi_nat, h1i, hll.1.2.symm ▸ hik, heq⟩
      exact (hagree _ hlli_bd hne).symm
    rcases apply_bool_cases (listInRel_mem (Al := Al) (A := A) (ll := ll) (r := FUNCT_1.apply J P)) hv with hF | hT
    · rw [hF]; symm; exact (def4 hw).2.mp (hvl_eq ▸ (def4 hv).2.mpr hF)
    · rw [hT]; symm; exact (def4 hw).1.mp (hvl_eq ▸ (def4 hv).1.mpr hT)
  · -- Negative 'not' r
    intro r hr ih hnb v w hv hw hagree
    rw [QC_LANG3.th7 hAl (CQC_LANG.CQCWFF_subset Al r hr)] at hnb
    rw [th10 hAl hr hv, th10 hAl hr hw, ih hnb v w hv hw hagree]
  · -- Conjunctive r '&' s
    intro r s hr hs ihr ihs hnb v w hv hw hagree
    rw [QC_LANG3.th10 hAl (CQC_LANG.CQCWFF_subset Al r hr) (CQC_LANG.CQCWFF_subset Al s hs),
      show XBOOLE_0.unionSet _ _ = _ ∪ _ from rfl, XBOOLE_0.def3] at hnb
    have hnbr : x ∉ QC_LANG1.stillNotBoundIn Al r := fun h => hnb (Or.inl h)
    have hnbs : x ∉ QC_LANG1.stillNotBoundIn Al s := fun h => hnb (Or.inr h)
    rw [th12 hAl hr hs hv, th12 hAl hr hs hw, ihr hnbr v w hv hw hagree, ihs hnbs v w hv hw hagree]
  · -- Universal All(z, r)
    intro z r hz hr ih hnb v w hv hw hagree
    rw [th13 hAl hz hr]
    by_cases hzx : z = x
    · subst hzx
      have heq : ∀ b, b ∈ forAllVals Al A z (Valid Al A J r) v ↔ b ∈ forAllVals Al A z (Valid Al A J r) w := by
        intro b
        simp only [forAllVals, AXIOMS.sep_iff]
        constructor
        · rintro ⟨hb, v', hv', hag, hval⟩
          exact ⟨hb, v', hv', fun y hy hzy => (hag y hy hzy).trans (hagree y hy hzy).symm, hval⟩
        · rintro ⟨hb, v', hv', hag, hval⟩
          exact ⟨hb, v', hv', fun y hy hzy => (hag y hy hzy).trans (hagree y hy hzy), hval⟩
      rw [def2 hv, def2 hw, TARSKI.th1 heq]
    · have hnbr : x ∉ QC_LANG1.stillNotBoundIn Al r := by
        intro hxr
        apply hnb
        rw [QC_LANG3.th12 hAl hz (CQC_LANG.CQCWFF_subset Al r hr), show XBOOLE_0.sdiffSet _ _ = _ \ _ from rfl, XBOOLE_0.def5, TARSKI.def1]
        exact ⟨hxr, fun heq => hzx heq.symm⟩
      rcases apply_bool_cases (FOR_ALL_mem (Al := Al) (A := A) (x := z) (p := Valid Al A J r)) hv with hF | hT
      · rw [hF]; symm
        obtain ⟨v1, hv1, hrv1, hag1⟩ := (th2 hv).mp hF
        obtain ⟨w1, hw1, hagw1, hw1z⟩ := th26 hA hz hz hw hv1
        have hv1w1 : ∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y →
            FUNCT_1.apply w1 y = FUNCT_1.apply v1 y := by
          intro y hy hxy
          by_cases hyz : y = z
          · rw [hyz, hw1z]
          · rw [hagw1 y hy hyz, hagree y hy hxy, ← hag1 y hy (fun h => hyz h.symm)]
        have hrw1 : FUNCT_1.apply (Valid Al A J r) w1 = XBOOLEAN.FALSE :=
          (ih hnbr v1 w1 hv1 hw1 hv1w1).symm.trans hrv1
        exact (th2 hw).mpr ⟨w1, hw1, hrw1, fun y hy hzy => hagw1 y hy (fun h => hzy h.symm)⟩
      · rw [hT]; symm
        refine (th3 (Valid_mem hAl hr) hw).mpr fun w1 hw1 hagw1 => ?_
        obtain ⟨v1, hv1, hagv1, hv1z⟩ := th26 hA hz hz hv hw1
        have hw1v1 : ∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y →
            FUNCT_1.apply v1 y = FUNCT_1.apply w1 y := by
          intro y hy hxy
          by_cases hyz : y = z
          · rw [hyz, hv1z]
          · rw [hagv1 y hy hyz, ← hagree y hy hxy, ← hagw1 y hy (fun h => hyz h.symm)]
        have hrv1 : FUNCT_1.apply (Valid Al A J r) v1 = XBOOLEAN.TRUE :=
          (th3 (Valid_mem hAl hr) hv).mp hT v1 hv1 (fun y hy hzy => hagv1 y hy (fun h => hzy h.symm))
        exact (ih hnbr w1 v1 hw1 hv1 hw1v1).trans hrv1

/-- `VALUAT_1:28` (`Th28`) -/
theorem th28 {Al A J v p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hA : A ≠ ∅) (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (hv : v ∈ ValuationsIn Al A) (hsat : satisfies Al A J v p)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    ∀ w, w ∈ ValuationsIn Al A →
      (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply w y = FUNCT_1.apply v y) →
      satisfies Al A J w p := by
  intro w hw hagree
  unfold satisfies at hsat ⊢
  rw [← th27 hAl hA hp hx hnb v w hv hw hagree]
  exact hsat

/-- `VALUAT_1:29` (`Th29`) -/
theorem th29 {Al A J v x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG1.allForm x p) ↔
      ∀ w, w ∈ ValuationsIn Al A →
        (∀ y, y ∈ QC_LANG1.boundQCVariables Al → x ≠ y → FUNCT_1.apply w y = FUNCT_1.apply v y) →
        satisfies Al A J w p :=
  th20 hAl hx hp hv

/-- `VALUAT_1:30` (`Th30`) — Substitution valuation lemma: if `x ≠ y`, `p = s'.x`, `q = s'.y`,
    and `v.x = v.y`, then `Valid(p, J).v = Valid(q, J).v`. -/
theorem th30 {Al A J x y s' p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hA : A ≠ ∅)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hs' : s' ∈ QC_LANG1.QCWFF Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hxy : x ≠ y) (hps : p = CQC_LANG.subst0 Al s' x) (hqs : q = CQC_LANG.subst0 Al s' y) :
    ∀ v, v ∈ ValuationsIn Al A → FUNCT_1.apply v x = FUNCT_1.apply v y →
      FUNCT_1.apply (Valid Al A J p) v = FUNCT_1.apply (Valid Al A J q) v := by
  refine QC_LANG1.sch_QCInd hAl
    (fun s' => ∀ p q, p ∈ CQC_LANG.CQCWFF Al → q ∈ CQC_LANG.CQCWFF Al →
      p = CQC_LANG.subst0 Al s' x → q = CQC_LANG.subst0 Al s' y →
      ∀ v, v ∈ ValuationsIn Al A → FUNCT_1.apply v x = FUNCT_1.apply v y →
        FUNCT_1.apply (Valid Al A J p) v = FUNCT_1.apply (Valid Al A J q) v)
    ?_ ?_ ?_ ?_ ?_ s' hs' p q hp hq hps hqs
  · -- Atomic P!ll
    intro k P ll hk hP hll p q hp hq hps hqs v hv hvxy
    rw [CQC_LANG.th17 hAl hx hk hP hll] at hps
    rw [CQC_LANG.th17 hAl hy hk hP hll] at hqs
    let lx := CQC_LANG.Subst Al ll (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x)
    let ly := CQC_LANG.Subst Al ll (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) y)
    have hfx : CQC_LANG.isSubstitution Al (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x) :=
      CQC_LANG.th2 hx (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural)
    have hfy : CQC_LANG.isSubstitution Al (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) y) :=
      CQC_LANG.th2 hy (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural)
    have hlx_qc : QC_LANG1.isQCVariableList k Al lx := CQC_LANG.Subst_isQCVariableList hll hfx
    have hly_qc : QC_LANG1.isQCVariableList k Al ly := CQC_LANG.Subst_isQCVariableList hll hfy
    have hlx : CQC_LANG.isCQCVariableList k Al lx :=
      (CQC_LANG.th5 hlx_qc).mpr ((CQC_LANG.th7 hAl hk hP hlx_qc).mp (hps ▸ hp))
    have hly : CQC_LANG.isCQCVariableList k Al ly :=
      (CQC_LANG.th5 hly_qc).mpr ((CQC_LANG.th7 hAl hk hP hly_qc).mp (hqs ▸ hq))
    rw [hps, hqs, th6 hAl hk hP hlx, th6 hAl hk hP hly]
    have hvl_eq : valList v lx = valList v ly := by
      have hvx := valList_isFinSequenceOf hA hk hlx hv
      have hvy := valList_isFinSequenceOf hA hk hly hv
      have ⟨hlen_x, happ_x⟩ := def3 hA hk hlx hv
      have ⟨hlen_y, happ_y⟩ := def3 hA hk hly hv
      refine FUNCT_1.th2 hvx.1.1 hvy.1.1 (by rw [← FINSEQ_1.def3 hvx.1, ← FINSEQ_1.def3 hvy.1, hlen_x, hlen_y]) ?_
      intro i hi
      rw [← FINSEQ_1.def3 hvx.1, hlen_x] at hi
      have hi_nat := (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp hi).1
      have ⟨h1i, hik⟩ := (FINSEQ_1.th1 hi_nat).mp hi
      rw [happ_x i hi_nat h1i hik, happ_y i hi_nat h1i hik]
      have hdx := CQC_LANG.th3 hx (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural) hll.1 hi_nat h1i (hll.2.symm ▸ hik)
      have hdy := CQC_LANG.th3 hy (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural) hll.1 hi_nat h1i (hll.2.symm ▸ hik)
      by_cases ha0 : FUNCT_1.apply ll i = QC_LANG3.freeVarOfNat QC_LANG1.num0
      · rw [hdx.1 ha0, hdy.1 ha0]; exact hvxy
      · rw [hdx.2 ha0, hdy.2 ha0]
    rcases apply_bool_cases (listInRel_mem (Al := Al) (A := A) (ll := lx) (r := FUNCT_1.apply J P)) hv with hF | hT
    · rw [hF]; symm; exact (def4 hv).2.mp (hvl_eq ▸ (def4 hv).2.mpr hF)
    · rw [hT]; symm; exact (def4 hv).1.mp (hvl_eq ▸ (def4 hv).1.mpr hT)
  · -- VERUM
    intro p q _ _ hps hqs v _ _
    rw [CQC_LANG.th15 hAl hx] at hps
    rw [CQC_LANG.th15 hAl hy] at hqs
    rw [hps, hqs]
  · -- Negative 'not' r
    intro r hr ih p q hp hq hps hqs v hv hvxy
    rw [CQC_LANG.th19 hAl hx hr] at hps
    rw [CQC_LANG.th19 hAl hy hr] at hqs
    have hrx : CQC_LANG.subst0 Al r x ∈ CQC_LANG.CQCWFF Al :=
      (CQC_LANG.th8 hAl (CQC_LANG.subst0_mem hAl hx hr)).mp (hps ▸ hp)
    have hry : CQC_LANG.subst0 Al r y ∈ CQC_LANG.CQCWFF Al :=
      (CQC_LANG.th8 hAl (CQC_LANG.subst0_mem hAl hy hr)).mp (hqs ▸ hq)
    rw [hps, hqs, th10 hAl hrx hv, th10 hAl hry hv, ih _ _ hrx hry rfl rfl v hv hvxy]
  · -- Conjunctive r '&' s
    intro r s hr hs ihr ihs p q hp hq hps hqs v hv hvxy
    rw [CQC_LANG.th21 hAl hx hr hs] at hps
    rw [CQC_LANG.th21 hAl hy hr hs] at hqs
    have ⟨hrx, hsx⟩ := (CQC_LANG.th9 hAl (CQC_LANG.subst0_mem hAl hx hr) (CQC_LANG.subst0_mem hAl hx hs)).mp (hps ▸ hp)
    have ⟨hry, hsy⟩ := (CQC_LANG.th9 hAl (CQC_LANG.subst0_mem hAl hy hr) (CQC_LANG.subst0_mem hAl hy hs)).mp (hqs ▸ hq)
    rw [hps, hqs, th12 hAl hrx hsx hv, th12 hAl hry hsy hv,
      ihr _ _ hrx hry rfl rfl v hv hvxy, ihs _ _ hsx hsy rfl rfl v hv hvxy]
  · -- Universal All(z, r)
    intro z r hz hr ih p q hp hq hps hqs v hv hvxy
    by_cases hzx : z = x
    · subst hzx
      rw [CQC_LANG.th24 hAl hx hr] at hps
      rw [CQC_LANG.th25 hAl hx hy hr hxy] at hqs
      have hr_cqc : r ∈ CQC_LANG.CQCWFF Al := (CQC_LANG.th13 hAl hx hr).mp (hps ▸ hp)
      have hry_eq : CQC_LANG.subst0 Al r y = r := CQC_LANG.th27 hAl hy hr_cqc
      rw [hps, hqs, hry_eq]
    · by_cases hzy : z = y
      · subst hzy
        rw [CQC_LANG.th25 hAl hy hx hr hxy.symm] at hps
        rw [CQC_LANG.th24 hAl hy hr] at hqs
        have hr_cqc : r ∈ CQC_LANG.CQCWFF Al := (CQC_LANG.th13 hAl hy hr).mp (hqs ▸ hq)
        have hrx_eq : CQC_LANG.subst0 Al r x = r := CQC_LANG.th27 hAl hx hr_cqc
        rw [hps, hqs, hrx_eq]
      · rw [CQC_LANG.th25 hAl hz hx hr hzx] at hps
        rw [CQC_LANG.th25 hAl hz hy hr hzy] at hqs
        have hrx : CQC_LANG.subst0 Al r x ∈ CQC_LANG.CQCWFF Al :=
          (CQC_LANG.th13 hAl hz (CQC_LANG.subst0_mem hAl hx hr)).mp (hps ▸ hp)
        have hry : CQC_LANG.subst0 Al r y ∈ CQC_LANG.CQCWFF Al :=
          (CQC_LANG.th13 hAl hz (CQC_LANG.subst0_mem hAl hy hr)).mp (hqs ▸ hq)
        rw [hps, hqs, th13 hAl hz hrx, th13 hAl hz hry, def2 hv, def2 hv]
        have heq : forAllVals Al A z (Valid Al A J (CQC_LANG.subst0 Al r x)) v =
            forAllVals Al A z (Valid Al A J (CQC_LANG.subst0 Al r y)) v := by
          apply TARSKI.th1; intro b
          simp only [forAllVals, AXIOMS.sep_iff]
          constructor
          · rintro ⟨hb, v', hv', hag, hval⟩
            have hv'xy : FUNCT_1.apply v' x = FUNCT_1.apply v' y := by
              rw [hag x hx hzx, hag y hy hzy, hvxy]
            exact ⟨hb, v', hv', hag, (ih _ _ hrx hry rfl rfl v' hv' hv'xy).symm.trans hval⟩
          · rintro ⟨hb, v', hv', hag, hval⟩
            have hv'xy : FUNCT_1.apply v' x = FUNCT_1.apply v' y := by
              rw [hag x hx hzx, hag y hy hzy, hvxy]
            exact ⟨hb, v', hv', hag, (ih _ _ hrx hry rfl rfl v' hv' hv'xy).trans hval⟩
        rw [heq]

/-- `VALUAT_1:31` (`Th31`) — `x ≠ y ∧ x ∉ still_not-bound_in s' → x ∉ still_not-bound_in (s'.y)`. -/
theorem th31 {Al x y s' : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hs' : s' ∈ QC_LANG1.QCWFF Al) (hxy : x ≠ y)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s') :
    x ∉ QC_LANG1.stillNotBoundIn Al (CQC_LANG.subst0 Al s' y) := by
  revert hnb
  refine QC_LANG1.sch_QCInd hAl
    (fun s' => x ∉ QC_LANG1.stillNotBoundIn Al s' →
      x ∉ QC_LANG1.stillNotBoundIn Al (CQC_LANG.subst0 Al s' y))
    ?_ ?_ ?_ ?_ ?_ s' hs'
  · -- Atomic P!ll
    intro k P ll hk hP hll hnb hmem
    rw [CQC_LANG.th17 hAl hy hk hP hll] at hmem
    have hfy := CQC_LANG.th2 hy (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural)
    have hly := CQC_LANG.Subst_isQCVariableList hll hfy
    rw [QC_LANG3.th5 hAl hk hP hly, QC_LANG1.mem_stillNotBoundInList] at hmem
    obtain ⟨_, i, hi_nat, h1i, hik', hix⟩ := hmem
    have hik : i ≤ᵉ k := hly.2 ▸ hik'
    have hdy := CQC_LANG.th3 hy (QC_LANG3.freeVarOfNat_mem ORDINAL1.empty_isNatural) hll.1 hi_nat h1i (hll.2.symm ▸ hik)
    by_cases ha0 : FUNCT_1.apply ll i = QC_LANG3.freeVarOfNat QC_LANG1.num0
    · rw [hdy.1 ha0] at hix; exact hxy hix
    · rw [hdy.2 ha0] at hix
      apply hnb
      rw [QC_LANG3.th5 hAl hk hP hll, QC_LANG1.mem_stillNotBoundInList]
      exact ⟨hx, i, hi_nat, h1i, hll.2.symm ▸ hik, hix⟩
  · -- VERUM
    intro hnb
    rw [CQC_LANG.th15 hAl hy]; exact hnb
  · -- Negative
    intro r hr ih hnb
    rw [CQC_LANG.th19 hAl hy hr, QC_LANG3.th7 hAl (CQC_LANG.subst0_mem hAl hy hr)]
    rw [QC_LANG3.th7 hAl hr] at hnb
    exact ih hnb
  · -- Conjunctive
    intro r s hr hs ihr ihs hnb
    rw [CQC_LANG.th21 hAl hy hr hs,
      QC_LANG3.th10 hAl (CQC_LANG.subst0_mem hAl hy hr) (CQC_LANG.subst0_mem hAl hy hs),
      show XBOOLE_0.unionSet _ _ = _ ∪ _ from rfl, XBOOLE_0.def3]
    rw [QC_LANG3.th10 hAl hr hs, show XBOOLE_0.unionSet _ _ = _ ∪ _ from rfl, XBOOLE_0.def3] at hnb
    rintro (h | h)
    · exact ihr (fun h0 => hnb (Or.inl h0)) h
    · exact ihs (fun h0 => hnb (Or.inr h0)) h
  · -- Universal All(z, r)
    intro z r hz hr ih hnb
    by_cases hzy : z = y
    · subst hzy
      rw [CQC_LANG.th24 hAl hy hr]; exact hnb
    · rw [CQC_LANG.th25 hAl hz hy hr hzy,
        QC_LANG3.th12 hAl hz (CQC_LANG.subst0_mem hAl hy hr),
        show XBOOLE_0.sdiffSet _ _ = _ \ _ from rfl, XBOOLE_0.def5, TARSKI.def1]
      rw [QC_LANG3.th12 hAl hz hr, show XBOOLE_0.sdiffSet _ _ = _ \ _ from rfl, XBOOLE_0.def5, TARSKI.def1] at hnb
      rintro ⟨hxr, hxz⟩
      exact ih (fun h => hnb ⟨h, hxz⟩) hxr

/-- `VALUAT_1:32` (`Th32`) — `J, v |= VERUM(Al)`. -/
theorem th32 {Al A J v : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG1.VERUM Al) :=
  th5 hAl hv

/-- `VALUAT_1:33` (`Th33`) — `J, v |= p '&' q => q '&' p`. -/
theorem th33 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm (QC_LANG1.conjForm p q) (QC_LANG1.conjForm q p)) := by
  have hc1 := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al p hp) (CQC_LANG.CQCWFF_subset Al q hq)).mpr ⟨hp, hq⟩
  have hc2 := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al q hq) (CQC_LANG.CQCWFF_subset Al p hp)).mpr ⟨hq, hp⟩
  rw [th24 hAl hc1 hc2 hv, th18 hAl hp hq hv, th18 hAl hq hp hv]
  exact fun ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- `VALUAT_1:34` (`Th34`) — `J, v |= ('not' p => p) => p`. -/
theorem th34 {Al A J v p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm (QC_LANG2.impForm (QC_LANG1.negForm p) p) p) := by
  have hnp := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  have himp := CQC_LANG.th10 hAl hnp hp
  rw [th24 hAl himp hp hv, th24 hAl hnp hp hv, th17 hAl hp hv]
  intro h
  exact Classical.byContradiction fun hnpv => hnpv (h hnpv)

/-- `VALUAT_1:35` (`Th35`) — `J, v |= p => ('not' p => q)`. -/
theorem th35 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm p (QC_LANG2.impForm (QC_LANG1.negForm p) q)) := by
  have hnp := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  have himp := CQC_LANG.th10 hAl hnp hq
  rw [th24 hAl hp himp hv, th24 hAl hnp hq hv, th17 hAl hp hv]
  exact fun hpv hnpv => False.elim (hnpv hpv)

/-- `VALUAT_1:36` (`Th36`) — `J, v |= (p => q) => ('not'(q '&' t) => 'not'(p '&' t))`. -/
theorem th36 {Al A J v p q t : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (ht : t ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm (QC_LANG2.impForm p q)
      (QC_LANG2.impForm (QC_LANG1.negForm (QC_LANG1.conjForm q t))
        (QC_LANG1.negForm (QC_LANG1.conjForm p t)))) := by
  have hqt := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al q hq) (CQC_LANG.CQCWFF_subset Al t ht)).mpr ⟨hq, ht⟩
  have hpt := (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al p hp) (CQC_LANG.CQCWFF_subset Al t ht)).mpr ⟨hp, ht⟩
  have hnqt := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al _ hqt)).mpr hqt
  have hnpt := (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al _ hpt)).mpr hpt
  have h1 := CQC_LANG.th10 hAl hp hq
  have h2 := CQC_LANG.th10 hAl hnqt hnpt
  rw [th24 hAl h1 h2 hv, th24 hAl hp hq hv, th24 hAl hnqt hnpt hv,
    th17 hAl hqt hv, th17 hAl hpt hv, th18 hAl hq ht hv, th18 hAl hp ht hv]
  exact fun hpq hnot ⟨hpv, htv⟩ => hnot ⟨hpq hpv, htv⟩

/-- `VALUAT_1:37` (`Th37`) — Modus ponens for `J, v |=`. -/
theorem th37 {Al A J v p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A)
    (h1 : satisfies Al A J v p) (h2 : satisfies Al A J v (QC_LANG2.impForm p q)) :
    satisfies Al A J v q :=
  (th24 hAl hp hq hv).mp h2 h1

/-- `VALUAT_1:38` (`Th38`) — `J, v |= All(x, p) => p`. -/
theorem th38 {Al A J v x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al)
    (hv : v ∈ ValuationsIn Al A) :
    satisfies Al A J v (QC_LANG2.impForm (QC_LANG1.allForm x p) p) := by
  have hall := (CQC_LANG.th13 hAl hx (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp
  rw [th24 hAl hall hp hv, th19 hAl hx hp]
  exact th25 (Valid_mem hAl hp) hv

/-- `VALUAT_1:39` (`Th39`) — `J |= VERUM(Al)`. -/
theorem th39 {Al A J : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    models Al A J (QC_LANG1.VERUM Al) :=
  fun _ hv => th32 hAl hv

/-- `VALUAT_1:40` (`Th40`) — `J |= p '&' q => q '&' p`. -/
theorem th40 {Al A J p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    models Al A J (QC_LANG2.impForm (QC_LANG1.conjForm p q) (QC_LANG1.conjForm q p)) :=
  fun _ hv => th33 hAl hp hq hv

/-- `VALUAT_1:41` (`Th41`) — `J |= ('not' p => p) => p`. -/
theorem th41 {Al A J p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    models Al A J (QC_LANG2.impForm (QC_LANG2.impForm (QC_LANG1.negForm p) p) p) :=
  fun _ hv => th34 hAl hp hv

/-- `VALUAT_1:42` (`Th42`) — `J |= p => ('not' p => q)`. -/
theorem th42 {Al A J p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    models Al A J (QC_LANG2.impForm p (QC_LANG2.impForm (QC_LANG1.negForm p) q)) :=
  fun _ hv => th35 hAl hp hq hv

/-- `VALUAT_1:43` (`Th43`) — `J |= (p => q) => ('not'(q '&' t) => 'not'(p '&' t))`. -/
theorem th43 {Al A J p q t : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (ht : t ∈ CQC_LANG.CQCWFF Al) :
    models Al A J (QC_LANG2.impForm (QC_LANG2.impForm p q)
      (QC_LANG2.impForm (QC_LANG1.negForm (QC_LANG1.conjForm q t))
        (QC_LANG1.negForm (QC_LANG1.conjForm p t)))) :=
  fun _ hv => th36 hAl hp hq ht hv

/-- `VALUAT_1:44` (`Th44`) — Modus ponens for `J |=`. -/
theorem th44 {Al A J p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : models Al A J p) (h2 : models Al A J (QC_LANG2.impForm p q)) :
    models Al A J q :=
  fun v hv => th37 hAl hp hq hv (h1 v hv) (h2 v hv)

/-- `VALUAT_1:45` (`Th45`) — `J |= All(x, p) => p`. -/
theorem th45 {Al A J x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al) :
    models Al A J (QC_LANG2.impForm (QC_LANG1.allForm x p) p) :=
  fun _ hv => th38 hAl hx hp hv

/-- `VALUAT_1:46` (`Th46`) — Universal generalization for `J |=`. -/
theorem th46 {Al A J x p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hA : A ≠ ∅)
    (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : models Al A J (QC_LANG2.impForm p q))
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    models Al A J (QC_LANG2.impForm p (QC_LANG1.allForm x q)) := by
  have hall := (CQC_LANG.th13 hAl hx (CQC_LANG.CQCWFF_subset Al q hq)).mpr hq
  intro v hv
  rw [th24 hAl hp hall hv, th29 hAl hx hq hv]
  intro hpv w hw hagree
  have hpw : satisfies Al A J w p := th28 hAl hA hp hx hv hpv hnb w hw hagree
  exact th37 hAl hp hq hw hpw (h1 w hw)

/-- `VALUAT_1:47` (`Th47`) — Variable renaming soundness for `J |=`. -/
theorem th47 {Al A J x y s p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hA : A ≠ ∅)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hs : s ∈ QC_LANG1.QCWFF Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hps : p = CQC_LANG.subst0 Al s x) (hqs : q = CQC_LANG.subst0 Al s y)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s)
    (hmod : models Al A J p) :
    models Al A J q := by
  by_cases hxy : x = y
  · rw [hqs, ← hxy, ← hps]; exact hmod
  · intro v hv
    obtain ⟨w, hw, hag, hwx⟩ := th26 hA hx hy hv hv
    have hwxy : FUNCT_1.apply w x = FUNCT_1.apply w y := by
      rw [hwx, hag y hy (fun h => hxy h.symm)]
    have hsat_w : satisfies Al A J w q := by
      unfold satisfies
      rw [← th30 hAl hA hx hy hs hp hq hxy hps hqs w hw hwxy]
      exact hmod w hw
    have hnb_q : x ∉ QC_LANG1.stillNotBoundIn Al q := hqs ▸ th31 hAl hx hy hs hxy hnb
    exact th28 hAl hA hq hx hw hsat_w hnb_q v hv (fun z hz hxz => (hag z hz (fun h => hxz h.symm)).symm)

end VALUAT_1
