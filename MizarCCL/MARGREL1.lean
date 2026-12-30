module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.XBOOLEAN
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3

@[expose] public section

/-!
# MARGREL1 — Many-Argument Relations

Translation of `vendor/mml/margrel1.miz` (Edmund Woronowicz, 1990).

- All 21 active numbered theorems (`th1`–`th9`, `th11`–`th22`; `th10` canceled in MML).
- All 3 schemes (`sch_relexist`, `sch_relDexist`, `sch_relDexist2`).
- All 26 definitions / redefinitions (`def1`–`def26`):
  `isRelation`, `theArityOf`, `isRelationLength`, `isRelationOf`, `isRelationOfLen`,
  `relationsOn`, `emptyRel`, `BOOLEAN`, `ALL`, `isBooleanValued`, `fnot`, `fand`,
  `isHomogeneous`, `isQuasiTotal`, `isPFuncFinSequence`, `isHomogeneousPFS`,
  `isQuasiTotalPFS`, `arity`, `isPFuncsDomHQN`.
-/

namespace MARGREL1

universe u

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem nonempty_ex {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (eq_of_mem fun x => ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  FINSEQ_1.len_empty ▸ FINSEQ_1.len_isNatural FINSEQ_1.empty_isFinSequence

private theorem inter_self (X : TarskiSet.{u}) : X ∩ X = X :=
  eq_of_mem fun z => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

private theorem partFunc_of_dom_rng {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hd : RELAT_1.dom f ⊆ X) (hr : RELAT_1.rng f ⊆ Y) :
    PARTFUN1.isPartFunc f X Y :=
  PARTFUN1.partFunc_of hf hd hr

private theorem dom_sub_of_partFunc {f X Y : TarskiSet.{u}} (h : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.dom f ⊆ X :=
  RELSET_1.relationOf_defined h.2

private theorem rng_sub_of_partFunc {f X Y : TarskiSet.{u}} (h : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.rng f ⊆ Y :=
  RELSET_1.relationOf_valued h.2

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-! ## FinSequence-membered `with_common_domain` and many-argument relations (`Def1`–`Def6`, `Th1`–`Th5`) -/

/-- Redefinition `A --> b` is a function from `A` to `B`. -/
theorem mapsTo_isFunctionOf {A B b : TarskiSet.{u}} (hB : B ≠ ∅) (hb : b ∈ B) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A b) A B := by
  refine ⟨partFunc_of_dom_rng (FUNCOP_1.mapsTo_isFunction A b)
    (by rw [(FUNCOP_1.th13 A b).1])
    (fun y hy => by rw [(TARSKI.def1 b y).mp ((FUNCOP_1.th13 A b).2 y hy)]; exact hb),
    ⟨fun _ => (FUNCOP_1.th13 A b).1, fun h => (hB h).elim⟩⟩

/-- `MARGREL1:def 1` — For a FinSequence-membered set `IT`, `with_common_domain`
    is equivalent to all member FinSequences having equal length. -/
theorem def1 {IT : TarskiSet.{u}} (hIT : FINSEQ_1.isFinSequenceMembered IT) :
    CARD_3.withCommonDomain IT ↔
      ∀ a b, FINSEQ_1.isFinSequence a → FINSEQ_1.isFinSequence b →
        a ∈ IT → b ∈ IT → FINSEQ_1.len a = FINSEQ_1.len b := by
  constructor
  · intro h a b ha hb haI hbI
    exact (FINSEQ_3.th29 ha hb).mpr (h a b ha.1 hb.1 haI hbI)
  · intro h f g _ _ hfI hgI
    have hf := hIT f hfI
    have hg := hIT g hgI
    exact (FINSEQ_3.th29 hf hg).mp (h f g hf hg hfI hgI)

/-- `MARGREL1:mode relation` — a FinSequence-membered `with_common_domain` set. -/
def isRelation (p : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceMembered p ∧ CARD_3.withCommonDomain p

theorem empty_isRelation : isRelation (∅ : TarskiSet.{u}) :=
  ⟨FINSEQ_1.empty_isFinSequenceMembered, fun _ _ _ _ hf => ((XBOOLE_0.empty_iff _).mp hf).elim⟩

/-- `MARGREL1:1` (`Th1`) — `X ⊆ p → X is relation`. -/
theorem th1 {X p : TarskiSet.{u}} (hp : isRelation p) (hsub : X ⊆ p) : isRelation X :=
  ⟨FINSEQ_1.subset_isFinSequenceMembered hp.1 hsub,
   fun f g hf hg hfX hgX => hp.2 f g hf hg (hsub f hfX) (hsub g hgX)⟩

/-- `MARGREL1:2` (`Th2`) — `{a} is relation` for any FinSequence `a`. -/
theorem th2 {a : TarskiSet.{u}} (ha : FINSEQ_1.isFinSequence a) :
    isRelation (TARSKI.singleton a) := by
  refine ⟨fun x hx => (TARSKI.def1 a x).mp hx ▸ ha, fun f g _ _ hf hg => ?_⟩
  rw [(TARSKI.def1 a f).mp hf, (TARSKI.def1 a g).mp hg]

/-- `MARGREL1:sch relexist` — Separation of a relation from a set `A` by a predicate `P`
    whose elements have equal length. -/
theorem sch_relexist (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hP : ∀ a b, FINSEQ_1.isFinSequence a → FINSEQ_1.isFinSequence b → P a → P b → FINSEQ_1.len a = FINSEQ_1.len b) :
    ∃ r, isRelation r ∧ ∀ a, FINSEQ_1.isFinSequence a → (a ∈ r ↔ a ∈ A ∧ P a) := by
  obtain ⟨r, hr⟩ := XBOOLE_0.sch_separation A (fun x => FINSEQ_1.isFinSequence x ∧ P x)
  have hfsm : FINSEQ_1.isFinSequenceMembered r := fun x hx => ((hr x).mp hx).2.1
  have hcd : CARD_3.withCommonDomain r := (def1 hfsm).mpr fun a b ha hb haR hbR =>
    hP a b ha hb ((hr a).mp haR).2.2 ((hr b).mp hbR).2.2
  exact ⟨r, ⟨hfsm, hcd⟩, fun a ha => ⟨fun h => ⟨((hr a).mp h).1, ((hr a).mp h).2.2⟩, fun ⟨hA, hPa⟩ => (hr a).mpr ⟨hA, ha, hPa⟩⟩⟩

/-- `MARGREL1:def 2` (extensionality for relations). -/
theorem def2 {p r : TarskiSet.{u}} (hp : isRelation p) (hr : isRelation r) :
    p = r ↔ ∀ a, FINSEQ_1.isFinSequence a → (a ∈ p ↔ a ∈ r) := by
  constructor
  · rintro rfl _ _; exact Iff.rfl
  · intro h
    exact eq_of_mem fun x =>
      ⟨fun hxp => (h x (hp.1 x hxp)).mp hxp, fun hxr => (h x (hr.1 x hxr)).mpr hxr⟩

/-- `MARGREL1:3` (`Th3`) — If no FinSequence belongs to relation `p`, then `p = ∅`. -/
theorem th3 {p : TarskiSet.{u}} (hp : isRelation p)
    (h : ∀ a, FINSEQ_1.isFinSequence a → a ∉ p) : p = ∅ :=
  (def2 hp empty_isRelation).mpr fun a ha =>
    ⟨fun hap => (h a ha hap).elim, fun hae => ((XBOOLE_0.empty_iff a).mp hae).elim⟩

/-- `MARGREL1:def 3` — `the_arity_of p` for a nonempty relation `p`. -/
noncomputable def theArityOf (p : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : ∃ a, a ∈ p then FINSEQ_1.len (Classical.choose h) else ∅

theorem def3_isNatural {p : TarskiSet.{u}} (hp : isRelation p) :
    ORDINAL1.isNatural (theArityOf p) := by
  unfold theArityOf
  by_cases h : ∃ a, a ∈ p
  · rw [dite_eq_left h]; exact FINSEQ_1.len_isNatural (hp.1 _ (Classical.choose_spec h))
  · rw [dite_eq_right h]; exact zero_isNatural

theorem def3 {p : TarskiSet.{u}} (hp : isRelation p) (hne : p ≠ ∅) :
    ∀ a, FINSEQ_1.isFinSequence a → a ∈ p → theArityOf p = FINSEQ_1.len a := by
  intro a ha hap
  unfold theArityOf
  have hex : ∃ x, x ∈ p := nonempty_ex hne
  rw [dite_eq_left hex]
  have hc := Classical.choose_spec hex
  exact (def1 hp.1).mp hp.2 _ a (hp.1 _ hc) ha hc hap

theorem def3_unique {p n : TarskiSet.{u}} (hp : isRelation p) (hne : p ≠ ∅)
    (hn : ∀ a, FINSEQ_1.isFinSequence a → a ∈ p → n = FINSEQ_1.len a) :
    n = theArityOf p := by
  obtain ⟨a, hap⟩ := nonempty_ex hne
  have ha := hp.1 a hap
  exact (hn a ha hap).trans (def3 hp hne a ha hap).symm

/-- `MARGREL1:def 4` — `relation_length of k`. -/
def isRelationLength (k p : TarskiSet.{u}) : Prop :=
  isRelation p ∧ ∀ a, FINSEQ_1.isFinSequence a → a ∈ p → FINSEQ_1.len a = k

/-- `MARGREL1:def 5` — `relation of X`. -/
def isRelationOf (X p : TarskiSet.{u}) : Prop :=
  isRelation p ∧ ∀ a, FINSEQ_1.isFinSequence a → a ∈ p → RELAT_1.rng a ⊆ X

/-- `MARGREL1:4` (`Th4`) — `∅ is relation of X`. -/
theorem th4 (X : TarskiSet.{u}) : isRelationOf X (∅ : TarskiSet.{u}) :=
  ⟨empty_isRelation, fun _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩

/-- `MARGREL1:5` (`Th5`) — `∅ is relation_length of k`. -/
theorem th5 (k : TarskiSet.{u}) : isRelationLength k (∅ : TarskiSet.{u}) :=
  ⟨empty_isRelation, fun _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩

/-- `MARGREL1:def 6` — `relation of X, k`. -/
def isRelationOfLen (X k p : TarskiSet.{u}) : Prop :=
  isRelationOf X p ∧ isRelationLength k p

/-! ## `relations_on D` and `empty_rel(D)` (`Def7`–`Def10`, `Th6`–`Th9`) -/

/-- `MARGREL1:def 7` — `relations_on D`: the set of all relations on `D`. -/
noncomputable def relationsOn (D : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (FINSEQ_1.finSeqs D)) (fun X =>
    ∀ a b, FINSEQ_1.isFinSequenceOf D a → FINSEQ_1.isFinSequenceOf D b →
      a ∈ X → b ∈ X → FINSEQ_1.len a = FINSEQ_1.len b))

theorem def7 (D X : TarskiSet.{u}) :
    X ∈ relationsOn D ↔
      X ⊆ FINSEQ_1.finSeqs D ∧
      ∀ a b, FINSEQ_1.isFinSequenceOf D a → FINSEQ_1.isFinSequenceOf D b →
        a ∈ X → b ∈ X → FINSEQ_1.len a = FINSEQ_1.len b := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool (FINSEQ_1.finSeqs D)) (fun X =>
    ∀ a b, FINSEQ_1.isFinSequenceOf D a → FINSEQ_1.isFinSequenceOf D b →
      a ∈ X → b ∈ X → FINSEQ_1.len a = FINSEQ_1.len b)) X
  rw [relationsOn, hspec, ZFMISC_1.def1]

theorem relationsOn_nonempty (D : TarskiSet.{u}) : relationsOn D ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ relationsOn D :=
    (def7 D ∅).mpr ⟨XBOOLE_1.th2, fun _ _ _ _ ha => ((XBOOLE_0.empty_iff _).mp ha).elim⟩
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

theorem relationsOn_mem_isRelation {D r : TarskiSet.{u}} (hr : r ∈ relationsOn D) :
    isRelation r := by
  have ⟨hsub, hlen⟩ := (def7 D r).mp hr
  have hfsm : FINSEQ_1.isFinSequenceMembered r :=
    FINSEQ_1.subset_isFinSequenceMembered (FINSEQ_1.finSeqs_isFinSequenceMembered D) hsub
  refine ⟨hfsm, (def1 hfsm).mpr fun a b _ _ ha hb => ?_⟩
  exact hlen a b ((FINSEQ_1.def11 D a).mp (hsub a ha)) ((FINSEQ_1.def11 D b).mp (hsub b hb)) ha hb

/-- `MARGREL1:6` (`Th6`) — `X ⊆ r → X ∈ relations_on D`. -/
theorem th6 {D X r : TarskiSet.{u}} (hr : r ∈ relationsOn D) (hsub : X ⊆ r) :
    X ∈ relationsOn D := by
  have ⟨hrsub, hrlen⟩ := (def7 D r).mp hr
  exact (def7 D X).mpr ⟨XBOOLE_1.th1 hsub hrsub,
    fun a b ha hb haX hbX => hrlen a b ha hb (hsub a haX) (hsub b hbX)⟩

/-- `MARGREL1:7` (`Th7`) — `{a} ∈ relations_on D` for any FinSequence `a` of `D`. -/
theorem th7 {D a : TarskiSet.{u}} (ha : FINSEQ_1.isFinSequenceOf D a) :
    TARSKI.singleton a ∈ relationsOn D := by
  refine (def7 D _).mpr ⟨fun x hx => (TARSKI.def1 a x).mp hx ▸ (FINSEQ_1.def11 D a).mpr ha, ?_⟩
  intro x y _ _ hx hy
  rw [(TARSKI.def1 a x).mp hx, (TARSKI.def1 a y).mp hy]

/-- `MARGREL1:8` (`Th8`) — `{<*x, y*>} ∈ relations_on D` for `x, y ∈ D`. -/
theorem th8 {D x y : TarskiSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    TARSKI.singleton (FINSEQ_1.pairSeq x y) ∈ relationsOn D := by
  refine th7 ⟨FINSEQ_1.pairSeq_isFinSequence x y, ?_⟩
  rw [FINSEQ_2.th127]
  intro z hz
  rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption

/-- `MARGREL1:def 8` — Extensionality for elements of `relations_on D`. -/
theorem def8 {D p r : TarskiSet.{u}} (hp : p ∈ relationsOn D) (hr : r ∈ relationsOn D) :
    p = r ↔ ∀ a, FINSEQ_1.isFinSequenceOf D a → (a ∈ p ↔ a ∈ r) := by
  have hpsub := ((def7 D p).mp hp).1
  have hrsub := ((def7 D r).mp hr).1
  constructor
  · rintro rfl _ _; exact Iff.rfl
  · intro h
    exact eq_of_mem fun x =>
      ⟨fun hxp => (h x ((FINSEQ_1.def11 D x).mp (hpsub x hxp))).mp hxp,
       fun hxr => (h x ((FINSEQ_1.def11 D x).mp (hrsub x hxr))).mpr hxr⟩

/-- `MARGREL1:sch relDexist` — Separation of a relation on `D` from a predicate on `FinSequence of D`. -/
theorem sch_relDexist (D : TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hP : ∀ a b, FINSEQ_1.isFinSequenceOf D a → FINSEQ_1.isFinSequenceOf D b → P a → P b → FINSEQ_1.len a = FINSEQ_1.len b) :
    ∃ r, r ∈ relationsOn D ∧ ∀ a, FINSEQ_1.isFinSequenceOf D a → (a ∈ r ↔ P a) := by
  obtain ⟨r, hr⟩ := XBOOLE_0.sch_separation (FINSEQ_1.finSeqs D) P
  have hr_mem : r ∈ relationsOn D :=
    (def7 D r).mpr ⟨fun x hx => ((hr x).mp hx).1,
      fun a b ha hb haR hbR => hP a b ha hb ((hr a).mp haR).2 ((hr b).mp hbR).2⟩
  exact ⟨r, hr_mem, fun a ha => ⟨fun h => ((hr a).mp h).2, fun hPa => (hr a).mpr ⟨(FINSEQ_1.def11 D a).mpr ha, hPa⟩⟩⟩

/-- `MARGREL1:def 9` — `empty_rel(D)`. -/
noncomputable def emptyRel (_D : TarskiSet.{u}) : TarskiSet.{u} :=
  (∅ : TarskiSet.{u})

theorem def9 (D : TarskiSet.{u}) :
    emptyRel D ∈ relationsOn D ∧ ∀ a, FINSEQ_1.isFinSequenceOf D a → a ∉ emptyRel D :=
  ⟨(def7 D ∅).mpr ⟨XBOOLE_1.th2, fun _ _ _ _ ha => ((XBOOLE_0.empty_iff _).mp ha).elim⟩,
   fun a _ ha => (XBOOLE_0.empty_iff a).mp ha⟩

/-- `MARGREL1:9` (`Th9`) — `empty_rel(D) = ∅`. -/
theorem th9 (D : TarskiSet.{u}) : emptyRel D = (∅ : TarskiSet.{u}) := rfl

/-- `MARGREL1:def 10` — `the_arity_of p` for `p ∈ relations_on D`, `p ≠ empty_rel(D)`. -/
theorem def10 {D p : TarskiSet.{u}} (hp : p ∈ relationsOn D) (hne : p ≠ emptyRel D) :
    ∀ a, FINSEQ_1.isFinSequenceOf D a → a ∈ p → theArityOf p = FINSEQ_1.len a :=
  fun a ha hap => def3 (relationsOn_mem_isRelation hp) hne a ha.1 hap

/-- `MARGREL1:sch relDexist2` — Separation of a `k`-ary relation on `D`. -/
theorem sch_relDexist2 (D k : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ r, r ∈ relationsOn D ∧ ∀ a, FINSEQ_1.isFinSequenceOf D a → FINSEQ_1.len a = k → (a ∈ r ↔ P a) := by
  obtain ⟨r, hr⟩ := XBOOLE_0.sch_separation (FINSEQ_1.finSeqs D) (fun x => FINSEQ_1.len x = k ∧ P x)
  have hr_mem : r ∈ relationsOn D :=
    (def7 D r).mpr ⟨fun x hx => ((hr x).mp hx).1,
      fun a b _ _ haR hbR => ((hr a).mp haR).2.1.trans ((hr b).mp hbR).2.1.symm⟩
  exact ⟨r, hr_mem, fun a ha hlen =>
    ⟨fun h => ((hr a).mp h).2.2, fun hPa => (hr a).mpr ⟨(FINSEQ_1.def11 D a).mpr ha, hlen, hPa⟩⟩⟩

/-! ## `BOOLEAN`, `ALL`, and Boolean-valued functions (`Def11`–`Def20`, `Th11`–`Th17`) -/

/-- `MARGREL1:def 11` — `BOOLEAN = {0, 1}`. -/
noncomputable def BOOLEAN : TarskiSet.{u} :=
  TARSKI.upair XBOOLEAN.FALSE XBOOLEAN.TRUE

theorem def11 : BOOLEAN = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one := rfl

theorem FALSE_mem_BOOLEAN : XBOOLEAN.FALSE ∈ BOOLEAN :=
  (TARSKI.def2 _ _ _).mpr (Or.inl rfl)

theorem TRUE_mem_BOOLEAN : XBOOLEAN.TRUE ∈ BOOLEAN :=
  (TARSKI.def2 _ _ _).mpr (Or.inr rfl)

theorem BOOLEAN_nonempty : BOOLEAN ≠ (∅ : TarskiSet.{u}) := fun h => by
  have hm := FALSE_mem_BOOLEAN
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-- `MARGREL1:def 12` — `x is boolean ↔ x ∈ BOOLEAN`. -/
theorem def12 (x : TarskiSet.{u}) : XBOOLEAN.isBoolean x ↔ x ∈ BOOLEAN :=
  (TARSKI.def2 XBOOLEAN.FALSE XBOOLEAN.TRUE x).symm

/-- `MARGREL1:def 13` — `'not' v = if v = FALSE then TRUE else FALSE`. -/
theorem def13 {v : TarskiSet.{u}} (hv : XBOOLEAN.isBoolean v) :
    XBOOLEAN.bnot v = @ite _ (v = XBOOLEAN.FALSE) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE := by
  rcases hv with rfl | rfl
  · rw [ite_eq_left rfl]; exact XBOOLEAN.bnot_FALSE
  · rw [ite_eq_right (show XBOOLEAN.TRUE ≠ XBOOLEAN.FALSE from one_ne_zero)]; exact XBOOLEAN.bnot_TRUE

/-- `MARGREL1:def 14` — `v '&' w = if v = TRUE ∧ w = TRUE then TRUE else FALSE`. -/
theorem def14 {v w : TarskiSet.{u}} (hv : XBOOLEAN.isBoolean v) (hw : XBOOLEAN.isBoolean w) :
    XBOOLEAN.band v w =
      @ite _ (v = XBOOLEAN.TRUE ∧ w = XBOOLEAN.TRUE) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · rw [ite_eq_right (fun h => one_ne_zero h.1.symm)]; exact XBOOLEAN.band_FALSE_FALSE
  · rw [ite_eq_right (fun h => one_ne_zero h.1.symm)]; exact XBOOLEAN.band_FALSE_TRUE
  · rw [ite_eq_right (fun h => one_ne_zero h.2.symm)]; exact XBOOLEAN.band_TRUE_FALSE
  · rw [ite_eq_left ⟨rfl, rfl⟩]; exact XBOOLEAN.band_TRUE_TRUE

theorem bnot_mem_BOOLEAN {v : TarskiSet.{u}} (hv : v ∈ BOOLEAN) :
    XBOOLEAN.bnot v ∈ BOOLEAN :=
  (def12 _).mp (XBOOLEAN.bnot_isBoolean ((def12 v).mpr hv))

theorem band_mem_BOOLEAN {v w : TarskiSet.{u}} (hv : v ∈ BOOLEAN) (hw : w ∈ BOOLEAN) :
    XBOOLEAN.band v w ∈ BOOLEAN :=
  (def12 _).mp (XBOOLEAN.band_isBoolean ((def12 v).mpr hv) ((def12 w).mpr hw))

-- Note: MARGREL1:10 is canceled in MML.

/-- `MARGREL1:11` (`Th11`) — `(v = FALSE ↔ 'not' v = TRUE) ∧ (v = TRUE ↔ 'not' v = FALSE)`. -/
theorem th11 {v : TarskiSet.{u}} (hv : v ∈ BOOLEAN) :
    (v = XBOOLEAN.FALSE ↔ XBOOLEAN.bnot v = XBOOLEAN.TRUE) ∧
    (v = XBOOLEAN.TRUE ↔ XBOOLEAN.bnot v = XBOOLEAN.FALSE) := by
  rcases (def12 v).mpr hv with rfl | rfl
  · rw [XBOOLEAN.bnot_FALSE]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => (one_ne_zero h.symm).elim, fun h => (one_ne_zero h).elim⟩⟩
  · rw [XBOOLEAN.bnot_TRUE]
    exact ⟨⟨fun h => (one_ne_zero h).elim, fun h => (one_ne_zero h.symm).elim⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- `MARGREL1:12` (`Th12`) — `(v '&' w = TRUE ↔ v = TRUE ∧ w = TRUE) ∧ (v '&' w = FALSE ↔ v = FALSE ∨ w = FALSE)`. -/
theorem th12 {v w : TarskiSet.{u}} (hv : v ∈ BOOLEAN) (hw : w ∈ BOOLEAN) :
    (XBOOLEAN.band v w = XBOOLEAN.TRUE ↔ v = XBOOLEAN.TRUE ∧ w = XBOOLEAN.TRUE) ∧
    (XBOOLEAN.band v w = XBOOLEAN.FALSE ↔ v = XBOOLEAN.FALSE ∨ w = XBOOLEAN.FALSE) := by
  have hvb := (def12 v).mpr hv
  have hwb := (def12 w).mpr hw
  rw [def14 hvb hwb]
  constructor
  · by_cases h : v = XBOOLEAN.TRUE ∧ w = XBOOLEAN.TRUE
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun heq => (one_ne_zero heq.symm).elim, fun h' => (h h').elim⟩
  · rcases hvb with rfl | rfl <;> rcases hwb with rfl | rfl
    · rw [ite_eq_right (fun h => one_ne_zero h.1.symm)]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · rw [ite_eq_right (fun h => one_ne_zero h.1.symm)]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · rw [ite_eq_right (fun h => one_ne_zero h.2.symm)]; exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · rw [ite_eq_left ⟨rfl, rfl⟩]; exact ⟨fun h => (one_ne_zero h).elim, fun h => by rcases h with h | h <;> exact (one_ne_zero h).elim⟩

/-- `MARGREL1:13` (`Th13`) — `FALSE '&' v = FALSE`. -/
theorem th13 {v : TarskiSet.{u}} (hv : v ∈ BOOLEAN) :
    XBOOLEAN.band XBOOLEAN.FALSE v = XBOOLEAN.FALSE := by
  rcases (def12 v).mpr hv with rfl | rfl
  · exact XBOOLEAN.band_FALSE_FALSE
  · exact XBOOLEAN.band_FALSE_TRUE

/-- `MARGREL1:14` (`Th14`) — `TRUE '&' v = v`. -/
theorem th14 {v : TarskiSet.{u}} (hv : v ∈ BOOLEAN) :
    XBOOLEAN.band XBOOLEAN.TRUE v = v := by
  rcases (def12 v).mpr hv with rfl | rfl
  · exact XBOOLEAN.band_TRUE_FALSE
  · exact XBOOLEAN.band_TRUE_TRUE

/-- `MARGREL1:15` (`Th15`) — `v '&' v = FALSE → v = FALSE`. -/
theorem th15 {v : TarskiSet.{u}} (hv : v ∈ BOOLEAN)
    (h : XBOOLEAN.band v v = XBOOLEAN.FALSE) : v = XBOOLEAN.FALSE := by
  rcases (th12 hv hv).2.mp h with h1 | h1 <;> exact h1

/-- `MARGREL1:16` (`Th16`) — `v '&' (w '&' u) = (v '&' w) '&' u`. -/
theorem th16 {v w u : TarskiSet.{u}} (hv : v ∈ BOOLEAN) (hw : w ∈ BOOLEAN) (hu : u ∈ BOOLEAN) :
    XBOOLEAN.band v (XBOOLEAN.band w u) = XBOOLEAN.band (XBOOLEAN.band v w) u := by
  rcases (def12 v).mpr hv with rfl | rfl <;>
  rcases (def12 w).mpr hw with rfl | rfl <;>
  rcases (def12 u).mpr hu with rfl | rfl <;>
  simp only [XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_FALSE_TRUE, XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_TRUE_TRUE]

/-- `MARGREL1:def 15` — `ALL(X) = TRUE` if `FALSE ∉ X`, else `FALSE`. -/
noncomputable def ALL (X : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if XBOOLEAN.FALSE ∉ X then XBOOLEAN.TRUE else XBOOLEAN.FALSE

theorem def15 (X : TarskiSet.{u}) :
    ALL X = @ite _ (XBOOLEAN.FALSE ∉ X) (Classical.propDecidable _) XBOOLEAN.TRUE XBOOLEAN.FALSE := rfl

theorem ALL_mem_BOOLEAN (X : TarskiSet.{u}) : ALL X ∈ BOOLEAN := by
  unfold ALL
  by_cases h : XBOOLEAN.FALSE ∉ X
  · rw [ite_eq_left h]; exact TRUE_mem_BOOLEAN
  · rw [ite_eq_right h]; exact FALSE_mem_BOOLEAN

/-- `MARGREL1:17` (`Th17`) — `(FALSE ∉ X ↔ ALL(X) = TRUE) ∧ (FALSE ∈ X ↔ ALL(X) = FALSE)`. -/
theorem th17 (X : TarskiSet.{u}) :
    (XBOOLEAN.FALSE ∉ X ↔ ALL X = XBOOLEAN.TRUE) ∧
    (XBOOLEAN.FALSE ∈ X ↔ ALL X = XBOOLEAN.FALSE) := by
  unfold ALL
  by_cases h : XBOOLEAN.FALSE ∉ X
  · rw [ite_eq_left h]
    exact ⟨⟨fun _ => rfl, fun _ => h⟩, ⟨fun hm => (h hm).elim, fun heq => (one_ne_zero heq).elim⟩⟩
  · rw [ite_eq_right h]
    have hm : XBOOLEAN.FALSE ∈ X := Classical.not_not.mp h
    exact ⟨⟨fun hn => (hn hm).elim, fun heq => (one_ne_zero heq.symm).elim⟩, ⟨fun _ => rfl, fun _ => hm⟩⟩

/-- `MARGREL1:def 16` — `f is boolean-valued`: `rng f ⊆ BOOLEAN`. -/
def isBooleanValued (f : TarskiSet.{u}) : Prop :=
  RELAT_1.rng f ⊆ BOOLEAN

/-- `MARGREL1:def 17` — Pointwise negation `'not' p` of a boolean-valued function `p`. -/
noncomputable def fnot (p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun x => XBOOLEAN.bnot (FUNCT_1.apply p x)))

theorem fnot_isFunction (p : TarskiSet.{u}) : FUNCT_1.isFunction (fnot p) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun x => XBOOLEAN.bnot (FUNCT_1.apply p x)))).1

theorem def17 (p : TarskiSet.{u}) :
    RELAT_1.dom (fnot p) = RELAT_1.dom p ∧
    ∀ x, x ∈ RELAT_1.dom p → FUNCT_1.apply (fnot p) x = XBOOLEAN.bnot (FUNCT_1.apply p x) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun x => XBOOLEAN.bnot (FUNCT_1.apply p x)))).2

theorem fnot_isBooleanValued {p : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hb : isBooleanValued p) :
    isBooleanValued (fnot p) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (fnot_isFunction p).2).mp hy
  have hxp : x ∈ RELAT_1.dom p := (def17 p).1 ▸ hx
  rw [(def17 p).2 x hxp]
  exact bnot_mem_BOOLEAN (hb _ ((FUNCT_1.def3 hp.2).mpr ⟨x, hxp, rfl⟩))

theorem fnot_involutive {p : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hb : isBooleanValued p) :
    fnot (fnot p) = p := by
  refine FUNCT_1.th2 (fnot_isFunction _) hp ((def17 _).1.trans (def17 p).1) fun x hx => ?_
  have hxp : x ∈ RELAT_1.dom p := ((def17 _).1.trans (def17 p).1) ▸ hx
  have hxnp : x ∈ RELAT_1.dom (fnot p) := (def17 p).1.symm ▸ hxp
  rw [(def17 (fnot p)).2 x hxnp, (def17 p).2 x hxp]
  have hpx : FUNCT_1.apply p x ∈ BOOLEAN := hb _ ((FUNCT_1.def3 hp.2).mpr ⟨x, hxp, rfl⟩)
  rcases (def12 _).mpr hpx with h | h
  · rw [h, XBOOLEAN.bnot_FALSE, XBOOLEAN.bnot_TRUE]
  · rw [h, XBOOLEAN.bnot_TRUE, XBOOLEAN.bnot_FALSE]

/-- `MARGREL1:def 18` — Pointwise conjunction `p '&' q` of boolean-valued functions. -/
noncomputable def fand (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom p ∩ RELAT_1.dom q)
    (fun x => XBOOLEAN.band (FUNCT_1.apply p x) (FUNCT_1.apply q x)))

theorem fand_isFunction (p q : TarskiSet.{u}) : FUNCT_1.isFunction (fand p q) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom p ∩ RELAT_1.dom q)
    (fun x => XBOOLEAN.band (FUNCT_1.apply p x) (FUNCT_1.apply q x)))).1

theorem def18 (p q : TarskiSet.{u}) :
    RELAT_1.dom (fand p q) = RELAT_1.dom p ∩ RELAT_1.dom q ∧
    ∀ x, x ∈ RELAT_1.dom (fand p q) →
      FUNCT_1.apply (fand p q) x = XBOOLEAN.band (FUNCT_1.apply p x) (FUNCT_1.apply q x) := by
  have h := (Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom p ∩ RELAT_1.dom q)
    (fun x => XBOOLEAN.band (FUNCT_1.apply p x) (FUNCT_1.apply q x)))).2
  exact ⟨h.1, fun x hx => h.2 x (h.1 ▸ hx)⟩

theorem fand_isBooleanValued {p q : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hq : FUNCT_1.isFunction q)
    (hbp : isBooleanValued p) (hbq : isBooleanValued q) :
    isBooleanValued (fand p q) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (fand_isFunction p q).2).mp hy
  rw [(def18 p q).2 x hx]
  have ⟨hxp, hxq⟩ := (XBOOLE_0.def4 _ _ x).mp ((def18 p q).1 ▸ hx)
  exact band_mem_BOOLEAN (hbp _ ((FUNCT_1.def3 hp.2).mpr ⟨x, hxp, rfl⟩))
                         (hbq _ ((FUNCT_1.def3 hq.2).mpr ⟨x, hxq, rfl⟩))

theorem fand_comm {p q : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hq : FUNCT_1.isFunction q)
    (hbp : isBooleanValued p) (hbq : isBooleanValued q) :
    fand p q = fand q p := by
  have hdom : RELAT_1.dom (fand p q) = RELAT_1.dom (fand q p) := by
    rw [(def18 p q).1, (def18 q p).1, XBOOLE_0.inter_comm]
  refine FUNCT_1.th2 (fand_isFunction p q) (fand_isFunction q p) hdom fun x hx => ?_
  rw [(def18 p q).2 x hx, (def18 q p).2 x (hdom ▸ hx)]
  have ⟨hxp, hxq⟩ := (XBOOLE_0.def4 _ _ x).mp ((def18 p q).1 ▸ hx)
  have hpB := (def12 _).mpr (hbp _ ((FUNCT_1.def3 hp.2).mpr ⟨x, hxp, rfl⟩))
  have hqB := (def12 _).mpr (hbq _ ((FUNCT_1.def3 hq.2).mpr ⟨x, hxq, rfl⟩))
  rcases hpB with hp0 | hp1
  · rcases hqB with hq0 | hq1
    · rw [hp0, hq0]
    · rw [hp0, hq1, XBOOLEAN.band_FALSE_TRUE, XBOOLEAN.band_TRUE_FALSE]
  · rcases hqB with hq0 | hq1
    · rw [hp1, hq0, XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_FALSE_TRUE]
    · rw [hp1, hq1]

theorem fand_idem {p : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hbp : isBooleanValued p) :
    fand p p = p := by
  have hdom : RELAT_1.dom (fand p p) = RELAT_1.dom p := by
    rw [(def18 p p).1, inter_self]
  refine FUNCT_1.th2 (fand_isFunction p p) hp hdom fun x hx => ?_
  rw [(def18 p p).2 x hx]
  have hxp : x ∈ RELAT_1.dom p := hdom ▸ hx
  rcases (def12 _).mpr (hbp _ ((FUNCT_1.def3 hp.2).mpr ⟨x, hxp, rfl⟩)) with h0 | h1
  · rw [h0, XBOOLEAN.band_FALSE_FALSE]
  · rw [h1, XBOOLEAN.band_TRUE_TRUE]

/-- `MARGREL1:def 19` — Redefinition of `'not' p` for `p : Function of A, BOOLEAN`. -/
theorem def19 {A p : TarskiSet.{u}} (hp : FUNCT_2.isFunctionOf p A BOOLEAN) :
    FUNCT_2.isFunctionOf (fnot p) A BOOLEAN ∧
    ∀ x, x ∈ A → FUNCT_1.apply (fnot p) x = XBOOLEAN.bnot (FUNCT_1.apply p x) := by
  have hdom : RELAT_1.dom p = A := hp.2.1 BOOLEAN_nonempty
  have hdn : RELAT_1.dom (fnot p) = A := (def17 p).1.trans hdom
  refine ⟨⟨partFunc_of_dom_rng (fnot_isFunction p) (by rw [hdn])
      (fnot_isBooleanValued hp.1.1 (rng_sub_of_partFunc hp.1)),
      ⟨fun _ => hdn, fun h => (BOOLEAN_nonempty h).elim⟩⟩,
    fun x hx => (def17 p).2 x (hdom.symm ▸ hx)⟩

/-- `MARGREL1:def 20` — Redefinition of `p '&' q` for `p, q : Function of A, BOOLEAN`. -/
theorem def20 {A p q : TarskiSet.{u}}
    (hp : FUNCT_2.isFunctionOf p A BOOLEAN) (hq : FUNCT_2.isFunctionOf q A BOOLEAN) :
    FUNCT_2.isFunctionOf (fand p q) A BOOLEAN ∧
    ∀ x, x ∈ A → FUNCT_1.apply (fand p q) x = XBOOLEAN.band (FUNCT_1.apply p x) (FUNCT_1.apply q x) := by
  have hdp : RELAT_1.dom p = A := hp.2.1 BOOLEAN_nonempty
  have hdq : RELAT_1.dom q = A := hq.2.1 BOOLEAN_nonempty
  have hdom : RELAT_1.dom (fand p q) = A := by rw [(def18 p q).1, hdp, hdq, inter_self]
  refine ⟨⟨partFunc_of_dom_rng (fand_isFunction p q) (by rw [hdom])
      (fand_isBooleanValued hp.1.1 hq.1.1 (rng_sub_of_partFunc hp.1) (rng_sub_of_partFunc hq.1)),
      ⟨fun _ => hdom, fun h => (BOOLEAN_nonempty h).elim⟩⟩,
    fun x hx => (def18 p q).2 x (hdom.symm ▸ hx)⟩

/-! ## Homogeneous & quasi-total partial functions, `PFuncFinSequence`, and `arity` (`Def21`–`Def26`, `Th18`–`Th22`) -/

/-- `MARGREL1:def 21` — `IT is homogeneous`: `dom IT is with_common_domain`. -/
def isHomogeneous (IT : TarskiSet.{u}) : Prop :=
  CARD_3.withCommonDomain (RELAT_1.dom IT)

/-- `MARGREL1:def 22` — `IT is quasi_total` (as a PartFunc of `A*`, `A`):
    if `x, y : FinSequence of A` have `len x = len y` and `x ∈ dom IT`, then `y ∈ dom IT`. -/
def isQuasiTotal (A IT : TarskiSet.{u}) : Prop :=
  ∀ x y, FINSEQ_1.isFinSequenceOf A x → FINSEQ_1.isFinSequenceOf A y →
    FINSEQ_1.len x = FINSEQ_1.len y → x ∈ RELAT_1.dom IT → y ∈ RELAT_1.dom IT

/-- `MARGREL1:18` (`Th18`) — `<*>A .--> a` is a homogeneous, quasi-total, nonempty `PartFunc of A*, A`. -/
theorem th18 {A a : TarskiSet.{u}} (ha : a ∈ A) :
    let f := FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a
    PARTFUN1.isPartFunc f (FINSEQ_1.finSeqs A) A ∧
    isHomogeneous f ∧ isQuasiTotal A f ∧ f ≠ ∅ := by
  intro f
  have hdom : RELAT_1.dom f = TARSKI.singleton (∅ : TarskiSet.{u}) := (FUNCOP_1.th13 _ _).1
  have hrng : RELAT_1.rng f ⊆ TARSKI.singleton a := (FUNCOP_1.th13 _ _).2
  have hpf : PARTFUN1.isPartFunc f (FINSEQ_1.finSeqs A) A :=
    partFunc_of_dom_rng (FUNCOP_1.dotArrow_isFunction _ _)
      (fun x hx => by
        rw [hdom] at hx; rw [(TARSKI.def1 _ x).mp hx]
        exact (FINSEQ_1.def11 A ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩)
      (fun y hy => by rw [(TARSKI.def1 a y).mp (hrng y hy)]; exact ha)
  have hhom : isHomogeneous f := by
    intro g1 g2 _ _ hg1 hg2
    rw [hdom] at hg1 hg2
    rw [(TARSKI.def1 _ g1).mp hg1, (TARSKI.def1 _ g2).mp hg2]
  have hqt : isQuasiTotal A f := by
    intro x y hx hy hlen hxdom
    rw [hdom] at hxdom ⊢
    have hx0 : x = ∅ := (TARSKI.def1 _ x).mp hxdom
    have hly : FINSEQ_1.len y = ∅ := hlen.symm.trans (hx0 ▸ FINSEQ_1.len_empty)
    have hy0 : y = ∅ := by
      have hd : RELAT_1.dom y = ∅ := ((FINSEQ_3.th29 hy.1 FINSEQ_1.empty_isFinSequence).mp (hly.trans FINSEQ_1.len_empty.symm)).trans RELAT_1.th38.1
      exact RELAT_1.th41 hy.1.1.1 (Or.inl hd)
    exact (TARSKI.def1 _ y).mpr hy0
  have hne : f ≠ ∅ := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f := hdom ▸ (TARSKI.def1 _ _).mpr rfl
    rw [h0, RELAT_1.th38.1] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  exact ⟨hpf, hhom, hqt, hne⟩

/-- `MARGREL1:19` (`Th19`) — `<*>A .--> a ∈ PFuncs(A*, A)`. -/
theorem th19 {A a : TarskiSet.{u}} (ha : a ∈ A) :
    FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A := by
  have hpf := (th18 ha).1
  exact (PARTFUN1.def3 (FINSEQ_1.finSeqs A) A _).mpr ⟨_, hpf.1, rfl, dom_sub_of_partFunc hpf, rng_sub_of_partFunc hpf⟩

/-- `MARGREL1:mode PFuncFinSequence of A` — `FinSequence of PFuncs(A*, A)`. -/
def isPFuncFinSequence (A s : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A) s

/-- `MARGREL1:def 23` — `IT is homogeneous` (for a `PFuncFinSequence of A`). -/
def isHomogeneousPFS (IT : TarskiSet.{u}) : Prop :=
  ∀ n h, n ∈ RELAT_1.dom IT → h = FUNCT_1.apply IT n → isHomogeneous h

/-- `MARGREL1:def 24` — `IT is quasi_total` (for a `PFuncFinSequence of A`). -/
def isQuasiTotalPFS (A IT : TarskiSet.{u}) : Prop :=
  ∀ n h, n ∈ RELAT_1.dom IT → h = FUNCT_1.apply IT n → isQuasiTotal A h

/-- `MARGREL1:20` (`Th20`) — For `x = <*>A .--> a`, `<*x*>` is homogeneous, quasi-total, and non-empty-valued. -/
theorem th20 {A a x : TarskiSet.{u}} (ha : a ∈ A) (hx : x = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a) :
    isPFuncFinSequence A (FINSEQ_1.singletonSeq x) ∧
    isHomogeneousPFS (FINSEQ_1.singletonSeq x) ∧
    isQuasiTotalPFS A (FINSEQ_1.singletonSeq x) ∧
    ∀ n, n ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) → FUNCT_1.apply (FINSEQ_1.singletonSeq x) n ≠ ∅ := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h18 := th18 ha
  have hxmem : x ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A := hx ▸ th19 ha
  have hpfs : isPFuncFinSequence A (FINSEQ_1.singletonSeq x) := by
    refine ⟨hs, ?_⟩
    rw [((FINSEQ_1.th38 hs).mp rfl).2]
    intro y hy; rw [(TARSKI.def1 x y).mp hy]; exact hxmem
  have hdom_eq : RELAT_1.dom (FINSEQ_1.singletonSeq x) = TARSKI.singleton FUNCT_3.one := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]
  have hval : ∀ n, n ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) → FUNCT_1.apply (FINSEQ_1.singletonSeq x) n = x := by
    intro n hn; rw [hdom_eq] at hn; rw [(TARSKI.def1 _ n).mp hn, ((FINSEQ_1.th40 hs).mp rfl).2]
  exact ⟨hpfs,
    fun n h hn heq => by rw [heq, hval n hn, hx]; exact h18.2.1,
    fun n h hn heq => by rw [heq, hval n hn, hx]; exact h18.2.2.1,
    fun n hn => by rw [hval n hn, hx]; exact h18.2.2.2⟩

/-- `MARGREL1:def 25` — `arity(f)` for a homogeneous relation `f`. -/
noncomputable def arity (f : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : ∃ x, FINSEQ_1.isFinSequence x ∧ x ∈ RELAT_1.dom f then
    FINSEQ_1.len (Classical.choose h)
  else ∅

theorem def25_isNatural (f : TarskiSet.{u}) : ORDINAL1.isNatural (arity f) := by
  unfold arity
  by_cases h : ∃ x, FINSEQ_1.isFinSequence x ∧ x ∈ RELAT_1.dom f
  · rw [dite_eq_left h]; exact FINSEQ_1.len_isNatural (Classical.choose_spec h).1
  · rw [dite_eq_right h]; exact zero_isNatural

theorem def25 {f : TarskiSet.{u}} (hf : isHomogeneous f) :
    ((∃ x, FINSEQ_1.isFinSequence x ∧ x ∈ RELAT_1.dom f) →
      ∀ x, FINSEQ_1.isFinSequence x → x ∈ RELAT_1.dom f → arity f = FINSEQ_1.len x) ∧
    (¬(∃ x, FINSEQ_1.isFinSequence x ∧ x ∈ RELAT_1.dom f) → arity f = ∅) := by
  constructor
  · intro hex x hx hxdom
    unfold arity
    rw [dite_eq_left hex]
    have hc := Classical.choose_spec hex
    exact (FINSEQ_3.th29 hc.1 hx).mpr (hf _ x hc.1.1 hx.1 hc.2 hxdom)
  · intro hnex
    unfold arity
    rw [dite_eq_right hnex]

/-- `MARGREL1:21` (`Th21`) — For `D1 ⊆ D`, `n-tuples_on D ∩ n-tuples_on D1 = n-tuples_on D1`. -/
theorem th21 {n D D1 : TarskiSet.{u}} (hsub : D1 ⊆ D) :
    FINSEQ_2.tuplesOn n D ∩ FINSEQ_2.tuplesOn n D1 = FINSEQ_2.tuplesOn n D1 := by
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def4, FINSEQ_2.mem_tuplesOn_iff, FINSEQ_2.mem_tuplesOn_iff]
  exact ⟨fun h => h.2, fun ⟨⟨hx, hxr⟩, hlen⟩ => ⟨⟨⟨hx, XBOOLE_1.th1 hxr hsub⟩, hlen⟩, ⟨⟨hx, hxr⟩, hlen⟩⟩⟩

/-- `MARGREL1:22` (`Th22`) — For a homogeneous, quasi-total, nonempty `PartFunc of D*, D`,
    `dom h = (arity(h))-tuples_on D`. -/
theorem th22 {D h : TarskiSet.{u}}
    (hpf : PARTFUN1.isPartFunc h (FINSEQ_1.finSeqs D) D)
    (hhom : isHomogeneous h) (hqt : isQuasiTotal D h) (hne : h ≠ ∅) :
    RELAT_1.dom h = FINSEQ_2.tuplesOn (arity h) D := by
  have hdom_ne : RELAT_1.dom h ≠ ∅ := fun h0 => hne (RELAT_1.th41 hpf.1.1 (Or.inl h0))
  obtain ⟨x0, hx0dom⟩ := nonempty_ex hdom_ne
  have hx0 : FINSEQ_1.isFinSequenceOf D x0 := (FINSEQ_1.def11 D x0).mp (dom_sub_of_partFunc hpf x0 hx0dom)
  have hex : ∃ x, FINSEQ_1.isFinSequence x ∧ x ∈ RELAT_1.dom h := ⟨x0, hx0.1, hx0dom⟩
  have har : arity h = FINSEQ_1.len x0 := (def25 hhom).1 hex x0 hx0.1 hx0dom
  apply eq_of_mem; intro y
  rw [FINSEQ_2.mem_tuplesOn_iff]
  constructor
  · intro hydom
    have hy : FINSEQ_1.isFinSequenceOf D y := (FINSEQ_1.def11 D y).mp (dom_sub_of_partFunc hpf y hydom)
    exact ⟨hy, ((def25 hhom).1 hex y hy.1 hydom).symm⟩
  · rintro ⟨hy, hylen⟩
    exact hqt x0 y hx0 hy (har.symm.trans hylen.symm) hx0dom

/-- `MARGREL1:def 26` — `PFuncsDomHQN of D`: a nonempty set whose elements are
    homogeneous, quasi-total, nonempty `PartFunc of D*, D`. -/
def isPFuncsDomHQN (D P : TarskiSet.{u}) : Prop :=
  P ≠ ∅ ∧ ∀ x, x ∈ P →
    PARTFUN1.isPartFunc x (FINSEQ_1.finSeqs D) D ∧
    isHomogeneous x ∧ isQuasiTotal D x ∧ x ≠ ∅

theorem def26_exists {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    ∃ P, isPFuncsDomHQN D P := by
  obtain ⟨a, ha⟩ := nonempty_ex hD
  refine ⟨TARSKI.singleton (FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a), ?_, fun x hx => ?_⟩
  · intro h0
    have hm : FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a ∈ TARSKI.singleton (FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) a) :=
      (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  · rw [(TARSKI.def1 _ x).mp hx]; exact th18 ha

end MARGREL1
