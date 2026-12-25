module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.STRUCT_0
public import MizarCCL.LATTICES

/-!
# REAL_LAT — The Lattice of Real Numbers and the Lattice of Real Functions

Faithful translation of Mizar MML `REAL_LAT`. Defines `minreal`, `maxreal`,
`Real_Lattice`, `maxfuncreal`, `minfuncreal`, and `RealFunc_Lattice`,
proves that `Real_Lattice` and `RealFunc_Lattice A` are distributive lattices
(`D_Lattice`), and proves all 28 theorems (`th1`–`th28`).
-/

@[expose] public section

namespace REAL_LAT

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp zero_isReal

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_mem_REAL)

private theorem mem_REAL_isExtReal {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal ((XREAL_0.def1 x).mpr hx)

private theorem min_mem_REAL {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    XXREAL_0.min x y ∈ NUMBERS.REAL := by
  rcases XXREAL_0.th15 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

private theorem max_mem_REAL {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    XXREAL_0.max x y ∈ NUMBERS.REAL := by
  rcases XXREAL_0.th16 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

private theorem mem_Funcs_iff {A f : TarskiSet.{u}} :
    f ∈ FUNCT_2.Funcs A NUMBERS.REAL ↔ FUNCT_2.isFunctionOf f A NUMBERS.REAL := by
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨g, hfn, rfl, hdom, hrng⟩
    have hrel : RELSET_1.isRelationOf f A NUMBERS.REAL := by
      intro z hz
      rcases hfn.1 z hz with ⟨x, y, rfl⟩
      have hx : x ∈ A := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
      have hy : y ∈ NUMBERS.REAL := hrng y ((RELAT_1.rng_iff f y).mpr ⟨x, hz⟩)
      exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩
  · intro hf
    exact ⟨f, hf.1.1, rfl, hf.2.1 REAL_ne_empty, FUNCT_2.functionOf_rng_sub hf⟩

private theorem Funcs_ne_empty (A : TarskiSet.{u}) :
    FUNCT_2.Funcs A NUMBERS.REAL ≠ ∅ := by
  intro h
  have hf : FUNCOP_1.mapsTo A (∅ : TarskiSet.{u}) ∈ FUNCT_2.Funcs A NUMBERS.REAL :=
    mem_Funcs_iff.mpr (FUNCOP_1.th45 A NUMBERS.REAL ∅ zero_mem_REAL)
  rw [h] at hf
  exact (XBOOLE_0.empty_iff _).mp hf

private theorem comm_assoc_perms {S : TarskiSet.{u}} (op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hclosed : ∀ a b, a ∈ S → b ∈ S → op a b ∈ S)
    (hcomm : ∀ a b, a ∈ S → b ∈ S → op a b = op b a)
    (hassoc : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → op (op a b) c = op a (op b c))
    {p q r : TarskiSet.{u}} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    op p (op q r) = op (op q r) p ∧
    op p (op q r) = op (op p q) r ∧
    op p (op q r) = op (op q p) r ∧
    op p (op q r) = op (op r p) q ∧
    op p (op q r) = op (op r q) p ∧
    op p (op q r) = op (op p r) q := by
  have h1 : op p (op q r) = op (op q r) p := hcomm p (op q r) hp (hclosed q r hq hr)
  have h2 : op p (op q r) = op (op p q) r := (hassoc p q r hp hq hr).symm
  have h3 : op p (op q r) = op (op q p) r := by rw [h2, hcomm p q hp hq]
  have h5 : op p (op q r) = op (op r q) p := by rw [h1, hcomm q r hq hr]
  have h6 : op p (op q r) = op (op p r) q := by
    rw [hcomm q r hq hr, ← hassoc p r q hp hr hq]
  have h4 : op p (op q r) = op (op r p) q := by rw [h6, hcomm p r hp hr]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

-- ============================================================================
-- Section 1: minreal, maxreal, Real_Lattice (Def1–Def3, Th1–Th7)
-- ============================================================================

/-- Mizar `REAL_LAT:def 1`: `minreal.(x, y) = min(x, y)`. -/
noncomputable def minreal : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.min (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem minreal_isBinOp : BINOP_1.isBinOp (minreal : TarskiSet.{u}) NUMBERS.REAL := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.min (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hrel : RELSET_1.isRelationOf minreal
      (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hy : y = XXREAL_0.min a b := by
      have h1 := hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
      rw [h1, happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, min_mem_REAL ha hb⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩

theorem def1 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (minreal : TarskiSet.{u}) x y = XXREAL_0.min x y := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.min (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  change FUNCT_1.apply minreal (TARSKI.pair x y) = XXREAL_0.min x y
  unfold minreal
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `REAL_LAT:def 2`: `maxreal.(x, y) = max(x, y)`. -/
noncomputable def maxreal : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.max (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem maxreal_isBinOp : BINOP_1.isBinOp (maxreal : TarskiSet.{u}) NUMBERS.REAL := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.max (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hrel : RELSET_1.isRelationOf maxreal
      (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hy : y = XXREAL_0.max a b := by
      have h1 := hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
      rw [h1, happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, max_mem_REAL ha hb⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩

theorem def2 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) x y = XXREAL_0.max x y := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => XXREAL_0.max (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  change FUNCT_1.apply maxreal (TARSKI.pair x y) = XXREAL_0.max x y
  unfold maxreal
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `REAL_LAT:def 3`: `Real_Lattice = LattStr(# REAL, maxreal, minreal #)`. -/
noncomputable def Real_Lattice : LATTICES.LattStr.{u} where
  carrier := NUMBERS.REAL
  L_join := maxreal
  hJoin := maxreal_isBinOp
  L_meet := minreal
  hMeet := minreal_isBinOp

/-- Mizar `REAL_LAT:1`: `maxreal.(p, q) = maxreal.(q, p)`. -/
theorem th1 {p q : TarskiSet.{u}} (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p q = BINOP_1.apply2 maxreal q p := by
  rw [def2 hp hq, def2 hq hp]
  exact XXREAL_0.max_comm (mem_REAL_isExtReal hp) (mem_REAL_isExtReal hq)

/-- Mizar `REAL_LAT:2`: `minreal.(p, q) = minreal.(q, p)`. -/
theorem th2 {p q : TarskiSet.{u}} (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p q = BINOP_1.apply2 minreal q p := by
  rw [def1 hp hq, def1 hq hp]
  exact XXREAL_0.min_comm (mem_REAL_isExtReal hp) (mem_REAL_isExtReal hq)

/-- Mizar `REAL_LAT:3`: associativity and permutations of `maxreal`. -/
theorem th3 {p q r : TarskiSet.{u}}
    (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) (hr : r ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal q r) p ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal p q) r ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal q p) r ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal r p) q ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal r q) p ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) p (BINOP_1.apply2 maxreal q r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 maxreal p r) q :=
  comm_assoc_perms (BINOP_1.apply2 maxreal)
    (fun _ _ ha hb => by rw [def2 ha hb]; exact max_mem_REAL ha hb)
    (fun _ _ ha hb => th1 ha hb)
    (fun _ _ _ ha hb hc => by
      rw [def2 ha hb, def2 (max_mem_REAL ha hb) hc, def2 hb hc, def2 ha (max_mem_REAL hb hc)]
      exact XXREAL_0.th34 (mem_REAL_isExtReal ha) (mem_REAL_isExtReal hb) (mem_REAL_isExtReal hc))
    hp hq hr

/-- Mizar `REAL_LAT:4`: associativity and permutations of `minreal`. -/
theorem th4 {p q r : TarskiSet.{u}}
    (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) (hr : r ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal q r) p ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal p q) r ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal q p) r ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal r p) q ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal r q) p ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) p (BINOP_1.apply2 minreal q r) =
      BINOP_1.apply2 minreal (BINOP_1.apply2 minreal p r) q :=
  comm_assoc_perms (BINOP_1.apply2 minreal)
    (fun _ _ ha hb => by rw [def1 ha hb]; exact min_mem_REAL ha hb)
    (fun _ _ ha hb => th2 ha hb)
    (fun _ _ _ ha hb hc => by
      rw [def1 ha hb, def1 (min_mem_REAL ha hb) hc, def1 hb hc, def1 ha (min_mem_REAL hb hc)]
      exact XXREAL_0.th33 (mem_REAL_isExtReal ha) (mem_REAL_isExtReal hb) (mem_REAL_isExtReal hc))
    hp hq hr

/-- Mizar `REAL_LAT:5`: meet-absorption laws for `maxreal` and `minreal`. -/
theorem th5 {p q : TarskiSet.{u}} (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) (BINOP_1.apply2 minreal p q) q = q ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) q (BINOP_1.apply2 minreal p q) = q ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) q (BINOP_1.apply2 minreal q p) = q ∧
    BINOP_1.apply2 (maxreal : TarskiSet.{u}) (BINOP_1.apply2 minreal q p) q = q := by
  have h1 : BINOP_1.apply2 (maxreal : TarskiSet.{u}) (BINOP_1.apply2 minreal p q) q = q := by
    rw [def1 hp hq, def2 (min_mem_REAL hp hq) hq]
    exact XXREAL_0.th36 (mem_REAL_isExtReal hp) (mem_REAL_isExtReal hq)
  have hm : BINOP_1.apply2 (minreal : TarskiSet.{u}) p q ∈ NUMBERS.REAL := by
    rw [def1 hp hq]; exact min_mem_REAL hp hq
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [th1 hq hm]; exact h1
  · rw [th2 hq hp, th1 hq hm]; exact h1
  · rw [th2 hq hp]; exact h1

/-- Mizar `REAL_LAT:6`: join-absorption laws for `minreal` and `maxreal`. -/
theorem th6 {p q : TarskiSet.{u}} (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (minreal : TarskiSet.{u}) q (BINOP_1.apply2 maxreal q p) = q ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) (BINOP_1.apply2 maxreal p q) q = q ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) q (BINOP_1.apply2 maxreal p q) = q ∧
    BINOP_1.apply2 (minreal : TarskiSet.{u}) (BINOP_1.apply2 maxreal q p) q = q := by
  have h2 : BINOP_1.apply2 (minreal : TarskiSet.{u}) (BINOP_1.apply2 maxreal p q) q = q := by
    rw [def2 hp hq, def1 (max_mem_REAL hp hq) hq]
    exact XXREAL_0.th35 (mem_REAL_isExtReal hp) (mem_REAL_isExtReal hq)
  have hm : BINOP_1.apply2 (maxreal : TarskiSet.{u}) p q ∈ NUMBERS.REAL := by
    rw [def2 hp hq]; exact max_mem_REAL hp hq
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [th1 hq hp, th2 hq hm]; exact h2
  · rw [th2 hq hm]; exact h2
  · rw [th1 hq hp]; exact h2

/-- Mizar `REAL_LAT:7`: distributivity `minreal.(q, maxreal.(p, r)) = maxreal.(minreal.(q, p), minreal.(q, r))`. -/
theorem th7 {p q r : TarskiSet.{u}}
    (hp : p ∈ NUMBERS.REAL) (hq : q ∈ NUMBERS.REAL) (hr : r ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (minreal : TarskiSet.{u}) q (BINOP_1.apply2 maxreal p r) =
      BINOP_1.apply2 maxreal (BINOP_1.apply2 minreal q p) (BINOP_1.apply2 minreal q r) := by
  rw [def2 hp hr, def1 hq (max_mem_REAL hp hr), def1 hq hp, def1 hq hr,
      def2 (min_mem_REAL hq hp) (min_mem_REAL hq hr)]
  exact XXREAL_0.th38 (mem_REAL_isExtReal hq) (mem_REAL_isExtReal hp) (mem_REAL_isExtReal hr)

/-- Registration: `Real_Lattice` is a distributive lattice (`D_Lattice`). -/
theorem Real_Lattice_isDistributiveLattice :
    LATTICES.isLattice (Real_Lattice : LATTICES.LattStr.{u}) ∧
    LATTICES.isDistributive (Real_Lattice : LATTICES.LattStr.{u}) := by
  refine ⟨⟨fun h => REAL_ne_empty h,
    ⟨fun _ _ ha hb => th1 ha hb,
     fun _ _ _ ha hb hc => (th3 ha hb hc).2.1,
     fun _ _ ha hb => (th5 ha hb).1,
     fun _ _ ha hb => th2 ha hb,
     fun _ _ _ ha hb hc => (th4 ha hb hc).2.1,
     fun _ _ ha hb => (th6 hb ha).1⟩⟩,
    fun _ _ _ ha hb hc => th7 hb ha hc⟩

-- ============================================================================
-- Section 2: maxfuncreal, minfuncreal, RealFunc_Lattice (Def4–Def6, Th8–Th28)
-- ============================================================================

private theorem applied_mem_Funcs {A F f g : TarskiSet.{u}} (_hAne : A ≠ ∅)
    (hF : BINOP_1.isBinOp F NUMBERS.REAL)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    FUNCOP_1.applied F f g ∈ FUNCT_2.Funcs A NUMBERS.REAL :=
  mem_Funcs_iff.mpr (FUNCOP_1.th36 REAL_ne_empty hF
    (mem_Funcs_iff.mp hf) (mem_Funcs_iff.mp hg))

/-- Mizar `REAL_LAT:def 4`: `maxfuncreal(A).(f, g) = maxreal.:(f, g)`. -/
noncomputable def maxfuncreal (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied maxreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem maxfuncreal_isBinOp {A : TarskiSet.{u}} (hAne : A ≠ ∅) :
    BINOP_1.isBinOp (maxfuncreal A) (FUNCT_2.Funcs A NUMBERS.REAL) := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied maxreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hrel : RELSET_1.isRelationOf (maxfuncreal A)
      (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
      (FUNCT_2.Funcs A NUMBERS.REAL) := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL) := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
    have hy : y = FUNCOP_1.applied maxreal f g := by
      have h1 := hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
      rw [h1, happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, applied_mem_Funcs hAne maxreal_isBinOp hf hg⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h (Funcs_ne_empty A)⟩

theorem def4 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) f g = FUNCOP_1.applied maxreal f g := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied maxreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  change FUNCT_1.apply (maxfuncreal A) (TARSKI.pair f g) = FUNCOP_1.applied maxreal f g
  unfold maxfuncreal
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hf, hg⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `REAL_LAT:def 5`: `minfuncreal(A).(f, g) = minreal.:(f, g)`. -/
noncomputable def minfuncreal (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied minreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem minfuncreal_isBinOp {A : TarskiSet.{u}} (hAne : A ≠ ∅) :
    BINOP_1.isBinOp (minfuncreal A) (FUNCT_2.Funcs A NUMBERS.REAL) := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied minreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hrel : RELSET_1.isRelationOf (minfuncreal A)
      (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
      (FUNCT_2.Funcs A NUMBERS.REAL) := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL) := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
    have hy : y = FUNCOP_1.applied minreal f g := by
      have h1 := hfn.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
      rw [h1, happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, applied_mem_Funcs hAne minreal_isBinOp hf hg⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h (Funcs_ne_empty A)⟩

theorem def5 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f g = FUNCOP_1.applied minreal f g := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A NUMBERS.REAL) (FUNCT_2.Funcs A NUMBERS.REAL))
    (fun p => FUNCOP_1.applied minreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  change FUNCT_1.apply (minfuncreal A) (TARSKI.pair f g) = FUNCOP_1.applied minreal f g
  unfold minfuncreal
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hf, hg⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

private theorem maxfuncreal_apply {A f g x : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hx : x ∈ A) :
    FUNCT_1.apply (BINOP_1.apply2 (maxfuncreal A) f g) x =
      BINOP_1.apply2 maxreal (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  rw [def4 hf hg]
  exact FUNCOP_1.th37 REAL_ne_empty hAne maxreal_isBinOp
    (mem_Funcs_iff.mp hf) (mem_Funcs_iff.mp hg) hx

private theorem minfuncreal_apply {A f g x : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hx : x ∈ A) :
    FUNCT_1.apply (BINOP_1.apply2 (minfuncreal A) f g) x =
      BINOP_1.apply2 minreal (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  rw [def5 hf hg]
  exact FUNCOP_1.th37 REAL_ne_empty hAne minreal_isBinOp
    (mem_Funcs_iff.mp hf) (mem_Funcs_iff.mp hg) hx

private theorem funcs_ext {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hpt : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g := by
  have hf' := mem_Funcs_iff.mp hf
  have hg' := mem_Funcs_iff.mp hg
  exact FUNCT_1.th2 hf'.1.1 hg'.1.1
    ((hf'.2.1 REAL_ne_empty).trans (hg'.2.1 REAL_ne_empty).symm)
    (fun x hx => hpt x (hf'.2.1 REAL_ne_empty ▸ hx))

private theorem funcs_val_mem {A f x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ NUMBERS.REAL :=
  FUNCT_2.th5 (mem_Funcs_iff.mp hf) REAL_ne_empty hx

private theorem maxfuncreal_mem {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) f g ∈ FUNCT_2.Funcs A NUMBERS.REAL := by
  rw [def4 hf hg]; exact applied_mem_Funcs hAne maxreal_isBinOp hf hg

private theorem minfuncreal_mem {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f g ∈ FUNCT_2.Funcs A NUMBERS.REAL := by
  rw [def5 hf hg]; exact applied_mem_Funcs hAne minreal_isBinOp hf hg

/-- Mizar `REAL_LAT:8`: `(maxfuncreal A).(f, g) = (maxfuncreal A).(g, f)`. -/
theorem th8 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) f g = BINOP_1.apply2 (maxfuncreal A) g f :=
  funcs_ext (maxfuncreal_mem hAne hf hg) (maxfuncreal_mem hAne hg hf) fun x hx => by
    rw [maxfuncreal_apply hAne hf hg hx, maxfuncreal_apply hAne hg hf hx]
    exact th1 (funcs_val_mem hf hx) (funcs_val_mem hg hx)

/-- Mizar `REAL_LAT:9`: `(minfuncreal A).(f, g) = (minfuncreal A).(g, f)`. -/
theorem th9 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f g = BINOP_1.apply2 (minfuncreal A) g f :=
  funcs_ext (minfuncreal_mem hAne hf hg) (minfuncreal_mem hAne hg hf) fun x hx => by
    rw [minfuncreal_apply hAne hf hg hx, minfuncreal_apply hAne hg hf hx]
    exact th2 (funcs_val_mem hf hx) (funcs_val_mem hg hx)

/-- Mizar `REAL_LAT:10`: associativity of `maxfuncreal A`. -/
theorem th10 {A f g h : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) f g) h =
      BINOP_1.apply2 (maxfuncreal A) f (BINOP_1.apply2 (maxfuncreal A) g h) :=
  funcs_ext (maxfuncreal_mem hAne (maxfuncreal_mem hAne hf hg) hh)
    (maxfuncreal_mem hAne hf (maxfuncreal_mem hAne hg hh)) fun x hx => by
    rw [maxfuncreal_apply hAne (maxfuncreal_mem hAne hf hg) hh hx,
        maxfuncreal_apply hAne hf hg hx,
        maxfuncreal_apply hAne hf (maxfuncreal_mem hAne hg hh) hx,
        maxfuncreal_apply hAne hg hh hx]
    exact (th3 (funcs_val_mem hf hx) (funcs_val_mem hg hx) (funcs_val_mem hh hx)).2.1.symm

/-- Mizar `REAL_LAT:11`: associativity of `minfuncreal A`. -/
theorem th11 {A f g h : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) f g) h =
      BINOP_1.apply2 (minfuncreal A) f (BINOP_1.apply2 (minfuncreal A) g h) :=
  funcs_ext (minfuncreal_mem hAne (minfuncreal_mem hAne hf hg) hh)
    (minfuncreal_mem hAne hf (minfuncreal_mem hAne hg hh)) fun x hx => by
    rw [minfuncreal_apply hAne (minfuncreal_mem hAne hf hg) hh hx,
        minfuncreal_apply hAne hf hg hx,
        minfuncreal_apply hAne hf (minfuncreal_mem hAne hg hh) hx,
        minfuncreal_apply hAne hg hh hx]
    exact (th4 (funcs_val_mem hf hx) (funcs_val_mem hg hx) (funcs_val_mem hh hx)).2.1.symm

/-- Mizar `REAL_LAT:12`: `(maxfuncreal A).(f, (minfuncreal A).(f, g)) = f`. -/
theorem th12 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) f (BINOP_1.apply2 (minfuncreal A) f g) = f :=
  funcs_ext (maxfuncreal_mem hAne hf (minfuncreal_mem hAne hf hg)) hf fun x hx => by
    rw [maxfuncreal_apply hAne hf (minfuncreal_mem hAne hf hg) hx,
        minfuncreal_apply hAne hf hg hx]
    exact (th5 (funcs_val_mem hg hx) (funcs_val_mem hf hx)).2.2.1

/-- Mizar `REAL_LAT:13`: `(maxfuncreal A).((minfuncreal A).(f, g), f) = f`. -/
theorem th13 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (minfuncreal A) f g) f = f := by
  rw [th8 hAne (minfuncreal_mem hAne hf hg) hf]
  exact th12 hAne hf hg

/-- Mizar `REAL_LAT:14`: `(maxfuncreal A).((minfuncreal A).(g, f), f) = f`. -/
theorem th14 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (minfuncreal A) g f) f = f := by
  rw [th9 hAne hg hf]
  exact th13 hAne hf hg

/-- Mizar `REAL_LAT:15`: `(maxfuncreal A).(f, (minfuncreal A).(g, f)) = f`. -/
theorem th15 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (maxfuncreal A) f (BINOP_1.apply2 (minfuncreal A) g f) = f := by
  rw [th9 hAne hg hf]
  exact th12 hAne hf hg

/-- Mizar `REAL_LAT:16`: `(minfuncreal A).(f, (maxfuncreal A).(f, g)) = f`. -/
theorem th16 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f (BINOP_1.apply2 (maxfuncreal A) f g) = f :=
  funcs_ext (minfuncreal_mem hAne hf (maxfuncreal_mem hAne hf hg)) hf fun x hx => by
    rw [minfuncreal_apply hAne hf (maxfuncreal_mem hAne hf hg) hx,
        maxfuncreal_apply hAne hf hg hx]
    exact (th6 (funcs_val_mem hg hx) (funcs_val_mem hf hx)).1

/-- Mizar `REAL_LAT:17`: `(minfuncreal A).(f, (maxfuncreal A).(g, f)) = f`. -/
theorem th17 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f (BINOP_1.apply2 (maxfuncreal A) g f) = f := by
  rw [th8 hAne hg hf]
  exact th16 hAne hf hg

/-- Mizar `REAL_LAT:18`: `(minfuncreal A).((maxfuncreal A).(g, f), f) = f`. -/
theorem th18 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (maxfuncreal A) g f) f = f := by
  rw [th9 hAne (maxfuncreal_mem hAne hg hf) hf]
  exact th17 hAne hf hg

/-- Mizar `REAL_LAT:19`: `(minfuncreal A).((maxfuncreal A).(f, g), f) = f`. -/
theorem th19 {A f g : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (maxfuncreal A) f g) f = f := by
  rw [th8 hAne hf hg]
  exact th18 hAne hf hg

/-- Mizar `REAL_LAT:20`: distributivity of `minfuncreal A` over `maxfuncreal A`. -/
theorem th20 {A f g h : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (minfuncreal A) f (BINOP_1.apply2 (maxfuncreal A) g h) =
      BINOP_1.apply2 (maxfuncreal A)
        (BINOP_1.apply2 (minfuncreal A) f g) (BINOP_1.apply2 (minfuncreal A) f h) :=
  funcs_ext (minfuncreal_mem hAne hf (maxfuncreal_mem hAne hg hh))
    (maxfuncreal_mem hAne (minfuncreal_mem hAne hf hg) (minfuncreal_mem hAne hf hh)) fun x hx => by
    rw [minfuncreal_apply hAne hf (maxfuncreal_mem hAne hg hh) hx,
        maxfuncreal_apply hAne hg hh hx,
        maxfuncreal_apply hAne (minfuncreal_mem hAne hf hg) (minfuncreal_mem hAne hf hh) hx,
        minfuncreal_apply hAne hf hg hx,
        minfuncreal_apply hAne hf hh hx]
    exact th7 (funcs_val_mem hg hx) (funcs_val_mem hf hx) (funcs_val_mem hh hx)

/-- Mizar `REAL_LAT:def 6`: `RealFunc_Lattice A = LattStr(# Funcs(A, REAL), maxfuncreal A, minfuncreal A #)`. -/
noncomputable def RealFunc_Lattice {A : TarskiSet.{u}} (hAne : A ≠ ∅) : LATTICES.LattStr.{u} where
  carrier := FUNCT_2.Funcs A NUMBERS.REAL
  L_join := maxfuncreal A
  hJoin := maxfuncreal_isBinOp hAne
  L_meet := minfuncreal A
  hMeet := minfuncreal_isBinOp hAne

/-- Registration: `RealFunc_Lattice A` is a lattice. -/
theorem RealFunc_Lattice_isLattice {A : TarskiSet.{u}} (hAne : A ≠ ∅) :
    LATTICES.isLattice (RealFunc_Lattice hAne) :=
  ⟨fun h => Funcs_ne_empty A h,
   ⟨fun _ _ hf hg => th8 hAne hf hg,
    fun _ _ _ hf hg hh => (th10 hAne hf hg hh).symm,
    fun _ _ hf hg => th14 hAne hg hf,
    fun _ _ hf hg => th9 hAne hf hg,
    fun _ _ _ hf hg hh => (th11 hAne hf hg hh).symm,
    fun _ _ hf hg => th16 hAne hf hg⟩⟩

/-- Mizar `REAL_LAT:21`: commutativity of `maxfuncreal A` on elements of `RealFunc_Lattice A`. -/
theorem th21 {A p q : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier) (hq : q ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (maxfuncreal A) p q = BINOP_1.apply2 (maxfuncreal A) q p :=
  th8 hAne hp hq

/-- Mizar `REAL_LAT:22`: commutativity of `minfuncreal A` on elements of `RealFunc_Lattice A`. -/
theorem th22 {A p q : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier) (hq : q ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (minfuncreal A) p q = BINOP_1.apply2 (minfuncreal A) q p :=
  th9 hAne hp hq

/-- Mizar `REAL_LAT:23`: associativity and permutations of `maxfuncreal A`. -/
theorem th23 {A p q r : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier)
    (hq : q ∈ (RealFunc_Lattice hAne).carrier)
    (hr : r ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) q r) p ∧
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) p q) r ∧
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) q p) r ∧
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) r p) q ∧
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) r q) p ∧
    BINOP_1.apply2 (maxfuncreal A) p (BINOP_1.apply2 (maxfuncreal A) q r) =
      BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (maxfuncreal A) p r) q :=
  comm_assoc_perms (BINOP_1.apply2 (maxfuncreal A))
    (fun _ _ ha hb => maxfuncreal_mem hAne ha hb)
    (fun _ _ ha hb => th8 hAne ha hb)
    (fun _ _ _ ha hb hc => th10 hAne ha hb hc)
    hp hq hr

/-- Mizar `REAL_LAT:24`: associativity and permutations of `minfuncreal A`. -/
theorem th24 {A p q r : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier)
    (hq : q ∈ (RealFunc_Lattice hAne).carrier)
    (hr : r ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) q r) p ∧
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) p q) r ∧
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) q p) r ∧
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) r p) q ∧
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) r q) p ∧
    BINOP_1.apply2 (minfuncreal A) p (BINOP_1.apply2 (minfuncreal A) q r) =
      BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (minfuncreal A) p r) q :=
  comm_assoc_perms (BINOP_1.apply2 (minfuncreal A))
    (fun _ _ ha hb => minfuncreal_mem hAne ha hb)
    (fun _ _ ha hb => th9 hAne ha hb)
    (fun _ _ _ ha hb hc => th11 hAne ha hb hc)
    hp hq hr

/-- Mizar `REAL_LAT:25`: meet-absorption laws for `maxfuncreal A` and `minfuncreal A`. -/
theorem th25 {A p q : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier) (hq : q ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (minfuncreal A) p q) q = q ∧
    BINOP_1.apply2 (maxfuncreal A) q (BINOP_1.apply2 (minfuncreal A) p q) = q ∧
    BINOP_1.apply2 (maxfuncreal A) q (BINOP_1.apply2 (minfuncreal A) q p) = q ∧
    BINOP_1.apply2 (maxfuncreal A) (BINOP_1.apply2 (minfuncreal A) q p) q = q :=
  ⟨th14 hAne hq hp, th15 hAne hq hp, th12 hAne hq hp, th13 hAne hq hp⟩

/-- Mizar `REAL_LAT:26`: join-absorption laws for `minfuncreal A` and `maxfuncreal A`. -/
theorem th26 {A p q : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier) (hq : q ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (minfuncreal A) q (BINOP_1.apply2 (maxfuncreal A) q p) = q ∧
    BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (maxfuncreal A) p q) q = q ∧
    BINOP_1.apply2 (minfuncreal A) q (BINOP_1.apply2 (maxfuncreal A) p q) = q ∧
    BINOP_1.apply2 (minfuncreal A) (BINOP_1.apply2 (maxfuncreal A) q p) q = q :=
  ⟨th16 hAne hq hp, th18 hAne hq hp, th17 hAne hq hp, th19 hAne hq hp⟩

/-- Mizar `REAL_LAT:27`: distributivity on `RealFunc_Lattice A`. -/
theorem th27 {A p q r : TarskiSet.{u}} (hAne : A ≠ ∅)
    (hp : p ∈ (RealFunc_Lattice hAne).carrier)
    (hq : q ∈ (RealFunc_Lattice hAne).carrier)
    (hr : r ∈ (RealFunc_Lattice hAne).carrier) :
    BINOP_1.apply2 (minfuncreal A) q (BINOP_1.apply2 (maxfuncreal A) p r) =
      BINOP_1.apply2 (maxfuncreal A)
        (BINOP_1.apply2 (minfuncreal A) q p) (BINOP_1.apply2 (minfuncreal A) q r) :=
  th20 hAne hq hp hr

/-- Mizar `REAL_LAT:28`: `RealFunc_Lattice A` is a distributive lattice (`D_Lattice`). -/
theorem th28 {A : TarskiSet.{u}} (hAne : A ≠ ∅) :
    LATTICES.isLattice (RealFunc_Lattice hAne) ∧
    LATTICES.isDistributive (RealFunc_Lattice hAne) :=
  ⟨RealFunc_Lattice_isLattice hAne, fun _ _ _ ha hb hc => th20 hAne ha hb hc⟩

end REAL_LAT
