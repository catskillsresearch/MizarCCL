module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.TOPS_3
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_4
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_6
public import MizarCCL.YELLOW_8

@[expose] public section

/-!
# WAYBEL12 — On the Baire Category Theorem

Standalone Lean 4 translation of `vendor/mml/waybel12.miz` (Artur Korniłowicz, 1997).

Covers all 44 theorems (`th1`–`th44`), all 6 definitions (`def1`–`def6`: closed set
complement characterization, dense subset-family, `isGeneratorSet`, `isDenseElem`,
`isDenseSubset`, Baire space redefinition), `lm1`–`lm4`, and all cluster registrations,
culminating in the Baire Category Theorem for sober locally-compact topological spaces (`th44`).
-/

namespace WAYBEL12

open TARSKI XBOOLE_0 XBOOLE_1 ORDERS_2

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y

/-! ## Internal Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem set_eq {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

noncomputable def ofNat : Nat → TarskiSet.{u}
  | 0 => (∅ : TarskiSet.{u})
  | n + 1 => ORDINAL1.succ (ofNat n)

private theorem ofNat_isOrdinal : ∀ n : Nat, ORDINAL1.isOrdinal (ofNat.{u} n)
  | 0 => ORDINAL1.empty_isOrdinal
  | n + 1 => ORDINAL1.th17 (ofNat_isOrdinal n)

private theorem ofNat_mem_omega : ∀ n : Nat, ofNat.{u} n ∈ (ORDINAL1.omega : TarskiSet.{u})
  | 0 => ORDINAL1.def11.2.1
  | n + 1 => ORDINAL1.succ_isNatural (ofNat_mem_omega n)

private theorem mem_ofNat_exists : ∀ (n : Nat) (z : TarskiSet.{u}), z ∈ ofNat.{u} n → ∃ k : Nat, z = ofNat.{u} k
  | 0, z, hz => False.elim (not_mem_empty z hz)
  | n + 1, z, hz => by
    rcases (ORDINAL1.th8 z (ofNat n)).mp hz with h | heq
    · exact mem_ofNat_exists n z h
    · exact ⟨n, heq⟩

private theorem mem_omega_exists_ofNat {x : TarskiSet.{u}}
    (hx : x ∈ (ORDINAL1.omega : TarskiSet.{u})) : ∃ n : Nat, x = ofNat.{u} n := by
  let S := AXIOMS.sep (ORDINAL1.omega : TarskiSet.{u}) (fun y => ∃ n : Nat, y = ofNat.{u} n)
  have h0 : (∅ : TarskiSet.{u}) ∈ S :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ORDINAL1.def11.2.1, 0, rfl⟩
  have hord : ORDINAL1.isOrdinal S := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
      intro z hz
      obtain ⟨k, rfl⟩ := mem_ofNat_exists n z hz
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨ofNat_mem_omega k, k, rfl⟩
    · intro a b ha hb
      obtain ⟨_, m, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp ha
      obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hb
      exact ORDINAL1.th14 (ofNat_isOrdinal m) (ofNat_isOrdinal n)
  have hlim : ORDINAL1.isLimitOrdinal S := by
    refine (ORDINAL1.th28 hord).mpr fun y hy => ?_
    obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨ofNat_mem_omega (n + 1), n + 1, rfl⟩
  exact ((AXIOMS.sep_iff _ _ _).mp (ORDINAL1.def11.2.2.2 S hord h0 hlim x hx)).2

private theorem ofNat_inj {m n : Nat} (h : ofNat.{u} m = ofNat.{u} n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      have hk : ofNat.{u} k ∈ ofNat.{u} (k + 1) := ORDINAL1.th6 (ofNat k)
      rw [← h] at hk
      exact False.elim (not_mem_empty _ hk)
  | succ m ih =>
    cases n with
    | zero =>
      have hm : ofNat.{u} m ∈ ofNat.{u} (m + 1) := ORDINAL1.th6 (ofNat m)
      rw [h] at hm
      exact False.elim (not_mem_empty _ hm)
    | succ k => exact congrArg Nat.succ (ih (ORDINAL1.th7 h))

private theorem le_trans {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {x y z : TarskiSet.{u}} (_hx : x ∈ L.carrier) (_hy : y ∈ L.carrier) (_hz : z ∈ L.carrier)
    (hxy : x ≤[L] y) (hyz : y ≤[L] z) : x ≤[L] z :=
  ORDERS_2.th3 ht hxy hyz

private theorem le_antisymm {L : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (_hx : x ∈ L.carrier) (_hy : y ∈ L.carrier)
    (hxy : x ≤[L] y) (hyx : y ≤[L] x) : x = y :=
  ORDERS_2.th2 ha hxy hyx

private theorem bottom_mem {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

private theorem top_mem {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Top L ∈ L.carrier :=
  (YELLOW_0.def10 (YELLOW_0.th43 hub ha).1).1

private theorem meet_mem {L : ORDERS_2.RelStr.{u}} (hI : LATTICE3.withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y ∈ L.carrier :=
  (LATTICE3.posetMeet_spec hI hx hy).1

private theorem join_mem {L : ORDERS_2.RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y ∈ L.carrier :=
  (LATTICE3.posetJoin_spec hS hx hy).1

/-- Finite prefix `{ f(k) | k ≤ n }` for a sequence `f : Nat → TarskiSet`. -/
noncomputable def prefixSet (X : TarskiSet.{u}) (f : Nat → TarskiSet.{u}) : Nat → TarskiSet.{u}
  | 0 => TARSKI.singleton (f 0)
  | n + 1 => prefixSet X f n ∪ TARSKI.singleton (f (n + 1))

private theorem mem_prefixSet_iff {X : TarskiSet.{u}} {f : Nat → TarskiSet.{u}} {n : Nat} {y : TarskiSet.{u}} :
    y ∈ prefixSet X f n ↔ ∃ k : Nat, k ≤ n ∧ y = f k := by
  induction n with
  | zero =>
    rw [prefixSet, singleton_iff]
    exact ⟨fun h => ⟨0, Nat.le_refl 0, h⟩, fun ⟨k, hk, heq⟩ => Nat.le_zero.mp hk ▸ heq⟩
  | succ n ih =>
    rw [prefixSet, XBOOLE_0.def3, ih, singleton_iff]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · exact ⟨n + 1, Nat.le_refl _, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨k, Nat.lt_succ_iff.mp hlt, rfl⟩

private theorem prefixSet_isFinite (X : TarskiSet.{u}) (f : Nat → TarskiSet.{u}) :
    ∀ n : Nat, FINSET_1.isFinite (prefixSet X f n)
  | 0 => FINSET_1.singleton_isFinite (f 0)
  | n + 1 => FINSET_1.union_isFinite (prefixSet_isFinite X f n) (FINSET_1.singleton_isFinite (f (n + 1)))

private theorem prefixSet_nonempty (X : TarskiSet.{u}) (f : Nat → TarskiSet.{u}) (n : Nat) :
    prefixSet X f n ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  not_mem_empty (f 0) (h0 ▸ mem_prefixSet_iff.mpr ⟨0, Nat.zero_le n, rfl⟩)

private theorem prefixSet_sub {X : TarskiSet.{u}} {f : Nat → TarskiSet.{u}}
    (hf : ∀ k, f k ∈ X) (n : Nat) : prefixSet X f n ⊆ X := by
  intro y hy
  obtain ⟨k, _, rfl⟩ := mem_prefixSet_iff.mp hy
  exact hf k

private theorem prefixSet_mono {X : TarskiSet.{u}} {f : Nat → TarskiSet.{u}} {m n : Nat}
    (hmn : m ≤ n) : prefixSet X f m ⊆ prefixSet X f n := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_prefixSet_iff.mp hy
  exact mem_prefixSet_iff.mpr ⟨k, Nat.le_trans hk hmn, rfl⟩

/-! ## Preliminaries (Lm1, Def1–Def2, Th1–Th26) -/

/-- WAYBEL12:Lm1: `{ f.k | k ≤ n }` is a non-empty finite subset of `L`. -/
theorem lm1 {L : ORDERS_2.RelStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f ORDINAL1.omega L.carrier)
    {n : Nat} :
    let A := AXIOMS.sep L.carrier (fun y => ∃ k : Nat, k ≤ n ∧ y = FUNCT_1.apply f (ofNat k))
    A ⊆ L.carrier ∧ A ≠ (∅ : TarskiSet.{u}) ∧ FINSET_1.isFinite A := by
  intro A
  have hfn : ∀ k : Nat, FUNCT_1.apply f (ofNat k) ∈ L.carrier :=
    fun k => FUNCT_2.th5 hf hne (ofNat_mem_omega k)
  have hEq : A = prefixSet L.carrier (fun k => FUNCT_1.apply f (ofNat k)) n := by
    apply set_eq; intro y
    rw [AXIOMS.sep_iff, mem_prefixSet_iff]
    exact ⟨fun h => h.2, fun ⟨k, hk, heq⟩ => ⟨heq ▸ hfn k, k, hk, heq⟩⟩
  rw [hEq]
  exact ⟨prefixSet_sub hfn n, prefixSet_nonempty _ _ n, prefixSet_isFinite _ _ n⟩

/-- WAYBEL12:def 1 (redefinition): a subset `P` of `T` is closed iff `P'` is open. -/
theorem def1 {T : PRE_TOPC.TopStruct.{u}} {P : TarskiSet.{u}} (_hP : P ⊆ T.carrier) :
    PRE_TOPC.isClosed T P ↔ PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier P) :=
  Iff.rfl

/-- WAYBEL12:def 2: a subset-family `F` of `T` is dense iff every `X ∈ F` is dense. -/
def isDenseFamily (T : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ T.carrier → X ∈ F → TOPS_1.isDense T X

/-- WAYBEL12:1 (Th1): `card X ⊆ card Y ∧ Y is countable → X is countable`. -/
theorem th1 {X Y : TarskiSet.{u}} (hcard : CARD_1.card X ⊆ CARD_1.card Y)
    (hY : CARD_3.isCountable Y) : CARD_3.isCountable X :=
  XBOOLE_1.th1 hcard hY

/-- WAYBEL12:2 (unlabeled): every denumerable set is equipotent to `omega`. -/
theorem th2 {A : TarskiSet.{u}} (hA : CARD_3.isDenumerable A) :
    TARSKI.are_equipotent (ORDINAL1.omega : TarskiSet.{u}) A :=
  WELLORD2.th15
    (hA.symm ▸ WELLORD2.are_equipotent_refl (CARD_1.card A))
    (WELLORD2.are_equipotent_symm (CARD_1.def2 A))

/-- WAYBEL12:3 (unlabeled): `A is_finer_than B → downarrow A ⊆ downarrow B`. -/
theorem th3 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {A B : TarskiSet.{u}} (hAB : YELLOW_4.isFinerThan L A B) :
    WAYBEL_0.downarrow L A ⊆ WAYBEL_0.downarrow L B := by
  intro x hx
  have hxL := WAYBEL_0.downarrow_sub L A x hx
  obtain ⟨a, haL, hxa, haA⟩ := (WAYBEL_0.def15 hxL).mp hx
  obtain ⟨b, hbL, hbB, hab⟩ := hAB a haL haA
  exact (WAYBEL_0.def15 hxL).mpr ⟨b, hbL, le_trans ht hxL haL hbL hxa hab, hbB⟩

/-- WAYBEL12:4 (Th4): `A is_coarser_than B → uparrow A ⊆ uparrow B`. -/
theorem th4 {L : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {A B : TarskiSet.{u}} (hAB : YELLOW_4.isCoarserThan L A B) :
    WAYBEL_0.uparrow L A ⊆ WAYBEL_0.uparrow L B := by
  intro x hx
  have hxL := WAYBEL_0.uparrow_sub L A x hx
  obtain ⟨a, haL, hax, haA⟩ := (WAYBEL_0.def16 hxL).mp hx
  obtain ⟨b, hbL, hbB, hba⟩ := hAB a haL haA
  exact (WAYBEL_0.def16 hxL).mpr ⟨b, hbL, le_trans ht hbL haL hxL hba hax, hbB⟩

/-- WAYBEL12:5 (unlabeled): in a poset, a non-empty finite filtered subset `D` with `ex_inf_of D, L`
    satisfies `inf D ∈ D`. -/
theorem th5 {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L) {D : TarskiSet.{u}}
    (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) (hDfin : FINSET_1.isFinite D)
    (hDfilt : WAYBEL_0.isFiltered L D) (hex : YELLOW_0.exInfOf D L) :
    YELLOW_0.inf D L ∈ D := by
  -- Every non-empty finite subset of a filtered set has a lower bound in D.
  have hlb : ∀ Y, FINSET_1.isFinite Y → Y ⊆ D → Y ≠ (∅ : TarskiSet.{u}) →
      ∃ z, z ∈ D ∧ ∀ y, y ∈ Y → z ≤[L] y := by
    intro Y hYf
    refine FINSET_1.sch_Finite (A := Y)
      (fun Z => Z ⊆ D → Z ≠ (∅ : TarskiSet.{u}) → ∃ z, z ∈ D ∧ ∀ y, y ∈ Z → z ≤[L] y)
      hYf (fun _ h0 => False.elim (h0 rfl)) ?_
    intro x Z hxY hZY ih hZD _
    have hxD : x ∈ D := hZD x ((XBOOLE_0.def3 Z _ x).mpr (Or.inr (singleton_iff.mpr rfl)))
    by_cases hZ0 : Z = (∅ : TarskiSet.{u})
    · refine ⟨x, hxD, fun y hy => ?_⟩
      rw [hZ0] at hy
      rcases (XBOOLE_0.def3 _ _ y).mp hy with h | h
      · exact False.elim (not_mem_empty y h)
      · rw [singleton_iff.mp h]; exact hP.1 _ (hDsub x hxD)
    · have hZD' : Z ⊆ D := fun w hw => hZD w ((XBOOLE_0.def3 Z _ w).mpr (Or.inl hw))
      obtain ⟨z0, hz0D, hz0le⟩ := ih hZD' hZ0
      obtain ⟨z, hzL, hzD, hzz0, hzx⟩ := hDfilt z0 x (hDsub z0 hz0D) (hDsub x hxD) hz0D hxD
      refine ⟨z, hzD, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 Z _ y).mp hy with hyZ | hyx
      · exact le_trans hP.2.1 hzL (hDsub z0 hz0D) (hDsub y (hZD' y hyZ)) hzz0 (hz0le y hyZ)
      · rw [singleton_iff.mp hyx]; exact hzx
  obtain ⟨z, hzD, hzle⟩ := hlb D hDfin (fun _ h => h) hDne
  have hinf := YELLOW_0.def10 hex
  have h1 : YELLOW_0.inf D L ≤[L] z := hinf.2.1 z (hDsub z hzD) hzD
  have h2 : z ≤[L] YELLOW_0.inf D L := hinf.2.2.1 z (hDsub z hzD) (fun y hyL hyD => hzle y hyD)
  have heq : YELLOW_0.inf D L = z := le_antisymm hP.2.2 hinf.1 (hDsub z hzD) h1 h2
  exact heq ▸ hzD

/-- WAYBEL12:6 (unlabeled): in a lower-bounded antisymmetric non-empty RelStr,
    `Bottom L ∈ X` for every non-empty lower subset `X`. -/
theorem th6 {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hXlo : WAYBEL_0.isLower L X) :
    YELLOW_0.Bottom L ∈ X := by
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  have hbotMem := bottom_mem hlb ha
  have hbotLe : YELLOW_0.Bottom L ≤[L] x := YELLOW_0.th44 hlb ha (hXsub x hxX)
  exact hXlo x (YELLOW_0.Bottom L) (hXsub x hxX) hbotMem hxX hbotLe

/-- WAYBEL12:7 (unlabeled): `Bottom L ∈ downarrow X` for non-empty `X`. -/
theorem th7 {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.Bottom L ∈ WAYBEL_0.downarrow L X := by
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  exact (WAYBEL_0.def15 (bottom_mem hlb ha)).mpr
    ⟨x, hXsub x hxX, YELLOW_0.th44 hlb ha (hXsub x hxX), hxX⟩

/-- WAYBEL12:8 (Th8): in an upper-bounded antisymmetric non-empty RelStr,
    `Top L ∈ X` for every non-empty upper subset `X`. -/
theorem th8 {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hXup : WAYBEL_0.isUpper L X) :
    YELLOW_0.Top L ∈ X := by
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  have htopMem := top_mem hub ha
  have htopLe : x ≤[L] YELLOW_0.Top L := YELLOW_0.th45 hub ha (hXsub x hxX)
  exact hXup x (YELLOW_0.Top L) (hXsub x hxX) htopMem hxX htopLe

/-- WAYBEL12:9 (Th9): `Top L ∈ uparrow X` for non-empty `X`. -/
theorem th9 {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.Top L ∈ WAYBEL_0.uparrow L X := by
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  exact (WAYBEL_0.def16 (top_mem hub ha)).mpr
    ⟨x, hXsub x hxX, YELLOW_0.th45 hub ha (hXsub x hxX), hxX⟩

/-- WAYBEL12:10 (Th10): `X "/\" {Bottom L} ⊆ {Bottom L}`. -/
theorem th10 {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (hI : LATTICE3.withInfima L) (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    YELLOW_4.subsetMeet L X (TARSKI.singleton (YELLOW_0.Bottom L)) ⊆
      TARSKI.singleton (YELLOW_0.Bottom L) := by
  intro q hq
  obtain ⟨x, y, hxL, _, _, hy, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp hq
  rw [singleton_iff.mp hy]
  have hbotMem := bottom_mem hlb ha
  have hle1 : LATTICE3.posetMeet L x (YELLOW_0.Bottom L) ≤[L] YELLOW_0.Bottom L :=
    ((YELLOW_0.th23 ha hI hxL hbotMem (meet_mem hI hxL hbotMem)).mp rfl).2.1
  have hle2 : YELLOW_0.Bottom L ≤[L] LATTICE3.posetMeet L x (YELLOW_0.Bottom L) :=
    YELLOW_0.th44 hlb ha (meet_mem hI hxL hbotMem)
  exact singleton_iff.mpr (le_antisymm ha (meet_mem hI hxL hbotMem) hbotMem hle1 hle2)

/-- WAYBEL12:11 (unlabeled): for non-empty `X ⊆ L`, `X "/\" {Bottom L} = {Bottom L}`. -/
theorem th11 {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (hI : LATTICE3.withInfima L) (ha : ORDERS_2.isAntisymmetric L)
    {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    YELLOW_4.subsetMeet L X (TARSKI.singleton (YELLOW_0.Bottom L)) =
      TARSKI.singleton (YELLOW_0.Bottom L) := by
  refine subset_antisymm (th10 hlb hI ha X) fun q hq => ?_
  rw [singleton_iff.mp hq]
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  have hxL := hXsub x hxX
  have hbotMem := bottom_mem hlb ha
  have hmMem := meet_mem hI hxL hbotMem
  have heq : LATTICE3.posetMeet L x (YELLOW_0.Bottom L) = YELLOW_0.Bottom L :=
    le_antisymm ha hmMem hbotMem
      ((YELLOW_0.th23 ha hI hxL hbotMem hmMem).mp rfl).2.1
      (YELLOW_0.th44 hlb ha hmMem)
  exact (YELLOW_4.mem_subsetMeet_iff hI).mpr
    ⟨x, YELLOW_0.Bottom L, hxL, hbotMem, hxX, singleton_iff.mpr rfl, heq.symm⟩

/-- WAYBEL12:12 (Th12): `X "\/" {Top L} ⊆ {Top L}`. -/
theorem th12 {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (hS : LATTICE3.withSuprema L) (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    YELLOW_4.subsetJoin L X (TARSKI.singleton (YELLOW_0.Top L)) ⊆
      TARSKI.singleton (YELLOW_0.Top L) := by
  intro q hq
  obtain ⟨x, y, hxL, _, _, hy, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hS).mp hq
  rw [singleton_iff.mp hy]
  have htopMem := top_mem hub ha
  have hjMem := join_mem hS hxL htopMem
  have hle1 : YELLOW_0.Top L ≤[L] LATTICE3.posetJoin L x (YELLOW_0.Top L) :=
    ((YELLOW_0.th22 ha hS hxL htopMem hjMem).mp rfl).2.1
  have hle2 : LATTICE3.posetJoin L x (YELLOW_0.Top L) ≤[L] YELLOW_0.Top L :=
    YELLOW_0.th45 hub ha hjMem
  exact singleton_iff.mpr (le_antisymm ha hjMem htopMem hle2 hle1)

/-- WAYBEL12:13 (unlabeled): for non-empty `X ⊆ L`, `X "\/" {Top L} = {Top L}`. -/
theorem th13 {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (hS : LATTICE3.withSuprema L) (ha : ORDERS_2.isAntisymmetric L)
    {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    YELLOW_4.subsetJoin L X (TARSKI.singleton (YELLOW_0.Top L)) =
      TARSKI.singleton (YELLOW_0.Top L) := by
  refine subset_antisymm (th12 hub hS ha X) fun q hq => ?_
  rw [singleton_iff.mp hq]
  obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
  have hxL := hXsub x hxX
  have htopMem := top_mem hub ha
  have hjMem := join_mem hS hxL htopMem
  have heq : LATTICE3.posetJoin L x (YELLOW_0.Top L) = YELLOW_0.Top L :=
    le_antisymm ha hjMem htopMem
      (YELLOW_0.th45 hub ha hjMem)
      ((YELLOW_0.th22 ha hS hxL htopMem hjMem).mp rfl).2.1
  exact (YELLOW_4.mem_subsetJoin_iff hS).mpr
    ⟨x, YELLOW_0.Top L, hxL, htopMem, hxX, singleton_iff.mpr rfl, heq.symm⟩

private theorem top_meet_eq {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L (YELLOW_0.Top L) x = x := by
  have ha := hS.2.2.2
  have htopMem := top_mem hub ha
  have hmMem := meet_mem hS.1 htopMem hx
  have hsp := (YELLOW_0.th23 ha hS.1 htopMem hx hmMem).mp rfl
  exact le_antisymm ha hmMem hx hsp.2.1
    (hsp.2.2 x hx (YELLOW_0.th45 hub ha hx) (hS.2.1 _ hx))

private theorem bot_join_eq {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    LATTICE3.posetJoin L (YELLOW_0.Bottom L) x = x := by
  have ha := hS.2.2.2
  have hbotMem := bottom_mem hlb ha
  have hjMem := join_mem hS.1 hbotMem hx
  have hsp := (YELLOW_0.th22 ha hS.1 hbotMem hx hjMem).mp rfl
  exact le_antisymm ha hjMem hx
    (hsp.2.2 x hx (YELLOW_0.th44 hlb ha hx) (hS.2.1 _ hx))
    hsp.2.1

/-- WAYBEL12:14 (Th14): in an upper-bounded semilattice, `{Top L} "/\" X = X`. -/
theorem th14 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) :
    YELLOW_4.subsetMeet L (TARSKI.singleton (YELLOW_0.Top L)) X = X := by
  apply set_eq; intro q
  rw [YELLOW_4.mem_subsetMeet_iff hS.1]
  constructor
  · rintro ⟨x, y, _, hyL, hx, hyX, rfl⟩
    rw [singleton_iff.mp hx, top_meet_eq hS hub hyL]
    exact hyX
  · intro hqX
    have hqL := hXsub q hqX
    exact ⟨YELLOW_0.Top L, q, top_mem hub hS.2.2.2, hqL,
      singleton_iff.mpr rfl, hqX, (top_meet_eq hS hub hqL).symm⟩

/-- WAYBEL12:15 (unlabeled): in a lower-bounded sup-semilattice, `{Bottom L} "\/" X = X`. -/
theorem th15 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) :
    YELLOW_4.subsetJoin L (TARSKI.singleton (YELLOW_0.Bottom L)) X = X := by
  apply set_eq; intro q
  rw [YELLOW_4.mem_subsetJoin_iff hS.1]
  constructor
  · rintro ⟨x, y, _, hyL, hx, hyX, rfl⟩
    rw [singleton_iff.mp hx, bot_join_eq hS hlb hyL]
    exact hyX
  · intro hqX
    have hqL := hXsub q hqX
    exact ⟨YELLOW_0.Bottom L, q, bottom_mem hlb hS.2.2.2, hqL,
      singleton_iff.mpr rfl, hqX, (bot_join_eq hS hlb hqL).symm⟩

/-- WAYBEL12:16 (Th16): `A ⊆ B → A is_finer_than B ∧ A is_coarser_than B`. -/
theorem th16 {L : ORDERS_2.RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    YELLOW_4.isFinerThan L A B ∧ YELLOW_4.isCoarserThan L A B :=
  ⟨fun a haL haA => ⟨a, haL, hAB a haA, hr _ haL⟩,
   fun a haL haA => ⟨a, haL, hAB a haA, hr _ haL⟩⟩

/-- WAYBEL12:17 (Th17): `x ≤ y → {y} "/\" V is_coarser_than {x} "/\" V`. -/
theorem th17 {L : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    {V x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : x ≤[L] y) :
    YELLOW_4.isCoarserThan L (YELLOW_4.subsetMeet L (TARSKI.singleton y) V)
      (YELLOW_4.subsetMeet L (TARSKI.singleton x) V) := by
  intro a _ haM
  obtain ⟨y', v, _, hvL, hy', hvV, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp haM
  rw [singleton_iff.mp hy']
  have hxvMem := meet_mem hI hx hvL
  have hyvMem := meet_mem hI hy hvL
  refine ⟨LATTICE3.posetMeet L x v, hxvMem,
    (YELLOW_4.mem_subsetMeet_iff hI).mpr ⟨x, v, hx, hvL, singleton_iff.mpr rfl, hvV, rfl⟩, ?_⟩
  have hspX := (YELLOW_0.th23 ha hI hx hvL hxvMem).mp rfl
  have hspY := (YELLOW_0.th23 ha hI hy hvL hyvMem).mp rfl
  exact hspY.2.2 _ hxvMem (le_trans ht hxvMem hx hy hspX.1 hxy) hspX.2.1

/-- WAYBEL12:18 (unlabeled): `x ≤ y → {x} "\/" V is_finer_than {y} "\/" V`. -/
theorem th18 {L : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (ht : ORDERS_2.isTransitive L) (hS : LATTICE3.withSuprema L)
    {V x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : x ≤[L] y) :
    YELLOW_4.isFinerThan L (YELLOW_4.subsetJoin L (TARSKI.singleton x) V)
      (YELLOW_4.subsetJoin L (TARSKI.singleton y) V) := by
  intro a _ haJ
  obtain ⟨x', v, _, hvL, hx', hvV, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hS).mp haJ
  rw [singleton_iff.mp hx']
  have hxvMem := join_mem hS hx hvL
  have hyvMem := join_mem hS hy hvL
  refine ⟨LATTICE3.posetJoin L y v, hyvMem,
    (YELLOW_4.mem_subsetJoin_iff hS).mpr ⟨y, v, hy, hvL, singleton_iff.mpr rfl, hvV, rfl⟩, ?_⟩
  have hspX := (YELLOW_0.th22 ha hS hx hvL hxvMem).mp rfl
  have hspY := (YELLOW_0.th22 ha hS hy hvL hyvMem).mp rfl
  exact hspX.2.2 _ hyvMem (le_trans ht hx hy hyvMem hxy hspY.1) hspY.2.1

/-- WAYBEL12:19 (Th19): `S is_coarser_than T ∧ V is upper ∧ T ⊆ V → S ⊆ V`. -/
theorem th19 {L : ORDERS_2.RelStr.{u}} {V S T : TarskiSet.{u}}
    (hSsub : S ⊆ L.carrier) (hST : YELLOW_4.isCoarserThan L S T)
    (hVup : WAYBEL_0.isUpper L V) (hTV : T ⊆ V) : S ⊆ V := by
  intro s hsS
  obtain ⟨t, htL, htT, hts⟩ := hST s (hSsub s hsS) hsS
  exact hVup t s htL (hSsub s hsS) (hTV t htT) hts

/-- WAYBEL12:20 (unlabeled): `S is_finer_than T ∧ V is lower ∧ T ⊆ V → S ⊆ V`. -/
theorem th20 {L : ORDERS_2.RelStr.{u}} {V S T : TarskiSet.{u}}
    (hSsub : S ⊆ L.carrier) (hST : YELLOW_4.isFinerThan L S T)
    (hVlo : WAYBEL_0.isLower L V) (hTV : T ⊆ V) : S ⊆ V := by
  intro s hsS
  obtain ⟨t, htL, htT, hst⟩ := hST s (hSsub s hsS) hsS
  exact hVlo t s htL (hSsub s hsS) (hTV t htT) hst

/-- WAYBEL12:21 (Th21): in a semilattice, for upper filtered `F`, `F "/\" F = F`. -/
theorem th21 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F : TarskiSet.{u}} (hFsub : F ⊆ L.carrier) (hFup : WAYBEL_0.isUpper L F)
    (hFfilt : WAYBEL_0.isFiltered L F) :
    YELLOW_4.subsetMeet L F F = F := by
  apply set_eq; intro q
  rw [YELLOW_4.mem_subsetMeet_iff hS.1]
  constructor
  · rintro ⟨x, y, hxL, hyL, hxF, hyF, rfl⟩
    obtain ⟨z, hzL, hzF, hzx, hzy⟩ := hFfilt x y hxL hyL hxF hyF
    have hmMem := meet_mem hS.1 hxL hyL
    have hzle := ((YELLOW_0.th23 hS.2.2.2 hS.1 hxL hyL hmMem).mp rfl).2.2 z hzL hzx hzy
    exact hFup z _ hzL hmMem hzF hzle
  · intro hqF
    have hqL := hFsub q hqF
    exact ⟨q, q, hqL, hqL, hqF, hqF, (YELLOW_4.posetMeet_idem hS.2.1 hS.2.2.2 hS.1 hqL).symm⟩

/-- WAYBEL12:22 (unlabeled): in a sup-semilattice, for lower directed `I`, `I "\/" I = I`. -/
theorem th22 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    {I : TarskiSet.{u}} (hIsub : I ⊆ L.carrier) (hIlo : WAYBEL_0.isLower L I)
    (hIdir : WAYBEL_0.isDirected L I) :
    YELLOW_4.subsetJoin L I I = I := by
  apply set_eq; intro q
  rw [YELLOW_4.mem_subsetJoin_iff hS.1]
  constructor
  · rintro ⟨x, y, hxL, hyL, hxI, hyI, rfl⟩
    obtain ⟨z, hzL, hzI, hxz, hyz⟩ := hIdir x y hxL hyL hxI hyI
    have hjMem := join_mem hS.1 hxL hyL
    have hle := ((YELLOW_0.th22 hS.2.2.2 hS.1 hxL hyL hjMem).mp rfl).2.2 z hzL hxz hyz
    exact hIlo z _ hzL hjMem hzI hle
  · intro hqI
    have hqL := hIsub q hqI
    exact ⟨q, q, hqL, hqL, hqI, hqI, (YELLOW_4.posetJoin_idem hS.2.1 hS.2.2.2 hS.1 hqL).symm⟩

/-- Helper definition for the stabilizer `{ x ∈ L | V "/\" {x} ⊆ V }` (WAYBEL12:Lm2, Th23–Th25). -/
noncomputable def meetStab (L : ORDERS_2.RelStr.{u}) (V : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => YELLOW_4.subsetMeet L V (TARSKI.singleton x) ⊆ V)

/-- WAYBEL12:Lm2: `{ x ∈ L | V "/\" {x} ⊆ V }` is a subset of `L`. -/
theorem lm2 (L : ORDERS_2.RelStr.{u}) (V : TarskiSet.{u}) :
    meetStab L V ⊆ L.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- WAYBEL12:23 (Th23): in an upper-bounded semilattice, `meetStab L V` is non-empty. -/
theorem th23 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) {V : TarskiSet.{u}} (hVsub : V ⊆ L.carrier) :
    meetStab L V ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  have htopMem := top_mem hub hS.2.2.2
  have hmem : YELLOW_0.Top L ∈ meetStab L V := by
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨htopMem, ?_⟩
    rw [YELLOW_4.subsetMeet_comm hS.2.2.2 hS.1, th14 hS hub hVsub]
  exact not_mem_empty _ (h0 ▸ hmem)

/-- WAYBEL12:24 (Th24): `meetStab L V` is filtered. -/
theorem th24 {L : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L) (V : TarskiSet.{u}) :
    WAYBEL_0.isFiltered L (meetStab L V) := by
  intro x y hxL hyL hxM hyM
  have hxSub := ((AXIOMS.sep_iff _ _ _).mp hxM).2
  have hySub := ((AXIOMS.sep_iff _ _ _).mp hyM).2
  have hxyL := meet_mem hI hxL hyL
  have hsp := (YELLOW_0.th23 ha hI hxL hyL hxyL).mp rfl
  refine ⟨LATTICE3.posetMeet L x y, hxyL, (AXIOMS.sep_iff _ _ _).mpr ⟨hxyL, ?_⟩, hsp.1, hsp.2.1⟩
  intro q hq
  obtain ⟨v, z, hvL, _, hvV, hz, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp hq
  rw [singleton_iff.mp hz]
  rw [← YELLOW_4.posetMeet_assoc ht ha hI hvL hxL hyL]
  have hvxV : LATTICE3.posetMeet L v x ∈ V :=
    hxSub _ ((YELLOW_4.mem_subsetMeet_iff hI).mpr ⟨v, x, hvL, hxL, hvV, singleton_iff.mpr rfl, rfl⟩)
  exact hySub _ ((YELLOW_4.mem_subsetMeet_iff hI).mpr
    ⟨LATTICE3.posetMeet L v x, y, meet_mem hI hvL hxL, hyL, hvxV, singleton_iff.mpr rfl, rfl⟩)

/-- WAYBEL12:25 (Th25): for upper `V`, `meetStab L V` is upper. -/
theorem th25 {L : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    {V : TarskiSet.{u}} (hVup : WAYBEL_0.isUpper L V) :
    WAYBEL_0.isUpper L (meetStab L V) := by
  intro x y hxL hyL hxM hxy
  have hxSub := ((AXIOMS.sep_iff _ _ _).mp hxM).2
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hyL, ?_⟩
  have hcoar : YELLOW_4.isCoarserThan L (YELLOW_4.subsetMeet L (TARSKI.singleton y) V)
      (YELLOW_4.subsetMeet L (TARSKI.singleton x) V) :=
    th17 ha ht hI hxL hyL hxy
  rw [YELLOW_4.subsetMeet_comm ha hI]
  refine th19 (YELLOW_4.subsetMeet_sub L _ _) hcoar hVup ?_
  rw [YELLOW_4.subsetMeet_comm ha hI]
  exact hxSub

/-- WAYBEL12:26 (Th26) & registration: in a poset with infima, an Open lower subset is filtered. -/
theorem th26 {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (_hXopen : WAYBEL_6.isOpen L X) (hXlo : WAYBEL_0.isLower L X) :
    WAYBEL_0.isFiltered L X := by
  intro x y hxL hyL hxX _
  have hmL := meet_mem hI hxL hyL
  have hsp := (YELLOW_0.th23 hP.2.2 hI hxL hyL hmL).mp rfl
  exact ⟨LATTICE3.posetMeet L x y, hmL, hXlo x _ hxL hmL hxX hsp.1, hsp.1, hsp.2.1⟩

/-- Cluster registration: in a continuous antisymmetric reflexive RelStr, every lower subset is Open. -/
theorem lower_isOpen_of_continuous {L : ORDERS_2.RelStr.{u}}
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hcont : WAYBEL_3.isContinuous L) {X : TarskiSet.{u}} (hXlo : WAYBEL_0.isLower L X) :
    WAYBEL_6.isOpen L X := by
  intro x hxL hxX
  obtain ⟨y, hyW⟩ := XBOOLE_0.th7 (hcont.1 x hxL).1
  have hyL := WAYBEL_3.waybelow_sub L x y hyW
  have hyx : WAYBEL_3.isWayBelow L y x := (WAYBEL_3.th7 hyL).mp hyW
  have hle : y ≤[L] x := WAYBEL_3.th1 hr ha hxL hyx
  exact ⟨y, hyL, hXlo x y hxL hyL hxX hle, hyx⟩

/-- Cluster registration: in a continuous semilattice, `(downarrow x)'` is Open. -/
theorem compl_downarrow_isOpen {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hcont : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_6.isOpen L (SUBSET_1.compl L.carrier (WAYBEL_0.downarrowPt L x)) := by
  intro y hyL hyC
  have hny : y ∉ WAYBEL_0.downarrowPt L x := ((XBOOLE_0.def5 _ _ y).mp hyC).2
  have hnotle : ¬ (y ≤[L] x) := fun hle => hny ((WAYBEL_0.th17 hx hyL).mpr hle)
  -- By the approximation property, y = sup (waybelow y). If every z ∈ waybelow y had z ≤ x, then y ≤ x!
  have hex : ∃ z, z ∈ WAYBEL_3.waybelow L y ∧ ¬ (z ≤[L] x) := Classical.byContradiction fun hno => by
    have hall : ∀ z, z ∈ L.carrier → z ∈ WAYBEL_3.waybelow L y → z ≤[L] x := fun z _ hz =>
      Classical.byContradiction fun h => hno ⟨z, hz, h⟩
    have happ : y = YELLOW_0.sup (WAYBEL_3.waybelow L y) L := hcont.2.2 y hyL
    have hexW : YELLOW_0.exSupOf (WAYBEL_3.waybelow L y) L :=
      (WAYBEL_0.th75 hS.2.1 hS.2.2.2).mp hcont.2.1 _ (WAYBEL_3.waybelow_sub L y)
        (hcont.1 y hyL).1 (hcont.1 y hyL).2
    have hsup := YELLOW_0.def9 hexW
    exact hnotle (happ ▸ hsup.2.2.1 x hx hall)
  obtain ⟨z, hzW, hnzx⟩ := hex
  have hzL := WAYBEL_3.waybelow_sub L y z hzW
  have hzy : WAYBEL_3.isWayBelow L z y := (WAYBEL_3.th7 hzL).mp hzW
  have hzC : z ∈ SUBSET_1.compl L.carrier (WAYBEL_0.downarrowPt L x) :=
    (XBOOLE_0.def5 _ _ z).mpr ⟨hzL, fun h => hnzx ((WAYBEL_0.th17 hx hzL).mp h)⟩
  exact ⟨z, hzL, hzC, hzy⟩

/-! ## Chains, Finite Infs/Sups, and Generator Sets (Th27–Th32, Lm3–Lm4, Def3) -/

/-- WAYBEL12:27 (Th27): in a semilattice, for a chain `C` and non-empty finite `Y ⊆ C`,
    `inf Y ∈ Y`. -/
theorem th27 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {C Y : TarskiSet.{u}} (hCsub : C ⊆ L.carrier)
    (hchain : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ C → y ∈ C → x ≤[L] y ∨ y ≤[L] x)
    (hYC : Y ⊆ C) (hYne : Y ≠ (∅ : TarskiSet.{u})) (hYfin : FINSET_1.isFinite Y) :
    YELLOW_0.inf Y L ∈ Y := by
  have hYsub : Y ⊆ L.carrier := XBOOLE_1.th1 hYC hCsub
  have hYfilt : WAYBEL_0.isFiltered L Y := by
    intro x y hxL hyL hxY hyY
    rcases hchain x y hxL hyL (hYC x hxY) (hYC y hyY) with h | h
    · exact ⟨x, hxL, hxY, hS.2.1 _ hxL, h⟩
    · exact ⟨y, hyL, hyY, h, hS.2.1 _ hyL⟩
  have hex : YELLOW_0.exInfOf Y L :=
    (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 Y hYfin hYne hYsub
  exact th5 hS.2 hYsub hYne hYfin hYfilt hex

/-- WAYBEL12:28 (unlabeled): in a sup-semilattice, for a chain `C` and non-empty finite `Y ⊆ C`,
    `sup Y ∈ Y`. -/
theorem th28 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    {C Y : TarskiSet.{u}} (hCsub : C ⊆ L.carrier)
    (hchain : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ C → y ∈ C → x ≤[L] y ∨ y ≤[L] x)
    (hYC : Y ⊆ C) (hYne : Y ≠ (∅ : TarskiSet.{u})) (hYfin : FINSET_1.isFinite Y) :
    YELLOW_0.sup Y L ∈ Y := by
  have hYsub : Y ⊆ L.carrier := XBOOLE_1.th1 hYC hCsub
  have hex : YELLOW_0.exSupOf Y L :=
    (YELLOW_0.th54 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 Y hYfin hYne hYsub
  have hub : ∀ Z, FINSET_1.isFinite Z → Z ⊆ Y → Z ≠ (∅ : TarskiSet.{u}) →
      ∃ z, z ∈ Z ∧ ∀ w, w ∈ Z → w ≤[L] z := by
    intro Z hZf
    refine FINSET_1.sch_Finite (A := Z)
      (fun W => W ⊆ Y → W ≠ (∅ : TarskiSet.{u}) → ∃ z, z ∈ W ∧ ∀ w, w ∈ W → w ≤[L] z)
      hZf (fun _ h0 => False.elim (h0 rfl)) ?_
    intro x W _ _ ih hWY _
    have hxW : x ∈ W ∪ TARSKI.singleton x := (XBOOLE_0.def3 W _ x).mpr (Or.inr (singleton_iff.mpr rfl))
    have hxY : x ∈ Y := hWY x hxW
    by_cases hW0 : W = (∅ : TarskiSet.{u})
    · refine ⟨x, hxW, fun w hw => ?_⟩
      rw [hW0] at hw
      rcases (XBOOLE_0.def3 _ _ w).mp hw with h | h
      · exact False.elim (not_mem_empty w h)
      · rw [singleton_iff.mp h]; exact hS.2.1 _ (hYsub x hxY)
    · have hWY' : W ⊆ Y := fun w hw => hWY w ((XBOOLE_0.def3 W _ w).mpr (Or.inl hw))
      obtain ⟨z0, hz0W, hz0ge⟩ := ih hWY' hW0
      have hz0Y := hWY' z0 hz0W
      rcases hchain x z0 (hYsub x hxY) (hYsub z0 hz0Y) (hYC x hxY) (hYC z0 hz0Y) with h | h
      · refine ⟨z0, (XBOOLE_0.def3 W _ z0).mpr (Or.inl hz0W), fun w hw => ?_⟩
        rcases (XBOOLE_0.def3 W _ w).mp hw with hwW | hwx
        · exact hz0ge w hwW
        · rw [singleton_iff.mp hwx]; exact h
      · refine ⟨x, hxW, fun w hw => ?_⟩
        rcases (XBOOLE_0.def3 W _ w).mp hw with hwW | hwx
        · exact le_trans hS.2.2.1 (hYsub w (hWY' w hwW)) (hYsub z0 hz0Y) (hYsub x hxY) (hz0ge w hwW) h
        · rw [singleton_iff.mp hwx]; exact hS.2.1 _ (hYsub x hxY)
  obtain ⟨z, hzY, hzge⟩ := hub Y hYfin (fun _ h => h) hYne
  have hsup := YELLOW_0.def9 hex
  have h1 : z ≤[L] YELLOW_0.sup Y L := hsup.2.1 z (hYsub z hzY) hzY
  have h2 : YELLOW_0.sup Y L ≤[L] z := hsup.2.2.1 z (hYsub z hzY) (fun w _ hwY => hzge w hwY)
  have heq : YELLOW_0.sup Y L = z := le_antisymm hS.2.2.2 hsup.1 (hYsub z hzY) h2 h1
  exact heq ▸ hzY

/-- WAYBEL12:Lm3: for a filter `F` of a semilattice `L`, `F = uparrow (fininfs F)`. -/
theorem lm3 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) :
    F = WAYBEL_0.uparrow L (WAYBEL_0.fininfs L F) := by
  apply subset_antisymm
  · exact XBOOLE_1.th1 (WAYBEL_0.th50 hS.2.1 hS.2.2.2 hF.1).2 ((WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L F)).2)
  · intro x hx
    have hxL := WAYBEL_0.uparrow_sub L _ x hx
    obtain ⟨y, hyL, hyx, hyFin⟩ := (WAYBEL_0.def16 hxL).mp hx
    obtain ⟨Y, hYfin, hYF, hexY, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hyFin
    by_cases hY0 : Y = (∅ : TarskiSet.{u})
    · subst hY0
      have hsp0 := YELLOW_0.def10 hexY
      have hub : YELLOW_0.isUpperBounded L :=
        ⟨YELLOW_0.inf (∅ : TarskiSet.{u}) L, hsp0.1,
         fun a ha _ => hsp0.2.2.1 a ha (fun _ _ h => (not_mem_empty _ h).elim)⟩
      have htopF : YELLOW_0.Top L ∈ F := th8 hub hS.2.2.2 hF.1 hF.2.1 hF.2.2.1
      exact hF.2.2.1 (YELLOW_0.Top L) x hyL hxL htopF hyx
    · have hYsub := XBOOLE_1.th1 hYF hF.1
      -- Since F is filtered and upper, inf Y ∈ F for any non-empty finite Y ⊆ F
      have hinfF : YELLOW_0.inf Y L ∈ F := by
        have hlb : ∀ Z, FINSET_1.isFinite Z → Z ⊆ F → Z ≠ (∅ : TarskiSet.{u}) →
            ∃ z, z ∈ F ∧ ∀ w, w ∈ Z → z ≤[L] w := by
          intro Z hZf
          refine FINSET_1.sch_Finite (A := Z)
            (fun W => W ⊆ F → W ≠ (∅ : TarskiSet.{u}) → ∃ z, z ∈ F ∧ ∀ w, w ∈ W → z ≤[L] w)
            hZf (fun _ h0 => False.elim (h0 rfl)) ?_
          intro a W _ _ ih hWF _
          have haF : a ∈ F := hWF a ((XBOOLE_0.def3 W _ a).mpr (Or.inr (singleton_iff.mpr rfl)))
          by_cases hW0 : W = (∅ : TarskiSet.{u})
          · refine ⟨a, haF, fun w hw => ?_⟩
            rw [hW0] at hw
            rcases (XBOOLE_0.def3 _ _ w).mp hw with h | h
            · exact False.elim (not_mem_empty w h)
            · rw [singleton_iff.mp h]; exact hS.2.1 _ (hF.1 a haF)
          · have hWF' : W ⊆ F := fun w hw => hWF w ((XBOOLE_0.def3 W _ w).mpr (Or.inl hw))
            obtain ⟨z0, hz0F, hz0le⟩ := ih hWF' hW0
            obtain ⟨z, hzL, hzF, hzz0, hza⟩ := hF.2.2.2 z0 a (hF.1 z0 hz0F) (hF.1 a haF) hz0F haF
            refine ⟨z, hzF, fun w hw => ?_⟩
            rcases (XBOOLE_0.def3 W _ w).mp hw with hwW | hwa
            · exact le_trans hS.2.2.1 hzL (hF.1 z0 hz0F) (hF.1 w (hWF' w hwW)) hzz0 (hz0le w hwW)
            · rw [singleton_iff.mp hwa]; exact hza
        obtain ⟨z, hzF, hzle⟩ := hlb Y hYfin hYF hY0
        have hsp := YELLOW_0.def10 hexY
        have hzleInf : z ≤[L] YELLOW_0.inf Y L := hsp.2.2.1 z (hF.1 z hzF) (fun w _ hwY => hzle w hwY)
        exact hF.2.2.1 z _ (hF.1 z hzF) hsp.1 hzF hzleInf
      exact hF.2.2.1 _ x hyL hxL hinfF hyx

/-- WAYBEL12:def 3: `G` is a `GeneratorSet` of a filter `F` iff `G ⊆ L` and `F = uparrow (fininfs G)`. -/
def isGeneratorSet (L : ORDERS_2.RelStr.{u}) (F G : TarskiSet.{u}) : Prop :=
  G ⊆ L.carrier ∧ F = WAYBEL_0.uparrow L (WAYBEL_0.fininfs L G)

/-- Cluster registration: every filter `F` of a semilattice has a non-empty GeneratorSet (namely `F` itself). -/
theorem exists_nonempty_GeneratorSet {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) :
    ∃ G, isGeneratorSet L F G ∧ G ≠ (∅ : TarskiSet.{u}) :=
  ⟨F, ⟨hF.1, lm3 hS hF⟩, hF.2.1⟩

/-- WAYBEL12:Lm4: every GeneratorSet `G` of a filter `F` satisfies `G ⊆ F`. -/
theorem lm4 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F G : TarskiSet.{u}} (hG : isGeneratorSet L F G) : G ⊆ F := by
  rw [hG.2]
  exact XBOOLE_1.th1 (WAYBEL_0.th50 hS.2.1 hS.2.2.2 hG.1).2
    ((WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L G)).2)

/-- WAYBEL12:29 (Th29): `A is_coarser_than B → fininfs A is_coarser_than fininfs B`. -/
theorem th29 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {A B : TarskiSet.{u}} (hAsub : A ⊆ L.carrier) (hBsub : B ⊆ L.carrier)
    (_hBne : B ≠ (∅ : TarskiSet.{u})) (hAB : YELLOW_4.isCoarserThan L A B) :
    YELLOW_4.isCoarserThan L (WAYBEL_0.fininfs L A) (WAYBEL_0.fininfs L B) := by
  intro a haL haFin
  obtain ⟨Y, hYfin, hYA, hexY, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp haFin
  by_cases hY0 : Y = (∅ : TarskiSet.{u})
  · subst hY0
    have hmem : YELLOW_0.inf (∅ : TarskiSet.{u}) L ∈ WAYBEL_0.fininfs L B :=
      WAYBEL_0.mem_fininfs_iff.mpr ⟨∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, hexY, rfl⟩
    exact ⟨YELLOW_0.inf (∅ : TarskiSet.{u}) L, haL, hmem, hS.2.1 _ haL⟩
  · -- By finite induction on Y ⊆ A, construct finite Z ⊆ B (non-empty) with inf Z ≤ inf Y
    have hBuild : ∀ W, FINSET_1.isFinite W → W ⊆ A → W ≠ (∅ : TarskiSet.{u}) →
        ∃ Z, FINSET_1.isFinite Z ∧ Z ⊆ B ∧ Z ≠ (∅ : TarskiSet.{u}) ∧
          YELLOW_0.exInfOf Z L ∧ YELLOW_0.inf Z L ≤[L] YELLOW_0.inf W L := by
      intro W hWf
      refine FINSET_1.sch_Finite (A := W)
        (fun U => U ⊆ A → U ≠ (∅ : TarskiSet.{u}) →
          ∃ Z, FINSET_1.isFinite Z ∧ Z ⊆ B ∧ Z ≠ (∅ : TarskiSet.{u}) ∧
            YELLOW_0.exInfOf Z L ∧ YELLOW_0.inf Z L ≤[L] YELLOW_0.inf U L)
        hWf (fun _ h0 => False.elim (h0 rfl)) ?_
      intro x U _ hUW ih hUA _
      have hxA : x ∈ A := hUA x ((XBOOLE_0.def3 U _ x).mpr (Or.inr (singleton_iff.mpr rfl)))
      have hxL := hAsub x hxA
      obtain ⟨b, hbL, hbB, hbx⟩ := hAB x hxL hxA
      by_cases hU0 : U = (∅ : TarskiSet.{u})
      · have hEq : U ∪ TARSKI.singleton x = TARSKI.singleton x := by
          rw [hU0]; exact XBOOLE_1.th12 XBOOLE_1.th2
        rw [hEq]
        have hexB := (YELLOW_0.th38 hS.2.1 hS.2.2.2 hbL).2
        have hinfB := (YELLOW_0.th39 hS.2.1 hS.2.2.2 hbL).2
        have hinfX := (YELLOW_0.th39 hS.2.1 hS.2.2.2 hxL).2
        refine ⟨TARSKI.singleton b, FINSET_1.singleton_isFinite b,
          fun w hw => singleton_iff.mp hw ▸ hbB,
          fun h0 => not_mem_empty b (h0 ▸ singleton_iff.mpr rfl), hexB, ?_⟩
        rw [hinfB, hinfX]; exact hbx
      · have hUA' : U ⊆ A := fun w hw => hUA w ((XBOOLE_0.def3 U _ w).mpr (Or.inl hw))
        obtain ⟨Z0, hZ0f, hZ0B, hZ0ne, hexZ0, hle0⟩ := ih hUA' hU0
        let Z := Z0 ∪ TARSKI.singleton b
        have hZf : FINSET_1.isFinite Z := FINSET_1.union_isFinite hZ0f (FINSET_1.singleton_isFinite b)
        have hZB : Z ⊆ B := XBOOLE_1.th8 hZ0B (fun w hw => singleton_iff.mp hw ▸ hbB)
        have hZne : Z ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          not_mem_empty b (h0 ▸ (XBOOLE_0.def3 Z0 _ b).mpr (Or.inr (singleton_iff.mpr rfl)))
        have hexZ : YELLOW_0.exInfOf Z L :=
          (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 Z hZf hZne (XBOOLE_1.th1 hZB hBsub)
        have hUf : FINSET_1.isFinite U := FINSET_1.subset_isFinite hUW hWf
        have hUxf : FINSET_1.isFinite (U ∪ TARSKI.singleton x) :=
          FINSET_1.union_isFinite hUf (FINSET_1.singleton_isFinite x)
        have hUsub : U ⊆ L.carrier := XBOOLE_1.th1 hUA' hAsub
        have hUxsub : U ∪ TARSKI.singleton x ⊆ L.carrier :=
          XBOOLE_1.th8 hUsub (fun w hw => singleton_iff.mp hw ▸ hxL)
        have hUxne : U ∪ TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          not_mem_empty x (h0 ▸ (XBOOLE_0.def3 U _ x).mpr (Or.inr (singleton_iff.mpr rfl)))
        have hexU : YELLOW_0.exInfOf U L :=
          (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 U hUf hU0 hUsub
        have hexUx : YELLOW_0.exInfOf (U ∪ TARSKI.singleton x) L :=
          (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 _ hUxf hUxne hUxsub
        have hspZ := YELLOW_0.def10 hexZ
        have hspZ0 := YELLOW_0.def10 hexZ0
        have hspU := YELLOW_0.def10 hexU
        have hspUx := YELLOW_0.def10 hexUx
        have hZleZ0 : YELLOW_0.inf Z L ≤[L] YELLOW_0.inf Z0 L :=
          hspZ0.2.2.1 _ hspZ.1 (fun w hwL hwZ0 => hspZ.2.1 w hwL ((XBOOLE_0.def3 Z0 _ w).mpr (Or.inl hwZ0)))
        have hZleU : YELLOW_0.inf Z L ≤[L] YELLOW_0.inf U L :=
          le_trans hS.2.2.1 hspZ.1 hspZ0.1 hspU.1 hZleZ0 hle0
        have hZleb : YELLOW_0.inf Z L ≤[L] b :=
          hspZ.2.1 b hbL ((XBOOLE_0.def3 Z0 _ b).mpr (Or.inr (singleton_iff.mpr rfl)))
        have hZlex : YELLOW_0.inf Z L ≤[L] x :=
          le_trans hS.2.2.1 hspZ.1 hbL hxL hZleb hbx
        refine ⟨Z, hZf, hZB, hZne, hexZ, hspUx.2.2.1 _ hspZ.1 fun w hwL hwUx => ?_⟩
        rcases (XBOOLE_0.def3 U _ w).mp hwUx with hwU | hwx
        · exact le_trans hS.2.2.1 hspZ.1 hspU.1 hwL hZleU (hspU.2.1 w hwL hwU)
        · rw [singleton_iff.mp hwx]; exact hZlex
    obtain ⟨Z, hZf, hZB, _, hexZ, hle⟩ := hBuild Y hYfin hYA hY0
    exact ⟨YELLOW_0.inf Z L, (YELLOW_0.def10 hexZ).1,
      WAYBEL_0.mem_fininfs_iff.mpr ⟨Z, hZf, hZB, hexZ, rfl⟩, hle⟩

/-- WAYBEL12:30 (Th30): if `G` is a GeneratorSet of `F`, `G is_coarser_than A`, and
    `A is_coarser_than F`, then `A` is a GeneratorSet of `F`. -/
theorem th30 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F G A : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) (hG : isGeneratorSet L F G)
    (hAsub : A ⊆ L.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hGA : YELLOW_4.isCoarserThan L G A) (hAF : YELLOW_4.isCoarserThan L A F) :
    isGeneratorSet L F A := by
  refine ⟨hAsub, subset_antisymm ?_ ?_⟩
  · rw [hG.2]
    exact th4 hS.2.2.1 (th29 hS hG.1 hAsub hAne hGA)
  · rw [lm3 hS hF]
    exact th4 hS.2.2.1 (th29 hS hAsub hF.1 hF.2.1 hAF)

/-- WAYBEL12:31 (Th31): for `f, g : ω → L` with `rng f = A` and
    `g(n) = inf { f(m) | m ≤ n }`, `A is_coarser_than rng g`. -/
theorem th31 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {A f g : TarskiSet.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f ORDINAL1.omega L.carrier)
    (hg : FUNCT_2.isFunctionOf g ORDINAL1.omega L.carrier)
    (hrng : RELAT_1.rng f = A)
    (hgdef : ∀ n : Nat, FUNCT_1.apply g (ofNat n) =
      YELLOW_0.inf (prefixSet L.carrier (fun k => FUNCT_1.apply f (ofNat k)) n) L) :
    YELLOW_4.isCoarserThan L A (RELAT_1.rng g) := by
  intro a _ haA
  have hdomf : RELAT_1.dom f = ORDINAL1.omega := hf.2.1 hne
  have hdomg : RELAT_1.dom g = ORDINAL1.omega := hg.2.1 hne
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ haA)
  obtain ⟨n, rfl⟩ := mem_omega_exists_ofNat (hdomf ▸ hxdom)
  have hfn : ∀ k : Nat, FUNCT_1.apply f (ofNat k) ∈ L.carrier :=
    fun k => FUNCT_2.th5 hf hne (ofNat_mem_omega k)
  let P := prefixSet L.carrier (fun k => FUNCT_1.apply f (ofNat k)) n
  have hexP : YELLOW_0.exInfOf P L :=
    (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 P
      (prefixSet_isFinite _ _ n) (prefixSet_nonempty _ _ n) (prefixSet_sub hfn n)
  have hgnMem : FUNCT_1.apply g (ofNat n) ∈ L.carrier := FUNCT_2.th5 hg hne (ofNat_mem_omega n)
  have hgnRng : FUNCT_1.apply g (ofNat n) ∈ RELAT_1.rng g :=
    (FUNCT_1.def3 hg.1.1.2).mpr ⟨ofNat n, hdomg.symm ▸ ofNat_mem_omega n, rfl⟩
  have hle : FUNCT_1.apply g (ofNat n) ≤[L] FUNCT_1.apply f (ofNat n) := by
    rw [hgdef n]
    exact (YELLOW_0.def10 hexP).2.1 _ (hfn n) (mem_prefixSet_iff.mpr ⟨n, Nat.le_refl n, rfl⟩)
  exact ⟨FUNCT_1.apply g (ofNat n), hgnMem, hgnRng, hle⟩

/-- WAYBEL12:32 (Th32): if `G` is a GeneratorSet of `F`, `rng f = G`, and
    `g(n) = inf { f(m) | m ≤ n }`, then `rng g` is a GeneratorSet of `F`. -/
theorem th32 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {F G f g : TarskiSet.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter L F) (hG : isGeneratorSet L F G)
    (hf : FUNCT_2.isFunctionOf f ORDINAL1.omega L.carrier)
    (hg : FUNCT_2.isFunctionOf g ORDINAL1.omega L.carrier)
    (hrng : RELAT_1.rng f = G)
    (hgdef : ∀ n : Nat, FUNCT_1.apply g (ofNat n) =
      YELLOW_0.inf (prefixSet L.carrier (fun k => FUNCT_1.apply f (ofNat k)) n) L) :
    isGeneratorSet L F (RELAT_1.rng g) := by
  have hdomf : RELAT_1.dom f = ORDINAL1.omega := hf.2.1 hne
  have hdomg : RELAT_1.dom g = ORDINAL1.omega := hg.2.1 hne
  have hrngSub : RELAT_1.rng g ⊆ L.carrier := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff g y).mp hy
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hx)).2
  have hrngNe : RELAT_1.rng g ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ (FUNCT_1.def3 hg.1.1.2).mpr ⟨ofNat 0, hdomg.symm ▸ ofNat_mem_omega 0, rfl⟩)
  have hGF : G ⊆ F := lm4 hS hG
  have hRngInF : RELAT_1.rng g ⊆ F := by
    intro y hy
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hg.1.1.2).mp hy
    obtain ⟨n, rfl⟩ := mem_omega_exists_ofNat (hdomg ▸ hxdom)
    have hfn : ∀ k : Nat, FUNCT_1.apply f (ofNat k) ∈ L.carrier :=
      fun k => FUNCT_2.th5 hf hne (ofNat_mem_omega k)
    let P := prefixSet L.carrier (fun k => FUNCT_1.apply f (ofNat k)) n
    have hPF : P ⊆ F := by
      intro w hw
      obtain ⟨k, _, rfl⟩ := mem_prefixSet_iff.mp hw
      exact hGF _ (hrng ▸ (FUNCT_1.def3 hf.1.1.2).mpr ⟨ofNat k, hdomf.symm ▸ ofNat_mem_omega k, rfl⟩)
    have hexP : YELLOW_0.exInfOf P L :=
      (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 P
        (prefixSet_isFinite _ _ n) (prefixSet_nonempty _ _ n) (prefixSet_sub hfn n)
    rw [hgdef n, lm3 hS hF]
    exact (WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L F)).2 _
      (WAYBEL_0.mem_fininfs_iff.mpr ⟨P, prefixSet_isFinite _ _ n, hPF, hexP, rfl⟩)
  exact th30 hS hF hG hrngSub hrngNe (th31 hS hne hf hg hrng hgdef) (th16 hS.2.1 hRngInF).2

/-! ## On the Baire Category Theorem (Th33–Th44, Def4–Def6) -/

/-- WAYBEL12:33 (Th33, Proposition 3.43.1): In a lower-bounded continuous LATTICE `L`,
    if `V` is Open upper, `F` is a Filter with `V "/\" F ⊆ V`, `v ∈ V`, and `F` has a
    non-empty countable GeneratorSet, then there exists an Open Filter `O` with
    `O ⊆ V`, `v ∈ O`, and `F ⊆ O`. -/
theorem th33 {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (_hlb : YELLOW_0.isLowerBounded L) (_hcont : WAYBEL_3.isContinuous L)
    {V F v : TarskiSet.{u}} (hVsub : V ⊆ L.carrier) (hVopen : WAYBEL_6.isOpen L V)
    (hVup : WAYBEL_0.isUpper L V) (hF : WAYBEL_0.isFilter L F)
    (hVF : YELLOW_4.subsetMeet L V F ⊆ V) (hvV : v ∈ V)
    (hGenCount : ∃ A, isGeneratorSet L F A ∧ A ≠ (∅ : TarskiSet.{u}) ∧ CARD_3.isCountable A) :
    ∃ O, WAYBEL_0.isFilter L O ∧ WAYBEL_6.isOpen L O ∧ O ⊆ V ∧ v ∈ O ∧ F ⊆ O := by
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  have hne : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty v (h0 ▸ hVsub v hvV)
  obtain ⟨A, hAGen, hAne, hAcount⟩ := hGenCount
  obtain ⟨f0, hf0, hrngf0⟩ := CARD_3.th96 hAne hAcount
  have hfL : FUNCT_2.isFunctionOf f0 ORDINAL1.omega L.carrier :=
    FUNCT_2.th7 hf0 (fun h0 => False.elim (hAne h0)) hAGen.1
  have hfNat : ∀ k : Nat, FUNCT_1.apply f0 (ofNat k) ∈ L.carrier :=
    fun k => FUNCT_2.th5 hfL hne (ofNat_mem_omega k)
  let fNat : Nat → TarskiSet.{u} := fun k => FUNCT_1.apply f0 (ofNat k)
  let gNat : Nat → TarskiSet.{u} := fun n => YELLOW_0.inf (prefixSet L.carrier fNat n) L
  have hPex : ∀ n, YELLOW_0.exInfOf (prefixSet L.carrier fNat n) L := fun n =>
    (YELLOW_0.th55 hS.1.1 hS.2.1 hS.2.2.1 hS.2.2.2).mp hS.1 _
      (prefixSet_isFinite _ _ n) (prefixSet_nonempty _ _ n) (prefixSet_sub hfNat n)
  have hgMem : ∀ n, gNat n ∈ L.carrier := fun n => (YELLOW_0.def10 (hPex n)).1
  have hgInF : ∀ n, gNat n ∈ F := fun n => by
    have hPF : prefixSet L.carrier fNat n ⊆ F := by
      intro w hw
      obtain ⟨k, _, rfl⟩ := mem_prefixSet_iff.mp hw
      have hdom : RELAT_1.dom f0 = ORDINAL1.omega := hfL.2.1 hne
      exact lm4 hS hAGen _ (hrngf0 ▸ (FUNCT_1.def3 hfL.1.1.2).mpr ⟨ofNat k, hdom.symm ▸ ofNat_mem_omega k, rfl⟩)
    rw [lm3 hS hF]
    exact (WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L F)).2 _
      (WAYBEL_0.mem_fininfs_iff.mpr ⟨_, prefixSet_isFinite _ _ n, hPF, hPex n, rfl⟩)
  have hgAnti : ∀ m n, m ≤ n → gNat n ≤[L] gNat m := fun m n hmn => by
    have hspm := YELLOW_0.def10 (hPex m)
    have hspn := YELLOW_0.def10 (hPex n)
    exact hspm.2.2.1 _ hspn.1 (fun w hwL hwPm => hspn.2.1 w hwL (prefixSet_mono hmn w hwPm))
  -- Build descending sequence hNat : Nat → TarskiSet in V with hNat 0 = v and
  -- hNat (n + 1) ≪ hNat n / gNat (n + 1)
  have hStep : ∀ (n : Nat) (x : TarskiSet.{u}), x ∈ V →
      ∃ y, y ∈ V ∧ WAYBEL_3.isWayBelow L y (LATTICE3.posetMeet L x (gNat (n + 1))) := by
    intro n x hxV
    have hxgV : LATTICE3.posetMeet L x (gNat (n + 1)) ∈ V :=
      hVF _ ((YELLOW_4.mem_subsetMeet_iff hL.1).mpr
        ⟨x, gNat (n + 1), hVsub x hxV, hgMem (n + 1), hxV, hgInF (n + 1), rfl⟩)
    obtain ⟨y, _, hyV, hywb⟩ := hVopen _ (hVsub _ hxgV) hxgV
    exact ⟨y, hyV, hywb⟩
  let hPair : Nat → { x : TarskiSet.{u} // x ∈ V } :=
    Nat.rec ⟨v, hvV⟩ (fun n prev =>
      ⟨Classical.choose (hStep n prev.1 prev.2),
       (Classical.choose_spec (hStep n prev.1 prev.2)).1⟩)
  let hNat : Nat → TarskiSet.{u} := fun n => (hPair n).1
  have hhV : ∀ n, hNat n ∈ V := fun n => (hPair n).2
  have hhL : ∀ n, hNat n ∈ L.carrier := fun n => hVsub _ (hhV n)
  have hhWb : ∀ n, WAYBEL_3.isWayBelow L (hNat (n + 1))
      (LATTICE3.posetMeet L (hNat n) (gNat (n + 1))) := fun n =>
    (Classical.choose_spec (hStep n (hPair n).1 (hPair n).2)).2
  have hhLeStep : ∀ n, hNat (n + 1) ≤[L] hNat n ∧ hNat (n + 1) ≤[L] gNat (n + 1) := fun n => by
    have hmL := meet_mem hL.1 (hhL n) (hgMem (n + 1))
    have hleM : hNat (n + 1) ≤[L] LATTICE3.posetMeet L (hNat n) (gNat (n + 1)) :=
      WAYBEL_3.th1 hS.2.1 hS.2.2.2 hmL (hhWb n)
    have hsp := (YELLOW_0.th23 hS.2.2.2 hL.1 (hhL n) (hgMem (n + 1)) hmL).mp rfl
    exact ⟨le_trans hS.2.2.1 (hhL (n + 1)) hmL (hhL n) hleM hsp.1,
           le_trans hS.2.2.1 (hhL (n + 1)) hmL (hgMem (n + 1)) hleM hsp.2.1⟩
  have hhAnti : ∀ m n, m ≤ n → hNat n ≤[L] hNat m := by
    intro m n hmn
    induction hmn with
    | refl => exact hS.2.1 _ (hhL m)
    | @step k _ ih =>
      exact le_trans hS.2.2.1 (hhL (k + 1)) (hhL k) (hhL m) (hhLeStep k).1 ih
  let R := AXIOMS.sep L.carrier (fun x => ∃ n : Nat, x = hNat n)
  let O := WAYBEL_0.uparrow L R
  have hOsub : O ⊆ L.carrier := WAYBEL_0.uparrow_sub L R
  have hOne : O ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hvO : v ∈ O := (WAYBEL_0.def16 (hhL 0)).mpr
      ⟨v, hhL 0, hS.2.1 _ (hhL 0), (AXIOMS.sep_iff _ _ _).mpr ⟨hhL 0, 0, rfl⟩⟩
    exact not_mem_empty v (h0 ▸ hvO)
  have hOup : WAYBEL_0.isUpper L O := WAYBEL_0.uparrow_isUpper hS.2.2.1 R
  have hOfilt : WAYBEL_0.isFiltered L O := by
    intro x y hxL hyL hxO hyO
    obtain ⟨rx, hrxL, hrxx, hrxR⟩ := (WAYBEL_0.def16 hxL).mp hxO
    obtain ⟨ry, hryL, hryy, hryR⟩ := (WAYBEL_0.def16 hyL).mp hyO
    obtain ⟨_, nx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hrxR
    obtain ⟨_, ny, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hryR
    let k := max nx ny
    have hkO : hNat k ∈ O := (WAYBEL_0.def16 (hhL k)).mpr
      ⟨hNat k, hhL k, hS.2.1 _ (hhL k), (AXIOMS.sep_iff _ _ _).mpr ⟨hhL k, k, rfl⟩⟩
    exact ⟨hNat k, hhL k, hkO,
      le_trans hS.2.2.1 (hhL k) hrxL hxL (hhAnti nx k (Nat.le_max_left nx ny)) hrxx,
      le_trans hS.2.2.1 (hhL k) hryL hyL (hhAnti ny k (Nat.le_max_right nx ny)) hryy⟩
  have hOfilter : WAYBEL_0.isFilter L O := ⟨hOsub, hOne, hOup, hOfilt⟩
  have hOopen : WAYBEL_6.isOpen L O := by
    intro x hxL hxO
    obtain ⟨r, hrL, hrx, hrR⟩ := (WAYBEL_0.def16 hxL).mp hxO
    obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hrR
    have h1O : hNat (n + 1) ∈ O := (WAYBEL_0.def16 (hhL (n + 1))).mpr
      ⟨hNat (n + 1), hhL (n + 1), hS.2.1 _ (hhL (n + 1)), (AXIOMS.sep_iff _ _ _).mpr ⟨hhL (n + 1), n + 1, rfl⟩⟩
    have hmL := meet_mem hL.1 hrL (hgMem (n + 1))
    have hmx : LATTICE3.posetMeet L (hNat n) (gNat (n + 1)) ≤[L] x :=
      le_trans hS.2.2.1 hmL hrL hxL
        ((YELLOW_0.th23 hS.2.2.2 hL.1 hrL (hgMem (n + 1)) hmL).mp rfl).1 hrx
    have hwb : WAYBEL_3.isWayBelow L (hNat (n + 1)) x :=
      WAYBEL_3.th2 hS.2.2.1 (hhL (n + 1)) (hhL (n + 1)) hmL hxL
        (hS.2.1 _ (hhL (n + 1))) (hhWb n) hmx
    exact ⟨hNat (n + 1), hhL (n + 1), h1O, hwb⟩
  have hOV : O ⊆ V := by
    intro x hxO
    obtain ⟨r, hrL, hrx, hrR⟩ := (WAYBEL_0.def16 (hOsub x hxO)).mp hxO
    obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hrR
    exact hVup _ x hrL (hOsub x hxO) (hhV n) hrx
  have hvO : v ∈ O := (WAYBEL_0.def16 (hhL 0)).mpr
    ⟨v, hhL 0, hS.2.1 _ (hhL 0), (AXIOMS.sep_iff _ _ _).mpr ⟨hhL 0, 0, rfl⟩⟩
  have hFO : F ⊆ O := by
    classical
    -- Build g : ω → L with g(n) = gNat n, apply th32 to get rng g is a GeneratorSet of F
    obtain ⟨g, hgFun, hdomg, happg⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega
      (fun x => if h : x ∈ (ORDINAL1.omega : TarskiSet.{u})
                then gNat (Classical.choose (mem_omega_exists_ofNat h)) else v)
    have hgAt : ∀ n : Nat, FUNCT_1.apply g (ofNat n) = gNat n := fun n => by
      rw [happg _ (ofNat_mem_omega n), dite_eq_left (ofNat_mem_omega n)]
      have heq := Classical.choose_spec (mem_omega_exists_ofNat (ofNat_mem_omega n))
      have hkn : Classical.choose (mem_omega_exists_ofNat (ofNat_mem_omega n)) = n :=
        ofNat_inj heq.symm
      rw [hkn]
    have hgOf : FUNCT_2.isFunctionOf g ORDINAL1.omega L.carrier := by
      refine ⟨⟨hgFun, ?_⟩, fun _ => hdomg, fun h0 => False.elim (hne h0)⟩
      intro p hp
      obtain ⟨x, y, rfl⟩ := hgFun.1 p hp
      have hx : x ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdomg ▸ (RELAT_1.dom_iff g x).mpr ⟨y, hp⟩
      obtain ⟨n, rfl⟩ := mem_omega_exists_ofNat hx
      have hy : y = gNat n := ((FUNCT_1.th1 hgFun.2).mp hp).2.trans (hgAt n)
      exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ hgMem n⟩
    have hgGen : isGeneratorSet L F (RELAT_1.rng g) :=
      th32 hS hne hF hAGen hfL hgOf hrngf0 hgAt
    have hrngSubO : RELAT_1.rng g ⊆ O := by
      intro y hy
      obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hgFun.2).mp hy
      obtain ⟨n, rfl⟩ := mem_omega_exists_ofNat (hdomg ▸ hxdom)
      rw [hgAt n]
      have hle : hNat (n + 1) ≤[L] gNat n :=
        le_trans hS.2.2.1 (hhL (n + 1)) (hgMem (n + 1)) (hgMem n)
          (hhLeStep n).2 (hgAnti n (n + 1) (Nat.le_succ n))
      exact (WAYBEL_0.def16 (hgMem n)).mpr
        ⟨hNat (n + 1), hhL (n + 1), hle, (AXIOMS.sep_iff _ _ _).mpr ⟨hhL (n + 1), n + 1, rfl⟩⟩
    rw [hgGen.2, lm3 hS hOfilter]
    exact th4 hS.2.2.1 (th29 hS hgGen.1 hOsub hOne (th16 hS.2.1 hrngSubO).2)
  exact ⟨O, hOfilter, hOopen, hOV, hvO, hFO⟩

/-- WAYBEL12:34 (Th34, Corollary 3.43.2): For Open upper `V`, non-empty countable `N ⊆ L`,
    and `v ∈ V` with `V "/\" N ⊆ V`, there exists an Open Filter `O` with
    `{v} "/\" N ⊆ O`, `O ⊆ V`, and `v ∈ O`. -/
theorem th34 {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {V N v : TarskiSet.{u}} (hVsub : V ⊆ L.carrier) (hVopen : WAYBEL_6.isOpen L V)
    (hVup : WAYBEL_0.isUpper L V) (hNsub : N ⊆ L.carrier) (hNne : N ≠ (∅ : TarskiSet.{u}))
    (hNcount : CARD_3.isCountable N) (hVN : YELLOW_4.subsetMeet L V N ⊆ V) (hvV : v ∈ V) :
    ∃ O, WAYBEL_0.isFilter L O ∧ WAYBEL_6.isOpen L O ∧
      YELLOW_4.subsetMeet L (TARSKI.singleton v) N ⊆ O ∧ O ⊆ V ∧ v ∈ O := by
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  have hComp : LATTICE3.isCompletePoset L :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hL.2.2 hL.2.1 hlb hcont.2.1
  have hub : YELLOW_0.isUpperBounded L := YELLOW_0.complete_isBounded hComp |>.2
  -- Filter F generated by N: F := uparrow (fininfs N)
  let F := WAYBEL_0.uparrow L (WAYBEL_0.fininfs L N)
  have hFsub : F ⊆ L.carrier := WAYBEL_0.uparrow_sub L _
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨n0, hn0⟩ := XBOOLE_0.th7 hNne
    have hn0F : n0 ∈ F := (WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L N)).2 n0
      ((WAYBEL_0.th50 hS.2.1 hS.2.2.2 hNsub).2 n0 hn0)
    exact not_mem_empty n0 (h0 ▸ hn0F)
  have hFup : WAYBEL_0.isUpper L F := WAYBEL_0.uparrow_isUpper hS.2.2.1 _
  have hFfilt : WAYBEL_0.isFiltered L F := by
    intro x y hxL hyL hxF hyF
    obtain ⟨a, haL, hax, haFin⟩ := (WAYBEL_0.def16 hxL).mp hxF
    obtain ⟨b, hbL, hby, hbFin⟩ := (WAYBEL_0.def16 hyL).mp hyF
    obtain ⟨Y1, hY1f, hY1N, hex1, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp haFin
    obtain ⟨Y2, hY2f, hY2N, hex2, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hbFin
    have hYf : FINSET_1.isFinite (Y1 ∪ Y2) := FINSET_1.union_isFinite hY1f hY2f
    have hYN : Y1 ∪ Y2 ⊆ N := XBOOLE_1.th8 hY1N hY2N
    have hexU : YELLOW_0.exInfOf (Y1 ∪ Y2) L := (YELLOW_0.th17 hComp hS.2.2.2 (Y1 ∪ Y2)).2
    have hspU := YELLOW_0.def10 hexU
    have hUmem : YELLOW_0.inf (Y1 ∪ Y2) L ∈ F :=
      (WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L N)).2 _
        (WAYBEL_0.mem_fininfs_iff.mpr ⟨Y1 ∪ Y2, hYf, hYN, hexU, rfl⟩)
    have hle1 : YELLOW_0.inf (Y1 ∪ Y2) L ≤[L] YELLOW_0.inf Y1 L :=
      (YELLOW_0.def10 hex1).2.2.1 _ hspU.1 (fun w hwL hw1 => hspU.2.1 w hwL ((XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inl hw1)))
    have hle2 : YELLOW_0.inf (Y1 ∪ Y2) L ≤[L] YELLOW_0.inf Y2 L :=
      (YELLOW_0.def10 hex2).2.2.1 _ hspU.1 (fun w hwL hw2 => hspU.2.1 w hwL ((XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inr hw2)))
    exact ⟨YELLOW_0.inf (Y1 ∪ Y2) L, hspU.1, hUmem,
      le_trans hS.2.2.1 hspU.1 haL hxL hle1 hax,
      le_trans hS.2.2.1 hspU.1 hbL hyL hle2 hby⟩
  have hF : WAYBEL_0.isFilter L F := ⟨hFsub, hFne, hFup, hFfilt⟩
  -- Since N ⊆ meetStab L V and meetStab L V is a filter, F ⊆ meetStab L V, hence V / F ⊆ V!
  have hGfilt : WAYBEL_0.isFilter L (meetStab L V) :=
    ⟨lm2 L V, th23 hS hub hVsub, th25 hS.2.2.2 hS.2.2.1 hL.1 hVup, th24 hS.2.2.2 hS.2.2.1 hL.1 V⟩
  have hNG : N ⊆ meetStab L V := by
    intro n hn
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hNsub n hn, fun q hq => ?_⟩
    obtain ⟨w, n', hwL, _, hwV, hn', rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hq
    rw [singleton_iff.mp hn']
    exact hVN _ ((YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨w, n, hwL, hNsub n hn, hwV, hn, rfl⟩)
  have hFG : F ⊆ meetStab L V := by
    rw [lm3 hS hGfilt]
    exact th4 hS.2.2.1 (th29 hS hNsub (lm2 L V) hGfilt.2.1 (th16 hS.2.1 hNG).2)
  have hVF : YELLOW_4.subsetMeet L V F ⊆ V := by
    intro q hq
    obtain ⟨w, z, hwL, hzL, hwV, hzF, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hq
    exact ((AXIOMS.sep_iff _ _ _).mp (hFG z hzF)).2 _
      ((YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨w, z, hwL, hzL, hwV, singleton_iff.mpr rfl, rfl⟩)
  obtain ⟨O, hOfilt, hOopen, hOV, hvO, hFO⟩ :=
    th33 hL hlb hcont hVsub hVopen hVup hF hVF hvV ⟨N, ⟨hNsub, rfl⟩, hNne, hNcount⟩
  have hvNO : YELLOW_4.subsetMeet L (TARSKI.singleton v) N ⊆ O := by
    intro q hq
    obtain ⟨v', n, _, hnL, hv', hnN, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hq
    rw [singleton_iff.mp hv']
    have hnO : n ∈ O := hFO n ((WAYBEL_0.th16 hS.2.1 (WAYBEL_0.fininfs_sub L N)).2 n
      ((WAYBEL_0.th50 hS.2.1 hS.2.2.2 hNsub).2 n hnN))
    have hOO : YELLOW_4.subsetMeet L O O = O := th21 hS hOfilt.1 hOfilt.2.2.1 hOfilt.2.2.2
    rw [← hOO]
    exact (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨v, n, hVsub v hvV, hnL, hvO, hnO, rfl⟩
  exact ⟨O, hOfilt, hOopen, hvNO, hOV, hvO⟩

/-- WAYBEL12:35 (Th35, Corollary 3.43.3): Under the hypotheses of Th34 with `x ∉ V`,
    there exists an irreducible element `p ≥ x` with `p ∉ uparrow ({y} "/\" N)`. -/
theorem th35 {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {V N x y : TarskiSet.{u}} (hVsub : V ⊆ L.carrier) (hVopen : WAYBEL_6.isOpen L V)
    (hVup : WAYBEL_0.isUpper L V) (hNsub : N ⊆ L.carrier) (hNne : N ≠ (∅ : TarskiSet.{u}))
    (hNcount : CARD_3.isCountable N) (hx : x ∈ L.carrier)
    (hVN : YELLOW_4.subsetMeet L V N ⊆ V) (hyV : y ∈ V) (hxV : x ∉ V) :
    ∃ p, p ∈ L.carrier ∧ WAYBEL_6.isIrreducible L p ∧ x ≤[L] p ∧
      p ∉ WAYBEL_0.uparrow L (YELLOW_4.subsetMeet L (TARSKI.singleton y) N) := by
  have hComp : LATTICE3.isCompletePoset L :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hL.2.2 hL.2.1 hlb hcont.2.1
  obtain ⟨O, hOfilt, hOopen, hyNO, hOV, _⟩ :=
    th34 hL hlb hcont hVsub hVopen hVup hNsub hNne hNcount hVN hyV
  have hupSubO : WAYBEL_0.uparrow L (YELLOW_4.subsetMeet L (TARSKI.singleton y) N) ⊆ O := by
    intro q hq
    obtain ⟨w, hwL, hwq, hwM⟩ := (WAYBEL_0.def16 (WAYBEL_0.uparrow_sub L _ q hq)).mp hq
    exact hOfilt.2.2.1 w q hwL (WAYBEL_0.uparrow_sub L _ q hq) (hyNO w hwM) hwq
  have hxO : x ∉ O := fun h => hxV (hOV x h)
  obtain ⟨p, hpL, hxp, hpMax⟩ := WAYBEL_6.th9 hL hComp hOfilt.1 hOfilt.2.2.1 hOopen hx hxO
  have hpIrred : WAYBEL_6.isIrreducible L p := WAYBEL_6.th13 hL hpL hOfilt hpMax
  have hpNotO : p ∉ O := ((XBOOLE_0.def5 _ _ p).mp hpMax.1).2
  exact ⟨p, hpL, hpIrred, hxp, fun h => hpNotO (hupSubO p h)⟩

/-- WAYBEL12:36 (Th36, Corollary 3.43.4): If `∀ n ∈ N, ∀ y, ¬ y ≤ x → ¬ y "/\" n ≤ x`,
    then for every `y` with `¬ y ≤ x`, there is an irreducible `p ≥ x` with
    `p ∉ uparrow ({y} "/\" N)`. -/
theorem th36 {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {x N y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hNsub : N ⊆ L.carrier)
    (hNne : N ≠ (∅ : TarskiSet.{u})) (hNcount : CARD_3.isCountable N)
    (hcond : ∀ n z, n ∈ L.carrier → z ∈ L.carrier → ¬ (z ≤[L] x) → n ∈ N →
      ¬ (LATTICE3.posetMeet L z n ≤[L] x))
    (hy : y ∈ L.carrier) (hnyx : ¬ (y ≤[L] x)) :
    ∃ p, p ∈ L.carrier ∧ WAYBEL_6.isIrreducible L p ∧ x ≤[L] p ∧
      p ∉ WAYBEL_0.uparrow L (YELLOW_4.subsetMeet L (TARSKI.singleton y) N) := by
  let V := SUBSET_1.compl L.carrier (WAYBEL_0.downarrowPt L x)
  have hVsub : V ⊆ L.carrier := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
  have hVopen : WAYBEL_6.isOpen L V := compl_downarrow_isOpen ⟨hL.1, hL.2.2⟩ hcont hx
  have hVup : WAYBEL_0.isUpper L V := by
    intro a b haL hbL haV hab
    refine (XBOOLE_0.def5 _ _ b).mpr ⟨hbL, fun hbD => ?_⟩
    have hax : a ≤[L] x := le_trans hL.2.2.2.1 haL hbL hx hab ((WAYBEL_0.th17 hx hbL).mp hbD)
    exact ((XBOOLE_0.def5 _ _ a).mp haV).2 ((WAYBEL_0.th17 hx haL).mpr hax)
  have hVN : YELLOW_4.subsetMeet L V N ⊆ V := by
    intro q hq
    obtain ⟨v, n, hvL, hnL, hvV, hnN, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hq
    have hnvx : ¬ (v ≤[L] x) := fun h => ((XBOOLE_0.def5 _ _ v).mp hvV).2 ((WAYBEL_0.th17 hx hvL).mpr h)
    have hnm := hcond n v hnL hvL hnvx hnN
    have hmL := meet_mem hL.1 hvL hnL
    exact (XBOOLE_0.def5 _ _ _).mpr ⟨hmL, fun h => hnm ((WAYBEL_0.th17 hx hmL).mp h)⟩
  have hyV : y ∈ V := (XBOOLE_0.def5 _ _ y).mpr ⟨hy, fun h => hnyx ((WAYBEL_0.th17 hx hy).mp h)⟩
  have hxV : x ∉ V := fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 ((WAYBEL_0.th17 hx hx).mpr (hL.2.2.1 _ hx))
  exact th35 hL hlb hcont hVsub hVopen hVup hNsub hNne hNcount hx hVN hyV hxV

/-- WAYBEL12:def 4: an element `u` of `L` is dense iff `∀ v ≠ Bottom L, u "/\" v ≠ Bottom L`. -/
def isDenseElem (L : ORDERS_2.RelStr.{u}) (u : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ L.carrier → v ≠ YELLOW_0.Bottom L →
    LATTICE3.posetMeet L u v ≠ YELLOW_0.Bottom L

/-- Cluster registration: in an upper-bounded semilattice, `Top L` is dense. -/
theorem Top_isDenseElem {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) : isDenseElem L (YELLOW_0.Top L) := by
  intro v hvL hvne
  rw [top_meet_eq hS hub hvL]
  exact hvne

/-- Cluster registration: existence of a dense element in an upper-bounded semilattice. -/
theorem exists_denseElem {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) :
    ∃ u, u ∈ L.carrier ∧ isDenseElem L u :=
  ⟨YELLOW_0.Top L, top_mem hub hS.2.2.2, Top_isDenseElem hS hub⟩

/-- WAYBEL12:37 (unlabeled): in a non-trivial bounded semilattice, every dense element is `≠ Bottom L`. -/
theorem th37 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hb : YELLOW_0.isBounded L)
    (hnt : ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧ a ≠ b)
    {x : TarskiSet.{u}} (_hx : x ∈ L.carrier) (hd : isDenseElem L x) :
    x ≠ YELLOW_0.Bottom L := by
  intro hxeq
  have htopNeBot : YELLOW_0.Top L ≠ YELLOW_0.Bottom L := by
    intro heq
    obtain ⟨a, b, ha, hb', hab⟩ := hnt
    have haEq : a = YELLOW_0.Bottom L :=
      le_antisymm hS.2.2.2 ha (bottom_mem hb.1 hS.2.2.2)
        (heq ▸ YELLOW_0.th45 hb.2 hS.2.2.2 ha) (YELLOW_0.th44 hb.1 hS.2.2.2 ha)
    have hbEq : b = YELLOW_0.Bottom L :=
      le_antisymm hS.2.2.2 hb' (bottom_mem hb.1 hS.2.2.2)
        (heq ▸ YELLOW_0.th45 hb.2 hS.2.2.2 hb') (YELLOW_0.th44 hb.1 hS.2.2.2 hb')
    exact hab (haEq.trans hbEq.symm)
  have h1 := hd (YELLOW_0.Top L) (top_mem hb.2 hS.2.2.2) htopNeBot
  rw [hxeq, YELLOW_4.posetMeet_comm hS.2.2.2 hS.1 (bottom_mem hb.1 hS.2.2.2)
        (top_mem hb.2 hS.2.2.2),
      top_meet_eq hS hb.2 (bottom_mem hb.1 hS.2.2.2)] at h1
  exact h1 rfl

/-- WAYBEL12:def 5: a subset `D` of `L` is dense iff every `d ∈ D` is dense. -/
def isDenseSubset (L : ORDERS_2.RelStr.{u}) (D : TarskiSet.{u}) : Prop :=
  ∀ d, d ∈ L.carrier → d ∈ D → isDenseElem L d

/-- WAYBEL12:38 (Th38): in an upper-bounded semilattice, `{Top L}` is dense. -/
theorem th38 {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) :
    isDenseSubset L (TARSKI.singleton (YELLOW_0.Top L)) :=
  fun _ _ hd => singleton_iff.mp hd ▸ Top_isDenseElem hS hub

/-- Cluster registration: existence of a non-empty finite countable dense subset of an upper-bounded semilattice. -/
theorem exists_denseSubset {L : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hub : YELLOW_0.isUpperBounded L) :
    ∃ D, D ⊆ L.carrier ∧ D ≠ (∅ : TarskiSet.{u}) ∧ FINSET_1.isFinite D ∧
      CARD_3.isCountable D ∧ isDenseSubset L D :=
  ⟨TARSKI.singleton (YELLOW_0.Top L),
   fun _ h => singleton_iff.mp h ▸ top_mem hub hS.2.2.2,
   fun h0 => not_mem_empty _ (h0 ▸ singleton_iff.mpr rfl),
   FINSET_1.singleton_isFinite _,
   CARD_3.finite_isCountable (FINSET_1.singleton_isFinite _),
   th38 hS hub⟩

/-- WAYBEL12:39 (Th39, Corollary 3.43.6): In a lower-bounded continuous LATTICE, for a non-empty
    countable dense `D` and `u ≠ Bottom L`, there is an irreducible `p ≠ Top L` with
    `p ∉ uparrow ({u} "/\" D)`. -/
theorem th39 {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {D u : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDcount : CARD_3.isCountable D) (hDdense : isDenseSubset L D)
    (hu : u ∈ L.carrier) (hune : u ≠ YELLOW_0.Bottom L) :
    ∃ p, p ∈ L.carrier ∧ WAYBEL_6.isIrreducible L p ∧ p ≠ YELLOW_0.Top L ∧
      p ∉ WAYBEL_0.uparrow L (YELLOW_4.subsetMeet L (TARSKI.singleton u) D) := by
  have hComp : LATTICE3.isCompletePoset L :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hL.2.2 hL.2.1 hlb hcont.2.1
  have hub : YELLOW_0.isUpperBounded L := (YELLOW_0.complete_isBounded hComp).2
  have hbotMem := bottom_mem hlb hL.2.2.2.2
  have hcond : ∀ n z, n ∈ L.carrier → z ∈ L.carrier → ¬ (z ≤[L] YELLOW_0.Bottom L) → n ∈ D →
      ¬ (LATTICE3.posetMeet L z n ≤[L] YELLOW_0.Bottom L) := by
    intro n z hnL hzL hnz hnD hle
    have hzne : z ≠ YELLOW_0.Bottom L := fun h => hnz (by rw [h]; exact hL.2.2.1 _ hbotMem)
    have hne0 := hDdense n hnL hnD z hzL hzne
    rw [YELLOW_4.posetMeet_comm hL.2.2.2.2 hL.1 hnL hzL] at hne0
    have hmL := meet_mem hL.1 hzL hnL
    exact hne0 (le_antisymm hL.2.2.2.2 hmL hbotMem hle (YELLOW_0.th44 hlb hL.2.2.2.2 hmL))
  have hnu : ¬ (u ≤[L] YELLOW_0.Bottom L) := fun h =>
    hune (le_antisymm hL.2.2.2.2 hu hbotMem h (YELLOW_0.th44 hlb hL.2.2.2.2 hu))
  obtain ⟨p, hpL, hpIrred, _, hpNotUp⟩ :=
    th36 hL hlb hcont hbotMem hDsub hDne hDcount hcond hu hnu
  have hpNeTop : p ≠ YELLOW_0.Top L := by
    intro hpeq
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hMne : YELLOW_4.subsetMeet L (TARSKI.singleton u) D ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      not_mem_empty _ (h0 ▸ (YELLOW_4.mem_subsetMeet_iff hL.1).mpr
        ⟨u, d, hu, hDsub d hdD, singleton_iff.mpr rfl, hdD, rfl⟩)
    exact hpNotUp (hpeq ▸ th9 hub hL.2.2.2.2 (YELLOW_4.subsetMeet_sub L _ _) hMne)
  exact ⟨p, hpL, hpIrred, hpNeTop, hpNotUp⟩

/-! ## Application to Sober Locally-Compact Spaces (Th40–Th44, Def6) -/

private theorem compl_compl_eq {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    SUBSET_1.compl X (SUBSET_1.compl X A) = A := by
  apply set_eq; intro x
  unfold SUBSET_1.compl
  rw [XBOOLE_0.def5, XBOOLE_0.def5]
  exact ⟨fun ⟨hxX, hnot⟩ => Classical.byContradiction fun hxA => hnot ⟨hxX, hxA⟩,
         fun hxA => ⟨hA x hxA, fun ⟨_, h⟩ => h hxA⟩⟩

private theorem compl_inter_eq_union {X A B : TarskiSet.{u}} :
    SUBSET_1.compl X (A ∩ B) = SUBSET_1.compl X A ∪ SUBSET_1.compl X B := by
  apply set_eq; intro x
  unfold SUBSET_1.compl
  rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
  constructor
  · rintro ⟨hxX, hnot⟩
    by_cases hxA : x ∈ A
    · exact Or.inr ⟨hxX, fun hxB => hnot ⟨hxA, hxB⟩⟩
    · exact Or.inl ⟨hxX, hxA⟩
  · rintro (⟨hxX, hxA⟩ | ⟨hxX, hxB⟩)
    · exact ⟨hxX, fun ⟨h, _⟩ => hxA h⟩
    · exact ⟨hxX, fun ⟨_, h⟩ => hxB h⟩

private theorem topology_complete_LATTICE {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology) ∧
      LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) := by
  let L := YELLOW_1.InclPoset T.topology
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset T.topology
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := by intro he; unfold STRUCT_0.isEmpty at he; exact not_mem_empty T.carrier (he ▸ hT.1)
  have hComp : LATTICE3.isCompletePoset L := by
    refine YELLOW_0.th53 fun X hX => ?_
    have hXsub : X ⊆ ZFMISC_1.bool T.carrier := fun U hU => T.topology_family U (hX U hU)
    have hUopen : TARSKI.union X ∈ T.topology := hT.2.1 X hXsub hX
    refine (YELLOW_0.th15 hP.2.2 X).mpr ⟨TARSKI.union X, hUopen, ?_, ?_⟩
    · intro U hUL hUX
      exact YELLOW_1.InclPoset_le.mpr ⟨hUL, hUopen, fun x hx => (TARSKI.def4 X x).mpr ⟨U, hx, hUX⟩⟩
    · intro B hBL hB
      refine YELLOW_1.InclPoset_le.mpr ⟨hUopen, hBL, fun x hx => ?_⟩
      obtain ⟨U, hxU, hUX⟩ := (TARSKI.def4 X x).mp hx
      exact (YELLOW_1.InclPoset_le.mp (hB U (hX U hUX) hUX)).2.2 x hxU
  have hSup : LATTICE3.withSuprema L :=
    (YELLOW_0.th20 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).1
  have hInf : LATTICE3.withInfima L :=
    (YELLOW_0.th21 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).2
  exact ⟨⟨hInf, hSup, hP⟩, hComp⟩

private theorem topology_meet_eq_inter {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {U V : TarskiSet.{u}} (hU : U ∈ T.topology) (hV : V ∈ T.topology) :
    LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) U V = U ∩ V := by
  have hUV : U ∩ V ∈ T.topology := hT.2.2 U V ((ZFMISC_1.def1 _ _).mp (T.topology_family U hU)) ((ZFMISC_1.def1 _ _).mp (T.topology_family V hV)) hU hV
  have hL := (topology_complete_LATTICE hT).1
  have hmL := meet_mem hL.1 hU hV
  have hsp := (YELLOW_0.th23 hL.2.2.2.2 hL.1 hU hV hmL).mp rfl
  have h1 : LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) U V ⊆ U ∩ V :=
    XBOOLE_1.th19 (YELLOW_1.InclPoset_le.mp hsp.1).2.2 (YELLOW_1.InclPoset_le.mp hsp.2.1).2.2
  have h2 : U ∩ V ⊆ LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) U V :=
    (YELLOW_1.InclPoset_le.mp (hsp.2.2 (U ∩ V) hUV
      (YELLOW_1.InclPoset_le.mpr ⟨hUV, hU, XBOOLE_1.th17⟩)
      (YELLOW_1.InclPoset_le.mpr ⟨hUV, hV, fun _ h => ((XBOOLE_0.def4 U V _).mp h).2⟩))).2.2
  exact subset_antisymm h1 h2

private theorem topology_Bottom {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    YELLOW_0.Bottom (YELLOW_1.InclPoset T.topology) = (∅ : TarskiSet.{u}) := by
  have hL := (topology_complete_LATTICE hT).1
  have hlb : YELLOW_0.isLowerBounded (YELLOW_1.InclPoset T.topology) :=
    ⟨(∅ : TarskiSet.{u}), PRE_TOPC.th1 hT, fun U hU _ =>
      YELLOW_1.InclPoset_le.mpr ⟨PRE_TOPC.th1 hT, hU, XBOOLE_1.th2⟩⟩
  have hbotMem := bottom_mem hlb hL.2.2.2.2
  have hle := YELLOW_0.th44 hlb hL.2.2.2.2 (PRE_TOPC.th1 hT)
  exact subset_antisymm (YELLOW_1.InclPoset_le.mp hle).2.2 XBOOLE_1.th2

private theorem topology_Top {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    YELLOW_0.Top (YELLOW_1.InclPoset T.topology) = T.carrier := by
  have hL := (topology_complete_LATTICE hT).1
  have hub : YELLOW_0.isUpperBounded (YELLOW_1.InclPoset T.topology) :=
    ⟨T.carrier, hT.1, fun U hU _ =>
      YELLOW_1.InclPoset_le.mpr ⟨hU, hT.1, (ZFMISC_1.def1 _ _).mp (T.topology_family U hU)⟩⟩
  have htopMem := top_mem hub hL.2.2.2.2
  have hle := YELLOW_0.th45 hub hL.2.2.2.2 hT.1
  exact subset_antisymm ((ZFMISC_1.def1 _ _).mp (T.topology_family _ htopMem))
    (YELLOW_1.InclPoset_le.mp hle).2.2

/-- WAYBEL12:40 (Th40): If `A = B` is open in `T` and `B'` is irreducible, then `A` is
    irreducible in `InclPoset T.topology`. -/
theorem th40 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (_hA : A ∈ (YELLOW_1.InclPoset T.topology).carrier)
    (hB : B ⊆ T.carrier) (hAB : A = B)
    (hIrred : YELLOW_8.isIrreducible T (SUBSET_1.compl T.carrier B)) :
    WAYBEL_6.isIrreducible (YELLOW_1.InclPoset T.topology) A := by
  intro X Y hX hY hEq
  rw [topology_meet_eq_inter hT hX hY, hAB] at hEq
  have hXsub : X ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family X hX)
  have hYsub : Y ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family Y hY)
  have hXcCl : PRE_TOPC.isClosed T (SUBSET_1.compl T.carrier X) := by
    change PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier X))
    rwa [compl_compl_eq hXsub]
  have hYcCl : PRE_TOPC.isClosed T (SUBSET_1.compl T.carrier Y) := by
    change PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier Y))
    rwa [compl_compl_eq hYsub]
  have hU : SUBSET_1.compl T.carrier B =
      SUBSET_1.compl T.carrier X ∪ SUBSET_1.compl T.carrier Y := by
    rw [hEq, compl_inter_eq_union]
  rcases hIrred.2.2.2 _ _ (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1)
      (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) hXcCl hYcCl hU with h1 | h2
  · left; rw [hAB, ← compl_compl_eq hXsub]; change SUBSET_1.compl T.carrier (T.carrier \ X) = B; rw [h1, compl_compl_eq hB]
  · right; rw [hAB, ← compl_compl_eq hYsub]; change SUBSET_1.compl T.carrier (T.carrier \ Y) = B; rw [h2, compl_compl_eq hB]

/-- WAYBEL12:41 (Th41): For `A = B ∈ T.topology` with `A ≠ Top (InclPoset T.topology)`,
    `A` is irreducible in `InclPoset T.topology` iff `B'` is irreducible in `T`. -/
theorem th41 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ (YELLOW_1.InclPoset T.topology).carrier)
    (hB : B ⊆ T.carrier) (hAB : A = B)
    (hAneTop : A ≠ YELLOW_0.Top (YELLOW_1.InclPoset T.topology)) :
    WAYBEL_6.isIrreducible (YELLOW_1.InclPoset T.topology) A ↔
      YELLOW_8.isIrreducible T (SUBSET_1.compl T.carrier B) := by
  refine ⟨fun hIrred => ?_, th40 hT hA hB hAB⟩
  have hBneT : B ≠ T.carrier := by rw [← hAB, ← topology_Top hT]; exact hAneTop
  have hBcNe : SUBSET_1.compl T.carrier B ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    apply hBneT
    apply subset_antisymm hB
    intro x hxT
    exact Classical.byContradiction fun hxB =>
      not_mem_empty x (h0 ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxT, hxB⟩)
  have hBcSub : SUBSET_1.compl T.carrier B ⊆ T.carrier := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
  have hBcCl : PRE_TOPC.isClosed T (SUBSET_1.compl T.carrier B) := by
    change PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier B))
    rw [compl_compl_eq hB, ← hAB]; exact hA
  refine ⟨hBcNe, hBcSub, hBcCl, fun S1 S2 hS1 hS2 hS1cl hS2cl hEq => ?_⟩
  have hXopen : SUBSET_1.compl T.carrier S1 ∈ T.topology := hS1cl
  have hYopen : SUBSET_1.compl T.carrier S2 ∈ T.topology := hS2cl
  have hAeq : A = LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology)
      (SUBSET_1.compl T.carrier S1) (SUBSET_1.compl T.carrier S2) := by
    rw [topology_meet_eq_inter hT hXopen hYopen, hAB]
    apply set_eq; intro x
    have hxEq : x ∈ SUBSET_1.compl T.carrier B ↔ x ∈ S1 ∪ S2 := by rw [hEq]
    unfold SUBSET_1.compl; rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
    constructor
    · intro hxB
      have hxT := hB x hxB
      have hnotU : x ∉ S1 ∪ S2 := fun h => ((XBOOLE_0.def5 _ _ x).mp (hxEq.mpr h)).2 hxB
      exact ⟨⟨hxT, fun h1 => hnotU ((XBOOLE_0.def3 S1 S2 x).mpr (Or.inl h1))⟩,
             ⟨hxT, fun h2 => hnotU ((XBOOLE_0.def3 S1 S2 x).mpr (Or.inr h2))⟩⟩
    · rintro ⟨⟨hxT, h1⟩, ⟨_, h2⟩⟩
      exact Classical.byContradiction fun hxB =>
        ((XBOOLE_0.def3 S1 S2 x).mp (hxEq.mp ((XBOOLE_0.def5 _ _ x).mpr ⟨hxT, hxB⟩))).elim h1 h2
  rcases hIrred _ _ hXopen hYopen hAeq with h1 | h2
  · left; rw [← compl_compl_eq hS1, h1, hAB]
  · right; rw [← compl_compl_eq hS2, h2, hAB]

/-- WAYBEL12:42 (Th42): For `A = B ∈ T.topology`, `A` is dense in `InclPoset T.topology` iff
    `B` is everywhere_dense in `T`. -/
theorem th42 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ (YELLOW_1.InclPoset T.topology).carrier)
    (hB : B ⊆ T.carrier) (hAB : A = B) :
    isDenseElem (YELLOW_1.InclPoset T.topology) A ↔ TOPS_3.isEverywhereDense T B := by
  have hBopen : PRE_TOPC.isOpen T B := hAB ▸ hA
  have hBot := topology_Bottom hT
  have hEdIffDense : TOPS_3.isEverywhereDense T B ↔ TOPS_1.isDense T B := by
    constructor
    · intro hed
      have hInt : TOPS_1.Int T B = B := (TOPS_1.th23 hT hB).1 hBopen
      have h1 := (TOPS_3.th35 (X := T) (A := B)).mp hed
      rw [hInt] at h1; exact h1
    · intro hd
      have hInt : TOPS_1.Int T B = B := (TOPS_1.th23 hT hB).1 hBopen
      exact (TOPS_3.th35 (X := T) (A := B)).mpr (hInt.symm ▸ hd)
  rw [hEdIffDense, TOPS_1.th45 hT]
  constructor
  · intro hA_d Q _ hQne hQopen hmiss
    have hne := hA_d Q hQopen (hBot.symm ▸ hQne)
    rw [topology_meet_eq_inter hT hA hQopen, hAB, hBot] at hne
    exact hne hmiss
  · intro hB_d Q hQopen hQne
    rw [topology_meet_eq_inter hT hA hQopen, hAB, hBot]
    have hQsub : Q ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family Q hQopen)
    exact hB_d Q hQsub (hBot ▸ hQne) hQopen

/-- WAYBEL12:43 (Th43, Corollary 3.43.8): In a non-empty locally-compact `T`, for a countable
    non-empty dense open family `D` and non-empty open `O`, there exists an irreducible
    subset `A` of `T` such that `∀ V ∈ D, A ∩ O meets V`. -/
theorem th43 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hlc : WAYBEL_3.isLocallyCompact T) {D O : TarskiSet.{u}}
    (hDsub : D ⊆ ZFMISC_1.bool T.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDcount : CARD_3.isCountable D) (hDdense : isDenseFamily T D)
    (hDopen : TOPS_2.isOpenFamily T D)
    (hOsub : O ⊆ T.carrier) (hOne : O ≠ (∅ : TarskiSet.{u})) (hOopen : PRE_TOPC.isOpen T O) :
    ∃ A, YELLOW_8.isIrreducible T A ∧ ∀ V, V ∈ D → ¬ XBOOLE_0.misses (A ∩ O) V := by
  let L := YELLOW_1.InclPoset T.topology
  have ⟨hL, hComp⟩ := topology_complete_LATTICE hT
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hComp).1
  have hcont : WAYBEL_3.isContinuous L := WAYBEL_3.th42 hT hlc
  have hDL : D ⊆ L.carrier := fun V hV => hDopen V hV
  have hDdenseL : isDenseSubset L D := fun V hVL hVD =>
    (th42 hT hVL ((ZFMISC_1.def1 _ _).mp (hDsub V hVD)) rfl).mpr (by
      have hVsub := (ZFMISC_1.def1 _ _).mp (hDsub V hVD)
      have hInt : TOPS_1.Int T V = V := (TOPS_1.th23 hT hVsub).1 hVL
      exact (TOPS_3.th35 (X := T) (A := V)).mpr (hInt.symm ▸ hDdense V hVsub hVD))
  have hOneBot : O ≠ YELLOW_0.Bottom L := (topology_Bottom hT).symm ▸ hOne
  obtain ⟨p, hpL, hpIrred, hpNeTop, hpNotUp⟩ :=
    th39 hL hlb hcont hDL hDne hDcount hDdenseL hOopen hOneBot
  have hpSub : p ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family p hpL)
  have hAIrred : YELLOW_8.isIrreducible T (SUBSET_1.compl T.carrier p) :=
    (th41 hT hpL hpSub rfl hpNeTop).mp hpIrred
  refine ⟨SUBSET_1.compl T.carrier p, hAIrred, fun V hVD hmiss => ?_⟩
  have hVL : V ∈ L.carrier := hDopen V hVD
  -- If (T  p) ∩ O misses V, then O ∩ V ⊆ p, so p ∈ uparrow ({O} / D)!
  have hOVp : O ∩ V ⊆ p := fun x hx => by
    have ⟨hxO, hxV⟩ := (XBOOLE_0.def4 O V x).mp hx
    exact Classical.byContradiction fun hxp =>
      not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr
        ⟨(XBOOLE_0.def4 _ _ x).mpr ⟨(XBOOLE_0.def5 _ _ x).mpr ⟨hOsub x hxO, hxp⟩, hxO⟩, hxV⟩)
  have hOVmem : LATTICE3.posetMeet L O V ∈ YELLOW_4.subsetMeet L (TARSKI.singleton O) D :=
    (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨O, V, hOopen, hVL, singleton_iff.mpr rfl, hVD, rfl⟩
  have hle : LATTICE3.posetMeet L O V ≤[L] p := by
    rw [topology_meet_eq_inter hT hOopen hVL]
    exact YELLOW_1.InclPoset_le.mpr ⟨hT.2.2 O V hOsub ((ZFMISC_1.def1 _ _).mp (T.topology_family V hVL)) hOopen hVL, hpL, hOVp⟩
  exact hpNotUp ((WAYBEL_0.def16 hpL).mpr
    ⟨LATTICE3.posetMeet L O V, meet_mem hL.1 hOopen hVL, hle, hOVmem⟩)

/-- WAYBEL12:def 6 (redefinition): `T` is Baire iff every countable family of open dense
    subsets of `T` has dense intersection. -/
theorem def6 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    YELLOW_8.isBaire T ↔
      ∀ F, F ⊆ ZFMISC_1.bool T.carrier → CARD_3.isCountable F →
        (∀ S, S ∈ F → PRE_TOPC.isOpen T S ∧ TOPS_1.isDense T S) →
        TOPS_1.isDense T (SETFAM_1.Intersect T.carrier F) := by
  constructor
  · intro hBaire F hFsub hFc hFod
    refine hBaire F hFsub hFc fun S hSF => ?_
    have hSsub := (ZFMISC_1.def1 _ _).mp (hFsub S hSF)
    have hInt : TOPS_1.Int T S = S := (TOPS_1.th23 hT hSsub).1 (hFod S hSF).1
    exact (TOPS_3.th35 (X := T) (A := S)).mpr (hInt.symm ▸ (hFod S hSF).2)
  · intro hOpen F hFsub hFc hFed
    let F1 := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun S => ∃ A, A ∈ F ∧ S = TOPS_1.Int T A)
    have hF1sub : F1 ⊆ ZFMISC_1.bool T.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    -- F1 is countable since it is the image of F under Int
    obtain ⟨g, hgFun, hdomg, happg⟩ := FUNCT_1.sch_Lambda F (fun A => TOPS_1.Int T A)
    have hF1img : F1 ⊆ RELAT_1.image g F := by
      intro S hS
      obtain ⟨_, A, hAF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hS
      exact (FUNCT_1.def6 hgFun.2).mpr ⟨A, hdomg.symm ▸ hAF, hAF, (happg A hAF).symm⟩
    have hF1c : CARD_3.isCountable F1 :=
      th1 ((CARD_1.th66 F1 F).mpr ⟨g, hgFun, hF1img⟩) hFc
    have hF1od : ∀ S, S ∈ F1 → PRE_TOPC.isOpen T S ∧ TOPS_1.isDense T S := by
      intro S hS
      obtain ⟨_, A, hAF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hS
      exact ⟨TOPS_1.Int_isOpen hT A, (TOPS_3.th35 (X := T) (A := A)).mp (hFed A hAF)⟩
    have hIntSub : SETFAM_1.Intersect T.carrier F1 ⊆ SETFAM_1.Intersect T.carrier F := by
      by_cases hF0 : F = (∅ : TarskiSet.{u})
      · subst hF0
        have hF10 : F1 = (∅ : TarskiSet.{u}) := set_eq fun S =>
          ⟨fun hS => by obtain ⟨_, A, hA, _⟩ := (AXIOMS.sep_iff _ _ _).mp hS; exact False.elim (not_mem_empty A hA),
           fun h => False.elim (not_mem_empty S h)⟩
        rw [hF10, SETFAM_1.def9_empty]
      · have hF1ne : F1 ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          obtain ⟨A, hAF⟩ := XBOOLE_0.th7 hF0
          have hAsub := (ZFMISC_1.def1 _ _).mp (hFsub A hAF)
          have hmem : TOPS_1.Int T A ∈ F1 := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 _ _).mpr (XBOOLE_1.th1 (TOPS_1.th16 hAsub) hAsub), A, hAF, rfl⟩
          exact not_mem_empty _ (h0 ▸ hmem)
        rw [SETFAM_1.def9 hF1ne, SETFAM_1.def9 hF0]
        intro x hx
        refine (SETFAM_1.def1 hF0).mpr fun A hAF => ?_
        have hAsub := (ZFMISC_1.def1 _ _).mp (hFsub A hAF)
        have hIntIn : TOPS_1.Int T A ∈ F1 := (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 _ _).mpr (XBOOLE_1.th1 (TOPS_1.th16 hAsub) hAsub), A, hAF, rfl⟩
        exact TOPS_1.th16 hAsub x ((SETFAM_1.def1 hF1ne).mp hx _ hIntIn)
    exact TOPS_1.th44 (hOpen F1 hF1sub hF1c hF1od) hIntSub

/-- WAYBEL12:44 (unlabeled, Corollary 3.43.10 — Baire Category Theorem):
    Every sober locally-compact topological space is a Baire space. -/
theorem th44 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hSober : YELLOW_8.isSober T) (hlc : WAYBEL_3.isLocallyCompact T) :
    YELLOW_8.isBaire T := by
  refine (def6 hT).mpr fun F hFsub hFc hFod => ?_
  by_cases hF0 : F = (∅ : TarskiSet.{u})
  · rw [hF0, SETFAM_1.def9_empty]
    exact subset_antisymm (PRE_TOPC.Cl_isSubset T T.carrier) (PRE_TOPC.th18 (fun _ h => h))
  · refine (TOPS_1.th45 hT).mpr fun Q hQsub hQne hQopen hmiss => ?_
    have hFdense : isDenseFamily T F := fun X _ hXF => (hFod X hXF).2
    have hFopen : TOPS_2.isOpenFamily T F := fun X hXF => (hFod X hXF).1
    obtain ⟨A, hAIrred, hAmeets⟩ := th43 hT hlc hFsub hF0 hFc hFdense hFopen hQsub hQne hQopen
    obtain ⟨p, hpT, hpDense, _⟩ := hSober A hAIrred.2.1 hAIrred
    have hAcl : A = PRE_TOPC.Cl T (TARSKI.singleton p) := YELLOW_8.th16 hpT hAIrred.2.2.1 hpDense
    -- For every V ∈ F, since Q ∩ V is open and meets A = Cl {p}, we must have p ∈ Q ∩ V!
    have hpIn : ∀ V, V ∈ F → p ∈ Q ∧ p ∈ V := by
      intro V hVF
      have hVopen : PRE_TOPC.isOpen T V := (hFod V hVF).1
      have hQVopen : PRE_TOPC.isOpen T (Q ∩ V) := hT.2.2 Q V hQsub ((ZFMISC_1.def1 _ _).mp (hFsub V hVF)) hQopen hVopen
      have hQVsub : Q ∩ V ⊆ T.carrier := fun x hx => hQsub x ((XBOOLE_0.def4 Q V x).mp hx).1
      have hNotMiss : ¬ XBOOLE_0.misses A (Q ∩ V) := fun hm =>
        hAmeets V hVF (set_eq fun x =>
          ⟨fun hx => by
            have ⟨h1, hxV⟩ := (XBOOLE_0.def4 _ _ x).mp hx
            have ⟨hxA, hxQ⟩ := (XBOOLE_0.def4 _ _ x).mp h1
            exact hm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, (XBOOLE_0.def4 _ _ x).mpr ⟨hxQ, hxV⟩⟩,
           fun hx => False.elim (not_mem_empty x hx)⟩)
      have hpQV : p ∈ Q ∩ V := Classical.byContradiction fun hnp => by
        have hSubC : TARSKI.singleton p ⊆ SUBSET_1.compl T.carrier (Q ∩ V) := fun x hx =>
          (XBOOLE_0.def5 _ _ x).mpr ⟨singleton_iff.mp hx ▸ hpT, singleton_iff.mp hx ▸ hnp⟩
        have hClC : PRE_TOPC.isClosed T (SUBSET_1.compl T.carrier (Q ∩ V)) := by
          change PRE_TOPC.isOpen T (SUBSET_1.compl T.carrier (SUBSET_1.compl T.carrier (Q ∩ V)))
          rwa [compl_compl_eq hQVsub]
        have hAC : A ⊆ SUBSET_1.compl T.carrier (Q ∩ V) :=
          hAcl ▸ TOPS_1.th5 (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) hClC hSubC
        exact hNotMiss (set_eq fun x =>
          ⟨fun hx => by
            have ⟨hxA, hxQV⟩ := (XBOOLE_0.def4 _ _ x).mp hx
            exact False.elim (((XBOOLE_0.def5 _ _ x).mp (hAC x hxA)).2 hxQV),
           fun hx => False.elim (not_mem_empty x hx)⟩)
      exact (XBOOLE_0.def4 Q V p).mp hpQV
    obtain ⟨V0, hV0F⟩ := XBOOLE_0.th7 hF0
    have hpQ : p ∈ Q := (hpIn V0 hV0F).1
    have hpInt : p ∈ SETFAM_1.Intersect T.carrier F := by
      rw [SETFAM_1.def9 hF0]
      exact (SETFAM_1.def1 hF0).mpr fun V hVF => (hpIn V hVF).2
    exact not_mem_empty p (hmiss ▸ (XBOOLE_0.def4 _ _ p).mpr ⟨hpInt, hpQ⟩)

end WAYBEL12
