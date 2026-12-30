module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.PARTFUN1
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDERS_1
public import MizarCCL.EQREL_1
public import MizarCCL.REALSET1
public import MizarCCL.STRUCT_0
public import MizarCCL.LATTICES

@[expose] public section

namespace FILTER_0

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality (fun x => ⟨h1 x, h2 x⟩)

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem join_mem_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr a b ∈ L.carrier :=
  LATTICES.join_mem hL.1 ha hb

private theorem meet_mem_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr a b ∈ L.carrier :=
  LATTICES.meet_mem hL.1 ha hb

private theorem le_refl_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a a :=
  LATTICES.le_refl hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha

private theorem le_trans_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr a b) (h2 : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr a c :=
  LATTICES.th7 hL.2.2.1 ha hb hc h1 h2

private theorem le_antisymm_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr a b) (h2 : LATTICES.le L.toJoinSemiLattStr b a) :
    a = b :=
  LATTICES.th8 hL.2.1 ha hb h1 h2

private theorem le_join_left {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a b) :=
  LATTICES.th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.1 hL.2.2.2.2.1 ha hb

private theorem le_join_right {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr b (LATTICES.join L.toJoinSemiLattStr a b) := by
  rw [hL.2.1 a b ha hb]; exact le_join_left hL hb ha

private theorem meet_le_left {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a :=
  LATTICES.th6 hL.2.2.2.1 hL.2.2.2.2.1 ha hb

private theorem meet_le_right {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) b := by
  rw [hL.2.2.2.2.1 a b ha hb]; exact meet_le_left hL hb ha

private theorem meet_idem_l {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr a a = a :=
  (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha ha).mp (le_refl_l hL ha)

private theorem pair_mem_fst {A B p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A B) : XTUPLE_0.fst p ∈ A := by
  rcases (ZFMISC_1.def2 A B p).mp hp with ⟨a, b, ha, _, rfl⟩
  rw [XTUPLE_0.fst_pair]; exact ha

private theorem pair_mem_snd {A B p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A B) : XTUPLE_0.snd p ∈ B := by
  rcases (ZFMISC_1.def2 A B p).mp hp with ⟨a, b, _, hb, rfl⟩
  rw [XTUPLE_0.snd_pair]; exact hb

-- ============================================================================
-- Section 1: Order Monotonicity in Lattices (Th1 - Th7)
-- ============================================================================

/-- Mizar `FILTER_0:1`: `p [= q → r \/ p [= r \/ q`. -/
theorem th1 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hJAss : LATTICES.isJoinAssociative L.toJoinSemiLattStr)
    (hJC : LATTICES.isJoinCommutative L.toJoinSemiLattStr)
    (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    (hJA : LATTICES.isJoinAbsorbing L) (hMA : LATTICES.isMeetAbsorbing L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (hpq : LATTICES.le L.toJoinSemiLattStr p q) :
    LATTICES.le L.toJoinSemiLattStr
      (LATTICES.join L.toJoinSemiLattStr r p) (LATTICES.join L.toJoinSemiLattStr r q) := by
  have hrp := @LATTICES.join_mem L.toJoinSemiLattStr hne _ _ hr hp
  have hrq := @LATTICES.join_mem L.toJoinSemiLattStr hne _ _ hr hq
  have hrr : LATTICES.join L.toJoinSemiLattStr r r = r := LATTICES.le_refl hne hMA hJA hMC hr
  unfold LATTICES.le at hpq ⊢
  calc LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr r p) (LATTICES.join L.toJoinSemiLattStr r q)
      = LATTICES.join L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr p (LATTICES.join L.toJoinSemiLattStr r q)) :=
          (hJAss r p _ hr hp hrq).symm
    _ = LATTICES.join L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr p r) q) := by
          rw [hJAss p r q hp hr hq]
    _ = LATTICES.join L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr r p) q) := by
          rw [hJC p r hp hr]
    _ = LATTICES.join L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr p q)) := by
          rw [← hJAss r p q hr hp hq]
    _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr r r) q := by
          rw [hpq, hJAss r r q hr hr hq]
    _ = LATTICES.join L.toJoinSemiLattStr r q := by rw [hrr]

/-- Mizar `FILTER_0:2`: `p [= r → p /\ q [= r`. -/
theorem th2 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (hpr : LATTICES.le L.toJoinSemiLattStr p r) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) r :=
  le_trans_l hL (meet_mem_l hL hp hq) hp hr (meet_le_left hL hp hq) hpr

/-- Mizar `FILTER_0:3`: `p [= r → p [= q \/ r`. -/
theorem th3 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (hpr : LATTICES.le L.toJoinSemiLattStr p r) :
    LATTICES.le L.toJoinSemiLattStr p (LATTICES.join L.toJoinSemiLattStr q r) :=
  le_trans_l hL hp hr (join_mem_l hL hq hr) hpr (le_join_right hL hq hr)

/-- Mizar `FILTER_0:4`: `a [= b ∧ c [= d → a \/ c [= b \/ d`. -/
theorem th4 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hJC : LATTICES.isJoinCommutative L.toJoinSemiLattStr)
    (hJAss : LATTICES.isJoinAssociative L.toJoinSemiLattStr)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hcd : LATTICES.le L.toJoinSemiLattStr c d) :
    LATTICES.le L.toJoinSemiLattStr
      (LATTICES.join L.toJoinSemiLattStr a c) (LATTICES.join L.toJoinSemiLattStr b d) := by
  have hbd := @LATTICES.join_mem L.toJoinSemiLattStr hne _ _ hb hd
  unfold LATTICES.le at hab hcd ⊢
  calc LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a c) (LATTICES.join L.toJoinSemiLattStr b d)
      = LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr c (LATTICES.join L.toJoinSemiLattStr b d)) :=
          (hJAss a c _ ha hc hbd).symm
    _ = LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr c (LATTICES.join L.toJoinSemiLattStr d b)) := by
          rw [hJC b d hb hd]
    _ = LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr c d) b) := by
          rw [hJAss c d b hc hd hb]
    _ = LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr b d) := by
          rw [hcd, hJC d b hd hb]
    _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) d := hJAss a b d ha hb hd
    _ = LATTICES.join L.toJoinSemiLattStr b d := by rw [hab]

/-- Mizar `FILTER_0:5`: `a [= b ∧ c [= d → a /\ c [= b /\ d`. -/
theorem th5 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : LATTICES.isMeetAbsorbing L) (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    (hJA : LATTICES.isJoinAbsorbing L) (hMAss : LATTICES.isMeetAssociative L.toMeetSemiLattStr)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hcd : LATTICES.le L.toJoinSemiLattStr c d) :
    LATTICES.le L.toJoinSemiLattStr
      (LATTICES.meet L.toMeetSemiLattStr a c) (LATTICES.meet L.toMeetSemiLattStr b d) := by
  have hac := @LATTICES.meet_mem L.toMeetSemiLattStr hne _ _ ha hc
  have hbd := @LATTICES.meet_mem L.toMeetSemiLattStr hne _ _ hb hd
  have hab' := (LATTICES.th4 hMA hJA ha hb).mp hab
  have hcd' := (LATTICES.th4 hMA hJA hc hd).mp hcd
  refine (LATTICES.th4 hMA hJA hac hbd).mpr ?_
  calc LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a c) (LATTICES.meet L.toMeetSemiLattStr b d)
      = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr c (LATTICES.meet L.toMeetSemiLattStr b d)) :=
          (hMAss a c _ ha hc hbd).symm
    _ = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr c (LATTICES.meet L.toMeetSemiLattStr d b)) := by
          rw [hMC b d hb hd]
    _ = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr c d) b) := by
          rw [hMAss c d b hc hd hb]
    _ = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c) := by
          rw [hcd', hMC c b hc hb]
    _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) c := hMAss a b c ha hb hc
    _ = LATTICES.meet L.toMeetSemiLattStr a c := by rw [hab']

/-- Mizar `FILTER_0:6`: `a [= c ∧ b [= c → a \/ b [= c`. -/
theorem th6 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hJA : LATTICES.isJoinAbsorbing L) (hJC : LATTICES.isJoinCommutative L.toJoinSemiLattStr)
    (hJAss : LATTICES.isJoinAssociative L.toJoinSemiLattStr)
    (hMA : LATTICES.isMeetAbsorbing L) (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hac : LATTICES.le L.toJoinSemiLattStr a c) (hbc : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) c := by
  have h := th4 hne hJC hJAss ha hc hb hc hac hbc
  have hcc : LATTICES.join L.toJoinSemiLattStr c c = c := LATTICES.le_refl hne hMA hJA hMC hc
  rw [hcc] at h
  exact h

/-- Mizar `FILTER_0:7`: `a [= b ∧ a [= c → a [= b /\ c`. -/
theorem th7 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : LATTICES.isMeetAbsorbing L) (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    (hJA : LATTICES.isJoinAbsorbing L) (hMAss : LATTICES.isMeetAssociative L.toMeetSemiLattStr)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hac : LATTICES.le L.toJoinSemiLattStr a c) :
    LATTICES.le L.toJoinSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c) := by
  have h := th5 hne hMA hMC hJA hMAss ha hb ha hc hab hac
  have haa : LATTICES.meet L.toMeetSemiLattStr a a = a :=
    (LATTICES.th4 hMA hJA ha ha).mp (LATTICES.le_refl hne hMA hJA hMC ha)
  rw [haa] at h
  exact h

-- ============================================================================
-- Section 2: Filters, Principal Filters, Ultrafilters (Mode 1, Def 1-5 & Th8-Th26)
-- ============================================================================

/-- Mizar `FILTER_0:mode 1`: `Filter of L` = non-empty meet-closed final subset of `L`. -/
def isFilter (L : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ L.carrier ∧ F ≠ (∅ : TarskiSet.{u}) ∧ LATTICES.isMeetClosed L F ∧ LATTICES.isFinal L F

/-- Mizar `FILTER_0:8`: `S is Filter of L ↔ ∀ p q ∈ L, (p ∈ S ∧ q ∈ S ↔ p /\ q ∈ S)`. -/
theorem th8 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {S : TarskiSet.{u}} (hSsub : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u})) :
    isFilter L S ↔
      ∀ p q, p ∈ L.carrier → q ∈ L.carrier →
        (p ∈ S ∧ q ∈ S ↔ LATTICES.meet L.toMeetSemiLattStr p q ∈ S) := by
  constructor
  · rintro ⟨_, _, hmc, hfin⟩ p q hp hq
    exact ⟨fun ⟨hpS, hqS⟩ => hmc p q hp hq hpS hqS,
           fun hpq => ⟨hfin _ p (meet_mem_l hL hp hq) hp (meet_le_left hL hp hq) hpq,
                       hfin _ q (meet_mem_l hL hp hq) hq (meet_le_right hL hp hq) hpq⟩⟩
  · intro hall
    refine ⟨hSsub, hSne, fun p q hp hq hpS hqS => (hall p q hp hq).mp ⟨hpS, hqS⟩,
            fun p q hp hq hpq hpS => ?_⟩
    have hm : LATTICES.meet L.toMeetSemiLattStr p q = p :=
      (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hp hq).mp hpq
    exact ((hall p q hp hq).mpr (hm.symm ▸ hpS)).2

/-- Mizar `FILTER_0:9`: standard filter characterization (closed under meets and upwards). -/
theorem th9 {L : LATTICES.LattStr.{u}} {D : TarskiSet.{u}}
    (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    isFilter L D ↔
      (∀ p q, p ∈ L.carrier → q ∈ L.carrier → p ∈ D → q ∈ D →
        LATTICES.meet L.toMeetSemiLattStr p q ∈ D) ∧
      (∀ p q, p ∈ L.carrier → q ∈ L.carrier → p ∈ D →
        LATTICES.le L.toJoinSemiLattStr p q → q ∈ D) :=
  ⟨fun ⟨_, _, hmc, hfin⟩ => ⟨hmc, fun p q hp hq hpD hpq => hfin p q hp hq hpq hpD⟩,
   fun ⟨hmc, hfin⟩ => ⟨hDsub, hDne, hmc, fun p q hp hq hpq hpD => hfin p q hp hq hpD hpq⟩⟩

/-- Mizar `FILTER_0:10`: `p ∈ H → p \/ q ∈ H ∧ q \/ p ∈ H`. -/
theorem th10 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {H p q : TarskiSet.{u}} (hH : isFilter L H) (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (hpH : p ∈ H) :
    LATTICES.join L.toJoinSemiLattStr p q ∈ H ∧ LATTICES.join L.toJoinSemiLattStr q p ∈ H :=
  ⟨hH.2.2.2 p _ hp (join_mem_l hL hp hq) (le_join_left hL hp hq) hpH,
   hH.2.2.2 p _ hp (join_mem_l hL hq hp) (le_join_right hL hq hp) hpH⟩

/-- Mizar `FILTER_0:11`: if `L` is upper-bounded, `Top L ∈ H` for every filter `H`. -/
theorem th11 {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {H : TarskiSet.{u}} (hH : isFilter L H) :
    LATTICES.Top L.toJoinSemiLattStr ∈ H := by
  rcases XBOOLE_0.th7 hH.2.1 with ⟨p, hpH⟩
  have hp := hH.1 p hpH
  have hT := (LATTICES.Top_spec hUB).1
  exact hH.2.2.2 p _ hp hT (LATTICES.th19 hUB hp) hpH

/-- Mizar `FILTER_0:12`: if `L` is upper-bounded, `{Top L}` is a filter of `L`. -/
theorem th12 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    isFilter L (TARSKI.singleton (LATTICES.Top L.toJoinSemiLattStr)) := by
  have hT := (LATTICES.Top_spec hUB).1
  have hsub : TARSKI.singleton (LATTICES.Top L.toJoinSemiLattStr) ⊆ L.carrier :=
    fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ hT
  have hne : TARSKI.singleton (LATTICES.Top L.toJoinSemiLattStr) ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (TARSKI.def1 _ _).mpr rfl)
  refine ⟨hsub, hne, fun p q _ _ hp hq => ?_, fun p q _ hq hpq hp => ?_⟩
  · rw [(TARSKI.def1 _ p).mp hp, (TARSKI.def1 _ q).mp hq, meet_idem_l hL hT]
    exact (TARSKI.def1 _ _).mpr rfl
  · rw [(TARSKI.def1 _ p).mp hp] at hpq
    rw [le_antisymm_l hL hT hq hpq (LATTICES.th19 hUB hq)]
    exact (TARSKI.def1 _ _).mpr rfl

/-- Mizar `FILTER_0:13`: if `{p}` is a filter of `L`, then `L` is upper-bounded. -/
theorem th13 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier)
    (hF : isFilter L (TARSKI.singleton p)) :
    LATTICES.isUpperBounded L.toJoinSemiLattStr := by
  refine ⟨p, hp, fun q hq => ?_⟩
  have h1 : LATTICES.join L.toJoinSemiLattStr p q ∈ TARSKI.singleton p :=
    (th10 hL hF hp hq ((TARSKI.def1 p p).mpr rfl)).1
  have hpq : LATTICES.join L.toJoinSemiLattStr p q = p := (TARSKI.def1 p _).mp h1
  exact ⟨hpq, (hL.2.1 q p hq hp).trans hpq⟩

/-- Mizar `FILTER_0:14`: `L.carrier` is a filter of `L`. -/
theorem th14 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    isFilter L L.carrier :=
  ⟨TARSKI.subset_refl L.carrier, hL.1,
   fun _ _ hp hq _ _ => meet_mem_l hL hp hq,
   fun _ _ _ hq _ _ => hq⟩

/-- Mizar `FILTER_0:def 1`: `<.L.) = the carrier of L`. -/
def topFilter (L : LATTICES.LattStr.{u}) : TarskiSet.{u} := L.carrier

/-- Mizar `FILTER_0:def 2`: principal filter `<.p.) = { q ∈ L : p [= q }`. -/
noncomputable def principalFilter (L : LATTICES.LattStr.{u}) (p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L.carrier (fun q => LATTICES.le L.toJoinSemiLattStr p q))

/-- Mizar `FILTER_0:15`: `q ∈ <.p.) ↔ p [= q` (for `q ∈ L`). -/
theorem th15 {L : LATTICES.LattStr.{u}} {p q : TarskiSet.{u}} (hq : q ∈ L.carrier) :
    q ∈ principalFilter L p ↔ LATTICES.le L.toJoinSemiLattStr p q := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation L.carrier
    (fun q => LATTICES.le L.toJoinSemiLattStr p q))
  unfold principalFilter
  rw [hspec q]
  exact ⟨And.right, fun h => ⟨hq, h⟩⟩

theorem principalFilter_subset (L : LATTICES.LattStr.{u}) (p : TarskiSet.{u}) :
    principalFilter L p ⊆ L.carrier := fun q hq => by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation L.carrier
    (fun q => LATTICES.le L.toJoinSemiLattStr p q))
  exact ((hspec q).mp hq).1

theorem principalFilter_isFilter {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) : isFilter L (principalFilter L p) := by
  have hsub := principalFilter_subset L p
  have hp_mem : p ∈ principalFilter L p := (th15 hp).mpr (le_refl_l hL hp)
  have hne : principalFilter L p ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hp_mem)
  refine ⟨hsub, hne, fun r q hr hq hrF hqF => ?_, fun r q hr hq hrq hrF => ?_⟩
  · exact (th15 (meet_mem_l hL hr hq)).mpr
      (th7 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 hp hr hq
        ((th15 hr).mp hrF) ((th15 hq).mp hqF))
  · exact (th15 hq).mpr (le_trans_l hL hp hr hq ((th15 hr).mp hrF) hrq)

/-- Mizar `FILTER_0:16`: `p ∈ <.p.) ∧ p \/ q ∈ <.p.) ∧ q \/ p ∈ <.p.)`. -/
theorem th16 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p q : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    p ∈ principalFilter L p ∧
    LATTICES.join L.toJoinSemiLattStr p q ∈ principalFilter L p ∧
    LATTICES.join L.toJoinSemiLattStr q p ∈ principalFilter L p := by
  have hp_mem : p ∈ principalFilter L p := (th15 hp).mpr (le_refl_l hL hp)
  exact ⟨hp_mem, th10 hL (principalFilter_isFilter hL hp) hp hq hp_mem⟩

/-- Mizar `FILTER_0:17`: if `L` is lower-bounded, `<.L.) = <.Bottom L.)`. -/
theorem th17 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    topFilter L = principalFilter L (LATTICES.Bottom L.toMeetSemiLattStr) := by
  apply TARSKI.extensionality; intro x
  exact ⟨fun hx => (th15 hx).mpr (LATTICES.th16 hL hLB hx),
         fun hx => principalFilter_subset L _ x hx⟩

/-- Mizar `FILTER_0:def 3`: `F is being_ultrafilter`. -/
def isUltrafilter (L : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) : Prop :=
  F ≠ L.carrier ∧ ∀ H, isFilter L H → F ⊆ H → H ≠ L.carrier → F = H

/-- Mizar `FILTER_0:18`: in a lower-bounded lattice, every proper filter extends to an ultrafilter (Zorn's lemma). -/
theorem th18 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {F : TarskiSet.{u}} (hF : isFilter L F) (hFne : F ≠ L.carrier) :
    ∃ H, isFilter L H ∧ F ⊆ H ∧ isUltrafilter L H := by
  rcases hLB with ⟨bot, hbot, hbot_spec⟩
  have hbot_not_in : ∀ G, isFilter L G → G ≠ L.carrier → bot ∉ G := by
    intro G hG hGne hbotG
    apply hGne
    apply TARSKI.extensionality; intro x
    refine ⟨hG.1 x, fun hx => ?_⟩
    have hle : LATTICES.le L.toJoinSemiLattStr bot x :=
      (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hbot hx).mpr (hbot_spec x hx).1
    exact hG.2.2.2 bot x hbot hx hle hbotG
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool L.carrier)
    (fun A => F ⊆ A ∧ isFilter L A ∧ A ≠ L.carrier) with ⟨X, hX⟩
  have hFinX : F ∈ X := (hX F).mpr ⟨(ZFMISC_1.def1 L.carrier F).mpr hF.1, TARSKI.subset_refl F, hF, hFne⟩
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hFinX)
  have hZorn : ∀ Z, Z ⊆ X → ORDINAL1.isCLinear Z → ∃ Y, Y ∈ X ∧ ∀ X1, X1 ∈ Z → X1 ⊆ Y := by
    intro Z hZX hZlin
    let U := TARSKI.union (Z ∪ TARSKI.singleton F)
    have hUsub : U ⊆ L.carrier := by
      intro x hx
      rcases (TARSKI.def4 _ x).mp hx with ⟨A, hxA, hAZ⟩
      rcases (XBOOLE_0.def3 _ _ A).mp hAZ with hA | hA
      · exact ((hX A).mp (hZX A hA)).2.2.1.1 x hxA
      · rw [(TARSKI.def1 F A).mp hA] at hxA; exact hF.1 x hxA
    have hFU : F ⊆ U := fun x hx =>
      (TARSKI.def4 _ x).mpr ⟨F, hx, (XBOOLE_0.def3 _ _ F).mpr (Or.inr ((TARSKI.def1 F F).mpr rfl))⟩
    have hUne : U ≠ (∅ : TarskiSet.{u}) := by
      rcases XBOOLE_0.th7 hF.2.1 with ⟨a, ha⟩
      exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hFU a ha)
    have hUfilt : isFilter L U := by
      refine (th8 hL hUsub hUne).mpr fun p q hp hq => ⟨?_, ?_⟩
      · rintro ⟨hpU, hqU⟩
        rcases (TARSKI.def4 _ p).mp hpU with ⟨A, hpA, hAZ⟩
        rcases (TARSKI.def4 _ q).mp hqU with ⟨B, hqB, hBZ⟩
        have hcomp : A ⊆ B ∨ B ⊆ A := by
          rcases (XBOOLE_0.def3 _ _ A).mp hAZ with hA | hA
          · rcases (XBOOLE_0.def3 _ _ B).mp hBZ with hB | hB
            · exact hZlin A B hA hB
            · rw [(TARSKI.def1 F B).mp hB]; exact Or.inr ((hX A).mp (hZX A hA)).2.1
          · rw [(TARSKI.def1 F A).mp hA]
            rcases (XBOOLE_0.def3 _ _ B).mp hBZ with hB | hB
            · exact Or.inl ((hX B).mp (hZX B hB)).2.1
            · rw [(TARSKI.def1 F B).mp hB]; exact Or.inl (TARSKI.subset_refl F)
        rcases hcomp with hAB | hBA
        · have hBf : isFilter L B := by
            rcases (XBOOLE_0.def3 _ _ B).mp hBZ with hB | hB
            · exact ((hX B).mp (hZX B hB)).2.2.1
            · rw [(TARSKI.def1 F B).mp hB]; exact hF
          exact (TARSKI.def4 _ _).mpr ⟨B, hBf.2.2.1 p q hp hq (hAB p hpA) hqB, hBZ⟩
        · have hAf : isFilter L A := by
            rcases (XBOOLE_0.def3 _ _ A).mp hAZ with hA | hA
            · exact ((hX A).mp (hZX A hA)).2.2.1
            · rw [(TARSKI.def1 F A).mp hA]; exact hF
          exact (TARSKI.def4 _ _).mpr ⟨A, hAf.2.2.1 p q hp hq hpA (hBA q hqB), hAZ⟩
      · intro hpqU
        rcases (TARSKI.def4 _ _).mp hpqU with ⟨A, hpqA, hAZ⟩
        have hAf : isFilter L A := by
          rcases (XBOOLE_0.def3 _ _ A).mp hAZ with hA | hA
          · exact ((hX A).mp (hZX A hA)).2.2.1
          · rw [(TARSKI.def1 F A).mp hA]; exact hF
        have ⟨hpA, hqA⟩ := ((th8 hL hAf.1 hAf.2.1).mp hAf p q hp hq).mpr hpqA
        exact ⟨(TARSKI.def4 _ p).mpr ⟨A, hpA, hAZ⟩, (TARSKI.def4 _ q).mpr ⟨A, hqA, hAZ⟩⟩
    have hUproper : U ≠ L.carrier := by
      intro hEq
      have hbotU : bot ∈ U := hEq.symm ▸ hbot
      rcases (TARSKI.def4 _ bot).mp hbotU with ⟨A, hbotA, hAZ⟩
      rcases (XBOOLE_0.def3 _ _ A).mp hAZ with hA | hA
      · have hAX := ((hX A).mp (hZX A hA)).2.2
        exact hbot_not_in A hAX.1 hAX.2 hbotA
      · rw [(TARSKI.def1 F A).mp hA] at hbotA
        exact hbot_not_in F hF hFne hbotA
    refine ⟨U, (hX U).mpr ⟨(ZFMISC_1.def1 L.carrier U).mpr hUsub, hFU, hUfilt, hUproper⟩,
      fun A hAZ x hxA => (TARSKI.def4 _ x).mpr ⟨A, hxA, (XBOOLE_0.def3 _ _ A).mpr (Or.inl hAZ)⟩⟩
  rcases ORDERS_1.th65 hXne hZorn with ⟨H, hHX, hHmax⟩
  rcases ((hX H).mp hHX).2 with ⟨hFH, hHfilt, hHproper⟩
  refine ⟨H, hHfilt, hFH, hHproper, fun G hG hHG hGproper => ?_⟩
  by_cases hEq : H = G
  · exact hEq
  · exfalso
    have hGX : G ∈ X := (hX G).mpr ⟨(ZFMISC_1.def1 L.carrier G).mpr hG.1,
      XBOOLE_1.th1 hFH hHG, hG, hGproper⟩
    exact hHmax G hGX (fun h => hEq h.symm) hHG

/-- Mizar `FILTER_0:19`: `(∃ r ∈ L, p /\ r ≠ p) → <.p.) ≠ L.carrier`. -/
theorem th19 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier)
    (hex : ∃ r, r ∈ L.carrier ∧ LATTICES.meet L.toMeetSemiLattStr p r ≠ p) :
    principalFilter L p ≠ L.carrier := by
  rcases hex with ⟨r, hr, hne⟩
  intro hEq
  have hrp : r ∈ principalFilter L p := hEq.symm ▸ hr
  exact hne ((LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hp hr).mp ((th15 hr).mp hrp))

/-- Mizar `FILTER_0:20`: in a lower-bounded lattice, if `p ≠ Bottom L`, there is an ultrafilter containing `p`. -/
theorem th20 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hpne : p ≠ LATTICES.Bottom L.toMeetSemiLattStr) :
    ∃ H, isFilter L H ∧ p ∈ H ∧ isUltrafilter L H := by
  have hbot := (LATTICES.Bottom_spec hLB).1
  have hne : principalFilter L p ≠ L.carrier :=
    th19 hL hp ⟨LATTICES.Bottom L.toMeetSemiLattStr, hbot, by
      rw [(LATTICES.Bottom_spec hLB).2 p hp |>.2]; exact hpne.symm⟩
  rcases th18 hL hLB (principalFilter_isFilter hL hp) hne with ⟨H, hH, hsub, hU⟩
  exact ⟨H, hH, hsub p ((th16 hL hp hp).1), hU⟩

theorem filterGen_exists {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    ∃ F, isFilter L F ∧ D ⊆ F ∧ ∀ H, isFilter L H → D ⊆ H → F ⊆ H := by
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool L.carrier)
    (fun Z => isFilter L Z ∧ D ⊆ Z) with ⟨X, hX⟩
  have hLX : L.carrier ∈ X :=
    (hX L.carrier).mpr ⟨(ZFMISC_1.def1 L.carrier L.carrier).mpr (TARSKI.subset_refl _), th14 hL, hDsub⟩
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hLX)
  let F := SETFAM_1.meet X
  have hDF : D ⊆ F := fun x hx =>
    (SETFAM_1.def1 hXne).mpr fun Z hZX => ((hX Z).mp hZX).2.2 x hx
  have hFsub : F ⊆ L.carrier := fun x hx =>
    (SETFAM_1.def1 hXne).mp hx L.carrier hLX
  have hFne : F ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hDne with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hDF a ha)
  have hFfilt : isFilter L F := by
    refine (th8 hL hFsub hFne).mpr fun p q hp hq => ⟨?_, ?_⟩
    · rintro ⟨hpF, hqF⟩
      exact (SETFAM_1.def1 hXne).mpr fun Z hZX =>
        ((hX Z).mp hZX).2.1.2.2.1 p q hp hq
          ((SETFAM_1.def1 hXne).mp hpF Z hZX) ((SETFAM_1.def1 hXne).mp hqF Z hZX)
    · intro hpqF
      refine ⟨(SETFAM_1.def1 hXne).mpr fun Z hZX => ?_,
              (SETFAM_1.def1 hXne).mpr fun Z hZX => ?_⟩
      · have hZf := ((hX Z).mp hZX).2.1
        exact (((th8 hL hZf.1 hZf.2.1).mp hZf p q hp hq).mpr ((SETFAM_1.def1 hXne).mp hpqF Z hZX)).1
      · have hZf := ((hX Z).mp hZX).2.1
        exact (((th8 hL hZf.1 hZf.2.1).mp hZf p q hp hq).mpr ((SETFAM_1.def1 hXne).mp hpqF Z hZX)).2
  refine ⟨F, hFfilt, hDF, fun H hH hDH x hxF => ?_⟩
  have hHX : H ∈ X := (hX H).mpr ⟨(ZFMISC_1.def1 L.carrier H).mpr hH.1, hH, hDH⟩
  exact (SETFAM_1.def1 hXne).mp hxF H hHX

/-- Mizar `FILTER_0:def 4`: filter generated by a non-empty subset `D`, `<.D.)`. -/
noncomputable def filterGen (L : LATTICES.LattStr.{u}) (D : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ F, isFilter L F ∧ D ⊆ F ∧ ∀ H, isFilter L H → D ⊆ H → F ⊆ H
    then Classical.choose h else (∅ : TarskiSet.{u})

theorem def4 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    isFilter L (filterGen L D) ∧ D ⊆ filterGen L D ∧
      ∀ H, isFilter L H → D ⊆ H → filterGen L D ⊆ H := by
  classical
  have hex := filterGen_exists hL hDsub hDne
  unfold filterGen
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem filterGen_unique {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D F : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hF : isFilter L F) (hDF : D ⊆ F) (hmin : ∀ H, isFilter L H → D ⊆ H → F ⊆ H) :
    F = filterGen L D := by
  have hs := def4 hL hDsub hDne
  exact subset_antisymm (hmin _ hs.1 hs.2.1) (hs.2.2 F hF hDF)

/-- Mizar `FILTER_0:21`: `<.F.) = F` for a filter `F`. -/
theorem th21 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) : filterGen L F = F :=
  (filterGen_unique hL hF.1 hF.2.1 hF (TARSKI.subset_refl F) (fun _ _ h => h)).symm

/-- Mizar `FILTER_0:22`: `D1 ⊆ D2 → <.D1.) ⊆ <.D2.)`. -/
theorem th22 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 : TarskiSet.{u}} (h1sub : D1 ⊆ L.carrier) (h1ne : D1 ≠ (∅ : TarskiSet.{u}))
    (h2sub : D2 ⊆ L.carrier) (h2ne : D2 ≠ (∅ : TarskiSet.{u})) (h12 : D1 ⊆ D2) :
    filterGen L D1 ⊆ filterGen L D2 := by
  have s1 := def4 hL h1sub h1ne
  have s2 := def4 hL h2sub h2ne
  exact s1.2.2 _ s2.1 (XBOOLE_1.th1 h12 s2.2.1)

/-- Mizar `FILTER_0:23`: `p ∈ D → <.p.) ⊆ <.D.)`. -/
theorem th23 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D p : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hpD : p ∈ D) : principalFilter L p ⊆ filterGen L D := by
  have s := def4 hL hDsub hDne
  intro q hq
  have hqL := principalFilter_subset L p q hq
  exact s.1.2.2.2 p q (hDsub p hpD) hqL ((th15 hqL).mp hq) (s.2.1 p hpD)

/-- Mizar `FILTER_0:24`: `D = {p} → <.D.) = <.p.)`. -/
theorem th24 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hD : D = TARSKI.singleton p) :
    filterGen L D = principalFilter L p := by
  have hDsub : D ⊆ L.carrier := fun x hx => ((TARSKI.def1 p x).mp (hD ▸ hx)) ▸ hp
  have hpD : p ∈ D := hD ▸ (TARSKI.def1 p p).mpr rfl
  have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hpD)
  have s := def4 hL hDsub hDne
  refine subset_antisymm (s.2.2 _ (principalFilter_isFilter hL hp) ?_) (th23 hL hDsub hDne hpD)
  intro x hx
  rw [(TARSKI.def1 p x).mp (hD ▸ hx)]
  exact (th16 hL hp hp).1

/-- Mizar `FILTER_0:25`: if `Bottom L ∈ D`, then `<.D.) = <.L.) ∧ <.D.) = L.carrier`. -/
theorem th25 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hbotD : LATTICES.Bottom L.toMeetSemiLattStr ∈ D) :
    filterGen L D = topFilter L ∧ filterGen L D = L.carrier := by
  have h1 : filterGen L D = L.carrier := by
    refine subset_antisymm (def4 hL hDsub hDne).1.1 ?_
    have h17 : L.carrier = principalFilter L (LATTICES.Bottom L.toMeetSemiLattStr) := th17 hL hLB
    rw [h17]
    exact th23 hL hDsub hDne hbotD
  exact ⟨h1, h1⟩

/-- Mizar `FILTER_0:26`: if `Bottom L ∈ F`, then `F = <.L.) ∧ F = L.carrier`. -/
theorem th26 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {F : TarskiSet.{u}} (hF : isFilter L F)
    (hbotF : LATTICES.Bottom L.toMeetSemiLattStr ∈ F) :
    F = topFilter L ∧ F = L.carrier := by
  have h := th25 hL hLB hF.1 hF.2.1 hbotF
  rw [th21 hL hF] at h
  exact h

/-- Mizar `FILTER_0:def 5`: `F is prime`. -/
def isPrime (L : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier →
    (LATTICES.join L.toJoinSemiLattStr p q ∈ F ↔ p ∈ F ∨ q ∈ F)

-- ============================================================================
-- Section 3: Implicative Lattices & Boolean Lattices (Def 6-8 & Th27-Th47)
-- ============================================================================

/-- Mizar `FILTER_0:27`: in a Boolean lattice, `p` \/ q` is the relative pseudo-complement `p => q`. -/
theorem th27 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) (hB : LATTICES.isBoolean L)
    {p q : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr
      (LATTICES.meet L.toMeetSemiLattStr p (LATTICES.join L.toJoinSemiLattStr (LATTICES.compl L p) q)) q ∧
    ∀ r, r ∈ L.carrier →
      LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r) q →
      LATTICES.le L.toJoinSemiLattStr r (LATTICES.join L.toJoinSemiLattStr (LATTICES.compl L p) q) := by
  rcases hB with ⟨⟨hLB, hUB⟩, hC, hD⟩
  have hpc := (LATTICES.compl_spec hC hp).1
  constructor
  · have h1 : LATTICES.meet L.toMeetSemiLattStr p (LATTICES.join L.toJoinSemiLattStr (LATTICES.compl L p) q) =
        LATTICES.meet L.toMeetSemiLattStr p q := calc
      LATTICES.meet L.toMeetSemiLattStr p (LATTICES.join L.toJoinSemiLattStr (LATTICES.compl L p) q)
        = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr p (LATTICES.compl L p))
            (LATTICES.meet L.toMeetSemiLattStr p q) := hD p (LATTICES.compl L p) q hp hpc hq
      _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.Bottom L.toMeetSemiLattStr)
            (LATTICES.meet L.toMeetSemiLattStr p q) := by
            rw [hL.2.2.2.2.1 p (LATTICES.compl L p) hp hpc, LATTICES.th20 hC hp]
      _ = LATTICES.meet L.toMeetSemiLattStr p q := LATTICES.th14 hL hLB (meet_mem_l hL hp hq)
    rw [h1]
    exact meet_le_right hL hp hq
  · intro r hr hprq
    have h1 : LATTICES.le L.toJoinSemiLattStr
        (LATTICES.meet L.toMeetSemiLattStr (LATTICES.compl L p) r) (LATTICES.compl L p) :=
      meet_le_left hL hpc hr
    have h2 : LATTICES.le L.toJoinSemiLattStr
        (LATTICES.join L.toJoinSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr (LATTICES.compl L p) r)
          (LATTICES.meet L.toMeetSemiLattStr p r))
        (LATTICES.join L.toJoinSemiLattStr (LATTICES.compl L p) q) :=
      th4 hL.1 hL.2.1 hL.2.2.1 (meet_mem_l hL hpc hr) hpc (meet_mem_l hL hp hr) hq h1 hprq
    have h3 : LATTICES.join L.toJoinSemiLattStr
        (LATTICES.meet L.toMeetSemiLattStr (LATTICES.compl L p) r)
        (LATTICES.meet L.toMeetSemiLattStr p r) = r := by
      rw [hL.2.2.2.2.1 (LATTICES.compl L p) r hpc hr, hL.2.2.2.2.1 p r hp hr,
          ← hD r (LATTICES.compl L p) p hr hpc hp, LATTICES.th21 hC hp,
          hL.2.2.2.2.1 r _ hr (LATTICES.Top_spec hUB).1, LATTICES.th17 hL hUB hr]
    rw [h3] at h2
    exact h2

/-- Mizar `FILTER_0:def 6`: `IT is implicative`. -/
def isImplicative (L : LATTICES.LattStr.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier →
    ∃ r, r ∈ L.carrier ∧
      LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r) q ∧
      ∀ r1, r1 ∈ L.carrier →
        LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r1) q →
        LATTICES.le L.toJoinSemiLattStr r1 r

/-- Mizar `FILTER_0:mode 2`: `I_Lattice = implicative Lattice`. -/
def isILattice (L : LATTICES.LattStr.{u}) : Prop :=
  LATTICES.isLattice L ∧ isImplicative L

/-- Mizar `FILTER_0:def 7`: `p => q` (relative pseudo-complement in an implicative lattice). -/
noncomputable def impl (L : LATTICES.LattStr.{u}) (p q : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ r, r ∈ L.carrier ∧
      LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r) q ∧
      ∀ r1, r1 ∈ L.carrier →
        LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r1) q →
        LATTICES.le L.toJoinSemiLattStr r1 r
    then Classical.choose h else (∅ : TarskiSet.{u})

theorem def7 {L : LATTICES.LattStr.{u}} (hI : isILattice L)
    {p q : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    impl L p q ∈ L.carrier ∧
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p (impl L p q)) q ∧
    ∀ r, r ∈ L.carrier →
      LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r) q →
      LATTICES.le L.toJoinSemiLattStr r (impl L p q) := by
  classical
  have hex := hI.2 p q hp hq
  unfold impl; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem impl_unique {L : LATTICES.LattStr.{u}} (hI : isILattice L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r) q)
    (h2 : ∀ r1, r1 ∈ L.carrier →
      LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p r1) q →
      LATTICES.le L.toJoinSemiLattStr r1 r) :
    r = impl L p q := by
  have hs := def7 hI hp hq
  exact le_antisymm_l hI.1 hr hs.1 (hs.2.2 r hr h1) (h2 _ hs.1 hs.2.1)

theorem iLattice_isUpperBounded {L : LATTICES.LattStr.{u}} (hI : isILattice L) :
    LATTICES.isUpperBounded L.toJoinSemiLattStr := by
  rcases XBOOLE_0.th7 hI.1.1 with ⟨i, hi⟩
  have hs := def7 hI hi hi
  refine ⟨impl L i i, hs.1, fun q hq => ?_⟩
  have hle : LATTICES.le L.toJoinSemiLattStr q (impl L i i) :=
    hs.2.2 q hq (meet_le_left hI.1 hi hq)
  exact ⟨(hI.1.2.1 _ q hs.1 hq).trans hle, hle⟩

/-- Mizar `FILTER_0:28`: `i => i = Top I`. -/
theorem th28 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {i : TarskiSet.{u}} (hi : i ∈ I.carrier) :
    impl I i i = LATTICES.Top I.toJoinSemiLattStr := by
  have hUB := iLattice_isUpperBounded hI
  have hs := def7 hI hi hi
  refine LATTICES.Top_unique hUB hs.1 fun q hq => ?_
  have hle := hs.2.2 q hq (meet_le_left hI.1 hi hq)
  exact ⟨(hI.1.2.1 _ q hs.1 hq).trans hle, hle⟩

theorem iLattice_isDistributive {I : LATTICES.LattStr.{u}} (hI : isILattice I) :
    LATTICES.isDistributive I := by
  intro a b c ha hb hc
  have hL := hI.1
  have hab := meet_mem_l hL ha hb
  have hac := meet_mem_l hL ha hc
  have hbc := join_mem_l hL hb hc
  have h1 : LATTICES.le I.toJoinSemiLattStr
      (LATTICES.join I.toJoinSemiLattStr (LATTICES.meet I.toMeetSemiLattStr a b)
        (LATTICES.meet I.toMeetSemiLattStr a c))
      (LATTICES.meet I.toMeetSemiLattStr a (LATTICES.join I.toJoinSemiLattStr b c)) := by
    have h1a : LATTICES.le I.toJoinSemiLattStr (LATTICES.meet I.toMeetSemiLattStr a b)
        (LATTICES.meet I.toMeetSemiLattStr a (LATTICES.join I.toJoinSemiLattStr b c)) :=
      th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 ha ha hb hbc
        (le_refl_l hL ha) (le_join_left hL hb hc)
    have h1b : LATTICES.le I.toJoinSemiLattStr (LATTICES.meet I.toMeetSemiLattStr a c)
        (LATTICES.meet I.toMeetSemiLattStr a (LATTICES.join I.toJoinSemiLattStr b c)) :=
      th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 ha ha hc hbc
        (le_refl_l hL ha) (le_join_right hL hb hc)
    exact th6 hL.1 hL.2.2.2.2.2.2 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1
      hab hac (meet_mem_l hL ha hbc) h1a h1b
  have h2 : LATTICES.le I.toJoinSemiLattStr
      (LATTICES.meet I.toMeetSemiLattStr a (LATTICES.join I.toJoinSemiLattStr b c))
      (LATTICES.join I.toJoinSemiLattStr (LATTICES.meet I.toMeetSemiLattStr a b)
        (LATTICES.meet I.toMeetSemiLattStr a c)) := by
    let d := LATTICES.join I.toJoinSemiLattStr
      (LATTICES.meet I.toMeetSemiLattStr a b) (LATTICES.meet I.toMeetSemiLattStr a c)
    have hd : d ∈ I.carrier := join_mem_l hL hab hac
    have hs := def7 hI ha hd
    have hbd : LATTICES.le I.toJoinSemiLattStr b (impl I a d) :=
      hs.2.2 b hb (le_join_left hL hab hac)
    have hcd : LATTICES.le I.toJoinSemiLattStr c (impl I a d) :=
      hs.2.2 c hc (le_join_right hL hab hac)
    have hbcd : LATTICES.le I.toJoinSemiLattStr (LATTICES.join I.toJoinSemiLattStr b c) (impl I a d) :=
      th6 hL.1 hL.2.2.2.2.2.2 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 hb hc hs.1 hbd hcd
    exact le_trans_l hL (meet_mem_l hL ha hbc) (meet_mem_l hL ha hs.1) hd
      (th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 ha ha hbc hs.1
        (le_refl_l hL ha) hbcd)
      hs.2.1
  exact le_antisymm_l hL (meet_mem_l hL ha hbc) (join_mem_l hL hab hac) h2 h1

theorem boolean_isILattice {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B)
    (hB : LATTICES.isBoolean B) : isILattice B :=
  ⟨hL, fun p q hp hq =>
    ⟨LATTICES.join B.toJoinSemiLattStr (LATTICES.compl B p) q,
     join_mem_l hL (LATTICES.compl_spec hB.2.1 hp).1 hq,
     th27 hL hB hp hq⟩⟩

/-- Mizar `FILTER_0:29`: modus ponens for filters: `i ∈ FI ∧ (i => j) ∈ FI → j ∈ FI`. -/
theorem th29 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i j : TarskiSet.{u}} (hFI : isFilter I FI) (hi : i ∈ I.carrier) (hj : j ∈ I.carrier)
    (hiF : i ∈ FI) (hijF : impl I i j ∈ FI) : j ∈ FI := by
  have hs := def7 hI hi hj
  exact hFI.2.2.2 _ j (meet_mem_l hI.1 hi hs.1) hj hs.2.1 (hFI.2.2.1 i _ hi hs.1 hiF hijF)

/-- Mizar `FILTER_0:30`: `j ∈ FI → (i => j) ∈ FI`. -/
theorem th30 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i j : TarskiSet.{u}} (hFI : isFilter I FI) (hi : i ∈ I.carrier) (hj : j ∈ I.carrier)
    (hjF : j ∈ FI) : impl I i j ∈ FI := by
  have hs := def7 hI hi hj
  exact hFI.2.2.2 j _ hj hs.1 (hs.2.2 j hj (meet_le_right hI.1 hi hj)) hjF

/-- Mizar `FILTER_0:def 8`: `D1 /\ D2 = { p /\ q : p ∈ D1 ∧ q ∈ D2 }`. -/
noncomputable def setMeet (L : LATTICES.LattStr.{u}) (D1 D2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L.carrier
    (fun x => ∃ p q, p ∈ D1 ∧ q ∈ D2 ∧ x = LATTICES.meet L.toMeetSemiLattStr p q))

theorem setMeet_mem {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 x : TarskiSet.{u}} (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    x ∈ setMeet L D1 D2 ↔ ∃ p q, p ∈ D1 ∧ q ∈ D2 ∧ x = LATTICES.meet L.toMeetSemiLattStr p q := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation L.carrier
    (fun x => ∃ p q, p ∈ D1 ∧ q ∈ D2 ∧ x = LATTICES.meet L.toMeetSemiLattStr p q))
  unfold setMeet
  rw [hspec x]
  exact ⟨And.right, fun ⟨p, q, hp, hq, hx⟩ => ⟨hx ▸ meet_mem_l hL (h1 p hp) (h2 q hq), p, q, hp, hq, hx⟩⟩

theorem setMeet_subset (L : LATTICES.LattStr.{u}) (D1 D2 : TarskiSet.{u}) :
    setMeet L D1 D2 ⊆ L.carrier := fun x hx => by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation L.carrier
    (fun x => ∃ p q, p ∈ D1 ∧ q ∈ D2 ∧ x = LATTICES.meet L.toMeetSemiLattStr p q))
  exact ((hspec x).mp hx).1

theorem setMeet_nonempty {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 : TarskiSet.{u}} (h1sub : D1 ⊆ L.carrier) (h1ne : D1 ≠ (∅ : TarskiSet.{u}))
    (h2sub : D2 ⊆ L.carrier) (h2ne : D2 ≠ (∅ : TarskiSet.{u})) :
    setMeet L D1 D2 ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 h1ne with ⟨p, hp⟩
  rcases XBOOLE_0.th7 h2ne with ⟨q, hq⟩
  exact fun h => (XBOOLE_0.empty_iff _).mp
    (h ▸ (setMeet_mem hL h1sub h2sub).mpr ⟨p, q, hp, hq, rfl⟩)

/-- Mizar `FILTER_0:31`: `p ∈ D1 ∧ q ∈ D2 → p /\ q ∈ D1 /\ D2 ∧ q /\ p ∈ D1 /\ D2`. -/
theorem th31 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 p q : TarskiSet.{u}} (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier)
    (hp : p ∈ D1) (hq : q ∈ D2) :
    LATTICES.meet L.toMeetSemiLattStr p q ∈ setMeet L D1 D2 ∧
    LATTICES.meet L.toMeetSemiLattStr q p ∈ setMeet L D1 D2 :=
  ⟨(setMeet_mem hL h1 h2).mpr ⟨p, q, hp, hq, rfl⟩,
   (setMeet_mem hL h1 h2).mpr ⟨p, q, hp, hq, hL.2.2.2.2.1 q p (h2 q hq) (h1 p hp)⟩⟩

/-- Mizar `FILTER_0:32`: `x ∈ D1 /\ D2 → ∃ p q, x = p /\ q ∧ p ∈ D1 ∧ q ∈ D2`. -/
theorem th32 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 x : TarskiSet.{u}} (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier)
    (hx : x ∈ setMeet L D1 D2) :
    ∃ p q, x = LATTICES.meet L.toMeetSemiLattStr p q ∧ p ∈ D1 ∧ q ∈ D2 := by
  rcases (setMeet_mem hL h1 h2).mp hx with ⟨p, q, hp, hq, rfl⟩
  exact ⟨p, q, rfl, hp, hq⟩

/-- Mizar `FILTER_0:33`: `D1 /\ D2 = D2 /\ D1`. -/
theorem th33 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 : TarskiSet.{u}} (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    setMeet L D1 D2 = setMeet L D2 D1 := by
  apply TARSKI.extensionality; intro x
  rw [setMeet_mem hL h1 h2, setMeet_mem hL h2 h1]
  exact ⟨fun ⟨p, q, hp, hq, hx⟩ => ⟨q, p, hq, hp, hx.trans (hL.2.2.2.2.1 p q (h1 p hp) (h2 q hq))⟩,
         fun ⟨q, p, hq, hp, hx⟩ => ⟨p, q, hp, hq, hx.trans (hL.2.2.2.2.1 q p (h2 q hq) (h1 p hp))⟩⟩

theorem setMeet_isFilter_dist {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) {F1 F2 : TarskiSet.{u}}
    (h1 : isFilter L F1) (h2 : isFilter L F2) :
    isFilter L (setMeet L F1 F2) := by
  have hsub := setMeet_subset L F1 F2
  have hne := setMeet_nonempty hL h1.1 h1.2.1 h2.1 h2.2.1
  refine (th8 hL hsub hne).mpr fun p q hp hq => ⟨?_, ?_⟩
  · rintro ⟨hpM, hqM⟩
    rcases (setMeet_mem hL h1.1 h2.1).mp hpM with ⟨p1, p2, hp1, hp2, rfl⟩
    rcases (setMeet_mem hL h1.1 h2.1).mp hqM with ⟨q1, q2, hq1, hq2, rfl⟩
    have hp1L := h1.1 p1 hp1; have hp2L := h2.1 p2 hp2
    have hq1L := h1.1 q1 hq1; have hq2L := h2.1 q2 hq2
    refine (setMeet_mem hL h1.1 h2.1).mpr
      ⟨LATTICES.meet L.toMeetSemiLattStr p1 q1, LATTICES.meet L.toMeetSemiLattStr p2 q2,
       h1.2.2.1 p1 q1 hp1L hq1L hp1 hq1, h2.2.2.1 p2 q2 hp2L hq2L hp2 hq2, ?_⟩
    have hMAss := hL.2.2.2.2.2.1
    have hMC := hL.2.2.2.2.1
    calc LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p1 p2)
            (LATTICES.meet L.toMeetSemiLattStr q1 q2)
        = LATTICES.meet L.toMeetSemiLattStr p1
            (LATTICES.meet L.toMeetSemiLattStr p2 (LATTICES.meet L.toMeetSemiLattStr q1 q2)) :=
            (hMAss p1 p2 _ hp1L hp2L (meet_mem_l hL hq1L hq2L)).symm
      _ = LATTICES.meet L.toMeetSemiLattStr p1
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p2 q1) q2) := by
            rw [hMAss p2 q1 q2 hp2L hq1L hq2L]
      _ = LATTICES.meet L.toMeetSemiLattStr p1
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr q1 p2) q2) := by
            rw [hMC p2 q1 hp2L hq1L]
      _ = LATTICES.meet L.toMeetSemiLattStr p1
            (LATTICES.meet L.toMeetSemiLattStr q1 (LATTICES.meet L.toMeetSemiLattStr p2 q2)) := by
            rw [← hMAss q1 p2 q2 hq1L hp2L hq2L]
      _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p1 q1)
            (LATTICES.meet L.toMeetSemiLattStr p2 q2) :=
            hMAss p1 q1 _ hp1L hq1L (meet_mem_l hL hp2L hq2L)
  · intro hpqM
    rcases (setMeet_mem hL h1.1 h2.1).mp hpqM with ⟨p1, q1, hp1, hq1, hpqEq⟩
    have hp1L := h1.1 p1 hp1; have hq1L := h2.1 q1 hq1
    have hpeq : p = LATTICES.join L.toJoinSemiLattStr p (LATTICES.meet L.toMeetSemiLattStr p1 q1) := by
      rw [← hpqEq, hL.2.1 p _ hp (meet_mem_l hL hp hq), hL.2.2.2.2.1 p q hp hq]
      exact (hL.2.2.2.1 q p hq hp).symm
    have hqeq : q = LATTICES.join L.toJoinSemiLattStr q (LATTICES.meet L.toMeetSemiLattStr p1 q1) := by
      rw [← hpqEq, hL.2.1 q _ hq (meet_mem_l hL hp hq)]
      exact (hL.2.2.2.1 p q hp hq).symm
    refine ⟨(setMeet_mem hL h1.1 h2.1).mpr
      ⟨LATTICES.join L.toJoinSemiLattStr p p1, LATTICES.join L.toJoinSemiLattStr p q1,
       (th10 hL h1 hp1L hp hp1).2, (th10 hL h2 hq1L hp hq1).2,
       hpeq.trans (LATTICES.th11 hL hD hp hp1L hq1L)⟩,
      (setMeet_mem hL h1.1 h2.1).mpr
      ⟨LATTICES.join L.toJoinSemiLattStr q p1, LATTICES.join L.toJoinSemiLattStr q q1,
       (th10 hL h1 hp1L hq hp1).2, (th10 hL h2 hq1L hq hq1).2,
       hqeq.trans (LATTICES.th11 hL hD hq hp1L hq1L)⟩⟩

/-- Mizar `FILTER_0:34`: `<.D1 ∪ D2.) = <.<.D1.) ∪ D2.) ∧ <.D1 ∪ D2.) = <.D1 ∪ <.D2.).)`. -/
theorem th34 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {D1 D2 : TarskiSet.{u}} (h1sub : D1 ⊆ L.carrier) (h1ne : D1 ≠ (∅ : TarskiSet.{u}))
    (h2sub : D2 ⊆ L.carrier) (h2ne : D2 ≠ (∅ : TarskiSet.{u})) :
    filterGen L (D1 ∪ D2) = filterGen L (filterGen L D1 ∪ D2) ∧
    filterGen L (D1 ∪ D2) = filterGen L (D1 ∪ filterGen L D2) := by
  have h12sub : D1 ∪ D2 ⊆ L.carrier := XBOOLE_1.th8 h1sub h2sub
  have h12ne : D1 ∪ D2 ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 h1ne with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 D1 D2 a).mpr (Or.inl ha))
  have s1 := def4 hL h1sub h1ne
  have s2 := def4 hL h2sub h2ne
  have s12 := def4 hL h12sub h12ne
  have hLsub : filterGen L D1 ∪ D2 ⊆ L.carrier := XBOOLE_1.th8 s1.1.1 h2sub
  have hLne : filterGen L D1 ∪ D2 ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 h2ne with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 _ D2 a).mpr (Or.inr ha))
  have hRsub : D1 ∪ filterGen L D2 ⊆ L.carrier := XBOOLE_1.th8 h1sub s2.1.1
  have hRne : D1 ∪ filterGen L D2 ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 h1ne with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 D1 _ a).mpr (Or.inl ha))
  have hsub1 : D1 ⊆ D1 ∪ D2 := fun x hx => (XBOOLE_0.def3 D1 D2 x).mpr (Or.inl hx)
  have hsub2 : D2 ⊆ D1 ∪ D2 := fun x hx => (XBOOLE_0.def3 D1 D2 x).mpr (Or.inr hx)
  constructor
  · refine subset_antisymm (th22 hL h12sub h12ne hLsub hLne (fun x hx => by
      rcases (XBOOLE_0.def3 D1 D2 x).mp hx with h | h
      · exact (XBOOLE_0.def3 _ D2 x).mpr (Or.inl (s1.2.1 x h))
      · exact (XBOOLE_0.def3 _ D2 x).mpr (Or.inr h))) ?_
    exact (def4 hL hLsub hLne).2.2 _ s12.1
      (XBOOLE_1.th8 (s1.2.2 _ s12.1 (XBOOLE_1.th1 hsub1 s12.2.1)) (XBOOLE_1.th1 hsub2 s12.2.1))
  · refine subset_antisymm (th22 hL h12sub h12ne hRsub hRne (fun x hx => by
      rcases (XBOOLE_0.def3 D1 D2 x).mp hx with h | h
      · exact (XBOOLE_0.def3 D1 _ x).mpr (Or.inl h)
      · exact (XBOOLE_0.def3 D1 _ x).mpr (Or.inr (s2.2.1 x h)))) ?_
    exact (def4 hL hRsub hRne).2.2 _ s12.1
      (XBOOLE_1.th8 (XBOOLE_1.th1 hsub1 s12.2.1) (s2.2.2 _ s12.1 (XBOOLE_1.th1 hsub2 s12.2.1)))

/-- Mizar `FILTER_0:35`: `r ∈ <.F ∪ H.) ↔ ∃ p q, p ∈ F ∧ q ∈ H ∧ p /\ q [= r`. -/
theorem th35 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F H r : TarskiSet.{u}} (hF : isFilter L F) (hH : isFilter L H) (hr : r ∈ L.carrier) :
    r ∈ filterGen L (F ∪ H) ↔
      ∃ p q, p ∈ F ∧ q ∈ H ∧ LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) r := by
  have hFHsub : F ∪ H ⊆ L.carrier := XBOOLE_1.th8 hF.1 hH.1
  have hFHne : F ∪ H ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hF.2.1 with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 F H a).mpr (Or.inl ha))
  have sFH := def4 hL hFHsub hFHne
  rcases XBOOLE_0.sch_separation L.carrier
    (fun x => ∃ p q, p ∈ F ∧ q ∈ H ∧ LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) x) with ⟨D, hD⟩
  have hDsub : D ⊆ L.carrier := fun x hx => ((hD x).mp hx).1
  have hFD : F ⊆ D := by
    intro p hpF
    rcases XBOOLE_0.th7 hH.2.1 with ⟨q, hqH⟩
    exact (hD p).mpr ⟨hF.1 p hpF, p, q, hpF, hqH, meet_le_left hL (hF.1 p hpF) (hH.1 q hqH)⟩
  have hHD : H ⊆ D := by
    intro q hqH
    rcases XBOOLE_0.th7 hF.2.1 with ⟨p, hpF⟩
    exact (hD q).mpr ⟨hH.1 q hqH, p, q, hpF, hqH, meet_le_right hL (hF.1 p hpF) (hH.1 q hqH)⟩
  have hDne : D ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hF.2.1 with ⟨p, hpF⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hFD p hpF)
  have hDfilt : isFilter L D := by
    refine ⟨hDsub, hDne, fun a b ha hb haD hbD => ?_, fun a b ha hb hab haD => ?_⟩
    · rcases ((hD a).mp haD).2 with ⟨p1, q1, hp1, hq1, hle1⟩
      rcases ((hD b).mp hbD).2 with ⟨p2, q2, hp2, hq2, hle2⟩
      have hp1L := hF.1 p1 hp1; have hq1L := hH.1 q1 hq1
      have hp2L := hF.1 p2 hp2; have hq2L := hH.1 q2 hq2
      refine (hD _).mpr ⟨meet_mem_l hL ha hb,
        LATTICES.meet L.toMeetSemiLattStr p1 p2, LATTICES.meet L.toMeetSemiLattStr q1 q2,
        hF.2.2.1 p1 p2 hp1L hp2L hp1 hp2, hH.2.2.1 q1 q2 hq1L hq2L hq1 hq2, ?_⟩
      have hrearr : LATTICES.meet L.toMeetSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr p1 p2) (LATTICES.meet L.toMeetSemiLattStr q1 q2) =
          LATTICES.meet L.toMeetSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr p1 q1) (LATTICES.meet L.toMeetSemiLattStr p2 q2) := by
        have hMAss := hL.2.2.2.2.2.1
        have hMC := hL.2.2.2.2.1
        calc LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p1 p2)
                (LATTICES.meet L.toMeetSemiLattStr q1 q2)
            = LATTICES.meet L.toMeetSemiLattStr p1
                (LATTICES.meet L.toMeetSemiLattStr p2 (LATTICES.meet L.toMeetSemiLattStr q1 q2)) :=
                (hMAss p1 p2 _ hp1L hp2L (meet_mem_l hL hq1L hq2L)).symm
          _ = LATTICES.meet L.toMeetSemiLattStr p1
                (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p2 q1) q2) := by
                rw [hMAss p2 q1 q2 hp2L hq1L hq2L]
          _ = LATTICES.meet L.toMeetSemiLattStr p1
                (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr q1 p2) q2) := by
                rw [hMC p2 q1 hp2L hq1L]
          _ = LATTICES.meet L.toMeetSemiLattStr p1
                (LATTICES.meet L.toMeetSemiLattStr q1 (LATTICES.meet L.toMeetSemiLattStr p2 q2)) := by
                rw [← hMAss q1 p2 q2 hq1L hp2L hq2L]
          _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p1 q1)
                (LATTICES.meet L.toMeetSemiLattStr p2 q2) :=
                hMAss p1 q1 _ hp1L hq1L (meet_mem_l hL hp2L hq2L)
      rw [hrearr]
      exact th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1
        (meet_mem_l hL hp1L hq1L) ha (meet_mem_l hL hp2L hq2L) hb hle1 hle2
    · rcases ((hD a).mp haD).2 with ⟨p, q, hp, hq, hle⟩
      exact (hD b).mpr ⟨hb, p, q, hp, hq,
        le_trans_l hL (meet_mem_l hL (hF.1 p hp) (hH.1 q hq)) ha hb hle hab⟩
  constructor
  · intro hrFH
    exact ((hD r).mp (sFH.2.2 D hDfilt (XBOOLE_1.th8 hFD hHD) r hrFH)).2
  · rintro ⟨p, q, hp, hq, hle⟩
    have hpFH : p ∈ filterGen L (F ∪ H) := sFH.2.1 p ((XBOOLE_0.def3 F H p).mpr (Or.inl hp))
    have hqFH : q ∈ filterGen L (F ∪ H) := sFH.2.1 q ((XBOOLE_0.def3 F H q).mpr (Or.inr hq))
    exact sFH.1.2.2.2 _ r (meet_mem_l hL (hF.1 p hp) (hH.1 q hq)) hr hle
      (sFH.1.2.2.1 p q (hF.1 p hp) (hH.1 q hq) hpFH hqFH)

/-- Mizar `FILTER_0:36`: `F ⊆ F /\ H ∧ H ⊆ F /\ H`. -/
theorem th36 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F H : TarskiSet.{u}} (hF : isFilter L F) (hH : isFilter L H) :
    F ⊆ setMeet L F H ∧ H ⊆ setMeet L F H := by
  have h1 : ∀ A B, isFilter L A → isFilter L B → A ⊆ setMeet L A B := by
    intro A B hA hB a ha
    rcases XBOOLE_0.th7 hB.2.1 with ⟨b, hb⟩
    have haL := hA.1 a ha; have hbL := hB.1 b hb
    refine (setMeet_mem hL hA.1 hB.1).mpr
      ⟨a, LATTICES.join L.toJoinSemiLattStr a b, ha, (th10 hL hB hbL haL hb).2,
       (hL.2.2.2.2.2.2 a b haL hbL).symm⟩
  exact ⟨h1 F H hF hH, th33 hL hH.1 hF.1 ▸ h1 H F hH hF⟩

/-- Mizar `FILTER_0:37`: `<.F ∪ H.) = <.F /\ H.)`. -/
theorem th37 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F H : TarskiSet.{u}} (hF : isFilter L F) (hH : isFilter L H) :
    filterGen L (F ∪ H) = filterGen L (setMeet L F H) := by
  have hFHsub := XBOOLE_1.th8 hF.1 hH.1
  have hFHne : F ∪ H ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hF.2.1 with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 F H a).mpr (Or.inl ha))
  have hMsub := setMeet_subset L F H
  have hMne := setMeet_nonempty hL hF.1 hF.2.1 hH.1 hH.2.1
  have sFH := def4 hL hFHsub hFHne
  refine subset_antisymm
    (th22 hL hFHsub hFHne hMsub hMne (XBOOLE_1.th8 (th36 hL hF hH).1 (th36 hL hF hH).2))
    ((def4 hL hMsub hMne).2.2 _ sFH.1 fun x hx => ?_)
  rcases (setMeet_mem hL hF.1 hH.1).mp hx with ⟨p, q, hp, hq, rfl⟩
  exact sFH.1.2.2.1 p q (hF.1 p hp) (hH.1 q hq)
    (sFH.2.1 p ((XBOOLE_0.def3 F H p).mpr (Or.inl hp)))
    (sFH.2.1 q ((XBOOLE_0.def3 F H q).mpr (Or.inr hq)))

/-- Mizar `FILTER_0:38`: in an implicative lattice, `<.F1 ∪ F2.) = F1 /\ F2`. -/
theorem th38 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F1 F2 : TarskiSet.{u}} (h1 : isFilter I F1) (h2 : isFilter I F2) :
    filterGen I (F1 ∪ F2) = setMeet I F1 F2 :=
  (th37 hI.1 h1 h2).trans (th21 hI.1 (setMeet_isFilter_dist hI.1 (iLattice_isDistributive hI) h1 h2))

/-- Mizar `FILTER_0:39`: in a Boolean lattice, `<.FB ∪ HB.) = FB /\ HB`. -/
theorem th39 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {FB HB : TarskiSet.{u}} (h1 : isFilter B FB) (h2 : isFilter B HB) :
    filterGen B (FB ∪ HB) = setMeet B FB HB :=
  th38 (boolean_isILattice hL hB) h1 h2

/-- Mizar `FILTER_0:40` (deduction theorem for implicative lattices):
`j ∈ <.DI ∪ {i}.) → (i => j) ∈ <.DI.)`. -/
theorem th40 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {DI i j : TarskiSet.{u}} (hDsub : DI ⊆ I.carrier) (hDne : DI ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier)
    (hjmem : j ∈ filterGen I (DI ∪ TARSKI.singleton i)) :
    impl I i j ∈ filterGen I DI := by
  have hsi : TARSKI.singleton i ⊆ I.carrier := fun x hx => ((TARSKI.def1 i x).mp hx) ▸ hi
  have hsine : TARSKI.singleton i ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (TARSKI.def1 i i).mpr rfl)
  have h1 := (th34 hI.1 hDsub hDne hsi hsine).1
  have h2 := (th34 hI.1 (def4 hI.1 hDsub hDne).1.1 (def4 hI.1 hDsub hDne).1.2.1 hsi hsine).2
  have h3 : filterGen I (DI ∪ TARSKI.singleton i) =
      filterGen I (filterGen I DI ∪ principalFilter I i) := by
    rw [h1, h2, th24 hI.1 hi rfl]
  rw [h3] at hjmem
  rcases (th35 hI.1 (def4 hI.1 hDsub hDne).1 (principalFilter_isFilter hI.1 hi) hj).mp hjmem with
    ⟨p, q, hpF, hqP, hle⟩
  have sD := def4 hI.1 hDsub hDne
  have hpL := sD.1.1 p hpF
  have hqL := principalFilter_subset I i q hqP
  have hiq : LATTICES.le I.toJoinSemiLattStr i q := (th15 hqL).mp hqP
  have hipj : LATTICES.le I.toJoinSemiLattStr (LATTICES.meet I.toMeetSemiLattStr i p) j :=
    le_trans_l hI.1 (meet_mem_l hI.1 hi hpL) (meet_mem_l hI.1 hpL hqL) hj
      (by rw [hI.1.2.2.2.2.1 i p hi hpL]
          exact th5 hI.1.1 hI.1.2.2.2.1 hI.1.2.2.2.2.1 hI.1.2.2.2.2.2.2 hI.1.2.2.2.2.2.1
            hpL hpL hi hqL (le_refl_l hI.1 hpL) hiq)
      hle
  have hs := def7 hI hi hj
  exact sD.1.2.2.2 p _ hpL hs.1 (hs.2.2 p hpL hipj) hpF

/-- Mizar `FILTER_0:41`: `(i => j) ∈ FI ∧ (j => k) ∈ FI → (i => k) ∈ FI`. -/
theorem th41 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i j k : TarskiSet.{u}} (hFI : isFilter I FI)
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier)
    (hij : impl I i j ∈ FI) (hjk : impl I j k ∈ FI) :
    impl I i k ∈ FI := by
  have hsi : TARSKI.singleton i ⊆ I.carrier := fun x hx => ((TARSKI.def1 i x).mp hx) ▸ hi
  have hUsub : FI ∪ TARSKI.singleton i ⊆ I.carrier := XBOOLE_1.th8 hFI.1 hsi
  have hUne : FI ∪ TARSKI.singleton i ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hFI.2.1 with ⟨a, ha⟩
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inl ha))
  have sU := def4 hI.1 hUsub hUne
  have hiU : i ∈ filterGen I (FI ∪ TARSKI.singleton i) :=
    sU.2.1 i ((XBOOLE_0.def3 _ _ i).mpr (Or.inr ((TARSKI.def1 i i).mpr rfl)))
  have hijU : impl I i j ∈ filterGen I (FI ∪ TARSKI.singleton i) :=
    sU.2.1 _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hij))
  have hjkU : impl I j k ∈ filterGen I (FI ∪ TARSKI.singleton i) :=
    sU.2.1 _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hjk))
  have hjU : j ∈ filterGen I (FI ∪ TARSKI.singleton i) := th29 hI sU.1 hi hj hiU hijU
  have hkU : k ∈ filterGen I (FI ∪ TARSKI.singleton i) := th29 hI sU.1 hj hk hjU hjkU
  rw [← th21 hI.1 hFI]
  exact th40 hI hFI.1 hFI.2.1 hi hk hkU

/-- Mizar `FILTER_0:42`: in a Boolean lattice, `a => b = a` \/ b`. -/
theorem th42 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    impl B a b = LATTICES.join B.toJoinSemiLattStr (LATTICES.compl B a) b :=
  (impl_unique (boolean_isILattice hL hB) ha hb
    (join_mem_l hL (LATTICES.compl_spec hB.2.1 ha).1 hb)
    (th27 hL hB ha hb).1 (th27 hL hB ha hb).2).symm

/-- Mizar `FILTER_0:43`: in a Boolean lattice, `a [= b ↔ a /\ b` = Bottom B`. -/
theorem th43 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    LATTICES.le B.toJoinSemiLattStr a b ↔
      LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b) = LATTICES.Bottom B.toMeetSemiLattStr := by
  rcases hB with ⟨⟨hLB, hUB⟩, hC, hD⟩
  have hbc := (LATTICES.compl_spec hC hb).1
  constructor
  · intro hab
    have h1 := th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1
      ha hb hbc hbc hab (le_refl_l hL hbc)
    rw [hL.2.2.2.2.1 b _ hb hbc, LATTICES.th20 hC hb] at h1
    exact le_antisymm_l hL (meet_mem_l hL ha hbc) (LATTICES.Bottom_spec hLB).1
      h1 (LATTICES.th16 hL hLB (meet_mem_l hL ha hbc))
  · intro hbot
    unfold LATTICES.le
    calc LATTICES.join B.toJoinSemiLattStr a b
        = LATTICES.join B.toJoinSemiLattStr b a := hL.2.1 a b ha hb
      _ = LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr b a)
            (LATTICES.Top B.toJoinSemiLattStr) := by
            rw [hL.2.2.2.2.1 _ _ (join_mem_l hL hb ha) (LATTICES.Top_spec hUB).1]
            exact (LATTICES.th17 hL hUB (join_mem_l hL hb ha)).symm
      _ = LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr b a)
            (LATTICES.join B.toJoinSemiLattStr b (LATTICES.compl B b)) := by
            rw [hL.2.1 b _ hb hbc, LATTICES.th21 hC hb]
      _ = LATTICES.join B.toJoinSemiLattStr b
            (LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b)) :=
            (LATTICES.th11 hL hD hb ha hbc).symm
      _ = LATTICES.join B.toJoinSemiLattStr b (LATTICES.Bottom B.toMeetSemiLattStr) := by rw [hbot]
      _ = b := by rw [hL.2.1 b _ hb (LATTICES.Bottom_spec hLB).1]; exact LATTICES.th14 hL hLB hb

/-- Mizar `FILTER_0:44`: Boolean ultrafilter characterization: `FB ≠ B ∧ ∀ a, a ∈ FB ∨ a` ∈ FB`. -/
theorem th44 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {FB : TarskiSet.{u}} (hFB : isFilter B FB) :
    isUltrafilter B FB ↔
      FB ≠ B.carrier ∧ ∀ a, a ∈ B.carrier → a ∈ FB ∨ LATTICES.compl B a ∈ FB := by
  have hI := boolean_isILattice hL hB
  have ⟨⟨hLB, _⟩, hC, _⟩ := hB
  constructor
  · rintro ⟨hproper, hmax⟩
    refine ⟨hproper, fun a ha => ?_⟩
    by_cases haF : a ∈ FB
    · exact Or.inl haF
    · right
      let G := filterGen B (FB ∪ TARSKI.singleton a)
      have hsi : TARSKI.singleton a ⊆ B.carrier := fun x hx => ((TARSKI.def1 a x).mp hx) ▸ ha
      have hUsub := XBOOLE_1.th8 hFB.1 hsi
      have hUne : FB ∪ TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) :=
        fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
      have sG := def4 hL hUsub hUne
      have hFG : FB ⊆ G := XBOOLE_1.th1 (XBOOLE_1.th7 (X := FB) (Y := TARSKI.singleton a)) sG.2.1
      have hGeq : G = B.carrier := Classical.byContradiction fun hGne => by
        have hEq := hmax G sG.1 hFG hGne
        exact haF (hEq ▸ sG.2.1 a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl))))
      have hbot := (LATTICES.Bottom_spec hLB).1
      have hbotG : LATTICES.Bottom B.toMeetSemiLattStr ∈ G := hGeq.symm ▸ hbot
      have himpl : impl B a (LATTICES.Bottom B.toMeetSemiLattStr) ∈ filterGen B FB :=
        th40 hI hFB.1 hFB.2.1 ha hbot hbotG
      rw [th21 hL hFB, th42 hL hB ha hbot,
          hL.2.1 _ _ (LATTICES.compl_spec hC ha).1 hbot,
          LATTICES.th14 hL hLB (LATTICES.compl_spec hC ha).1] at himpl
      exact himpl
  · rintro ⟨hproper, htot⟩
    refine ⟨hproper, fun HB hHB hFH hHBne => Classical.byContradiction fun hne => ?_⟩
    have hex : ∃ x, x ∈ HB ∧ x ∉ FB := Classical.byContradiction fun hall => by
      apply hne
      apply TARSKI.extensionality; intro x
      exact ⟨hFH x, fun hxH => Classical.byContradiction fun hxF => hall ⟨x, hxH, hxF⟩⟩
    rcases hex with ⟨x, hxH, hxF⟩
    have hxL := hHB.1 x hxH
    have hxcF : LATTICES.compl B x ∈ FB := (htot x hxL).resolve_left hxF
    have hbotH : LATTICES.Bottom B.toMeetSemiLattStr ∈ HB := by
      rw [← LATTICES.th20 hC hxL]
      exact hHB.2.2.1 _ x (LATTICES.compl_spec hC hxL).1 hxL (hFH _ hxcF) hxH
    exact hHBne (th26 hL hLB hHB hbotH).2

/-- Mizar `FILTER_0:45`: in a Boolean lattice, proper prime filter ↔ ultrafilter. -/
theorem th45 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {FB : TarskiSet.{u}} (hFB : isFilter B FB) :
    (FB ≠ topFilter B ∧ isPrime B FB) ↔ isUltrafilter B FB := by
  have ⟨⟨hLB, hUB⟩, hC, _⟩ := hB
  constructor
  · rintro ⟨hproper, hprime⟩
    refine (th44 hL hB hFB).mpr ⟨hproper, fun a ha => ?_⟩
    have hT : LATTICES.Top B.toJoinSemiLattStr ∈ FB := th11 hL hUB hFB
    rw [← LATTICES.th21 hC ha] at hT
    exact ((hprime _ a (LATTICES.compl_spec hC ha).1 ha).mp hT).symm
  · intro hU
    have ⟨hproper, htot⟩ := (th44 hL hB hFB).mp hU
    refine ⟨hproper, fun a b ha hb => ⟨fun hab => ?_, ?_⟩⟩
    · refine Classical.byContradiction fun hnab => ?_
      have hna : a ∉ FB := fun h => hnab (Or.inl h)
      have hnb : b ∉ FB := fun h => hnab (Or.inr h)
      have hac : LATTICES.compl B a ∈ FB := (htot a ha).resolve_left hna
      have hbc : LATTICES.compl B b ∈ FB := (htot b hb).resolve_left hnb
      have hacL := (LATTICES.compl_spec hC ha).1
      have hbcL := (LATTICES.compl_spec hC hb).1
      have hm1 : LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr a b)
          (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B b)) ∈ FB :=
        hFB.2.2.1 _ _ (join_mem_l hL ha hb) (meet_mem_l hL hacL hbcL) hab
          (hFB.2.2.1 _ _ hacL hbcL hac hbc)
      have hbotEq : LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr a b)
          (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B b)) =
          LATTICES.Bottom B.toMeetSemiLattStr := by
        have hD := hB.2.2
        have hMAss := hL.2.2.2.2.2.1
        have hMC := hL.2.2.2.2.1
        rw [hMC _ _ (join_mem_l hL ha hb) (meet_mem_l hL hacL hbcL),
            hD _ a b (meet_mem_l hL hacL hbcL) ha hb]
        have h1 : LATTICES.meet B.toMeetSemiLattStr
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B b)) a =
            LATTICES.Bottom B.toMeetSemiLattStr := by
          rw [hMC (LATTICES.compl B a) _ hacL hbcL, ← hMAss _ _ a hbcL hacL ha,
              LATTICES.th20 hC ha, (LATTICES.Bottom_spec hLB).2 _ hbcL |>.2]
        have h2 : LATTICES.meet B.toMeetSemiLattStr
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B b)) b =
            LATTICES.Bottom B.toMeetSemiLattStr := by
          rw [← hMAss _ _ b hacL hbcL hb, LATTICES.th20 hC hb,
              (LATTICES.Bottom_spec hLB).2 _ hacL |>.2]
        rw [h1, h2, LATTICES.th14 hL hLB (LATTICES.Bottom_spec hLB).1]
      rw [hbotEq] at hm1
      exact hproper (th26 hL hLB hFB hm1).2
    · rintro (haF | hbF)
      · exact (th10 hL hFB ha hb haF).1
      · exact (th10 hL hFB hb ha hbF).2

/-- Mizar `FILTER_0:46`: in a Boolean lattice, for an ultrafilter `FB`, `a ∈ FB ↔ a` ∉ FB`. -/
theorem th46 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {FB a : TarskiSet.{u}} (hFB : isFilter B FB) (hU : isUltrafilter B FB) (ha : a ∈ B.carrier) :
    a ∈ FB ↔ LATTICES.compl B a ∉ FB := by
  have ⟨hproper, htot⟩ := (th44 hL hB hFB).mp hU
  refine ⟨fun haF hacF => ?_, fun hnac => (htot a ha).resolve_right hnac⟩
  have hbotF : LATTICES.Bottom B.toMeetSemiLattStr ∈ FB := by
    rw [← LATTICES.th20 hB.2.1 ha]
    exact hFB.2.2.1 _ a (LATTICES.compl_spec hB.2.1 ha).1 ha hacF haF
  exact hproper (th26 hL hB.1.1 hFB hbotF).2

/-- Mizar `FILTER_0:47` (Stone separation): distinct elements of a Boolean lattice are separated by an ultrafilter. -/
theorem th47 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) (hne : a ≠ b) :
    ∃ FB, isFilter B FB ∧ isUltrafilter B FB ∧ ((a ∈ FB ∧ b ∉ FB) ∨ (a ∉ FB ∧ b ∈ FB)) := by
  by_cases hab : LATTICES.le B.toJoinSemiLattStr a b
  · have hba : ¬ LATTICES.le B.toJoinSemiLattStr b a := fun h => hne (le_antisymm_l hL ha hb hab h)
    have hne0 : LATTICES.meet B.toMeetSemiLattStr b (LATTICES.compl B a) ≠
        LATTICES.Bottom B.toMeetSemiLattStr := fun h => hba ((th43 hL hB hb ha).mpr h)
    have hac := (LATTICES.compl_spec hB.2.1 ha).1
    rcases th20 hL hB.1.1 (meet_mem_l hL hb hac) hne0 with ⟨FB, hFB, hmem, hU⟩
    have ⟨hbF, hacF⟩ := ((th8 hL hFB.1 hFB.2.1).mp hFB b _ hb hac).mpr hmem
    have hnaF : a ∉ FB := fun haF => (th46 hL hB hFB hU ha).mp haF hacF
    exact ⟨FB, hFB, hU, Or.inr ⟨hnaF, hbF⟩⟩
  · have hne0 : LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b) ≠
        LATTICES.Bottom B.toMeetSemiLattStr := fun h => hab ((th43 hL hB ha hb).mpr h)
    have hbc := (LATTICES.compl_spec hB.2.1 hb).1
    rcases th20 hL hB.1.1 (meet_mem_l hL ha hbc) hne0 with ⟨FB, hFB, hmem, hU⟩
    have ⟨haF, hbcF⟩ := ((th8 hL hFB.1 hFB.2.1).mp hFB a _ ha hbc).mpr hmem
    have hnbF : b ∉ FB := fun hbF => (th46 hL hB hFB hU hb).mp hbF hbcF
    exact ⟨FB, hFB, hU, Or.inl ⟨haF, hnbF⟩⟩

-- ============================================================================
-- Section 4: Sublattice Induced by a Filter (Def 9 & Th48 - Th60)
-- ============================================================================

theorem restrict_join_isBinOp {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    BINOP_1.isBinOp (REALSET1.restrictBinOp L.L_join F) F := by
  have hfn := REALSET1.restrictBinOp_isFunction (FUNCT_2.functionOf_isFunction L.hJoin) F
  have hdomJ := FUNCT_2.functionOf_dom_eq L.hJoin hL.1
  have hdom : RELAT_1.dom (REALSET1.restrictBinOp L.L_join F) = ZFMISC_1.product F F := by
    unfold REALSET1.restrictBinOp
    rw [RELAT_1.th61, hdomJ]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (ZFMISC_1.th96 hF.1 hF.1)
  have hrng : RELAT_1.rng (REALSET1.restrictBinOp L.L_join F) ⊆ F := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    have hpa := pair_mem_fst hp; have hpb := pair_mem_snd hp
    rcases (ZFMISC_1.def2 F F p).mp hp with ⟨a, b, haF, hbF, rfl⟩
    unfold REALSET1.restrictBinOp
    rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction L.hJoin).2 hp]
    exact (th10 hL hF (hF.1 a haF) (hF.1 b hbF) haF).1
  exact FUNCT_2.functionOf_of hfn hdom hrng

theorem restrict_meet_isBinOp {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    BINOP_1.isBinOp (REALSET1.restrictBinOp L.L_meet F) F := by
  have hfn := REALSET1.restrictBinOp_isFunction (FUNCT_2.functionOf_isFunction L.hMeet) F
  have hdomM := FUNCT_2.functionOf_dom_eq L.hMeet hL.1
  have hdom : RELAT_1.dom (REALSET1.restrictBinOp L.L_meet F) = ZFMISC_1.product F F := by
    unfold REALSET1.restrictBinOp
    rw [RELAT_1.th61, hdomM]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (ZFMISC_1.th96 hF.1 hF.1)
  have hrng : RELAT_1.rng (REALSET1.restrictBinOp L.L_meet F) ⊆ F := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rcases (ZFMISC_1.def2 F F p).mp hp with ⟨a, b, haF, hbF, rfl⟩
    unfold REALSET1.restrictBinOp
    rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction L.hMeet).2 hp]
    exact hF.2.2.1 a b (hF.1 a haF) (hF.1 b hbF) haF hbF
  exact FUNCT_2.functionOf_of hfn hdom hrng

/-- Mizar `FILTER_0:def 9`: `latt F = LattStr (# F, L_join || F, L_meet || F #)`. -/
noncomputable def latt {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) : LATTICES.LattStr.{u} :=
  { carrier := F
    L_join := REALSET1.restrictBinOp L.L_join F
    hJoin := restrict_join_isBinOp hL hF
    L_meet := REALSET1.restrictBinOp L.L_meet F
    hMeet := restrict_meet_isBinOp hL hF }

/-- Mizar `FILTER_0:49`: fields of `latt F`. -/
theorem th49 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    (latt hL hF).carrier = F ∧
    (latt hL hF).L_join = REALSET1.restrictBinOp L.L_join F ∧
    (latt hL hF).L_meet = REALSET1.restrictBinOp L.L_meet F :=
  ⟨rfl, rfl, rfl⟩

/-- Mizar `FILTER_0:50`: operations in `latt F` agree with `L`. -/
theorem th50 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F p q : TarskiSet.{u}} (hF : isFilter L F) (hp : p ∈ F) (hq : q ∈ F) :
    LATTICES.join L.toJoinSemiLattStr p q = LATTICES.join (latt hL hF).toJoinSemiLattStr p q ∧
    LATTICES.meet L.toMeetSemiLattStr p q = LATTICES.meet (latt hL hF).toMeetSemiLattStr p q := by
  have hpq : TARSKI.pair p q ∈ ZFMISC_1.product F F := (ZFMISC_1.def2 F F _).mpr ⟨p, q, hp, hq, rfl⟩
  constructor
  · change FUNCT_1.apply L.L_join (TARSKI.pair p q) =
           FUNCT_1.apply (RELAT_1.restrict L.L_join (ZFMISC_1.product F F)) (TARSKI.pair p q)
    exact (FUNCT_1.th49 (FUNCT_2.functionOf_isFunction L.hJoin).2 hpq).symm
  · change FUNCT_1.apply L.L_meet (TARSKI.pair p q) =
           FUNCT_1.apply (RELAT_1.restrict L.L_meet (ZFMISC_1.product F F)) (TARSKI.pair p q)
    exact (FUNCT_1.th49 (FUNCT_2.functionOf_isFunction L.hMeet).2 hpq).symm

theorem latt_isLattice {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) : LATTICES.isLattice (latt hL hF) := by
  refine ⟨hF.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [← (th50 hL hF ha hb).1, ← (th50 hL hF hb ha).1]
    exact hL.2.1 a b (hF.1 a ha) (hF.1 b hb)
  · intro a b c ha hb hc
    have hab : LATTICES.join L.toJoinSemiLattStr a b ∈ F := (th10 hL hF (hF.1 a ha) (hF.1 b hb) ha).1
    have hbc : LATTICES.join L.toJoinSemiLattStr b c ∈ F := (th10 hL hF (hF.1 b hb) (hF.1 c hc) hb).1
    rw [← (th50 hL hF ha hb).1, ← (th50 hL hF hb hc).1,
        ← (th50 hL hF hab hc).1, ← (th50 hL hF ha hbc).1]
    exact hL.2.2.1 a b c (hF.1 a ha) (hF.1 b hb) (hF.1 c hc)
  · intro a b ha hb
    have hab : LATTICES.meet L.toMeetSemiLattStr a b ∈ F := hF.2.2.1 a b (hF.1 a ha) (hF.1 b hb) ha hb
    rw [← (th50 hL hF ha hb).2, ← (th50 hL hF hab hb).1]
    exact hL.2.2.2.1 a b (hF.1 a ha) (hF.1 b hb)
  · intro a b ha hb
    rw [← (th50 hL hF ha hb).2, ← (th50 hL hF hb ha).2]
    exact hL.2.2.2.2.1 a b (hF.1 a ha) (hF.1 b hb)
  · intro a b c ha hb hc
    have hab : LATTICES.meet L.toMeetSemiLattStr a b ∈ F := hF.2.2.1 a b (hF.1 a ha) (hF.1 b hb) ha hb
    have hbc : LATTICES.meet L.toMeetSemiLattStr b c ∈ F := hF.2.2.1 b c (hF.1 b hb) (hF.1 c hc) hb hc
    rw [← (th50 hL hF ha hb).2, ← (th50 hL hF hb hc).2,
        ← (th50 hL hF hab hc).2, ← (th50 hL hF ha hbc).2]
    exact hL.2.2.2.2.2.1 a b c (hF.1 a ha) (hF.1 b hb) (hF.1 c hc)
  · intro a b ha hb
    have hab : LATTICES.join L.toJoinSemiLattStr a b ∈ F := (th10 hL hF (hF.1 a ha) (hF.1 b hb) ha).1
    rw [← (th50 hL hF ha hb).1, ← (th50 hL hF ha hab).2]
    exact hL.2.2.2.2.2.2 a b (hF.1 a ha) (hF.1 b hb)

/-- Mizar `FILTER_0:48`: `latt <.L.) = L`. -/
theorem th48 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    latt hL (th14 hL) = L := by
  have hdomJ := FUNCT_2.functionOf_dom_eq L.hJoin hL.1
  have hdomM := FUNCT_2.functionOf_dom_eq L.hMeet hL.1
  have hJ : REALSET1.restrictBinOp L.L_join L.carrier = L.L_join := by
    unfold REALSET1.restrictBinOp
    rw [← hdomJ]
    exact RELAT_1.th68 (FUNCT_2.functionOf_isFunction L.hJoin).1 (TARSKI.subset_refl _)
  have hM : REALSET1.restrictBinOp L.L_meet L.carrier = L.L_meet := by
    unfold REALSET1.restrictBinOp
    rw [← hdomM]
    exact RELAT_1.th68 (FUNCT_2.functionOf_isFunction L.hMeet).1 (TARSKI.subset_refl _)
  cases L with
  | mk toJ lm hm =>
    cases toJ with
    | mk toO lj hj =>
      cases toO with
      | mk car =>
        simp only [latt] at hJ hM ⊢
        congr

/-- Mizar `FILTER_0:51`: order in `latt F` agrees with `L`. -/
theorem th51 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F p q : TarskiSet.{u}} (hF : isFilter L F) (hp : p ∈ F) (hq : q ∈ F) :
    LATTICES.le L.toJoinSemiLattStr p q ↔ LATTICES.le (latt hL hF).toJoinSemiLattStr p q := by
  unfold LATTICES.le
  rw [(th50 hL hF hp hq).1]

/-- Mizar `FILTER_0:52`: if `L` is upper-bounded, `latt F` is upper-bounded. -/
theorem th52 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    LATTICES.isUpperBounded (latt hL hF).toJoinSemiLattStr := by
  have hTF : LATTICES.Top L.toJoinSemiLattStr ∈ F := th11 hL hUB hF
  refine ⟨LATTICES.Top L.toJoinSemiLattStr, hTF, fun a ha => ?_⟩
  rw [← (th50 hL hF hTF ha).1, ← (th50 hL hF ha hTF).1]
  exact (LATTICES.Top_spec hUB).2 a (hF.1 a ha)

/-- Mizar `FILTER_0:53`: if `L` is modular, `latt F` is modular. -/
theorem th53 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hM : LATTICES.isModular L) {F : TarskiSet.{u}} (hF : isFilter L F) :
    LATTICES.isModular (latt hL hF) := by
  intro a b c ha hb hc hac
  have h1 : LATTICES.le L.toJoinSemiLattStr a c := (th51 hL hF ha hc).mpr hac
  have hab : LATTICES.join L.toJoinSemiLattStr a b ∈ F := (th10 hL hF (hF.1 a ha) (hF.1 b hb) ha).1
  have hbc : LATTICES.meet L.toMeetSemiLattStr b c ∈ F := hF.2.2.1 b c (hF.1 b hb) (hF.1 c hc) hb hc
  rw [← (th50 hL hF ha hb).1, ← (th50 hL hF hab hc).2,
      ← (th50 hL hF hb hc).2, ← (th50 hL hF ha hbc).1]
  exact hM a b c (hF.1 a ha) (hF.1 b hb) (hF.1 c hc) h1

/-- Mizar `FILTER_0:54`: if `L` is distributive, `latt F` is distributive. -/
theorem th54 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) {F : TarskiSet.{u}} (hF : isFilter L F) :
    LATTICES.isDistributive (latt hL hF) := by
  intro a b c ha hb hc
  have hbc : LATTICES.join L.toJoinSemiLattStr b c ∈ F := (th10 hL hF (hF.1 b hb) (hF.1 c hc) hb).1
  have hab : LATTICES.meet L.toMeetSemiLattStr a b ∈ F := hF.2.2.1 a b (hF.1 a ha) (hF.1 b hb) ha hb
  have hac : LATTICES.meet L.toMeetSemiLattStr a c ∈ F := hF.2.2.1 a c (hF.1 a ha) (hF.1 c hc) ha hc
  rw [← (th50 hL hF hb hc).1, ← (th50 hL hF ha hbc).2,
      ← (th50 hL hF ha hb).2, ← (th50 hL hF ha hc).2, ← (th50 hL hF hab hac).1]
  exact hD a b c (hF.1 a ha) (hF.1 b hb) (hF.1 c hc)

/-- Mizar `FILTER_0:55`: if `L` is implicative, `latt F` is implicative. -/
theorem th55 {L : LATTICES.LattStr.{u}} (hI : isILattice L)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    isImplicative (latt hI.1 hF) := by
  intro p q hp hq
  have hpL := hF.1 p hp; have hqL := hF.1 q hq
  have hs := def7 hI hpL hqL
  have hrF : impl L p q ∈ F := th30 hI hF hpL hqL hq
  refine ⟨impl L p q, hrF, ?_, fun r1 hr1 hle => ?_⟩
  · rw [← (th50 hI.1 hF hp hrF).2, ← th51 hI.1 hF (hF.2.2.1 p _ hpL hs.1 hp hrF) hq]
    exact hs.2.1
  · rw [← (th50 hI.1 hF hp hr1).2, ← th51 hI.1 hF (hF.2.2.1 p r1 hpL (hF.1 r1 hr1) hp hr1) hq] at hle
    exact (th51 hI.1 hF hr1 hrF).mp (hs.2.2 r1 (hF.1 r1 hr1) hle)

theorem principalLatt_isLowerBounded {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.isLowerBounded (latt hL (principalFilter_isFilter hL hp)).toMeetSemiLattStr := by
  have hF := principalFilter_isFilter hL hp
  have hpF : p ∈ principalFilter L p := (th16 hL hp hp).1
  refine ⟨p, hpF, fun q hq => ?_⟩
  rw [← (th50 hL hF hpF hq).2, ← (th50 hL hF hq hpF).2]
  have hpq : LATTICES.meet L.toMeetSemiLattStr p q = p :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hp (hF.1 q hq)).mp ((th15 (hF.1 q hq)).mp hq)
  exact ⟨hpq, (hL.2.2.2.2.1 q p (hF.1 q hq) hp).trans hpq⟩

/-- Mizar `FILTER_0:56`: `Bottom (latt <.p.)) = p`. -/
theorem th56 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.Bottom (latt hL (principalFilter_isFilter hL hp)).toMeetSemiLattStr = p := by
  have hF := principalFilter_isFilter hL hp
  have hpF : p ∈ principalFilter L p := (th16 hL hp hp).1
  refine (LATTICES.Bottom_unique (principalLatt_isLowerBounded hL hp) hpF fun q hq => ?_).symm
  rw [← (th50 hL hF hpF hq).2, ← (th50 hL hF hq hpF).2]
  have hpq : LATTICES.meet L.toMeetSemiLattStr p q = p :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hp (hF.1 q hq)).mp ((th15 (hF.1 q hq)).mp hq)
  exact ⟨hpq, (hL.2.2.2.2.1 q p (hF.1 q hq) hp).trans hpq⟩

/-- Mizar `FILTER_0:57`: if `L` is upper-bounded, `Top (latt <.p.)) = Top L`. -/
theorem th57 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.Top (latt hL (principalFilter_isFilter hL hp)).toJoinSemiLattStr =
      LATTICES.Top L.toJoinSemiLattStr := by
  have hF := principalFilter_isFilter hL hp
  have hTF : LATTICES.Top L.toJoinSemiLattStr ∈ principalFilter L p := th11 hL hUB hF
  refine (LATTICES.Top_unique (th52 hL hUB hF) hTF fun q hq => ?_).symm
  rw [← (th50 hL hF hTF hq).1, ← (th50 hL hF hq hTF).1]
  exact (LATTICES.Top_spec hUB).2 q (hF.1 q hq)

/-- Mizar `FILTER_0:58`: if `L` is upper-bounded, `latt <.p.)` is bounded. -/
theorem th58 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.isBounded (latt hL (principalFilter_isFilter hL hp)) :=
  ⟨principalLatt_isLowerBounded hL hp, th52 hL hUB (principalFilter_isFilter hL hp)⟩

/-- Mizar `FILTER_0:59`: if `L` is complemented and modular, `latt <.p.)` is complemented. -/
theorem th59 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hBnd : LATTICES.isBounded L) (hC : LATTICES.isComplemented L) (hM : LATTICES.isModular L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.isComplemented (latt hL (principalFilter_isFilter hL hp)) := by
  have hF := principalFilter_isFilter hL hp
  have hpF : p ∈ principalFilter L p := (th16 hL hp hp).1
  intro a haF
  have ha := hF.1 a haF
  rcases hC a ha with ⟨b, hb, hba⟩
  let c := LATTICES.join L.toJoinSemiLattStr p b
  have hc : c ∈ L.carrier := join_mem_l hL hp hb
  have hcF : c ∈ principalFilter L p := (th16 hL hp hb).2.1
  have hpa : LATTICES.le L.toJoinSemiLattStr p a := (th15 ha).mp haF
  refine ⟨c, hcF, ?_⟩
  have hjoin : LATTICES.join L.toJoinSemiLattStr c a = LATTICES.Top L.toJoinSemiLattStr := calc
    LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr p b) a
      = LATTICES.join L.toJoinSemiLattStr p (LATTICES.join L.toJoinSemiLattStr b a) :=
          (hL.2.2.1 p b a hp hb ha).symm
    _ = LATTICES.join L.toJoinSemiLattStr p (LATTICES.Top L.toJoinSemiLattStr) := by rw [hba.1]
    _ = LATTICES.Top L.toJoinSemiLattStr := (LATTICES.Top_spec hBnd.2).2 p hp |>.2
  have hmeet : LATTICES.meet L.toMeetSemiLattStr c a = p := calc
    LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr p b) a
      = LATTICES.join L.toJoinSemiLattStr p (LATTICES.meet L.toMeetSemiLattStr b a) :=
          (hM p b a hp hb ha hpa).symm
    _ = LATTICES.join L.toJoinSemiLattStr p (LATTICES.Bottom L.toMeetSemiLattStr) := by rw [hba.2.2.1]
    _ = p := by rw [hL.2.1 p _ hp (LATTICES.Bottom_spec hBnd.1).1]; exact LATTICES.th14 hL hBnd.1 hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (th50 hL hF hcF haF).1, th57 hL hBnd.2 hp]; exact hjoin
  · rw [← (th50 hL hF haF hcF).1, hL.2.1 a c ha hc, th57 hL hBnd.2 hp]; exact hjoin
  · rw [← (th50 hL hF hcF haF).2, th56 hL hp]; exact hmeet
  · rw [← (th50 hL hF haF hcF).2, hL.2.2.2.2.1 a c ha hc, th56 hL hp]; exact hmeet

/-- Mizar `FILTER_0:60`: if `L` is Boolean, `latt <.p.)` is Boolean. -/
theorem th60 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) (hB : LATTICES.isBoolean L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    LATTICES.isBoolean (latt hL (principalFilter_isFilter hL hp)) := by
  have hF := principalFilter_isFilter hL hp
  have hM : LATTICES.isModular L := fun a b c ha hb hc hac => by
    rw [hL.2.2.2.2.1 _ c (join_mem_l hL ha hb) hc, hB.2.2 c a b hc ha hb,
        hL.2.2.2.2.1 c a hc ha, (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha hc).mp hac,
        hL.2.2.2.2.1 c b hc hb]
  exact ⟨th58 hL hB.1.2 hp, th59 hL hB.1 hB.2.1 hM hp, th54 hL hB.2.2 hF⟩

-- ============================================================================
-- Section 5: Bi-implication & Congruence Relation wrt a Filter
-- (Def 10 - Def 12 & Th61 - Th72)
-- ============================================================================

/-- Mizar `FILTER_0:def 10`: `p <=> q = (p => q) /\ (q => p)`. -/
noncomputable def iffOp (L : LATTICES.LattStr.{u}) (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  LATTICES.meet L.toMeetSemiLattStr (impl L p q) (impl L q p)

/-- Mizar `FILTER_0:61`: `p <=> q = q <=> p`. -/
theorem th61 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {p q : TarskiSet.{u}} (hp : p ∈ I.carrier) (hq : q ∈ I.carrier) :
    iffOp I p q = iffOp I q p :=
  hI.1.2.2.2.2.1 _ _ (def7 hI hp hq).1 (def7 hI hq hp).1

/-- Mizar `FILTER_0:62`: `(i <=> j) ∈ FI ∧ (j <=> k) ∈ FI → (i <=> k) ∈ FI`. -/
theorem th62 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i j k : TarskiSet.{u}} (hFI : isFilter I FI)
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier)
    (hij : iffOp I i j ∈ FI) (hjk : iffOp I j k ∈ FI) :
    iffOp I i k ∈ FI := by
  have ⟨hij1, hji1⟩ := ((th8 hI.1 hFI.1 hFI.2.1).mp hFI _ _ (def7 hI hi hj).1 (def7 hI hj hi).1).mpr hij
  have ⟨hjk1, hkj1⟩ := ((th8 hI.1 hFI.1 hFI.2.1).mp hFI _ _ (def7 hI hj hk).1 (def7 hI hk hj).1).mpr hjk
  exact hFI.2.2.1 _ _ (def7 hI hi hk).1 (def7 hI hk hi).1
    (th41 hI hFI hi hj hk hij1 hjk1) (th41 hI hFI hk hj hi hkj1 hji1)

/-- Mizar `FILTER_0:def 11`: `equivalence_wrt F`. -/
noncomputable def equivalenceWrt (L : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => iffOp L (XTUPLE_0.fst z) (XTUPLE_0.snd z) ∈ F))

theorem def11 {L : LATTICES.LattStr.{u}} {F p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    TARSKI.pair p q ∈ equivalenceWrt L F ↔ iffOp L p q ∈ F := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => iffOp L (XTUPLE_0.fst z) (XTUPLE_0.snd z) ∈ F))
  unfold equivalenceWrt
  rw [hspec (TARSKI.pair p q), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨And.right, fun h => ⟨(ZFMISC_1.def2 _ _ _).mpr ⟨p, q, hp, hq, rfl⟩, h⟩⟩

/-- Mizar `FILTER_0:63`: `equivalence_wrt F` is a `Relation of the carrier of L`. -/
theorem th63 (L : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) :
    RELSET_1.isRelationOf (equivalenceWrt L F) L.carrier L.carrier := fun z hz => by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => iffOp L (XTUPLE_0.fst z) (XTUPLE_0.snd z) ∈ F))
  exact ((hspec z).mp hz).1

/-- Mizar `FILTER_0:64`: in an implicative lattice, `equivalence_wrt F` is reflexive on `L.carrier`. -/
theorem th64 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F : TarskiSet.{u}} (hF : isFilter I F) :
    RELAT_2.isReflexiveIn (equivalenceWrt I F) I.carrier := by
  intro x hx
  refine (def11 hx hx).mpr ?_
  unfold iffOp
  rw [th28 hI hx, meet_idem_l hI.1 (LATTICES.Top_spec (iLattice_isUpperBounded hI)).1]
  exact th11 hI.1 (iLattice_isUpperBounded hI) hF

/-- Mizar `FILTER_0:65`: `equivalence_wrt F` is symmetric on `L.carrier`. -/
theorem th65 {I : LATTICES.LattStr.{u}} (hI : isILattice I) (F : TarskiSet.{u}) :
    RELAT_2.isSymmetricIn (equivalenceWrt I F) I.carrier := by
  intro x y hx hy hxy
  refine (def11 hy hx).mpr ?_
  rw [th61 hI hy hx]
  exact (def11 hx hy).mp hxy

/-- Mizar `FILTER_0:66`: in an implicative lattice, `equivalence_wrt F` is transitive on `L.carrier`. -/
theorem th66 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F : TarskiSet.{u}} (hF : isFilter I F) :
    RELAT_2.isTransitiveIn (equivalenceWrt I F) I.carrier := by
  intro x y z hx hy hz hxy hyz
  exact (def11 hx hz).mpr (th62 hI hF hx hy hz ((def11 hx hy).mp hxy) ((def11 hy hz).mp hyz))

/-- Mizar `FILTER_0:68`: in an implicative lattice, `field (equivalence_wrt F) = L.carrier`. -/
theorem th68 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F : TarskiSet.{u}} (hF : isFilter I F) :
    RELAT_1.field (equivalenceWrt I F) = I.carrier := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
    · rcases (RELAT_1.dom_iff _ x).mp h with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (th63 I F _ hy)).1
    · rcases (RELAT_1.rng_iff _ x).mp h with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (th63 I F _ hy)).2
  · intro hx
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((RELAT_1.dom_iff _ x).mpr ⟨x, th64 hI hF x hx⟩))

/-- Mizar `FILTER_0:67`: in an implicative lattice, `equivalence_wrt F` is an `Equivalence_Relation of L.carrier`. -/
theorem th67 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F : TarskiSet.{u}} (hF : isFilter I F) :
    EQREL_1.isEquivalenceRelation I.carrier (equivalenceWrt I F) := by
  have hrel := th63 I F
  have hfld := th68 hI hF
  refine ⟨hrel, ?_, ?_, ?_⟩
  · apply TARSKI.extensionality; intro x
    exact ⟨fun hx => by rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hy⟩; exact (ZFMISC_1.th87.mp (hrel _ hy)).1,
           fun hx => (RELAT_1.dom_iff _ x).mpr ⟨x, th64 hI hF x hx⟩⟩
  · rw [RELAT_2.def11, hfld]; exact th65 hI F
  · rw [RELAT_2.def16, hfld]; exact th66 hI hF

/-- Mizar `FILTER_0:def 12`: `p, q are_equivalence_wrt F ↔ (p <=> q) ∈ F`. -/
def areEquivWrt (L : LATTICES.LattStr.{u}) (F p q : TarskiSet.{u}) : Prop :=
  iffOp L p q ∈ F

/-- Mizar `FILTER_0:69`: `p, q are_equivalence_wrt F ↔ [p, q] ∈ equivalence_wrt F`. -/
theorem th69 {L : LATTICES.LattStr.{u}} {F p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    areEquivWrt L F p q ↔ TARSKI.pair p q ∈ equivalenceWrt L F :=
  (def11 hp hq).symm

/-- Mizar `FILTER_0:70`: reflexivity of `are_equivalence_wrt`. -/
theorem th70 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i : TarskiSet.{u}} (hFI : isFilter I FI) (hi : i ∈ I.carrier) :
    areEquivWrt I FI i i :=
  (def11 hi hi).mp (th64 hI hFI i hi)

/-- Mizar `FILTER_0:71`: symmetry of `are_equivalence_wrt`. -/
theorem th71 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {F p q : TarskiSet.{u}} (hp : p ∈ I.carrier) (hq : q ∈ I.carrier)
    (h : areEquivWrt I F p q) : areEquivWrt I F q p := by
  unfold areEquivWrt at h ⊢
  rw [th61 hI hq hp]; exact h

/-- Mizar `FILTER_0:72`: transitivity of `are_equivalence_wrt`. -/
theorem th72 {I : LATTICES.LattStr.{u}} (hI : isILattice I)
    {FI i j k : TarskiSet.{u}} (hFI : isFilter I FI)
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier)
    (hij : areEquivWrt I FI i j) (hjk : areEquivWrt I FI j k) :
    areEquivWrt I FI i k :=
  th62 hI hFI hi hj hk hij hjk

-- ============================================================================
-- Section 6: Addenda — Infimum and Supremum Characterizations (Th73 - Th74)
-- ============================================================================

/-- Mizar `FILTER_0:73`: greatest lower bound equals `x /\ y`. -/
theorem th73 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : LATTICES.isMeetAbsorbing L) (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    (hMAss : LATTICES.isMeetAssociative L.toMeetSemiLattStr)
    (hJA : LATTICES.isJoinAbsorbing L) (hJC : LATTICES.isJoinCommutative L.toJoinSemiLattStr)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hzx : LATTICES.le L.toJoinSemiLattStr z x) (hzy : LATTICES.le L.toJoinSemiLattStr z y)
    (hglb : ∀ z', z' ∈ L.carrier → LATTICES.le L.toJoinSemiLattStr z' x →
      LATTICES.le L.toJoinSemiLattStr z' y → LATTICES.le L.toJoinSemiLattStr z' z) :
    z = LATTICES.meet L.toMeetSemiLattStr x y := by
  have hxy := @LATTICES.meet_mem L.toMeetSemiLattStr hne _ _ hx hy
  have h1 : LATTICES.le L.toJoinSemiLattStr z (LATTICES.meet L.toMeetSemiLattStr x y) :=
    th7 hne hMA hMC hJA hMAss hz hx hy hzx hzy
  have h2 : LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr x y) z :=
    hglb _ hxy (LATTICES.th6 hMA hMC hx hy)
      (by rw [hMC x y hx hy]; exact LATTICES.th6 hMA hMC hy hx)
  exact LATTICES.th8 hJC hz hxy h1 h2

/-- Mizar `FILTER_0:74`: least upper bound equals `x \/ y`. -/
theorem th74 {L : LATTICES.LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : LATTICES.isMeetAbsorbing L) (hMC : LATTICES.isMeetCommutative L.toMeetSemiLattStr)
    (hJAss : LATTICES.isJoinAssociative L.toJoinSemiLattStr)
    (hJA : LATTICES.isJoinAbsorbing L) (hJC : LATTICES.isJoinCommutative L.toJoinSemiLattStr)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxz : LATTICES.le L.toJoinSemiLattStr x z) (hyz : LATTICES.le L.toJoinSemiLattStr y z)
    (hlub : ∀ z', z' ∈ L.carrier → LATTICES.le L.toJoinSemiLattStr x z' →
      LATTICES.le L.toJoinSemiLattStr y z' → LATTICES.le L.toJoinSemiLattStr z z') :
    z = LATTICES.join L.toJoinSemiLattStr x y := by
  have hxy := @LATTICES.join_mem L.toJoinSemiLattStr hne _ _ hx hy
  have h1 : LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr x y) z :=
    th6 hne hJA hJC hJAss hMA hMC hx hy hz hxz hyz
  have h2 : LATTICES.le L.toJoinSemiLattStr z (LATTICES.join L.toJoinSemiLattStr x y) :=
    hlub _ hxy (LATTICES.th5 hne hMA hJA hJAss hMC hx hy)
      (by rw [hJC x y hx hy]; exact LATTICES.th5 hne hMA hJA hJAss hMC hy hx)
  exact LATTICES.th8 hJC hz hxy h2 h1

end FILTER_0
