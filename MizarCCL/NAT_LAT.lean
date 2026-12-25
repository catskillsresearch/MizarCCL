/-
Copyright (c) 1992-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.LATTICES
public import MizarCCL.NEWTON
public import MizarCCL.REALSET1

/-!
# NAT_LAT — The Lattice of Natural Numbers and The Sublattice of it

1–1 translation of Mizar's `NAT_LAT` (`vendor/mml/nat_lat.miz`,
*The Lattice of Natural Numbers and The Sublattice of it. The Set of Prime Numbers*,
by Marek Chmur).

Covers:
- Definitions (`Def1`–`Def12`): `hcflat`, `lcmlat`, `Nat_Lattice`, `zero_NN` (`0_NN`),
  `one_NN` (`1_NN`), `NATPLUS`, `isNatPlus`, `toNatPlus` (`@k`), `hcflatplus`,
  `lcmlatplus`, `NatPlus_Lattice`, `toNatPlusLat` (`@m`), `isSubLattice`.
- Registrations: `Nat_Lattice_isLattice`, `Nat_Lattice_isLowerBounded`, `NATPLUS_nonempty`,
  `NatPlus_Lattice_isLattice`, `SubLattice_exists`.
- All 16 theorems (`th1`–`th16`).
-/

@[expose] public section

namespace NAT_LAT

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 BINOP_1
open ORDINAL1 NUMBERS XREAL_0 XXREAL_0 INT_1 INT_2 NAT_1 NAT_D NEWTON
open REALSET1 STRUCT_0 LATTICES

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    INT_1.isInteger n :=
  NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn)

private theorem nat_of_mem_NAT {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem mem_NAT_of_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  (ORDINAL1.def12 n).mp hn

private theorem zero_mem_NAT : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  mem_NAT_of_nat ORDINAL1.empty_isNatural

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  mem_NAT_of_nat one_isNat

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_mem_NAT)

private theorem nat_pos_iff_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) <ᵉ n ↔ n ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact hlt.2 rfl
  · intro hne
    exact ⟨NAT_1.th2 hn, fun h => hne h.symm⟩

private theorem gcd_pos {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) :
    (∅ : TarskiSet.{u}) <ᵉ INT_2.gcd m n := by
  have hg := INT_2.gcd_isNatural m n
  refine (nat_pos_iff_ne_zero hg).mpr fun h0 => ?_
  have hd : INT_1.divides (INT_2.gcd m n) m := (INT_2.def2 (nat_isInteger hm) (nat_isInteger hn)).1
  rw [h0] at hd
  have hm_eq : m = (∅ : TarskiSet.{u}) := (INT_2.th3 (nat_isInteger hm)).mp hd
  exact ((nat_pos_iff_ne_zero hm).mp hm0) hm_eq

private theorem lcm_pos {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    (∅ : TarskiSet.{u}) <ᵉ INT_2.lcm m n := by
  have hl := INT_2.lcm_isNatural m n
  refine (nat_pos_iff_ne_zero hl).mpr fun h0 => ?_
  have h1 := INT_2.th4 (nat_isInteger hm) (nat_isInteger hn)
  rw [h0] at h1
  have h2 := h1.mpr rfl
  exact h2.elim ((nat_pos_iff_ne_zero hm).mp hm0) ((nat_pos_iff_ne_zero hn).mp hn0)

-- ============================================================================
-- Section 1: Nat_Lattice (Def1–Def5, Registrations, Th1–Th12)
-- ============================================================================

theorem hcflat_exists :
    ∃ f, BINOP_1.isBinOp f (NUMBERS.NAT : TarskiSet.{u}) ∧
      ∀ m n, m ∈ (NUMBERS.NAT : TarskiSet.{u}) → n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        BINOP_1.apply2 f m n = INT_2.gcd m n := by
  have hEx := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) NUMBERS.NAT
    (fun p z => ∃ m n, p = TARSKI.pair m n ∧ z = INT_2.gcd m n)
    (fun p hp => by
      rcases (ZFMISC_1.def2 NUMBERS.NAT NUMBERS.NAT p).mp hp with ⟨m, n, _, _, rfl⟩
      exact ⟨INT_2.gcd m n, mem_NAT_of_nat (INT_2.gcd_isNatural m n), m, n, rfl, rfl⟩)
  rcases hEx with ⟨f, hf, hfspec⟩
  refine ⟨f, hf, fun m n hm hn => ?_⟩
  rcases hfspec (TARSKI.pair m n) (ZFMISC_1.th87.mpr ⟨hm, hn⟩) with ⟨m', n', heq, hz⟩
  have ⟨hmm, hnn⟩ := XTUPLE_0.th1 heq
  unfold BINOP_1.apply2
  rw [hz, ← hmm, ← hnn]

/-- Mizar `NAT_LAT:def 1`: `hcflat`, gcd as a binary operation on `NAT`. -/
noncomputable def hcflat : TarskiSet.{u} := Classical.choose hcflat_exists

theorem hcflat_isBinOp : BINOP_1.isBinOp (hcflat : TarskiSet.{u}) NUMBERS.NAT :=
  (Classical.choose_spec hcflat_exists).1

theorem def1 {m n : TarskiSet.{u}}
    (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u})) (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    BINOP_1.apply2 hcflat m n = INT_2.gcd m n :=
  (Classical.choose_spec hcflat_exists).2 m n hm hn

theorem lcmlat_exists :
    ∃ f, BINOP_1.isBinOp f (NUMBERS.NAT : TarskiSet.{u}) ∧
      ∀ m n, m ∈ (NUMBERS.NAT : TarskiSet.{u}) → n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        BINOP_1.apply2 f m n = INT_2.lcm m n := by
  have hEx := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) NUMBERS.NAT
    (fun p z => ∃ m n, p = TARSKI.pair m n ∧ z = INT_2.lcm m n)
    (fun p hp => by
      rcases (ZFMISC_1.def2 NUMBERS.NAT NUMBERS.NAT p).mp hp with ⟨m, n, _, _, rfl⟩
      exact ⟨INT_2.lcm m n, mem_NAT_of_nat (INT_2.lcm_isNatural m n), m, n, rfl, rfl⟩)
  rcases hEx with ⟨f, hf, hfspec⟩
  refine ⟨f, hf, fun m n hm hn => ?_⟩
  rcases hfspec (TARSKI.pair m n) (ZFMISC_1.th87.mpr ⟨hm, hn⟩) with ⟨m', n', heq, hz⟩
  have ⟨hmm, hnn⟩ := XTUPLE_0.th1 heq
  unfold BINOP_1.apply2
  rw [hz, ← hmm, ← hnn]

/-- Mizar `NAT_LAT:def 2`: `lcmlat`, lcm as a binary operation on `NAT`. -/
noncomputable def lcmlat : TarskiSet.{u} := Classical.choose lcmlat_exists

theorem lcmlat_isBinOp : BINOP_1.isBinOp (lcmlat : TarskiSet.{u}) NUMBERS.NAT :=
  (Classical.choose_spec lcmlat_exists).1

theorem def2 {m n : TarskiSet.{u}}
    (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u})) (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    BINOP_1.apply2 lcmlat m n = INT_2.lcm m n :=
  (Classical.choose_spec lcmlat_exists).2 m n hm hn

/-- Mizar `NAT_LAT:def 3`: `Nat_Lattice = LattStr(# NAT, lcmlat, hcflat #)`. -/
noncomputable def Nat_Lattice : LattStr.{u} where
  carrier := NUMBERS.NAT
  L_join := lcmlat
  L_meet := hcflat
  hJoin := lcmlat_isBinOp
  hMeet := hcflat_isBinOp

/-- Mizar `NAT_LAT:1`: `p "\/" q = p lcm q` in `Nat_Lattice`. -/
theorem th1 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    LATTICES.join Nat_Lattice.toJoinSemiLattStr p q = INT_2.lcm p q :=
  def2 hp hq

/-- Mizar `NAT_LAT:2`: `p "/\" q = p gcd q` in `Nat_Lattice`. -/
theorem th2 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    LATTICES.meet Nat_Lattice.toMeetSemiLattStr p q = INT_2.gcd p q :=
  def1 hp hq

/-- Mizar `NAT_LAT:3`: in `Nat_Lattice`, `a [= b -> a divides b`. -/
theorem th3 {a b : TarskiSet.{u}}
    (ha : a ∈ Nat_Lattice.carrier) (hb : b ∈ Nat_Lattice.carrier)
    (hle : LATTICES.le Nat_Lattice.toJoinSemiLattStr a b) :
    INT_1.divides a b := by
  have heq : INT_2.lcm a b = b := (th1 ha hb).symm.trans hle
  exact (NEWTON.th44 (nat_of_mem_NAT ha) (nat_of_mem_NAT hb)).mpr heq

/-- Mizar `NAT_LAT:def 4`: `0_NN = 1`. -/
noncomputable def zero_NN : TarskiSet.{u} := FUNCT_3.one

/-- Mizar `NAT_LAT:def 5`: `1_NN = 0`. -/
noncomputable def one_NN : TarskiSet.{u} := (∅ : TarskiSet.{u})

/-- Mizar `NAT_LAT:4`: `0_NN = 1`. -/
theorem th4 : (zero_NN : TarskiSet.{u}) = FUNCT_3.one := rfl

/-- Mizar `NAT_LAT` registration: `Nat_Lattice` is a `Lattice`. -/
theorem Nat_Lattice_isLattice : isLattice (Nat_Lattice : LattStr.{u}) := by
  refine ⟨NAT_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [th1 ha hb, th1 hb ha]
    exact INT_2.lcm_comm (nat_isInteger (nat_of_mem_NAT ha)) (nat_isInteger (nat_of_mem_NAT hb))
  · intro a b c ha hb hc
    rw [th1 hb hc, th1 ha (mem_NAT_of_nat (INT_2.lcm_isNatural b c)),
      th1 ha hb, th1 (mem_NAT_of_nat (INT_2.lcm_isNatural a b)) hc]
    exact NEWTON.th43 (nat_of_mem_NAT ha) (nat_of_mem_NAT hb) (nat_of_mem_NAT hc)
  · intro a b ha hb
    rw [th2 ha hb, th1 (mem_NAT_of_nat (INT_2.gcd_isNatural a b)) hb]
    exact NEWTON.th53 (nat_of_mem_NAT ha) (nat_of_mem_NAT hb)
  · intro a b ha hb
    rw [th2 ha hb, th2 hb ha]
    exact INT_2.gcd_comm (nat_isInteger (nat_of_mem_NAT ha)) (nat_isInteger (nat_of_mem_NAT hb))
  · intro a b c ha hb hc
    rw [th2 hb hc, th2 ha (mem_NAT_of_nat (INT_2.gcd_isNatural b c)),
      th2 ha hb, th2 (mem_NAT_of_nat (INT_2.gcd_isNatural a b)) hc]
    exact NEWTON.th48 (nat_of_mem_NAT ha) (nat_of_mem_NAT hb) (nat_of_mem_NAT hc)
  · intro a b ha hb
    rw [th1 ha hb, th2 ha (mem_NAT_of_nat (INT_2.lcm_isNatural a b))]
    exact NEWTON.th54 (nat_of_mem_NAT ha) (nat_of_mem_NAT hb)

/-- Mizar `NAT_LAT` registration: `Nat_Lattice` is lower-bounded (with `Bottom = 0_NN = 1`). -/
theorem Nat_Lattice_isLowerBounded : isLowerBounded (Nat_Lattice : LattStr.{u}).toMeetSemiLattStr := by
  refine ⟨zero_NN, one_mem_NAT, fun a ha => ?_⟩
  unfold zero_NN
  rw [th2 one_mem_NAT ha, th2 ha one_mem_NAT]
  have h1 := NEWTON.th51 (nat_of_mem_NAT ha)
  exact ⟨(INT_2.gcd_comm (nat_isInteger one_isNat) (nat_isInteger (nat_of_mem_NAT ha))).trans h1, h1⟩

/-- Mizar `NAT_LAT:5`: `lcmlat.(p, q) = lcmlat.(q, p)`. -/
theorem th5 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 lcmlat p q = BINOP_1.apply2 lcmlat q p :=
  Nat_Lattice_isLattice.2.1 p q hp hq

/-- Mizar `NAT_LAT:6`: `hcflat.(q, p) = hcflat.(p, q)`. -/
theorem th6 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 hcflat q p = BINOP_1.apply2 hcflat p q :=
  Nat_Lattice_isLattice.2.2.2.2.1 q p hq hp

/-- Mizar `NAT_LAT:7`: `lcmlat.(p, lcmlat.(q, r)) = lcmlat.(lcmlat.(p, q), r)`. -/
theorem th7 {p q r : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) (hr : r ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 lcmlat p (BINOP_1.apply2 lcmlat q r) =
      BINOP_1.apply2 lcmlat (BINOP_1.apply2 lcmlat p q) r :=
  Nat_Lattice_isLattice.2.2.1 p q r hp hq hr

/-- Mizar `NAT_LAT:8`: four permutation-associativity laws for `lcmlat`. -/
theorem th8 {p q r : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) (hr : r ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 lcmlat p (BINOP_1.apply2 lcmlat q r) =
      BINOP_1.apply2 lcmlat (BINOP_1.apply2 lcmlat q p) r ∧
    BINOP_1.apply2 lcmlat p (BINOP_1.apply2 lcmlat q r) =
      BINOP_1.apply2 lcmlat (BINOP_1.apply2 lcmlat p r) q ∧
    BINOP_1.apply2 lcmlat p (BINOP_1.apply2 lcmlat q r) =
      BINOP_1.apply2 lcmlat (BINOP_1.apply2 lcmlat r q) p ∧
    BINOP_1.apply2 lcmlat p (BINOP_1.apply2 lcmlat q r) =
      BINOP_1.apply2 lcmlat (BINOP_1.apply2 lcmlat r p) q := by
  have hqr : BINOP_1.apply2 lcmlat q r ∈ Nat_Lattice.carrier := by
    rw [def2 hq hr]; exact mem_NAT_of_nat (INT_2.lcm_isNatural q r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [th7 hp hq hr, th5 hp hq]
  · rw [th5 hq hr, th7 hp hr hq]
  · rw [th5 hp hqr, th5 hq hr]
  · rw [th5 hq hr, th7 hp hr hq, th5 hp hr]

/-- Mizar `NAT_LAT:9`: `hcflat.(p, hcflat.(q, r)) = hcflat.(hcflat.(p, q), r)`. -/
theorem th9 {p q r : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) (hr : r ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 hcflat p (BINOP_1.apply2 hcflat q r) =
      BINOP_1.apply2 hcflat (BINOP_1.apply2 hcflat p q) r :=
  Nat_Lattice_isLattice.2.2.2.2.2.1 p q r hp hq hr

/-- Mizar `NAT_LAT:10`: four permutation-associativity laws for `hcflat`. -/
theorem th10 {p q r : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) (hr : r ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 hcflat p (BINOP_1.apply2 hcflat q r) =
      BINOP_1.apply2 hcflat (BINOP_1.apply2 hcflat q p) r ∧
    BINOP_1.apply2 hcflat p (BINOP_1.apply2 hcflat q r) =
      BINOP_1.apply2 hcflat (BINOP_1.apply2 hcflat p r) q ∧
    BINOP_1.apply2 hcflat p (BINOP_1.apply2 hcflat q r) =
      BINOP_1.apply2 hcflat (BINOP_1.apply2 hcflat r q) p ∧
    BINOP_1.apply2 hcflat p (BINOP_1.apply2 hcflat q r) =
      BINOP_1.apply2 hcflat (BINOP_1.apply2 hcflat r p) q := by
  have hqr : BINOP_1.apply2 hcflat q r ∈ Nat_Lattice.carrier := by
    rw [def1 hq hr]; exact mem_NAT_of_nat (INT_2.gcd_isNatural q r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [th9 hp hq hr, th6 hp hq]
  · rw [← th6 hq hr, th9 hp hr hq]
  · rw [← th6 hp hqr, ← th6 hq hr]
  · rw [← th6 hq hr, th9 hp hr hq, th6 hp hr]

/-- Mizar `NAT_LAT:11`: four meet-over-join absorption laws for `hcflat`/`lcmlat`. -/
theorem th11 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 hcflat q (BINOP_1.apply2 lcmlat q p) = q ∧
    BINOP_1.apply2 hcflat (BINOP_1.apply2 lcmlat p q) q = q ∧
    BINOP_1.apply2 hcflat q (BINOP_1.apply2 lcmlat p q) = q ∧
    BINOP_1.apply2 hcflat (BINOP_1.apply2 lcmlat q p) q = q := by
  have hqp : BINOP_1.apply2 lcmlat q p ∈ Nat_Lattice.carrier := by
    rw [def2 hq hp]; exact mem_NAT_of_nat (INT_2.lcm_isNatural q p)
  have h1 : BINOP_1.apply2 hcflat q (BINOP_1.apply2 lcmlat q p) = q :=
    Nat_Lattice_isLattice.2.2.2.2.2.2 q p hq hp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [th5 hp hq, th6 hq hqp, h1]
  · rw [th5 hp hq, h1]
  · rw [th6 hq hqp, h1]

/-- Mizar `NAT_LAT:12`: four join-over-meet absorption laws for `lcmlat`/`hcflat`. -/
theorem th12 {p q : TarskiSet.{u}}
    (hp : p ∈ Nat_Lattice.carrier) (hq : q ∈ Nat_Lattice.carrier) :
    BINOP_1.apply2 lcmlat q (BINOP_1.apply2 hcflat q p) = q ∧
    BINOP_1.apply2 lcmlat (BINOP_1.apply2 hcflat p q) q = q ∧
    BINOP_1.apply2 lcmlat q (BINOP_1.apply2 hcflat p q) = q ∧
    BINOP_1.apply2 lcmlat (BINOP_1.apply2 hcflat q p) q = q := by
  have hpq : BINOP_1.apply2 hcflat p q ∈ Nat_Lattice.carrier := by
    rw [def1 hp hq]; exact mem_NAT_of_nat (INT_2.gcd_isNatural p q)
  have h2 : BINOP_1.apply2 lcmlat (BINOP_1.apply2 hcflat p q) q = q :=
    Nat_Lattice_isLattice.2.2.2.1 p q hp hq
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [th6 hp hq, th5 hq hpq, h2]
  · rw [th5 hq hpq, h2]
  · rw [th6 hp hq, h2]

-- ============================================================================
-- Section 2: NATPLUS & NatPlus_Lattice (Def6–Def11, Th13–Th14)
-- ============================================================================

/-- Mizar `NAT_LAT:def 6`: `NATPLUS = {n in NAT : 0 < n}`. -/
noncomputable def NATPLUS : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (NUMBERS.NAT : TarskiSet.{u})
    (fun n => (∅ : TarskiSet.{u}) <ᵉ n))

theorem NATPLUS_subset : (NATPLUS : TarskiSet.{u}) ⊆ NUMBERS.NAT := fun n hn =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation (NUMBERS.NAT : TarskiSet.{u})
    (fun n => (∅ : TarskiSet.{u}) <ᵉ n)) n).mp hn).1

theorem def6 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ (NATPLUS : TarskiSet.{u}) ↔ (∅ : TarskiSet.{u}) <ᵉ n := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (NUMBERS.NAT : TarskiSet.{u})
    (fun n => (∅ : TarskiSet.{u}) <ᵉ n)) n
  unfold NATPLUS
  rw [hspec]
  exact ⟨And.right, fun h => ⟨mem_NAT_of_nat hn, h⟩⟩

/-- Mizar `NAT_LAT` registration: `NATPLUS` is non empty (`1 ∈ NATPLUS`). -/
theorem NATPLUS_nonempty : (NATPLUS : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ NATPLUS :=
    (def6 one_isNat).mpr ((nat_pos_iff_ne_zero one_isNat).mpr fun h => by
      have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
        unfold FUNCT_3.one; exact (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
      rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0)
  exact fun hemp => (XBOOLE_0.empty_iff _).mp (hemp ▸ h1)

/-- Mizar `NAT_LAT`: `NatPlus` mode (`Element of NATPLUS`). -/
def isNatPlus (n : TarskiSet.{u}) : Prop := n ∈ (NATPLUS : TarskiSet.{u})

theorem isNatPlus_nat {n : TarskiSet.{u}} (hn : isNatPlus n) :
    ORDINAL1.isNatural n ∧ (∅ : TarskiSet.{u}) <ᵉ n := by
  have hN := nat_of_mem_NAT (NATPLUS_subset n hn)
  exact ⟨hN, (def6 hN).mp hn⟩

/-- Mizar `NAT_LAT:def 7`: `@k` (coercion of positive natural `k` to `NatPlus`). -/
abbrev toNatPlus (k : TarskiSet.{u}) : TarskiSet.{u} := k

theorem hcflatplus_exists :
    ∃ f, BINOP_1.isBinOp f (NATPLUS : TarskiSet.{u}) ∧
      ∀ m n, m ∈ (NATPLUS : TarskiSet.{u}) → n ∈ (NATPLUS : TarskiSet.{u}) →
        BINOP_1.apply2 f m n = INT_2.gcd m n := by
  have hEx := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product NATPLUS NATPLUS) NATPLUS
    (fun p z => ∃ m n, p = TARSKI.pair m n ∧ z = INT_2.gcd m n)
    (fun p hp => by
      rcases (ZFMISC_1.def2 NATPLUS NATPLUS p).mp hp with ⟨m, n, hm, hn, rfl⟩
      have ⟨hmN, hm0⟩ := isNatPlus_nat hm
      have ⟨hnN, _⟩ := isNatPlus_nat hn
      exact ⟨INT_2.gcd m n, (def6 (INT_2.gcd_isNatural m n)).mpr (gcd_pos hmN hnN hm0), m, n, rfl, rfl⟩)
  rcases hEx with ⟨f, hf, hfspec⟩
  refine ⟨f, hf, fun m n hm hn => ?_⟩
  rcases hfspec (TARSKI.pair m n) (ZFMISC_1.th87.mpr ⟨hm, hn⟩) with ⟨m', n', heq, hz⟩
  have ⟨hmm, hnn⟩ := XTUPLE_0.th1 heq
  unfold BINOP_1.apply2
  rw [hz, ← hmm, ← hnn]

/-- Mizar `NAT_LAT:def 8`: `hcflatplus`, gcd as a binary operation on `NATPLUS`. -/
noncomputable def hcflatplus : TarskiSet.{u} := Classical.choose hcflatplus_exists

theorem hcflatplus_isBinOp : BINOP_1.isBinOp (hcflatplus : TarskiSet.{u}) NATPLUS :=
  (Classical.choose_spec hcflatplus_exists).1

theorem def8 {m n : TarskiSet.{u}}
    (hm : m ∈ (NATPLUS : TarskiSet.{u})) (hn : n ∈ (NATPLUS : TarskiSet.{u})) :
    BINOP_1.apply2 hcflatplus m n = INT_2.gcd m n :=
  (Classical.choose_spec hcflatplus_exists).2 m n hm hn

theorem lcmlatplus_exists :
    ∃ f, BINOP_1.isBinOp f (NATPLUS : TarskiSet.{u}) ∧
      ∀ m n, m ∈ (NATPLUS : TarskiSet.{u}) → n ∈ (NATPLUS : TarskiSet.{u}) →
        BINOP_1.apply2 f m n = INT_2.lcm m n := by
  have hEx := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product NATPLUS NATPLUS) NATPLUS
    (fun p z => ∃ m n, p = TARSKI.pair m n ∧ z = INT_2.lcm m n)
    (fun p hp => by
      rcases (ZFMISC_1.def2 NATPLUS NATPLUS p).mp hp with ⟨m, n, hm, hn, rfl⟩
      have ⟨hmN, hm0⟩ := isNatPlus_nat hm
      have ⟨hnN, hn0⟩ := isNatPlus_nat hn
      exact ⟨INT_2.lcm m n, (def6 (INT_2.lcm_isNatural m n)).mpr (lcm_pos hmN hnN hm0 hn0), m, n, rfl, rfl⟩)
  rcases hEx with ⟨f, hf, hfspec⟩
  refine ⟨f, hf, fun m n hm hn => ?_⟩
  rcases hfspec (TARSKI.pair m n) (ZFMISC_1.th87.mpr ⟨hm, hn⟩) with ⟨m', n', heq, hz⟩
  have ⟨hmm, hnn⟩ := XTUPLE_0.th1 heq
  unfold BINOP_1.apply2
  rw [hz, ← hmm, ← hnn]

/-- Mizar `NAT_LAT:def 9`: `lcmlatplus`, lcm as a binary operation on `NATPLUS`. -/
noncomputable def lcmlatplus : TarskiSet.{u} := Classical.choose lcmlatplus_exists

theorem lcmlatplus_isBinOp : BINOP_1.isBinOp (lcmlatplus : TarskiSet.{u}) NATPLUS :=
  (Classical.choose_spec lcmlatplus_exists).1

theorem def9 {m n : TarskiSet.{u}}
    (hm : m ∈ (NATPLUS : TarskiSet.{u})) (hn : n ∈ (NATPLUS : TarskiSet.{u})) :
    BINOP_1.apply2 lcmlatplus m n = INT_2.lcm m n :=
  (Classical.choose_spec lcmlatplus_exists).2 m n hm hn

/-- Mizar `NAT_LAT:def 10`: `NatPlus_Lattice = LattStr(# NATPLUS, lcmlatplus, hcflatplus #)`. -/
noncomputable def NatPlus_Lattice : LattStr.{u} where
  carrier := NATPLUS
  L_join := lcmlatplus
  L_meet := hcflatplus
  hJoin := lcmlatplus_isBinOp
  hMeet := hcflatplus_isBinOp

/-- Mizar `NAT_LAT:def 11`: `@m` for `m` an element of `NatPlus_Lattice`. -/
abbrev toNatPlusLat (m : TarskiSet.{u}) : TarskiSet.{u} := m

/-- Mizar `NAT_LAT:13`: `p "\/" q = @p lcm @q` in `NatPlus_Lattice`. -/
theorem th13 {p q : TarskiSet.{u}}
    (hp : p ∈ NatPlus_Lattice.carrier) (hq : q ∈ NatPlus_Lattice.carrier) :
    LATTICES.join NatPlus_Lattice.toJoinSemiLattStr p q = INT_2.lcm p q :=
  def9 hp hq

/-- Mizar `NAT_LAT:14`: `p "/\" q = @p gcd @q` in `NatPlus_Lattice`. -/
theorem th14 {p q : TarskiSet.{u}}
    (hp : p ∈ NatPlus_Lattice.carrier) (hq : q ∈ NatPlus_Lattice.carrier) :
    LATTICES.meet NatPlus_Lattice.toMeetSemiLattStr p q = INT_2.gcd p q :=
  def8 hp hq

/-- Mizar `NAT_LAT` registration: `NatPlus_Lattice` is a `Lattice`. -/
theorem NatPlus_Lattice_isLattice : isLattice (NatPlus_Lattice : LattStr.{u}) := by
  refine ⟨NATPLUS_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [th13 ha hb, th13 hb ha]
    exact INT_2.lcm_comm (nat_isInteger (isNatPlus_nat ha).1) (nat_isInteger (isNatPlus_nat hb).1)
  · intro a b c ha hb hc
    have ⟨haN, ha0⟩ := isNatPlus_nat ha
    have ⟨hbN, hb0⟩ := isNatPlus_nat hb
    have ⟨hcN, hc0⟩ := isNatPlus_nat hc
    have hbc : INT_2.lcm b c ∈ NATPLUS := (def6 (INT_2.lcm_isNatural b c)).mpr (lcm_pos hbN hcN hb0 hc0)
    have hab : INT_2.lcm a b ∈ NATPLUS := (def6 (INT_2.lcm_isNatural a b)).mpr (lcm_pos haN hbN ha0 hb0)
    rw [th13 hb hc, th13 ha hbc, th13 ha hb, th13 hab hc]
    exact NEWTON.th43 haN hbN hcN
  · intro a b ha hb
    have ⟨haN, ha0⟩ := isNatPlus_nat ha
    have ⟨hbN, _⟩ := isNatPlus_nat hb
    have hab : INT_2.gcd a b ∈ NATPLUS := (def6 (INT_2.gcd_isNatural a b)).mpr (gcd_pos haN hbN ha0)
    rw [th14 ha hb, th13 hab hb]
    exact NEWTON.th53 haN hbN
  · intro a b ha hb
    rw [th14 ha hb, th14 hb ha]
    exact INT_2.gcd_comm (nat_isInteger (isNatPlus_nat ha).1) (nat_isInteger (isNatPlus_nat hb).1)
  · intro a b c ha hb hc
    have ⟨haN, ha0⟩ := isNatPlus_nat ha
    have ⟨hbN, hb0⟩ := isNatPlus_nat hb
    have ⟨hcN, _⟩ := isNatPlus_nat hc
    have hbc : INT_2.gcd b c ∈ NATPLUS := (def6 (INT_2.gcd_isNatural b c)).mpr (gcd_pos hbN hcN hb0)
    have hab : INT_2.gcd a b ∈ NATPLUS := (def6 (INT_2.gcd_isNatural a b)).mpr (gcd_pos haN hbN ha0)
    rw [th14 hb hc, th14 ha hbc, th14 ha hb, th14 hab hc]
    exact NEWTON.th48 haN hbN hcN
  · intro a b ha hb
    have ⟨haN, ha0⟩ := isNatPlus_nat ha
    have ⟨hbN, hb0⟩ := isNatPlus_nat hb
    have hab : INT_2.lcm a b ∈ NATPLUS := (def6 (INT_2.lcm_isNatural a b)).mpr (lcm_pos haN hbN ha0 hb0)
    rw [th13 ha hb, th14 ha hab]
    exact NEWTON.th54 haN hbN

-- ============================================================================
-- Section 3: SubLattice (Def12, Registration, Th15–Th16)
-- ============================================================================

/-- Mizar `NAT_LAT:def 12`: `SubLattice of L`. -/
def isSubLattice (L S : LattStr.{u}) : Prop :=
  isLattice S ∧
  S.carrier ⊆ L.carrier ∧
  S.L_join = REALSET1.restrictBinOp L.L_join S.carrier ∧
  S.L_meet = REALSET1.restrictBinOp L.L_meet S.carrier

/-- Mizar `NAT_LAT:15`: every lattice `L` is a `SubLattice of L`. -/
theorem th15 {L : LattStr.{u}} (hL : isLattice L) : isSubLattice L L := by
  refine ⟨hL, fun _ h => h, ?_, ?_⟩
  · have hdom : RELAT_1.dom L.L_join = ZFMISC_1.product L.carrier L.carrier :=
      L.hJoin.2.1 hL.1
    rw [REALSET1.def2, ← hdom]
    exact (RELAT_1.th68 L.hJoin.1.1.1 (fun _ h => h)).symm
  · have hdom : RELAT_1.dom L.L_meet = ZFMISC_1.product L.carrier L.carrier :=
      L.hMeet.2.1 hL.1
    rw [REALSET1.def2, ← hdom]
    exact (RELAT_1.th68 L.hMeet.1.1.1 (fun _ h => h)).symm

/-- Mizar `NAT_LAT` registration: existence of a strict `SubLattice of L`. -/
theorem SubLattice_exists {L : LattStr.{u}} (hL : isLattice L) :
    ∃ S : LattStr.{u}, isSubLattice L S :=
  ⟨L, th15 hL⟩

/-- Mizar `NAT_LAT:16`: `NatPlus_Lattice is SubLattice of Nat_Lattice`. -/
theorem th16 : isSubLattice (Nat_Lattice : LattStr.{u}) NatPlus_Lattice := by
  have hsub : NatPlus_Lattice.carrier ⊆ Nat_Lattice.carrier := NATPLUS_subset
  have hprod_sub : ZFMISC_1.product NATPLUS NATPLUS ⊆ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
    ZFMISC_1.th96 hsub hsub
  refine ⟨NatPlus_Lattice_isLattice, hsub, ?_, ?_⟩
  · have hdom1 : RELAT_1.dom lcmlatplus = ZFMISC_1.product NATPLUS NATPLUS :=
      lcmlatplus_isBinOp.2.1 NATPLUS_nonempty
    have hdom2 : RELAT_1.dom (REALSET1.restrictBinOp lcmlat NATPLUS) = ZFMISC_1.product NATPLUS NATPLUS := by
      rw [REALSET1.def2, RELAT_1.th61]
      rw [lcmlat_isBinOp.2.1 NAT_nonempty]
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hprod_sub
    refine FUNCT_1.th2 lcmlatplus_isBinOp.1.1
      (REALSET1.restrictBinOp_isFunction lcmlat_isBinOp.1.1 NATPLUS)
      (hdom1.trans hdom2.symm) ?_
    intro x hx
    change x ∈ RELAT_1.dom lcmlatplus at hx
    rw [hdom1] at hx
    rcases (ZFMISC_1.def2 NATPLUS NATPLUS x).mp hx with ⟨a, b, ha, hb, rfl⟩
    change BINOP_1.apply2 lcmlatplus a b = FUNCT_1.apply (REALSET1.restrictBinOp lcmlat NATPLUS) (TARSKI.pair a b)
    rw [REALSET1.def2, FUNCT_1.th49 lcmlat_isBinOp.1.1.2 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)]
    exact (def9 ha hb).trans (def2 (hsub a ha) (hsub b hb)).symm
  · have hdom1 : RELAT_1.dom hcflatplus = ZFMISC_1.product NATPLUS NATPLUS :=
      hcflatplus_isBinOp.2.1 NATPLUS_nonempty
    have hdom2 : RELAT_1.dom (REALSET1.restrictBinOp hcflat NATPLUS) = ZFMISC_1.product NATPLUS NATPLUS := by
      rw [REALSET1.def2, RELAT_1.th61]
      rw [hcflat_isBinOp.2.1 NAT_nonempty]
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hprod_sub
    refine FUNCT_1.th2 hcflatplus_isBinOp.1.1
      (REALSET1.restrictBinOp_isFunction hcflat_isBinOp.1.1 NATPLUS)
      (hdom1.trans hdom2.symm) ?_
    intro x hx
    change x ∈ RELAT_1.dom hcflatplus at hx
    rw [hdom1] at hx
    rcases (ZFMISC_1.def2 NATPLUS NATPLUS x).mp hx with ⟨a, b, ha, hb, rfl⟩
    change BINOP_1.apply2 hcflatplus a b = FUNCT_1.apply (REALSET1.restrictBinOp hcflat NATPLUS) (TARSKI.pair a b)
    rw [REALSET1.def2, FUNCT_1.th49 hcflat_isBinOp.1.1.2 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)]
    exact (def8 ha hb).trans (def1 (hsub a ha) (hsub b hb)).symm

end NAT_LAT
