module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_4
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL11

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# YELLOW10 — Product of Relational Structures

1-to-1 Lean 4 translation of Mizar MML article `YELLOW10`
(*Product of Relational Structures*, by Artur Korniłowicz, 1998;
article 339 in `mizarccl_translation_order.yaml`).
-/

@[expose] public section

namespace YELLOW10

universe u

open ORDERS_2 (RelStr)
open YELLOW_3 (prodRelStr)

private theorem pair_mem_prod {S T : RelStr.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.fst x ∈ S.carrier ∧ XTUPLE_0.snd x ∈ T.carrier ∧
      x = TARSKI.pair (XTUPLE_0.fst x) (XTUPLE_0.snd x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨ha, hb, rfl⟩

private theorem prod_le_iff_coords {S T : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    ORDERS_2.le (prodRelStr S T) x y ↔
      ORDERS_2.le S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
      ORDERS_2.le T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, YELLOW_3.th11]

/-! ## Bounds, Suprema, Infima, Meets, Joins, and Complements in Products (Th1–Th25) -/

/-- Registration: `[:S, T:]` is upper-bounded when `S` and `T` are upper-bounded. -/
theorem prodRelStr_upperBounded {S T : RelStr.{u}}
    (hS : YELLOW_0.isUpperBounded S) (hT : YELLOW_0.isUpperBounded T) :
    YELLOW_0.isUpperBounded (prodRelStr S T) := by
  obtain ⟨s, hs, hsge⟩ := hS
  obtain ⟨t, ht, htge⟩ := hT
  refine ⟨TARSKI.pair s t, ZFMISC_1.th87.mpr ⟨hs, ht⟩, fun p hp _ => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
  exact YELLOW_3.th11.mp ⟨hsge a ha ha, htge b hb hb⟩

/-- Registration: `[:S, T:]` is lower-bounded when `S` and `T` are lower-bounded. -/
theorem prodRelStr_lowerBounded {S T : RelStr.{u}}
    (hS : YELLOW_0.isLowerBounded S) (hT : YELLOW_0.isLowerBounded T) :
    YELLOW_0.isLowerBounded (prodRelStr S T) := by
  obtain ⟨s, hs, hsle⟩ := hS
  obtain ⟨t, ht, htle⟩ := hT
  refine ⟨TARSKI.pair s t, ZFMISC_1.th87.mpr ⟨hs, ht⟩, fun p hp _ => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
  exact YELLOW_3.th11.mp ⟨hsle a ha ha, htle b hb hb⟩

/-- `YELLOW10:1` — if `[:S, T:]` is upper-bounded (and `S, T` non-empty), then `S` and `T` are upper-bounded. -/
theorem th1 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hub : YELLOW_0.isUpperBounded (prodRelStr S T)) :
    YELLOW_0.isUpperBounded S ∧ YELLOW_0.isUpperBounded T := by
  obtain ⟨p, hp, hpge⟩ := hub
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
  obtain ⟨s0, hs0⟩ := XBOOLE_0.th7 hSne
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 hTne
  refine ⟨⟨s, hs, fun a ha _ => (YELLOW_3.th11.mpr (hpge _ (ZFMISC_1.th87.mpr ⟨ha, ht0⟩) (ZFMISC_1.th87.mpr ⟨ha, ht0⟩))).1⟩,
          ⟨t, ht, fun b hb _ => (YELLOW_3.th11.mpr (hpge _ (ZFMISC_1.th87.mpr ⟨hs0, hb⟩) (ZFMISC_1.th87.mpr ⟨hs0, hb⟩))).2⟩⟩

/-- `YELLOW10:2` — if `[:S, T:]` is lower-bounded (and `S, T` non-empty), then `S` and `T` are lower-bounded. -/
theorem th2 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hlb : YELLOW_0.isLowerBounded (prodRelStr S T)) :
    YELLOW_0.isLowerBounded S ∧ YELLOW_0.isLowerBounded T := by
  obtain ⟨p, hp, hple⟩ := hlb
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hp
  obtain ⟨s0, hs0⟩ := XBOOLE_0.th7 hSne
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 hTne
  refine ⟨⟨s, hs, fun a ha _ => (YELLOW_3.th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨ha, ht0⟩) (ZFMISC_1.th87.mpr ⟨ha, ht0⟩))).1⟩,
          ⟨t, ht, fun b hb _ => (YELLOW_3.th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨hs0, hb⟩) (ZFMISC_1.th87.mpr ⟨hs0, hb⟩))).2⟩⟩

/-- `YELLOW10:3` (`Th3`) — `Top [:S, T:] = [Top S, Top T]`. -/
theorem th3 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    (hSub : YELLOW_0.isUpperBounded S) (hTub : YELLOW_0.isUpperBounded T) :
    YELLOW_0.Top (prodRelStr S T) = TARSKI.pair (YELLOW_0.Top S) (YELLOW_0.Top T) := by
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  have hPub := prodRelStr_upperBounded hSub hTub
  have htopP := (YELLOW_0.def10 (YELLOW_0.th43 hPub hPa).1).1
  have htopS := (YELLOW_0.def10 (YELLOW_0.th43 hSub hSa).1).1
  have htopT := (YELLOW_0.def10 (YELLOW_0.th43 hTub hTa).1).1
  have hpair : TARSKI.pair (YELLOW_0.Top S) (YELLOW_0.Top T) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨htopS, htopT⟩
  have hle1 : ORDERS_2.le (prodRelStr S T) (TARSKI.pair (YELLOW_0.Top S) (YELLOW_0.Top T)) (YELLOW_0.Top (prodRelStr S T)) :=
    YELLOW_0.th45 hPub hPa hpair
  have hle2 : ORDERS_2.le (prodRelStr S T) (YELLOW_0.Top (prodRelStr S T)) (TARSKI.pair (YELLOW_0.Top S) (YELLOW_0.Top T)) := by
    obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp htopP
    rw [YELLOW_0.Top, heq]
    exact YELLOW_3.th11.mp ⟨YELLOW_0.th45 hSub hSa ha, YELLOW_0.th45 hTub hTa hb⟩
  exact hPa _ _ htopP hpair hle2 hle1

/-- `YELLOW10:4` (`Th4`) — `Bottom [:S, T:] = [Bottom S, Bottom T]`. -/
theorem th4 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    (hSlb : YELLOW_0.isLowerBounded S) (hTlb : YELLOW_0.isLowerBounded T) :
    YELLOW_0.Bottom (prodRelStr S T) = TARSKI.pair (YELLOW_0.Bottom S) (YELLOW_0.Bottom T) := by
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  have hPlb := prodRelStr_lowerBounded hSlb hTlb
  have hbotP := (YELLOW_0.def9 (YELLOW_0.th42 hPlb hPa).1).1
  have hbotS := (YELLOW_0.def9 (YELLOW_0.th42 hSlb hSa).1).1
  have hbotT := (YELLOW_0.def9 (YELLOW_0.th42 hTlb hTa).1).1
  have hpair : TARSKI.pair (YELLOW_0.Bottom S) (YELLOW_0.Bottom T) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨hbotS, hbotT⟩
  have hle1 : ORDERS_2.le (prodRelStr S T) (YELLOW_0.Bottom (prodRelStr S T)) (TARSKI.pair (YELLOW_0.Bottom S) (YELLOW_0.Bottom T)) :=
    YELLOW_0.th44 hPlb hPa hpair
  have hle2 : ORDERS_2.le (prodRelStr S T) (TARSKI.pair (YELLOW_0.Bottom S) (YELLOW_0.Bottom T)) (YELLOW_0.Bottom (prodRelStr S T)) := by
    obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp hbotP
    rw [show YELLOW_0.Bottom (prodRelStr S T) = TARSKI.pair a b from heq]
    exact YELLOW_3.th11.mp ⟨YELLOW_0.th44 hSlb hSa ha, YELLOW_0.th44 hTlb hTa hb⟩
  exact hPa _ _ hbotP hpair hle1 hle2

/-- `YELLOW10:5` (`Th5`) — `sup D = [sup (proj1 D), sup (proj2 D)]`. -/
theorem th5 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S T).carrier)
    (hex : YELLOW_0.exSupOf D (prodRelStr S T)) :
    YELLOW_0.sup D (prodRelStr S T) =
      TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) S) (YELLOW_0.sup (XTUPLE_0.proj2 D) T) := by
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  obtain ⟨hex1, hex2⟩ := (YELLOW_3.th41 hSa hTa hD).mpr hex
  have hs1 := YELLOW_0.def9 hex1
  have hs2 := YELLOW_0.def9 hex2
  have hsP := YELLOW_0.def9 hex
  have hpair : TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) S) (YELLOW_0.sup (XTUPLE_0.proj2 D) T) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨hs1.1, hs2.1⟩
  have hle1 : ORDERS_2.le (prodRelStr S T) (YELLOW_0.sup D (prodRelStr S T))
      (TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) S) (YELLOW_0.sup (XTUPLE_0.proj2 D) T)) :=
    hsP.2.2.1 _ hpair ((YELLOW_3.th31 hD).mpr ⟨hs1.2.1, hs2.2.1⟩)
  obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp hsP.1
  have ⟨haU, hbU⟩ := (YELLOW_3.th31 hD).mp (heq ▸ hsP.2.1)
  have hle2 : ORDERS_2.le (prodRelStr S T)
      (TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) S) (YELLOW_0.sup (XTUPLE_0.proj2 D) T))
      (YELLOW_0.sup D (prodRelStr S T)) := by
    rw [heq]
    exact YELLOW_3.th11.mp ⟨hs1.2.2.1 a ha haU, hs2.2.2.1 b hb hbU⟩
  exact hPa _ _ hsP.1 hpair hle1 hle2

/-- `YELLOW10:6` — `inf D = [inf (proj1 D), inf (proj2 D)]`. -/
theorem th6 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S T).carrier)
    (hex : YELLOW_0.exInfOf D (prodRelStr S T)) :
    YELLOW_0.inf D (prodRelStr S T) =
      TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) S) (YELLOW_0.inf (XTUPLE_0.proj2 D) T) := by
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  obtain ⟨hex1, hex2⟩ := (YELLOW_3.th42 hSa hTa hD).mpr hex
  have hi1 := YELLOW_0.def10 hex1
  have hi2 := YELLOW_0.def10 hex2
  have hiP := YELLOW_0.def10 hex
  have hpair : TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) S) (YELLOW_0.inf (XTUPLE_0.proj2 D) T) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨hi1.1, hi2.1⟩
  have hle1 : ORDERS_2.le (prodRelStr S T)
      (TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) S) (YELLOW_0.inf (XTUPLE_0.proj2 D) T))
      (YELLOW_0.inf D (prodRelStr S T)) :=
    hiP.2.2.1 _ hpair ((YELLOW_3.th34 hD).mpr ⟨hi1.2.1, hi2.2.1⟩)
  obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp hiP.1
  have ⟨haL, hbL⟩ := (YELLOW_3.th34 hD).mp (heq ▸ hiP.2.1)
  have hle2 : ORDERS_2.le (prodRelStr S T) (YELLOW_0.inf D (prodRelStr S T))
      (TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) S) (YELLOW_0.inf (XTUPLE_0.proj2 D) T)) := by
    rw [heq]
    exact YELLOW_3.th11.mp ⟨hi1.2.2.1 a ha haL, hi2.2.2.1 b hb hbL⟩
  exact hPa _ _ hiP.1 hpair hle2 hle1

/-- `YELLOW10:7` — `x is_<=_than {y} ↔ x`1 is_<=_than {y`1} ∧ x`2 is_<=_than {y`2}`. -/
theorem th7 {S T : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    LATTICE3.isLEThan (prodRelStr S T) x (TARSKI.singleton y) ↔
      LATTICE3.isLEThan S (XTUPLE_0.fst x) (TARSKI.singleton (XTUPLE_0.fst y)) ∧
      LATTICE3.isLEThan T (XTUPLE_0.snd x) (TARSKI.singleton (XTUPLE_0.snd y)) := by
  have ⟨_, _, hxe⟩ := pair_mem_prod hx
  have ⟨hy1, hy2, hye⟩ := pair_mem_prod hy
  constructor
  · intro h
    have hxy := (prod_le_iff_coords hx hy).mp (h y hy ((TARSKI.def1 y y).mpr rfl))
    exact ⟨fun b _ hb => ((TARSKI.def1 _ _).mp hb) ▸ hxy.1,
           fun b _ hb => ((TARSKI.def1 _ _).mp hb) ▸ hxy.2⟩
  · rintro ⟨h1, h2⟩ b _ hb
    rw [(TARSKI.def1 _ _).mp hb]
    exact (prod_le_iff_coords hx hy).mpr ⟨h1 _ hy1 ((TARSKI.def1 _ _).mpr rfl), h2 _ hy2 ((TARSKI.def1 _ _).mpr rfl)⟩

/-- `YELLOW10:8` — `x is_<=_than {y, z} ↔ x`1 is_<=_than {y`1, z`1} ∧ x`2 is_<=_than {y`2, z`2}`. -/
theorem th8 {S T : RelStr.{u}} {x y z : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) (hz : z ∈ (prodRelStr S T).carrier) :
    LATTICE3.isLEThan (prodRelStr S T) x (TARSKI.upair y z) ↔
      LATTICE3.isLEThan S (XTUPLE_0.fst x) (TARSKI.upair (XTUPLE_0.fst y) (XTUPLE_0.fst z)) ∧
      LATTICE3.isLEThan T (XTUPLE_0.snd x) (TARSKI.upair (XTUPLE_0.snd y) (XTUPLE_0.snd z)) := by
  have ⟨hy1, hy2, _⟩ := pair_mem_prod hy
  have ⟨hz1, hz2, _⟩ := pair_mem_prod hz
  constructor
  · intro h
    have hxy := (prod_le_iff_coords hx hy).mp (h y hy ((TARSKI.def2 y z y).mpr (Or.inl rfl)))
    have hxz := (prod_le_iff_coords hx hz).mp (h z hz ((TARSKI.def2 y z z).mpr (Or.inr rfl)))
    exact ⟨fun b _ hb => by rcases (TARSKI.def2 _ _ b).mp hb with rfl | rfl; exact hxy.1; exact hxz.1,
           fun b _ hb => by rcases (TARSKI.def2 _ _ b).mp hb with rfl | rfl; exact hxy.2; exact hxz.2⟩
  · rintro ⟨h1, h2⟩ b _ hb
    rcases (TARSKI.def2 y z b).mp hb with rfl | rfl
    · exact (prod_le_iff_coords hx hy).mpr
        ⟨h1 _ hy1 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)), h2 _ hy2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))⟩
    · exact (prod_le_iff_coords hx hz).mpr
        ⟨h1 _ hz1 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)), h2 _ hz2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))⟩

/-- `YELLOW10:9` — `x is_>=_than {y} ↔ x`1 is_>=_than {y`1} ∧ x`2 is_>=_than {y`2}`. -/
theorem th9 {S T : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    LATTICE3.isSetLEThan (prodRelStr S T) (TARSKI.singleton y) x ↔
      LATTICE3.isSetLEThan S (TARSKI.singleton (XTUPLE_0.fst y)) (XTUPLE_0.fst x) ∧
      LATTICE3.isSetLEThan T (TARSKI.singleton (XTUPLE_0.snd y)) (XTUPLE_0.snd x) := by
  have ⟨hy1, hy2, _⟩ := pair_mem_prod hy
  constructor
  · intro h
    have hyx := (prod_le_iff_coords hy hx).mp (h y hy ((TARSKI.def1 y y).mpr rfl))
    exact ⟨fun b _ hb => ((TARSKI.def1 _ _).mp hb) ▸ hyx.1,
           fun b _ hb => ((TARSKI.def1 _ _).mp hb) ▸ hyx.2⟩
  · rintro ⟨h1, h2⟩ b _ hb
    rw [(TARSKI.def1 _ _).mp hb]
    exact (prod_le_iff_coords hy hx).mpr ⟨h1 _ hy1 ((TARSKI.def1 _ _).mpr rfl), h2 _ hy2 ((TARSKI.def1 _ _).mpr rfl)⟩

/-- `YELLOW10:10` — `x is_>=_than {y, z} ↔ x`1 is_>=_than {y`1, z`1} ∧ x`2 is_>=_than {y`2, z`2}`. -/
theorem th10 {S T : RelStr.{u}} {x y z : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) (hz : z ∈ (prodRelStr S T).carrier) :
    LATTICE3.isSetLEThan (prodRelStr S T) (TARSKI.upair y z) x ↔
      LATTICE3.isSetLEThan S (TARSKI.upair (XTUPLE_0.fst y) (XTUPLE_0.fst z)) (XTUPLE_0.fst x) ∧
      LATTICE3.isSetLEThan T (TARSKI.upair (XTUPLE_0.snd y) (XTUPLE_0.snd z)) (XTUPLE_0.snd x) := by
  have ⟨hy1, hy2, _⟩ := pair_mem_prod hy
  have ⟨hz1, hz2, _⟩ := pair_mem_prod hz
  constructor
  · intro h
    have hyx := (prod_le_iff_coords hy hx).mp (h y hy ((TARSKI.def2 y z y).mpr (Or.inl rfl)))
    have hzx := (prod_le_iff_coords hz hx).mp (h z hz ((TARSKI.def2 y z z).mpr (Or.inr rfl)))
    exact ⟨fun b _ hb => by rcases (TARSKI.def2 _ _ b).mp hb with rfl | rfl; exact hyx.1; exact hzx.1,
           fun b _ hb => by rcases (TARSKI.def2 _ _ b).mp hb with rfl | rfl; exact hyx.2; exact hzx.2⟩
  · rintro ⟨h1, h2⟩ b _ hb
    rcases (TARSKI.def2 y z b).mp hb with rfl | rfl
    · exact (prod_le_iff_coords hy hx).mpr
        ⟨h1 _ hy1 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)), h2 _ hy2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))⟩
    · exact (prod_le_iff_coords hz hx).mpr
        ⟨h1 _ hz1 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)), h2 _ hz2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))⟩

/-- `YELLOW10:11` — `ex_inf_of {x, y}, [:S, T:] ↔ ex_inf_of {x`1, y`1}, S ∧ ex_inf_of {x`2, y`2}, T`. -/
theorem th11 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    YELLOW_0.exInfOf (TARSKI.upair x y) (prodRelStr S T) ↔
      YELLOW_0.exInfOf (TARSKI.upair (XTUPLE_0.fst x) (XTUPLE_0.fst y)) S ∧
      YELLOW_0.exInfOf (TARSKI.upair (XTUPLE_0.snd x) (XTUPLE_0.snd y)) T := by
  have hsub : TARSKI.upair x y ⊆ (prodRelStr S T).carrier := fun p hp => by
    rcases (TARSKI.def2 x y p).mp hp with rfl | rfl; exact hx; exact hy
  have hp1 : XTUPLE_0.proj1 (TARSKI.upair x y) = TARSKI.upair (XTUPLE_0.fst x) (XTUPLE_0.fst y) := by
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
    obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]
    apply TARSKI.th1; intro u; rw [XTUPLE_0.def4, TARSKI.def2]
    constructor
    · rintro ⟨v, hv⟩; rcases (TARSKI.def2 _ _ _).mp hv with h | h
      · exact Or.inl (XTUPLE_0.th1 h).1
      · exact Or.inr (XTUPLE_0.th1 h).1
    · rintro (rfl | rfl)
      · exact ⟨b, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨d, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
  have hp2 : XTUPLE_0.proj2 (TARSKI.upair x y) = TARSKI.upair (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
    obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
    apply TARSKI.th1; intro v; rw [XTUPLE_0.def5, TARSKI.def2]
    constructor
    · rintro ⟨u, hu⟩; rcases (TARSKI.def2 _ _ _).mp hu with h | h
      · exact Or.inl (XTUPLE_0.th1 h).2
      · exact Or.inr (XTUPLE_0.th1 h).2
    · rintro (rfl | rfl)
      · exact ⟨a, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨c, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
  rw [← hp1, ← hp2]
  exact (YELLOW_3.th42 hSa hTa hsub).symm

/-- `YELLOW10:12` — `ex_sup_of {x, y}, [:S, T:] ↔ ex_sup_of {x`1, y`1}, S ∧ ex_sup_of {x`2, y`2}, T`. -/
theorem th12 {S T : RelStr.{u}}
    (hSa : ORDERS_2.isAntisymmetric S) (hTa : ORDERS_2.isAntisymmetric T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    YELLOW_0.exSupOf (TARSKI.upair x y) (prodRelStr S T) ↔
      YELLOW_0.exSupOf (TARSKI.upair (XTUPLE_0.fst x) (XTUPLE_0.fst y)) S ∧
      YELLOW_0.exSupOf (TARSKI.upair (XTUPLE_0.snd x) (XTUPLE_0.snd y)) T := by
  have hsub : TARSKI.upair x y ⊆ (prodRelStr S T).carrier := fun p hp => by
    rcases (TARSKI.def2 x y p).mp hp with rfl | rfl; exact hx; exact hy
  have hp1 : XTUPLE_0.proj1 (TARSKI.upair x y) = TARSKI.upair (XTUPLE_0.fst x) (XTUPLE_0.fst y) := by
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
    obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]
    apply TARSKI.th1; intro u; rw [XTUPLE_0.def4, TARSKI.def2]
    constructor
    · rintro ⟨v, hv⟩; rcases (TARSKI.def2 _ _ _).mp hv with h | h
      · exact Or.inl (XTUPLE_0.th1 h).1
      · exact Or.inr (XTUPLE_0.th1 h).1
    · rintro (rfl | rfl)
      · exact ⟨b, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨d, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
  have hp2 : XTUPLE_0.proj2 (TARSKI.upair x y) = TARSKI.upair (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
    obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
    apply TARSKI.th1; intro v; rw [XTUPLE_0.def5, TARSKI.def2]
    constructor
    · rintro ⟨u, hu⟩; rcases (TARSKI.def2 _ _ _).mp hu with h | h
      · exact Or.inl (XTUPLE_0.th1 h).2
      · exact Or.inr (XTUPLE_0.th1 h).2
    · rintro (rfl | rfl)
      · exact ⟨a, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨c, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
  rw [← hp1, ← hp2]
  exact (YELLOW_3.th41 hSa hTa hsub).symm

/-- `YELLOW10:15` (`Th15`) — `[x1 "/\" y1, x2 "/\" y2] = [x1, x2] "/\" [y1, y2]`. -/
theorem th15 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTI : LATTICE3.withInfima T) (hTa : ORDERS_2.isAntisymmetric T)
    {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ S.carrier) (hy1 : y1 ∈ S.carrier) (hx2 : x2 ∈ T.carrier) (hy2 : y2 ∈ T.carrier) :
    TARSKI.pair (LATTICE3.posetMeet S x1 y1) (LATTICE3.posetMeet T x2 y2) =
      LATTICE3.posetMeet (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) := by
  have hPI : LATTICE3.withInfima (prodRelStr S T) := YELLOW_3.prodRelStr_withInfima hSI hTI
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  have hm1 := LATTICE3.posetMeet_spec hSI hx1 hy1
  have hm2 := LATTICE3.posetMeet_spec hTI hx2 hy2
  have hmP := LATTICE3.posetMeet_spec hPI (ZFMISC_1.th87.mpr ⟨hx1, hx2⟩) (ZFMISC_1.th87.mpr ⟨hy1, hy2⟩)
  have hpair : TARSKI.pair (LATTICE3.posetMeet S x1 y1) (LATTICE3.posetMeet T x2 y2) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨hm1.1, hm2.1⟩
  have hle1 : ORDERS_2.le (prodRelStr S T)
      (TARSKI.pair (LATTICE3.posetMeet S x1 y1) (LATTICE3.posetMeet T x2 y2))
      (LATTICE3.posetMeet (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2)) :=
    hmP.2.2.2 _ hpair (YELLOW_3.th11.mp ⟨hm1.2.1, hm2.2.1⟩) (YELLOW_3.th11.mp ⟨hm1.2.2.1, hm2.2.2.1⟩)
  obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp hmP.1
  have hle2 : ORDERS_2.le (prodRelStr S T)
      (LATTICE3.posetMeet (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2))
      (TARSKI.pair (LATTICE3.posetMeet S x1 y1) (LATTICE3.posetMeet T x2 y2)) := by
    rw [heq]
    have hx := YELLOW_3.th11.mpr (heq ▸ hmP.2.1)
    have hy := YELLOW_3.th11.mpr (heq ▸ hmP.2.2.1)
    exact YELLOW_3.th11.mp ⟨hm1.2.2.2 a ha hx.1 hy.1, hm2.2.2.2 b hb hx.2 hy.2⟩
  exact hPa _ _ hpair hmP.1 hle1 hle2

/-- `YELLOW10:16` (`Th16`) — `[x1 "\/" y1, x2 "\/" y2] = [x1, x2] "\/" [y1, y2]`. -/
theorem th16 {S T : RelStr.{u}}
    (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ S.carrier) (hy1 : y1 ∈ S.carrier) (hx2 : x2 ∈ T.carrier) (hy2 : y2 ∈ T.carrier) :
    TARSKI.pair (LATTICE3.posetJoin S x1 y1) (LATTICE3.posetJoin T x2 y2) =
      LATTICE3.posetJoin (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) := by
  have hPS : LATTICE3.withSuprema (prodRelStr S T) := YELLOW_3.prodRelStr_withSuprema hSS hTS
  have hPa : ORDERS_2.isAntisymmetric (prodRelStr S T) := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  have hj1 := LATTICE3.posetJoin_spec hSS hx1 hy1
  have hj2 := LATTICE3.posetJoin_spec hTS hx2 hy2
  have hjP := LATTICE3.posetJoin_spec hPS (ZFMISC_1.th87.mpr ⟨hx1, hx2⟩) (ZFMISC_1.th87.mpr ⟨hy1, hy2⟩)
  have hpair : TARSKI.pair (LATTICE3.posetJoin S x1 y1) (LATTICE3.posetJoin T x2 y2) ∈ (prodRelStr S T).carrier :=
    ZFMISC_1.th87.mpr ⟨hj1.1, hj2.1⟩
  have hle1 : ORDERS_2.le (prodRelStr S T)
      (LATTICE3.posetJoin (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2))
      (TARSKI.pair (LATTICE3.posetJoin S x1 y1) (LATTICE3.posetJoin T x2 y2)) :=
    hjP.2.2.2 _ hpair (YELLOW_3.th11.mp ⟨hj1.2.1, hj2.2.1⟩) (YELLOW_3.th11.mp ⟨hj1.2.2.1, hj2.2.2.1⟩)
  obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 S.carrier T.carrier _).mp hjP.1
  have hle2 : ORDERS_2.le (prodRelStr S T)
      (TARSKI.pair (LATTICE3.posetJoin S x1 y1) (LATTICE3.posetJoin T x2 y2))
      (LATTICE3.posetJoin (prodRelStr S T) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2)) := by
    rw [heq]
    have hx := YELLOW_3.th11.mpr (heq ▸ hjP.2.1)
    have hy := YELLOW_3.th11.mpr (heq ▸ hjP.2.2.1)
    exact YELLOW_3.th11.mp ⟨hj1.2.2.2 a ha hx.1 hy.1, hj2.2.2.2 b hb hx.2 hy.2⟩
  exact hPa _ _ hpair hjP.1 hle2 hle1

/-- `YELLOW10:13` (`Th13`) — `(x "/\" y)`1 = x`1 "/\" y`1 ∧ (x "/\" y)`2 = x`2 "/\" y`2`. -/
theorem th13 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTI : LATTICE3.withInfima T) (hTa : ORDERS_2.isAntisymmetric T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.fst (LATTICE3.posetMeet (prodRelStr S T) x y) = LATTICE3.posetMeet S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
    XTUPLE_0.snd (LATTICE3.posetMeet (prodRelStr S T) x y) = LATTICE3.posetMeet T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [← th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨rfl, rfl⟩

/-- `YELLOW10:14` (`Th14`) — `(x "\/" y)`1 = x`1 "\/" y`1 ∧ (x "\/" y)`2 = x`2 "\/" y`2`. -/
theorem th14 {S T : RelStr.{u}}
    (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.fst (LATTICE3.posetJoin (prodRelStr S T) x y) = LATTICE3.posetJoin S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
    XTUPLE_0.snd (LATTICE3.posetJoin (prodRelStr S T) x y) = LATTICE3.posetJoin T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [← th16 hSS hSa hTS hTa hx1 hy1 hx2 hy2, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨rfl, rfl⟩

/-- Redefinition: `is_a_complement_of` is symmetric. -/
theorem isComplementOf_symm {S : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    {x y : TarskiSet.{u}} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier)
    (h : WAYBEL_1.isComplementOf S y x) :
    WAYBEL_1.isComplementOf S x y := by
  have hjc : LATTICE3.posetJoin S y x = LATTICE3.posetJoin S x y := by
    have h1 := LATTICE3.posetJoin_spec hSS hy hx
    have h2 := LATTICE3.posetJoin_spec hSS hx hy
    exact hSa _ _ h1.1 h2.1 (h1.2.2.2 _ h2.1 h2.2.2.1 h2.2.1) (h2.2.2.2 _ h1.1 h1.2.2.1 h1.2.1)
  have hmc : LATTICE3.posetMeet S y x = LATTICE3.posetMeet S x y := by
    have h1 := LATTICE3.posetMeet_spec hSI hy hx
    have h2 := LATTICE3.posetMeet_spec hSI hx hy
    exact hSa _ _ h1.1 h2.1 (h2.2.2.2 _ h1.1 h1.2.2.1 h1.2.1) (h1.2.2.2 _ h2.1 h2.2.2.1 h2.2.1)
  exact ⟨hjc.trans h.1, hmc.trans h.2⟩

/-- `YELLOW10:17` (`Th17`) — `x is_a_complement_of y ↔ x`1 is_a_complement_of y`1 ∧ x`2 is_a_complement_of y`2`. -/
theorem th17 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hSlb : YELLOW_0.isLowerBounded S) (hSub : YELLOW_0.isUpperBounded S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTlb : YELLOW_0.isLowerBounded T) (hTub : YELLOW_0.isUpperBounded T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    WAYBEL_1.isComplementOf (prodRelStr S T) x y ↔
      WAYBEL_1.isComplementOf S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
      WAYBEL_1.isComplementOf T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  unfold WAYBEL_1.isComplementOf
  rw [← th16 hSS hSa hTS hTa hy1 hx1 hy2 hx2, ← th15 hSI hSa hTI hTa hy1 hx1 hy2 hx2,
      th3 hSa hTa hSub hTub, th4 hSa hTa hSlb hTlb]
  constructor
  · rintro ⟨hj, hm⟩
    exact ⟨⟨(XTUPLE_0.th1 hj).1, (XTUPLE_0.th1 hm).1⟩, ⟨(XTUPLE_0.th1 hj).2, (XTUPLE_0.th1 hm).2⟩⟩
  · rintro ⟨⟨hj1, hm1⟩, ⟨hj2, hm2⟩⟩
    exact ⟨by rw [hj1, hj2], by rw [hm1, hm2]⟩

/-- `YELLOW10:18` (`Th18`) — `[a, b] ≪ [c, d] → a ≪ c ∧ b ≪ d`. -/
theorem th18 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {a c b d : TarskiSet.{u}}
    (_ha : a ∈ S.carrier) (hc : c ∈ S.carrier) (_hb : b ∈ T.carrier) (hd : d ∈ T.carrier)
    (hwb : WAYBEL_3.isWayBelow (prodRelStr S T) (TARSKI.pair a b) (TARSKI.pair c d)) :
    WAYBEL_3.isWayBelow S a c ∧ WAYBEL_3.isWayBelow T b d := by
  constructor
  · intro D hDS hDne hDdir hcle
    let P := ZFMISC_1.product D (TARSKI.singleton d)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, ((TARSKI.def1 d v).mp hv) ▸ hd⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨u, hu⟩ := XBOOLE_0.th7 hDne
      intro h0; have hm : TARSKI.pair u d ∈ P := ZFMISC_1.th87.mpr ⟨hu, (TARSKI.def1 d d).mpr rfl⟩
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P := by
      intro p1 p2 _ _ hp1 hp2
      obtain ⟨u1, v1, hu1, hv1, rfl⟩ := (ZFMISC_1.def2 D _ p1).mp hp1
      obtain ⟨u2, v2, hu2, hv2, rfl⟩ := (ZFMISC_1.def2 D _ p2).mp hp2
      rw [(TARSKI.def1 d v1).mp hv1, (TARSKI.def1 d v2).mp hv2]
      obtain ⟨u3, hu3S, hu3D, hu13, hu23⟩ := hDdir u1 u2 (hDS u1 hu1) (hDS u2 hu2) hu1 hu2
      exact ⟨TARSKI.pair u3 d, ZFMISC_1.th87.mpr ⟨hu3S, hd⟩, ZFMISC_1.th87.mpr ⟨hu3D, (TARSKI.def1 d d).mpr rfl⟩,
        YELLOW_3.th11.mp ⟨hu13, hTr d hd⟩, YELLOW_3.th11.mp ⟨hu23, hTr d hd⟩⟩
    have hproj1 : XTUPLE_0.proj1 P = D := by
      apply TARSKI.th1; intro u; rw [XTUPLE_0.def4]
      exact ⟨fun ⟨v, hv⟩ => (ZFMISC_1.th87.mp hv).1, fun hu => ⟨d, ZFMISC_1.th87.mpr ⟨hu, (TARSKI.def1 d d).mpr rfl⟩⟩⟩
    have hproj2 : XTUPLE_0.proj2 P = TARSKI.singleton d := by
      apply TARSKI.th1; intro v; rw [XTUPLE_0.def5]
      obtain ⟨u0, hu0⟩ := XBOOLE_0.th7 hDne
      exact ⟨fun ⟨u, hu⟩ => (ZFMISC_1.th87.mp hu).2, fun hv => ⟨u0, ZFMISC_1.th87.mpr ⟨hu0, hv⟩⟩⟩
    have hexD := (WAYBEL_0.th75 hSr hSa).mp hSup D hDS hDne hDdir
    have hexS : YELLOW_0.exSupOf (TARSKI.singleton d) T := (YELLOW_0.th38 hTr hTa hd).1
    have hexP : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp ⟨hproj1 ▸ hexD, hproj2 ▸ hexS⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair (YELLOW_0.sup D S) d := by
      rw [th5 hSa hTa hPsub hexP, hproj1, hproj2, (YELLOW_0.th39 hTr hTa hd).1]
    have hcd_le : ORDERS_2.le (prodRelStr S T) (TARSKI.pair c d) (YELLOW_0.sup P (prodRelStr S T)) := by
      rw [hsupP]; exact YELLOW_3.th11.mp ⟨hcle, hTr d hd⟩
    obtain ⟨p, _, hpP, habp⟩ := hwb P hPsub hPne hPdir hcd_le
    obtain ⟨u, v, huD, _, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hpP
    exact ⟨u, hDS u huD, huD, (YELLOW_3.th11.mpr habp).1⟩
  · intro D hDT hDne hDdir hdle
    let P := ZFMISC_1.product (TARSKI.singleton c) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨((TARSKI.def1 c u).mp hu) ▸ hc, hDT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨v, hv⟩ := XBOOLE_0.th7 hDne
      intro h0; have hm : TARSKI.pair c v ∈ P := ZFMISC_1.th87.mpr ⟨(TARSKI.def1 c c).mpr rfl, hv⟩
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P := by
      intro p1 p2 _ _ hp1 hp2
      obtain ⟨u1, v1, hu1, hv1, rfl⟩ := (ZFMISC_1.def2 _ D p1).mp hp1
      obtain ⟨u2, v2, hu2, hv2, rfl⟩ := (ZFMISC_1.def2 _ D p2).mp hp2
      rw [(TARSKI.def1 c u1).mp hu1, (TARSKI.def1 c u2).mp hu2]
      obtain ⟨v3, hv3T, hv3D, hv13, hv23⟩ := hDdir v1 v2 (hDT v1 hv1) (hDT v2 hv2) hv1 hv2
      exact ⟨TARSKI.pair c v3, ZFMISC_1.th87.mpr ⟨hc, hv3T⟩, ZFMISC_1.th87.mpr ⟨(TARSKI.def1 c c).mpr rfl, hv3D⟩,
        YELLOW_3.th11.mp ⟨hSr c hc, hv13⟩, YELLOW_3.th11.mp ⟨hSr c hc, hv23⟩⟩
    have hproj1 : XTUPLE_0.proj1 P = TARSKI.singleton c := by
      apply TARSKI.th1; intro u; rw [XTUPLE_0.def4]
      obtain ⟨v0, hv0⟩ := XBOOLE_0.th7 hDne
      exact ⟨fun ⟨v, hv⟩ => (ZFMISC_1.th87.mp hv).1, fun hu => ⟨v0, ZFMISC_1.th87.mpr ⟨hu, hv0⟩⟩⟩
    have hproj2 : XTUPLE_0.proj2 P = D := by
      apply TARSKI.th1; intro v; rw [XTUPLE_0.def5]
      exact ⟨fun ⟨u, hu⟩ => (ZFMISC_1.th87.mp hu).2, fun hv => ⟨c, ZFMISC_1.th87.mpr ⟨(TARSKI.def1 c c).mpr rfl, hv⟩⟩⟩
    have hexD := (WAYBEL_0.th75 hTr hTa).mp hTup D hDT hDne hDdir
    have hexS : YELLOW_0.exSupOf (TARSKI.singleton c) S := (YELLOW_0.th38 hSr hSa hc).1
    have hexP : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp ⟨hproj1 ▸ hexS, hproj2 ▸ hexD⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair c (YELLOW_0.sup D T) := by
      rw [th5 hSa hTa hPsub hexP, hproj1, hproj2, (YELLOW_0.th39 hSr hSa hc).1]
    have hcd_le : ORDERS_2.le (prodRelStr S T) (TARSKI.pair c d) (YELLOW_0.sup P (prodRelStr S T)) := by
      rw [hsupP]; exact YELLOW_3.th11.mp ⟨hSr c hc, hdle⟩
    obtain ⟨p, _, hpP, habp⟩ := hwb P hPsub hPne hPdir hcd_le
    obtain ⟨u, v, _, hvD, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hpP
    exact ⟨v, hDT v hvD, hvD, (YELLOW_3.th11.mpr habp).2⟩

/-- `YELLOW10:19` (`Th19`) — `[a, b] ≪ [c, d] ↔ a ≪ c ∧ b ≪ d`. -/
theorem th19 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {a c b d : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hc : c ∈ S.carrier) (hb : b ∈ T.carrier) (hd : d ∈ T.carrier) :
    WAYBEL_3.isWayBelow (prodRelStr S T) (TARSKI.pair a b) (TARSKI.pair c d) ↔
      WAYBEL_3.isWayBelow S a c ∧ WAYBEL_3.isWayBelow T b d := by
  constructor
  · exact th18 hSP.1 hSP.2.2 hSup hTP.1 hTP.2.2 hTup ha hc hb hd
  · rintro ⟨hac, hbd⟩ D hDP hDne hDdir hcd
    have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
      obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu
      exact (ZFMISC_1.th87.mp (hDP _ hv)).1
    have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
      obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv
      exact (ZFMISC_1.th87.mp (hDP _ hu)).2
    have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
    have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
    have hex1 := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ hp1sub hp1ne hp1dir
    have hex2 := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ hp2sub hp2ne hp2dir
    have hexP := (YELLOW_3.th41 hSP.2.2 hTP.2.2 hDP).mp ⟨hex1, hex2⟩
    rw [th5 hSP.2.2 hTP.2.2 hDP hexP] at hcd
    have ⟨hc1, hd2⟩ := YELLOW_3.th11.mpr hcd
    obtain ⟨u1, _, hu1, hau1⟩ := hac _ hp1sub hp1ne hp1dir hc1
    obtain ⟨v2, _, hv2, hbv2⟩ := hbd _ hp2sub hp2ne hp2dir hd2
    obtain ⟨v1, hp1⟩ := (XTUPLE_0.def4 D u1).mp hu1
    obtain ⟨u2, hp2⟩ := (XTUPLE_0.def5 D v2).mp hv2
    obtain ⟨p, hpP, hpD, hp1p, hp2p⟩ := hDdir _ _ (hDP _ hp1) (hDP _ hp2) hp1 hp2
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    have hu1S := (ZFMISC_1.th87.mp (hDP _ hp1)).1
    have hv2T := (ZFMISC_1.th87.mp (hDP _ hp2)).2
    exact ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨huS, hvT⟩, hpD,
      YELLOW_3.th11.mp ⟨hSP.2.1 a u1 u ha hu1S huS hau1 (YELLOW_3.th11.mpr hp1p).1,
                        hTP.2.1 b v2 v hb hv2T hvT hbv2 (YELLOW_3.th11.mpr hp2p).2⟩⟩

/-- `YELLOW10:20` (`Th20`) — `x ≪ y → x`1 ≪ y`1 ∧ x`2 ≪ y`2`. -/
theorem th20 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier)
    (hwb : WAYBEL_3.isWayBelow (prodRelStr S T) x y) :
    WAYBEL_3.isWayBelow S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
    WAYBEL_3.isWayBelow T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th18 hSr hSa hSup hTr hTa hTup ha hc hb hd hwb

/-- `YELLOW10:21` (`Th21`) — `x ≪ y ↔ x`1 ≪ y`1 ∧ x`2 ≪ y`2`. -/
theorem th21 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S T).carrier) (hy : y ∈ (prodRelStr S T).carrier) :
    WAYBEL_3.isWayBelow (prodRelStr S T) x y ↔
      WAYBEL_3.isWayBelow S (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
      WAYBEL_3.isWayBelow T (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hy
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th19 hSP hSup hTP hTup ha hc hb hd

/-- `YELLOW10:22` (`Th22`) — `x` compact in `[:S, T:]` implies `x`1` and `x`2` are compact. -/
theorem th22 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier)
    (hc : WAYBEL_3.isCompact (prodRelStr S T) x) :
    WAYBEL_3.isCompact S (XTUPLE_0.fst x) ∧ WAYBEL_3.isCompact T (XTUPLE_0.snd x) :=
  th20 hSr hSa hSup hTr hTa hTup hx hx hc

/-- `YELLOW10:23` (`Th23`) — `x`1` and `x`2` compact implies `x` compact in `[:S, T:]`. -/
theorem th23 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier)
    (hc1 : WAYBEL_3.isCompact S (XTUPLE_0.fst x)) (hc2 : WAYBEL_3.isCompact T (XTUPLE_0.snd x)) :
    WAYBEL_3.isCompact (prodRelStr S T) x :=
  (th21 hSP hSup hTP hTup hx hx).mpr ⟨hc1, hc2⟩

/-- `YELLOW10:24` (`Th24`) — `proj1 (X "/\" Y) = proj1 X "/\" proj1 Y ∧ proj2 (X "/\" Y) = proj2 X "/\" proj2 Y`. -/
theorem th24 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTI : LATTICE3.withInfima T) (hTa : ORDERS_2.isAntisymmetric T)
    {X Y : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) (hY : Y ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (YELLOW_4.subsetMeet (prodRelStr S T) X Y) =
      YELLOW_4.subsetMeet S (XTUPLE_0.proj1 X) (XTUPLE_0.proj1 Y) ∧
    XTUPLE_0.proj2 (YELLOW_4.subsetMeet (prodRelStr S T) X Y) =
      YELLOW_4.subsetMeet T (XTUPLE_0.proj2 X) (XTUPLE_0.proj2 Y) := by
  constructor
  · apply TARSKI.th1; intro u
    rw [XTUPLE_0.def4]; unfold YELLOW_4.subsetMeet; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨huvP, x, y, hxP, hyP, hxX, hyY, heq⟩ := (AXIOMS.sep_iff _ _ _).mp hv
      obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
      obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
      rw [← th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2] at heq
      exact ⟨(ZFMISC_1.th87.mp huvP).1, x1, y1, hx1, hy1,
        (XTUPLE_0.def4 X x1).mpr ⟨x2, hxX⟩, (XTUPLE_0.def4 Y y1).mpr ⟨y2, hyY⟩, (XTUPLE_0.th1 heq).1⟩
    · rintro ⟨huS, x1, y1, hx1, hy1, hx1p, hy1p, rfl⟩
      obtain ⟨x2, hxX⟩ := (XTUPLE_0.def4 X x1).mp hx1p
      obtain ⟨y2, hyY⟩ := (XTUPLE_0.def4 Y y1).mp hy1p
      have hx2 := (ZFMISC_1.th87.mp (hX _ hxX)).2
      have hy2 := (ZFMISC_1.th87.mp (hY _ hyY)).2
      refine ⟨LATTICE3.posetMeet T x2 y2, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, TARSKI.pair x1 x2, TARSKI.pair y1 y2,
        hX _ hxX, hY _ hyY, hxX, hyY, th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2⟩⟩
      exact ZFMISC_1.th87.mpr ⟨huS, (LATTICE3.posetMeet_spec hTI hx2 hy2).1⟩
  · apply TARSKI.th1; intro v
    rw [XTUPLE_0.def5]; unfold YELLOW_4.subsetMeet; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨huvP, x, y, hxP, hyP, hxX, hyY, heq⟩ := (AXIOMS.sep_iff _ _ _).mp hu
      obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
      obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
      rw [← th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2] at heq
      exact ⟨(ZFMISC_1.th87.mp huvP).2, x2, y2, hx2, hy2,
        (XTUPLE_0.def5 X x2).mpr ⟨x1, hxX⟩, (XTUPLE_0.def5 Y y2).mpr ⟨y1, hyY⟩, (XTUPLE_0.th1 heq).2⟩
    · rintro ⟨hvT, x2, y2, hx2, hy2, hx2p, hy2p, rfl⟩
      obtain ⟨x1, hxX⟩ := (XTUPLE_0.def5 X x2).mp hx2p
      obtain ⟨y1, hyY⟩ := (XTUPLE_0.def5 Y y2).mp hy2p
      have hx1 := (ZFMISC_1.th87.mp (hX _ hxX)).1
      have hy1 := (ZFMISC_1.th87.mp (hY _ hyY)).1
      refine ⟨LATTICE3.posetMeet S x1 y1, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, TARSKI.pair x1 x2, TARSKI.pair y1 y2,
        hX _ hxX, hY _ hyY, hxX, hyY, th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2⟩⟩
      exact ZFMISC_1.th87.mpr ⟨(LATTICE3.posetMeet_spec hSI hx1 hy1).1, hvT⟩

/-- `YELLOW10:25` — `proj1 (X "\/" Y) = proj1 X "\/" proj1 Y ∧ proj2 (X "\/" Y) = proj2 X "\/" proj2 Y`. -/
theorem th25 {S T : RelStr.{u}}
    (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    {X Y : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) (hY : Y ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (YELLOW_4.subsetJoin (prodRelStr S T) X Y) =
      YELLOW_4.subsetJoin S (XTUPLE_0.proj1 X) (XTUPLE_0.proj1 Y) ∧
    XTUPLE_0.proj2 (YELLOW_4.subsetJoin (prodRelStr S T) X Y) =
      YELLOW_4.subsetJoin T (XTUPLE_0.proj2 X) (XTUPLE_0.proj2 Y) := by
  constructor
  · apply TARSKI.th1; intro u
    rw [XTUPLE_0.def4]; unfold YELLOW_4.subsetJoin; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨huvP, x, y, hxP, hyP, hxX, hyY, heq⟩ := (AXIOMS.sep_iff _ _ _).mp hv
      obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
      obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
      rw [← th16 hSS hSa hTS hTa hx1 hy1 hx2 hy2] at heq
      exact ⟨(ZFMISC_1.th87.mp huvP).1, x1, y1, hx1, hy1,
        (XTUPLE_0.def4 X x1).mpr ⟨x2, hxX⟩, (XTUPLE_0.def4 Y y1).mpr ⟨y2, hyY⟩, (XTUPLE_0.th1 heq).1⟩
    · rintro ⟨huS, x1, y1, hx1, hy1, hx1p, hy1p, rfl⟩
      obtain ⟨x2, hxX⟩ := (XTUPLE_0.def4 X x1).mp hx1p
      obtain ⟨y2, hyY⟩ := (XTUPLE_0.def4 Y y1).mp hy1p
      have hx2 := (ZFMISC_1.th87.mp (hX _ hxX)).2
      have hy2 := (ZFMISC_1.th87.mp (hY _ hyY)).2
      refine ⟨LATTICE3.posetJoin T x2 y2, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, TARSKI.pair x1 x2, TARSKI.pair y1 y2,
        hX _ hxX, hY _ hyY, hxX, hyY, th16 hSS hSa hTS hTa hx1 hy1 hx2 hy2⟩⟩
      exact ZFMISC_1.th87.mpr ⟨huS, (LATTICE3.posetJoin_spec hTS hx2 hy2).1⟩
  · apply TARSKI.th1; intro v
    rw [XTUPLE_0.def5]; unfold YELLOW_4.subsetJoin; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨huvP, x, y, hxP, hyP, hxX, hyY, heq⟩ := (AXIOMS.sep_iff _ _ _).mp hu
      obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
      obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
      rw [← th16 hSS hSa hTS hTa hx1 hy1 hx2 hy2] at heq
      exact ⟨(ZFMISC_1.th87.mp huvP).2, x2, y2, hx2, hy2,
        (XTUPLE_0.def5 X x2).mpr ⟨x1, hxX⟩, (XTUPLE_0.def5 Y y2).mpr ⟨y1, hyY⟩, (XTUPLE_0.th1 heq).2⟩
    · rintro ⟨hvT, x2, y2, hx2, hy2, hx2p, hy2p, rfl⟩
      obtain ⟨x1, hxX⟩ := (XTUPLE_0.def5 X x2).mp hx2p
      obtain ⟨y1, hyY⟩ := (XTUPLE_0.def5 Y y2).mp hy2p
      have hx1 := (ZFMISC_1.th87.mp (hX _ hxX)).1
      have hy1 := (ZFMISC_1.th87.mp (hY _ hyY)).1
      refine ⟨LATTICE3.posetJoin S x1 y1, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, TARSKI.pair x1 x2, TARSKI.pair y1 y2,
        hX _ hxX, hY _ hyY, hxX, hyY, th16 hSS hSa hTS hTa hx1 hy1 hx2 hy2⟩⟩
      exact ZFMISC_1.th87.mpr ⟨(LATTICE3.posetJoin_spec hSS hx1 hy1).1, hvT⟩


private theorem not_mem_empty (x : TarskiSet.{u}) (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem proj1_product {A B : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u})) :
    XTUPLE_0.proj1 (ZFMISC_1.product A B) = A := by
  apply TARSKI.th1; intro u; rw [XTUPLE_0.def4]
  constructor
  · rintro ⟨v, hv⟩; exact (ZFMISC_1.th87.mp hv).1
  · intro hu; obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB; exact ⟨b, ZFMISC_1.th87.mpr ⟨hu, hb⟩⟩

private theorem proj2_product {A B : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) :
    XTUPLE_0.proj2 (ZFMISC_1.product A B) = B := by
  apply TARSKI.th1; intro v; rw [XTUPLE_0.def5]
  constructor
  · rintro ⟨u, hu⟩; exact (ZFMISC_1.th87.mp hu).2
  · intro hv; obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA; exact ⟨a, ZFMISC_1.th87.mpr ⟨ha, hv⟩⟩

/-! ## Subsets of Products of Relational Structures (Th26–Th61) -/

/-- `YELLOW10:26` — `downarrow X ⊆ [:downarrow (proj1 X), downarrow (proj2 X):]`. -/
theorem th26 {S T : RelStr.{u}} {X : TarskiSet.{u}} (_hX : X ⊆ (prodRelStr S T).carrier) :
    WAYBEL_0.downarrow (prodRelStr S T) X ⊆
      ZFMISC_1.product (WAYBEL_0.downarrow S (XTUPLE_0.proj1 X))
                       (WAYBEL_0.downarrow T (XTUPLE_0.proj2 X)) := by
  intro p hp
  have hpP := WAYBEL_0.downarrow_sub (prodRelStr S T) X p hp
  obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
  obtain ⟨y, hyP, hle, hyX⟩ := (WAYBEL_0.def15 hpP).mp hp
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
  have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hle
  exact ZFMISC_1.th87.mpr
    ⟨(WAYBEL_0.def15 hu).mpr ⟨y1, hy1, h1, (XTUPLE_0.def4 X y1).mpr ⟨y2, hyX⟩⟩,
     (WAYBEL_0.def15 hv).mpr ⟨y2, hy2, h2, (XTUPLE_0.def5 X y2).mpr ⟨y1, hyX⟩⟩⟩

/-- `YELLOW10:27` — `[:downarrow X, downarrow Y:] = downarrow [:X, Y:]`. -/
theorem th27 {S T : RelStr.{u}} {X Y : TarskiSet.{u}}
    (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier) :
    ZFMISC_1.product (WAYBEL_0.downarrow S X) (WAYBEL_0.downarrow T Y) =
      WAYBEL_0.downarrow (prodRelStr S T) (ZFMISC_1.product X Y) := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have huS := WAYBEL_0.downarrow_sub S X u hu
    have hvT := WAYBEL_0.downarrow_sub T Y v hv
    obtain ⟨x, hxS, hux, hxX⟩ := (WAYBEL_0.def15 huS).mp hu
    obtain ⟨y, hyT, hvy, hyY⟩ := (WAYBEL_0.def15 hvT).mp hv
    exact (WAYBEL_0.def15 (ZFMISC_1.th87.mpr ⟨huS, hvT⟩)).mpr
      ⟨TARSKI.pair x y, ZFMISC_1.th87.mpr ⟨hxS, hyT⟩, YELLOW_3.th11.mp ⟨hux, hvy⟩,
       ZFMISC_1.th87.mpr ⟨hxX, hyY⟩⟩
  · intro hp
    have hpP := WAYBEL_0.downarrow_sub (prodRelStr S T) _ p hp
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    obtain ⟨q, hqP, hle, hqXY⟩ := (WAYBEL_0.def15 hpP).mp hp
    obtain ⟨x, y, hxX, hyY, rfl⟩ := (ZFMISC_1.def2 X Y q).mp hqXY
    have ⟨hxS, hyT⟩ := ZFMISC_1.th87.mp hqP
    have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hle
    exact ZFMISC_1.th87.mpr
      ⟨(WAYBEL_0.def15 huS).mpr ⟨x, hxS, h1, hxX⟩,
       (WAYBEL_0.def15 hvT).mpr ⟨y, hyT, h2, hyY⟩⟩

/-- `YELLOW10:28` (`Th28`) — `proj1 (downarrow X) ⊆ downarrow (proj1 X) ∧ proj2 (downarrow X) ⊆ downarrow (proj2 X)`. -/
theorem th28 {S T : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.downarrow (prodRelStr S T) X) ⊆ WAYBEL_0.downarrow S (XTUPLE_0.proj1 X) ∧
    XTUPLE_0.proj2 (WAYBEL_0.downarrow (prodRelStr S T) X) ⊆ WAYBEL_0.downarrow T (XTUPLE_0.proj2 X) := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu
    exact (ZFMISC_1.th87.mp (th26 hX _ hv)).1
  · intro v hv
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv
    exact (ZFMISC_1.th87.mp (th26 hX _ hu)).2

/-- `YELLOW10:29` — for reflexive `T`, `proj1 (downarrow X) = downarrow (proj1 X)`. -/
theorem th29 {S T : RelStr.{u}} (hTr : ORDERS_2.isReflexive T)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.downarrow (prodRelStr S T) X) = WAYBEL_0.downarrow S (XTUPLE_0.proj1 X) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th28 hX).1, fun u hu => ?_⟩
  have huS := WAYBEL_0.downarrow_sub S _ u hu
  obtain ⟨x1, hx1S, hux1, hx1p⟩ := (WAYBEL_0.def15 huS).mp hu
  obtain ⟨x2, hxX⟩ := (XTUPLE_0.def4 X x1).mp hx1p
  have hx2T := (ZFMISC_1.th87.mp (hX _ hxX)).2
  exact (XTUPLE_0.def4 _ u).mpr ⟨x2, (WAYBEL_0.def15 (ZFMISC_1.th87.mpr ⟨huS, hx2T⟩)).mpr
    ⟨TARSKI.pair x1 x2, ZFMISC_1.th87.mpr ⟨hx1S, hx2T⟩, YELLOW_3.th11.mp ⟨hux1, hTr x2 hx2T⟩, hxX⟩⟩

/-- `YELLOW10:30` — for reflexive `S`, `proj2 (downarrow X) = downarrow (proj2 X)`. -/
theorem th30 {S T : RelStr.{u}} (hSr : ORDERS_2.isReflexive S)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_0.downarrow (prodRelStr S T) X) = WAYBEL_0.downarrow T (XTUPLE_0.proj2 X) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th28 hX).2, fun v hv => ?_⟩
  have hvT := WAYBEL_0.downarrow_sub T _ v hv
  obtain ⟨x2, hx2T, hvx2, hx2p⟩ := (WAYBEL_0.def15 hvT).mp hv
  obtain ⟨x1, hxX⟩ := (XTUPLE_0.def5 X x2).mp hx2p
  have hx1S := (ZFMISC_1.th87.mp (hX _ hxX)).1
  exact (XTUPLE_0.def5 _ v).mpr ⟨x1, (WAYBEL_0.def15 (ZFMISC_1.th87.mpr ⟨hx1S, hvT⟩)).mpr
    ⟨TARSKI.pair x1 x2, ZFMISC_1.th87.mpr ⟨hx1S, hx2T⟩, YELLOW_3.th11.mp ⟨hSr x1 hx1S, hvx2⟩, hxX⟩⟩

/-- `YELLOW10:31` — `uparrow X ⊆ [:uparrow (proj1 X), uparrow (proj2 X):]`. -/
theorem th31 {S T : RelStr.{u}} {X : TarskiSet.{u}} (_hX : X ⊆ (prodRelStr S T).carrier) :
    WAYBEL_0.uparrow (prodRelStr S T) X ⊆
      ZFMISC_1.product (WAYBEL_0.uparrow S (XTUPLE_0.proj1 X))
                       (WAYBEL_0.uparrow T (XTUPLE_0.proj2 X)) := by
  intro p hp
  have hpP := WAYBEL_0.uparrow_sub (prodRelStr S T) X p hp
  obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
  obtain ⟨y, hyP, hle, hyX⟩ := (WAYBEL_0.def16 hpP).mp hp
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
  have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hle
  exact ZFMISC_1.th87.mpr
    ⟨(WAYBEL_0.def16 hu).mpr ⟨y1, hy1, h1, (XTUPLE_0.def4 X y1).mpr ⟨y2, hyX⟩⟩,
     (WAYBEL_0.def16 hv).mpr ⟨y2, hy2, h2, (XTUPLE_0.def5 X y2).mpr ⟨y1, hyX⟩⟩⟩

/-- `YELLOW10:32` — `[:uparrow X, uparrow Y:] = uparrow [:X, Y:]`. -/
theorem th32 {S T : RelStr.{u}} {X Y : TarskiSet.{u}}
    (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier) :
    ZFMISC_1.product (WAYBEL_0.uparrow S X) (WAYBEL_0.uparrow T Y) =
      WAYBEL_0.uparrow (prodRelStr S T) (ZFMISC_1.product X Y) := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have huS := WAYBEL_0.uparrow_sub S X u hu
    have hvT := WAYBEL_0.uparrow_sub T Y v hv
    obtain ⟨x, hxS, hxu, hxX⟩ := (WAYBEL_0.def16 huS).mp hu
    obtain ⟨y, hyT, hyv, hyY⟩ := (WAYBEL_0.def16 hvT).mp hv
    exact (WAYBEL_0.def16 (ZFMISC_1.th87.mpr ⟨huS, hvT⟩)).mpr
      ⟨TARSKI.pair x y, ZFMISC_1.th87.mpr ⟨hxS, hyT⟩, YELLOW_3.th11.mp ⟨hxu, hyv⟩,
       ZFMISC_1.th87.mpr ⟨hxX, hyY⟩⟩
  · intro hp
    have hpP := WAYBEL_0.uparrow_sub (prodRelStr S T) _ p hp
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    obtain ⟨q, hqP, hle, hqXY⟩ := (WAYBEL_0.def16 hpP).mp hp
    obtain ⟨x, y, hxX, hyY, rfl⟩ := (ZFMISC_1.def2 X Y q).mp hqXY
    have ⟨hxS, hyT⟩ := ZFMISC_1.th87.mp hqP
    have ⟨h1, h2⟩ := YELLOW_3.th11.mpr hle
    exact ZFMISC_1.th87.mpr
      ⟨(WAYBEL_0.def16 huS).mpr ⟨x, hxS, h1, hxX⟩,
       (WAYBEL_0.def16 hvT).mpr ⟨y, hyT, h2, hyY⟩⟩

/-- `YELLOW10:33` (`Th33`) — `proj1 (uparrow X) ⊆ uparrow (proj1 X) ∧ proj2 (uparrow X) ⊆ uparrow (proj2 X)`. -/
theorem th33 {S T : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.uparrow (prodRelStr S T) X) ⊆ WAYBEL_0.uparrow S (XTUPLE_0.proj1 X) ∧
    XTUPLE_0.proj2 (WAYBEL_0.uparrow (prodRelStr S T) X) ⊆ WAYBEL_0.uparrow T (XTUPLE_0.proj2 X) := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu
    exact (ZFMISC_1.th87.mp (th31 hX _ hv)).1
  · intro v hv
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv
    exact (ZFMISC_1.th87.mp (th31 hX _ hu)).2

/-- `YELLOW10:34` — for reflexive `T`, `proj1 (uparrow X) = uparrow (proj1 X)`. -/
theorem th34 {S T : RelStr.{u}} (hTr : ORDERS_2.isReflexive T)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.uparrow (prodRelStr S T) X) = WAYBEL_0.uparrow S (XTUPLE_0.proj1 X) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th33 hX).1, fun u hu => ?_⟩
  have huS := WAYBEL_0.uparrow_sub S _ u hu
  obtain ⟨x1, hx1S, hx1u, hx1p⟩ := (WAYBEL_0.def16 huS).mp hu
  obtain ⟨x2, hxX⟩ := (XTUPLE_0.def4 X x1).mp hx1p
  have hx2T := (ZFMISC_1.th87.mp (hX _ hxX)).2
  exact (XTUPLE_0.def4 _ u).mpr ⟨x2, (WAYBEL_0.def16 (ZFMISC_1.th87.mpr ⟨huS, hx2T⟩)).mpr
    ⟨TARSKI.pair x1 x2, ZFMISC_1.th87.mpr ⟨hx1S, hx2T⟩, YELLOW_3.th11.mp ⟨hx1u, hTr x2 hx2T⟩, hxX⟩⟩

/-- `YELLOW10:35` — for reflexive `S`, `proj2 (uparrow X) = uparrow (proj2 X)`. -/
theorem th35 {S T : RelStr.{u}} (hSr : ORDERS_2.isReflexive S)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_0.uparrow (prodRelStr S T) X) = WAYBEL_0.uparrow T (XTUPLE_0.proj2 X) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th33 hX).2, fun v hv => ?_⟩
  have hvT := WAYBEL_0.uparrow_sub T _ v hv
  obtain ⟨x2, hx2T, hx2v, hx2p⟩ := (WAYBEL_0.def16 hvT).mp hv
  obtain ⟨x1, hxX⟩ := (XTUPLE_0.def5 X x2).mp hx2p
  have hx1S := (ZFMISC_1.th87.mp (hX _ hxX)).1
  exact (XTUPLE_0.def5 _ v).mpr ⟨x1, (WAYBEL_0.def16 (ZFMISC_1.th87.mpr ⟨hx1S, hvT⟩)).mpr
    ⟨TARSKI.pair x1 x2, ZFMISC_1.th87.mpr ⟨hx1S, hx2T⟩, YELLOW_3.th11.mp ⟨hSr x1 hx1S, hx2v⟩, hxX⟩⟩

/-- `YELLOW10:36` — `[:downarrow s, downarrow t:] = downarrow [s, t]`. -/
theorem th36 {S T : RelStr.{u}} {s t : TarskiSet.{u}} (hs : s ∈ S.carrier) (ht : t ∈ T.carrier) :
    ZFMISC_1.product (WAYBEL_0.downarrowPt S s) (WAYBEL_0.downarrowPt T t) =
      WAYBEL_0.downarrowPt (prodRelStr S T) (TARSKI.pair s t) := by
  unfold WAYBEL_0.downarrowPt
  rw [th27 (fun _ hx => (TARSKI.def1 s _).mp hx ▸ hs) (fun _ hx => (TARSKI.def1 t _).mp hx ▸ ht)]
  congr 1
  exact ZFMISC_1.th29

/-- `YELLOW10:37` (`Th37`) — `proj1 (downarrow x) ⊆ downarrow x`1 ∧ proj2 (downarrow x) ⊆ downarrow x`2`. -/
theorem th37 {S T : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.downarrowPt (prodRelStr S T) x) ⊆ WAYBEL_0.downarrowPt S (XTUPLE_0.fst x) ∧
    XTUPLE_0.proj2 (WAYBEL_0.downarrowPt (prodRelStr S T) x) ⊆ WAYBEL_0.downarrowPt T (XTUPLE_0.snd x) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ← th36 hs ht]
  constructor
  · intro u hu; obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu; exact (ZFMISC_1.th87.mp hv).1
  · intro v hv; obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv; exact (ZFMISC_1.th87.mp hu).2

/-- `YELLOW10:38` — for reflexive `T`, `proj1 (downarrow x) = downarrow x`1`. -/
theorem th38 {S T : RelStr.{u}} (hTr : ORDERS_2.isReflexive T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.downarrowPt (prodRelStr S T) x) = WAYBEL_0.downarrowPt S (XTUPLE_0.fst x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th37 hx).1, fun u hu => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair] at hu
  have htmem : t ∈ WAYBEL_0.downarrowPt T t := (WAYBEL_0.th17 ht ht).mpr (hTr t ht)
  exact (XTUPLE_0.def4 _ u).mpr ⟨t, (th36 hs ht) ▸ ZFMISC_1.th87.mpr ⟨hu, htmem⟩⟩

/-- `YELLOW10:39` — for reflexive `S`, `proj2 (downarrow x) = downarrow x`2`. -/
theorem th39 {S T : RelStr.{u}} (hSr : ORDERS_2.isReflexive S)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_0.downarrowPt (prodRelStr S T) x) = WAYBEL_0.downarrowPt T (XTUPLE_0.snd x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th37 hx).2, fun v hv => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.snd_pair] at hv
  have hsmem : s ∈ WAYBEL_0.downarrowPt S s := (WAYBEL_0.th17 hs hs).mpr (hSr s hs)
  exact (XTUPLE_0.def5 _ v).mpr ⟨s, (th36 hs ht) ▸ ZFMISC_1.th87.mpr ⟨hsmem, hv⟩⟩

/-- `YELLOW10:40` — `[:uparrow s, uparrow t:] = uparrow [s, t]`. -/
theorem th40 {S T : RelStr.{u}} {s t : TarskiSet.{u}} (hs : s ∈ S.carrier) (ht : t ∈ T.carrier) :
    ZFMISC_1.product (WAYBEL_0.uparrowPt S s) (WAYBEL_0.uparrowPt T t) =
      WAYBEL_0.uparrowPt (prodRelStr S T) (TARSKI.pair s t) := by
  unfold WAYBEL_0.uparrowPt
  rw [th32 (fun _ hx => (TARSKI.def1 s _).mp hx ▸ hs) (fun _ hx => (TARSKI.def1 t _).mp hx ▸ ht)]
  congr 1
  exact ZFMISC_1.th29

/-- `YELLOW10:41` (`Th41`) — `proj1 (uparrow x) ⊆ uparrow x`1 ∧ proj2 (uparrow x) ⊆ uparrow x`2`. -/
theorem th41 {S T : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.uparrowPt (prodRelStr S T) x) ⊆ WAYBEL_0.uparrowPt S (XTUPLE_0.fst x) ∧
    XTUPLE_0.proj2 (WAYBEL_0.uparrowPt (prodRelStr S T) x) ⊆ WAYBEL_0.uparrowPt T (XTUPLE_0.snd x) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ← th40 hs ht]
  constructor
  · intro u hu; obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu; exact (ZFMISC_1.th87.mp hv).1
  · intro v hv; obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv; exact (ZFMISC_1.th87.mp hu).2

/-- `YELLOW10:42` — for reflexive `T`, `proj1 (uparrow x) = uparrow x`1`. -/
theorem th42 {S T : RelStr.{u}} (hTr : ORDERS_2.isReflexive T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_0.uparrowPt (prodRelStr S T) x) = WAYBEL_0.uparrowPt S (XTUPLE_0.fst x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th41 hx).1, fun u hu => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair] at hu
  have htmem : t ∈ WAYBEL_0.uparrowPt T t := (WAYBEL_0.th18 ht ht).mpr (hTr t ht)
  exact (XTUPLE_0.def4 _ u).mpr ⟨t, (th40 hs ht) ▸ ZFMISC_1.th87.mpr ⟨hu, htmem⟩⟩

/-- `YELLOW10:43` — for reflexive `S`, `proj2 (uparrow x) = uparrow x`2`. -/
theorem th43 {S T : RelStr.{u}} (hSr : ORDERS_2.isReflexive S)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_0.uparrowPt (prodRelStr S T) x) = WAYBEL_0.uparrowPt T (XTUPLE_0.snd x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th41 hx).2, fun v hv => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.snd_pair] at hv
  have hsmem : s ∈ WAYBEL_0.uparrowPt S s := (WAYBEL_0.th18 hs hs).mpr (hSr s hs)
  exact (XTUPLE_0.def5 _ v).mpr ⟨s, (th40 hs ht) ▸ ZFMISC_1.th87.mpr ⟨hsmem, hv⟩⟩

/-- `YELLOW10:44` (`Th44`) — `[:waybelow s, waybelow t:] = waybelow [s, t]`. -/
theorem th44 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {s t : TarskiSet.{u}} (hs : s ∈ S.carrier) (ht : t ∈ T.carrier) :
    ZFMISC_1.product (WAYBEL_3.waybelow S s) (WAYBEL_3.waybelow T t) =
      WAYBEL_3.waybelow (prodRelStr S T) (TARSKI.pair s t) := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have huS := WAYBEL_3.waybelow_sub S s u hu
    have hvT := WAYBEL_3.waybelow_sub T t v hv
    exact (WAYBEL_3.th7 (ZFMISC_1.th87.mpr ⟨huS, hvT⟩)).mpr
      ((th19 hSP hSup hTP hTup huS hs hvT ht).mpr
        ⟨(WAYBEL_3.th7 huS).mp hu, (WAYBEL_3.th7 hvT).mp hv⟩)
  · intro hp
    have hpP := WAYBEL_3.waybelow_sub (prodRelStr S T) _ p hp
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    have ⟨h1, h2⟩ := (th19 hSP hSup hTP hTup huS hs hvT ht).mp ((WAYBEL_3.th7 hpP).mp hp)
    exact ZFMISC_1.th87.mpr ⟨(WAYBEL_3.th7 huS).mpr h1, (WAYBEL_3.th7 hvT).mpr h2⟩

/-- `YELLOW10:45` (`Th45`) — `proj1 (waybelow x) ⊆ waybelow x`1 ∧ proj2 (waybelow x) ⊆ waybelow x`2`. -/
theorem th45 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_3.waybelow (prodRelStr S T) x) ⊆ WAYBEL_3.waybelow S (XTUPLE_0.fst x) ∧
    XTUPLE_0.proj2 (WAYBEL_3.waybelow (prodRelStr S T) x) ⊆ WAYBEL_3.waybelow T (XTUPLE_0.snd x) := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu
    have hpP := WAYBEL_3.waybelow_sub (prodRelStr S T) x _ hv
    have huS := (ZFMISC_1.th87.mp hpP).1
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hpP hx ((WAYBEL_3.th7 hpP).mp hv)).1
    rw [XTUPLE_0.fst_pair] at hwb
    exact (WAYBEL_3.th7 huS).mpr hwb
  · intro v hv
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv
    have hpP := WAYBEL_3.waybelow_sub (prodRelStr S T) x _ hu
    have hvT := (ZFMISC_1.th87.mp hpP).2
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hpP hx ((WAYBEL_3.th7 hpP).mp hu)).2
    rw [XTUPLE_0.snd_pair] at hwb
    exact (WAYBEL_3.th7 hvT).mpr hwb

/-- `YELLOW10:46` (`Th46`) — for lower-bounded `T`, `proj1 (waybelow x) = waybelow x`1`. -/
theorem th46 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T) (hTlb : YELLOW_0.isLowerBounded T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_3.waybelow (prodRelStr S T) x) = WAYBEL_3.waybelow S (XTUPLE_0.fst x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th45 hSP.1 hSP.2.2 hSup hTP.1 hTP.2.2 hTup hx).1, fun u hu => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair] at hu
  have hbotT : YELLOW_0.Bottom T ∈ T.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hTlb hTP.2.2).1).1
  have hbot_wb : YELLOW_0.Bottom T ∈ WAYBEL_3.waybelow T t := (WAYBEL_3.th7 hbotT).mpr fun D hDT hDne _ _ => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDT d hdD, hdD, YELLOW_0.th44 hTlb hTP.2.2 (hDT d hdD)⟩
  exact (XTUPLE_0.def4 _ u).mpr ⟨YELLOW_0.Bottom T, (th44 hSP hSup hTP hTup hs ht) ▸ ZFMISC_1.th87.mpr ⟨hu, hbot_wb⟩⟩

/-- `YELLOW10:47` (`Th47`) — for lower-bounded `S`, `proj2 (waybelow x) = waybelow x`2`. -/
theorem th47 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S) (hSlb : YELLOW_0.isLowerBounded S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_3.waybelow (prodRelStr S T) x) = WAYBEL_3.waybelow T (XTUPLE_0.snd x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th45 hSP.1 hSP.2.2 hSup hTP.1 hTP.2.2 hTup hx).2, fun v hv => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.snd_pair] at hv
  have hbotS : YELLOW_0.Bottom S ∈ S.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hSlb hSP.2.2).1).1
  have hbot_wb : YELLOW_0.Bottom S ∈ WAYBEL_3.waybelow S s := (WAYBEL_3.th7 hbotS).mpr fun D hDS hDne _ _ => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDS d hdD, hdD, YELLOW_0.th44 hSlb hSP.2.2 (hDS d hdD)⟩
  exact (XTUPLE_0.def5 _ v).mpr ⟨YELLOW_0.Bottom S, (th44 hSP hSup hTP hTup hs ht) ▸ ZFMISC_1.th87.mpr ⟨hbot_wb, hv⟩⟩

/-- `YELLOW10:48` — `[:wayabove s, wayabove t:] = wayabove [s, t]`. -/
theorem th48 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {s t : TarskiSet.{u}} (hs : s ∈ S.carrier) (ht : t ∈ T.carrier) :
    ZFMISC_1.product (WAYBEL_3.wayabove S s) (WAYBEL_3.wayabove T t) =
      WAYBEL_3.wayabove (prodRelStr S T) (TARSKI.pair s t) := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have huS := WAYBEL_3.wayabove_sub S s u hu
    have hvT := WAYBEL_3.wayabove_sub T t v hv
    exact (WAYBEL_3.th8 (ZFMISC_1.th87.mpr ⟨huS, hvT⟩)).mpr
      ((th19 hSP hSup hTP hTup hs huS ht hvT).mpr
        ⟨(WAYBEL_3.th8 huS).mp hu, (WAYBEL_3.th8 hvT).mp hv⟩)
  · intro hp
    have hpP := WAYBEL_3.wayabove_sub (prodRelStr S T) _ p hp
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    have ⟨h1, h2⟩ := (th19 hSP hSup hTP hTup hs huS ht hvT).mp ((WAYBEL_3.th8 hpP).mp hp)
    exact ZFMISC_1.th87.mpr ⟨(WAYBEL_3.th8 huS).mpr h1, (WAYBEL_3.th8 hvT).mpr h2⟩

/-- `YELLOW10:49` — `proj1 (wayabove x) ⊆ wayabove x`1 ∧ proj2 (wayabove x) ⊆ wayabove x`2`. -/
theorem th49 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_3.wayabove (prodRelStr S T) x) ⊆ WAYBEL_3.wayabove S (XTUPLE_0.fst x) ∧
    XTUPLE_0.proj2 (WAYBEL_3.wayabove (prodRelStr S T) x) ⊆ WAYBEL_3.wayabove T (XTUPLE_0.snd x) := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu
    have hpP := WAYBEL_3.wayabove_sub (prodRelStr S T) x _ hv
    have huS := (ZFMISC_1.th87.mp hpP).1
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hx hpP ((WAYBEL_3.th8 hpP).mp hv)).1
    rw [XTUPLE_0.fst_pair] at hwb
    exact (WAYBEL_3.th8 huS).mpr hwb
  · intro v hv
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv
    have hpP := WAYBEL_3.wayabove_sub (prodRelStr S T) x _ hu
    have hvT := (ZFMISC_1.th87.mp hpP).2
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hx hpP ((WAYBEL_3.th8 hpP).mp hu)).2
    rw [XTUPLE_0.snd_pair] at hwb
    exact (WAYBEL_3.th8 hvT).mpr hwb

/-- `YELLOW10:50` (`Th50`) — `[:compactbelow s, compactbelow t:] = compactbelow [s, t]`. -/
theorem th50 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {s t : TarskiSet.{u}} (_hs : s ∈ S.carrier) (_ht : t ∈ T.carrier) :
    ZFMISC_1.product (WAYBEL_8.compactbelow S s) (WAYBEL_8.compactbelow T t) =
      WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have huS := ((AXIOMS.sep_iff _ _ _).mp hu).1
    have hvT := ((AXIOMS.sep_iff _ _ _).mp hv).1
    have ⟨hus, huc⟩ := (WAYBEL_8.th4 huS).mp hu
    have ⟨hvt, hvc⟩ := (WAYBEL_8.th4 hvT).mp hv
    have hpP : TARSKI.pair u v ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨huS, hvT⟩
    exact (WAYBEL_8.th4 hpP).mpr
      ⟨YELLOW_3.th11.mp ⟨hus, hvt⟩, (th19 hSP hSup hTP hTup huS huS hvT hvT).mpr ⟨huc, hvc⟩⟩
  · intro hp
    have hpP := ((AXIOMS.sep_iff _ _ _).mp hp).1
    obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
    have ⟨hle, hcomp⟩ := (WAYBEL_8.th4 hpP).mp hp
    have ⟨hus, hvt⟩ := YELLOW_3.th11.mpr hle
    have ⟨huc, hvc⟩ := (th19 hSP hSup hTP hTup huS huS hvT hvT).mp hcomp
    exact ZFMISC_1.th87.mpr ⟨(WAYBEL_8.th4 huS).mpr ⟨hus, huc⟩, (WAYBEL_8.th4 hvT).mpr ⟨hvt, hvc⟩⟩

/-- `YELLOW10:51` (`Th51`) — `proj1 (compactbelow x) ⊆ compactbelow x`1 ∧ proj2 (compactbelow x) ⊆ compactbelow x`2`. -/
theorem th51 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_8.compactbelow (prodRelStr S T) x) ⊆ WAYBEL_8.compactbelow S (XTUPLE_0.fst x) ∧
    XTUPLE_0.proj2 (WAYBEL_8.compactbelow (prodRelStr S T) x) ⊆ WAYBEL_8.compactbelow T (XTUPLE_0.snd x) := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 _ u).mp hu
    have hpP := ((AXIOMS.sep_iff _ _ _).mp hv).1
    have huS := (ZFMISC_1.th87.mp hpP).1
    have ⟨hle, hcomp⟩ := (WAYBEL_8.th4 hpP).mp hv
    have h1 := ((prod_le_iff_coords hpP hx).mp hle).1
    have hc1 := (th22 hSr hSa hSup hTr hTa hTup hpP hcomp).1
    rw [XTUPLE_0.fst_pair] at h1 hc1
    exact (WAYBEL_8.th4 huS).mpr ⟨h1, hc1⟩
  · intro v hv
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 _ v).mp hv
    have hpP := ((AXIOMS.sep_iff _ _ _).mp hu).1
    have hvT := (ZFMISC_1.th87.mp hpP).2
    have ⟨hle, hcomp⟩ := (WAYBEL_8.th4 hpP).mp hu
    have h2 := ((prod_le_iff_coords hpP hx).mp hle).2
    have hc2 := (th22 hSr hSa hSup hTr hTa hTup hpP hcomp).2
    rw [XTUPLE_0.snd_pair] at h2 hc2
    exact (WAYBEL_8.th4 hvT).mpr ⟨h2, hc2⟩

/-- `YELLOW10:52` (`Th52`) — for lower-bounded `T`, `proj1 (compactbelow x) = compactbelow x`1`. -/
theorem th52 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T) (hTlb : YELLOW_0.isLowerBounded T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj1 (WAYBEL_8.compactbelow (prodRelStr S T) x) = WAYBEL_8.compactbelow S (XTUPLE_0.fst x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th51 hSP.1 hSP.2.2 hSup hTP.1 hTP.2.2 hTup hx).1, fun u hu => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.fst_pair] at hu
  have hbotT : YELLOW_0.Bottom T ∈ T.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hTlb hTP.2.2).1).1
  have hbot_cb : YELLOW_0.Bottom T ∈ WAYBEL_8.compactbelow T t := (WAYBEL_8.th4 hbotT).mpr
    ⟨YELLOW_0.th44 hTlb hTP.2.2 ht, fun D hDT hDne _ _ => by
      obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      exact ⟨d, hDT d hdD, hdD, YELLOW_0.th44 hTlb hTP.2.2 (hDT d hdD)⟩⟩
  exact (XTUPLE_0.def4 _ u).mpr ⟨YELLOW_0.Bottom T, (th50 hSP hSup hTP hTup hs ht) ▸ ZFMISC_1.th87.mpr ⟨hu, hbot_cb⟩⟩

/-- `YELLOW10:53` (`Th53`) — for lower-bounded `S`, `proj2 (compactbelow x) = compactbelow x`2`. -/
theorem th53 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S) (hSlb : YELLOW_0.isLowerBounded S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ (prodRelStr S T).carrier) :
    XTUPLE_0.proj2 (WAYBEL_8.compactbelow (prodRelStr S T) x) = WAYBEL_8.compactbelow T (XTUPLE_0.snd x) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨(th51 hSP.1 hSP.2.2 hSup hTP.1 hTP.2.2 hTup hx).2, fun v hv => ?_⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hx
  rw [XTUPLE_0.snd_pair] at hv
  have hbotS : YELLOW_0.Bottom S ∈ S.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hSlb hSP.2.2).1).1
  have hbot_cb : YELLOW_0.Bottom S ∈ WAYBEL_8.compactbelow S s := (WAYBEL_8.th4 hbotS).mpr
    ⟨YELLOW_0.th44 hSlb hSP.2.2 hs, fun D hDS hDne _ _ => by
      obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      exact ⟨d, hDS d hdD, hdD, YELLOW_0.th44 hSlb hSP.2.2 (hDS d hdD)⟩⟩
  exact (XTUPLE_0.def5 _ v).mpr ⟨YELLOW_0.Bottom S, (th50 hSP hSup hTP hTup hs ht) ▸ ZFMISC_1.th87.mpr ⟨hbot_cb, hv⟩⟩

/-- Registration: the empty subset of a non-empty reflexive `RelStr` is `Open`. -/
theorem empty_isOpen (S : RelStr.{u}) : WAYBEL_6.isOpen S (∅ : TarskiSet.{u}) :=
  fun x _ hx => False.elim (not_mem_empty x hx)

/-- `YELLOW10:54` — if `X` is `Open` in `[:S, T:]`, then `proj1 X` and `proj2 X` are `Open`. -/
theorem th54 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier) (ho : WAYBEL_6.isOpen (prodRelStr S T) X) :
    WAYBEL_6.isOpen S (XTUPLE_0.proj1 X) ∧ WAYBEL_6.isOpen T (XTUPLE_0.proj2 X) := by
  constructor
  · intro u _ hu
    obtain ⟨v, huvX⟩ := (XTUPLE_0.def4 X u).mp hu
    obtain ⟨q, hqP, hqX, hquv⟩ := ho _ (hX _ huvX) huvX
    obtain ⟨q1, q2, hq1S, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier q).mp hqP
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hqP (hX _ huvX) hquv).1
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at hwb
    exact ⟨q1, hq1S, (XTUPLE_0.def4 X q1).mpr ⟨q2, hqX⟩, hwb⟩
  · intro v _ hv
    obtain ⟨u, huvX⟩ := (XTUPLE_0.def5 X v).mp hv
    obtain ⟨q, hqP, hqX, hquv⟩ := ho _ (hX _ huvX) huvX
    obtain ⟨q1, q2, _, hq2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier q).mp hqP
    have hwb := (th20 hSr hSa hSup hTr hTa hTup hqP (hX _ huvX) hquv).2
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at hwb
    exact ⟨q2, hq2T, (XTUPLE_0.def5 X q2).mpr ⟨q1, hqX⟩, hwb⟩

/-- `YELLOW10:55` — if `X` and `Y` are `Open`, then `[:X, Y:]` is `Open`. -/
theorem th55 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier)
    (hoX : WAYBEL_6.isOpen S X) (hoY : WAYBEL_6.isOpen T Y) :
    WAYBEL_6.isOpen (prodRelStr S T) (ZFMISC_1.product X Y) := by
  intro p hpP hpXY
  obtain ⟨u, v, huX, hvY, rfl⟩ := (ZFMISC_1.def2 X Y p).mp hpXY
  have ⟨huS, hvT⟩ := ZFMISC_1.th87.mp hpP
  obtain ⟨a, haS, haX, hau⟩ := hoX u huS huX
  obtain ⟨b, hbT, hbY, hbv⟩ := hoY v hvT hvY
  exact ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨haS, hbT⟩, ZFMISC_1.th87.mpr ⟨haX, hbY⟩,
    (th19 hSP hSup hTP hTup haS huS hbT hvT).mpr ⟨hau, hbv⟩⟩

/-- `YELLOW10:56` — if `X` is inaccessible in `[:S, T:]`, then `proj1 X` and `proj2 X` are inaccessible. -/
theorem th56 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier)
    (hi : WAYBEL11.isInaccessible (prodRelStr S T) X) :
    WAYBEL11.isInaccessible S (XTUPLE_0.proj1 X) ∧ WAYBEL11.isInaccessible T (XTUPLE_0.proj2 X) := by
  constructor
  · intro D hDS hDne hDdir hsup
    obtain ⟨t, htX⟩ := (XTUPLE_0.def4 X _).mp hsup
    have htT := (ZFMISC_1.th87.mp (hX _ htX)).2
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair d t) (h ▸ ZFMISC_1.th87.mpr ⟨hd, (TARSKI.def1 t t).mpr rfl⟩)
    have hTdir : WAYBEL_0.isDirected T (TARSKI.singleton t) := fun a b _ _ ha hb =>
      ⟨t, htT, (TARSKI.def1 t t).mpr rfl, (TARSKI.def1 t a).mp ha ▸ hTr t htT, (TARSKI.def1 t b).mp hb ▸ hTr t htT⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hDdir hTdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl))]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup D hDS hDne hDdir,
         by rw [proj2_product hDne]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup _ (fun _ hv => (TARSKI.def1 t _).mp hv ▸ htT)
              (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)) hTdir⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair (YELLOW_0.sup D S) t := by
      rw [th5 hSa hTa hPsub hP_ex,
          proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)),
          proj2_product hDne, (YELLOW_0.th39 hTr hTa htT).1]
    have hmeet := hi P hPsub hPne hPdir (hsupP ▸ htX)
    obtain ⟨p, hp⟩ := XBOOLE_0.th7 hmeet
    have ⟨hpP, hpX⟩ := (XBOOLE_0.def4 P X p).mp hp
    obtain ⟨u, v, huD, _, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hpP
    intro h0; exact not_mem_empty u (h0 ▸ (XBOOLE_0.def4 D (XTUPLE_0.proj1 X) u).mpr
      ⟨huD, (XTUPLE_0.def4 X u).mpr ⟨v, hpX⟩⟩)
  · intro D hDT hDne hDdir hsup
    obtain ⟨s, hsX⟩ := (XTUPLE_0.def5 X _).mp hsup
    have hsS := (ZFMISC_1.th87.mp (hX _ hsX)).1
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hDT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair s d) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hd⟩)
    have hSdir : WAYBEL_0.isDirected S (TARSKI.singleton s) := fun a b _ _ ha hb =>
      ⟨s, hsS, (TARSKI.def1 s s).mpr rfl, (TARSKI.def1 s a).mp ha ▸ hSr s hsS, (TARSKI.def1 s b).mp hb ▸ hSr s hsS⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hSdir hDdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product hDne]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup _ (fun _ hu => (TARSKI.def1 s _).mp hu ▸ hsS)
              (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)) hSdir,
         by rw [proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl))]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup D hDT hDne hDdir⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair s (YELLOW_0.sup D T) := by
      rw [th5 hSa hTa hPsub hP_ex,
          proj1_product hDne,
          proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)),
          (YELLOW_0.th39 hSr hSa hsS).1]
    have hmeet := hi P hPsub hPne hPdir (hsupP ▸ hsX)
    obtain ⟨p, hp⟩ := XBOOLE_0.th7 hmeet
    have ⟨hpP, hpX⟩ := (XBOOLE_0.def4 P X p).mp hp
    obtain ⟨u, v, _, hvD, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hpP
    intro h0; exact not_mem_empty v (h0 ▸ (XBOOLE_0.def4 D (XTUPLE_0.proj2 X) v).mpr
      ⟨hvD, (XTUPLE_0.def5 X v).mpr ⟨u, hpX⟩⟩)

/-- `YELLOW10:57` — if `X, Y` are upper and inaccessible, then `[:X, Y:]` is inaccessible. -/
theorem th57 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier)
    (hXu : WAYBEL_0.isUpper S X) (hYu : WAYBEL_0.isUpper T Y)
    (hiX : WAYBEL11.isInaccessible S X) (hiY : WAYBEL11.isInaccessible T Y) :
    WAYBEL11.isInaccessible (prodRelStr S T) (ZFMISC_1.product X Y) := by
  intro D hDP hDne hDdir hsup
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDP _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
  have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
  have hexP : YELLOW_0.exSupOf D (prodRelStr S T) :=
    (YELLOW_3.th41 hSa hTa hDP).mp
      ⟨(WAYBEL_0.th75 hSr hSa).mp hSup _ hp1sub hp1ne hp1dir,
       (WAYBEL_0.th75 hTr hTa).mp hTup _ hp2sub hp2ne hp2dir⟩
  rw [th5 hSa hTa hDP hexP] at hsup
  have ⟨hs1, hs2⟩ := ZFMISC_1.th87.mp hsup
  obtain ⟨u1, hu1⟩ := XBOOLE_0.th7 (hiX _ hp1sub hp1ne hp1dir hs1)
  obtain ⟨v2, hv2⟩ := XBOOLE_0.th7 (hiY _ hp2sub hp2ne hp2dir hs2)
  have ⟨hu1p, hu1X⟩ := (XBOOLE_0.def4 _ X u1).mp hu1
  have ⟨hv2p, hv2Y⟩ := (XBOOLE_0.def4 _ Y v2).mp hv2
  obtain ⟨v1, hp1⟩ := (XTUPLE_0.def4 D u1).mp hu1p
  obtain ⟨u2, hp2⟩ := (XTUPLE_0.def5 D v2).mp hv2p
  obtain ⟨p, hpP, hpD, hle1, hle2⟩ := hDdir _ _ (hDP _ hp1) (hDP _ hp2) hp1 hp2
  obtain ⟨u, v, huS, hvT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp hpP
  have huX : u ∈ X := hXu u1 u (hp1sub u1 hu1p) huS hu1X (YELLOW_3.th11.mpr hle1).1
  have hvY : v ∈ Y := hYu v2 v (hp2sub v2 hv2p) hvT hv2Y (YELLOW_3.th11.mpr hle2).2
  intro h0; exact not_mem_empty (TARSKI.pair u v)
    (h0 ▸ (XBOOLE_0.def4 D (ZFMISC_1.product X Y) _).mpr ⟨hpD, ZFMISC_1.th87.mpr ⟨huX, hvY⟩⟩)

/-- `YELLOW10:58` — if `[:X, Y:]` is directly closed, then `Y ≠ ∅ → X` directly closed and `X ≠ ∅ → Y` directly closed. -/
theorem th58 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X Y : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hY : Y ⊆ T.carrier)
    (hdc : WAYBEL11.isClosedUnderDirectedSups (prodRelStr S T) (ZFMISC_1.product X Y)) :
    (Y ≠ (∅ : TarskiSet.{u}) → WAYBEL11.isClosedUnderDirectedSups S X) ∧
    (X ≠ (∅ : TarskiSet.{u}) → WAYBEL11.isClosedUnderDirectedSups T Y) := by
  constructor
  · intro hYne D hDS hDne hDdir hDX
    obtain ⟨t, htY⟩ := XBOOLE_0.th7 hYne
    have htT := hY t htY
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPXY : P ⊆ ZFMISC_1.product X Y := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDX u hu, (TARSKI.def1 t v).mp hv ▸ htY⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair d t) (h ▸ ZFMISC_1.th87.mpr ⟨hd, (TARSKI.def1 t t).mpr rfl⟩)
    have hTdir : WAYBEL_0.isDirected T (TARSKI.singleton t) := fun a b _ _ ha hb =>
      ⟨t, htT, (TARSKI.def1 t t).mpr rfl, (TARSKI.def1 t a).mp ha ▸ hTr t htT, (TARSKI.def1 t b).mp hb ▸ hTr t htT⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hDdir hTdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl))]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup D hDS hDne hDdir,
         by rw [proj2_product hDne]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup _ (fun _ hv => (TARSKI.def1 t _).mp hv ▸ htT)
              (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)) hTdir⟩
    have hmem := hdc P hPsub hPne hPdir hPXY
    rw [th5 hSa hTa hPsub hP_ex,
        proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)),
        proj2_product hDne, (YELLOW_0.th39 hTr hTa htT).1] at hmem
    exact (ZFMISC_1.th87.mp hmem).1
  · intro hXne D hDT hDne hDdir hDY
    obtain ⟨s, hsX⟩ := XBOOLE_0.th7 hXne
    have hsS := hX s hsX
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hDT v hv⟩
    have hPXY : P ⊆ ZFMISC_1.product X Y := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsX, hDY v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair s d) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hd⟩)
    have hSdir : WAYBEL_0.isDirected S (TARSKI.singleton s) := fun a b _ _ ha hb =>
      ⟨s, hsS, (TARSKI.def1 s s).mpr rfl, (TARSKI.def1 s a).mp ha ▸ hSr s hsS, (TARSKI.def1 s b).mp hb ▸ hSr s hsS⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hSdir hDdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product hDne]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup _ (fun _ hu => (TARSKI.def1 s _).mp hu ▸ hsS)
              (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)) hSdir,
         by rw [proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl))]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup D hDT hDne hDdir⟩
    have hmem := hdc P hPsub hPne hPdir hPXY
    rw [th5 hSa hTa hPsub hP_ex,
        proj1_product hDne,
        proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)),
        (YELLOW_0.th39 hSr hSa hsS).1] at hmem
    exact (ZFMISC_1.th87.mp hmem).2

/-- `YELLOW10:59` — if `X` and `Y` are directly closed, then `[:X, Y:]` is directly closed. -/
theorem th59 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier)
    (hdcX : WAYBEL11.isClosedUnderDirectedSups S X) (hdcY : WAYBEL11.isClosedUnderDirectedSups T Y) :
    WAYBEL11.isClosedUnderDirectedSups (prodRelStr S T) (ZFMISC_1.product X Y) := by
  intro D hDP hDne hDdir hDXY
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDP _ hu)).2
  have hp1X : XTUPLE_0.proj1 D ⊆ X := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDXY _ hv)).1
  have hp2Y : XTUPLE_0.proj2 D ⊆ Y := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDXY _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
  have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
  have hexP : YELLOW_0.exSupOf D (prodRelStr S T) :=
    (YELLOW_3.th41 hSa hTa hDP).mp
      ⟨(WAYBEL_0.th75 hSr hSa).mp hSup _ hp1sub hp1ne hp1dir,
       (WAYBEL_0.th75 hTr hTa).mp hTup _ hp2sub hp2ne hp2dir⟩
  rw [th5 hSa hTa hDP hexP]
  exact ZFMISC_1.th87.mpr ⟨hdcX _ hp1sub hp1ne hp1dir hp1X, hdcY _ hp2sub hp2ne hp2dir hp2Y⟩

/-- `YELLOW10:60` — if `X` has `property(S)` in `[:S, T:]`, then `proj1 X` and `proj2 X` have `property(S)`. -/
theorem th60 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T)
    {X : TarskiSet.{u}} (hX : X ⊆ (prodRelStr S T).carrier)
    (hpS : WAYBEL11.hasPropertyS (prodRelStr S T) X) :
    WAYBEL11.hasPropertyS S (XTUPLE_0.proj1 X) ∧ WAYBEL11.hasPropertyS T (XTUPLE_0.proj2 X) := by
  constructor
  · intro D hDS hDne hDdir hsup
    obtain ⟨t, htX⟩ := (XTUPLE_0.def4 X _).mp hsup
    have htT := (ZFMISC_1.th87.mp (hX _ htX)).2
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair d t) (h ▸ ZFMISC_1.th87.mpr ⟨hd, (TARSKI.def1 t t).mpr rfl⟩)
    have hTdir : WAYBEL_0.isDirected T (TARSKI.singleton t) := fun a b _ _ ha hb =>
      ⟨t, htT, (TARSKI.def1 t t).mpr rfl, (TARSKI.def1 t a).mp ha ▸ hTr t htT, (TARSKI.def1 t b).mp hb ▸ hTr t htT⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hDdir hTdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl))]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup D hDS hDne hDdir,
         by rw [proj2_product hDne]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup _ (fun _ hv => (TARSKI.def1 t _).mp hv ▸ htT)
              (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)) hTdir⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair (YELLOW_0.sup D S) t := by
      rw [th5 hSa hTa hPsub hP_ex,
          proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)),
          proj2_product hDne, (YELLOW_0.th39 hTr hTa htT).1]
    obtain ⟨y, hyP, hyall⟩ := hpS P hPsub hPne hPdir (hsupP ▸ htX)
    obtain ⟨u, v, huD, hv, rfl⟩ := (ZFMISC_1.def2 D _ y).mp hyP
    have hvt : v = t := (TARSKI.def1 t v).mp hv
    subst v
    refine ⟨u, huD, fun x hxD hux => ?_⟩
    have hxP : TARSKI.pair x t ∈ P := ZFMISC_1.th87.mpr ⟨hxD, (TARSKI.def1 t t).mpr rfl⟩
    have hxX := hyall _ hxP (YELLOW_3.th11.mp ⟨hux, hTr t htT⟩)
    exact (XTUPLE_0.def4 X x).mpr ⟨t, hxX⟩
  · intro D hDT hDne hDdir hsup
    obtain ⟨s, hsX⟩ := (XTUPLE_0.def5 X _).mp hsup
    have hsS := (ZFMISC_1.th87.mp (hX _ hsX)).1
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hDT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair s d) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hd⟩)
    have hSdir : WAYBEL_0.isDirected S (TARSKI.singleton s) := fun a b _ _ ha hb =>
      ⟨s, hsS, (TARSKI.def1 s s).mpr rfl, (TARSKI.def1 s a).mp ha ▸ hSr s hsS, (TARSKI.def1 s b).mp hb ▸ hSr s hsS⟩
    have hPdir : WAYBEL_0.isDirected (prodRelStr S T) P :=
      YELLOW_3.prod_directed hSdir hDdir
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (YELLOW_3.th41 hSa hTa hPsub).mp
        ⟨by rw [proj1_product hDne]
            exact (WAYBEL_0.th75 hSr hSa).mp hSup _ (fun _ hu => (TARSKI.def1 s _).mp hu ▸ hsS)
              (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)) hSdir,
         by rw [proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl))]
            exact (WAYBEL_0.th75 hTr hTa).mp hTup D hDT hDne hDdir⟩
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair s (YELLOW_0.sup D T) := by
      rw [th5 hSa hTa hPsub hP_ex,
          proj1_product hDne,
          proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)),
          (YELLOW_0.th39 hSr hSa hsS).1]
    obtain ⟨y, hyP, hyall⟩ := hpS P hPsub hPne hPdir (hsupP ▸ hsX)
    obtain ⟨u, v, hu, hvD, rfl⟩ := (ZFMISC_1.def2 _ D y).mp hyP
    have hus : u = s := (TARSKI.def1 s u).mp hu
    subst u
    refine ⟨v, hvD, fun x hxD hvx => ?_⟩
    have hxP : TARSKI.pair s x ∈ P := ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hxD⟩
    have hxX := hyall _ hxP (YELLOW_3.th11.mp ⟨hSr s hsS, hvx⟩)
    exact (XTUPLE_0.def5 X x).mpr ⟨s, hxX⟩

/-- `YELLOW10:61` — if `X` and `Y` have `property(S)`, then `[:X, Y:]` has `property(S)`. -/
theorem th61 {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {X Y : TarskiSet.{u}} (_hX : X ⊆ S.carrier) (_hY : Y ⊆ T.carrier)
    (hpX : WAYBEL11.hasPropertyS S X) (hpY : WAYBEL11.hasPropertyS T Y) :
    WAYBEL11.hasPropertyS (prodRelStr S T) (ZFMISC_1.product X Y) := by
  intro D hDP hDne hDdir hsup
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDP _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
  have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
  have hexP : YELLOW_0.exSupOf D (prodRelStr S T) :=
    (YELLOW_3.th41 hSP.2.2 hTP.2.2 hDP).mp
      ⟨(WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ hp1sub hp1ne hp1dir,
       (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ hp2sub hp2ne hp2dir⟩
  rw [th5 hSP.2.2 hTP.2.2 hDP hexP] at hsup
  have ⟨hs1, hs2⟩ := ZFMISC_1.th87.mp hsup
  obtain ⟨u1, hu1p, hu1all⟩ := hpX _ hp1sub hp1ne hp1dir hs1
  obtain ⟨v2, hv2p, hv2all⟩ := hpY _ hp2sub hp2ne hp2dir hs2
  obtain ⟨v1, hp1⟩ := (XTUPLE_0.def4 D u1).mp hu1p
  obtain ⟨u2, hp2⟩ := (XTUPLE_0.def5 D v2).mp hv2p
  obtain ⟨y, hyP, hyD, hle1, hle2⟩ := hDdir _ _ (hDP _ hp1) (hDP _ hp2) hp1 hp2
  obtain ⟨y1, y2, hy1S, hy2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
  refine ⟨TARSKI.pair y1 y2, hyD, fun x hxD hyx => ?_⟩
  obtain ⟨x1, x2, hx1S, hx2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp (hDP _ hxD)
  have ⟨hy1x1, hy2x2⟩ := YELLOW_3.th11.mpr hyx
  have hu1x1 := hSP.2.1 u1 y1 x1 (hp1sub u1 hu1p) hy1S hx1S (YELLOW_3.th11.mpr hle1).1 hy1x1
  have hv2x2 := hTP.2.1 v2 y2 x2 (hp2sub v2 hv2p) hy2T hx2T (YELLOW_3.th11.mpr hle2).2 hy2x2
  exact ZFMISC_1.th87.mpr
    ⟨hu1all x1 ((XTUPLE_0.def4 D x1).mpr ⟨x2, hxD⟩) hu1x1,
     hv2all x2 ((XTUPLE_0.def5 D x2).mpr ⟨x1, hxD⟩) hv2x2⟩


/-! ## Products of Relational Structures (Th62–Th70 and Cluster Registrations) -/

private theorem prod_upComplete_of_factors {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S) (hSup : WAYBEL_0.isUpComplete S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) (hTup : WAYBEL_0.isUpComplete T) :
    WAYBEL_0.isUpComplete (prodRelStr S T) := by
  rw [WAYBEL_0.th75 (YELLOW_3.prodRelStr_reflexive hSr hTr) (YELLOW_3.prodRelStr_antisymmetric hSa hTa)]
  intro D hDP hDne hDdir
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDP _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
  have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
  exact (YELLOW_3.th41 hSa hTa hDP).mp
    ⟨(WAYBEL_0.th75 hSr hSa).mp hSup _ hp1sub hp1ne hp1dir,
     (WAYBEL_0.th75 hTr hTa).mp hTup _ hp2sub hp2ne hp2dir⟩

private theorem factors_upComplete_of_prod {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T)
    (hPup : WAYBEL_0.isUpComplete (prodRelStr S T)) :
    WAYBEL_0.isUpComplete S ∧ WAYBEL_0.isUpComplete T := by
  have hPr := YELLOW_3.prodRelStr_reflexive hSr hTr
  have hPa := YELLOW_3.prodRelStr_antisymmetric hSa hTa
  constructor
  · rw [WAYBEL_0.th75 hSr hSa]
    intro D hDS hDne hDdir
    obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair d t) (h ▸ ZFMISC_1.th87.mpr ⟨hd, (TARSKI.def1 t t).mpr rfl⟩)
    have hTdir : WAYBEL_0.isDirected T (TARSKI.singleton t) := fun a b _ _ ha hb =>
      ⟨t, htT, (TARSKI.def1 t t).mpr rfl, (TARSKI.def1 t a).mp ha ▸ hTr t htT, (TARSKI.def1 t b).mp hb ▸ hTr t htT⟩
    have hP_ex := (WAYBEL_0.th75 hPr hPa).mp hPup P hPsub hPne (YELLOW_3.prod_directed hDdir hTdir)
    have h1 := ((YELLOW_3.th41 hSa hTa hPsub).mpr hP_ex).1
    rw [proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl))] at h1
    exact h1
  · rw [WAYBEL_0.th75 hTr hTa]
    intro D hDT hDne hDdir
    obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hDT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair s d) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hd⟩)
    have hSdir : WAYBEL_0.isDirected S (TARSKI.singleton s) := fun a b _ _ ha hb =>
      ⟨s, hsS, (TARSKI.def1 s s).mpr rfl, (TARSKI.def1 s a).mp ha ▸ hSr s hsS, (TARSKI.def1 s b).mp hb ▸ hSr s hsS⟩
    have hP_ex := (WAYBEL_0.th75 hPr hPa).mp hPup P hPsub hPne (YELLOW_3.prod_directed hSdir hDdir)
    have h2 := ((YELLOW_3.th41 hSa hTa hPsub).mpr hP_ex).2
    rw [proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl))] at h2
    exact h2

private theorem lowerBounded_of_meetComplete {S : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hmc : WAYBEL_0.isMeetComplete S) :
    YELLOW_0.isLowerBounded S := by
  obtain ⟨b, hbS, hble, _⟩ := hmc S.carrier (fun _ hx => hx) hSne
  exact ⟨b, hbS, fun x hxS _ => hble x hxS hxS⟩

/-- `YELLOW10:62` (`Th62`) — `the RelStr of S = the RelStr of T ∧ S is /\-complete → T is /\-complete`. -/
theorem th62 {S T : RelStr.{u}} (heq : S = T) (hmc : WAYBEL_0.isMeetComplete S) :
    WAYBEL_0.isMeetComplete T :=
  heq ▸ hmc

/-- Registration: `the RelStr of S` is `/\-complete` when `S` is `/\-complete`. -/
theorem relStr_meetComplete {S : RelStr.{u}} (hmc : WAYBEL_0.isMeetComplete S) :
    WAYBEL_0.isMeetComplete S :=
  th62 rfl hmc

/-- Registration: `[:S, T:]` is `/\-complete` when `S` and `T` are `/\-complete`. -/
theorem prodRelStr_meetComplete {S T : RelStr.{u}}
    (hSmc : WAYBEL_0.isMeetComplete S) (hTmc : WAYBEL_0.isMeetComplete T) :
    WAYBEL_0.isMeetComplete (prodRelStr S T) := by
  intro X hXP hXne
  have hp1sub : XTUPLE_0.proj1 X ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 X u).mp hu; exact (ZFMISC_1.th87.mp (hXP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 X ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 X v).mp hv; exact (ZFMISC_1.th87.mp (hXP _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hXP hXne
  obtain ⟨x1, hx1S, hx1lb, hx1g⟩ := hSmc _ hp1sub hp1ne
  obtain ⟨x2, hx2T, hx2lb, hx2g⟩ := hTmc _ hp2sub hp2ne
  refine ⟨TARSKI.pair x1 x2, ZFMISC_1.th87.mpr ⟨hx1S, hx2T⟩, ?_, ?_⟩
  · intro q hqP hqX
    obtain ⟨q1, q2, hq1S, hq2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier q).mp hqP
    exact YELLOW_3.th11.mp
      ⟨hx1lb q1 hq1S ((XTUPLE_0.def4 X q1).mpr ⟨q2, hqX⟩),
       hx2lb q2 hq2T ((XTUPLE_0.def5 X q2).mpr ⟨q1, hqX⟩)⟩
  · intro y hyP hylb
    obtain ⟨y1, y2, hy1S, hy2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
    apply YELLOW_3.th11.mp
    constructor
    · refine hx1g y1 hy1S (fun u huS hup => ?_)
      obtain ⟨v, huvX⟩ := (XTUPLE_0.def4 X u).mp hup
      exact (YELLOW_3.th11.mpr (hylb _ (hXP _ huvX) huvX)).1
    · refine hx2g y2 hy2T (fun v hvT hvp => ?_)
      obtain ⟨u, huvX⟩ := (XTUPLE_0.def5 X v).mp hvp
      exact (YELLOW_3.th11.mpr (hylb _ (hXP _ huvX) huvX)).2

/-- `YELLOW10:63` — if `[:S, T:]` is `/\-complete`, then `S` and `T` are `/\-complete`. -/
theorem th63 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hSr : ORDERS_2.isReflexive S) (hTr : ORDERS_2.isReflexive T)
    (hPmc : WAYBEL_0.isMeetComplete (prodRelStr S T)) :
    WAYBEL_0.isMeetComplete S ∧ WAYBEL_0.isMeetComplete T := by
  constructor
  · intro X hXS hXne
    obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
    let P := ZFMISC_1.product X (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 X _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hXS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
      intro h; exact not_mem_empty (TARSKI.pair x t) (h ▸ ZFMISC_1.th87.mpr ⟨hx, (TARSKI.def1 t t).mpr rfl⟩)
    obtain ⟨q, hqP, hqlb, hqg⟩ := hPmc P hPsub hPne
    obtain ⟨a, b, haS, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier q).mp hqP
    refine ⟨a, haS, fun u huS huX => ?_, fun y hyS hylb => ?_⟩
    · exact (YELLOW_3.th11.mpr (hqlb _ (ZFMISC_1.th87.mpr ⟨huS, htT⟩)
        (ZFMISC_1.th87.mpr ⟨huX, (TARSKI.def1 t t).mpr rfl⟩))).1
    · have hytlb : LATTICE3.isLEThan (prodRelStr S T) (TARSKI.pair y t) P := fun p hpP hp => by
        obtain ⟨u, v, huX, hv, rfl⟩ := (ZFMISC_1.def2 X _ p).mp hp
        have hvt : v = t := (TARSKI.def1 t v).mp hv
        subst v
        exact YELLOW_3.th11.mp ⟨hylb u (hXS u huX) huX, hTr t htT⟩
      exact (YELLOW_3.th11.mpr (hqg _ (ZFMISC_1.th87.mpr ⟨hyS, htT⟩) hytlb)).1
  · intro Y hYT hYne
    obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
    let P := ZFMISC_1.product (TARSKI.singleton s) Y
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ Y p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hYT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨y, hy⟩ := XBOOLE_0.th7 hYne
      intro h; exact not_mem_empty (TARSKI.pair s y) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hy⟩)
    obtain ⟨q, hqP, hqlb, hqg⟩ := hPmc P hPsub hPne
    obtain ⟨a, b, _, hbT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier q).mp hqP
    refine ⟨b, hbT, fun v hvT hvY => ?_, fun z hzT hzlb => ?_⟩
    · exact (YELLOW_3.th11.mpr (hqlb _ (ZFMISC_1.th87.mpr ⟨hsS, hvT⟩)
        (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hvY⟩))).2
    · have hszlb : LATTICE3.isLEThan (prodRelStr S T) (TARSKI.pair s z) P := fun p hpP hp => by
        obtain ⟨u, v, hu, hvY, rfl⟩ := (ZFMISC_1.def2 _ Y p).mp hp
        have hus : u = s := (TARSKI.def1 s u).mp hu
        subst u
        exact YELLOW_3.th11.mp ⟨hSr s hsS, hzlb v (hYT v hvY) hvY⟩
      exact (YELLOW_3.th11.mpr (hqg _ (ZFMISC_1.th87.mpr ⟨hsS, hzT⟩) hszlb)).2

/-- Registration: `[:S, T:]` is complemented when `S` and `T` are complemented. -/
theorem prodRelStr_complemented {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hSlb : YELLOW_0.isLowerBounded S) (hSub : YELLOW_0.isUpperBounded S) (hSc : WAYBEL_1.isComplemented S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTlb : YELLOW_0.isLowerBounded T) (hTub : YELLOW_0.isUpperBounded T) (hTc : WAYBEL_1.isComplemented T) :
    WAYBEL_1.isComplemented (prodRelStr S T) := by
  intro x hxP
  obtain ⟨x1, x2, hx1S, hx2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  obtain ⟨y1, hy1S, hc1⟩ := hSc x1 hx1S
  obtain ⟨y2, hy2T, hc2⟩ := hTc x2 hx2T
  refine ⟨TARSKI.pair y1 y2, ZFMISC_1.th87.mpr ⟨hy1S, hy2T⟩, ?_⟩
  rw [th17 hSI hSS hSa hSlb hSub hTI hTS hTa hTlb hTub (ZFMISC_1.th87.mpr ⟨hy1S, hy2T⟩) hxP,
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hc1, hc2⟩

/-- `YELLOW10:64` — if `[:S, T:]` is complemented, then `S` and `T` are complemented. -/
theorem th64 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hSlb : YELLOW_0.isLowerBounded S) (hSub : YELLOW_0.isUpperBounded S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTlb : YELLOW_0.isLowerBounded T) (hTub : YELLOW_0.isUpperBounded T)
    (hPc : WAYBEL_1.isComplemented (prodRelStr S T)) :
    WAYBEL_1.isComplemented S ∧ WAYBEL_1.isComplemented T := by
  have hbotS : YELLOW_0.Bottom S ∈ S.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hSlb hSa).1).1
  have hbotT : YELLOW_0.Bottom T ∈ T.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hTlb hTa).1).1
  constructor
  · intro x hxS
    have hpair : TARSKI.pair x (YELLOW_0.Bottom T) ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hxS, hbotT⟩
    obtain ⟨y, hyP, hyc⟩ := hPc _ hpair
    obtain ⟨y1, y2, hy1S, _, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
    have h1 := ((th17 hSI hSS hSa hSlb hSub hTI hTS hTa hTlb hTub hyP hpair).mp hyc).1
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at h1
    exact ⟨y1, hy1S, h1⟩
  · intro x hxT
    have hpair : TARSKI.pair (YELLOW_0.Bottom S) x ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hbotS, hxT⟩
    obtain ⟨y, hyP, hyc⟩ := hPc _ hpair
    obtain ⟨y1, y2, _, hy2T, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
    have h2 := ((th17 hSI hSS hSa hSlb hSub hTI hTS hTa hTlb hTub hyP hpair).mp hyc).2
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at h2
    exact ⟨y2, hy2T, h2⟩

/-- Registration: `[:S, T:]` is distributive when `S` and `T` are distributive. -/
theorem prodRelStr_distributive {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hSd : WAYBEL_1.isDistributive S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTd : WAYBEL_1.isDistributive T) :
    WAYBEL_1.isDistributive (prodRelStr S T) := by
  intro x y z hxP hyP hzP
  obtain ⟨x1, x2, hx1, hx2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier y).mp hyP
  obtain ⟨z1, z2, hz1, hz2, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier z).mp hzP
  rw [← th16 hSS hSa hTS hTa hy1 hz1 hy2 hz2,
      ← th15 hSI hSa hTI hTa hx1 (LATTICE3.posetJoin_spec hSS hy1 hz1).1 hx2 (LATTICE3.posetJoin_spec hTS hy2 hz2).1,
      ← th15 hSI hSa hTI hTa hx1 hy1 hx2 hy2,
      ← th15 hSI hSa hTI hTa hx1 hz1 hx2 hz2,
      ← th16 hSS hSa hTS hTa (LATTICE3.posetMeet_spec hSI hx1 hy1).1 (LATTICE3.posetMeet_spec hSI hx1 hz1).1
        (LATTICE3.posetMeet_spec hTI hx2 hy2).1 (LATTICE3.posetMeet_spec hTI hx2 hz2).1,
      hSd x1 y1 z1 hx1 hy1 hz1, hTd x2 y2 z2 hx2 hy2 hz2]

/-- `YELLOW10:65` — if `[:S, T:]` is distributive, then `S` is distributive. -/
theorem th65 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hPd : WAYBEL_1.isDistributive (prodRelStr S T)) :
    WAYBEL_1.isDistributive S := by
  intro x y z hx hy hz
  obtain ⟨t, ht⟩ := XBOOLE_0.th7 hTI.1
  have h := hPd (TARSKI.pair x t) (TARSKI.pair y t) (TARSKI.pair z t)
    (ZFMISC_1.th87.mpr ⟨hx, ht⟩) (ZFMISC_1.th87.mpr ⟨hy, ht⟩) (ZFMISC_1.th87.mpr ⟨hz, ht⟩)
  rw [← th16 hSS hSa hTS hTa hy hz ht ht,
      ← th15 hSI hSa hTI hTa hx (LATTICE3.posetJoin_spec hSS hy hz).1 ht (LATTICE3.posetJoin_spec hTS ht ht).1,
      ← th15 hSI hSa hTI hTa hx hy ht ht,
      ← th15 hSI hSa hTI hTa hx hz ht ht,
      ← th16 hSS hSa hTS hTa (LATTICE3.posetMeet_spec hSI hx hy).1 (LATTICE3.posetMeet_spec hSI hx hz).1
        (LATTICE3.posetMeet_spec hTI ht ht).1 (LATTICE3.posetMeet_spec hTI ht ht).1] at h
  exact (XTUPLE_0.th1 h).1

/-- `YELLOW10:66` — if `[:S, T:]` is distributive, then `T` is distributive. -/
theorem th66 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSS : LATTICE3.withSuprema S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTI : LATTICE3.withInfima T) (hTS : LATTICE3.withSuprema T) (hTa : ORDERS_2.isAntisymmetric T)
    (hPd : WAYBEL_1.isDistributive (prodRelStr S T)) :
    WAYBEL_1.isDistributive T := by
  intro x y z hx hy hz
  obtain ⟨s, hs⟩ := XBOOLE_0.th7 hSI.1
  have h := hPd (TARSKI.pair s x) (TARSKI.pair s y) (TARSKI.pair s z)
    (ZFMISC_1.th87.mpr ⟨hs, hx⟩) (ZFMISC_1.th87.mpr ⟨hs, hy⟩) (ZFMISC_1.th87.mpr ⟨hs, hz⟩)
  rw [← th16 hSS hSa hTS hTa hs hs hy hz,
      ← th15 hSI hSa hTI hTa hs (LATTICE3.posetJoin_spec hSS hs hs).1 hx (LATTICE3.posetJoin_spec hTS hy hz).1,
      ← th15 hSI hSa hTI hTa hs hs hx hy,
      ← th15 hSI hSa hTI hTa hs hs hx hz,
      ← th16 hSS hSa hTS hTa (LATTICE3.posetMeet_spec hSI hs hs).1 (LATTICE3.posetMeet_spec hSI hs hs).1
        (LATTICE3.posetMeet_spec hTI hx hy).1 (LATTICE3.posetMeet_spec hTI hx hz).1] at h
  exact (XTUPLE_0.th1 h).2

private theorem subsetMeet_singleton_directed {L : RelStr.{u}}
    (hI : LATTICE3.withInfima L) (hP : ORDERS_2.isPoset L)
    {x D : TarskiSet.{u}} (hx : x ∈ L.carrier) (hD : D ⊆ L.carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected L D) :
    YELLOW_4.subsetMeet L (TARSKI.singleton x) D ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isDirected L (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) := by
  constructor
  · obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    intro h0
    have hmem : LATTICE3.posetMeet L x d ∈ YELLOW_4.subsetMeet L (TARSKI.singleton x) D :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(LATTICE3.posetMeet_spec hI hx (hD d hdD)).1,
        x, d, hx, hD d hdD, (TARSKI.def1 x x).mpr rfl, hdD, rfl⟩
    rw [h0] at hmem; exact not_mem_empty _ hmem
  · intro a b _ _ ha hb
    obtain ⟨_, x1, d1, _, hd1L, hx1, hd1D, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp ha
    obtain ⟨_, x2, d2, _, hd2L, hx2, hd2D, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hb
    have h1 : x1 = x := (TARSKI.def1 x x1).mp hx1
    have h2 : x2 = x := (TARSKI.def1 x x2).mp hx2
    subst x1; subst x2
    obtain ⟨d, hdL, hdD, hd1d, hd2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
    have hm := LATTICE3.posetMeet_spec hI hx hdL
    have hm1 := LATTICE3.posetMeet_spec hI hx hd1L
    have hm2 := LATTICE3.posetMeet_spec hI hx hd2L
    refine ⟨LATTICE3.posetMeet L x d, hm.1,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hm.1, x, d, hx, hdL, (TARSKI.def1 x x).mpr rfl, hdD, rfl⟩,
      hm.2.2.2 _ hm1.1 hm1.2.1 (hP.2.1 _ d1 d hm1.1 hd1L hdL hm1.2.2.1 hd1d),
      hm.2.2.2 _ hm2.1 hm2.2.1 (hP.2.1 _ d2 d hm2.1 hd2L hdL hm2.2.2.1 hd2d)⟩

/-- Registration: `[:S, T:]` satisfies MC when `S` and `T` are meet-continuous Semilattices. -/
theorem prodRelStr_satisfying_MC {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSP : ORDERS_2.isPoset S) (hSmc : WAYBEL_2.isMeetContinuous S)
    (hTI : LATTICE3.withInfima T) (hTP : ORDERS_2.isPoset T) (hTmc : WAYBEL_2.isMeetContinuous T) :
    WAYBEL_2.isSatisfyingMC (prodRelStr S T) := by
  intro x D hxP hDP hDne hDdir
  obtain ⟨s, t, hsS, htT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun u hu => by
    obtain ⟨v, hv⟩ := (XTUPLE_0.def4 D u).mp hu; exact (ZFMISC_1.th87.mp (hDP _ hv)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun v hv => by
    obtain ⟨u, hu⟩ := (XTUPLE_0.def5 D v).mp hv; exact (ZFMISC_1.th87.mp (hDP _ hu)).2
  have ⟨hp1ne, hp2ne⟩ := YELLOW_3.th21 hDP hDne
  have ⟨hp1dir, hp2dir⟩ := YELLOW_3.th22 hDP hDdir
  have hex1 := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSmc.1 _ hp1sub hp1ne hp1dir
  have hex2 := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTmc.1 _ hp2sub hp2ne hp2dir
  have hexD : YELLOW_0.exSupOf D (prodRelStr S T) := (YELLOW_3.th41 hSP.2.2 hTP.2.2 hDP).mp ⟨hex1, hex2⟩
  have hsup1S : YELLOW_0.sup (XTUPLE_0.proj1 D) S ∈ S.carrier := (YELLOW_0.def9 hex1).1
  have hsup2T : YELLOW_0.sup (XTUPLE_0.proj2 D) T ∈ T.carrier := (YELLOW_0.def9 hex2).1
  have hsing_sub : TARSKI.singleton (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier := fun p hp =>
    (TARSKI.def1 _ p).mp hp ▸ hxP
  have hp1sing : XTUPLE_0.proj1 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton s := by
    apply TARSKI.th1; intro u; rw [XTUPLE_0.def4, TARSKI.def1]
    constructor
    · rintro ⟨v, hv⟩; exact (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hv)).1
    · rintro rfl; exact ⟨t, (TARSKI.def1 _ _).mpr rfl⟩
  have hp2sing : XTUPLE_0.proj2 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton t := by
    apply TARSKI.th1; intro v; rw [XTUPLE_0.def5, TARSKI.def1]
    constructor
    · rintro ⟨u, hu⟩; exact (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hu)).2
    · rintro rfl; exact ⟨s, (TARSKI.def1 _ _).mpr rfl⟩
  have h24 := th24 hSI hSP.2.2 hTI hTP.2.2 hsing_sub hDP
  rw [hp1sing, hp2sing] at h24
  have ⟨hm1ne, hm1dir⟩ := subsetMeet_singleton_directed hSI hSP hsS hp1sub hp1ne hp1dir
  have ⟨hm2ne, hm2dir⟩ := subsetMeet_singleton_directed hTI hTP htT hp2sub hp2ne hp2dir
  have hmsub : YELLOW_4.subsetMeet (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) D ⊆ (prodRelStr S T).carrier :=
    YELLOW_4.subsetMeet_sub _ _ _
  have hexM : YELLOW_0.exSupOf (YELLOW_4.subsetMeet (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) D) (prodRelStr S T) :=
    (YELLOW_3.th41 hSP.2.2 hTP.2.2 hmsub).mp
      ⟨by rw [h24.1]; exact (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSmc.1 _ (YELLOW_4.subsetMeet_sub _ _ _) hm1ne hm1dir,
       by rw [h24.2]; exact (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTmc.1 _ (YELLOW_4.subsetMeet_sub _ _ _) hm2ne hm2dir⟩
  rw [th5 hSP.2.2 hTP.2.2 hDP hexD, ← th15 hSI hSP.2.2 hTI hTP.2.2 hsS hsup1S htT hsup2T,
      hSmc.2 s _ hsS hp1sub hp1ne hp1dir, hTmc.2 t _ htT hp2sub hp2ne hp2dir,
      th5 hSP.2.2 hTP.2.2 hmsub hexM, h24.1, h24.2]

/-- `YELLOW10:67` — if `[:S, T:]` is meet-continuous, then `S` and `T` are meet-continuous. -/
theorem th67 {S T : RelStr.{u}}
    (hSI : LATTICE3.withInfima S) (hSP : ORDERS_2.isPoset S)
    (hTI : LATTICE3.withInfima T) (hTP : ORDERS_2.isPoset T)
    (hPmc : WAYBEL_2.isMeetContinuous (prodRelStr S T)) :
    WAYBEL_2.isMeetContinuous S ∧ WAYBEL_2.isMeetContinuous T := by
  have ⟨hSup, hTup⟩ := factors_upComplete_of_prod hSI.1 hTI.1 hSP.1 hSP.2.2 hTP.1 hTP.2.2 hPmc.1
  constructor
  · refine ⟨hSup, fun s D hsS hDS hDne hDdir => ?_⟩
    obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTI.1
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 D _ p).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDS u hu, (TARSKI.def1 t v).mp hv ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair d t) (h ▸ ZFMISC_1.th87.mpr ⟨hd, (TARSKI.def1 t t).mpr rfl⟩)
    have hTdir : WAYBEL_0.isDirected T (TARSKI.singleton t) := fun a b _ _ ha hb =>
      ⟨t, htT, (TARSKI.def1 t t).mpr rfl, (TARSKI.def1 t a).mp ha ▸ hTP.1 t htT, (TARSKI.def1 t b).mp hb ▸ hTP.1 t htT⟩
    have hPdir := YELLOW_3.prod_directed hDdir hTdir
    have hstP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
    have hmc := hPmc.2 (TARSKI.pair s t) P hstP hPsub hPne hPdir
    have hp1P : XTUPLE_0.proj1 P = D :=
      proj1_product (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl))
    have hp2P : XTUPLE_0.proj2 P = TARSKI.singleton t := proj2_product hDne
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (WAYBEL_0.th75 (YELLOW_3.prodRelStr_reflexive hSP.1 hTP.1) (YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2)).mp
        hPmc.1 P hPsub hPne hPdir
    have hD_ex : YELLOW_0.exSupOf D S := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup D hDS hDne hDdir
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair (YELLOW_0.sup D S) t := by
      rw [th5 hSP.2.2 hTP.2.2 hPsub hP_ex, hp1P, hp2P, (YELLOW_0.th39 hTP.1 hTP.2.2 htT).1]
    have hsing_sub : TARSKI.singleton (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier := fun p hp =>
      (TARSKI.def1 _ p).mp hp ▸ hstP
    have hp1sing : XTUPLE_0.proj1 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton s := by
      apply TARSKI.th1; intro u; rw [XTUPLE_0.def4, TARSKI.def1]
      exact ⟨fun ⟨_, hv⟩ => (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hv)).1, fun h => h ▸ ⟨t, (TARSKI.def1 _ _).mpr rfl⟩⟩
    have hp2sing : XTUPLE_0.proj2 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton t := by
      apply TARSKI.th1; intro v; rw [XTUPLE_0.def5, TARSKI.def1]
      exact ⟨fun ⟨_, hu⟩ => (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hu)).2, fun h => h ▸ ⟨s, (TARSKI.def1 _ _).mpr rfl⟩⟩
    have h24 := th24 hSI hSP.2.2 hTI hTP.2.2 hsing_sub hPsub
    rw [hp1sing, hp2sing, hp1P, hp2P] at h24
    have ⟨hm1ne, hm1dir⟩ := subsetMeet_singleton_directed hSI hSP hsS hDS hDne hDdir
    have ⟨hm2ne, hm2dir⟩ := subsetMeet_singleton_directed hTI hTP htT (fun _ hv => (TARSKI.def1 t _).mp hv ▸ htT)
      (fun h => not_mem_empty t (h ▸ (TARSKI.def1 t t).mpr rfl)) hTdir
    have hmsub := YELLOW_4.subsetMeet_sub (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) P
    have hexM : YELLOW_0.exSupOf (YELLOW_4.subsetMeet (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) P) (prodRelStr S T) :=
      (YELLOW_3.th41 hSP.2.2 hTP.2.2 hmsub).mp
        ⟨by rw [h24.1]; exact (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ (YELLOW_4.subsetMeet_sub _ _ _) hm1ne hm1dir,
         by rw [h24.2]; exact (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ (YELLOW_4.subsetMeet_sub _ _ _) hm2ne hm2dir⟩
    rw [hsupP, ← th15 hSI hSP.2.2 hTI hTP.2.2 hsS (YELLOW_0.def9 hD_ex).1 htT htT,
        th5 hSP.2.2 hTP.2.2 hmsub hexM, h24.1] at hmc
    exact (XTUPLE_0.th1 hmc).1
  · refine ⟨hTup, fun t D htT hDT hDne hDdir => ?_⟩
    obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSI.1
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (prodRelStr S T).carrier := fun p hp => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ D p).mp hp
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s u).mp hu ▸ hsS, hDT v hv⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      intro h; exact not_mem_empty (TARSKI.pair s d) (h ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 s s).mpr rfl, hd⟩)
    have hSdir : WAYBEL_0.isDirected S (TARSKI.singleton s) := fun a b _ _ ha hb =>
      ⟨s, hsS, (TARSKI.def1 s s).mpr rfl, (TARSKI.def1 s a).mp ha ▸ hSP.1 s hsS, (TARSKI.def1 s b).mp hb ▸ hSP.1 s hsS⟩
    have hPdir := YELLOW_3.prod_directed hSdir hDdir
    have hstP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
    have hmc := hPmc.2 (TARSKI.pair s t) P hstP hPsub hPne hPdir
    have hp1P : XTUPLE_0.proj1 P = TARSKI.singleton s := proj1_product hDne
    have hp2P : XTUPLE_0.proj2 P = D :=
      proj2_product (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl))
    have hP_ex : YELLOW_0.exSupOf P (prodRelStr S T) :=
      (WAYBEL_0.th75 (YELLOW_3.prodRelStr_reflexive hSP.1 hTP.1) (YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2)).mp
        hPmc.1 P hPsub hPne hPdir
    have hD_ex : YELLOW_0.exSupOf D T := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup D hDT hDne hDdir
    have hsupP : YELLOW_0.sup P (prodRelStr S T) = TARSKI.pair s (YELLOW_0.sup D T) := by
      rw [th5 hSP.2.2 hTP.2.2 hPsub hP_ex, hp1P, hp2P, (YELLOW_0.th39 hSP.1 hSP.2.2 hsS).1]
    have hsing_sub : TARSKI.singleton (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier := fun p hp =>
      (TARSKI.def1 _ p).mp hp ▸ hstP
    have hp1sing : XTUPLE_0.proj1 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton s := by
      apply TARSKI.th1; intro u; rw [XTUPLE_0.def4, TARSKI.def1]
      exact ⟨fun ⟨_, hv⟩ => (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hv)).1, fun h => h ▸ ⟨t, (TARSKI.def1 _ _).mpr rfl⟩⟩
    have hp2sing : XTUPLE_0.proj2 (TARSKI.singleton (TARSKI.pair s t)) = TARSKI.singleton t := by
      apply TARSKI.th1; intro v; rw [XTUPLE_0.def5, TARSKI.def1]
      exact ⟨fun ⟨_, hu⟩ => (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hu)).2, fun h => h ▸ ⟨s, (TARSKI.def1 _ _).mpr rfl⟩⟩
    have h24 := th24 hSI hSP.2.2 hTI hTP.2.2 hsing_sub hPsub
    rw [hp1sing, hp2sing, hp1P, hp2P] at h24
    have ⟨hm1ne, hm1dir⟩ := subsetMeet_singleton_directed hSI hSP hsS (fun _ hu => (TARSKI.def1 s _).mp hu ▸ hsS)
      (fun h => not_mem_empty s (h ▸ (TARSKI.def1 s s).mpr rfl)) hSdir
    have ⟨hm2ne, hm2dir⟩ := subsetMeet_singleton_directed hTI hTP htT hDT hDne hDdir
    have hmsub := YELLOW_4.subsetMeet_sub (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) P
    have hexM : YELLOW_0.exSupOf (YELLOW_4.subsetMeet (prodRelStr S T) (TARSKI.singleton (TARSKI.pair s t)) P) (prodRelStr S T) :=
      (YELLOW_3.th41 hSP.2.2 hTP.2.2 hmsub).mp
        ⟨by rw [h24.1]; exact (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ (YELLOW_4.subsetMeet_sub _ _ _) hm1ne hm1dir,
         by rw [h24.2]; exact (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ (YELLOW_4.subsetMeet_sub _ _ _) hm2ne hm2dir⟩
    rw [hsupP, ← th15 hSI hSP.2.2 hTI hTP.2.2 hsS hsS htT (YELLOW_0.def9 hD_ex).1,
        th5 hSP.2.2 hTP.2.2 hmsub hexM, h24.2] at hmc
    exact (XTUPLE_0.th1 hmc).2

/-- Registration: `[:S, T:]` satisfies the axiom of approximation. -/
theorem prodRelStr_satisfying_axiom_of_approximation {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S)
    (hSup : WAYBEL_0.isUpComplete S) (hSmc : WAYBEL_0.isMeetComplete S)
    (hSapp : WAYBEL_3.isSatisfyingAxiomOfApproximation S)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTP : ORDERS_2.isPoset T)
    (hTup : WAYBEL_0.isUpComplete T) (hTmc : WAYBEL_0.isMeetComplete T)
    (hTapp : WAYBEL_3.isSatisfyingAxiomOfApproximation T)
    (hSdir : ∀ s, s ∈ S.carrier → WAYBEL_3.waybelow S s ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected S (WAYBEL_3.waybelow S s))
    (hTdir : ∀ t, t ∈ T.carrier → WAYBEL_3.waybelow T t ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected T (WAYBEL_3.waybelow T t)) :
    WAYBEL_3.isSatisfyingAxiomOfApproximation (prodRelStr S T) := by
  have hSlb := lowerBounded_of_meetComplete hSne hSmc
  have hTlb := lowerBounded_of_meetComplete hTne hTmc
  intro x hxP
  obtain ⟨s, t, hsS, htT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  have hwbsub := WAYBEL_3.waybelow_sub (prodRelStr S T) (TARSKI.pair s t)
  have h1 := th46 hSP hSup hTP hTup hTlb hxP
  have h2 := th47 hSP hSup hSlb hTP hTup hxP
  rw [XTUPLE_0.fst_pair] at h1; rw [XTUPLE_0.snd_pair] at h2
  have hexP : YELLOW_0.exSupOf (WAYBEL_3.waybelow (prodRelStr S T) (TARSKI.pair s t)) (prodRelStr S T) :=
    (YELLOW_3.th41 hSP.2.2 hTP.2.2 hwbsub).mp
      ⟨by rw [h1]; exact (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ (WAYBEL_3.waybelow_sub S s) (hSdir s hsS).1 (hSdir s hsS).2,
       by rw [h2]; exact (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ (WAYBEL_3.waybelow_sub T t) (hTdir t htT).1 (hTdir t htT).2⟩
  rw [th5 hSP.2.2 hTP.2.2 hwbsub hexP, h1, h2, ← hSapp s hsS, ← hTapp t htT]

/-- Registration: `[:S, T:]` is continuous when `S` and `T` are continuous `/\-complete` posets. -/
theorem prodRelStr_continuous {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S)
    (hSmc : WAYBEL_0.isMeetComplete S) (hSc : WAYBEL_3.isContinuous S)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTP : ORDERS_2.isPoset T)
    (hTmc : WAYBEL_0.isMeetComplete T) (hTc : WAYBEL_3.isContinuous T) :
    WAYBEL_3.isContinuous (prodRelStr S T) := by
  refine ⟨fun x hxP => ?_, prod_upComplete_of_factors hSP.1 hSP.2.2 hSc.2.1 hTP.1 hTP.2.2 hTc.2.1,
    prodRelStr_satisfying_axiom_of_approximation hSne hSP hSc.2.1 hSmc hSc.2.2 hTne hTP hTc.2.1 hTmc hTc.2.2 hSc.1 hTc.1⟩
  obtain ⟨s, t, hsS, htT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  rw [← th44 hSP hSc.2.1 hTP hTc.2.1 hsS htT]
  constructor
  · obtain ⟨u, hu⟩ := XBOOLE_0.th7 (hSc.1 s hsS).1
    obtain ⟨v, hv⟩ := XBOOLE_0.th7 (hTc.1 t htT).1
    intro h0; exact not_mem_empty (TARSKI.pair u v) (h0 ▸ ZFMISC_1.th87.mpr ⟨hu, hv⟩)
  · exact YELLOW_3.prod_directed (hSc.1 s hsS).2 (hTc.1 t htT).2

/-- `YELLOW10:68` — if `[:S, T:]` is continuous, then `S` and `T` are continuous. -/
theorem th68 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S)
    (hSup : WAYBEL_0.isUpComplete S) (hSlb : YELLOW_0.isLowerBounded S)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTP : ORDERS_2.isPoset T)
    (hTup : WAYBEL_0.isUpComplete T) (hTlb : YELLOW_0.isLowerBounded T)
    (hPc : WAYBEL_3.isContinuous (prodRelStr S T)) :
    WAYBEL_3.isContinuous S ∧ WAYBEL_3.isContinuous T := by
  have hPr := YELLOW_3.prodRelStr_reflexive hSP.1 hTP.1
  have hPa := YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2
  constructor
  · refine ⟨fun s hsS => ?_, hSup, fun s hsS => ?_⟩
    · obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPc.1 _ hxP
      have hp1 := th46 hSP hSup hTP hTup hTlb hxP
      rw [XTUPLE_0.fst_pair] at hp1
      rw [← hp1]
      exact ⟨(YELLOW_3.th21 (WAYBEL_3.waybelow_sub _ _) hne).1,
             (YELLOW_3.th22 (WAYBEL_3.waybelow_sub _ _) hdir).1⟩
    · obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPc.1 _ hxP
      have hwbsub := WAYBEL_3.waybelow_sub (prodRelStr S T) (TARSKI.pair s t)
      have hexP := (WAYBEL_0.th75 hPr hPa).mp hPc.2.1 _ hwbsub hne hdir
      have hEq := hPc.2.2 _ hxP
      rw [th5 hSP.2.2 hTP.2.2 hwbsub hexP] at hEq
      have h1 := (XTUPLE_0.th1 hEq).1
      have hp1 := th46 hSP hSup hTP hTup hTlb hxP
      rw [XTUPLE_0.fst_pair] at hp1
      rw [hp1] at h1
      exact h1
  · refine ⟨fun t htT => ?_, hTup, fun t htT => ?_⟩
    · obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPc.1 _ hxP
      have hp2 := th47 hSP hSup hSlb hTP hTup hxP
      rw [XTUPLE_0.snd_pair] at hp2
      rw [← hp2]
      exact ⟨(YELLOW_3.th21 (WAYBEL_3.waybelow_sub _ _) hne).2,
             (YELLOW_3.th22 (WAYBEL_3.waybelow_sub _ _) hdir).2⟩
    · obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPc.1 _ hxP
      have hwbsub := WAYBEL_3.waybelow_sub (prodRelStr S T) (TARSKI.pair s t)
      have hexP := (WAYBEL_0.th75 hPr hPa).mp hPc.2.1 _ hwbsub hne hdir
      have hEq := hPc.2.2 _ hxP
      rw [th5 hSP.2.2 hTP.2.2 hwbsub hexP] at hEq
      have h2 := (XTUPLE_0.th1 hEq).2
      have hp2 := th47 hSP hSup hSlb hTP hTup hxP
      rw [XTUPLE_0.snd_pair] at hp2
      rw [hp2] at h2
      exact h2

/-- Registration: `[:S, T:]` satisfies axiom K. -/
theorem prodRelStr_satisfying_axiom_K {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S) (hSlb : YELLOW_0.isLowerBounded S)
    (hSK : WAYBEL_8.isSatisfyingAxiomK S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T) (hTlb : YELLOW_0.isLowerBounded T)
    (hTK : WAYBEL_8.isSatisfyingAxiomK T)
    (hSdir : ∀ s, s ∈ S.carrier → WAYBEL_8.compactbelow S s ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected S (WAYBEL_8.compactbelow S s))
    (hTdir : ∀ t, t ∈ T.carrier → WAYBEL_8.compactbelow T t ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected T (WAYBEL_8.compactbelow T t)) :
    WAYBEL_8.isSatisfyingAxiomK (prodRelStr S T) := by
  intro x hxP
  obtain ⟨s, t, hsS, htT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  have hcbsub : WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier :=
    fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hcbS : WAYBEL_8.compactbelow S s ⊆ S.carrier := fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hcbT : WAYBEL_8.compactbelow T t ⊆ T.carrier := fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  have h1 := th52 hSP hSup hTP hTup hTlb hxP
  have h2 := th53 hSP hSup hSlb hTP hTup hxP
  rw [XTUPLE_0.fst_pair] at h1; rw [XTUPLE_0.snd_pair] at h2
  have hexP : YELLOW_0.exSupOf (WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t)) (prodRelStr S T) :=
    (YELLOW_3.th41 hSP.2.2 hTP.2.2 hcbsub).mp
      ⟨by rw [h1]; exact (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup _ hcbS (hSdir s hsS).1 (hSdir s hsS).2,
       by rw [h2]; exact (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ hcbT (hTdir t htT).1 (hTdir t htT).2⟩
  rw [th5 hSP.2.2 hTP.2.2 hcbsub hexP, h1, h2, ← hSK s hsS, ← hTK t htT]

/-- Registration: `[:S, T:]` is algebraic when `S` and `T` are algebraic lower-bounded posets. -/
theorem prodRelStr_algebraic {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSlb : YELLOW_0.isLowerBounded S) (hSalg : WAYBEL_8.isAlgebraic S)
    (hTP : ORDERS_2.isPoset T) (hTlb : YELLOW_0.isLowerBounded T) (hTalg : WAYBEL_8.isAlgebraic T) :
    WAYBEL_8.isAlgebraic (prodRelStr S T) := by
  refine ⟨fun x hxP => ?_, prod_upComplete_of_factors hSP.1 hSP.2.2 hSalg.2.1 hTP.1 hTP.2.2 hTalg.2.1,
    prodRelStr_satisfying_axiom_K hSP hSalg.2.1 hSlb hSalg.2.2 hTP hTalg.2.1 hTlb hTalg.2.2 hSalg.1 hTalg.1⟩
  obtain ⟨s, t, hsS, htT, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier x).mp hxP
  rw [← th50 hSP hSalg.2.1 hTP hTalg.2.1 hsS htT]
  constructor
  · obtain ⟨u, hu⟩ := XBOOLE_0.th7 (hSalg.1 s hsS).1
    obtain ⟨v, hv⟩ := XBOOLE_0.th7 (hTalg.1 t htT).1
    intro h0; exact not_mem_empty (TARSKI.pair u v) (h0 ▸ ZFMISC_1.th87.mpr ⟨hu, hv⟩)
  · exact YELLOW_3.prod_directed (hSalg.1 s hsS).2 (hTalg.1 t htT).2

/-- `YELLOW10:69` (`Th69`) — if `[:S, T:]` is algebraic, then `S` and `T` are algebraic. -/
theorem th69 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S) (hSlb : YELLOW_0.isLowerBounded S)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTP : ORDERS_2.isPoset T) (hTlb : YELLOW_0.isLowerBounded T)
    (hPalg : WAYBEL_8.isAlgebraic (prodRelStr S T)) :
    WAYBEL_8.isAlgebraic S ∧ WAYBEL_8.isAlgebraic T := by
  have ⟨hSup, hTup⟩ := factors_upComplete_of_prod hSne hTne hSP.1 hSP.2.2 hTP.1 hTP.2.2 hPalg.2.1
  have hPr := YELLOW_3.prodRelStr_reflexive hSP.1 hTP.1
  have hPa := YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2
  constructor
  · refine ⟨fun s hsS => ?_, hSup, fun s hsS => ?_⟩
    · obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPalg.1 _ hxP
      have hp1 := th52 hSP hSup hTP hTup hTlb hxP
      rw [XTUPLE_0.fst_pair] at hp1
      have hcbsub : WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier :=
        fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
      rw [← hp1]
      exact ⟨(YELLOW_3.th21 hcbsub hne).1, (YELLOW_3.th22 hcbsub hdir).1⟩
    · obtain ⟨t, htT⟩ := XBOOLE_0.th7 hTne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPalg.1 _ hxP
      have hcbsub : WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier :=
        fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
      have hexP := (WAYBEL_0.th75 hPr hPa).mp hPalg.2.1 _ hcbsub hne hdir
      have hEq := hPalg.2.2 _ hxP
      rw [th5 hSP.2.2 hTP.2.2 hcbsub hexP] at hEq
      have h1 := (XTUPLE_0.th1 hEq).1
      have hp1 := th52 hSP hSup hTP hTup hTlb hxP
      rw [XTUPLE_0.fst_pair] at hp1
      rw [hp1] at h1
      exact h1
  · refine ⟨fun t htT => ?_, hTup, fun t htT => ?_⟩
    · obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPalg.1 _ hxP
      have hp2 := th53 hSP hSup hSlb hTP hTup hxP
      rw [XTUPLE_0.snd_pair] at hp2
      have hcbsub : WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier :=
        fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
      rw [← hp2]
      exact ⟨(YELLOW_3.th21 hcbsub hne).2, (YELLOW_3.th22 hcbsub hdir).2⟩
    · obtain ⟨s, hsS⟩ := XBOOLE_0.th7 hSne
      have hxP : TARSKI.pair s t ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hsS, htT⟩
      have ⟨hne, hdir⟩ := hPalg.1 _ hxP
      have hcbsub : WAYBEL_8.compactbelow (prodRelStr S T) (TARSKI.pair s t) ⊆ (prodRelStr S T).carrier :=
        fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
      have hexP := (WAYBEL_0.th75 hPr hPa).mp hPalg.2.1 _ hcbsub hne hdir
      have hEq := hPalg.2.2 _ hxP
      rw [th5 hSP.2.2 hTP.2.2 hcbsub hexP] at hEq
      have h2 := (XTUPLE_0.th1 hEq).2
      have hp2 := th53 hSP hSup hSlb hTP hTup hxP
      rw [XTUPLE_0.snd_pair] at hp2
      rw [hp2] at h2
      exact h2

/-- Registration: `[:S, T:]` is arithmetic when `S` and `T` are arithmetic lower-bounded LATTICEs. -/
theorem prodRelStr_arithmetic {S T : RelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSlb : YELLOW_0.isLowerBounded S) (hSar : WAYBEL_8.isArithmetic S)
    (hTL : WAYBEL_0.isLATTICE T) (hTlb : YELLOW_0.isLowerBounded T) (hTar : WAYBEL_8.isArithmetic T) :
    WAYBEL_8.isArithmetic (prodRelStr S T) := by
  have hSI := hSL.1
  have hSP := hSL.2.2
  have hTI := hTL.1
  have hTP := hTL.2.2
  have hPI := YELLOW_3.prodRelStr_withInfima hSI hTI
  have hPa := YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2
  refine ⟨prodRelStr_algebraic hSP hSlb hSar.1 hTP hTlb hTar.1, fun x y hxC hyC _ => ?_⟩
  have ⟨hxP, hxcomp⟩ := WAYBEL_8.mem_CompactSublatt.mp hxC
  have ⟨hyP, hycomp⟩ := WAYBEL_8.mem_CompactSublatt.mp hyC
  have ⟨hx1c, hx2c⟩ := th22 hSP.1 hSP.2.2 hSar.1.2.1 hTP.1 hTP.2.2 hTar.1.2.1 hxP hxcomp
  have ⟨hy1c, hy2c⟩ := th22 hSP.1 hSP.2.2 hSar.1.2.1 hTP.1 hTP.2.2 hTar.1.2.1 hyP hycomp
  have ⟨hx1S, hx2T, _⟩ := pair_mem_prod hxP
  have ⟨hy1S, hy2T, _⟩ := pair_mem_prod hyP
  have hex1 := (YELLOW_0.th21 hSI.1 hSP.2.2).mp hSI _ _ hx1S hy1S
  have hex2 := (YELLOW_0.th21 hTI.1 hTP.2.2).mp hTI _ _ hx2T hy2T
  have hm1C := hSar.2 _ _ (WAYBEL_8.mem_CompactSublatt.mpr ⟨hx1S, hx1c⟩) (WAYBEL_8.mem_CompactSublatt.mpr ⟨hy1S, hy1c⟩) hex1
  have hm2C := hTar.2 _ _ (WAYBEL_8.mem_CompactSublatt.mpr ⟨hx2T, hx2c⟩) (WAYBEL_8.mem_CompactSublatt.mpr ⟨hy2T, hy2c⟩) hex2
  rw [YELLOW_0.th40 hSP.2.2 hSI hx1S hy1S] at hm1C
  rw [YELLOW_0.th40 hTP.2.2 hTI hx2T hy2T] at hm2C
  have hm1c := (WAYBEL_8.mem_CompactSublatt.mp hm1C).2
  have hm2c := (WAYBEL_8.mem_CompactSublatt.mp hm2C).2
  rw [YELLOW_0.th40 hPa hPI hxP hyP]
  have hmP := (LATTICE3.posetMeet_spec hPI hxP hyP).1
  refine WAYBEL_8.mem_CompactSublatt.mpr ⟨hmP, th23 hSP hSar.1.2.1 hTP hTar.1.2.1 hmP ?_ ?_⟩
  · rw [(th13 hSI hSP.2.2 hTI hTP.2.2 hxP hyP).1]; exact hm1c
  · rw [(th13 hSI hSP.2.2 hTI hTP.2.2 hxP hyP).2]; exact hm2c

/-- `YELLOW10:70` — if `[:S, T:]` is arithmetic, then `S` and `T` are arithmetic. -/
theorem th70 {S T : RelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSlb : YELLOW_0.isLowerBounded S)
    (hTL : WAYBEL_0.isLATTICE T) (hTlb : YELLOW_0.isLowerBounded T)
    (hPar : WAYBEL_8.isArithmetic (prodRelStr S T)) :
    WAYBEL_8.isArithmetic S ∧ WAYBEL_8.isArithmetic T := by
  have hSI := hSL.1
  have hSP := hSL.2.2
  have hTI := hTL.1
  have hTP := hTL.2.2
  have hPI := YELLOW_3.prodRelStr_withInfima hSI hTI
  have hPa := YELLOW_3.prodRelStr_antisymmetric hSP.2.2 hTP.2.2
  have ⟨hSalg, hTalg⟩ := th69 hSI.1 hSP hSlb hTI.1 hTP hTlb hPar.1
  have hbotS : YELLOW_0.Bottom S ∈ S.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hSlb hSP.2.2).1).1
  have hbotT : YELLOW_0.Bottom T ∈ T.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hTlb hTP.2.2).1).1
  have hbotSc : WAYBEL_3.isCompact S (YELLOW_0.Bottom S) := fun D hDS hDne _ _ => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDS d hdD, hdD, YELLOW_0.th44 hSlb hSP.2.2 (hDS d hdD)⟩
  have hbotTc : WAYBEL_3.isCompact T (YELLOW_0.Bottom T) := fun D hDT hDne _ _ => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDT d hdD, hdD, YELLOW_0.th44 hTlb hTP.2.2 (hDT d hdD)⟩
  constructor
  · refine ⟨hSalg, fun x y hxC hyC _ => ?_⟩
    have ⟨hxS, hxc⟩ := WAYBEL_8.mem_CompactSublatt.mp hxC
    have ⟨hyS, hyc⟩ := WAYBEL_8.mem_CompactSublatt.mp hyC
    have hpxP : TARSKI.pair x (YELLOW_0.Bottom T) ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hxS, hbotT⟩
    have hpyP : TARSKI.pair y (YELLOW_0.Bottom T) ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hyS, hbotT⟩
    have hpxC : TARSKI.pair x (YELLOW_0.Bottom T) ∈ (WAYBEL_8.CompactSublatt (prodRelStr S T)).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hpxP, (th19 hSP hSalg.2.1 hTP hTalg.2.1 hxS hxS hbotT hbotT).mpr ⟨hxc, hbotTc⟩⟩
    have hpyC : TARSKI.pair y (YELLOW_0.Bottom T) ∈ (WAYBEL_8.CompactSublatt (prodRelStr S T)).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hpyP, (th19 hSP hSalg.2.1 hTP hTalg.2.1 hyS hyS hbotT hbotT).mpr ⟨hyc, hbotTc⟩⟩
    have hexP := (YELLOW_0.th21 hPI.1 hPa).mp hPI _ _ hpxP hpyP
    have hmC := hPar.2 _ _ hpxC hpyC hexP
    rw [YELLOW_0.th40 hPa hPI hpxP hpyP] at hmC
    have ⟨hmP, hmc⟩ := WAYBEL_8.mem_CompactSublatt.mp hmC
    have h1 := (th22 hSP.1 hSP.2.2 hSalg.2.1 hTP.1 hTP.2.2 hTalg.2.1 hmP hmc).1
    rw [(th13 hSI hSP.2.2 hTI hTP.2.2 hpxP hpyP).1, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at h1
    rw [YELLOW_0.th40 hSP.2.2 hSI hxS hyS]
    exact WAYBEL_8.mem_CompactSublatt.mpr ⟨(LATTICE3.posetMeet_spec hSI hxS hyS).1, h1⟩
  · refine ⟨hTalg, fun x y hxC hyC _ => ?_⟩
    have ⟨hxT, hxc⟩ := WAYBEL_8.mem_CompactSublatt.mp hxC
    have ⟨hyT, hyc⟩ := WAYBEL_8.mem_CompactSublatt.mp hyC
    have hpxP : TARSKI.pair (YELLOW_0.Bottom S) x ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hbotS, hxT⟩
    have hpyP : TARSKI.pair (YELLOW_0.Bottom S) y ∈ (prodRelStr S T).carrier := ZFMISC_1.th87.mpr ⟨hbotS, hyT⟩
    have hpxC : TARSKI.pair (YELLOW_0.Bottom S) x ∈ (WAYBEL_8.CompactSublatt (prodRelStr S T)).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hpxP, (th19 hSP hSalg.2.1 hTP hTalg.2.1 hbotS hbotS hxT hxT).mpr ⟨hbotSc, hxc⟩⟩
    have hpyC : TARSKI.pair (YELLOW_0.Bottom S) y ∈ (WAYBEL_8.CompactSublatt (prodRelStr S T)).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hpyP, (th19 hSP hSalg.2.1 hTP hTalg.2.1 hbotS hbotS hyT hyT).mpr ⟨hbotSc, hyc⟩⟩
    have hexP := (YELLOW_0.th21 hPI.1 hPa).mp hPI _ _ hpxP hpyP
    have hmC := hPar.2 _ _ hpxC hpyC hexP
    rw [YELLOW_0.th40 hPa hPI hpxP hpyP] at hmC
    have ⟨hmP, hmc⟩ := WAYBEL_8.mem_CompactSublatt.mp hmC
    have h2 := (th22 hSP.1 hSP.2.2 hSalg.2.1 hTP.1 hTP.2.2 hTalg.2.1 hmP hmc).2
    rw [(th13 hSI hSP.2.2 hTI hTP.2.2 hpxP hpyP).2, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at h2
    rw [YELLOW_0.th40 hTP.2.2 hTI hxT hyT]
    exact WAYBEL_8.mem_CompactSublatt.mpr ⟨(LATTICE3.posetMeet_spec hTI hxT hyT).1, h2⟩

end YELLOW10
