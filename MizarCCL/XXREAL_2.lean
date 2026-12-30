module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XBOOLE_1
public import MizarCCL.SETFAM_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_1
public import MizarCCL.RAT_1
public import MizarCCL.MEMBERED
public import MizarCCL.XXREAL_1
public import MizarCCL.CARD_2

/-!
# Supremum and Infimum of Subsets of Extended Real Numbers

1–1 Lean rendering of Mizar article `XXREAL_2`
(`vendor/mml/xxreal_2.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 68 in `mizarccl_translation_order.yaml`).

Covers:
- All 96 theorems (`th1`–`th96`, zero canceled slots);
- All 12 definitions (`def1`–`def12`: `isUpperBound`, `isLowerBound`, `sup`,
  `inf`, `isLeftEnd`, `isRightEnd`, `min`, `max`, `isBoundedBelow`,
  `isBoundedAbove`, `isRealBounded`, `isInterval`);
- Scheme `sch_FinInter`;
- All 6 local lemmas (`lm1`–`lm6`);
- All cluster registrations (finiteness, endpoints, boundedness, realness of
  sup/inf/min/max, intervals).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

namespace XXREAL_2

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private noncomputable def sepSet (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

private theorem sepSet_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sepSet A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : XREAL_0.isReal i :=
  NUMBERS.th15 i ((INT_1.def2 i).mp hi)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  (INT_1.def2 n).mpr (NUMBERS.th17 n ((ORDINAL1.def12 n).mp hn))

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  nat_isReal ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal FUNCT_3.one :=
  nat_isReal ARYTM_3.lm2

private theorem ext_le_total {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected ha hb

private theorem not_le_iff_lt {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : ¬ a ≤ᵉ b ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases ext_le_total ha hb with hle | hge
    · exact (h hle).elim
    · exact ⟨hge, fun heq => h (heq.symm ▸ XXREAL_0.le_refl ha)⟩
  · intro ⟨hba, hne⟩ hab
    exact hne (XXREAL_0.th1 hb ha hba hab)

private theorem not_lt_iff_le {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : ¬ a <ᵉ b ↔ b ≤ᵉ a := by
  constructor
  · intro h
    rcases ext_le_total ha hb with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact XXREAL_0.le_refl hb
      · exact (h ⟨hab, heq⟩).elim
    · exact hba
  · intro hba ⟨hab, hne⟩
    exact hne (XXREAL_0.th1 ha hb hab hba)

private theorem lt_trans_le {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 ha hb h1.1 (heq ▸ h2))⟩

private theorem le_trans_lt {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1 h2.1, fun heq =>
    h2.2 (XXREAL_0.th1 hb hc h2.1 (heq ▸ h1))⟩

private theorem lt_trans {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  lt_trans_le ha hb hc h1 h2.1

private theorem min_eq_left {a b : TarskiSet.{u}} (h : a ≤ᵉ b) : XXREAL_0.min a b = a := by
  unfold XXREAL_0.min; exact ite_eq_left h

private theorem min_eq_right {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h : b ≤ᵉ a) : XXREAL_0.min a b = b := by
  unfold XXREAL_0.min; by_cases hab : a ≤ᵉ b
  · rw [ite_eq_left hab]; exact XXREAL_0.th1 ha hb hab h
  · rw [ite_eq_right hab]

private theorem max_eq_left {a b : TarskiSet.{u}} (h : b ≤ᵉ a) : XXREAL_0.max a b = a := by
  unfold XXREAL_0.max; exact ite_eq_left h

private theorem max_eq_right {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h : a ≤ᵉ b) : XXREAL_0.max a b = b := by
  unfold XXREAL_0.max; by_cases hba : b ≤ᵉ a
  · rw [ite_eq_left hba]; exact XXREAL_0.th1 ha hb h hba
  · rw [ite_eq_right hba]

private theorem min_le_left {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : XXREAL_0.min a b ≤ᵉ a := by
  rcases ext_le_total ha hb with h | h
  · rw [min_eq_left h]; exact XXREAL_0.le_refl ha
  · rw [min_eq_right ha hb h]; exact h

private theorem min_le_right {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : XXREAL_0.min a b ≤ᵉ b := by
  rcases ext_le_total ha hb with h | h
  · rw [min_eq_left h]; exact h
  · rw [min_eq_right ha hb h]; exact XXREAL_0.le_refl hb

private theorem le_min_iff {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c) :
    c ≤ᵉ XXREAL_0.min a b ↔ c ≤ᵉ a ∧ c ≤ᵉ b := by
  constructor
  · intro h
    exact ⟨XXREAL_0.th2 hc (XXREAL_0.min_isExtReal ha hb) ha h (min_le_left ha hb),
           XXREAL_0.th2 hc (XXREAL_0.min_isExtReal ha hb) hb h (min_le_right ha hb)⟩
  · rintro ⟨h1, h2⟩
    rcases ext_le_total ha hb with h | h
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right ha hb h]; exact h2

private theorem le_max_left {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : a ≤ᵉ XXREAL_0.max a b := by
  rcases ext_le_total ha hb with h | h
  · rw [max_eq_right ha hb h]; exact h
  · rw [max_eq_left h]; exact XXREAL_0.le_refl ha

private theorem le_max_right {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : b ≤ᵉ XXREAL_0.max a b := by
  rcases ext_le_total ha hb with h | h
  · rw [max_eq_right ha hb h]; exact XXREAL_0.le_refl hb
  · rw [max_eq_left h]; exact h

private theorem max_le_iff {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c) :
    XXREAL_0.max a b ≤ᵉ c ↔ a ≤ᵉ c ∧ b ≤ᵉ c := by
  constructor
  · intro h
    exact ⟨XXREAL_0.th2 ha (XXREAL_0.max_isExtReal ha hb) hc (le_max_left ha hb) h,
           XXREAL_0.th2 hb (XXREAL_0.max_isExtReal ha hb) hc (le_max_right ha hb) h⟩
  · rintro ⟨h1, h2⟩
    rcases ext_le_total ha hb with h | h
    · rw [max_eq_right ha hb h]; exact h2
    · rw [max_eq_left h]; exact h1

-- ============================================================
-- Scheme FinInter
-- ============================================================

/-- `XXREAL_2:sch FinInter`: any image of `{i ∈ INT | m ≤ i ≤ n ∧ P i}` is finite. -/
theorem sch_FinInter {m n : TarskiSet.{u}}
    (hm : INT_1.isInteger m) (hn : INT_1.isInteger n)
    (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∀ S : TarskiSet.{u},
      (∀ z, z ∈ S ↔ ∃ i, i ∈ NUMBERS.INT ∧ m ≤ᵉ i ∧ i ≤ᵉ n ∧ P i ∧ z = F i) →
      FINSET_1.isFinite S := by
  intro S hS
  by_cases hmn : m ≤ᵉ n
  · have hd_nat : ORDINAL1.isNatural (n -ᶜ m) := (ORDINAL1.def12 _).mpr (INT_1.th5 hn hm hmn)
    have hsucc_fin : FINSET_1.isFinite (ORDINAL1.succ (n -ᶜ m)) :=
      (CARD_1.th39 (NAT_1.th38 hd_nat ▸ NAT_1.add_isNatural hd_nat ARYTM_3.lm2)).1
    obtain ⟨g, hg, hgdom, hgval⟩ :=
      FUNCT_1.sch_Lambda (ORDINAL1.succ (n -ᶜ m)) (fun k => F (m +ᶜ k))
    have hsub : S ⊆ RELAT_1.rng g := fun z hz => by
      obtain ⟨i, hiI, hmi, hin, _, rfl⟩ := (hS z).mp hz
      have hi : INT_1.isInteger i := (INT_1.def2 i).mpr hiI
      have hk_nat : ORDINAL1.isNatural (i -ᶜ m) := (ORDINAL1.def12 _).mpr (INT_1.th5 hi hm hmi)
      have hkle : i -ᶜ m ≤ᵉ n -ᶜ m :=
        (XREAL_1.th9 (int_isReal hi) (int_isReal hn) (int_isReal hm)).mp hin
      have hk_mem : i -ᶜ m ∈ ORDINAL1.succ (n -ᶜ m) := by
        have hsub_nat : i -ᶜ m ⊆ n -ᶜ m := (NAT_1.th39 hk_nat hd_nat).mp hkle
        rw [ORDINAL1.succ_def, XBOOLE_0.def3]
        rcases ORDINAL1.th14 (NAT_1.nat_isOrdinal hk_nat) (NAT_1.nat_isOrdinal hd_nat) with h | h | h
        · exact Or.inl h
        · exact Or.inr ((TARSKI.def1 _ _).mpr h)
        · exact (ORDINAL1.th5 (hsub_nat _ h) (fun _ hx => hx)).elim
      have hmk : m +ᶜ (i -ᶜ m) = i := by
        rw [XCMPLX_0.add_comm (rC (int_isReal hm)) (XCMPLX_0.sub_isComplex (rC (int_isReal hi)) (rC (int_isReal hm))),
            ← XCMPLX_1.th27 (rC (int_isReal hi)) (rC (int_isReal hm))]
      refine (FUNCT_1.def3 hg.2).mpr ⟨i -ᶜ m, hgdom.symm ▸ hk_mem, ?_⟩
      rw [hgval _ hk_mem, hmk]
    exact FINSET_1.th1 hsub (FINSET_1.th8 hg (hgdom.symm ▸ hsucc_fin))
  · have hemp : S = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
      obtain ⟨i, hiI, hmi, hin, _, _⟩ := (hS z).mp hz
      exact hmn (XXREAL_0.th2 (rE (int_isReal hm)) (rE (int_isReal ((INT_1.def2 i).mpr hiI)))
        (rE (int_isReal hn)) hmi hin)
    rw [hemp]; exact (CARD_1.th39 ORDINAL1.empty_isNatural).1

-- ============================================================
-- Definitions def1–def12
-- ============================================================

/-- `XXREAL_2:def 1` (`Def1`): `x` is an upper bound of `X`. -/
def isUpperBound (X x : TarskiSet.{u}) : Prop :=
  XXREAL_0.isExtReal x ∧ ∀ y, y ∈ X → y ≤ᵉ x

/-- `XXREAL_2:def 2` (`Def2`): `x` is a lower bound of `X`. -/
def isLowerBound (X x : TarskiSet.{u}) : Prop :=
  XXREAL_0.isExtReal x ∧ ∀ y, y ∈ X → x ≤ᵉ y

theorem def1 {X x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isUpperBound X x ↔ ∀ y, y ∈ X → y ≤ᵉ x :=
  ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem def2 {X x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isLowerBound X x ↔ ∀ y, y ∈ X → x ≤ᵉ y :=
  ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem sup_exists_aux {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    ∃ s, XXREAL_0.isExtReal s ∧ isUpperBound X s ∧ ∀ u, isUpperBound X u → s ≤ᵉ u := by
  obtain ⟨s, hs, h1, h2⟩ := XXREAL_1.sch_Conti (fun r => r ∈ X) (fun u => isUpperBound X u)
    (fun r u _ _ hr hu => hu.2 r hr)
  exact ⟨s, hs, ⟨hs, fun y hy => h1 y (hX y hy) hy⟩, fun u hu => h2 u hu.1 hu⟩

/-- `XXREAL_2:def 3` (`Def3`): supremum `sup X` of an ext-real-membered set `X`. -/
noncomputable def sup (X : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : MEMBERED.isExtRealMembered X then Classical.choose (sup_exists_aux h)
  else XXREAL_0.negInfty

theorem sup_isExtReal (X : TarskiSet.{u}) : XXREAL_0.isExtReal (sup X) := by
  unfold sup; split
  · rename_i h; exact (Classical.choose_spec (sup_exists_aux h)).1
  · exact XXREAL_0.negInfty_isExtReal

theorem def3_spec {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    isUpperBound X (sup X) ∧ ∀ u, isUpperBound X u → sup X ≤ᵉ u := by
  unfold sup; rw [dite_eq_left hX]
  exact (Classical.choose_spec (sup_exists_aux hX)).2

theorem def3 {X s : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hs : XXREAL_0.isExtReal s) :
    s = sup X ↔ isUpperBound X s ∧ ∀ u, isUpperBound X u → s ≤ᵉ u := by
  constructor
  · rintro rfl; exact def3_spec hX
  · rintro ⟨h1, h2⟩
    have ⟨hs1, hs2⟩ := def3_spec hX
    exact XXREAL_0.th1 hs (sup_isExtReal X) (h2 (sup X) hs1) (hs2 s h1)

theorem inf_exists_aux {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    ∃ s, XXREAL_0.isExtReal s ∧ isLowerBound X s ∧ ∀ l, isLowerBound X l → l ≤ᵉ s := by
  obtain ⟨s, hs, h1, h2⟩ := XXREAL_1.sch_Conti (fun l => isLowerBound X l) (fun r => r ∈ X)
    (fun l r _ _ hl hr => hl.2 r hr)
  exact ⟨s, hs, ⟨hs, fun y hy => h2 y (hX y hy) hy⟩, fun l hl => h1 l hl.1 hl⟩

/-- `XXREAL_2:def 4` (`Def4`): infimum `inf X` of an ext-real-membered set `X`. -/
noncomputable def inf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : MEMBERED.isExtRealMembered X then Classical.choose (inf_exists_aux h)
  else XXREAL_0.posInfty

theorem inf_isExtReal (X : TarskiSet.{u}) : XXREAL_0.isExtReal (inf X) := by
  unfold inf; split
  · rename_i h; exact (Classical.choose_spec (inf_exists_aux h)).1
  · exact XXREAL_0.posInfty_isExtReal

theorem def4_spec {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    isLowerBound X (inf X) ∧ ∀ l, isLowerBound X l → l ≤ᵉ inf X := by
  unfold inf; rw [dite_eq_left hX]
  exact (Classical.choose_spec (inf_exists_aux hX)).2

theorem def4 {X s : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hs : XXREAL_0.isExtReal s) :
    s = inf X ↔ isLowerBound X s ∧ ∀ l, isLowerBound X l → l ≤ᵉ s := by
  constructor
  · rintro rfl; exact def4_spec hX
  · rintro ⟨h1, h2⟩
    have ⟨hi1, hi2⟩ := def4_spec hX
    exact XXREAL_0.th1 hs (inf_isExtReal X) (hi2 s h1) (h2 (inf X) hi1)

/-- `XXREAL_2:def 5` (`Def5`): `X` has a left endpoint (`inf X ∈ X`). -/
def isLeftEnd (X : TarskiSet.{u}) : Prop := inf X ∈ X

/-- `XXREAL_2:def 6` (`Def6`): `X` has a right endpoint (`sup X ∈ X`). -/
def isRightEnd (X : TarskiSet.{u}) : Prop := sup X ∈ X

theorem def5 (X : TarskiSet.{u}) : isLeftEnd X ↔ inf X ∈ X := Iff.rfl
theorem def6 (X : TarskiSet.{u}) : isRightEnd X ↔ sup X ∈ X := Iff.rfl

/-- `XXREAL_2:def 7` (`Def7`): minimum `min X` (synonym for `inf X`). -/
noncomputable def min (X : TarskiSet.{u}) : TarskiSet.{u} := inf X

/-- `XXREAL_2:def 8` (`Def8`): maximum `max X` (synonym for `sup X`). -/
noncomputable def max (X : TarskiSet.{u}) : TarskiSet.{u} := sup X

theorem def7 {X m : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hL : isLeftEnd X)
    (hm : XXREAL_0.isExtReal m) :
    m = min X ↔ m ∈ X ∧ ∀ x, x ∈ X → m ≤ᵉ x := by
  unfold min
  constructor
  · rintro rfl; exact ⟨hL, (def4_spec hX).1.2⟩
  · rintro ⟨hmX, hle⟩
    exact (def4 hX hm).mpr ⟨⟨hm, hle⟩, fun l hl => hl.2 m hmX⟩

theorem def8 {X m : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hR : isRightEnd X)
    (hm : XXREAL_0.isExtReal m) :
    m = max X ↔ m ∈ X ∧ ∀ x, x ∈ X → x ≤ᵉ m := by
  unfold max
  constructor
  · rintro rfl; exact ⟨hR, (def3_spec hX).1.2⟩
  · rintro ⟨hmX, hle⟩
    exact (def3 hX hm).mpr ⟨⟨hm, hle⟩, fun u hu => hu.2 m hmX⟩

/-- `XXREAL_2:def 9` (`Def9`): `X` is bounded below by a real number. -/
def isBoundedBelow (X : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ isLowerBound X r

/-- `XXREAL_2:def 10` (`Def10`): `X` is bounded above by a real number. -/
def isBoundedAbove (X : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ isUpperBound X r

/-- `XXREAL_2:def 11` (`Def11`): `X` is real-bounded (bounded below and above). -/
def isRealBounded (X : TarskiSet.{u}) : Prop :=
  isBoundedBelow X ∧ isBoundedAbove X

/-- `XXREAL_2:def 12` (`Def12`): `A` is an interval. -/
def isInterval (A : TarskiSet.{u}) : Prop :=
  ∀ r s, XXREAL_0.isExtReal r → XXREAL_0.isExtReal s → r ∈ A → s ∈ A →
    XXREAL_1.closedInt r s ⊆ A

theorem def9 (X : TarskiSet.{u}) : isBoundedBelow X ↔ ∃ r, XREAL_0.isReal r ∧ isLowerBound X r := Iff.rfl
theorem def10 (X : TarskiSet.{u}) : isBoundedAbove X ↔ ∃ r, XREAL_0.isReal r ∧ isUpperBound X r := Iff.rfl
theorem def11 (X : TarskiSet.{u}) : isRealBounded X ↔ isBoundedBelow X ∧ isBoundedAbove X := Iff.rfl
theorem def12 (A : TarskiSet.{u}) :
    isInterval A ↔ ∀ r s, XXREAL_0.isExtReal r → XXREAL_0.isExtReal s → r ∈ A → s ∈ A →
      XXREAL_1.closedInt r s ⊆ A := Iff.rfl

-- ============================================================
-- Theorems th1–th14 and local lemmas lm1–lm6
-- ============================================================

/-- `XXREAL_2:1` (`Th1`): `y` is an upper bound of `{x}` iff `x ≤ y`. -/
theorem th1 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isUpperBound (TARSKI.singleton x) y ↔ x ≤ᵉ y :=
  ⟨fun h => h.2 x ((TARSKI.def1 x x).mpr rfl),
   fun h => ⟨hy, fun _ hz => (TARSKI.def1 _ _).mp hz ▸ h⟩⟩

/-- `XXREAL_2:2` (`Th2`): `y` is a lower bound of `{x}` iff `y ≤ x`. -/
theorem th2 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isLowerBound (TARSKI.singleton x) y ↔ y ≤ᵉ x :=
  ⟨fun h => h.2 x ((TARSKI.def1 x x).mpr rfl),
   fun h => ⟨hy, fun _ hz => (TARSKI.def1 _ _).mp hz ▸ h⟩⟩

/-- `XXREAL_2:3` (`Th3`): `x ∈ A → inf A ≤ x`. -/
theorem th3 {A x : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A) (hx : x ∈ A) :
    inf A ≤ᵉ x :=
  (def4_spec hA).1.2 x hx

/-- `XXREAL_2:4` (`Th4`): `x ∈ A → x ≤ sup A`. -/
theorem th4 {A x : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A) (hx : x ∈ A) :
    x ≤ᵉ sup A :=
  (def3_spec hA).1.2 x hx

/-- `XXREAL_2:5` (`Th5`): subset inherits lower bounds. -/
theorem th5 {A B x : TarskiSet.{u}} (hsub : B ⊆ A) (hx : isLowerBound A x) :
    isLowerBound B x :=
  ⟨hx.1, fun y hy => hx.2 y (hsub y hy)⟩

/-- `XXREAL_2:6` (`Th6`): subset inherits upper bounds. -/
theorem th6 {A B x : TarskiSet.{u}} (hsub : B ⊆ A) (hx : isUpperBound A x) :
    isUpperBound B x :=
  ⟨hx.1, fun y hy => hx.2 y (hsub y hy)⟩

/-- `XXREAL_2:7` (`Th7`): `min(x, y)` is a lower bound of `A ∪ B`. -/
theorem th7 {A B x y : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (hx : isLowerBound A x) (hy : isLowerBound B y) :
    isLowerBound (A ∪ B) (XXREAL_0.min x y) := by
  have hm := XXREAL_0.min_isExtReal hx.1 hy.1
  refine ⟨hm, fun z hz => ?_⟩
  rcases (XBOOLE_0.def3 _ _ _).mp hz with hzA | hzB
  · exact XXREAL_0.th2 hm hx.1 (hA z hzA) (min_le_left hx.1 hy.1) (hx.2 z hzA)
  · exact XXREAL_0.th2 hm hy.1 (hB z hzB) (min_le_right hx.1 hy.1) (hy.2 z hzB)

/-- `XXREAL_2:8` (`Th8`): `max(x, y)` is an upper bound of `A ∪ B`. -/
theorem th8 {A B x y : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (hx : isUpperBound A x) (hy : isUpperBound B y) :
    isUpperBound (A ∪ B) (XXREAL_0.max x y) := by
  have hm := XXREAL_0.max_isExtReal hx.1 hy.1
  refine ⟨hm, fun z hz => ?_⟩
  rcases (XBOOLE_0.def3 _ _ _).mp hz with hzA | hzB
  · exact XXREAL_0.th2 (hA z hzA) hx.1 hm (hx.2 z hzA) (le_max_left hx.1 hy.1)
  · exact XXREAL_0.th2 (hB z hzB) hy.1 hm (hy.2 z hzB) (le_max_right hx.1 hy.1)

/-- `XXREAL_2:9` (`Th9`): `inf (A ∪ B) = min (inf A) (inf B)`. -/
theorem th9 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B) :
    inf (A ∪ B) = XXREAL_0.min (inf A) (inf B) := by
  have hAB : MEMBERED.isExtRealMembered (A ∪ B) := fun z hz =>
    ((XBOOLE_0.def3 _ _ _).mp hz).elim (hA z) (hB z)
  have hm := XXREAL_0.min_isExtReal (inf_isExtReal A) (inf_isExtReal B)
  exact ((def4 hAB hm).mpr
    ⟨th7 hA hB (def4_spec hA).1 (def4_spec hB).1, fun l hl =>
      (le_min_iff (inf_isExtReal A) (inf_isExtReal B) hl.1).mpr
        ⟨(def4_spec hA).2 l (th5 XBOOLE_1.th7 hl),
         (def4_spec hB).2 l (th5 (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)) hl)⟩⟩).symm

/-- `XXREAL_2:10` (`Th10`): `sup (A ∪ B) = max (sup A) (sup B)`. -/
theorem th10 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B) :
    sup (A ∪ B) = XXREAL_0.max (sup A) (sup B) := by
  have hAB : MEMBERED.isExtRealMembered (A ∪ B) := fun z hz =>
    ((XBOOLE_0.def3 _ _ _).mp hz).elim (hA z) (hB z)
  have hm := XXREAL_0.max_isExtReal (sup_isExtReal A) (sup_isExtReal B)
  exact ((def3 hAB hm).mpr
    ⟨th8 hA hB (def3_spec hA).1 (def3_spec hB).1, fun u hu =>
      (max_le_iff (sup_isExtReal A) (sup_isExtReal B) hu.1).mpr
        ⟨(def3_spec hA).2 u (th6 XBOOLE_1.th7 hu),
         (def3_spec hB).2 u (th6 (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)) hu)⟩⟩).symm

theorem lm1 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    sup (TARSKI.singleton x) = x := by
  have hS : MEMBERED.isExtRealMembered (TARSKI.singleton x) := fun z hz =>
    (TARSKI.def1 _ _).mp hz ▸ hx
  exact ((def3 hS hx).mpr
    ⟨(th1 hx).mpr (XXREAL_0.le_refl hx), fun u hu => (th1 hu.1).mp hu⟩).symm

theorem lm2 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    inf (TARSKI.singleton x) = x := by
  have hS : MEMBERED.isExtRealMembered (TARSKI.singleton x) := fun z hz =>
    (TARSKI.def1 _ _).mp hz ▸ hx
  exact ((def4 hS hx).mpr
    ⟨(th2 hx).mpr (XXREAL_0.le_refl hx), fun l hl => (th2 hl.1).mp hl⟩).symm

/-- `XXREAL_2:11`: `max {x} = x`. -/
theorem th11 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    max (TARSKI.singleton x) = x := lm1 hx

theorem lm3 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) (hxy : x ≤ᵉ y) :
    isUpperBound (TARSKI.upair x y) y :=
  ⟨hy, fun _ hz => ((TARSKI.def2 _ _ _).mp hz).elim (fun h => h.symm ▸ hxy) (fun h => h.symm ▸ XXREAL_0.le_refl hy)⟩

/-- `XXREAL_2:12`: `max(x, y) = max {x, y}`. -/
theorem th12 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    XXREAL_0.max x y = max (TARSKI.upair x y) := by
  have hS : MEMBERED.isExtRealMembered (TARSKI.singleton x) := fun _ hz => (TARSKI.def1 _ _).mp hz ▸ hx
  have hT : MEMBERED.isExtRealMembered (TARSKI.singleton y) := fun _ hz => (TARSKI.def1 _ _).mp hz ▸ hy
  unfold max; rw [ENUMSET1.th1, th10 hS hT, lm1 hx, lm1 hy]

/-- `XXREAL_2:13`: `min {x} = x`. -/
theorem th13 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    min (TARSKI.singleton x) = x := lm2 hx

theorem lm5 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) (hyx : y ≤ᵉ x) :
    isLowerBound (TARSKI.upair x y) y :=
  ⟨hy, fun _ hz => ((TARSKI.def2 _ _ _).mp hz).elim (fun h => h.symm ▸ hyx) (fun h => h.symm ▸ XXREAL_0.le_refl hy)⟩

/-- `XXREAL_2:14`: `min {x, y} = min(x, y)`. -/
theorem th14 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    min (TARSKI.upair x y) = XXREAL_0.min x y := by
  have hS : MEMBERED.isExtRealMembered (TARSKI.singleton x) := fun _ hz => (TARSKI.def1 _ _).mp hz ▸ hx
  have hT : MEMBERED.isExtRealMembered (TARSKI.singleton y) := fun _ hz => (TARSKI.def1 _ _).mp hz ▸ hy
  unfold min; rw [ENUMSET1.th1, th9 hS hT, lm2 hx, lm2 hy]

-- ============================================================
-- Key Cluster Registrations
-- ============================================================

/-- Registration: every nonempty finite ext-real-membered set is `left_end` and `right_end`. -/
theorem finite_left_right_end {X : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hfin : FINSET_1.isFinite X) (hne : X ≠ ∅) :
    isLeftEnd X ∧ isRightEnd X := by
  constructor
  · let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun a b =>
      if a ∈ X then (if b ∈ X then a ≤ᵉ b else True) else ¬ (b ∈ X)
    obtain ⟨m, hmX, hmin⟩ := CARD_2.sch_MaxFinSetElem hfin P hne
      (fun a b => by
        dsimp only [P]
        by_cases ha : a ∈ X
        · by_cases hb : b ∈ X
          · simp only [ha, hb, ite_true]; exact ext_le_total (hX a ha) (hX b hb)
          · left; rw [ite_eq_left ha, ite_eq_right hb]; trivial
        · by_cases hb : b ∈ X
          · right; rw [ite_eq_left hb, ite_eq_right ha]; trivial
          · left; rw [ite_eq_right ha]; exact hb)
      (fun a b c h1 h2 => by
        dsimp only [P] at h1 h2 ⊢
        by_cases ha : a ∈ X
        · by_cases hc : c ∈ X
          · by_cases hb : b ∈ X
            · rw [ite_eq_left ha, ite_eq_left hb] at h1
              rw [ite_eq_left hb, ite_eq_left hc] at h2
              rw [ite_eq_left ha, ite_eq_left hc]
              exact XXREAL_0.th2 (hX a ha) (hX b hb) (hX c hc) h1 h2
            · rw [ite_eq_right hb] at h2; exact (h2 hc).elim
          · rw [ite_eq_left ha, ite_eq_right hc]; trivial
        · by_cases hb : b ∈ X
          · rw [ite_eq_right ha] at h1; exact (h1 hb).elim
          · by_cases hc : c ∈ X
            · rw [ite_eq_right hb] at h2; exact (h2 hc).elim
            · rw [ite_eq_right ha]; exact hc)
    have hmeq : m = inf X := (def4 hX (hX m hmX)).mpr
      ⟨⟨hX m hmX, fun y hy => by
        have h := hmin y hy; dsimp only [P] at h; rw [ite_eq_left hmX, ite_eq_left hy] at h; exact h⟩,
       fun l hl => hl.2 m hmX⟩
    show inf X ∈ X; exact hmeq ▸ hmX
  · let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun a b =>
      if a ∈ X then (if b ∈ X then b ≤ᵉ a else True) else ¬ (b ∈ X)
    obtain ⟨m, hmX, hmax⟩ := CARD_2.sch_MaxFinSetElem hfin P hne
      (fun a b => by
        dsimp only [P]
        by_cases ha : a ∈ X
        · by_cases hb : b ∈ X
          · simp only [ha, hb, ite_true]; exact (ext_le_total (hX a ha) (hX b hb)).symm
          · left; rw [ite_eq_left ha, ite_eq_right hb]; trivial
        · by_cases hb : b ∈ X
          · right; rw [ite_eq_left hb, ite_eq_right ha]; trivial
          · left; rw [ite_eq_right ha]; exact hb)
      (fun a b c h1 h2 => by
        dsimp only [P] at h1 h2 ⊢
        by_cases ha : a ∈ X
        · by_cases hc : c ∈ X
          · by_cases hb : b ∈ X
            · rw [ite_eq_left ha, ite_eq_left hb] at h1
              rw [ite_eq_left hb, ite_eq_left hc] at h2
              rw [ite_eq_left ha, ite_eq_left hc]
              exact XXREAL_0.th2 (hX c hc) (hX b hb) (hX a ha) h2 h1
            · rw [ite_eq_right hb] at h2; exact (h2 hc).elim
          · rw [ite_eq_left ha, ite_eq_right hc]; trivial
        · by_cases hb : b ∈ X
          · rw [ite_eq_right ha] at h1; exact (h1 hb).elim
          · by_cases hc : c ∈ X
            · rw [ite_eq_right hb] at h2; exact (h2 hc).elim
            · rw [ite_eq_right ha]; exact hc)
    have hmeq : m = sup X := (def3 hX (hX m hmX)).mpr
      ⟨⟨hX m hmX, fun y hy => by
        have h := hmax y hy; dsimp only [P] at h; rw [ite_eq_left hmX, ite_eq_left hy] at h; exact h⟩,
       fun u hu => hu.2 m hmX⟩
    show sup X ∈ X; exact hmeq ▸ hmX

/-- Registration: every nonempty natural-membered set is `left_end`. -/
theorem nat_left_end {X : TarskiSet.{u}}
    (hX : MEMBERED.isNaturalMembered X) (hne : X ≠ ∅) :
    isLeftEnd X := by
  have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (nat_isReal (hX z hz))
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
  obtain ⟨m, hm, hmX, hmin⟩ := NAT_1.sch_Min (fun n => n ∈ X) ⟨x0, hX x0 hx0, hx0⟩
  have hmeq : m = inf X := (def4 hXe (rE (nat_isReal hm))).mpr
    ⟨⟨rE (nat_isReal hm), fun y hy => hmin y (hX y hy) hy⟩, fun l hl => hl.2 m hmX⟩
  show _ ∈ X; exact hmeq ▸ hmX

/-- Registration: every finite real-membered set is `real-bounded`. -/
theorem finite_real_isRealBounded {X : TarskiSet.{u}}
    (hX : MEMBERED.isRealMembered X) (hfin : FINSET_1.isFinite X) :
    isRealBounded X := by
  by_cases hemp : X = ∅
  · subst hemp
    exact ⟨⟨∅, zero_isReal, ⟨rE zero_isReal, fun y hy => (XBOOLE_0.emptySet_empty ⟨y, hy⟩).elim⟩⟩,
           ⟨∅, zero_isReal, ⟨rE zero_isReal, fun y hy => (XBOOLE_0.emptySet_empty ⟨y, hy⟩).elim⟩⟩⟩
  · have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (hX z hz)
    have ⟨hL, hR⟩ := finite_left_right_end hXe hfin hemp
    exact ⟨⟨inf X, hX (inf X) hL, (def4_spec hXe).1⟩,
           ⟨sup X, hX (sup X) hR, (def3_spec hXe).1⟩⟩

/-- `XXREAL_2:15` (`Th15`): `inf X ∈ REAL` for a nonempty bounded-below real-membered set. -/
theorem th15 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hbb : isBoundedBelow X) : inf X ∈ NUMBERS.REAL := by
  have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (hX z hz)
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  obtain ⟨r, hr, hrlb⟩ := hbb
  have h1 : r ≤ᵉ inf X := (def4_spec hXe).2 r hrlb
  have h2 : inf X ≤ᵉ x := th3 hXe hx
  rcases XXREAL_0.th10 hr (inf_isExtReal X) h1 with hR | hP
  · exact hR
  · rw [hP] at h2
    exact (XXREAL_0.th8 (XXREAL_0.th4 h2 ▸ hX x hx)).elim

/-- `XXREAL_2:16` (`Th16`): `sup X ∈ REAL` for a nonempty bounded-above real-membered set. -/
theorem th16 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hba : isBoundedAbove X) : sup X ∈ NUMBERS.REAL := by
  have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (hX z hz)
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  obtain ⟨r, hr, hrub⟩ := hba
  have h1 : x ≤ᵉ sup X := th4 hXe hx
  have h2 : sup X ≤ᵉ r := (def3_spec hXe).2 r hrub
  rcases XXREAL_0.th13 hr (sup_isExtReal X) h2 with hR | hN
  · exact hR
  · rw [hN] at h1
    exact (XXREAL_0.th11 (XXREAL_0.th6 h1 ▸ hX x hx)).elim

/-- Registration: `sup X` is real for bounded-above nonempty real-membered `X`. -/
theorem sup_isReal {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hba : isBoundedAbove X) : XREAL_0.isReal (sup X) := th16 hX hne hba

/-- Registration: `inf X` is real for bounded-below nonempty real-membered `X`. -/
theorem inf_isReal {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hbb : isBoundedBelow X) : XREAL_0.isReal (inf X) := th15 hX hne hbb

/-- Registration: every bounded-above nonempty integer-membered set is `right_end`. -/
theorem int_boundedAbove_right_end {X : TarskiSet.{u}}
    (hX : MEMBERED.isIntegerMembered X) (hne : X ≠ ∅) (hba : isBoundedAbove X) :
    isRightEnd X := by
  have hXr : MEMBERED.isRealMembered X := fun z hz => int_isReal (hX z hz)
  have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (hXr z hz)
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
  obtain ⟨r, hr, hrub⟩ := hba
  let n := INT_1.floor r +ᶜ FUNCT_3.one
  have hn : INT_1.isInteger n := INT_1.add_isInteger (INT_1.floor_isInteger r) (nat_isInteger ARYTM_3.lm2)
  have hrn : r <ᵉ n := INT_1.th29 hr
  let Y := sepSet X (fun i => x0 ≤ᵉ i)
  have hYfin : FINSET_1.isFinite Y := by
    refine sch_FinInter (hX x0 hx0) hn id (fun i => i ∈ X) Y fun z => ?_
    rw [sepSet_iff]
    constructor
    · rintro ⟨hzX, hxz⟩
      exact ⟨z, (INT_1.def2 z).mp (hX z hzX), hxz,
        XXREAL_0.th2 (rE (hXr z hzX)) (rE hr) (rE (int_isReal hn)) (hrub.2 z hzX) hrn.1, hzX, rfl⟩
    · rintro ⟨i, _, hxi, _, hiX, rfl⟩
      exact ⟨hiX, hxi⟩
  have hYne : Y ≠ ∅ := fun h =>
    XBOOLE_0.emptySet_empty ⟨x0, h ▸ (sepSet_iff _ _ _).mpr ⟨hx0, XXREAL_0.le_refl (hXe x0 hx0)⟩⟩
  have hYe : MEMBERED.isExtRealMembered Y := fun z hz => hXe z ((sepSet_iff _ _ _).mp hz).1
  have hYR : isRightEnd Y := (finite_left_right_end hYe hYfin hYne).2
  have hsupY_X : sup Y ∈ X := ((sepSet_iff _ _ _).mp hYR).1
  have hsupY_ge : x0 ≤ᵉ sup Y := ((sepSet_iff _ _ _).mp hYR).2
  have hsup_eq : sup Y = sup X := (def3 hXe (sup_isExtReal Y)).mpr
    ⟨⟨sup_isExtReal Y, fun y hy => by
      rcases ext_le_total (hXe x0 hx0) (hXe y hy) with hle | hge
      · exact th4 hYe ((sepSet_iff _ _ _).mpr ⟨hy, hle⟩)
      · exact XXREAL_0.th2 (hXe y hy) (hXe x0 hx0) (sup_isExtReal Y) hge hsupY_ge⟩,
     fun u hu => hu.2 (sup Y) hsupY_X⟩
  show sup X ∈ X; exact hsup_eq ▸ hsupY_X

/-- Registration: every bounded-below nonempty integer-membered set is `left_end`. -/
theorem int_boundedBelow_left_end {X : TarskiSet.{u}}
    (hX : MEMBERED.isIntegerMembered X) (hne : X ≠ ∅) (hbb : isBoundedBelow X) :
    isLeftEnd X := by
  have hXr : MEMBERED.isRealMembered X := fun z hz => int_isReal (hX z hz)
  have hXe : MEMBERED.isExtRealMembered X := fun z hz => rE (hXr z hz)
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
  obtain ⟨r, hr, hrlb⟩ := hbb
  let m := INT_1.floor r
  have hm : INT_1.isInteger m := INT_1.floor_isInteger r
  have hmr : m ≤ᵉ r := (INT_1.def6_spec hr).1
  let Y := sepSet X (fun i => i ≤ᵉ x0)
  have hYfin : FINSET_1.isFinite Y := by
    refine sch_FinInter hm (hX x0 hx0) id (fun i => i ∈ X) Y fun z => ?_
    rw [sepSet_iff]
    constructor
    · rintro ⟨hzX, hzx⟩
      exact ⟨z, (INT_1.def2 z).mp (hX z hzX),
        XXREAL_0.th2 (rE (int_isReal hm)) (rE hr) (rE (hXr z hzX)) hmr (hrlb.2 z hzX), hzx, hzX, rfl⟩
    · rintro ⟨i, _, _, hix, hiX, rfl⟩
      exact ⟨hiX, hix⟩
  have hYne : Y ≠ ∅ := fun h =>
    XBOOLE_0.emptySet_empty ⟨x0, h ▸ (sepSet_iff _ _ _).mpr ⟨hx0, XXREAL_0.le_refl (hXe x0 hx0)⟩⟩
  have hYe : MEMBERED.isExtRealMembered Y := fun z hz => hXe z ((sepSet_iff _ _ _).mp hz).1
  have hYL : isLeftEnd Y := (finite_left_right_end hYe hYfin hYne).1
  have hinfY_X : inf Y ∈ X := ((sepSet_iff _ _ _).mp hYL).1
  have hinfY_le : inf Y ≤ᵉ x0 := ((sepSet_iff _ _ _).mp hYL).2
  have hinf_eq : inf Y = inf X := (def4 hXe (inf_isExtReal Y)).mpr
    ⟨⟨inf_isExtReal Y, fun y hy => by
      rcases ext_le_total (hXe y hy) (hXe x0 hx0) with hle | hge
      · exact th3 hYe ((sepSet_iff _ _ _).mpr ⟨hy, hle⟩)
      · exact XXREAL_0.th2 (inf_isExtReal Y) (hXe x0 hx0) (hXe y hy) hinfY_le hge⟩,
     fun l hl => hl.2 (inf Y) hinfY_X⟩
  show inf X ∈ X; exact hinf_eq ▸ hinfY_X

/-- Registration: every natural-membered set is `bounded_below`. -/
theorem nat_isBoundedBelow {X : TarskiSet.{u}} (hX : MEMBERED.isNaturalMembered X) :
    isBoundedBelow X :=
  ⟨∅, zero_isReal, ⟨rE zero_isReal, fun y hy => NAT_1.nat_nonneg (hX y hy)⟩⟩

/-- Registration: `real-bounded` integer-membered set is finite. -/
theorem int_realBounded_isFinite {X : TarskiSet.{u}}
    (hX : MEMBERED.isIntegerMembered X) (hb : isRealBounded X) :
    FINSET_1.isFinite X := by
  obtain ⟨⟨r1, hr1, hlb⟩, ⟨r2, hr2, hub⟩⟩ := hb
  let m := INT_1.floor r1
  let n := INT_1.floor r2 +ᶜ FUNCT_3.one
  have hm : INT_1.isInteger m := INT_1.floor_isInteger r1
  have hn : INT_1.isInteger n := INT_1.add_isInteger (INT_1.floor_isInteger r2) (nat_isInteger ARYTM_3.lm2)
  refine sch_FinInter hm hn id (fun i => i ∈ X) X fun z => ?_
  constructor
  · intro hz
    have hzr := int_isReal (hX z hz)
    exact ⟨z, (INT_1.def2 z).mp (hX z hz),
      XXREAL_0.th2 (rE (int_isReal hm)) (rE hr1) (rE hzr) (INT_1.def6_spec hr1).1 (hlb.2 z hz),
      XXREAL_0.th2 (rE hzr) (rE hr2) (rE (int_isReal hn)) (hub.2 z hz) (INT_1.th29 hr2).1, hz, rfl⟩
  · rintro ⟨i, _, _, _, hiX, rfl⟩; exact hiX

/-- Registration: `bounded_above` natural-membered set is finite. -/
theorem nat_boundedAbove_isFinite {X : TarskiSet.{u}}
    (hX : MEMBERED.isNaturalMembered X) (hba : isBoundedAbove X) :
    FINSET_1.isFinite X :=
  int_realBounded_isFinite (fun z hz => nat_isInteger (hX z hz)) ⟨nat_isBoundedBelow hX, hba⟩

/-- Registration: `real-bounded` ext-real-membered set is `real-membered`. -/
theorem realBounded_isRealMembered {X : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hb : isRealBounded X) :
    MEMBERED.isRealMembered X := by
  obtain ⟨⟨r1, hr1, hlb⟩, ⟨r2, hr2, hub⟩⟩ := hb
  intro x hx
  rcases XXREAL_0.th10 hr1 (hX x hx) (hlb.2 x hx) with hR | hP
  · exact hR
  · exact (XXREAL_0.th8 (XXREAL_0.th4 (hP ▸ hub.2 x hx) ▸ hr2)).elim

/-- Registration: `left_end` implies `non empty`. -/
theorem leftEnd_nonempty {X : TarskiSet.{u}} (hL : isLeftEnd X) : X ≠ ∅ :=
  fun h => XBOOLE_0.emptySet_empty ⟨inf X, h ▸ hL⟩

/-- Registration: `right_end` implies `non empty`. -/
theorem rightEnd_nonempty {X : TarskiSet.{u}} (hR : isRightEnd X) : X ≠ ∅ :=
  fun h => XBOOLE_0.emptySet_empty ⟨sup X, h ▸ hR⟩

-- ============================================================
-- Interval bounds, sup/inf of intervals, empty set, th17–th50
-- ============================================================

theorem th17 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isLowerBound (XXREAL_1.closedInt x y) x :=
  ⟨hx, fun z hz => ((XXREAL_1.th1 (XXREAL_1.closedInt_isExtRealMembered x y z hz)).mp hz).1⟩

theorem th18 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isLowerBound (XXREAL_1.halfOpenL x y) x :=
  ⟨hx, fun z hz => ((XXREAL_1.th2 (XXREAL_1.halfOpenL_isExtRealMembered x y z hz)).mp hz).1.1⟩

theorem th19 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isLowerBound (XXREAL_1.halfOpenR x y) x :=
  ⟨hx, fun z hz => ((XXREAL_1.th3 (XXREAL_1.halfOpenR_isExtRealMembered x y z hz)).mp hz).1⟩

theorem th20 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    isLowerBound (XXREAL_1.openInt x y) x :=
  ⟨hx, fun z hz => ((XXREAL_1.th4 (XXREAL_1.openInt_isExtRealMembered x y z hz)).mp hz).1.1⟩

theorem th21 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isUpperBound (XXREAL_1.closedInt x y) y :=
  ⟨hy, fun z hz => ((XXREAL_1.th1 (XXREAL_1.closedInt_isExtRealMembered x y z hz)).mp hz).2⟩

theorem th22 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isUpperBound (XXREAL_1.halfOpenL x y) y :=
  ⟨hy, fun z hz => ((XXREAL_1.th2 (XXREAL_1.halfOpenL_isExtRealMembered x y z hz)).mp hz).2⟩

theorem th23 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isUpperBound (XXREAL_1.halfOpenR x y) y :=
  ⟨hy, fun z hz => ((XXREAL_1.th3 (XXREAL_1.halfOpenR_isExtRealMembered x y z hz)).mp hz).2.1⟩

theorem th24 {x y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    isUpperBound (XXREAL_1.openInt x y) y :=
  ⟨hy, fun z hz => ((XXREAL_1.th4 (XXREAL_1.openInt_isExtRealMembered x y z hz)).mp hz).2.1⟩

/-- Helper: between any two distinct ext-reals `x < y` there is a real `z` with `x < z < y`. -/
private theorem exists_between {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hxy : x <ᵉ y) :
    ∃ z, XXREAL_0.isExtReal z ∧ x <ᵉ z ∧ z <ᵉ y := by
  have hne : XXREAL_1.openInt x y ≠ ∅ := fun h => XXREAL_1.th33 hx hy hxy (h ▸ XBOOLE_0.emptySet_empty)
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne
  have hze := XXREAL_1.openInt_isExtRealMembered x y z hz
  have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
  exact ⟨z, hze, h1, h2⟩

theorem th25 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (_hy : XXREAL_0.isExtReal y)
    (hxy : x ≤ᵉ y) : inf (XXREAL_1.closedInt x y) = x :=
  ((def4 (XXREAL_1.closedInt_isExtRealMembered x y) hx).mpr
    ⟨th17 hx, fun _ hl => hl.2 x ((XXREAL_1.th1 hx).mpr ⟨XXREAL_0.le_refl hx, hxy⟩)⟩).symm

theorem th26 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (_hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : inf (XXREAL_1.halfOpenR x y) = x :=
  ((def4 (XXREAL_1.halfOpenR_isExtRealMembered x y) hx).mpr
    ⟨th19 hx, fun _ hl => hl.2 x ((XXREAL_1.th3 hx).mpr ⟨XXREAL_0.le_refl hx, hxy⟩)⟩).symm

theorem th27 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : inf (XXREAL_1.halfOpenL x y) = x := by
  refine ((def4 (XXREAL_1.halfOpenL_isExtRealMembered x y) hx).mpr ⟨th18 hx, fun l hl => ?_⟩).symm
  exact Classical.byContradiction fun hnot => by
    have hxl : x <ᵉ l := (not_le_iff_lt hl.1 hx).mp hnot
    have hly : l ≤ᵉ y := hl.2 y ((XXREAL_1.th2 hy).mpr ⟨hxy, XXREAL_0.le_refl hy⟩)
    obtain ⟨z, hze, hxz, hzl⟩ := exists_between hx hl.1 hxl
    have hz_mem : z ∈ XXREAL_1.halfOpenL x y :=
      (XXREAL_1.th2 hze).mpr ⟨hxz, XXREAL_0.th2 hze hl.1 hy hzl.1 hly⟩
    exact (not_lt_iff_le hze hl.1).mpr (hl.2 z hz_mem) hzl

theorem th28 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : inf (XXREAL_1.openInt x y) = x := by
  refine ((def4 (XXREAL_1.openInt_isExtRealMembered x y) hx).mpr ⟨th20 hx, fun l hl => ?_⟩).symm
  exact Classical.byContradiction fun hnot => by
    have hxl : x <ᵉ l := (not_le_iff_lt hl.1 hx).mp hnot
    let m := XXREAL_0.min l y
    have hme := XXREAL_0.min_isExtReal hl.1 hy
    have hxm : x <ᵉ m := by
      dsimp only [m]
      rcases ext_le_total hl.1 hy with hly | hyl
      · rw [min_eq_left hly]; exact hxl
      · rw [min_eq_right hl.1 hy hyl]; exact hxy
    obtain ⟨z, hze, hxz, hzm⟩ := exists_between hx hme hxm
    have hzl : z <ᵉ l := lt_trans_le hze hme hl.1 hzm (min_le_left hl.1 hy)
    have hzy : z <ᵉ y := lt_trans_le hze hme hy hzm (min_le_right hl.1 hy)
    have hz_mem : z ∈ XXREAL_1.openInt x y := (XXREAL_1.th4 hze).mpr ⟨hxz, hzy⟩
    exact (not_lt_iff_le hze hl.1).mpr (hl.2 z hz_mem) hzl

theorem th29 {x y : TarskiSet.{u}} (_hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x ≤ᵉ y) : sup (XXREAL_1.closedInt x y) = y :=
  ((def3 (XXREAL_1.closedInt_isExtRealMembered x y) hy).mpr
    ⟨th21 hy, fun _ hu => hu.2 y ((XXREAL_1.th1 hy).mpr ⟨hxy, XXREAL_0.le_refl hy⟩)⟩).symm

theorem th30 {x y : TarskiSet.{u}} (_hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : sup (XXREAL_1.halfOpenL x y) = y :=
  ((def3 (XXREAL_1.halfOpenL_isExtRealMembered x y) hy).mpr
    ⟨th22 hy, fun _ hu => hu.2 y ((XXREAL_1.th2 hy).mpr ⟨hxy, XXREAL_0.le_refl hy⟩)⟩).symm

theorem th31 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : sup (XXREAL_1.halfOpenR x y) = y := by
  refine ((def3 (XXREAL_1.halfOpenR_isExtRealMembered x y) hy).mpr ⟨th23 hy, fun u hu => ?_⟩).symm
  exact Classical.byContradiction fun hnot => by
    have huy : u <ᵉ y := (not_le_iff_lt hy hu.1).mp hnot
    have hxu : x ≤ᵉ u := hu.2 x ((XXREAL_1.th3 hx).mpr ⟨XXREAL_0.le_refl hx, hxy⟩)
    obtain ⟨z, hze, huz, hzy⟩ := exists_between hu.1 hy huy
    have hz_mem : z ∈ XXREAL_1.halfOpenR x y :=
      (XXREAL_1.th3 hze).mpr ⟨XXREAL_0.th2 hx hu.1 hze hxu huz.1, hzy⟩
    exact (not_lt_iff_le hu.1 hze).mpr (hu.2 z hz_mem) huz

theorem th32 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : sup (XXREAL_1.openInt x y) = y := by
  refine ((def3 (XXREAL_1.openInt_isExtRealMembered x y) hy).mpr ⟨th24 hy, fun u hu => ?_⟩).symm
  exact Classical.byContradiction fun hnot => by
    have huy : u <ᵉ y := (not_le_iff_lt hy hu.1).mp hnot
    let m := XXREAL_0.max x u
    have hme := XXREAL_0.max_isExtReal hx hu.1
    have hmy : m <ᵉ y := by
      dsimp only [m]
      rcases ext_le_total hx hu.1 with hxu | hux
      · rw [max_eq_right hx hu.1 hxu]; exact huy
      · rw [max_eq_left hux]; exact hxy
    obtain ⟨z, hze, hmz, hzy⟩ := exists_between hme hy hmy
    have hxz : x <ᵉ z := le_trans_lt hx hme hze (le_max_left hx hu.1) hmz
    have huz : u <ᵉ z := le_trans_lt hu.1 hme hze (le_max_right hx hu.1) hmz
    have hz_mem : z ∈ XXREAL_1.openInt x y := (XXREAL_1.th4 hze).mpr ⟨hxz, hzy⟩
    exact (not_lt_iff_le hu.1 hze).mpr (hu.2 z hz_mem) huz

theorem th33 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x ≤ᵉ y) : isLeftEnd (XXREAL_1.closedInt x y) ∧ isRightEnd (XXREAL_1.closedInt x y) :=
  ⟨by unfold isLeftEnd; rw [th25 hx hy hxy]; exact (XXREAL_1.th1 hx).mpr ⟨XXREAL_0.le_refl hx, hxy⟩,
   by unfold isRightEnd; rw [th29 hx hy hxy]; exact (XXREAL_1.th1 hy).mpr ⟨hxy, XXREAL_0.le_refl hy⟩⟩

theorem th34 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : isLeftEnd (XXREAL_1.halfOpenR x y) := by
  unfold isLeftEnd; rw [th26 hx hy hxy]
  exact (XXREAL_1.th3 hx).mpr ⟨XXREAL_0.le_refl hx, hxy⟩

theorem th35 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) : isRightEnd (XXREAL_1.halfOpenL x y) := by
  unfold isRightEnd; rw [th30 hx hy hxy]
  exact (XXREAL_1.th2 hy).mpr ⟨hxy, XXREAL_0.le_refl hy⟩

theorem th36 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : isLowerBound ∅ x :=
  ⟨hx, fun y hy => (XBOOLE_0.emptySet_empty ⟨y, hy⟩).elim⟩

theorem th37 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : isUpperBound ∅ x :=
  ⟨hx, fun y hy => (XBOOLE_0.emptySet_empty ⟨y, hy⟩).elim⟩

private theorem empty_isExtRealMembered : MEMBERED.isExtRealMembered (∅ : TarskiSet.{u}) :=
  fun y hy => (XBOOLE_0.emptySet_empty ⟨y, hy⟩).elim

theorem th38 : inf (∅ : TarskiSet.{u}) = XXREAL_0.posInfty :=
  ((def4 empty_isExtRealMembered XXREAL_0.posInfty_isExtReal).mpr
    ⟨th36 XXREAL_0.posInfty_isExtReal, fun l _ => XXREAL_0.th3 l⟩).symm

theorem th39 : sup (∅ : TarskiSet.{u}) = XXREAL_0.negInfty :=
  ((def3 empty_isExtRealMembered XXREAL_0.negInfty_isExtReal).mpr
    ⟨th37 XXREAL_0.negInfty_isExtReal, fun u _ => XXREAL_0.th5 u⟩).symm

theorem th40 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    X ≠ ∅ ↔ inf X ≤ᵉ sup X := by
  constructor
  · intro hne
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    exact XXREAL_0.th2 (inf_isExtReal X) (hX x hx) (sup_isExtReal X) (th3 hX hx) (th4 hX hx)
  · intro hle hemp
    subst hemp
    rw [th38, th39] at hle
    exact XXREAL_0.lm6.2 (XXREAL_0.th4 hle)

theorem th41 (X : TarskiSet.{u}) : isUpperBound X XXREAL_0.posInfty :=
  ⟨XXREAL_0.posInfty_isExtReal, fun y _ => XXREAL_0.th3 y⟩

theorem th42 (X : TarskiSet.{u}) : isLowerBound X XXREAL_0.negInfty :=
  ⟨XXREAL_0.negInfty_isExtReal, fun y _ => XXREAL_0.th5 y⟩

theorem th43 {X Y : TarskiSet.{u}} (hsub : X ⊆ Y) (hba : isBoundedAbove Y) : isBoundedAbove X :=
  let ⟨r, hr, hub⟩ := hba; ⟨r, hr, th6 hsub hub⟩

theorem th44 {X Y : TarskiSet.{u}} (hsub : X ⊆ Y) (hbb : isBoundedBelow Y) : isBoundedBelow X :=
  let ⟨r, hr, hlb⟩ := hbb; ⟨r, hr, th5 hsub hlb⟩

theorem th45 {X Y : TarskiSet.{u}} (hsub : X ⊆ Y) (hb : isRealBounded Y) : isRealBounded X :=
  ⟨th44 hsub hb.1, th43 hsub hb.2⟩

theorem th46 : ¬ isBoundedBelow (NUMBERS.REAL : TarskiSet.{u}) ∧ ¬ isBoundedAbove (NUMBERS.REAL : TarskiSet.{u}) := by
  have h01 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := ⟨XREAL_0.lm8, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
    exact XBOOLE_0.emptySet_empty ⟨∅, h ▸ hmem⟩⟩
  have hadd0 : ∀ a, XREAL_0.isReal a → a +ᶜ ∅ = a := fun a ha => by
    rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]
  constructor
  · rintro ⟨r, hr, hlb⟩
    have hr1 : XREAL_0.isReal (r -ᶜ FUNCT_3.one) := XREAL_0.sub_isReal hr one_isReal
    have hlt : r -ᶜ FUNCT_3.one <ᵉ r := by
      have h := XREAL_1.th8 zero_isReal one_isReal hr1 hr1 h01 (XXREAL_0.le_refl (rE hr1))
      rw [XCMPLX_0.add_comm (rC zero_isReal) (rC hr1), XCMPLX_0.add_comm (rC one_isReal) (rC hr1),
          hadd0 _ hr1, ← XCMPLX_1.th27 (rC hr) (rC one_isReal)] at h
      exact h
    exact (not_lt_iff_le (rE hr1) (rE hr)).mpr (hlb.2 (r -ᶜ FUNCT_3.one) hr1) hlt
  · rintro ⟨r, hr, hub⟩
    have hr1 : XREAL_0.isReal (r +ᶜ FUNCT_3.one) := XREAL_0.add_isReal hr one_isReal
    have hlt : r <ᵉ r +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th8 zero_isReal one_isReal hr hr h01 (XXREAL_0.le_refl (rE hr))
      rw [XCMPLX_0.add_comm (rC zero_isReal) (rC hr), XCMPLX_0.add_comm (rC one_isReal) (rC hr),
          hadd0 _ hr] at h
      exact h
    exact (not_lt_iff_le (rE hr) (rE hr1)).mpr (hub.2 (r +ᶜ FUNCT_3.one) hr1) hlt

theorem th47 : isBoundedBelow (TARSKI.singleton (XXREAL_0.posInfty : TarskiSet.{u})) :=
  ⟨∅, zero_isReal, (th2 (rE zero_isReal)).mpr (XXREAL_0.th3 ∅)⟩

theorem th48 : isBoundedAbove (TARSKI.singleton (XXREAL_0.negInfty : TarskiSet.{u})) :=
  ⟨∅, zero_isReal, (th1 (rE zero_isReal)).mpr (XXREAL_0.th5 ∅)⟩

theorem th49 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hne : X ≠ ∅) (hba : isBoundedAbove X) (hneq : X ≠ TARSKI.singleton XXREAL_0.negInfty) :
    ∃ x, x ∈ NUMBERS.REAL ∧ x ∈ X := by
  obtain ⟨r, hr, hub⟩ := hba
  have hex : ∃ x, x ∈ X ∧ x ≠ XXREAL_0.negInfty := Classical.byContradiction fun hnot => by
    apply hneq
    apply XBOOLE_0.def10.mpr
    constructor
    · intro z hz
      exact (TARSKI.def1 _ _).mpr (Classical.byContradiction fun hne_z => hnot ⟨z, hz, hne_z⟩)
    · intro z hz
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
      have hx0_eq : x0 = XXREAL_0.negInfty := Classical.byContradiction fun hne_x => hnot ⟨x0, hx0, hne_x⟩
      rw [(TARSKI.def1 _ _).mp hz, ← hx0_eq]; exact hx0
  obtain ⟨x, hxX, hx_ne⟩ := hex
  rcases XXREAL_0.th13 hr (hX x hxX) (hub.2 x hxX) with hR | hN
  · exact ⟨x, hR, hxX⟩
  · exact (hx_ne hN).elim

theorem th50 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hne : X ≠ ∅) (hbb : isBoundedBelow X) (hneq : X ≠ TARSKI.singleton XXREAL_0.posInfty) :
    ∃ x, x ∈ NUMBERS.REAL ∧ x ∈ X := by
  obtain ⟨r, hr, hlb⟩ := hbb
  have hex : ∃ x, x ∈ X ∧ x ≠ XXREAL_0.posInfty := Classical.byContradiction fun hnot => by
    apply hneq
    apply XBOOLE_0.def10.mpr
    constructor
    · intro z hz
      exact (TARSKI.def1 _ _).mpr (Classical.byContradiction fun hne_z => hnot ⟨z, hz, hne_z⟩)
    · intro z hz
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
      have hx0_eq : x0 = XXREAL_0.posInfty := Classical.byContradiction fun hne_x => hnot ⟨x0, hx0, hne_x⟩
      rw [(TARSKI.def1 _ _).mp hz, ← hx0_eq]; exact hx0
  obtain ⟨x, hxX, hx_ne⟩ := hex
  rcases XXREAL_0.th10 hr (hX x hxX) (hlb.2 x hxX) with hR | hP
  · exact ⟨x, hR, hxX⟩
  · exact (hx_ne hP).elim


-- ============================================================
-- Part 2: th51–th96 and remaining interval/cluster registrations
-- ============================================================

theorem th51 {X : TarskiSet.{u}} (h : isUpperBound X XXREAL_0.negInfty) :
    X ⊆ TARSKI.singleton XXREAL_0.negInfty := fun x hx =>
  (TARSKI.def1 _ _).mpr (XXREAL_0.th6 (h.2 x hx))

theorem th52 {X : TarskiSet.{u}} (h : isLowerBound X XXREAL_0.posInfty) :
    X ⊆ TARSKI.singleton XXREAL_0.posInfty := fun x hx =>
  (TARSKI.def1 _ _).mpr (XXREAL_0.th4 (h.2 x hx))

theorem th53 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hy : ∃ y, isUpperBound X y ∧ y ≠ XXREAL_0.posInfty) :
    isBoundedAbove X := by
  obtain ⟨y, hyub, hyne⟩ := hy
  rcases XXREAL_0.th14 hyub.1 with hR | hP | hN
  · exact ⟨y, hR, hyub⟩
  · exact (hyne hP).elim
  · rw [hN] at hyub
    refine ⟨∅, zero_isReal, rE zero_isReal, fun z hz => ?_⟩
    exact XXREAL_0.th2 (hX z hz) XXREAL_0.negInfty_isExtReal (rE zero_isReal) (hyub.2 z hz) (XXREAL_0.th5 ∅)

theorem th54 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hy : ∃ y, isLowerBound X y ∧ y ≠ XXREAL_0.negInfty) :
    isBoundedBelow X := by
  obtain ⟨y, hylb, hyne⟩ := hy
  rcases XXREAL_0.th14 hylb.1 with hR | hP | hN
  · exact ⟨y, hR, hylb⟩
  · rw [hP] at hylb
    refine ⟨∅, zero_isReal, rE zero_isReal, fun z hz => ?_⟩
    exact XXREAL_0.th2 (rE zero_isReal) XXREAL_0.posInfty_isExtReal (hX z hz) (XXREAL_0.th3 ∅) (hylb.2 z hz)
  · exact (hyne hN).elim

theorem th55 {X x : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hub : isUpperBound X x) (hx : x ∈ X) : x = sup X :=
  (def3 hX hub.1).mpr ⟨hub, fun _ hu => hu.2 x hx⟩

theorem th56 {X x : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hlb : isLowerBound X x) (hx : x ∈ X) : x = inf X :=
  (def4 hX hlb.1).mpr ⟨hlb, fun _ hl => hl.2 x hx⟩

theorem th57 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hne : X ≠ ∅) (hba : isBoundedAbove X) (hneq : X ≠ TARSKI.singleton XXREAL_0.negInfty) :
    sup X ∈ NUMBERS.REAL := by
  obtain ⟨x, hxR, hxX⟩ := th49 hX hne hba hneq
  obtain ⟨r, hr, hub⟩ := hba
  have h1 : x ≤ᵉ sup X := th4 hX hxX
  have h2 : sup X ≤ᵉ r := (def3_spec hX).2 r hub
  rcases XXREAL_0.th13 hr (sup_isExtReal X) h2 with hR | hN
  · exact hR
  · rw [hN] at h1
    exact (XXREAL_0.th11 (XXREAL_0.th6 h1 ▸ hxR)).elim

theorem th58 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X)
    (hne : X ≠ ∅) (hbb : isBoundedBelow X) (hneq : X ≠ TARSKI.singleton XXREAL_0.posInfty) :
    inf X ∈ NUMBERS.REAL := by
  obtain ⟨x, hxR, hxX⟩ := th50 hX hne hbb hneq
  obtain ⟨r, hr, hlb⟩ := hbb
  have h1 : r ≤ᵉ inf X := (def4_spec hX).2 r hlb
  have h2 : inf X ≤ᵉ x := th3 hX hxX
  rcases XXREAL_0.th10 hr (inf_isExtReal X) h1 with hR | hP
  · exact hR
  · rw [hP] at h2
    exact (XXREAL_0.th8 (XXREAL_0.th4 h2 ▸ hxR)).elim

theorem th59 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y) (hsub : X ⊆ Y) :
    sup X ≤ᵉ sup Y :=
  (def3_spec hX).2 (sup Y) (th6 hsub (def3_spec hY).1)

theorem th60 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y) (hsub : X ⊆ Y) :
    inf Y ≤ᵉ inf X :=
  (def4_spec hX).2 (inf Y) (th5 hsub (def4_spec hY).1)

theorem th61 {X x : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hx : XXREAL_0.isExtReal x)
    (hex : ∃ y, XXREAL_0.isExtReal y ∧ y ∈ X ∧ x ≤ᵉ y) :
    x ≤ᵉ sup X := by
  obtain ⟨y, hy, hyX, hxy⟩ := hex
  exact XXREAL_0.th2 hx hy (sup_isExtReal X) hxy (th4 hX hyX)

theorem th62 {X x : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (hx : XXREAL_0.isExtReal x)
    (hex : ∃ y, XXREAL_0.isExtReal y ∧ y ∈ X ∧ y ≤ᵉ x) :
    inf X ≤ᵉ x := by
  obtain ⟨y, hy, hyX, hyx⟩ := hex
  exact XXREAL_0.th2 (inf_isExtReal X) hy hx (th3 hX hyX) hyx

theorem th63 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y)
    (h : ∀ x, XXREAL_0.isExtReal x → x ∈ X → ∃ y, XXREAL_0.isExtReal y ∧ y ∈ Y ∧ x ≤ᵉ y) :
    sup X ≤ᵉ sup Y :=
  (def3_spec hX).2 (sup Y) ⟨sup_isExtReal Y, fun x hx => th61 hY (hX x hx) (h x (hX x hx) hx)⟩

theorem th64 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y)
    (h : ∀ y, XXREAL_0.isExtReal y → y ∈ Y → ∃ x, XXREAL_0.isExtReal x ∧ x ∈ X ∧ x ≤ᵉ y) :
    inf X ≤ᵉ inf Y :=
  (def4_spec hY).2 (inf X) ⟨inf_isExtReal X, fun y hy => th62 hX (hY y hy) (h y (hY y hy) hy)⟩

theorem th65 {X Y x y : TarskiSet.{u}} (hx : isUpperBound X x) (hy : isUpperBound Y y) :
    isUpperBound (X ∩ Y) (XXREAL_0.min x y) := by
  refine ⟨XXREAL_0.min_isExtReal hx.1 hy.1, fun z hz => ?_⟩
  have ⟨hzX, hzY⟩ := (XBOOLE_0.def4 _ _ _).mp hz
  rcases ext_le_total hx.1 hy.1 with h | h
  · rw [min_eq_left h]; exact hx.2 z hzX
  · rw [min_eq_right hx.1 hy.1 h]; exact hy.2 z hzY

theorem th66 {X Y x y : TarskiSet.{u}} (hx : isLowerBound X x) (hy : isLowerBound Y y) :
    isLowerBound (X ∩ Y) (XXREAL_0.max x y) := by
  refine ⟨XXREAL_0.max_isExtReal hx.1 hy.1, fun z hz => ?_⟩
  have ⟨hzX, hzY⟩ := (XBOOLE_0.def4 _ _ _).mp hz
  rcases ext_le_total hx.1 hy.1 with h | h
  · rw [max_eq_right hx.1 hy.1 h]; exact hy.2 z hzY
  · rw [max_eq_left h]; exact hx.2 z hzX

theorem th67 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y) :
    sup (X ∩ Y) ≤ᵉ XXREAL_0.min (sup X) (sup Y) := by
  have hXY : MEMBERED.isExtRealMembered (X ∩ Y) := fun z hz => hX z ((XBOOLE_0.def4 _ _ _).mp hz).1
  exact (def3_spec hXY).2 _ (th65 (def3_spec hX).1 (def3_spec hY).1)

theorem th68 {X Y : TarskiSet.{u}}
    (hX : MEMBERED.isExtRealMembered X) (hY : MEMBERED.isExtRealMembered Y) :
    XXREAL_0.max (inf X) (inf Y) ≤ᵉ inf (X ∩ Y) := by
  have hXY : MEMBERED.isExtRealMembered (X ∩ Y) := fun z hz => hX z ((XBOOLE_0.def4 _ _ _).mp hz).1
  exact (def4_spec hXY).2 _ (th66 (def4_spec hX).1 (def4_spec hY).1)

theorem th69 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A) :
    A ⊆ XXREAL_1.closedInt (inf A) (sup A) := fun x hx =>
  (XXREAL_1.th1 (hA x hx)).mpr ⟨th3 hA hx, th4 hA hx⟩

theorem th70 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (heq : sup A = inf A) : A = TARSKI.singleton (inf A) := by
  have hne : A ≠ ∅ := (th40 hA).mpr (by rw [heq]; exact XXREAL_0.le_refl (inf_isExtReal A))
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx
    have h1 := th3 hA hx
    have h2 := heq ▸ th4 hA hx
    exact (TARSKI.def1 _ _).mpr (XXREAL_0.th1 (hA x hx) (inf_isExtReal A) h2 h1)
  · intro x hx
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hne
    have haeq : a = inf A :=
      XXREAL_0.th1 (hA a ha) (inf_isExtReal A) (heq ▸ th4 hA ha) (th3 hA ha)
    rw [(TARSKI.def1 _ _).mp hx, ← haeq]; exact ha

theorem th71 {A x y : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hy : XXREAL_0.isExtReal y) (hxy : x ≤ᵉ y) (hx : isUpperBound A x) :
    isUpperBound A y :=
  ⟨hy, fun z hz => XXREAL_0.th2 (hA z hz) hx.1 hy (hx.2 z hz) hxy⟩

theorem th72 {A x y : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hy : XXREAL_0.isExtReal y) (hyx : y ≤ᵉ x) (hx : isLowerBound A x) :
    isLowerBound A y :=
  ⟨hy, fun z hz => XXREAL_0.th2 hy hx.1 (hA z hz) hyx (hx.2 z hz)⟩

theorem th73 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A) :
    isBoundedAbove A ↔ sup A ≠ XXREAL_0.posInfty := by
  constructor
  · rintro ⟨r, hr, hub⟩ heq
    have hle : sup A ≤ᵉ r := (def3_spec hA).2 r hub
    rw [heq] at hle
    exact XXREAL_0.th8 (XXREAL_0.th4 hle ▸ hr)
  · intro hne
    exact th53 hA ⟨sup A, (def3_spec hA).1, hne⟩

theorem th74 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A) :
    isBoundedBelow A ↔ inf A ≠ XXREAL_0.negInfty := by
  constructor
  · rintro ⟨r, hr, hlb⟩ heq
    have hle : r ≤ᵉ inf A := (def4_spec hA).2 r hlb
    rw [heq] at hle
    exact XXREAL_0.th11 (XXREAL_0.th6 hle ▸ hr)
  · intro hne
    exact th54 hA ⟨inf A, (def4_spec hA).1, hne⟩

-- Interval registrations
theorem ExtREAL_isInterval : isInterval (NUMBERS.ExtREAL : TarskiSet.{u}) :=
  fun r s _ _ _ _ => XXREAL_1.closedInt_isExtRealMembered r s

theorem REAL_isInterval : isInterval (NUMBERS.REAL : TarskiSet.{u}) :=
  fun r s _ _ hr hs z hz => by
    have hze := XXREAL_1.closedInt_isExtRealMembered r s z hz
    have ⟨h1, h2⟩ := (XXREAL_1.th1 hze).mp hz
    rcases XXREAL_0.th10 hr hze h1 with hR | hP
    · exact hR
    · rw [hP] at h2; exact (XXREAL_0.th8 (XXREAL_0.th4 h2 ▸ hs)).elim

theorem inter_isInterval {A B : TarskiSet.{u}} (hA : isInterval A) (hB : isInterval B) :
    isInterval (A ∩ B) := fun r s hr hs hrAB hsAB z hz =>
  (XBOOLE_0.def4 _ _ _).mpr
    ⟨hA r s hr hs ((XBOOLE_0.def4 _ _ _).mp hrAB).1 ((XBOOLE_0.def4 _ _ _).mp hsAB).1 z hz,
     hB r s hr hs ((XBOOLE_0.def4 _ _ _).mp hrAB).2 ((XBOOLE_0.def4 _ _ _).mp hsAB).2 z hz⟩

theorem halfOpenL_non_leftEnd {r s : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (hs : XXREAL_0.isExtReal s) :
    ¬ isLeftEnd (XXREAL_1.halfOpenL r s) := by
  intro hL
  rcases ext_le_total hs hr with hle | hge
  · have hemp : XXREAL_1.halfOpenL r s = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
      have hze := XXREAL_1.halfOpenL_isExtRealMembered r s z hz
      have ⟨h1, h2⟩ := (XXREAL_1.th2 hze).mp hz
      exact (not_lt_iff_le hr hze).mpr (XXREAL_0.th2 hze hs hr h2 hle) h1
    exact leftEnd_nonempty hL hemp
  · by_cases heq : r = s
    · subst heq
      have hemp : XXREAL_1.halfOpenL r r = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
        have hze := XXREAL_1.halfOpenL_isExtRealMembered r r z hz
        have ⟨h1, h2⟩ := (XXREAL_1.th2 hze).mp hz
        exact h1.2 (XXREAL_0.th1 hr hze h1.1 h2)
      exact leftEnd_nonempty hL hemp
    · have hlt : r <ᵉ s := ⟨hge, heq⟩
      have hinf := th27 hr hs hlt
      unfold isLeftEnd at hL; rw [hinf] at hL
      exact ((XXREAL_1.th2 hr).mp hL).1.2 rfl

theorem halfOpenR_non_rightEnd {r s : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (hs : XXREAL_0.isExtReal s) :
    ¬ isRightEnd (XXREAL_1.halfOpenR r s) := by
  intro hR
  rcases ext_le_total hs hr with hle | hge
  · have hemp : XXREAL_1.halfOpenR r s = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
      have hze := XXREAL_1.halfOpenR_isExtRealMembered r s z hz
      have ⟨h1, h2⟩ := (XXREAL_1.th3 hze).mp hz
      exact (not_lt_iff_le hze hs).mpr (XXREAL_0.th2 hs hr hze hle h1) h2
    exact rightEnd_nonempty hR hemp
  · by_cases heq : r = s
    · subst heq; exact rightEnd_nonempty hR (XXREAL_1.th18 hr)
    · have hlt : r <ᵉ s := ⟨hge, heq⟩
      have hsup := th31 hr hs hlt
      unfold isRightEnd at hR; rw [hsup] at hR
      exact ((XXREAL_1.th3 hs).mp hR).2.2 rfl

theorem openInt_non_ends {r s : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (hs : XXREAL_0.isExtReal s) :
    ¬ isLeftEnd (XXREAL_1.openInt r s) ∧ ¬ isRightEnd (XXREAL_1.openInt r s) := by
  constructor
  · intro hL
    rcases ext_le_total hs hr with hle | hge
    · have hemp : XXREAL_1.openInt r s = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
        have hze := XXREAL_1.openInt_isExtRealMembered r s z hz
        have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
        exact (not_lt_iff_le hr hze).mpr (XXREAL_0.th2 hze hs hr h2.1 hle) h1
      exact leftEnd_nonempty hL hemp
    · by_cases heq : r = s
      · subst heq
        have hemp : XXREAL_1.openInt r r = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
          have hze := XXREAL_1.openInt_isExtRealMembered r r z hz
          have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
          exact h1.2 (XXREAL_0.th1 hr hze h1.1 h2.1)
        exact leftEnd_nonempty hL hemp
      · have hinf := th28 hr hs ⟨hge, heq⟩
        unfold isLeftEnd at hL; rw [hinf] at hL
        exact ((XXREAL_1.th4 hr).mp hL).1.2 rfl
  · intro hR
    rcases ext_le_total hs hr with hle | hge
    · have hemp : XXREAL_1.openInt r s = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
        have hze := XXREAL_1.openInt_isExtRealMembered r s z hz
        have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
        exact (not_lt_iff_le hze hs).mpr (XXREAL_0.th2 hs hr hze hle h1.1) h2
      exact rightEnd_nonempty hR hemp
    · by_cases heq : r = s
      · subst heq
        have hemp : XXREAL_1.openInt r r = ∅ := XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
          have hze := XXREAL_1.openInt_isExtRealMembered r r z hz
          have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
          exact h1.2 (XXREAL_0.th1 hr hze h1.1 h2.1)
        exact rightEnd_nonempty hR hemp
      · have hsup := th32 hr hs ⟨hge, heq⟩
        unfold isRightEnd at hR; rw [hsup] at hR
        exact ((XXREAL_1.th4 hs).mp hR).2.2 rfl

-- Helper theorems th94, th95 early so th75–th89 can use them cleanly!
theorem th94 {A r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hr : XXREAL_0.isExtReal r) (hlt : r <ᵉ sup A) :
    ∃ s, XXREAL_0.isExtReal s ∧ s ∈ A ∧ r <ᵉ s :=
  Classical.byContradiction fun hnot => by
    have hub : isUpperBound A r := ⟨hr, fun s hs =>
      (not_lt_iff_le hr (hA s hs)).mp fun hrs => hnot ⟨s, hA s hs, hs, hrs⟩⟩
    exact (not_lt_iff_le hr (sup_isExtReal A)).mpr ((def3_spec hA).2 r hub) hlt

theorem th95 {A r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hr : XXREAL_0.isExtReal r) (hlt : inf A <ᵉ r) :
    ∃ s, XXREAL_0.isExtReal s ∧ s ∈ A ∧ s <ᵉ r :=
  Classical.byContradiction fun hnot => by
    have hlb : isLowerBound A r := ⟨hr, fun s hs =>
      (not_lt_iff_le (hA s hs) hr).mp fun hsr => hnot ⟨s, hA s hs, hs, hsr⟩⟩
    exact (not_lt_iff_le (inf_isExtReal A) hr).mpr ((def4_spec hA).2 r hlb) hlt

theorem th75 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hL : isLeftEnd A) (hR : isRightEnd A) (hI : isInterval A) :
    A = XXREAL_1.closedInt (min A) (max A) :=
  XBOOLE_0.def10.mpr ⟨th69 hA, hI (inf A) (sup A) (inf_isExtReal A) (sup_isExtReal A) hL hR⟩

theorem th76 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hnL : ¬ isLeftEnd A) (hR : isRightEnd A) (hI : isInterval A) :
    A = XXREAL_1.halfOpenL (inf A) (max A) := by
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx
    have h1 := th3 hA hx
    have hne : inf A ≠ x := fun h => hnL (show inf A ∈ A from h ▸ hx)
    exact (XXREAL_1.th2 (hA x hx)).mpr ⟨⟨h1, hne⟩, th4 hA hx⟩
  · intro x hx
    have hxe := XXREAL_1.halfOpenL_isExtRealMembered (inf A) (max A) x hx
    have ⟨h1, h2⟩ := (XXREAL_1.th2 hxe).mp hx
    obtain ⟨s, hse, hsA, hsx⟩ := th95 hA hxe h1
    exact hI s (sup A) hse (sup_isExtReal A) hsA hR x ((XXREAL_1.th1 hxe).mpr ⟨hsx.1, h2⟩)

theorem th77 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hL : isLeftEnd A) (hnR : ¬ isRightEnd A) (hI : isInterval A) :
    A = XXREAL_1.halfOpenR (min A) (sup A) := by
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx
    have h2 := th4 hA hx
    have hne : x ≠ sup A := fun h => hnR (show sup A ∈ A from h ▸ hx)
    exact (XXREAL_1.th3 (hA x hx)).mpr ⟨th3 hA hx, ⟨h2, hne⟩⟩
  · intro x hx
    have hxe := XXREAL_1.halfOpenR_isExtRealMembered (min A) (sup A) x hx
    have ⟨h1, h2⟩ := (XXREAL_1.th3 hxe).mp hx
    obtain ⟨s, hse, hsA, hxs⟩ := th94 hA hxe h2
    exact hI (inf A) s (inf_isExtReal A) hse hL hsA x ((XXREAL_1.th1 hxe).mpr ⟨h1, hxs.1⟩)

theorem th78 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hnL : ¬ isLeftEnd A) (hnR : ¬ isRightEnd A) (_hne : A ≠ ∅) (hI : isInterval A) :
    A = XXREAL_1.openInt (inf A) (sup A) := by
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx
    have h1 := th3 hA hx
    have h2 := th4 hA hx
    exact (XXREAL_1.th4 (hA x hx)).mpr ⟨⟨h1, fun h => hnL (show inf A ∈ A from h ▸ hx)⟩, ⟨h2, fun h => hnR (show sup A ∈ A from h ▸ hx)⟩⟩
  · intro x hx
    have hxe := XXREAL_1.openInt_isExtRealMembered (inf A) (sup A) x hx
    have ⟨h1, h2⟩ := (XXREAL_1.th4 hxe).mp hx
    obtain ⟨s1, hs1e, hs1A, hs1x⟩ := th95 hA hxe h1
    obtain ⟨s2, hs2e, hs2A, hxs2⟩ := th94 hA hxe h2
    exact hI s1 s2 hs1e hs2e hs1A hs2A x ((XXREAL_1.th1 hxe).mpr ⟨hs1x.1, hxs2.1⟩)

theorem th79 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hnL : ¬ isLeftEnd A) (hnR : ¬ isRightEnd A) (hI : isInterval A) :
    ∃ r s, XXREAL_0.isExtReal r ∧ XXREAL_0.isExtReal s ∧ r ≤ᵉ s ∧ A = XXREAL_1.openInt r s := by
  by_cases hne : A = ∅
  · subst hne
    refine ⟨∅, ∅, rE zero_isReal, rE zero_isReal, XXREAL_0.le_refl (rE zero_isReal), ?_⟩
    exact (XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
      have hze := XXREAL_1.openInt_isExtRealMembered ∅ ∅ z hz
      have ⟨h1, h2⟩ := (XXREAL_1.th4 hze).mp hz
      exact h1.2 (XXREAL_0.th1 (rE zero_isReal) hze h1.1 h2.1)).symm
  · exact ⟨inf A, sup A, inf_isExtReal A, sup_isExtReal A, (th40 hA).mp hne, th78 hA hnL hnR hne hI⟩

theorem th80 {A x y r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hI : isInterval A) (hr : XXREAL_0.isExtReal r)
    (hx : x ∈ A) (hy : y ∈ A) (hxr : x ≤ᵉ r) (hry : r ≤ᵉ y) : r ∈ A :=
  hI x y (hA x hx) (hA y hy) hx hy r ((XXREAL_1.th1 hr).mpr ⟨hxr, hry⟩)

theorem th81 {A x r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hI : isInterval A) (hr : XXREAL_0.isExtReal r)
    (hx : x ∈ A) (hxr : x ≤ᵉ r) (hrsup : r <ᵉ sup A) : r ∈ A := by
  obtain ⟨y, _, hyA, hry⟩ := th94 hA hr hrsup
  exact th80 hA hI hr hx hyA hxr hry.1

theorem th82 {A x r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hI : isInterval A) (hr : XXREAL_0.isExtReal r)
    (hx : x ∈ A) (hinf : inf A <ᵉ r) (hrx : r ≤ᵉ x) : r ∈ A := by
  obtain ⟨y, _, hyA, hyr⟩ := th95 hA hr hinf
  exact th80 hA hI hr hyA hx hyr.1 hrx

theorem th83 {A r : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (hI : isInterval A) (hr : XXREAL_0.isExtReal r)
    (hinf : inf A <ᵉ r) (hsup : r <ᵉ sup A) : r ∈ A := by
  obtain ⟨x, _, hxA, hxr⟩ := th95 hA hr hinf
  exact th81 hA hI hr hxA hxr.1 hsup

theorem th84 {A : TarskiSet.{u}}
    (h : ∀ x y r, XXREAL_0.isExtReal x → XXREAL_0.isExtReal y → XXREAL_0.isExtReal r →
      x ∈ A → y ∈ A → x <ᵉ r → r <ᵉ y → r ∈ A) :
    isInterval A := fun x y hx hy hxA hyA r hr => by
  have hre := XXREAL_1.closedInt_isExtRealMembered x y r hr
  have ⟨hxr, hry⟩ := (XXREAL_1.th1 hre).mp hr
  by_cases h1 : x = r
  · exact h1 ▸ hxA
  · by_cases h2 : r = y
    · exact h2.symm ▸ hyA
    · exact h x y r hx hy hre hxA hyA ⟨hxr, h1⟩ ⟨hry, h2⟩

theorem th85 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (h : ∀ x r, XXREAL_0.isExtReal x → XXREAL_0.isExtReal r → x ∈ A → x <ᵉ r → r <ᵉ sup A → r ∈ A) :
    isInterval A :=
  th84 fun x _ r hx hy hr hxA hyA hxr hry =>
    h x r hx hr hxA hxr (lt_trans_le hr hy (sup_isExtReal A) hry (th4 hA hyA))

theorem th86 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (h : ∀ y r, XXREAL_0.isExtReal y → XXREAL_0.isExtReal r → y ∈ A → inf A <ᵉ r → r <ᵉ y → r ∈ A) :
    isInterval A :=
  th84 fun _ y r hx hy hr hxA hyA hxr hry =>
    h y r hy hr hyA (le_trans_lt (inf_isExtReal A) hx hr (th3 hA hxA) hxr) hry

theorem th87 {A : TarskiSet.{u}} (hA : MEMBERED.isExtRealMembered A)
    (h : ∀ r, XXREAL_0.isExtReal r → inf A <ᵉ r → r <ᵉ sup A → r ∈ A) :
    isInterval A :=
  th84 fun _ _ r hx hy hr hxA hyA hxr hry =>
    h r hr (le_trans_lt (inf_isExtReal A) hx hr (th3 hA hxA) hxr)
      (lt_trans_le hr hy (sup_isExtReal A) hry (th4 hA hyA))

theorem th88 {A : TarskiSet.{u}}
    (h : ∀ x y r, XXREAL_0.isExtReal x → XXREAL_0.isExtReal y → XXREAL_0.isExtReal r →
      x ∈ A → y ∈ A → x ≤ᵉ r → r ≤ᵉ y → r ∈ A) :
    isInterval A :=
  th84 fun x y r hx hy hr hxA hyA hxr hry => h x y r hx hy hr hxA hyA hxr.1 hry.1

theorem th89 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (hIA : isInterval A) (hIB : isInterval B) (hmeets : ¬ XBOOLE_0.misses A B) :
    isInterval (A ∪ B) := by
  have hne : A ∩ B ≠ ∅ := fun h => hmeets h
  obtain ⟨c, hc⟩ := XBOOLE_0.th7 hne
  have ⟨hcA, hcB⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  have hce := hA c hcA
  refine th88 fun x y r hx hy hr hxAB hyAB hxr hry => ?_
  rw [XBOOLE_0.def3]
  rcases (XBOOLE_0.def3 _ _ _).mp hxAB with hxA | hxB <;>
  rcases (XBOOLE_0.def3 _ _ _).mp hyAB with hyA | hyB
  · exact Or.inl (th80 hA hIA hr hxA hyA hxr hry)
  · rcases ext_le_total hr hce with hrc | hcr
    · exact Or.inl (th80 hA hIA hr hxA hcA hxr hrc)
    · exact Or.inr (th80 hB hIB hr hcB hyB hcr hry)
  · rcases ext_le_total hr hce with hrc | hcr
    · exact Or.inr (th80 hB hIB hr hxB hcB hxr hrc)
    · exact Or.inl (th80 hA hIA hr hcA hyA hcr hry)
  · exact Or.inr (th80 hB hIB hr hxB hyB hxr hry)

theorem th90 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (hIA : isInterval A) (hLB : isLeftEnd B) (hIB : isInterval B)
    (heq : sup A = inf B) :
    isInterval (A ∪ B) := by
  refine th88 fun x y r hx hy hr hxAB hyAB hxr hry => ?_
  rw [XBOOLE_0.def3]
  rcases (XBOOLE_0.def3 _ _ _).mp hxAB with hxA | hxB <;>
  rcases (XBOOLE_0.def3 _ _ _).mp hyAB with hyA | hyB
  · exact Or.inl (th80 hA hIA hr hxA hyA hxr hry)
  · rcases ext_le_total hr (inf_isExtReal B) with hrc | hcr
    · by_cases hreq : r = inf B
      · exact Or.inr (hreq ▸ hLB)
      · exact Or.inl (th81 hA hIA hr hxA hxr (heq.symm ▸ ⟨hrc, hreq⟩))
    · exact Or.inr (th80 hB hIB hr hLB hyB hcr hry)
  · -- x ∈ B, y ∈ A: inf B ≤ x ≤ r ≤ y ≤ sup A = inf B, so r = inf B ∈ B!
    have h1 : inf B ≤ᵉ r := XXREAL_0.th2 (inf_isExtReal B) hx hr (th3 hB hxB) hxr
    have h2 : r ≤ᵉ inf B := heq ▸ XXREAL_0.th2 hr hy (sup_isExtReal A) hry (th4 hA hyA)
    exact Or.inr (XXREAL_0.th1 hr (inf_isExtReal B) h2 h1 ▸ hLB)
  · exact Or.inr (th80 hB hIB hr hxB hyB hxr hry)

theorem th91 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (hRA : isRightEnd A) (hIA : isInterval A) (hIB : isInterval B)
    (heq : sup A = inf B) :
    isInterval (A ∪ B) := by
  refine th88 fun x y r hx hy hr hxAB hyAB hxr hry => ?_
  rw [XBOOLE_0.def3]
  rcases (XBOOLE_0.def3 _ _ _).mp hxAB with hxA | hxB <;>
  rcases (XBOOLE_0.def3 _ _ _).mp hyAB with hyA | hyB
  · exact Or.inl (th80 hA hIA hr hxA hyA hxr hry)
  · rcases ext_le_total hr (sup_isExtReal A) with hrc | hcr
    · exact Or.inl (th80 hA hIA hr hxA hRA hxr hrc)
    · by_cases hreq : sup A = r
      · exact Or.inl (hreq ▸ hRA)
      · exact Or.inr (th82 hB hIB hr hyB (heq ▸ ⟨hcr, hreq⟩) hry)
  · have h1 : sup A ≤ᵉ r := heq.symm ▸ XXREAL_0.th2 (inf_isExtReal B) hx hr (th3 hB hxB) hxr
    have h2 : r ≤ᵉ sup A := XXREAL_0.th2 hr hy (sup_isExtReal A) hry (th4 hA hyA)
    exact Or.inl (XXREAL_0.th1 hr (sup_isExtReal A) h2 h1 ▸ hRA)
  · exact Or.inr (th80 hB hIB hr hxB hyB hxr hry)

theorem th92 {A : TarskiSet.{u}} (hne : A ≠ ∅)
    (h : ∀ r, r ∈ A → r ≤ᵉ XXREAL_0.negInfty) :
    A = TARSKI.singleton XXREAL_0.negInfty := by
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx; exact (TARSKI.def1 _ _).mpr (XXREAL_0.th6 (h x hx))
  · intro x hx
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hne
    rw [(TARSKI.def1 _ _).mp hx, ← XXREAL_0.th6 (h a ha)]; exact ha

theorem th93 {A : TarskiSet.{u}} (hne : A ≠ ∅)
    (h : ∀ r, r ∈ A → XXREAL_0.posInfty ≤ᵉ r) :
    A = TARSKI.singleton XXREAL_0.posInfty := by
  apply XBOOLE_0.def10.mpr
  constructor
  · intro x hx; exact (TARSKI.def1 _ _).mpr (XXREAL_0.th4 (h x hx))
  · intro x hx
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hne
    rw [(TARSKI.def1 _ _).mp hx, ← XXREAL_0.th4 (h a ha)]; exact ha

theorem th96 {A B : TarskiSet.{u}}
    (hA : MEMBERED.isExtRealMembered A) (hB : MEMBERED.isExtRealMembered B)
    (h : ∀ r s, r ∈ A → s ∈ B → r ≤ᵉ s) :
    sup A ≤ᵉ inf B :=
  (def4_spec hB).2 (sup A)
    ⟨sup_isExtReal A, fun s hs => (def3_spec hA).2 s ⟨hB s hs, fun r hr => h r s hr hs⟩⟩

end XXREAL_2
