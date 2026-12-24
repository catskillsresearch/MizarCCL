/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xcmplx_1.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ARYTM_2
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0

/-!
# Complex Numbers - Basic Theorems

1–1 Lean rendering of Mizar article `XCMPLX_1`
(`vendor/mml/xcmplx_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 51 in `mizarccl_translation_order.yaml`).

Covers:
- All 235 theorem slots (`th1`–`th235`; no canceled slots) and
  all 19 lemmas (`lm1`–`lm19`) for the complex field operations
  `+`, `-`, `*`, `"`, `/` on `XCMPLX_0.isComplex`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace XCMPLX_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div

/-- Numerals `2, 3, 4` as natural ordinals. -/
noncomputable abbrev two : TarskiSet.{u} := NUMBERS.two
noncomputable def three : TarskiSet.{u} := ORDINAL1.succ NUMBERS.two
noncomputable def four : TarskiSet.{u} := ORDINAL1.succ three

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex zero_mem_REAL

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex one_mem_REAL

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem one_mem_omega : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp ARYTM_3.lm2

private theorem two_mem_omega : (two : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2)

private theorem three_mem_omega : (three : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ARYTM_3.lm2))

private theorem four_mem_omega : (four : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ARYTM_3.lm2)))

private theorem two_isComplex : XCMPLX_0.isComplex (two : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex (NUMBERS.NAT_sub_REAL _ two_mem_omega)

private theorem three_isComplex : XCMPLX_0.isComplex (three : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex (NUMBERS.NAT_sub_REAL _ three_mem_omega)

private theorem four_isComplex : XCMPLX_0.isComplex (four : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex (NUMBERS.NAT_sub_REAL _ four_mem_omega)

private theorem succ_eq_add_one {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnR : n ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL _ hn
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 _ hn
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real hnR one_mem_REAL, ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n hn) (ARYTM_2.lm5 FUNCT_3.one one_mem_omega),
      ← ARYTM_2.lm45 hn one_mem_omega, NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal ((ORDINAL1.def12 _).mpr hn))
                    (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal ((ORDINAL1.def12 _).mpr hn))]

private theorem two_eq : (two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  succ_eq_add_one one_mem_omega

private theorem three_eq : (three : TarskiSet.{u}) = two +ᶜ FUNCT_3.one :=
  succ_eq_add_one two_mem_omega

private theorem four_eq : (four : TarskiSet.{u}) = three +ᶜ FUNCT_3.one :=
  succ_eq_add_one three_mem_omega

private theorem two_ne_zero : (two : TarskiSet.{u}) ≠ ∅ := by
  intro h; have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem three_ne_zero : (three : TarskiSet.{u}) ≠ ∅ := by
  intro h; have h1 : (two : TarskiSet.{u}) ∈ three := ORDINAL1.th6 two
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem four_ne_zero : (four : TarskiSet.{u}) ≠ ∅ := by
  intro h; have h1 : (three : TarskiSet.{u}) ∈ four := ORDINAL1.th6 three
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

/-! ## Core field laws on `XCMPLX_0.isComplex` -/

private theorem add_zero {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_mem_REAL zero_mem_REAL,
      ARYTM_0.th11 hr zero_mem_REAL rfl, ARYTM_0.th11 hs zero_mem_REAL rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero ha]

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero]

private theorem neg_add_self {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (-ᶜ a) +ᶜ a = ∅ := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) ha, XCMPLX_0.def6 ha]

private theorem mul_one {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_mem_REAL zero_mem_REAL,
      ARYTM_0.th19 hr one_mem_REAL rfl,
      ARYTM_0.th12 hs zero_mem_REAL rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_mem_REAL rfl,
      ARYTM_0.th12 hr zero_mem_REAL rfl,
      ARYTM_0.th19 hs one_mem_REAL rfl,
      ARYTM_0.add_comm zero_mem_REAL hs, ARYTM_0.th11 hs zero_mem_REAL rfl]

private theorem one_mul {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one ha]

private theorem mul_zero {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zero_mem_REAL zero_mem_REAL,
      ARYTM_0.th12 hr zero_mem_REAL rfl, ARYTM_0.th12 hs zero_mem_REAL rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_mem_REAL zero_mem_REAL rfl]

private theorem zero_mul {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex ha, mul_zero ha]

private theorem add_four {a b c d : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL)
    (hc : c ∈ NUMBERS.REAL) (hd : d ∈ NUMBERS.REAL) :
    ARYTM_0.add (ARYTM_0.add a b) (ARYTM_0.add c d) =
      ARYTM_0.add (ARYTM_0.add a c) (ARYTM_0.add b d) := by
  rw [← ARYTM_0.th23 ha hb (ARYTM_0.add_mem_REAL hc hd),
      ← ARYTM_0.th23 ha hc (ARYTM_0.add_mem_REAL hb hd)]
  congr 1
  rw [ARYTM_0.th23 hb hc hd, ARYTM_0.add_comm hb hc, ← ARYTM_0.th23 hc hb hd]

/-! ## `Th1`–`Th13`: addition, multiplication, distributivity -/

/-- `XCMPLX_1:1` — `a + (b + c) = (a + b) + c`. -/
theorem th1 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a +ᶜ (b +ᶜ c) = (a +ᶜ b) +ᶜ c := by
  obtain ⟨a1, a2, ha1, ha2, rfl⟩ := ARYTM_0.th9 ha
  obtain ⟨b1, b2, hb1, hb2, rfl⟩ := ARYTM_0.th9 hb
  obtain ⟨c1, c2, hc1, hc2, rfl⟩ := ARYTM_0.th9 hc
  rw [XCMPLX_0.add_mkComplex hb1 hb2 hc1 hc2,
      XCMPLX_0.add_mkComplex ha1 ha2 (ARYTM_0.add_mem_REAL hb1 hc1) (ARYTM_0.add_mem_REAL hb2 hc2),
      XCMPLX_0.add_mkComplex ha1 ha2 hb1 hb2,
      XCMPLX_0.add_mkComplex (ARYTM_0.add_mem_REAL ha1 hb1) (ARYTM_0.add_mem_REAL ha2 hb2) hc1 hc2,
      ARYTM_0.th23 ha1 hb1 hc1, ARYTM_0.th23 ha2 hb2 hc2]

/-- `XCMPLX_1:2` — `a + c = b + c → a = b`. -/
theorem th2 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (h : a +ᶜ c = b +ᶜ c) : a = b := by
  have h1 := congrArg (fun x => x +ᶜ (-ᶜ c)) h
  rwa [← th1 ha hc (XCMPLX_0.neg_isComplex hc), ← th1 hb hc (XCMPLX_0.neg_isComplex hc),
       XCMPLX_0.def6 hc, add_zero ha, add_zero hb] at h1

/-- `XCMPLX_1:3` — `a = a + b → b = 0`. -/
theorem th3 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a = a +ᶜ b) : b = ∅ := by
  have h1 : b +ᶜ a = ∅ +ᶜ a := by
    rw [XCMPLX_0.add_comm hb ha, zero_add ha]; exact h.symm
  exact th2 hb zero_isComplex ha h1

/-- `XCMPLX_1:4` — `a * (b * c) = (a * b) * c`. -/
theorem th4 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a *ᶜ (b *ᶜ c) = (a *ᶜ b) *ᶜ c :=
  XCMPLX_0.lm3 ha hb hc

/-- `XCMPLX_1:5` — `c ≠ 0 ∧ a * c = b * c → a = b`. -/
theorem th5 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) (h : a *ᶜ c = b *ᶜ c) : a = b := by
  have h1 := congrArg (fun x => x *ᶜ XCMPLX_0.inv c) h
  rwa [← th4 ha hc (XCMPLX_0.inv_isComplex hc), ← th4 hb hc (XCMPLX_0.inv_isComplex hc),
       (XCMPLX_0.def7 hc).1 hc0, mul_one ha, mul_one hb] at h1

/-- `XCMPLX_1:6` — `a * b = 0 → a = 0 ∨ b = 0`. -/
theorem th6 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a *ᶜ b = ∅) : a = ∅ ∨ b = ∅ := by
  by_cases ha0 : a = ∅
  · exact Or.inl ha0
  · by_cases hb0 : b = ∅
    · exact Or.inr hb0
    · exact False.elim (XCMPLX_0.mul_nonzero ha hb ha0 hb0 h)

/-- `XCMPLX_1:7` — `b ≠ 0 ∧ a * b = b → a = 1`. -/
theorem th7 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hb0 : b ≠ ∅) (h : a *ᶜ b = b) : a = FUNCT_3.one :=
  th5 ha one_isComplex hb hb0 (by rw [one_mul hb]; exact h)

/-- `XCMPLX_1:8` — `a * (b + c) = a * b + a * c`. -/
theorem th8 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a *ᶜ (b +ᶜ c) = (a *ᶜ b) +ᶜ (a *ᶜ c) := by
  obtain ⟨a1, a2, ha1, ha2, rfl⟩ := ARYTM_0.th9 ha
  obtain ⟨b1, b2, hb1, hb2, rfl⟩ := ARYTM_0.th9 hb
  obtain ⟨c1, c2, hc1, hc2, rfl⟩ := ARYTM_0.th9 hc
  rw [XCMPLX_0.add_mkComplex hb1 hb2 hc1 hc2,
      XCMPLX_0.mul_mkComplex ha1 ha2 (ARYTM_0.add_mem_REAL hb1 hc1) (ARYTM_0.add_mem_REAL hb2 hc2),
      XCMPLX_0.mul_mkComplex ha1 ha2 hb1 hb2,
      XCMPLX_0.mul_mkComplex ha1 ha2 hc1 hc2,
      XCMPLX_0.add_mkComplex
        (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL ha1 hb1) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL ha2 hb2)))
        (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL ha1 hb2) (ARYTM_0.mul_mem_REAL ha2 hb1))
        (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL ha1 hc1) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL ha2 hc2)))
        (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL ha1 hc2) (ARYTM_0.mul_mem_REAL ha2 hc1))]
  congr 1
  · rw [ARYTM_0.th14 ha1 hb1 hc1, ARYTM_0.th14 ha2 hb2 hc2,
        ARYTM_0.th25 (ARYTM_0.mul_mem_REAL ha2 hb2) (ARYTM_0.mul_mem_REAL ha2 hc2)]
    exact add_four (ARYTM_0.mul_mem_REAL ha1 hb1) (ARYTM_0.mul_mem_REAL ha1 hc1)
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL ha2 hb2))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL ha2 hc2))
  · rw [ARYTM_0.th14 ha1 hb2 hc2, ARYTM_0.th14 ha2 hb1 hc1]
    exact add_four (ARYTM_0.mul_mem_REAL ha1 hb2) (ARYTM_0.mul_mem_REAL ha1 hc2)
      (ARYTM_0.mul_mem_REAL ha2 hb1) (ARYTM_0.mul_mem_REAL ha2 hc1)

private theorem add_mul {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ b) *ᶜ c = (a *ᶜ c) +ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex ha hb) hc, th8 hc ha hb,
      XCMPLX_0.mul_comm hc ha, XCMPLX_0.mul_comm hc hb]

/-- `XCMPLX_1:9` — `(a + b + c) * d = a * d + b * d + c * d`. -/
theorem th9 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    ((a +ᶜ b) +ᶜ c) *ᶜ d = ((a *ᶜ d) +ᶜ (b *ᶜ d)) +ᶜ (c *ᶜ d) := by
  rw [add_mul (XCMPLX_0.add_isComplex ha hb) hc hd, add_mul ha hb hd]

/-- `XCMPLX_1:10` — `(a + b) * (c + d) = a * c + a * d + b * c + b * d`. -/
theorem th10 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a +ᶜ b) *ᶜ (c +ᶜ d) = (((a *ᶜ c) +ᶜ (a *ᶜ d)) +ᶜ (b *ᶜ c)) +ᶜ (b *ᶜ d) := by
  rw [add_mul ha hb (XCMPLX_0.add_isComplex hc hd), th8 ha hc hd, th8 hb hc hd,
      th1 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex ha hc) (XCMPLX_0.mul_isComplex ha hd))
          (XCMPLX_0.mul_isComplex hb hc) (XCMPLX_0.mul_isComplex hb hd)]

/-- `XCMPLX_1:11` — `2 * a = a + a`. -/
theorem th11 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    two *ᶜ a = a +ᶜ a := by
  rw [two_eq, add_mul one_isComplex one_isComplex ha, one_mul ha]

/-- `XCMPLX_1:12` — `3 * a = a + a + a`. -/
theorem th12 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    three *ᶜ a = (a +ᶜ a) +ᶜ a := by
  rw [three_eq, add_mul two_isComplex one_isComplex ha, th11 ha, one_mul ha]

/-- `XCMPLX_1:13` — `4 * a = a + a + a + a`. -/
theorem th13 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    four *ᶜ a = ((a +ᶜ a) +ᶜ a) +ᶜ a := by
  rw [four_eq, add_mul three_isComplex one_isComplex ha, th12 ha, one_mul ha]

/-! ## `Th133`–`Th141` (negation laws proved early as helpers) -/

/-- `XCMPLX_1:133` — `-a = -b → a = b`. -/
theorem th133 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : -ᶜ a = -ᶜ b) : a = b := by
  have := congrArg XCMPLX_0.neg h
  rwa [XCMPLX_0.neg_involutive ha, XCMPLX_0.neg_involutive hb] at this

/-- `XCMPLX_1:134` — `-a = 0 → a = 0`. -/
theorem th134 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (h : -ᶜ a = ∅) : a = ∅ :=
  th133 ha zero_isComplex (h.trans neg_zero.symm)

/-- `XCMPLX_1:139` — `-(a + b) = -a + -b`. -/
theorem th139 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a +ᶜ b) = (-ᶜ a) +ᶜ (-ᶜ b) := by
  symm
  refine XCMPLX_0.neg_uniq (XCMPLX_0.add_isComplex ha hb)
    (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hb)) ?_
  rw [th1 (XCMPLX_0.add_isComplex ha hb) (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hb),
      ← th1 ha hb (XCMPLX_0.neg_isComplex ha),
      XCMPLX_0.add_comm hb (XCMPLX_0.neg_isComplex ha),
      th1 ha (XCMPLX_0.neg_isComplex ha) hb,
      XCMPLX_0.def6 ha, zero_add hb, XCMPLX_0.def6 hb]

/-- `XCMPLX_1:174` — `(-a) * b = -(a * b)`. -/
theorem th174 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) *ᶜ b = -ᶜ (a *ᶜ b) := by
  refine XCMPLX_0.neg_uniq (XCMPLX_0.mul_isComplex ha hb)
    (XCMPLX_0.mul_isComplex (XCMPLX_0.neg_isComplex ha) hb) ?_
  rw [← add_mul ha (XCMPLX_0.neg_isComplex ha) hb, XCMPLX_0.def6 ha, zero_mul hb]

/-- `XCMPLX_1:175` — `(-a) * b = a * (-b)`. -/
theorem th175 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) *ᶜ b = a *ᶜ (-ᶜ b) := by
  rw [th174 ha hb, XCMPLX_0.mul_comm ha (XCMPLX_0.neg_isComplex hb),
      th174 hb ha, XCMPLX_0.mul_comm hb ha]

/-! ## `Th14`–`Th24` and `Lm1`–`Lm5` -/

/-- `XCMPLX_1:14` — `a - a = 0`. -/
theorem th14 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ a = ∅ :=
  XCMPLX_0.def6 ha

/-- `XCMPLX_1:15` — `a - b = 0 → a = b`. -/
theorem th15 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a -ᶜ b = ∅) : a = b :=
  th2 ha hb (XCMPLX_0.neg_isComplex hb) (h.trans (XCMPLX_0.def6 hb).symm)

/-- `XCMPLX_1:16` — `b - a = b → a = 0`. -/
theorem th16 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : b -ᶜ a = b) : a = ∅ :=
  th134 ha (th3 hb (XCMPLX_0.neg_isComplex ha) h.symm)

/-- `XCMPLX_1:17` — `a = a - (b - b)`. -/
theorem th17 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = a -ᶜ (b -ᶜ b) := by
  rw [th14 hb, XCMPLX_0.def8, neg_zero, add_zero ha]

/-- `XCMPLX_1:18` — `a - (a - b) = b`. -/
theorem th18 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a -ᶜ (a -ᶜ b) = b := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, th139 ha (XCMPLX_0.neg_isComplex hb),
      XCMPLX_0.neg_involutive hb, th1 ha (XCMPLX_0.neg_isComplex ha) hb,
      XCMPLX_0.def6 ha, zero_add hb]

/-- `XCMPLX_1:19` — `a - c = b - c → a = b`. -/
theorem th19 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (h : a -ᶜ c = b -ᶜ c) : a = b :=
  th2 ha hb (XCMPLX_0.neg_isComplex hc) h

/-- `XCMPLX_1:20` — `c - a = c - b → a = b`. -/
theorem th20 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (h : c -ᶜ a = c -ᶜ b) : a = b := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8,
      XCMPLX_0.add_comm hc (XCMPLX_0.neg_isComplex ha),
      XCMPLX_0.add_comm hc (XCMPLX_0.neg_isComplex hb)] at h
  exact th133 ha hb (th2 (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hb) hc h)

/-- `XCMPLX_1:21` — `a - b - c = a - c - b`. -/
theorem th21 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) -ᶜ c = (a -ᶜ c) -ᶜ b := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
      ← th1 ha (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      th1 ha (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex hb)]

/-- `XCMPLX_1:22` — `a - c = (a - b) - (c - b)`. -/
theorem th22 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ c = (a -ᶜ b) -ᶜ (c -ᶜ b) := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
      th139 hc (XCMPLX_0.neg_isComplex hb), XCMPLX_0.neg_involutive hb,
      th1 (XCMPLX_0.add_isComplex ha (XCMPLX_0.neg_isComplex hb)) (XCMPLX_0.neg_isComplex hc) hb,
      ← th1 ha (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      th1 ha (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex hb),
      ← th1 (XCMPLX_0.add_isComplex ha (XCMPLX_0.neg_isComplex hc)) (XCMPLX_0.neg_isComplex hb) hb,
      neg_add_self hb, add_zero (XCMPLX_0.add_isComplex ha (XCMPLX_0.neg_isComplex hc))]

/-- `XCMPLX_1:23` — `(c - a) - (c - b) = b - a`. -/
theorem th23 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (c -ᶜ a) -ᶜ (c -ᶜ b) = b -ᶜ a := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
      th139 hc (XCMPLX_0.neg_isComplex hb), XCMPLX_0.neg_involutive hb,
      th1 (XCMPLX_0.add_isComplex hc (XCMPLX_0.neg_isComplex ha)) (XCMPLX_0.neg_isComplex hc) hb,
      ← th1 hc (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hc),
      th1 hc (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex ha),
      XCMPLX_0.def6 hc, zero_add (XCMPLX_0.neg_isComplex ha),
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) hb]

/-- `XCMPLX_1:24` — `a - b = c - d → a - c = b - d`. -/
theorem th24 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (h : a -ᶜ b = c -ᶜ d) : a -ᶜ c = b -ᶜ d := by
  have h1 := congrArg (fun x => (x +ᶜ b) -ᶜ c) h
  have hlhs : ((a -ᶜ b) +ᶜ b) -ᶜ c = a -ᶜ c := by
    rw [XCMPLX_0.def8 a b, ← th1 ha (XCMPLX_0.neg_isComplex hb) hb, neg_add_self hb, add_zero ha]
  have hrhs : ((c -ᶜ d) +ᶜ b) -ᶜ c = b -ᶜ d := by
    rw [XCMPLX_0.def8 c d, XCMPLX_0.def8 _ c, XCMPLX_0.def8 b d,
        ← th1 hc (XCMPLX_0.neg_isComplex hd) hb,
        XCMPLX_0.add_comm hc (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hd) hb),
        ← th1 (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hd) hb) hc (XCMPLX_0.neg_isComplex hc),
        XCMPLX_0.def6 hc, add_zero (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hd) hb),
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hd) hb]
  rwa [hlhs, hrhs] at h1

/-- `XCMPLX_1:Lm1` — `a" * b" = (a * b)"`. -/
theorem lm1 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv a *ᶜ XCMPLX_0.inv b = XCMPLX_0.inv (a *ᶜ b) := by
  refine XCMPLX_0.inv_uniq (XCMPLX_0.mul_isComplex ha hb)
    (XCMPLX_0.mul_isComplex (XCMPLX_0.inv_isComplex ha) (XCMPLX_0.inv_isComplex hb)) ?_ ?_
  · intro hab0
    have ha0 : a ≠ ∅ := fun h => hab0 (by rw [h, zero_mul hb])
    have hb0 : b ≠ ∅ := fun h => hab0 (by rw [h, mul_zero ha])
    rw [th4 (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.inv_isComplex ha) (XCMPLX_0.inv_isComplex hb),
        ← th4 ha hb (XCMPLX_0.inv_isComplex ha),
        XCMPLX_0.mul_comm hb (XCMPLX_0.inv_isComplex ha),
        th4 ha (XCMPLX_0.inv_isComplex ha) hb,
        (XCMPLX_0.def7 ha).1 ha0, one_mul hb, (XCMPLX_0.def7 hb).1 hb0]
  · intro hab0
    rcases th6 ha hb hab0 with rfl | rfl
    · rw [XCMPLX_0.inv_zero, zero_mul (XCMPLX_0.inv_isComplex hb)]
    · rw [XCMPLX_0.inv_zero, mul_zero (XCMPLX_0.inv_isComplex ha)]

/-- `XCMPLX_1:Lm2` — `a / (b / c) = (a * c) / b`. -/
theorem lm2 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b /ᶜ c) = (a *ᶜ c) /ᶜ b := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9,
      ← lm1 hb (XCMPLX_0.inv_isComplex hc), XCMPLX_0.inv_involutive hc,
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hb) hc,
      th4 ha hc (XCMPLX_0.inv_isComplex hb)]

/-- `XCMPLX_1:Lm3` — `b ≠ 0 → a / b * b = a`. -/
theorem lm3 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    (a /ᶜ b) *ᶜ b = a := by
  rw [XCMPLX_0.def9, ← th4 ha (XCMPLX_0.inv_isComplex hb) hb,
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hb) hb,
      (XCMPLX_0.def7 hb).1 hb0, mul_one ha]

/-- `XCMPLX_1:Lm4` — `1 / a = a"`. -/
theorem lm4 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ a = XCMPLX_0.inv a := by
  rw [XCMPLX_0.def9, one_mul (XCMPLX_0.inv_isComplex ha)]

/-- `XCMPLX_1:Lm5` — `a ≠ 0 → a / a = 1`. -/
theorem lm5 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    a /ᶜ a = FUNCT_3.one :=
  (XCMPLX_0.def7 ha).1 ha0

/-! ## `Th25`–`Th47` -/

/-- `XCMPLX_1:25` — `a = a + (b - b)`. -/
theorem th25 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = a +ᶜ (b -ᶜ b) := by
  rw [th14 hb, add_zero ha]

/-- `XCMPLX_1:26` — `a = a + b - b`. -/
theorem th26 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = (a +ᶜ b) -ᶜ b := by
  rw [XCMPLX_0.def8, ← th1 ha hb (XCMPLX_0.neg_isComplex hb), XCMPLX_0.def6 hb, add_zero ha]

/-- `XCMPLX_1:27` — `a = a - b + b`. -/
theorem th27 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = (a -ᶜ b) +ᶜ b := by
  rw [XCMPLX_0.def8, ← th1 ha (XCMPLX_0.neg_isComplex hb) hb, neg_add_self hb, add_zero ha]

/-- `XCMPLX_1:28` — `a + c = a + b + (c - b)`. -/
theorem th28 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a +ᶜ c = (a +ᶜ b) +ᶜ (c -ᶜ b) := by
  rw [XCMPLX_0.def8, ← th1 ha hb (XCMPLX_0.add_isComplex hc (XCMPLX_0.neg_isComplex hb)),
      XCMPLX_0.add_comm hc (XCMPLX_0.neg_isComplex hb),
      th1 hb (XCMPLX_0.neg_isComplex hb) hc, XCMPLX_0.def6 hb, zero_add hc]

/-- `XCMPLX_1:29` — `a + b - c = a - c + b`. -/
theorem th29 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ b) -ᶜ c = (a -ᶜ c) +ᶜ b := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, ← th1 ha hb (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm hb (XCMPLX_0.neg_isComplex hc),
      th1 ha (XCMPLX_0.neg_isComplex hc) hb]

/-- `XCMPLX_1:30` — `a - b + c = c - b + a`. -/
theorem th30 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) +ᶜ c = (c -ᶜ b) +ᶜ a := by
  rw [← th29 ha hc hb, XCMPLX_0.add_comm ha hc, th29 hc ha hb]

/-- `XCMPLX_1:31` — `a + c = a + b - (b - c)`. -/
theorem th31 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a +ᶜ c = (a +ᶜ b) -ᶜ (b -ᶜ c) := by
  rw [XCMPLX_0.def8, ← th1 ha hb (XCMPLX_0.neg_isComplex (XCMPLX_0.sub_isComplex hb hc)),
      ← XCMPLX_0.def8, th18 hb hc]

/-- `XCMPLX_1:32` — `a - c = a + b - (c + b)`. -/
theorem th32 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ c = (a +ᶜ b) -ᶜ (c +ᶜ b) := by
  rw [XCMPLX_0.def8 (a +ᶜ b), th139 hc hb,
      th1 (XCMPLX_0.add_isComplex ha hb) (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex hb),
      ← th1 ha hb (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm hb (XCMPLX_0.neg_isComplex hc),
      th1 ha (XCMPLX_0.neg_isComplex hc) hb,
      ← th1 (XCMPLX_0.add_isComplex ha (XCMPLX_0.neg_isComplex hc)) hb (XCMPLX_0.neg_isComplex hb),
      XCMPLX_0.def6 hb, add_zero (XCMPLX_0.add_isComplex ha (XCMPLX_0.neg_isComplex hc)),
      ← XCMPLX_0.def8]

/-- `XCMPLX_1:33` — `a + b = c + d → a - c = d - b`. -/
theorem th33 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (h : a +ᶜ b = c +ᶜ d) : a -ᶜ c = d -ᶜ b := by
  have h1 := congrArg (fun x => (x -ᶜ b) -ᶜ c) h
  rw [← th26 ha hb, th21 (XCMPLX_0.add_isComplex hc hd) hb hc,
      XCMPLX_0.add_comm hc hd, ← th26 hd hc] at h1
  exact h1

/-- `XCMPLX_1:34` — `a - c = d - b → a + b = c + d`. -/
theorem th34 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (h : a -ᶜ c = d -ᶜ b) : a +ᶜ b = c +ᶜ d := by
  have h1 := congrArg (fun x => (x +ᶜ c) +ᶜ b) h
  rw [← th27 ha hc, XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hd hb) hc) hb,
      th1 hb (XCMPLX_0.sub_isComplex hd hb) hc,
      XCMPLX_0.add_comm hb (XCMPLX_0.sub_isComplex hd hb), ← th27 hd hb,
      XCMPLX_0.add_comm hd hc] at h1
  exact h1

/-- `XCMPLX_1:35` — `a + b = c - d → a + d = c - b`. -/
theorem th35 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (h : a +ᶜ b = c -ᶜ d) : a +ᶜ d = c -ᶜ b := by
  have h3 := congrArg (fun x => (x -ᶜ b) +ᶜ d) h
  rw [← th26 ha hb, ← th29 (XCMPLX_0.sub_isComplex hc hd) hd hb, ← th27 hc hd] at h3
  exact h3

/-- `XCMPLX_1:36` — `a - (b + c) = a - b - c`. -/
theorem th36 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ (b +ᶜ c) = (a -ᶜ b) -ᶜ c := by
  rw [XCMPLX_0.def8, th139 hb hc, th1 ha (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      ← XCMPLX_0.def8, ← XCMPLX_0.def8]

/-- `XCMPLX_1:37` — `a - (b - c) = a - b + c`. -/
theorem th37 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ (b -ᶜ c) = (a -ᶜ b) +ᶜ c := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, th139 hb (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.neg_involutive hc, th1 ha (XCMPLX_0.neg_isComplex hb) hc, ← XCMPLX_0.def8]

/-- `XCMPLX_1:38` — `a - (b - c) = a + (c - b)`. -/
theorem th38 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ (b -ᶜ c) = a +ᶜ (c -ᶜ b) := by
  rw [th37 ha hb hc, XCMPLX_0.def8, ← th1 ha (XCMPLX_0.neg_isComplex hb) hc,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hb) hc, ← XCMPLX_0.def8]

/-- `XCMPLX_1:39` — `a - c = (a - b) + (b - c)`. -/
theorem th39 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ c = (a -ᶜ b) +ᶜ (b -ᶜ c) := by
  rw [XCMPLX_0.def8 b c, th1 (XCMPLX_0.sub_isComplex ha hb) hb (XCMPLX_0.neg_isComplex hc),
      ← th27 ha hb, ← XCMPLX_0.def8]

/-- `XCMPLX_1:40` — `a * (b - c) = a * b - a * c`. -/
theorem th40 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a *ᶜ (b -ᶜ c) = (a *ᶜ b) -ᶜ (a *ᶜ c) := by
  rw [XCMPLX_0.def8, th8 ha hb (XCMPLX_0.neg_isComplex hc), ← th175 ha hc, th174 ha hc,
      ← XCMPLX_0.def8]

private theorem sub_mul {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) *ᶜ c = (a *ᶜ c) -ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ha hb) hc, th40 hc ha hb,
      XCMPLX_0.mul_comm hc ha, XCMPLX_0.mul_comm hc hb]

/-- `XCMPLX_1:41` — `(a - b) * (c - d) = (b - a) * (d - c)`. -/
theorem th41 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a -ᶜ b) *ᶜ (c -ᶜ d) = (b -ᶜ a) *ᶜ (d -ᶜ c) := by
  have hneg : ∀ x y, XCMPLX_0.isComplex x → XCMPLX_0.isComplex y → -ᶜ (x -ᶜ y) = y -ᶜ x := by
    intro x y hx hy
    rw [XCMPLX_0.def8, th139 hx (XCMPLX_0.neg_isComplex hy), XCMPLX_0.neg_involutive hy,
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hx) hy, ← XCMPLX_0.def8]
  rw [← hneg a b ha hb, ← hneg c d hc hd,
      th174 (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.neg_isComplex (XCMPLX_0.sub_isComplex hc hd)),
      ← th175 (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.sub_isComplex hc hd),
      th174 (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.sub_isComplex hc hd),
      XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.sub_isComplex hc hd))]

/-- `XCMPLX_1:42` — `(a - b - c) * d = a * d - b * d - c * d`. -/
theorem th42 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    ((a -ᶜ b) -ᶜ c) *ᶜ d = ((a *ᶜ d) -ᶜ (b *ᶜ d)) -ᶜ (c *ᶜ d) := by
  rw [sub_mul (XCMPLX_0.sub_isComplex ha hb) hc hd, sub_mul ha hb hd]

/-- `XCMPLX_1:43` — `(a + b - c) * d = a * d + b * d - c * d`. -/
theorem th43 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    ((a +ᶜ b) -ᶜ c) *ᶜ d = ((a *ᶜ d) +ᶜ (b *ᶜ d)) -ᶜ (c *ᶜ d) := by
  rw [sub_mul (XCMPLX_0.add_isComplex ha hb) hc hd, add_mul ha hb hd]

/-- `XCMPLX_1:44` — `(a - b + c) * d = a * d - b * d + c * d`. -/
theorem th44 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    ((a -ᶜ b) +ᶜ c) *ᶜ d = ((a *ᶜ d) -ᶜ (b *ᶜ d)) +ᶜ (c *ᶜ d) := by
  rw [add_mul (XCMPLX_0.sub_isComplex ha hb) hc hd, sub_mul ha hb hd]

/-- `XCMPLX_1:45` — `(a + b) * (c - d) = a * c - a * d + b * c - b * d`. -/
theorem th45 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a +ᶜ b) *ᶜ (c -ᶜ d) = (((a *ᶜ c) -ᶜ (a *ᶜ d)) +ᶜ (b *ᶜ c)) -ᶜ (b *ᶜ d) := by
  rw [add_mul ha hb (XCMPLX_0.sub_isComplex hc hd), th40 ha hc hd, th40 hb hc hd,
      XCMPLX_0.def8 (b *ᶜ c),
      th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex ha hc) (XCMPLX_0.mul_isComplex ha hd))
          (XCMPLX_0.mul_isComplex hb hc) (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hb hd)),
      ← XCMPLX_0.def8]

/-- `XCMPLX_1:46` — `(a - b) * (c + d) = a * c + a * d - b * c - b * d`. -/
theorem th46 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a -ᶜ b) *ᶜ (c +ᶜ d) = (((a *ᶜ c) +ᶜ (a *ᶜ d)) -ᶜ (b *ᶜ c)) -ᶜ (b *ᶜ d) := by
  rw [sub_mul ha hb (XCMPLX_0.add_isComplex hc hd), th8 ha hc hd, th8 hb hc hd,
      th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex ha hc) (XCMPLX_0.mul_isComplex ha hd))
           (XCMPLX_0.mul_isComplex hb hc) (XCMPLX_0.mul_isComplex hb hd)]

/-- `XCMPLX_1:47` — `(a - b) * (e - d) = a * e - a * d - b * e + b * d`. -/
theorem th47 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    (a -ᶜ b) *ᶜ (e -ᶜ d) = (((a *ᶜ e) -ᶜ (a *ᶜ d)) -ᶜ (b *ᶜ e)) +ᶜ (b *ᶜ d) := by
  rw [sub_mul ha hb (XCMPLX_0.sub_isComplex he hd), th40 ha he hd, th40 hb he hd,
      th37 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex ha he) (XCMPLX_0.mul_isComplex ha hd))
           (XCMPLX_0.mul_isComplex hb he) (XCMPLX_0.mul_isComplex hb hd)]

/-! ## `Th48`–`Th132` and `Lm6`–`Lm17`: division identities -/

/-- `XCMPLX_1:48` — `a / b / c = a / c / b`. -/
theorem th48 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ b) /ᶜ c = (a /ᶜ c) /ᶜ b := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9,
      ← th4 ha (XCMPLX_0.inv_isComplex hb) (XCMPLX_0.inv_isComplex hc),
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hb) (XCMPLX_0.inv_isComplex hc),
      th4 ha (XCMPLX_0.inv_isComplex hc) (XCMPLX_0.inv_isComplex hb)]

/-- `XCMPLX_1:49` — `a / 0 = 0`. -/
theorem th49 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a /ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.def9, XCMPLX_0.inv_zero, mul_zero ha]

/-- `XCMPLX_1:50` — `a ≠ 0 ∧ b ≠ 0 → a / b ≠ 0`. -/
theorem th50 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) : a /ᶜ b ≠ ∅ :=
  XCMPLX_0.div_nonzero ha hb ha0 hb0

/-- `XCMPLX_1:51` — `b ≠ 0 → a = a / (b / b)`. -/
theorem th51 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = a /ᶜ (b /ᶜ b) := by
  rw [lm5 hb hb0, XCMPLX_0.def9]
  have h1 : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one :=
    (XCMPLX_0.inv_uniq one_isComplex one_isComplex
      (fun _ => mul_one one_isComplex) (fun h => absurd h zero_ne_one.symm)).symm
  rw [h1, mul_one ha]

/-- `XCMPLX_1:Lm6` — `(a / b) * (c / d) = (a * c) / (b * d)`. -/
theorem lm6 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a /ᶜ b) *ᶜ (c /ᶜ d) = (a *ᶜ c) /ᶜ (b *ᶜ d) := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9, ← lm1 hb hd,
      th4 (XCMPLX_0.mul_isComplex ha (XCMPLX_0.inv_isComplex hb)) hc (XCMPLX_0.inv_isComplex hd),
      ← th4 ha (XCMPLX_0.inv_isComplex hb) hc,
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hb) hc,
      th4 ha hc (XCMPLX_0.inv_isComplex hb),
      ← th4 (XCMPLX_0.mul_isComplex ha hc) (XCMPLX_0.inv_isComplex hb) (XCMPLX_0.inv_isComplex hd)]

/-- `XCMPLX_1:Lm7` — `(a / b)" = b / a`. -/
theorem lm7 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv (a /ᶜ b) = b /ᶜ a := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, ← lm1 ha (XCMPLX_0.inv_isComplex hb),
      XCMPLX_0.inv_involutive hb, XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex ha) hb]

/-- `XCMPLX_1:Lm8` — `a * (b / c) = (a * b) / c`. -/
theorem lm8 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a *ᶜ (b /ᶜ c) = (a *ᶜ b) /ᶜ c := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, th4 ha hb (XCMPLX_0.inv_isComplex hc)]

/-- `XCMPLX_1:52` — `a ≠ 0 → a / (a / b) = b`. -/
theorem th52 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (ha0 : a ≠ ∅) :
    a /ᶜ (a /ᶜ b) = b := by
  rw [lm2 ha ha hb, XCMPLX_0.mul_comm ha hb, ← lm8 hb ha ha, lm5 ha ha0, mul_one hb]

/-- `XCMPLX_1:53` — `c ≠ 0 ∧ a / c = b / c → a = b`. -/
theorem th53 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) (h : a /ᶜ c = b /ᶜ c) : a = b := by
  have := congrArg (fun x => x *ᶜ c) h
  rwa [lm3 ha hc hc0, lm3 hb hc hc0] at this

/-- `XCMPLX_1:Lm9` — `b ≠ 0 → a = a * b / b`. -/
theorem lm9 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = (a *ᶜ b) /ᶜ b := by
  rw [← lm8 ha hb hb, lm5 hb hb0, mul_one ha]

/-- `XCMPLX_1:54` — `a / b ≠ 0 → b = a / (a / b)`. -/
theorem th54 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hab0 : a /ᶜ b ≠ ∅) :
    b = a /ᶜ (a /ᶜ b) := by
  have ha0 : a ≠ ∅ := fun h => hab0 (by rw [h, XCMPLX_0.def9, zero_mul (XCMPLX_0.inv_isComplex hb)])
  exact (th52 ha hb ha0).symm

/-- `XCMPLX_1:Lm10` — `c ≠ 0 → a / b = (a * c) / (b * c)`. -/
theorem lm10 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = (a *ᶜ c) /ᶜ (b *ᶜ c) := by
  rw [← lm6 ha hb hc hc, lm5 hc hc0, mul_one (XCMPLX_0.div_isComplex ha hb)]

/-- `XCMPLX_1:55` — `c ≠ 0 → a / b = (a / c) / (b / c)`. -/
theorem th55 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = (a /ᶜ c) /ᶜ (b /ᶜ c) := by
  rw [XCMPLX_0.def9 a c, XCMPLX_0.def9 b c]
  exact lm10 ha hb (XCMPLX_0.inv_isComplex hc) (XCMPLX_0.inv_nonzero hc hc0)

/-- `XCMPLX_1:56` — `1 / (1 / a) = a`. -/
theorem th56 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ (FUNCT_3.one /ᶜ a) = a := by
  rw [lm4 ha, lm4 (XCMPLX_0.inv_isComplex ha), XCMPLX_0.inv_involutive ha]

/-- `XCMPLX_1:Lm11` — `(a * b")" = a" * b`. -/
theorem lm11 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv (a *ᶜ XCMPLX_0.inv b) = XCMPLX_0.inv a *ᶜ b := by
  rw [← lm1 ha (XCMPLX_0.inv_isComplex hb), XCMPLX_0.inv_involutive hb]

/-- `XCMPLX_1:57` — `1 / (a / b) = b / a`. -/
theorem th57 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    FUNCT_3.one /ᶜ (a /ᶜ b) = b /ᶜ a := by
  rw [lm4 (XCMPLX_0.div_isComplex ha hb), lm7 ha hb]

/-- `XCMPLX_1:58` — `a / b = 1 → a = b`. -/
theorem th58 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a /ᶜ b = FUNCT_3.one) : a = b := by
  have hb0 : b ≠ ∅ := fun h0 => zero_ne_one (by rw [← h, h0, th49 ha])
  calc a = (a /ᶜ b) *ᶜ b := (lm3 ha hb hb0).symm
    _ = FUNCT_3.one *ᶜ b := by rw [h]
    _ = b := one_mul hb

/-- `XCMPLX_1:Lm12` — `a" = b" → a = b`. -/
theorem lm12 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : XCMPLX_0.inv a = XCMPLX_0.inv b) : a = b := by
  have := congrArg XCMPLX_0.inv h
  rwa [XCMPLX_0.inv_involutive ha, XCMPLX_0.inv_involutive hb] at this

/-- `XCMPLX_1:59` — `1 / a = 1 / b → a = b`. -/
theorem th59 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : FUNCT_3.one /ᶜ a = FUNCT_3.one /ᶜ b) : a = b := by
  rw [lm4 ha, lm4 hb] at h; exact lm12 ha hb h

/-- `XCMPLX_1:60` — `a ≠ 0 → a / a = 1`. -/
theorem th60 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    a /ᶜ a = FUNCT_3.one := lm5 ha ha0

/-- `XCMPLX_1:61` — `b ≠ 0 ∧ b / a = b → a = 1`. -/
theorem th61 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hb0 : b ≠ ∅) (h : b /ᶜ a = b) : a = FUNCT_3.one := by
  have ha0 : a ≠ ∅ := fun h0 => hb0 (by rw [← h, h0, th49 hb])
  have h1 : b *ᶜ a = b := by
    have := congrArg (fun x => x *ᶜ a) h
    rw [lm3 hb ha ha0] at this; exact this.symm
  rw [XCMPLX_0.mul_comm hb ha] at h1
  exact th7 ha hb hb0 h1

/-- `XCMPLX_1:62` — `a / c + b / c = (a + b) / c`. -/
theorem th62 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ c) +ᶜ (b /ᶜ c) = (a +ᶜ b) /ᶜ c := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9, add_mul ha hb (XCMPLX_0.inv_isComplex hc)]

/-- `XCMPLX_1:63` — `(a + b + e) / d = a / d + b / d + e / d`. -/
theorem th63 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    ((a +ᶜ b) +ᶜ e) /ᶜ d = ((a /ᶜ d) +ᶜ (b /ᶜ d)) +ᶜ (e /ᶜ d) := by
  rw [← th62 (XCMPLX_0.add_isComplex ha hb) he hd, ← th62 ha hb hd]

/-- `XCMPLX_1:64` — `(a + a) / 2 = a`. -/
theorem th64 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (a +ᶜ a) /ᶜ two = a := by
  rw [← th11 ha, XCMPLX_0.mul_comm two_isComplex ha, ← lm9 ha two_isComplex two_ne_zero]

/-- `XCMPLX_1:65` — `a / 2 + a / 2 = a`. -/
theorem th65 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (a /ᶜ two) +ᶜ (a /ᶜ two) = a := by
  rw [th62 ha ha two_isComplex, th64 ha]

/-- `XCMPLX_1:66` — `a = (a + b) / 2 → a = b`. -/
theorem th66 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a = (a +ᶜ b) /ᶜ two) : a = b := by
  have h1 := congrArg (fun x => x *ᶜ two) h
  rw [lm3 (XCMPLX_0.add_isComplex ha hb) two_isComplex two_ne_zero,
      XCMPLX_0.mul_comm ha two_isComplex, th11 ha] at h1
  rw [XCMPLX_0.add_comm ha hb] at h1
  exact th2 ha hb ha h1

/-- `XCMPLX_1:67` — `(a + a + a) / 3 = a`. -/
theorem th67 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    ((a +ᶜ a) +ᶜ a) /ᶜ three = a := by
  rw [← th12 ha, XCMPLX_0.mul_comm three_isComplex ha, ← lm9 ha three_isComplex three_ne_zero]

/-- `XCMPLX_1:68` — `a / 3 + a / 3 + a / 3 = a`. -/
theorem th68 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    ((a /ᶜ three) +ᶜ (a /ᶜ three)) +ᶜ (a /ᶜ three) = a := by
  rw [← th63 ha ha three_isComplex ha, th67 ha]

/-- `XCMPLX_1:69` — `(a + a + a + a) / 4 = a`. -/
theorem th69 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (((a +ᶜ a) +ᶜ a) +ᶜ a) /ᶜ four = a := by
  rw [← th13 ha, XCMPLX_0.mul_comm four_isComplex ha, ← lm9 ha four_isComplex four_ne_zero]

/-- `XCMPLX_1:70` — `a / 4 + a / 4 + a / 4 + a / 4 = a`. -/
theorem th70 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (((a /ᶜ four) +ᶜ (a /ᶜ four)) +ᶜ (a /ᶜ four)) +ᶜ (a /ᶜ four) = a := by
  rw [← th63 ha ha four_isComplex ha,
      th62 (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex ha ha) ha) ha four_isComplex,
      th69 ha]

/-- `XCMPLX_1:71` — `a / 4 + a / 4 = a / 2`. -/
theorem th71 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (a /ᶜ four) +ᶜ (a /ᶜ four) = a /ᶜ two := by
  have h4 : (four : TarskiSet.{u}) = two *ᶜ two := by
    rw [th11 two_isComplex, four_eq, three_eq, ← th1 two_isComplex one_isComplex one_isComplex, ← two_eq]
  rw [th62 ha ha four_isComplex, ← th11 ha, h4, XCMPLX_0.mul_comm two_isComplex ha,
      ← lm10 ha two_isComplex two_isComplex two_ne_zero]

/-- `XCMPLX_1:72` — `(a + a) / 4 = a / 2`. -/
theorem th72 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (a +ᶜ a) /ᶜ four = a /ᶜ two := by
  rw [← th62 ha ha four_isComplex, th71 ha]

/-- `XCMPLX_1:73` — `a * b = 1 → a = 1 / b`. -/
theorem th73 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a *ᶜ b = FUNCT_3.one) : a = FUNCT_3.one /ᶜ b := by
  rw [lm4 hb]
  refine XCMPLX_0.inv_uniq hb ha (fun _ => by rw [XCMPLX_0.mul_comm hb ha]; exact h) ?_
  intro hb0; rw [hb0, mul_zero ha] at h; exact False.elim (zero_ne_one h)

/-- `XCMPLX_1:74` — `a * (b / c) = (a * b) / c`. -/
theorem th74 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a *ᶜ (b /ᶜ c) = (a *ᶜ b) /ᶜ c := lm8 ha hb hc

/-- `XCMPLX_1:75` — `a / b * e = e / b * a`. -/
theorem th75 {a b e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (he : XCMPLX_0.isComplex e) :
    (a /ᶜ b) *ᶜ e = (e /ᶜ b) *ᶜ a := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hb) he, lm8 he ha hb,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex he hb) ha, lm8 ha he hb,
      XCMPLX_0.mul_comm he ha]

/-- `XCMPLX_1:76` — `(a / b) * (c / d) = (a * c) / (b * d)`. -/
theorem th76 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a /ᶜ b) *ᶜ (c /ᶜ d) = (a *ᶜ c) /ᶜ (b *ᶜ d) := lm6 ha hb hc hd

/-- `XCMPLX_1:77` — `a / (b / c) = (a * c) / b`. -/
theorem th77 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b /ᶜ c) = (a *ᶜ c) /ᶜ b := lm2 ha hb hc

/-- `XCMPLX_1:Lm13` — `(a / b) / (c / d) = (a * d) / (b * c)`. -/
theorem lm13 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a /ᶜ b) /ᶜ (c /ᶜ d) = (a *ᶜ d) /ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.def9 (a /ᶜ b), lm7 hc hd, lm6 ha hb hd hc]

/-- `XCMPLX_1:78` — `a / (b * c) = a / b / c`. -/
theorem th78 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b *ᶜ c) = (a /ᶜ b) /ᶜ c := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.def9, ← lm1 hb hc,
      th4 ha (XCMPLX_0.inv_isComplex hb) (XCMPLX_0.inv_isComplex hc)]

/-- `XCMPLX_1:79` — `a / (b / c) = a * (c / b)`. -/
theorem th79 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b /ᶜ c) = a *ᶜ (c /ᶜ b) := by
  rw [lm2 ha hb hc, lm8 ha hc hb]

/-- `XCMPLX_1:80` — `a / (b / c) = c / b * a`. -/
theorem th80 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b /ᶜ c) = (c /ᶜ b) *ᶜ a := by
  rw [th79 ha hb hc, XCMPLX_0.mul_comm ha (XCMPLX_0.div_isComplex hc hb)]

/-- `XCMPLX_1:81` — `a / (b / e) = e * (a / b)`. -/
theorem th81 {a b e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (he : XCMPLX_0.isComplex e) :
    a /ᶜ (b /ᶜ e) = e *ᶜ (a /ᶜ b) := by
  rw [lm2 ha hb he, XCMPLX_0.mul_comm ha he, ← lm8 he ha hb]

/-- `XCMPLX_1:82` — `a / (b / c) = a / b * c`. -/
theorem th82 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a /ᶜ (b /ᶜ c) = (a /ᶜ b) *ᶜ c := by
  rw [th81 ha hb hc, XCMPLX_0.mul_comm hc (XCMPLX_0.div_isComplex ha hb)]

/-- `XCMPLX_1:Lm14` — `a * (1 / b) = a / b`. -/
theorem lm14 {a b : TarskiSet.{u}}
    (_ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a *ᶜ (FUNCT_3.one /ᶜ b) = a /ᶜ b := by
  rw [lm4 hb, ← XCMPLX_0.def9]

/-- `XCMPLX_1:Lm15` — `1 / c * (a / b) = a / (b * c)`. -/
theorem lm15 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (FUNCT_3.one /ᶜ c) *ᶜ (a /ᶜ b) = a /ᶜ (b *ᶜ c) := by
  rw [lm6 one_isComplex hc ha hb, one_mul ha, XCMPLX_0.mul_comm hc hb]

/-- `XCMPLX_1:83` — `(a * b) / (c * d) = (a / c * b) / d`. -/
theorem th83 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a *ᶜ b) /ᶜ (c *ᶜ d) = ((a /ᶜ c) *ᶜ b) /ᶜ d := by
  rw [th78 (XCMPLX_0.mul_isComplex ha hb) hc hd,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hc) hb, lm8 hb ha hc,
      XCMPLX_0.mul_comm hb ha]

/-- `XCMPLX_1:84` — `(a / b) / (c / d) = (a * d) / (b * c)`. -/
theorem th84 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a /ᶜ b) /ᶜ (c /ᶜ d) = (a *ᶜ d) /ᶜ (b *ᶜ c) := lm13 ha hb hc hd

/-- `XCMPLX_1:85` — `(a / c) * (b / d) = (a / d) * (b / c)`. -/
theorem th85 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a /ᶜ c) *ᶜ (b /ᶜ d) = (a /ᶜ d) *ᶜ (b /ᶜ c) := by
  rw [lm6 ha hc hb hd, lm6 ha hd hb hc, XCMPLX_0.mul_comm hc hd]

/-- `XCMPLX_1:86` — `a / (b * c * (d / e)) = (e / c) * (a / (b * d))`. -/
theorem th86 {a b c d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    a /ᶜ ((b *ᶜ c) *ᶜ (d /ᶜ e)) = (e /ᶜ c) *ᶜ (a /ᶜ (b *ᶜ d)) := by
  rw [lm8 (XCMPLX_0.mul_isComplex hb hc) hd he, lm2 ha (XCMPLX_0.mul_isComplex (XCMPLX_0.mul_isComplex hb hc) hd) he,
      lm6 he hc ha (XCMPLX_0.mul_isComplex hb hd),
      XCMPLX_0.mul_comm he ha, th4 hc hb hd, XCMPLX_0.mul_comm hc hb]

/-- `XCMPLX_1:87` — `b ≠ 0 → a / b * b = a`. -/
theorem th87 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    (a /ᶜ b) *ᶜ b = a := lm3 ha hb hb0

/-- `XCMPLX_1:88` — `b ≠ 0 → a = a * (b / b)`. -/
theorem th88 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = a *ᶜ (b /ᶜ b) := by
  rw [lm5 hb hb0, mul_one ha]

/-- `XCMPLX_1:89` — `b ≠ 0 → a = a * b / b`. -/
theorem th89 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = (a *ᶜ b) /ᶜ b := lm9 ha hb hb0

/-- `XCMPLX_1:90` — `b ≠ 0 → a * c = a * b * (c / b)`. -/
theorem th90 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hb0 : b ≠ ∅) : a *ᶜ c = (a *ᶜ b) *ᶜ (c /ᶜ b) := by
  rw [← th4 ha hb (XCMPLX_0.div_isComplex hc hb),
      XCMPLX_0.mul_comm hb (XCMPLX_0.div_isComplex hc hb), lm3 hc hb hb0]

/-- `XCMPLX_1:91` — `c ≠ 0 → a / b = (a * c) / (b * c)`. -/
theorem th91 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = (a *ᶜ c) /ᶜ (b *ᶜ c) := lm10 ha hb hc hc0

/-- `XCMPLX_1:92` — `c ≠ 0 → a / b = a / (b * c) * c`. -/
theorem th92 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = (a /ᶜ (b *ᶜ c)) *ᶜ c := by
  rw [th78 ha hb hc, lm3 (XCMPLX_0.div_isComplex ha hb) hc hc0]

/-- `XCMPLX_1:93` — `b ≠ 0 → a * c = a * b / (b / c)`. -/
theorem th93 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hb0 : b ≠ ∅) : a *ᶜ c = (a *ᶜ b) /ᶜ (b /ᶜ c) := by
  rw [th79 (XCMPLX_0.mul_isComplex ha hb) hb hc, ← th90 ha hb hc hb0]

/-- `XCMPLX_1:94` — `c ≠ 0 ∧ d ≠ 0 ∧ a * c = b * d → a / d = b / c`. -/
theorem th94 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (hc0 : c ≠ ∅) (hd0 : d ≠ ∅) (h : a *ᶜ c = b *ᶜ d) : a /ᶜ d = b /ᶜ c := by
  have h1 := congrArg (fun x => x /ᶜ (c *ᶜ d)) h
  rw [XCMPLX_0.mul_comm hc hd] at h1
  rw [← lm10 ha hd hc hc0, XCMPLX_0.mul_comm hd hc, ← lm10 hb hc hd hd0] at h1
  exact h1

/-- `XCMPLX_1:95` — `c ≠ 0 ∧ d ≠ 0 ∧ a / d = b / c → a * c = b * d`. -/
theorem th95 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (hc0 : c ≠ ∅) (hd0 : d ≠ ∅) (h : a /ᶜ d = b /ᶜ c) : a *ᶜ c = b *ᶜ d := by
  have h1 := congrArg (fun x => x *ᶜ (c *ᶜ d)) h
  rw [th4 (XCMPLX_0.div_isComplex ha hd) hc hd,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hd) hc,
      ← th4 hc (XCMPLX_0.div_isComplex ha hd) hd, lm3 ha hd hd0, XCMPLX_0.mul_comm hc ha,
      th4 (XCMPLX_0.div_isComplex hb hc) hc hd, lm3 hb hc hc0] at h1
  exact h1

/-- `XCMPLX_1:96` — `c ≠ 0 ∧ d ≠ 0 ∧ a * c = b / d → a * d = b / c`. -/
theorem th96 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (hc0 : c ≠ ∅) (hd0 : d ≠ ∅) (h : a *ᶜ c = b /ᶜ d) : a *ᶜ d = b /ᶜ c := by
  have h1 := congrArg (fun x => (x *ᶜ d) /ᶜ c) h
  rw [← th4 ha hc hd, XCMPLX_0.mul_comm hc hd, th4 ha hd hc,
      ← lm9 (XCMPLX_0.mul_isComplex ha hd) hc hc0, lm3 hb hd hd0] at h1
  exact h1

/-- `XCMPLX_1:97` — `c ≠ 0 → a / b = c * (a / c / b)`. -/
theorem th97 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = c *ᶜ ((a /ᶜ c) /ᶜ b) := by
  rw [lm8 hc (XCMPLX_0.div_isComplex ha hc) hb,
      XCMPLX_0.mul_comm hc (XCMPLX_0.div_isComplex ha hc), lm3 ha hc hc0]

/-- `XCMPLX_1:98` — `c ≠ 0 → a / b = a / c * (c / b)`. -/
theorem th98 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a /ᶜ b = (a /ᶜ c) *ᶜ (c /ᶜ b) := by
  rw [lm6 ha hc hc hb, XCMPLX_0.mul_comm hc hb, ← lm10 ha hb hc hc0]

/-- `XCMPLX_1:99` — `a * (1 / b) = a / b`. -/
theorem th99 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a *ᶜ (FUNCT_3.one /ᶜ b) = a /ᶜ b := lm14 ha hb

/-- `XCMPLX_1:Lm16` — `1 / a" = a`. -/
theorem lm16 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ (XCMPLX_0.inv a) = a := by
  rw [lm4 (XCMPLX_0.inv_isComplex ha), XCMPLX_0.inv_involutive ha]

/-- `XCMPLX_1:100` — `a / (1 / b) = a * b`. -/
theorem th100 {a b : TarskiSet.{u}}
    (_ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a /ᶜ (FUNCT_3.one /ᶜ b) = a *ᶜ b := by
  rw [lm4 hb, XCMPLX_0.def9, XCMPLX_0.inv_involutive hb]

/-- `XCMPLX_1:101` — `a / b * c = 1 / b * c * a`. -/
theorem th101 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ b) *ᶜ c = ((FUNCT_3.one /ᶜ b) *ᶜ c) *ᶜ a := by
  rw [lm4 hb, XCMPLX_0.def9,
      XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex (XCMPLX_0.inv_isComplex hb) hc) ha,
      th4 ha (XCMPLX_0.inv_isComplex hb) hc]

/-- `XCMPLX_1:102` — `(1 / a) * (1 / b) = 1 / (a * b)`. -/
theorem th102 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (FUNCT_3.one /ᶜ a) *ᶜ (FUNCT_3.one /ᶜ b) = FUNCT_3.one /ᶜ (a *ᶜ b) := by
  rw [lm4 ha, lm4 hb, lm4 (XCMPLX_0.mul_isComplex ha hb), lm1 ha hb]

/-- `XCMPLX_1:103` — `1 / c * (a / b) = a / (b * c)`. -/
theorem th103 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (FUNCT_3.one /ᶜ c) *ᶜ (a /ᶜ b) = a /ᶜ (b *ᶜ c) := lm15 ha hb hc

/-- `XCMPLX_1:104` — `a / b / c = 1 / b * (a / c)`. -/
theorem th104 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ b) /ᶜ c = (FUNCT_3.one /ᶜ b) *ᶜ (a /ᶜ c) := by
  rw [lm15 ha hc hb, XCMPLX_0.mul_comm hc hb, th78 ha hb hc]

/-- `XCMPLX_1:105` — `a / b / c = 1 / c * (a / b)`. -/
theorem th105 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ b) /ᶜ c = (FUNCT_3.one /ᶜ c) *ᶜ (a /ᶜ b) := by
  rw [lm15 ha hb hc, th78 ha hb hc]

/-- `XCMPLX_1:106` — `a ≠ 0 → a * (1 / a) = 1`. -/
theorem th106 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    a *ᶜ (FUNCT_3.one /ᶜ a) = FUNCT_3.one := by
  rw [lm14 ha ha, lm5 ha ha0]

/-- `XCMPLX_1:107` — `b ≠ 0 → a = a * b * (1 / b)`. -/
theorem th107 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = (a *ᶜ b) *ᶜ (FUNCT_3.one /ᶜ b) := by
  rw [lm14 (XCMPLX_0.mul_isComplex ha hb) hb, ← lm9 ha hb hb0]

/-- `XCMPLX_1:108` — `b ≠ 0 → a = a * (1 / b * b)`. -/
theorem th108 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = a *ᶜ ((FUNCT_3.one /ᶜ b) *ᶜ b) := by
  rw [lm3 one_isComplex hb hb0, mul_one ha]

/-- `XCMPLX_1:109` — `b ≠ 0 → a = a * (1 / b) * b`. -/
theorem th109 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = (a *ᶜ (FUNCT_3.one /ᶜ b)) *ᶜ b := by
  rw [lm14 ha hb, lm3 ha hb hb0]

/-- `XCMPLX_1:110` — `b ≠ 0 → a = a / (b * (1 / b))`. -/
theorem th110 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = a /ᶜ (b *ᶜ (FUNCT_3.one /ᶜ b)) := by
  rw [lm14 hb hb, ← th51 ha hb hb0]

/-- `XCMPLX_1:111` — `a ≠ 0 ∧ b ≠ 0 → 1 / (a * b) ≠ 0`. -/
theorem th111 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) : FUNCT_3.one /ᶜ (a *ᶜ b) ≠ ∅ :=
  th50 one_isComplex (XCMPLX_0.mul_isComplex ha hb) zero_ne_one.symm
    (XCMPLX_0.mul_nonzero ha hb ha0 hb0)

/-- `XCMPLX_1:112` — `a ≠ 0 ∧ b ≠ 0 → (a / b) * (b / a) = 1`. -/
theorem th112 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) : (a /ᶜ b) *ᶜ (b /ᶜ a) = FUNCT_3.one := by
  rw [lm6 ha hb hb ha, XCMPLX_0.mul_comm hb ha,
      lm5 (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.mul_nonzero ha hb ha0 hb0)]

/-- `XCMPLX_1:113` — `b ≠ 0 → a / b + c = (a + b * c) / b`. -/
theorem th113 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hb0 : b ≠ ∅) : (a /ᶜ b) +ᶜ c = (a +ᶜ (b *ᶜ c)) /ᶜ b := by
  rw [← th62 ha (XCMPLX_0.mul_isComplex hb hc) hb, XCMPLX_0.mul_comm hb hc, ← lm9 hc hb hb0]

/-- `XCMPLX_1:114` — `c ≠ 0 → a + b = c * (a / c + b / c)`. -/
theorem th114 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a +ᶜ b = c *ᶜ ((a /ᶜ c) +ᶜ (b /ᶜ c)) := by
  rw [th62 ha hb hc, XCMPLX_0.mul_comm hc (XCMPLX_0.div_isComplex (XCMPLX_0.add_isComplex ha hb) hc),
      lm3 (XCMPLX_0.add_isComplex ha hb) hc hc0]

/-- `XCMPLX_1:115` — `c ≠ 0 → a + b = (a * c + b * c) / c`. -/
theorem th115 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a +ᶜ b = ((a *ᶜ c) +ᶜ (b *ᶜ c)) /ᶜ c := by
  rw [← add_mul ha hb hc, ← lm9 (XCMPLX_0.add_isComplex ha hb) hc hc0]

/-- `XCMPLX_1:116` — `b ≠ 0 ∧ d ≠ 0 → a / b + c / d = (a * d + c * b) / (b * d)`. -/
theorem th116 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (hb0 : b ≠ ∅) (hd0 : d ≠ ∅) :
    (a /ᶜ b) +ᶜ (c /ᶜ d) = ((a *ᶜ d) +ᶜ (c *ᶜ b)) /ᶜ (b *ᶜ d) := by
  rw [lm10 ha hb hd hd0, lm10 hc hd hb hb0, XCMPLX_0.mul_comm hd hb,
      th62 (XCMPLX_0.mul_isComplex ha hd) (XCMPLX_0.mul_isComplex hc hb)
           (XCMPLX_0.mul_isComplex hb hd)]

/-- `XCMPLX_1:117` — `a ≠ 0 → a + b = a * (1 + b / a)`. -/
theorem th117 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (ha0 : a ≠ ∅) :
    a +ᶜ b = a *ᶜ (FUNCT_3.one +ᶜ (b /ᶜ a)) := by
  rw [th8 ha one_isComplex (XCMPLX_0.div_isComplex hb ha), mul_one ha,
      XCMPLX_0.mul_comm ha (XCMPLX_0.div_isComplex hb ha), lm3 hb ha ha0]

/-- `XCMPLX_1:118` — `a / (2 * b) + a / (2 * b) = a / b`. -/
theorem th118 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (a /ᶜ (two *ᶜ b)) +ᶜ (a /ᶜ (two *ᶜ b)) = a /ᶜ b := by
  rw [th62 ha ha (XCMPLX_0.mul_isComplex two_isComplex hb), ← th11 ha,
      XCMPLX_0.mul_comm two_isComplex ha, XCMPLX_0.mul_comm two_isComplex hb,
      ← lm10 ha hb two_isComplex two_ne_zero]

/-- `XCMPLX_1:119` — `a / (3 * b) + a / (3 * b) + a / (3 * b) = a / b`. -/
theorem th119 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    ((a /ᶜ (three *ᶜ b)) +ᶜ (a /ᶜ (three *ᶜ b))) +ᶜ (a /ᶜ (three *ᶜ b)) = a /ᶜ b := by
  rw [← th63 ha ha (XCMPLX_0.mul_isComplex three_isComplex hb) ha, ← th12 ha,
      XCMPLX_0.mul_comm three_isComplex ha, XCMPLX_0.mul_comm three_isComplex hb,
      ← lm10 ha hb three_isComplex three_ne_zero]

/-- `XCMPLX_1:Lm17` — `-(a / b) = (-a) / b`. -/
theorem lm17 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a /ᶜ b) = (-ᶜ a) /ᶜ b := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, ← th174 ha (XCMPLX_0.inv_isComplex hb)]

/-- `XCMPLX_1:120` — `a / c - b / c = (a - b) / c`. -/
theorem th120 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a /ᶜ c) -ᶜ (b /ᶜ c) = (a -ᶜ b) /ᶜ c := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, lm17 hb hc, th62 ha (XCMPLX_0.neg_isComplex hb) hc]

/-- `XCMPLX_1:121` — `a - a / 2 = a / 2`. -/
theorem th121 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a -ᶜ (a /ᶜ two) = a /ᶜ two := by
  have h := th65 ha
  have h1 := congrArg (fun x => x -ᶜ (a /ᶜ two)) h
  rw [← th26 (XCMPLX_0.div_isComplex ha two_isComplex) (XCMPLX_0.div_isComplex ha two_isComplex)] at h1
  exact h1.symm

/-- `XCMPLX_1:122` — `(a - b - c) / d = a / d - b / d - c / d`. -/
theorem th122 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    ((a -ᶜ b) -ᶜ c) /ᶜ d = ((a /ᶜ d) -ᶜ (b /ᶜ d)) -ᶜ (c /ᶜ d) := by
  rw [← th120 (XCMPLX_0.sub_isComplex ha hb) hc hd, ← th120 ha hb hd]

/-- `XCMPLX_1:123` — `b ≠ 0 ∧ d ≠ 0 ∧ b ≠ d ∧ a / b = e / d → a / b = (a - e) / (b - d)`. -/
theorem th123 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e)
    (hb0 : b ≠ ∅) (hd0 : d ≠ ∅) (hbd : b ≠ d) (h : a /ᶜ b = e /ᶜ d) :
    a /ᶜ b = (a -ᶜ e) /ᶜ (b -ᶜ d) := by
  have hbd0 : b -ᶜ d ≠ ∅ := fun h0 => hbd (th15 hb hd h0)
  have hmul : a *ᶜ d = e *ᶜ b := th95 ha he hd hb hd0 hb0 h
  have hEq : a *ᶜ (b -ᶜ d) = (a -ᶜ e) *ᶜ b := by
    rw [th40 ha hb hd, sub_mul ha he hb, hmul]
  exact th94 ha (XCMPLX_0.sub_isComplex ha he) (XCMPLX_0.sub_isComplex hb hd) hb hbd0 hb0 hEq

/-- `XCMPLX_1:124` — `(a + b - e) / d = a / d + b / d - e / d`. -/
theorem th124 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    ((a +ᶜ b) -ᶜ e) /ᶜ d = ((a /ᶜ d) +ᶜ (b /ᶜ d)) -ᶜ (e /ᶜ d) := by
  rw [← th120 (XCMPLX_0.add_isComplex ha hb) he hd, ← th62 ha hb hd]

/-- `XCMPLX_1:125` — `(a - b + e) / d = a / d - b / d + e / d`. -/
theorem th125 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    ((a -ᶜ b) +ᶜ e) /ᶜ d = ((a /ᶜ d) -ᶜ (b /ᶜ d)) +ᶜ (e /ᶜ d) := by
  rw [← th62 (XCMPLX_0.sub_isComplex ha hb) he hd, ← th120 ha hb hd]

/-- `XCMPLX_1:126` — `b ≠ 0 → a / b - e = (a - e * b) / b`. -/
theorem th126 {a b e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (he : XCMPLX_0.isComplex e)
    (hb0 : b ≠ ∅) : (a /ᶜ b) -ᶜ e = (a -ᶜ (e *ᶜ b)) /ᶜ b := by
  rw [← th120 ha (XCMPLX_0.mul_isComplex he hb) hb, ← lm9 he hb hb0]

/-- `XCMPLX_1:127` — `b ≠ 0 → c - a / b = (c * b - a) / b`. -/
theorem th127 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hb0 : b ≠ ∅) : c -ᶜ (a /ᶜ b) = ((c *ᶜ b) -ᶜ a) /ᶜ b := by
  rw [← th120 (XCMPLX_0.mul_isComplex hc hb) ha hb, ← lm9 hc hb hb0]

/-- `XCMPLX_1:128` — `c ≠ 0 → a - b = c * (a / c - b / c)`. -/
theorem th128 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a -ᶜ b = c *ᶜ ((a /ᶜ c) -ᶜ (b /ᶜ c)) := by
  rw [th120 ha hb hc, XCMPLX_0.mul_comm hc (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex ha hb) hc),
      lm3 (XCMPLX_0.sub_isComplex ha hb) hc hc0]

/-- `XCMPLX_1:129` — `c ≠ 0 → a - b = (a * c - b * c) / c`. -/
theorem th129 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (hc0 : c ≠ ∅) : a -ᶜ b = ((a *ᶜ c) -ᶜ (b *ᶜ c)) /ᶜ c := by
  rw [← sub_mul ha hb hc, ← lm9 (XCMPLX_0.sub_isComplex ha hb) hc hc0]

/-- `XCMPLX_1:130` — `b ≠ 0 ∧ d ≠ 0 → a / b - c / d = (a * d - c * b) / (b * d)`. -/
theorem th130 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d)
    (hb0 : b ≠ ∅) (hd0 : d ≠ ∅) :
    (a /ᶜ b) -ᶜ (c /ᶜ d) = ((a *ᶜ d) -ᶜ (c *ᶜ b)) /ᶜ (b *ᶜ d) := by
  rw [lm10 ha hb hd hd0, lm10 hc hd hb hb0, XCMPLX_0.mul_comm hd hb,
      th120 (XCMPLX_0.mul_isComplex ha hd) (XCMPLX_0.mul_isComplex hc hb)
            (XCMPLX_0.mul_isComplex hb hd)]

/-- `XCMPLX_1:131` — `a ≠ 0 → a - b = a * (1 - b / a)`. -/
theorem th131 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (ha0 : a ≠ ∅) :
    a -ᶜ b = a *ᶜ (FUNCT_3.one -ᶜ (b /ᶜ a)) := by
  rw [th40 ha one_isComplex (XCMPLX_0.div_isComplex hb ha), mul_one ha,
      XCMPLX_0.mul_comm ha (XCMPLX_0.div_isComplex hb ha), lm3 hb ha ha0]

/-- `XCMPLX_1:132` — `a ≠ 0 → c = (a * c + b - b) / a`. -/
theorem th132 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (ha0 : a ≠ ∅) : c = (((a *ᶜ c) +ᶜ b) -ᶜ b) /ᶜ a := by
  rw [← th26 (XCMPLX_0.mul_isComplex ha hc) hb, XCMPLX_0.mul_comm ha hc, ← lm9 hc ha ha0]

/-! ## `Th135`–`Th186`: negation, subtraction, and multiplication identities -/

/-- `XCMPLX_1:135` — `a + (-b) = 0 → a = b`. -/
theorem th135 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a +ᶜ (-ᶜ b) = ∅) : a = b := th15 ha hb h

/-- `XCMPLX_1:136` — `a = a + b + (-b)`. -/
theorem th136 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = (a +ᶜ b) +ᶜ (-ᶜ b) := th26 ha hb

/-- `XCMPLX_1:137` — `a = a + (b + (-b))`. -/
theorem th137 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = a +ᶜ (b +ᶜ (-ᶜ b)) := th25 ha hb

/-- `XCMPLX_1:138` — `a = (-b + a) + b`. -/
theorem th138 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = ((-ᶜ b) +ᶜ a) +ᶜ b := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hb) ha]; exact th27 ha hb

/-- `XCMPLX_1:140` — `-(-a + b) = a + (-b)`. -/
theorem th140 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ ((-ᶜ a) +ᶜ b) = a +ᶜ (-ᶜ b) := by
  rw [th139 (XCMPLX_0.neg_isComplex ha) hb, XCMPLX_0.neg_involutive ha]

/-- `XCMPLX_1:141` — `a + b = -(-a + (-b))`. -/
theorem th141 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a +ᶜ b = -ᶜ ((-ᶜ a) +ᶜ (-ᶜ b)) := by
  rw [← th139 ha hb, XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex ha hb)]

/-- `XCMPLX_1:142` — `-(a - b) = b - a`. -/
theorem th142 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a -ᶜ b) = b -ᶜ a := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, th139 ha (XCMPLX_0.neg_isComplex hb),
      XCMPLX_0.neg_involutive hb, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) hb]

/-- `XCMPLX_1:143` — `-a - b = -b - a`. -/
theorem th143 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) -ᶜ b = (-ᶜ b) -ᶜ a := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hb)]

/-- `XCMPLX_1:144` — `a = -b - (-a - b)`. -/
theorem th144 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = (-ᶜ b) -ᶜ ((-ᶜ a) -ᶜ b) := by
  rw [th143 ha hb, th18 (XCMPLX_0.neg_isComplex hb) ha]

/-- `XCMPLX_1:145` — `-a - b - c = -a - c - b`. -/
theorem th145 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((-ᶜ a) -ᶜ b) -ᶜ c = ((-ᶜ a) -ᶜ c) -ᶜ b :=
  th21 (XCMPLX_0.neg_isComplex ha) hb hc

/-- `XCMPLX_1:146` — `-a - b - c = -b - c - a`. -/
theorem th146 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((-ᶜ a) -ᶜ b) -ᶜ c = ((-ᶜ b) -ᶜ c) -ᶜ a := by
  rw [th143 ha hb, th21 (XCMPLX_0.neg_isComplex hb) ha hc]

/-- `XCMPLX_1:147` — `-a - b - c = -c - b - a`. -/
theorem th147 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((-ᶜ a) -ᶜ b) -ᶜ c = ((-ᶜ c) -ᶜ b) -ᶜ a := by
  rw [th146 ha hb hc, th143 hb hc]

/-- `XCMPLX_1:148` — `(c - a) - (c - b) = -(a - b)`. -/
theorem th148 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (c -ᶜ a) -ᶜ (c -ᶜ b) = -ᶜ (a -ᶜ b) := by
  rw [th23 ha hb hc, th142 ha hb]

/-- `XCMPLX_1:149` — `0 - a = -a`. -/
theorem th149 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    ∅ -ᶜ a = -ᶜ a := by
  rw [XCMPLX_0.def8, zero_add (XCMPLX_0.neg_isComplex ha)]

/-- `XCMPLX_1:150` — `a + b = a - (-b)`. -/
theorem th150 {a b : TarskiSet.{u}}
    (_ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a +ᶜ b = a -ᶜ (-ᶜ b) := by
  rw [XCMPLX_0.def8, XCMPLX_0.neg_involutive hb]

/-- `XCMPLX_1:151` — `a = a - (b + (-b))`. -/
theorem th151 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a = a -ᶜ (b +ᶜ (-ᶜ b)) := th17 ha hb

/-- `XCMPLX_1:152` — `a - c = b + (-c) → a = b`. -/
theorem th152 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (h : a -ᶜ c = b +ᶜ (-ᶜ c)) : a = b := th19 ha hb hc h

/-- `XCMPLX_1:153` — `c - a = c + (-b) → a = b`. -/
theorem th153 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (h : c -ᶜ a = c +ᶜ (-ᶜ b)) : a = b := th20 ha hb hc h

/-- `XCMPLX_1:154` — `a + b - c = -c + a + b`. -/
theorem th154 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ b) -ᶜ c = ((-ᶜ c) +ᶜ a) +ᶜ b := by
  rw [XCMPLX_0.def8, XCMPLX_0.add_comm (XCMPLX_0.add_isComplex ha hb) (XCMPLX_0.neg_isComplex hc),
      th1 (XCMPLX_0.neg_isComplex hc) ha hb]

/-- `XCMPLX_1:155` — `a - b + c = -b + c + a`. -/
theorem th155 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) +ᶜ c = ((-ᶜ b) +ᶜ c) +ᶜ a := by
  rw [XCMPLX_0.def8, XCMPLX_0.add_comm ha (XCMPLX_0.neg_isComplex hb),
      ← th1 (XCMPLX_0.neg_isComplex hb) ha hc, XCMPLX_0.add_comm ha hc,
      th1 (XCMPLX_0.neg_isComplex hb) hc ha]

/-- `XCMPLX_1:156` — `a - (-b - c) = a + b + c`. -/
theorem th156 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ ((-ᶜ b) -ᶜ c) = (a +ᶜ b) +ᶜ c := by
  rw [th37 ha (XCMPLX_0.neg_isComplex hb) hc, ← th150 ha hb]

/-- `XCMPLX_1:157` — `a - b - c = -b - c + a`. -/
theorem th157 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) -ᶜ c = ((-ᶜ b) -ᶜ c) +ᶜ a := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
      ← th1 ha (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc),
      XCMPLX_0.add_comm ha (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hb) (XCMPLX_0.neg_isComplex hc))]

/-- `XCMPLX_1:158` — `a - b - c = -c + a - b`. -/
theorem th158 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) -ᶜ c = ((-ᶜ c) +ᶜ a) -ᶜ b := by
  rw [th21 ha hb hc, XCMPLX_0.def8 a c, XCMPLX_0.add_comm ha (XCMPLX_0.neg_isComplex hc)]

/-- `XCMPLX_1:159` — `a - b - c = -c - b + a`. -/
theorem th159 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) -ᶜ c = ((-ᶜ c) -ᶜ b) +ᶜ a := by
  rw [th157 ha hb hc, th143 hb hc]

/-- `XCMPLX_1:160` — `-(a + b) = -b - a`. -/
theorem th160 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a +ᶜ b) = (-ᶜ b) -ᶜ a := by
  rw [th139 ha hb, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) (XCMPLX_0.neg_isComplex hb),
      ← XCMPLX_0.def8]

/-- `XCMPLX_1:161` — `-(a - b) = -a + b`. -/
theorem th161 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a -ᶜ b) = (-ᶜ a) +ᶜ b := by
  rw [th142 ha hb, XCMPLX_0.def8, XCMPLX_0.add_comm hb (XCMPLX_0.neg_isComplex ha)]

/-- `XCMPLX_1:162` — `-(-a + b) = a - b`. -/
theorem th162 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ ((-ᶜ a) +ᶜ b) = a -ᶜ b := th140 ha hb

/-- `XCMPLX_1:163` — `a + b = -(-a - b)`. -/
theorem th163 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a +ᶜ b = -ᶜ ((-ᶜ a) -ᶜ b) := th141 ha hb

/-- `XCMPLX_1:164` — `-a + b - c = -c + b - a`. -/
theorem th164 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((-ᶜ a) +ᶜ b) -ᶜ c = ((-ᶜ c) +ᶜ b) -ᶜ a := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) hb, ← XCMPLX_0.def8,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc) hb, ← XCMPLX_0.def8, th21 hb ha hc]

/-- `XCMPLX_1:165` — `-a + b - c = -c - a + b`. -/
theorem th165 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((-ᶜ a) +ᶜ b) -ᶜ c = ((-ᶜ c) -ᶜ a) +ᶜ b := by
  rw [th164 ha hb hc, th29 (XCMPLX_0.neg_isComplex hc) hb ha]

/-- `XCMPLX_1:166` — `-(a + b + c) = -a - b - c`. -/
theorem th166 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ ((a +ᶜ b) +ᶜ c) = ((-ᶜ a) -ᶜ b) -ᶜ c := by
  rw [th139 (XCMPLX_0.add_isComplex ha hb) hc, th139 ha hb, ← XCMPLX_0.def8, ← XCMPLX_0.def8]

/-- `XCMPLX_1:167` — `-(a + b - c) = -a - b + c`. -/
theorem th167 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ ((a +ᶜ b) -ᶜ c) = ((-ᶜ a) -ᶜ b) +ᶜ c := by
  rw [th161 (XCMPLX_0.add_isComplex ha hb) hc, th139 ha hb, ← XCMPLX_0.def8]

/-- `XCMPLX_1:168` — `-(a - b + c) = -a + b - c`. -/
theorem th168 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ ((a -ᶜ b) +ᶜ c) = ((-ᶜ a) +ᶜ b) -ᶜ c := by
  rw [th139 (XCMPLX_0.sub_isComplex ha hb) hc, th161 ha hb, ← XCMPLX_0.def8]

/-- `XCMPLX_1:169` — `-(a - b - c) = -a + b + c`. -/
theorem th169 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ ((a -ᶜ b) -ᶜ c) = ((-ᶜ a) +ᶜ b) +ᶜ c := by
  rw [th161 (XCMPLX_0.sub_isComplex ha hb) hc, th161 ha hb]

/-- `XCMPLX_1:170` — `-(-a + b + c) = a - b - c`. -/
theorem th170 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ (((-ᶜ a) +ᶜ b) +ᶜ c) = (a -ᶜ b) -ᶜ c := by
  rw [th139 (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex ha) hb) hc, th162 ha hb, ← XCMPLX_0.def8]

/-- `XCMPLX_1:171` — `-(-a + b - c) = a - b + c`. -/
theorem th171 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ (((-ᶜ a) +ᶜ b) -ᶜ c) = (a -ᶜ b) +ᶜ c := by
  rw [th161 (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex ha) hb) hc, th162 ha hb]

/-- `XCMPLX_1:172` — `-(-a - b + c) = a + b - c`. -/
theorem th172 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ (((-ᶜ a) -ᶜ b) +ᶜ c) = (a +ᶜ b) -ᶜ c := by
  rw [th139 (XCMPLX_0.sub_isComplex (XCMPLX_0.neg_isComplex ha) hb) hc, ← th163 ha hb, ← XCMPLX_0.def8]

/-- `XCMPLX_1:173` — `-(-a - b - c) = a + b + c`. -/
theorem th173 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    -ᶜ (((-ᶜ a) -ᶜ b) -ᶜ c) = (a +ᶜ b) +ᶜ c := by
  rw [th161 (XCMPLX_0.sub_isComplex (XCMPLX_0.neg_isComplex ha) hb) hc, ← th163 ha hb]

/-- `XCMPLX_1:176` — `(-a) * (-b) = a * b`. -/
theorem th176 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) *ᶜ (-ᶜ b) = a *ᶜ b := by
  rw [th174 ha (XCMPLX_0.neg_isComplex hb), ← th175 ha hb, th174 ha hb,
      XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex ha hb)]

/-- `XCMPLX_1:177` — `-(a * (-b)) = a * b`. -/
theorem th177 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a *ᶜ (-ᶜ b)) = a *ᶜ b := by
  rw [← th175 ha hb, th174 ha hb, XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex ha hb)]

/-- `XCMPLX_1:178` — `-((-a) * b) = a * b`. -/
theorem th178 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ ((-ᶜ a) *ᶜ b) = a *ᶜ b := by
  rw [th174 ha hb, XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex ha hb)]

/-- `XCMPLX_1:179` — `(-1) * a = -a`. -/
theorem th179 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (-ᶜ FUNCT_3.one) *ᶜ a = -ᶜ a := by
  rw [th174 one_isComplex ha, one_mul ha]

/-- `XCMPLX_1:180` — `(-a) * (-1) = a`. -/
theorem th180 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (-ᶜ a) *ᶜ (-ᶜ FUNCT_3.one) = a := by
  rw [th176 ha one_isComplex, mul_one ha]

/-- `XCMPLX_1:181` — `b ≠ 0 ∧ a * b = -b → a = -1`. -/
theorem th181 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hb0 : b ≠ ∅) (h : a *ᶜ b = -ᶜ b) : a = -ᶜ FUNCT_3.one :=
  th5 ha (XCMPLX_0.neg_isComplex one_isComplex) hb hb0 (by rw [th179 hb]; exact h)

/-- `XCMPLX_1:182` — `a * a = 1 → a = 1 ∨ a = -1`. -/
theorem th182 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (h : a *ᶜ a = FUNCT_3.one) : a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one := by
  have hprod : (a -ᶜ FUNCT_3.one) *ᶜ (a +ᶜ FUNCT_3.one) = ∅ := by
    rw [th46 ha one_isComplex ha one_isComplex, h, mul_one ha, one_mul ha,
        mul_one one_isComplex, ← th26 one_isComplex ha, th14 one_isComplex]
  rcases th6 (XCMPLX_0.sub_isComplex ha one_isComplex) (XCMPLX_0.add_isComplex ha one_isComplex) hprod with h1 | h2
  · exact Or.inl (th15 ha one_isComplex h1)
  · exact Or.inr (XCMPLX_0.neg_uniq one_isComplex ha (by rw [XCMPLX_0.add_comm one_isComplex ha]; exact h2))

/-- `XCMPLX_1:183` — `-a + 2 * a = a`. -/
theorem th183 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (-ᶜ a) +ᶜ (two *ᶜ a) = a := by
  rw [th11 ha, th1 (XCMPLX_0.neg_isComplex ha) ha ha, neg_add_self ha, zero_add ha]

/-- `XCMPLX_1:184` — `(a - b) * c = (b - a) * (-c)`. -/
theorem th184 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) *ᶜ c = (b -ᶜ a) *ᶜ (-ᶜ c) := by
  rw [← th142 ha hb, th176 (XCMPLX_0.sub_isComplex ha hb) hc]

/-- `XCMPLX_1:185` — `(a - b) * c = -((b - a) * c)`. -/
theorem th185 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a -ᶜ b) *ᶜ c = -ᶜ ((b -ᶜ a) *ᶜ c) := by
  rw [← th142 ha hb, th178 (XCMPLX_0.sub_isComplex ha hb) hc]

/-- `XCMPLX_1:186` — `a - 2 * a = -a`. -/
theorem th186 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a -ᶜ (two *ᶜ a) = -ᶜ a := by
  rw [th11 ha, th36 ha ha ha, th14 ha, th149 ha]

/-! ## `Th187`–`Th235` and `Lm18`–`Lm19`: negation/inverse/division identities -/

/-- `XCMPLX_1:187` — `-(a / b) = (-a) / b`. -/
theorem th187 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a /ᶜ b) = (-ᶜ a) /ᶜ b := lm17 ha hb

/-- `XCMPLX_1:Lm19` — `(-a)" = -(a")`. -/
theorem lm19 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.inv (-ᶜ a) = -ᶜ (XCMPLX_0.inv a) := by
  symm
  refine XCMPLX_0.inv_uniq (XCMPLX_0.neg_isComplex ha)
    (XCMPLX_0.neg_isComplex (XCMPLX_0.inv_isComplex ha)) ?_ ?_
  · intro hna0
    have ha0 : a ≠ ∅ := fun h => hna0 (by rw [h, neg_zero])
    rw [th176 ha (XCMPLX_0.inv_isComplex ha), (XCMPLX_0.def7 ha).1 ha0]
  · intro hna0
    rw [th134 ha hna0, XCMPLX_0.inv_zero, neg_zero]

/-- `XCMPLX_1:188` — `a / (-b) = -(a / b)`. -/
theorem th188 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a /ᶜ (-ᶜ b) = -ᶜ (a /ᶜ b) := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, lm19 hb, ← th175 ha (XCMPLX_0.inv_isComplex hb),
      th174 ha (XCMPLX_0.inv_isComplex hb)]

/-- `XCMPLX_1:189` — `-(a / (-b)) = a / b`. -/
theorem th189 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ (a /ᶜ (-ᶜ b)) = a /ᶜ b := by
  rw [th188 ha hb, XCMPLX_0.neg_involutive (XCMPLX_0.div_isComplex ha hb)]

/-- `XCMPLX_1:190` — `-((-a) / b) = a / b`. -/
theorem th190 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    -ᶜ ((-ᶜ a) /ᶜ b) = a /ᶜ b := by
  rw [← lm17 ha hb, XCMPLX_0.neg_involutive (XCMPLX_0.div_isComplex ha hb)]

/-- `XCMPLX_1:191` — `(-a) / (-b) = a / b`. -/
theorem th191 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) /ᶜ (-ᶜ b) = a /ᶜ b := by
  rw [th188 (XCMPLX_0.neg_isComplex ha) hb, th190 ha hb]

/-- `XCMPLX_1:192` — `(-a) / b = a / (-b)`. -/
theorem th192 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) /ᶜ b = a /ᶜ (-ᶜ b) := by
  rw [← lm17 ha hb, ← th188 ha hb]

/-- `XCMPLX_1:193` — `-a = a / (-1)`. -/
theorem th193 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    -ᶜ a = a /ᶜ (-ᶜ FUNCT_3.one) := by
  rw [th188 ha one_isComplex, XCMPLX_0.def9]
  have h1 : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one :=
    (XCMPLX_0.inv_uniq one_isComplex one_isComplex
      (fun _ => mul_one one_isComplex) (fun h => absurd h zero_ne_one.symm)).symm
  rw [h1, mul_one ha]

/-- `XCMPLX_1:194` — `a = (-a) / (-1)`. -/
theorem th194 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a = (-ᶜ a) /ᶜ (-ᶜ FUNCT_3.one) := by
  rw [← th193 (XCMPLX_0.neg_isComplex ha), XCMPLX_0.neg_involutive ha]

/-- `XCMPLX_1:195` — `a / b = -1 → a = -b ∧ b = -a`. -/
theorem th195 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a /ᶜ b = -ᶜ FUNCT_3.one) : a = -ᶜ b ∧ b = -ᶜ a := by
  have hb0 : b ≠ ∅ := by
    intro h0; rw [h0, th49 ha] at h
    exact zero_ne_one (th134 one_isComplex h.symm).symm
  have hab : a = -ᶜ b := by
    calc a = (a /ᶜ b) *ᶜ b := (lm3 ha hb hb0).symm
      _ = (-ᶜ FUNCT_3.one) *ᶜ b := by rw [h]
      _ = -ᶜ b := th179 hb
  exact ⟨hab, by rw [hab, XCMPLX_0.neg_involutive hb]⟩

/-- `XCMPLX_1:196` — `b ≠ 0 ∧ b / a = -b → a = -1`. -/
theorem th196 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hb0 : b ≠ ∅) (h : b /ᶜ a = -ᶜ b) : a = -ᶜ FUNCT_3.one := by
  have ha0 : a ≠ ∅ := by
    intro h0; rw [h0, th49 hb] at h
    exact hb0 (th134 hb h.symm)
  have h1 : b = (-ᶜ b) *ᶜ a := by
    have := congrArg (fun x => x *ᶜ a) h
    rwa [lm3 hb ha ha0] at this
  have h2 : a *ᶜ b = -ᶜ b := by
    have := congrArg XCMPLX_0.neg h1
    rw [th178 hb ha, XCMPLX_0.mul_comm hb ha] at this
    exact this.symm
  exact th181 ha hb hb0 h2

/-- `XCMPLX_1:197` — `a ≠ 0 → (-a) / a = -1`. -/
theorem th197 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    (-ᶜ a) /ᶜ a = -ᶜ FUNCT_3.one := by
  rw [← lm17 ha ha, lm5 ha ha0]

/-- `XCMPLX_1:198` — `a ≠ 0 → a / (-a) = -1`. -/
theorem th198 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    a /ᶜ (-ᶜ a) = -ᶜ FUNCT_3.one := by
  rw [th188 ha ha, lm5 ha ha0]

/-- `XCMPLX_1:Lm18` — `a ≠ 0 ∧ a = a" → a = 1 ∨ a = -1`. -/
theorem lm18 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (ha0 : a ≠ ∅) (h : a = XCMPLX_0.inv a) : a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one := by
  apply th182 ha
  calc a *ᶜ a = a *ᶜ XCMPLX_0.inv a := by rw [← h]
    _ = FUNCT_3.one := (XCMPLX_0.def7 ha).1 ha0

/-- `XCMPLX_1:199` — `a ≠ 0 ∧ a = 1 / a → a = 1 ∨ a = -1`. -/
theorem th199 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (ha0 : a ≠ ∅) (h : a = FUNCT_3.one /ᶜ a) : a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one :=
  lm18 ha ha0 (by rwa [lm4 ha] at h)

/-- `XCMPLX_1:200` — `b ≠ 0 ∧ d ≠ 0 ∧ b ≠ -d ∧ a / b = e / d → a / b = (a + e) / (b + d)`. -/
theorem th200 {a b d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e)
    (hb0 : b ≠ ∅) (hd0 : d ≠ ∅) (hbd : b ≠ -ᶜ d) (h : a /ᶜ b = e /ᶜ d) :
    a /ᶜ b = (a +ᶜ e) /ᶜ (b +ᶜ d) := by
  have hbd0 : b +ᶜ d ≠ ∅ := fun h0 => hbd (XCMPLX_0.neg_uniq hd hb (by rw [XCMPLX_0.add_comm hd hb]; exact h0))
  have hmul : a *ᶜ d = e *ᶜ b := th95 ha he hd hb hd0 hb0 h
  have hEq : a *ᶜ (b +ᶜ d) = (a +ᶜ e) *ᶜ b := by
    rw [th8 ha hb hd, add_mul ha he hb, hmul]
  exact th94 ha (XCMPLX_0.add_isComplex ha he) (XCMPLX_0.add_isComplex hb hd) hb hbd0 hb0 hEq

/-- `XCMPLX_1:201` — `a" = b" → a = b`. -/
theorem th201 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : XCMPLX_0.inv a = XCMPLX_0.inv b) : a = b := lm12 ha hb h

/-- `XCMPLX_1:202` — `0" = 0`. -/
theorem th202 : XCMPLX_0.inv (∅ : TarskiSet.{u}) = ∅ := XCMPLX_0.inv_zero

/-- `XCMPLX_1:203` — `b ≠ 0 → a = a * b * b"`. -/
theorem th203 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    a = (a *ᶜ b) *ᶜ XCMPLX_0.inv b := lm9 ha hb hb0

/-- `XCMPLX_1:204` — `a" * b" = (a * b)"`. -/
theorem th204 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv a *ᶜ XCMPLX_0.inv b = XCMPLX_0.inv (a *ᶜ b) := lm1 ha hb

/-- `XCMPLX_1:205` — `(a * b")" = a" * b`. -/
theorem th205 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv (a *ᶜ XCMPLX_0.inv b) = XCMPLX_0.inv a *ᶜ b := lm11 ha hb

/-- `XCMPLX_1:206` — `(a" * b")" = a * b`. -/
theorem th206 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv (XCMPLX_0.inv a *ᶜ XCMPLX_0.inv b) = a *ᶜ b := by
  rw [lm1 ha hb, XCMPLX_0.inv_involutive (XCMPLX_0.mul_isComplex ha hb)]

/-- `XCMPLX_1:207` — `a ≠ 0 ∧ b ≠ 0 → a * b" ≠ 0`. -/
theorem th207 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) : a *ᶜ XCMPLX_0.inv b ≠ ∅ :=
  XCMPLX_0.div_nonzero ha hb ha0 hb0

/-- `XCMPLX_1:208` — `a ≠ 0 ∧ b ≠ 0 → a" * b" ≠ 0`. -/
theorem th208 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) : XCMPLX_0.inv a *ᶜ XCMPLX_0.inv b ≠ ∅ :=
  XCMPLX_0.mul_nonzero (XCMPLX_0.inv_isComplex ha) (XCMPLX_0.inv_isComplex hb)
    (XCMPLX_0.inv_nonzero ha ha0) (XCMPLX_0.inv_nonzero hb hb0)

/-- `XCMPLX_1:209` — `a * b" = 1 → a = b`. -/
theorem th209 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a *ᶜ XCMPLX_0.inv b = FUNCT_3.one) : a = b := th58 ha hb h

/-- `XCMPLX_1:210` — `a * b = 1 → a = b"`. -/
theorem th210 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : a *ᶜ b = FUNCT_3.one) : a = XCMPLX_0.inv b := by
  rw [← lm4 hb]; exact th73 ha hb h

/-- `XCMPLX_1:211` — `a ≠ 0 ∧ b ≠ 0 → a" + b" = (a + b) * (a * b)"`. -/
theorem th211 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) :
    XCMPLX_0.inv a +ᶜ XCMPLX_0.inv b = (a +ᶜ b) *ᶜ XCMPLX_0.inv (a *ᶜ b) := by
  rw [← lm4 ha, ← lm4 hb, th116 one_isComplex ha one_isComplex hb ha0 hb0,
      one_mul hb, one_mul ha, XCMPLX_0.add_comm hb ha, ← XCMPLX_0.def9]

/-- `XCMPLX_1:212` — `a ≠ 0 ∧ b ≠ 0 → a" - b" = (b - a) * (a * b)"`. -/
theorem th212 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) :
    XCMPLX_0.inv a -ᶜ XCMPLX_0.inv b = (b -ᶜ a) *ᶜ XCMPLX_0.inv (a *ᶜ b) := by
  rw [← lm4 ha, ← lm4 hb, th130 one_isComplex ha one_isComplex hb ha0 hb0,
      one_mul hb, one_mul ha, ← XCMPLX_0.def9]

/-- `XCMPLX_1:213` — `(a / b)" = b / a`. -/
theorem th213 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv (a /ᶜ b) = b /ᶜ a := lm7 ha hb

/-- `XCMPLX_1:214` — `a" / b" = b / a`. -/
theorem th214 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv a /ᶜ XCMPLX_0.inv b = b /ᶜ a := by
  rw [XCMPLX_0.def9, XCMPLX_0.def9, XCMPLX_0.inv_involutive hb,
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex ha) hb]

/-- `XCMPLX_1:215` — `1 / a = a"`. -/
theorem th215 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ a = XCMPLX_0.inv a := lm4 ha

/-- `XCMPLX_1:216` — `1 / a" = a`. -/
theorem th216 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ XCMPLX_0.inv a = a := lm16 ha

/-- `XCMPLX_1:217` — `(1 / a)" = a`. -/
theorem th217 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.inv (FUNCT_3.one /ᶜ a) = a := by
  rw [lm4 ha, XCMPLX_0.inv_involutive ha]

/-- `XCMPLX_1:218` — `1 / a = b" → a = b`. -/
theorem th218 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : FUNCT_3.one /ᶜ a = XCMPLX_0.inv b) : a = b := by
  rw [lm4 ha] at h; exact lm12 ha hb h

/-- `XCMPLX_1:219` — `a / b" = a * b`. -/
theorem th219 {a b : TarskiSet.{u}}
    (_ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    a /ᶜ XCMPLX_0.inv b = a *ᶜ b := by
  rw [XCMPLX_0.def9, XCMPLX_0.inv_involutive hb]

/-- `XCMPLX_1:220` — `a" * (c / b) = c / (a * b)`. -/
theorem th220 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    XCMPLX_0.inv a *ᶜ (c /ᶜ b) = c /ᶜ (a *ᶜ b) := by
  rw [← lm4 ha, lm15 hc hb ha, XCMPLX_0.mul_comm hb ha]

/-- `XCMPLX_1:221` — `a" / b = (a * b)"`. -/
theorem th221 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.inv a /ᶜ b = XCMPLX_0.inv (a *ᶜ b) := lm1 ha hb

/-- `XCMPLX_1:222` — `(-a)" = -(a")`. -/
theorem th222 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.inv (-ᶜ a) = -ᶜ XCMPLX_0.inv a := lm19 ha

/-- `XCMPLX_1:223` — `a ≠ 0 ∧ a = a" → a = 1 ∨ a = -1`. -/
theorem th223 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (ha0 : a ≠ ∅) (h : a = XCMPLX_0.inv a) : a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one :=
  lm18 ha ha0 h

/-- `XCMPLX_1:224` — `a + b + c - b = a + c`. -/
theorem th224 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((a +ᶜ b) +ᶜ c) -ᶜ b = a +ᶜ c := by
  rw [th29 (XCMPLX_0.add_isComplex ha hb) hc hb, ← th26 ha hb]

/-- `XCMPLX_1:225` — `a - b + c + b = a + c`. -/
theorem th225 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((a -ᶜ b) +ᶜ c) +ᶜ b = a +ᶜ c := by
  rw [← th1 (XCMPLX_0.sub_isComplex ha hb) hc hb, XCMPLX_0.add_comm hc hb,
      th1 (XCMPLX_0.sub_isComplex ha hb) hb hc, ← th27 ha hb]

/-- `XCMPLX_1:226` — `a + b - c - b = a - c`. -/
theorem th226 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((a +ᶜ b) -ᶜ c) -ᶜ b = a -ᶜ c := by
  rw [th21 (XCMPLX_0.add_isComplex ha hb) hc hb, ← th26 ha hb]

/-- `XCMPLX_1:227` — `a - b - c + b = a - c`. -/
theorem th227 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    ((a -ᶜ b) -ᶜ c) +ᶜ b = a -ᶜ c := by
  rw [← th29 (XCMPLX_0.sub_isComplex ha hb) hb hc, ← th27 ha hb]

/-- `XCMPLX_1:228` — `a - a - b = -b`. -/
theorem th228 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (a -ᶜ a) -ᶜ b = -ᶜ b := by
  rw [th14 ha, th149 hb]

/-- `XCMPLX_1:229` — `-a + a - b = -b`. -/
theorem th229 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    ((-ᶜ a) +ᶜ a) -ᶜ b = -ᶜ b := by
  rw [neg_add_self ha, th149 hb]

/-- `XCMPLX_1:230` — `a - b - a = -b`. -/
theorem th230 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (a -ᶜ b) -ᶜ a = -ᶜ b := by
  rw [th21 ha hb ha, th228 ha hb]

/-- `XCMPLX_1:231` — `-a - b + a = -b`. -/
theorem th231 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    ((-ᶜ a) -ᶜ b) +ᶜ a = -ᶜ b := by
  rw [← th29 (XCMPLX_0.neg_isComplex ha) ha hb, neg_add_self ha, th149 hb]

/-- `XCMPLX_1:232` — `b ≠ 0 → ∃ e, isComplex e ∧ a = b / e`. -/
theorem th232 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hb0 : b ≠ ∅) :
    ∃ e : TarskiSet.{u}, XCMPLX_0.isComplex e ∧ a = b /ᶜ e := by
  by_cases ha0 : a = ∅
  · exact ⟨∅, zero_isComplex, by rw [ha0, th49 hb]⟩
  · refine ⟨b /ᶜ a, XCMPLX_0.div_isComplex hb ha, ?_⟩
    rw [th52 hb ha hb0]

/-- `XCMPLX_1:233` — `a / (b * c * (d / e)) = (e / c) * (a / (b * d))`. -/
theorem th233 {a b c d e : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) (he : XCMPLX_0.isComplex e) :
    a /ᶜ ((b *ᶜ c) *ᶜ (d /ᶜ e)) = (e /ᶜ c) *ᶜ (a /ᶜ (b *ᶜ d)) :=
  th86 ha hb hc hd he

/-- `XCMPLX_1:234` — `((d - c) / b) * a + c = (1 - a / b) * c + (a / b) * d`. -/
theorem th234 {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (((d -ᶜ c) /ᶜ b) *ᶜ a) +ᶜ c =
      ((FUNCT_3.one -ᶜ (a /ᶜ b)) *ᶜ c) +ᶜ ((a /ᶜ b) *ᶜ d) := by
  rw [sub_mul one_isComplex (XCMPLX_0.div_isComplex ha hb) hc, one_mul hc,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hd hc) hb) ha,
      lm8 ha (XCMPLX_0.sub_isComplex hd hc) hb, th40 ha hd hc,
      ← th120 (XCMPLX_0.mul_isComplex ha hd) (XCMPLX_0.mul_isComplex ha hc) hb,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hb) hc, lm8 hc ha hb, XCMPLX_0.mul_comm hc ha,
      XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hb) hd, lm8 hd ha hb, XCMPLX_0.mul_comm hd ha,
      XCMPLX_0.add_comm
        (XCMPLX_0.sub_isComplex hc (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex ha hc) hb))
        (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex ha hd) hb),
      XCMPLX_0.def8 (a *ᶜ d /ᶜ b) (a *ᶜ c /ᶜ b),
      XCMPLX_0.def8 c (a *ᶜ c /ᶜ b),
      ← th1 (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex ha hd) hb)
        (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex ha hc) hb)) hc,
      XCMPLX_0.add_comm
        (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex ha hc) hb)) hc]

/-- `XCMPLX_1:235` — `a ≠ 0 → a * b + c = a * (b + c / a)`. -/
theorem th235 {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c)
    (ha0 : a ≠ ∅) : (a *ᶜ b) +ᶜ c = a *ᶜ (b +ᶜ (c /ᶜ a)) := by
  rw [th8 ha hb (XCMPLX_0.div_isComplex hc ha),
      XCMPLX_0.mul_comm ha (XCMPLX_0.div_isComplex hc ha), lm3 hc ha ha0]

end XCMPLX_1
