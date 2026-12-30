module

public import MizarCCL.SEQM_3
public import MizarCCL.RECDEF_1
public import MizarCCL.RFINSEQ
public import MizarCCL.AXIOMS
public import MizarCCL.XXREAL_2
public import MizarCCL.SEQ_2
public import MizarCCL.SEQ_1
public import MizarCCL.MEMBERED
public import MizarCCL.ABSVALUE
public import MizarCCL.COMPLEX1
public import MizarCCL.SQUARE_1
public import MizarCCL.MEMBER_1
public import MizarCCL.RVSUM_1
public import MizarCCL.FINSEQOP
public import MizarCCL.BINOP_2

@[expose] public section

namespace SEQ_4

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local postfix:max "⁻¹ᶜ" => XCMPLX_0.inv

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (XREAL_0.real_isExtReal ha)

private theorem le_antisymm_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) h1 h2

private theorem le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb)
    (XREAL_0.real_isExtReal hc) h1 h2

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := NUMBERS.zero_mem_NAT
private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem real_of_mem {X x : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hx : x ∈ X) :
    XREAL_0.isReal x := hX x hx

/-- SEQ_4:1 (Th1) — sets of reals separated by `<` have a separating real. -/
theorem th1 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (h : ∀ r p, r ∈ X → p ∈ Y → r <ᵉ p) :
    ∃ g, XREAL_0.isReal g ∧ ∀ r p, r ∈ X → p ∈ Y → r ≤ᵉ g ∧ g ≤ᵉ p := by
  obtain ⟨g, hg, hsep⟩ := AXIOMS.th1 hX hY (fun r p hr hp => (h r p hr hp).1)
  exact ⟨g, hg, hsep⟩



private theorem lt_of_not_le {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : ¬ a ≤ᵉ b) : b <ᵉ a := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) with hle | hle
  · exact (h hle).elim
  · by_cases heq : b = a
    · exact (h (heq ▸ le_refl_r hb)).elim
    · exact ⟨hle, heq⟩

private theorem le_of_not_lt {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : ¬ b <ᵉ a) : a ≤ᵉ b :=
  Classical.byContradiction fun hn => h (lt_of_not_le ha hb hn)

private theorem add_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a +ᶜ b) := XREAL_0.add_isReal ha hb

private theorem sub_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a -ᶜ b) := XREAL_0.sub_isReal ha hb

private theorem sub_add_cancel {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (hb : XCMPLX_0.isComplex b) : (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 ha hb).symm

private theorem rc {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

/-- SEQ_4:2 (Th2) — a nonempty set of reals closed under adding `p > 0` is unbounded above. -/
theorem th2 {X p : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hp : XREAL_0.isReal p)
    (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) (hne : ∃ r, r ∈ X)
    (hcl : ∀ r, r ∈ X → r +ᶜ p ∈ X) :
    ∀ g, XREAL_0.isReal g → ∃ r, r ∈ X ∧ g <ᵉ r := by
  intro g hg
  apply Classical.byContradiction
  intro hno
  have hub : ∀ r, r ∈ X → r ≤ᵉ g := fun r hr =>
    le_of_not_lt (hX r hr) hg (fun hlt => hno ⟨r, hr, hlt⟩)
  obtain ⟨Y, hY⟩ := XBOOLE_0.sch_separation NUMBERS.REAL (fun p1 => ∀ r, r ∈ X → r ≤ᵉ p1)
  have hYr : Y ⊆ NUMBERS.REAL := fun x hx => ((hY x).mp hx).1
  have hsep : ∀ r p1, r ∈ X → p1 ∈ Y → r ≤ᵉ p1 := fun r p1 hr hp1 => ((hY p1).mp hp1).2 r hr
  obtain ⟨g2, hg2, hsep2⟩ := AXIOMS.th1 hX hYr hsep
  have hgY : g ∈ Y := (hY g).mpr ⟨hg, hub⟩
  obtain ⟨r0, hr0⟩ := hne
  have hr0R := hX r0 hr0
  have hgpR : XREAL_0.isReal (g2 -ᶜ p) := sub_isReal hg2 hp
  have hgp : g2 -ᶜ p ∈ Y := by
    apply Classical.byContradiction
    intro hnot
    have hex : ∃ r1, r1 ∈ X ∧ g2 -ᶜ p <ᵉ r1 := by
      apply Classical.byContradiction
      intro hnone
      exact hnot ((hY _).mpr ⟨hgpR, fun r hr =>
        le_of_not_lt (hX r hr) hgpR (fun hlt => hnone ⟨r, hr, hlt⟩)⟩)
    obtain ⟨r1, hr1, hlt⟩ := hex
    have hr1R := hX r1 hr1
    have hr1p := hcl r1 hr1
    have hle : r1 +ᶜ p ≤ᵉ g2 := (hsep2 (r1 +ᶜ p) g hr1p hgY).1
    have hlt2 : g2 <ᵉ r1 +ᶜ p := by
      have h := (XREAL_1.th6 hgpR hr1R hp).mp hlt.1
      rw [sub_add_cancel (rc hg2) (rc hp)] at h
      refine ⟨h, fun heq => hlt.2 ?_⟩
      have h' := congrArg (fun t => t -ᶜ p) heq
      rw [(XCMPLX_1.th26 (rc hr1R) (rc hp)).symm] at h'

      exact h'
    exact hlt2.2 (le_antisymm_r hg2 (add_isReal hr1R hp) hlt2.1 hle)
  have hltp : g2 -ᶜ p <ᵉ g2 := by
    have h := XREAL_1.th29 hp hgpR hp0
    rwa [sub_add_cancel (rc hg2) (rc hp)] at h
  have hge : g2 ≤ᵉ g2 -ᶜ p := (hsep2 r0 (g2 -ᶜ p) hr0 hgp).2
  exact hltp.2 (le_antisymm_r hgpR hg2 hltp.1 hge)

/-- SEQ_4:3 (Th3) — every real is exceeded by a natural number. -/
theorem th3 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ n, ORDINAL1.isNatural n ∧ r <ᵉ n := by
  have hsub : NUMBERS.NAT ⊆ NUMBERS.REAL := NUMBERS.NAT_sub_REAL
  have hcl : ∀ x, x ∈ NUMBERS.NAT → x +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := fun x hx =>
    AXIOMS.th2 hx (nat_mem_NAT one_isNatural)
  have h01 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
    refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
      rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
    exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)
  obtain ⟨n, hn, hlt⟩ := th2 hsub one_isReal h01 ⟨∅, NUMBERS.zero_mem_NAT⟩ hcl r hr
  exact ⟨n, (ORDINAL1.def12 n).mpr hn, hlt⟩

private theorem neg_zero_c : -ᶜ (∅ : TarskiSet.{u}) = ∅ :=
  XCMPLX_1.th3 (rc zero_isReal) (XCMPLX_0.neg_isComplex (rc zero_isReal))
    (XCMPLX_0.def6 (rc zero_isReal)).symm

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 hx hx
  have h0 : x -ᶜ x = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 hx
  rw [h0, XCMPLX_0.def8, neg_zero_c] at h
  exact h.symm

private theorem abs_isReal (x : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs x) :=
  COMPLEX1.cabs_isReal x

private theorem abs_nonneg {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs x :=
  COMPLEX1.th46 (rc hx)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)

private theorem le_add_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a +ᶜ FUNCT_3.one :=
  (XREAL_1.th29 one_isReal ha zero_lt_one).1

/-- SEQ_4:4 (Th4) — `X` is real-bounded iff some `s > 0` bounds `|r|` for real `r ∈ X`. -/
theorem th4 {X : TarskiSet.{u}} (hXR : X ⊆ NUMBERS.REAL) :
    XXREAL_2.isRealBounded X ↔
      ∃ s, XREAL_0.isReal s ∧ (∅ : TarskiSet.{u}) <ᵉ s ∧
        ∀ r, XREAL_0.isReal r → r ∈ X → COMPLEX1.cabs r <ᵉ s := by
  constructor
  · rintro ⟨⟨s2, hs2, hlb⟩, ⟨s1, hs1, hub⟩⟩
    have ha1 := abs_isReal s1
    have ha2 := abs_isReal s2
    have hsumR : XREAL_0.isReal (COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2) := XREAL_0.add_isReal (abs_isReal s1) (abs_isReal s2)
    refine ⟨COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one,
      add_isReal hsumR one_isReal, ?_, ?_⟩
    · have hsum : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 := by
        have := XREAL_1.th7 zero_isReal ha1 zero_isReal ha2 (abs_nonneg hs1) (abs_nonneg hs2)
        rwa [add_zero_c (rc zero_isReal)] at this
      have hpos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one := by
        have hle1 : COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 ≤ᵉ
            COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one :=
          (XREAL_1.th29 one_isReal hsumR zero_lt_one).1
        refine ⟨le_trans_r zero_isReal hsumR (add_isReal hsumR one_isReal) hsum hle1, ?_⟩
        intro heq
        have hle2 : COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one ≤ᵉ
            COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 := by
          rw [← heq]; exact hsum
        exact (XREAL_1.th29 one_isReal hsumR zero_lt_one).2
          (le_antisymm_r (a := COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one)
            (b := COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2)
            (add_isReal hsumR one_isReal) hsumR hle2 hle1).symm
      exact hpos
    · intro r hr hrX
      have hrs1 : r ≤ᵉ s1 := hub.2 r hrX
      have hs2r : s2 ≤ᵉ r := hlb.2 r hrX
      have hr_le : r ≤ᵉ COMPLEX1.cabs s1 :=
        le_trans_r hr hs1 ha1 hrs1 (ABSVALUE.th4 hs1).2
      have hneg : -ᶜ COMPLEX1.cabs s2 ≤ᵉ r :=
        le_trans_r (XREAL_0.neg_isReal ha2) hs2 hr (ABSVALUE.th4 hs2).1 hs2r
      have hup : r <ᵉ COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one := by
        have hle : r ≤ᵉ COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 := by
          have := XREAL_1.th7 hr ha1 zero_isReal ha2 hr_le (abs_nonneg hs2)
          rwa [add_zero_c (rc hr)] at this
        have := XREAL_1.th29 one_isReal hsumR zero_lt_one
        exact ⟨le_trans_r hr hsumR (add_isReal hsumR one_isReal) hle this.1, fun heq => this.2 (le_antisymm_r hsumR (add_isReal hsumR one_isReal) this.1 (heq ▸ hle))⟩
      have hlow : -ᶜ (COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one) <ᵉ r := by
        have hna1 : -ᶜ COMPLEX1.cabs s1 ≤ᵉ (∅ : TarskiSet.{u}) := by
          have := (XREAL_1.th24 zero_isReal ha1).mp (abs_nonneg hs1)
          rwa [neg_zero_c] at this
        have hstep : (-ᶜ COMPLEX1.cabs s1) +ᶜ (-ᶜ COMPLEX1.cabs s2) ≤ᵉ -ᶜ COMPLEX1.cabs s2 := by
          have := XREAL_1.th7 (XREAL_0.neg_isReal ha1) zero_isReal (XREAL_0.neg_isReal ha2)
            (XREAL_0.neg_isReal ha2) hna1 (le_refl_r (XREAL_0.neg_isReal ha2))
          rwa [show (∅ : TarskiSet.{u}) +ᶜ (-ᶜ COMPLEX1.cabs s2) = -ᶜ COMPLEX1.cabs s2 from
            by rw [XCMPLX_0.add_comm (rc zero_isReal) (XCMPLX_0.neg_isComplex (rc ha2))]; exact add_zero_c (XCMPLX_0.neg_isComplex (rc ha2))] at this
        have hle : -ᶜ (COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2) ≤ᵉ r := by
          rw [XCMPLX_1.th139 (rc ha1) (rc ha2)]
          exact le_trans_r (add_isReal (XREAL_0.neg_isReal ha1) (XREAL_0.neg_isReal ha2))
            (XREAL_0.neg_isReal ha2) hr hstep hneg
        have hlt : -ᶜ (COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2 +ᶜ FUNCT_3.one) <ᵉ
            -ᶜ (COMPLEX1.cabs s1 +ᶜ COMPLEX1.cabs s2) := by
          have h := XREAL_1.th29 one_isReal hsumR zero_lt_one
          have hle' := (XREAL_1.th24 hsumR (add_isReal hsumR one_isReal)).mp h.1
          refine ⟨hle', fun heq => h.2 ?_⟩
          exact (XCMPLX_1.th133 (rc (XREAL_0.add_isReal hsumR one_isReal)) (rc hsumR) heq).symm
        exact ⟨le_trans_r (XREAL_0.neg_isReal (add_isReal hsumR one_isReal))
            (XREAL_0.neg_isReal hsumR) hr hlt.1 hle,
          fun heq => hlt.2 (le_antisymm_r (XREAL_0.neg_isReal (add_isReal hsumR one_isReal))
            (XREAL_0.neg_isReal hsumR) hlt.1 (heq ▸ hle))⟩
      exact (SEQ_2.th1 (add_isReal hsumR one_isReal) hr).mp ⟨hlow, hup⟩
  · rintro ⟨s, hs, hs0, hb⟩
    have hreal : ∀ r, r ∈ X → XREAL_0.isReal r := fun r hr => hXR r hr
    constructor
    · refine ⟨-ᶜ s, XREAL_0.neg_isReal hs, ⟨XXREAL_0.real_isExtReal (XREAL_0.neg_isReal hs), fun r hrX => ?_⟩⟩
      have hr := hreal r hrX
      have habs := (SEQ_2.th1 hs hr).mpr (hb r hr hrX)
      exact habs.1.1
    · refine ⟨s, hs, ⟨XXREAL_0.real_isExtReal hs, fun r hrX => ?_⟩⟩
      have hr := hreal r hrX
      have habs := (SEQ_2.th1 hs hr).mpr (hb r hr hrX)
      exact habs.2.1


/-- SEQ_4:def 1 — `upper_bound X`, identified with `sup X`. -/
noncomputable def upperBound (X : TarskiSet.{u}) : TarskiSet.{u} := XXREAL_2.sup X

/-- SEQ_4:def 2 — `lower_bound X`, identified with `inf X`. -/
noncomputable def lowerBound (X : TarskiSet.{u}) : TarskiSet.{u} := XXREAL_2.inf X


private theorem sub_self_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ a = ∅ := by
  rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 ha

private theorem realMembered_ext {X : TarskiSet.{u}} (h : MEMBERED.isRealMembered X) :
    MEMBERED.isExtRealMembered X := MEMBERED.realMembered_isExtRealMembered h

/-- SEQ_4:5 (Th5) — a nonempty bounded-above real-membered set has a least upper bound,
approached from below. -/
theorem th5 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hba : XXREAL_2.isBoundedAbove X) :
    ∃ g, XREAL_0.isReal g ∧ (∀ r, r ∈ X → r ≤ᵉ g) ∧
      ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ g -ᶜ s <ᵉ r := by
  have hg := XXREAL_2.sup_isReal hX hne hba
  have hXe := realMembered_ext hX
  refine ⟨XXREAL_2.sup X, hg, fun r hr => XXREAL_2.th4 hXe hr, ?_⟩
  intro s hs hs0
  apply Classical.byContradiction
  intro hno
  have hgs : XREAL_0.isReal (XXREAL_2.sup X -ᶜ s) := sub_isReal hg hs
  have hub : XXREAL_2.isUpperBound X (XXREAL_2.sup X -ᶜ s) :=
    ⟨XREAL_0.real_isExtReal hgs, fun r hr =>
      le_of_not_lt (hX r hr) hgs (fun hlt => hno ⟨r, hr, hlt⟩)⟩
  have hle : XXREAL_2.sup X ≤ᵉ XXREAL_2.sup X -ᶜ s := (XXREAL_2.def3_spec hXe).2 _ hub
  have hlt : XXREAL_2.sup X -ᶜ s <ᵉ XXREAL_2.sup X := by
    have h := XREAL_1.th29 hs hgs hs0
    rwa [sub_add_cancel (rc hg) (rc hs)] at h
  exact hlt.2 (le_antisymm_r hgs hg hlt.1 hle)

/-- SEQ_4:6 (Th6) — the least-upper-bound characterization is unique. -/
theorem th6 {X g1 g2 : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X)
    (hg1 : XREAL_0.isReal g1) (hg2 : XREAL_0.isReal g2)
    (h1 : ∀ r, r ∈ X → r ≤ᵉ g1)
    (h2 : ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ g1 -ᶜ s <ᵉ r)
    (h3 : ∀ r, r ∈ X → r ≤ᵉ g2)
    (h4 : ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ g2 -ᶜ s <ᵉ r) :
    g1 = g2 := by
  apply Classical.byContradiction
  intro hne
  have key : ∀ a b : TarskiSet.{u}, XREAL_0.isReal a → XREAL_0.isReal b → b <ᵉ a →
      (∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ a -ᶜ s <ᵉ r) →
      (∀ r, r ∈ X → r ≤ᵉ b) → False := by
    intro a b ha hb hlt happ hub
    have hd : XREAL_0.isReal (a -ᶜ b) := sub_isReal ha hb
    obtain ⟨r, hr, hlt2⟩ := happ _ hd (XREAL_1.th50 hb ha hlt)
    have e : a -ᶜ (a -ᶜ b) = b := by
      rw [XCMPLX_0.def8 a (a -ᶜ b), XCMPLX_0.def8 a b, XCMPLX_1.th139 (rc ha) (XCMPLX_0.neg_isComplex (rc hb)),
        XCMPLX_0.neg_involutive (rc hb), XCMPLX_1.th1 (rc ha) (XCMPLX_0.neg_isComplex (rc ha)) (rc hb),
        XCMPLX_0.def6 (rc ha)]
      rw [XCMPLX_0.add_comm (rc zero_isReal) (rc hb)]
      exact add_zero_c (rc hb)
    rw [e] at hlt2
    exact hlt2.2 (le_antisymm_r hb (hX r hr) hlt2.1 (hub r hr))
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hg1) (XREAL_0.real_isExtReal hg2) with h | h
  · exact key g2 g1 hg2 hg1 ⟨h, hne⟩ h4 h1
  · exact key g1 g2 hg1 hg2 ⟨h, fun he => hne he.symm⟩ h2 h3


/-- SEQ_4:7 (Th7) — a nonempty bounded-below real-membered set has a greatest lower bound,
approached from above. -/
theorem th7 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hbb : XXREAL_2.isBoundedBelow X) :
    ∃ g, XREAL_0.isReal g ∧ (∀ r, r ∈ X → g ≤ᵉ r) ∧
      ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ r <ᵉ g +ᶜ s := by
  have hg := XXREAL_2.inf_isReal hX hne hbb
  have hXe := realMembered_ext hX
  refine ⟨XXREAL_2.inf X, hg, fun r hr => XXREAL_2.th3 hXe hr, ?_⟩
  intro s hs hs0
  apply Classical.byContradiction
  intro hno
  have hgs : XREAL_0.isReal (XXREAL_2.inf X +ᶜ s) := add_isReal hg hs
  have hlb : XXREAL_2.isLowerBound X (XXREAL_2.inf X +ᶜ s) :=
    ⟨XREAL_0.real_isExtReal hgs, fun r hr =>
      le_of_not_lt hgs (hX r hr) (fun hlt => hno ⟨r, hr, hlt⟩)⟩
  have hle : XXREAL_2.inf X +ᶜ s ≤ᵉ XXREAL_2.inf X := (XXREAL_2.def4_spec hXe).2 _ hlb
  have hlt : XXREAL_2.inf X <ᵉ XXREAL_2.inf X +ᶜ s := XREAL_1.th29 hs hg hs0
  exact hlt.2 (le_antisymm_r hg hgs hlt.1 hle)

private theorem add_sub_cancel_c {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (hb : XCMPLX_0.isComplex b) : (a +ᶜ b) -ᶜ b = a := (XCMPLX_1.th26 ha hb).symm

/-- SEQ_4:8 (Th8) — the greatest-lower-bound characterization is unique. -/
theorem th8 {X g1 g2 : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X)
    (hg1 : XREAL_0.isReal g1) (hg2 : XREAL_0.isReal g2)
    (h1 : ∀ r, r ∈ X → g1 ≤ᵉ r)
    (h2 : ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ r <ᵉ g1 +ᶜ s)
    (h3 : ∀ r, r ∈ X → g2 ≤ᵉ r)
    (h4 : ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ r <ᵉ g2 +ᶜ s) :
    g1 = g2 := by
  apply Classical.byContradiction
  intro hne
  have key : ∀ a b : TarskiSet.{u}, XREAL_0.isReal a → XREAL_0.isReal b → a <ᵉ b →
      (∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ r <ᵉ a +ᶜ s) →
      (∀ r, r ∈ X → b ≤ᵉ r) → False := by
    intro a b ha hb hlt happ hlb
    have hd : XREAL_0.isReal (b -ᶜ a) := sub_isReal hb ha
    obtain ⟨r, hr, hlt2⟩ := happ _ hd (XREAL_1.th50 ha hb hlt)
    have e : a +ᶜ (b -ᶜ a) = b := by
      rw [XCMPLX_0.add_comm (rc ha) (XREAL_0.real_isComplex hd), sub_add_cancel (rc hb) (rc ha)]
    rw [e] at hlt2
    exact hlt2.2 (le_antisymm_r (hX r hr) hb hlt2.1 (hlb r hr))
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hg1) (XREAL_0.real_isExtReal hg2) with h | h
  · exact key g1 g2 hg1 hg2 ⟨h, hne⟩ h2 h3
  · exact key g2 g1 hg2 hg1 ⟨h, fun he => hne he.symm⟩ h4 h1


/-- The approximation property of `sup X`. -/
theorem sup_approx {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hba : XXREAL_2.isBoundedAbove X) :
    ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ XXREAL_2.sup X -ᶜ s <ᵉ r := by
  obtain ⟨g, hg, h1, h2⟩ := th5 hX hne hba
  have hu := XXREAL_2.sup_isReal hX hne hba
  have e : g = XXREAL_2.sup X := th6 hX hg hu h1 h2
    (fun r hr => XXREAL_2.th4 (realMembered_ext hX) hr)
    (by
      intro s hs hs0
      apply Classical.byContradiction
      intro hno
      have hgs : XREAL_0.isReal (XXREAL_2.sup X -ᶜ s) := sub_isReal hu hs
      have hub : XXREAL_2.isUpperBound X (XXREAL_2.sup X -ᶜ s) :=
        ⟨XREAL_0.real_isExtReal hgs, fun r hr =>
          le_of_not_lt (hX r hr) hgs (fun hlt => hno ⟨r, hr, hlt⟩)⟩
      have hle : XXREAL_2.sup X ≤ᵉ XXREAL_2.sup X -ᶜ s := (XXREAL_2.def3_spec (realMembered_ext hX)).2 _ hub
      have hlt : XXREAL_2.sup X -ᶜ s <ᵉ XXREAL_2.sup X := by
        have h := XREAL_1.th29 hs hgs hs0
        rwa [sub_add_cancel (rc hu) (rc hs)] at h
      exact hlt.2 (le_antisymm_r hgs hu hlt.1 hle))
  rw [← e]; exact h2

/-- The approximation property of `inf X`. -/
theorem inf_approx {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hbb : XXREAL_2.isBoundedBelow X) :
    ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s → ∃ r, r ∈ X ∧ r <ᵉ XXREAL_2.inf X +ᶜ s := by
  obtain ⟨g, hg, h1, h2⟩ := th7 hX hne hbb
  have hi := XXREAL_2.inf_isReal hX hne hbb
  have e : g = XXREAL_2.inf X := th8 hX hg hi h1 h2
    (fun r hr => XXREAL_2.th3 (realMembered_ext hX) hr)
    (by
      intro s hs hs0
      apply Classical.byContradiction
      intro hno
      have hgs : XREAL_0.isReal (XXREAL_2.inf X +ᶜ s) := add_isReal hi hs
      have hlb : XXREAL_2.isLowerBound X (XXREAL_2.inf X +ᶜ s) :=
        ⟨XREAL_0.real_isExtReal hgs, fun r hr =>
          le_of_not_lt hgs (hX r hr) (fun hlt => hno ⟨r, hr, hlt⟩)⟩
      have hle : XXREAL_2.inf X +ᶜ s ≤ᵉ XXREAL_2.inf X := (XXREAL_2.def4_spec (realMembered_ext hX)).2 _ hlb
      have hlt : XXREAL_2.inf X <ᵉ XXREAL_2.inf X +ᶜ s := XREAL_1.th29 hs hi hs0
      exact hlt.2 (le_antisymm_r hi hgs hlt.1 hle))
  rw [← e]; exact h2


/-- SEQ_4:9 (Th9) — lower_bound {r} = r and upper_bound {r} = r. -/
theorem th9 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    lowerBound (TARSKI.singleton r) = r ∧ upperBound (TARSKI.singleton r) = r :=
  ⟨XXREAL_2.th13 (XREAL_0.real_isExtReal hr), XXREAL_2.th11 (XREAL_0.real_isExtReal hr)⟩

/-- SEQ_4:10 (Th10) — lower_bound {r} = upper_bound {r}. -/
theorem th10 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    lowerBound (TARSKI.singleton r) = upperBound (TARSKI.singleton r) := by
  rw [(th9 hr).1, (th9 hr).2]

private theorem singleton_realMembered {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    MEMBERED.isRealMembered (TARSKI.singleton r) := fun _ hx => ((TARSKI.def1 _ _).mp hx) ▸ hr

/-- SEQ_4:11 (Th11) — nonempty real-bounded sets satisfy lower_bound ≤ upper_bound. -/
theorem th11 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (_hb : XXREAL_2.isRealBounded X) : lowerBound X ≤ᵉ upperBound X :=
  (XXREAL_2.th40 (realMembered_ext hX)).mp hne

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun he => h2.2 (le_antisymm_r hb hc h2.1 (he ▸ h1))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun he => h1.2 (le_antisymm_r ha hb h1.1 (he ▸ h2))⟩

/-- SEQ_4:12 (Th12) — a nonempty real-bounded set has two distinct elements iff
lower_bound < upper_bound. -/
theorem th12 {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hb : XXREAL_2.isRealBounded X) :
    (∃ r p, r ∈ X ∧ p ∈ X ∧ p ≠ r) ↔ lowerBound X <ᵉ upperBound X := by
  have hXe := realMembered_ext hX
  have hlo := XXREAL_2.inf_isReal hX hne hb.1
  have hup := XXREAL_2.sup_isReal hX hne hb.2
  constructor
  · rintro ⟨r, p, hr, hp, hne'⟩
    have hrl := XXREAL_2.th3 hXe hr
    have hpl := XXREAL_2.th3 hXe hp
    have hru := XXREAL_2.th4 hXe hr
    have hpu := XXREAL_2.th4 hXe hp
    have hrr := hX r hr
    have hpr := hX p hp
    rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hrr) (XREAL_0.real_isExtReal hpr) with h | h
    · have hlt : r <ᵉ p := ⟨h, fun he => hne' he.symm⟩
      exact lt_of_lt_of_le hlo hpr hup (lt_of_le_of_lt (a := lowerBound X) (b := r) (c := p) hlo hrr hpr hrl hlt) hpu
    · have hlt : p <ᵉ r := ⟨h, hne'⟩
      exact lt_of_lt_of_le hlo hrr hup (lt_of_le_of_lt (a := lowerBound X) (b := p) (c := r) hlo hpr hrr hpl hlt) hru
  · intro hlt
    apply Classical.byContradiction
    intro hno
    obtain ⟨r0, hr0R, hr0⟩ := MEMBERED.th9 (fun h => hne (XBOOLE_0.empty_eq h)) hX
    have hsing : X = TARSKI.singleton r0 := by
      apply eq_of_mem
      intro x
      constructor
      · intro hx
        refine (TARSKI.def1 _ _).mpr ?_
        apply Classical.byContradiction
        intro hxr
        exact hno ⟨r0, x, hr0, hx, hxr⟩
      · intro hx
        have := (TARSKI.def1 _ _).mp hx
        rw [this]; exact hr0
    rw [hsing, ← th10 hr0R] at hlt
    exact hlt.2 rfl


private theorem realSeq_cseq {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) : COMSEQ_1.isComplexSequence s :=
  (COMSEQ_1.th1 hs.1.1).mpr ⟨SEQ_1.isRealSequence_dom hs, fun _ _ => SEQ_1.isRealSequence_apply_isComplex hs⟩

private theorem fabs_apply {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.def11_apply (by rw [VALUED_1.def11_dom, SEQ_1.isRealSequence_dom hs]; exact hn)

/-- SEQ_4:13 (Th13) — the absolute value of a convergent real sequence is convergent. -/
theorem th13 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    COMSEQ_2.isConvergent (VALUED_1.fabs seq) :=
  SEQ_2.fabs_isConvergent (realSeq_cseq hs) hc

/-- SEQ_4:14 (Th14) — `lim |.seq.| = |.lim seq.|`. -/
theorem th14 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    SEQ_2.lim (VALUED_1.fabs seq) = COMPLEX1.cabs (SEQ_2.lim seq) :=
  SEQ_2.th27 (realSeq_cseq hs) hc

/-- SEQ_4:15 (Th15) — if `|.seq.|` converges to 0 then `seq` converges to 0. -/
theorem th15 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent (VALUED_1.fabs seq)) (hlim : SEQ_2.lim (VALUED_1.fabs seq) = ∅) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = ∅ := by
  have hfa := COMSEQ_1.fabs_isRealSequence (realSeq_cseq hs)
  have hneg := SEQ_1.fneg_isRealSequence hfa
  have hcneg := SEQ_2.th9 hfa hc
  have hsq : ∀ n, n ∈ NUMBERS.NAT →
      FUNCT_1.apply (VALUED_1.fneg (VALUED_1.fabs seq)) n ≤ᵉ FUNCT_1.apply seq n ∧
      FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq) n := by
    intro n hn
    have hr := SEQ_1.isRealSequence_apply_isReal (n := n) hs
    rw [show FUNCT_1.apply (VALUED_1.fneg (VALUED_1.fabs seq)) n = -ᶜ FUNCT_1.apply (VALUED_1.fabs seq) n from by
        rw [VALUED_1.fneg, VALUED_1.def5_apply (by rw [VALUED_1.def5_dom, SEQ_1.isRealSequence_dom hfa]; exact hn)]
        exact XCMPLX_1.th179 (rc (SEQ_1.isRealSequence_apply_isReal (n := n) hfa)), fabs_apply hs hn]
    exact ⟨(ABSVALUE.th4 hr).1, (ABSVALUE.th4 hr).2⟩
  have hlimneg : SEQ_2.lim (VALUED_1.fneg (VALUED_1.fabs seq)) = SEQ_2.lim (VALUED_1.fabs seq) := by
    rw [SEQ_2.th10 hfa hc, hlim, neg_zero_c]
  have heq : SEQ_2.lim (VALUED_1.fneg (VALUED_1.fabs seq)) = SEQ_2.lim (VALUED_1.fabs seq) := hlimneg
  exact ⟨SEQ_2.th19 hneg hs hfa hcneg hc hsq heq,
    (SEQ_2.th20 hneg hs hfa hcneg hc hsq heq).trans (hlimneg.trans hlim)⟩


private theorem mem_NAT_isNatural {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mp hn

private theorem subseq_isRealSequence {s t : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (ht : VALUED_0.isSubsequence s t) : SEQ_1.isRealSequence t := by
  have ht' := ht
  obtain ⟨⟨hf, hdom⟩, _⟩ := ht'
  exact FUNCT_2.functionOf_of hf hdom (XBOOLE_1.th1 (VALUED_0.lm1 ht) (SEQ_1.isRealSequence_rng hs))

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ ((NUMBERS.NAT_sub_REAL (∅ : TarskiSet.{u}) NUMBERS.zero_mem_NAT)))

private theorem subseq_data {s t : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (ht : VALUED_0.isSubsequence s t) :
    ∃ N, NAT_1.isSequence NUMBERS.NAT N ∧ VALUED_0.isIncreasing N ∧
      (∀ m, m ∈ NUMBERS.NAT → m ≤ᵉ FUNCT_1.apply N m) ∧
      (∀ m, m ∈ NUMBERS.NAT → FUNCT_1.apply t m = FUNCT_1.apply s (FUNCT_1.apply N m)) ∧
      (∀ m, m ∈ NUMBERS.NAT → FUNCT_1.apply N m ∈ NUMBERS.NAT) := by
  obtain ⟨_, N, hN, hinc, rfl⟩ := ht
  have hdomN : RELAT_1.dom N = NUMBERS.NAT :=
    FUNCT_2.functionOf_dom_eq hN (fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ NUMBERS.zero_mem_NAT))
  refine ⟨N, hN, hinc, fun m hm => SEQM_3.th14 hN hinc hm, fun m hm => ?_, fun m hm => ?_⟩
  · exact FUNCT_2.th15 hN (SEQ_1.isRealSequence_isFunction hs) (fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ NUMBERS.zero_mem_NAT)) hm
  · exact FUNCT_2.functionOf_rng_sub hN _
      (RELAT_1.pair_mem_rng (FUNCT_1.apply_spec (hdomN ▸ hm)))

/-- SEQ_4:16 (Th16) — a subsequence of a convergent real sequence is convergent. -/
theorem th16 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hsub : VALUED_0.isSubsequence seq seq1) (hc : COMSEQ_2.isConvergent seq) :
    COMSEQ_2.isConvergent seq1 := by
  obtain ⟨g, hg, hconv⟩ := (SEQ_2.def6 hs).mp hc
  obtain ⟨N, _, _, hge, happ, hmem⟩ := subseq_data hs hsub
  refine (SEQ_2.def6 hs1).mpr ⟨g, hg, fun p hp hpos => ?_⟩
  obtain ⟨n, hn, hnm⟩ := hconv p hp hpos
  refine ⟨n, hn, fun m hm hle => ?_⟩
  rw [happ m hm]
  exact hnm _ (hmem m hm) (le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal (hmem m hm)) hle (hge m hm))

/-- SEQ_4:17 (Th17) — a subsequence of a convergent real sequence has the same limit. -/
theorem th17 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hsub : VALUED_0.isSubsequence seq seq1) (hc : COMSEQ_2.isConvergent seq) :
    SEQ_2.lim seq1 = SEQ_2.lim seq := by
  obtain ⟨N, _, _, hge, happ, hmem⟩ := subseq_data hs hsub
  have hc1 := th16 hs hs1 hsub hc
  have hlim := SEQ_2.lim_isReal hs hc
  symm
  refine (SEQ_2.def7 hs1 hc1 hlim).mpr fun p hp hpos => ?_
  obtain ⟨n, hn, hnm⟩ := ((SEQ_2.def7 hs hc hlim).mp rfl) p hp hpos
  refine ⟨n, hn, fun m hm hle => ?_⟩
  rw [happ m hm]
  exact hnm _ (hmem m hm) (le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal (hmem m hm)) hle (hge m hm))


private theorem le_total_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb)

/-- SEQ_4:18 (Th18) — a real sequence eventually equal to a convergent one is convergent. -/
theorem th18 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hc : COMSEQ_2.isConvergent seq)
    (hev : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → k ≤ᵉ n →
      FUNCT_1.apply seq1 n = FUNCT_1.apply seq n) :
    COMSEQ_2.isConvergent seq1 := by
  obtain ⟨g, hg, hconv⟩ := (SEQ_2.def6 hs).mp hc
  obtain ⟨k, hk, hkeq⟩ := hev
  refine (SEQ_2.def6 hs1).mpr ⟨g, hg, fun p hp hpos => ?_⟩
  obtain ⟨n1, hn1, hnm⟩ := hconv p hp hpos
  rcases le_total_r (nat_isReal hn1) (nat_isReal hk) with h | h
  · refine ⟨k, hk, fun m hm hle => ?_⟩
    rw [hkeq m hm hle]
    exact hnm m hm (le_trans_r (nat_isReal hn1) (nat_isReal hk) (nat_isReal hm) h hle)
  · refine ⟨n1, hn1, fun m hm hle => ?_⟩
    rw [hkeq m hm (le_trans_r (nat_isReal hk) (nat_isReal hn1) (nat_isReal hm) h hle)]
    exact hnm m hm hle

/-- SEQ_4 (unlabeled, after Th18) — eventually equal convergent real sequences have the same limit. -/
theorem th18b {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hc : COMSEQ_2.isConvergent seq)
    (hev : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → k ≤ᵉ n →
      FUNCT_1.apply seq1 n = FUNCT_1.apply seq n) :
    SEQ_2.lim seq = SEQ_2.lim seq1 := by
  obtain ⟨k, hk, hkeq⟩ := hev
  have hc1 := th18 hs hs1 hc ⟨k, hk, hkeq⟩
  have hlim := SEQ_2.lim_isReal hs hc
  refine (SEQ_2.def7 hs1 hc1 hlim).mpr fun p hp hpos => ?_
  obtain ⟨n1, hn1, hnm⟩ := ((SEQ_2.def7 hs hc hlim).mp rfl) p hp hpos
  rcases le_total_r (nat_isReal hn1) (nat_isReal hk) with h | h
  · refine ⟨k, hk, fun m hm hle => ?_⟩
    rw [hkeq m hm hle]
    exact hnm m hm (le_trans_r (nat_isReal hn1) (nat_isReal hk) (nat_isReal hm) h hle)
  · refine ⟨n1, hn1, fun m hm hle => ?_⟩
    rw [hkeq m hm (le_trans_r (nat_isReal hk) (nat_isReal hn1) (nat_isReal hm) h hle)]
    exact hnm m hm hle

private theorem shift_isRealSequence {s k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hk : k ∈ NUMBERS.NAT) : SEQ_1.isRealSequence (NAT_1.shift s k) :=
  NAT_1.shift_isSequence REAL_nonempty hs (mem_NAT_isNatural hk)

private theorem shift_subseq {s k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hk : k ∈ NUMBERS.NAT) : VALUED_0.isSubsequence s (NAT_1.shift s k) :=
  VALUED_0.shift_isSubsequence REAL_nonempty hs (mem_NAT_isNatural hk)

/-- SEQ_4 (unlabeled, after the shift registration) — `lim (seq ^\ k) = lim seq`. -/
theorem shift_lim {seq k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT)
    (hc : COMSEQ_2.isConvergent seq) : SEQ_2.lim (NAT_1.shift seq k) = SEQ_2.lim seq :=
  th17 hs (shift_isRealSequence hs hk) (shift_subseq hs hk) hc

private theorem add_mem_NAT' {n k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hk : k ∈ NUMBERS.NAT) :
    n +ᶜ k ∈ NUMBERS.NAT :=
  nat_mem_NAT (NAT_1.add_mem_NAT (mem_NAT_isNatural hn) (mem_NAT_isNatural hk))

private theorem le_add_right_nat {n k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hk : k ∈ NUMBERS.NAT) :
    n ≤ᵉ n +ᶜ k := by
  have h := XREAL_1.th7 (nat_isReal hn) (nat_isReal hn) zero_isReal (nat_isReal hk)
    (le_refl_r (nat_isReal hn)) (NAT_1.nat_nonneg (mem_NAT_isNatural hk))
  rwa [add_zero_c (rc (nat_isReal hn))] at h

/-- Core of Th21: convergence of a shift yields convergence of the sequence. -/
private theorem shift_conv_rev {seq k g : TarskiSet.{u}} (_hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT)
    (_hg : XREAL_0.isReal g)
    (hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (NAT_1.shift seq k) m -ᶜ g) <ᵉ p) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g) <ᵉ p := by
  intro p hp hpos
  obtain ⟨n1, hn1, hnm⟩ := hconv p hp hpos
  refine ⟨n1 +ᶜ k, add_mem_NAT' hn1 hk, fun m hm hle => ?_⟩
  obtain ⟨l, hl, hml⟩ := NAT_1.th10 (mem_NAT_isNatural (add_mem_NAT' hn1 hk)) (mem_NAT_isNatural hm) hle
  have hlm : l ∈ NUMBERS.NAT := nat_mem_NAT hl
  have hm1 : n1 +ᶜ l ∈ NUMBERS.NAT := add_mem_NAT' hn1 hlm
  have hn1m1 : n1 ≤ᵉ n1 +ᶜ l := le_add_right_nat hn1 hlm
  have h := hnm (n1 +ᶜ l) hm1 hn1m1
  rw [NAT_1.def3 seq k (mem_NAT_isNatural hm1)] at h
  have hback : (n1 +ᶜ l) +ᶜ k = m := by
    rw [hml, ← XCMPLX_1.th1 (rc (nat_isReal hn1)) (rc (nat_isReal hk)) (rc (nat_isReal hlm)),
      XCMPLX_0.add_comm (rc (nat_isReal hk)) (rc (nat_isReal hlm)),
      XCMPLX_1.th1 (rc (nat_isReal hn1)) (rc (nat_isReal hlm)) (rc (nat_isReal hk))]
  rwa [hback] at h

/-- SEQ_4:21 (Th21) — if `seq ^\ k` is convergent then `seq` is convergent. -/
theorem th21 {seq k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT)
    (hc : COMSEQ_2.isConvergent (NAT_1.shift seq k)) : COMSEQ_2.isConvergent seq := by
  obtain ⟨g, hg, hconv⟩ := (SEQ_2.def6 (shift_isRealSequence hs hk)).mp hc
  exact (SEQ_2.def6 hs).mpr ⟨g, hg, shift_conv_rev hs hk hg hconv⟩

/-- SEQ_4 (unlabeled, after Th21) — if `seq ^\ k` is convergent then `lim seq = lim (seq ^\ k)`. -/
theorem th21b {seq k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT)
    (hc : COMSEQ_2.isConvergent (NAT_1.shift seq k)) :
    SEQ_2.lim seq = SEQ_2.lim (NAT_1.shift seq k) := by
  have hsh := shift_isRealSequence hs hk
  have hlim := SEQ_2.lim_isReal hsh hc
  have hcs := th21 hs hk hc
  symm
  refine (SEQ_2.def7 hs hcs hlim).mpr (shift_conv_rev hs hk hlim (((SEQ_2.def7 hsh hc hlim).mp rfl)))


private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  have h := XCMPLX_1.th8 ha (rc zero_isReal) (rc zero_isReal)
  rw [add_zero_c (rc zero_isReal), XCMPLX_0.mul_comm ha (rc zero_isReal)] at h
  have hc := XCMPLX_0.mul_isComplex (rc zero_isReal) ha
  have hsub : ((∅ : TarskiSet.{u}) *ᶜ a +ᶜ (∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) =
      ((∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) := by rw [← h]
  rw [← XCMPLX_1.th26 hc hc, XCMPLX_0.def8, XCMPLX_0.def6 hc] at hsub
  exact hsub

private theorem zero_div_c {a : TarskiSet.{u}} (_ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) /ᶜ a = ∅ :=
  (XCMPLX_0.def9 _ _).trans (zero_mul_c (XCMPLX_0.inv_isComplex _ha))

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  RELAT_1.pair_mem_rng (FUNCT_1.apply_spec hx)

private theorem zero_lt_abs {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) (h : x ≠ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs x :=
  (COMPLEX1.th47 (rc hx)).mp h

private theorem two_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one :=
  lt_of_lt_of_le zero_isReal one_isReal (add_isReal one_isReal one_isReal) zero_lt_one
    (le_add_right_nat (nat_mem_NAT one_isNatural) (nat_mem_NAT one_isNatural))

/-- SEQ_4:23 (Th23) — a convergent real sequence with nonzero limit has a nonzero shift. -/
theorem th23 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq ≠ ∅) :
    ∃ k, k ∈ NUMBERS.NAT ∧ SEQ_1.isNonZero (NAT_1.shift seq k) := by
  obtain ⟨n1, hn1, hnm⟩ := SEQ_2.th16 hs hc hlim
  refine ⟨n1, hn1, (SEQ_1.th5 (shift_isRealSequence hs hn1)).mpr fun n hn h0 => ?_⟩
  have hnk : n +ᶜ n1 ∈ NUMBERS.NAT := add_mem_NAT' hn hn1
  have hle : n1 ≤ᵉ n +ᶜ n1 := by
    have h := XREAL_1.th7 zero_isReal (nat_isReal hn) (nat_isReal hn1) (nat_isReal hn1)
      (NAT_1.nat_nonneg (mem_NAT_isNatural hn)) (le_refl_r (nat_isReal hn1))
    rw [XCMPLX_0.add_comm (rc zero_isReal) (rc (nat_isReal hn1)), add_zero_c (rc (nat_isReal hn1))] at h
    exact h
  have hlt := hnm (n +ᶜ n1) hnk hle
  have h0' : FUNCT_1.apply seq (n +ᶜ n1) = ∅ := (NAT_1.def3 seq n1 (mem_NAT_isNatural hn)).symm.trans h0
  rw [h0', COMPLEX1.th44] at hlt
  have hhalf : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (SEQ_2.lim seq) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
    have := XREAL_1.th74 zero_isReal (abs_isReal _) (add_isReal one_isReal one_isReal) two_pos
      (zero_lt_abs (SEQ_2.lim_isReal hs hc) hlim)
    rwa [zero_div_c (rc (add_isReal one_isReal one_isReal))] at this
  have h0le : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs (SEQ_2.lim seq) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := hhalf.1
  have hle0 : COMPLEX1.cabs (SEQ_2.lim seq) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) ≤ᵉ ∅ := hlt.1
  exact hhalf.2 (le_antisymm_r zero_isReal (XREAL_0.div_isReal (abs_isReal _) (add_isReal one_isReal one_isReal)) h0le hle0)


/-- SEQ_4 (unlabeled, after Th23) — a convergent real sequence with nonzero limit has a nonzero subsequence. -/
theorem th23b {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq ≠ ∅) :
    ∃ seq1, SEQ_1.isRealSequence seq1 ∧ VALUED_0.isSubsequence seq seq1 ∧ SEQ_1.isNonZero seq1 := by
  obtain ⟨k, hk, hnz⟩ := th23 hs hc hlim
  exact ⟨NAT_1.shift seq k, shift_isRealSequence hs hk, shift_subseq hs hk, hnz⟩

private theorem NAT_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem constSeq_isRealSequence {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    SEQ_1.isRealSequence (FUNCOP_1.mapsTo NUMBERS.NAT r) := by
  refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT r) (FUNCOP_1.mapsTo_dom _ _) ?_
  intro y hy
  rw [(TARSKI.def1 _ y).mp ((FUNCOP_1.th13 NUMBERS.NAT r).2 y hy)]
  exact hr

private theorem constSeq_apply {r n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (FUNCOP_1.mapsTo NUMBERS.NAT r) n = r :=
  FUNCOP_1.th7 hn

private theorem constSeq_isConstant (r : TarskiSet.{u}) : FUNCT_1.isConstant (FUNCOP_1.mapsTo NUMBERS.NAT r) := by
  intro x y hx hy
  rw [FUNCOP_1.mapsTo_dom] at hx hy
  rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]

/-- SEQ_4:25 (Th25) — a constant real sequence has limit equal to any value in its range. -/
theorem th25 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hconst : FUNCT_1.isConstant seq)
    (hr : r ∈ RELAT_1.rng seq ∨ ∃ n, n ∈ NUMBERS.NAT ∧ FUNCT_1.apply seq n = r) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = r := by
  have hval : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = r := by
    intro n hn
    have hmem : FUNCT_1.apply seq n ∈ RELAT_1.rng seq :=
      apply_mem_rng (SEQ_1.isRealSequence_dom hs ▸ hn)
    rcases hr with hrr | ⟨n0, hn0, hn0r⟩
    · obtain ⟨y, _, hrng⟩ := (FUNCT_2.th111 (X := NUMBERS.NAT) (Y := NUMBERS.REAL) (f := seq) NAT_ne_empty REAL_nonempty hs).mp hconst
      have h1 := (TARSKI.def1 _ _).mp (hrng ▸ hmem)
      have h2 := (TARSKI.def1 _ _).mp (hrng ▸ hrr)
      exact h1.trans h2.symm
    · have hmem0 : FUNCT_1.apply seq n0 ∈ RELAT_1.rng seq :=
        apply_mem_rng (SEQ_1.isRealSequence_dom hs ▸ hn0)
      exact (hconst n n0 (SEQ_1.isRealSequence_dom hs ▸ hn) (SEQ_1.isRealSequence_dom hs ▸ hn0)).trans hn0r
  have hrr : XREAL_0.isReal r := by
    have := hval ∅ NUMBERS.zero_mem_NAT
    exact this ▸ SEQ_1.isRealSequence_apply_isReal (n := ∅) hs
  have hc : COMSEQ_2.isConvergent seq := (SEQ_2.def6 hs).mpr ⟨r, hrr, fun p hp hpos =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [hval m hm, sub_self_c (rc hrr), COMPLEX1.th44]
      exact hpos⟩⟩
  refine ⟨hc, ?_⟩
  symm
  refine (SEQ_2.def7 hs hc hrr).mpr fun p hp hpos =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [hval m hm, sub_self_c (rc hrr), COMPLEX1.th44]
      exact hpos⟩

/-- SEQ_4 (unlabeled, after Th25) — a constant real sequence has limit equal to each term. -/
theorem const_lim {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hconst : FUNCT_1.isConstant seq)
    (hn : n ∈ NUMBERS.NAT) : SEQ_2.lim seq = FUNCT_1.apply seq n :=
  (th25 hs hconst (Or.inr ⟨n, hn, rfl⟩)).2

/-- SEQ_4 (unlabeled, after Th25) — inverses of nonzero subsequences of a convergent sequence with nonzero limit. -/
theorem th27b {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq ≠ ∅) (hs1 : SEQ_1.isRealSequence seq1)
    (hsub : VALUED_0.isSubsequence seq seq1) (hnz : SEQ_1.isNonZero seq1) :
    SEQ_2.lim (VALUED_1.finv seq1) = (SEQ_2.lim seq)⁻¹ᶜ := by
  have hc1 := th16 hs hs1 hsub hc
  have hl1 := th17 hs hs1 hsub hc
  have hlim1 : SEQ_2.lim seq1 ≠ ∅ := hl1 ▸ hlim
  rw [SEQ_2.th22 hs1 hc1 hlim1 hnz, hl1]


private theorem abs_of_nonneg {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) (h : (∅ : TarskiSet.{u}) ≤ᵉ x) :
    COMPLEX1.cabs x = x := by
  rw [ABSVALUE.def1 hx, ite_eq_left h]

private theorem inv_pos_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (h : (∅ : TarskiSet.{u}) <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ a⁻¹ᶜ :=
  XREAL_0.inv_positive ha h

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ ∅ = a := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_c ha]

private theorem add_le_add_right_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h : a ≤ᵉ b) : a +ᶜ c ≤ᵉ b +ᶜ c :=
  (XREAL_1.th6 ha hb hc).mp h

private theorem one_div_eq_inv {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one /ᶜ a = a⁻¹ᶜ := XCMPLX_1.lm4 ha

/-- For `0 ≤ r` and `0 < p`, eventually `0 < m+r` and `1/(m+r) < p`. -/
private theorem recip_eventually {r p : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hp : XREAL_0.isReal p) (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) :
    ∃ k1, k1 ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → k1 ≤ᵉ m →
      (∅ : TarskiSet.{u}) <ᵉ m +ᶜ r ∧ FUNCT_3.one /ᶜ (m +ᶜ r) <ᵉ p := by
  obtain ⟨k1, hk1, hpk⟩ := th3 (XREAL_0.inv_isReal hp)
  have hk1r : XREAL_0.isReal k1 := nat_isReal hk1
  have hinvp : XREAL_0.isReal p⁻¹ᶜ := XREAL_0.inv_isReal hp
  have hpinv : (∅ : TarskiSet.{u}) <ᵉ p⁻¹ᶜ := inv_pos_r hp hp0
  have hsum0 : p⁻¹ᶜ <ᵉ k1 +ᶜ r := by
    have h := XREAL_1.th8 hinvp hk1r zero_isReal hr hpk hr0
    rwa [add_zero_c (rc hinvp)] at h
  have hk1rpos : (∅ : TarskiSet.{u}) <ᵉ k1 +ᶜ r :=
    lt_of_lt_of_le zero_isReal hinvp (add_isReal hk1r hr) hpinv hsum0.1
  have hsmall : FUNCT_3.one /ᶜ (k1 +ᶜ r) <ᵉ p := by
    have h := XREAL_1.th76 hinvp (add_isReal hk1r hr) one_isReal zero_lt_one hpinv hsum0
    have hpinv_inv : (FUNCT_3.one /ᶜ p⁻¹ᶜ) = p := by
      rw [one_div_eq_inv (rc hinvp), XCMPLX_0.inv_involutive (rc hp)]
    rw [hpinv_inv] at h
    exact h
  refine ⟨k1, hk1, fun m hm hle => ?_⟩
  have hmr : XREAL_0.isReal (m +ᶜ r) := add_isReal (nat_isReal hm) hr
  have hkm : k1 +ᶜ r ≤ᵉ m +ᶜ r := add_le_add_right_r hk1r (nat_isReal hm) hr hle
  have hmpos : (∅ : TarskiSet.{u}) <ᵉ m +ᶜ r := lt_of_lt_of_le zero_isReal (add_isReal hk1r hr) hmr hk1rpos hkm
  have hleinv : FUNCT_3.one /ᶜ (m +ᶜ r) ≤ᵉ FUNCT_3.one /ᶜ (k1 +ᶜ r) :=
    XREAL_1.th118 (add_isReal hk1r hr) hmr one_isReal hk1rpos (zero_lt_one.1) hkm
  exact ⟨hmpos, lt_of_le_of_lt (XREAL_0.div_isReal one_isReal hmr) (XREAL_0.div_isReal one_isReal (add_isReal hk1r hr)) hp hleinv hsmall⟩


private theorem recip_abs {r m : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hm : m ∈ NUMBERS.NAT)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ m +ᶜ r) :
    COMPLEX1.cabs (FUNCT_3.one /ᶜ (m +ᶜ r) -ᶜ ∅) = FUNCT_3.one /ᶜ (m +ᶜ r) := by
  rw [sub_zero_c (rc (XREAL_0.div_isReal one_isReal (add_isReal (nat_isReal hm) hr)))]
  refine abs_of_nonneg (XREAL_0.div_isReal one_isReal (add_isReal (nat_isReal hm) hr)) ?_
  rw [one_div_eq_inv (rc (add_isReal (nat_isReal hm) hr))]
  exact (inv_pos_r (add_isReal (nat_isReal hm) hr) hpos).1

/-- SEQ_4:28 (Th28) — if `0 ≤ r` and `seq.n = 1/(n+r)`, then `seq` is convergent. -/
theorem th28 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n +ᶜ r)) :
    COMSEQ_2.isConvergent seq := by
  refine (SEQ_2.def6 hs).mpr ⟨∅, zero_isReal, fun p hp hp0 => ?_⟩
  obtain ⟨k1, hk1, hbd⟩ := recip_eventually hr hr0 hp hp0
  refine ⟨k1, hk1, fun m hm hle => ?_⟩
  obtain ⟨hpos, hlt⟩ := hbd m hm hle
  rw [hseq m hm, recip_abs hr hm hpos]
  exact hlt

/-- SEQ_4:29 (Th29) — if `0 ≤ r` and `seq.n = 1/(n+r)`, then `lim seq = 0`. -/
theorem th29 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n +ᶜ r)) :
    SEQ_2.lim seq = ∅ := by
  have hc := th28 hs hr hr0 hseq
  symm
  refine (SEQ_2.def7 hs hc zero_isReal).mpr fun p hp hp0 => ?_
  obtain ⟨k1, hk1, hbd⟩ := recip_eventually hr hr0 hp hp0
  refine ⟨k1, hk1, fun m hm hle => ?_⟩
  obtain ⟨hpos, hlt⟩ := hbd m hm hle
  rw [hseq m hm, recip_abs hr hm hpos]
  exact hlt

/-- SEQ_4 (unlabeled, after Th29) — `seq.n = 1/(n+1)` converges to 0. -/
theorem th29b {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = ∅ :=
  ⟨th28 hs one_isReal zero_lt_one.1 hseq, th29 hs one_isReal zero_lt_one.1 hseq⟩

private theorem seq_eq_of_apply {s1 s2 : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1) (h2 : SEQ_1.isRealSequence s2)
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s2 n) : s1 = s2 :=
  FUNCT_2.th63 h1 h2 h



private theorem mul_zero_right_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_comm ha (rc zero_isReal), zero_mul_c ha]

/-- SEQ_4 (unlabeled, after Th29) — if `0 ≤ r` and `seq.n = g/(n+r)`, then `seq` converges to 0. -/
theorem th30b {seq r g : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hg : XREAL_0.isReal g) (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = g /ᶜ (n +ᶜ r)) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = ∅ := by
  obtain ⟨seq1, hs1, happ⟩ := SEQ_1.sch_ExRealSeq (fun n => FUNCT_3.one /ᶜ (n +ᶜ r)) (fun n hn =>
    XREAL_0.div_isReal one_isReal (add_isReal (nat_isReal hn) hr))
  have hsm := SEQ_1.smul_isRealSequence hg hs1
  have heq : VALUED_1.smul g seq1 = seq := seq_eq_of_apply hsm hs (fun n hn => by
    rw [VALUED_1.def5_apply (by rw [VALUED_1.def5_dom, SEQ_1.isRealSequence_dom hs1]; exact hn), happ n hn,
      XCMPLX_1.lm14 (rc hg) (rc (add_isReal (nat_isReal hn) hr)), hseq n hn])
  have hc1 := th28 hs1 hr hr0 happ
  have hl1 := th29 hs1 hr hr0 happ
  rw [← heq]
  refine ⟨SEQ_2.th7 hg hs1 hc1, ?_⟩
  rw [SEQ_2.th8 hg hs1 hc1, hl1, mul_zero_right_c (rc hg)]

private theorem one_le_of_pos_nat {k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT) (hpos : (∅ : TarskiSet.{u}) <ᵉ k) :
    FUNCT_3.one ≤ᵉ k := by
  rcases NAT_1.th6 (mem_NAT_isNatural hk) with rfl | ⟨j, hj, rfl⟩
  · exact (hpos.2 rfl).elim
  · exact XREAL_1.th31 (nat_isReal (nat_mem_NAT hj)) one_isReal (NAT_1.th2 hj)

private theorem sq_ge {k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT) (hpos : (∅ : TarskiSet.{u}) <ᵉ k) :
    k ≤ᵉ k *ᶜ k :=
  XREAL_1.th151 (nat_isReal hk) (nat_isReal hk) (NAT_1.nat_nonneg (mem_NAT_isNatural hk))
    (one_le_of_pos_nat hk hpos)


private theorem mul_isReal_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a *ᶜ b) := XREAL_0.mul_isReal ha hb

/-- For `0 ≤ r` and `0 < p`, eventually `0 < m*m+r` and `1/(m*m+r) < p`. -/
private theorem recip_sq_eventually {r p : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hp : XREAL_0.isReal p) (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) :
    ∃ k1, k1 ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → k1 ≤ᵉ m →
      (∅ : TarskiSet.{u}) <ᵉ m *ᶜ m +ᶜ r ∧ FUNCT_3.one /ᶜ (m *ᶜ m +ᶜ r) <ᵉ p := by
  obtain ⟨k1, hk1, hbd⟩ := recip_eventually hr hr0 hp hp0
  have hk1r : XREAL_0.isReal k1 := nat_isReal hk1
  let k2 := k1 +ᶜ FUNCT_3.one
  have hk2 : k2 ∈ NUMBERS.NAT := add_mem_NAT' hk1 (nat_mem_NAT one_isNatural)
  have hk2r : XREAL_0.isReal k2 := nat_isReal hk2
  have hk1k2 : k1 ≤ᵉ k2 := le_add_right_nat hk1 (nat_mem_NAT one_isNatural)
  have hk2pos : (∅ : TarskiSet.{u}) <ᵉ k2 :=
    lt_of_lt_of_le zero_isReal one_isReal hk2r zero_lt_one
      (by
        have h := XREAL_1.th7 zero_isReal (nat_isReal hk1) one_isReal one_isReal
          (NAT_1.nat_nonneg (mem_NAT_isNatural hk1)) (le_refl_r one_isReal)
        rw [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_c (rc one_isReal)] at h
        exact h)
  have hk2sq : k2 ≤ᵉ k2 *ᶜ k2 := sq_ge hk2 hk2pos
  have hk2sq_r : k2 +ᶜ r ≤ᵉ k2 *ᶜ k2 +ᶜ r := add_le_add_right_r hk2r (mul_isReal_r hk2r hk2r) hr hk2sq
  refine ⟨k2, hk2, fun m hm hle => ?_⟩
  have hmr : XREAL_0.isReal m := nat_isReal hm
  have hsqle : k2 *ᶜ k2 ≤ᵉ m *ᶜ m :=
    XREAL_1.th66 hk2r hmr hk2r hmr (NAT_1.nat_nonneg (mem_NAT_isNatural hk2)) hle
      (NAT_1.nat_nonneg (mem_NAT_isNatural hk2)) hle
  have hden : k2 +ᶜ r ≤ᵉ m *ᶜ m +ᶜ r :=
    le_trans_r (add_isReal hk2r hr) (add_isReal (mul_isReal_r hk2r hk2r) hr)
      (add_isReal (mul_isReal_r hmr hmr) hr) hk2sq_r
      (add_le_add_right_r (mul_isReal_r hk2r hk2r) (mul_isReal_r hmr hmr) hr hsqle)
  obtain ⟨hkpos, hsmall⟩ := hbd k2 hk2 hk1k2
  have hdenpos : (∅ : TarskiSet.{u}) <ᵉ m *ᶜ m +ᶜ r :=
    lt_of_lt_of_le zero_isReal (add_isReal hk2r hr) (add_isReal (mul_isReal_r hmr hmr) hr) hkpos hden
  have hleinv : FUNCT_3.one /ᶜ (m *ᶜ m +ᶜ r) ≤ᵉ FUNCT_3.one /ᶜ (k2 +ᶜ r) :=
    XREAL_1.th118 (add_isReal hk2r hr) (add_isReal (mul_isReal_r hmr hmr) hr) one_isReal hkpos zero_lt_one.1 hden
  exact ⟨hdenpos, lt_of_le_of_lt (XREAL_0.div_isReal one_isReal (add_isReal (mul_isReal_r hmr hmr) hr)) (XREAL_0.div_isReal one_isReal (add_isReal hk2r hr)) hp hleinv hsmall⟩



private theorem recip_sq_abs {r m : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hm : m ∈ NUMBERS.NAT)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ m *ᶜ m +ᶜ r) :
    COMPLEX1.cabs (FUNCT_3.one /ᶜ (m *ᶜ m +ᶜ r) -ᶜ ∅) = FUNCT_3.one /ᶜ (m *ᶜ m +ᶜ r) := by
  have hd : XREAL_0.isReal (m *ᶜ m +ᶜ r) := add_isReal (mul_isReal_r (nat_isReal hm) (nat_isReal hm)) hr
  rw [sub_zero_c (rc (XREAL_0.div_isReal one_isReal hd))]
  refine abs_of_nonneg (XREAL_0.div_isReal one_isReal hd) ?_
  rw [one_div_eq_inv (rc hd)]
  exact (inv_pos_r hd hpos).1

/-- SEQ_4:32 (Th32) — if `0 ≤ r` and `seq.n = 1/(n*n+r)`, then `seq` is convergent. -/
theorem th32 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n *ᶜ n +ᶜ r)) :
    COMSEQ_2.isConvergent seq := by
  refine (SEQ_2.def6 hs).mpr ⟨∅, zero_isReal, fun p hp hp0 => ?_⟩
  obtain ⟨k1, hk1, hbd⟩ := recip_sq_eventually hr hr0 hp hp0
  refine ⟨k1, hk1, fun m hm hle => ?_⟩
  obtain ⟨hpos, hlt⟩ := hbd m hm hle
  rw [hseq m hm, recip_sq_abs hr hm hpos]
  exact hlt

/-- SEQ_4:33 (Th33) — if `0 ≤ r` and `seq.n = 1/(n*n+r)`, then `lim seq = 0`. -/
theorem th33 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n *ᶜ n +ᶜ r)) :
    SEQ_2.lim seq = ∅ := by
  have hc := th32 hs hr hr0 hseq
  symm
  refine (SEQ_2.def7 hs hc zero_isReal).mpr fun p hp hp0 => ?_
  obtain ⟨k1, hk1, hbd⟩ := recip_sq_eventually hr hr0 hp hp0
  refine ⟨k1, hk1, fun m hm hle => ?_⟩
  obtain ⟨hpos, hlt⟩ := hbd m hm hle
  rw [hseq m hm, recip_sq_abs hr hm hpos]
  exact hlt

/-- SEQ_4 (unlabeled, after Th33) — `seq.n = 1/(n*n+1)` converges to 0. -/
theorem th33b {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_3.one /ᶜ (n *ᶜ n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = ∅ :=
  ⟨th32 hs one_isReal zero_lt_one.1 hseq, th33 hs one_isReal zero_lt_one.1 hseq⟩

/-- SEQ_4 (unlabeled, after Th33) — if `0 ≤ r` and `seq.n = g/(n*n+r)`, then `seq` converges to 0. -/
theorem th34b {seq r g : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r)
    (hg : XREAL_0.isReal g) (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hseq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = g /ᶜ (n *ᶜ n +ᶜ r)) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = ∅ := by
  obtain ⟨seq1, hs1, happ⟩ := SEQ_1.sch_ExRealSeq (fun n => FUNCT_3.one /ᶜ (n *ᶜ n +ᶜ r)) (fun n hn =>
    XREAL_0.div_isReal one_isReal (add_isReal (mul_isReal_r (nat_isReal hn) (nat_isReal hn)) hr))
  have hsm := SEQ_1.smul_isRealSequence hg hs1
  have heq : VALUED_1.smul g seq1 = seq := seq_eq_of_apply hsm hs (fun n hn => by
    rw [VALUED_1.def5_apply (by rw [VALUED_1.def5_dom, SEQ_1.isRealSequence_dom hs1]; exact hn), happ n hn,
      XCMPLX_1.lm14 (rc hg) (rc (add_isReal (mul_isReal_r (nat_isReal hn) (nat_isReal hn)) hr)), hseq n hn])
  have hc1 := th32 hs1 hr hr0 happ
  have hl1 := th33 hs1 hr hr0 happ
  rw [← heq]
  refine ⟨SEQ_2.th7 hg hs1 hc1, ?_⟩
  rw [SEQ_2.th8 hg hs1 hc1, hl1, mul_zero_right_c (rc hg)]


/-- The set of values of a real sequence. -/
noncomputable def rangeSet (seq : TarskiSet.{u}) : TarskiSet.{u} := RELAT_1.rng seq

private theorem rangeSet_realMembered {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    MEMBERED.isRealMembered (rangeSet seq) :=
  fun x hx => SEQ_1.isRealSequence_rng hs x hx

private theorem rangeSet_nonempty {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    rangeSet seq ≠ ∅ := by
  intro h
  have hm := apply_mem_rng (f := seq) (SEQ_1.isRealSequence_dom hs ▸ NUMBERS.zero_mem_NAT)
  have hm' : FUNCT_1.apply seq ∅ ∈ rangeSet seq := hm
  rw [h] at hm'
  exact (XBOOLE_0.empty_iff _).mp hm'

private theorem mem_rangeSet {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply seq n ∈ rangeSet seq :=
  apply_mem_rng (SEQ_1.isRealSequence_dom hs ▸ hn)

private theorem rangeSet_mem {seq x : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hx : x ∈ rangeSet seq) :
    ∃ n, n ∈ NUMBERS.NAT ∧ FUNCT_1.apply seq n = x := by
  obtain ⟨n, hpair⟩ := (RELAT_1.rng_iff seq x).mp hx
  have hn : n ∈ RELAT_1.dom seq := RELAT_1.pair_mem_dom hpair
  refine ⟨n, SEQ_1.isRealSequence_dom hs ▸ hn, ?_⟩
  exact (FUNCT_1.apply_of_mem (SEQ_1.isRealSequence_isFunction hs).2 hpair)


private theorem add_neg_cancel_r {b c : TarskiSet.{u}} (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (b +ᶜ c) +ᶜ (-ᶜ c) = b := by
  rw [← XCMPLX_0.def8]
  exact (XCMPLX_1.th26 hb hc).symm

private theorem lt_sub_of_lt_add {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h : a <ᵉ b +ᶜ c) : a -ᶜ c <ᵉ b := by
  have hnc : XREAL_0.isReal (-ᶜ c) := XREAL_0.neg_isReal hc
  have h' := XREAL_1.th8 ha (add_isReal hb hc) hnc hnc h (le_refl_r hnc)
  rwa [← XCMPLX_0.def8, add_neg_cancel_r (rc hb) (rc hc)] at h'

private theorem sub_lt_of_add_lt {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h : a +ᶜ b <ᵉ c) : a <ᵉ c -ᶜ b := by
  have hnb : XREAL_0.isReal (-ᶜ b) := XREAL_0.neg_isReal hb
  have h' := XREAL_1.th8 (add_isReal ha hb) hc hnb hnb h (le_refl_r hnb)
  have e : (a +ᶜ b) +ᶜ (-ᶜ b) = a := add_neg_cancel_r (rc ha) (rc hb)
  rw [e, ← XCMPLX_0.def8] at h'
  exact h'

private theorem neg_lt_neg {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : (-ᶜ b) <ᵉ (-ᶜ a) := by
  refine ⟨(XREAL_1.th24 ha hb).mp h.1, fun he => h.2 ?_⟩
  exact XCMPLX_1.th133 (rc ha) (rc hb) he.symm

private theorem lt_of_neg_lt_neg {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (-ᶜ b) <ᵉ (-ᶜ a)) : a <ᵉ b := by
  have := neg_lt_neg (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) h
  rwa [XCMPLX_0.neg_involutive (rc hb), XCMPLX_0.neg_involutive (rc ha)] at this


private theorem boundedAbove_range {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hr : XREAL_0.isReal r) (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n <ᵉ r) :
    XXREAL_2.isBoundedAbove (rangeSet seq) := by
  refine ⟨r, hr, XREAL_0.real_isExtReal hr, fun y hy => ?_⟩
  obtain ⟨n, hn, rfl⟩ := rangeSet_mem hs hy
  exact (h n hn).1

private theorem boundedBelow_range {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hr : XREAL_0.isReal r) (h : ∀ n, n ∈ NUMBERS.NAT → r <ᵉ FUNCT_1.apply seq n) :
    XXREAL_2.isBoundedBelow (rangeSet seq) := by
  refine ⟨r, hr, XREAL_0.real_isExtReal hr, fun y hy => ?_⟩
  obtain ⟨n, hn, rfl⟩ := rangeSet_mem hs hy
  exact (h n hn).1

private theorem sub_neg_left {g s : TarskiSet.{u}} (hg : XREAL_0.isReal g) (hs : XREAL_0.isReal s) :
    (g -ᶜ s) -ᶜ g = -ᶜ s := by
  show (g +ᶜ (-ᶜ s)) +ᶜ (-ᶜ g) = -ᶜ s
  rw [XCMPLX_0.add_comm (rc hg) (XCMPLX_0.neg_isComplex (rc hs)),
    ← XCMPLX_1.th1 (XCMPLX_0.neg_isComplex (rc hs)) (rc hg) (XCMPLX_0.neg_isComplex (rc hg)),
    XCMPLX_0.def6 (rc hg), add_zero_c (XCMPLX_0.neg_isComplex (rc hs))]


/-- SEQ_4 registration — a nondecreasing real sequence bounded above is convergent. -/
theorem nondec_boundedAbove_convergent {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnd : VALUED_0.isNonDecreasing seq) (hba : SEQ_2.isBoundedAbove seq) :
    COMSEQ_2.isConvergent seq := by
  obtain ⟨r2, hr2, hbnd⟩ := (SEQ_2.def3 hs).mp hba
  have hX := rangeSet_realMembered hs
  have hne := rangeSet_nonempty hs
  obtain ⟨g, hg, hub, happ⟩ := th5 hX hne (boundedAbove_range hs hr2 hbnd)
  refine (SEQ_2.def6 hs).mpr ⟨g, hg, fun s hsR hs0 => ?_⟩
  obtain ⟨p1, hp1, hgp⟩ := happ s hsR hs0
  obtain ⟨n1, hn1, hn1p⟩ := rangeSet_mem hs hp1
  refine ⟨n1, hn1, fun m hm hle => ?_⟩
  have hn1R := SEQ_1.isRealSequence_apply_isReal (n := n1) hs
  have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
  have hmono := (SEQM_3.th6 hs).mp hnd n1 m hn1 hm hle
  have hgm : g -ᶜ s <ᵉ FUNCT_1.apply seq m := by
    rw [← hn1p] at hgp
    exact lt_of_lt_of_le (sub_isReal hg hsR) hn1R hmR hgp hmono
  have hupper : FUNCT_1.apply seq m ≤ᵉ g := hub _ (mem_rangeSet hs hm)
  have hgs : g <ᵉ g +ᶜ s := XREAL_1.th29 hsR hg hs0
  have hlt1 : FUNCT_1.apply seq m <ᵉ g +ᶜ s := lt_of_le_of_lt hmR hg (add_isReal hg hsR) hupper hgs
  have hup : FUNCT_1.apply seq m -ᶜ g <ᵉ s := by
    have h' : FUNCT_1.apply seq m <ᵉ s +ᶜ g := by rwa [XCMPLX_0.add_comm (rc hg) (rc hsR)] at hlt1
    exact lt_sub_of_lt_add hmR hsR hg h'
  have hlow : -ᶜ s <ᵉ FUNCT_1.apply seq m -ᶜ g := by
    have h := XREAL_1.th8 (sub_isReal hg hsR) hmR (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hg)
      hgm (le_refl_r (XREAL_0.neg_isReal hg))
    have e1 : (g -ᶜ s) +ᶜ (-ᶜ g) = -ᶜ s := by
      show (g -ᶜ s) -ᶜ g = -ᶜ s
      exact sub_neg_left hg hsR
    have e2 : FUNCT_1.apply seq m +ᶜ (-ᶜ g) = FUNCT_1.apply seq m -ᶜ g := (XCMPLX_0.def8 _ _).symm
    rwa [e1, e2] at h
  exact (SEQ_2.th1 hsR (sub_isReal hmR hg)).mp ⟨hlow, hup⟩


private theorem neg_sub_swap {a g : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hg : XREAL_0.isReal g) :
    -ᶜ (a -ᶜ g) = g -ᶜ a := by
  show -ᶜ (a +ᶜ (-ᶜ g)) = g +ᶜ (-ᶜ a)
  rw [XCMPLX_1.th139 (rc ha) (XCMPLX_0.neg_isComplex (rc hg)), XCMPLX_0.neg_involutive (rc hg),
    XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc ha)) (rc hg)]

/-- SEQ_4 registration — a nonincreasing real sequence bounded below is convergent. -/
theorem noninc_boundedBelow_convergent {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hni : VALUED_0.isNonIncreasing seq) (hbb : SEQ_2.isBoundedBelow seq) :
    COMSEQ_2.isConvergent seq := by
  obtain ⟨r1, hr1, hbnd⟩ := (SEQ_2.def4 hs).mp hbb
  have hX := rangeSet_realMembered hs
  have hne := rangeSet_nonempty hs
  obtain ⟨g, hg, hlb, happ⟩ := th7 hX hne (boundedBelow_range hs hr1 hbnd)
  refine (SEQ_2.def6 hs).mpr ⟨g, hg, fun s hsR hs0 => ?_⟩
  obtain ⟨p1, hp1, hgp⟩ := happ s hsR hs0
  obtain ⟨n1, hn1, hn1p⟩ := rangeSet_mem hs hp1
  refine ⟨n1, hn1, fun m hm hle => ?_⟩
  have hn1R := SEQ_1.isRealSequence_apply_isReal (n := n1) hs
  have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
  have hmono := (SEQM_3.th8 hs).mp hni n1 m hn1 hm hle
  have hgm : FUNCT_1.apply seq m <ᵉ g +ᶜ s := by
    rw [← hn1p] at hgp
    exact lt_of_le_of_lt hmR hn1R (add_isReal hg hsR) hmono hgp
  have hlower : g ≤ᵉ FUNCT_1.apply seq m := hlb _ (mem_rangeSet hs hm)
  have hup : FUNCT_1.apply seq m -ᶜ g <ᵉ s := by
    have h' : FUNCT_1.apply seq m <ᵉ s +ᶜ g := by rwa [XCMPLX_0.add_comm (rc hg) (rc hsR)] at hgm
    exact lt_sub_of_lt_add hmR hsR hg h'
  have hlow : -ᶜ s <ᵉ FUNCT_1.apply seq m -ᶜ g := by
    have h0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply seq m -ᶜ g := by
      have h := XREAL_1.th7 hg hmR (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hg)
        hlower (le_refl_r (XREAL_0.neg_isReal hg))
      rw [XCMPLX_0.def6 (rc hg)] at h
      exact h
    have hns : -ᶜ s <ᵉ (∅ : TarskiSet.{u}) := by
      have h := neg_lt_neg zero_isReal hsR hs0
      rwa [neg_zero_c] at h
    exact lt_of_lt_of_le (XREAL_0.neg_isReal hsR) zero_isReal (sub_isReal hmR hg) hns h0
  exact (SEQ_2.th1 hsR (sub_isReal hmR hg)).mp ⟨hlow, hup⟩


/-- SEQ_4 registration — a monotone bounded real sequence is convergent. -/
theorem monotone_bounded_convergent {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hmono : SEQM_3.isMonotone seq) (hb : COMSEQ_2.isBounded seq) :
    COMSEQ_2.isConvergent seq := by
  obtain ⟨hba, hbb⟩ := (SEQ_2.bounded_iff_boundedAbove_below (SEQ_1.isRealSequence_isFunction hs)
    (SEQ_1.isRealSequence_isRealValued hs)).mp hb
  rcases hmono with hnd | hni
  · exact nondec_boundedAbove_convergent hs hnd hba
  · exact noninc_boundedBelow_convergent hs hni hbb

/-- SEQ_4:36 (Th36) — a monotone bounded real sequence is convergent. -/
theorem th36 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hmono : SEQM_3.isMonotone seq) (hb : COMSEQ_2.isBounded seq) :
    COMSEQ_2.isConvergent seq :=
  monotone_bounded_convergent hs hmono hb


private theorem shift_eq_of_apply {seq seq2 k : TarskiSet.{u}} (hs2 : SEQ_1.isRealSequence seq2)
    (_hk : k ∈ NUMBERS.NAT)
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq2 n = FUNCT_1.apply seq (n +ᶜ k)) :
    seq2 = NAT_1.shift seq k :=
  NAT_1.def3_uniq ⟨SEQ_1.isRealSequence_isFunction hs2, SEQ_1.isRealSequence_dom hs2⟩
    (fun n hn => h n (nat_mem_NAT hn))

private theorem add_comm_nat {n k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hk : k ∈ NUMBERS.NAT) :
    n +ᶜ k = k +ᶜ n := XCMPLX_0.add_comm (rc (nat_isReal hn)) (rc (nat_isReal hk))

/-- SEQ_4 (unlabeled, after Th36) — a nondecreasing sequence bounded above has every term ≤ its limit. -/
theorem th37b {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hba : SEQ_2.isBoundedAbove seq) (hnd : VALUED_0.isNonDecreasing seq) :
    ∀ m, m ∈ NUMBERS.NAT → FUNCT_1.apply seq m ≤ᵉ SEQ_2.lim seq := by
  intro m hm
  have hc := nondec_boundedAbove_convergent hs hnd hba
  have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
  let seq1 := FUNCOP_1.mapsTo NUMBERS.NAT (FUNCT_1.apply seq m)
  have hs1 : SEQ_1.isRealSequence seq1 := constSeq_isRealSequence hmR
  obtain ⟨seq2, hs2, happ2⟩ := SEQ_1.sch_ExRealSeq (fun n => FUNCT_1.apply seq (n +ᶜ m)) (fun n hn =>
    SEQ_1.isRealSequence_apply_isReal (n := n +ᶜ m) hs)
  have hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n ≤ᵉ FUNCT_1.apply seq2 n := by
    intro n hn
    rw [constSeq_apply hn, happ2 n hn, add_comm_nat hn hm]
    exact (SEQM_3.th5 hs).mp hnd m n hm hn
  have hlim1 : SEQ_2.lim seq1 = FUNCT_1.apply seq m :=
    (th25 hs1 (constSeq_isConstant _) (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, constSeq_apply NUMBERS.zero_mem_NAT⟩)).2
  have hc1 : COMSEQ_2.isConvergent seq1 :=
    (th25 hs1 (constSeq_isConstant _) (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, rfl⟩)).1
  have hshift : seq2 = NAT_1.shift seq m := shift_eq_of_apply hs2 hm happ2
  have hsub : VALUED_0.isSubsequence seq seq2 := hshift ▸ shift_subseq hs hm
  have hlim2 : SEQ_2.lim seq2 = SEQ_2.lim seq := th17 hs hs2 hsub hc
  have hc2 : COMSEQ_2.isConvergent seq2 := th16 hs hs2 hsub hc
  have := SEQ_2.th18 hs1 hs2 hc1 hc2 hle
  rwa [hlim1, hlim2] at this

/-- SEQ_4 (unlabeled, after Th36) — a nonincreasing sequence bounded below has its limit ≤ every term. -/
theorem th38b {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hbb : SEQ_2.isBoundedBelow seq) (hni : VALUED_0.isNonIncreasing seq) :
    ∀ m, m ∈ NUMBERS.NAT → SEQ_2.lim seq ≤ᵉ FUNCT_1.apply seq m := by
  intro m hm
  have hc := noninc_boundedBelow_convergent hs hni hbb
  have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
  let seq1 := FUNCOP_1.mapsTo NUMBERS.NAT (FUNCT_1.apply seq m)
  have hs1 : SEQ_1.isRealSequence seq1 := constSeq_isRealSequence hmR
  obtain ⟨seq2, hs2, happ2⟩ := SEQ_1.sch_ExRealSeq (fun n => FUNCT_1.apply seq (n +ᶜ m)) (fun n hn =>
    SEQ_1.isRealSequence_apply_isReal (n := n +ᶜ m) hs)
  have hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq2 n ≤ᵉ FUNCT_1.apply seq1 n := by
    intro n hn
    rw [constSeq_apply hn, happ2 n hn, add_comm_nat hn hm]
    exact (SEQM_3.th7 hs).mp hni m n hm hn
  have hlim1 : SEQ_2.lim seq1 = FUNCT_1.apply seq m :=
    (th25 hs1 (constSeq_isConstant _) (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, constSeq_apply NUMBERS.zero_mem_NAT⟩)).2
  have hc1 : COMSEQ_2.isConvergent seq1 :=
    (th25 hs1 (constSeq_isConstant _) (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, rfl⟩)).1
  have hshift : seq2 = NAT_1.shift seq m := shift_eq_of_apply hs2 hm happ2
  have hsub : VALUED_0.isSubsequence seq seq2 := hshift ▸ shift_subseq hs hm
  have hlim2 : SEQ_2.lim seq2 = SEQ_2.lim seq := th17 hs hs2 hsub hc
  have hc2 : COMSEQ_2.isConvergent seq2 := th16 hs hs2 hsub hc
  have := SEQ_2.th18 hs2 hs1 hc2 hc1 hle
  rwa [hlim1, hlim2] at this


private theorem natSeq_realSeq {N : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N) :
    SEQ_1.isRealSequence N := by
  have hf := FUNCT_2.functionOf_isFunction hN
  have hdom := FUNCT_2.functionOf_dom_eq hN NAT_ne_empty
  exact FUNCT_2.functionOf_of hf hdom
    (XBOOLE_1.th1 (FUNCT_2.functionOf_rng_sub hN) NUMBERS.NAT_sub_REAL)

private theorem natSeq_apply_mem {N n : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N)
    (hn : n ∈ NUMBERS.NAT) : FUNCT_1.apply N n ∈ NUMBERS.NAT :=
  FUNCT_2.functionOf_rng_sub hN _ (apply_mem_rng ((FUNCT_2.functionOf_dom_eq hN NAT_ne_empty) ▸ hn))

private theorem natSeq_extRealValued {N : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N) :
    VALUED_0.isExtRealValued N :=
  fun y hy => XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL y (FUNCT_2.functionOf_rng_sub hN y hy))

private theorem comp_apply_nat {N f n : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N)
    (hf : FUNCT_1.isFunction f) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (RELAT_1.comp N f) n = FUNCT_1.apply f (FUNCT_1.apply N n) :=
  FUNCT_2.th15 hN hf NAT_ne_empty hn


private theorem lt_add_one {k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT) : k <ᵉ k +ᶜ FUNCT_3.one :=
  XREAL_1.th29 one_isReal (nat_isReal hk) zero_lt_one

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  nat_isReal (nat_mem_NAT (ORDINAL1.succ_isNatural one_isNatural))

private theorem three_isReal : XREAL_0.isReal (XCMPLX_1.three : TarskiSet.{u}) :=
  nat_isReal (nat_mem_NAT (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural one_isNatural)))

private theorem comp_natSeq_isRealSequence {N seq : TarskiSet.{u}}
    (hN : NAT_1.isSequence NUMBERS.NAT N) (hs : SEQ_1.isRealSequence seq) :
    SEQ_1.isRealSequence (RELAT_1.comp N seq) := by
  have hfN := FUNCT_2.functionOf_isFunction hN
  have hfs := SEQ_1.isRealSequence_isFunction hs
  have hdomN := FUNCT_2.functionOf_dom_eq hN NAT_ne_empty
  have hdomS := SEQ_1.isRealSequence_dom hs
  have hrngN : RELAT_1.rng N ⊆ RELAT_1.dom seq := by
    rw [hdomS]; exact FUNCT_2.functionOf_rng_sub hN
  exact FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hfN hfs)
    (by rw [RELAT_1.th27 hrngN, hdomN])
    (XBOOLE_1.th1 RELAT_1.th26 (SEQ_1.isRealSequence_rng hs))

private theorem comp_natSeq_isSequence {N1 N2 : TarskiSet.{u}}
    (h1 : NAT_1.isSequence NUMBERS.NAT N1) (h2 : NAT_1.isSequence NUMBERS.NAT N2) :
    NAT_1.isSequence NUMBERS.NAT (RELAT_1.comp N1 N2) := by
  have hf1 := FUNCT_2.functionOf_isFunction h1
  have hf2 := FUNCT_2.functionOf_isFunction h2
  have hdom1 := FUNCT_2.functionOf_dom_eq h1 NAT_ne_empty
  have hdom2 := FUNCT_2.functionOf_dom_eq h2 NAT_ne_empty
  have hrng1 : RELAT_1.rng N1 ⊆ RELAT_1.dom N2 := by
    rw [hdom2]; exact FUNCT_2.functionOf_rng_sub h1
  exact FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hf1 hf2)
    (by rw [RELAT_1.th27 hrng1, hdom1])
    (XBOOLE_1.th1 RELAT_1.th26 (FUNCT_2.functionOf_rng_sub h2))

private theorem le_add_left_nat {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    b ≤ᵉ a +ᶜ b := by
  have h := XREAL_1.th7 zero_isReal (nat_isReal ha) (nat_isReal hb) (nat_isReal hb)
    (NAT_1.nat_nonneg (mem_NAT_isNatural ha)) (le_refl_r (nat_isReal hb))
  rwa [XCMPLX_0.add_comm (rc zero_isReal) (rc (nat_isReal hb)), add_zero_c (rc (nat_isReal hb))] at h

/-- SEQ_4:39 (Th39) — every real sequence has a monotone subsequence. -/
theorem th39 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    ∃ Nseq, NAT_1.isSequence NUMBERS.NAT Nseq ∧ VALUED_0.isIncreasing Nseq ∧
      SEQM_3.isMonotone (RELAT_1.comp Nseq seq) := by
  classical
  obtain ⟨XN, _, hXN⟩ := SUBSET_1.sch_SubsetEx NUMBERS.NAT
    (fun n => ∀ m, m ∈ NUMBERS.NAT → n <ᵉ m → FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq m)
  by_cases hbdd : ∃ k1, k1 ∈ NUMBERS.NAT ∧ ∀ n, n ∈ XN → n ≤ᵉ k1
  · obtain ⟨k1, hk1, hkb⟩ := hbdd
    let sh := FUNCT_3.one +ᶜ k1
    have hsh : sh ∈ NUMBERS.NAT := add_mem_NAT' (nat_mem_NAT one_isNatural) hk1
    let seq1 := NAT_1.shift seq sh
    have hs1 : SEQ_1.isRealSequence seq1 := shift_isRealSequence hs hsh
    have hlater : ∀ k, k ∈ NUMBERS.NAT → ∃ l, l ∈ NUMBERS.NAT ∧ k <ᵉ l ∧
        FUNCT_1.apply seq1 l ≤ᵉ FUNCT_1.apply seq1 k := by
      intro k hk
      have hksh : k +ᶜ sh ∈ NUMBERS.NAT := add_mem_NAT' hk hsh
      have hbig : k1 <ᵉ k +ᶜ sh := by
        have h1 : k1 <ᵉ FUNCT_3.one +ᶜ k1 := by
          rw [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hk1))]
          exact lt_add_one hk1
        exact lt_of_lt_of_le (nat_isReal hk1) (nat_isReal hsh) (nat_isReal hksh)
          h1 (le_add_left_nat hk hsh)
      have hnot : k +ᶜ sh ∉ XN := fun hmem =>
        hbig.2 (le_antisymm_r (nat_isReal hk1) (nat_isReal hksh) hbig.1 (hkb _ hmem))
      have hex : ∃ m, m ∈ NUMBERS.NAT ∧ k +ᶜ sh <ᵉ m ∧
          ¬ FUNCT_1.apply seq (k +ᶜ sh) <ᵉ FUNCT_1.apply seq m :=
        Classical.byContradiction fun hno => hnot ((hXN _).mpr ⟨hksh, fun m hm hlt =>
          Classical.byContradiction fun hnlt => hno ⟨m, hm, hlt, hnlt⟩⟩)
      obtain ⟨m, hm, hltm, hnlt⟩ := hex
      have hle : FUNCT_1.apply seq m ≤ᵉ FUNCT_1.apply seq (k +ᶜ sh) :=
        le_of_not_lt (SEQ_1.isRealSequence_apply_isReal (n := m) hs)
          (SEQ_1.isRealSequence_apply_isReal (n := k +ᶜ sh) hs) hnlt
      obtain ⟨j, hj, hmj⟩ := NAT_1.th10 (mem_NAT_isNatural hksh) (mem_NAT_isNatural hm) hltm.1
      have hjm : j ∈ NUMBERS.NAT := nat_mem_NAT hj
      have hjpos : (∅ : TarskiSet.{u}) <ᵉ j := by
        refine ⟨NAT_1.nat_nonneg hj, fun h0 => hltm.2 ?_⟩
        rw [hmj, ← h0, add_zero_c (rc (nat_isReal hksh))]
      let l := k +ᶜ j
      have hl : l ∈ NUMBERS.NAT := add_mem_NAT' hk hjm
      have hkl : k <ᵉ l := XREAL_1.th29 (nat_isReal hjm) (nat_isReal hk) hjpos
      have hlsh : l +ᶜ sh = m := by
        show (k +ᶜ j) +ᶜ sh = m
        rw [hmj, ← XCMPLX_1.th1 (rc (nat_isReal hk)) (rc (nat_isReal hjm)) (rc (nat_isReal hsh)),
          XCMPLX_0.add_comm (rc (nat_isReal hjm)) (rc (nat_isReal hsh)),
          XCMPLX_1.th1 (rc (nat_isReal hk)) (rc (nat_isReal hsh)) (rc (nat_isReal hjm))]
      refine ⟨l, hl, hkl, ?_⟩
      rw [NAT_1.def3 seq sh (mem_NAT_isNatural hl), NAT_1.def3 seq sh (mem_NAT_isNatural hk), hlsh]
      exact hle
    have hP : ∀ n, ORDINAL1.isNatural n → ∀ x, x ∈ NUMBERS.NAT →
        ∃ y, y ∈ NUMBERS.NAT ∧ x <ᵉ y ∧ FUNCT_1.apply seq1 y ≤ᵉ FUNCT_1.apply seq1 x := by
      intro _ _ x hx
      obtain ⟨y, hy, hxy, hle⟩ := hlater x hx
      exact ⟨y, hy, hxy, hle⟩
    obtain ⟨f, hf, _, hstep⟩ := RECDEF_1.sch_RecExD NAT_ne_empty NUMBERS.zero_mem_NAT
      (fun _ x y => x <ᵉ y ∧ FUNCT_1.apply seq1 y ≤ᵉ FUNCT_1.apply seq1 x) hP
    have hf_inc : VALUED_0.isIncreasing f :=
      (SEQM_3.def6 (natSeq_realSeq hf)).mpr fun n hn => (hstep n (mem_NAT_isNatural hn)).1
    obtain ⟨_, Nseq, hNseq, hNinc, hseq1eq⟩ := shift_subseq hs hsh
    let Nseq1 := RELAT_1.comp f Nseq
    have hNseq1 : NAT_1.isSequence NUMBERS.NAT Nseq1 := comp_natSeq_isSequence hf hNseq
    have hNseq1_inc : VALUED_0.isIncreasing Nseq1 :=
      VALUED_0.comp_increasing_increasing (FUNCT_2.functionOf_isFunction hf)
        (FUNCT_2.functionOf_isFunction hNseq) (natSeq_extRealValued hf) hf_inc hNinc
    refine ⟨Nseq1, hNseq1, hNseq1_inc, Or.inr ?_⟩
    have hcomp_rs := comp_natSeq_isRealSequence hNseq1 hs
    refine (SEQM_3.def9 hcomp_rs).mpr fun n hn => ?_
    have h1 := (hstep n (mem_NAT_isNatural hn)).2
    have ha1 : FUNCT_1.apply (RELAT_1.comp Nseq1 seq) (n +ᶜ FUNCT_3.one) =
        FUNCT_1.apply seq1 (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)) := by
      show FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp f Nseq) seq) (n +ᶜ FUNCT_3.one) = _
      rw [RELAT_1.th36, ← hseq1eq]
      exact comp_apply_nat hf (SEQ_1.isRealSequence_isFunction hs1)
        (add_mem_NAT' hn (nat_mem_NAT one_isNatural))
    have ha2 : FUNCT_1.apply (RELAT_1.comp Nseq1 seq) n = FUNCT_1.apply seq1 (FUNCT_1.apply f n) := by
      show FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp f Nseq) seq) n = _
      rw [RELAT_1.th36, ← hseq1eq]
      exact comp_apply_nat hf (SEQ_1.isRealSequence_isFunction hs1) hn
    rw [ha1, ha2]
    exact h1
  · have hunb : ∀ l, l ∈ NUMBERS.NAT → ∃ n, n ∈ NUMBERS.NAT ∧ n ∈ XN ∧ l <ᵉ n := by
      intro l hl
      exact Classical.byContradiction fun hno => hbdd ⟨l, hl, fun n hn =>
        le_of_not_lt (nat_isReal ((hXN n).mp hn).1) (nat_isReal hl)
          (fun hlt => hno ⟨n, ((hXN n).mp hn).1, hn, hlt⟩)⟩
    obtain ⟨n0, hn0, hn0XN, _⟩ := hunb ∅ NUMBERS.zero_mem_NAT
    have hP : ∀ n, ORDINAL1.isNatural n → ∀ x, x ∈ NUMBERS.NAT →
        ∃ y, y ∈ NUMBERS.NAT ∧ y ∈ XN ∧ x <ᵉ y := by
      intro _ _ x hx
      obtain ⟨y, hy, hyXN, hxy⟩ := hunb x hx
      exact ⟨y, hy, hyXN, hxy⟩
    obtain ⟨f, hf, hf0, hstep⟩ := RECDEF_1.sch_RecExD NAT_ne_empty hn0
      (fun _ x y => y ∈ XN ∧ x <ᵉ y) hP
    have hf_inc : VALUED_0.isIncreasing f :=
      (SEQM_3.def6 (natSeq_realSeq hf)).mpr fun n hn => (hstep n (mem_NAT_isNatural hn)).2
    have hf_in_XN : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f n ∈ XN := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_1.apply f n ∈ XN) ?_ ?_
      · rw [hf0]; exact hn0XN
      · intro k hk _
        exact (hstep k hk).1
    refine ⟨f, hf, hf_inc, Or.inl ?_⟩
    have hcomp_rs := comp_natSeq_isRealSequence hf hs
    have hinc : VALUED_0.isIncreasing (RELAT_1.comp f seq) := by
      refine (SEQM_3.def6 hcomp_rs).mpr fun n hn => ?_
      have hfn1 := natSeq_apply_mem hf (add_mem_NAT' hn (nat_mem_NAT one_isNatural))
      have hltf : FUNCT_1.apply f n <ᵉ FUNCT_1.apply f (n +ᶜ FUNCT_3.one) :=
        (hstep n (mem_NAT_isNatural hn)).2
      have hspec := ((hXN _).mp (hf_in_XN n (mem_NAT_isNatural hn))).2
      rw [comp_apply_nat hf (SEQ_1.isRealSequence_isFunction hs) hn,
        comp_apply_nat hf (SEQ_1.isRealSequence_isFunction hs) (add_mem_NAT' hn (nat_mem_NAT one_isNatural))]
      exact hspec _ hfn1 hltf
    exact (SEQM_3.th6 hcomp_rs).mpr fun n m hn hm hle => by
      by_cases heq : n = m
      · rw [heq]; exact le_refl_r (SEQ_1.isRealSequence_apply_isReal (n := m) hcomp_rs)
      · exact ((SEQM_3.th1 hcomp_rs).mp hinc n m hn hm ⟨hle, heq⟩).1

/-- SEQ_4:40 (Th40) — Bolzano–Weierstrass theorem (1D): every bounded real sequence has a convergent subsequence. -/
theorem th40 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hb : COMSEQ_2.isBounded seq) :
    ∃ seq1, SEQ_1.isRealSequence seq1 ∧ VALUED_0.isSubsequence seq seq1 ∧ COMSEQ_2.isConvergent seq1 := by
  obtain ⟨Nseq, hN, hNinc, hmono⟩ := th39 hs
  let seq1 := RELAT_1.comp Nseq seq
  have hs1 : SEQ_1.isRealSequence seq1 := comp_natSeq_isRealSequence hN hs
  have hsub : VALUED_0.isSubsequence seq seq1 := VALUED_0.comp_isSubsequence REAL_nonempty hs hN hNinc
  have hb1 : COMSEQ_2.isBounded seq1 := SEQM_3.th29 hs hs1 hb hsub
  exact ⟨seq1, hs1, hsub, th36 hs1 hmono hb1⟩

private theorem abs_sub_symm {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    COMPLEX1.cabs (a -ᶜ b) = COMPLEX1.cabs (b -ᶜ a) := by
  rw [← neg_sub_swap ha hb, COMPLEX1.th52 (rc (sub_isReal ha hb))]

private theorem sub_add_sub {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) : (a -ᶜ b) +ᶜ (b -ᶜ c) = a -ᶜ c := by
  show (a +ᶜ (-ᶜ b)) +ᶜ (b +ᶜ (-ᶜ c)) = a +ᶜ (-ᶜ c)
  rw [← XCMPLX_1.th1 (rc ha) (XCMPLX_0.neg_isComplex (rc hb)) (XCMPLX_0.add_isComplex (rc hb) (XCMPLX_0.neg_isComplex (rc hc))),
    XCMPLX_1.th1 (XCMPLX_0.neg_isComplex (rc hb)) (rc hb) (XCMPLX_0.neg_isComplex (rc hc)),
    XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc hb)) (rc hb),
    XCMPLX_0.def6 (rc hb),
    XCMPLX_0.add_comm (rc zero_isReal) (XCMPLX_0.neg_isComplex (rc hc)),
    add_zero_c (XCMPLX_0.neg_isComplex (rc hc))]

/-- SEQ_4:41 (Cauchy Theorem) — a real sequence is convergent iff it is Cauchy. -/
theorem th41 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    COMSEQ_2.isConvergent seq ↔
      ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) <ᵉ s →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n) <ᵉ s := by
  constructor
  · intro hc s hsR hs0
    obtain ⟨g1, hg1, hconv⟩ := (SEQ_2.def6 hs).mp hc
    have hs2R : XREAL_0.isReal (s /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hsR two_isReal
    obtain ⟨n1, hn1, hnm⟩ := hconv (s /ᶜ XCMPLX_1.two) hs2R (XREAL_1.th215 hsR hs0)
    refine ⟨n1, hn1, fun m hm hle => ?_⟩
    have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
    have hnR := SEQ_1.isRealSequence_apply_isReal (n := n1) hs
    have h1 := hnm m hm hle
    have h2 : COMPLEX1.cabs (g1 -ᶜ FUNCT_1.apply seq n1) <ᵉ s /ᶜ XCMPLX_1.two := by
      rw [abs_sub_symm hg1 hnR]
      exact hnm n1 hn1 (le_refl_r (nat_isReal hn1))
    have htri : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n1) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g1) +ᶜ COMPLEX1.cabs (g1 -ᶜ FUNCT_1.apply seq n1) := by
      rw [← sub_add_sub hmR hg1 hnR]
      exact COMPLEX1.th56 (rc (sub_isReal hmR hg1)) (rc (sub_isReal hg1 hnR))
    have hsum : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g1) +ᶜ COMPLEX1.cabs (g1 -ᶜ FUNCT_1.apply seq n1) <ᵉ s := by
      have h := XREAL_1.th8 (abs_isReal _) hs2R (abs_isReal _) hs2R h1 h2.1
      rwa [XCMPLX_1.th65 (rc hsR)] at h
    exact lt_of_le_of_lt (abs_isReal _) (add_isReal (abs_isReal _) (abs_isReal _)) hsR htri hsum
  · intro hcauchy
    obtain ⟨n1, hn1, h1⟩ := hcauchy FUNCT_3.one one_isReal zero_lt_one
    obtain ⟨r1, hr1, hr1pos, hr1bd⟩ := SEQ_2.th4 hs hn1
    have hn1R := SEQ_1.isRealSequence_apply_isReal (n := n1) hs
    have habsn1 : XREAL_0.isReal (COMPLEX1.cabs (FUNCT_1.apply seq n1)) := abs_isReal _
    have hbdd : COMSEQ_2.isBounded seq := by
      refine (SEQ_2.th3 hs).mpr ⟨(r1 +ᶜ COMPLEX1.cabs (FUNCT_1.apply seq n1)) +ᶜ FUNCT_3.one,
        add_isReal (add_isReal hr1 habsn1) one_isReal, ?_, ?_⟩
      · have h0 : (∅ : TarskiSet.{u}) <ᵉ r1 +ᶜ COMPLEX1.cabs (FUNCT_1.apply seq n1) := by
          have h := XREAL_1.th8 zero_isReal hr1 zero_isReal habsn1 hr1pos (abs_nonneg hn1R)
          rwa [add_zero_c (rc zero_isReal)] at h
        exact lt_of_lt_of_le zero_isReal (add_isReal hr1 habsn1)
          (add_isReal (add_isReal hr1 habsn1) one_isReal) h0 (le_add_one (add_isReal hr1 habsn1))
      · intro m hm
        have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
        rcases le_total_r (nat_isReal hn1) (nat_isReal hm) with hge | hle
        · have hlt := h1 m hm hge
          have hsub : COMPLEX1.cabs (FUNCT_1.apply seq m) -ᶜ COMPLEX1.cabs (FUNCT_1.apply seq n1) <ᵉ FUNCT_3.one :=
            lt_of_le_of_lt (sub_isReal (abs_isReal _) habsn1) (abs_isReal _) one_isReal
              (COMPLEX1.th59 (rc hmR) (rc hn1R)) hlt
          have hadd : COMPLEX1.cabs (FUNCT_1.apply seq m) <ᵉ FUNCT_3.one +ᶜ COMPLEX1.cabs (FUNCT_1.apply seq n1) := by
            have h := XREAL_1.th8 (sub_isReal (abs_isReal _) habsn1) one_isReal habsn1 habsn1 hsub (le_refl_r habsn1)
            rwa [sub_add_cancel (rc (abs_isReal _)) (rc habsn1)] at h
          have hfinal : COMPLEX1.cabs (FUNCT_1.apply seq m) <ᵉ
              r1 +ᶜ (COMPLEX1.cabs (FUNCT_1.apply seq n1) +ᶜ FUNCT_3.one) := by
            have h := XREAL_1.th8 zero_isReal hr1 (abs_isReal _)
              (add_isReal habsn1 one_isReal) hr1pos
              (by rw [XCMPLX_0.add_comm (rc habsn1) (rc one_isReal)]; exact hadd.1)
            rwa [XCMPLX_0.add_comm (rc zero_isReal) (rc (abs_isReal _)), add_zero_c (rc (abs_isReal _))] at h
          rwa [XCMPLX_1.th1 (rc hr1) (rc habsn1) (rc one_isReal)] at hfinal
        · have hlt := hr1bd m hm hle
          have hlt2 : COMPLEX1.cabs (FUNCT_1.apply seq m) <ᵉ r1 +ᶜ COMPLEX1.cabs (FUNCT_1.apply seq n1) := by
            have h := XREAL_1.th8 (abs_isReal _) hr1 zero_isReal habsn1 hlt (abs_nonneg hn1R)
            rwa [add_zero_c (rc (abs_isReal _))] at h
          exact lt_of_lt_of_le (abs_isReal _) (add_isReal hr1 habsn1)
            (add_isReal (add_isReal hr1 habsn1) one_isReal) hlt2 (le_add_one (add_isReal hr1 habsn1))
    obtain ⟨seq1, hs1, hsub, hc1⟩ := th40 hs hbdd
    obtain ⟨g1, hg1, hconv1⟩ := (SEQ_2.def6 hs1).mp hc1
    obtain ⟨Nseq, _, _, hNge, hNapp, hNmem⟩ := subseq_data hs hsub
    refine (SEQ_2.def6 hs).mpr ⟨g1, hg1, fun s hsR hs0 => ?_⟩
    have hs3R : XREAL_0.isReal (s /ᶜ XCMPLX_1.three) := XREAL_0.div_isReal hsR three_isReal
    have hs3pos : (∅ : TarskiSet.{u}) <ᵉ s /ᶜ XCMPLX_1.three := XREAL_1.th222 hsR hs0
    obtain ⟨k1, hk1, hk1bd⟩ := hconv1 (s /ᶜ XCMPLX_1.three) hs3R hs3pos
    obtain ⟨k2, hk2, hk2bd⟩ := hcauchy (s /ᶜ XCMPLX_1.three) hs3R hs3pos
    refine ⟨k1 +ᶜ k2, add_mem_NAT' hk1 hk2, fun m hm hle => ?_⟩
    have hk1m : k1 ≤ᵉ m :=
      le_trans_r (nat_isReal hk1) (nat_isReal (add_mem_NAT' hk1 hk2)) (nat_isReal hm)
        (le_add_right_nat hk1 hk2) hle
    have hk2m : k2 ≤ᵉ m :=
      le_trans_r (nat_isReal hk2) (nat_isReal (add_mem_NAT' hk1 hk2)) (nat_isReal hm)
        (le_add_left_nat hk1 hk2) hle
    have hNm := hNmem m hm
    have hk2Nm : k2 ≤ᵉ FUNCT_1.apply Nseq m :=
      le_trans_r (nat_isReal hk2) (nat_isReal hm) (nat_isReal hNm) hk2m (hNge m hm)
    have hmR := SEQ_1.isRealSequence_apply_isReal (n := m) hs
    have hk2R := SEQ_1.isRealSequence_apply_isReal (n := k2) hs
    have hNmR := SEQ_1.isRealSequence_apply_isReal (n := FUNCT_1.apply Nseq m) hs
    have ha : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq k2) <ᵉ s /ᶜ XCMPLX_1.three :=
      hk2bd m hm hk2m
    have hb' : COMPLEX1.cabs (FUNCT_1.apply seq k2 -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) <ᵉ
        s /ᶜ XCMPLX_1.three := by
      rw [abs_sub_symm hk2R hNmR]
      exact hk2bd _ hNm hk2Nm
    have hc' : COMPLEX1.cabs (FUNCT_1.apply seq (FUNCT_1.apply Nseq m) -ᶜ g1) <ᵉ s /ᶜ XCMPLX_1.three := by
      rw [← hNapp m hm]
      exact hk1bd m hm hk1m
    have htri1 : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq k2) +ᶜ
        COMPLEX1.cabs (FUNCT_1.apply seq k2 -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) := by
      rw [← sub_add_sub hmR hk2R hNmR]
      exact COMPLEX1.th56 (rc (sub_isReal hmR hk2R)) (rc (sub_isReal hk2R hNmR))
    have hsum1 : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) <ᵉ
        s /ᶜ XCMPLX_1.three +ᶜ s /ᶜ XCMPLX_1.three :=
      lt_of_le_of_lt (abs_isReal _) (add_isReal (abs_isReal _) (abs_isReal _))
        (add_isReal hs3R hs3R) htri1 (XREAL_1.th8 (abs_isReal _) hs3R (abs_isReal _) hs3R ha hb'.1)
    have htri2 : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g1) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) +ᶜ
        COMPLEX1.cabs (FUNCT_1.apply seq (FUNCT_1.apply Nseq m) -ᶜ g1) := by
      rw [← sub_add_sub hmR hNmR hg1]
      exact COMPLEX1.th56 (rc (sub_isReal hmR hNmR)) (rc (sub_isReal hNmR hg1))
    have hsum2 : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq (FUNCT_1.apply Nseq m)) +ᶜ
        COMPLEX1.cabs (FUNCT_1.apply seq (FUNCT_1.apply Nseq m) -ᶜ g1) <ᵉ s := by
      have h := XREAL_1.th8 (abs_isReal _) (add_isReal hs3R hs3R) (abs_isReal _) hs3R hsum1 hc'.1
      rwa [XCMPLX_1.th68 (rc hsR)] at h
    exact lt_of_le_of_lt (abs_isReal _) (add_isReal (abs_isReal _) (abs_isReal _)) hsR htri2 hsum2

/-- SEQ_4:42 — limits of combinations of a constant sequence and a convergent sequence. -/
theorem th42 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hconst : FUNCT_1.isConstant seq) (hc1 : COMSEQ_2.isConvergent seq1) :
    SEQ_2.lim (VALUED_1.fadd seq seq1) = FUNCT_1.apply seq ∅ +ᶜ SEQ_2.lim seq1 ∧
    SEQ_2.lim (VALUED_1.fsub seq seq1) = FUNCT_1.apply seq ∅ -ᶜ SEQ_2.lim seq1 ∧
    SEQ_2.lim (VALUED_1.fsub seq1 seq) = SEQ_2.lim seq1 -ᶜ FUNCT_1.apply seq ∅ ∧
    SEQ_2.lim (VALUED_1.fmul seq seq1) = FUNCT_1.apply seq ∅ *ᶜ SEQ_2.lim seq1 := by
  have hc := (th25 hs hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, rfl⟩)).1
  have hl : SEQ_2.lim seq = FUNCT_1.apply seq ∅ := const_lim hs hconst NUMBERS.zero_mem_NAT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SEQ_2.th6 hs hs1 hc hc1, hl]
  · rw [SEQ_2.th12 hs hs1 hc hc1, hl]
  · rw [SEQ_2.th12 hs1 hs hc1 hc, hl]
  · rw [SEQ_2.th15 hs hs1 hc hc1, hl]

/-- SEQ_4:43 (Th43) — every lower bound of a nonempty real-membered set is ≤ its lower_bound. -/
theorem th43 {X t : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (_hne : X ≠ ∅)
    (ht : XREAL_0.isReal t) (hlb : ∀ s, s ∈ X → t ≤ᵉ s) : t ≤ᵉ lowerBound X :=
  (XXREAL_2.def4_spec (realMembered_ext hX)).2 t ⟨XREAL_0.real_isExtReal ht, hlb⟩

/-- SEQ_4:44 (Th44) — characterization of lower_bound as greatest lower bound. -/
theorem th44 {X r : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hr : XREAL_0.isReal r) (hlb : ∀ s, s ∈ X → r ≤ᵉ s)
    (hgr : ∀ t, XREAL_0.isReal t → (∀ s, s ∈ X → t ≤ᵉ s) → t ≤ᵉ r) : r = lowerBound X := by
  have hbb : XXREAL_2.isBoundedBelow X := ⟨r, hr, XREAL_0.real_isExtReal hr, hlb⟩
  have hinfR := XXREAL_2.inf_isReal hX hne hbb
  exact le_antisymm_r hr hinfR (th43 hX hne hr hlb)
    (hgr (lowerBound X) hinfR (fun s hs => XXREAL_2.th3 (realMembered_ext hX) hs))

/-- SEQ_4:45 (Th45) — upper_bound of a nonempty real-membered set is ≤ every upper bound. -/
theorem th45 {X t : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (_hne : X ≠ ∅)
    (ht : XREAL_0.isReal t) (hub : ∀ s, s ∈ X → s ≤ᵉ t) : upperBound X ≤ᵉ t :=
  (XXREAL_2.def3_spec (realMembered_ext hX)).2 t ⟨XREAL_0.real_isExtReal ht, hub⟩

/-- SEQ_4:46 (Th46) — characterization of upper_bound as least upper bound. -/
theorem th46 {X r : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hr : XREAL_0.isReal r) (hub : ∀ s, s ∈ X → s ≤ᵉ r)
    (hle : ∀ t, XREAL_0.isReal t → (∀ s, s ∈ X → s ≤ᵉ t) → r ≤ᵉ t) : r = upperBound X := by
  have hba : XXREAL_2.isBoundedAbove X := ⟨r, hr, XREAL_0.real_isExtReal hr, hub⟩
  have hsupR := XXREAL_2.sup_isReal hX hne hba
  exact le_antisymm_r hr hsupR
    (hle (upperBound X) hsupR (fun s hs => XXREAL_2.th4 (realMembered_ext hX) hs))
    (th45 hX hne hr hub)

/-- SEQ_4:47 — lower_bound is antitone on nonempty subsets of bounded-below sets. -/
theorem th47 {X Y : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hY : MEMBERED.isRealMembered Y) (hsub : X ⊆ Y) (hbb : XXREAL_2.isBoundedBelow Y) :
    lowerBound Y ≤ᵉ lowerBound X := by
  have hneY : Y ≠ ∅ := fun h => hne (XBOOLE_0.eq_iff_subset.mpr ⟨h ▸ hsub, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
  have hinfY := XXREAL_2.inf_isReal hY hneY hbb
  exact th43 hX hne hinfY (fun s hs => XXREAL_2.th3 (realMembered_ext hY) (hsub s hs))

/-- SEQ_4:48 — upper_bound is monotone on nonempty subsets of bounded-above sets. -/
theorem th48 {X Y : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) (hne : X ≠ ∅)
    (hY : MEMBERED.isRealMembered Y) (hsub : X ⊆ Y) (hba : XXREAL_2.isBoundedAbove Y) :
    upperBound X ≤ᵉ upperBound Y := by
  have hneY : Y ≠ ∅ := fun h => hne (XBOOLE_0.eq_iff_subset.mpr ⟨h ▸ hsub, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
  have hsupY := XXREAL_2.sup_isReal hY hneY hba
  exact th45 hX hne hsupY (fun s hs => XXREAL_2.th4 (realMembered_ext hY) (hsub s hs))

/-- SEQ_4 redefinition (from CQC_SIM1) — min A ∈ NAT for nonempty natural-membered A. -/
theorem min_mem_NAT {A : TarskiSet.{u}} (hA : MEMBERED.isNaturalMembered A) (hne : A ≠ ∅) :
    XXREAL_2.min A ∈ NUMBERS.NAT := by
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hne
  obtain ⟨k, hk, hkA, hkmin⟩ := NAT_1.sch_Min (fun n => n ∈ A) ⟨x0, hA x0 hx0, hx0⟩
  have hAR : MEMBERED.isRealMembered A := fun x hx => nat_isReal (nat_mem_NAT (hA x hx))
  have heq : k = lowerBound A := th44 hAR hne (nat_isReal (nat_mem_NAT hk))
    (fun s hs => hkmin s (hA s hs) hs)
    (fun t _ ht => ht k hkA)
  have hmin : XXREAL_2.min A = k := heq.symm
  rw [hmin]
  exact nat_mem_NAT hk


/-! ## Complex n-Tuples and Algebra (from COMPLSP1: `th49`–`th88`) -/

private theorem COMPLEX_ne_empty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := rc zero_isReal
  rw [h] at h0
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp h0

private theorem mem_of_el_COMPLEX {c : TarskiSet.{u}} (hc : SUBSET_1.isElement c NUMBERS.COMPLEX) :
    c ∈ NUMBERS.COMPLEX := by
  rcases hc with ⟨he, _⟩ | ⟨_, hm⟩
  · exact (COMPLEX_ne_empty (XBOOLE_0.empty_eq he)).elim
  · exact hm

private theorem el_of_mem_COMPLEX {c : TarskiSet.{u}} (hc : c ∈ NUMBERS.COMPLEX) :
    SUBSET_1.isElement c NUMBERS.COMPLEX :=
  Or.inr ⟨fun he => COMPLEX_ne_empty (XBOOLE_0.empty_eq he), hc⟩

private theorem id_isFunctionOf_COMPLEX :
    FUNCT_2.isFunctionOf (RELAT_1.id NUMBERS.COMPLEX) NUMBERS.COMPLEX NUMBERS.COMPLEX :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction NUMBERS.COMPLEX) (RELAT_1.th45 (X := NUMBERS.COMPLEX)).1
    (by rw [(RELAT_1.th45 (X := NUMBERS.COMPLEX)).2])

private theorem inter_self_s (A : TarskiSet.{u}) : A ∩ A = A :=
  eq_of_mem fun x => ⟨fun h => ((XBOOLE_0.def4 A A x).mp h).1, fun h => (XBOOLE_0.def4 A A x).mpr ⟨h, h⟩⟩

private theorem len_of_dom_Seg {f n : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hn : ORDINAL1.isNatural n) (hdom : RELAT_1.dom f = FINSEQ_1.Seg n) :
    FINSEQ_1.len f = n := by
  have hfs : FINSEQ_1.isFinSequence f := ⟨hf, n, hn, hdom⟩
  have hseg : FINSEQ_1.Seg (FINSEQ_1.len f) = FINSEQ_1.Seg n :=
    (FINSEQ_1.def3 hfs).trans hdom
  exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hn hseg

private theorem addcomplex_unity : SETWISEO.unity BINOP_2.addcomplex NUMBERS.COMPLEX = (∅ : TarskiSet.{u}) := by
  unfold SETWISEO.unity
  rw [dite_eq_left BINOP_2.addcomplex_having_a_unity]
  exact BINOP_2.th1

/-- SEQ_4:49 — `0c is_a_unity_wrt addcomplex`. -/
theorem th49 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addcomplex NUMBERS.COMPLEX :=
  BINOP_2.lm2

/-- SEQ_4:50 (Th50) — `compcomplex is_an_inverseOp_wrt addcomplex`. -/
theorem th50 : FINSEQOP.isInverseOpWrt NUMBERS.COMPLEX BINOP_2.compcomplex BINOP_2.addcomplex := by
  intro c hc
  rw [addcomplex_unity, BINOP_2.def1 hc, BINOP_2.def3 hc (XCMPLX_0.neg_isComplex hc),
    BINOP_2.def3 (XCMPLX_0.neg_isComplex hc) hc, XCMPLX_0.def6 hc,
    XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc) hc, XCMPLX_0.def6 hc]
  exact ⟨rfl, rfl⟩

/-- SEQ_4:51 (Th51) — `addcomplex is having_an_inverseOp`. -/
theorem th51 : FINSEQOP.isHavingAnInverseOp NUMBERS.COMPLEX BINOP_2.addcomplex :=
  ⟨BINOP_2.compcomplex, BINOP_2.compcomplex_isUnOp, th50⟩

/-- SEQ_4:52 (Th52) — `the_inverseOp_wrt addcomplex = compcomplex`. -/
theorem th52 : FINSEQOP.theInverseOpWrt NUMBERS.COMPLEX BINOP_2.addcomplex = BINOP_2.compcomplex :=
  ((FINSEQOP.def3 COMPLEX_ne_empty BINOP_2.addcomplex_isBinOp BINOP_2.addcomplex_having_a_unity
    BINOP_2.addcomplex_isAssociative th51 BINOP_2.compcomplex_isUnOp).mpr th50).symm

/-- SEQ_4 redefinition — `diffcomplex = addcomplex * (id COMPLEX, compcomplex)`. -/
theorem diffcomplex_eq : BINOP_2.diffcomplex =
    FINSEQOP.binComp BINOP_2.addcomplex (RELAT_1.id NUMBERS.COMPLEX) BINOP_2.compcomplex := by
  have hcomp : BINOP_1.isBinOp
      (FINSEQOP.binComp BINOP_2.addcomplex (RELAT_1.id NUMBERS.COMPLEX) BINOP_2.compcomplex) NUMBERS.COMPLEX :=
    FINSEQOP.th79 COMPLEX_ne_empty COMPLEX_ne_empty COMPLEX_ne_empty BINOP_2.addcomplex_isBinOp
      id_isFunctionOf_COMPLEX BINOP_2.compcomplex_isUnOp
  refine BINOP_1.th2 BINOP_2.diffcomplex_isBinOp hcomp fun c1 c2 hc1 hc2 => ?_
  have hc1' : c1 ∈ NUMBERS.COMPLEX := mem_of_el_COMPLEX hc1
  have hc2' : c2 ∈ NUMBERS.COMPLEX := mem_of_el_COMPLEX hc2
  rw [BINOP_2.def4 hc1' hc2', XCMPLX_0.def8,
    (FINSEQOP.th82 COMPLEX_ne_empty BINOP_2.addcomplex_isBinOp BINOP_2.compcomplex_isUnOp hc1' hc2').1,
    BINOP_2.def1 hc2', BINOP_2.def3 hc1' (XCMPLX_0.neg_isComplex hc2')]

/-- SEQ_4:53 — `1r is_a_unity_wrt multcomplex`. -/
theorem th53 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) BINOP_2.multcomplex NUMBERS.COMPLEX :=
  BINOP_2.lm8

/-- SEQ_4:54 (Th54) — `multcomplex is_distributive_wrt addcomplex`. -/
theorem th54 : BINOP_1.is_distributive_wrt BINOP_2.multcomplex BINOP_2.addcomplex NUMBERS.COMPLEX := by
  refine (BINOP_1.th11).mpr fun c1 c2 c3 hc1 hc2 hc3 => ?_
  have h1 := mem_of_el_COMPLEX hc1
  have h2 := mem_of_el_COMPLEX hc2
  have h3 := mem_of_el_COMPLEX hc3
  constructor
  · rw [BINOP_2.def3 h2 h3, BINOP_2.def5 h1 (XCMPLX_0.add_isComplex h2 h3),
      BINOP_2.def5 h1 h2, BINOP_2.def5 h1 h3,
      BINOP_2.def3 (XCMPLX_0.mul_isComplex h1 h2) (XCMPLX_0.mul_isComplex h1 h3)]
    exact XCMPLX_1.th8 h1 h2 h3
  · rw [BINOP_2.def3 h1 h2, BINOP_2.def5 (XCMPLX_0.add_isComplex h1 h2) h3,
      BINOP_2.def5 h1 h3, BINOP_2.def5 h2 h3,
      BINOP_2.def3 (XCMPLX_0.mul_isComplex h1 h3) (XCMPLX_0.mul_isComplex h2 h3),
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex h1 h2) h3,
      XCMPLX_1.th8 h3 h1 h2, XCMPLX_0.mul_comm h3 h1, XCMPLX_0.mul_comm h3 h2]

/-- SEQ_4:def 4 — `c multcomplex = multcomplex[;](c, id COMPLEX)`. -/
noncomputable def cmultcomplex (c : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.appliedLeft BINOP_2.multcomplex c (RELAT_1.id NUMBERS.COMPLEX)

/-- SEQ_4:55 — `(c multcomplex).c' = c * c'`. -/
theorem th55 {c c' : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) (hc' : XCMPLX_0.isComplex c') :
    FUNCT_1.apply (cmultcomplex c) c' = c *ᶜ c' := by
  unfold cmultcomplex
  rw [FUNCOP_1.th53 COMPLEX_ne_empty COMPLEX_ne_empty BINOP_2.multcomplex_isBinOp
    id_isFunctionOf_COMPLEX (el_of_mem_COMPLEX hc) hc', FUNCT_1.th18 hc', BINOP_2.def5 hc hc']

/-- SEQ_4:56 — `c multcomplex is_distributive_wrt addcomplex`. -/
theorem th56 {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    BINOP_1.is_unOp_distributive_wrt (cmultcomplex c) BINOP_2.addcomplex NUMBERS.COMPLEX :=
  FINSEQOP.th54 COMPLEX_ne_empty BINOP_2.addcomplex_isBinOp BINOP_2.multcomplex_isBinOp th54 hc rfl

/-- SEQ_4:def 5 — `abscomplex : Function of COMPLEX, REAL` sending `c ↦ |c|`. -/
noncomputable def abscomplex : TarskiSet.{u} :=
  VALUED_1.mkFun NUMBERS.COMPLEX (fun c => COMPLEX1.cabs c)

theorem abscomplex_isFunctionOf : FUNCT_2.isFunctionOf (abscomplex : TarskiSet.{u}) NUMBERS.COMPLEX NUMBERS.REAL :=
  FUNCT_2.functionOf_of (VALUED_1.mkFun_isFunction _ _) (VALUED_1.mkFun_dom _ _)
    (fun y hy => by
      obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
      have hx := RELAT_1.pair_mem_dom hpair
      unfold abscomplex at hx; rw [VALUED_1.mkFun_dom] at hx
      have heq := FUNCT_1.apply_of_mem (VALUED_1.mkFun_isFunction _ _).2 hpair
      rw [VALUED_1.mkFun_apply hx] at heq
      exact heq ▸ abs_isReal x)

theorem def5 {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    FUNCT_1.apply abscomplex c = COMPLEX1.cabs c :=
  VALUED_1.mkFun_apply hc

/-- SEQ_4:def 10 — `COMPLEX n = n-tuples_on COMPLEX`. -/
noncomputable def COMPLEXn (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.tuplesOn n NUMBERS.COMPLEX

private theorem constSeq_isTupleOf {n D a : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (ha : a ∈ D) :
    FINSEQ_2.isTupleOf n D (FINSEQ_2.constSeq n a) := by
  have hf := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg n) a
  have hdom : RELAT_1.dom (FINSEQ_2.constSeq n a) = FINSEQ_1.Seg n := FUNCOP_1.mapsTo_dom _ _
  have hrng : RELAT_1.rng (FINSEQ_2.constSeq n a) ⊆ D := fun y hy => by
    rw [(TARSKI.def1 _ y).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg n) a).2 y hy)]
    exact ha
  exact ⟨⟨⟨hf, n, hn, hdom⟩, hrng⟩, len_of_dom_Seg hf hn hdom⟩

theorem COMPLEXn_nonempty {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : COMPLEXn n ≠ ∅ := by
  intro h
  have h0 : FINSEQ_2.constSeq n (∅ : TarskiSet.{u}) ∈ COMPLEXn n :=
    (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mpr
      (constSeq_isTupleOf (mem_NAT_isNatural hn) (rc zero_isReal))
  rw [h] at h0
  exact (XBOOLE_0.empty_iff _).mp h0

private theorem tuple_of_mem_COMPLEXn {n z : TarskiSet.{u}} (_hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) : FINSEQ_2.isTupleOf n NUMBERS.COMPLEX z :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mp hz

private theorem dom_of_mem_COMPLEXn {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) : RELAT_1.dom z = FINSEQ_1.Seg n := by
  have ht := tuple_of_mem_COMPLEXn hn hz
  rw [← ht.2]
  exact (FINSEQ_1.def3 ht.1.1).symm

/-- SEQ_4:57 (Th57) — for `z ∈ COMPLEX n` and `k ∈ Seg n`, `z.k ∈ COMPLEX`. -/
theorem th57 {n z k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n)
    (hk : k ∈ FINSEQ_1.Seg n) : FUNCT_1.apply z k ∈ NUMBERS.COMPLEX := by
  have ht := tuple_of_mem_COMPLEXn hn hz
  exact ht.1.2 _ (apply_mem_rng (dom_of_mem_COMPLEXn hn hz ▸ hk))

private theorem fadd_mem_COMPLEXn {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) : VALUED_1.fadd z1 z2 ∈ COMPLEXn n := by
  have hdom : RELAT_1.dom (VALUED_1.fadd z1 z2) = FINSEQ_1.Seg n := by
    rw [VALUED_1.def1_dom, dom_of_mem_COMPLEXn hn h1, dom_of_mem_COMPLEXn hn h2, inter_self_s]
  refine (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mpr ⟨⟨⟨VALUED_1.fadd_isFunction z1 z2, n, mem_NAT_isNatural hn, hdom⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hx := RELAT_1.pair_mem_dom hpair
    have heq := FUNCT_1.apply_of_mem (VALUED_1.fadd_isFunction z1 z2).2 hpair
    rw [← heq, VALUED_1.def1_apply hx]
    rw [hdom] at hx
    exact XCMPLX_0.add_isComplex (th57 hn h1 hx) (th57 hn h2 hx)
  · exact len_of_dom_Seg (VALUED_1.fadd_isFunction z1 z2) (mem_NAT_isNatural hn) hdom

/-- SEQ_4:58 (Th58) — `(z1 + z2).k = z1.k + z2.k` for `k ∈ Seg n`. -/
theorem th58 {n z1 z2 k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (VALUED_1.fadd z1 z2) k = FUNCT_1.apply z1 k +ᶜ FUNCT_1.apply z2 k :=
  VALUED_1.def1_apply (by rw [VALUED_1.def1_dom, dom_of_mem_COMPLEXn hn h1, dom_of_mem_COMPLEXn hn h2, inter_self_s]; exact hk)

/-- SEQ_4:def 11 — `0c n = n |-> 0c`. -/
noncomputable def zeroC (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.constSeq n (∅ : TarskiSet.{u})

theorem zeroC_mem_COMPLEXn {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : zeroC n ∈ COMPLEXn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mpr
    (constSeq_isTupleOf (mem_NAT_isNatural hn) (rc zero_isReal))

private theorem zeroC_apply {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (zeroC n) k = ∅ :=
  FUNCOP_1.th7 hk

private theorem COMPLEXn_ext {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n)
    (h : ∀ k, k ∈ FINSEQ_1.Seg n → FUNCT_1.apply z1 k = FUNCT_1.apply z2 k) : z1 = z2 :=
  FINSEQ_2.th119 (tuple_of_mem_COMPLEXn hn h1) (tuple_of_mem_COMPLEXn hn h2) (fun k _ hk => h k hk)

private theorem fneg_mem_COMPLEXn {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) : VALUED_1.fneg z ∈ COMPLEXn n := by
  have hdom : RELAT_1.dom (VALUED_1.fneg z) = FINSEQ_1.Seg n := by
    rw [VALUED_1.fneg, VALUED_1.def5_dom, dom_of_mem_COMPLEXn hn hz]
  refine (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mpr ⟨⟨⟨VALUED_1.smul_isFunction _ z, n, mem_NAT_isNatural hn, hdom⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hx := RELAT_1.pair_mem_dom hpair
    have heq := FUNCT_1.apply_of_mem (VALUED_1.smul_isFunction _ z).2 hpair
    rw [← heq, VALUED_1.def5_apply hx]
    rw [hdom] at hx
    exact XCMPLX_0.mul_isComplex (XCMPLX_0.neg_isComplex (rc one_isReal)) (th57 hn hz hx)
  · exact len_of_dom_Seg (VALUED_1.smul_isFunction _ z) (mem_NAT_isNatural hn) hdom

private theorem fsub_mem_COMPLEXn {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) : VALUED_1.fsub z1 z2 ∈ COMPLEXn n :=
  fadd_mem_COMPLEXn hn h1 (fneg_mem_COMPLEXn hn h2)

private theorem smul_mem_COMPLEXn {n c z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc : XCMPLX_0.isComplex c) (hz : z ∈ COMPLEXn n) : VALUED_1.smul c z ∈ COMPLEXn n := by
  have hdom : RELAT_1.dom (VALUED_1.smul c z) = FINSEQ_1.Seg n := by
    rw [VALUED_1.def5_dom, dom_of_mem_COMPLEXn hn hz]
  refine (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.COMPLEX _).mpr ⟨⟨⟨VALUED_1.smul_isFunction c z, n, mem_NAT_isNatural hn, hdom⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hx := RELAT_1.pair_mem_dom hpair
    have heq := FUNCT_1.apply_of_mem (VALUED_1.smul_isFunction c z).2 hpair
    rw [← heq, VALUED_1.def5_apply hx]
    rw [hdom] at hx
    exact XCMPLX_0.mul_isComplex hc (th57 hn hz hx)
  · exact len_of_dom_Seg (VALUED_1.smul_isFunction c z) (mem_NAT_isNatural hn) hdom

/-- SEQ_4:59 — `z + 0c n = z ∧ z = 0c n + z`. -/
theorem th59 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fadd z (zeroC n) = z ∧ z = VALUED_1.fadd (zeroC n) z := by
  have h0 := zeroC_mem_COMPLEXn hn
  constructor
  · refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn hz h0) hz fun k hk => ?_
    rw [th58 hn hz h0 hk, zeroC_apply hk, add_zero_c (th57 hn hz hk)]
  · refine COMPLEXn_ext hn hz (fadd_mem_COMPLEXn hn h0 hz) fun k hk => ?_
    rw [th58 hn h0 hz hk, zeroC_apply hk, XCMPLX_0.add_comm (rc zero_isReal) (th57 hn hz hk),
      add_zero_c (th57 hn hz hk)]

/-- SEQ_4:60 (Th60) — `(-z).k = -(z.k)` for `k ∈ Seg n`. -/
theorem th60 {n z k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n)
    (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (VALUED_1.fneg z) k = -ᶜ (FUNCT_1.apply z k) := by
  rw [VALUED_1.fneg, VALUED_1.def5_apply (by rw [VALUED_1.def5_dom, dom_of_mem_COMPLEXn hn hz]; exact hk)]
  exact XCMPLX_1.th179 (th57 hn hz hk)

/-- SEQ_4:61 — `z + (-z) = 0c n ∧ (-z) + z = 0c n`. -/
theorem th61 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fadd z (VALUED_1.fneg z) = zeroC n ∧ VALUED_1.fadd (VALUED_1.fneg z) z = zeroC n := by
  have hneg := fneg_mem_COMPLEXn hn hz
  have h0 := zeroC_mem_COMPLEXn hn
  constructor
  · refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn hz hneg) h0 fun k hk => ?_
    rw [th58 hn hz hneg hk, th60 hn hz hk, zeroC_apply hk, XCMPLX_0.def6 (th57 hn hz hk)]
  · refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn hneg hz) h0 fun k hk => ?_
    rw [th58 hn hneg hz hk, th60 hn hz hk, zeroC_apply hk,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (th57 hn hz hk)) (th57 hn hz hk),
      XCMPLX_0.def6 (th57 hn hz hk)]

/-- SEQ_4:62 — `z1 + z2 = 0c n → z1 = -z2 ∧ z2 = -z1`. -/
theorem th62 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n)
    (heq : VALUED_1.fadd z1 z2 = zeroC n) : z1 = VALUED_1.fneg z2 ∧ z2 = VALUED_1.fneg z1 := by
  have hpt : ∀ k, k ∈ FINSEQ_1.Seg n → FUNCT_1.apply z1 k +ᶜ FUNCT_1.apply z2 k = ∅ := fun k hk => by
    have := congrArg (fun f => FUNCT_1.apply f k) heq
    rwa [th58 hn h1 h2 hk, zeroC_apply hk] at this
  constructor
  · refine COMPLEXn_ext hn h1 (fneg_mem_COMPLEXn hn h2) fun k hk => ?_
    rw [th60 hn h2 hk]
    have h := hpt k hk
    have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
    have := XCMPLX_1.th26 hc1 hc2
    rw [h, XCMPLX_0.def8, XCMPLX_0.add_comm (rc zero_isReal) (XCMPLX_0.neg_isComplex hc2),
      add_zero_c (XCMPLX_0.neg_isComplex hc2)] at this
    exact this
  · refine COMPLEXn_ext hn h2 (fneg_mem_COMPLEXn hn h1) fun k hk => ?_
    rw [th60 hn h1 hk]
    have h := hpt k hk
    have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
    rw [XCMPLX_0.add_comm hc1 hc2] at h
    have := XCMPLX_1.th26 hc2 hc1
    rw [h, XCMPLX_0.def8, XCMPLX_0.add_comm (rc zero_isReal) (XCMPLX_0.neg_isComplex hc1),
      add_zero_c (XCMPLX_0.neg_isComplex hc1)] at this
    exact this

-- SEQ_4:63 is `canceled;` in vendor/mml/seq_4.miz (line 1994).

/-- SEQ_4:64 — `-z1 = -z2 → z1 = z2`. -/
theorem th64 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n)
    (heq : VALUED_1.fneg z1 = VALUED_1.fneg z2) : z1 = z2 := by
  refine COMPLEXn_ext hn h1 h2 fun k hk => ?_
  have h := congrArg (fun f => FUNCT_1.apply f k) heq
  rw [th60 hn h1 hk, th60 hn h2 hk] at h
  exact XCMPLX_1.th133 (th57 hn h1 hk) (th57 hn h2 hk) h

/-- SEQ_4:65 — `z1 + z = z2 + z ∨ z1 + z = z + z2 → z1 = z2`. -/
theorem th65 {n z z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n)
    (heq : VALUED_1.fadd z1 z = VALUED_1.fadd z2 z ∨ VALUED_1.fadd z1 z = VALUED_1.fadd z z2) : z1 = z2 := by
  refine COMPLEXn_ext hn h1 h2 fun k hk => ?_
  have hc := th57 hn hz hk; have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
  rcases heq with h | h
  · have hk' := congrArg (fun f => FUNCT_1.apply f k) h
    rw [th58 hn h1 hz hk, th58 hn h2 hz hk] at hk'
    exact XCMPLX_1.th2 hc1 hc2 hc hk'
  · have hk' := congrArg (fun f => FUNCT_1.apply f k) h
    rw [th58 hn h1 hz hk, th58 hn hz h2 hk, XCMPLX_0.add_comm hc hc2] at hk'
    exact XCMPLX_1.th2 hc1 hc2 hc hk'

/-- SEQ_4:66 (Th66) — `-(z1 + z2) = (-z1) + (-z2)`. -/
theorem th66 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.fneg (VALUED_1.fadd z1 z2) = VALUED_1.fadd (VALUED_1.fneg z1) (VALUED_1.fneg z2) := by
  refine COMPLEXn_ext hn (fneg_mem_COMPLEXn hn (fadd_mem_COMPLEXn hn h1 h2))
    (fadd_mem_COMPLEXn hn (fneg_mem_COMPLEXn hn h1) (fneg_mem_COMPLEXn hn h2)) fun k hk => ?_
  rw [th60 hn (fadd_mem_COMPLEXn hn h1 h2) hk, th58 hn h1 h2 hk,
    th58 hn (fneg_mem_COMPLEXn hn h1) (fneg_mem_COMPLEXn hn h2) hk, th60 hn h1 hk, th60 hn h2 hk]
  exact XCMPLX_1.th139 (th57 hn h1 hk) (th57 hn h2 hk)

/-- SEQ_4:67 — `(z1 - z2).k = z1.k - z2.k` for `k ∈ Seg n`. -/
theorem th67 {n z1 z2 k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (VALUED_1.fsub z1 z2) k = FUNCT_1.apply z1 k -ᶜ FUNCT_1.apply z2 k := by
  rw [VALUED_1.fsub, th58 hn h1 (fneg_mem_COMPLEXn hn h2) hk, th60 hn h2 hk, XCMPLX_0.def8]

/-- SEQ_4:68 — `z - 0c n = z`. -/
theorem th68 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fsub z (zeroC n) = z := by
  refine COMPLEXn_ext hn (fsub_mem_COMPLEXn hn hz (zeroC_mem_COMPLEXn hn)) hz fun k hk => ?_
  rw [th67 hn hz (zeroC_mem_COMPLEXn hn) hk, zeroC_apply hk, sub_zero_c (th57 hn hz hk)]

/-- SEQ_4:69 — `0c n - z = -z`. -/
theorem th69 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fsub (zeroC n) z = VALUED_1.fneg z := by
  refine COMPLEXn_ext hn (fsub_mem_COMPLEXn hn (zeroC_mem_COMPLEXn hn) hz) (fneg_mem_COMPLEXn hn hz) fun k hk => ?_
  rw [th67 hn (zeroC_mem_COMPLEXn hn) hz hk, th60 hn hz hk, zeroC_apply hk, XCMPLX_0.def8,
    XCMPLX_0.add_comm (rc zero_isReal) (XCMPLX_0.neg_isComplex (th57 hn hz hk)),
    add_zero_c (XCMPLX_0.neg_isComplex (th57 hn hz hk))]

/-- SEQ_4:70 — `z1 - (-z2) = z1 + z2`. -/
theorem th70 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.fsub z1 (VALUED_1.fneg z2) = VALUED_1.fadd z1 z2 := by
  refine COMPLEXn_ext hn (fsub_mem_COMPLEXn hn h1 (fneg_mem_COMPLEXn hn h2)) (fadd_mem_COMPLEXn hn h1 h2) fun k hk => ?_
  rw [th67 hn h1 (fneg_mem_COMPLEXn hn h2) hk, th60 hn h2 hk, th58 hn h1 h2 hk, XCMPLX_0.def8,
    XCMPLX_0.neg_involutive (th57 hn h2 hk)]

/-- SEQ_4:71 (Th71) — `-(z1 - z2) = z2 - z1`. -/
theorem th71 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.fneg (VALUED_1.fsub z1 z2) = VALUED_1.fsub z2 z1 := by
  refine COMPLEXn_ext hn (fneg_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 h2)) (fsub_mem_COMPLEXn hn h2 h1) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
  rw [th60 hn (fsub_mem_COMPLEXn hn h1 h2) hk, th67 hn h1 h2 hk, th67 hn h2 h1 hk,
    XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_1.th139 hc1 (XCMPLX_0.neg_isComplex hc2),
    XCMPLX_0.neg_involutive hc2, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc1) hc2]

/-- SEQ_4:72 (Th72) — `-(z1 - z2) = (-z1) + z2`. -/
theorem th72 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.fneg (VALUED_1.fsub z1 z2) = VALUED_1.fadd (VALUED_1.fneg z1) z2 := by
  refine COMPLEXn_ext hn (fneg_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 h2))
    (fadd_mem_COMPLEXn hn (fneg_mem_COMPLEXn hn h1) h2) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
  rw [th60 hn (fsub_mem_COMPLEXn hn h1 h2) hk, th67 hn h1 h2 hk,
    th58 hn (fneg_mem_COMPLEXn hn h1) h2 hk, th60 hn h1 hk,
    XCMPLX_0.def8, XCMPLX_1.th139 hc1 (XCMPLX_0.neg_isComplex hc2), XCMPLX_0.neg_involutive hc2]

/-- SEQ_4:73 (Th73) — `z - z = 0c n`. -/
theorem th73 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fsub z z = zeroC n := (th61 hn hz).1

/-- SEQ_4:74 (Th74) — `z1 - z2 = 0c n → z1 = z2`. -/
theorem th74 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n)
    (heq : VALUED_1.fsub z1 z2 = zeroC n) : z1 = z2 := by
  refine COMPLEXn_ext hn h1 h2 fun k hk => ?_
  have h := congrArg (fun f => FUNCT_1.apply f k) heq
  rw [th67 hn h1 h2 hk, zeroC_apply hk] at h
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk
  have := XCMPLX_1.th27 hc1 hc2
  rw [h, XCMPLX_0.add_comm (rc zero_isReal) hc2, add_zero_c hc2] at this
  exact this

/-- SEQ_4:75 (Th75) — `(z1 - z2) - z3 = z1 - (z2 + z3)`. -/
theorem th75 {n z1 z2 z3 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (h3 : z3 ∈ COMPLEXn n) :
    VALUED_1.fsub (VALUED_1.fsub z1 z2) z3 = VALUED_1.fsub z1 (VALUED_1.fadd z2 z3) := by
  refine COMPLEXn_ext hn (fsub_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 h2) h3)
    (fsub_mem_COMPLEXn hn h1 (fadd_mem_COMPLEXn hn h2 h3)) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk; have hc3 := th57 hn h3 hk
  rw [th67 hn (fsub_mem_COMPLEXn hn h1 h2) h3 hk, th67 hn h1 h2 hk,
    th67 hn h1 (fadd_mem_COMPLEXn hn h2 h3) hk, th58 hn h2 h3 hk,
    XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_1.th139 hc2 hc3,
    XCMPLX_1.th1 hc1 (XCMPLX_0.neg_isComplex hc2) (XCMPLX_0.neg_isComplex hc3)]

/-- SEQ_4:76 (Th76) — `z1 + (z2 - z3) = (z1 + z2) - z3`. -/
theorem th76 {n z1 z2 z3 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (h3 : z3 ∈ COMPLEXn n) :
    VALUED_1.fadd z1 (VALUED_1.fsub z2 z3) = VALUED_1.fsub (VALUED_1.fadd z1 z2) z3 := by
  refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn h1 (fsub_mem_COMPLEXn hn h2 h3))
    (fsub_mem_COMPLEXn hn (fadd_mem_COMPLEXn hn h1 h2) h3) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk; have hc3 := th57 hn h3 hk
  rw [th58 hn h1 (fsub_mem_COMPLEXn hn h2 h3) hk, th67 hn h2 h3 hk,
    th67 hn (fadd_mem_COMPLEXn hn h1 h2) h3 hk, th58 hn h1 h2 hk,
    XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_1.th1 hc1 hc2 (XCMPLX_0.neg_isComplex hc3)]

/-- SEQ_4:77 — `z1 - (z2 - z3) = (z1 - z2) + z3`. -/
theorem th77 {n z1 z2 z3 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (h3 : z3 ∈ COMPLEXn n) :
    VALUED_1.fsub z1 (VALUED_1.fsub z2 z3) = VALUED_1.fadd (VALUED_1.fsub z1 z2) z3 := by
  refine COMPLEXn_ext hn (fsub_mem_COMPLEXn hn h1 (fsub_mem_COMPLEXn hn h2 h3))
    (fadd_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 h2) h3) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk; have hc3 := th57 hn h3 hk
  rw [th67 hn h1 (fsub_mem_COMPLEXn hn h2 h3) hk, th67 hn h2 h3 hk,
    th58 hn (fsub_mem_COMPLEXn hn h1 h2) h3 hk, th67 hn h1 h2 hk,
    XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
    XCMPLX_1.th139 hc2 (XCMPLX_0.neg_isComplex hc3), XCMPLX_0.neg_involutive hc3,
    XCMPLX_1.th1 hc1 (XCMPLX_0.neg_isComplex hc2) hc3]

/-- SEQ_4:78 — `(z1 - z2) + z3 = (z1 + z3) - z2`. -/
theorem th78 {n z1 z2 z3 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (h3 : z3 ∈ COMPLEXn n) :
    VALUED_1.fadd (VALUED_1.fsub z1 z2) z3 = VALUED_1.fsub (VALUED_1.fadd z1 z3) z2 := by
  refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 h2) h3)
    (fsub_mem_COMPLEXn hn (fadd_mem_COMPLEXn hn h1 h3) h2) fun k hk => ?_
  have hc1 := th57 hn h1 hk; have hc2 := th57 hn h2 hk; have hc3 := th57 hn h3 hk
  rw [th58 hn (fsub_mem_COMPLEXn hn h1 h2) h3 hk, th67 hn h1 h2 hk,
    th67 hn (fadd_mem_COMPLEXn hn h1 h3) h2 hk, th58 hn h1 h3 hk,
    XCMPLX_0.def8, XCMPLX_0.def8,
    ← XCMPLX_1.th1 hc1 (XCMPLX_0.neg_isComplex hc2) hc3,
    XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc2) hc3,
    XCMPLX_1.th1 hc1 hc3 (XCMPLX_0.neg_isComplex hc2)]

/-- SEQ_4:79 (Th79) — `z1 = (z1 + z) - z`. -/
theorem th79 {n z1 z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (hz : z ∈ COMPLEXn n) :
    z1 = VALUED_1.fsub (VALUED_1.fadd z1 z) z := by
  refine COMPLEXn_ext hn h1 (fsub_mem_COMPLEXn hn (fadd_mem_COMPLEXn hn h1 hz) hz) fun k hk => ?_
  rw [th67 hn (fadd_mem_COMPLEXn hn h1 hz) hz hk, th58 hn h1 hz hk]
  exact XCMPLX_1.th26 (th57 hn h1 hk) (th57 hn hz hk)

/-- SEQ_4:80 (Th80) — `z1 + (z2 - z1) = z2`. -/
theorem th80 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.fadd z1 (VALUED_1.fsub z2 z1) = z2 := by
  refine COMPLEXn_ext hn (fadd_mem_COMPLEXn hn h1 (fsub_mem_COMPLEXn hn h2 h1)) h2 fun k hk => ?_
  rw [th58 hn h1 (fsub_mem_COMPLEXn hn h2 h1) hk, th67 hn h2 h1 hk,
    XCMPLX_0.add_comm (th57 hn h1 hk) (XCMPLX_0.sub_isComplex (th57 hn h2 hk) (th57 hn h1 hk))]
  exact (XCMPLX_1.th27 (th57 hn h2 hk) (th57 hn h1 hk)).symm

/-- SEQ_4:81 (Th81) — `z1 = (z1 - z) + z`. -/
theorem th81 {n z1 z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (hz : z ∈ COMPLEXn n) :
    z1 = VALUED_1.fadd (VALUED_1.fsub z1 z) z := by
  refine COMPLEXn_ext hn h1 (fadd_mem_COMPLEXn hn (fsub_mem_COMPLEXn hn h1 hz) hz) fun k hk => ?_
  rw [th58 hn (fsub_mem_COMPLEXn hn h1 hz) hz hk, th67 hn h1 hz hk]
  exact XCMPLX_1.th27 (th57 hn h1 hk) (th57 hn hz hk)

/-- SEQ_4:82 (Th82) — `(c * z).k = c * z.k` for `k ∈ Seg n`. -/
theorem th82 {n c z k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (VALUED_1.smul c z) k = c *ᶜ FUNCT_1.apply z k :=
  VALUED_1.def5_apply (by rw [VALUED_1.def5_dom, dom_of_mem_COMPLEXn hn hz]; exact hk)

/-- SEQ_4:83 — `c1 * (c2 * z) = (c1 * c2) * z`. -/
theorem th83 {n c1 c2 z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) (hz : z ∈ COMPLEXn n) :
    VALUED_1.smul c1 (VALUED_1.smul c2 z) = VALUED_1.smul (c1 *ᶜ c2) z := by
  refine COMPLEXn_ext hn (smul_mem_COMPLEXn hn hc1 (smul_mem_COMPLEXn hn hc2 hz))
    (smul_mem_COMPLEXn hn (XCMPLX_0.mul_isComplex hc1 hc2) hz) fun k hk => ?_
  rw [th82 hn (smul_mem_COMPLEXn hn hc2 hz) hk, th82 hn hz hk, th82 hn hz hk]
  exact XCMPLX_1.th4 hc1 hc2 (th57 hn hz hk)

/-- SEQ_4:84 — `(c1 + c2) * z = c1 * z + c2 * z`. -/
theorem th84 {n c1 c2 z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) (hz : z ∈ COMPLEXn n) :
    VALUED_1.smul (c1 +ᶜ c2) z = VALUED_1.fadd (VALUED_1.smul c1 z) (VALUED_1.smul c2 z) := by
  refine COMPLEXn_ext hn (smul_mem_COMPLEXn hn (XCMPLX_0.add_isComplex hc1 hc2) hz)
    (fadd_mem_COMPLEXn hn (smul_mem_COMPLEXn hn hc1 hz) (smul_mem_COMPLEXn hn hc2 hz)) fun k hk => ?_
  have hzk := th57 hn hz hk
  rw [th82 hn hz hk, th58 hn (smul_mem_COMPLEXn hn hc1 hz) (smul_mem_COMPLEXn hn hc2 hz) hk,
    th82 hn hz hk, th82 hn hz hk, XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hc1 hc2) hzk,
    XCMPLX_1.th8 hzk hc1 hc2, XCMPLX_0.mul_comm hzk hc1, XCMPLX_0.mul_comm hzk hc2]

/-- SEQ_4:85 — `c * (z1 + z2) = c * z1 + c * z2`. -/
theorem th85 {n c z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc : XCMPLX_0.isComplex c) (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    VALUED_1.smul c (VALUED_1.fadd z1 z2) = VALUED_1.fadd (VALUED_1.smul c z1) (VALUED_1.smul c z2) := by
  refine COMPLEXn_ext hn (smul_mem_COMPLEXn hn hc (fadd_mem_COMPLEXn hn h1 h2))
    (fadd_mem_COMPLEXn hn (smul_mem_COMPLEXn hn hc h1) (smul_mem_COMPLEXn hn hc h2)) fun k hk => ?_
  rw [th82 hn (fadd_mem_COMPLEXn hn h1 h2) hk, th58 hn h1 h2 hk,
    th58 hn (smul_mem_COMPLEXn hn hc h1) (smul_mem_COMPLEXn hn hc h2) hk,
    th82 hn h1 hk, th82 hn h2 hk]
  exact XCMPLX_1.th8 hc (th57 hn h1 hk) (th57 hn h2 hk)

/-- SEQ_4:86 — `1r * z = z`. -/
theorem th86 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.smul FUNCT_3.one z = z := by
  refine COMPLEXn_ext hn (smul_mem_COMPLEXn hn (rc one_isReal) hz) hz fun k hk => ?_
  rw [th82 hn hz hk]
  have hc := th57 hn hz hk
  have h := XCMPLX_1.lm4 hc
  rw [XCMPLX_0.def9] at h
  -- use `1 * c = c` via `XCMPLX_1.th179` twice: `(-1)*((-1)*c) = c`
  have h1 := XCMPLX_1.th179 (XCMPLX_0.neg_isComplex hc)
  rw [XCMPLX_0.neg_involutive hc] at h1
  have h2 := XCMPLX_1.th179 hc
  rw [← h2, XCMPLX_1.th4 (XCMPLX_0.neg_isComplex (rc one_isReal)) (XCMPLX_0.neg_isComplex (rc one_isReal)) hc,
    XCMPLX_1.th179 (XCMPLX_0.neg_isComplex (rc one_isReal)), XCMPLX_0.neg_involutive (rc one_isReal)] at h1
  exact h1

/-- SEQ_4:87 — `0c * z = 0c n`. -/
theorem th87 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.smul ∅ z = zeroC n := by
  refine COMPLEXn_ext hn (smul_mem_COMPLEXn hn (rc zero_isReal) hz) (zeroC_mem_COMPLEXn hn) fun k hk => ?_
  rw [th82 hn hz hk, zeroC_apply hk, zero_mul_c (th57 hn hz hk)]

/-- SEQ_4:88 — `(-1r) * z = -z`. -/
theorem th88 {z : TarskiSet.{u}} :
    VALUED_1.smul (-ᶜ FUNCT_3.one) z = VALUED_1.fneg z := rfl


/-! ## Componentwise Absolute Value and Euclidean Norm on `COMPLEX n` (`th89`–`th105`) -/

theorem fabs_isTupleOf_REAL {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) : FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fabs z) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs z) = FINSEQ_1.Seg n := by
    rw [VALUED_1.def11_dom, dom_of_mem_COMPLEXn hn hz]
  refine ⟨⟨⟨VALUED_1.fabs_isFunction z, n, mem_NAT_isNatural hn, hdom⟩, ?_⟩,
    len_of_dom_Seg (VALUED_1.fabs_isFunction z) (mem_NAT_isNatural hn) hdom⟩
  intro y hy
  obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
  have hx := RELAT_1.pair_mem_dom hpair
  have heq := FUNCT_1.apply_of_mem (VALUED_1.fabs_isFunction z).2 hpair
  rw [← heq, VALUED_1.def11_apply hx]
  exact abs_isReal _

/-- SEQ_4:89 (Th89) — `(abs z).k = |z.k|` for `k ∈ Seg n`. -/
theorem th89 {n z k : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) (hk : k ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (VALUED_1.fabs z) k = COMPLEX1.cabs (FUNCT_1.apply z k) :=
  VALUED_1.def11_apply (by rw [VALUED_1.def11_dom, dom_of_mem_COMPLEXn hn hz]; exact hk)

/-- SEQ_4:90 (Th90) — `abs (0c n) = n |-> 0`. -/
theorem th90 {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    VALUED_1.fabs (zeroC n) = FINSEQ_2.constSeq n (∅ : TarskiSet.{u}) := by
  refine FINSEQ_2.th119 (fabs_isTupleOf_REAL hn (zeroC_mem_COMPLEXn hn))
    (constSeq_isTupleOf (mem_NAT_isNatural hn) zero_isReal) fun j _ hj => ?_
  rw [th89 hn (zeroC_mem_COMPLEXn hn) hj, zeroC_apply hj, COMPLEX1.th44]
  exact (FUNCOP_1.th7 hj).symm

/-- SEQ_4:91 (Th91) — `abs (-z) = abs z`. -/
theorem th91 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fabs (VALUED_1.fneg z) = VALUED_1.fabs z := by
  refine FINSEQ_2.th119 (fabs_isTupleOf_REAL hn (fneg_mem_COMPLEXn hn hz))
    (fabs_isTupleOf_REAL hn hz) fun j _ hj => ?_
  rw [th89 hn (fneg_mem_COMPLEXn hn hz) hj, th60 hn hz hj, COMPLEX1.th52 (th57 hn hz hj), th89 hn hz hj]

/-- SEQ_4:92 (Th92) — `abs (c * z) = |c| * (abs z)`. -/
theorem th92 {n c z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc : XCMPLX_0.isComplex c) (hz : z ∈ COMPLEXn n) :
    VALUED_1.fabs (VALUED_1.smul c z) = VALUED_1.smul (COMPLEX1.cabs c) (VALUED_1.fabs z) := by
  refine FINSEQ_2.th119 (fabs_isTupleOf_REAL hn (smul_mem_COMPLEXn hn hc hz))
    (RVSUM_1.smul_isTupleOf_REAL (mem_NAT_isNatural hn) (abs_isReal c) (fabs_isTupleOf_REAL hn hz))
    fun j _ hj => ?_
  rw [th89 hn (smul_mem_COMPLEXn hn hc hz) hj, th82 hn hz hj, COMPLEX1.th65 hc (th57 hn hz hj),
    RVSUM_1.th45 (abs_isReal c), th89 hn hz hj]

/-- SEQ_4:def 13 — Euclidean norm `|.z.| = sqrt (Sum (sqr (abs z)))`. -/
noncomputable def cnorm (z : TarskiSet.{u}) : TarskiSet.{u} :=
  SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z)))

theorem cnorm_isReal (z : TarskiSet.{u}) : XREAL_0.isReal (cnorm z) :=
  SQUARE_1.sqrt_isReal _

/-- SEQ_4:93 (Th93) — `|.0c n.| = 0`. -/
theorem th93 {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : cnorm (zeroC n) = ∅ := by
  unfold cnorm
  rw [th90 hn, RVSUM_1.th56 (mem_NAT_isNatural hn) zero_isReal,
    show SQUARE_1.sq (∅ : TarskiSet.{u}) = ∅ from zero_mul_c (rc zero_isReal),
    RVSUM_1.th80 (mem_NAT_isNatural hn) zero_isReal, mul_zero_right_c (rc (nat_isReal hn)), SQUARE_1.th17]

/-- SEQ_4:94 (Th94) — `|.z.| = 0 → z = 0c n`. -/
theorem th94 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n)
    (h0 : cnorm z = ∅) : z = zeroC n := by
  have habs := fabs_isTupleOf_REAL hn hz
  have hnn : (∅ : TarskiSet.{u}) ≤ᵉ RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z)) :=
    RVSUM_1.th86 habs.1
  have hsumR : XREAL_0.isReal (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z))) :=
    RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL habs.1)
  have hsum0 : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z)) = ∅ :=
    SQUARE_1.th24 hsumR hnn h0
  have habs0 : VALUED_1.fabs z = FINSEQ_2.constSeq n (∅ : TarskiSet.{u}) :=
    RVSUM_1.th91 (mem_NAT_isNatural hn) habs hsum0
  refine COMPLEXn_ext hn hz (zeroC_mem_COMPLEXn hn) fun j hj => ?_
  have hj0 := congrArg (fun f => FUNCT_1.apply f j) habs0
  rw [th89 hn hz hj, show FUNCT_1.apply (FINSEQ_2.constSeq n (∅ : TarskiSet.{u})) j = ∅ from FUNCOP_1.th7 hj] at hj0
  rw [zeroC_apply hj]
  exact COMPLEX1.th45 (th57 hn hz hj) hj0

/-- SEQ_4:95 (Th95) — `0 ≤ |.z.|`. -/
theorem th95 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    (∅ : TarskiSet.{u}) ≤ᵉ cnorm z := by
  have habs := fabs_isTupleOf_REAL hn hz
  exact (SQUARE_1.def2 (RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL habs.1)) (RVSUM_1.th86 habs.1)).1

/-- SEQ_4:96 — `|.-z.| = |.z.|`. -/
theorem th96 {n z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hz : z ∈ COMPLEXn n) :
    cnorm (VALUED_1.fneg z) = cnorm z := by
  unfold cnorm; rw [th91 hn hz]

/-- SEQ_4:97 — `|.c * z.| = |c| * |.z.|`. -/
theorem th97 {n c z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hc : XCMPLX_0.isComplex c) (hz : z ∈ COMPLEXn n) :
    cnorm (VALUED_1.smul c z) = COMPLEX1.cabs c *ᶜ cnorm z := by
  have habs := fabs_isTupleOf_REAL hn hz
  have hsumR := RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL habs.1)
  have hsum0 := RVSUM_1.th86 habs.1
  have hcR := abs_isReal c
  have hsqR := SQUARE_1.sq_isReal hcR
  unfold cnorm
  rw [th92 hn hc hz, RVSUM_1.th58 hcR habs.1, RVSUM_1.th87 hsqR (RVSUM_1.fsq_isFinSeqOf_REAL habs.1),
    SQUARE_1.th29 hsqR hsumR (XREAL_1.th63 hcR) hsum0, SQUARE_1.th22 hcR (COMPLEX1.th46 hc)]

/-- SEQ_4:98 (Th98) — Triangle inequality `|.z1 + z2.| ≤ |.z1.| + |.z2.|`. -/
theorem th98 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm (VALUED_1.fadd z1 z2) ≤ᵉ cnorm z1 +ᶜ cnorm z2 := by
  have hnN := mem_NAT_isNatural hn
  have ha1 := fabs_isTupleOf_REAL hn h1
  have ha2 := fabs_isTupleOf_REAL hn h2
  have ha12 := fabs_isTupleOf_REAL hn (fadd_mem_COMPLEXn hn h1 h2)
  have hs1R := RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL ha1.1)
  have hs2R := RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL ha2.1)
  have hs12R := RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL ha12.1)
  have hs1_0 := RVSUM_1.th86 ha1.1
  have hs2_0 := RVSUM_1.th86 ha2.1
  have hs12_0 := RVSUM_1.th86 ha12.1
  have hmlt_tup : FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2)) := by
    have hdom : RELAT_1.dom (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2)) = FINSEQ_1.Seg n := by
      rw [VALUED_1.def4_dom, (FINSEQ_1.def3 ha1.1.1).symm, ha1.2, (FINSEQ_1.def3 ha2.1.1).symm, ha2.2, inter_self_s]
    refine ⟨⟨⟨VALUED_1.fmul_isFunction _ _, n, hnN, hdom⟩, ?_⟩,
      len_of_dom_Seg (VALUED_1.fmul_isFunction _ _) hnN hdom⟩
    intro y hy
    obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hx := RELAT_1.pair_mem_dom hpair
    have heq := FUNCT_1.apply_of_mem (VALUED_1.fmul_isFunction _ _).2 hpair
    rw [← heq, RVSUM_1.th60 ha1.1 ha2.1 x]
    rw [hdom] at hx
    rw [th89 hn h1 hx, th89 hn h2 hx]
    exact mul_isReal_r (abs_isReal _) (abs_isReal _)
  have hmlt_nn : (∅ : TarskiSet.{u}) ≤ᵉ RVSUM_1.Sum (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2)) := by
    refine RVSUM_1.th84 hmlt_tup.1 fun k hk => ?_
    rw [(FINSEQ_1.def3 hmlt_tup.1.1).symm, hmlt_tup.2] at hk
    rw [RVSUM_1.th60 ha1.1 ha2.1 k, th89 hn h1 hk, th89 hn h2 hk]
    have h := XREAL_1.th66 zero_isReal (abs_isReal _) zero_isReal (abs_isReal _)
      (le_refl_r zero_isReal) (COMPLEX1.th46 (th57 hn h1 hk))
      (le_refl_r zero_isReal) (COMPLEX1.th46 (th57 hn h2 hk))
    rwa [zero_mul_c (rc zero_isReal)] at h
  have hmltR := RVSUM_1.Sum_isReal hmlt_tup.1
  have hcs : RVSUM_1.Sum (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2)) ≤ᵉ
      SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) *ᶜ
                     RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2))) := by
    have h := SQUARE_1.th26 (SQUARE_1.sq_isReal hmltR) (mul_isReal_r hs1R hs2R)
      (XREAL_1.th63 hmltR) (RVSUM_1.th92 hnN ha1 ha2)
    rwa [SQUARE_1.th22 hmltR hmlt_nn] at h
  have h2cs : XCMPLX_1.two *ᶜ RVSUM_1.Sum (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2)) ≤ᵉ
      XCMPLX_1.two *ᶜ SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) *ᶜ
                                     RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2))) :=
    XREAL_1.th66 two_isReal two_isReal hmltR (SQUARE_1.sqrt_isReal _)
      (NAT_1.nat_nonneg (ORDINAL1.succ_isNatural one_isNatural)) (le_refl_r two_isReal) hmlt_nn hcs
  have hsum_le : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs (VALUED_1.fadd z1 z2))) ≤ᵉ
      RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fadd (VALUED_1.fabs z1) (VALUED_1.fabs z2))) := by
    have hadd_tup := RVSUM_1.fadd_isTupleOf_REAL hnN ha1 ha2
    refine RVSUM_1.th82 hnN (RVSUM_1.fsq_isTupleOf_REAL hnN ha12)
      (RVSUM_1.fsq_isTupleOf_REAL hnN hadd_tup) fun k hk => ?_
    have hcv12 : VALUED_0.isComplexValued (VALUED_1.fabs (VALUED_1.fadd z1 z2)) :=
      fun y hy => rc (ha12.1.2 y hy)
    have hcvadd : VALUED_0.isComplexValued (VALUED_1.fadd (VALUED_1.fabs z1) (VALUED_1.fabs z2)) :=
      fun y hy => rc (hadd_tup.1.2 y hy)
    rw [(VALUED_1.th11 ha12.1.1.1 hcv12).2 k, (VALUED_1.th11 hadd_tup.1.1.1 hcvadd).2 k]
    have hkdom : k ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fabs z1) (VALUED_1.fabs z2)) := by
      rw [(FINSEQ_1.def3 hadd_tup.1.1).symm, hadd_tup.2]; exact hk
    rw [VALUED_1.def1_apply hkdom, th89 hn (fadd_mem_COMPLEXn hn h1 h2) hk,
      th58 hn h1 h2 hk, th89 hn h1 hk, th89 hn h2 hk]
    exact SQUARE_1.th15 (abs_isReal _) (add_isReal (abs_isReal _) (abs_isReal _))
      (COMPLEX1.th46 (XCMPLX_0.add_isComplex (th57 hn h1 hk) (th57 hn h2 hk)))
      (COMPLEX1.th56 (th57 hn h1 hk) (th57 hn h2 hk))
  have hexpand : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fadd (VALUED_1.fabs z1) (VALUED_1.fabs z2))) =
      (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) +ᶜ
        XCMPLX_1.two *ᶜ RVSUM_1.Sum (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2))) +ᶜ
      RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)) := by
    have hsq1 := RVSUM_1.fsq_isTupleOf_REAL hnN ha1
    have hsq2 := RVSUM_1.fsq_isTupleOf_REAL hnN ha2
    have h2eq : (RVSUM_1.two : TarskiSet.{u}) = XCMPLX_1.two := (NAT_1.th38 one_isNatural).symm
    have h2mlt := RVSUM_1.smul_isTupleOf_REAL hnN two_isReal hmlt_tup
    rw [RVSUM_1.th68 ha1.1 ha2.1, h2eq,
      RVSUM_1.th89 hnN (RVSUM_1.fadd_isTupleOf_REAL hnN hsq1 h2mlt) hsq2,
      RVSUM_1.th89 hnN hsq1 h2mlt, RVSUM_1.th87 two_isReal hmlt_tup.1]
  have hbound : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs (VALUED_1.fadd z1 z2))) ≤ᵉ
      SQUARE_1.sq (cnorm z1 +ᶜ cnorm z2) := by
    have hstep1 : (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) +ᶜ
        XCMPLX_1.two *ᶜ RVSUM_1.Sum (VALUED_1.fmul (VALUED_1.fabs z1) (VALUED_1.fabs z2))) +ᶜ
        RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)) ≤ᵉ
      (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) +ᶜ
        XCMPLX_1.two *ᶜ SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) *ᶜ
          RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)))) +ᶜ
        RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)) :=
      XREAL_1.th7 (add_isReal hs1R (mul_isReal_r two_isReal hmltR))
        (add_isReal hs1R (mul_isReal_r two_isReal (SQUARE_1.sqrt_isReal _))) hs2R hs2R
        (XREAL_1.th7 hs1R hs1R (mul_isReal_r two_isReal hmltR)
          (mul_isReal_r two_isReal (SQUARE_1.sqrt_isReal _)) (le_refl_r hs1R) h2cs)
        (le_refl_r hs2R)
    have hsq_eq : SQUARE_1.sq (cnorm z1 +ᶜ cnorm z2) =
        (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) +ᶜ
          XCMPLX_1.two *ᶜ SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z1)) *ᶜ
            RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)))) +ᶜ
        RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fabs z2)) := by
      rw [SQUARE_1.th4 (rc (cnorm_isReal z1)) (rc (cnorm_isReal z2)),
        ← XCMPLX_1.th4 (rc two_isReal) (rc (cnorm_isReal z1)) (rc (cnorm_isReal z2)),
        SQUARE_1.th29 hs1R hs2R hs1_0 hs2_0]
      unfold cnorm
      rw [(SQUARE_1.def2 hs1R hs1_0).2, (SQUARE_1.def2 hs2R hs2_0).2]
    rw [hsq_eq]
    exact le_trans_r hs12R
      (RVSUM_1.Sum_isReal (RVSUM_1.fsq_isFinSeqOf_REAL (RVSUM_1.fadd_isFinSeqOf_REAL ha1.1 ha2.1)))
      (add_isReal (add_isReal hs1R (mul_isReal_r two_isReal (SQUARE_1.sqrt_isReal _))) hs2R)
      hsum_le (hexpand ▸ hstep1)
  have hnn_sum : (∅ : TarskiSet.{u}) ≤ᵉ cnorm z1 +ᶜ cnorm z2 := by
    have h := XREAL_1.th7 zero_isReal (cnorm_isReal z1) zero_isReal (cnorm_isReal z2)
      (th95 hn h1) (th95 hn h2)
    rwa [add_zero_c (rc zero_isReal)] at h
  have hfinal := SQUARE_1.th26 hs12R (SQUARE_1.sq_isReal (add_isReal (cnorm_isReal z1) (cnorm_isReal z2))) hs12_0 hbound
  rwa [SQUARE_1.th22 (add_isReal (cnorm_isReal z1) (cnorm_isReal z2)) hnn_sum] at hfinal

/-- SEQ_4:99 (Th99) — `|.z1 - z2.| ≤ |.z1.| + |.z2.|`. -/
theorem th99 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm (VALUED_1.fsub z1 z2) ≤ᵉ cnorm z1 +ᶜ cnorm z2 := by
  have h := th98 hn h1 (fneg_mem_COMPLEXn hn h2)
  rwa [th96 hn h2] at h

/-- SEQ_4:100 — `|.z1.| - |.z2.| ≤ |.z1 + z2.|`. -/
theorem th100 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm z1 -ᶜ cnorm z2 ≤ᵉ cnorm (VALUED_1.fadd z1 z2) := by
  have h := th99 hn (fadd_mem_COMPLEXn hn h1 h2) h2
  rw [← th79 hn h1 h2] at h
  rw [XCMPLX_0.add_comm (rc (cnorm_isReal _)) (rc (cnorm_isReal _))] at h
  exact (XREAL_1.th20 (cnorm_isReal z1) (cnorm_isReal z2) (cnorm_isReal (VALUED_1.fadd z1 z2))).mp h

/-- SEQ_4:101 — `|.z1.| - |.z2.| ≤ |.z1 - z2.|`. -/
theorem th101 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm z1 -ᶜ cnorm z2 ≤ᵉ cnorm (VALUED_1.fsub z1 z2) := by
  have h := th98 hn (fsub_mem_COMPLEXn hn h1 h2) h2
  rw [← th81 hn h1 h2] at h
  rw [XCMPLX_0.add_comm (rc (cnorm_isReal _)) (rc (cnorm_isReal _))] at h
  exact (XREAL_1.th20 (cnorm_isReal z1) (cnorm_isReal z2) (cnorm_isReal (VALUED_1.fsub z1 z2))).mp h

/-- SEQ_4:102 (Th102) — `|.z1 - z2.| = 0 ↔ z1 = z2`. -/
theorem th102 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm (VALUED_1.fsub z1 z2) = ∅ ↔ z1 = z2 :=
  ⟨fun h => th74 hn h1 h2 (th94 hn (fsub_mem_COMPLEXn hn h1 h2) h),
   fun h => by rw [h, th73 hn h2, th93 hn]⟩

/-- SEQ_4:103 — `z1 ≠ z2 → 0 < |.z1 - z2.|`. -/
theorem th103 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) (hne : z1 ≠ z2) :
    (∅ : TarskiSet.{u}) <ᵉ cnorm (VALUED_1.fsub z1 z2) :=
  ⟨th95 hn (fsub_mem_COMPLEXn hn h1 h2), fun h => hne ((th102 hn h1 h2).mp h.symm)⟩

/-- SEQ_4:104 (Th104) — `|.z1 - z2.| = |.z2 - z1.|`. -/
theorem th104 {n z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm (VALUED_1.fsub z1 z2) = cnorm (VALUED_1.fsub z2 z1) := by
  rw [← th71 hn h2 h1, th96 hn (fsub_mem_COMPLEXn hn h2 h1)]

/-- SEQ_4:105 (Th105) — `|.z1 - z2.| ≤ |.z1 - z.| + |.z - z2.|`. -/
theorem th105 {n z z1 z2 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz : z ∈ COMPLEXn n) (h1 : z1 ∈ COMPLEXn n) (h2 : z2 ∈ COMPLEXn n) :
    cnorm (VALUED_1.fsub z1 z2) ≤ᵉ cnorm (VALUED_1.fsub z1 z) +ᶜ cnorm (VALUED_1.fsub z z2) := by
  have heq : VALUED_1.fsub z1 z2 = VALUED_1.fadd (VALUED_1.fsub z1 z) (VALUED_1.fsub z z2) := by
    rw [th76 hn (fsub_mem_COMPLEXn hn h1 hz) hz h2, ← th81 hn h1 hz]
  rw [heq]
  exact th98 hn (fsub_mem_COMPLEXn hn h1 hz) (fsub_mem_COMPLEXn hn hz h2)


/-! ## Open/Closed Sets, Balls, and Distances in `COMPLEX n` (`th106`–`th132`) -/

/-- SEQ_4:def 14 — `A` is open in `COMPLEX n`. -/
def isOpen (n A : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ COMPLEXn n → x ∈ A →
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ z, z ∈ COMPLEXn n → cnorm z <ᵉ r → VALUED_1.fadd x z ∈ A

/-- SEQ_4:def 15 — `A` is closed in `COMPLEX n`. -/
def isClosed (n A : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ COMPLEXn n →
    (∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ z, z ∈ COMPLEXn n ∧ cnorm z <ᵉ r ∧ VALUED_1.fadd x z ∈ A) →
    x ∈ A

/-- SEQ_4:106 — `{}` is open in `COMPLEX n`. -/
theorem th106 {n A : TarskiSet.{u}} (h : A = ∅) : isOpen n A := by
  intro x _ hx; rw [h] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim

/-- SEQ_4:107 — `COMPLEX n` is open in `COMPLEX n`. -/
theorem th107 {n A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (h : A = COMPLEXn n) : isOpen n A := by
  intro x hx _
  refine ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun z hz _ => ?_⟩
  rw [h]; exact fadd_mem_COMPLEXn hn hx hz

/-- SEQ_4:108 — arbitrary union of open sets in `COMPLEX n` is open. -/
theorem th108 {n AA A : TarskiSet.{u}} (hopen : ∀ B, B ∈ AA → B ⊆ COMPLEXn n ∧ isOpen n B)
    (hA : A = TARSKI.union AA) : isOpen n A := by
  intro x hx hxA
  rw [hA] at hxA
  obtain ⟨B, hxB, hBAA⟩ := (TARSKI.union_iff AA x).mp hxA
  obtain ⟨r, hr, hr0, hball⟩ := (hopen B hBAA).2 x hx hxB
  refine ⟨r, hr, hr0, fun z hz hzr => ?_⟩
  rw [hA]
  exact (TARSKI.union_iff AA _).mpr ⟨B, hball z hz hzr, hBAA⟩

/-- SEQ_4:109 — intersection of two open sets in `COMPLEX n` is open. -/
theorem th109 {n A B C : TarskiSet.{u}} (hA : isOpen n A) (hB : isOpen n B) (hC : C = A ∩ B) :
    isOpen n C := by
  intro x hx hxC
  rw [hC] at hxC
  obtain ⟨hxA, hxB⟩ := (XBOOLE_0.def4 A B x).mp hxC
  obtain ⟨r1, hr1, hr10, hb1⟩ := hA x hx hxA
  obtain ⟨r2, hr2, hr20, hb2⟩ := hB x hx hxB
  rcases le_total_r hr1 hr2 with hle | hle
  · refine ⟨r1, hr1, hr10, fun z hz hzr => ?_⟩
    rw [hC]
    exact (XBOOLE_0.def4 A B _).mpr ⟨hb1 z hz hzr, hb2 z hz (lt_of_lt_of_le (cnorm_isReal z) hr1 hr2 hzr hle)⟩
  · refine ⟨r2, hr2, hr20, fun z hz hzr => ?_⟩
    rw [hC]
    exact (XBOOLE_0.def4 A B _).mpr ⟨hb1 z hz (lt_of_lt_of_le (cnorm_isReal z) hr2 hr1 hzr hle), hb2 z hz hzr⟩

/-- SEQ_4:def 16 — `Ball(x, r) = { z ∈ COMPLEX n : |.z - x.| < r }`. -/
noncomputable def Ball (n x r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (COMPLEXn n) (fun z => cnorm (VALUED_1.fsub z x) <ᵉ r))

theorem mem_Ball {n x r z : TarskiSet.{u}} :
    z ∈ Ball n x r ↔ z ∈ COMPLEXn n ∧ cnorm (VALUED_1.fsub z x) <ᵉ r :=
  Classical.choose_spec (XBOOLE_0.sch_separation (COMPLEXn n) (fun z => cnorm (VALUED_1.fsub z x) <ᵉ r)) z

theorem Ball_sub {n x r : TarskiSet.{u}} : Ball n x r ⊆ COMPLEXn n :=
  fun _ hz => (mem_Ball.mp hz).1

/-- SEQ_4:110 (Th110) — `z ∈ Ball(x, r) ↔ |.x - z.| < r`. -/
theorem th110 {n x r z : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hz : z ∈ COMPLEXn n) :
    z ∈ Ball n x r ↔ cnorm (VALUED_1.fsub x z) <ᵉ r := by
  rw [mem_Ball, th104 hn hz hx]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- SEQ_4:111 — `0 < r → x ∈ Ball(x, r)`. -/
theorem th111 {n x r : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) : x ∈ Ball n x r := by
  refine (th110 hn hx hx).mpr ?_
  rw [(th102 hn hx hx).mpr rfl]; exact hr0

/-- SEQ_4:112 — `Ball(z1, r1)` is open. -/
theorem th112 {n z1 r1 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hz1 : z1 ∈ COMPLEXn n) (hr1 : XREAL_0.isReal r1) : isOpen n (Ball n z1 r1) := by
  intro x hx hxB
  have hlt : cnorm (VALUED_1.fsub z1 x) <ᵉ r1 := (th110 hn hz1 hx).mp hxB
  have hdR := cnorm_isReal (VALUED_1.fsub z1 x)
  let r := r1 -ᶜ cnorm (VALUED_1.fsub z1 x)
  have hrR : XREAL_0.isReal r := sub_isReal hr1 hdR
  have hr0 : (∅ : TarskiSet.{u}) <ᵉ r := XREAL_1.th50 hdR hr1 hlt
  refine ⟨r, hrR, hr0, fun z hz hzr => ?_⟩
  refine (th110 hn hz1 (fadd_mem_COMPLEXn hn hx hz)).mpr ?_
  have hadd : cnorm z +ᶜ cnorm (VALUED_1.fsub z1 x) <ᵉ r1 := by
    have h := XREAL_1.th8 (cnorm_isReal z) hrR hdR hdR hzr (le_refl_r hdR)
    rwa [sub_add_cancel (rc hr1) (rc hdR)] at h
  have htri : cnorm (VALUED_1.fsub z1 (VALUED_1.fadd x z)) ≤ᵉ cnorm z +ᶜ cnorm (VALUED_1.fsub z1 x) := by
    rw [← th75 hn hz1 hx hz, XCMPLX_0.add_comm (rc (cnorm_isReal z)) (rc hdR)]
    exact th99 hn (fsub_mem_COMPLEXn hn hz1 hx) hz
  exact lt_of_le_of_lt (cnorm_isReal _) (add_isReal (cnorm_isReal z) hdR) hr1 htri hadd

/-- Helper set `{ |.x - z.| : z ∈ A }`. -/
noncomputable def distPointSetImg (x A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.REAL (fun r => ∃ z, z ∈ A ∧ r = cnorm (VALUED_1.fsub x z)))

theorem mem_distPointSetImg {x A r : TarskiSet.{u}} :
    r ∈ distPointSetImg x A ↔ ∃ z, z ∈ A ∧ r = cnorm (VALUED_1.fsub x z) := by
  unfold distPointSetImg
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.REAL
    (fun r => ∃ z, z ∈ A ∧ r = cnorm (VALUED_1.fsub x z))) r
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨z, hz, heq⟩ => ⟨heq ▸ cnorm_isReal _, z, hz, heq⟩⟩

theorem distPointSetImg_realMembered (x A : TarskiSet.{u}) :
    MEMBERED.isRealMembered (distPointSetImg x A) := fun _ hr => by
  obtain ⟨_, _, rfl⟩ := mem_distPointSetImg.mp hr; exact cnorm_isReal _

/-- SEQ_4:def 17 — `dist(x, A) = lower_bound { |.x - z.| : z ∈ A }`. -/
noncomputable def distPointSet (x A : TarskiSet.{u}) : TarskiSet.{u} :=
  lowerBound (distPointSetImg x A)

theorem def17 {x A X : TarskiSet.{u}} (hX : X = distPointSetImg x A) :
    distPointSet x A = lowerBound X := by rw [hX]; rfl

/-- SEQ_4:def 18 — `Ball(A, r) = { z ∈ COMPLEX n : dist(z, A) < r }`. -/
noncomputable def BallSet (n A r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (COMPLEXn n) (fun z => distPointSet z A <ᵉ r))

theorem mem_BallSet {n A r z : TarskiSet.{u}} :
    z ∈ BallSet n A r ↔ z ∈ COMPLEXn n ∧ distPointSet z A <ᵉ r :=
  Classical.choose_spec (XBOOLE_0.sch_separation (COMPLEXn n) (fun z => distPointSet z A <ᵉ r)) z

/-- SEQ_4:113 (Th113) — lower bound of nonempty subset of REAL. -/
theorem th113 {X r : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hne : X ≠ ∅)
    (hr : XREAL_0.isReal r) (hlb : ∀ r', r' ∈ X → r ≤ᵉ r') : r ≤ᵉ lowerBound X :=
  th43 hX hne hr hlb

private theorem distPointSetImg_nonempty {x A : TarskiSet.{u}} (hne : A ≠ ∅) :
    distPointSetImg x A ≠ ∅ := by
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne
  intro h
  have hm : cnorm (VALUED_1.fsub x z) ∈ distPointSetImg x A := mem_distPointSetImg.mpr ⟨z, hz, rfl⟩
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem distPointSetImg_boundedBelow {n x A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) : XXREAL_2.isBoundedBelow (distPointSetImg x A) := by
  refine ⟨∅, zero_isReal, XREAL_0.real_isExtReal zero_isReal, fun r hr => ?_⟩
  obtain ⟨z, hzA, rfl⟩ := mem_distPointSetImg.mp hr
  exact th95 hn (fsub_mem_COMPLEXn hn hx (hA z hzA))

theorem distPointSet_isReal {n x A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hne : A ≠ ∅) : XREAL_0.isReal (distPointSet x A) :=
  XXREAL_2.inf_isReal (distPointSetImg_realMembered x A) (distPointSetImg_nonempty hne)
    (distPointSetImg_boundedBelow hn hx hA)

/-- SEQ_4:114 (Th114) — `A ≠ {} → 0 ≤ dist(x, A)`. -/
theorem th114 {n x A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hne : A ≠ ∅) : (∅ : TarskiSet.{u}) ≤ᵉ distPointSet x A :=
  th113 (distPointSetImg_realMembered x A) (distPointSetImg_nonempty hne) zero_isReal fun r hr => by
    obtain ⟨z, hzA, rfl⟩ := mem_distPointSetImg.mp hr
    exact th95 hn (fsub_mem_COMPLEXn hn hx (hA z hzA))

/-- SEQ_4:115 (Th115) — `A ≠ {} → dist(x + z, A) ≤ dist(x, A) + |.z.|`. -/
theorem th115 {n x z A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hz : z ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hne : A ≠ ∅) :
    distPointSet (VALUED_1.fadd x z) A ≤ᵉ distPointSet x A +ᶜ cnorm z := by
  have hxz := fadd_mem_COMPLEXn hn hx hz
  have hdx := distPointSet_isReal hn hx hA hne
  have hdxz := distPointSet_isReal hn hxz hA hne
  have hsub_le : distPointSet (VALUED_1.fadd x z) A -ᶜ cnorm z ≤ᵉ distPointSet x A := by
    refine th113 (distPointSetImg_realMembered x A) (distPointSetImg_nonempty hne)
      (sub_isReal hdxz (cnorm_isReal z)) fun r' hr' => ?_
    obtain ⟨z3, hz3A, rfl⟩ := mem_distPointSetImg.mp hr'
    have hz3 := hA z3 hz3A
    have htri : cnorm (VALUED_1.fsub (VALUED_1.fadd x z) z3) ≤ᵉ cnorm (VALUED_1.fsub x z3) +ᶜ cnorm z := by
      rw [← th78 hn hx hz3 hz]
      exact th98 hn (fsub_mem_COMPLEXn hn hx hz3) hz
    have hinf : distPointSet (VALUED_1.fadd x z) A ≤ᵉ cnorm (VALUED_1.fsub (VALUED_1.fadd x z) z3) :=
      XXREAL_2.th3 (realMembered_ext (distPointSetImg_realMembered _ A))
        (mem_distPointSetImg.mpr ⟨z3, hz3A, rfl⟩)
    have hle : distPointSet (VALUED_1.fadd x z) A ≤ᵉ cnorm z +ᶜ cnorm (VALUED_1.fsub x z3) := by
      rw [XCMPLX_0.add_comm (rc (cnorm_isReal z)) (rc (cnorm_isReal _))]
      exact le_trans_r hdxz (cnorm_isReal _) (add_isReal (cnorm_isReal _) (cnorm_isReal z)) hinf htri
    exact (XREAL_1.th20 hdxz (cnorm_isReal z) (cnorm_isReal _)).mp hle
  rw [XCMPLX_0.add_comm (rc hdx) (rc (cnorm_isReal z))]
  exact (XREAL_1.th20 hdxz (cnorm_isReal z) hdx).mpr hsub_le

/-- SEQ_4:116 (Th116) — `x ∈ A → dist(x, A) = 0`. -/
theorem th116 {n x A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hxA : x ∈ A) : distPointSet x A = ∅ := by
  have hne : A ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxA)
  have h0mem : (∅ : TarskiSet.{u}) ∈ distPointSetImg x A :=
    mem_distPointSetImg.mpr ⟨x, hxA, ((th102 hn hx hx).mpr rfl).symm⟩
  have hle0 : distPointSet x A ≤ᵉ ∅ :=
    XXREAL_2.th3 (realMembered_ext (distPointSetImg_realMembered x A)) h0mem
  exact le_antisymm_r (distPointSet_isReal hn hx hA hne) zero_isReal hle0 (th114 hn hx hA hne)

/-- SEQ_4:117 — `x ∉ A ∧ A ≠ {} ∧ A is closed → 0 < dist(x, A)`. -/
theorem th117 {n x A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hxA : x ∉ A) (hne : A ≠ ∅) (hcl : isClosed n A) :
    (∅ : TarskiSet.{u}) <ᵉ distPointSet x A := by
  refine ⟨th114 hn hx hA hne, fun h0 => hxA (hcl x hx fun r hr hr0 => ?_)⟩
  have hbb := distPointSetImg_boundedBelow hn hx hA
  obtain ⟨d, hd, hdlt⟩ := inf_approx (distPointSetImg_realMembered x A) (distPointSetImg_nonempty hne) hbb r hr hr0
  have hdlt' : d <ᵉ r := by
    have hdeq : XXREAL_2.inf (distPointSetImg x A) = ∅ := h0.symm
    rw [hdeq, XCMPLX_0.add_comm (rc zero_isReal) (rc hr), add_zero_c (rc hr)] at hdlt
    exact hdlt
  obtain ⟨z1, hz1A, rfl⟩ := mem_distPointSetImg.mp hd
  have hz1 := hA z1 hz1A
  refine ⟨VALUED_1.fsub z1 x, fsub_mem_COMPLEXn hn hz1 hx, ?_, ?_⟩
  · rwa [th104 hn hz1 hx]
  · rw [th80 hn hx hz1]; exact hz1A

/-- SEQ_4:118 — `A ≠ {} → dist(z1, A) ≤ |.z1 - x.| + dist(x, A)`. -/
theorem th118 {n x z1 A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hz1 : z1 ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hne : A ≠ ∅) :
    distPointSet z1 A ≤ᵉ cnorm (VALUED_1.fsub z1 x) +ᶜ distPointSet x A := by
  have h := th115 hn hx (fsub_mem_COMPLEXn hn hz1 hx) hA hne
  rw [th80 hn hx hz1, XCMPLX_0.add_comm (rc (distPointSet_isReal hn hx hA hne)) (rc (cnorm_isReal _))] at h
  exact h

/-- SEQ_4:119 (Th119) — `z ∈ Ball(A, r) ↔ dist(z, A) < r`. -/
theorem th119 {n A r z : TarskiSet.{u}} (hz : z ∈ COMPLEXn n) :
    z ∈ BallSet n A r ↔ distPointSet z A <ᵉ r := by
  rw [mem_BallSet]; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- SEQ_4:120 (Th120) — `0 < r ∧ x ∈ A → x ∈ Ball(A, r)`. -/
theorem th120 {n A r x : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) (hxA : x ∈ A) :
    x ∈ BallSet n A r := by
  have hx := hA x hxA
  refine (th119 hx).mpr ?_
  rw [th116 hn hx hA hxA]; exact hr0

/-- SEQ_4:121 — `0 < r → A ⊆ Ball(A, r)`. -/
theorem th121 {n A r : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) : A ⊆ BallSet n A r :=
  fun _ hx => th120 hn hA hr0 hx

/-- SEQ_4:122 — `A ≠ {} → Ball(A, r1)` is open. -/
theorem th122 {n A r1 : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hne : A ≠ ∅) (hr1 : XREAL_0.isReal r1) : isOpen n (BallSet n A r1) := by
  intro x hx hxB
  have hlt : distPointSet x A <ᵉ r1 := (th119 hx).mp hxB
  have hdx := distPointSet_isReal hn hx hA hne
  let r := r1 -ᶜ distPointSet x A
  have hrR : XREAL_0.isReal r := sub_isReal hr1 hdx
  have hr0 : (∅ : TarskiSet.{u}) <ᵉ r := XREAL_1.th50 hdx hr1 hlt
  refine ⟨r, hrR, hr0, fun z hz hzr => ?_⟩
  refine (th119 (fadd_mem_COMPLEXn hn hx hz)).mpr ?_
  have hadd : distPointSet x A +ᶜ cnorm z <ᵉ r1 := by
    have h := XREAL_1.th8 (cnorm_isReal z) hrR hdx hdx hzr (le_refl_r hdx)
    rw [sub_add_cancel (rc hr1) (rc hdx), XCMPLX_0.add_comm (rc (cnorm_isReal z)) (rc hdx)] at h
    exact h
  exact lt_of_le_of_lt (distPointSet_isReal hn (fadd_mem_COMPLEXn hn hx hz) hA hne)
    (add_isReal hdx (cnorm_isReal z)) hr1 (th115 hn hx hz hA hne) hadd

/-- Helper set `{ |.x - z.| : x ∈ A ∧ z ∈ B }`. -/
noncomputable def distSetSetImg (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.REAL
    (fun r => ∃ x z, x ∈ A ∧ z ∈ B ∧ r = cnorm (VALUED_1.fsub x z)))

theorem mem_distSetSetImg {A B r : TarskiSet.{u}} :
    r ∈ distSetSetImg A B ↔ ∃ x z, x ∈ A ∧ z ∈ B ∧ r = cnorm (VALUED_1.fsub x z) := by
  unfold distSetSetImg
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.REAL
    (fun r => ∃ x z, x ∈ A ∧ z ∈ B ∧ r = cnorm (VALUED_1.fsub x z))) r
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨x, z, hx, hz, heq⟩ => ⟨heq ▸ cnorm_isReal _, x, z, hx, hz, heq⟩⟩

theorem distSetSetImg_realMembered (A B : TarskiSet.{u}) :
    MEMBERED.isRealMembered (distSetSetImg A B) := fun _ hr => by
  obtain ⟨_, _, _, _, rfl⟩ := mem_distSetSetImg.mp hr; exact cnorm_isReal _

/-- SEQ_4:def 19 — `dist(A, B) = lower_bound { |.x - z.| : x ∈ A ∧ z ∈ B }`. -/
noncomputable def distSetSet (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  lowerBound (distSetSetImg A B)

theorem def19 {A B X : TarskiSet.{u}} (hX : X = distSetSetImg A B) :
    distSetSet A B = lowerBound X := by rw [hX]; rfl

private theorem mem_cplxAddSet_real {X Y z : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL) :
    z ∈ MEMBER_1.cplxAddSet X Y ↔ ∃ x y, x ∈ X ∧ y ∈ Y ∧ z = x +ᶜ y := by
  constructor
  · intro hz
    unfold MEMBER_1.cplxAddSet MEMBER_1.img2 at hz
    have hspec := (Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.COMPLEX
      (fun w => ∃ x y, x ∈ NUMBERS.COMPLEX ∧ y ∈ NUMBERS.COMPLEX ∧ x ∈ X ∧ y ∈ Y ∧ w = XCMPLX_0.add x y)) z).mp hz
    obtain ⟨_, x, y, _, _, hx, hy, rfl⟩ := hspec
    exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact MEMBER_1.th46 (rc (hX x hx)) (rc (hY y hy)) hx hy

/-- SEQ_4:123 — `X ≠ {} ∧ Y ≠ {} → X ++ Y ≠ {}`. -/
theorem th123 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (hXne : X ≠ ∅) (hYne : Y ≠ ∅) : MEMBER_1.cplxAddSet X Y ≠ ∅ :=
  MEMBER_1.cplxAddSet_nonempty (fun x hx => rc (hX x hx)) (fun y hy => rc (hY y hy)) hXne hYne

/-- SEQ_4:124 (Th124) — `X` and `Y` bounded below implies `X ++ Y` bounded below. -/
theorem th124 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (hXb : XXREAL_2.isBoundedBelow X) (hYb : XXREAL_2.isBoundedBelow Y) :
    XXREAL_2.isBoundedBelow (MEMBER_1.cplxAddSet X Y) := by
  obtain ⟨r1, hr1, _, h1⟩ := hXb
  obtain ⟨r2, hr2, _, h2⟩ := hYb
  refine ⟨r1 +ᶜ r2, add_isReal hr1 hr2, XREAL_0.real_isExtReal (add_isReal hr1 hr2), fun z hz => ?_⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cplxAddSet_real hX hY).mp hz
  exact XREAL_1.th7 hr1 (hX x hx) hr2 (hY y hy) (h1 x hx) (h2 y hy)

/-- SEQ_4:125 (Th125) — `lower_bound (X ++ Y) = lower_bound X + lower_bound Y`. -/
theorem th125 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (hXne : X ≠ ∅) (hXb : XXREAL_2.isBoundedBelow X)
    (hYne : Y ≠ ∅) (hYb : XXREAL_2.isBoundedBelow Y) :
    lowerBound (MEMBER_1.cplxAddSet X Y) = lowerBound X +ᶜ lowerBound Y := by
  have hXYR : MEMBERED.isRealMembered (MEMBER_1.cplxAddSet X Y) := MEMBER_1.cplxAddSet_real hX hY
  have hXYne := th123 hX hY hXne hYne
  have hXYb := th124 hX hY hXb hYb
  have hix := XXREAL_2.inf_isReal hX hXne hXb
  have hiy := XXREAL_2.inf_isReal hY hYne hYb
  have hixy := XXREAL_2.inf_isReal hXYR hXYne hXYb
  have hge : lowerBound X +ᶜ lowerBound Y ≤ᵉ lowerBound (MEMBER_1.cplxAddSet X Y) := by
    refine th43 hXYR hXYne (add_isReal hix hiy) fun z hz => ?_
    obtain ⟨x, y, hx, hy, rfl⟩ := (mem_cplxAddSet_real hX hY).mp hz
    exact XREAL_1.th7 hix (hX x hx) hiy (hY y hy)
      (XXREAL_2.th3 (realMembered_ext hX) hx) (XXREAL_2.th3 (realMembered_ext hY) hy)
  have hle : lowerBound (MEMBER_1.cplxAddSet X Y) ≤ᵉ lowerBound X +ᶜ lowerBound Y := by
    refine le_of_not_lt hixy (add_isReal hix hiy) fun hlt => ?_
    let eps := (lowerBound (MEMBER_1.cplxAddSet X Y) -ᶜ (lowerBound X +ᶜ lowerBound Y)) /ᶜ XCMPLX_1.two
    have hdiffR := sub_isReal hixy (add_isReal hix hiy)
    have hdiff0 : (∅ : TarskiSet.{u}) <ᵉ lowerBound (MEMBER_1.cplxAddSet X Y) -ᶜ (lowerBound X +ᶜ lowerBound Y) :=
      XREAL_1.th50 (add_isReal hix hiy) hixy hlt
    have hepsR : XREAL_0.isReal eps := XREAL_0.div_isReal hdiffR two_isReal
    have heps0 : (∅ : TarskiSet.{u}) <ᵉ eps := XREAL_1.th215 hdiffR hdiff0
    obtain ⟨x, hx, hxlt⟩ := inf_approx hX hXne hXb eps hepsR heps0
    obtain ⟨y, hy, hylt⟩ := inf_approx hY hYne hYb eps hepsR heps0
    have hsum : x +ᶜ y <ᵉ (lowerBound X +ᶜ eps) +ᶜ (lowerBound Y +ᶜ eps) :=
      XREAL_1.th8 (hX x hx) (add_isReal hix hepsR) (hY y hy) (add_isReal hiy hepsR) hxlt hylt.1
    have hrhs : (lowerBound X +ᶜ eps) +ᶜ (lowerBound Y +ᶜ eps) = lowerBound (MEMBER_1.cplxAddSet X Y) := by
      calc (lowerBound X +ᶜ eps) +ᶜ (lowerBound Y +ᶜ eps)
          = lowerBound X +ᶜ (eps +ᶜ (lowerBound Y +ᶜ eps)) := (XCMPLX_1.th1 (rc hix) (rc hepsR) (rc (add_isReal hiy hepsR))).symm
        _ = lowerBound X +ᶜ (lowerBound Y +ᶜ (eps +ᶜ eps)) := by
            rw [show lowerBound Y = XXREAL_2.inf Y from rfl,
              XCMPLX_1.th1 (rc hepsR) (rc hiy) (rc hepsR),
              XCMPLX_0.add_comm (rc hepsR) (rc hiy),
              ← XCMPLX_1.th1 (rc hiy) (rc hepsR) (rc hepsR)]
        _ = (lowerBound X +ᶜ lowerBound Y) +ᶜ (eps +ᶜ eps) := XCMPLX_1.th1 (rc hix) (rc hiy) (rc (add_isReal hepsR hepsR))
        _ = (lowerBound X +ᶜ lowerBound Y) +ᶜ (lowerBound (MEMBER_1.cplxAddSet X Y) -ᶜ (lowerBound X +ᶜ lowerBound Y)) := by
            have h65 := XCMPLX_1.th65 (rc hdiffR)
            show (lowerBound X +ᶜ lowerBound Y) +ᶜ (eps +ᶜ eps) = _
            exact congrArg (fun t => (lowerBound X +ᶜ lowerBound Y) +ᶜ t) h65
        _ = lowerBound (MEMBER_1.cplxAddSet X Y) := by
            show (XXREAL_2.inf X +ᶜ XXREAL_2.inf Y) +ᶜ (XXREAL_2.inf (MEMBER_1.cplxAddSet X Y) -ᶜ (XXREAL_2.inf X +ᶜ XXREAL_2.inf Y)) = XXREAL_2.inf (MEMBER_1.cplxAddSet X Y)
            rw [XCMPLX_0.add_comm (rc (add_isReal hix hiy)) (rc hdiffR), sub_add_cancel (rc hixy) (rc (add_isReal hix hiy))]
    rw [hrhs] at hsum
    have hmem : x +ᶜ y ∈ MEMBER_1.cplxAddSet X Y := (mem_cplxAddSet_real hX hY).mpr ⟨x, y, hx, hy, rfl⟩
    have hge' : lowerBound (MEMBER_1.cplxAddSet X Y) ≤ᵉ x +ᶜ y := XXREAL_2.th3 (realMembered_ext hXYR) hmem
    exact hsum.2 (le_antisymm_r (add_isReal (hX x hx) (hY y hy)) hixy hsum.1 hge')
  exact le_antisymm_r hixy (add_isReal hix hiy) hle hge

/-- SEQ_4:126 (Th126) — comparison of lower bounds via domination. -/
theorem th126 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (hYb : XXREAL_2.isBoundedBelow Y) (hXne : X ≠ ∅)
    (hdom : ∀ r, r ∈ X → ∃ r1, r1 ∈ Y ∧ r1 ≤ᵉ r) : lowerBound Y ≤ᵉ lowerBound X := by
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
  obtain ⟨y0, hy0, _⟩ := hdom x0 hx0
  have hYne : Y ≠ ∅ := fun h => (XBOOLE_0.empty_iff y0).mp (h ▸ hy0)
  have hiy := XXREAL_2.inf_isReal hY hYne hYb
  refine th43 hX hXne hiy fun r hr => ?_
  obtain ⟨r1, hr1, hle⟩ := hdom r hr
  exact le_trans_r hiy (hY r1 hr1) (hX r hr) (XXREAL_2.th3 (realMembered_ext hY) hr1) hle

private theorem distSetSetImg_nonempty {A B : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ≠ ∅) :
    distSetSetImg A B ≠ ∅ := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hA
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hB
  intro h
  have hm : cnorm (VALUED_1.fsub x z) ∈ distSetSetImg A B := mem_distSetSetImg.mpr ⟨x, z, hx, hz, rfl⟩
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem distSetSetImg_boundedBelow {n A B : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hB : B ⊆ COMPLEXn n) : XXREAL_2.isBoundedBelow (distSetSetImg A B) := by
  refine ⟨∅, zero_isReal, XREAL_0.real_isExtReal zero_isReal, fun r hr => ?_⟩
  obtain ⟨x, z, hx, hz, rfl⟩ := mem_distSetSetImg.mp hr
  exact th95 hn (fsub_mem_COMPLEXn hn (hA x hx) (hB z hz))

/-- SEQ_4:127 (Th127) — `A ≠ {} ∧ B ≠ {} → 0 ≤ dist(A, B)`. -/
theorem th127 {n A B : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hB : B ⊆ COMPLEXn n) (hAne : A ≠ ∅) (hBne : B ≠ ∅) :
    (∅ : TarskiSet.{u}) ≤ᵉ distSetSet A B :=
  th113 (distSetSetImg_realMembered A B) (distSetSetImg_nonempty hAne hBne) zero_isReal fun r hr => by
    obtain ⟨x, z, hx, hz, rfl⟩ := mem_distSetSetImg.mp hr
    exact th95 hn (fsub_mem_COMPLEXn hn (hA x hx) (hB z hz))

/-- SEQ_4:128 — `dist(A, B) = dist(B, A)`. -/
theorem th128 {n A B : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hB : B ⊆ COMPLEXn n) : distSetSet A B = distSetSet B A := by
  unfold distSetSet
  congr 1
  refine eq_of_mem fun r => ?_
  rw [mem_distSetSetImg, mem_distSetSetImg]
  constructor
  · rintro ⟨x, z, hx, hz, rfl⟩
    exact ⟨z, x, hz, hx, th104 hn (hA x hx) (hB z hz)⟩
  · rintro ⟨z, x, hz, hx, rfl⟩
    exact ⟨x, z, hx, hz, th104 hn (hB z hz) (hA x hx)⟩

/-- SEQ_4:129 (Th129) — `A ≠ {} ∧ B ≠ {} → dist(A, B) ≤ dist(x, A) + dist(x, B)`. -/
theorem th129 {n x A B : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hx : x ∈ COMPLEXn n) (hA : A ⊆ COMPLEXn n) (hB : B ⊆ COMPLEXn n)
    (hAne : A ≠ ∅) (hBne : B ≠ ∅) :
    distSetSet A B ≤ᵉ distPointSet x A +ᶜ distPointSet x B := by
  let X := distPointSetImg x A
  let Y := distPointSetImg x B
  have hXR := distPointSetImg_realMembered x A
  have hYR := distPointSetImg_realMembered x B
  have hXne := distPointSetImg_nonempty (x := x) hAne
  have hYne := distPointSetImg_nonempty (x := x) hBne
  have hXb := distPointSetImg_boundedBelow hn hx hA
  have hYb := distPointSetImg_boundedBelow hn hx hB
  have h1 := th125 hXR hYR hXne hXb hYne hYb
  have hdom : ∀ r, r ∈ MEMBER_1.cplxAddSet X Y → ∃ r1, r1 ∈ distSetSetImg A B ∧ r1 ≤ᵉ r := by
    intro r hr
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := (mem_cplxAddSet_real hXR hYR).mp hr
    obtain ⟨z1, hz1A, rfl⟩ := mem_distPointSetImg.mp hd1
    obtain ⟨z2, hz2B, rfl⟩ := mem_distPointSetImg.mp hd2
    refine ⟨cnorm (VALUED_1.fsub z1 z2), mem_distSetSetImg.mpr ⟨z1, z2, hz1A, hz2B, rfl⟩, ?_⟩
    rw [th104 hn hx (hA z1 hz1A)]
    exact th105 hn hx (hA z1 hz1A) (hB z2 hz2B)
  have h2 := th126 (MEMBER_1.cplxAddSet_real hXR hYR) (distSetSetImg_realMembered A B)
    (distSetSetImg_boundedBelow hn hA hB) (th123 hXR hYR hXne hYne) hdom
  rwa [h1] at h2

/-- SEQ_4:130 — `A meets B → dist(A, B) = 0`. -/
theorem th130 {n A B : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT)
    (hA : A ⊆ COMPLEXn n) (hB : B ⊆ COMPLEXn n) (hm : XBOOLE_0.meets A B) :
    distSetSet A B = ∅ := by
  obtain ⟨x, hxA, hxB⟩ := (XBOOLE_0.th3 A B).mp hm
  have hAne : A ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxA)
  have hBne : B ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxB)
  have h0mem : (∅ : TarskiSet.{u}) ∈ distSetSetImg A B :=
    mem_distSetSetImg.mpr ⟨x, x, hxA, hxB, ((th102 hn (hA x hxA) (hA x hxA)).mpr rfl).symm⟩
  have hle0 : distSetSet A B ≤ᵉ ∅ :=
    XXREAL_2.th3 (realMembered_ext (distSetSetImg_realMembered A B)) h0mem
  have hdR := XXREAL_2.inf_isReal (distSetSetImg_realMembered A B)
    (distSetSetImg_nonempty hAne hBne) (distSetSetImg_boundedBelow hn hA hB)
  exact le_antisymm_r hdR zero_isReal hle0 (th127 hn hA hB hAne hBne)

/-- SEQ_4:def 20 — `ComplexOpenSets(n) = { A ∈ bool (COMPLEX n) : A is open }`. -/
noncomputable def ComplexOpenSets (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (COMPLEXn n)) (fun A => isOpen n A))

/-- SEQ_4:131 — `A ∈ ComplexOpenSets n ↔ A is open` (for `A ⊆ COMPLEX n`). -/
theorem th131 {n A : TarskiSet.{u}} (hA : A ⊆ COMPLEXn n) :
    A ∈ ComplexOpenSets n ↔ isOpen n A := by
  unfold ComplexOpenSets
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool (COMPLEXn n)) (fun A => isOpen n A)) A
  rw [hspec]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr hA, h⟩⟩

/-- SEQ_4:132 — `A is closed ↔ (COMPLEX n \ A) is open`. -/
theorem th132 {n A : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (_hA : A ⊆ COMPLEXn n) :
    isClosed n A ↔ isOpen n (COMPLEXn n \ A) := by
  constructor
  · intro hcl x hx hxd
    have hxA : x ∉ A := ((XBOOLE_0.def5 (COMPLEXn n) A x).mp hxd).2
    have hex : ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        ∀ z, z ∈ COMPLEXn n → cnorm z <ᵉ r → VALUED_1.fadd x z ∉ A :=
      Classical.byContradiction fun hno => hxA (hcl x hx fun r hr hr0 =>
        Classical.byContradiction fun hno2 => hno ⟨r, hr, hr0, fun z hz hzr hmem => hno2 ⟨z, hz, hzr, hmem⟩⟩)
    obtain ⟨r, hr, hr0, hball⟩ := hex
    exact ⟨r, hr, hr0, fun z hz hzr => (XBOOLE_0.def5 (COMPLEXn n) A _).mpr
      ⟨fadd_mem_COMPLEXn hn hx hz, hball z hz hzr⟩⟩
  · intro hop x hx hlim
    refine Classical.byContradiction fun hxA => ?_
    have hxd : x ∈ COMPLEXn n \ A := (XBOOLE_0.def5 (COMPLEXn n) A x).mpr ⟨hx, hxA⟩
    obtain ⟨r, hr, hr0, hball⟩ := hop x hx hxd
    obtain ⟨z, hz, hzr, hmem⟩ := hlim r hr hr0
    exact ((XBOOLE_0.def5 (COMPLEXn n) A _).mp (hball z hz hzr)).2 hmem


--- ============================================================================
-- Finite subsets of REAL, increasing FinSequences, Incr, union bounds (133–144)
-- ============================================================================

/-- Helper: `upperBound` and `lowerBound` of a singleton `{x}` of a real number. -/
private theorem singleton_bounds {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XXREAL_2.isBoundedAbove (TARSKI.singleton x) ∧ upperBound (TARSKI.singleton x) = x ∧
    XXREAL_2.isBoundedBelow (TARSKI.singleton x) ∧ lowerBound (TARSKI.singleton x) = x := by
  have hxE := XXREAL_0.real_isExtReal hx
  have hR : MEMBERED.isRealMembered (TARSKI.singleton x) := fun z hz =>
    (TARSKI.def1 _ _).mp hz ▸ hx
  have hXe : MEMBERED.isExtRealMembered (TARSKI.singleton x) := fun z hz =>
    XXREAL_0.real_isExtReal (hR z hz)
  have hub : XXREAL_2.isUpperBound (TARSKI.singleton x) x :=
    ⟨hxE, fun z hz => by rw [(TARSKI.def1 _ _).mp hz]; exact XXREAL_0.le_refl hxE⟩
  have hlb : XXREAL_2.isLowerBound (TARSKI.singleton x) x :=
    ⟨hxE, fun z hz => by rw [(TARSKI.def1 _ _).mp hz]; exact XXREAL_0.le_refl hxE⟩
  have hsup : upperBound (TARSKI.singleton x) = x :=
    XXREAL_0.th1 (XXREAL_2.sup_isExtReal _) hxE
      ((XXREAL_2.def3_spec hXe).2 x hub)
      ((XXREAL_2.def3_spec hXe).1.2 x ((TARSKI.def1 _ _).mpr rfl))
  have hinf : lowerBound (TARSKI.singleton x) = x :=
    XXREAL_0.th1 (XXREAL_2.inf_isExtReal _) hxE
      ((XXREAL_2.def4_spec hXe).1.2 x ((TARSKI.def1 _ _).mpr rfl))
      ((XXREAL_2.def4_spec hXe).2 x hlb)
  exact ⟨⟨x, hx, hub⟩, hsup, ⟨x, hx, hlb⟩, hinf⟩

/-- `SEQ_4:133` (`Th133`): every nonempty finite subset of `REAL` is bounded above and
    below and contains its `upperBound` and `lowerBound`. -/
theorem th133 {R : TarskiSet.{u}} (hR : R ⊆ NUMBERS.REAL) (hfin : FINSET_1.isFinite R)
    (hne : R ≠ ∅) :
    XXREAL_2.isBoundedAbove R ∧ upperBound R ∈ R ∧
    XXREAL_2.isBoundedBelow R ∧ lowerBound R ∈ R := by
  refine FINSET_1.sch_Finite
    (fun B => B ⊆ R → B ≠ ∅ → XXREAL_2.isBoundedAbove B ∧ upperBound B ∈ B ∧
      XXREAL_2.isBoundedBelow B ∧ lowerBound B ∈ B) hfin (fun _ h => (h rfl).elim) ?_ (fun _ hz => hz) hne
  intro x B hxR hBR ih _ _
  have hxReal : XREAL_0.isReal x := hR x hxR
  have hxE := XXREAL_0.real_isExtReal hxReal
  by_cases hB : B = ∅
  · have hBx : B ∪ TARSKI.singleton x = TARSKI.singleton x := by
      rw [hB]; apply TARSKI.th1; intro z
      rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff z).mp h0).elim) id, Or.inr⟩
    rw [hBx]
    obtain ⟨hba, hsup, hbb, hinf⟩ := singleton_bounds hxReal
    exact ⟨hba, hsup.symm ▸ (TARSKI.def1 _ _).mpr rfl, hbb, hinf.symm ▸ (TARSKI.def1 _ _).mpr rfl⟩
  · obtain ⟨_, huB, _, hlB⟩ := ih hBR hB
    have hBR' : MEMBERED.isRealMembered B := fun z hz => hR z (hBR z hz)
    have hBe : MEMBERED.isExtRealMembered B := fun z hz => XXREAL_0.real_isExtReal (hBR' z hz)
    have hBxR : MEMBERED.isRealMembered (B ∪ TARSKI.singleton x) := fun z hz => by
      rcases (XBOOLE_0.def3 _ _ _).mp hz with hzB | hzx
      · exact hBR' z hzB
      · rw [(TARSKI.def1 _ _).mp hzx]; exact hxReal
    have hBxe : MEMBERED.isExtRealMembered (B ∪ TARSKI.singleton x) :=
      fun z hz => XXREAL_0.real_isExtReal (hBxR z hz)
    have huR : XREAL_0.isReal (upperBound B) := hBR' _ huB
    have hlR : XREAL_0.isReal (lowerBound B) := hBR' _ hlB
    have hmax : ∃ u, u ∈ B ∪ TARSKI.singleton x ∧ XXREAL_2.isUpperBound (B ∪ TARSKI.singleton x) u := by
      rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal huR) hxE with hle | hle
      · refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), hxE, fun z hz => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hzB | hzx
        · exact le_trans_r (hBR' z hzB) huR hxReal ((XXREAL_2.def3_spec hBe).1.2 z hzB) hle
        · rw [(TARSKI.def1 _ _).mp hzx]; exact XXREAL_0.le_refl hxE
      · refine ⟨upperBound B, (XBOOLE_0.def3 _ _ _).mpr (Or.inl huB), XXREAL_0.real_isExtReal huR, fun z hz => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hzB | hzx
        · exact (XXREAL_2.def3_spec hBe).1.2 z hzB
        · rw [(TARSKI.def1 _ _).mp hzx]; exact hle
    obtain ⟨u, huMem, huUb⟩ := hmax
    have huEq : upperBound (B ∪ TARSKI.singleton x) = u :=
      XXREAL_0.th1 (XXREAL_2.sup_isExtReal _) (XXREAL_0.real_isExtReal (hBxR u huMem))
        ((XXREAL_2.def3_spec hBxe).2 u huUb)
        ((XXREAL_2.def3_spec hBxe).1.2 u huMem)
    have hmin : ∃ l, l ∈ B ∪ TARSKI.singleton x ∧ XXREAL_2.isLowerBound (B ∪ TARSKI.singleton x) l := by
      rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal hlR) hxE with hle | hle
      · refine ⟨lowerBound B, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hlB), XXREAL_0.real_isExtReal hlR, fun z hz => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hzB | hzx
        · exact (XXREAL_2.def4_spec hBe).1.2 z hzB
        · rw [(TARSKI.def1 _ _).mp hzx]; exact hle
      · refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), hxE, fun z hz => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hzB | hzx
        · exact le_trans_r hxReal hlR (hBR' z hzB) hle ((XXREAL_2.def4_spec hBe).1.2 z hzB)
        · rw [(TARSKI.def1 _ _).mp hzx]; exact XXREAL_0.le_refl hxE
    obtain ⟨l, hlMem, hlLb⟩ := hmin
    have hlEq : lowerBound (B ∪ TARSKI.singleton x) = l :=
      XXREAL_0.th1 (XXREAL_2.inf_isExtReal _) (XXREAL_0.real_isExtReal (hBxR l hlMem))
        ((XXREAL_2.def4_spec hBxe).1.2 l hlMem)
        ((XXREAL_2.def4_spec hBxe).2 l hlLb)
    exact ⟨⟨u, hBxR u huMem, huUb⟩, huEq ▸ huMem, ⟨l, hBxR l hlMem, hlLb⟩, hlEq ▸ hlMem⟩

/-- `SEQ_4:134`: `1 ≤ n ∧ n + 1 ≤ len f ↔ n ∈ dom f ∧ n + 1 ∈ dom f`. -/
theorem th134 {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hf : FINSEQ_1.isFinSequence f) :
    (FUNCT_3.one ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) ↔
    (n ∈ RELAT_1.dom f ∧ n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f) := by
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hlenR : XREAL_0.isReal (FINSEQ_1.len f) := nat_isReal (FINSEQ_1.len_isNatural hf)
  have hle1 : n ≤ᵉ n +ᶜ FUNCT_3.one := NAT_1.th11 hn one_isNatural
  rw [hdom, FINSEQ_1.th1 hn, FINSEQ_1.th1 hn1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, le_trans_r (nat_isReal hn) (nat_isReal hn1) hlenR hle1 h2⟩,
      ⟨le_trans_r one_isReal (nat_isReal hn) (nat_isReal hn1) h1 hle1, h2⟩⟩
  · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    exact ⟨h1, h2⟩

/-- `SEQ_4:135`: `1 ≤ n ∧ n + 2 ≤ len f ↔ n ∈ dom f ∧ n + 1 ∈ dom f ∧ n + 2 ∈ dom f`. -/
theorem th135 {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hf : FINSEQ_1.isFinSequence f) :
    (FUNCT_3.one ≤ᵉ n ∧ n +ᶜ XCMPLX_1.two ≤ᵉ FINSEQ_1.len f) ↔
    (n ∈ RELAT_1.dom f ∧ n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f ∧ n +ᶜ XCMPLX_1.two ∈ RELAT_1.dom f) := by
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm
  have htwo_eq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
    have h1 := NAT_1.th38 one_isNatural
    exact h1.trans rfl
  have htwoN : ORDINAL1.isNatural XCMPLX_1.two := htwo_eq ▸ NAT_1.add_isNatural one_isNatural one_isNatural
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn2 : ORDINAL1.isNatural (n +ᶜ XCMPLX_1.two) := NAT_1.add_isNatural hn htwoN
  have hlenR : XREAL_0.isReal (FINSEQ_1.len f) := nat_isReal (FINSEQ_1.len_isNatural hf)
  have hle01 : n ≤ᵉ n +ᶜ FUNCT_3.one := NAT_1.th11 hn one_isNatural
  have h12 : n +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one = n +ᶜ XCMPLX_1.two := by
    rw [← XCMPLX_1.th1 (rc (nat_isReal hn)) (rc one_isReal) (rc one_isReal), ← htwo_eq]
  have hle12 : n +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ XCMPLX_1.two := by
    rw [← h12]; exact NAT_1.th11 hn1 one_isNatural
  rw [hdom, FINSEQ_1.th1 hn, FINSEQ_1.th1 hn1, FINSEQ_1.th1 hn2]
  constructor
  · rintro ⟨h1, h2⟩
    have h02 := le_trans_r (nat_isReal hn) (nat_isReal hn1) (nat_isReal hn2) hle01 hle12
    exact ⟨⟨h1, le_trans_r (nat_isReal hn) (nat_isReal hn2) hlenR h02 h2⟩,
      ⟨le_trans_r one_isReal (nat_isReal hn) (nat_isReal hn1) h1 hle01,
       le_trans_r (nat_isReal hn1) (nat_isReal hn2) hlenR hle12 h2⟩,
      ⟨le_trans_r one_isReal (nat_isReal hn) (nat_isReal hn2) h1 h02, h2⟩⟩
  · rintro ⟨⟨h1, _⟩, _, ⟨_, h2⟩⟩
    exact ⟨h1, h2⟩

/-- `SEQ_4:136`: `(f1 ^ f2)/.(n + len f1) = f2/.n` for `1 ≤ n ≤ len f2`. -/
theorem th136 {D f1 f2 n : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hf1 : FINSEQ_1.isFinSequenceOf D f1) (hf2 : FINSEQ_1.isFinSequenceOf D f2)
    (hn : ORDINAL1.isNatural n) (h1 : FUNCT_3.one ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f2) :
    PARTFUN1.apply_at (FINSEQ_1.concat f1 f2) (n +ᶜ FINSEQ_1.len f1) = PARTFUN1.apply_at f2 n := by
  have hlen1 : ORDINAL1.isNatural (FINSEQ_1.len f1) := FINSEQ_1.len_isNatural hf1.1
  show FUNCT_1.apply (FINSEQ_1.concat f1 f2) (n +ᶜ FINSEQ_1.len f1) = FUNCT_1.apply f2 n
  rw [XCMPLX_0.add_comm (rc (nat_isReal hn)) (rc (nat_isReal hlen1))]
  exact FINSEQ_1.th65 hf1.1 hf2.1 hn h1 h2

/-- Helper: every element of `Seg n` is natural. -/
private theorem seg_mem_nat {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k := by
  unfold FINSEQ_1.Seg at hk
  have hspec := (Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.NAT
    (fun a => FUNCT_3.one ≤ᵉ a ∧ a ≤ᵉ n)) k).mp hk
  exact hspec.1

/-- Helper: every element of `dom f` of a `FinSequence` is natural. -/
private theorem finseq_dom_nat {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : k ∈ RELAT_1.dom f) : ORDINAL1.isNatural k :=
  seg_mem_nat ((FINSEQ_1.def3 hf).symm ▸ hk)

/-- `SEQ_4:137`: an increasing `FinSequence of REAL` is non-decreasing (`n ≤ m → v.n ≤ v.m`). -/
theorem th137 {v n m : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hinc : VALUED_0.isIncreasing v) (hn : n ∈ RELAT_1.dom v) (hm : m ∈ RELAT_1.dom v)
    (hle : n ≤ᵉ m) : FUNCT_1.apply v n ≤ᵉ FUNCT_1.apply v m := by
  have hnN := finseq_dom_nat hv.1 hn
  have hmN := finseq_dom_nat hv.1 hm
  by_cases heq : n = m
  · rw [heq]; exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal (hv.2 _ ((FUNCT_1.def3 hv.1.1.2).mpr ⟨m, hm, rfl⟩)))
  · exact (hinc n m (XXREAL_0.real_isExtReal (nat_isReal hnN))
      (XXREAL_0.real_isExtReal (nat_isReal hmN)) hn hm ⟨hle, heq⟩).1

/-- `SEQ_4:138` (`Th138`): an increasing `FinSequence of REAL` is one-to-one. -/
theorem th138 {v n m : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hinc : VALUED_0.isIncreasing v) (hn : n ∈ RELAT_1.dom v) (hm : m ∈ RELAT_1.dom v)
    (hne : n ≠ m) : FUNCT_1.apply v n ≠ FUNCT_1.apply v m := by
  have hnE := XXREAL_0.real_isExtReal (nat_isReal (finseq_dom_nat hv.1 hn))
  have hmE := XXREAL_0.real_isExtReal (nat_isReal (finseq_dom_nat hv.1 hm))
  rcases XXREAL_0.le_connected hnE hmE with hle | hle
  · exact (hinc n m hnE hmE hn hm ⟨hle, hne⟩).2
  · exact Ne.symm (hinc m n hmE hnE hm hn ⟨hle, Ne.symm hne⟩).2

/-- `SEQ_4:139` (`Th139`): restriction of an increasing `FinSequence of REAL` to `Seg n` is increasing. -/
theorem th139 {v v1 n : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hinc : VALUED_0.isIncreasing v) (hv1 : v1 = RELAT_1.restrict v (FINSEQ_1.Seg n)) :
    VALUED_0.isIncreasing v1 := by
  intro e1 e2 he1 he2 hd1 hd2 hlt
  rw [hv1] at hd1 hd2 ⊢
  have hdom := RELAT_1.th61 (R := v) (X := FINSEQ_1.Seg n)
  rw [hdom] at hd1 hd2
  have h1 := (XBOOLE_0.def4 _ _ _).mp hd1
  have h2 := (XBOOLE_0.def4 _ _ _).mp hd2
  rw [FUNCT_1.th49 hv.1.1.2 h1.2, FUNCT_1.th49 hv.1.1.2 h2.2]
  exact hinc e1 e2 he1 he2 h1.1 h2.1 hlt

/-- Helper: `rng (singletonSeq x) = {x}`. -/
private theorem singletonSeq_rng (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  apply TARSKI.th1; intro y; rw [FUNCT_1.def3 hs.1.2, TARSKI.def1]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [(FINSEQ_1.def8 x).1, FINSEQ_1.th2.1, TARSKI.def1] at hi
    rw [hi]; exact (FINSEQ_1.def8 x).2
  · intro hy; rw [hy]
    refine ⟨FUNCT_3.one, ?_, ((FINSEQ_1.def8 x).2).symm⟩
    rw [(FINSEQ_1.def8 x).1, FINSEQ_1.th2.1, TARSKI.def1]

/-- Helper: any finite subset `S ⊆ REAL` of cardinality `k` is the range of an increasing
    `FinSequence of REAL` of length `k`. -/
private theorem exists_increasing_finseq_of_card {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    ∀ S, S ⊆ NUMBERS.REAL → FINSET_1.isFinite S → CARD_1.card S = k →
      ∃ v1, FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 ∧
        RELAT_1.rng v1 = S ∧ FINSEQ_1.len v1 = k ∧ VALUED_0.isIncreasing v1 := by
  refine NAT_1.sch_NatInd (P := fun k => ∀ S, S ⊆ NUMBERS.REAL → FINSET_1.isFinite S →
    CARD_1.card S = k → ∃ v1, FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 ∧
      RELAT_1.rng v1 = S ∧ FINSEQ_1.len v1 = k ∧ VALUED_0.isIncreasing v1) ?_ ?_ k hk
  · intro S _ hfin hcard
    have hS : S = ∅ := Classical.byContradiction fun hne => by
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
      have hS' : S = (S \ TARSKI.singleton x) ∪ TARSKI.singleton x := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
        constructor
        · intro hz; exact (Classical.em (z = x)).elim Or.inr (fun hzx => Or.inl ⟨hz, hzx⟩)
        · rintro (⟨hz, _⟩ | rfl); exact hz; exact hx
      have hfin' : FINSET_1.isFinite (S \ TARSKI.singleton x) := FINSET_1.th4 hfin
      have hnot : x ∉ S \ TARSKI.singleton x := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
      have hc1 : CARD_1.card S = CARD_1.card (S \ TARSKI.singleton x) +ᶜ FUNCT_3.one := by
        have h := CARD_2.th41 hfin' hnot; rwa [← hS'] at h
      have hcN : ORDINAL1.isNatural (CARD_1.card (S \ TARSKI.singleton x)) :=
        CARD_1.card_finite_mem_omega hfin'
      have hpos : ∅ <ᵉ CARD_1.card S := by
        rw [hc1]
        have hge : FUNCT_3.one ≤ᵉ CARD_1.card (S \ TARSKI.singleton x) +ᶜ FUNCT_3.one := by
          rw [XCMPLX_0.add_comm (rc (nat_isReal hcN)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hcN
        exact ⟨le_trans_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural hcN one_isNatural)) zero_lt_one.1 hge,
          fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ hge))⟩
      rw [hcard] at hpos; exact hpos.2 rfl
    refine ⟨∅, ⟨FINSEQ_1.empty_isFinSequence, fun z hz => by rw [RELAT_1.th38.2] at hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim⟩,
      by rw [RELAT_1.th38.2, hS], FINSEQ_1.len_empty, fun e1 _ _ _ hd1 => by
        rw [RELAT_1.th38.1] at hd1; exact ((XBOOLE_0.empty_iff e1).mp hd1).elim⟩
  · intro m hm ih S hSR hSfin hScard
    have hSne : S ≠ ∅ := by
      intro h; rw [h, CARD_1.th27] at hScard
      have hpos : ∅ <ᵉ m +ᶜ FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc one_isReal)]
        have hge := NAT_1.th11 one_isNatural hm
        exact ⟨le_trans_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural one_isNatural hm)) zero_lt_one.1 hge,
          fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ hge))⟩
      exact hpos.2 hScard
    obtain ⟨_, hmaxS, _, _⟩ := th133 hSR hSfin hSne
    let u := upperBound S
    let S' := S \ TARSKI.singleton u
    have hS'R : S' ⊆ NUMBERS.REAL := fun z hz => hSR z ((XBOOLE_0.def5 _ _ _).mp hz).1
    have hS'fin : FINSET_1.isFinite S' := FINSET_1.th4 hSfin
    have huNot : u ∉ S' := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
    have hSunion : S' ∪ TARSKI.singleton u = S := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
      constructor
      · rintro (⟨hz, _⟩ | rfl); exact hz; exact hmaxS
      · intro hz; exact (Classical.em (z = u)).elim Or.inr (fun hzu => Or.inl ⟨hz, hzu⟩)
    have hS'card : CARD_1.card S' = m := by
      have hc1 : CARD_1.card S' +ᶜ FUNCT_3.one = m +ᶜ FUNCT_3.one := by
        rw [← CARD_2.th41 hS'fin huNot, hSunion, hScard]
      have hS'N : ORDINAL1.isNatural (CARD_1.card S') := CARD_1.card_finite_mem_omega hS'fin
      exact XCMPLX_1.th2 (rc (nat_isReal hS'N)) (rc (nat_isReal hm)) (rc one_isReal) hc1
    obtain ⟨v0, hv0, hv0rng, hv0len, hv0inc⟩ := ih S' hS'R hS'fin hS'card
    let s := FINSEQ_1.singletonSeq u
    have hs_fs : FINSEQ_1.isFinSequence s := FINSEQ_1.singletonSeq_isFinSequence u
    have hs_len : FINSEQ_1.len s = FUNCT_3.one := FINSEQ_1.len_singletonSeq u
    have hs_rng : RELAT_1.rng s = TARSKI.singleton u := singletonSeq_rng u
    let v1 := FINSEQ_1.concat v0 s
    have hv1_fs : FINSEQ_1.isFinSequence v1 := FINSEQ_1.concat_isFinSequence hv0.1 hs_fs
    have hv1_rng : RELAT_1.rng v1 = S := by
      rw [FINSEQ_1.th31 hv0.1 hs_fs, hv0rng, hs_rng, hSunion]
    have hv1_len : FINSEQ_1.len v1 = m +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 hv0.1 hs_fs, hv0len, hs_len]
    have hv1_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 := ⟨hv1_fs, hv1_rng ▸ hSR⟩
    have hv1_inc : VALUED_0.isIncreasing v1 := by
      intro e1 e2 he1 he2 hd1 hd2 hlt
      have hdom1 : RELAT_1.dom v1 = FINSEQ_1.Seg (m +ᶜ FUNCT_3.one) := by
        rw [← hv1_len]; exact (FINSEQ_1.def3 hv1_fs).symm
      rw [hdom1] at hd1 hd2
      have he1N : ORDINAL1.isNatural e1 := seg_mem_nat hd1
      have he2N : ORDINAL1.isNatural e2 := seg_mem_nat hd2
      obtain ⟨he1_1, _⟩ := (FINSEQ_1.th1 he1N).mp hd1
      obtain ⟨he2_1, he2_m1⟩ := (FINSEQ_1.th1 he2N).mp hd2
      have hm1R := nat_isReal (NAT_1.add_isNatural hm one_isNatural)
      have he1_m : e1 ≤ᵉ m := (NAT_1.th13 he1N hm).mp
        ⟨le_trans_r (nat_isReal he1N) (nat_isReal he2N) hm1R hlt.1 he2_m1,
         fun h0 => hlt.2 (le_antisymm_r (nat_isReal he1N) (nat_isReal he2N) hlt.1 (h0 ▸ he2_m1))⟩
      have hv1_e1 : FUNCT_1.apply v1 e1 = FUNCT_1.apply v0 e1 :=
        FINSEQ_1.th64 hv0.1 hs_fs he1N he1_1 (hv0len.symm ▸ he1_m)
      have he1_dom0 : e1 ∈ RELAT_1.dom v0 := by
        rw [(FINSEQ_1.def3 hv0.1).symm, hv0len]; exact (FINSEQ_1.th1 he1N).mpr ⟨he1_1, he1_m⟩
      by_cases he2_eq : e2 = m +ᶜ FUNCT_3.one
      · have hv1_e2 : FUNCT_1.apply v1 e2 = u := by
          rw [he2_eq, ← hv0len]
          rw [FINSEQ_1.th65 hv0.1 hs_fs one_isNatural (XXREAL_0.le_refl (XXREAL_0.real_isExtReal one_isReal)) (hs_len.symm ▸ XXREAL_0.le_refl (XXREAL_0.real_isExtReal one_isReal))]
          exact (FINSEQ_1.def8 u).2
        rw [hv1_e1, hv1_e2]
        have hv0e1_mem : FUNCT_1.apply v0 e1 ∈ S' := hv0rng ▸ (FUNCT_1.def3 hv0.1.1.2).mpr ⟨e1, he1_dom0, rfl⟩
        have hv0e1_S : FUNCT_1.apply v0 e1 ∈ S := ((XBOOLE_0.def5 _ _ _).mp hv0e1_mem).1
        have hv0e1_ne : FUNCT_1.apply v0 e1 ≠ u := fun h =>
          ((XBOOLE_0.def5 _ _ _).mp hv0e1_mem).2 ((TARSKI.def1 _ _).mpr h)
        have hSe : MEMBERED.isExtRealMembered S := fun z hz => XXREAL_0.real_isExtReal (hSR z hz)
        exact ⟨(XXREAL_2.def3_spec hSe).1.2 _ hv0e1_S, hv0e1_ne⟩
      · have he2_m : e2 ≤ᵉ m := (NAT_1.th13 he2N hm).mp ⟨he2_m1, he2_eq⟩
        have hv1_e2 : FUNCT_1.apply v1 e2 = FUNCT_1.apply v0 e2 :=
          FINSEQ_1.th64 hv0.1 hs_fs he2N he2_1 (hv0len.symm ▸ he2_m)
        have he2_dom0 : e2 ∈ RELAT_1.dom v0 := by
          rw [(FINSEQ_1.def3 hv0.1).symm, hv0len]; exact (FINSEQ_1.th1 he2N).mpr ⟨he2_1, he2_m⟩
        rw [hv1_e1, hv1_e2]
        exact hv0inc e1 e2 he1 he2 he1_dom0 he2_dom0 hlt
    exact ⟨v1, hv1_of, hv1_rng, hv1_len, hv1_inc⟩

/-- Helper: the range of any `FinSequence` is finite. -/
private theorem finseq_rng_isFinite {v : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequence v) :
    FINSET_1.isFinite (RELAT_1.rng v) := by
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom v) := by
    rw [(FINSEQ_1.def3 hv).symm]
    exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hv)
  have hrng : RELAT_1.rng v = RELAT_1.image v (RELAT_1.dom v) := (RELAT_1.th113 (R := v)).symm
  rw [hrng]
  exact FINSET_1.th5 hv.1 hdom_fin

/-- `SEQ_4:140`: for every `FinSequence of REAL` `v`, there exists an increasing `FinSequence of REAL`
    `v1` with `rng v1 = rng v` and `len v1 = card (rng v)`. -/
theorem th140 {v : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v) :
    ∃ v1, FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 ∧
      RELAT_1.rng v1 = RELAT_1.rng v ∧ FINSEQ_1.len v1 = CARD_1.card (RELAT_1.rng v) ∧
      VALUED_0.isIncreasing v1 := by
  have hfin := finseq_rng_isFinite hv.1
  have hcN := CARD_1.card_finite_mem_omega hfin
  exact exists_increasing_finseq_of_card hcN (RELAT_1.rng v) hv.2 hfin rfl

/-- `SEQ_4:141`: two increasing `FinSequence of REAL` with the same length and range are equal. -/
theorem th141 {v1 v2 : TarskiSet.{u}}
    (hv1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1)
    (hv2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2)
    (hlen : FINSEQ_1.len v1 = FINSEQ_1.len v2)
    (hrng : RELAT_1.rng v1 = RELAT_1.rng v2)
    (hinc1 : VALUED_0.isIncreasing v1) (hinc2 : VALUED_0.isIncreasing v2) :
    v1 = v2 := by
  have hall : ∀ k, ORDINAL1.isNatural k → ∀ v1 v2,
      FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 → FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2 →
      FINSEQ_1.len v1 = k → FINSEQ_1.len v2 = k →
      RELAT_1.rng v1 = RELAT_1.rng v2 →
      VALUED_0.isIncreasing v1 → VALUED_0.isIncreasing v2 → v1 = v2 := by
    intro k hk
    refine NAT_1.sch_NatInd (P := fun k => ∀ v1 v2,
      FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 → FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2 →
      FINSEQ_1.len v1 = k → FINSEQ_1.len v2 = k →
      RELAT_1.rng v1 = RELAT_1.rng v2 →
      VALUED_0.isIncreasing v1 → VALUED_0.isIncreasing v2 → v1 = v2) ?_ ?_ k hk
    · intro a b ha hb hla hlb _ _ _
      have ha0 : a = ∅ := Classical.byContradiction fun hne => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (hla ▸ (FINSEQ_1.th20 ha.1).mp hne))
      have hb0 : b = ∅ := Classical.byContradiction fun hne => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (hlb ▸ (FINSEQ_1.th20 hb.1).mp hne))
      rw [ha0, hb0]
    · intro m hm ih a b ha hb hla hlb hrab hia hib
      let m1 := m +ᶜ FUNCT_3.one
      have hm1N : ORDINAL1.isNatural m1 := NAT_1.add_isNatural hm one_isNatural
      have hdom_a : RELAT_1.dom a = FINSEQ_1.Seg m1 := by show RELAT_1.dom a = FINSEQ_1.Seg (m +ᶜ FUNCT_3.one); rw [← hla]; exact (FINSEQ_1.def3 ha.1).symm
      have hdom_b : RELAT_1.dom b = FINSEQ_1.Seg m1 := by show RELAT_1.dom b = FINSEQ_1.Seg (m +ᶜ FUNCT_3.one); rw [← hlb]; exact (FINSEQ_1.def3 hb.1).symm
      have hm1_in : m1 ∈ FINSEQ_1.Seg m1 := (FINSEQ_1.th1 hm1N).mpr ⟨by
        show FUNCT_3.one ≤ᵉ m +ᶜ FUNCT_3.one
        rw [XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc one_isReal)]
        exact NAT_1.th11 one_isNatural hm, XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal hm1N))⟩
      have hm1_da : m1 ∈ RELAT_1.dom a := hdom_a ▸ hm1_in
      have hm1_db : m1 ∈ RELAT_1.dom b := hdom_b ▸ hm1_in
      have hlast_eq : FUNCT_1.apply a m1 = FUNCT_1.apply b m1 := by
        have ha_in_b : FUNCT_1.apply a m1 ∈ RELAT_1.rng b := hrab ▸ (FUNCT_1.def3 ha.1.1.2).mpr ⟨m1, hm1_da, rfl⟩
        have hb_in_a : FUNCT_1.apply b m1 ∈ RELAT_1.rng a := hrab.symm ▸ (FUNCT_1.def3 hb.1.1.2).mpr ⟨m1, hm1_db, rfl⟩
        obtain ⟨i, hi, hai⟩ := (FUNCT_1.def3 ha.1.1.2).mp hb_in_a
        obtain ⟨j, hj, hbj⟩ := (FUNCT_1.def3 hb.1.1.2).mp ha_in_b
        have hi_le : i ≤ᵉ m1 := ((FINSEQ_1.th1 (finseq_dom_nat ha.1 hi)).mp (hdom_a ▸ hi)).2
        have hj_le : j ≤ᵉ m1 := ((FINSEQ_1.th1 (finseq_dom_nat hb.1 hj)).mp (hdom_b ▸ hj)).2
        have h1 : FUNCT_1.apply b m1 ≤ᵉ FUNCT_1.apply a m1 := hai ▸ th137 ha hia hi hm1_da hi_le
        have h2 : FUNCT_1.apply a m1 ≤ᵉ FUNCT_1.apply b m1 := hbj ▸ th137 hb hib hj hm1_db hj_le
        exact XXREAL_0.th1 (XXREAL_0.real_isExtReal (ha.2 _ ((FUNCT_1.def3 ha.1.1.2).mpr ⟨m1, hm1_da, rfl⟩)))
          (XXREAL_0.real_isExtReal (hb.2 _ ((FUNCT_1.def3 hb.1.1.2).mpr ⟨m1, hm1_db, rfl⟩))) h2 h1
      let a0 := RELAT_1.restrict a (FINSEQ_1.Seg m)
      let b0 := RELAT_1.restrict b (FINSEQ_1.Seg m)
      have hseg_sub : FINSEQ_1.Seg m ⊆ FINSEQ_1.Seg m1 :=
        (FINSEQ_1.th5 hm hm1N).mp (NAT_1.th11 hm one_isNatural)
      have ha0_dom : RELAT_1.dom a0 = FINSEQ_1.Seg m := by
        rw [RELAT_1.th61, hdom_a, XBOOLE_0.inter_comm, XBOOLE_1.th28 hseg_sub]
      have hb0_dom : RELAT_1.dom b0 = FINSEQ_1.Seg m := by
        rw [RELAT_1.th61, hdom_b, XBOOLE_0.inter_comm, XBOOLE_1.th28 hseg_sub]
      have ha0_fs : FINSEQ_1.isFinSequence a0 :=
        ⟨FUNCT_1.restrict_isFunction ha.1.1, ⟨m, hm, ha0_dom⟩⟩
      have hb0_fs : FINSEQ_1.isFinSequence b0 :=
        ⟨FUNCT_1.restrict_isFunction hb.1.1, ⟨m, hm, hb0_dom⟩⟩
      have ha0_len : FINSEQ_1.len a0 = m :=
        FINSEQ_1.th6 (FINSEQ_1.len_isNatural ha0_fs) hm ((FINSEQ_1.def3 ha0_fs).trans ha0_dom)
      have hb0_len : FINSEQ_1.len b0 = m :=
        FINSEQ_1.th6 (FINSEQ_1.len_isNatural hb0_fs) hm ((FINSEQ_1.def3 hb0_fs).trans hb0_dom)
      have hm_lt_m1 : m <ᵉ m1 := ⟨NAT_1.th11 hm one_isNatural, fun h0 => by
        have hsum : m +ᶜ ∅ = m +ᶜ FUNCT_3.one := by rw [add_zero_c (rc (nat_isReal hm))]; exact h0
        exact zero_lt_one.2 (XCMPLX_1.th2 (rc zero_isReal) (rc one_isReal) (rc (nat_isReal hm))
          (by rw [XCMPLX_0.add_comm (rc zero_isReal) (rc (nat_isReal hm)),
            XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hm))]; exact hsum))⟩
      have hrng_drop : ∀ x, FINSEQ_1.isFinSequenceOf NUMBERS.REAL x →
          VALUED_0.isIncreasing x → RELAT_1.dom x = FINSEQ_1.Seg m1 →
          RELAT_1.rng (RELAT_1.restrict x (FINSEQ_1.Seg m)) =
          RELAT_1.rng x \ TARSKI.singleton (FUNCT_1.apply x m1) := by
        intro x hx hix hdx
        have hx0_fn := FUNCT_1.restrict_isFunction (X := FINSEQ_1.Seg m) hx.1.1
        have hx0_dom : RELAT_1.dom (RELAT_1.restrict x (FINSEQ_1.Seg m)) = FINSEQ_1.Seg m := by
          rw [RELAT_1.th61, hdx, XBOOLE_0.inter_comm, XBOOLE_1.th28 hseg_sub]
        have hm1_dx : m1 ∈ RELAT_1.dom x := hdx ▸ hm1_in
        apply TARSKI.th1; intro y
        rw [XBOOLE_0.def5, TARSKI.def1, FUNCT_1.def3 hx0_fn.2, FUNCT_1.def3 hx.1.1.2]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hiS : i ∈ FINSEQ_1.Seg m := hx0_dom ▸ hi
          have hiX : i ∈ RELAT_1.dom x := hdx ▸ hseg_sub i hiS
          rw [FUNCT_1.th49 hx.1.1.2 hiS]
          refine ⟨⟨i, hiX, rfl⟩, fun heq => ?_⟩
          have hi_ne : i ≠ m1 := by
            intro h; subst h
            have hle := ((FINSEQ_1.th1 hm1N).mp hiS).2
            exact hm_lt_m1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hm))
              (XXREAL_0.real_isExtReal (nat_isReal hm1N)) hm_lt_m1.1 hle)
          exact th138 hx hix hiX hm1_dx hi_ne heq
        · rintro ⟨⟨i, hiX, rfl⟩, hne⟩
          have hiN := finseq_dom_nat hx.1 hiX
          obtain ⟨hi1, him1⟩ := (FINSEQ_1.th1 hiN).mp (hdx ▸ hiX)
          have hi_ne : i ≠ m1 := fun h => hne (h ▸ rfl)
          have him : i ≤ᵉ m := (NAT_1.th13 hiN hm).mp ⟨him1, hi_ne⟩
          have hiS : i ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hiN).mpr ⟨hi1, him⟩
          exact ⟨i, hx0_dom.symm ▸ hiS, (FUNCT_1.th49 hx.1.1.2 hiS).symm⟩
      have ha0_rng := hrng_drop a ha hia hdom_a
      have hb0_rng := hrng_drop b hb hib hdom_b
      have ha0_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL a0 :=
        ⟨ha0_fs, fun y hy => ha.2 y ((XBOOLE_0.def5 _ _ _).mp (ha0_rng ▸ hy)).1⟩
      have hb0_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL b0 :=
        ⟨hb0_fs, fun y hy => hb.2 y ((XBOOLE_0.def5 _ _ _).mp (hb0_rng ▸ hy)).1⟩
      have hrng0 : RELAT_1.rng a0 = RELAT_1.rng b0 := by rw [ha0_rng, hb0_rng, hrab, hlast_eq]
      have hab0 : a0 = b0 :=
        ih a0 b0 ha0_of hb0_of ha0_len hb0_len hrng0 (th139 ha hia rfl) (th139 hb hib rfl)
      refine FUNCT_1.th2 ha.1.1 hb.1.1 (hdom_a.trans hdom_b.symm) fun x hx => ?_
      by_cases hxm1 : x = m1
      · rw [hxm1]; exact hlast_eq
      · have hxN := finseq_dom_nat ha.1 hx
        obtain ⟨hx1, hxm1_le⟩ := (FINSEQ_1.th1 hxN).mp (hdom_a ▸ hx)
        have hxS : x ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hxN).mpr ⟨hx1, (NAT_1.th13 hxN hm).mp ⟨hxm1_le, hxm1⟩⟩
        have := congrArg (fun f => FUNCT_1.apply f x) hab0
        rwa [FUNCT_1.th49 ha.1.1.2 hxS, FUNCT_1.th49 hb.1.1.2 hxS] at this
  exact hall (FINSEQ_1.len v1) (FINSEQ_1.len_isNatural hv1.1) v1 v2 hv1 hv2 rfl hlen.symm hrng hinc1 hinc2

/-- `SEQ_4:def 21` (`Def21`): `Incr(v)`, the unique increasing `FinSequence of REAL` with
    the same range as `v` and length `card (rng v)`. -/
noncomputable def Incr (v : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
  if hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v then
    Classical.choose (th140 hv)
  else ∅

/-- Specification of `Incr v` (`SEQ_4:def 21`). -/
theorem def21 {v : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (Incr v) ∧
    RELAT_1.rng (Incr v) = RELAT_1.rng v ∧
    FINSEQ_1.len (Incr v) = CARD_1.card (RELAT_1.rng v) ∧
    VALUED_0.isIncreasing (Incr v) := by
  unfold Incr; rw [dite_eq_left hv]
  exact Classical.choose_spec (th140 hv)

/-- Uniqueness characterization of `Incr v` (`SEQ_4:def 21`). -/
theorem def21_unique {v w : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hw : FINSEQ_1.isFinSequenceOf NUMBERS.REAL w) (hwinc : VALUED_0.isIncreasing w)
    (hrng : RELAT_1.rng w = RELAT_1.rng v) (hlen : FINSEQ_1.len w = CARD_1.card (RELAT_1.rng v)) :
    w = Incr v := by
  obtain ⟨hi_of, hi_rng, hi_len, hi_inc⟩ := def21 hv
  exact th141 hw hi_of (hlen.trans hi_len.symm) (hrng.trans hi_rng.symm) hwinc hi_inc

/-- Registration (`SEQ_4` after `Def21`): `Incr v` is nonempty whenever `v` is nonempty. -/
theorem incr_nonempty {v : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hne : v ≠ ∅) : Incr v ≠ ∅ := by
  intro h0
  have hr := (def21 hv).2.1
  rw [h0, RELAT_1.th38.2] at hr
  have hdom0 : RELAT_1.dom v = ∅ := (RELAT_1.th42 hv.1.1.1).mpr hr.symm
  exact hne (Classical.byContradiction fun hne' => by
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne'
    obtain ⟨x, y, rfl⟩ := hv.1.1.1 z hz
    exact (XBOOLE_0.empty_iff x).mp (hdom0 ▸ (RELAT_1.dom_iff v x).mpr ⟨y, hz⟩))

/-- Registration (`SEQ_4` before `Th142`): existence of a nonempty bounded-above bounded-below
    subset of `REAL`. -/
theorem exists_nonempty_bounded_subset_REAL :
    ∃ A : TarskiSet.{u}, A ⊆ NUMBERS.REAL ∧ A ≠ ∅ ∧
      XXREAL_2.isBoundedAbove A ∧ XXREAL_2.isBoundedBelow A := by
  obtain ⟨hba, _, hbb, _⟩ := singleton_bounds zero_isReal
  refine ⟨TARSKI.singleton (∅ : TarskiSet.{u}), fun z hz => by rw [(TARSKI.def1 _ _).mp hz]; exact zero_isReal,
    fun h => by
      have hmem : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
      rw [h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem, hba, hbb⟩

/-- `SEQ_4:142`: `lower_bound (A ∪ B) = min (lower_bound A) (lower_bound B)`. -/
theorem th142 {A B : TarskiSet.{u}} (hA : A ⊆ NUMBERS.REAL) (hB : B ⊆ NUMBERS.REAL)
    (hAne : A ≠ ∅) (hBne : B ≠ ∅)
    (hAbb : XXREAL_2.isBoundedBelow A) (hBbb : XXREAL_2.isBoundedBelow B) :
    lowerBound (A ∪ B) = XXREAL_0.min (lowerBound A) (lowerBound B) := by
  have hAe : MEMBERED.isExtRealMembered A := fun z hz => XXREAL_0.real_isExtReal (hA z hz)
  have hBe : MEMBERED.isExtRealMembered B := fun z hz => XXREAL_0.real_isExtReal (hB z hz)
  have hABe : MEMBERED.isExtRealMembered (A ∪ B) := fun z hz => by
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h; exact hAe z h; exact hBe z h
  have hia : XREAL_0.isReal (lowerBound A) := XXREAL_2.th15 hA hAne hAbb
  have hib : XREAL_0.isReal (lowerBound B) := XXREAL_2.th15 hB hBne hBbb
  have hiaE := XXREAL_0.real_isExtReal hia
  have hibE := XXREAL_0.real_isExtReal hib
  have hminE := XXREAL_0.min_isExtReal hiaE hibE
  have hmin_lb : XXREAL_2.isLowerBound (A ∪ B) (XXREAL_0.min (lowerBound A) (lowerBound B)) := by
    refine ⟨hminE, fun z hz => ?_⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hz with hzA | hzB
    · exact XXREAL_0.th2 hminE hiaE (hAe z hzA) (XXREAL_0.th17 hiaE hibE)
        ((XXREAL_2.def4_spec hAe).1.2 z hzA)
    · have hmin_right : XXREAL_0.min (lowerBound A) (lowerBound B) ≤ᵉ lowerBound B := by
        unfold XXREAL_0.min; by_cases h : lowerBound A ≤ᵉ lowerBound B
        · rw [ite_eq_left h]; exact h
        · rw [ite_eq_right h]; exact XXREAL_0.le_refl hibE
      exact XXREAL_0.th2 hminE hibE (hBe z hzB) hmin_right
        ((XXREAL_2.def4_spec hBe).1.2 z hzB)
  have hle1 : XXREAL_0.min (lowerBound A) (lowerBound B) ≤ᵉ lowerBound (A ∪ B) :=
    (XXREAL_2.def4_spec hABe).2 _ hmin_lb
  have hleA : lowerBound (A ∪ B) ≤ᵉ lowerBound A :=
    (XXREAL_2.def4_spec hAe).2 _ ⟨XXREAL_2.inf_isExtReal _, fun z hz =>
      (XXREAL_2.def4_spec hABe).1.2 z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))⟩
  have hleB : lowerBound (A ∪ B) ≤ᵉ lowerBound B :=
    (XXREAL_2.def4_spec hBe).2 _ ⟨XXREAL_2.inf_isExtReal _, fun z hz =>
      (XXREAL_2.def4_spec hABe).1.2 z ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hz))⟩
  have hle2 : lowerBound (A ∪ B) ≤ᵉ XXREAL_0.min (lowerBound A) (lowerBound B) :=
    XXREAL_0.th20 hleA hleB
  exact XXREAL_0.th1 (XXREAL_2.inf_isExtReal _) hminE hle2 hle1

/-- `SEQ_4:143`: `upper_bound (A ∪ B) = max (upper_bound A) (upper_bound B)`. -/
theorem th143 {A B : TarskiSet.{u}} (hA : A ⊆ NUMBERS.REAL) (hB : B ⊆ NUMBERS.REAL)
    (hAne : A ≠ ∅) (hBne : B ≠ ∅)
    (hAba : XXREAL_2.isBoundedAbove A) (hBba : XXREAL_2.isBoundedAbove B) :
    upperBound (A ∪ B) = XXREAL_0.max (upperBound A) (upperBound B) := by
  have hAe : MEMBERED.isExtRealMembered A := fun z hz => XXREAL_0.real_isExtReal (hA z hz)
  have hBe : MEMBERED.isExtRealMembered B := fun z hz => XXREAL_0.real_isExtReal (hB z hz)
  have hABe : MEMBERED.isExtRealMembered (A ∪ B) := fun z hz => by
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h; exact hAe z h; exact hBe z h
  have hua : XREAL_0.isReal (upperBound A) := XXREAL_2.th16 hA hAne hAba
  have hub : XREAL_0.isReal (upperBound B) := XXREAL_2.th16 hB hBne hBba
  have huaE := XXREAL_0.real_isExtReal hua
  have hubE := XXREAL_0.real_isExtReal hub
  have hmaxE := XXREAL_0.max_isExtReal huaE hubE
  have hmax_right : upperBound B ≤ᵉ XXREAL_0.max (upperBound A) (upperBound B) := by
    unfold XXREAL_0.max; by_cases h : upperBound B ≤ᵉ upperBound A
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl hubE
  have hmax_ub : XXREAL_2.isUpperBound (A ∪ B) (XXREAL_0.max (upperBound A) (upperBound B)) := by
    refine ⟨hmaxE, fun z hz => ?_⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hz with hzA | hzB
    · exact XXREAL_0.th2 (hAe z hzA) huaE hmaxE ((XXREAL_2.def3_spec hAe).1.2 z hzA)
        (XXREAL_0.th25 huaE hubE)
    · exact XXREAL_0.th2 (hBe z hzB) hubE hmaxE ((XXREAL_2.def3_spec hBe).1.2 z hzB)
        hmax_right
  have hle1 : upperBound (A ∪ B) ≤ᵉ XXREAL_0.max (upperBound A) (upperBound B) :=
    (XXREAL_2.def3_spec hABe).2 _ hmax_ub
  have hleA : upperBound A ≤ᵉ upperBound (A ∪ B) :=
    (XXREAL_2.def3_spec hAe).2 _ ⟨XXREAL_2.sup_isExtReal _, fun z hz =>
      (XXREAL_2.def3_spec hABe).1.2 z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))⟩
  have hleB : upperBound B ≤ᵉ upperBound (A ∪ B) :=
    (XXREAL_2.def3_spec hBe).2 _ ⟨XXREAL_2.sup_isExtReal _, fun z hz =>
      (XXREAL_2.def3_spec hABe).1.2 z ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hz))⟩
  have hle2 : XXREAL_0.max (upperBound A) (upperBound B) ≤ᵉ upperBound (A ∪ B) :=
    XXREAL_0.th28 hleA hleB
  exact XXREAL_0.th1 (XXREAL_2.sup_isExtReal _) hmaxE hle1 hle2

/-- `SEQ_4:144`: if every `r ∈ R` satisfies `r ≤ r0`, then `upper_bound R ≤ r0`. -/
theorem th144 {R r0 : TarskiSet.{u}} (hR : R ⊆ NUMBERS.REAL) (_hne : R ≠ ∅)
    (hr0 : XREAL_0.isReal r0) (h : ∀ r, XREAL_0.isReal r → r ∈ R → r ≤ᵉ r0) :
    upperBound R ≤ᵉ r0 := by
  have hRe : MEMBERED.isExtRealMembered R := fun z hz => XXREAL_0.real_isExtReal (hR z hz)
  exact (XXREAL_2.def3_spec hRe).2 r0 ⟨XXREAL_0.real_isExtReal hr0, fun z hz => h z (hR z hz) hz⟩

end SEQ_4
