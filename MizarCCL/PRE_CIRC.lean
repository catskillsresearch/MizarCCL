module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCOP_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.ARYTM_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.XBOOLEAN
public import MizarCCL.PBOOLE
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4

/-!
# MML Article `PRE_CIRC` (index 122)

Translation of MML article `PRE_CIRC` ("Preliminaries to Circuits, I", by Yatsuka Nakamura,
Piotr Rudnicki, Andrzej Trybulec, and Pauline N. Kawamoto).

Contents:
- Schemes `sch_FraenkelFinIm`, `sch_MSSLambda2Part`, `sch_LambdaRecCorrD`, `sch_LambdaMSFD`;
- Cluster registrations for non-empty finite-yielding many-sorted sets, restrictions,
  finite trees/subtrees/replacements, and `rootTree`;
- Theorems `th1`–`th23` (0 canceled).
-/

@[expose] public section

namespace PRE_CIRC

open TARSKI (pair)
attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt


-- ============================================================================
-- Local helpers
-- ============================================================================

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem sep_iff (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hX (TARSKI.extensionality fun x =>
    ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    XREAL_0.isReal k := NUMBERS.NAT_sub_REAL k hk

private theorem nat_isComplex {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    XCMPLX_0.isComplex k := XREAL_0.real_isComplex (nat_isReal hk)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have heq : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := TARSKI.extensionality fun w => by
    change w ∈ TARSKI.singleton ∅ ↔ w ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅
    rw [XBOOLE_0.def3]; exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff w).mp h0).elim) id⟩
  rw [heq]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem lt_of_add_one_le {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hle : k +ᶜ FUNCT_3.one ≤ᵉ n) : k <ᵉ n := by
  have hklt : k <ᵉ (k +ᶜ FUNCT_3.one) :=
    XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hk) ⟨NAT_1.th2 one_isNatural, XBOOLEAN.FALSE_ne_TRUE⟩
  exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hk))
    (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)))
    (XREAL_0.real_isExtReal (nat_isReal hn)) hklt.1 hle,
    fun heq => hklt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hk))
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)))
      hklt.1 (by rw [← heq] at hle; exact hle))⟩

private theorem add_one_le_of_lt {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hlt : k <ᵉ n) : k +ᶜ FUNCT_3.one ≤ᵉ n :=
  Classical.byContradiction fun h => by
    have hlt' : n <ᵉ (k +ᶜ FUNCT_3.one) :=
      ⟨(XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)))
        (XREAL_0.real_isExtReal (nat_isReal hn))).resolve_left h,
       fun heq => h (heq ▸ XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hn)))⟩
    exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hk))
      (XREAL_0.real_isExtReal (nat_isReal hn)) hlt.1 ((NAT_1.th13 hn hk).mp hlt'))

private theorem doms_len_eq {p : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p) :
    RELAT_1.dom (FUNCT_6.doms p) = RELAT_1.dom p ∧
    FINSEQ_1.len (FUNCT_6.doms p) = FINSEQ_1.len p := by
  have hdom : RELAT_1.dom (FUNCT_6.doms p) = RELAT_1.dom p := by
    refine TARSKI.extensionality fun i => ⟨fun hi => ?_, fun hi =>
      (FUNCT_6.th22 hp.1 (hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨i, hi, rfl⟩)).1 hi rfl).1⟩
    exact (RELAT_1.th132 (R := p) (Y := FUNCT_6.SubFuncs (RELAT_1.rng p))) i ((FUNCT_6.def2 p).1 ▸ hi)
  refine ⟨hdom, ?_⟩
  show CARD_1.card (FUNCT_6.doms p) = FINSEQ_1.len p
  rw [CARD_1.th62 (FUNCT_6.doms_isFunction p), hdom, ← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]

private theorem singleton_not_prefix_empty (k : TarskiSet.{u}) :
    ¬ (FINSEQ_1.singletonSeq k) ⊆ (∅ : TarskiSet.{u}) := fun hpref => by
  obtain ⟨u, hus, heq⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k) FINSEQ_1.empty_isFinSequence).mp hpref
  have hlen0 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq k) u) = ∅ := heq ▸ FINSEQ_1.len_empty
  rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence k) hus,
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).1] at hlen0
  have h1_le := NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hus)
  rw [hlen0] at h1_le
  exact XBOOLEAN.TRUE_ne_FALSE (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
    (XREAL_0.real_isExtReal (nat_isReal ORDINAL1.empty_isNatural)) h1_le (NAT_1.th2 one_isNatural))

private theorem seg_empty : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ :=
  TARSKI.extensionality fun z => ⟨fun hz => by
    obtain ⟨hn, h1, h0⟩ := (FINSEQ_1.def1 ∅ z).mp hz
    exact (XBOOLEAN.TRUE_ne_FALSE (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
      (XREAL_0.real_isExtReal (nat_isReal ORDINAL1.empty_isNatural))
      (XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
        (XREAL_0.real_isExtReal (nat_isReal hn))
        (XREAL_0.real_isExtReal (nat_isReal ORDINAL1.empty_isNatural)) h1 h0)
      (NAT_1.th2 one_isNatural))).elim,
    fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩

private theorem partfunc_rng_sub {f X Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
  exact (ZFMISC_1.th87.mp (hf.2 _ ((FUNCT_1.th1 hf.1.2).mpr ⟨hx, rfl⟩))).2

private theorem equipotent_isFinite {X Y : TarskiSet.{u}}
    (hX : FINSET_1.isFinite X) (heq : TARSKI.are_equipotent X Y) : FINSET_1.isFinite Y := by
  obtain ⟨p, hpf, hprng, hpnat⟩ := hX
  obtain ⟨f, hff, _, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun X Y).mp heq
  obtain ⟨g, hgf, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun a => FUNCT_1.apply f (FUNCT_1.apply p a))
  refine ⟨g, hgf, ?_, hgdom.symm ▸ hpnat⟩
  refine TARSKI.extensionality fun y => ?_
  rw [← hfrng, FUNCT_1.def3 hgf.2, FUNCT_1.def3 hff.2, hgdom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [hgapp a ha]
    exact ⟨FUNCT_1.apply p a, by rw [hfdom, ← hprng]; exact (FUNCT_1.def3 hpf.2).mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hfdom, ← hprng, FUNCT_1.def3 hpf.2] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, (hgapp a ha).symm⟩

private theorem finite_image_of_lambda {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ R, (∀ y, y ∈ R ↔ ∃ x, x ∈ A ∧ y = F x) ∧ FINSET_1.isFinite R := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda A F
  have hfin_f : FINSET_1.isFinite f := (FINSET_1.th10 hff).mp (hfdom.symm ▸ hA)
  have hfin_rng : FINSET_1.isFinite (RELAT_1.rng f) := by
    obtain ⟨p, hpf, hprng, hpnat⟩ := hA
    obtain ⟨g, hgf, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun a => F (FUNCT_1.apply p a))
    refine ⟨g, hgf, ?_, hgdom.symm ▸ hpnat⟩
    refine TARSKI.extensionality fun y => ?_
    rw [FUNCT_1.def3 hgf.2, FUNCT_1.def3 hff.2, hgdom, hfdom]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hgapp a ha]
      have hpa : FUNCT_1.apply p a ∈ A := hprng ▸ (FUNCT_1.def3 hpf.2).mpr ⟨a, ha, rfl⟩
      exact ⟨FUNCT_1.apply p a, hpa, (hfapp _ hpa).symm⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hfapp x hx]
      obtain ⟨a, ha, hpx⟩ := (FUNCT_1.def3 hpf.2).mp (hprng.symm ▸ hx)
      exact ⟨a, ha, by rw [hgapp a ha, ← hpx]⟩
  refine ⟨RELAT_1.rng f, fun y => ?_, hfin_rng⟩
  rw [FUNCT_1.def3 hff.2, hfdom]
  exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.trans (hfapp x hx)⟩,
         fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.trans (hfapp x hx).symm⟩⟩

private theorem func_equipotent_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    TARSKI.are_equipotent (RELAT_1.dom f) f := by
  obtain ⟨g, hgf, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun x => pair x (FUNCT_1.apply f x))
  refine (WELLORD2.are_equipotent_fun (RELAT_1.dom f) f).mpr ⟨g, hgf, ?_, hgdom, ?_⟩
  · intro x1 x2 hx1 hx2 heq
    rw [hgdom] at hx1 hx2
    rw [hgapp x1 hx1, hgapp x2 hx2] at heq
    exact ((TARSKI.pair_inj).mp heq).1
  · refine TARSKI.extensionality fun z => ?_
    rw [FUNCT_1.def3 hgf.2, hgdom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hgapp x hx]
      exact (FUNCT_1.th1 hf.2).mpr ⟨hx, rfl⟩
    · intro hz
      obtain ⟨x, y, rfl⟩ := hf.1 z hz
      obtain ⟨hx, rfl⟩ := (FUNCT_1.th1 hf.2).mp hz
      exact ⟨x, hx, (hgapp x hx).symm⟩

private theorem card_finite_isNatural {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨p, hpf, hprng, hpnat⟩ := hX
  have hle : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom p) :=
    hprng ▸ (CARD_1.th12 (RELAT_1.rng p) (RELAT_1.dom p)).mpr ⟨p, hpf, rfl, fun _ h => h⟩
  have homO := CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal
  have hdomO := ORDINAL1.th13 homO hpnat
  have hle2 : CARD_1.card X ⊆ RELAT_1.dom p := XBOOLE_1.th1 hle (CARD_1.th8 hdomO)
  rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hdomO with hlt | heq | hgt
  · exact homO.1 (RELAT_1.dom p) hpnat _ hlt
  · rwa [heq]
  · exact (ORDINAL1.not_mem_self _ (hle2 _ hgt)).elim

private theorem card_union_disjoint_finite {A B : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B) (hdisj : A ∩ B = ∅) :
    CARD_1.card (A ∪ B) = CARD_1.card A +ᶜ CARD_1.card B := by
  have hmiss : XBOOLE_0.misses A B := hdisj
  have h1 := CARD_2.th40 hA hB hmiss
  exact h1

-- ============================================================================
-- Section 1: Schemes and basic theorems on functions & many-sorted sets (th1–th8)
-- ============================================================================

/-- `PRE_CIRC:sch 1` (`FraenkelFinIm`): image of a filtered finite set is finite. -/
theorem sch_FraenkelFinIm {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ R, (∀ y, y ∈ R ↔ ∃ x, x ∈ A ∧ P x ∧ y = F x) ∧ FINSET_1.isFinite R := by
  obtain ⟨B, hBmem, hBfin⟩ := finite_image_of_lambda hA F
  let R := sep B (fun y => ∃ x, x ∈ A ∧ P x ∧ y = F x)
  refine ⟨R, fun y => ?_, FINSET_1.th1 (fun z hz => ((sep_iff B _ z).mp hz).1) hBfin⟩
  rw [sep_iff, hBmem]
  exact ⟨fun h => h.2, fun ⟨x, hx, hPx, heq⟩ => ⟨⟨x, hx, heq⟩, ⟨x, hx, hPx, heq⟩⟩⟩

/-- `PRE_CIRC:1`: `dom f = {x} ∧ rng f = {y} → f = {[x, y]}`. -/
theorem th1 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = TARSKI.singleton x) (hrng : RELAT_1.rng f = TARSKI.singleton y) :
    f = TARSKI.singleton (pair x y) := by
  refine TARSKI.extensionality fun z => ?_
  rw [TARSKI.def1]
  constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    obtain ⟨ha, rfl⟩ := (FUNCT_1.th1 hf.2).mp hz
    have hax : a = x := (TARSKI.def1 x a).mp (hdom ▸ ha)
    have hby : FUNCT_1.apply f a = y :=
      (TARSKI.def1 y _).mp (hrng ▸ (FUNCT_1.def3 hf.2).mpr ⟨a, ha, rfl⟩)
    rw [← hby, hax]
  · rintro rfl
    have hx : x ∈ RELAT_1.dom f := hdom.symm ▸ (TARSKI.def1 x x).mpr rfl
    have hfx : FUNCT_1.apply f x = y :=
      (TARSKI.def1 y _).mp (hrng ▸ (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)
    exact (FUNCT_1.th1 hf.2).mpr ⟨hx, hfx.symm⟩

/-- `PRE_CIRC:2`: `MSS#.<*>I = {{}}`. -/
theorem th2 {I MSS : TarskiSet.{u}} (_hMSS : PBOOLE.isManySortedSet I MSS) :
    FUNCT_1.apply (FINSEQ_2.manySortedProd I MSS) ∅ = TARSKI.singleton ∅ := by
  have h0_mem : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs I :=
    (FINSEQ_1.def11 I ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, fun y hy =>
      ((XBOOLE_0.empty_iff y).mp (RELAT_1.th38.2 ▸ hy)).elim⟩
  have hcomp0 : RELAT_1.comp (∅ : TarskiSet.{u}) MSS = ∅ :=
    TARSKI.extensionality fun z => ⟨fun hz => by
      obtain ⟨x, y, rfl⟩ := (RELAT_1.comp_isRelation ∅ MSS) z hz
      obtain ⟨w, hw, _⟩ := (RELAT_1.def8 (∅ : TarskiSet.{u}) MSS x y).mp hz
      exact ((XBOOLE_0.empty_iff _).mp hw).elim,
      fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  rw [FINSEQ_2.def5 h0_mem, hcomp0]
  exact CARD_3.th10

/-- `PRE_CIRC:sch 2` (`MSSLambda2Part`): piecewise definition of a `ManySortedSet of I`. -/
theorem sch_MSSLambda2Part (I : TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (F G : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f, PBOOLE.isManySortedSet I f ∧
      ∀ i, i ∈ I → (P i → FUNCT_1.apply f i = F i) ∧ (¬ P i → FUNCT_1.apply f i = G i) := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda I (fun i => if P i then F i else G i)
  refine ⟨f, ⟨hff, hfdom⟩, fun i hi => ⟨fun hPi => ?_, fun hnPi => ?_⟩⟩
  · rw [hfapp i hi, ite_eq_left hPi]
  · rw [hfapp i hi, ite_eq_right hnPi]

/-- Registration: there exists a non-empty, finite-yielding `ManySortedSet of I`. -/
theorem exists_nonempty_finiteYielding_MSS (I : TarskiSet.{u}) :
    ∃ M, PBOOLE.isManySortedSet I M ∧
      (∀ i, i ∈ I → FUNCT_1.apply M i ≠ ∅) ∧
      (∀ i, i ∈ I → FINSET_1.isFinite (FUNCT_1.apply M i)) := by
  refine ⟨FUNCOP_1.mapsTo I (TARSKI.singleton ∅),
    ⟨FUNCOP_1.mapsTo_isFunction I _, FUNCOP_1.mapsTo_dom I _⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [FUNCOP_1.th7 hi]; exact ne_empty_of_mem ((TARSKI.def1 ∅ ∅).mpr rfl)
  · rw [FUNCOP_1.th7 hi]; exact FINSET_1.singleton_isFinite ∅

/-- Registration: restricting a `ManySortedSet of I` to `A ⊆ I` gives a `ManySortedSet of A`. -/
theorem restrict_isManySortedSet {I M A : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hAI : A ⊆ I) :
    PBOOLE.isManySortedSet A (RELAT_1.restrict M A) := by
  refine ⟨FUNCT_1.restrict_isFunction hM.1, ?_⟩
  rw [RELAT_1.th61, hM.2]
  exact TARSKI.extensionality fun z => by
    rw [XBOOLE_0.def4]; exact ⟨fun h => h.2, fun hz => ⟨hAI z hz, hz⟩⟩

/-- Registration: restricting a non-empty-yielding function `M` to `A` remains non-empty-yielding. -/
theorem restrict_isNonEmptyYielding {M A : TarskiSet.{u}} (hM : FUNCT_1.isFunction M)
    (hne : ∀ x, x ∈ RELAT_1.dom M → FUNCT_1.apply M x ≠ ∅) :
    ∀ x, x ∈ RELAT_1.dom (RELAT_1.restrict M A) →
      FUNCT_1.apply (RELAT_1.restrict M A) x ≠ ∅ := by
  intro x hx
  have hx' := (XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 ▸ hx)
  rw [FUNCT_1.th47 hM.2 hx]
  exact hne x hx'.1

/-- `PRE_CIRC:3`: for non-empty `I` and non-empty MSS `B` of `I`, `union (rng B) ≠ ∅`. -/
theorem th3 {I B : TarskiSet.{u}} (hIne : I ≠ ∅) (hB : PBOOLE.isManySortedSet I B)
    (hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ ∅) : TARSKI.union (RELAT_1.rng B) ≠ ∅ := by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hIne
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty (hBne i hi)
  refine ne_empty_of_mem ((TARSKI.def4 _ x).mpr ⟨FUNCT_1.apply B i, hx, ?_⟩)
  exact (FUNCT_1.def3 hB.1.2).mpr ⟨i, hB.2.symm ▸ hi, rfl⟩

/-- `PRE_CIRC:4`: `uncurry (I --> ∅) = ∅`. -/
theorem th4 (I : TarskiSet.{u}) : FUNCT_5.uncurry (FUNCOP_1.mapsTo I ∅) = ∅ := by
  refine TARSKI.extensionality fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  have huf := FUNCT_5.uncurry_isFunction (FUNCOP_1.mapsTo I ∅)
  obtain ⟨p, _, rfl⟩ := huf.1 z hz
  have hpdom : p ∈ RELAT_1.dom (FUNCT_5.uncurry (FUNCOP_1.mapsTo I ∅)) :=
    ((FUNCT_1.th1 huf.2).mp hz).1
  obtain ⟨a, g, b, _, ha, _, hga, hbg⟩ := ((FUNCT_5.def2 _).1 p).mp hpdom
  rw [FUNCOP_1.mapsTo_dom] at ha
  rw [FUNCOP_1.th7 ha] at hga
  rw [hga, RELAT_1.th38.1] at hbg
  exact ((XBOOLE_0.empty_iff b).mp hbg).elim

/-- `PRE_CIRC:5`: `dom (commute F) = A` for `F : ManySortedFunction of (I --> A), B`. -/
theorem th5 {I A B F : TarskiSet.{u}} (hIne : I ≠ ∅)
    (hB : PBOOLE.isManySortedSet I B) (hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ ∅)
    (hF : PBOOLE.isManySortedFunctionOf I (FUNCOP_1.mapsTo I A) B F) :
    RELAT_1.dom (FUNCT_6.commute F) = A := by
  by_cases hA0 : A = ∅
  · subst hA0
    have hF_eq : F = FUNCOP_1.mapsTo I ∅ := by
      refine FUNCT_1.th2 hF.1.1 (FUNCOP_1.mapsTo_isFunction I ∅)
        (hF.1.2.trans (FUNCOP_1.mapsTo_dom I ∅).symm) fun i hi => ?_
      rw [hF.1.2] at hi
      rw [FUNCOP_1.th7 hi]
      have hFi := hF.2 i hi
      rw [FUNCOP_1.th7 hi] at hFi
      have hdom0 : RELAT_1.dom (FUNCT_1.apply F i) = ∅ := hFi.2.1 (hBne i hi)
      refine TARSKI.extensionality fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
      obtain ⟨x, y, rfl⟩ := hFi.1.1.1 z hz
      exact ((XBOOLE_0.empty_iff x).mp (hdom0 ▸ ((FUNCT_1.th1 hFi.1.1.2).mp hz).1)).elim
    have hc_dom0 : RELAT_1.dom (FUNCT_6.commute F) = ∅ := by
      rw [hF_eq, FUNCT_6.commute, th4 I, FUNCT_5.curry', FUNCT_5.th1, (FUNCT_5.def1 ∅).1, RELAT_1.th38.1]
      exact RELAT_1.th38.1
    exact hc_dom0
  · refine TARSKI.extensionality fun a => ?_
    -- Show F ∈ Funcs(I, Funcs(A, union (rng B))) and use FUNCT_6.th55!
    have hUBne : TARSKI.union (RELAT_1.rng B) ≠ ∅ := th3 hIne hB hBne
    have hF_in : F ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs A (TARSKI.union (RELAT_1.rng B))) := by
      refine (FUNCT_2.def2 I _ F).mpr ⟨F, hF.1.1, rfl, hF.1.2, fun g hg => ?_⟩
      obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hg
      rw [hF.1.2] at hi
      have hFi := hF.2 i hi
      rw [FUNCOP_1.th7 hi] at hFi
      refine (FUNCT_2.def2 A _ _).mpr ⟨FUNCT_1.apply F i, hFi.1.1, rfl, hFi.2.1 (hBne i hi), fun y hy => ?_⟩
      exact (TARSKI.def4 _ y).mpr ⟨FUNCT_1.apply B i, partfunc_rng_sub hFi.1 y hy,
        (FUNCT_1.def3 hB.1.2).mpr ⟨i, hB.2.symm ▸ hi, rfl⟩⟩
    have hc := FUNCT_6.th55 hIne hA0 hF_in
    obtain ⟨_, _, rfl, hcdom, _⟩ := (FUNCT_2.def2 A _ (FUNCT_6.commute F)).mp hc
    rw [hcdom]

/-- `PRE_CIRC:sch 3` (`LambdaRecCorrD`): existence and uniqueness of recursive sequence `NAT → D`. -/
theorem sch_LambdaRecCorrD {D A : TarskiSet.{u}} (hAD : A ∈ D)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ i x, ORDINAL1.isNatural i → x ∈ D → F i x ∈ D) :
    (∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧
      FUNCT_1.apply f ∅ = A ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_1.apply f (i +ᶜ FUNCT_3.one) = F i (FUNCT_1.apply f i)) ∧
    ∀ f1 f2, FUNCT_2.isFunctionOf f1 NUMBERS.NAT D → FUNCT_2.isFunctionOf f2 NUMBERS.NAT D →
      FUNCT_1.apply f1 ∅ = A →
      (∀ i, ORDINAL1.isNatural i → FUNCT_1.apply f1 (i +ᶜ FUNCT_3.one) = F i (FUNCT_1.apply f1 i)) →
      FUNCT_1.apply f2 ∅ = A →
      (∀ i, ORDINAL1.isNatural i → FUNCT_1.apply f2 (i +ᶜ FUNCT_3.one) = F i (FUNCT_1.apply f2 i)) →
      f1 = f2 := by
  constructor
  · exact NAT_1.sch_LambdaRecExD (ne_empty_of_mem hAD) hAD F hF
  · intro f1 f2 hf1 hf2 h10 h1s h20 h2s
    have hd1 : RELAT_1.dom f1 = NUMBERS.NAT := hf1.2.1 (ne_empty_of_mem hAD)
    have hd2 : RELAT_1.dom f2 = NUMBERS.NAT := hf2.2.1 (ne_empty_of_mem hAD)
    refine FUNCT_1.th2 hf1.1.1 hf2.1.1 (hd1.trans hd2.symm) fun n hn => ?_
    rw [hd1] at hn
    refine NAT_1.sch_Ind (P := fun k => FUNCT_1.apply f1 k = FUNCT_1.apply f2 k) ?_ ?_ n hn
    · exact h10.trans h20.symm
    · intro k hk ih; rw [h1s k hk, h2s k hk, ih]

/-- `PRE_CIRC:sch 4` (`LambdaMSFD`): constructing a `ManySortedFunction of A, B`. -/
theorem sch_LambdaMSFD {I A B : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ i, i ∈ I → FUNCT_2.isFunctionOf (F i) (FUNCT_1.apply A i) (FUNCT_1.apply B i)) :
    ∃ f, PBOOLE.isManySortedFunctionOf I A B f ∧
      ∀ i, i ∈ I → FUNCT_1.apply f i = F i := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda I F
  exact ⟨f, ⟨⟨hff, hfdom⟩, fun i hi => hfapp i hi ▸ hF i hi⟩, hfapp⟩

/-- `PRE_CIRC:6`: overriding an element `s ∈ product f` with compatible `g` stays in `product f`. -/
theorem th6 {I f g s : TarskiSet.{u}} (hf : PBOOLE.isManySortedSet I f)
    (_hg : FUNCT_1.isFunction g) (hs : s ∈ CARD_3.product f)
    (hdom : RELAT_1.dom g ⊆ RELAT_1.dom f)
    (hval : ∀ x, x ∈ RELAT_1.dom g → FUNCT_1.apply g x ∈ FUNCT_1.apply f x) :
    FUNCT_4.override s g ∈ CARD_3.product f := by
  obtain ⟨_, hsf, rfl, hsdom, hsval⟩ := (CARD_3.def5 hf.1 s).mp hs
  refine (CARD_3.def5 hf.1 _).mpr ⟨FUNCT_4.override s g, FUNCT_4.override_isFunction s g, rfl, ?_, ?_⟩
  · rw [FUNCT_4.override_dom, hsdom]
    exact TARSKI.extensionality fun x => by
      rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (hdom x), Or.inl⟩
  · intro x hx
    by_cases hxg : x ∈ RELAT_1.dom g
    · rw [FUNCT_4.th13 hxg]; exact hval x hxg
    · rw [FUNCT_4.th11 hxg]
      exact hsval x hx

/-- `PRE_CIRC:7`: for `b ∈ B`, `(commute InpFs).b` is a `ManySortedSet of A` in `product C`. -/
theorem th7 {A B C InpFs b : TarskiSet.{u}} (hAne : A ≠ ∅) (hBne : B ≠ ∅)
    (hC : PBOOLE.isManySortedSet A C) (hCne : ∀ a, a ∈ A → FUNCT_1.apply C a ≠ ∅)
    (hInp : PBOOLE.isManySortedFunctionOf A (FUNCOP_1.mapsTo A B) C InpFs) (hb : b ∈ B) :
    ∃ c, PBOOLE.isManySortedSet A c ∧ c = FUNCT_1.apply (FUNCT_6.commute InpFs) b ∧
      c ∈ CARD_3.product C := by
  have hUCne : TARSKI.union (RELAT_1.rng C) ≠ ∅ := th3 hAne hC hCne
  have hInp_in : InpFs ∈ FUNCT_2.Funcs A (FUNCT_2.Funcs B (TARSKI.union (RELAT_1.rng C))) := by
    refine (FUNCT_2.def2 A _ InpFs).mpr ⟨InpFs, hInp.1.1, rfl, hInp.1.2, fun g hg => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hInp.1.1.2).mp hg
    rw [hInp.1.2] at ha
    have hFa := hInp.2 a ha
    rw [FUNCOP_1.th7 ha] at hFa
    refine (FUNCT_2.def2 B _ _).mpr ⟨FUNCT_1.apply InpFs a, hFa.1.1, rfl, hFa.2.1 (hCne a ha), fun y hy => ?_⟩
    exact (TARSKI.def4 _ y).mpr ⟨FUNCT_1.apply C a, partfunc_rng_sub hFa.1 y hy,
      (FUNCT_1.def3 hC.1.2).mpr ⟨a, hC.2.symm ▸ ha, rfl⟩⟩
  have hcomm_in := FUNCT_6.th55 hAne hBne hInp_in
  obtain ⟨w0, hcf, heqw0, hcdom, hcrng⟩ := (FUNCT_2.def2 B _ (FUNCT_6.commute InpFs)).mp hcomm_in
  rw [← heqw0] at hcf hcdom hcrng
  let c := FUNCT_1.apply (FUNCT_6.commute InpFs) b
  have hc_rng : c ∈ RELAT_1.rng (FUNCT_6.commute InpFs) :=
    (FUNCT_1.def3 hcf.2).mpr ⟨b, hcdom.symm ▸ hb, rfl⟩
  have hc_in : c ∈ FUNCT_2.Funcs A (TARSKI.union (RELAT_1.rng C)) := hcrng c hc_rng
  obtain ⟨w, hcfun, heqc, hcdomA, _⟩ := (FUNCT_2.def2 A _ c).mp hc_in
  rw [← heqc] at hcfun hcdomA
  refine ⟨c, ⟨hcfun, hcdomA⟩, rfl, (CARD_3.def5 hC.1 c).mpr ⟨c, hcfun, rfl, hcdomA.trans hC.2.symm, fun a ha => ?_⟩⟩
  rw [hC.2] at ha
  have hFa := hInp.2 a ha
  rw [FUNCOP_1.th7 ha] at hFa
  have hev := FUNCT_6.th56 hAne hBne hInp_in ha hb
    (g := FUNCT_1.apply InpFs a) (h := c) rfl rfl
  rw [hev.1]
  exact partfunc_rng_sub hFa.1 _ ((FUNCT_1.def3 hFa.1.1.2).mpr ⟨b, (hFa.2.1 (hCne a ha)).symm ▸ hb, rfl⟩)

/-- `PRE_CIRC:8`: `product (constSeq n {a}) = {constSeq n a}`. -/
theorem th8 {n : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) (a : TarskiSet.{u}) :
    CARD_3.product (FINSEQ_2.constSeq n (TARSKI.singleton a)) =
      TARSKI.singleton (FINSEQ_2.constSeq n a) := by
  have hfs := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg n) (TARSKI.singleton a)
  have hfa := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg n) a
  refine TARSKI.extensionality fun x => ?_
  unfold FINSEQ_2.constSeq
  rw [TARSKI.def1, CARD_3.def5 hfs]
  constructor
  · rintro ⟨g, hgf, rfl, hgdom, hgval⟩
    rw [FUNCOP_1.mapsTo_dom] at hgdom
    refine FUNCT_1.th2 hgf hfa (hgdom.trans (FUNCOP_1.mapsTo_dom _ _).symm) fun i hi => ?_
    rw [hgdom] at hi
    rw [FUNCOP_1.th7 hi]
    have hgi := hgval i (by rw [FUNCOP_1.mapsTo_dom]; exact hi)
    rw [FUNCOP_1.th7 hi, TARSKI.def1] at hgi
    exact hgi
  · rintro rfl
    refine ⟨FINSEQ_2.constSeq n a, hfa, rfl,
      (FUNCOP_1.mapsTo_dom _ _).trans (FUNCOP_1.mapsTo_dom _ _).symm, fun i hi => ?_⟩
    rw [FUNCOP_1.mapsTo_dom] at hi
    unfold FINSEQ_2.constSeq; rw [FUNCOP_1.th7 hi, FUNCOP_1.th7 hi, TARSKI.def1]

-- ============================================================================
-- Section 2: Finite trees, subtrees, replacements, and cardinalities (th9–th23)
-- ============================================================================

/-- Registration: every element of `FinTreesOf D` is finite. -/
theorem FinTreesOf_mem_isFinite {D T : TarskiSet.{u}} (hT : T ∈ TREES_3.FinTreesOf D) :
    FINSET_1.isFinite T := by
  have h8 := (TREES_3.def8_iff (D := D) (T := T)).mp hT
  exact (FINSET_1.th10 h8.1.1.1).mp h8.2

/-- Registration: subtree `T | t` of a finite `DecoratedTree T` is finite. -/
theorem subtree_dtree_isFinite {T t : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hTfin : FINSET_1.isFinite T) (ht : t ∈ RELAT_1.dom T) :
    FINSET_1.isFinite (TREES_2.subtree T t) := by
  have hsub := TREES_2.def10 hT ht
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom T) := (FINSET_1.th10 hT.1).mpr hTfin
  have hsub_dom_fin : FINSET_1.isFinite (TREES_1.subtree (RELAT_1.dom T) t) := by
    have heq := th9_aux hT.2 ht
    exact equipotent_isFinite
      (FINSET_1.th1 (fun z hz => ((sep_iff _ _ z).mp hz).1) hdom_fin)
      (WELLORD2.are_equipotent_symm heq)
  exact (FINSET_1.th10 hsub.1.1).mp (hsub.2.1.symm ▸ hsub_dom_fin)
where
  th9_aux {Tr p : TarskiSet.{u}} (hTr : TREES_1.isTree Tr) (hp : p ∈ Tr) :
      TARSKI.are_equipotent (TREES_1.subtree Tr p)
        (sep Tr (fun t => p ⊆ t)) := by
    have hpseq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p := (FINSEQ_1.def11 _ _).mp (hTr.1.1 p hp)
    obtain ⟨f, hff, hfdom, hfapp⟩ :=
      FUNCT_1.sch_Lambda (TREES_1.subtree Tr p) (fun q => FINSEQ_1.concat p q)
    refine (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hff, ?_, hfdom, ?_⟩
    · intro q1 q2 hq1 hq2 heq
      rw [hfdom] at hq1 hq2
      rw [hfapp q1 hq1, hfapp q2 hq2] at heq
      have hq1s := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hTr hp).1.1 q1 hq1)
      have hq2s := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hTr hp).1.1 q2 hq2)
      exact FINSEQ_1.th33 hq1s.1 hq2s.1 hpseq.1 (Or.inr heq)
    · refine TARSKI.extensionality fun t => ?_
      rw [FUNCT_1.def3 hff.2, hfdom, sep_iff]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [hfapp q hq]
        have hqs := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hTr hp).1.1 q hq)
        have hcat_in : FINSEQ_1.concat p q ∈ Tr := (TREES_1.def6 hqs).mp hq
        exact ⟨hcat_in, (TREES_1.th1 hpseq.1 (FINSEQ_1.concat_isFinSequence hpseq.1 hqs.1)).mpr ⟨q, hqs.1, rfl⟩⟩
      · rintro ⟨htT, hpref⟩
        have hts := (FINSEQ_1.def11 _ _).mp (hTr.1.1 t htT)
        obtain ⟨q, hqs, rfl⟩ := (TREES_1.th1 hpseq.1 hts.1).mp hpref
        have hqom : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q := by
          refine ⟨hqs, fun y hy => hts.2 y ?_⟩
          rw [FINSEQ_1.th31 hpseq.1 hqs]; exact (XBOOLE_0.def3 _ _ y).mpr (Or.inr hy)
        have hqsub : q ∈ TREES_1.subtree Tr p := (TREES_1.def6 hqom).mpr htT
        exact ⟨q, hqsub, (hfapp q hqsub).symm⟩

/-- `PRE_CIRC:9`: `T | p` and `{t ∈ T | p is_a_prefix_of t}` are equipotent. -/
theorem th9 {T p : TarskiSet.{u}} (hT : TREES_1.isTree T) (hp : p ∈ T) :
    TARSKI.are_equipotent (TREES_1.subtree T p)
      (sep T (fun t => p ⊆ t)) := by
  have hpseq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p := (FINSEQ_1.def11 _ _).mp (hT.1.1 p hp)
  obtain ⟨f, hff, hfdom, hfapp⟩ :=
    FUNCT_1.sch_Lambda (TREES_1.subtree T p) (fun q => FINSEQ_1.concat p q)
  refine (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hff, ?_, hfdom, ?_⟩
  · intro q1 q2 hq1 hq2 heq
    rw [hfdom] at hq1 hq2
    rw [hfapp q1 hq1, hfapp q2 hq2] at heq
    have hq1s := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hT hp).1.1 q1 hq1)
    have hq2s := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hT hp).1.1 q2 hq2)
    exact FINSEQ_1.th33 hq1s.1 hq2s.1 hpseq.1 (Or.inr heq)
  · refine TARSKI.extensionality fun t => ?_
    rw [FUNCT_1.def3 hff.2, hfdom, sep_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hfapp q hq]
      have hqs := (FINSEQ_1.def11 _ _).mp ((TREES_1.subtree_isTree hT hp).1.1 q hq)
      have hcat_in : FINSEQ_1.concat p q ∈ T := (TREES_1.def6 hqs).mp hq
      exact ⟨hcat_in, (TREES_1.th1 hpseq.1 (FINSEQ_1.concat_isFinSequence hpseq.1 hqs.1)).mpr ⟨q, hqs.1, rfl⟩⟩
    · rintro ⟨htT, hpref⟩
      have hts := (FINSEQ_1.def11 _ _).mp (hT.1.1 t htT)
      obtain ⟨q, hqs, rfl⟩ := (TREES_1.th1 hpseq.1 hts.1).mp hpref
      have hqom : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q := by
        refine ⟨hqs, fun y hy => hts.2 y ?_⟩
        rw [FINSEQ_1.th31 hpseq.1 hqs]; exact (XBOOLE_0.def3 _ _ y).mpr (Or.inr hy)
      have hqsub : q ∈ TREES_1.subtree T p := (TREES_1.def6 hqom).mpr htT
      exact ⟨q, hqsub, (hfapp q hqsub).symm⟩

/-- `PRE_CIRC:10`: `T with-replacement (p, T1) = {t ∈ T | ¬ p is_a_prefix_of t} ∪ {p ^ t1 | t1 ∈ T1}`. -/
theorem th10 {T p T1 : TarskiSet.{u}} (hT : TREES_1.isTree T) (hp : p ∈ T) (hT1 : TREES_1.isTree T1) :
    ∃ B, (∀ z, z ∈ B ↔ ∃ t1, t1 ∈ T1 ∧ z = FINSEQ_1.concat p t1) ∧
      TREES_1.withReplacement T p T1 = sep T (fun t => ¬ p ⊆ t) ∪ B := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda T1 (fun t1 => FINSEQ_1.concat p t1)
  refine ⟨RELAT_1.rng f, fun z => ?_, TARSKI.extensionality fun q => ?_⟩
  · rw [FUNCT_1.def3 hff.2, hfdom]
    exact ⟨fun ⟨t1, ht1, heq⟩ => ⟨t1, ht1, heq.trans (hfapp t1 ht1)⟩,
           fun ⟨t1, ht1, heq⟩ => ⟨t1, ht1, heq.trans (hfapp t1 ht1).symm⟩⟩
  · rw [XBOOLE_0.def3, sep_iff, FUNCT_1.def3 hff.2, hfdom]
    have hW := TREES_2.withReplacement_isTree hT hp hT1
    constructor
    · intro hq
      rcases (TREES_1.def9 hT hp hT1).mp hq with ⟨hqT, hnp⟩ | ⟨t1, ht1, rfl⟩
      · by_cases hqp : q = p
        · subst hqp
          refine Or.inr ⟨∅, TREES_1.th22 hT1, ?_⟩
          rw [hfapp ∅ (TREES_1.th22 hT1), (FINSEQ_1.th34 ((FINSEQ_1.def11 _ _).mp (hT.1.1 q hp)).1).1]
        · exact Or.inl ⟨hqT, fun hsub => hnp ⟨hsub, fun heq => hqp heq.symm⟩⟩
      · exact Or.inr ⟨t1, ht1, (hfapp t1 ht1).symm⟩
    · rintro (⟨hqT, hnp⟩ | ⟨t1, ht1, rfl⟩)
      · exact (TREES_1.def9 hT hp hT1).mpr (Or.inl ⟨hqT, fun hss => hnp hss.1⟩)
      · rw [hfapp t1 ht1]
        exact (TREES_1.def9 hT hp hT1).mpr (Or.inr ⟨t1, ht1, rfl⟩)

/-- Registration: `T with-replacement (t, T1)` is finite for finite `DecoratedTree`s `T, T1`. -/
theorem withReplacement_dtree_isFinite {T t T1 : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hTfin : FINSET_1.isFinite T)
    (ht : t ∈ RELAT_1.dom T)
    (hT1 : TREES_2.isDecoratedTree T1) (hT1fin : FINSET_1.isFinite T1) :
    FINSET_1.isFinite (TREES_2.withReplacement T t T1) := by
  have hW := TREES_2.def11 hT hT1 ht
  have hdomT_fin : FINSET_1.isFinite (RELAT_1.dom T) := (FINSET_1.th10 hT.1).mpr hTfin
  have hdomT1_fin : FINSET_1.isFinite (RELAT_1.dom T1) := (FINSET_1.th10 hT1.1).mpr hT1fin
  obtain ⟨B, hBmem, hWeq⟩ := th10 hT.2 ht hT1.2
  obtain ⟨B', hB'mem, hB'fin⟩ := finite_image_of_lambda hdomT1_fin (fun t1 => FINSEQ_1.concat t t1)
  have hBeq : B = B' := TARSKI.extensionality fun z => (hBmem z).trans (hB'mem z).symm
  have hdomW_fin : FINSET_1.isFinite (TREES_1.withReplacement (RELAT_1.dom T) t (RELAT_1.dom T1)) := by
    rw [hWeq, hBeq]
    exact FINSET_1.union_isFinite (FINSET_1.th1 (fun z hz => ((sep_iff _ _ z).mp hz).1) hdomT_fin) hB'fin
  exact (FINSET_1.th10 hW.1.1).mp (hW.2.1.symm ▸ hdomW_fin)

/-- `PRE_CIRC:11`: `f ∈ T with-replacement (p, T1) ∧ p is_a_prefix_of f → ∃ t1 ∈ T1, f = p ^ t1`. -/
theorem th11 {T p T1 f : TarskiSet.{u}} (hT : TREES_1.isTree T) (hp : p ∈ T) (hT1 : TREES_1.isTree T1)
    (hf : f ∈ TREES_1.withReplacement T p T1) (hpref : p ⊆ f) :
    ∃ t1, t1 ∈ T1 ∧ f = FINSEQ_1.concat p t1 := by
  rcases (TREES_1.def9 hT hp hT1).mp hf with ⟨_, hnp⟩ | h
  · by_cases hfp : f = p
    · subst hfp
      exact ⟨∅, TREES_1.th22 hT1, ((FINSEQ_1.th34 ((FINSEQ_1.def11 _ _).mp (hT.1.1 f hp)).1).1).symm⟩
    · exact (hnp ⟨hpref, fun heq => hfp heq.symm⟩).elim
  · exact h

/-- `PRE_CIRC:12`: `(treeSeq p) | <*k*> = p.(k + 1)` for `k + 1 ∈ dom p`. -/
theorem th12 {p k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : TREES_3.isTreeYielding p)
    (hk : ORDINAL1.isNatural k) (hk1 : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p) :
    TREES_1.subtree (TREES_3.treeSeq p) (FINSEQ_1.singletonSeq k) =
      FUNCT_1.apply p (k +ᶜ FUNCT_3.one) :=
  by
    have hlen := (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mp ((FINSEQ_1.def3 hp).symm ▸ hk1)
    have hk_lt : k <ᵉ FINSEQ_1.len p := lt_of_add_one_le hk (FINSEQ_1.len_isNatural hp) hlen.2
    exact (TREES_3.th49 hp ht).2 k hk hk_lt

/-- `PRE_CIRC:13`: `<*k*> ∈ treeSeq (doms q)` for `k + 1 ∈ dom q`. -/
theorem th13 {q k : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequence q) (hdt : TREES_3.isDTreeYielding q)
    (hk : ORDINAL1.isNatural k) (hk1 : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom q) :
    FINSEQ_1.singletonSeq k ∈ TREES_3.treeSeq (FUNCT_6.doms q) := by
  obtain ⟨hdoms_seq, hdoms_ty⟩ := TREES_3.doms_isFinSequence hq hdt
  have hdoms_dom : RELAT_1.dom (FUNCT_6.doms q) = RELAT_1.dom q := by
    refine TARSKI.extensionality fun i => ⟨fun hi => ?_, fun hi =>
      (FUNCT_6.th22 hq.1 (hdt _ ((FUNCT_1.def3 hq.1.2).mpr ⟨i, hi, rfl⟩)).1 hi rfl).1⟩
    exact (RELAT_1.th132 (R := q) (Y := FUNCT_6.SubFuncs (RELAT_1.rng q))) i ((FUNCT_6.def2 q).1 ▸ hi)
  have hk1_doms : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FUNCT_6.doms q) := hdoms_dom.symm ▸ hk1
  have hdoms_len : FINSEQ_1.len (FUNCT_6.doms q) = FINSEQ_1.len q := by
    show CARD_1.card (FUNCT_6.doms q) = FINSEQ_1.len q
    rw [CARD_1.th62 (FUNCT_6.doms_isFunction q), hdoms_dom, ← FINSEQ_1.def3 hq, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hq)]
  have hlen := (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mp ((FINSEQ_1.def3 hq).symm ▸ hk1)
  have hk_lt : k <ᵉ FINSEQ_1.len (FUNCT_6.doms q) := by
    rw [hdoms_len]; exact lt_of_add_one_le hk (FINSEQ_1.len_isNatural hq) hlen.2
  have h0_in : (∅ : TarskiSet.{u}) ∈ FUNCT_1.apply (FUNCT_6.doms q) (k +ᶜ FUNCT_3.one) :=
    TREES_1.th22 (hdoms_ty _ ((FUNCT_1.def3 hdoms_seq.1.2).mpr ⟨_, hk1_doms, rfl⟩))
  have hcat : FINSEQ_1.concat (FINSEQ_1.singletonSeq k) ∅ = FINSEQ_1.singletonSeq k :=
    (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).1
  rw [← hcat]
  exact (TREES_3.def15 hdoms_seq hdoms_ty _).mpr
    (Or.inr ⟨k, ∅, hk, hk_lt, h0_in, rfl⟩)

/-- `PRE_CIRC:14`: replacing `p.(k+1)` with `t` in `treeSeq p` equals `treeSeq p with-replacement (<*k*>, t)`. -/
theorem th14 {p q k t : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hpt : TREES_3.isTreeYielding p)
    (hq : FINSEQ_1.isFinSequence q) (hqt : TREES_3.isTreeYielding q)
    (hk : ORDINAL1.isNatural k) (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hk1 : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p)
    (hagree : ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → i ≠ k +ᶜ FUNCT_3.one →
      FUNCT_1.apply p i = FUNCT_1.apply q i)
    (htree : TREES_1.isTree t) (hqt_eq : FUNCT_1.apply q (k +ᶜ FUNCT_3.one) = t) :
    TREES_3.treeSeq q =
      TREES_1.withReplacement (TREES_3.treeSeq p) (FINSEQ_1.singletonSeq k) t := by
  have hTp := TREES_3.treeSeq_isTree hp hpt
  have hTq := TREES_3.treeSeq_isTree hq hqt
  have hlen_le := (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mp ((FINSEQ_1.def3 hp).symm ▸ hk1)
  have hk_lt_p : k <ᵉ FINSEQ_1.len p := lt_of_add_one_le hk (FINSEQ_1.len_isNatural hp) hlen_le.2
  have hk_mem_Tp : FINSEQ_1.singletonSeq k ∈ TREES_3.treeSeq p := by
    have h0 := TREES_1.th22 (hpt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hk1, rfl⟩))
    rw [← (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).1]
    exact (TREES_3.def15 hp hpt _).mpr (Or.inr ⟨k, ∅, hk, hk_lt_p, h0, rfl⟩)
  have hW := TREES_2.withReplacement_isTree hTp hk_mem_Tp htree
  refine TARSKI.extensionality fun x => ?_
  constructor
  · intro hx
    have hxs := (FINSEQ_1.def11 _ _).mp (hTq.1.1 x hx)
    rcases (TREES_3.def15 hq hqt x).mp hx with rfl | ⟨n, r, hn, hn_lt, hr_in, rfl⟩
    · refine (TREES_1.def9 hTp hk_mem_Tp htree).mpr (Or.inl ⟨TREES_1.th22 hTp, fun hpref => singleton_not_prefix_empty k hpref.1⟩)
    · by_cases hnk : n = k
      · subst hnk
        rw [hqt_eq] at hr_in
        exact (TREES_1.def9 hTp hk_mem_Tp htree).mpr (Or.inr ⟨r, hr_in, rfl⟩)
      · have hn_lt_p : n <ᵉ FINSEQ_1.len p := hlen ▸ hn_lt
        have hn1_le : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := add_one_le_of_lt hn (FINSEQ_1.len_isNatural hp) hn_lt_p
        have hn1_dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
          rw [← FINSEQ_1.def3 hp]
          exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
            ⟨NAT_1.th11 one_isNatural hn |> fun h => by
              rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]; exact h, hn1_le⟩
        have hneq1 : n +ᶜ FUNCT_3.one ≠ k +ᶜ FUNCT_3.one := fun heq => by
          have := XCMPLX_1.th2 (nat_isComplex hn) (nat_isComplex hk) (nat_isComplex one_isNatural) heq
          exact hnk this
        rw [← hagree _ (NAT_1.add_isNatural hn one_isNatural) hn1_dom hneq1] at hr_in
        have hin_Tp : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r ∈ TREES_3.treeSeq p :=
          (TREES_3.def15 hp hpt _).mpr (Or.inr ⟨n, r, hn, hn_lt_p, hr_in, rfl⟩)
        refine (TREES_1.def9 hTp hk_mem_Tp htree).mpr (Or.inl ⟨hin_Tp, fun hpref => ?_⟩)
        obtain ⟨u, hus, heq⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k) hxs.1).mp hpref.1
        have hrs := (FINSEQ_1.def11 _ _).mp ((hpt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hn1_dom, rfl⟩)).1.1 r hr_in)
        have h1_in_k : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq k) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence k),
              ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).1]
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
        have h1_in_n : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq n) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence n),
              ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).1]
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
        have hval := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) heq
        rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence n) hrs.1).2.1 _ h1_in_n,
            (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence k) hus).2.1 _ h1_in_k,
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).2,
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).2] at hval
        exact hnk hval
  · intro hx
    have hxs := (FINSEQ_1.def11 _ _).mp (hW.1.1 x hx)
    rcases (TREES_1.def9 hTp hk_mem_Tp htree).mp hx with ⟨hxTp, hnp⟩ | ⟨r, hr_in, rfl⟩
    · rcases (TREES_3.def15 hp hpt x).mp hxTp with rfl | ⟨n, r, hn, hn_lt, hr_in, rfl⟩
      · exact TREES_1.th22 hTq
      · by_cases hnk : n = k
        · subst hnk
          have hrs := (FINSEQ_1.def11 _ _).mp ((hpt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hk1, rfl⟩)).1.1 r hr_in)
          have hsub : FINSEQ_1.singletonSeq n ⊆ FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r :=
            (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence n) hxs.1).mpr ⟨r, hrs.1, rfl⟩
          have heq_r : r = ∅ := Classical.byContradiction fun hrne => by
            have hne : FINSEQ_1.singletonSeq n ≠ FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r := fun heq => by
              have hlen_eq := congrArg FINSEQ_1.len heq
              rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence n) hrs.1] at hlen_eq
              have hr_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len r :=
                ⟨NAT_1.th2 (FINSEQ_1.len_isNatural hrs.1), fun h0 => hrne (by
                  have hdom0 : RELAT_1.dom r = ∅ := by rw [← FINSEQ_1.def3 hrs.1, ← h0]; exact seg_empty
                  exact TARSKI.extensionality fun z => ⟨fun hz => by
                    obtain ⟨a, b, rfl⟩ := hrs.1.1.1 z hz
                    exact ((XBOOLE_0.empty_iff a).mp (hdom0 ▸ ((FUNCT_1.th1 hrs.1.1.2).mp hz).1)).elim,
                    fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)⟩
              exact (XREAL_1.th29 (nat_isReal (FINSEQ_1.len_isNatural hrs.1))
                (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence n))) hr_pos).2 hlen_eq
            exact hnp ⟨hsub, hne⟩
          rw [heq_r]
          exact (TREES_3.def15 hq hqt _).mpr (Or.inr ⟨n, ∅, hn, hlen ▸ hn_lt, by rw [hqt_eq]; exact TREES_1.th22 htree, rfl⟩)
        · have hn1_le : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := add_one_le_of_lt hn (FINSEQ_1.len_isNatural hp) hn_lt
          have hn1_dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
            rw [← FINSEQ_1.def3 hp]
            exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
              ⟨NAT_1.th11 one_isNatural hn |> fun h => by
                rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]; exact h, hn1_le⟩
          have hneq1 : n +ᶜ FUNCT_3.one ≠ k +ᶜ FUNCT_3.one := fun heq =>
            hnk (XCMPLX_1.th2 (nat_isComplex hn) (nat_isComplex hk) (nat_isComplex one_isNatural) heq)
          rw [hagree _ (NAT_1.add_isNatural hn one_isNatural) hn1_dom hneq1] at hr_in
          exact (TREES_3.def15 hq hqt _).mpr (Or.inr ⟨n, r, hn, hlen ▸ hn_lt, hr_in, rfl⟩)
    · rw [← hqt_eq] at hr_in
      exact (TREES_3.def15 hq hqt _).mpr (Or.inr ⟨k, r, hk, hlen ▸ hk_lt_p, hr_in, rfl⟩)

/-- `PRE_CIRC:15`: replacing `<*k*>` with `e2` in `x-tree p` yields `x-tree q` with `q.(k+1) = e2`. -/
theorem th15 {e1 e2 x k p : TarskiSet.{u}}
    (he1 : TREES_2.isDecoratedTree e1) (he2 : TREES_2.isDecoratedTree e2)
    (hk : ORDINAL1.isNatural k) (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hk_in : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom e1)
    (he1_eq : e1 = TREES_4.joinDTree x p) :
    ∃ q, FINSEQ_1.isFinSequence q ∧ TREES_3.isDTreeYielding q ∧
      TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k) e2 = TREES_4.joinDTree x q ∧
      FINSEQ_1.len q = FINSEQ_1.len p ∧
      FUNCT_1.apply q (k +ᶜ FUNCT_3.one) = e2 ∧
      ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → i ≠ k +ᶜ FUNCT_3.one →
        FUNCT_1.apply q i = FUNCT_1.apply p i := by
  have hdom_e1 : RELAT_1.dom e1 = TREES_3.treeSeq (FUNCT_6.doms p) :=
    he1_eq ▸ TREES_4.th10 hp hdt
  obtain ⟨hdoms_p_seq, hdoms_p_ty⟩ := TREES_3.doms_isFinSequence hp hdt
  have hk_lt_p : k <ᵉ FINSEQ_1.len p := by
    rw [hdom_e1] at hk_in
    rcases (TREES_3.def15 hdoms_p_seq hdoms_p_ty _).mp hk_in with h0 | ⟨n, r, hn, hn_lt, _, heq⟩
    · exact (FINSEQ_1.singletonSeq_nonempty k h0).elim
    · have h1_in_k : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq k) := by
        rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence k),
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).1]
        exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
      have h1_in_n : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq n) := by
        rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence n),
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).1]
        exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
      have hrs : FINSEQ_1.isFinSequence r := by
        have hdom_n := (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
          ⟨by rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]; exact NAT_1.th11 one_isNatural hn,
           add_one_le_of_lt hn (FINSEQ_1.len_isNatural hdoms_p_seq) hn_lt⟩
        have htree_n := hdoms_p_ty _ ((FUNCT_1.def3 hdoms_p_seq.1.2).mpr ⟨_, (FINSEQ_1.def3 hdoms_p_seq).symm ▸ hdom_n, rfl⟩)
        exact ((FINSEQ_1.def11 _ _).mp (htree_n.1.1 r ‹_›)).1
      have hval := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) heq
      rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence n) hrs).2.1 _ h1_in_n,
          ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).2,
          ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).2] at hval
      rw [hval, ← (doms_len_eq hp hdt).2]; exact hn_lt
  have hk1_dom_p : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mpr
      ⟨by rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]; exact NAT_1.th11 one_isNatural hk,
       add_one_le_of_lt hk (FINSEQ_1.len_isNatural hp) hk_lt_p⟩
  obtain ⟨q, hqf, hqdom, hqapp⟩ :=
    FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => if i = k +ᶜ FUNCT_3.one then e2 else FUNCT_1.apply p i)
  have hqseq : FINSEQ_1.isFinSequence q := ⟨hqf, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hqdom.trans (FINSEQ_1.def3 hp).symm⟩
  have hqlen : FINSEQ_1.len q = FINSEQ_1.len p := by
    show CARD_1.card q = FINSEQ_1.len p
    rw [CARD_1.th62 hqf, hqdom, ← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]
  have hqdt : TREES_3.isDTreeYielding q := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hqf.2).mp hy
    rw [hqdom] at hi; rw [hqapp i hi]
    by_cases h : i = k +ᶜ FUNCT_3.one
    · rw [ite_eq_left h]; exact he2
    · rw [ite_eq_right h]; exact hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨i, hi, rfl⟩)
  obtain ⟨hdoms_q_seq, hdoms_q_ty⟩ := TREES_3.doms_isFinSequence hqseq hqdt
  have hW := TREES_2.def11 he1 he2 hk_in
  have hJ := TREES_4.def4 (x := x) hqseq hqdt
  have hJp := TREES_4.def4 (x := x) hp hdt
  have hdom_eq : RELAT_1.dom (TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k) e2) =
      RELAT_1.dom (TREES_4.joinDTree x q) := by
    rw [hW.2.1, hdom_e1, hJ.2.1]
    refine (th14 hdoms_p_seq hdoms_p_ty hdoms_q_seq hdoms_q_ty
      hk (by rw [(doms_len_eq hp hdt).2, (doms_len_eq hqseq hqdt).2, hqlen])
      ((doms_len_eq hp hdt).1.symm ▸ hk1_dom_p) (fun i _ hi hne => ?_) he2.2 ?_).symm
    · rw [(doms_len_eq hp hdt).1] at hi
      rw [(FUNCT_6.th22 hp.1 (hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨i, hi, rfl⟩)).1 hi rfl).2.1,
          (FUNCT_6.th22 hqf (hqdt _ ((FUNCT_1.def3 hqf.2).mpr ⟨i, hqdom.symm ▸ hi, rfl⟩)).1 (hqdom.symm ▸ hi) rfl).2.1,
          hqapp i hi, ite_eq_right hne]
    · rw [(FUNCT_6.th22 hqf (hqdt _ ((FUNCT_1.def3 hqf.2).mpr ⟨_, hqdom.symm ▸ hk1_dom_p, rfl⟩)).1 (hqdom.symm ▸ hk1_dom_p) rfl).2.1,
          hqapp _ hk1_dom_p, ite_eq_left rfl]
  refine ⟨q, hqseq, hqdt, ?_, hqlen, by rw [hqapp _ hk1_dom_p, ite_eq_left rfl],
    fun i _ hi hne => by rw [hqapp i hi, ite_eq_right hne]⟩
  refine FUNCT_1.th2 hW.1.1 hJ.1.1 hdom_eq fun s hs => ?_
  have hs_dom : s ∈ TREES_3.treeSeq (FUNCT_6.doms q) := by rw [← hJ.2.1, ← hdom_eq]; exact hs
  rcases (TREES_3.def15 hdoms_q_seq hdoms_q_ty s).mp hs_dom with
    rfl | ⟨n, r, hn, hn_lt, hr_in, rfl⟩
  · have hnp : ¬ (FINSEQ_1.singletonSeq k) ⊆ ∅ := singleton_not_prefix_empty k
    have h0W := hW.2.2 ∅ (hW.2.1 ▸ hs)
    rcases h0W with ⟨_, h0eq⟩ | ⟨r, _, h0cat, _⟩
    · rw [h0eq, he1_eq, hJp.2.2.1, hJ.2.2.1]
    · exact (hnp ((TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k) FINSEQ_1.empty_isFinSequence).mpr
        ⟨r, ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r ‹_›)).1, h0cat⟩)).elim
  · by_cases hnk : n = k
    · subst hnk
      have hr_e2 : r ∈ RELAT_1.dom e2 := by
        rw [(FUNCT_6.th22 hqf (hqdt _ ((FUNCT_1.def3 hqf.2).mpr ⟨_, hqdom.symm ▸ hk1_dom_p, rfl⟩)).1 (hqdom.symm ▸ hk1_dom_p) rfl).2.1,
            hqapp _ hk1_dom_p, ite_eq_left rfl] at hr_in
        exact hr_in
      have hcatW := hW.2.2 (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) (hW.2.1 ▸ hs)
      have hw_val : FUNCT_1.apply (TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq n) e2) (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) = FUNCT_1.apply e2 r := by
        rcases hcatW with ⟨hnp, _⟩ | ⟨r', hr', hcat_eq, hval⟩
        · exact (hnp ((TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence n)
            (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r hr_e2)).1)).mpr
            ⟨r, ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r hr_e2)).1, rfl⟩)).elim
        · have hr_eq : r = r' := FINSEQ_1.th33
            ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r hr_e2)).1
            ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r' hr')).1
            (FINSEQ_1.singletonSeq_isFinSequence n) (Or.inr hcat_eq)
          rw [← hr_eq] at hval; exact hval
      have hn_mem_Jq : FINSEQ_1.singletonSeq n ∈ RELAT_1.dom (TREES_4.joinDTree x q) := by
        rw [hJ.2.1]; exact th13 hqseq hqdt hn (hqdom.symm ▸ hk1_dom_p)
      have hsub_q := (TREES_2.def10 hJ.1 hn_mem_Jq).2.2 r
        (by rw [hJ.2.1, th12 hdoms_q_seq hdoms_q_ty hn ((doms_len_eq hqseq hqdt).1.symm ▸ hqdom.symm ▸ hk1_dom_p)]; exact hr_in)
      rw [hw_val, ← hsub_q, hJ.2.2.2 n hn (by rw [← (doms_len_eq hqseq hqdt).2]; exact hn_lt), hqapp _ hk1_dom_p, ite_eq_left rfl]
    · have hn_lt_p : n <ᵉ FINSEQ_1.len p := by rw [← hqlen, ← (doms_len_eq hqseq hqdt).2]; exact hn_lt
      have hn1_dom_p : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hp]
        exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
          ⟨by rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]; exact NAT_1.th11 one_isNatural hn,
           add_one_le_of_lt hn (FINSEQ_1.len_isNatural hp) hn_lt_p⟩
      have hneq1 : n +ᶜ FUNCT_3.one ≠ k +ᶜ FUNCT_3.one := fun heq =>
        hnk (XCMPLX_1.th2 (nat_isComplex hn) (nat_isComplex hk) (nat_isComplex one_isNatural) heq)
      have hr_p : r ∈ RELAT_1.dom (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := by
        rw [(FUNCT_6.th22 hqf (hqdt _ ((FUNCT_1.def3 hqf.2).mpr ⟨_, hqdom.symm ▸ hn1_dom_p, rfl⟩)).1 (hqdom.symm ▸ hn1_dom_p) rfl).2.1,
            hqapp _ hn1_dom_p, ite_eq_right hneq1] at hr_in
        exact hr_in
      have hnp : ¬ (FINSEQ_1.singletonSeq k) ⊆ (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) := by
        intro hpref
        have hrs := ((FINSEQ_1.def11 _ _).mp ((hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hn1_dom_p, rfl⟩)).2.1.1 r hr_p)).1
        obtain ⟨u, hus, heq⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k)
          (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) hrs)).mp hpref
        have h1_in_k : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq k) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence k),
              ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).1]
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
        have h1_in_n : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq n) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence n),
              ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).1]
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal one_isNatural))⟩
        have hval := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) heq
        rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence n) hrs).2.1 _ h1_in_n,
            (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence k) hus).2.1 _ h1_in_k,
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).2,
            ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).2] at hval
        exact hnk hval
      have hcatW := hW.2.2 (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) (hW.2.1 ▸ hs)
      have hw_val : FUNCT_1.apply (TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k) e2) (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) = FUNCT_1.apply e1 (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r) := by
        rcases hcatW with ⟨_, hval⟩ | ⟨r', hr', hcat_eq, _⟩
        · exact hval
        · exact (hnp ((TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k)
            (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n)
              ((FINSEQ_1.def11 _ _).mp ((hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hn1_dom_p, rfl⟩)).2.1.1 r hr_p)).1)).mpr
            ⟨r', ((FINSEQ_1.def11 _ _).mp (he2.2.1.1 r' hr')).1, hcat_eq⟩)).elim
      have hn_mem_Jp : FINSEQ_1.singletonSeq n ∈ RELAT_1.dom (TREES_4.joinDTree x p) := by
        rw [hJp.2.1]; exact th13 hp hdt hn hn1_dom_p
      have hn_mem_Jq : FINSEQ_1.singletonSeq n ∈ RELAT_1.dom (TREES_4.joinDTree x q) := by
        rw [hJ.2.1]; exact th13 hqseq hqdt hn (hqdom.symm ▸ hn1_dom_p)
      have hr_in_p : r ∈ FUNCT_1.apply (FUNCT_6.doms p) (n +ᶜ FUNCT_3.one) := by
        rw [(FUNCT_6.th22 hp.1 (hdt _ ((FUNCT_1.def3 hp.1.2).mpr ⟨_, hn1_dom_p, rfl⟩)).1 hn1_dom_p rfl).2.1]; exact hr_p
      have hsub_p := (TREES_2.def10 hJp.1 hn_mem_Jp).2.2 r
        (by rw [hJp.2.1, th12 hdoms_p_seq hdoms_p_ty hn ((doms_len_eq hp hdt).1.symm ▸ hn1_dom_p)]; exact hr_in_p)
      have hsub_q := (TREES_2.def10 hJ.1 hn_mem_Jq).2.2 r
        (by rw [hJ.2.1, th12 hdoms_q_seq hdoms_q_ty hn ((doms_len_eq hqseq hqdt).1.symm ▸ hqdom.symm ▸ hn1_dom_p)]; exact hr_in)
      rw [hw_val, he1_eq, ← hsub_p, ← hsub_q,
          hJp.2.2.2 n hn hn_lt_p,
          hJ.2.2.2 n hn (by rw [← (doms_len_eq hqseq hqdt).2]; exact hn_lt),
          hqapp _ hn1_dom_p, ite_eq_right hneq1]

/-- `PRE_CIRC:16`: for finite tree `T` and `p ∈ T` with `p ≠ ∅`, `card (T | p) < card T`. -/
theorem th16 {T p : TarskiSet.{u}} (hT : TREES_1.isTree T) (hTfin : FINSET_1.isFinite T)
    (hp : p ∈ T) (hpne : p ≠ ∅) :
    CARD_1.card (TREES_1.subtree T p) <ᵉ CARD_1.card T := by
  let S := sep T (fun t => p ⊆ t)
  have hSsub : S ⊆ T := fun z hz => ((sep_iff T _ z).mp hz).1
  have hSfin : FINSET_1.isFinite S := FINSET_1.th1 hSsub hTfin
  have h0_in_T : (∅ : TarskiSet.{u}) ∈ T := TREES_1.th22 hT
  have h0_not_S : (∅ : TarskiSet.{u}) ∉ S := fun h0 => by
    have hpref := ((sep_iff T _ ∅).mp h0).2
    have hps := ((FINSEQ_1.def11 _ _).mp (hT.1.1 p hp)).1
    obtain ⟨u, hus, heq⟩ := (TREES_1.th1 hps FINSEQ_1.empty_isFinSequence).mp hpref
    have hlen0 : FINSEQ_1.len (FINSEQ_1.concat p u) = ∅ := heq ▸ FINSEQ_1.len_empty
    rw [FINSEQ_1.th22 hps hus] at hlen0
    have hplen0 : FINSEQ_1.len p = ∅ := by
      have h1 := NAT_1.th11 (FINSEQ_1.len_isNatural hps) (FINSEQ_1.len_isNatural hus)
      rw [hlen0] at h1
      exact XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal (FINSEQ_1.len_isNatural hps)))
        (XREAL_0.real_isExtReal (nat_isReal ORDINAL1.empty_isNatural)) h1 (NAT_1.th2 (FINSEQ_1.len_isNatural hps))
    have hdom0 : RELAT_1.dom p = ∅ := by rw [← FINSEQ_1.def3 hps, hplen0]; exact seg_empty
    exact hpne (TARSKI.extensionality fun z => ⟨fun hz => by
      obtain ⟨a, b, rfl⟩ := hps.1.1 z hz
      exact ((XBOOLE_0.empty_iff a).mp (hdom0 ▸ ((FUNCT_1.th1 hps.1.2).mp hz).1)).elim,
      fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)
  have hcard_eq : CARD_1.card (TREES_1.subtree T p) = CARD_1.card S :=
    (CARD_1.th5 _ _).mp (th9 hT hp)
  rw [hcard_eq]
  have hdisj : S ∩ (T \ S) = ∅ := TARSKI.extensionality fun z =>
    ⟨fun hz => (((XBOOLE_0.def5 T S z).mp ((XBOOLE_0.def4 S (T \ S) z).mp hz).2).2
      ((XBOOLE_0.def4 S (T \ S) z).mp hz).1).elim,
     fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  have hunion : S ∪ (T \ S) = T := TARSKI.extensionality fun z => by
    rw [XBOOLE_0.def3, XBOOLE_0.def5]
    exact ⟨fun h => h.elim (hSsub z) (fun h => h.1),
           fun hz => Classical.em (z ∈ S) |>.elim Or.inl (fun hns => Or.inr ⟨hz, hns⟩)⟩
  have hTS_fin : FINSET_1.isFinite (T \ S) := FINSET_1.th1 XBOOLE_1.th36 hTfin
  have hTS_ne : T \ S ≠ ∅ := ne_empty_of_mem ((XBOOLE_0.def5 T S ∅).mpr ⟨h0_in_T, h0_not_S⟩)
  have hadd : CARD_1.card T = CARD_1.card S +ᶜ CARD_1.card (T \ S) := by
    have h1 := card_union_disjoint_finite hSfin hTS_fin hdisj
    rw [hunion] at h1; exact h1
  have hpos : (∅ : TarskiSet.{u}) <ᵉ CARD_1.card (T \ S) :=
    ⟨NAT_1.th2 (card_finite_isNatural hTS_fin), fun h0 => hTS_ne (by
      have heq := (CARD_1.th5 (T \ S) ∅).mpr (h0.symm.trans CARD_1.th27.symm)
      obtain ⟨f, hff, _, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun (T \ S) ∅).mp heq
      refine TARSKI.extensionality fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
      have hfz : FUNCT_1.apply f z ∈ (∅ : TarskiSet.{u}) := hfrng ▸ (FUNCT_1.def3 hff.2).mpr ⟨z, hfdom.symm ▸ hz, rfl⟩
      exact ((XBOOLE_0.empty_iff _).mp hfz).elim)⟩
  rw [hadd]
  exact XREAL_1.th29 (nat_isReal (card_finite_isNatural hTS_fin))
    (nat_isReal (card_finite_isNatural hSfin)) hpos

/-- `PRE_CIRC:17`: for finite trees `T, T1` and `p ∈ T`,
`card (T with-replacement (p, T1)) + card (T | p) = card T + card T1`. -/
theorem th17 {T T1 p : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hTfin : FINSET_1.isFinite T)
    (hT1 : TREES_1.isTree T1) (hT1fin : FINSET_1.isFinite T1) (hp : p ∈ T) :
    CARD_1.card (TREES_1.withReplacement T p T1) +ᶜ CARD_1.card (TREES_1.subtree T p) =
      CARD_1.card T +ᶜ CARD_1.card T1 := by
  let A := sep T (fun t => ¬ p ⊆ t)
  let S := sep T (fun t => p ⊆ t)
  obtain ⟨B, hBmem, hWeq⟩ := th10 hT hp hT1
  have hAfin : FINSET_1.isFinite A := FINSET_1.th1 (fun z hz => ((sep_iff T _ z).mp hz).1) hTfin
  have hSfin : FINSET_1.isFinite S := FINSET_1.th1 (fun z hz => ((sep_iff T _ z).mp hz).1) hTfin
  have hps := ((FINSEQ_1.def11 _ _).mp (hT.1.1 p hp)).1
  have hT1_eq_B : TARSKI.are_equipotent T1 B := by
    obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda T1 (fun t1 => FINSEQ_1.concat p t1)
    refine (WELLORD2.are_equipotent_fun T1 B).mpr ⟨f, hff, ?_, hfdom, ?_⟩
    · intro x1 x2 hx1 hx2 heq
      rw [hfdom] at hx1 hx2
      rw [hfapp x1 hx1, hfapp x2 hx2] at heq
      have hx1s := ((FINSEQ_1.def11 _ _).mp (hT1.1.1 x1 hx1)).1
      have hx2s := ((FINSEQ_1.def11 _ _).mp (hT1.1.1 x2 hx2)).1
      exact FINSEQ_1.th33 hx1s hx2s hps (Or.inr heq)
    · refine TARSKI.extensionality fun z => ?_
      rw [FUNCT_1.def3 hff.2, hfdom, hBmem]
      exact ⟨fun ⟨t1, ht1, heq⟩ => ⟨t1, ht1, heq.trans (hfapp t1 ht1)⟩,
             fun ⟨t1, ht1, heq⟩ => ⟨t1, ht1, heq.trans (hfapp t1 ht1).symm⟩⟩
  have hBfin : FINSET_1.isFinite B := equipotent_isFinite hT1fin hT1_eq_B
  have hdisj_AB : A ∩ B = ∅ := TARSKI.extensionality fun z => ⟨fun hz => by
    obtain ⟨hzA, hzB⟩ := (XBOOLE_0.def4 A B z).mp hz
    obtain ⟨t1, ht1, rfl⟩ := (hBmem z).mp hzB
    have ht1s := ((FINSEQ_1.def11 _ _).mp (hT1.1.1 t1 ht1)).1
    exact (((sep_iff T _ _).mp hzA).2
      ((TREES_1.th1 hps (FINSEQ_1.concat_isFinSequence hps ht1s)).mpr ⟨t1, ht1s, rfl⟩)).elim,
    fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  have hdisj_AS : A ∩ S = ∅ := TARSKI.extensionality fun z => ⟨fun hz => by
    obtain ⟨hzA, hzS⟩ := (XBOOLE_0.def4 A S z).mp hz
    exact (((sep_iff T _ z).mp hzA).2 ((sep_iff T _ z).mp hzS).2).elim,
    fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  have hunion_AS : A ∪ S = T := TARSKI.extensionality fun z => by
    rw [XBOOLE_0.def3, sep_iff, sep_iff]
    exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
           fun hz => Classical.em (p ⊆ z) |>.elim (fun hp => Or.inr ⟨hz, hp⟩) (fun hnp => Or.inl ⟨hz, hnp⟩)⟩
  have hcW : CARD_1.card (TREES_1.withReplacement T p T1) = CARD_1.card A +ᶜ CARD_1.card B :=
    hWeq ▸ card_union_disjoint_finite hAfin hBfin hdisj_AB
  have hcT : CARD_1.card T = CARD_1.card A +ᶜ CARD_1.card S :=
    hunion_AS ▸ card_union_disjoint_finite hAfin hSfin hdisj_AS
  have hcSub : CARD_1.card (TREES_1.subtree T p) = CARD_1.card S := (CARD_1.th5 _ _).mp (th9 hT hp)
  have hcB : CARD_1.card B = CARD_1.card T1 := ((CARD_1.th5 _ _).mp hT1_eq_B).symm
  rw [hcW, hcSub, hcT, hcB]
  have hAc := nat_isComplex (card_finite_isNatural hAfin)
  have hSc := nat_isComplex (card_finite_isNatural hSfin)
  have hT1c := nat_isComplex (card_finite_isNatural hT1fin)
  rw [← XCMPLX_1.th1 hAc hT1c hSc, XCMPLX_0.add_comm hT1c hSc, XCMPLX_1.th1 hAc hSc hT1c]

/-- `PRE_CIRC:18`: for finite decorated trees `T, T1` and `p ∈ dom T`,
`card (T with-replacement (p, T1)) + card (T | p) = card T + card T1`. -/
theorem th18 {T T1 p : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hTfin : FINSET_1.isFinite T)
    (hT1 : TREES_2.isDecoratedTree T1) (hT1fin : FINSET_1.isFinite T1)
    (hp : p ∈ RELAT_1.dom T) :
    CARD_1.card (TREES_2.withReplacement T p T1) +ᶜ CARD_1.card (TREES_2.subtree T p) =
      CARD_1.card T +ᶜ CARD_1.card T1 := by
  have hW := TREES_2.def11 hT hT1 hp
  have hSub := TREES_2.def10 hT hp
  rw [CARD_1.th62 hW.1.1, hW.2.1,
      CARD_1.th62 hSub.1.1, hSub.2.1,
      CARD_1.th62 hT.1, CARD_1.th62 hT1.1]
  exact th17 hT.2 ((FINSET_1.th10 hT.1).mpr hTfin) hT1.2 ((FINSET_1.th10 hT1.1).mpr hT1fin) hp

/-- Registration: `rootTree x` is finite. -/
theorem rootTree_isFinite (x : TarskiSet.{u}) : FINSET_1.isFinite (TREES_4.rootTree x) := by
  have hrt := TREES_4.rootTree_isDecoratedTree x
  have hdom : RELAT_1.dom (TREES_4.rootTree x) = TARSKI.singleton ∅ :=
    (TREES_4.th3 x).1.trans TREES_1.th29
  exact (FINSET_1.th10 hrt.1).mp (hdom.symm ▸ FINSET_1.singleton_isFinite ∅)

/-- `PRE_CIRC:19`: `card (rootTree x) = 1`. -/
theorem th19 (x : TarskiSet.{u}) : CARD_1.card (TREES_4.rootTree x) = FUNCT_3.one := by
  have hrt := TREES_4.rootTree_isDecoratedTree x
  rw [CARD_1.th62 hrt.1, (TREES_4.th3 x).1, TREES_1.th29]
  exact (CARD_1.th30 ∅).trans (by
    unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
    exact TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff z).mp h0).elim) id, Or.inr⟩)

/-- `PRE_CIRC:20`: for non-empty finite `F`, `card F - 1 = card F -' 1`. -/
theorem th20 {F : TarskiSet.{u}} (hF : FINSET_1.isFinite F) (hFne : F ≠ ∅) :
    CARD_1.card F -ᶜ FUNCT_3.one = XREAL_0.subPlus (CARD_1.card F) FUNCT_3.one := by
  have hcN := card_finite_isNatural hF
  have hc0 : CARD_1.card F ≠ ∅ := fun h0 => hFne (by
    have heq := (CARD_1.th5 F ∅).mpr (h0.trans CARD_1.th27.symm)
    obtain ⟨f, hff, _, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun F ∅).mp heq
    refine TARSKI.extensionality fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    have hfz : FUNCT_1.apply f z ∈ (∅ : TarskiSet.{u}) := hfrng ▸ (FUNCT_1.def3 hff.2).mpr ⟨z, hfdom.symm ▸ hz, rfl⟩
    exact ((XBOOLE_0.empty_iff _).mp hfz).elim)
  have h1le : FUNCT_3.one ≤ᵉ CARD_1.card F := Classical.byContradiction fun h =>
    hc0 (NAT_1.th14 hcN ⟨(XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hcN))
      (XREAL_0.real_isExtReal (nat_isReal one_isNatural))).resolve_right h,
      fun heq => h (heq ▸ XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hcN)))⟩)
  rw [XREAL_0.def2, ite_eq_left (XREAL_1.th48 (nat_isReal one_isNatural) (nat_isReal hcN) h1le)]

/-- `PRE_CIRC:21`: `dom f, dom g are_equipotent ↔ f, g are_equipotent`. -/
theorem th21 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    TARSKI.are_equipotent (RELAT_1.dom f) (RELAT_1.dom g) ↔ TARSKI.are_equipotent f g := by
  have hf_eq := func_equipotent_dom hf
  have hg_eq := func_equipotent_dom hg
  exact ⟨fun h => WELLORD2.th15 (WELLORD2.are_equipotent_symm hf_eq) (WELLORD2.th15 h hg_eq),
         fun h => WELLORD2.th15 hf_eq (WELLORD2.th15 h (WELLORD2.are_equipotent_symm hg_eq))⟩

/-- `PRE_CIRC:22`: for finite functions `f, g` with disjoint domains, `card (f +* g) = card f + card g`. -/
theorem th22 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hffin : FINSET_1.isFinite f)
    (hg : FUNCT_1.isFunction g) (hgfin : FINSET_1.isFinite g)
    (hmiss : XBOOLE_0.misses (RELAT_1.dom f) (RELAT_1.dom g)) :
    CARD_1.card (FUNCT_4.override f g) = CARD_1.card f +ᶜ CARD_1.card g := by
  rw [CARD_1.th62 (FUNCT_4.override_isFunction f g), FUNCT_4.override_dom,
      CARD_1.th62 hf, CARD_1.th62 hg]
  exact card_union_disjoint_finite ((FINSET_1.th10 hf).mpr hffin) ((FINSET_1.th10 hg).mpr hgfin) hmiss

/-- `PRE_CIRC:23`: for any natural `n`, `{k ∈ NAT | n < k}` is infinite. -/
theorem th23 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ¬ FINSET_1.isFinite (sep NUMBERS.NAT (fun k => n <ᵉ k)) := by
  intro hfin
  let S := sep NUMBERS.NAT (fun k => n <ᵉ k)
  -- Injection f : NAT → S given by m ↦ m + (n + 1) shows NAT is finite, contradiction!
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT (fun m => m +ᶜ (n +ᶜ FUNCT_3.one))
  have hf11 : FUNCT_1.isOneToOne f := by
    intro m1 m2 hm1 hm2 heq
    rw [hfdom] at hm1 hm2
    rw [hfapp m1 hm1, hfapp m2 hm2] at heq
    exact XCMPLX_1.th2 (nat_isComplex hm1) (nat_isComplex hm2)
      (nat_isComplex (NAT_1.add_isNatural hn one_isNatural)) heq
  have hfrng : RELAT_1.rng f ⊆ S := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
    rw [hfdom] at hm; rw [hfapp m hm]
    have hm1 := NAT_1.add_isNatural hm (NAT_1.add_isNatural hn one_isNatural)
    refine (sep_iff NUMBERS.NAT _ _).mpr ⟨hm1, ?_⟩
    have hn_lt_n1 : n <ᵉ (n +ᶜ FUNCT_3.one) :=
      XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hn) ⟨NAT_1.th2 one_isNatural, XBOOLEAN.FALSE_ne_TRUE⟩
    have hle : (n +ᶜ FUNCT_3.one) ≤ᵉ (m +ᶜ (n +ᶜ FUNCT_3.one)) := by
      rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex (NAT_1.add_isNatural hn one_isNatural))]
      exact NAT_1.th11 (NAT_1.add_isNatural hn one_isNatural) hm
    exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hn))
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn one_isNatural)))
      (XREAL_0.real_isExtReal (nat_isReal hm1)) hn_lt_n1.1 hle,
      fun heq => hn_lt_n1.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hn))
        (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn one_isNatural)))
        hn_lt_n1.1 (by rw [← heq] at hle; exact hle))⟩
  have hNAT_fin : FINSET_1.isFinite (NUMBERS.NAT : TarskiSet.{u}) :=
    equipotent_isFinite (FINSET_1.th1 hfrng hfin)
      (WELLORD2.are_equipotent_symm ((WELLORD2.are_equipotent_fun NUMBERS.NAT (RELAT_1.rng f)).mpr
        ⟨f, hff, hf11, hfdom, rfl⟩))
  obtain ⟨p, hpf, hprng, hpnat⟩ := hNAT_fin
  have hcard_le : CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) ⊆ CARD_1.card (RELAT_1.dom p) := by
    have h1 := (CARD_1.th12 (RELAT_1.rng p) (RELAT_1.dom p)).mpr ⟨p, hpf, rfl, fun _ h => h⟩
    rw [hprng] at h1; exact h1
  rw [CARD_1.card_of_cardinal CARD_1.omega_isCardinal] at hcard_le
  have hdomO : ORDINAL1.isOrdinal (RELAT_1.dom p) :=
    ORDINAL1.th13 (CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal) hpnat
  exact ORDINAL1.not_mem_self _ (XBOOLE_1.th1 hcard_le (CARD_1.th8 hdomO) _ hpnat)

end PRE_CIRC
