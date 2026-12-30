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
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_7
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.PBOOLE
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.SETWISEO
public import MizarCCL.SETWOP_2
public import MizarCCL.FINSOP_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.NAT_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQOP
public import MizarCCL.RFINSEQ
public import MizarCCL.RVSUM_1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.RFUNCT_3
public import MizarCCL.WSIERP_1
public import MizarCCL.CLASSES1
public import MizarCCL.ARROW
public import MizarCCL.AXIOMS

/-!
# PRE_POLY — Preliminaries to Polynomials

Complete Lean 4 translation of Mizar MML article `PRE_POLY` (index 137, by Andrzej Trybulec).
-/

@[expose] public section

namespace PRE_POLY

open TarskiSet
open XCMPLX_0 (add mul sub)
open XXREAL_0 (le lt)
open XREAL_0 (subPlus)
open ORDINAL1 (isNatural)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:65 " -' " => XREAL_0.subPlus
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local arithmetic & set helpers -/

private theorem natR {n : TarskiSet.{u}} (hn : isNatural n) : XREAL_0.isReal n :=
  INT_1.integer_isReal (INT_1.natural_isInteger hn)

private theorem natC {n : TarskiSet.{u}} (hn : isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (natR hn)

private theorem natE {n : TarskiSet.{u}} (hn : isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (natR hn)

private theorem zero_isNat : isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNat : isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem two_isNat : isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNat

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => one_ne_zero h.symm⟩

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hx
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs (natR zero_isNat) (natR zero_isNat),
      ARYTM_0.th11 hr (natR zero_isNat) rfl, ARYTM_0.th11 hs (natR zero_isNat) rfl]

private theorem zero_add_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : (∅ : TarskiSet.{u}) +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (natC zero_isNat) hx, add_zero_c hx]

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hlt : i <ᵉ j) :
    (i +ᶜ FUNCT_3.one) ≤ᵉ j := by
  rcases XXREAL_0.le_connected (natE (NAT_1.add_isNatural hi one_isNat)) (natE hj) with hle | hle
  · exact hle
  · by_cases heq : j = i +ᶜ FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (natE (NAT_1.add_isNatural hi one_isNat))
    · exact absurd (XXREAL_0.th1 (natE hi) (natE hj) hlt.1 ((NAT_1.th13 hj hi).mp ⟨hle, heq⟩)) hlt.2

private theorem lt_trans_n {a b c : TarskiSet.{u}}
    (ha : isNatural a) (hb : isNatural b) (hc : isNatural c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (natE ha) (natE hb) (natE hc) hab.1 hbc.1, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (natE ha) (natE hb) hab.1 hbc.1)⟩

private theorem lt_of_lt_of_le_n {a b c : TarskiSet.{u}}
    (ha : isNatural a) (hb : isNatural b) (hc : isNatural c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (natE ha) (natE hb) (natE hc) hab.1 hbc, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (natE ha) (natE hb) hab.1 hbc)⟩

private theorem sub_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x -ᶜ ∅ = x := by
  have h := XCMPLX_1.th27 hx (natC zero_isNat)
  rw [add_zero_c (XCMPLX_0.sub_isComplex hx (natC zero_isNat))] at h
  exact h.symm

private theorem concat_isFinSeqOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun y hy => by
    rw [FINSEQ_1.th31 hp.1 hq.1] at hy
    rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
    · exact hp.2 y h1
    · exact hq.2 y h2⟩

private theorem singleton_isFinSeqOf {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
  ⟨FINSEQ_1.singletonSeq_isFinSequence d, fun y hy => by
    rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).2] at hy
    exact (TARSKI.def1 d y).mp hy ▸ hd⟩

private theorem card_dom_eq_rng {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    CARD_1.card (RELAT_1.dom f) = CARD_1.card (RELAT_1.rng f) :=
  (CARD_1.th5 (RELAT_1.dom f) (RELAT_1.rng f)).mp ⟨f,
    fun x hx => ⟨FUNCT_1.apply f x, (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩, (FUNCT_1.def2 (f := f)).1 hx⟩,
    fun y hy => by obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact ⟨x, hx, (FUNCT_1.def2 (f := f)).1 hx⟩,
    fun x1 y1 x2 y2 h1 h2 =>
      let ⟨hx1, hy1⟩ := (FUNCT_1.th1 hf.2).mp h1
      let ⟨hx2, hy2⟩ := (FUNCT_1.th1 hf.2).mp h2
      ⟨fun h => by subst h; exact hy1.trans hy2.symm, fun h => h11 x1 x2 hx1 hx2 (hy1.symm.trans (h.trans hy2))⟩⟩

private theorem nat_min (Q : TarskiSet.{u} → Prop)
    (hex : ∃ k, isNatural k ∧ Q k) :
    ∃ m, isNatural m ∧ Q m ∧ ∀ k, isNatural k → Q k → m ≤ᵉ k := by
  apply Classical.byContradiction; intro hnone
  have hnot : ∀ k, isNatural k → ¬ Q k := by
    refine NAT_1.sch_CompInd (fun k => ¬ Q k) ?_
    intro k hk ih hQk
    apply hnone
    refine ⟨k, hk, hQk, fun n hn hQn => ?_⟩
    rcases XXREAL_0.le_connected (natE hk) (natE hn) with hle | hle
    · exact hle
    · by_cases heq : n = k
      · rw [heq]; exact XXREAL_0.le_refl (natE hk)
      · exact absurd hQn (ih n hn ⟨hle, heq⟩)
  obtain ⟨k, hk, hQk⟩ := hex
  exact hnot k hk hQk

/-! ## Section 1: `FlattenSeq`, `sch_Regr1`, `sch_SubFinite`, `SgmX` (`Def1`–`Def2`, `Th1`–`Th11`) -/

private theorem isElement_of_mem {x X : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  Or.inr ⟨fun hem => hem ⟨x, hx⟩, hx⟩

private theorem mem_of_isElement {x X : TarskiSet.{u}} (hX : X ≠ ∅) (hx : SUBSET_1.isElement x X) : x ∈ X :=
  hx.elim (fun h => absurd (TARSKI.th1 fun z => ⟨fun hz => (h.1 ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩) hX)
    (fun h => h.2)

/-- Redefinition: `p ^ q ∈ D*` for `p, q ∈ D*`. -/
theorem redef_concat_finSeqs {D p q : TarskiSet.{u}}
    (hp : p ∈ FINSEQ_1.finSeqs D) (hq : q ∈ FINSEQ_1.finSeqs D) :
    FINSEQ_1.concat p q ∈ FINSEQ_1.finSeqs D :=
  (FINSEQ_1.def11 D _).mpr (concat_isFinSeqOf
    ((FINSEQ_1.def11 D p).mp hp) ((FINSEQ_1.def11 D q).mp hq))

/-- Existential registration: empty element of `D*`. -/
theorem reg_finSeqs_empty (D : TarskiSet.{u}) :
    ∃ p : TarskiSet.{u}, p ∈ FINSEQ_1.finSeqs D ∧ XBOOLE_0.isEmpty p :=
  ⟨∅, (FINSEQ_1.def11 D ∅).mpr (FINSEQ_1.emptySeq_isFinSequenceOf D), fun ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp hx⟩

/-- Redefinition: `<*> D ∈ D*` is empty. -/
theorem redef_emptySeq_finSeqs (D : TarskiSet.{u}) :
    FINSEQ_1.emptySeq D ∈ FINSEQ_1.finSeqs D ∧ XBOOLE_0.isEmpty (FINSEQ_1.emptySeq D) :=
  ⟨(FINSEQ_1.def11 D _).mpr (FINSEQ_1.emptySeq_isFinSequenceOf D), fun ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp hx⟩

/-- Redefinition: `<*d*> ∈ D*` for `d ∈ D`. -/
theorem redef_singletonSeq_finSeqs {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_1.singletonSeq d ∈ FINSEQ_1.finSeqs D :=
  (FINSEQ_1.def11 D _).mpr (singleton_isFinSeqOf hd)

/-- Cluster registration: elements of `X*` are `FinSequence`-like. -/
theorem reg_finSeqs_isFinSequence {X p : TarskiSet.{u}} (hp : p ∈ FINSEQ_1.finSeqs X) :
    FINSEQ_1.isFinSequence p :=
  ((FINSEQ_1.def11 X p).mp hp).1

private theorem finSeqs_nonEmpty (D : TarskiSet.{u}) : FINSEQ_1.finSeqs D ≠ ∅ := by
  intro h0
  have h := (redef_emptySeq_finSeqs D).1
  rw [h0] at h
  exact (XBOOLE_0.empty_iff _).mp h

theorem concatBinOp_exists (D : TarskiSet.{u}) :
    ∃ g : TarskiSet.{u}, BINOP_1.isBinOp g (FINSEQ_1.finSeqs D) ∧
      ∀ p q, p ∈ FINSEQ_1.finSeqs D → q ∈ FINSEQ_1.finSeqs D →
        FUNCT_1.apply g (TARSKI.pair p q) = FINSEQ_1.concat p q :=
  BINOP_1.sch_Lambda2 (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D)
    FINSEQ_1.concat (fun _ _ hp hq => redef_concat_finSeqs hp hq)

noncomputable def concatBinOp (D : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (concatBinOp_exists D)

theorem concatBinOp_spec (D : TarskiSet.{u}) :
    BINOP_1.isBinOp (concatBinOp D) (FINSEQ_1.finSeqs D) ∧
    ∀ p q, p ∈ FINSEQ_1.finSeqs D → q ∈ FINSEQ_1.finSeqs D →
      FUNCT_1.apply (concatBinOp D) (TARSKI.pair p q) = FINSEQ_1.concat p q :=
  Classical.choose_spec (concatBinOp_exists D)

private theorem concatBinOp_unity (D : TarskiSet.{u}) :
    BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) (concatBinOp D) (FINSEQ_1.finSeqs D) := by
  have ⟨_, hspec⟩ := concatBinOp_spec D
  have h0 : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs D := (redef_emptySeq_finSeqs D).1
  have hne := finSeqs_nonEmpty D
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha' : a ∈ FINSEQ_1.finSeqs D := mem_of_isElement hne ha
    change FUNCT_1.apply (concatBinOp D) (TARSKI.pair ∅ a) = a
    rw [hspec ∅ a h0 ha']; exact (FINSEQ_1.th34 (reg_finSeqs_isFinSequence ha')).2
  · have ha' : a ∈ FINSEQ_1.finSeqs D := mem_of_isElement hne ha
    change FUNCT_1.apply (concatBinOp D) (TARSKI.pair a ∅) = a
    rw [hspec a ∅ ha' h0]; exact (FINSEQ_1.th34 (reg_finSeqs_isFinSequence ha')).1

private theorem concatBinOp_havingAUnity (D : TarskiSet.{u}) :
    SETWISEO.isHavingAUnity (concatBinOp D) (FINSEQ_1.finSeqs D) :=
  ⟨∅, isElement_of_mem (redef_emptySeq_finSeqs D).1, concatBinOp_unity D⟩

private theorem concatBinOp_assoc (D : TarskiSet.{u}) :
    BINOP_1.isAssociative (concatBinOp D) (FINSEQ_1.finSeqs D) := by
  have ⟨_, hspec⟩ := concatBinOp_spec D
  have hne := finSeqs_nonEmpty D
  intro a b c ha hb hc
  have ha' : a ∈ FINSEQ_1.finSeqs D := mem_of_isElement hne ha
  have hb' : b ∈ FINSEQ_1.finSeqs D := mem_of_isElement hne hb
  have hc' : c ∈ FINSEQ_1.finSeqs D := mem_of_isElement hne hc
  change FUNCT_1.apply (concatBinOp D) (TARSKI.pair a (FUNCT_1.apply (concatBinOp D) (TARSKI.pair b c))) =
         FUNCT_1.apply (concatBinOp D) (TARSKI.pair (FUNCT_1.apply (concatBinOp D) (TARSKI.pair a b)) c)
  rw [hspec a b ha' hb', hspec b c hb' hc',
      hspec a (FINSEQ_1.concat b c) ha' (redef_concat_finSeqs hb' hc'),
      hspec (FINSEQ_1.concat a b) c (redef_concat_finSeqs ha' hb') hc']
  exact (FINSEQ_1.th32 (reg_finSeqs_isFinSequence ha') (reg_finSeqs_isFinSequence hb')
    (reg_finSeqs_isFinSequence hc')).symm

/-- `PRE_POLY:def 1` — `FlattenSeq F` for `F : FinSequence of D*`. -/
noncomputable def FlattenSeq (D F : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp (FINSEQ_1.finSeqs D) (concatBinOp D) F

theorem def1 {D F : TarskiSet.{u}} (_hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F) :
    ∃ g : TarskiSet.{u}, BINOP_1.isBinOp g (FINSEQ_1.finSeqs D) ∧
      (∀ p q, p ∈ FINSEQ_1.finSeqs D → q ∈ FINSEQ_1.finSeqs D →
        FUNCT_1.apply g (TARSKI.pair p q) = FINSEQ_1.concat p q) ∧
      FlattenSeq D F = FINSOP_1.foldOp (FINSEQ_1.finSeqs D) g F :=
  ⟨concatBinOp D, (concatBinOp_spec D).1, (concatBinOp_spec D).2, rfl⟩

theorem def1_unique {D F g : TarskiSet.{u}}
    (hg : BINOP_1.isBinOp g (FINSEQ_1.finSeqs D))
    (hgspec : ∀ p q, p ∈ FINSEQ_1.finSeqs D → q ∈ FINSEQ_1.finSeqs D →
      FUNCT_1.apply g (TARSKI.pair p q) = FINSEQ_1.concat p q) :
    FlattenSeq D F = FINSOP_1.foldOp (FINSEQ_1.finSeqs D) g F := by
  have heq : concatBinOp D = g :=
    BINOP_1.th2 (concatBinOp_spec D).1 hg fun p q hp hq => by
      have hp' := mem_of_isElement (finSeqs_nonEmpty D) hp
      have hq' := mem_of_isElement (finSeqs_nonEmpty D) hq
      change FUNCT_1.apply (concatBinOp D) (TARSKI.pair p q) = FUNCT_1.apply g (TARSKI.pair p q)
      rw [(concatBinOp_spec D).2 p q hp' hq', hgspec p q hp' hq']
  unfold FlattenSeq; rw [heq]

theorem FlattenSeq_mem {D F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F) :
    FlattenSeq D F ∈ FINSEQ_1.finSeqs D :=
  FINSOP_1.foldOp_mem (finSeqs_nonEmpty D) (concatBinOp_spec D).1 hF (Or.inl (concatBinOp_havingAUnity D))

/-- `PRE_POLY:1` — `FlattenSeq <*d*> = d`. -/
theorem th1 {D d : TarskiSet.{u}} (hd : d ∈ FINSEQ_1.finSeqs D) :
    FlattenSeq D (FINSEQ_1.singletonSeq d) = d :=
  FINSOP_1.th11 (finSeqs_nonEmpty D) (concatBinOp_spec D).1 hd

/-- `PRE_POLY:2` — `FlattenSeq <*>(D*) = <*>D`. -/
theorem th2 (D : TarskiSet.{u}) :
    FlattenSeq D (FINSEQ_1.emptySeq (FINSEQ_1.finSeqs D)) = FINSEQ_1.emptySeq D := by
  unfold FlattenSeq FINSEQ_1.emptySeq
  rw [FINSOP_1.th10 (finSeqs_nonEmpty D) (concatBinOp_spec D).1 (concatBinOp_havingAUnity D)]
  have hu := SETWISEO.unity_spec (concatBinOp_havingAUnity D)
  have huEl := SETWISEO.unity_isElement (concatBinOp_havingAUnity D)
  have h1 := (concatBinOp_unity D).1 _ huEl
  have h2 := hu.2 _ (isElement_of_mem (redef_emptySeq_finSeqs D).1)
  exact h1.symm.trans h2

/-- `PRE_POLY:3` — `FlattenSeq (F ^ G) = FlattenSeq F ^ FlattenSeq G`. -/
theorem th3 {D F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F)
    (hG : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G) :
    FlattenSeq D (FINSEQ_1.concat F G) = FINSEQ_1.concat (FlattenSeq D F) (FlattenSeq D G) := by
  unfold FlattenSeq
  rw [FINSOP_1.th5 (finSeqs_nonEmpty D) (concatBinOp_spec D).1 hF hG
        (concatBinOp_assoc D) (Or.inl (concatBinOp_havingAUnity D))]
  exact (concatBinOp_spec D).2 _ _ (FlattenSeq_mem hF) (FlattenSeq_mem hG)

/-- `PRE_POLY:4` — `FlattenSeq <*p, q*> = p ^ q`. -/
theorem th4 {D p q : TarskiSet.{u}}
    (hp : p ∈ FINSEQ_1.finSeqs D) (hq : q ∈ FINSEQ_1.finSeqs D) :
    FlattenSeq D (FINSEQ_1.pairSeq p q) = FINSEQ_1.concat p q := by
  change FlattenSeq D (FINSEQ_1.concat (FINSEQ_1.singletonSeq p) (FINSEQ_1.singletonSeq q)) = _
  rw [th3 (singleton_isFinSeqOf hp) (singleton_isFinSeqOf hq),
      th1 hp, th1 hq]

/-- `PRE_POLY:5` — `FlattenSeq <*p, q, r*> = (p ^ q) ^ r`. -/
theorem th5 {D p q r : TarskiSet.{u}}
    (hp : p ∈ FINSEQ_1.finSeqs D) (hq : q ∈ FINSEQ_1.finSeqs D) (hr : r ∈ FINSEQ_1.finSeqs D) :
    FlattenSeq D (FINSEQ_1.tripleSeq p q r) = FINSEQ_1.concat (FINSEQ_1.concat p q) r := by
  unfold FINSEQ_1.tripleSeq
  rw [th3 (concat_isFinSeqOf (singleton_isFinSeqOf hp) (singleton_isFinSeqOf hq)) (singleton_isFinSeqOf hr),
      th3 (singleton_isFinSeqOf hp) (singleton_isFinSeqOf hq), th1 hp, th1 hq, th1 hr]

/-- `PRE_POLY:6` — `F ⊆ G → FlattenSeq F ⊆ FlattenSeq G`. -/
theorem th6 {D F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F)
    (hG : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G)
    (hsub : F ⊆ G) : FlattenSeq D F ⊆ FlattenSeq D G := by
  -- Since F ⊆ G are FinSequences, len F ≤ len G and G = F ^ H for H(i) = G(len F + i)
  have hlenF := FINSEQ_1.len_isNatural hF.1
  have hlenG := FINSEQ_1.len_isNatural hG.1
  have hdomSub : RELAT_1.dom F ⊆ RELAT_1.dom G := fun x hx => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff F x).mp hx; exact (RELAT_1.dom_iff G x).mpr ⟨y, hsub _ hy⟩
  have hlenLe : FINSEQ_1.len F ≤ᵉ FINSEQ_1.len G := by
    by_cases hF0 : FINSEQ_1.len F = ∅
    · rw [hF0]; exact NAT_1.th2 hlenG
    · have hmem : FINSEQ_1.len F ∈ RELAT_1.dom F := by
        rw [← FINSEQ_1.def3 hF.1]
        exact (FINSEQ_1.th1 hlenF).mpr ⟨NAT_2.th13 one_isNat hlenF zero_lt_one (by
          rcases XXREAL_0.le_connected (natE one_isNat) (natE hlenF) with h | h
          · exact h
          · by_cases h1 : FINSEQ_1.len F = FUNCT_3.one
            · rw [h1]; exact XXREAL_0.le_refl (natE one_isNat)
            · exact absurd (NAT_1.th14 hlenF ⟨h, h1⟩) hF0) |> fun _ => by
          rcases XXREAL_0.le_connected (natE one_isNat) (natE hlenF) with h | h
          · exact h
          · by_cases h1 : FINSEQ_1.len F = FUNCT_3.one
            · rw [h1]; exact XXREAL_0.le_refl (natE one_isNat)
            · exact absurd (NAT_1.th14 hlenF ⟨h, h1⟩) hF0, XXREAL_0.le_refl (natE hlenF)⟩
      have hmemG := hdomSub _ hmem
      rw [← FINSEQ_1.def3 hG.1] at hmemG
      exact ((FINSEQ_1.th1 hlenF).mp hmemG).2
  have hdNat : isNatural (FINSEQ_1.len G -ᶜ FINSEQ_1.len F) := by
    have hge := (XREAL_1.th9 (natR hlenF) (natR hlenG) (natR hlenF)).mp hlenLe
    rw [XCMPLX_1.th14 (natC hlenF)] at hge
    exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hlenG) (INT_1.natural_isInteger hlenF)) hge)
  obtain ⟨H, hH, hHlen, hHval⟩ := FINSEQ_1.sch_SeqLambda hdNat (fun k => FUNCT_1.apply G (FINSEQ_1.len F +ᶜ k))
  have hHof : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) H := by
    refine ⟨hH, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hH.1.2).mp hy
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len G -ᶜ FINSEQ_1.len F) := by rw [← hHlen, FINSEQ_1.def3 hH]; exact hk
    have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hH k hk)
    have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
    rw [hHval k hk]
    have hfkDom : FINSEQ_1.len F +ᶜ k ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1]
      refine (FINSEQ_1.th1 (NAT_1.add_isNatural hlenF hkN)).mpr ⟨?_, ?_⟩
      · rw [XCMPLX_0.add_comm (natC hlenF) (natC hkN)]
        exact XXREAL_0.th2 (natE one_isNat) (natE hkN) (natE (NAT_1.add_isNatural hkN hlenF)) h1k (NAT_1.th11 hkN hlenF)
      · have h1 := (XREAL_1.th6 (natR hkN) (natR hdNat) (natR hlenF)).mp hkLe
        rw [XCMPLX_0.add_comm (natC hkN) (natC hlenF),
            ← XCMPLX_1.th27 (natC hlenG) (natC hlenF)] at h1
        exact h1
    exact hG.2 _ ((FUNCT_1.def3 hG.1.1.2).mpr ⟨_, hfkDom, rfl⟩)
  have hEq : G = FINSEQ_1.concat F H := by
    have hlenC : FINSEQ_1.len (FINSEQ_1.concat F H) = FINSEQ_1.len G := by
      rw [FINSEQ_1.th22 hF.1 hH, hHlen, XCMPLX_0.add_comm (natC hlenF) (natC hdNat),
          ← XCMPLX_1.th27 (natC hlenG) (natC hlenF)]
    refine FUNCT_1.th2 hG.1.1 (FINSEQ_1.concat_isFinSequence hF.1 hH).1
      (by rw [← FINSEQ_1.def3 hG.1, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hF.1 hH), hlenC]) ?_
    intro k hk
    by_cases hkF : k ∈ RELAT_1.dom F
    · rw [(FINSEQ_1.def7 hF.1 hH).2.1 k hkF]
      have hp : TARSKI.pair k (FUNCT_1.apply F k) ∈ G := hsub _ ((FUNCT_1.def2 (f := F)).1 hkF)
      exact ((FUNCT_1.th1 hG.1.1.2).mp hp).2.symm
    · have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hG.1 k hk)
      have hkSegG : k ∈ FINSEQ_1.Seg (FINSEQ_1.len G) := by rwa [FINSEQ_1.def3 hG.1]
      have ⟨h1k, hkLeG⟩ := (FINSEQ_1.th1 hkN).mp hkSegG
      have hFk : FINSEQ_1.len F <ᵉ k := by
        rcases XXREAL_0.le_connected (natE hkN) (natE hlenF) with h | h
        · exact absurd (by rw [← FINSEQ_1.def3 hF.1]; exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, h⟩) hkF
        · exact ⟨h, fun heq => hkF (by rw [← FINSEQ_1.def3 hF.1]; exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, heq ▸ XXREAL_0.le_refl (natE hlenF)⟩)⟩
      let j := k -ᶜ FINSEQ_1.len F
      have hjN : isNatural j := by
        have hge := (XREAL_1.th9 (natR hlenF) (natR hkN) (natR hlenF)).mp hFk.1
        rw [XCMPLX_1.th14 (natC hlenF)] at hge
        exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hkN) (INT_1.natural_isInteger hlenF)) hge)
      have hjPos : (∅ : TarskiSet.{u}) <ᵉ j := XREAL_1.th50 (natR hlenF) (natR hkN) hFk
      have h1j : FUNCT_3.one ≤ᵉ j := by
        have h := nat_succ_le_of_lt zero_isNat hjN hjPos
        rwa [zero_add_c (natC one_isNat)] at h
      have hjLe : j ≤ᵉ FINSEQ_1.len G -ᶜ FINSEQ_1.len F :=
        (XREAL_1.th9 (natR hkN) (natR hlenG) (natR hlenF)).mp hkLeG
      have hjSeg : j ∈ FINSEQ_1.Seg (FINSEQ_1.len G -ᶜ FINSEQ_1.len F) :=
        (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjLe⟩
      have hjDom : j ∈ RELAT_1.dom H := by rw [← FINSEQ_1.def3 hH, hHlen]; exact hjSeg
      have hkj : k = FINSEQ_1.len F +ᶜ j := by
        rw [XCMPLX_0.add_comm (natC hlenF) (natC hjN), ← XCMPLX_1.th27 (natC hkN) (natC hlenF)]
      rw [hkj, (FINSEQ_1.def7 hF.1 hH).2.2 j hjDom, hHval j hjDom]
  rw [hEq, th3 hF hHof]
  have hflF := reg_finSeqs_isFinSequence (FlattenSeq_mem hF)
  have hflH := reg_finSeqs_isFinSequence (FlattenSeq_mem hHof)
  have h := FINSEQ_1.th21 hflF hflH
  exact Eq.subst (motive := fun t => t ⊆ FINSEQ_1.concat (FlattenSeq D F) (FlattenSeq D H)) h.symm RELAT_1.th59

/-- `PRE_POLY:sch 1` (`Regr1`) — downward induction on `Nat` from `n` to `0`. -/
theorem sch_Regr1 {n : TarskiSet.{u}} (hn : isNatural n) (P : TarskiSet.{u} → Prop)
    (hbase : P n)
    (hstep : ∀ k, isNatural k → k ≤ᵉ n → P k → (∅ : TarskiSet.{u}) <ᵉ k → P (k -ᶜ FUNCT_3.one)) :
    ∀ k, isNatural k → k ≤ᵉ n → P k := by
  have hAux : ∀ j, isNatural j → (j ≤ᵉ n → P (n -ᶜ j)) := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ n → P (n -ᶜ j)) ?_ ?_
    · intro _; rw [sub_zero_c (natC hn)]; exact hbase
    · intro j hj ih hj1n
      have hjn : j ≤ᵉ n :=
        XXREAL_0.th2 (natE hj) (natE (NAT_1.add_isNatural hj one_isNat)) (natE hn) (NAT_1.th11 hj one_isNat) hj1n
      have hnjNat : isNatural (n -ᶜ j) := by
        have hge := (XREAL_1.th9 (natR hj) (natR hn) (natR hj)).mp hjn
        rw [XCMPLX_1.th14 (natC hj)] at hge
        exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hn) (INT_1.natural_isInteger hj)) hge)
      have hnj_le_n : (n -ᶜ j) ≤ᵉ n := by
        have h := XREAL_1.th13 (natR hn) (natR hn) (natR zero_isNat) (natR hj)
          (XXREAL_0.le_refl (natE hn)) (NAT_1.th2 hj)
        rwa [sub_zero_c (natC hn)] at h
      have hnj_pos : (∅ : TarskiSet.{u}) <ᵉ (n -ᶜ j) := by
        have hjlt : j <ᵉ n :=
          lt_of_lt_of_le_n hj (NAT_1.add_isNatural hj one_isNat) hn
            ((NAT_1.th13 hj hj).mpr (XXREAL_0.le_refl (natE hj))) hj1n
        have h := XREAL_1.th50 (natR hj) (natR hn) hjlt
        exact h
      have hsub : (n -ᶜ (j +ᶜ FUNCT_3.one)) = ((n -ᶜ j) -ᶜ FUNCT_3.one) :=
        XCMPLX_1.th36 (natC hn) (natC hj) (natC one_isNat)
      rw [hsub]
      exact hstep (n -ᶜ j) hnjNat hnj_le_n (ih hjn) hnj_pos
  intro k hk hkn
  have hnkNat : isNatural (n -ᶜ k) := by
    have hge := (XREAL_1.th9 (natR hk) (natR hn) (natR hk)).mp hkn
    rw [XCMPLX_1.th14 (natC hk)] at hge
    exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hn) (INT_1.natural_isInteger hk)) hge)
  have hnk_le : (n -ᶜ k) ≤ᵉ n := by
    have h := XREAL_1.th13 (natR hn) (natR hn) (natR zero_isNat) (natR hk)
      (XXREAL_0.le_refl (natE hn)) (NAT_1.th2 hk)
    rwa [sub_zero_c (natC hn)] at h
  have h := hAux (n -ᶜ k) hnkNat hnk_le
  rwa [XCMPLX_1.th18 (natC hn) (natC hk)] at h

/-- Cluster registration: `Seg (n + 1)` is non-empty. -/
theorem reg_Seg_succ_nonEmpty {n : TarskiSet.{u}} (hn : isNatural n) :
    FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) ≠ ∅ := by
  intro h0
  have hmem : FUNCT_3.one ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (natE one_isNat), by
      rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn⟩
  rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem

/-- `PRE_POLY:7` — `{} |_2 A = {}`. -/
theorem th7 (A : TarskiSet.{u}) : WELLORD1.restrict2 (∅ : TarskiSet.{u}) A = ∅ := by
  apply TARSKI.th1; intro x
  unfold WELLORD1.restrict2; rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ((XBOOLE_0.empty_iff _).mp h).elim⟩

/-- Existential registrations for `Fin X`. -/
theorem reg_Fin_nonEmpty_subset (X : TarskiSet.{u}) :
    ∃ F : TarskiSet.{u}, F ⊆ FINSUB_1.Fin X ∧ F ≠ ∅ :=
  ⟨TARSKI.singleton ∅, fun y hy => by
    rw [(TARSKI.def1 ∅ y).mp hy]
    exact (FINSUB_1.def5 X ∅).mpr ⟨fun _ hz => ((XBOOLE_0.empty_iff _).mp hz).elim, FINSET_1.empty_isFinite⟩,
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.def1 ∅ ∅).mpr rfl)⟩

theorem reg_Fin_withNonEmptyElements {X : TarskiSet.{u}} (hX : X ≠ ∅) :
    ∃ F : TarskiSet.{u}, F ⊆ FINSUB_1.Fin X ∧ F ≠ ∅ ∧ SETFAM_1.withNonemptyElements F := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  refine ⟨TARSKI.singleton (TARSKI.singleton x), fun y hy => ?_,
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.def1 (TARSKI.singleton x) (TARSKI.singleton x)).mpr rfl),
    fun hmem => ?_⟩
  · rw [(TARSKI.def1 _ y).mp hy]
    exact (FINSUB_1.def5 X _).mpr ⟨fun z hz => (TARSKI.def1 x z).mp hz ▸ hx, FINSET_1.singleton_isFinite x⟩
  · have heq := (TARSKI.def1 _ _).mp hmem
    exact (XBOOLE_0.empty_iff _).mp (heq.symm ▸ (TARSKI.def1 x x).mpr rfl)

/-- Redefinition: `R |_2 A` is an `Order of A` for `R : Order of X`, `A ⊆ X`. -/
theorem redef_restrict2_order {X R A : TarskiSet.{u}}
    (hR : ORDERS_1.isOrderOf R X) (hAX : A ⊆ X) :
    ORDERS_1.isOrderOf (WELLORD1.restrict2 R A) A := by
  have hpo : ORDERS_1.partiallyOrders R X := ORDERS_1.th44 hR
  exact ORDERS_1.th45 (ORDERS_1.th35 hpo hAX)

/-- `PRE_POLY:sch 2` (`SubFinite`) — finite subset induction. -/
theorem sch_SubFinite {D A : TarskiSet.{u}} (hAD : A ⊆ D) (hAfin : FINSET_1.isFinite A)
    (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ x B, x ∈ D → B ⊆ D → x ∈ A → B ⊆ A → P B → P (B ∪ TARSKI.singleton x)) :
    P A := by
  by_cases hA0 : A = ∅
  · exact hA0 ▸ h0
  · let GA := AXIOMS.sep (ZFMISC_1.bool A) P
    have hGAsub : GA ⊆ ZFMISC_1.bool A := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    have hGAne : GA ≠ ∅ := by
      intro h
      have hm : (∅ : TarskiSet.{u}) ∈ GA :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 A ∅).mpr fun _ hz => ((XBOOLE_0.empty_iff _).mp hz).elim, h0⟩
      rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    obtain ⟨B, hBGA, hBmax⟩ := FINSET_1.th6 hAfin hGAsub hGAne
    have ⟨hBbool, hPB⟩ := (AXIOMS.sep_iff _ _ _).mp hBGA
    have hBA : B ⊆ A := (ZFMISC_1.def1 A B).mp hBbool
    by_cases hEq : B = A
    · exact hEq ▸ hPB
    · exfalso
      have hdiffNe : A \ B ≠ ∅ := fun h => hEq (TARSKI.th1 fun z =>
        ⟨fun hz => hBA z hz, fun hz => Classical.byContradiction fun hnz =>
          (XBOOLE_0.empty_iff _).mp (h ▸ (XBOOLE_0.def5 A B z).mpr ⟨hz, hnz⟩)⟩)
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hdiffNe
      have ⟨hxA, hxB⟩ := (XBOOLE_0.def5 A B x).mp hx
      have hPBu : P (B ∪ TARSKI.singleton x) :=
        hstep x B (hAD x hxA) (fun z hz => hAD z (hBA z hz)) hxA hBA hPB
      have hBuA : B ∪ TARSKI.singleton x ⊆ A := fun z hz => by
        rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
        · exact hBA z h1
        · exact (TARSKI.def1 x z).mp h2 ▸ hxA
      have hBuGA : B ∪ TARSKI.singleton x ∈ GA :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 A _).mpr hBuA, hPBu⟩
      have hEq2 : B = B ∪ TARSKI.singleton x :=
        (hBmax _ hBuGA fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)).symm
      have hxIn : x ∈ B := hEq2.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl))
      exact hxB hxIn

/-- `PRE_POLY:8` — `A ⊆ B ∧ card A = card B → A = B` for finite `A, B`. -/
theorem th8 {A B : TarskiSet.{u}} (hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B)
    (hsub : A ⊆ B) (hcard : CARD_1.card A = CARD_1.card B) : A = B := by
  have hdiff : CARD_1.card (B \ A) = ∅ := by
    rw [CARD_2.th44 hB hA hsub, hcard, XCMPLX_1.th14 (natC (CARD_1.card_finite_mem_omega hB))]
  have hdiff0 : B \ A = ∅ := by
    apply Classical.byContradiction; intro hne
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    have hBAfin : FINSET_1.isFinite (B \ A) := FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) hB
    have hsub1 : TARSKI.singleton x ⊆ B \ A := fun z hz => (TARSKI.def1 x z).mp hz ▸ hx
    have h1eq : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := NUMBERS.lm2.symm
    have hcd := CARD_2.th44 hBAfin (FINSET_1.singleton_isFinite x) hsub1
    rw [hdiff, CARD_1.th30 x, h1eq] at hcd
    have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) :=
      hcd ▸ NAT_1.th2 (CARD_1.card_finite_mem_omega (FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) hBAfin))
    have h1le0 := (XREAL_1.th9 (natR one_isNat) (natR zero_isNat) (natR one_isNat)).mpr (by rwa [XCMPLX_1.th14 (natC one_isNat)])
    exact zero_lt_one.2 (XXREAL_0.th1 (natE zero_isNat) (natE one_isNat) zero_lt_one.1 h1le0)
  apply TARSKI.th1; intro z
  exact ⟨fun hz => hsub z hz, fun hz => Classical.byContradiction fun hnz =>
    (XBOOLE_0.empty_iff _).mp (hdiff0 ▸ (XBOOLE_0.def5 B A z).mpr ⟨hz, hnz⟩)⟩

/-! ## `SgmX (R, A)` (`Def2`, `Th9`–`Th11`) -/

private theorem linear_max_exists {X A R : TarskiSet.{u}}
    (_hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A) (hAne : A ≠ ∅)
    (hLin : ORDERS_1.linearlyOrders R A) :
    ∃ m, m ∈ A ∧ ∀ a, a ∈ A → TARSKI.pair a m ∈ R := by
  have hAll : ∀ B, B ⊆ A → FINSET_1.isFinite B → B ≠ ∅ →
      ∃ m, m ∈ B ∧ ∀ a, a ∈ B → TARSKI.pair a m ∈ R := by
    intro B hBA hBfin
    refine sch_SubFinite hBA hBfin (fun C => C ≠ ∅ → ∃ m, m ∈ C ∧ ∀ a, a ∈ C → TARSKI.pair a m ∈ R)
      (fun h => absurd rfl h) ?_
    intro x C _ _ hxB hCB ih _
    by_cases hC0 : C = ∅
    · subst hC0
      refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)), fun a ha => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
      · exact ((XBOOLE_0.empty_iff _).mp h1).elim
      · rw [(TARSKI.def1 x a).mp h2]; exact hLin.1 x (hBA x hxB)
    · obtain ⟨m, hmC, hmMax⟩ := ih hC0
      have hmA : m ∈ A := hBA m (hCB m hmC)
      have hxA : x ∈ A := hBA x hxB
      by_cases hxm : x = m
      · refine ⟨m, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hmC), fun a ha => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
        · exact hmMax a h1
        · rw [(TARSKI.def1 x a).mp h2, hxm]; exact hLin.1 m hmA
      · rcases hLin.2.2.2 x m hxA hmA hxm with hle | hge
        · refine ⟨m, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hmC), fun a ha => ?_⟩
          rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
          · exact hmMax a h1
          · rw [(TARSKI.def1 x a).mp h2]; exact hle
        · refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)), fun a ha => ?_⟩
          rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
          · exact hLin.2.1 a m x (hBA a (hCB a h1)) hmA hxA (hmMax a h1) hge
          · rw [(TARSKI.def1 x a).mp h2]; exact hLin.1 x hxA
  exact hAll A (fun _ h => h) hAfin hAne

theorem sgmX_exists {X A R : TarskiSet.{u}}
    (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A) (hLin : ORDERS_1.linearlyOrders R A) :
    ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf X f ∧ RELAT_1.rng f = A ∧
      ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f → n <ᵉ m →
        PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f m ∧
        TARSKI.pair (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f m) ∈ R := by
  have hInd : ∀ k, isNatural k → ∀ B, B ⊆ X → FINSET_1.isFinite B → CARD_1.card B = k →
      ORDERS_1.linearlyOrders R B →
      ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf X f ∧ RELAT_1.rng f = B ∧
        ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f → n <ᵉ m →
          PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f m ∧
          TARSKI.pair (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f m) ∈ R := by
    refine NAT_1.sch_NatInd _ ?_ ?_
    · intro B _ hBfin hcard _
      have hB0 : B = ∅ := by
        apply Classical.byContradiction; intro hne
        obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
        have h1eq : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := NUMBERS.lm2.symm
        have hcd := CARD_2.th44 hBfin (FINSET_1.singleton_isFinite x) (fun z hz => (TARSKI.def1 x z).mp hz ▸ hx)
        rw [hcard, CARD_1.th30 x, h1eq] at hcd
        have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) :=
          hcd ▸ NAT_1.th2 (CARD_1.card_finite_mem_omega (FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) hBfin))
        have h1le0 := (XREAL_1.th9 (natR one_isNat) (natR zero_isNat) (natR one_isNat)).mpr (by rwa [XCMPLX_1.th14 (natC one_isNat)])
        exact zero_lt_one.2 (XXREAL_0.th1 (natE zero_isNat) (natE one_isNat) zero_lt_one.1 h1le0)
      subst hB0
      exact ⟨∅, FINSEQ_1.emptySeq_isFinSequenceOf X, RELAT_1.th38.2,
        fun _ _ _ _ hn => ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hn)).elim⟩
    · intro k hk ih B hBX hBfin hcard hBlin
      have hBne : B ≠ ∅ := by
        intro h0; subst h0; rw [CARD_1.th27] at hcard
        have h0lt : (∅ : TarskiSet.{u}) <ᵉ (k +ᶜ FUNCT_3.one) := by
          rw [XCMPLX_0.add_comm (natC hk) (natC one_isNat)]
          exact ⟨NAT_1.th2 (NAT_1.add_isNatural one_isNat hk), fun h =>
            zero_lt_one.2 (XXREAL_0.th1 (natE zero_isNat) (natE one_isNat) zero_lt_one.1
              (h.symm ▸ NAT_1.th11 one_isNat hk))⟩
        exact h0lt.2 hcard
      obtain ⟨m, hmB, hmMax⟩ := linear_max_exists hBX hBfin hBne hBlin
      let B' := B \ TARSKI.singleton m
      have hB'B : B' ⊆ B := fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1
      have hB'X : B' ⊆ X := fun z hz => hBX z (hB'B z hz)
      have hB'fin : FINSET_1.isFinite B' := FINSET_1.subset_isFinite hB'B hBfin
      have hB'card : CARD_1.card B' = k := by
        have h1eq : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := NUMBERS.lm2.symm
        rw [CARD_2.th44 hBfin (FINSET_1.singleton_isFinite m) (fun z hz => (TARSKI.def1 m z).mp hz ▸ hmB),
            CARD_1.th30 m, h1eq, hcard, ← XCMPLX_1.th26 (natC hk) (natC one_isNat)]
      have hB'lin : ORDERS_1.linearlyOrders R B' :=
        ⟨fun a ha => hBlin.1 a (hB'B a ha),
         fun a b c ha hb hc => hBlin.2.1 a b c (hB'B a ha) (hB'B b hb) (hB'B c hc),
         fun a b ha hb => hBlin.2.2.1 a b (hB'B a ha) (hB'B b hb),
         fun a b ha hb => hBlin.2.2.2 a b (hB'B a ha) (hB'B b hb)⟩
      obtain ⟨g, hgX, hgrng, hginc⟩ := ih B' hB'X hB'fin hB'card hB'lin
      let f := FINSEQ_1.concat g (FINSEQ_1.singletonSeq m)
      have hfX : FINSEQ_1.isFinSequenceOf X f :=
        concat_isFinSeqOf hgX (singleton_isFinSeqOf (hBX m hmB))
      have hfrng : RELAT_1.rng f = B := by
        rw [FINSEQ_1.th31 hgX.1 (FINSEQ_1.singletonSeq_isFinSequence m), hgrng, ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence m)).mp rfl).2]
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
        constructor
        · rintro (⟨hz, _⟩ | rfl); exact hz; exact hmB
        · intro hz; by_cases hzm : z = m
          · exact Or.inr hzm
          · exact Or.inl ⟨hz, hzm⟩
      refine ⟨f, hfX, hfrng, fun i j hi hj hid hjd hij => ?_⟩
      have hlenG := FINSEQ_1.len_isNatural hgX.1
      have hlenF : FINSEQ_1.len f = FINSEQ_1.len g +ᶜ FUNCT_3.one := by
        rw [FINSEQ_1.th22 hgX.1 (FINSEQ_1.singletonSeq_isFinSequence m), ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence m)).mp rfl).1]
      have hdomF : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len g +ᶜ FUNCT_3.one) :=
        hlenF ▸ (FINSEQ_1.def3 hfX.1).symm
      have hdomG : RELAT_1.dom g = FINSEQ_1.Seg (FINSEQ_1.len g) := (FINSEQ_1.def3 hgX.1).symm
      have ⟨h1i, hiLe⟩ := (FINSEQ_1.th1 hi).mp (hdomF ▸ hid)
      have ⟨h1j, hjLe⟩ := (FINSEQ_1.th1 hj).mp (hdomF ▸ hjd)
      have hiLenG : i ≤ᵉ FINSEQ_1.len g :=
        (NAT_1.th13 hi hlenG).mp (lt_of_lt_of_le_n hi hj (NAT_1.add_isNatural hlenG one_isNat) hij hjLe)
      have hiDomG : i ∈ RELAT_1.dom g := hdomG.symm ▸ (FINSEQ_1.th1 hi).mpr ⟨h1i, hiLenG⟩
      have hfi : PARTFUN1.apply_at f i = FUNCT_1.apply g i :=
        (FINSEQ_1.def7 hgX.1 (FINSEQ_1.singletonSeq_isFinSequence m)).2.1 i hiDomG
      by_cases hjEq : j = FINSEQ_1.len g +ᶜ FUNCT_3.one
      · have hfj : PARTFUN1.apply_at f j = m := by
          rw [hjEq]
          exact FINSEQ_1.th42 hgX.1 m
        have hgiB' : FUNCT_1.apply g i ∈ B' := hgrng ▸ (FUNCT_1.def3 hgX.1.1.2).mpr ⟨i, hiDomG, rfl⟩
        have ⟨hgiB, hgiNeM⟩ := (XBOOLE_0.def5 _ _ _).mp hgiB'
        rw [hfi, hfj]
        exact ⟨fun heq => hgiNeM ((TARSKI.def1 m _).mpr heq), hmMax _ hgiB⟩
      · have hjLenG : j ≤ᵉ FINSEQ_1.len g := (NAT_1.th13 hj hlenG).mp ⟨hjLe, hjEq⟩
        have hjDomG : j ∈ RELAT_1.dom g := hdomG.symm ▸ (FINSEQ_1.th1 hj).mpr ⟨h1j, hjLenG⟩
        have hfj : PARTFUN1.apply_at f j = FUNCT_1.apply g j :=
          (FINSEQ_1.def7 hgX.1 (FINSEQ_1.singletonSeq_isFinSequence m)).2.1 j hjDomG
        rw [hfi, hfj]
        exact hginc i j hi hj hiDomG hjDomG hij
  exact hInd (CARD_1.card A) (CARD_1.card_finite_mem_omega hAfin) A hAX hAfin rfl hLin

private theorem sgmX_unique {X A R f g : TarskiSet.{u}}
    (hLin : ORDERS_1.linearlyOrders R A)
    (hf : FINSEQ_1.isFinSequenceOf X f) (hfrng : RELAT_1.rng f = A)
    (hfinc : ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f → n <ᵉ m →
      PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f m ∧
      TARSKI.pair (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f m) ∈ R)
    (hg : FINSEQ_1.isFinSequenceOf X g) (hgrng : RELAT_1.rng g = A)
    (hginc : ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom g → m ∈ RELAT_1.dom g → n <ᵉ m →
      PARTFUN1.apply_at g n ≠ PARTFUN1.apply_at g m ∧
      TARSKI.pair (PARTFUN1.apply_at g n) (PARTFUN1.apply_at g m) ∈ R) :
    f = g := by
  have h11f : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    have hx1N : isNatural x1 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 x1 hx1)
    have hx2N : isNatural x2 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 x2 hx2)
    rcases XXREAL_0.le_connected (natE hx1N) (natE hx2N) with hle | hle
    · by_cases h : x1 = x2; · exact h
      · exact absurd heq (hfinc x1 x2 hx1N hx2N hx1 hx2 ⟨hle, h⟩).1
    · by_cases h : x2 = x1; · exact h.symm
      · exact absurd heq.symm (hfinc x2 x1 hx2N hx1N hx2 hx1 ⟨hle, h⟩).1
  have h11g : FUNCT_1.isOneToOne g := by
    intro x1 x2 hx1 hx2 heq
    have hx1N : isNatural x1 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hg.1 x1 hx1)
    have hx2N : isNatural x2 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hg.1 x2 hx2)
    rcases XXREAL_0.le_connected (natE hx1N) (natE hx2N) with hle | hle
    · by_cases h : x1 = x2; · exact h
      · exact absurd heq (hginc x1 x2 hx1N hx2N hx1 hx2 ⟨hle, h⟩).1
    · by_cases h : x2 = x1; · exact h.symm
      · exact absurd heq.symm (hginc x2 x1 hx2N hx1N hx2 hx1 ⟨hle, h⟩).1
  have hlenEq : FINSEQ_1.len f = FINSEQ_1.len g := by
    -- card (Seg len f) = len f and Seg len f ≈ A ≈ Seg len g
    have h1 : CARD_1.card (FINSEQ_1.Seg (FINSEQ_1.len f)) = FINSEQ_1.len f :=
      FINSEQ_1.th57 (FINSEQ_1.len_isNatural hf.1)
    have h2 : CARD_1.card (FINSEQ_1.Seg (FINSEQ_1.len g)) = FINSEQ_1.len g :=
      FINSEQ_1.th57 (FINSEQ_1.len_isNatural hg.1)
    rw [← h1, ← h2, FINSEQ_1.def3 hf.1, FINSEQ_1.def3 hg.1]
    rw [card_dom_eq_rng hf.1.1 h11f, hfrng, ← hgrng, ← card_dom_eq_rng hg.1.1 h11g]
  have hdomEq : RELAT_1.dom f = RELAT_1.dom g := by
    rw [← FINSEQ_1.def3 hf.1, ← FINSEQ_1.def3 hg.1, hlenEq]
  refine FUNCT_1.th2 hf.1.1 hg.1.1 hdomEq ?_
  -- Strong induction on k ∈ dom f
  have hAll : ∀ k, isNatural k → k ∈ RELAT_1.dom f → FUNCT_1.apply f k = FUNCT_1.apply g k := by
    refine NAT_1.sch_CompInd (fun k => k ∈ RELAT_1.dom f → FUNCT_1.apply f k = FUNCT_1.apply g k) ?_
    intro k hk ih hkd
    have hkdG : k ∈ RELAT_1.dom g := hdomEq ▸ hkd
    have hfkA : FUNCT_1.apply f k ∈ A := hfrng ▸ (FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hkd, rfl⟩
    have hgkA : FUNCT_1.apply g k ∈ A := hgrng ▸ (FUNCT_1.def3 hg.1.1.2).mpr ⟨k, hkdG, rfl⟩
    obtain ⟨j, hjdG, hjEq⟩ := (FUNCT_1.def3 hg.1.1.2).mp (hgrng.symm ▸ hfkA)
    obtain ⟨i, hidF, hiEq⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hgkA)
    have hjN : isNatural j := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hg.1 j hjdG)
    have hiN : isNatural i := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 i hidF)
    by_cases hjk : j = k
    · exact hjEq.trans (hjk ▸ rfl)
    · exfalso
      have hkj : k <ᵉ j := by
        rcases XXREAL_0.le_connected (natE hk) (natE hjN) with hle | hle
        · exact ⟨hle, fun h => hjk h.symm⟩
        · have hjlt : j <ᵉ k := ⟨hle, hjk⟩
          have hjdF : j ∈ RELAT_1.dom f := hdomEq.symm ▸ hjdG
          have heq := ih j hjN hjlt hjdF
          exact hjk (h11f j k hjdF hkd (heq.trans hjEq.symm)) |>.elim
      have hki : k <ᵉ i := by
        rcases XXREAL_0.le_connected (natE hk) (natE hiN) with hle | hle
        · refine ⟨hle, fun h => hjk ?_⟩
          have hfkEq : FUNCT_1.apply f k = FUNCT_1.apply g k := h ▸ hiEq.symm
          exact h11g j k hjdG hkdG (hjEq.symm.trans hfkEq)
        · have hilt : i <ᵉ k := ⟨hle, fun h => hjk (h11g j k hjdG hkdG (hjEq.symm.trans (h ▸ hiEq.symm)))⟩
          have heq := ih i hiN hilt hidF
          exact absurd (h11g i k (hdomEq ▸ hidF) hkdG (heq.symm.trans hiEq.symm)) hilt.2
      have hR1 : TARSKI.pair (FUNCT_1.apply g k) (FUNCT_1.apply f k) ∈ R := by
        rw [hjEq]; exact (hginc k j hk hjN hkdG hjdG hkj).2
      have hR2 : TARSKI.pair (FUNCT_1.apply f k) (FUNCT_1.apply g k) ∈ R := by
        rw [hiEq]; exact (hfinc k i hk hiN hkd hidF hki).2
      have hEqFG : FUNCT_1.apply f k = FUNCT_1.apply g k :=
        hLin.2.2.1 _ _ hfkA hgkA hR2 hR1
      exact hjk (h11g j k hjdG hkdG (hjEq.symm.trans hEqFG))
  intro k hkd
  exact hAll k ((ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 k hkd)) hkd

/-- `PRE_POLY:def 2` — `SgmX (R, A)`, the unique strictly `R`-increasing FinSequence enumerating `A`. -/
noncomputable def SgmX (X R A : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : A ⊆ X ∧ FINSET_1.isFinite A ∧ ORDERS_1.linearlyOrders R A then
    Classical.choose (sgmX_exists h.1 h.2.1 h.2.2)
  else ∅

theorem def2 {X R A : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hLin : ORDERS_1.linearlyOrders R A) :
    FINSEQ_1.isFinSequenceOf X (SgmX X R A) ∧
    RELAT_1.rng (SgmX X R A) = A ∧
    ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom (SgmX X R A) →
      m ∈ RELAT_1.dom (SgmX X R A) → n <ᵉ m →
      PARTFUN1.apply_at (SgmX X R A) n ≠ PARTFUN1.apply_at (SgmX X R A) m ∧
      TARSKI.pair (PARTFUN1.apply_at (SgmX X R A) n) (PARTFUN1.apply_at (SgmX X R A) m) ∈ R := by
  unfold SgmX
  rw [dite_eq_left ⟨hAX, hAfin, hLin⟩]
  exact Classical.choose_spec (sgmX_exists hAX hAfin hLin)

/-- `PRE_POLY:9` — uniqueness of `SgmX (R, A)` for any order `R` on `X`. -/
theorem th9 {X A R f : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hR : ORDERS_1.isOrderOf R X) (hf : FINSEQ_1.isFinSequenceOf X f)
    (hfrng : RELAT_1.rng f = A)
    (hfinc : ∀ n m, isNatural n → isNatural m → n ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f → n <ᵉ m →
      PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f m ∧
      TARSKI.pair (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f m) ∈ R) :
    f = SgmX X R A := by
  have hconn : RELAT_2.isConnectedIn R A := by
    intro a b ha hb hab
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ ha)
    obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hb)
    have hnN : isNatural n := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 n hn)
    have hmN : isNatural m := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 m hm)
    have hnm : n ≠ m := fun heq => hab (congrArg (FUNCT_1.apply f) heq)
    rcases XXREAL_0.le_connected (natE hnN) (natE hmN) with hle | hle
    · exact Or.inl (hfinc n m hnN hmN hn hm ⟨hle, hnm⟩).2
    · exact Or.inr (hfinc m n hmN hnN hm hn ⟨hle, hnm.symm⟩).2
  have hpo : ORDERS_1.partiallyOrders R X := ORDERS_1.th44 hR
  have hLin : ORDERS_1.linearlyOrders R A :=
    ⟨fun a ha => hpo.1 a (hAX a ha),
     fun a b c ha hb hc => hpo.2.1 a b c (hAX a ha) (hAX b hb) (hAX c hc),
     fun a b ha hb => hpo.2.2 a b (hAX a ha) (hAX b hb),
     hconn⟩
  have ⟨hsgmX, hsgmRng, hsgmInc⟩ := def2 hAX hAfin hLin
  exact sgmX_unique hLin hf hfrng hfinc hsgmX hsgmRng hsgmInc

/-- `PRE_POLY:10` — `SgmX(R, A)` is one-to-one. -/
theorem th10 {X A R : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hLin : ORDERS_1.linearlyOrders R A) :
    FUNCT_1.isOneToOne (SgmX X R A) := by
  have ⟨hf, _, hfinc⟩ := def2 hAX hAfin hLin
  intro x1 x2 hx1 hx2 heq
  have hx1N : isNatural x1 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 x1 hx1)
  have hx2N : isNatural x2 := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 x2 hx2)
  rcases XXREAL_0.le_connected (natE hx1N) (natE hx2N) with hle | hle
  · by_cases h : x1 = x2; · exact h
    · exact absurd heq (hfinc x1 x2 hx1N hx2N hx1 hx2 ⟨hle, h⟩).1
  · by_cases h : x2 = x1; · exact h.symm
    · exact absurd heq.symm (hfinc x2 x1 hx2N hx1N hx2 hx1 ⟨hle, h⟩).1

/-- `PRE_POLY:11` — `len (SgmX(R, A)) = card A`. -/
theorem th11 {X A R : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hLin : ORDERS_1.linearlyOrders R A) :
    FINSEQ_1.len (SgmX X R A) = CARD_1.card A := by
  have ⟨hf, hfrng, _⟩ := def2 hAX hAfin hLin
  have h11 := th10 hAX hAfin hLin
  have h1 : CARD_1.card (FINSEQ_1.Seg (FINSEQ_1.len (SgmX X R A))) = FINSEQ_1.len (SgmX X R A) :=
    FINSEQ_1.th57 (FINSEQ_1.len_isNatural hf.1)
  calc FINSEQ_1.len (SgmX X R A) = CARD_1.card (FINSEQ_1.Seg (FINSEQ_1.len (SgmX X R A))) := h1.symm
    _ = CARD_1.card (RELAT_1.dom (SgmX X R A)) := by rw [FINSEQ_1.def3 hf.1]
    _ = CARD_1.card (RELAT_1.rng (SgmX X R A)) := card_dom_eq_rng hf.1.1 h11
    _ = CARD_1.card A := by rw [hfrng]

private theorem msLam_fun (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (PBOOLE.msLambda I F) := (PBOOLE.msLambda_isManySortedSet I F).1

private theorem msLam_dom (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    RELAT_1.dom (PBOOLE.msLambda I F) = I := (PBOOLE.msLambda_isManySortedSet I F).2

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = ∅ := by
  exact Classical.byContradiction fun hne => by
    have h1 := (FINSEQ_1.th20 hp).mp hne
    rw [hlen] at h1
    exact one_ne_zero (XXREAL_0.th1 (natE one_isNat) (natE zero_isNat) h1 (NAT_1.th2 one_isNat))

/-! ## Section 2: `Del`, `FinSequence-yielding`, `F ^^ G`, `PFuncs`, `SgmX` extrema, `Card`, `FlattenSeq` indexing (`Def3`–`Def4`, `Th12`–`Th32`) -/

/-- `PRE_POLY:12` — `len M = n + 1 → len Del(M, n + 1) = n`. -/
theorem th12 {M n : TarskiSet.{u}} (hM : FINSEQ_1.isFinSequence M) (hn : isNatural n)
    (hlen : FINSEQ_1.len M = n +ᶜ FUNCT_3.one) :
    FINSEQ_1.len (FINSEQ_3.Del M (n +ᶜ FUNCT_3.one)) = n := by
  have hmem : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM, hlen]
    refine (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨?_, XXREAL_0.le_refl (natE (NAT_1.add_isNatural hn one_isNat))⟩
    rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn
  exact FINSEQ_3.th109 hM hn hlen hmem

/-- `PRE_POLY:13` — `len M = n + 1 → M = Del(M, len M) ^ <*M.(len M)*>`. -/
theorem th13 {M n : TarskiSet.{u}} (hM : FINSEQ_1.isFinSequence M) (hn : isNatural n)
    (hlen : FINSEQ_1.len M = n +ᶜ FUNCT_3.one) :
    M = FINSEQ_1.concat (FINSEQ_3.Del M (FINSEQ_1.len M)) (FINSEQ_1.singletonSeq (FUNCT_1.apply M (FINSEQ_1.len M))) := by
  have hDel := FINSEQ_3.del_isFinSequence (i := FINSEQ_1.len M) hM
  have hDelLen : FINSEQ_1.len (FINSEQ_3.Del M (FINSEQ_1.len M)) = n := by
    rw [hlen]; exact th12 hM hn hlen
  have hSing := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply M (FINSEQ_1.len M))
  have hRhs := FINSEQ_1.concat_isFinSequence hDel hSing
  have hRhsLen : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_3.Del M (FINSEQ_1.len M))
      (FINSEQ_1.singletonSeq (FUNCT_1.apply M (FINSEQ_1.len M)))) = FINSEQ_1.len M := by
    rw [FINSEQ_1.th22 hDel hSing, hDelLen, ((FINSEQ_1.th40 hSing).mp rfl).1, hlen]
  refine FUNCT_1.th2 hM.1 hRhs.1
    (by rw [← FINSEQ_1.def3 hM, ← FINSEQ_1.def3 hRhs, hRhsLen]) ?_
  intro k hk
  have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hM k hk)
  have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len M) := by rwa [FINSEQ_1.def3 hM]
  have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
  by_cases hkeq : k = FINSEQ_1.len M
  · subst hkeq
    have hidx : FINSEQ_1.len M = FINSEQ_1.len (FINSEQ_3.Del M (FINSEQ_1.len M)) +ᶜ FUNCT_3.one := by rw [hDelLen, hlen]
    exact ((congrArg (FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_3.Del M (FINSEQ_1.len M)) (FINSEQ_1.singletonSeq (FUNCT_1.apply M (FINSEQ_1.len M))))) hidx).trans (FINSEQ_1.th42 hDel _)).symm
  · have hkLt : k <ᵉ FINSEQ_1.len M := ⟨hkLe, hkeq⟩
    have hkLeN : k ≤ᵉ n := (NAT_1.th13 hkN hn).mp (hlen ▸ hkLt)
    have hkDel : k ∈ RELAT_1.dom (FINSEQ_3.Del M (FINSEQ_1.len M)) := by
      rw [← FINSEQ_1.def3 hDel, hDelLen]
      exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkLeN⟩
    rw [(FINSEQ_1.def7 hDel hSing).2.1 k hkDel,
        FINSEQ_3.th110 hM hkN (FINSEQ_1.len_isNatural hM) hkLt]

/-- `PRE_POLY:def 3` — `IT is FinSequence-yielding`. -/
def isFinSeqYielding (IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.dom IT → FINSEQ_1.isFinSequence (FUNCT_1.apply IT x)

/-- Registration: there exists a `FinSequence-yielding` function (`∅`). -/
theorem reg_isFinSeqYielding_exists :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ isFinSeqYielding f :=
  ⟨∅, FUNCT_1.empty_isFunction, fun _ hx => ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hx)).elim⟩

/-- `PRE_POLY:def 4` — pointwise concatenation `F ^^ G` of FinSequence-yielding functions. -/
noncomputable def concatFun (F G : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom F ∩ RELAT_1.dom G)
    (fun i => FINSEQ_1.concat (FUNCT_1.apply F i) (FUNCT_1.apply G i))

theorem def4 {F G : TarskiSet.{u}} (hF : isFinSeqYielding F) (hG : isFinSeqYielding G) :
    FUNCT_1.isFunction (concatFun F G) ∧
    isFinSeqYielding (concatFun F G) ∧
    RELAT_1.dom (concatFun F G) = RELAT_1.dom F ∩ RELAT_1.dom G ∧
    ∀ i, i ∈ RELAT_1.dom (concatFun F G) →
      FUNCT_1.apply (concatFun F G) i = FINSEQ_1.concat (FUNCT_1.apply F i) (FUNCT_1.apply G i) := by
  have hfn := msLam_fun (RELAT_1.dom F ∩ RELAT_1.dom G)
    (fun i => FINSEQ_1.concat (FUNCT_1.apply F i) (FUNCT_1.apply G i))
  have hdom := msLam_dom (RELAT_1.dom F ∩ RELAT_1.dom G)
    (fun i => FINSEQ_1.concat (FUNCT_1.apply F i) (FUNCT_1.apply G i))
  have hval : ∀ i, i ∈ RELAT_1.dom (concatFun F G) →
      FUNCT_1.apply (concatFun F G) i = FINSEQ_1.concat (FUNCT_1.apply F i) (FUNCT_1.apply G i) :=
    fun i hi => PBOOLE.msLambda_apply _ (hdom ▸ hi)
  refine ⟨hfn, fun i hi => ?_, hdom, hval⟩
  rw [hval i hi]
  have ⟨hiF, hiG⟩ := (XBOOLE_0.def4 _ _ _).mp (hdom ▸ hi)
  exact FINSEQ_1.concat_isFinSequence (hF i hiF) (hG i hiG)

/-- `PRE_POLY:14` — non-empty `V, C` have a non-empty partial function in `PFuncs(V, C)`. -/
theorem th14 {V C : TarskiSet.{u}} (hV : V ≠ ∅) (hC : C ≠ ∅) :
    ∃ f : TarskiSet.{u}, f ∈ PARTFUN1.PFuncs V C ∧ f ≠ ∅ := by
  obtain ⟨v, hv⟩ := XBOOLE_0.th7 hV
  obtain ⟨c, hc⟩ := XBOOLE_0.th7 hC
  let f := TARSKI.singleton (TARSKI.pair v c)
  have hfRel : RELSET_1.isRelationOf f V C := fun z hz => by
    rw [(TARSKI.def1 _ z).mp hz]; exact ZFMISC_1.th87.mpr ⟨hv, hc⟩
  have hfFun : FUNCT_1.isFunction f :=
    ⟨fun z hz => by rw [(TARSKI.def1 _ z).mp hz]; exact ⟨v, c, rfl⟩,
     fun x y1 y2 h1 h2 => by
      have e1 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h1)
      have e2 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h2)
      exact e1.2.trans e2.2.symm⟩
  refine ⟨f, (PARTFUN1.def3 V C f).mpr ⟨f, hfFun, rfl, ?_, ?_⟩,
    fun h0 => by have hm : TARSKI.pair v c ∈ f := (TARSKI.def1 _ _).mpr rfl; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx
    exact (ZFMISC_1.th87.mp (hfRel _ hy)).1
  · intro y hy
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
    exact (ZFMISC_1.th87.mp (hfRel _ hx)).2

/-- `PRE_POLY:15` — `f ∈ PFuncs(V, C) ∧ g ⊆ f → g ∈ PFuncs(V, C)`. -/
theorem th15 {V C f g : TarskiSet.{u}} (hf : f ∈ PARTFUN1.PFuncs V C) (hgf : g ⊆ f) :
    g ∈ PARTFUN1.PFuncs V C := by
  obtain ⟨f', hfun, rfl, hdom, hrng⟩ := (PARTFUN1.def3 V C f).mp hf
  have hgFun : FUNCT_1.isFunction g :=
    ⟨fun z hz => hfun.1 z (hgf z hz), fun x y1 y2 h1 h2 => hfun.2 x y1 y2 (hgf _ h1) (hgf _ h2)⟩
  refine (PARTFUN1.def3 V C g).mpr ⟨g, hgFun, rfl, ?_, ?_⟩
  · intro x hx; obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g x).mp hx
    exact hdom x ((RELAT_1.dom_iff f x).mpr ⟨y, hgf _ hy⟩)
  · intro y hy; obtain ⟨x, hx⟩ := (RELAT_1.rng_iff g y).mp hy
    exact hrng y ((RELAT_1.rng_iff f y).mpr ⟨x, hgf _ hx⟩)

/-- `PRE_POLY:16` — `PFuncs(V, C) ⊆ bool [:V, C:]`. -/
theorem th16 (V C : TarskiSet.{u}) : PARTFUN1.PFuncs V C ⊆ ZFMISC_1.bool (ZFMISC_1.product V C) := by
  intro x hx
  obtain ⟨f, hfun, rfl, hdom, hrng⟩ := (PARTFUN1.def3 V C x).mp hx
  refine (ZFMISC_1.def1 _ _).mpr fun z hz => ?_
  obtain ⟨a, b, rfl⟩ := hfun.1 z hz
  exact ZFMISC_1.th87.mpr ⟨hdom a ((RELAT_1.dom_iff x a).mpr ⟨b, hz⟩),
    hrng b ((RELAT_1.rng_iff x b).mpr ⟨a, hz⟩)⟩

/-- `PRE_POLY:17` — `V is finite ∧ C is finite → PFuncs(V, C) is finite`. -/
theorem th17 {V C : TarskiSet.{u}} (hV : FINSET_1.isFinite V) (hC : FINSET_1.isFinite C) :
    FINSET_1.isFinite (PARTFUN1.PFuncs V C) :=
  FINSET_1.subset_isFinite (th16 V C) (FINSET_1.bool_isFinite (FINSET_1.product_isFinite hV hC))

/-- Cluster registrations for `FinSequence-yielding`. -/
theorem reg_finSeqOf_finSeqs_isFinSeqYielding {D F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F) :
    isFinSeqYielding F :=
  fun x hx => reg_finSeqs_isFinSequence (hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨x, hx, rfl⟩))

theorem reg_isFinSeqYielding_isFunctionYielding {F : TarskiSet.{u}} (hF : isFinSeqYielding F) :
    FUNCOP_1.isFunctionYielding F :=
  fun x hx => (hF x hx).1

/-- `PRE_POLY:18` — `field R ⊆ X → R is Relation of X`. -/
theorem th18 {X R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hsub : RELAT_1.field R ⊆ X) :
    RELSET_1.isRelationOf R X X := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := hR z hz
  exact ZFMISC_1.th87.mpr
    ⟨hsub a ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((RELAT_1.dom_iff R a).mpr ⟨b, hz⟩))),
     hsub b ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((RELAT_1.rng_iff R b).mpr ⟨a, hz⟩)))⟩

/-- `PRE_POLY:19` — for one-to-one function `f`, `card f = card rng f`. -/
private theorem card_eq_card_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card f = CARD_1.card (RELAT_1.dom f) := by
  refine (CARD_1.th5 f (RELAT_1.dom f)).mp ?_
  -- Bijection p = [x, f.x] ↦ x between f and dom f
  let g := PBOOLE.msLambda f XTUPLE_0.fst
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, y, rfl⟩ := hf.1 p hp
    refine ⟨x, (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩, ?_⟩
    have hdom : TARSKI.pair x y ∈ RELAT_1.dom g := (msLam_dom f XTUPLE_0.fst).symm ▸ hp
    have hval : FUNCT_1.apply g (TARSKI.pair x y) = x := by
      rw [PBOOLE.msLambda_apply _ hp, XTUPLE_0.fst_pair]
    have h := (FUNCT_1.def2 (f := g)).1 hdom; rw [hval] at h; exact h
  · intro x hx
    refine ⟨TARSKI.pair x (FUNCT_1.apply f x), (FUNCT_1.def2 (f := f)).1 hx, ?_⟩
    have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.def2 (f := f)).1 hx
    have hdom : TARSKI.pair x (FUNCT_1.apply f x) ∈ RELAT_1.dom g := (msLam_dom f XTUPLE_0.fst).symm ▸ hp
    have hval : FUNCT_1.apply g (TARSKI.pair x (FUNCT_1.apply f x)) = x := by
      rw [PBOOLE.msLambda_apply _ hp, XTUPLE_0.fst_pair]
    have h := (FUNCT_1.def2 (f := g)).1 hdom; rw [hval] at h; exact h
  · intro p1 x1 p2 x2 h1 h2
    have hgf := msLam_fun f XTUPLE_0.fst
    have ⟨hp1, hx1⟩ := (FUNCT_1.th1 hgf.2).mp h1
    have ⟨hp2, hx2⟩ := (FUNCT_1.th1 hgf.2).mp h2
    have hp1' : p1 ∈ f := (msLam_dom f XTUPLE_0.fst) ▸ hp1
    have hp2' : p2 ∈ f := (msLam_dom f XTUPLE_0.fst) ▸ hp2
    rw [PBOOLE.msLambda_apply _ hp1'] at hx1
    rw [PBOOLE.msLambda_apply _ hp2'] at hx2
    constructor
    · intro h; subst h; exact hx1.trans hx2.symm
    · intro h
      obtain ⟨a1, b1, rfl⟩ := hf.1 p1 hp1'
      obtain ⟨a2, b2, rfl⟩ := hf.1 p2 hp2'
      rw [XTUPLE_0.fst_pair] at hx1 hx2
      have ha : a1 = a2 := hx1.symm.trans (h.trans hx2)
      subst ha
      have hb : b1 = b2 := hf.2 a1 b1 b2 hp1' hp2'
      rw [hb]

/-- `PRE_POLY:19` — for a 1-to-1 function `f`, `card f = card (rng f)`. -/
theorem th19 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    CARD_1.card f = CARD_1.card (RELAT_1.rng f) := by
  rw [← card_dom_eq_rng hf h11]; exact card_eq_card_dom hf

/-- `PRE_POLY:20` — if `x ∈ A` is `R`-minimum of `A`, then `(SgmX(R, A))/.1 = x`. -/
theorem th20 {X A R x : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hLin : ORDERS_1.linearlyOrders R A) (hx : x ∈ A)
    (hmin : ∀ y, y ∈ A → TARSKI.pair x y ∈ R) :
    PARTFUN1.apply_at (SgmX X R A) FUNCT_3.one = x := by
  have ⟨hf, hfrng, hfinc⟩ := def2 hAX hAfin hLin
  obtain ⟨k, hk, hkx⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hx)
  have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 k hk)
  have h1k : FUNCT_3.one ≤ᵉ k := ((FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def3 hf.1).symm ▸ hk)).1
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (SgmX X R A) := by
    rw [← FINSEQ_1.def3 hf.1]
    exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (natE one_isNat),
      XXREAL_0.th2 (natE one_isNat) (natE hkN) (natE (FINSEQ_1.len_isNatural hf.1)) h1k
        ((FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def3 hf.1).symm ▸ hk)).2⟩
  by_cases h1eq : FUNCT_3.one = k
  · exact h1eq ▸ hkx.symm
  · exfalso
    have ⟨hne, hR1⟩ := hfinc FUNCT_3.one k one_isNat hkN h1dom hk ⟨h1k, h1eq⟩
    have hf1A' : FUNCT_1.apply (SgmX X R A) FUNCT_3.one ∈ RELAT_1.rng (SgmX X R A) :=
      (FUNCT_1.def3 hf.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
    have hf1A : PARTFUN1.apply_at (SgmX X R A) FUNCT_3.one ∈ A := by
      change FUNCT_1.apply (SgmX X R A) FUNCT_3.one ∈ A
      exact Eq.subst (motive := fun S => FUNCT_1.apply (SgmX X R A) FUNCT_3.one ∈ S) hfrng hf1A'
    have hfkA : PARTFUN1.apply_at (SgmX X R A) k ∈ A := by
      change FUNCT_1.apply (SgmX X R A) k ∈ A; rw [← hkx]; exact hx
    have hR2 : TARSKI.pair (PARTFUN1.apply_at (SgmX X R A) k) (PARTFUN1.apply_at (SgmX X R A) FUNCT_3.one) ∈ R := by
      change TARSKI.pair (FUNCT_1.apply (SgmX X R A) k) _ ∈ R
      rw [← hkx]; exact hmin _ hf1A
    exact hne (hLin.2.2.1 _ _ hf1A hfkA hR1 hR2)

/-- `PRE_POLY:21` — if `x ∈ A` is `R`-maximum of `A`, then `(SgmX(R, A))/.len = x`. -/
theorem th21 {X A R x : TarskiSet.{u}} (hAX : A ⊆ X) (hAfin : FINSET_1.isFinite A)
    (hLin : ORDERS_1.linearlyOrders R A) (hx : x ∈ A)
    (hmax : ∀ y, y ∈ A → TARSKI.pair y x ∈ R) :
    PARTFUN1.apply_at (SgmX X R A) (FINSEQ_1.len (SgmX X R A)) = x := by
  have ⟨hf, hfrng, hfinc⟩ := def2 hAX hAfin hLin
  obtain ⟨k, hk, hkx⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hx)
  have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hf.1 k hk)
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def3 hf.1).symm ▸ hk)
  have hldom : FINSEQ_1.len (SgmX X R A) ∈ RELAT_1.dom (SgmX X R A) := by
    rw [← FINSEQ_1.def3 hf.1]
    exact (FINSEQ_1.th1 hlenN).mpr ⟨XXREAL_0.th2 (natE one_isNat) (natE hkN) (natE hlenN) h1k hkLe,
      XXREAL_0.le_refl (natE hlenN)⟩
  by_cases hkeq : k = FINSEQ_1.len (SgmX X R A)
  · exact hkeq ▸ hkx.symm
  · exfalso
    have ⟨hne, hR1⟩ := hfinc k (FINSEQ_1.len (SgmX X R A)) hkN hlenN hk hldom ⟨hkLe, hkeq⟩
    have hflA' : FUNCT_1.apply (SgmX X R A) (FINSEQ_1.len (SgmX X R A)) ∈ RELAT_1.rng (SgmX X R A) :=
      (FUNCT_1.def3 hf.1.1.2).mpr ⟨FINSEQ_1.len (SgmX X R A), hldom, rfl⟩
    have hflA : PARTFUN1.apply_at (SgmX X R A) (FINSEQ_1.len (SgmX X R A)) ∈ A := by
      change FUNCT_1.apply (SgmX X R A) (FINSEQ_1.len (SgmX X R A)) ∈ A
      exact Eq.subst (motive := fun S => FUNCT_1.apply (SgmX X R A) (FINSEQ_1.len (SgmX X R A)) ∈ S) hfrng hflA'
    have hfkA : PARTFUN1.apply_at (SgmX X R A) k ∈ A := by
      change FUNCT_1.apply (SgmX X R A) k ∈ A; rw [← hkx]; exact hx
    have hR2 : TARSKI.pair (PARTFUN1.apply_at (SgmX X R A) (FINSEQ_1.len (SgmX X R A)))
        (PARTFUN1.apply_at (SgmX X R A) k) ∈ R := by
      change TARSKI.pair _ (FUNCT_1.apply (SgmX X R A) k) ∈ R
      rw [← hkx]; exact hmax _ hflA
    exact hne (hLin.2.2.1 _ _ hfkA hflA hR1 hR2)

/-- `PRE_POLY:22` — `f is Cardinal-yielding ↔ ∀ y ∈ rng f, y is Cardinal`. -/
theorem th22 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_3.isCardinalYielding f ↔ ∀ y, y ∈ RELAT_1.rng f → CARD_1.isCardinal y := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact h x hx
  · intro h x hx
    exact h (FUNCT_1.apply f x) ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)

/-- `PRE_POLY:23` — `Card (F | X) = (Card F) | X`. -/
theorem th23 {F X : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    CARD_3.Card (RELAT_1.restrict F X) = RELAT_1.restrict (CARD_3.Card F) X := by
  have h1 : FUNCT_1.isFunction (CARD_3.Card (RELAT_1.restrict F X)) := (CARD_3.Card_isCardinalFunction _).1
  have h2 : FUNCT_1.isFunction (RELAT_1.restrict (CARD_3.Card F) X) :=
    FUNCT_1.restrict_isFunction (CARD_3.Card_isCardinalFunction F).1
  have hdom1 : RELAT_1.dom (CARD_3.Card (RELAT_1.restrict F X)) = RELAT_1.dom F ∩ X := by
    rw [(CARD_3.def2 _).1, RELAT_1.th61]
  have hdom2 : RELAT_1.dom (RELAT_1.restrict (CARD_3.Card F) X) = RELAT_1.dom F ∩ X := by
    rw [RELAT_1.th61, (CARD_3.def2 _).1]
  refine FUNCT_1.th2 h1 h2 (hdom1.trans hdom2.symm) fun x hx => ?_
  have hxFX : x ∈ RELAT_1.dom (RELAT_1.restrict F X) := by rw [RELAT_1.th61]; exact hdom1 ▸ hx
  have ⟨hxF, hxX⟩ := (XBOOLE_0.def4 _ _ _).mp (hdom1 ▸ hx)
  rw [(CARD_3.def2 _).2 x hxFX, FUNCT_1.th49 hF.2 hxX,
      FUNCT_1.th49 (CARD_3.Card_isCardinalFunction F).1.2 hxX, (CARD_3.def2 F).2 x hxF]

/-- `PRE_POLY:24` — `Card <*p*> = <*card p*>`. -/
theorem th24 (p : TarskiSet.{u}) :
    CARD_3.Card (FINSEQ_1.singletonSeq p) = FINSEQ_1.singletonSeq (CARD_1.card p) := by
  have hp := FINSEQ_1.singletonSeq_isFinSequence p
  have hcp := FINSEQ_1.singletonSeq_isFinSequence (CARD_1.card p)
  have hdom1 : RELAT_1.dom (CARD_3.Card (FINSEQ_1.singletonSeq p)) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hp, ((FINSEQ_1.th40 hp).mp rfl).1]
  have hdom2 : RELAT_1.dom (FINSEQ_1.singletonSeq (CARD_1.card p)) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [← FINSEQ_1.def3 hcp, ((FINSEQ_1.th40 hcp).mp rfl).1]
  refine FUNCT_1.th2 (CARD_3.Card_isCardinalFunction _).1 hcp.1 (hdom1.trans hdom2.symm) fun k hk => ?_
  have hkSeg : k ∈ FINSEQ_1.Seg FUNCT_3.one := hdom1 ▸ hk
  have hk1 : k = FUNCT_3.one := by
    have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hcp k (hdom2.symm ▸ hkSeg))
    have ⟨h1, h2⟩ := (FINSEQ_1.th1 hkN).mp hkSeg
    exact XXREAL_0.th1 (natE hkN) (natE one_isNat) h2 h1
  subst hk1
  rw [(CARD_3.def2 _).2 FUNCT_3.one ((CARD_3.def2 _).1 ▸ hk),
      ((FINSEQ_1.th40 hp).mp rfl).2, ((FINSEQ_1.th40 hcp).mp rfl).2]

/-- `PRE_POLY:25` — `Card (F ^ G) = Card F ^ Card G`. -/
theorem th25 {F G : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequence F) (hG : FINSEQ_1.isFinSequence G) :
    CARD_3.Card (FINSEQ_1.concat F G) = FINSEQ_1.concat (CARD_3.Card F) (CARD_3.Card G) := by
  have hCF : FINSEQ_1.isFinSequence (CARD_3.Card F) :=
    ⟨(CARD_3.Card_isCardinalFunction F).1, FINSEQ_1.len F, FINSEQ_1.len_isNatural hF,
      by rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hF]⟩
  have hCG : FINSEQ_1.isFinSequence (CARD_3.Card G) :=
    ⟨(CARD_3.Card_isCardinalFunction G).1, FINSEQ_1.len G, FINSEQ_1.len_isNatural hG,
      by rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hG]⟩
  have hlenCF : FINSEQ_1.len (CARD_3.Card F) = FINSEQ_1.len F :=
    FINSEQ_1.len_eq_of_dom hCF (FINSEQ_1.len_isNatural hF) (by rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hF])
  have hlenCG : FINSEQ_1.len (CARD_3.Card G) = FINSEQ_1.len G :=
    FINSEQ_1.len_eq_of_dom hCG (FINSEQ_1.len_isNatural hG) (by rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hG])
  have hFG := FINSEQ_1.concat_isFinSequence hF hG
  have hCFCG := FINSEQ_1.concat_isFinSequence hCF hCG
  have hdomEq : RELAT_1.dom (CARD_3.Card (FINSEQ_1.concat F G)) =
      RELAT_1.dom (FINSEQ_1.concat (CARD_3.Card F) (CARD_3.Card G)) := by
    rw [(CARD_3.def2 _).1, (FINSEQ_1.def7 hF hG).1, (FINSEQ_1.def7 hCF hCG).1, hlenCF, hlenCG]
  refine FUNCT_1.th2 (CARD_3.Card_isCardinalFunction _).1 hCFCG.1 hdomEq fun k hk => ?_
  have hkFG : k ∈ RELAT_1.dom (FINSEQ_1.concat F G) := (CARD_3.def2 _).1 ▸ hk
  rw [(CARD_3.def2 _).2 k hkFG]
  by_cases hkF : k ∈ RELAT_1.dom F
  · have hkCF : k ∈ RELAT_1.dom (CARD_3.Card F) := by rw [(CARD_3.def2 _).1]; exact hkF
    rw [(FINSEQ_1.def7 hF hG).2.1 k hkF, (FINSEQ_1.def7 hCF hCG).2.1 k hkCF]
    rw [(CARD_3.def2 _).2 k hkF]
  · have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hFG k hkFG)
    have hlenF := FINSEQ_1.len_isNatural hF
    have hlenG := FINSEQ_1.len_isNatural hG
    have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def7 hF hG).1 ▸ hkFG)
    have hFk : FINSEQ_1.len F <ᵉ k := by
      rcases XXREAL_0.le_connected (natE hkN) (natE hlenF) with h | h
      · exact absurd (FINSEQ_1.def3 hF ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, h⟩) hkF
      · exact ⟨h, fun heq => hkF (FINSEQ_1.def3 hF ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, heq ▸ XXREAL_0.le_refl (natE hlenF)⟩)⟩
    have h1Fk : FINSEQ_1.len F +ᶜ FUNCT_3.one ≤ᵉ k := nat_succ_le_of_lt hlenF hkN hFk
    rw [FINSEQ_1.th23 hF hG hkN h1Fk hkLe,
        FINSEQ_1.th23 hCF hCG hkN (hlenCF.symm ▸ h1Fk) (hlenCF.symm ▸ hlenCG.symm ▸ hkLe), hlenCF]
    have hsubDom : k -ᶜ FINSEQ_1.len F ∈ RELAT_1.dom G := by
      have hjN : isNatural (k -ᶜ FINSEQ_1.len F) := by
        have hge := (XREAL_1.th9 (natR hlenF) (natR hkN) (natR hlenF)).mp hFk.1
        rw [XCMPLX_1.th14 (natC hlenF)] at hge
        exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hkN) (INT_1.natural_isInteger hlenF)) hge)
      have hjPos := XREAL_1.th50 (natR hlenF) (natR hkN) hFk
      have h1j : FUNCT_3.one ≤ᵉ (k -ᶜ FINSEQ_1.len F) := by
        have h := nat_succ_le_of_lt zero_isNat hjN hjPos; rwa [zero_add_c (natC one_isNat)] at h
      have hjLe : (k -ᶜ FINSEQ_1.len F) ≤ᵉ FINSEQ_1.len G := by
        have h := (XREAL_1.th9 (natR hkN) (natR (NAT_1.add_isNatural hlenF hlenG)) (natR hlenF)).mp hkLe
        rwa [XCMPLX_0.add_comm (natC hlenF) (natC hlenG), ← XCMPLX_1.th26 (natC hlenG) (natC hlenF)] at h
      rw [← FINSEQ_1.def3 hG]; exact (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjLe⟩
    rw [(CARD_3.def2 G).2 _ hsubDom]

/-- `PRE_POLY:26` — `f is FinSequence-yielding ↔ ∀ y ∈ rng f, y is FinSequence`. -/
theorem th26 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isFinSeqYielding f ↔ ∀ y, y ∈ RELAT_1.rng f → FINSEQ_1.isFinSequence y := by
  constructor
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact h x hx
  · intro h x hx; exact h (FUNCT_1.apply f x) ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)

private theorem card_finSeq_eq_len {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    CARD_1.card p = FINSEQ_1.len p := by
  rw [card_eq_card_dom hp.1, ← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]

private theorem card_finSeqOf_REAL {D F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (CARD_3.Card F) := by
  have hCF : FINSEQ_1.isFinSequence (CARD_3.Card F) :=
    ⟨(CARD_3.Card_isCardinalFunction F).1, FINSEQ_1.len F, FINSEQ_1.len_isNatural hF.1,
      by rw [(CARD_3.def2 _).1, ← FINSEQ_1.def3 hF.1]⟩
  refine ⟨hCF, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hCF.1.2).mp hy
  have hkF : k ∈ RELAT_1.dom F := (CARD_3.def2 _).1 ▸ hk
  rw [(CARD_3.def2 _).2 k hkF]
  have hFk : FINSEQ_1.isFinSequence (FUNCT_1.apply F k) := reg_finSeqOf_finSeqs_isFinSeqYielding hF k hkF
  rw [card_finSeq_eq_len hFk]
  exact natR (FINSEQ_1.len_isNatural hFk)

/-- `PRE_POLY:27` — `len FlattenSeq F = Sum Card F`. -/
theorem th27 {D F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F) :
    FINSEQ_1.len (FlattenSeq D F) = RVSUM_1.Sum (CARD_3.Card F) := by
  have hInd : ∀ n, isNatural n → ∀ G, FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G →
      FINSEQ_1.len G = n → FINSEQ_1.len (FlattenSeq D G) = RVSUM_1.Sum (CARD_3.Card G) := by
    refine NAT_1.sch_NatInd _ ?_ ?_
    · intro G hG hlen0
      have hG0 : G = ∅ := eq_empty_of_len_zero hG.1 hlen0
      subst hG0
      have hC0 : CARD_3.Card (∅ : TarskiSet.{u}) = ∅ := by
        apply TARSKI.th1; intro z; constructor
        · intro hz
          obtain ⟨a, b, rfl⟩ := (CARD_3.Card_isCardinalFunction ∅).1.1 z hz
          have ha := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
          rw [(CARD_3.def2 ∅).1, RELAT_1.th38.1] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim
        · intro hz; exact ((XBOOLE_0.empty_iff _).mp hz).elim
      rw [show (∅ : TarskiSet.{u}) = FINSEQ_1.emptySeq (FINSEQ_1.finSeqs D) from rfl, th2 D]
      change FINSEQ_1.len (∅ : TarskiSet.{u}) = RVSUM_1.Sum (CARD_3.Card (∅ : TarskiSet.{u}))
      rw [hC0, RVSUM_1.th72]
      exact FINSEQ_1.len_empty
    · intro n hn ih G hG hlen
      have hSplit := th13 hG.1 hn hlen
      let G' := FINSEQ_3.Del G (FINSEQ_1.len G)
      let x := FUNCT_1.apply G (FINSEQ_1.len G)
      have hG'len : FINSEQ_1.len G' = n := by dsimp only [G']; rw [hlen]; exact th12 hG.1 hn hlen
      have hG'fs := FINSEQ_3.del_isFinSequence (i := FINSEQ_1.len G) hG.1
      have hG'of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G' := by
        refine ⟨hG'fs, fun y hy => hG.2 y ?_⟩
        rw [hSplit, FINSEQ_1.th31 hG'fs (FINSEQ_1.singletonSeq_isFinSequence x)]
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)
      have hxMem : x ∈ FINSEQ_1.finSeqs D := by
        have hldom : FINSEQ_1.len G ∈ RELAT_1.dom G := by
          rw [← FINSEQ_1.def3 hG.1, hlen]
          refine (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨?_, XXREAL_0.le_refl (natE (NAT_1.add_isNatural hn one_isNat))⟩
          rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn
        exact hG.2 x ((FUNCT_1.def3 hG.1.1.2).mpr ⟨FINSEQ_1.len G, hldom, rfl⟩)
      have hxFs := reg_finSeqs_isFinSequence hxMem
      rw [hSplit, th3 hG'of (singleton_isFinSeqOf hxMem), th1 hxMem,
          FINSEQ_1.th22 (reg_finSeqs_isFinSequence (FlattenSeq_mem hG'of)) hxFs,
          th25 hG'fs (FINSEQ_1.singletonSeq_isFinSequence x), th24 x,
          RVSUM_1.th74 (card_finSeqOf_REAL hG'of) (by rw [card_finSeq_eq_len hxFs]; exact natR (FINSEQ_1.len_isNatural hxFs)),
          ih G' hG'of hG'len, card_finSeq_eq_len hxFs]
  exact hInd (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F hF rfl

/-- `PRE_POLY:28` — `Card F = Card G → len FlattenSeq F = len FlattenSeq G`. -/
theorem th28 {D E F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F)
    (hG : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs E) G)
    (hEq : CARD_3.Card F = CARD_3.Card G) :
    FINSEQ_1.len (FlattenSeq D F) = FINSEQ_1.len (FlattenSeq E G) := by
  rw [th27 hF, th27 hG, hEq]

/-- `PRE_POLY:29` — every `k ∈ dom FlattenSeq F` comes from `(Sum Card (F|(i-'1))) + j`. -/
theorem th29 {D F k : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F)
    (hk : k ∈ RELAT_1.dom (FlattenSeq D F)) :
    ∃ i j, isNatural i ∧ isNatural j ∧ i ∈ RELAT_1.dom F ∧ j ∈ RELAT_1.dom (FUNCT_1.apply F i) ∧
      k = RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict F (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j ∧
      FUNCT_1.apply (FUNCT_1.apply F i) j = FUNCT_1.apply (FlattenSeq D F) k := by
  have hInd : ∀ n, isNatural n → ∀ G, FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G →
      FINSEQ_1.len G = n → ∀ k, k ∈ RELAT_1.dom (FlattenSeq D G) →
      ∃ i j, isNatural i ∧ isNatural j ∧ i ∈ RELAT_1.dom G ∧ j ∈ RELAT_1.dom (FUNCT_1.apply G i) ∧
        k = RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict G (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j ∧
        FUNCT_1.apply (FUNCT_1.apply G i) j = FUNCT_1.apply (FlattenSeq D G) k := by
    refine NAT_1.sch_NatInd _ ?_ ?_
    · intro G hG hlen0 k hk0
      have hG0 := eq_empty_of_len_zero hG.1 hlen0
      subst hG0
      rw [show (∅ : TarskiSet.{u}) = FINSEQ_1.emptySeq (FINSEQ_1.finSeqs D) from rfl, th2 D] at hk0
      unfold FINSEQ_1.emptySeq at hk0
      exact ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hk0)).elim
    · intro n hn ih G hG hlen k hkG
      have hSplit := th13 hG.1 hn hlen
      let G' := FINSEQ_3.Del G (FINSEQ_1.len G)
      let x := FUNCT_1.apply G (FINSEQ_1.len G)
      have hG'len : FINSEQ_1.len G' = n := by dsimp only [G']; rw [hlen]; exact th12 hG.1 hn hlen
      have hG'fs := FINSEQ_3.del_isFinSequence (i := FINSEQ_1.len G) hG.1
      have hG'of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G' :=
        ⟨hG'fs, fun y hy => hG.2 y (by rw [hSplit, FINSEQ_1.th31 hG'fs (FINSEQ_1.singletonSeq_isFinSequence x)]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))⟩
      have hldom : FINSEQ_1.len G ∈ RELAT_1.dom G := by
        rw [← FINSEQ_1.def3 hG.1, hlen]
        refine (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨?_, XXREAL_0.le_refl (natE (NAT_1.add_isNatural hn one_isNat))⟩
        rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn
      have hxMem : x ∈ FINSEQ_1.finSeqs D := hG.2 x ((FUNCT_1.def3 hG.1.1.2).mpr ⟨FINSEQ_1.len G, hldom, rfl⟩)
      have hxFs := reg_finSeqs_isFinSequence hxMem
      have hFlEq : FlattenSeq D G = FINSEQ_1.concat (FlattenSeq D G') x := by
        rw [hSplit, th3 hG'of (singleton_isFinSeqOf hxMem), th1 hxMem]
      have hFlG' := reg_finSeqs_isFinSequence (FlattenSeq_mem hG'of)
      have hRestrEq : ∀ m, isNatural m → m ≤ᵉ n → RELAT_1.restrict G (FINSEQ_1.Seg m) = RELAT_1.restrict G' (FINSEQ_1.Seg m) := by
        intro m hm hmn
        have h1 := FUNCT_1.restrict_isFunction (X := FINSEQ_1.Seg m) hG.1.1
        have h2 := FUNCT_1.restrict_isFunction (X := FINSEQ_1.Seg m) hG'fs.1
        have hd1 : RELAT_1.dom (RELAT_1.restrict G (FINSEQ_1.Seg m)) = FINSEQ_1.Seg m := by
          rw [RELAT_1.th61, ← FINSEQ_1.def3 hG.1, hlen]
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
          refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
          have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hz).1
          have ⟨h1z, hzm⟩ := (FINSEQ_1.th1 hzN).mp hz
          exact (FINSEQ_1.th1 hzN).mpr ⟨h1z, XXREAL_0.th2 (natE hzN) (natE hm) (natE (NAT_1.add_isNatural hn one_isNat))
            hzm (XXREAL_0.th2 (natE hm) (natE hn) (natE (NAT_1.add_isNatural hn one_isNat)) hmn (NAT_1.th11 hn one_isNat))⟩
        have hd2 : RELAT_1.dom (RELAT_1.restrict G' (FINSEQ_1.Seg m)) = FINSEQ_1.Seg m := by
          rw [RELAT_1.th61, ← FINSEQ_1.def3 hG'fs, hG'len]
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
          refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
          have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hz).1
          have ⟨h1z, hzm⟩ := (FINSEQ_1.th1 hzN).mp hz
          exact (FINSEQ_1.th1 hzN).mpr ⟨h1z, XXREAL_0.th2 (natE hzN) (natE hm) (natE hn) hzm hmn⟩
        refine FUNCT_1.th2 h1 h2 (hd1.trans hd2.symm) fun z hz => ?_
        have hzSeg : z ∈ FINSEQ_1.Seg m := hd1 ▸ hz
        have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hzSeg).1
        have hzm : z ≤ᵉ m := ((FINSEQ_1.th1 hzN).mp hzSeg).2
        have hzLt : z <ᵉ FINSEQ_1.len G := by
          rw [hlen]; exact (NAT_1.th13 hzN hn).mpr (XXREAL_0.th2 (natE hzN) (natE hm) (natE hn) hzm hmn)
        rw [FUNCT_1.th49 hG.1.1.2 hzSeg, FUNCT_1.th49 hG'fs.1.2 hzSeg,
            FINSEQ_3.th110 hG.1 hzN (FINSEQ_1.len_isNatural hG.1) hzLt]
      by_cases hkG' : k ∈ RELAT_1.dom (FlattenSeq D G')
      · obtain ⟨i, j, hi, hj, hiG', hjDom, hkEq, hvalEq⟩ := ih G' hG'of hG'len k hkG'
        have hiSeg : i ∈ FINSEQ_1.Seg n := hG'len ▸ ((FINSEQ_1.def3 hG'fs).symm ▸ hiG')
        have ⟨h1i, hin⟩ := (FINSEQ_1.th1 hi).mp hiSeg
        have hiLt : i <ᵉ FINSEQ_1.len G := by rw [hlen]; exact (NAT_1.th13 hi hn).mpr hin
        have hiG : i ∈ RELAT_1.dom G := by
          rw [← FINSEQ_1.def3 hG.1, hlen]
          exact (FINSEQ_1.th1 hi).mpr ⟨h1i, XXREAL_0.th2 (natE hi) (natE hn) (natE (NAT_1.add_isNatural hn one_isNat)) hin (NAT_1.th11 hn one_isNat)⟩
        have hGiEq : FUNCT_1.apply G' i = FUNCT_1.apply G i :=
          FINSEQ_3.th110 hG.1 hi (FINSEQ_1.len_isNatural hG.1) hiLt
        have hi1N : isNatural (i -' FUNCT_3.one) := by
          rw [XREAL_1.th233 (natR hi) (natR one_isNat) h1i]
          have hge := (XREAL_1.th9 (natR one_isNat) (natR hi) (natR one_isNat)).mp h1i
          rw [XCMPLX_1.th14 (natC one_isNat)] at hge
          exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hi) (INT_1.natural_isInteger one_isNat)) hge)
        have hi1Le : (i -' FUNCT_3.one) ≤ᵉ n :=
          XXREAL_0.th2 (natE hi1N) (natE hi) (natE hn)
            (by rw [XREAL_1.th233 (natR hi) (natR one_isNat) h1i]
                exact (XREAL_1.th44 (natR one_isNat) (natR hi) zero_lt_one).1) hin
        refine ⟨i, j, hi, hj, hiG, hGiEq ▸ hjDom, ?_, ?_⟩
        · rw [hRestrEq (i -' FUNCT_3.one) hi1N hi1Le]; exact hkEq
        · rw [← hGiEq, hFlEq, (FINSEQ_1.def7 hFlG' hxFs).2.1 k hkG']; exact hvalEq
      · have hkFl : k ∈ RELAT_1.dom (FINSEQ_1.concat (FlattenSeq D G') x) := hFlEq ▸ hkG
        have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT (FINSEQ_1.concat_isFinSequence hFlG' hxFs) k hkFl)
        have hlenFlG' := FINSEQ_1.len_isNatural hFlG'
        have hlenX := FINSEQ_1.len_isNatural hxFs
        have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def7 hFlG' hxFs).1 ▸ hkFl)
        have hFlLt : FINSEQ_1.len (FlattenSeq D G') <ᵉ k := by
          rcases XXREAL_0.le_connected (natE hkN) (natE hlenFlG') with h | h
          · exact absurd (FINSEQ_1.def3 hFlG' ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, h⟩) hkG'
          · exact ⟨h, fun heq => hkG' (FINSEQ_1.def3 hFlG' ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, heq ▸ XXREAL_0.le_refl (natE hlenFlG')⟩)⟩
        let j := k -ᶜ FINSEQ_1.len (FlattenSeq D G')
        have hjN : isNatural j := by
          have hge := (XREAL_1.th9 (natR hlenFlG') (natR hkN) (natR hlenFlG')).mp hFlLt.1
          rw [XCMPLX_1.th14 (natC hlenFlG')] at hge
          exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hkN) (INT_1.natural_isInteger hlenFlG')) hge)
        have hjPos := XREAL_1.th50 (natR hlenFlG') (natR hkN) hFlLt
        have h1j : FUNCT_3.one ≤ᵉ j := by
          have h := nat_succ_le_of_lt zero_isNat hjN hjPos; rwa [zero_add_c (natC one_isNat)] at h
        have hjLe : j ≤ᵉ FINSEQ_1.len x := by
          have h := (XREAL_1.th9 (natR hkN) (natR (NAT_1.add_isNatural hlenFlG' hlenX)) (natR hlenFlG')).mp hkLe
          rwa [XCMPLX_0.add_comm (natC hlenFlG') (natC hlenX), ← XCMPLX_1.th26 (natC hlenX) (natC hlenFlG')] at h
        have hjDom : j ∈ RELAT_1.dom x := by rw [← FINSEQ_1.def3 hxFs]; exact (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjLe⟩
        have hlenSub : FINSEQ_1.len G -' FUNCT_3.one = n := by
          rw [hlen, XREAL_1.th233 (natR (NAT_1.add_isNatural hn one_isNat)) (natR one_isNat)
            (by rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn),
            ← XCMPLX_1.th26 (natC hn) (natC one_isNat)]
        have hG'eq : RELAT_1.restrict G (FINSEQ_1.Seg n) = G' := by
          rw [hRestrEq n hn (XXREAL_0.le_refl (natE hn)), ← hG'len, FINSEQ_1.def3 hG'fs]
          exact RELAT_1.th68 hG'fs.1.1 (fun _ h => h)
        refine ⟨FINSEQ_1.len G, j, FINSEQ_1.len_isNatural hG.1, hjN, hldom, hjDom, ?_, ?_⟩
        · rw [hlenSub, hG'eq, ← th27 hG'of, XCMPLX_0.add_comm (natC hlenFlG') (natC hjN),
              ← XCMPLX_1.th27 (natC hkN) (natC hlenFlG')]
        · rw [hFlEq, FINSEQ_1.th23 hFlG' hxFs hkN (nat_succ_le_of_lt hlenFlG' hkN hFlLt) hkLe]
  exact hInd (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F hF rfl k hk

/-- `PRE_POLY:30` — converse of `Th29`: `(Sum Card (F|(i-'1))) + j ∈ dom FlattenSeq F`. -/
theorem th30 {D F i j : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) F)
    (hi : isNatural i) (hj : isNatural j) (hiF : i ∈ RELAT_1.dom F)
    (hjFi : j ∈ RELAT_1.dom (FUNCT_1.apply F i)) :
    (RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict F (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j) ∈
      RELAT_1.dom (FlattenSeq D F) ∧
    FUNCT_1.apply (FUNCT_1.apply F i) j =
      FUNCT_1.apply (FlattenSeq D F)
        (RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict F (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j) := by
  have hInd : ∀ n, isNatural n → ∀ G, FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G →
      FINSEQ_1.len G = n → ∀ i j, isNatural i → isNatural j → i ∈ RELAT_1.dom G →
      j ∈ RELAT_1.dom (FUNCT_1.apply G i) →
      (RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict G (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j) ∈
        RELAT_1.dom (FlattenSeq D G) ∧
      FUNCT_1.apply (FUNCT_1.apply G i) j =
        FUNCT_1.apply (FlattenSeq D G)
          (RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict G (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j) := by
    refine NAT_1.sch_NatInd _ ?_ ?_
    · intro G hG hlen0 i _ _ _ hiG _
      have hG0 := eq_empty_of_len_zero hG.1 hlen0
      subst hG0; exact ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hiG)).elim
    · intro n hn ih G hG hlen i j hi hj hiG hjGi
      have hSplit := th13 hG.1 hn hlen
      let G' := FINSEQ_3.Del G (FINSEQ_1.len G)
      let x := FUNCT_1.apply G (FINSEQ_1.len G)
      have hG'len : FINSEQ_1.len G' = n := by dsimp only [G']; rw [hlen]; exact th12 hG.1 hn hlen
      have hG'fs := FINSEQ_3.del_isFinSequence (i := FINSEQ_1.len G) hG.1
      have hG'of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs D) G' :=
        ⟨hG'fs, fun y hy => hG.2 y (by rw [hSplit, FINSEQ_1.th31 hG'fs (FINSEQ_1.singletonSeq_isFinSequence x)]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))⟩
      have hldom : FINSEQ_1.len G ∈ RELAT_1.dom G := by
        rw [← FINSEQ_1.def3 hG.1, hlen]
        refine (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨?_, XXREAL_0.le_refl (natE (NAT_1.add_isNatural hn one_isNat))⟩
        rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn
      have hxMem : x ∈ FINSEQ_1.finSeqs D := hG.2 x ((FUNCT_1.def3 hG.1.1.2).mpr ⟨FINSEQ_1.len G, hldom, rfl⟩)
      have hxFs := reg_finSeqs_isFinSequence hxMem
      have hFlEq : FlattenSeq D G = FINSEQ_1.concat (FlattenSeq D G') x := by
        rw [hSplit, th3 hG'of (singleton_isFinSeqOf hxMem), th1 hxMem]
      have hFlG' := reg_finSeqs_isFinSequence (FlattenSeq_mem hG'of)
      have hRestrEq : ∀ m, isNatural m → m ≤ᵉ n → RELAT_1.restrict G (FINSEQ_1.Seg m) = RELAT_1.restrict G' (FINSEQ_1.Seg m) := by
        intro m hm hmn
        have hd1 : RELAT_1.dom (RELAT_1.restrict G (FINSEQ_1.Seg m)) = FINSEQ_1.Seg m := by
          rw [RELAT_1.th61, ← FINSEQ_1.def3 hG.1, hlen]
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
          refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
          have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hz).1
          have ⟨h1z, hzm⟩ := (FINSEQ_1.th1 hzN).mp hz
          exact (FINSEQ_1.th1 hzN).mpr ⟨h1z, XXREAL_0.th2 (natE hzN) (natE hm) (natE (NAT_1.add_isNatural hn one_isNat))
            hzm (XXREAL_0.th2 (natE hm) (natE hn) (natE (NAT_1.add_isNatural hn one_isNat)) hmn (NAT_1.th11 hn one_isNat))⟩
        have hd2 : RELAT_1.dom (RELAT_1.restrict G' (FINSEQ_1.Seg m)) = FINSEQ_1.Seg m := by
          rw [RELAT_1.th61, ← FINSEQ_1.def3 hG'fs, hG'len]
          apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
          refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
          have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hz).1
          have ⟨h1z, hzm⟩ := (FINSEQ_1.th1 hzN).mp hz
          exact (FINSEQ_1.th1 hzN).mpr ⟨h1z, XXREAL_0.th2 (natE hzN) (natE hm) (natE hn) hzm hmn⟩
        refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (X := FINSEQ_1.Seg m) hG.1.1)
          (FUNCT_1.restrict_isFunction (X := FINSEQ_1.Seg m) hG'fs.1) (hd1.trans hd2.symm) fun z hz => ?_
        have hzSeg : z ∈ FINSEQ_1.Seg m := hd1 ▸ hz
        have hzN : isNatural z := ((FINSEQ_1.def1 m z).mp hzSeg).1
        have hzm : z ≤ᵉ m := ((FINSEQ_1.th1 hzN).mp hzSeg).2
        have hzLt : z <ᵉ FINSEQ_1.len G := by
          rw [hlen]; exact (NAT_1.th13 hzN hn).mpr (XXREAL_0.th2 (natE hzN) (natE hm) (natE hn) hzm hmn)
        rw [FUNCT_1.th49 hG.1.1.2 hzSeg, FUNCT_1.th49 hG'fs.1.2 hzSeg,
            FINSEQ_3.th110 hG.1 hzN (FINSEQ_1.len_isNatural hG.1) hzLt]
      have ⟨h1i, hiLe⟩ := (FINSEQ_1.th1 hi).mp ((FINSEQ_1.def3 hG.1).symm ▸ hiG)
      by_cases hieq : i = FINSEQ_1.len G
      · subst hieq
        have hlenSub : FINSEQ_1.len G -' FUNCT_3.one = n := by
          rw [hlen, XREAL_1.th233 (natR (NAT_1.add_isNatural hn one_isNat)) (natR one_isNat)
            (by rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn),
            ← XCMPLX_1.th26 (natC hn) (natC one_isNat)]
        have hG'eq : RELAT_1.restrict G (FINSEQ_1.Seg n) = G' := by
          rw [hRestrEq n hn (XXREAL_0.le_refl (natE hn)), ← hG'len, FINSEQ_1.def3 hG'fs]
          exact RELAT_1.th68 hG'fs.1.1 (fun _ h => h)
        rw [hlenSub, hG'eq, ← th27 hG'of, hFlEq]
        have ⟨h1j, hjLe⟩ := (FINSEQ_1.th1 hj).mp ((FINSEQ_1.def3 hxFs).symm ▸ hjGi)
        have hlenFlG' := FINSEQ_1.len_isNatural hFlG'
        have hlenX := FINSEQ_1.len_isNatural hxFs
        have hsumN := NAT_1.add_isNatural hlenFlG' hj
        refine ⟨?_, ?_⟩
        · rw [(FINSEQ_1.def7 hFlG' hxFs).1]
          refine (FINSEQ_1.th1 hsumN).mpr ⟨?_, ?_⟩
          · exact XXREAL_0.th2 (natE one_isNat) (natE hj) (natE hsumN) h1j
              (by rw [XCMPLX_0.add_comm (natC hlenFlG') (natC hj)]; exact NAT_1.th11 hj hlenFlG')
          · exact XREAL_1.th7 (natR hlenFlG') (natR hlenFlG') (natR hj) (natR hlenX)
              (XXREAL_0.le_refl (natE hlenFlG')) hjLe
        · exact ((FINSEQ_1.def7 hFlG' hxFs).2.2 j hjGi).symm
      · have hiLt : i <ᵉ FINSEQ_1.len G := ⟨hiLe, hieq⟩
        have hin : i ≤ᵉ n := (NAT_1.th13 hi hn).mp (hlen ▸ hiLt)
        have hiG' : i ∈ RELAT_1.dom G' := by
          rw [← FINSEQ_1.def3 hG'fs, hG'len]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hin⟩
        have hGiEq : FUNCT_1.apply G' i = FUNCT_1.apply G i :=
          FINSEQ_3.th110 hG.1 hi (FINSEQ_1.len_isNatural hG.1) hiLt
        have hi1N : isNatural (i -' FUNCT_3.one) := by
          rw [XREAL_1.th233 (natR hi) (natR one_isNat) h1i]
          have hge := (XREAL_1.th9 (natR one_isNat) (natR hi) (natR one_isNat)).mp h1i
          rw [XCMPLX_1.th14 (natC one_isNat)] at hge
          exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hi) (INT_1.natural_isInteger one_isNat)) hge)
        have hi1Le : (i -' FUNCT_3.one) ≤ᵉ n :=
          XXREAL_0.th2 (natE hi1N) (natE hi) (natE hn)
            (by rw [XREAL_1.th233 (natR hi) (natR one_isNat) h1i]
                exact (XREAL_1.th44 (natR one_isNat) (natR hi) zero_lt_one).1) hin
        have ⟨hdom', hval'⟩ := ih G' hG'of hG'len i j hi hj hiG' (hGiEq.symm ▸ hjGi)
        rw [hRestrEq (i -' FUNCT_3.one) hi1N hi1Le, hFlEq]
        refine ⟨?_, ?_⟩
        · rw [(FINSEQ_1.def7 hFlG' hxFs).1]
          have hmN : isNatural (RVSUM_1.Sum (CARD_3.Card (RELAT_1.restrict G' (FINSEQ_1.Seg (i -' FUNCT_3.one)))) +ᶜ j) :=
            (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hFlG' _ hdom')
          have ⟨h1m, hmLe⟩ := (FINSEQ_1.th1 hmN).mp ((FINSEQ_1.def3 hFlG').symm ▸ hdom')
          exact (FINSEQ_1.th1 hmN).mpr ⟨h1m,
            XXREAL_0.th2 (natE hmN) (natE (FINSEQ_1.len_isNatural hFlG'))
              (natE (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hFlG') (FINSEQ_1.len_isNatural hxFs)))
              hmLe (NAT_1.th11 (FINSEQ_1.len_isNatural hFlG') (FINSEQ_1.len_isNatural hxFs))⟩
        · rw [(FINSEQ_1.def7 hFlG' hxFs).2.1 _ hdom', ← hGiEq]; exact hval'
  exact hInd (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F hF rfl i j hi hj hiF hjFi

private theorem inter_self (X : TarskiSet.{u}) : X ∩ X = X := by
  apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

private theorem real_sub_trunc_eq_zero {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hle : a ≤ᵉ b) : (a -' b) = ∅ := by
  by_cases heq : a = b
  · subst heq; exact XREAL_1.th232 ha
  · rw [XREAL_0.def2 a b, ite_eq_right]
    intro h0
    have hlt : (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a) := XREAL_1.th50 ha hb ⟨hle, heq⟩
    have hge : b ≤ᵉ a := by
      have h1 := (XREAL_1.th6 (natR zero_isNat) (XREAL_0.sub_isReal ha hb) hb).mp h0
      rwa [zero_add_c (XCMPLX_0.real_isComplex hb), ← XCMPLX_1.th27 (XCMPLX_0.real_isComplex ha) (XCMPLX_0.real_isComplex hb)] at h1
    exact heq (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hle hge)

private theorem nat_sub_sub {a b c : TarskiSet.{u}} (ha : isNatural a) (hb : isNatural b) (hc : isNatural c) :
    ((a -' b) -' c) = (a -' (b +ᶜ c)) := by
  have hbcN := NAT_1.add_isNatural hb hc
  rcases XXREAL_0.le_connected (natE ha) (natE hbcN) with hle | hge
  · rw [real_sub_trunc_eq_zero (natR ha) (natR hbcN) hle]
    rcases XXREAL_0.le_connected (natE ha) (natE hb) with hab | hba
    · rw [real_sub_trunc_eq_zero (natR ha) (natR hb) hab]
      exact real_sub_trunc_eq_zero (natR zero_isNat) (natR hc) (NAT_1.th2 hc)
    · rw [XREAL_1.th233 (natR ha) (natR hb) hba]
      have habR := XREAL_0.sub_isReal (natR ha) (natR hb)
      have hab_le_c : (a -ᶜ b) ≤ᵉ c := by
        have h1 := (XREAL_1.th9 (natR ha) (natR hbcN) (natR hb)).mp hle
        rwa [XCMPLX_0.add_comm (natC hb) (natC hc), ← XCMPLX_1.th26 (natC hc) (natC hb)] at h1
      exact real_sub_trunc_eq_zero habR (natR hc) hab_le_c
  · have hba : b ≤ᵉ a := XXREAL_0.th2 (natE hb) (natE hbcN) (natE ha) (NAT_1.th11 hb hc) hge
    rw [XREAL_1.th233 (natR ha) (natR hbcN) hge, XREAL_1.th233 (natR ha) (natR hb) hba]
    have habR := XREAL_0.sub_isReal (natR ha) (natR hb)
    have hc_le_ab : c ≤ᵉ (a -ᶜ b) := by
      have h1 := (XREAL_1.th9 (natR hbcN) (natR ha) (natR hb)).mp hge
      rwa [XCMPLX_0.add_comm (natC hb) (natC hc), ← XCMPLX_1.th26 (natC hc) (natC hb)] at h1
    rw [XREAL_1.th233 habR (natR hc) hc_le_ab]
    exact (XCMPLX_1.th36 (natC ha) (natC hb) (natC hc)).symm

/-- `PRE_POLY:31` — `((dom f --> v) ** f)` is a `FinSequence of Y*`. -/
theorem th31 {X Y f v : TarskiSet.{u}} (_hX : X ≠ ∅) (hY : Y ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs X) f)
    (hv : FUNCT_2.isFunctionOf v X Y) :
    FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs Y) (PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f) := by
  have hM := FUNCOP_1.mapsTo_isFunction (RELAT_1.dom f) v
  have hMdom : RELAT_1.dom (FUNCOP_1.mapsTo (RELAT_1.dom f) v) = RELAT_1.dom f :=
    FUNCOP_1.mapsTo_dom (RELAT_1.dom f) v
  have hGfun := PBOOLE.msComp_isFunction (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f
  have hGdom : RELAT_1.dom (PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f) = RELAT_1.dom f := by
    rw [(PBOOLE.def19 _ _).1, hMdom, inter_self]
  have hGfs : FINSEQ_1.isFinSequence (PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f) :=
    ⟨hGfun, FINSEQ_1.len f, FINSEQ_1.len_isNatural hf.1, hGdom.trans (FINSEQ_1.def3 hf.1).symm⟩
  refine ⟨hGfs, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hGfun.2).mp hy
  have hkf : k ∈ RELAT_1.dom f := hGdom ▸ hk
  rw [(PBOOLE.def19 _ _).2 k (by rw [(PBOOLE.def19 _ _).1, hMdom, inter_self]; exact hkf),
      FUNCOP_1.th7 hkf]
  have hfk : FUNCT_1.apply f k ∈ FINSEQ_1.finSeqs X := hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hkf, rfl⟩)
  have hfkOf : FINSEQ_1.isFinSequenceOf X (FUNCT_1.apply f k) := (FINSEQ_1.def11 X _).mp hfk
  have hvDom : RELAT_1.dom v = X := ((FUNCT_2.def1 v X Y).mp hv.2).1 hY
  have hcompDom : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply f k) v) = RELAT_1.dom (FUNCT_1.apply f k) :=
    RELAT_1.th27 (hvDom.symm ▸ hfkOf.2)
  have hcompFs : FINSEQ_1.isFinSequence (RELAT_1.comp (FUNCT_1.apply f k) v) :=
    ⟨FUNCT_1.comp_isFunction hfkOf.1.1 hv.1.1, FINSEQ_1.len (FUNCT_1.apply f k),
      FINSEQ_1.len_isNatural hfkOf.1, hcompDom.trans (FINSEQ_1.def3 hfkOf.1).symm⟩
  refine (FINSEQ_1.def11 Y _).mpr ⟨hcompFs, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hcompFs.1.2).mp hw
  have hzf : z ∈ RELAT_1.dom (FUNCT_1.apply f k) := hcompDom ▸ hz
  rw [FUNCT_1.th13 hfkOf.1.1.2 hv.1.1.2 hzf]
  have hvalX : FUNCT_1.apply (FUNCT_1.apply f k) z ∈ RELAT_1.dom v :=
    hvDom.symm ▸ hfkOf.2 _ ((FUNCT_1.def3 hfkOf.1.1.2).mpr ⟨z, hzf, rfl⟩)
  exact (ZFMISC_1.th87.mp (hv.1.2 _ ((FUNCT_1.def2 (f := v)).1 hvalX))).2

/-- `PRE_POLY:32` — `∃ F : FinSequence of Y*, F = (dom f --> v) ** f ∧ v * FlattenSeq f = FlattenSeq F`. -/
theorem th32 {X Y f v : TarskiSet.{u}} (hX : X ≠ ∅) (hY : Y ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs X) f)
    (hv : FUNCT_2.isFunctionOf v X Y) :
    ∃ F, FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs Y) F ∧
      F = PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f ∧
      RELAT_1.comp (FlattenSeq X f) v = FlattenSeq Y F := by
  let F := PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom f) v) f
  have hF : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs Y) F := th31 hX hY hf hv
  refine ⟨F, hF, rfl, ?_⟩
  have hInd : ∀ n, isNatural n → ∀ g, FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs X) g →
      FINSEQ_1.len g = n →
      RELAT_1.comp (FlattenSeq X g) v = FlattenSeq Y (PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom g) v) g) := by
    refine NAT_1.sch_NatInd _ ?_ ?_
    · intro g hg hlen0
      have hg0 := eq_empty_of_len_zero hg.1 hlen0
      subst hg0
      have hG0 : PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom ∅) v) ∅ = ∅ := by
        apply TARSKI.th1; intro z; constructor
        · intro hz
          have hfun := PBOOLE.msComp_isFunction (FUNCOP_1.mapsTo (RELAT_1.dom ∅) v) ∅
          obtain ⟨a, b, rfl⟩ := hfun.1 z hz
          have ha := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
          rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self, RELAT_1.th38.1] at ha
          exact ((XBOOLE_0.empty_iff _).mp ha).elim
        · intro hz; exact ((XBOOLE_0.empty_iff _).mp hz).elim
      rw [hG0]
      change RELAT_1.comp (FlattenSeq X (FINSEQ_1.emptySeq (FINSEQ_1.finSeqs X))) v = FlattenSeq Y (FINSEQ_1.emptySeq (FINSEQ_1.finSeqs Y))
      rw [th2 X, th2 Y]; apply TARSKI.th1; intro z; constructor
      · intro hz
        obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation ∅ v) z hz
        obtain ⟨c, hc, _⟩ := (RELAT_1.def8 ∅ v a b).mp hz
        exact ((XBOOLE_0.empty_iff _).mp hc).elim
      · intro hz; exact ((XBOOLE_0.empty_iff _).mp hz).elim
    · intro n hn ih g hg hlen
      have hSplit := th13 hg.1 hn hlen
      let g' := FINSEQ_3.Del g (FINSEQ_1.len g)
      let x := FUNCT_1.apply g (FINSEQ_1.len g)
      have hg'len : FINSEQ_1.len g' = n := by dsimp only [g']; rw [hlen]; exact th12 hg.1 hn hlen
      have hg'fs := FINSEQ_3.del_isFinSequence (i := FINSEQ_1.len g) hg.1
      have hg'of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs X) g' :=
        ⟨hg'fs, fun y hy => hg.2 y (by rw [hSplit, FINSEQ_1.th31 hg'fs (FINSEQ_1.singletonSeq_isFinSequence x)]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))⟩
      have hldom : FINSEQ_1.len g ∈ RELAT_1.dom g := by
        rw [← FINSEQ_1.def3 hg.1, hlen]
        refine (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨?_, XXREAL_0.le_refl (natE (NAT_1.add_isNatural hn one_isNat))⟩
        rw [XCMPLX_0.add_comm (natC hn) (natC one_isNat)]; exact NAT_1.th11 one_isNat hn
      have hxMem : x ∈ FINSEQ_1.finSeqs X := hg.2 x ((FUNCT_1.def3 hg.1.1.2).mpr ⟨FINSEQ_1.len g, hldom, rfl⟩)
      have hxOf := (FINSEQ_1.def11 X _).mp hxMem
      let G := PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom g) v) g
      let G' := PBOOLE.msComp (FUNCOP_1.mapsTo (RELAT_1.dom g') v) g'
      have hGof := th31 hX hY hg hv
      have hG'of := th31 hX hY hg'of hv
      have hvxMem : RELAT_1.comp x v ∈ FINSEQ_1.finSeqs Y := by
        have hdomG : RELAT_1.dom G = RELAT_1.dom g := by
          rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]
        have hmem := hGof.2 _ ((FUNCT_1.def3 hGof.1.1.2).mpr ⟨FINSEQ_1.len g, hdomG.symm ▸ hldom, rfl⟩)
        rwa [(PBOOLE.def19 _ _).2 _ (by rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]; exact hldom),
             FUNCOP_1.th7 hldom] at hmem
      have hGsplit : G = FINSEQ_1.concat G' (FINSEQ_1.singletonSeq (RELAT_1.comp x v)) := by
        have hGdom : RELAT_1.dom G = RELAT_1.dom g := by rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]
        have hG'dom : RELAT_1.dom G' = RELAT_1.dom g' := by rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]
        have hG'len : FINSEQ_1.len G' = n := FINSEQ_1.len_eq_of_dom hG'of.1 hn (by rw [hG'dom, ← FINSEQ_1.def3 hg'fs, hg'len])
        have hSing := FINSEQ_1.singletonSeq_isFinSequence (RELAT_1.comp x v)
        have hRhs := FINSEQ_1.concat_isFinSequence hG'of.1 hSing
        have hRhsDom : RELAT_1.dom (FINSEQ_1.concat G' (FINSEQ_1.singletonSeq (RELAT_1.comp x v))) = RELAT_1.dom g := by
          rw [(FINSEQ_1.def7 hG'of.1 hSing).1, hG'len, ((FINSEQ_1.th40 hSing).mp rfl).1, ← hlen, FINSEQ_1.def3 hg.1]
        refine FUNCT_1.th2 hGof.1.1 hRhs.1 (hGdom.trans hRhsDom.symm) fun k hk => ?_
        have hkg : k ∈ RELAT_1.dom g := hGdom ▸ hk
        rw [(PBOOLE.def19 _ _).2 _ (by rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]; exact hkg), FUNCOP_1.th7 hkg]
        have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hg.1 k hkg)
        have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def3 hg.1).symm ▸ hkg)
        by_cases hkeq : k = FINSEQ_1.len g
        · subst hkeq
          have hidx : FINSEQ_1.len g = FINSEQ_1.len G' +ᶜ FUNCT_3.one := by rw [hG'len, hlen]
          exact ((congrArg (FUNCT_1.apply _) hidx).trans (FINSEQ_1.th42 hG'of.1 _)).symm
        · have hkLt : k <ᵉ FINSEQ_1.len g := ⟨hkLe, hkeq⟩
          have hkLeN : k ≤ᵉ n := (NAT_1.th13 hkN hn).mp (hlen ▸ hkLt)
          have hkg' : k ∈ RELAT_1.dom g' := by rw [← FINSEQ_1.def3 hg'fs, hg'len]; exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkLeN⟩
          have hkG' : k ∈ RELAT_1.dom G' := hG'dom.symm ▸ hkg'
          rw [(FINSEQ_1.def7 hG'of.1 hSing).2.1 k hkG',
              (PBOOLE.def19 _ _).2 _ (by rw [(PBOOLE.def19 _ _).1, FUNCOP_1.mapsTo_dom, inter_self]; exact hkg'),
              FUNCOP_1.th7 hkg', FINSEQ_3.th110 hg.1 hkN (FINSEQ_1.len_isNatural hg.1) hkLt]
      have hFlG : FlattenSeq Y G = FINSEQ_1.concat (FlattenSeq Y G') (RELAT_1.comp x v) := by
        rw [hGsplit, th3 hG'of (singleton_isFinSeqOf hvxMem), th1 hvxMem]
      have hFlX : FlattenSeq X g = FINSEQ_1.concat (FlattenSeq X g') x := by
        rw [hSplit, th3 hg'of (singleton_isFinSeqOf hxMem), th1 hxMem]
      rw [hFlX, hFlG, ← ih g' hg'of hg'len]
      -- Show (FlattenSeq X g' ^ x) * v = (FlattenSeq X g' * v) ^ (x * v)
      have hFlG'of := (FINSEQ_1.def11 X _).mp (FlattenSeq_mem hg'of)
      have hCat := FINSEQ_1.concat_isFinSequence hFlG'of.1 hxOf.1
      have hvDom : RELAT_1.dom v = X := ((FUNCT_2.def1 v X Y).mp hv.2).1 hY
      have hFlV : FINSEQ_1.isFinSequence (RELAT_1.comp (FlattenSeq X g') v) := by
        rw [ih g' hg'of hg'len]; exact reg_finSeqs_isFinSequence (FlattenSeq_mem hG'of)
      have hxvFs := reg_finSeqs_isFinSequence hvxMem
      have hLdom : RELAT_1.dom (RELAT_1.comp (FINSEQ_1.concat (FlattenSeq X g') x) v) =
          RELAT_1.dom (FINSEQ_1.concat (FlattenSeq X g') x) :=
        RELAT_1.th27 (fun y hy => by
          rw [hvDom]; rw [FINSEQ_1.th31 hFlG'of.1 hxOf.1] at hy
          rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
          · exact hFlG'of.2 _ h1
          · exact hxOf.2 _ h2)
      have hFlVdom : RELAT_1.dom (RELAT_1.comp (FlattenSeq X g') v) = RELAT_1.dom (FlattenSeq X g') :=
        RELAT_1.th27 (hvDom.symm ▸ hFlG'of.2)
      have hxvDom : RELAT_1.dom (RELAT_1.comp x v) = RELAT_1.dom x :=
        RELAT_1.th27 (hvDom.symm ▸ hxOf.2)
      have hlen1 : FINSEQ_1.len (RELAT_1.comp (FlattenSeq X g') v) = FINSEQ_1.len (FlattenSeq X g') :=
        FINSEQ_1.len_eq_of_dom hFlV (FINSEQ_1.len_isNatural hFlG'of.1) (hFlVdom.trans (FINSEQ_1.def3 hFlG'of.1).symm)
      have hlen2 : FINSEQ_1.len (RELAT_1.comp x v) = FINSEQ_1.len x :=
        FINSEQ_1.len_eq_of_dom hxvFs (FINSEQ_1.len_isNatural hxOf.1) (hxvDom.trans (FINSEQ_1.def3 hxOf.1).symm)
      have hRhs := FINSEQ_1.concat_isFinSequence hFlV hxvFs
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hCat.1 hv.1.1) hRhs.1
        (by rw [hLdom, (FINSEQ_1.def7 hFlG'of.1 hxOf.1).1, (FINSEQ_1.def7 hFlV hxvFs).1, hlen1, hlen2]) ?_
      intro k hk
      have hkCat : k ∈ RELAT_1.dom (FINSEQ_1.concat (FlattenSeq X g') x) := hLdom ▸ hk
      rw [FUNCT_1.th13 hCat.1.2 hv.1.1.2 hkCat]
      by_cases hk1 : k ∈ RELAT_1.dom (FlattenSeq X g')
      · rw [(FINSEQ_1.def7 hFlG'of.1 hxOf.1).2.1 k hk1,
            (FINSEQ_1.def7 hFlV hxvFs).2.1 k (hFlVdom.symm ▸ hk1),
            FUNCT_1.th13 hFlG'of.1.1.2 hv.1.1.2 hk1]
      · have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hCat k hkCat)
        have hlenA := FINSEQ_1.len_isNatural hFlG'of.1
        have hlenB := FINSEQ_1.len_isNatural hxOf.1
        have ⟨h1k, hkLe⟩ := (FINSEQ_1.th1 hkN).mp ((FINSEQ_1.def7 hFlG'of.1 hxOf.1).1 ▸ hkCat)
        have hLt : FINSEQ_1.len (FlattenSeq X g') <ᵉ k := by
          rcases XXREAL_0.le_connected (natE hkN) (natE hlenA) with h | h
          · exact absurd (FINSEQ_1.def3 hFlG'of.1 ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, h⟩) hk1
          · exact ⟨h, fun heq => hk1 (FINSEQ_1.def3 hFlG'of.1 ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, heq ▸ XXREAL_0.le_refl (natE hlenA)⟩)⟩
        have h1Lt := nat_succ_le_of_lt hlenA hkN hLt
        rw [FINSEQ_1.th23 hFlG'of.1 hxOf.1 hkN h1Lt hkLe,
            FINSEQ_1.th23 hFlV hxvFs hkN (hlen1.symm ▸ h1Lt) (hlen1.symm ▸ hlen2.symm ▸ hkLe), hlen1]
        have hjDom : k -ᶜ FINSEQ_1.len (FlattenSeq X g') ∈ RELAT_1.dom x := by
          have hjN : isNatural (k -ᶜ FINSEQ_1.len (FlattenSeq X g')) := by
            have hge := (XREAL_1.th9 (natR hlenA) (natR hkN) (natR hlenA)).mp hLt.1
            rw [XCMPLX_1.th14 (natC hlenA)] at hge
            exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hkN) (INT_1.natural_isInteger hlenA)) hge)
          have h1j : FUNCT_3.one ≤ᵉ (k -ᶜ FINSEQ_1.len (FlattenSeq X g')) := by
            have h := nat_succ_le_of_lt zero_isNat hjN (XREAL_1.th50 (natR hlenA) (natR hkN) hLt)
            rwa [zero_add_c (natC one_isNat)] at h
          have hjLe : (k -ᶜ FINSEQ_1.len (FlattenSeq X g')) ≤ᵉ FINSEQ_1.len x := by
            have h := (XREAL_1.th9 (natR hkN) (natR (NAT_1.add_isNatural hlenA hlenB)) (natR hlenA)).mp hkLe
            rwa [XCMPLX_0.add_comm (natC hlenA) (natC hlenB), ← XCMPLX_1.th26 (natC hlenB) (natC hlenA)] at h
          rw [← FINSEQ_1.def3 hxOf.1]; exact (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjLe⟩
        rw [FUNCT_1.th13 hxOf.1.1.2 hv.1.1.2 hjDom]
  exact hInd (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1) f hf rfl

/-! ## Section 3: Pointwise `+`, `-'` on ManySortedSets & `support` / `finite-support` (`Def5`–`Def8`, `Th33`–`Th39`) -/

/-- Registration: `f +* (x, n)` is `natural-valued` when `f` is `natural-valued` and `n : Nat`. -/
theorem reg_update_isNaturalValued {f x n : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hnat : VALUED_0.isNaturalValued f) (hn : isNatural n) :
    VALUED_0.isNaturalValued (FUNCT_7.update f x n) := by
  intro y hy
  have huf := FUNCT_7.update_isFunction (i := x) (x := n) hf
  obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 huf.2).mp hy
  by_cases hzx : z = x
  · subst hzx
    by_cases hxd : z ∈ RELAT_1.dom f
    · rw [FUNCT_7.th31 hf hxd]; exact (ORDINAL1.def12 _).mp hn
    · have hu : FUNCT_7.update f z n = f := by unfold FUNCT_7.update; rw [ite_eq_right hxd]
      rw [hu]; exact hnat _ ((FUNCT_1.def3 hf.2).mpr ⟨z, hu ▸ hz, rfl⟩)
  · rw [FUNCT_7.th32 hf (fun h => hzx h.symm)]
    have hzd : z ∈ RELAT_1.dom f := by
      unfold FUNCT_7.update at hz
      by_cases hxd : x ∈ RELAT_1.dom f
      · rw [ite_eq_left hxd, (FUNCT_4.def1 _ _).2.1] at hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
        · exact h1
        · rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom] at h2; exact absurd ((TARSKI.def1 _ _).mp h2) hzx
      · rwa [ite_eq_right hxd] at hz
    exact hnat _ ((FUNCT_1.def3 hf.2).mpr ⟨z, hzd, rfl⟩)

/-- Registration: `f +* (x, r)` is `real-valued` when `f` is `real-valued` and `r : Real`. -/
theorem reg_update_isRealValued {f x r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hreal : VALUED_0.isRealValued f) (hr : XREAL_0.isReal r) :
    VALUED_0.isRealValued (FUNCT_7.update f x r) := by
  intro y hy
  have huf := FUNCT_7.update_isFunction (i := x) (x := r) hf
  obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 huf.2).mp hy
  by_cases hzx : z = x
  · subst hzx
    by_cases hxd : z ∈ RELAT_1.dom f
    · rw [FUNCT_7.th31 hf hxd]; exact (XREAL_0.def1 _).mp hr
    · have hu : FUNCT_7.update f z r = f := by unfold FUNCT_7.update; rw [ite_eq_right hxd]
      rw [hu]; exact hreal _ ((FUNCT_1.def3 hf.2).mpr ⟨z, hu ▸ hz, rfl⟩)
  · rw [FUNCT_7.th32 hf (fun h => hzx h.symm)]
    have hzd : z ∈ RELAT_1.dom f := by
      unfold FUNCT_7.update at hz
      by_cases hxd : x ∈ RELAT_1.dom f
      · rw [ite_eq_left hxd, (FUNCT_4.def1 _ _).2.1] at hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
        · exact h1
        · rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom] at h2; exact absurd ((TARSKI.def1 _ _).mp h2) hzx
      · rwa [ite_eq_right hxd] at hz
    exact hreal _ ((FUNCT_1.def3 hf.2).mpr ⟨z, hzd, rfl⟩)

/-- Helper: `FUNCT_1.apply f x = ∅` whenever `x ∉ dom f`. -/
private theorem apply_outside_dom {f x : TarskiSet.{u}} (hx : x ∉ RELAT_1.dom f) :
    FUNCT_1.apply f x = ∅ :=
  (FUNCT_1.def2 (f := f)).2 hx

/-- `PRE_POLY:def 5` (redefinition) — `b1 + b2` (`VALUED_1.fadd b1 b2`) is a `ManySortedSet of X`
    satisfying `(b1 + b2).x = b1.x + b2.x` for all `x`. -/
theorem def5 {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (_hc1 : VALUED_0.isComplexValued b1) (_hc2 : VALUED_0.isComplexValued b2) :
    PBOOLE.isManySortedSet X (VALUED_1.fadd b1 b2) ∧
    ∀ x, FUNCT_1.apply (VALUED_1.fadd b1 b2) x = FUNCT_1.apply b1 x +ᶜ FUNCT_1.apply b2 x := by
  have hdom : RELAT_1.dom (VALUED_1.fadd b1 b2) = X := by
    rw [VALUED_1.def1_dom, hb1.2, hb2.2, inter_self]
  refine ⟨⟨VALUED_1.fadd_isFunction b1 b2, hdom⟩, fun x => ?_⟩
  by_cases hx : x ∈ X
  · exact VALUED_1.def1_apply (hdom.symm ▸ hx)
  · rw [apply_outside_dom (hdom ▸ hx), apply_outside_dom (hb1.2 ▸ hx), apply_outside_dom (hb2.2 ▸ hx),
        zero_add_c (natC zero_isNat)]

/-- `PRE_POLY:def 6` — pointwise truncated subtraction `b1 -' b2` on natural-valued `ManySortedSet of X`. -/
noncomputable def bagSub (X b1 b2 : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda X (fun x => FUNCT_1.apply b1 x -' FUNCT_1.apply b2 x)

theorem def6 {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2) :
    PBOOLE.isManySortedSet X (bagSub X b1 b2) ∧
    ∀ x, FUNCT_1.apply (bagSub X b1 b2) x = FUNCT_1.apply b1 x -' FUNCT_1.apply b2 x := by
  refine ⟨PBOOLE.msLambda_isManySortedSet X _, fun x => ?_⟩
  by_cases hx : x ∈ X
  · exact PBOOLE.msLambda_apply _ hx
  · rw [apply_outside_dom (by unfold bagSub; rw [msLam_dom]; exact hx),
        apply_outside_dom (hb1.2 ▸ hx), apply_outside_dom (hb2.2 ▸ hx),
        XREAL_1.th232 (natR zero_isNat)]

/-- `PRE_POLY:33` — extensionality for `b1 + b2` on real-valued `ManySortedSet of X`. -/
theorem th33 {X b b1 b2 : TarskiSet.{u}}
    (hb : PBOOLE.isManySortedSet X b) (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (hval : ∀ x, x ∈ X → FUNCT_1.apply b x = FUNCT_1.apply b1 x +ᶜ FUNCT_1.apply b2 x) :
    b = VALUED_1.fadd b1 b2 := by
  have hdom : RELAT_1.dom (VALUED_1.fadd b1 b2) = X := by
    rw [VALUED_1.def1_dom, hb1.2, hb2.2, inter_self]
  refine FUNCT_1.th2 hb.1 (VALUED_1.fadd_isFunction b1 b2) (hb.2.trans hdom.symm) fun x hx => ?_
  have hxX : x ∈ X := hb.2 ▸ hx
  rw [hval x hxX, VALUED_1.def1_apply (hdom.symm ▸ hxX)]

/-- `PRE_POLY:34` — extensionality for `b1 -' b2` on natural-valued `ManySortedSet of X`. -/
theorem th34 {X b b1 b2 : TarskiSet.{u}}
    (hb : PBOOLE.isManySortedSet X b) (_hb1 : PBOOLE.isManySortedSet X b1) (_hb2 : PBOOLE.isManySortedSet X b2)
    (hval : ∀ x, x ∈ X → FUNCT_1.apply b x = FUNCT_1.apply b1 x -' FUNCT_1.apply b2 x) :
    b = bagSub X b1 b2 := by
  refine FUNCT_1.th2 hb.1 (msLam_fun X _) (hb.2.trans (msLam_dom X _).symm) fun x hx => ?_
  have hxX : x ∈ X := hb.2 ▸ hx
  unfold bagSub; rw [hval x hxX, PBOOLE.msLambda_apply _ hxX]

/-- Registration: `b1 + b2` is `natural-valued` for natural-valued `ManySortedSet of X`. -/
theorem reg_fadd_isNaturalValued {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (hn1 : VALUED_0.isNaturalValued b1) (hn2 : VALUED_0.isNaturalValued b2) :
    VALUED_0.isNaturalValued (VALUED_1.fadd b1 b2) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fadd_isFunction b1 b2).2).mp hy
  rw [VALUED_1.def1_apply hx]
  have hxX : x ∈ X := by rw [VALUED_1.def1_dom, hb1.2, hb2.2, inter_self] at hx; exact hx
  have h1 : isNatural (FUNCT_1.apply b1 x) := (ORDINAL1.def12 _).mpr (hn1 _ ((FUNCT_1.def3 hb1.1.2).mpr ⟨x, hb1.2.symm ▸ hxX, rfl⟩))
  have h2 : isNatural (FUNCT_1.apply b2 x) := (ORDINAL1.def12 _).mpr (hn2 _ ((FUNCT_1.def3 hb2.1.2).mpr ⟨x, hb2.2.symm ▸ hxX, rfl⟩))
  exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural h1 h2)

/-- Registration: `b1 -' b2` is `natural-valued` for natural-valued `ManySortedSet of X`. -/
theorem reg_bagSub_isNaturalValued {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (hn1 : VALUED_0.isNaturalValued b1) (hn2 : VALUED_0.isNaturalValued b2) :
    VALUED_0.isNaturalValued (bagSub X b1 b2) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (msLam_fun X _).2).mp hy
  have hxX : x ∈ X := msLam_dom X _ ▸ hx
  rw [PBOOLE.msLambda_apply _ hxX]
  have h1 : isNatural (FUNCT_1.apply b1 x) := (ORDINAL1.def12 _).mpr (hn1 _ ((FUNCT_1.def3 hb1.1.2).mpr ⟨x, hb1.2.symm ▸ hxX, rfl⟩))
  have h2 : isNatural (FUNCT_1.apply b2 x) := (ORDINAL1.def12 _).mpr (hn2 _ ((FUNCT_1.def3 hb2.1.2).mpr ⟨x, hb2.2.symm ▸ hxX, rfl⟩))
  rcases XXREAL_0.le_connected (natE h1) (natE h2) with hle | hge
  · rw [real_sub_trunc_eq_zero (natR h1) (natR h2) hle]; exact (ORDINAL1.def12 _).mp zero_isNat
  · rw [XREAL_1.th233 (natR h1) (natR h2) hge]
    have h0 := (XREAL_1.th9 (natR h2) (natR h1) (natR h2)).mp hge
    rw [XCMPLX_1.th14 (natC h2)] at h0
    exact INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger h1) (INT_1.natural_isInteger h2)) h0

/-- `PRE_POLY:35` — `(b1 + b2) + b3 = b1 + (b2 + b3)`. -/
theorem th35 {X b1 b2 b3 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2) (hb3 : PBOOLE.isManySortedSet X b3)
    (hr1 : VALUED_0.isRealValued b1) (hr2 : VALUED_0.isRealValued b2) (hr3 : VALUED_0.isRealValued b3) :
    VALUED_1.fadd (VALUED_1.fadd b1 b2) b3 = VALUED_1.fadd b1 (VALUED_1.fadd b2 b3) := by
  have hd12 : RELAT_1.dom (VALUED_1.fadd b1 b2) = X := by rw [VALUED_1.def1_dom, hb1.2, hb2.2, inter_self]
  have hd23 : RELAT_1.dom (VALUED_1.fadd b2 b3) = X := by rw [VALUED_1.def1_dom, hb2.2, hb3.2, inter_self]
  have hdL : RELAT_1.dom (VALUED_1.fadd (VALUED_1.fadd b1 b2) b3) = X := by rw [VALUED_1.def1_dom, hd12, hb3.2, inter_self]
  have hdR : RELAT_1.dom (VALUED_1.fadd b1 (VALUED_1.fadd b2 b3)) = X := by rw [VALUED_1.def1_dom, hb1.2, hd23, inter_self]
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _) (hdL.trans hdR.symm) fun x hx => ?_
  have hxX : x ∈ X := hdL ▸ hx
  rw [VALUED_1.def1_apply (hdL.symm ▸ hxX), VALUED_1.def1_apply (hd12.symm ▸ hxX),
      VALUED_1.def1_apply (hdR.symm ▸ hxX), VALUED_1.def1_apply (hd23.symm ▸ hxX)]
  have hc1 := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (hr1 _ ((FUNCT_1.def3 hb1.1.2).mpr ⟨x, hb1.2.symm ▸ hxX, rfl⟩)))
  have hc2 := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (hr2 _ ((FUNCT_1.def3 hb2.1.2).mpr ⟨x, hb2.2.symm ▸ hxX, rfl⟩)))
  have hc3 := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (hr3 _ ((FUNCT_1.def3 hb3.1.2).mpr ⟨x, hb3.2.symm ▸ hxX, rfl⟩)))
  exact (XCMPLX_1.th1 hc1 hc2 hc3).symm

/-- `PRE_POLY:36` — `b -' c -' d = b -' (c + d)`. -/
theorem th36 {X b c d : TarskiSet.{u}}
    (hb : PBOOLE.isManySortedSet X b) (hc : PBOOLE.isManySortedSet X c) (hd : PBOOLE.isManySortedSet X d)
    (hnb : VALUED_0.isNaturalValued b) (hnc : VALUED_0.isNaturalValued c) (hnd : VALUED_0.isNaturalValued d) :
    bagSub X (bagSub X b c) d = bagSub X b (VALUED_1.fadd c d) := by
  have hdcd : RELAT_1.dom (VALUED_1.fadd c d) = X := by rw [VALUED_1.def1_dom, hc.2, hd.2, inter_self]
  refine FUNCT_1.th2 (msLam_fun X _) (msLam_fun X _) ((msLam_dom X _).trans (msLam_dom X _).symm) fun x hx => ?_
  have hxX : x ∈ X := msLam_dom X _ ▸ hx
  unfold bagSub; rw [PBOOLE.msLambda_apply _ hxX, PBOOLE.msLambda_apply _ hxX, PBOOLE.msLambda_apply _ hxX,
      VALUED_1.def1_apply (hdcd.symm ▸ hxX)]
  have h1 : isNatural (FUNCT_1.apply b x) := (ORDINAL1.def12 _).mpr (hnb _ ((FUNCT_1.def3 hb.1.2).mpr ⟨x, hb.2.symm ▸ hxX, rfl⟩))
  have h2 : isNatural (FUNCT_1.apply c x) := (ORDINAL1.def12 _).mpr (hnc _ ((FUNCT_1.def3 hc.1.2).mpr ⟨x, hc.2.symm ▸ hxX, rfl⟩))
  have h3 : isNatural (FUNCT_1.apply d x) := (ORDINAL1.def12 _).mpr (hnd _ ((FUNCT_1.def3 hd.1.2).mpr ⟨x, hd.2.symm ▸ hxX, rfl⟩))
  exact nat_sub_sub h1 h2 h3

/-- `PRE_POLY:def 7` — `support f = { x ∈ dom f | f.x ≠ 0 }`. -/
noncomputable def support (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (RELAT_1.dom f) (fun x => FUNCT_1.apply f x ≠ ∅))

theorem def7 (f x : TarskiSet.{u}) :
    x ∈ support f ↔ FUNCT_1.apply f x ≠ ∅ := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (RELAT_1.dom f) (fun x => FUNCT_1.apply f x ≠ ∅)) x
  unfold support; rw [hspec]
  refine ⟨fun h => h.2, fun hne => ⟨?_, hne⟩⟩
  exact Classical.byContradiction fun hnd => hne (apply_outside_dom hnd)

/-- `PRE_POLY:37` — `support f ⊆ dom f`. -/
theorem th37 (f : TarskiSet.{u}) : support f ⊆ RELAT_1.dom f := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation (RELAT_1.dom f) (fun x => FUNCT_1.apply f x ≠ ∅)) x).mp hx).1

/-- `PRE_POLY:def 8` — `f is finite-support ↔ support f is finite`. -/
def isFiniteSupport (f : TarskiSet.{u}) : Prop :=
  FINSET_1.isFinite (support f)

theorem def8 (f : TarskiSet.{u}) : isFiniteSupport f ↔ FINSET_1.isFinite (support f) := Iff.rfl

/-- Registration: every finite function is `finite-support`. -/
theorem reg_finite_isFiniteSupport {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfin : FINSET_1.isFinite f) : isFiniteSupport f := by
  have hdomFin : FINSET_1.isFinite (RELAT_1.dom f) := by
    have hcard : CARD_1.card (RELAT_1.dom f) = CARD_1.card f := (card_eq_card_dom hf).symm
    exact CARD_1.th38 ((CARD_1.th5 f (RELAT_1.dom f)).mpr (card_eq_card_dom hf)) hfin
  exact FINSET_1.subset_isFinite (th37 f) hdomFin

/-- Registration: there exists a `natural-valued finite-support non empty Function`. -/
theorem reg_natVal_finSupp_nonempty :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ VALUED_0.isNaturalValued f ∧ isFiniteSupport f ∧ f ≠ ∅ := by
  let f := FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hf := FUNCOP_1.dotArrow_isFunction (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom] at hx
    rw [(TARSKI.def1 _ _).mp hx, FUNCOP_1.th72]; exact (ORDINAL1.def12 _).mp zero_isNat
  · have hsup : support f = ∅ := by
      apply TARSKI.th1; intro z; refine ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
      have hne := (def7 f z).mp hz
      have hzd := th37 f z hz
      dsimp only [f] at hzd hne
      rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom] at hzd
      rw [(TARSKI.def1 _ _).mp hzd, FUNCOP_1.th72] at hne
      exact (hne rfl).elim
    rw [isFiniteSupport, hsup]; exact FINSET_1.empty_isFinite
  · intro h0
    have hd : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f := by dsimp only [f]; rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]; exact (TARSKI.def1 _ _).mpr rfl
    rw [h0, RELAT_1.th38.1] at hd; exact (XBOOLE_0.empty_iff _).mp hd

/-- Registration: `support f` is finite for a `finite-support` function `f`. -/
theorem reg_support_isFinite {f : TarskiSet.{u}} (hf : isFiniteSupport f) :
    FINSET_1.isFinite (support f) := hf

/-- Registration: for any set `X`, `X --> 0` is a `finite-support Function of X, NAT`. -/
theorem reg_zeroFun_isFiniteSupport (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo X ∅) X NUMBERS.NAT ∧ isFiniteSupport (FUNCOP_1.mapsTo X ∅) := by
  have hfun := FUNCOP_1.mapsTo_isFunction X (∅ : TarskiSet.{u})
  have hdom := FUNCOP_1.mapsTo_dom X (∅ : TarskiSet.{u})
  have hrng : RELAT_1.rng (FUNCOP_1.mapsTo X ∅) ⊆ NUMBERS.NAT := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [FUNCOP_1.th7 (hdom ▸ hx)]; exact (ORDINAL1.def12 _).mp zero_isNat
  refine ⟨⟨⟨hfun, fun z hz => by
      obtain ⟨a, b, rfl⟩ := hfun.1 z hz
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩,
        hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩)⟩⟩,
    (FUNCT_2.def1 _ X NUMBERS.NAT).mpr ⟨fun _ => hdom, fun h0 => ((XBOOLE_0.empty_iff _).mp (by rw [← h0]; exact (ORDINAL1.def12 _).mp zero_isNat)).elim⟩⟩, ?_⟩
  have hsup : support (FUNCOP_1.mapsTo X ∅) = ∅ := by
    apply TARSKI.th1; intro z; refine ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
    have hzd : z ∈ X := hdom ▸ th37 _ z hz
    exact ((def7 _ z).mp hz (FUNCOP_1.th7 hzd)).elim
  rw [isFiniteSupport, hsup]; exact FINSET_1.empty_isFinite

/-- Registration: `f +* (x, y)` is `finite-support` whenever `f` is `finite-support`. -/
theorem reg_update_isFiniteSupport {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfs : isFiniteSupport f) : isFiniteSupport (FUNCT_7.update f x y) := by
  have hsub : support (FUNCT_7.update f x y) ⊆ support f ∪ TARSKI.singleton x := by
    intro z hz
    by_cases hzx : z = x
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzx))
    · have hne := (def7 _ z).mp hz
      rw [FUNCT_7.th32 hf (fun h => hzx h.symm)] at hne
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((def7 f z).mpr hne))
  exact FINSET_1.subset_isFinite hsub (FINSET_1.union_isFinite hfs (FINSET_1.singleton_isFinite x))

/-- Registration: for any set `X`, there exists a `natural-valued finite-support ManySortedSet of X`. -/
theorem reg_natVal_finSupp_MSS (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, PBOOLE.isManySortedSet X f ∧ VALUED_0.isNaturalValued f ∧ isFiniteSupport f := by
  refine ⟨FUNCOP_1.mapsTo X ∅, ⟨FUNCOP_1.mapsTo_isFunction X ∅, FUNCOP_1.mapsTo_dom X ∅⟩, ?_, (reg_zeroFun_isFiniteSupport X).2⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X ∅).2).mp hy
  rw [FUNCOP_1.th7 (FUNCOP_1.mapsTo_dom X ∅ ▸ hx)]; exact (ORDINAL1.def12 _).mp zero_isNat

/-- `PRE_POLY:38` — `support (b1 + b2) = support b1 ∪ support b2` for natural-valued `ManySortedSet of X`. -/
theorem th38 {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (hn1 : VALUED_0.isNaturalValued b1) (hn2 : VALUED_0.isNaturalValued b2) :
    support (VALUED_1.fadd b1 b2) = support b1 ∪ support b2 := by
  have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hn1 y hy)))
  have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hn2 y hy)))
  have ⟨_, happ⟩ := def5 hb1 hb2 hc1 hc2
  apply TARSKI.th1; intro x
  rw [def7, XBOOLE_0.def3, def7, def7, happ x]
  have h1 : isNatural (FUNCT_1.apply b1 x) := by
    by_cases hx : x ∈ X
    · exact (ORDINAL1.def12 _).mpr (hn1 _ ((FUNCT_1.def3 hb1.1.2).mpr ⟨x, hb1.2.symm ▸ hx, rfl⟩))
    · rw [apply_outside_dom (hb1.2 ▸ hx)]; exact zero_isNat
  have h2 : isNatural (FUNCT_1.apply b2 x) := by
    by_cases hx : x ∈ X
    · exact (ORDINAL1.def12 _).mpr (hn2 _ ((FUNCT_1.def3 hb2.1.2).mpr ⟨x, hb2.2.symm ▸ hx, rfl⟩))
    · rw [apply_outside_dom (hb2.2 ▸ hx)]; exact zero_isNat
  constructor
  · intro hne
    by_cases h10 : FUNCT_1.apply b1 x = ∅
    · right; intro h20; exact hne (by rw [h10, h20, zero_add_c (natC zero_isNat)])
    · exact Or.inl h10
  · intro hor heq
    rcases hor with h1ne | h2ne
    · have hge : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply b1 x := ⟨NAT_1.th2 h1, fun h => h1ne h.symm⟩
      have hpos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_1.apply b1 x +ᶜ FUNCT_1.apply b2 x) := by
        have hsum := XREAL_1.th8 (natR zero_isNat) (natR h1) (natR zero_isNat) (natR h2) hge (NAT_1.th2 h2)
        rwa [zero_add_c (natC zero_isNat)] at hsum
      exact hpos.2 heq.symm
    · have hge : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply b2 x := ⟨NAT_1.th2 h2, fun h => h2ne h.symm⟩
      have hpos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_1.apply b1 x +ᶜ FUNCT_1.apply b2 x) := by
        have hsum := XREAL_1.th8 (natR zero_isNat) (natR h2) (natR zero_isNat) (natR h1) hge (NAT_1.th2 h1)
        rwa [zero_add_c (natC zero_isNat), XCMPLX_0.add_comm (natC h2) (natC h1)] at hsum
      exact hpos.2 heq.symm

/-- `PRE_POLY:39` — `support (b1 -' b2) ⊆ support b1` for natural-valued `ManySortedSet of X`. -/
theorem th39 {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (_hn1 : VALUED_0.isNaturalValued b1) (hn2 : VALUED_0.isNaturalValued b2) :
    support (bagSub X b1 b2) ⊆ support b1 := by
  have ⟨_, happ⟩ := def6 hb1 hb2
  intro x hx
  have hne := (def7 _ x).mp hx
  rw [happ x] at hne
  refine (def7 b1 x).mpr fun h0 => hne ?_
  have h2 : isNatural (FUNCT_1.apply b2 x) := by
    by_cases hxX : x ∈ X
    · exact (ORDINAL1.def12 _).mpr (hn2 _ ((FUNCT_1.def3 hb2.1.2).mpr ⟨x, hb2.2.symm ▸ hxX, rfl⟩))
    · rw [apply_outside_dom (hb2.2 ▸ hxX)]; exact zero_isNat
  rw [h0]; exact real_sub_trunc_eq_zero (natR zero_isNat) (natR h2) (NAT_1.th2 h2)

/-! ## Section 4: Bags, lexicographic bag order, divisibility, `Bags X`, `EmptyBag X`, `BagOrder n` (`Def9`–`Def14`, `Th40`–`Th60`) -/

/-- Mode: `b is bag of X` — a natural-valued finite-support ManySortedSet of `X`. -/
def isBag (X b : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet X b ∧ VALUED_0.isNaturalValued b ∧ isFiniteSupport b

/-- Helper: every value `b.x` of a `bag of X` is a natural number. -/
private theorem bag_apply_isNat {X b : TarskiSet.{u}} (hb : isBag X b) (x : TarskiSet.{u}) :
    isNatural (FUNCT_1.apply b x) := by
  by_cases hx : x ∈ X
  · exact (ORDINAL1.def12 _).mpr (hb.2.1 _ ((FUNCT_1.def3 hb.1.1.2).mpr ⟨x, hb.1.2.symm ▸ hx, rfl⟩))
  · rw [apply_outside_dom (hb.1.2 ▸ hx)]; exact zero_isNat

/-- Registration: any `ManySortedSet` of a finite set `X` is `finite-support`. -/
theorem reg_finite_dom_isFiniteSupport {X f : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (hf : PBOOLE.isManySortedSet X f) : isFiniteSupport f :=
  FINSET_1.subset_isFinite (hf.2 ▸ th37 f) hX

/-- Registration: `b1 + b2` is a `bag of X` (and `finite-support`) for bags `b1, b2`. -/
theorem reg_bag_add_isBag {X b1 b2 : TarskiSet.{u}} (hb1 : isBag X b1) (hb2 : isBag X b2) :
    isBag X (VALUED_1.fadd b1 b2) := by
  have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb1.2.1 y hy)))
  have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb2.2.1 y hy)))
  refine ⟨(def5 hb1.1 hb2.1 hc1 hc2).1, reg_fadd_isNaturalValued hb1.1 hb2.1 hb1.2.1 hb2.2.1, ?_⟩
  rw [isFiniteSupport, th38 hb1.1 hb2.1 hb1.2.1 hb2.2.1]
  exact FINSET_1.union_isFinite hb1.2.2 hb2.2.2

/-- Registration: `b1 -' b2` is a `bag of X` (and `finite-support`) for bags `b1, b2`. -/
theorem reg_bag_sub_isBag {X b1 b2 : TarskiSet.{u}} (hb1 : isBag X b1) (hb2 : isBag X b2) :
    isBag X (bagSub X b1 b2) :=
  ⟨(def6 hb1.1 hb2.1).1, reg_bagSub_isNaturalValued hb1.1 hb2.1 hb1.2.1 hb2.2.1,
    FINSET_1.subset_isFinite (th39 hb1.1 hb2.1 hb1.2.1 hb2.2.1) hb1.2.2⟩

/-- `PRE_POLY:40` — `X --> 0` is a `bag of X`. -/
theorem th40 (X : TarskiSet.{u}) : isBag X (FUNCOP_1.mapsTo X ∅) := by
  refine ⟨⟨FUNCOP_1.mapsTo_isFunction X ∅, FUNCOP_1.mapsTo_dom X ∅⟩, ?_, (reg_zeroFun_isFiniteSupport X).2⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X ∅).2).mp hy
  rw [FUNCOP_1.th7 (FUNCOP_1.mapsTo_dom X ∅ ▸ hx)]; exact (ORDINAL1.def12 _).mp zero_isNat

/-- `PRE_POLY:def 9` — lexicographic strict order `p < q` on bags of an ordinal `n`. -/
def bagLt (p q : TarskiSet.{u}) : Prop :=
  ∃ k, ORDINAL1.isOrdinal k ∧ FUNCT_1.apply p k <ᵉ FUNCT_1.apply q k ∧
    ∀ l, ORDINAL1.isOrdinal l → l ∈ k → FUNCT_1.apply p l = FUNCT_1.apply q l

theorem def9 (p q : TarskiSet.{u}) :
    bagLt p q ↔ ∃ k, ORDINAL1.isOrdinal k ∧ FUNCT_1.apply p k <ᵉ FUNCT_1.apply q k ∧
      ∀ l, ORDINAL1.isOrdinal l → l ∈ k → FUNCT_1.apply p l = FUNCT_1.apply q l := Iff.rfl

/-- Asymmetry of `bagLt` (`PRE_POLY:def 9` asymmetry). -/
theorem bagLt_asymm {n p q : TarskiSet.{u}} (_hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) (hpq : bagLt p q) : ¬ bagLt q p := by
  rintro ⟨k2, hk2, hlt2, heq2⟩
  obtain ⟨k1, hk1, hlt1, heq1⟩ := hpq
  rcases ORDINAL1.th14 hk1 hk2 with h12 | rfl | h21
  · have := heq2 k1 hk1 h12; exact hlt1.2 this.symm
  · exact hlt1.2 (XXREAL_0.th1 (natE (bag_apply_isNat hp k1)) (natE (bag_apply_isNat hq k1)) hlt1.1 hlt2.1)
  · have := heq1 k2 hk2 h21; exact hlt2.2 this.symm

/-- `PRE_POLY:41` — transitivity of `bagLt`. -/
theorem th41 {n p q r : TarskiSet.{u}} (_hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) (hr : isBag n r)
    (hpq : bagLt p q) (hqr : bagLt q r) : bagLt p r := by
  obtain ⟨k1, hk1, hlt1, heq1⟩ := hpq
  obtain ⟨k2, hk2, hlt2, heq2⟩ := hqr
  rcases ORDINAL1.th14 hk1 hk2 with h12 | rfl | h21
  · refine ⟨k1, hk1, ?_, fun l hl hlk1 => (heq1 l hl hlk1).trans (heq2 l hl (ORDINAL1.th10 hk2.1 hlk1 h12))⟩
    rw [← heq2 k1 hk1 h12]; exact hlt1
  · refine ⟨k1, hk1, ?_, fun l hl hlk1 => (heq1 l hl hlk1).trans (heq2 l hl hlk1)⟩
    have hle := XXREAL_0.th2 (natE (bag_apply_isNat hp k1)) (natE (bag_apply_isNat hq k1)) (natE (bag_apply_isNat hr k1)) hlt1.1 hlt2.1
    refine ⟨hle, fun heq => hlt1.2 (XXREAL_0.th1 (natE (bag_apply_isNat hp k1)) (natE (bag_apply_isNat hq k1)) hlt1.1 (heq ▸ hlt2.1))⟩
  · refine ⟨k2, hk2, ?_, fun l hl hlk2 => (heq1 l hl (ORDINAL1.th10 hk1.1 hlk2 h21)).trans (heq2 l hl hlk2)⟩
    rw [heq1 k2 hk2 h21]; exact hlt2

/-- `PRE_POLY:def 10` — `p <=' q ↔ p < q ∨ p = q`. -/
def bagLe (p q : TarskiSet.{u}) : Prop := bagLt p q ∨ p = q

theorem def10 (p q : TarskiSet.{u}) : bagLe p q ↔ bagLt p q ∨ p = q := Iff.rfl

theorem bagLe_refl (p : TarskiSet.{u}) : bagLe p p := Or.inr rfl

/-- `PRE_POLY:42` — transitivity of `bagLe`. -/
theorem th42 {n p q r : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) (hr : isBag n r)
    (hpq : bagLe p q) (hqr : bagLe q r) : bagLe p r := by
  rcases hpq with h1 | rfl
  · rcases hqr with h2 | rfl
    · exact Or.inl (th41 hn hp hq hr h1 h2)
    · exact Or.inl h1
  · exact hqr

/-- `PRE_POLY:43` — `p < q ∧ q <=' r → p < r`. -/
theorem th43 {n p q r : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) (hr : isBag n r)
    (hpq : bagLt p q) (hqr : bagLe q r) : bagLt p r := by
  rcases hqr with h | rfl
  · exact th41 hn hp hq hr hpq h
  · exact hpq

/-- `PRE_POLY:44` — `p <=' q ∧ q < r → p < r`. -/
theorem th44 {n p q r : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) (hr : isBag n r)
    (hpq : bagLe p q) (hqr : bagLt q r) : bagLt p r := by
  rcases hpq with h | rfl
  · exact th41 hn hp hq hr h hqr
  · exact hqr

/-- `PRE_POLY:45` — totality (linearity) of `bagLe` on bags of an ordinal `n`. -/
theorem th45 {n p q : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hp : isBag n p) (hq : isBag n q) : bagLe p q ∨ bagLe q p := by
  by_cases heq : p = q
  · exact Or.inl (Or.inr heq)
  · have hex : ∃ k, ORDINAL1.isOrdinal k ∧ FUNCT_1.apply p k ≠ FUNCT_1.apply q k := by
      exact Classical.byContradiction fun hne => heq (FUNCT_1.th2 hp.1.1 hq.1.1 (hp.1.2.trans hq.1.2.symm) fun x hx =>
        Classical.byContradiction fun hneq => hne ⟨x, ORDINAL1.th13 hn (hp.1.2 ▸ hx), hneq⟩)
    obtain ⟨k, hk, hkneq, hmin⟩ := ORDINAL1.sch_OrdinalMin (fun x => FUNCT_1.apply p x ≠ FUNCT_1.apply q x) hex
    have hagree : ∀ l, ORDINAL1.isOrdinal l → l ∈ k → FUNCT_1.apply p l = FUNCT_1.apply q l := fun l hl hlk =>
      Classical.byContradiction fun hneq => by
        have hksub : k ⊆ l := hmin l hl hneq
        exact ORDINAL1.th5 hlk hksub
    rcases XXREAL_0.le_connected (natE (bag_apply_isNat hp k)) (natE (bag_apply_isNat hq k)) with hle | hge
    · exact Or.inl (Or.inl ⟨k, hk, ⟨hle, hkneq⟩, hagree⟩)
    · exact Or.inr (Or.inl ⟨k, hk, ⟨hge, fun h => hkneq h.symm⟩, fun l hl hlk => (hagree l hl hlk).symm⟩)

/-- `PRE_POLY:def 11` — `d divides b ↔ ∀ k, d.k ≤ b.k`. -/
def bagDivides (d b : TarskiSet.{u}) : Prop :=
  ∀ k, FUNCT_1.apply d k ≤ᵉ FUNCT_1.apply b k

theorem def11 (d b : TarskiSet.{u}) :
    bagDivides d b ↔ ∀ k, FUNCT_1.apply d k ≤ᵉ FUNCT_1.apply b k := Iff.rfl

theorem bagDivides_refl {X b : TarskiSet.{u}} (hb : isBag X b) : bagDivides b b :=
  fun k => XXREAL_0.le_refl (natE (bag_apply_isNat hb k))

/-- `PRE_POLY:46` — `(∀ k ∈ n, d.k ≤ b.k) → d divides b`. -/
theorem th46 {n d b : TarskiSet.{u}} (hd : isBag n d) (hb : isBag n b)
    (h : ∀ k, k ∈ n → FUNCT_1.apply d k ≤ᵉ FUNCT_1.apply b k) : bagDivides d b := by
  intro k
  by_cases hk : k ∈ n
  · exact h k hk
  · rw [apply_outside_dom (hd.1.2 ▸ hk), apply_outside_dom (hb.1.2 ▸ hk)]
    exact XXREAL_0.le_refl (natE zero_isNat)

/-- `PRE_POLY:47` — `b1 divides b2 → (b2 -' b1) + b1 = b2`. -/
theorem th47 {n b1 b2 : TarskiSet.{u}} (hb1 : isBag n b1) (hb2 : isBag n b2)
    (hdiv : bagDivides b1 b2) : VALUED_1.fadd (bagSub n b2 b1) b1 = b2 := by
  have hsub := reg_bag_sub_isBag hb2 hb1
  refine (th33 hb2.1 hsub.1 hb1.1 fun x hx => ?_).symm
  rw [(def6 hb2.1 hb1.1).2 x,
      XREAL_1.th233 (natR (bag_apply_isNat hb2 x)) (natR (bag_apply_isNat hb1 x)) (hdiv x)]
  exact XCMPLX_1.th27 (natC (bag_apply_isNat hb2 x)) (natC (bag_apply_isNat hb1 x))

/-- `PRE_POLY:48` — `(b2 + b1) -' b1 = b2`. -/
theorem th48 {X b1 b2 : TarskiSet.{u}} (hb1 : isBag X b1) (hb2 : isBag X b2) :
    bagSub X (VALUED_1.fadd b2 b1) b1 = b2 := by
  have hadd := reg_bag_add_isBag hb2 hb1
  have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb1.2.1 y hy)))
  have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb2.2.1 y hy)))
  refine (th34 hb2.1 hadd.1 hb1.1 fun x hx => ?_).symm
  rw [(def5 hb2.1 hb1.1 hc2 hc1).2 x]
  have h1 := bag_apply_isNat hb1 x
  have h2 := bag_apply_isNat hb2 x
  have hge : FUNCT_1.apply b1 x ≤ᵉ (FUNCT_1.apply b2 x +ᶜ FUNCT_1.apply b1 x) := by
    rw [XCMPLX_0.add_comm (natC h2) (natC h1)]; exact NAT_1.th11 h1 h2
  rw [XREAL_1.th233 (natR (NAT_1.add_isNatural h2 h1)) (natR h1) hge]
  exact XCMPLX_1.th26 (natC h2) (natC h1)

/-- `PRE_POLY:49` — `d divides b → d <=' b`. -/
theorem th49 {n d b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hd : isBag n d) (hb : isBag n b) (hdiv : bagDivides d b) : bagLe d b := by
  rcases th45 hn hd hb with hle | hge
  · exact hle
  · rcases hge with ⟨k, hk, hlt, _⟩ | heq
    · exact absurd (XXREAL_0.th1 (natE (bag_apply_isNat hd k)) (natE (bag_apply_isNat hb k)) (hdiv k) hlt.1) (fun h => hlt.2 h.symm)
    · exact Or.inr heq.symm

/-- `PRE_POLY:50` — `b = b1 + b2 → b1 divides b`. -/
theorem th50 {n b b1 b2 : TarskiSet.{u}} (_hb : isBag n b) (hb1 : isBag n b1) (hb2 : isBag n b2)
    (heq : b = VALUED_1.fadd b1 b2) : bagDivides b1 b := by
  have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb1.2.1 y hy)))
  have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb2.2.1 y hy)))
  intro k
  rw [heq, (def5 hb1.1 hb2.1 hc1 hc2).2 k]
  exact NAT_1.th11 (bag_apply_isNat hb1 k) (bag_apply_isNat hb2 k)

/-- `PRE_POLY:def 12` — `Bags X = { x ∈ Funcs(X, NAT) | x is bag of X }`. -/
noncomputable def Bags (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FUNCT_2.Funcs X NUMBERS.NAT) (fun x => isBag X x))

theorem def12 (X x : TarskiSet.{u}) : x ∈ Bags X ↔ isBag X x := by
  unfold Bags
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (FUNCT_2.Funcs X NUMBERS.NAT) (fun x => isBag X x)) x]
  refine ⟨fun h => h.2, fun hb => ⟨?_, hb⟩⟩
  exact (FUNCT_2.def2 X NUMBERS.NAT x).mpr ⟨x, hb.1.1, rfl, hb.1.2, hb.2.1⟩

/-- `PRE_POLY:51` — `Bags ∅ = {∅}`. -/
theorem th51 : Bags (∅ : TarskiSet.{u}) = TARSKI.singleton ∅ := by
  apply TARSKI.th1; intro x
  rw [def12, TARSKI.def1]
  constructor
  · intro hb
    apply TARSKI.th1; intro z; refine ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
    obtain ⟨a, b, rfl⟩ := hb.1.1.1 z hz
    have ha := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    rw [hb.1.2] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim
  · rintro rfl
    refine ⟨⟨FUNCT_1.empty_isFunction, RELAT_1.th38.1⟩, fun _ hy => ((XBOOLE_0.empty_iff _).mp (by rw [← RELAT_1.th38.2]; exact hy)).elim, ?_⟩
    exact FINSET_1.subset_isFinite (fun z hz => RELAT_1.th38.1 ▸ th37 ∅ z hz) FINSET_1.empty_isFinite

/-- Registration: `Bags X` is nonempty. -/
theorem reg_Bags_nonempty (X : TarskiSet.{u}) : Bags X ≠ ∅ := fun h0 =>
  (XBOOLE_0.empty_iff _).mp (h0 ▸ (def12 X (FUNCOP_1.mapsTo X ∅)).mpr (th40 X))

/-- Registration: every subset of `Bags X` is functional (every element is a function). -/
theorem reg_Bags_subset_functional {X B : TarskiSet.{u}} (hB : B ⊆ Bags X) :
    ∀ x, x ∈ B → FUNCT_1.isFunction x := fun x hx => ((def12 X x).mp (hB x hx)).1.1

/-- Registration: every element of a nonempty subset `B ⊆ Bags X` is a `bag of X`. -/
theorem reg_Bags_element_isBag {X B x : TarskiSet.{u}} (hB : B ⊆ Bags X) (hx : x ∈ B) :
    isBag X x := (def12 X x).mp (hB x hx)

/-- `PRE_POLY:def 13` — `EmptyBag X = X --> 0`. -/
noncomputable def EmptyBag (X : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo X ∅

theorem EmptyBag_mem (X : TarskiSet.{u}) : EmptyBag X ∈ Bags X :=
  (def12 X _).mpr (th40 X)

theorem EmptyBag_isBag (X : TarskiSet.{u}) : isBag X (EmptyBag X) := th40 X

/-- `PRE_POLY:52` — `(EmptyBag X).x = 0`. -/
theorem th52 (X x : TarskiSet.{u}) : FUNCT_1.apply (EmptyBag X) x = ∅ := by
  unfold EmptyBag
  by_cases hx : x ∈ X
  · exact FUNCOP_1.th7 hx
  · exact apply_outside_dom (by rw [FUNCOP_1.mapsTo_dom]; exact hx)

/-- `PRE_POLY:53` — `b + EmptyBag X = b`. -/
theorem th53 {X b : TarskiSet.{u}} (hb : isBag X b) :
    VALUED_1.fadd b (EmptyBag X) = b := by
  refine (th33 hb.1 hb.1 (EmptyBag_isBag X).1 fun x _ => ?_).symm
  rw [th52 X x, XCMPLX_0.add_comm (natC (bag_apply_isNat hb x)) (natC zero_isNat),
      zero_add_c (natC (bag_apply_isNat hb x))]

/-- `PRE_POLY:54` — `b -' EmptyBag X = b`. -/
theorem th54 {X b : TarskiSet.{u}} (hb : isBag X b) :
    bagSub X b (EmptyBag X) = b := by
  refine (th34 hb.1 hb.1 (EmptyBag_isBag X).1 fun x _ => ?_).symm
  rw [th52 X x, XREAL_1.th233 (natR (bag_apply_isNat hb x)) (natR zero_isNat) (NAT_1.th2 (bag_apply_isNat hb x))]
  have h := bag_apply_isNat hb x
  have h0 : (FUNCT_1.apply b x +ᶜ (∅ : TarskiSet.{u})) -ᶜ (∅ : TarskiSet.{u}) = FUNCT_1.apply b x := (XCMPLX_1.th26 (natC h) (natC zero_isNat)).symm
  rw [XCMPLX_0.add_comm (natC h) (natC zero_isNat), zero_add_c (natC h)] at h0
  exact h0.symm

/-- `PRE_POLY:55` — `EmptyBag X -' b = EmptyBag X`. -/
theorem th55 {X b : TarskiSet.{u}} (hb : isBag X b) :
    bagSub X (EmptyBag X) b = EmptyBag X := by
  refine (th34 (EmptyBag_isBag X).1 (EmptyBag_isBag X).1 hb.1 fun x _ => ?_).symm
  rw [th52 X x, real_sub_trunc_eq_zero (natR zero_isNat) (natR (bag_apply_isNat hb x)) (NAT_1.th2 (bag_apply_isNat hb x))]

/-- `PRE_POLY:56` — `b -' b = EmptyBag X`. -/
theorem th56 {X b : TarskiSet.{u}} (hb : isBag X b) :
    bagSub X b b = EmptyBag X := by
  refine (th34 (EmptyBag_isBag X).1 hb.1 hb.1 fun x _ => ?_).symm
  rw [th52 X x, XREAL_1.th232 (natR (bag_apply_isNat hb x))]

/-- `PRE_POLY:57` — `b1 divides b2 ∧ b2 -' b1 = EmptyBag n → b2 = b1`. -/
theorem th57 {n b1 b2 : TarskiSet.{u}} (hb1 : isBag n b1) (hb2 : isBag n b2)
    (hdiv : bagDivides b1 b2) (hsub : bagSub n b2 b1 = EmptyBag n) : b2 = b1 := by
  have h1 := th47 hb1 hb2 hdiv
  rw [hsub] at h1
  have h2 : VALUED_1.fadd (EmptyBag n) b1 = b1 := by
    refine (th33 hb1.1 (EmptyBag_isBag n).1 hb1.1 fun x _ => ?_).symm
    rw [th52 n x, zero_add_c (natC (bag_apply_isNat hb1 x))]
  exact h1.symm.trans h2

/-- `PRE_POLY:58` — `b divides EmptyBag n → EmptyBag n = b`. -/
theorem th58 {n b : TarskiSet.{u}} (hb : isBag n b) (hdiv : bagDivides b (EmptyBag n)) :
    EmptyBag n = b :=
  th57 hb (EmptyBag_isBag n) hdiv (th55 hb)

/-- `PRE_POLY:59` — `EmptyBag n divides b`. -/
theorem th59 {n b : TarskiSet.{u}} (hb : isBag n b) : bagDivides (EmptyBag n) b := fun k => by
  rw [th52 n k]; exact NAT_1.th2 (bag_apply_isNat hb k)

/-- `PRE_POLY:60` — `EmptyBag n <=' b`. -/
theorem th60 {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    bagLe (EmptyBag n) b :=
  th49 hn (EmptyBag_isBag n) hb (th59 hb)

/-- `PRE_POLY:def 14` — `BagOrder n`, the linear order on `Bags n` induced by `bagLe`. -/
noncomputable def BagOrder (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product (Bags n) (Bags n))
    (fun z => bagLe (XTUPLE_0.fst z) (XTUPLE_0.snd z)))

theorem def14_pair {n p q : TarskiSet.{u}} (hp : isBag n p) (hq : isBag n q) :
    TARSKI.pair p q ∈ BagOrder n ↔ bagLe p q := by
  unfold BagOrder
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product (Bags n) (Bags n))
    (fun z => bagLe (XTUPLE_0.fst z) (XTUPLE_0.snd z))) (TARSKI.pair p q),
    XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ZFMISC_1.th87]
  exact ⟨fun h => h.2, fun h => ⟨⟨(def12 n p).mpr hp, (def12 n q).mpr hq⟩, h⟩⟩

/-- `BagOrder n` is an `Order of Bags n` and a linear order (Registration). -/
theorem BagOrder_isOrder {n : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) :
    ORDERS_1.isOrderOf (BagOrder n) (Bags n) ∧ ORDERS_1.isLinearOrder (BagOrder n) := by
  have hRel : RELSET_1.isRelationOf (BagOrder n) (Bags n) (Bags n) := fun z hz =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product (Bags n) (Bags n))
      (fun z => bagLe (XTUPLE_0.fst z) (XTUPLE_0.snd z))) z).mp hz).1
  have hRefl : RELAT_2.isReflexiveIn (BagOrder n) (Bags n) := fun p hp =>
    (def14_pair ((def12 n p).mp hp) ((def12 n p).mp hp)).mpr (bagLe_refl p)
  have hAnti : RELAT_2.isAntisymmetricIn (BagOrder n) (Bags n) := fun p q hp hq hpq hqp => by
    have hp' := (def12 n p).mp hp; have hq' := (def12 n q).mp hq
    rcases (def14_pair hp' hq').mp hpq with hlt1 | heq
    · rcases (def14_pair hq' hp').mp hqp with hlt2 | heq
      · exact (bagLt_asymm hn hp' hq' hlt1 hlt2).elim
      · exact heq.symm
    · exact heq
  have hTrans : RELAT_2.isTransitiveIn (BagOrder n) (Bags n) := fun p q r hp hq hr hpq hqr => by
    have hp' := (def12 n p).mp hp; have hq' := (def12 n q).mp hq; have hr' := (def12 n r).mp hr
    exact (def14_pair hp' hr').mpr (th42 hn hp' hq' hr' ((def14_pair hp' hq').mp hpq) ((def14_pair hq' hr').mp hqr))
  have hConn : RELAT_2.isConnectedIn (BagOrder n) (Bags n) := fun p q hp hq _ => by
    have hp' := (def12 n p).mp hp; have hq' := (def12 n q).mp hq
    rcases th45 hn hp' hq' with h1 | h2
    · exact Or.inl ((def14_pair hp' hq').mpr h1)
    · exact Or.inr ((def14_pair hq' hp').mpr h2)
  have hFld : RELAT_1.field (BagOrder n) = Bags n := by
    apply TARSKI.th1; intro x; constructor
    · intro hx
      rcases (XBOOLE_0.def3 _ _ _).mp hx with hd | hr
      · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp hd; exact (ZFMISC_1.th87.mp (hRel _ hy)).1
      · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ x).mp hr; exact (ZFMISC_1.th87.mp (hRel _ hy)).2
    · intro hx
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((RELAT_1.dom_iff _ x).mpr ⟨x, hRefl x hx⟩))
  have hDom : RELAT_1.dom (BagOrder n) = Bags n := by
    apply TARSKI.th1; intro x; constructor
    · intro hx; obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp hx; exact (ZFMISC_1.th87.mp (hRel _ hy)).1
    · intro hx; exact (RELAT_1.dom_iff _ x).mpr ⟨x, hRefl x hx⟩
  refine ⟨⟨hRel, hDom, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [RELAT_2.def9, hFld]; exact hRefl
  · rw [RELAT_2.def12, hFld]; exact hAnti
  · rw [RELAT_2.def16, hFld]; exact hTrans
  · rw [RELAT_2.def9, hFld]; exact hRefl
  · rw [RELAT_2.def16, hFld]; exact hTrans
  · rw [RELAT_2.def12, hFld]; exact hAnti
  · rw [RELAT_2.def14, hFld]; exact hConn

/-! ## Section 5: `NatMinor`, `divisors`, `decomp`, associativity permutation, and final registrations (`Def15`–`Def17`, `Th61`–`Th75`) -/

/-- `PRE_POLY:def 15` — `NatMinor f = { g ∈ Funcs(X, NAT) | ∀ x ∈ X, g.x ≤ f.x }`. -/
noncomputable def NatMinor (X f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FUNCT_2.Funcs X NUMBERS.NAT)
    (fun g => ∀ x, x ∈ X → FUNCT_1.apply g x ≤ᵉ FUNCT_1.apply f x))

theorem def15_mem (X f g : TarskiSet.{u}) :
    g ∈ NatMinor X f ↔ g ∈ FUNCT_2.Funcs X NUMBERS.NAT ∧ ∀ x, x ∈ X → FUNCT_1.apply g x ≤ᵉ FUNCT_1.apply f x := by
  unfold NatMinor
  exact Classical.choose_spec (XBOOLE_0.sch_separation (FUNCT_2.Funcs X NUMBERS.NAT)
    (fun g => ∀ x, x ∈ X → FUNCT_1.apply g x ≤ᵉ FUNCT_1.apply f x)) g

theorem def15 {X f g : TarskiSet.{u}}
    (hg : PBOOLE.isManySortedSet X g) (hgnat : VALUED_0.isNaturalValued g) :
    g ∈ NatMinor X f ↔ ∀ x, x ∈ X → FUNCT_1.apply g x ≤ᵉ FUNCT_1.apply f x := by
  rw [def15_mem]
  exact ⟨fun h => h.2, fun h => ⟨(FUNCT_2.def2 X NUMBERS.NAT g).mpr ⟨g, hg.1, rfl, hg.2, hgnat⟩, h⟩⟩

/-- Helper: `NAT ≠ ∅`. -/
theorem nat_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := fun h0 =>
  (XBOOLE_0.empty_iff _).mp (by rw [← h0]; exact (ORDINAL1.def12 _).mp zero_isNat)

/-- Helper: `Function of X, NAT` is a natural-valued `ManySortedSet of X`. -/
private theorem funOfNat_mss {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT) :
    PBOOLE.isManySortedSet X f ∧ VALUED_0.isNaturalValued f := by
  have hdom : RELAT_1.dom f = X := ((FUNCT_2.def1 f X NUMBERS.NAT).mp hf.2).1 nat_ne_empty
  have hrng : RELAT_1.rng f ⊆ NUMBERS.NAT := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.def2 (f := f)).1 hx))).2
  exact ⟨⟨hf.1.1, hdom⟩, hrng⟩

/-- `PRE_POLY:61` — `f ∈ NatMinor f`. -/
theorem th61 {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT) :
    f ∈ NatMinor X f := by
  have ⟨hmss, hnat⟩ := funOfNat_mss hf
  refine (def15 hmss hnat).mpr fun x hx => ?_
  have hfx : isNatural (FUNCT_1.apply f x) :=
    (ORDINAL1.def12 _).mpr (hnat _ ((FUNCT_1.def3 hmss.1.2).mpr ⟨x, hmss.2.symm ▸ hx, rfl⟩))
  exact XXREAL_0.le_refl (natE hfx)

/-- Registration: `NatMinor f` is nonempty and functional, and every element is natural-valued. -/
theorem reg_NatMinor_props {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT) :
    NatMinor X f ≠ ∅ ∧
    (∀ g, g ∈ NatMinor X f → FUNCT_1.isFunction g ∧ VALUED_0.isNaturalValued g ∧ PBOOLE.isManySortedSet X g) := by
  refine ⟨fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ th61 hf), fun g hg => ?_⟩
  obtain ⟨g', hgf, rfl, hgdom, hgrng⟩ := (FUNCT_2.def2 X NUMBERS.NAT g).mp ((def15_mem X f g).mp hg).1
  exact ⟨hgf, hgrng, hgf, hgdom⟩

/-- `PRE_POLY:62` — for finite-support `f : Function of X, NAT`, `NatMinor f ⊆ Bags X`. -/
theorem th62 {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT)
    (hfs : isFiniteSupport f) : NatMinor X f ⊆ Bags X := by
  intro g hg
  have ⟨hgfun, hgnat, hgmss⟩ := (reg_NatMinor_props hf).2 g hg
  have hle := ((def15_mem X f g).mp hg).2
  refine (def12 X g).mpr ⟨hgmss, hgnat, ?_⟩
  have hsub : support g ⊆ support f := fun x hx => by
    have hgxNe := (def7 g x).mp hx
    have hxX : x ∈ X := hgmss.2 ▸ th37 g x hx
    have hgxN : isNatural (FUNCT_1.apply g x) :=
      (ORDINAL1.def12 _).mpr (hgnat _ ((FUNCT_1.def3 hgfun.2).mpr ⟨x, hgmss.2.symm ▸ hxX, rfl⟩))
    refine (def7 f x).mpr fun hfx0 => hgxNe ?_
    have h0 := hle x hxX; rw [hfx0] at h0
    exact XXREAL_0.th1 (natE hgxN) (natE zero_isNat) h0 (NAT_1.th2 hgxN)
  exact FINSET_1.subset_isFinite hsub hfs

/-- Redefinition: `support f ∈ Fin X` for finite-support `f : Function of X, NAT`. -/
theorem redef_support_mem_Fin {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT)
    (hfs : isFiniteSupport f) : support f ∈ FINSUB_1.Fin X := by
  have ⟨hmss, _⟩ := funOfNat_mss hf
  exact (FINSUB_1.def5 X (support f)).mpr ⟨hmss.2 ▸ th37 f, hfs⟩

/-- Helper: `multnat` is commutative, associative, and has unity `1`. -/
private theorem nat_not_isEmpty : ¬ XBOOLE_0.isEmpty (NUMBERS.NAT : TarskiSet.{u}) :=
  fun h => h ⟨∅, (ORDINAL1.def12 _).mp zero_isNat⟩

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one *ᶜ a = a := by
  have h1c : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := natC one_isNat
  rw [XCMPLX_0.mul_comm h1c ha]
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := natR zero_isNat
  have h1r : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := natR one_isNat
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs h1r h0r,
      ARYTM_0.th19 hr h1r rfl,
      ARYTM_0.th12 hs h0r rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr h0r rfl,
      ARYTM_0.th12 hr h0r rfl,
      ARYTM_0.th19 hs h1r rfl,
      ARYTM_0.add_comm h0r hs, ARYTM_0.th11 hs h0r rfl]

private theorem multnat_props :
    BINOP_1.isCommutative (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT ∧
    BINOP_1.isAssociative (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT ∧
    SETWISEO.isHavingAUnity (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT ∧
    SETWISEO.unity (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT = FUNCT_3.one := by
  have hcomm : BINOP_1.isCommutative (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT := fun a b ha hb => by
    have haN : isNatural a := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty ha)
    have hbN : isNatural b := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty hb)
    rw [BINOP_2.def24 haN hbN, BINOP_2.def24 hbN haN, XCMPLX_0.mul_comm (natC haN) (natC hbN)]
  have hassoc : BINOP_1.isAssociative (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT := fun a b c ha hb hc => by
    have haN : isNatural a := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty ha)
    have hbN : isNatural b := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty hb)
    have hcN : isNatural c := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty hc)
    rw [BINOP_2.def24 haN hbN, BINOP_2.def24 (NAT_1.mul_isNatural haN hbN) hcN,
        BINOP_2.def24 hbN hcN, BINOP_2.def24 haN (NAT_1.mul_isNatural hbN hcN),
        XCMPLX_1.th4 (natC haN) (natC hbN) (natC hcN)]
  have h1mem : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp one_isNat
  have h1el : SUBSET_1.isElement (FUNCT_3.one : TarskiSet.{u}) NUMBERS.NAT := SUBSET_1.isElement_of h1mem
  have h1unity : BINOP_1.is_a_unity_wrt FUNCT_3.one BINOP_2.multnat NUMBERS.NAT := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have haN : isNatural a := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty ha)
      rw [BINOP_2.def24 one_isNat haN, one_mul_c (natC haN)]
    · have haN : isNatural a := (ORDINAL1.def12 _).mpr (SUBSET_1.isElement_mem nat_not_isEmpty ha)
      rw [BINOP_2.def24 haN one_isNat, XCMPLX_0.mul_comm (natC haN) (natC one_isNat), one_mul_c (natC haN)]
  have hhu : SETWISEO.isHavingAUnity (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT := ⟨FUNCT_3.one, h1el, h1unity⟩
  have hueq : SETWISEO.unity (BINOP_2.multnat : TarskiSet.{u}) NUMBERS.NAT = FUNCT_3.one := by
    have hspec := SETWISEO.unity_spec hhu
    have humem := SETWISEO.unity_isElement hhu
    exact (h1unity.1 _ humem).symm.trans (hspec.2 _ h1el)
  exact ⟨hcomm, hassoc, hhu, hueq⟩

/-- Helper: `addnat[:](f, 1)` is a `Function of X, NAT` with value `f.x + 1`. -/
private theorem addnat_right_one_props {X f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT) :
    FUNCT_2.isFunctionOf (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT ∧
    ∀ x, x ∈ X → FUNCT_1.apply (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) x =
      FUNCT_1.apply f x +ᶜ FUNCT_3.one := by
  have ⟨hmss, hnat⟩ := funOfNat_mss hf
  have h1mem : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp one_isNat
  have haddBin := BINOP_2.addnat_isBinOp
  have haddDom : RELAT_1.dom BINOP_2.addnat = ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
    ((FUNCT_2.def1 _ _ _).mp haddBin.2).1 nat_ne_empty
  have hMdom : RELAT_1.dom (FUNCOP_1.mapsTo (RELAT_1.dom f) FUNCT_3.one) = X := by
    rw [FUNCOP_1.mapsTo_dom, hmss.2]
  have hfun : FUNCT_1.isFunction (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) := by
    rw [FUNCOP_1.def4]
    exact FUNCOP_1.applied_isFunction haddBin.1.1 hmss.1 (FUNCOP_1.mapsTo_isFunction _ _)
  have hdom : RELAT_1.dom (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) = X := by
    rw [FUNCOP_1.def4, FUNCOP_1.applied]
    have hcdom : RELAT_1.dom (FUNCT_3.complex f (FUNCOP_1.mapsTo (RELAT_1.dom f) FUNCT_3.one)) = X := by
      rw [FUNCT_3.complex_dom, hmss.2, FUNCOP_1.mapsTo_dom, inter_self]
    rw [RELAT_1.th27 ?_, hcdom]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_3.complex_isFunction f _).2).mp hy
    have hxX : x ∈ X := hcdom ▸ hx
    rw [FUNCT_3.def7 hx, haddDom, ZFMISC_1.th87, FUNCOP_1.th7 (hmss.2.symm ▸ hxX)]
    exact ⟨hnat _ ((FUNCT_1.def3 hmss.1.2).mpr ⟨x, hmss.2.symm ▸ hxX, rfl⟩), h1mem⟩
  have happ : ∀ x, x ∈ X → FUNCT_1.apply (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) x =
      FUNCT_1.apply f x +ᶜ FUNCT_3.one := fun x hx => by
    have hxd : x ∈ RELAT_1.dom (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) := hdom.symm ▸ hx
    rw [FUNCOP_1.th27 haddBin.1.1 hmss.1 hxd]
    have hfxN : isNatural (FUNCT_1.apply f x) :=
      (ORDINAL1.def12 _).mpr (hnat _ ((FUNCT_1.def3 hmss.1.2).mpr ⟨x, hmss.2.symm ▸ hx, rfl⟩))
    exact BINOP_2.def23 hfxN one_isNat
  refine ⟨⟨⟨hfun, fun z hz => ?_⟩,
    (FUNCT_2.def1 _ X NUMBERS.NAT).mpr ⟨fun _ => hdom, fun h0 => (nat_ne_empty h0).elim⟩⟩, happ⟩
  obtain ⟨a, b, rfl⟩ := hfun.1 z hz
  have ha : a ∈ X := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  have hb : b = FUNCT_1.apply f a +ᶜ FUNCT_3.one := by
    have heq := (FUNCT_1.th1 hfun.2).mp hz
    rw [heq.2, happ a ha]
  have hfaN : isNatural (FUNCT_1.apply f a) :=
    (ORDINAL1.def12 _).mpr (hnat _ ((FUNCT_1.def3 hmss.1.2).mpr ⟨a, hmss.2.symm ▸ ha, rfl⟩))
  exact ZFMISC_1.th87.mpr ⟨ha, hb ▸ (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hfaN one_isNat)⟩

/-- Helper: `{ m ∈ NAT | m ≤ k }` has cardinality `k + 1`. -/
private theorem card_le_nat {k : TarskiSet.{u}} (hk : isNatural k) :
    CARD_1.card (Classical.choose (XBOOLE_0.sch_separation NUMBERS.NAT (fun m => m ≤ᵉ k))) = k +ᶜ FUNCT_3.one := by
  let S := Classical.choose (XBOOLE_0.sch_separation NUMBERS.NAT (fun m => m ≤ᵉ k))
  have hS : ∀ m, m ∈ S ↔ m ∈ NUMBERS.NAT ∧ m ≤ᵉ k :=
    Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.NAT (fun m => m ≤ᵉ k))
  have heq : TARSKI.are_equipotent S (FINSEQ_1.Seg (k +ᶜ FUNCT_3.one)) := by
    let g := PBOOLE.msLambda S (fun m => m +ᶜ FUNCT_3.one)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro m hm
      have ⟨hmN', hmk⟩ := (hS m).mp hm
      have hmN : isNatural m := (ORDINAL1.def12 _).mpr hmN'
      have hm1N := NAT_1.add_isNatural hmN one_isNat
      refine ⟨m +ᶜ FUNCT_3.one, (FINSEQ_1.th1 hm1N).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [XCMPLX_0.add_comm (natC hmN) (natC one_isNat)]; exact NAT_1.th11 one_isNat hmN
      · exact (XREAL_1.th6 (natR hmN) (natR hk) (natR one_isNat)).mp hmk
      · have hdom : m ∈ RELAT_1.dom g := (msLam_dom S _).symm ▸ hm
        have hval : FUNCT_1.apply g m = m +ᶜ FUNCT_3.one := PBOOLE.msLambda_apply _ hm
        have h := (FUNCT_1.def2 (f := g)).1 hdom; rw [hval] at h; exact h
    · intro j hj
      have hjN : isNatural j := ((FINSEQ_1.def1 _ j).mp hj).1
      have ⟨h1j, hjk1⟩ := (FINSEQ_1.th1 hjN).mp hj
      let m := j -ᶜ FUNCT_3.one
      have hmN : isNatural m := by
        have hge := (XREAL_1.th9 (natR one_isNat) (natR hjN) (natR one_isNat)).mp h1j
        rw [XCMPLX_1.th14 (natC one_isNat)] at hge
        exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hjN) (INT_1.natural_isInteger one_isNat)) hge)
      have hmk : m ≤ᵉ k := by
        have h := (XREAL_1.th9 (natR hjN) (natR (NAT_1.add_isNatural hk one_isNat)) (natR one_isNat)).mp hjk1
        rwa [← XCMPLX_1.th26 (natC hk) (natC one_isNat)] at h
      have hmS : m ∈ S := (hS m).mpr ⟨(ORDINAL1.def12 _).mp hmN, hmk⟩
      have hm1 : m +ᶜ FUNCT_3.one = j := (XCMPLX_1.th27 (natC hjN) (natC one_isNat)).symm
      refine ⟨m, hmS, ?_⟩
      have hdom : m ∈ RELAT_1.dom g := (msLam_dom S _).symm ▸ hmS
      have hval : FUNCT_1.apply g m = j := (PBOOLE.msLambda_apply _ hmS).trans hm1
      have h := (FUNCT_1.def2 (f := g)).1 hdom; rw [hval] at h; exact h
    · intro m1 j1 m2 j2 h1 h2
      have hgf := msLam_fun S (fun m => m +ᶜ FUNCT_3.one)
      have ⟨hm1, hj1⟩ := (FUNCT_1.th1 hgf.2).mp h1
      have ⟨hm2, hj2⟩ := (FUNCT_1.th1 hgf.2).mp h2
      have hm1S : m1 ∈ S := msLam_dom S _ ▸ hm1
      have hm2S : m2 ∈ S := msLam_dom S _ ▸ hm2
      rw [PBOOLE.msLambda_apply _ hm1S] at hj1; rw [PBOOLE.msLambda_apply _ hm2S] at hj2
      refine ⟨fun h => by subst h; exact hj1.trans hj2.symm, fun h => ?_⟩
      have heq1 : m1 +ᶜ FUNCT_3.one = m2 +ᶜ FUNCT_3.one := hj1.symm.trans (h.trans hj2)
      have hm1N : isNatural m1 := (ORDINAL1.def12 _).mpr ((hS m1).mp hm1S).1
      have hm2N : isNatural m2 := (ORDINAL1.def12 _).mpr ((hS m2).mp hm2S).1
      have h1' := congrArg (fun t => t -ᶜ FUNCT_3.one) heq1
      rwa [← XCMPLX_1.th26 (natC hm1N) (natC one_isNat), ← XCMPLX_1.th26 (natC hm2N) (natC one_isNat)] at h1'
  rw [(CARD_1.th5 S (FINSEQ_1.Seg (k +ᶜ FUNCT_3.one))).mp heq, FINSEQ_1.th57 (NAT_1.add_isNatural hk one_isNat)]

/-- Helper: finiteness from `card A ∈ NAT`. -/
private theorem finite_of_card_mem_NAT {A : TarskiSet.{u}} (h : CARD_1.card A ∈ NUMBERS.NAT) :
    FINSET_1.isFinite A := by
  have hN : isNatural (CARD_1.card A) := (ORDINAL1.def12 _).mpr h
  have hSegFin : FINSET_1.isFinite (FINSEQ_1.Seg (CARD_1.card A)) := by
    have hInd : ∀ k, isNatural k → FINSET_1.isFinite (FINSEQ_1.Seg k) := by
      refine NAT_1.sch_NatInd _ ?_ ?_
      · have h0 : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := by
          apply TARSKI.th1; intro z; rw [FINSEQ_1.def1]
          refine ⟨fun ⟨hzN, h1z, hz0⟩ => ?_, fun h => ((XBOOLE_0.empty_iff _).mp h).elim⟩
          have hzNat : isNatural z := (ORDINAL1.def12 _).mpr hzN
          exact (one_ne_zero (XXREAL_0.th1 (natE one_isNat) (natE zero_isNat)
            (XXREAL_0.th2 (natE one_isNat) (natE hzNat) (natE zero_isNat) h1z hz0) (NAT_1.th2 one_isNat))).elim
        rw [h0]; exact FINSET_1.empty_isFinite
      · intro k hk ih
        rw [← FINSEQ_1.th9 hk]; exact FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite _)
    exact hInd _ hN
  have heq : TARSKI.are_equipotent (FINSEQ_1.Seg (CARD_1.card A)) A :=
    (CARD_1.th5 _ _).mpr (FINSEQ_1.th57 hN)
  exact CARD_1.th38 heq hSegFin

/-- Helper: `setwiseFold` depends only on values on `B`. -/
private theorem setwiseFold_congr {F X Y B1 B2 f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (h1 : B1 ∈ FINSUB_1.Fin X) (h2 : B2 ∈ FINSUB_1.Fin X) (heq : B1 = B2) :
    SETWISEO.setwiseFold F B1 f X Y hY h1 = SETWISEO.setwiseFold F B2 f X Y hY h2 := by
  subst heq; rfl

private theorem setwiseFold_agree {X Y F B f1 f2 : TarskiSet.{u}}
    (hX : X ≠ ∅) (hY : Y ≠ ∅) (hB : B ∈ FINSUB_1.Fin X)
    (hF : BINOP_1.isBinOp F Y) (hf1 : FUNCT_2.isFunctionOf f1 X Y) (hf2 : FUNCT_2.isFunctionOf f2 X Y)
    (hcomm : BINOP_1.isCommutative F Y) (hassoc : BINOP_1.isAssociative F Y)
    (hhu : SETWISEO.isHavingAUnity F Y)
    (hagree : ∀ z, z ∈ B → FUNCT_1.apply f1 z = FUNCT_1.apply f2 z) :
    SETWISEO.setwiseFold F B f1 X Y hY hB = SETWISEO.setwiseFold F B f2 X Y hY hB := by
  have hBfin : FINSET_1.isFinite B := ((FINSUB_1.def5 X B).mp hB).2
  refine FINSET_1.sch_Finite (A := B) (fun C => ∀ hC : C ∈ FINSUB_1.Fin X,
      (∀ z, z ∈ C → FUNCT_1.apply f1 z = FUNCT_1.apply f2 z) →
      SETWISEO.setwiseFold F C f1 X Y hY hC = SETWISEO.setwiseFold F C f2 X Y hY hC) hBfin ?_ ?_ hB hagree
  · intro h0 _
    have h1 := SETWISEO.th31 hX hY hF hf1 hcomm hassoc hhu
    have h2 := SETWISEO.th31 hX hY hF hf2 hcomm hassoc hhu
    exact (setwiseFold_congr hY h0 (SETWISEO.empty_mem_Fin X) rfl).trans ((h1.trans h2.symm).trans (setwiseFold_congr hY (SETWISEO.empty_mem_Fin X) h0 rfl))
  · intro x D _ _ ih hDx hAg
    by_cases hxD : x ∈ D
    · have heqD : D ∪ TARSKI.singleton x = D := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
        exact ⟨fun h => h.elim id (fun heq => heq ▸ hxD), fun h => Or.inl h⟩
      have hDmem : D ∈ FINSUB_1.Fin X := heqD ▸ hDx
      rw [setwiseFold_congr hY hDx hDmem heqD, setwiseFold_congr hY hDx hDmem heqD]
      exact ih hDmem (fun z hz => hAg z (heqD.symm ▸ hz))
    · have hDsub : D ⊆ X := fun z hz => ((FINSUB_1.def5 X _).mp hDx).1 z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      have hDfin : FINSET_1.isFinite D := FINSET_1.subset_isFinite (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)) ((FINSUB_1.def5 X _).mp hDx).2
      have hDmem : D ∈ FINSUB_1.Fin X := (FINSUB_1.def5 X D).mpr ⟨hDsub, hDfin⟩
      have hxX : x ∈ X := ((FINSUB_1.def5 X _).mp hDx).1 x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
      have hStep1 := SETWOP_2.th2 hX hY hF hf1 hDmem hxX hcomm hassoc (Or.inr hhu) hxD
      have hStep2 := SETWOP_2.th2 hX hY hF hf2 hDmem hxX hcomm hassoc (Or.inr hhu) hxD
      rw [setwiseFold_congr hY hDx (SETWISEO.union_mem_Fin hDmem (SETWISEO.singleton_mem_Fin_aux hxX)) rfl,
          hStep1, hStep2, ih hDmem (fun z hz => hAg z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))),
          hAg x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))]

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
  apply TARSKI.th1; intro z
  unfold CARD_1.num1 FUNCT_3.one ORDINAL1.succ
  rw [XBOOLE_0.def3]
  exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff _).mp h0).elim) id, Or.inr⟩

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have ⟨hlen, h1⟩ := (FINSEQ_1.th40 hs).mp rfl
  apply TARSKI.th1; intro y; rw [FUNCT_1.def3 hs.1.2, TARSKI.def1]; constructor
  · rintro ⟨k, hk, rfl⟩
    have hkS : k ∈ FINSEQ_1.Seg FUNCT_3.one := by rw [← hlen, FINSEQ_1.def3 hs]; exact hk
    have hkN : isNatural k := ((FINSEQ_1.def1 _ k).mp hkS).1
    have ⟨h1k, hk1⟩ := (FINSEQ_1.th1 hkN).mp hkS
    rw [XXREAL_0.th1 (natE hkN) (natE one_isNat) hk1 h1k, h1]
  · rintro rfl
    refine ⟨FUNCT_3.one, ?_, h1.symm⟩
    rw [← FINSEQ_1.def3 hs, hlen]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (natE one_isNat), XXREAL_0.le_refl (natE one_isNat)⟩

/-- `PRE_POLY:63` — `card (NatMinor f) = multnat $$ (support f, addnat[:](f, 1))`. -/
theorem th63 {X f : TarskiSet.{u}} (hX : X ≠ ∅) (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT)
    (hfs : isFiniteSupport f) :
    CARD_1.card (NatMinor X f) =
      SETWISEO.setwiseFold BINOP_2.multnat (support f)
        (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT nat_ne_empty
        (redef_support_mem_Fin hf hfs) := by
  have ⟨hcomm, hassoc, hhu, hueq⟩ := multnat_props
  refine FINSET_1.sch_Finite (A := support f) (fun B =>
      ∀ f, ∀ hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT, ∀ hfs : isFiniteSupport f, support f = B →
      CARD_1.card (NatMinor X f) =
        SETWISEO.setwiseFold BINOP_2.multnat (support f)
          (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT nat_ne_empty
          (redef_support_mem_Fin hf hfs)) hfs ?_ ?_ f hf hfs rfl
  · intro f hf hfs' hsup0
    have ⟨hmss, _⟩ := funOfNat_mss hf
    have hf0 : f = EmptyBag X := by
      refine FUNCT_1.th2 hmss.1 (EmptyBag_isBag X).1.1 (hmss.2.trans (EmptyBag_isBag X).1.2.symm) fun x hx => ?_
      rw [th52 X x]
      exact Classical.byContradiction fun hne =>
        (XBOOLE_0.empty_iff x).mp (hsup0 ▸ (def7 f x).mpr hne)
    have hNM : NatMinor X f = TARSKI.singleton (EmptyBag X) := by
      apply TARSKI.th1; intro g; rw [TARSKI.def1]; constructor
      · intro hg
        have ⟨hgfun, hgnat, hgmss⟩ := (reg_NatMinor_props hf).2 g hg
        have hle := ((def15_mem X f g).mp hg).2
        refine FUNCT_1.th2 hgfun (EmptyBag_isBag X).1.1 (hgmss.2.trans (EmptyBag_isBag X).1.2.symm) fun x hx => ?_
        have hxX : x ∈ X := hgmss.2 ▸ hx
        rw [th52 X x]
        have hgxN : isNatural (FUNCT_1.apply g x) :=
          (ORDINAL1.def12 _).mpr (hgnat _ ((FUNCT_1.def3 hgfun.2).mpr ⟨x, hx, rfl⟩))
        have h0 := hle x hxX; rw [hf0, th52 X x] at h0
        exact XXREAL_0.th1 (natE hgxN) (natE zero_isNat) h0 (NAT_1.th2 hgxN)
      · rintro rfl; rw [← hf0]; exact th61 hf
    rw [hNM, CARD_1.th30 (EmptyBag X), num1_eq_one]
    have hfold := SETWISEO.th31 hX nat_ne_empty BINOP_2.multnat_isBinOp (addnat_right_one_props hf).1 hcomm hassoc hhu
    rw [hueq] at hfold
    have hsup0' : SETWISEO.emptyFin X = support f := hsup0.symm
    exact hfold.symm.trans (setwiseFold_congr (B1 := SETWISEO.emptyFin X) (B2 := support f) nat_ne_empty (SETWISEO.empty_mem_Fin X) (redef_support_mem_Fin hf hfs') hsup0')
  · intro x C _ hCsub ih f hf hfs' hsupEq
    have hC : FINSET_1.isFinite C := FINSET_1.subset_isFinite hCsub hfs
    by_cases hxC : x ∈ C
    · have heqC : C ∪ TARSKI.singleton x = C := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
        exact ⟨fun h => h.elim id (fun heq => heq ▸ hxC), fun h => Or.inl h⟩
      exact ih f hf hfs' (hsupEq.trans heqC)
    ·
      have ⟨hmss, hnat⟩ := funOfNat_mss hf
      have hxX : x ∈ X := by
        have hxSup : x ∈ support f := hsupEq.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
        exact hmss.2 ▸ th37 f x hxSup
      let f' := FUNCT_7.update f x ∅
      have hf'fun := FUNCT_7.update_isFunction (i := x) (x := ∅) hmss.1
      have hf'dom : RELAT_1.dom f' = X := by
        dsimp only [f']; unfold FUNCT_7.update; rw [ite_eq_left (hmss.2.symm ▸ hxX), (FUNCT_4.def1 _ _).2.1,
          hmss.2, FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
        exact ⟨fun h => h.elim id (fun heq => heq ▸ hxX), fun h => Or.inl h⟩
      have hf'nat : VALUED_0.isNaturalValued f' := reg_update_isNaturalValued hmss.1 hnat zero_isNat
      have hf'of : FUNCT_2.isFunctionOf f' X NUMBERS.NAT :=
        ⟨⟨hf'fun, fun z hz => by
          obtain ⟨a, b, rfl⟩ := hf'fun.1 z hz
          exact ZFMISC_1.th87.mpr ⟨hf'dom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩,
            hf'nat b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩)⟩⟩,
        (FUNCT_2.def1 _ X NUMBERS.NAT).mpr ⟨fun _ => hf'dom, fun h0 => (nat_ne_empty h0).elim⟩⟩
      have hsup' : support f' = C := by
        apply TARSKI.th1; intro z; rw [def7]; constructor
        · intro hne
          by_cases hzx : z = x
          · subst hzx; exact (hne (FUNCT_7.th31 hmss.1 (hmss.2.symm ▸ hxX))).elim
          · rw [FUNCT_7.th32 hmss.1 (fun h => hzx h.symm)] at hne
            have hzSup : z ∈ C ∪ TARSKI.singleton x := hsupEq ▸ (def7 f z).mpr hne
            rcases (XBOOLE_0.def3 _ _ _).mp hzSup with h1 | h2
            · exact h1
            · exact absurd ((TARSKI.def1 _ _).mp h2) hzx
        · intro hzC
          have hzx : z ≠ x := fun heq => hxC (heq ▸ hzC)
          rw [FUNCT_7.th32 hmss.1 (fun h => hzx h.symm)]
          exact (def7 f z).mp (hsupEq.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hzC))
      have hfs_f' : isFiniteSupport f' := by rw [isFiniteSupport, hsup']; exact hC
      let Sx := Classical.choose (XBOOLE_0.sch_separation NUMBERS.NAT (fun m => m ≤ᵉ FUNCT_1.apply f x))
      have hSx : ∀ m, m ∈ Sx ↔ m ∈ NUMBERS.NAT ∧ m ≤ᵉ FUNCT_1.apply f x :=
        Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.NAT (fun m => m ≤ᵉ FUNCT_1.apply f x))
      have hfxN : isNatural (FUNCT_1.apply f x) :=
        (ORDINAL1.def12 _).mpr (hnat _ ((FUNCT_1.def3 hmss.1.2).mpr ⟨x, hmss.2.symm ▸ hxX, rfl⟩))
      have hbij : TARSKI.are_equipotent (NatMinor X f) (ZFMISC_1.product (NatMinor X f') Sx) := by
        let Φ := PBOOLE.msLambda (NatMinor X f) (fun g => TARSKI.pair (FUNCT_7.update g x ∅) (FUNCT_1.apply g x))
        refine ⟨Φ, ?_, ?_, ?_⟩
        · intro g hg
          have ⟨hgfun, hgnat, hgmss⟩ := (reg_NatMinor_props hf).2 g hg
          have hgle := ((def15_mem X f g).mp hg).2
          let g' := FUNCT_7.update g x ∅
          have hg'fun := FUNCT_7.update_isFunction (i := x) (x := ∅) hgfun
          have hg'dom : RELAT_1.dom g' = X := by
            dsimp only [g']; unfold FUNCT_7.update; rw [ite_eq_left (hgmss.2.symm ▸ hxX), (FUNCT_4.def1 _ _).2.1,
              hgmss.2, FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
            apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
            exact ⟨fun h => h.elim id (fun heq => heq ▸ hxX), fun h => Or.inl h⟩
          have hg'mem : g' ∈ NatMinor X f' := by
            refine (def15 ⟨hg'fun, hg'dom⟩ (reg_update_isNaturalValued hgfun hgnat zero_isNat)).mpr fun z hz => ?_
            by_cases hzx : z = x
            · subst hzx
              rw [FUNCT_7.th31 hgfun (hgmss.2.symm ▸ hxX), FUNCT_7.th31 hmss.1 (hmss.2.symm ▸ hxX)]
              exact XXREAL_0.le_refl (natE zero_isNat)
            · rw [FUNCT_7.th32 hgfun (fun h => hzx h.symm), FUNCT_7.th32 hmss.1 (fun h => hzx h.symm)]
              exact hgle z hz
          have hgxMem : FUNCT_1.apply g x ∈ Sx :=
            (hSx _).mpr ⟨hgnat _ ((FUNCT_1.def3 hgfun.2).mpr ⟨x, hgmss.2.symm ▸ hxX, rfl⟩), hgle x hxX⟩
          refine ⟨TARSKI.pair g' (FUNCT_1.apply g x), ZFMISC_1.th87.mpr ⟨hg'mem, hgxMem⟩, ?_⟩
          have hdom : g ∈ RELAT_1.dom Φ := (msLam_dom _ _).symm ▸ hg
          have hval : FUNCT_1.apply Φ g = TARSKI.pair g' (FUNCT_1.apply g x) := PBOOLE.msLambda_apply _ hg
          have h := (FUNCT_1.def2 (f := Φ)).1 hdom; rw [hval] at h; exact h
        · intro p hp
          obtain ⟨g', m, hg', hm, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
          have ⟨hg'fun, hg'nat, hg'mss⟩ := (reg_NatMinor_props hf'of).2 g' hg'
          have hg'le := ((def15_mem X f' g').mp hg').2
          have ⟨hmNat', hmk⟩ := (hSx m).mp hm
          have hmN : isNatural m := (ORDINAL1.def12 _).mpr hmNat'
          let g := FUNCT_7.update g' x m
          have hgfun := FUNCT_7.update_isFunction (i := x) (x := m) hg'fun
          have hgdom : RELAT_1.dom g = X := by
            dsimp only [g]; unfold FUNCT_7.update; rw [ite_eq_left (hg'mss.2.symm ▸ hxX), (FUNCT_4.def1 _ _).2.1,
              hg'mss.2, FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
            apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
            exact ⟨fun h => h.elim id (fun heq => heq ▸ hxX), fun h => Or.inl h⟩
          have hgmem : g ∈ NatMinor X f := by
            refine (def15 ⟨hgfun, hgdom⟩ (reg_update_isNaturalValued hg'fun hg'nat hmN)).mpr fun z hz => ?_
            by_cases hzx : z = x
            · subst hzx; rw [FUNCT_7.th31 hg'fun (hg'mss.2.symm ▸ hxX)]; exact hmk
            · rw [FUNCT_7.th32 hg'fun (fun h => hzx h.symm)]
              have := hg'le z hz; rwa [FUNCT_7.th32 hmss.1 (fun h => hzx h.symm)] at this
          have hgx : FUNCT_1.apply g x = m := FUNCT_7.th31 hg'fun (hg'mss.2.symm ▸ hxX)
          have hgg' : FUNCT_7.update g x ∅ = g' := by
            have hu1 := FUNCT_7.update_isFunction (i := x) (x := ∅) hgfun
            have hu1dom : RELAT_1.dom (FUNCT_7.update g x ∅) = X := by
              unfold FUNCT_7.update; rw [ite_eq_left (hgdom.symm ▸ hxX), (FUNCT_4.def1 _ _).2.1,
                hgdom, FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
              apply TARSKI.th1; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
              exact ⟨fun h => h.elim id (fun heq => heq ▸ hxX), fun h => Or.inl h⟩
            refine FUNCT_1.th2 hu1 hg'fun (hu1dom.trans hg'mss.2.symm) fun z hz => ?_
            by_cases hzx : z = x
            · rw [hzx, FUNCT_7.th31 hgfun (hgdom.symm ▸ hxX)]
              have h0 := hg'le x hxX; rw [FUNCT_7.th31 hmss.1 (hmss.2.symm ▸ hxX)] at h0
              have hg'xN : isNatural (FUNCT_1.apply g' x) :=
                (ORDINAL1.def12 _).mpr (hg'nat _ ((FUNCT_1.def3 hg'fun.2).mpr ⟨x, hg'mss.2.symm ▸ hxX, rfl⟩))
              exact (XXREAL_0.th1 (natE hg'xN) (natE zero_isNat) h0 (NAT_1.th2 hg'xN)).symm
            · rw [FUNCT_7.th32 hgfun (fun h => hzx h.symm), FUNCT_7.th32 hg'fun (fun h => hzx h.symm)]
          refine ⟨g, hgmem, ?_⟩
          have hdom : g ∈ RELAT_1.dom Φ := (msLam_dom _ _).symm ▸ hgmem
          have hval : FUNCT_1.apply Φ g = TARSKI.pair g' m := by
            rw [PBOOLE.msLambda_apply _ hgmem, hgg', hgx]
          have h := (FUNCT_1.def2 (f := Φ)).1 hdom; rw [hval] at h; exact h
        · intro g1 p1 g2 p2 h1 h2
          have hgf := msLam_fun (NatMinor X f) (fun g => TARSKI.pair (FUNCT_7.update g x ∅) (FUNCT_1.apply g x))
          have ⟨hg1, hp1⟩ := (FUNCT_1.th1 hgf.2).mp h1
          have ⟨hg2, hp2⟩ := (FUNCT_1.th1 hgf.2).mp h2
          have hg1M : g1 ∈ NatMinor X f := by rwa [msLam_dom] at hg1
          have hg2M : g2 ∈ NatMinor X f := by rwa [msLam_dom] at hg2
          rw [PBOOLE.msLambda_apply _ hg1M] at hp1; rw [PBOOLE.msLambda_apply _ hg2M] at hp2
          refine ⟨fun h => by subst h; exact hp1.trans hp2.symm, fun h => ?_⟩
          have heqP := hp1.symm.trans (h.trans hp2)
          have ⟨huEq, hxEq⟩ := XTUPLE_0.th1 heqP
          have ⟨hg1fun, _, hg1mss⟩ := (reg_NatMinor_props hf).2 g1 hg1M
          have ⟨hg2fun, _, hg2mss⟩ := (reg_NatMinor_props hf).2 g2 hg2M
          refine FUNCT_1.th2 hg1fun hg2fun (hg1mss.2.trans hg2mss.2.symm) fun z hz => ?_
          by_cases hzx : z = x
          · subst hzx; exact hxEq
          · have h1' := FUNCT_7.th32 (d := ∅) hg1fun (fun h => hzx h.symm)
            have h2' := FUNCT_7.th32 (d := ∅) hg2fun (fun h => hzx h.symm)
            rw [← h1', huEq, h2']
      have hCfin : FINSET_1.isFinite (NatMinor X f') := by
        have hcf := ih f' hf'of hfs_f' hsup'
        have hmem : SETWISEO.setwiseFold BINOP_2.multnat (support f')
            (FUNCOP_1.appliedRight BINOP_2.addnat f' FUNCT_3.one) X NUMBERS.NAT nat_ne_empty
            (redef_support_mem_Fin hf'of hfs_f') ∈ NUMBERS.NAT := by
          by_cases hC0 : support f' = ∅
          · have hC0' : support f' = SETWISEO.emptyFin X := hC0
            rw [setwiseFold_congr (B1 := support f') (B2 := SETWISEO.emptyFin X) nat_ne_empty (redef_support_mem_Fin hf'of hfs_f') (SETWISEO.empty_mem_Fin X) hC0',
                SETWISEO.th31 hX nat_ne_empty BINOP_2.multnat_isBinOp (addnat_right_one_props hf'of).1 hcomm hassoc hhu, hueq]
            exact (ORDINAL1.def12 _).mp one_isNat
          · exact SETWISEO.setwiseFold_mem nat_ne_empty _ hC0 BINOP_2.multnat_isBinOp (addnat_right_one_props hf'of).1
        rw [← hcf] at hmem
        exact finite_of_card_mem_NAT hmem
      have h1N : isNatural (CARD_1.card (NatMinor X f')) := CARD_1.card_finite_mem_omega hCfin
      have h2N : isNatural (FUNCT_1.apply f x +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hfxN one_isNat
      have hSxFin : FINSET_1.isFinite Sx := finite_of_card_mem_NAT (by rw [card_le_nat hfxN]; exact (ORDINAL1.def12 _).mp h2N)
      have hcardEq : CARD_1.card (NatMinor X f) =
          CARD_1.card (NatMinor X f') *ᶜ (FUNCT_1.apply f x +ᶜ FUNCT_3.one) := by
        rw [(CARD_1.th5 _ _).mp hbij, CARD_2.th46 hCfin hSxFin, card_le_nat hfxN]
      rw [hcardEq, ih f' hf'of hfs_f' hsup']
      have hCmem : C ∈ FINSUB_1.Fin X := by
        rw [← hsup']; exact redef_support_mem_Fin hf'of hfs_f'
      have hFoldStep := SETWOP_2.th2 hX nat_ne_empty BINOP_2.multnat_isBinOp
        (addnat_right_one_props hf).1 hCmem hxX hcomm hassoc (Or.inr hhu) hxC
      have hAgreeC : SETWISEO.setwiseFold BINOP_2.multnat (support f')
          (FUNCOP_1.appliedRight BINOP_2.addnat f' FUNCT_3.one) X NUMBERS.NAT nat_ne_empty
          (redef_support_mem_Fin hf'of hfs_f') =
        SETWISEO.setwiseFold BINOP_2.multnat C
          (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT nat_ne_empty hCmem := by
        rw [setwiseFold_congr nat_ne_empty _ hCmem hsup']
        refine setwiseFold_agree hX nat_ne_empty hCmem BINOP_2.multnat_isBinOp
          (addnat_right_one_props hf'of).1 (addnat_right_one_props hf).1 hcomm hassoc hhu fun z hzC => ?_
        have hzX : z ∈ X := ((FINSUB_1.def5 X C).mp hCmem).1 z hzC
        have hzx : z ≠ x := fun heq => hxC (heq ▸ hzC)
        rw [(addnat_right_one_props hf'of).2 z hzX, (addnat_right_one_props hf).2 z hzX,
            FUNCT_7.th32 hmss.1 (fun h => hzx h.symm)]
      have hFoldC_mem : SETWISEO.setwiseFold BINOP_2.multnat C
          (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT nat_ne_empty hCmem ∈ NUMBERS.NAT := by
        by_cases hC0 : C = ∅
        · have hC0' : C = SETWISEO.emptyFin X := hC0
          rw [setwiseFold_congr (B1 := C) (B2 := SETWISEO.emptyFin X) nat_ne_empty hCmem (SETWISEO.empty_mem_Fin X) hC0',
              SETWISEO.th31 hX nat_ne_empty BINOP_2.multnat_isBinOp (addnat_right_one_props hf).1 hcomm hassoc hhu, hueq]
          exact (ORDINAL1.def12 _).mp one_isNat
        · exact SETWISEO.setwiseFold_mem nat_ne_empty _ hC0 BINOP_2.multnat_isBinOp (addnat_right_one_props hf).1
      rw [hAgreeC, ← BINOP_2.def24 ((ORDINAL1.def12 _).mpr hFoldC_mem) (NAT_1.add_isNatural hfxN one_isNat),
          ← (addnat_right_one_props hf).2 x hxX, ← hFoldStep]
      exact setwiseFold_congr nat_ne_empty _ _ hsupEq.symm

/-- Registration: `NatMinor f` is finite for any finite-support `f : Function of X, NAT`. -/
theorem reg_NatMinor_isFinite {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X NUMBERS.NAT)
    (hfs : isFiniteSupport f) : FINSET_1.isFinite (NatMinor X f) := by
  by_cases hX : X = ∅
  · subst hX
    have hsub : NatMinor ∅ f ⊆ Bags ∅ := th62 hf hfs
    rw [th51] at hsub
    exact FINSET_1.subset_isFinite hsub (FINSET_1.singleton_isFinite ∅)
  · have ⟨hcomm, hassoc, hhu, hueq⟩ := multnat_props
    have hcard := th63 hX hf hfs
    have hmem : CARD_1.card (NatMinor X f) ∈ NUMBERS.NAT := by
      rw [hcard]
      by_cases h0 : support f = ∅
      · rw [setwiseFold_congr nat_ne_empty _ (SETWISEO.empty_mem_Fin X) h0]
        change SETWISEO.setwiseFold BINOP_2.multnat (SETWISEO.emptyFin X) (FUNCOP_1.appliedRight BINOP_2.addnat f FUNCT_3.one) X NUMBERS.NAT nat_ne_empty (SETWISEO.empty_mem_Fin X) ∈ NUMBERS.NAT
        rw [SETWISEO.th31 hX nat_ne_empty BINOP_2.multnat_isBinOp (addnat_right_one_props hf).1 hcomm hassoc hhu, hueq]
        exact (ORDINAL1.def12 _).mp one_isNat
      · exact SETWISEO.setwiseFold_mem nat_ne_empty _ h0 BINOP_2.multnat_isBinOp (addnat_right_one_props hf).1
    exact finite_of_card_mem_NAT hmem

/-- Helper: every `bag of X` is a finite-support `Function of X, NAT`. -/
private theorem bag_isFunctionOf_NAT {X b : TarskiSet.{u}} (hb : isBag X b) :
    FUNCT_2.isFunctionOf b X NUMBERS.NAT :=
  ⟨⟨hb.1.1, fun z hz => by
    obtain ⟨a, c, rfl⟩ := hb.1.1.1 z hz
    exact ZFMISC_1.th87.mpr ⟨hb.1.2 ▸ (RELAT_1.dom_iff _ a).mpr ⟨c, hz⟩,
      hb.2.1 c ((RELAT_1.rng_iff _ c).mpr ⟨a, hz⟩)⟩⟩,
  (FUNCT_2.def1 b X NUMBERS.NAT).mpr ⟨fun _ => hb.1.2, fun h0 => (nat_ne_empty h0).elim⟩⟩

/-- Helper: `p ∈ NatMinor n b ↔ p divides b` for bags `p, b` of `n`. -/
private theorem mem_NatMinor_iff_divides {n b p : TarskiSet.{u}} (hb : isBag n b) (hp : isBag n p) :
    p ∈ NatMinor n b ↔ bagDivides p b := by
  rw [def15 hp.1 hp.2.1]
  exact ⟨fun h => th46 hp hb h, fun h x _ => h x⟩

/-- Helper: `BagOrder n` linearly orders `NatMinor n b`. -/
private theorem BagOrder_linearlyOrders_NatMinor {n b : TarskiSet.{u}}
    (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    ORDERS_1.linearlyOrders (BagOrder n) (NatMinor n b) := by
  have hSsub : NatMinor n b ⊆ Bags n := th62 (bag_isFunctionOf_NAT hb) hb.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; exact (def14_pair ((def12 n x).mp (hSsub x hx)) ((def12 n x).mp (hSsub x hx))).mpr (bagLe_refl x)
  · intro x y z hx hy hz hxy hyz
    have hx' := (def12 n x).mp (hSsub x hx); have hy' := (def12 n y).mp (hSsub y hy); have hz' := (def12 n z).mp (hSsub z hz)
    exact (def14_pair hx' hz').mpr (th42 hn hx' hy' hz' ((def14_pair hx' hy').mp hxy) ((def14_pair hy' hz').mp hyz))
  · intro x y hx hy hxy hyx
    have hx' := (def12 n x).mp (hSsub x hx); have hy' := (def12 n y).mp (hSsub y hy)
    rcases (def14_pair hx' hy').mp hxy with h1 | rfl
    · rcases (def14_pair hy' hx').mp hyx with h2 | heq
      · exact (bagLt_asymm hn hx' hy' h1 h2).elim
      · exact heq.symm
    · rfl
  · intro x y hx hy _
    have hx' := (def12 n x).mp (hSsub x hx); have hy' := (def12 n y).mp (hSsub y hy)
    rcases th45 hn hx' hy' with h1 | h2
    · exact Or.inl ((def14_pair hx' hy').mpr h1)
    · exact Or.inr ((def14_pair hy' hx').mpr h2)

/-- `PRE_POLY:def 16` — `divisors b = SgmX(BagOrder n, NatMinor n b)`. -/
noncomputable def divisors (n b : TarskiSet.{u}) : TarskiSet.{u} :=
  SgmX (Bags n) (BagOrder n) (NatMinor n b)

theorem def16 {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    FINSEQ_1.isFinSequenceOf (Bags n) (divisors n b) ∧
    ∃ S, S ⊆ Bags n ∧ S ≠ ∅ ∧ FINSET_1.isFinite S ∧
      divisors n b = SgmX (Bags n) (BagOrder n) S ∧
      ∀ p, isBag n p → (p ∈ S ↔ bagDivides p b) := by
  have hbof := bag_isFunctionOf_NAT hb
  have hSsub : NatMinor n b ⊆ Bags n := th62 hbof hb.2.2
  have hSne : NatMinor n b ≠ ∅ := (reg_NatMinor_props hbof).1
  have hSfin : FINSET_1.isFinite (NatMinor n b) := reg_NatMinor_isFinite hbof hb.2.2
  have ⟨hfs, _, _⟩ := def2 hSsub hSfin (BagOrder_linearlyOrders_NatMinor hn hb)
  exact ⟨hfs, NatMinor n b, hSsub, hSne, hSfin, rfl, fun p hp => mem_NatMinor_iff_divides hb hp⟩

/-- Registration: `divisors b` is nonempty and one-to-one. -/
theorem reg_divisors_props {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    divisors n b ≠ ∅ ∧ FUNCT_1.isOneToOne (divisors n b) := by
  have hbof := bag_isFunctionOf_NAT hb
  have hSsub := th62 hbof hb.2.2
  have hSfin := reg_NatMinor_isFinite hbof hb.2.2
  have hLin := BagOrder_linearlyOrders_NatMinor hn hb
  have ⟨_, hrng, _⟩ := def2 hSsub hSfin hLin
  refine ⟨fun h0 => (reg_NatMinor_props hbof).1 (by unfold divisors at h0; rw [← hrng, h0, RELAT_1.th38.2]),
    th10 hSsub hSfin hLin⟩

/-- `PRE_POLY:64` — `i ∈ dom divisors b → (divisors b)/.i divides b`. -/
theorem th64 {n i b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b)
    (hi : i ∈ RELAT_1.dom (divisors n b)) :
    bagDivides (PARTFUN1.apply_at (divisors n b) i) b := by
  have hbof := bag_isFunctionOf_NAT hb
  have ⟨hfs, hrng, _⟩ := def2 (th62 hbof hb.2.2) (reg_NatMinor_isFinite hbof hb.2.2) (BagOrder_linearlyOrders_NatMinor hn hb)
  have hmem : FUNCT_1.apply (divisors n b) i ∈ NatMinor n b :=
    hrng ▸ (FUNCT_1.def3 hfs.1.1.2).mpr ⟨i, hi, rfl⟩
  exact (mem_NatMinor_iff_divides hb ((def12 n _).mp (th62 hbof hb.2.2 _ hmem))).mp hmem

/-- `PRE_POLY:65` — `(divisors b)/.1 = EmptyBag n ∧ (divisors b)/.len divisors b = b`. -/
theorem th65 {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    PARTFUN1.apply_at (divisors n b) FUNCT_3.one = EmptyBag n ∧
    PARTFUN1.apply_at (divisors n b) (FINSEQ_1.len (divisors n b)) = b := by
  have hbof := bag_isFunctionOf_NAT hb
  have hSsub := th62 hbof hb.2.2
  have hSfin := reg_NatMinor_isFinite hbof hb.2.2
  have hLin := BagOrder_linearlyOrders_NatMinor hn hb
  refine ⟨th20 hSsub hSfin hLin ((mem_NatMinor_iff_divides hb (EmptyBag_isBag n)).mpr (th59 hb)) fun y hy => ?_,
          th21 hSsub hSfin hLin (th61 hbof) fun y hy => ?_⟩
  · have hyb := (def12 n y).mp (hSsub y hy)
    exact (def14_pair (EmptyBag_isBag n) hyb).mpr (th60 hn hyb)
  · have hyb := (def12 n y).mp (hSsub y hy)
    exact (def14_pair hyb hb).mpr (th49 hn hyb hb ((mem_NatMinor_iff_divides hb hyb).mp hy))

/-- `PRE_POLY:66` — `1 < i ∧ i < len divisors b → (divisors b)/.i ≠ EmptyBag n ∧ (divisors b)/.i ≠ b`. -/
theorem th66 {n i b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hi : isNatural i) (hb : isBag n b)
    (h1i : FUNCT_3.one <ᵉ i) (hilen : i <ᵉ FINSEQ_1.len (divisors n b)) :
    PARTFUN1.apply_at (divisors n b) i ≠ EmptyBag n ∧
    PARTFUN1.apply_at (divisors n b) i ≠ b := by
  have ⟨hfs, _⟩ := def16 hn hb
  have ⟨_, h11⟩ := reg_divisors_props hn hb
  have ⟨hfirst, hlast⟩ := th65 hn hb

  have hlenN := FINSEQ_1.len_isNatural hfs.1
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (divisors n b) := by
    rw [← FINSEQ_1.def3 hfs.1]
    exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (natE one_isNat),
      XXREAL_0.th2 (natE one_isNat) (natE hi) (natE hlenN) h1i.1 hilen.1⟩
  have hidom : i ∈ RELAT_1.dom (divisors n b) := by
    rw [← FINSEQ_1.def3 hfs.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i.1, hilen.1⟩
  have hldom : FINSEQ_1.len (divisors n b) ∈ RELAT_1.dom (divisors n b) := by
    rw [← FINSEQ_1.def3 hfs.1]
    exact (FINSEQ_1.th1 hlenN).mpr ⟨XXREAL_0.th2 (natE one_isNat) (natE hi) (natE hlenN) h1i.1 hilen.1,
      XXREAL_0.le_refl (natE hlenN)⟩
  refine ⟨fun heq => h1i.2 (h11 FUNCT_3.one i h1dom hidom (hfirst.trans heq.symm)),
          fun heq => hilen.2 (h11 i (FINSEQ_1.len (divisors n b)) hidom hldom (heq.trans hlast.symm))⟩

/-- `PRE_POLY:67` — `divisors (EmptyBag n) = <* EmptyBag n *>`. -/
theorem th67 {n : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) :
    divisors n (EmptyBag n) = FINSEQ_1.singletonSeq (EmptyBag n) := by
  have hb := EmptyBag_isBag n
  have hbof := bag_isFunctionOf_NAT hb
  have hSsub := th62 hbof hb.2.2
  have hSfin := reg_NatMinor_isFinite hbof hb.2.2
  have hLin := BagOrder_linearlyOrders_NatMinor hn hb
  have ⟨hfs, _⟩ := def16 hn hb
  have hSingSet : NatMinor n (EmptyBag n) = TARSKI.singleton (EmptyBag n) := by
    apply TARSKI.th1; intro p; rw [TARSKI.def1]; constructor
    · intro hp
      have hpb := (def12 n p).mp (hSsub p hp)
      exact (th58 hpb ((mem_NatMinor_iff_divides hb hpb).mp hp)).symm
    · rintro rfl; exact th61 hbof
  have hlen1 : FINSEQ_1.len (divisors n (EmptyBag n)) = FUNCT_3.one := by
    unfold divisors; rw [th11 hSsub hSfin hLin, hSingSet, CARD_1.th30 (EmptyBag n), num1_eq_one]
  have hSing := FINSEQ_1.singletonSeq_isFinSequence (EmptyBag n)
  refine FUNCT_1.th2 hfs.1.1 hSing.1
    (by rw [← FINSEQ_1.def3 hfs.1, ← FINSEQ_1.def3 hSing, hlen1, ((FINSEQ_1.th40 hSing).mp rfl).1]) fun k hk => ?_
  have hkN : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hfs.1 k hk)
  have ⟨h1k, hk1⟩ := (FINSEQ_1.th1 hkN).mp (hlen1 ▸ ((FINSEQ_1.def3 hfs.1).symm ▸ hk))
  have hkEq : k = FUNCT_3.one := XXREAL_0.th1 (natE hkN) (natE one_isNat) hk1 h1k
  subst hkEq
  rw [((FINSEQ_1.th40 hSing).mp rfl).2]
  exact (th65 hn hb).1



/-- `PRE_POLY:def 17` — `decomp b`, the FinSequence of `<* p, b -' p *>` for `p = (divisors b)/.i`. -/
noncomputable def decomp (n b : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom (divisors n b))
    (fun i => FINSEQ_1.pairSeq (FUNCT_1.apply (divisors n b) i) (bagSub n b (FUNCT_1.apply (divisors n b) i)))

theorem def17 {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    FINSEQ_1.isFinSequenceOf (FINSEQ_2.tuplesOn CARD_1.num2 (Bags n)) (decomp n b) ∧
    RELAT_1.dom (decomp n b) = RELAT_1.dom (divisors n b) ∧
    ∀ i p, i ∈ RELAT_1.dom (decomp n b) → p = PARTFUN1.apply_at (divisors n b) i →
      PARTFUN1.apply_at (decomp n b) i = FINSEQ_1.pairSeq p (bagSub n b p) := by
  have ⟨hdivOf, _⟩ := def16 hn hb
  have hfun := msLam_fun (RELAT_1.dom (divisors n b))
    (fun i => FINSEQ_1.pairSeq (FUNCT_1.apply (divisors n b) i) (bagSub n b (FUNCT_1.apply (divisors n b) i)))
  have hdom : RELAT_1.dom (decomp n b) = RELAT_1.dom (divisors n b) := msLam_dom _ _
  have hfs : FINSEQ_1.isFinSequence (decomp n b) :=
    ⟨hfun, FINSEQ_1.len (divisors n b), FINSEQ_1.len_isNatural hdivOf.1, hdom.trans (FINSEQ_1.def3 hdivOf.1).symm⟩
  refine ⟨⟨hfs, fun y hy => ?_⟩, hdom, fun i p hi hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have hiD : i ∈ RELAT_1.dom (divisors n b) := hdom ▸ hi
    rw [PBOOLE.msLambda_apply _ hiD]
    have hpMem : FUNCT_1.apply (divisors n b) i ∈ Bags n :=
      hdivOf.2 _ ((FUNCT_1.def3 hdivOf.1.1.2).mpr ⟨i, hiD, rfl⟩)
    have hpb := (def12 n _).mp hpMem
    have hsubMem : bagSub n b (FUNCT_1.apply (divisors n b) i) ∈ Bags n :=
      (def12 n _).mpr (reg_bag_sub_isBag hb hpb)
    have hpairFs := FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply (divisors n b) i) (bagSub n b (FUNCT_1.apply (divisors n b) i))
    refine (FINSEQ_2.mem_tuplesOn_iff CARD_1.num2 (Bags n) _).mpr ⟨⟨hpairFs, fun z hz => ?_⟩, ?_⟩
    · unfold FINSEQ_1.pairSeq at hz
      rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
          rng_singletonSeq, rng_singletonSeq] at hz
      rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
      · rw [(TARSKI.def1 _ _).mp h1]; exact hpMem
      · rw [(TARSKI.def1 _ _).mp h2]; exact hsubMem
    · exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).1
  · have hiD : i ∈ RELAT_1.dom (divisors n b) := hdom ▸ hi
    change FUNCT_1.apply (decomp n b) i = _
    unfold decomp; rw [PBOOLE.msLambda_apply _ hiD]; subst hp; rfl

/-- `PRE_POLY:68` — `i ∈ dom decomp b → ∃ b1 b2 : bag of n, (decomp b)/.i = <*b1, b2*> ∧ b = b1 + b2`. -/
theorem th68 {n i b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b)
    (hi : i ∈ RELAT_1.dom (decomp n b)) :
    ∃ b1 b2, isBag n b1 ∧ isBag n b2 ∧
      PARTFUN1.apply_at (decomp n b) i = FINSEQ_1.pairSeq b1 b2 ∧ b = VALUED_1.fadd b1 b2 := by
  have ⟨hdivOf, _⟩ := def16 hn hb
  have ⟨_, hdom, happ⟩ := def17 hn hb
  have hiD : i ∈ RELAT_1.dom (divisors n b) := hdom ▸ hi
  let b1 := PARTFUN1.apply_at (divisors n b) i
  have hb1 : isBag n b1 := (def12 n _).mp (hdivOf.2 _ ((FUNCT_1.def3 hdivOf.1.1.2).mpr ⟨i, hiD, rfl⟩))
  let b2 := bagSub n b b1
  have hb2 : isBag n b2 := reg_bag_sub_isBag hb hb1
  refine ⟨b1, b2, hb1, hb2, happ i b1 hi rfl, ?_⟩
  have hdiv := th64 hn hb hiD
  have hsum := th47 hb1 hb hdiv
  have hcomm : VALUED_1.fadd b1 b2 = VALUED_1.fadd b2 b1 := by
    have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb1.2.1 y hy)))
    have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb2.2.1 y hy)))
    refine th33 (def5 hb1.1 hb2.1 hc1 hc2).1 hb2.1 hb1.1 fun x _ => ?_
    rw [(def5 hb1.1 hb2.1 hc1 hc2).2 x, XCMPLX_0.add_comm (natC (bag_apply_isNat hb1 x)) (natC (bag_apply_isNat hb2 x))]
  rw [hcomm, hsum]

/-- `PRE_POLY:69` — `b = b1 + b2 → ∃ i ∈ dom decomp b, (decomp b)/.i = <*b1, b2*>`. -/
theorem th69 {n b b1 b2 : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n)
    (hb : isBag n b) (hb1 : isBag n b1) (hb2 : isBag n b2)
    (heq : b = VALUED_1.fadd b1 b2) :
    ∃ i, isNatural i ∧ i ∈ RELAT_1.dom (decomp n b) ∧
      PARTFUN1.apply_at (decomp n b) i = FINSEQ_1.pairSeq b1 b2 := by
  have hbof := bag_isFunctionOf_NAT hb
  have ⟨hdivFs, hrng, _⟩ := def2 (th62 hbof hb.2.2) (reg_NatMinor_isFinite hbof hb.2.2) (BagOrder_linearlyOrders_NatMinor hn hb)
  have ⟨_, hdom, happ⟩ := def17 hn hb
  have hb1Mem : b1 ∈ RELAT_1.rng (divisors n b) :=
    hrng.symm ▸ (mem_NatMinor_iff_divides hb hb1).mpr (th50 hb hb1 hb2 heq)
  obtain ⟨i, hiD, hib1⟩ := (FUNCT_1.def3 hdivFs.1.1.2).mp hb1Mem
  have hiN : isNatural i := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT hdivFs.1 i hiD)
  refine ⟨i, hiN, hdom.symm ▸ hiD, ?_⟩
  rw [happ i b1 (hdom.symm ▸ hiD) hib1]
  have hsub : bagSub n b b1 = b2 := by
    have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb1.2.1 y hy)))
    have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex (natR ((ORDINAL1.def12 _).mpr (hb2.2.1 y hy)))
    have hcomm : VALUED_1.fadd b1 b2 = VALUED_1.fadd b2 b1 :=
      th33 (def5 hb1.1 hb2.1 hc1 hc2).1 hb2.1 hb1.1 fun x _ => by
        rw [(def5 hb1.1 hb2.1 hc1 hc2).2 x, XCMPLX_0.add_comm (natC (bag_apply_isNat hb1 x)) (natC (bag_apply_isNat hb2 x))]
    rw [heq, hcomm]; exact th48 hb1 hb2
  rw [hsub]

/-- `PRE_POLY:70` — `i ∈ dom decomp b ∧ (decomp b)/.i = <*b1, b2*> → b1 = (divisors b)/.i`. -/
theorem th70 {n i b b1 b2 : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b)
    (hi : i ∈ RELAT_1.dom (decomp n b))
    (heq : PARTFUN1.apply_at (decomp n b) i = FINSEQ_1.pairSeq b1 b2) :
    b1 = PARTFUN1.apply_at (divisors n b) i := by
  have ⟨_, _, happ⟩ := def17 hn hb
  have h1 := heq.symm.trans (happ i _ hi rfl)
  have h2 := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) h1
  rwa [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.1, ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.1] at h2

/-- Registration: `decomp b` is nonempty, one-to-one, and `FinSequence-yielding`. -/
theorem reg_decomp_props {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    decomp n b ≠ ∅ ∧ FUNCT_1.isOneToOne (decomp n b) ∧ isFinSeqYielding (decomp n b) := by
  have ⟨hdecOf, hdom, happ⟩ := def17 hn hb
  have ⟨hdivOf, _⟩ := def16 hn hb
  have ⟨hdivNe, hdiv11⟩ := reg_divisors_props hn hb
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hdom0 : RELAT_1.dom (divisors n b) = ∅ := by rw [← hdom, h0, RELAT_1.th38.1]
    exact hdivNe (by
      apply TARSKI.th1; intro z; refine ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
      obtain ⟨a, c, rfl⟩ := hdivOf.1.1.1 z hz
      have ha := (RELAT_1.dom_iff _ a).mpr ⟨c, hz⟩; rw [hdom0] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim)
  · refine fun x1 x2 hx1 hx2 hEq => ?_
    have h1 := happ x1 _ hx1 rfl
    have h2 := happ x2 _ hx2 rfl
    have hpair : FINSEQ_1.pairSeq (PARTFUN1.apply_at (divisors n b) x1) _ =
        FINSEQ_1.pairSeq (PARTFUN1.apply_at (divisors n b) x2) _ := h1.symm.trans (hEq.trans h2)
    have hfst := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) hpair
    rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.1, ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.1] at hfst
    exact hdiv11 x1 x2 (hdom ▸ hx1) (hdom ▸ hx2) hfst
  · intro i hi
    have hmem := hdecOf.2 _ ((FUNCT_1.def3 hdecOf.1.1.2).mpr ⟨i, hi, rfl⟩)
    exact ((FINSEQ_2.mem_tuplesOn_iff CARD_1.num2 (Bags n) _).mp hmem).1.1

/-- `PRE_POLY:71` — `(decomp b)/.1 = <* EmptyBag n, b *> ∧ (decomp b)/.len decomp b = <* b, EmptyBag n *>`. -/
theorem th71 {n b : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b) :
    PARTFUN1.apply_at (decomp n b) FUNCT_3.one = FINSEQ_1.pairSeq (EmptyBag n) b ∧
    PARTFUN1.apply_at (decomp n b) (FINSEQ_1.len (decomp n b)) = FINSEQ_1.pairSeq b (EmptyBag n) := by
  have ⟨hdecOf, hdom, happ⟩ := def17 hn hb
  have ⟨hdivOf, _⟩ := def16 hn hb
  have ⟨hdivNe, _⟩ := reg_divisors_props hn hb
  have hlenEq : FINSEQ_1.len (decomp n b) = FINSEQ_1.len (divisors n b) :=
    FINSEQ_1.len_eq_of_dom hdecOf.1 (FINSEQ_1.len_isNatural hdivOf.1) (hdom.trans (FINSEQ_1.def3 hdivOf.1).symm)
  have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len (divisors n b) := (FINSEQ_1.th20 hdivOf.1).mp hdivNe
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (decomp n b) := by
    rw [hdom, ← FINSEQ_1.def3 hdivOf.1]
    exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (natE one_isNat), h1le⟩
  have hldom : FINSEQ_1.len (decomp n b) ∈ RELAT_1.dom (decomp n b) := by
    rw [hdom, hlenEq, ← FINSEQ_1.def3 hdivOf.1]
    exact (FINSEQ_1.th1 (FINSEQ_1.len_isNatural hdivOf.1)).mpr ⟨h1le, XXREAL_0.le_refl (natE (FINSEQ_1.len_isNatural hdivOf.1))⟩
  have ⟨hfirst, hlast⟩ := th65 hn hb
  refine ⟨?_, ?_⟩
  · rw [happ FUNCT_3.one (EmptyBag n) h1dom hfirst.symm, th54 hb]
  · rw [happ (FINSEQ_1.len (decomp n b)) b hldom (hlenEq.symm ▸ hlast.symm), th56 hb]

/-- `PRE_POLY:72` — `1 < i ∧ i < len decomp b ∧ (decomp b)/.i = <*b1, b2*> → b1 ≠ EmptyBag n ∧ b2 ≠ EmptyBag n`. -/
theorem th72 {n i b b1 b2 : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hi : isNatural i)
    (hb : isBag n b) (hb1 : isBag n b1) (_hb2 : isBag n b2)
    (h1i : FUNCT_3.one <ᵉ i) (hilen : i <ᵉ FINSEQ_1.len (decomp n b))
    (heq : PARTFUN1.apply_at (decomp n b) i = FINSEQ_1.pairSeq b1 b2) :
    b1 ≠ EmptyBag n ∧ b2 ≠ EmptyBag n := by
  have ⟨hdecOf, hdom, happ⟩ := def17 hn hb
  have ⟨hdivOf, _⟩ := def16 hn hb
  have hlenEq : FINSEQ_1.len (decomp n b) = FINSEQ_1.len (divisors n b) :=
    FINSEQ_1.len_eq_of_dom hdecOf.1 (FINSEQ_1.len_isNatural hdivOf.1) (hdom.trans (FINSEQ_1.def3 hdivOf.1).symm)
  have hidom : i ∈ RELAT_1.dom (decomp n b) := by
    rw [← FINSEQ_1.def3 hdecOf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i.1, hilen.1⟩
  have hb1Eq : b1 = PARTFUN1.apply_at (divisors n b) i := th70 hn hb hidom heq
  have ⟨hne0, hneb⟩ := th66 hn hi hb h1i (hlenEq ▸ hilen)
  refine ⟨hb1Eq ▸ hne0, fun hb20 => hneb ?_⟩
  have hpair := heq.symm.trans (happ i b1 hidom hb1Eq)
  have hsnd := congrArg (fun s => FUNCT_1.apply s CARD_1.num2) hpair
  rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.2, ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence _ _)).mp rfl).2.2] at hsnd
  have hdiv := th64 hn hb (hdom ▸ hidom)
  rw [← hb1Eq] at hdiv ⊢
  exact (th57 hb1 hb hdiv (hsnd.symm.trans hb20)).symm

/-- `PRE_POLY:73` — `decomp (EmptyBag n) = <* <* EmptyBag n, EmptyBag n *> *>`. -/
theorem th73 {n : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) :
    decomp n (EmptyBag n) = FINSEQ_1.singletonSeq (FINSEQ_1.pairSeq (EmptyBag n) (EmptyBag n)) := by
  have hb := EmptyBag_isBag n
  have ⟨hdecOf, hdom, _⟩ := def17 hn hb
  have hSing := FINSEQ_1.singletonSeq_isFinSequence (FINSEQ_1.pairSeq (EmptyBag n) (EmptyBag n))
  have hdiv0 := th67 hn
  have hdomEq : RELAT_1.dom (decomp n (EmptyBag n)) = RELAT_1.dom (FINSEQ_1.singletonSeq (FINSEQ_1.pairSeq (EmptyBag n) (EmptyBag n))) := by
    rw [hdom, hdiv0, ← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence (EmptyBag n)),
        ← FINSEQ_1.def3 hSing, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence (EmptyBag n))).mp rfl).1,
        ((FINSEQ_1.th40 hSing).mp rfl).1]
  refine FUNCT_1.th2 hdecOf.1.1 hSing.1 hdomEq fun k hk => ?_
  have hkS : k ∈ FINSEQ_1.Seg FUNCT_3.one := by
    rw [← ((FINSEQ_1.th40 hSing).mp rfl).1, FINSEQ_1.def3 hSing]; exact hdomEq ▸ hk
  have hkN : isNatural k := ((FINSEQ_1.def1 _ k).mp hkS).1
  have ⟨h1k, hk1⟩ := (FINSEQ_1.th1 hkN).mp hkS
  have hkEq : k = FUNCT_3.one := XXREAL_0.th1 (natE hkN) (natE one_isNat) hk1 h1k
  subst hkEq
  rw [((FINSEQ_1.th40 hSing).mp rfl).2]
  exact (th71 hn hb).1

/-- `PRE_POLY:74` — associativity of `decomp` up to a permutation of `dom FlattenSeq f`. -/
theorem th74 {n b f g : TarskiSet.{u}} (hn : ORDINAL1.isOrdinal n) (hb : isBag n b)
    (hf : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n))) f)
    (hg : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n))) g)
    (hfdom : RELAT_1.dom f = RELAT_1.dom (decomp n b))
    (hgdom : RELAT_1.dom g = RELAT_1.dom (decomp n b))
    (hfk : ∀ k, isNatural k → k ∈ RELAT_1.dom f →
      FUNCT_1.apply f k = concatFun
        (decomp n (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) FUNCT_3.one))
        (FUNCOP_1.mapsTo (FINSEQ_1.Seg (FINSEQ_1.len (decomp n (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) FUNCT_3.one))))
          (FINSEQ_1.singletonSeq (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) CARD_1.num2))))
    (hgk : ∀ k, isNatural k → k ∈ RELAT_1.dom g →
      FUNCT_1.apply g k = concatFun
        (FUNCOP_1.mapsTo (FINSEQ_1.Seg (FINSEQ_1.len (decomp n (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) CARD_1.num2))))
          (FINSEQ_1.singletonSeq (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) FUNCT_3.one)))
        (decomp n (PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) k) CARD_1.num2))) :
    ∃ p, FUNCT_2.isFunctionOf p (RELAT_1.dom (FlattenSeq (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)) f))
          (RELAT_1.dom (FlattenSeq (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)) f)) ∧
      FUNCT_1.isOneToOne p ∧
      RELAT_1.rng p = RELAT_1.dom (FlattenSeq (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)) f) ∧
      FlattenSeq (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)) g =
        RELAT_1.comp p (FlattenSeq (FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)) f) := by
  let T3 := FINSEQ_2.tuplesOn CARD_1.num3 (Bags n)
  let FlF := FlattenSeq T3 f
  let FlG := FlattenSeq T3 g
  have hFlF := reg_finSeqs_isFinSequence (FlattenSeq_mem hf)
  have hFlG := reg_finSeqs_isFinSequence (FlattenSeq_mem hg)
  have hCatL : ∀ a b c : TarskiSet.{u},
      FINSEQ_1.concat (FINSEQ_1.pairSeq a b) (FINSEQ_1.singletonSeq c) = FINSEQ_1.tripleSeq a b c :=
    fun _ _ _ => rfl
  have hCatR : ∀ a b c : TarskiSet.{u},
      FINSEQ_1.concat (FINSEQ_1.singletonSeq a) (FINSEQ_1.pairSeq b c) = FINSEQ_1.tripleSeq a b c :=
    fun a b c => (FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence a) (FINSEQ_1.singletonSeq_isFinSequence b) (FINSEQ_1.singletonSeq_isFinSequence c)).symm
  have hFlF11 : FUNCT_1.isOneToOne FlF := by
    refine fun k1 k2 hk1 hk2 hEq => ?_
    obtain ⟨i1, j1, hi1, hj1, hi1f, hj1f, hk1Eq, hv1⟩ := th29 hf hk1
    obtain ⟨i2, j2, hi2, hj2, hi2f, hj2f, hk2Eq, hv2⟩ := th29 hf hk2
    have hvalEq : FUNCT_1.apply (FUNCT_1.apply f i1) j1 = FUNCT_1.apply (FUNCT_1.apply f i2) j2 :=
      hv1.trans (hEq.trans hv2.symm)
    obtain ⟨a1, c1, ha1, hc1, hdec1, hsum1⟩ := th68 hn hb (hfdom ▸ hi1f)
    obtain ⟨a2, c2, ha2, hc2, hdec2, hsum2⟩ := th68 hn hb (hfdom ▸ hi2f)
    have hp1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i1) FUNCT_3.one = a1 := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a1 c1)).mp rfl).2.1
    have hq1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i1) CARD_1.num2 = c1 := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a1 c1)).mp rfl).2.2
    have hp2 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i2) FUNCT_3.one = a2 := by rw [hdec2]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a2 c2)).mp rfl).2.1
    have hq2 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i2) CARD_1.num2 = c2 := by rw [hdec2]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a2 c2)).mp rfl).2.2
    have hf1 := hfk i1 hi1 hi1f; rw [hp1, hq1] at hf1
    have hf2 := hfk i2 hi2 hi2f; rw [hp2, hq2] at hf2
    have hdom1 : RELAT_1.dom (FUNCT_1.apply f i1) = RELAT_1.dom (decomp n a1) := by
      rw [hf1, (def4 (reg_decomp_props hn ha1).2.2 (fun z hz => by
        rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence c1)).2.2.1,
        FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn ha1).1.1, inter_self]
    have hdom2 : RELAT_1.dom (FUNCT_1.apply f i2) = RELAT_1.dom (decomp n a2) := by
      rw [hf2, (def4 (reg_decomp_props hn ha2).2.2 (fun z hz => by
        rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence c2)).2.2.1,
        FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn ha2).1.1, inter_self]
    have hj1D : j1 ∈ RELAT_1.dom (decomp n a1) := hdom1 ▸ hj1f
    have hj2D : j2 ∈ RELAT_1.dom (decomp n a2) := hdom2 ▸ hj2f
    obtain ⟨x1, y1, hx1, hy1, hdec1', hsum1'⟩ := th68 hn ha1 hj1D
    obtain ⟨x2, y2, hx2, hy2, hdec2', hsum2'⟩ := th68 hn ha2 hj2D
    have hv1' : FUNCT_1.apply (FUNCT_1.apply f i1) j1 = FINSEQ_1.tripleSeq x1 y1 c1 := by
      rw [hf1]
      have hcf := (def4 (reg_decomp_props hn ha1).2.2 (fun z hz => by
        rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence c1)).2.2.2 j1 (hf1 ▸ hj1f)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn ha1).1.1).symm ▸ hj1D)]
      change FINSEQ_1.concat (PARTFUN1.apply_at (decomp n a1) j1) _ = _
      rw [hdec1']; exact hCatL x1 y1 c1
    have hv2' : FUNCT_1.apply (FUNCT_1.apply f i2) j2 = FINSEQ_1.tripleSeq x2 y2 c2 := by
      rw [hf2]
      have hcf := (def4 (reg_decomp_props hn ha2).2.2 (fun z hz => by
        rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence c2)).2.2.2 j2 (hf2 ▸ hj2f)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn ha2).1.1).symm ▸ hj2D)]
      change FINSEQ_1.concat (PARTFUN1.apply_at (decomp n a2) j2) _ = _
      rw [hdec2']; exact hCatL x2 y2 c2
    rw [hv1', hv2'] at hvalEq
    have hxEq : x1 = x2 := by
      have h := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 c1)).mp rfl).2.1, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 c2)).mp rfl).2.1] at h
    have hyEq : y1 = y2 := by
      have h := congrArg (fun s => FUNCT_1.apply s CARD_1.num2) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 c1)).mp rfl).2.2.1, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 c2)).mp rfl).2.2.1] at h
    have hcEq : c1 = c2 := by
      have h := congrArg (fun s => FUNCT_1.apply s CARD_1.num3) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 c1)).mp rfl).2.2.2, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 c2)).mp rfl).2.2.2] at h
    have haEq : a1 = a2 := hsum1'.trans (by rw [hxEq, hyEq, ← hsum2'])
    have hiEq : i1 = i2 := (reg_decomp_props hn hb).2.1
      i1 i2 (hfdom ▸ hi1f) (hfdom ▸ hi2f) (hdec1.trans (by rw [haEq, hcEq]; exact hdec2.symm))
    subst hiEq
    have hjEq : j1 = j2 := (reg_decomp_props hn ha1).2.1
      j1 j2 hj1D (haEq ▸ hj2D) (hdec1'.trans (by rw [hxEq, hyEq]; exact (haEq ▸ hdec2').symm))
    rw [hk1Eq, hk2Eq, hjEq]
  have hrngSub1 : RELAT_1.rng FlG ⊆ RELAT_1.rng FlF := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hFlG.1.2).mp ht
    obtain ⟨i, j, hi, hj, hig, hjg, _, hval⟩ := th29 hg hk
    obtain ⟨x, a, hx, ha, hdec1, hsum1⟩ := th68 hn hb (hgdom ▸ hig)
    have hp1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i) FUNCT_3.one = x := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x a)).mp rfl).2.1
    have hq1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i) CARD_1.num2 = a := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x a)).mp rfl).2.2
    have hgi := hgk i hi hig; rw [hp1, hq1] at hgi
    have hdomG : RELAT_1.dom (FUNCT_1.apply g i) = RELAT_1.dom (decomp n a) := by
      rw [hgi, (def4 (fun z hz => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence x)
        (reg_decomp_props hn ha).2.2).2.2.1, FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn ha).1.1, inter_self]
    have hjD : j ∈ RELAT_1.dom (decomp n a) := hdomG ▸ hjg
    obtain ⟨y, z, hy, hz, hdec2, hsum2⟩ := th68 hn ha hjD
    have htEq : FUNCT_1.apply FlG k = FINSEQ_1.tripleSeq x y z := by
      rw [← hval, hgi]
      have hcf := (def4 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence x)
        (reg_decomp_props hn ha).2.2).2.2.2 j (hgi ▸ hjg)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn ha).1.1).symm ▸ hjD)]
      change FINSEQ_1.concat _ (PARTFUN1.apply_at (decomp n a) j) = _
      rw [hdec2]; exact hCatR x y z
    let xy := VALUED_1.fadd x y
    have hxy : isBag n xy := reg_bag_add_isBag hx hy
    have hbSum : b = VALUED_1.fadd xy z := by
      have hrx : VALUED_0.isRealValued x := fun u hu => natR ((ORDINAL1.def12 _).mpr (hx.2.1 u hu))
      have hry : VALUED_0.isRealValued y := fun u hu => natR ((ORDINAL1.def12 _).mpr (hy.2.1 u hu))
      have hrz : VALUED_0.isRealValued z := fun u hu => natR ((ORDINAL1.def12 _).mpr (hz.2.1 u hu))
      rw [hsum1, hsum2]; exact (th35 hx.1 hy.1 hz.1 hrx hry hrz).symm
    obtain ⟨i', hi', hi'D, hi'Val⟩ := th69 hn hb hxy hz hbSum
    obtain ⟨j', hj', hj'D, hj'Val⟩ := th69 hn hxy hx hy rfl
    have hi'f : i' ∈ RELAT_1.dom f := hfdom.symm ▸ hi'D
    have hfi' := hfk i' hi' hi'f
    have hp' : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i') FUNCT_3.one = xy := by rw [hi'Val]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence xy z)).mp rfl).2.1
    have hq' : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i') CARD_1.num2 = z := by rw [hi'Val]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence xy z)).mp rfl).2.2
    rw [hp', hq'] at hfi'
    have hdomF : RELAT_1.dom (FUNCT_1.apply f i') = RELAT_1.dom (decomp n xy) := by
      rw [hfi', (def4 (reg_decomp_props hn hxy).2.2 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence z)).2.2.1,
        FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn hxy).1.1, inter_self]
    have hj'f : j' ∈ RELAT_1.dom (FUNCT_1.apply f i') := hdomF.symm ▸ hj'D
    have ⟨hk'dom, hk'val⟩ := th30 hf hi' hj' hi'f hj'f
    have hvalF : FUNCT_1.apply (FUNCT_1.apply f i') j' = FINSEQ_1.tripleSeq x y z := by
      rw [hfi']
      have hcf := (def4 (reg_decomp_props hn hxy).2.2 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence z)).2.2.2 j' (hfi' ▸ hj'f)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn hxy).1.1).symm ▸ hj'D)]
      change FINSEQ_1.concat (PARTFUN1.apply_at (decomp n xy) j') _ = _
      rw [hj'Val]; exact hCatL x y z
    rw [htEq, ← hvalF, hk'val]
    exact (FUNCT_1.def3 hFlF.1.2).mpr ⟨_, hk'dom, rfl⟩
  have hrngSub2 : RELAT_1.rng FlF ⊆ RELAT_1.rng FlG := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hFlF.1.2).mp ht
    obtain ⟨i, j, hi, hj, hif, hjf, _, hval⟩ := th29 hf hk
    obtain ⟨xy, z, hxy, hz, hdec1, hsum1⟩ := th68 hn hb (hfdom ▸ hif)
    have hp1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i) FUNCT_3.one = xy := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence xy z)).mp rfl).2.1
    have hq1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i) CARD_1.num2 = z := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence xy z)).mp rfl).2.2
    have hfi := hfk i hi hif; rw [hp1, hq1] at hfi
    have hdomF : RELAT_1.dom (FUNCT_1.apply f i) = RELAT_1.dom (decomp n xy) := by
      rw [hfi, (def4 (reg_decomp_props hn hxy).2.2 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence z)).2.2.1,
        FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn hxy).1.1, inter_self]
    have hjD : j ∈ RELAT_1.dom (decomp n xy) := hdomF ▸ hjf
    obtain ⟨x, y, hx, hy, hdec2, hsum2⟩ := th68 hn hxy hjD
    have htEq : FUNCT_1.apply FlF k = FINSEQ_1.tripleSeq x y z := by
      rw [← hval, hfi]
      have hcf := (def4 (reg_decomp_props hn hxy).2.2 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence z)).2.2.2 j (hfi ▸ hjf)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn hxy).1.1).symm ▸ hjD)]
      change FINSEQ_1.concat (PARTFUN1.apply_at (decomp n xy) j) _ = _
      rw [hdec2]; exact hCatL x y z
    let yz := VALUED_1.fadd y z
    have hyz : isBag n yz := reg_bag_add_isBag hy hz
    have hbSum : b = VALUED_1.fadd x yz := by
      have hrx : VALUED_0.isRealValued x := fun u hu => natR ((ORDINAL1.def12 _).mpr (hx.2.1 u hu))
      have hry : VALUED_0.isRealValued y := fun u hu => natR ((ORDINAL1.def12 _).mpr (hy.2.1 u hu))
      have hrz : VALUED_0.isRealValued z := fun u hu => natR ((ORDINAL1.def12 _).mpr (hz.2.1 u hu))
      rw [hsum1, hsum2]; exact th35 hx.1 hy.1 hz.1 hrx hry hrz
    obtain ⟨i', hi', hi'D, hi'Val⟩ := th69 hn hb hx hyz hbSum
    obtain ⟨j', hj', hj'D, hj'Val⟩ := th69 hn hyz hy hz rfl
    have hi'g : i' ∈ RELAT_1.dom g := hgdom.symm ▸ hi'D
    have hgi' := hgk i' hi' hi'g
    have hp' : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i') FUNCT_3.one = x := by rw [hi'Val]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x yz)).mp rfl).2.1
    have hq' : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i') CARD_1.num2 = yz := by rw [hi'Val]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x yz)).mp rfl).2.2
    rw [hp', hq'] at hgi'
    have hdomG : RELAT_1.dom (FUNCT_1.apply g i') = RELAT_1.dom (decomp n yz) := by
      rw [hgi', (def4 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence x)
        (reg_decomp_props hn hyz).2.2).2.2.1, FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn hyz).1.1, inter_self]
    have hj'g : j' ∈ RELAT_1.dom (FUNCT_1.apply g i') := hdomG.symm ▸ hj'D
    have ⟨hk'dom, hk'val⟩ := th30 hg hi' hj' hi'g hj'g
    have hvalG : FUNCT_1.apply (FUNCT_1.apply g i') j' = FINSEQ_1.tripleSeq x y z := by
      rw [hgi']
      have hcf := (def4 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence x)
        (reg_decomp_props hn hyz).2.2).2.2.2 j' (hgi' ▸ hj'g)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn hyz).1.1).symm ▸ hj'D)]
      change FINSEQ_1.concat _ (PARTFUN1.apply_at (decomp n yz) j') = _
      rw [hj'Val]; exact hCatR x y z
    rw [htEq, ← hvalG, hk'val]
    exact (FUNCT_1.def3 hFlG.1.2).mpr ⟨_, hk'dom, rfl⟩
  have hrngEq : RELAT_1.rng FlG = RELAT_1.rng FlF := by
    apply TARSKI.th1; intro t; exact ⟨hrngSub1 t, hrngSub2 t⟩
  have hFlG11 : FUNCT_1.isOneToOne FlG := by
    refine fun k1 k2 hk1 hk2 hEq => ?_
    obtain ⟨i1, j1, hi1, hj1, hi1g, hj1g, hk1Eq, hv1⟩ := th29 hg hk1
    obtain ⟨i2, j2, hi2, hj2, hi2g, hj2g, hk2Eq, hv2⟩ := th29 hg hk2
    have hvalEq : FUNCT_1.apply (FUNCT_1.apply g i1) j1 = FUNCT_1.apply (FUNCT_1.apply g i2) j2 :=
      hv1.trans (hEq.trans hv2.symm)
    obtain ⟨x1, a1, hx1, ha1, hdec1, hsum1⟩ := th68 hn hb (hgdom ▸ hi1g)
    obtain ⟨x2, a2, hx2, ha2, hdec2, hsum2⟩ := th68 hn hb (hgdom ▸ hi2g)
    have hp1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i1) FUNCT_3.one = x1 := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x1 a1)).mp rfl).2.1
    have hq1 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i1) CARD_1.num2 = a1 := by rw [hdec1]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x1 a1)).mp rfl).2.2
    have hp2 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i2) FUNCT_3.one = x2 := by rw [hdec2]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x2 a2)).mp rfl).2.1
    have hq2 : PARTFUN1.apply_at (PARTFUN1.apply_at (decomp n b) i2) CARD_1.num2 = a2 := by rw [hdec2]; exact ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x2 a2)).mp rfl).2.2
    have hg1 := hgk i1 hi1 hi1g; rw [hp1, hq1] at hg1
    have hg2 := hgk i2 hi2 hi2g; rw [hp2, hq2] at hg2
    have hdom1 : RELAT_1.dom (FUNCT_1.apply g i1) = RELAT_1.dom (decomp n a1) := by
      rw [hg1, (def4 (fun z hz => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence x1)
        (reg_decomp_props hn ha1).2.2).2.2.1, FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn ha1).1.1, inter_self]
    have hdom2 : RELAT_1.dom (FUNCT_1.apply g i2) = RELAT_1.dom (decomp n a2) := by
      rw [hg2, (def4 (fun z hz => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hz; exact hz)]; exact FINSEQ_1.singletonSeq_isFinSequence x2)
        (reg_decomp_props hn ha2).2.2).2.2.1, FUNCOP_1.mapsTo_dom, FINSEQ_1.def3 (def17 hn ha2).1.1, inter_self]
    have hj1D : j1 ∈ RELAT_1.dom (decomp n a1) := hdom1 ▸ hj1g
    have hj2D : j2 ∈ RELAT_1.dom (decomp n a2) := hdom2 ▸ hj2g
    obtain ⟨y1, z1, hy1, hz1, hdec1', hsum1'⟩ := th68 hn ha1 hj1D
    obtain ⟨y2, z2, hy2, hz2, hdec2', hsum2'⟩ := th68 hn ha2 hj2D
    have hv1' : FUNCT_1.apply (FUNCT_1.apply g i1) j1 = FINSEQ_1.tripleSeq x1 y1 z1 := by
      rw [hg1]
      have hcf := (def4 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence x1)
        (reg_decomp_props hn ha1).2.2).2.2.2 j1 (hg1 ▸ hj1g)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn ha1).1.1).symm ▸ hj1D)]
      change FINSEQ_1.concat _ (PARTFUN1.apply_at (decomp n a1) j1) = _
      rw [hdec1']; exact hCatR x1 y1 z1
    have hv2' : FUNCT_1.apply (FUNCT_1.apply g i2) j2 = FINSEQ_1.tripleSeq x2 y2 z2 := by
      rw [hg2]
      have hcf := (def4 (fun w hw => by rw [FUNCOP_1.th7 (by rw [FUNCOP_1.mapsTo_dom] at hw; exact hw)]; exact FINSEQ_1.singletonSeq_isFinSequence x2)
        (reg_decomp_props hn ha2).2.2).2.2.2 j2 (hg2 ▸ hj2g)
      rw [hcf, FUNCOP_1.th7 ((FINSEQ_1.def3 (def17 hn ha2).1.1).symm ▸ hj2D)]
      change FINSEQ_1.concat _ (PARTFUN1.apply_at (decomp n a2) j2) = _
      rw [hdec2']; exact hCatR x2 y2 z2
    rw [hv1', hv2'] at hvalEq
    have hxEq : x1 = x2 := by
      have h := congrArg (fun s => FUNCT_1.apply s FUNCT_3.one) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 z1)).mp rfl).2.1, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 z2)).mp rfl).2.1] at h
    have hyEq : y1 = y2 := by
      have h := congrArg (fun s => FUNCT_1.apply s CARD_1.num2) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 z1)).mp rfl).2.2.1, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 z2)).mp rfl).2.2.1] at h
    have hzEq : z1 = z2 := by
      have h := congrArg (fun s => FUNCT_1.apply s CARD_1.num3) hvalEq
      rwa [((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x1 y1 z1)).mp rfl).2.2.2, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x2 y2 z2)).mp rfl).2.2.2] at h
    have haEq : a1 = a2 := hsum1'.trans (by rw [hyEq, hzEq, ← hsum2'])
    have hiEq : i1 = i2 := (reg_decomp_props hn hb).2.1
      i1 i2 (hgdom ▸ hi1g) (hgdom ▸ hi2g) (hdec1.trans (by rw [hxEq, haEq]; exact hdec2.symm))
    subst hiEq
    have hjEq : j1 = j2 := (reg_decomp_props hn ha1).2.1
      j1 j2 hj1D (haEq ▸ hj2D) (hdec1'.trans (by rw [hyEq, hzEq]; exact (haEq ▸ hdec2').symm))
    rw [hk1Eq, hk2Eq, hjEq]
  have hdomEq : RELAT_1.dom FlG = RELAT_1.dom FlF := by
    have hlenEq : FINSEQ_1.len FlG = FINSEQ_1.len FlF := by
      rw [← FINSEQ_1.th57 (FINSEQ_1.len_isNatural hFlG), ← FINSEQ_1.th57 (FINSEQ_1.len_isNatural hFlF),
          FINSEQ_1.def3 hFlG, FINSEQ_1.def3 hFlF,
          card_dom_eq_rng hFlG.1 hFlG11, card_dom_eq_rng hFlF.1 hFlF11, hrngEq]
    rw [← FINSEQ_1.def3 hFlG, ← FINSEQ_1.def3 hFlF, hlenEq]
  let invF := FUNCT_1.inv FlF
  have hinvFun : FUNCT_1.isFunction invF := FUNCT_1.inv_isFunction hFlF.1 hFlF11
  have hinvDom : RELAT_1.dom invF = RELAT_1.rng FlF := (FUNCT_1.th33 hFlF11).1.symm
  have hinvRng : RELAT_1.rng invF = RELAT_1.dom FlF := (FUNCT_1.th33 hFlF11).2.symm
  have hinv11 : FUNCT_1.isOneToOne invF := FUNCT_1.th40 hFlF.1 hFlF11
  let p := RELAT_1.comp FlG invF
  have hpFun : FUNCT_1.isFunction p := FUNCT_1.comp_isFunction hFlG.1 hinvFun
  have hpDom : RELAT_1.dom p = RELAT_1.dom FlF := by
    rw [← hdomEq]; exact RELAT_1.th27 (fun _ h => by rwa [hinvDom, ← hrngEq])
  have hpRng : RELAT_1.rng p = RELAT_1.dom FlF := by
    rw [← hinvRng]; exact RELAT_1.th28 (fun _ h => by rw [hinvDom, ← hrngEq] at h; exact h)
  have hp11 : FUNCT_1.isOneToOne p := FUNCT_1.th24 hFlG.1.2 hinvFun.2 hFlG11 hinv11
  have hpRel : RELSET_1.isRelationOf p (RELAT_1.dom FlF) (RELAT_1.dom FlF) := fun z hz => by
    obtain ⟨a, c, rfl⟩ := hpFun.1 z hz
    exact ZFMISC_1.th87.mpr ⟨hpDom ▸ (RELAT_1.dom_iff _ a).mpr ⟨c, hz⟩,
      hpRng ▸ (RELAT_1.rng_iff _ c).mpr ⟨a, hz⟩⟩
  have hpQT : FUNCT_2.isQuasiTotal p (RELAT_1.dom FlF) (RELAT_1.dom FlF) :=
    (FUNCT_2.def1 p (RELAT_1.dom FlF) (RELAT_1.dom FlF)).mpr ⟨fun _ => hpDom, fun h0 => by
      apply TARSKI.th1; intro z; refine ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
      obtain ⟨a, c, rfl⟩ := hpFun.1 z hz
      have ha : a ∈ RELAT_1.dom FlF := hpDom ▸ (RELAT_1.dom_iff _ a).mpr ⟨c, hz⟩
      rw [h0] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim⟩
  refine ⟨p, ⟨⟨hpFun, hpRel⟩, hpQT⟩, hp11, hpRng, ?_⟩
  have hcompDom : RELAT_1.dom (RELAT_1.comp p FlF) = RELAT_1.dom FlG := by
    rw [RELAT_1.th27 (fun _ h => by rwa [hpRng] at h), hpDom, hdomEq]
  refine FUNCT_1.th2 hFlG.1 (FUNCT_1.comp_isFunction hpFun hFlF.1) hcompDom.symm fun k hk => ?_
  have hkP : k ∈ RELAT_1.dom p := hpDom.symm ▸ (hdomEq ▸ hk)
  rw [FUNCT_1.th13 hpFun.2 hFlF.1.2 hkP, FUNCT_1.th13 hFlG.1.2 hinvFun.2 hk]
  have hyRng : FUNCT_1.apply FlG k ∈ RELAT_1.rng FlF := hrngEq ▸ (FUNCT_1.def3 hFlG.1.2).mpr ⟨k, hk, rfl⟩
  exact (FUNCT_1.th35 hFlF.1 hFlF11 hyRng).1.symm

/-- `PRE_POLY:75` — `support (b1 + b2) ⊆ support b1 ∪ support b2` for real-valued `ManySortedSet of X`. -/
theorem th75 {X b1 b2 : TarskiSet.{u}}
    (hb1 : PBOOLE.isManySortedSet X b1) (hb2 : PBOOLE.isManySortedSet X b2)
    (hr1 : VALUED_0.isRealValued b1) (hr2 : VALUED_0.isRealValued b2) :
    support (VALUED_1.fadd b1 b2) ⊆ support b1 ∪ support b2 := by
  have hc1 : VALUED_0.isComplexValued b1 := fun y hy => XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (hr1 y hy))
  have hc2 : VALUED_0.isComplexValued b2 := fun y hy => XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (hr2 y hy))
  have ⟨_, happ⟩ := def5 hb1 hb2 hc1 hc2
  intro x hx
  have hne := (def7 _ x).mp hx
  rw [happ x] at hne
  rw [XBOOLE_0.def3, def7, def7]
  by_cases h1 : FUNCT_1.apply b1 x = ∅
  · right; intro h2; exact hne (by rw [h1, h2, zero_add_c (natC zero_isNat)])
  · exact Or.inl h1

/-- Registration: every `FinSequence of k-tuples_on D` is `FinSequence-yielding`. -/
theorem reg_finSeqOf_tuplesOn_isFinSeqYielding {D k M : TarskiSet.{u}}
    (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_2.tuplesOn k D) M) :
    isFinSeqYielding M := fun x hx =>
  ((FINSEQ_2.mem_tuplesOn_iff k D _).mp (hM.2 _ ((FUNCT_1.def3 hM.1.1.2).mpr ⟨x, hx, rfl⟩))).1.1

/-- Registration: for `M : FinSequence of k-tuples_on D` and `x ∈ dom M`,
    `M/.x` is a `D`-valued FinSequence (Function-like, Relation-like, `D`-valued, FinSequence-like). -/
theorem reg_finSeqOf_tuplesOn_apply {D k M x : TarskiSet.{u}}
    (hM : FINSEQ_1.isFinSequenceOf (FINSEQ_2.tuplesOn k D) M)
    (hx : x ∈ RELAT_1.dom M) :
    FINSEQ_1.isFinSequenceOf D (PARTFUN1.apply_at M x) :=
  ((FINSEQ_2.mem_tuplesOn_iff k D _).mp (hM.2 _ ((FUNCT_1.def3 hM.1.1.2).mpr ⟨x, hx, rfl⟩))).1

end PRE_POLY
