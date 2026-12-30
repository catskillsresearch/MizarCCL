module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_6
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.TREES_9
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE

@[expose] public section

/-!
# MSATERM — Terms over Many Sorted Universal Algebra

Translation of `vendor/mml/msaterm.miz` (Grzegorz Bancerek, 1994).

- `lm1` (index shift for finite sequences).
- Terms, argument sequences, and induction schemes (`Terms` `Def1`, `isTerm`, `isArgumentSeq` `Def2`,
  `th1`–`th10`, `sch_TermInd`, `isCTerm`, `isCTermArgumentSeq`, `sch_CTermInd`,
  `constTerm` `Def3`, `varTerm` `Def4`, `sch_TermInd2`).
- Sort of a term and argument sequences (`th11`–`th13`, `theSortOf` `Def5`, `th14`–`th27`).
- Compound terms and subtrees (`isCompoundTerm` `Def6`, `isSetWithCompoundTerm` `Def7`, `th28`–`th29`).
- Evaluation of terms (`isVariablesOf` `Def8`, `th30`, `isAnEvaluationOf` `Def9`, `th31`–`th38`,
  `evalTerm` `Def10`, `th39`–`th43`).
-/

namespace MSATERM

universe u

attribute [local instance] Classical.propDecidable

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem pair_mem_prod {X Y x y : TarskiSet.{u}} (hx : x ∈ X) (hy : y ∈ Y) :
    TARSKI.pair x y ∈ ZFMISC_1.product X Y :=
  ZFMISC_1.th87.mpr ⟨hx, hy⟩

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro z; rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem dtConCarrier_ne_empty {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u})) (V : TarskiSet.{u}) :
    (MSAFREE.DTConMSA S V).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨o, ho⟩ := exists_mem_of_ne_empty hSvoid
  intro h
  have hm := MSAFREE.Sym_mem_carrier (X := V) ho
  rw [h] at hm; exact not_mem_empty _ hm

private theorem msNonEmpty_apply_ne {I V s : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet I V) (hVne : MSAFREE.isNonEmptyMS V) (hs : s ∈ I) :
    FUNCT_1.apply V s ≠ (∅ : TarskiSet.{u}) := by
  intro he
  apply hVne
  exact (FUNCT_1.def3 hVms.1.2).mpr ⟨s, hVms.2.symm ▸ hs, he.symm⟩

private theorem msUnion_isManySortedSet (I X Y : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (PBOOLE.msUnion I X Y) :=
  PBOOLE.msUnion_isManySortedSet I X Y

private theorem msUnion_isNonEmpty {I X Y : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet I X) (hXne : MSAFREE.isNonEmptyMS X) :
    MSAFREE.isNonEmptyMS (PBOOLE.msUnion I X Y) := by
  intro hmem
  have hms := PBOOLE.msUnion_isManySortedSet I X Y
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨s, hs, h0⟩
  rw [hms.2] at hs
  rw [PBOOLE.def4 hs] at h0
  have hXs : FUNCT_1.apply X s ≠ ∅ := msNonEmpty_apply_ne hXms hXne hs
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hXs
  have hxu : x ∈ FUNCT_1.apply X s ∪ FUNCT_1.apply Y s := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
  rw [← h0] at hxu; exact not_mem_empty x hxu

private theorem pair_sym_ne_var {S : MSUALG_1.ManySortedSign.{u}} {o x s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    TARSKI.pair x s ≠ MSAFREE.Sym S o := by
  intro h
  have h2 : s = S.carrier := (TARSKI.pair_inj.mp h).2
  rw [h2] at hs
  obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 S.carrier S.carrier).mpr rfl)
  rw [(TARSKI.def1 _ y).mp hy] at hdisj
  exact hdisj ⟨S.carrier, (TARSKI.def1 _ _).mpr rfl, hs⟩

/-- `MSATERM:Lm1` — `n ∈ dom p → ∃ k ∈ NAT, n = k + 1 ∧ k < len p`. -/
theorem lm1 {n p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hn : n ∈ RELAT_1.dom p) :
    ∃ k, ORDINAL1.isNatural k ∧ n = XCMPLX_0.add k FUNCT_3.one ∧
      XXREAL_0.lt k (FINSEQ_1.len p) := by
  rw [← FINSEQ_1.def3 hp] at hn
  have hnNat : ORDINAL1.isNatural n := FINSEQ_1.seg_subset_NAT (FINSEQ_1.len p) n hn
  have ⟨h1n, hnlen⟩ := (FINSEQ_1.th1 hnNat).mp hn
  have nat_ext : ∀ m, ORDINAL1.isNatural m → XXREAL_0.isExtReal m := fun m hm =>
    XXREAL_0.real_isExtReal (NUMBERS.th19 m hm)
  have hn_ne0 : n ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at h1n
    have hlt := (NAT_1.th13 ORDINAL1.empty_isNatural ORDINAL1.empty_isNatural).mpr
      (XXREAL_0.le_refl (nat_ext ∅ ORDINAL1.empty_isNatural))
    have h01 : XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one = FUNCT_3.one := by
      rw [XCMPLX_0.add_real (NUMBERS.th19 _ ORDINAL1.empty_isNatural) (NUMBERS.th19 _ one_isNat)]
      rw [ARYTM_0.add_comm (NUMBERS.th19 _ ORDINAL1.empty_isNatural) (NUMBERS.th19 _ one_isNat)]
      exact ARYTM_0.th11 (NUMBERS.th19 _ one_isNat) (NUMBERS.th19 _ ORDINAL1.empty_isNatural) rfl
    rw [h01] at hlt
    exact hlt.2 (XXREAL_0.th1 (nat_ext ∅ ORDINAL1.empty_isNatural) (nat_ext _ one_isNat) hlt.1 h1n)
  obtain ⟨k, hk, hnk⟩ := (NAT_1.th6 hnNat).resolve_left hn_ne0
  refine ⟨k, hk, hnk, ?_⟩
  have hlt_kn : XXREAL_0.lt k (XCMPLX_0.add k FUNCT_3.one) :=
    (NAT_1.th13 hk hk).mpr (XXREAL_0.le_refl (nat_ext k hk))
  rw [← hnk] at hlt_kn
  exact ⟨XXREAL_0.th2 (nat_ext k hk) (nat_ext n hnNat)
      (nat_ext _ (FINSEQ_1.len_isNatural hp)) hlt_kn.1 hnlen,
    fun hkeq => hlt_kn.2 (XXREAL_0.th1 (nat_ext k hk) (nat_ext n hnNat) hlt_kn.1 (hkeq ▸ hnlen))⟩

/-! ## Terms, Argument Sequences, and Induction Schemes (`Def1`–`Def4`, `Th1`–`Th10`) -/

/-- `MSATERM:def 1` — `S-Terms V = TS (DTConMSA V)`. -/
noncomputable def Terms (S : MSUALG_1.ManySortedSign.{u}) (V : TarskiSet.{u}) : TarskiSet.{u} :=
  DTCONSTR.TS (MSAFREE.DTConMSA S V)

/-- Cluster registration: `S-Terms V is non empty` for non-empty `S` and non-empty `V`. -/
theorem Terms_nonempty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) :
    Terms S V ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_empty hSne
  obtain ⟨v, hv⟩ := exists_mem_of_ne_empty (msNonEmpty_apply_ne hVms hVne hs)
  have hterm : TARSKI.pair v s ∈ LANG1.Terminals (MSAFREE.DTConMSA S V) :=
    (MSAFREE.th7 (t := ∅) hVms).2 s v hs hv
  have hm : TREES_4.rootTree (TARSKI.pair v s) ∈ Terms S V :=
    (DTCONSTR.def1 (dtConCarrier_ne_empty hSvoid V)).2.1 _ hterm
  intro h; rw [h] at hm; exact not_mem_empty _ hm

/-- `MSATERM` — `Term of S, V` mode: element of `S-Terms V`. -/
def isTerm (S : MSUALG_1.ManySortedSign.{u}) (V t : TarskiSet.{u}) : Prop :=
  t ∈ Terms S V

/-- Redefinition: `Sym(o, V)` is a `NonTerminal of DTConMSA V`. -/
theorem Sym_isNonTerminal {S : MSUALG_1.ManySortedSign.{u}}
    {V o : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier') :
    MSAFREE.Sym S o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S V) := by
  rw [((MSAFREE.th6 hVms).2.2 hVne).1]
  exact pair_mem_prod ho ((TARSKI.def1 _ _).mpr rfl)

/-- `MSATERM:def 2` — `ArgumentSeq of sy`: `SubtreeSeq of sy` in `DTConMSA V`. -/
def isArgumentSeq (S : MSUALG_1.ManySortedSign.{u}) (V sy a : TarskiSet.{u}) : Prop :=
  DTCONSTR.isSubtreeSeq (MSAFREE.DTConMSA S V) sy a

/-- Cluster registration: every `Term of S, V` is a finite decorated tree over `(DTConMSA S V).carrier`. -/
theorem isTerm_isFinTree {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u})) {V t : TarskiSet.{u}} (ht : isTerm S V t) :
    t ∈ TREES_3.FinTreesOf (MSAFREE.DTConMSA S V).carrier :=
  (DTCONSTR.def1 (dtConCarrier_ne_empty hSvoid V)).1 t ht

theorem isTerm_isDecoratedTree {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u})) {V t : TarskiSet.{u}} (ht : isTerm S V t) :
    TREES_2.isDecoratedTree t ∧ FINSET_1.isFinite (RELAT_1.dom t) := by
  have hf := isTerm_isFinTree hSvoid ht
  have ⟨hdt, hfin⟩ := TREES_3.def8_iff.mp hf
  exact ⟨hdt.1, hfin⟩


private theorem terms_finSeq_isDTreeYielding {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u})) {V a : TarskiSet.{u}}
    (ha : FINSEQ_1.isFinSequenceOf (Terms S V) a) :
    TREES_3.isDTreeYielding a :=
  fun _ hy => (TREES_3.def8_iff.mp (isTerm_isFinTree hSvoid (ha.2 _ hy))).1.1

private theorem subtree_empty {t : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t) :
    TREES_2.subtree t (∅ : TarskiSet.{u}) = t := by
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 ht.2
  have ⟨hsf, hsdom, hsapp⟩ := TREES_2.def10 ht h0
  have hdom_eq : RELAT_1.dom (TREES_2.subtree t ∅) = RELAT_1.dom t := by
    rw [hsdom]
    apply TARSKI.extensionality
    intro q
    constructor
    · intro hq
      have hq_nat := (FINSEQ_1.def11 _ _).mp (hsf.2.1.1 _ (hsdom.symm ▸ hq))
      have hq_mem := (TREES_1.def6 hq_nat).mp hq
      rwa [(FINSEQ_1.th34 hq_nat.1).2] at hq_mem
    · intro hq
      have hq_nat := (FINSEQ_1.def11 _ _).mp (ht.2.1.1 _ hq)
      exact (TREES_1.def6 hq_nat).mpr (by rwa [(FINSEQ_1.th34 hq_nat.1).2])
  exact FUNCT_1.th2 hsf.1 ht.1 hdom_eq fun q hq => by
    have hq_fs : FINSEQ_1.isFinSequence q := ((FINSEQ_1.def11 _ _).mp (ht.2.1.1 _ (hdom_eq ▸ hq))).1
    rw [hsapp q (hsdom ▸ hq), (FINSEQ_1.th34 hq_fs).2]

private theorem subtree_concat {t p q : TarskiSet.{u}} (ht : TREES_2.isDecoratedTree t)
    (hp : p ∈ RELAT_1.dom t) (hq : q ∈ RELAT_1.dom (TREES_2.subtree t p)) :
    TREES_2.subtree (TREES_2.subtree t p) q = TREES_2.subtree t (FINSEQ_1.concat p q) := by
  have ⟨hsp, hsp_dom, hsp_app⟩ := TREES_2.def10 ht hp
  have hp_nat := (FINSEQ_1.def11 _ _).mp (ht.2.1.1 _ hp)
  have hq_nat := (FINSEQ_1.def11 _ _).mp (hsp.2.1.1 _ hq)
  have hpq : FINSEQ_1.concat p q ∈ RELAT_1.dom t :=
    (TREES_1.def6 hq_nat).mp (hsp_dom ▸ hq)
  have ⟨h1, h1_dom, h1_app⟩ := TREES_2.def10 hsp hq
  have ⟨h2, h2_dom, h2_app⟩ := TREES_2.def10 ht hpq
  have hdom_eq : RELAT_1.dom (TREES_2.subtree (TREES_2.subtree t p) q) =
      RELAT_1.dom (TREES_2.subtree t (FINSEQ_1.concat p q)) := by
    rw [h1_dom, h2_dom]
    apply TARSKI.extensionality
    intro r
    constructor
    · intro hr
      have hr_nat := (FINSEQ_1.def11 _ _).mp (h1.2.1.1 _ (h1_dom.symm ▸ hr))
      have hqr : FINSEQ_1.concat q r ∈ RELAT_1.dom (TREES_2.subtree t p) :=
        (TREES_1.def6 hr_nat).mp hr
      have hqr_nat := (FINSEQ_1.def11 _ _).mp (hsp.2.1.1 _ hqr)
      have hpqr := (TREES_1.def6 hqr_nat).mp (hsp_dom ▸ hqr)
      rw [← FINSEQ_1.th32 hp_nat.1 hq_nat.1 hr_nat.1] at hpqr
      exact (TREES_1.def6 hr_nat).mpr hpqr
    · intro hr
      have hr_nat := (FINSEQ_1.def11 _ _).mp (h2.2.1.1 _ (h2_dom.symm ▸ hr))
      have hpqr := (TREES_1.def6 hr_nat).mp hr
      rw [FINSEQ_1.th32 hp_nat.1 hq_nat.1 hr_nat.1] at hpqr
      have hqr_nat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat q r) := by
        refine ⟨FINSEQ_1.concat_isFinSequence hq_nat.1 hr_nat.1, fun y hy => ?_⟩
        rw [FINSEQ_1.th31 hq_nat.1 hr_nat.1] at hy
        rcases (XBOOLE_0.def3 _ _ _).mp hy with hyq | hyr
        · exact hq_nat.2 y hyq
        · exact hr_nat.2 y hyr
      have hqr : FINSEQ_1.concat q r ∈ RELAT_1.dom (TREES_2.subtree t p) :=
        hsp_dom.symm ▸ (TREES_1.def6 hqr_nat).mpr hpqr
      exact (TREES_1.def6 hr_nat).mpr hqr
  exact FUNCT_1.th2 h1.1 h2.1 hdom_eq fun r hr => by
    have hr_nat := (FINSEQ_1.def11 _ _).mp (h1.2.1.1 _ hr)
    have hqr_sub : FINSEQ_1.concat q r ∈ TREES_1.subtree (RELAT_1.dom t) p :=
      hsp_dom ▸ (TREES_1.def6 hr_nat).mp (h1_dom ▸ hr)
    rw [h1_app r (h1_dom ▸ hr), hsp_app _ hqr_sub, h2_app r (h2_dom ▸ hdom_eq ▸ hr),
      FINSEQ_1.th32 hp_nat.1 hq_nat.1 hr_nat.1]

/-- `MSATERM:1` (`Th1`) — `[o, S.carrier]-tree a ∈ S-Terms V ∧ DTree-yielding a ↔ a is ArgumentSeq of Sym(o, V)`. -/
theorem th1 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o a : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier') (ha : FINSEQ_1.isFinSequence a) :
    (TREES_4.joinDTree (MSAFREE.Sym S o) a ∈ Terms S V ∧ TREES_3.isDTreeYielding a) ↔
      isArgumentSeq S V (MSAFREE.Sym S o) a := by
  have hGne := dtConCarrier_ne_empty hSvoid V
  have hnt : MSAFREE.Sym S o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S V) :=
    Sym_isNonTerminal hVms hVne ho
  constructor
  · rintro ⟨hmem, hdt⟩
    have hroot : FUNCT_1.apply (TREES_4.joinDTree (MSAFREE.Sym S o) a) (∅ : TarskiSet.{u}) =
        MSAFREE.Sym S o := (TREES_4.def4 ha hdt).2.2.1
    obtain ⟨p, hp_fs, heq, hder⟩ := DTCONSTR.th10 hGne hmem hnt hroot
    have hp_dt : TREES_3.isDTreeYielding p := terms_finSeq_isDTreeYielding hSvoid hp_fs
    have ⟨_, hpa⟩ := TREES_4.th15 ha hp_fs.1 hdt hp_dt heq
    rw [← hpa] at hp_fs hder
    exact ⟨hp_fs, hder⟩
  · rintro ⟨ha_fs, hder⟩
    have hdt : TREES_3.isDTreeYielding a := terms_finSeq_isDTreeYielding hSvoid ha_fs
    refine ⟨(DTCONSTR.def1 hGne).2.2.1 (MSAFREE.Sym S o) a
      (MSAFREE.Sym_mem_carrier ho) ha_fs hder, hdt⟩

/-- `MSATERM:sch 1` (`TermInd`) — structural induction on `Term of S, V`. -/
theorem sch_TermInd {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (P : TarskiSet.{u} → Prop)
    (hvar : ∀ s v, s ∈ S.carrier → v ∈ FUNCT_1.apply V s → P (TREES_4.rootTree (TARSKI.pair v s)))
    (hop : ∀ o p, o ∈ S.carrier' → isArgumentSeq S V (MSAFREE.Sym S o) p →
      (∀ t, t ∈ RELAT_1.rng p → P t) → P (TREES_4.joinDTree (MSAFREE.Sym S o) p))
    {t : TarskiSet.{u}} (ht : isTerm S V t) : P t := by
  have hGne := dtConCarrier_ne_empty hSvoid V
  refine DTCONSTR.sch_DTConstrInd hGne P ?_ ?_ t ht
  · intro s hs
    obtain ⟨so, hso, v, hv, rfl⟩ := (MSAFREE.th7 hVms).1 hs hVne
    exact hvar so v hso hv
  · intro nt p hnt hp_fs hder ih
    have hnt' : nt ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S V) :=
      (LANG1.def3 (MSAFREE.DTConMSA S V) nt).mpr
        ⟨hnt, TREES_3.roots p, TREES_3.roots_isFinSequence hp_fs.1, hder⟩
    have hnt_mem : nt ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
      (MSAFREE.th6 hVms).1 nt hnt'
    obtain ⟨o, sc, ho, hsc, rfl⟩ := (ZFMISC_1.def2 _ _ nt).mp hnt_mem
    rw [(TARSKI.def1 _ _).mp hsc] at hder ⊢
    exact hop o p ho ⟨hp_fs, hder⟩ ih

/-- `MSATERM` — `c-Term of A, V` mode: `Term of S, A.Sorts ∪ V`. -/
def isCTerm {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (V t : TarskiSet.{u}) : Prop :=
  isTerm S (PBOOLE.msUnion S.carrier A.Sorts V) t

/-- `MSATERM` — `ArgumentSeq of o, A, V` mode. -/
def isCTermArgumentSeq {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (V o a : TarskiSet.{u}) : Prop :=
  isArgumentSeq S (PBOOLE.msUnion S.carrier A.Sorts V) (MSAFREE.Sym S o) a

/-- `MSATERM:sch 2` (`CTermInd`) — structural induction on `c-Term of A, V`. -/
theorem sch_CTermInd {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V : TarskiSet.{u}} (_hVms : PBOOLE.isManySortedSet S.carrier V)
    (P : TarskiSet.{u} → Prop)
    (hconst : ∀ s x, s ∈ S.carrier → x ∈ FUNCT_1.apply A.Sorts s →
      P (TREES_4.rootTree (TARSKI.pair x s)))
    (hvar : ∀ s v, s ∈ S.carrier → v ∈ FUNCT_1.apply V s →
      P (TREES_4.rootTree (TARSKI.pair v s)))
    (hop : ∀ o p, o ∈ S.carrier' → isCTermArgumentSeq A V o p →
      (∀ t, t ∈ RELAT_1.rng p → P t) → P (TREES_4.joinDTree (MSAFREE.Sym S o) p))
    {t : TarskiSet.{u}} (ht : isCTerm A V t) : P t := by
  have hUms := msUnion_isManySortedSet S.carrier A.Sorts V
  have hUne := msUnion_isNonEmpty (Y := V) A.sorts_ms hAne
  refine sch_TermInd hSvoid hUms hUne P ?_ hop ht
  intro s x hs hx
  rw [PBOOLE.def4 hs] at hx
  rcases (XBOOLE_0.def3 _ _ _).mp hx with hxA | hxV
  · exact hconst s x hs hxA
  · exact hvar s x hs hxV

/-- `MSATERM:2` (`Th2`) — root label of a `Term of S, V` is either `[v, s]` or in `[:S.carrier', {S.carrier}:]`. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t : TarskiSet.{u}} (_hVms : PBOOLE.isManySortedSet S.carrier V)
    (_hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t) :
    (∃ s v, s ∈ S.carrier ∧ v ∈ FUNCT_1.apply V s ∧
      FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair v s) ∨
    FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) := by
  have hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ (MSAFREE.DTConMSA S V).carrier := by
    have hft := isTerm_isFinTree hSvoid ht
    have hdt := (TREES_3.def8_iff.mp hft).1
    exact hdt.2 _ ((FUNCT_1.def3 hdt.1.1.2).mpr ⟨∅, TREES_1.th22 hdt.1.2, rfl⟩)
  rcases (XBOOLE_0.def3 _ _ _).mp hroot with hnt | hterm
  · exact Or.inr hnt
  · left
    obtain ⟨s, hs, v, hv, heq⟩ := MSAFREE.Union_coprod_mem.mp hterm
    exact ⟨s, v, hs, hv, heq⟩

/-- `MSATERM:3` (`Th3`) — root label of a `c-Term of A, V`. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V t : TarskiSet.{u}} (ht : isCTerm A V t) :
    (∃ s x, s ∈ S.carrier ∧ x ∈ FUNCT_1.apply A.Sorts s ∧
      FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair x s) ∨
    (∃ s v, s ∈ S.carrier ∧ v ∈ FUNCT_1.apply V s ∧
      FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair v s) ∨
    FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) := by
  have hUms := msUnion_isManySortedSet S.carrier A.Sorts V
  have hUne := msUnion_isNonEmpty (Y := V) A.sorts_ms hAne
  rcases th2 hSvoid hUms hUne ht with ⟨s, x, hs, hx, heq⟩ | hnt
  · rw [PBOOLE.def4 hs] at hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hxA | hxV
    · exact Or.inl ⟨s, x, hs, hxA, heq⟩
    · exact Or.inr (Or.inl ⟨s, x, hs, hxV, heq⟩)
  · exact Or.inr (Or.inr hnt)

/-- `MSATERM:4` (`Th4`) — `root-tree [v, s] is Term of S, V`. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V s v : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s) :
    isTerm S V (TREES_4.rootTree (TARSKI.pair v s)) :=
  (DTCONSTR.def1 (dtConCarrier_ne_empty hSvoid V)).2.1 _ ((MSAFREE.th7 (t := ∅) hVms).2 s v hs hv)

/-- `MSATERM:5` (`Th5`) — `t.{} = [v, s] → t = root-tree [v, s]`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t s v : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (ht : isTerm S V t) (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s)
    (hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair v s) :
    t = TREES_4.rootTree (TARSKI.pair v s) :=
  DTCONSTR.th9 (dtConCarrier_ne_empty hSvoid V) ht ((MSAFREE.th7 (t := ∅) hVms).2 s v hs hv) hroot

/-- `MSATERM:6` (`Th6`) — `x ∈ A.Sorts.s → root-tree [x, s] is c-Term of A, V`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V s x : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s) :
    isCTerm A V (TREES_4.rootTree (TARSKI.pair x s)) :=
  th4 hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V) hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))

/-- `MSATERM:7` (`Th7`) — `t.{} = [x, s] → t = root-tree [x, s]` for `c-Term`. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t s x : TarskiSet.{u}}
    (ht : isCTerm A V t) (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s)
    (hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair x s) :
    t = TREES_4.rootTree (TARSKI.pair x s) :=
  th5 hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V) ht hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)) hroot

/-- `MSATERM:8` (`Th8`) — `v ∈ V.s → root-tree [v, s] is c-Term of A, V`. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V s v : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s) :
    isCTerm A V (TREES_4.rootTree (TARSKI.pair v s)) :=
  th4 hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V) hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv))

/-- `MSATERM:9` (`Th9`) — `t.{} = [v, s] → t = root-tree [v, s]` for `c-Term`. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t s v : TarskiSet.{u}}
    (ht : isCTerm A V t) (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s)
    (hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair v s) :
    t = TREES_4.rootTree (TARSKI.pair v s) :=
  th5 hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V) ht hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)) hroot

/-- `MSATERM:10` (`Th10`) — `t.{} = [o, S.carrier] → ∃ a, a is ArgumentSeq of Sym(o, V) ∧ t = Sym(o, V)-tree a`. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t o : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t) (ho : o ∈ S.carrier')
    (hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) = MSAFREE.Sym S o) :
    ∃ a, isArgumentSeq S V (MSAFREE.Sym S o) a ∧ t = TREES_4.joinDTree (MSAFREE.Sym S o) a := by
  obtain ⟨a, ha_fs, heq, hder⟩ := DTCONSTR.th10 (dtConCarrier_ne_empty hSvoid V) ht
    (Sym_isNonTerminal hVms hVne ho) hroot
  exact ⟨a, ⟨ha_fs, hder⟩, heq⟩

/-- `MSATERM:def 3` — `x-term(A, V) = root-tree [x, s]`. -/
noncomputable def constTerm (s x : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_4.rootTree (TARSKI.pair x s)

/-- `MSATERM:def 4` — `v-term A = root-tree [v, s]`. -/
noncomputable def varTerm (s v : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_4.rootTree (TARSKI.pair v s)

/-- Redefinition: `sy-tree p` is a `Term of S, V` when `p` is an `ArgumentSeq of sy`. -/
theorem symTree_isTerm {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V sy p : TarskiSet.{u}} (hsy : sy ∈ (MSAFREE.DTConMSA S V).carrier)
    (hp : isArgumentSeq S V sy p) :
    isTerm S V (TREES_4.joinDTree sy p) :=
  (DTCONSTR.def1 (dtConCarrier_ne_empty hSvoid V)).2.2.1 sy p hsy hp.1 hp.2

/-- `MSATERM:sch 3` (`TermInd2`) — structural induction on `c-Term of A, V` using `constTerm` and `varTerm`. -/
theorem sch_TermInd2 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (P : TarskiSet.{u} → Prop)
    (hconst : ∀ s x, s ∈ S.carrier → x ∈ FUNCT_1.apply A.Sorts s → P (constTerm s x))
    (hvar : ∀ s v, s ∈ S.carrier → v ∈ FUNCT_1.apply V s → P (varTerm s v))
    (hop : ∀ o p, o ∈ S.carrier' → isCTermArgumentSeq A V o p →
      (∀ t, t ∈ RELAT_1.rng p → P t) → P (TREES_4.joinDTree (MSAFREE.Sym S o) p))
    {t : TarskiSet.{u}} (ht : isCTerm A V t) : P t :=
  sch_CTermInd hSvoid hAne hVms P hconst hvar hop ht

/-! ## Sort of a Term (`Def5`, `Th11`–`Th20`) -/

/-- `MSATERM:11` (`Th11`) — every `Term of S, V` belongs to `FreeSort(V, s)` for some `s ∈ S.carrier`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t) :
    ∃ s, s ∈ S.carrier ∧ t ∈ MSAFREE.FreeSortAt S V s := by
  rcases th2 hSvoid hVms hVne ht with ⟨s, v, hs, hv, hroot⟩ | hnt
  · exact ⟨s, hs, MSAFREE.FreeSortAt_mem.mpr ⟨ht, Or.inl ⟨v, hv, hroot⟩⟩⟩
  · obtain ⟨o, sc, ho, hsc, hroot⟩ := (ZFMISC_1.def2 _ _ _).mp hnt
    rw [(TARSKI.def1 _ _).mp hsc] at hroot
    have hrs : MSUALG_1.theResultSortOf S o ∈ S.carrier :=
      FUNCT_2.th5 S.resultSort_fn hSne ho
    exact ⟨MSUALG_1.theResultSortOf S o, hrs,
      MSAFREE.FreeSortAt_mem.mpr ⟨ht, Or.inr ⟨o, ho, hroot, rfl⟩⟩⟩

/-- `MSATERM:12` (`Th12`) — `FreeSort(V, s) ⊆ S-Terms V`. -/
theorem th12 (S : MSUALG_1.ManySortedSign.{u}) (V s : TarskiSet.{u}) :
    MSAFREE.FreeSortAt S V s ⊆ Terms S V :=
  MSAFREE.FreeSortAt_subset S V s

/-- `MSATERM:13` (`Th13`) — `S-Terms V = Union (FreeSort V)`. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) :
    Terms S V = CARD_3.Union (MSAFREE.FreeSort S V) := by
  have hfs := MSAFREE.FreeSort_isManySortedSet S V
  apply eq_of_mem; intro t
  rw [CARD_3.Union, TARSKI.def4]
  constructor
  · intro ht
    obtain ⟨s, hs, hts⟩ := th11 hSne hSvoid hVms hVne ht
    refine ⟨MSAFREE.FreeSortAt S V s, hts, ?_⟩
    exact (FUNCT_1.def3 hfs.1.2).mpr ⟨s, hfs.2.symm ▸ hs, (MSAFREE.FreeSort_apply hs).symm⟩
  · rintro ⟨Y, htY, hYr⟩
    rcases (FUNCT_1.def3 hfs.1.2).mp hYr with ⟨s, hs, rfl⟩
    rw [hfs.2] at hs
    rw [MSAFREE.FreeSort_apply hs] at htY
    exact th12 S V s t htY

theorem theSortOf_unique {S : MSUALG_1.ManySortedSign.{u}} {V t s1 s2 : TarskiSet.{u}}
    (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (h1 : t ∈ MSAFREE.FreeSortAt S V s1) (h2 : t ∈ MSAFREE.FreeSortAt S V s2) :
    s1 = s2 := by
  have ⟨_, hc1⟩ := MSAFREE.FreeSortAt_mem.mp h1
  have ⟨_, hc2⟩ := MSAFREE.FreeSortAt_mem.mp h2
  rcases hc1 with ⟨x1, _, hr1⟩ | ⟨o1, _, hr1, hrs1⟩ <;>
  rcases hc2 with ⟨x2, _, hr2⟩ | ⟨o2, _, hr2, hrs2⟩
  · exact (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).2
  · exact absurd (hr1.symm.trans hr2) (pair_sym_ne_var hs1)
  · exact absurd (hr2.symm.trans hr1) (pair_sym_ne_var hs2)
  · have ho : o1 = o2 := (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).1
    rw [← hrs1, ← hrs2, ho]

/-- `MSATERM:def 5` — `the_sort_of t`, the unique sort `s` such that `t ∈ FreeSort(V, s)`. -/
noncomputable def theSortOf (S : MSUALG_1.ManySortedSign.{u}) (V t : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ s, s ∈ S.carrier ∧ t ∈ MSAFREE.FreeSortAt S V s then Classical.choose h else ∅

theorem def5 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t) :
    theSortOf S V t ∈ S.carrier ∧ t ∈ MSAFREE.FreeSortAt S V (theSortOf S V t) := by
  have hex := th11 hSne hSvoid hVms hVne ht
  simp only [theSortOf, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem theSortOf_eq {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t s : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t)
    (hs : s ∈ S.carrier) (hts : t ∈ MSAFREE.FreeSortAt S V s) :
    theSortOf S V t = s := by
  have ⟨h1, h2⟩ := def5 hSne hSvoid hVms hVne ht
  exact theSortOf_unique h1 hs h2 hts

/-- `MSATERM:14` (`Th14`) — `t = root-tree [v, s] → the_sort_of t = s`. -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t s v : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s)
    (ht : t = TREES_4.rootTree (TARSKI.pair v s)) :
    theSortOf S V t = s := by
  subst ht
  have hterm := th4 hSvoid hVms hs hv
  exact theSortOf_eq hSne hSvoid hVms hVne hterm hs
    (MSAFREE.FreeSortAt_mem.mpr ⟨hterm, Or.inl ⟨v, hv, (TREES_4.th3 _).2⟩⟩)

/-- `MSATERM:15` (`Th15`) — `t = root-tree [x, s] → the_sort_of t = s` for `c-Term`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V t s x : TarskiSet.{u}} (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s)
    (ht : t = TREES_4.rootTree (TARSKI.pair x s)) :
    theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) t = s :=
  th14 hSne hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V)
    (msUnion_isNonEmpty A.sorts_ms hAne) hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)) ht

/-- `MSATERM:16` (`Th16`) — `t = root-tree [v, s] → the_sort_of t = s` for `c-Term`. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V t s v : TarskiSet.{u}} (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s)
    (ht : t = TREES_4.rootTree (TARSKI.pair v s)) :
    theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) t = s :=
  th14 hSne hSvoid (msUnion_isManySortedSet S.carrier A.Sorts V)
    (msUnion_isNonEmpty A.sorts_ms hAne) hs
    (by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)) ht

/-- `MSATERM:17` (`Th17`) — `t.{} = [o, S.carrier] → the_sort_of t = the_result_sort_of o`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t o : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t) (ho : o ∈ S.carrier')
    (hroot : FUNCT_1.apply t (∅ : TarskiSet.{u}) = MSAFREE.Sym S o) :
    theSortOf S V t = MSUALG_1.theResultSortOf S o :=
  theSortOf_eq hSne hSvoid hVms hVne ht (FUNCT_2.th5 S.resultSort_fn hSne ho)
    (MSAFREE.FreeSortAt_mem.mpr ⟨ht, Or.inr ⟨o, ho, hroot, rfl⟩⟩)

/-- `MSATERM:18` (`Th18`) — `the_sort_of (x-term(A, V)) = s`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V s x : TarskiSet.{u}} (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s) :
    theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) (constTerm s x) = s :=
  th15 hSne hSvoid hAne hs hx rfl

/-- `MSATERM:19` (`Th19`) — `the_sort_of (v-term A) = s`. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSAFREE.isNonEmptyMS A.Sorts)
    {V s v : TarskiSet.{u}} (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s) :
    theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) (varTerm s v) = s :=
  th16 hSne hSvoid hAne hs hv rfl

/-- `MSATERM:20` (`Th20`) — `the_sort_of (Sym(o, V)-tree p) = the_result_sort_of o`. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o p : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier')
    (hp : isArgumentSeq S V (MSAFREE.Sym S o) p) :
    theSortOf S V (TREES_4.joinDTree (MSAFREE.Sym S o) p) = MSUALG_1.theResultSortOf S o := by
  have ht := symTree_isTerm hSvoid (MSAFREE.Sym_mem_carrier ho) hp
  have hdt : TREES_3.isDTreeYielding p := terms_finSeq_isDTreeYielding hSvoid hp.1
  exact th17 hSne hSvoid hVms hVne ht ho (TREES_4.def4 hp.1.1 hdt).2.2.1

/-! ## Argument Sequences (`Th21`–`Th27`) -/

/-- `MSATERM:21` (`Th21`) — `a is ArgumentSeq of Sym(o, V) ↔ Sym(o, V) ==> roots a`. -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}}
    {V o a : TarskiSet.{u}} (ha : FINSEQ_1.isFinSequenceOf (Terms S V) a) :
    isArgumentSeq S V (MSAFREE.Sym S o) a ↔
      LANG1.symDerives (MSAFREE.DTConMSA S V) (MSAFREE.Sym S o) (TREES_3.roots a) :=
  ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- `MSATERM:22` (`Th22`) — `len a = len (the_arity_of o) ∧ dom a = dom (the_arity_of o) ∧ ∀ i ∈ dom a, a.i is Term`. -/
private theorem roots_dom_apply {p : TarskiSet.{u}} :
    RELAT_1.dom (TREES_3.roots p) = RELAT_1.dom p ∧
    ∀ i, i ∈ RELAT_1.dom p → FUNCT_1.apply (TREES_3.roots p) i = FUNCT_1.apply (FUNCT_1.apply p i) ∅ := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => FUNCT_1.apply (FUNCT_1.apply p i) ∅))
  change FUNCT_1.isFunction (TREES_3.roots p) ∧ RELAT_1.dom (TREES_3.roots p) = RELAT_1.dom p ∧
    ∀ i, i ∈ RELAT_1.dom p → FUNCT_1.apply (TREES_3.roots p) i = FUNCT_1.apply (FUNCT_1.apply p i) ∅ at hspec
  exact ⟨hspec.2.1, hspec.2.2⟩

private theorem roots_mem_finSeqs {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u})) {V a : TarskiSet.{u}}
    (ha : FINSEQ_1.isFinSequenceOf (Terms S V) a) :
    TREES_3.roots a ∈ FINSEQ_1.finSeqs (MSAFREE.dtConCarrier S V) := by
  have hroots_fs := TREES_3.roots_isFinSequence ha.1
  refine (FINSEQ_1.def11 _ _).mpr ⟨hroots_fs, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hroots_fs.1.2).mp hy with ⟨i, hi, rfl⟩
  rw [roots_dom_apply.1] at hi
  rw [roots_dom_apply.2 i hi]
  have ht : isTerm S V (FUNCT_1.apply a i) := ha.2 _ ((FUNCT_1.def3 ha.1.1.2).mpr ⟨i, hi, rfl⟩)
  have hdt := (TREES_3.def8_iff.mp (isTerm_isFinTree hSvoid ht)).1
  exact hdt.2 _ ((FUNCT_1.def3 hdt.1.1.2).mpr ⟨∅, TREES_1.th22 hdt.1.2, rfl⟩)

theorem th22 {S : MSUALG_1.ManySortedSign.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o a : TarskiSet.{u}} (_hVms : PBOOLE.isManySortedSet S.carrier V)
    (ho : o ∈ S.carrier') (ha : isArgumentSeq S V (MSAFREE.Sym S o) a) :
    FINSEQ_1.len a = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
    RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
    ∀ i, i ∈ RELAT_1.dom a → isTerm S V (FUNCT_1.apply a i) := by
  have har : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (FUNCT_2.th5 S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier) ho)
  have hrel : TARSKI.pair (MSAFREE.Sym S o) (TREES_3.roots a) ∈ MSAFREE.REL S V :=
    (LANG1.def1 (MSAFREE.DTConMSA S V) _ _).mp ha.2
  have ⟨hlen_roots, _⟩ := (MSAFREE.th5 ho (roots_mem_finSeqs hSvoid ha.1)).mp hrel
  have hroots_fs := TREES_3.roots_isFinSequence ha.1.1
  have hlen_eq : FINSEQ_1.len a = FINSEQ_1.len (MSUALG_1.theArityOf S o) := by
    have h1 : FINSEQ_1.len (TREES_3.roots a) = FINSEQ_1.len a := by
      have hseg : FINSEQ_1.Seg (FINSEQ_1.len (TREES_3.roots a)) = FINSEQ_1.Seg (FINSEQ_1.len a) := by
        rw [FINSEQ_1.def3 hroots_fs, FINSEQ_1.def3 ha.1.1, roots_dom_apply.1]
      exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hroots_fs) (FINSEQ_1.len_isNatural ha.1.1) hseg
    rw [← h1]; exact hlen_roots
  have hdom_eq : RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    rw [← FINSEQ_1.def3 ha.1.1, ← FINSEQ_1.def3 har.1, hlen_eq]
  refine ⟨hlen_eq, hdom_eq, fun i hi => ha.1.2 _ ((FUNCT_1.def3 ha.1.1.1.2).mpr ⟨i, hi, rfl⟩)⟩

/-- `MSATERM:23` (`Th23`) — for `a : ArgumentSeq of Sym(o, V)` and `i ∈ dom a`, `the_sort_of (a.i) = (the_arity_of o).i`. -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o a i t : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier')
    (ha : isArgumentSeq S V (MSAFREE.Sym S o) a) (hi : i ∈ RELAT_1.dom a)
    (ht_eq : t = FUNCT_1.apply a i) :
    theSortOf S V t = FUNCT_1.apply (MSUALG_1.theArityOf S o) i := by
  have ⟨_, hdom_eq, hmem⟩ := th22 hSne hSvoid hVms ho ha
  have ht : isTerm S V t := ht_eq ▸ hmem i hi
  have har : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (FUNCT_2.th5 S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier) ho)
  have hi_ar : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_eq ▸ hi
  have hsi : FUNCT_1.apply (MSUALG_1.theArityOf S o) i ∈ S.carrier :=
    har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨i, hi_ar, rfl⟩)
  have hrel : TARSKI.pair (MSAFREE.Sym S o) (TREES_3.roots a) ∈ MSAFREE.REL S V :=
    (LANG1.def1 (MSAFREE.DTConMSA S V) _ _).mp ha.2
  have h5 := ((MSAFREE.th5 ho (roots_mem_finSeqs hSvoid ha.1)).mp hrel).2 i (roots_dom_apply.1.symm ▸ hi)
  have hroots_eq : FUNCT_1.apply (TREES_3.roots a) i = FUNCT_1.apply t (∅ : TarskiSet.{u}) := by
    rw [ht_eq]; exact roots_dom_apply.2 i hi
  rw [hroots_eq] at h5
  rcases th2 hSvoid hVms hVne ht with ⟨s, v, hs, hv, hroot⟩ | hnt
  · have huc : FUNCT_1.apply t ∅ ∈ CARD_3.Union (MSAFREE.coprod S.carrier V) :=
      MSAFREE.Union_coprod_mem.mpr ⟨s, hs, v, hv, hroot⟩
    have hcop := h5.2 huc
    rw [hroot] at hcop
    obtain ⟨v', hv', heq⟩ := MSAFREE.coprodAt_mem.mp hcop
    have ⟨rfl, hs_eq⟩ := TARSKI.pair_inj.mp heq
    rw [← hs_eq]
    exact th14 hSne hSvoid hVms hVne hs hv (th5 hSvoid hVms ht hs hv hroot)
  · obtain ⟨o1, sc, ho1, hsc, hroot⟩ := (ZFMISC_1.def2 _ _ _).mp hnt
    rw [(TARSKI.def1 _ _).mp hsc] at hroot
    have hrs := h5.1 hnt o1 ho1 hroot.symm
    rw [← hrs]
    exact th17 hSne hSvoid hVms hVne ht ho1 hroot

/-- `MSATERM:24` (`Th24`) — characterization of `ArgumentSeq of Sym(o, V)` from length and sorts. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o a : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier')
    (ha : FINSEQ_1.isFinSequence a)
    (hlen : FINSEQ_1.len a = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∨
            RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hsorts : ∀ i, i ∈ RELAT_1.dom a →
      ∃ t, t = FUNCT_1.apply a i ∧ isTerm S V t ∧
        theSortOf S V t = FUNCT_1.apply (MSUALG_1.theArityOf S o) i) :
    isArgumentSeq S V (MSAFREE.Sym S o) a := by
  have har : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (FUNCT_2.th5 S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier) ho)
  have hdom_eq : RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    rcases hlen with hl | hd
    · rw [← FINSEQ_1.def3 ha, ← FINSEQ_1.def3 har.1, hl]
    · exact hd
  have ha_fs : FINSEQ_1.isFinSequenceOf (Terms S V) a := by
    refine ⟨ha, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 ha.1.2).mp hy with ⟨i, hi, rfl⟩
    obtain ⟨t, rfl, ht, _⟩ := hsorts i hi
    exact ht
  have hroots_fs := TREES_3.roots_isFinSequence ha
  have hroots_len : FINSEQ_1.len (TREES_3.roots a) = FINSEQ_1.len (MSUALG_1.theArityOf S o) := by
    have hseg : FINSEQ_1.Seg (FINSEQ_1.len (TREES_3.roots a)) =
        FINSEQ_1.Seg (FINSEQ_1.len (MSUALG_1.theArityOf S o)) := by
      rw [FINSEQ_1.def3 hroots_fs, FINSEQ_1.def3 har.1, roots_dom_apply.1, hdom_eq]
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hroots_fs) (FINSEQ_1.len_isNatural har.1) hseg
  refine ⟨ha_fs, (LANG1.def1 (MSAFREE.DTConMSA S V) _ _).mpr ?_⟩
  refine (MSAFREE.th5 ho (roots_mem_finSeqs hSvoid ha_fs)).mpr ⟨hroots_len, fun i hi => ?_⟩
  rw [roots_dom_apply.1] at hi
  obtain ⟨t, ht_eq, ht, hsort⟩ := hsorts i hi
  have hroots_i : FUNCT_1.apply (TREES_3.roots a) i = FUNCT_1.apply t (∅ : TarskiSet.{u}) := by
    rw [ht_eq]; exact roots_dom_apply.2 i hi
  rw [hroots_i]
  constructor
  · intro _ o1 ho1 heq
    rw [← hsort]
    exact (th17 hSne hSvoid hVms hVne ht ho1 heq.symm).symm
  · intro huc
    obtain ⟨s, hs, v, hv, hroot⟩ := MSAFREE.Union_coprod_mem.mp huc
    have hts : theSortOf S V t = s := th14 hSne hSvoid hVms hVne hs hv (th5 hSvoid hVms ht hs hv hroot)
    rw [← hsort, hts, hroot]
    exact MSAFREE.coprodAt_mem.mpr ⟨v, hv, rfl⟩

/-- `MSATERM:25` (`Th25`) — same as `th24` for `a : FinSequence of S-Terms V`. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o a : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ho : o ∈ S.carrier')
    (ha : FINSEQ_1.isFinSequenceOf (Terms S V) a)
    (hlen : FINSEQ_1.len a = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∨
            RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hsorts : ∀ i, i ∈ RELAT_1.dom a →
      theSortOf S V (FUNCT_1.apply a i) = FUNCT_1.apply (MSUALG_1.theArityOf S o) i) :
    isArgumentSeq S V (MSAFREE.Sym S o) a :=
  th24 hSne hSvoid hVms hVne ho ha.1 hlen (fun i hi =>
    ⟨FUNCT_1.apply a i, rfl, ha.2 _ ((FUNCT_1.def3 ha.1.1.2).mpr ⟨i, hi, rfl⟩), hsorts i hi⟩)

/-- `MSATERM:26` (`Th26`) — monotonicity: `V1 ⊆ V2 → Term of S, V1 → Term of S, V2`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V1 V2 t : TarskiSet.{u}}
    (hV1ms : PBOOLE.isManySortedSet S.carrier V1) (hV1ne : MSAFREE.isNonEmptyMS V1)
    (hV2ms : PBOOLE.isManySortedSet S.carrier V2) (hV2ne : MSAFREE.isNonEmptyMS V2)
    (hsub : PBOOLE.msSub S.carrier V1 V2) (ht : isTerm S V1 t) :
    isTerm S V2 t := by
  have hgen : isTerm S V2 t ∧ theSortOf S V2 t = theSortOf S V1 t := by
    refine sch_TermInd hSvoid hV1ms hV1ne
      (fun u => isTerm S V2 u ∧ theSortOf S V2 u = theSortOf S V1 u) ?_ ?_ ht
    · intro s v hs hv
      have hv2 : v ∈ FUNCT_1.apply V2 s := hsub s hs v hv
      refine ⟨th4 hSvoid hV2ms hs hv2, ?_⟩
      rw [th14 hSne hSvoid hV2ms hV2ne hs hv2 rfl, th14 hSne hSvoid hV1ms hV1ne hs hv rfl]
    · intro o p ho hp ih
      have ⟨hlen, hdom, _⟩ := th22 hSne hSvoid hV1ms ho hp
      have hp2 : isArgumentSeq S V2 (MSAFREE.Sym S o) p := by
        refine th24 hSne hSvoid hV2ms hV2ne ho hp.1.1 (Or.inl hlen) fun i hi => ?_
        have hmem : FUNCT_1.apply p i ∈ RELAT_1.rng p :=
          (FUNCT_1.def3 hp.1.1.1.2).mpr ⟨i, hi, rfl⟩
        have ⟨ht2, hsort2⟩ := ih _ hmem
        refine ⟨FUNCT_1.apply p i, rfl, ht2, ?_⟩
        rw [hsort2]
        exact th23 hSne hSvoid hV1ms hV1ne ho hp hi rfl
      refine ⟨symTree_isTerm hSvoid (MSAFREE.Sym_mem_carrier ho) hp2, ?_⟩
      rw [th20 hSne hSvoid hV2ms hV2ne ho hp2, th20 hSne hSvoid hV1ms hV1ne ho hp]
  exact hgen.1

/-- `MSATERM:27` (`Th27`) — every `Term of S, V` is a `c-Term of A, V`. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet S.carrier V) (hVne : MSAFREE.isNonEmptyMS V)
    (ht : isTerm S V t) :
    isCTerm A V t := by
  have hUms := msUnion_isManySortedSet S.carrier A.Sorts V
  have hUne : MSAFREE.isNonEmptyMS (PBOOLE.msUnion S.carrier A.Sorts V) := by
    intro hmem
    rcases (FUNCT_1.def3 hUms.1.2).mp hmem with ⟨s, hs, h0⟩
    rw [hUms.2] at hs; rw [PBOOLE.def4 hs] at h0
    obtain ⟨v, hv⟩ := exists_mem_of_ne_empty (msNonEmpty_apply_ne hVms hVne hs)
    have hvu : v ∈ FUNCT_1.apply A.Sorts s ∪ FUNCT_1.apply V s := (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)
    rw [← h0] at hvu; exact not_mem_empty v hvu
  exact th26 hSne hSvoid hVms hVne hUms hUne
    (fun s hs x hx => by rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) ht

/-! ## Compound Terms and Subtrees (`Def6`–`Def7`, `Th28`–`Th29`) -/

/-- `MSATERM:def 6` — `CompoundTerm of S, V`: a term whose root label is an operation symbol `[o, S.carrier]`. -/
def isCompoundTerm (S : MSUALG_1.ManySortedSign.{u}) (V t : TarskiSet.{u}) : Prop :=
  isTerm S V t ∧
  FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier)

/-- `MSATERM:def 7` — `SetWithCompoundTerm of S, V`: a non-empty subset of `S-Terms V` containing a compound term. -/
def isSetWithCompoundTerm (S : MSUALG_1.ManySortedSign.{u}) (V X : TarskiSet.{u}) : Prop :=
  X ≠ (∅ : TarskiSet.{u}) ∧ X ⊆ Terms S V ∧ ∃ t, t ∈ X ∧ isCompoundTerm S V t

/-- `MSATERM:28` (`Th28`) — `t is not root → t is CompoundTerm of S, V`. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t)
    (hnr : ¬ TREES_9.isRoot t) :
    isCompoundTerm S V t := by
  refine ⟨ht, ?_⟩
  rcases th2 hSvoid hVms hVne ht with ⟨s, v, hs, hv, hroot⟩ | hnt
  · exfalso
    have heq := th5 hSvoid hVms ht hs hv hroot
    rw [heq] at hnr
    exact hnr ((TREES_9.isRoot_iff_rootTree (TREES_4.rootTree_isDecoratedTree _)).mpr ⟨TARSKI.pair v s, rfl⟩)
  · exact hnt

/-- `MSATERM:29` (`Th29`) — every subtree `t | p` of a `Term of S, V` is a `Term of S, V`. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V t p : TarskiSet.{u}} (hVms : PBOOLE.isManySortedSet S.carrier V)
    (hVne : MSAFREE.isNonEmptyMS V) (ht : isTerm S V t)
    (hp : p ∈ RELAT_1.dom t) :
    isTerm S V (TREES_2.subtree t p) := by
  have hgen : ∀ q, q ∈ RELAT_1.dom t → isTerm S V (TREES_2.subtree t q) := by
    refine sch_TermInd hSvoid hVms hVne
      (fun u => ∀ q, q ∈ RELAT_1.dom u → isTerm S V (TREES_2.subtree u q)) ?_ ?_ ht
    · intro s v hs hv q hq
      rw [(TREES_4.th3 (TARSKI.pair v s)).1, TREES_1.th29, TARSKI.def1] at hq
      rw [hq, subtree_empty (TREES_4.rootTree_isDecoratedTree _)]
      exact th4 hSvoid hVms hs hv
    · intro o a ho ha ih q hq
      have hdt : TREES_3.isDTreeYielding a := terms_finSeq_isDTreeYielding hSvoid ha.1
      have hdef4 := TREES_4.def4 (x := MSAFREE.Sym S o) ha.1.1 hdt
      by_cases hq0 : q = (∅ : TarskiSet.{u})
      · rw [hq0, subtree_empty hdef4.1]
        exact symTree_isTerm hSvoid (MSAFREE.Sym_mem_carrier ho) ha
      · rw [hdef4.2.1] at hq
        have hdoms := TREES_3.doms_isFinSequence ha.1.1 hdt
        rcases (TREES_3.def15 hdoms.1 hdoms.2 q).mp hq with rfl | ⟨k, r, hk, hlt, hr, rfl⟩
        · exact absurd rfl hq0
        · have hlen_doms : FINSEQ_1.len (FUNCT_6.doms a) = FINSEQ_1.len a := by
            have hseg : FINSEQ_1.Seg (FINSEQ_1.len (FUNCT_6.doms a)) = FINSEQ_1.Seg (FINSEQ_1.len a) := by
              rw [FINSEQ_1.def3 hdoms.1, FINSEQ_1.def3 ha.1.1, (TREES_3.th37 ha.1.1.1 hdt).1]
            exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hdoms.1) (FINSEQ_1.len_isNatural ha.1.1) hseg
          rw [hlen_doms] at hlt
          have hk1_dom : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom a := by
            rw [← FINSEQ_1.def3 ha.1.1]
            have hadd_comm : XCMPLX_0.add k FUNCT_3.one = XCMPLX_0.add FUNCT_3.one k := by
              rw [XCMPLX_0.add_real (NUMBERS.th19 _ hk) (NUMBERS.th19 _ one_isNat),
                  XCMPLX_0.add_real (NUMBERS.th19 _ one_isNat) (NUMBERS.th19 _ hk)]
              exact ARYTM_0.add_comm (NUMBERS.th19 _ hk) (NUMBERS.th19 _ one_isNat)
            have h1le : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) :=
              hadd_comm ▸ NAT_1.th11 one_isNat hk
            have hlen_ne0 : FINSEQ_1.len a ≠ (∅ : TarskiSet.{u}) := by
              intro h0; rw [h0] at hlt
              have h0le := NAT_1.th2 hk
              exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (NUMBERS.th19 _ hk))
                (XXREAL_0.real_isExtReal (NUMBERS.th19 _ ORDINAL1.empty_isNatural)) hlt.1 h0le)
            obtain ⟨m, hm, hlen_m⟩ := (NAT_1.th6 (FINSEQ_1.len_isNatural ha.1.1)).resolve_left hlen_ne0
            have hkm : XXREAL_0.le k m := (NAT_1.th13 hk hm).mp (hlen_m ▸ hlt)
            have hk1_le : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len a) := by
              rw [hlen_m]
              exact (XREAL_1.th6 (NUMBERS.th19 _ hk) (NUMBERS.th19 _ hm)
                (NUMBERS.th19 _ one_isNat)).mp hkm
            exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr ⟨h1le, hk1_le⟩
          have hak_dt : TREES_2.isDecoratedTree (FUNCT_1.apply a (XCMPLX_0.add k FUNCT_3.one)) :=
            (TREES_3.th24 ha.1.1.1).mp hdt _ hk1_dom
          have hdom_ak : FUNCT_1.apply (FUNCT_6.doms a) (XCMPLX_0.add k FUNCT_3.one) =
              RELAT_1.dom (FUNCT_1.apply a (XCMPLX_0.add k FUNCT_3.one)) :=
            (FUNCT_6.th22 ha.1.1.1 hak_dt.1 hk1_dom rfl).2.1
          rw [hdom_ak] at hr
          have hk_node : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym S o) a) := by
            rw [hdef4.2.1]
            refine (TREES_3.def15 hdoms.1 hdoms.2 _).mpr (Or.inr ⟨k, ∅, hk, hlen_doms.symm ▸ hlt, ?_, ?_⟩)
            · rw [hdom_ak]; exact TREES_1.th22 hak_dt.2
            · exact (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).1.symm
          have hr_sub : r ∈ RELAT_1.dom (TREES_2.subtree (TREES_4.joinDTree (MSAFREE.Sym S o) a) (FINSEQ_1.singletonSeq k)) := by
            rw [hdef4.2.2.2 k hk hlt]; exact hr
          rw [← subtree_concat hdef4.1 hk_node hr_sub, hdef4.2.2.2 k hk hlt]
          exact ih (FUNCT_1.apply a (XCMPLX_0.add k FUNCT_3.one))
            ((FUNCT_1.def3 ha.1.1.1.2).mpr ⟨_, hk1_dom, rfl⟩) r hr
  exact hgen p hp

/-! ## Evaluation of Terms (`Def8`–`Def10`, `Th30`–`Th43`) -/

private theorem algebra_apply_ne {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) :=
  msNonEmpty_apply_ne A.sorts_ms hAne hs

private theorem cTerm_union_msNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {V : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet S.carrier V) (hVne : MSAFREE.isNonEmptyMS V) :
    MSAFREE.isNonEmptyMS (PBOOLE.msUnion S.carrier A.Sorts V) := by
  intro hmem
  have hUms := PBOOLE.msUnion_isManySortedSet S.carrier A.Sorts V
  rcases (FUNCT_1.def3 hUms.1.2).mp hmem with ⟨s, hs, h0⟩
  rw [hUms.2] at hs; rw [PBOOLE.def4 hs] at h0
  obtain ⟨v, hv⟩ := exists_mem_of_ne_empty (msNonEmpty_apply_ne hVms hVne hs)
  have hvu : v ∈ FUNCT_1.apply A.Sorts s ∪ FUNCT_1.apply V s := (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)
  rw [← h0] at hvu; exact not_mem_empty v hvu

private theorem finiteDTree_isFiniteBranching {t : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hfin : FINSET_1.isFinite t) :
    TREES_9.dtreeIsFiniteBranching t :=
  TREES_9.dtreeFiniteOrder_isFiniteBranching ht (TREES_9.finiteDTree_isFiniteOrder ht hfin)

private theorem subtree_isFinite {t p : TarskiSet.{u}}
    (ht : TREES_2.isDecoratedTree t) (hfin : FINSET_1.isFinite t) (hp : p ∈ RELAT_1.dom t) :
    FINSET_1.isFinite (TREES_2.subtree t p) := by
  have hsub := TREES_2.def10 ht hp
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom t) := (FINSET_1.th10 ht.1).mpr hfin
  have hpf := TREES_1.th19 ht.2 hp
  let f := Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom (TREES_2.subtree t p))
    (fun q => FINSEQ_1.concat p q))
  have hf := Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom (TREES_2.subtree t p))
    (fun q => FINSEQ_1.concat p q))
  have hinj : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun q1 q2 hq1 hq2 heq => ?_
    rw [hf.2.1] at hq1 hq2
    rw [hf.2.2 q1 hq1, hf.2.2 q2 hq2] at heq
    exact FINSEQ_1.th33 (TREES_1.th19 hsub.1.2 hq1).1 (TREES_1.th19 hsub.1.2 hq2).1 hpf.1 (Or.inr heq)
  have hrng_sub : RELAT_1.rng f ⊆ RELAT_1.dom t := by
    intro y hy
    rcases (FUNCT_1.def3 hf.1.2).mp hy with ⟨q, hq, rfl⟩
    rw [hf.2.1] at hq
    rw [hf.2.2 q hq]
    exact (TREES_1.def6 (TREES_1.th19 hsub.1.2 hq)).mp (hsub.2.1 ▸ hq)
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng f) := FINSET_1.subset_isFinite hrng_sub hdom_fin
  have hdom_sub_fin : FINSET_1.isFinite (RELAT_1.dom (TREES_2.subtree t p)) := by
    have hinv := FUNCT_1.th33 hinj
    have hdom_inv : RELAT_1.dom (FUNCT_1.inv f) = RELAT_1.rng f := hinv.1.symm
    have hrng_inv : RELAT_1.rng (FUNCT_1.inv f) = RELAT_1.dom f := hinv.2.symm
    rw [← hf.2.1, ← hrng_inv]
    exact FINSET_1.th8 (FUNCT_1.inv_isFunction hf.1 hinj) (hdom_inv.symm ▸ hrng_fin)
  exact (FINSET_1.th10 hsub.1.1).mp hdom_sub_fin

private theorem joinDTree_isFinite {x q : TarskiSet.{u}}
    (hq : FINSEQ_1.isFinSequence q) (hdt : TREES_3.isDTreeYielding q)
    (hfin : ∀ i, i ∈ RELAT_1.dom q → FINSET_1.isFinite (FUNCT_1.apply q i)) :
    FINSET_1.isFinite (TREES_4.joinDTree x q) := by
  have hdef4 := TREES_4.def4 (x := x) hq hdt
  have hdoms := TREES_3.doms_isFinSequence hq hdt
  have hft : TREES_3.isFinTreeYielding (FUNCT_6.doms q) := by
    refine (TREES_3.th23 hdoms.1.1).mpr fun i hi => ?_
    have hi_q : i ∈ RELAT_1.dom q := (TREES_3.th37 hq.1 hdt).1 ▸ hi
    have hqi := (TREES_3.th24 hq.1).mp hdt i hi_q
    rw [(FUNCT_6.th22 hq.1 hqi.1 hi_q rfl).2.1]
    exact ⟨(FINSET_1.th10 hqi.1).mpr (hfin i hi_q), hqi.2⟩
  exact (FINSET_1.th10 hdef4.1.1).mp (hdef4.2.1.symm ▸ TREES_3.treeSeq_isFinite hdoms.1 hft)

private theorem nat_add_one_mem_dom {p k : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hlt : XXREAL_0.lt k (FINSEQ_1.len p)) :
    XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom p := by
  rw [← FINSEQ_1.def3 hp]
  have hadd_comm : XCMPLX_0.add k FUNCT_3.one = XCMPLX_0.add FUNCT_3.one k := by
    rw [XCMPLX_0.add_real (NUMBERS.th19 _ hk) (NUMBERS.th19 _ one_isNat),
        XCMPLX_0.add_real (NUMBERS.th19 _ one_isNat) (NUMBERS.th19 _ hk)]
    exact ARYTM_0.add_comm (NUMBERS.th19 _ hk) (NUMBERS.th19 _ one_isNat)
  have h1le : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) :=
    hadd_comm ▸ NAT_1.th11 one_isNat hk
  have hlen_ne0 : FINSEQ_1.len p ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at hlt
    exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (NUMBERS.th19 _ hk))
      (XXREAL_0.real_isExtReal (NUMBERS.th19 _ ORDINAL1.empty_isNatural)) hlt.1 (NAT_1.th2 hk))
  obtain ⟨m, hm, hlen_m⟩ := (NAT_1.th6 (FINSEQ_1.len_isNatural hp)).resolve_left hlen_ne0
  have hkm : XXREAL_0.le k m := (NAT_1.th13 hk hm).mp (hlen_m ▸ hlt)
  have hk1_le : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len p) := by
    rw [hlen_m]
    exact (XREAL_1.th6 (NUMBERS.th19 _ hk) (NUMBERS.th19 _ hm)
      (NUMBERS.th19 _ one_isNat)).mp hkm
  exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr ⟨h1le, hk1_le⟩

/-- `MSATERM:def 8` — `Variables of A`: a non-empty `ManySortedSet` of `S.carrier`
    that misses `the Sorts of A`. -/
def isVariablesOf {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (V : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet S.carrier V ∧
  MSAFREE.isNonEmptyMS V ∧
  PBOOLE.msMisses S.carrier V A.Sorts

/-- Existence for `MSATERM:def 8` (`Variables of A`). -/
theorem exists_isVariablesOf {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) :
    ∃ V, isVariablesOf A V := by
  obtain ⟨V, hVfun, hVdom, hVval⟩ := FUNCT_1.sch_Lambda S.carrier (fun s => TARSKI.singleton (FUNCT_1.apply A.Sorts s))
  have hVms : PBOOLE.isManySortedSet S.carrier V := ⟨hVfun, hVdom⟩
  refine ⟨V, hVms, ?_, ?_⟩
  · intro hmem
    rcases (FUNCT_1.def3 hVms.1.2).mp hmem with ⟨s, hs, h0⟩
    rw [hVms.2] at hs
    rw [hVval s hs] at h0
    have hm : FUNCT_1.apply A.Sorts s ∈ TARSKI.singleton (FUNCT_1.apply A.Sorts s) :=
      (TARSKI.def1 _ _).mpr rfl
    rw [← h0] at hm
    exact not_mem_empty _ hm
  · intro s hs
    refine XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ?_
    rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxV, hxA⟩
    rw [hVval s hs, TARSKI.def1] at hxV
    rw [hxV] at hxA
    obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 (FUNCT_1.apply A.Sorts s) _).mpr rfl)
    rw [(TARSKI.def1 _ y).mp hy] at hdisj
    exact hdisj ⟨FUNCT_1.apply A.Sorts s, (TARSKI.def1 _ _).mpr rfl, hxA⟩

/-- `MSATERM:30` (`Th30`) — for `V : Variables of A`, `x ∈ A.Sorts.s`, `v ∈ V.s`, `x ≠ v`. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {V s x v : TarskiSet.{u}} (hV : isVariablesOf A V) (hs : s ∈ S.carrier)
    (hx : x ∈ FUNCT_1.apply A.Sorts s) (hv : v ∈ FUNCT_1.apply V s) :
    x ≠ v := by
  intro heq
  rw [heq] at hx
  have hmem : v ∈ FUNCT_1.apply V s ∩ FUNCT_1.apply A.Sorts s := (XBOOLE_0.def4 _ _ _).mpr ⟨hv, hx⟩
  rw [hV.2.2 s hs] at hmem
  exact not_mem_empty v hmem

/-- `MSATERM:def 9` — `vt is_an_evaluation_of t, f`. -/
def isAnEvaluationOf {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (V t f vt : TarskiSet.{u}) : Prop :=
  RELAT_1.dom vt = RELAT_1.dom t ∧
  ∀ p, p ∈ RELAT_1.dom vt →
    (∀ s v, s ∈ S.carrier → v ∈ FUNCT_1.apply V s →
      FUNCT_1.apply t p = TARSKI.pair v s →
      FUNCT_1.apply vt p = FUNCT_1.apply (FUNCT_1.apply f s) v) ∧
    (∀ s x, s ∈ S.carrier → x ∈ FUNCT_1.apply A.Sorts s →
      FUNCT_1.apply t p = TARSKI.pair x s →
      FUNCT_1.apply vt p = x) ∧
    (∀ o, o ∈ S.carrier' →
      FUNCT_1.apply t p = TARSKI.pair o S.carrier →
      FUNCT_1.apply vt p = FUNCT_1.apply (MSUALG_1.Den o A) (TREES_9.dtreeSucc vt p))

/-- `MSATERM:31` (`Th31`) — `t = root-tree [x, s] → root-tree x is_an_evaluation_of t, f`. -/
theorem th31 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {V t f s x : TarskiSet.{u}} (hV : isVariablesOf A V)
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s)
    (ht : t = TREES_4.rootTree (TARSKI.pair x s)) :
    isAnEvaluationOf A V t f (TREES_4.rootTree x) := by
  have hvt3 := TREES_4.th3 x
  have ht3 := TREES_4.th3 (TARSKI.pair x s)
  refine ⟨by rw [hvt3.1, ht, ht3.1], fun p hp => ?_⟩
  rw [hvt3.1, TREES_1.th29, TARSKI.def1] at hp
  subst hp
  rw [hvt3.2, ht, ht3.2]
  refine ⟨?_, ?_, ?_⟩
  · intro s1 v hs1 hv heq
    have ⟨hvx, hss1⟩ := TARSKI.pair_inj.mp heq
    rw [← hss1] at hv
    exact absurd hvx (th30 hV hs hx hv)
  · intro s1 x1 _ _ heq
    exact (TARSKI.pair_inj.mp heq).1
  · intro o _ heq
    exact absurd heq (pair_sym_ne_var hs)

/-- `MSATERM:32` (`Th32`) — `t = root-tree [v, s] → root-tree (f.s.v) is_an_evaluation_of t, f`. -/
theorem th32 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {V t f s v : TarskiSet.{u}} (hV : isVariablesOf A V)
    (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s)
    (ht : t = TREES_4.rootTree (TARSKI.pair v s)) :
    isAnEvaluationOf A V t f (TREES_4.rootTree (FUNCT_1.apply (FUNCT_1.apply f s) v)) := by
  have hvt3 := TREES_4.th3 (FUNCT_1.apply (FUNCT_1.apply f s) v)
  have ht3 := TREES_4.th3 (TARSKI.pair v s)
  refine ⟨by rw [hvt3.1, ht, ht3.1], fun p hp => ?_⟩
  rw [hvt3.1, TREES_1.th29, TARSKI.def1] at hp
  subst hp
  rw [hvt3.2, ht, ht3.2]
  refine ⟨?_, ?_, ?_⟩
  · intro s1 v1 _ _ heq
    have ⟨hvv1, hss1⟩ := TARSKI.pair_inj.mp heq
    rw [hvv1, hss1]
  · intro s1 x1 _ hx1 heq
    have ⟨hvx, hss1⟩ := TARSKI.pair_inj.mp heq
    rw [← hss1] at hx1
    exact absurd hvx.symm (th30 hV hs hx1 hv)
  · intro o _ heq
    exact absurd heq (pair_sym_ne_var hs)

/-- `MSATERM:33` (`Th33`) — evaluation of a compound term `Sym(o, A.Sorts ∪ V)-tree p`
    from evaluations `q` of its arguments `p`. -/
theorem th33 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V f o p q : TarskiSet.{u}}
    (_ho : o ∈ S.carrier')
    (hp : isCTermArgumentSeq A V o p)
    (hq_fs : FINSEQ_1.isFinSequence q) (hq_dt : TREES_3.isDTreeYielding q)
    (hlen : FINSEQ_1.len q = FINSEQ_1.len p)
    (hargs : ∀ i t, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → t = FUNCT_1.apply p i →
      ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧
        vt = FUNCT_1.apply q i ∧ isAnEvaluationOf A V t f vt) :
    ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧
      vt = TREES_4.joinDTree (FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q)) q ∧
      isAnEvaluationOf A V (TREES_4.joinDTree (MSAFREE.Sym S o) p) f vt := by
  have hp_dt : TREES_3.isDTreeYielding p := terms_finSeq_isDTreeYielding hSvoid hp.1
  have hdom_pq : RELAT_1.dom q = RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hq_fs, hlen, FINSEQ_1.def3 hp.1.1]
  have hq_fin : ∀ i, i ∈ RELAT_1.dom q → FINSET_1.isFinite (FUNCT_1.apply q i) := by
    intro i hi
    have hip : i ∈ RELAT_1.dom p := hdom_pq ▸ hi
    have hiNat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp.1.1 ▸ hip)
    obtain ⟨vt, _, hvt_fin, hvt_eq, _⟩ := hargs i (FUNCT_1.apply p i) hiNat hip rfl
    exact hvt_eq ▸ hvt_fin
  let vt := TREES_4.joinDTree (FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q)) q
  have hvt_def4 := TREES_4.def4 (x := FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q)) hq_fs hq_dt
  have hvt_fin : FINSET_1.isFinite vt := joinDTree_isFinite hq_fs hq_dt hq_fin
  have hvt_fb : TREES_9.dtreeIsFiniteBranching vt := finiteDTree_isFiniteBranching hvt_def4.1 hvt_fin
  have hp_def4 := TREES_4.def4 (x := MSAFREE.Sym S o) hp.1.1 hp_dt
  have hdoms_eq : FUNCT_6.doms q = FUNCT_6.doms p := by
    have hdq := TREES_3.doms_isFinSequence hq_fs hq_dt
    have hdp := TREES_3.doms_isFinSequence hp.1.1 hp_dt
    refine FUNCT_1.th2 hdq.1.1 hdp.1.1 ?_ ?_
    · rw [(TREES_3.th37 hq_fs.1 hq_dt).1, (TREES_3.th37 hp.1.1.1 hp_dt).1, hdom_pq]
    · intro i hi
      have hiq : i ∈ RELAT_1.dom q := (TREES_3.th37 hq_fs.1 hq_dt).1 ▸ hi
      have hip : i ∈ RELAT_1.dom p := hdom_pq ▸ hiq
      have hiNat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp.1.1 ▸ hip)
      have hqi_dt := (TREES_3.th24 hq_fs.1).mp hq_dt i hiq
      have hpi_dt := (TREES_3.th24 hp.1.1.1).mp hp_dt i hip
      rw [(FUNCT_6.th22 hq_fs.1 hqi_dt.1 hiq rfl).2.1,
          (FUNCT_6.th22 hp.1.1.1 hpi_dt.1 hip rfl).2.1]
      obtain ⟨e, _, _, he_eq, he_ev⟩ := hargs i (FUNCT_1.apply p i) hiNat hip rfl
      exact he_eq ▸ he_ev.1
  have hdom_vt : RELAT_1.dom vt = RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym S o) p) := by
    rw [hvt_def4.2.1, hp_def4.2.1, hdoms_eq]
  refine ⟨vt, hvt_def4.1, hvt_fin, rfl, hdom_vt, fun node hnode => ?_⟩
  rcases (TREES_4.th11 hq_fs hq_dt).mp hnode with rfl | ⟨k, T, r, hk, hT_dt, hr_T, hk_lt, hT_eq, rfl⟩
  · -- root node ∅
    have ht0 : FUNCT_1.apply (TREES_4.joinDTree (MSAFREE.Sym S o) p) ∅ = TARSKI.pair o S.carrier :=
      hp_def4.2.2.1
    have hvt0 : FUNCT_1.apply vt ∅ = FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q) :=
      hvt_def4.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · intro s v hs _ heq; rw [ht0] at heq; exact absurd heq.symm (pair_sym_ne_var hs)
    · intro s x hs _ heq; rw [ht0] at heq; exact absurd heq.symm (pair_sym_ne_var hs)
    · intro o1 _ heq
      rw [ht0] at heq
      have ho1 : o = o1 := (TARSKI.pair_inj.mp heq).1
      rw [← ho1, hvt0, TREES_9.th30 hvt_def4.1 hvt_fb hq_fs hq_dt rfl rfl]
  · -- child node <*k*> ^ r
    have hk_lt_p : XXREAL_0.lt k (FINSEQ_1.len p) := hlen ▸ hk_lt
    have hk1_q : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom q := nat_add_one_mem_dom hq_fs hk hk_lt
    have hk1_p : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom p := hdom_pq ▸ hk1_q
    have hk1_nat : ORDINAL1.isNatural (XCMPLX_0.add k FUNCT_3.one) := NAT_1.add_isNatural hk one_isNat
    obtain ⟨e, he_dt, _, he_eq, he_ev⟩ :=
      hargs (XCMPLX_0.add k FUNCT_3.one) (FUNCT_1.apply p (XCMPLX_0.add k FUNCT_3.one)) hk1_nat hk1_p rfl
    have hTe : T = e := hT_eq.trans he_eq.symm
    have hr_e : r ∈ RELAT_1.dom e := hTe ▸ hr_T
    have hsub_vt : TREES_2.subtree vt (FINSEQ_1.singletonSeq k) = e :=
      (hvt_def4.2.2.2 k hk hk_lt).trans he_eq.symm
    have hsub_t : TREES_2.subtree (TREES_4.joinDTree (MSAFREE.Sym S o) p) (FINSEQ_1.singletonSeq k) =
        FUNCT_1.apply p (XCMPLX_0.add k FUNCT_3.one) :=
      hp_def4.2.2.2 k hk hk_lt_p
    have hk_node_vt : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom vt := by
      refine (TREES_4.th11 hq_fs hq_dt).mpr (Or.inr ⟨k, T, ∅, hk, hT_dt, TREES_1.th22 hT_dt.2,
        hk_lt, hT_eq, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).1.symm⟩)
    have hk_node_t : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym S o) p) :=
      hdom_vt ▸ hk_node_vt
    have hvt_app : FUNCT_1.apply vt (FINSEQ_1.concat (FINSEQ_1.singletonSeq k) r) =
        FUNCT_1.apply e r := by
      have hsub := TREES_2.def10 hvt_def4.1 hk_node_vt
      have hr_sub : r ∈ TREES_1.subtree (RELAT_1.dom vt) (FINSEQ_1.singletonSeq k) := by
        rw [← hsub.2.1, hsub_vt]; exact hr_e
      rw [← hsub.2.2 r hr_sub, hsub_vt]
    have ht_app : FUNCT_1.apply (TREES_4.joinDTree (MSAFREE.Sym S o) p)
        (FINSEQ_1.concat (FINSEQ_1.singletonSeq k) r) =
        FUNCT_1.apply (FUNCT_1.apply p (XCMPLX_0.add k FUNCT_3.one)) r := by
      have hsub := TREES_2.def10 hp_def4.1 hk_node_t
      have hr_t : r ∈ TREES_1.subtree (RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym S o) p))
          (FINSEQ_1.singletonSeq k) := by
        rw [← hsub.2.1, hsub_t, ← he_ev.1]; exact hr_e
      rw [← hsub.2.2 r hr_t, hsub_t]
    have hsucc_eq : TREES_9.dtreeSucc vt (FINSEQ_1.concat (FINSEQ_1.singletonSeq k) r) =
        TREES_9.dtreeSucc e r := by
      have hr_sub : r ∈ RELAT_1.dom (TREES_2.subtree vt (FINSEQ_1.singletonSeq k)) :=
        hsub_vt.symm ▸ hr_e
      rw [TREES_9.th31 hvt_def4.1 hvt_fb hk_node_vt hr_sub, hsub_vt]
    have hspec := he_ev.2 r hr_e
    rw [hvt_app, ht_app, hsucc_eq]
    exact hspec

/-- `MSATERM:34` (`Th34`) — if `e is_an_evaluation_of t, f`, then `e|p is_an_evaluation_of t|p, f`. -/
theorem th34 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {V t f e p : TarskiSet.{u}}
    (ht_dt : TREES_2.isDecoratedTree t)
    (he_dt : TREES_2.isDecoratedTree e) (he_fin : FINSET_1.isFinite e)
    (he_ev : isAnEvaluationOf A V t f e)
    (hp : p ∈ RELAT_1.dom t) :
    isAnEvaluationOf A V (TREES_2.subtree t p) f (TREES_2.subtree e p) := by
  have hp_e : p ∈ RELAT_1.dom e := he_ev.1.symm ▸ hp
  have hsub_t := TREES_2.def10 ht_dt hp
  have hsub_e := TREES_2.def10 he_dt hp_e
  have he_fb : TREES_9.dtreeIsFiniteBranching e := finiteDTree_isFiniteBranching he_dt he_fin
  have hdom : RELAT_1.dom (TREES_2.subtree e p) = RELAT_1.dom (TREES_2.subtree t p) := by
    rw [hsub_e.2.1, hsub_t.2.1, he_ev.1]
  refine ⟨hdom, fun q hq => ?_⟩
  have hq_t : q ∈ RELAT_1.dom (TREES_2.subtree t p) := hdom ▸ hq
  have hpq_e : FINSEQ_1.concat p q ∈ RELAT_1.dom e :=
    (TREES_1.def6 (TREES_1.th19 hsub_e.1.2 hq)).mp (hsub_e.2.1 ▸ hq)
  rw [hsub_e.2.2 q (hsub_e.2.1 ▸ hq), hsub_t.2.2 q (hsub_t.2.1 ▸ hq_t),
      ← TREES_9.th31 he_dt he_fb hp_e hq]
  exact he_ev.2 (FINSEQ_1.concat p q) hpq_e

/-- `MSATERM:35` (`Th35`) — decomposing an evaluation `vt` of a compound term
    `Sym(o, A.Sorts ∪ V)-tree p` into evaluations `q` of its arguments `p`. -/
theorem th35 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V f o p vt : TarskiSet.{u}}
    (ho : o ∈ S.carrier')
    (hp : isCTermArgumentSeq A V o p)
    (hvt_dt : TREES_2.isDecoratedTree vt) (hvt_fin : FINSET_1.isFinite vt)
    (hvt_ev : isAnEvaluationOf A V (TREES_4.joinDTree (MSAFREE.Sym S o) p) f vt) :
    ∃ q, FINSEQ_1.isFinSequence q ∧ TREES_3.isDTreeYielding q ∧
      FINSEQ_1.len q = FINSEQ_1.len p ∧
      vt = TREES_4.joinDTree (FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q)) q ∧
      ∀ i t, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → t = FUNCT_1.apply p i →
        ∃ e, TREES_2.isDecoratedTree e ∧ FINSET_1.isFinite e ∧
          e = FUNCT_1.apply q i ∧ isAnEvaluationOf A V t f e := by
  have hp_dt : TREES_3.isDTreeYielding p := terms_finSeq_isDTreeYielding hSvoid hp.1
  have hp_def4 := TREES_4.def4 (x := MSAFREE.Sym S o) hp.1.1 hp_dt
  have hvt_fb : TREES_9.dtreeIsFiniteBranching vt := finiteDTree_isFiniteBranching hvt_dt hvt_fin
  obtain ⟨x, q, hq_fs, hq_dt, hvt_eq⟩ := TREES_9.th8 hvt_dt hvt_fb
  have hq_def4 := TREES_4.def4 (x := x) hq_fs hq_dt
  have hdoms_q := TREES_3.doms_isFinSequence hq_fs hq_dt
  have hdoms_p := TREES_3.doms_isFinSequence hp.1.1 hp_dt
  have hdoms_eq : FUNCT_6.doms q = FUNCT_6.doms p := by
    refine TREES_3.th50 hdoms_q.1 hdoms_p.1 hdoms_q.2 hdoms_p.2 ?_
    rw [← TREES_4.th10 hq_fs hq_dt, ← hvt_eq, hvt_ev.1, TREES_4.th10 hp.1.1 hp_dt]
  have hlen_eq : FINSEQ_1.len q = FINSEQ_1.len p := by
    rw [← TREES_3.th38 hq_fs hq_dt, hdoms_eq, TREES_3.th38 hp.1.1 hp_dt]
  have hroot_eq : x = FUNCT_1.apply (MSUALG_1.Den o A) (TREES_3.roots q) := by
    have h0_vt : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom vt := TREES_1.th22 hvt_dt.2
    have hvt0 : FUNCT_1.apply vt ∅ = x := by rw [hvt_eq]; exact hq_def4.2.2.1
    rw [← hvt0, (hvt_ev.2 ∅ h0_vt).2.2 o ho hp_def4.2.2.1,
        TREES_9.th30 hvt_dt hvt_fb hq_fs hq_dt hvt_eq rfl]
  refine ⟨q, hq_fs, hq_dt, hlen_eq, hroot_eq ▸ hvt_eq, ?_⟩
  intro i t _ hip ht_eq
  obtain ⟨k, hk, hi_eq, hk_lt⟩ := lm1 hp.1.1 hip
  have hk_lt_q : XXREAL_0.lt k (FINSEQ_1.len q) := hlen_eq.symm ▸ hk_lt
  have hnode_t : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym S o) p) := by
    have ht_dt : TREES_2.isDecoratedTree t := ht_eq ▸ (TREES_3.th24 hp.1.1.1).mp hp_dt i hip
    exact (TREES_4.th11 hp.1.1 hp_dt).mpr (Or.inr ⟨k, t, ∅, hk, ht_dt, TREES_1.th22 ht_dt.2,
      hk_lt, hi_eq ▸ ht_eq, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).1.symm⟩)
  have hnode_vt : FINSEQ_1.singletonSeq k ∈ RELAT_1.dom vt := hvt_ev.1.symm ▸ hnode_t
  refine ⟨TREES_2.subtree vt (FINSEQ_1.singletonSeq k),
    (TREES_2.def10 hvt_dt hnode_vt).1,
    subtree_isFinite hvt_dt hvt_fin hnode_vt, ?_, ?_⟩
  · rw [hvt_eq, hi_eq]; exact hq_def4.2.2.2 k hk hk_lt_q
  · have hsub_t : TREES_2.subtree (TREES_4.joinDTree (MSAFREE.Sym S o) p)
        (FINSEQ_1.singletonSeq k) = t := by
      rw [ht_eq, hi_eq]; exact hp_def4.2.2.2 k hk hk_lt
    rw [← hsub_t]
    exact th34 hp_def4.1 hvt_dt hvt_fin hvt_ev hnode_t

/-- `MSATERM:36` (`Th36`) — every `c-Term` `t` has a finite evaluation tree for `f`. -/
theorem th36 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V) (ht : isCTerm A V t) :
    ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧ isAnEvaluationOf A V t f vt := by
  refine sch_CTermInd hSvoid hAne hV.1
    (fun u => ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧ isAnEvaluationOf A V u f vt)
    ?_ ?_ ?_ ht
  · intro s x hs hx
    exact ⟨TREES_4.rootTree x,
      TREES_4.rootTree_isDecoratedTree _,
      (TREES_9.rootTree_isFinite_and_isRoot _).1,
      th31 hV hs hx rfl⟩
  · intro s v hs hv
    exact ⟨TREES_4.rootTree (FUNCT_1.apply (FUNCT_1.apply f s) v),
      TREES_4.rootTree_isDecoratedTree _,
      (TREES_9.rootTree_isFinite_and_isRoot _).1,
      th32 hV hs hv rfl⟩
  · intro o p ho hp ih
    have hex : ∀ i, i ∈ RELAT_1.dom p →
        ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧
          isAnEvaluationOf A V (FUNCT_1.apply p i) f vt := fun i hi =>
      ih (FUNCT_1.apply p i) ((FUNCT_1.def3 hp.1.1.1.2).mpr ⟨i, hi, rfl⟩)
    let q := Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom p)
      (fun i => if h : i ∈ RELAT_1.dom p then Classical.choose (hex i h) else ∅))
    have hq_spec := Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom p)
      (fun i => if h : i ∈ RELAT_1.dom p then Classical.choose (hex i h) else ∅))
    have hq_fs : FINSEQ_1.isFinSequence q :=
      ⟨hq_spec.1, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1.1,
        hq_spec.2.1.trans (FINSEQ_1.def3 hp.1.1).symm⟩
    have hq_len : FINSEQ_1.len q = FINSEQ_1.len p :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hq_fs) (FINSEQ_1.len_isNatural hp.1.1)
        ((FINSEQ_1.def3 hq_fs).trans (hq_spec.2.1.trans (FINSEQ_1.def3 hp.1.1).symm))
    have hq_val : ∀ i (hi : i ∈ RELAT_1.dom p),
        FUNCT_1.apply q i = Classical.choose (hex i hi) := fun i hi => by
      rw [hq_spec.2.2 i hi, dite_eq_left hi]
    have hq_dt : TREES_3.isDTreeYielding q := by
      refine (TREES_3.th24 hq_fs.1).mpr fun i hi => ?_
      have hip : i ∈ RELAT_1.dom p := hq_spec.2.1 ▸ hi
      rw [hq_val i hip]
      exact (Classical.choose_spec (hex i hip)).1
    obtain ⟨vt, hvt_dt, hvt_fin, _, hvt_ev⟩ := th33 hSvoid ho hp hq_fs hq_dt hq_len
      (fun i t _ hip ht_eq => by
        refine ⟨Classical.choose (hex i hip),
          (Classical.choose_spec (hex i hip)).1,
          (Classical.choose_spec (hex i hip)).2.1,
          (hq_val i hip).symm,
          by rw [ht_eq]; exact (Classical.choose_spec (hex i hip)).2.2⟩)
    exact ⟨vt, hvt_dt, hvt_fin, hvt_ev⟩

/-- `MSATERM:37` (`Th37`) — uniqueness of the evaluation tree of `t` under `f`. -/
theorem th37 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f e1 e2 : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V) (ht : isCTerm A V t)
    (he1_dt : TREES_2.isDecoratedTree e1) (he1_fin : FINSET_1.isFinite e1)
    (he2_dt : TREES_2.isDecoratedTree e2) (he2_fin : FINSET_1.isFinite e2)
    (he1 : isAnEvaluationOf A V t f e1) (he2 : isAnEvaluationOf A V t f e2) :
    e1 = e2 := by
  have hgen : ∀ e1 e2,
      TREES_2.isDecoratedTree e1 → FINSET_1.isFinite e1 →
      TREES_2.isDecoratedTree e2 → FINSET_1.isFinite e2 →
      isAnEvaluationOf A V t f e1 → isAnEvaluationOf A V t f e2 → e1 = e2 := by
    refine sch_CTermInd hSvoid hAne hV.1
      (fun u => ∀ e1 e2,
        TREES_2.isDecoratedTree e1 → FINSET_1.isFinite e1 →
        TREES_2.isDecoratedTree e2 → FINSET_1.isFinite e2 →
        isAnEvaluationOf A V u f e1 → isAnEvaluationOf A V u f e2 → e1 = e2)
      ?_ ?_ ?_ ht
    · intro s x hs hx e1 e2 h1dt _ h2dt _ h1ev h2ev
      refine FUNCT_1.th2 h1dt.1 h2dt.1 (h1ev.1.trans h2ev.1.symm) fun p hp => ?_
      have hp' : p = (∅ : TarskiSet.{u}) := by
        rw [h1ev.1, (TREES_4.th3 _).1, TREES_1.th29, TARSKI.def1] at hp; exact hp
      subst hp'
      have ht0 : FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair x s)) ∅ = TARSKI.pair x s :=
        (TREES_4.th3 _).2
      rw [(h1ev.2 ∅ hp).2.1 s x hs hx ht0,
          (h2ev.2 ∅ (h1ev.1.trans h2ev.1.symm ▸ hp)).2.1 s x hs hx ht0]
    · intro s v hs hv e1 e2 h1dt _ h2dt _ h1ev h2ev
      refine FUNCT_1.th2 h1dt.1 h2dt.1 (h1ev.1.trans h2ev.1.symm) fun p hp => ?_
      have hp' : p = (∅ : TarskiSet.{u}) := by
        rw [h1ev.1, (TREES_4.th3 _).1, TREES_1.th29, TARSKI.def1] at hp; exact hp
      subst hp'
      have ht0 : FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair v s)) ∅ = TARSKI.pair v s :=
        (TREES_4.th3 _).2
      rw [(h1ev.2 ∅ hp).1 s v hs hv ht0,
          (h2ev.2 ∅ (h1ev.1.trans h2ev.1.symm ▸ hp)).1 s v hs hv ht0]
    · intro o p ho hp ih e1 e2 h1dt h1fin h2dt h2fin h1ev h2ev
      obtain ⟨q1, hq1_fs, _, hlen1, he1_eq, hargs1⟩ := th35 hSvoid ho hp h1dt h1fin h1ev
      obtain ⟨q2, hq2_fs, _, hlen2, he2_eq, hargs2⟩ := th35 hSvoid ho hp h2dt h2fin h2ev
      have hq_eq : q1 = q2 := by
        refine FUNCT_1.th2 hq1_fs.1 hq2_fs.1 ?_ ?_
        · rw [← FINSEQ_1.def3 hq1_fs, ← FINSEQ_1.def3 hq2_fs, hlen1, hlen2]
        · intro i hi
          have hip : i ∈ RELAT_1.dom p := by
            rw [← FINSEQ_1.def3 hp.1.1, ← hlen1, FINSEQ_1.def3 hq1_fs]; exact hi
          have hiNat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp.1.1 ▸ hip)
          obtain ⟨d1, hd1_dt, hd1_fin, hd1_eq, hd1_ev⟩ := hargs1 i (FUNCT_1.apply p i) hiNat hip rfl
          obtain ⟨d2, hd2_dt, hd2_fin, hd2_eq, hd2_ev⟩ := hargs2 i (FUNCT_1.apply p i) hiNat hip rfl
          rw [← hd1_eq, ← hd2_eq]
          exact ih (FUNCT_1.apply p i) ((FUNCT_1.def3 hp.1.1.1.2).mpr ⟨i, hip, rfl⟩)
            d1 d2 hd1_dt hd1_fin hd2_dt hd2_fin hd1_ev hd2_ev
      rw [he1_eq, he2_eq, hq_eq]
  exact hgen e1 e2 he1_dt he1_fin he2_dt he2_fin he1 he2

/-- `MSATERM:38` (`Th38`) — if `vt is_an_evaluation_of t, f`, then
    `vt.∅ ∈ A.Sorts.(the_sort_of t)`. -/
theorem th38 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f vt : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V)
    (hf : PBOOLE.isManySortedFunctionOf S.carrier V A.Sorts f)
    (ht : isCTerm A V t)
    (hvt_dt : TREES_2.isDecoratedTree vt) (hvt_fin : FINSET_1.isFinite vt)
    (hvt_ev : isAnEvaluationOf A V t f vt) :
    FUNCT_1.apply vt ∅ ∈ FUNCT_1.apply A.Sorts (theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) t) := by
  have hUms := PBOOLE.msUnion_isManySortedSet S.carrier A.Sorts V
  have hUne := cTerm_union_msNonEmpty (A := A) hV.1 hV.2.1
  have hgen : ∀ vt, TREES_2.isDecoratedTree vt → FINSET_1.isFinite vt →
      isAnEvaluationOf A V t f vt →
      FUNCT_1.apply vt ∅ ∈ FUNCT_1.apply A.Sorts (theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) t) := by
    refine sch_CTermInd hSvoid hAne hV.1
      (fun u => ∀ vt, TREES_2.isDecoratedTree vt → FINSET_1.isFinite vt →
        isAnEvaluationOf A V u f vt →
        FUNCT_1.apply vt ∅ ∈ FUNCT_1.apply A.Sorts (theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) u))
      ?_ ?_ ?_ ht
    · intro s x hs hx vt hdt _ hev
      have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom vt := TREES_1.th22 hdt.2
      have hxu : x ∈ FUNCT_1.apply (PBOOLE.msUnion S.carrier A.Sorts V) s := by
        rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
      rw [th14 hSne hSvoid hUms hUne hs hxu rfl]
      rw [(hev.2 ∅ h0).2.1 s x hs hx (TREES_4.th3 _).2]
      exact hx
    · intro s v hs hv vt hdt _ hev
      have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom vt := TREES_1.th22 hdt.2
      have hvu : v ∈ FUNCT_1.apply (PBOOLE.msUnion S.carrier A.Sorts V) s := by
        rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)
      rw [th14 hSne hSvoid hUms hUne hs hvu rfl]
      rw [(hev.2 ∅ h0).1 s v hs hv (TREES_4.th3 _).2]
      have hfs := hf.2 s hs
      have hAs_ne : FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := algebra_apply_ne hAne hs
      exact FUNCT_2.th5 hfs hAs_ne hv
    · intro o p ho hp ih vt hdt hfin hev
      obtain ⟨q, hq_fs, hq_dt, hlen, hvt_eq, hargs⟩ := th35 hSvoid ho hp hdt hfin hev
      have hres_sort : theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V)
          (TREES_4.joinDTree (MSAFREE.Sym S o) p) = MSUALG_1.theResultSortOf S o :=
        th20 hSne hSvoid hUms hUne ho hp
      rw [hres_sort, hvt_eq, (TREES_4.def4 hq_fs hq_dt).2.2.1]
      have hroots_mem : TREES_3.roots q ∈ MSUALG_1.Args o A := by
        rw [MSUALG_1.Args_eq ho]
        have hcomp_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
          (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
        have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
          FUNCT_1.comp_isFunction hcomp_fs.1.1 A.sorts_ms.1
        have hdom_comp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
            RELAT_1.dom (MSUALG_1.theArityOf S o) :=
          RELAT_1.th27 (A.sorts_ms.2.symm ▸ hcomp_fs.2)
        have hroots_def := TREES_3.def18 hq_fs hq_dt
        have hdom_p_ar : RELAT_1.dom p = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
          (th22 hSne hSvoid hUms ho hp).2.1
        refine (CARD_3.def5 hcomp_fun (TREES_3.roots q)).mpr ⟨TREES_3.roots q, hroots_def.1.1, rfl, ?_, ?_⟩
        · rw [hroots_def.2.1, hdom_comp, ← hdom_p_ar, ← FINSEQ_1.def3 hq_fs, hlen, FINSEQ_1.def3 hp.1.1]
        · intro k hk
          rw [hdom_comp] at hk
          have hkp : k ∈ RELAT_1.dom p := hdom_p_ar.symm ▸ hk
          have hkq : k ∈ RELAT_1.dom q := by
            rw [← FINSEQ_1.def3 hq_fs, hlen, FINSEQ_1.def3 hp.1.1]; exact hkp
          have hkNat : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT _ k (FINSEQ_1.def3 hp.1.1 ▸ hkp)
          obtain ⟨e, he_dt, he_fin, he_eq, he_ev⟩ := hargs k (FUNCT_1.apply p k) hkNat hkp rfl
          obtain ⟨T, _, hT_eq, hroot_k⟩ := hroots_def.2.2 k hkq
          have hTe : T = e := hT_eq.trans he_eq.symm
          rw [hroot_k, hTe]
          have hcomp_k : FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) k =
              FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) :=
            FUNCT_1.th12 hcomp_fs.1.1.2 A.sorts_ms.1.2 (hdom_comp.symm ▸ hk)
          rw [hcomp_k]
          have hsort_k := th23 hSne hSvoid hUms hUne ho hp hkp rfl
          rw [← hsort_k]
          exact ih (FUNCT_1.apply p k) ((FUNCT_1.def3 hp.1.1.1.2).mpr ⟨k, hkp, rfl⟩)
            e he_dt he_fin he_ev
      have hden := MSUALG_1.Den_isFunctionOf (A := A) ho
      have hres_eq := MSUALG_1.Result_eq (A := A) hSne ho
      have hres_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := by
        rw [hres_eq]
        exact algebra_apply_ne hAne (MSUALG_1.theResultSortOf_mem hSne ho)
      have hmem := FUNCT_2.th5 hden hres_ne hroots_mem
      exact hres_eq ▸ hmem
  exact hgen vt hvt_dt hvt_fin hvt_ev

/-- `MSATERM:def 10` — `t@f`: the evaluation value `vt.∅` of `c-Term t` under `f`. -/
noncomputable def evalTerm {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (V t f : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧ isAnEvaluationOf A V t f vt then
    FUNCT_1.apply (Classical.choose h) ∅
  else ∅

/-- `MSATERM:def 10` specification (`t@f = vt.∅` for the evaluation tree `vt`, and
    `t@f ∈ A.Sorts.(the_sort_of t)`). -/
theorem def10 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V)
    (hf : PBOOLE.isManySortedFunctionOf S.carrier V A.Sorts f)
    (ht : isCTerm A V t) :
    evalTerm A V t f ∈ FUNCT_1.apply A.Sorts (theSortOf S (PBOOLE.msUnion S.carrier A.Sorts V) t) ∧
    ∃ vt, TREES_2.isDecoratedTree vt ∧ FINSET_1.isFinite vt ∧
      isAnEvaluationOf A V t f vt ∧ evalTerm A V t f = FUNCT_1.apply vt ∅ := by
  have hex := th36 (f := f) hSvoid hAne hV ht
  have hspec := Classical.choose_spec hex
  have heq : evalTerm A V t f = FUNCT_1.apply (Classical.choose hex) ∅ := by
    unfold evalTerm; exact dite_eq_left hex
  refine ⟨heq ▸ th38 hSne hSvoid hAne hV hf ht hspec.1 hspec.2.1 hspec.2.2,
    Classical.choose hex, hspec.1, hspec.2.1, hspec.2.2, heq⟩

/-- `MSATERM:39` (`Th39`) — if `vt is_an_evaluation_of t, f`, then `t@f = vt.∅`. -/
theorem th39 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f vt : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V) (ht : isCTerm A V t)
    (hvt_dt : TREES_2.isDecoratedTree vt) (hvt_fin : FINSET_1.isFinite vt)
    (hvt_ev : isAnEvaluationOf A V t f vt) :
    evalTerm A V t f = FUNCT_1.apply vt ∅ := by
  have hex : ∃ e, TREES_2.isDecoratedTree e ∧ FINSET_1.isFinite e ∧ isAnEvaluationOf A V t f e :=
    ⟨vt, hvt_dt, hvt_fin, hvt_ev⟩
  have hspec := Classical.choose_spec hex
  have heq : evalTerm A V t f = FUNCT_1.apply (Classical.choose hex) ∅ := by
    unfold evalTerm; exact dite_eq_left hex
  rw [heq, th37 hSvoid hAne hV ht hspec.1 hspec.2.1 hvt_dt hvt_fin hspec.2.2 hvt_ev]

/-- `MSATERM:40` (`Th40`) — if `vt is_an_evaluation_of t, f`, then for every node `p` of `t`,
    `vt.p = (t|p)@f`. -/
theorem th40 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V t f vt p : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V) (ht : isCTerm A V t)
    (hvt_dt : TREES_2.isDecoratedTree vt) (hvt_fin : FINSET_1.isFinite vt)
    (hvt_ev : isAnEvaluationOf A V t f vt) (hp : p ∈ RELAT_1.dom t) :
    FUNCT_1.apply vt p = evalTerm A V (TREES_2.subtree t p) f := by
  have hUms := PBOOLE.msUnion_isManySortedSet S.carrier A.Sorts V
  have hUne := cTerm_union_msNonEmpty (A := A) hV.1 hV.2.1
  have ht_dt : TREES_2.isDecoratedTree t := (isTerm_isDecoratedTree hSvoid ht).1
  have hp_vt : p ∈ RELAT_1.dom vt := hvt_ev.1.symm ▸ hp
  have hsub_t : isCTerm A V (TREES_2.subtree t p) := th29 hSvoid hUms hUne ht hp
  have hsub_vt_dt : TREES_2.isDecoratedTree (TREES_2.subtree vt p) := (TREES_2.def10 hvt_dt hp_vt).1
  have hsub_vt_fin : FINSET_1.isFinite (TREES_2.subtree vt p) := subtree_isFinite hvt_dt hvt_fin hp_vt
  have hsub_ev : isAnEvaluationOf A V (TREES_2.subtree t p) f (TREES_2.subtree vt p) :=
    th34 ht_dt hvt_dt hvt_fin hvt_ev hp
  rw [th39 hSvoid hAne hV hsub_t hsub_vt_dt hsub_vt_fin hsub_ev]
  have h0_sub : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (TREES_2.subtree vt p) :=
    TREES_1.th22 hsub_vt_dt.2
  rw [(TREES_2.def10 hvt_dt hp_vt).2.2 ∅ ((TREES_2.def10 hvt_dt hp_vt).2.1 ▸ h0_sub),
      (FINSEQ_1.th34 (TREES_1.th19 hvt_dt.2 hp_vt).1).1]

/-- `MSATERM:41` (`Th41`) — `(x-term(A, V))@f = x`. -/
theorem th41 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V f s x : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V)
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply A.Sorts s) :
    evalTerm A V (constTerm s x) f = x := by
  have hUms := PBOOLE.msUnion_isManySortedSet S.carrier A.Sorts V
  have hxu : x ∈ FUNCT_1.apply (PBOOLE.msUnion S.carrier A.Sorts V) s := by
    rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
  have ht : isCTerm A V (constTerm s x) := th4 hSvoid hUms hs hxu
  rw [th39 hSvoid hAne hV ht (TREES_4.rootTree_isDecoratedTree x)
    (TREES_9.rootTree_isFinite_and_isRoot x).1 (th31 hV hs hx rfl)]
  exact (TREES_4.th3 x).2

/-- `MSATERM:42` (`Th42`) — `(v-term A)@f = f.s.v`. -/
theorem th42 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V f s v : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V)
    (hs : s ∈ S.carrier) (hv : v ∈ FUNCT_1.apply V s) :
    evalTerm A V (varTerm s v) f = FUNCT_1.apply (FUNCT_1.apply f s) v := by
  have hUms := PBOOLE.msUnion_isManySortedSet S.carrier A.Sorts V
  have hvu : v ∈ FUNCT_1.apply (PBOOLE.msUnion S.carrier A.Sorts V) s := by
    rw [PBOOLE.def4 hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)
  have ht : isCTerm A V (varTerm s v) := th4 hSvoid hUms hs hvu
  rw [th39 hSvoid hAne hV ht (TREES_4.rootTree_isDecoratedTree _)
    (TREES_9.rootTree_isFinite_and_isRoot _).1 (th32 hV hs hv rfl)]
  exact (TREES_4.th3 _).2

/-- `MSATERM:43` (`Th43`) — homomorphism property of term evaluation:
    `(Sym(o, A.Sorts ∪ V)-tree p)@f = Den(o, A).q` when `len q = len p` and `q.i = (p.i)@f`. -/
theorem th43 {S : MSUALG_1.ManySortedSign.{u}}
    (hSvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {V f o p q : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hV : isVariablesOf A V) (ho : o ∈ S.carrier')
    (hp : isCTermArgumentSeq A V o p)
    (hq_fs : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len q = FINSEQ_1.len p)
    (hq_val : ∀ i t, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → t = FUNCT_1.apply p i →
      FUNCT_1.apply q i = evalTerm A V t f) :
    evalTerm A V (TREES_4.joinDTree (MSAFREE.Sym S o) p) f =
      FUNCT_1.apply (MSUALG_1.Den o A) q := by
  have ht : isCTerm A V (TREES_4.joinDTree (MSAFREE.Sym S o) p) :=
    symTree_isTerm hSvoid (MSAFREE.Sym_mem_carrier ho) hp
  obtain ⟨vt, hvt_dt, hvt_fin, hvt_ev⟩ := th36 (f := f) hSvoid hAne hV ht
  obtain ⟨r, hr_fs, hr_dt, hlen_r, hvt_eq, hargs⟩ := th35 hSvoid ho hp hvt_dt hvt_fin hvt_ev
  have hq_roots : q = TREES_3.roots r := by
    have hroots := TREES_3.def18 hr_fs hr_dt
    refine FUNCT_1.th2 hq_fs.1 hroots.1.1 ?_ ?_
    · rw [hroots.2.1, ← FINSEQ_1.def3 hq_fs, ← FINSEQ_1.def3 hr_fs, hlen, hlen_r]
    · intro i hi
      have hip : i ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hp.1.1, ← hlen, FINSEQ_1.def3 hq_fs]; exact hi
      have hir : i ∈ RELAT_1.dom r := by
        rw [← FINSEQ_1.def3 hr_fs, hlen_r, FINSEQ_1.def3 hp.1.1]; exact hip
      have hiNat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp.1.1 ▸ hip)
      have hti : isCTerm A V (FUNCT_1.apply p i) :=
        hp.1.2 _ ((FUNCT_1.def3 hp.1.1.1.2).mpr ⟨i, hip, rfl⟩)
      obtain ⟨e, he_dt, he_fin, he_eq, he_ev⟩ := hargs i (FUNCT_1.apply p i) hiNat hip rfl
      obtain ⟨T, _, hT_eq, hroot_i⟩ := hroots.2.2 i hir
      have hTe : T = e := hT_eq.trans he_eq.symm
      rw [hq_val i (FUNCT_1.apply p i) hiNat hip rfl,
          th39 hSvoid hAne hV hti he_dt he_fin he_ev, hroot_i, hTe]
  rw [th39 hSvoid hAne hV ht hvt_dt hvt_fin hvt_ev, hvt_eq, ← hq_roots]
  exact (TREES_4.def4 hr_fs hr_dt).2.2.1

end MSATERM
