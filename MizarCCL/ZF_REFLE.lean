module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_7
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ORDINAL4
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.CARD_5
public import MizarCCL.CARD_FIL
public import MizarCCL.CARD_LAR
public import MizarCCL.CLASSES1
public import MizarCCL.CLASSES2
public import MizarCCL.FINSET_1
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.ZF_LANG
public import MizarCCL.ZF_MODEL
public import MizarCCL.ZFMODEL1
public import MizarCCL.ZF_LANG1

/-!
# ZF_REFLE — The Reflection Theorem

Translation of Mizar MML article `ZF_REFLE` (`vendor/mml/zf_refle.miz`,
index 143) by Grzegorz Bancerek into pure `TarskiSet`.

## Coverage
- 21 theorems: `th1`–`th21` (including the Reflection Theorem `th20` and
  `Rank M is being_a_model_of_ZF` for strongly inaccessible `M` `th21`).
- 4 schemes: `sch_ALFA9Universe`, `sch_OrdSeqOfUnivEx`, `sch_UOSExist`,
  `sch_UniverseInd`.
- 4 definitions: `unionOrd` (`Def1`), `isSubclassOf`, `isDOMAINYielding` (`Def2`),
  `isDOMAINSequenceOf`.
- 3 redefinitions: `redef_unionOrd`, `redef_union_ordinal`, `redef_Union_DOMAINSequence`.
- 2 registrations: `exists_nonempty_elem`, `exists_DOMAINSequence`.
-/

@[expose] public section

namespace ZF_REFLE

universe u

-- ============================================================================
-- Small Helpers
-- ============================================================================

private theorem ord_trans {A B C : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hAB : A ∈ B) (hBC : B ∈ C) : A ∈ C :=
  hC.1 B hBC A hAB

private theorem ord_sub_of_mem {A B : TarskiSet.{u}}
    (hB : ORDINAL1.isOrdinal B) (hAB : A ∈ B) : A ⊆ B :=
  hB.1 A hAB

private theorem ord_in_On {W a : TarskiSet.{u}} :
    ORDINAL4.isOrdinalOf W a ↔ a ∈ ORDINAL1.On W :=
  ⟨fun ⟨h1, h2⟩ => (ORDINAL1.def9 W a).mpr ⟨h2, h1⟩,
   fun h => let ⟨h2, h1⟩ := (ORDINAL1.def9 W a).mp h; ⟨h1, h2⟩⟩

private theorem osOf_dom {W phi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : ORDINAL4.isOrdinalSequenceOf W phi) :
    RELAT_1.dom phi = ORDINAL1.On W :=
  ((FUNCT_2.def1 phi _ _).mp hphi.1).1 (CLASSES2.th51 hW).1

private theorem osOf_rng {W phi : TarskiSet.{u}}
    (hphi : ORDINAL4.isOrdinalSequenceOf W phi) :
    RELAT_1.rng phi ⊆ ORDINAL1.On W := fun y hy => by
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff phi y).mp hy
  exact (ZFMISC_1.th87.mp (hphi.2.1 _ hxy)).2

private theorem osOf_isOS {W phi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : ORDINAL4.isOrdinalSequenceOf W phi) :
    ORDINAL2.isOrdinalSequence phi := by
  have hdom := osOf_dom hW hphi
  have hrng := osOf_rng hphi
  refine ⟨⟨hphi.2.2, by show ORDINAL1.isOrdinal (RELAT_1.dom phi); rw [hdom]; exact CLASSES2.th46 hW⟩, ORDINAL1.On W, CLASSES2.th46 hW, hrng⟩

private theorem ord_sub_theRankOf {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A ⊆ CLASSES1.theRankOf A := by
  refine ORDINAL1.sch_TransfiniteInd (fun E => E ⊆ CLASSES1.theRankOf E) (fun E hE ih x hx => ?_) A hA
  have hxO := ORDINAL1.th13 hE hx
  have hlt : CLASSES1.theRankOf x ∈ CLASSES1.theRankOf E := CLASSES1.th68 hx
  have hsub : x ⊆ CLASSES1.theRankOf x := ih x hx
  rcases ORDINAL1.th14 hxO (CLASSES1.theRankOf_isOrdinal x) with h1 | h2 | h3
  · exact ord_trans (CLASSES1.theRankOf_isOrdinal E) h1 hlt
  · exact h2 ▸ hlt
  · exact False.elim (ORDINAL1.not_mem_self _ (hsub _ h3))

private theorem ord_mem_Rank_iff {A x : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hx : ORDINAL1.isOrdinal x) :
    x ∈ CLASSES1.Rank A ↔ x ∈ A := by
  constructor
  · intro hxR
    have hrA : CLASSES1.theRankOf x ∈ A := (CLASSES1.th66 hA).mp hxR
    have hsub := ord_sub_theRankOf hx
    rcases ORDINAL1.th14 hx (CLASSES1.theRankOf_isOrdinal x) with h1 | h2 | h3
    · exact ord_trans hA h1 hrA
    · exact h2 ▸ hrA
    · exact False.elim (ORDINAL1.not_mem_self _ (hsub _ h3))
  · exact fun hxA => CLASSES1.th38 hA x hxA

private theorem on_mem_iff {W x : TarskiSet.{u}} :
    x ∈ ORDINAL1.On W ↔ x ∈ W ∧ ORDINAL1.isOrdinal x :=
  ORDINAL1.def9 W x

private theorem isFunctionOf_parts {A B f : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = A ∧ RELAT_1.rng f ⊆ B := by
  have hmem := FUNCT_2.th8 hf (fun h => False.elim (hB h))
  obtain ⟨_, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 A B f).mp hmem
  exact ⟨hfun, hdom, hrng⟩

private theorem func_of_mem_Funcs {A B f : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A B) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = A ∧ RELAT_1.rng f ⊆ B := by
  obtain ⟨_, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 A B f).mp hf
  exact ⟨hfun, hdom, hrng⟩

-- ============================================================================
-- Universes as Models of ZF (Th1-Th6)
-- ============================================================================

/-- `ZF_REFLE:1` (`Th1`): `W |= the_axiom_of_pairs`. -/
theorem th1 {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ZF_MODEL.models W ZF_MODEL.theAxiomOfPairs :=
  (ZFMODEL1.th2 hW.2 hW.1.1).mpr fun _u _v hu hv => (CLASSES2.th58 hW hu hv).1

/-- `ZF_REFLE:2` (`Th2`): `W |= the_axiom_of_unions`. -/
theorem th2 {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ZF_MODEL.models W ZF_MODEL.theAxiomOfUnions :=
  (ZFMODEL1.th4 hW.2 hW.1.1).mpr fun _u hu => (CLASSES2.th59 hW hu).2.1

/-- `ZF_REFLE:3` (`Th3`): `omega ∈ W → W |= the_axiom_of_infinity`. -/
theorem th3 {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (hom : ORDINAL1.omega ∈ W) :
    ZF_MODEL.models W ZF_MODEL.theAxiomOfInfinity := by
  refine (ZFMODEL1.th6 hW.2 hW.1.1).mpr ⟨ORDINAL1.omega, hom, ?_, ?_⟩
  · exact fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ ORDINAL1.def11.2.1)
  · intro x hx
    have hsucc : ORDINAL1.succ x ∈ ORDINAL1.omega :=
      (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 x hx
    refine ⟨ORDINAL1.succ x, hW.1.1 ORDINAL1.omega hom _ hsucc,
      ⟨fun z hz => (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz),
       fun heq => ORDINAL1.not_mem_self x (Eq.subst (motive := fun t => x ∈ t) heq.symm (ORDINAL1.th6 x))⟩, hsucc⟩

/-- `ZF_REFLE:4` (`Th4`): `W |= the_axiom_of_power_sets`. -/
theorem th4 {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ZF_MODEL.models W ZF_MODEL.theAxiomOfPowerSets :=
  (ZFMODEL1.th8 hW.2 hW.1.1).mpr fun u hu => by
    have hbu : ZFMISC_1.bool u ∈ W := (CLASSES2.th59 hW hu).1
    have hsub : ZFMISC_1.bool u ⊆ W := hW.1.1 _ hbu
    have heq : XBOOLE_0.interSet W (ZFMISC_1.bool u) = ZFMISC_1.bool u := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.interSet_iff]
      exact ⟨And.right, fun h => ⟨hsub z h, h⟩⟩
    rw [heq]; exact hbu

/-- `ZF_REFLE:5` (`Th5`): `{x.0, x.1, x.2} misses Free H → W |= the_axiom_of_substitution_for H`. -/
theorem th5 {W H : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (hH : ZF_LANG.isZFFormula H)
    (hmiss : XBOOLE_0.misses (ENUMSET1.enumset3 (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1) (ZF_LANG.varX ZF_LANG.num2)) (ZF_MODEL.Free H)) :
    ZF_MODEL.models W (ZF_MODEL.theAxiomOfSubstitutionFor H) := by
  have hall := (ZFMODEL1.th15 hW.2 hW.1.1).mpr fun H' f hH' hf hmiss' hprem u hu => by
    have hdisj : ∀ z, ¬ (z ∈ ENUMSET1.enumset3 ZFMODEL1.x0 ZFMODEL1.x1 ZFMODEL1.x2 ∧ z ∈ ZF_MODEL.Free H') :=
      fun z ⟨h1, h2⟩ => (XBOOLE_0.empty_iff z).mp (hmiss' ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩)
    have hx0nf : ZFMODEL1.x0 ∉ ZF_MODEL.Free H' := fun h => hdisj _ ⟨(ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), h⟩
    have hF := (ZFMODEL1.def1 hW.2 hH' hf hx0nf hprem).1
    have ⟨hFfun, _, hFrng⟩ := isFunctionOf_parts hW.2 hF
    have himg_sub : RELAT_1.image (ZFMODEL1.defFunc' W H' f) u ⊆ W := fun y hy => by
      obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ u y).mp hy
      exact hFrng y ((RELAT_1.rng_iff _ y).mpr ⟨x, hxy⟩)
    have hcard_le : CARD_1.card (RELAT_1.image (ZFMODEL1.defFunc' W H' f) u) ⊆ CARD_1.card u :=
      CARD_1.th67 hFfun
    have hu_card : CARD_1.card u ∈ CARD_1.card W := (CLASSES2.th1 hW.1.2.1 hu).2
    have hneq : ¬ TARSKI.are_equipotent (RELAT_1.image (ZFMODEL1.defFunc' W H' f) u) W := fun heq => by
      have hce : CARD_1.card (RELAT_1.image (ZFMODEL1.defFunc' W H' f) u) = CARD_1.card W := (CARD_1.th5 _ _).mp heq
      exact ORDINAL1.not_mem_self _ (hcard_le _ (hce.symm ▸ hu_card))
    exact (hW.1.2.2.2 _ himg_sub).resolve_left hneq
  exact hall H hH hmiss

/-- `ZF_REFLE:6` (`Th6`): `omega ∈ W → W is being_a_model_of_ZF`. -/
theorem th6 {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (hom : ORDINAL1.omega ∈ W) :
    ZF_MODEL.isBeingAModelOfZF W :=
  ⟨hW.1.1, th1 hW, th2 hW, th3 hW hom, th4 hW,
   fun _H hH hmiss => th5 hW hH hmiss⟩

-- ============================================================================
-- Schemes over a Universe (ALFA9Universe, Th7, OrdSeqOfUnivEx, UOSExist, UniverseInd)
-- ============================================================================

/-- `ZF_REFLE:sch 1` (`ALFA9Universe`): least ordinal choice function over `D` into `On W`. -/
theorem sch_ALFA9Universe {W D : TarskiSet.{u}} (_hW : CLASSES2.isUniverse W)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ d, d ∈ D → ∃ a, ORDINAL4.isOrdinalOf W a ∧ P d a) :
    ∃ F, FUNCT_1.isFunction F ∧ RELAT_1.dom F = D ∧
      ∀ d, d ∈ D → ∃ a, ORDINAL4.isOrdinalOf W a ∧ a = FUNCT_1.apply F d ∧ P d a ∧
        ∀ b, ORDINAL4.isOrdinalOf W b → P d b → a ⊆ b := by
  classical
  have hleast : ∀ d, d ∈ D → ∃ a, ORDINAL4.isOrdinalOf W a ∧ P d a ∧
      ∀ b, ORDINAL4.isOrdinalOf W b → P d b → a ⊆ b := by
    intro d hd
    obtain ⟨a0, ha0, hPa0⟩ := hEx d hd
    obtain ⟨a, haO, hPa, hmin⟩ := ORDINAL1.sch_OrdinalMin (fun b => ORDINAL4.isOrdinalOf W b ∧ P d b) ⟨a0, ha0.1, ha0, hPa0⟩
    exact ⟨a, hPa.1, hPa.2, fun b hb hPb => hmin b hb.1 ⟨hb, hPb⟩⟩
  let choice : TarskiSet.{u} → TarskiSet.{u} := fun d =>
    if hd : d ∈ D then Classical.choose (hleast d hd) else ∅
  obtain ⟨F, hFfun, hFdom, hFapp⟩ := FUNCT_1.sch_Lambda D choice
  refine ⟨F, hFfun, hFdom, fun d hd => ?_⟩
  have hspec := Classical.choose_spec (hleast d hd)
  refine ⟨Classical.choose (hleast d hd), hspec.1, ?_, hspec.2.1, hspec.2.2⟩
  rw [hFapp d hd]; dsimp only [choice]; rw [dite_eq_left hd]

/-- `ZF_REFLE:7` (unlabeled): `x is Ordinal of W ↔ x ∈ On W`. -/
theorem th7 {W x : TarskiSet.{u}} :
    ORDINAL4.isOrdinalOf W x ↔ x ∈ ORDINAL1.On W :=
  ord_in_On

/-- `ZF_REFLE:sch 2` (`OrdSeqOfUnivEx`): existence of `Ordinal-Sequence of W` by choice. -/
theorem sch_OrdSeqOfUnivEx {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ a, ORDINAL4.isOrdinalOf W a → ∃ b, ORDINAL4.isOrdinalOf W b ∧ P a b) :
    ∃ phi, ORDINAL4.isOrdinalSequenceOf W phi ∧
      ∀ a, ORDINAL4.isOrdinalOf W a → P a (FUNCT_1.apply phi a) := by
  classical
  let f : TarskiSet.{u} → TarskiSet.{u} := fun a =>
    if ha : ORDINAL4.isOrdinalOf W a then Classical.choose (hEx a ha) else ∅
  obtain ⟨phi, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (ORDINAL1.On W) f
  have hrng : RELAT_1.rng phi ⊆ ORDINAL1.On W := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have ha' : ORDINAL4.isOrdinalOf W a := ord_in_On.mpr (hdom ▸ ha)
    rw [happ a (hdom ▸ ha)]; dsimp only [f]; rw [dite_eq_left ha']
    exact ord_in_On.mp (Classical.choose_spec (hEx a ha')).1
  have hrel : RELSET_1.isRelationOf phi (ORDINAL1.On W) (ORDINAL1.On W) := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hfun.1 p hp
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff phi x).mpr ⟨y, hp⟩,
      hrng y ((RELAT_1.rng_iff phi y).mpr ⟨x, hp⟩)⟩
  have hqt : FUNCT_2.isQuasiTotal phi (ORDINAL1.On W) (ORDINAL1.On W) :=
    (FUNCT_2.def1 phi _ _).mpr ⟨fun _ => hdom, fun h => False.elim ((CLASSES2.th51 hW).1 h)⟩
  refine ⟨phi, ⟨hqt, hrel, hfun⟩, fun a ha => ?_⟩
  rw [happ a (ord_in_On.mp ha)]; dsimp only [f]; rw [dite_eq_left ha]
  exact (Classical.choose_spec (hEx a ha)).2

/-- `ZF_REFLE:sch 3` (`UOSExist`): transfinite recursion for an `Ordinal-Sequence of W`. -/
theorem sch_UOSExist {W a0 : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (ha0 : ORDINAL4.isOrdinalOf W a0)
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (D : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hC : ∀ E x, ORDINAL4.isOrdinalOf W E → ORDINAL4.isOrdinalOf W x → ORDINAL4.isOrdinalOf W (C E x))
    (hD : ∀ E L, ORDINAL4.isOrdinalOf W E → ORDINAL1.isTSequence L → ORDINAL4.isOrdinalOf W (D E L)) :
    ∃ phi, ORDINAL4.isOrdinalSequenceOf W phi ∧
      FUNCT_1.apply phi (ORDINAL4.zeroOf W) = a0 ∧
      (∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply phi (ORDINAL1.succ a) = C a (FUNCT_1.apply phi a)) ∧
      (∀ a, ORDINAL4.isOrdinalOf W a → a ≠ ORDINAL4.zeroOf W → ORDINAL1.isLimitOrdinal a →
        FUNCT_1.apply phi a = D a (RELAT_1.restrict phi a)) := by
  classical
  let C' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun E x =>
    if h : ORDINAL4.isOrdinalOf W E ∧ ORDINAL4.isOrdinalOf W x then C E x else ∅
  let D' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun E L =>
    if h : ORDINAL4.isOrdinalOf W E ∧ ORDINAL1.isTSequence L then D E L else ∅
  have hC' : ∀ E x, ORDINAL1.isOrdinal E → ORDINAL1.isOrdinal x → ORDINAL1.isOrdinal (C' E x) := fun E x _ _ => by
    by_cases h : ORDINAL4.isOrdinalOf W E ∧ ORDINAL4.isOrdinalOf W x
    · simp only [C', dite_eq_left h]; exact (hC E x h.1 h.2).1
    · simp only [C', dite_eq_right h]; exact ORDINAL1.empty_isOrdinal
  have hD' : ∀ E L, ORDINAL1.isOrdinal E → ORDINAL1.isTSequence L → ORDINAL1.isOrdinal (D' E L) := fun E L _ _ => by
    by_cases h : ORDINAL4.isOrdinalOf W E ∧ ORDINAL1.isTSequence L
    · simp only [D', dite_eq_left h]; exact (hD E L h.1 h.2).1
    · simp only [D', dite_eq_right h]; exact ORDINAL1.empty_isOrdinal
  obtain ⟨phi, hphiOS, hdom, h0, hsucc, hlim⟩ :=
    ORDINAL2.sch_OSExist (CLASSES2.th46 hW) ha0.1 C' D' hC' hD'
  have hvalW : ∀ a, ORDINAL1.isOrdinal a → a ∈ ORDINAL1.On W → ORDINAL4.isOrdinalOf W (FUNCT_1.apply phi a) := by
    refine ORDINAL1.sch_TransfiniteInd (fun a => a ∈ ORDINAL1.On W → ORDINAL4.isOrdinalOf W (FUNCT_1.apply phi a)) fun a haO hIH haOn => ?_
    by_cases ha0' : a = ∅
    · subst ha0'; rw [h0 haOn]; exact ha0
    · by_cases hlimA : ORDINAL1.isLimitOrdinal a
      · have hresTS : ORDINAL1.isTSequence (RELAT_1.restrict phi a) := by
          have hsub : a ⊆ RELAT_1.dom phi := hdom.symm ▸ (CLASSES2.th46 hW).1 a haOn
          exact ⟨FUNCT_1.restrict_isFunction hphiOS.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [RELAT_1.th62 hsub]; exact haO⟩
        rw [hlim a haO haOn ha0' hlimA]
        dsimp only [D']; rw [dite_eq_left ⟨ord_in_On.mpr haOn, hresTS⟩]
        exact hD a (RELAT_1.restrict phi a) (ord_in_On.mpr haOn) hresTS
      · obtain ⟨b, hbO, rfl⟩ := (ORDINAL1.th29 haO).mp hlimA
        have hbOn : b ∈ ORDINAL1.On W := ord_trans (CLASSES2.th46 hW) (ORDINAL1.th6 b) haOn
        have hfb := hIH b (ORDINAL1.th6 b) hbOn
        rw [hsucc b hbO haOn]
        dsimp only [C']; rw [dite_eq_left ⟨ord_in_On.mpr hbOn, hfb⟩]
        exact hC b (FUNCT_1.apply phi b) (ord_in_On.mpr hbOn) hfb
  have hrng : RELAT_1.rng phi ⊆ ORDINAL1.On W := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hphiOS.1.1.2).mp hy
    have haOn : a ∈ ORDINAL1.On W := hdom ▸ ha
    exact ord_in_On.mp (hvalW a (ORDINAL1.th13 (CLASSES2.th46 hW) haOn) haOn)
  have hrel : RELSET_1.isRelationOf phi (ORDINAL1.On W) (ORDINAL1.On W) := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hphiOS.1.1.1 p hp
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff phi x).mpr ⟨y, hp⟩,
      hrng y ((RELAT_1.rng_iff phi y).mpr ⟨x, hp⟩)⟩
  have hqt : FUNCT_2.isQuasiTotal phi (ORDINAL1.On W) (ORDINAL1.On W) :=
    (FUNCT_2.def1 phi _ _).mpr ⟨fun _ => hdom, fun h => False.elim ((CLASSES2.th51 hW).1 h)⟩
  have hphiOf : ORDINAL4.isOrdinalSequenceOf W phi := ⟨hqt, hrel, hphiOS.1.1⟩
  refine ⟨phi, hphiOf, ?_, ?_, ?_⟩
  · exact h0 (ord_in_On.mp (ORDINAL4.zeroOf_isOrdinalOf hW))
  · intro a ha
    have hsa := ORDINAL4.succ_isOrdinalOf hW ha
    rw [hsucc a ha.1 (ord_in_On.mp hsa)]
    have hfa := ORDINAL4.apply_isOrdinalOf hW hphiOf ha
    dsimp only [C']; rw [dite_eq_left ⟨ha, hfa⟩]
  · intro a ha hne hlimA
    have hresTS : ORDINAL1.isTSequence (RELAT_1.restrict phi a) := by
      have hdom_eq : RELAT_1.dom (RELAT_1.restrict phi a) = a :=
        RELAT_1.th62 (hdom.symm ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))
      exact ⟨FUNCT_1.restrict_isFunction hphiOS.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [hdom_eq]; exact ha.1⟩
    rw [hlim a ha.1 (ord_in_On.mp ha) hne hlimA]
    dsimp only [D']; rw [dite_eq_left ⟨ha, hresTS⟩]

/-- `ZF_REFLE:sch 4` (`UniverseInd`): transfinite induction over `Ordinal of W`. -/
theorem sch_UniverseInd {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (P : TarskiSet.{u} → Prop)
    (h0 : P (ORDINAL4.zeroOf W))
    (hsucc : ∀ a, ORDINAL4.isOrdinalOf W a → P a → P (ORDINAL1.succ a))
    (hlim : ∀ a, ORDINAL4.isOrdinalOf W a → a ≠ ORDINAL4.zeroOf W → ORDINAL1.isLimitOrdinal a →
      (∀ b, ORDINAL4.isOrdinalOf W b → b ∈ a → P b) → P a) :
    ∀ a, ORDINAL4.isOrdinalOf W a → P a := by
  intro a ha
  refine ORDINAL1.sch_TransfiniteInd (fun x => x ∈ W → P x) (fun x hxO hIH hxW => ?_) a ha.1 ha.2
  by_cases hx0 : x = ∅
  · subst hx0; exact h0
  · by_cases hlimX : ORDINAL1.isLimitOrdinal x
    · exact hlim x ⟨hxO, hxW⟩ hx0 hlimX fun b hb hbx => hIH b hbx hb.2
    · obtain ⟨b, hbO, rfl⟩ := (ORDINAL1.th29 hxO).mp hlimX
      have hbW : b ∈ W := hW.1.1 _ hxW b (ORDINAL1.th6 b)
      exact hsucc b ⟨hbO, hbW⟩ (hIH b (ORDINAL1.th6 b) hbW)

-- ============================================================================
-- union(f, a), Restrictions to Rank, and DOMAIN-Sequences (Def1-Def2, Th8-Th19)
-- ============================================================================

/-- `ZF_REFLE:def 1` (`Def1`): `union(f, a) = Union (W |` (f | Rank a))`. -/
noncomputable def unionOrd (f W a : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.Union (RELAT_1.restrictRng W (RELAT_1.restrict f (CLASSES1.Rank a)))

/-- `ZF_REFLE:8` (`Th8`): `L is T-Sequence → L | Rank A is T-Sequence`. -/
theorem th8 {L A : TarskiSet.{u}} (hL : ORDINAL1.isTSequence L) (hA : ORDINAL1.isOrdinal A) :
    ORDINAL1.isTSequence (RELAT_1.restrict L (CLASSES1.Rank A)) := by
  refine ⟨FUNCT_1.restrict_isFunction hL.1, ?_⟩
  show ORDINAL1.isOrdinal (RELAT_1.dom (RELAT_1.restrict L (CLASSES1.Rank A)))
  rw [RELAT_1.th61]
  have hOn : ORDINAL1.isOrdinal (RELAT_1.dom L ∩ CLASSES1.Rank A) := by
    have h1 : ∀ x, x ∈ RELAT_1.dom L ∩ CLASSES1.Rank A → x ∈ A := fun x hx => by
      have ⟨hxL, hxR⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 hL.2 hxL
      exact (ord_mem_Rank_iff hA hxO).mp hxR
    have h2 : RELAT_1.dom L ∩ CLASSES1.Rank A = RELAT_1.dom L ∩ A := by
      apply TARSKI.th1; intro x
      simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨h1', h2'⟩ => ⟨h1', h1 x ((XBOOLE_0.def4 _ _ _).mpr ⟨h1', h2'⟩)⟩,
             fun ⟨h1', h2'⟩ => ⟨h1', (ord_mem_Rank_iff hA (ORDINAL1.th13 hA h2')).mpr h2'⟩⟩
    rw [h2]
    rcases ORDINAL1.th16 hL.2 hA with hsub | hsub
    · rw [XBOOLE_1.th28 hsub]; exact hL.2
    · rw [XBOOLE_0.inter_comm, XBOOLE_1.th28 (hL.2.1 A hsub)]; exact hA
  exact hOn

/-- `ZF_REFLE:9` (`Th9`): `L is Ordinal-Sequence → L | Rank A is Ordinal-Sequence`. -/
theorem th9 {L A : TarskiSet.{u}} (hL : ORDINAL2.isOrdinalSequence L) (hA : ORDINAL1.isOrdinal A) :
    ORDINAL2.isOrdinalSequence (RELAT_1.restrict L (CLASSES1.Rank A)) := by
  refine ⟨th8 hL.1 hA, ?_⟩
  obtain ⟨B, hB, hsub⟩ := hL.2
  exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th70 y hy)⟩

/-- `ZF_REFLE:10` (unlabeled): `Union psi is Ordinal`. -/
theorem th10 {psi : TarskiSet.{u}} (hpsi : ORDINAL2.isOrdinalSequence psi) :
    ORDINAL1.isOrdinal (CARD_3.Union psi) := by
  rw [CARD_3.def4]
  obtain ⟨B, hB, hsub⟩ := hpsi.2
  exact ORDINAL3.th4 hB hsub

/-- `ZF_REFLE:11` (`Th11`): `Union (X |` psi) is Ordinal`. -/
theorem th11 {X psi : TarskiSet.{u}} (hpsi : ORDINAL2.isOrdinalSequence psi) :
    ORDINAL1.isOrdinal (CARD_3.Union (RELAT_1.restrictRng X psi)) := by
  rw [CARD_3.def4]
  obtain ⟨B, hB, hsub⟩ := hpsi.2
  exact ORDINAL3.th4 hB (fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ y).mp hy; exact hsub y ((RELAT_1.rng_iff psi y).mpr ⟨x, RELAT_1.th86 _ hxy⟩))

/-- `ZF_REFLE:12` (`Th12`): `On (Rank A) = A`. -/
theorem th12 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL1.On (CLASSES1.Rank A) = A := by
  apply TARSKI.th1; intro x
  rw [ORDINAL1.def9]
  exact ⟨fun ⟨hxR, hxO⟩ => (ord_mem_Rank_iff hA hxO).mp hxR,
         fun hxA => ⟨(ord_mem_Rank_iff hA (ORDINAL1.th13 hA hxA)).mpr hxA, ORDINAL1.th13 hA hxA⟩⟩

/-- `ZF_REFLE:13` (`Th13`): `psi | Rank A = psi | A`. -/
theorem th13 {psi A : TarskiSet.{u}} (hpsi : ORDINAL2.isOrdinalSequence psi) (hA : ORDINAL1.isOrdinal A) :
    RELAT_1.restrict psi (CLASSES1.Rank A) = RELAT_1.restrict psi A := by
  have hfun1 := FUNCT_1.restrict_isFunction hpsi.1.1 (X := CLASSES1.Rank A)
  have hfun2 := FUNCT_1.restrict_isFunction hpsi.1.1 (X := A)
  have hdom : RELAT_1.dom (RELAT_1.restrict psi (CLASSES1.Rank A)) = RELAT_1.dom (RELAT_1.restrict psi A) := by
    rw [RELAT_1.th61, RELAT_1.th61]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (ord_mem_Rank_iff hA (ORDINAL1.th13 hpsi.1.2 h1)).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (ord_mem_Rank_iff hA (ORDINAL1.th13 hA h2)).mpr h2⟩⟩
  refine FUNCT_1.th2 hfun1 hfun2 hdom fun x hx => ?_
  rw [FUNCT_1.th47 hpsi.1.1.2 hx, FUNCT_1.th47 hpsi.1.1.2 (hdom ▸ hx)]

/-- `ZF_REFLE` redefinition: `union(phi, a)` is an `Ordinal of W`. -/
theorem redef_unionOrd {phi W a : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : ORDINAL2.isOrdinalSequence phi) (ha : ORDINAL4.isOrdinalOf W a) :
    ORDINAL4.isOrdinalOf W (unionOrd phi W a) := by
  unfold unionOrd
  have hK : ORDINAL2.isOrdinalSequence (RELAT_1.restrict phi (CLASSES1.Rank a)) := th9 hphi ha.1
  have hAO : ORDINAL1.isOrdinal (CARD_3.Union (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a)))) := th11 hK
  have hRaW : CLASSES1.Rank a ∈ W := (CLASSES2.th25 hW.1.2 ha.1 (ord_in_On.mp ha)).2
  have hdomK : RELAT_1.dom (RELAT_1.restrict phi (CLASSES1.Rank a)) ∈ W :=
    hW.1.2.1 _ _ hRaW RELAT_1.th58
  have hdomWK : RELAT_1.dom (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a))) ∈ W :=
    hW.1.2.1 _ _ hdomK (fun x hx => by
      obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff _ x).mp hx
      exact (RELAT_1.dom_iff _ x).mpr ⟨y, RELAT_1.th86 _ hxy⟩)
  have hWKfun : FUNCT_1.isFunction (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a))) :=
    FUNCT_1.restrictRng_isFunction hK.1.1
  have hrng_sub : RELAT_1.rng (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a))) ⊆ W :=
    RELAT_1.th85
  have hcard_le : CARD_1.card (RELAT_1.rng (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a)))) ⊆
      CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a)))) := by
    rw [← RELAT_1.th113]
    exact CARD_1.th67 hWKfun
  have hd_card : CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a)))) ∈ CARD_1.card W :=
    (CLASSES2.th1 hW.1.2.1 hdomWK).2
  have hneq : ¬ TARSKI.are_equipotent (RELAT_1.rng (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a)))) W :=
    fun heq => ORDINAL1.not_mem_self _ (hcard_le _ (((CARD_1.th5 _ _).mp heq).symm ▸ hd_card))
  have hrngW : RELAT_1.rng (RELAT_1.restrictRng W (RELAT_1.restrict phi (CLASSES1.Rank a))) ∈ W :=
    (hW.1.2.2.2 _ hrng_sub).resolve_left hneq
  exact ⟨hAO, (CLASSES2.th59 hW hrngW).2.1⟩

/-- `ZF_REFLE:14` (`Th14`): `union(phi, a) = Union (phi | a) ∧ union(phi | a, a) = Union (phi | a)`. -/
theorem th14 {W phi a : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (hphi : ORDINAL4.isOrdinalSequenceOf W phi) (ha : ORDINAL4.isOrdinalOf W a) :
    unionOrd phi W a = CARD_3.Union (RELAT_1.restrict phi a) ∧
    unionOrd (RELAT_1.restrict phi a) W a = CARD_3.Union (RELAT_1.restrict phi a) := by
  have hOS := osOf_isOS hW hphi
  have hresW : RELAT_1.rng (RELAT_1.restrict phi a) ⊆ W := fun y hy =>
    (on_mem_iff.mp (osOf_rng hphi y (RELAT_1.th70 y hy))).1
  have hcorest : RELAT_1.restrictRng W (RELAT_1.restrict phi a) = RELAT_1.restrict phi a :=
    RELAT_1.th94 (FUNCT_1.restrict_isFunction hOS.1.1).1 hresW
  have h1 : unionOrd phi W a = CARD_3.Union (RELAT_1.restrict phi a) := by
    unfold unionOrd; rw [th13 hOS ha.1, hcorest]
  have hresOS : ORDINAL2.isOrdinalSequence (RELAT_1.restrict phi a) := by
    refine ⟨⟨FUNCT_1.restrict_isFunction hOS.1.1, ?_⟩, ORDINAL1.On W, CLASSES2.th46 hW, fun y hy =>
      osOf_rng hphi y (RELAT_1.th70 y hy)⟩
    show ORDINAL1.isOrdinal (RELAT_1.dom (RELAT_1.restrict phi a))
    rw [RELAT_1.th62 (osOf_dom hW hphi ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))]
    exact ha.1
  have h2 : unionOrd (RELAT_1.restrict phi a) W a = CARD_3.Union (RELAT_1.restrict phi a) := by
    unfold unionOrd
    rw [th13 hresOS ha.1, RELAT_1.th74 (fun _ h => h), hcorest]
  exact ⟨h1, h2⟩

/-- `ZF_REFLE` redefinition: `a ∪ b` is an `Ordinal of W`. -/
theorem redef_union_ordinal {W a b : TarskiSet.{u}}
    (ha : ORDINAL4.isOrdinalOf W a) (hb : ORDINAL4.isOrdinalOf W b) :
    ORDINAL4.isOrdinalOf W (a ∪ b) := by
  rcases ORDINAL1.th16 ha.1 hb.1 with h | h
  · rw [XBOOLE_1.th12 h]; exact hb
  · rw [XBOOLE_0.union_comm, XBOOLE_1.th12 (ha.1.1 b h)]; exact ha

/-- `ZF_REFLE` registration: `W` has a non-empty element. -/
theorem exists_nonempty_elem {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ∃ x, x ∈ W ∧ x ≠ ∅ :=
  ⟨TARSKI.singleton ∅, CLASSES2.th57 hW (CLASSES2.th56 hW),
   fun h0 => by have h : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton ∅ := (TARSKI.def1 ∅ ∅).mpr rfl; rw [h0] at h; exact (XBOOLE_0.empty_iff ∅).mp h⟩

/-- `ZF_REFLE` mode `Subclass of W`: non-empty subset of `W`. -/
def isSubclassOf (S W : TarskiSet.{u}) : Prop := S ≠ ∅ ∧ S ⊆ W

/-- `ZF_REFLE:def 2` (`Def2`): `DOMAIN-yielding` T-Sequence of `W`. -/
def isDOMAINYielding (W L : TarskiSet.{u}) : Prop := RELAT_1.dom L = ORDINAL1.On W

/-- `ZF_REFLE` mode `DOMAIN-Sequence of W`: non-empty-valued `DOMAIN-yielding` T-Sequence of `W`. -/
def isDOMAINSequenceOf (W L : TarskiSet.{u}) : Prop :=
  ORDINAL1.isTSequenceOf L W ∧ isDOMAINYielding W L ∧ ¬ ((∅ : TarskiSet.{u}) ∈ RELAT_1.rng L)

/-- `ZF_REFLE` registration: existence of a `DOMAIN-Sequence of W`. -/
theorem exists_DOMAINSequence {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ∃ L, isDOMAINSequenceOf W L := by
  obtain ⟨D, hDW, hDne⟩ := exists_nonempty_elem hW
  obtain ⟨L, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (ORDINAL1.On W) (fun _ => D)
  refine ⟨L, ⟨⟨hfun, by change ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hdom]; exact CLASSES2.th46 hW⟩, ?_⟩, hdom, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [happ a (hdom ▸ ha)]; exact hDW
  · intro h0
    obtain ⟨a, ha, heq⟩ := (FUNCT_1.def3 hfun.2).mp h0
    rw [happ a (hdom ▸ ha)] at heq; exact hDne heq.symm

/-- `ZF_REFLE` redefinition: `Union L` is a `Subclass of W`. -/
theorem redef_Union_DOMAINSequence {W L : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (hL : isDOMAINSequenceOf W L) : isSubclassOf (CARD_3.Union L) W := by
  have h0in : ∅ ∈ RELAT_1.dom L := hL.2.1.symm ▸ ord_in_On.mp (ORDINAL4.zeroOf_isOrdinalOf hW)
  have hL0rng : FUNCT_1.apply L ∅ ∈ RELAT_1.rng L := FUNCT_1.th3 hL.1.1.1.2 h0in
  have hL0ne : FUNCT_1.apply L ∅ ≠ ∅ := fun h0 => hL.2.2 (h0 ▸ hL0rng)
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hL0ne
  refine ⟨fun h0 => (XBOOLE_0.empty_iff z).mp (h0 ▸ (TARSKI.def4 (RELAT_1.rng L) z).mpr ⟨_, hz, hL0rng⟩), ?_⟩
  intro x hx
  obtain ⟨Y, hxY, hYr⟩ := (TARSKI.def4 (RELAT_1.rng L) x).mp hx
  exact hW.1.1 Y (hL.1.2 Y hYr) x hxY

/-- `ZF_REFLE:15` (`Th15`): `a ∈ dom L`. -/
theorem th15 {W L a : TarskiSet.{u}} (hL : isDOMAINSequenceOf W L) (ha : ORDINAL4.isOrdinalOf W a) :
    a ∈ RELAT_1.dom L :=
  hL.2.1.symm ▸ ord_in_On.mp ha

/-- `ZF_REFLE:16` (`Th16`): `L.a ⊆ Union L`. -/
theorem th16 {W L a : TarskiSet.{u}} (hL : isDOMAINSequenceOf W L) (ha : ORDINAL4.isOrdinalOf W a) :
    FUNCT_1.apply L a ⊆ CARD_3.Union L := fun z hz =>
  (TARSKI.def4 (RELAT_1.rng L) z).mpr ⟨_, hz, FUNCT_1.th3 hL.1.1.1.2 (th15 hL ha)⟩

/-- `ZF_REFLE:17` (`Th17`): `NAT, VAR are_equipotent`. -/
theorem th17 : TARSKI.are_equipotent (ORDINAL1.omega : TarskiSet.{u}) ZF_LANG.VAR := by
  -- Bijection n ↦ n + 5 from ω to VAR = {k ∈ ω | 5 ≤ k}
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (ORDINAL1.omega : TarskiSet.{u}) (fun n => ZF_LANG.varX n)
  have h11 : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun x1 x2 hx1 hx2 heq => ?_
    rw [happ x1 (hdom ▸ hx1), happ x2 (hdom ▸ hx2)] at heq
    have hx1N : ORDINAL1.isNatural x1 := (ORDINAL1.def12 x1).mpr (hdom ▸ hx1)
    have hx2N : ORDINAL1.isNatural x2 := (ORDINAL1.def12 x2).mpr (hdom ▸ hx2)
    unfold ZF_LANG.varX at heq
    have natC : ∀ {n : TarskiSet.{u}}, ORDINAL1.isNatural n → XCMPLX_0.isComplex n := fun hn =>
      NUMBERS.th11 _ (NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn)))
    rw [XCMPLX_0.add_comm (natC ZF_LANG.num5_isNat) (natC hx1N),
        XCMPLX_0.add_comm (natC ZF_LANG.num5_isNat) (natC hx2N)] at heq
    exact XCMPLX_1.th2 (natC hx1N) (natC hx2N) (natC ZF_LANG.num5_isNat) heq
  have hrng : RELAT_1.rng f = ZF_LANG.VAR := by
    apply TARSKI.th1; intro z
    rw [FUNCT_1.def3 hfun.2]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [happ n (hdom ▸ hn)]
      exact ZF_LANG.varX_isVariable ((ORDINAL1.def12 n).mpr (hdom ▸ hn))
    · intro hz
      have ⟨hzN, h5z⟩ := ZF_LANG.mem_VAR.mp hz
      obtain ⟨k, hkN, hkeq⟩ := NAT_1.th10 ZF_LANG.num5_isNat hzN h5z
      refine ⟨k, hdom.symm ▸ (ORDINAL1.def12 k).mp hkN, ?_⟩
      rw [happ k ((ORDINAL1.def12 k).mp hkN)]
      exact hkeq
  refine ⟨f, fun x hx => ?_, fun y hy => ?_, fun x y z u hxy hzu => ?_⟩
  · exact ⟨FUNCT_1.apply f x, hrng ▸ FUNCT_1.th3 hfun.2 (hdom.symm ▸ hx),
      (FUNCT_1.th1 hfun.2).mpr ⟨hdom.symm ▸ hx, rfl⟩⟩
  · obtain ⟨x, hx, hfx⟩ := (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hy)
    exact ⟨x, hdom ▸ hx, (FUNCT_1.th1 hfun.2).mpr ⟨hx, hfx⟩⟩
  · have ⟨hxd, hfy⟩ := (FUNCT_1.th1 hfun.2).mp hxy
    have ⟨hzd, hfu⟩ := (FUNCT_1.th1 hfun.2).mp hzu
    exact ⟨fun hxz => hfy.trans (hxz ▸ hfu.symm),
           fun hyu => (FUNCT_1.def4 f).mp h11 x z hxd hzd (hfy.symm.trans (hyu.trans hfu))⟩

/-- `ZF_REFLE:18` (unlabeled): `sup X ⊆ succ (union (On X))`. -/
theorem th18 (X : TarskiSet.{u}) :
    ORDINAL2.sup X ⊆ ORDINAL1.succ (TARSKI.union (ORDINAL1.On X)) :=
  ORDINAL3.th72 X

/-- `ZF_REFLE:19` (`Th19`): `X ∈ W → sup X ∈ W`. -/
theorem th19 {W X : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (hX : X ∈ W) :
    ORDINAL2.sup X ∈ W := by
  have hOnW : ORDINAL1.On X ∈ W := hW.1.2.1 X (ORDINAL1.On X) hX (ORDINAL2.th7 X)
  have hunionW : TARSKI.union (ORDINAL1.On X) ∈ W := (CLASSES2.th59 hW hOnW).2.1
  have hunionO : ORDINAL1.isOrdinal (TARSKI.union (ORDINAL1.On X)) :=
    ORDINAL3.th4 (ORDINAL2.sup_isOrdinal X) (fun y hy => by
      have ⟨_, hyO⟩ := (ORDINAL1.def9 X y).mp hy
      exact ORDINAL2.th19 hyO ((ORDINAL1.def9 X y).mp hy).1)
  have hsuccW : ORDINAL1.succ (TARSKI.union (ORDINAL1.On X)) ∈ W :=
    (CLASSES2.th5 hW.1.2 hunionO hunionW).1
  exact hW.1.2.1 _ _ hsuccW (th18 X)

-- ============================================================================
-- Helper Lemmas for the Reflection Theorem (Th20)
-- ============================================================================

/-- Identity ordinal sequence on `On W` is an increasing, continuous `Ordinal-Sequence of W`. -/
private theorem id_osOf {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ∃ phi, ORDINAL4.isOrdinalSequenceOf W phi ∧
      ORDINAL2.isIncreasing phi ∧ ORDINAL2.isContinuous phi ∧
      ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply phi a = a := by
  obtain ⟨phi, hphi, hval⟩ := sch_OrdSeqOfUnivEx hW (fun a b => b = a) fun a ha => ⟨a, ha, rfl⟩
  have hOS := osOf_isOS hW hphi
  have hdom := osOf_dom hW hphi
  have hinc : ORDINAL2.isIncreasing phi := fun A B hA hB hAB hBd => by
    have hB' : ORDINAL4.isOrdinalOf W B := ord_in_On.mpr (hdom ▸ hBd)
    have hA' : ORDINAL4.isOrdinalOf W A := ⟨hA, hW.1.1 B hB'.2 A hAB⟩
    rw [hval A hA', hval B hB']; exact hAB
  have hcont : ORDINAL2.isContinuous phi := fun A hA hAd hAne hAlim => by
    have hA' : ORDINAL4.isOrdinalOf W A := ord_in_On.mpr (hdom ▸ hAd)
    have hres_dom : RELAT_1.dom (RELAT_1.restrict phi A) = A :=
      RELAT_1.th62 (hdom.symm ▸ (CLASSES2.th46 hW).1 A (hdom ▸ hAd))
    have hresOS : ORDINAL2.isOrdinalSequence (RELAT_1.restrict phi A) := by
      refine ⟨⟨FUNCT_1.restrict_isFunction hOS.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [hres_dom]; exact hA⟩, ?_⟩
      obtain ⟨B, hB, hsub⟩ := hOS.2
      exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th70 y hy)⟩
    have hresInc : ORDINAL2.isIncreasing (RELAT_1.restrict phi A) := ORDINAL4.th15 hOS hA hinc
    have hlimSup := (ORDINAL4.th8 hresOS (hres_dom.symm ▸ hAne) (hres_dom.symm ▸ hAlim) hresInc).1
    have hsupEq : ORDINAL2.sequenceSup (RELAT_1.restrict phi A) = A := by
      apply TARSKI.th1; intro x
      constructor
      · intro hx
        have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hx
        obtain ⟨Y, hYO, hYrng, hxY⟩ := ORDINAL2.th21 hxO hx
        obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hresOS.1.1.2).mp hYrng
        have hzA : z ∈ A := hres_dom ▸ hz
        have hz' : ORDINAL4.isOrdinalOf W z := ⟨ORDINAL1.th13 hA hzA, hW.1.1 A hA'.2 z hzA⟩
        rw [FUNCT_1.th47 hOS.1.1.2 hz, hval z hz'] at hxY
        exact (ORDINAL1.th28 hA).mp hAlim z hzA |> fun hszA =>
          by rcases ORDINAL1.th14 hxO hz'.1 with hlt | rfl | hgt
             · exact ord_trans hA hlt hzA
             · exact hzA
             · exact False.elim (ORDINAL1.not_mem_self _ (hxY _ hgt))
      · intro hxA
        have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 hA hxA
        have hx' : ORDINAL4.isOrdinalOf W x := ⟨hxO, hW.1.1 A hA'.2 x hxA⟩
        have hxrng : x ∈ RELAT_1.rng (RELAT_1.restrict phi A) := by
          rw [← hval x hx', ← FUNCT_1.th47 hOS.1.1.2 (hres_dom.symm ▸ hxA)]
          exact FUNCT_1.th3 hresOS.1.1.2 (hres_dom.symm ▸ hxA)
        exact ORDINAL2.th19 hxO hxrng
    rw [hval A hA']; rw [hsupEq] at hlimSup; exact hlimSup
  exact ⟨phi, hphi, hinc, hcont, hval⟩

/-- Composition of two increasing continuous `Ordinal-Sequence of W` is increasing and continuous,
and every fixed point of `phi1 * phi2` is a common fixed point of `phi1` and `phi2`. -/
private theorem comp_inc_cont {W phi1 phi2 : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (hp1 : ORDINAL4.isOrdinalSequenceOf W phi1) (hp2 : ORDINAL4.isOrdinalSequenceOf W phi2)
    (hi1 : ORDINAL2.isIncreasing phi1) (hc1 : ORDINAL2.isContinuous phi1)
    (hi2 : ORDINAL2.isIncreasing phi2) (hc2 : ORDINAL2.isContinuous phi2) :
    let gamma := RELAT_1.comp phi2 phi1
    ORDINAL4.isOrdinalSequenceOf W gamma ∧
    ORDINAL2.isIncreasing gamma ∧ ORDINAL2.isContinuous gamma ∧
    ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply gamma a = a →
      FUNCT_1.apply phi1 a = a ∧ FUNCT_1.apply phi2 a = a := by
  intro gamma
  have hgam := ORDINAL4.comp_isOrdinalSequenceOf hW hp2 hp1
  have hOS1 := osOf_isOS hW hp1
  have hOS2 := osOf_isOS hW hp2
  have hinc : ORDINAL2.isIncreasing gamma := by
    intro A B hA hB hAB hBd
    have hB' : ORDINAL4.isOrdinalOf W B := ord_in_On.mpr (osOf_dom hW hgam ▸ hBd)
    have hA' : ORDINAL4.isOrdinalOf W A := ⟨hA, hW.1.1 B hB'.2 A hAB⟩
    rw [FUNCT_1.th12 hOS2.1.1.2 hOS1.1.1.2 (ORDINAL4.th34 hW hgam hA'),
        FUNCT_1.th12 hOS2.1.1.2 hOS1.1.1.2 (ORDINAL4.th34 hW hgam hB')]
    exact hi1 _ _ (ORDINAL4.apply_isOrdinalOf hW hp2 hA').1 (ORDINAL4.apply_isOrdinalOf hW hp2 hB').1
      (hi2 A B hA hB hAB (ORDINAL4.th34 hW hp2 hB'))
      (ORDINAL4.th34 hW hp1 (ORDINAL4.apply_isOrdinalOf hW hp2 hB'))
  have hcont : ORDINAL2.isContinuous gamma := ORDINAL4.th17 hOS2 hOS1 hi2 hc2 hc1 rfl
  refine ⟨hgam, hinc, hcont, fun a ha hfix => ?_⟩
  have h1 : a ⊆ FUNCT_1.apply phi2 a := ORDINAL4.th10 hOS2 hi2 ha.1 (ORDINAL4.th34 hW hp2 ha)
  have h2 : FUNCT_1.apply phi2 a ⊆ FUNCT_1.apply phi1 (FUNCT_1.apply phi2 a) :=
    ORDINAL4.th10 hOS1 hi1 (ORDINAL4.apply_isOrdinalOf hW hp2 ha).1 (ORDINAL4.th34 hW hp1 (ORDINAL4.apply_isOrdinalOf hW hp2 ha))
  rw [FUNCT_1.th12 hOS2.1.1.2 hOS1.1.1.2 (ORDINAL4.th34 hW hgam ha)] at hfix
  rw [hfix] at h2
  have hp2a : FUNCT_1.apply phi2 a = a := XBOOLE_0.def10.mpr ⟨h2, h1⟩
  rw [hp2a] at hfix
  exact ⟨hfix, hp2a⟩

/-- For a finite set `S` of variables and `f : VAR → Union (L | a)` where `a ≠ ∅` is a limit ordinal
and `L` is monotone, there exists `b ∈ a` such that `f.y ∈ L.b` for every `y ∈ S`. -/
private theorem finite_vars_bounded {W L a f S : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hL : isDOMAINSequenceOf W L)
    (hmono : ∀ a1 a2, ORDINAL4.isOrdinalOf W a1 → ORDINAL4.isOrdinalOf W a2 → a1 ∈ a2 →
      FUNCT_1.apply L a1 ⊆ FUNCT_1.apply L a2)
    (ha : ORDINAL4.isOrdinalOf W a) (hane : a ≠ ∅)
    (hLa : FUNCT_1.apply L a = CARD_3.Union (RELAT_1.restrict L a))
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR (FUNCT_1.apply L a))
    (hSfin : FINSET_1.isFinite S) (hSsub : S ⊆ ZF_LANG.VAR) :
    ∃ b, ORDINAL4.isOrdinalOf W b ∧ b ∈ a ∧ ∀ y, y ∈ S → FUNCT_1.apply f y ∈ FUNCT_1.apply L b := by
  have hLane : FUNCT_1.apply L a ≠ ∅ := fun h0 => hL.2.2 (h0 ▸ FUNCT_1.th3 hL.1.1.1.2 (th15 hL ha))
  have ⟨hffun, hfdom, hfrng⟩ := isFunctionOf_parts hLane hf
  have hres_dom : RELAT_1.dom (RELAT_1.restrict L a) = a :=
    RELAT_1.th62 (hL.2.1.symm ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))
  -- Induct on finite subsets S
  refine FINSET_1.sch_Finite (A := S) (fun T => T ⊆ ZF_LANG.VAR →
      ∃ b, ORDINAL4.isOrdinalOf W b ∧ b ∈ a ∧ ∀ y, y ∈ T → FUNCT_1.apply f y ∈ FUNCT_1.apply L b)
    hSfin ?_ ?_ hSsub
  · intro _
    have h0a : ∅ ∈ a := by
      rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal ha.1 with h | h | h
      · exact h
      · exact False.elim (hane h.symm)
      · exact False.elim ((XBOOLE_0.empty_iff a).mp h)
    exact ⟨∅, ORDINAL4.zeroOf_isOrdinalOf hW, h0a, fun y hy => False.elim ((XBOOLE_0.empty_iff y).mp hy)⟩
  · intro x T _ _ hIH hsub
    obtain ⟨b1, hb1, hb1a, hTb1⟩ := hIH (fun z hz => hsub z ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz)))
    have hxV : x ∈ ZF_LANG.VAR := hsub x ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
    have hfxLa : FUNCT_1.apply f x ∈ CARD_3.Union (RELAT_1.restrict L a) :=
      hLa ▸ hfrng _ (FUNCT_1.th3 hffun.2 (hfdom.symm ▸ hxV))
    obtain ⟨Y, hfxY, hYrng⟩ := (TARSKI.def4 _ _).mp hfxLa
    obtain ⟨b2, hb2d, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hL.1.1.1).2).mp hYrng
    have hb2a : b2 ∈ a := hres_dom ▸ hb2d
    have hb2 : ORDINAL4.isOrdinalOf W b2 := ⟨ORDINAL1.th13 ha.1 hb2a, hW.1.1 a ha.2 b2 hb2a⟩
    rw [FUNCT_1.th47 hL.1.1.1.2 hb2d] at hfxY
    rcases ORDINAL1.th14 hb1.1 hb2.1 with hlt | rfl | hgt
    · refine ⟨b2, hb2, hb2a, fun y hy => ?_⟩
      rcases (XBOOLE_0.unionSet_iff _ _ _).mp hy with hT | hx'
      · exact hmono b1 b2 hb1 hb2 hlt _ (hTb1 y hT)
      · rw [(TARSKI.def1 _ _).mp hx']; exact hfxY
    · refine ⟨b1, hb1, hb1a, fun y hy => ?_⟩
      rcases (XBOOLE_0.unionSet_iff _ _ _).mp hy with hT | hx'
      · exact hTb1 y hT
      · rw [(TARSKI.def1 _ _).mp hx']; exact hfxY
    · refine ⟨b1, hb1, hb1a, fun y hy => ?_⟩
      rcases (XBOOLE_0.unionSet_iff _ _ _).mp hy with hT | hx'
      · exact hTb1 y hT
      · rw [(TARSKI.def1 _ _).mp hx']; exact hmono b2 b1 hb2 hb1 hgt _ hfxY

-- ============================================================================
-- The Reflection Theorem (Th20) and Addenda (Th21)
-- ============================================================================

/-- `ZF_REFLE:20` (unlabeled, **The Reflection Theorem**):
For a monotone continuous `DOMAIN-Sequence` `L` of a Universe `W` containing `omega`,
every ZF-formula `H` admits an increasing continuous `Ordinal-Sequence` `phi` of `W`
such that for every nonzero fixed point `a` of `phi` and every `f : VAR → L.a`,
`Union L, (Union L)!f |= H ↔ L.a, f |= H`. -/
theorem th20 {W L : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) (hL : isDOMAINSequenceOf W L)
    (hom : ORDINAL1.omega ∈ W)
    (hmono : ∀ a b, ORDINAL4.isOrdinalOf W a → ORDINAL4.isOrdinalOf W b → a ∈ b →
      FUNCT_1.apply L a ⊆ FUNCT_1.apply L b)
    (hlimL : ∀ a, ORDINAL4.isOrdinalOf W a → a ≠ ∅ → ORDINAL1.isLimitOrdinal a →
      FUNCT_1.apply L a = CARD_3.Union (RELAT_1.restrict L a)) :
    ∀ H, ZF_LANG.isZFFormula H →
      ∃ phi, ORDINAL4.isOrdinalSequenceOf W phi ∧
        ORDINAL2.isIncreasing phi ∧ ORDINAL2.isContinuous phi ∧
        ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply phi a = a → a ≠ ∅ →
          ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR (FUNCT_1.apply L a) →
            (ZF_MODEL.satisfies (CARD_3.Union L) (ZF_LANG1.castCodomain (CARD_3.Union L) f) H ↔
             ZF_MODEL.satisfies (FUNCT_1.apply L a) f H) := by
  classical
  let M := CARD_3.Union L
  have ⟨hMne, _⟩ := redef_Union_DOMAINSequence hW hL
  have hLa_ne : ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply L a ≠ ∅ :=
    fun a ha h0 => hL.2.2 (h0 ▸ FUNCT_1.th3 hL.1.1.1.2 (th15 hL ha))
  have hLa_W : ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply L a ∈ W :=
    fun a ha => hL.1.2 _ (FUNCT_1.th3 hL.1.1.1.2 (th15 hL ha))
  have hVAR_W : ZF_LANG.VAR ∈ W := by
    have hcard_eq : CARD_1.card ZF_LANG.VAR = CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) :=
      ((CARD_1.th5 _ _).mp th17).symm
    have hVAR_sub : ZF_LANG.VAR ⊆ W := fun z hz =>
      hW.1.1 ORDINAL1.omega hom z (ZF_LANG.mem_VAR.mp hz |>.1 |> (ORDINAL1.def12 z).mp)
    have hom_lt : CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) ∈ CARD_1.card W :=
      (CLASSES2.th1 hW.1.2.1 hom).2
    have hneq : ¬ TARSKI.are_equipotent ZF_LANG.VAR W := fun heq =>
      ORDINAL1.not_mem_self _ (((CARD_1.th5 _ _).mp heq) ▸ (hcard_eq.symm ▸ hom_lt))
    exact (hW.1.2.2.2 ZF_LANG.VAR hVAR_sub).resolve_left hneq
  have hcast : ∀ a f, ORDINAL4.isOrdinalOf W a → FUNCT_2.isFunctionOf f ZF_LANG.VAR (FUNCT_1.apply L a) →
      FUNCT_2.isFunctionOf (ZF_LANG1.castCodomain M f) ZF_LANG.VAR M :=
    fun a f ha hf => ZF_LANG1.def1 (fun h0 => (XBOOLE_0.empty_iff (ZF_LANG.varX ZF_LANG.num0)).mp (h0 ▸ ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)) (hLa_ne a ha) hMne (th16 hL ha) hf
  -- Structural induction via ZF_LANG1.sch_ZFInduction
  refine ZF_LANG1.sch_ZFInduction (fun H =>
      ∃ phi, ORDINAL4.isOrdinalSequenceOf W phi ∧
        ORDINAL2.isIncreasing phi ∧ ORDINAL2.isContinuous phi ∧
        ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply phi a = a → a ≠ ∅ →
          ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR (FUNCT_1.apply L a) →
            (ZF_MODEL.satisfies M (ZF_LANG1.castCodomain M f) H ↔
             ZF_MODEL.satisfies (FUNCT_1.apply L a) f H)) ?_ ?_ ?_ ?_
  -- 1. Atomic cases: x1 '=' x2 and x1 'in' x2
  · intro x1 x2 hx1 hx2
    obtain ⟨phi, hphi, hinc, hcont, _⟩ := id_osOf hW
    refine ⟨⟨phi, hphi, hinc, hcont, fun a ha _ _ f hf => ?_⟩,
            ⟨phi, hphi, hinc, hcont, fun a ha _ _ f hf => ?_⟩⟩
    · rw [ZF_MODEL.th12 hMne hx1 hx2 (hcast a f ha hf), ZF_MODEL.th12 (hLa_ne a ha) hx1 hx2 hf]; rfl
    · rw [ZF_MODEL.th13 hMne hx1 hx2 (hcast a f ha hf), ZF_MODEL.th13 (hLa_ne a ha) hx1 hx2 hf]; rfl
  -- 2. Negation: 'not' H
  · intro H hH ⟨phi, hphi, hinc, hcont, href⟩
    refine ⟨phi, hphi, hinc, hcont, fun a ha hfix hne f hf => ?_⟩
    constructor
    · intro hn
      exact Classical.byContradiction fun hnn =>
        ((ZF_MODEL.th14 hMne hH (hcast a f ha hf)).mp ((href a ha hfix hne f hf).mpr ((ZF_MODEL.th14 (hLa_ne a ha) hH hf).mpr hnn))) hn
    · intro hn
      exact Classical.byContradiction fun hnn =>
        ((ZF_MODEL.th14 (hLa_ne a ha) hH hf).mp ((href a ha hfix hne f hf).mp ((ZF_MODEL.th14 hMne hH (hcast a f ha hf)).mpr hnn))) hn
  -- 3. Conjunction: H1 '&' H2
  · intro H1 H2 hH1 hH2 ⟨phi1, hp1, hi1, hc1, hr1⟩ ⟨phi2, hp2, hi2, hc2, hr2⟩
    have ⟨hgam, hig, hcg, hfixg⟩ := comp_inc_cont hW hp1 hp2 hi1 hc1 hi2 hc2
    refine ⟨RELAT_1.comp phi2 phi1, hgam, hig, hcg, fun a ha hfix hne f hf => ?_⟩
    have ⟨hfix1, hfix2⟩ := hfixg a ha hfix
    rw [ZF_MODEL.th15 hH1 hH2, ZF_MODEL.th15 hH1 hH2,
        hr1 a ha hfix1 hne f hf, hr2 a ha hfix2 hne f hf]
  -- 4. Universal quantification: All(x0, H9)
  · intro H9 x0 hH9 hx0 ⟨phi, hphi, hiPhi, hcPhi, hRefH9⟩
    -- Define witness predicate P(h, a) for h ∈ Funcs(VAR, M)
    let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun h a =>
      (∃ m, m ∈ M ∧ m ∈ FUNCT_1.apply L a ∧ ZF_MODEL.satisfies M (FUNCT_7.update h x0 m) (ZF_LANG.negForm H9)) ∨
      (a = ORDINAL4.zeroOf W ∧ ¬ ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update h x0 m) (ZF_LANG.negForm H9))
    have hPex : ∀ h, h ∈ FUNCT_2.Funcs ZF_LANG.VAR M → ∃ a, ORDINAL4.isOrdinalOf W a ∧ P h a := by
      intro h _
      by_cases hex : ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update h x0 m) (ZF_LANG.negForm H9)
      · obtain ⟨m, hmM, hsat⟩ := hex
        obtain ⟨Y, hmY, hYrng⟩ := (TARSKI.def4 (RELAT_1.rng L) m).mp hmM
        obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hL.1.1.1.2).mp hYrng
        exact ⟨a, ord_in_On.mpr (hL.2.1 ▸ ha), Or.inl ⟨m, hmM, hmY, hsat⟩⟩
      · exact ⟨ORDINAL4.zeroOf W, ORDINAL4.zeroOf_isOrdinalOf hW, Or.inr ⟨rfl, hex⟩⟩
    obtain ⟨rho, hrhofun, hrhodom, hrhospec⟩ := sch_ALFA9Universe hW P hPex
    -- Define si : Ordinal-Sequence of W by si.a = sup (rho .: Funcs(VAR, L.a))
    have hsiEx : ∀ a, ORDINAL4.isOrdinalOf W a →
        ∃ b, ORDINAL4.isOrdinalOf W b ∧ b = ORDINAL2.sup (RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a))) := by
      intro a ha
      have hFuncsW : FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a) ∈ W :=
        (CLASSES2.th61 hW hVAR_W (hLa_W a ha)).2
      have himg_sub : RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a)) ⊆ W := by
        intro y hy
        obtain ⟨h, hhy, hhF⟩ := (RELAT_1.def13 rho _ y).mp hy
        have hhM : h ∈ FUNCT_2.Funcs ZF_LANG.VAR M := FUNCT_5.th56 (th16 hL ha) h hhF
        have hyeq : y = FUNCT_1.apply rho h := ((FUNCT_1.th1 hrhofun.2).mp hhy).2
        obtain ⟨a1, ha1, ha1eq, _, _⟩ := hrhospec h hhM
        rw [hyeq, ← ha1eq]; exact ha1.2
      have hcard_le : CARD_1.card (RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a))) ⊆
          CARD_1.card (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a)) := CARD_1.th67 hrhofun
      have hFuncs_lt : CARD_1.card (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a)) ∈ CARD_1.card W :=
        (CLASSES2.th1 hW.1.2.1 hFuncsW).2
      have hneq : ¬ TARSKI.are_equipotent (RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a))) W :=
        fun heq => ORDINAL1.not_mem_self _ (hcard_le _ (((CARD_1.th5 _ _).mp heq).symm ▸ hFuncs_lt))
      have himgW : RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a)) ∈ W :=
        (hW.1.2.2.2 _ himg_sub).resolve_left hneq
      exact ⟨ORDINAL2.sup _, ⟨ORDINAL2.sup_isOrdinal _, th19 hW himgW⟩, rfl⟩
    obtain ⟨si, hsi, hsiVal⟩ := sch_OrdSeqOfUnivEx hW
      (fun a b => b = ORDINAL2.sup (RELAT_1.image rho (FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a)))) hsiEx
    -- Define ksi by UOSExist: ksi.0 = si.0, ksi.(succ a) = succ (si.(succ a) ∪ ksi.a), ksi.a = union(ksi|a, a)
    let Cksi : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun a x =>
      ORDINAL1.succ (FUNCT_1.apply si (ORDINAL1.succ a) ∪ x)
    let Dksi : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun a K =>
      if h : ORDINAL2.isOrdinalSequence K then unionOrd K W a else ∅
    have hCksi : ∀ a x, ORDINAL4.isOrdinalOf W a → ORDINAL4.isOrdinalOf W x → ORDINAL4.isOrdinalOf W (Cksi a x) :=
      fun a x ha hx => ORDINAL4.succ_isOrdinalOf hW
        (redef_union_ordinal (ORDINAL4.apply_isOrdinalOf hW hsi (ORDINAL4.succ_isOrdinalOf hW ha)) hx)
    have hDksi : ∀ a K, ORDINAL4.isOrdinalOf W a → ORDINAL1.isTSequence K → ORDINAL4.isOrdinalOf W (Dksi a K) := fun a K ha _ => by
      by_cases h : ORDINAL2.isOrdinalSequence K
      · simp only [Dksi, dite_eq_left h]; exact redef_unionOrd hW h ha
      · simp only [Dksi, dite_eq_right h]; exact ORDINAL4.zeroOf_isOrdinalOf hW
    obtain ⟨ksi, hksi, hksi0, hksiSucc, hksiLim⟩ :=
      sch_UOSExist hW (ORDINAL4.apply_isOrdinalOf hW hsi (ORDINAL4.zeroOf_isOrdinalOf hW)) Cksi Dksi hCksi hDksi
    have hksiOS := osOf_isOS hW hksi
    -- Helper: ksi.a = Union (ksi | a) for nonzero limit a
    have hksiLimEq : ∀ a, ORDINAL4.isOrdinalOf W a → a ≠ ∅ → ORDINAL1.isLimitOrdinal a →
        FUNCT_1.apply ksi a = CARD_3.Union (RELAT_1.restrict ksi a) := by
      intro a ha hne hlimA
      have hresOS : ORDINAL2.isOrdinalSequence (RELAT_1.restrict ksi a) := by
        refine ⟨⟨FUNCT_1.restrict_isFunction hksiOS.1.1, ?_⟩, ORDINAL1.On W, CLASSES2.th46 hW,
          fun y hy => osOf_rng hksi y (RELAT_1.th70 y hy)⟩
        show ORDINAL1.isOrdinal (RELAT_1.dom (RELAT_1.restrict ksi a))
        rw [RELAT_1.th62 (osOf_dom hW hksi ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))]
        exact ha.1
      rw [hksiLim a ha hne hlimA]
      simp only [Dksi, dite_eq_left hresOS]
      exact (th14 hW hksi ha).2
    -- Prove ksi is increasing
    have hksiInc : ORDINAL2.isIncreasing ksi := by
      intro A B hA hB hAB hBd
      have hB' : ORDINAL4.isOrdinalOf W B := ord_in_On.mpr (osOf_dom hW hksi ▸ hBd)
      have hA' : ORDINAL4.isOrdinalOf W A := ⟨hA, hW.1.1 B hB'.2 A hAB⟩
      revert hAB
      refine sch_UniverseInd hW (fun c => A ∈ c → FUNCT_1.apply ksi A ∈ FUNCT_1.apply ksi c) ?_ ?_ ?_ B hB'
      · intro h; exact False.elim ((XBOOLE_0.empty_iff A).mp h)
      · intro c hc hIH hAsc
        have hksi_lt : FUNCT_1.apply ksi c ∈ FUNCT_1.apply ksi (ORDINAL1.succ c) := by
          rw [hksiSucc c hc]
          have hsub : FUNCT_1.apply ksi c ⊆ FUNCT_1.apply si (ORDINAL1.succ c) ∪ FUNCT_1.apply ksi c :=
            fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)
          have huO := (redef_union_ordinal (ORDINAL4.apply_isOrdinalOf hW hsi (ORDINAL4.succ_isOrdinalOf hW hc))
            (ORDINAL4.apply_isOrdinalOf hW hksi hc)).1
          have hksO := (ORDINAL4.apply_isOrdinalOf hW hksi hc).1
          rcases ORDINAL1.th14 hksO huO with hlt | heq | hgt
          · exact ord_trans (ORDINAL1.th17 huO) hlt (ORDINAL1.th6 _)
          · exact Eq.subst (motive := fun t => t ∈ ORDINAL1.succ (FUNCT_1.apply si (ORDINAL1.succ c) ∪ FUNCT_1.apply ksi c)) heq.symm (ORDINAL1.th6 _)
          · exact False.elim (ORDINAL1.not_mem_self _ (hsub _ hgt))
        rcases (XBOOLE_0.unionSet_iff _ _ _).mp hAsc with hAc | hAe
        · exact ord_trans (ORDINAL4.apply_isOrdinalOf hW hksi (ORDINAL4.succ_isOrdinalOf hW hc)).1 (hIH hAc) hksi_lt
        · rw [(TARSKI.def1 _ _).mp hAe]; exact hksi_lt
      · intro c hc hcne hclim _ hAc
        have hsAc : ORDINAL1.succ A ∈ c := (ORDINAL1.th28 hc.1).mp hclim A hAc
        have hsA' : ORDINAL4.isOrdinalOf W (ORDINAL1.succ A) := ORDINAL4.succ_isOrdinalOf hW hA'
        have hltA : FUNCT_1.apply ksi A ∈ FUNCT_1.apply ksi (ORDINAL1.succ A) := by
          rw [hksiSucc A hA']
          have hsub : FUNCT_1.apply ksi A ⊆ FUNCT_1.apply si (ORDINAL1.succ A) ∪ FUNCT_1.apply ksi A :=
            fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)
          have huO := (redef_union_ordinal (ORDINAL4.apply_isOrdinalOf hW hsi hsA')
            (ORDINAL4.apply_isOrdinalOf hW hksi hA')).1
          rcases ORDINAL1.th14 (ORDINAL4.apply_isOrdinalOf hW hksi hA').1 huO with hlt | heq | hgt
          · exact ord_trans (ORDINAL1.th17 huO) hlt (ORDINAL1.th6 _)
          · exact Eq.subst (motive := fun t => t ∈ ORDINAL1.succ (FUNCT_1.apply si (ORDINAL1.succ A) ∪ FUNCT_1.apply ksi A)) heq.symm (ORDINAL1.th6 _)
          · exact False.elim (ORDINAL1.not_mem_self _ (hsub _ hgt))
        rw [hksiLimEq c hc hcne hclim]
        have hres_dom : RELAT_1.dom (RELAT_1.restrict ksi c) = c :=
          RELAT_1.th62 (osOf_dom hW hksi ▸ (CLASSES2.th46 hW).1 c (ord_in_On.mp hc))
        have hmem_rng : FUNCT_1.apply ksi (ORDINAL1.succ A) ∈ RELAT_1.rng (RELAT_1.restrict ksi c) := by
          rw [← FUNCT_1.th47 hksiOS.1.1.2 (hres_dom.symm ▸ hsAc)]
          exact FUNCT_1.th3 (FUNCT_1.restrict_isFunction hksiOS.1.1).2 (hres_dom.symm ▸ hsAc)
        exact (TARSKI.def4 _ _).mpr ⟨_, hltA, hmem_rng⟩
    -- Prove ksi is continuous
    have hksiCont : ORDINAL2.isContinuous ksi := by
      intro A hA hAd hAne hAlim
      have hA' : ORDINAL4.isOrdinalOf W A := ord_in_On.mpr (osOf_dom hW hksi ▸ hAd)
      have hres_dom : RELAT_1.dom (RELAT_1.restrict ksi A) = A :=
        RELAT_1.th62 (osOf_dom hW hksi ▸ (CLASSES2.th46 hW).1 A (ord_in_On.mp hA'))
      have hresOS : ORDINAL2.isOrdinalSequence (RELAT_1.restrict ksi A) := by
        refine ⟨⟨FUNCT_1.restrict_isFunction hksiOS.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [hres_dom]; exact hA⟩, ?_⟩
        obtain ⟨B, hB, hsub⟩ := hksiOS.2
        exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th70 y hy)⟩
      have hresInc : ORDINAL2.isIncreasing (RELAT_1.restrict ksi A) := ORDINAL4.th15 hksiOS hA hksiInc
      have hlimSup := (ORDINAL4.th8 hresOS (hres_dom.symm ▸ hAne) (hres_dom.symm ▸ hAlim) hresInc).1
      have hEq : FUNCT_1.apply ksi A = ORDINAL2.sequenceSup (RELAT_1.restrict ksi A) := by
        rw [hksiLimEq A hA' hAne hAlim]
        apply TARSKI.th1; intro C
        constructor
        · intro hC
          obtain ⟨X, hCX, hXrng⟩ := (TARSKI.def4 _ C).mp hC
          have hXO : ORDINAL1.isOrdinal X := ORDINAL2.th48 hresOS hXrng
          exact ord_trans (ORDINAL2.sup_isOrdinal _) hCX (ORDINAL2.th19 hXO hXrng)
        · intro hC
          have hCO : ORDINAL1.isOrdinal C := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hC
          obtain ⟨D, hDO, hDrng, hCD⟩ := ORDINAL2.th21 hCO hC
          obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hresOS.1.1.2).mp hDrng
          have hxA : x ∈ A := hres_dom ▸ hx
          have hsxA : ORDINAL1.succ x ∈ A := (ORDINAL1.th28 hA).mp hAlim x hxA
          have hlt : FUNCT_1.apply (RELAT_1.restrict ksi A) x ∈ FUNCT_1.apply (RELAT_1.restrict ksi A) (ORDINAL1.succ x) :=
            hresInc x (ORDINAL1.succ x) (ORDINAL1.th13 hA hxA) (ORDINAL1.th17 (ORDINAL1.th13 hA hxA))
              (ORDINAL1.th6 x) (hres_dom.symm ▸ hsxA)
          have hCin : C ∈ FUNCT_1.apply (RELAT_1.restrict ksi A) (ORDINAL1.succ x) := by
            have hsxO : ORDINAL1.isOrdinal (FUNCT_1.apply (RELAT_1.restrict ksi A) (ORDINAL1.succ x)) :=
              ORDINAL2.th48 hresOS (FUNCT_1.th3 hresOS.1.1.2 (hres_dom.symm ▸ hsxA))
            rcases ORDINAL1.th14 hCO hDO with h1 | rfl | h2
            · exact ord_trans hsxO h1 hlt
            · exact hlt
            · exact False.elim (ORDINAL1.not_mem_self _ (hCD _ h2))
          exact (TARSKI.def4 _ C).mpr ⟨_, hCin, FUNCT_1.th3 hresOS.1.1.2 (hres_dom.symm ▸ hsxA)⟩
      rw [hEq]; exact hlimSup
    -- Prove si.a ⊆ sup (si | a) for nonzero limit a, and hence si.a ⊆ ksi.a for all a
    have hsi_lim : ∀ a, ORDINAL4.isOrdinalOf W a → a ≠ ∅ → ORDINAL1.isLimitOrdinal a →
        FUNCT_1.apply si a ⊆ ORDINAL2.sequenceSup (RELAT_1.restrict si a) := by
      intro a ha hane hlimA A hA
      rw [hsiVal a ha] at hA
      have hAO : ORDINAL1.isOrdinal A := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hA
      obtain ⟨B, hBO, hBimg, hAB⟩ := ORDINAL2.th21 hAO hA
      obtain ⟨f, hBf, hfF⟩ := (RELAT_1.def13 rho _ B).mp hBimg
      have hfLa : FUNCT_2.isFunctionOf f ZF_LANG.VAR (FUNCT_1.apply L a) := FUNCT_2.th66 hfF
      have hBeq : B = FUNCT_1.apply rho f := ((FUNCT_1.th1 hrhofun.2).mp hBf).2
      have hfM : f ∈ FUNCT_2.Funcs ZF_LANG.VAR M := FUNCT_5.th56 (th16 hL ha) f hfF
      -- Bound Free H9 by some b ∈ a
      obtain ⟨b, hb, hba, hfb⟩ := finite_vars_bounded hW hL hmono ha hane (hlimL a ha hane hlimA)
        hfLa (ZF_LANG1.Free_isFinite hH9) (ZF_MODEL.Free_subset_VAR hH9)
      -- Build g : VAR → L.b agreeing with f on Free H9
      obtain ⟨e0, he0⟩ := XBOOLE_0.th7 (hLa_ne b hb)
      let gval : TarskiSet.{u} → TarskiSet.{u} := fun y =>
        if y ∈ ZF_MODEL.Free H9 then FUNCT_1.apply f y else e0
      obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda ZF_LANG.VAR gval
      have hgrng : RELAT_1.rng g ⊆ FUNCT_1.apply L b := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hz
        rw [hgapp y (hgdom ▸ hy)]
        by_cases hyf : y ∈ ZF_MODEL.Free H9
        · simp only [gval, ite_eq_left hyf]; exact hfb y hyf
        · simp only [gval, ite_eq_right hyf]; exact he0
      have hgF : g ∈ FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L b) :=
        (FUNCT_2.def2 _ _ _).mpr ⟨g, hgfun, rfl, hgdom, hgrng⟩
      have hgM : g ∈ FUNCT_2.Funcs ZF_LANG.VAR M := FUNCT_5.th56 (th16 hL hb) g hgF
      -- Show P f c ↔ P g c for all c (via Coincidence Lemma ZFMODEL1.th13)
      have hsat_iff : ∀ m, m ∈ M →
          (ZF_MODEL.satisfies M (FUNCT_7.update f x0 m) (ZF_LANG.negForm H9) ↔
           ZF_MODEL.satisfies M (FUNCT_7.update g x0 m) (ZF_LANG.negForm H9)) := by
        intro m hm
        have hfM' : FUNCT_2.isFunctionOf f ZF_LANG.VAR M := FUNCT_2.th66 hfM
        have hgM' : FUNCT_2.isFunctionOf g ZF_LANG.VAR M := FUNCT_2.th66 hgM
        have ⟨hffun, hfdom, _⟩ := isFunctionOf_parts hMne hfM'
        have huf := ZF_LANG1.redef_update hMne hfM' hx0 hm
        have hug := ZF_LANG1.redef_update hMne hgM' hx0 hm
        have hagree : ∀ y, ZF_LANG.isVariable y →
            FUNCT_1.apply (FUNCT_7.update f x0 m) y ≠ FUNCT_1.apply (FUNCT_7.update g x0 m) y →
            y ∉ ZF_MODEL.Free (ZF_LANG.negForm H9) := by
          intro y hy hne hyf
          rw [ZF_LANG1.th60 hH9] at hyf
          by_cases hyx : y = x0
          · subst hyx
            rw [FUNCT_7.th31 hffun (hfdom.symm ▸ hx0), FUNCT_7.th31 hgfun (hgdom.symm ▸ hx0)] at hne
            exact hne rfl
          · rw [FUNCT_7.th32 hffun (fun h => hyx h.symm), FUNCT_7.th32 hgfun (fun h => hyx h.symm),
                hgapp y hy] at hne
            simp only [gval, ite_eq_left hyf] at hne
            exact hne rfl
        exact ⟨ZFMODEL1.th13 hMne (ZF_LANG.reg_negForm_zf hH9) huf hug hagree,
               ZFMODEL1.th13 hMne (ZF_LANG.reg_negForm_zf hH9) hug huf fun y hy hne =>
                 hagree y hy (fun h => hne h.symm)⟩
      have hPiff : ∀ c, P f c ↔ P g c := fun c => by
        constructor <;> (rintro (⟨m, hmM, hmL, hs⟩ | ⟨h0, hno⟩))
        · exact Or.inl ⟨m, hmM, hmL, (hsat_iff m hmM).mp hs⟩
        · exact Or.inr ⟨h0, fun ⟨m, hmM, hs⟩ => hno ⟨m, hmM, (hsat_iff m hmM).mpr hs⟩⟩
        · exact Or.inl ⟨m, hmM, hmL, (hsat_iff m hmM).mpr hs⟩
        · exact Or.inr ⟨h0, fun ⟨m, hmM, hs⟩ => hno ⟨m, hmM, (hsat_iff m hmM).mp hs⟩⟩
      obtain ⟨af, haf, hafeq, hPaf, hminf⟩ := hrhospec f hfM
      obtain ⟨ag, hag, hageq, hPag, hming⟩ := hrhospec g hgM
      have hrhofg : FUNCT_1.apply rho f = FUNCT_1.apply rho g := by
        rw [← hafeq, ← hageq]
        exact XBOOLE_0.def10.mpr ⟨hminf ag hag ((hPiff ag).mpr hPag), hming af haf ((hPiff af).mp hPaf)⟩
      -- So B = rho.g ∈ rho.:Funcs(VAR, L.b), hence B ∈ si.b ∈ rng (si | a)
      have hB_in_sib : B ∈ FUNCT_1.apply si b := by
        rw [hsiVal b hb]
        refine ORDINAL2.th19 hBO ?_
        rw [hBeq, hrhofg]
        exact (RELAT_1.def13 rho _ _).mpr ⟨g, (FUNCT_1.th1 hrhofun.2).mpr ⟨hrhodom.symm ▸ hgM, rfl⟩, hgF⟩
      have hsi_res_dom : RELAT_1.dom (RELAT_1.restrict si a) = a :=
        RELAT_1.th62 (osOf_dom hW hsi ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))
      have hsib_rng : FUNCT_1.apply si b ∈ RELAT_1.rng (RELAT_1.restrict si a) := by
        rw [← FUNCT_1.th47 (osOf_isOS hW hsi).1.1.2 (hsi_res_dom.symm ▸ hba)]
        exact FUNCT_1.th3 (FUNCT_1.restrict_isFunction (osOf_isOS hW hsi).1.1).2 (hsi_res_dom.symm ▸ hba)
      have hsib_in : FUNCT_1.apply si b ∈ ORDINAL2.sequenceSup (RELAT_1.restrict si a) :=
        ORDINAL2.th19 (ORDINAL4.apply_isOrdinalOf hW hsi hb).1 hsib_rng
      have hB_in_sup : B ∈ ORDINAL2.sequenceSup (RELAT_1.restrict si a) :=
        ord_trans (ORDINAL2.sup_isOrdinal _) hB_in_sib hsib_in
      rcases ORDINAL1.th14 hAO hBO with hlt | rfl | hgt
      · exact ord_trans (ORDINAL2.sup_isOrdinal _) hlt hB_in_sup
      · exact hB_in_sup
      · exact False.elim (ORDINAL1.not_mem_self _ (hAB _ hgt))
    -- Prove si.a ⊆ ksi.a for all a
    have hsi_le_ksi : ∀ a, ORDINAL4.isOrdinalOf W a → FUNCT_1.apply si a ⊆ FUNCT_1.apply ksi a := by
      refine sch_UniverseInd hW (fun a => FUNCT_1.apply si a ⊆ FUNCT_1.apply ksi a) ?_ ?_ ?_
      · rw [hksi0]
      · intro a ha _
        rw [hksiSucc a ha]
        intro z hz
        have hzu : z ∈ FUNCT_1.apply si (ORDINAL1.succ a) ∪ FUNCT_1.apply ksi a :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)
        exact (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hzu)
      · intro a ha hane hlimA hIH z hz
        have hzSup := hsi_lim a ha hane hlimA z hz
        have hzO : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hzSup
        obtain ⟨D, hDO, hDrng, hzD⟩ := ORDINAL2.th21 hzO hzSup
        have hsi_res_dom : RELAT_1.dom (RELAT_1.restrict si a) = a :=
          RELAT_1.th62 (osOf_dom hW hsi ▸ (CLASSES2.th46 hW).1 a (ord_in_On.mp ha))
        obtain ⟨b, hb, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction (osOf_isOS hW hsi).1.1).2).mp hDrng
        have hba : b ∈ a := hsi_res_dom ▸ hb
        have hb' : ORDINAL4.isOrdinalOf W b := ⟨ORDINAL1.th13 ha.1 hba, hW.1.1 a ha.2 b hba⟩
        rw [FUNCT_1.th47 (osOf_isOS hW hsi).1.1.2 hb] at hzD
        have hksib_lt : FUNCT_1.apply ksi b ∈ FUNCT_1.apply ksi a :=
          hksiInc b a hb'.1 ha.1 hba (ORDINAL4.th34 hW hksi ha)
        have hz_sub : z ⊆ FUNCT_1.apply ksi b := fun w hw => hIH b hb' hba w (hzD w hw)
        have hksibO := (ORDINAL4.apply_isOrdinalOf hW hksi hb').1
        have hksiaO := (ORDINAL4.apply_isOrdinalOf hW hksi ha).1
        rcases ORDINAL1.th14 hzO hksibO with hlt | rfl | hgt
        · exact ord_trans hksiaO hlt hksib_lt
        · exact hksib_lt
        · exact False.elim (ORDINAL1.not_mem_self _ (hz_sub _ hgt))
    -- Finally gamma = phi * ksi reflects All(x0, H9)
    have ⟨hgam, hig, hcg, hfixg⟩ := comp_inc_cont hW hphi hksi hiPhi hcPhi hksiInc hksiCont
    refine ⟨RELAT_1.comp ksi phi, hgam, hig, hcg, fun a ha hfix hne f hf => ?_⟩
    have ⟨hfixPhi, hfixKsi⟩ := hfixg a ha hfix
    constructor
    · intro hall
      refine (ZF_LANG1.th71 (hLa_ne a ha) hx0 hH9 hf).mpr fun m hm => ?_
      have hmM : m ∈ M := th16 hL ha m hm
      have hsatM : ZF_MODEL.satisfies M (FUNCT_7.update (ZF_LANG1.castCodomain M f) x0 m) H9 :=
        (ZF_LANG1.th71 hMne hx0 hH9 (hcast a f ha hf)).mp hall m hmM
      exact (hRefH9 a ha hfixPhi hne (FUNCT_7.update f x0 m) (ZF_LANG1.redef_update (hLa_ne a ha) hf hx0 hm)).mp hsatM
    · intro hallLa
      refine Classical.byContradiction fun hnot => ?_
      have hnotAll : ¬ ∀ m, m ∈ M → ZF_MODEL.satisfies M (FUNCT_7.update (ZF_LANG1.castCodomain M f) x0 m) H9 :=
        fun hall => hnot ((ZF_LANG1.th71 hMne hx0 hH9 (hcast a f ha hf)).mpr hall)
      have hex : ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update f x0 m) (ZF_LANG.negForm H9) := by
        refine Classical.byContradiction fun hno => hnotAll fun m hm => ?_
        exact Classical.byContradiction fun hnsat => hno ⟨m, hm, Classical.byContradiction fun hnneg => hnsat ((ZF_MODEL.th14 hMne hH9 (ZF_LANG1.redef_update hMne (hcast a f ha hf) hx0 hm)).mpr hnneg)⟩
      have hfF : f ∈ FUNCT_2.Funcs ZF_LANG.VAR (FUNCT_1.apply L a) := FUNCT_2.th8 hf (fun h => False.elim (hLa_ne a ha h))
      have hfM : f ∈ FUNCT_2.Funcs ZF_LANG.VAR M := FUNCT_5.th56 (th16 hL ha) f hfF
      obtain ⟨a1, ha1, ha1eq, hPa1, _⟩ := hrhospec f hfM
      rcases hPa1 with ⟨m1, hm1M, hm1La1, hsatNeg⟩ | ⟨_, hno⟩
      · -- a1 = rho.f ∈ si.a ⊆ ksi.a = a, so L.a1 ⊆ L.a, hence m1 ∈ L.a!
        have ha1_in_sia : a1 ∈ FUNCT_1.apply si a := by
          rw [hsiVal a ha]
          refine ORDINAL2.th19 ha1.1 ?_
          rw [ha1eq]
          exact (RELAT_1.def13 rho _ _).mpr ⟨f, (FUNCT_1.th1 hrhofun.2).mpr ⟨hrhodom.symm ▸ hfM, rfl⟩, hfF⟩
        have ha1_in_a : a1 ∈ a := hfixKsi ▸ hsi_le_ksi a ha a1 ha1_in_sia
        have hm1La : m1 ∈ FUNCT_1.apply L a := hmono a1 a ha1 ha ha1_in_a m1 hm1La1
        have hsatH9_La : ZF_MODEL.satisfies (FUNCT_1.apply L a) (FUNCT_7.update f x0 m1) H9 :=
          (ZF_LANG1.th71 (hLa_ne a ha) hx0 hH9 hf).mp hallLa m1 hm1La
        have hsatH9_M : ZF_MODEL.satisfies M (FUNCT_7.update f x0 m1) H9 :=
          (hRefH9 a ha hfixPhi hne (FUNCT_7.update f x0 m1) (ZF_LANG1.redef_update (hLa_ne a ha) hf hx0 hm1La)).mpr hsatH9_La
        exact ((ZF_MODEL.th14 hMne hH9 (ZF_LANG1.redef_update hMne (hcast a f ha hf) hx0 hm1M)).mp hsatH9_M) hsatNeg
      · exact hno hex

/-- `ZF_REFLE:21` (unlabeled, Addendum from `CARD_LAR`):
For any uncountable strongly inaccessible Aleph `M`, `Rank M is being_a_model_of_ZF`. -/
theorem th21 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hunc : ¬ CARD_3.isCountable M)
    (hSI : CARD_FIL.isStronglyInaccessible M) :
    ZF_MODEL.isBeingAModelOfZF (CLASSES1.Rank M) := by
  have hUniv : CLASSES2.isUniverse (CLASSES1.Rank M) := CARD_LAR.th38 hM hSI
  have hMO : ORDINAL1.isOrdinal M := CARD_1.cardinal_isOrdinal hM.1
  have hom_lt : ORDINAL1.omega ∈ M := by
    have hsub : ORDINAL1.omega ⊆ M := (CARD_3.th85 hMO).mp hM.2
    have hne : ORDINAL1.omega ≠ M := fun heq => hunc (by
      rw [← heq]; show CARD_1.card ORDINAL1.omega ⊆ ORDINAL1.omega
      rw [CARD_1.card_of_cardinal CARD_1.omega_isCardinal])
    exact ORDINAL1.th11 ORDINAL1.def11.1.1 hMO ⟨hsub, hne⟩
  have hom_in : ORDINAL1.omega ∈ CLASSES1.Rank M :=
    CLASSES1.th38 hMO ORDINAL1.omega hom_lt
  exact th6 hUniv hom_in

end ZF_REFLE
