module

public import MizarCCL.TOPMETR
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_4
public import MizarCCL.SEQM_3
public import MizarCCL.LIMFUNC1
public import MizarCCL.POWER
public import MizarCCL.NEWTON
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_0
public import MizarCCL.XXREAL_2

/-!
# Mizar HEINE — The Heine-Borel Theorem

Translation of Mizar MML article HEINE.
-/

@[expose] public section

namespace HEINE

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:65 " +ᶜ " => XCMPLX_0.add

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem not_empty_of_nonempty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun he => h (XBOOLE_0.empty_eq he)

private theorem elem_mem {S : STRUCT_0.OneSorted.{u}} {a : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (ha : STRUCT_0.isElement a S) : a ∈ S.carrier :=
  (SUBSET_1.isElement_iff_mem (not_empty_of_nonempty hne)).mp ha

private theorem mem_NAT_isNatural {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab hbc.1, fun hEq => hbc.2 (XXREAL_0.th1 hb hc hbc.1 (hEq ▸ hab))⟩

private theorem mem_elem {S : STRUCT_0.OneSorted.{u}} {a : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (ha : a ∈ S.carrier) : STRUCT_0.isElement a S :=
  (SUBSET_1.isElement_iff_mem (not_empty_of_nonempty hne)).mpr ha

/-- Mizar HEINE:1 (Th1): distance in a subspace of RealSpace is the absolute difference. -/
theorem th1 {A : METRIC_1.MetrStruct.{u}} (hA : TOPMETR.isMetrSubSpace A METRIC_1.RealSpace.{u})
    {p q x y : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p A.toOneSorted) (hq : STRUCT_0.isElement q A.toOneSorted)
    (hxp : x = p) (hyq : y = q) :
    METRIC_1.dist A p q = COMPLEX1.cabs (x -ᶜ y) := by
  by_cases hAne : A.carrier = (∅ : TarskiSet.{u})
  · have hp0 : p = (∅ : TarskiSet.{u}) := by
      rcases hp with ⟨_, hpE⟩ | ⟨hne, _⟩
      · exact XBOOLE_0.empty_eq hpE
      · exact absurd (fun ⟨z, hz⟩ => not_mem_empty z (hAne ▸ hz)) hne
    have hq0 : q = (∅ : TarskiSet.{u}) := by
      rcases hq with ⟨_, hqE⟩ | ⟨hne, _⟩
      · exact XBOOLE_0.empty_eq hqE
      · exact absurd (fun ⟨z, hz⟩ => not_mem_empty z (hAne ▸ hz)) hne
    have hnd : TARSKI.pair p q ∉ RELAT_1.dom A.distance := by
      intro hmem
      have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
        fun h => not_mem_empty ∅ (h ▸ RFUNCT_3.zero_isReal)
      have hdom : RELAT_1.dom A.distance = ZFMISC_1.product A.carrier A.carrier :=
        FUNCT_2.functionOf_dom_eq A.distance_isFunctionOf hRne
      rw [hdom] at hmem
      have hmem2 := hmem
      rw [hAne] at hmem2
      rcases (ZFMISC_1.def2 _ _ _).mp hmem2 with ⟨u, _, hu, _, _⟩
      exact not_mem_empty u hu
    unfold METRIC_1.dist BINOP_1.apply2
    rw [FUNCT_1.apply_of_not_mem hnd, hxp, hyq, hp0, hq0]
    have hz : (∅ : TarskiSet.{u}) -ᶜ ∅ = ∅ := XCMPLX_1.th14 (XCMPLX_0.real_isComplex RFUNCT_3.zero_isReal)
    rw [hz]
    exact COMPLEX1.th44.symm
  · have hpA := elem_mem hAne hp
    have hqA := elem_mem hAne hq
    have hpR : p ∈ NUMBERS.REAL := hA.1 p hpA
    have hqR : q ∈ NUMBERS.REAL := hA.1 q hqA
    rw [hA.2 p q hpA hqA, ← hxp, ← hyq]
    exact METRIC_1.def12 (SUBSET_1.isElement_of (hxp ▸ hpR)) (SUBSET_1.isElement_of (hyq ▸ hqR))

private theorem apply_mem_rng {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hn : n ∈ NUMBERS.NAT) : FUNCT_1.apply seq n ∈ RELAT_1.rng seq := by
  have hdom : RELAT_1.dom seq = NUMBERS.NAT := SEQ_1.isRealSequence_dom hs
  exact FUNCT_1.th3 hs.1.1.2 (hdom.symm ▸ hn)

/-- Mizar HEINE:2 (Th2): an increasing real sequence with natural values satisfies n ≤ seq.n. -/
theorem th2 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hinc : VALUED_0.isIncreasing seq) (hrng : RELAT_1.rng seq ⊆ NUMBERS.NAT) :
    ∀ n, n ∈ NUMBERS.NAT → n ≤ᵉ FUNCT_1.apply seq n := by
  have hstep : ∀ k, k ∈ NUMBERS.NAT → k ≤ᵉ FUNCT_1.apply seq k →
      (k +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply seq (k +ᶜ FUNCT_3.one) := by
    intro k hk hle
    have hk1 : k +ᶜ FUNCT_3.one ∈ NUMBERS.NAT :=
      NAT_1.add_isNatural (mem_NAT_isNatural hk) (mem_NAT_isNatural BINOP_2.lm7)
    have hv : FUNCT_1.apply seq (k +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT :=
      hrng _ (apply_mem_rng hs hk1)
    have hlt : FUNCT_1.apply seq k <ᵉ FUNCT_1.apply seq (k +ᶜ FUNCT_3.one) :=
      (SEQM_3.th1 hs).mp hinc k (k +ᶜ FUNCT_3.one) hk hk1
        (XREAL_1.th29 RFUNCT_3.one_isReal (NUMBERS.NAT_sub_REAL _ hk) ⟨XREAL_0.lm8, fun h => FUNCT_3.one_ne_empty h.symm⟩)
    have hklt : k <ᵉ FUNCT_1.apply seq (k +ᶜ FUNCT_3.one) :=
      lt_of_le_of_lt (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hk))
        (XXREAL_0.real_isExtReal (SEQ_1.isRealSequence_apply_isReal hs))
        (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hv)) hle hlt
    rcases XXREAL_0.le_connected
        (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hk1))
        (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hv)) with hle' | hle'
    · exact hle'
    · by_cases heq : FUNCT_1.apply seq (k +ᶜ FUNCT_3.one) = k +ᶜ FUNCT_3.one
      · rw [heq]
        exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hk1))
      · exact absurd (XXREAL_0.th1
          (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hk))
          (XXREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ hv)) hklt.1
          ((NAT_1.th13 (mem_NAT_isNatural hv) (mem_NAT_isNatural hk)).mp ⟨hle', heq⟩)) hklt.2
  have h0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply seq ∅ :=
    NAT_1.th2 (mem_NAT_isNatural (hrng _ (apply_mem_rng hs NUMBERS.zero_mem_NAT)))
  intro n hn
  exact NAT_1.sch_Ind (fun k => k ≤ᵉ FUNCT_1.apply seq k) h0
    (fun k hk h => hstep k (nat_mem_NAT hk) h) n (mem_NAT_isNatural hn)

/-- Mizar HEINE:def 1: the real sequence n ↦ k to_power (seq.n). -/
noncomputable def powerSeq (k seq : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun NUMBERS.NAT (fun n => POWER.toPower k (FUNCT_1.apply seq n))

theorem powerSeq_isRealSequence {k seq : TarskiSet.{u}} (hk : XREAL_0.isReal k) :
    SEQ_1.isRealSequence (powerSeq k seq) :=
  (SEQ_1.th1 (VALUED_1.mkFun_isFunction NUMBERS.NAT _)).mpr
    ⟨VALUED_1.mkFun_dom _ _, fun x hx => by
      rw [VALUED_1.mkFun_apply hx]; exact POWER.toPower_isReal hk⟩

theorem powerSeq_apply {k seq n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (powerSeq k seq) n = POWER.toPower k (FUNCT_1.apply seq n) :=
  VALUED_1.mkFun_apply hn

local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

private theorem succ_eq_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 n (hn)
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  have oneN : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
    mem_NAT_isNatural BINOP_2.lm7
  have nat_isReal {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) : XREAL_0.isReal m :=
    NUMBERS.NAT_sub_REAL _ (nat_mem_NAT hm)
  rw [XCMPLX_0.add_real (nat_isReal hn) RFUNCT_3.one_isReal, ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n (hn))
                   (ARYTM_2.lm5 FUNCT_3.one (oneN)),
      ← ARYTM_2.lm45 (hn) (oneN), NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal hn)]

private theorem lt_of_lt_of_le_h {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)
      (XXREAL_0.real_isExtReal hc) hab.1 hbc,
    fun hEq => hab.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)
      hab.1 (hEq.symm ▸ hbc))⟩

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th11 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th11 hs RFUNCT_3.zero_isReal rfl]

private theorem lt_trans_h {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)
      (XXREAL_0.real_isExtReal hc) hab.1 hbc.1,
    fun hEq => hab.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)
      hab.1 (hEq ▸ hbc.1))⟩

/-- Mizar HEINE:3 (Th3): if seq diverges to +∞ then 2 to_power seq diverges to +∞. -/
theorem th3 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : LIMFUNC1.isDivergentToPosInfty seq) :
    LIMFUNC1.isDivergentToPosInfty (powerSeq (FUNCT_3.one +ᶜ FUNCT_3.one) seq) := by
  intro r hr
  obtain ⟨p, hp, hrp⟩ := SEQ_4.th3 hr
  obtain ⟨n, hn, hnm⟩ := hdiv p (NUMBERS.NAT_sub_REAL _ (nat_mem_NAT hp))
  refine ⟨n, hn, fun m hm hnm' => ?_⟩
  have hpm : p <ᵉ FUNCT_1.apply seq m := hnm m hm hnm'
  have htwoR : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
    XREAL_0.add_isReal RFUNCT_3.one_isReal RFUNCT_3.one_isReal
  have htwo : FUNCT_3.one <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
    XREAL_1.th29 RFUNCT_3.one_isReal RFUNCT_3.one_isReal
      ⟨XREAL_0.lm8, fun h => FUNCT_3.one_ne_empty h.symm⟩
  have hpR : XREAL_0.isReal p := NUMBERS.NAT_sub_REAL _ (nat_mem_NAT hp)
  have hpow : POWER.toPower (FUNCT_3.one +ᶜ FUNCT_3.one) p <ᵉ
      POWER.toPower (FUNCT_3.one +ᶜ FUNCT_3.one) (FUNCT_1.apply seq m) :=
    POWER.th39 hpR (SEQ_1.isRealSequence_apply_isReal hs) htwoR hpm htwo
  rw [POWER.th41 htwoR hp] at hpow
  have htwoeq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
    succ_eq_add_one (mem_NAT_isNatural BINOP_2.lm7)
  have hp2 : p <ᵉ NEWTON.pow (FUNCT_3.one +ᶜ FUNCT_3.one) p := by
    rw [← htwoeq]; exact NEWTON.th86 hp
  have hpowR : XREAL_0.isReal (NEWTON.pow (FUNCT_3.one +ᶜ FUNCT_3.one) p) :=
    NEWTON.pow_isReal htwoR hp
  have hlt : p <ᵉ POWER.toPower (FUNCT_3.one +ᶜ FUNCT_3.one) (FUNCT_1.apply seq m) :=
    lt_trans_h hpR hpowR (POWER.toPower_isReal htwoR) hp2 hpow
  rw [powerSeq_apply hm]
  exact lt_trans_h hr hpR (POWER.toPower_isReal htwoR) hrp hlt


/-- A set X is covered by a finite subfamily of F. -/
def finCovered (F X : TarskiSet.{u}) : Prop :=
  ∃ G, G ⊆ F ∧ FINSET_1.isFinite G ∧ X ⊆ TARSKI.union G

private theorem finCovered_mono {F X Y : TarskiSet.{u}} (h : finCovered F X) (hYX : Y ⊆ X) :
    finCovered F Y :=
  let ⟨G, hGF, hGfin, hXG⟩ := h
  ⟨G, hGF, hGfin, fun y hy => hXG y (hYX y hy)⟩

private theorem finCovered_union {F X Y : TarskiSet.{u}} (hX : finCovered F X) (hY : finCovered F Y) :
    finCovered F (X ∪ Y) := by
  obtain ⟨G1, h1, hf1, hs1⟩ := hX
  obtain ⟨G2, h2, hf2, hs2⟩ := hY
  refine ⟨G1 ∪ G2, ?_, FINSET_1.union_isFinite hf1 hf2, ?_⟩
  · intro z hz
    rcases (XBOOLE_0.def3 G1 G2 z).mp hz with h | h
    · exact h1 z h
    · exact h2 z h
  · intro z hz
    rcases (XBOOLE_0.def3 X Y z).mp hz with h | h
    · have := hs1 z h
      rcases (TARSKI.def4 G1 z).mp this with ⟨P, hzP, hPG⟩
      exact (TARSKI.def4 (G1 ∪ G2) z).mpr ⟨P, hzP, (XBOOLE_0.def3 G1 G2 P).mpr (Or.inl hPG)⟩
    · have := hs2 z h
      rcases (TARSKI.def4 G2 z).mp this with ⟨P, hzP, hPG⟩
      exact (TARSKI.def4 (G1 ∪ G2) z).mpr ⟨P, hzP, (XBOOLE_0.def3 G1 G2 P).mpr (Or.inr hPG)⟩

private theorem mem_closedInt {a b x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    x ∈ XXREAL_1.closedInt a b ↔ a ≤ᵉ x ∧ x ≤ᵉ b :=
  XXREAL_1.th1 (XXREAL_0.real_isExtReal hx)

private theorem closedInt_sub_closedInt {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hac : a ≤ᵉ c) (hdb : d ≤ᵉ b) :
    XXREAL_1.closedInt c d ⊆ XXREAL_1.closedInt a b := by
  intro x hx
  have hxE : XXREAL_0.isExtReal x := ((XXREAL_1.sepSet_iff _ _ _).mp hx).1
  obtain ⟨hcx, hxd⟩ := (XXREAL_1.th1 hxE).mp hx
  refine (XXREAL_1.th1 hxE).mpr ⟨?_, ?_⟩
  · exact XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hc) hxE hac hcx
  · exact XXREAL_0.th2 hxE (XXREAL_0.real_isExtReal hd) (XXREAL_0.real_isExtReal hb) hxd hdb

/-- Mizar HEINE:4: a closed interval space is compact. -/
theorem th4 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    COMPTS_1.isCompact (TOPMETR.ClosedIntervalTSpace a b ha hb hab) := by
  let M := TOPMETR.ClosedIntervalMSpace a b ha hb hab
  let I := XXREAL_1.closedInt a b
  have hIcar : M.carrier = I := rfl
  have hIne : I ≠ (∅ : TarskiSet.{u}) := TOPMETR.closedInt_ne_empty ha hab
  have hIsub : I ⊆ NUMBERS.REAL := RCOMP_1.closedInt_subset_REAL ha hb
  have hMmetr : METRIC_1.isMetrSpace M :=
    TOPMETR.metrSub_isMetrSpace (RCOMP_1.closedInt_subset_REAL ha hb) hIne
      METRIC_1.RealSpace_isMetrSpace.{u}.2
  change TOPMETR.isCompactMetr M
  by_cases habeq : a = b
  · have hsing : XXREAL_1.closedInt a b = TARSKI.singleton a := by
      rw [← habeq]; exact XXREAL_1.th17 (XXREAL_0.real_isExtReal ha)
    have hfin : FINSET_1.isFinite (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := by
      change FINSET_1.isFinite (XXREAL_1.closedInt a b)
      rw [hsing]; exact FINSET_1.singleton_isFinite a
    exact COMPTS_1.th18 hfin
  · rw [TOPMETR.th16 hMmetr]
    intro F hF hball hcov
    by_cases hno : ∃ G, G ⊆ F ∧ SETFAM_1.isCover G M.carrier ∧ FINSET_1.isFinite G
    · exact hno
    ·
      let S := AXIOMS.sep I (fun x => finCovered F (XXREAL_1.closedInt a x))
      have hSmem : ∀ x, x ∈ S ↔ x ∈ I ∧ finCovered F (XXREAL_1.closedInt a x) :=
        fun x => AXIOMS.sep_iff I _ x
      have hpt : ∀ x, x ∈ I → ∃ B, B ∈ F ∧ x ∈ B := by
        intro x hx
        have hxU := hcov x (hIcar ▸ hx)
        rcases (TARSKI.def4 F x).mp hxU with ⟨B, hxB, hBF⟩
        exact ⟨B, hBF, hxB⟩
      have haI : a ∈ I := (mem_closedInt ha).mpr
        ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal ha), hab⟩
      have haS : a ∈ S := by
        obtain ⟨B, hBF, haB⟩ := hpt a haI
        refine (hSmem a).mpr ⟨haI, ⟨TARSKI.singleton B, ?_, FINSET_1.singleton_isFinite B, ?_⟩⟩
        · intro z hz; rw [(TARSKI.def1 B z).mp hz]; exact hBF
        · rw [ZFMISC_1.th25, XXREAL_1.th17 (XXREAL_0.real_isExtReal ha)]
          intro z hz; rw [(TARSKI.def1 a z).mp hz]; exact haB
      have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haS)
      have hSI : S ⊆ I := fun x hx => ((hSmem x).mp hx).1
      have hSreal : MEMBERED.isRealMembered S := fun x hx => hIsub x (hSI x hx)
      have hbub : XXREAL_2.isUpperBound S b := by
        refine ⟨XXREAL_0.real_isExtReal hb, fun y hy => ?_⟩
        exact ((mem_closedInt (hIsub y (hSI y hy))).mp (hSI y hy)).2
      have hba : XXREAL_2.isBoundedAbove S := ⟨b, hb, hbub⟩
      let c := XXREAL_2.sup S
      have hcR : XREAL_0.isReal c := XXREAL_2.th16 hSreal hSne hba
      have hSext : MEMBERED.isExtRealMembered S :=
        fun z hz => XXREAL_0.real_isExtReal (hSreal z hz)
      have hcle : ∀ y, y ∈ S → y ≤ᵉ c := (XXREAL_2.def3_spec hSext).1.2
      have hcub : c ≤ᵉ b := (XXREAL_2.def3_spec hSext).2 b hbub
      have hac : a ≤ᵉ c := hcle a haS
      have hcI : c ∈ I := (mem_closedInt hcR).mpr ⟨hac, hcub⟩
      obtain ⟨B, hBF, hcB⟩ := hpt c hcI
      obtain ⟨q, rho, hqM, hrho, hBeq⟩ := hball B hBF
      have hcM : c ∈ M.carrier := hIcar ▸ hcI
      have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty c (h ▸ hcM)
      have hdist : METRIC_1.dist M q c <ᵉ rho :=
        ((METRIC_1.th11 (mem_elem (S := M.toOneSorted) hMne hqM)
          (mem_elem (S := M.toOneSorted) hMne hcM)).mp (hBeq ▸ hcB)).2
      have hdR : XREAL_0.isReal (METRIC_1.dist M q c) :=
        METRIC_1.dist_isReal (mem_elem (S := M.toOneSorted) hMne hqM)
          (mem_elem (S := M.toOneSorted) hMne hcM)
      let delta := rho -ᶜ METRIC_1.dist M q c
      have hdeltaR : XREAL_0.isReal delta := XREAL_0.sub_isReal hrho hdR
      have hdelta : (∅ : TarskiSet.{u}) <ᵉ delta := XREAL_1.lm21 hdR hrho hdist
      have hnear : ∀ y, y ∈ I → METRIC_1.dist M c y <ᵉ delta → y ∈ B := by
        intro y hyI hyd
        have hyM : y ∈ M.carrier := hIcar ▸ hyI
        have hyE := mem_elem (S := M.toOneSorted) hMne hyM
        have hcE := mem_elem (S := M.toOneSorted) hMne hcM
        have hqE := mem_elem (S := M.toOneSorted) hMne hqM
        have htri := (METRIC_1.th4 M).mpr hMmetr.2.2.2 q c y hqE hcE hyE
        have hdy : XREAL_0.isReal (METRIC_1.dist M c y) := METRIC_1.dist_isReal hcE hyE
        have hsum : METRIC_1.dist M q c +ᶜ METRIC_1.dist M c y <ᵉ
            METRIC_1.dist M q c +ᶜ delta := by
          have h := XREAL_1.th8 hdy hdeltaR hdR hdR hyd
            (XXREAL_0.le_refl (XXREAL_0.real_isExtReal hdR))
          rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdy) (XCMPLX_0.real_isComplex hdR),
            XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdeltaR) (XCMPLX_0.real_isComplex hdR)] at h
        have hcancel : METRIC_1.dist M q c +ᶜ delta = rho := by
          show METRIC_1.dist M q c +ᶜ (rho -ᶜ METRIC_1.dist M q c) = rho
          rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdR)
            (XCMPLX_0.real_isComplex (XREAL_0.sub_isReal hrho hdR))]
          exact (XCMPLX_1.th27 (XCMPLX_0.real_isComplex hrho) (XCMPLX_0.real_isComplex hdR)).symm
        have hqd : METRIC_1.dist M q y <ᵉ rho := by
          have h1 := lt_of_le_of_lt
            (XXREAL_0.real_isExtReal (METRIC_1.dist_isReal hqE hyE))
            (XXREAL_0.real_isExtReal (XREAL_0.add_isReal hdR hdy))
            (XXREAL_0.real_isExtReal (XREAL_0.add_isReal hdR hdeltaR)) htri hsum
          rw [hcancel] at h1
          exact h1
        rw [hBeq]
        exact (METRIC_1.th11 hqE hyE).mpr ⟨hMne, hqd⟩
      have hsymm : ∀ x y, x ∈ M.carrier → y ∈ M.carrier →
          METRIC_1.dist M x y = METRIC_1.dist M y x := by
        intro x y hx hy
        exact hMmetr.2.2.1 _ _ (mem_elem (S := M.toOneSorted) hMne hx)
          (mem_elem (S := M.toOneSorted) hMne hy)
      let d2 := delta /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
      have htwoR : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
        XREAL_0.add_isReal RFUNCT_3.one_isReal RFUNCT_3.one_isReal
      have htwoPos : (∅ : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
        XREAL_0.lm14 RFUNCT_3.one_isReal RFUNCT_3.one_isReal XREAL_0.lm8
          ⟨XREAL_0.lm8, fun h => FUNCT_3.one_ne_empty h.symm⟩
      have hd2R : XREAL_0.isReal d2 := XREAL_0.div_isReal hdeltaR htwoR
      have hd2pos : (∅ : TarskiSet.{u}) <ᵉ d2 :=
        XREAL_1.th139 hdeltaR htwoR hdelta htwoPos
      obtain ⟨s, hsS, hsapprox⟩ := SEQ_4.sup_approx hSreal hSne hba d2 hd2R hd2pos
      have hsI : s ∈ I := hSI s hsS
      have hsR : XREAL_0.isReal s := hIsub s hsI
      have hsc : s ≤ᵉ c := hcle s hsS
      have hsfin : finCovered F (XXREAL_1.closedInt a s) := ((hSmem s).mp hsS).2
      -- right endpoint e = min b (c + d2)
      let cd := c +ᶜ d2
      have hcdR : XREAL_0.isReal cd := XREAL_0.add_isReal hcR hd2R
      let e := @ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b
      have heR : XREAL_0.isReal e := by
        show XREAL_0.isReal (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b)
        split
        · exact hcdR
        · exact hb
      have heb : e ≤ᵉ b := by
        show (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b) ≤ᵉ b
        split
        · assumption
        · exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal hb)
      have hecd : e ≤ᵉ cd := by
        show (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b) ≤ᵉ cd
        split
        · exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal hcdR)
        · rename_i h
          rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal hb)
            (XXREAL_0.real_isExtReal hcdR) with h' | h'
          · exact h'
          · exact absurd h' h
      have hce : c ≤ᵉ e := by
        have hccd : c ≤ᵉ cd := by
          have h := XREAL_1.th29 hd2R hcR hd2pos
          exact h.1
        show c ≤ᵉ (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b)
        split
        · exact hccd
        · rename_i h
          exact hcub
      have hse : s ≤ᵉ e := XXREAL_0.th2 (XXREAL_0.real_isExtReal hsR)
        (XXREAL_0.real_isExtReal hcR) (XXREAL_0.real_isExtReal heR) hsc hce
      have hae : a ≤ᵉ e := XXREAL_0.th2 (XXREAL_0.real_isExtReal ha)
        (XXREAL_0.real_isExtReal hcR) (XXREAL_0.real_isExtReal heR) hac hce
      have heI : e ∈ I := (mem_closedInt heR).mpr ⟨hae, heb⟩
      -- [s,e] ⊆ B
      have hseg : XXREAL_1.closedInt s e ⊆ B := by
        intro y hy
        have hyE : XXREAL_0.isExtReal y := ((XXREAL_1.sepSet_iff _ _ _).mp hy).1
        obtain ⟨hsy, hye⟩ := (XXREAL_1.th1 hyE).mp hy
        have hyR : XREAL_0.isReal y := by
          rcases XXREAL_0.th14 hyE with h | h | h
          · exact h
          · rw [h] at hye
            exact (XXREAL_0.th8 ((XXREAL_0.th4 hye) ▸ heR)).elim
          · rw [h] at hsy
            exact (XXREAL_0.th11 ((XXREAL_0.th6 hsy) ▸ hsR)).elim
        have hay : a ≤ᵉ y := XXREAL_0.th2 (XXREAL_0.real_isExtReal ha)
          (XXREAL_0.real_isExtReal hsR) hyE ((mem_closedInt hsR).mp hsI).1 hsy
        have hyb : y ≤ᵉ b := XXREAL_0.th2 hyE (XXREAL_0.real_isExtReal heR)
          (XXREAL_0.real_isExtReal hb) hye heb
        have hyI : y ∈ I := (mem_closedInt hyR).mpr ⟨hay, hyb⟩
        have hycd : y ≤ᵉ cd := XXREAL_0.th2 hyE (XXREAL_0.real_isExtReal heR)
          (XXREAL_0.real_isExtReal hcdR) hye hecd
        -- c - d2 < s ≤ y
        have hlow : c -ᶜ d2 <ᵉ y := by
          have h1 : c -ᶜ d2 <ᵉ s := hsapprox
          exact lt_of_lt_of_le_h (XREAL_0.sub_isReal hcR hd2R) hsR hyR h1 hsy
        have hd2lt : d2 <ᵉ delta := by
          have h := XREAL_1.lm27 hdeltaR hdelta
          have htwoeq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
            succ_eq_add_one (mem_NAT_isNatural BINOP_2.lm7)
          rw [htwoeq] at h
          exact h
        have hycdlt : y <ᵉ c +ᶜ delta := by
          have hcdlt : cd <ᵉ c +ᶜ delta := by
            have h := XREAL_1.th8 hd2R hdeltaR hcR hcR hd2lt
              (XXREAL_0.le_refl (XXREAL_0.real_isExtReal hcR))
            rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hd2R) (XCMPLX_0.real_isComplex hcR),
              XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdeltaR) (XCMPLX_0.real_isComplex hcR)] at h
          exact lt_of_le_of_lt (XXREAL_0.real_isExtReal hyR) (XXREAL_0.real_isExtReal hcdR)
            (XXREAL_0.real_isExtReal (XREAL_0.add_isReal hcR hdeltaR)) hycd hcdlt
        have hdistcy : METRIC_1.dist M c y = COMPLEX1.cabs (c -ᶜ y) :=
          th1 (TOPMETR.metrSub_isMetrSubSpace (RCOMP_1.closedInt_subset_REAL ha hb))
            (mem_elem (S := M.toOneSorted) hMne hcM)
            (mem_elem (S := M.toOneSorted) hMne (show y ∈ M.carrier from hIcar ▸ hyI)) rfl rfl
        have hsubR : XREAL_0.isReal (c -ᶜ y) := XREAL_0.sub_isReal hcR hyR
        have hycR : XREAL_0.isReal (y -ᶜ c) := XREAL_0.sub_isReal hyR hcR
        have hup : y -ᶜ c <ᵉ delta := by
          have hle : y -ᶜ c ≤ᵉ delta :=
            (XREAL_1.th20 hyR hcR hdeltaR).mp hycdlt.1
          refine ⟨hle, fun heq => hycdlt.2 ?_⟩
          have hyeq : y = (y -ᶜ c) +ᶜ c :=
            XCMPLX_1.th27 (XCMPLX_0.real_isComplex hyR) (XCMPLX_0.real_isComplex hcR)
          rw [hyeq, heq, XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdeltaR)
            (XCMPLX_0.real_isComplex hcR)]
        have hsimp : (c -ᶜ d2) -ᶜ c = XCMPLX_0.neg d2 := by
          have hcC := XCMPLX_0.real_isComplex hcR
          have hdC := XCMPLX_0.real_isComplex hd2R
          rw [XCMPLX_0.def8 (c -ᶜ d2) c, XCMPLX_0.def8 c d2,
            ← XCMPLX_1.th1 hcC (XCMPLX_0.neg_isComplex hdC) (XCMPLX_0.neg_isComplex hcC),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hdC) (XCMPLX_0.neg_isComplex hcC),
            XCMPLX_1.th1 hcC (XCMPLX_0.neg_isComplex hcC) (XCMPLX_0.neg_isComplex hdC)]
          have hz : c +ᶜ XCMPLX_0.neg c = ∅ := by
            rw [← XCMPLX_0.def8]; exact XCMPLX_1.th14 hcC
          rw [hz, XCMPLX_0.add_comm (XCMPLX_0.real_isComplex RFUNCT_3.zero_isReal)
            (XCMPLX_0.neg_isComplex hdC)]
          exact add_zero_c (XCMPLX_0.neg_isComplex hdC)
        have hlow2 : (XCMPLX_0.neg d2) <ᵉ y -ᶜ c := by
          have hle : (c -ᶜ d2) -ᶜ c ≤ᵉ y -ᶜ c :=
            (XREAL_1.th9 (XREAL_0.sub_isReal hcR hd2R) hyR hcR).mp hlow.1
          rw [hsimp] at hle
          refine ⟨hle, fun heq => hlow.2 ?_⟩
          have hcancel : ∀ z, z ∈ NUMBERS.REAL → (z -ᶜ c) +ᶜ c = z := by
            intro z hz
            exact (XCMPLX_1.th27 (XCMPLX_0.real_isComplex hz) (XCMPLX_0.real_isComplex hcR)).symm
          have h1 := hcancel (c -ᶜ d2) (XREAL_0.sub_isReal hcR hd2R)
          have h2 := hcancel y hyR
          rw [← h1, ← h2, hsimp, heq]
        have hnegd : XCMPLX_0.neg delta <ᵉ y -ᶜ c := by
          have hnd : XCMPLX_0.neg delta <ᵉ XCMPLX_0.neg d2 := by
            have hle : XCMPLX_0.neg delta ≤ᵉ XCMPLX_0.neg d2 :=
              (XREAL_1.th24 hd2R hdeltaR).mp hd2lt.1
            refine ⟨hle, fun heq => hd2lt.2 ?_⟩
            have hnn := congrArg XCMPLX_0.neg heq
            rw [XCMPLX_0.neg_involutive (XCMPLX_0.real_isComplex hdeltaR),
              XCMPLX_0.neg_involutive (XCMPLX_0.real_isComplex hd2R)] at hnn
            exact hnn.symm
          exact lt_trans_h (XREAL_0.neg_isReal hdeltaR) (XREAL_0.neg_isReal hd2R) hycR hnd hlow2
        have habs : COMPLEX1.cabs (y -ᶜ c) <ᵉ delta := by
          rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal RFUNCT_3.zero_isReal)
            (XXREAL_0.real_isExtReal hycR) with hpos | hneg
          · rw [COMPLEX1.th43 hycR hpos]; exact hup
          · rw [COMPLEX1.th70 hycR hneg]
            have h := hnegd
            -- -delta < y - c ⇒ -(y - c) < delta
            have hle : XCMPLX_0.neg (y -ᶜ c) ≤ᵉ delta := by
              have htmp := (XREAL_1.th24 (XREAL_0.neg_isReal hdeltaR) hycR).mp h.1
              rwa [XCMPLX_0.neg_involutive (XCMPLX_0.real_isComplex hdeltaR)] at htmp
            refine ⟨hle, fun heq => h.2 ?_⟩
            have := congrArg XCMPLX_0.neg heq
            rw [XCMPLX_0.neg_involutive (XCMPLX_0.real_isComplex hycR)] at this
            exact this.symm
        have hdistlt : METRIC_1.dist M c y <ᵉ delta := by
          rw [hdistcy]
          have hyC := XCMPLX_0.real_isComplex hyR
          have hcC := XCMPLX_0.real_isComplex hcR
          have hsum : (y -ᶜ c) +ᶜ (c -ᶜ y) = ∅ := by
            rw [XCMPLX_0.def8 y c, XCMPLX_0.def8 c y,
              ← XCMPLX_1.th1 hyC (XCMPLX_0.neg_isComplex hcC)
                (XCMPLX_0.add_isComplex hcC (XCMPLX_0.neg_isComplex hyC)),
              XCMPLX_1.th1 (XCMPLX_0.neg_isComplex hcC) hcC (XCMPLX_0.neg_isComplex hyC)]
            have hz1 : XCMPLX_0.neg c +ᶜ c = ∅ := by
              rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hcC) hcC, ← XCMPLX_0.def8]
              exact XCMPLX_1.th14 hcC
            rw [hz1]
            rw [XCMPLX_1.th1 hyC (XCMPLX_0.real_isComplex RFUNCT_3.zero_isReal)
              (XCMPLX_0.neg_isComplex hyC)]
            have hz2 : y +ᶜ XCMPLX_0.neg y = ∅ := by
              rw [← XCMPLX_0.def8]; exact XCMPLX_1.th14 hyC
            rw [add_zero_c hyC, hz2]
          rw [XCMPLX_0.neg_uniq (XCMPLX_0.sub_isComplex hyC hcC)
            (XCMPLX_0.sub_isComplex hcC hyC) hsum,
            COMPLEX1.lm22 (XCMPLX_0.sub_isComplex hyC hcC)]
          exact habs
        exact hnear y hyI hdistlt
      have hBfin : finCovered F B :=
        ⟨TARSKI.singleton B, fun z hz => (TARSKI.def1 B z).mp hz ▸ hBF,
          FINSET_1.singleton_isFinite B, by rw [ZFMISC_1.th25]⟩
      have hsefin : finCovered F (XXREAL_1.closedInt s e) := finCovered_mono hBfin hseg
      have hunion : XXREAL_1.closedInt a s ∪ XXREAL_1.closedInt s e = XXREAL_1.closedInt a e :=
        XXREAL_1.th165 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hsR)
          (XXREAL_0.real_isExtReal heR) ((mem_closedInt hsR).mp hsI).1 hse
      have hefin : finCovered F (XXREAL_1.closedInt a e) := by
        rw [← hunion]; exact finCovered_union hsfin hsefin
      have heS : e ∈ S := (hSmem e).mpr ⟨heI, hefin⟩
      have hec : e ≤ᵉ c := hcle e heS
      by_cases hcb : c = b
      · have heb' : e = b := XXREAL_0.th1 (XXREAL_0.real_isExtReal heR)
          (XXREAL_0.real_isExtReal hb) heb (hcb ▸ hce)
        have hbS : b ∈ S := heb' ▸ heS
        obtain ⟨G, hGF, hGfin, hcovG⟩ := ((hSmem b).mp hbS).2
        refine (hno ⟨G, hGF, ?_, hGfin⟩).elim
        intro x hx
        have hxI : x ∈ I := by rw [← hIcar]; exact hx
        exact hcovG x hxI
      · have hclt : c <ᵉ e := by
          refine ⟨hce, fun heq => ?_⟩
          by_cases hle : cd ≤ᵉ b
          · have hecdEq : e = cd := by
              show (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b) = cd
              rw [ite_eq_left hle]
            have hccd : c <ᵉ cd := XREAL_1.th29 hd2R hcR hd2pos
            exact hccd.2 (hecdEq ▸ heq)
          · have heb2 : e = b := by
              show (@ite _ (cd ≤ᵉ b) (Classical.propDecidable _) cd b) = b
              rw [ite_eq_right hle]
            exact hcb (heq ▸ heb2)
        exact absurd (XXREAL_0.th1 (XXREAL_0.real_isExtReal hcR) (XXREAL_0.real_isExtReal heR)
          hclt.1 hec) hclt.2

end HEINE
