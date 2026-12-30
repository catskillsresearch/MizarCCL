module
public import MizarCCL.WAYBEL30
public import MizarCCL.WAYBEL23
public import MizarCCL.YELLOW15

@[expose] public section

/-!
# WAYBEL31 — Weights of Continuous Lattices

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL31
("Weights of Continuous Lattices").
-/

namespace WAYBEL31

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

private theorem sub_le {L : ORDERS_2.RelStr.{u}} {S x y : TarskiSet.{u}}
    (hx : x ∈ S) (hy : y ∈ S) :
    ORDERS_2.le (YELLOW_0.subrelstr L S) x y ↔ ORDERS_2.le L x y := by
  change TARSKI.pair x y ∈ WELLORD1.restrict2 L.InternalRel S ↔ TARSKI.pair x y ∈ L.InternalRel
  unfold WELLORD1.restrict2
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩

private theorem sub_poset {L : ORDERS_2.RelStr.{u}} {S : TarskiSet.{u}}
    (hS : S ⊆ L.carrier) (hP : ORDERS_2.isPoset L) :
    ORDERS_2.isPoset (YELLOW_0.subrelstr L S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (sub_le hx hx).mpr (hP.1 x (hS x hx))
  · intro x y z hx hy hz hxy hyz
    exact (sub_le hx hz).mpr
      (hP.2.1 x y z (hS x hx) (hS y hy) (hS z hz) ((sub_le hx hy).mp hxy) ((sub_le hy hz).mp hyz))
  · intro x y hx hy hxy hyx
    exact hP.2.2 x y (hS x hx) (hS y hy) ((sub_le hx hy).mp hxy) ((sub_le hy hx).mp hyx)

/-- WAYBEL31 scheme UparrowUnion. -/
theorem UparrowUnion (L : ORDERS_2.RelStr.{u}) (P : TarskiSet.{u} → Prop) :
    WAYBEL_0.uparrow L (TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier) P)) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ X, X ⊆ L.carrier ∧ P X ∧ U = WAYBEL_0.uparrow L X)) := by
  apply TARSKI.th1
  intro z
  constructor
  · intro hz
    obtain ⟨hzL, y, hyL, hyz, hy⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    obtain ⟨X, hyX, hXS⟩ := (TARSKI.def4 _ _).mp hy
    obtain ⟨hXL, hPX⟩ := (AXIOMS.sep_iff _ _ _).mp hXS
    refine (TARSKI.def4 _ _).mpr ⟨WAYBEL_0.uparrow L X,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hyL, hyz, hyX⟩, ?_⟩
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (WAYBEL_0.uparrow_sub L X), X,
        (ZFMISC_1.def1 _ _).mp hXL, hPX, rfl⟩
  · intro hz
    obtain ⟨U, hzU, hU⟩ := (TARSKI.def4 _ _).mp hz
    obtain ⟨X, hXL, hPX, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    obtain ⟨hzL, y, hyL, hyz, hyX⟩ := (AXIOMS.sep_iff _ _ _).mp hzU
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hyL, hyz, ?_⟩
    exact (TARSKI.def4 _ _).mpr ⟨X, hyX,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hXL, hPX⟩⟩

/-- WAYBEL31 scheme DownarrowUnion. -/
theorem DownarrowUnion (L : ORDERS_2.RelStr.{u}) (P : TarskiSet.{u} → Prop) :
    WAYBEL_0.downarrow L (TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier) P)) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ X, X ⊆ L.carrier ∧ P X ∧ U = WAYBEL_0.downarrow L X)) := by
  apply TARSKI.th1
  intro z
  constructor
  · intro hz
    obtain ⟨hzL, y, hyL, hzy, hy⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    obtain ⟨X, hyX, hXS⟩ := (TARSKI.def4 _ _).mp hy
    obtain ⟨hXL, hPX⟩ := (AXIOMS.sep_iff _ _ _).mp hXS
    refine (TARSKI.def4 _ _).mpr ⟨WAYBEL_0.downarrow L X,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hyL, hzy, hyX⟩, ?_⟩
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (fun w hw => ((AXIOMS.sep_iff _ _ _).mp hw).1), X,
        (ZFMISC_1.def1 _ _).mp hXL, hPX, rfl⟩
  · intro hz
    obtain ⟨U, hzU, hU⟩ := (TARSKI.def4 _ _).mp hz
    obtain ⟨X, hXL, hPX, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    obtain ⟨hzL, y, hyL, hzy, hyX⟩ := (AXIOMS.sep_iff _ _ _).mp hzU
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hyL, hzy, ?_⟩
    exact (TARSKI.def4 _ _).mpr ⟨X, hyX,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hXL, hPX⟩⟩

/-- Cluster registration: ideals of a basis containing the bottom form an algebraic poset. -/
theorem reg_Ids_subrelstr_algebraic {L : ORDERS_2.RelStr.{u}} {B : TarskiSet.{u}}
    (hL : WAYBEL_0.isSupSemilattice L) (hlb : YELLOW_0.isLowerBounded L)
    (hB : WAYBEL23.isCLBasis L B) (hbot : WAYBEL23.isWithBottom L B) :
    WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) := by
  have hBn : B ≠ (∅ : TarskiSet.{u}) := mem_ne hbot
  exact WAYBEL13.th10 hBn (sub_poset hB.1 hL.2)
    (WAYBEL23.reg_subrelstr_withSuprema hL.2.2.1 hL.2.2.2 hL.1 hB.1 hBn hB.2.1)
    (WAYBEL23.th42 hlb hL.2.2.2 hB.1 hbot)

/-- Cardinalities of bases containing the bottom element. -/
noncomputable def basisCardinals (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (CARD_1.card L.carrier))
    (fun c => ∃ B, WAYBEL23.isWithBottom L B ∧ WAYBEL23.isCLBasis L B ∧ c = CARD_1.card B)

/-- WAYBEL31:def 1 — CLweight L, the least cardinality of a basis containing the bottom. -/
noncomputable def CLweight (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (basisCardinals L)

private theorem card_mem_basisCardinals {L : ORDERS_2.RelStr.{u}} {B : TarskiSet.{u}}
    (hbot : WAYBEL23.isWithBottom L B) (hB : WAYBEL23.isCLBasis L B) :
    CARD_1.card B ∈ basisCardinals L :=
  (AXIOMS.sep_iff _ _ _).mpr
    ⟨(ZFMISC_1.def1 _ _).mpr (CARD_1.th11 hB.1), B, hbot, hB, rfl⟩

theorem def1 (L : ORDERS_2.RelStr.{u}) :
    CLweight L = SETFAM_1.meet (basisCardinals L) := rfl

theorem th1 {L : ORDERS_2.RelStr.{u}} {B : TarskiSet.{u}}
    (hbot : WAYBEL23.isWithBottom L B) (hB : WAYBEL23.isCLBasis L B) :
    CLweight L ⊆ CARD_1.card B :=
  SETFAM_1.th3 (card_mem_basisCardinals hbot hB)

private theorem carrier_withBottom {L : ORDERS_2.RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    WAYBEL23.isWithBottom L L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

theorem th2 {L : ORDERS_2.RelStr.{u}}
    (hcont : WAYBEL_3.isContinuous L) (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) :
    ∃ B, WAYBEL23.isWithBottom L B ∧ WAYBEL23.isCLBasis L B ∧ CARD_1.card B = CLweight L := by
  let S := basisCardinals L
  have hc0 : CARD_1.card L.carrier ∈ S :=
    card_mem_basisCardinals (carrier_withBottom hlb ha) (WAYBEL23.reg_carrier_isCLBasis hcont)
  have hSne : S ≠ (∅ : TarskiSet.{u}) := mem_ne hc0
  have hSord : ∀ c, c ∈ S → ORDINAL1.isOrdinal c := by
    intro c hc
    obtain ⟨_, B, _, _, rfl⟩ := (AXIOMS.sep_iff _ _ c).mp hc
    exact CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal B)
  obtain ⟨m, _, hmS, hmmin⟩ :=
    ORDINAL1.sch_OrdinalMin (fun c => c ∈ S) ⟨_, hSord _ hc0, hc0⟩
  have hmeq : CLweight L = m := by
    apply TARSKI.th1
    intro x
    change x ∈ SETFAM_1.meet S ↔ x ∈ m
    rw [SETFAM_1.def1 hSne]
    exact ⟨fun h => h m hmS, fun hxm c hc => hmmin c (hSord c hc) hc x hxm⟩
  obtain ⟨_, B, hbot, hB, rfl⟩ := (AXIOMS.sep_iff _ _ m).mp hmS
  exact ⟨B, hbot, hB, hmeq.symm⟩

theorem th3 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (halg : WAYBEL_8.isAlgebraic L) :
    CLweight L = CARD_1.card (WAYBEL_8.CompactSublatt L).carrier := by
  obtain ⟨⟨hbot, hB⟩, hmin⟩ :=
    (WAYBEL23.th71 hL hlb (WAYBEL_8.algebraic_isContinuous hL halg)).mp halg
  have hm := card_mem_basisCardinals hbot hB
  apply TARSKI.th1
  intro x
  constructor
  · exact th1 hbot hB x
  · apply SETFAM_1.th5 (mem_ne hm) ?_ x
    intro Z hZ
    obtain ⟨_, B, hb, hcl, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hZ
    exact CARD_1.th11 (hmin B hb hcl)

theorem th4 {T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hB : WAYBEL23.isCLBasis (YELLOW_1.InclPoset T.topology) B) :
    CANTOR_1.isBasis T B := by
  apply YELLOW_9.th32 hB.1
  intro A hAo p hp
  have hA : A ∈ (YELLOW_1.InclPoset T.topology).carrier := hAo
  have he := hB.2.2 A hA
  have hsub : WAYBEL_3.waybelow (YELLOW_1.InclPoset T.topology) A ∩ B ⊆
      (YELLOW_1.InclPoset T.topology).carrier :=
    fun z hz => hB.1 z ((XBOOLE_0.def4 _ _ _).mp hz).2
  rw [YELLOW_1.th22 hT hn hsub] at he
  have hp' : p ∈ TARSKI.union (WAYBEL_3.waybelow (YELLOW_1.InclPoset T.topology) A ∩ B) :=
    he ▸ hp
  obtain ⟨a, hpa, ha⟩ := (TARSKI.def4 _ _).mp hp'
  obtain ⟨haw, haB⟩ := (XBOOLE_0.def4 _ _ _).mp ha
  have haL := hB.1 a haB
  have hP := YELLOW_1.InclPoset_poset T.topology
  have hle := WAYBEL_3.th1 hP.1 hP.2.2 hA ((WAYBEL_3.th7 haL).mp haw)
  exact ⟨a, haB, hpa, (YELLOW_1.InclPoset_le.mp hle).2.2⟩

theorem th5 {T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T)
    (hL : WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology))
    (hlb : YELLOW_0.isLowerBounded (YELLOW_1.InclPoset T.topology))
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset T.topology))
    (hB : CANTOR_1.isBasis T B) :
    WAYBEL23.isWithBottom (YELLOW_1.InclPoset T.topology)
        (WAYBEL_0.finsups (YELLOW_1.InclPoset T.topology) B) ∧
      WAYBEL23.isCLBasis (YELLOW_1.InclPoset T.topology)
        (WAYBEL_0.finsups (YELLOW_1.InclPoset T.topology) B) := by
  let L := YELLOW_1.InclPoset T.topology
  let F := WAYBEL_0.finsups L B
  have hP : ORDERS_2.isPoset L := hL.2.2
  have hbot : YELLOW_0.Bottom L ∈ F :=
    WAYBEL_0.mem_finsups_iff.mpr ⟨∅, FINSET_1.empty_isFinite,
      (fun z hz => False.elim (not_mem_empty z hz)), (YELLOW_0.th42 hlb hP.2.2).1, rfl⟩
  have hjc : WAYBEL23.isJoinClosed L F := by
    intro x y hx hy _
    change x ∈ F at hx
    change y ∈ F at hy
    change YELLOW_0.sup (TARSKI.upair x y) L ∈ F
    obtain ⟨X, hXf, hXB, hXe, hxe⟩ := WAYBEL_0.mem_finsups_iff.mp hx
    obtain ⟨Y, hYf, hYB, hYe, hye⟩ := WAYBEL_0.mem_finsups_iff.mp hy
    have hu := YELLOW_2.th3 hP.2.2 hP.2.1 hL.2.1 hXe hYe
    refine WAYBEL_0.mem_finsups_iff.mpr ⟨X ∪ Y, FINSET_1.union_isFinite hXf hYf, ?_, hu.1, ?_⟩
    · intro z hz
      exact ((XBOOLE_0.def3 _ _ _).mp hz).elim (hXB z) (hYB z)
    · rw [YELLOW_0.th41 hP.2.2 hL.2.1 (WAYBEL_0.finsups_sub L B x hx)
        (WAYBEL_0.finsups_sub L B y hy), hu.2, hxe, hye]
  refine ⟨hbot, (WAYBEL23.th49 hL hlb hcont (WAYBEL_0.finsups_sub L B) hjc hbot).mpr ?_⟩
  intro x y hx hy hnot
  have hex : ∃ v, v ∈ y ∧ v ∉ x := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    exact YELLOW_1.InclPoset_le.mpr ⟨hy, hx,
      fun v hv => Classical.byContradiction fun hvx => hnone ⟨v, hv, hvx⟩⟩
  obtain ⟨v, hvy, hvx⟩ := hex
  have hyT : y ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family y hy)
  obtain ⟨b, hbB, hvb, hby⟩ := (YELLOW_9.th31 hT hB hyT).mp hy v hvy
  have hbL : b ∈ L.carrier := TOPS_2.th64.mp hB.2.1 b hbB
  have hbF : b ∈ F := WAYBEL_0.mem_finsups_iff.mpr
    ⟨TARSKI.singleton b, FINSET_1.singleton_isFinite b,
      (fun z hz => ((TARSKI.def1 b z).mp hz).symm ▸ hbB),
      (YELLOW_0.th38 hP.1 hP.2.2 hbL).1, (YELLOW_0.th39 hP.1 hP.2.2 hbL).1.symm⟩
  refine ⟨b, hbL, hbF, ?_, YELLOW_1.InclPoset_le.mpr ⟨hbL, hy, hby⟩⟩
  intro hbx
  exact hvx ((YELLOW_1.InclPoset_le.mp hbx).2.2 v hvb)

private theorem weight_sub_card {T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (hB : CANTOR_1.isBasis T B) : WAYBEL23.weight T ⊆ CARD_1.card B := by
  apply SETFAM_1.th3
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (CARD_1.th11 ?_), B, hB, rfl⟩
  intro z hz
  exact (ZFMISC_1.def1 _ _).mpr
    ((ZFMISC_1.def1 _ _).mp (T.topology_family z (TOPS_2.th64.mp hB.2.1 z hz)))

theorem th6 {T : PRE_TOPC.TopStruct.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hT : PRE_TOPC.isTopSpace T)
    (hn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hL : WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology))
    (hlb : YELLOW_0.isLowerBounded (YELLOW_1.InclPoset T.topology))
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset T.topology))
    (hinf : ¬ FINSET_1.isFinite T.carrier) :
    WAYBEL23.weight T = CLweight (YELLOW_1.InclPoset T.topology) := by
  let L := YELLOW_1.InclPoset T.topology
  obtain ⟨B1, hB1, hB1card⟩ := WAYBEL23.exists_basis_card_eq_weight T
  obtain ⟨B2, _, hB2, hB2card⟩ := th2 hcont hlb hL.2.2.2.2
  have hF := th5 hT hL hlb hcont hB1
  have hcard := YELLOW15.th27 hL.2.2 hL.2.1 hlb (TOPS_2.th64.mp hB1.2.1)
    (YELLOW15.th30 hT0 hinf hB1)
  apply TARSKI.th1
  intro x
  constructor
  · intro hx
    have h := weight_sub_card (th4 hT hn hB2)
    rw [hB2card] at h
    exact h x hx
  · intro hx
    have h := th1 hF.1 hF.2
    change CLweight L ⊆ CARD_1.card (WAYBEL_0.finsups L B1) at h
    rw [← hcard, hB1card] at h
    exact h x hx

theorem th7 {T : PRE_TOPC.TopStruct.{u}} {L : ORDERS_2.RelStr.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hL : YELLOW_1.InclPoset T.topology = L) :
    CARD_1.card T.carrier ⊆ CARD_1.card L.carrier := by
  rw [← hL]
  exact YELLOW15.th28 hT0

theorem th8 {T : PRE_TOPC.TopStruct.{u}} (hT0 : T_0TOPSP.isT0TopSpace T)
    (hfin : FINSET_1.isFinite T.carrier) :
    WAYBEL23.weight T = CARD_1.card T.carrier := by
  have hT := hT0.2.1
  let F := fun x : TarskiSet.{u} => SETFAM_1.meet (AXIOMS.sep T.topology (fun A => x ∈ A))
  have hmem : ∀ x, x ∈ T.carrier → T.carrier ∈ AXIOMS.sep T.topology (fun A => x ∈ A) :=
    fun x hx => (AXIOMS.sep_iff _ _ _).mpr ⟨hT.1, hx⟩
  have hself : ∀ x, x ∈ T.carrier → x ∈ F x := by
    intro x hx
    exact (SETFAM_1.def1 (mem_ne (hmem x hx))).mpr
      (fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).2)
  have hmin : ∀ x A, A ∈ T.topology → x ∈ A → F x ⊆ A :=
    fun x A hA hx => SETFAM_1.th3 ((AXIOMS.sep_iff _ _ _).mpr ⟨hA, hx⟩)
  have hopen : ∀ x, x ∈ T.carrier → F x ∈ T.topology := by
    intro x _
    apply TOPS_2.th20 hT
    · intro A hA
      exact T.topology_family A ((AXIOMS.sep_iff _ _ _).mp hA).1
    · intro A hA
      exact ((AXIOMS.sep_iff _ _ _).mp hA).1
    · apply FINSET_1.subset_isFinite (B := ZFMISC_1.bool T.carrier)
      · intro A hA
        exact T.topology_family A ((AXIOMS.sep_iff _ _ _).mp hA).1
      · exact FINSET_1.bool_isFinite hfin
  obtain ⟨f, hf, hdom, hval⟩ := FUNCT_1.sch_Lambda T.carrier F
  have hrng : ∀ y, y ∈ RELAT_1.rng f ↔ ∃ x, x ∈ T.carrier ∧ y = F x := by
    intro y
    rw [FUNCT_1.def3 hf.2, hdom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hval x hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x hx).symm⟩
  have hbasis : CANTOR_1.isBasis T (RELAT_1.rng f) := by
    apply YELLOW_9.th32
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (hrng y).mp hy
      exact hopen x hx
    · intro A hA p hp
      have hpT : p ∈ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family A hA) p hp
      exact ⟨F p, (hrng _).mpr ⟨p, hpT, rfl⟩, hself p hpT, hmin p A hA hp⟩
  have hinj : FUNCT_1.isOneToOne f := by
    intro x y hx hy he
    rw [hdom] at hx hy
    rw [hval x hx, hval y hy] at he
    have hnT : ¬ XBOOLE_0.isEmpty T.carrier := fun h => h ⟨x, hx⟩
    apply hT0.2.2 x y (Or.inr ⟨hnT, hx⟩) (Or.inr ⟨hnT, hy⟩)
    intro G _ hG
    constructor
    · intro hxG
      have := hmin x G hG hxG
      rw [he] at this
      exact this y (hself y hy)
    · intro hyG
      have := hmin y G hG hyG
      rw [← he] at this
      exact this x (hself x hx)
  have hcard : CARD_1.card T.carrier = CARD_1.card (RELAT_1.rng f) :=
    (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hinj, hdom, rfl⟩)
  obtain ⟨B, hB, hBc⟩ := WAYBEL23.exists_basis_card_eq_weight T
  apply TARSKI.th1
  intro z
  constructor
  · intro hz
    have h := weight_sub_card hbasis
    rw [← hcard] at h
    exact h z hz
  · intro hz
    have hsub : RELAT_1.rng f ⊆ B := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (hrng y).mp hy
      exact YELLOW15.th31 hT hfin hB hx
    have h := CARD_1.th11 hsub
    rw [← hcard, hBc] at h
    exact h z hz

theorem th9 {T : PRE_TOPC.TopStruct.{u}} {L1 : ORDERS_2.RelStr.{u}}
    (hcont : WAYBEL_3.isContinuous L1) (hlb : YELLOW_0.isLowerBounded L1)
    (hL : WAYBEL_0.isLATTICE L1)
    (he : YELLOW_1.InclPoset T.topology = L1) (hfin : FINSET_1.isFinite T.carrier) :
    CLweight L1 = CARD_1.card L1.carrier := by
  have hP : ORDERS_2.isPoset L1 := hL.2.2
  have hbot := carrier_withBottom hlb hP.2.2
  have hcl := YELLOW15.th25 hcont
  have hLfin : FINSET_1.isFinite L1.carrier := by
    rw [← he]
    exact FINSET_1.subset_isFinite (fun A hA => T.topology_family A hA)
      (FINSET_1.bool_isFinite hfin)
  apply TARSKI.th1
  intro z
  constructor
  · exact th1 hbot hcl z
  · apply SETFAM_1.th5 (mem_ne (card_mem_basisCardinals hbot hcl)) ?_ z
    intro Z hZ
    obtain ⟨_, B, hb, hB, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hZ
    have hc := ((WAYBEL23.th48 hL hlb hcont hB.1 hB.2.1 hb).mp hB).1
    rw [← YELLOW15.th26 hP hLfin] at hc
    exact CARD_1.th11 hc

theorem th10 {L1 : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    {B2 : TarskiSet.{u}}
    (h1 : YELLOW_9.isTopAugmentation L1 T1) (h2 : YELLOW_9.isTopAugmentation L1 T2)
    (hpair : WAYBEL30.isMeetContinuousLawsonPair T2 T1)
    (hB2 : CANTOR_1.isBasis T2.toTopStruct B2) :
    CANTOR_1.isBasis T1.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool T1.carrier)
        (fun U => ∃ V, V ⊆ T2.carrier ∧ V ∈ B2 ∧ U = WAYBEL_0.uparrow L1 V)) := by
  have e1 : T1.toRelStr = L1 := h1
  have e2 : T2.toRelStr = L1 := h2
  have c1 : T1.carrier = L1.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) e1
  have c2 : T2.carrier = L1.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) e2
  have hP : ORDERS_2.isPoset L1 := e2 ▸ hpair.2.2.1.1.2.2
  have hS : WAYBEL11.isScott T1 := hpair.2.2.2.2.2.2.2
  have hsig : WAYBEL11.sigma T1.toRelStr = T1.topology := by
    obtain ⟨hEx, hn, hN, hc, _, _, _, hSs⟩ := hpair
    have hc21 : T1.carrier = T2.carrier := c1.trans c2.symm
    have he21 : T1.toRelStr = T2.toRelStr := e1.trans e2.symm
    exact WAYBEL14.th23 (hc21.symm ▸ hEx) (hc21.symm ▸ hn)
      (he21.symm ▸ hN.1.2.2) (he21.symm ▸ hc) hSs
  have hlaw : WAYBEL19.lambda T2.toRelStr = T2.topology :=
    WAYBEL30.th9 hpair.2.2.1.2 hpair.2.2.2.2.2.1
  apply YELLOW_9.th32
  · intro U hU
    obtain ⟨V, hV, hVB, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    have hVo : V ∈ WAYBEL19.lambda T2.toRelStr := hlaw.symm ▸ hB2.2.1 V hVB
    have hu := WAYBEL30.th14 hpair hV hVo
    rw [hsig, e2] at hu
    exact hu
  · intro A hA p hp
    have hAs : A ⊆ T1.carrier := (ZFMISC_1.def1 _ _).mp (T1.topology_family A hA)
    have hupper : WAYBEL_0.isUpper T1.toRelStr A := ((hS A hAs).mp hA).2
    have hAsig : A ∈ WAYBEL11.sigma T2.toRelStr := by
      rw [e2, ← e1, hsig]
      exact hA
    have hA2 : PRE_TOPC.isOpen T2.toTopStruct A := by
      change A ∈ T2.topology
      rw [← hlaw]
      exact WAYBEL30.th10 hpair.2.2.1.2 hpair.2.2.2.2.2.1 A hAsig
    have hAu := YELLOW_8.th9 hB2 hA2
    rw [hAu] at hp
    obtain ⟨G, hpG, hG⟩ := (TARSKI.def4 _ _).mp hp
    obtain ⟨hGs, hGB, hGA⟩ := (AXIOMS.sep_iff _ _ _).mp hG
    have hG2 : G ⊆ T2.carrier := (ZFMISC_1.def1 _ _).mp hGs
    have hGL : G ⊆ L1.carrier := c2 ▸ hG2
    refine ⟨WAYBEL_0.uparrow L1 G, ?_, (WAYBEL_0.th16 hP.1 hGL).2 p hpG, ?_⟩
    · refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, G, hG2, hGB, rfl⟩
      rw [c1]
      exact WAYBEL_0.uparrow_sub _ _
    · intro z hz
      obtain ⟨hzL, y, hyL, hyz, hyG⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      rw [e1] at hupper
      exact hupper y z hyL hzL (hGA y hyG) hyz

theorem lm1 {L1 : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (h1 : YELLOW_9.isTopAugmentation L1 T1) (h2 : YELLOW_9.isTopAugmentation L1 T2)
    (hpair : WAYBEL30.isMeetContinuousLawsonPair T2 T1) :
    WAYBEL23.weight T1.toTopStruct ⊆ WAYBEL23.weight T2.toTopStruct := by
  obtain ⟨B1, hB1, hcard⟩ := WAYBEL23.exists_basis_card_eq_weight T2.toTopStruct
  obtain ⟨f, hf, hdom, hval⟩ := FUNCT_1.sch_Lambda B1 (WAYBEL_0.uparrow L1)
  have hb := th10 h1 h2 hpair hB1
  have hle := (CARD_1.th12
    (AXIOMS.sep (ZFMISC_1.bool T1.carrier)
      (fun U => ∃ V, V ⊆ T2.carrier ∧ V ∈ B1 ∧ U = WAYBEL_0.uparrow L1 V)) B1).mpr ?_
  · intro z hz
    have h := weight_sub_card hb z hz
    rw [← hcard]
    exact hle z h
  · refine ⟨f, hf, hdom, ?_⟩
    intro U hU
    obtain ⟨V, _, hVB, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    exact (FUNCT_1.def3 hf.2).mpr ⟨V, hdom.symm ▸ hVB, (hval V hVB).symm⟩

private theorem finite_compact {L1 : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L1) (hfin : FINSET_1.isFinite L1.carrier)
    {x : TarskiSet.{u}} (hx : x ∈ L1.carrier) : WAYBEL_3.isCompact L1 x := by
  have h := hx
  rw [YELLOW15.th26 hP hfin] at h
  exact (WAYBEL_8.mem_CompactSublatt.mp h).2

theorem th11 {L1 : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L1) (hfin : FINSET_1.isFinite L1.carrier)
    (hx : x ∈ L1.carrier) : x ∈ WAYBEL_8.compactbelow L1 x :=
  (WAYBEL_8.th4 hx).mpr ⟨hP.1 x hx, finite_compact hP hfin hx⟩

theorem th12 {L1 : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L1) (hfin : FINSET_1.isFinite L1.carrier) :
    WAYBEL_8.isArithmetic L1 := by
  have hP : ORDERS_2.isPoset L1 := hL.2.2
  have hup : WAYBEL_0.isUpComplete L1 := by
    intro X hX hXn _
    have hXfin := FINSET_1.subset_isFinite hX hfin
    have hex := (YELLOW_0.th54 hL.2.1.1 hP.1 hP.2.1 hP.2.2).mp hL.2.1 X hXfin hXn hX
    exact (YELLOW_0.th15 hP.2.2 X).mp hex
  refine ⟨⟨?_, hup, ?_⟩, ?_⟩
  · intro x hx
    have hxx := th11 hP hfin hx
    refine ⟨mem_ne hxx, ?_⟩
    intro y z _ _ hy hz
    exact ⟨x, hx, hxx, ((AXIOMS.sep_iff _ _ _).mp hy).2.1,
      ((AXIOMS.sep_iff _ _ _).mp hz).2.1⟩
  · intro x hx
    have hxx := th11 hP hfin hx
    have hub : LATTICE3.isSetLEThan L1 (WAYBEL_8.compactbelow L1 x) x :=
      fun y _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).2.1
    have hlub : ∀ b, b ∈ L1.carrier →
        LATTICE3.isSetLEThan L1 (WAYBEL_8.compactbelow L1 x) b → ORDERS_2.le L1 x b :=
      fun b _ hb => hb x hx hxx
    exact ((YELLOW_0.def9 ((YELLOW_0.th15 hP.2.2 _).mpr ⟨x, hx, hub, hlub⟩)).2.2.2
      x hx hub hlub)
  · intro x y _ _ hinf
    rw [← YELLOW15.th26 hP hfin]
    exact (YELLOW_0.def10 hinf).1

/-- Cluster registration: every finite lattice is arithmetic. -/
theorem reg_finite_arithmetic {L1 : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L1) (hfin : FINSET_1.isFinite L1.carrier) :
    WAYBEL_8.isArithmetic L1 :=
  th12 hL hfin

/-- Cluster registration: there exists a finite one-element bounded lattice. -/
theorem reg_exists_finite_oneElement_lattice :
    ∃ L : ORDERS_2.RelStr.{u},
      ORDERS_2.isReflexive L ∧ ORDERS_2.isTransitive L ∧ ORDERS_2.isAntisymmetric L ∧
      LATTICE3.withSuprema L ∧ LATTICE3.withInfima L ∧ YELLOW_0.isLowerBounded L ∧
      STRUCT_0.isCElement CARD_1.num1 L.toOneSorted ∧ FINSET_1.isFinite L.carrier := by
  let D : TarskiSet.{u} := TARSKI.singleton ∅
  let L : ORDERS_2.RelStr.{u} := YELLOW_1.InclPoset D
  have h0 : (∅ : TarskiSet.{u}) ∈ L.carrier := (TARSKI.def1 _ _).mpr rfl
  have hall : ∀ x, x ∈ L.carrier → x = (∅ : TarskiSet.{u}) :=
    fun x hx => (TARSKI.def1 _ _).mp hx
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset D
  have hle : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ORDERS_2.le L x y := by
    intro x y hx hy
    rw [hall x hx, hall y hy]
    exact hP.1 _ h0
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := by
    intro h
    change L.carrier = (∅ : TarskiSet.{u}) at h
    exact mem_ne h0 h
  refine ⟨L, hP.1, hP.2.1, hP.2.2, ?_, ?_, ?_, CARD_1.th30 _, FINSET_1.singleton_isFinite _⟩
  · exact ⟨hne, fun x y hx hy => ⟨∅, h0, hle x _ hx h0, hle y _ hy h0,
      fun z hz _ _ => hle _ z h0 hz⟩⟩
  · exact ⟨hne, fun x y hx hy => ⟨∅, h0, hle _ x h0 hx, hle _ y h0 hy,
      fun z hz _ _ => hle z _ hz h0⟩⟩
  · exact ⟨∅, h0, fun y hy _ => hle _ y h0 hy⟩

theorem th13 {L1 : ORDERS_2.RelStr.{u}} {B1 : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L1) (hfin : FINSET_1.isFinite L1.carrier)
    (hbot : WAYBEL23.isWithBottom L1 B1) (hB : WAYBEL23.isCLBasis L1 B1) :
    CARD_1.card B1 = CLweight L1 ↔ B1 = (WAYBEL_8.CompactSublatt L1).carrier := by
  have hP : ORDERS_2.isPoset L1 := hL.2.2
  have hlb : YELLOW_0.isLowerBounded L1 :=
    YELLOW11.finite_semilattice_isLowerBounded hL.1.1 ⟨hL.1, hP⟩ hfin
  have halg := (th12 hL hfin).1
  have hcont := WAYBEL_8.algebraic_isContinuous hL halg
  have hw := th3 hL hlb halg
  constructor
  · intro he
    have hsub := ((WAYBEL23.th48 hL hlb hcont hB.1 hB.2.1 hbot).mp hB).1
    have hCfin : FINSET_1.isFinite (WAYBEL_8.CompactSublatt L1).carrier := by
      rw [← YELLOW15.th26 hP hfin]
      exact hfin
    exact (PRE_POLY.th8 hCfin (FINSET_1.subset_isFinite hB.1 hfin) hsub
      (hw.symm.trans he.symm)).symm
  · intro he
    rw [he, hw]

/-- WAYBEL31:def 2 — Way_Up(a,A), the elements way above a that are not above A. -/
noncomputable def Way_Up (L1 : ORDERS_2.RelStr.{u}) (a A : TarskiSet.{u}) : TarskiSet.{u} :=
  WAYBEL_3.wayabove L1 a \ WAYBEL_0.uparrow L1 A

theorem def2 (L1 : ORDERS_2.RelStr.{u}) (a A : TarskiSet.{u}) :
    Way_Up L1 a A = WAYBEL_3.wayabove L1 a \ WAYBEL_0.uparrow L1 A := rfl

theorem th14 (L1 : ORDERS_2.RelStr.{u}) (a : TarskiSet.{u}) :
    Way_Up L1 a ∅ = WAYBEL_3.wayabove L1 a := by
  apply TARSKI.th1
  intro z
  rw [def2, XBOOLE_0.def5]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro hu
  obtain ⟨y, _, _, hy⟩ := ((AXIOMS.sep_iff _ _ _).mp hu).2
  exact not_mem_empty y hy

theorem th15 {L1 : ORDERS_2.RelStr.{u}} {A a : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L1) (ha : a ∈ L1.carrier)
    (hA : a ∈ WAYBEL_0.uparrow L1 A) : Way_Up L1 a A = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1
  intro z
  rw [XBOOLE_0.empty_iff, def2, XBOOLE_0.def5]
  constructor
  · rintro ⟨hz, hzn⟩
    obtain ⟨hzL, haz⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    obtain ⟨_, y, hyL, hya, hyA⟩ := (AXIOMS.sep_iff _ _ _).mp hA
    have hle := WAYBEL_3.th1 hP.1 hP.2.2 hzL haz
    exact hzn ((AXIOMS.sep_iff _ _ _).mpr
      ⟨hzL, y, hyL, hP.2.1 y a z hyL ha hzL hya hle, hyA⟩)
  · exact False.elim

theorem th16 {L1 : ORDERS_2.RelStr.{u}} (hfin : FINSET_1.isFinite L1.carrier) :
    FINSET_1.isFinite (WAYBEL_0.Ids L1) :=
  FINSET_1.subset_isFinite (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1)
    (FINSET_1.bool_isFinite hfin)

theorem th17 {L1 : ORDERS_2.RelStr.{u}} {B1 : TarskiSet.{u}}
    (hL : WAYBEL_0.isSupSemilattice L1) (hlb : YELLOW_0.isLowerBounded L1)
    (hcont : WAYBEL_3.isContinuous L1) (hinf : ¬ FINSET_1.isFinite L1.carrier)
    (hbot : WAYBEL23.isWithBottom L1 B1) (hB : WAYBEL23.isCLBasis L1 B1) :
    ¬ FINSET_1.isFinite B1 := by
  intro hfin
  apply hinf
  have hS := YELLOW_0.th56 (L := L1) hB.1
  have hf := WAYBEL23.supMap_isFunctionOf hL.2 hcont.2.1 hS.1 hS.2
  have hdom := (WAYBEL23.th51 (mem_ne (hB.1 _ hbot)) hL.2 hcont.2.1 hS.1 hS.2).1
  have hrng := WAYBEL23.th65 hL.2 hL.1 hlb hcont hB hbot
  have hI : FINSET_1.isFinite (WAYBEL_0.Ids (YELLOW_0.subrelstr L1 B1)) := th16 hfin
  rw [← hdom] at hI
  have him := FINSET_1.image_isFinite hf.1.1 hI
  rwa [RELAT_1.th113, hrng] at him

theorem th18 {L1 : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hc : LATTICE3.isCompletePoset L1) (hP : ORDERS_2.isPoset L1)
    (hx : x ∈ L1.carrier) (hcomp : WAYBEL_3.isCompact L1 x) :
    x = YELLOW_0.inf (WAYBEL_3.wayabove L1 x) L1 := by
  have hxx : x ∈ WAYBEL_3.wayabove L1 x := (WAYBEL_3.th8 hx).mpr hcomp
  have h1 := (YELLOW_2.th22 hc hP.2.2 hx hxx).2
  have h2 := (WAYBEL14.th9 hc hP.1 hP.2.2 hx).2
  have hex : YELLOW_0.exInfOf (WAYBEL_3.wayabove L1 x) L1 :=
    (YELLOW_0.th17 hc hP.2.2 _).2
  exact hP.2.2 _ _ hx (YELLOW_0.def10 hex).1 h2 h1

/-- The family of sets Way_Up(a,A) generated by a basis. -/
noncomputable def wayUpFamily (L1 : ORDERS_2.RelStr.{u}) (B1 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L1.carrier)
    (fun W => ∃ a A, a ∈ L1.carrier ∧ a ∈ B1 ∧ A ⊆ B1 ∧ FINSET_1.isFinite A ∧
      W = Way_Up L1 a A)

private theorem wayUp_sub (L1 : ORDERS_2.RelStr.{u}) (a A : TarskiSet.{u}) :
    Way_Up L1 a A ⊆ L1.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp ((XBOOLE_0.def5 _ _ _).mp hz).1).1

private theorem mem_wayUpFamily {L1 : ORDERS_2.RelStr.{u}} {B1 W : TarskiSet.{u}} :
    W ∈ wayUpFamily L1 B1 ↔
      ∃ a A, a ∈ L1.carrier ∧ a ∈ B1 ∧ A ⊆ B1 ∧ FINSET_1.isFinite A ∧
        W = Way_Up L1 a A := by
  constructor
  · exact fun h => ((AXIOMS.sep_iff _ _ _).mp h).2
  · intro h
    obtain ⟨a, A, ha, haB, hAB, hAf, rfl⟩ := h
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (wayUp_sub L1 a A), a, A, ha, haB, hAB, hAf, rfl⟩

private theorem finite_subset_sequence {B A : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hAB : A ⊆ B) :
    ∃ p, p ∈ FINSEQ_1.finSeqs B ∧ RELAT_1.rng p = A := by
  have hnat : ORDINAL1.isNatural (CARD_1.card A) := CARD_1.card_finite_mem_omega hA
  have heq : TARSKI.are_equipotent (FINSEQ_1.Seg (CARD_1.card A)) (CARD_1.card A) :=
    (CARD_1.th5 _ _).mpr
      ((FINSEQ_1.th57 hnat).trans (CARD_1.card_of_cardinal (CARD_1.card_isCardinal A)).symm)
  obtain ⟨p, hp, _, hpd, hpr⟩ := (WELLORD2.are_equipotent_fun _ _).mp
    (WELLORD2.th15 heq (WELLORD2.are_equipotent_symm (CARD_1.def2 A)))
  exact ⟨p, (FINSEQ_1.def11 B p).mpr ⟨⟨hp, CARD_1.card A, hnat, hpd⟩, hpr ▸ hAB⟩, hpr⟩

private theorem card_product_congr {X1 X2 Y1 Y2 : TarskiSet.{u}}
    (h1 : CARD_1.card X1 = CARD_1.card Y1) (h2 : CARD_1.card X2 = CARD_1.card Y2) :
    CARD_1.card (ZFMISC_1.product X1 X2) = CARD_1.card (ZFMISC_1.product Y1 Y2) :=
  (CARD_2.th8 ((CARD_1.th5 _ _).mpr h1) ((CARD_1.th5 _ _).mpr h2)).2

theorem th19 {L1 : ORDERS_2.RelStr.{u}} {B1 : TarskiSet.{u}}
    (hL : WAYBEL_0.isSupSemilattice L1) (hlb : YELLOW_0.isLowerBounded L1)
    (hcont : WAYBEL_3.isContinuous L1) (hinf : ¬ FINSET_1.isFinite L1.carrier)
    (hbot : WAYBEL23.isWithBottom L1 B1) (hB : WAYBEL23.isCLBasis L1 B1) :
    CARD_1.card (wayUpFamily L1 B1) ⊆ CARD_1.card B1 := by
  have hBinf := th17 hL hlb hcont hinf hbot hB
  let P := ZFMISC_1.product B1 (FINSEQ_1.finSeqs B1)
  let G := fun z : TarskiSet.{u} => Way_Up L1 (XTUPLE_0.fst z) (RELAT_1.rng (XTUPLE_0.snd z))
  have hG : ∀ a p, G (TARSKI.pair a p) = Way_Up L1 a (RELAT_1.rng p) := by
    intro a p
    dsimp only [G]
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  obtain ⟨f, hf, hdom, hval⟩ := FUNCT_1.sch_Lambda P G
  have hle : CARD_1.card (wayUpFamily L1 B1) ⊆ CARD_1.card P := by
    apply (CARD_1.th12 _ _).mpr
    refine ⟨f, hf, hdom, ?_⟩
    intro W hW
    obtain ⟨a, A, _, haB, hAB, hAf, rfl⟩ := mem_wayUpFamily.mp hW
    obtain ⟨p, hp, hpA⟩ := finite_subset_sequence hAf hAB
    have hz : TARSKI.pair a p ∈ P := ZFMISC_1.th87.mpr ⟨haB, hp⟩
    refine (FUNCT_1.def3 hf.2).mpr ⟨TARSKI.pair a p, hdom.symm ▸ hz, ?_⟩
    rw [hval _ hz, hG, hpA]
  have hc : CARD_1.card P = CARD_1.card B1 :=
    (card_product_congr rfl (CARD_4.th24 hBinf).symm).trans (CARD_4.th18 hBinf).2
  rwa [hc] at hle

private theorem finite_image_closed {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, x ∈ X → F x ⊆ T.carrier ∧ PRE_TOPC.isClosed T (F x)) :
    PRE_TOPC.isClosed T
      (TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun U => ∃ x, x ∈ X ∧ U = F x))) := by
  let W := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun U => ∃ x, x ∈ X ∧ U = F x)
  obtain ⟨f, hf, hd, hv⟩ := FUNCT_1.sch_Lambda X F
  have hsub : W ⊆ RELAT_1.image f X := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    have hxd : x ∈ RELAT_1.dom f := hd.symm ▸ hx
    refine (RELAT_1.def13 _ _ _).mpr ⟨x, ?_, hx⟩
    rw [← hv x hx]
    exact FUNCT_1.apply_spec hxd
  apply TOPS_2.th21 hT
  · exact fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    exact (hF x hx).2
  · exact FINSET_1.subset_isFinite hsub (FINSET_1.image_isFinite hf hX)

theorem th20 {T : WAYBEL_9.TopRelStr.{u}} {X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : WAYBEL_9.isTopLattice T) (hc : LATTICE3.isCompletePoset T.toRelStr)
    (hLaw : WAYBEL19.isLawson T)
    (hX : X ⊆ T.carrier) (hXf : FINSET_1.isFinite X) :
    PRE_TOPC.isOpen T.toTopStruct
        (PRE_TOPC.compl T.toOneSorted (WAYBEL_0.uparrow T.toRelStr X)) ∧
      PRE_TOPC.isOpen T.toTopStruct
        (PRE_TOPC.compl T.toOneSorted (WAYBEL_0.downarrow T.toRelStr X)) := by
  have h38 := fun x (hx : x ∈ X) => WAYBEL19.th38 hEx hTne hT.2 hT.1 hc hLaw (hX x hx)
  have he := YELLOW_9.th4 (R := T.toRelStr) hX
  constructor
  · change PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.uparrow T.toRelStr X)
    rw [he.1]
    apply finite_image_closed hT.2 hXf
    intro x hx
    exact ⟨WAYBEL_0.uparrow_sub _ _, (h38 x hx).1⟩
  · change PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrow T.toRelStr X)
    rw [he.2]
    apply finite_image_closed hT.2 hXf
    intro x hx
    exact ⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, (h38 x hx).2.1⟩

/-- A continuous lower-bounded lattice with its Lawson topology. -/
def isContinuousLawsonLattice (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier) ∧
  T.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_9.isTopLattice T ∧
  LATTICE3.isCompletePoset T.toRelStr ∧ WAYBEL_3.isContinuous T.toRelStr ∧
  YELLOW_0.isLowerBounded T.toRelStr ∧ WAYBEL19.isLawson T

private theorem lawson_basis_generated {T : WAYBEL_9.TopRelStr.{u}} {B1 : TarskiSet.{u}}
    (h : isContinuousLawsonLattice T)
    (hbot : WAYBEL23.isWithBottom T.toRelStr B1) (hB : WAYBEL23.isCLBasis T.toRelStr B1) :
    CANTOR_1.isBasis T.toTopStruct (wayUpFamily T.toRelStr B1) := by
  obtain ⟨hEx, hn, hT, hc, hcont, hlb, hLaw⟩ := h
  let L := T.toRelStr
  have hP : ORDERS_2.isPoset L := hT.1.2.2
  let S := WAYBEL26.scottAug L
  have hSL : S.toRelStr = L := rfl
  have hLB := WAYBEL19.th32 hEx hn hT.2 hT.1 hc hLaw
  apply YELLOW_9.th32
  · intro U hU
    obtain ⟨a, A, ha, _, hAB, hAf, rfl⟩ := mem_wayUpFamily.mp hU
    have hao := (WAYBEL19.th40 hEx hn hT.2 hT.1 hc hcont hLaw ha).1
    have hAT : A ⊆ T.carrier := fun z hz => hB.1 z (hAB z hz)
    have hAo := (th20 hEx hn hT hc hLaw hAT hAf).1
    have heq : Way_Up L a A =
        WAYBEL_3.wayabove L a ∩ PRE_TOPC.compl T.toOneSorted (WAYBEL_0.uparrow L A) := by
      apply TARSKI.th1
      intro z
      rw [def2, XBOOLE_0.def5, XBOOLE_0.def4]
      change _ ↔ _ ∧ z ∈ XBOOLE_0.sdiffSet T.carrier (WAYBEL_0.uparrow L A)
      rw [XBOOLE_0.sdiffSet_iff]
      constructor
      · rintro ⟨hz, hzn⟩
        exact ⟨hz, ((AXIOMS.sep_iff _ _ _).mp hz).1, hzn⟩
      · rintro ⟨hz, _, hzn⟩
        exact ⟨hz, hzn⟩
    change Way_Up L a A ∈ T.topology
    rw [heq]
    exact hT.2.2.2 _ _
      ((ZFMISC_1.def1 _ _).mp (T.topology_family _ hao))
      ((ZFMISC_1.def1 _ _).mp (T.topology_family _ hAo)) hao hAo
  · intro A hA p hp
    have hAs : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family A hA)
    obtain ⟨U, hU, hpU, hUA⟩ := (YELLOW_9.th31 hT.2 hLB hAs).mp hA p hp
    obtain ⟨W, FT, hW, hFT, hFTf, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    obtain ⟨hpW, hpFT⟩ := (XBOOLE_0.def5 _ _ _).mp hpU
    have hWe := WAYBEL14.th33 (L := S) hEx hn hP hc (WAYBEL26.scottAug_isScott L) hcont hW
    rw [hWe] at hpW
    obtain ⟨K, hpK, hK⟩ := (TARSKI.def4 _ _).mp hpW
    obtain ⟨x, hxW, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hK).2
    obtain ⟨hpL, hxp⟩ := (AXIOMS.sep_iff _ _ _).mp hpK
    have hxL : x ∈ L.carrier := by
      have hsig : WAYBEL11.sigma S.toRelStr = S.topology :=
        WAYBEL14.th23 hEx hn hP hc (WAYBEL26.scottAug_isScott L)
      have hwS : W ∈ S.topology := hsig ▸ hW
      exact (ZFMISC_1.def1 _ _).mp (S.topology_family W hwS) x hxW
    obtain ⟨b, hbL, hbB, hxb, hbp⟩ :=
      ((WAYBEL23.th47 hT.1 hlb hcont hB.1 hB.2.1 hbot).mp hB) x p hxL hpL hxp
    have hex : ∀ y, y ∈ FT → ∃ c,
        c ∈ L.carrier ∧ c ∈ B1 ∧ ¬ ORDERS_2.le L c p ∧ WAYBEL_3.isWayBelow L c y := by
      intro y hy
      have hyL : y ∈ L.carrier := hFT y hy
      apply ((WAYBEL23.th46 hT.1 hlb hcont hB.1 hB.2.1).mp hB) p y hpL hyL
      intro hyp
      exact hpFT ((AXIOMS.sep_iff _ _ _).mpr ⟨hpL, y, hyL, hyp, hy⟩)
    let G := fun y : TarskiSet.{u} =>
      @dite TarskiSet.{u}
        (∃ c, c ∈ L.carrier ∧ c ∈ B1 ∧ ¬ ORDERS_2.le L c p ∧ WAYBEL_3.isWayBelow L c y)
        (Classical.propDecidable _) (fun hy => Classical.choose hy) (fun _ => ∅)
    have hG : ∀ y, y ∈ FT →
        G y ∈ L.carrier ∧ G y ∈ B1 ∧ ¬ ORDERS_2.le L (G y) p ∧
          WAYBEL_3.isWayBelow L (G y) y := by
      intro y hy
      dsimp only [G]
      rw [dite_eq_left (hex y hy)]
      exact Classical.choose_spec (hex y hy)
    obtain ⟨f, hf, hd, hv⟩ := FUNCT_1.sch_Lambda FT G
    let FF := RELAT_1.rng f
    have hFF : ∀ c, c ∈ FF →
        c ∈ L.carrier ∧ c ∈ B1 ∧ ¬ ORDERS_2.le L c p := by
      intro c hcFF
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hf.2).mp hcFF
      rw [hd] at hy
      rw [hv y hy]
      exact ⟨(hG y hy).1, (hG y hy).2.1, (hG y hy).2.2.1⟩
    have hFFf : FINSET_1.isFinite FF := FINSET_1.th8 hf (hd.symm ▸ hFTf)
    refine ⟨Way_Up L b FF, mem_wayUpFamily.mpr
      ⟨b, FF, hbL, hbB, fun c hcFF => (hFF c hcFF).2.1, hFFf, rfl⟩, ?_, ?_⟩
    · apply (XBOOLE_0.def5 _ _ _).mpr
      refine ⟨(WAYBEL_3.th8 hpL).mpr hbp, ?_⟩
      intro hup
      obtain ⟨c, _, hcp, hcFF⟩ := ((AXIOMS.sep_iff _ _ _).mp hup).2
      exact (hFF c hcFF).2.2 hcp
    · intro z hz
      apply hUA z
      obtain ⟨hzb, hzn⟩ := (XBOOLE_0.def5 _ _ _).mp hz
      apply (XBOOLE_0.def5 _ _ _).mpr
      constructor
      · have hzx := (WAYBEL_3.th12 hP.1 hP.2.1 hxL hbL hxb).2 z hzb
        rw [hWe]
        refine (TARSKI.def4 _ _).mpr ⟨WAYBEL_3.wayabove L x, hzx, ?_⟩
        exact (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1),
            x, hxW, rfl⟩
      · intro hzFT
        obtain ⟨hzL, y, hyL, hyz, hy⟩ := (AXIOMS.sep_iff _ _ _).mp hzFT
        obtain ⟨hcL, _, _, hcy⟩ := hG y hy
        have hcz := WAYBEL_3.th1 hP.1 hP.2.2 hzL
          (WAYBEL_3.th2 hP.2.1 hcL hcL hyL hzL (hP.1 _ hcL) hcy hyz)
        have hcf : G y ∈ FF :=
          (FUNCT_1.def3 hf.2).mpr ⟨y, hd.symm ▸ hy, (hv y hy).symm⟩
        exact hzn ((AXIOMS.sep_iff _ _ _).mpr ⟨hzL, G y, hcL, hcz, hcf⟩)

theorem th21 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}} {B1 : TarskiSet.{u}}
    (hT : YELLOW_9.isTopAugmentation L1 T) (h : isContinuousLawsonLattice T)
    (hbot : WAYBEL23.isWithBottom L1 B1) (hB : WAYBEL23.isCLBasis L1 B1) :
    CANTOR_1.isBasis T.toTopStruct (wayUpFamily L1 B1) := by
  have he : T.toRelStr = L1 := hT
  subst L1
  exact lawson_basis_generated h hbot hB

private theorem compl_mem {T : PRE_TOPC.TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T.toOneSorted A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff _ _ _

private theorem lawson_T0 {T : WAYBEL_9.TopRelStr.{u}}
    (h : isContinuousLawsonLattice T) : T_0TOPSP.isT0TopSpace T.toTopStruct := by
  obtain ⟨hEx, hn, hT, hc, _, _, hLaw⟩ := h
  refine ⟨hn, hT.2, ?_⟩
  intro x y hx hy hall
  have hne : ¬ XBOOLE_0.isEmpty T.carrier := by
    rintro h0
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hn
    exact h0 ⟨z, hz⟩
  have hxT : x ∈ T.carrier := SUBSET_1.isElement_mem hne hx
  have hyT : y ∈ T.carrier := SUBSET_1.isElement_mem hne hy
  have hs := (WAYBEL19.th38 hEx hn hT.2 hT.1 hc hLaw hyT).2.2
  have hopen : PRE_TOPC.isOpen T.toTopStruct
      (PRE_TOPC.compl T.toOneSorted (TARSKI.singleton y)) := hs
  apply Classical.byContradiction
  intro hxy
  have hxC : x ∈ PRE_TOPC.compl T.toOneSorted (TARSKI.singleton y) :=
    compl_mem.mpr ⟨hxT, fun h => hxy ((TARSKI.def1 _ _).mp h)⟩
  have hsub : PRE_TOPC.compl T.toOneSorted (TARSKI.singleton y) ⊆ T.carrier :=
    fun _ h => (compl_mem.mp h).1
  have hyC := (hall _ hsub hopen).mp hxC
  exact (compl_mem.mp hyC).2 ((TARSKI.def1 _ _).mpr rfl)

theorem lm2 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hT : YELLOW_9.isTopAugmentation L1 T) (h : isContinuousLawsonLattice T) :
    WAYBEL23.weight T.toTopStruct ⊆ CLweight L1 := by
  have he : T.toRelStr = L1 := hT
  have hcT : T.carrier = L1.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) he
  have hL : WAYBEL_0.isLATTICE L1 := he ▸ h.2.2.1.1
  have hcont : WAYBEL_3.isContinuous L1 := he ▸ h.2.2.2.2.1
  have hlb : YELLOW_0.isLowerBounded L1 := he ▸ h.2.2.2.2.2.1
  obtain ⟨B1, hbot, hB, hcard⟩ := th2 hcont hlb hL.2.2.2.2
  by_cases hfin : FINSET_1.isFinite L1.carrier
  · have hTfin : FINSET_1.isFinite T.carrier := hcT.symm ▸ hfin
    rw [th8 (lawson_T0 h) hTfin, hcT, ← hcard,
      (th13 hL hfin hbot hB).mp hcard, ← YELLOW15.th26 hL.2.2 hfin]
  · have hb := th21 hT h hbot hB
    have h19 := th19 ⟨hL.2.1, hL.2.2⟩ hlb hcont hfin hbot hB
    rw [hcard] at h19
    exact fun z hz => h19 z (weight_sub_card hb z hz)

/-- A continuous complete lattice with its Scott topology. -/
def isContinuousScottLattice (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE T.toRelStr ∧ LATTICE3.isCompletePoset T.toRelStr ∧
  WAYBEL_3.isContinuous T.toRelStr ∧ WAYBEL11.isScott T

/-- The infima of members of a family. -/
noncomputable def infFamily (L : ORDERS_2.RelStr.{u}) (B : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => ∃ u, u ∈ B ∧ x = YELLOW_0.inf u L)

/-- The sets way above the infima of members of a family. -/
noncomputable def infWayAboveFamily (L : ORDERS_2.RelStr.{u}) (B : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun U => ∃ u, u ∈ B ∧ U = WAYBEL_3.wayabove L (YELLOW_0.inf u L))

private theorem wayabove_sub (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    WAYBEL_3.wayabove L x ⊆ L.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

private theorem scott_inf_basis {T : WAYBEL_9.TopRelStr.{u}} {b : TarskiSet.{u}}
    (h : isContinuousScottLattice T) (hb : CANTOR_1.isBasis T.toTopStruct b) :
    CANTOR_1.isBasis T.toTopStruct (infWayAboveFamily T.toRelStr b) := by
  obtain ⟨hLat, hc, hcont, hSc⟩ := h
  let L := T.toRelStr
  have hP : ORDERS_2.isPoset L := hLat.2.2
  have hT : PRE_TOPC.isTopSpace T.toTopStruct := WAYBEL29.reg_Scott_TopAugmentation_correct rfl hSc
  have hinf := fun X => (YELLOW_0.th17 hc hP.2.2 X).2
  let b1 := AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun U => ∃ x, x ∈ T.carrier ∧ U = WAYBEL_3.wayabove T.toRelStr x)
  have hb1 : CANTOR_1.isBasis T.toTopStruct b1 := WAYBEL11.th45 hLat hc hcont hSc
  apply YELLOW_9.th32
  · intro U hU
    obtain ⟨u, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    exact WAYBEL11.th36 hLat hc hcont hSc (YELLOW_0.def10 (hinf u)).1
  · intro A hA a ha
    have hAs : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family A hA)
    obtain ⟨C, hC, haC, hCA⟩ := (YELLOW_9.th31 hT hb1 hAs).mp hA a ha
    have hCo : PRE_TOPC.isOpen T.toTopStruct C := hb1.2.1 C hC
    have hCs : C ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hb1.1 C hC)
    obtain ⟨D, hD, haD, hDC⟩ := (YELLOW_9.th31 hT hb hCs).mp hCo a haC
    have hDo : PRE_TOPC.isOpen T.toTopStruct D := hb.2.1 D hD
    have hDs : D ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hb.1 D hD)
    obtain ⟨E, hE, haE, hED⟩ := (YELLOW_9.th31 hT hb1 hDs).mp hDo a haD
    obtain ⟨z, hz, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hE).2
    obtain ⟨x, hx, hCx⟩ := ((AXIOMS.sep_iff _ _ _).mp hC).2
    obtain ⟨haL, hza⟩ := (AXIOMS.sep_iff _ _ _).mp haE
    obtain ⟨y, hy, hzy, hya⟩ := WAYBEL_4.th52 hLat hc hcont hz haL hza
    let i := YELLOW_0.inf D L
    have hi := YELLOW_0.def10 (hinf D)
    have hyD : y ∈ D := hED y ((WAYBEL_3.th8 hy).mpr hzy)
    have hiy : ORDERS_2.le L i y := hi.2.1 y hy hyD
    have hia : WAYBEL_3.isWayBelow L i a :=
      WAYBEL_3.th2 hP.2.1 hi.1 hy haL haL hiy hya (hP.1 a haL)
    refine ⟨WAYBEL_3.wayabove L i, ?_, (WAYBEL_3.th8 haL).mpr hia, ?_⟩
    · exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.def1 _ _).mpr (wayabove_sub L i), D, hD, rfl⟩
    · have hCup : C ⊆ WAYBEL_0.uparrowPt L x := by
        rw [hCx]
        exact (WAYBEL_3.th11 hP.1 hP.2.2 hx).2
      have hxi : ORDERS_2.le L x i := by
        have hle := YELLOW_0.th35 (fun d hd => hCup d (hDC d hd)) (hinf D)
          (hinf (WAYBEL_0.uparrowPt L x))
        rw [(WAYBEL_0.th39 hP hx).2] at hle
        exact hle
      intro d hd
      apply hCA d
      rw [hCx]
      exact (WAYBEL_3.th12 hP.1 hP.2.1 hx hi.1 hxi).2 d hd

theorem th22 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}} {b : TarskiSet.{u}}
    (hT : YELLOW_9.isTopAugmentation L1 T) (h : isContinuousScottLattice T)
    (hb : CANTOR_1.isBasis T.toTopStruct b) :
    CANTOR_1.isBasis T.toTopStruct (infWayAboveFamily L1 b) := by
  have he : T.toRelStr = L1 := hT
  subst L1
  exact scott_inf_basis h hb

private theorem scott_T0 {T : WAYBEL_9.TopRelStr.{u}}
    (hn : T.carrier ≠ (∅ : TarskiSet.{u})) (h : isContinuousScottLattice T) :
    T_0TOPSP.isT0TopSpace T.toTopStruct := by
  have hT : PRE_TOPC.isTopSpace T.toTopStruct :=
    WAYBEL29.reg_Scott_TopAugmentation_correct rfl h.2.2.2
  have hP : ORDERS_2.isPoset T.toRelStr := h.1.2.2
  refine ⟨hn, hT, ?_⟩
  intro x y hx hy hall
  have hne : ¬ XBOOLE_0.isEmpty T.carrier := by
    intro h0
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hn
    exact h0 ⟨z, hz⟩
  have hxT : x ∈ T.carrier := SUBSET_1.isElement_mem hne hx
  have hyT : y ∈ T.carrier := SUBSET_1.isElement_mem hne hy
  have hsep : ∀ u v, u ∈ T.carrier → v ∈ T.carrier →
      (∀ G, G ⊆ T.carrier → PRE_TOPC.isOpen T.toTopStruct G → (u ∈ G ↔ v ∈ G)) →
      ORDERS_2.le T.toRelStr u v := by
    intro u v hu hv huv
    have hlower : LATTICE3.isSetLEThan T.toRelStr (WAYBEL_3.waybelow T.toRelStr u) v := by
      intro w hw hwu
      have huw : u ∈ WAYBEL_3.wayabove T.toRelStr w :=
        (WAYBEL_3.th8 hu).mpr ((AXIOMS.sep_iff _ _ _).mp hwu).2
      have hopen := WAYBEL11.th36 h.1 h.2.1 h.2.2.1 h.2.2.2 hw
      have hvw := (huv _ (wayabove_sub _ _) hopen).mp huw
      exact WAYBEL_3.th1 hP.1 hP.2.2 hv ((AXIOMS.sep_iff _ _ _).mp hvw).2
    have hex := (YELLOW_0.th17 h.2.1 hP.2.2 (WAYBEL_3.waybelow T.toRelStr u)).1
    have hle := (YELLOW_0.def9 hex).2.2.1 v hv hlower
    have hwu := (WAYBEL14.th9 h.2.1 hP.1 hP.2.2 hu).1
    -- Recover u as the supremum of the elements way below it.
    exact hP.2.1 u _ v hu (YELLOW_0.def9 hex).1 hv
      (by
        have happrox : u = YELLOW_0.sup (WAYBEL_3.waybelow T.toRelStr u) T.toRelStr :=
          h.2.2.1.2.2 u hu
        rw [← happrox]
        exact hP.1 u hu) hle
  exact hP.2.2 x y hxT hyT (hsep x y hxT hyT hall)
    (hsep y x hyT hxT (fun G hG hGo => (hall G hG hGo).symm))

private theorem card_image_le {X Y : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (h : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ y = F x) :
    CARD_1.card Y ⊆ CARD_1.card X := by
  obtain ⟨f, hf, hd, hv⟩ := FUNCT_1.sch_Lambda X F
  apply (CARD_1.th12 _ _).mpr
  refine ⟨f, hf, hd, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h y hy
  exact (FUNCT_1.def3 hf.2).mpr ⟨x, hd.symm ▸ hx, (hv x hx).symm⟩

private theorem finite_image_function {X Y : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (hX : FINSET_1.isFinite X) (h : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ y = F x) :
    FINSET_1.isFinite Y := by
  obtain ⟨f, hf, hd, hv⟩ := FUNCT_1.sch_Lambda X F
  apply FINSET_1.subset_isFinite (B := RELAT_1.rng f) ?_ (FINSET_1.th8 hf (hd.symm ▸ hX))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h y hy
  exact (FUNCT_1.def3 hf.2).mpr ⟨x, hd.symm ▸ hx, (hv x hx).symm⟩

theorem th23 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}} {B1 : TarskiSet.{u}}
    (hT : YELLOW_9.isTopAugmentation L1 T) (h : isContinuousScottLattice T)
    (hb : CANTOR_1.isBasis T.toTopStruct B1) (hinf : ¬ FINSET_1.isFinite B1) :
    ¬ FINSET_1.isFinite (infFamily L1 B1) := by
  intro hfin
  have hb2 := th22 hT h hb
  have hfin2 : FINSET_1.isFinite (infWayAboveFamily L1 B1) := by
    apply finite_image_function (WAYBEL_3.wayabove L1) hfin
    intro U hU
    obtain ⟨u, hu, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
    have he : T.toRelStr = L1 := hT
    refine ⟨YELLOW_0.inf u L1, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, u, hu, rfl⟩, rfl⟩
    rw [← he]
    exact (YELLOW_0.def10 (YELLOW_0.th17 h.2.1 h.1.2.2.2.2 u).2).1
  have hTfin : FINSET_1.isFinite T.carrier := by
    apply Classical.byContradiction
    intro hTi
    have hn : T.carrier ≠ (∅ : TarskiSet.{u}) := by
      intro he
      apply hTi
      rw [he]
      exact FINSET_1.empty_isFinite
    exact YELLOW15.th30 (scott_T0 hn h) hTi hb2 hfin2
  apply hinf
  exact FINSET_1.subset_isFinite hb.1 (FINSET_1.bool_isFinite hTfin)

private theorem finsups_closed {L : ORDERS_2.RelStr.{u}} {B : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL23.isWithBottom L (WAYBEL_0.finsups L B) ∧
      WAYBEL23.isJoinClosed L (WAYBEL_0.finsups L B) := by
  have hP : ORDERS_2.isPoset L := hL.2.2
  constructor
  · exact WAYBEL_0.mem_finsups_iff.mpr ⟨∅, FINSET_1.empty_isFinite,
      (fun z hz => False.elim (not_mem_empty z hz)), (YELLOW_0.th42 hlb hP.2.2).1, rfl⟩
  · intro x y hx hy _
    change YELLOW_0.sup (TARSKI.upair x y) L ∈ WAYBEL_0.finsups L B
    obtain ⟨X, hXf, hXB, hXe, hxe⟩ := WAYBEL_0.mem_finsups_iff.mp hx
    obtain ⟨Y, hYf, hYB, hYe, hye⟩ := WAYBEL_0.mem_finsups_iff.mp hy
    have hu := YELLOW_2.th3 hP.2.2 hP.2.1 hL.2.1 hXe hYe
    refine WAYBEL_0.mem_finsups_iff.mpr
      ⟨X ∪ Y, FINSET_1.union_isFinite hXf hYf, ?_, hu.1, ?_⟩
    · intro z hz
      exact ((XBOOLE_0.def3 _ _ _).mp hz).elim (hXB z) (hYB z)
    · rw [YELLOW_0.th41 hP.2.2 hL.2.1 (WAYBEL_0.finsups_sub L B x hx)
        (WAYBEL_0.finsups_sub L B y hy), hu.2, hxe, hye]

private theorem scott_weight_lower {T : WAYBEL_9.TopRelStr.{u}}
    (h : isContinuousScottLattice T) (hlb : YELLOW_0.isLowerBounded T.toRelStr) :
    CLweight T.toRelStr ⊆ WAYBEL23.weight T.toTopStruct := by
  let L := T.toRelStr
  have hL : WAYBEL_0.isLATTICE L := h.1
  have hc := h.2.1
  have hP : ORDERS_2.isPoset L := hL.2.2
  have hT : PRE_TOPC.isTopSpace T.toTopStruct :=
    WAYBEL29.reg_Scott_TopAugmentation_correct rfl h.2.2.2
  have hinf := fun X => (YELLOW_0.th17 hc hP.2.2 X).2
  obtain ⟨B1, hB1, hcard⟩ := WAYBEL23.exists_basis_card_eq_weight T.toTopStruct
  let B0 := infFamily L B1
  let B2 := WAYBEL_0.finsups L B0
  have hB0 : B0 ⊆ L.carrier := fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hmemB0 : ∀ u, u ∈ B1 → YELLOW_0.inf u L ∈ B0 :=
    fun u hu => (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 (hinf u)).1, u, hu, rfl⟩
  have h02 : B0 ⊆ B2 := (WAYBEL_0.th50 hP.1 hP.2.2 hB0).1
  have hcard0 : CARD_1.card B0 ⊆ CARD_1.card B1 :=
    card_image_le (fun u => YELLOW_0.inf u L)
      (fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).2)
  obtain ⟨hbot, hjc⟩ := finsups_closed (B := B0) hL hlb
  have hB2 : WAYBEL23.isCLBasis L B2 := by
    apply (WAYBEL23.th47 hL hlb h.2.2.1 (WAYBEL_0.finsups_sub L B0) hjc hbot).mpr
    intro x y hx hy hxy
    have hopen := WAYBEL11.th36 hL hc h.2.2.1 h.2.2.2 hx
    obtain ⟨u, hu, hyu, hux⟩ :=
      (YELLOW_9.th31 hT hB1 (wayabove_sub L x)).mp hopen y ((WAYBEL_3.th8 hy).mpr hxy)
    have hus : u ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hB1.1 u hu)
    have hiL := (YELLOW_0.def10 (hinf u)).1
    refine ⟨YELLOW_0.inf u L, hiL, h02 _ (hmemB0 u hu), ?_, ?_⟩
    · have hsub : u ⊆ WAYBEL_0.uparrowPt L x :=
        fun z hz => (WAYBEL_3.th11 hP.1 hP.2.2 hx).2 z (hux z hz)
      have hle := YELLOW_0.th35 hsub (hinf u) (hinf (WAYBEL_0.uparrowPt L x))
      rwa [(WAYBEL_0.th39 hP hx).2] at hle
    · exact WAYBEL14.th26 hP hc h.2.2.2 hus (hB1.2.1 u hu) hyu
  have hC := th1 hbot hB2
  have h20 : CARD_1.card B2 ⊆ CARD_1.card B0 := by
    by_cases hfin : FINSET_1.isFinite L.carrier
    · have hLB0 : L.carrier ⊆ B0 := by
        intro z hz
        have hup : WAYBEL_0.uparrowPt L z ⊆ T.carrier := WAYBEL_0.uparrow_sub _ _
        have hopen : PRE_TOPC.isOpen T.toTopStruct (WAYBEL_0.uparrowPt L z) := by
          apply (h.2.2.2 _ hup).mpr
          constructor
          · intro D hD hDn hDd hsup hm
            have hcomp := finite_compact hP hfin hz
            have hzsup : ORDERS_2.le L z (YELLOW_0.sup D L) := by
              have hs := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1).1
              exact (WAYBEL_0.th18 hz hs).mp hsup
            obtain ⟨d, hdL, hdD, hzd⟩ := hcomp D hD hDn hDd hzsup
            have hdU : d ∈ WAYBEL_0.uparrowPt L z := (WAYBEL_0.th18 hz hdL).mpr hzd
            have hdi : d ∈ D ∩ WAYBEL_0.uparrowPt L z := (XBOOLE_0.def4 _ _ _).mpr ⟨hdD, hdU⟩
            change D ∩ WAYBEL_0.uparrowPt L z = (∅ : TarskiSet.{u}) at hm
            exact not_mem_empty d (hm ▸ hdi)
          · intro a b _ hb ha hab
            have haL := hup a ha
            exact (WAYBEL_0.th18 hz hb).mpr
              (hP.2.1 z a b hz haL hb ((WAYBEL_0.th18 hz haL).mp ha) hab)
        have hzu : z ∈ WAYBEL_0.uparrowPt L z := (WAYBEL_0.th18 hz hz).mpr (hP.1 z hz)
        obtain ⟨A, hA, hzA, hAu⟩ := (YELLOW_9.th31 hT hB1 hup).mp hopen z hzu
        have hle1 := YELLOW_0.th35 hAu (hinf A) (hinf (WAYBEL_0.uparrowPt L z))
        rw [(WAYBEL_0.th39 hP hz).2] at hle1
        have hle2 := (YELLOW_2.th22 hc hP.2.2 hz hzA).2
        have heq := hP.2.2 z _ hz (YELLOW_0.def10 (hinf A)).1 hle1 hle2
        rw [heq]
        exact hmemB0 A hA
      exact CARD_1.th11 (fun z hz => hLB0 z (WAYBEL_0.finsups_sub L B0 z hz))
    · have hTn : T.carrier ≠ (∅ : TarskiSet.{u}) := by
        intro he
        apply hfin
        change FINSET_1.isFinite T.carrier
        rw [he]
        exact FINSET_1.empty_isFinite
      have hB1inf := YELLOW15.th30 (scott_T0 hTn h) hfin hB1
      have hB0inf := th23 (L1 := L) rfl h hB1 hB1inf
      have he := YELLOW15.th27 hP hL.2.1 hlb hB0 hB0inf
      change CARD_1.card (WAYBEL_0.finsups L B0) ⊆ CARD_1.card B0
      rw [← he]
  intro z hz
  rw [← hcard]
  exact hcard0 z (h20 z (hC z hz))

theorem lm3 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hT : YELLOW_9.isTopAugmentation L1 T) (h : isContinuousScottLattice T)
    (hlb : YELLOW_0.isLowerBounded L1) :
    CLweight L1 ⊆ WAYBEL23.weight T.toTopStruct := by
  have he : T.toRelStr = L1 := hT
  subst L1
  exact scott_weight_lower h hlb

/-- A continuous lower-bounded lattice for which the Scott and Lawson topologies exist. -/
def isWeightedContinuousLattice (L : ORDERS_2.RelStr.{u}) : Prop :=
  CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier) ∧
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isLATTICE L ∧
  LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L ∧ YELLOW_0.isLowerBounded L ∧
  ∃ N : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L N ∧
    WAYBEL30.isMeetContinuousLawsonPair N (WAYBEL26.scottAug L)

private theorem scott_conditions {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hL : isWeightedContinuousLattice L) (hS : YELLOW_9.isTopAugmentation L S)
    (hs : WAYBEL11.isScott S) : isContinuousScottLattice S := by
  have he : S.toRelStr = L := hS
  unfold isContinuousScottLattice
  rw [he]
  exact ⟨hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hs⟩

private theorem lawson_conditions {L : ORDERS_2.RelStr.{u}} {N : WAYBEL_9.TopRelStr.{u}}
    (hL : isWeightedContinuousLattice L) (hN : YELLOW_9.isTopAugmentation L N)
    (hp : WAYBEL30.isMeetContinuousLawsonPair N (WAYBEL26.scottAug L)) :
    isContinuousLawsonLattice N := by
  have he : N.toRelStr = L := hN
  obtain ⟨hEx, hn, hT, hc, _, hLaw, _, _⟩ := hp
  refine ⟨hEx, hn, hT, hc, ?_, ?_, hLaw⟩
  · rw [he]; exact hL.2.2.2.2.1
  · rw [he]; exact hL.2.2.2.2.2.1

theorem th24 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hL : isWeightedContinuousLattice L1) (hT : YELLOW_9.isTopAugmentation L1 T)
    (hS : WAYBEL11.isScott T) :
    CLweight L1 = WAYBEL23.weight T.toTopStruct := by
  obtain ⟨N, hN, hp⟩ := hL.2.2.2.2.2.2
  have hTS : T = WAYBEL26.scottAug L1 := (WAYBEL29.def1 L1).2.2 T hT hS
  have hpT : WAYBEL30.isMeetContinuousLawsonPair N T := hTS.symm ▸ hp
  have h1 := lm1 hT hN hpT
  have h2 := lm2 hN (lawson_conditions hL hN hp)
  have h3 := lm3 hT (scott_conditions hL hT hS) hL.2.2.2.2.2.1
  apply TARSKI.th1
  intro z
  exact ⟨h3 z, fun hz => h2 z (h1 z hz)⟩

theorem th25 {L1 : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hL : isWeightedContinuousLattice L1) (hT : YELLOW_9.isTopAugmentation L1 T)
    (hp : WAYBEL30.isMeetContinuousLawsonPair T (WAYBEL26.scottAug L1)) :
    CLweight L1 = WAYBEL23.weight T.toTopStruct := by
  let S := WAYBEL26.scottAug L1
  have hS : YELLOW_9.isTopAugmentation L1 S := rfl
  have h24 := th24 hL hS (WAYBEL26.scottAug_isScott L1)
  have h1 := lm1 hS hT hp
  have h2 := lm2 hT (lawson_conditions hL hT hp)
  rw [h24]
  apply TARSKI.th1
  intro z
  refine ⟨h1 z, ?_⟩
  intro hz
  rw [← h24]
  exact h2 z hz

theorem th26 {L1 L2 : ORDERS_2.RelStr.{u}}
    (h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hiso : WAYBEL_1.areIsomorphic L1 L2) :
    CARD_1.card L1.carrier = CARD_1.card L2.carrier := by
  obtain ⟨f, hf, hi⟩ := hiso
  obtain ⟨hinj, hrng, _⟩ := (WAYBEL_0.th66 h1 h2 hf).mp hi
  exact (CARD_1.th5 _ _).mp
    ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf.1.1, hinj, hf.2.1 h2, hrng⟩)

theorem th27 {L1 : ORDERS_2.RelStr.{u}} {B1 : TarskiSet.{u}}
    (hL : WAYBEL_0.isSupSemilattice L1) (hlb : YELLOW_0.isLowerBounded L1)
    (hbot : WAYBEL23.isWithBottom L1 B1) (hB : WAYBEL23.isCLBasis L1 B1)
    (hcard : CARD_1.card B1 = CLweight L1) :
    CLweight L1 = CLweight (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L1 B1))) := by
  let S := YELLOW_0.subrelstr L1 B1
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  have hBn : B1 ≠ (∅ : TarskiSet.{u}) := mem_ne hbot
  have hSP : ORDERS_2.isPoset S := sub_poset hB.1 hL.2
  have hSS : LATTICE3.withSuprema S :=
    WAYBEL23.reg_subrelstr_withSuprema hL.2.2.1 hL.2.2.2 hL.1 hB.1 hBn hB.2.1
  have hSlb : YELLOW_0.isLowerBounded S := WAYBEL23.th42 hlb hL.2.2.2 hB.1 hbot
  have hIC : LATTICE3.isCompletePoset I := YELLOW_2.th48 hBn hSlb ⟨hSS, hSP⟩
  have hIn : I.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha, _⟩ := hIC (∅ : TarskiSet.{u})
    exact mem_ne ha
  have hIL : WAYBEL_0.isLATTICE I :=
    WAYBEL26.complete_isLATTICE hIn (YELLOW_1.InclPoset_poset _) hIC
  have halg := reg_Ids_subrelstr_algebraic hL hlb hB hbot
  have hiso := WAYBEL23.th69 hL.2 hL.1 hlb hB.1 hB.2.1 hbot
  have hIlb : YELLOW_0.isLowerBounded I := WAYBEL_5.complete_lowerBounded hIC
  have hCn : (WAYBEL_8.CompactSublatt I).carrier ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((WAYBEL23.th71 hIL hIlb (WAYBEL_8.algebraic_isContinuous hIL halg)).mp halg).1.1
  have hc := th26 hCn hBn hiso
  change CLweight L1 = CLweight I
  rw [th3 hIL hIlb halg, hc]
  exact hcard.symm

/-- Auxiliary condition: the Scott topology is defined within a Tarski class. -/
def isScottWeightLattice (L : ORDERS_2.RelStr.{u}) : Prop :=
  CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier) ∧
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isLATTICE L ∧
  LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L

private theorem scott_topology_eq {L : ORDERS_2.RelStr.{u}} (h : isScottWeightLattice L) :
    (WAYBEL26.scottAug L).topology = WAYBEL11.sigma L :=
  (WAYBEL14.th23 (L := WAYBEL26.scottAug L) h.1 h.2.1 h.2.2.1.2.2 h.2.2.2.1
    (WAYBEL26.scottAug_isScott L)).symm

private theorem sigma_lattice {L : ORDERS_2.RelStr.{u}} (h : isScottWeightLattice L) :
    WAYBEL_0.isLATTICE (YELLOW_1.InclPoset (WAYBEL11.sigma L)) ∧
      YELLOW_0.isLowerBounded (YELLOW_1.InclPoset (WAYBEL11.sigma L)) := by
  let S := WAYBEL26.scottAug L
  have hc := (WAYBEL30.reg_Scott_sigma_complete (S := S) h.2.1).1
  have htop : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := L)
  have hm : L.carrier ∈ WAYBEL11.sigma L := by
    rw [← scott_topology_eq h]
    exact htop.1
  exact ⟨WAYBEL26.complete_isLATTICE (mem_ne hm) (YELLOW_1.InclPoset_poset _) hc,
    WAYBEL_5.complete_lowerBounded hc⟩

/-- Cluster registration: the Scott-open sets of a continuous lattice form a continuous
sup-semilattice. -/
theorem reg_sigma_withSuprema_continuous {L1 : ORDERS_2.RelStr.{u}}
    (h : isScottWeightLattice L1) :
    LATTICE3.withSuprema (YELLOW_1.InclPoset (WAYBEL11.sigma L1)) ∧
      WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L1)) := by
  refine ⟨(sigma_lattice h).1.2.1, ?_⟩
  exact WAYBEL14.th36 (L := WAYBEL26.scottAug L1) h.1 h.2.1
    (WAYBEL11.th16 (T := L1)) h.2.2.1 h.2.2.2.1
    (WAYBEL26.scottAug_isScott L1) h.2.2.2.2

private theorem weighted_scott {L : ORDERS_2.RelStr.{u}}
    (h : isWeightedContinuousLattice L) : isScottWeightLattice L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem th28 {L1 : ORDERS_2.RelStr.{u}} (h : isWeightedContinuousLattice L1) :
    CLweight L1 ⊆ CLweight (YELLOW_1.InclPoset (WAYBEL11.sigma L1)) := by
  let S := WAYBEL26.scottAug L1
  have hs := weighted_scott h
  have he := scott_topology_eq hs
  have h24 := th24 h (T := S) rfl (WAYBEL26.scottAug_isScott L1)
  have hT0 : T_0TOPSP.isT0TopSpace S.toTopStruct :=
    scott_T0 h.2.1 (scott_conditions h rfl (WAYBEL26.scottAug_isScott L1))
  by_cases hfin : FINSET_1.isFinite L1.carrier
  · have hSf : FINSET_1.isFinite S.carrier := hfin
    have hsig := sigma_lattice hs
    have hcont := (reg_sigma_withSuprema_continuous hs).2
    have h9 := th9 (T := S.toTopStruct) hcont hsig.2 hsig.1
      (congrArg YELLOW_1.InclPoset he) hSf
    rw [h24, th8 hT0 hSf, h9]
    exact th7 hT0 (congrArg YELLOW_1.InclPoset he)
  · have hsig := sigma_lattice hs
    have h6 := th6 (T := S.toTopStruct) hT0
      (WAYBEL11.th16 (T := L1)) h.2.1
      (by rw [he]; exact hsig.1) (by rw [he]; exact hsig.2)
      (by rw [he]; exact (reg_sigma_withSuprema_continuous hs).2) hfin
    rw [he] at h6
    rw [h24, h6]

theorem th29 {L1 : ORDERS_2.RelStr.{u}} (h : isWeightedContinuousLattice L1)
    (hinf : ¬ FINSET_1.isFinite L1.carrier) :
    CLweight L1 = CLweight (YELLOW_1.InclPoset (WAYBEL11.sigma L1)) := by
  let S := WAYBEL26.scottAug L1
  have hs := weighted_scott h
  have he := scott_topology_eq hs
  have h24 := th24 h (T := S) rfl (WAYBEL26.scottAug_isScott L1)
  have hT0 : T_0TOPSP.isT0TopSpace S.toTopStruct :=
    scott_T0 h.2.1 (scott_conditions h rfl (WAYBEL26.scottAug_isScott L1))
  have hsig := sigma_lattice hs
  have h6 := th6 (T := S.toTopStruct) hT0
    (WAYBEL11.th16 (T := L1)) h.2.1
    (by rw [he]; exact hsig.1) (by rw [he]; exact hsig.2)
    (by rw [he]; exact (reg_sigma_withSuprema_continuous hs).2) hinf
  rw [he] at h6
  exact h24.trans h6

end WAYBEL31
