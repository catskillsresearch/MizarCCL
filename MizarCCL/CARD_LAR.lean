module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.CARD_4
public import MizarCCL.CARD_5
public import MizarCCL.CARD_FIL
public import MizarCCL.CLASSES1
public import MizarCCL.CLASSES2

@[expose] public section

namespace CARD_LAR

open TARSKI Classical

/-! # CARD_LAR: Mahlo and inaccessible cardinals
    Formalization of Mizar MML article `CARD_LAR` (Josef Urban, 2000). -/

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem not_mem_empty (x : TarskiSet.{u}) (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private noncomputable def pfst (p : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ a b, p = TARSKI.pair a b then Classical.choose h else ∅

private noncomputable def psnd (p : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ a b, p = TARSKI.pair a b then Classical.choose (Classical.choose_spec h) else ∅

private theorem pair_inj {a b c d : TarskiSet.{u}}
    (h : TARSKI.pair a b = TARSKI.pair c d) : a = c ∧ b = d := by
  have h1 : TARSKI.singleton a ∈ TARSKI.pair c d := h ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hac : a = c := by
    rcases (TARSKI.def2 _ _ _).mp h1 with hsc | hsc
    · have hc_in : c ∈ TARSKI.singleton a := hsc ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      exact ((TARSKI.singleton_iff a c).mp hc_in).symm
    · have ha_in : a ∈ TARSKI.singleton c := hsc ▸ (TARSKI.singleton_iff a a).mpr rfl
      exact (TARSKI.singleton_iff c a).mp ha_in
  subst hac
  refine ⟨rfl, ?_⟩
  have h2 : TARSKI.upair a b ∈ TARSKI.pair a d := h ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rcases (TARSKI.def2 _ _ _).mp h2 with hub | hub
  · have hb_in : b ∈ TARSKI.upair a d := hub ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    rcases (TARSKI.def2 _ _ _).mp hb_in with rfl | hbd
    · have hd_in : d ∈ TARSKI.upair b b := hub.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
      rcases (TARSKI.def2 _ _ _).mp hd_in with hdb | hdb <;> exact hdb.symm
    · exact hbd
  · have hb_in : b ∈ TARSKI.singleton a := hub ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have hba : b = a := (TARSKI.singleton_iff a b).mp hb_in
    subst hba
    have h3 : TARSKI.upair b d ∈ TARSKI.pair b b := h.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    rcases (TARSKI.def2 _ _ _).mp h3 with hub' | hub'
    · have hd_in : d ∈ TARSKI.upair b b := hub' ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
      rcases (TARSKI.def2 _ _ _).mp hd_in with hdb | hdb <;> exact hdb.symm
    · have hd_in : d ∈ TARSKI.singleton b := hub' ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
      exact ((TARSKI.singleton_iff b d).mp hd_in).symm

private theorem pfst_pair (a b : TarskiSet.{u}) : pfst (TARSKI.pair a b) = a := by
  have h : ∃ a' b', TARSKI.pair a b = TARSKI.pair a' b' := ⟨a, b, rfl⟩
  unfold pfst; rw [dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact (pair_inj hs.symm).1

private theorem psnd_pair (a b : TarskiSet.{u}) : psnd (TARSKI.pair a b) = b := by
  have h : ∃ a' b', TARSKI.pair a b = TARSKI.pair a' b' := ⟨a, b, rfl⟩
  unfold psnd; rw [dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact (pair_inj hs.symm).2

private theorem omega_isOrd : ORDINAL1.isOrdinal (ORDINAL1.omega : TarskiSet.{u}) :=
  CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal

private theorem omega_zero : (∅ : TarskiSet.{u}) ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem omega_succ {n : TarskiSet.{u}} (hn : n ∈ (ORDINAL1.omega : TarskiSet.{u})) :
    ORDINAL1.succ n ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
  (ORDINAL1.th28 omega_isOrd).mp ORDINAL1.def11.2.2.1 n hn

private theorem omega_inf : ¬ FINSET_1.isFinite (ORDINAL1.omega : TarskiSet.{u}) :=
  CARD_5.th3 ORDINAL1.empty_isOrdinal |> fun h => CARD_1.th46 ▸ h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h <| TARSKI.th1 fun x =>
    ⟨fun hx => absurd ⟨x, hx⟩ hall, fun hx => False.elim (not_mem_empty x hx)⟩

private theorem zero_mem_of_ne_empty {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) ∈ A := by
  rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal hA with h | h | h
  · exact h
  · exact False.elim (hne h.symm)
  · exact False.elim (not_mem_empty A h)

private theorem natural_succ_of_ne_empty {m : TarskiSet.{u}}
    (hmω : m ∈ (ORDINAL1.omega : TarskiSet.{u})) (hne : m ≠ (∅ : TarskiSet.{u})) :
    ∃ p, ORDINAL1.isOrdinal p ∧ m = ORDINAL1.succ p := by
  have hmO := ORDINAL1.th13 omega_isOrd hmω
  have hnotlim : ¬ ORDINAL1.isLimitOrdinal m := by
    intro hlim
    have hωm : (ORDINAL1.omega : TarskiSet.{u}) ⊆ m := by
      intro n hn
      refine ORDINAL1.sch_TransfiniteInd (P := fun k => k ∈ (ORDINAL1.omega : TarskiSet.{u}) → k ∈ m) ?_
        n (ORDINAL1.th13 omega_isOrd hn) hn
      intro k hk hIH hkω
      rcases Classical.em (k = ∅) with rfl | hk0
      · exact zero_mem_of_ne_empty hmO hne
      · -- k ∈ omega and k ≠ 0: if k were limit, omega ⊆ k, impossible since k ∈ omega
        -- Wait: simpler! Use ORDINAL1.def11 minimality of omega directly!
        have hnotlimk : ¬ ORDINAL1.isLimitOrdinal k := by
          intro hlimk
          have hωk : ORDINAL1.omega ⊆ k := ORDINAL1.def11.2.2.2 k hk (zero_mem_of_ne_empty hk hk0) hlimk
          exact ORDINAL1.th5 hkω hωk
        obtain ⟨p, hp, rfl⟩ := (ORDINAL1.th29 hk).mp hnotlimk
        have hpω : p ∈ (ORDINAL1.omega : TarskiSet.{u}) := omega_isOrd.1 _ hkω _ (ORDINAL1.th6 p)
        exact (ORDINAL1.th28 hmO).mp hlim p (hIH p (ORDINAL1.th6 p) hpω)
    exact ORDINAL1.th5 hmω hωm
  exact (ORDINAL1.th29 hmO).mp hnotlim

private theorem ord_not_sub_iff_mem {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    ¬ A ⊆ B ↔ B ∈ A := by
  constructor
  · intro h
    rcases ORDINAL1.th14 hA hB with h1 | h1 | h1
    · exact False.elim (h (hB.1 A h1))
    · exact False.elim (h (h1 ▸ fun _ hx => hx))
    · exact h1
  · intro h hsub
    exact ORDINAL1.th5 h hsub

private theorem ord_sub_iff {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ⊆ B ↔ A ∈ B ∨ A = B := by
  constructor
  · intro hsub
    rcases ORDINAL1.th14 hA hB with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (ORDINAL1.th5 h hsub)
  · rintro (h | rfl)
    · exact hB.1 A h
    · exact fun _ hx => hx

private theorem mem_ord_isOrdinal {A x : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hx : x ∈ A) : ORDINAL1.isOrdinal x :=
  ORDINAL1.th13 hA hx

private theorem succ_mem_limit {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hlim : ORDINAL1.isLimitOrdinal A)
    (hB : B ∈ A) : ORDINAL1.succ B ∈ A :=
  (ORDINAL1.th28 hA).mp hlim B hB

private theorem omega_sub_infinite_ord {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hinf : ¬ FINSET_1.isFinite A) :
    (ORDINAL1.omega : TarskiSet.{u}) ⊆ A := by
  refine Classical.byContradiction fun hns => ?_
  have hAω : A ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
    (ord_not_sub_iff_mem omega_isOrd hA).mp hns
  have hAfin : FINSET_1.isFinite A := by
    refine ORDINAL1.sch_TransfiniteInd (P := fun m => m ∈ (ORDINAL1.omega : TarskiSet.{u}) → FINSET_1.isFinite m) ?_
      A hA hAω
    intro m _ hIH hmω
    by_cases h0 : m = ∅
    · subst h0; exact FINSET_1.empty_isFinite
    · obtain ⟨p, _, rfl⟩ := natural_succ_of_ne_empty hmω h0
      have hpω := omega_isOrd.1 _ hmω _ (ORDINAL1.th6 p)
      change FINSET_1.isFinite (p ∪ TARSKI.singleton p)
      exact FINSET_1.union_isFinite (hIH p (ORDINAL1.th6 p) hpω) (FINSET_1.singleton_isFinite p)
  exact hinf hAfin

private theorem card_rng_sub_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
  (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩

private theorem card_product_eq (X Y : TarskiSet.{u}) :
    CARD_1.card (ZFMISC_1.product X Y) = CARD_2.cardMul (CARD_1.card X) (CARD_1.card Y) :=
  (CARD_2.th7 X Y).2.2.2

private theorem card_image_sub {X : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ Y, (∀ y, y ∈ Y ↔ ∃ x, x ∈ X ∧ y = F x) ∧ CARD_1.card Y ⊆ CARD_1.card X := by
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda X F
  refine ⟨RELAT_1.rng f, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hf.2).mp hy
      exact ⟨x, hdom ▸ hx, hyx.trans (happ x (hdom ▸ hx))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← happ x hx]
      exact (FUNCT_1.def3 hf.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩
  · have h1 := card_rng_sub_dom hf
    rwa [hdom] at h1

private theorem succ_inj_ord {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (_hB : ORDINAL1.isOrdinal B)
    (heq : ORDINAL1.succ A = ORDINAL1.succ B) : A = B := by
  have h1 : A ∈ ORDINAL1.succ B := heq ▸ ORDINAL1.th6 A
  have h2 : B ∈ ORDINAL1.succ A := heq.symm ▸ ORDINAL1.th6 B
  rcases (ORDINAL1.th8 A B).mp h1 with h1' | h1'
  · rcases (ORDINAL1.th8 B A).mp h2 with h2' | h2'
    · exact False.elim (ORDINAL1.th5 h1' (hA.1 B h2'))
    · exact h2'.symm
  · exact h1'

/-- ω-iteration of a step function starting from `a`. -/
private theorem iterOmega (a : TarskiSet.{u}) (step : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = ORDINAL1.omega ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = a ∧
      ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) →
        FUNCT_1.apply f (ORDINAL1.succ n) = step (FUNCT_1.apply f n) := by
  have hpref : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) →
      ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = ORDINAL1.succ n ∧
        FUNCT_1.apply g (∅ : TarskiSet.{u}) = a ∧
        ∀ k, k ∈ n → FUNCT_1.apply g (ORDINAL1.succ k) = step (FUNCT_1.apply g k) := by
    intro n hn
    refine ORDINAL1.sch_TransfiniteInd
      (P := fun m => m ∈ (ORDINAL1.omega : TarskiSet.{u}) →
        ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = ORDINAL1.succ m ∧
          FUNCT_1.apply g (∅ : TarskiSet.{u}) = a ∧
          ∀ k, k ∈ m → FUNCT_1.apply g (ORDINAL1.succ k) = step (FUNCT_1.apply g k))
      ?_ n (mem_ord_isOrdinal omega_isOrd hn) hn
    intro m hm hIH hmω
    by_cases h0 : m = ∅
    · subst h0
      obtain ⟨g, hg, hdom, happ⟩ := FUNCT_1.sch_Lambda (ORDINAL1.succ (∅ : TarskiSet.{u})) (fun _ => a)
      refine ⟨g, hg, hdom, happ ∅ (ORDINAL1.th6 ∅), ?_⟩
      intro k hk; exact False.elim (not_mem_empty k hk)
    · obtain ⟨p, hp, rfl⟩ := natural_succ_of_ne_empty hmω h0
      have hp_in_sp : p ∈ ORDINAL1.succ p := ORDINAL1.th6 p
      have hpω : p ∈ (ORDINAL1.omega : TarskiSet.{u}) := omega_isOrd.1 _ hmω _ hp_in_sp
      obtain ⟨g, hg, hdomg, hg0, hgs⟩ := hIH p hp_in_sp hpω
      let val := step (FUNCT_1.apply g p)
      obtain ⟨g', hg', hdomg', happ'⟩ := FUNCT_1.sch_Lambda (ORDINAL1.succ (ORDINAL1.succ p))
        (fun x => if x = ORDINAL1.succ p then val else FUNCT_1.apply g x)
      refine ⟨g', hg', hdomg', ?_, ?_⟩
      · have h0in : (∅ : TarskiSet.{u}) ∈ ORDINAL1.succ (ORDINAL1.succ p) :=
          (ORDINAL1.th17 (ORDINAL1.th17 hp)).1 _ (ORDINAL1.th6 (ORDINAL1.succ p)) _
            (by
              by_cases hp0 : p = ∅
              · subst hp0; exact ORDINAL1.th6 ∅
              · exact (ORDINAL1.th17 hp).1 _ (ORDINAL1.th6 p) _ (zero_mem_of_ne_empty hp hp0))
        rw [happ' ∅ h0in]
        have hne0 : (∅ : TarskiSet.{u}) ≠ ORDINAL1.succ p := by
          intro heq; exact not_mem_empty p (heq ▸ ORDINAL1.th6 p)
        simp [hne0, hg0]
      · intro k hk
        have hk_ord := mem_ord_isOrdinal (ORDINAL1.th17 hp) hk
        have hsk_in : ORDINAL1.succ k ∈ ORDINAL1.succ (ORDINAL1.succ p) := by
          rcases (ORDINAL1.th8 k p).mp hk with hkp | rfl
          · have hsk_le : ORDINAL1.succ k ⊆ p := (ORDINAL1.th21 hk_ord hp).mp hkp
            have hp_sub : p ⊆ ORDINAL1.succ p := fun x hx => (ORDINAL1.th8 x p).mpr (Or.inl hx)
            have hsk_sub : ORDINAL1.succ k ⊆ ORDINAL1.succ p := fun x hx => hp_sub x (hsk_le x hx)
            rcases (ord_sub_iff (ORDINAL1.th17 hk_ord) (ORDINAL1.th17 hp)).mp hsk_sub with h1 | h1
            · exact (ORDINAL1.th8 _ _).mpr (Or.inl h1)
            · exact h1 ▸ ORDINAL1.th6 _
          · exact ORDINAL1.th6 _
        have hk_in : k ∈ ORDINAL1.succ (ORDINAL1.succ p) := (ORDINAL1.th8 k _).mpr (Or.inl hk)
        have hkne : k ≠ ORDINAL1.succ p := fun heq => ORDINAL1.th5 (heq ▸ hk) (fun _ hx => hx)
        rw [happ' (ORDINAL1.succ k) hsk_in, happ' k hk_in]
        simp only [hkne, ↓reduceIte]
        rcases (ORDINAL1.th8 k p).mp hk with hkp | rfl
        · have hskne : ORDINAL1.succ k ≠ ORDINAL1.succ p := fun heq =>
            ORDINAL1.th5 (succ_inj_ord hk_ord hp heq ▸ hkp) (fun _ hx => hx)
          simp only [hskne, ↓reduceIte]
          exact hgs k hkp
        · simp [val]
  have huniq : ∀ n1 n2 g1 g2,
      n1 ∈ (ORDINAL1.omega : TarskiSet.{u}) → n2 ∈ (ORDINAL1.omega : TarskiSet.{u}) →
      FUNCT_1.isFunction g1 → RELAT_1.dom g1 = ORDINAL1.succ n1 →
      FUNCT_1.apply g1 ∅ = a → (∀ k, k ∈ n1 → FUNCT_1.apply g1 (ORDINAL1.succ k) = step (FUNCT_1.apply g1 k)) →
      FUNCT_1.isFunction g2 → RELAT_1.dom g2 = ORDINAL1.succ n2 →
      FUNCT_1.apply g2 ∅ = a → (∀ k, k ∈ n2 → FUNCT_1.apply g2 (ORDINAL1.succ k) = step (FUNCT_1.apply g2 k)) →
      ∀ k, k ∈ ORDINAL1.succ n1 → k ∈ ORDINAL1.succ n2 → FUNCT_1.apply g1 k = FUNCT_1.apply g2 k := by
    intro n1 n2 g1 g2 hn1 hn2 hg1 hd1 h10 h1s hg2 hd2 h20 h2s k hk1 hk2
    have hkω : k ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
      omega_isOrd.1 _ (omega_succ hn1) _ hk1
    refine ORDINAL1.sch_TransfiniteInd
      (P := fun m => m ∈ ORDINAL1.succ n1 → m ∈ ORDINAL1.succ n2 → FUNCT_1.apply g1 m = FUNCT_1.apply g2 m)
      ?_ k (mem_ord_isOrdinal omega_isOrd hkω) hk1 hk2
    intro m hm hIH hm1 hm2
    by_cases h0 : m = ∅
    · subst h0; exact h10.trans h20.symm
    · have hmω : m ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
        omega_isOrd.1 _ (omega_succ hn1) _ hm1
      obtain ⟨p, hp, rfl⟩ := natural_succ_of_ne_empty hmω h0
      have hpn1 : p ∈ n1 := by
        rcases (ORDINAL1.th8 _ n1).mp hm1 with h | h
        · exact (mem_ord_isOrdinal omega_isOrd hn1).1 _ h _ (ORDINAL1.th6 p)
        · exact h ▸ ORDINAL1.th6 p
      have hpn2 : p ∈ n2 := by
        rcases (ORDINAL1.th8 _ n2).mp hm2 with h | h
        · exact (mem_ord_isOrdinal omega_isOrd hn2).1 _ h _ (ORDINAL1.th6 p)
        · exact h ▸ ORDINAL1.th6 p
      rw [h1s p hpn1, h2s p hpn2]
      exact congrArg step (hIH p (ORDINAL1.th6 p) ((ORDINAL1.th8 p n1).mpr (Or.inl hpn1)) ((ORDINAL1.th8 p n2).mpr (Or.inl hpn2)))
  let valOf : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if h : n ∈ (ORDINAL1.omega : TarskiSet.{u}) then
      FUNCT_1.apply (Classical.choose (hpref n h)) n
    else ∅
  obtain ⟨f, hf, hdomf, happf⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega valOf
  refine ⟨f, hf, hdomf, ?_, ?_⟩
  · have h0ω : (∅ : TarskiSet.{u}) ∈ (ORDINAL1.omega : TarskiSet.{u}) := omega_zero
    rw [happf ∅ h0ω]
    simp only [valOf, h0ω, ↓reduceDIte]
    exact (Classical.choose_spec (hpref ∅ h0ω)).2.2.1
  · intro n hn
    have hsnω : ORDINAL1.succ n ∈ (ORDINAL1.omega : TarskiSet.{u}) := omega_succ hn
    rw [happf (ORDINAL1.succ n) hsnω, happf n hn]
    simp only [valOf, hsnω, hn, ↓reduceDIte]
    have spec_sn := Classical.choose_spec (hpref (ORDINAL1.succ n) hsnω)
    have spec_n := Classical.choose_spec (hpref n hn)
    rw [spec_sn.2.2.2 n (ORDINAL1.th6 n)]
    exact congrArg step (huniq (ORDINAL1.succ n) n _ _ hsnω hn
      spec_sn.1 spec_sn.2.1 spec_sn.2.2.1 spec_sn.2.2.2
      spec_n.1 spec_n.2.1 spec_n.2.2.1 spec_n.2.2.2
      n ((ORDINAL1.th8 n _).mpr (Or.inl (ORDINAL1.th6 n))) (ORDINAL1.th6 n))

-- ============================================================================
-- Registrations (lines 41-88)
-- ============================================================================

/-- `CARD_LAR` registration 1: `cardinal infinite -> limit_ordinal for Ordinal`. -/
theorem reg_cardinal_infinite_limit_ordinal {A : TarskiSet.{u}}
    (hC : CARD_1.isCardinal A) (hinf : ¬ FINSET_1.isFinite A) :
    ORDINAL1.isLimitOrdinal A := by
  have hA := CARD_1.cardinal_isOrdinal hC
  rw [ORDINAL1.th28 hA]
  intro B hBA
  have hB := mem_ord_isOrdinal hA hBA
  refine Classical.byContradiction fun hns => ?_
  have hAsB : A ⊆ ORDINAL1.succ B := (ORDINAL1.th16 hA (ORDINAL1.th17 hB)).resolve_right (fun h => hns h)
  have hsBA : ORDINAL1.succ B ⊆ A := (ORDINAL1.th21 hB hA).mp hBA
  have hB_eq : ORDINAL1.succ B = A := (XBOOLE_0.def10).mpr ⟨hsBA, hAsB⟩
  have hBinf : ¬ FINSET_1.isFinite B := by
    intro hBfin
    have hsfin : FINSET_1.isFinite (ORDINAL1.succ B) := by
      change FINSET_1.isFinite (B ∪ TARSKI.singleton B)
      exact FINSET_1.union_isFinite hBfin (FINSET_1.singleton_isFinite B)
    exact hinf (hB_eq ▸ hsfin)
  have hcard_le : CARD_1.card (ORDINAL1.succ B) ⊆ CARD_1.card B := by
    have hωB : (ORDINAL1.omega : TarskiSet.{u}) ⊆ B := omega_sub_infinite_ord hB hBinf
    let gfn : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      if x = ∅ then B
      else if h : x ∈ (ORDINAL1.omega : TarskiSet.{u}) then
        if h0 : x = ∅ then B else Classical.choose (natural_succ_of_ne_empty h h0)
      else x
    obtain ⟨g, hg, hdomg, happg⟩ := FUNCT_1.sch_Lambda B gfn
    refine (CARD_1.th12 (ORDINAL1.succ B) B).mpr ⟨g, hg, hdomg, ?_⟩
    intro y hy
    rcases (ORDINAL1.th8 y B).mp hy with hyB | hyEq
    · by_cases hyω : y ∈ (ORDINAL1.omega : TarskiSet.{u})
      · have hsyω : ORDINAL1.succ y ∈ (ORDINAL1.omega : TarskiSet.{u}) := omega_succ hyω
        have hsyB : ORDINAL1.succ y ∈ B := hωB _ hsyω
        have hsyne : ORDINAL1.succ y ≠ ∅ := fun h0 => not_mem_empty y (h0 ▸ ORDINAL1.th6 y)
        refine (FUNCT_1.def3 hg.2).mpr ⟨ORDINAL1.succ y, hdomg.symm ▸ hsyB, ?_⟩
        rw [happg _ hsyB]
        simp only [gfn, hsyne, hsyω, ↓reduceIte, ↓reduceDIte]
        have hsp := Classical.choose_spec (natural_succ_of_ne_empty hsyω hsyne)
        exact succ_inj_ord (mem_ord_isOrdinal omega_isOrd hyω) hsp.1 hsp.2
      · have hyne : y ≠ ∅ := fun h0 => hyω (h0 ▸ omega_zero)
        refine (FUNCT_1.def3 hg.2).mpr ⟨y, hdomg.symm ▸ hyB, ?_⟩
        rw [happg y hyB]
        simp only [gfn, hyne, hyω, ↓reduceIte, ↓reduceDIte]
    · rw [hyEq]
      have h0B : (∅ : TarskiSet.{u}) ∈ B := hωB _ omega_zero
      refine (FUNCT_1.def3 hg.2).mpr ⟨∅, hdomg.symm ▸ h0B, ?_⟩
      rw [happg ∅ h0B]
      simp only [gfn, ↓reduceIte]
  have hAcard : CARD_1.card A = A := CARD_1.card_of_cardinal hC
  have hcardB_le : CARD_1.card B ⊆ B := CARD_1.th8 hB
  rw [hB_eq, hAcard] at hcard_le
  exact ORDINAL1.th5 hBA (fun x hx => hcardB_le x (hcard_le x hx))

/-- `CARD_LAR` registration 2: `non empty limit_ordinal -> infinite for Ordinal`. -/
theorem reg_nonempty_limit_ordinal_infinite {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A) : ¬ FINSET_1.isFinite A := by
  intro hfin
  have hω : (ORDINAL1.omega : TarskiSet.{u}) ⊆ A :=
    ORDINAL1.def11.2.2.2 A hA (zero_mem_of_ne_empty hA hne) hlim
  exact omega_inf (FINSET_1.th1 hω hfin)

/-- `CARD_LAR` registration 3: `non limit_cardinal -> non countable for Aleph`. -/
theorem reg_non_limit_cardinal_uncountable {M : TarskiSet.{u}}
    (hM : CARD_5.isAleph M) (hnlim : ¬ CARD_1.isLimitCardinal M) :
    ¬ CARD_3.isCountable M := by
  intro hcnt
  have hωM : (ORDINAL1.omega : TarskiSet.{u}) ⊆ M :=
    omega_sub_infinite_ord (CARD_1.cardinal_isOrdinal hM.1) hM.2
  have hMω : M ⊆ ORDINAL1.omega := by
    unfold CARD_3.isCountable at hcnt
    rwa [CARD_1.card_of_cardinal hM.1] at hcnt
  have hMeq : M = ORDINAL1.omega := (XBOOLE_0.def10).mpr ⟨hMω, hωM⟩
  exact hnlim (hMeq ▸ CARD_1.omega_isLimitCardinal)

/-- `CARD_LAR` registration 4: existence of a regular uncountable Aleph. -/
theorem reg_regular_uncountable_aleph_exists :
    ∃ M : TarskiSet.{u}, CARD_5.isAleph M ∧ CARD_5.isRegular M ∧ ¬ CARD_3.isCountable M := by
  let M : TarskiSet.{u} := CARD_1.nextcard ORDINAL1.omega
  have hωA : CARD_5.isAleph (ORDINAL1.omega : TarskiSet.{u}) :=
    ⟨CARD_1.omega_isCardinal, omega_inf⟩
  have hMC : CARD_1.isCardinal M := CARD_1.nextcard_isCardinal ORDINAL1.omega
  have hωinM : (ORDINAL1.omega : TarskiSet.{u}) ∈ M := CARD_1.th18 omega_isOrd
  have hMinf : ¬ FINSET_1.isFinite M := by
    intro hfin
    exact omega_inf (FINSET_1.th1 ((CARD_1.cardinal_isOrdinal hMC).1 _ hωinM) hfin)
  have hMA : CARD_5.isAleph M := ⟨hMC, hMinf⟩
  have hreg : CARD_5.isRegular M := CARD_5.th23 hωA
  have hncnt : ¬ CARD_3.isCountable M := by
    intro hcnt
    unfold CARD_3.isCountable at hcnt
    rw [CARD_1.card_of_cardinal hMC] at hcnt
    exact ORDINAL1.th5 hωinM hcnt
  exact ⟨M, hMA, hreg, hncnt⟩

-- ============================================================================
-- Closed, unbounded, and stationary sets (Def1-Def9, Th1-Th19)
-- ============================================================================

/-- `CARD_LAR:def 1` (`Def1`): `X is_unbounded_in A`. -/
def isUnboundedIn (X A : TarskiSet.{u}) : Prop :=
  X ⊆ A ∧ ORDINAL2.sup X = A

/-- `CARD_LAR:def 2` (`Def2`): `X is_closed_in A`. -/
def isClosedIn (X A : TarskiSet.{u}) : Prop :=
  X ⊆ A ∧ ∀ B, ORDINAL1.isOrdinal B → ORDINAL1.isLimitOrdinal B →
    ¬ FINSET_1.isFinite B → B ∈ A → ORDINAL2.sup (X ∩ B) = B → B ∈ X

/-- `CARD_LAR:def 3` (`Def3`): `X is_club_in A`. -/
def isClubIn (X A : TarskiSet.{u}) : Prop :=
  isClosedIn X A ∧ isUnboundedIn X A

/-- `CARD_LAR:def 4` (`Def4`): `X is unbounded` (for a subset `X` of `A`). -/
def isUnbounded (A X : TarskiSet.{u}) : Prop :=
  ORDINAL2.sup X = A

/-- `CARD_LAR:def 5` (`Def5`): `X is closed` (for a subset `X` of `A`). -/
def isClosed (A X : TarskiSet.{u}) : Prop :=
  ∀ B, ORDINAL1.isOrdinal B → ORDINAL1.isLimitOrdinal B →
    ¬ FINSET_1.isFinite B → B ∈ A → ORDINAL2.sup (X ∩ B) = B → B ∈ X

/-- Antonym: `X is bounded` (for a subset `X` of `A`). -/
def isBounded (A X : TarskiSet.{u}) : Prop :=
  ¬ isUnbounded A X

/-- `CARD_LAR:1` (`Th1`): `X is_club_in A ↔ X is closed ∧ X is unbounded` (for `X ⊆ A`). -/
theorem th1 {A X : TarskiSet.{u}} (hXA : X ⊆ A) :
    isClubIn X A ↔ isClosed A X ∧ isUnbounded A X := by
  constructor
  · intro ⟨⟨_, hcl⟩, _, hunb⟩; exact ⟨hcl, hunb⟩
  · intro ⟨hcl, hunb⟩; exact ⟨⟨hXA, hcl⟩, ⟨hXA, hunb⟩⟩

/-- `CARD_LAR:2` (`Th2`): `X ⊆ sup X` for any `X ⊆ A` where `A` is an ordinal. -/
theorem th2 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hXA : X ⊆ A) :
    X ⊆ ORDINAL2.sup X := by
  intro x hx
  exact ORDINAL2.th19 (mem_ord_isOrdinal hA (hXA x hx)) hx

/-- `CARD_LAR:3` (`Th3`): nonempty `X ⊆ A` with no maximum has `sup X` a limit infinite ordinal. -/
theorem th3 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hXA : X ⊆ A)
    (hne : X ≠ (∅ : TarskiSet.{u}))
    (hnomax : ∀ B1, B1 ∈ X → ∃ B2, B2 ∈ X ∧ B1 ∈ B2) :
    ORDINAL1.isOrdinal (ORDINAL2.sup X) ∧ ORDINAL1.isLimitOrdinal (ORDINAL2.sup X) ∧
      ¬ FINSET_1.isFinite (ORDINAL2.sup X) := by
  have hsupO := ORDINAL2.sup_isOrdinal X
  have hsupne : ORDINAL2.sup X ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hne
    intro h0
    exact not_mem_empty x (h0 ▸ th2 hA hXA x hx)
  have hlim : ORDINAL1.isLimitOrdinal (ORDINAL2.sup X) := by
    rw [ORDINAL1.th28 hsupO]
    intro B hB
    have hBO := mem_ord_isOrdinal hsupO hB
    obtain ⟨C, hCO, hCX, hBC⟩ := ORDINAL2.th21 hBO hB
    obtain ⟨D, hDX, hCD⟩ := hnomax C hCX
    have hDO := mem_ord_isOrdinal hA (hXA D hDX)
    have hBD : B ∈ D := by
      rcases (ord_sub_iff hBO hCO).mp hBC with h1 | rfl
      · exact hDO.1 C hCD B h1
      · exact hCD
    have hsBD : ORDINAL1.succ B ⊆ D := (ORDINAL1.th21 hBO hDO).mp hBD
    have hDsup : D ∈ ORDINAL2.sup X := ORDINAL2.th19 hDO hDX
    rcases (ord_sub_iff (ORDINAL1.th17 hBO) hDO).mp hsBD with h1 | h1
    · exact hsupO.1 D hDsup _ h1
    · exact h1 ▸ hDsup
  exact ⟨hsupO, hlim, reg_nonempty_limit_ordinal_infinite hsupO hsupne hlim⟩

/-- `CARD_LAR:4` (`Th4`): `X is bounded ↔ ∃ B1 ∈ A, X ⊆ B1`. -/
theorem th4 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hXA : X ⊆ A) :
    isBounded A X ↔ ∃ B1, B1 ∈ A ∧ X ⊆ B1 := by
  have hsupO := ORDINAL2.sup_isOrdinal X
  have hsupA : ORDINAL2.sup X ⊆ A := ORDINAL2.th20 hA (fun B _ hBX => hXA B hBX)
  constructor
  · intro hbd
    have hne : ORDINAL2.sup X ≠ A := hbd
    have hmem : ORDINAL2.sup X ∈ A :=
      ((ord_sub_iff hsupO hA).mp hsupA).resolve_right hne
    exact ⟨ORDINAL2.sup X, hmem, th2 hA hXA⟩
  · rintro ⟨B1, hB1A, hXB1⟩ hunb
    have hB1O := mem_ord_isOrdinal hA hB1A
    have hsupB1 : ORDINAL2.sup X ⊆ B1 := ORDINAL2.th20 hB1O (fun B _ hBX => hXB1 B hBX)
    rw [hunb] at hsupB1
    exact ORDINAL1.th5 hB1A hsupB1

/-- `CARD_LAR:5` (`Th5`): `sup (X ∩ B) ≠ B → ∃ B1 ∈ B, X ∩ B ⊆ B1`. -/
theorem th5 {B X : TarskiSet.{u}} (hB : ORDINAL1.isOrdinal B) :
    ORDINAL2.sup (X ∩ B) ≠ B → ∃ B1, B1 ∈ B ∧ X ∩ B ⊆ B1 := by
  intro hne
  have hsub : X ∩ B ⊆ B := fun x hx => ((XBOOLE_0.def4 X B x).mp hx).2
  exact (th4 hB hsub).mp hne

/-- `CARD_LAR:6` (`Th6`): `X is unbounded ↔ ∀ B1 ∈ A, ∃ C ∈ X, B1 ⊆ C`. -/
theorem th6 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hXA : X ⊆ A) :
    isUnbounded A X ↔ ∀ B1, B1 ∈ A → ∃ C, C ∈ X ∧ B1 ⊆ C := by
  constructor
  · intro hunb B1 hB1A
    have hB1O := mem_ord_isOrdinal hA hB1A
    obtain ⟨C, _, hCX, hB1C⟩ := ORDINAL2.th21 hB1O (hunb.symm ▸ hB1A)
    exact ⟨C, hCX, hB1C⟩
  · intro hall
    have hsupO := ORDINAL2.sup_isOrdinal X
    have h1 : ORDINAL2.sup X ⊆ A := ORDINAL2.th20 hA (fun B _ hBX => hXA B hBX)
    have h2 : A ⊆ ORDINAL2.sup X := by
      intro B1 hB1A
      obtain ⟨C, hCX, hB1C⟩ := hall B1 hB1A
      have hCO := mem_ord_isOrdinal hA (hXA C hCX)
      have hCsup : C ∈ ORDINAL2.sup X := ORDINAL2.th19 hCO hCX
      rcases (ord_sub_iff (mem_ord_isOrdinal hA hB1A) hCO).mp hB1C with h | rfl
      · exact hsupO.1 C hCsup B1 h
      · exact hCsup
    exact (XBOOLE_0.def10).mpr ⟨h1, h2⟩

/-- `CARD_LAR:7` (`Th7`): `X is unbounded → X ≠ ∅` (for nonempty `A`). -/
theorem th7 {A X : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hunb : isUnbounded A X) : X ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  subst h0
  have hsup0 : ORDINAL2.sup (∅ : TarskiSet.{u}) = ∅ := ORDINAL2.th18 ORDINAL1.empty_isOrdinal
  exact hAne (hunb.symm.trans hsup0)

/-- `CARD_LAR:8` (`Th8`): `X is unbounded ∧ B1 ∈ A → ∃ B3 ∈ A, B3 ∈ X ∧ B1 ∈ B3`. -/
theorem th8 {A X B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hunb : isUnbounded A X) (hB1 : B1 ∈ A) :
    ∃ B3, B3 ∈ A ∧ B3 ∈ X ∧ B1 ∈ B3 := by
  have hsB1 : ORDINAL1.succ B1 ∈ A := succ_mem_limit hA hlim hB1
  obtain ⟨C, hCX, hsB1C⟩ := (th6 hA hXA).mp hunb (ORDINAL1.succ B1) hsB1
  exact ⟨C, hXA C hCX, hCX, hsB1C B1 (ORDINAL1.th6 B1)⟩

/-- `CARD_LAR:def 6` (`Def6`): `LBound(B1, X) = inf { B2 ∈ A | B2 ∈ X ∧ B1 ∈ B2 }`. -/
noncomputable def LBound (A B1 X : TarskiSet.{u}) : TarskiSet.{u} :=
  ORDINAL2.inf (Classical.choose (XBOOLE_0.sch_separation A (fun B2 => B2 ∈ X ∧ B1 ∈ B2)))

theorem LBound_mem_X {A X B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hunb : isUnbounded A X) (hB1 : B1 ∈ A) :
    LBound A B1 X ∈ X ∧ B1 ∈ LBound A B1 X := by
  let S := Classical.choose (XBOOLE_0.sch_separation A (fun B2 => B2 ∈ X ∧ B1 ∈ B2))
  have hS := Classical.choose_spec (XBOOLE_0.sch_separation A (fun B2 => B2 ∈ X ∧ B1 ∈ B2))
  obtain ⟨B3, hB3A, hB3X, hB1B3⟩ := th8 hA hlim hXA hunb hB1
  have hB3S : B3 ∈ S := (hS B3).mpr ⟨hB3A, hB3X, hB1B3⟩
  have hinfS : ORDINAL2.inf S ∈ S := ORDINAL2.th17 (mem_ord_isOrdinal hA hB3A) hB3S
  exact ((hS (ORDINAL2.inf S)).mp hinfS).2

/-- `CARD_LAR:9` (`Th9`): `X is unbounded ∧ B1 ∈ A → LBound(B1, X) ∈ X ∧ B1 ∈ LBound(B1, X)`. -/
theorem th9 {A X B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hunb : isUnbounded A X) (hB1 : B1 ∈ A) :
    LBound A B1 X ∈ X ∧ B1 ∈ LBound A B1 X :=
  LBound_mem_X hA hlim hXA hunb hB1

/-- `CARD_LAR:10` (`Th10`): `[#] A` (i.e. `A`) is closed and unbounded in `A`. -/
theorem th10 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    isClosed A A ∧ isUnbounded A A := by
  refine ⟨?_, ORDINAL2.th18 hA⟩
  intro B _ _ _ hBA _; exact hBA

/-- `CARD_LAR:11` (`Th11`): `B1 ∈ A ∧ X is closed unbounded → X \ B1 is closed unbounded`. -/
theorem th11 {A X B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hB1 : B1 ∈ A) (hcl : isClosed A X) (hunb : isUnbounded A X) :
    isClosed A (X \ B1) ∧ isUnbounded A (X \ B1) := by
  have hXsub : X \ B1 ⊆ A := fun x hx => hXA x ((XBOOLE_0.def5 X B1 x).mp hx).1
  have hB1O := mem_ord_isOrdinal hA hB1
  constructor
  · intro B hBO hBlim hBinf hBA hsup
    have hBsub : (X \ B1) ∩ B ⊆ X ∩ B := fun x hx => by
      have ⟨hx1, hxB⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      exact (XBOOLE_0.def4 X B x).mpr ⟨((XBOOLE_0.def5 X B1 x).mp hx1).1, hxB⟩
    have hsup1 : B ⊆ ORDINAL2.sup (X ∩ B) := by
      have h := ORDINAL2.th22 hBsub; rwa [hsup] at h
    have hsup2 : ORDINAL2.sup (X ∩ B) ⊆ B :=
      ORDINAL2.th20 hBO (fun C _ hC => ((XBOOLE_0.def4 X B C).mp hC).2)
    have hsupXB : ORDINAL2.sup (X ∩ B) = B := (XBOOLE_0.def10).mpr ⟨hsup2, hsup1⟩
    have hBX : B ∈ X := hcl B hBO hBlim hBinf hBA hsupXB
    have hBnotB1 : B ∉ B1 := by
      intro hBB1
      have hBsubB1 : B ⊆ B1 := hB1O.1 B hBB1
      have hdisj : (X \ B1) ∩ B = ∅ := by
        apply TARSKI.th1; intro x; constructor
        · intro hx
          have ⟨hx1, hxB⟩ := (XBOOLE_0.def4 _ _ x).mp hx
          exact False.elim (((XBOOLE_0.def5 X B1 x).mp hx1).2 (hBsubB1 x hxB))
        · intro hx; exact False.elim (not_mem_empty x hx)
      rw [hdisj, ORDINAL2.th18 ORDINAL1.empty_isOrdinal] at hsup
      exact hBinf (hsup ▸ FINSET_1.empty_isFinite)
    exact (XBOOLE_0.def5 X B1 B).mpr ⟨hBX, hBnotB1⟩
  · rw [th6 hA hXsub]
    intro C hCA
    have hCO := mem_ord_isOrdinal hA hCA
    have hmax : ∃ D, D ∈ A ∧ C ⊆ D ∧ B1 ⊆ D := by
      rcases ORDINAL1.th16 hCO hB1O with hCB1 | hB1C
      · exact ⟨B1, hB1, hCB1, fun _ hx => hx⟩
      · exact ⟨C, hCA, fun _ hx => hx, hCO.1 B1 hB1C⟩
    obtain ⟨D, hDA, hCD, hB1D⟩ := hmax
    obtain ⟨E, hEA, hEX, hDE⟩ := th8 hA hlim hXA hunb hDA
    have hEO := mem_ord_isOrdinal hA hEA
    have hCE : C ⊆ E := fun x hx => hEO.1 D hDE x (hCD x hx)
    have hEnotB1 : E ∉ B1 := by
      intro hEB1
      have hDB1 : D ∈ B1 := hB1O.1 E hEB1 D hDE
      exact ORDINAL1.th5 hDB1 hB1D
    exact ⟨E, (XBOOLE_0.def5 X B1 E).mpr ⟨hEX, hEnotB1⟩, hCE⟩

/-- `CARD_LAR:12` (`Th12`): `B1 ∈ A → A \ B1 is closed unbounded`. -/
theorem th12 {A B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hB1 : B1 ∈ A) :
    isClosed A (A \ B1) ∧ isUnbounded A (A \ B1) := by
  have ⟨hcl, hunb⟩ := th10 hA
  exact th11 hA hlim (fun _ hx => hx) hB1 hcl hunb

/-- `CARD_LAR:def 7` (`Def7`): `X is stationary` (for a subset `X` of `A`). -/
def isStationary (A X : TarskiSet.{u}) : Prop :=
  ∀ Y, Y ⊆ A → isClosed A Y → isUnbounded A Y → X ∩ Y ≠ (∅ : TarskiSet.{u})

/-- `CARD_LAR:13` (`Th13`): monotonicity of `isStationary`. -/
theorem th13 {A X Y : TarskiSet.{u}}
    (hX : isStationary A X) (hXY : X ⊆ Y) : isStationary A Y := by
  intro Z hZA hcl hunb h0
  apply hX Z hZA hcl hunb
  apply TARSKI.th1; intro z; constructor
  · intro hz
    have ⟨hzX, hzZ⟩ := (XBOOLE_0.def4 X Z z).mp hz
    exact h0 ▸ (XBOOLE_0.def4 Y Z z).mpr ⟨hXY z hzX, hzZ⟩
  · intro hz; exact False.elim (not_mem_empty z hz)

/-- `CARD_LAR:def 8` (`Def8`): `X is_stationary_in A`. -/
def isStationaryIn (X A : TarskiSet.{u}) : Prop :=
  X ⊆ A ∧ isStationary A X

/-- `CARD_LAR:14` (unlabeled): monotonicity of `is_stationary_in`. -/
theorem th14 {A X Y : TarskiSet.{u}}
    (hX : isStationaryIn X A) (hXY : X ⊆ Y) (hYA : Y ⊆ A) :
    isStationaryIn Y A :=
  ⟨hYA, th13 hX.2 hXY⟩

/-- `CARD_LAR` redefinition: `Element of S -> Subset of X` for a `Subset-Family of X`. -/
theorem redef_element_subset_family {X S E : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hE : SUBSET_1.isElement E S) :
    E ⊆ X := by
  by_cases hSne : XBOOLE_0.isEmpty S
  · rcases hE with ⟨_, hEemp⟩ | ⟨hne, _⟩
    · intro z hz; exact False.elim (hEemp ⟨z, hz⟩)
    · exact False.elim (hne hSne)
  · have hES : E ∈ S := SUBSET_1.isElement_mem hSne hE
    exact (ZFMISC_1.def1 X E).mp (hS E hES)

/-- `CARD_LAR:15` (unlabeled): `X is stationary → X is unbounded`. -/
theorem th15 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hst : isStationary A X) : isUnbounded A X := by
  refine Classical.byContradiction fun hbd => ?_
  obtain ⟨B1, hB1A, hXB1⟩ := (th4 hA hXA).mp hbd
  have ⟨hcl, hunb⟩ := th12 hA hlim hB1A
  have hsub : A \ B1 ⊆ A := fun x hx => ((XBOOLE_0.def5 A B1 x).mp hx).1
  apply hst (A \ B1) hsub hcl hunb
  apply TARSKI.th1; intro x; constructor
  · intro hx
    have ⟨hxX, hxAB1⟩ := (XBOOLE_0.def4 X (A \ B1) x).mp hx
    exact False.elim (((XBOOLE_0.def5 A B1 x).mp hxAB1).2 (hXB1 x hxX))
  · intro hx; exact False.elim (not_mem_empty x hx)

/-- `CARD_LAR:def 9` (unlabeled): `limpoints X`. -/
noncomputable def limpoints (A X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A
    (fun B1 => ORDINAL1.isOrdinal B1 ∧ ¬ FINSET_1.isFinite B1 ∧
      ORDINAL1.isLimitOrdinal B1 ∧ ORDINAL2.sup (X ∩ B1) = B1))

theorem mem_limpoints {A X B1 : TarskiSet.{u}} :
    B1 ∈ limpoints A X ↔ B1 ∈ A ∧ ORDINAL1.isOrdinal B1 ∧ ¬ FINSET_1.isFinite B1 ∧
      ORDINAL1.isLimitOrdinal B1 ∧ ORDINAL2.sup (X ∩ B1) = B1 :=
  Classical.choose_spec (XBOOLE_0.sch_separation A
    (fun B1 => ORDINAL1.isOrdinal B1 ∧ ¬ FINSET_1.isFinite B1 ∧
      ORDINAL1.isLimitOrdinal B1 ∧ ORDINAL2.sup (X ∩ B1) = B1)) B1

theorem limpoints_subset (A X : TarskiSet.{u}) : limpoints A X ⊆ A :=
  fun _ h => (mem_limpoints.mp h).1

/-- `CARD_LAR:16` (`Th16`): `X ∩ B3 ⊆ B1 → B3 ∩ limpoints X ⊆ succ B1`. -/
theorem th16 {A X B1 B3 : TarskiSet.{u}}
    (hB1 : ORDINAL1.isOrdinal B1) (hB3 : ORDINAL1.isOrdinal B3)
    (hsub : X ∩ B3 ⊆ B1) :
    B3 ∩ limpoints A X ⊆ ORDINAL1.succ B1 := by
  intro B hB
  have ⟨hBB3, hBlim⟩ := (XBOOLE_0.def4 B3 (limpoints A X) B).mp hB
  have ⟨_, hBO, _, _, hsup⟩ := mem_limpoints.mp hBlim
  have hXB_sub : X ∩ B ⊆ B1 := fun x hx => by
    have ⟨hxX, hxB⟩ := (XBOOLE_0.def4 X B x).mp hx
    exact hsub x ((XBOOLE_0.def4 X B3 x).mpr ⟨hxX, hB3.1 B hBB3 x hxB⟩)
  have hsup_le : ORDINAL2.sup (X ∩ B) ⊆ B1 :=
    ORDINAL2.th20 hB1 (fun C _ hC => hXB_sub C hC)
  rw [hsup] at hsup_le
  rcases (ord_sub_iff hBO hB1).mp hsup_le with h | rfl
  · exact (ORDINAL1.th8 B B1).mpr (Or.inl h)
  · exact ORDINAL1.th6 B

/-- `CARD_LAR:17` (unlabeled): `X ⊆ B1 → limpoints X ⊆ succ B1`. -/
theorem th17 {A X B1 : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hB1 : ORDINAL1.isOrdinal B1) (hsub : X ⊆ B1) :
    limpoints A X ⊆ ORDINAL1.succ B1 := by
  have h1 : A ∩ limpoints A X = limpoints A X := by
    apply TARSKI.th1; intro x; constructor
    · intro hx; exact ((XBOOLE_0.def4 A _ x).mp hx).2
    · intro hx; exact (XBOOLE_0.def4 A _ x).mpr ⟨limpoints_subset A X x hx, hx⟩
  rw [← h1]
  exact th16 hB1 hA (fun x hx => hsub x ((XBOOLE_0.def4 X A x).mp hx).1)

/-- `CARD_LAR:18` (`Th18`): `limpoints X is closed`. -/
theorem th18 {A X : TarskiSet.{u}} :
    isClosed A (limpoints A X) := by
  intro B hBO hBlim hBinf hBA hsup
  refine mem_limpoints.mpr ⟨hBA, hBO, hBinf, hBlim, ?_⟩
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨B1, hB1B, hXB_sub⟩ := th5 hBO hne
  have hB1O := mem_ord_isOrdinal hBO hB1B
  have h1 : B ∩ limpoints A X ⊆ ORDINAL1.succ B1 := th16 hB1O hBO hXB_sub
  have hcomm : limpoints A X ∩ B = B ∩ limpoints A X := by
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact And.comm
  have hsB1O := ORDINAL1.th17 hB1O
  have hsup_le : ORDINAL2.sup (limpoints A X ∩ B) ⊆ ORDINAL1.succ B1 :=
    ORDINAL2.th20 hsB1O (fun C _ hC => h1 C (hcomm ▸ hC))
  rw [hsup] at hsup_le
  have hsB1B : ORDINAL1.succ B1 ∈ B := succ_mem_limit hBO hBlim hB1B
  exact ORDINAL1.th5 hsB1B hsup_le

/-- `CARD_LAR:19` (`Th19`): if `X` is unbounded and `limpoints X` is bounded, then
    `∃ B1 ∈ A`, `{ succ B2 | B2 ∈ X ∧ B1 ∈ succ B2 }` is club in `A`. -/
theorem th19 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL1.isLimitOrdinal A) (hXA : X ⊆ A)
    (hunb : isUnbounded A X) (hlbd : isBounded A (limpoints A X)) :
    ∃ B1, B1 ∈ A ∧ ∃ S, (∀ y, y ∈ S ↔ ∃ B2, B2 ∈ A ∧ B2 ∈ X ∧ B1 ∈ ORDINAL1.succ B2 ∧ y = ORDINAL1.succ B2) ∧
      isClubIn S A := by
  obtain ⟨B1, hB1A, hlimB1⟩ := (th4 hA (limpoints_subset A X)).mp hlbd
  have hB1O := mem_ord_isOrdinal hA hB1A
  obtain ⟨S, hS_mem⟩ := XBOOLE_0.sch_separation A
    (fun y => ∃ B2, B2 ∈ A ∧ B2 ∈ X ∧ B1 ∈ ORDINAL1.succ B2 ∧ y = ORDINAL1.succ B2)
  have hS_iff : ∀ y, y ∈ S ↔ ∃ B2, B2 ∈ A ∧ B2 ∈ X ∧ B1 ∈ ORDINAL1.succ B2 ∧ y = ORDINAL1.succ B2 := by
    intro y; constructor
    · intro hy; exact ((hS_mem y).mp hy).2
    · rintro ⟨B2, hB2A, hB2X, hB1s, rfl⟩
      exact (hS_mem _).mpr ⟨succ_mem_limit hA hlim hB2A, B2, hB2A, hB2X, hB1s, rfl⟩
  have hSA : S ⊆ A := fun y hy => ((hS_mem y).mp hy).1
  refine ⟨B1, hB1A, S, hS_iff, (th1 hSA).mpr ⟨?_, ?_⟩⟩
  · intro B hBO hBlim hBinf hBA hsup
    have hBnotB1 : B ∉ B1 := by
      intro hBB1
      have hdisj : S ∩ B = ∅ := by
        apply TARSKI.th1; intro y; constructor
        · intro hy
          have ⟨hyS, hyB⟩ := (XBOOLE_0.def4 S B y).mp hy
          obtain ⟨B2, _, _, hB1s, rfl⟩ := (hS_iff y).mp hyS
          have hB1B : B1 ∈ B := hBO.1 _ hyB _ hB1s
          exact False.elim (ORDINAL1.th5 hBB1 (hBO.1 B1 hB1B))
        · intro hy; exact False.elim (not_mem_empty y hy)
      rw [hdisj, ORDINAL2.th18 ORDINAL1.empty_isOrdinal] at hsup
      exact hBinf (hsup ▸ FINSET_1.empty_isFinite)
    have hsupXB : ORDINAL2.sup (X ∩ B) = B := by
      have h1 : ORDINAL2.sup (X ∩ B) ⊆ B :=
        ORDINAL2.th20 hBO (fun C _ hC => ((XBOOLE_0.def4 X B C).mp hC).2)
      have h2 : B ⊆ ORDINAL2.sup (X ∩ B) := by
        intro C hCB
        have hCO := mem_ord_isOrdinal hBO hCB
        have hsCB : ORDINAL1.succ C ∈ B := succ_mem_limit hBO hBlim hCB
        obtain ⟨D, hDO, hDSB, hsCD⟩ := ORDINAL2.th21 (ORDINAL1.th17 hCO) (hsup.symm ▸ hsCB)
        have ⟨hDS, hDB⟩ := (XBOOLE_0.def4 S B D).mp hDSB
        obtain ⟨B2, hB2A, hB2X, _, hDeq⟩ := (hS_iff D).mp hDS
        have hB2O := mem_ord_isOrdinal hA hB2A
        have hB2B : B2 ∈ B := hBO.1 D hDB B2 (hDeq ▸ ORDINAL1.th6 B2)
        have hCB2 : C ⊆ B2 := by
          rw [hDeq] at hsCD
          have hC_in_sB2 : C ∈ ORDINAL1.succ B2 := hsCD C (ORDINAL1.th6 C)
          rcases (ORDINAL1.th8 C B2).mp hC_in_sB2 with h | rfl
          · exact hB2O.1 C h
          · exact fun _ hx => hx
        have hB2sup : B2 ∈ ORDINAL2.sup (X ∩ B) :=
          ORDINAL2.th19 hB2O ((XBOOLE_0.def4 X B B2).mpr ⟨hB2X, hB2B⟩)
        rcases (ord_sub_iff hCO hB2O).mp hCB2 with h | rfl
        · exact (ORDINAL2.sup_isOrdinal _).1 B2 hB2sup C h
        · exact hB2sup
      exact (XBOOLE_0.def10).mpr ⟨h1, h2⟩
    have hBlimX : B ∈ limpoints A X := mem_limpoints.mpr ⟨hBA, hBO, hBinf, hBlim, hsupXB⟩
    exact False.elim (hBnotB1 (hlimB1 B hBlimX))
  · rw [th6 hA hSA]
    intro C hCA
    have hCO := mem_ord_isOrdinal hA hCA
    have hmax : ∃ D, D ∈ A ∧ C ⊆ D ∧ B1 ⊆ D := by
      rcases ORDINAL1.th16 hCO hB1O with hCB1 | hB1C
      · exact ⟨B1, hB1A, hCB1, fun _ hx => hx⟩
      · exact ⟨C, hCA, fun _ hx => hx, hCO.1 B1 hB1C⟩
    obtain ⟨D, hDA, hCD, hB1D⟩ := hmax
    obtain ⟨B2, hB2A, hB2X, hDB2⟩ := th8 hA hlim hXA hunb hDA
    have hB2O := mem_ord_isOrdinal hA hB2A
    have hB1sB2 : B1 ∈ ORDINAL1.succ B2 := by
      rcases (ord_sub_iff hB1O (mem_ord_isOrdinal hA hDA)).mp hB1D with h | rfl
      · exact (ORDINAL1.th8 B1 B2).mpr (Or.inl (hB2O.1 D hDB2 B1 h))
      · exact (ORDINAL1.th8 B1 B2).mpr (Or.inl hDB2)
    refine ⟨ORDINAL1.succ B2, (hS_iff _).mpr ⟨B2, hB2A, hB2X, hB1sB2, rfl⟩, ?_⟩
    intro x hx
    exact (ORDINAL1.th8 x B2).mpr (Or.inl (hB2O.1 D hDB2 x (hCD x hx)))

-- ============================================================================
-- Uncountable Alephs, Cofinality, Club Filter, and Mahlo Cardinals (Th20-Th31)
-- ============================================================================

/-- `CARD_LAR` registration 5: every uncountable Aleph `M` has an infinite cardinal element. -/
theorem reg_uncountable_aleph_has_infinite_cardinal {M : TarskiSet.{u}}
    (hM : CARD_5.isAleph M) (hncnt : ¬ CARD_3.isCountable M) :
    ∃ N, N ∈ M ∧ CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N := by
  refine ⟨ORDINAL1.omega, ?_, CARD_1.omega_isCardinal, omega_inf⟩
  have hMnotω : ¬ M ⊆ ORDINAL1.omega := by
    intro hsub
    apply hncnt
    unfold CARD_3.isCountable
    rwa [CARD_1.card_of_cardinal hM.1]
  exact (ord_not_sub_iff_mem (CARD_1.cardinal_isOrdinal hM.1) omega_isOrd).mp hMnotω

/-- `CARD_LAR:20` (`Th20`): for an Aleph `M` and `X ⊆ M`, `X is unbounded → cf M ⊆ card X`. -/
theorem th20 {M X : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hXM : X ⊆ M)
    (hunb : isUnbounded M X) : CARD_5.cf M ⊆ CARD_1.card X := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hcof : ORDINAL2.isCofinalWith M (WELLORD2.order_type_of (WELLORD2.th8 hMO hXM)) := by
    have h := CARD_5.th6 hMO hXM
    rwa [hunb] at h
  have hord := WELLORD2.order_type_of_ordinal (WELLORD2.th8 hMO hXM)
  have hcf_le : CARD_5.cf M ⊆ WELLORD2.order_type_of (WELLORD2.th8 hMO hXM) :=
    CARD_5.cf_min_ordinal hM.1 hord hcof
  have hcard_le : CARD_1.card (CARD_5.cf M) ⊆ CARD_1.card (WELLORD2.order_type_of (WELLORD2.th8 hMO hXM)) :=
    CARD_1.th11 hcf_le
  rw [CARD_1.card_of_cardinal (CARD_5.cf_isCardinal hM.1), ← CARD_5.th7 hMO hXM] at hcard_le
  exact hcard_le

/-- `CARD_LAR:21` (`Th21`): intersection of a family of closed subsets of `M` is closed. -/
theorem th21 {M S : TarskiSet.{u}} (_hS : SETFAM_1.isSubsetFamily S M)
    (hcl : ∀ X, X ∈ S → isClosed M X) : isClosed M (SETFAM_1.meet S) := by
  by_cases hSne : S = (∅ : TarskiSet.{u})
  · intro B hBO hBlim hBinf hBA hsup
    rw [hSne, SETFAM_1.def1_empty] at hsup
    have h0 : (∅ : TarskiSet.{u}) ∩ B = ∅ := by
      apply TARSKI.th1; intro x; constructor
      · intro hx; exact ((XBOOLE_0.def4 ∅ B x).mp hx).1
      · intro hx; exact False.elim (not_mem_empty x hx)
    rw [h0, ORDINAL2.th18 ORDINAL1.empty_isOrdinal] at hsup
    exact False.elim (hBinf (hsup ▸ FINSET_1.empty_isFinite))
  · intro B hBO hBlim hBinf hBA hsup
    refine (SETFAM_1.def1 (x := B) hSne).mpr ?_
    intro X hXS
    have hmX : SETFAM_1.meet S ⊆ X := fun x hx => (SETFAM_1.def1 hSne).mp hx X hXS
    have hsub : SETFAM_1.meet S ∩ B ⊆ X ∩ B := fun x hx => by
      have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      exact (XBOOLE_0.def4 X B x).mpr ⟨hmX x hx1, hx2⟩
    have h1 : B ⊆ ORDINAL2.sup (X ∩ B) := by
      have h := ORDINAL2.th22 hsub; rwa [hsup] at h
    have h2 : ORDINAL2.sup (X ∩ B) ⊆ B :=
      ORDINAL2.th20 hBO (fun C _ hC => ((XBOOLE_0.def4 X B C).mp hC).2)
    exact hcl X hXS B hBO hBlim hBinf hBA ((XBOOLE_0.def10).mpr ⟨h2, h1⟩)

/-- `CARD_LAR:22` (`Th22`): `omega ∈ cf M → ∀ f : omega → X` (with `X ⊆ M`), `sup (rng f) ∈ M`. -/
theorem th22 {M X f : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hXM : X ⊆ M)
    (hωcf : (ORDINAL1.omega : TarskiSet.{u}) ∈ CARD_5.cf M)
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = ORDINAL1.omega)
    (hrng : RELAT_1.rng f ⊆ X) :
    ORDINAL2.sup (RELAT_1.rng f) ∈ M := by
  have hrngM : RELAT_1.rng f ⊆ M := fun y hy => hXM y (hrng y hy)
  have hcard : CARD_1.card (RELAT_1.rng f) ⊆ ORDINAL1.omega := by
    have h1 := card_rng_sub_dom hf
    rwa [hdom, CARD_1.card_of_cardinal CARD_1.omega_isCardinal] at h1
  have hcard_in : CARD_1.card (RELAT_1.rng f) ∈ CARD_5.cf M := by
    have hcfO := CARD_1.cardinal_isOrdinal (CARD_5.cf_isCardinal hM.1)
    rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) omega_isOrd).mp hcard with h | h
    · exact hcfO.1 _ hωcf _ h
    · exact h ▸ hωcf
  exact (CARD_5.th26 hM.1 hrngM hcard_in).1

/-- `CARD_LAR:23` (unlabeled): `< cf M`-intersection of clubs in `M` is club (when `omega ∈ cf M`). -/
theorem th23 {M S : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hωcf : (ORDINAL1.omega : TarskiSet.{u}) ∈ CARD_5.cf M)
    (hSne : S ≠ (∅ : TarskiSet.{u})) (hS : SETFAM_1.isSubsetFamily S M)
    (hScard : CARD_1.card S ∈ CARD_5.cf M)
    (hclub : ∀ X, X ∈ S → isClosed M X ∧ isUnbounded M X) :
    isClosed M (SETFAM_1.meet S) ∧ isUnbounded M (SETFAM_1.meet S) := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  have hcfO := CARD_1.cardinal_isOrdinal (CARD_5.cf_isCardinal hM.1)
  have hmeetM : SETFAM_1.meet S ⊆ M := by
    obtain ⟨X0, hX0⟩ := exists_mem_of_ne_empty hSne
    exact fun x hx => (ZFMISC_1.def1 M X0).mp (hS X0 hX0) x ((SETFAM_1.def1 hSne).mp hx X0 hX0)
  refine ⟨th21 hS (fun X hXS => (hclub X hXS).1), ?_⟩
  rw [th6 hMO hmeetM]
  intro B1 hB1M
  let step : TarskiSet.{u} → TarskiSet.{u} := fun C =>
    ORDINAL2.sup (Classical.choose (card_image_sub (X := S) (fun X => LBound M C X)))
  have hstep_mem : ∀ C, C ∈ M → step C ∈ M ∧ ∀ X, X ∈ S → C ∈ LBound M C X ∧ LBound M C X ∈ step C := by
    intro C hCM
    let Y := Classical.choose (card_image_sub (X := S) (fun X => LBound M C X))
    have ⟨hYmem, hYcard⟩ := Classical.choose_spec (card_image_sub (X := S) (fun X => LBound M C X))
    have hYM : Y ⊆ M := by
      intro y hy
      obtain ⟨X, hXS, rfl⟩ := (hYmem y).mp hy
      have hXM := (ZFMISC_1.def1 M X).mp (hS X hXS)
      exact hXM _ (th9 hMO hMlim hXM (hclub X hXS).2 hCM).1
    have hYcard_in : CARD_1.card Y ∈ CARD_5.cf M := by
      rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y))
          (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal S))).mp hYcard with h | h
      · exact hcfO.1 _ hScard _ h
      · exact h ▸ hScard
    have hsupM : ORDINAL2.sup Y ∈ M := (CARD_5.th26 hM.1 hYM hYcard_in).1
    refine ⟨hsupM, ?_⟩
    intro X hXS
    have hXM := (ZFMISC_1.def1 M X).mp (hS X hXS)
    have ⟨hLX, hCL⟩ := th9 hMO hMlim hXM (hclub X hXS).2 hCM
    have hLY : LBound M C X ∈ Y := (hYmem _).mpr ⟨X, hXS, rfl⟩
    exact ⟨hCL, ORDINAL2.th19 (mem_ord_isOrdinal hMO (hXM _ hLX)) hLY⟩
  obtain ⟨f, hf, hdomf, hf0, hfs⟩ := iterOmega B1 step
  have hfnM : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f n ∈ M := by
    intro n hn
    refine ORDINAL1.sch_TransfiniteInd (P := fun m => m ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f m ∈ M) ?_
      n (mem_ord_isOrdinal omega_isOrd hn) hn
    intro m _ hIH hmω
    by_cases h0 : m = ∅
    · subst h0; rw [hf0]; exact hB1M
    · obtain ⟨p, _, rfl⟩ := natural_succ_of_ne_empty hmω h0
      have hpω := omega_isOrd.1 _ hmω _ (ORDINAL1.th6 p)
      rw [hfs p hpω]
      exact (hstep_mem _ (hIH p (ORDINAL1.th6 p) hpω)).1
  have hrngM : RELAT_1.rng f ⊆ M := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact hfnM n (hdomf ▸ hn)
  let B := ORDINAL2.sup (RELAT_1.rng f)
  have hBM : B ∈ M := th22 hM (fun _ h => h) hωcf hf hdomf hrngM
  have hfn_inc : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f n ∈ FUNCT_1.apply f (ORDINAL1.succ n) := by
    intro n hn
    obtain ⟨X0, hX0⟩ := exists_mem_of_ne_empty hSne
    have ⟨_, hst⟩ := hstep_mem (FUNCT_1.apply f n) (hfnM n hn)
    have ⟨h1, h2⟩ := hst X0 hX0
    rw [hfs n hn]
    exact (mem_ord_isOrdinal hMO (hstep_mem _ (hfnM n hn)).1).1 _ h2 _ h1
  have hrng_ne : RELAT_1.rng f ≠ ∅ := by
    intro h0
    have hmem : FUNCT_1.apply f ∅ ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.2).mpr ⟨∅, hdomf.symm ▸ omega_zero, rfl⟩
    exact not_mem_empty _ (h0 ▸ hmem)
  have hrng_nomax : ∀ C, C ∈ RELAT_1.rng f → ∃ D, D ∈ RELAT_1.rng f ∧ C ∈ D := by
    intro C hC
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hC
    have hnω : n ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdomf ▸ hn
    refine ⟨FUNCT_1.apply f (ORDINAL1.succ n), ?_, hfn_inc n hnω⟩
    exact (FUNCT_1.def3 hf.2).mpr ⟨ORDINAL1.succ n, hdomf.symm ▸ omega_succ hnω, rfl⟩
  have ⟨hBO, hBlim, hBinf⟩ := th3 hMO hrngM hrng_ne hrng_nomax
  have hB_meet : B ∈ SETFAM_1.meet S := by
    refine (SETFAM_1.def1 hSne).mpr ?_
    intro X hXS
    have hXM := (ZFMISC_1.def1 M X).mp (hS X hXS)
    refine (hclub X hXS).1 B hBO hBlim hBinf hBM ?_
    have h1 : ORDINAL2.sup (X ∩ B) ⊆ B :=
      ORDINAL2.th20 hBO (fun C _ hC => ((XBOOLE_0.def4 X B C).mp hC).2)
    have h2 : B ⊆ ORDINAL2.sup (X ∩ B) := by
      intro C hCB
      have hCO := mem_ord_isOrdinal hBO hCB
      obtain ⟨D, hDO, hDrng, hCD⟩ := ORDINAL2.th21 hCO hCB
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hDrng
      have hnω : n ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdomf ▸ hn
      have hfnM_n := hfnM n hnω
      have hL := th9 hMO hMlim hXM (hclub X hXS).2 hfnM_n
      have hLstep := (hstep_mem (FUNCT_1.apply f n) hfnM_n).2 X hXS
      have hfsn_in_B : FUNCT_1.apply f (ORDINAL1.succ n) ∈ B :=
        ORDINAL2.th19 (mem_ord_isOrdinal hMO (hfnM _ (omega_succ hnω)))
          ((FUNCT_1.def3 hf.2).mpr ⟨ORDINAL1.succ n, hdomf.symm ▸ omega_succ hnω, rfl⟩)
      have hLB : LBound M (FUNCT_1.apply f n) X ∈ B :=
        hBO.1 _ hfsn_in_B _ (hfs n hnω ▸ hLstep.2)
      have hLO := mem_ord_isOrdinal hBO hLB
      have hCL : C ∈ LBound M (FUNCT_1.apply f n) X := by
        rcases (ord_sub_iff hCO hDO).mp hCD with h | rfl
        · exact hLO.1 _ hL.2 _ h
        · exact hL.2
      have hLsup : LBound M (FUNCT_1.apply f n) X ∈ ORDINAL2.sup (X ∩ B) :=
        ORDINAL2.th19 hLO ((XBOOLE_0.def4 X B _).mpr ⟨hL.1, hLB⟩)
      exact (ORDINAL2.sup_isOrdinal _).1 _ hLsup _ hCL
    exact (XBOOLE_0.def10).mpr ⟨h1, h2⟩
  have hB1B : B1 ∈ B := by
    have h0rng : B1 ∈ RELAT_1.rng f :=
      hf0 ▸ (FUNCT_1.def3 hf.2).mpr ⟨∅, hdomf.symm ▸ omega_zero, rfl⟩
    exact ORDINAL2.th19 (mem_ord_isOrdinal hMO hB1M) h0rng
  exact ⟨B, hB_meet, hBO.1 B1 hB1B⟩

/-- `CARD_LAR:24` (`Th24`): `omega ∈ cf M ∧ X is unbounded → ∀ B1 ∈ M, ∃ B ∈ M, B1 ∈ B ∧ B ∈ limpoints X`. -/
theorem th24 {M X B1 : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hXM : X ⊆ M)
    (hωcf : (ORDINAL1.omega : TarskiSet.{u}) ∈ CARD_5.cf M)
    (hunb : isUnbounded M X) (hB1M : B1 ∈ M) :
    ∃ B, B ∈ M ∧ B1 ∈ B ∧ B ∈ limpoints M X := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  obtain ⟨f, hf, hdomf, hf0, hfs⟩ := iterOmega B1 (fun C => LBound M C X)
  have hfnM : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f n ∈ M := by
    intro n hn
    refine ORDINAL1.sch_TransfiniteInd (P := fun m => m ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f m ∈ M) ?_
      n (mem_ord_isOrdinal omega_isOrd hn) hn
    intro m _ hIH hmω
    by_cases h0 : m = ∅
    · subst h0; rw [hf0]; exact hB1M
    · obtain ⟨p, _, rfl⟩ := natural_succ_of_ne_empty hmω h0
      have hpω := omega_isOrd.1 _ hmω _ (ORDINAL1.th6 p)
      rw [hfs p hpω]
      exact hXM _ (th9 hMO hMlim hXM hunb (hIH p (ORDINAL1.th6 p) hpω)).1
  have hrngM : RELAT_1.rng f ⊆ M := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact hfnM n (hdomf ▸ hn)
  let B := ORDINAL2.sup (RELAT_1.rng f)
  have hBM : B ∈ M := th22 hM (fun _ h => h) hωcf hf hdomf hrngM
  have hfn_inc : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) → FUNCT_1.apply f n ∈ FUNCT_1.apply f (ORDINAL1.succ n) := by
    intro n hn
    rw [hfs n hn]
    exact (th9 hMO hMlim hXM hunb (hfnM n hn)).2
  have hrng_ne : RELAT_1.rng f ≠ ∅ := by
    intro h0
    have hmem : FUNCT_1.apply f ∅ ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.2).mpr ⟨∅, hdomf.symm ▸ omega_zero, rfl⟩
    exact not_mem_empty _ (h0 ▸ hmem)
  have hrng_nomax : ∀ C, C ∈ RELAT_1.rng f → ∃ D, D ∈ RELAT_1.rng f ∧ C ∈ D := by
    intro C hC
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hC
    have hnω : n ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdomf ▸ hn
    refine ⟨FUNCT_1.apply f (ORDINAL1.succ n), ?_, hfn_inc n hnω⟩
    exact (FUNCT_1.def3 hf.2).mpr ⟨ORDINAL1.succ n, hdomf.symm ▸ omega_succ hnω, rfl⟩
  have ⟨hBO, hBlim, hBinf⟩ := th3 hMO hrngM hrng_ne hrng_nomax
  have hB1B : B1 ∈ B := by
    have h0rng : B1 ∈ RELAT_1.rng f :=
      hf0 ▸ (FUNCT_1.def3 hf.2).mpr ⟨∅, hdomf.symm ▸ omega_zero, rfl⟩
    exact ORDINAL2.th19 (mem_ord_isOrdinal hMO hB1M) h0rng
  have hsupXB : ORDINAL2.sup (X ∩ B) = B := by
    have h1 : ORDINAL2.sup (X ∩ B) ⊆ B :=
      ORDINAL2.th20 hBO (fun C _ hC => ((XBOOLE_0.def4 X B C).mp hC).2)
    have h2 : B ⊆ ORDINAL2.sup (X ∩ B) := by
      intro C hCB
      have hCO := mem_ord_isOrdinal hBO hCB
      obtain ⟨D, hDO, hDrng, hCD⟩ := ORDINAL2.th21 hCO hCB
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hDrng
      have hnω : n ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdomf ▸ hn
      have hsnω := omega_succ hnω
      have hfsnX : FUNCT_1.apply f (ORDINAL1.succ n) ∈ X := by
        rw [hfs n hnω]
        exact (th9 hMO hMlim hXM hunb (hfnM n hnω)).1
      have hfsnB : FUNCT_1.apply f (ORDINAL1.succ n) ∈ B :=
        ORDINAL2.th19 (mem_ord_isOrdinal hMO (hfnM _ hsnω))
          ((FUNCT_1.def3 hf.2).mpr ⟨ORDINAL1.succ n, hdomf.symm ▸ hsnω, rfl⟩)
      have hfsnO := mem_ord_isOrdinal hBO hfsnB
      have hC_in : C ∈ FUNCT_1.apply f (ORDINAL1.succ n) := by
        rcases (ord_sub_iff hCO hDO).mp hCD with h | rfl
        · exact hfsnO.1 _ (hfn_inc n hnω) _ h
        · exact hfn_inc n hnω
      have hsup_mem : FUNCT_1.apply f (ORDINAL1.succ n) ∈ ORDINAL2.sup (X ∩ B) :=
        ORDINAL2.th19 hfsnO ((XBOOLE_0.def4 X B _).mpr ⟨hfsnX, hfsnB⟩)
      exact (ORDINAL2.sup_isOrdinal _).1 _ hsup_mem _ hC_in
    exact (XBOOLE_0.def10).mpr ⟨h1, h2⟩
  exact ⟨B, hBM, hB1B, mem_limpoints.mpr ⟨hBM, hBO, hBinf, hBlim, hsupXB⟩⟩

/-- `CARD_LAR:25` (unlabeled): `omega ∈ cf M ∧ X is unbounded → limpoints X is unbounded`. -/
theorem th25 {M X : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hXM : X ⊆ M)
    (hωcf : (ORDINAL1.omega : TarskiSet.{u}) ∈ CARD_5.cf M)
    (hunb : isUnbounded M X) : isUnbounded M (limpoints M X) := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  rw [th6 hMO (limpoints_subset M X)]
  intro B1 hB1M
  obtain ⟨B, hBM, hB1B, hBlim⟩ := th24 hM hXM hωcf hunb hB1M
  exact ⟨B, hBlim, (mem_ord_isOrdinal hMO hBM).1 B1 hB1B⟩

/-- Set of regular infinite cardinals below `M`: `{ N ∈ M | N is cardinal infinite ∧ N is regular }`. -/
noncomputable def regularCardinalsBelow (M : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M
    (fun N => CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧ CARD_5.isRegular N))

theorem mem_regularCardinalsBelow {M N : TarskiSet.{u}} :
    N ∈ regularCardinalsBelow M ↔ N ∈ M ∧ CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧ CARD_5.isRegular N :=
  Classical.choose_spec (XBOOLE_0.sch_separation M
    (fun N => CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧ CARD_5.isRegular N)) N

/-- Set of strongly inaccessible infinite cardinals below `M`. -/
noncomputable def stronglyInaccessibleBelow (M : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M
    (fun N => CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧ CARD_FIL.isStronglyInaccessible N))

theorem mem_stronglyInaccessibleBelow {M N : TarskiSet.{u}} :
    N ∈ stronglyInaccessibleBelow M ↔ N ∈ M ∧ CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧
      CARD_FIL.isStronglyInaccessible N :=
  Classical.choose_spec (XBOOLE_0.sch_separation M
    (fun N => CARD_1.isCardinal N ∧ ¬ FINSET_1.isFinite N ∧ CARD_FIL.isStronglyInaccessible N)) N

/-- `CARD_LAR:def 10` (`Def10`): `M is Mahlo`. -/
def isMahlo (M : TarskiSet.{u}) : Prop :=
  isStationaryIn (regularCardinalsBelow M) M

/-- `CARD_LAR:def 11` (`Def11`): `M is strongly_Mahlo`. -/
def isStronglyMahlo (M : TarskiSet.{u}) : Prop :=
  isStationaryIn (stronglyInaccessibleBelow M) M

/-- `CARD_LAR:26` (`Th26`): `M is strongly_Mahlo → M is Mahlo`. -/
theorem th26 {M : TarskiSet.{u}} (h : isStronglyMahlo M) : isMahlo M := by
  refine th14 h ?_ (fun _ hx => (mem_regularCardinalsBelow.mp hx).1)
  intro N hN
  have ⟨hNM, hNC, hNinf, hNsi⟩ := mem_stronglyInaccessibleBelow.mp hN
  exact mem_regularCardinalsBelow.mpr ⟨hNM, hNC, hNinf, hNsi.1⟩

/-- `CARD_LAR:27` (`Th27`): `M is Mahlo → M is regular`. -/
theorem th27 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hMahlo : isMahlo M) : CARD_5.isRegular M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  unfold CARD_5.isRegular
  refine Classical.byContradiction fun hne => ?_
  have hcfC := CARD_5.cf_isCardinal hM.1
  have hcfO := CARD_1.cardinal_isOrdinal hcfC
  have hcf_in : CARD_5.cf M ∈ M :=
    ((ord_sub_iff hcfO hMO).mp (CARD_5.cf_subset hM.1)).resolve_right hne
  have hcof : ORDINAL2.isCofinalWith M (CARD_5.cf M) := (CARD_5.def1 hM.1).1
  obtain ⟨phi, hphi_seq, hphi_dom, hphi_rng, _, hphi_sup⟩ := hcof
  have hX_sub : RELAT_1.rng phi ⊆ M := hphi_rng
  have hX_unb : isUnbounded M (RELAT_1.rng phi) := hphi_sup.symm
  by_cases hlbd : isBounded M (limpoints M (RELAT_1.rng phi))
  · obtain ⟨B1, _, S, hS_iff, hS_club⟩ := th19 hMO hMlim hX_sub hX_unb hlbd
    have hSA : S ⊆ M := hS_club.1.1
    have ⟨hScl, hSunb⟩ := (th1 hSA).mp hS_club
    have hne_inter := hMahlo.2 S hSA hScl hSunb
    obtain ⟨N, hN⟩ := exists_mem_of_ne_empty hne_inter
    have ⟨hNreg, hNS⟩ := (XBOOLE_0.def4 _ S N).mp hN
    have ⟨_, hNC, hNinf, _⟩ := mem_regularCardinalsBelow.mp hNreg
    have hNlim := reg_cardinal_infinite_limit_ordinal hNC hNinf
    obtain ⟨B2, _, _, _, hNeq⟩ := (hS_iff N).mp hNS
    have hB2inN : B2 ∈ N := hNeq ▸ ORDINAL1.th6 B2
    have hsB2inN : ORDINAL1.succ B2 ∈ N := succ_mem_limit (CARD_1.cardinal_isOrdinal hNC) hNlim hB2inN
    rw [← hNeq] at hsB2inN
    exact ORDINAL1.th5 hsB2inN (fun _ hx => hx)
  · have hunb_lim : isUnbounded M (limpoints M (RELAT_1.rng phi)) := Classical.not_not.mp hlbd
    have hscf_in : ORDINAL1.succ (CARD_5.cf M) ∈ M := succ_mem_limit hMO hMlim hcf_in
    have ⟨hclY, hunbY⟩ := th11 hMO hMlim (limpoints_subset M _) hscf_in th18 hunb_lim
    have hYM : limpoints M (RELAT_1.rng phi) \ ORDINAL1.succ (CARD_5.cf M) ⊆ M :=
      fun x hx => limpoints_subset M _ x ((XBOOLE_0.def5 _ _ x).mp hx).1
    have hne_inter := hMahlo.2 _ hYM hclY hunbY
    obtain ⟨N, hN⟩ := exists_mem_of_ne_empty hne_inter
    have ⟨hNreg, hNY⟩ := (XBOOLE_0.def4 _ _ N).mp hN
    have ⟨_, hNC, hNinf, hNisreg⟩ := mem_regularCardinalsBelow.mp hNreg
    have ⟨hNlim, hNnot⟩ := (XBOOLE_0.def5 _ _ N).mp hNY
    have hsupXN : ORDINAL2.sup (RELAT_1.rng phi ∩ N) = N := (mem_limpoints.mp hNlim).2.2.2.2
    have hN_sub_cf : CARD_5.cf N ⊆ CARD_1.card (RELAT_1.rng phi ∩ N) :=
      th20 ⟨hNC, hNinf⟩ (fun x hx => ((XBOOLE_0.def4 _ N x).mp hx).2) hsupXN
    have hcard_le1 : CARD_1.card (RELAT_1.rng phi ∩ N) ⊆ CARD_1.card (RELAT_1.rng phi) :=
      CARD_1.th11 (fun x hx => ((XBOOLE_0.def4 _ N x).mp hx).1)
    have hcard_le2 : CARD_1.card (RELAT_1.rng phi) ⊆ CARD_5.cf M := by
      have h1 := card_rng_sub_dom hphi_seq.1.1
      rwa [hphi_dom, CARD_1.card_of_cardinal hcfC] at h1
    have hN_le_cfM : N ⊆ CARD_5.cf M := by
      intro x hx
      exact hcard_le2 x (hcard_le1 x (hN_sub_cf x (hNisreg.symm ▸ hx)))
    have hN_in_scf : N ∈ ORDINAL1.succ (CARD_5.cf M) := by
      rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal hNC) hcfO).mp hN_le_cfM with h | rfl
      · exact (ORDINAL1.th8 N _).mpr (Or.inl h)
      · exact ORDINAL1.th6 _
    exact hNnot hN_in_scf

/-- `CARD_LAR:28` (`Th28`): `M is Mahlo → M is limit_cardinal`. -/
theorem th28 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hMahlo : isMahlo M) : CARD_1.isLimitCardinal M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  rintro ⟨K, hKC, hMeq⟩
  have hKM : K ∈ M := hMeq ▸ CARD_1.th18 (CARD_1.cardinal_isOrdinal hKC)
  have hsKM : ORDINAL1.succ K ∈ M := succ_mem_limit hMO hMlim hKM
  have ⟨hcl, hunb⟩ := th12 hMO hMlim hsKM
  have hsub : M \ ORDINAL1.succ K ⊆ M := fun x hx => ((XBOOLE_0.def5 M _ x).mp hx).1
  obtain ⟨N, hN⟩ := exists_mem_of_ne_empty (hMahlo.2 _ hsub hcl hunb)
  have ⟨hNreg, hNdiff⟩ := (XBOOLE_0.def4 _ _ N).mp hN
  have ⟨hNM, hNC, _, _⟩ := mem_regularCardinalsBelow.mp hNreg
  have hNnot := ((XBOOLE_0.def5 M _ N).mp hNdiff).2
  have hNK : N ⊆ K := by
    refine Classical.byContradiction fun hns => ?_
    have hKN : K ∈ N := (ord_not_sub_iff_mem (CARD_1.cardinal_isOrdinal hNC) (CARD_1.cardinal_isOrdinal hKC)).mp hns
    have hle : CARD_1.nextcard K ⊆ N := (Classical.choose_spec (CARD_1.nextcard_exists K)).2.2 N hNC (by rw [CARD_1.card_of_cardinal hKC]; exact hKN)
    rw [← hMeq] at hle
    exact ORDINAL1.th5 hNM hle
  have hN_in_sK : N ∈ ORDINAL1.succ K := by
    rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal hNC) (CARD_1.cardinal_isOrdinal hKC)).mp hNK with h | rfl
    · exact (ORDINAL1.th8 N K).mpr (Or.inl h)
    · exact ORDINAL1.th6 N
  exact hNnot hN_in_sK

/-- `CARD_LAR:29` (unlabeled): `M is Mahlo → M is inaccessible`. -/
theorem th29 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hMahlo : isMahlo M) : CARD_FIL.isInaccessible M :=
  ⟨th27 hM hMahlo, th28 hM hMahlo⟩

/-- `CARD_LAR:30` (`Th30`): `M is strongly_Mahlo → M is strong_limit`. -/
theorem th30 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSM : isStronglyMahlo M) : CARD_FIL.isStrongLimit M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  intro K hKC hKM
  have hsKM : ORDINAL1.succ K ∈ M := succ_mem_limit hMO hMlim hKM
  have ⟨hcl, hunb⟩ := th12 hMO hMlim hsKM
  have hsub : M \ ORDINAL1.succ K ⊆ M := fun x hx => ((XBOOLE_0.def5 M _ x).mp hx).1
  obtain ⟨N, hN⟩ := exists_mem_of_ne_empty (hSM.2 _ hsub hcl hunb)
  have ⟨hNsi, hNdiff⟩ := (XBOOLE_0.def4 _ _ N).mp hN
  have ⟨hNM, hNC, _, hNstrong⟩ := mem_stronglyInaccessibleBelow.mp hNsi
  have hNnot := ((XBOOLE_0.def5 M _ N).mp hNdiff).2
  have hKN : K ∈ N := by
    rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal hKC) (CARD_1.cardinal_isOrdinal hNC) with h | rfl | h
    · exact h
    · exact False.elim (hNnot (ORDINAL1.th6 K))
    · exact False.elim (hNnot ((ORDINAL1.th8 N K).mpr (Or.inl h)))
  have hexpN : CARD_2.cardExp CARD_1.num2 K ∈ N := hNstrong.2 K hKC hKN
  exact hMO.1 N hNM _ hexpN

/-- `CARD_LAR:31` (unlabeled): `M is strongly_Mahlo → M is strongly_inaccessible`. -/
theorem th31 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSM : isStronglyMahlo M) : CARD_FIL.isStronglyInaccessible M :=
  ⟨th27 hM (th26 hSM), th30 hM hSM⟩

-- ============================================================================
-- Proof that strongly inaccessible is a model of ZF (Th32-Th38)
-- ============================================================================

/-- `CARD_LAR:32` (`Th32`): union of a set dominated by its cardinal members is a cardinal. -/
theorem th32 {X : TarskiSet.{u}}
    (hdom : ∀ x, x ∈ X → ∃ y, y ∈ X ∧ x ⊆ y ∧ CARD_1.isCardinal y) :
    CARD_1.isCardinal (TARSKI.union X) := by
  obtain ⟨C, hCmem⟩ := XBOOLE_0.sch_separation X (fun y => CARD_1.isCardinal y)
  have hunion_eq : TARSKI.union X = TARSKI.union C := by
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨x, hzx, hxX⟩ := (TARSKI.def4 X z).mp hz
      obtain ⟨y, hyX, hxy, hyC⟩ := hdom x hxX
      exact (TARSKI.def4 C z).mpr ⟨y, hxy z hzx, (hCmem y).mpr ⟨hyX, hyC⟩⟩
    · intro hz
      obtain ⟨y, hzy, hyC⟩ := (TARSKI.def4 C z).mp hz
      exact (TARSKI.def4 X z).mpr ⟨y, hzy, ((hCmem y).mp hyC).1⟩
  rw [hunion_eq]
  have hUord : ORDINAL1.isOrdinal (TARSKI.union C) :=
    ORDINAL1.th23 (fun y hy => CARD_1.cardinal_isOrdinal ((hCmem y).mp hy).2)
  have hcard_le : CARD_1.card (TARSKI.union C) ⊆ TARSKI.union C := CARD_1.th8 hUord
  have hcard_ge : TARSKI.union C ⊆ CARD_1.card (TARSKI.union C) := by
    intro z hz
    obtain ⟨y, hzy, hyC⟩ := (TARSKI.def4 C z).mp hz
    have hyCard := ((hCmem y).mp hyC).2
    have hy_sub : y ⊆ TARSKI.union C := fun w hw => (TARSKI.def4 C w).mpr ⟨y, hw, hyC⟩
    have hcy : CARD_1.card y ⊆ CARD_1.card (TARSKI.union C) := CARD_1.th11 hy_sub
    rw [CARD_1.card_of_cardinal hyCard] at hcy
    exact hcy z hzy
  have heq : TARSKI.union C = CARD_1.card (TARSKI.union C) := (XBOOLE_0.def10).mpr ⟨hcard_ge, hcard_le⟩
  rw [heq]
  exact CARD_1.card_isCardinal _

/-- `CARD_LAR:33` (`Th33`): `card X ∈ cf M ∧ (∀ Y ∈ X, card Y ∈ M) → card (union X) ∈ M`. -/
theorem th33 {M X : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hXcard : CARD_1.card X ∈ CARD_5.cf M)
    (hYcard : ∀ Y, Y ∈ X → CARD_1.card Y ∈ M) :
    CARD_1.card (TARSKI.union X) ∈ M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hcfO := CARD_1.cardinal_isOrdinal (CARD_5.cf_isCardinal hM.1)
  obtain ⟨S, hSmem, hScard⟩ := card_image_sub (X := X) CARD_1.card
  have hSM : S ⊆ M := by
    intro s hs; obtain ⟨Y, hYX, rfl⟩ := (hSmem s).mp hs; exact hYcard Y hYX
  have hScard_in : CARD_1.card S ∈ CARD_5.cf M := by
    rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal S))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))).mp hScard with h | h
    · exact hcfO.1 _ hXcard _ h
    · exact h ▸ hXcard
  let K := ORDINAL2.sup S
  have hKM : K ∈ M := (CARD_5.th26 hM.1 hSM hScard_in).1
  have hKO := mem_ord_isOrdinal hMO hKM
  have hsurj : ∀ Y, Y ∈ X → Y ≠ (∅ : TarskiSet.{u}) →
      ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = K ∧ Y ⊆ RELAT_1.rng g := by
    intro Y hYX hYne
    have hcY_in_K : CARD_1.card Y ∈ K :=
      ORDINAL2.th19 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)) ((hSmem _).mpr ⟨Y, hYX, rfl⟩)
    have hcY_sub_K : CARD_1.card Y ⊆ K := hKO.1 _ hcY_in_K
    obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hYne
    obtain ⟨Z, hZ⟩ := CARD_1.def2 Y
    let pick : TarskiSet.{u} → TarskiSet.{u} := fun k =>
      if h : ∃ y, y ∈ Y ∧ TARSKI.pair y k ∈ Z then Classical.choose h else y0
    obtain ⟨g, hg, hdomg, happg⟩ := FUNCT_1.sch_Lambda K pick
    refine ⟨g, hg, hdomg, ?_⟩
    intro y hy
    obtain ⟨k, hk, hykZ⟩ := hZ.1 y hy
    have hkK : k ∈ K := hcY_sub_K k hk
    have hex : ∃ y', y' ∈ Y ∧ TARSKI.pair y' k ∈ Z := ⟨y, hy, hykZ⟩
    have hchoose_eq : Classical.choose hex = y := (hZ.2.2 _ k y k (Classical.choose_spec hex).2 hykZ).mpr rfl
    have hgy : FUNCT_1.apply g k = y := by
      rw [happg k hkK]; simp only [pick, hex, ↓reduceDIte, hchoose_eq]
    exact (FUNCT_1.def3 hg.2).mpr ⟨k, hdomg.symm ▸ hkK, hgy.symm⟩
  by_cases hU0 : TARSKI.union X = (∅ : TarskiSet.{u})
  · rw [hU0, CARD_1.th27]
    exact zero_mem_of_ne_empty hMO (fun h0 => hM.2 (h0 ▸ FINSET_1.empty_isFinite))
  · obtain ⟨u0, hu0⟩ := exists_mem_of_ne_empty hU0
    let F : TarskiSet.{u} → TarskiSet.{u} := fun p =>
      if h : pfst p ∈ X ∧ pfst p ≠ ∅ then
        FUNCT_1.apply (Classical.choose (hsurj (pfst p) h.1 h.2)) (psnd p)
      else u0
    obtain ⟨H, hH, hdomH, happH⟩ := FUNCT_1.sch_Lambda (ZFMISC_1.product X K) F
    have hUsub : TARSKI.union X ⊆ RELAT_1.rng H := by
      intro z hz
      obtain ⟨Y, hzY, hYX⟩ := (TARSKI.def4 X z).mp hz
      have hYne : Y ≠ ∅ := fun h0 => not_mem_empty z (h0 ▸ hzY)
      have hspec := Classical.choose_spec (hsurj Y hYX hYne)
      obtain ⟨k, hkdom, hgz⟩ := (FUNCT_1.def3 hspec.1.2).mp (hspec.2.2 z hzY)
      have hkK : k ∈ K := hspec.2.1 ▸ hkdom
      have hp : TARSKI.pair Y k ∈ ZFMISC_1.product X K := ZFMISC_1.th87.mpr ⟨hYX, hkK⟩
      refine (FUNCT_1.def3 hH.2).mpr ⟨TARSKI.pair Y k, hdomH.symm ▸ hp, ?_⟩
      rw [happH _ hp]
      simp only [F, pfst_pair, psnd_pair]; rw [dite_eq_left ⟨hYX, hYne⟩]
      exact hgz
    have hc1 : CARD_1.card (TARSKI.union X) ⊆ CARD_1.card (ZFMISC_1.product X K) := by
      have ha := CARD_1.th11 hUsub
      have hb := card_rng_sub_dom hH
      rw [hdomH] at hb
      exact fun x hx => hb x (ha x hx)
    rw [card_product_eq X K] at hc1
    have hcXM : CARD_1.card X ∈ M := CARD_5.cf_subset hM.1 _ hXcard
    have hcKM : CARD_1.card K ∈ M := by
      rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K)) hKO).mp (CARD_1.th8 hKO) with h | h
      · exact hMO.1 K hKM _ h
      · rw [h]; exact hKM
    have hmulM : CARD_2.cardMul (CARD_1.card X) (CARD_1.card K) ∈ M := by
      by_cases hXfin : FINSET_1.isFinite (CARD_1.card X)
      · by_cases hKfin : FINSET_1.isFinite (CARD_1.card K)
        · have hpf : FINSET_1.isFinite (ZFMISC_1.product (CARD_1.card X) (CARD_1.card K)) :=
            FINSET_1.product_isFinite hXfin hKfin
          have hcmf : FINSET_1.isFinite (CARD_2.cardMul (CARD_1.card X) (CARD_1.card K)) := by
            have heq : CARD_2.cardMul (CARD_1.card X) (CARD_1.card K) = CARD_1.card (ZFMISC_1.product (CARD_1.card X) (CARD_1.card K)) := by
              rw [card_product_eq, CARD_1.card_of_cardinal (CARD_1.card_isCardinal X), CARD_1.card_of_cardinal (CARD_1.card_isCardinal K)]
            rw [heq]
            exact CARD_1.th38 (CARD_1.def2 _) hpf
          have hωM := omega_sub_infinite_ord hMO hM.2
          have hmemω := CARD_1.card_finite_mem_omega hcmf
          rw [CARD_1.card_of_cardinal (CARD_2.cardMul_isCardinal _ _)] at hmemω
          exact hωM _ hmemω
        · have hle : CARD_1.card X ⊆ CARD_1.card K := by
            have hωK := omega_sub_infinite_ord (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K)) hKfin
            have hmemω := CARD_1.card_finite_mem_omega hXfin
            rw [CARD_1.card_of_cardinal (CARD_1.card_isCardinal X)] at hmemω
            exact (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K)).1 _ (hωK _ hmemω)
          have hsub := (CARD_4.th17 (CARD_1.card_isCardinal K) (CARD_1.card_isCardinal X) hKfin (Or.inl hle)).2
          rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_2.cardMul_isCardinal _ _))
              (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K))).mp hsub with h | h
          · exact hMO.1 _ hcKM _ h
          · rw [h]; exact hcKM
      · rcases ORDINAL1.th16 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K))
            (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) with hKX | hXK
        · have hsub := (CARD_4.th17 (CARD_1.card_isCardinal X) (CARD_1.card_isCardinal K) hXfin (Or.inl hKX)).1
          rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_2.cardMul_isCardinal _ _))
              (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))).mp hsub with h | h
          · exact hMO.1 _ hcXM _ h
          · rw [h]; exact hcXM
        · have hKinf : ¬ FINSET_1.isFinite (CARD_1.card K) := fun hKf =>
            hXfin (FINSET_1.th1 ((CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K)).1 _ hXK) hKf)
          have hsub := (CARD_4.th17 (CARD_1.card_isCardinal K) (CARD_1.card_isCardinal X) hKinf (Or.inr hXK)).2
          rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_2.cardMul_isCardinal _ _))
              (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal K))).mp hsub with h | h
          · exact hMO.1 _ hcKM _ h
          · rw [h]; exact hcKM
    rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_2.cardMul_isCardinal _ _))).mp hc1 with h | h
    · exact hMO.1 _ hmulM _ h
    · rw [h]; exact hmulM

/-- `CARD_LAR:34` (`Th34`): `M is strongly_inaccessible ∧ A ∈ M → card (Rank A) ∈ M`. -/
theorem th34 {M A : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSI : CARD_FIL.isStronglyInaccessible M) (hAM : A ∈ M) :
    CARD_1.card (CLASSES1.Rank A) ∈ M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hAO := mem_ord_isOrdinal hMO hAM
  refine ORDINAL1.sch_TransfiniteInd (P := fun B => B ∈ M → CARD_1.card (CLASSES1.Rank B) ∈ M) ?_ A hAO hAM
  intro B hBO hIH hBM
  by_cases h0 : B = (∅ : TarskiSet.{u})
  · subst h0
    rw [CLASSES1.th29, CARD_1.th27]
    exact zero_mem_of_ne_empty hMO (fun h => hM.2 (h ▸ FINSET_1.empty_isFinite))
  · by_cases hlim : ORDINAL1.isLimitOrdinal B
    · obtain ⟨F, hFmem, hFcard⟩ := card_image_sub (X := B) CLASSES1.Rank
      have hRank_eq : CLASSES1.Rank B = TARSKI.union F := by
        apply TARSKI.th1; intro x
        rw [CLASSES1.th31 hBO h0 hlim x, TARSKI.def4]
        constructor
        · rintro ⟨C, _, hCB, hxC⟩
          exact ⟨CLASSES1.Rank C, hxC, (hFmem _).mpr ⟨C, hCB, rfl⟩⟩
        · rintro ⟨Y, hxY, hYF⟩
          obtain ⟨C, hCB, rfl⟩ := (hFmem Y).mp hYF
          exact ⟨C, mem_ord_isOrdinal hBO hCB, hCB, hxY⟩
      rw [hRank_eq]
      have hFcard_in : CARD_1.card F ∈ CARD_5.cf M := by
        rw [hSI.1]
        have hcB_le : CARD_1.card B ⊆ B := CARD_1.th8 hBO
        have hcF_le : CARD_1.card F ⊆ B := fun x hx => hcB_le x (hFcard x hx)
        rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal F)) hBO).mp hcF_le with h | h
        · exact hMO.1 B hBM _ h
        · exact h ▸ hBM
      refine th33 hM hFcard_in ?_
      intro Y hYF
      obtain ⟨C, hCB, rfl⟩ := (hFmem Y).mp hYF
      exact hIH C hCB (hMO.1 B hBM C hCB)
    · obtain ⟨C, hCO, rfl⟩ := (ORDINAL1.th29 hBO).mp hlim
      rw [CLASSES1.th30 hCO, ← CARD_2.th31]
      have hC_in_sC : C ∈ ORDINAL1.succ C := ORDINAL1.th6 C
      have hCM : C ∈ M := hMO.1 _ hBM _ hC_in_sC
      exact hSI.2 (CARD_1.card (CLASSES1.Rank C)) (CARD_1.card_isCardinal _) (hIH C hC_in_sC hCM)

/-- `CARD_LAR:35` (`Th35`): `M is strongly_inaccessible → card (Rank M) = M`. -/
theorem th35 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSI : CARD_FIL.isStronglyInaccessible M) :
    CARD_1.card (CLASSES1.Rank M) = M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMne : M ≠ (∅ : TarskiSet.{u}) := fun h0 => hM.2 (h0 ▸ FINSET_1.empty_isFinite)
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  have h1 : M ⊆ CARD_1.card (CLASSES1.Rank M) := by
    have h := CARD_1.th11 (CLASSES1.th38 hMO)
    rwa [CARD_1.card_of_cardinal hM.1] at h
  have h2 : CARD_1.card (CLASSES1.Rank M) ⊆ M := by
    have hsurj : ∀ A, A ∈ M → CLASSES1.Rank A ≠ ∅ →
        ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = M ∧ CLASSES1.Rank A ⊆ RELAT_1.rng g := by
      intro A hAM hRne
      obtain ⟨r0, hr0⟩ := exists_mem_of_ne_empty hRne
      have hcM : CARD_1.card (CLASSES1.Rank A) ∈ M := th34 hM hSI hAM
      have hcSub : CARD_1.card (CLASSES1.Rank A) ⊆ M := hMO.1 _ hcM
      obtain ⟨Z, hZ⟩ := CARD_1.def2 (CLASSES1.Rank A)
      let pick : TarskiSet.{u} → TarskiSet.{u} := fun k =>
        if h : ∃ y, y ∈ CLASSES1.Rank A ∧ TARSKI.pair y k ∈ Z then Classical.choose h else r0
      obtain ⟨g, hg, hdomg, happg⟩ := FUNCT_1.sch_Lambda M pick
      refine ⟨g, hg, hdomg, ?_⟩
      intro y hy
      obtain ⟨k, hk, hykZ⟩ := hZ.1 y hy
      have hkM : k ∈ M := hcSub k hk
      have hex : ∃ y', y' ∈ CLASSES1.Rank A ∧ TARSKI.pair y' k ∈ Z := ⟨y, hy, hykZ⟩
      have hchoose_eq : Classical.choose hex = y := (hZ.2.2 _ k y k (Classical.choose_spec hex).2 hykZ).mpr rfl
      have hgy : FUNCT_1.apply g k = y := by
        rw [happg k hkM]; simp only [pick, hex, ↓reduceDIte, hchoose_eq]
      exact (FUNCT_1.def3 hg.2).mpr ⟨k, hdomg.symm ▸ hkM, hgy.symm⟩
    have hRMne : CLASSES1.Rank M ≠ ∅ := by
      intro h0
      exact not_mem_empty ∅ (h0 ▸ CLASSES1.th38 hMO ∅ (zero_mem_of_ne_empty hMO hMne))
    obtain ⟨u0, hu0⟩ := exists_mem_of_ne_empty hRMne
    let F : TarskiSet.{u} → TarskiSet.{u} := fun p =>
      if h : pfst p ∈ M ∧ CLASSES1.Rank (pfst p) ≠ ∅ then
        FUNCT_1.apply (Classical.choose (hsurj (pfst p) h.1 h.2)) (psnd p)
      else u0
    obtain ⟨H, hH, hdomH, happH⟩ := FUNCT_1.sch_Lambda (ZFMISC_1.product M M) F
    have hRMsub : CLASSES1.Rank M ⊆ RELAT_1.rng H := by
      intro x hx
      obtain ⟨A, _, hAM, hxA⟩ := (CLASSES1.th31 hMO hMne hMlim x).mp hx
      have hRne : CLASSES1.Rank A ≠ ∅ := fun h0 => not_mem_empty x (h0 ▸ hxA)
      have hspec := Classical.choose_spec (hsurj A hAM hRne)
      obtain ⟨k, hkdom, hgx⟩ := (FUNCT_1.def3 hspec.1.2).mp (hspec.2.2 x hxA)
      have hkM : k ∈ M := hspec.2.1 ▸ hkdom
      have hp : TARSKI.pair A k ∈ ZFMISC_1.product M M := ZFMISC_1.th87.mpr ⟨hAM, hkM⟩
      refine (FUNCT_1.def3 hH.2).mpr ⟨TARSKI.pair A k, hdomH.symm ▸ hp, ?_⟩
      rw [happH _ hp]
      simp only [F, pfst_pair, psnd_pair]; rw [dite_eq_left ⟨hAM, hRne⟩]
      exact hgx
    have hc1 : CARD_1.card (CLASSES1.Rank M) ⊆ CARD_1.card (ZFMISC_1.product M M) := by
      have ha := CARD_1.th11 hRMsub
      have hb := card_rng_sub_dom hH
      rw [hdomH] at hb
      exact fun x hx => hb x (ha x hx)
    rw [card_product_eq M M, CARD_1.card_of_cardinal hM.1, CARD_4.th15 hM.1 hM.2] at hc1
    exact hc1
  exact (XBOOLE_0.def10).mpr ⟨h2, h1⟩

/-- `CARD_LAR:36` (`Th36`): `M is strongly_inaccessible → Rank M is Tarski`. -/
theorem th36 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSI : CARD_FIL.isStronglyInaccessible M) :
    CLASSES1.isTarski (CLASSES1.Rank M) := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMne : M ≠ (∅ : TarskiSet.{u}) := fun h0 => hM.2 (h0 ▸ FINSET_1.empty_isFinite)
  have hMlim := reg_cardinal_infinite_limit_ordinal hM.1 hM.2
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hYX
    exact CLASSES1.th41 hMO hYX hX
  · intro X hX
    obtain ⟨A, hAO, hAM, hXA⟩ := (CLASSES1.th31 hMO hMne hMlim X).mp hX
    have hbool : ZFMISC_1.bool X ∈ CLASSES1.Rank (ORDINAL1.succ A) := (CLASSES1.th42 hAO).mp hXA
    have hsAM : ORDINAL1.succ A ∈ M := succ_mem_limit hMO hMlim hAM
    exact (CLASSES1.th31 hMO hMne hMlim _).mpr ⟨ORDINAL1.succ A, ORDINAL1.th17 hAO, hsAM, hbool⟩
  · intro X hXsub
    by_cases heq : TARSKI.are_equipotent X (CLASSES1.Rank M)
    · exact Or.inl heq
    · right
      have hneq : ¬ TARSKI.are_equipotent X (CLASSES1.Rank M) := heq
      have hcRM : CARD_1.card (CLASSES1.Rank M) = M := th35 hM hSI
      have hcX_le : CARD_1.card X ⊆ M := hcRM ▸ CARD_1.th11 hXsub
      have hcX_ne : CARD_1.card X ≠ M := by
        intro heq'
        exact hneq ((CARD_1.th5 X (CLASSES1.Rank M)).mpr (heq'.trans hcRM.symm))
      have hcX_in : CARD_1.card X ∈ CARD_5.cf M := by
        rw [hSI.1]
        exact ((ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hMO).mp hcX_le).resolve_right hcX_ne
      let rk : TarskiSet.{u} → TarskiSet.{u} := fun x =>
        if h : ∃ A, A ∈ M ∧ x ∈ CLASSES1.Rank A then Classical.choose h else ∅
      obtain ⟨S, hSmem, hScard⟩ := card_image_sub (X := X) rk
      have hSM : S ⊆ M := by
        intro s hs
        obtain ⟨x, hxX, rfl⟩ := (hSmem s).mp hs
        obtain ⟨A, _, hAM, hxA⟩ := (CLASSES1.th31 hMO hMne hMlim x).mp (hXsub x hxX)
        have hex : ∃ A, A ∈ M ∧ x ∈ CLASSES1.Rank A := ⟨A, hAM, hxA⟩
        simp only [rk, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
      have hScard_in : CARD_1.card S ∈ CARD_5.cf M := by
        have hcfO := CARD_1.cardinal_isOrdinal (CARD_5.cf_isCardinal hM.1)
        rcases (ord_sub_iff (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal S))
            (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))).mp hScard with h | h
        · exact hcfO.1 _ hcX_in _ h
        · rw [h]; exact hcX_in
      let A := ORDINAL2.sup S
      have hAM : A ∈ M := (CARD_5.th26 hM.1 hSM hScard_in).1
      have hAO := mem_ord_isOrdinal hMO hAM
      have hX_in_RA : X ⊆ CLASSES1.Rank A := by
        intro x hxX
        obtain ⟨B0, _, hB0M, hxB0⟩ := (CLASSES1.th31 hMO hMne hMlim x).mp (hXsub x hxX)
        have hex : ∃ B, B ∈ M ∧ x ∈ CLASSES1.Rank B := ⟨B0, hB0M, hxB0⟩
        have hspec := Classical.choose_spec hex
        have hrk_eq : rk x = Classical.choose hex := dite_eq_left hex
        have hBM : Classical.choose hex ∈ M := hspec.1
        have hBO := mem_ord_isOrdinal hMO hBM
        have hBinA : Classical.choose hex ∈ A :=
          ORDINAL2.th19 hBO ((hSmem _).mpr ⟨x, hxX, hrk_eq.symm⟩)
        exact (CLASSES1.th37 hBO hAO).mp (hAO.1 _ hBinA) x hspec.2
      have hX_in_sA : X ∈ CLASSES1.Rank (ORDINAL1.succ A) := (CLASSES1.th32 hAO).mp hX_in_RA
      exact (CLASSES1.th31 hMO hMne hMlim X).mpr ⟨ORDINAL1.succ A, ORDINAL1.th17 hAO, succ_mem_limit hMO hMlim hAM, hX_in_sA⟩

/-- `CARD_LAR:37` (`Th37`): `A` nonempty ordinal → `Rank A` is nonempty. -/
theorem th37 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) : CLASSES1.Rank A ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have h0inA : (∅ : TarskiSet.{u}) ∈ A := zero_mem_of_ne_empty hA hne
  exact not_mem_empty ∅ (h0 ▸ CLASSES1.th38 hA ∅ h0inA)

/-- `CARD_LAR` registration 6: `Rank A -> non empty` for nonempty ordinal `A`. -/
theorem reg_Rank_nonempty {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) : CLASSES1.Rank A ≠ (∅ : TarskiSet.{u}) :=
  th37 hA hne

/-- `CARD_LAR:38` (unlabeled): `M is strongly_inaccessible → Rank M is Universe`. -/
theorem th38 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hSI : CARD_FIL.isStronglyInaccessible M) :
    CLASSES2.isUniverse (CLASSES1.Rank M) := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hMne : M ≠ (∅ : TarskiSet.{u}) := fun h0 => hM.2 (h0 ▸ FINSET_1.empty_isFinite)
  exact ⟨⟨CLASSES1.Rank_isEpsilonTransitive hMO, th36 hM hSI⟩, th37 hMO hMne⟩

end CARD_LAR
