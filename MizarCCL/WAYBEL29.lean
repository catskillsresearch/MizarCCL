module
public import MizarCCL.WAYBEL28

@[expose] public section

/-!
# WAYBEL29 — The Characterization of Continuity of Topologies

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL29
("The Characterization of Continuity of Topologies",
by Grzegorz Bancerek and Adam Naumowicz).
-/

namespace WAYBEL29

universe u

open WAYBEL26 (lam lam_spec lam_apply lam_isFunctionOf)

private theorem funcs_iff {A B f : TarskiSet.{u}} :
    f ∈ FUNCT_2.Funcs A B ↔
      FUNCT_1.isFunction f ∧ RELAT_1.dom f = A ∧ RELAT_1.rng f ⊆ B := by
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨g, hg, rfl, hd, hr⟩
    exact ⟨hg, hd, hr⟩
  · rintro ⟨hg, hd, hr⟩
    exact ⟨f, hg, rfl, hd, hr⟩

private theorem power_funcs {X f : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X T).carrier) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = X ∧ RELAT_1.rng f ⊆ T.carrier := by
  apply funcs_iff.mp
  rwa [YELLOW_1.th28]

private theorem nested_funcs {X Y f : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)).carrier) :
    f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y T.carrier) := by
  have h := power_funcs hf
  refine funcs_iff.mpr ⟨h.1, h.2.1, ?_⟩
  intro y hy
  exact funcs_iff.mpr (power_funcs (h.2.2 y hy))

private theorem inverse_bij {A B f : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hinj : FUNCT_1.isOneToOne f)
    (hon : RELAT_1.rng f = B) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) B A ∧
      ∀ y, y ∈ B → ∃ x, x ∈ A ∧ FUNCT_1.apply f x = y ∧ FUNCT_1.apply (FUNCT_1.inv f) y = x := by
  have hdom := FUNCT_2.functionOf_dom_eq hf hB
  constructor
  · apply FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hf.1.1 hinj)
    · exact (FUNCT_1.th33 hinj).1.symm.trans hon
    · rw [← (FUNCT_1.th33 hinj).2, hdom]
  · intro y hy
    obtain ⟨x, hx, he⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hon.symm ▸ hy)
    refine ⟨x, hdom ▸ hx, he.symm, ?_⟩
    rw [he]
    exact (FUNCT_1.th34 hf.1.1 hinj hx).1

theorem th1 {X Y f : TarskiSet.{u}} {Z S T : ORDERS_2.RelStr.{u}}
    (_hY : Y ≠ (∅ : TarskiSet.{u}))
    (hS : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) S)
    (hT : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) T)
    (hTn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hc : WAYBEL27.isCurrying f) (hinj : FUNCT_1.isOneToOne f)
    (hon : RELAT_1.rng f = T.carrier) :
    WAYBEL27.isUncurrying (FUNCT_1.inv f) := by
  obtain ⟨_, hinv⟩ := inverse_bij hTn hf hinj hon
  have hd : RELAT_1.dom (FUNCT_1.inv f) = T.carrier :=
    (FUNCT_1.th33 hinj).1.symm.trans hon
  constructor
  · intro y hy
    have h := funcs_iff.mp (nested_funcs (hT.1 y (hd ▸ hy)))
    exact ⟨h.1, fun x hx => (funcs_iff.mp (h.2.2 _
      ((FUNCT_1.def3 h.1.2).mpr ⟨x, hx, rfl⟩))).1⟩
  · intro y _ hy
    obtain ⟨x, hx, hfx, hiy⟩ := hinv y (hd ▸ hy)
    have hxd := (FUNCT_2.functionOf_dom_eq hf hTn).symm ▸ hx
    have he : y = FUNCT_5.curry x := hfx.symm.trans (hc.2 x (hc.1 x hxd).1 hxd)
    have hxs := power_funcs (hS.1 x hx)
    rw [hiy, he, (FUNCT_5.th49 hxs.1 hxs.2.1).1]

theorem th2 {X Y f : TarskiSet.{u}} {Z S T : ORDERS_2.RelStr.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u}))
    (hS : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) S)
    (hT : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) T)
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hc : WAYBEL27.isUncurrying f) (hinj : FUNCT_1.isOneToOne f)
    (hon : RELAT_1.rng f = S.carrier) :
    WAYBEL27.isCurrying (FUNCT_1.inv f) := by
  obtain ⟨_, hinv⟩ := inverse_bij hSn hf hinj hon
  have hd : RELAT_1.dom (FUNCT_1.inv f) = S.carrier :=
    (FUNCT_1.th33 hinj).1.symm.trans hon
  constructor
  · intro x hx
    have hx' := power_funcs (hS.1 x (hd ▸ hx))
    refine ⟨hx'.1, ?_⟩
    intro p hp
    obtain ⟨y, hy⟩ := (XTUPLE_0.def4 x p).mp hp
    have hpd : p ∈ RELAT_1.dom x := (RELAT_1.dom_iff x p).mpr ⟨y, hy⟩
    rw [hx'.2.1] at hpd
    obtain ⟨a, b, _, _, he⟩ := (ZFMISC_1.def2 _ _ p).mp hpd
    exact ⟨a, b, he⟩
  · intro y _ hy
    obtain ⟨x, hx, hfx, hiy⟩ := hinv y (hd ▸ hy)
    have hxd := (FUNCT_2.functionOf_dom_eq hf hSn).symm ▸ hx
    have he : y = FUNCT_5.uncurry x := hfx.symm.trans (hc.2 x (hc.1 x hxd).1 hxd)
    have hxs := funcs_iff.mp (nested_funcs (hT.1 x hx))
    rw [hiy, he, (FUNCT_5.th48 hxs.1 hxs.2.2 hY).1]

private theorem bij_iso {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u})) (hTn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hinj : FUNCT_1.isOneToOne f) (hon : RELAT_1.rng f = T.carrier)
    (hm : ORDERS_3.isMonotone S T f)
    (hmi : ORDERS_3.isMonotone T S (FUNCT_1.inv f)) :
    WAYBEL_0.isIsomorphic S T f :=
  Or.inl ⟨hSn, hTn, hinj, hm, (inverse_bij hTn hf hinj hon).1, hmi⟩

theorem th3 {X Y f : TarskiSet.{u}} {Z S T : ORDERS_2.RelStr.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u}))
    (hS : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) S)
    (hSf : YELLOW_0.isFull (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) S)
    (hT : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) T)
    (hTf : YELLOW_0.isFull (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) T)
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u})) (hTn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hc : WAYBEL27.isCurrying f) (hinj : FUNCT_1.isOneToOne f)
    (hon : RELAT_1.rng f = T.carrier) :
    WAYBEL_0.isIsomorphic S T f :=
  bij_iso hSn hTn hf hinj hon (WAYBEL27.th21 hT hTf hS hTn hf hc)
    (WAYBEL27.th20 hT hS hSf hSn (inverse_bij hTn hf hinj hon).1
      (th1 hY hS hT hTn hf hc hinj hon))

theorem th4 {X Y f : TarskiSet.{u}} {Z S T : ORDERS_2.RelStr.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u}))
    (hT : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) T)
    (hTf : YELLOW_0.isFull (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) Z) T)
    (hS : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) S)
    (hSf : YELLOW_0.isFull (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y Z)) S)
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u})) (hTn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hc : WAYBEL27.isUncurrying f) (hinj : FUNCT_1.isOneToOne f)
    (hon : RELAT_1.rng f = T.carrier) :
    WAYBEL_0.isIsomorphic S T f :=
  bij_iso hSn hTn hf hinj hon (WAYBEL27.th20 hS hT hTf hTn hf hc)
    (WAYBEL27.th21 hS hSf hT hSn (inverse_bij hTn hf hinj hon).1
      (th2 hY hT hS hTn hf hc hinj hon))

theorem th5 {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hS : S1 = S2) (hT : T1 = T2)
    (hf : WAYBEL_0.isIsomorphic S1 T1 f) (hg : g = f) :
    WAYBEL_0.isIsomorphic S2 T2 g := by
  subst S2; subst T2; subst g
  exact hf

theorem th6 {R S T : ORDERS_2.RelStr.{u}} {f g h : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f R.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier T.carrier)
    (hfi : WAYBEL_0.isIsomorphic R S f) (hgi : WAYBEL_0.isIsomorphic S T g)
    (hh : h = RELAT_1.comp f g) :
    WAYBEL_0.isIsomorphic R T h := by
  subst h
  rcases hfi with hfi | hfi
  · rcases hgi with hgi | hgi
    · have hR : R.carrier ≠ (∅ : TarskiSet.{u}) := hfi.1
      have hS : S.carrier ≠ (∅ : TarskiSet.{u}) := hfi.2.1
      have hT : T.carrier ≠ (∅ : TarskiSet.{u}) := hgi.2.1
      obtain ⟨hfinj, hfr, hfo⟩ := (WAYBEL_0.th66 hR hS hf).mp (Or.inl hfi)
      obtain ⟨hginj, hgr, hgo⟩ := (WAYBEL_0.th66 hS hT hg).mp (Or.inl hgi)
      have hc := WAYBEL28.comp_isFunctionOf hS hT hf hg
      have hd := FUNCT_2.functionOf_dom_eq hc hT
      have hfd := FUNCT_2.functionOf_dom_eq hf hS
      apply (WAYBEL_0.th66 hR hT hc).mpr
      refine ⟨?_, ?_, ?_⟩
      · intro x y hx hy he
        rw [hd] at hx hy
        rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfd.symm ▸ hx),
          FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfd.symm ▸ hy)] at he
        have hgd := FUNCT_2.functionOf_dom_eq hg hT
        have := hginj _ _ (hgd.symm ▸ FUNCT_2.th5 hf hS hx)
          (hgd.symm ▸ FUNCT_2.th5 hf hS hy) he
        exact hfinj _ _ (hfd.symm ▸ hx) (hfd.symm ▸ hy) this
      · apply TARSKI.th1; intro z
        constructor
        · intro hz
          obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ _).mp hz
          exact (ZFMISC_1.th87.mp (hc.1.2 _ hx)).2
        · intro hz
          obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.1.1.2).mp (hgr.symm ▸ hz)
          have hyS : y ∈ S.carrier := (FUNCT_2.functionOf_dom_eq hg hT) ▸ hy
          obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfr.symm ▸ hyS)
          exact (FUNCT_1.def3 hc.1.1.2).mpr
            ⟨x, hd.symm ▸ (hfd ▸ hx), (FUNCT_1.th13 hf.1.1.2 hg.1.1.2 hx).symm⟩
      · intro x y hx hy
        rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfd.symm ▸ hx),
          FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hfd.symm ▸ hy)]
        exact (hfo x y hx hy).trans
          (hgo _ _ (FUNCT_2.th5 hf hS hx) (FUNCT_2.th5 hf hS hy))
    · exact False.elim (hfi.2.1 hgi.1)
  · rcases hgi with hgi | hgi
    · exact False.elim (hgi.1 hfi.2)
    · exact Or.inr ⟨hfi.1, hgi.2⟩

theorem th7 {X Y X1 Y1 : PRE_TOPC.TopStruct.{u}}
    (hX : X = X1) (hY : Y = Y1) : BORSUK_1.prodTop X Y = BORSUK_1.prodTop X1 Y1 := by
  rw [hX, hY]

private theorem power_family {I : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T) :
    let J := FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T)
    PBOOLE.isManySortedSet I J ∧ YELLOW16.isPosetYielding J ∧
      WAYBEL_3.isNonEmptyYielding J ∧ YELLOW_1.isRelStrYielding J ∧
      ∀ i, i ∈ I → WAYBEL_3.relAt J i = T := by
  classical
  intro J
  have hJ : PBOOLE.isManySortedSet I J :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hv : ∀ v, v ∈ RELAT_1.rng J → v = ORDERS_3.encodeRelStr T := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hJ.1.2).mp hv
    exact FUNCOP_1.th7 (hJ.2 ▸ hi)
  refine ⟨hJ, fun v h => ⟨T, hv v h, hP⟩, ?_, fun v h => ⟨T, hv v h⟩, ?_⟩
  · intro v h R hR
    rw [← ORDERS_3.encodeRelStr_inj ((hv v h).symm.trans hR)]
    exact hT
  · intro i hi
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R :=
      ⟨T, FUNCOP_1.th7 hi⟩
    unfold WAYBEL_3.relAt
    rw [dite_eq_left hex]
    exact ORDERS_3.encodeRelStr_inj ((Classical.choose_spec hex).symm.trans (FUNCOP_1.th7 hi))

private theorem directed_power_sup {I F : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset T)
    (hu : WAYBEL_0.isUpComplete T)
    (hF : F ⊆ (YELLOW_1.powerRelStr I T).carrier) (hFn : F ≠ (∅ : TarskiSet.{u}))
    (hFd : WAYBEL_0.isDirected (YELLOW_1.powerRelStr I T) F) :
    YELLOW_0.exSupOf F (YELLOW_1.powerRelStr I T) := by
  obtain ⟨hJ, hpy, hne, hry, hrel⟩ := power_family (I := I) hT hP
  apply (YELLOW16.th31 hJ hpy hne hF).mpr
  intro i hi
  rw [hrel i hi]
  have hd := YELLOW16.th35 hJ hry hF hFd hi
  rw [hrel i hi] at hd
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 hFn
  have hpi : CARD_3.pi F i ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have hm : FUNCT_1.apply f i ∈ CARD_3.pi F i :=
      (CARD_3.def6 _ _ _).mpr ⟨f, (power_funcs (hF f hf)).1, hf, rfl⟩
    rw [he] at hm
    exact XBOOLE_0.emptySet_empty ⟨_, hm⟩
  apply (WAYBEL_0.th75 hP.1 hP.2.2).mp hu _ _ hpi hd
  intro y hy
  obtain ⟨g, _, hg, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
  exact WAYBEL27.def_power_apply_redef (hF g hg) hi

theorem th8 {X : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}} {F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hu : WAYBEL_0.isUpComplete L.toRelStr) (hSc : WAYBEL11.isScott L)
    (hF : F ⊆ (WAYBEL24.ContMaps X L).carrier) (hFn : F ≠ (∅ : TarskiSet.{u}))
    (hFd : WAYBEL_0.isDirected (WAYBEL24.ContMaps X L) F) :
    FUNCT_2.isFunctionOf (YELLOW_0.sup F (YELLOW_1.powerRelStr X.carrier L.toRelStr))
        X.carrier L.carrier ∧
      PRE_TOPC.isContinuous X L.toTopStruct
        (YELLOW_0.sup F (YELLOW_1.powerRelStr X.carrier L.toRelStr)) := by
  let P := YELLOW_1.powerRelStr X.carrier L.toRelStr
  let s := YELLOW_0.sup F P
  have hsub := (WAYBEL24.def3 (S := X) hL).1
  obtain ⟨hFP, hFPd⟩ := (YELLOW_2.th7 hsub).1 ⟨hF, hFd⟩
  have hex := directed_power_sup hL hP hu hFP hFn hFPd
  have hs := YELLOW_0.def9 hex
  have hsf := power_funcs hs.1
  have hsfun : FUNCT_2.isFunctionOf s X.carrier L.carrier :=
    FUNCT_2.functionOf_of hsf.1 hsf.2.1 hsf.2.2
  refine ⟨hsfun, (TOPS_2.th43 hsfun (fun h => False.elim (hL h))).mpr ?_⟩
  intro A hA hAo
  obtain ⟨hJ, hpy, hne, hry, hrel⟩ := power_family (I := X.carrier) hL hP
  have hcoord : ∀ x, x ∈ X.carrier →
      FUNCT_1.apply s x = YELLOW_0.sup (CARD_3.pi F x) L.toRelStr := by
    intro x hx
    have := YELLOW16.th33 hJ hpy hne hFP hex hx
    rwa [hrel x hx] at this
  -- Express the preimage as a union of preimages under members of F.
  have hpre : ∀ x, x ∈ RELAT_1.invimage s A ↔
      ∃ f, f ∈ F ∧ x ∈ RELAT_1.invimage f A := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxd, hxA⟩ := (FUNCT_1.def7 hsf.1.2).mp hx
      have hxX : x ∈ X.carrier := hsf.2.1 ▸ hxd
      have hd := YELLOW16.th35 hJ hry hFP hFPd hxX
      rw [hrel x hxX] at hd
      obtain ⟨f0, hf0⟩ := XBOOLE_0.th7 hFn
      have hdn : CARD_3.pi F x ≠ (∅ : TarskiSet.{u}) := by
        intro he
        have hm : FUNCT_1.apply f0 x ∈ CARD_3.pi F x :=
          (CARD_3.def6 _ _ _).mpr ⟨f0, (power_funcs (hFP f0 hf0)).1, hf0, rfl⟩
        rw [he] at hm
        exact XBOOLE_0.emptySet_empty ⟨_, hm⟩
      have hds : CARD_3.pi F x ⊆ L.carrier := by
        intro y hy
        obtain ⟨g, _, hg, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
        exact WAYBEL27.def_power_apply_redef (hFP g hg) hxX
      rw [hcoord x hxX] at hxA
      obtain ⟨a, ha, haA⟩ := (XBOOLE_0.th3 _ _).mp
        (((hSc A hA).mp hAo).1 _ hds hdn hd hxA)
      obtain ⟨f, _, hf, rfl⟩ := (CARD_3.def6 _ _ _).mp ha
      have hff := power_funcs (hFP f hf)
      exact ⟨f, hf, (FUNCT_1.def7 hff.1.2).mpr ⟨hff.2.1.symm ▸ hxX, haA⟩⟩
    · rintro ⟨f, hf, hx⟩
      have hff := power_funcs (hFP f hf)
      obtain ⟨hxd, hxA⟩ := (FUNCT_1.def7 hff.1.2).mp hx
      have hxX : x ∈ X.carrier := hff.2.1 ▸ hxd
      apply (FUNCT_1.def7 hsf.1.2).mpr
      refine ⟨hsf.2.1.symm ▸ hxX, ?_⟩
      apply ((hSc A hA).mp hAo).2 _ _ (WAYBEL27.def_power_apply_redef (hFP f hf) hxX)
        (WAYBEL27.def_power_apply_redef hs.1 hxX) hxA
      exact (WAYBEL27.th14 (hFP f hf) hs.1).mp (hs.2.1 f (hFP f hf) hf) x hxX
  let U := AXIOMS.sep X.topology (fun V => ∃ f, f ∈ F ∧ V = RELAT_1.invimage f A)
  have hU : U ⊆ X.topology := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hopen : ∀ f, f ∈ F → RELAT_1.invimage f A ∈ X.topology := by
    intro f hf
    obtain ⟨hff, hfc⟩ := ((WAYBEL24.def3 hL).2.2 f).mp (hF f hf)
    exact (TOPS_2.th43 hff (fun h => False.elim (hL h))).mp hfc A hA hAo
  have he : RELAT_1.invimage s A = TARSKI.union U := by
    apply TARSKI.th1; intro x
    rw [hpre x, TARSKI.def4]
    constructor
    · rintro ⟨f, hf, hx⟩
      exact ⟨_, hx, (AXIOMS.sep_iff _ _ _).mpr ⟨hopen f hf, f, hf, rfl⟩⟩
    · rintro ⟨V, hx, hV⟩
      obtain ⟨f, hf, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hV).2
      exact ⟨f, hf, hx⟩
  rw [he]
  exact hX.2.1 U (fun _ h => X.topology_family _ (hU _ h)) hU

theorem th9 {X : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hu : WAYBEL_0.isUpComplete L.toRelStr) (hSc : WAYBEL11.isScott L) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X.carrier L.toRelStr) (WAYBEL24.ContMaps X L) ∧
      WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.powerRelStr X.carrier L.toRelStr)
        (WAYBEL24.ContMaps X L) := by
  refine ⟨(WAYBEL24.def3 hL).1, ?_⟩
  intro A hA hd hn _
  exact ((WAYBEL24.def3 hL).2.2 _).mpr (th8 hX hL hP hu hSc hA hn hd)

theorem th10 {S1 S2 : PRE_TOPC.TopStruct.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (hS : S1 = S2) (hT : T1 = T2) :
    WAYBEL24.ContMaps S1 T1 = WAYBEL24.ContMaps S2 T2 := by
  rw [hS, hT]

/-- Cluster registration: every complete continuous Scott topological lattice is injective and T0. -/
theorem reg_Scott_injective_T0 {T : WAYBEL_9.TopRelStr.{u}}
    (hne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hcont : WAYBEL_3.isContinuous T.toRelStr) (hSc : WAYBEL11.isScott T) :
    WAYBEL18.isInjective T.toTopStruct ∧ PRE_TOPC.isT0 T.toTopStruct :=
  ⟨WAYBEL25.th12 hne hLat hC hcont (YELLOW_9.th44 T) hSc,
    WAYBEL25.reg_complete_Scott_T0 hLat.2.2 hcont.2.1 hSc⟩

/-- Cluster registration: there exists a complete continuous Scott topological lattice. -/
theorem reg_exists_Scott_continuous_complete :
    ∃ T : WAYBEL_9.TopRelStr.{u}, T.carrier ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_9.isTopLattice T ∧ WAYBEL11.isScott T ∧
      WAYBEL_3.isContinuous T.toRelStr ∧ LATTICE3.isCompletePoset T.toRelStr := by
  let B := YELLOW_1.BoolePoset (∅ : TarskiSet.{u})
  have hne : B.carrier ≠ (∅ : TarskiSet.{u}) := (YELLOW_1.BoolePoset_nonempty_poset _).1
  have hP := (YELLOW_1.BoolePoset_nonempty_poset (∅ : TarskiSet.{u})).2
  have hC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete _
  have hL := WAYBEL26.complete_isLATTICE hne hP hC
  exact ⟨WAYBEL26.scottAug B, hne, ⟨hL, WAYBEL11.th16 (T := B)⟩,
    WAYBEL26.scottAug_isScott B, ((WAYBEL_8.th7 hL).mp (WAYBEL_8.th31 _)).1, hC⟩

/-- Cluster registration: continuous maps into an up-complete Scott poset form an up-complete poset. -/
theorem reg_ContMaps_upComplete {X : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hu : WAYBEL_0.isUpComplete L.toRelStr) (hSc : WAYBEL11.isScott L) :
    WAYBEL_0.isUpComplete (WAYBEL24.ContMaps X L) := by
  obtain ⟨hJ, hpy, hne, _, _⟩ := power_family (I := X.carrier) hL hP
  have hPP : ORDERS_2.isPoset (YELLOW_1.powerRelStr X.carrier L.toRelStr) :=
    YELLOW16.reg_product_poset hJ hpy hne
  have hPu : WAYBEL_0.isUpComplete (YELLOW_1.powerRelStr X.carrier L.toRelStr) :=
    (WAYBEL_0.th75 hPP.1 hPP.2.2).mpr fun _ hF hn hd => directed_power_sup hL hP hu hF hn hd
  have h9 := th9 hX hL hP hu hSc
  exact YELLOW16.th5 hPP hPu h9.1 (WAYBEL24.def3 hL).2.1 h9.2

theorem th11 {I J : TarskiSet.{u}}
    (hms : PBOOLE.isManySortedSet I J) (hpy : YELLOW16.isPosetYielding J)
    (hne : WAYBEL_3.isNonEmptyYielding J)
    (hu : ∀ i, i ∈ I → WAYBEL_0.isUpComplete (WAYBEL_3.relAt J i)) :
    WAYBEL_0.isUpComplete (YELLOW_1.product I J) := by
  have hP := YELLOW16.reg_product_poset hms hpy hne
  have hry := (YELLOW16.reg_PosetYielding_to_RelStrYielding hpy).1
  apply (WAYBEL_0.th75 hP.1 hP.2.2).mpr
  intro A hA hAn hd
  apply (YELLOW16.th31 hms hpy hne hA).mpr
  intro i hi
  have hPi := YELLOW16.relAt_isPoset hms hpy hi
  apply (WAYBEL_0.th75 hPi.1 hPi.2.2).mp (hu i hi)
  · intro y hy
    obtain ⟨f, _, hf, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
    have hC := (PRALG_1.def13 hms h1s).1
    obtain ⟨g, _, hfg, _, hmem⟩ := (CARD_3.def5 hC.1 f).mp (hA f hf)
    subst g
    have hfi := hmem i (hC.2.symm ▸ hi)
    obtain ⟨S, _, hSj, hSeq⟩ := (PRALG_1.def13 hms h1s).2 i hi
    have hmemJ : FUNCT_1.apply J i ∈ RELAT_1.rng J :=
      (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hi, rfl⟩
    obtain ⟨R, hR, _⟩ := hpy _ hmemJ
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R := ⟨R, hR⟩
    have hsp : FUNCT_1.apply J i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt J i) := by
      unfold WAYBEL_3.relAt
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hcar : S.carrier = (WAYBEL_3.relAt J i).carrier := (XTUPLE_0.th1 (hSj.symm.trans hsp)).1
    rwa [hSeq, hcar] at hfi
  · obtain ⟨f, hf⟩ := XBOOLE_0.th7 hAn
    have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hms.1 hry
    have hC := (PRALG_1.def13 hms h1s).1
    obtain ⟨g, hff, hfg, _, _⟩ := (CARD_3.def5 hC.1 f).mp (hA f hf)
    subst g
    intro he
    have hm : FUNCT_1.apply f i ∈ CARD_3.pi A i := (CARD_3.def6 _ _ _).mpr ⟨f, hff, hf, rfl⟩
    rw [he] at hm
    exact XBOOLE_0.emptySet_empty ⟨_, hm⟩
  · exact YELLOW16.th35 hms hry hA hd hi

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A :=
  Classical.byContradiction fun hne => h (TARSKI.extensionality fun w =>
    ⟨fun hw => (hne ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem sup_mem {L : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exSupOf X L) : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 hex).1

private theorem mem_singleton_iff {a x : TarskiSet.{u}} :
    x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem singleton_sub {X a : TarskiSet.{u}} (ha : a ∈ X) :
    TARSKI.singleton a ⊆ X := fun _ hx => (mem_singleton_iff.mp hx) ▸ ha

private theorem mem_pi_iff {I J X i y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    y ∈ CARD_3.pi X i ↔ ∃ f, f ∈ X ∧ y = FUNCT_1.apply f i := by
  rw [CARD_3.def6]
  constructor
  · rintro ⟨f, _, hfX, rfl⟩; exact ⟨f, hfX, rfl⟩
  · rintro ⟨f, hfX, rfl⟩; exact ⟨f, ((WAYBEL_3.th27 hJ hRY).mp (hXsub f hfX)).1, hfX, rfl⟩

private theorem mkProdFunc_mem {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ i, i ∈ I → F i ∈ (WAYBEL_3.relAt J i).carrier) :
    ∃ f, f ∈ (YELLOW_1.product I J).carrier ∧ FUNCT_1.isFunction f ∧ RELAT_1.dom f = I ∧
      ∀ i, i ∈ I → FUNCT_1.apply f i = F i := by
  let f := PBOOLE.msLambda I F
  have hf := PBOOLE.msLambda_isManySortedSet I F
  have ha : ∀ i, i ∈ I → FUNCT_1.apply f i = F i := fun _ hi => PBOOLE.msLambda_apply F hi
  exact ⟨f, (WAYBEL_3.th27 hJ hRY).mpr ⟨hf.1, hf.2, fun i hi => (ha i hi).symm ▸ hF i hi⟩,
    hf.1, hf.2, ha⟩

theorem th12 {I J x y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hpy : YELLOW16.isPosetYielding J)
    (hNE : WAYBEL_3.isNonEmptyYielding J)
    (hCL : ∀ i, i ∈ I → WAYBEL_0.isUpComplete (WAYBEL_3.relAt J i) ∧
      YELLOW_0.isLowerBounded (WAYBEL_3.relAt J i))
    (hx : x ∈ (YELLOW_1.product I J).carrier) (hy : y ∈ (YELLOW_1.product I J).carrier) :
    WAYBEL_3.isWayBelow (YELLOW_1.product I J) x y ↔
      (∀ i, i ∈ I → WAYBEL_3.isWayBelow (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply y i)) ∧
        ∃ K, FINSET_1.isFinite K ∧ K ⊆ I ∧
          ∀ i, i ∈ I → i ∉ K → FUNCT_1.apply x i = YELLOW_0.Bottom (WAYBEL_3.relAt J i) := by
  have hRY := (YELLOW16.reg_PosetYielding_to_RelStrYielding hpy).1
  have hPi : ∀ i, i ∈ I → ORDERS_2.isPoset (WAYBEL_3.relAt J i) :=
    fun _ hi => YELLOW16.relAt_isPoset hJ hpy hi
  have hP := YELLOW16.reg_product_poset hJ hpy hNE
  have hup := th11 hJ hpy hNE (fun i hi => (hCL i hi).1)
  have hprodSup : ∀ D, D ⊆ (YELLOW_1.product I J).carrier → D ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_0.isDirected (YELLOW_1.product I J) D →
      YELLOW_0.exSupOf D (YELLOW_1.product I J) :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mp hup
  have hcoordSup : ∀ D, D ⊆ (YELLOW_1.product I J).carrier →
      YELLOW_0.exSupOf D (YELLOW_1.product I J) → ∀ i, i ∈ I →
      YELLOW_0.exSupOf (CARD_3.pi D i) (WAYBEL_3.relAt J i) :=
    fun D hD he => (YELLOW16.th31 hJ hpy hNE hD).mp he
  have hBotMem : ∀ i, i ∈ I → YELLOW_0.Bottom (WAYBEL_3.relAt J i) ∈ (WAYBEL_3.relAt J i).carrier :=
    fun i hi => (YELLOW_0.def9 (YELLOW_0.th42 (hCL i hi).2 (hPi i hi).2.2).1).1
  have hBotLe : ∀ i, i ∈ I → ∀ z, z ∈ (WAYBEL_3.relAt J i).carrier →
      ORDERS_2.le (WAYBEL_3.relAt J i) (YELLOW_0.Bottom (WAYBEL_3.relAt J i)) z :=
    fun i hi _ hz => YELLOW_0.th44 (hCL i hi).2 (hPi i hi).2.2 hz
  constructor
  · intro hxy
    constructor
    · -- (1) For each i ∈ I, x.i << y.i
      intro i hi D hDsub hDne hDdir hyiD
      -- Define D' directly by separation over (product I J).carrier
      classical
      let D' := AXIOMS.sep (YELLOW_1.product I J).carrier
        (fun f => FUNCT_1.apply f i ∈ D ∧ ∀ j, j ∈ I → j ≠ i → FUNCT_1.apply f j = FUNCT_1.apply y j)
      have hD'sub : D' ⊆ (YELLOW_1.product I J).carrier := fun _ hf => ((AXIOMS.sep_iff _ _ _).mp hf).1
      have hmkD' : ∀ d, d ∈ D → ∃ f, f ∈ D' ∧ FUNCT_1.apply f i = d := fun d hdD => by
        obtain ⟨f, hfC, _, _, hfApp⟩ := mkProdFunc_mem hJ hRY
          (fun j => if j = i then d else FUNCT_1.apply y j)
          (fun j hj => by
            split
            · next heq => rw [heq]; exact hDsub d hdD
            · exact ((WAYBEL_3.th27 hJ hRY).mp hy).2.2 j hj)
        refine ⟨f, (AXIOMS.sep_iff _ _ _).mpr ⟨hfC, ?_, ?_⟩, ?_⟩
        · rw [hfApp i hi, ite_eq_left rfl]; exact hdD
        · intro j hj hne; rw [hfApp j hj, ite_eq_right hne]
        · rw [hfApp i hi, ite_eq_left rfl]
      have hD'ne : D' ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨d, hdD⟩ := nonempty_exists hDne
        obtain ⟨f, hfD', _⟩ := hmkD' d hdD
        intro hemp; rw [hemp] at hfD'; exact not_mem_empty _ hfD'
      have hD'dir : WAYBEL_0.isDirected (YELLOW_1.product I J) D' := by
        intro f1 f2 hf1C hf2C hf1D' hf2D'
        obtain ⟨_, hf1i, hf1rest⟩ := (AXIOMS.sep_iff _ _ _).mp hf1D'
        obtain ⟨_, hf2i, hf2rest⟩ := (AXIOMS.sep_iff _ _ _).mp hf2D'
        obtain ⟨d3, _, hd3D, h13, h23⟩ :=
          hDdir _ _ (hDsub _ hf1i) (hDsub _ hf2i) hf1i hf2i
        obtain ⟨f3, hf3D', hf3i⟩ := hmkD' d3 hd3D
        have hf3C := hD'sub f3 hf3D'
        have hf3rest := ((AXIOMS.sep_iff _ _ _).mp hf3D').2.2
        refine ⟨f3, hf3C, hf3D', ?_, ?_⟩
        · refine (WAYBEL_3.th28 hJ hRY hf1C hf3C).mpr fun j hj => ?_
          by_cases hji : j = i
          · rw [hji, hf3i]; exact h13
          · rw [hf1rest j hj hji, hf3rest j hj hji]
            exact (hPi j hj).1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 j hj)
        · refine (WAYBEL_3.th28 hJ hRY hf2C hf3C).mpr fun j hj => ?_
          by_cases hji : j = i
          · rw [hji, hf3i]; exact h23
          · rw [hf2rest j hj hji, hf3rest j hj hji]
            exact (hPi j hj).1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 j hj)
      have hpiEq : CARD_3.pi D' i = D := by
        apply TARSKI.extensionality
        intro z
        rw [mem_pi_iff hJ hRY hD'sub]
        constructor
        · rintro ⟨f, hfD', rfl⟩; exact ((AXIOMS.sep_iff _ _ _).mp hfD').2.1
        · intro hzD; obtain ⟨f, hfD', hfi⟩ := hmkD' z hzD; exact ⟨f, hfD', hfi.symm⟩
      have hysup : ORDERS_2.le (YELLOW_1.product I J) y (YELLOW_0.sup D' (YELLOW_1.product I J)) := by
        have hsupC := sup_mem (hprodSup D' hD'sub hD'ne hD'dir)
        refine (WAYBEL_3.th28 hJ hRY hy hsupC).mpr fun j hj => ?_
        rw [YELLOW16.th33 hJ hpy hNE hD'sub (hprodSup D' hD'sub hD'ne hD'dir) hj]
        by_cases hji : j = i
        · rw [hji, hpiEq]; exact hyiD
        · obtain ⟨f, hfD'⟩ := nonempty_exists hD'ne
          have hfj : FUNCT_1.apply f j = FUNCT_1.apply y j := ((AXIOMS.sep_iff _ _ _).mp hfD').2.2 j hj hji
          have hexj := hcoordSup D' hD'sub (hprodSup D' hD'sub hD'ne hD'dir) j hj
          exact (YELLOW_0.def9 hexj).2.1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 j hj)
            ((mem_pi_iff hJ hRY hD'sub).mpr ⟨f, hfD', hfj.symm⟩)
      obtain ⟨f, hfC, hfD', hxf⟩ := hxy D' hD'sub hD'ne hD'dir hysup
      exact ⟨FUNCT_1.apply f i, hDsub _ ((AXIOMS.sep_iff _ _ _).mp hfD').2.1,
        ((AXIOMS.sep_iff _ _ _).mp hfD').2.1, (WAYBEL_3.th28 hJ hRY hx hfC).mp hxf i hi⟩
    · -- (2) Finite support K: consider D = { f_K : K ∈ Fin I } where f_K = y on K, Bottom outside K
      let D := AXIOMS.sep (YELLOW_1.product I J).carrier
        (fun f => ∃ K, K ∈ FINSUB_1.Fin I ∧
          (∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i) ∧
          (∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (WAYBEL_3.relAt J i)))
      have hDsub : D ⊆ (YELLOW_1.product I J).carrier := fun _ hf => ((AXIOMS.sep_iff _ _ _).mp hf).1
      have hmkK : ∀ K, K ∈ FINSUB_1.Fin I → ∃ f, f ∈ D ∧
          (∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i) ∧
          (∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (WAYBEL_3.relAt J i)) := fun K hK => by
        classical
        obtain ⟨f, hfC, _, _, hfApp⟩ := mkProdFunc_mem hJ hRY
          (fun i => if i ∈ K then FUNCT_1.apply y i else YELLOW_0.Bottom (WAYBEL_3.relAt J i))
          (fun i hi => by
            split
            · exact ((WAYBEL_3.th27 hJ hRY).mp hy).2.2 i hi
            · exact hBotMem i hi)
        have hKsub : K ⊆ I := ((FINSUB_1.def5 I K).mp hK).1
        have h1 : ∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i := fun i hiK => by
          rw [hfApp i (hKsub i hiK), ite_eq_left hiK]
        have h2 : ∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (WAYBEL_3.relAt J i) := fun i hiI hniK => by
          rw [hfApp i hiI, ite_eq_right hniK]
        exact ⟨f, (AXIOMS.sep_iff _ _ _).mpr ⟨hfC, K, hK, h1, h2⟩, h1, h2⟩
      have hDne : D ≠ (∅ : TarskiSet.{u}) := by
        have h0 : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I _).mpr ⟨fun _ h => (not_mem_empty _ h).elim, FINSET_1.empty_isFinite⟩
        obtain ⟨f, hfD, _, _⟩ := hmkK (∅ : TarskiSet.{u}) h0
        intro hemp; rw [hemp] at hfD; exact not_mem_empty _ hfD
      have hDdir : WAYBEL_0.isDirected (YELLOW_1.product I J) D := by
        intro f1 f2 hf1C hf2C hf1D hf2D
        obtain ⟨_, K1, hK1, h1on, h1off⟩ := (AXIOMS.sep_iff _ _ _).mp hf1D
        obtain ⟨_, K2, hK2, h2on, h2off⟩ := (AXIOMS.sep_iff _ _ _).mp hf2D
        have hK1' := (FINSUB_1.def5 I K1).mp hK1
        have hK2' := (FINSUB_1.def5 I K2).mp hK2
        have hK12 : K1 ∪ K2 ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I (K1 ∪ K2)).mpr
            ⟨fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hK1'.1 z) (hK2'.1 z),
             FINSET_1.union_isFinite hK1'.2 hK2'.2⟩
        obtain ⟨f3, hf3D, h3on, h3off⟩ := hmkK (K1 ∪ K2) hK12
        have hf3C := hDsub f3 hf3D
        refine ⟨f3, hf3C, hf3D, ?_, ?_⟩
        · refine (WAYBEL_3.th28 hJ hRY hf1C hf3C).mpr fun i hi => ?_
          by_cases hi1 : i ∈ K1
          · rw [h1on i hi1, h3on i ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hi1))]
            exact (hPi i hi).1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 i hi)
          · rw [h1off i hi hi1]
            exact hBotLe i hi _ (((WAYBEL_3.th27 hJ hRY).mp hf3C).2.2 i hi)
        · refine (WAYBEL_3.th28 hJ hRY hf2C hf3C).mpr fun i hi => ?_
          by_cases hi2 : i ∈ K2
          · rw [h2on i hi2, h3on i ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hi2))]
            exact (hPi i hi).1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 i hi)
          · rw [h2off i hi hi2]
            exact hBotLe i hi _ (((WAYBEL_3.th27 hJ hRY).mp hf3C).2.2 i hi)
      have hysup : ORDERS_2.le (YELLOW_1.product I J) y (YELLOW_0.sup D (YELLOW_1.product I J)) := by
        have hsupC := sup_mem (hprodSup D hDsub hDne hDdir)
        refine (WAYBEL_3.th28 hJ hRY hy hsupC).mpr fun i hi => ?_
        rw [YELLOW16.th33 hJ hpy hNE hDsub (hprodSup D hDsub hDne hDdir) hi]
        have hsI : TARSKI.singleton i ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I _).mpr ⟨singleton_sub hi, FINSET_1.singleton_isFinite i⟩
        obtain ⟨f, hfD, hfon, _⟩ := hmkK (TARSKI.singleton i) hsI
        have hex := hcoordSup D hDsub (hprodSup D hDsub hDne hDdir) i hi
        exact (YELLOW_0.def9 hex).2.1 _ (((WAYBEL_3.th27 hJ hRY).mp hy).2.2 i hi)
          ((mem_pi_iff hJ hRY hDsub).mpr ⟨f, hfD, (hfon i (mem_singleton_iff.mpr rfl)).symm⟩)
      obtain ⟨f, hfC, hfD, hxf⟩ := hxy D hDsub hDne hDdir hysup
      obtain ⟨_, K, hK, _, hfoff⟩ := (AXIOMS.sep_iff _ _ _).mp hfD
      have hK' := (FINSUB_1.def5 I K).mp hK
      refine ⟨K, hK'.2, hK'.1, fun i hiI hniK => ?_⟩
      have hle1 : ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) (YELLOW_0.Bottom (WAYBEL_3.relAt J i)) := by
        rw [← hfoff i hiI hniK]
        exact (WAYBEL_3.th28 hJ hRY hx hfC).mp hxf i hiI
      exact (hPi i hiI).2.2 _ _ (((WAYBEL_3.th27 hJ hRY).mp hx).2.2 i hiI) (hBotMem i hiI)
        hle1 (hBotLe i hiI _ (((WAYBEL_3.th27 hJ hRY).mp hx).2.2 i hiI))
  · -- Converse: (∀ i, x.i << y.i) ∧ finite support K → x << y
    rintro ⟨hcoord, K, hKfin, hKsub, hKbot⟩ D hDsub hDne hDdir hyD
    have hsupC := sup_mem (hprodSup D hDsub hDne hDdir)
    have hfind : ∀ i, i ∈ I → ∃ d, d ∈ D ∧ ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i) := by
      intro i hi
      have hpiSub : CARD_3.pi D i ⊆ (WAYBEL_3.relAt J i).carrier := fun z hz => by
        obtain ⟨f, hfD, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hz
        exact ((WAYBEL_3.th27 hJ hRY).mp (hDsub f hfD)).2.2 i hi
      have hpiNe : CARD_3.pi D i ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨f, hfD⟩ := nonempty_exists hDne
        intro hemp
        have hm : FUNCT_1.apply f i ∈ CARD_3.pi D i := (mem_pi_iff hJ hRY hDsub).mpr ⟨f, hfD, rfl⟩
        rw [hemp] at hm; exact not_mem_empty _ hm
      have hpiDir : WAYBEL_0.isDirected (WAYBEL_3.relAt J i) (CARD_3.pi D i) := by
        intro a b _ _ ha hb
        obtain ⟨f1, hf1D, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp ha
        obtain ⟨f2, hf2D, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hb
        obtain ⟨f3, hf3C, hf3D, h13, h23⟩ := hDdir f1 f2 (hDsub f1 hf1D) (hDsub f2 hf2D) hf1D hf2D
        exact ⟨FUNCT_1.apply f3 i, ((WAYBEL_3.th27 hJ hRY).mp hf3C).2.2 i hi,
          (mem_pi_iff hJ hRY hDsub).mpr ⟨f3, hf3D, rfl⟩,
          (WAYBEL_3.th28 hJ hRY (hDsub f1 hf1D) hf3C).mp h13 i hi,
          (WAYBEL_3.th28 hJ hRY (hDsub f2 hf2D) hf3C).mp h23 i hi⟩
      have hyiSup : ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply y i) (YELLOW_0.sup (CARD_3.pi D i) (WAYBEL_3.relAt J i)) := by
        rw [← YELLOW16.th33 hJ hpy hNE hDsub (hprodSup D hDsub hDne hDdir) hi]
        exact (WAYBEL_3.th28 hJ hRY hy hsupC).mp hyD i hi
      obtain ⟨c, _, hcpi, hxc⟩ := hcoord i hi (CARD_3.pi D i) hpiSub hpiNe hpiDir hyiSup
      obtain ⟨f, hfD, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hcpi
      exact ⟨f, hfD, hxc⟩
    have hKdom : K ⊆ I → ∃ d, d ∈ (YELLOW_1.product I J).carrier ∧ d ∈ D ∧
        ∀ i, i ∈ K → ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i) := by
      apply FINSET_1.sch_Finite (A := K) (P := fun B =>
        B ⊆ I → ∃ d, d ∈ (YELLOW_1.product I J).carrier ∧ d ∈ D ∧
          ∀ i, i ∈ B → ORDERS_2.le (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i)) hKfin
      · intro _
        obtain ⟨d, hdD⟩ := nonempty_exists hDne
        exact ⟨d, hDsub d hdD, hdD, fun _ h => (not_mem_empty _ h).elim⟩
      · intro a B _ _ hih hBaI
        have haI : a ∈ I := hBaI a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
        have hBI : B ⊆ I := fun z hz => hBaI z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
        obtain ⟨d1, hd1C, hd1D, hB1⟩ := hih hBI
        obtain ⟨d2, hd2D, ha2⟩ := hfind a haI
        obtain ⟨d3, hd3C, hd3D, h13, h23⟩ := hDdir d1 d2 hd1C (hDsub d2 hd2D) hd1D hd2D
        refine ⟨d3, hd3C, hd3D, fun i hiU => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hiU with hiB | hia
        · have hiI := hBI i hiB
          exact (hPi i hiI).2.1 _ _ _ (((WAYBEL_3.th27 hJ hRY).mp hx).2.2 i hiI)
            (((WAYBEL_3.th27 hJ hRY).mp hd1C).2.2 i hiI) (((WAYBEL_3.th27 hJ hRY).mp hd3C).2.2 i hiI)
            (hB1 i hiB) ((WAYBEL_3.th28 hJ hRY hd1C hd3C).mp h13 i hiI)
        · rw [mem_singleton_iff.mp hia]
          exact (hPi a haI).2.1 _ _ _ (((WAYBEL_3.th27 hJ hRY).mp hx).2.2 a haI)
            (((WAYBEL_3.th27 hJ hRY).mp (hDsub d2 hd2D)).2.2 a haI) (((WAYBEL_3.th27 hJ hRY).mp hd3C).2.2 a haI)
            ha2 ((WAYBEL_3.th28 hJ hRY (hDsub d2 hd2D) hd3C).mp h23 a haI)
    obtain ⟨d, hdC, hdD, hKd⟩ := hKdom hKsub
    refine ⟨d, hdC, hdD, (WAYBEL_3.th28 hJ hRY hx hdC).mpr fun i hiI => ?_⟩

    by_cases hiK : i ∈ K
    · exact hKd i hiK
    · rw [hKbot i hiI hiK]
      exact hBotLe i hiI _ (((WAYBEL_3.th27 hJ hRY).mp hdC).2.2 i hiI)

private theorem const_isContinuous {S T : PRE_TOPC.TopStruct.{u}}
    (hSTop : PRE_TOPC.isTopSpace S) (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {t0 : TarskiSet.{u}} (ht0 : t0 ∈ T.carrier) :
    PRE_TOPC.isContinuous S T (FUNCOP_1.mapsTo S.carrier t0) := by
  have hf : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo S.carrier t0) S.carrier T.carrier :=
    FUNCOP_1.th45 S.carrier T.carrier t0 ht0
  have hfdom : RELAT_1.dom (FUNCOP_1.mapsTo S.carrier t0) = S.carrier := (FUNCOP_1.th13 S.carrier t0).1
  intro P _ _
  by_cases htP : t0 ∈ P
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = S.carrier := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨_, hxy, _⟩; exact hfdom ▸ ((FUNCT_1.th1 hf.1.1.2).mp hxy).1
      · intro hx
        exact ⟨t0, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, (FUNCOP_1.th7 hx).symm⟩, htP⟩
    rw [hinv]
    change (S.carrier \ S.carrier) ∈ S.topology
    have h0 : S.carrier \ S.carrier = (∅ : TarskiSet.{u}) := XBOOLE_1.th37.mpr (fun _ h => h)
    rw [h0]
    exact PRE_TOPC.th1 hSTop
  · have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo S.carrier t0) P = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨y, hxy, hyP⟩
        have ⟨hx, hy⟩ := (FUNCT_1.th1 hf.1.1.2).mp hxy
        have hyt0 : y = t0 := hy.trans (FUNCOP_1.th7 (hfdom ▸ hx))
        exact False.elim (htP (hyt0 ▸ hyP))
      · intro hx; exact False.elim (not_mem_empty x hx)
    rw [hinv]
    change (S.carrier \ (∅ : TarskiSet.{u})) ∈ S.topology
    have h0 : S.carrier \ (∅ : TarskiSet.{u}) = S.carrier := by
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun hz => ⟨hz, not_mem_empty z⟩⟩
    rw [h0]
    exact hSTop.1

private theorem topology_complete_LATTICE {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    (YELLOW_1.InclPoset T.topology).carrier ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology) ∧
      LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) := by
  let L := YELLOW_1.InclPoset T.topology
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset T.topology
  have hneCar : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty T.carrier (h0 ▸ hT.1)
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := by
    intro he; unfold STRUCT_0.isEmpty at he; exact hneCar he
  have hComp : LATTICE3.isCompletePoset L := by
    refine YELLOW_0.th53 fun X hX => ?_
    have hXsub : X ⊆ ZFMISC_1.bool T.carrier := fun U hU => T.topology_family U (hX U hU)
    have hUopen : TARSKI.union X ∈ T.topology := hT.2.1 X hXsub hX
    refine (YELLOW_0.th15 hP.2.2 X).mpr ⟨TARSKI.union X, hUopen, ?_, ?_⟩
    · intro U hUL hUX
      exact YELLOW_1.InclPoset_le.mpr ⟨hUL, hUopen, fun x hx => (TARSKI.def4 X x).mpr ⟨U, hx, hUX⟩⟩
    · intro B hBL hB
      refine YELLOW_1.InclPoset_le.mpr ⟨hUopen, hBL, fun x hx => ?_⟩
      obtain ⟨U, hxU, hUX⟩ := (TARSKI.def4 X x).mp hx
      exact (YELLOW_1.InclPoset_le.mp (hB U (hX U hUX) hUX)).2.2 x hxU
  have hSup : LATTICE3.withSuprema L :=
    (YELLOW_0.th20 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).1
  have hInf : LATTICE3.withInfima L :=
    (YELLOW_0.th21 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).2
  exact ⟨hneCar, ⟨hInf, hSup, hP⟩, hComp⟩

/-- Cluster registration: the power of a lower-bounded poset is lower-bounded. -/
theorem reg_power_lowerBounded {X : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (hlb : YELLOW_0.isLowerBounded L) :
    YELLOW_0.isLowerBounded (YELLOW_1.powerRelStr X L) := by
  let f := FUNCOP_1.mapsTo X (YELLOW_0.Bottom L)
  have hb : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1
  have hf : f ∈ (YELLOW_1.powerRelStr X L).carrier := by
    rw [← YELLOW_1.th28]
    refine funcs_iff.mpr ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1, ?_⟩
    intro y hy
    have he := (TARSKI.def1 _ _).mp ((FUNCOP_1.th13 X (YELLOW_0.Bottom L)).2 y hy)
    exact he.symm ▸ hb
  refine ⟨f, hf, fun g hg _ => (WAYBEL27.th14 hf hg).mpr ?_⟩
  intro x hx
  change ORDERS_2.le L (FUNCT_1.apply (FUNCOP_1.mapsTo X (YELLOW_0.Bottom L)) x) _
  rw [FUNCOP_1.th7 hx]
  exact YELLOW_0.th44 hlb ha (WAYBEL27.def_power_apply_redef hg hx)

/-- Cluster registration: continuous maps into a lower-bounded poset are lower-bounded. -/
theorem reg_ContMaps_lowerBounded {X : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (ha : ORDERS_2.isAntisymmetric L.toRelStr) (hlb : YELLOW_0.isLowerBounded L.toRelStr) :
    YELLOW_0.isLowerBounded (WAYBEL24.ContMaps X L) := by
  let f := FUNCOP_1.mapsTo X.carrier (YELLOW_0.Bottom L.toRelStr)
  have hb : YELLOW_0.Bottom L.toRelStr ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1
  have hd := WAYBEL24.def3 (S := X) hne
  have hf : f ∈ (WAYBEL24.ContMaps X L).carrier :=
    (hd.2.2 f).mpr ⟨FUNCOP_1.th45 _ _ _ hb, const_isContinuous hX hne hb⟩
  have hfp := hd.1.1 f hf
  refine ⟨f, hf, fun g hg _ => YELLOW_0.th60 hd.2.1 ?_ hf hg⟩
  apply (WAYBEL27.th14 hfp (hd.1.1 g hg)).mpr
  intro x hx
  change ORDERS_2.le L.toRelStr (FUNCT_1.apply (FUNCOP_1.mapsTo X.carrier _) x) _
  rw [FUNCOP_1.th7 hx]
  exact YELLOW_0.th44 hlb ha (WAYBEL27.def_power_apply_redef (hd.1.1 g hg) hx)

/-- Cluster registration: a topological augmentation of an up-complete poset is up-complete. -/
theorem reg_TopAugmentation_upComplete {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hA : YELLOW_9.isTopAugmentation L S) (hu : WAYBEL_0.isUpComplete L) :
    WAYBEL_0.isUpComplete S.toRelStr :=
  WAYBEL_8.th15 hA.symm hu

theorem th13 {L : ORDERS_2.RelStr.{u}} {S1 S2 : WAYBEL_9.TopRelStr.{u}}
    (h1 : YELLOW_9.isTopAugmentation L S1) (h2 : YELLOW_9.isTopAugmentation L S2)
    (hs1 : WAYBEL11.isScott S1) (hs2 : WAYBEL11.isScott S2) :
    S1.topology = S2.topology := by
  have hc : S1.carrier = S2.carrier :=
    congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) (h1.trans h2.symm)
  have hr : S1.toRelStr = S2.toRelStr := h1.trans h2.symm
  apply TARSKI.th1
  intro U
  constructor
  · intro hU
    have hsub : U ⊆ S1.carrier := (ZFMISC_1.def1 _ U).mp (S1.topology_family U hU)
    have h := (hs1 U hsub).mp hU
    rw [hr] at h
    exact (hs2 U (hc ▸ hsub)).mpr h
  · intro hU
    have hsub : U ⊆ S2.carrier := (ZFMISC_1.def1 _ U).mp (S2.topology_family U hU)
    have h := (hs2 U hsub).mp hU
    rw [← hr] at h
    exact (hs1 U (hc.symm ▸ hsub)).mpr h

theorem th14 {S1 S2 : WAYBEL_9.TopRelStr.{u}} (h : S1 = S2)
    (hs : WAYBEL11.isScott S1) : WAYBEL11.isScott S2 := h ▸ hs

private theorem topRelStr_eq {S T : WAYBEL_9.TopRelStr.{u}}
    (hr : S.toRelStr = T.toRelStr) (ht : S.topology = T.topology) : S = T := by
  have hc : S.carrier = T.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hr
  have hi : S.InternalRel = T.InternalRel := congrArg (fun R : ORDERS_2.RelStr.{u} => R.InternalRel) hr
  rcases S with ⟨⟨⟨c1⟩, t1, f1⟩, r1, q1⟩
  rcases T with ⟨⟨⟨c2⟩, t2, f2⟩, r2, q2⟩
  dsimp only at hc ht hi
  subst c2; subst t2; subst r2
  rfl

/-- Cluster registration: every Scott augmentation of an up-complete poset is a topological space. -/
theorem reg_Scott_TopAugmentation_correct {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hA : YELLOW_9.isTopAugmentation L S) (hs : WAYBEL11.isScott S) :
    PRE_TOPC.isTopSpace S.toTopStruct := by
  have he : S = WAYBEL26.scottAug L :=
    topRelStr_eq hA (th13 hA rfl hs (WAYBEL26.scottAug_isScott L))
  rw [he]
  exact WAYBEL11.th16 (T := L)

/-- Cluster registration: existence of a Scott topological augmentation. -/
theorem reg_exists_Scott_TopAugmentation (L : ORDERS_2.RelStr.{u}) :
    ∃ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L S ∧ WAYBEL11.isScott S :=
  ⟨WAYBEL26.scottAug L, rfl, WAYBEL26.scottAug_isScott L⟩

/-- WAYBEL29:def 1 — Sigma L, the Scott topological augmentation of L. -/
noncomputable def Sigma (L : ORDERS_2.RelStr.{u}) : WAYBEL_9.TopRelStr.{u} :=
  WAYBEL26.scottAug L

theorem def1 (L : ORDERS_2.RelStr.{u}) :
    YELLOW_9.isTopAugmentation L (Sigma L) ∧ WAYBEL11.isScott (Sigma L) ∧
      ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L S →
        WAYBEL11.isScott S → S = Sigma L :=
  ⟨rfl, WAYBEL26.scottAug_isScott L,
    fun _ hA hs => topRelStr_eq hA (th13 hA rfl hs (WAYBEL26.scottAug_isScott L))⟩

theorem th15 {S : WAYBEL_9.TopRelStr.{u}} (hs : WAYBEL11.isScott S) :
    Sigma S.toRelStr = S :=
  ((def1 S.toRelStr).2.2 S rfl hs).symm

theorem th16 {L1 L2 : ORDERS_2.RelStr.{u}} (h : L1 = L2) : Sigma L1 = Sigma L2 :=
  congrArg Sigma h

/-- WAYBEL29:def 2 — Sigma f, the same function between Scott topological augmentations. -/
def SigmaMap (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem def2 {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    FUNCT_2.isFunctionOf (SigmaMap f) (Sigma S).carrier (Sigma T).carrier ∧ SigmaMap f = f :=
  ⟨hf, rfl⟩

/-- Cluster registration: a directed-suprema-preserving map is continuous for the Scott topologies. -/
theorem reg_SigmaMap_continuous {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hSP : ORDERS_2.isPoset S) (hSu : WAYBEL_0.isUpComplete S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTu : WAYBEL_0.isUpComplete T)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hd : WAYBEL_0.isDirectedSupsPreserving S T f) :
    PRE_TOPC.isContinuous (Sigma S).toTopStruct (Sigma T).toTopStruct (SigmaMap f) :=
  WAYBEL17.th29 (S := Sigma S) (T := Sigma T) hTne hSP hSu (def1 S).2.1
    hTP hTu (def1 T).2.1 hf hd

theorem th17 {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}} :
    WAYBEL_0.isIsomorphic S T f ↔
      WAYBEL_0.isIsomorphic (Sigma S).toRelStr (Sigma T).toRelStr (SigmaMap f) :=
  Iff.rfl

theorem th18 {X : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hP : ORDERS_2.isPoset S.toRelStr) (hC : LATTICE3.isCompletePoset S.toRelStr)
    (hs : WAYBEL11.isScott S) :
    WAYBEL26.oContMaps X S.toTopStruct = WAYBEL24.ContMaps X S := by
  change WAYBEL24.ContMaps X (WAYBEL25.Omega S.toTopStruct) = _
  rw [WAYBEL25.th15 hP hC hs]

theorem theta_exists {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ F, FUNCT_2.isFunctionOf F
        (YELLOW_1.InclPoset (BORSUK_1.prodTop X Y).topology).carrier
        (WAYBEL24.ContMaps X (Sigma (YELLOW_1.InclPoset Y.topology))).carrier ∧
      ∀ W, W ∈ (BORSUK_1.prodTop X Y).topology →
        FUNCT_1.apply F W = WAYBEL26.sectionGraph W X.carrier := by
  let S := Sigma (YELLOW_1.InclPoset Y.topology)
  obtain ⟨F, hF, _, hFW⟩ := WAYBEL26.th45 (S := S) hX hY hYne rfl (def1 _).2.1
  have he : WAYBEL26.oContMaps X S.toTopStruct = WAYBEL24.ContMaps X S :=
    th18 (YELLOW_1.InclPoset_poset _) (topology_complete_LATTICE hY).2.2 (def1 _).2.1
  rw [he] at hF
  exact ⟨F, hF, hFW⟩

/-- WAYBEL29:def 3 — Theta(X, Y), sending an open subset of X × Y to its sections. -/
noncomputable def Theta (X Y : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : PRE_TOPC.isTopSpace X ∧ PRE_TOPC.isTopSpace Y ∧ Y.carrier ≠ (∅ : TarskiSet.{u})
  then Classical.choose (theta_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem def3 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (Theta X Y)
        (YELLOW_1.InclPoset (BORSUK_1.prodTop X Y).topology).carrier
        (WAYBEL24.ContMaps X (Sigma (YELLOW_1.InclPoset Y.topology))).carrier ∧
      ∀ W, W ∈ (BORSUK_1.prodTop X Y).topology →
        FUNCT_1.apply (Theta X Y) W = WAYBEL26.sectionGraph W X.carrier := by
  classical
  unfold Theta
  rw [dite_eq_left ⟨hX, hY, hYne⟩]
  exact Classical.choose_spec (theta_exists hX hY hYne)

/-- Auxiliary condition: uncurrying and currying give bijections of continuous maps. -/
def a4101 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ X : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace X → X.carrier ≠ (∅ : TarskiSet.{u}) →
  ∀ L : WAYBEL_9.TopRelStr.{u}, WAYBEL_9.isTopLattice L → WAYBEL11.isScott L →
    WAYBEL_3.isContinuous L.toRelStr → LATTICE3.isCompletePoset L.toRelStr →
  ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (WAYBEL24.ContMaps T L) S →
    WAYBEL11.isScott S →
  ∃ f g,
    FUNCT_2.isFunctionOf f (WAYBEL24.ContMaps X S).carrier
      (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L).carrier ∧
    FUNCT_2.isFunctionOf g (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L).carrier
      (WAYBEL24.ContMaps X S).carrier ∧
    WAYBEL27.isUncurrying f ∧ FUNCT_1.isOneToOne f ∧
      RELAT_1.rng f = (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L).carrier ∧
    WAYBEL27.isCurrying g ∧ FUNCT_1.isOneToOne g ∧
      RELAT_1.rng g = (WAYBEL24.ContMaps X S).carrier

/-- Auxiliary condition: uncurrying and currying give isomorphisms of continuous maps. -/
def a41019 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ X : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace X → X.carrier ≠ (∅ : TarskiSet.{u}) →
  ∀ L : WAYBEL_9.TopRelStr.{u}, WAYBEL_9.isTopLattice L → WAYBEL11.isScott L →
    WAYBEL_3.isContinuous L.toRelStr → LATTICE3.isCompletePoset L.toRelStr →
  ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (WAYBEL24.ContMaps T L) S →
    WAYBEL11.isScott S →
  ∃ f g,
    FUNCT_2.isFunctionOf f (WAYBEL24.ContMaps X S).carrier
      (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L).carrier ∧
    FUNCT_2.isFunctionOf g (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L).carrier
      (WAYBEL24.ContMaps X S).carrier ∧
    WAYBEL27.isUncurrying f ∧
      WAYBEL_0.isIsomorphic (WAYBEL24.ContMaps X S)
        (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L) f ∧
    WAYBEL27.isCurrying g ∧
      WAYBEL_0.isIsomorphic (WAYBEL24.ContMaps (BORSUK_1.prodTop X T) L)
        (WAYBEL24.ContMaps X S) g

theorem lm1 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T) :
    a4101 T ↔ a41019 T := by
  have hLn : ∀ L : WAYBEL_9.TopRelStr.{u}, LATTICE3.isCompletePoset L.toRelStr →
      L.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro L hC
    obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
    exact fun h => not_mem_empty a (h ▸ ha)
  constructor
  · intro h X hX hXn L hL hLs hLc hLC S hS hSs
    obtain ⟨f, g, hf, hg, hfu, hfi, hfo, hgc, hgi, hgo⟩ :=
      h X hX hXn L hL hLs hLc hLC S hS hSs
    have hLne := hLn L hLC
    have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := by
      change S.toRelStr.carrier ≠ _
      rw [hS]
      exact WAYBEL24.reg_ContMaps_nonempty hT.2.1 hLne
    have hA := WAYBEL24.def3 (S := X) hSn
    have hB := WAYBEL24.def3 (S := BORSUK_1.prodTop X T) hLne
    have hC := WAYBEL24.def3 (S := T) hLne
    have hP := YELLOW16.th39 X.carrier hC.1 hC.2.1
    have hAS : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X.carrier (WAYBEL24.ContMaps T L))
        (WAYBEL24.ContMaps X S) ∧
        YELLOW_0.isFull (YELLOW_1.powerRelStr X.carrier (WAYBEL24.ContMaps T L))
        (WAYBEL24.ContMaps X S) := by
      rw [← hS]
      exact ⟨hA.1, hA.2.1⟩
    have hAF := WAYBEL15.th1 hP.1 hP.2 hAS.1 hAS.2
    have hAn := WAYBEL24.reg_ContMaps_nonempty hX hSn
    have hBn := WAYBEL24.reg_ContMaps_nonempty (BORSUK_1.prodTop_isTopSpace hX hT.2.1) hLne
    exact ⟨f, g, hf, hg, hfu,
      th4 hT.1 hB.1 hB.2.1 hAF.1 hAF.2 hAn hBn hf hfu hfi hfo,
      hgc, th3 hT.1 hB.1 hB.2.1 hAF.1 hAF.2 hBn hAn hg hgc hgi hgo⟩
  · intro h X hX hXn L hL hLs hLc hLC S hS hSs
    obtain ⟨f, g, hf, hg, hfu, hfi, hgc, hgi⟩ := h X hX hXn L hL hLs hLc hLC S hS hSs
    have hLne := hLn L hLC
    have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := by
      change S.toRelStr.carrier ≠ _
      rw [hS]
      exact WAYBEL24.reg_ContMaps_nonempty hT.2.1 hLne
    have hAn := WAYBEL24.reg_ContMaps_nonempty hX hSn
    have hBn := WAYBEL24.reg_ContMaps_nonempty (BORSUK_1.prodTop_isTopSpace hX hT.2.1) hLne
    have hf' := (WAYBEL_0.th66 hAn hBn hf).mp hfi
    have hg' := (WAYBEL_0.th66 hBn hAn hg).mp hgi
    exact ⟨f, g, hf, hg, hfu, hf'.1, hf'.2.1, hgc, hg'.1, hg'.2.1⟩

private theorem top_sub {T : PRE_TOPC.TopStruct.{u}} {V : TarskiSet.{u}} (h : V ∈ T.topology) :
    V ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family V h)

/-- WAYBEL29:def 4 — alpha X sends a continuous Sierpinski-valued map to the preimage of 1. -/
noncomputable def alpha (X : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  lam (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}).carrier
    (fun g => RELAT_1.invimage g (TARSKI.singleton WAYBEL18.one1.{u}))

private theorem sierpinski_one_open :
    TARSKI.singleton WAYBEL18.one1.{u} ∈ (WAYBEL18.Sierpinski_Space.{u}).topology :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))

private theorem alpha_mem {X : PRE_TOPC.TopStruct.{u}} {g : TarskiSet.{u}}
    (hg : g ∈ (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}).carrier) :
    RELAT_1.invimage g (TARSKI.singleton WAYBEL18.one1.{u}) ∈ X.topology := by
  have hSne := WAYBEL18.Sierpinski_Space_nonempty.{u}
  obtain ⟨hf, hc⟩ := (WAYBEL26.th2 hSne).mp hg
  exact (TOPS_2.th43 hf (fun h => False.elim (hSne h))).mp hc _
    (top_sub sierpinski_one_open) sierpinski_one_open

theorem def4 {X : PRE_TOPC.TopStruct.{u}} :
    FUNCT_2.isFunctionOf (alpha X)
      (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}).carrier
      (YELLOW_1.InclPoset X.topology).carrier ∧
    ∀ g, FUNCT_2.isFunctionOf g X.carrier (WAYBEL18.Sierpinski_Space.{u}).carrier →
      PRE_TOPC.isContinuous X WAYBEL18.Sierpinski_Space.{u} g →
      FUNCT_1.apply (alpha X) g = RELAT_1.invimage g (TARSKI.singleton WAYBEL18.one1.{u}) := by
  constructor
  · apply lam_isFunctionOf
    intro g hg
    rw [(YELLOW_1.th1 _).1]
    exact alpha_mem hg
  · intro g hg hc
    exact lam_apply ((WAYBEL26.th2 WAYBEL18.Sierpinski_Space_nonempty).mpr ⟨hg, hc⟩)

private theorem alpha_inverse {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    ∃ f, FUNCT_2.isFunctionOf f (YELLOW_1.InclPoset X.topology).carrier
        (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}).carrier ∧
      WAYBEL_0.isIsomorphic (YELLOW_1.InclPoset X.topology)
        (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}) f ∧
      (∀ V, V ⊆ X.carrier → PRE_TOPC.isOpen X V →
        FUNCT_1.apply f V = FUNCT_3.chi V X.carrier) ∧
      FUNCT_1.isOneToOne f ∧ alpha X = FUNCT_1.inv f := by
  obtain ⟨f, hf, hiso, hfv⟩ := WAYBEL26.th5 hX
  have hSne := WAYBEL18.Sierpinski_Space_nonempty.{u}
  have hTn := (topology_complete_LATTICE hX).1
  have hCn := WAYBEL26.reg_oContMaps_nonempty hX hSne
  have hi := (WAYBEL_0.th66 hTn hCn hf).mp hiso
  refine ⟨f, hf, hiso, hfv, hi.1, ?_⟩
  apply FUNCT_2.th63 (def4 (X := X)).1 (inverse_bij hCn hf hi.1 hi.2.1).1
  intro g hg
  obtain ⟨hgf, hgc⟩ := (WAYBEL26.th2 hSne).mp hg
  let V := RELAT_1.invimage g (TARSKI.singleton WAYBEL18.one1.{u})
  have hV : V ∈ X.topology := alpha_mem hg
  have he : FUNCT_1.apply f V = g := by
    rw [hfv V (top_sub hV) hV]
    exact (FUNCT_3.th40 hgf).symm
  rw [def4.2 g hgf hgc]
  change V = FUNCT_1.apply (FUNCT_1.inv f) g
  have hv : V ∈ (YELLOW_1.InclPoset X.topology).carrier := by
    rw [(YELLOW_1.th1 _).1]; exact hV
  exact (FUNCT_2.th26 hf hCn hi.1 hv).symm.trans (congrArg (FUNCT_1.apply (FUNCT_1.inv f)) he)

theorem th19 {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {V : TarskiSet.{u}} (hV : V ⊆ X.carrier) (hVo : PRE_TOPC.isOpen X V) :
    FUNCT_1.apply (FUNCT_1.inv (alpha X)) V = FUNCT_3.chi V X.carrier := by
  obtain ⟨f, hf, _, hfv, hi, he⟩ := alpha_inverse hX
  rw [he, FUNCT_1.th43 (FUNCT_2.functionOf_isFunction hf) hi]
  exact hfv V hV hVo

/-- Cluster registration: alpha X is an isomorphism. -/
theorem reg_alpha_isomorphic {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    WAYBEL_0.isIsomorphic (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u})
      (YELLOW_1.InclPoset X.topology) (alpha X) := by
  obtain ⟨f, hf, hiso, _, _, he⟩ := alpha_inverse hX
  rw [he]
  exact WAYBEL_0.th68 (topology_complete_LATTICE hX).1
    (WAYBEL26.reg_oContMaps_nonempty hX WAYBEL18.Sierpinski_Space_nonempty) hf hiso

/-- Cluster registration: the inverse of alpha X is an isomorphism. -/
theorem reg_alpha_inverse_isomorphic {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    WAYBEL_0.isIsomorphic (YELLOW_1.InclPoset X.topology)
      (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}) (FUNCT_1.inv (alpha X)) :=
  YELLOW14.th10 (WAYBEL26.reg_oContMaps_nonempty hX WAYBEL18.Sierpinski_Space_nonempty)
    (topology_complete_LATTICE hX).1 (def4 (X := X)).1 (reg_alpha_isomorphic hX)

/-- Cluster registration: the specialization order of an injective T0 space carries the Scott topology. -/
theorem reg_Omega_injective_Scott {S : PRE_TOPC.TopStruct.{u}}
    (hS : T_0TOPSP.isT0TopSpace S) (hi : WAYBEL18.isInjective S) :
    WAYBEL11.isScott (WAYBEL25.Omega S) := by
  let A := Sigma (WAYBEL25.Omega S).toRelStr
  have ht : A.toTopStruct = S := WAYBEL25.th37 hS hi rfl (def1 _).2.1
  have he : A = WAYBEL25.Omega S :=
    topRelStr_eq rfl (by rw [ht]; rfl)
  exact he ▸ (def1 _).2.1

/-- Cluster registration: continuous maps into Sierpinski space form a complete poset. -/
theorem reg_oContMaps_Sierpinski_complete {X : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) :
    LATTICE3.isCompletePoset (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}) :=
  WAYBEL20.th18 (topology_complete_LATTICE hX).1
    (WAYBEL26.reg_oContMaps_nonempty hX WAYBEL18.Sierpinski_Space_nonempty)
    (WAYBEL26.th6 hX) (topology_complete_LATTICE hX).2.2

theorem th20 :
    WAYBEL25.Omega WAYBEL18.Sierpinski_Space.{u} =
      Sigma (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) := by
  have hs := reg_Omega_injective_Scott
    (S := WAYBEL18.Sierpinski_Space.{u})
    ⟨WAYBEL18.Sierpinski_Space_nonempty, WAYBEL18.Sierpinski_Space_isTopSpace,
      WAYBEL18.Sierpinski_Space_isT0⟩ WAYBEL18.Sierpinski_Space_isInjective
  exact (def1 _).2.2 _ WAYBEL26.th4 hs

/-- Cluster registration: a constant product of an injective T0 space is injective. -/
theorem reg_productTop_injective {M : TarskiSet.{u}} {S : PRE_TOPC.TopStruct.{u}}
    (hS : T_0TOPSP.isT0TopSpace S) (hi : WAYBEL18.isInjective S) :
    WAYBEL18.isInjective
      (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct S))) := by
  classical
  let J := FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct S)
  have hJ : PBOOLE.isManySortedSet M J :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1⟩
  have hv : ∀ v, v ∈ RELAT_1.rng J → v = WAYBEL18.encodeTopStruct S := by
    intro v hv
    obtain ⟨i, hiM, rfl⟩ := (FUNCT_1.def3 hJ.1.2).mp hv
    exact FUNCOP_1.th7 (hJ.2 ▸ hiM)
  apply WAYBEL18.th7 hJ (fun v h => ⟨S, hv v h⟩)
  · intro v h T he
    rw [← WAYBEL18.encodeTopStruct_inj ((hv v h).symm.trans he)]
    exact hS.1
  · intro i hiM
    have hex : ∃ T : PRE_TOPC.TopStruct.{u}, FUNCT_1.apply J i = WAYBEL18.encodeTopStruct T :=
      ⟨S, FUNCOP_1.th7 hiM⟩
    change WAYBEL18.isInjective (WAYBEL18.topAt J i)
    unfold WAYBEL18.topAt
    rw [dite_eq_left hex]
    have he : Classical.choose hex = S :=
      WAYBEL18.encodeTopStruct_inj ((Classical.choose_spec hex).symm.trans (FUNCOP_1.th7 hiM))
    rwa [he]

theorem th22 {M : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hT : T_0TOPSP.isT0TopSpace T) (hi : WAYBEL18.isInjective T) :
    WAYBEL25.Omega (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T))) =
      Sigma (YELLOW_1.product M (FUNCOP_1.mapsTo M
        (ORDERS_3.encodeRelStr (WAYBEL25.Omega T).toRelStr))) := by
  let J := FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)
  let P := WAYBEL18.productTop M J
  have hJ : PBOOLE.isManySortedSet M J :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1⟩
  have hv : ∀ v, v ∈ RELAT_1.rng J → v = WAYBEL18.encodeTopStruct T := by
    intro v hv
    obtain ⟨i, hiM, rfl⟩ := (FUNCT_1.def3 hJ.1.2).mp hv
    exact FUNCOP_1.th7 (hJ.2 ▸ hiM)
  have hPn : P.carrier ≠ (∅ : TarskiSet.{u}) := by
    apply WAYBEL18.productTop_nonempty hJ (fun v h => ⟨T, hv v h⟩)
    intro v h S he
    rw [← WAYBEL18.encodeTopStruct_inj ((hv v h).symm.trans he)]
    exact hT.1
  have hP0 : T_0TOPSP.isT0TopSpace P :=
    ⟨hPn, WAYBEL18.productTop_isTopSpace _ _, YELLOW14.reg_productConst_T0 hT.1 hT.2.1 hT.2.2⟩
  have hs := reg_Omega_injective_Scott hP0 (reg_productTop_injective (M := M) hT hi)
  rw [← th15 hs, WAYBEL25.th14 hT.1 hT.2.1]

theorem th21 {M : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hc : WAYBEL_3.isContinuous L) :
    WAYBEL25.Omega (WAYBEL18.productTop M
      (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct (Sigma L).toTopStruct))) =
    Sigma (YELLOW_1.product M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr L))) := by
  have hne : L.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
    exact fun h => not_mem_empty a (h ▸ ha)
  have hr := reg_Scott_injective_T0 (T := Sigma L) hne hL hC hc (def1 L).2.1
  have h0 : T_0TOPSP.isT0TopSpace (Sigma L).toTopStruct :=
    ⟨hne, WAYBEL11.th16 (T := L), hr.2⟩
  have he := th22 (M := M) h0 hr.1
  have ho : WAYBEL25.Omega (Sigma L).toTopStruct = Sigma L :=
    WAYBEL25.th15 (S := Sigma L) hL.2.2 hC (def1 L).2.1
  rw [ho] at he
  exact he

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

private theorem mem_funcs {A B f : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) : f ∈ FUNCT_2.Funcs A B := by
  apply (FUNCT_2.def2 A B f).mpr
  refine ⟨f, hf.1.1, rfl, FUNCT_2.functionOf_dom_eq hf hB, ?_⟩
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ _).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem funcs_mem {A B f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A B) :
    FUNCT_2.isFunctionOf f A B := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 A B f).mp hf
  exact FUNCT_2.functionOf_of hg hd hr

private theorem funcs_apply {A B f x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A B) (hx : x ∈ A) : FUNCT_1.apply f x ∈ B := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp hf
  exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hd.symm ▸ hx, rfl⟩)

private theorem const_prod_iff {M C g : TarskiSet.{u}} :
    g ∈ CARD_3.product (FUNCOP_1.mapsTo M C) ↔ g ∈ FUNCT_2.Funcs M C := by
  constructor
  · intro hg
    obtain ⟨f, hf, hgf, hd, ha⟩ := (CARD_3.def5 (FUNCOP_1.mapsTo_isFunction M C) g).mp hg
    subst g
    have hdM : RELAT_1.dom f = M := hd.trans (FUNCOP_1.th13 M C).1
    apply (FUNCT_2.def2 M C f).mpr
    refine ⟨f, hf, rfl, hdM, ?_⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hiM : i ∈ M := hdM ▸ hi
    have := ha i ((FUNCOP_1.th13 M C).1.symm ▸ hiM)
    rwa [FUNCOP_1.th7 hiM] at this
  · intro hg
    obtain ⟨f, hf, hgf, hd, hr⟩ := (FUNCT_2.def2 M C g).mp hg
    subst g
    apply (CARD_3.th9 (FUNCOP_1.mapsTo_isFunction M C) hf).mpr
    refine ⟨hd.trans (FUNCOP_1.th13 M C).1.symm, ?_⟩
    intro i hi
    have hiM : i ∈ M := (FUNCOP_1.th13 M C).1 ▸ hi
    rw [FUNCOP_1.th7 hiM]
    exact hr _ ((FUNCT_1.def3 hf.2).mpr ⟨i, hd.symm ▸ hiM, rfl⟩)

private theorem carrier_const (M A B : TarskiSet.{u}) :
    PRALG_1.Carrier M (FUNCOP_1.mapsTo M (TARSKI.pair A B)) = FUNCOP_1.mapsTo M A :=
  WAYBEL26.th30 ⟨A⟩ B M

private theorem top_const_iff {M g : TarskiSet.{u}} (Y : PRE_TOPC.TopStruct.{u}) :
    g ∈ (WAYBEL26.TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier ↔
      g ∈ FUNCT_2.Funcs M Y.carrier := by
  change g ∈ CARD_3.product (PRALG_1.Carrier M
    (FUNCOP_1.mapsTo M (TARSKI.pair Y.carrier Y.topology))) ↔ _
  rw [carrier_const]
  exact const_prod_iff

private theorem const_ms (M z : TarskiSet.{u}) :
    PBOOLE.isManySortedSet M (FUNCOP_1.mapsTo M z) :=
  ⟨FUNCOP_1.mapsTo_isFunction M z, (FUNCOP_1.th13 M z).1⟩

private theorem const_top_yielding (M : TarskiSet.{u}) (Y : PRE_TOPC.TopStruct.{u}) :
    WAYBEL18.isTopStructYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction M _).2).mp hx
  rw [(FUNCOP_1.th13 M _).1] at hi
  exact ⟨Y, FUNCOP_1.th7 hi⟩

private theorem const_top_nonempty (M : TarskiSet.{u}) {Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL18.isNonEmptyTopYielding (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)) := by
  intro x hx T hT
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction M _).2).mp hx
  rw [(FUNCOP_1.th13 M _).1] at hi
  rw [FUNCOP_1.th7 hi] at hT
  rw [← WAYBEL18.encodeTopStruct_inj hT]
  exact hYne

private theorem top_const_nonempty {M : TarskiSet.{u}} {Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    (WAYBEL26.TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier ≠
      (∅ : TarskiSet.{u}) :=
  WAYBEL18.productTop_nonempty (const_ms M _) (const_top_yielding M Y)
    (const_top_nonempty M hYne)

private theorem funcs_nonempty {A B : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.Funcs A B ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
  exact mem_ne (mem_funcs hB (WAYBEL26.lam_isFunctionOf (A := A) (F := fun _ => b) (fun _ _ => hb)))

private theorem widen {A B C f : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hBC : B ⊆ C) : FUNCT_2.isFunctionOf f A C := by
  apply FUNCT_2.functionOf_of hf.1.1 (FUNCT_2.functionOf_dom_eq hf hB)
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ _).mp hy
  exact hBC y (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem to_product_funcs {X Y : PRE_TOPC.TopStruct.{u}} {M f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier
      (WAYBEL26.TOP_prod M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))).carrier) :
    f ∈ FUNCT_2.Funcs X.carrier (FUNCT_2.Funcs M Y.carrier) :=
  mem_funcs (funcs_nonempty hYne)
    (widen (top_const_nonempty hYne) hf (fun _ hg => (top_const_iff Y).mp hg))

/-- WAYBEL29:def 5 — commute(X, M, Y), interchanging the arguments of continuous maps into a product. -/
noncomputable def commute (X : PRE_TOPC.TopStruct.{u}) (M : TarskiSet.{u})
    (Y : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  lam (WAYBEL26.oContMaps X
    (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y)))).carrier
    FUNCT_6.commute

theorem def5 {X Y : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hMne : M ≠ (∅ : TarskiSet.{u})) :
    let P := WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))
    FUNCT_2.isFunctionOf (commute X M Y) (WAYBEL26.oContMaps X P).carrier
      (YELLOW_1.powerRelStr M (WAYBEL26.oContMaps X Y)).carrier ∧
    ∀ f, FUNCT_2.isFunctionOf f X.carrier P.carrier → PRE_TOPC.isContinuous X P f →
      FUNCT_1.apply (commute X M Y) f = FUNCT_6.commute f := by
  intro P
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := top_const_nonempty hYne
  constructor
  · apply lam_isFunctionOf
    intro f hf
    obtain ⟨h1, h2⟩ := (WAYBEL26.th2 hPne).mp hf
    rw [← YELLOW_1.th28]
    exact mem_funcs (WAYBEL26.reg_oContMaps_nonempty hX hYne)
      (WAYBEL26.th31 hXne hYne hMne h1 h2)
  · intro f hf hc
    exact lam_apply ((WAYBEL26.th2 hPne).mpr ⟨hf, hc⟩)

/-- Cluster registration: commute(X, M, Y) is one-to-one and onto. -/
theorem reg_commute_bijective {X Y : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hMne : M ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.isOneToOne (commute X M Y) ∧
      RELAT_1.rng (commute X M Y) =
        (YELLOW_1.powerRelStr M (WAYBEL26.oContMaps X Y)).carrier := by
  let P := WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct Y))
  let A := WAYBEL26.oContMaps X P
  let B := YELLOW_1.powerRelStr M (WAYBEL26.oContMaps X Y)
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := top_const_nonempty hYne
  have hO := WAYBEL26.reg_oContMaps_nonempty hX hYne
  have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL26.reg_oContMaps_nonempty hX hPne
  have hF : FUNCT_2.isFunctionOf (commute X M Y) A.carrier B.carrier :=
    (def5 hX hXne hYne hMne).1
  have hAF : ∀ f, f ∈ A.carrier → f ∈ FUNCT_2.Funcs X.carrier (FUNCT_2.Funcs M Y.carrier) :=
    fun _ hf => to_product_funcs hYne ((WAYBEL26.th2 hPne).mp hf).1
  have hBF : ∀ g, g ∈ B.carrier ↔ g ∈ FUNCT_2.Funcs M (WAYBEL26.oContMaps X Y).carrier := by
    intro g
    change g ∈ (YELLOW_1.powerRelStr M _).carrier ↔ _
    rw [YELLOW_1.th28]
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAne
    exact mem_ne (FUNCT_2.th5 hF (by
      rw [← YELLOW_1.th28]; exact funcs_nonempty hO) ha)
  constructor
  · intro f g hf hg he
    have hd := FUNCT_2.functionOf_dom_eq hF hBne
    rw [hd] at hf hg
    change FUNCT_1.apply (lam A.carrier FUNCT_6.commute) f =
      FUNCT_1.apply (lam A.carrier FUNCT_6.commute) g at he
    rw [lam_apply hf, lam_apply hg] at he
    have hh := congrArg FUNCT_6.commute he
    rwa [FUNCT_6.th57 hXne hMne (hAF f hf), FUNCT_6.th57 hXne hMne (hAF g hg)] at hh
  · apply TARSKI.th1
    intro g
    constructor
    · intro hg
      obtain ⟨x, hxg⟩ := (RELAT_1.rng_iff _ _).mp hg
      exact (ZFMISC_1.th87.mp (hF.1.2 _ hxg)).2
    · intro hg
      have hgf := funcs_mem ((hBF g).mp hg)
      have hc := WAYBEL26.th33 hX hXne hYne hMne hgf
      have hmem : FUNCT_6.commute g ∈ A.carrier := (WAYBEL26.th2 hPne).mpr hc
      apply (FUNCT_1.def3 hF.1.1.2).mpr
      refine ⟨FUNCT_6.commute g, (FUNCT_2.functionOf_dom_eq hF hBne).symm ▸ hmem, ?_⟩
      change g = FUNCT_1.apply (lam A.carrier FUNCT_6.commute) (FUNCT_6.commute g)
      rw [lam_apply hmem]
      have hgg : g ∈ FUNCT_2.Funcs M (FUNCT_2.Funcs X.carrier Y.carrier) :=
        mem_funcs (funcs_nonempty hYne) (widen hO hgf (WAYBEL26.th32 hYne))
      exact (FUNCT_6.th57 hMne hXne hgg).symm

/-- Cluster registration: commuting continuous maps into a power of Sierpinski space is an isomorphism. -/
theorem reg_commute_Sierpinski_isomorphic {X : PRE_TOPC.TopStruct.{u}} {M : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isIsomorphic
      (WAYBEL26.oContMaps X (WAYBEL18.productTop M (FUNCOP_1.mapsTo M
        (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))))
      (YELLOW_1.powerRelStr M (WAYBEL26.oContMaps X WAYBEL18.Sierpinski_Space.{u}))
      (commute X M WAYBEL18.Sierpinski_Space.{u}) := by
  obtain ⟨F, hF, hi, hv⟩ := WAYBEL26.th34 hX hXne hMne
  have hSne := WAYBEL18.Sierpinski_Space_nonempty.{u}
  have hd := def5 hX hXne hSne hMne
  have he : commute X M WAYBEL18.Sierpinski_Space.{u} = F := by
    apply FUNCT_2.th63 hd.1 hF
    intro f hf
    obtain ⟨h1, h2⟩ := (WAYBEL26.th2 (top_const_nonempty hSne)).mp hf
    exact (hd.2 f h1 h2).trans (hv f h1 h2).symm
  rw [he]
  exact hi

/-- Auxiliary condition: Theta(X, T) is an isomorphism for every X. -/
def a4102 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ X : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace X → X.carrier ≠ (∅ : TarskiSet.{u}) →
    WAYBEL_0.isIsomorphic (YELLOW_1.InclPoset (BORSUK_1.prodTop X T).topology)
      (WAYBEL24.ContMaps X (Sigma (YELLOW_1.InclPoset T.topology))) (Theta X T)

/-- Auxiliary condition: continuous maps into the Scott topology have open graphs. -/
def a4103 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ X : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace X → X.carrier ≠ (∅ : TarskiSet.{u}) →
  ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset T.topology) S →
    WAYBEL11.isScott S →
  ∀ f, FUNCT_2.isFunctionOf f X.carrier S.carrier → PRE_TOPC.isContinuous X S.toTopStruct f →
    WAYBEL26.starGraph f ⊆ (BORSUK_1.prodTop X T).carrier ∧
      PRE_TOPC.isOpen (BORSUK_1.prodTop X T) (WAYBEL26.starGraph f)

/-- The membership relation between open sets and points. -/
noncomputable def membershipGraph (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product T.topology T.carrier)
    (fun p => ∃ W y, p = TARSKI.pair W y ∧ W ∈ T.topology ∧ y ∈ T.carrier ∧ y ∈ W)

/-- Auxiliary condition: the membership relation is open. -/
def a4104 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset T.topology) S →
    WAYBEL11.isScott S →
    membershipGraph T ⊆ (BORSUK_1.prodTop S.toTopStruct T).carrier ∧
      PRE_TOPC.isOpen (BORSUK_1.prodTop S.toTopStruct T) (membershipGraph T)

/-- Auxiliary condition: every open neighborhood contains the intersection of a Scott neighborhood. -/
def a4105 (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ S : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset T.topology) S →
    WAYBEL11.isScott S →
  ∀ y, y ∈ T.carrier → ∀ V, PRE_TOPC.isOpen T V → CONNSP_2.isNeighborhoodOfPoint T y V →
    ∃ H, PRE_TOPC.isOpen S.toTopStruct H ∧ V ∈ H ∧
      CONNSP_2.isNeighborhoodOfPoint T y (SETFAM_1.meet H)

theorem lm2 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4102 T) : a4103 T := by
  intro X hX hXn S hS hSs f hf hfc
  have hSe : S = Sigma (YELLOW_1.InclPoset T.topology) := (def1 _).2.2 S hS hSs
  subst S
  have hSn : (Sigma (YELLOW_1.InclPoset T.topology)).carrier ≠ (∅ : TarskiSet.{u}) :=
    (topology_complete_LATTICE hT.2.1).1
  have hCn := WAYBEL24.reg_ContMaps_nonempty hX hSn
  have hPn := (topology_complete_LATTICE (BORSUK_1.prodTop_isTopSpace hX hT.2.1)).1
  have hth := def3 hX hT.2.1 hT.1
  have hi := (WAYBEL_0.th66 hPn hCn hth.1).mp (h X hX hXn)
  have hfm := ((WAYBEL24.def3 hSn).2.2 f).mpr ⟨hf, hfc⟩
  obtain ⟨W, hW, he⟩ := (FUNCT_1.def3 hth.1.1.1.2).mp (hi.2.1.symm ▸ hfm)
  have hWo : W ∈ (BORSUK_1.prodTop X T).topology := by
    have := (FUNCT_2.functionOf_dom_eq hth.1 hCn) ▸ hW
    rwa [(YELLOW_1.th1 _).1] at this
  have hWs := top_sub hWo
  have hWr : RELAT_1.isRelation W := by
    intro p hp
    obtain ⟨x, y, _, _, he⟩ := (ZFMISC_1.def2 _ _ p).mp (hWs p hp)
    exact ⟨x, y, he⟩
  have hWd : RELAT_1.dom W ⊆ X.carrier := by
    intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff W x).mp hx
    obtain ⟨a, b, ha, _, hab⟩ := (ZFMISC_1.def2 _ _ _).mp (hWs _ hy)
    exact (XTUPLE_0.th1 hab).1.symm ▸ ha
  have hg : WAYBEL26.starGraph f = W := by
    rw [he, hth.2 W hWo]
    exact WAYBEL26.th41 hWr hWd
  rw [hg]
  exact ⟨hWs, hWo⟩

theorem th23 {X Y : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hY : PRE_TOPC.isTopSpace Y)
    (hS : YELLOW_9.isTopAugmentation (YELLOW_1.InclPoset Y.topology) S)
    {f1 f2 : TarskiSet.{u}}
    (h1 : f1 ∈ (WAYBEL24.ContMaps X S).carrier)
    (h2 : f2 ∈ (WAYBEL24.ContMaps X S).carrier)
    (hle : ORDERS_2.le (WAYBEL24.ContMaps X S) f1 f2) :
    WAYBEL26.starGraph f1 ⊆ WAYBEL26.starGraph f2 := by
  have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := by
    change S.toRelStr.carrier ≠ _
    rw [hS]
    exact (topology_complete_LATTICE hY).1
  intro p hp
  obtain ⟨a, b, rfl⟩ := WAYBEL26.starGraph_isRelation f1 p hp
  obtain ⟨ha, hb⟩ := (WAYBEL26.th38 f1 a b).mp hp
  have hf1 := ((WAYBEL24.def3 hSn).2.2 f1).mp h1
  have hf2 := ((WAYBEL24.def3 hSn).2.2 f2).mp h2
  have haX : a ∈ X.carrier := (FUNCT_2.functionOf_dom_eq hf1.1 hSn) ▸ ha
  have hl := (WAYBEL24.th20 hSn h1 h2).mp hle a haX
  rw [hS] at hl
  apply (WAYBEL26.th38 f2 a b).mpr
  exact ⟨(FUNCT_2.functionOf_dom_eq hf2.1 hSn).symm ▸ haX,
    (YELLOW_1.InclPoset_le.mp hl).2.2 b hb⟩

theorem lm3 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4103 T) : a4102 T := by
  intro X hX hXn
  let S := Sigma (YELLOW_1.InclPoset T.topology)
  let A := YELLOW_1.InclPoset (BORSUK_1.prodTop X T).topology
  let B := WAYBEL24.ContMaps X S
  have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := (topology_complete_LATTICE hT.2.1).1
  have hBn : B.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL24.reg_ContMaps_nonempty hX hSn
  have hAn : A.carrier ≠ (∅ : TarskiSet.{u}) :=
    (topology_complete_LATTICE (BORSUK_1.prodTop_isTopSpace hX hT.2.1)).1
  have hth := def3 hX hT.2.1 hT.1
  have hF : FUNCT_2.isFunctionOf (Theta X T) A.carrier B.carrier := hth.1
  have hAo : ∀ W, W ∈ A.carrier → W ∈ (BORSUK_1.prodTop X T).topology := by
    intro W hW
    rwa [(YELLOW_1.th1 _).1] at hW
  have hleft : ∀ W, W ∈ A.carrier →
      WAYBEL26.starGraph (FUNCT_1.apply (Theta X T) W) = W := by
    intro W hW
    have hWo := hAo W hW
    have hWs := top_sub hWo
    have hWr : RELAT_1.isRelation W := by
      intro p hp
      obtain ⟨x, y, _, _, he⟩ := (ZFMISC_1.def2 _ _ p).mp (hWs p hp)
      exact ⟨x, y, he⟩
    have hWd : RELAT_1.dom W ⊆ X.carrier := by
      intro x hx
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff W x).mp hx
      obtain ⟨a, b, ha, _, hab⟩ := (ZFMISC_1.def2 _ _ _).mp (hWs _ hy)
      exact (XTUPLE_0.th1 hab).1.symm ▸ ha
    rw [hth.2 W hWo]
    exact WAYBEL26.th41 hWr hWd
  have hright : ∀ f, f ∈ B.carrier →
      WAYBEL26.starGraph f ∈ A.carrier ∧
        FUNCT_1.apply (Theta X T) (WAYBEL26.starGraph f) = f := by
    intro f hf
    obtain ⟨hff, hfc⟩ := ((WAYBEL24.def3 hSn).2.2 f).mp hf
    have hg := (h X hX hXn S rfl (def1 _).2.1 f hff hfc).2
    refine ⟨by change _ ∈ (YELLOW_1.InclPoset _).carrier; rw [(YELLOW_1.th1 _).1]; exact hg, ?_⟩
    rw [hth.2 _ hg]
    have hd := FUNCT_2.functionOf_dom_eq hff hSn
    apply FUNCT_1.th2 (WAYBEL26.def5 _ _).1 hff.1.1
      ((WAYBEL26.def5 _ _).2.1.trans hd.symm)
    intro x hx
    have hxX : x ∈ X.carrier := (WAYBEL26.def5 (WAYBEL26.starGraph f) X.carrier).2.1 ▸ hx
    rw [(WAYBEL26.def5 _ _).2.2 x hxX]
    apply TARSKI.th1
    intro y
    change y ∈ RELAT_1.image (WAYBEL26.starGraph f) (TARSKI.singleton x) ↔ _
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have he := (TARSKI.def1 _ _).mp hzx
      subst z
      exact ((WAYBEL26.th38 f x y).mp hz).2
    · intro hy
      exact ⟨x, (WAYBEL26.th38 f x y).mpr ⟨hd.symm ▸ hxX, hy⟩,
        (TARSKI.def1 _ _).mpr rfl⟩
  apply (WAYBEL_0.th66 hAn hBn hF).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro W V hW hV he
    have hd := FUNCT_2.functionOf_dom_eq hF hBn
    rw [hd] at hW hV
    rw [← hleft W hW, ← hleft V hV, he]
  · apply TARSKI.th1
    intro f
    constructor
    · intro hf
      obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ _).mp hf
      exact (ZFMISC_1.th87.mp (hF.1.2 _ hx)).2
    · intro hf
      obtain ⟨hg, he⟩ := hright f hf
      exact (FUNCT_1.def3 hF.1.1.2).mpr
        ⟨_, (FUNCT_2.functionOf_dom_eq hF hBn).symm ▸ hg, he.symm⟩
  · intro W V hW hV
    constructor
    · intro hle
      obtain ⟨F, hFF, hFm, hFv⟩ := WAYBEL26.th45 (S := S) hX hT.2.1 hT.1 rfl (def1 _).2.1
      have he : WAYBEL26.oContMaps X S.toTopStruct = B :=
        th18 (YELLOW_1.InclPoset_poset _) (topology_complete_LATTICE hT.2.1).2.2 (def1 _).2.1
      have hm := hFm W V hW hV hle
      rw [he] at hm
      rw [hFv W (hAo W hW), hFv V (hAo V hV)] at hm
      rw [hth.2 W (hAo W hW), hth.2 V (hAo V hV)]
      exact hm
    · intro hle
      have hs := th23 hT.2.1 (S := S) rfl (FUNCT_2.th5 hF hBn hW)
        (FUNCT_2.th5 hF hBn hV) hle
      rw [hleft W hW, hleft V hV] at hs
      exact YELLOW_1.InclPoset_le.mpr ⟨hAo W hW, hAo V hV, hs⟩

theorem lm4 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4103 T) : a4104 T := by
  intro S hS hSs
  have hSe := (def1 _).2.2 S hS hSs
  subst S
  let S := Sigma (YELLOW_1.InclPoset T.topology)
  let f := RELAT_1.id S.carrier
  have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := (topology_complete_LATTICE hT.2.1).1
  have hfid : FUNCT_2.isFunctionOf f S.carrier S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction S.carrier)
      (RELAT_1.th45 (X := S.carrier)).1 (by rw [(RELAT_1.th45 (X := S.carrier)).2])
  have hfc : PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct f := fun P hP hPcl => by
    have hinv : RELAT_1.invimage f P = P := by
      apply TARSKI.th1
      intro x
      rw [RELAT_1.def14]
      exact ⟨fun ⟨y, hxy, hyP⟩ => ((RELAT_1.def10 S.carrier x y).mp hxy).2 ▸ hyP,
        fun hxP => ⟨x, (RELAT_1.def10 S.carrier x x).mpr ⟨hP x hxP, rfl⟩, hxP⟩⟩
    rw [hinv]
    exact hPcl
  have hg := h S.toTopStruct (WAYBEL11.th16 (T := YELLOW_1.InclPoset T.topology))
    hSn S rfl (def1 _).2.1 f hfid hfc
  have hd : RELAT_1.dom f = T.topology :=
    (RELAT_1.th45 (X := S.carrier)).1.trans (YELLOW_1.th1 _).1
  have he : WAYBEL26.starGraph f = membershipGraph T := by
    apply TARSKI.th1
    intro p
    constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := WAYBEL26.starGraph_isRelation f p hp
      obtain ⟨ha, hb⟩ := (WAYBEL26.th38 f a b).mp hp
      have haS : a ∈ S.carrier := (RELAT_1.th45 (X := S.carrier)).1 ▸ ha
      have hba : b ∈ a := by
        change b ∈ FUNCT_1.apply (RELAT_1.id S.carrier) a at hb
        rwa [FUNCT_1.th18 haS] at hb
      have haT : a ∈ T.topology := hd ▸ ha
      have hbT : b ∈ T.carrier := top_sub haT b hba
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨haT, hbT⟩, a, b, rfl, haT, hbT, hba⟩
    · intro hp
      obtain ⟨_, a, b, rfl, ha, _, hb⟩ := (AXIOMS.sep_iff _ _ _).mp hp
      apply (WAYBEL26.th38 f a b).mpr
      have haS : a ∈ S.carrier := by
        change a ∈ (YELLOW_1.InclPoset T.topology).carrier
        rwa [(YELLOW_1.th1 _).1]
      refine ⟨hd.symm ▸ ha, ?_⟩
      change b ∈ FUNCT_1.apply (RELAT_1.id S.carrier) a
      rwa [FUNCT_1.th18 haS]
  rwa [he] at hg

private theorem product_open_basis {X Y : PRE_TOPC.TopStruct.{u}} {U : TarskiSet.{u}}
    (hU : U ∈ (BORSUK_1.prodTop X Y).topology) {p : TarskiSet.{u}} (hp : p ∈ U) :
    ∃ A B, A ∈ X.topology ∧ B ∈ Y.topology ∧ p ∈ ZFMISC_1.product A B ∧
      ZFMISC_1.product A B ⊆ U := by
  obtain ⟨_, C, hC, he⟩ := (AXIOMS.sep_iff _ _ _).mp hU
  rw [he] at hp
  obtain ⟨R, hpR, hR⟩ := (TARSKI.def4 _ _).mp hp
  obtain ⟨A, B, hA, hB, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp (hC R hR)).2
  refine ⟨A, B, hA, hB, hpR, ?_⟩
  intro z hz
  rw [he]
  exact (TARSKI.def4 _ _).mpr ⟨_, hz, hR⟩

private theorem product_open_of_basis {X Y : PRE_TOPC.TopStruct.{u}} {U : TarskiSet.{u}}
    (hU : U ⊆ ZFMISC_1.product X.carrier Y.carrier)
    (h : ∀ p, p ∈ U → ∃ A B, A ∈ X.topology ∧ B ∈ Y.topology ∧
      p ∈ ZFMISC_1.product A B ∧ ZFMISC_1.product A B ⊆ U) :
    U ∈ (BORSUK_1.prodTop X Y).topology := by
  let C := AXIOMS.sep (BORSUK_1.prodRects X Y) (fun R => R ⊆ U)
  apply (AXIOMS.sep_iff _ _ _).mpr
  refine ⟨(ZFMISC_1.def1 _ _).mpr hU, C, fun _ hR => ((AXIOMS.sep_iff _ _ _).mp hR).1, ?_⟩
  apply TARSKI.th1
  intro p
  rw [TARSKI.def4]
  constructor
  · intro hp
    obtain ⟨A, B, hA, hB, hpR, hRU⟩ := h p hp
    refine ⟨_, hpR, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, hRU⟩⟩
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => hU z (hRU z hz)), A, B, hA, hB, rfl⟩
  · rintro ⟨R, hpR, hR⟩
    exact ((AXIOMS.sep_iff _ _ _).mp hR).2 p hpR

theorem lm5 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4104 T) : a4105 T := by
  intro S hS hSs y hy V hV hn
  have hyV : y ∈ V := CONNSP_2.th4 hn
  have hmem : TARSKI.pair V y ∈ membershipGraph T :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hV, hy⟩, V, y, rfl, hV, hy, hyV⟩
  obtain ⟨H, W, hH, hW, hp, hsub⟩ := product_open_basis (h S hS hSs).2 hmem
  obtain ⟨hVH, hyW⟩ := ZFMISC_1.th87.mp hp
  have hWm : W ⊆ SETFAM_1.meet H := by
    intro w hw
    have hall : ∀ A, A ∈ H → w ∈ A := by
      intro A hA
      have hm := hsub _ (ZFMISC_1.th87.mpr ⟨hA, hw⟩)
      obtain ⟨_, A1, w1, he, _, _, hw1⟩ := (AXIOMS.sep_iff _ _ _).mp hm
      obtain ⟨e1, e2⟩ := XTUPLE_0.th1 he
      rw [e1, e2]
      exact hw1
    exact (SETFAM_1.meet_sep H w).mpr
      ⟨(TARSKI.def4 _ _).mpr ⟨V, hall V hVH, hVH⟩, hall⟩
  have hmT : SETFAM_1.meet H ⊆ T.carrier := by
    intro w hw
    exact top_sub hV w (((SETFAM_1.meet_sep H w).mp hw).2 V hVH)
  exact ⟨H, hH, hVH, hmT, TOPS_1.th24 hT.2.1 (top_sub hW) hW hWm y hyW⟩

theorem lm6 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4105 T) : a4103 T := by
  intro X hX _ S hS hSs f hf hfc
  have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := by
    change S.toRelStr.carrier ≠ _
    rw [hS]
    exact (topology_complete_LATTICE hT.2.1).1
  have hfd := FUNCT_2.functionOf_dom_eq hf hSn
  have hval : ∀ x, x ∈ X.carrier → FUNCT_1.apply f x ∈ T.topology := by
    intro x hx
    have hv := FUNCT_2.th5 hf hSn hx
    change FUNCT_1.apply f x ∈ S.toRelStr.carrier at hv
    rw [hS, (YELLOW_1.th1 _).1] at hv
    exact hv
  have hsub : WAYBEL26.starGraph f ⊆ (BORSUK_1.prodTop X T).carrier := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := WAYBEL26.starGraph_isRelation f p hp
    obtain ⟨hx, hy⟩ := (WAYBEL26.th38 f x y).mp hp
    have hxX : x ∈ X.carrier := hfd ▸ hx
    exact ZFMISC_1.th87.mpr ⟨hxX, top_sub (hval x hxX) y hy⟩
  refine ⟨hsub, product_open_of_basis hsub ?_⟩
  intro p hp
  obtain ⟨x, y, rfl⟩ := WAYBEL26.starGraph_isRelation f p hp
  obtain ⟨hx, hy⟩ := (WAYBEL26.th38 f x y).mp hp
  have hxX : x ∈ X.carrier := hfd ▸ hx
  have hfx := hval x hxX
  have hn : CONNSP_2.isNeighborhoodOfPoint T y (FUNCT_1.apply f x) := by
    refine ⟨top_sub hfx, ?_⟩
    rw [(TOPS_1.th23 hT.2.1 (top_sub hfx)).1 hfx]
    exact hy
  obtain ⟨H, hH, hHH, hHn⟩ := h S hS hSs y (top_sub hfx y hy) _ hfx hn
  let A := RELAT_1.invimage f H
  let B := TOPS_1.Int T (SETFAM_1.meet H)
  have hA : A ∈ X.topology :=
    (TOPS_2.th43 hf (fun he => False.elim (hSn he))).mp hfc H (top_sub hH) hH
  have hB : B ∈ T.topology := TOPS_1.Int_isOpen hT.2.1 _
  refine ⟨A, B, hA, hB, ZFMISC_1.th87.mpr
    ⟨(FUNCT_1.def7 hf.1.1.2).mpr ⟨hx, hHH⟩, hHn.2⟩, ?_⟩
  intro q hq
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
  obtain ⟨had, haH⟩ := (FUNCT_1.def7 hf.1.1.2).mp ha
  have hbm := TOPS_1.th16 hHn.1 b hb
  exact (WAYBEL26.th38 f a b).mpr ⟨had, ((SETFAM_1.meet_sep H b).mp hbm).2 _ haH⟩

theorem lm7 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : a4105 T) : WAYBEL_3.isContinuous (YELLOW_1.InclPoset T.topology) := by
  let L := YELLOW_1.InclPoset T.topology
  let S := Sigma L
  have hLc := topology_complete_LATTICE hT.2.1
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset _
  have hcar : L.carrier = T.topology := (YELLOW_1.th1 _).1
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hLc.2.2 hP.2.2 D).1
  have hlb : YELLOW_0.isLowerBounded L := by
    refine ⟨∅, hcar.symm ▸ PRE_TOPC.th1 hT.2.1, ?_⟩
    intro B hB _
    exact YELLOW_1.InclPoset_le.mpr
      ⟨PRE_TOPC.th1 hT.2.1, hcar ▸ hB, fun z hz => False.elim (not_mem_empty z hz)⟩
  apply WAYBEL_3.reg_continuous_of_approx ⟨hLc.2.1.2.1, hP⟩ hlb hup
  intro A hA
  have hAT : A ∈ T.topology := hcar ▸ hA
  have hWB := WAYBEL_3.waybelow_sub L A
  have hsup : YELLOW_0.sup (WAYBEL_3.waybelow L A) L =
      TARSKI.union (WAYBEL_3.waybelow L A) :=
    YELLOW_1.th22 hT.2.1 hT.1 hWB
  rw [hsup]
  apply TARSKI.th1
  intro x
  constructor
  · intro hx
    have hn : CONNSP_2.isNeighborhoodOfPoint T x A := by
      refine ⟨top_sub hAT, ?_⟩
      rw [(TOPS_1.th23 hT.2.1 (top_sub hAT)).1 hAT]
      exact hx
    obtain ⟨H, hH, hAH, hHn⟩ := h S rfl (def1 L).2.1 x (top_sub hAT x hx) A hAT hn
    have hHS : H ⊆ S.carrier := top_sub hH
    have hHsc := ((def1 L).2.1 H hHS).mp hH
    let I := TOPS_1.Int T (SETFAM_1.meet H)
    have hI : I ∈ T.topology := TOPS_1.Int_isOpen hT.2.1 _
    have hIW : WAYBEL_3.isWayBelow L I A := by
      intro D hD hDn hDd hAD
      have hDsup : YELLOW_0.sup D L ∈ L.carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hLc.2.2 hP.2.2 D).1).1
      have hsH : YELLOW_0.sup D L ∈ H := hHsc.2 A _ hA hDsup hAH hAD
      obtain ⟨d, hdD, hdH⟩ := (XBOOLE_0.th3 D H).mp (hHsc.1 D hD hDn hDd hsH)
      have hdL := hD d hdD
      refine ⟨d, hdL, hdD, YELLOW_1.InclPoset_le.mpr ⟨hI, hcar ▸ hdL, ?_⟩⟩
      intro z hz
      exact ((SETFAM_1.meet_sep H z).mp (TOPS_1.th16 hHn.1 z hz)).2 d hdH
    exact (TARSKI.def4 _ _).mpr
      ⟨I, hHn.2, (AXIOMS.sep_iff _ _ _).mpr ⟨hcar.symm ▸ hI, hIW⟩⟩
  · intro hx
    obtain ⟨B, hxB, hB⟩ := (TARSKI.def4 _ _).mp hx
    have hle := WAYBEL_3.th1 hP.1 hP.2.2 hA ((AXIOMS.sep_iff _ _ _).mp hB).2
    exact (YELLOW_1.InclPoset_le.mp hle).2.2 x hxB

theorem lm8 {T : PRE_TOPC.TopStruct.{u}} (hT : T_0TOPSP.isT0TopSpace T)
    (h : WAYBEL_3.isContinuous (YELLOW_1.InclPoset T.topology)) : a4105 T := by
  intro S hS hSs y _ V hV hn
  have hSe := (def1 _).2.2 S hS hSs
  subst S
  let L := YELLOW_1.InclPoset T.topology
  have hLc := topology_complete_LATTICE hT.2.1
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset _
  have hcar : L.carrier = T.topology := (YELLOW_1.th1 _).1
  have hVL : V ∈ L.carrier := hcar.symm ▸ hV
  have hyV : y ∈ V := CONNSP_2.th4 hn
  have he : V = TARSKI.union (WAYBEL_3.waybelow L V) :=
    (h.2.2 V hVL).trans (YELLOW_1.th22 hT.2.1 hT.1 (WAYBEL_3.waybelow_sub L V))
  rw [he] at hyV
  obtain ⟨Z, hyZ, hZ⟩ := (TARSKI.def4 _ _).mp hyV
  obtain ⟨hZL, hZV⟩ := (AXIOMS.sep_iff _ _ _).mp hZ
  let H := WAYBEL_3.wayabove L Z
  have hH : PRE_TOPC.isOpen (Sigma L).toTopStruct H :=
    WAYBEL11.th36 (L := Sigma L) hLc.2.1 hLc.2.2 h (def1 L).2.1 hZL
  have hVH : V ∈ H := (AXIOMS.sep_iff _ _ _).mpr ⟨hVL, hZV⟩
  have hZT : Z ∈ T.topology := hcar ▸ hZL
  have hZm : Z ⊆ SETFAM_1.meet H := by
    intro z hz
    have hall : ∀ W, W ∈ H → z ∈ W := by
      intro W hW
      obtain ⟨hWL, hZW⟩ := (AXIOMS.sep_iff _ _ _).mp hW
      exact (YELLOW_1.InclPoset_le.mp (WAYBEL_3.th1 hP.1 hP.2.2 hWL hZW)).2.2 z hz
    exact (SETFAM_1.meet_sep H z).mpr
      ⟨(TARSKI.def4 _ _).mpr ⟨V, hall V hVH, hVH⟩, hall⟩
  have hmT : SETFAM_1.meet H ⊆ T.carrier := fun z hz =>
    top_sub hV z (((SETFAM_1.meet_sep H z).mp hz).2 V hVH)
  exact ⟨H, hH, hVH, hmT, TOPS_1.th24 hT.2.1 (top_sub hZT) hZT hZm y hyZ⟩

theorem th24 {Y : PRE_TOPC.TopStruct.{u}} (hY : T_0TOPSP.isT0TopSpace Y) :
    a4101 Y ↔ a41019 Y := lm1 hY

theorem th25 {Y : PRE_TOPC.TopStruct.{u}} (hY : T_0TOPSP.isT0TopSpace Y) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset Y.topology) ↔ a4102 Y :=
  ⟨fun h => lm3 hY (lm6 hY (lm8 hY h)),
   fun h => lm7 hY (lm5 hY (lm4 hY (lm2 hY h)))⟩

theorem th26 {Y : PRE_TOPC.TopStruct.{u}} (hY : T_0TOPSP.isT0TopSpace Y) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset Y.topology) ↔
      ∀ X : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace X → X.carrier ≠ (∅ : TarskiSet.{u}) →
      ∀ f, FUNCT_2.isFunctionOf f X.carrier (Sigma (YELLOW_1.InclPoset Y.topology)).carrier →
        PRE_TOPC.isContinuous X (Sigma (YELLOW_1.InclPoset Y.topology)).toTopStruct f →
        WAYBEL26.starGraph f ⊆ (BORSUK_1.prodTop X Y).carrier ∧
          PRE_TOPC.isOpen (BORSUK_1.prodTop X Y) (WAYBEL26.starGraph f) := by
  constructor
  · intro h X hX hXn f hf hc
    exact lm6 hY (lm8 hY h) X hX hXn (Sigma (YELLOW_1.InclPoset Y.topology)) rfl (def1 _).2.1 f hf hc
  · intro h
    apply lm7 hY
    apply lm5 hY
    apply lm4 hY
    intro X hX hXn S hS hs f hf hc
    have he := (def1 _).2.2 S hS hs
    subst S
    exact h X hX hXn f hf hc

theorem th27 {Y : PRE_TOPC.TopStruct.{u}} (hY : T_0TOPSP.isT0TopSpace Y) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset Y.topology) ↔
      membershipGraph Y ⊆
        (BORSUK_1.prodTop (Sigma (YELLOW_1.InclPoset Y.topology)).toTopStruct Y).carrier ∧
      PRE_TOPC.isOpen
        (BORSUK_1.prodTop (Sigma (YELLOW_1.InclPoset Y.topology)).toTopStruct Y)
        (membershipGraph Y) := by
  constructor
  · intro h
    exact lm4 hY (lm6 hY (lm8 hY h)) (Sigma (YELLOW_1.InclPoset Y.topology)) rfl (def1 _).2.1
  · intro h
    apply lm7 hY
    apply lm5 hY
    intro S hS hs
    have he := (def1 _).2.2 S hS hs
    subst S
    exact h

theorem th28 {Y : PRE_TOPC.TopStruct.{u}} (hY : T_0TOPSP.isT0TopSpace Y) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset Y.topology) ↔
      ∀ y, y ∈ Y.carrier → ∀ V, PRE_TOPC.isOpen Y V → CONNSP_2.isNeighborhoodOfPoint Y y V →
        ∃ H, PRE_TOPC.isOpen (Sigma (YELLOW_1.InclPoset Y.topology)).toTopStruct H ∧
          V ∈ H ∧ CONNSP_2.isNeighborhoodOfPoint Y y (SETFAM_1.meet H) := by
  constructor
  · intro h
    exact lm8 hY h (Sigma (YELLOW_1.InclPoset Y.topology)) rfl (def1 _).2.1
  · intro h
    apply lm7 hY
    intro S hS hs
    have he := (def1 _).2.2 S hS hs
    subst S
    exact h

/-- Auxiliary condition: the Scott topology of the product is the product of Scott topologies. -/
def a4112 (L : ORDERS_2.RelStr.{u}) : Prop :=
  ∀ SL : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L SL → WAYBEL11.isScott SL →
  ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
  ∀ SS : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation S SS → WAYBEL11.isScott SS →
    WAYBEL11.sigma (YELLOW_3.prodRelStr S L) =
      (BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct).topology

/-- Auxiliary condition: the Scott augmentation of the product equals the product of Scott spaces. -/
def a4113 (L : ORDERS_2.RelStr.{u}) : Prop :=
  ∀ SL : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L SL → WAYBEL11.isScott SL →
  ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
  ∀ SS : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation S SS → WAYBEL11.isScott SS →
  ∀ SSL : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation (YELLOW_3.prodRelStr S L) SSL →
    WAYBEL11.isScott SSL →
    SSL.toTopStruct = BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct

private theorem complete_nonempty {L : ORDERS_2.RelStr.{u}}
    (hC : LATTICE3.isCompletePoset L) : L.carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
  exact mem_ne ha

private theorem prod_complete {S L : ORDERS_2.RelStr.{u}}
    (hS : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L) :
    WAYBEL_0.isLATTICE (YELLOW_3.prodRelStr S L) ∧
      LATTICE3.isCompletePoset (YELLOW_3.prodRelStr S L) := by
  have hP : ORDERS_2.isPoset (YELLOW_3.prodRelStr S L) :=
    ⟨YELLOW_3.prodRelStr_reflexive hS.2.2.1 hL.2.2.1,
     YELLOW_3.prodRelStr_transitive hS.2.2.2.1 hL.2.2.2.1,
     YELLOW_3.prodRelStr_antisymmetric hS.2.2.2.2 hL.2.2.2.2⟩
  have hn := YELLOW_3.prodRelStr_nonempty (complete_nonempty hSC) (complete_nonempty hLC)
  have hc := YELLOW_3.prodRelStr_complete (complete_nonempty hSC) (complete_nonempty hLC)
    hSC hLC hS.2.2.2.2 hL.2.2.2.2
  exact ⟨WAYBEL26.complete_isLATTICE hn hP hc, hc⟩

private theorem sigma_eq {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hS : YELLOW_9.isTopAugmentation L S) (hs : WAYBEL11.isScott S) :
    S.topology = WAYBEL11.sigma L :=
  YELLOW_9.th51 hEx (complete_nonempty hC) hL.2.2 hC hS hs

theorem lm9 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hEx : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier)) :
    a4112 L ↔ a4113 L := by
  constructor
  · intro h SL hSL hSLs S hS hSC SS hSS hSSs SSL hSSL hSSLs
    have hp := prod_complete hS hSC hL hLC
    have ht : SSL.topology = (BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct).topology :=
      (sigma_eq (hEx S hS hSC) hp.1 hp.2 hSSL hSSLs).trans
        (h SL hSL hSLs S hS hSC SS hSS hSSs)
    have hc : SSL.carrier = (BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct).carrier := by
      change SSL.toRelStr.carrier =
        ZFMISC_1.product SS.toRelStr.carrier SL.toRelStr.carrier
      rw [hSSL, hSS, hSL]
      rfl
    generalize SSL.toTopStruct = A at *
    generalize BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct = B at *
    rcases A with ⟨⟨a⟩, atp, af⟩
    rcases B with ⟨⟨b⟩, btp, bf⟩
    dsimp only at ht hc
    subst b; subst btp
    rfl
  · intro h SL hSL hSLs S hS hSC SS hSS hSSs
    have hp := prod_complete hS hSC hL hLC
    have he := h SL hSL hSLs S hS hSC SS hSS hSSs
      (Sigma (YELLOW_3.prodRelStr S L)) rfl (def1 _).2.1
    rw [← he]
    exact (sigma_eq (S := Sigma (YELLOW_3.prodRelStr S L)) (hEx S hS hSC) hp.1 hp.2 rfl (def1 _).2.1).symm

theorem th29 {R1 R2 R3 : ORDERS_2.RelStr.{u}} {f1 f2 : TarskiSet.{u}}
    (h1n : R1.carrier ≠ (∅ : TarskiSet.{u})) (h2n : R2.carrier ≠ (∅ : TarskiSet.{u}))
    (h3n : R3.carrier ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 R1.carrier R3.carrier)
    (hi1 : WAYBEL_0.isIsomorphic R1 R3 f1)
    (hf2 : FUNCT_2.isFunctionOf f2 R2.carrier R3.carrier)
    (he : f2 = f1) (hi2 : WAYBEL_0.isIsomorphic R2 R3 f2) : R1 = R2 := by
  subst f2
  have hc : R1.carrier = R2.carrier :=
    (WAYBEL_0.th67 h1n h3n hf1 hi1).2.symm.trans (WAYBEL_0.th67 h2n h3n hf2 hi2).2
  have ho1 := ((WAYBEL_0.th66 h1n h3n hf1).mp hi1).2.2
  have ho2 := ((WAYBEL_0.th66 h2n h3n hf2).mp hi2).2.2
  have hr : R1.InternalRel = R2.InternalRel := by
    apply TARSKI.th1
    intro p
    constructor
    · intro hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (R1.internalRel_rel p hp)
      exact (ho2 a b (hc ▸ ha) (hc ▸ hb)).mpr ((ho1 a b ha hb).mp hp)
    · intro hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (R2.internalRel_rel p hp)
      exact (ho1 a b (hc.symm ▸ ha) (hc.symm ▸ hb)).mpr ((ho2 a b ha hb).mp hp)
  rcases R1 with ⟨⟨c1⟩, r1, q1⟩
  rcases R2 with ⟨⟨c2⟩, r2, q2⟩
  dsimp only at hc hr
  subst c2; subst r2
  rfl

/-- Auxiliary condition: the lattice of Scott-open sets is continuous. -/
def a4111 (L : ORDERS_2.RelStr.{u}) : Prop :=
  WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L))

private theorem sigma_T0 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    T_0TOPSP.isT0TopSpace (Sigma L).toTopStruct := by
  have hP := hL.2.2
  have hu : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hC hP.2.2 D).1
  exact ⟨complete_nonempty hC, WAYBEL11.th16 (T := L),
    WAYBEL25.reg_complete_Scott_T0 (T := Sigma L) hP hu (def1 L).2.1⟩

theorem lm11 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hExP : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf
      (YELLOW_3.prodRelStr (YELLOW_1.InclPoset (Sigma L).topology) L).carrier))
    (h : a4112 L) : a4111 L := by
  let SL := Sigma L
  let S := YELLOW_1.InclPoset SL.topology
  let SS := Sigma S
  let P := YELLOW_3.prodRelStr S L
  have hSL0 : T_0TOPSP.isT0TopSpace SL.toTopStruct := sigma_T0 hL hLC
  have hS := topology_complete_LATTICE hSL0.2.1
  have hP := prod_complete hS.2.1 hS.2.2 hL hLC
  have hsig : SL.topology = WAYBEL11.sigma L := sigma_eq (S := SL) hEx hL hLC rfl (def1 L).2.1
  have hprod : WAYBEL11.sigma P = (BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct).topology :=
    h SL rfl (def1 L).2.1 S hS.2.1 hS.2.2 SS rfl (def1 S).2.1
  let W := membershipGraph SL.toTopStruct
  have hmem : ∀ a b, TARSKI.pair a b ∈ W ↔ a ∈ SL.topology ∧ b ∈ L.carrier ∧ b ∈ a := by
    intro a b
    constructor
    · intro hp
      obtain ⟨_, a1, b1, he, ha, hb, hba⟩ := (AXIOMS.sep_iff _ _ _).mp hp
      obtain ⟨e1, e2⟩ := XTUPLE_0.th1 he
      subst a1; subst b1
      exact ⟨ha, hb, hba⟩
    · rintro ⟨ha, hb, hba⟩
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, a, b, rfl, ha, hb, hba⟩
  have hWsub : W ⊆ P.carrier := fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
  have hupper : ∀ a, a ∈ SL.topology → WAYBEL_0.isUpper L a :=
    fun a ha => (((def1 L).2.1 a (top_sub ha)).mp ha).2
  have hWopen : PRE_TOPC.isOpen (Sigma P).toTopStruct W := by
    apply ((def1 P).2.1 W hWsub).mpr
    constructor
    · intro D hD hDn hDd hsup
      have hsp := YELLOW_3.th46 hS.2.1.2.2.2.2 hL.2.2.2.2 hD (Or.inr
        (YELLOW_0.th17 hP.2 hP.1.2.2.2.2 D).1)
      change YELLOW_0.sup D P ∈ W at hsup
      rw [hsp] at hsup
      obtain ⟨hs1, _, hs2⟩ := (hmem _ _).mp hsup
      have hp2 : XTUPLE_0.proj2 D ⊆ L.carrier := by
        intro b hb
        obtain ⟨a, ha⟩ := (XTUPLE_0.def5 D b).mp hb
        exact (ZFMISC_1.th87.mp (hD _ ha)).2
      have hp1 : XTUPLE_0.proj1 D ⊆ S.carrier := by
        intro a ha
        obtain ⟨b, hb⟩ := (XTUPLE_0.def4 D a).mp ha
        exact (ZFMISC_1.th87.mp (hD _ hb)).1
      have hin := (((def1 L).2.1 _ (top_sub hs1)).mp hs1).1
      obtain ⟨d, hd2, hds⟩ := (XBOOLE_0.th3 _ _).mp
        (hin _ hp2 (YELLOW_3.th21 hD hDn).2 (YELLOW_3.th22 hD hDd).2 hs2)
      have hu : YELLOW_0.sup (XTUPLE_0.proj1 D) S = TARSKI.union (XTUPLE_0.proj1 D) :=
        YELLOW_1.th22 hSL0.2.1 hSL0.1 hp1
      change d ∈ YELLOW_0.sup (XTUPLE_0.proj1 D) S at hds
      rw [hu] at hds
      obtain ⟨V, hdV, hV⟩ := (TARSKI.def4 _ _).mp hds
      obtain ⟨e, hVe⟩ := (XTUPLE_0.def4 D V).mp hV
      obtain ⟨Y, hYd⟩ := (XTUPLE_0.def5 D d).mp hd2
      obtain ⟨z, hzP, hzD, h1, h2⟩ :=
        hDd _ _ (hD _ hVe) (hD _ hYd) hVe hYd
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hzP
      have hVa := (YELLOW_3.th11.mpr h1).1
      have hdb := (YELLOW_3.th11.mpr h2).2
      have haT : a ∈ SL.topology := by
        change a ∈ (YELLOW_1.InclPoset SL.topology).carrier at ha
        rwa [(YELLOW_1.th1 _).1] at ha
      have hda : d ∈ a := (YELLOW_1.InclPoset_le.mp hVa).2.2 d hdV
      have hdL : d ∈ L.carrier := hp2 d hd2
      exact (XBOOLE_0.th3 _ _).mpr
        ⟨_, hzD, (hmem a b).mpr ⟨haT, hb, hupper a haT d b hdL hb hda hdb⟩⟩
    · intro x y hx hy hxW hxy
      obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hx
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 _ _ y).mp hy
      obtain ⟨ha, hb, hba⟩ := (hmem a b).mp hxW
      obtain ⟨hac, hbd⟩ := YELLOW_3.th11.mpr hxy
      have hcT : c ∈ SL.topology := by
        change c ∈ (YELLOW_1.InclPoset SL.topology).carrier at hc
        rwa [(YELLOW_1.th1 _).1] at hc
      exact (hmem c d).mpr ⟨hcT, hd,
        (YELLOW_1.InclPoset_le.mp hac).2.2 d (hupper a ha b d hb hd hba hbd)⟩
  have h4 : a4104 SL.toTopStruct := by
    intro T hT hTs
    have he := (def1 S).2.2 T hT hTs
    subst T
    refine ⟨hWsub, ?_⟩
    change W ∈ (BORSUK_1.prodTop SS.toTopStruct SL.toTopStruct).topology
    rw [← hprod, ← sigma_eq (S := Sigma P) hExP hP.1 hP.2 rfl (def1 P).2.1]
    exact hWopen
  have hc := lm7 hSL0 (lm5 hSL0 h4)
  change WAYBEL_3.isContinuous (YELLOW_1.InclPoset SL.topology) at hc
  unfold a4111
  rwa [hsig] at hc

private theorem pair_image_sup {A B : ORDERS_2.RelStr.{u}}
    (hA : WAYBEL_0.isLATTICE A) (hAC : LATTICE3.isCompletePoset A)
    (hB : WAYBEL_0.isLATTICE B) (hBC : LATTICE3.isCompletePoset B)
    {E : TarskiSet.{u}} (hE : E ⊆ (YELLOW_3.prodRelStr A B).carrier) :
    YELLOW_0.sup E (YELLOW_3.prodRelStr A B) =
      TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 E) A) (YELLOW_0.sup (XTUPLE_0.proj2 E) B) :=
  YELLOW_3.th46 hA.2.2.2.2 hB.2.2.2.2 hE (Or.inl (prod_complete hA hAC hB hBC).2)

private theorem singleton_sup {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    YELLOW_0.sup (TARSKI.singleton x) L = x := by
  symm
  apply ((YELLOW_0.th30 hP.2.2 hx _).mpr ?_).1
  constructor
  · intro b _ hb
    rw [(TARSKI.def1 _ _).mp hb]
    exact hP.1 x hx
  · intro b _ hb
    exact hb x hx ((TARSKI.def1 _ _).mpr rfl)

private theorem section_mem (V x y : TarskiSet.{u}) :
    y ∈ RELAT_1.Im V x ↔ TARSKI.pair x y ∈ V := by
  change y ∈ RELAT_1.image V (TARSKI.singleton x) ↔ _
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have he := (TARSKI.def1 _ _).mp hzx
    subst z
    exact hz
  · intro h
    exact ⟨x, h, (TARSKI.def1 _ _).mpr rfl⟩

theorem lm10 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier))
    (h : a4111 L) : a4112 L := by
  intro SL hSL hSLs S hS hSC SS hSS hSSs
  have eL := (def1 L).2.2 SL hSL hSLs
  have eS := (def1 S).2.2 SS hSS hSSs
  subst SL; subst SS
  let P := YELLOW_3.prodRelStr S L
  have hP := prod_complete hS hSC hL hLC
  have hSL0 := sigma_T0 hL hLC
  have hSS0 := sigma_T0 hS hSC
  have hsigL : (Sigma L).topology = WAYBEL11.sigma L :=
    sigma_eq (S := Sigma L) hEx hL hLC rfl (def1 L).2.1
  have hsigP : (Sigma P).topology = WAYBEL11.sigma P :=
    sigma_eq (S := Sigma P) (hExP S hS hSC) hP.1 hP.2 rfl (def1 P).2.1
  rw [← hsigP]
  have hScP := (def1 P).2.1
  have hScS := (def1 S).2.1
  have hScL := (def1 L).2.1
  have hSP := hS.2.2
  have hLP := hL.2.2
  apply TARSKI.th1
  intro V
  constructor
  · intro hV
    have hVsub : V ⊆ P.carrier := top_sub (T := (Sigma P).toTopStruct) hV
    obtain ⟨hVin, hVup⟩ := (hScP V hVsub).mp hV
    let g := WAYBEL26.sectionGraph V S.carrier
    have hg := WAYBEL26.def5 V S.carrier
    have hgv : ∀ x, x ∈ S.carrier → FUNCT_1.apply g x = RELAT_1.Im V x := hg.2.2
    -- Each section is Scott-open.
    have hsec : ∀ x, x ∈ S.carrier → RELAT_1.Im V x ∈ (Sigma L).topology := by
      intro x hx
      have hsub : RELAT_1.Im V x ⊆ L.carrier := fun y hy =>
        (ZFMISC_1.th87.mp (hVsub _ ((section_mem V x y).mp hy))).2
      apply (hScL _ hsub).mpr
      constructor
      · intro E hE hEn hEd hsup
        let F := AXIOMS.sep P.carrier (fun p => ∃ y, y ∈ E ∧ p = TARSKI.pair x y)
        have hFP : F ⊆ P.carrier := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
        have hF1 : XTUPLE_0.proj1 F = TARSKI.singleton x := by
          apply TARSKI.th1; intro a
          constructor
          · intro ha
            obtain ⟨b, hb⟩ := (XTUPLE_0.def4 F a).mp ha
            obtain ⟨_, y, _, he⟩ := (AXIOMS.sep_iff _ _ _).mp hb
            exact (TARSKI.def1 _ _).mpr (XTUPLE_0.th1 he).1
          · intro ha
            have he := (TARSKI.def1 _ _).mp ha
            subst a
            obtain ⟨y, hy⟩ := XBOOLE_0.th7 hEn
            exact (XTUPLE_0.def4 F x).mpr ⟨y, (AXIOMS.sep_iff _ _ _).mpr
              ⟨ZFMISC_1.th87.mpr ⟨hx, hE y hy⟩, y, hy, rfl⟩⟩
        have hF2 : XTUPLE_0.proj2 F = E := by
          apply TARSKI.th1; intro b
          constructor
          · intro hb
            obtain ⟨a, ha⟩ := (XTUPLE_0.def5 F b).mp hb
            obtain ⟨_, y, hy, he⟩ := (AXIOMS.sep_iff _ _ _).mp ha
            exact (XTUPLE_0.th1 he).2.symm ▸ hy
          · intro hb
            exact (XTUPLE_0.def5 F b).mpr ⟨x, (AXIOMS.sep_iff _ _ _).mpr
              ⟨ZFMISC_1.th87.mpr ⟨hx, hE b hb⟩, b, hb, rfl⟩⟩
        have hFn : F ≠ (∅ : TarskiSet.{u}) := by
          obtain ⟨y, hy⟩ := XBOOLE_0.th7 hEn
          exact mem_ne ((AXIOMS.sep_iff _ _ _).mpr
            ⟨ZFMISC_1.th87.mpr ⟨hx, hE y hy⟩, y, hy, rfl⟩ :
              TARSKI.pair x y ∈ F)
        have hFd : WAYBEL_0.isDirected P F := by
          intro a b _ _ ha hb
          obtain ⟨_, y1, hy1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp ha
          obtain ⟨_, y2, hy2, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hb
          obtain ⟨y, hyL, hyE, h1, h2⟩ := hEd y1 y2 (hE _ hy1) (hE _ hy2) hy1 hy2
          have hm : TARSKI.pair x y ∈ F := (AXIOMS.sep_iff _ _ _).mpr
            ⟨ZFMISC_1.th87.mpr ⟨hx, hyL⟩, y, hyE, rfl⟩
          exact ⟨_, hFP _ hm, hm, YELLOW_3.th11.mp ⟨hSP.1 x hx, h1⟩,
            YELLOW_3.th11.mp ⟨hSP.1 x hx, h2⟩⟩
        have hsF : YELLOW_0.sup F P ∈ V := by
          rw [pair_image_sup hS hSC hL hLC hFP, hF1, hF2, singleton_sup hSP hx]
          exact (section_mem _ _ _).mp hsup
        obtain ⟨p, hpF, hpV⟩ := (XBOOLE_0.th3 _ _).mp (hVin F hFP hFn hFd hsF)
        obtain ⟨_, y, hy, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hpF
        exact (XBOOLE_0.th3 _ _).mpr ⟨y, hy, (section_mem _ _ _).mpr hpV⟩
      · intro y z hy hz hyV hyz
        apply (section_mem _ _ _).mpr
        exact hVup _ _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩) (ZFMISC_1.th87.mpr ⟨hx, hz⟩)
          ((section_mem _ _ _).mp hyV) (YELLOW_3.th11.mp ⟨hSP.1 x hx, hyz⟩)
    let T := Sigma (YELLOW_1.InclPoset (Sigma L).topology)
    have hTc := topology_complete_LATTICE hSL0.2.1
    have hgf : FUNCT_2.isFunctionOf g S.carrier T.carrier := by
      apply lam_isFunctionOf
      intro x hx
      change RELAT_1.Im V x ∈ (YELLOW_1.InclPoset (Sigma L).topology).carrier
      rw [(YELLOW_1.th1 _).1]
      exact hsec x hx
    -- The section map preserves directed suprema.
    have hgd : WAYBEL_0.isDirectedSupsPreserving S
        (YELLOW_1.InclPoset (Sigma L).topology) g := by
      intro D hD hDn hDd _
      let I := YELLOW_1.InclPoset (Sigma L).topology
      have hsd : YELLOW_0.sup D S ∈ S.carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hSC hSP.2.2 D).1).1
      have himg : RELAT_1.image g D ⊆ I.carrier := by
        intro z hz
        obtain ⟨x, hxz, hx⟩ := (RELAT_1.def13 _ _ _).mp hz
        have he := ((FUNCT_1.th1 hg.1.2).mp hxz).2
        rw [he, hgv x (hD x hx)]
        change _ ∈ (YELLOW_1.InclPoset (Sigma L).topology).carrier
        rw [(YELLOW_1.th1 _).1]
        exact hsec x (hD x hx)
      have his := YELLOW_0.th17 hTc.2.2 hTc.2.1.2.2.2.2 (RELAT_1.image g D)
      refine ⟨his.1, ?_⟩
      rw [YELLOW_1.th22 hSL0.2.1 hSL0.1 himg, hgv _ hsd]
      apply TARSKI.th1
      intro y
      constructor
      · intro hy
        obtain ⟨U, hyU, hU⟩ := (TARSKI.def4 _ _).mp hy
        obtain ⟨x, hxu, hx⟩ := (RELAT_1.def13 _ _ _).mp hU
        have he := ((FUNCT_1.th1 hg.1.2).mp hxu).2
        rw [he, hgv x (hD x hx)] at hyU
        have hxy := (section_mem _ _ _).mp hyU
        have hyL := (ZFMISC_1.th87.mp (hVsub _ hxy)).2
        apply (section_mem _ _ _).mpr
        exact hVup _ _ (ZFMISC_1.th87.mpr ⟨hD x hx, hyL⟩)
          (ZFMISC_1.th87.mpr ⟨hsd, hyL⟩) hxy
          (YELLOW_3.th11.mp ⟨(YELLOW_0.def9 (YELLOW_0.th17 hSC hSP.2.2 D).1).2.1
            x (hD x hx) hx, hLP.1 y hyL⟩)
      · intro hy
        have hpair := (section_mem _ _ _).mp hy
        have hyL := (ZFMISC_1.th87.mp (hVsub _ hpair)).2
        let F := AXIOMS.sep P.carrier (fun p => ∃ x, x ∈ D ∧ p = TARSKI.pair x y)
        have hFP : F ⊆ P.carrier := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
        have hF1 : XTUPLE_0.proj1 F = D := by
          apply TARSKI.th1; intro a
          constructor
          · intro ha
            obtain ⟨b, hb⟩ := (XTUPLE_0.def4 F a).mp ha
            obtain ⟨_, x, hx, he⟩ := (AXIOMS.sep_iff _ _ _).mp hb
            exact (XTUPLE_0.th1 he).1.symm ▸ hx
          · intro ha
            exact (XTUPLE_0.def4 F a).mpr ⟨y, (AXIOMS.sep_iff _ _ _).mpr
              ⟨ZFMISC_1.th87.mpr ⟨hD a ha, hyL⟩, a, ha, rfl⟩⟩
        have hF2 : XTUPLE_0.proj2 F = TARSKI.singleton y := by
          apply TARSKI.th1; intro b
          constructor
          · intro hb
            obtain ⟨a, ha⟩ := (XTUPLE_0.def5 F b).mp hb
            obtain ⟨_, x, _, he⟩ := (AXIOMS.sep_iff _ _ _).mp ha
            exact (TARSKI.def1 _ _).mpr (XTUPLE_0.th1 he).2
          · intro hb
            have he := (TARSKI.def1 _ _).mp hb
            subst b
            obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDn
            exact (XTUPLE_0.def5 F y).mpr ⟨x, (AXIOMS.sep_iff _ _ _).mpr
              ⟨ZFMISC_1.th87.mpr ⟨hD x hx, hyL⟩, x, hx, rfl⟩⟩
        have hFn : F ≠ (∅ : TarskiSet.{u}) := by
          obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDn
          exact mem_ne ((AXIOMS.sep_iff _ _ _).mpr
            ⟨ZFMISC_1.th87.mpr ⟨hD x hx, hyL⟩, x, hx, rfl⟩ : TARSKI.pair x y ∈ F)
        have hFd : WAYBEL_0.isDirected P F := by
          intro a b _ _ ha hb
          obtain ⟨_, x1, hx1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp ha
          obtain ⟨_, x2, hx2, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hb
          obtain ⟨x, hxS, hxD, h1, h2⟩ := hDd x1 x2 (hD _ hx1) (hD _ hx2) hx1 hx2
          have hm : TARSKI.pair x y ∈ F := (AXIOMS.sep_iff _ _ _).mpr
            ⟨ZFMISC_1.th87.mpr ⟨hxS, hyL⟩, x, hxD, rfl⟩
          exact ⟨_, hFP _ hm, hm, YELLOW_3.th11.mp ⟨h1, hLP.1 y hyL⟩,
            YELLOW_3.th11.mp ⟨h2, hLP.1 y hyL⟩⟩
        have hsF : YELLOW_0.sup F P ∈ V := by
          rw [pair_image_sup hS hSC hL hLC hFP, hF1, hF2, singleton_sup hLP hyL]
          exact hpair
        obtain ⟨p, hpF, hpV⟩ := (XBOOLE_0.th3 _ _).mp (hVin F hFP hFn hFd hsF)
        obtain ⟨_, x, hx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hpF
        apply (TARSKI.def4 _ _).mpr
        refine ⟨FUNCT_1.apply g x, ?_, ?_⟩
        · rw [hgv x (hD x hx)]
          exact (section_mem _ _ _).mpr hpV
        · exact (RELAT_1.def13 _ _ _).mpr
            ⟨x, (FUNCT_1.th1 hg.1.2).mpr ⟨hg.2.1.symm ▸ hD x hx, rfl⟩, hx⟩
    have hTu : WAYBEL_0.isUpComplete T.toRelStr :=
      (WAYBEL_0.th75 hTc.2.1.2.2.1 hTc.2.1.2.2.2.2).mpr
        fun D _ _ _ => (YELLOW_0.th17 hTc.2.2 hTc.2.1.2.2.2.2 D).1
    have hSu : WAYBEL_0.isUpComplete S :=
      (WAYBEL_0.th75 hSP.1 hSP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hSC hSP.2.2 D).1
    have hgc : PRE_TOPC.isContinuous (Sigma S).toTopStruct T.toTopStruct g :=
      reg_SigmaMap_continuous hSP hSu hTc.1 hTc.2.1.2.2 hTu hgf hgd
    have hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (Sigma L).topology) := by
      rw [hsigL]; exact h
    have hiso := (th25 hSL0).mp hcont (Sigma S).toTopStruct hSS0.2.1 hSS0.1
    have hth := def3 hSS0.2.1 hSL0.2.1 hSL0.1
    have hCn := WAYBEL24.reg_ContMaps_nonempty hSS0.2.1 (T := T) hTc.1
    have hPn := (topology_complete_LATTICE
      (BORSUK_1.prodTop_isTopSpace hSS0.2.1 hSL0.2.1)).1
    have hr := ((WAYBEL_0.th66 hPn hCn hth.1).mp hiso).2.1
    have hgm : g ∈ (WAYBEL24.ContMaps (Sigma S).toTopStruct T).carrier :=
      ((WAYBEL24.def3 hTc.1).2.2 g).mpr ⟨hgf, hgc⟩
    obtain ⟨W, hW, he⟩ := (FUNCT_1.def3 hth.1.1.1.2).mp (hr.symm ▸ hgm)
    have hWo : W ∈ (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct).topology := by
      have := (FUNCT_2.functionOf_dom_eq hth.1 hCn) ▸ hW
      rwa [(YELLOW_1.th1 _).1] at this
    have hWg : WAYBEL26.sectionGraph W S.carrier = g := (hth.2 W hWo).symm.trans he.symm
    have hWV : W = V := by
      apply TARSKI.th1
      intro p
      constructor
      · intro hp
        obtain ⟨x, y, hx, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (top_sub hWo p hp)
        have hy : y ∈ FUNCT_1.apply (WAYBEL26.sectionGraph W S.carrier) x := by
          rw [(WAYBEL26.def5 W S.carrier).2.2 x hx]
          exact (section_mem _ _ _).mpr hp
        rw [hWg, hgv x hx] at hy
        exact (section_mem _ _ _).mp hy
      · intro hp
        obtain ⟨x, y, hx, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hVsub p hp)
        have hy : y ∈ FUNCT_1.apply (WAYBEL26.sectionGraph W S.carrier) x := by
          rw [hWg, hgv x hx]
          exact (section_mem _ _ _).mpr hp
        rw [(WAYBEL26.def5 W S.carrier).2.2 x hx] at hy
        exact (section_mem _ _ _).mp hy
    rw [← hWV]
    exact hWo
  · intro hV
    have hVsub : V ⊆ P.carrier := top_sub hV
    apply (hScP V hVsub).mpr
    constructor
    · intro D hD hDn hDd hsup
      obtain ⟨A, B, hA, hB, hsAB, hAB⟩ := product_open_basis hV hsup
      change YELLOW_0.sup D P ∈ ZFMISC_1.product A B at hsAB
      rw [pair_image_sup hS hSC hL hLC hD] at hsAB
      obtain ⟨hsA, hsB⟩ := ZFMISC_1.th87.mp hsAB
      have hp1 : XTUPLE_0.proj1 D ⊆ S.carrier := by
        intro a ha
        obtain ⟨b, hb⟩ := (XTUPLE_0.def4 D a).mp ha
        exact (ZFMISC_1.th87.mp (hD _ hb)).1
      have hp2 : XTUPLE_0.proj2 D ⊆ L.carrier := by
        intro b hb
        obtain ⟨a, ha⟩ := (XTUPLE_0.def5 D b).mp hb
        exact (ZFMISC_1.th87.mp (hD _ ha)).2
      have hAS := (hScS A (top_sub hA)).mp hA
      have hBS := (hScL B (top_sub hB)).mp hB
      obtain ⟨a, ha, haA⟩ := (XBOOLE_0.th3 _ _).mp
        (hAS.1 _ hp1 (YELLOW_3.th21 hD hDn).1 (YELLOW_3.th22 hD hDd).1 hsA)
      obtain ⟨b, hb, hbB⟩ := (XBOOLE_0.th3 _ _).mp
        (hBS.1 _ hp2 (YELLOW_3.th21 hD hDn).2 (YELLOW_3.th22 hD hDd).2 hsB)
      obtain ⟨b', hb'⟩ := (XTUPLE_0.def4 D a).mp ha
      obtain ⟨a', ha'⟩ := (XTUPLE_0.def5 D b).mp hb
      obtain ⟨z, hzP, hzD, h1, h2⟩ := hDd _ _ (hD _ hb') (hD _ ha') hb' ha'
      obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hzP
      obtain ⟨hac, _⟩ := YELLOW_3.th11.mpr h1
      obtain ⟨_, hbd⟩ := YELLOW_3.th11.mpr h2
      have hc : c ∈ S.carrier := (ZFMISC_1.th87.mp hzP).1
      have hd : d ∈ L.carrier := (ZFMISC_1.th87.mp hzP).2
      exact (XBOOLE_0.th3 _ _).mpr ⟨_, hzD, hAB _ (ZFMISC_1.th87.mpr
        ⟨hAS.2 a c (hp1 a ha) hc haA hac, hBS.2 b d (hp2 b hb) hd hbB hbd⟩)⟩
    · intro x y hx hy hxV hxy
      obtain ⟨A, B, hA, hB, hxAB, hAB⟩ := product_open_basis hV hxV
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hx
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 _ _ y).mp hy
      obtain ⟨haA, hbB⟩ := ZFMISC_1.th87.mp hxAB
      obtain ⟨hac, hbd⟩ := YELLOW_3.th11.mpr hxy
      exact hAB _ (ZFMISC_1.th87.mpr
        ⟨((hScS A (top_sub hA)).mp hA).2 a c ha hc haA hac,
         ((hScL B (top_sub hB)).mp hB).2 b d hb hd hbB hbd⟩)

theorem th30 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier)) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L)) ↔
      ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        WAYBEL11.sigma (YELLOW_3.prodRelStr S L) =
          (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct).topology := by
  constructor
  · intro h S hS hSC
    exact lm10 hL hLC hEx hExP h (Sigma L) rfl (def1 L).2.1 S hS hSC
      (Sigma S) rfl (def1 S).2.1
  · intro h
    have hS := topology_complete_LATTICE (sigma_T0 hL hLC).2.1
    apply lm11 hL hLC hEx (hExP _ hS.2.1 hS.2.2)
    intro SL hSL hSLs S hSL' hSC SS hSS hSSs
    have eL := (def1 L).2.2 SL hSL hSLs
    have eS := (def1 S).2.2 SS hSS hSSs
    subst SL; subst SS
    exact h S hSL' hSC

theorem th31 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier)) :
    (∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        WAYBEL11.sigma (YELLOW_3.prodRelStr S L) =
          (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct).topology) ↔
    (∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        (Sigma (YELLOW_3.prodRelStr S L)).toTopStruct =
          BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct) := by
  constructor
  · intro h S hS hSC
    have h12 : a4112 L := by
      intro SL hSL hSLs R hR hRC SR hSR hSRs
      have eL := (def1 L).2.2 SL hSL hSLs
      have eR := (def1 R).2.2 SR hSR hSRs
      subst SL; subst SR
      exact h R hR hRC
    exact (lm9 hL hLC hExP).mp h12 (Sigma L) rfl (def1 L).2.1 S hS hSC
      (Sigma S) rfl (def1 S).2.1 (Sigma (YELLOW_3.prodRelStr S L)) rfl (def1 _).2.1
  · intro h S hS hSC
    have hp := prod_complete hS hSC hL hLC
    rw [← h S hS hSC]
    exact (sigma_eq (S := Sigma (YELLOW_3.prodRelStr S L))
      (hExP S hS hSC) hp.1 hp.2 rfl (def1 _).2.1).symm

theorem th32 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier)) :
    (∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        WAYBEL11.sigma (YELLOW_3.prodRelStr S L) =
          (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct).topology) ↔
    (∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        Sigma (YELLOW_3.prodRelStr S L) =
          WAYBEL25.Omega (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct)) := by
  have h31 := th31 hL hLC hExP
  constructor
  · intro h S hS hSC
    have hp := prod_complete hS hSC hL hLC
    rw [← h31.mp h S hS hSC]
    exact (WAYBEL25.th15 (S := Sigma (YELLOW_3.prodRelStr S L))
      hp.1.2.2 hp.2 (def1 _).2.1).symm
  · intro h
    apply h31.mpr
    intro S hS hSC
    rw [h S hS hSC]
    exact (WAYBEL25.def2 _).1

theorem th33 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S L).carrier)) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L)) ↔
      ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
        Sigma (YELLOW_3.prodRelStr S L) =
          WAYBEL25.Omega (BORSUK_1.prodTop (Sigma S).toTopStruct (Sigma L).toTopStruct) :=
  (th30 hL hLC hEx hExP).trans (th32 hL hLC hExP)

end WAYBEL29
