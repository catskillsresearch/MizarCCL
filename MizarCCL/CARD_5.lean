module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ORDINAL4
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.CARD_4
public import MizarCCL.VALUED_1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1

/-!
# CARD_5 — On Powers of Cardinals

Faithful Lean 4 translation of Mizar MML article CARD_5 (vendor/mml/card_5.miz),
formalizing all 39 theorems (th1–th39, 0 canceled), the isAleph mode,
the cofinality functor cf (def1), the cardinal power function powerfuncOf (def2),
and the isRegular attribute (def3).
-/

@[expose] public section

namespace CARD_5

universe u

open Classical

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem ord_mem_subset {A B : TarskiSet.{u}}
    (hB : ORDINAL1.isOrdinal B) (h : A ∈ B) : A ⊆ B :=
  hB.1 A h

private theorem ord_irrefl (A : TarskiSet.{u}) : A ∉ A :=
  fun h => ORDINAL1.th5 h (fun _ hx => hx)

private theorem ord_lt_or_ge {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) : A ∈ B ∨ B ⊆ A :=
  (ORDINAL1.th16 hB hA).symm

private theorem nat_ne_zero_not_limit {k : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hne : k ≠ ∅) : ¬ ORDINAL1.isLimitOrdinal k := by
  intro hlim
  have hω : ORDINAL1.omega ⊆ k := by
    have h0k : (∅ : TarskiSet.{u}) ∈ k :=
      ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 (ORDINAL1.th13 ORDINAL1.def11.1 hk)
        ⟨fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim, fun h => hne h.symm⟩
    have hstep : ∀ n, ORDINAL1.isOrdinal n → n ∈ ORDINAL1.omega → n ∈ k :=
      ORDINAL1.sch_TransfiniteInd (fun n => n ∈ ORDINAL1.omega → n ∈ k) fun n hnO ih hnω => by
        by_cases hn0 : n = ∅
        · exact hn0 ▸ h0k
        · -- Every nonzero n ∈ omega is a successor (since omega is the least nonzero limit ordinal)
          have hnotlim_n : ¬ ORDINAL1.isLimitOrdinal n := fun hln => by
            --Wait: we can just use ORDINAL1.def11.2! (omega is the least limit ordinal with 0 ∈ omega)
            have h0n : (∅ : TarskiSet.{u}) ∈ n :=
              ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 hnO ⟨fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim, fun h => hn0 h.symm⟩
            have hωn : ORDINAL1.omega ⊆ n := ORDINAL1.def11.2.2.2 n hnO h0n hln
            exact ord_irrefl n (hωn n hnω)
          obtain ⟨m, hmO, hnm⟩ := (ORDINAL1.th29 hnO).mp hnotlim_n
          have hmn : m ∈ n := hnm ▸ ORDINAL1.th6 m
          have hmk : m ∈ k := ih m hmn (ORDINAL1.def11.1.1 n hnω m hmn)
          exact hnm ▸ (ORDINAL1.th28 (ORDINAL1.th13 ORDINAL1.def11.1 hk)).mp hlim m hmk
    exact fun n hn => hstep n (ORDINAL1.th13 ORDINAL1.def11.1 hn) hn
  exact ord_irrefl k (hω k hk)

private theorem alef_zero : CARD_1.alef (∅ : TarskiSet.{u}) = ORDINAL1.omega :=
  CARD_1.lm1_zero.trans CARD_1.th47

private theorem sup_mem_iff_ord {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hX : X ⊆ A) (y : TarskiSet.{u}) :
    y ∈ ORDINAL2.sup X ↔ ∃ z, z ∈ X ∧ y ∈ ORDINAL1.succ z := by
  -- Let U = union { succ z | z ∈ X } = { y ∈ A | ∃ z ∈ X, y ∈ succ z }? Even simpler:
  -- Show B = ⋃_{z ∈ X} succ z is an ordinal with On X ⊆ B and B ⊆ sup X!
  have hOnX : ORDINAL1.On X = X := eq_of_mem fun x => by
    rw [ORDINAL1.def9]
    exact ⟨fun h => h.1, fun hx => ⟨hx, ORDINAL1.th13 hA (hX x hx)⟩⟩
  constructor
  · intro hy
    -- Define B = { u ∈ A | ∃ z ∈ X, u ∈ succ z } ⊆ A (an ordinal since it's a downward-closed subset of A!)
    obtain ⟨B, hB⟩ := XBOOLE_0.sch_separation A (fun u => ∃ z, z ∈ X ∧ u ∈ ORDINAL1.succ z)
    have hBsub : B ⊆ A := fun u hu => ((hB u).mp hu).1
    have hBtrans : ORDINAL1.isEpsilonTransitive B := fun u hu v hv => by
      have ⟨huA, z, hzX, huz⟩ := (hB u).mp hu
      have hzO := ORDINAL1.th13 hA (hX z hzX)
      have hvz : v ∈ ORDINAL1.succ z := (ORDINAL1.th17 hzO).1 u huz v hv
      exact (hB v).mpr ⟨hA.1 u huA v hv, z, hzX, hvz⟩
    have hBconn : ORDINAL1.isEpsilonConnected B := fun u v hu hv =>
      hA.2 u v (hBsub u hu) (hBsub v hv)
    have hBO : ORDINAL1.isOrdinal B := ⟨hBtrans, hBconn⟩
    have hOnB : ORDINAL1.On X ⊆ B := fun z hz => by
      rw [hOnX] at hz
      exact (hB z).mpr ⟨hX z hz, z, hz, ORDINAL1.th6 z⟩
    have hsupB : ORDINAL2.sup X ⊆ B := (ORDINAL2.def3 X).2 B hBO hOnB
    exact ((hB y).mp (hsupB y hy)).2
  · rintro ⟨z, hzX, hyz⟩
    have hz_in : z ∈ ORDINAL2.sup X := (ORDINAL2.def3 X).1 z (hOnX.symm ▸ hzX)
    rcases (ORDINAL1.th8 _ _).mp hyz with h | rfl
    · exact (ORDINAL2.sup_isOrdinal X).1 z hz_in y h
    · exact hz_in

private theorem sup_empty_eq : ORDINAL2.sup (∅ : TarskiSet.{u}) = ∅ := by
  have h1 : ORDINAL2.sup (∅ : TarskiSet.{u}) ⊆ ∅ :=
    (ORDINAL2.def3 ∅).2 ∅ ORDINAL1.empty_isOrdinal (fun x hx => ((XBOOLE_0.empty_iff _).mp ((ORDINAL1.def9 ∅ x).mp hx).1).elim)
  exact XBOOLE_0.def10.mpr ⟨h1, fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩

private theorem const_isCardinalFunction (X : TarskiSet.{u}) {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    CARD_3.isCardinalFunction (FUNCOP_1.mapsTo X M) := by
  refine ⟨FUNCOP_1.mapsTo_isFunction X M, fun x hx => ?_⟩
  rw [FUNCOP_1.mapsTo_dom] at hx
  rw [FUNCOP_1.th7 hx]; exact hM

private theorem inf_card_isLimitOrdinal {M : TarskiSet.{u}}
    (hM : CARD_1.isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    ORDINAL1.isLimitOrdinal M := (ORDINAL1.th28 (CARD_1.cardinal_isOrdinal hM)).mpr fun A hAM => by
  have hAO := ORDINAL1.th13 (CARD_1.cardinal_isOrdinal hM) hAM
  have hAsuccO := ORDINAL1.th17 hAO
  rcases ord_lt_or_ge hAsuccO (CARD_1.cardinal_isOrdinal hM) with hlt | hge
  · exact hlt
  · exfalso
    -- Then M ⊆ succ A, so M = succ A (since A ∈ M), hence card (succ A) = M,
    -- which for infinite A gives card A = card (succ A) = M, contradicting A ∈ M!
    have hMeq : M = ORDINAL1.succ A := XBOOLE_0.def10.mpr ⟨hge, fun x hx => by
      rcases (ORDINAL1.th8 _ _).mp hx with h | rfl
      · exact (CARD_1.cardinal_isOrdinal hM).1 A hAM x h
      · exact hAM⟩
    have hAinf : ¬ FINSET_1.isFinite A := fun hf =>
      hinf (hMeq ▸ FINSET_1.union_isFinite hf (FINSET_1.singleton_isFinite A))
    have hcard : CARD_1.card (ORDINAL1.succ A) = CARD_1.card A := by
      unfold ORDINAL1.succ
      exact (CARD_2.th78 hAinf (FINSET_1.singleton_isFinite A)).2
    rw [← hMeq, CARD_1.card_of_cardinal hM] at hcard
    have hle := CARD_1.th8 hAO
    rw [← hcard] at hle
    exact ord_irrefl A (hle A hAM)



private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (CARD_1.num1 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural zero_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem finite_of_equipotent {X Y : TarskiSet.{u}}
    (h : TARSKI.are_equipotent X Y) (hX : FINSET_1.isFinite X) : FINSET_1.isFinite Y :=
  CARD_1.th38 h hX

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (eq_of_mem fun x => ⟨fun hx => (hno ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)

private theorem card_eq_empty_iff (X : TarskiSet.{u}) : CARD_1.card X = ∅ ↔ X = ∅ := by
  constructor
  · intro h
    rw [← CARD_1.th27] at h
    obtain ⟨f, hfun, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X ∅).mp ((CARD_1.th5 X ∅).mpr h)
    refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
    have hx' : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
    have hy : FUNCT_1.apply f x ∈ RELAT_1.rng f := (FUNCT_1.def3 hfun.2).mpr ⟨x, hx', rfl⟩
    rw [hrng] at hy; exact ((XBOOLE_0.empty_iff _).mp hy).elim
  · intro h; rw [h]; exact CARD_1.th27

private theorem card_cardMul_eq {X Y : TarskiSet.{u}} :
    CARD_1.card (ZFMISC_1.product X Y) = CARD_2.cardMul (CARD_1.card X) (CARD_1.card Y) := by
  unfold CARD_2.cardMul
  exact (CARD_2.th8 (CARD_1.def2 X) (CARD_1.def2 Y)).2

private theorem cardMul_comm (M N : TarskiSet.{u}) :
    CARD_2.cardMul M N = CARD_2.cardMul N M := by
  unfold CARD_2.cardMul
  exact (CARD_2.th4 M N).2

private theorem cardMul_mono {K1 K2 M1 M2 : TarskiSet.{u}}
    (h1 : K1 ⊆ K2) (h2 : M1 ⊆ M2) :
    CARD_2.cardMul K1 M1 ⊆ CARD_2.cardMul K2 M2 :=
  CARD_1.th11 (ZFMISC_1.th96 h1 h2)

private theorem omega_subset_infinite_card {M : TarskiSet.{u}}
    (hM : CARD_1.isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    ORDINAL1.omega ⊆ M := by
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hM) ORDINAL1.def11.1 with hmem | hge
  · exact (hinf (CARD_1.th39 hmem).1).elim
  · exact hge

private theorem funcs_equipotent {X1 X2 Y1 Y2 : TarskiSet.{u}}
    (hX : TARSKI.are_equipotent X1 X2) (hY : TARSKI.are_equipotent Y1 Y2) :
    TARSKI.are_equipotent (FUNCT_2.Funcs X1 Y1) (FUNCT_2.Funcs X2 Y2) := by
  obtain ⟨fx, hfx_fun, hfx_inj, hfx_dom, hfx_rng⟩ := (WELLORD2.are_equipotent_fun X1 X2).mp hX
  obtain ⟨fy, hfy_fun, hfy_inj, hfy_dom, hfy_rng⟩ := (WELLORD2.are_equipotent_fun Y1 Y2).mp hY
  have hinvX : ∀ x2, x2 ∈ X2 → ∃ x1, x1 ∈ X1 ∧ FUNCT_1.apply fx x1 = x2 := by
    intro x2 hx2
    obtain ⟨x1, hx1, heq⟩ := (FUNCT_1.def3 hfx_fun.2).mp (hfx_rng.symm ▸ hx2)
    exact ⟨x1, hfx_dom ▸ hx1, heq.symm⟩
  have hinvY : ∀ y2, y2 ∈ Y2 → ∃ y1, y1 ∈ Y1 ∧ FUNCT_1.apply fy y1 = y2 := by
    intro y2 hx2
    obtain ⟨y1, hy1, heq⟩ := (FUNCT_1.def3 hfy_fun.2).mp (hfy_rng.symm ▸ hx2)
    exact ⟨y1, hfy_dom ▸ hy1, heq.symm⟩
  let Φ : TarskiSet.{u} → TarskiSet.{u} := fun g =>
    VALUED_1.mkFun X2 (fun x2 =>
      if h : x2 ∈ X2 then FUNCT_1.apply fy (FUNCT_1.apply g (Classical.choose (hinvX x2 h))) else ∅)
  let F := VALUED_1.mkFun (FUNCT_2.Funcs X1 Y1) Φ
  have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
  have hFdom : RELAT_1.dom F = FUNCT_2.Funcs X1 Y1 := VALUED_1.mkFun_dom _ _
  have hFinj : FUNCT_1.isOneToOne F := (FUNCT_1.def4 F).mpr fun g1 g2 hg1 hg2 heq => by
    rw [hFdom] at hg1 hg2
    rw [VALUED_1.mkFun_apply hg1, VALUED_1.mkFun_apply hg2] at heq
    obtain ⟨g1', hg1'_fun, hg1'_eq, hg1'_dom, hg1'_rng⟩ := (FUNCT_2.def2 X1 Y1 g1).mp hg1
    obtain ⟨g2', hg2'_fun, hg2'_eq, hg2'_dom, hg2'_rng⟩ := (FUNCT_2.def2 X1 Y1 g2).mp hg2
    rw [hg1'_eq] at heq ⊢; rw [hg2'_eq] at heq ⊢
    refine FUNCT_1.th2 hg1'_fun hg2'_fun (hg1'_dom.trans hg2'_dom.symm) fun x1 hx1 => ?_
    rw [hg1'_dom] at hx1
    have hx2 : FUNCT_1.apply fx x1 ∈ X2 := hfx_rng ▸ (FUNCT_1.def3 hfx_fun.2).mpr ⟨x1, hfx_dom.symm ▸ hx1, rfl⟩
    have happ := congrArg (fun k => FUNCT_1.apply k (FUNCT_1.apply fx x1)) heq
    dsimp only [Φ] at happ
    rw [VALUED_1.mkFun_apply hx2, VALUED_1.mkFun_apply hx2, dite_eq_left hx2, dite_eq_left hx2] at happ
    have hsp := Classical.choose_spec (hinvX (FUNCT_1.apply fx x1) hx2)
    have hxeq : Classical.choose (hinvX (FUNCT_1.apply fx x1) hx2) = x1 :=
      (FUNCT_1.def4 fx).mp hfx_inj _ _ (hfx_dom.symm ▸ hsp.1) (hfx_dom.symm ▸ hx1) hsp.2
    rw [hxeq] at happ
    have hy1 : FUNCT_1.apply g1' x1 ∈ Y1 := hg1'_rng _ ((FUNCT_1.def3 hg1'_fun.2).mpr ⟨x1, hg1'_dom.symm ▸ hx1, rfl⟩)
    have hy2 : FUNCT_1.apply g2' x1 ∈ Y1 := hg2'_rng _ ((FUNCT_1.def3 hg2'_fun.2).mpr ⟨x1, hg2'_dom.symm ▸ hx1, rfl⟩)
    exact (FUNCT_1.def4 fy).mp hfy_inj _ _ (hfy_dom.symm ▸ hy1) (hfy_dom.symm ▸ hy2) happ
  have hFrng : RELAT_1.rng F = FUNCT_2.Funcs X2 Y2 := eq_of_mem fun h => by
    constructor
    · intro hh
      obtain ⟨g, hg, hgh⟩ := (FUNCT_1.def3 hFfun.2).mp hh
      rw [hFdom] at hg
      rw [hgh, VALUED_1.mkFun_apply hg]
      obtain ⟨g', hg'_fun, hg'_eq, hg'_dom, hg'_rng⟩ := (FUNCT_2.def2 X1 Y1 g).mp hg
      rw [hg'_eq]
      refine (FUNCT_2.def2 X2 Y2 (Φ g')).mpr ⟨Φ g', VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun y hy => ?_⟩
      obtain ⟨x2, hx2, hy2⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
      rw [VALUED_1.mkFun_dom] at hx2
      rw [hy2, VALUED_1.mkFun_apply hx2, dite_eq_left hx2]
      have hsp := Classical.choose_spec (hinvX x2 hx2)
      have hy1 : FUNCT_1.apply g' (Classical.choose (hinvX x2 hx2)) ∈ Y1 :=
        hg'_rng _ ((FUNCT_1.def3 hg'_fun.2).mpr ⟨_, hg'_dom.symm ▸ hsp.1, rfl⟩)
      exact hfy_rng ▸ (FUNCT_1.def3 hfy_fun.2).mpr ⟨_, hfy_dom.symm ▸ hy1, rfl⟩
    · intro hh
      obtain ⟨h', hh'_fun, hh'_eq, hh'_dom, hh'_rng⟩ := (FUNCT_2.def2 X2 Y2 h).mp hh
      rw [hh'_eq]
      let g := VALUED_1.mkFun X1 (fun x1 =>
        if h1 : x1 ∈ X1 then
          Classical.choose (hinvY (FUNCT_1.apply h' (FUNCT_1.apply fx x1))
            (hh'_rng _ ((FUNCT_1.def3 hh'_fun.2).mpr ⟨FUNCT_1.apply fx x1, hh'_dom.symm ▸ (hfx_rng ▸ (FUNCT_1.def3 hfx_fun.2).mpr ⟨x1, hfx_dom.symm ▸ h1, rfl⟩), rfl⟩)))
        else ∅)
      have hg_in : g ∈ FUNCT_2.Funcs X1 Y1 := by
        refine (FUNCT_2.def2 X1 Y1 g).mpr ⟨g, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun y hy => ?_⟩
        obtain ⟨x1, hx1, hy1⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
        rw [VALUED_1.mkFun_dom] at hx1
        rw [hy1, VALUED_1.mkFun_apply hx1, dite_eq_left hx1]
        exact (Classical.choose_spec (hinvY (FUNCT_1.apply h' (FUNCT_1.apply fx x1))
          (hh'_rng _ ((FUNCT_1.def3 hh'_fun.2).mpr ⟨FUNCT_1.apply fx x1, hh'_dom.symm ▸ (hfx_rng ▸ (FUNCT_1.def3 hfx_fun.2).mpr ⟨x1, hfx_dom.symm ▸ hx1, rfl⟩), rfl⟩)))).1
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨g, hFdom.symm ▸ hg_in, ?_⟩
      rw [VALUED_1.mkFun_apply hg_in]
      refine FUNCT_1.th2 hh'_fun (VALUED_1.mkFun_isFunction _ _) (hh'_dom.trans (VALUED_1.mkFun_dom _ _).symm) fun x2 hx2 => ?_
      rw [hh'_dom] at hx2
      dsimp only [Φ]
      rw [VALUED_1.mkFun_apply hx2, dite_eq_left hx2]
      have hspX := Classical.choose_spec (hinvX x2 hx2)
      dsimp only [g]
      rw [VALUED_1.mkFun_apply hspX.1, dite_eq_left hspX.1]
      have hspY := Classical.choose_spec (hinvY (FUNCT_1.apply h' (FUNCT_1.apply fx (Classical.choose (hinvX x2 hx2))))
        (hh'_rng _ ((FUNCT_1.def3 hh'_fun.2).mpr ⟨FUNCT_1.apply fx (Classical.choose (hinvX x2 hx2)),
          hh'_dom.symm ▸ (hfx_rng ▸ (FUNCT_1.def3 hfx_fun.2).mpr ⟨_, hfx_dom.symm ▸ hspX.1, rfl⟩), rfl⟩)))
      rw [hspY.2, hspX.2]
  exact (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hFfun, hFinj, hFdom, hFrng⟩

private theorem card_funcs_eq_cardExp (X Y : TarskiSet.{u}) :
    CARD_1.card (FUNCT_2.Funcs X Y) = CARD_2.cardExp (CARD_1.card Y) (CARD_1.card X) := by
  unfold CARD_2.cardExp
  exact (CARD_1.th5 _ _).mp (funcs_equipotent (CARD_1.def2 X) (CARD_1.def2 Y))

/-! ## Basic theorems (CARD_5:1–CARD_5:14) -/

/-- CARD_5:1 (Th1) — nextcard card X = nextcard X. -/
theorem th1 (X : TarskiSet.{u}) :
    CARD_1.nextcard (CARD_1.card X) = CARD_1.nextcard X :=
  CARD_1.th16 (CARD_1.card_of_cardinal (CARD_1.card_isCardinal X))

/-- CARD_5:2 (Th2) — y ∈ Union f ↔ ∃ x, x ∈ dom f ∧ y ∈ f.x. -/
theorem th2 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (y : TarskiSet.{u}) :
    y ∈ CARD_3.Union f ↔ ∃ x, x ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f x := by
  constructor
  · intro hy
    obtain ⟨Y, hyY, hY⟩ := (TARSKI.def4 _ _).mp hy
    obtain ⟨x, hx, hfx⟩ := (FUNCT_1.def3 hf.2).mp hY
    exact ⟨x, hx, hfx ▸ hyY⟩
  · rintro ⟨x, hx, hyx⟩
    exact (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply f x, hyx, (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩⟩

/-- CARD_5:3 (Th3) — alef A is infinite. -/
theorem th3 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ¬ FINSET_1.isFinite (CARD_1.alef A) := by
  have h0A : (∅ : TarskiSet.{u}) ⊆ A := fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim
  have hω : (ORDINAL1.omega : TarskiSet.{u}) ⊆ CARD_1.alef A := by
    rcases ord_lt_or_ge ORDINAL1.empty_isOrdinal hA with hlt | hge
    · have hlt' := (CARD_1.th21 ORDINAL1.empty_isOrdinal hA).mp hlt
      rw [alef_zero] at hlt'
      exact ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.alef_isCardinal hA)) hlt'
    · have hA0 : A = ∅ := XBOOLE_0.def10.mpr ⟨hge, h0A⟩
      rw [hA0, alef_zero]
  exact fun hfin => CARD_1.omega_isInfinite (FINSET_1.subset_isFinite hω hfin)

/-- CARD_5:4 (Th4) — every infinite cardinal M is alef A for some ordinal A. -/
theorem th4 {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    ∃ A, ORDINAL1.isOrdinal A ∧ M = CARD_1.alef A := by
  have hle_alef : ∀ A, ORDINAL1.isOrdinal A → A ⊆ CARD_1.alef A :=
    ORDINAL1.sch_TransfiniteInd (fun A => A ⊆ CARD_1.alef A) fun A hA ih => by
    intro x hx
    have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 hA hx
    have hx_sub : x ⊆ CARD_1.alef x := ih x hx
    have halef_lt : CARD_1.alef x ∈ CARD_1.alef A := (CARD_1.th21 hxO hA).mp hx
    rcases ord_lt_or_ge hxO (CARD_1.cardinal_isOrdinal (CARD_1.alef_isCardinal hA)) with h | h
    · exact h
    · exact (ord_irrefl (CARD_1.alef x) (hx_sub _ (h _ halef_lt))).elim
  have hex : ∃ A, ORDINAL1.isOrdinal A ∧ M ⊆ CARD_1.alef A :=
    ⟨M, CARD_1.cardinal_isOrdinal hM, hle_alef M (CARD_1.cardinal_isOrdinal hM)⟩
  obtain ⟨A, hAO, hMA, hAmin⟩ := ORDINAL1.sch_OrdinalMin (fun A => M ⊆ CARD_1.alef A) hex
  refine ⟨A, hAO, ?_⟩
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hM) (CARD_1.cardinal_isOrdinal (CARD_1.alef_isCardinal hAO)) with hlt | hge
  · exfalso
    by_cases hA0 : A = ∅
    · subst hA0; rw [alef_zero] at hlt
      exact hinf (CARD_1.th39 hlt).1
    · by_cases hAlim : ORDINAL1.isLimitOrdinal A
      · let S := VALUED_1.mkFun A (fun B => CARD_1.alef B)
        have hSdom : RELAT_1.dom S = A := VALUED_1.mkFun_dom _ _
        have hSdomO : ORDINAL1.isTSequenceLike S := by unfold ORDINAL1.isTSequenceLike; rw [hSdom]; exact hAO
        have hSTS : ORDINAL1.isTSequence S := ⟨VALUED_1.mkFun_isFunction _ _, hSdomO⟩
        have hSrng : RELAT_1.rng S ⊆ CARD_1.alef A := fun y hy => by
          obtain ⟨B, hB, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
          rw [hSdom] at hB; rw [VALUED_1.mkFun_apply hB]
          exact (CARD_1.th21 (ORDINAL1.th13 hAO hB) hAO).mp hB
        have hSeval : ∀ B, B ∈ A → FUNCT_1.apply S B = CARD_1.alef B := fun B hB => VALUED_1.mkFun_apply hB
        have hsup := CARD_1.th20 hAO hA0 hAlim hSTS hSdom hSeval
        rw [hsup] at hlt
        have hlt_sup : M ∈ ORDINAL2.sup (RELAT_1.rng S) :=
          CARD_1.th8 (ORDINAL2.sup_isOrdinal (RELAT_1.rng S)) M hlt
        obtain ⟨y, hyrng, hMy⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal (CARD_1.alef_isCardinal hAO)) hSrng M).mp hlt_sup
        obtain ⟨B, hB, hyB⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hyrng
        rw [hSdom] at hB; rw [VALUED_1.mkFun_apply hB] at hyB
        have hBO := ORDINAL1.th13 hAO hB
        have hMsubB : M ⊆ CARD_1.alef B := by
          rw [hyB] at hMy
          rcases (ORDINAL1.th8 _ _).mp hMy with h | heq
          · exact ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.alef_isCardinal hBO)) h
          · rw [heq]
        exact ord_irrefl B (hAmin B hBO hMsubB B hB)
      · obtain ⟨B, hBO, hAB⟩ := (ORDINAL1.th29 hAO).mp hAlim
        rw [hAB, CARD_1.th19 hBO] at hlt
        have hMsub : M ⊆ CARD_1.alef B := (CARD_3.th91 hM (CARD_1.alef_isCardinal hBO)).mp hlt
        have hBA : B ∈ A := hAB ▸ ORDINAL1.th6 B
        exact ord_irrefl B (hAmin B hBO hMsub B hBA)
  · exact XBOOLE_0.def10.mpr ⟨hMA, hge⟩

/-- CARD_5:5 (Th5) — canonical isomorphism from RelIncl (order_type_of (RelIncl X)) to RelIncl X. -/
theorem th5 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hX : X ⊆ A) :
    let hwoX : WELLORD1.isWellOrdering (WELLORD2.RelIncl X) := WELLORD2.th8 hA hX
    let ot := WELLORD2.order_type_of hwoX
    let hwoOt : WELLORD1.isWellOrdering (WELLORD2.RelIncl ot) :=
      WELLORD2.th8 (WELLORD2.order_type_of_ordinal hwoX) (fun _ h => h)
    let hiso : WELLORD1.areIsomorphic (WELLORD2.RelIncl ot) (WELLORD2.RelIncl X) :=
      WELLORD1.th40 (WELLORD2.def2 hwoX)
    let phi := WELLORD1.canonical_isomorphism_of hwoOt hiso
    ORDINAL2.isOrdinalSequence phi ∧ ORDINAL2.isIncreasing phi ∧
    RELAT_1.dom phi = ot ∧ RELAT_1.rng phi = X := by
  intro hwoX ot hwoOt hiso phi
  have hIsIso : WELLORD1.isIsomorphismOf phi (WELLORD2.RelIncl ot) (WELLORD2.RelIncl X) :=
    WELLORD1.def9 hwoOt hiso
  have hfun : FUNCT_1.isFunction phi := hIsIso.1
  have hdom : RELAT_1.dom phi = ot := by rw [hIsIso.2.1, (WELLORD2.def1 ot).1]
  have hrng : RELAT_1.rng phi = X := by rw [hIsIso.2.2.1, (WELLORD2.def1 X).1]
  have hOS : ORDINAL2.isOrdinalSequence phi :=
    ⟨⟨hfun, by unfold ORDINAL1.isTSequenceLike; rw [hdom]; exact WELLORD2.order_type_of_ordinal hwoX⟩, ⟨A, hA, hrng ▸ hX⟩⟩
  have hinc : ORDINAL2.isIncreasing phi := by
    intro a b _ _ hab hb
    rw [hdom] at hb
    have ha : a ∈ ot := (WELLORD2.order_type_of_ordinal hwoX).1 b hb a hab
    have hsub : a ⊆ b := ord_mem_subset (ORDINAL1.th13 (WELLORD2.order_type_of_ordinal hwoX) hb) hab
    have hrel : TARSKI.pair a b ∈ WELLORD2.RelIncl ot := ((WELLORD2.def1 ot).2 a b ha hb).mpr hsub
    have hrel' : TARSKI.pair (FUNCT_1.apply phi a) (FUNCT_1.apply phi b) ∈ WELLORD2.RelIncl X :=
      ((hIsIso.2.2.2.2 a b).mp hrel).2.2
    have hsub' := ((WELLORD2.def1 X).2 _ _ (hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨a, hdom.symm ▸ ha, rfl⟩) (hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨b, hdom.symm ▸ hb, rfl⟩)).mp hrel'
    have hne : FUNCT_1.apply phi a ≠ FUNCT_1.apply phi b := fun heq =>
      ord_irrefl a (((FUNCT_1.def4 phi).mp hIsIso.2.2.2.1 a b (hdom.symm ▸ ha) (hdom.symm ▸ hb) heq) ▸ hab)
    have hfaO : ORDINAL1.isOrdinal (FUNCT_1.apply phi a) :=
      ORDINAL1.th13 hA (hX _ (hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨a, hdom.symm ▸ ha, rfl⟩))
    have hfbO : ORDINAL1.isOrdinal (FUNCT_1.apply phi b) :=
      ORDINAL1.th13 hA (hX _ (hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨b, hdom.symm ▸ hb, rfl⟩))
    exact ORDINAL1.th11 hfaO.1 hfbO ⟨hsub', hne⟩
  exact ⟨hOS, hinc, hdom, hrng⟩

/-- CARD_5:6 (Th6) — X ⊆ A → sup X is_cofinal_with order_type_of (RelIncl X). -/
theorem th6 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hX : X ⊆ A) :
    ORDINAL2.isCofinalWith (ORDINAL2.sup X) (WELLORD2.order_type_of (WELLORD2.th8 hA hX)) := by
  have ⟨hOS, hinc, hdom, hrng⟩ := th5 hA hX
  refine ⟨_, hOS, hdom, ?_, hinc, ?_⟩
  · rw [hrng]
    exact fun x hx => (sup_mem_iff_ord hA hX x).mpr ⟨x, hx, ORDINAL1.th6 x⟩
  · unfold ORDINAL2.sequenceSup
    rw [hrng]

/-- CARD_5:7 (Th7) — X ⊆ A → card X = card (order_type_of (RelIncl X)). -/
theorem th7 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hX : X ⊆ A) :
    CARD_1.card X = CARD_1.card (WELLORD2.order_type_of (WELLORD2.th8 hA hX)) := by
  have hwoX := WELLORD2.th8 hA hX
  have hIsIso := WELLORD1.def9
    (WELLORD2.th8 (WELLORD2.order_type_of_ordinal hwoX) (fun _ h => h))
    (WELLORD1.th40 (WELLORD2.def2 hwoX))
  have heq : TARSKI.are_equipotent (WELLORD2.order_type_of hwoX) X :=
    (WELLORD2.are_equipotent_fun _ _).mpr
      ⟨_, hIsIso.1, hIsIso.2.2.2.1, by rw [hIsIso.2.1, (WELLORD2.def1 _).1], by rw [hIsIso.2.2.1, (WELLORD2.def1 _).1]⟩
  exact ((CARD_1.th5 _ _).mp heq).symm

/-- CARD_5:8 (Th8) — for every ordinal A, ∃ B, B ⊆ card A ∧ A is_cofinal_with B. -/
theorem th8 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ∃ B, ORDINAL1.isOrdinal B ∧ B ⊆ CARD_1.card A ∧ ORDINAL2.isCofinalWith A B := by
  obtain ⟨f, hfun, _, hdom, hrng⟩ :=
    (WELLORD2.are_equipotent_fun (CARD_1.card A) A).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 A))
  let hC := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)
  obtain ⟨I, hI⟩ := XBOOLE_0.sch_separation (CARD_1.card A)
    (fun α => ∀ β, β ∈ α → FUNCT_1.apply f β ∈ FUNCT_1.apply f α)
  have hIsub : I ⊆ CARD_1.card A := fun α hα => ((hI α).mp hα).1
  let hwoI := WELLORD2.th8 hC hIsub
  let B := WELLORD2.order_type_of hwoI
  have hBO : ORDINAL1.isOrdinal B := WELLORD2.order_type_of_ordinal hwoI
  have hBsub : B ⊆ CARD_1.card A := WELLORD2.th14 hC hIsub
  refine ⟨B, hBO, hBsub, ?_⟩
  have ⟨hψOS, hψinc, hψdom, hψrng⟩ := th5 hC hIsub
  let ψ := WELLORD1.canonical_isomorphism_of (WELLORD2.th8 hBO (fun _ h => h)) (WELLORD1.th40 (WELLORD2.def2 hwoI))
  let ξ := VALUED_1.mkFun B (fun x => FUNCT_1.apply f (FUNCT_1.apply ψ x))
  have hξfun : FUNCT_1.isFunction ξ := VALUED_1.mkFun_isFunction _ _
  have hξdom : RELAT_1.dom ξ = B := VALUED_1.mkFun_dom _ _
  have hξrng : RELAT_1.rng ξ ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hξfun.2).mp hy
    rw [hξdom] at hx; rw [VALUED_1.mkFun_apply hx]
    have hψx : FUNCT_1.apply ψ x ∈ I := hψrng ▸ (FUNCT_1.def3 hψOS.1.1.2).mpr ⟨x, hψdom.symm ▸ hx, rfl⟩
    exact hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨_, hdom.symm ▸ hIsub _ hψx, rfl⟩
  have hξOS : ORDINAL2.isOrdinalSequence ξ := ⟨⟨hξfun, by unfold ORDINAL1.isTSequenceLike; rw [hξdom]; exact hBO⟩, ⟨A, hA, hξrng⟩⟩
  have hξinc : ORDINAL2.isIncreasing ξ := by
    intro a b haO hbO hab hb
    rw [hξdom] at hb
    have ha : a ∈ B := hBO.1 b hb a hab
    rw [VALUED_1.mkFun_apply ha, VALUED_1.mkFun_apply hb]
    have hψb : FUNCT_1.apply ψ b ∈ I := hψrng ▸ (FUNCT_1.def3 hψOS.1.1.2).mpr ⟨b, hψdom.symm ▸ hb, rfl⟩
    have hlt := hψinc a b haO hbO hab (hψdom.symm ▸ hb)
    exact ((hI _).mp hψb).2 _ hlt
  have hsup : A = ORDINAL2.sequenceSup ξ := eq_of_mem fun y => by
    constructor
    · intro hyA
      have hexα : ∃ α, ORDINAL1.isOrdinal α ∧ α ∈ CARD_1.card A ∧ y ⊆ FUNCT_1.apply f α := by
        obtain ⟨α, hα, hfy⟩ := (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hyA)
        rw [hdom] at hα
        exact ⟨α, ORDINAL1.th13 hC hα, hα, hfy ▸ fun _ h => h⟩
      obtain ⟨α0, hα0O, ⟨hα0C, hyα0⟩, hα0min⟩ := ORDINAL1.sch_OrdinalMin
        (fun α => α ∈ CARD_1.card A ∧ y ⊆ FUNCT_1.apply f α) hexα
      have hα0I : α0 ∈ I := (hI α0).mpr ⟨hα0C, fun β hβα => by
        have hβC : β ∈ CARD_1.card A := ord_mem_subset hC hα0C β hβα
        have hβO : ORDINAL1.isOrdinal β := ORDINAL1.th13 hC hβC
        have hfβA : FUNCT_1.apply f β ∈ A := hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨β, hdom.symm ▸ hβC, rfl⟩
        rcases ord_lt_or_ge (ORDINAL1.th13 hA hfβA) (ORDINAL1.th13 hA hyA) with hlt | hge
        · exact hyα0 _ hlt
        · exact (ord_irrefl β (hα0min β hβO ⟨hβC, hge⟩ β hβα)).elim⟩
      obtain ⟨b, hb, hψb⟩ := (FUNCT_1.def3 hψOS.1.1.2).mp (hψrng.symm ▸ hα0I)
      rw [hψdom] at hb
      have hξb : FUNCT_1.apply ξ b = FUNCT_1.apply f α0 := by rw [VALUED_1.mkFun_apply hb, ← hψb]
      have hξb_rng : FUNCT_1.apply f α0 ∈ RELAT_1.rng ξ := hξb ▸ (FUNCT_1.def3 hξfun.2).mpr ⟨b, hξdom.symm ▸ hb, rfl⟩
      have hfaO : ORDINAL1.isOrdinal (FUNCT_1.apply f α0) :=
        ORDINAL1.th13 hA (hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨α0, hdom.symm ▸ hα0C, rfl⟩)
      have hmem : y ∈ ORDINAL1.succ (FUNCT_1.apply f α0) := by
        by_cases heq : y = FUNCT_1.apply f α0
        · rw [heq]; exact ORDINAL1.th6 _
        · exact (ORDINAL1.th8 _ _).mpr (Or.inl (ORDINAL1.th11 (ORDINAL1.th13 hA hyA).1 hfaO ⟨hyα0, heq⟩))
      exact (sup_mem_iff_ord hA hξrng y).mpr ⟨FUNCT_1.apply f α0, hξb_rng, hmem⟩
    · intro hy
      obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord hA hξrng y).mp hy
      have hzA : z ∈ A := hξrng z hz
      rcases (ORDINAL1.th8 _ _).mp hyz with h | rfl
      · exact ord_mem_subset hA hzA y h
      · exact hzA
  exact ⟨ξ, hξOS, hξdom, hξrng, hξinc, hsup⟩

/-- CARD_5:9 (Th9) — existence of least ordinal (which is a cardinal) M cofinal with A. -/
theorem th9 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ∃ M, CARD_1.isCardinal M ∧ M ⊆ CARD_1.card A ∧ ORDINAL2.isCofinalWith A M ∧
      ∀ B, ORDINAL1.isOrdinal B → ORDINAL2.isCofinalWith A B → M ⊆ B := by
  have hex : ∃ B, ORDINAL1.isOrdinal B ∧ ORDINAL2.isCofinalWith A B :=
    ⟨A, hA, ORDINAL2.isCofinalWith_refl hA⟩
  obtain ⟨M, hMO, hAM, hMmin⟩ := ORDINAL1.sch_OrdinalMin
    (fun B => ORDINAL2.isCofinalWith A B) hex
  obtain ⟨B1, hB1O, hB1sub, hAB1⟩ := th8 hA
  have hMle1 : M ⊆ B1 := hMmin B1 hB1O hAB1
  have hMleC : M ⊆ CARD_1.card A := fun z hz => hB1sub z (hMle1 z hz)
  have hMcard : CARD_1.isCardinal M := by
    obtain ⟨B2, hB2O, hB2sub, hMB2⟩ := th8 hMO
    have hAB2 : ORDINAL2.isCofinalWith A B2 := ORDINAL4.th37 hA hMO hB2O hAM hMB2
    have hMB2_le : M ⊆ B2 := hMmin B2 hB2O hAB2
    have hMeq : M = CARD_1.card M :=
      XBOOLE_0.def10.mpr ⟨fun z hz => hB2sub z (hMB2_le z hz), CARD_1.th8 hMO⟩
    rw [hMeq]; exact CARD_1.card_isCardinal M
  exact ⟨M, hMcard, hMleC, hAM, fun B hBO hAB => hMmin B hBO hAB⟩

/-- CARD_5:10 — two increasing ordinal sequences with the same range are equal. -/
theorem th10 {phi psi : TarskiSet.{u}}
    (hphi : ORDINAL2.isOrdinalSequence phi) (hpsi : ORDINAL2.isOrdinalSequence psi)
    (hrng : RELAT_1.rng phi = RELAT_1.rng psi)
    (hinc1 : ORDINAL2.isIncreasing phi) (hinc2 : ORDINAL2.isIncreasing psi) :
    phi = psi := by
  have hdom1O : ORDINAL1.isOrdinal (RELAT_1.dom phi) := hphi.1.2
  have hdom2O : ORDINAL1.isOrdinal (RELAT_1.dom psi) := hpsi.1.2
  have hagree : ∀ a, ORDINAL1.isOrdinal a → a ∈ RELAT_1.dom phi → a ∈ RELAT_1.dom psi →
      FUNCT_1.apply phi a = FUNCT_1.apply psi a :=
    ORDINAL1.sch_TransfiniteInd (fun a => a ∈ RELAT_1.dom phi → a ∈ RELAT_1.dom psi → FUNCT_1.apply phi a = FUNCT_1.apply psi a) fun a haO ih ha1 ha2 => by
    have hfa_rng : FUNCT_1.apply phi a ∈ RELAT_1.rng psi := hrng ▸ (FUNCT_1.def3 hphi.1.1.2).mpr ⟨a, ha1, rfl⟩
    have hga_rng : FUNCT_1.apply psi a ∈ RELAT_1.rng phi := hrng.symm ▸ (FUNCT_1.def3 hpsi.1.1.2).mpr ⟨a, ha2, rfl⟩
    obtain ⟨b, hb2, hgb⟩ := (FUNCT_1.def3 hpsi.1.1.2).mp hfa_rng
    obtain ⟨c, hc1, hfc⟩ := (FUNCT_1.def3 hphi.1.1.2).mp hga_rng
    have hba : b = a := by
      rcases ord_lt_or_ge (ORDINAL1.th13 hdom2O hb2) haO with hlt | hge
      · have h1 := ih b hlt (ord_mem_subset hdom1O ha1 b hlt) hb2
        have h2 := hinc1 b a (ORDINAL1.th13 hdom2O hb2) haO hlt ha1
        rw [h1, ← hgb] at h2; exact (ord_irrefl _ h2).elim
      · by_cases heq : a = b
        · exact heq.symm
        · have hab : a ∈ b := ORDINAL1.th11 haO.1 (ORDINAL1.th13 hdom2O hb2) ⟨hge, heq⟩
          have hlt2 : FUNCT_1.apply psi a ∈ FUNCT_1.apply phi a := hgb.symm ▸ hinc2 a b haO (ORDINAL1.th13 hdom2O hb2) hab hb2
          rw [hfc] at hlt2
          rcases ord_lt_or_ge (ORDINAL1.th13 hdom1O hc1) haO with hca | hac
          · have h1 := ih c hca hc1 (ord_mem_subset hdom2O ha2 c hca)
            have h2 := hinc2 c a (ORDINAL1.th13 hdom1O hc1) haO hca ha2
            rw [← h1, ← hfc] at h2; exact (ord_irrefl _ h2).elim
          · by_cases hca' : a = c
            · rw [← hca'] at hlt2; exact (ord_irrefl _ hlt2).elim
            · have hac' : a ∈ c := ORDINAL1.th11 haO.1 (ORDINAL1.th13 hdom1O hc1) ⟨hac, hca'⟩
              obtain ⟨W, hWO, hWrng⟩ := hphi.2
              have hfaO := ORDINAL1.th13 hWO (hWrng _ ((FUNCT_1.def3 hphi.1.1.2).mpr ⟨a, ha1, rfl⟩))
              exact (ORDINAL1.th5 (hinc1 a c haO (ORDINAL1.th13 hdom1O hc1) hac' hc1) (ord_mem_subset hfaO hlt2)).elim
    rw [hba] at hgb; exact hgb
  have hdom_eq : RELAT_1.dom phi = RELAT_1.dom psi := by
    rcases ord_lt_or_ge hdom1O hdom2O with hlt | hge
    · exfalso
      have h1 : FUNCT_1.apply psi (RELAT_1.dom phi) ∈ RELAT_1.rng phi :=
        hrng.symm ▸ (FUNCT_1.def3 hpsi.1.1.2).mpr ⟨RELAT_1.dom phi, hlt, rfl⟩
      obtain ⟨c, hc1, hfc⟩ := (FUNCT_1.def3 hphi.1.1.2).mp h1
      have hc2 : c ∈ RELAT_1.dom psi := ord_mem_subset hdom2O hlt c hc1
      have heq := hagree c (ORDINAL1.th13 hdom1O hc1) hc1 hc2
      have hlt2 := hinc2 c (RELAT_1.dom phi) (ORDINAL1.th13 hdom1O hc1) hdom1O hc1 hlt
      rw [← heq, ← hfc] at hlt2; exact ord_irrefl _ hlt2
    · by_cases heq : RELAT_1.dom phi = RELAT_1.dom psi
      · exact heq
      · exfalso
        have hlt : RELAT_1.dom psi ∈ RELAT_1.dom phi := ORDINAL1.th11 hdom2O.1 hdom1O ⟨hge, fun h => heq h.symm⟩
        have h1 : FUNCT_1.apply phi (RELAT_1.dom psi) ∈ RELAT_1.rng psi :=
          hrng ▸ (FUNCT_1.def3 hphi.1.1.2).mpr ⟨RELAT_1.dom psi, hlt, rfl⟩
        obtain ⟨c, hc2, hgc⟩ := (FUNCT_1.def3 hpsi.1.1.2).mp h1
        have hc1 : c ∈ RELAT_1.dom phi := ord_mem_subset hdom1O hlt c hc2
        have heq' := hagree c (ORDINAL1.th13 hdom2O hc2) hc1 hc2
        have hlt2 := hinc1 c (RELAT_1.dom psi) (ORDINAL1.th13 hdom2O hc2) hdom2O hc2 hlt
        rw [heq', ← hgc] at hlt2; exact ord_irrefl _ hlt2
  exact FUNCT_1.th2 hphi.1.1 hpsi.1.1 hdom_eq fun a ha =>
    hagree a (ORDINAL1.th13 hdom1O ha) ha (hdom_eq ▸ ha)

/-- CARD_5:11 (Th11) — increasing ordinal sequence is one-to-one. -/
theorem th11 {phi : TarskiSet.{u}}
    (hphi : ORDINAL2.isOrdinalSequence phi) (hinc : ORDINAL2.isIncreasing phi) :
    FUNCT_1.isOneToOne phi := (FUNCT_1.def4 phi).mpr fun a b ha hb heq => by
  have hO := hphi.1.2
  rcases ord_lt_or_ge (ORDINAL1.th13 hO ha) (ORDINAL1.th13 hO hb) with hlt | hge
  · exact (ord_irrefl _ (heq ▸ hinc a b (ORDINAL1.th13 hO ha) (ORDINAL1.th13 hO hb) hlt hb)).elim
  · by_cases hab : a = b
    · exact hab
    · have hba : b ∈ a := ORDINAL1.th11 (ORDINAL1.th13 hO hb).1 (ORDINAL1.th13 hO ha) ⟨hge, fun h => hab h.symm⟩
      exact (ord_irrefl _ (heq ▸ hinc b a (ORDINAL1.th13 hO hb) (ORDINAL1.th13 hO ha) hba ha)).elim

/-- CARD_5:12 (Th12) — (phi ^ psi) | (dom phi) = phi. -/
theorem th12 {phi psi : TarskiSet.{u}}
    (hphi : ORDINAL1.isTSequence phi) (hpsi : ORDINAL1.isTSequence psi) :
    RELAT_1.restrict (ORDINAL4.concat phi psi) (RELAT_1.dom phi) = phi := by
  have hcat := ORDINAL4.def1 hphi hpsi
  have hres_fun : FUNCT_1.isFunction (RELAT_1.restrict (ORDINAL4.concat phi psi) (RELAT_1.dom phi)) :=
    FUNCT_1.restrict_isFunction hcat.1.1
  have hdom_sub : RELAT_1.dom phi ⊆ RELAT_1.dom (ORDINAL4.concat phi psi) := by
    rw [hcat.2.1]; exact (ORDINAL3.th24 hphi.2 hpsi.2).1
  have hres_dom : RELAT_1.dom (RELAT_1.restrict (ORDINAL4.concat phi psi) (RELAT_1.dom phi)) = RELAT_1.dom phi := by
    rw [RELAT_1.th61]
    exact eq_of_mem fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hdom_sub x hx, hx⟩⟩
  refine FUNCT_1.th2 hres_fun hphi.1 hres_dom fun x hx => ?_
  rw [hres_dom] at hx
  rw [FUNCT_1.th49 hcat.1.1.2 hx, hcat.2.2.1 x (ORDINAL1.th13 hphi.2 hx) hx]

/-- CARD_5:13 — for nonempty X, card { Y ⊆ X | card Y ∈ M } ⊆ M * exp(card X, M). -/
theorem th13 {X M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (hXne : X ≠ ∅) :
    let S := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => CARD_1.card Y ∈ M))
    CARD_1.card S ⊆ CARD_2.cardMul M (CARD_2.cardExp (CARD_1.card X) M) := by
  intro S
  have hS := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool X) (fun Y => CARD_1.card Y ∈ M))
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
  let A := ZFMISC_1.product M (FUNCT_2.Funcs M X)
  let F := VALUED_1.mkFun A (fun z => RELAT_1.image (XTUPLE_0.snd z) (XTUPLE_0.fst z))
  have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
  have hFdom : RELAT_1.dom F = A := VALUED_1.mkFun_dom _ _
  have hSsub : S ⊆ RELAT_1.rng F := by
    intro Y hYS
    have ⟨hYbool, hYM⟩ := (hS Y).mp hYS
    have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp hYbool
    by_cases hY0 : Y = ∅
    · subst hY0
      have h0M : (∅ : TarskiSet.{u}) ∈ M := CARD_1.th27 ▸ hYM
      let f := VALUED_1.mkFun M (fun _ => x0)
      have hf : f ∈ FUNCT_2.Funcs M X :=
        (FUNCT_2.def2 M X f).mpr ⟨f, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun y hy => by
          obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
          rw [VALUED_1.mkFun_dom] at hu; rw [VALUED_1.mkFun_apply hu]; exact hx0⟩
      have hp : TARSKI.pair (∅ : TarskiSet.{u}) f ∈ A := (ZFMISC_1.def2 _ _ _).mpr ⟨∅, f, h0M, hf, rfl⟩
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair ∅ f, hFdom.symm ▸ hp, ?_⟩
      rw [VALUED_1.mkFun_apply hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact eq_of_mem fun y => ⟨fun hy => ((XBOOLE_0.empty_iff _).mp hy).elim, fun hy => by
        obtain ⟨u, _, hu⟩ := (RELAT_1.def13 _ _ _).mp hy; exact ((XBOOLE_0.empty_iff _).mp hu).elim⟩
    · obtain ⟨g, hgfun, _, hgdom, hgrng⟩ :=
        (WELLORD2.are_equipotent_fun (CARD_1.card Y) Y).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 Y))
      let f := VALUED_1.mkFun M (fun u => if u ∈ CARD_1.card Y then FUNCT_1.apply g u else x0)
      have hf : f ∈ FUNCT_2.Funcs M X :=
        (FUNCT_2.def2 M X f).mpr ⟨f, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun y hy => by
          obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
          rw [VALUED_1.mkFun_dom] at hu; rw [VALUED_1.mkFun_apply hu]
          split
          · rename_i huY; exact hYX _ (hgrng ▸ (FUNCT_1.def3 hgfun.2).mpr ⟨u, hgdom.symm ▸ huY, rfl⟩)
          · exact hx0⟩
      have hp : TARSKI.pair (CARD_1.card Y) f ∈ A := (ZFMISC_1.def2 _ _ _).mpr ⟨CARD_1.card Y, f, hYM, hf, rfl⟩
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair (CARD_1.card Y) f, hFdom.symm ▸ hp, ?_⟩
      rw [VALUED_1.mkFun_apply hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have hCYM : CARD_1.card Y ⊆ M := ord_mem_subset (CARD_1.cardinal_isOrdinal hM) hYM
      exact eq_of_mem fun y => by
        constructor
        · intro hyY
          obtain ⟨u, hu, hgu⟩ := (FUNCT_1.def3 hgfun.2).mp (hgrng.symm ▸ hyY)
          rw [hgdom] at hu
          refine (RELAT_1.def13 _ _ _).mpr ⟨u, ?_, hu⟩
          have huM : u ∈ M := hCYM u hu
          have happ : FUNCT_1.apply f u = y := by
            rw [VALUED_1.mkFun_apply huM, ite_eq_left hu, ← hgu]
          exact happ ▸ (FUNCT_1.def2 (f := f) (x := u)).1 ((VALUED_1.mkFun_dom _ _).symm ▸ huM)
        · intro hy
          obtain ⟨u, hpu, huY⟩ := (RELAT_1.def13 _ _ _).mp hy
          have huM : u ∈ M := hCYM u huY
          have hyf : y = FUNCT_1.apply f u :=
            (VALUED_1.mkFun_isFunction _ _).2 u y (FUNCT_1.apply f u) hpu ((FUNCT_1.def2 (f := f) (x := u)).1 ((VALUED_1.mkFun_dom _ _).symm ▸ huM))
          rw [hyf, VALUED_1.mkFun_apply huM, ite_eq_left huY]
          exact hgrng ▸ (FUNCT_1.def3 hgfun.2).mpr ⟨u, hgdom.symm ▸ huY, rfl⟩
  have h1 := CARD_1.th11 hSsub
  have h2 : CARD_1.card (RELAT_1.rng F) ⊆ CARD_1.card (RELAT_1.dom F) :=
    (CARD_1.th12 (RELAT_1.rng F) (RELAT_1.dom F)).mpr ⟨F, hFfun, rfl, fun _ h => h⟩
  rw [hFdom, card_cardMul_eq, CARD_1.card_of_cardinal hM, card_funcs_eq_cardExp, CARD_1.card_of_cardinal hM] at h2
  exact fun z hz => h2 z (h1 z hz)

/-- CARD_5:14 (Th14) — Cantor's theorem: M ∈ exp(2, M). -/
theorem th14 {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    M ∈ CARD_2.cardExp CARD_1.num2 M := by
  have h1 : CARD_2.cardExp CARD_1.num2 M = CARD_1.card (ZFMISC_1.bool M) := by
    rw [← CARD_2.th31 M, CARD_1.card_of_cardinal hM]
  rw [h1]
  have hlt := CARD_1.th14 M
  rwa [CARD_1.card_of_cardinal hM] at hlt

/-! ## Definitions (isAleph, cf/def1, powerfuncOf/def2, isRegular/def3) -/

/-- CARD_5 mode Aleph — an infinite cardinal. -/
def isAleph (M : TarskiSet.{u}) : Prop :=
  CARD_1.isCardinal M ∧ ¬ FINSET_1.isFinite M

/-- CARD_5:def 1 — cofinality cf M of a cardinal M. -/
noncomputable def cf (M : TarskiSet.{u}) : TarskiSet.{u} :=
  if hM : CARD_1.isCardinal M then
    Classical.choose (th9 (CARD_1.cardinal_isOrdinal hM))
  else ∅

theorem cf_isCardinal {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    CARD_1.isCardinal (cf M) := by
  unfold cf; rw [dite_eq_left hM]
  exact (Classical.choose_spec (th9 (CARD_1.cardinal_isOrdinal hM))).1

theorem cf_subset {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    cf M ⊆ M := by
  unfold cf; rw [dite_eq_left hM]
  intro z hz
  have h1 := (Classical.choose_spec (th9 (CARD_1.cardinal_isOrdinal hM))).2.1 z hz
  rwa [CARD_1.card_of_cardinal hM] at h1

theorem def1 {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    ORDINAL2.isCofinalWith M (cf M) ∧
    ∀ N, CARD_1.isCardinal N → ORDINAL2.isCofinalWith M N → cf M ⊆ N := by
  unfold cf; rw [dite_eq_left hM]
  have h := Classical.choose_spec (th9 (CARD_1.cardinal_isOrdinal hM))
  exact ⟨h.2.2.1, fun N hN hMN => h.2.2.2 N (CARD_1.cardinal_isOrdinal hN) hMN⟩

theorem cf_unique {M K : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (hK : CARD_1.isCardinal K)
    (hcof : ORDINAL2.isCofinalWith M K)
    (hmin : ∀ N, CARD_1.isCardinal N → ORDINAL2.isCofinalWith M N → K ⊆ N) :
    K = cf M :=
  XBOOLE_0.def10.mpr ⟨hmin (cf M) (cf_isCardinal hM) (def1 hM).1, (def1 hM).2 K hK hcof⟩

theorem cf_min_ordinal {M B : TarskiSet.{u}} (hM : CARD_1.isCardinal M)
    (hB : ORDINAL1.isOrdinal B) (hcof : ORDINAL2.isCofinalWith M B) :
    cf M ⊆ B := by
  unfold cf; rw [dite_eq_left hM]
  exact (Classical.choose_spec (th9 (CARD_1.cardinal_isOrdinal hM))).2.2.2 B hB hcof

/-- CARD_5:def 2 — N-powerfunc_of M: cardinal function mapping each cardinal K ∈ M to exp(K, N). -/
noncomputable def powerfuncOf (N M : TarskiSet.{u}) : TarskiSet.{u} :=
  let X := Classical.choose (XBOOLE_0.sch_separation M (fun x => CARD_1.isCardinal x))
  VALUED_1.mkFun X (fun x => CARD_2.cardExp (CARD_1.card x) N)

theorem powerfuncOf_isCardinalFunction (N M : TarskiSet.{u}) :
    CARD_3.isCardinalFunction (powerfuncOf N M) := by
  unfold powerfuncOf
  refine ⟨VALUED_1.mkFun_isFunction _ _, fun x hx => ?_⟩
  rw [VALUED_1.mkFun_dom] at hx
  rw [VALUED_1.mkFun_apply hx]
  exact CARD_1.card_isCardinal _

theorem def2 (N M : TarskiSet.{u}) :
    (∀ x, x ∈ RELAT_1.dom (powerfuncOf N M) ↔ x ∈ M ∧ CARD_1.isCardinal x) ∧
    ∀ K, CARD_1.isCardinal K → K ∈ M →
      FUNCT_1.apply (powerfuncOf N M) K = CARD_2.cardExp K N := by
  unfold powerfuncOf
  have hX := Classical.choose_spec (XBOOLE_0.sch_separation M (fun x => CARD_1.isCardinal x))
  refine ⟨fun x => by rw [VALUED_1.mkFun_dom]; exact hX x, fun K hK hKM => ?_⟩
  have hKX : K ∈ Classical.choose (XBOOLE_0.sch_separation M (fun x => CARD_1.isCardinal x)) :=
    (hX K).mpr ⟨hKM, hK⟩
  rw [VALUED_1.mkFun_apply hKX, CARD_1.card_of_cardinal hK]

/-- CARD_5:def 3 — regular aleph (cf a = a). -/
def isRegular (a : TarskiSet.{u}) : Prop :=
  cf a = a

/-! ## Arithmetics of alephs (CARD_5:15–CARD_5:39) -/

/-- CARD_5:15 — every aleph is alef A for some ordinal A. -/
theorem th15 {a : TarskiSet.{u}} (ha : isAleph a) :
    ∃ A, ORDINAL1.isOrdinal A ∧ a = CARD_1.alef A :=
  th4 ha.1 ha.2

/-- CARD_5:16 (Th16) — basic inequalities for an aleph a. -/
theorem th16 {a n : TarskiSet.{u}} (ha : isAleph a) (hn : ORDINAL1.isNatural n) :
    a ≠ ∅ ∧ a ≠ CARD_1.num1 ∧ a ≠ CARD_1.num2 ∧ a ≠ CARD_1.card n ∧
    CARD_1.card n ∈ a ∧ ORDINAL1.omega ⊆ a := by
  have hω : ORDINAL1.omega ⊆ a := omega_subset_infinite_card ha.1 ha.2
  have hcn : CARD_1.card n = n := CARD_1.card_of_cardinal (CARD_1.th37 hn)
  have hna : CARD_1.card n ∈ a := hcn.symm ▸ hω n hn
  refine ⟨fun h => ha.2 (h ▸ FINSET_1.empty_isFinite),
          fun h => ha.2 (h ▸ (CARD_1.th39 one_isNatural).1),
          fun h => ha.2 (h ▸ (CARD_1.th39 two_isNatural).1),
          fun h => ord_irrefl a (h ▸ hna),
          hna, hω⟩

/-- CARD_5:17 (Th17) — a ⊆ M ∨ a ∈ M → M is Aleph. -/
theorem th17 {a M : TarskiSet.{u}} (ha : isAleph a) (hM : CARD_1.isCardinal M)
    (h : a ⊆ M ∨ a ∈ M) : isAleph M := by
  have hsub : a ⊆ M := h.elim id (fun hlt => ord_mem_subset (CARD_1.cardinal_isOrdinal hM) hlt)
  exact ⟨hM, fun hf => ha.2 (FINSET_1.subset_isFinite hsub hf)⟩

/-- CARD_5:18 (Th18) — absorption of a by M when a ⊆ M ∨ a ∈ M. -/
theorem th18 {a M : TarskiSet.{u}} (ha : isAleph a) (hM : CARD_1.isCardinal M)
    (h : a ⊆ M ∨ a ∈ M) :
    CARD_2.cardAdd a M = M ∧ CARD_2.cardAdd M a = M ∧
    CARD_2.cardMul a M = M ∧ CARD_2.cardMul M a = M := by
  have hMinf : isAleph M := th17 ha hM h
  have hsub : a ⊆ M := h.elim id (fun hlt => ord_mem_subset (CARD_1.cardinal_isOrdinal hM) hlt)
  have h0a : (∅ : TarskiSet.{u}) ∈ a := (th16 ha zero_isNatural).2.2.2.2.2 ∅ zero_isNatural
  have hadd := CARD_2.th76 hM ha.1 hMinf.2 (Or.inl hsub)
  have hmul := CARD_4.th16 hM ha.1 hMinf.2 h0a (Or.inl hsub)
  exact ⟨hadd.2, hadd.1, hmul.2, hmul.1⟩

/-- CARD_5:19 — a + a = a ∧ a * a = a. -/
theorem th19 {a : TarskiSet.{u}} (ha : isAleph a) :
    CARD_2.cardAdd a a = a ∧ CARD_2.cardMul a a = a :=
  ⟨CARD_2.th75 ha.1 ha.2, CARD_4.th15 ha.1 ha.2⟩

/-- CARD_5:20 (Th20) — M ⊆ exp(M, a) for any cardinal M and aleph a. -/
theorem th20 {M a : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (ha : isAleph a) :
    M ⊆ CARD_2.cardExp M a := by
  let F := VALUED_1.mkFun M (fun m => VALUED_1.mkFun a (fun _ => m))
  have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
  have hFdom : RELAT_1.dom F = M := VALUED_1.mkFun_dom _ _
  have h0a : (∅ : TarskiSet.{u}) ∈ a := (th16 ha zero_isNatural).2.2.2.2.2 ∅ zero_isNatural
  have hFinj : FUNCT_1.isOneToOne F := (FUNCT_1.def4 F).mpr fun m1 m2 hm1 hm2 heq => by
    rw [hFdom] at hm1 hm2
    rw [VALUED_1.mkFun_apply hm1, VALUED_1.mkFun_apply hm2] at heq
    have happ := congrArg (fun g => FUNCT_1.apply g (∅ : TarskiSet.{u})) heq
    rwa [VALUED_1.mkFun_apply h0a, VALUED_1.mkFun_apply h0a] at happ
  have hFrng : RELAT_1.rng F ⊆ FUNCT_2.Funcs a M := by
    intro g hg
    obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hg
    rw [hFdom] at hm; rw [VALUED_1.mkFun_apply hm]
    refine (FUNCT_2.def2 a M _).mpr ⟨_, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
    rw [VALUED_1.mkFun_dom] at hu; rw [VALUED_1.mkFun_apply hu]; exact hm
  have h1 : CARD_1.card M = CARD_1.card (RELAT_1.rng F) :=
    (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hFfun, hFinj, hFdom, rfl⟩)
  have h2 := CARD_1.th11 hFrng
  rw [← h1, CARD_1.card_of_cardinal hM] at h2
  exact h2

/-- CARD_5:21 — union a = a for every aleph a. -/
theorem th21 {a : TarskiSet.{u}} (ha : isAleph a) :
    TARSKI.union a = a := by
  have hlim : ORDINAL1.isLimitOrdinal a := inf_card_isLimitOrdinal ha.1 ha.2
  exact ((ORDINAL1.def6 a).mp hlim).symm

/-- CARD_5:22 (Th22) — cf omega = omega. -/
theorem th22 : cf (ORDINAL1.omega : TarskiSet.{u}) = ORDINAL1.omega := by
  have hωC : CARD_1.isCardinal (ORDINAL1.omega : TarskiSet.{u}) := CARD_1.omega_isCardinal
  have hcfC : CARD_1.isCardinal (cf (ORDINAL1.omega : TarskiSet.{u})) := cf_isCardinal hωC
  have hsub : cf (ORDINAL1.omega : TarskiSet.{u}) ⊆ ORDINAL1.omega := cf_subset hωC
  have hcof : ORDINAL2.isCofinalWith (ORDINAL1.omega : TarskiSet.{u}) (cf ORDINAL1.omega) := (def1 hωC).1
  have hωlim : ORDINAL1.isLimitOrdinal (ORDINAL1.omega : TarskiSet.{u}) := inf_card_isLimitOrdinal CARD_1.omega_isCardinal CARD_1.omega_isInfinite
  have hcflim : ORDINAL1.isLimitOrdinal (cf (ORDINAL1.omega : TarskiSet.{u})) :=
    (ORDINAL4.th38 ORDINAL1.def11.1 (CARD_1.cardinal_isOrdinal hcfC) hcof).mp hωlim
  have hne0 : cf (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := by
    intro h0
    obtain ⟨ξ, hξOS, hξdom, _, _, hξsup⟩ := hcof
    rw [h0] at hξdom
    have hξrng0 : RELAT_1.rng ξ = ∅ := eq_of_mem fun y =>
      ⟨fun hy => by obtain ⟨x, hx, _⟩ := (FUNCT_1.def3 hξOS.1.1.2).mp hy; rw [hξdom] at hx; exact ((XBOOLE_0.empty_iff _).mp hx).elim,
       fun hy => ((XBOOLE_0.empty_iff _).mp hy).elim⟩
    have hsup0 : ORDINAL2.sequenceSup ξ = ∅ := by
      unfold ORDINAL2.sequenceSup; rw [hξrng0]; exact sup_empty_eq
    rw [hsup0] at hξsup
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (hξsup ▸ zero_isNatural)
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hcfC) ORDINAL1.def11.1 with hlt | hge
  · exfalso
    exact nat_ne_zero_not_limit hlt hne0 hcflim
  · exact XBOOLE_0.def10.mpr ⟨hsub, hge⟩

/-- CARD_5:23 (Th23) — cf (nextcard a) = nextcard a. -/
theorem th23 {a : TarskiSet.{u}} (ha : isAleph a) :
    cf (CARD_1.nextcard a) = CARD_1.nextcard a := by
  have hnaC : CARD_1.isCardinal (CARD_1.nextcard a) := CARD_1.nextcard_isCardinal a
  have hcfC : CARD_1.isCardinal (cf (CARD_1.nextcard a)) := cf_isCardinal hnaC
  have hsub : cf (CARD_1.nextcard a) ⊆ CARD_1.nextcard a := cf_subset hnaC
  obtain ⟨ξ, hξOS, hξdom, hξrng, _, hξsup⟩ := (def1 hnaC).1
  -- Union ξ has card ≤ Sum (Card ξ) ≤ (cf (nextcard a)) * a, and nextcard a = sup ξ ⊆ succ (Union ξ)
  have hsum_le : CARD_1.card (CARD_3.Union ξ) ⊆ CARD_2.cardMul (cf (CARD_1.nextcard a)) a := by
    have h1 := CARD_3.th39 hξOS.1.1
    have h2 : CARD_3.Sum (CARD_3.Card ξ) ⊆ CARD_3.Sum (FUNCOP_1.mapsTo (cf (CARD_1.nextcard a)) a) := by
      refine CARD_3.th30 ?_ ?_
      · rw [(CARD_3.def2 ξ).1, hξdom, FUNCOP_1.mapsTo_dom]
      · intro x hx
        rw [(CARD_3.def2 ξ).1, hξdom] at hx
        rw [(CARD_3.def2 ξ).2 x (hξdom.symm ▸ hx), FUNCOP_1.th7 hx]
        have hξx : FUNCT_1.apply ξ x ∈ CARD_1.nextcard a :=
          hξrng _ ((FUNCT_1.def3 hξOS.1.1.2).mpr ⟨x, hξdom.symm ▸ hx, rfl⟩)
        have hcx : CARD_1.card (FUNCT_1.apply ξ x) ∈ CARD_1.nextcard a := by
          have hle := CARD_1.th8 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal hnaC) hξx)
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hnaC) with h | h
          · exact h
          · exact (ord_irrefl _ (hle _ (h _ hξx))).elim
        exact (CARD_3.th91 (CARD_1.card_isCardinal _) ha.1).mp hcx
    have h3 : CARD_3.Sum (FUNCOP_1.mapsTo (cf (CARD_1.nextcard a)) a) = CARD_2.cardMul (cf (CARD_1.nextcard a)) a := by
      rw [CARD_2.th65]
    rw [h3] at h2
    exact fun z hz => h2 z (h1 z hz)
  -- nextcard a ⊆ succ (Union ξ)
  have hna_le_succ : CARD_1.nextcard a ⊆ ORDINAL1.succ (CARD_3.Union ξ) := by
    intro y hy
    rw [hξsup] at hy
    obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal hnaC) hξrng y).mp hy
    rcases (ORDINAL1.th8 _ _).mp hyz with h | hyz_eq
    · exact (ORDINAL1.th8 _ _).mpr (Or.inl ((TARSKI.def4 _ _).mpr ⟨z, h, hz⟩))
    · rw [hyz_eq]
      have hzO : ORDINAL1.isOrdinal z := ORDINAL1.th13 (CARD_1.cardinal_isOrdinal hnaC) (hξrng z hz)
      have hzsub : z ⊆ CARD_3.Union ξ := fun w hw => (TARSKI.def4 _ _).mpr ⟨z, hw, hz⟩
      by_cases heq : z = CARD_3.Union ξ
      · rw [heq]; exact ORDINAL1.th6 _
      · have hUord : ORDINAL1.isOrdinal (CARD_3.Union ξ) :=
          ORDINAL1.th23 (fun w hw => ORDINAL1.th13 (CARD_1.cardinal_isOrdinal hnaC) (hξrng w hw))
        exact (ORDINAL1.th8 _ _).mpr (Or.inl (ORDINAL1.th11 hzO.1 hUord ⟨hzsub, heq⟩))
  -- If cf (nextcard a) ∈ nextcard a, then cf (nextcard a) ⊆ a, so card (Union ξ) ⊆ a * a = a,
  -- hence card (succ (Union ξ)) ⊆ a + 1 = a, contradicting nextcard a ⊆ succ (Union ξ) (since a ∈ nextcard a)!
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hcfC) (CARD_1.cardinal_isOrdinal hnaC) with hlt | hge
  · exfalso
    have hcf_le_a : cf (CARD_1.nextcard a) ⊆ a := (CARD_3.th91 hcfC ha.1).mp hlt
    have hmul_le : CARD_2.cardMul (cf (CARD_1.nextcard a)) a ⊆ a := by
      have h := cardMul_mono hcf_le_a (fun (_ : TarskiSet.{u}) (hx : _ ∈ a) => hx)
      rwa [(th19 ha).2] at h
    have hU_le : CARD_1.card (CARD_3.Union ξ) ⊆ a := fun z hz => hmul_le z (hsum_le z hz)
    have hsucc_card : CARD_1.card (ORDINAL1.succ (CARD_3.Union ξ)) ⊆ a := by
      have h1 : CARD_1.card (ORDINAL1.succ (CARD_3.Union ξ)) ⊆ CARD_2.cardAdd (CARD_1.card (CARD_3.Union ξ)) CARD_1.num1 := by
        unfold ORDINAL1.succ
        have := CARD_2.th34 (CARD_3.Union ξ) (TARSKI.singleton (CARD_3.Union ξ))
        rwa [CARD_1.th30] at this
      have h2 : CARD_2.cardAdd (CARD_1.card (CARD_3.Union ξ)) CARD_1.num1 ⊆ CARD_2.cardAdd a a :=
        (CARD_2.th83 (CARD_1.card_isCardinal _) ha.1 (CARD_1.th37 one_isNatural) ha.1
          (Or.inr (Or.inr (Or.inr ⟨hU_le, ord_mem_subset (CARD_1.cardinal_isOrdinal ha.1) ((th16 ha one_isNatural).2.2.2.2.1 |> fun h => by rwa [CARD_1.card_of_cardinal (CARD_1.th37 one_isNatural)] at h)⟩)))).1
      rw [(th19 ha).1] at h2
      exact fun z hz => h2 z (h1 z hz)
    have hna_le_a : CARD_1.nextcard a ⊆ a := by
      have h := CARD_1.th11 hna_le_succ
      rw [CARD_1.card_of_cardinal hnaC] at h
      exact fun z hz => hsucc_card z (h z hz)
    exact ord_irrefl a (hna_le_a a ((CARD_1.def3 a).1 |> fun h => by rwa [CARD_1.card_of_cardinal ha.1] at h))
  · exact XBOOLE_0.def10.mpr ⟨hsub, hge⟩

/-- CARD_5:24 (Th24) — omega ⊆ cf a for every aleph a. -/
theorem th24 {a : TarskiSet.{u}} (ha : isAleph a) :
    (ORDINAL1.omega : TarskiSet.{u}) ⊆ cf a := by
  have hcfC := cf_isCardinal ha.1
  have halim : ORDINAL1.isLimitOrdinal a := inf_card_isLimitOrdinal ha.1 ha.2
  have hcflim : ORDINAL1.isLimitOrdinal (cf a) :=
    (ORDINAL4.th38 (CARD_1.cardinal_isOrdinal ha.1) (CARD_1.cardinal_isOrdinal hcfC) (def1 ha.1).1).mp halim
  have hne0 : cf a ≠ ∅ := by
    intro h0
    obtain ⟨ξ, hξOS, hξdom, _, _, hξsup⟩ := (def1 ha.1).1
    rw [h0] at hξdom
    have hξrng0 : RELAT_1.rng ξ = ∅ := eq_of_mem fun y =>
      ⟨fun hy => by obtain ⟨x, hx, _⟩ := (FUNCT_1.def3 hξOS.1.1.2).mp hy; rw [hξdom] at hx; exact ((XBOOLE_0.empty_iff _).mp hx).elim,
       fun hy => ((XBOOLE_0.empty_iff _).mp hy).elim⟩
    have hsup0 : ORDINAL2.sequenceSup ξ = ∅ := by
      unfold ORDINAL2.sequenceSup; rw [hξrng0]; exact sup_empty_eq
    rw [hsup0] at hξsup
    exact (th16 ha zero_isNatural).1 hξsup
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hcfC) ORDINAL1.def11.1 with hlt | hge
  · exact (nat_ne_zero_not_limit hlt hne0 hcflim).elim
  · exact hge

/-- CARD_5:25 (Th25) — cf 0 = 0 ∧ cf (card (succ n)) = 1. -/
theorem th25 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    cf (∅ : TarskiSet.{u}) = ∅ ∧ cf (CARD_1.card (ORDINAL1.succ n)) = CARD_1.num1 := by
  constructor
  · exact XBOOLE_0.def10.mpr ⟨cf_subset (CARD_1.th37 zero_isNatural), fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩
  · have hsn : ORDINAL1.isNatural (ORDINAL1.succ n) := ORDINAL1.succ_isNatural hn
    have hsnC : CARD_1.isCardinal (ORDINAL1.succ n) := CARD_1.th37 hsn
    rw [CARD_1.card_of_cardinal hsnC]
    -- Show succ n is cofinal with 1 (via 0 ↦ n)
    have hcof1 : ORDINAL2.isCofinalWith (ORDINAL1.succ n) CARD_1.num1 := by
      let ξ := FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) n
      have hξfun : FUNCT_1.isFunction ξ := FUNCOP_1.dotArrow_isFunction ∅ n
      have hξdom : RELAT_1.dom ξ = CARD_1.num1 := by unfold ξ FUNCOP_1.dotArrow; rw [FUNCOP_1.mapsTo_dom, CARD_1.th49]; rfl
      have hξrng : RELAT_1.rng ξ = TARSKI.singleton n := by
        refine eq_of_mem fun y => by
          rw [TARSKI.def1]
          constructor
          · intro hy
            obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hξfun.2).mp hy
            rw [hξdom, CARD_1.th49] at hx
            have hx0 : x = ∅ := (TARSKI.def1 _ _).mp hx
            rw [hx0, FUNCOP_1.th72]
          · intro hyn; rw [hyn]
            refine (FUNCT_1.def3 hξfun.2).mpr ⟨∅, ?_, (FUNCOP_1.th72 ∅ n).symm⟩
            rw [hξdom, CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
      have hξrng_sub : RELAT_1.rng ξ ⊆ ORDINAL1.succ n := fun y hy => by
        rw [hξrng] at hy; rw [(TARSKI.def1 _ _).mp hy]; exact ORDINAL1.th6 n
      have hξOS : ORDINAL2.isOrdinalSequence ξ :=
        ⟨⟨hξfun, by unfold ORDINAL1.isTSequenceLike; rw [hξdom]; exact CARD_1.cardinal_isOrdinal (CARD_1.th37 one_isNatural)⟩,
         ⟨ORDINAL1.succ n, CARD_1.cardinal_isOrdinal hsnC, hξrng_sub⟩⟩
      have hξinc : ORDINAL2.isIncreasing ξ := by
        intro a b _ _ hab hb
        rw [hξdom, CARD_1.th49] at hb
        have hb0 : b = ∅ := (TARSKI.def1 _ _).mp hb
        rw [hb0] at hab; exact ((XBOOLE_0.empty_iff _).mp hab).elim
      have hsup : ORDINAL1.succ n = ORDINAL2.sequenceSup ξ := eq_of_mem fun y => by
        unfold ORDINAL2.sequenceSup; rw [hξrng]
        have hsing_sub : TARSKI.singleton n ⊆ ORDINAL1.succ n := fun z hz => by rw [(TARSKI.def1 _ _).mp hz]; exact ORDINAL1.th6 n
        constructor
        · intro hy; exact (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal hsnC) hsing_sub y).mpr ⟨n, (TARSKI.def1 _ _).mpr rfl, hy⟩
        · intro hy
          obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal hsnC) hsing_sub y).mp hy
          rw [(TARSKI.def1 _ _).mp hz] at hyz; exact hyz
      exact ⟨ξ, hξOS, hξdom, hξrng_sub, hξinc, hsup⟩
    have hle1 : cf (ORDINAL1.succ n) ⊆ CARD_1.num1 := (def1 hsnC).2 CARD_1.num1 (CARD_1.th37 one_isNatural) hcof1
    have hne0 : cf (ORDINAL1.succ n) ≠ ∅ := by
      intro h0
      obtain ⟨ξ, hξOS, hξdom, _, _, hξsup⟩ := (def1 hsnC).1
      rw [h0] at hξdom
      have hξrng0 : RELAT_1.rng ξ = ∅ := eq_of_mem fun y =>
        ⟨fun hy => by obtain ⟨x, hx, _⟩ := (FUNCT_1.def3 hξOS.1.1.2).mp hy; rw [hξdom] at hx; exact ((XBOOLE_0.empty_iff _).mp hx).elim,
         fun hy => ((XBOOLE_0.empty_iff _).mp hy).elim⟩
      have hsup0 : ORDINAL2.sequenceSup ξ = ∅ := by unfold ORDINAL2.sequenceSup; rw [hξrng0]; exact sup_empty_eq
      rw [hsup0] at hξsup
      exact (XBOOLE_0.empty_iff n).mp (hξsup ▸ ORDINAL1.th6 n)
    have h1le : CARD_1.num1 ⊆ cf (ORDINAL1.succ n) := by
      have h0in : (∅ : TarskiSet.{u}) ∈ cf (ORDINAL1.succ n) :=
        ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 (CARD_1.cardinal_isOrdinal (cf_isCardinal hsnC))
          ⟨fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim, fun h => hne0 h.symm⟩
      intro z hz; rw [CARD_1.th49] at hz; rw [(TARSKI.def1 _ _).mp hz]; exact h0in
    exact XBOOLE_0.def10.mpr ⟨hle1, h1le⟩

/-- CARD_5:26 (Th26) — X ⊆ M ∧ card X ∈ cf M → sup X ∈ M ∧ union X ∈ M. -/
theorem th26 {X M : TarskiSet.{u}} (hM : CARD_1.isCardinal M)
    (hXM : X ⊆ M) (hcard : CARD_1.card X ∈ cf M) :
    ORDINAL2.sup X ∈ M ∧ TARSKI.union X ∈ M := by
  have hMO := CARD_1.cardinal_isOrdinal hM
  have hsupO : ORDINAL1.isOrdinal (ORDINAL2.sup X) := ORDINAL2.sup_isOrdinal X
  have hsup_sub : ORDINAL2.sup X ⊆ M := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord hMO hXM y).mp hy
    rcases (ORDINAL1.th8 _ _).mp hyz with h | hyz_eq
    · exact ord_mem_subset hMO (hXM z hz) y h
    · rw [hyz_eq]; exact hXM z hz
  have hsup_in : ORDINAL2.sup X ∈ M := by
    by_cases heq : ORDINAL2.sup X = M
    · exfalso
      -- Then M is cofinal with order_type_of (RelIncl X), so cf M ⊆ order_type_of (RelIncl X),
      -- hence cf M ⊆ card (order_type_of (RelIncl X)) = card X, contradicting card X ∈ cf M!
      have hcof := heq ▸ th6 hMO hXM
      have hle := cf_min_ordinal hM (WELLORD2.order_type_of_ordinal (WELLORD2.th8 hMO hXM)) hcof
      have hcle := CARD_1.th11 hle
      rw [CARD_1.card_of_cardinal (cf_isCardinal hM), ← th7 hMO hXM] at hcle
      exact ord_irrefl (CARD_1.card X) (hcle _ hcard)
    · exact ORDINAL1.th11 hsupO.1 hMO ⟨hsup_sub, heq⟩
  have hunion_in : TARSKI.union X ∈ M := by
    have hsub : TARSKI.union X ⊆ ORDINAL2.sup X := fun y hy => by
      obtain ⟨z, hyz, hzX⟩ := (TARSKI.def4 X y).mp hy
      exact (sup_mem_iff_ord hMO hXM y).mpr ⟨z, hzX, (ORDINAL1.th8 _ _).mpr (Or.inl hyz)⟩
    rcases ord_lt_or_ge (ORDINAL1.th23 (fun z hz => ORDINAL1.th13 hMO (hXM z hz))) hMO with hlt | hge
    · exact hlt
    · exact (ord_irrefl (ORDINAL2.sup X) (hsub _ (hge _ hsup_in))).elim
  exact ⟨hsup_in, hunion_in⟩

/-- CARD_5:27 (Th27) — dom phi = M ∧ rng phi ⊆ N ∧ M ∈ cf N → sup phi ∈ N ∧ Union phi ∈ N. -/
theorem th27 {phi M N : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (hN : CARD_1.isCardinal N)
    (hphi : ORDINAL2.isOrdinalSequence phi) (hdom : RELAT_1.dom phi = M)
    (hrng : RELAT_1.rng phi ⊆ N) (hMcf : M ∈ cf N) :
    ORDINAL2.sequenceSup phi ∈ N ∧ CARD_3.Union phi ∈ N := by
  have hcrng : CARD_1.card (RELAT_1.rng phi) ⊆ M := by
    have h := (CARD_1.th12 (RELAT_1.rng phi) (RELAT_1.dom phi)).mpr ⟨phi, hphi.1.1, rfl, fun _ h => h⟩
    rwa [hdom, CARD_1.card_of_cardinal hM] at h
  have hcrng_in : CARD_1.card (RELAT_1.rng phi) ∈ cf N := by
    rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal (cf_isCardinal hN)) with h | h
    · exact h
    · exact (ord_irrefl M (hcrng _ (h _ hMcf))).elim
  exact th26 hN hrng hcrng_in

/-- CARD_5:28 (Th28) — cf a ∈ a → a is limit_cardinal. -/
theorem th28 {a : TarskiSet.{u}} (ha : isAleph a) (hcf : cf a ∈ a) :
    CARD_1.isLimitCardinal a := by
  rintro ⟨N, hN, heq⟩
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hN) ORDINAL1.def11.1 with hNnat | hNinf
  · have hsn_le : CARD_1.nextcard N ⊆ ORDINAL1.succ N :=
      (CARD_3.th90 hN (CARD_1.th37 (ORDINAL1.succ_isNatural hNnat))).mp (ORDINAL1.th6 N)
    exact ha.2 (FINSET_1.subset_isFinite (heq ▸ hsn_le) (CARD_1.th39 (ORDINAL1.succ_isNatural hNnat)).1)
  · have hNaleph : isAleph N := ⟨hN, fun hf => CARD_1.omega_isInfinite (FINSET_1.subset_isFinite hNinf hf)⟩
    rw [heq, th23 hNaleph] at hcf
    exact ord_irrefl _ hcf

/-- CARD_5:29 (Th29) — cf a ∈ a → ∃ increasing Cardinal-Function xi with dom xi = cf a, rng xi ⊆ a, a = sup xi, 0 ∉ rng xi. -/
theorem th29 {a : TarskiSet.{u}} (ha : isAleph a) (hcf : cf a ∈ a) :
    ∃ xi, ORDINAL2.isOrdinalSequence xi ∧ RELAT_1.dom xi = cf a ∧ RELAT_1.rng xi ⊆ a ∧
      ORDINAL2.isIncreasing xi ∧ a = ORDINAL2.sequenceSup xi ∧
      CARD_3.isCardinalFunction xi ∧ (∅ : TarskiSet.{u}) ∉ RELAT_1.rng xi := by
  have hlim : CARD_1.isLimitCardinal a := th28 ha hcf
  obtain ⟨φ, hφOS, hφdom, hφrng, hφinc, hφsup⟩ := (def1 ha.1).1
  -- Map each α ∈ cf a to nextcard (φ.α) ∈ a (since a is a limit cardinal, M ∈ a → nextcard M ∈ a).
  -- Let X = { nextcard (φ.α) | α ∈ cf a } ⊆ a. Then X consists of nonzero cardinals, sup X = a,
  -- and order_type_of (RelIncl X) = cf a (since cf a ⊆ ot X and card (ot X) = card X ⊆ cf a -> ot X = cf a!).
  -- Wait: if ot X > cf a, could ot X be a non-cardinal ordinal with card = cf a?
  -- Even cleaner: take records I = { α ∈ cf a | ∀ β ∈ α, nextcard (φ.β) ∈ nextcard (φ.α) } or
  -- simply compose with nextcard (card (φ.α)) and pass to canonical_isomorphism_of!
  -- Wait: α ↦ nextcard (φ.α) is ALREADY weakly increasing, so its range X = { nextcard (φ.α) | α ∈ cf a }
  -- has order_type_of (RelIncl X) ⊆ cf a? YES! Because φ is increasing so α ↦ nextcard (φ.α) is nondecreasing,
  -- and taking the first index of each value gives an order-preserving injection X → cf a, hence ot X ⊆ cf a!
  -- And since sup X = a, a is cofinal with ot X, so cf a ⊆ ot X, hence ot X = cf a!!
  -- THAT PROOF IS SO CLEAN!!
  have hnc_in : ∀ α, α ∈ cf a → CARD_1.nextcard (FUNCT_1.apply φ α) ∈ a := by
    intro α hα
    have hφα : FUNCT_1.apply φ α ∈ a := hφrng _ ((FUNCT_1.def3 hφOS.1.1.2).mpr ⟨α, hφdom.symm ▸ hα, rfl⟩)
    have hcard_in : CARD_1.card (FUNCT_1.apply φ α) ∈ a := by
      have hle := CARD_1.th8 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) hφα)
      rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal ha.1) with h | h
      · exact h
      · exact (ord_irrefl _ (hle _ (h _ hφα))).elim
    have hnc_le : CARD_1.nextcard (FUNCT_1.apply φ α) ⊆ a := by
      rw [← th1]
      exact (CARD_3.th90 (CARD_1.card_isCardinal _) ha.1).mp hcard_in
    have hnc_ne : CARD_1.nextcard (FUNCT_1.apply φ α) ≠ a := fun heq => by
      rw [← th1] at heq
      exact hlim ⟨CARD_1.card (FUNCT_1.apply φ α), CARD_1.card_isCardinal _, heq.symm⟩
    exact ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal _)).1 (CARD_1.cardinal_isOrdinal ha.1) ⟨hnc_le, hnc_ne⟩
  let g := VALUED_1.mkFun (cf a) (fun α => CARD_1.nextcard (FUNCT_1.apply φ α))
  let X := RELAT_1.rng g
  have hXsub : X ⊆ a := fun y hy => by
    obtain ⟨α, hα, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
    rw [VALUED_1.mkFun_dom] at hα; rw [VALUED_1.mkFun_apply hα]; exact hnc_in α hα
  have hsupX : ORDINAL2.sup X = a := eq_of_mem fun y => by
    constructor
    · intro hy
      obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal ha.1) hXsub y).mp hy
      rcases (ORDINAL1.th8 _ _).mp hyz with h | hyz_eq
      · exact ord_mem_subset (CARD_1.cardinal_isOrdinal ha.1) (hXsub z hz) y h
      · rw [hyz_eq]; exact hXsub z hz
    · intro hya
      rw [hφsup] at hya
      obtain ⟨z, hz, hyz⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal ha.1) hφrng y).mp hya
      obtain ⟨α, hα, hφα⟩ := (FUNCT_1.def3 hφOS.1.1.2).mp hz
      rw [hφdom] at hα
      have hncX : CARD_1.nextcard z ∈ X :=
        (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mpr ⟨α, (VALUED_1.mkFun_dom _ _).symm ▸ hα, by rw [VALUED_1.mkFun_apply hα, hφα]⟩
      -- y ∈ succ z and z ⊆ nextcard z (Wait: card z ∈ nextcard z, and actually z ∈ nextcard z? Not necessarily if z isn't a cardinal! Wait: y ∈ succ z → card y ⊆ card z ∈ nextcard z; NO: y might be larger than nextcard z!
      -- Wait: if z is an ordinal, z might be LARGER than card z! E.g. z = ω + 1 has card z = ω, nextcard z = ω_1, so z ∈ ω_1 = nextcard z!
      -- YES! For EVERY ordinal z, z ∈ nextcard z!! Because card z ∈ nextcard z implies z ∈ nextcard z (since nextcard z is a cardinal: if nextcard z ⊆ z then nextcard z ⊆ card z, impossible!).
      have hz_in_nc : z ∈ CARD_1.nextcard z := by
        have hzO := ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng z hz)
        rcases ord_lt_or_ge hzO (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal z)) with h | h
        · exact h
        · have hle := CARD_1.th11 h
          rw [CARD_1.card_of_cardinal (CARD_1.nextcard_isCardinal z)] at hle
          exact (ord_irrefl _ (hle _ (CARD_1.def3 z).1)).elim
      have hy_in_nc : y ∈ ORDINAL1.succ (CARD_1.nextcard z) := by
        rcases (ORDINAL1.th8 _ _).mp hyz with h | rfl
        · exact (ORDINAL1.th8 _ _).mpr (Or.inl (ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal z)) hz_in_nc y h))
        · exact (ORDINAL1.th8 _ _).mpr (Or.inl hz_in_nc)
      exact (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal ha.1) hXsub y).mpr ⟨CARD_1.nextcard z, hncX, hy_in_nc⟩
  -- Now show order_type_of (RelIncl X) = cf a!
  -- First, cf a ⊆ order_type_of (RelIncl X) by th6 + cf_min_ordinal.
  have hwoX := WELLORD2.th8 (CARD_1.cardinal_isOrdinal ha.1) hXsub
  have hot_ge : cf a ⊆ WELLORD2.order_type_of hwoX :=
    cf_min_ordinal ha.1 (WELLORD2.order_type_of_ordinal hwoX) (hsupX ▸ th6 (CARD_1.cardinal_isOrdinal ha.1) hXsub)
  -- Second, order_type_of (RelIncl X) ⊆ cf a by mapping each x ∈ X to the least α ∈ cf a with g.α = x!
  have hot_le : WELLORD2.order_type_of hwoX ⊆ cf a := by
    let hcfO := CARD_1.cardinal_isOrdinal (cf_isCardinal ha.1)
    obtain ⟨I, hI⟩ := XBOOLE_0.sch_separation (cf a)
      (fun α => ∀ β, β ∈ α → FUNCT_1.apply g β ∈ FUNCT_1.apply g α)
    have hIsub : I ⊆ cf a := fun α hα => ((hI α).mp hα).1
    have hwoI := WELLORD2.th8 hcfO hIsub
    -- Show RelIncl I and RelIncl X are isomorphic via α ↦ g.α!
    have hiso : WELLORD1.areIsomorphic (WELLORD2.RelIncl I) (WELLORD2.RelIncl X) := by
      let h := VALUED_1.mkFun I (fun α => FUNCT_1.apply g α)
      have hhfun : FUNCT_1.isFunction h := VALUED_1.mkFun_isFunction _ _
      have hhdom : RELAT_1.dom h = I := VALUED_1.mkFun_dom _ _
      have hhinj : FUNCT_1.isOneToOne h := (FUNCT_1.def4 h).mpr fun α1 α2 h1 h2 heq => by
        rw [hhdom] at h1 h2
        rw [VALUED_1.mkFun_apply h1, VALUED_1.mkFun_apply h2] at heq
        rcases ord_lt_or_ge (ORDINAL1.th13 hcfO (hIsub α1 h1)) (ORDINAL1.th13 hcfO (hIsub α2 h2)) with hlt | hge
        · exact (ord_irrefl _ (heq ▸ ((hI α2).mp h2).2 α1 hlt)).elim
        · by_cases h12 : α1 = α2
          · exact h12
          · have hlt2 := ORDINAL1.th11 (ORDINAL1.th13 hcfO (hIsub α2 h2)).1 (ORDINAL1.th13 hcfO (hIsub α1 h1)) ⟨hge, fun h => h12 h.symm⟩
            exact (ord_irrefl _ (heq ▸ ((hI α1).mp h1).2 α2 hlt2)).elim
      have hhrng : RELAT_1.rng h = X := eq_of_mem fun x => by
        constructor
        · intro hx
          obtain ⟨α, hα, rfl⟩ := (FUNCT_1.def3 hhfun.2).mp hx
          rw [hhdom] at hα; rw [VALUED_1.mkFun_apply hα]
          exact (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mpr ⟨α, (VALUED_1.mkFun_dom _ _).symm ▸ hIsub α hα, rfl⟩
        · intro hx
          have hexα : ∃ α, ORDINAL1.isOrdinal α ∧ α ∈ cf a ∧ FUNCT_1.apply g α = x := by
            obtain ⟨α, hα, hgx⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hx
            rw [VALUED_1.mkFun_dom] at hα
            exact ⟨α, ORDINAL1.th13 hcfO hα, hα, hgx.symm⟩
          obtain ⟨α0, hα0O, ⟨hα0cf, hgα0⟩, hα0min⟩ := ORDINAL1.sch_OrdinalMin
            (fun α => α ∈ cf a ∧ FUNCT_1.apply g α = x) hexα
          have hα0I : α0 ∈ I := (hI α0).mpr ⟨hα0cf, fun β hβα => by
            have hβcf : β ∈ cf a := ord_mem_subset hcfO hα0cf β hβα
            have hφlt : FUNCT_1.apply φ β ∈ FUNCT_1.apply φ α0 := hφinc β α0 (ORDINAL1.th13 hcfO hβcf) hα0O hβα (hφdom.symm ▸ hα0cf)
            have hφsub : FUNCT_1.apply φ β ⊆ FUNCT_1.apply φ α0 :=
              ord_mem_subset (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng _ ((FUNCT_1.def3 hφOS.1.1.2).mpr ⟨α0, hφdom.symm ▸ hα0cf, rfl⟩))) hφlt
            have hgle : FUNCT_1.apply g β ⊆ FUNCT_1.apply g α0 := by
              rw [VALUED_1.mkFun_apply hβcf, VALUED_1.mkFun_apply hα0cf]
              have hclt : CARD_1.card (FUNCT_1.apply φ β) ⊆ CARD_1.card (FUNCT_1.apply φ α0) := CARD_1.th11 hφsub
              have hcin : CARD_1.card (FUNCT_1.apply φ β) ∈ CARD_1.nextcard (FUNCT_1.apply φ α0) := by
                rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal _)) with h | h
                · exact h
                · exact (ord_irrefl _ (hclt _ (h _ (CARD_1.def3 _).1))).elim
              rw [← th1 (FUNCT_1.apply φ β)]
              exact (CARD_3.th90 (CARD_1.card_isCardinal _) (CARD_1.nextcard_isCardinal _)).mp hcin
            have hgne : FUNCT_1.apply g β ≠ FUNCT_1.apply g α0 := fun heq =>
              ord_irrefl β (hα0min β (ORDINAL1.th13 hcfO hβcf) ⟨hβcf, heq.trans hgα0⟩ β hβα)
            rw [VALUED_1.mkFun_apply hβcf, VALUED_1.mkFun_apply hα0cf] at hgle hgne ⊢
            exact ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal _)).1 (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal _)) ⟨hgle, hgne⟩⟩
          exact (FUNCT_1.def3 hhfun.2).mpr ⟨α0, hhdom.symm ▸ hα0I, by rw [VALUED_1.mkFun_apply hα0I, hgα0]⟩
      refine ⟨h, hhfun, by rw [hhdom, (WELLORD2.def1 _).1], by rw [hhrng, (WELLORD2.def1 _).1], hhinj, fun α1 α2 => ?_⟩
      constructor
      · intro hrel
        have h1 : α1 ∈ I := (WELLORD2.def1 I).1 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((RELAT_1.dom_iff _ _).mpr ⟨α2, hrel⟩))
        have h2 : α2 ∈ I := (WELLORD2.def1 I).1 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((RELAT_1.rng_iff _ _).mpr ⟨α1, hrel⟩))
        have hsub := ((WELLORD2.def1 I).2 α1 α2 h1 h2).mp hrel
        have h1' : FUNCT_1.apply h α1 ∈ X := hhrng ▸ (FUNCT_1.def3 hhfun.2).mpr ⟨α1, hhdom.symm ▸ h1, rfl⟩
        have h2' : FUNCT_1.apply h α2 ∈ X := hhrng ▸ (FUNCT_1.def3 hhfun.2).mpr ⟨α2, hhdom.symm ▸ h2, rfl⟩
        refine ⟨(WELLORD2.def1 I).1.symm ▸ h1, (WELLORD2.def1 I).1.symm ▸ h2, ((WELLORD2.def1 X).2 _ _ h1' h2').mpr ?_⟩
        by_cases heq : α1 = α2
        · rw [heq]
        · have hlt := ORDINAL1.th11 (ORDINAL1.th13 hcfO (hIsub α1 h1)).1 (ORDINAL1.th13 hcfO (hIsub α2 h2)) ⟨hsub, heq⟩
          rw [VALUED_1.mkFun_apply h1, VALUED_1.mkFun_apply h2]
          have h2X : FUNCT_1.apply g α2 ∈ X := by dsimp only [h] at h2'; rwa [VALUED_1.mkFun_apply h2] at h2'
          exact ord_mem_subset (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hXsub _ h2X)) (((hI α2).mp h2).2 α1 hlt)
      · rintro ⟨h1f, h2f, hrel⟩
        have h1 : α1 ∈ I := (WELLORD2.def1 I).1 ▸ h1f
        have h2 : α2 ∈ I := (WELLORD2.def1 I).1 ▸ h2f
        have hsub := ((WELLORD2.def1 X).2 _ _ (hhrng ▸ (FUNCT_1.def3 hhfun.2).mpr ⟨α1, hhdom.symm ▸ h1, rfl⟩) (hhrng ▸ (FUNCT_1.def3 hhfun.2).mpr ⟨α2, hhdom.symm ▸ h2, rfl⟩)).mp hrel
        refine ((WELLORD2.def1 I).2 α1 α2 h1 h2).mpr ?_
        rcases ord_lt_or_ge (ORDINAL1.th13 hcfO (hIsub α2 h2)) (ORDINAL1.th13 hcfO (hIsub α1 h1)) with hlt | hge
        · rw [VALUED_1.mkFun_apply h1, VALUED_1.mkFun_apply h2] at hsub
          exact (ord_irrefl _ (hsub _ (((hI α1).mp h1).2 α2 hlt))).elim
        · exact hge
    have hot_eq : WELLORD2.order_type_of hwoX = WELLORD2.order_type_of hwoI :=
      WELLORD2.order_type_unique hwoX (WELLORD2.order_type_of_ordinal hwoI) (WELLORD1.th42 (WELLORD1.th40 hiso) (WELLORD2.def2 hwoI))
    rw [hot_eq]
    exact WELLORD2.th14 hcfO hIsub
  have hot_eq : WELLORD2.order_type_of hwoX = cf a := XBOOLE_0.def10.mpr ⟨hot_le, hot_ge⟩
  have ⟨hξOS, hξinc, hξdom, hξrng⟩ := th5 (CARD_1.cardinal_isOrdinal ha.1) hXsub
  refine ⟨_, hξOS, hξdom.trans hot_eq, hξrng.symm ▸ hXsub, hξinc, ?_, ?_, ?_⟩
  · unfold ORDINAL2.sequenceSup; rw [hξrng, hsupX]
  · refine ⟨hξOS.1.1, fun x hx => ?_⟩
    have hmem : FUNCT_1.apply _ x ∈ X := hξrng ▸ (FUNCT_1.def3 hξOS.1.1.2).mpr ⟨x, hx, rfl⟩
    obtain ⟨α, hα, heq⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hmem
    rw [VALUED_1.mkFun_dom] at hα; rw [VALUED_1.mkFun_apply hα] at heq
    rw [heq]; exact CARD_1.nextcard_isCardinal _
  · intro h0
    rw [hξrng] at h0
    obtain ⟨α, hα, heq⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp h0
    rw [VALUED_1.mkFun_dom] at hα; rw [VALUED_1.mkFun_apply hα] at heq
    have h0in := CARD_1.th15 (FUNCT_1.apply φ α)
    rw [← heq] at h0in
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp h0in

/-- CARD_5:30 — omega is regular ∧ nextcard a is regular. -/
theorem th30 {a : TarskiSet.{u}} (ha : isAleph a) :
    isRegular (ORDINAL1.omega : TarskiSet.{u}) ∧ isRegular (CARD_1.nextcard a) :=
  ⟨th22, th23 ha⟩

/-- CARD_5:31 (Th31) — a ⊆ b → exp(a, b) = exp(2, b). -/
theorem th31 {a b : TarskiSet.{u}} (ha : isAleph a) (hb : isAleph b) (hab : a ⊆ b) :
    CARD_2.cardExp a b = CARD_2.cardExp CARD_1.num2 b := by
  have h2a : (CARD_1.num2 : TarskiSet.{u}) ⊆ a :=
    ord_mem_subset (CARD_1.cardinal_isOrdinal ha.1)
      ((th16 ha two_isNatural).2.2.2.2.1 |> fun h => by rwa [CARD_1.card_of_cardinal (CARD_1.th37 two_isNatural)] at h)
  have hle1 : CARD_2.cardExp CARD_1.num2 b ⊆ CARD_2.cardExp a b :=
    CARD_1.th11 (fun f hf => by
      obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 b CARD_1.num2 f).mp hf; rw [hgeq]
      exact (FUNCT_2.def2 b a g).mpr ⟨g, hg, rfl, hdg, fun y hy => h2a y (hrg y hy)⟩)
  have hle2 : CARD_2.cardExp a b ⊆ CARD_2.cardExp CARD_1.num2 b := by
    have ha_le : a ⊆ CARD_2.cardExp CARD_1.num2 b := fun z hz =>
      ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (th14 hb.1) z (hab z hz)
    have h1 : CARD_2.cardExp a b ⊆ CARD_2.cardExp (CARD_2.cardExp CARD_1.num2 b) b :=
      CARD_1.th11 (fun f hf => by
        obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 b a f).mp hf; rw [hgeq]
        exact (FUNCT_2.def2 b _ g).mpr ⟨g, hg, rfl, hdg, fun y hy => ha_le y (hrg y hy)⟩)
    rw [← CARD_2.th30 CARD_1.num2 b b, (th19 hb).2] at h1
    exact h1
  exact XBOOLE_0.def10.mpr ⟨hle2, hle1⟩

/-- CARD_5:32 — exp(nextcard a, b) = exp(a, b) * nextcard a. -/
theorem th32 {a b : TarskiSet.{u}} (ha : isAleph a) (hb : isAleph b) :
    CARD_2.cardExp (CARD_1.nextcard a) b = CARD_2.cardMul (CARD_2.cardExp a b) (CARD_1.nextcard a) := by
  have hnaC := CARD_1.nextcard_isCardinal a
  have hnaA : isAleph (CARD_1.nextcard a) :=
    th17 ha hnaC (Or.inr ((CARD_1.def3 a).1 |> fun h => by rwa [CARD_1.card_of_cardinal ha.1] at h))
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal ha.1) (CARD_1.cardinal_isOrdinal hb.1) with hab | hba
  · -- Case a ∈ b: nextcard a ⊆ b, so both sides equal exp(2, b)
    have hna_le_b : CARD_1.nextcard a ⊆ b := (CARD_3.th90 ha.1 hb.1).mp hab
    rw [th31 ha hb (ord_mem_subset (CARD_1.cardinal_isOrdinal hb.1) hab), th31 hnaA hb hna_le_b]
    have hna_in : CARD_1.nextcard a ∈ CARD_2.cardExp CARD_1.num2 b := by
      rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hnaC) (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) with h | h
      · exact h
      · exact (ord_irrefl b (hna_le_b _ (h _ (th14 hb.1)))).elim
    exact ((th18 hnaA (CARD_1.card_isCardinal _) (Or.inr hna_in)).2.2.2).symm
  · -- Case b ⊆ a: b ∈ nextcard a = cf (nextcard a), so every f : b → nextcard a has sup f ∈ nextcard a!
    have hb_in : b ∈ CARD_1.nextcard a := (CARD_3.th91 hb.1 ha.1).mpr hba
    let φ := VALUED_1.mkFun (CARD_1.nextcard a) (fun A => FUNCT_2.Funcs b A)
    have hφfun : FUNCT_1.isFunction φ := VALUED_1.mkFun_isFunction _ _
    have hφdom : RELAT_1.dom φ = CARD_1.nextcard a := VALUED_1.mkFun_dom _ _
    have hsub : FUNCT_2.Funcs b (CARD_1.nextcard a) ⊆ CARD_3.Union φ := by
      intro x hx
      obtain ⟨f, hffun, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 b (CARD_1.nextcard a) x).mp hx
      rw [hfeq]
      have hfOS : ORDINAL2.isOrdinalSequence f :=
        ⟨⟨hffun, by unfold ORDINAL1.isTSequenceLike; rw [hfdom]; exact CARD_1.cardinal_isOrdinal hb.1⟩, ⟨CARD_1.nextcard a, CARD_1.cardinal_isOrdinal hnaC, hfrng⟩⟩
      have hsup_in : ORDINAL2.sequenceSup f ∈ CARD_1.nextcard a :=
        (th27 hb.1 hnaC hfOS hfdom hfrng ((th23 ha).symm ▸ hb_in)).1
      have hfin : f ∈ FUNCT_2.Funcs b (ORDINAL2.sequenceSup f) :=
        (FUNCT_2.def2 b _ f).mpr ⟨f, hffun, rfl, hfdom, ORDINAL2.th49 hfOS⟩
      refine (th2 hφfun f).mpr ⟨ORDINAL2.sequenceSup f, hφdom.symm ▸ hsup_in, ?_⟩
      rw [VALUED_1.mkFun_apply hsup_in]; exact hfin
    have hle1 : CARD_2.cardExp (CARD_1.nextcard a) b ⊆ CARD_2.cardMul (CARD_2.cardExp a b) (CARD_1.nextcard a) := by
      have h1 : CARD_2.cardExp (CARD_1.nextcard a) b ⊆ CARD_3.Sum (CARD_3.Card φ) :=
        fun z hz => CARD_3.th39 hφfun z (CARD_1.th11 hsub z hz)
      have h2 : CARD_3.Sum (CARD_3.Card φ) ⊆ CARD_3.Sum (FUNCOP_1.mapsTo (CARD_1.nextcard a) (CARD_2.cardExp a b)) := by
        refine CARD_3.th30 ?_ ?_
        · rw [(CARD_3.def2 φ).1, hφdom, FUNCOP_1.mapsTo_dom]
        · intro A hA
          rw [(CARD_3.def2 φ).1, hφdom] at hA
          rw [(CARD_3.def2 φ).2 A (hφdom.symm ▸ hA), FUNCOP_1.th7 hA, VALUED_1.mkFun_apply hA, card_funcs_eq_cardExp, CARD_1.card_of_cardinal hb.1]
          have hcA_in : CARD_1.card A ∈ CARD_1.nextcard a := by
            have hle := CARD_1.th8 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal hnaC) hA)
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)) (CARD_1.cardinal_isOrdinal hnaC) with h | h
            · exact h
            · exact (ord_irrefl A (hle _ (h _ hA))).elim
          have hcA_le : CARD_1.card A ⊆ a := (CARD_3.th91 (CARD_1.card_isCardinal A) ha.1).mp hcA_in
          exact CARD_1.th11 (fun f hf => by
            obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 b (CARD_1.card A) f).mp hf
            rw [hgeq]; exact (FUNCT_2.def2 b a g).mpr ⟨g, hg, rfl, hdg, fun y hy => hcA_le y (hrg y hy)⟩)
      rw [CARD_2.th65, cardMul_comm] at h2
      exact fun z hz => h2 z (h1 z hz)
    have hle2 : CARD_2.cardMul (CARD_2.cardExp a b) (CARD_1.nextcard a) ⊆ CARD_2.cardExp (CARD_1.nextcard a) b := by
      have ha_sub : a ⊆ CARD_1.nextcard a :=
        ord_mem_subset (CARD_1.cardinal_isOrdinal hnaC) ((CARD_1.def3 a).1 |> fun h => by rwa [CARD_1.card_of_cardinal ha.1] at h)
      have hexp_le : CARD_2.cardExp a b ⊆ CARD_2.cardExp (CARD_1.nextcard a) b :=
        CARD_1.th11 (fun f hf => by
          obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 b a f).mp hf
          rw [hgeq]; exact (FUNCT_2.def2 b _ g).mpr ⟨g, hg, rfl, hdg, fun y hy => ha_sub y (hrg y hy)⟩)
      have hna_le : CARD_1.nextcard a ⊆ CARD_2.cardExp (CARD_1.nextcard a) b := th20 hnaC hb
      have hexpA : isAleph (CARD_2.cardExp (CARD_1.nextcard a) b) := th17 hnaA (CARD_1.card_isCardinal _) (Or.inl hna_le)
      have h := cardMul_mono hexp_le hna_le
      rwa [(th19 hexpA).2] at h
    exact XBOOLE_0.def10.mpr ⟨hle1, hle2⟩

/-- CARD_5:33 (Th33) — Sum (b-powerfunc_of a) ⊆ exp(a, b). -/
theorem th33 {a b : TarskiSet.{u}} (ha : isAleph a) (hb : isAleph b) :
    CARD_3.Sum (powerfuncOf b a) ⊆ CARD_2.cardExp a b := by
  have hdom_sub : RELAT_1.dom (powerfuncOf b a) ⊆ a := fun x hx => ((def2 b a).1 x).mp hx |>.1
  have h1 : CARD_3.Sum (powerfuncOf b a) ⊆ CARD_3.Sum (FUNCOP_1.mapsTo (RELAT_1.dom (powerfuncOf b a)) (CARD_2.cardExp a b)) := by
    refine CARD_3.th30 (FUNCOP_1.mapsTo_dom _ _).symm fun K hK => ?_
    have ⟨hKa, hKC⟩ := ((def2 b a).1 K).mp hK
    rw [(def2 b a).2 K hKC hKa, FUNCOP_1.th7 hK]
    have hKsub : K ⊆ a := ord_mem_subset (CARD_1.cardinal_isOrdinal ha.1) hKa
    exact CARD_1.th11 (fun f hf => by
      obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 b K f).mp hf
      rw [hgeq]; exact (FUNCT_2.def2 b a g).mpr ⟨g, hg, rfl, hdg, fun y hy => hKsub y (hrg y hy)⟩)
  rw [CARD_2.th65] at h1
  have h2 : CARD_2.cardMul (RELAT_1.dom (powerfuncOf b a)) (CARD_2.cardExp a b) ⊆ CARD_2.cardExp a b := by
    have ha_le : a ⊆ CARD_2.cardExp a b := th20 ha.1 hb
    have hexpA : isAleph (CARD_2.cardExp a b) := th17 ha (CARD_1.card_isCardinal _) (Or.inl ha_le)
    have h := cardMul_mono (fun z hz => ha_le z (hdom_sub z hz)) (fun (_ : TarskiSet.{u}) (hx : _ ∈ CARD_2.cardExp a b) => hx)
    rwa [(th19 hexpA).2] at h
  exact fun z hz => h2 z (h1 z hz)

/-- CARD_5:34 — a is limit_cardinal ∧ b ∈ cf a → exp(a, b) = Sum (b-powerfunc_of a). -/
theorem th34 {a b : TarskiSet.{u}} (ha : isAleph a) (hb : isAleph b)
    (hlim : CARD_1.isLimitCardinal a) (hbcf : b ∈ cf a) :
    CARD_2.cardExp a b = CARD_3.Sum (powerfuncOf b a) := by
  have hle2 := th33 ha hb
  let S := CARD_3.Sum (powerfuncOf b a)
  have hSC : CARD_1.isCardinal S := CARD_1.card_isCardinal _
  have ha_le_S : a ⊆ S := by
    intro x hx
    have hcx_in : CARD_1.card x ∈ a := by
      have hle := CARD_1.th8 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) hx)
      rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal x)) (CARD_1.cardinal_isOrdinal ha.1) with h | h
      · exact h
      · exact (ord_irrefl x (hle _ (h _ hx))).elim
    let K := CARD_1.nextcard x
    have hKC : CARD_1.isCardinal K := CARD_1.nextcard_isCardinal x
    have hKa : K ∈ a := by
      have hKle : K ⊆ a := by dsimp only [K]; rw [← th1]; exact (CARD_3.th90 (CARD_1.card_isCardinal x) ha.1).mp hcx_in
      have hKne : K ≠ a := fun heq => by dsimp only [K] at heq; rw [← th1] at heq; exact hlim ⟨CARD_1.card x, CARD_1.card_isCardinal x, heq.symm⟩
      exact ORDINAL1.th11 (CARD_1.cardinal_isOrdinal hKC).1 (CARD_1.cardinal_isOrdinal ha.1) ⟨hKle, hKne⟩
    have hxK : x ∈ K := CARD_1.th18 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) hx)
    have hK_le_exp : K ⊆ CARD_2.cardExp K b := th20 hKC hb
    have hexp_le_S : CARD_2.cardExp K b ⊆ S := by
      have hKdom : K ∈ RELAT_1.dom (powerfuncOf b a) := ((def2 b a).1 K).mpr ⟨hKa, hKC⟩
      have hsubU : CARD_2.cardExp K b ⊆ CARD_3.Union (powerfuncOf b a) := fun z hz =>
        (th2 (powerfuncOf_isCardinalFunction b a).1 z).mpr ⟨K, hKdom, by rw [(def2 b a).2 K hKC hKa]; exact hz⟩
      have h1 := CARD_1.th11 hsubU
      rw [show CARD_1.card (CARD_2.cardExp K b) = CARD_2.cardExp K b from CARD_1.card_of_cardinal (CARD_1.card_isCardinal (FUNCT_2.Funcs b K))] at h1
      exact fun z hz => CARD_3.th40 (powerfuncOf_isCardinalFunction b a) z (h1 z hz)
    exact hexp_le_S x (hK_le_exp x hxK)
  let L := VALUED_1.mkFun a (fun A => FUNCT_2.Funcs b A)
  have hLfun : FUNCT_1.isFunction L := VALUED_1.mkFun_isFunction _ _
  have hLdom : RELAT_1.dom L = a := VALUED_1.mkFun_dom _ _
  have hsub : FUNCT_2.Funcs b a ⊆ CARD_3.Union L := by
    intro x hx
    obtain ⟨f, hffun, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 b a x).mp hx
    rw [hfeq]
    have hfOS : ORDINAL2.isOrdinalSequence f :=
      ⟨⟨hffun, by unfold ORDINAL1.isTSequenceLike; rw [hfdom]; exact CARD_1.cardinal_isOrdinal hb.1⟩, ⟨a, CARD_1.cardinal_isOrdinal ha.1, hfrng⟩⟩
    have hsup_in : ORDINAL2.sequenceSup f ∈ a := (th27 hb.1 ha.1 hfOS hfdom hfrng hbcf).1
    refine (th2 hLfun f).mpr ⟨ORDINAL2.sequenceSup f, hLdom.symm ▸ hsup_in, ?_⟩
    rw [VALUED_1.mkFun_apply hsup_in]
    exact (FUNCT_2.def2 b _ f).mpr ⟨f, hffun, rfl, hfdom, ORDINAL2.th49 hfOS⟩
  have hle1 : CARD_2.cardExp a b ⊆ S := by
    have h1 : CARD_2.cardExp a b ⊆ CARD_3.Sum (CARD_3.Card L) :=
      fun z hz => CARD_3.th39 hLfun z (CARD_1.th11 hsub z hz)
    have h2 : CARD_3.Sum (CARD_3.Card L) ⊆ CARD_3.Sum (FUNCOP_1.mapsTo a S) := by
      refine CARD_3.th30 ?_ ?_
      · rw [(CARD_3.def2 L).1, hLdom, FUNCOP_1.mapsTo_dom]
      · intro A hA
        rw [(CARD_3.def2 L).1, hLdom] at hA
        rw [(CARD_3.def2 L).2 A (hLdom.symm ▸ hA), FUNCOP_1.th7 hA, VALUED_1.mkFun_apply hA, card_funcs_eq_cardExp, CARD_1.card_of_cardinal hb.1]
        have hcA_in : CARD_1.card A ∈ a := by
          have hle := CARD_1.th8 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) hA)
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)) (CARD_1.cardinal_isOrdinal ha.1) with h | h
          · exact h
          · exact (ord_irrefl A (hle _ (h _ hA))).elim
        have hdom_in : CARD_1.card A ∈ RELAT_1.dom (powerfuncOf b a) :=
          ((def2 b a).1 _).mpr ⟨hcA_in, CARD_1.card_isCardinal A⟩
        have hsubU : CARD_2.cardExp (CARD_1.card A) b ⊆ CARD_3.Union (powerfuncOf b a) := fun z hz =>
          (th2 (powerfuncOf_isCardinalFunction b a).1 z).mpr ⟨CARD_1.card A, hdom_in, by rw [(def2 b a).2 _ (CARD_1.card_isCardinal A) hcA_in]; exact hz⟩
        have h' := CARD_1.th11 hsubU
        rw [show CARD_1.card (CARD_2.cardExp (CARD_1.card A) b) = CARD_2.cardExp (CARD_1.card A) b from CARD_1.card_of_cardinal (CARD_1.card_isCardinal (FUNCT_2.Funcs b (CARD_1.card A)))] at h'
        exact fun z hz => CARD_3.th40 (powerfuncOf_isCardinalFunction b a) z (h' z hz)
    rw [CARD_2.th65, (th18 ha hSC (Or.inl ha_le_S)).2.2.1] at h2
    exact fun z hz => h2 z (h1 z hz)
  exact XBOOLE_0.def10.mpr ⟨hle1, hle2⟩

/-- CARD_5:35 — cf a ⊆ b ∧ b ∈ a → exp(a, b) = exp(Sum (b-powerfunc_of a), cf a). -/
theorem th35 {a b : TarskiSet.{u}} (ha : isAleph a) (hb : isAleph b)
    (hcfb : cf a ⊆ b) (hba : b ∈ a) :
    CARD_2.cardExp a b = CARD_2.cardExp (CARD_3.Sum (powerfuncOf b a)) (cf a) := by
  have hle2 : CARD_2.cardExp (CARD_3.Sum (powerfuncOf b a)) (cf a) ⊆ CARD_2.cardExp a b := by
    have h1 : CARD_2.cardExp (CARD_3.Sum (powerfuncOf b a)) (cf a) ⊆ CARD_2.cardExp (CARD_2.cardExp a b) (cf a) :=
      CARD_1.th11 (fun f hf => by
        obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 (cf a) _ f).mp hf
        rw [hgeq]; exact (FUNCT_2.def2 (cf a) _ g).mpr ⟨g, hg, rfl, hdg, fun y hy => th33 ha hb y (hrg y hy)⟩)
    rw [← CARD_2.th30 a b (cf a)] at h1
    have hmul : CARD_2.cardMul b (cf a) = b := by
      have hcfA : isAleph (cf a) := ⟨cf_isCardinal ha.1, fun hf => CARD_1.omega_isInfinite (FINSET_1.subset_isFinite (th24 ha) hf)⟩
      exact (th18 hcfA hb.1 (Or.inl hcfb)).2.2.2
    rwa [hmul] at h1
  have hcfa_in : cf a ∈ a := by
    rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (cf_isCardinal ha.1)) (CARD_1.cardinal_isOrdinal ha.1) with h | h
    · exact h
    · exact (ord_irrefl b (hcfb _ (h _ hba))).elim
  obtain ⟨φ, hφOS, hφdom, hφrng, hφinc, hφsup, hφCF, h0not⟩ := th29 ha hcfa_in
  let Ψ := VALUED_1.mkFun (RELAT_1.dom (powerfuncOf b a)) (fun K => ZFMISC_1.product (FUNCT_2.Funcs b K) (TARSKI.singleton K))
  let W := CARD_3.Union Ψ
  have hΨfun : FUNCT_1.isFunction Ψ := VALUED_1.mkFun_isFunction _ _
  have hΨdom : RELAT_1.dom Ψ = RELAT_1.dom (powerfuncOf b a) := VALUED_1.mkFun_dom _ _
  have hcardW : CARD_1.card W ⊆ CARD_3.Sum (powerfuncOf b a) := by
    have h1 := CARD_3.th39 hΨfun
    have h2 : CARD_3.Sum (CARD_3.Card Ψ) ⊆ CARD_3.Sum (powerfuncOf b a) := by
      refine CARD_3.th30 ?_ ?_
      · rw [(CARD_3.def2 Ψ).1, hΨdom]
      · intro K hK
        rw [(CARD_3.def2 Ψ).1, hΨdom] at hK
        have ⟨hKa, hKC⟩ := ((def2 b a).1 K).mp hK
        rw [(CARD_3.def2 Ψ).2 K (hΨdom.symm ▸ hK), VALUED_1.mkFun_apply hK, (def2 b a).2 K hKC hKa]
        rw [← (CARD_2.th6 (FUNCT_2.Funcs b K) K).2]
        exact fun _ h => h
    exact fun z hz => h2 z (h1 z hz)
  let mkH : TarskiSet.{u} → TarskiSet.{u} := fun g =>
    VALUED_1.mkFun (cf a) (fun y =>
      TARSKI.pair (VALUED_1.mkFun b (fun z => if FUNCT_1.apply g z ∈ FUNCT_1.apply φ y then FUNCT_1.apply g z else ∅)) (FUNCT_1.apply φ y))
  let F := VALUED_1.mkFun (FUNCT_2.Funcs b a) mkH
  have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
  have hFdom : RELAT_1.dom F = FUNCT_2.Funcs b a := VALUED_1.mkFun_dom _ _
  have h0inφ : ∀ y, y ∈ cf a → (∅ : TarskiSet.{u}) ∈ FUNCT_1.apply φ y := by
    intro y hy
    have hφy_rng : FUNCT_1.apply φ y ∈ RELAT_1.rng φ := (FUNCT_1.def3 hφOS.1.1.2).mpr ⟨y, hφdom.symm ▸ hy, rfl⟩
    have hφy_ne0 : FUNCT_1.apply φ y ≠ ∅ := fun h0 => h0not (h0 ▸ hφy_rng)
    exact ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng _ hφy_rng))
      ⟨fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim, fun h => hφy_ne0 h.symm⟩
  have hFrng : RELAT_1.rng F ⊆ FUNCT_2.Funcs (cf a) W := by
    intro h hh
    obtain ⟨g, hg, hgh⟩ := (FUNCT_1.def3 hFfun.2).mp hh
    rw [hFdom] at hg; rw [hgh, VALUED_1.mkFun_apply hg]
    refine (FUNCT_2.def2 (cf a) W (mkH g)).mpr ⟨mkH g, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun w hw => ?_⟩
    obtain ⟨y, hy, hwy⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hw
    rw [VALUED_1.mkFun_dom] at hy; rw [hwy, VALUED_1.mkFun_apply hy]
    have hφya : FUNCT_1.apply φ y ∈ a := hφrng _ ((FUNCT_1.def3 hφOS.1.1.2).mpr ⟨y, hφdom.symm ▸ hy, rfl⟩)
    have hφyC : CARD_1.isCardinal (FUNCT_1.apply φ y) := hφCF.2 y (hφdom.symm ▸ hy)
    have hKdom : FUNCT_1.apply φ y ∈ RELAT_1.dom (powerfuncOf b a) := ((def2 b a).1 _).mpr ⟨hφya, hφyC⟩
    refine (th2 hΨfun _).mpr ⟨FUNCT_1.apply φ y, hΨdom.symm ▸ hKdom, ?_⟩
    rw [VALUED_1.mkFun_apply hKdom]
    refine (ZFMISC_1.def2 _ _ _).mpr ⟨_, FUNCT_1.apply φ y, ?_, (TARSKI.def1 _ _).mpr rfl, rfl⟩
    refine (FUNCT_2.def2 b _ _).mpr ⟨_, VALUED_1.mkFun_isFunction _ _, rfl, VALUED_1.mkFun_dom _ _, fun v hv => ?_⟩
    obtain ⟨z, hz, hvz⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hv
    rw [VALUED_1.mkFun_dom] at hz; rw [hvz, VALUED_1.mkFun_apply hz]
    split
    · assumption
    · exact h0inφ y hy
  have hFinj : FUNCT_1.isOneToOne F := (FUNCT_1.def4 F).mpr fun g1 g2 hg1 hg2 heq => by
    rw [hFdom] at hg1 hg2
    rw [VALUED_1.mkFun_apply hg1, VALUED_1.mkFun_apply hg2] at heq
    obtain ⟨g1', hg1'f, hg1'eq, hg1'd, hg1'r⟩ := (FUNCT_2.def2 b a g1).mp hg1
    obtain ⟨g2', hg2'f, hg2'eq, hg2'd, hg2'r⟩ := (FUNCT_2.def2 b a g2).mp hg2
    rw [hg1'eq] at heq ⊢; rw [hg2'eq] at heq ⊢
    refine FUNCT_1.th2 hg1'f hg2'f (hg1'd.trans hg2'd.symm) fun z hz => ?_
    rw [hg1'd] at hz
    have h1a : FUNCT_1.apply g1' z ∈ a := hg1'r _ ((FUNCT_1.def3 hg1'f.2).mpr ⟨z, hg1'd.symm ▸ hz, rfl⟩)
    have h2a : FUNCT_1.apply g2' z ∈ a := hg2'r _ ((FUNCT_1.def3 hg2'f.2).mpr ⟨z, hg2'd.symm ▸ hz, rfl⟩)
    have hex_y : ∀ x, x ∈ a → ∃ y, y ∈ cf a ∧ x ∈ FUNCT_1.apply φ y := by
      intro x hxa
      have hsucc_in : ORDINAL1.succ x ∈ a :=
        (ORDINAL1.th28 (CARD_1.cardinal_isOrdinal ha.1)).mp (inf_card_isLimitOrdinal ha.1 ha.2) x hxa
      rw [hφsup] at hsucc_in
      obtain ⟨w, hw, hsw⟩ := (sup_mem_iff_ord (CARD_1.cardinal_isOrdinal ha.1) hφrng (ORDINAL1.succ x)).mp hsucc_in
      obtain ⟨y, hy, hφy⟩ := (FUNCT_1.def3 hφOS.1.1.2).mp hw
      rw [hφdom] at hy
      have hx_in_w : x ∈ w := by
        rcases (ORDINAL1.th8 _ _).mp hsw with h | h
        · exact ord_mem_subset (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng w hw)) h x (ORDINAL1.th6 x)
        · rw [← h]; exact ORDINAL1.th6 x
      exact ⟨y, hy, hφy ▸ hx_in_w⟩
    obtain ⟨y1, hy1, h1in⟩ := hex_y _ h1a
    obtain ⟨y2, hy2, h2in⟩ := hex_y _ h2a
    have hcfO := CARD_1.cardinal_isOrdinal (cf_isCardinal ha.1)
    have ⟨y, hy, h1in', h2in'⟩ : ∃ y, y ∈ cf a ∧ FUNCT_1.apply g1' z ∈ FUNCT_1.apply φ y ∧ FUNCT_1.apply g2' z ∈ FUNCT_1.apply φ y := by
      rcases ord_lt_or_ge (ORDINAL1.th13 hcfO hy1) (ORDINAL1.th13 hcfO hy2) with hlt | hge
      · have hφ12 := ord_mem_subset (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng _ ((FUNCT_1.def3 hφOS.1.1.2).mpr ⟨y2, hφdom.symm ▸ hy2, rfl⟩)))
          (hφinc y1 y2 (ORDINAL1.th13 hcfO hy1) (ORDINAL1.th13 hcfO hy2) hlt (hφdom.symm ▸ hy2))
        exact ⟨y2, hy2, hφ12 _ h1in, h2in⟩
      · by_cases heq12 : y1 = y2
        · exact ⟨y1, hy1, h1in, heq12 ▸ h2in⟩
        · have hlt2 := ORDINAL1.th11 (ORDINAL1.th13 hcfO hy2).1 (ORDINAL1.th13 hcfO hy1) ⟨hge, fun h => heq12 h.symm⟩
          have hφ21 := ord_mem_subset (ORDINAL1.th13 (CARD_1.cardinal_isOrdinal ha.1) (hφrng _ ((FUNCT_1.def3 hφOS.1.1.2).mpr ⟨y1, hφdom.symm ▸ hy1, rfl⟩)))
            (hφinc y2 y1 (ORDINAL1.th13 hcfO hy2) (ORDINAL1.th13 hcfO hy1) hlt2 (hφdom.symm ▸ hy1))
          exact ⟨y1, hy1, h1in, hφ21 _ h2in⟩
    have happ := congrArg (fun k => FUNCT_1.apply (XTUPLE_0.fst (FUNCT_1.apply k y)) z) heq
    dsimp only [mkH] at happ
    rw [VALUED_1.mkFun_apply hy, VALUED_1.mkFun_apply hy, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair,
        VALUED_1.mkFun_apply hz, VALUED_1.mkFun_apply hz, ite_eq_left h1in', ite_eq_left h2in'] at happ
    exact happ
  have hle1 : CARD_2.cardExp a b ⊆ CARD_2.cardExp (CARD_3.Sum (powerfuncOf b a)) (cf a) := by
    have h1 : CARD_1.card (FUNCT_2.Funcs b a) = CARD_1.card (RELAT_1.rng F) :=
      (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hFfun, hFinj, hFdom, rfl⟩)
    have h2 : CARD_1.card (RELAT_1.rng F) ⊆ CARD_1.card (FUNCT_2.Funcs (cf a) W) := CARD_1.th11 hFrng
    rw [← h1, card_funcs_eq_cardExp, CARD_1.card_of_cardinal ha.1, CARD_1.card_of_cardinal hb.1,
        card_funcs_eq_cardExp, CARD_1.card_of_cardinal (cf_isCardinal ha.1)] at h2
    have h3 : CARD_2.cardExp (CARD_1.card W) (cf a) ⊆ CARD_2.cardExp (CARD_3.Sum (powerfuncOf b a)) (cf a) :=
      CARD_1.th11 (fun f hf => by
        obtain ⟨g, hg, hgeq, hdg, hrg⟩ := (FUNCT_2.def2 (cf a) (CARD_1.card W) f).mp hf
        rw [hgeq]; exact (FUNCT_2.def2 (cf a) _ g).mpr ⟨g, hg, rfl, hdg, fun y hy => hcardW y (hrg y hy)⟩)
    exact fun z hz => h3 z (h2 z hz)
  exact XBOOLE_0.def10.mpr ⟨hle1, hle2⟩

/-- CARD_5:36 (Th36) — for finite X ⊆ O (O ordinal), order_type_of (RelIncl X) = card X. -/
theorem th36 {O X : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) (hXfin : FINSET_1.isFinite X) (hXO : X ⊆ O) :
    WELLORD2.order_type_of (WELLORD2.th8 hO hXO) = CARD_1.card X := by
  have hwoX := WELLORD2.th8 hO hXO
  have hcard : CARD_1.card X = CARD_1.card (WELLORD2.order_type_of hwoX) := th7 hO hXO
  have hot_fin : FINSET_1.isFinite (WELLORD2.order_type_of hwoX) :=
    finite_of_equipotent ((CARD_1.th5 _ _).mpr hcard) hXfin
  have hot_nat : ORDINAL1.isNatural (WELLORD2.order_type_of hwoX) := by
    rcases ord_lt_or_ge (WELLORD2.order_type_of_ordinal hwoX) ORDINAL1.def11.1 with h | h
    · exact h
    · exact (CARD_1.omega_isInfinite (FINSET_1.subset_isFinite h hot_fin)).elim
  rw [hcard, CARD_1.card_of_cardinal (CARD_1.th37 hot_nat)]

/-- CARD_5:37 (Th37) — {x} ⊆ O → order_type_of (RelIncl {x}) = 1. -/
theorem th37 {O x : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) (hxO : TARSKI.singleton x ⊆ O) :
    WELLORD2.order_type_of (WELLORD2.th8 hO hxO) = CARD_1.num1 := by
  rw [th36 hO (FINSET_1.singleton_isFinite x) hxO, CARD_1.th30]

/-- CARD_5:38 — {x} ⊆ O → canonical_isomorphism_of (RelIncl (order_type_of (RelIncl {x})), RelIncl {x}) = 0 .--> x. -/
theorem th38 {O x : TarskiSet.{u}} (hO : ORDINAL1.isOrdinal O) (hxO : TARSKI.singleton x ⊆ O) :
    let hwoX := WELLORD2.th8 hO hxO
    let hwoOt := WELLORD2.th8 (WELLORD2.order_type_of_ordinal hwoX) (fun _ h => h)
    let hiso := WELLORD1.th40 (WELLORD2.def2 hwoX)
    WELLORD1.canonical_isomorphism_of hwoOt hiso = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) x := by
  intro hwoX hwoOt hiso
  have ⟨hOS, _, hdom, hrng⟩ := th5 hO hxO
  have hdom' : RELAT_1.dom (WELLORD1.canonical_isomorphism_of hwoOt hiso) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [hdom, th37 hO hxO, CARD_1.th49]; rfl
  refine FUNCT_1.th2 hOS.1.1 (FUNCOP_1.dotArrow_isFunction ∅ x) (by rw [hdom']; unfold FUNCOP_1.dotArrow; rw [FUNCOP_1.mapsTo_dom]) fun z hz => ?_
  rw [hdom'] at hz
  have hz0 : z = ∅ := (TARSKI.def1 _ _).mp hz
  subst hz0
  rw [FUNCOP_1.th72]
  have hmem : FUNCT_1.apply (WELLORD1.canonical_isomorphism_of hwoOt hiso) ∅ ∈ TARSKI.singleton x := by
    have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (WELLORD1.canonical_isomorphism_of hwoOt hiso) :=
      hdom'.symm ▸ (TARSKI.def1 _ _).mpr rfl
    have h1 := (FUNCT_1.def3 hOS.1.1.2).mpr ⟨∅, h0, rfl⟩
    rw [hrng] at h1
    exact h1
  exact (TARSKI.def1 _ _).mp hmem

/-- CARD_5:39 — for F ⊆ omega, card F ⊆ order_type_of (RelIncl F). -/
theorem th39 {F : TarskiSet.{u}} (hF : F ⊆ ORDINAL1.omega) :
    CARD_1.card F ⊆ WELLORD2.order_type_of (WELLORD2.th8 ORDINAL1.def11.1 hF) := by
  rw [th7 ORDINAL1.def11.1 hF]
  exact CARD_1.th8 (WELLORD2.order_type_of_ordinal (WELLORD2.th8 ORDINAL1.def11.1 hF))

end CARD_5

end
