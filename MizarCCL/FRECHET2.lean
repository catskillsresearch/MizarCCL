module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.VALUED_0
public import MizarCCL.SEQ_1
public import MizarCCL.SEQM_3
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.URYSOHN1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TBSP_1
public import MizarCCL.TOPMETR
public import MizarCCL.METRIC_6
public import MizarCCL.YELLOW_8
public import MizarCCL.FRECHET

/-!
# FRECHET2: The Sequential Closure Operator In Sequential and Fréchet Spaces

Full 1-to-1 Lean 4 translation of Mizar MML article `FRECHET2`
("The Sequential Closure Operator In Sequential and Frechet Spaces"
by Bartłomiej Skorulski).
-/

@[expose] public section

namespace FRECHET2

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => not_mem_empty x (h0 ▸ hx)

private theorem nat_isNat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL n hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (nat_isReal hn)

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr ((TARSKI.def1 ∅ x).mp hx),
      fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) (fun heq => (TARSKI.def1 ∅ x).mpr heq)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp one_isNat

private theorem add_mem_NAT {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    a +ᶜ b ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp (NAT_1.add_isNatural (nat_isNat ha) (nat_isNat hb))

private theorem add_zero_nat {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  have haR : a ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL a ha
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT
  rw [XCMPLX_0.add_real haR h0R, ARYTM_0.th11 haR h0R rfl]

private theorem ext_lt_trans {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1.1 h2.1, fun heq => h1.2 (XXREAL_0.th1 ha hb h1.1 (heq ▸ h2.1))⟩

private theorem ext_lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1 h2.1, fun heq => h2.2 (XXREAL_0.th1 hb hc h2.1 (heq ▸ h1))⟩

private theorem ext_lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc h1.1 h2, fun heq => h1.2 (XXREAL_0.th1 ha hb h1.1 (heq ▸ h2))⟩

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNat, fun h => ?_⟩
  have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    unfold FUNCT_3.one; exact (TARSKI.def1 ∅ ∅).mpr rfl
  exact not_mem_empty (∅ : TarskiSet.{u}) (h ▸ h01)

private theorem lt_succ_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    n <ᵉ (n +ᶜ FUNCT_3.one) :=
  XREAL_1.th29 (nat_isReal one_mem_NAT) (nat_isReal hn) zero_lt_one

private noncomputable def ofNat : Nat → TarskiSet.{u}
  | 0 => (∅ : TarskiSet.{u})
  | n + 1 => ofNat n +ᶜ FUNCT_3.one

private theorem ofNat_mem (k : Nat) : ofNat.{u} k ∈ NUMBERS.NAT := by
  induction k with
  | zero => exact NUMBERS.zero_mem_NAT
  | succ k ih => exact add_mem_NAT ih one_mem_NAT

private theorem ofNat_strictMono {a b : Nat} (hab : a < b) : ofNat.{u} a <ᵉ ofNat.{u} b := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
    · exact ext_lt_trans (nat_isExtReal (ofNat_mem a)) (nat_isExtReal (ofNat_mem b))
        (nat_isExtReal (ofNat_mem (b + 1))) (ih hlt) (lt_succ_nat (ofNat_mem b))
    · exact lt_succ_nat (ofNat_mem a)

private theorem ofNat_mono {a b : Nat} (hab : a ≤ b) : ofNat.{u} a ≤ᵉ ofNat.{u} b := by
  rcases Nat.lt_or_eq_of_le hab with hlt | rfl
  · exact (ofNat_strictMono hlt).1
  · exact XXREAL_0.le_refl (nat_isExtReal (ofNat_mem a))

private theorem ofNat_inj {a b : Nat} (heq : ofNat.{u} a = ofNat.{u} b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim ((ofNat_strictMono h).2 heq)
  · exact h
  · exact False.elim ((ofNat_strictMono h).2 heq.symm)

private theorem ofNat_surj {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ∃ k : Nat, ofNat.{u} k = n :=
  NAT_1.sch_NatInd (fun m => ∃ k : Nat, ofNat.{u} k = m)
    ⟨0, rfl⟩
    (fun m _ ⟨k, hk⟩ => ⟨k + 1, by dsimp only [ofNat]; rw [hk]⟩)
    n (nat_isNat hn)

private noncomputable def toNat (n : TarskiSet.{u}) (hn : n ∈ NUMBERS.NAT) : Nat :=
  (ofNat_surj hn).choose

private theorem ofNat_toNat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    ofNat.{u} (toNat n hn) = n :=
  (ofNat_surj hn).choose_spec

private theorem toNat_ofNat (k : Nat) : toNat (ofNat.{u} k) (ofNat_mem k) = k :=
  ofNat_inj (ofNat_toNat (ofNat_mem k))

private theorem lt_iff_toNat_lt {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    a <ᵉ b ↔ toNat a ha < toNat b hb := by
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy (toNat a ha) (toNat b hb) with h | h | h
    · exact h
    · exfalso; exact hlt.2 (by rw [← ofNat_toNat ha, ← ofNat_toNat hb, h])
    · exfalso
      have hba : b <ᵉ a := by
        rw [← ofNat_toNat ha, ← ofNat_toNat hb]; exact ofNat_strictMono h
      exact (ext_lt_trans (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal ha) hlt hba).2 rfl
  · intro hlt
    rw [← ofNat_toNat ha, ← ofNat_toNat hb]
    exact ofNat_strictMono hlt

private theorem le_iff_toNat_le {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    a ≤ᵉ b ↔ toNat a ha ≤ toNat b hb := by
  constructor
  · intro hle
    rcases Nat.lt_or_ge (toNat b hb) (toNat a ha) with h | h
    · exfalso
      have hba : b <ᵉ a := (lt_iff_toNat_lt hb ha).mpr h
      exact (ext_lt_of_le_of_lt (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal ha) hle hba).2 rfl
    · exact h
  · intro hle
    rw [← ofNat_toNat ha, ← ofNat_toNat hb]
    exact ofNat_mono hle

private theorem succ_le_of_lt {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT)
    (hlt : a <ᵉ b) : a +ᶜ FUNCT_3.one ≤ᵉ b := by
  obtain ⟨m, rfl⟩ := ofNat_surj ha
  obtain ⟨n, rfl⟩ := ofNat_surj hb
  have hmn : m < n := by
    have h := (lt_iff_toNat_lt (ofNat_mem m) (ofNat_mem n)).mp hlt
    rwa [toNat_ofNat, toNat_ofNat] at h
  change ofNat.{u} (m + 1) ≤ᵉ ofNat.{u} n
  exact ofNat_mono (Nat.succ_le_of_lt hmn)

private theorem increasing_le_apply {N : TarskiSet.{u}}
    (hN : NAT_1.isSequence NUMBERS.NAT N) (hinc : VALUED_0.isIncreasing N)
    {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    n ≤ᵉ FUNCT_1.apply N n := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN hNATne
  exact NAT_1.sch_NatInd (fun k => k ≤ᵉ FUNCT_1.apply N k)
    (NAT_1.th2 (nat_isNat (FUNCT_2.th5 hN hNATne NUMBERS.zero_mem_NAT)))
    (fun k hk ih => by
      have hkN : k ∈ NUMBERS.NAT := (ORDINAL1.def12 k).mp hk
      have hk1N : k +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := add_mem_NAT hkN one_mem_NAT
      have hlt : FUNCT_1.apply N k <ᵉ FUNCT_1.apply N (k +ᶜ FUNCT_3.one) :=
        hinc k (k +ᶜ FUNCT_3.one) (nat_isExtReal hkN) (nat_isExtReal hk1N)
          (hdom.symm ▸ hkN) (hdom.symm ▸ hk1N) (lt_succ_nat hkN)
      have hlt2 : k <ᵉ FUNCT_1.apply N (k +ᶜ FUNCT_3.one) :=
        ext_lt_of_le_of_lt (nat_isExtReal hkN)
          (nat_isExtReal (FUNCT_2.th5 hN hNATne hkN))
          (nat_isExtReal (FUNCT_2.th5 hN hNATne hk1N)) ih hlt
      exact succ_le_of_lt hkN (FUNCT_2.th5 hN hNATne hk1N) hlt2)
    n (nat_isNat hn)

private theorem nat_max_exists (a b : TarskiSet.{u}) (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    ∃ c, c ∈ NUMBERS.NAT ∧ a ≤ᵉ c ∧ b ≤ᵉ c := by
  rcases XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb) with h | h
  · exact ⟨b, hb, h, XXREAL_0.le_refl (nat_isExtReal hb)⟩
  · exact ⟨a, ha, XXREAL_0.le_refl (nat_isExtReal ha), h⟩

private theorem comp_isFunctionOf {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hYne : Y ≠ (∅ : TarskiSet.{u})) (hZne : Z ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hrel : RELSET_1.isRelationOf (RELAT_1.comp f g) X Z := fun p hp => by
    obtain ⟨x, z, rfl⟩ := hfn.1 p hp
    obtain ⟨y, hxy, hyz⟩ := (RELAT_1.def8 f g x z).mp hp
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1, (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2⟩
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = X := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      exact (ZFMISC_1.th87.mp (hrel _ hxz)).1
    · intro hxX
      have hxdf : x ∈ RELAT_1.dom f := (FUNCT_2.functionOf_dom_eq hf hYne).symm ▸ hxX
      have hfxY : FUNCT_1.apply f x ∈ Y := FUNCT_2.th5 hf hYne hxX
      have hfxdg : FUNCT_1.apply f x ∈ RELAT_1.dom g := (FUNCT_2.functionOf_dom_eq hg hZne).symm ▸ hfxY
      refine ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x,
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdf, rfl⟩, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hfxdg, rfl⟩⟩⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h0 => False.elim (hZne h0)⟩

private theorem exists_seq_from_nat (Y : TarskiSet.{u}) (g : Nat → TarskiSet.{u})
    (hg : ∀ k : Nat, g k ∈ Y) :
    ∃ S : TarskiSet.{u},
      FUNCT_2.isFunctionOf S NUMBERS.NAT Y ∧
      ∀ k : Nat, FUNCT_1.apply S (ofNat.{u} k) = g k := by
  classical
  have hYne : Y ≠ (∅ : TarskiSet.{u}) := mem_ne (hg 0)
  let S := PBOOLE.msLambda NUMBERS.NAT (fun n => if h : n ∈ NUMBERS.NAT then g (toNat n h) else ∅)
  have hms := PBOOLE.msLambda_isManySortedSet NUMBERS.NAT
    (fun n => if h : n ∈ NUMBERS.NAT then g (toNat n h) else ∅)
  have happ : ∀ k : Nat, FUNCT_1.apply S (ofNat.{u} k) = g k := fun k => by
    dsimp only [S]
    rw [PBOOLE.msLambda_apply _ (ofNat_mem k), dite_eq_left (ofNat_mem k), toNat_ofNat]
  refine ⟨S, ⟨⟨hms.1, fun p hp => ?_⟩, fun _ => hms.2, fun h0 => False.elim (hYne h0)⟩, happ⟩
  obtain ⟨x, y, rfl⟩ := hms.1.1 p hp
  have ⟨hx, hy⟩ := (FUNCT_1.th1 hms.1.2).mp hp
  have hxN : x ∈ NUMBERS.NAT := hms.2 ▸ hx
  obtain ⟨k, rfl⟩ := ofNat_surj hxN
  exact ZFMISC_1.th87.mpr ⟨hxN, hy ▸ (happ k).symm ▸ hg k⟩

private noncomputable def chooseIncreasingNat (P : TarskiSet.{u} → Prop)
    (hunb : ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ P m) :
    Nat → { m : TarskiSet.{u} // m ∈ NUMBERS.NAT ∧ P m }
  | 0 =>
    let h := hunb (∅ : TarskiSet.{u}) NUMBERS.zero_mem_NAT
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  | k + 1 =>
    let prev := chooseIncreasingNat P hunb k
    let h := hunb (prev.1 +ᶜ FUNCT_3.one) (add_mem_NAT prev.2.1 one_mem_NAT)
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩

private theorem exists_increasing_seq_of_unbounded (P : TarskiSet.{u} → Prop)
    (hunb : ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ P m) :
    ∃ N : TarskiSet.{u},
      NAT_1.isSequence NUMBERS.NAT N ∧ VALUED_0.isIncreasing N ∧
      ∀ k, k ∈ NUMBERS.NAT → P (FUNCT_1.apply N k) := by
  let fNat := chooseIncreasingNat P hunb
  have hf_lt : ∀ k : Nat, (fNat k).1 <ᵉ (fNat (k + 1)).1 := fun k => by
    have hspec := (hunb ((fNat k).1 +ᶜ FUNCT_3.one) (add_mem_NAT (fNat k).2.1 one_mem_NAT)).choose_spec
    exact ext_lt_of_lt_of_le (nat_isExtReal (fNat k).2.1)
      (nat_isExtReal (add_mem_NAT (fNat k).2.1 one_mem_NAT))
      (nat_isExtReal hspec.1) (lt_succ_nat (fNat k).2.1) hspec.2.1
  have hf_strictMono : ∀ a b : Nat, a < b → (fNat a).1 <ᵉ (fNat b).1 := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact ext_lt_trans (nat_isExtReal (fNat a).2.1) (nat_isExtReal (fNat b).2.1)
          (nat_isExtReal (fNat (b + 1)).2.1) (ih hlt) (hf_lt b)
      · exact hf_lt a
  obtain ⟨N, hNfn, hNapp⟩ := exists_seq_from_nat NUMBERS.NAT (fun k => (fNat k).1) (fun k => (fNat k).2.1)
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hNfn hNATne
  refine ⟨N, hNfn, ?_, ?_⟩
  · intro e1 e2 _ _ he1 he2 hlt
    have he1N : e1 ∈ NUMBERS.NAT := hdom ▸ he1
    have he2N : e2 ∈ NUMBERS.NAT := hdom ▸ he2
    obtain ⟨a, rfl⟩ := ofNat_surj he1N
    obtain ⟨b, rfl⟩ := ofNat_surj he2N
    have hab : a < b := by
      have h := (lt_iff_toNat_lt (ofNat_mem a) (ofNat_mem b)).mp hlt
      rwa [toNat_ofNat, toNat_ofNat] at h
    rw [hNapp a, hNapp b]
    exact hf_strictMono a b hab
  · intro k hk
    obtain ⟨a, rfl⟩ := ofNat_surj hk
    rw [hNapp a]
    exact (fNat a).2.2

private theorem comp_seq_apply {T : STRUCT_0.OneSorted.{u}} {S N n : TarskiSet.{u}}
    (hS : FRECHET.isSequenceOf S T) (hN : NAT_1.isSequence NUMBERS.NAT N)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (RELAT_1.comp N S) n = FUNCT_1.apply S (FUNCT_1.apply N n) := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hdomN : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN hNATne
  exact FUNCT_1.th13 hN.1.1.2 hS.1.1.2 (hdomN.symm ▸ hn)

private theorem seq_rng_sub_iff {T : STRUCT_0.OneSorted.{u}} {S A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hS : FRECHET.isSequenceOf S T) :
    RELAT_1.rng S ⊆ A ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n ∈ A := by
  have hdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hTne
  constructor
  · intro h n hn
    exact h _ ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, hdom.symm ▸ hn, rfl⟩)
  · intro h y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hS.1.1.2).mp hy
    exact h n (hdom ▸ hn)

private noncomputable def nestedBasisNat (f : TarskiSet.{u}) : Nat → TarskiSet.{u}
  | 0 => FUNCT_1.apply f (ofNat.{u} 0)
  | k + 1 => nestedBasisNat f k ∩ FUNCT_1.apply f (ofNat.{u} (k + 1))

private theorem mem_to_isPoint {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isPoint x T.toOneSorted :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

private theorem isPoint_to_mem {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : PRE_TOPC.isPoint x T.toOneSorted) : x ∈ T.carrier :=
  hx.elim (fun ⟨h0, _⟩ => False.elim (hTne (TARSKI.th1 (fun z => ⟨fun hz => False.elim (h0 ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)))) (fun ⟨_, h⟩ => h)

private theorem isSubsequence_of_comp {T : STRUCT_0.OneSorted.{u}} {S N : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hS : FRECHET.isSequenceOf S T) (hN : NAT_1.isSequence NUMBERS.NAT N)
    (hinc : VALUED_0.isIncreasing N) :
    VALUED_0.isSubsequence S (RELAT_1.comp N S) ∧ FRECHET.isSequenceOf (RELAT_1.comp N S) T := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hcomp_fn : FRECHET.isSequenceOf (RELAT_1.comp N S) T :=
    comp_isFunctionOf hN hS hNATne hTne
  exact ⟨⟨⟨hcomp_fn.1.1, FUNCT_2.functionOf_dom_eq hcomp_fn hTne⟩, N, hN, hinc, rfl⟩, hcomp_fn⟩

/-! ## Lemmas (`Lm1`–`Lm5`) -/

/-- `FRECHET2:Lm1` — if every singleton `{p}` satisfies `Cl({p}) = {p}`, then `T` is `T_1`. -/
theorem lm1 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hcl : ∀ p, p ∈ T.carrier → PRE_TOPC.Cl T (TARSKI.singleton p) = TARSKI.singleton p) :
    PRE_TOPC.isT1 T := by
  refine (URYSOHN1.th19 hT hTne).mpr (fun p hp => ?_)
  exact (PRE_TOPC.th22 (fun x hx => ((TARSKI.def1 p x).mp hx) ▸ hp)).2 hT (hcl p hp)

/-- `FRECHET2:Lm2` — if `T` is not `T_1`, there exist distinct `x1, x2` with `x2 ∈ Cl({x1})`. -/
theorem lm2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hnot : ¬ PRE_TOPC.isT1 T) :
    ∃ x1 x2 : TarskiSet.{u},
      x1 ∈ T.carrier ∧ x2 ∈ T.carrier ∧ x1 ≠ x2 ∧ x2 ∈ PRE_TOPC.Cl T (TARSKI.singleton x1) := by
  have hex : ∃ p, p ∈ T.carrier ∧ PRE_TOPC.Cl T (TARSKI.singleton p) ≠ TARSKI.singleton p :=
    Classical.byContradiction fun hno => hnot (lm1 hT hTne (fun p hp =>
      Classical.byContradiction fun hne => hno ⟨p, hp, hne⟩))
  obtain ⟨x1, hx1, hne⟩ := hex
  have hsub : TARSKI.singleton x1 ⊆ PRE_TOPC.Cl T (TARSKI.singleton x1) :=
    PRE_TOPC.th18 (fun x hx => ((TARSKI.def1 x1 x).mp hx) ▸ hx1)
  have hex2 : ∃ x2, x2 ∈ PRE_TOPC.Cl T (TARSKI.singleton x1) ∧ x2 ∉ TARSKI.singleton x1 :=
    Classical.byContradiction fun hno => hne (XBOOLE_0.def10.mpr ⟨fun x hx =>
      Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩, hsub⟩)
  obtain ⟨x2, hx2cl, hx2not⟩ := hex2
  have hx2 : x2 ∈ T.carrier := PRE_TOPC.Cl_isSubset T (TARSKI.singleton x1) x2 hx2cl
  exact ⟨x1, x2, hx1, hx2, fun heq => hx2not ((TARSKI.def1 x1 x2).mpr heq.symm), hx2cl⟩

/-- `FRECHET2:Lm3` — if `T` is not `T_1`, there exist `x1 ≠ x2` such that `NAT --> x1`
converges to `x2`. -/
theorem lm3 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hnot : ¬ PRE_TOPC.isT1 T) :
    ∃ x1 x2 S : TarskiSet.{u},
      x1 ∈ T.carrier ∧ x2 ∈ T.carrier ∧ FRECHET.isSequenceOf S T.toOneSorted ∧
      S = FUNCOP_1.mapsTo NUMBERS.NAT x1 ∧ x1 ≠ x2 ∧ FRECHET.isConvergentTo T S x2 := by
  obtain ⟨x1, x2, hx1, hx2, hne, hx2cl⟩ := lm2 hT hTne hnot
  refine ⟨x1, x2, FUNCOP_1.mapsTo NUMBERS.NAT x1, hx1, hx2, ?_, rfl, hne, ?_⟩
  · exact FUNCOP_1.th45 NUMBERS.NAT T.carrier x1 hx1
  · intro U hU hUopen hx2U
    have hmeets := ((PRE_TOPC.th24 (T := T) (A := TARSKI.singleton x1) (mem_to_isPoint hx2)).mp hx2cl).2 U hU hUopen hx2U
    have hinter : (TARSKI.singleton x1 ∩ U) ≠ (∅ : TarskiSet.{u}) := hmeets
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hinter
    have ⟨hy1, hyU⟩ := (XBOOLE_0.def4 _ _ _).mp hy
    have hx1U : x1 ∈ U := ((TARSKI.def1 x1 y).mp hy1) ▸ hyU
    refine ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
    rw [FUNCOP_1.th7 hm]; exact hx1U

/-- `FRECHET2:Lm4` — every `T_2` space is `T_1`. -/
theorem lm4 {T : PRE_TOPC.TopStruct.{u}} (hT2 : PRE_TOPC.isT2 T) : PRE_TOPC.isT1 T :=
  PRE_TOPC.isT1_of_isT2 hT2

/-- `FRECHET2:Lm5` — in a first-countable `TopSpace`, every point `x` has a nested
countable local basis `S : NAT → B` with `m ≥ n → S.m ⊆ S.n`. -/
theorem lm5 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hfc : FRECHET.isFirstCountable T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    ∃ B S : TarskiSet.{u},
      YELLOW_8.isBasisAt T x B ∧ FUNCT_1.isFunction S ∧
      RELAT_1.dom S = NUMBERS.NAT ∧ RELAT_1.rng S = B ∧
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
        FUNCT_1.apply S m ⊆ FUNCT_1.apply S n := by
  obtain ⟨B0, hB0, hB0cnt⟩ := hfc x hx
  have hB0ne : B0 ≠ (∅ : TarskiSet.{u}) := FRECHET.th3 hT hTne hx hB0
  obtain ⟨f, hffn, hfrng⟩ := CARD_3.th96 hB0ne hB0cnt
  have hfk_mem : ∀ k : Nat, FUNCT_1.apply f (ofNat.{u} k) ∈ B0 := fun k =>
    FUNCT_2.th5 hffn hB0ne (ofNat_mem k)
  have hg_props : ∀ k : Nat,
      nestedBasisNat f k ⊆ T.carrier ∧ PRE_TOPC.isOpen T (nestedBasisNat f k) ∧ x ∈ nestedBasisNat f k := by
    intro k; induction k with
    | zero =>
      dsimp only [nestedBasisNat]
      have h0 := YELLOW_8.th12 hB0 (hfk_mem 0)
      exact ⟨(ZFMISC_1.def1 T.carrier _).mp (hB0.1 _ (hfk_mem 0)), h0.1, h0.2⟩
    | succ k ih =>
      dsimp only [nestedBasisNat]
      have h1 := YELLOW_8.th12 hB0 (hfk_mem (k + 1))
      refine ⟨fun z hz => ih.1 z ((XBOOLE_0.def4 _ _ _).mp hz).1,
        hT.2.2 _ _ ih.1 ((ZFMISC_1.def1 T.carrier _).mp (hB0.1 _ (hfk_mem (k + 1)))) ih.2.1 h1.1,
        (XBOOLE_0.def4 _ _ _).mpr ⟨ih.2.2, h1.2⟩⟩
  have hg_sub_f : ∀ k : Nat, nestedBasisNat f k ⊆ FUNCT_1.apply f (ofNat.{u} k) := fun k => by
    cases k with
    | zero => dsimp only [nestedBasisNat]; exact fun _ hz => hz
    | succ k => dsimp only [nestedBasisNat]; exact fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hg_anti : ∀ a b : Nat, a ≤ b → nestedBasisNat f b ⊆ nestedBasisNat f a := by
    intro a b hab
    induction b with
    | zero =>
      cases Nat.le_zero.mp hab
      exact fun _ hz => hz
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hlt | rfl
      · dsimp only [nestedBasisNat]
        exact fun z hz => ih (Nat.le_of_lt_succ hlt) z ((XBOOLE_0.def4 _ _ _).mp hz).1
      · exact fun _ hz => hz
  obtain ⟨S, hSfn, hSapp⟩ := exists_seq_from_nat (ZFMISC_1.bool T.carrier) (nestedBasisNat f)
    (fun k => (ZFMISC_1.def1 T.carrier (nestedBasisNat f k)).mpr (hg_props k).1)
  have hPne : ZFMISC_1.bool T.carrier ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((ZFMISC_1.def1 T.carrier ∅).mpr XBOOLE_1.th2)
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hSfn hPne
  refine ⟨RELAT_1.rng S, S, ?_, hSfn.1.1, hSdom, rfl, ?_⟩
  · refine ⟨fun V hV => ?_, fun V hV => ?_, ?_, fun V hV hVopen hxV => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hSfn.1.1.2).mp hV
      obtain ⟨k, rfl⟩ := ofNat_surj (hSdom ▸ hn)
      rw [hSapp k]; exact (ZFMISC_1.def1 T.carrier _).mpr (hg_props k).1
    · obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hSfn.1.1.2).mp hV
      obtain ⟨k, rfl⟩ := ofNat_surj (hSdom ▸ hn)
      rw [hSapp k]; exact (hg_props k).2.1
    · refine (SETFAM_1.th43 (X := T.carrier) (R := RELAT_1.rng S) (x := x) (fun V hV => by
        obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hSfn.1.1.2).mp hV
        obtain ⟨k, rfl⟩ := ofNat_surj (hSdom ▸ hn)
        rw [hSapp k]; exact (ZFMISC_1.def1 T.carrier _).mpr (hg_props k).1) hx).mpr (fun V hV => ?_)
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hSfn.1.1.2).mp hV
      obtain ⟨k, rfl⟩ := ofNat_surj (hSdom ▸ hn)
      rw [hSapp k]; exact (hg_props k).2.2
    · obtain ⟨W, hWB0, hWV⟩ := hB0.2.2.2 V hV hVopen hxV
      have hWrng : W ∈ RELAT_1.rng f := hfrng.symm ▸ hWB0
      obtain ⟨n, hn, hfnW⟩ := (FUNCT_1.def3 hffn.1.1.2).mp hWrng
      have hdomf : RELAT_1.dom f = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hffn hB0ne
      have hnN : n ∈ NUMBERS.NAT := hdomf ▸ hn
      obtain ⟨k, rfl⟩ := ofNat_surj hnN
      refine ⟨nestedBasisNat f k, ?_, fun z hz => hWV z (hfnW ▸ hg_sub_f k z hz)⟩
      rw [← hSapp k]
      exact (FUNCT_1.def3 hSfn.1.1.2).mpr ⟨ofNat.{u} k, hSdom.symm ▸ ofNat_mem k, rfl⟩
  · intro n m hn hm hle
    obtain ⟨a, rfl⟩ := ofNat_surj hn
    obtain ⟨b, rfl⟩ := ofNat_surj hm
    have hab : a ≤ b := by
      have h := (le_iff_toNat_le (ofNat_mem a) (ofNat_mem b)).mp hle
      rwa [toNat_ofNat, toNat_ofNat] at h
    rw [hSapp a, hSapp b]
    exact hg_anti a b hab

/-! ## Subsequences, Limits, and Continuity (`Th1`–`Th12`) -/

/-- `FRECHET2:1` — composition of a sequence `S` of `T` with an increasing sequence `NS` of `NAT`
is a sequence of `T`. -/
theorem th1 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S NS : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T)
    (hNS : NAT_1.isSequence NUMBERS.NAT NS) (_hinc : VALUED_0.isIncreasing NS) :
    FRECHET.isSequenceOf (RELAT_1.comp NS S) T :=
  comp_isFunctionOf hNS hS (mem_ne NUMBERS.zero_mem_NAT) hTne

/-- `FRECHET2:2` — `id NAT` is an increasing sequence of `NAT`. -/
theorem th2 {RS : TarskiSet.{u}} (hRS : RS = RELAT_1.id NUMBERS.NAT) :
    NAT_1.isSequence NUMBERS.NAT RS ∧ VALUED_0.isIncreasing RS := by
  subst hRS
  have hfn_id : FUNCT_1.isFunction (RELAT_1.id NUMBERS.NAT) :=
    ⟨RELAT_1.id_isRelation NUMBERS.NAT, fun x y1 y2 h1 h2 => by
      have ⟨_, hxy1⟩ := (RELAT_1.def10 NUMBERS.NAT x y1).mp h1
      have ⟨_, hxy2⟩ := (RELAT_1.def10 NUMBERS.NAT x y2).mp h2
      exact hxy1.symm.trans hxy2⟩
  have hdom_id : RELAT_1.dom (RELAT_1.id NUMBERS.NAT) = NUMBERS.NAT := RELAT_1.th45.1
  have hfn : NAT_1.isSequence NUMBERS.NAT (RELAT_1.id NUMBERS.NAT) := by
    refine ⟨⟨hfn_id, fun p hp => ?_⟩,
      fun _ => hdom_id, fun h0 => False.elim (mem_ne NUMBERS.zero_mem_NAT h0)⟩
    obtain ⟨x, y, rfl⟩ := hfn_id.1 p hp
    have ⟨hx, hxy⟩ := (RELAT_1.def10 NUMBERS.NAT x y).mp hp
    exact ZFMISC_1.th87.mpr ⟨hx, hxy ▸ hx⟩
  refine ⟨hfn, fun e1 e2 _ _ he1 he2 hlt => ?_⟩
  have h1 : e1 ∈ NUMBERS.NAT := hdom_id ▸ he1
  have h2 : e2 ∈ NUMBERS.NAT := hdom_id ▸ he2
  rwa [FUNCT_1.th18 h1, FUNCT_1.th18 h2]

/-- `FRECHET2:3` — if no subsequence of `S` has range inside `A`, then `S` is eventually outside `A`. -/
theorem th3 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S A : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T) (_hA : A ⊆ T.carrier)
    (hno : ∀ S1, VALUED_0.isSubsequence S S1 → ¬ RELAT_1.rng S1 ⊆ A) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ∉ A := by
  apply Classical.byContradiction
  intro hcontra
  have hunb : ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ FUNCT_1.apply S m ∈ A := by
    intro n hn
    apply Classical.byContradiction
    intro hnoM
    exact hcontra ⟨n, hn, fun m hm hle hmem => hnoM ⟨m, hm, hle, hmem⟩⟩
  obtain ⟨N, hNfn, hNinc, hNP⟩ := exists_increasing_seq_of_unbounded (fun m => FUNCT_1.apply S m ∈ A) hunb
  obtain ⟨hsub, hcomp_seq⟩ := isSubsequence_of_comp hTne hS hNfn hNinc
  refine hno (RELAT_1.comp N S) hsub ((seq_rng_sub_iff hTne hcomp_seq).mpr (fun k hk => ?_))
  rw [comp_seq_apply hS hNfn hk]
  exact hNP k hk

/-- `FRECHET2:4` — if `rng S ⊆ A ∪ B`, then `S` has a subsequence with range in `A` or in `B`. -/
theorem th4 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S A B : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T)
    (hA : A ⊆ T.carrier) (_hB : B ⊆ T.carrier) (hAB : RELAT_1.rng S ⊆ A ∪ B) :
    ∃ S1, VALUED_0.isSubsequence S S1 ∧ FRECHET.isSequenceOf S1 T ∧
      (RELAT_1.rng S1 ⊆ A ∨ RELAT_1.rng S1 ⊆ B) := by
  by_cases hAsub : ∃ S1, VALUED_0.isSubsequence S S1 ∧ RELAT_1.rng S1 ⊆ A
  · obtain ⟨S1, ⟨_, N, hNseq, hNinc, rfl⟩, hS1A⟩ := hAsub
    obtain ⟨hsub, hcomp_seq⟩ := isSubsequence_of_comp hTne hS hNseq hNinc
    exact ⟨RELAT_1.comp N S, hsub, hcomp_seq, Or.inl hS1A⟩
  · have hnoA : ∀ S1, VALUED_0.isSubsequence S S1 → ¬ RELAT_1.rng S1 ⊆ A :=
      fun S1 hsub hsubA => hAsub ⟨S1, hsub, hsubA⟩
    obtain ⟨n0, hn0, hout⟩ := th3 hTne hS hA hnoA
    have hunbB : ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ FUNCT_1.apply S m ∈ B := by
      intro n hn
      obtain ⟨m, hm, hnm, hn0m⟩ := nat_max_exists n n0 hn hn0
      have hSmAB : FUNCT_1.apply S m ∈ A ∪ B := (seq_rng_sub_iff hTne hS).mp hAB m hm
      rcases (XBOOLE_0.def3 _ _ _).mp hSmAB with hSmA | hSmB
      · exact False.elim (hout m hm hn0m hSmA)
      · exact ⟨m, hm, hnm, hSmB⟩
    obtain ⟨N, hNfn, hNinc, hNP⟩ := exists_increasing_seq_of_unbounded (fun m => FUNCT_1.apply S m ∈ B) hunbB
    obtain ⟨hsub, hcomp_seq⟩ := isSubsequence_of_comp hTne hS hNfn hNinc
    refine ⟨RELAT_1.comp N S, hsub, hcomp_seq, Or.inr ((seq_rng_sub_iff hTne hcomp_seq).mpr (fun k hk => ?_))⟩
    rw [comp_seq_apply hS hNfn hk]
    exact hNP k hk

/-- `FRECHET2:5` — if limits of sequences in `T` are unique, then `T` is `T_1`. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (huniq : ∀ S, FRECHET.isSequenceOf S T.toOneSorted →
      ∀ x1 x2, x1 ∈ T.carrier → x2 ∈ T.carrier →
        x1 ∈ FRECHET.Lim T S → x2 ∈ FRECHET.Lim T S → x1 = x2) :
    PRE_TOPC.isT1 T := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨x1, x2, S, hx1, hx2, hS, hSeq, hne, hconv2⟩ := lm3 hT hTne hnot
  have hconv1 : FRECHET.isConvergentTo T S x1 := by
    intro U _ _ hx1U
    refine ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
    rw [hSeq, FUNCOP_1.th7 hm]; exact hx1U
  exact hne (huniq S hS x1 x2 hx1 hx2 ((FRECHET.def5 hx1).mpr hconv1) ((FRECHET.def5 hx2).mpr hconv2))

/-- `FRECHET2:6` — in a `T_2` space, limits of sequences are unique. -/
theorem th6 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T)
    {S x1 x2 : TarskiSet.{u}} (_hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hx1 : x1 ∈ T.carrier) (hx2 : x2 ∈ T.carrier)
    (h1 : x1 ∈ FRECHET.Lim T S) (h2 : x2 ∈ FRECHET.Lim T S) :
    x1 = x2 := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨G1, G2, hG1, hG2, hG1op, hG2op, hx1G1, hx2G2, hmiss⟩ := hT2 x1 x2 (mem_to_isPoint hx1) (mem_to_isPoint hx2) hne
  obtain ⟨n1, hn1, hconv1⟩ := ((FRECHET.def5 hx1).mp h1) G1 hG1 hG1op hx1G1
  obtain ⟨n2, hn2, hconv2⟩ := ((FRECHET.def5 hx2).mp h2) G2 hG2 hG2op hx2G2
  obtain ⟨m, hm, hn1m, hn2m⟩ := nat_max_exists n1 n2 hn1 hn2
  have hmem : FUNCT_1.apply S m ∈ G1 ∩ G2 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hconv1 m hm hn1m, hconv2 m hm hn2m⟩
  exact not_mem_empty _ (hmiss ▸ hmem)

/-- `FRECHET2:7` — a first-countable `TopSpace` is `T_2` iff limits of sequences are unique. -/
theorem th7 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hfc : FRECHET.isFirstCountable T) :
    PRE_TOPC.isT2 T ↔
      ∀ S, FRECHET.isSequenceOf S T.toOneSorted →
        ∀ x1 x2, x1 ∈ T.carrier → x2 ∈ T.carrier →
          x1 ∈ FRECHET.Lim T S → x2 ∈ FRECHET.Lim T S → x1 = x2 := by
  constructor
  · intro hT2 S hS x1 x2 hx1 hx2 h1 h2
    exact th6 hT hTne hT2 hS hx1 hx2 h1 h2
  · intro huniq
    apply Classical.byContradiction
    intro hnotT2
    have hex : ∃ x1 x2, x1 ∈ T.carrier ∧ x2 ∈ T.carrier ∧ x1 ≠ x2 ∧
        ∀ G1 G2, G1 ⊆ T.carrier → G2 ⊆ T.carrier →
          PRE_TOPC.isOpen T G1 → PRE_TOPC.isOpen T G2 →
          x1 ∈ G1 → x2 ∈ G2 → (G1 ∩ G2) ≠ (∅ : TarskiSet.{u}) := by
      apply Classical.byContradiction
      intro hno
      apply hnotT2
      intro x1 x2 hx1p hx2p hne
      have hx1 : x1 ∈ T.carrier := isPoint_to_mem hTne hx1p
      have hx2 : x2 ∈ T.carrier := isPoint_to_mem hTne hx2p
      apply Classical.byContradiction
      intro hnoG
      exact hno ⟨x1, x2, hx1, hx2, hne, fun G1 G2 hG1 hG2 hG1o hG2o hx1G hx2G hneI =>
        hnoG ⟨G1, G2, hG1, hG2, hG1o, hG2o, hx1G, hx2G, hneI⟩⟩
    obtain ⟨x1, x2, hx1, hx2, hne, hinter⟩ := hex
    obtain ⟨B1, S1, hB1, hS1fn, hS1dom, hS1rng, hS1anti⟩ := lm5 hT hTne hfc hx1
    obtain ⟨B2, S2, hB2, hS2fn, hS2dom, hS2rng, hS2anti⟩ := lm5 hT hTne hfc hx2
    have hpt : ∀ k : Nat, ∃ y, y ∈ FUNCT_1.apply S1 (ofNat.{u} k) ∩ FUNCT_1.apply S2 (ofNat.{u} k) := by
      intro k
      have h1B : FUNCT_1.apply S1 (ofNat.{u} k) ∈ B1 :=
        hS1rng ▸ (FUNCT_1.def3 hS1fn.2).mpr ⟨ofNat.{u} k, hS1dom.symm ▸ ofNat_mem k, rfl⟩
      have h2B : FUNCT_1.apply S2 (ofNat.{u} k) ∈ B2 :=
        hS2rng ▸ (FUNCT_1.def3 hS2fn.2).mpr ⟨ofNat.{u} k, hS2dom.symm ▸ ofNat_mem k, rfl⟩
      have h1p := YELLOW_8.th12 hB1 h1B
      have h2p := YELLOW_8.th12 hB2 h2B
      exact XBOOLE_0.th7 (hinter _ _ ((ZFMISC_1.def1 T.carrier _).mp (hB1.1 _ h1B))
        ((ZFMISC_1.def1 T.carrier _).mp (hB2.1 _ h2B)) h1p.1 h2p.1 h1p.2 h2p.2)
    let g : Nat → TarskiSet.{u} := fun k => (hpt k).choose
    have hg_mem : ∀ k : Nat, g k ∈ T.carrier := fun k => by
      have h1B : FUNCT_1.apply S1 (ofNat.{u} k) ∈ B1 :=
        hS1rng ▸ (FUNCT_1.def3 hS1fn.2).mpr ⟨ofNat.{u} k, hS1dom.symm ▸ ofNat_mem k, rfl⟩
      exact (ZFMISC_1.def1 T.carrier _).mp (hB1.1 _ h1B) _ ((XBOOLE_0.def4 _ _ _).mp (hpt k).choose_spec).1
    obtain ⟨S, hSfn, hSapp⟩ := exists_seq_from_nat T.carrier g hg_mem
    have hconv1 : FRECHET.isConvergentTo T S x1 := by
      intro U hU hUopen hx1U
      obtain ⟨W, hWB1, hWU⟩ := hB1.2.2.2 U hU hUopen hx1U
      obtain ⟨n, hn, hS1n⟩ := (FUNCT_1.def3 hS1fn.2).mp (hS1rng.symm ▸ hWB1)
      have hnN : n ∈ NUMBERS.NAT := hS1dom ▸ hn
      refine ⟨n, hnN, fun m hm hnm => ?_⟩
      obtain ⟨k, rfl⟩ := ofNat_surj hm
      rw [hSapp k]
      have hgk1 : g k ∈ FUNCT_1.apply S1 (ofNat.{u} k) := ((XBOOLE_0.def4 _ _ _).mp (hpt k).choose_spec).1
      exact hWU _ (hS1n ▸ hS1anti n (ofNat.{u} k) hnN (ofNat_mem k) hnm _ hgk1)
    have hconv2 : FRECHET.isConvergentTo T S x2 := by
      intro U hU hUopen hx2U
      obtain ⟨W, hWB2, hWU⟩ := hB2.2.2.2 U hU hUopen hx2U
      obtain ⟨n, hn, hS2n⟩ := (FUNCT_1.def3 hS2fn.2).mp (hS2rng.symm ▸ hWB2)
      have hnN : n ∈ NUMBERS.NAT := hS2dom ▸ hn
      refine ⟨n, hnN, fun m hm hnm => ?_⟩
      obtain ⟨k, rfl⟩ := ofNat_surj hm
      rw [hSapp k]
      have hgk2 : g k ∈ FUNCT_1.apply S2 (ofNat.{u} k) := ((XBOOLE_0.def4 _ _ _).mp (hpt k).choose_spec).2
      exact hWU _ (hS2n ▸ hS2anti n (ofNat.{u} k) hnN (ofNat_mem k) hnm _ hgk2)
    exact hne (huniq S hSfn x1 x2 hx1 hx2 ((FRECHET.def5 hx1).mpr hconv1) ((FRECHET.def5 hx2).mpr hconv2))

/-- `FRECHET2:8` — if `S` is not convergent, then `Lim S = ∅`. -/
theorem th8 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (_hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hnc : ¬ FRECHET.isConvergent T S) :
    FRECHET.Lim T S = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx
    have hxT : x ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hx).1
    exact False.elim (hnc ⟨x, hxT, ((FRECHET.def5 hxT).mp hx)⟩)
  · intro h0; exact False.elim (not_mem_empty x h0)

/-- `FRECHET2:9` — if `A` is closed and `rng S ⊆ A`, then `Lim S ⊆ A`. -/
theorem th9 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAcl : PRE_TOPC.isClosed T A) :
    ∀ S, FRECHET.isSequenceOf S T.toOneSorted → RELAT_1.rng S ⊆ A → FRECHET.Lim T S ⊆ A :=
  fun _S hS hSrng => FRECHET.th24 hT hTne hA hAcl hS hSrng

/-- `FRECHET2:10` — if `S` does not converge to `x`, then `S` has a subsequence `S1`
no subsequence of which converges to `x`. -/
theorem th10 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (_hx : x ∈ T.carrier) (hnc : ¬ FRECHET.isConvergentTo T S x) :
    ∃ S1, VALUED_0.isSubsequence S S1 ∧ FRECHET.isSequenceOf S1 T.toOneSorted ∧
      ∀ S2, VALUED_0.isSubsequence S1 S2 → ¬ FRECHET.isConvergentTo T S2 x := by
  have hexU : ∃ U, U ⊆ T.carrier ∧ PRE_TOPC.isOpen T U ∧ x ∈ U ∧
      ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ FUNCT_1.apply S m ∉ U := by
    apply Classical.byContradiction
    intro hno
    apply hnc
    intro U hU hUopen hxU
    apply Classical.byContradiction
    intro hnoN
    exact hno ⟨U, hU, hUopen, hxU, fun n hn => Classical.byContradiction fun hnoM =>
      hnoN ⟨n, hn, fun m hm hnm => Classical.byContradiction fun hnotU => hnoM ⟨m, hm, hnm, hnotU⟩⟩⟩
  obtain ⟨U, hU, hUopen, hxU, hunb⟩ := hexU
  obtain ⟨N, hNfn, hNinc, hNP⟩ := exists_increasing_seq_of_unbounded (fun m => FUNCT_1.apply S m ∉ U) hunb
  obtain ⟨hsub1, hS1seq⟩ := isSubsequence_of_comp hTne hS hNfn hNinc
  refine ⟨RELAT_1.comp N S, hsub1, hS1seq, fun S2 hsub2 hconv2 => ?_⟩
  obtain ⟨_, N2, hN2seq, _, rfl⟩ := hsub2
  obtain ⟨n0, hn0, hconvU⟩ := hconv2 U hU hUopen hxU
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hmem : FUNCT_1.apply (RELAT_1.comp N2 (RELAT_1.comp N S)) n0 ∈ U :=
    hconvU n0 hn0 (XXREAL_0.le_refl (nat_isExtReal hn0))
  have hN2n0 : FUNCT_1.apply N2 n0 ∈ NUMBERS.NAT := FUNCT_2.th5 hN2seq hNATne hn0
  rw [comp_seq_apply hS1seq hN2seq hn0, comp_seq_apply hS hNfn hN2n0] at hmem
  exact hNP (FUNCT_1.apply N2 n0) hN2n0 hmem

/-- `FRECHET2:11` — a continuous function `f : T1 → T2` satisfies `f.:(Lim S1) ⊆ Lim (f * S1)`. -/
theorem th11 {T1 T2 : PRE_TOPC.TopStruct.{u}} (_hT1 : PRE_TOPC.isTopSpace T1)
    (_hT2 : PRE_TOPC.isTopSpace T2) (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T1.carrier T2.carrier)
    (hcont : PRE_TOPC.isContinuous T1 T2 f) :
    ∀ S1 S2, FRECHET.isSequenceOf S1 T1.toOneSorted → FRECHET.isSequenceOf S2 T2.toOneSorted →
      S2 = RELAT_1.comp S1 f →
      RELAT_1.image f (FRECHET.Lim T1 S1) ⊆ FRECHET.Lim T2 S2 := by
  intro S1 S2 hS1 _hS2 hS2eq y hy
  obtain ⟨x, hxy, hxLim⟩ := (RELAT_1.def13 f (FRECHET.Lim T1 S1) y).mp hy
  have hxT1 : x ∈ T1.carrier := ((AXIOMS.sep_iff _ _ _).mp hxLim).1
  have hfdom : RELAT_1.dom f = T1.carrier := FUNCT_2.functionOf_dom_eq hf hT2ne
  have hy_eq : y = FUNCT_1.apply f x := (FUNCT_1.th1 hf.1.1.2).mp hxy |>.2
  have hyT2 : y ∈ T2.carrier := hy_eq ▸ FUNCT_2.th5 hf hT2ne hxT1
  refine (FRECHET.def5 hyT2).mpr (fun U hU hUopen hyU => ?_)
  have hUc_cl : PRE_TOPC.isClosed T2 (T2.carrier \ U) := by
    have hdbl : T2.carrier \ (T2.carrier \ U) = U := by
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def5, XBOOLE_0.def5]
      exact ⟨fun ⟨hzT, hnot⟩ => Classical.byContradiction fun hzU => hnot ⟨hzT, hzU⟩,
        fun hzU => ⟨hU z hzU, fun ⟨_, hn⟩ => hn hzU⟩⟩
    change PRE_TOPC.isOpen T2 (T2.carrier \ (T2.carrier \ U))
    rwa [hdbl]
  have hpre_cl : PRE_TOPC.isClosed T1 (RELAT_1.invimage f (T2.carrier \ U)) :=
    hcont (T2.carrier \ U) (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) hUc_cl
  have hpre_eq : T1.carrier \ RELAT_1.invimage f (T2.carrier \ U) = RELAT_1.invimage f U := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨hzT1, hnot⟩
      have hfzT2 : FUNCT_1.apply f z ∈ T2.carrier := FUNCT_2.th5 hf hT2ne hzT1
      have hpair : TARSKI.pair z (FUNCT_1.apply f z) ∈ f :=
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hzT1, rfl⟩
      refine ⟨FUNCT_1.apply f z, hpair, Classical.byContradiction fun hnotU =>
        hnot ⟨FUNCT_1.apply f z, hpair, (XBOOLE_0.def5 _ _ _).mpr ⟨hfzT2, hnotU⟩⟩⟩
    · rintro ⟨w, hzw, hwU⟩
      have hzT1 : z ∈ T1.carrier := hfdom ▸ (FUNCT_1.th1 hf.1.1.2).mp hzw |>.1
      have hweq : w = FUNCT_1.apply f z := (FUNCT_1.th1 hf.1.1.2).mp hzw |>.2
      refine ⟨hzT1, fun ⟨w', hzw', hw'c⟩ => ?_⟩
      have hw'eq : w' = w := ((FUNCT_1.th1 hf.1.1.2).mp hzw' |>.2).trans hweq.symm
      exact ((XBOOLE_0.def5 _ _ _).mp hw'c).2 (hw'eq ▸ hwU)
  have hV_sub : RELAT_1.invimage f U ⊆ T1.carrier := fun z hz => by
    obtain ⟨_, hzw, _⟩ := (RELAT_1.def14 f U z).mp hz
    exact hfdom ▸ (FUNCT_1.th1 hf.1.1.2).mp hzw |>.1
  have hV_open : PRE_TOPC.isOpen T1 (RELAT_1.invimage f U) := by
    rw [← hpre_eq]
    exact hpre_cl
  have hxV : x ∈ RELAT_1.invimage f U :=
    (RELAT_1.def14 f U x).mpr ⟨y, hxy, hyU⟩
  obtain ⟨n0, hn0, hconv1⟩ := ((FRECHET.def5 hxT1).mp hxLim) (RELAT_1.invimage f U) hV_sub hV_open hxV
  have hS1dom : RELAT_1.dom S1 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS1 hT1ne
  refine ⟨n0, hn0, fun m hm hnm => ?_⟩
  have hS1mV : FUNCT_1.apply S1 m ∈ RELAT_1.invimage f U := hconv1 m hm hnm
  obtain ⟨w, hpair, hwU⟩ := (RELAT_1.def14 f U _).mp hS1mV
  have hweq : w = FUNCT_1.apply f (FUNCT_1.apply S1 m) := (FUNCT_1.th1 hf.1.1.2).mp hpair |>.2
  rw [hS2eq, FUNCT_1.th13 hS1.1.1.2 hf.1.1.2 (hS1dom.symm ▸ hm), ← hweq]
  exact hwU

/-- `FRECHET2:12` — for a sequential space `T1`, `f : T1 → T2` is continuous iff
`f.:(Lim S1) ⊆ Lim (f * S1)` for all sequences `S1`. -/
theorem th12 {T1 T2 : PRE_TOPC.TopStruct.{u}} (hT1 : PRE_TOPC.isTopSpace T1)
    (hT2 : PRE_TOPC.isTopSpace T2) (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u})) (hseq : FRECHET.isSequential T1)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T1.carrier T2.carrier) :
    PRE_TOPC.isContinuous T1 T2 f ↔
      ∀ S1 S2, FRECHET.isSequenceOf S1 T1.toOneSorted → FRECHET.isSequenceOf S2 T2.toOneSorted →
        S2 = RELAT_1.comp S1 f →
        RELAT_1.image f (FRECHET.Lim T1 S1) ⊆ FRECHET.Lim T2 S2 := by
  constructor
  · exact fun hcont => th11 hT1 hT2 hT1ne hT2ne hf hcont
  · intro hpres A hA hAcl
    have hfdom : RELAT_1.dom f = T1.carrier := FUNCT_2.functionOf_dom_eq hf hT2ne
    have hpre_sub : RELAT_1.invimage f A ⊆ T1.carrier := fun z hz => by
      obtain ⟨_, hzw, _⟩ := (RELAT_1.def14 f A z).mp hz
      exact hfdom ▸ (FUNCT_1.th1 hf.1.1.2).mp hzw |>.1
    refine (hseq (RELAT_1.invimage f A) hpre_sub).mpr (fun S1 hS1 _hconv hS1rng x hxLim => ?_)
    have hS2 : FRECHET.isSequenceOf (RELAT_1.comp S1 f) T2.toOneSorted :=
      comp_isFunctionOf hS1 hf hT1ne hT2ne
    have hS1dom : RELAT_1.dom S1 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS1 hT1ne
    have hS2rng : RELAT_1.rng (RELAT_1.comp S1 f) ⊆ A := by
      refine (seq_rng_sub_iff hT2ne hS2).mpr (fun n hn => ?_)
      rw [FUNCT_1.th13 hS1.1.1.2 hf.1.1.2 (hS1dom.symm ▸ hn)]
      have hS1n_pre : FUNCT_1.apply S1 n ∈ RELAT_1.invimage f A :=
        (seq_rng_sub_iff hT1ne hS1).mp hS1rng n hn
      obtain ⟨w, hpair, hwA⟩ := (RELAT_1.def14 f A _).mp hS1n_pre
      exact ((FUNCT_1.th1 hf.1.1.2).mp hpair |>.2) ▸ hwA
    have hxT1 : x ∈ T1.carrier := ((AXIOMS.sep_iff _ _ _).mp hxLim).1
    have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
      (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxT1, rfl⟩
    have hfxLim2 : FUNCT_1.apply f x ∈ FRECHET.Lim T2 (RELAT_1.comp S1 f) :=
      hpres S1 (RELAT_1.comp S1 f) hS1 hS2 rfl _ ((RELAT_1.def13 f _ _).mpr ⟨x, hpair, hxLim⟩)
    have hfxA : FUNCT_1.apply f x ∈ A := th9 hT2 hT2ne hA hAcl _ hS2 hS2rng _ hfxLim2
    exact (RELAT_1.def14 f A x).mpr ⟨FUNCT_1.apply f x, hpair, hfxA⟩

/-! ## Sequential Closure Operator (`Def1`, `Th13`–`Th23`) -/

/-- `FRECHET2:def 1` — sequential closure `Cl_Seq A` of a subset `A` of `T`. -/
noncomputable def Cl_Seq (T : PRE_TOPC.TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep T.carrier (fun x =>
    ∃ S, FRECHET.isSequenceOf S T.toOneSorted ∧ RELAT_1.rng S ⊆ A ∧ x ∈ FRECHET.Lim T S)

theorem def1 {T : PRE_TOPC.TopStruct.{u}} {A x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    x ∈ Cl_Seq T A ↔
      ∃ S, FRECHET.isSequenceOf S T.toOneSorted ∧ RELAT_1.rng S ⊆ A ∧ x ∈ FRECHET.Lim T S := by
  unfold Cl_Seq; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem Cl_Seq_isSubset (T : PRE_TOPC.TopStruct.{u}) (A : TarskiSet.{u}) :
    Cl_Seq T A ⊆ T.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- `FRECHET2:13` — if `rng S ⊆ A` and `x ∈ Lim S`, then `x ∈ Cl A`. -/
theorem th13 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A S x : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hx : x ∈ T.carrier) (hSrng : RELAT_1.rng S ⊆ A) (hxLim : x ∈ FRECHET.Lim T S) :
    x ∈ PRE_TOPC.Cl T A := by
  refine (PRE_TOPC.th24 (T := T) (A := A) (mem_to_isPoint hx)).mpr ⟨hTne, fun G hG hGop hxG => ?_⟩
  obtain ⟨n0, hn0, hconv⟩ := ((FRECHET.def5 hx).mp hxLim) G hG hGop hxG
  have hSnG : FUNCT_1.apply S n0 ∈ G := hconv n0 hn0 (XXREAL_0.le_refl (nat_isExtReal hn0))
  have hSnA : FUNCT_1.apply S n0 ∈ A := (seq_rng_sub_iff hTne hS).mp hSrng n0 hn0
  exact mem_ne ((XBOOLE_0.def4 _ _ _).mpr ⟨hSnA, hSnG⟩)

/-- `FRECHET2:14` — `Cl_Seq(A) ⊆ Cl(A)`. -/
theorem th14 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    Cl_Seq T A ⊆ PRE_TOPC.Cl T A := fun x hx => by
  have hxT : x ∈ T.carrier := Cl_Seq_isSubset T A x hx
  obtain ⟨S, hS, hSrng, hxLim⟩ := (def1 hxT).mp hx
  exact th13 hTne hA hS hxT hSrng hxLim

/-- `FRECHET2:15` — subsequences preserve convergence. -/
theorem th15 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S S1 x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hsub : VALUED_0.isSubsequence S S1) (_hx : x ∈ T.carrier)
    (hconv : FRECHET.isConvergentTo T S x) :
    FRECHET.isConvergentTo T S1 x := by
  obtain ⟨_, N, hNseq, hNinc, rfl⟩ := hsub
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  intro U hU hUop hxU
  obtain ⟨n0, hn0, hconvU⟩ := hconv U hU hUop hxU
  refine ⟨n0, hn0, fun m hm hnm => ?_⟩
  rw [comp_seq_apply hS hNseq hm]
  have hNm : FUNCT_1.apply N m ∈ NUMBERS.NAT := FUNCT_2.th5 hNseq hNATne hm
  exact hconvU (FUNCT_1.apply N m) hNm
    (XXREAL_0.th2 (nat_isExtReal hn0) (nat_isExtReal hm) (nat_isExtReal hNm)
      hnm (increasing_le_apply hNseq hNinc hm))

/-- `FRECHET2:16` — `Lim S ⊆ Lim S1` for any subsequence `S1` of `S`. -/
theorem th16 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S S1 : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hsub : VALUED_0.isSubsequence S S1) :
    FRECHET.Lim T S ⊆ FRECHET.Lim T S1 := fun x hx => by
  have hxT : x ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hx).1
  exact (FRECHET.def5 hxT).mpr (th15 hTne hS hsub hxT ((FRECHET.def5 hxT).mp hx))

/-- `FRECHET2:17` — `Cl_Seq(∅) = ∅`. -/
theorem th17 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    Cl_Seq T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx
    have hxT : x ∈ T.carrier := Cl_Seq_isSubset T ∅ x hx
    obtain ⟨S, hS, hSrng, _⟩ := (def1 hxT).mp hx
    exact False.elim (not_mem_empty _ ((seq_rng_sub_iff hTne hS).mp hSrng ∅ NUMBERS.zero_mem_NAT))
  · intro h0; exact False.elim (not_mem_empty x h0)

/-- `FRECHET2:18` — `A ⊆ Cl_Seq(A)`. -/
theorem th18 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    A ⊆ Cl_Seq T A := fun x hxA => by
  have hxT : x ∈ T.carrier := hA x hxA
  let S := FUNCOP_1.mapsTo NUMBERS.NAT x
  have hS : FRECHET.isSequenceOf S T.toOneSorted := FUNCOP_1.th45 NUMBERS.NAT T.carrier x hxT
  refine (def1 hxT).mpr ⟨S, hS, (seq_rng_sub_iff hTne hS).mpr (fun n hn => ?_),
    (FRECHET.def5 hxT).mpr (fun U _ _ hxU => ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩)⟩
  · rw [FUNCOP_1.th7 hn]; exact hxA
  · rw [FUNCOP_1.th7 hm]; exact hxU

/-- `FRECHET2:19` — `Cl_Seq(A) ∪ Cl_Seq(B) = Cl_Seq(A ∪ B)`. -/
theorem th19 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) :
    Cl_Seq T A ∪ Cl_Seq T B = Cl_Seq T (A ∪ B) := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def3]
  constructor
  · rintro (hxA | hxB)
    · have hxT : x ∈ T.carrier := Cl_Seq_isSubset T A x hxA
      obtain ⟨S, hS, hSrng, hxLim⟩ := (def1 hxT).mp hxA
      exact (def1 hxT).mpr ⟨S, hS, fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hSrng y hy)), hxLim⟩
    · have hxT : x ∈ T.carrier := Cl_Seq_isSubset T B x hxB
      obtain ⟨S, hS, hSrng, hxLim⟩ := (def1 hxT).mp hxB
      exact (def1 hxT).mpr ⟨S, hS, fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inr (hSrng y hy)), hxLim⟩
  · intro hxAB
    have hxT : x ∈ T.carrier := Cl_Seq_isSubset T (A ∪ B) x hxAB
    obtain ⟨S, hS, hSrng, hxLim⟩ := (def1 hxT).mp hxAB
    obtain ⟨S1, hsub, hS1seq, hS1rng⟩ := th4 hTne hS hA hB hSrng
    have hxLim1 : x ∈ FRECHET.Lim T S1 := th16 hTne hS hsub x hxLim
    rcases hS1rng with hS1A | hS1B
    · exact Or.inl ((def1 hxT).mpr ⟨S1, hS1seq, hS1A, hxLim1⟩)
    · exact Or.inr ((def1 hxT).mpr ⟨S1, hS1seq, hS1B, hxLim1⟩)

/-- `FRECHET2:20` — `T` is Fréchet iff `Cl(A) = Cl_Seq(A)` for every subset `A` of `T`. -/
theorem th20 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    FRECHET.isFrechet T ↔ ∀ A, A ⊆ T.carrier → PRE_TOPC.Cl T A = Cl_Seq T A := by
  constructor
  · intro hfr A hA
    apply XBOOLE_0.def10.mpr
    refine ⟨fun x hx => ?_, th14 hTne hA⟩
    have hxT : x ∈ T.carrier := PRE_TOPC.Cl_isSubset T A x hx
    exact (def1 hxT).mpr (hfr A hA x hxT hx)
  · intro heq A hA x hxT hxCl
    rw [heq A hA] at hxCl
    exact (def1 hxT).mp hxCl

/-- `FRECHET2:21` — in a Fréchet `TopSpace`, `Cl_Seq` satisfies the four Kuratowski axioms. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hfr : FRECHET.isFrechet T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) :
    Cl_Seq T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
    A ⊆ Cl_Seq T A ∧
    Cl_Seq T (A ∪ B) = Cl_Seq T A ∪ Cl_Seq T B ∧
    Cl_Seq T (Cl_Seq T A) = Cl_Seq T A := by
  have hEq : ∀ X, X ⊆ T.carrier → PRE_TOPC.Cl T X = Cl_Seq T X := (th20 hTne).mp hfr
  refine ⟨th17 hTne, th18 hTne hA, (th19 hTne hA hB).symm, ?_⟩
  rw [← hEq A hA, ← hEq (PRE_TOPC.Cl T A) (PRE_TOPC.Cl_isSubset T A), PRE_TOPC.Cl_idempotent]

/-- `FRECHET2:22` — in a sequential `TopSpace`, if `Cl_Seq` is idempotent then `T` is Fréchet. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hseq : FRECHET.isSequential T)
    (hidem : ∀ A, A ⊆ T.carrier → Cl_Seq T (Cl_Seq T A) = Cl_Seq T A) :
    FRECHET.isFrechet T := by
  refine (th20 hTne).mpr (fun A hA => ?_)
  have hClSeq_cl : PRE_TOPC.isClosed T (Cl_Seq T A) := by
    refine (hseq (Cl_Seq T A) (Cl_Seq_isSubset T A)).mpr (fun S hS _ hSrng x hxLim => ?_)
    have hxT : x ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hxLim).1
    have hx2 : x ∈ Cl_Seq T (Cl_Seq T A) := (def1 hxT).mpr ⟨S, hS, hSrng, hxLim⟩
    rwa [hidem A hA] at hx2
  apply XBOOLE_0.def10.mpr
  refine ⟨fun x hx => ?_, th14 hTne hA⟩
  have hxT : x ∈ T.carrier := PRE_TOPC.Cl_isSubset T A x hx
  exact (PRE_TOPC.th15 hA hxT).mp hx (Cl_Seq T A) (Cl_Seq_isSubset T A) hClSeq_cl (th18 hTne hA)

/-- `FRECHET2:23` — in a sequential `TopSpace`, `T` is Fréchet iff `Cl_Seq` satisfies the
four Kuratowski closure axioms. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hseq : FRECHET.isSequential T) :
    FRECHET.isFrechet T ↔
      ∀ A B, A ⊆ T.carrier → B ⊆ T.carrier →
        Cl_Seq T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
        A ⊆ Cl_Seq T A ∧
        Cl_Seq T (A ∪ B) = Cl_Seq T A ∪ Cl_Seq T B ∧
        Cl_Seq T (Cl_Seq T A) = Cl_Seq T A := by
  constructor
  · exact fun hfr A B hA hB => th21 hT hTne hfr hA hB
  · intro hk
    exact th22 hT hTne hseq (fun A hA => (hk A A hA hA).2.2.2)

/-! ## The Limit (`Def2`, `Th24`–`Th30`) -/

open Classical in
/-- `FRECHET2:def 2` — unique limit `lim S` when `∃ x ∈ T, Lim S = {x}`. -/
noncomputable def lim (T : PRE_TOPC.TopStruct.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ x, x ∈ T.carrier ∧ FRECHET.Lim T S = TARSKI.singleton x then
    Classical.choose h
  else
    (∅ : TarskiSet.{u})

theorem def2 {T : PRE_TOPC.TopStruct.{u}} {S : TarskiSet.{u}}
    (huniq : ∃ x, x ∈ T.carrier ∧ FRECHET.Lim T S = TARSKI.singleton x) :
    lim T S ∈ T.carrier ∧ FRECHET.isConvergentTo T S (lim T S) := by
  classical
  have hspec := Classical.choose_spec huniq
  have hlim_eq : lim T S = Classical.choose huniq := by unfold lim; rw [dite_eq_left huniq]
  rw [hlim_eq]
  have hmem : Classical.choose huniq ∈ TARSKI.singleton (Classical.choose huniq) :=
    (TARSKI.def1 _ _).mpr rfl
  have hmemLim : Classical.choose huniq ∈ FRECHET.Lim T S :=
    Eq.mpr (congrArg (fun A => Classical.choose huniq ∈ A) hspec.2) hmem
  exact ⟨hspec.1, (FRECHET.def5 hspec.1).mp hmemLim⟩

theorem def2_uniq {T : PRE_TOPC.TopStruct.{u}} {S y : TarskiSet.{u}}
    (huniq : ∃ x, x ∈ T.carrier ∧ FRECHET.Lim T S = TARSKI.singleton x)
    (hy : y ∈ T.carrier) (hconv : FRECHET.isConvergentTo T S y) :
    y = lim T S := by
  classical
  have hspec := Classical.choose_spec huniq
  have hlim_eq : lim T S = Classical.choose huniq := by unfold lim; rw [dite_eq_left huniq]
  rw [hlim_eq]
  have hyLim : y ∈ FRECHET.Lim T S := (FRECHET.def5 hy).mpr hconv
  rw [hspec.2] at hyLim
  exact (TARSKI.def1 _ _).mp hyLim

/-- `FRECHET2:24` — in a `T_2` space, if `S` is convergent then `∃ x, Lim S = {x}`. -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T)
    {S : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hconv : FRECHET.isConvergent T S) :
    ∃ x, x ∈ T.carrier ∧ FRECHET.Lim T S = TARSKI.singleton x := by
  obtain ⟨x, hxT, hxconv⟩ := hconv
  refine ⟨x, hxT, TARSKI.th1 (fun y => ?_)⟩
  rw [TARSKI.def1]
  constructor
  · intro hyLim
    have hyT : y ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hyLim).1
    exact th6 hT hTne hT2 hS hyT hxT hyLim ((FRECHET.def5 hxT).mpr hxconv)
  · rintro rfl
    exact (FRECHET.def5 hxT).mpr hxconv

/-- `FRECHET2:25` — in a `T_2` space, `S is_convergent_to x ↔ S is convergent ∧ x = lim S`. -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T)
    {S x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted) (hx : x ∈ T.carrier) :
    FRECHET.isConvergentTo T S x ↔ FRECHET.isConvergent T S ∧ x = lim T S := by
  constructor
  · intro hconvx
    have hc : FRECHET.isConvergent T S := ⟨x, hx, hconvx⟩
    exact ⟨hc, def2_uniq (th24 hT hTne hT2 hS hc) hx hconvx⟩
  · rintro ⟨hc, rfl⟩
    exact (def2 (th24 hT hTne hT2 hS hc)).2

/-- `FRECHET2:26` — every sequence of a `MetrStruct M` is a sequence of `TopSpaceMetr(M)`. -/
theorem th26 {M : METRIC_1.MetrStruct.{u}} {S : TarskiSet.{u}}
    (hS : FRECHET.isSequenceOf S M.toOneSorted) :
    FRECHET.isSequenceOf S (PCOMPS_1.TopSpaceMetr M).toOneSorted :=
  hS

/-- `FRECHET2:27` — every sequence of `TopSpaceMetr(M)` is a sequence of `M`. -/
theorem th27 {M : METRIC_1.MetrStruct.{u}} (_hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S (PCOMPS_1.TopSpaceMetr M).toOneSorted) :
    FRECHET.isSequenceOf S M.toOneSorted :=
  hS

/-- `FRECHET2:28` — metric convergence coincides with topological convergence in `TopSpaceMetr(M)`. -/
theorem th28 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {S x S' x' : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S M.toOneSorted)
    (hx : x ∈ M.carrier) (_hS' : FRECHET.isSequenceOf S' (PCOMPS_1.TopSpaceMetr M).toOneSorted)
    (_hx' : x' ∈ (PCOMPS_1.TopSpaceMetr M).carrier) (hSeq : S = S') (hxeq : x = x') :
    METRIC_6.isConvergentInMetrSpaceTo M S x ↔
      FRECHET.isConvergentTo (PCOMPS_1.TopSpaceMetr M) S' x' := by
  subst hSeq; subst hxeq
  constructor
  · intro hmconv U _hU hUop hxU
    have hUfam : U ∈ PCOMPS_1.Family_open_set M := hUop
    obtain ⟨r, hr, hrpos, hball_sub⟩ := ((AXIOMS.sep_iff _ _ _).mp hUfam).2 x hxU
    obtain ⟨n0, hn0nat, hdist⟩ := hmconv r hr hrpos
    refine ⟨n0, (ORDINAL1.def12 n0).mp hn0nat, fun m hm hnm => ?_⟩
    have hSm : FUNCT_1.apply S m ∈ M.carrier := FUNCT_2.th5 hS hMne hm
    have hxe : SUBSET_1.isElement x M.carrier := Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩
    have hSme : SUBSET_1.isElement (FUNCT_1.apply S m) M.carrier := Or.inr ⟨fun h0 => h0 ⟨_, hSm⟩, hSm⟩
    have hd : METRIC_1.dist M (FUNCT_1.apply S m) x <ᵉ r := hdist m (nat_isNat hm) hnm
    have hsym : METRIC_1.dist M x (FUNCT_1.apply S m) = METRIC_1.dist M (FUNCT_1.apply S m) x :=
      hM.2.2.1 x (FUNCT_1.apply S m) hxe hSme
    have hmem_ball : FUNCT_1.apply S m ∈ METRIC_1.Ball M x r :=
      (METRIC_1.th11 (M := M) (p := x) (x := FUNCT_1.apply S m) (r := r) hxe hSme).mpr ⟨hMne, hsym ▸ hd⟩
    exact hball_sub _ hmem_ball
  · intro htconv r hr hrpos
    have hxe : SUBSET_1.isElement x M.carrier := Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩
    have hball_open : PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr M) (METRIC_1.Ball M x r) :=
      PCOMPS_1.th29 hM.2.2.2 hxe hr
    have hball_sub : METRIC_1.Ball M x r ⊆ (PCOMPS_1.TopSpaceMetr M).carrier :=
      (ZFMISC_1.def1 M.carrier _).mp (((AXIOMS.sep_iff _ _ _).mp hball_open).1)
    have hdistxx : METRIC_1.dist M x x = (∅ : TarskiSet.{u}) := hM.1 x hxe
    have hxball : x ∈ METRIC_1.Ball M x r :=
      (METRIC_1.th11 (M := M) (p := x) (x := x) (r := r) hxe hxe).mpr ⟨hMne, hdistxx.symm ▸ hrpos⟩
    obtain ⟨n0, hn0, hconv⟩ := htconv (METRIC_1.Ball M x r) hball_sub hball_open hxball
    refine ⟨n0, nat_isNat hn0, fun m hm hnm => ?_⟩
    have hmN : m ∈ NUMBERS.NAT := (ORDINAL1.def12 m).mp hm
    have hSm : FUNCT_1.apply S m ∈ M.carrier := FUNCT_2.th5 hS hMne hmN
    have hSme : SUBSET_1.isElement (FUNCT_1.apply S m) M.carrier := Or.inr ⟨fun h0 => h0 ⟨_, hSm⟩, hSm⟩
    have hd : METRIC_1.dist M x (FUNCT_1.apply S m) <ᵉ r :=
      ((METRIC_1.th11 (M := M) (p := x) (x := FUNCT_1.apply S m) (r := r) hxe hSme).mp (hconv m hmN hnm)).2
    have hsym : METRIC_1.dist M (FUNCT_1.apply S m) x = METRIC_1.dist M x (FUNCT_1.apply S m) :=
      hM.2.2.1 (FUNCT_1.apply S m) x hSme hxe
    rwa [hsym]

/-- `FRECHET2:29` — `Sm` is convergent in `M` iff `St` is convergent in `TopSpaceMetr(M)`. -/
theorem th29 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {Sm St : TarskiSet.{u}} (hSm : FRECHET.isSequenceOf Sm M.toOneSorted)
    (hSt : FRECHET.isSequenceOf St (PCOMPS_1.TopSpaceMetr M).toOneSorted) (heq : Sm = St) :
    TBSP_1.isConvergent M Sm ↔ FRECHET.isConvergent (PCOMPS_1.TopSpaceMetr M) St := by
  subst heq
  constructor
  · rintro ⟨x, hx, hmconv⟩
    exact ⟨x, hx, (th28 hM hMne hSm hx hSt hx rfl rfl).mp hmconv⟩
  · rintro ⟨x, hx, htconv⟩
    exact ⟨x, hx, (th28 hM hMne hSm hx hSt hx rfl rfl).mpr htconv⟩

/-- `FRECHET2:30` — for a convergent sequence in a metric space, metric `lim` equals topological `lim`. -/
theorem th30 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {Sm St : TarskiSet.{u}} (hSm : FRECHET.isSequenceOf Sm M.toOneSorted)
    (hSt : FRECHET.isSequenceOf St (PCOMPS_1.TopSpaceMetr M).toOneSorted)
    (heq : Sm = St) (hconv : TBSP_1.isConvergent M Sm) :
    TBSP_1.lim M Sm = lim (PCOMPS_1.TopSpaceMetr M) St := by
  subst heq
  have hspec := TBSP_1.lim_spec hconv
  have hT := PCOMPS_1.th33 M
  have hT2 := PCOMPS_1.th34 hMne hM
  have htconv : FRECHET.isConvergentTo (PCOMPS_1.TopSpaceMetr M) Sm (TBSP_1.lim M Sm) :=
    (th28 hM hMne hSm hspec.1 hSt hspec.1 rfl rfl).mp hspec.2
  exact ((th25 hT hMne hT2 hSt hspec.1).mp htconv).2

/-! ## Cluster Points, Permutations, and Subsequences (`Def3`, `Th31`–`Th45`, `PermSeq`, `PermSeq2`) -/

/-- `FRECHET2:def 3` — `x is_a_cluster_point_of S`. -/
def isClusterPointOf (T : PRE_TOPC.TopStruct.{u}) (x S : TarskiSet.{u}) : Prop :=
  ∀ O, O ⊆ T.carrier → PRE_TOPC.isOpen T O → x ∈ O →
    ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ FUNCT_1.apply S m ∈ O

/-- `FRECHET2:31` — if some subsequence of `S` converges to `x`, then `x` is a cluster point of `S`. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted) (_hx : x ∈ T.carrier)
    (hex : ∃ S1, VALUED_0.isSubsequence S S1 ∧ FRECHET.isConvergentTo T S1 x) :
    isClusterPointOf T x S := by
  obtain ⟨S1, ⟨_, N, hNseq, hNinc, rfl⟩, hconv⟩ := hex
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  intro O hO hOop hxO n hn
  obtain ⟨n0, hn0, hOconv⟩ := hconv O hO hOop hxO
  obtain ⟨k, hk, hnk, hn0k⟩ := nat_max_exists n n0 hn hn0
  have hmem : FUNCT_1.apply (RELAT_1.comp N S) k ∈ O := hOconv k hk hn0k
  rw [comp_seq_apply hS hNseq hk] at hmem
  have hNk : FUNCT_1.apply N k ∈ NUMBERS.NAT := FUNCT_2.th5 hNseq hNATne hk
  exact ⟨FUNCT_1.apply N k, hNk,
    XXREAL_0.th2 (nat_isExtReal hn) (nat_isExtReal hk) (nat_isExtReal hNk) hnk (increasing_le_apply hNseq hNinc hk),
    hmem⟩

/-- `FRECHET2:32` — if `S` converges to `x`, then `x` is a cluster point of `S`. -/
theorem th32 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted) (hx : x ∈ T.carrier)
    (hconv : FRECHET.isConvergentTo T S x) :
    isClusterPointOf T x S := by
  obtain ⟨hid_seq, hid_inc⟩ := th2 (RS := RELAT_1.id NUMBERS.NAT) rfl
  have hid_comp : RELAT_1.comp (RELAT_1.id NUMBERS.NAT) S = S := by
    have hdomS : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hTne
    rw [← hdomS]; exact RELAT_1.th51 hS.1.1.1 (fun _ hx => hx)
  have hsub : VALUED_0.isSubsequence S S :=
    ⟨⟨hS.1.1, FUNCT_2.functionOf_dom_eq hS hTne⟩, RELAT_1.id NUMBERS.NAT, hid_seq, hid_inc, hid_comp.symm⟩
  exact th31 hTne hS hx ⟨S, hsub, hconv⟩

/-- `FRECHET2:33` — if `Y = {y ∈ T | x ∈ Cl({y})}` and `rng S ⊆ Y`, then `S` converges to `x`. -/
theorem th33 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x Y : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted) (hx : x ∈ T.carrier)
    (_hYsub : Y ⊆ T.carrier)
    (hY : Y = AXIOMS.sep T.carrier (fun y => x ∈ PRE_TOPC.Cl T (TARSKI.singleton y)))
    (hSrng : RELAT_1.rng S ⊆ Y) :
    FRECHET.isConvergentTo T S x := by
  intro U hU hUop hxU
  refine ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
  have hSmY : FUNCT_1.apply S m ∈ Y := (seq_rng_sub_iff hTne hS).mp hSrng m hm
  rw [hY] at hSmY
  have hxCl : x ∈ PRE_TOPC.Cl T (TARSKI.singleton (FUNCT_1.apply S m)) :=
    ((AXIOMS.sep_iff _ _ _).mp hSmY).2
  have hmeets := ((PRE_TOPC.th24 (T := T) (A := TARSKI.singleton (FUNCT_1.apply S m))
    (mem_to_isPoint hx)).mp hxCl).2 U hU hUop hxU
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hmeets
  have ⟨hz1, hzU⟩ := (XBOOLE_0.def4 _ _ _).mp hz
  exact ((TARSKI.def1 _ _).mp hz1) ▸ hzU

/-- `FRECHET2:34` — if `S` is constant with value `y` and converges to `x`, then `x ∈ Cl({y})`. -/
theorem th34 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x y : TarskiSet.{u}} (_hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hx : x ∈ T.carrier) (_hy : y ∈ T.carrier)
    (hconst : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = y ∧ FRECHET.isConvergentTo T S x) :
    x ∈ PRE_TOPC.Cl T (TARSKI.singleton y) := by
  have hconv : FRECHET.isConvergentTo T S x := (hconst ∅ NUMBERS.zero_mem_NAT).2
  refine (PRE_TOPC.th24 (T := T) (A := TARSKI.singleton y) (mem_to_isPoint hx)).mpr ⟨hTne, fun G hG hGop hxG => ?_⟩
  obtain ⟨n0, hn0, hGconv⟩ := hconv G hG hGop hxG
  have hSnG : FUNCT_1.apply S n0 ∈ G := hGconv n0 hn0 (XXREAL_0.le_refl (nat_isExtReal hn0))
  rw [(hconst n0 hn0).1] at hSnG
  exact mem_ne ((XBOOLE_0.def4 _ _ _).mpr ⟨(TARSKI.def1 y y).mpr rfl, hSnG⟩)

private noncomputable def maxBoundList (S : TarskiSet.{u})
    (hev : ∀ y, y ∈ RELAT_1.rng S → ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ≠ y)
    (hSfn : FUNCT_1.isFunction S) (hSdom : RELAT_1.dom S = NUMBERS.NAT)
    (base : { b : TarskiSet.{u} // b ∈ NUMBERS.NAT }) :
    List { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT } → { b : TarskiSet.{u} // b ∈ NUMBERS.NAT }
  | [] => base
  | x :: xs =>
    let rest := maxBoundList S hev hSfn hSdom base xs
    have hmem : FUNCT_1.apply S x.1 ∈ RELAT_1.rng S :=
      (FUNCT_1.def3 hSfn.2).mpr ⟨x.1, hSdom.symm ▸ x.2, rfl⟩
    let nx := (hev _ hmem).choose
    let hnx := (hev _ hmem).choose_spec.1
    let hm := nat_max_exists rest.1 nx rest.2 hnx
    ⟨hm.choose, hm.choose_spec.1⟩

private theorem maxBoundList_ge (S : TarskiSet.{u})
    (hev : ∀ y, y ∈ RELAT_1.rng S → ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ≠ y)
    (hSfn : FUNCT_1.isFunction S) (hSdom : RELAT_1.dom S = NUMBERS.NAT)
    (base : { b : TarskiSet.{u} // b ∈ NUMBERS.NAT })
    (xs : List { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT }) :
    base.1 ≤ᵉ (maxBoundList S hev hSfn hSdom base xs).1 ∧
    ∀ x, x ∈ xs → FUNCT_1.apply S (maxBoundList S hev hSfn hSdom base xs).1 ≠ FUNCT_1.apply S x.1 := by
  have hge_all : base.1 ≤ᵉ (maxBoundList S hev hSfn hSdom base xs).1 ∧
      ∀ x, x ∈ xs →
        (hev (FUNCT_1.apply S x.1) ((FUNCT_1.def3 hSfn.2).mpr ⟨x.1, hSdom.symm ▸ x.2, rfl⟩)).choose ≤ᵉ
          (maxBoundList S hev hSfn hSdom base xs).1 := by
    induction xs with
    | nil =>
      exact ⟨XXREAL_0.le_refl (nat_isExtReal base.2), fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons y ys ih =>
      dsimp only [maxBoundList]
      have hmem_y : FUNCT_1.apply S y.1 ∈ RELAT_1.rng S :=
        (FUNCT_1.def3 hSfn.2).mpr ⟨y.1, hSdom.symm ▸ y.2, rfl⟩
      have hspec := (nat_max_exists (maxBoundList S hev hSfn hSdom base ys).1
        (hev _ hmem_y).choose (maxBoundList S hev hSfn hSdom base ys).2 (hev _ hmem_y).choose_spec.1).choose_spec
      refine ⟨XXREAL_0.th2 (nat_isExtReal base.2)
        (nat_isExtReal (maxBoundList S hev hSfn hSdom base ys).2)
        (nat_isExtReal hspec.1) ih.1 hspec.2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxy
      · exact hspec.2.2
      · exact XXREAL_0.th2
          (nat_isExtReal (hev _ ((FUNCT_1.def3 hSfn.2).mpr ⟨x.1, hSdom.symm ▸ x.2, rfl⟩)).choose_spec.1)
          (nat_isExtReal (maxBoundList S hev hSfn hSdom base ys).2)
          (nat_isExtReal hspec.1) (ih.2 x hxy) hspec.2.1
  refine ⟨hge_all.1, fun x hx => ?_⟩
  have hmem_x : FUNCT_1.apply S x.1 ∈ RELAT_1.rng S :=
    (FUNCT_1.def3 hSfn.2).mpr ⟨x.1, hSdom.symm ▸ x.2, rfl⟩
  exact (hev _ hmem_x).choose_spec.2 _ (maxBoundList S hev hSfn hSdom base xs).2 (hge_all.2 x hx)

private noncomputable def chooseDistinctPrefix (S : TarskiSet.{u})
    (hev : ∀ y, y ∈ RELAT_1.rng S → ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ≠ y)
    (hSfn : FUNCT_1.isFunction S) (hSdom : RELAT_1.dom S = NUMBERS.NAT) :
    Nat → { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT } × List { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT }
  | 0 =>
    let x0 : { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT } := ⟨(∅ : TarskiSet.{u}), NUMBERS.zero_mem_NAT⟩
    (x0, [x0])
  | k + 1 =>
    let prev := chooseDistinctPrefix S hev hSfn hSdom k
    let base : { b : TarskiSet.{u} // b ∈ NUMBERS.NAT } :=
      ⟨prev.1.1 +ᶜ FUNCT_3.one, add_mem_NAT prev.1.2 one_mem_NAT⟩
    let next := maxBoundList S hev hSfn hSdom base prev.2
    (next, next :: prev.2)

/-- `FRECHET2:35` — if `Y = {y | x ∈ Cl({y})}`, `rng S` misses `Y`, and `S` converges to `x`,
then `S` has a one-to-one subsequence. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x Y S : TarskiSet.{u}} (hx : x ∈ T.carrier) (_hYsub : Y ⊆ T.carrier)
    (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hY : Y = AXIOMS.sep T.carrier (fun y => x ∈ PRE_TOPC.Cl T (TARSKI.singleton y)))
    (hmiss : XBOOLE_0.misses (RELAT_1.rng S) Y)
    (hconv : FRECHET.isConvergentTo T S x) :
    ∃ S1, VALUED_0.isSubsequence S S1 ∧ FRECHET.isSequenceOf S1 T.toOneSorted ∧
      FUNCT_1.isOneToOne S1 := by
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hTne
  have hev : ∀ y, y ∈ RELAT_1.rng S →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ≠ y := by
    intro y hy
    have hyT : y ∈ T.carrier := by
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hS.1.1.2).mp hy
      exact FUNCT_2.th5 hS hTne (hSdom ▸ hk)
    have hynotY : y ∉ Y := fun hyY =>
      not_mem_empty y (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hy, hyY⟩)
    have hxnotCl : x ∉ PRE_TOPC.Cl T (TARSKI.singleton y) := fun hxCl =>
      hynotY (hY ▸ (AXIOMS.sep_iff _ _ _).mpr ⟨hyT, hxCl⟩)
    have hexG : ∃ G, G ⊆ T.carrier ∧ PRE_TOPC.isOpen T G ∧ x ∈ G ∧ y ∉ G := by
      apply Classical.byContradiction; intro hno
      apply hxnotCl
      refine (PRE_TOPC.th24 (T := T) (A := TARSKI.singleton y) (mem_to_isPoint hx)).mpr ⟨hTne, fun G hG hGop hxG => ?_⟩
      have hyG : y ∈ G := Classical.byContradiction fun hny => hno ⟨G, hG, hGop, hxG, hny⟩
      exact mem_ne ((XBOOLE_0.def4 _ _ _).mpr ⟨(TARSKI.def1 y y).mpr rfl, hyG⟩)
    obtain ⟨G, hG, hGop, hxG, hyG⟩ := hexG
    obtain ⟨n0, hn0, hGconv⟩ := hconv G hG hGop hxG
    exact ⟨n0, hn0, fun m hm hnm heq => hyG (heq ▸ hGconv m hm hnm)⟩
  let pref := chooseDistinctPrefix S hev hS.1.1 hSdom
  let fNat : Nat → { idx : TarskiSet.{u} // idx ∈ NUMBERS.NAT } := fun k => (pref k).1
  have hf_in_pref : ∀ j k : Nat, j ≤ k → fNat j ∈ (pref k).2 := by
    intro j k hjk
    induction k with
    | zero =>
      cases Nat.le_zero.mp hjk
      exact List.mem_cons_self
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih (Nat.le_of_lt_succ hlt))
      · exact List.mem_cons_self
  have hstep : ∀ k : Nat,
      (fNat k).1 <ᵉ (fNat (k + 1)).1 ∧
      ∀ j : Nat, j ≤ k → FUNCT_1.apply S (fNat (k + 1)).1 ≠ FUNCT_1.apply S (fNat j).1 := fun k => by
    have hmb := maxBoundList_ge S hev hS.1.1 hSdom
      ⟨(fNat k).1 +ᶜ FUNCT_3.one, add_mem_NAT (fNat k).2 one_mem_NAT⟩ (pref k).2
    refine ⟨ext_lt_of_lt_of_le (nat_isExtReal (fNat k).2)
      (nat_isExtReal (add_mem_NAT (fNat k).2 one_mem_NAT))
      (nat_isExtReal (fNat (k + 1)).2) (lt_succ_nat (fNat k).2) hmb.1,
      fun j hjk => hmb.2 (fNat j) (hf_in_pref j k hjk)⟩
  have hf_strictMono : ∀ a b : Nat, a < b → (fNat a).1 <ᵉ (fNat b).1 := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact ext_lt_trans (nat_isExtReal (fNat a).2) (nat_isExtReal (fNat b).2)
          (nat_isExtReal (fNat (b + 1)).2) (ih hlt) (hstep b).1
      · exact (hstep a).1
  obtain ⟨N, hNfn, hNapp⟩ := exists_seq_from_nat NUMBERS.NAT (fun k => (fNat k).1) (fun k => (fNat k).2)
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hNdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hNfn hNATne
  have hNinc : VALUED_0.isIncreasing N := by
    intro e1 e2 _ _ he1 he2 hlt
    obtain ⟨a, rfl⟩ := ofNat_surj (hNdom ▸ he1)
    obtain ⟨b, rfl⟩ := ofNat_surj (hNdom ▸ he2)
    have hab : a < b := by
      have h := (lt_iff_toNat_lt (ofNat_mem a) (ofNat_mem b)).mp hlt
      rwa [toNat_ofNat, toNat_ofNat] at h
    rw [hNapp a, hNapp b]
    exact hf_strictMono a b hab
  obtain ⟨hsub, hS1seq⟩ := isSubsequence_of_comp hTne hS hNfn hNinc
  have hS1dom : RELAT_1.dom (RELAT_1.comp N S) = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS1seq hTne
  refine ⟨RELAT_1.comp N S, hsub, hS1seq, fun x1 x2 hx1 hx2 heq => ?_⟩
  obtain ⟨a, rfl⟩ := ofNat_surj (hS1dom ▸ hx1)
  obtain ⟨b, rfl⟩ := ofNat_surj (hS1dom ▸ hx2)
  rw [comp_seq_apply hS hNfn (ofNat_mem a), comp_seq_apply hS hNfn (ofNat_mem b), hNapp a, hNapp b] at heq
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · cases b with
    | zero => exact False.elim (Nat.not_lt_zero a hlt)
    | succ b => exact False.elim ((hstep b).2 a (Nat.le_of_lt_succ hlt) heq.symm)
  · rfl
  · cases a with
    | zero => exact False.elim (Nat.not_lt_zero b hgt)
    | succ a => exact False.elim ((hstep a).2 b (Nat.le_of_lt_succ hgt) heq)

private theorem exists_gt_of_nat_inj (idx : Nat → Nat) (hinj : ∀ a b, idx a = idx b → a = b) (n : Nat) :
    ∃ m : Nat, n ≤ m ∧ ∃ k : Nat, idx k = m := by
  -- Pigeonhole on {0, ..., n}: not all idx(0)..idx(n) can be < n
  have hpig : ∀ (N : Nat) (f : Nat → Nat), (∀ a b, a ≤ N → b ≤ N → f a = f b → a = b) →
      ∃ j : Nat, j ≤ N ∧ N ≤ f j := by
    intro N; induction N with
    | zero => intro f _; exact ⟨0, Nat.le_refl 0, Nat.zero_le _⟩
    | succ N ih =>
      intro f hfinj
      by_cases hlast : N + 1 ≤ f (N + 1)
      · exact ⟨N + 1, Nat.le_refl _, hlast⟩
      · have hlt_last : f (N + 1) ≤ N := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlast)
        -- If some j ≤ N has f j ≥ N + 1, done; else swap value f(N+1) with N
        by_cases hex : ∃ j, j ≤ N ∧ N + 1 ≤ f j
        · obtain ⟨j, hj, hfj⟩ := hex; exact ⟨j, Nat.le_succ_of_le hj, hfj⟩
        · exfalso
          -- Define g on 0..N by replacing value N with f(N+1)
          let g : Nat → Nat := fun j => if f j = N then f (N + 1) else f j
          have hginj : ∀ a b, a ≤ N → b ≤ N → g a = g b → a = b := by
            intro a b ha hb hgab
            dsimp only [g] at hgab
            by_cases hfa : f a = N <;> by_cases hfb : f b = N
            · exact hfinj a b (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) (hfa.trans hfb.symm)
            · rw [ite_eq_left hfa, ite_eq_right hfb] at hgab
              have hbeq : b = N + 1 := hfinj b (N + 1) (Nat.le_succ_of_le hb) (Nat.le_refl _) hgab.symm
              rw [hbeq] at hb; exact False.elim (Nat.not_succ_le_self N hb)
            · rw [ite_eq_right hfa, ite_eq_left hfb] at hgab
              have haeq : a = N + 1 := hfinj a (N + 1) (Nat.le_succ_of_le ha) (Nat.le_refl _) hgab
              rw [haeq] at ha; exact False.elim (Nat.not_succ_le_self N ha)
            · rw [ite_eq_right hfa, ite_eq_right hfb] at hgab
              exact hfinj a b (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) hgab
          obtain ⟨j, hj, hgj⟩ := ih g hginj
          dsimp only [g] at hgj
          by_cases hfjN : f j = N
          · rw [ite_eq_left hfjN] at hgj
            have hfNp1_eq_N : f (N + 1) = N := Nat.le_antisymm hlt_last hgj
            have hjeq : j = N + 1 := hfinj j (N + 1) (Nat.le_succ_of_le hj) (Nat.le_refl _) (hfjN.trans hfNp1_eq_N.symm)
            rw [hjeq] at hj; exact Nat.not_succ_le_self N hj
          · rw [ite_eq_right hfjN] at hgj
            have hlt : f j < N + 1 := Nat.lt_of_not_ge (fun hge => hex ⟨j, hj, hge⟩)
            have : f j = N := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hgj
            exact hfjN this
  obtain ⟨j, _, hj⟩ := hpig n idx (fun a b _ _ h => hinj a b h)
  exact ⟨idx j, hj, j, rfl⟩

private theorem nat_exists_min (P : Nat → Prop) : (∃ n : Nat, P n) → ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬ P k := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hex : ∃ k : Nat, k < n ∧ P k
    · obtain ⟨k, hkn, hPk⟩ := hex
      exact ih k hkn hPk
    · exact ⟨n, hn, fun k hkn hPk => hex ⟨k, hkn, hPk⟩⟩

private noncomputable def natMin (P : Nat → Prop) (h : ∃ n : Nat, P n) : Nat :=
  (nat_exists_min P h).choose

private theorem natMin_spec {P : Nat → Prop} (h : ∃ n : Nat, P n) : P (natMin P h) :=
  (nat_exists_min P h).choose_spec.1

private theorem natMin_min {P : Nat → Prop} (h : ∃ n : Nat, P n) {k : Nat} (hk : k < natMin P h) : ¬ P k :=
  (nat_exists_min P h).choose_spec.2 k hk

private noncomputable def enumImageNat (idx : Nat → Nat) (hinj : ∀ a b, idx a = idx b → a = b) : Nat → Nat
  | 0 => natMin (fun m => 0 ≤ m ∧ ∃ k : Nat, idx k = m) (exists_gt_of_nat_inj idx hinj 0)
  | r + 1 =>
    let prev := enumImageNat idx hinj r
    natMin (fun m => prev + 1 ≤ m ∧ ∃ k : Nat, idx k = m) (exists_gt_of_nat_inj idx hinj (prev + 1))

/-- `FRECHET2:36` — if `rng S2 ⊆ rng S1` and `S2` is one-to-one, there is a permutation `P` of `NAT`
such that `S2 * P` is a subsequence of `S1`. -/
theorem th36 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S1 S2 : TarskiSet.{u}} (hS1 : FRECHET.isSequenceOf S1 T.toOneSorted)
    (hS2 : FRECHET.isSequenceOf S2 T.toOneSorted)
    (hrng : RELAT_1.rng S2 ⊆ RELAT_1.rng S1) (h11 : FUNCT_1.isOneToOne S2) :
    ∃ P, FUNCT_2.isPermutation P NUMBERS.NAT ∧
      VALUED_0.isSubsequence S1 (RELAT_1.comp P S2) := by
  classical
  have hS1dom : RELAT_1.dom S1 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS1 hTne
  have hS2dom : RELAT_1.dom S2 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS2 hTne
  have hexIdx : ∀ k : Nat, ∃ j : Nat, FUNCT_1.apply S1 (ofNat.{u} j) = FUNCT_1.apply S2 (ofNat.{u} k) := by
    intro k
    have hmem : FUNCT_1.apply S2 (ofNat.{u} k) ∈ RELAT_1.rng S1 :=
      hrng _ ((FUNCT_1.def3 hS2.1.1.2).mpr ⟨ofNat.{u} k, hS2dom.symm ▸ ofNat_mem k, rfl⟩)
    obtain ⟨n, hn, hS1n⟩ := (FUNCT_1.def3 hS1.1.1.2).mp hmem
    obtain ⟨j, rfl⟩ := ofNat_surj (hS1dom ▸ hn)
    exact ⟨j, hS1n.symm⟩
  let idx : Nat → Nat := fun k => (hexIdx k).choose
  have hidx_eq : ∀ k : Nat, FUNCT_1.apply S1 (ofNat.{u} (idx k)) = FUNCT_1.apply S2 (ofNat.{u} k) :=
    fun k => (hexIdx k).choose_spec
  have hidx_inj : ∀ a b : Nat, idx a = idx b → a = b := fun a b heq => by
    have hS2eq : FUNCT_1.apply S2 (ofNat.{u} a) = FUNCT_1.apply S2 (ofNat.{u} b) := by
      rw [← hidx_eq a, ← hidx_eq b, heq]
    exact ofNat_inj (h11 (ofNat.{u} a) (ofNat.{u} b) (hS2dom.symm ▸ ofNat_mem a) (hS2dom.symm ▸ ofNat_mem b) hS2eq)
  let e := enumImageNat idx hidx_inj
  have he_in : ∀ r : Nat, ∃ k : Nat, idx k = e r := fun r => by
    cases r with
    | zero => exact (natMin_spec (exists_gt_of_nat_inj idx hidx_inj 0)).2
    | succ r => exact (natMin_spec (exists_gt_of_nat_inj idx hidx_inj (e r + 1))).2
  have he_step : ∀ r : Nat, e r < e (r + 1) := fun r =>
    Nat.lt_of_succ_le (natMin_spec (exists_gt_of_nat_inj idx hidx_inj (e r + 1))).1
  have he_strictMono : ∀ a b : Nat, a < b → e a < e b := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact Nat.lt_trans (ih hlt) (he_step b)
      · exact he_step a
  have he_ge : ∀ r : Nat, r ≤ e r := by
    intro r; induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (he_step r))
  have he_surj : ∀ k : Nat, ∃ r : Nat, e r = idx k := by
    intro k
    -- Take least r such that idx k ≤ e r
    have hexr : ∃ r : Nat, idx k ≤ e r := ⟨idx k, he_ge (idx k)⟩
    let r := natMin (fun r => idx k ≤ e r) hexr
    have hr_ge : idx k ≤ e r := natMin_spec hexr
    refine ⟨r, ?_⟩
    cases hr_eq : r with
    | zero =>
      rw [hr_eq] at hr_ge
      rcases Nat.lt_or_eq_of_le hr_ge with hlt | heq
      · exact False.elim (natMin_min (exists_gt_of_nat_inj idx hidx_inj 0) hlt ⟨Nat.zero_le _, k, rfl⟩)
      · exact heq.symm
    | succ r' =>
      rw [hr_eq] at hr_ge
      have hr'_lt : r' < natMin (fun r => idx k ≤ e r) hexr := by
        change r' < r; rw [hr_eq]; exact Nat.lt_succ_self r'
      have hprev_lt : e r' < idx k := Nat.lt_of_not_ge (natMin_min hexr hr'_lt)
      rcases Nat.lt_or_eq_of_le hr_ge with hlt | heq
      · exact False.elim (natMin_min (exists_gt_of_nat_inj idx hidx_inj (e r' + 1)) hlt ⟨Nat.succ_le_of_lt hprev_lt, k, rfl⟩)
      · exact heq.symm
  let pNat : Nat → Nat := fun r => (he_in r).choose
  have hp_spec : ∀ r : Nat, idx (pNat r) = e r := fun r => (he_in r).choose_spec
  have hp_inj : ∀ a b : Nat, pNat a = pNat b → a = b := fun a b heq => by
    have heeq : e a = e b := by rw [← hp_spec a, ← hp_spec b, heq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact False.elim (Nat.ne_of_lt (he_strictMono a b h) heeq)
    · exact h
    · exact False.elim (Nat.ne_of_gt (he_strictMono b a h) heeq)
  have hp_surj : ∀ k : Nat, ∃ r : Nat, pNat r = k := fun k => by
    obtain ⟨r, hr⟩ := he_surj k
    exact ⟨r, hidx_inj (pNat r) k ((hp_spec r).trans hr)⟩
  obtain ⟨P, hPfn, hPapp⟩ := exists_seq_from_nat NUMBERS.NAT (fun r => ofNat.{u} (pNat r)) (fun r => ofNat_mem (pNat r))
  obtain ⟨N, hNfn, hNapp⟩ := exists_seq_from_nat NUMBERS.NAT (fun r => ofNat.{u} (e r)) (fun r => ofNat_mem (e r))
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hPdom : RELAT_1.dom P = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hPfn hNATne
  have hNdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hNfn hNATne
  have hP11 : FUNCT_1.isOneToOne P := fun x1 x2 hx1 hx2 heq => by
    obtain ⟨a, rfl⟩ := ofNat_surj (hPdom ▸ hx1)
    obtain ⟨b, rfl⟩ := ofNat_surj (hPdom ▸ hx2)
    rw [hPapp a, hPapp b] at heq
    rw [hp_inj a b (ofNat_inj heq)]
  have hPrng : RELAT_1.rng P = NUMBERS.NAT := by
    apply TARSKI.th1; intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hPfn.1.1.2).mp hy
      exact FUNCT_2.th5 hPfn hNATne (hPdom ▸ hx)
    · intro hyN
      obtain ⟨k, rfl⟩ := ofNat_surj hyN
      obtain ⟨r, hr⟩ := hp_surj k
      exact (FUNCT_1.def3 hPfn.1.1.2).mpr ⟨ofNat.{u} r, hPdom.symm ▸ ofNat_mem r, by rw [hPapp r, hr]⟩
  have hNinc : VALUED_0.isIncreasing N := fun e1 e2 _ _ he1 he2 hlt => by
    obtain ⟨a, rfl⟩ := ofNat_surj (hNdom ▸ he1)
    obtain ⟨b, rfl⟩ := ofNat_surj (hNdom ▸ he2)
    have hab : a < b := by
      have h := (lt_iff_toNat_lt (ofNat_mem a) (ofNat_mem b)).mp hlt
      rwa [toNat_ofNat, toNat_ofNat] at h
    rw [hNapp a, hNapp b]
    exact ofNat_strictMono (he_strictMono a b hab)
  have hcomp_eq : RELAT_1.comp P S2 = RELAT_1.comp N S1 := by
    have hPS2 := comp_isFunctionOf hPfn hS2 hNATne hTne
    have hNS1 := comp_isFunctionOf hNfn hS1 hNATne hTne
    refine FUNCT_1.th2 hPS2.1.1 hNS1.1.1
      ((FUNCT_2.functionOf_dom_eq hPS2 hTne).trans (FUNCT_2.functionOf_dom_eq hNS1 hTne).symm)
      (fun x hx => ?_)
    have hxN : x ∈ NUMBERS.NAT := (FUNCT_2.functionOf_dom_eq hPS2 hTne) ▸ hx
    obtain ⟨r, rfl⟩ := ofNat_surj hxN
    rw [comp_seq_apply hS2 hPfn (ofNat_mem r), comp_seq_apply hS1 hNfn (ofNat_mem r), hPapp r, hNapp r]
    rw [← hidx_eq (pNat r), hp_spec r]
  obtain ⟨hsub, _⟩ := isSubsequence_of_comp hTne hS1 hNfn hNinc
  rw [← hcomp_eq] at hsub
  exact ⟨P, ⟨hPfn, hP11, hPrng⟩, hsub⟩

/-- `FRECHET2:sch PermSeq` — if `P(S.m)` holds for all `m ≥ n0` and `p` is a permutation of `NAT`,
then `P((S * p).m)` holds for all sufficiently large `m`. -/
theorem sch_PermSeq {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S p : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T)
    (hp : FUNCT_2.isPermutation p NUMBERS.NAT)
    (P : TarskiSet.{u} → Prop)
    (hev : ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m x, m ∈ NUMBERS.NAT → x ∈ T.carrier →
      n ≤ᵉ m → x = FUNCT_1.apply S m → P x) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      P (FUNCT_1.apply (RELAT_1.comp p S) m) := by
  classical
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hpdom : RELAT_1.dom p = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hp.1 hNATne
  have hpre : ∀ k : Nat, ∃ j : Nat, FUNCT_1.apply p (ofNat.{u} j) = ofNat.{u} k := fun k => by
    have hmem : ofNat.{u} k ∈ RELAT_1.rng p := hp.2.2.symm ▸ ofNat_mem k
    obtain ⟨x, hx, hpx⟩ := (FUNCT_1.def3 hp.1.1.1.2).mp hmem
    obtain ⟨j, rfl⟩ := ofNat_surj (hpdom ▸ hx)
    exact ⟨j, hpx.symm⟩
  obtain ⟨n0, hn0, hPev⟩ := hev
  obtain ⟨K, rfl⟩ := ofNat_surj hn0
  -- Find M : Nat such that ∀ k < K, preimage j of k satisfies j < M
  have hexM : ∀ r : Nat, ∃ M : Nat, ∀ k : Nat, k < r → ∀ j : Nat,
      FUNCT_1.apply p (ofNat.{u} j) = ofNat.{u} k → j < M := by
    intro r; induction r with
    | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ r ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨jr, hjr⟩ := hpre r
      refine ⟨Nat.max M (jr + 1), fun k hk j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact Nat.lt_of_lt_of_le (hM k hlt j hj) (Nat.le_max_left _ _)
      · have hjeq : j = jr := ofNat_inj (hp.2.1 (ofNat.{u} j) (ofNat.{u} jr)
          (hpdom.symm ▸ ofNat_mem j) (hpdom.symm ▸ ofNat_mem jr) (hj.trans hjr.symm))
        rw [hjeq]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self jr) (Nat.le_max_right _ _)
  obtain ⟨M, hM⟩ := hexM K
  refine ⟨ofNat.{u} M, ofNat_mem M, fun m hm hMm => ?_⟩
  rw [comp_seq_apply hS hp.1 hm]
  have hpm : FUNCT_1.apply p m ∈ NUMBERS.NAT := FUNCT_2.th5 hp.1 hNATne hm
  obtain ⟨j, rfl⟩ := ofNat_surj hm
  obtain ⟨k, hk⟩ := ofNat_surj hpm
  have hMj : M ≤ j := by
    have h := (le_iff_toNat_le (ofNat_mem M) (ofNat_mem j)).mp hMm
    rwa [toNat_ofNat, toNat_ofNat] at h
  have hKk : K ≤ k := Nat.le_of_not_lt fun hklt =>
    Nat.not_lt_of_ge hMj (hM k hklt j hk.symm)
  exact hPev (FUNCT_1.apply p (ofNat.{u} j)) (FUNCT_1.apply S (FUNCT_1.apply p (ofNat.{u} j)))
    hpm (FUNCT_2.th5 hS hTne hpm) (hk ▸ ofNat_mono hKk) rfl

/-- `FRECHET2:sch PermSeq2` — `TopStruct` version of `PermSeq`. -/
theorem sch_PermSeq2 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S p : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hp : FUNCT_2.isPermutation p NUMBERS.NAT)
    (P : TarskiSet.{u} → Prop)
    (hev : ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m x, m ∈ NUMBERS.NAT → x ∈ T.carrier →
      n ≤ᵉ m → x = FUNCT_1.apply S m → P x) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      P (FUNCT_1.apply (RELAT_1.comp p S) m) :=
  sch_PermSeq hTne hS hp P hev

/-- `FRECHET2:37` — permuting a convergent sequence preserves its limit. -/
theorem th37 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S P x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted)
    (hP : FUNCT_2.isPermutation P NUMBERS.NAT) (_hx : x ∈ T.carrier)
    (hconv : FRECHET.isConvergentTo T S x) :
    FRECHET.isConvergentTo T (RELAT_1.comp P S) x := by
  intro U hU hUop hxU
  obtain ⟨n0, hn0, hUconv⟩ := hconv U hU hUop hxU
  exact sch_PermSeq2 hTne hS hP (fun y => y ∈ U)
    ⟨n0, hn0, fun m _ hm _ hnm hyeq => hyeq ▸ hUconv m hm hnm⟩

/-- `FRECHET2:38` — for any `n0 ∈ NAT`, there exists an increasing sequence `NS` of `NAT`
with `NS.n = n + n0`. -/
theorem th38 {n0 : TarskiSet.{u}} (hn0 : n0 ∈ NUMBERS.NAT) :
    ∃ NS, NAT_1.isSequence NUMBERS.NAT NS ∧ VALUED_0.isIncreasing NS ∧
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply NS n = n +ᶜ n0 := by
  obtain ⟨NS, hNSfn, hNSapp⟩ := exists_seq_from_nat NUMBERS.NAT
    (fun k => ofNat.{u} k +ᶜ n0) (fun k => add_mem_NAT (ofNat_mem k) hn0)
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
  have hdom : RELAT_1.dom NS = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hNSfn hNATne
  refine ⟨NS, hNSfn, ?_, fun n hn => ?_⟩
  · intro e1 e2 _ _ he1 he2 hlt
    obtain ⟨a, rfl⟩ := ofNat_surj (hdom ▸ he1)
    obtain ⟨b, rfl⟩ := ofNat_surj (hdom ▸ he2)
    rw [hNSapp a, hNSapp b]
    exact ⟨(XREAL_1.th6 (nat_isReal (ofNat_mem a)) (nat_isReal (ofNat_mem b)) (nat_isReal hn0)).mp hlt.1,
      fun heq => hlt.2 (XCMPLX_1.th2 (XREAL_0.real_isComplex (nat_isReal (ofNat_mem a)))
        (XREAL_0.real_isComplex (nat_isReal (ofNat_mem b)))
        (XREAL_0.real_isComplex (nat_isReal hn0)) heq)⟩
  · obtain ⟨k, rfl⟩ := ofNat_surj hn
    exact hNSapp k

/-- `FRECHET2:39` — shifting a sequence preserves cluster points. -/
theorem th39 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x n0 : TarskiSet.{u}} (_hS : FRECHET.isSequenceOf S T.toOneSorted)
    (_hx : x ∈ T.carrier) (hn0 : ORDINAL1.isNatural n0)
    (hcl : isClusterPointOf T x S) :
    isClusterPointOf T x (NAT_1.shift S n0) := by
  have hn0N : n0 ∈ NUMBERS.NAT := (ORDINAL1.def12 n0).mp hn0
  intro O hO hOop hxO n hn
  obtain ⟨m, hm, hnm, hSmO⟩ := hcl O hO hOop hxO (n +ᶜ n0) (add_mem_NAT hn hn0N)
  obtain ⟨kn, rfl⟩ := ofNat_surj hn
  obtain ⟨k0, rfl⟩ := ofNat_surj hn0N
  obtain ⟨km, rfl⟩ := ofNat_surj hm
  have hadd_ofNat : ∀ a b : Nat, ofNat.{u} a +ᶜ ofNat.{u} b = ofNat.{u} (a + b) := by
    intro a b; induction b with
    | zero => exact add_zero_nat (ofNat_mem a)
    | succ b ih =>
      dsimp only [ofNat]
      rw [XCMPLX_1.th1 (XREAL_0.real_isComplex (nat_isReal (ofNat_mem a)))
        (XREAL_0.real_isComplex (nat_isReal (ofNat_mem b)))
        (XREAL_0.real_isComplex (nat_isReal one_mem_NAT)), ih]
      rfl
  rw [hadd_ofNat kn k0] at hnm
  have hle_nat : kn + k0 ≤ km := by
    have h := (le_iff_toNat_le (ofNat_mem (kn + k0)) (ofNat_mem km)).mp hnm
    rwa [toNat_ofNat, toNat_ofNat] at h
  let d := km - k0
  have hd_ge : kn ≤ d := Nat.le_sub_of_add_le hle_nat
  have hd_add : d + k0 = km := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left k0 kn) hle_nat)
  refine ⟨ofNat.{u} d, ofNat_mem d, ofNat_mono hd_ge, ?_⟩
  rw [NAT_1.def3 S (ofNat.{u} k0) (nat_isNat (ofNat_mem d)), hadd_ofNat d k0, hd_add]
  exact hSmO

/-- `FRECHET2:40` — every cluster point of `S` belongs to `Cl(rng S)`. -/
theorem th40 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FRECHET.isSequenceOf S T.toOneSorted) (hx : x ∈ T.carrier)
    (hcl : isClusterPointOf T x S) :
    x ∈ PRE_TOPC.Cl T (RELAT_1.rng S) := by
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hTne
  refine (PRE_TOPC.th24 (T := T) (A := RELAT_1.rng S) (mem_to_isPoint hx)).mpr ⟨hTne, fun G hG hGop hxG => ?_⟩
  obtain ⟨m, hm, _, hSmG⟩ := hcl G hG hGop hxG ∅ NUMBERS.zero_mem_NAT
  have hSm_rng : FUNCT_1.apply S m ∈ RELAT_1.rng S :=
    (FUNCT_1.def3 hS.1.1.2).mpr ⟨m, hSdom.symm ▸ hm, rfl⟩
  exact mem_ne ((XBOOLE_0.def4 _ _ _).mpr ⟨hSm_rng, hSmG⟩)

/-- `FRECHET2:41` — in a Fréchet `TopStruct`, every cluster point of `S` is the limit of a subsequence of `S`. -/
theorem th41 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hfr : FRECHET.isFrechet T) {S x : TarskiSet.{u}}
    (hS : FRECHET.isSequenceOf S T.toOneSorted) (hx : x ∈ T.carrier)
    (hcl : isClusterPointOf T x S) :
    ∃ S1, VALUED_0.isSubsequence S S1 ∧ FRECHET.isSequenceOf S1 T.toOneSorted ∧
      FRECHET.isConvergentTo T S1 x := by
  let Y := AXIOMS.sep T.carrier (fun y => x ∈ PRE_TOPC.Cl T (TARSKI.singleton y))
  have hYsub : Y ⊆ T.carrier := fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  by_cases hunb : ∀ n, n ∈ NUMBERS.NAT → ∃ m, m ∈ NUMBERS.NAT ∧ n ≤ᵉ m ∧ FUNCT_1.apply S m ∈ Y
  · obtain ⟨N, hNfn, hNinc, hNY⟩ := exists_increasing_seq_of_unbounded (fun m => FUNCT_1.apply S m ∈ Y) hunb
    obtain ⟨hsub, hS1seq⟩ := isSubsequence_of_comp hTne hS hNfn hNinc
    have hS1rng : RELAT_1.rng (RELAT_1.comp N S) ⊆ Y :=
      (seq_rng_sub_iff hTne hS1seq).mpr (fun k hk => by rw [comp_seq_apply hS hNfn hk]; exact hNY k hk)
    exact ⟨RELAT_1.comp N S, hsub, hS1seq, th33 hTne hS1seq hx hYsub rfl hS1rng⟩
  · have hex0 : ∃ n0, n0 ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n0 ≤ᵉ m → FUNCT_1.apply S m ∉ Y := by
      apply Classical.byContradiction; intro hno
      apply hunb; intro n hn
      exact Classical.byContradiction fun hnoM =>
        hno ⟨n, hn, fun m hm hnm hmem => hnoM ⟨m, hm, hnm, hmem⟩⟩
    obtain ⟨n0, hn0, houtY⟩ := hex0
    obtain ⟨NS, hNSfn, hNSinc, hNSapp⟩ := th38 hn0
    obtain ⟨hsubNS, hS'seq⟩ := isSubsequence_of_comp hTne hS hNSfn hNSinc
    have hS'eq : RELAT_1.comp NS S = NAT_1.shift S n0 := by
      have hsh_ms := NAT_1.shift_isManySortedSet S n0
      refine FUNCT_1.th2 hS'seq.1.1 hsh_ms.1 ((FUNCT_2.functionOf_dom_eq hS'seq hTne).trans hsh_ms.2.symm)
        (fun n hn => ?_)
      have hnN : n ∈ NUMBERS.NAT := (FUNCT_2.functionOf_dom_eq hS'seq hTne) ▸ hn
      rw [comp_seq_apply hS hNSfn hnN, hNSapp n hnN, NAT_1.def3 S n0 (nat_isNat hnN)]
    have hclS' : isClusterPointOf T x (RELAT_1.comp NS S) := by
      rw [hS'eq]; exact th39 hTne hS hx (nat_isNat hn0) hcl
    have hxClS' : x ∈ PRE_TOPC.Cl T (RELAT_1.rng (RELAT_1.comp NS S)) :=
      th40 hTne hS'seq hx hclS'
    have hS'rng_sub : RELAT_1.rng (RELAT_1.comp NS S) ⊆ T.carrier :=
      (seq_rng_sub_iff hTne hS'seq).mpr (fun k hk => FUNCT_2.th5 hS'seq hTne hk)
    obtain ⟨S2, hS2seq, hS2rng, hxLim2⟩ := hfr _ hS'rng_sub x hx hxClS'
    have hS2missY : XBOOLE_0.misses (RELAT_1.rng S2) Y := by
      apply TARSKI.th1; intro z
      constructor
      · intro hz
        have ⟨hzS2, hzY⟩ := (XBOOLE_0.def4 _ _ _).mp hz
        have hzS' : z ∈ RELAT_1.rng (RELAT_1.comp NS S) := hS2rng z hzS2
        obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hS'seq.1.1.2).mp hzS'
        have hkN : k ∈ NUMBERS.NAT := (FUNCT_2.functionOf_dom_eq hS'seq hTne) ▸ hk
        rw [comp_seq_apply hS hNSfn hkN, hNSapp k hkN] at hzY
        have hle : n0 ≤ᵉ (k +ᶜ n0) := by
          have h0k : (∅ : TarskiSet.{u}) ≤ᵉ k := NAT_1.th2 (nat_isNat hkN)
          have hsum := (XREAL_1.th6 (nat_isReal NUMBERS.zero_mem_NAT) (nat_isReal hkN) (nat_isReal hn0)).mp h0k
          rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (nat_isReal NUMBERS.zero_mem_NAT))
            (XREAL_0.real_isComplex (nat_isReal hn0)), add_zero_nat hn0] at hsum
        exact False.elim (houtY (k +ᶜ n0) (add_mem_NAT hkN hn0) hle hzY)
      · intro h0; exact False.elim (not_mem_empty z h0)
    obtain ⟨S3, hsub3, hS3seq, hS3_11⟩ := th35 hTne hx hYsub hS2seq rfl hS2missY ((FRECHET.def5 hx).mp hxLim2)
    have hS3rng : RELAT_1.rng S3 ⊆ RELAT_1.rng (RELAT_1.comp NS S) := fun z hz => by
      obtain ⟨_, N3, hN3seq, _, rfl⟩ := hsub3
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hS3seq.1.1.2).mp hz
      have hkN : k ∈ NUMBERS.NAT := (FUNCT_2.functionOf_dom_eq hS3seq hTne) ▸ hk
      rw [comp_seq_apply hS2seq hN3seq hkN]
      have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
      exact hS2rng _ ((FUNCT_1.def3 hS2seq.1.1.2).mpr
        ⟨FUNCT_1.apply N3 k, (FUNCT_2.functionOf_dom_eq hS2seq hTne).symm ▸ FUNCT_2.th5 hN3seq hNATne hkN, rfl⟩)
    obtain ⟨P, hPperm, hsubP⟩ := th36 hTne hS'seq hS3seq hS3rng hS3_11
    have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := mem_ne NUMBERS.zero_mem_NAT
    have hS3P_seq : FRECHET.isSequenceOf (RELAT_1.comp P S3) T.toOneSorted :=
      comp_isFunctionOf hPperm.1 hS3seq hNATne hTne
    have hsub_full : VALUED_0.isSubsequence S (RELAT_1.comp P S3) := by
      obtain ⟨_, N2, hN2seq, hN2inc, hS3Peq⟩ := hsubP
      have hNcomp : NAT_1.isSequence NUMBERS.NAT (RELAT_1.comp N2 NS) :=
        comp_isFunctionOf hN2seq hNSfn hNATne hNATne
      have hN2dom : RELAT_1.dom N2 = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN2seq hNATne
      have hNSdom : RELAT_1.dom NS = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hNSfn hNATne
      have hNcomp_dom : RELAT_1.dom (RELAT_1.comp N2 NS) = NUMBERS.NAT :=
        FUNCT_2.functionOf_dom_eq hNcomp hNATne
      have hNcomp_inc : VALUED_0.isIncreasing (RELAT_1.comp N2 NS) := fun e1 e2 he1r he2r he1 he2 hlt => by
        have he1N : e1 ∈ NUMBERS.NAT := hNcomp_dom ▸ he1
        have he2N : e2 ∈ NUMBERS.NAT := hNcomp_dom ▸ he2
        rw [FUNCT_1.th13 hN2seq.1.1.2 hNSfn.1.1.2 (hN2dom.symm ▸ he1N),
            FUNCT_1.th13 hN2seq.1.1.2 hNSfn.1.1.2 (hN2dom.symm ▸ he2N)]
        have h1N : FUNCT_1.apply N2 e1 ∈ NUMBERS.NAT := FUNCT_2.th5 hN2seq hNATne he1N
        have h2N : FUNCT_1.apply N2 e2 ∈ NUMBERS.NAT := FUNCT_2.th5 hN2seq hNATne he2N
        exact hNSinc _ _ (nat_isExtReal h1N) (nat_isExtReal h2N) (hNSdom.symm ▸ h1N) (hNSdom.symm ▸ h2N)
          (hN2inc e1 e2 he1r he2r (hN2dom.symm ▸ he1N) (hN2dom.symm ▸ he2N) hlt)
      refine ⟨⟨hS3P_seq.1.1, FUNCT_2.functionOf_dom_eq hS3P_seq hTne⟩, RELAT_1.comp N2 NS, hNcomp, hNcomp_inc, ?_⟩
      rw [hS3Peq, RELAT_1.th36]
    have hconv3 : FRECHET.isConvergentTo T S3 x :=
      th15 hTne hS2seq hsub3 hx ((FRECHET.def5 hx).mp hxLim2)
    exact ⟨RELAT_1.comp P S3, hsub_full, hS3P_seq, th37 hTne hS3seq hPperm hx hconv3⟩

/-- `FRECHET2:42` — in a first-countable `TopSpace`, every point has a nested countable local basis. -/
theorem th42 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hfc : FRECHET.isFirstCountable T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    ∃ B S : TarskiSet.{u},
      YELLOW_8.isBasisAt T x B ∧ FUNCT_1.isFunction S ∧
      RELAT_1.dom S = NUMBERS.NAT ∧ RELAT_1.rng S = B ∧
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
        FUNCT_1.apply S m ⊆ FUNCT_1.apply S n :=
  lm5 hT hTne hfc hx

/-- `FRECHET2:43` — if `Cl({p}) = {p}` for every `p ∈ T`, then `T` is `T_1`. -/
theorem th43 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hcl : ∀ p, p ∈ T.carrier → PRE_TOPC.Cl T (TARSKI.singleton p) = TARSKI.singleton p) :
    PRE_TOPC.isT1 T :=
  lm1 hT hTne hcl

/-- `FRECHET2:44` — every `T_2` `TopSpace` is `T_1`. -/
theorem th44 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T) :
    PRE_TOPC.isT1 T :=
  lm4 hT2

/-- `FRECHET2:45` — if `T` is not `T_1`, there exist `x1 ≠ x2` such that `NAT --> x1`
converges to `x2`. -/
theorem th45 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hnot : ¬ PRE_TOPC.isT1 T) :
    ∃ x1 x2 S : TarskiSet.{u},
      x1 ∈ T.carrier ∧ x2 ∈ T.carrier ∧ FRECHET.isSequenceOf S T.toOneSorted ∧
      S = FUNCOP_1.mapsTo NUMBERS.NAT x1 ∧ x1 ≠ x2 ∧ FRECHET.isConvergentTo T S x2 :=
  lm3 hT hTne hnot

end FRECHET2
