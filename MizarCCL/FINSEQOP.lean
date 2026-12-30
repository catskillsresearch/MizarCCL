module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2

/-!
# FINSEQOP — Binary Operations Applied to Functions

Mizar Mathematical Library article `FINSEQOP` (index 86).
Translates all 4 definitions (`isInverseOpWrt` / `def1`, `isHavingAnInverseOp` / `def2`,
`theInverseOpWrt` / `def3`, `binComp` `F*(f,g)` / `def4`) and all 89 numbered theorems
(`th1`–`th89`, 0 canceled).
-/

@[expose] public section

namespace FINSEQOP

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem inter_self (A : TarskiSet.{u}) : A ∩ A = A :=
  eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 A A x).mpr ⟨hx, hx⟩)


private theorem inter_empty_left (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∩ A = ∅ :=
  eq_of_sub XBOOLE_1.th17 XBOOLE_1.th2

private theorem inter_empty_right (A : TarskiSet.{u}) : A ∩ (∅ : TarskiSet.{u}) = ∅ :=
  eq_of_sub (fun x hx => ((XBOOLE_0.def4 A ∅ x).mp hx).2) XBOOLE_1.th2

private theorem el {D x : TarskiSet.{u}} (hD : D ≠ ∅) (hx : x ∈ D) : SUBSET_1.isElement x D :=
  (SUBSET_1.isElement_iff_mem (fun h => hD (eq_of_sub (fun x hx => (h ⟨x, hx⟩).elim) XBOOLE_1.th2))).mpr hx

private theorem mem_of_el {D x : TarskiSet.{u}} (hD : D ≠ ∅) (hx : SUBSET_1.isElement x D) : x ∈ D :=
  (SUBSET_1.isElement_iff_mem (fun h => hD (eq_of_sub (fun x hx => (h ⟨x, hx⟩).elim) XBOOLE_1.th2))).mp hx

private theorem singletonSeq_rng (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem singletonSeq_len (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem singletonSeq_apply_one (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem constSeq_apply {i d k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg i) :
    FUNCT_1.apply (FINSEQ_2.constSeq i d) k = d :=
  FUNCOP_1.th7 hk

private theorem constSeq_dom (i d : TarskiSet.{u}) :
    RELAT_1.dom (FINSEQ_2.constSeq i d) = FINSEQ_1.Seg i :=
  (FUNCOP_1.th13 (FINSEQ_1.Seg i) d).1

private theorem mem_seg_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k := by
  exact ((FINSEQ_1.def1 n k).mp hk).1

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem singletonSeq_isFinSequenceOf {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
  ⟨FINSEQ_1.singletonSeq_isFinSequence d, fun y hy => by
    rw [singletonSeq_rng d] at hy; exact (TARSKI.def1 d y).mp hy ▸ hd⟩

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun y hy => by
    rw [FINSEQ_1.th31 hp.1 hq.1] at hy
    rcases (XBOOLE_0.def3 _ _ y).mp hy with h1 | h2
    · exact hp.2 y h1
    · exact hq.2 y h2⟩

private theorem constSeq_isFinSequenceOf {D i d : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq i d) :=
  ⟨FINSEQ_2.constSeq_isFinSequence hi d, fun y hy =>
    (TARSKI.def1 d y).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) d).2 y hy) ▸ hd⟩

private theorem fun_empty_of_dom_empty {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = ∅) : f = ∅ :=
  eq_of_sub (fun z hz => by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    have ha : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨b, hz⟩
    rw [hdom] at ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim) XBOOLE_1.th2

private theorem funOf_dom {f C D : TarskiSet.{u}} (hD : D ≠ ∅) (hf : FUNCT_2.isFunctionOf f C D) :
    RELAT_1.dom f = C := hf.2.1 hD

private theorem funOf_apply_mem {f C D x : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hx : x ∈ C) : FUNCT_1.apply f x ∈ D := by
  have hxd : x ∈ RELAT_1.dom f := (funOf_dom hD hf).symm ▸ hx
  exact (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.apply_spec hxd))).2

private theorem binOp_dom {F D D' E : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) :
    RELAT_1.dom F = ZFMISC_1.product D D' := hF.2.1 hE

private theorem binOp_apply2_mem {F D D' E a b : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (ha : a ∈ D) (hb : b ∈ D') :
    BINOP_1.apply2 F a b ∈ E :=
  funOf_apply_mem hE hF (ZFMISC_1.th87.mpr ⟨ha, hb⟩)

private theorem applied_dom_eq {F f g C D D' E : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C D') :
    RELAT_1.dom (FUNCOP_1.applied F f g) = C := by
  rw [FUNCOP_1.def3]
  apply eq_of_sub
  · intro x hx
    have hdom := RELAT_1.th25 x hx
    rw [FUNCT_3.complex_dom, funOf_dom hD hf, funOf_dom hD' hg, inter_self] at hdom
    exact hdom
  · intro x hx
    have hxc : x ∈ RELAT_1.dom (FUNCT_3.complex f g) := by
      rw [FUNCT_3.complex_dom, funOf_dom hD hf, funOf_dom hD' hg, inter_self]; exact hx
    refine (FUNCT_1.th11 (FUNCT_3.complex_isFunction f g).2).mpr ⟨hxc, ?_⟩
    rw [FUNCT_3.def7 hxc, binOp_dom hE hF]
    exact ZFMISC_1.th87.mpr ⟨funOf_apply_mem hD hf hx, funOf_apply_mem hD' hg hx⟩

private theorem applied_apply_eq {F f g C D D' E x : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C D') (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.applied F f g) x = BINOP_1.apply2 F (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  have hdom : x ∈ RELAT_1.dom (FUNCOP_1.applied F f g) := (applied_dom_eq hD hD' hE hF hf hg).symm ▸ hx
  exact FUNCOP_1.th22 hF.1.1 hf.1.1 hg.1.1 hdom

private theorem applied_isFunctionOf {F f g C D D' E : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C D') :
    FUNCT_2.isFunctionOf (FUNCOP_1.applied F f g) C E := by
  have hfn : FUNCT_1.isFunction (FUNCOP_1.applied F f g) := by
    rw [FUNCOP_1.def3]; exact FUNCT_1.comp_isFunction (FUNCT_3.complex_isFunction f g) hF.1.1
  have hdom := applied_dom_eq hD hD' hE hF hf hg
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.applied F f g) C E := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    have ha : a ∈ C := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have hb : b = FUNCT_1.apply (FUNCOP_1.applied F f g) a := hfn.2 a b _ hz (FUNCT_1.apply_spec (hdom.symm ▸ ha))
    rw [hb, applied_apply_eq hD hD' hE hF hf hg ha]
    exact ZFMISC_1.th87.mpr ⟨ha, binOp_apply2_mem hE hF (funOf_apply_mem hD hf ha) (funOf_apply_mem hD' hg ha)⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h0 => (hE h0).elim⟩

private theorem appliedLeft_dom_eq {F d g C D D' E : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hg : FUNCT_2.isFunctionOf g C D') :
    RELAT_1.dom (FUNCOP_1.appliedLeft F d g) = C := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  have hconst : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo C d) C D := FUNCOP_1.th45 C D d hd
  rw [FUNCOP_1.def5, funOf_dom hD' hg]
  exact applied_dom_eq hD hD' hE hF hconst hg

private theorem appliedLeft_apply_eq {F d g C D D' E x : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hg : FUNCT_2.isFunctionOf g C D') (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.appliedLeft F d g) x = BINOP_1.apply2 F d (FUNCT_1.apply g x) := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  have hconst : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo C d) C D := FUNCOP_1.th45 C D d hd
  rw [FUNCOP_1.def5, funOf_dom hD' hg, applied_apply_eq hD hD' hE hF hconst hg hx, FUNCOP_1.th7 hx]

private theorem appliedLeft_isFunctionOf {F d g C D D' E : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hg : FUNCT_2.isFunctionOf g C D') :
    FUNCT_2.isFunctionOf (FUNCOP_1.appliedLeft F d g) C E := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  rw [FUNCOP_1.def5, funOf_dom hD' hg]
  exact applied_isFunctionOf hD hD' hE hF (FUNCOP_1.th45 C D d hd) hg

private theorem appliedRight_dom_eq {F f d' C D D' E : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hd' : d' ∈ D') :
    RELAT_1.dom (FUNCOP_1.appliedRight F f d') = C := by
  have hD' : D' ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d').mp (h0 ▸ hd')
  rw [FUNCOP_1.def4, funOf_dom hD hf]
  exact applied_dom_eq hD hD' hE hF hf (FUNCOP_1.th45 C D' d' hd')

private theorem appliedRight_apply_eq {F f d' C D D' E x : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hd' : d' ∈ D') (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.appliedRight F f d') x = BINOP_1.apply2 F (FUNCT_1.apply f x) d' := by
  have hD' : D' ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d').mp (h0 ▸ hd')
  rw [FUNCOP_1.def4, funOf_dom hD hf, applied_apply_eq hD hD' hE hF hf (FUNCOP_1.th45 C D' d' hd') hx, FUNCOP_1.th7 hx]

private theorem appliedRight_isFunctionOf {F f d' C D D' E : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hd' : d' ∈ D') :
    FUNCT_2.isFunctionOf (FUNCOP_1.appliedRight F f d') C E := by
  have hD' : D' ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d').mp (h0 ▸ hd')
  rw [FUNCOP_1.def4, funOf_dom hD hf]
  exact applied_isFunctionOf hD hD' hE hF hf (FUNCOP_1.th45 C D' d' hd')

private theorem comp_funOf {f h C D E : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hh : FUNCT_2.isFunctionOf h D E) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f h) C E := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hh.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f h) = C := by
    apply eq_of_sub
    · intro x hx; exact funOf_dom hD hf ▸ RELAT_1.th25 x hx
    · intro x hx
      refine (FUNCT_1.th11 hf.1.1.2).mpr ⟨funOf_dom hD hf |>.symm ▸ hx, ?_⟩
      exact funOf_dom hE hh |>.symm ▸ funOf_apply_mem hD hf hx
  have hrel : RELSET_1.isRelationOf (RELAT_1.comp f h) C E := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    have ha : a ∈ C := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have hb : b = FUNCT_1.apply (RELAT_1.comp f h) a := hfn.2 a b _ hz (FUNCT_1.apply_spec (hdom.symm ▸ ha))
    rw [hb, FUNCT_1.th12 hf.1.1.2 hh.1.1.2 (hdom.symm ▸ ha)]
    exact ZFMISC_1.th87.mpr ⟨ha, funOf_apply_mem hE hh (funOf_apply_mem hD hf ha)⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h0 => (hE h0).elim⟩

private theorem comp_apply_eq {f h C D E x : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hh : FUNCT_2.isFunctionOf h D E) (hx : x ∈ C) :
    FUNCT_1.apply (RELAT_1.comp f h) x = FUNCT_1.apply h (FUNCT_1.apply f x) := by
  have hdom : x ∈ RELAT_1.dom (RELAT_1.comp f h) := (funOf_dom hE (comp_funOf hD hE hf hh)).symm ▸ hx
  exact FUNCT_1.th12 hf.1.1.2 hh.1.1.2 hdom

private theorem id_funOf (D : TarskiSet.{u}) : FUNCT_2.isFunctionOf (RELAT_1.id D) D D := by
  have hrel : RELSET_1.isRelationOf (RELAT_1.id D) D D := fun z hz => by
    obtain ⟨a, b, rfl⟩ := (FUNCT_1.id_isFunction D).1 z hz
    have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hz
    exact ZFMISC_1.th87.mpr ⟨ha, hab ▸ ha⟩
  exact ⟨⟨FUNCT_1.id_isFunction D, hrel⟩, fun _ => RELAT_1.th45.1, fun h0 => by subst h0; exact RELAT_1.th41 (FUNCT_1.id_isFunction ∅).1 (Or.inl RELAT_1.th45.1)⟩

private theorem finSeqOf_isFunctionOf {p D : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) :
    FUNCT_2.isFunctionOf p (FINSEQ_1.Seg (FINSEQ_1.len p)) D := by
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp.1).symm
  have hrel : RELSET_1.isRelationOf p (FINSEQ_1.Seg (FINSEQ_1.len p)) D := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hp.1.1.1 z hz
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff p a).mpr ⟨b, hz⟩, hp.2 b ((RELAT_1.rng_iff p b).mpr ⟨a, hz⟩)⟩
  exact ⟨⟨hp.1.1, hrel⟩, fun _ => hdom, fun h0 => by
    have hdom0 : RELAT_1.dom p = ∅ := by
      apply eq_of_sub _ XBOOLE_1.th2; intro a ha
      obtain ⟨b, hab⟩ := (RELAT_1.dom_iff p a).mp ha
      exact ((XBOOLE_0.empty_iff b).mp (h0 ▸ hp.2 b ((RELAT_1.rng_iff p b).mpr ⟨a, hab⟩))).elim
    exact fun_empty_of_dom_empty hp.1.1 hdom0⟩

private theorem tuple_isFunctionOf {i D T : TarskiSet.{u}} (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCT_2.isFunctionOf T (FINSEQ_1.Seg i) D := by
  rw [← hT.2]; exact finSeqOf_isFunctionOf hT.1

private theorem funOf_eq {f g C D : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C D)
    (h : ∀ x, x ∈ C → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g :=
  FUNCT_1.th2 hf.1.1 hg.1.1 ((funOf_dom hD hf).trans (funOf_dom hD hg).symm)
    (fun x hx => h x (funOf_dom hD hf ▸ hx))

private theorem constSeq_isFunctionOf {i d D : TarskiSet.{u}} (hd : d ∈ D) :
    FUNCT_2.isFunctionOf (FINSEQ_2.constSeq i d) (FINSEQ_1.Seg i) D :=
  FUNCOP_1.th45 (FINSEQ_1.Seg i) D d hd

private theorem finSeq_eq_of_len_apply {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (happ : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p k = FUNCT_1.apply q k) : p = q :=
  FUNCT_1.th2 hp.1 hq.1 (by rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq, hlen])
    (fun k hk => happ k (by rw [FINSEQ_1.def3 hp]; exact hk))

/-! ## Empty & Constant Function Operations (`th1`–`th7`) -/

/-- `FINSEQOP:1` (`Th1`) — `<:{}, f:> = {} ∧ <:f, {}:> = {}`. -/
theorem th1 (f : TarskiSet.{u}) :
    FUNCT_3.complex ∅ f = ∅ ∧ FUNCT_3.complex f ∅ = ∅ := by
  constructor
  · exact fun_empty_of_dom_empty (FUNCT_3.complex_isFunction ∅ f) (by rw [FUNCT_3.complex_dom, RELAT_1.th38.1, inter_empty_left])
  · exact fun_empty_of_dom_empty (FUNCT_3.complex_isFunction f ∅) (by rw [FUNCT_3.complex_dom, RELAT_1.th38.1, inter_empty_right])

/-- `FINSEQOP:2` — `[:{}, f:] = {} ∧ [:f, {}:] = {}`. -/
theorem th2 (f : TarskiSet.{u}) :
    FUNCT_3.productFunc ∅ f = ∅ ∧ FUNCT_3.productFunc f ∅ = ∅ := by
  constructor
  · exact fun_empty_of_dom_empty (FUNCT_3.productFunc_isFunction ∅ f)
      (by rw [FUNCT_3.productFunc_dom, RELAT_1.th38.1, ZFMISC_1.th90.mpr (Or.inl rfl)])
  · exact fun_empty_of_dom_empty (FUNCT_3.productFunc_isFunction f ∅)
      (by rw [FUNCT_3.productFunc_dom, RELAT_1.th38.1, ZFMISC_1.th90.mpr (Or.inr rfl)])

/-- `FINSEQOP:3` (`Th3`) — `F.:({}, f) = {} ∧ F.:(f, {}) = {}`. -/
theorem th3 (F f : TarskiSet.{u}) :
    FUNCOP_1.applied F ∅ f = ∅ ∧ FUNCOP_1.applied F f ∅ = ∅ := by
  rw [FUNCOP_1.def3, FUNCOP_1.def3, (th1 f).1, (th1 f).2]
  have h0 : RELAT_1.comp (∅ : TarskiSet.{u}) F = ∅ :=
    RELAT_1.th41 (RELAT_1.comp_isRelation ∅ F) (Or.inl (eq_of_sub (fun x hx => by
      have h := RELAT_1.th25 x hx; rw [RELAT_1.th38.1] at h; exact h) XBOOLE_1.th2))
  exact ⟨h0, h0⟩

/-- `FINSEQOP:4` — `F[:]({}, x) = {}`. -/
theorem th4 (F x : TarskiSet.{u}) : FUNCOP_1.appliedRight F ∅ x = ∅ := by
  rw [FUNCOP_1.def4]; exact (th3 F _).1

/-- `FINSEQOP:5` — `F[;](x, {}) = {}`. -/
theorem th5 (F x : TarskiSet.{u}) : FUNCOP_1.appliedLeft F x ∅ = ∅ := by
  rw [FUNCOP_1.def5]; exact (th3 F _).2

/-- `FINSEQOP:6` (`Th6`) — `<:X --> x1, X --> x2:> = X --> [x1, x2]`. -/
theorem th6 (X x1 x2 : TarskiSet.{u}) :
    FUNCT_3.complex (FUNCOP_1.mapsTo X x1) (FUNCOP_1.mapsTo X x2) = FUNCOP_1.mapsTo X (TARSKI.pair x1 x2) := by
  have hdom : RELAT_1.dom (FUNCT_3.complex (FUNCOP_1.mapsTo X x1) (FUNCOP_1.mapsTo X x2)) = X := by
    rw [FUNCT_3.complex_dom, (FUNCOP_1.th13 X x1).1, (FUNCOP_1.th13 X x2).1, inter_self]
  refine FUNCT_1.th2 (FUNCT_3.complex_isFunction _ _) (FUNCOP_1.mapsTo_isFunction _ _)
    (hdom.trans (FUNCOP_1.th13 X _).1.symm) fun z hz => ?_
  have hzX : z ∈ X := hdom ▸ hz
  rw [FUNCT_3.def7 hz, FUNCOP_1.th7 hzX, FUNCOP_1.th7 hzX, FUNCOP_1.th7 hzX]

/-- `FINSEQOP:7` (`Th7`) — `[x1, x2] ∈ dom F → F.:(X --> x1, X --> x2) = X --> F.(x1, x2)`. -/
theorem th7 {F X x1 x2 : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hdom : TARSKI.pair x1 x2 ∈ RELAT_1.dom F) :
    FUNCOP_1.applied F (FUNCOP_1.mapsTo X x1) (FUNCOP_1.mapsTo X x2) = FUNCOP_1.mapsTo X (BINOP_1.apply2 F x1 x2) := by
  rw [FUNCOP_1.def3, th6]
  have hfn := FUNCT_1.comp_isFunction (FUNCOP_1.mapsTo_isFunction X (TARSKI.pair x1 x2)) hF
  have hd : RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo X (TARSKI.pair x1 x2)) F) = X := by
    apply eq_of_sub
    · intro z hz; exact (FUNCOP_1.th13 X _).1 ▸ RELAT_1.th25 z hz
    · intro z hz
      refine (FUNCT_1.th11 (FUNCOP_1.mapsTo_isFunction _ _).2).mpr ⟨(FUNCOP_1.th13 X _).1.symm ▸ hz, ?_⟩
      rw [FUNCOP_1.th7 hz]; exact hdom
  refine FUNCT_1.th2 hfn (FUNCOP_1.mapsTo_isFunction _ _) (hd.trans (FUNCOP_1.th13 X _).1.symm) fun z hz => ?_
  have hzX : z ∈ X := hd ▸ hz
  rw [FUNCT_1.th12 (FUNCOP_1.mapsTo_isFunction _ _).2 hF.2 hz, FUNCOP_1.th7 hzX, FUNCOP_1.th7 hzX]
  rfl

/-! ## Concatenation & Constant Sequences (`th8`–`th23`) -/

/-- `FINSEQOP:8` (`Th8`) — `h * (p ^ <*d*>) = (h * p) ^ <*h.d*>`. -/
theorem th8 {D E p d h : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd : d ∈ D) (hh : FUNCT_2.isFunctionOf h D E) :
    RELAT_1.comp (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) h =
      FINSEQ_1.concat (RELAT_1.comp p h) (FINSEQ_1.singletonSeq (FUNCT_1.apply h d)) := by
  have hsd : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) := singletonSeq_isFinSequenceOf hd
  have hpd : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) :=
    concat_isFinSequenceOf hp hsd
  have hL := FINSEQ_2.th32 hpd hh (Or.inl hE)
  have hph := FINSEQ_2.th32 hp hh (Or.inl hE)
  have hR := concat_isFinSequenceOf hph (singletonSeq_isFinSequenceOf (funOf_apply_mem hE hh hd))
  have hlenL : FINSEQ_1.len (RELAT_1.comp (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) h) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_2.th33 hpd hh (Or.inl hE) rfl, FINSEQ_1.th22 hp.1 hsd.1, singletonSeq_len d]
  have hlenR : FINSEQ_1.len (FINSEQ_1.concat (RELAT_1.comp p h) (FINSEQ_1.singletonSeq (FUNCT_1.apply h d))) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hph.1 (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_2.th33 hp hh (Or.inl hE) rfl, singletonSeq_len]
  refine finSeq_eq_of_len_apply hL.1 hR.1 (hlenL.trans hlenR.symm) fun k hk => ?_
  rw [hlenL] at hk
  have hkp : k ∈ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d))) := by
    rw [FINSEQ_1.th22 hp.1 hsd.1, singletonSeq_len d]; exact hk
  rw [comp_apply_eq hD hE (finSeqOf_isFunctionOf hpd) hh hkp]
  have hkN := (mem_seg_isNatural hk)
  have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hk
  by_cases hkeq : k = FINSEQ_1.len p +ᶜ FUNCT_3.one
  · subst hkeq
    rw [FINSEQ_1.th42 hp.1 d]
    have hlen_ph : FINSEQ_1.len (RELAT_1.comp p h) = FINSEQ_1.len p := FINSEQ_2.th33 hp hh (Or.inl hE) rfl
    rw [← hlen_ph, FINSEQ_1.th42 hph.1 (FUNCT_1.apply h d)]
  · have hkl : k ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hkN (FINSEQ_1.len_isNatural hp.1)).mp ⟨hkle, hkeq⟩
    have hkseg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkl⟩
    have hkdomp : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp.1).symm ▸ hkseg
    have hkdomph : k ∈ RELAT_1.dom (RELAT_1.comp p h) := by
      rw [← FINSEQ_1.def3 hph.1, FINSEQ_2.th33 hp hh (Or.inl hE) rfl]; exact hkseg
    rw [(FINSEQ_1.def7 hp.1 hsd.1).2.1 _ hkdomp, (FINSEQ_1.def7 hph.1 (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 _ hkdomph,
        comp_apply_eq hD hE (finSeqOf_isFunctionOf hp) hh hkseg]

/-- `FINSEQOP:9` — `h * (p ^ q) = (h * p) ^ (h * q)`. -/
theorem th9 {D E p q h : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) (hh : FUNCT_2.isFunctionOf h D E) :
    RELAT_1.comp (FINSEQ_1.concat p q) h = FINSEQ_1.concat (RELAT_1.comp p h) (RELAT_1.comp q h) := by
  have hpq := concat_isFinSequenceOf hp hq
  have hL := FINSEQ_2.th32 hpq hh (Or.inl hE)
  have hph := FINSEQ_2.th32 hp hh (Or.inl hE)
  have hqh := FINSEQ_2.th32 hq hh (Or.inl hE)
  have hR := concat_isFinSequenceOf hph hqh
  have hlenL : FINSEQ_1.len (RELAT_1.comp (FINSEQ_1.concat p q) h) = FINSEQ_1.len p +ᶜ FINSEQ_1.len q := by
    rw [FINSEQ_2.th33 hpq hh (Or.inl hE) rfl, FINSEQ_1.th22 hp.1 hq.1]
  have hlenR : FINSEQ_1.len (FINSEQ_1.concat (RELAT_1.comp p h) (RELAT_1.comp q h)) = FINSEQ_1.len p +ᶜ FINSEQ_1.len q := by
    rw [FINSEQ_1.th22 hph.1 hqh.1, FINSEQ_2.th33 hp hh (Or.inl hE) rfl, FINSEQ_2.th33 hq hh (Or.inl hE) rfl]
  refine finSeq_eq_of_len_apply hL.1 hR.1 (hlenL.trans hlenR.symm) fun k hk => ?_
  rw [hlenL] at hk
  have hkpq : k ∈ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.concat p q)) := by rw [FINSEQ_1.th22 hp.1 hq.1]; exact hk
  rw [comp_apply_eq hD hE (finSeqOf_isFunctionOf hpq) hh hkpq]
  rcases FINSEQ_1.th25 hp.1 hq.1 (mem_seg_isNatural hk) (by rw [← FINSEQ_1.def3 hpq.1]; exact hkpq) with hkdomp | ⟨n, _hnN, hndomq, rfl⟩
  · have hkseg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := FINSEQ_1.def3 hp.1 ▸ hkdomp
    have hkdomph : k ∈ RELAT_1.dom (RELAT_1.comp p h) := by rw [← FINSEQ_1.def3 hph.1, FINSEQ_2.th33 hp hh (Or.inl hE) rfl]; exact hkseg
    rw [(FINSEQ_1.def7 hp.1 hq.1).2.1 _ hkdomp, (FINSEQ_1.def7 hph.1 hqh.1).2.1 _ hkdomph,
        comp_apply_eq hD hE (finSeqOf_isFunctionOf hp) hh hkseg]
  · have hnseg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len q) := FINSEQ_1.def3 hq.1 ▸ hndomq
    have hndomqh : n ∈ RELAT_1.dom (RELAT_1.comp q h) := by rw [← FINSEQ_1.def3 hqh.1, FINSEQ_2.th33 hq hh (Or.inl hE) rfl]; exact hnseg
    rw [(FINSEQ_1.def7 hp.1 hq.1).2.2 _ hndomq]
    have hlen_ph : FINSEQ_1.len (RELAT_1.comp p h) = FINSEQ_1.len p := FINSEQ_2.th33 hp hh (Or.inl hE) rfl
    rw [← hlen_ph, (FINSEQ_1.def7 hph.1 hqh.1).2.2 _ hndomqh, comp_apply_eq hD hE (finSeqOf_isFunctionOf hq) hh hnseg]

/-- `FINSEQOP:10` (`Th10`) — `F.:(T ^ <*d*>, T9 ^ <*d9*>) = F.:(T, T9) ^ <*F.(d, d9)*>`. -/
theorem th10 {D D' E F i T T9 d d' : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hi : ORDINAL1.isNatural i)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hT : FINSEQ_2.isTupleOf i D T) (hT9 : FINSEQ_2.isTupleOf i D' T9) (hd : d ∈ D) (hd' : d' ∈ D') :
    FUNCOP_1.applied F (FINSEQ_1.concat T (FINSEQ_1.singletonSeq d)) (FINSEQ_1.concat T9 (FINSEQ_1.singletonSeq d')) =
      FINSEQ_1.concat (FUNCOP_1.applied F T T9) (FINSEQ_1.singletonSeq (BINOP_1.apply2 F d d')) := by
  have hTd := concat_isFinSequenceOf hT.1 (singletonSeq_isFinSequenceOf hd)
  have hT9d := concat_isFinSequenceOf hT9.1 (singletonSeq_isFinSequenceOf hd')
  have hlenTd : FINSEQ_1.len (FINSEQ_1.concat T (FINSEQ_1.singletonSeq d)) = i +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hT.1.1 (FINSEQ_1.singletonSeq_isFinSequence d), hT.2, singletonSeq_len d]
  have hlenT9d : FINSEQ_1.len (FINSEQ_1.concat T9 (FINSEQ_1.singletonSeq d')) = i +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hT9.1.1 (FINSEQ_1.singletonSeq_isFinSequence d'), hT9.2, singletonSeq_len d']
  have hTdf : FUNCT_2.isFunctionOf (FINSEQ_1.concat T (FINSEQ_1.singletonSeq d)) (FINSEQ_1.Seg (i +ᶜ FUNCT_3.one)) D :=
    hlenTd ▸ finSeqOf_isFunctionOf hTd
  have hT9df : FUNCT_2.isFunctionOf (FINSEQ_1.concat T9 (FINSEQ_1.singletonSeq d')) (FINSEQ_1.Seg (i +ᶜ FUNCT_3.one)) D' :=
    hlenT9d ▸ finSeqOf_isFunctionOf hT9d
  have hLf := applied_isFunctionOf hD hD' hE hF hTdf hT9df
  have hL : FINSEQ_1.isFinSequence (FUNCOP_1.applied F (FINSEQ_1.concat T (FINSEQ_1.singletonSeq d)) (FINSEQ_1.concat T9 (FINSEQ_1.singletonSeq d'))) :=
    ⟨hLf.1.1, i +ᶜ FUNCT_3.one, NAT_1.add_isNatural hi one_isNatural, funOf_dom hE hLf⟩
  have hTT9f := applied_isFunctionOf hD hD' hE hF (tuple_isFunctionOf hT) (tuple_isFunctionOf hT9)
  have hTT9 : FINSEQ_1.isFinSequence (FUNCOP_1.applied F T T9) := ⟨hTT9f.1.1, i, hi, funOf_dom hE hTT9f⟩
  have hlenTT9 : FINSEQ_1.len (FUNCOP_1.applied F T T9) = i := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hTT9) hi ((FINSEQ_1.def3 hTT9).trans (funOf_dom hE hTT9f))
  have hR := FINSEQ_1.concat_isFinSequence hTT9 (FINSEQ_1.singletonSeq_isFinSequence (BINOP_1.apply2 F d d'))
  have hlenL : FINSEQ_1.len (FUNCOP_1.applied F (FINSEQ_1.concat T (FINSEQ_1.singletonSeq d)) (FINSEQ_1.concat T9 (FINSEQ_1.singletonSeq d'))) = i +ᶜ FUNCT_3.one :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hL) (NAT_1.add_isNatural hi one_isNatural) ((FINSEQ_1.def3 hL).trans (funOf_dom hE hLf))
  have hlenR : FINSEQ_1.len (FINSEQ_1.concat (FUNCOP_1.applied F T T9) (FINSEQ_1.singletonSeq (BINOP_1.apply2 F d d'))) = i +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hTT9 (FINSEQ_1.singletonSeq_isFinSequence _), hlenTT9, singletonSeq_len]
  refine finSeq_eq_of_len_apply hL hR (hlenL.trans hlenR.symm) fun k hk => ?_
  rw [hlenL] at hk
  rw [applied_apply_eq hD hD' hE hF hTdf hT9df hk]
  have hkN := mem_seg_isNatural hk
  have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hk
  by_cases hkeq : k = i +ᶜ FUNCT_3.one
  · subst hkeq
    rw [← hT.2, FINSEQ_1.th42 hT.1.1 d, hT.2, ← hT9.2, FINSEQ_1.th42 hT9.1.1 d', hT9.2,
        ← hlenTT9, FINSEQ_1.th42 hTT9 (BINOP_1.apply2 F d d')]
  · have hkl : k ≤ᵉ i := (NAT_1.th13 hkN hi).mp ⟨hkle, hkeq⟩
    have hkseg : k ∈ FINSEQ_1.Seg i := (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkl⟩
    have hkT : k ∈ RELAT_1.dom T := (funOf_dom hD (tuple_isFunctionOf hT)).symm ▸ hkseg
    have hkT9 : k ∈ RELAT_1.dom T9 := (funOf_dom hD' (tuple_isFunctionOf hT9)).symm ▸ hkseg
    have hkTT9 : k ∈ RELAT_1.dom (FUNCOP_1.applied F T T9) := (funOf_dom hE hTT9f).symm ▸ hkseg
    rw [(FINSEQ_1.def7 hT.1.1 (FINSEQ_1.singletonSeq_isFinSequence d)).2.1 _ hkT,
        (FINSEQ_1.def7 hT9.1.1 (FINSEQ_1.singletonSeq_isFinSequence d')).2.1 _ hkT9,
        (FINSEQ_1.def7 hTT9 (FINSEQ_1.singletonSeq_isFinSequence (BINOP_1.apply2 F d d'))).2.1 _ hkTT9,
        applied_apply_eq hD hD' hE hF (tuple_isFunctionOf hT) (tuple_isFunctionOf hT9) hkseg]

/-- `FINSEQOP:11` — `F.:(T ^ S, T9 ^ S9) = F.:(T, T9) ^ F.:(S, S9)`. -/
theorem th11 {D D' E F i j T T9 S S9 : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hT : FINSEQ_2.isTupleOf i D T) (hT9 : FINSEQ_2.isTupleOf i D' T9)
    (hS : FINSEQ_2.isTupleOf j D S) (hS9 : FINSEQ_2.isTupleOf j D' S9) :
    FUNCOP_1.applied F (FINSEQ_1.concat T S) (FINSEQ_1.concat T9 S9) =
      FINSEQ_1.concat (FUNCOP_1.applied F T T9) (FUNCOP_1.applied F S S9) := by
  have hTS := concat_isFinSequenceOf hT.1 hS.1
  have hT9S9 := concat_isFinSequenceOf hT9.1 hS9.1
  have hlenTS : FINSEQ_1.len (FINSEQ_1.concat T S) = i +ᶜ j := by rw [FINSEQ_1.th22 hT.1.1 hS.1.1, hT.2, hS.2]
  have hlenT9S9 : FINSEQ_1.len (FINSEQ_1.concat T9 S9) = i +ᶜ j := by rw [FINSEQ_1.th22 hT9.1.1 hS9.1.1, hT9.2, hS9.2]
  have hTSf : FUNCT_2.isFunctionOf (FINSEQ_1.concat T S) (FINSEQ_1.Seg (i +ᶜ j)) D := hlenTS ▸ finSeqOf_isFunctionOf hTS
  have hT9S9f : FUNCT_2.isFunctionOf (FINSEQ_1.concat T9 S9) (FINSEQ_1.Seg (i +ᶜ j)) D' := hlenT9S9 ▸ finSeqOf_isFunctionOf hT9S9
  have hLf := applied_isFunctionOf hD hD' hE hF hTSf hT9S9f
  have hL : FINSEQ_1.isFinSequence (FUNCOP_1.applied F (FINSEQ_1.concat T S) (FINSEQ_1.concat T9 S9)) :=
    ⟨hLf.1.1, i +ᶜ j, NAT_1.add_isNatural hi hj, funOf_dom hE hLf⟩
  have hTT9f := applied_isFunctionOf hD hD' hE hF (tuple_isFunctionOf hT) (tuple_isFunctionOf hT9)
  have hSS9f := applied_isFunctionOf hD hD' hE hF (tuple_isFunctionOf hS) (tuple_isFunctionOf hS9)
  have hTT9 : FINSEQ_1.isFinSequence (FUNCOP_1.applied F T T9) := ⟨hTT9f.1.1, i, hi, funOf_dom hE hTT9f⟩
  have hSS9 : FINSEQ_1.isFinSequence (FUNCOP_1.applied F S S9) := ⟨hSS9f.1.1, j, hj, funOf_dom hE hSS9f⟩
  have hlenTT9 : FINSEQ_1.len (FUNCOP_1.applied F T T9) = i := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hTT9) hi ((FINSEQ_1.def3 hTT9).trans (funOf_dom hE hTT9f))
  have hlenSS9 : FINSEQ_1.len (FUNCOP_1.applied F S S9) = j := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hSS9) hj ((FINSEQ_1.def3 hSS9).trans (funOf_dom hE hSS9f))
  have hR := FINSEQ_1.concat_isFinSequence hTT9 hSS9
  have hlenL : FINSEQ_1.len (FUNCOP_1.applied F (FINSEQ_1.concat T S) (FINSEQ_1.concat T9 S9)) = i +ᶜ j :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hL) (NAT_1.add_isNatural hi hj) ((FINSEQ_1.def3 hL).trans (funOf_dom hE hLf))
  have hlenR : FINSEQ_1.len (FINSEQ_1.concat (FUNCOP_1.applied F T T9) (FUNCOP_1.applied F S S9)) = i +ᶜ j := by
    rw [FINSEQ_1.th22 hTT9 hSS9, hlenTT9, hlenSS9]
  refine finSeq_eq_of_len_apply hL hR (hlenL.trans hlenR.symm) fun k hk => ?_
  rw [hlenL] at hk
  rw [applied_apply_eq hD hD' hE hF hTSf hT9S9f hk]
  have hkdomTS : k ∈ RELAT_1.dom (FINSEQ_1.concat T S) := (funOf_dom hD hTSf).symm ▸ hk
  rcases FINSEQ_1.th25 hT.1.1 hS.1.1 (mem_seg_isNatural hk) hkdomTS with hkT | ⟨n, _hnN, hnS, rfl⟩
  · have hkseg : k ∈ FINSEQ_1.Seg i := funOf_dom hD (tuple_isFunctionOf hT) ▸ hkT
    have hkT9 : k ∈ RELAT_1.dom T9 := (funOf_dom hD' (tuple_isFunctionOf hT9)).symm ▸ hkseg
    have hkTT9 : k ∈ RELAT_1.dom (FUNCOP_1.applied F T T9) := (funOf_dom hE hTT9f).symm ▸ hkseg
    rw [(FINSEQ_1.def7 hT.1.1 hS.1.1).2.1 _ hkT, (FINSEQ_1.def7 hT9.1.1 hS9.1.1).2.1 _ hkT9,
        (FINSEQ_1.def7 hTT9 hSS9).2.1 _ hkTT9,
        applied_apply_eq hD hD' hE hF (tuple_isFunctionOf hT) (tuple_isFunctionOf hT9) hkseg]
  · have hnseg : n ∈ FINSEQ_1.Seg j := funOf_dom hD (tuple_isFunctionOf hS) ▸ hnS
    have hnS9 : n ∈ RELAT_1.dom S9 := (funOf_dom hD' (tuple_isFunctionOf hS9)).symm ▸ hnseg
    have hnSS9 : n ∈ RELAT_1.dom (FUNCOP_1.applied F S S9) := (funOf_dom hE hSS9f).symm ▸ hnseg
    rw [(FINSEQ_1.def7 hT.1.1 hS.1.1).2.2 _ hnS, hT.2, ← hT9.2, (FINSEQ_1.def7 hT9.1.1 hS9.1.1).2.2 _ hnS9,
        hT9.2, ← hlenTT9, (FINSEQ_1.def7 hTT9 hSS9).2.2 _ hnSS9,
        applied_apply_eq hD hD' hE hF (tuple_isFunctionOf hS) (tuple_isFunctionOf hS9) hnseg]

/-- `FINSEQOP:12` (`Th12`) — `F[;](d, p9 ^ <*d9*>) = F[;](d, p9) ^ <*F.(d, d9)*>`. -/
theorem th12 {D D' E F d p9 d' : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hp9 : FINSEQ_1.isFinSequenceOf D' p9) (hd' : d' ∈ D') :
    FUNCOP_1.appliedLeft F d (FINSEQ_1.concat p9 (FINSEQ_1.singletonSeq d')) =
      FINSEQ_1.concat (FUNCOP_1.appliedLeft F d p9) (FINSEQ_1.singletonSeq (BINOP_1.apply2 F d d')) := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  let i := FINSEQ_1.len p9
  have hi : ORDINAL1.isNatural i := FINSEQ_1.len_isNatural hp9.1
  have hT : FINSEQ_2.isTupleOf i D (FINSEQ_2.constSeq i d) := ⟨constSeq_isFinSequenceOf hi hd, FINSEQ_2.constSeq_len hi d⟩
  have hT9 : FINSEQ_2.isTupleOf i D' p9 := ⟨hp9, rfl⟩
  have h10 := th10 hD hD' hE hi hF hT hT9 hd hd'
  have hcat_const : FINSEQ_1.concat (FINSEQ_2.constSeq i d) (FINSEQ_1.singletonSeq d) = FINSEQ_2.constSeq (i +ᶜ FUNCT_3.one) d := by
    have hL := FINSEQ_1.concat_isFinSequence (FINSEQ_2.constSeq_isFinSequence hi d) (FINSEQ_1.singletonSeq_isFinSequence d)
    have hR := FINSEQ_2.constSeq_isFinSequence (NAT_1.add_isNatural hi one_isNatural) d
    have hlL : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_2.constSeq i d) (FINSEQ_1.singletonSeq d)) = i +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hi d) (FINSEQ_1.singletonSeq_isFinSequence d), FINSEQ_2.constSeq_len hi d, singletonSeq_len d]
    refine finSeq_eq_of_len_apply hL hR (hlL.trans (FINSEQ_2.constSeq_len (NAT_1.add_isNatural hi one_isNatural) d).symm) fun k hk => ?_
    rw [hlL] at hk
    rw [constSeq_apply hk]
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hk
    by_cases hkeq : k = i +ᶜ FUNCT_3.one
    · subst hkeq
      have h42 := FINSEQ_1.th42 (FINSEQ_2.constSeq_isFinSequence hi d) d
      rw [FINSEQ_2.constSeq_len hi d] at h42; exact h42
    · have hkseg : k ∈ FINSEQ_1.Seg i := (FINSEQ_1.th1 hkN).mpr ⟨h1k, (NAT_1.th13 hkN hi).mp ⟨hkle, hkeq⟩⟩
      rw [(FINSEQ_1.def7 (FINSEQ_2.constSeq_isFinSequence hi d) (FINSEQ_1.singletonSeq_isFinSequence d)).2.1 _ ((constSeq_dom i d).symm ▸ hkseg),
          constSeq_apply hkseg]
  rw [hcat_const] at h10
  have hL_eq : FUNCOP_1.appliedLeft F d (FINSEQ_1.concat p9 (FINSEQ_1.singletonSeq d')) =
      FUNCOP_1.applied F (FINSEQ_2.constSeq (i +ᶜ FUNCT_3.one) d) (FINSEQ_1.concat p9 (FINSEQ_1.singletonSeq d')) := by
    rw [FUNCOP_1.def5, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hp9.1 (FINSEQ_1.singletonSeq_isFinSequence d')),
        FINSEQ_1.th22 hp9.1 (FINSEQ_1.singletonSeq_isFinSequence d'), singletonSeq_len d']; rfl
  have hR_eq : FUNCOP_1.appliedLeft F d p9 = FUNCOP_1.applied F (FINSEQ_2.constSeq i d) p9 := by
    rw [FUNCOP_1.def5, ← FINSEQ_1.def3 hp9.1]; rfl
  rw [hL_eq, hR_eq]; exact h10

/-- `FINSEQOP:13` — `F[;](d, p9 ^ q9) = F[;](d, p9) ^ F[;](d, q9)`. -/
theorem th13 {D D' E F d p9 q9 : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hp9 : FINSEQ_1.isFinSequenceOf D' p9) (hq9 : FINSEQ_1.isFinSequenceOf D' q9) :
    FUNCOP_1.appliedLeft F d (FINSEQ_1.concat p9 q9) =
      FINSEQ_1.concat (FUNCOP_1.appliedLeft F d p9) (FUNCOP_1.appliedLeft F d q9) := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  let i := FINSEQ_1.len p9; let j := FINSEQ_1.len q9
  have hi := FINSEQ_1.len_isNatural hp9.1; have hj := FINSEQ_1.len_isNatural hq9.1
  have h11 := th11 hD hD' hE hi hj hF
    ⟨constSeq_isFinSequenceOf hi hd, FINSEQ_2.constSeq_len hi d⟩ ⟨hp9, rfl⟩
    ⟨constSeq_isFinSequenceOf hj hd, FINSEQ_2.constSeq_len hj d⟩ ⟨hq9, rfl⟩
  have hcat : FINSEQ_1.concat (FINSEQ_2.constSeq i d) (FINSEQ_2.constSeq j d) = FINSEQ_2.constSeq (i +ᶜ j) d := by
    have hci := FINSEQ_2.constSeq_isFinSequence hi d; have hcj := FINSEQ_2.constSeq_isFinSequence hj d
    have hL := FINSEQ_1.concat_isFinSequence hci hcj
    have hR := FINSEQ_2.constSeq_isFinSequence (NAT_1.add_isNatural hi hj) d
    have hlL : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_2.constSeq i d) (FINSEQ_2.constSeq j d)) = i +ᶜ j := by
      rw [FINSEQ_1.th22 hci hcj, FINSEQ_2.constSeq_len hi d, FINSEQ_2.constSeq_len hj d]
    refine finSeq_eq_of_len_apply hL hR (hlL.trans (FINSEQ_2.constSeq_len (NAT_1.add_isNatural hi hj) d).symm) fun k hk => ?_
    rw [hlL] at hk; rw [constSeq_apply hk]
    rcases FINSEQ_1.th25 hci hcj (mem_seg_isNatural hk) (by rw [← FINSEQ_1.def3 hL, hlL]; exact hk) with hk1 | ⟨n, _hnN, hn2, rfl⟩
    · rw [(FINSEQ_1.def7 hci hcj).2.1 _ hk1, constSeq_apply (constSeq_dom _ _ ▸ hk1)]
    · rw [(FINSEQ_1.def7 hci hcj).2.2 _ hn2, constSeq_apply (constSeq_dom _ _ ▸ hn2)]
  rw [hcat] at h11
  have hL_eq : FUNCOP_1.appliedLeft F d (FINSEQ_1.concat p9 q9) = FUNCOP_1.applied F (FINSEQ_2.constSeq (i +ᶜ j) d) (FINSEQ_1.concat p9 q9) := by
    rw [FUNCOP_1.def5, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hp9.1 hq9.1), FINSEQ_1.th22 hp9.1 hq9.1]; rfl
  have hR1 : FUNCOP_1.appliedLeft F d p9 = FUNCOP_1.applied F (FINSEQ_2.constSeq i d) p9 := by rw [FUNCOP_1.def5, ← FINSEQ_1.def3 hp9.1]; rfl
  have hR2 : FUNCOP_1.appliedLeft F d q9 = FUNCOP_1.applied F (FINSEQ_2.constSeq j d) q9 := by rw [FUNCOP_1.def5, ← FINSEQ_1.def3 hq9.1]; rfl
  rw [hL_eq, hR1, hR2]; exact h11

/-- `FINSEQOP:14` (`Th14`) — `F[:](p ^ <*d*>, d9) = F[:](p, d9) ^ <*F.(d, d9)*>`. -/
theorem th14 {D D' E F p d d' : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd : d ∈ D) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) d' =
      FINSEQ_1.concat (FUNCOP_1.appliedRight F p d') (FINSEQ_1.singletonSeq (BINOP_1.apply2 F d d')) := by
  have hD' : D' ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d').mp (h0 ▸ hd')
  let i := FINSEQ_1.len p; have hi := FINSEQ_1.len_isNatural hp.1
  have h10 := th10 hD hD' hE hi hF ⟨hp, rfl⟩ ⟨constSeq_isFinSequenceOf hi hd', FINSEQ_2.constSeq_len hi d'⟩ hd hd'
  have hcat_const : FINSEQ_1.concat (FINSEQ_2.constSeq i d') (FINSEQ_1.singletonSeq d') = FINSEQ_2.constSeq (i +ᶜ FUNCT_3.one) d' := by
    have hL := FINSEQ_1.concat_isFinSequence (FINSEQ_2.constSeq_isFinSequence hi d') (FINSEQ_1.singletonSeq_isFinSequence d')
    have hR := FINSEQ_2.constSeq_isFinSequence (NAT_1.add_isNatural hi one_isNatural) d'
    have hlL : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_2.constSeq i d') (FINSEQ_1.singletonSeq d')) = i +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hi d') (FINSEQ_1.singletonSeq_isFinSequence d'), FINSEQ_2.constSeq_len hi d', singletonSeq_len d']
    refine finSeq_eq_of_len_apply hL hR (hlL.trans (FINSEQ_2.constSeq_len (NAT_1.add_isNatural hi one_isNatural) d').symm) fun k hk => ?_
    rw [hlL] at hk; rw [constSeq_apply hk]
    have hkN := mem_seg_isNatural hk; have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hk
    by_cases hkeq : k = i +ᶜ FUNCT_3.one
    · subst hkeq
      have h42 := FINSEQ_1.th42 (FINSEQ_2.constSeq_isFinSequence hi d') d'
      rw [FINSEQ_2.constSeq_len hi d'] at h42; exact h42
    · have hkseg : k ∈ FINSEQ_1.Seg i := (FINSEQ_1.th1 hkN).mpr ⟨h1k, (NAT_1.th13 hkN hi).mp ⟨hkle, hkeq⟩⟩
      rw [(FINSEQ_1.def7 (FINSEQ_2.constSeq_isFinSequence hi d') (FINSEQ_1.singletonSeq_isFinSequence d')).2.1 _ ((constSeq_dom i d').symm ▸ hkseg),
          constSeq_apply hkseg]
  rw [hcat_const] at h10
  have hL_eq : FUNCOP_1.appliedRight F (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) d' =
      FUNCOP_1.applied F (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) (FINSEQ_2.constSeq (i +ᶜ FUNCT_3.one) d') := by
    rw [FUNCOP_1.def4, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hp.1 (FINSEQ_1.singletonSeq_isFinSequence d)),
        FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence d), singletonSeq_len d]; rfl
  have hR_eq : FUNCOP_1.appliedRight F p d' = FUNCOP_1.applied F p (FINSEQ_2.constSeq i d') := by
    rw [FUNCOP_1.def4, ← FINSEQ_1.def3 hp.1]; rfl
  rw [hL_eq, hR_eq]; exact h10

/-- `FINSEQOP:15` — `F[:](p ^ q, d9) = F[:](p, d9) ^ F[:](q, d9)`. -/
theorem th15 {D D' E F p q d' : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F (FINSEQ_1.concat p q) d' =
      FINSEQ_1.concat (FUNCOP_1.appliedRight F p d') (FUNCOP_1.appliedRight F q d') := by
  have hD' : D' ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d').mp (h0 ▸ hd')
  let i := FINSEQ_1.len p; let j := FINSEQ_1.len q
  have hi := FINSEQ_1.len_isNatural hp.1; have hj := FINSEQ_1.len_isNatural hq.1
  have h11 := th11 hD hD' hE hi hj hF ⟨hp, rfl⟩
    ⟨constSeq_isFinSequenceOf hi hd', FINSEQ_2.constSeq_len hi d'⟩ ⟨hq, rfl⟩
    ⟨constSeq_isFinSequenceOf hj hd', FINSEQ_2.constSeq_len hj d'⟩
  have hcat : FINSEQ_1.concat (FINSEQ_2.constSeq i d') (FINSEQ_2.constSeq j d') = FINSEQ_2.constSeq (i +ᶜ j) d' := by
    have hci := FINSEQ_2.constSeq_isFinSequence hi d'; have hcj := FINSEQ_2.constSeq_isFinSequence hj d'
    have hL := FINSEQ_1.concat_isFinSequence hci hcj
    have hR := FINSEQ_2.constSeq_isFinSequence (NAT_1.add_isNatural hi hj) d'
    have hlL : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_2.constSeq i d') (FINSEQ_2.constSeq j d')) = i +ᶜ j := by
      rw [FINSEQ_1.th22 hci hcj, FINSEQ_2.constSeq_len hi d', FINSEQ_2.constSeq_len hj d']
    refine finSeq_eq_of_len_apply hL hR (hlL.trans (FINSEQ_2.constSeq_len (NAT_1.add_isNatural hi hj) d').symm) fun k hk => ?_
    rw [hlL] at hk; rw [constSeq_apply hk]
    rcases FINSEQ_1.th25 hci hcj (mem_seg_isNatural hk) (by rw [← FINSEQ_1.def3 hL, hlL]; exact hk) with hk1 | ⟨n, _hnN, hn2, rfl⟩
    · rw [(FINSEQ_1.def7 hci hcj).2.1 _ hk1, constSeq_apply (constSeq_dom _ _ ▸ hk1)]
    · rw [(FINSEQ_1.def7 hci hcj).2.2 _ hn2, constSeq_apply (constSeq_dom _ _ ▸ hn2)]
  rw [hcat] at h11
  have hL_eq : FUNCOP_1.appliedRight F (FINSEQ_1.concat p q) d' = FUNCOP_1.applied F (FINSEQ_1.concat p q) (FINSEQ_2.constSeq (i +ᶜ j) d') := by
    rw [FUNCOP_1.def4, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hp.1 hq.1), FINSEQ_1.th22 hp.1 hq.1]; rfl
  have hR1 : FUNCOP_1.appliedRight F p d' = FUNCOP_1.applied F p (FINSEQ_2.constSeq i d') := by rw [FUNCOP_1.def4, ← FINSEQ_1.def3 hp.1]; rfl
  have hR2 : FUNCOP_1.appliedRight F q d' = FUNCOP_1.applied F q (FINSEQ_2.constSeq j d') := by rw [FUNCOP_1.def4, ← FINSEQ_1.def3 hq.1]; rfl
  rw [hL_eq, hR1, hR2]; exact h11

/-- `FINSEQOP:16` — `h * (i |-> d) = i |-> (h.d)`. -/
theorem th16 {D E h i d : TarskiSet.{u}} (hE : E ≠ ∅) (hd : d ∈ D) (hh : FUNCT_2.isFunctionOf h D E) :
    RELAT_1.comp (FINSEQ_2.constSeq i d) h = FINSEQ_2.constSeq i (FUNCT_1.apply h d) := by
  have hD : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ hd)
  refine funOf_eq hE (comp_funOf hD hE (constSeq_isFunctionOf hd) hh) (constSeq_isFunctionOf (funOf_apply_mem hE hh hd)) fun x hx => ?_
  rw [comp_apply_eq hD hE (constSeq_isFunctionOf hd) hh hx, constSeq_apply hx, constSeq_apply hx]

/-- `FINSEQOP:17` (`Th17`) — `F.:(i |-> d, i |-> d9) = i |-> F.(d, d9)`. -/
theorem th17 {D D' E F i d d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D) (hd' : d' ∈ D') :
    FUNCOP_1.applied F (FINSEQ_2.constSeq i d) (FINSEQ_2.constSeq i d') = FINSEQ_2.constSeq i (BINOP_1.apply2 F d d') :=
  th7 hF.1.1 (binOp_dom hE hF |>.symm ▸ ZFMISC_1.th87.mpr ⟨hd, hd'⟩)

/-- `FINSEQOP:18` — `F[;](d, i |-> d9) = i |-> F.(d, d9)`. -/
theorem th18 {D D' E F i d d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D) (hd' : d' ∈ D') :
    FUNCOP_1.appliedLeft F d (FINSEQ_2.constSeq i d') = FINSEQ_2.constSeq i (BINOP_1.apply2 F d d') := by
  rw [FUNCOP_1.def5, constSeq_dom i d']; exact th17 hE hF hd hd'

/-- `FINSEQOP:19` — `F[:](i |-> d, d9) = i |-> F.(d, d9)`. -/
theorem th19 {D D' E F i d d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F (FINSEQ_2.constSeq i d) d' = FINSEQ_2.constSeq i (BINOP_1.apply2 F d d') := by
  rw [FUNCOP_1.def4, constSeq_dom i d]; exact th17 hE hF hd hd'

/-- `FINSEQOP:20` — `F.:(i |-> d, T9) = F[;](d, T9)`. -/
theorem th20 {D' F i d T9 : TarskiSet.{u}} (hT9 : FINSEQ_2.isTupleOf i D' T9) :
    FUNCOP_1.applied F (FINSEQ_2.constSeq i d) T9 = FUNCOP_1.appliedLeft F d T9 := by
  rw [FUNCOP_1.def5, ← FINSEQ_1.def3 hT9.1.1, hT9.2]; rfl

/-- `FINSEQOP:21` — `F.:(T, i |-> d) = F[:](T, d)`. -/
theorem th21 {D F i T d : TarskiSet.{u}} (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.applied F T (FINSEQ_2.constSeq i d) = FUNCOP_1.appliedRight F T d := by
  rw [FUNCOP_1.def4, ← FINSEQ_1.def3 hT.1.1, hT.2]; rfl

/-- `FINSEQOP:22` — `F[;](d, T9) = F[;](d, id D9) * T9`. -/
theorem th22 {D D' E F i d T9 : TarskiSet.{u}} (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D) (hT9 : FINSEQ_2.isTupleOf i D' T9) :
    FUNCOP_1.appliedLeft F d T9 = RELAT_1.comp T9 (FUNCOP_1.appliedLeft F d (RELAT_1.id D')) := by
  have hfT9 := tuple_isFunctionOf hT9
  have hL := appliedLeft_isFunctionOf hD' hE hF hd hfT9
  have hR := comp_funOf hD' hE hfT9 (appliedLeft_isFunctionOf hD' hE hF hd (id_funOf D'))
  refine funOf_eq hE hL hR fun x hx => ?_
  rw [appliedLeft_apply_eq hD' hE hF hd hfT9 hx,
      comp_apply_eq hD' hE hfT9 (appliedLeft_isFunctionOf hD' hE hF hd (id_funOf D')) hx,
      appliedLeft_apply_eq hD' hE hF hd (id_funOf D') (funOf_apply_mem hD' hfT9 hx),
      FUNCT_1.th18 (funOf_apply_mem hD' hfT9 hx)]

/-- `FINSEQOP:23` — `F[:](T, d) = F[:](id D, d) * T`. -/
theorem th23 {D D' E F i T d' : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hT : FINSEQ_2.isTupleOf i D T) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F T d' = RELAT_1.comp T (FUNCOP_1.appliedRight F (RELAT_1.id D) d') := by
  have hfT := tuple_isFunctionOf hT
  have hL := appliedRight_isFunctionOf hD hE hF hfT hd'
  have hR := comp_funOf hD hE hfT (appliedRight_isFunctionOf hD hE hF (id_funOf D) hd')
  refine funOf_eq hE hL hR fun x hx => ?_
  rw [appliedRight_apply_eq hD hE hF hfT hd' hx,
      comp_apply_eq hD hE hfT (appliedRight_isFunctionOf hD hE hF (id_funOf D) hd') hx,
      appliedRight_apply_eq hD hE hF (id_funOf D) hd' (funOf_apply_mem hD hfT hx),
      FUNCT_1.th18 (funOf_apply_mem hD hfT hx)]

/-! ## Associativity, Commutativity, Distributivity, Homomorphisms, Unity (`th24`–`th58`) -/

/-- `FINSEQOP:24` (`Th24`) — `F` associative ⇒ `F[;](d, id D) * F.:(f, f9) = F.:(F[;](d, id D) * f, f9)`. -/
theorem th24 {C D F d f f9 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd : d ∈ D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D) :
    RELAT_1.comp (FUNCOP_1.applied F f f9) (FUNCOP_1.appliedLeft F d (RELAT_1.id D)) =
      FUNCOP_1.applied F (RELAT_1.comp f (FUNCOP_1.appliedLeft F d (RELAT_1.id D))) f9 := by
  have hLd := appliedLeft_isFunctionOf hD hD hF hd (id_funOf D)
  have hL := comp_funOf hD hD (applied_isFunctionOf hD hD hD hF hf hf9) hLd
  have hR := applied_isFunctionOf hD hD hD hF (comp_funOf hD hD hf hLd) hf9
  refine funOf_eq hD hL hR fun x hx => ?_
  have hfx := funOf_apply_mem hD hf hx; have hf9x := funOf_apply_mem hD hf9 hx
  rw [comp_apply_eq hD hD (applied_isFunctionOf hD hD hD hF hf hf9) hLd hx,
      applied_apply_eq hD hD hD hF hf hf9 hx,
      appliedLeft_apply_eq hD hD hF hd (id_funOf D) (binOp_apply2_mem hD hF hfx hf9x),
      FUNCT_1.th18 (binOp_apply2_mem hD hF hfx hf9x),
      applied_apply_eq hD hD hD hF (comp_funOf hD hD hf hLd) hf9 hx,
      comp_apply_eq hD hD hf hLd hx,
      appliedLeft_apply_eq hD hD hF hd (id_funOf D) hfx, FUNCT_1.th18 hfx]
  exact hass d _ _ (el hD hd) (el hD hfx) (el hD hf9x)

/-- `FINSEQOP:25` (`Th25`) — `F` associative ⇒ `F[:](id D, d) * F.:(f, f9) = F.:(f, F[:](id D, d) * f9)`. -/
theorem th25 {C D F d f f9 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd : d ∈ D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D) :
    RELAT_1.comp (FUNCOP_1.applied F f f9) (FUNCOP_1.appliedRight F (RELAT_1.id D) d) =
      FUNCOP_1.applied F f (RELAT_1.comp f9 (FUNCOP_1.appliedRight F (RELAT_1.id D) d)) := by
  have hRd := appliedRight_isFunctionOf hD hD hF (id_funOf D) hd
  have hL := comp_funOf hD hD (applied_isFunctionOf hD hD hD hF hf hf9) hRd
  have hR := applied_isFunctionOf hD hD hD hF hf (comp_funOf hD hD hf9 hRd)
  refine funOf_eq hD hL hR fun x hx => ?_
  have hfx := funOf_apply_mem hD hf hx; have hf9x := funOf_apply_mem hD hf9 hx
  rw [comp_apply_eq hD hD (applied_isFunctionOf hD hD hD hF hf hf9) hRd hx,
      applied_apply_eq hD hD hD hF hf hf9 hx,
      appliedRight_apply_eq hD hD hF (id_funOf D) hd (binOp_apply2_mem hD hF hfx hf9x),
      FUNCT_1.th18 (binOp_apply2_mem hD hF hfx hf9x),
      applied_apply_eq hD hD hD hF hf (comp_funOf hD hD hf9 hRd) hx,
      comp_apply_eq hD hD hf9 hRd hx,
      appliedRight_apply_eq hD hD hF (id_funOf D) hd hf9x, FUNCT_1.th18 hf9x]
  exact (hass _ _ d (el hD hfx) (el hD hf9x) (el hD hd)).symm

/-- `FINSEQOP:26` — Tuple version of `Th24`. -/
theorem th26 {D F i d T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd : d ∈ D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    RELAT_1.comp (FUNCOP_1.applied F T1 T2) (FUNCOP_1.appliedLeft F d (RELAT_1.id D)) =
      FUNCOP_1.applied F (RELAT_1.comp T1 (FUNCOP_1.appliedLeft F d (RELAT_1.id D))) T2 :=
  th24 hD hF hass hd (tuple_isFunctionOf h1) (tuple_isFunctionOf h2)

/-- `FINSEQOP:27` — Tuple version of `Th25`. -/
theorem th27 {D F i d T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd : d ∈ D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    RELAT_1.comp (FUNCOP_1.applied F T1 T2) (FUNCOP_1.appliedRight F (RELAT_1.id D) d) =
      FUNCOP_1.applied F T1 (RELAT_1.comp T2 (FUNCOP_1.appliedRight F (RELAT_1.id D) d)) :=
  th25 hD hF hass hd (tuple_isFunctionOf h1) (tuple_isFunctionOf h2)

/-- `FINSEQOP:28` — `F` associative ⇒ `F.:(F.:(T1, T2), T3) = F.:(T1, F.:(T2, T3))`. -/
theorem th28 {D F i T1 T2 T3 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) (h3 : FINSEQ_2.isTupleOf i D T3) :
    FUNCOP_1.applied F (FUNCOP_1.applied F T1 T2) T3 = FUNCOP_1.applied F T1 (FUNCOP_1.applied F T2 T3) := by
  have hf1 := tuple_isFunctionOf h1; have hf2 := tuple_isFunctionOf h2; have hf3 := tuple_isFunctionOf h3
  have h12 := applied_isFunctionOf hD hD hD hF hf1 hf2; have h23 := applied_isFunctionOf hD hD hD hF hf2 hf3
  refine funOf_eq hD (applied_isFunctionOf hD hD hD hF h12 hf3) (applied_isFunctionOf hD hD hD hF hf1 h23) fun x hx => ?_
  rw [applied_apply_eq hD hD hD hF h12 hf3 hx, applied_apply_eq hD hD hD hF hf1 hf2 hx,
      applied_apply_eq hD hD hD hF hf1 h23 hx, applied_apply_eq hD hD hD hF hf2 hf3 hx]
  exact (hass _ _ _ (el hD (funOf_apply_mem hD hf1 hx)) (el hD (funOf_apply_mem hD hf2 hx)) (el hD (funOf_apply_mem hD hf3 hx))).symm

/-- `FINSEQOP:29` — `F` associative ⇒ `F[:](F[;](d1, T), d2) = F[;](d1, F[:](T, d2))`. -/
theorem th29 {D F i d1 d2 T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedRight F (FUNCOP_1.appliedLeft F d1 T) d2 = FUNCOP_1.appliedLeft F d1 (FUNCOP_1.appliedRight F T d2) := by
  have hfT := tuple_isFunctionOf hT
  have hLT := appliedLeft_isFunctionOf hD hD hF hd1 hfT; have hRT := appliedRight_isFunctionOf hD hD hF hfT hd2
  refine funOf_eq hD (appliedRight_isFunctionOf hD hD hF hLT hd2) (appliedLeft_isFunctionOf hD hD hF hd1 hRT) fun x hx => ?_
  rw [appliedRight_apply_eq hD hD hF hLT hd2 hx, appliedLeft_apply_eq hD hD hF hd1 hfT hx,
      appliedLeft_apply_eq hD hD hF hd1 hRT hx, appliedRight_apply_eq hD hD hF hfT hd2 hx]
  exact (hass _ _ _ (el hD hd1) (el hD (funOf_apply_mem hD hfT hx)) (el hD hd2)).symm

/-- `FINSEQOP:30` — `F` associative ⇒ `F.:(F[:](T1, d), T2) = F.:(T1, F[;](d, T2))`. -/
theorem th30 {D F i d T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd : d ∈ D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    FUNCOP_1.applied F (FUNCOP_1.appliedRight F T1 d) T2 = FUNCOP_1.applied F T1 (FUNCOP_1.appliedLeft F d T2) := by
  have hf1 := tuple_isFunctionOf h1; have hf2 := tuple_isFunctionOf h2
  have hR1 := appliedRight_isFunctionOf hD hD hF hf1 hd; have hL2 := appliedLeft_isFunctionOf hD hD hF hd hf2
  refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hR1 hf2) (applied_isFunctionOf hD hD hD hF hf1 hL2) fun x hx => ?_
  rw [applied_apply_eq hD hD hD hF hR1 hf2 hx, appliedRight_apply_eq hD hD hF hf1 hd hx,
      applied_apply_eq hD hD hD hF hf1 hL2 hx, appliedLeft_apply_eq hD hD hF hd hf2 hx]
  exact (hass _ _ _ (el hD (funOf_apply_mem hD hf1 hx)) (el hD hd) (el hD (funOf_apply_mem hD hf2 hx))).symm

/-- `FINSEQOP:31` — `F` associative ⇒ `F[;](F.(d1, d2), T) = F[;](d1, F[;](d2, T))`. -/
theorem th31 {D F i d1 d2 T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedLeft F (BINOP_1.apply2 F d1 d2) T = FUNCOP_1.appliedLeft F d1 (FUNCOP_1.appliedLeft F d2 T) := by
  have hfT := tuple_isFunctionOf hT; have h12 := binOp_apply2_mem hD hF hd1 hd2
  have hL2 := appliedLeft_isFunctionOf hD hD hF hd2 hfT
  refine funOf_eq hD (appliedLeft_isFunctionOf hD hD hF h12 hfT) (appliedLeft_isFunctionOf hD hD hF hd1 hL2) fun x hx => ?_
  rw [appliedLeft_apply_eq hD hD hF h12 hfT hx, appliedLeft_apply_eq hD hD hF hd1 hL2 hx, appliedLeft_apply_eq hD hD hF hd2 hfT hx]
  exact (hass _ _ _ (el hD hd1) (el hD hd2) (el hD (funOf_apply_mem hD hfT hx))).symm

/-- `FINSEQOP:32` — `F` associative ⇒ `F[:](T, F.(d1, d2)) = F[:](F[:](T, d1), d2)`. -/
theorem th32 {D F i d1 d2 T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedRight F T (BINOP_1.apply2 F d1 d2) = FUNCOP_1.appliedRight F (FUNCOP_1.appliedRight F T d1) d2 := by
  have hfT := tuple_isFunctionOf hT; have h12 := binOp_apply2_mem hD hF hd1 hd2
  have hR1 := appliedRight_isFunctionOf hD hD hF hfT hd1
  refine funOf_eq hD (appliedRight_isFunctionOf hD hD hF hfT h12) (appliedRight_isFunctionOf hD hD hF hR1 hd2) fun x hx => ?_
  rw [appliedRight_apply_eq hD hD hF hfT h12 hx, appliedRight_apply_eq hD hD hF hR1 hd2 hx, appliedRight_apply_eq hD hD hF hfT hd1 hx]
  exact hass _ _ _ (el hD (funOf_apply_mem hD hfT hx)) (el hD hd1) (el hD hd2)

/-- `FINSEQOP:33` — `F` commutative ⇒ `F.:(T1, T2) = F.:(T2, T1)`. -/
theorem th33 {D F i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hcomm : BINOP_1.isCommutative F D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    FUNCOP_1.applied F T1 T2 = FUNCOP_1.applied F T2 T1 := by
  have hf1 := tuple_isFunctionOf h1; have hf2 := tuple_isFunctionOf h2
  refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hf1 hf2) (applied_isFunctionOf hD hD hD hF hf2 hf1) fun x hx => ?_
  rw [applied_apply_eq hD hD hD hF hf1 hf2 hx, applied_apply_eq hD hD hD hF hf2 hf1 hx]
  exact hcomm _ _ (el hD (funOf_apply_mem hD hf1 hx)) (el hD (funOf_apply_mem hD hf2 hx))

/-- `FINSEQOP:34` — `F` commutative ⇒ `F[;](d, T) = F[:](T, d)`. -/
theorem th34 {D F i d T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hcomm : BINOP_1.isCommutative F D) (hd : d ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedLeft F d T = FUNCOP_1.appliedRight F T d := by
  have hfT := tuple_isFunctionOf hT
  refine funOf_eq hD (appliedLeft_isFunctionOf hD hD hF hd hfT) (appliedRight_isFunctionOf hD hD hF hfT hd) fun x hx => ?_
  rw [appliedLeft_apply_eq hD hD hF hd hfT hx, appliedRight_apply_eq hD hD hF hfT hd hx]
  exact hcomm _ _ (el hD hd) (el hD (funOf_apply_mem hD hfT hx))

/-- `FINSEQOP:35` (`Th35`) — `F` distributive wrt `G` ⇒ `F[;](G.(d1, d2), f) = G.:(F[;](d1, f), F[;](d2, f))`. -/
theorem th35 {C D F G d1 d2 f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt F G D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.appliedLeft F (BINOP_1.apply2 G d1 d2) f =
      FUNCOP_1.applied G (FUNCOP_1.appliedLeft F d1 f) (FUNCOP_1.appliedLeft F d2 f) := by
  have h12 := binOp_apply2_mem hD hG hd1 hd2
  have hL1 := appliedLeft_isFunctionOf hD hD hF hd1 hf; have hL2 := appliedLeft_isFunctionOf hD hD hF hd2 hf
  refine funOf_eq hD (appliedLeft_isFunctionOf hD hD hF h12 hf) (applied_isFunctionOf hD hD hD hG hL1 hL2) fun x hx => ?_
  rw [appliedLeft_apply_eq hD hD hF h12 hf hx, applied_apply_eq hD hD hD hG hL1 hL2 hx,
      appliedLeft_apply_eq hD hD hF hd1 hf hx, appliedLeft_apply_eq hD hD hF hd2 hf hx]
  exact hdist.2 d1 d2 _ (el hD hd1) (el hD hd2) (el hD (funOf_apply_mem hD hf hx))

/-- `FINSEQOP:36` (`Th36`) — `F` distributive wrt `G` ⇒ `F[:](f, G.(d1, d2)) = G.:(F[:](f, d1), F[:](f, d2))`. -/
theorem th36 {C D F G d1 d2 f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt F G D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.appliedRight F f (BINOP_1.apply2 G d1 d2) =
      FUNCOP_1.applied G (FUNCOP_1.appliedRight F f d1) (FUNCOP_1.appliedRight F f d2) := by
  have h12 := binOp_apply2_mem hD hG hd1 hd2
  have hR1 := appliedRight_isFunctionOf hD hD hF hf hd1; have hR2 := appliedRight_isFunctionOf hD hD hF hf hd2
  refine funOf_eq hD (appliedRight_isFunctionOf hD hD hF hf h12) (applied_isFunctionOf hD hD hD hG hR1 hR2) fun x hx => ?_
  rw [appliedRight_apply_eq hD hD hF hf h12 hx, applied_apply_eq hD hD hD hG hR1 hR2 hx,
      appliedRight_apply_eq hD hD hF hf hd1 hx, appliedRight_apply_eq hD hD hF hf hd2 hx]
  exact hdist.1 _ d1 d2 (el hD (funOf_apply_mem hD hf hx)) (el hD hd1) (el hD hd2)

/-- `FINSEQOP:37` (`Th37`) — Homomorphism `h` preserves `F.:(f, f9)`. -/
theorem th37 {C D E F H h f f9 : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D) :
    RELAT_1.comp (FUNCOP_1.applied F f f9) h = FUNCOP_1.applied H (RELAT_1.comp f h) (RELAT_1.comp f9 h) := by
  have hL := comp_funOf hD hE (applied_isFunctionOf hD hD hD hF hf hf9) hh
  have hR := applied_isFunctionOf hE hE hE hH (comp_funOf hD hE hf hh) (comp_funOf hD hE hf9 hh)
  refine funOf_eq hE hL hR fun x hx => ?_
  rw [comp_apply_eq hD hE (applied_isFunctionOf hD hD hD hF hf hf9) hh hx,
      applied_apply_eq hD hD hD hF hf hf9 hx,
      applied_apply_eq hE hE hE hH (comp_funOf hD hE hf hh) (comp_funOf hD hE hf9 hh) hx,
      comp_apply_eq hD hE hf hh hx, comp_apply_eq hD hE hf9 hh hx]
  exact hhom _ _ (funOf_apply_mem hD hf hx) (funOf_apply_mem hD hf9 hx)

/-- `FINSEQOP:38` (`Th38`) — Homomorphism `h` preserves `F[;](d, f)`. -/
theorem th38 {C D E F H h d f : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) :
    RELAT_1.comp (FUNCOP_1.appliedLeft F d f) h = FUNCOP_1.appliedLeft H (FUNCT_1.apply h d) (RELAT_1.comp f h) := by
  have hL := comp_funOf hD hE (appliedLeft_isFunctionOf hD hD hF hd hf) hh
  have hR := appliedLeft_isFunctionOf hE hE hH (funOf_apply_mem hE hh hd) (comp_funOf hD hE hf hh)
  refine funOf_eq hE hL hR fun x hx => ?_
  rw [comp_apply_eq hD hE (appliedLeft_isFunctionOf hD hD hF hd hf) hh hx,
      appliedLeft_apply_eq hD hD hF hd hf hx,
      appliedLeft_apply_eq hE hE hH (funOf_apply_mem hE hh hd) (comp_funOf hD hE hf hh) hx,
      comp_apply_eq hD hE hf hh hx]
  exact hhom _ _ hd (funOf_apply_mem hD hf hx)

/-- `FINSEQOP:39` (`Th39`) — Homomorphism `h` preserves `F[:](f, d)`. -/
theorem th39 {C D E F H h d f : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) :
    RELAT_1.comp (FUNCOP_1.appliedRight F f d) h = FUNCOP_1.appliedRight H (RELAT_1.comp f h) (FUNCT_1.apply h d) := by
  have hL := comp_funOf hD hE (appliedRight_isFunctionOf hD hD hF hf hd) hh
  have hR := appliedRight_isFunctionOf hE hE hH (comp_funOf hD hE hf hh) (funOf_apply_mem hE hh hd)
  refine funOf_eq hE hL hR fun x hx => ?_
  rw [comp_apply_eq hD hE (appliedRight_isFunctionOf hD hD hF hf hd) hh hx,
      appliedRight_apply_eq hD hD hF hf hd hx,
      appliedRight_apply_eq hE hE hH (comp_funOf hD hE hf hh) (funOf_apply_mem hE hh hd) hx,
      comp_apply_eq hD hE hf hh hx]
  exact hhom _ _ (funOf_apply_mem hD hf hx) hd

/-- `FINSEQOP:40` — `u` distributive wrt `F` ⇒ `u * F.:(f, f9) = F.:(u * f, u * f9)`. -/
theorem th40 {C D F u f f9 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D) :
    RELAT_1.comp (FUNCOP_1.applied F f f9) u = FUNCOP_1.applied F (RELAT_1.comp f u) (RELAT_1.comp f9 u) :=
  th37 hD hD hF hF hu (fun d1 d2 h1 h2 => hdist d1 d2 (el hD h1) (el hD h2)) hf hf9

/-- `FINSEQOP:41` — `u` distributive wrt `F` ⇒ `u * F[;](d, f) = F[;](u.d, u * f)`. -/
theorem th41 {C D F u d f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) :
    RELAT_1.comp (FUNCOP_1.appliedLeft F d f) u = FUNCOP_1.appliedLeft F (FUNCT_1.apply u d) (RELAT_1.comp f u) :=
  th38 hD hD hF hF hu (fun d1 d2 h1 h2 => hdist d1 d2 (el hD h1) (el hD h2)) hd hf

/-- `FINSEQOP:42` — `u` distributive wrt `F` ⇒ `u * F[:](f, d) = F[:](u * f, u.d)`. -/
theorem th42 {C D F u d f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) :
    RELAT_1.comp (FUNCOP_1.appliedRight F f d) u = FUNCOP_1.appliedRight F (RELAT_1.comp f u) (FUNCT_1.apply u d) :=
  th39 hD hD hF hF hu (fun d1 d2 h1 h2 => hdist d1 d2 (el hD h1) (el hD h2)) hd hf

/-- `FINSEQOP:43` (`Th43`) — `F` having a unity ⇒ `F.:(C --> e, f) = f ∧ F.:(f, C --> e) = f`. -/
theorem th43 {C D F f : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.applied F (FUNCOP_1.mapsTo C (SETWISEO.unity F D)) f = f ∧
    FUNCOP_1.applied F f (FUNCOP_1.mapsTo C (SETWISEO.unity F D)) = f := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have hsp := SETWISEO.unity_spec hu
  have hce := FUNCOP_1.th45 C D _ he
  constructor
  · refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hce hf) hf fun x hx => ?_
    rw [applied_apply_eq hD hD hD hF hce hf hx, FUNCOP_1.th7 hx]
    exact hsp.1 _ (el hD (funOf_apply_mem hD hf hx))
  · refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hf hce) hf fun x hx => ?_
    rw [applied_apply_eq hD hD hD hF hf hce hx, FUNCOP_1.th7 hx]
    exact hsp.2 _ (el hD (funOf_apply_mem hD hf hx))

/-- `FINSEQOP:44` (`Th44`) — `F` having a unity ⇒ `F[;](e, f) = f`. -/
theorem th44 {C D F f : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.appliedLeft F (SETWISEO.unity F D) f = f := by
  rw [FUNCOP_1.def5, funOf_dom hD hf]; exact (th43 hD hF hu hf).1

/-- `FINSEQOP:45` (`Th45`) — `F` having a unity ⇒ `F[:](f, e) = f`. -/
theorem th45 {C D F f : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.appliedRight F f (SETWISEO.unity F D) = f := by
  rw [FUNCOP_1.def4, funOf_dom hD hf]; exact (th43 hD hF hu hf).2

/-- `FINSEQOP:46` — Tuple version of `Th35`. -/
theorem th46 {D F G i d1 d2 T : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt F G D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedLeft F (BINOP_1.apply2 G d1 d2) T =
      FUNCOP_1.applied G (FUNCOP_1.appliedLeft F d1 T) (FUNCOP_1.appliedLeft F d2 T) :=
  th35 hD hF hG hdist hd1 hd2 (tuple_isFunctionOf hT)

/-- `FINSEQOP:47` — Tuple version of `Th36`. -/
theorem th47 {D F G i d1 d2 T : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt F G D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedRight F T (BINOP_1.apply2 G d1 d2) =
      FUNCOP_1.applied G (FUNCOP_1.appliedRight F T d1) (FUNCOP_1.appliedRight F T d2) :=
  th36 hD hF hG hdist hd1 hd2 (tuple_isFunctionOf hT)

/-- `FINSEQOP:48` (`Th48`) — Tuple version of `Th37`. -/
theorem th48 {D E F H h i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    RELAT_1.comp (FUNCOP_1.applied F T1 T2) h = FUNCOP_1.applied H (RELAT_1.comp T1 h) (RELAT_1.comp T2 h) :=
  th37 hD hE hF hH hh hhom (tuple_isFunctionOf h1) (tuple_isFunctionOf h2)

/-- `FINSEQOP:49` (`Th49`) — Tuple version of `Th38`. -/
theorem th49 {D E F H h i d T : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (hd : d ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    RELAT_1.comp (FUNCOP_1.appliedLeft F d T) h = FUNCOP_1.appliedLeft H (FUNCT_1.apply h d) (RELAT_1.comp T h) :=
  th38 hD hE hF hH hh hhom hd (tuple_isFunctionOf hT)

/-- `FINSEQOP:50` (`Th50`) — Tuple version of `Th39`. -/
theorem th50 {D E F H h i d T : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E) (hh : FUNCT_2.isFunctionOf h D E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D → FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) = BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2))
    (hd : d ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    RELAT_1.comp (FUNCOP_1.appliedRight F T d) h = FUNCOP_1.appliedRight H (RELAT_1.comp T h) (FUNCT_1.apply h d) :=
  th39 hD hE hF hH hh hhom hd (tuple_isFunctionOf hT)

/-- `FINSEQOP:51` — Tuple version of `Th40`. -/
theorem th51 {D F u i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    RELAT_1.comp (FUNCOP_1.applied F T1 T2) u = FUNCOP_1.applied F (RELAT_1.comp T1 u) (RELAT_1.comp T2 u) :=
  th40 hD hF hu hdist (tuple_isFunctionOf h1) (tuple_isFunctionOf h2)

/-- `FINSEQOP:52` — Tuple version of `Th41`. -/
theorem th52 {D F u i d T : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (hd : d ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    RELAT_1.comp (FUNCOP_1.appliedLeft F d T) u = FUNCOP_1.appliedLeft F (FUNCT_1.apply u d) (RELAT_1.comp T u) :=
  th41 hD hF hu hdist hd (tuple_isFunctionOf hT)

/-- `FINSEQOP:53` — Tuple version of `Th42`. -/
theorem th53 {D F u i d T : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu : BINOP_1.isUnOp u D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D)
    (hd : d ∈ D) (hT : FINSEQ_2.isTupleOf i D T) :
    RELAT_1.comp (FUNCOP_1.appliedRight F T d) u = FUNCOP_1.appliedRight F (RELAT_1.comp T u) (FUNCT_1.apply u d) :=
  th42 hD hF hu hdist hd (tuple_isFunctionOf hT)

/-- `FINSEQOP:54` — `G` distributive wrt `F` ∧ `u = G[;](d, id D)` ⇒ `u` distributive wrt `F`. -/
theorem th54 {D F G u d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hd : d ∈ D) (hu : u = FUNCOP_1.appliedLeft G d (RELAT_1.id D)) :
    BINOP_1.is_unOp_distributive_wrt u F D := by
  subst hu; intro d1 d2 hd1 hd2
  have hd1' := mem_of_el hD hd1; have hd2' := mem_of_el hD hd2
  have h12 := binOp_apply2_mem hD hF hd1' hd2'
  rw [appliedLeft_apply_eq hD hD hG hd (id_funOf D) h12, FUNCT_1.th18 h12,
      appliedLeft_apply_eq hD hD hG hd (id_funOf D) hd1', FUNCT_1.th18 hd1',
      appliedLeft_apply_eq hD hD hG hd (id_funOf D) hd2', FUNCT_1.th18 hd2']
  exact hdist.1 d d1 d2 (el hD hd) hd1 hd2

/-- `FINSEQOP:55` — `G` distributive wrt `F` ∧ `u = G[:](id D, d)` ⇒ `u` distributive wrt `F`. -/
theorem th55 {D F G u d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hd : d ∈ D) (hu : u = FUNCOP_1.appliedRight G (RELAT_1.id D) d) :
    BINOP_1.is_unOp_distributive_wrt u F D := by
  subst hu; intro d1 d2 hd1 hd2
  have hd1' := mem_of_el hD hd1; have hd2' := mem_of_el hD hd2
  have h12 := binOp_apply2_mem hD hF hd1' hd2'
  rw [appliedRight_apply_eq hD hD hG (id_funOf D) hd h12, FUNCT_1.th18 h12,
      appliedRight_apply_eq hD hD hG (id_funOf D) hd hd1', FUNCT_1.th18 hd1',
      appliedRight_apply_eq hD hD hG (id_funOf D) hd hd2', FUNCT_1.th18 hd2']
  exact hdist.2 d1 d2 d hd1 hd2 (el hD hd)

/-- `FINSEQOP:56` — Tuple version of `Th43`. -/
theorem th56 {D F i T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.applied F (FINSEQ_2.constSeq i (SETWISEO.unity F D)) T = T ∧
    FUNCOP_1.applied F T (FINSEQ_2.constSeq i (SETWISEO.unity F D)) = T :=
  th43 hD hF hu (tuple_isFunctionOf hT)

/-- `FINSEQOP:57` — Tuple version of `Th44`. -/
theorem th57 {D F i T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedLeft F (SETWISEO.unity F D) T = T :=
  th44 hD hF hu (tuple_isFunctionOf hT)

/-- `FINSEQOP:58` — Tuple version of `Th45`. -/
theorem th58 {D F i T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedRight F T (SETWISEO.unity F D) = T :=
  th45 hD hF hu (tuple_isFunctionOf hT)

/-! ## Inverse Operators (`def1`–`def3`, `th59`–`th76`) -/

/-- `FINSEQOP:def 1` — `u is_an_inverseOp_wrt F`. -/
def isInverseOpWrt (D u F : TarskiSet.{u}) : Prop :=
  ∀ d, d ∈ D → BINOP_1.apply2 F d (FUNCT_1.apply u d) = SETWISEO.unity F D ∧
               BINOP_1.apply2 F (FUNCT_1.apply u d) d = SETWISEO.unity F D

/-- `FINSEQOP:def 2` — `F is having_an_inverseOp`. -/
def isHavingAnInverseOp (D F : TarskiSet.{u}) : Prop :=
  ∃ u, BINOP_1.isUnOp u D ∧ isInverseOpWrt D u F

theorem inverseOp_unique {D F u1 u2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (_hF : BINOP_1.isBinOp F D) (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hu1 : BINOP_1.isUnOp u1 D) (hu2 : BINOP_1.isUnOp u2 D)
    (hi1 : isInverseOpWrt D u1 F) (hi2 : isInverseOpWrt D u2 F) : u1 = u2 := by
  have hsp := SETWISEO.unity_spec hu
  refine funOf_eq hD hu1 hu2 fun d hd => ?_
  have h1d := funOf_apply_mem hD hu1 hd; have h2d := funOf_apply_mem hD hu2 hd
  calc FUNCT_1.apply u1 d
      = BINOP_1.apply2 F (FUNCT_1.apply u1 d) (SETWISEO.unity F D) := (hsp.2 _ (el hD h1d)).symm
    _ = BINOP_1.apply2 F (FUNCT_1.apply u1 d) (BINOP_1.apply2 F d (FUNCT_1.apply u2 d)) := by rw [(hi2 d hd).1]
    _ = BINOP_1.apply2 F (BINOP_1.apply2 F (FUNCT_1.apply u1 d) d) (FUNCT_1.apply u2 d) := hass _ _ _ (el hD h1d) (el hD hd) (el hD h2d)
    _ = BINOP_1.apply2 F (SETWISEO.unity F D) (FUNCT_1.apply u2 d) := by rw [(hi1 d hd).2]
    _ = FUNCT_1.apply u2 d := hsp.1 _ (el hD h2d)

/-- `FINSEQOP:def 3` — `the_inverseOp_wrt F`. -/
noncomputable def theInverseOpWrt (D F : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (isHavingAnInverseOp D F)
  if h : isHavingAnInverseOp D F then Classical.choose h else ∅

theorem theInverseOpWrt_isUnOp {D F : TarskiSet.{u}} (hinv : isHavingAnInverseOp D F) :
    BINOP_1.isUnOp (theInverseOpWrt D F) D := by
  unfold theInverseOpWrt; rw [dite_eq_left hinv]; exact (Classical.choose_spec hinv).1

theorem theInverseOpWrt_spec {D F : TarskiSet.{u}} (hinv : isHavingAnInverseOp D F) :
    isInverseOpWrt D (theInverseOpWrt D F) F := by
  unfold theInverseOpWrt; rw [dite_eq_left hinv]; exact (Classical.choose_spec hinv).2

/-- `FINSEQOP:def 3` characterization. -/
theorem def3 {D F u : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) (huf : BINOP_1.isUnOp u D) :
    u = theInverseOpWrt D F ↔ isInverseOpWrt D u F :=
  ⟨fun h => h ▸ theInverseOpWrt_spec hinv,
   fun h => inverseOp_unique hD hF hu hass huf (theInverseOpWrt_isUnOp hinv) h (theInverseOpWrt_spec hinv)⟩

/-- `FINSEQOP:59` (`Th59`) — `F.(u.d, d) = e ∧ F.(d, u.d) = e` for `u = the_inverseOp_wrt F`. -/
theorem th59 {D F d : TarskiSet.{u}} (hinv : isHavingAnInverseOp D F) (hd : d ∈ D) :
    BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d) d = SETWISEO.unity F D ∧
    BINOP_1.apply2 F d (FUNCT_1.apply (theInverseOpWrt D F) d) = SETWISEO.unity F D :=
  ⟨(theInverseOpWrt_spec hinv d hd).2, (theInverseOpWrt_spec hinv d hd).1⟩

/-- `FINSEQOP:60` (`Th60`) — `F.(d1, d2) = e → d1 = u.d2 ∧ u.d1 = d2`. -/
theorem th60 {D F d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (_hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (heq : BINOP_1.apply2 F d1 d2 = SETWISEO.unity F D) :
    d1 = FUNCT_1.apply (theInverseOpWrt D F) d2 ∧ FUNCT_1.apply (theInverseOpWrt D F) d1 = d2 := by
  have hsp := SETWISEO.unity_spec hu
  have huf := theInverseOpWrt_isUnOp hinv
  have hu1 := funOf_apply_mem hD huf hd1; have hu2 := funOf_apply_mem hD huf hd2
  constructor
  · calc d1 = BINOP_1.apply2 F d1 (SETWISEO.unity F D) := (hsp.2 _ (el hD hd1)).symm
      _ = BINOP_1.apply2 F d1 (BINOP_1.apply2 F d2 (FUNCT_1.apply (theInverseOpWrt D F) d2)) := by rw [(th59 hinv hd2).2]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) (FUNCT_1.apply (theInverseOpWrt D F) d2) := hass _ _ _ (el hD hd1) (el hD hd2) (el hD hu2)
      _ = BINOP_1.apply2 F (SETWISEO.unity F D) (FUNCT_1.apply (theInverseOpWrt D F) d2) := by rw [heq]
      _ = FUNCT_1.apply (theInverseOpWrt D F) d2 := hsp.1 _ (el hD hu2)
  · calc FUNCT_1.apply (theInverseOpWrt D F) d1
        = BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) (SETWISEO.unity F D) := (hsp.2 _ (el hD hu1)).symm
      _ = BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) (BINOP_1.apply2 F d1 d2) := by rw [heq]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) d1) d2 := hass _ _ _ (el hD hu1) (el hD hd1) (el hD hd2)
      _ = BINOP_1.apply2 F (SETWISEO.unity F D) d2 := by rw [(th59 hinv hd1).1]
      _ = d2 := hsp.1 _ (el hD hd2)

/-- `FINSEQOP:61` (`Th61`) — `(the_inverseOp_wrt F).(the_unity_wrt F) = the_unity_wrt F`. -/
theorem th61 {D F : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) :
    FUNCT_1.apply (theInverseOpWrt D F) (SETWISEO.unity F D) = SETWISEO.unity F D := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  exact (th60 hD hF hu hass hinv he he ((SETWISEO.unity_spec hu).1 _ (el hD he))).2

/-- `FINSEQOP:62` (`Th62`) — `u.(u.d) = d` for `u = the_inverseOp_wrt F`. -/
theorem th62 {D F d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) (hd : d ∈ D) :
    FUNCT_1.apply (theInverseOpWrt D F) (FUNCT_1.apply (theInverseOpWrt D F) d) = d := by
  have hud := funOf_apply_mem hD (theInverseOpWrt_isUnOp hinv) hd
  exact (th60 hD hF hu hass hinv hud hd (th59 hinv hd).1).2

/-- `FINSEQOP:63` (`Th63`) — In an abelian group, `the_inverseOp_wrt F` is distributive wrt `F`. -/
theorem th63 {D F : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hcomm : BINOP_1.isCommutative F D) (hinv : isHavingAnInverseOp D F) :
    BINOP_1.is_unOp_distributive_wrt (theInverseOpWrt D F) F D := by
  intro d1 d2 hd1e hd2e
  have hd1 := mem_of_el hD hd1e; have hd2 := mem_of_el hD hd2e
  have huf := theInverseOpWrt_isUnOp hinv
  have hu1 := funOf_apply_mem hD huf hd1; have hu2 := funOf_apply_mem hD huf hd2
  have h12 := binOp_apply2_mem hD hF hd1 hd2; have hu12 := binOp_apply2_mem hD hF hu1 hu2
  have hsp := SETWISEO.unity_spec hu
  have hprod : BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) (FUNCT_1.apply (theInverseOpWrt D F) d2)) = SETWISEO.unity F D := by
    calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) (FUNCT_1.apply (theInverseOpWrt D F) d2))
        = BINOP_1.apply2 F d1 (BINOP_1.apply2 F d2 (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d1) (FUNCT_1.apply (theInverseOpWrt D F) d2))) := (hass _ _ _ (el hD hd1) (el hD hd2) (el hD hu12)).symm
      _ = BINOP_1.apply2 F d1 (BINOP_1.apply2 F (BINOP_1.apply2 F d2 (FUNCT_1.apply (theInverseOpWrt D F) d2)) (FUNCT_1.apply (theInverseOpWrt D F) d1)) := by
            rw [hcomm _ _ (el hD hu1) (el hD hu2), hass _ _ _ (el hD hd2) (el hD hu2) (el hD hu1)]
      _ = BINOP_1.apply2 F d1 (FUNCT_1.apply (theInverseOpWrt D F) d1) := by rw [(th59 hinv hd2).2, hsp.1 _ (el hD hu1)]
      _ = SETWISEO.unity F D := (th59 hinv hd1).2
  exact (th60 hD hF hu hass hinv h12 hu12 hprod).2

/-- `FINSEQOP:64` (`Th64`) — Cancellation law: `F.(d, d1) = F.(d, d2) ∨ F.(d1, d) = F.(d2, d) → d1 = d2`. -/
theorem th64 {D F d d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (_hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) (hd : d ∈ D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (heq : BINOP_1.apply2 F d d1 = BINOP_1.apply2 F d d2 ∨ BINOP_1.apply2 F d1 d = BINOP_1.apply2 F d2 d) :
    d1 = d2 := by
  have hsp := SETWISEO.unity_spec hu
  have hud := funOf_apply_mem hD (theInverseOpWrt_isUnOp hinv) hd
  rcases heq with hL | hR
  · calc d1 = BINOP_1.apply2 F (SETWISEO.unity F D) d1 := (hsp.1 _ (el hD hd1)).symm
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d) d) d1 := by rw [(th59 hinv hd).1]
      _ = BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d) (BINOP_1.apply2 F d d1) := (hass _ _ _ (el hD hud) (el hD hd) (el hD hd1)).symm
      _ = BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d) (BINOP_1.apply2 F d d2) := by rw [hL]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d) d) d2 := hass _ _ _ (el hD hud) (el hD hd) (el hD hd2)
      _ = BINOP_1.apply2 F (SETWISEO.unity F D) d2 := by rw [(th59 hinv hd).1]
      _ = d2 := hsp.1 _ (el hD hd2)
  · calc d1 = BINOP_1.apply2 F d1 (SETWISEO.unity F D) := (hsp.2 _ (el hD hd1)).symm
      _ = BINOP_1.apply2 F d1 (BINOP_1.apply2 F d (FUNCT_1.apply (theInverseOpWrt D F) d)) := by rw [(th59 hinv hd).2]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d) (FUNCT_1.apply (theInverseOpWrt D F) d) := hass _ _ _ (el hD hd1) (el hD hd) (el hD hud)
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d2 d) (FUNCT_1.apply (theInverseOpWrt D F) d) := by rw [hR]
      _ = BINOP_1.apply2 F d2 (BINOP_1.apply2 F d (FUNCT_1.apply (theInverseOpWrt D F) d)) := (hass _ _ _ (el hD hd2) (el hD hd) (el hD hud)).symm
      _ = BINOP_1.apply2 F d2 (SETWISEO.unity F D) := by rw [(th59 hinv hd).2]
      _ = d2 := hsp.2 _ (el hD hd2)

/-- `FINSEQOP:65` (`Th65`) — `F.(d1, d2) = d2 ∨ F.(d2, d1) = d2 → d1 = the_unity_wrt F`. -/
theorem th65 {D F d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D)
    (hinv : isHavingAnInverseOp D F) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (heq : BINOP_1.apply2 F d1 d2 = d2 ∨ BINOP_1.apply2 F d2 d1 = d2) :
    d1 = SETWISEO.unity F D := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have hsp := SETWISEO.unity_spec hu
  rcases heq with hL | hR
  · exact th64 hD hF hu hass hinv hd2 hd1 he (Or.inr (hL.trans (hsp.1 _ (el hD hd2)).symm))
  · exact th64 hD hF hu hass hinv hd2 hd1 he (Or.inl (hR.trans (hsp.2 _ (el hD hd2)).symm))

/-- `FINSEQOP:66` (`Th66`) — Absorbing element: `G.(e, d) = e ∧ G.(d, e) = e` when `G` distributes over group `F`. -/
theorem th66 {D F G e : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) (heq : e = SETWISEO.unity F D) :
    ∀ d, d ∈ D → BINOP_1.apply2 G e d = e ∧ BINOP_1.apply2 G d e = e := by
  subst heq
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have hsp := SETWISEO.unity_spec hu
  intro d hd
  have hed := binOp_apply2_mem hD hG he hd; have hde := binOp_apply2_mem hD hG hd he
  constructor
  · have h := hdist.2 _ _ d (el hD he) (el hD he) (el hD hd)
    rw [hsp.1 _ (el hD he)] at h
    exact th65 hD hF hu hass hinv hed hed (Or.inl h.symm)
  · have h := hdist.1 d _ _ (el hD hd) (el hD he) (el hD he)
    rw [hsp.1 _ (el hD he)] at h
    exact th65 hD hF hu hass hinv hde hde (Or.inl h.symm)

/-- `FINSEQOP:67` (`Th67`) — `u.(G.(d1, d2)) = G.(u.d1, d2) ∧ u.(G.(d1, d2)) = G.(d1, u.d2)`. -/
theorem th67 {D F G u d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hu : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D) (hinv : isHavingAnInverseOp D F)
    (hu_eq : u = theInverseOpWrt D F) (hdist : BINOP_1.is_distributive_wrt G F D)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
    FUNCT_1.apply u (BINOP_1.apply2 G d1 d2) = BINOP_1.apply2 G (FUNCT_1.apply u d1) d2 ∧
    FUNCT_1.apply u (BINOP_1.apply2 G d1 d2) = BINOP_1.apply2 G d1 (FUNCT_1.apply u d2) := by
  subst hu_eq
  have huf := theInverseOpWrt_isUnOp hinv
  have hu1 := funOf_apply_mem hD huf hd1; have hu2 := funOf_apply_mem hD huf hd2
  have h12 := binOp_apply2_mem hD hG hd1 hd2
  constructor
  · have h : BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G (FUNCT_1.apply (theInverseOpWrt D F) d1) d2) = SETWISEO.unity F D := by
      rw [← hdist.2 d1 _ d2 (el hD hd1) (el hD hu1) (el hD hd2), (th59 hinv hd1).2]
      exact (th66 hD hF hG hass hu hinv hdist rfl d2 hd2).1
    exact (th60 hD hF hu hass hinv h12 (binOp_apply2_mem hD hG hu1 hd2) h).2
  · have h : BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G d1 (FUNCT_1.apply (theInverseOpWrt D F) d2)) = SETWISEO.unity F D := by
      rw [← hdist.1 d1 d2 _ (el hD hd1) (el hD hd2) (el hD hu2), (th59 hinv hd2).2]
      exact (th66 hD hF hG hass hu hinv hdist rfl d1 hd1).2
    exact (th60 hD hF hu hass hinv h12 (binOp_apply2_mem hD hG hd1 hu2) h).2

/-- `FINSEQOP:68` — `G[;](u.(the_unity_wrt G), id D) = u`. -/
theorem th68 {D F G u : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (huF : SETWISEO.isHavingAUnity F D) (hass : BINOP_1.isAssociative F D) (hinv : isHavingAnInverseOp D F)
    (hu_eq : u = theInverseOpWrt D F) (hdist : BINOP_1.is_distributive_wrt G F D) (huG : SETWISEO.isHavingAUnity G D) :
    FUNCOP_1.appliedLeft G (FUNCT_1.apply u (SETWISEO.unity G D)) (RELAT_1.id D) = u := by
  subst hu_eq
  have huf := theInverseOpWrt_isUnOp hinv
  have heG : SETWISEO.unity G D ∈ D := mem_of_el hD (SETWISEO.unity_isElement huG)
  have hueG := funOf_apply_mem hD huf heG
  refine funOf_eq hD (appliedLeft_isFunctionOf hD hD hG hueG (id_funOf D)) huf fun d hd => ?_
  rw [appliedLeft_apply_eq hD hD hG hueG (id_funOf D) hd, FUNCT_1.th18 hd,
      ← (th67 hD hF hG huF hass hinv rfl hdist heG hd).1, (SETWISEO.unity_spec huG).1 d (el hD hd)]

/-- `FINSEQOP:69` — `G[;](d, id D).(the_unity_wrt F) = the_unity_wrt F`. -/
theorem th69 {D F G d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hd : d ∈ D) :
    FUNCT_1.apply (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) (SETWISEO.unity F D) = SETWISEO.unity F D := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  rw [appliedLeft_apply_eq hD hD hG hd (id_funOf D) he, FUNCT_1.th18 he]
  exact (th66 hD hF hG hass hu hinv hdist rfl d hd).2

/-- `FINSEQOP:70` — `G[:](id D, d).(the_unity_wrt F) = the_unity_wrt F`. -/
theorem th70 {D F G d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hd : d ∈ D) :
    FUNCT_1.apply (FUNCOP_1.appliedRight G (RELAT_1.id D) d) (SETWISEO.unity F D) = SETWISEO.unity F D := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  rw [appliedRight_apply_eq hD hD hG (id_funOf D) hd he, FUNCT_1.th18 he]
  exact (th66 hD hF hG hass hu hinv hdist rfl d hd).1

/-- `FINSEQOP:71` (`Th71`) — `F.:(f, u * f) = C --> e ∧ F.:(u * f, f) = C --> e`. -/
theorem th71 {C D F f : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.applied F f (RELAT_1.comp f (theInverseOpWrt D F)) = FUNCOP_1.mapsTo C (SETWISEO.unity F D) ∧
    FUNCOP_1.applied F (RELAT_1.comp f (theInverseOpWrt D F)) f = FUNCOP_1.mapsTo C (SETWISEO.unity F D) := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have huf := theInverseOpWrt_isUnOp hinv
  have hcf := comp_funOf hD hD hf huf
  have hce := FUNCOP_1.th45 C D _ he
  constructor
  · refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hf hcf) hce fun x hx => ?_
    rw [applied_apply_eq hD hD hD hF hf hcf hx, comp_apply_eq hD hD hf huf hx, FUNCOP_1.th7 hx]
    exact (th59 hinv (funOf_apply_mem hD hf hx)).2
  · refine funOf_eq hD (applied_isFunctionOf hD hD hD hF hcf hf) hce fun x hx => ?_
    rw [applied_apply_eq hD hD hD hF hcf hf hx, comp_apply_eq hD hD hf huf hx, FUNCOP_1.th7 hx]
    exact (th59 hinv (funOf_apply_mem hD hf hx)).1

/-- `FINSEQOP:72` (`Th72`) — `F.:(f, f9) = C --> e → f = u * f9 ∧ u * f = f9`. -/
theorem th72 {C D F f f9 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hinv : isHavingAnInverseOp D F) (hu : SETWISEO.isHavingAUnity F D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D)
    (heq : FUNCOP_1.applied F f f9 = FUNCOP_1.mapsTo C (SETWISEO.unity F D)) :
    f = RELAT_1.comp f9 (theInverseOpWrt D F) ∧ RELAT_1.comp f (theInverseOpWrt D F) = f9 := by
  have huf := theInverseOpWrt_isUnOp hinv
  constructor
  · refine funOf_eq hD hf (comp_funOf hD hD hf9 huf) fun x hx => ?_
    rw [comp_apply_eq hD hD hf9 huf hx]
    have hval : BINOP_1.apply2 F (FUNCT_1.apply f x) (FUNCT_1.apply f9 x) = SETWISEO.unity F D := by
      rw [← applied_apply_eq hD hD hD hF hf hf9 hx, heq, FUNCOP_1.th7 hx]
    exact (th60 hD hF hu hass hinv (funOf_apply_mem hD hf hx) (funOf_apply_mem hD hf9 hx) hval).1
  · refine funOf_eq hD (comp_funOf hD hD hf huf) hf9 fun x hx => ?_
    rw [comp_apply_eq hD hD hf huf hx]
    have hval : BINOP_1.apply2 F (FUNCT_1.apply f x) (FUNCT_1.apply f9 x) = SETWISEO.unity F D := by
      rw [← applied_apply_eq hD hD hD hF hf hf9 hx, heq, FUNCOP_1.th7 hx]
    exact (th60 hD hF hu hass hinv (funOf_apply_mem hD hf hx) (funOf_apply_mem hD hf9 hx) hval).2

/-- `FINSEQOP:73` — Tuple version of `Th71`. -/
theorem th73 {D F i T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.applied F T (RELAT_1.comp T (theInverseOpWrt D F)) = FINSEQ_2.constSeq i (SETWISEO.unity F D) ∧
    FUNCOP_1.applied F (RELAT_1.comp T (theInverseOpWrt D F)) T = FINSEQ_2.constSeq i (SETWISEO.unity F D) :=
  th71 hD hF hu hinv (tuple_isFunctionOf hT)

/-- `FINSEQOP:74` — Tuple version of `Th72`. -/
theorem th74 {D F i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hinv : isHavingAnInverseOp D F) (hu : SETWISEO.isHavingAUnity F D)
    (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2)
    (heq : FUNCOP_1.applied F T1 T2 = FINSEQ_2.constSeq i (SETWISEO.unity F D)) :
    T1 = RELAT_1.comp T2 (theInverseOpWrt D F) ∧ RELAT_1.comp T1 (theInverseOpWrt D F) = T2 :=
  th72 hD hF hass hinv hu (tuple_isFunctionOf h1) (tuple_isFunctionOf h2) heq

/-- `FINSEQOP:75` (`Th75`) — `G[;](e, f) = C --> e` when `G` distributes over group `F`. -/
theorem th75 {C D F G e f : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D) (heq : e = SETWISEO.unity F D)
    (hinv : isHavingAnInverseOp D F) (hdist : BINOP_1.is_distributive_wrt G F D) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCOP_1.appliedLeft G e f = FUNCOP_1.mapsTo C e := by
  subst heq
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  refine funOf_eq hD (appliedLeft_isFunctionOf hD hD hG he hf) (FUNCOP_1.th45 C D _ he) fun x hx => ?_
  rw [appliedLeft_apply_eq hD hD hG he hf hx, FUNCOP_1.th7 hx]
  exact (th66 hD hF hG hass hu hinv hdist rfl _ (funOf_apply_mem hD hf hx)).1

/-- `FINSEQOP:76` — Tuple version of `Th75`. -/
theorem th76 {D F G e i T : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D) (heq : e = SETWISEO.unity F D)
    (hinv : isHavingAnInverseOp D F) (hdist : BINOP_1.is_distributive_wrt G F D) (hT : FINSEQ_2.isTupleOf i D T) :
    FUNCOP_1.appliedLeft G e T = FINSEQ_2.constSeq i e :=
  th75 hD hF hG hass hu heq hinv hdist (tuple_isFunctionOf hT)

/-! ## Binary Composition `F*(f, g)` (`def4`, `th77`–`th89`) -/

/-- `FINSEQOP:def 4` — `F*(f, g) := F * [:f, g:]`. -/
noncomputable def binComp (F f g : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (FUNCT_3.productFunc f g) F

/-- `FINSEQOP:77` (`Th77`) — `[x, y] ∈ dom (F*(f, g)) → (F*(f, g)).(x, y) = F.(f.x, g.y)`. -/
theorem th77 {F f g x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hdom : TARSKI.pair x y ∈ RELAT_1.dom (binComp F f g)) :
    BINOP_1.apply2 (binComp F f g) x y = BINOP_1.apply2 F (FUNCT_1.apply f x) (FUNCT_1.apply g y) := by
  have hpg := FUNCT_3.productFunc_isFunction f g
  have hxy : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.productFunc f g) := RELAT_1.th25 _ hdom
  rw [FUNCT_3.productFunc_dom] at hxy
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hxy
  change FUNCT_1.apply (RELAT_1.comp (FUNCT_3.productFunc f g) F) (TARSKI.pair x y) = _
  rw [FUNCT_1.th12 hpg.2 hF.2 hdom]
  have hap : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) = TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) :=
    FUNCT_3.def8 hx hy
  rw [hap]; rfl

/-- `FINSEQOP:78` — Same as `Th77` (explicitly stated in MML `FINSEQOP`). -/
theorem th78 {F f g x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hdom : TARSKI.pair x y ∈ RELAT_1.dom (binComp F f g)) :
    BINOP_1.apply2 (binComp F f g) x y = BINOP_1.apply2 F (FUNCT_1.apply f x) (FUNCT_1.apply g y) :=
  th77 hF hdom

/-- `FINSEQOP:79` (`Th79`) — `F*(f, g)` is a `Function of [:C, C9:], E`. -/
theorem th79 {C C' D D' E F f g : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C' D') :
    FUNCT_2.isFunctionOf (binComp F f g) (ZFMISC_1.product C C') E := by
  have hpg_fn := FUNCT_3.productFunc_isFunction f g
  have hpg_dom : RELAT_1.dom (FUNCT_3.productFunc f g) = ZFMISC_1.product C C' := by
    rw [FUNCT_3.productFunc_dom, funOf_dom hD hf, funOf_dom hD' hg]
  have hpg_rel : RELSET_1.isRelationOf (FUNCT_3.productFunc f g) (ZFMISC_1.product C C') (ZFMISC_1.product D D') := fun z hz => by
    obtain ⟨p, q, rfl⟩ := hpg_fn.1 z hz
    have hp : p ∈ ZFMISC_1.product C C' := hpg_dom ▸ (RELAT_1.dom_iff _ p).mpr ⟨q, hz⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 C C' p).mp hp
    have hq : q = FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair a b) :=
      hpg_fn.2 _ _ _ hz (FUNCT_1.apply_spec (hpg_dom.symm ▸ hp))
    have hap : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair a b) = TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply g b) :=
      FUNCT_3.def8 (funOf_dom hD hf |>.symm ▸ ha) (funOf_dom hD' hg |>.symm ▸ hb)
    rw [hq, hap]
    exact ZFMISC_1.th87.mpr ⟨hp, ZFMISC_1.th87.mpr ⟨funOf_apply_mem hD hf ha, funOf_apply_mem hD' hg hb⟩⟩
  have hDD' : ZFMISC_1.product D D' ≠ ∅ := fun h0 => by
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD; obtain ⟨d', hd'⟩ := XBOOLE_0.th7 hD'
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hd, hd'⟩)
  have hpg : FUNCT_2.isFunctionOf (FUNCT_3.productFunc f g) (ZFMISC_1.product C C') (ZFMISC_1.product D D') :=
    ⟨⟨hpg_fn, hpg_rel⟩, fun _ => hpg_dom, fun h0 => (hDD' h0).elim⟩
  exact comp_funOf hDD' hE hpg hF

/-- `FINSEQOP:80` — `F*(u, u9)` is a `BinOp of D`. -/
theorem th80 {D F u u9 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : BINOP_1.isUnOp u D) (hu9 : BINOP_1.isUnOp u9 D) : BINOP_1.isBinOp (binComp F u u9) D :=
  th79 hD hD hD hF hu hu9

/-- `FINSEQOP:81` (`Th81`) — `(F*(f, g)).(c, c9) = F.(f.c, g.c9)`. -/
theorem th81 {C C' D D' E F f g c c' : TarskiSet.{u}} (hD : D ≠ ∅) (hD' : D' ≠ ∅) (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hf : FUNCT_2.isFunctionOf f C D) (hg : FUNCT_2.isFunctionOf g C' D') (hc : c ∈ C) (hc' : c' ∈ C') :
    BINOP_1.apply2 (binComp F f g) c c' = BINOP_1.apply2 F (FUNCT_1.apply f c) (FUNCT_1.apply g c') :=
  th77 hF.1.1 ((funOf_dom hE (th79 hD hD' hE hF hf hg)).symm ▸ ZFMISC_1.th87.mpr ⟨hc, hc'⟩)

/-- `FINSEQOP:82` (`Th82`) — `(F*(id D, u)).(d1, d2) = F.(d1, u.d2) ∧ (F*(u, id D)).(d1, d2) = F.(u.d1, d2)`. -/
theorem th82 {D F u d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : BINOP_1.isUnOp u D) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
    BINOP_1.apply2 (binComp F (RELAT_1.id D) u) d1 d2 = BINOP_1.apply2 F d1 (FUNCT_1.apply u d2) ∧
    BINOP_1.apply2 (binComp F u (RELAT_1.id D)) d1 d2 = BINOP_1.apply2 F (FUNCT_1.apply u d1) d2 := by
  constructor
  · rw [th81 hD hD hD hF (id_funOf D) hu hd1 hd2, FUNCT_1.th18 hd1]
  · rw [th81 hD hD hD hF hu (id_funOf D) hd1 hd2, FUNCT_1.th18 hd2]

/-- `FINSEQOP:83` (`Th83`) — `(F*(id D, u)).:(f, f9) = F.:(f, u * f9)`. -/
theorem th83 {C D F u f f9 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : BINOP_1.isUnOp u D) (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D) :
    FUNCOP_1.applied (binComp F (RELAT_1.id D) u) f f9 = FUNCOP_1.applied F f (RELAT_1.comp f9 u) := by
  have hG := th80 hD hF (id_funOf D) hu
  have hL := applied_isFunctionOf hD hD hD hG hf hf9
  have hR := applied_isFunctionOf hD hD hD hF hf (comp_funOf hD hD hf9 hu)
  refine funOf_eq hD hL hR fun x hx => ?_
  rw [applied_apply_eq hD hD hD hG hf hf9 hx,
      (th82 hD hF hu (funOf_apply_mem hD hf hx) (funOf_apply_mem hD hf9 hx)).1,
      applied_apply_eq hD hD hD hF hf (comp_funOf hD hD hf9 hu) hx,
      comp_apply_eq hD hD hf9 hu hx]

/-- `FINSEQOP:84` — Tuple version of `Th83`. -/
theorem th84 {D F u i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : BINOP_1.isUnOp u D) (h1 : FINSEQ_2.isTupleOf i D T1) (h2 : FINSEQ_2.isTupleOf i D T2) :
    FUNCOP_1.applied (binComp F (RELAT_1.id D) u) T1 T2 = FUNCOP_1.applied F T1 (RELAT_1.comp T2 u) :=
  th83 hD hF hu (tuple_isFunctionOf h1) (tuple_isFunctionOf h2)

/-- `FINSEQOP:85` — `u.((F*(id D, u)).(d1, d2)) = (F*(u, id D)).(d1, d2)` and vice versa. -/
theorem th85 {D F u d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D)
    (hcomm : BINOP_1.isCommutative F D) (hinv : isHavingAnInverseOp D F)
    (hu_eq : u = theInverseOpWrt D F) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
    FUNCT_1.apply u (BINOP_1.apply2 (binComp F (RELAT_1.id D) u) d1 d2) = BINOP_1.apply2 (binComp F u (RELAT_1.id D)) d1 d2 ∧
    BINOP_1.apply2 (binComp F (RELAT_1.id D) u) d1 d2 = FUNCT_1.apply u (BINOP_1.apply2 (binComp F u (RELAT_1.id D)) d1 d2) := by
  subst hu_eq
  have huf := theInverseOpWrt_isUnOp hinv
  have hdist := th63 hD hF hu hass hcomm hinv
  have hu1 := funOf_apply_mem hD huf hd1; have hu2 := funOf_apply_mem hD huf hd2
  constructor
  · rw [(th82 hD hF huf hd1 hd2).1, (th82 hD hF huf hd1 hd2).2, hdist d1 _ (el hD hd1) (el hD hu2), th62 hD hF hu hass hinv hd2]
  · rw [(th82 hD hF huf hd1 hd2).1, (th82 hD hF huf hd1 hd2).2, hdist _ d2 (el hD hu1) (el hD hd2), th62 hD hF hu hass hinv hd1]

/-- `FINSEQOP:86` — `(F*(id D, the_inverseOp_wrt F)).(d, d) = the_unity_wrt F`. -/
theorem th86 {D F d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hinv : isHavingAnInverseOp D F) (hd : d ∈ D) :
    BINOP_1.apply2 (binComp F (RELAT_1.id D) (theInverseOpWrt D F)) d d = SETWISEO.unity F D := by
  rw [(th82 hD hF (theInverseOpWrt_isUnOp hinv) hd hd).1]; exact (th59 hinv hd).2

/-- `FINSEQOP:87` — `(F*(id D, the_inverseOp_wrt F)).(d, the_unity_wrt F) = d`. -/
theorem th87 {D F d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hass : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D)
    (hinv : isHavingAnInverseOp D F) (hd : d ∈ D) :
    BINOP_1.apply2 (binComp F (RELAT_1.id D) (theInverseOpWrt D F)) d (SETWISEO.unity F D) = d := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  rw [(th82 hD hF (theInverseOpWrt_isUnOp hinv) hd he).1, th61 hD hF hu hass hinv, (SETWISEO.unity_spec hu).2 d (el hD hd)]

/-- `FINSEQOP:88` — `(F*(id D, u)).(the_unity_wrt F, d) = u.d`. -/
theorem th88 {D F u d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu : SETWISEO.isHavingAUnity F D) (huf : BINOP_1.isUnOp u D) (hd : d ∈ D) :
    BINOP_1.apply2 (binComp F (RELAT_1.id D) u) (SETWISEO.unity F D) d = FUNCT_1.apply u d := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  rw [(th82 hD hF huf he hd).1, (SETWISEO.unity_spec hu).1 _ (el hD (funOf_apply_mem hD huf hd))]

/-- `FINSEQOP:89` — In an abelian group with `G = F*(id D, u)`, `F.(G.(d1, d2), G.(d3, d4)) = G.(F.(d1, d3), F.(d2, d4))`. -/
theorem th89 {D F G : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hcomm : BINOP_1.isCommutative F D) (hass : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : isHavingAnInverseOp D F)
    (hG : G = binComp F (RELAT_1.id D) (theInverseOpWrt D F)) :
    ∀ d1 d2 d3 d4, d1 ∈ D → d2 ∈ D → d3 ∈ D → d4 ∈ D →
      BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G d3 d4) =
        BINOP_1.apply2 G (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4) := by
  subst hG; intro d1 d2 d3 d4 hd1 hd2 hd3 hd4
  have huf := theInverseOpWrt_isUnOp hinv
  have hu2 := funOf_apply_mem hD huf hd2; have hu4 := funOf_apply_mem hD huf hd4
  have h13 := binOp_apply2_mem hD hF hd1 hd3; have h24 := binOp_apply2_mem hD hF hd2 hd4
  rw [(th82 hD hF huf hd1 hd2).1, (th82 hD hF huf hd3 hd4).1, (th82 hD hF huf h13 h24).1,
      th63 hD hF hu hass hcomm hinv d2 d4 (el hD hd2) (el hD hd4)]
  have h3u4 := binOp_apply2_mem hD hF hd3 hu4; have hu2u4 := binOp_apply2_mem hD hF hu2 hu4
  calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 (FUNCT_1.apply (theInverseOpWrt D F) d2)) (BINOP_1.apply2 F d3 (FUNCT_1.apply (theInverseOpWrt D F) d4))
      = BINOP_1.apply2 F d1 (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d2) (BINOP_1.apply2 F d3 (FUNCT_1.apply (theInverseOpWrt D F) d4))) := (hass _ _ _ (el hD hd1) (el hD hu2) (el hD h3u4)).symm
    _ = BINOP_1.apply2 F d1 (BINOP_1.apply2 F d3 (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d2) (FUNCT_1.apply (theInverseOpWrt D F) d4))) := by
          rw [hass _ _ _ (el hD hu2) (el hD hd3) (el hD hu4), hcomm _ _ (el hD hu2) (el hD hd3), ← hass _ _ _ (el hD hd3) (el hD hu2) (el hD hu4)]
    _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F (FUNCT_1.apply (theInverseOpWrt D F) d2) (FUNCT_1.apply (theInverseOpWrt D F) d4)) := hass _ _ _ (el hD hd1) (el hD hd3) (el hD hu2u4)

end FINSEQOP
