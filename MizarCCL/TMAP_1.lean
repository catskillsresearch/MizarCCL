module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_1
public import MizarCCL.CONNSP_2
public import MizarCCL.BORSUK_1
public import MizarCCL.TSEP_1

@[expose] public section

/-!
# Mizar `TMAP_1` — Continuity of Mappings over the Union of Subspaces

Translation of Mizar Mathematical Library article `TMAP_1` (Zbigniew Karno, 1992)
into standalone Lean 4 over `TarskiSet`.

Covers:
1. Set-theoretic preliminaries: union of compatible functions `funcUnion` (`Def1`, `th1`–`th5`).
2. Selected properties of subspaces, unions, meets, and neighborhoods (`th6`–`th41`).
3. Continuity at a point `isContinuousAt` (`Def2`), restriction `restrictMap` (`Def3`/`Def5`),
   inclusion `incl` (`Def6`), and continuity of restrictions and compositions (`th42`–`th87`).
4. Modification of a topology `extTopology` (`Def7`), `modifiedTop` (`Def8`), `modid` (`Def9`),
   and subspace variants `modifiedTopSub` (`Def10`), `modidSub` (`Def11`) (`th88`–`th110`).
5. Continuity of mappings over the union of subspaces and pasting lemmas for weakly separated,
   closed, open, and separated subspaces (`th111`–`th125`).
6. The union of continuous mappings `mapUnion` (`Def12`, `th126`–`th141`).
-/

namespace TMAP_1

universe u

open PRE_TOPC (TopStruct)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem topStruct_eq {X Y : TopStruct.{u}}
    (hc : X.carrier = Y.carrier) (ht : X.topology = Y.topology) : X = Y := by
  cases X with | mk o1 t1 tf1 =>
  cases Y with | mk o2 t2 tf2 =>
  cases o1 with | mk c1 =>
  cases o2 with | mk c2 =>
  simp only at hc ht
  subst hc; subst ht; rfl

private theorem subspace_top_eq {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hc : X1.carrier = X2.carrier) : X1 = X2 :=
  TSEP_1.th5 h1 h2 hc

private theorem isOpen_iff_mem_top {X : TopStruct.{u}} {U : TarskiSet.{u}} :
    PRE_TOPC.isOpen X U ↔ U ∈ X.topology := Iff.rfl

private theorem isOpen_sub_carrier {X : TopStruct.{u}} {U : TarskiSet.{u}}
    (hU : PRE_TOPC.isOpen X U) : U ⊆ X.carrier :=
  (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U hU)

private theorem empty_isOpen {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isOpen X (∅ : TarskiSet.{u}) := by
  have hsub : (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool X.carrier := fun _ h => (not_mem_empty _ h).elim
  have hsub2 : (∅ : TarskiSet.{u}) ⊆ X.topology := fun _ h => (not_mem_empty _ h).elim
  have hu := hX.2.1 (∅ : TarskiSet.{u}) hsub hsub2
  have heq : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    exact ⟨fun ⟨_, _, h⟩ => (not_mem_empty _ h).elim, fun h => (not_mem_empty _ h).elim⟩
  rwa [heq] at hu

private theorem compl_open_iff_closed {X : TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    PRE_TOPC.isOpen X A ↔ PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted A) := by
  unfold PRE_TOPC.isClosed
  rw [PRE_TOPC.th3 hA]

private theorem isSubSpace_topSpace {X X0 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hsub : PRE_TOPC.isSubSpace X0 X) :
    PRE_TOPC.isTopSpace X0 := by
  refine ⟨(hsub.2 X0.carrier (fun _ h => h)).mpr ⟨X.carrier, fun _ h => h, hX.1, ?_⟩, ?_, ?_⟩
  · apply eq_of_sub (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub.1 x hx, hx⟩)
      (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
  · intro F hF hFt
    have hUsub : TARSKI.union F ⊆ X0.carrier := by
      intro x hx
      rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
      exact (ZFMISC_1.def1 X0.carrier A).mp (hF A hAF) x hxA
    apply (hsub.2 _ hUsub).mpr
    let G := AXIOMS.sep X.topology (fun Q => Q ∩ X0.carrier ∈ F)
    have hGsub : G ⊆ ZFMISC_1.bool X.carrier := fun Q hQ =>
      X.topology_family Q ((AXIOMS.sep_iff _ _ Q).mp hQ).1
    have hGt : G ⊆ X.topology := fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp hQ).1
    have hUop : TARSKI.union G ∈ X.topology := hX.2.1 G hGsub hGt
    refine ⟨TARSKI.union G, isOpen_sub_carrier hUop, hUop, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4, XBOOLE_0.def4, TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hAF⟩
      have hAsub : A ⊆ X0.carrier := (ZFMISC_1.def1 X0.carrier A).mp (hF A hAF)
      rcases (hsub.2 A hAsub).mp (hFt A hAF) with ⟨Q, _, hQop, hAQ⟩
      refine ⟨⟨Q, ?_, (AXIOMS.sep_iff _ _ Q).mpr ⟨hQop, hAQ ▸ hAF⟩⟩, hAsub x hxA⟩
      rw [hAQ, XBOOLE_0.def4] at hxA
      exact hxA.1
    · rintro ⟨⟨Q, hxQ, hQG⟩, hx0⟩
      rcases (AXIOMS.sep_iff _ _ Q).mp hQG with ⟨_, hQF⟩
      exact ⟨Q ∩ X0.carrier, (XBOOLE_0.def4 _ _ x).mpr ⟨hxQ, hx0⟩, hQF⟩
  · intro A B hA hB hAt hBt
    rcases (hsub.2 A hA).mp hAt with ⟨QA, hQA, hQAop, rfl⟩
    rcases (hsub.2 B hB).mp hBt with ⟨QB, hQB, hQBop, rfl⟩
    have hABsub : (QA ∩ X0.carrier) ∩ (QB ∩ X0.carrier) ⊆ X0.carrier :=
      fun x hx => ((XBOOLE_0.def4 _ _ x).mp ((XBOOLE_0.def4 _ _ x).mp hx).1).2
    apply (hsub.2 _ hABsub).mpr
    refine ⟨QA ∩ QB, fun x hx => hQA x ((XBOOLE_0.def4 _ _ x).mp hx).1,
      hX.2.2 QA QB hQA hQB hQAop hQBop, ?_⟩
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h2⟩⟩

private theorem func_isFun {f A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : FUNCT_1.isFunction f :=
  FUNCT_2.functionOf_isFunction hf

private theorem func_dom {f A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = A :=
  FUNCT_2.functionOf_dom_eq hf hB

private theorem func_apply_mem {f A B x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B :=
  FUNCT_2.th5 hf hB hx

private theorem func_ext {f g A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g A B)
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (heq : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) :
    f = g := by
  have hdf := func_dom hf hB
  have hdg := func_dom hg hB
  exact FUNCT_1.th2 (func_isFun hf) (func_isFun hg) (hdf.trans hdg.symm) (fun x hx => heq x (hdf ▸ hx))

private theorem restrict_isFunctionOf {f A B A0 : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hsub : A0 ⊆ A) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict f A0) A0 B := by
  have hdom := func_dom hf hB
  have hfun : FUNCT_1.isFunction (RELAT_1.restrict f A0) := FUNCT_1.restrict_isFunction (func_isFun hf)
  have hdomR : RELAT_1.dom (RELAT_1.restrict f A0) = A0 := by
    rw [RELAT_1.th61, hdom]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hx, hx⟩)
  have hrngR : RELAT_1.rng (RELAT_1.restrict f A0) ⊆ B := by
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
    rw [hdomR] at hx
    rw [FUNCT_1.th49 (func_isFun hf).2 hx]
    exact func_apply_mem hf hB (hsub x hx)
  exact FUNCT_2.functionOf_of hfun hdomR hrngR

private theorem comp_isFunctionOf {f g A B C : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (hB : B ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfun : FUNCT_1.isFunction (RELAT_1.comp f g) :=
    FUNCT_1.comp_isFunction (func_isFun hf) (func_isFun hg)
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 (func_isFun hf).2, func_dom hf hB, func_dom hg hC]
    exact ⟨fun h => h.1, fun hx => ⟨hx, func_apply_mem hf hB hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := by
    intro z hz
    rcases (FUNCT_1.def3 hfun.2).mp hz with ⟨x, hx, rfl⟩
    rw [hdom] at hx
    rw [FUNCT_1.th13 (func_isFun hf).2 (func_isFun hg).2 (func_dom hf hB ▸ hx)]
    exact func_apply_mem hg hC (func_apply_mem hf hB hx)
  exact FUNCT_2.functionOf_of hfun hdom hrng

private theorem invimage_sub_dom {f A B P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.invimage f P ⊆ A := by
  intro x hx
  have hd : x ∈ RELAT_1.dom f := ((FUNCT_1.def7 (func_isFun hf).2).mp hx).1
  rwa [func_dom hf hB] at hd

private theorem invimage_compl {f A B P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.invimage f (XBOOLE_0.sdiffSet B P) =
      XBOOLE_0.sdiffSet A (RELAT_1.invimage f P) := by
  have hdom := func_dom hf hB
  apply TARSKI.extensionality; intro x
  rw [FUNCT_1.def7 (func_isFun hf).2, XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff,
      FUNCT_1.def7 (func_isFun hf).2, hdom]
  constructor
  · rintro ⟨hxA, _, hnp⟩
    exact ⟨hxA, fun h => hnp h.2⟩
  · rintro ⟨hxA, hnot⟩
    exact ⟨hxA, func_apply_mem hf hB hxA, fun hp => hnot ⟨hxA, hp⟩⟩

private theorem continuous_iff_open_preimage {X Y : TopStruct.{u}} {f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      ∀ G, G ⊆ Y.carrier → PRE_TOPC.isOpen Y G → PRE_TOPC.isOpen X (RELAT_1.invimage f G) := by
  constructor
  · intro hc G hG hGop
    have hcl : PRE_TOPC.isClosed Y (PRE_TOPC.compl Y.toOneSorted G) :=
      (compl_open_iff_closed hG).mp hGop
    have hpre := hc _ (fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1) hcl
    unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset at hpre
    rw [invimage_compl hf hYne] at hpre
    have heq : XBOOLE_0.sdiffSet X.carrier (XBOOLE_0.sdiffSet X.carrier (RELAT_1.invimage f G)) =
        RELAT_1.invimage f G := PRE_TOPC.th3 (invimage_sub_dom hf hYne)
    rwa [heq] at hpre
  · intro hop P hP hPcl
    unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset at hPcl ⊢
    have hGsub : XBOOLE_0.sdiffSet Y.carrier P ⊆ Y.carrier :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    have hopen := hop _ hGsub hPcl
    rwa [invimage_compl hf hYne] at hopen

private theorem mem_Int_iff {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A x : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    x ∈ TOPS_1.Int X A ↔ ∃ U, U ⊆ X.carrier ∧ PRE_TOPC.isOpen X U ∧ x ∈ U ∧ U ⊆ A := by
  constructor
  · intro hx
    exact ⟨TOPS_1.Int X A, TOPS_1.Int_isSubset X A, TOPS_1.Int_isOpen hX A, hx, TOPS_1.th16 hA⟩
  · rintro ⟨U, hUs, hUop, hxU, hUA⟩
    exact TOPS_1.th24 hX hUs hUop hUA x hxU

private theorem nbhd_iff_exists_open {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x A : TarskiSet.{u}} :
    CONNSP_2.isNeighborhoodOfPoint X x A ↔
      A ⊆ X.carrier ∧ ∃ U, U ⊆ X.carrier ∧ PRE_TOPC.isOpen X U ∧ x ∈ U ∧ U ⊆ A := by
  rw [CONNSP_2.def1]
  constructor
  · rintro ⟨hA, hx⟩
    exact ⟨hA, (mem_Int_iff hX hA).mp hx⟩
  · rintro ⟨hA, hex⟩
    exact ⟨hA, (mem_Int_iff hX hA).mpr hex⟩

private theorem image_sub_iff_sub_invimage {f A B H G : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hH : H ⊆ A) :
    RELAT_1.image f H ⊆ G ↔ H ⊆ RELAT_1.invimage f G := by
  have hdom := func_dom hf hB
  constructor
  · intro h x hxH
    have hxA : x ∈ A := hH x hxH
    refine (FUNCT_1.def7 (func_isFun hf).2).mpr ⟨hdom ▸ hxA, h _ ?_⟩
    exact (FUNCT_1.def6 (func_isFun hf).2).mpr ⟨x, hdom ▸ hxA, hxH, rfl⟩
  · intro h y hy
    rcases (FUNCT_1.def6 (func_isFun hf).2).mp hy with ⟨x, _, hxH, rfl⟩
    exact ((FUNCT_1.def7 (func_isFun hf).2).mp (h x hxH)).2

/-! ## 1. Set-Theoretic Preliminaries (`Def1`, `Th1`–`Th5`) -/

/-- Cluster registration: `X1 union X2` is `TopSpace-like` when `X` is a `TopSpace`. -/
theorem subspaceUnion_isTopSpace {X X1 X2 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isTopSpace (TSEP_1.subspaceUnion X X1 X2) :=
  isSubSpace_topSpace hX (TSEP_1.subspaceUnion_isSubSpace h1 h2)

/-- Mizar `TMAP_1:def 1`: union `f1 union f2` of two functions `f1 : A1 → B` and `f2 : A2 → B`,
implemented via `FUNCT_4.override f1 f2`. When `f1|(A1 ∩ A2) = f2|(A1 ∩ A2)`, it is the unique
function on `A1 ∪ A2` restricting to `f1` on `A1` and `f2` on `A2`. -/
noncomputable def funcUnion (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_4.override f1 f2

theorem funcUnion_isFunctionOf {A1 A2 B f1 f2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B) (hf2 : FUNCT_2.isFunctionOf f2 A2 B) :
    FUNCT_2.isFunctionOf (funcUnion f1 f2) (A1 ∪ A2) B := by
  unfold funcUnion
  have hfun : FUNCT_1.isFunction (FUNCT_4.override f1 f2) :=
    (FUNCT_4.def1 f1 f2).1
  have hdom : RELAT_1.dom (FUNCT_4.override f1 f2) = A1 ∪ A2 := by
    rw [(FUNCT_4.def1 f1 f2).2.1, func_dom hf1 hB, func_dom hf2 hB]
  have hrng : RELAT_1.rng (FUNCT_4.override f1 f2) ⊆ B := by
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
    by_cases hx2 : x ∈ RELAT_1.dom f2
    · rw [FUNCT_4.th13 hx2]
      exact func_apply_mem hf2 hB (func_dom hf2 hB ▸ hx2)
    · rw [FUNCT_4.th11 hx2]
      rw [hdom, XBOOLE_0.def3] at hx
      rcases hx with hx1 | hx2'
      · exact func_apply_mem hf1 hB hx1
      · exact (hx2 (func_dom hf2 hB ▸ hx2')).elim
  exact FUNCT_2.functionOf_of hfun hdom hrng

theorem def1 {A1 A2 B f1 f2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B) (hf2 : FUNCT_2.isFunctionOf f2 A2 B)
    (hagree : RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2)) :
    RELAT_1.restrict (funcUnion f1 f2) A1 = f1 ∧
    RELAT_1.restrict (funcUnion f1 f2) A2 = f2 := by
  have hU := funcUnion_isFunctionOf hB hf1 hf2
  have hR1 := restrict_isFunctionOf hU hB (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  have hR2 := restrict_isFunctionOf hU hB (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
  have hd2 := func_dom hf2 hB
  constructor
  · apply func_ext hR1 hf1 hB
    intro x hx1
    rw [FUNCT_1.th49 (func_isFun hU).2 hx1]
    unfold funcUnion
    by_cases hx2 : x ∈ A2
    · rw [FUNCT_4.th13 (hd2 ▸ hx2)]
      have hx12 : x ∈ A1 ∩ A2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩
      have h1 := FUNCT_1.th49 (func_isFun hf1).2 hx12
      have h2 := FUNCT_1.th49 (func_isFun hf2).2 hx12
      rw [hagree] at h1
      exact h2.symm.trans h1
    · rw [FUNCT_4.th11 (fun h => hx2 (hd2 ▸ h))]
  · apply func_ext hR2 hf2 hB
    intro x hx2
    rw [FUNCT_1.th49 (func_isFun hU).2 hx2]
    unfold funcUnion
    rw [FUNCT_4.th13 (hd2 ▸ hx2)]

/-- Mizar `TMAP_1:1` (`Th1`): if `A1 misses A2`, then `f1|(A1 ∩ A2) = f2|(A1 ∩ A2)` and
`(f1 union f2)|A1 = f1`, `(f1 union f2)|A2 = f2`. -/
theorem th1 {A1 A2 B f1 f2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u})) (hdisj : XBOOLE_0.misses A1 A2)
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B) (hf2 : FUNCT_2.isFunctionOf f2 A2 B) :
    RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2) ∧
    RELAT_1.restrict (funcUnion f1 f2) A1 = f1 ∧
    RELAT_1.restrict (funcUnion f1 f2) A2 = f2 := by
  have hagree : RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2) := by
    have he : A1 ∩ A2 = (∅ : TarskiSet.{u}) := hdisj
    rw [he]
    apply FUNCT_1.th2 (FUNCT_1.restrict_isFunction (func_isFun hf1)) (FUNCT_1.restrict_isFunction (func_isFun hf2))
    · rw [RELAT_1.th61, RELAT_1.th61]
      exact eq_of_sub (fun x hx => (not_mem_empty x ((XBOOLE_0.def4 _ _ x).mp hx).2).elim)
        (fun x hx => (not_mem_empty x ((XBOOLE_0.def4 _ _ x).mp hx).2).elim)
    · intro x hx
      rw [RELAT_1.th61] at hx
      exact (not_mem_empty x ((XBOOLE_0.def4 _ _ x).mp hx).2).elim
  exact ⟨hagree, def1 hB hf1 hf2 hagree⟩

/-- Mizar `TMAP_1:2` (`Th2`): if `g|A1 = g1` and `g|A2 = g2`, then `g = g1 union g2`. -/
theorem th2 {A1 A2 B g g1 g2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hg : FUNCT_2.isFunctionOf g (A1 ∪ A2) B)
    (hg1 : FUNCT_2.isFunctionOf g1 A1 B) (hg2 : FUNCT_2.isFunctionOf g2 A2 B)
    (h1 : RELAT_1.restrict g A1 = g1) (h2 : RELAT_1.restrict g A2 = g2) :
    g = funcUnion g1 g2 := by
  have hU := funcUnion_isFunctionOf hB hg1 hg2
  have hd2 := func_dom hg2 hB
  apply func_ext hg hU hB
  intro x hx
  unfold funcUnion
  by_cases hx2 : x ∈ A2
  · rw [FUNCT_4.th13 (hd2 ▸ hx2), ← h2, FUNCT_1.th49 (func_isFun hg).2 hx2]
  · rw [FUNCT_4.th11 (fun h => hx2 (hd2 ▸ h))]
    rcases (XBOOLE_0.def3 A1 A2 x).mp hx with hx1 | hx2'
    · rw [← h1, FUNCT_1.th49 (func_isFun hg).2 hx1]
    · exact (hx2 hx2').elim

/-- Mizar `TMAP_1:3`: commutativity of `funcUnion` when `f1` and `f2` agree on `A1 ∩ A2`. -/
theorem th3 {A1 A2 B f1 f2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B) (hf2 : FUNCT_2.isFunctionOf f2 A2 B)
    (hagree : RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2)) :
    funcUnion f1 f2 = funcUnion f2 f1 := by
  have hd := def1 hB hf1 hf2 hagree
  have hU : FUNCT_2.isFunctionOf (funcUnion f1 f2) (A2 ∪ A1) B := by
    rw [XBOOLE_0.union_comm]; exact funcUnion_isFunctionOf hB hf1 hf2
  exact th2 hB hU hf2 hf1 hd.2 hd.1

/-- Mizar `TMAP_1:4`: associativity of `funcUnion`. -/
theorem th4 {A1 A2 A3 B f1 f2 f3 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B)
    (hf2 : FUNCT_2.isFunctionOf f2 A2 B)
    (hf3 : FUNCT_2.isFunctionOf f3 A3 B)
    (h12 : RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2))
    (h23 : RELAT_1.restrict f2 (A2 ∩ A3) = RELAT_1.restrict f3 (A2 ∩ A3))
    (h13 : RELAT_1.restrict f1 (A1 ∩ A3) = RELAT_1.restrict f3 (A1 ∩ A3)) :
    funcUnion (funcUnion f1 f2) f3 = funcUnion f1 (funcUnion f2 f3) := by
  have hL : FUNCT_2.isFunctionOf (funcUnion (funcUnion f1 f2) f3) ((A1 ∪ A2) ∪ A3) B :=
    funcUnion_isFunctionOf hB (funcUnion_isFunctionOf hB hf1 hf2) hf3
  have hR : FUNCT_2.isFunctionOf (funcUnion f1 (funcUnion f2 f3)) ((A1 ∪ A2) ∪ A3) B := by
    rw [XBOOLE_1.th4]
    exact funcUnion_isFunctionOf hB hf1 (funcUnion_isFunctionOf hB hf2 hf3)
  have _ := h12; have _ := h23; have _ := h13
  exact FUNCT_4.th14 f1 f2 f3

/-- Mizar `TMAP_1:5`: `(A1 ⊆ A2 ↔ f1 union f2 = f2) ∧ (A2 ⊆ A1 ↔ f1 union f2 = f1)`. -/
theorem th5 {A1 A2 B f1 f2 : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 A1 B) (hf2 : FUNCT_2.isFunctionOf f2 A2 B)
    (hagree : RELAT_1.restrict f1 (A1 ∩ A2) = RELAT_1.restrict f2 (A1 ∩ A2)) :
    (A1 ⊆ A2 ↔ funcUnion f1 f2 = f2) ∧ (A2 ⊆ A1 ↔ funcUnion f1 f2 = f1) := by
  have hU := funcUnion_isFunctionOf hB hf1 hf2
  have hd := def1 hB hf1 hf2 hagree
  constructor
  · constructor
    · intro hsub
      have hu : A1 ∪ A2 = A2 := XBOOLE_1.th12 hsub
      have hU' : FUNCT_2.isFunctionOf (funcUnion f1 f2) A2 B := hu ▸ hU
      apply func_ext hU' hf2 hB
      intro x hx2
      have := congrArg (fun g => FUNCT_1.apply g x) hd.2
      rw [FUNCT_1.th49 (func_isFun hU).2 hx2] at this
      exact this
    · intro heq
      have hdom : A1 ∪ A2 = A2 := by
        rw [← func_dom hU hB, heq, func_dom hf2 hB]
      intro x hx1
      rw [← hdom]
      exact (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)
  · constructor
    · intro hsub
      have hu : A1 ∪ A2 = A1 := by
        rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th12 hsub
      have hU' : FUNCT_2.isFunctionOf (funcUnion f1 f2) A1 B := hu ▸ hU
      apply func_ext hU' hf1 hB
      intro x hx1
      have := congrArg (fun g => FUNCT_1.apply g x) hd.1
      rw [FUNCT_1.th49 (func_isFun hU).2 hx1] at this
      exact this
    · intro heq
      have hdom : A1 ∪ A2 = A1 := by
        rw [← func_dom hU hB, heq, func_dom hf1 hB]
      intro x hx2
      rw [← hdom]
      exact (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)

/-! ## 2. Selected Properties of Subspaces (`Th6`–`Th41`) -/

/-- Mizar `TMAP_1:6` (`Th6`): `the TopStruct of X0` is a strict `SubSpace` of `X`. -/
theorem th6 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X) :
    PRE_TOPC.isSubSpace X0 X := hsub

/-- Mizar `TMAP_1:7` (`Th7`): `X1 = X2 → (X1 is SubSpace of X ↔ X2 is SubSpace of X)`. -/
theorem th7 {X X1 X2 : TopStruct.{u}} (heq : X1 = X2) :
    PRE_TOPC.isSubSpace X1 X ↔ PRE_TOPC.isSubSpace X2 X := by
  subst heq; exact Iff.rfl

/-- Mizar `TMAP_1:8` (`Th8`): `X2 = X1 → (X1 is closed SubSpace of X ↔ X2 is closed SubSpace of X)`. -/
theorem th8 {X X1 X2 : TopStruct.{u}} (heq : X2 = X1) :
    BORSUK_1.isClosedSubSpace X X1 ↔ BORSUK_1.isClosedSubSpace X X2 := by
  subst heq; exact Iff.rfl

/-- Mizar `TMAP_1:9` (`Th9`): `X2 = X1 → (X1 is open SubSpace of X ↔ X2 is open SubSpace of X)`. -/
theorem th9 {X X1 X2 : TopStruct.{u}} (heq : X2 = X1) :
    TSEP_1.isOpenSubSpace X X1 ↔ TSEP_1.isOpenSubSpace X X2 := by
  subst heq; exact Iff.rfl

/-- Mizar `TMAP_1:10` (`Th10`): if `X1 is SubSpace of X2`, every point of `X1` is a point of `X2`. -/
theorem th10 {X1 X2 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X1 X2)
    {x1 : TarskiSet.{u}} (hx1 : x1 ∈ X1.carrier) :
    ∃ x2, x2 ∈ X2.carrier ∧ x2 = x1 :=
  ⟨x1, hsub.1 x1 hx1, rfl⟩

/-- Mizar `TMAP_1:11` (`Th11`): every point of `X1 union X2` is a point of `X1` or `X2`. -/
theorem th11 {X X1 X2 : TopStruct.{u}}
    {x : TarskiSet.{u}} (hx : x ∈ (TSEP_1.subspaceUnion X X1 X2).carrier) :
    (∃ x1, x1 ∈ X1.carrier ∧ x1 = x) ∨ (∃ x2, x2 ∈ X2.carrier ∧ x2 = x) := by
  rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hx
  rcases hx with h1 | h2
  · exact Or.inl ⟨x, h1, rfl⟩
  · exact Or.inr ⟨x, h2, rfl⟩

/-- Mizar `TMAP_1:12` (`Th12`): every point of `X1 meet X2` is a point of both `X1` and `X2`. -/
theorem th12 {X X1 X2 : TopStruct.{u}}
    {x : TarskiSet.{u}} (hx : x ∈ (TSEP_1.subspaceMeet X X1 X2).carrier) :
    (∃ x1, x1 ∈ X1.carrier ∧ x1 = x) ∧ (∃ x2, x2 ∈ X2.carrier ∧ x2 = x) := by
  rw [TSEP_1.subspaceMeet_carrier, XBOOLE_0.def4] at hx
  exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

/-- Mizar `TMAP_1:13`: if `F1` is closed in `X1`, `F2` is closed in `X2`, and `x ∈ F1 ∩ F2`,
then there is a closed `H ⊆ X1 union X2` with `x ∈ H` and `H ⊆ F1 ∪ F2`. -/
theorem th13 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {x F1 F2 : TarskiSet.{u}}
    (hF1sub : F1 ⊆ X1.carrier) (hF2sub : F2 ⊆ X2.carrier)
    (hF1cl : PRE_TOPC.isClosed X1 F1) (hx1 : x ∈ F1)
    (hF2cl : PRE_TOPC.isClosed X2 F2) (hx2 : x ∈ F2) :
    ∃ H, H ⊆ (TSEP_1.subspaceUnion X X1 X2).carrier ∧
      PRE_TOPC.isClosed (TSEP_1.subspaceUnion X X1 X2) H ∧ x ∈ H ∧ H ⊆ F1 ∪ F2 := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUtop := subspaceUnion_isTopSpace hX h1 h2
  rcases (PRE_TOPC.th13 h1u hF1sub).mp hF1cl with ⟨C1, hC1sub, hC1cl, hF1eq⟩
  rcases (PRE_TOPC.th13 h2u hF2sub).mp hF2cl with ⟨C2, hC2sub, hC2cl, hF2eq⟩
  refine ⟨C1 ∩ C2, fun z hz => hC1sub z ((XBOOLE_0.def4 _ _ z).mp hz).1, ?_, ?_, ?_⟩
  · -- intersection of closed sets is closed
    unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset at hC1cl hC2cl ⊢
    have hEq : XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier (C1 ∩ C2) =
        XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C1 ∪
        XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C2 := by
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.sdiffSet_iff, XBOOLE_0.def3, XBOOLE_0.def4]
      exact ⟨fun ⟨hU, hn⟩ => Classical.byCases (fun h1 => Or.inr ⟨hU, fun h2 => hn ⟨h1, h2⟩⟩) (fun h1 => Or.inl ⟨hU, h1⟩),
             fun h => h.elim (fun ⟨hU, h1⟩ => ⟨hU, fun ⟨a, _⟩ => h1 a⟩) (fun ⟨hU, h2⟩ => ⟨hU, fun ⟨_, b⟩ => h2 b⟩)⟩
    rw [hEq]
    have hU2 : TARSKI.union (TARSKI.upair
        (XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C1)
        (XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C2)) =
        XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C1 ∪
        XBOOLE_0.sdiffSet (TSEP_1.subspaceUnion X X1 X2).carrier C2 := by
      apply TARSKI.extensionality; intro z
      rw [TARSKI.def4, XBOOLE_0.def3]
      constructor
      · rintro ⟨S, hzS, hS⟩
        rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl
        · exact Or.inl hzS
        · exact Or.inr hzS
      · rintro (hz1 | hz2)
        · exact ⟨_, hz1, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
        · exact ⟨_, hz2, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
    rw [← hU2]
    refine hUtop.2.1 _ (fun S hS => ?_) (fun S hS => ?_)
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl
      · exact (ZFMISC_1.def1 _ _).mpr (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1)
      · exact (ZFMISC_1.def1 _ _).mpr (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1)
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl <;> assumption
  · rw [← hF1eq, XBOOLE_0.def4] at hx1
    rw [← hF2eq, XBOOLE_0.def4] at hx2
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨hx1.1, hx2.1⟩
  · intro z hz
    have hz1 := ((XBOOLE_0.def4 _ _ z).mp hz).1
    have hz2 := ((XBOOLE_0.def4 _ _ z).mp hz).2
    have hzU := hC1sub z hz1
    rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzU
    rcases hzU with hzX1 | hzX2
    · exact (XBOOLE_0.def3 F1 F2 z).mpr (Or.inl (hF1eq ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hzX1⟩))
    · exact (XBOOLE_0.def3 F1 F2 z).mpr (Or.inr (hF2eq ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz2, hzX2⟩))

/-- Mizar `TMAP_1:14` (`Th14`): if `U1` is open in `X1`, `U2` is open in `X2`, and `x ∈ U1 ∩ U2`,
then there is an open `V ⊆ X1 union X2` with `x ∈ V` and `V ⊆ U1 ∪ U2`. -/
theorem th14 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {x U1 U2 : TarskiSet.{u}}
    (hU1sub : U1 ⊆ X1.carrier) (hU2sub : U2 ⊆ X2.carrier)
    (hU1op : PRE_TOPC.isOpen X1 U1) (hx1 : x ∈ U1)
    (hU2op : PRE_TOPC.isOpen X2 U2) (hx2 : x ∈ U2) :
    ∃ V, V ⊆ (TSEP_1.subspaceUnion X X1 X2).carrier ∧
      PRE_TOPC.isOpen (TSEP_1.subspaceUnion X X1 X2) V ∧ x ∈ V ∧ V ⊆ U1 ∪ U2 := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUtop := subspaceUnion_isTopSpace hX h1 h2
  rcases (h1u.2 U1 hU1sub).mp hU1op with ⟨C1, hC1sub, hC1op, hU1eq⟩
  rcases (h2u.2 U2 hU2sub).mp hU2op with ⟨C2, hC2sub, hC2op, hU2eq⟩
  refine ⟨C1 ∩ C2, fun z hz => hC1sub z ((XBOOLE_0.def4 _ _ z).mp hz).1,
    hUtop.2.2 C1 C2 hC1sub hC2sub hC1op hC2op, ?_, ?_⟩
  · rw [hU1eq, XBOOLE_0.def4] at hx1
    rw [hU2eq, XBOOLE_0.def4] at hx2
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨hx1.1, hx2.1⟩
  · intro z hz
    have hz1 := ((XBOOLE_0.def4 _ _ z).mp hz).1
    have hz2 := ((XBOOLE_0.def4 _ _ z).mp hz).2
    have hzU := hC1sub z hz1
    rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzU
    rcases hzU with hzX1 | hzX2
    · exact (XBOOLE_0.def3 U1 U2 z).mpr (Or.inl (hU1eq ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hzX1⟩))
    · exact (XBOOLE_0.def3 U1 U2 z).mpr (Or.inr (hU2eq ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz2, hzX2⟩))

/-- Mizar `TMAP_1:15` (`Th15`): for neighborhoods `A1` of `x` in `X1` and `A2` of `x` in `X2`,
there is an open `V` in `X1 union X2` with `x ∈ V ⊆ A1 ∪ A2`. -/
theorem th15 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {x A1 A2 : TarskiSet.{u}}
    (hA1 : CONNSP_2.isNeighborhoodOfPoint X1 x A1)
    (hA2 : CONNSP_2.isNeighborhoodOfPoint X2 x A2) :
    ∃ V, V ⊆ (TSEP_1.subspaceUnion X X1 X2).carrier ∧
      PRE_TOPC.isOpen (TSEP_1.subspaceUnion X X1 X2) V ∧ x ∈ V ∧ V ⊆ A1 ∪ A2 := by
  have h1t := isSubSpace_topSpace hX h1
  have h2t := isSubSpace_topSpace hX h2
  rcases (nbhd_iff_exists_open h1t).mp hA1 with ⟨_, U1, hU1s, hU1op, hx1, hU1A⟩
  rcases (nbhd_iff_exists_open h2t).mp hA2 with ⟨_, U2, hU2s, hU2op, hx2, hU2A⟩
  rcases th14 hX h1 h2 hU1s hU2s hU1op hx1 hU2op hx2 with ⟨V, hVs, hVop, hxV, hVU⟩
  refine ⟨V, hVs, hVop, hxV, fun z hz => ?_⟩
  rcases (XBOOLE_0.def3 U1 U2 z).mp (hVU z hz) with h | h
  · exact (XBOOLE_0.def3 A1 A2 z).mpr (Or.inl (hU1A z h))
  · exact (XBOOLE_0.def3 A1 A2 z).mpr (Or.inr (hU2A z h))

/-- Mizar `TMAP_1:16` (`Th16`): for neighborhoods `A1` of `x` in `X1` and `A2` of `x` in `X2`,
there is a neighborhood `A` of `x` in `X1 union X2` with `A ⊆ A1 ∪ A2`. -/
theorem th16 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {x A1 A2 : TarskiSet.{u}}
    (hA1 : CONNSP_2.isNeighborhoodOfPoint X1 x A1)
    (hA2 : CONNSP_2.isNeighborhoodOfPoint X2 x A2) :
    ∃ A, CONNSP_2.isNeighborhoodOfPoint (TSEP_1.subspaceUnion X X1 X2) x A ∧ A ⊆ A1 ∪ A2 := by
  rcases th15 hX h1 h2 hA1 hA2 with ⟨V, hVs, hVop, hxV, hVA⟩
  have hUt := subspaceUnion_isTopSpace hX h1 h2
  exact ⟨V, (nbhd_iff_exists_open hUt).mpr ⟨hVs, V, hVs, hVop, hxV, fun _ h => h⟩, hVA⟩

/-- Mizar `TMAP_1:17` (`Th17`): if `X0` is a non-empty subspace of `X1`, then `X0 meets X1 ∧ X1 meets X0`. -/
theorem th17 {X0 X1 : TopStruct.{u}} (hne : X0.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X1) :
    TSEP_1.meetsSubSpace X0.toOneSorted X1.toOneSorted ∧
    TSEP_1.meetsSubSpace X1.toOneSorted X0.toOneSorted := by
  rcases XBOOLE_0.th7 hne with ⟨x, hx⟩
  have hx1 : x ∈ X1.carrier := hsub.1 x hx
  have hm1 : XBOOLE_0.meets X0.carrier X1.carrier :=
    fun he => not_mem_empty x (he ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx1⟩)
  have hm2 : XBOOLE_0.meets X1.carrier X0.carrier :=
    fun he => not_mem_empty x (he ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx⟩)
  exact ⟨hm1, hm2⟩

/-- Mizar `TMAP_1:18` (`Th18`): if `X0 is SubSpace of X1` and `X0 meets X2`, then `X1 meets X2`. -/
theorem th18 {X0 X1 X2 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X1)
    (hm : TSEP_1.meetsSubSpace X0.toOneSorted X2.toOneSorted ∨
          TSEP_1.meetsSubSpace X2.toOneSorted X0.toOneSorted) :
    TSEP_1.meetsSubSpace X1.toOneSorted X2.toOneSorted ∧
    TSEP_1.meetsSubSpace X2.toOneSorted X1.toOneSorted := by
  have hex : ∃ x, x ∈ X0.carrier ∧ x ∈ X2.carrier := by
    rcases hm with h | h
    · rcases XBOOLE_0.th7 h with ⟨x, hx⟩; exact ⟨x, (XBOOLE_0.def4 _ _ x).mp hx⟩
    · rcases XBOOLE_0.th7 h with ⟨x, hx⟩
      have p := (XBOOLE_0.def4 _ _ x).mp hx; exact ⟨x, p.2, p.1⟩
  rcases hex with ⟨x, hx0, hx2⟩
  have hx1 := hsub.1 x hx0
  exact ⟨fun he => not_mem_empty x (he ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩),
         fun he => not_mem_empty x (he ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx2, hx1⟩)⟩

/-- Mizar `TMAP_1:19` (`Th19`): if `X0 is SubSpace of X1` and `X1 misses X2`, then `X0 misses X2`. -/
theorem th19 {X0 X1 X2 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X1)
    (hm : TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∨
          TSEP_1.missesSubSpace X2.toOneSorted X1.toOneSorted) :
    TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted ∧
    TSEP_1.missesSubSpace X2.toOneSorted X0.toOneSorted := by
  have hdisj : ∀ x, x ∈ X1.carrier → x ∉ X2.carrier := by
    intro x hx1 hx2
    rcases hm with h | h
    · exact not_mem_empty x (h ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩)
    · exact not_mem_empty x (h ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx2, hx1⟩)
  constructor
  · apply eq_of_sub _ XBOOLE_1.th2
    intro x hx; rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h0, h2⟩
    exact (hdisj x (hsub.1 x h0) h2).elim
  · apply eq_of_sub _ XBOOLE_1.th2
    intro x hx; rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h2, h0⟩
    exact (hdisj x (hsub.1 x h0) h2).elim

/-- Mizar `TMAP_1:20`: `X0 union X0 = X0`. -/
theorem th20 {X X0 : TopStruct.{u}} (h0 : PRE_TOPC.isSubSpace X0 X) :
    TSEP_1.subspaceUnion X X0 X0 = X0 :=
  subspace_top_eq (TSEP_1.subspaceUnion_isSubSpace h0 h0) h0
    (by rw [TSEP_1.subspaceUnion_carrier]; exact eq_of_sub (fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim id id) (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)))

/-- Mizar `TMAP_1:21`: `X0 meet X0 = X0`. -/
theorem th21 {X X0 : TopStruct.{u}} (h0 : PRE_TOPC.isSubSpace X0 X) :
    TSEP_1.subspaceMeet X X0 X0 = X0 :=
  subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace h0) h0
    (by rw [TSEP_1.subspaceMeet_carrier]; exact eq_of_sub (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1) (fun z hz => (XBOOLE_0.def4 _ _ z).mpr ⟨hz, hz⟩))

/-- Mizar `TMAP_1:22` (`Th22`): monotonicity of `subspaceUnion`. -/
theorem th22 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (hX1 : PRE_TOPC.isSubSpace X1 X) (hX2 : PRE_TOPC.isSubSpace X2 X)
    (hY1 : PRE_TOPC.isSubSpace Y1 X) (hY2 : PRE_TOPC.isSubSpace Y2 X)
    (h1 : PRE_TOPC.isSubSpace Y1 X1) (h2 : PRE_TOPC.isSubSpace Y2 X2) :
    PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X Y1 Y2) (TSEP_1.subspaceUnion X X1 X2) := by
  apply (TSEP_1.th4 (TSEP_1.subspaceUnion_isSubSpace hY1 hY2) (TSEP_1.subspaceUnion_isSubSpace hX1 hX2)).mp
  rw [TSEP_1.subspaceUnion_carrier, TSEP_1.subspaceUnion_carrier]
  intro z hz
  rcases (XBOOLE_0.def3 _ _ z).mp hz with h | h
  · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl (h1.1 z h))
  · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr (h2.1 z h))

/-- Mizar `TMAP_1:23`: monotonicity of `subspaceMeet`. -/
theorem th23 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (hX1 : PRE_TOPC.isSubSpace X1 X) (_hX2 : PRE_TOPC.isSubSpace X2 X)
    (hY1 : PRE_TOPC.isSubSpace Y1 X) (_hY2 : PRE_TOPC.isSubSpace Y2 X)
    (h1 : PRE_TOPC.isSubSpace Y1 X1) (h2 : PRE_TOPC.isSubSpace Y2 X2) :
    PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y1 Y2) (TSEP_1.subspaceMeet X X1 X2) := by
  apply (TSEP_1.th4 (TSEP_1.subspaceMeet_isSubSpace hY1) (TSEP_1.subspaceMeet_isSubSpace hX1)).mp
  rw [TSEP_1.subspaceMeet_carrier, TSEP_1.subspaceMeet_carrier]
  intro z hz
  rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
  exact (XBOOLE_0.def4 _ _ z).mpr ⟨h1.1 z hz1, h2.1 z hz2⟩

/-- Mizar `TMAP_1:24` (`Th24`): if `X1 ⊆ X0` and `X2 ⊆ X0`, then `X1 union X2 ⊆ X0`. -/
theorem th24 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h10 : PRE_TOPC.isSubSpace X1 X0) (h20 : PRE_TOPC.isSubSpace X2 X0) :
    PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X X1 X2) X0 := by
  have h := th22 h0 h0 h1 h2 h10 h20
  rwa [th20 h0] at h

/-- Mizar `TMAP_1:25`: if `X1 ⊆ X0` and `X2 ⊆ X0`, then `X1 meet X2 ⊆ X0`. -/
theorem th25 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h10 : PRE_TOPC.isSubSpace X1 X0) (h20 : PRE_TOPC.isSubSpace X2 X0) :
    PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X1 X2) X0 := by
  have h := th23 h0 h0 h1 h2 h10 h20
  rwa [th21 h0] at h

/-- Mizar `TMAP_1:26` (`Th26`): meeting a union with a subspace that misses one summand. -/
theorem th26 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    ((TSEP_1.missesSubSpace X1.toOneSorted X0.toOneSorted ∨
      TSEP_1.missesSubSpace X0.toOneSorted X1.toOneSorted) →
      TSEP_1.subspaceMeet X (TSEP_1.subspaceUnion X X1 X2) X0 = TSEP_1.subspaceMeet X X2 X0 ∧
      TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2) = TSEP_1.subspaceMeet X X0 X2) ∧
    ((TSEP_1.missesSubSpace X2.toOneSorted X0.toOneSorted ∨
      TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted) →
      TSEP_1.subspaceMeet X (TSEP_1.subspaceUnion X X1 X2) X0 = TSEP_1.subspaceMeet X X1 X0 ∧
      TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2) = TSEP_1.subspaceMeet X X0 X1) := by
  have hU := TSEP_1.subspaceUnion_isSubSpace h1 h2
  constructor
  · intro hm
    have hdisj : ∀ z, z ∈ X1.carrier → z ∉ X0.carrier := fun z hz1 hz0 =>
      hm.elim (fun h => not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz0⟩))
              (fun h => not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz0, hz1⟩))
    have hc1 : (TSEP_1.subspaceMeet X (TSEP_1.subspaceUnion X X1 X2) X0).carrier =
        (TSEP_1.subspaceMeet X X2 X0).carrier := by
      rw [TSEP_1.subspaceMeet_carrier, TSEP_1.subspaceUnion_carrier, TSEP_1.subspaceMeet_carrier]
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨h12, h0z⟩ => ⟨h12.elim (fun h1z => (hdisj z h1z h0z).elim) id, h0z⟩,
             fun ⟨h2z, h0z⟩ => ⟨Or.inr h2z, h0z⟩⟩
    have hc2 : (TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2)).carrier =
        (TSEP_1.subspaceMeet X X0 X2).carrier := by
      rw [TSEP_1.subspaceMeet_carrier, TSEP_1.subspaceUnion_carrier, TSEP_1.subspaceMeet_carrier]
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨h0z, h12⟩ => ⟨h0z, h12.elim (fun h1z => (hdisj z h1z h0z).elim) id⟩,
             fun ⟨h0z, h2z⟩ => ⟨h0z, Or.inr h2z⟩⟩
    exact ⟨subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace hU) (TSEP_1.subspaceMeet_isSubSpace h2) hc1,
           subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace h0) (TSEP_1.subspaceMeet_isSubSpace h0) hc2⟩
  · intro hm
    have hdisj : ∀ z, z ∈ X2.carrier → z ∉ X0.carrier := fun z hz2 hz0 =>
      hm.elim (fun h => not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz2, hz0⟩))
              (fun h => not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz0, hz2⟩))
    have hc1 : (TSEP_1.subspaceMeet X (TSEP_1.subspaceUnion X X1 X2) X0).carrier =
        (TSEP_1.subspaceMeet X X1 X0).carrier := by
      rw [TSEP_1.subspaceMeet_carrier, TSEP_1.subspaceUnion_carrier, TSEP_1.subspaceMeet_carrier]
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨h12, h0z⟩ => ⟨h12.elim id (fun h2z => (hdisj z h2z h0z).elim), h0z⟩,
             fun ⟨h1z, h0z⟩ => ⟨Or.inl h1z, h0z⟩⟩
    have hc2 : (TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2)).carrier =
        (TSEP_1.subspaceMeet X X0 X1).carrier := by
      rw [TSEP_1.subspaceMeet_carrier, TSEP_1.subspaceUnion_carrier, TSEP_1.subspaceMeet_carrier]
      apply TARSKI.extensionality; intro z
      simp only [XBOOLE_0.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨h0z, h12⟩ => ⟨h0z, h12.elim id (fun h2z => (hdisj z h2z h0z).elim)⟩,
             fun ⟨h0z, h1z⟩ => ⟨h0z, Or.inl h1z⟩⟩
    exact ⟨subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace hU) (TSEP_1.subspaceMeet_isSubSpace h1) hc1,
           subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace h0) (TSEP_1.subspaceMeet_isSubSpace h0) hc2⟩

/-- Mizar `TMAP_1:27` (`Th27`): monotonicity of `subspaceMeet` in one argument. -/
theorem th27 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    (PRE_TOPC.isSubSpace X1 X0 →
      PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X1 X2) (TSEP_1.subspaceMeet X X0 X2)) ∧
    (PRE_TOPC.isSubSpace X2 X0 →
      PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X1 X2) (TSEP_1.subspaceMeet X X1 X0)) :=
  ⟨fun h10 => th23 h0 h2 h1 h2 h10 (TSEP_1.th2 X2),
   fun h20 => th23 h1 h0 h1 h2 (TSEP_1.th2 X1) h20⟩

/-- Mizar `TMAP_1:28` (`Th28`): if `X1 ⊆ X0` and `X0 misses X2`, then `X0 meet (X1 union X2) = X1`. -/
theorem th28 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h10 : PRE_TOPC.isSubSpace X1 X0)
    (hm : TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted ∨
          TSEP_1.missesSubSpace X2.toOneSorted X0.toOneSorted) :
    TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2) = X1 ∧
    TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X2 X1) = X1 := by
  have h1eq : TSEP_1.subspaceMeet X X0 X1 = X1 := by
    apply subspace_top_eq (TSEP_1.subspaceMeet_isSubSpace h0) h1
    rw [TSEP_1.subspaceMeet_carrier]
    exact eq_of_sub (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2)
      (fun z hz => (XBOOLE_0.def4 _ _ z).mpr ⟨h10.1 z hz, hz⟩)
  have hp := (th26 h0 h1 h2).2 (hm.elim Or.inr Or.inl)
  have hcomm : TSEP_1.subspaceUnion X X2 X1 = TSEP_1.subspaceUnion X X1 X2 :=
    TSEP_1.subspaceUnion_comm X X2 X1
  exact ⟨hp.2.trans h1eq, hcomm ▸ hp.2.trans h1eq⟩

/-- Mizar `TMAP_1:29` (`Th29`): if `X1 meets X2` and `X1 ⊆ X0`, then `(X0 meet X2) meets X1`. -/
theorem th29 {X X0 X1 X2 : TopStruct.{u}}
    (hm : TSEP_1.meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    (PRE_TOPC.isSubSpace X1 X0 →
      TSEP_1.meetsSubSpace (TSEP_1.subspaceMeet X X0 X2).toOneSorted X1.toOneSorted ∧
      TSEP_1.meetsSubSpace (TSEP_1.subspaceMeet X X2 X0).toOneSorted X1.toOneSorted) ∧
    (PRE_TOPC.isSubSpace X2 X0 →
      TSEP_1.meetsSubSpace (TSEP_1.subspaceMeet X X1 X0).toOneSorted X2.toOneSorted ∧
      TSEP_1.meetsSubSpace (TSEP_1.subspaceMeet X X0 X1).toOneSorted X2.toOneSorted) := by
  rcases XBOOLE_0.th7 hm with ⟨z, hz⟩
  rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
  constructor
  · intro h10
    have hz0 := h10.1 z hz1
    constructor
    · intro he
      have m : z ∈ (TSEP_1.subspaceMeet X X0 X2).carrier ∩ X1.carrier :=
        (XBOOLE_0.def4 _ _ z).mpr ⟨by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz0, hz2⟩, hz1⟩
      exact not_mem_empty z (he ▸ m)
    · intro he
      have m : z ∈ (TSEP_1.subspaceMeet X X2 X0).carrier ∩ X1.carrier :=
        (XBOOLE_0.def4 _ _ z).mpr ⟨by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz2, hz0⟩, hz1⟩
      exact not_mem_empty z (he ▸ m)
  · intro h20
    have hz0 := h20.1 z hz2
    constructor
    · intro he
      have m : z ∈ (TSEP_1.subspaceMeet X X1 X0).carrier ∩ X2.carrier :=
        (XBOOLE_0.def4 _ _ z).mpr ⟨by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz0⟩, hz2⟩
      exact not_mem_empty z (he ▸ m)
    · intro he
      have m : z ∈ (TSEP_1.subspaceMeet X X0 X1).carrier ∩ X2.carrier :=
        (XBOOLE_0.def4 _ _ z).mpr ⟨by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz0, hz1⟩, hz2⟩
      exact not_mem_empty z (he ▸ m)

/-- Mizar `TMAP_1:30` (`Th30`): if `X1 ⊆ Y1`, `X2 ⊆ Y2`, and `Y1 misses Y2 ∨ (Y1 meet Y2) misses (X1 union X2)`,
then `Y1 misses X2 ∧ Y2 misses X1`. -/
theorem th30 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 Y1) (h2 : PRE_TOPC.isSubSpace X2 Y2)
    (hm : TSEP_1.missesSubSpace Y1.toOneSorted Y2.toOneSorted ∨
          TSEP_1.missesSubSpace (TSEP_1.subspaceMeet X Y1 Y2).toOneSorted
            (TSEP_1.subspaceUnion X X1 X2).toOneSorted) :
    TSEP_1.missesSubSpace Y1.toOneSorted X2.toOneSorted ∧
    TSEP_1.missesSubSpace Y2.toOneSorted X1.toOneSorted := by
  have contra : ∀ z, z ∈ Y1.carrier → z ∈ Y2.carrier → z ∈ X1.carrier ∨ z ∈ X2.carrier → False := by
    intro z hz1 hz2 h12
    rcases hm with h | h
    · exact not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz2⟩)
    · have m1 : z ∈ (TSEP_1.subspaceMeet X Y1 Y2).carrier := by
        rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz2⟩
      have m2 : z ∈ (TSEP_1.subspaceUnion X X1 X2).carrier := by
        rw [TSEP_1.subspaceUnion_carrier]; exact (XBOOLE_0.def3 _ _ z).mpr h12
      exact not_mem_empty z (h ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨m1, m2⟩)
  constructor
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz; rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzY1, hzX2⟩
    exact (contra z hzY1 (h2.1 z hzX2) (Or.inr hzX2)).elim
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz; rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzY2, hzX1⟩
    exact (contra z (h1.1 z hzX1) hzY2 (Or.inl hzX1)).elim

/-- Mizar `TMAP_1:31` (`Th31`): non-disjointness of cover pieces `Y1, Y2` with `X1 union X2`. -/
theorem th31 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (hX1 : PRE_TOPC.isSubSpace X1 X) (hX2 : PRE_TOPC.isSubSpace X2 X)
    (hnot12 : ¬ PRE_TOPC.isSubSpace X1 X2) (hnot21 : ¬ PRE_TOPC.isSubSpace X2 X1)
    (hcov : PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X X1 X2) (TSEP_1.subspaceUnion X Y1 Y2))
    (hm1 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y1 (TSEP_1.subspaceUnion X X1 X2)) X1)
    (hm2 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y2 (TSEP_1.subspaceUnion X X1 X2)) X2) :
    TSEP_1.meetsSubSpace Y1.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ∧
    TSEP_1.meetsSubSpace Y2.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted := by
  constructor
  · intro hmiss
    apply hnot12
    apply (TSEP_1.th4 hX1 hX2).mp
    intro z hz1
    have hzU : z ∈ (TSEP_1.subspaceUnion X X1 X2).carrier := by
      rw [TSEP_1.subspaceUnion_carrier]; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz1)
    have hzY : z ∈ (TSEP_1.subspaceUnion X Y1 Y2).carrier := hcov.1 z hzU
    rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzY
    rcases hzY with hzY1 | hzY2
    · exact (not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzY1, hzU⟩)).elim
    · exact hm2.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzY2, hzU⟩)
  · intro hmiss
    apply hnot21
    apply (TSEP_1.th4 hX2 hX1).mp
    intro z hz2
    have hzU : z ∈ (TSEP_1.subspaceUnion X X1 X2).carrier := by
      rw [TSEP_1.subspaceUnion_carrier]; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz2)
    have hzY : z ∈ (TSEP_1.subspaceUnion X Y1 Y2).carrier := hcov.1 z hzU
    rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzY
    rcases hzY with hzY1 | hzY2
    · exact hm1.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzY1, hzU⟩)
    · exact (not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzY2, hzU⟩)).elim

/-- Mizar `TMAP_1:32` (`Th32`): three-piece cover version of `Th31`. -/
theorem th32 {X X0 X1 X2 Y1 Y2 : TopStruct.{u}}
    (hX1 : PRE_TOPC.isSubSpace X1 X) (hX2 : PRE_TOPC.isSubSpace X2 X)
    (hnot12 : ¬ PRE_TOPC.isSubSpace X1 X2) (hnot21 : ¬ PRE_TOPC.isSubSpace X2 X1)
    (hXeq : X = TSEP_1.subspaceUnion X (TSEP_1.subspaceUnion X Y1 Y2) X0)
    (hm1 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y1 (TSEP_1.subspaceUnion X X1 X2)) X1)
    (hm2 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y2 (TSEP_1.subspaceUnion X X1 X2)) X2)
    (hm0 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2))
      (TSEP_1.subspaceMeet X X1 X2)) :
    TSEP_1.meetsSubSpace Y1.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ∧
    TSEP_1.meetsSubSpace Y2.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted := by
  have hcar : X.carrier = (Y1.carrier ∪ Y2.carrier) ∪ X0.carrier := by
    have := congrArg (fun T => T.carrier) hXeq
    simpa only [TSEP_1.subspaceUnion_carrier] using this
  constructor
  · intro hmiss
    apply hnot12; apply (TSEP_1.th4 hX1 hX2).mp
    intro z hz1
    have hzU : z ∈ (TSEP_1.subspaceUnion X X1 X2).carrier := by
      rw [TSEP_1.subspaceUnion_carrier]; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz1)
    have hzX : z ∈ X.carrier := hX1.1 z hz1
    rw [hcar, XBOOLE_0.def3, XBOOLE_0.def3] at hzX
    rcases hzX with (hzY1 | hzY2) | hzX0
    · exact (not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzY1, hzU⟩)).elim
    · exact hm2.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzY2, hzU⟩)
    · have hm := hm0.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzX0, hzU⟩)
      rw [TSEP_1.subspaceMeet_carrier, XBOOLE_0.def4] at hm
      exact hm.2
  · intro hmiss
    apply hnot21; apply (TSEP_1.th4 hX2 hX1).mp
    intro z hz2
    have hzU : z ∈ (TSEP_1.subspaceUnion X X1 X2).carrier := by
      rw [TSEP_1.subspaceUnion_carrier]; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz2)
    have hzX : z ∈ X.carrier := hX2.1 z hz2
    rw [hcar, XBOOLE_0.def3, XBOOLE_0.def3] at hzX
    rcases hzX with (hzY1 | hzY2) | hzX0
    · exact hm1.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzY1, hzU⟩)
    · exact (not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzY2, hzU⟩)).elim
    · have hm := hm0.1 z (by rw [TSEP_1.subspaceMeet_carrier]; exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzX0, hzU⟩)
      rw [TSEP_1.subspaceMeet_carrier, XBOOLE_0.def4] at hm
      exact hm.1

/-- Mizar `TMAP_1:33` (`Th33`): when `X1 union X2` is not contained in `Y1 union Y2`, `X0` also meets it. -/
theorem th33 {X X0 X1 X2 Y1 Y2 : TopStruct.{u}}
    (hX1 : PRE_TOPC.isSubSpace X1 X) (hX2 : PRE_TOPC.isSubSpace X2 X)
    (hY1 : PRE_TOPC.isSubSpace Y1 X) (hY2 : PRE_TOPC.isSubSpace Y2 X)
    (hnot12 : ¬ PRE_TOPC.isSubSpace X1 X2) (hnot21 : ¬ PRE_TOPC.isSubSpace X2 X1)
    (hnotcov : ¬ PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X X1 X2) (TSEP_1.subspaceUnion X Y1 Y2))
    (hXeq : X = TSEP_1.subspaceUnion X (TSEP_1.subspaceUnion X Y1 Y2) X0)
    (hm1 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y1 (TSEP_1.subspaceUnion X X1 X2)) X1)
    (hm2 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X Y2 (TSEP_1.subspaceUnion X X1 X2)) X2)
    (hm0 : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X0 (TSEP_1.subspaceUnion X X1 X2))
      (TSEP_1.subspaceMeet X X1 X2)) :
    TSEP_1.meetsSubSpace Y1.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ∧
    TSEP_1.meetsSubSpace Y2.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ∧
    TSEP_1.meetsSubSpace X0.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted := by
  have h12 := th32 hX1 hX2 hnot12 hnot21 hXeq hm1 hm2 hm0
  refine ⟨h12.1, h12.2, fun hmiss => hnotcov ?_⟩
  apply (TSEP_1.th4 (TSEP_1.subspaceUnion_isSubSpace hX1 hX2) (TSEP_1.subspaceUnion_isSubSpace hY1 hY2)).mp
  have hcar : X.carrier = (Y1.carrier ∪ Y2.carrier) ∪ X0.carrier := by
    have := congrArg (fun T => T.carrier) hXeq
    simpa only [TSEP_1.subspaceUnion_carrier] using this
  intro z hzU
  have hzX : z ∈ X.carrier := (TSEP_1.subspaceUnion_isSubSpace hX1 hX2).1 z hzU
  rw [hcar, XBOOLE_0.def3] at hzX
  rcases hzX with hzY | hzX0
  · rw [TSEP_1.subspaceUnion_carrier]; exact hzY
  · exact (not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzX0, hzU⟩)).elim

/-- Mizar `TMAP_1:34` (`Th34`): `(X1 union X2) meets X0 ↔ X1 meets X0 ∨ X2 meets X0`. -/
theorem th34 (X X0 X1 X2 : TopStruct.{u}) :
    (TSEP_1.meetsSubSpace (TSEP_1.subspaceUnion X X1 X2).toOneSorted X0.toOneSorted ↔
      TSEP_1.meetsSubSpace X1.toOneSorted X0.toOneSorted ∨
      TSEP_1.meetsSubSpace X2.toOneSorted X0.toOneSorted) ∧
    (TSEP_1.meetsSubSpace X0.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ↔
      TSEP_1.meetsSubSpace X0.toOneSorted X1.toOneSorted ∨
      TSEP_1.meetsSubSpace X0.toOneSorted X2.toOneSorted) := by
  have lem : ∀ A B C : TarskiSet.{u}, XBOOLE_0.meets (A ∪ B) C ↔ XBOOLE_0.meets A C ∨ XBOOLE_0.meets B C := by
    intro A B C
    constructor
    · intro h
      rcases XBOOLE_0.th7 h with ⟨z, hz⟩
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hAB, hC⟩
      rcases (XBOOLE_0.def3 _ _ z).mp hAB with hA | hB
      · exact Or.inl (fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hA, hC⟩))
      · exact Or.inr (fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hB, hC⟩))
    · rintro (h | h)
      · rcases XBOOLE_0.th7 h with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨h1, h2⟩
        exact fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨(XBOOLE_0.def3 _ _ z).mpr (Or.inl h1), h2⟩)
      · rcases XBOOLE_0.th7 h with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨h1, h2⟩
        exact fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨(XBOOLE_0.def3 _ _ z).mpr (Or.inr h1), h2⟩)
  unfold TSEP_1.meetsSubSpace TSEP_1.missesSubSpace
  change (XBOOLE_0.meets (TSEP_1.subspaceUnion X X1 X2).carrier X0.carrier ↔
          XBOOLE_0.meets X1.carrier X0.carrier ∨ XBOOLE_0.meets X2.carrier X0.carrier) ∧
         (XBOOLE_0.meets X0.carrier (TSEP_1.subspaceUnion X X1 X2).carrier ↔
          XBOOLE_0.meets X0.carrier X1.carrier ∨ XBOOLE_0.meets X0.carrier X2.carrier)
  rw [TSEP_1.subspaceUnion_carrier]
  refine ⟨lem X1.carrier X2.carrier X0.carrier, ?_⟩
  have h0 : XBOOLE_0.meets X0.carrier (X1.carrier ∪ X2.carrier) ↔ XBOOLE_0.meets (X1.carrier ∪ X2.carrier) X0.carrier := by
    unfold XBOOLE_0.meets XBOOLE_0.misses; rw [XBOOLE_0.inter_comm]
  have h1 : XBOOLE_0.meets X0.carrier X1.carrier ↔ XBOOLE_0.meets X1.carrier X0.carrier := by
    unfold XBOOLE_0.meets XBOOLE_0.misses; rw [XBOOLE_0.inter_comm]
  have h2 : XBOOLE_0.meets X0.carrier X2.carrier ↔ XBOOLE_0.meets X2.carrier X0.carrier := by
    unfold XBOOLE_0.meets XBOOLE_0.misses; rw [XBOOLE_0.inter_comm]
  rw [h0, h1, h2]
  exact lem X1.carrier X2.carrier X0.carrier

/-- Mizar `TMAP_1:35`: `(X1 union X2) misses X0 ↔ X1 misses X0 ∧ X2 misses X0`. -/
theorem th35 (X X0 X1 X2 : TopStruct.{u}) :
    (TSEP_1.missesSubSpace (TSEP_1.subspaceUnion X X1 X2).toOneSorted X0.toOneSorted ↔
      TSEP_1.missesSubSpace X1.toOneSorted X0.toOneSorted ∧
      TSEP_1.missesSubSpace X2.toOneSorted X0.toOneSorted) ∧
    (TSEP_1.missesSubSpace X0.toOneSorted (TSEP_1.subspaceUnion X X1 X2).toOneSorted ↔
      TSEP_1.missesSubSpace X0.toOneSorted X1.toOneSorted ∧
      TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted) := by
  have h := th34 X X0 X1 X2
  unfold TSEP_1.meetsSubSpace at h
  exact ⟨⟨fun he => ⟨Classical.byContradiction fun h1 => h.1.mpr (Or.inl h1) he,
                    Classical.byContradiction fun h2 => h.1.mpr (Or.inr h2) he⟩,
          fun ⟨h1, h2⟩ => Classical.byContradiction fun hne => (h.1.mp hne).elim (· h1) (· h2)⟩,
         ⟨fun he => ⟨Classical.byContradiction fun h1 => h.2.mpr (Or.inl h1) he,
                    Classical.byContradiction fun h2 => h.2.mpr (Or.inr h2) he⟩,
          fun ⟨h1, h2⟩ => Classical.byContradiction fun hne => (h.2.mp hne).elim (· h1) (· h2)⟩⟩

/-- Mizar `TMAP_1:36`: `(X1 meet X2) meets X0 → X1 meets X0 ∧ X2 meets X0`. -/
theorem th36 (X X0 X1 X2 : TopStruct.{u}) :
    (TSEP_1.meetsSubSpace (TSEP_1.subspaceMeet X X1 X2).toOneSorted X0.toOneSorted →
      TSEP_1.meetsSubSpace X1.toOneSorted X0.toOneSorted ∧
      TSEP_1.meetsSubSpace X2.toOneSorted X0.toOneSorted) ∧
    (TSEP_1.meetsSubSpace X0.toOneSorted (TSEP_1.subspaceMeet X X1 X2).toOneSorted →
      TSEP_1.meetsSubSpace X0.toOneSorted X1.toOneSorted ∧
      TSEP_1.meetsSubSpace X0.toOneSorted X2.toOneSorted) := by
  constructor
  · intro hm
    rcases XBOOLE_0.th7 hm with ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨h12, h0⟩
    rw [TSEP_1.subspaceMeet_carrier, XBOOLE_0.def4] at h12
    exact ⟨fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨h12.1, h0⟩),
           fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨h12.2, h0⟩)⟩
  · intro hm
    rcases XBOOLE_0.th7 hm with ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨h0, h12⟩
    rw [TSEP_1.subspaceMeet_carrier, XBOOLE_0.def4] at h12
    exact ⟨fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨h0, h12.1⟩),
           fun he => not_mem_empty z (he ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨h0, h12.2⟩)⟩

/-- Mizar `TMAP_1:37`: `X1 misses X0 ∨ X2 misses X0 → (X1 meet X2) misses X0`. -/
theorem th37 (X X0 X1 X2 : TopStruct.{u}) :
    ((TSEP_1.missesSubSpace X1.toOneSorted X0.toOneSorted ∨
      TSEP_1.missesSubSpace X2.toOneSorted X0.toOneSorted) →
      TSEP_1.missesSubSpace (TSEP_1.subspaceMeet X X1 X2).toOneSorted X0.toOneSorted) ∧
    ((TSEP_1.missesSubSpace X0.toOneSorted X1.toOneSorted ∨
      TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted) →
      TSEP_1.missesSubSpace X0.toOneSorted (TSEP_1.subspaceMeet X X1 X2).toOneSorted) := by
  have h := th36 X X0 X1 X2
  unfold TSEP_1.meetsSubSpace at h
  exact ⟨fun ho => Classical.byContradiction fun hne => ho.elim (h.1 hne).1 (h.1 hne).2,
         fun ho => Classical.byContradiction fun hne => ho.elim (h.2 hne).1 (h.2 hne).2⟩

/-- Mizar `TMAP_1:38` (`Th38`): if `X0` is a closed subspace of `X`, then `X0 meet X1` is closed in `X1`. -/
theorem th38 {X X0 X1 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X)
    (h0cl : BORSUK_1.isClosedSubSpace X X0) :
    BORSUK_1.isClosedSubSpace X1 (TSEP_1.subspaceMeet X X0 X1) := by
  have hsub : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X0 X1) X1 := (TSEP_1.th27 h0 h1).2
  refine (TSEP_1.th11 hsub rfl).mpr ?_
  have hX0cl : PRE_TOPC.isClosed X X0.carrier := (TSEP_1.th11 h0 rfl).mp h0cl
  exact (PRE_TOPC.th13 h1 hsub.1).mpr ⟨X0.carrier, h0.1, hX0cl, TSEP_1.subspaceMeet_carrier X X0 X1⟩

/-- Mizar `TMAP_1:39` (`Th39`): if `X0` is an open subspace of `X`, then `X0 meet X1` is open in `X1`. -/
theorem th39 {X X0 X1 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X)
    (h0op : TSEP_1.isOpenSubSpace X X0) :
    TSEP_1.isOpenSubSpace X1 (TSEP_1.subspaceMeet X X0 X1) := by
  have hsub : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X0 X1) X1 := (TSEP_1.th27 h0 h1).2
  refine (TSEP_1.th16 hsub rfl).mpr ?_
  have hX0op : PRE_TOPC.isOpen X X0.carrier := (TSEP_1.th16 h0 rfl).mp h0op
  exact (h1.2 _ hsub.1).mpr ⟨X0.carrier, h0.1, hX0op, TSEP_1.subspaceMeet_carrier X X0 X1⟩

/-- Mizar `TMAP_1:40`: if `X0` is closed in `X`, `X1 ⊆ X0`, and `X0 misses X2`,
then `X1` is closed in `X1 union X2` and `X2 union X1`. -/
theorem th40 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h0cl : BORSUK_1.isClosedSubSpace X X0)
    (h10 : PRE_TOPC.isSubSpace X1 X0)
    (hm : TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted) :
    BORSUK_1.isClosedSubSpace (TSEP_1.subspaceUnion X X1 X2) X1 ∧
    BORSUK_1.isClosedSubSpace (TSEP_1.subspaceUnion X X2 X1) X1 := by
  have h1eq := th28 h0 h1 h2 h10 (Or.inl hm)
  have hc1 := th38 h0 (TSEP_1.subspaceUnion_isSubSpace h1 h2) h0cl
  have hc2 := th38 h0 (TSEP_1.subspaceUnion_isSubSpace h2 h1) h0cl
  rw [h1eq.1] at hc1
  rw [h1eq.2] at hc2
  exact ⟨hc1, hc2⟩

/-- Mizar `TMAP_1:41` (`Th41`): if `X0` is open in `X`, `X1 ⊆ X0`, and `X0 misses X2`,
then `X1` is open in `X1 union X2` and `X2 union X1`. -/
theorem th41 {X X0 X1 X2 : TopStruct.{u}}
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h0op : TSEP_1.isOpenSubSpace X X0)
    (h10 : PRE_TOPC.isSubSpace X1 X0)
    (hm : TSEP_1.missesSubSpace X0.toOneSorted X2.toOneSorted) :
    TSEP_1.isOpenSubSpace (TSEP_1.subspaceUnion X X1 X2) X1 ∧
    TSEP_1.isOpenSubSpace (TSEP_1.subspaceUnion X X2 X1) X1 := by
  have h1eq := th28 h0 h1 h2 h10 (Or.inl hm)
  have ho1 := th39 h0 (TSEP_1.subspaceUnion_isSubSpace h1 h2) h0op
  have ho2 := th39 h0 (TSEP_1.subspaceUnion_isSubSpace h2 h1) h0op
  rw [h1eq.1] at ho1
  rw [h1eq.2] at ho2
  exact ⟨ho1, ho2⟩

/-! ## 3. Continuity of Mappings (`Def2`–`Def6`, `Th42`–`Th87`) -/

/-- Mizar `TMAP_1:def 2`: `f is_continuous_at x`. -/
def isContinuousAt (X Y : TopStruct.{u}) (f x : TarskiSet.{u}) : Prop :=
  ∀ G, CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply f x) G →
    ∃ H, CONNSP_2.isNeighborhoodOfPoint X x H ∧ RELAT_1.image f H ⊆ G

/-- Mizar `TMAP_1:42` (`Th42`): `f is_continuous_at x` iff preimage of every neighborhood of `f.x`
is a neighborhood of `x`. -/
theorem th42 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    isContinuousAt X Y f x ↔
      ∀ G, CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply f x) G →
        CONNSP_2.isNeighborhoodOfPoint X x (RELAT_1.invimage f G) := by
  constructor
  · intro hc G hG
    rcases hc G hG with ⟨H, hH, hHG⟩
    rcases (nbhd_iff_exists_open hX).mp hH with ⟨hHsub, U, hUsub, hUop, hxU, hUH⟩
    have hHpre : H ⊆ RELAT_1.invimage f G := (image_sub_iff_sub_invimage hf hYne hHsub).mp hHG
    exact (nbhd_iff_exists_open hX).mpr
      ⟨invimage_sub_dom hf hYne, U, hUsub, hUop, hxU, fun z hz => hHpre z (hUH z hz)⟩
  · intro h G hG
    refine ⟨RELAT_1.invimage f G, h G hG, ?_⟩
    exact (image_sub_iff_sub_invimage hf hYne (invimage_sub_dom hf hYne)).mpr (fun _ hz => hz)

/-- Mizar `TMAP_1:43` (`Th43`): `f is_continuous_at x` iff for every open `G` containing `f.x`,
there is an open `H` containing `x` with `f.:H ⊆ G`. -/
theorem th43 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {f x : TarskiSet.{u}} :
    isContinuousAt X Y f x ↔
      ∀ G, G ⊆ Y.carrier → PRE_TOPC.isOpen Y G → FUNCT_1.apply f x ∈ G →
        ∃ H, H ⊆ X.carrier ∧ PRE_TOPC.isOpen X H ∧ x ∈ H ∧ RELAT_1.image f H ⊆ G := by
  constructor
  · intro hc G hG hGop hfx
    have hGnb : CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply f x) G :=
      (nbhd_iff_exists_open hY).mpr ⟨hG, G, hG, hGop, hfx, fun _ h => h⟩
    rcases hc G hGnb with ⟨H, hHnb, hHG⟩
    rcases (nbhd_iff_exists_open hX).mp hHnb with ⟨_, U, hUsub, hUop, hxU, hUH⟩
    refine ⟨U, hUsub, hUop, hxU, fun y hy => hHG y ?_⟩
    rcases (RELAT_1.def13 f U y).mp hy with ⟨z, hzf, hzU⟩
    exact (RELAT_1.def13 f H y).mpr ⟨z, hzf, hUH z hzU⟩
  · intro h G hGnb
    rcases (nbhd_iff_exists_open hY).mp hGnb with ⟨_, V, hVsub, hVop, hfxV, hVG⟩
    rcases h V hVsub hVop hfxV with ⟨H, hHsub, hHop, hxH, hHV⟩
    refine ⟨H, (nbhd_iff_exists_open hX).mpr ⟨hHsub, H, hHsub, hHop, hxH, fun _ h => h⟩,
      fun y hy => hVG y (hHV y hy)⟩

/-- Mizar `TMAP_1:44` (`Th44`): `f` is continuous iff `f` is continuous at every point of `X`. -/
theorem th44 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔ ∀ x, x ∈ X.carrier → isContinuousAt X Y f x := by
  rw [continuous_iff_open_preimage hYne hf]
  constructor
  · intro hc x hx
    apply (th43 hX hY).mpr
    intro G hG hGop hfx
    have hpreOp := hc G hG hGop
    refine ⟨RELAT_1.invimage f G, invimage_sub_dom hf hYne, hpreOp,
      (FUNCT_1.def7 (func_isFun hf).2).mpr ⟨func_dom hf hYne ▸ hx, hfx⟩,
      (image_sub_iff_sub_invimage hf hYne (invimage_sub_dom hf hYne)).mpr (fun _ h => h)⟩
  · intro hall G hG hGop
    let F := AXIOMS.sep X.topology (fun H => H ⊆ RELAT_1.invimage f G)
    have hFeq : TARSKI.union F = RELAT_1.invimage f G := by
      apply TARSKI.extensionality; intro x
      rw [TARSKI.def4]
      constructor
      · rintro ⟨H, hxH, hHF⟩
        exact ((AXIOMS.sep_iff _ _ H).mp hHF).2 x hxH
      · intro hxpre
        have hxX : x ∈ X.carrier := invimage_sub_dom hf hYne x hxpre
        have hfx : FUNCT_1.apply f x ∈ G := ((FUNCT_1.def7 (func_isFun hf).2).mp hxpre).2
        rcases (th43 hX hY).mp (hall x hxX) G hG hGop hfx with ⟨H, hHsub, hHop, hxH, hHG⟩
        exact ⟨H, hxH, (AXIOMS.sep_iff _ _ H).mpr
          ⟨hHop, (image_sub_iff_sub_invimage hf hYne hHsub).mp hHG⟩⟩
    rw [← hFeq]
    exact hX.2.1 F (fun H hH => X.topology_family H ((AXIOMS.sep_iff _ _ H).mp hH).1)
      (fun H hH => ((AXIOMS.sep_iff _ _ H).mp hH).1)

/-- Mizar `TMAP_1:45` (`Th45`): coarsening the codomain topology preserves continuity at `x`. -/
theorem th45 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hcar : Y.carrier = Z.carrier) (htop : Z.topology ⊆ Y.topology)
    {f x : TarskiSet.{u}} (hc : isContinuousAt X Y f x) :
    isContinuousAt X Z f x := by
  apply (th43 hX hZ).mpr
  intro G hG hGop hfx
  exact (th43 hX hY).mp hc G (hcar.symm ▸ hG) (htop G hGop) hfx

/-- Mizar `TMAP_1:46` (`Th46`): refining the domain topology preserves continuity at `x`. -/
theorem th46 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hcar : X.carrier = Y.carrier) (htop : Y.topology ⊆ X.topology)
    {f x : TarskiSet.{u}} (hc : isContinuousAt Y Z f x) :
    isContinuousAt X Z f x := by
  apply (th43 hX hZ).mpr
  intro G hG hGop hfx
  rcases (th43 hY hZ).mp hc G hG hGop hfx with ⟨H, hHsub, hHop, hxH, hHG⟩
  exact ⟨H, hcar ▸ hHsub, htop H hHop, hxH, hHG⟩

/-- Mizar `TMAP_1:47` (`Th47`): composition of functions continuous at `x` and `f.x` is continuous at `x`. -/
theorem th47 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f g x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_1.isFunctionLike g)
    (hx : x ∈ X.carrier)
    (hcf : isContinuousAt X Y f x) (hcg : isContinuousAt Y Z g (FUNCT_1.apply f x)) :
    isContinuousAt X Z (RELAT_1.comp f g) x := by
  apply (th43 hX hZ).mpr
  intro G hG hGop hgfx
  have hcomp_app : FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) :=
    FUNCT_1.th13 (func_isFun hf).2 hg (func_dom hf hYne ▸ hx)
  rw [hcomp_app] at hgfx
  rcases (th43 hY hZ).mp hcg G hG hGop hgfx with ⟨V, hVsub, hVop, hfxV, hVG⟩
  rcases (th43 hX hY).mp hcf V hVsub hVop hfxV with ⟨H, hHsub, hHop, hxH, hHV⟩
  refine ⟨H, hHsub, hHop, hxH, ?_⟩
  rw [RELAT_1.th126]
  intro z hz
  rcases (RELAT_1.def13 g (RELAT_1.image f H) z).mp hz with ⟨y, hyz, hy⟩
  exact hVG z ((RELAT_1.def13 g V z).mpr ⟨y, hyz, hHV y hy⟩)

/-- Mizar `TMAP_1:48`: if `f` is continuous and `g` is continuous at `y`, then `g*f` is continuous
at every `x ∈ f"{y}`. -/
theorem th48 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f g y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_1.isFunctionLike g)
    (hcf : PRE_TOPC.isContinuous X Y f) (hcg : isContinuousAt Y Z g y)
    (hx : x ∈ RELAT_1.invimage f (TARSKI.singleton y)) :
    isContinuousAt X Z (RELAT_1.comp f g) x := by
  have hxX : x ∈ X.carrier := invimage_sub_dom hf hYne x hx
  have hfxy : FUNCT_1.apply f x = y :=
    (TARSKI.def1 y _).mp ((FUNCT_1.def7 (func_isFun hf).2).mp hx).2
  exact th47 hX hY hZ hYne hf hg hxX ((th44 hX hY hYne hf).mp hcf x hxX) (hfxy.symm ▸ hcg)

/-- Mizar `TMAP_1:49`: if `f` is continuous at `x` and `g` is continuous, then `g*f` is continuous at `x`. -/
theorem th49 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {f g x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hx : x ∈ X.carrier)
    (hcf : isContinuousAt X Y f x) (hcg : PRE_TOPC.isContinuous Y Z g) :
    isContinuousAt X Z (RELAT_1.comp f g) x :=
  th47 hX hY hZ hYne hf (func_isFun hg).2 hx hcf ((th44 hY hZ hZne hg).mp hcg _ (func_apply_mem hf hYne hx))

/-- Mizar `TMAP_1:50`: `f` is continuous iff `f` is continuous at every `x ∈ X`. -/
theorem th50 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔ ∀ x, x ∈ X.carrier → isContinuousAt X Y f x :=
  th44 hX hY hYne hf

/-- Mizar `TMAP_1:51` (`Th51`): coarsening the codomain topology preserves continuity. -/
theorem th51 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hcar : Y.carrier = Z.carrier) (htop : Z.topology ⊆ Y.topology)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hcf : PRE_TOPC.isContinuous X Y f) :
    PRE_TOPC.isContinuous X Z f := by
  have hZne : Z.carrier ≠ (∅ : TarskiSet.{u}) := hcar ▸ hYne
  have hfZ : FUNCT_2.isFunctionOf f X.carrier Z.carrier := hcar ▸ hf
  exact (th44 hX hZ hZne hfZ).mpr (fun x hx =>
    th45 hX hY hZ hcar htop ((th44 hX hY hYne hf).mp hcf x hx))

/-- Mizar `TMAP_1:52`: refining the domain topology preserves continuity. -/
theorem th52 {X Y Z : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hcar : X.carrier = Y.carrier) (htop : Y.topology ⊆ X.topology)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f Y.carrier Z.carrier)
    (hcf : PRE_TOPC.isContinuous Y Z f) :
    PRE_TOPC.isContinuous X Z f := by
  have hfX : FUNCT_2.isFunctionOf f X.carrier Z.carrier := hcar.symm ▸ hf
  exact (th44 hX hZ hZne hfX).mpr (fun x hx =>
    th46 hX hY hZ hcar htop ((th44 hY hZ hZne hf).mp hcf x (hcar ▸ hx)))

/-- Mizar `TMAP_1:def 3` / `def 5`: restriction `f|X0` of a mapping to a subspace `X0`. -/
noncomputable def restrictMap (f : TarskiSet.{u}) (X0 : TopStruct.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict f X0.carrier

/-- Mizar `TMAP_1:53` (`Th53`): if `f` agrees with `f0` on `X0`, then `f|X0 = f0`. -/
theorem th53 {X X0 Y : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f f0 : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hf0 : FUNCT_2.isFunctionOf f0 X0.carrier Y.carrier)
    (hagree : ∀ x, x ∈ X0.carrier → FUNCT_1.apply f x = FUNCT_1.apply f0 x) :
    restrictMap f X0 = f0 := by
  apply func_ext (restrict_isFunctionOf hf hYne hsub.1) hf0 hYne
  intro x hx
  rw [FUNCT_1.th49 (func_isFun hf).2 hx]
  exact hagree x hx

/-- Mizar `TMAP_1:54` (`Th54`): if `X0 = X`, then `f = f|X0`. -/
theorem th54 {X X0 Y : TopStruct.{u}} (heq : X0 = X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    f = restrictMap f X0 := by
  subst heq
  exact (th53 (TSEP_1.th2 X0) hYne hf hf (fun _ _ => rfl)).symm

/-- Mizar `TMAP_1:55`: if `A ⊆ [#]X0`, then `f.:A = (f|X0).:A`. -/
theorem th55 {X0 : TopStruct.{u}} {f A : TarskiSet.{u}} (hA : A ⊆ X0.carrier) :
    RELAT_1.image f A = RELAT_1.image (restrictMap f X0) A := by
  unfold restrictMap
  apply TARSKI.extensionality; intro y
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨x, hxf, hxA⟩
    exact ⟨x, (RELAT_1.def11 f X0.carrier x y).mpr ⟨hA x hxA, hxf⟩, hxA⟩
  · rintro ⟨x, hxf, hxA⟩
    exact ⟨x, ((RELAT_1.def11 f X0.carrier x y).mp hxf).2, hxA⟩

/-- Mizar `TMAP_1:56`: if `f"B ⊆ [#]X0`, then `f"B = (f|X0)"B`. -/
theorem th56 {X0 : TopStruct.{u}} {f B : TarskiSet.{u}}
    (hpre : RELAT_1.invimage f B ⊆ X0.carrier) :
    RELAT_1.invimage f B = RELAT_1.invimage (restrictMap f X0) B := by
  unfold restrictMap
  apply TARSKI.extensionality; intro x
  rw [RELAT_1.def14, RELAT_1.def14]
  constructor
  · rintro ⟨y, hxf, hyB⟩
    have hx0 : x ∈ X0.carrier := hpre x ((RELAT_1.def14 f B x).mpr ⟨y, hxf, hyB⟩)
    exact ⟨y, (RELAT_1.def11 f X0.carrier x y).mpr ⟨hx0, hxf⟩, hyB⟩
  · rintro ⟨y, hxf, hyB⟩
    exact ⟨y, ((RELAT_1.def11 f X0.carrier x y).mp hxf).2, hyB⟩

/-- Mizar `TMAP_1:57` (`Th57`): every function `g : X0 → Y` extends to a function `h : X → Y`
with `h|X0 = g`. -/
theorem th57 {X X0 Y : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier) :
    ∃ h, FUNCT_2.isFunctionOf h X.carrier Y.carrier ∧ restrictMap h X0 = g := by
  rcases XBOOLE_0.th7 hYne with ⟨y0, hy0⟩
  let c := AXIOMS.sep (ZFMISC_1.product X.carrier Y.carrier) (fun p => XTUPLE_0.snd p = y0)
  have hc : FUNCT_2.isFunctionOf c X.carrier Y.carrier := by
    have hfun : FUNCT_1.isFunction c := by
      refine ⟨fun p hp => ?_, fun x y1 y2 h1 h2 => ?_⟩
      · rcases ZFMISC_1.th84 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) hp with ⟨a, b, _, _, rfl⟩
        exact ⟨a, b, rfl⟩
      · have hy1 := ((AXIOMS.sep_iff _ _ _).mp h1).2
        have hy2 := ((AXIOMS.sep_iff _ _ _).mp h2).2
        rw [XTUPLE_0.snd_pair] at hy1 hy2
        exact hy1.trans hy2.symm
    have hdom : RELAT_1.dom c = X.carrier := by
      apply TARSKI.extensionality; intro x
      rw [RELAT_1.dom_iff]
      constructor
      · rintro ⟨y, hxy⟩
        exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hxy).1).1
      · intro hx
        exact ⟨y0, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy0⟩, XTUPLE_0.snd_pair x y0⟩⟩
    have hrng : RELAT_1.rng c ⊆ Y.carrier := by
      intro y hy
      rcases (RELAT_1.rng_iff c y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hxy).1).2
    exact FUNCT_2.functionOf_of hfun hdom hrng
  let h := FUNCT_4.override c g
  have hhU : FUNCT_2.isFunctionOf h (X.carrier ∪ X0.carrier) Y.carrier :=
    funcUnion_isFunctionOf hYne hc hg
  have hXeq : X.carrier ∪ X0.carrier = X.carrier := by
    rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th12 hsub.1
  have hh : FUNCT_2.isFunctionOf h X.carrier Y.carrier := hXeq ▸ hhU
  refine ⟨h, hh, ?_⟩
  apply func_ext (restrict_isFunctionOf hh hYne hsub.1) hg hYne
  intro x hx0
  rw [FUNCT_1.th49 (func_isFun hh).2 hx0]
  exact FUNCT_4.th13 (func_dom hg hYne ▸ hx0)

/-- Mizar `TMAP_1:58` (`Th58`): if `f` is continuous at `x ∈ X0`, then `f|X0` is continuous at `x`. -/
theorem th58 {X X0 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx0 : x ∈ X0.carrier)
    (hc : isContinuousAt X Y f x) :
    isContinuousAt X0 Y (restrictMap f X0) x := by
  have h0t := isSubSpace_topSpace hX hsub
  apply (th43 h0t hY).mpr
  intro G hG hGop hfx
  unfold restrictMap at hfx
  rw [FUNCT_1.th49 hf.2 hx0] at hfx
  rcases (th43 hX hY).mp hc G hG hGop hfx with ⟨H, hHsub, hHop, hxH, hHG⟩
  have hH0sub : H ∩ X0.carrier ⊆ X0.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hH0op : PRE_TOPC.isOpen X0 (H ∩ X0.carrier) :=
    (hsub.2 _ hH0sub).mpr ⟨H, hHsub, hHop, rfl⟩
  refine ⟨H ∩ X0.carrier, hH0sub, hH0op, (XBOOLE_0.def4 _ _ x).mpr ⟨hxH, hx0⟩, ?_⟩
  rw [← th55 hH0sub]
  intro y hy
  rcases (RELAT_1.def13 f (H ∩ X0.carrier) y).mp hy with ⟨z, hzf, hz⟩
  exact hHG y ((RELAT_1.def13 f H y).mpr ⟨z, hzf, ((XBOOLE_0.def4 _ _ z).mp hz).1⟩)

/-- Mizar `TMAP_1:59` (`Th59`): if `A ⊆ [#]X0` is a neighborhood of `x` in `X`, then
`f is_continuous_at x ↔ f|X0 is_continuous_at x`. -/
theorem th59 {X X0 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hA0 : A ⊆ X0.carrier) (hAnb : CONNSP_2.isNeighborhoodOfPoint X x A) :
    isContinuousAt X Y f x ↔ isContinuousAt X0 Y (restrictMap f X0) x := by
  have h0t := isSubSpace_topSpace hX hsub
  rcases (nbhd_iff_exists_open hX).mp hAnb with ⟨_, U, hUsub, hUop, hxU, hUA⟩
  have hx0 : x ∈ X0.carrier := hA0 x (hUA x hxU)
  constructor
  · exact th58 hX hY hsub hf hx0
  · intro hc0
    apply (th43 hX hY).mpr
    intro G hG hGop hfx
    have hfx0 : FUNCT_1.apply (restrictMap f X0) x ∈ G := by
      unfold restrictMap; rw [FUNCT_1.th49 hf.2 hx0]; exact hfx
    rcases (th43 h0t hY).mp hc0 G hG hGop hfx0 with ⟨H0, hH0sub, hH0op, hxH0, hH0G⟩
    rcases (hsub.2 H0 hH0sub).mp hH0op with ⟨W, hWsub, hWop, hH0eq⟩
    have hUWsub : U ∩ W ⊆ X.carrier := fun z hz => hUsub z ((XBOOLE_0.def4 _ _ z).mp hz).1
    have hUWop : PRE_TOPC.isOpen X (U ∩ W) := hX.2.2 U W hUsub hWsub hUop hWop
    have hxW : x ∈ W := ((XBOOLE_0.def4 _ _ x).mp (hH0eq ▸ hxH0)).1
    have hUWH0 : U ∩ W ⊆ H0 := by
      intro z hz
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzU, hzW⟩
      rw [hH0eq]
      exact (XBOOLE_0.def4 _ _ z).mpr ⟨hzW, hA0 z (hUA z hzU)⟩
    refine ⟨U ∩ W, hUWsub, hUWop, (XBOOLE_0.def4 _ _ x).mpr ⟨hxU, hxW⟩, ?_⟩
    rw [th55 (fun z hz => hH0sub z (hUWH0 z hz))]
    intro y hy
    rcases (RELAT_1.def13 _ _ y).mp hy with ⟨z, hzf, hz⟩
    exact hH0G y ((RELAT_1.def13 _ _ y).mpr ⟨z, hzf, hUWH0 z hz⟩)

/-- Mizar `TMAP_1:60` (`Th60`): if `A` is open in `X`, `x ∈ A ⊆ [#]X0`, then
`f is_continuous_at x ↔ f|X0 is_continuous_at x`. -/
theorem th60 {X X0 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hAsub : A ⊆ X.carrier) (hAop : PRE_TOPC.isOpen X A) (hxA : x ∈ A) (hA0 : A ⊆ X0.carrier) :
    isContinuousAt X Y f x ↔ isContinuousAt X0 Y (restrictMap f X0) x :=
  th59 hX hY hsub hf hA0 ((nbhd_iff_exists_open hX).mpr ⟨hAsub, A, hAsub, hAop, hxA, fun _ h => h⟩)

/-- Mizar `TMAP_1:61`: if `X0` is an open subspace of `X`, then for `x ∈ X0`,
`f is_continuous_at x ↔ f|X0 is_continuous_at x`. -/
theorem th61 {X X0 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X0 X) (h0op : TSEP_1.isOpenSubSpace X X0)
    {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx0 : x ∈ X0.carrier) :
    isContinuousAt X Y f x ↔ isContinuousAt X0 Y (restrictMap f X0) x :=
  th60 hX hY hsub hf hsub.1 ((TSEP_1.th16 hsub rfl).mp h0op) hx0 (fun _ h => h)

/-- Cluster registration: `f|X0` is continuous when `f` is continuous. -/
theorem restrictMap_continuous {X X0 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hc : PRE_TOPC.isContinuous X Y f) :
    PRE_TOPC.isContinuous X0 Y (restrictMap f X0) := by
  have h0t := isSubSpace_topSpace hX hsub
  have hf0 := restrict_isFunctionOf hf hYne hsub.1
  exact (th44 h0t hY hYne hf0).mpr (fun x hx0 =>
    th58 hX hY hsub (func_isFun hf) hx0 ((th44 hX hY hYne hf).mp hc x (hsub.1 x hx0)))

/-- Mizar `TMAP_1:62` (`Th62`): `(g*f)|X0 = g*(f|X0)`. -/
theorem th62 {X X0 Y Z : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier) :
    restrictMap (RELAT_1.comp f g) X0 = RELAT_1.comp (restrictMap f X0) g := by
  have hcomp : FUNCT_2.isFunctionOf (RELAT_1.comp f g) X.carrier Z.carrier :=
    comp_isFunctionOf hf hg hYne hZne
  have hf0 := restrict_isFunctionOf hf hYne hsub.1
  have hcomp0 : FUNCT_2.isFunctionOf (RELAT_1.comp (restrictMap f X0) g) X0.carrier Z.carrier :=
    comp_isFunctionOf hf0 hg hYne hZne
  apply func_ext (restrict_isFunctionOf hcomp hZne hsub.1) hcomp0 hZne
  intro x hx0
  change FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp f g) X0.carrier) x =
    FUNCT_1.apply (RELAT_1.comp (RELAT_1.restrict f X0.carrier) g) x
  have hdom_f0 : x ∈ RELAT_1.dom (RELAT_1.restrict f X0.carrier) := (func_dom hf0 hYne).symm ▸ hx0
  have hf0x : FUNCT_1.apply (RELAT_1.restrict f X0.carrier) x = FUNCT_1.apply f x :=
    FUNCT_1.th49 (func_isFun hf).2 hx0
  rw [FUNCT_1.th49 (func_isFun hcomp).2 hx0,
      FUNCT_1.th13 (func_isFun hf).2 (func_isFun hg).2 (func_dom hf hYne ▸ hsub.1 x hx0),
      FUNCT_1.th13 (func_isFun hf0).2 (func_isFun hg).2 hdom_f0, hf0x]

/-- Mizar `TMAP_1:63` (`Th63`): if `g` is continuous and `f|X0` is continuous, then `(g*f)|X0` is continuous. -/
theorem th63 {X X0 Y Z : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hcg : PRE_TOPC.isContinuous Y Z g)
    (hcf0 : PRE_TOPC.isContinuous X0 Y (restrictMap f X0)) :
    PRE_TOPC.isContinuous X0 Z (restrictMap (RELAT_1.comp f g) X0) := by
  rw [th62 hsub hYne hZne hf hg]
  have h0t := isSubSpace_topSpace hX hsub
  have hf0 := restrict_isFunctionOf hf hYne hsub.1
  have hcomp0 := comp_isFunctionOf hf0 hg hYne hZne
  exact (th44 h0t hZ hZne hcomp0).mpr (fun x hx0 =>
    th49 h0t hY hZ hYne hZne hf0 hg hx0 ((th44 h0t hY hYne hf0).mp hcf0 x hx0) hcg)

/-- Mizar `TMAP_1:64`: alias of `Th63`. -/
theorem th64 {X X0 Y Z : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hcg : PRE_TOPC.isContinuous Y Z g)
    (hcf0 : PRE_TOPC.isContinuous X0 Y (restrictMap f X0)) :
    PRE_TOPC.isContinuous X0 Z (restrictMap (RELAT_1.comp f g) X0) :=
  th63 hX hY hZ hYne hZne hsub hf hg hcg hcf0

/-- Mizar `TMAP_1:65` (`Th65`): `g.x0 = (g|X1).x0` for `x0 ∈ X1 ⊆ X0`. -/
theorem th65 {X1 : TopStruct.{u}} {g x0 : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hx : x0 ∈ X1.carrier) :
    FUNCT_1.apply g x0 = FUNCT_1.apply (restrictMap g X1) x0 :=
  (FUNCT_1.th49 hg.2 hx).symm

/-- Mizar `TMAP_1:66`: if `g` agrees with `g1` on `X1 ⊆ X0`, then `g|X1 = g1`. -/
theorem th66 {X0 X1 Y : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X1 X0)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {g g1 : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier)
    (hg1 : FUNCT_2.isFunctionOf g1 X1.carrier Y.carrier)
    (hagree : ∀ x, x ∈ X1.carrier → FUNCT_1.apply g x = FUNCT_1.apply g1 x) :
    restrictMap g X1 = g1 :=
  th53 hsub hYne hg hg1 hagree

/-- Mizar `TMAP_1:67` (`Th67`): `g = g|X0`. -/
theorem th67 {X0 Y : TopStruct.{u}} (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier) :
    g = restrictMap g X0 :=
  th54 rfl hYne hg

/-- Mizar `TMAP_1:68` (`Th68`): `g.:A = (g|X1).:A` for `A ⊆ [#]X1`. -/
theorem th68 {X1 : TopStruct.{u}} {g A : TarskiSet.{u}} (hA : A ⊆ X1.carrier) :
    RELAT_1.image g A = RELAT_1.image (restrictMap g X1) A :=
  th55 hA

/-- Mizar `TMAP_1:69`: `g"B = (g|X1)"B` when `g"B ⊆ [#]X1`. -/
theorem th69 {X1 : TopStruct.{u}} {g B : TarskiSet.{u}}
    (hpre : RELAT_1.invimage g B ⊆ X1.carrier) :
    RELAT_1.invimage g B = RELAT_1.invimage (restrictMap g X1) B :=
  th56 hpre

/-- Mizar `TMAP_1:70` (`Th70`): if `g = f|X0` and `X1 ⊆ X0`, then `g|X1 = f|X1`. -/
theorem th70 {X0 X1 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X1 X0)
    {f g : TarskiSet.{u}} (heq : g = restrictMap f X0) :
    restrictMap g X1 = restrictMap f X1 := by
  subst heq; unfold restrictMap
  exact RELAT_1.th74 hsub.1

/-- Mizar `TMAP_1:71` (`Th71`): if `X1 ⊆ X0`, then `(f|X0)|X1 = f|X1`. -/
theorem th71 {X0 X1 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X1 X0)
    (f : TarskiSet.{u}) :
    restrictMap (restrictMap f X0) X1 = restrictMap f X1 :=
  th70 hsub rfl

/-- Mizar `TMAP_1:72` (`Th72`): if `X2 ⊆ X1`, then `(g|X1)|X2 = g|X2`. -/
theorem th72 {X1 X2 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X2 X1)
    (g : TarskiSet.{u}) :
    restrictMap (restrictMap g X1) X2 = restrictMap g X2 :=
  th71 hsub g

/-- Mizar `TMAP_1:73`: if `f = g`, then `g|X1 = f0 ↔ f|X1 = f0`. -/
theorem th73 {X1 : TopStruct.{u}} {f g f0 : TarskiSet.{u}} (heq : f = g) :
    restrictMap g X1 = f0 ↔ restrictMap f X1 = f0 := by
  subst heq; exact Iff.rfl

/-- Mizar `TMAP_1:74` (`Th74`): if `X1 ⊆ X0` and `g` is continuous at `x0 ∈ X1`,
then `g|X1` is continuous at `x0`. -/
theorem th74 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X1 X0) {g x0 : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hx : x0 ∈ X1.carrier)
    (hc : isContinuousAt X0 Y g x0) :
    isContinuousAt X1 Y (restrictMap g X1) x0 :=
  th58 h0 hY hsub hg hx hc

/-- Mizar `TMAP_1:75` (`Th75`): if `X1 ⊆ X0` and `f|X0` is continuous at `x0 ∈ X1`,
then `f|X1` is continuous at `x0`. -/
theorem th75 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X1 X0) {f x0 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hx : x0 ∈ X1.carrier)
    (hc : isContinuousAt X0 Y (restrictMap f X0) x0) :
    isContinuousAt X1 Y (restrictMap f X1) x0 := by
  rw [← th71 hsub f]
  exact th74 h0 hY hsub (FUNCT_1.restrict_isFunction hf) hx hc

/-- Mizar `TMAP_1:76` (`Th76`): neighborhood criterion for `g` vs `g|X1`. -/
theorem th76 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X1 X0) {g A x0 : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hA1 : A ⊆ X1.carrier)
    (hAnb : CONNSP_2.isNeighborhoodOfPoint X0 x0 A) :
    isContinuousAt X0 Y g x0 ↔ isContinuousAt X1 Y (restrictMap g X1) x0 :=
  th59 h0 hY hsub hg hA1 hAnb

/-- Mizar `TMAP_1:77` (`Th77`): open set in `X0` criterion for `g` vs `g|X1`. -/
theorem th77 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X1 X0) {g A x0 : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hAsub : A ⊆ X0.carrier)
    (hAop : PRE_TOPC.isOpen X0 A) (hxA : x0 ∈ A) (hA1 : A ⊆ X1.carrier) :
    isContinuousAt X0 Y g x0 ↔ isContinuousAt X1 Y (restrictMap g X1) x0 :=
  th60 h0 hY hsub hg hAsub hAop hxA hA1

/-- Mizar `TMAP_1:78`: open set in `X` criterion for `g` vs `g|X1`. -/
theorem th78 {X X0 X1 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (h0 : PRE_TOPC.isSubSpace X0 X) (h10 : PRE_TOPC.isSubSpace X1 X0)
    {g A x0 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hAsub : A ⊆ X.carrier) (hAop : PRE_TOPC.isOpen X A) (hxA : x0 ∈ A) (hA1 : A ⊆ X1.carrier) :
    isContinuousAt X0 Y g x0 ↔ isContinuousAt X1 Y (restrictMap g X1) x0 := by
  have h0t := isSubSpace_topSpace hX h0
  have hA0 : A ⊆ X0.carrier := fun z hz => h10.1 z (hA1 z hz)
  have hAop0 : PRE_TOPC.isOpen X0 A :=
    (h0.2 A hA0).mpr ⟨A, hAsub, hAop, eq_of_sub
      (fun z hz => (XBOOLE_0.def4 _ _ z).mpr ⟨hz, hA0 z hz⟩)
      (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1)⟩
  exact th77 h0t hY h10 hg hA0 hAop0 hxA hA1

/-- Mizar `TMAP_1:79` (`Th79`): if `X1` is open in `X0`, then `g is_continuous_at x0 ↔ g|X1 is_continuous_at x0`. -/
theorem th79 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hsub : PRE_TOPC.isSubSpace X1 X0) (h1op : TSEP_1.isOpenSubSpace X0 X1)
    {g x0 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hx : x0 ∈ X1.carrier) :
    isContinuousAt X0 Y g x0 ↔ isContinuousAt X1 Y (restrictMap g X1) x0 :=
  th61 h0 hY hsub h1op hg hx

/-- Mizar `TMAP_1:80`: if `X1` is open in `X` and `X1 ⊆ X0`, then `g is_continuous_at x0 ↔ g|X1 is_continuous_at x0`. -/
theorem th80 {X X0 X1 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (h0 : PRE_TOPC.isSubSpace X0 X) (h1 : PRE_TOPC.isSubSpace X1 X)
    (h10 : PRE_TOPC.isSubSpace X1 X0) (h1op : TSEP_1.isOpenSubSpace X X1)
    {g x0 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hx : x0 ∈ X1.carrier) :
    isContinuousAt X0 Y g x0 ↔ isContinuousAt X1 Y (restrictMap g X1) x0 :=
  th78 hX hY h0 h10 hg h1.1 ((TSEP_1.th16 h1 rfl).mp h1op) hx (fun _ h => h)

/-- Mizar `TMAP_1:81` (`Th81`): if `X1 = X0`, then `g|X1 is_continuous_at x → g is_continuous_at x`. -/
theorem th81 {X0 X1 Y : TopStruct.{u}} (heq : X1 = X0)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {g x : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier)
    (hc : isContinuousAt X1 Y (restrictMap g X1) x) :
    isContinuousAt X0 Y g x := by
  subst heq
  rwa [← th67 hYne hg] at hc

/-- Mizar `TMAP_1:82` (`Th82`): if `g : X0 → Y` is continuous and `X1 ⊆ X0`, then `g|X1` is continuous. -/
theorem th82 {X0 X1 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X1 X0)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier)
    (hc : PRE_TOPC.isContinuous X0 Y g) :
    PRE_TOPC.isContinuous X1 Y (restrictMap g X1) :=
  restrictMap_continuous h0 hY hYne hsub hg hc

/-- Mizar `TMAP_1:83` (`Th83`): if `X2 ⊆ X1 ⊆ X0` and `g|X1` is continuous, then `g|X2` is continuous. -/
theorem th83 {X0 X1 X2 Y : TopStruct.{u}} (h0 : PRE_TOPC.isTopSpace X0) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h10 : PRE_TOPC.isSubSpace X1 X0) (h21 : PRE_TOPC.isSubSpace X2 X1)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X0.carrier Y.carrier)
    (hc : PRE_TOPC.isContinuous X1 Y (restrictMap g X1)) :
    PRE_TOPC.isContinuous X2 Y (restrictMap g X2) := by
  rw [← th72 h21 g]
  exact th82 (isSubSpace_topSpace h0 h10) hY hYne h21 (restrict_isFunctionOf hg hYne h10.1) hc

/-- Mizar `TMAP_1:def 6`: inclusion mapping `incl X0 = (id X)|X0`. -/
noncomputable def incl (X0 : TopStruct.{u}) : TarskiSet.{u} :=
  RELAT_1.id X0.carrier

theorem incl_isFunctionOf {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X) :
    FUNCT_2.isFunctionOf (incl X0) X0.carrier X.carrier := by
  unfold incl
  have hfun : FUNCT_1.isFunction (RELAT_1.id X0.carrier) := FUNCT_1.id_isFunction X0.carrier
  have hdom : RELAT_1.dom (RELAT_1.id X0.carrier) = X0.carrier := (RELAT_1.th45 (X := X0.carrier)).1
  have hrng : RELAT_1.rng (RELAT_1.id X0.carrier) ⊆ X.carrier := by
    rw [(RELAT_1.th45 (X := X0.carrier)).2]; exact hsub.1
  exact FUNCT_2.functionOf_of hfun hdom hrng

/-- Mizar `TMAP_1:84`: `(incl X0).x = x` for `x ∈ [#]X0`. -/
theorem th84 {X0 : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ X0.carrier) :
    FUNCT_1.apply (incl X0) x = x :=
  FUNCT_1.th18 hx

/-- Mizar `TMAP_1:85`: if `f0.x = x` for all `x ∈ [#]X0`, then `incl X0 = f0`. -/
theorem th85 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {f0 : TarskiSet.{u}} (hf0 : FUNCT_2.isFunctionOf f0 X0.carrier X.carrier)
    (hagree : ∀ x, x ∈ X0.carrier → x = FUNCT_1.apply f0 x) :
    incl X0 = f0 := by
  apply func_ext (incl_isFunctionOf hsub) hf0 hXne
  intro x hx
  rw [th84 hx]
  exact hagree x hx

/-- Mizar `TMAP_1:86`: `f|X0 = f * (incl X0)`. -/
theorem th86 {X X0 Y : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    restrictMap f X0 = RELAT_1.comp (incl X0) f := by
  have hi := incl_isFunctionOf hsub
  have hcomp := comp_isFunctionOf hi hf hXne hYne
  apply func_ext (restrict_isFunctionOf hf hYne hsub.1) hcomp hYne
  intro x hx
  rw [FUNCT_1.th49 (func_isFun hf).2 hx, FUNCT_1.th13 (func_isFun hi).2 (func_isFun hf).2 (func_dom hi hXne ▸ hx), th84 hx]

/-- Mizar `TMAP_1:87`: `incl X0` is a continuous function from `X0` to `X`. -/
theorem th87 {X X0 : TopStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X) :
    PRE_TOPC.isContinuous X0 X (incl X0) := by
  have hi := incl_isFunctionOf hsub
  refine (continuous_iff_open_preimage hXne hi).mpr (fun G hG hGop => ?_)
  have heq : RELAT_1.invimage (incl X0) G = G ∩ X0.carrier := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.def7 (func_isFun hi).2, func_dom hi hXne, XBOOLE_0.def4]
    constructor
    · rintro ⟨hx0, hfx⟩; rw [th84 hx0] at hfx; exact ⟨hfx, hx0⟩
    · rintro ⟨hxG, hx0⟩; exact ⟨hx0, by rw [th84 hx0]; exact hxG⟩
  rw [heq]
  exact (hsub.2 _ (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2)).mpr ⟨G, hG, hGop, rfl⟩


/-! ## 4. A Modification of the Topology of Topological Spaces (`Def7`–`Def11`, `Th88`–`Th110`) -/

/-- Mizar `TMAP_1:def 7`: `A-extension_of_the_topology_of X = { H ∪ (G ∩ A) : H, G ∈ τ_X }`. -/
noncomputable def extTopology (X : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun U =>
    ∃ H G, H ⊆ X.carrier ∧ G ⊆ X.carrier ∧ H ∈ X.topology ∧ G ∈ X.topology ∧ U = H ∪ (G ∩ A))

theorem extTopology_family (X : TopStruct.{u}) (A : TarskiSet.{u}) :
    extTopology X A ⊆ ZFMISC_1.bool X.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem mem_extTopology_iff {X : TopStruct.{u}} {A U : TarskiSet.{u}} :
    U ∈ extTopology X A ↔
      ∃ H G, H ⊆ X.carrier ∧ G ⊆ X.carrier ∧ H ∈ X.topology ∧ G ∈ X.topology ∧ U = H ∪ (G ∩ A) := by
  unfold extTopology
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨H, G, hH, hG, hHop, hGop, rfl⟩
    refine ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun z hz => ?_), H, G, hH, hG, hHop, hGop, rfl⟩
    rcases (XBOOLE_0.def3 _ _ z).mp hz with hzH | hzGA
    · exact hH z hzH
    · exact hG z ((XBOOLE_0.def4 _ _ z).mp hzGA).1

/-- Mizar `TMAP_1:88` (`Th88`): `the topology of X ⊆ A-extension_of_the_topology_of X`. -/
theorem th88 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (A : TarskiSet.{u}) :
    X.topology ⊆ extTopology X A := by
  intro H hH
  have hHsub := isOpen_sub_carrier hH
  refine mem_extTopology_iff.mpr ⟨H, (∅ : TarskiSet.{u}), hHsub,
    XBOOLE_1.th2, hH, empty_isOpen hX, ?_⟩
  apply TARSKI.extensionality; intro z
  simp only [XBOOLE_0.def3, XBOOLE_0.def4]
  exact ⟨fun hz => Or.inl hz, fun h => h.elim id (fun ⟨h0, _⟩ => (not_mem_empty z h0).elim)⟩

/-- Mizar `TMAP_1:89` (`Th89`): `{ G ∩ A : G ∈ τ_X } ⊆ A-extension_of_the_topology_of X`. -/
theorem th89 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (A : TarskiSet.{u}) :
    AXIOMS.sep (ZFMISC_1.bool X.carrier)
      (fun D => ∃ G, G ⊆ X.carrier ∧ G ∈ X.topology ∧ D = G ∩ A) ⊆ extTopology X A := by
  intro D hD
  rcases ((AXIOMS.sep_iff _ _ D).mp hD).2 with ⟨G, hG, hGop, rfl⟩
  refine mem_extTopology_iff.mpr ⟨(∅ : TarskiSet.{u}), G, XBOOLE_1.th2, hG, empty_isOpen hX, hGop, ?_⟩
  apply TARSKI.extensionality; intro z
  simp only [XBOOLE_0.def3]
  exact ⟨fun hz => Or.inr hz, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩

/-- Mizar `TMAP_1:90` (`Th90`): if `C ∈ τ_X` and `D = G ∩ A` with `G ∈ τ_X`,
then `C ∪ D` and `C ∩ D` lie in `A-extension_of_the_topology_of X`. -/
theorem th90 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A C D : TarskiSet.{u}}
    (hCop : C ∈ X.topology)
    (hD : ∃ G, G ⊆ X.carrier ∧ G ∈ X.topology ∧ D = G ∩ A) :
    C ∪ D ∈ extTopology X A ∧ C ∩ D ∈ extTopology X A := by
  rcases hD with ⟨G, hG, hGop, rfl⟩
  have hCsub := isOpen_sub_carrier hCop
  constructor
  · exact mem_extTopology_iff.mpr ⟨C, G, hCsub, hG, hCop, hGop, rfl⟩
  · refine mem_extTopology_iff.mpr ⟨(∅ : TarskiSet.{u}), C ∩ G, XBOOLE_1.th2,
      fun z hz => hCsub z ((XBOOLE_0.def4 _ _ z).mp hz).1, empty_isOpen hX,
      hX.2.2 C G hCsub hG hCop hGop, ?_⟩
    apply TARSKI.extensionality; intro z
    simp only [XBOOLE_0.def3, XBOOLE_0.def4]
    exact ⟨fun ⟨h1, h2, h3⟩ => Or.inr ⟨⟨h1, h2⟩, h3⟩,
           fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩)⟩

/-- Mizar `TMAP_1:91` (`Th91`): `A ∈ A-extension_of_the_topology_of X`. -/
theorem th91 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    A ∈ extTopology X A := by
  refine mem_extTopology_iff.mpr ⟨(∅ : TarskiSet.{u}), X.carrier, XBOOLE_1.th2,
    fun _ h => h, empty_isOpen hX, hX.1, ?_⟩
  apply TARSKI.extensionality; intro z
  simp only [XBOOLE_0.def3, XBOOLE_0.def4]
  exact ⟨fun hz => Or.inr ⟨hA z hz, hz⟩,
         fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) (fun ⟨_, hz⟩ => hz)⟩

/-- Mizar `TMAP_1:92` (`Th92`): `A ∈ τ_X ↔ τ_X = A-extension_of_the_topology_of X`. -/
theorem th92 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    A ∈ X.topology ↔ X.topology = extTopology X A := by
  constructor
  · intro hAop
    apply eq_of_sub (th88 hX A)
    intro U hU
    rcases mem_extTopology_iff.mp hU with ⟨H, G, hH, hG, hHop, hGop, rfl⟩
    have hGAop : G ∩ A ∈ X.topology := hX.2.2 G A hG hA hGop hAop
    have hGAsub : G ∩ A ⊆ X.carrier := fun z hz => hG z ((XBOOLE_0.def4 _ _ z).mp hz).1
    have hU2 : TARSKI.union (TARSKI.upair H (G ∩ A)) = H ∪ (G ∩ A) := by
      apply TARSKI.extensionality; intro z
      rw [TARSKI.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨S, hzS, hS⟩ => (TARSKI.def2 _ _ S).mp hS |>.elim (· ▸ Or.inl hzS) (· ▸ Or.inr hzS),
             fun h => h.elim (fun h1 => ⟨H, h1, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩)
                             (fun h2 => ⟨G ∩ A, h2, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩)⟩
    rw [← hU2]
    refine hX.2.1 _ (fun S hS => ?_) (fun S hS => ?_)
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl
      · exact (ZFMISC_1.def1 _ _).mpr hH
      · exact (ZFMISC_1.def1 _ _).mpr hGAsub
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl <;> assumption
  · intro heq
    rw [heq]; exact th91 hX hA

/-- Mizar `TMAP_1:def 8`: `X modified_with_respect_to A`. -/
noncomputable def modifiedTop (X : TopStruct.{u}) (A : TarskiSet.{u}) : TopStruct.{u} where
  carrier := X.carrier
  topology := extTopology X A
  topology_family := extTopology_family X A

/-- Cluster registration: `X modified_with_respect_to A` is a `TopSpace`. -/
theorem modifiedTop_isTopSpace {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (A : TarskiSet.{u}) :
    PRE_TOPC.isTopSpace (modifiedTop X A) := by
  refine ⟨th88 hX A X.carrier hX.1, ?_, ?_⟩
  · intro F _ hFt
    let FH := AXIOMS.sep X.topology (fun H => ∃ G, G ⊆ X.carrier ∧ G ∈ X.topology ∧ H ∪ (G ∩ A) ∈ F)
    let FG := AXIOMS.sep X.topology (fun G => ∃ H, H ⊆ X.carrier ∧ H ∈ X.topology ∧ H ∪ (G ∩ A) ∈ F)
    have hFHopen : TARSKI.union FH ∈ X.topology :=
      hX.2.1 FH (fun H hH => X.topology_family H ((AXIOMS.sep_iff _ _ H).mp hH).1)
        (fun H hH => ((AXIOMS.sep_iff _ _ H).mp hH).1)
    have hFGopen : TARSKI.union FG ∈ X.topology :=
      hX.2.1 FG (fun G hG => X.topology_family G ((AXIOMS.sep_iff _ _ G).mp hG).1)
        (fun G hG => ((AXIOMS.sep_iff _ _ G).mp hG).1)
    refine mem_extTopology_iff.mpr ⟨TARSKI.union FH, TARSKI.union FG,
      isOpen_sub_carrier hFHopen, isOpen_sub_carrier hFGopen, hFHopen, hFGopen, ?_⟩
    apply TARSKI.extensionality; intro z
    rw [TARSKI.def4, XBOOLE_0.def3, TARSKI.def4, XBOOLE_0.def4, TARSKI.def4]
    constructor
    · rintro ⟨U, hzU, hUF⟩
      rcases mem_extTopology_iff.mp (hFt U hUF) with ⟨H, G, hH, hG, hHop, hGop, rfl⟩
      rcases (XBOOLE_0.def3 _ _ z).mp hzU with hzH | hzGA
      · exact Or.inl ⟨H, hzH, (AXIOMS.sep_iff _ _ H).mpr ⟨hHop, G, hG, hGop, hUF⟩⟩
      · rcases (XBOOLE_0.def4 _ _ z).mp hzGA with ⟨hzG, hzA⟩
        exact Or.inr ⟨⟨G, hzG, (AXIOMS.sep_iff _ _ G).mpr ⟨hGop, H, hH, hHop, hUF⟩⟩, hzA⟩
    · rintro (⟨H, hzH, hHF⟩ | ⟨⟨G, hzG, hGF⟩, hzA⟩)
      · rcases ((AXIOMS.sep_iff _ _ H).mp hHF).2 with ⟨G, _, _, hUF⟩
        exact ⟨H ∪ (G ∩ A), (XBOOLE_0.def3 _ _ z).mpr (Or.inl hzH), hUF⟩
      · rcases ((AXIOMS.sep_iff _ _ G).mp hGF).2 with ⟨H, _, _, hUF⟩
        exact ⟨H ∪ (G ∩ A), (XBOOLE_0.def3 _ _ z).mpr (Or.inr ((XBOOLE_0.def4 _ _ z).mpr ⟨hzG, hzA⟩)), hUF⟩
  · intro U1 U2 _ _ hU1 hU2
    rcases mem_extTopology_iff.mp hU1 with ⟨H1, G1, hH1, hG1, hH1op, hG1op, rfl⟩
    rcases mem_extTopology_iff.mp hU2 with ⟨H2, G2, hH2, hG2, hH2op, hG2op, rfl⟩
    have hH12 : H1 ∩ H2 ∈ X.topology := hX.2.2 H1 H2 hH1 hH2 hH1op hH2op
    have hH1G2 : H1 ∩ G2 ∈ X.topology := hX.2.2 H1 G2 hH1 hG2 hH1op hG2op
    have hG1H2 : G1 ∩ H2 ∈ X.topology := hX.2.2 G1 H2 hG1 hH2 hG1op hH2op
    have hG1G2 : G1 ∩ G2 ∈ X.topology := hX.2.2 G1 G2 hG1 hG2 hG1op hG2op
    let GG := AXIOMS.sep X.topology (fun S => S = H1 ∩ G2 ∨ S = G1 ∩ H2 ∨ S = G1 ∩ G2)
    have hGGop : TARSKI.union GG ∈ X.topology :=
      hX.2.1 GG (fun S hS => X.topology_family S ((AXIOMS.sep_iff _ _ S).mp hS).1)
        (fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1)
    refine mem_extTopology_iff.mpr ⟨H1 ∩ H2, TARSKI.union GG,
      isOpen_sub_carrier hH12, isOpen_sub_carrier hGGop, hH12, hGGop, ?_⟩
    apply TARSKI.extensionality; intro z
    simp only [XBOOLE_0.def4, XBOOLE_0.def3, TARSKI.def4]
    constructor
    · rintro ⟨hzH1 | ⟨hzG1, hzA⟩, hzH2 | ⟨hzG2, hzA2⟩⟩
      · exact Or.inl ⟨hzH1, hzH2⟩
      · exact Or.inr ⟨⟨H1 ∩ G2, (XBOOLE_0.def4 _ _ z).mpr ⟨hzH1, hzG2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hH1G2, Or.inl rfl⟩⟩, hzA2⟩
      · exact Or.inr ⟨⟨G1 ∩ H2, (XBOOLE_0.def4 _ _ z).mpr ⟨hzG1, hzH2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hG1H2, Or.inr (Or.inl rfl)⟩⟩, hzA⟩
      · exact Or.inr ⟨⟨G1 ∩ G2, (XBOOLE_0.def4 _ _ z).mpr ⟨hzG1, hzG2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hG1G2, Or.inr (Or.inr rfl)⟩⟩, hzA⟩
    · rintro (⟨hzH1, hzH2⟩ | ⟨⟨S, hzS, hSGG⟩, hzA⟩)
      · exact ⟨Or.inl hzH1, Or.inl hzH2⟩
      · rcases ((AXIOMS.sep_iff _ _ S).mp hSGG).2 with rfl | rfl | rfl
        · rcases (XBOOLE_0.def4 _ _ z).mp hzS with ⟨hzH1, hzG2⟩
          exact ⟨Or.inl hzH1, Or.inr ⟨hzG2, hzA⟩⟩
        · rcases (XBOOLE_0.def4 _ _ z).mp hzS with ⟨hzG1, hzH2⟩
          exact ⟨Or.inr ⟨hzG1, hzA⟩, Or.inl hzH2⟩
        · rcases (XBOOLE_0.def4 _ _ z).mp hzS with ⟨hzG1, hzG2⟩
          exact ⟨Or.inr ⟨hzG1, hzA⟩, Or.inr ⟨hzG2, hzA⟩⟩

/-- Cluster registration: `modifiedTop X A` is non-empty when `X` is non-empty. -/
theorem modifiedTop_nonempty {X : TopStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (A : TarskiSet.{u}) :
    (modifiedTop X A).carrier ≠ (∅ : TarskiSet.{u}) := hne

/-- Mizar `TMAP_1:93`: carrier and topology of `X modified_with_respect_to A`. -/
theorem th93 (X : TopStruct.{u}) (A : TarskiSet.{u}) :
    (modifiedTop X A).carrier = X.carrier ∧ (modifiedTop X A).topology = extTopology X A :=
  ⟨rfl, rfl⟩

/-- Mizar `TMAP_1:94` (`Th94`): `A` is open in `X modified_with_respect_to A`. -/
theorem th94 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    PRE_TOPC.isOpen (modifiedTop X A) A :=
  th91 hX hA

/-- Mizar `TMAP_1:95` (`Th95`): `A` is open in `X` iff `X = X modified_with_respect_to A`. -/
theorem th95 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    PRE_TOPC.isOpen X A ↔ X = modifiedTop X A := by
  constructor
  · intro hAop
    exact topStruct_eq rfl ((th92 hX hA).mp hAop)
  · intro heq
    exact (th92 hX hA).mpr (congrArg (fun T => T.topology) heq)

/-- Mizar `TMAP_1:def 9`: `modid(X, A) = id [#]X : X → X modified_with_respect_to A`. -/
noncomputable def modid (X : TopStruct.{u}) (_A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.id X.carrier

theorem modid_isFunctionOf (X : TopStruct.{u}) (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (modid X A) X.carrier (modifiedTop X A).carrier := by
  unfold modid
  exact FUNCT_2.functionOf_of (FUNCT_1.id_isFunction X.carrier)
    (RELAT_1.th45 (X := X.carrier)).1 (by rw [(RELAT_1.th45 (X := X.carrier)).2]; exact fun _ h => h)

/-- Mizar `TMAP_1:96` (`Th96`): if `x ∉ A`, then `modid(X, A) is_continuous_at x`. -/
theorem th96 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (A : TarskiSet.{u})
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) (hnot : x ∉ A) :
    isContinuousAt X (modifiedTop X A) (modid X A) x := by
  apply (th43 hX (modifiedTop_isTopSpace hX A)).mpr
  intro U _ hUop hfx
  unfold modid at hfx ⊢
  rw [FUNCT_1.th18 hx] at hfx
  rcases mem_extTopology_iff.mp hUop with ⟨H, G, hH, _, hHop, _, rfl⟩
  have hxH : x ∈ H := by
    rcases (XBOOLE_0.def3 _ _ x).mp hfx with h | h
    · exact h
    · exact (hnot ((XBOOLE_0.def4 _ _ x).mp h).2).elim
  refine ⟨H, hH, hHop, hxH, fun y hy => ?_⟩
  rcases (FUNCT_1.def6 (FUNCT_1.id_isFunction X.carrier).2).mp hy with ⟨z, hzdom, hzH, rfl⟩
  rw [(RELAT_1.th45 (X := X.carrier)).1] at hzdom
  rw [FUNCT_1.th18 hzdom]
  exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl hzH)

/-- Mizar `TMAP_1:97` (`Th97`): if `[#]X0 misses A`, then `modid(X, A)|X0` is continuous at every `x0 ∈ X0`. -/
theorem th97 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (hmiss : XBOOLE_0.misses X0.carrier A)
    {x0 : TarskiSet.{u}} (hx0 : x0 ∈ X0.carrier) :
    isContinuousAt X0 (modifiedTop X A) (restrictMap (modid X A) X0) x0 := by
  have hnot : x0 ∉ A := fun hxA => not_mem_empty x0 (hmiss ▸ (XBOOLE_0.def4 _ _ x0).mpr ⟨hx0, hxA⟩)
  exact th58 hX (modifiedTop_isTopSpace hX A) hsub (FUNCT_1.id_isFunction X.carrier) hx0
    (th96 hX A (hsub.1 x0 hx0) hnot)

/-- Mizar `TMAP_1:98` (`Th98`): if `[#]X0 = A`, then `modid(X, A)|X0` is continuous at every `x0 ∈ X0`. -/
theorem th98 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (heq : X0.carrier = A) {x0 : TarskiSet.{u}} (hx0 : x0 ∈ X0.carrier) :
    isContinuousAt X0 (modifiedTop X A) (restrictMap (modid X A) X0) x0 := by
  have h0t := isSubSpace_topSpace hX hsub
  apply (th43 h0t (modifiedTop_isTopSpace hX A)).mpr
  intro U _ hUop hfx
  unfold restrictMap modid at hfx ⊢
  rw [FUNCT_1.th49 (FUNCT_1.id_isFunction X.carrier).2 hx0, FUNCT_1.th18 (hsub.1 x0 hx0)] at hfx
  rcases mem_extTopology_iff.mp hUop with ⟨H, G, hH, hG, hHop, hGop, rfl⟩
  have hHGop : H ∪ G ∈ X.topology := by
    have hU2 : TARSKI.union (TARSKI.upair H G) = H ∪ G := by
      apply TARSKI.extensionality; intro z
      rw [TARSKI.def4, XBOOLE_0.def3]
      exact ⟨fun ⟨S, hzS, hS⟩ => (TARSKI.def2 _ _ S).mp hS |>.elim (· ▸ Or.inl hzS) (· ▸ Or.inr hzS),
             fun h => h.elim (fun h1 => ⟨H, h1, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩)
                             (fun h2 => ⟨G, h2, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩)⟩
    rw [← hU2]
    refine hX.2.1 _ (fun S hS => ?_) (fun S hS => ?_)
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl
      · exact (ZFMISC_1.def1 _ _).mpr hH
      · exact (ZFMISC_1.def1 _ _).mpr hG
    · rcases (TARSKI.def2 _ _ S).mp hS with rfl | rfl <;> assumption
  have hHGsub : H ∪ G ⊆ X.carrier := isOpen_sub_carrier hHGop
  have hWsub : (H ∪ G) ∩ X0.carrier ⊆ X0.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hWop : PRE_TOPC.isOpen X0 ((H ∪ G) ∩ X0.carrier) :=
    (hsub.2 _ hWsub).mpr ⟨H ∪ G, hHGsub, hHGop, rfl⟩
  have hxW : x0 ∈ (H ∪ G) ∩ X0.carrier := by
    refine (XBOOLE_0.def4 _ _ x0).mpr ⟨?_, hx0⟩
    rcases (XBOOLE_0.def3 _ _ x0).mp hfx with h | h
    · exact (XBOOLE_0.def3 _ _ x0).mpr (Or.inl h)
    · exact (XBOOLE_0.def3 _ _ x0).mpr (Or.inr ((XBOOLE_0.def4 _ _ x0).mp h).1)
  refine ⟨(H ∪ G) ∩ X0.carrier, hWsub, hWop, hxW, fun y hy => ?_⟩
  rcases (FUNCT_1.def6 (FUNCT_1.restrict_isFunction (FUNCT_1.id_isFunction X.carrier)).2).mp hy with
    ⟨z, _, hzW, rfl⟩
  rcases (XBOOLE_0.def4 _ _ z).mp hzW with ⟨hzHG, hz0⟩
  rw [FUNCT_1.th49 (FUNCT_1.id_isFunction X.carrier).2 hz0, FUNCT_1.th18 (hsub.1 z hz0)]
  rcases (XBOOLE_0.def3 _ _ z).mp hzHG with hzH | hzG
  · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl hzH)
  · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr ((XBOOLE_0.def4 _ _ z).mpr ⟨hzG, heq ▸ hz0⟩))

/-- Mizar `TMAP_1:99` (`Th99`): if `[#]X0 misses A`, then `modid(X, A)|X0` is continuous. -/
theorem th99 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (hmiss : XBOOLE_0.misses X0.carrier A) :
    PRE_TOPC.isContinuous X0 (modifiedTop X A) (restrictMap (modid X A) X0) :=
  (th44 (isSubSpace_topSpace hX hsub) (modifiedTop_isTopSpace hX A) hXne
    (restrict_isFunctionOf (modid_isFunctionOf X A) hXne hsub.1)).mpr
    (fun _ hx0 => th97 hX hsub hmiss hx0)

/-- Mizar `TMAP_1:100` (`Th100`): if `[#]X0 = A`, then `modid(X, A)|X0` is continuous. -/
theorem th100 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (heq : X0.carrier = A) :
    PRE_TOPC.isContinuous X0 (modifiedTop X A) (restrictMap (modid X A) X0) :=
  (th44 (isSubSpace_topSpace hX hsub) (modifiedTop_isTopSpace hX A) hXne
    (restrict_isFunctionOf (modid_isFunctionOf X A) hXne hsub.1)).mpr
    (fun _ hx0 => th98 hX hsub heq hx0)

/-- Mizar `TMAP_1:101` (`Th101`): `A` is open in `X` iff `modid(X, A)` is continuous. -/
theorem th101 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    PRE_TOPC.isOpen X A ↔ PRE_TOPC.isContinuous X (modifiedTop X A) (modid X A) := by
  have hm := modid_isFunctionOf X A
  rw [continuous_iff_open_preimage (Y := modifiedTop X A) hXne hm]
  have hpre_id : ∀ G, G ⊆ X.carrier → RELAT_1.invimage (modid X A) G = G := by
    intro G hG
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.def7 (func_isFun hm).2, func_dom hm hXne]
    constructor
    · rintro ⟨hx, hfx⟩; unfold modid at hfx; rw [FUNCT_1.th18 hx] at hfx; exact hfx
    · intro hxG; refine ⟨hG x hxG, ?_⟩; unfold modid; rw [FUNCT_1.th18 (hG x hxG)]; exact hxG
  constructor
  · intro hAop G hG hGop
    rw [hpre_id G hG]
    have heq := (th92 hX hA).mp hAop
    change G ∈ X.topology
    rw [heq]; exact hGop
  · intro hc
    have h := hc A hA (th94 hX hA)
    rwa [hpre_id A hA] at h

/-- Mizar `TMAP_1:def 10`: `X modified_with_respect_to X0`. -/
noncomputable def modifiedTopSub (X X0 : TopStruct.{u}) : TopStruct.{u} :=
  modifiedTop X X0.carrier

/-- Mizar `TMAP_1:102` (`Th102`): carrier and topology of `X modified_with_respect_to X0`. -/
theorem th102 (X X0 : TopStruct.{u}) :
    (modifiedTopSub X X0).carrier = X.carrier ∧
    (modifiedTopSub X X0).topology = extTopology X X0.carrier :=
  ⟨rfl, rfl⟩

/-- Mizar `TMAP_1:103`: any subspace `Y0` of `X modified_with_respect_to X0` with `[#]Y0 = [#]X0` is open. -/
theorem th103 {X X0 Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub0 : PRE_TOPC.isSubSpace X0 X)
    (hsubY : PRE_TOPC.isSubSpace Y0 (modifiedTopSub X X0))
    (hcar : Y0.carrier = X0.carrier) :
    TSEP_1.isOpenSubSpace (modifiedTopSub X X0) Y0 :=
  (TSEP_1.th16 hsubY rfl).mpr (hcar ▸ th94 hX hsub0.1)

/-- Mizar `TMAP_1:104`: `X0` is open in `X` iff `X = X modified_with_respect_to X0`. -/
theorem th104 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) :
    TSEP_1.isOpenSubSpace X X0 ↔ X = modifiedTopSub X X0 := by
  rw [TSEP_1.th16 hsub rfl]
  exact th95 hX hsub.1

/-- Mizar `TMAP_1:def 11`: `modid(X, X0)`. -/
noncomputable def modidSub (X X0 : TopStruct.{u}) : TarskiSet.{u} :=
  modid X X0.carrier

/-- Mizar `TMAP_1:105`: `modid(X, X0) = id X`. -/
theorem th105 (X X0 : TopStruct.{u}) :
    modidSub X X0 = RELAT_1.id X.carrier := rfl

/-- Mizar `TMAP_1:106` (`Th106`): if `X0 misses X1`, then `modid(X, X0)|X1` is continuous at `x1`. -/
theorem th106 {X X0 X1 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X)
    (hmiss : TSEP_1.missesSubSpace X0.toOneSorted X1.toOneSorted)
    {x1 : TarskiSet.{u}} (hx1 : x1 ∈ X1.carrier) :
    isContinuousAt X1 (modifiedTopSub X X0) (restrictMap (modidSub X X0) X1) x1 := by
  have hm : XBOOLE_0.misses X1.carrier X0.carrier := by
    unfold TSEP_1.missesSubSpace at hmiss
    unfold XBOOLE_0.misses at hmiss ⊢
    rwa [XBOOLE_0.inter_comm]
  exact th97 hX h1 hm hx1

/-- Mizar `TMAP_1:107` (`Th107`): `modid(X, X0)|X0` is continuous at every `x0 ∈ X0`. -/
theorem th107 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h0 : PRE_TOPC.isSubSpace X0 X) {x0 : TarskiSet.{u}} (hx0 : x0 ∈ X0.carrier) :
    isContinuousAt X0 (modifiedTopSub X X0) (restrictMap (modidSub X X0) X0) x0 :=
  th98 hX h0 rfl hx0

/-- Mizar `TMAP_1:108`: if `X0 misses X1`, then `modid(X, X0)|X1` is continuous. -/
theorem th108 {X X0 X1 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X)
    (hmiss : TSEP_1.missesSubSpace X0.toOneSorted X1.toOneSorted) :
    PRE_TOPC.isContinuous X1 (modifiedTopSub X X0) (restrictMap (modidSub X X0) X1) := by
  have hm : XBOOLE_0.misses X1.carrier X0.carrier := by
    unfold TSEP_1.missesSubSpace at hmiss
    unfold XBOOLE_0.misses at hmiss ⊢
    rwa [XBOOLE_0.inter_comm]
  exact th99 hX hXne h1 hm

/-- Mizar `TMAP_1:109`: `modid(X, X0)|X0` is continuous. -/
theorem th109 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (h0 : PRE_TOPC.isSubSpace X0 X) :
    PRE_TOPC.isContinuous X0 (modifiedTopSub X X0) (restrictMap (modidSub X X0) X0) :=
  th100 hX hXne h0 rfl

/-- Mizar `TMAP_1:110`: `X0` is open in `X` iff `modid(X, X0)` is continuous. -/
theorem th110 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (h0 : PRE_TOPC.isSubSpace X0 X) :
    TSEP_1.isOpenSubSpace X X0 ↔
      PRE_TOPC.isContinuous X (modifiedTopSub X X0) (modidSub X X0) := by
  rw [TSEP_1.th16 h0 rfl]
  exact th101 hX hXne h0.1

/-! ## 5. Continuity of Mappings over the Union of Subspaces (`Th111`–`Th125`) -/

/-- Mizar `TMAP_1:111` (`Th111`): at a common point `x ∈ X1 ∩ X2`,
`g : X1 union X2 → Y` is continuous at `x` iff `g|X1` and `g|X2` are continuous at `x`. -/
theorem th111 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {g x : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hx1 : x ∈ X1.carrier) (hx2 : x ∈ X2.carrier) :
    isContinuousAt (TSEP_1.subspaceUnion X X1 X2) Y g x ↔
      isContinuousAt X1 Y (restrictMap g X1) x ∧ isContinuousAt X2 Y (restrictMap g X2) x := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUt := subspaceUnion_isTopSpace hX h1 h2
  constructor
  · intro hc
    exact ⟨th74 hUt hY h1u hg hx1 hc, th74 hUt hY h2u hg hx2 hc⟩
  · rintro ⟨hc1, hc2⟩
    intro G hG
    have hG1 : CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply (restrictMap g X1) x) G := by
      unfold restrictMap; rw [FUNCT_1.th49 hg.2 hx1]; exact hG
    have hG2 : CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply (restrictMap g X2) x) G := by
      unfold restrictMap; rw [FUNCT_1.th49 hg.2 hx2]; exact hG
    rcases hc1 G hG1 with ⟨H1, hH1, hH1G⟩
    rcases hc2 G hG2 with ⟨H2, hH2, hH2G⟩
    rcases th16 hX h1 h2 hH1 hH2 with ⟨A, hA, hAsub⟩
    refine ⟨A, hA, fun y hy => ?_⟩
    rcases (RELAT_1.def13 g A y).mp hy with ⟨z, hzg, hzA⟩
    rcases (XBOOLE_0.def3 H1 H2 z).mp (hAsub z hzA) with hz1 | hz2
    · apply hH1G y
      rw [← th55 (CONNSP_2.def1 X1 x H1 |>.mp hH1).1]
      exact (RELAT_1.def13 g H1 y).mpr ⟨z, hzg, hz1⟩
    · apply hH2G y
      rw [← th55 (CONNSP_2.def1 X2 x H2 |>.mp hH2).1]
      exact (RELAT_1.def13 g H2 y).mpr ⟨z, hzg, hz2⟩

/-- Mizar `TMAP_1:112`: `f|(X1 union X2) is_continuous_at x ↔ f|X1 is_continuous_at x ∧ f|X2 is_continuous_at x`. -/
theorem th112 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx1 : x ∈ X1.carrier) (hx2 : x ∈ X2.carrier) :
    isContinuousAt (TSEP_1.subspaceUnion X X1 X2) Y (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) x ↔
      isContinuousAt X1 Y (restrictMap f X1) x ∧ isContinuousAt X2 Y (restrictMap f X2) x := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have h := th111 hX hY h1 h2 (g := restrictMap f (TSEP_1.subspaceUnion X X1 X2)) (FUNCT_1.restrict_isFunction hf) hx1 hx2
  rwa [th71 h1u f, th71 h2u f] at h

/-- Mizar `TMAP_1:113`: if `X = X1 union X2`, then at `x ∈ X1 ∩ X2`,
`f is_continuous_at x ↔ f|X1 is_continuous_at x ∧ f|X2 is_continuous_at x`. -/
theorem th113 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    {f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hx1 : x ∈ X1.carrier) (hx2 : x ∈ X2.carrier) :
    isContinuousAt X Y f x ↔
      isContinuousAt X1 Y (restrictMap f X1) x ∧ isContinuousAt X2 Y (restrictMap f X2) x := by
  have h := th112 hX hY h1 h2 (func_isFun hf) hx1 hx2
  rw [← hu, ← th54 rfl hYne hf] at h
  exact h

/-- Mizar `TMAP_1:114` (`Th114`): pasting lemma for weakly separated subspaces `X1, X2`. -/
theorem th114 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y g ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap g X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap g X2) := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUt := subspaceUnion_isTopSpace hX h1 h2
  have h1t := isSubSpace_topSpace hX h1
  have h2t := isSubSpace_topSpace hX h2
  have hg1 := restrict_isFunctionOf hg hYne h1u.1
  have hg2 := restrict_isFunctionOf hg hYne h2u.1
  constructor
  · intro hc
    exact ⟨th82 hUt hY hYne h1u hg hc, th82 hUt hY hYne h2u hg hc⟩
  · rintro ⟨hc1, hc2⟩
    have hwsA : TSEP_1.areWeaklySeparated X X1.carrier X2.carrier :=
      hws X1.carrier X2.carrier h1.1 h2.1 rfl rfl
    apply (th44 hUt hY hYne hg).mpr
    intro x hxU
    have hx12 := (XBOOLE_0.def3 X1.carrier X2.carrier x).mp (TSEP_1.subspaceUnion_carrier X X1 X2 ▸ hxU)
    by_cases hx1 : x ∈ X1.carrier
    · by_cases hx2 : x ∈ X2.carrier
      · exact (th111 hX hY h1 h2 (func_isFun hg) hx1 hx2).mpr
          ⟨(th44 h1t hY hYne hg1).mp hc1 x hx1, (th44 h2t hY hYne hg2).mp hc2 x hx2⟩
      · -- x ∈ X1  X2: X  Cl(X2  X1) is open in X, contains x, and its intersection with X1 ∪ X2 ⊆ X1
        have hsep : CONNSP_1.areSeparated X (XBOOLE_0.sdiffSet X1.carrier X2.carrier)
            (XBOOLE_0.sdiffSet X2.carrier X1.carrier) := hwsA
        have hxD1 : x ∈ XBOOLE_0.sdiffSet X1.carrier X2.carrier :=
          (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hx1, hx2⟩
        have hxNotCl : x ∉ PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X2.carrier X1.carrier) := by
          intro hcl
          exact not_mem_empty x (hsep.2 ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxD1, hcl⟩)
        let W := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X2.carrier X1.carrier))
        have hWsub : W ⊆ X.carrier := fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
        have hWop : PRE_TOPC.isOpen X W := (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X _)).2 hX PRE_TOPC.Cl_idempotent
        have hxW : x ∈ W := (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨h1.1 x hx1, hxNotCl⟩
        have hWUsub : W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier ⊆ (TSEP_1.subspaceUnion X X1 X2).carrier :=
          fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
        have hWUop : PRE_TOPC.isOpen (TSEP_1.subspaceUnion X X1 X2) (W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier) :=
          ((TSEP_1.subspaceUnion_isSubSpace h1 h2).2 _ hWUsub).mpr ⟨W, hWsub, hWop, rfl⟩
        have hWU1 : W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier ⊆ X1.carrier := by
          intro z hz
          rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzW, hzU⟩
          rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzU
          rcases hzU with hz1 | hz2
          · exact hz1
          · exact Classical.byContradiction fun hnz1 =>
              ((XBOOLE_0.sdiffSet_iff _ _ z).mp hzW).2
                (PRE_TOPC.th18 (fun w hw => h2.1 w ((XBOOLE_0.sdiffSet_iff _ _ w).mp hw).1) z
                  ((XBOOLE_0.sdiffSet_iff _ _ z).mpr ⟨hz2, hnz1⟩))
        exact (th77 hUt hY h1u (func_isFun hg) hWUsub hWUop
          ((XBOOLE_0.def4 _ _ x).mpr ⟨hxW, hxU⟩) hWU1).mpr ((th44 h1t hY hYne hg1).mp hc1 x hx1)
    · have hx2 : x ∈ X2.carrier := hx12.elim (fun h => (hx1 h).elim) id
      have hsep : CONNSP_1.areSeparated X (XBOOLE_0.sdiffSet X1.carrier X2.carrier)
          (XBOOLE_0.sdiffSet X2.carrier X1.carrier) := hwsA
      have hxD2 : x ∈ XBOOLE_0.sdiffSet X2.carrier X1.carrier :=
        (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hx2, hx1⟩
      have hxNotCl : x ∉ PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X1.carrier X2.carrier) := by
        intro hcl
        exact not_mem_empty x (hsep.1 ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hcl, hxD2⟩)
      let W := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X1.carrier X2.carrier))
      have hWsub : W ⊆ X.carrier := fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
      have hWop : PRE_TOPC.isOpen X W := (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset X _)).2 hX PRE_TOPC.Cl_idempotent
      have hxW : x ∈ W := (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨h2.1 x hx2, hxNotCl⟩
      have hWUsub : W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier ⊆ (TSEP_1.subspaceUnion X X1 X2).carrier :=
        fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
      have hWUop : PRE_TOPC.isOpen (TSEP_1.subspaceUnion X X1 X2) (W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier) :=
        ((TSEP_1.subspaceUnion_isSubSpace h1 h2).2 _ hWUsub).mpr ⟨W, hWsub, hWop, rfl⟩
      have hWU2 : W ∩ (TSEP_1.subspaceUnion X X1 X2).carrier ⊆ X2.carrier := by
        intro z hz
        rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzW, hzU⟩
        rw [TSEP_1.subspaceUnion_carrier, XBOOLE_0.def3] at hzU
        rcases hzU with hz1 | hz2
        · exact Classical.byContradiction fun hnz2 =>
            ((XBOOLE_0.sdiffSet_iff _ _ z).mp hzW).2
              (PRE_TOPC.th18 (fun w hw => h1.1 w ((XBOOLE_0.sdiffSet_iff _ _ w).mp hw).1) z
                ((XBOOLE_0.sdiffSet_iff _ _ z).mpr ⟨hz1, hnz2⟩))
        · exact hz2
      exact (th77 hUt hY h2u (func_isFun hg) hWUsub hWUop
        ((XBOOLE_0.def4 _ _ x).mpr ⟨hxW, hxU⟩) hWU2).mpr ((th44 h2t hY hYne hg2).mp hc2 x hx2)

/-- Helper: two closed subspaces are weakly separated. -/
private theorem closed_weaklySeparated {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2) :
    TSEP_1.areWeaklySeparatedSubSpaces X X1 X2 := by
  intro A1 A2 _ _ hA1 hA2
  subst hA1; subst hA2
  have hc1 : PRE_TOPC.isClosed X X1.carrier := (TSEP_1.th11 h1 rfl).mp h1cl
  have hc2 : PRE_TOPC.isClosed X X2.carrier := (TSEP_1.th11 h2 rfl).mp h2cl
  have hcl1 : PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X1.carrier X2.carrier) ⊆ X1.carrier := by
    have hsub : XBOOLE_0.sdiffSet X1.carrier X2.carrier ⊆ X1.carrier :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
    have hm := PRE_TOPC.th19 (T := X) hsub
    rwa [(PRE_TOPC.th22 h1.1).1 hc1] at hm
  have hcl2 : PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X2.carrier X1.carrier) ⊆ X2.carrier := by
    have hsub : XBOOLE_0.sdiffSet X2.carrier X1.carrier ⊆ X2.carrier :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
    have hm := PRE_TOPC.th19 (T := X) hsub
    rwa [(PRE_TOPC.th22 h2.1).1 hc2] at hm
  constructor
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp hz2).2 (hcl1 z hz1)).elim
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp hz1).2 (hcl2 z hz2)).elim

/-- Helper: two open subspaces are weakly separated. -/
private theorem open_weaklySeparated {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2) :
    TSEP_1.areWeaklySeparatedSubSpaces X X1 X2 := by
  intro A1 A2 _ _ hA1 hA2
  subst hA1; subst hA2
  have ho1 : PRE_TOPC.isOpen X X1.carrier := (TSEP_1.th16 h1 rfl).mp h1op
  have ho2 : PRE_TOPC.isOpen X X2.carrier := (TSEP_1.th16 h2 rfl).mp h2op
  have hcl1 : PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X1.carrier X2.carrier) ⊆ PRE_TOPC.compl X.toOneSorted X2.carrier := by
    have hsub : XBOOLE_0.sdiffSet X1.carrier X2.carrier ⊆ PRE_TOPC.compl X.toOneSorted X2.carrier :=
      fun z hz => (XBOOLE_0.sdiffSet_iff _ _ z).mpr ⟨h1.1 z ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1,
        ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).2⟩
    have hm := PRE_TOPC.th19 (T := X) hsub
    have hcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted X2.carrier) :=
      (compl_open_iff_closed h2.1).mp ho2
    have hsubC : PRE_TOPC.compl X.toOneSorted X2.carrier ⊆ X.carrier :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
    rwa [(PRE_TOPC.th22 hsubC).1 hcl] at hm
  have hcl2 : PRE_TOPC.Cl X (XBOOLE_0.sdiffSet X2.carrier X1.carrier) ⊆ PRE_TOPC.compl X.toOneSorted X1.carrier := by
    have hsub : XBOOLE_0.sdiffSet X2.carrier X1.carrier ⊆ PRE_TOPC.compl X.toOneSorted X1.carrier :=
      fun z hz => (XBOOLE_0.sdiffSet_iff _ _ z).mpr ⟨h2.1 z ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1,
        ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).2⟩
    have hm := PRE_TOPC.th19 (T := X) hsub
    have hcl : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted X1.carrier) :=
      (compl_open_iff_closed h1.1).mp ho1
    have hsubC : PRE_TOPC.compl X.toOneSorted X1.carrier ⊆ X.carrier :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
    rwa [(PRE_TOPC.th22 hsubC).1 hcl] at hm
  have _ := hX
  constructor
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp (hcl1 z hz1)).2 ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz2).1).elim
  · apply eq_of_sub _ XBOOLE_1.th2
    intro z hz
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp (hcl2 z hz2)).2 ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz1).1).elim

/-- Mizar `TMAP_1:115` (`Th115`): pasting lemma for two closed subspaces. -/
theorem th115 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y g ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap g X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap g X2) :=
  th114 hX hY hYne h1 h2 (closed_weaklySeparated h1 h2 h1cl h2cl) hg

/-- Mizar `TMAP_1:116` (`Th116`): pasting lemma for two open subspaces. -/
theorem th116 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y g ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap g X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap g X2) :=
  th114 hX hY hYne h1 h2 (open_weaklySeparated hX h1 h2 h1op h2op) hg

/-- Mizar `TMAP_1:117` (`Th117`): pasting lemma for `f|(X1 union X2)` on weakly separated subspaces. -/
theorem th117 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y
        (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have h := th114 hX hY hYne h1 h2 hws
    (restrict_isFunctionOf hf hYne (TSEP_1.subspaceUnion_isSubSpace h1 h2).1)
  change PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) ↔
    PRE_TOPC.isContinuous X1 Y (restrictMap (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) X1) ∧
    PRE_TOPC.isContinuous X2 Y (restrictMap (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) X2) at h
  rwa [th71 h1u f, th71 h2u f] at h

/-- Mizar `TMAP_1:118`: pasting lemma for `f|(X1 union X2)` on closed subspaces. -/
theorem th118 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y
        (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) :=
  th117 hX hY hYne h1 h2 (closed_weaklySeparated h1 h2 h1cl h2cl) hf

/-- Mizar `TMAP_1:119`: pasting lemma for `f|(X1 union X2)` on open subspaces. -/
theorem th119 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y
        (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) :=
  th117 hX hY hYne h1 h2 (open_weaklySeparated hX h1 h2 h1op h2op) hf

/-- Mizar `TMAP_1:120` (`Th120`): pasting lemma when `X = X1 union X2` and `X1, X2` are weakly separated. -/
theorem th120 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) := by
  have h := th117 hX hY hYne h1 h2 hws hf
  rw [← hu, ← th54 rfl hYne hf] at h
  exact h

/-- Mizar `TMAP_1:121` (`Th121`): pasting lemma when `X = X1 union X2` for closed subspaces. -/
theorem th121 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) :=
  th120 hX hY hYne h1 h2 hu (closed_weaklySeparated h1 h2 h1cl h2cl) hf

/-- Mizar `TMAP_1:122` (`Th122`): pasting lemma when `X = X1 union X2` for open subspaces. -/
theorem th122 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      PRE_TOPC.isContinuous X1 Y (restrictMap f X1) ∧
      PRE_TOPC.isContinuous X2 Y (restrictMap f X2) :=
  th120 hX hY hYne h1 h2 hu (open_weaklySeparated hX h1 h2 h1op h2op) hf

/-- Mizar `TMAP_1:123` (`Th123`): `X1, X2` are separated iff `X1 misses X2` and every map
`g : X1 union X2 → Y` whose restrictions to `X1` and `X2` are continuous is continuous. -/
theorem th123 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    TSEP_1.areSeparatedSubSpaces X X1 X2 ↔
      TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∧
      ∀ (Y : TopStruct.{u}), PRE_TOPC.isTopSpace Y → Y.carrier ≠ (∅ : TarskiSet.{u}) →
        ∀ g, FUNCT_2.isFunctionOf g (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier →
          PRE_TOPC.isContinuous X1 Y (restrictMap g X1) →
          PRE_TOPC.isContinuous X2 Y (restrictMap g X2) →
          PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y g := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUt := subspaceUnion_isTopSpace hX h1 h2
  have hUne : (TSEP_1.subspaceUnion X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 h1ne with ⟨x, hx⟩
    exact fun he => not_mem_empty x (he ▸ (TSEP_1.subspaceUnion_carrier X X1 X2 ▸
      (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)))
  constructor
  · intro hsep
    refine ⟨TSEP_1.th63 h1 h2 hsep, fun Y hY hYne g hg hc1 hc2 => ?_⟩
    have hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2 := by
      intro A1 A2 hA1s hA2s hA1 hA2
      have hsepA := hsep A1 A2 hA1s hA2s hA1 hA2
      have hmiss : XBOOLE_0.misses A1 A2 := CONNSP_1.th1 hA1s hsepA
      have hd1 : A1 \ A2 = A1 := by
        apply TARSKI.extensionality; intro z
        rw [XBOOLE_0.def5]
        exact ⟨fun h => h.1, fun hz1 => ⟨hz1, fun hz2 => not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz2⟩)⟩⟩
      have hd2 : A2 \ A1 = A2 := by
        apply TARSKI.extensionality; intro z
        rw [XBOOLE_0.def5]
        exact ⟨fun h => h.1, fun hz2 => ⟨hz2, fun hz1 => not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz1, hz2⟩)⟩⟩
      unfold TSEP_1.areWeaklySeparated
      rw [hd1, hd2]
      exact hsepA
    exact (th114 hX hY hYne h1 h2 hws hg).mpr ⟨hc1, hc2⟩
  · rintro ⟨hmiss, hall⟩
    have hmiss21 : TSEP_1.missesSubSpace X2.toOneSorted X1.toOneSorted := by
      unfold TSEP_1.missesSubSpace XBOOLE_0.misses at hmiss ⊢
      rwa [XBOOLE_0.inter_comm]
    -- Apply hall to modidSub (X1 union X2) X1 and modidSub (X1 union X2) X2
    let U := TSEP_1.subspaceUnion X X1 X2
    have hcU1 : PRE_TOPC.isContinuous U (modifiedTopSub U X1) (modidSub U X1) :=
      hall (modifiedTopSub U X1) (modifiedTop_isTopSpace hUt X1.carrier) hUne
        (modidSub U X1) (modid_isFunctionOf U X1.carrier)
        (th109 hUt hUne h1u) (th108 hUt hUne h2u hmiss)
    have h1opU : TSEP_1.isOpenSubSpace U X1 := (th110 hUt hUne h1u).mpr hcU1
    have hcU2 : PRE_TOPC.isContinuous U (modifiedTopSub U X2) (modidSub U X2) :=
      hall (modifiedTopSub U X2) (modifiedTop_isTopSpace hUt X2.carrier) hUne
        (modidSub U X2) (modid_isFunctionOf U X2.carrier)
        (th108 hUt hUne h1u hmiss21) (th109 hUt hUne h2u)
    have h2opU : TSEP_1.isOpenSubSpace U X2 := (th110 hUt hUne h2u).mpr hcU2
    have h1op : PRE_TOPC.isOpen U X1.carrier := (TSEP_1.th16 h1u rfl).mp h1opU
    have h2op : PRE_TOPC.isOpen U X2.carrier := (TSEP_1.th16 h2u rfl).mp h2opU
    have hUsub : PRE_TOPC.isSubSpace U X := TSEP_1.subspaceUnion_isSubSpace h1 h2
    rcases (hUsub.2 X1.carrier h1u.1).mp h1op with ⟨W1, hW1sub, hW1op, hW1eq⟩
    rcases (hUsub.2 X2.carrier h2u.1).mp h2op with ⟨W2, hW2sub, hW2op, hW2eq⟩
    intro A1 A2 _ _ hA1 hA2
    subst hA1; subst hA2
    constructor
    · apply eq_of_sub _ XBOOLE_1.th2
      intro z hz
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzCl1, hz2⟩
      have hzW2 : z ∈ W2 := ((XBOOLE_0.def4 _ _ z).mp (hW2eq ▸ hz2)).1
      have hdisjW2 : XBOOLE_0.misses W2 X1.carrier := by
        apply eq_of_sub _ XBOOLE_1.th2
        intro w hw
        rcases (XBOOLE_0.def4 _ _ w).mp hw with ⟨hwW2, hw1⟩
        have hwU : w ∈ U.carrier := h1u.1 w hw1
        have hw2 : w ∈ X2.carrier := hW2eq ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hwW2, hwU⟩
        exact (not_mem_empty w (hmiss ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hw1, hw2⟩)).elim
      have hsubC : X1.carrier ⊆ PRE_TOPC.compl X.toOneSorted W2 :=
        fun w hw => (XBOOLE_0.sdiffSet_iff _ _ w).mpr ⟨h1.1 w hw, fun hw2 =>
          not_mem_empty w (hdisjW2 ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hw2, hw⟩)⟩
      have hclC : PRE_TOPC.Cl X X1.carrier ⊆ PRE_TOPC.compl X.toOneSorted W2 := by
        have hm := PRE_TOPC.th19 (T := X) hsubC
        have hc : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted W2) :=
          (compl_open_iff_closed hW2sub).mp hW2op
        have hsubW : PRE_TOPC.compl X.toOneSorted W2 ⊆ X.carrier := fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ w).mp hw).1
        rwa [(PRE_TOPC.th22 hsubW).1 hc] at hm
      exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp (hclC z hzCl1)).2 hzW2).elim
    · apply eq_of_sub _ XBOOLE_1.th2
      intro z hz
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hzCl2⟩
      have hzW1 : z ∈ W1 := ((XBOOLE_0.def4 _ _ z).mp (hW1eq ▸ hz1)).1
      have hdisjW1 : XBOOLE_0.misses W1 X2.carrier := by
        apply eq_of_sub _ XBOOLE_1.th2
        intro w hw
        rcases (XBOOLE_0.def4 _ _ w).mp hw with ⟨hwW1, hw2⟩
        have hwU : w ∈ U.carrier := h2u.1 w hw2
        have hw1 : w ∈ X1.carrier := hW1eq ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hwW1, hwU⟩
        exact (not_mem_empty w (hmiss ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hw1, hw2⟩)).elim
      have hsubC : X2.carrier ⊆ PRE_TOPC.compl X.toOneSorted W1 :=
        fun w hw => (XBOOLE_0.sdiffSet_iff _ _ w).mpr ⟨h2.1 w hw, fun hw1 =>
          not_mem_empty w (hdisjW1 ▸ (XBOOLE_0.def4 _ _ w).mpr ⟨hw1, hw⟩)⟩
      have hclC : PRE_TOPC.Cl X X2.carrier ⊆ PRE_TOPC.compl X.toOneSorted W1 := by
        have hm := PRE_TOPC.th19 (T := X) hsubC
        have hc : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted W1) :=
          (compl_open_iff_closed hW1sub).mp hW1op
        have hsubW : PRE_TOPC.compl X.toOneSorted W1 ⊆ X.carrier := fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ w).mp hw).1
        rwa [(PRE_TOPC.th22 hsubW).1 hc] at hm
      exact (((XBOOLE_0.sdiffSet_iff _ _ z).mp (hclC z hzCl2)).2 hzW1).elim

/-- Mizar `TMAP_1:124` (`Th124`): `X1, X2` are separated iff `X1 misses X2` and for every `f : X → Y`,
continuity of `f|X1` and `f|X2` implies continuity of `f|(X1 union X2)`. -/
theorem th124 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    TSEP_1.areSeparatedSubSpaces X X1 X2 ↔
      TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∧
      ∀ (Y : TopStruct.{u}), PRE_TOPC.isTopSpace Y → Y.carrier ≠ (∅ : TarskiSet.{u}) →
        ∀ f, FUNCT_2.isFunctionOf f X.carrier Y.carrier →
          PRE_TOPC.isContinuous X1 Y (restrictMap f X1) →
          PRE_TOPC.isContinuous X2 Y (restrictMap f X2) →
          PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y
            (restrictMap f (TSEP_1.subspaceUnion X X1 X2)) := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  have hUsub := TSEP_1.subspaceUnion_isSubSpace h1 h2
  rw [th123 hX h1ne h1 h2]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne f hf hc1 hc2 => ?_⟩
    apply hall Y hY hYne (restrictMap f (TSEP_1.subspaceUnion X X1 X2))
      (restrict_isFunctionOf hf hYne hUsub.1)
    · rw [th71 h1u f]; exact hc1
    · rw [th71 h2u f]; exact hc2
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne g hg hc1 hc2 => ?_⟩
    rcases th57 hUsub hYne hg with ⟨f, hf, hfg⟩
    rw [← hfg] at hc1 hc2 ⊢
    rw [th71 h1u f] at hc1
    rw [th71 h2u f] at hc2
    exact hall Y hY hYne f hf hc1 hc2

/-- Mizar `TMAP_1:125`: when `X = X1 union X2`, `X1, X2` are separated iff `X1 misses X2` and
for every `f : X → Y`, continuity of `f|X1` and `f|X2` implies continuity of `f`. -/
theorem th125 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2) :
    TSEP_1.areSeparatedSubSpaces X X1 X2 ↔
      TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∧
      ∀ (Y : TopStruct.{u}), PRE_TOPC.isTopSpace Y → Y.carrier ≠ (∅ : TarskiSet.{u}) →
        ∀ f, FUNCT_2.isFunctionOf f X.carrier Y.carrier →
          PRE_TOPC.isContinuous X1 Y (restrictMap f X1) →
          PRE_TOPC.isContinuous X2 Y (restrictMap f X2) →
          PRE_TOPC.isContinuous X Y f := by
  rw [th124 hX h1ne h1 h2]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne f hf hc1 hc2 => ?_⟩
    have h := hall Y hY hYne f hf hc1 hc2
    rwa [← hu, ← th54 rfl hYne hf] at h
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne f hf hc1 hc2 => ?_⟩
    rw [← hu, ← th54 rfl hYne hf]
    exact hall Y hY hYne f hf hc1 hc2

/-! ## 6. The Union of Continuous Mappings (`Def12`, `Th126`–`Th141`) -/

/-- Mizar `TMAP_1:def 12`: union `f1 union f2` of two mappings `f1 : X1 → Y`, `f2 : X2 → Y`. -/
noncomputable def mapUnion (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  funcUnion f1 f2

theorem mapUnion_isFunctionOf {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier) :
    FUNCT_2.isFunctionOf (mapUnion f1 f2) (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier := by
  rw [TSEP_1.subspaceUnion_carrier]
  exact funcUnion_isFunctionOf hYne hf1 hf2

theorem def12 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hagree : restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
              restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    restrictMap (mapUnion f1 f2) X1 = f1 ∧ restrictMap (mapUnion f1 f2) X2 = f2 :=
  def1 hYne hf1 hf2 hagree

/-- Mizar `TMAP_1:126` (`Th126`): `g = (g|X1) union (g|X2)` for `g : X1 union X2 → Y`. -/
theorem th126 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g (TSEP_1.subspaceUnion X X1 X2).carrier Y.carrier) :
    g = mapUnion (restrictMap g X1) (restrictMap g X2) := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  exact th2 hYne (TSEP_1.subspaceUnion_carrier X X1 X2 ▸ hg)
    (restrict_isFunctionOf hg hYne h1u.1) (restrict_isFunctionOf hg hYne h2u.1) rfl rfl

/-- Mizar `TMAP_1:127`: if `X = X1 union X2`, then `g = (g|X1) union (g|X2)`. -/
theorem th127 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    {g : TarskiSet.{u}} (hg : FUNCT_2.isFunctionOf g X.carrier Y.carrier) :
    g = mapUnion (restrictMap g X1) (restrictMap g X2) :=
  th126 hYne h1 h2 (hu ▸ hg)

/-- Mizar `TMAP_1:128` (`Th128`): `(f1 union f2)|X1 = f1 ∧ (f1 union f2)|X2 = f2 ↔ f1|(X1 meet X2) = f2|(X1 meet X2)`. -/
theorem th128 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier) :
    (restrictMap (mapUnion f1 f2) X1 = f1 ∧ restrictMap (mapUnion f1 f2) X2 = f2) ↔
      restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
      restrictMap f2 (TSEP_1.subspaceMeet X X1 X2) := by
  have hm := TSEP_1.th27 h1 h2
  constructor
  · rintro ⟨hR1, hR2⟩
    calc restrictMap f1 (TSEP_1.subspaceMeet X X1 X2)
        = restrictMap (restrictMap (mapUnion f1 f2) X1) (TSEP_1.subspaceMeet X X1 X2) := by rw [hR1]
      _ = restrictMap (mapUnion f1 f2) (TSEP_1.subspaceMeet X X1 X2) := th71 hm.1 _
      _ = restrictMap (restrictMap (mapUnion f1 f2) X2) (TSEP_1.subspaceMeet X X1 X2) := (th71 hm.2 _).symm
      _ = restrictMap f2 (TSEP_1.subspaceMeet X X1 X2) := by rw [hR2]
  · exact def12 hYne hf1 hf2

/-- Mizar `TMAP_1:129`: `(X1 ⊆ X2 ↔ f1 union f2 = f2) ∧ (X2 ⊆ X1 ↔ f1 union f2 = f1)`. -/
theorem th129 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hagree : restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
              restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    (PRE_TOPC.isSubSpace X1 X2 ↔ mapUnion f1 f2 = f2) ∧
    (PRE_TOPC.isSubSpace X2 X1 ↔ mapUnion f1 f2 = f1) := by
  have h := th5 hYne hf1 hf2 hagree
  rw [← TSEP_1.th4 h1 h2, ← TSEP_1.th4 h2 h1]
  exact h

/-- Mizar `TMAP_1:130`: commutativity of `mapUnion`. -/
theorem th130 {X X1 X2 Y : TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hcond : TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∨
             restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
             restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    mapUnion f1 f2 = mapUnion f2 f1 := by
  rcases hcond with hmiss | hagree
  · exact th3 hYne hf1 hf2 (th1 hYne hmiss hf1 hf2).1
  · exact th3 hYne hf1 hf2 hagree

/-- Mizar `TMAP_1:131`: associativity of `mapUnion`. -/
theorem th131 (f1 f2 f3 : TarskiSet.{u}) :
    mapUnion (mapUnion f1 f2) f3 = mapUnion f1 (mapUnion f2 f3) :=
  FUNCT_4.th14 f1 f2 f3

/-- Mizar `TMAP_1:132`: if `X1, X2` are weakly separated and `f1, f2` are continuous and agree on `X1 meet X2`,
then `f1 union f2` is continuous on `X1 union X2`. -/
theorem th132 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hagree : restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
              restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) := by
  have hd := def12 hYne hf1 hf2 hagree
  exact (th114 hX hY hYne h1 h2 hws (mapUnion_isFunctionOf hYne hf1 hf2)).mpr
    ⟨hd.1.symm ▸ hc1, hd.2.symm ▸ hc2⟩

/-- Mizar `TMAP_1:133` (`Th133`): disjoint case of `Th132`. -/
theorem th133 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hmiss : TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) :=
  th132 hX hY hYne h1 h2 hws hf1 hf2 hc1 hc2 (th1 hYne hmiss hf1 hf2).1

/-- Mizar `TMAP_1:134`: closed-subspaces case of `Th132`. -/
theorem th134 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hagree : restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
              restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) :=
  th132 hX hY hYne h1 h2 (closed_weaklySeparated h1 h2 h1cl h2cl) hf1 hf2 hc1 hc2 hagree

/-- Mizar `TMAP_1:135`: open-subspaces case of `Th132`. -/
theorem th135 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hagree : restrictMap f1 (TSEP_1.subspaceMeet X X1 X2) =
              restrictMap f2 (TSEP_1.subspaceMeet X X1 X2)) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) :=
  th132 hX hY hYne h1 h2 (open_weaklySeparated hX h1 h2 h1op h2op) hf1 hf2 hc1 hc2 hagree

/-- Mizar `TMAP_1:136`: disjoint closed-subspaces case of `Th133`. -/
theorem th136 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hmiss : TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) :=
  th133 hX hY hYne h1 h2 hmiss (closed_weaklySeparated h1 h2 h1cl h2cl) hf1 hf2 hc1 hc2

/-- Mizar `TMAP_1:137`: disjoint open-subspaces case of `Th133`. -/
theorem th137 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hmiss : TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2) :
    PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) :=
  th133 hX hY hYne h1 h2 hmiss (open_weaklySeparated hX h1 h2 h1op h2op) hf1 hf2 hc1 hc2

/-- Mizar `TMAP_1:138`: `X1, X2` are separated iff `X1 misses X2` and `f1 union f2` is continuous
for every pair of continuous maps `f1 : X1 → Y`, `f2 : X2 → Y`. -/
theorem th138 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    TSEP_1.areSeparatedSubSpaces X X1 X2 ↔
      TSEP_1.missesSubSpace X1.toOneSorted X2.toOneSorted ∧
      ∀ (Y : TopStruct.{u}), PRE_TOPC.isTopSpace Y → Y.carrier ≠ (∅ : TarskiSet.{u}) →
        ∀ f1 f2, FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier →
          FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier →
          PRE_TOPC.isContinuous X1 Y f1 → PRE_TOPC.isContinuous X2 Y f2 →
          PRE_TOPC.isContinuous (TSEP_1.subspaceUnion X X1 X2) Y (mapUnion f1 f2) := by
  have h1u : PRE_TOPC.isSubSpace X1 (TSEP_1.subspaceUnion X X1 X2) := TSEP_1.th22 h1 h2
  have h2u : PRE_TOPC.isSubSpace X2 (TSEP_1.subspaceUnion X X1 X2) :=
    TSEP_1.subspaceUnion_comm X X2 X1 ▸ TSEP_1.th22 h2 h1
  rw [th123 hX h1ne h1 h2]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne f1 f2 hf1 hf2 hc1 hc2 => ?_⟩
    have hd := th1 hYne hm hf1 hf2
    have hR1 : restrictMap (mapUnion f1 f2) X1 = f1 := hd.2.1
    have hR2 : restrictMap (mapUnion f1 f2) X2 = f2 := hd.2.2
    refine hall Y hY hYne (mapUnion f1 f2) (mapUnion_isFunctionOf hYne hf1 hf2) ?_ ?_
    · rw [hR1]; exact hc1
    · rw [hR2]; exact hc2
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun Y hY hYne g hg hc1 hc2 => ?_⟩
    have hge := th126 hYne h1 h2 hg
    rw [hge]
    exact hall Y hY hYne (restrictMap g X1) (restrictMap g X2)
      (restrict_isFunctionOf hg hYne h1u.1) (restrict_isFunctionOf hg hYne h2u.1) hc1 hc2

/-- Mizar `TMAP_1:139`: when `X = X1 union X2`, `X1, X2` weakly separated, and `(f1 union f2)|Xi = fi`,
`f1 union f2` is continuous on `X`. -/
theorem th139 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (hws : TSEP_1.areWeaklySeparatedSubSpaces X X1 X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hR1 : restrictMap (mapUnion f1 f2) X1 = f1)
    (hR2 : restrictMap (mapUnion f1 f2) X2 = f2) :
    PRE_TOPC.isContinuous X Y (mapUnion f1 f2) := by
  have hagree := (th128 hYne h1 h2 hf1 hf2).mp ⟨hR1, hR2⟩
  have hc := th132 hX hY hYne h1 h2 hws hf1 hf2 hc1 hc2 hagree
  rwa [← hu] at hc

/-- Mizar `TMAP_1:140`: closed-subspaces case of `Th139`. -/
theorem th140 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hR1 : restrictMap (mapUnion f1 f2) X1 = f1)
    (hR2 : restrictMap (mapUnion f1 f2) X2 = f2) :
    PRE_TOPC.isContinuous X Y (mapUnion f1 f2) :=
  th139 hX hY hYne h1 h2 hu (closed_weaklySeparated h1 h2 h1cl h2cl) hf1 hf2 hc1 hc2 hR1 hR2

/-- Mizar `TMAP_1:141`: open-subspaces case of `Th139`. -/
theorem th141 {X X1 X2 Y : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = TSEP_1.subspaceUnion X X1 X2)
    (h1op : TSEP_1.isOpenSubSpace X X1) (h2op : TSEP_1.isOpenSubSpace X X2)
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 X1.carrier Y.carrier)
    (hf2 : FUNCT_2.isFunctionOf f2 X2.carrier Y.carrier)
    (hc1 : PRE_TOPC.isContinuous X1 Y f1) (hc2 : PRE_TOPC.isContinuous X2 Y f2)
    (hR1 : restrictMap (mapUnion f1 f2) X1 = f1)
    (hR2 : restrictMap (mapUnion f1 f2) X2 = f2) :
    PRE_TOPC.isContinuous X Y (mapUnion f1 f2) :=
  th139 hX hY hYne h1 h2 hu (open_weaklySeparated hX h1 h2 h1op h2op) hf1 hf2 hc1 hc2 hR1 hR2

end TMAP_1
