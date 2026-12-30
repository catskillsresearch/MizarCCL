module

public import MizarCCL.MSUALG_2

/-!
# Mizar MSUALG_3 — Homomorphisms of Many Sorted Algebras

Translation of Mizar MML article MSUALG_3 (Małgorzata Korolkiewicz).
-/

@[expose] public section

namespace MSUALG_3

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

/-! ## Section 1: Preliminaries — many sorted functions (Def1–Def4, Th1–Th5) -/

/-- Mizar MSUALG_3: mode `ManySortedFunction of U1,U2`. -/
def isMSFunOf {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F

/-- Mizar MSUALG_3:def 1: `id A`, the identity many-sorted function. -/
noncomputable def msId (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I fun i => RELAT_1.id (FUNCT_1.apply A i)

theorem def1 {I A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msId I A) i = RELAT_1.id (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

theorem id_isFunctionOf (X : TarskiSet.{u}) : FUNCT_2.isFunctionOf (RELAT_1.id X) X X :=
  (FUNCT_2.id_isPermutation X).1

theorem msId_isMSFunOf (I : TarskiSet.{u}) {A : TarskiSet.{u}} (_hA : PBOOLE.isManySortedSet I A) :
    PBOOLE.isManySortedFunctionOf I A A (msId I A) :=
  ⟨PBOOLE.msLambda_isManySortedSet _ _, fun i hi => by rw [def1 hi]; exact id_isFunctionOf _⟩

/-- Mizar MSUALG_3:def 2: `F is "1-1"`. -/
def isMSOneToOne (F : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ RELAT_1.dom F → FUNCT_1.isOneToOne (FUNCT_1.apply F i)

/-- Mizar MSUALG_3:1 (Th1). -/
theorem th1 {I F : TarskiSet.{u}} (hF : PBOOLE.isManySortedSet I F) :
    isMSOneToOne F ↔ ∀ i, i ∈ I → FUNCT_1.isOneToOne (FUNCT_1.apply F i) := by
  unfold isMSOneToOne
  rw [hF.2]

/-- Mizar MSUALG_3:def 3: `F is "onto"`. -/
def isMSOnto (I B F : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → RELAT_1.rng (FUNCT_1.apply F i) = FUNCT_1.apply B i

/-- Mizar MSUALG_3:2 (Th2). -/
theorem th2 {I F G : TarskiSet.{u}} (hF : PBOOLE.isManySortedSet I F) (hG : PBOOLE.isManySortedSet I G) :
    RELAT_1.dom (PBOOLE.msComp G F) = I ∧
      ∀ i, i ∈ I → FUNCT_1.apply (PBOOLE.msComp G F) i =
        RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i) := by
  have h := PBOOLE.def19 G F
  have hd : RELAT_1.dom (PBOOLE.msComp G F) = I := by
    rw [h.1, hF.2, hG.2, XBOOLE_0.inter_idem]
  exact ⟨hd, fun i hi => h.2 i (hd.symm ▸ hi)⟩

theorem msComp_isMSFunOf {I A B C F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) (hG : PBOOLE.isManySortedFunctionOf I B C G)
    (hB : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}))
    (hC : ∀ i, i ∈ I → FUNCT_1.apply C i ≠ (∅ : TarskiSet.{u})) :
    PBOOLE.isManySortedFunctionOf I A C (PBOOLE.msComp G F) := by
  have h2 := th2 hF.1 hG.1
  refine ⟨⟨(PBOOLE.msLambda_isManySortedSet _ _).1, h2.1⟩, fun i hi => ?_⟩
  rw [h2.2 i hi]
  have hFi := hF.2 i hi
  have hGi := hG.2 i hi
  have hFd : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i :=
    FUNCT_2.functionOf_dom_eq' hFi (fun hB0 => (hB i hi hB0).elim)
  have hGd : RELAT_1.dom (FUNCT_1.apply G i) = FUNCT_1.apply B i :=
    FUNCT_2.functionOf_dom_eq' hGi (fun hC0 => (hC i hi hC0).elim)
  refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hFi)
    (FUNCT_2.functionOf_isFunction hGi)) ?_ ?_
  · rw [← hFd]
    apply RELAT_1.th27
    rw [hGd]
    exact FUNCT_2.functionOf_rng_sub hFi
  · intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    rcases (RELAT_1.def8 _ _ _ _).mp hxy with ⟨z, _, hzy⟩
    exact FUNCT_2.functionOf_rng_sub hGi y ((RELAT_1.rng_iff _ y).mpr ⟨z, hzy⟩)


theorem msComp_dom {I F G : TarskiSet.{u}} (hF : PBOOLE.isManySortedSet I F) (hG : PBOOLE.isManySortedSet I G) :
    RELAT_1.dom (PBOOLE.msComp G F) = I := (th2 hF hG).1

/-- Unlabeled theorem: F ** (id A) = F. -/
theorem comp_msId_left {I A B F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.msComp F (msId I A) = F := by
  have hid : PBOOLE.isManySortedSet I (msId I A) := PBOOLE.msLambda_isManySortedSet _ _
  have hd := msComp_dom hid hF.1
  refine FUNCT_1.th2 (PBOOLE.msLambda_isManySortedSet _ _).1 hF.1.1 (hd.trans hF.1.2.symm) fun i hi => ?_
  have hiI : i ∈ I := hd ▸ hi
  rw [(th2 hid hF.1).2 i hiI, def1 hiI]
  have hrel : RELSET_1.isRelationOf (FUNCT_1.apply F i) (FUNCT_1.apply A i) (FUNCT_1.apply B i) :=
    (hF.2 i hiI).1.2
  exact (FUNCT_2.th17 hrel).1

/-- Mizar MSUALG_3:4 (Th4): (id B) ** F = F. -/
theorem th4 {I A B F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.msComp (msId I B) F = F := by
  have hid : PBOOLE.isManySortedSet I (msId I B) := PBOOLE.msLambda_isManySortedSet _ _
  have hd := msComp_dom hF.1 hid
  refine FUNCT_1.th2 (PBOOLE.msLambda_isManySortedSet _ _).1 hF.1.1 (hd.trans hF.1.2.symm) fun i hi => ?_
  have hiI : i ∈ I := hd ▸ hi
  rw [(th2 hF.1 hid).2 i hiI, def1 hiI]
  have hrel : RELSET_1.isRelationOf (FUNCT_1.apply F i) (FUNCT_1.apply A i) (FUNCT_1.apply B i) :=
    (hF.2 i hiI).1.2
  exact (FUNCT_2.th17 hrel).2

/-- Mizar MSUALG_3:def 4: F"", the inverse many-sorted function. -/
noncomputable def msInv (I F : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I fun i => FUNCT_1.inv (FUNCT_1.apply F i)

theorem def4 {I F i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msInv I F) i = FUNCT_1.inv (FUNCT_1.apply F i) :=
  PBOOLE.msLambda_apply _ hi

theorem msInv_isMSFunOf {I A B F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (h1 : isMSOneToOne F) (h2 : isMSOnto I B F) :
    PBOOLE.isManySortedFunctionOf I B A (msInv I F) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun i hi => ?_⟩
  rw [def4 hi]
  exact FUNCT_2.th25 (hF.2 i hi) (h1 i (hF.1.2.symm ▸ hi)) (h2 i hi)

/-- Mizar MSUALG_3:5 (Th5): H ** H1 = id B and H1 ** H = id A when H1 = H"". -/
theorem th5 {I A B H H1 : TarskiSet.{u}}
    (_hA : PBOOLE.isManySortedSet I A) (_hB : PBOOLE.isManySortedSet I B)
    (hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}))
    (hH : PBOOLE.isManySortedFunctionOf I A B H) (hH1 : PBOOLE.isManySortedFunctionOf I B A H1)
    (h1 : isMSOneToOne H) (h2 : isMSOnto I B H) (heq : H1 = msInv I H) :
    PBOOLE.msComp H H1 = msId I B ∧ PBOOLE.msComp H1 H = msId I A := by
  have hH1ms : PBOOLE.isManySortedSet I H1 := hH1.1
  constructor
  · have hd := msComp_dom hH1ms hH.1
    have hdi := (PBOOLE.msLambda_isManySortedSet I (fun i => RELAT_1.id (FUNCT_1.apply B i))).2
    refine FUNCT_1.th2 (PBOOLE.msLambda_isManySortedSet _ _).1 (PBOOLE.msLambda_isManySortedSet _ _).1
      (hd.trans hdi.symm) fun i hi => ?_
    have hiI : i ∈ I := hd ▸ hi
    rw [(th2 hH1ms hH.1).2 i hiI, def1 hiI, heq, def4 hiI]
    have hone : FUNCT_1.isOneToOne (FUNCT_1.apply H i) := h1 i (hH.1.2.symm ▸ hiI)
    have h39 := (FUNCT_1.th39 (FUNCT_2.functionOf_isFunction (hH.2 i hiI)) hone).2
    rw [h39, h2 i hiI]
  · have hd := msComp_dom hH.1 hH1ms
    have hdi := (PBOOLE.msLambda_isManySortedSet I (fun i => RELAT_1.id (FUNCT_1.apply A i))).2
    refine FUNCT_1.th2 (PBOOLE.msLambda_isManySortedSet _ _).1 (PBOOLE.msLambda_isManySortedSet _ _).1
      (hd.trans hdi.symm) fun i hi => ?_
    have hiI : i ∈ I := hd ▸ hi
    rw [(th2 hH.1 hH1ms).2 i hiI, def1 hiI, heq, def4 hiI]
    have hone : FUNCT_1.isOneToOne (FUNCT_1.apply H i) := h1 i (hH.1.2.symm ▸ hiI)
    have h39 := (FUNCT_1.th39 (FUNCT_2.functionOf_isFunction (hH.2 i hiI)) hone).1
    rw [h39]
    rw [FUNCT_2.functionOf_dom_eq (hH.2 i hiI) (hBne i hiI)]


/-! ## Section 2: Homomorphisms (Th6, Def5–Def11, Th7–Th16) -/

theorem arity_rng_sub {S : MSUALG_1.ManySortedSign.{u}} {o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    RELAT_1.rng (MSUALG_1.theArityOf S o) ⊆ S.carrier :=
  ((FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)).2

theorem arity_isFunction {S : MSUALG_1.ManySortedSign.{u}} {o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    FUNCT_1.isFunction (MSUALG_1.theArityOf S o) :=
  ((FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)).1.1

theorem sorts_comp_arity_dom {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (ho : o ∈ S.carrier') :
    RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
  apply RELAT_1.th27
  rw [U.sorts_ms.2]
  exact arity_rng_sub ho

theorem sorts_comp_arity_apply {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S} {o n : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) n =
      FUNCT_1.apply U.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) :=
  FUNCT_1.th12 (arity_isFunction ho).2 U.sorts_ms.1.2 ((sorts_comp_arity_dom (U := U) ho).symm ▸ hn)

/-- Mizar MSUALG_3:6 (Th6). -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o U1) :
    FUNCT_1.isFunction x ∧
    RELAT_1.dom x = RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
    ∀ y, y ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) →
      FUNCT_1.apply x y ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) y := by
  have h3 := PRALG_2.th3 (U0 := U1) hSne ho
  have hxp : x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) := h3.1 ▸ hx
  have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) :=
    FUNCT_1.comp_isFunction (arity_isFunction ho) U1.sorts_ms.1
  have h9 := (CARD_3.th9 hcompf (CARD_3.th48 hcompf hxp)).mp hxp
  exact ⟨CARD_3.th48 hcompf hxp, h9.1.trans (sorts_comp_arity_dom ho), h9.2⟩

/-- Pointwise action of a many-sorted function on an argument tuple (Mizar MSUALG_3:def 6). -/
noncomputable def msApp {S : MSUALG_1.ManySortedSign.{u}} (o F x : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom (MSUALG_1.theArityOf S o)) fun n =>
    FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (FUNCT_1.apply x n)

theorem def6 {S : MSUALG_1.ManySortedSign.{u}} {o F x n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (msApp (S := S) o F x) n =
      FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (FUNCT_1.apply x n) :=
  PBOOLE.msLambda_apply _ hn

theorem msApp_isFunction {S : MSUALG_1.ManySortedSign.{u}} (o F x : TarskiSet.{u}) :
    FUNCT_1.isFunction (msApp (S := S) o F x) := (PBOOLE.msLambda_isManySortedSet _ _).1

theorem msApp_dom {S : MSUALG_1.ManySortedSign.{u}} (o F x : TarskiSet.{u}) :
    RELAT_1.dom (msApp (S := S) o F x) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
  (PBOOLE.msLambda_isManySortedSet _ _).2


theorem arity_apply_mem {S : MSUALG_1.ManySortedSign.{u}} {o n : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
  arity_rng_sub ho _ ((FUNCT_1.def3 (arity_isFunction ho).2).mpr ⟨n, hn, rfl⟩)

/-- The pointwise action lands in Args(o, U2). -/
theorem msApp_mem_Args {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hF : isMSFunOf U1 U2 F) (hx : x ∈ MSUALG_1.Args o U1)
    (hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u})) :
    msApp (S := S) o F x ∈ MSUALG_1.Args o U2 := by
  have h6 := th6 hSne ho hx
  have h3 := PRALG_2.th3 (U0 := U2) hSne ho
  have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U2.Sorts) :=
    FUNCT_1.comp_isFunction (arity_isFunction ho) U2.sorts_ms.1
  rw [h3.1]
  refine (CARD_3.th9 hcompf (msApp_isFunction o F x)).mpr ⟨(msApp_dom o F x).trans h3.2.1.symm, fun n hn => ?_⟩
  have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
  have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier := arity_apply_mem ho hn'
  have hFn := hF.2 _ hs
  have hne : FUNCT_1.apply U2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (RELAT_1.comp (MSUALG_1.theArityOf S o) U2.Sorts) := by
      refine (FUNCT_1.def3 hcompf.2).mpr ⟨n, hn, ?_⟩
      rw [sorts_comp_arity_apply ho hn', he]
    exact hA2 (h3.1.trans ((CARD_3.th26 hcompf).mpr hmem))
  have hdomF : RELAT_1.dom (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) =
      FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) :=
    FUNCT_2.functionOf_dom_eq hFn hne
  have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
    have h := h6.2.2 n ((sorts_comp_arity_dom ho).symm ▸ hn')
    rwa [sorts_comp_arity_apply ho hn'] at h
  rw [def6 hn', sorts_comp_arity_apply ho hn']
  exact FUNCT_2.th5 hFn hne (hdomF.symm ▸ hxn)

/-- Family F * arity o. -/
noncomputable def famComp {S : MSUALG_1.ManySortedSign.{u}} (F o : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (MSUALG_1.theArityOf S o) F

/-- Mizar MSUALG_3:def 5: F # x = (Frege (F * arity o)).x. -/
noncomputable def hashApp {S : MSUALG_1.ManySortedSign.{u}} (o F x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_6.Frege (famComp (S := S) F o)) x


theorem famComp_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F n : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hF : isMSFunOf U1 U2 F)
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (famComp (S := S) F o) n = FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) :=
  FUNCT_1.th13 (arity_isFunction ho).2 hF.1.1.2 hn

theorem famComp_dom {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hF : isMSFunOf U1 U2 F) :
    RELAT_1.dom (famComp (S := S) F o) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
  apply RELAT_1.th27
  rw [hF.1.2]
  exact arity_rng_sub ho

theorem famComp_isFunction {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hF : isMSFunOf U1 U2 F) :
    FUNCT_1.isFunction (famComp (S := S) F o) :=
  FUNCT_1.comp_isFunction (arity_isFunction ho) hF.1.1

/-- Compatibility of Def5 with the pointwise Def6. -/
theorem hashApp_eq_msApp {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hF : isMSFunOf U1 U2 F) (hx : x ∈ MSUALG_1.Args o U1)
    (hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}))
    (hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u})) :
    hashApp (S := S) o F x = msApp (S := S) o F x := by
  have _ := hA1
  have h6 := th6 hSne ho hx
  have hfam := famComp_isFunction (o := o) ho hF
  have hfy : ∀ n, n ∈ RELAT_1.dom (famComp (S := S) F o) →
      FUNCT_1.isFunction (FUNCT_1.apply (famComp (S := S) F o) n) := by
    intro n hn
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := (famComp_dom ho hF) ▸ hn
    rw [famComp_apply ho hF hn']
    exact FUNCT_2.functionOf_isFunction (hF.2 _ (arity_apply_mem ho hn'))
  -- x ∈ product (doms (famComp))
  have hdoms : FUNCT_6.doms (famComp (S := S) F o) = RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts := by
    have hidx : RELAT_1.invimage (famComp (S := S) F o) (FUNCT_6.SubFuncs (RELAT_1.rng (famComp (S := S) F o))) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      apply TARSKI.extensionality; intro e
      rw [FUNCT_1.def7 hfam.2, famComp_dom ho hF]
      constructor
      · exact fun h => h.1
      · intro he
        refine ⟨he, ?_⟩
        rw [famComp_apply ho hF he]
        exact (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hfam.2).mpr ⟨e, (famComp_dom ho hF).symm ▸ he, (famComp_apply ho hF he).symm⟩,
          FUNCT_2.functionOf_isFunction (hF.2 _ (arity_apply_mem ho he))⟩
    have hms := PBOOLE.msLambda_isManySortedSet
      (RELAT_1.invimage (famComp (S := S) F o) (FUNCT_6.SubFuncs (RELAT_1.rng (famComp (S := S) F o))))
      (fun e => XTUPLE_0.proj1 (FUNCT_1.apply (famComp (S := S) F o) e))
    have hcompms : PBOOLE.isManySortedSet (RELAT_1.dom (MSUALG_1.theArityOf S o))
        (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) :=
      ⟨FUNCT_1.comp_isFunction (arity_isFunction ho) U1.sorts_ms.1, sorts_comp_arity_dom ho⟩
    refine PBOOLE.th3 (I := RELAT_1.dom (MSUALG_1.theArityOf S o)) ⟨hms.1, hms.2.trans hidx⟩ hcompms ?_
    intro e he
    have he' : e ∈ RELAT_1.invimage (famComp (S := S) F o)
        (FUNCT_6.SubFuncs (RELAT_1.rng (famComp (S := S) F o))) := hidx.symm ▸ he
    change FUNCT_1.apply (PBOOLE.msLambda _ _) e = _
    rw [PBOOLE.msLambda_apply _ he', famComp_apply ho hF he, sorts_comp_arity_apply ho he]
    -- proj1 of component function = its domain = source sort
    have hs := arity_apply_mem ho he
    have hFn := hF.2 _ hs
    have hne : FUNCT_1.apply U2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) e) ≠ (∅ : TarskiSet.{u}) := by
      intro hem
      have h3 := PRALG_2.th3 (U0 := U2) hSne ho
      have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U2.Sorts) :=
        FUNCT_1.comp_isFunction (arity_isFunction ho) U2.sorts_ms.1
      have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (RELAT_1.comp (MSUALG_1.theArityOf S o) U2.Sorts) := by
        refine (FUNCT_1.def3 hcompf.2).mpr ⟨e, h3.2.1.symm ▸ he, ?_⟩
        rw [sorts_comp_arity_apply ho he, hem]
      exact hA2 (h3.1.trans ((CARD_3.th26 hcompf).mpr hmem))
    have hdomF := FUNCT_2.functionOf_dom_eq hFn hne
    rw [← hdomF]
    exact rfl
  have hxp : x ∈ CARD_3.product (FUNCT_6.doms (famComp (S := S) F o)) := by
    rw [hdoms, ← (PRALG_2.th3 (U0 := U1) hSne ho).1]
    exact hx
  unfold hashApp
  rw [PRALG_2.def2 hfam hfy h6.1 hxp]
  have hd := PRALG_1.def17 (famComp (S := S) F o) x
  refine FUNCT_1.th2 hd.1 (msApp_isFunction o F x)
    (hd.2.1.trans ((famComp_dom ho hF).trans (msApp_dom o F x).symm)) fun n hn => ?_
  have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := (famComp_dom ho hF) ▸ (hd.2.1 ▸ hn)
  rw [hd.2.2 n (hd.2.1.symm ▸ hn), famComp_apply ho hF hn', def6 hn']


/-- Mizar MSUALG_3:Lm1 (and the final unlabeled theorem): characterization of F # x. -/
theorem lm1 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F x u : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hF : isMSFunOf U1 U2 F) (hx : x ∈ MSUALG_1.Args o U1)
    (hu : u ∈ MSUALG_1.Args o U2) :
    u = hashApp (S := S) o F x ↔
      ∀ n, n ∈ RELAT_1.dom x →
        FUNCT_1.apply u n =
          FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (FUNCT_1.apply x n) := by
  have hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty x (h ▸ hx)
  have hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty u (h ▸ hu)
  have heq := hashApp_eq_msApp hSne ho hF hx hA1 hA2
  have h6x := th6 hSne ho hx
  have h6m := th6 hSne ho (msApp_mem_Args hSne ho hF hx hA2)
  have h6u := th6 hSne ho hu
  constructor
  · intro h n hn
    rw [h, heq, def6 (h6x.2.1 ▸ hn)]
  · intro h
    rw [heq]
    refine FUNCT_1.th2 h6u.1 (msApp_isFunction o F x) (h6u.2.1.trans (h6m.2.1.symm)) fun n hn => ?_
    rw [h n ((h6u.2.1.trans h6x.2.1.symm) ▸ hn), def6 (h6u.2.1 ▸ hn)]

/-- Mizar MSUALG_3:7 (Th7): x = (id Sorts)#x. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hA : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u})) (hx : x ∈ MSUALG_1.Args o U1) :
    x = hashApp (S := S) o (msId S.carrier U1.Sorts) x := by
  have hid : isMSFunOf U1 U1 (msId S.carrier U1.Sorts) := msId_isMSFunOf _ U1.sorts_ms
  have h6 := th6 hSne ho hx
  have hm := msApp_mem_Args hSne ho hid hx hA
  have key : msApp (S := S) o (msId S.carrier U1.Sorts) x =
      hashApp (S := S) o (msId S.carrier U1.Sorts) x :=
    (lm1 (u := msApp (S := S) o (msId S.carrier U1.Sorts) x) hSne ho hid hx hm).mpr (by
      intro n hn
      have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6.2.1 ▸ hn
      have hs := arity_apply_mem ho hn'
      rw [def1 hs]
      have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
        have hh := h6.2.2 n ((sorts_comp_arity_dom ho).symm ▸ hn')
        rwa [sorts_comp_arity_apply ho hn'] at hh
      rw [def6 hn', def1 hs]
      skip)
  have hxm : x = msApp (S := S) o (msId S.carrier U1.Sorts) x := by
    refine FUNCT_1.th2 h6.1 (msApp_isFunction _ _ _) (h6.2.1.trans (msApp_dom _ _ _).symm) fun n hn => ?_
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6.2.1 ▸ hn
    have hs := arity_apply_mem ho hn'
    rw [def6 hn', def1 hs]
    have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      have hh := h6.2.2 n ((sorts_comp_arity_dom ho).symm ▸ hn')
      rwa [sorts_comp_arity_apply ho hn'] at hh
    exact (FUNCT_1.id_apply hxn).symm
  exact hxm.trans key

theorem args_component_nonempty {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S} {o n : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hA : MSUALG_1.Args o U ≠ (∅ : TarskiSet.{u}))
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply U.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ≠ (∅ : TarskiSet.{u}) := by
  intro hem
  have h3 := PRALG_2.th3 (U0 := U) hSne ho
  have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) :=
    FUNCT_1.comp_isFunction (arity_isFunction ho) U.sorts_ms.1
  have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) :=
    (FUNCT_1.def3 hcompf.2).mpr ⟨n, h3.2.1.symm ▸ hn, by rw [sorts_comp_arity_apply ho hn, hem]⟩
  exact hA (h3.1.trans ((CARD_3.th26 hcompf).mpr hmem))

/-- Composition of many-sorted functions acts componentwise on arguments. -/
theorem msApp_comp {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {o H1 H2 x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (h1 : isMSFunOf U1 U2 H1) (h2 : isMSFunOf U2 U3 H2)
    (hx : x ∈ MSUALG_1.Args o U1)
    (hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u})) :
    msApp (S := S) o (PBOOLE.msComp H2 H1) x = msApp (S := S) o H2 (msApp (S := S) o H1 x) := by
  have h6 := th6 hSne ho hx
  refine FUNCT_1.th2 (msApp_isFunction _ _ _) (msApp_isFunction _ _ _)
    ((msApp_dom _ _ _).trans (msApp_dom _ _ _).symm) fun n hn => ?_
  have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := (msApp_dom _ _ _) ▸ hn
  have hs := arity_apply_mem ho hn'
  rw [def6 hn', def6 hn', def6 hn', (th2 h1.1 h2.1).2 _ hs]
  have hne2 := args_component_nonempty (U := U2) hSne ho hA2 hn'
  have hdom1 := FUNCT_2.functionOf_dom_eq (h1.2 _ hs) hne2
  have hxn : FUNCT_1.apply x n ∈ RELAT_1.dom (FUNCT_1.apply H1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) := by
    rw [hdom1]
    have hh := h6.2.2 n ((sorts_comp_arity_dom ho).symm ▸ hn')
    rwa [sorts_comp_arity_apply ho hn'] at hh
  exact FUNCT_1.th13 (FUNCT_2.functionOf_isFunction (h1.2 _ hs)).2
    (FUNCT_2.functionOf_isFunction (h2.2 _ hs)).2 hxn

/-- Mizar MSUALG_3:8 (Th8): (H2 ** H1)#x = H2#(H1#x). -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {o H1 H2 x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (h1 : isMSFunOf U1 U2 H1) (h2 : isMSFunOf U2 U3 H2)
    (hx : x ∈ MSUALG_1.Args o U1)
    (hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}))
    (hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u}))
    (hA3 : MSUALG_1.Args o U3 ≠ (∅ : TarskiSet.{u}))
    (hU2ne : ∀ i, i ∈ S.carrier → FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}))
    (hU3ne : ∀ i, i ∈ S.carrier → FUNCT_1.apply U3.Sorts i ≠ (∅ : TarskiSet.{u})) :
    hashApp (S := S) o (PBOOLE.msComp H2 H1) x = hashApp (S := S) o H2 (hashApp (S := S) o H1 x) := by
  have hc : isMSFunOf U1 U3 (PBOOLE.msComp H2 H1) := msComp_isMSFunOf h1 h2 hU2ne hU3ne
  rw [hashApp_eq_msApp hSne ho hc hx hA1 hA3,
    hashApp_eq_msApp hSne ho h1 hx hA1 hA2,
    hashApp_eq_msApp hSne ho h2 (msApp_mem_Args hSne ho h1 hx hA2) hA2 hA3]
  exact msApp_comp hSne ho h1 h2 hx hA2

/-- Mizar MSUALG_3:def 7: F is_homomorphism U1,U2. -/
def isHomomorphism {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ S.carrier' → MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) →
    ∀ x, x ∈ MSUALG_1.Args o U1 →
      FUNCT_1.apply (FUNCT_1.apply F (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o U1) x) =
        FUNCT_1.apply (MSUALG_1.Den o U2) (hashApp (S := S) o F x)

theorem apply_empty_fun (x : TarskiSet.{u}) : FUNCT_1.apply (∅ : TarskiSet.{u}) x = (∅ : TarskiSet.{u}) :=
  (FUNCT_1.def2 (f := (∅ : TarskiSet.{u})) (x := x)).2 (fun h => not_mem_empty x (RELAT_1.th38.1 ▸ h))

theorem den_value_mem_result {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S} {o x : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o U)
    (hR : MSUALG_1.Result o U ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.apply (MSUALG_1.Den o U) x ∈ MSUALG_1.Result o U :=
  FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) hR hx

/-- Mizar MSUALG_3:9 (Th9): id (Sorts U1) is_homomorphism U1,U1. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    isHomomorphism U1 U1 (msId S.carrier U1.Sorts) := by
  intro o ho hA x hx
  have hr := MSUALG_1.theResultSortOf_mem hSne ho
  rw [def1 hr, ← th7 hSne ho hA hx]
  by_cases hR : MSUALG_1.Result o U1 = (∅ : TarskiSet.{u})
  · have hden : MSUALG_1.Den o U1 = (∅ : TarskiSet.{u}) := (MSUALG_1.Den_isFunctionOf (A := U1) ho).2.2 hR
    rw [hden, apply_empty_fun]
    apply (FUNCT_1.def2 (x := (∅ : TarskiSet.{u}))).2
    intro h
    rw [RELAT_1.th45.1, ← MSUALG_1.Result_eq (A := U1) hSne ho, hR] at h
    exact not_mem_empty _ h
  · have hv := den_value_mem_result ho hx hR
    have hres : MSUALG_1.Result o U1 = FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) :=
      MSUALG_1.Result_eq hSne ho
    exact FUNCT_1.id_apply (hres ▸ hv)

theorem result_eq_sort {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier') :
    MSUALG_1.Result o U = FUNCT_1.apply U.Sorts (MSUALG_1.theResultSortOf S o) :=
  MSUALG_1.Result_eq hSne ho


/-- Mizar MSUALG_3:10 (Th10): composition of homomorphisms is a homomorphism. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {H1 H2 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : isMSFunOf U1 U2 H1) (h2 : isMSFunOf U2 U3 H2)
    (hh1 : isHomomorphism U1 U2 H1) (hh2 : isHomomorphism U2 U3 H2)
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3ne : MSUALG_1.isNonEmpty U3.toManySorted) :
    isHomomorphism U1 U3 (PBOOLE.msComp H2 H1) := by
  intro o ho hA x hx
  have hr := MSUALG_1.theResultSortOf_mem hSne ho
  have hne : ∀ (U : MSUALG_1.MSAlgebra S), MSUALG_1.isNonEmpty U.toManySorted →
      ∀ i, i ∈ S.carrier → FUNCT_1.apply U.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun U hU i hi he => hU ((FUNCT_1.def3 U.sorts_ms.1.2).mpr ⟨i, U.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hArgs : ∀ (U : MSUALG_1.MSAlgebra S), MSUALG_1.isNonEmpty U.toManySorted →
      MSUALG_1.Args o U ≠ (∅ : TarskiSet.{u}) := by
    intro U hU he
    have h3 := PRALG_2.th3 (U0 := U) hSne ho
    have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) :=
      FUNCT_1.comp_isFunction (arity_isFunction ho) U.sorts_ms.1
    rcases (FUNCT_1.def3 hcompf.2).mp ((CARD_3.th26 hcompf).mp (h3.1 ▸ he)) with ⟨n, hn, hval⟩
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
    rw [sorts_comp_arity_apply ho hn'] at hval
    exact hne U hU _ (arity_apply_mem ho hn') hval.symm
  have hA2 := hArgs U2 hU2ne
  have hA3 := hArgs U3 hU3ne
  have hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := hA
  have e1 := hh1 o ho hA x hx
  have hx2 : hashApp (S := S) o H1 x ∈ MSUALG_1.Args o U2 := by
    rw [hashApp_eq_msApp hSne ho h1 hx hA1 hA2]
    exact msApp_mem_Args hSne ho h1 hx hA2
  have e2 := hh2 o ho hA2 _ hx2
  rw [(th2 h1.1 h2.1).2 _ hr]
  have hR1 : MSUALG_1.Result o U1 ≠ (∅ : TarskiSet.{u}) := by
    rw [result_eq_sort hSne ho]
    exact hne U1 hU1ne _ hr
  have hv := den_value_mem_result ho hx hR1
  have hdom : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈
      RELAT_1.dom (FUNCT_1.apply H1 (MSUALG_1.theResultSortOf S o)) := by
    rw [FUNCT_2.functionOf_dom_eq (h1.2 _ hr) (hne U2 hU2ne _ hr), ← result_eq_sort hSne ho]
    exact hv
  rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction (h1.2 _ hr)).2
    (FUNCT_2.functionOf_isFunction (h2.2 _ hr)).2 hdom, e1, e2,
    th8 hSne ho h1 h2 hx hA1 hA2 hA3 (hne U2 hU2ne) (hne U3 hU3ne)]

/-- Mizar MSUALG_3:def 8. -/
def isEpimorphism {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) : Prop :=
  isHomomorphism U1 U2 F ∧ isMSOnto S.carrier U2.Sorts F

/-- Mizar MSUALG_3:def 9. -/
def isMonomorphism {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) : Prop :=
  isHomomorphism U1 U2 F ∧ isMSOneToOne F

/-- Mizar MSUALG_3:def 10. -/
def isIsomorphism {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) : Prop :=
  isEpimorphism U1 U2 F ∧ isMonomorphism U1 U2 F

/-- Mizar MSUALG_3:13 (Th13). -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}} :
    isIsomorphism U1 U2 F ↔ isHomomorphism U1 U2 F ∧ isMSOnto S.carrier U2.Sorts F ∧ isMSOneToOne F := by
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩

theorem comp_rng {f g : TarskiSet.{u}} (_hg : FUNCT_1.isFunction g)
    (h : RELAT_1.dom g = RELAT_1.rng f) : RELAT_1.rng (RELAT_1.comp f g) = RELAT_1.rng g :=
  RELAT_1.th28 (fun _ hx => h ▸ hx)

/-- Mizar MSUALG_3:11 (Th11). -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {F G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : isMSFunOf U1 U2 F) (hG : isMSFunOf U2 U3 G)
    (heF : isEpimorphism U1 U2 F) (heG : isEpimorphism U2 U3 G)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3 : MSUALG_1.isNonEmpty U3.toManySorted) :
    isEpimorphism U1 U3 (PBOOLE.msComp G F) := by
  refine ⟨th10 hSne hF hG heF.1 heG.1 hU1 hU2 hU3, fun i hi => ?_⟩
  rw [(th2 hF.1 hG.1).2 i hi]
  have hU3i : FUNCT_1.apply U3.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU3 ((FUNCT_1.def3 U3.sorts_ms.1.2).mpr ⟨i, U3.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hdomG : RELAT_1.dom (FUNCT_1.apply G i) = FUNCT_1.apply U2.Sorts i :=
    FUNCT_2.functionOf_dom_eq (hG.2 i hi) hU3i
  rw [comp_rng (FUNCT_2.functionOf_isFunction (hG.2 i hi))
    (hdomG.trans (heF.2 i hi).symm), heG.2 i hi]

/-- Mizar MSUALG_3:12 (Th12). -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {F G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : isMSFunOf U1 U2 F) (hG : isMSFunOf U2 U3 G)
    (hmF : isMonomorphism U1 U2 F) (hmG : isMonomorphism U2 U3 G)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3 : MSUALG_1.isNonEmpty U3.toManySorted) :
    isMonomorphism U1 U3 (PBOOLE.msComp G F) := by
  refine ⟨th10 hSne hF hG hmF.1 hmG.1 hU1 hU2 hU3, fun i hi => ?_⟩
  have hd := msComp_dom hF.1 hG.1
  have hiI : i ∈ S.carrier := hd ▸ hi
  rw [(th2 hF.1 hG.1).2 i hiI]
  exact FUNCT_1.th24 (FUNCT_2.functionOf_isFunction (hF.2 i hiI)).2 (FUNCT_2.functionOf_isFunction (hG.2 i hiI)).2
    (hmF.2 i (hF.1.2.symm ▸ hiI)) (hmG.2 i (hG.1.2.symm ▸ hiI))


/-- Mizar MSUALG_3:Lm2: the inverse of an isomorphism is a homomorphism. -/
theorem lm2 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {H : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hH : isMSFunOf U1 U2 H) (hiso : isIsomorphism U1 U2 H)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isHomomorphism U2 U1 (msInv S.carrier H) := by
  have h13 := th13.mp hiso
  have hInv : isMSFunOf U2 U1 (msInv S.carrier H) := msInv_isMSFunOf hH h13.2.2 h13.2.1
  have hne : ∀ (U : MSUALG_1.MSAlgebra S), MSUALG_1.isNonEmpty U.toManySorted →
      ∀ i, i ∈ S.carrier → FUNCT_1.apply U.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun U hU i hi he => hU ((FUNCT_1.def3 U.sorts_ms.1.2).mpr ⟨i, U.sorts_ms.2.symm ▸ hi, he.symm⟩)
  intro o ho hA x hx
  have hr := MSUALG_1.theResultSortOf_mem hSne ho
  have hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have h3 := PRALG_2.th3 (U0 := U1) hSne ho
    have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) :=
      FUNCT_1.comp_isFunction (arity_isFunction ho) U1.sorts_ms.1
    rcases (FUNCT_1.def3 hcompf.2).mp ((CARD_3.th26 hcompf).mp (h3.1 ▸ he)) with ⟨n, hn, hval⟩
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
    rw [sorts_comp_arity_apply ho hn'] at hval
    exact hU1 ((FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨_, U1.sorts_ms.2.symm ▸ arity_apply_mem ho hn', hval⟩)
  have hfx : hashApp (S := S) o (msInv S.carrier H) x ∈ MSUALG_1.Args o U1 := by
    rw [hashApp_eq_msApp hSne ho hInv hx hA hA1]
    exact msApp_mem_Args hSne ho hInv hx hA1
  have hcomp := (th5 U1.sorts_ms U2.sorts_ms (hne U2 hU2) hH hInv h13.2.2 h13.2.1 rfl).1
  have e := h13.1 o ho hA1 _ hfx
  have hback : hashApp (S := S) o H (hashApp (S := S) o (msInv S.carrier H) x) = x := by
    rw [← th8 hSne ho hInv hH hx hA hA1 hA (hne U1 hU1) (hne U2 hU2), hcomp]
    exact (th7 hSne ho hA hx).symm
  rw [hback] at e
  have hone : FUNCT_1.isOneToOne (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o)) :=
    h13.2.2 _ (hH.1.2.symm ▸ hr)
  have h39 := FUNCT_1.th39 (FUNCT_2.functionOf_isFunction (hH.2 _ hr)) hone
  rw [def4 hr]
  have hleft : FUNCT_1.apply (FUNCT_1.inv (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o)))
      (FUNCT_1.apply (MSUALG_1.Den o U2) x) =
      FUNCT_1.apply (FUNCT_1.inv (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o)))
        (FUNCT_1.apply (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o))
          (FUNCT_1.apply (MSUALG_1.Den o U1) (hashApp (S := S) o (msInv S.carrier H) x))) := by
    rw [e]
  rw [hleft]
  have hR1 : MSUALG_1.Result o U1 ≠ (∅ : TarskiSet.{u}) := by
    rw [result_eq_sort hSne ho]
    exact hne U1 hU1 _ hr
  have hv := den_value_mem_result ho hfx hR1
  have hdom : FUNCT_1.apply (MSUALG_1.Den o U1) (hashApp (S := S) o (msInv S.carrier H) x) ∈
      RELAT_1.dom (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o)) := by
    rw [FUNCT_2.functionOf_dom_eq (hH.2 _ hr) (hne U2 hU2 _ hr), ← result_eq_sort hSne ho]
    exact hv
  rw [← FUNCT_1.th13 (FUNCT_2.functionOf_isFunction (hH.2 _ hr)).2
    (FUNCT_1.inv_isFunction (FUNCT_2.functionOf_isFunction (hH.2 _ hr)) hone).2 hdom, h39.1]
  exact FUNCT_1.id_apply hdom

/-- Mizar MSUALG_3:14 (Th14): the inverse of an isomorphism is an isomorphism. -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {H H1 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hH : isMSFunOf U1 U2 H) (_hH1 : isMSFunOf U2 U1 H1)
    (hiso : isIsomorphism U1 U2 H) (heq : H1 = msInv S.carrier H)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isIsomorphism U2 U1 H1 := by
  have h13 := th13.mp hiso
  have hhom := lm2 hSne hH hiso hU1 hU2
  rw [heq]
  refine th13.mpr ⟨hhom, fun i hi => ?_, fun i hi => ?_⟩
  · rw [def4 hi]
    have hone : FUNCT_1.isOneToOne (FUNCT_1.apply H i) := h13.2.2 i (hH.1.2.symm ▸ hi)
    have hU2i : FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}) :=
      fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩)
    rw [← (FUNCT_1.th33 hone).2, FUNCT_2.functionOf_dom_eq (hH.2 i hi) hU2i]
  · rw [def4 (I := S.carrier) ((PBOOLE.msLambda_isManySortedSet S.carrier (fun i => FUNCT_1.inv (FUNCT_1.apply H i))).2 ▸ hi)]
    have hiC : i ∈ S.carrier := (PBOOLE.msLambda_isManySortedSet S.carrier (fun i => FUNCT_1.inv (FUNCT_1.apply H i))).2 ▸ hi
    exact FUNCT_1.th40 (FUNCT_2.functionOf_isFunction (hH.2 i hiC)) (h13.2.2 i (hH.1.2.symm ▸ hiC))

/-- Mizar MSUALG_3:15 (Th15). -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {H H1 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hH : isMSFunOf U1 U2 H) (hH1 : isMSFunOf U2 U3 H1)
    (hiso : isIsomorphism U1 U2 H) (hiso1 : isIsomorphism U2 U3 H1)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3 : MSUALG_1.isNonEmpty U3.toManySorted) :
    isIsomorphism U1 U3 (PBOOLE.msComp H1 H) :=
  ⟨th11 hSne hH hH1 hiso.1 hiso1.1 hU1 hU2 hU3, th12 hSne hH hH1 hiso.2 hiso1.2 hU1 hU2 hU3⟩

theorem msId_oneToOne (I A : TarskiSet.{u}) : isMSOneToOne (msId I A) := by
  intro i hi
  have hiI : i ∈ I := (PBOOLE.msLambda_isManySortedSet I (fun i => RELAT_1.id (FUNCT_1.apply A i))).2 ▸ hi
  rw [def1 hiI]
  exact FUNCT_1.id_isOneToOne _

theorem msId_onto (I A : TarskiSet.{u}) : isMSOnto I A (msId I A) := by
  intro i hi
  rw [def1 hi]
  exact (RELAT_1.th45 (X := FUNCT_1.apply A i)).2

/-- Mizar MSUALG_3:def 11. -/
def areIsomorphic {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) : Prop :=
  ∃ F, isMSFunOf U1 U2 F ∧ isIsomorphism U1 U2 F

/-- Mizar MSUALG_3:16 (Th16). -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    isIsomorphism U1 U1 (msId S.carrier U1.Sorts) ∧ areIsomorphic U1 U1 := by
  have hiso : isIsomorphism U1 U1 (msId S.carrier U1.Sorts) :=
    th13.mpr ⟨th9 U1 hSne, msId_onto _ _, msId_oneToOne _ _⟩
  exact ⟨hiso, ⟨_, msId_isMSFunOf _ U1.sorts_ms, hiso⟩⟩

theorem areIsomorphic_refl {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : areIsomorphic U1 U1 :=
  (th16 U1 hSne).2

/-- Unlabeled: isomorphism is symmetric on non-empty algebras. -/
theorem areIsomorphic_symm {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (h : areIsomorphic U1 U2) : areIsomorphic U2 U1 := by
  rcases h with ⟨F, hF, hiso⟩
  have h13 := th13.mp hiso
  exact ⟨msInv S.carrier F, msInv_isMSFunOf hF h13.2.2 h13.2.1,
    th14 hSne hF (msInv_isMSFunOf hF h13.2.2 h13.2.1) hiso rfl hU1 hU2⟩

/-- Unlabeled: isomorphism is transitive on non-empty algebras. -/
theorem areIsomorphic_trans {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3 : MSUALG_1.isNonEmpty U3.toManySorted)
    (h12 : areIsomorphic U1 U2) (h23 : areIsomorphic U2 U3) : areIsomorphic U1 U3 := by
  rcases h12 with ⟨F, hF, hisoF⟩
  rcases h23 with ⟨G, hG, hisoG⟩
  refine ⟨PBOOLE.msComp G F, msComp_isMSFunOf hF hG
    (fun i hi he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩))
    (fun i hi he => hU3 ((FUNCT_1.def3 U3.sorts_ms.1.2).mpr ⟨i, U3.sorts_ms.2.symm ▸ hi, he.symm⟩)),
    th15 hSne hF hG hisoF hisoG hU1 hU2 hU3⟩

/-! ## Section 3: Images of homomorphisms (Def12, Th20, Th22) -/

/-- The many-sorted image F.:.:(Sorts U1). -/
noncomputable def imageSorts {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) :
    TarskiSet.{u} :=
  PBOOLE.msImage S.carrier F U1.Sorts

theorem imageSorts_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {F i : TarskiSet.{u}}
    (hi : i ∈ S.carrier) :
    FUNCT_1.apply (imageSorts U1 F) i = RELAT_1.image (FUNCT_1.apply F i) (FUNCT_1.apply U1.Sorts i) :=
  PBOOLE.def20 hi

theorem image_eq_rng {f X : TarskiSet.{u}} (h : RELAT_1.dom f = X) : RELAT_1.image f X = RELAT_1.rng f := by
  rw [← h, RELAT_1.th113]

theorem imageSorts_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hF : isMSFunOf U1 U2 F)
    (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    MSUALG_2.isMSSubset U2 (imageSorts U1 F) := by
  refine ⟨PBOOLE.msImage_isManySortedSet _ _ _, fun i hi y hy => ?_⟩
  rw [imageSorts_apply hi] at hy
  have hU2i : FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hdom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply U1.Sorts i :=
    FUNCT_2.functionOf_dom_eq (hF.2 i hi) hU2i
  rw [image_eq_rng hdom] at hy
  exact FUNCT_2.functionOf_rng_sub (hF.2 i hi) y hy

theorem imageSorts_apply_rng {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F i : TarskiSet.{u}}
    (hF : isMSFunOf U1 U2 F) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) (hi : i ∈ S.carrier) :
    FUNCT_1.apply (imageSorts U1 F) i = RELAT_1.rng (FUNCT_1.apply F i) := by
  rw [imageSorts_apply hi]
  apply image_eq_rng
  have hU2i : FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩)
  exact FUNCT_2.functionOf_dom_eq (hF.2 i hi) hU2i


/-- The image sorts of a homomorphism are closed under the operations. -/
theorem imageSorts_isOpersClosed {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    MSUALG_2.isOpersClosed U2 (imageSorts U1 F) := by
  intro o ho
  unfold MSUALG_2.isClosedOn
  intro x hx
  rcases (RELAT_1.rng_iff _ x).mp hx with ⟨a, hax⟩
  have hdomr : a ∈ RELAT_1.dom (RELAT_1.restrict (MSUALG_1.Den o U2)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (imageSorts U1 F))) o)) :=
    (RELAT_1.dom_iff _ _).mpr ⟨x, hax⟩
  have haX : a ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (imageSorts U1 F))) o :=
    ((RELAT_1.th57).mp hdomr).1
  have hxa : x = FUNCT_1.apply (MSUALG_1.Den o U2) a := by
    rw [← FUNCT_1.th47 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := U2) ho)).2 hdomr]
    exact (FUNCT_1.apply_of_mem (FUNCT_1.restrict_isFunction (f := MSUALG_1.Den o U2) (X := _) (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := U2) ho))).2 hax).symm
  rw [MSUALG_2.msArgs_eq ho] at haX
  have himg := imageSorts_isMSSubset hF hU2
  have hafun : FUNCT_1.isFunction a := CARD_3.th48
    (FUNCT_1.comp_isFunction (arity_isFunction ho) himg.1.1) haX
  let pre : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    letI := Classical.propDecidable
    if h : ∃ z, z ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply a n = FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) z
    then Classical.choose h else ∅
  obtain ⟨f, hf, hfdom, hfval⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom (MSUALG_1.theArityOf S o)) pre
  have hcompdom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (imageSorts U1 F)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply RELAT_1.th27
    rw [himg.1.2]
    exact arity_rng_sub ho
  have hspec := (CARD_3.th9 (FUNCT_1.comp_isFunction (arity_isFunction ho) himg.1.1) hafun).mp haX
  have han : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      FUNCT_1.apply a n ∈ FUNCT_1.apply (imageSorts U1 F) (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
    intro n hn
    have hmem := hspec.2 n ((congrArg (fun d => n ∈ d) hcompdom).mpr hn)
    rwa [FUNCT_1.th13 (arity_isFunction ho).2 himg.1.1.2 hn] at hmem
  have hpre : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      pre n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply a n = FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (pre n) := by
    intro n hn
    have hs := arity_apply_mem ho hn
    have h1 := han n hn
    rw [imageSorts_apply_rng hF hU2 hs] at h1
    rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction (hF.2 _ hs)).2).mp h1 with ⟨z, hz, hzeq⟩
    have hzX : z ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      have hU2s : FUNCT_1.apply U2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ≠ (∅ : TarskiSet.{u}) :=
        fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨_, U2.sorts_ms.2.symm ▸ hs, he.symm⟩)
      rwa [FUNCT_2.functionOf_dom_eq (hF.2 _ hs) hU2s] at hz
    have hex : ∃ z, z ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply a n = FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) z :=
      ⟨z, hzX, hzeq⟩
    have hd : pre n = Classical.choose hex := by
      letI := Classical.propDecidable (∃ z, z ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply a n = FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) z)
      show (if h : ∃ z, z ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply a n = FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) z
        then Classical.choose h else ∅) = Classical.choose hex
      exact dite_eq_left hex
    rw [hd]
    exact Classical.choose_spec hex
  have hfArgs : f ∈ MSUALG_1.Args o U1 := by
    have h3 := PRALG_2.th3 (U0 := U1) hSne ho
    rw [h3.1]
    refine (CARD_3.th9 (FUNCT_1.comp_isFunction (arity_isFunction ho) U1.sorts_ms.1) hf).mpr
      ⟨hfdom.trans h3.2.1.symm, fun n hn => ?_⟩
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
    rw [hfval n hn', sorts_comp_arity_apply ho hn']
    exact (hpre n hn').1
  have haArgs : a ∈ MSUALG_1.Args o U2 := by
    have h3 := PRALG_2.th3 (U0 := U2) hSne ho
    rw [h3.1]
    refine (CARD_3.th9 (FUNCT_1.comp_isFunction (arity_isFunction ho) U2.sorts_ms.1) hafun).mpr
      ⟨hspec.1.trans (hcompdom.trans h3.2.1.symm), fun n hn => ?_⟩
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
    have hs := arity_apply_mem ho hn'
    have h1 := han n hn'
    rw [sorts_comp_arity_apply ho hn']
    exact himg.2 _ hs _ h1
  have hA1 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty f (h ▸ hfArgs)
  have hA2 : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haArgs)
  have hfa : hashApp (S := S) o F f = a := by
    symm
    refine (lm1 hSne ho hF hfArgs haArgs).mpr ?_
    intro n hn
    have h6f := th6 hSne ho hfArgs
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6f.2.1 ▸ hn
    rw [hfval n hn']
    exact (hpre n hn').2
  have e := hhom o ho hA1 f hfArgs
  rw [hfa] at e
  rw [MSUALG_2.msResult_eq hSne himg.1 ho, hxa, ← e]
  have hr := MSUALG_1.theResultSortOf_mem hSne ho
  rw [imageSorts_apply_rng hF hU2 hr]
  have hR1 : MSUALG_1.Result o U1 ≠ (∅ : TarskiSet.{u}) := by
    rw [result_eq_sort hSne ho]
    exact fun he => hU1 ((FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨_, U1.sorts_ms.2.symm ▸ hr, he.symm⟩)
  have hv := den_value_mem_result ho hfArgs hR1
  refine (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction (hF.2 _ hr)).2).mpr ⟨_, ?_, rfl⟩
  have hU2r : FUNCT_1.apply U2.Sorts (MSUALG_1.theResultSortOf S o) ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨_, U2.sorts_ms.2.symm ▸ hr, he.symm⟩)
  rw [FUNCT_2.functionOf_dom_eq (hF.2 _ hr) hU2r, ← result_eq_sort hSne ho]
  exact hv


/-- Mizar MSUALG_3:def 12: Image F, the image subalgebra. -/
noncomputable def Image {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    MSUALG_1.MSAlgebra S :=
  MSUALG_2.restrictAlg U2 (imageSorts U1 F) (imageSorts_isMSSubset hF hU2)
    (imageSorts_isOpersClosed hSne hF hhom hU1 hU2)

theorem def12 {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    (Image U1 U2 F hSne hF hhom hU1 hU2).Sorts = imageSorts U1 F := rfl

theorem Image_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    MSUALG_2.isMSSubAlgebra U2 (Image U1 U2 F hSne hF hhom hU1 hU2) :=
  MSUALG_2.restrictAlg_isMSSubAlgebra _ _ _ _

/-- Image F agrees with the subalgebra generated by the image sorts. -/
theorem Image_eq_GenMSAlg {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    Image U1 U2 F hSne hF hhom hU1 hU2 = MSUALG_2.GenMSAlg U2 (imageSorts U1 F) hSne (imageSorts_isMSSubset hF hU2) := by
  have hI := Image_isMSSubAlgebra U1 U2 F hSne hF hhom hU1 hU2
  have hG := MSUALG_2.GenMSAlg_isMSSubAlgebra U2 (imageSorts U1 F) hSne (imageSorts_isMSSubset hF hU2)
  have hsub := MSUALG_2.subset_GenMSAlg U2 (imageSorts U1 F) hSne (imageSorts_isMSSubset hF hU2)
  have hleast := MSUALG_2.GenMSAlg_least hSne (imageSorts_isMSSubset hF hU2) hI
    (PBOOLE.msSub_refl S.carrier (imageSorts U1 F))
  have h1 : PBOOLE.msSub S.carrier (MSUALG_2.GenMSAlg U2 (imageSorts U1 F) hSne (imageSorts_isMSSubset hF hU2)).Sorts
      (imageSorts U1 F) := hleast.1.2
  have hs : (Image U1 U2 F hSne hF hhom hU1 hU2).Sorts =
      (MSUALG_2.GenMSAlg U2 (imageSorts U1 F) hSne (imageSorts_isMSSubset hF hU2)).Sorts :=
    (def12 U1 U2 F hSne hF hhom hU1 hU2).trans
      (PBOOLE.th146 (imageSorts_isMSSubset hF hU2).1 hG.1.1 hsub h1)
  exact MSUALG_2.th9 hI hG hs


/-- Unlabeled: a homomorphism is an epimorphism iff its image is the codomain algebra. -/
theorem epi_iff_Image_eq {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isEpimorphism U1 U2 F ↔ Image U1 U2 F hSne hF hhom hU1 hU2 = U2 := by
  constructor
  · intro he
    apply MSUALG_2.th9 (Image_isMSSubAlgebra U1 U2 F hSne hF hhom hU1 hU2) (MSUALG_2.lm1 U2)
    rw [def12]
    refine PBOOLE.th3 (PBOOLE.msImage_isManySortedSet _ _ _) U2.sorts_ms fun i hi => ?_
    rw [imageSorts_apply_rng hF hU2 hi, he.2 i hi]
  · intro he
    refine ⟨hhom, fun i hi => ?_⟩
    have hs : imageSorts U1 F = U2.Sorts := by
      rw [← def12 U1 U2 F hSne hF hhom hU1 hU2, he]
    rw [← imageSorts_apply_rng hF hU2 hi, hs]

theorem imageSorts_component_nonempty {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S}
    {F i : TarskiSet.{u}} (hF : isMSFunOf U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted)
    (hi : i ∈ S.carrier) :
    FUNCT_1.apply (imageSorts U1 F) i ≠ (∅ : TarskiSet.{u}) := by
  rw [imageSorts_apply hi]
  have hU1i : FUNCT_1.apply U1.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU1 ((FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨i, U1.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hU2i : FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hdom := FUNCT_2.functionOf_dom_eq (hF.2 i hi) hU2i
  exact RELAT_1.th119 hU1i (fun _ hx => hdom.symm ▸ hx)

/-- Mizar MSUALG_3:Lm3: a homomorphism is a many-sorted function into its image. -/
theorem lm3 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isMSFunOf U1 (Image U1 U2 F hSne hF hhom hU1 hU2) F := by
  refine ⟨hF.1, fun i hi => ?_⟩
  have hU2i : FUNCT_1.apply U2.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr ⟨i, U2.sorts_ms.2.symm ▸ hi, he.symm⟩)
  have hdom := FUNCT_2.functionOf_dom_eq (hF.2 i hi) hU2i
  rw [def12]
  refine FUNCT_2.functionOf_of (FUNCT_2.functionOf_isFunction (hF.2 i hi)) hdom ?_
  intro y hy
  rw [imageSorts_apply_rng hF hU2 hi]
  exact hy


theorem args_mono_sorts {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hsub : PBOOLE.msSub S.carrier A.Sorts B.Sorts) :
    MSUALG_1.Args o A ⊆ MSUALG_1.Args o B := by
  intro x hx
  have h6 := th6 hSne ho hx
  have h3B := PRALG_2.th3 (U0 := B) hSne ho
  rw [h3B.1]
  refine (CARD_3.th9 (FUNCT_1.comp_isFunction (arity_isFunction ho) B.sorts_ms.1) h6.1).mpr
    ⟨h6.2.1.trans h3B.2.1.symm, fun n hn => ?_⟩
  have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3B.2.1 ▸ hn
  have hs := arity_apply_mem ho hn'
  have hmem := h6.2.2 n ((sorts_comp_arity_dom (U := A) ho).symm ▸ hn')
  rw [sorts_comp_arity_apply (U := A) ho hn'] at hmem
  rw [sorts_comp_arity_apply (U := B) ho hn']
  exact hsub _ hs _ hmem

/-- The denotation in a subalgebra is the restriction of the ambient denotation. -/
theorem den_subalgebra {S : MSUALG_1.ManySortedSign.{u}} {U2 U3 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (h3 : MSUALG_2.isMSSubAlgebra U2 U3) :
    MSUALG_1.Den o U3 = RELAT_1.restrict (MSUALG_1.Den o U2) (MSUALG_1.Args o U3) := by
  have hc := h3.2.2
  have hd : MSUALG_1.Den o U3 = FUNCT_1.apply (MSUALG_2.Opers U2 U3.Sorts) o := congrArg (fun c => FUNCT_1.apply c o) hc
  rw [hd, MSUALG_2.def8 ho]
  unfold MSUALG_2.operRestrict
  congr 1


theorem restrict_apply_of_mem {f X x : TarskiSet.{u}} (hf : FUNCT_1.isFunctionLike f)
    (hx : x ∈ RELAT_1.dom f ∩ X) :
    FUNCT_1.apply (RELAT_1.restrict f X) x = FUNCT_1.apply f x :=
  FUNCT_1.th48 hf hx

/-- Mizar MSUALG_3:20 (Th20): a homomorphism, read as a map into its image, is an epimorphism. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isEpimorphism U1 (Image U1 U2 F hSne hF hhom hU1 hU2) F := by
  let IM := Image U1 U2 F hSne hF hhom hU1 hU2
  have hsubA := Image_isMSSubAlgebra U1 U2 F hSne hF hhom hU1 hU2
  constructor
  · intro o ho hA x hx
    have hr := MSUALG_1.theResultSortOf_mem hSne ho
    have himgSub : PBOOLE.msSub S.carrier IM.Sorts U2.Sorts := hsubA.1.2
    have hArgsSub : MSUALG_1.Args o IM ⊆ MSUALG_1.Args o U2 := args_mono_sorts hSne ho himgSub
    have hFI : isMSFunOf U1 IM F := lm3 hSne hF hhom hU1 hU2
    have hIMne : ∀ i, i ∈ S.carrier → FUNCT_1.apply IM.Sorts i ≠ (∅ : TarskiSet.{u}) := by
      intro i hi
      rw [def12]
      exact imageSorts_component_nonempty hF hU1 hU2 hi
    -- hash lands in Args of image
    have hhashIM : hashApp (S := S) o F x ∈ MSUALG_1.Args o IM := by
      have hAI : MSUALG_1.Args o IM ≠ (∅ : TarskiSet.{u}) := by
        intro he
        have h3 := PRALG_2.th3 (U0 := IM) hSne ho
        have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) IM.Sorts) :=
          FUNCT_1.comp_isFunction (arity_isFunction ho) IM.sorts_ms.1
        rcases (FUNCT_1.def3 hcompf.2).mp ((CARD_3.th26 hcompf).mp (h3.1 ▸ he)) with ⟨n, hn, hval⟩
        have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hn
        rw [sorts_comp_arity_apply ho hn'] at hval
        exact hIMne _ (arity_apply_mem ho hn') hval.symm
      rw [hashApp_eq_msApp hSne ho hFI hx hA hAI]
      exact msApp_mem_Args hSne ho hFI hx hAI
    have hhash2 : hashApp (S := S) o F x ∈ MSUALG_1.Args o U2 := hArgsSub _ hhashIM
    have e := hhom o ho hA x hx
    rw [e, den_subalgebra ho hsubA]
    have hdomDen : RELAT_1.dom (MSUALG_1.Den o U2) = MSUALG_1.Args o U2 ∨ MSUALG_1.Den o U2 = (∅ : TarskiSet.{u}) := by
      by_cases hR : MSUALG_1.Result o U2 = (∅ : TarskiSet.{u})
      · exact Or.inr ((MSUALG_1.Den_isFunctionOf (A := U2) ho).2.2 hR)
      · exact Or.inl (FUNCT_2.functionOf_dom_eq (MSUALG_1.Den_isFunctionOf ho) hR)
    rcases hdomDen with hd | hd
    · exact (FUNCT_1.th48 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := U2) ho)).2
        ((XBOOLE_0.def4 _ _ _).mpr ⟨hd.symm ▸ hhash2, hhashIM⟩)).symm
    · rw [hd]
      have : RELAT_1.restrict (∅ : TarskiSet.{u}) (MSUALG_1.Args o IM) = (∅ : TarskiSet.{u}) :=
        RELAT_1.th82
      rw [this]
  · intro i hi
    rw [def12, imageSorts_apply_rng hF hU2 hi]


/-- Mizar MSUALG_3:Lm4: a homomorphism into a subalgebra is a homomorphism into the ambient algebra. -/
theorem lm4 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 U3 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (h3 : MSUALG_2.isMSSubAlgebra U2 U3)
    (hG : isMSFunOf U1 U3 F) (hhom : isHomomorphism U1 U3 F)
    (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) (hU3 : MSUALG_1.isNonEmpty U3.toManySorted) :
    isHomomorphism U1 U2 F := by
  intro o ho hA x hx
  have hsub : PBOOLE.msSub S.carrier U3.Sorts U2.Sorts := h3.1.2
  have hA3 : MSUALG_1.Args o U3 ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have h3p := PRALG_2.th3 (U0 := U3) hSne ho
    have hcompf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) U3.Sorts) :=
      FUNCT_1.comp_isFunction (arity_isFunction ho) U3.sorts_ms.1
    rcases (FUNCT_1.def3 hcompf.2).mp ((CARD_3.th26 hcompf).mp (h3p.1 ▸ he)) with ⟨n, hn, hval⟩
    have hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3p.2.1 ▸ hn
    rw [sorts_comp_arity_apply ho hn'] at hval
    exact hU3 ((FUNCT_1.def3 U3.sorts_ms.1.2).mpr ⟨_, U3.sorts_ms.2.symm ▸ arity_apply_mem ho hn', hval⟩)
  have e := hhom o ho hA x hx
  have hhash3 : hashApp (S := S) o F x ∈ MSUALG_1.Args o U3 := by
    rw [hashApp_eq_msApp hSne ho hG hx hA hA3]
    exact msApp_mem_Args hSne ho hG hx hA3
  have hhash2 : hashApp (S := S) o F x ∈ MSUALG_1.Args o U2 := args_mono_sorts hSne ho hsub _ hhash3
  rw [e, den_subalgebra ho h3]
  have hR : MSUALG_1.Result o U2 ≠ (∅ : TarskiSet.{u}) := by
    rw [result_eq_sort hSne ho]
    exact fun he => hU2 ((FUNCT_1.def3 U2.sorts_ms.1.2).mpr
      ⟨_, U2.sorts_ms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne ho, he.symm⟩)
  have hd := FUNCT_2.functionOf_dom_eq (MSUALG_1.Den_isFunctionOf (A := U2) ho) hR
  exact (FUNCT_1.th48 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := U2) ho)).2
    ((XBOOLE_0.def4 _ _ _).mpr ⟨hd.symm ▸ hhash2, hhash3⟩))

/-- Mizar MSUALG_3:22 (Th22): the inclusion identity of a subalgebra is a monomorphism. -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (h2 : MSUALG_2.isMSSubAlgebra U1 U2)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isMonomorphism U2 U1 (msId S.carrier U2.Sorts) := by
  have hid3 : isMSFunOf U2 U2 (msId S.carrier U2.Sorts) := msId_isMSFunOf _ U2.sorts_ms
  refine ⟨lm4 hSne h2 hid3 (th9 U2 hSne) hU1 hU2, msId_oneToOne _ _⟩

/-- Unlabeled: a homomorphism factors as an epimorphism onto its image followed by a monomorphism. -/
theorem factorization {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hF : isMSFunOf U1 U2 F) (hhom : isHomomorphism U1 U2 F)
    (hU1 : MSUALG_1.isNonEmpty U1.toManySorted) (hU2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    isEpimorphism U1 (Image U1 U2 F hSne hF hhom hU1 hU2) F ∧
      isMonomorphism (Image U1 U2 F hSne hF hhom hU1 hU2) U2
        (msId S.carrier (Image U1 U2 F hSne hF hhom hU1 hU2).Sorts) ∧
      F = PBOOLE.msComp (msId S.carrier (Image U1 U2 F hSne hF hhom hU1 hU2).Sorts) F := by
  have hI := Image_isMSSubAlgebra U1 U2 F hSne hF hhom hU1 hU2
  have hIne : MSUALG_1.isNonEmpty (Image U1 U2 F hSne hF hhom hU1 hU2).toManySorted := by
    intro he
    rcases (FUNCT_1.def3 (Image U1 U2 F hSne hF hhom hU1 hU2).sorts_ms.1.2).mp he with ⟨i, hi, hval⟩
    have hi' : i ∈ S.carrier := (Image U1 U2 F hSne hF hhom hU1 hU2).sorts_ms.2 ▸ hi
    rw [def12] at hval
    exact imageSorts_component_nonempty hF hU1 hU2 hi' hval.symm
  refine ⟨th20 hSne hF hhom hU1 hU2, th22 hSne hI hU2 hIne, ?_⟩
  exact (th4 (lm3 hSne hF hhom hU1 hU2)).symm

end MSUALG_3
