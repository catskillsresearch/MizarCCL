module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_2
public import MizarCCL.TREES_4
public import MizarCCL.PBOOLE
public import MizarCCL.PZFMISC1
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.MSAFREE2

@[expose] public section

/-!
# EXTENS_1 — Extensions of Mappings on Generator Set

Faithful Lean 4 translation of Mizar MML article `EXTENS_1` by Artur Korniłowicz (1995):
- Preliminary lemma `Lm1` (`G ** F` is a ManySortedSet of `I`).
- Facts about many-sorted functions and restriction `||` (`Th1`–`Th6`).
- `doms` and `rngs` of many-sorted functions (`Th7`–`Th11`).
- Categorical characterizations of `"onto"` and `"1-1"` many-sorted functions (`Th12`–`Th13`).
- Uniqueness of homomorphism extensions from generator sets and categorical
  characterizations of epimorphisms and monomorphisms (`Th14`–`Th19`, plus the
  cluster registration of non-empty generator sets).
-/

namespace EXTENS_1

open scoped Classical

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hne => h (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hne ⟨x, hx⟩)

private theorem ms_nonEmpty_at {I B i : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B) (hi : i ∈ I) :
    FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hBne (h0 ▸ (FUNCT_1.def3 hBms.1.2).mpr ⟨i, hBms.2.symm ▸ hi, rfl⟩)

private theorem ms_eq {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (heq : ∀ i, i ∈ I → FUNCT_1.apply A i = FUNCT_1.apply B i) : A = B :=
  FUNCT_1.th2 hA.1 hB.1 (hA.2.trans hB.2.symm) fun i hi => heq i (hA.2 ▸ hi)

private theorem mkFunc_ms (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSAFREE.mkFunc I F) := by
  unfold MSAFREE.mkFunc
  have hs := Classical.choose_spec (MSAFREE.mkFunc_exists I F)
  exact ⟨hs.1, hs.2.1⟩

private theorem mkFunc_app {I i : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (MSAFREE.mkFunc I F) i = F i := by
  unfold MSAFREE.mkFunc
  exact (Classical.choose_spec (MSAFREE.mkFunc_exists I F)).2.2 i hi

private theorem mkFunc_funOf {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hB : ∀ x, x ∈ A → F x ∈ B) :
    FUNCT_2.isFunctionOf (MSAFREE.mkFunc A F) A B := by
  have hms := mkFunc_ms A F
  refine FUNCT_2.functionOf_of hms.1 hms.2 fun y hy => ?_
  rcases (FUNCT_1.def3 hms.1.2).mp hy with ⟨x, hxd, rfl⟩
  rw [mkFunc_app (hms.2 ▸ hxd)]
  exact hB x (hms.2 ▸ hxd)

private theorem restrict_eq_self {f X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hsub : RELAT_1.dom f ⊆ X) :
    RELAT_1.restrict f X = f := by
  have hres := FUNCT_1.restrict_isFunction hf (X := X)
  have hdom : RELAT_1.dom (RELAT_1.restrict f X) = RELAT_1.dom f := by
    rw [RELAT_1.th61]; exact XBOOLE_1.th28 hsub
  exact FUNCT_1.th2 hres hf hdom fun x hx => FUNCT_1.th47 hf.2 hx

private theorem msRestrict_ms (I F C : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSAFREE.msRestrict I F C) :=
  mkFunc_ms I _

private theorem msComp_ms {I F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedSet I F) (hG : PBOOLE.isManySortedSet I G) :
    PBOOLE.isManySortedSet I (PBOOLE.msComp G F) :=
  ⟨PBOOLE.msComp_isFunction G F, (MSUALG_3.th2 hF hG).1⟩

private theorem msComp_app {I F G i : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedSet I F) (hG : PBOOLE.isManySortedSet I G) (hi : i ∈ I) :
    FUNCT_1.apply (PBOOLE.msComp G F) i = RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i) :=
  (MSUALG_3.th2 hF hG).2 i hi

private theorem msComp_isManySortedFunctionOf {I A B C F G : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B)
    (hCms : PBOOLE.isManySortedSet I C) (hCne : MSAFREE.isNonEmptyMS C)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I B C G) :
    PBOOLE.isManySortedFunctionOf I A C (PBOOLE.msComp G F) := by
  refine ⟨msComp_ms hF.1 hG.1, fun i hi => ?_⟩
  rw [msComp_app hF.1 hG.1 hi]
  have hFi := hF.2 i hi; have hGi := hG.2 i hi
  have hFfun := FUNCT_2.functionOf_isFunction hFi
  have hGfun := FUNCT_2.functionOf_isFunction hGi
  have hBi := ms_nonEmpty_at hBms hBne hi
  have hCi := ms_nonEmpty_at hCms hCne hi
  have hdom : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i)) = FUNCT_1.apply A i := by
    apply eq_of_mem; intro a; rw [FUNCT_1.th11 hFfun.2, hFi.2.1 hBi, hGi.2.1 hCi]
    exact ⟨fun h => h.1, fun ha => ⟨ha, FUNCT_2.th5 hFi hBi ha⟩⟩
  refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hFfun hGfun) hdom fun y hy => ?_
  rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hFfun hGfun).2).mp hy with ⟨a, had, rfl⟩
  rw [FUNCT_1.th12 hFfun.2 hGfun.2 had]
  exact FUNCT_2.th5 hGi hCi (FUNCT_2.th5 hFi hBi (hdom ▸ had))

/-! ## Section 1: Preliminaries (`Lm1`) -/

/-- `EXTENS_1:Lm1` — `G ** F` is a ManySortedSet of `I`. -/
theorem lm1 {I A B C F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I B C G) :
    PBOOLE.isManySortedSet I (PBOOLE.msComp G F) :=
  msComp_ms hF.1 hG.1

/-! ## Section 2: Facts about Many-Sorted Functions (`Th1`–`Th6`) -/

/-- `EXTENS_1:1` (`Th1`) — if `A ⊆ X` and `X` is a ManySortedSubset of `A`, then `F || X = F`. -/
theorem th1 {I A B F X : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hXA : PBOOLE.isManySortedSubset I A X)
    (hAX : PBOOLE.msSub I A X) :
    MSAFREE.msRestrict I F X = F := by
  refine ms_eq (MSAFREE.msRestrict_isManySortedFunction hXA hF).1 hF.1 fun i hi => ?_
  rw [MSAFREE.msRestrict_apply hi]
  have hFi := hF.2 i hi
  have hffun := FUNCT_2.functionOf_isFunction hFi
  have hBi : FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}) := ms_nonEmpty_at hBms hBne hi
  exact restrict_eq_self hffun (hFi.2.1 hBi ▸ hAX i hi)

/-- `EXTENS_1:2` (`Th2`) — for `M ⊆ A`, `F.:.:M ⊆ F.:.:A`. -/
theorem th2 {I A B M F : TarskiSet.{u}}
    (hMA : PBOOLE.isManySortedSubset I A M)
    (_hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.msSub I (PBOOLE.msImage I F M) (PBOOLE.msImage I F A) := by
  intro i hi
  rw [PBOOLE.def20 hi, PBOOLE.def20 hi]
  exact RELAT_1.th123 (hMA.2 i hi)

/-- `EXTENS_1:3` (`Th3`) — if `M1 ⊆ M2 ⊆ A`, then `(F || M2).:.:M1 = F.:.:M1`. -/
theorem th3 {I A B F M1 M2 : TarskiSet.{u}}
    (_hF : PBOOLE.isManySortedFunctionOf I A B F)
    (_hM1 : PBOOLE.isManySortedSubset I A M1)
    (_hM2 : PBOOLE.isManySortedSubset I A M2)
    (hsub : PBOOLE.msSub I M1 M2) :
    PBOOLE.msImage I (MSAFREE.msRestrict I F M2) M1 = PBOOLE.msImage I F M1 := by
  refine ms_eq (PBOOLE.msImage_isManySortedSet I _ M1) (PBOOLE.msImage_isManySortedSet I F M1) fun i hi => ?_
  rw [PBOOLE.def20 hi, PBOOLE.def20 hi, MSAFREE.msRestrict_apply hi]
  exact RELAT_1.th129 (hsub i hi)

/-- `EXTENS_1:4` (`Th4`) — `(G ** F) || X = G ** (F || X)`. -/
theorem th4 {I A B C F G X : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I B C G)
    (hXA : PBOOLE.isManySortedSubset I A X) :
    MSAFREE.msRestrict I (PBOOLE.msComp G F) X = PBOOLE.msComp G (MSAFREE.msRestrict I F X) := by
  have hFX := MSAFREE.msRestrict_isManySortedFunction hXA hF
  refine ms_eq (msRestrict_ms I _ X) (msComp_ms hFX.1 hG.1) fun i hi => ?_
  rw [MSAFREE.msRestrict_apply hi, msComp_app hF.1 hG.1 hi, msComp_app hFX.1 hG.1 hi,
      MSAFREE.msRestrict_apply hi]
  exact RELAT_1.th83

/-- `EXTENS_1:5` (`Th5`) — if `A is_transformable_to B` and `B ⊆ C`, then
    every ManySortedFunction of `A, B` is a ManySortedFunction of `A, C`. -/
theorem th5 {I A B C F : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hBC : PBOOLE.isManySortedSubset I C B) :
    PBOOLE.isManySortedFunctionOf I A C F := by
  refine ⟨hF.1, fun i hi => ?_⟩
  exact FUNCT_2.th7 (hF.2 i hi) (fun hB0 => htr i hi hB0) (hBC.2 i hi)

/-- `EXTENS_1:6` (`Th6`) — if `F` is `"1-1"`, then `F || X` is `"1-1"`. -/
theorem th6 {I A B F X : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hXA : PBOOLE.isManySortedSubset I A X)
    (h11 : MSUALG_3.isMSOneToOne F) :
    MSUALG_3.isMSOneToOne (MSAFREE.msRestrict I F X) := by
  have hFX := MSAFREE.msRestrict_isManySortedFunction hXA hF
  refine (MSUALG_3.th1 hFX.1).mpr fun i hi => ?_
  rw [MSAFREE.msRestrict_apply hi]
  exact FUNCT_1.th52 (FUNCT_2.functionOf_isFunction (hF.2 i hi)).2 ((MSUALG_3.th1 hF.1).mp h11 i hi)

/-! ## Section 3: `doms` and `rngs` of Many-Sorted Functions (`Th7`–`Th11`) -/

/-- `EXTENS_1:7` (`Th7`) — `doms (F || X) ⊆ doms F`. -/
theorem th7 {I A B F X : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hXA : PBOOLE.isManySortedSubset I A X) :
    PBOOLE.msSub I (FUNCT_6.doms (MSAFREE.msRestrict I F X)) (FUNCT_6.doms F) := by
  have hFX := MSAFREE.msRestrict_isManySortedFunction hXA hF
  intro i hi
  have h1 := (FUNCT_6.th22 hFX.1.1 (FUNCT_2.functionOf_isFunction (hFX.2 i hi)) (hFX.1.2.symm ▸ hi) rfl).2.1
  have h2 := (FUNCT_6.th22 hF.1.1 (FUNCT_2.functionOf_isFunction (hF.2 i hi)) (hF.1.2.symm ▸ hi) rfl).2.1
  rw [h1, h2, MSAFREE.msRestrict_apply hi]
  exact RELAT_1.th60

/-- `EXTENS_1:8` (`Th8`) — `rngs (F || X) ⊆ rngs F`. -/
theorem th8 {I A B F X : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hXA : PBOOLE.isManySortedSubset I A X) :
    PBOOLE.msSub I (FUNCT_6.rngs (MSAFREE.msRestrict I F X)) (FUNCT_6.rngs F) := by
  have hFX := MSAFREE.msRestrict_isManySortedFunction hXA hF
  intro i hi
  have h1 := (FUNCT_6.th22 hFX.1.1 (FUNCT_2.functionOf_isFunction (hFX.2 i hi)) (hFX.1.2.symm ▸ hi) rfl).2.2.2
  have h2 := (FUNCT_6.th22 hF.1.1 (FUNCT_2.functionOf_isFunction (hF.2 i hi)) (hF.1.2.symm ▸ hi) rfl).2.2.2
  rw [h1, h2, MSAFREE.msRestrict_apply hi]
  exact RELAT_1.th70

/-- `EXTENS_1:9` (`Th9`) — `F is "onto" ↔ rngs F = B`. -/
theorem th9 {I A B F : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    MSUALG_3.isMSOnto I B F ↔ FUNCT_6.rngs F = B := by
  have hdom_rngs : RELAT_1.dom (FUNCT_6.rngs F) = I := by
    rw [(FUNCT_6.def3 F).1]
    exact eq_of_mem fun i => by
      rw [FUNCT_6.th19 hF.1.1 i, hF.1.2]
      exact ⟨fun h => h.1, fun hi => ⟨hi, FUNCT_2.functionOf_isFunction (hF.2 i hi)⟩⟩
  constructor
  · intro honto
    refine ms_eq ⟨FUNCT_6.rngs_isFunction F, hdom_rngs⟩ hBms fun i hi => ?_
    rw [(FUNCT_6.th22 hF.1.1 (FUNCT_2.functionOf_isFunction (hF.2 i hi)) (hF.1.2.symm ▸ hi) rfl).2.2.2]
    exact honto i hi
  · intro hrngs i hi
    rw [← (FUNCT_6.th22 hF.1.1 (FUNCT_2.functionOf_isFunction (hF.2 i hi)) (hF.1.2.symm ▸ hi) rfl).2.2.2, hrngs]

/-- `EXTENS_1:10` (`Th10`) — `rngs (Reverse X) = X`. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}}
    (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) :
    FUNCT_6.rngs (MSAFREE.Reverse S X) = X := by
  have hR := MSAFREE.Reverse_isManySortedFunctionOf hvoid hXms
  refine (th9 hXms hR).mp fun s hs => ?_
  apply eq_of_mem; intro y
  have hRs := hR.2 s hs
  have hRfun := FUNCT_2.functionOf_isFunction hRs
  constructor
  · intro hy
    obtain ⟨t, htd, rfl⟩ := (FUNCT_1.def3 hRfun.2).mp hy
    by_cases hXs : FUNCT_1.apply X s = (∅ : TarskiSet.{u})
    · exfalso
      have hpair : TARSKI.pair t (FUNCT_1.apply (FUNCT_1.apply (MSAFREE.Reverse S X) s) t) ∈
          FUNCT_1.apply (MSAFREE.Reverse S X) s :=
        (FUNCT_1.def2 (f := FUNCT_1.apply (MSAFREE.Reverse S X) s) (x := t)).1 htd
      exact not_mem_empty _ (hXs ▸ (ZFMISC_1.th87.mp (hRs.1.2 _ hpair)).2)
    · exact FUNCT_2.th5 hRs hXs (hRs.2.1 hXs ▸ htd)
  · intro hy
    have hXs : FUNCT_1.apply X s ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty y (h0 ▸ hy)
    have htFG : TREES_4.rootTree (TARSKI.pair y s) ∈ MSAFREE.FreeGenAt S X s :=
      (MSAFREE.FreeGenAt_mem hvoid hXms hs).mpr ⟨y, hy, rfl⟩
    have hdomR : RELAT_1.dom (FUNCT_1.apply (MSAFREE.Reverse S X) s) = MSAFREE.FreeGenAt S X s := by
      rw [hRs.2.1 hXs, MSAFREE.FreeGen_apply hs]
    refine (FUNCT_1.def3 hRfun.2).mpr ⟨TREES_4.rootTree (TARSKI.pair y s), hdomR.symm ▸ htFG, ?_⟩
    rw [MSAFREE.Reverse_apply hs]
    exact (MSAFREE.ReverseAt_apply hvoid hXms hs hy).symm

/-- `EXTENS_1:11` (`Th11`) — if `rngs F ⊆ X`, then `(G || X) ** F = G ** F`. -/
theorem th11 {I A B C F G X : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B)
    (hCms : PBOOLE.isManySortedSet I C) (hCne : MSAFREE.isNonEmptyMS C)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I B C G)
    (hXB : PBOOLE.isManySortedSubset I B X)
    (hsub : PBOOLE.msSub I (FUNCT_6.rngs F) X) :
    PBOOLE.msComp (MSAFREE.msRestrict I G X) F = PBOOLE.msComp G F := by
  have hGX := MSAFREE.msRestrict_isManySortedFunction hXB hG
  refine ms_eq (msComp_ms hF.1 hGX.1) (msComp_ms hF.1 hG.1) fun i hi => ?_
  rw [msComp_app hF.1 hGX.1 hi, msComp_app hF.1 hG.1 hi, MSAFREE.msRestrict_apply hi]
  have hFi := hF.2 i hi
  have hGi := hG.2 i hi
  have hFfun := FUNCT_2.functionOf_isFunction hFi
  have hGfun := FUNCT_2.functionOf_isFunction hGi
  have hGres := FUNCT_1.restrict_isFunction hGfun (X := FUNCT_1.apply X i)
  have hrng_sub : RELAT_1.rng (FUNCT_1.apply F i) ⊆ FUNCT_1.apply X i := by
    have h22 := (FUNCT_6.th22 hF.1.1 hFfun (hF.1.2.symm ▸ hi) rfl).2.2.2
    exact h22 ▸ hsub i hi
  have hBi := ms_nonEmpty_at hBms hBne hi
  have hCi := ms_nonEmpty_at hCms hCne hi
  have hdomG : RELAT_1.dom (FUNCT_1.apply G i) = FUNCT_1.apply B i := hGi.2.1 hCi
  have hdomGres : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply G i) (FUNCT_1.apply X i)) = FUNCT_1.apply X i := by
    rw [RELAT_1.th61, hdomG, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (hXB.2 i hi)
  have hdom1 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (RELAT_1.restrict (FUNCT_1.apply G i) (FUNCT_1.apply X i))) =
      FUNCT_1.apply A i := by
    apply eq_of_mem; intro a
    rw [FUNCT_1.th11 hFfun.2, hFi.2.1 hBi, hdomGres]
    exact ⟨fun h => h.1, fun ha => ⟨ha, hrng_sub _ ((FUNCT_1.def3 hFfun.2).mpr ⟨a, (hFi.2.1 hBi).symm ▸ ha, rfl⟩)⟩⟩
  have hdom2 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i)) = FUNCT_1.apply A i := by
    apply eq_of_mem; intro a
    rw [FUNCT_1.th11 hFfun.2, hFi.2.1 hBi, hdomG]
    exact ⟨fun h => h.1, fun ha => ⟨ha, FUNCT_2.th5 hFi hBi ha⟩⟩
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hFfun hGres) (FUNCT_1.comp_isFunction hFfun hGfun)
    (hdom1.trans hdom2.symm) fun a ha => ?_
  have haA : a ∈ FUNCT_1.apply A i := hdom1 ▸ ha
  have ha2 : a ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i)) := hdom2.symm ▸ haA
  rw [FUNCT_1.th12 hFfun.2 hGres.2 ha, FUNCT_1.th12 hFfun.2 hGfun.2 ha2]
  have hfaX : FUNCT_1.apply (FUNCT_1.apply F i) a ∈
      RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply G i) (FUNCT_1.apply X i)) := by
    rw [hdomGres]
    exact hrng_sub _ ((FUNCT_1.def3 hFfun.2).mpr ⟨a, (hFi.2.1 hBi).symm ▸ haA, rfl⟩)
  exact FUNCT_1.th47 hGfun.2 hfaX

/-! ## Section 4: Other Properties of `"onto"` and `"1-1"` (`Th12`–`Th13`) -/

/-- `EXTENS_1:12` (`Th12`) — `F : A → B` is `"onto"` iff `F` is right-cancellable for all
    non-empty `C` and `G, H : B → C`. -/
theorem th12 {I A B F : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    MSUALG_3.isMSOnto I B F ↔
      ∀ C G H, PBOOLE.isManySortedSet I C → MSAFREE.isNonEmptyMS C →
        PBOOLE.isManySortedFunctionOf I B C G → PBOOLE.isManySortedFunctionOf I B C H →
        PBOOLE.msComp G F = PBOOLE.msComp H F → G = H := by
  constructor
  · intro honto C G H hCms hCne hG hH heq
    refine ms_eq hG.1 hH.1 fun i hi => ?_
    have hFi := hF.2 i hi
    have hGi := hG.2 i hi
    have hHi := hH.2 i hi
    have hFfun := FUNCT_2.functionOf_isFunction hFi
    have hGfun := FUNCT_2.functionOf_isFunction hGi
    have hHfun := FUNCT_2.functionOf_isFunction hHi
    have hCi := ms_nonEmpty_at hCms hCne hi
    refine FUNCT_1.th2 hGfun hHfun ((hGi.2.1 hCi).trans (hHi.2.1 hCi).symm) fun y hy => ?_
    have hyB : y ∈ FUNCT_1.apply B i := hGi.2.1 hCi ▸ hy
    have hyRng : y ∈ RELAT_1.rng (FUNCT_1.apply F i) := (honto i hi).symm ▸ hyB
    obtain ⟨x, hxd, hfx⟩ := (FUNCT_1.def3 hFfun.2).mp hyRng
    have heqi := congrArg (fun M => FUNCT_1.apply M i) heq
    rw [msComp_app hF.1 hG.1 hi, msComp_app hF.1 hH.1 hi] at heqi
    have hxGF : x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i)) :=
      (FUNCT_1.th11 hFfun.2).mpr ⟨hxd, (hGi.2.1 hCi).symm ▸ (hfx ▸ hyB)⟩
    have hxHF : x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply H i)) :=
      (FUNCT_1.th11 hFfun.2).mpr ⟨hxd, (hHi.2.1 hCi).symm ▸ (hfx ▸ hyB)⟩
    have hval := congrArg (fun f => FUNCT_1.apply f x) heqi
    rw [FUNCT_1.th12 hFfun.2 hGfun.2 hxGF, FUNCT_1.th12 hFfun.2 hHfun.2 hxHF, ← hfx] at hval
    exact hval
  · intro hcancel
    let c0 : TarskiSet.{u} := ∅
    let c1 : TarskiSet.{u} := TARSKI.singleton ∅
    let two : TarskiSet.{u} := TARSKI.upair c0 c1
    have hc0_mem : c0 ∈ two := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have hc1_mem : c1 ∈ two := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have hc01 : c0 ≠ c1 := fun h => not_mem_empty c0 (by
      have hm : c0 ∈ c1 := (TARSKI.def1 c0 c0).mpr rfl
      rwa [← h] at hm)
    let C := MSAFREE.mkFunc I (fun _ => two)
    have hCms : PBOOLE.isManySortedSet I C := mkFunc_ms I _
    have hCne : MSAFREE.isNonEmptyMS C := by
      intro h0
      rcases (FUNCT_1.def3 hCms.1.2).mp h0 with ⟨i, hi, hi0⟩
      rw [mkFunc_app (hCms.2 ▸ hi)] at hi0
      exact not_mem_empty c0 (hi0 ▸ hc0_mem)
    let G := MSAFREE.mkFunc I (fun i => MSAFREE.mkFunc (FUNCT_1.apply B i) (fun _ => c0))
    let H := MSAFREE.mkFunc I (fun i => MSAFREE.mkFunc (FUNCT_1.apply B i)
      (fun y => if y ∈ RELAT_1.rng (FUNCT_1.apply F i) then c0 else c1))
    have hG_msf : PBOOLE.isManySortedFunctionOf I B C G := by
      refine ⟨mkFunc_ms I _, fun i hi => ?_⟩
      rw [mkFunc_app hi, mkFunc_app hi]
      exact mkFunc_funOf fun _ _ => hc0_mem
    have hH_msf : PBOOLE.isManySortedFunctionOf I B C H := by
      refine ⟨mkFunc_ms I _, fun i hi => ?_⟩
      rw [mkFunc_app hi, mkFunc_app hi]
      exact mkFunc_funOf fun y _ => by split <;> assumption
    have hGF_HF : PBOOLE.msComp G F = PBOOLE.msComp H F := by
      refine ms_eq (lm1 hF hG_msf) (lm1 hF hH_msf) fun i hi => ?_
      rw [msComp_app hF.1 hG_msf.1 hi, msComp_app hF.1 hH_msf.1 hi]
      have hFi := hF.2 i hi
      have hGi := hG_msf.2 i hi
      have hHi := hH_msf.2 i hi
      have hFfun := FUNCT_2.functionOf_isFunction hFi
      have hGfun := FUNCT_2.functionOf_isFunction hGi
      have hHfun := FUNCT_2.functionOf_isFunction hHi
      have hBi := ms_nonEmpty_at hBms hBne hi
      have hCi := ms_nonEmpty_at hCms hCne hi
      have hdomG : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i)) = FUNCT_1.apply A i := by
        apply eq_of_mem; intro a; rw [FUNCT_1.th11 hFfun.2, hFi.2.1 hBi, hGi.2.1 hCi]
        exact ⟨fun h => h.1, fun ha => ⟨ha, FUNCT_2.th5 hFi hBi ha⟩⟩
      have hdomH : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply H i)) = FUNCT_1.apply A i := by
        apply eq_of_mem; intro a; rw [FUNCT_1.th11 hFfun.2, hFi.2.1 hBi, hHi.2.1 hCi]
        exact ⟨fun h => h.1, fun ha => ⟨ha, FUNCT_2.th5 hFi hBi ha⟩⟩
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hFfun hGfun) (FUNCT_1.comp_isFunction hFfun hHfun)
        (hdomG.trans hdomH.symm) fun a ha => ?_
      have haA : a ∈ FUNCT_1.apply A i := hdomG ▸ ha
      have haH : a ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply H i)) := hdomH.symm ▸ haA
      rw [FUNCT_1.th12 hFfun.2 hGfun.2 ha, FUNCT_1.th12 hFfun.2 hHfun.2 haH,
          mkFunc_app hi, mkFunc_app hi]
      have hfaB : FUNCT_1.apply (FUNCT_1.apply F i) a ∈ FUNCT_1.apply B i := FUNCT_2.th5 hFi hBi haA
      have hfaRng : FUNCT_1.apply (FUNCT_1.apply F i) a ∈ RELAT_1.rng (FUNCT_1.apply F i) :=
        (FUNCT_1.def3 hFfun.2).mpr ⟨a, (hFi.2.1 hBi).symm ▸ haA, rfl⟩
      rw [mkFunc_app hfaB, mkFunc_app hfaB, ite_eq_left hfaRng]
    have hGH := hcancel C G H hCms hCne hG_msf hH_msf hGF_HF
    intro i hi
    apply eq_of_mem; intro y
    have hFi := hF.2 i hi
    have hFfun := FUNCT_2.functionOf_isFunction hFi
    have hBi := ms_nonEmpty_at hBms hBne hi
    constructor
    · intro hy
      rcases (FUNCT_1.def3 hFfun.2).mp hy with ⟨x, hxd, rfl⟩
      exact FUNCT_2.th5 hFi hBi (hFi.2.1 hBi ▸ hxd)
    · intro hyB
      refine Classical.byContradiction fun hnot => ?_
      have heqi := congrArg (fun M => FUNCT_1.apply (FUNCT_1.apply M i) y) hGH
      rw [mkFunc_app hi, mkFunc_app hi, mkFunc_app hyB, mkFunc_app hyB, ite_eq_right hnot] at heqi
      exact hc01 heqi

/-- `EXTENS_1:13` (`Th13`) — for non-empty `A`, `F : A → B` is `"1-1"` iff `F` is
    left-cancellable for all `C` and `G, H : C → A`. -/
theorem th13 {I A B F : TarskiSet.{u}}
    (hAms : PBOOLE.isManySortedSet I A) (hAne : MSAFREE.isNonEmptyMS A)
    (hBms : PBOOLE.isManySortedSet I B) (hBne : MSAFREE.isNonEmptyMS B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    MSUALG_3.isMSOneToOne F ↔
      ∀ C G H, PBOOLE.isManySortedSet I C →
        PBOOLE.isManySortedFunctionOf I C A G → PBOOLE.isManySortedFunctionOf I C A H →
        PBOOLE.msComp F G = PBOOLE.msComp F H → G = H := by
  constructor
  · intro h11 C G H _hCms hG hH heq
    refine ms_eq hG.1 hH.1 fun i hi => ?_
    have hFi := hF.2 i hi
    have hGi := hG.2 i hi
    have hHi := hH.2 i hi
    have hFfun := FUNCT_2.functionOf_isFunction hFi
    have hGfun := FUNCT_2.functionOf_isFunction hGi
    have hHfun := FUNCT_2.functionOf_isFunction hHi
    have hAi := ms_nonEmpty_at hAms hAne hi
    have hBi := ms_nonEmpty_at hBms hBne hi
    refine FUNCT_1.th2 hGfun hHfun ((hGi.2.1 hAi).trans (hHi.2.1 hAi).symm) fun c hc => ?_
    have hcC : c ∈ FUNCT_1.apply C i := hGi.2.1 hAi ▸ hc
    have hgc : FUNCT_1.apply (FUNCT_1.apply G i) c ∈ FUNCT_1.apply A i := FUNCT_2.th5 hGi hAi hcC
    have hhc : FUNCT_1.apply (FUNCT_1.apply H i) c ∈ FUNCT_1.apply A i := FUNCT_2.th5 hHi hAi hcC
    have heqi := congrArg (fun M => FUNCT_1.apply (FUNCT_1.apply M i) c) heq
    rw [msComp_app hG.1 hF.1 hi, msComp_app hH.1 hF.1 hi] at heqi
    have hcFG : c ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply G i) (FUNCT_1.apply F i)) :=
      (FUNCT_1.th11 hGfun.2).mpr ⟨hc, (hFi.2.1 hBi).symm ▸ hgc⟩
    have hcFH : c ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply H i) (FUNCT_1.apply F i)) :=
      (FUNCT_1.th11 hHfun.2).mpr ⟨(hHi.2.1 hAi).symm ▸ hcC, (hFi.2.1 hBi).symm ▸ hhc⟩
    rw [FUNCT_1.th12 hGfun.2 hFfun.2 hcFG, FUNCT_1.th12 hHfun.2 hFfun.2 hcFH] at heqi
    exact (FUNCT_1.def4 (FUNCT_1.apply F i)).mp ((MSUALG_3.th1 hF.1).mp h11 i hi)
      _ _ ((hFi.2.1 hBi).symm ▸ hgc) ((hFi.2.1 hBi).symm ▸ hhc) heqi
  · intro hcancel
    refine (MSUALG_3.th1 hF.1).mpr fun i hi => (FUNCT_1.def4 (FUNCT_1.apply F i)).mpr fun x1 x2 hx1 hx2 hfx => ?_
    have hFi := hF.2 i hi
    have hBi := ms_nonEmpty_at hBms hBne hi
    have hx1A : x1 ∈ FUNCT_1.apply A i := hFi.2.1 hBi ▸ hx1
    have hx2A : x2 ∈ FUNCT_1.apply A i := hFi.2.1 hBi ▸ hx2
    let one : TarskiSet.{u} := TARSKI.singleton ∅
    let C := MSAFREE.mkFunc I (fun _ => one)
    have hCms : PBOOLE.isManySortedSet I C := mkFunc_ms I _
    let defA : TarskiSet.{u} → TarskiSet.{u} := fun j =>
      if hj : j ∈ I then Classical.choose (exists_mem_of_ne_empty (ms_nonEmpty_at hAms hAne hj)) else ∅
    have hdefA : ∀ j, j ∈ I → defA j ∈ FUNCT_1.apply A j := fun j hj => by
      dsimp only [defA]; rw [dite_eq_left hj]
      exact Classical.choose_spec (exists_mem_of_ne_empty (ms_nonEmpty_at hAms hAne hj))
    let G := MSAFREE.mkFunc I (fun j => MSAFREE.mkFunc one (fun _ => if j = i then x1 else defA j))
    let H := MSAFREE.mkFunc I (fun j => MSAFREE.mkFunc one (fun _ => if j = i then x2 else defA j))
    have hG_msf : PBOOLE.isManySortedFunctionOf I C A G := by
      refine ⟨mkFunc_ms I _, fun j hj => ?_⟩
      rw [mkFunc_app hj, mkFunc_app hj]
      exact mkFunc_funOf fun _ _ => by
        split
        · rename_i hji; exact hji ▸ hx1A
        · exact hdefA j hj
    have hH_msf : PBOOLE.isManySortedFunctionOf I C A H := by
      refine ⟨mkFunc_ms I _, fun j hj => ?_⟩
      rw [mkFunc_app hj, mkFunc_app hj]
      exact mkFunc_funOf fun _ _ => by
        split
        · rename_i hji; exact hji ▸ hx2A
        · exact hdefA j hj
    have hFG_FH : PBOOLE.msComp F G = PBOOLE.msComp F H := by
      refine ms_eq (lm1 hG_msf hF) (lm1 hH_msf hF) fun j hj => ?_
      rw [msComp_app hG_msf.1 hF.1 hj, msComp_app hH_msf.1 hF.1 hj]
      have hFj := hF.2 j hj
      have hGj := hG_msf.2 j hj
      have hHj := hH_msf.2 j hj
      have hFfun := FUNCT_2.functionOf_isFunction hFj
      have hGfun := FUNCT_2.functionOf_isFunction hGj
      have hHfun := FUNCT_2.functionOf_isFunction hHj
      have hAj := ms_nonEmpty_at hAms hAne hj
      have hBj := ms_nonEmpty_at hBms hBne hj
      have hdomG : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply G j) (FUNCT_1.apply F j)) = one := by
        apply eq_of_mem; intro z; rw [FUNCT_1.th11 hGfun.2, hGj.2.1 hAj, mkFunc_app hj, hFj.2.1 hBj]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 hGj hAj (by rw [mkFunc_app hj]; exact hz)⟩⟩
      have hdomH : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply H j) (FUNCT_1.apply F j)) = one := by
        apply eq_of_mem; intro z; rw [FUNCT_1.th11 hHfun.2, hHj.2.1 hAj, mkFunc_app hj, hFj.2.1 hBj]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 hHj hAj (by rw [mkFunc_app hj]; exact hz)⟩⟩
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hGfun hFfun) (FUNCT_1.comp_isFunction hHfun hFfun)
        (hdomG.trans hdomH.symm) fun z hz => ?_
      have hz1 : z ∈ one := hdomG ▸ hz
      have hzH : z ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply H j) (FUNCT_1.apply F j)) := hdomH.symm ▸ hz1
      rw [FUNCT_1.th12 hGfun.2 hFfun.2 hz, FUNCT_1.th12 hHfun.2 hFfun.2 hzH,
          mkFunc_app hj, mkFunc_app hj, mkFunc_app hz1, mkFunc_app hz1]
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji, hji]; exact hfx
      · rw [ite_eq_right hji, ite_eq_right hji]
    have hGH := hcancel C G H hCms hG_msf hH_msf hFG_FH
    have h01 : (∅ : TarskiSet.{u}) ∈ one := (TARSKI.def1 ∅ ∅).mpr rfl
    have heq := congrArg (fun M => FUNCT_1.apply (FUNCT_1.apply M i) ∅) hGH
    rw [mkFunc_app hi, mkFunc_app hi, mkFunc_app h01, mkFunc_app h01, ite_eq_left rfl, ite_eq_left rfl] at heq
    exact heq

/-! ## Section 5: Extensions of Mappings on Generator Set (`Th14`–`Th19`) -/

/-- Cluster registration (`EXTENS_1`): every non-empty MSAlgebra has a non-empty GeneratorSet. -/
theorem exists_nonEmpty_GeneratorSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) :
    ∃ G, MSAFREE.isGeneratorSet hSne U1 G ∧ MSAFREE.isNonEmptyMS G :=
  ⟨U1.Sorts, MSAFREE2.th6 hSne U1, hU1ne⟩

/-- `EXTENS_1:17` (`Th17`) — if `A ⊆ B` are MSSubsets of `U1`, then `GenMSAlg A` is an
    MSSubAlgebra of `GenMSAlg B`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) {A B : TarskiSet.{u}}
    (hA : MSUALG_2.isMSSubset U1 A) (hB : MSUALG_2.isMSSubset U1 B)
    (hAB : PBOOLE.isManySortedSubset S.carrier B A) :
    MSUALG_2.isMSSubAlgebra (MSUALG_2.GenMSAlg U1 B hSne hB) (MSUALG_2.GenMSAlg U1 A hSne hA) :=
  MSUALG_2.GenMSAlg_least hSne hA (MSUALG_2.GenMSAlg_isMSSubAlgebra U1 B hSne hB)
    fun s hs x hx => (MSUALG_2.GenMSAlg_Sorts U1 B hSne hB ▸ (MSUALG_2.th20 hSne hB).2) s hs x (hAB.2 s hs x hx)

/-- `EXTENS_1:18` (`Th18`) — if `U2` is an MSSubAlgebra of `U1` and `B1 = B2` as MSSubsets
    of `U1` and `U2`, then `GenMSAlg B1 = GenMSAlg B2`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S} (hSub : MSUALG_2.isMSSubAlgebra U1 U2)
    {B1 B2 : TarskiSet.{u}}
    (hB1 : MSUALG_2.isMSSubset U1 B1) (hB2 : MSUALG_2.isMSSubset U2 B2)
    (heq : B1 = B2) :
    MSUALG_2.GenMSAlg U1 B1 hSne hB1 = MSUALG_2.GenMSAlg U2 B2 hSne hB2 := by
  let G := MSUALG_2.GenMSAlg U2 B2 hSne hB2
  let H := MSUALG_2.GenMSAlg U1 B1 hSne hB1
  have hGU2 : MSUALG_2.isMSSubAlgebra U2 G := MSUALG_2.GenMSAlg_isMSSubAlgebra U2 B2 hSne hB2
  have hGU1 : MSUALG_2.isMSSubAlgebra U1 G := MSUALG_2.th6 hGU2 hSub
  have hB1G : PBOOLE.msSub S.carrier B1 G.Sorts := by
    rw [heq]; exact MSUALG_2.GenMSAlg_Sorts U2 B2 hSne hB2 ▸ (MSUALG_2.th20 hSne hB2).2
  have hHG : MSUALG_2.isMSSubAlgebra G H := MSUALG_2.GenMSAlg_least hSne hB1 hGU1 hB1G
  have hHU2 : MSUALG_2.isMSSubAlgebra U2 H := MSUALG_2.th6 hHG hGU2
  have hB2H : PBOOLE.msSub S.carrier B2 H.Sorts := by
    rw [← heq]; exact MSUALG_2.GenMSAlg_Sorts U1 B1 hSne hB1 ▸ (MSUALG_2.th20 hSne hB1).2
  have hGH : MSUALG_2.isMSSubAlgebra H G := MSUALG_2.GenMSAlg_least hSne hB2 hHU2 hB2H
  exact MSUALG_2.th7 hHG hGH

/-- `EXTENS_1:19` (`Th19`) — two homomorphisms `h1, h2 : U1 → U2` that agree on a
    GeneratorSet `Gen` of `U1` are equal. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {Gen h1 h2 : TarskiSet.{u}}
    (hGen : MSAFREE.isGeneratorSet hSne U1 Gen)
    (hh1 : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts h1)
    (hh2 : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts h2)
    (hhom1 : MSUALG_3.isHomomorphism U1 U2 h1)
    (hhom2 : MSUALG_3.isHomomorphism U1 U2 h2)
    (hagree : MSAFREE.msRestrict S.carrier h1 Gen = MSAFREE.msRestrict S.carrier h2 Gen) :
    h1 = h2 := by
  let A := MSAFREE.mkFunc S.carrier (fun s =>
    AXIOMS.sep (FUNCT_1.apply U1.Sorts s)
      (fun e => FUNCT_1.apply (FUNCT_1.apply h1 s) e = FUNCT_1.apply (FUNCT_1.apply h2 s) e))
  have hAms : PBOOLE.isManySortedSet S.carrier A := mkFunc_ms S.carrier _
  have hA_sub : MSUALG_2.isMSSubset U1 A := by
    refine ⟨hAms, fun s hs e he => ?_⟩
    rw [mkFunc_app hs] at he
    exact ((AXIOMS.sep_iff _ _ _).mp he).1
  have hA_closed : MSUALG_2.isOpersClosed U1 A := by
    intro o ho y hy
    have hr := MSUALG_1.theResultSortOf_mem hSne ho
    have hDen := MSUALG_1.Den_isFunctionOf (A := U1) ho
    have hDenFn := FUNCT_2.functionOf_isFunction hDen
    have hResFn := FUNCT_1.restrict_isFunction hDenFn
      (X := FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o)
    rcases (FUNCT_1.def3 hResFn.2).mp hy with ⟨x, hxdom, rfl⟩
    have hx_inter := RELAT_1.th61 ▸ hxdom
    have hx_den : x ∈ RELAT_1.dom (MSUALG_1.Den o U1) := (XBOOLE_0.def4 _ _ _).mp hx_inter |>.1
    have hx_Aargs : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o :=
      (XBOOLE_0.def4 _ _ _).mp hx_inter |>.2
    have hval : FUNCT_1.apply (RELAT_1.restrict (MSUALG_1.Den o U1)
        (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o)) x =
        FUNCT_1.apply (MSUALG_1.Den o U1) x := FUNCT_1.th47 hDenFn.2 hxdom
    rw [hval]
    have hResU1_ne : MSUALG_1.Result o U1 ≠ (∅ : TarskiSet.{u}) :=
      MSUALG_1.Result_nonEmpty hSne hU1ne ho
    have hxArgs : x ∈ MSUALG_1.Args o U1 := hDen.2.1 hResU1_ne ▸ hx_den
    have hyRes : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hm := FUNCT_2.th5 hDen hResU1_ne hxArgs
      rwa [MSUALG_1.Result_eq hSne ho] at hm
    have hxProd : x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) A) := by
      unfold MSUALG_1.theArityOf; rw [← MSAFREE.th1 S.arity_fn ho rfl]; exact hx_Aargs
    have har : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
    have hArgsNe : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty x (h0 ▸ hxArgs)
    have hArgs2Ne : MSUALG_1.Args o U2 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hU2ne ho
    have hhx_eq : MSUALG_3.hashApp (S := S) o h1 x = MSUALG_3.hashApp (S := S) o h2 x := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hh1 hxArgs hArgsNe hArgs2Ne,
          MSUALG_3.hashApp_eq_msApp hSne ho hh2 hxArgs hArgsNe hArgs2Ne]
      refine FUNCT_1.th2 (MSUALG_3.msApp_isFunction (S := S) o h1 x) (MSUALG_3.msApp_isFunction (S := S) o h2 x)
        ((MSUALG_3.msApp_dom (S := S) o h1 x).trans (MSUALG_3.msApp_dom (S := S) o h2 x).symm) fun n hn => ?_
      have hn_ar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := MSUALG_3.msApp_dom (S := S) o h1 x ▸ hn
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨n, hn_ar, rfl⟩)
      have hn_domA : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A) := by
        rw [FUNCT_1.th11 har.1.1.2, hAms.2]; exact ⟨hn_ar, hsn⟩
      have hxn_A : FUNCT_1.apply x n ∈ FUNCT_1.apply A (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
        have h9 := ((CARD_3.th9 (FUNCT_1.comp_isFunction har.1.1 hAms.1) (MSUALG_3.th6 hSne ho hxArgs).1).mp hxProd).2 n hn_domA
        rwa [FUNCT_1.th12 har.1.1.2 hAms.1.2 hn_domA] at h9
      rw [mkFunc_app hsn] at hxn_A
      have heq_n := ((AXIOMS.sep_iff _ _ _).mp hxn_A).2
      rw [MSUALG_3.def6 hn_ar, MSUALG_3.def6 hn_ar, heq_n]
    have hArgsNe : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty x (h0 ▸ hxArgs)
    have hy_eq : FUNCT_1.apply (FUNCT_1.apply h1 (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o U1) x) =
        FUNCT_1.apply (FUNCT_1.apply h2 (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o U1) x) := by
      rw [hhom1 o ho hArgsNe x hxArgs, hhom2 o ho hArgsNe x hxArgs, hhx_eq]
    have hyA : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply A (MSUALG_1.theResultSortOf S o) := by
      rw [mkFunc_app hr]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hyRes, hy_eq⟩
    have ho_dom : o ∈ RELAT_1.dom (RELAT_1.comp S.ResultSort A) := by
      rw [FUNCT_1.th11 S.resultSort_fn.1.1.2, S.resultSort_fn.2.1 hSne, hAms.2]
      exact ⟨ho, hr⟩
    rw [FUNCT_1.th12 S.resultSort_fn.1.1.2 hAms.1.2 ho_dom]
    exact hyA
  have hGenA : PBOOLE.msSub S.carrier Gen A := by
    intro s hs e he
    have heU1 : e ∈ FUNCT_1.apply U1.Sorts s := hGen.1.2 s hs e he
    have hU2s := ms_nonEmpty_at U2.sorts_ms hU2ne hs
    have he_dom1 : e ∈ RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply h1 s) (FUNCT_1.apply Gen s)) := by
      rw [RELAT_1.th61, (hh1.2 s hs).2.1 hU2s]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨heU1, he⟩
    have he_dom2 : e ∈ RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply h2 s) (FUNCT_1.apply Gen s)) := by
      rw [RELAT_1.th61, (hh2.2 s hs).2.1 hU2s]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨heU1, he⟩
    have heq_e : FUNCT_1.apply (FUNCT_1.apply h1 s) e = FUNCT_1.apply (FUNCT_1.apply h2 s) e := by
      rw [← FUNCT_1.th47 (FUNCT_2.functionOf_isFunction (hh1.2 s hs)).2 he_dom1,
          ← FUNCT_1.th47 (FUNCT_2.functionOf_isFunction (hh2.2 s hs)).2 he_dom2,
          ← MSAFREE.msRestrict_apply hs, ← MSAFREE.msRestrict_apply hs, hagree]
    rw [mkFunc_app hs]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨heU1, heq_e⟩
  let UA : MSUALG_1.MSAlgebra S := ⟨⟨A, hA_sub.1⟩, MSUALG_2.Opers U1 A, MSUALG_2.Opers_isManySortedFunctionOf hA_sub hA_closed⟩
  have hUA_sub : MSUALG_2.isMSSubAlgebra U1 UA := ⟨hA_sub, hA_closed, rfl⟩
  have hGen_UA : MSUALG_2.isMSSubAlgebra UA (MSUALG_2.GenMSAlg U1 Gen hSne hGen.1) :=
    MSUALG_2.GenMSAlg_least hSne hGen.1 hUA_sub hGenA
  have hU1_sub_A : PBOOLE.msSub S.carrier U1.Sorts A := by
    have hs := hGen_UA.1.2
    rw [hGen.2] at hs
    exact hs
  refine ms_eq hh1.1 hh2.1 fun s hs => ?_
  have h1s := hh1.2 s hs
  have h2s := hh2.2 s hs
  have hU2s := ms_nonEmpty_at U2.sorts_ms hU2ne hs
  refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction h1s) (FUNCT_2.functionOf_isFunction h2s)
    ((h1s.2.1 hU2s).trans (h2s.2.1 hU2s).symm) fun e he => ?_
  have heU1 : e ∈ FUNCT_1.apply U1.Sorts s := h1s.2.1 hU2s ▸ he
  have heA : e ∈ FUNCT_1.apply A s := hU1_sub_A s hs e heU1
  rw [mkFunc_app hs] at heA
  exact ((AXIOMS.sep_iff _ _ _).mp heA).2

/-- `EXTENS_1:14` (`Th14`) — two homomorphisms `h1, h2 : FreeMSA X → U1` that agree on
    `FreeGen X` are equal. -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    {U1 : MSUALG_1.MSAlgebra S} (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    {h1 h2 : TarskiSet.{u}}
    (hh1 : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts U1.Sorts h1)
    (hh2 : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts U1.Sorts h2)
    (hhom1 : MSUALG_3.isHomomorphism (MSAFREE.FreeMSA hSne hvoid hXms hXne) U1 h1)
    (hhom2 : MSUALG_3.isHomomorphism (MSAFREE.FreeMSA hSne hvoid hXms hXne) U1 h2)
    (hagree : MSAFREE.msRestrict S.carrier h1 (MSAFREE.FreeGen S X) =
              MSAFREE.msRestrict S.carrier h2 (MSAFREE.FreeGen S X)) :
    h1 = h2 :=
  th19 hSne (MSAFREE.FreeMSA_isNonEmpty hSne hvoid hXms hXne) hU1ne
    (MSAFREE.FreeGen_isGeneratorSet hSne hvoid hXms hXne) hh1 hh2 hhom1 hhom2 hagree

/-- `EXTENS_1:15` (`Th15`) — an epimorphism `F : U1 → U2` is right-cancellable. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}}
    {U1 U2 U3 : MSUALG_1.MSAlgebra S}
    (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3ne : MSUALG_1.isNonEmpty U3.toManySorted)
    {F h1 h2 : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hEpi : MSUALG_3.isEpimorphism U1 U2 F)
    (hh1 : PBOOLE.isManySortedFunctionOf S.carrier U2.Sorts U3.Sorts h1)
    (hh2 : PBOOLE.isManySortedFunctionOf S.carrier U2.Sorts U3.Sorts h2)
    (heq : PBOOLE.msComp h1 F = PBOOLE.msComp h2 F) :
    h1 = h2 :=
  (th12 U2.sorts_ms hU2ne hF).mp hEpi.2 U3.Sorts h1 h2 U3.sorts_ms hU3ne hh1 hh2 heq

/-- `EXTENS_1:16` (`Th16`) — a homomorphism `F : U2 → U3` is a monomorphism iff it is
    left-cancellable among homomorphisms from non-empty MSAlgebras `U1`. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {U2 U3 : MSUALG_1.MSAlgebra S}
    (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU3ne : MSUALG_1.isNonEmpty U3.toManySorted)
    {F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf S.carrier U2.Sorts U3.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism U2 U3 F) :
    MSUALG_3.isMonomorphism U2 U3 F ↔
      ∀ (U1 : MSUALG_1.MSAlgebra S) (h1 h2 : TarskiSet.{u}),
        MSUALG_1.isNonEmpty U1.toManySorted →
        PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts h1 →
        PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts h2 →
        MSUALG_3.isHomomorphism U1 U2 h1 →
        MSUALG_3.isHomomorphism U1 U2 h2 →
        PBOOLE.msComp F h1 = PBOOLE.msComp F h2 → h1 = h2 := by
  constructor
  · intro hMono U1 h1 h2 _hU1ne hh1 hh2 _ _ heq
    exact (th13 U2.sorts_ms hU2ne U3.sorts_ms hU3ne hF).mp hMono.2 U1.Sorts h1 h2 U1.sorts_ms hh1 hh2 heq
  · intro hcancel
    refine ⟨hFhom, (MSUALG_3.th1 hF.1).mpr fun s hs => (FUNCT_1.def4 (FUNCT_1.apply F s)).mpr fun x1 x2 hx1 hx2 hfx => ?_⟩
    have hFs := hF.2 s hs
    have hU3s := ms_nonEmpty_at U3.sorts_ms hU3ne hs
    have hx1_U2 : x1 ∈ FUNCT_1.apply U2.Sorts s := hFs.2.1 hU3s ▸ hx1
    have hx2_U2 : x2 ∈ FUNCT_1.apply U2.Sorts s := hFs.2.1 hU3s ▸ hx2
    let one : TarskiSet.{u} := TARSKI.singleton ∅
    let X := MSAFREE.mkFunc S.carrier (fun _ => one)
    have hXms : PBOOLE.isManySortedSet S.carrier X := mkFunc_ms S.carrier _
    have hXne : MSAFREE.isNonEmptyMS X := by
      intro h0
      rcases (FUNCT_1.def3 hXms.1.2).mp h0 with ⟨j, hj, hj0⟩
      rw [mkFunc_app (hXms.2 ▸ hj)] at hj0
      have h0m : (∅ : TarskiSet.{u}) ∈ one := (TARSKI.def1 ∅ ∅).mpr rfl; exact not_mem_empty ∅ (hj0.symm ▸ h0m)
    let U1 := MSAFREE.FreeMSA hSne hvoid hXms hXne
    have hU1ne : MSUALG_1.isNonEmpty U1.toManySorted := MSAFREE.FreeMSA_isNonEmpty hSne hvoid hXms hXne
    let defU2 : TarskiSet.{u} → TarskiSet.{u} := fun j =>
      if hj : j ∈ S.carrier then Classical.choose (exists_mem_of_ne_empty (ms_nonEmpty_at U2.sorts_ms hU2ne hj)) else ∅
    have hdefU2 : ∀ j, j ∈ S.carrier → defU2 j ∈ FUNCT_1.apply U2.Sorts j := fun j hj => by
      dsimp only [defU2]; rw [dite_eq_left hj]
      exact Classical.choose_spec (exists_mem_of_ne_empty (ms_nonEmpty_at U2.sorts_ms hU2ne hj))
    let g1 := MSAFREE.mkFunc S.carrier (fun j => MSAFREE.mkFunc (MSAFREE.FreeGenAt S X j) (fun _ => if j = s then x1 else defU2 j))
    let g2 := MSAFREE.mkFunc S.carrier (fun j => MSAFREE.mkFunc (MSAFREE.FreeGenAt S X j) (fun _ => if j = s then x2 else defU2 j))
    have hg1_msf : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeGen S X) U2.Sorts g1 := by
      refine ⟨mkFunc_ms S.carrier _, fun j hj => ?_⟩
      rw [mkFunc_app hj, MSAFREE.FreeGen_apply hj]
      exact mkFunc_funOf fun _ _ => by
        split
        · rename_i hjs; exact hjs ▸ hx1_U2
        · exact hdefU2 j hj
    have hg2_msf : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeGen S X) U2.Sorts g2 := by
      refine ⟨mkFunc_ms S.carrier _, fun j hj => ?_⟩
      rw [mkFunc_app hj, MSAFREE.FreeGen_apply hj]
      exact mkFunc_funOf fun _ _ => by
        split
        · rename_i hjs; exact hjs ▸ hx2_U2
        · exact hdefU2 j hj
    obtain ⟨h1, hh1_msf, hh1_hom, hh1_restr⟩ := MSAFREE.th16 hSne hvoid hXms hXne U2 hU2ne g1 hg1_msf
    obtain ⟨h2, hh2_msf, hh2_hom, hh2_restr⟩ := MSAFREE.th16 hSne hvoid hXms hXne U2 hU2ne g2 hg2_msf
    have hFG_sub := (MSAFREE.FreeGen_isGeneratorSet hSne hvoid hXms hXne).1
    have hFh1_msf := msComp_isManySortedFunctionOf U2.sorts_ms hU2ne U3.sorts_ms hU3ne hh1_msf hF
    have hFh2_msf := msComp_isManySortedFunctionOf U2.sorts_ms hU2ne U3.sorts_ms hU3ne hh2_msf hF
    have hFh1_hom : MSUALG_3.isHomomorphism U1 U3 (PBOOLE.msComp F h1) :=
      MSUALG_3.th10 hSne hh1_msf hF hh1_hom hFhom hU1ne hU2ne hU3ne
    have hFh2_hom : MSUALG_3.isHomomorphism U1 U3 (PBOOLE.msComp F h2) :=
      MSUALG_3.th10 hSne hh2_msf hF hh2_hom hFhom hU1ne hU2ne hU3ne
    have hFg1_Fg2 : PBOOLE.msComp F g1 = PBOOLE.msComp F g2 := by
      refine ms_eq (lm1 hg1_msf hF) (lm1 hg2_msf hF) fun j hj => ?_
      rw [msComp_app hg1_msf.1 hF.1 hj, msComp_app hg2_msf.1 hF.1 hj]
      have hFj := hF.2 j hj
      have h1j := hg1_msf.2 j hj
      have h2j := hg2_msf.2 j hj
      have hFfun := FUNCT_2.functionOf_isFunction hFj
      have h1fun := FUNCT_2.functionOf_isFunction h1j
      have h2fun := FUNCT_2.functionOf_isFunction h2j
      have hU2j := ms_nonEmpty_at U2.sorts_ms hU2ne hj
      have hU3j := ms_nonEmpty_at U3.sorts_ms hU3ne hj
      have hdom1 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply g1 j) (FUNCT_1.apply F j)) = MSAFREE.FreeGenAt S X j := by
        apply eq_of_mem; intro z; rw [FUNCT_1.th11 h1fun.2, h1j.2.1 hU2j, MSAFREE.FreeGen_apply hj, hFj.2.1 hU3j]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 h1j hU2j (MSAFREE.FreeGen_apply hj ▸ hz)⟩⟩
      have hdom2 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply g2 j) (FUNCT_1.apply F j)) = MSAFREE.FreeGenAt S X j := by
        apply eq_of_mem; intro z; rw [FUNCT_1.th11 h2fun.2, h2j.2.1 hU2j, MSAFREE.FreeGen_apply hj, hFj.2.1 hU3j]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 h2j hU2j (MSAFREE.FreeGen_apply hj ▸ hz)⟩⟩
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction h1fun hFfun) (FUNCT_1.comp_isFunction h2fun hFfun)
        (hdom1.trans hdom2.symm) fun z hz => ?_
      have hzFG : z ∈ MSAFREE.FreeGenAt S X j := hdom1 ▸ hz
      have hz2 : z ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply g2 j) (FUNCT_1.apply F j)) := hdom2.symm ▸ hzFG
      rw [FUNCT_1.th12 h1fun.2 hFfun.2 hz, FUNCT_1.th12 h2fun.2 hFfun.2 hz2,
          mkFunc_app hj, mkFunc_app hj, mkFunc_app hzFG, mkFunc_app hzFG]
      by_cases hjs : j = s
      · rw [ite_eq_left hjs, ite_eq_left hjs, hjs]; exact hfx
      · rw [ite_eq_right hjs, ite_eq_right hjs]
    have hFh_eq : PBOOLE.msComp F h1 = PBOOLE.msComp F h2 := by
      refine th14 hSne hvoid hXms hXne hU3ne hFh1_msf hFh2_msf hFh1_hom hFh2_hom ?_
      rw [th4 hh1_msf hF hFG_sub, th4 hh2_msf hF hFG_sub, hh1_restr, hh2_restr, hFg1_Fg2]
    have hh_eq := hcancel U1 h1 h2 hU1ne hh1_msf hh2_msf hh1_hom hh2_hom hFh_eq
    have hg_eq : g1 = g2 := by rw [← hh1_restr, ← hh2_restr, hh_eq]
    have hgen_mem : TREES_4.rootTree (TARSKI.pair ∅ s) ∈ MSAFREE.FreeGenAt S X s :=
      (MSAFREE.FreeGenAt_mem hvoid hXms hs).mpr ⟨∅, by rw [mkFunc_app hs]; exact (TARSKI.def1 ∅ ∅).mpr rfl, rfl⟩
    have heq := congrArg (fun M => FUNCT_1.apply (FUNCT_1.apply M s) (TREES_4.rootTree (TARSKI.pair ∅ s))) hg_eq
    rw [mkFunc_app hs, mkFunc_app hs, mkFunc_app hgen_mem, mkFunc_app hgen_mem, ite_eq_left rfl, ite_eq_left rfl] at heq
    exact heq

end EXTENS_1
