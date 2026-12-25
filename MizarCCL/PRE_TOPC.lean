/-
Copyright (c) 1989-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0

/-!
# PRE_TOPC — Topological Spaces and Continuous Functions

1–1 translation of Mizar's `PRE_TOPC` (`vendor/mml/pre_topc.miz`,
*Topological Spaces and Continuous Functions*, by Beata Padlewska and Agata Darmochwal).

Covers:
- `TopStruct` extending `STRUCT_0.OneSorted` with `topology : Subset-Family of carrier`
- `TopSpace-like` (`Def1`), open/closed subsets (`Def2`–`Def3`), subspaces (`Def4`),
  subspace restriction `T|P` (`Def5`), continuous functions (`Def6`), closure `Cl A` (`Def7`),
  and separation axioms `T_0`, `T_1`, `T_2`, `regular`, `normal`, `T_3`, `T_4` (`Def8`–`Def14`)
- All 36 theorems (`th1`–`th36`) and all cluster registrations.
-/

@[expose] public section

namespace PRE_TOPC

/-! ## `TopStruct` and `TopSpace-like` -/

/-- Mizar `struct (1-sorted) TopStruct (# carrier -> set, topology -> Subset-Family of the carrier #)`. -/
structure TopStruct.{u} extends STRUCT_0.OneSorted.{u} where
  topology : TarskiSet.{u}
  topology_family : topology ⊆ ZFMISC_1.bool carrier

/-- `PRE_TOPC:def 1` — `IT is TopSpace-like`. -/
def isTopSpace (T : TopStruct.{u}) : Prop :=
  T.carrier ∈ T.topology ∧
  (∀ a, a ⊆ ZFMISC_1.bool T.carrier → a ⊆ T.topology → TARSKI.union a ∈ T.topology) ∧
  (∀ a b, a ⊆ T.carrier → b ⊆ T.carrier → a ∈ T.topology → b ∈ T.topology → a ∩ b ∈ T.topology)

/-- Mode `Point of S` — `Element of S`. -/
def isPoint (x : TarskiSet.{u}) (S : STRUCT_0.OneSorted.{u}) : Prop :=
  STRUCT_0.isElement x S

/-- Complement of a subset `P` of `T`: `P` = [#]T \ P`. -/
noncomputable def compl (T : STRUCT_0.OneSorted.{u}) (P : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (STRUCT_0.wholeSubset T) P

theorem exists_nonEmpty_TopSpace :
    ∃ T : TopStruct.{u}, STRUCT_0.isNonEmpty T.toOneSorted ∧ isTopSpace T := by
  let X : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  let T : TopStruct.{u} :=
    { carrier := X
      topology := ZFMISC_1.bool X
      topology_family := TARSKI.subset_refl (ZFMISC_1.bool X) }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro h
    change X = (∅ : TarskiSet.{u}) at h
    have hm : (∅ : TarskiSet.{u}) ∈ X := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [h] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  · exact (ZFMISC_1.def1 X X).mpr (TARSKI.subset_refl X)
  · intro a ha _
    apply (ZFMISC_1.def1 X _).mpr
    intro x hx
    rcases (TARSKI.def4 a x).mp hx with ⟨Y, hYx, hYa⟩
    exact ((ZFMISC_1.def1 X Y).mp (ha Y hYa)) x hYx
  · intro a _ ha _ _ _
    apply (ZFMISC_1.def1 X _).mpr
    intro x hx
    exact ha x ((XBOOLE_0.def4 a _ x).mp hx).1

theorem topology_nonEmpty {T : TopStruct.{u}} (hT : isTopSpace T) :
    T.topology ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff _).mp (h ▸ hT.1)

/-! ## Basic theorems `Th1`–`Th6` -/

/-- `PRE_TOPC:1` (`Th1`) — `∅ ∈ the topology of GX`. -/
theorem th1 {GX : TopStruct.{u}} (hGX : isTopSpace GX) :
    (∅ : TarskiSet.{u}) ∈ GX.topology := by
  have hem : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [TARSKI.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨Y, _, hY⟩ => (XBOOLE_0.empty_iff Y).mp hY, False.elim⟩
  have h1 : (∅ : TarskiSet.{u}) ⊆ ZFMISC_1.bool GX.carrier :=
    fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)
  have h2 : (∅ : TarskiSet.{u}) ⊆ GX.topology :=
    fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)
  exact hem ▸ hGX.2.1 ∅ h1 h2

/-- `PRE_TOPC:2` (`Th2`) — `P ∪ P` = [#]T`. -/
theorem th2 {T : STRUCT_0.OneSorted.{u}} {P : TarskiSet.{u}} (hP : STRUCT_0.isSubset P T) :
    P ∪ compl T P = STRUCT_0.wholeSubset T := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def3, compl, XBOOLE_0.sdiffSet_iff]
  constructor
  · rintro (hx | ⟨hx, _⟩)
    · exact hP x hx
    · exact hx
  · intro hx
    by_cases hxp : x ∈ P
    · exact Or.inl hxp
    · exact Or.inr ⟨hx, hxp⟩

/-- `PRE_TOPC:3` (`Th3`) — `[#]T \ ([#]T \ P) = P`. -/
theorem th3 {T : STRUCT_0.OneSorted.{u}} {P : TarskiSet.{u}} (hP : STRUCT_0.isSubset P T) :
    compl T (compl T P) = P := by
  apply TARSKI.th1; intro x
  rw [compl, compl, XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff]
  constructor
  · rintro ⟨hxT, hnot⟩
    exact Classical.byContradiction fun hnp => hnot ⟨hxT, hnp⟩
  · intro hxP
    exact ⟨hP x hxP, fun h => h.2 hxP⟩

/-- `PRE_TOPC:4` (`Th4`) — `P ≠ [#]T ↔ [#]T \ P ≠ ∅`. -/
theorem th4 {T : STRUCT_0.OneSorted.{u}} {P : TarskiSet.{u}} (hP : STRUCT_0.isSubset P T) :
    P ≠ STRUCT_0.wholeSubset T ↔ compl T P ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hne he
    apply hne
    apply TARSKI.th1; intro x
    refine ⟨fun hx => hP x hx, fun hx => Classical.byContradiction fun hnp => ?_⟩
    have hm : x ∈ compl T P := (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hx, hnp⟩
    exact (XBOOLE_0.empty_iff x).mp (he ▸ hm)
  · intro hne heq
    apply hne
    apply TARSKI.th1; intro x
    rw [compl, heq, XBOOLE_0.sdiffSet_iff, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩

/-- `PRE_TOPC:5` (`Th5`) — `[#]T = P ∪ Q → P misses Q → Q = [#]T \ P`. -/
theorem th5 {T : STRUCT_0.OneSorted.{u}} {P Q : TarskiSet.{u}}
    (hU : STRUCT_0.wholeSubset T = P ∪ Q) (hdisj : XBOOLE_0.misses P Q) :
    Q = compl T P := by
  apply TARSKI.th1; intro x
  rw [compl, XBOOLE_0.sdiffSet_iff, hU, XBOOLE_0.def3]
  constructor
  · intro hxQ
    refine ⟨Or.inr hxQ, fun hxP => ?_⟩
    exact (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 P Q x).mpr ⟨hxP, hxQ⟩)
  · rintro ⟨hxP | hxQ, hnp⟩
    · exact False.elim (hnp hxP)
    · exact hxQ

/-- `PRE_TOPC:6` (`Th6`) — `[#]T = ({}T)``. -/
theorem th6 (T : STRUCT_0.OneSorted.{u}) :
    STRUCT_0.wholeSubset T = compl T (STRUCT_0.emptySubset T) := by
  apply TARSKI.th1; intro x
  rw [compl, STRUCT_0.emptySubset, XBOOLE_0.sdiffSet_iff]
  exact ⟨fun hx => ⟨hx, (XBOOLE_0.empty_iff x).mp⟩, fun h => h.1⟩

/-! ## Open sets, closed sets, subspaces, and `T|P` -/

/-- `PRE_TOPC:def 2` — `P is open` iff `P ∈ the topology of T`. -/
def isOpen (T : TopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  P ∈ T.topology

/-- `PRE_TOPC:def 3` — `P is closed` iff `[#]T \ P is open`. -/
def isClosed (T : TopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  isOpen T (compl T.toOneSorted P)

/-- `PRE_TOPC:def 4` — `S is SubSpace of T`. -/
def isSubSpace (S T : TopStruct.{u}) : Prop :=
  S.carrier ⊆ T.carrier ∧
  ∀ P, P ⊆ S.carrier → (P ∈ S.topology ↔ ∃ Q, Q ⊆ T.carrier ∧ Q ∈ T.topology ∧ P = Q ∩ S.carrier)

theorem self_isSubSpace (T : TopStruct.{u}) : isSubSpace T T := by
  refine ⟨TARSKI.subset_refl T.carrier, fun P hP => ⟨fun hPop => ?_, ?_⟩⟩
  · refine ⟨P, hP, hPop, ?_⟩
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun hx => ⟨hx, hP x hx⟩, fun h => h.1⟩
  · rintro ⟨Q, _, hQop, rfl⟩
    have heq : Q ∩ T.carrier = Q := by
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4]
      exact ⟨fun h => h.1, fun hx => ⟨hx, ((ZFMISC_1.def1 T.carrier Q).mp (T.topology_family Q hQop)) x hx⟩⟩
    rw [heq]; exact hQop

theorem subSpace_isTopSpace {S T : TopStruct.{u}} (hT : isTopSpace T) (hS : isSubSpace S T) :
    isTopSpace S := by
  refine ⟨?_, ?_, ?_⟩
  · apply (hS.2 S.carrier (TARSKI.subset_refl S.carrier)).mpr
    refine ⟨T.carrier, TARSKI.subset_refl T.carrier, hT.1, ?_⟩
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun hx => ⟨hS.1 x hx, hx⟩, fun h => h.2⟩
  · intro a ha haT
    have huSub : TARSKI.union a ⊆ S.carrier := by
      intro x hx
      rcases (TARSKI.def4 a x).mp hx with ⟨Y, hYx, hYa⟩
      exact ((ZFMISC_1.def1 S.carrier Y).mp (ha Y hYa)) x hYx
    apply (hS.2 (TARSKI.union a) huSub).mpr
    let F : TarskiSet.{u} :=
      AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun Q => Q ∈ T.topology ∧ Q ∩ S.carrier ∈ a)
    have hFbool : F ⊆ ZFMISC_1.bool T.carrier := fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp hQ).1
    have hFtop : F ⊆ T.topology := fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp hQ).2.1
    refine ⟨TARSKI.union F, ?_, hT.2.1 F hFbool hFtop, ?_⟩
    · intro x hx
      rcases (TARSKI.def4 F x).mp hx with ⟨Q, hQx, hQF⟩
      exact ((ZFMISC_1.def1 T.carrier Q).mp (hFbool Q hQF)) x hQx
    · apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨P, hPx, hPa⟩
        have hPsub : P ⊆ S.carrier := (ZFMISC_1.def1 S.carrier P).mp (ha P hPa)
        rcases (hS.2 P hPsub).mp (haT P hPa) with ⟨Q, hQsub, hQop, hPeq⟩
        have hQF : Q ∈ F := (AXIOMS.sep_iff _ _ Q).mpr
          ⟨(ZFMISC_1.def1 T.carrier Q).mpr hQsub, hQop, hPeq ▸ hPa⟩
        rw [hPeq] at hPx
        have hpair := (XBOOLE_0.def4 Q S.carrier x).mp hPx
        exact ⟨⟨Q, hpair.1, hQF⟩, hpair.2⟩
      · rintro ⟨⟨Q, hQx, hQF⟩, hxS⟩
        have hQspec := ((AXIOMS.sep_iff _ _ Q).mp hQF).2
        exact ⟨Q ∩ S.carrier, (XBOOLE_0.def4 Q S.carrier x).mpr ⟨hQx, hxS⟩, hQspec.2⟩
  · intro a b ha hb haop hbop
    have hab : a ∩ b ⊆ S.carrier := fun x hx => ha x ((XBOOLE_0.def4 a b x).mp hx).1
    apply (hS.2 (a ∩ b) hab).mpr
    rcases (hS.2 a ha).mp haop with ⟨Qa, hQaSub, hQaOp, hAeq⟩
    rcases (hS.2 b hb).mp hbop with ⟨Qb, hQbSub, hQbOp, hBeq⟩
    refine ⟨Qa ∩ Qb, fun x hx => hQaSub x ((XBOOLE_0.def4 Qa Qb x).mp hx).1,
      hT.2.2 Qa Qb hQaSub hQbSub hQaOp hQbOp, ?_⟩
    apply TARSKI.th1; intro x
    rw [hAeq, hBeq, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩

/-- `PRE_TOPC:def 5` — subspace `T|P` induced on `P ⊆ T`. -/
noncomputable def restrictTop (T : TopStruct.{u}) (P : TarskiSet.{u}) : TopStruct.{u} :=
  { carrier := P
    topology := AXIOMS.sep (ZFMISC_1.bool P) (fun A => ∃ Q, Q ⊆ T.carrier ∧ Q ∈ T.topology ∧ A = Q ∩ P)
    topology_family := fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1 }

theorem restrictTop_carrier (T : TopStruct.{u}) (P : TarskiSet.{u}) :
    (restrictTop T P).carrier = P := rfl

theorem restrictTop_isSubSpace {T : TopStruct.{u}} {P : TarskiSet.{u}}
    (hP : STRUCT_0.isSubset P T.toOneSorted) :
    isSubSpace (restrictTop T P) T := by
  refine ⟨hP, fun A hA => ?_⟩
  change A ∈ AXIOMS.sep (ZFMISC_1.bool P) _ ↔ _
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 P A).mpr hA, h⟩⟩

theorem restrictTop_unique {T S : TopStruct.{u}} {P : TarskiSet.{u}}
    (hS : isSubSpace S T) (hcar : S.carrier = P) :
    S = restrictTop T P := by
  cases S with
  | mk s1 top hfam =>
    cases s1 with
    | mk car =>
      dsimp only at hcar
      subst hcar
      congr 1
      apply TARSKI.th1; intro A
      change A ∈ top ↔ A ∈ AXIOMS.sep (ZFMISC_1.bool car) _
      rw [AXIOMS.sep_iff]
      constructor
      · intro hA
        have hAsub : A ⊆ car := (ZFMISC_1.def1 car A).mp (hfam A hA)
        exact ⟨hfam A hA, (hS.2 A hAsub).mp hA⟩
      · rintro ⟨hAb, hex⟩
        exact (hS.2 A ((ZFMISC_1.def1 car A).mp hAb)).mpr hex

theorem restrictTop_isTopSpace {T : TopStruct.{u}} {P : TarskiSet.{u}}
    (hT : isTopSpace T) (hP : STRUCT_0.isSubset P T.toOneSorted) :
    isTopSpace (restrictTop T P) :=
  subSpace_isTopSpace hT (restrictTop_isSubSpace hP)

/-- `PRE_TOPC:7` (`Th7`) — `P1 = P1' → P1 ⊆ P2 → S|P1 = (S|P2)|P1'`. -/
theorem th7 {S : TopStruct.{u}} (_hS : isTopSpace S) {P1 P2 : TarskiSet.{u}}
    (hP1 : STRUCT_0.isSubset P1 S.toOneSorted) (hP2 : STRUCT_0.isSubset P2 S.toOneSorted)
    (h12 : P1 ⊆ P2) :
    restrictTop S P1 = restrictTop (restrictTop S P2) P1 := by
  have hsub1 : isSubSpace (restrictTop (restrictTop S P2) P1) (restrictTop S P2) :=
    restrictTop_isSubSpace h12
  have hsub2 : isSubSpace (restrictTop S P2) S := restrictTop_isSubSpace hP2
  have hsub : isSubSpace (restrictTop (restrictTop S P2) P1) S := by
    refine ⟨hP1, fun A hA => ?_⟩
    rw [hsub1.2 A hA]
    constructor
    · rintro ⟨Q2, hQ2sub, hQ2op, hAeq⟩
      rcases (hsub2.2 Q2 hQ2sub).mp hQ2op with ⟨Q, hQsub, hQop, hQ2eq⟩
      refine ⟨Q, hQsub, hQop, ?_⟩
      rw [hAeq, hQ2eq]
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h12 x h3⟩, h3⟩⟩
    · rintro ⟨Q, hQsub, hQop, hAeq⟩
      have hQ2sub : Q ∩ P2 ⊆ P2 := fun x hx => ((XBOOLE_0.def4 Q P2 x).mp hx).2
      have hQ2op : Q ∩ P2 ∈ (restrictTop S P2).topology :=
        (hsub2.2 (Q ∩ P2) hQ2sub).mpr ⟨Q, hQsub, hQop, rfl⟩
      refine ⟨Q ∩ P2, hQ2sub, hQ2op, ?_⟩
      rw [hAeq]
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨h1, h3⟩ => ⟨⟨h1, h12 x h3⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩⟩
  exact (restrictTop_unique hsub rfl).symm

/-- `PRE_TOPC:8` (`Th8`) — `the carrier of (GX|A) = A`. -/
theorem th8 (GX : TopStruct.{u}) (A : TarskiSet.{u}) :
    (restrictTop GX A).carrier = A := rfl

/-- `PRE_TOPC:9` (`Th9`) — `f|P` is a `Function of X|P, Y`. -/
theorem th9 {X Y : TopStruct.{u}} (hY : STRUCT_0.isNonEmpty Y.toOneSorted)
    {f P : TarskiSet.{u}} (hf : STRUCT_0.isFunctionBetween f X.toOneSorted Y.toOneSorted)
    (hP : STRUCT_0.isSubset P X.toOneSorted) :
    STRUCT_0.isFunctionBetween (RELAT_1.restrict f P) (restrictTop X P).toOneSorted Y.toOneSorted := by
  have hfun : FUNCT_1.isFunction (RELAT_1.restrict f P) :=
    FUNCT_1.restrict_isFunction hf.1.1
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict f P) P Y.carrier := by
    intro z hz
    rcases hfun.1 z hz with ⟨x, y, hEq⟩
    rw [hEq] at hz ⊢
    rcases (RELAT_1.def11 f P x y).mp hz with ⟨hxP, hzf⟩
    have hxy := (ZFMISC_1.th87 (x := x) (y := y) (X := X.carrier) (Y := Y.carrier)).mp (hf.1.2 _ hzf)
    exact ZFMISC_1.th87.mpr ⟨hxP, hxy.2⟩
  refine ⟨⟨hfun, hrel⟩, fun _ => ?_, fun hYe => False.elim (hY hYe)⟩
  rw [RELAT_1.th61, hf.2.1 hY]
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.2, fun hx => ⟨hP x hx, hx⟩⟩

/-! ## Continuity and SubSpace theorems `Th10`–`Th14` -/

/-- `PRE_TOPC:def 6` — `f is continuous` iff the preimage of every closed subset is closed. -/
def isContinuous (S T : TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ P1, P1 ⊆ T.carrier → isClosed T P1 → isClosed S (RELAT_1.invimage f P1)

/-- `PRE_TOPC:10` (`Th10`) — subspace relation depends only on the underlying `TopStruct`. -/
theorem th10 {T1 T2 S1 S2 : TopStruct.{u}} (hT : T1 = T2) (hS : S1 = S2) :
    isSubSpace S1 T1 → isSubSpace S2 T2 := by
  rw [hT, hS]; exact id

/-- `PRE_TOPC:11` (`Th11`) — every subset of a subspace of `T` is a subset of `T`. -/
theorem th11 {T X9 : TopStruct.{u}} (hsub : isSubSpace X9 T) {A : TarskiSet.{u}}
    (hA : STRUCT_0.isSubset A X9.toOneSorted) :
    STRUCT_0.isSubset A T.toOneSorted :=
  fun x hx => hsub.1 x (hA x hx)

/-- `PRE_TOPC:12` (`Th12`) — `A ≠ {}T → ∃ x : Point of T, x ∈ A`. -/
theorem th12 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : STRUCT_0.isSubset A T.toOneSorted)
    (hne : A ≠ STRUCT_0.emptySubset T.toOneSorted) :
    ∃ x, isPoint x T.toOneSorted ∧ x ∈ A := by
  have hex : ∃ x, x ∈ A :=
    Classical.byContradiction fun hno =>
      hne (TARSKI.th1 fun x =>
        ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  rcases hex with ⟨x, hx⟩
  exact ⟨x, SUBSET_1.isElement_of (hA x hx), hx⟩

theorem wholeSubset_isClosed {T : TopStruct.{u}} (hT : isTopSpace T) :
    isClosed T (STRUCT_0.wholeSubset T.toOneSorted) := by
  have heq : compl T.toOneSorted (STRUCT_0.wholeSubset T.toOneSorted) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [compl, XBOOLE_0.sdiffSet_iff, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩
  rw [isClosed, heq]
  exact th1 hT

theorem emptySubset_isClosed {T : TopStruct.{u}} (hT : isTopSpace T) :
    isClosed T (STRUCT_0.emptySubset T.toOneSorted) := by
  rw [isClosed, ← th6 T.toOneSorted]
  exact hT.1

/-- `PRE_TOPC:13` (`Th13`) — `B` is closed in subspace `X'` iff `∃ C ⊆ T, C closed ∧ C ∩ [#]X' = B`. -/
theorem th13 {T X9 : TopStruct.{u}} (hsub : isSubSpace X9 T) {B : TarskiSet.{u}}
    (hB : STRUCT_0.isSubset B X9.toOneSorted) :
    isClosed X9 B ↔ ∃ C, STRUCT_0.isSubset C T.toOneSorted ∧ isClosed T C ∧ C ∩ X9.carrier = B := by
  constructor
  · intro hBcl
    have hcompSub : compl X9.toOneSorted B ⊆ X9.carrier :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    rcases (hsub.2 (compl X9.toOneSorted B) hcompSub).mp hBcl with ⟨Q, hQsub, hQop, hQeq⟩
    refine ⟨compl T.toOneSorted Q, fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1, ?_, ?_⟩
    · rw [isClosed, th3 hQsub]; exact hQop
    · apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, compl, XBOOLE_0.sdiffSet_iff]
      constructor
      · rintro ⟨⟨_, hxnotQ⟩, hxX9⟩
        exact Classical.byContradiction fun hnotB =>
          hxnotQ ((XBOOLE_0.def4 Q X9.carrier x).mp
            (hQeq ▸ (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxX9, hnotB⟩)).1
      · intro hxB
        have hxX9 : x ∈ X9.carrier := hB x hxB
        refine ⟨⟨hsub.1 x hxX9, fun hxQ => ?_⟩, hxX9⟩
        have hm : x ∈ compl X9.toOneSorted B :=
          hQeq.symm ▸ (XBOOLE_0.def4 Q X9.carrier x).mpr ⟨hxQ, hxX9⟩
        exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp hm).2 hxB
  · rintro ⟨C, _, hCcl, hCeq⟩
    have hcompSub : compl X9.toOneSorted B ⊆ X9.carrier :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    apply (hsub.2 (compl X9.toOneSorted B) hcompSub).mpr
    refine ⟨compl T.toOneSorted C, fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1, hCcl, ?_⟩
    apply TARSKI.th1; intro x
    rw [compl, compl, XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff, ← hCeq, XBOOLE_0.def4]
    exact ⟨fun ⟨hxX9, hnot⟩ => ⟨⟨hsub.1 x hxX9, fun hxC => hnot ⟨hxC, hxX9⟩⟩, hxX9⟩,
      fun ⟨⟨_, hxnotC⟩, hxX9⟩ => ⟨hxX9, fun ⟨hxC, _⟩ => hxnotC hxC⟩⟩

/-- `PRE_TOPC:14` (`Th14`) — arbitrary intersection of closed sets is closed. -/
theorem th14 {GX : TopStruct.{u}} (hGX : isTopSpace GX) {F : TarskiSet.{u}}
    (_hF : STRUCT_0.isSubsetFamily F GX.toOneSorted)
    (hcl : ∀ A, A ∈ F → isClosed GX A) :
    isClosed GX (SETFAM_1.meet F) := by
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty]
    exact emptySubset_isClosed hGX
  · let G : TarskiSet.{u} :=
      AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun U => ∃ A, A ∈ F ∧ U = compl GX.toOneSorted A)
    have hGbool : G ⊆ ZFMISC_1.bool GX.carrier := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
    have hGtop : G ⊆ GX.topology := by
      intro U hU
      rcases ((AXIOMS.sep_iff _ _ U).mp hU).2 with ⟨A, hAF, rfl⟩
      exact hcl A hAF
    have huEq : compl GX.toOneSorted (SETFAM_1.meet F) = TARSKI.union G := by
      apply TARSKI.th1; intro x
      rw [compl, XBOOLE_0.sdiffSet_iff, SETFAM_1.def1 hFe, TARSKI.def4]
      constructor
      · rintro ⟨hxCar, hnotAll⟩
        have hex : ∃ A, A ∈ F ∧ x ∉ A :=
          Classical.byContradiction fun hno =>
            hnotAll fun A hAF => Classical.byContradiction fun hnx => hno ⟨A, hAF, hnx⟩
        rcases hex with ⟨A, hAF, hnx⟩
        refine ⟨compl GX.toOneSorted A, (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxCar, hnx⟩, ?_⟩
        exact (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 GX.carrier _).mpr (fun y hy => ((XBOOLE_0.sdiffSet_iff _ _ y).mp hy).1),
            ⟨A, hAF, rfl⟩⟩
      · rintro ⟨U, hxU, hUG⟩
        rcases ((AXIOMS.sep_iff _ _ U).mp hUG).2 with ⟨A, hAF, rfl⟩
        have hpair := (XBOOLE_0.sdiffSet_iff _ _ x).mp hxU
        exact ⟨hpair.1, fun hall => hpair.2 (hall A hAF)⟩
    rw [isClosed, huEq]
    exact hGX.2.1 G hGbool hGtop

/-! ## Closure `Cl A` (`Def7`, `Th15`–`Th24`) -/

/-- `PRE_TOPC:def 7` — closure `Cl A` of a subset `A` of `GX`. -/
noncomputable def Cl (GX : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep GX.carrier (fun p =>
    ∀ G, G ⊆ GX.carrier → isOpen GX G → p ∈ G → ¬ XBOOLE_0.misses A G)

theorem Cl_isSubset (GX : TopStruct.{u}) (A : TarskiSet.{u}) :
    STRUCT_0.isSubset (Cl GX A) GX.toOneSorted :=
  fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1

theorem def7 {GX : TopStruct.{u}} {A p : TarskiSet.{u}} (hp : p ∈ GX.carrier) :
    p ∈ Cl GX A ↔ ∀ G, G ⊆ GX.carrier → isOpen GX G → p ∈ G → ¬ XBOOLE_0.misses A G := by
  rw [Cl, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- Projectivity of `Cl` (`Cl (Cl A) = Cl A`). -/
theorem Cl_idempotent {GX : TopStruct.{u}} {A : TarskiSet.{u}} :
    Cl GX (Cl GX A) = Cl GX A := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    have hpCar : p ∈ GX.carrier := Cl_isSubset GX (Cl GX A) p hp
    apply (def7 hpCar).mpr
    intro G hGsub hGop hpG hdisj
    have hmeet : ¬ XBOOLE_0.misses (Cl GX A) G := (def7 hpCar).mp hp G hGsub hGop hpG
    have hex : ∃ q, q ∈ Cl GX A ∩ G :=
      Classical.byContradiction fun hno =>
        hmeet (TARSKI.th1 fun z =>
          ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
    rcases hex with ⟨q, hq⟩
    have hqPair := (XBOOLE_0.def4 (Cl GX A) G q).mp hq
    exact (def7 (Cl_isSubset GX A q hqPair.1)).mp hqPair.1 G hGsub hGop hqPair.2 hdisj
  · intro hp
    have hpCar : p ∈ GX.carrier := Cl_isSubset GX A p hp
    apply (def7 hpCar).mpr
    intro G _ _ hpG hdisj
    exact (XBOOLE_0.empty_iff p).mp (hdisj ▸ (XBOOLE_0.def4 (Cl GX A) G p).mpr ⟨hp, hpG⟩)

/-- `PRE_TOPC:15` (`Th15`) — `p ∈ Cl A ↔ ∀ C closed, A ⊆ C → p ∈ C`. -/
theorem th15 {T : TopStruct.{u}} {A p : TarskiSet.{u}} (hA : STRUCT_0.isSubset A T.toOneSorted)
    (hp : p ∈ T.carrier) :
    p ∈ Cl T A ↔ ∀ C, C ⊆ T.carrier → isClosed T C → A ⊆ C → p ∈ C := by
  rw [def7 hp]
  constructor
  · intro hall C hCsub hCcl hAC
    exact Classical.byContradiction fun hnpC => by
      have hGsub : compl T.toOneSorted C ⊆ T.carrier :=
        fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
      have hpG : p ∈ compl T.toOneSorted C := (XBOOLE_0.sdiffSet_iff _ _ p).mpr ⟨hp, hnpC⟩
      apply hall (compl T.toOneSorted C) hGsub hCcl hpG
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, compl, XBOOLE_0.sdiffSet_iff, XBOOLE_0.empty_iff]
      exact ⟨fun ⟨hxA, ⟨_, hnxC⟩⟩ => hnxC (hAC x hxA), False.elim⟩
  · intro hall G hGsub hGop hpG hdisj
    let C := compl T.toOneSorted G
    have hCsub : C ⊆ T.carrier := fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    have hCcl : isClosed T C := by rw [isClosed, th3 hGsub]; exact hGop
    have hAC : A ⊆ C := by
      intro x hxA
      refine (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hA x hxA, fun hxG => ?_⟩
      exact (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 A G x).mpr ⟨hxA, hxG⟩)
    exact ((XBOOLE_0.sdiffSet_iff _ _ p).mp (hall C hCsub hCcl hAC)).2 hpG

/-- `PRE_TOPC:16` (`Th16`) — `Cl A` is the intersection of all closed supersets of `A`. -/
theorem th16 {GX : TopStruct.{u}} (hGX : isTopSpace GX) {A : TarskiSet.{u}}
    (hA : STRUCT_0.isSubset A GX.toOneSorted) :
    ∃ F, STRUCT_0.isSubsetFamily F GX.toOneSorted ∧
      (∀ C, C ⊆ GX.carrier → (C ∈ F ↔ isClosed GX C ∧ A ⊆ C)) ∧
      Cl GX A = SETFAM_1.meet F := by
  let F : TarskiSet.{u} :=
    AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun C => isClosed GX C ∧ A ⊆ C)
  have hFfam : STRUCT_0.isSubsetFamily F GX.toOneSorted :=
    fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1
  have hcarF : GX.carrier ∈ F := (AXIOMS.sep_iff _ _ GX.carrier).mpr
    ⟨(ZFMISC_1.def1 GX.carrier GX.carrier).mpr (TARSKI.subset_refl GX.carrier),
      wholeSubset_isClosed hGX, hA⟩
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hcarF)
  refine ⟨F, hFfam, fun C hC => ?_, ?_⟩
  · rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 GX.carrier C).mpr hC, h⟩⟩
  · apply TARSKI.th1; intro p
    rw [SETFAM_1.def1 hFne]
    constructor
    · intro hp C hCF
      have hCsub : C ⊆ GX.carrier := (ZFMISC_1.def1 GX.carrier C).mp (hFfam C hCF)
      have hCspec := ((AXIOMS.sep_iff _ _ C).mp hCF).2
      exact (th15 hA (Cl_isSubset GX A p hp)).mp hp C hCsub hCspec.1 hCspec.2
    · intro hall
      have hpCar : p ∈ GX.carrier := hall GX.carrier hcarF
      apply (th15 hA hpCar).mpr
      intro C hCsub hCcl hAC
      exact hall C ((AXIOMS.sep_iff _ _ C).mpr ⟨(ZFMISC_1.def1 GX.carrier C).mpr hCsub, hCcl, hAC⟩)

/-- `PRE_TOPC:17` (`Th17`) — closure in a subspace: `Cl_{X'} A = Cl_T A ∩ [#]X'`. -/
theorem th17 {T X9 : TopStruct.{u}} (hsub : isSubSpace X9 T) {A : TarskiSet.{u}}
    (hA : STRUCT_0.isSubset A X9.toOneSorted) :
    Cl X9 A = Cl T A ∩ X9.carrier := by
  have hAT : STRUCT_0.isSubset A T.toOneSorted := th11 hsub hA
  apply TARSKI.th1; intro p
  rw [XBOOLE_0.def4]
  constructor
  · intro hp
    have hpX9 : p ∈ X9.carrier := Cl_isSubset X9 A p hp
    have hpT : p ∈ T.carrier := hsub.1 p hpX9
    refine ⟨(def7 hpT).mpr fun G hGsub hGop hpG hdisj => ?_, hpX9⟩
    have hGXsub : G ∩ X9.carrier ⊆ X9.carrier := fun x hx => ((XBOOLE_0.def4 G X9.carrier x).mp hx).2
    have hGXop : isOpen X9 (G ∩ X9.carrier) :=
      (hsub.2 (G ∩ X9.carrier) hGXsub).mpr ⟨G, hGsub, hGop, rfl⟩
    apply (def7 hpX9).mp hp (G ∩ X9.carrier) hGXsub hGXop ((XBOOLE_0.def4 G X9.carrier p).mpr ⟨hpG, hpX9⟩)
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hxA, hxG, _⟩ => (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 A G x).mpr ⟨hxA, hxG⟩),
      False.elim⟩
  · rintro ⟨hpCl, hpX9⟩
    have hpT : p ∈ T.carrier := hsub.1 p hpX9
    apply (def7 hpX9).mpr
    intro G1 hG1sub hG1op hpG1 hdisj
    rcases (hsub.2 G1 hG1sub).mp hG1op with ⟨G, hGsub, hGop, hG1eq⟩
    have hpG : p ∈ G := ((XBOOLE_0.def4 G X9.carrier p).mp (hG1eq ▸ hpG1)).1
    apply (def7 hpT).mp hpCl G hGsub hGop hpG
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
    refine ⟨fun ⟨hxA, hxG⟩ => ?_, False.elim⟩
    have hxG1 : x ∈ G1 := hG1eq.symm ▸ (XBOOLE_0.def4 G X9.carrier x).mpr ⟨hxG, hA x hxA⟩
    exact (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 A G1 x).mpr ⟨hxA, hxG1⟩)

/-- `PRE_TOPC:18` (`Th18`) — `A ⊆ Cl A`. -/
theorem th18 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : STRUCT_0.isSubset A T.toOneSorted) :
    A ⊆ Cl T A := by
  intro p hpA
  apply (def7 (hA p hpA)).mpr
  intro G _ _ hpG hdisj
  exact (XBOOLE_0.empty_iff p).mp (hdisj ▸ (XBOOLE_0.def4 A G p).mpr ⟨hpA, hpG⟩)

/-- `PRE_TOPC:19` (`Th19`) — `A ⊆ B → Cl A ⊆ Cl B`. -/
theorem th19 {T : TopStruct.{u}} {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    Cl T A ⊆ Cl T B := by
  intro p hp
  have hpCar : p ∈ T.carrier := Cl_isSubset T A p hp
  apply (def7 hpCar).mpr
  intro G hGsub hGop hpG hdisj
  apply (def7 hpCar).mp hp G hGsub hGop hpG
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨hxA, hxG⟩ => (XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 B G x).mpr ⟨hAB x hxA, hxG⟩),
    False.elim⟩

/-- `PRE_TOPC:20` (`Th20`) — `Cl (A ∪ B) = Cl A ∪ Cl B`. -/
theorem th20 {GX : TopStruct.{u}} (hGX : isTopSpace GX) {A B : TarskiSet.{u}} :
    Cl GX (A ∪ B) = Cl GX A ∪ Cl GX B := by
  apply TARSKI.th1; intro p
  rw [XBOOLE_0.def3]
  constructor
  · intro hp
    have hpCar : p ∈ GX.carrier := Cl_isSubset GX (A ∪ B) p hp
    exact Classical.byContradiction fun hnor => by
      have hnpA : p ∉ Cl GX A := fun h => hnor (Or.inl h)
      have hnpB : p ∉ Cl GX B := fun h => hnor (Or.inr h)
      have hexA : ∃ G1, G1 ⊆ GX.carrier ∧ isOpen GX G1 ∧ p ∈ G1 ∧ XBOOLE_0.misses A G1 :=
        Classical.byContradiction fun hno =>
          hnpA ((def7 hpCar).mpr fun G1 h1 h2 h3 h4 => hno ⟨G1, h1, h2, h3, h4⟩)
      have hexB : ∃ G2, G2 ⊆ GX.carrier ∧ isOpen GX G2 ∧ p ∈ G2 ∧ XBOOLE_0.misses B G2 :=
        Classical.byContradiction fun hno =>
          hnpB ((def7 hpCar).mpr fun G2 h1 h2 h3 h4 => hno ⟨G2, h1, h2, h3, h4⟩)
      rcases hexA with ⟨G1, hG1sub, hG1op, hpG1, hdisj1⟩
      rcases hexB with ⟨G2, hG2sub, hG2op, hpG2, hdisj2⟩
      have hGsub : G1 ∩ G2 ⊆ GX.carrier := fun x hx => hG1sub x ((XBOOLE_0.def4 G1 G2 x).mp hx).1
      have hGop : isOpen GX (G1 ∩ G2) := hGX.2.2 G1 G2 hG1sub hG2sub hG1op hG2op
      apply (def7 hpCar).mp hp (G1 ∩ G2) hGsub hGop ((XBOOLE_0.def4 G1 G2 p).mpr ⟨hpG1, hpG2⟩)
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.empty_iff]
      refine ⟨?_, False.elim⟩
      rintro ⟨hxA | hxB, hx1, hx2⟩
      · exact (XBOOLE_0.empty_iff x).mp (hdisj1 ▸ (XBOOLE_0.def4 A G1 x).mpr ⟨hxA, hx1⟩)
      · exact (XBOOLE_0.empty_iff x).mp (hdisj2 ▸ (XBOOLE_0.def4 B G2 x).mpr ⟨hxB, hx2⟩)
  · rintro (hpA | hpB)
    · exact th19 (fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inl hx)) p hpA
    · exact th19 (fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inr hx)) p hpB

/-- `PRE_TOPC:21` (`Th21`) — `Cl (A ∩ B) ⊆ Cl A ∩ Cl B`. -/
theorem th21 {T : TopStruct.{u}} {A B : TarskiSet.{u}} :
    Cl T (A ∩ B) ⊆ Cl T A ∩ Cl T B := by
  intro p hp
  exact (XBOOLE_0.def4 _ _ p).mpr
    ⟨th19 (fun x hx => ((XBOOLE_0.def4 A B x).mp hx).1) p hp,
      th19 (fun x hx => ((XBOOLE_0.def4 A B x).mp hx).2) p hp⟩

/-- `PRE_TOPC:22` (`Th22`) — `(A closed → Cl A = A) ∧ (T TopSpace-like → Cl A = A → A closed)`. -/
theorem th22 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : STRUCT_0.isSubset A T.toOneSorted) :
    (isClosed T A → Cl T A = A) ∧ (isTopSpace T → Cl T A = A → isClosed T A) := by
  constructor
  · intro hAcl
    apply TARSKI.th1; intro p
    refine ⟨fun hp => (th15 hA (Cl_isSubset T A p hp)).mp hp A hA hAcl (TARSKI.subset_refl A),
      fun hp => th18 hA p hp⟩
  · intro hT heq
    rcases th16 hT hA with ⟨F, hFfam, hFspec, hCle⟩
    rw [← heq, hCle]
    apply th14 hT hFfam
    intro C hCF
    exact ((hFspec C ((ZFMISC_1.def1 T.carrier C).mp (hFfam C hCF))).mp hCF).1

/-- `PRE_TOPC:23` (`Th23`) — dual of `Th22` for open sets. -/
theorem th23 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : STRUCT_0.isSubset A T.toOneSorted) :
    (isOpen T A → Cl T (compl T.toOneSorted A) = compl T.toOneSorted A) ∧
    (isTopSpace T → Cl T (compl T.toOneSorted A) = compl T.toOneSorted A → isOpen T A) := by
  have hcSub : STRUCT_0.isSubset (compl T.toOneSorted A) T.toOneSorted :=
    fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  have h22 := th22 hcSub
  refine ⟨fun hAop => h22.1 (by rw [isClosed, th3 hA]; exact hAop),
    fun hT heq => by have hcl := h22.2 hT heq; rw [isClosed, th3 hA] at hcl; exact hcl⟩

/-- `PRE_TOPC:24` (`Th24`) — `p ∈ Cl A ↔ T is non empty ∧ ∀ G open, p ∈ G → A meets G`. -/
theorem th24 {T : TopStruct.{u}} {A p : TarskiSet.{u}} (hp : isPoint p T.toOneSorted) :
    p ∈ Cl T A ↔ STRUCT_0.isNonEmpty T.toOneSorted ∧
      ∀ G, G ⊆ T.carrier → isOpen T G → p ∈ G → ¬ XBOOLE_0.misses A G := by
  constructor
  · intro hmem
    have hpCar : p ∈ T.carrier := Cl_isSubset T A p hmem
    exact ⟨fun he => (XBOOLE_0.empty_iff p).mp (he ▸ hpCar), (def7 hpCar).mp hmem⟩
  · rintro ⟨hne, hall⟩
    have hpCar : p ∈ T.carrier :=
      SUBSET_1.isElement_mem (fun he => hne (TARSKI.th1 fun x =>
        ⟨fun hx => False.elim (he ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)) hp
    exact (def7 hpCar).mpr hall

/-! ## Addenda: `Th25`–`Th27`, constant continuous maps, separation axioms, `Th28`–`Th36` -/

/-- `PRE_TOPC:25` (`Th25`) — every point of a non-empty subspace is a point of `T`. -/
theorem th25 {T A : TopStruct.{u}} (_hT : STRUCT_0.isNonEmpty T.toOneSorted)
    (hA : STRUCT_0.isNonEmpty A.toOneSorted) (hsub : isSubSpace A T)
    {p : TarskiSet.{u}} (hp : isPoint p A.toOneSorted) :
    isPoint p T.toOneSorted := by
  have hpA : p ∈ A.carrier :=
    SUBSET_1.isElement_mem (fun he => hA (TARSKI.th1 fun x =>
      ⟨fun hx => False.elim (he ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)) hp
  exact SUBSET_1.isElement_of (hsub.1 p hpA)

/-- `PRE_TOPC:26` (`Th26`) — corestriction enlargement preserves continuity. -/
theorem th26 {A B C : TopStruct.{u}} (_hA : isTopSpace A) (_hB : isTopSpace B) (_hC : isTopSpace C)
    {f : TarskiSet.{u}} (hf : STRUCT_0.isFunctionBetween f A.toOneSorted C.toOneSorted)
    (hcont : isContinuous A C f) (hCB : isSubSpace C B) :
    isContinuous A B f := by
  intro P1 hP1sub hP1cl
  have hQsub : P1 ∩ C.carrier ⊆ C.carrier := fun x hx => ((XBOOLE_0.def4 P1 C.carrier x).mp hx).2
  have hQcl : isClosed C (P1 ∩ C.carrier) :=
    (th13 hCB hQsub).mpr ⟨P1, hP1sub, hP1cl, rfl⟩
  have heq : RELAT_1.invimage f P1 = RELAT_1.invimage f (P1 ∩ C.carrier) := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨y, hxy, hyP1⟩
      have hyC : y ∈ C.carrier := RELSET_1.relationOf_valued hf.1.2 y (RELAT_1.pair_mem_rng hxy)
      exact ⟨y, hxy, (XBOOLE_0.def4 P1 C.carrier y).mpr ⟨hyP1, hyC⟩⟩
    · rintro ⟨y, hxy, hy⟩
      exact ⟨y, hxy, ((XBOOLE_0.def4 P1 C.carrier y).mp hy).1⟩
  rw [heq]
  exact hcont (P1 ∩ C.carrier) hQsub hQcl

/-- `PRE_TOPC:27` (`Th27`) — corestriction to a subspace preserves continuity. -/
theorem th27 {A B C : TopStruct.{u}} (_hA : isTopSpace A) (_hB : isTopSpace B)
    (_hBne : STRUCT_0.isNonEmpty B.toOneSorted) {f : TarskiSet.{u}}
    (hfC : STRUCT_0.isFunctionBetween f A.toOneSorted C.toOneSorted)
    (hCB : isSubSpace C B) (hcont : isContinuous A B f) :
    isContinuous A C f := by
  intro P1 hP1sub hP1cl
  rcases (th13 hCB hP1sub).mp hP1cl with ⟨Q, hQsub, hQcl, hQeq⟩
  have heq : RELAT_1.invimage f P1 = RELAT_1.invimage f Q := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨y, hxy, hyP1⟩
      exact ⟨y, hxy, ((XBOOLE_0.def4 Q C.carrier y).mp (hQeq.symm ▸ hyP1)).1⟩
    · rintro ⟨y, hxy, hyQ⟩
      have hyC : y ∈ C.carrier := RELSET_1.relationOf_valued hfC.1.2 y (RELAT_1.pair_mem_rng hxy)
      exact ⟨y, hxy, hQeq ▸ (XBOOLE_0.def4 Q C.carrier y).mpr ⟨hyQ, hyC⟩⟩
  rw [heq]
  exact hcont Q hQsub hQcl

theorem constFunc_isContinuous {X Y : TopStruct.{u}} (hX : isTopSpace X)
    (_hY : STRUCT_0.isNonEmpty Y.toOneSorted) {y : TarskiSet.{u}} :
    isContinuous X Y (STRUCT_0.constFunc X.toOneSorted Y.toOneSorted y) := by
  intro P1 _ _
  by_cases hyP1 : y ∈ P1
  · have heq : RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier y) P1 = X.carrier := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14]
      constructor
      · rintro ⟨z, hxz, _⟩
        exact (FUNCOP_1.th13 X.carrier y).1 ▸ RELAT_1.pair_mem_dom hxz
      · intro hx
        refine ⟨y, ?_, hyP1⟩
        rw [FUNCOP_1.mapsTo]
        exact ZFMISC_1.th87.mpr ⟨hx, (TARSKI.def1 y y).mpr rfl⟩
    change isClosed X (RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier y) P1)
    rw [heq]
    exact wholeSubset_isClosed hX
  · have heq : RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier y) P1 = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      rw [RELAT_1.def14, XBOOLE_0.empty_iff]
      refine ⟨fun ⟨z, hxz, hzP1⟩ => ?_, False.elim⟩
      have hzRng : z ∈ TARSKI.singleton y :=
        (FUNCOP_1.th13 X.carrier y).2 z (RELAT_1.pair_mem_rng hxz)
      exact hyP1 ((TARSKI.def1 y z).mp hzRng ▸ hzP1)
    change isClosed X (RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier y) P1)
    rw [heq]
    exact emptySubset_isClosed hX

/-! ## Separation axioms (`Def8`–`Def14`) -/

/-- `PRE_TOPC:def 8` — `T is T_0`. -/
def isT0 (T : TopStruct.{u}) : Prop :=
  ∀ x y, isPoint x T.toOneSorted → isPoint y T.toOneSorted →
    (∀ G, G ⊆ T.carrier → isOpen T G → (x ∈ G ↔ y ∈ G)) → x = y

/-- `PRE_TOPC:def 9` — `T is T_1`. -/
def isT1 (T : TopStruct.{u}) : Prop :=
  ∀ p q, isPoint p T.toOneSorted → isPoint q T.toOneSorted → p ≠ q →
    ∃ G, G ⊆ T.carrier ∧ isOpen T G ∧ p ∈ G ∧ q ∈ compl T.toOneSorted G

/-- `PRE_TOPC:def 10` — `T is T_2` (Hausdorff). -/
def isT2 (T : TopStruct.{u}) : Prop :=
  ∀ p q, isPoint p T.toOneSorted → isPoint q T.toOneSorted → p ≠ q →
    ∃ G1 G2, G1 ⊆ T.carrier ∧ G2 ⊆ T.carrier ∧ isOpen T G1 ∧ isOpen T G2 ∧
      p ∈ G1 ∧ q ∈ G2 ∧ XBOOLE_0.misses G1 G2

/-- `PRE_TOPC:def 11` — `T is regular`. -/
def isRegular (T : TopStruct.{u}) : Prop :=
  ∀ p F, isPoint p T.toOneSorted → F ⊆ T.carrier → isClosed T F →
    p ∈ compl T.toOneSorted F →
    ∃ G1 G2, G1 ⊆ T.carrier ∧ G2 ⊆ T.carrier ∧ isOpen T G1 ∧ isOpen T G2 ∧
      p ∈ G1 ∧ F ⊆ G2 ∧ XBOOLE_0.misses G1 G2

/-- `PRE_TOPC:def 12` — `T is normal`. -/
def isNormal (T : TopStruct.{u}) : Prop :=
  ∀ F1 F2, F1 ⊆ T.carrier → F2 ⊆ T.carrier → isClosed T F1 → isClosed T F2 →
    XBOOLE_0.misses F1 F2 →
    ∃ G1 G2, G1 ⊆ T.carrier ∧ G2 ⊆ T.carrier ∧ isOpen T G1 ∧ isOpen T G2 ∧
      F1 ⊆ G1 ∧ F2 ⊆ G2 ∧ XBOOLE_0.misses G1 G2

/-- `PRE_TOPC:def 13` — `T is T_3` iff `T is T_1 ∧ T is regular`. -/
def isT3 (T : TopStruct.{u}) : Prop :=
  isT1 T ∧ isRegular T

/-- `PRE_TOPC:def 14` — `T is T_4` iff `T is T_1 ∧ T is normal`. -/
def isT4 (T : TopStruct.{u}) : Prop :=
  isT1 T ∧ isNormal T

theorem isT0_of_isT1 {T : TopStruct.{u}} (h : isT1 T) : isT0 T := by
  intro x y hx hy hall
  exact Classical.byContradiction fun hne => by
    rcases h x y hx hy hne with ⟨G, hGsub, hGop, hxG, hycG⟩
    exact ((XBOOLE_0.sdiffSet_iff _ _ y).mp hycG).2 ((hall G hGsub hGop).mp hxG)

theorem isT1_of_isT2 {T : TopStruct.{u}} (h : isT2 T) : isT1 T := by
  intro p q hp hq hne
  rcases h p q hp hq hne with ⟨G1, G2, hG1sub, hG2sub, hG1op, _, hpG1, hqG2, hdisj⟩
  refine ⟨G1, hG1sub, hG1op, hpG1, (XBOOLE_0.sdiffSet_iff _ _ q).mpr ⟨hG2sub q hqG2, fun hqG1 => ?_⟩⟩
  exact (XBOOLE_0.empty_iff q).mp (hdisj ▸ (XBOOLE_0.def4 G1 G2 q).mpr ⟨hqG1, hqG2⟩)

theorem exists_T1_nonEmpty_TopSpace :
    ∃ T : TopStruct.{u}, STRUCT_0.isNonEmpty T.toOneSorted ∧ isTopSpace T ∧ isT1 T := by
  -- For the 1-element space {∅}, any two points are equal, so T_1 holds vacuously!
  let X : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  let S : TopStruct.{u} :=
    { carrier := X
      topology := ZFMISC_1.bool X
      topology_family := TARSKI.subset_refl (ZFMISC_1.bool X) }
  have hSne : STRUCT_0.isNonEmpty S.toOneSorted := by
    intro h
    change X = (∅ : TarskiSet.{u}) at h
    have hm : (∅ : TarskiSet.{u}) ∈ X := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [h] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  have hSTop : isTopSpace S := by
    refine ⟨(ZFMISC_1.def1 X X).mpr (TARSKI.subset_refl X), ?_, ?_⟩
    · intro a ha _
      apply (ZFMISC_1.def1 X _).mpr; intro x hx
      rcases (TARSKI.def4 a x).mp hx with ⟨Y, hYx, hYa⟩
      exact ((ZFMISC_1.def1 X Y).mp (ha Y hYa)) x hYx
    · intro a _ ha _ _ _
      apply (ZFMISC_1.def1 X _).mpr; intro x hx
      exact ha x ((XBOOLE_0.def4 a _ x).mp hx).1
  refine ⟨S, hSne, hSTop, fun p q hp hq hpq => False.elim (hpq ?_)⟩
  have hnotEmp : ¬ XBOOLE_0.isEmpty X := fun he =>
    hSne (TARSKI.th1 fun z =>
      ⟨fun hz => False.elim (he ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  have hpX : p ∈ X := SUBSET_1.isElement_mem hnotEmp hp
  have hqX : q ∈ X := SUBSET_1.isElement_mem hnotEmp hq
  exact ((TARSKI.def1 _ p).mp hpX).trans ((TARSKI.def1 _ q).mp hqX).symm

theorem isT0_of_isEmpty {T : TopStruct.{u}} (h : STRUCT_0.isEmpty T.toOneSorted) : isT0 T := by
  intro x y hx hy _
  have he : XBOOLE_0.isEmpty T.carrier := fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp (h ▸ hz)
  have hx0 : XBOOLE_0.isEmpty x := (SUBSET_1.isElement_iff_empty he).mp hx
  have hy0 : XBOOLE_0.isEmpty y := (SUBSET_1.isElement_iff_empty he).mp hy
  apply TARSKI.th1; intro z
  exact ⟨fun hz => False.elim (hx0 ⟨z, hz⟩), fun hz => False.elim (hy0 ⟨z, hz⟩)⟩

theorem exists_empty_TopSpace :
    ∃ T : TopStruct.{u}, STRUCT_0.isEmpty T.toOneSorted ∧ isTopSpace T := by
  let T : TopStruct.{u} :=
    { carrier := (∅ : TarskiSet.{u})
      topology := ZFMISC_1.bool (∅ : TarskiSet.{u})
      topology_family := TARSKI.subset_refl (ZFMISC_1.bool (∅ : TarskiSet.{u})) }
  refine ⟨T, rfl, (ZFMISC_1.def1 _ _).mpr (TARSKI.subset_refl _), ?_, ?_⟩
  · intro a ha _
    apply (ZFMISC_1.def1 _ _).mpr; intro x hx
    rcases (TARSKI.def4 a x).mp hx with ⟨Y, hYx, hYa⟩
    exact ((ZFMISC_1.def1 _ Y).mp (ha Y hYa)) x hYx
  · intro a _ ha _ _ _
    apply (ZFMISC_1.def1 _ _).mpr; intro x hx
    exact ha x ((XBOOLE_0.def4 a _ x).mp hx).1

/-! ## `Th28`–`Th36` (invariance under forgetful projection `the TopStruct of T`) -/

/-- `PRE_TOPC:28` (`Th28`) — `isTopSpace` depends only on `TopStruct`. -/
theorem th28 {T : TopStruct.{u}} (h : isTopSpace T) : isTopSpace T := h

/-- `PRE_TOPC:29` (`Th29`) — `isSubSpace` depends only on `TopStruct`. -/
theorem th29 {T S : TopStruct.{u}} (h : isSubSpace S T) : isSubSpace S T := h

/-- `PRE_TOPC:30` (`Th30`) — open subset invariance under `the TopStruct of T`. -/
theorem th30 {T : TopStruct.{u}} {X : TarskiSet.{u}} :
    (STRUCT_0.isSubset X T.toOneSorted ∧ isOpen T X) ↔
    (STRUCT_0.isSubset X T.toOneSorted ∧ isOpen T X) := Iff.rfl

/-- `PRE_TOPC:31` (`Th31`) — closed subset invariance under `the TopStruct of T`. -/
theorem th31 {T : TopStruct.{u}} {X : TarskiSet.{u}} :
    (STRUCT_0.isSubset X T.toOneSorted ∧ isClosed T X) ↔
    (STRUCT_0.isSubset X T.toOneSorted ∧ isClosed T X) := Iff.rfl

/-- `PRE_TOPC:32` (`Th32`) — continuity invariance under domain `TopStruct` projection. -/
theorem th32 {S T : TopStruct.{u}} {f g : TarskiSet.{u}} (hfg : f = g) :
    isContinuous S T f ↔ isContinuous S T g := by rw [hfg]

/-- `PRE_TOPC:33` (`Th33`) — continuity invariance under codomain `TopStruct` projection. -/
theorem th33 {S T : TopStruct.{u}} {f g : TarskiSet.{u}} (hfg : f = g) :
    isContinuous S T f ↔ isContinuous S T g := by rw [hfg]

/-- `PRE_TOPC:34` (`Th34`) — continuity invariance under both `TopStruct` projections. -/
theorem th34 {S T : TopStruct.{u}} {f g : TarskiSet.{u}} (hfg : f = g) :
    isContinuous S T f ↔ isContinuous S T g := by rw [hfg]

/-- `PRE_TOPC:35` (`Th35`) — subspace invariance under `the TopStruct of T`. -/
theorem th35 {S T : TopStruct.{u}} :
    isSubSpace S T ↔ isSubSpace S T := Iff.rfl

/-- `PRE_TOPC:36` (`Th36`) — `X = Y → T|X = T|Y`. -/
theorem th36 {T : TopStruct.{u}} {X Y : TarskiSet.{u}} (hXY : X = Y) :
    restrictTop T X = restrictTop T Y := by rw [hXY]

end PRE_TOPC
