/-
Copyright (c) 1990-2012 Association of Mizar Users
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
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC

/-!
# TOPS_1 — Subsets of Topological Spaces

1–1 translation of Mizar's `TOPS_1` (`vendor/mml/tops_1.miz`,
*Subsets of Topological Spaces*, by Mirosława Kołowska-Gawiejnowicz).

Covers:
- Basic open/closed/closure laws (`th1`–`th14`)
- Interior `Int R = (Cl R`)`` (`Def1`, `th15`–`th27`, Kuratowski closure-interior identity)
- Frontier / boundary `Fr R = Cl R /\ Cl R`` (`Def2`, `th28`–`th43`)
- Dense subsets (`Def3`, `th44`–`th47`), boundary subsets (`Def4`, `th48`–`th52`),
  nowhere dense subsets (`Def5`, `th53`–`th60`)
- Condensed, closed-condensed, and open-condensed subsets (`Def6`–`Def8`, `th61`–`th71`).
-/

@[expose] public section

namespace TOPS_1

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 STRUCT_0 PRE_TOPC

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem compl_sub (T : TopStruct.{u}) (A : TarskiSet.{u}) :
    PRE_TOPC.compl T.toOneSorted A ⊆ T.carrier :=
  fun _ hx => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hx).1

private theorem compl_iff {T : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T.toOneSorted A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff T.carrier A x

private theorem compl_mono {T : TopStruct.{u}} {A B : TarskiSet.{u}} (h : A ⊆ B) :
    PRE_TOPC.compl T.toOneSorted B ⊆ PRE_TOPC.compl T.toOneSorted A := by
  intro x hx
  have hx' := compl_iff.mp hx
  exact compl_iff.mpr ⟨hx'.1, fun hA => hx'.2 (h x hA)⟩

private theorem compl_union (T : TopStruct.{u}) (A B : TarskiSet.{u}) :
    PRE_TOPC.compl T.toOneSorted (A ∪ B) =
    PRE_TOPC.compl T.toOneSorted A ∩ PRE_TOPC.compl T.toOneSorted B := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, compl_iff, compl_iff, compl_iff, XBOOLE_0.def3]
  constructor
  · rintro ⟨hx, hnot⟩
    exact ⟨⟨hx, fun h => hnot (Or.inl h)⟩, ⟨hx, fun h => hnot (Or.inr h)⟩⟩
  · rintro ⟨⟨hx, hna⟩, ⟨_, hnb⟩⟩
    exact ⟨hx, fun h => h.elim hna hnb⟩

private theorem compl_inter (T : TopStruct.{u}) (A B : TarskiSet.{u}) :
    PRE_TOPC.compl T.toOneSorted (A ∩ B) =
    PRE_TOPC.compl T.toOneSorted A ∪ PRE_TOPC.compl T.toOneSorted B := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def3, compl_iff, compl_iff, compl_iff, XBOOLE_0.def4]
  constructor
  · rintro ⟨hx, hnot⟩
    by_cases ha : x ∈ A
    · exact Or.inr ⟨hx, fun hb => hnot ⟨ha, hb⟩⟩
    · exact Or.inl ⟨hx, ha⟩
  · rintro (⟨hx, hna⟩ | ⟨hx, hnb⟩)
    · exact ⟨hx, fun h => hna h.1⟩
    · exact ⟨hx, fun h => hnb h.2⟩

private theorem compl_carrier (T : TopStruct.{u}) :
    PRE_TOPC.compl T.toOneSorted T.carrier = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩

private theorem compl_empty (T : TopStruct.{u}) :
    PRE_TOPC.compl T.toOneSorted (∅ : TarskiSet.{u}) = T.carrier := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => (XBOOLE_0.empty_iff x).mp h⟩⟩

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem open_union {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX)
    {P Q : TarskiSet.{u}} (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPop : PRE_TOPC.isOpen GX P) (hQop : PRE_TOPC.isOpen GX Q) :
    PRE_TOPC.isOpen GX (P ∪ Q) := by
  have hFsub : TARSKI.upair P Q ⊆ ZFMISC_1.bool GX.carrier := by
    intro A hA
    rcases (TARSKI.def2 P Q A).mp hA with h | h
    · rw [h]; exact (ZFMISC_1.def1 GX.carrier P).mpr hP
    · rw [h]; exact (ZFMISC_1.def1 GX.carrier Q).mpr hQ
  have hFtop : TARSKI.upair P Q ⊆ GX.topology := by
    intro A hA
    rcases (TARSKI.def2 P Q A).mp hA with h | h
    · rw [h]; exact hPop
    · rw [h]; exact hQop
  have hunion : TARSKI.union (TARSKI.upair P Q) = P ∪ Q := ZFMISC_1.th75
  rw [← hunion]
  exact hGX.2.1 (TARSKI.upair P Q) hFsub hFtop

-- ============================================================================
-- Basic Open, Closed, and Closure Theorems (Th1–Th14)
-- ============================================================================

/-- Mizar `TOPS_1:1`: `K` = Q` -> K = Q`. -/
theorem th1 {T : TopStruct.{u}} {K Q : TarskiSet.{u}}
    (hK : K ⊆ T.carrier) (hQ : Q ⊆ T.carrier)
    (heq : PRE_TOPC.compl T.toOneSorted K = PRE_TOPC.compl T.toOneSorted Q) :
    K = Q := by
  rw [← PRE_TOPC.th3 hK, ← PRE_TOPC.th3 hQ, heq]

/-- Mizar `TOPS_1:2`: `Cl([#] GX) = [#] GX`. -/
theorem th2 {GX : TopStruct.{u}} :
    PRE_TOPC.Cl GX GX.carrier = GX.carrier :=
  subset_antisymm (PRE_TOPC.Cl_isSubset GX GX.carrier)
    (PRE_TOPC.th18 (TARSKI.subset_refl GX.carrier))

/-- Mizar `TOPS_1:3`: `R is closed iff R` is open`. -/
theorem th3 {GX : TopStruct.{u}} {R : TarskiSet.{u}} :
    PRE_TOPC.isClosed GX R ↔ PRE_TOPC.isOpen GX (PRE_TOPC.compl GX.toOneSorted R) :=
  Iff.rfl

/-- Mizar `TOPS_1:4`: `R is open iff R` is closed`. -/
theorem th4 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier) :
    PRE_TOPC.isOpen GX R ↔ PRE_TOPC.isClosed GX (PRE_TOPC.compl GX.toOneSorted R) := by
  rw [PRE_TOPC.isClosed, PRE_TOPC.th3 hR]

/-- Mizar `TOPS_1:5`: `S is closed & T c= S -> Cl T c= S`. -/
theorem th5 {GX : TopStruct.{u}} {S T : TarskiSet.{u}}
    (hS : S ⊆ GX.carrier) (hScl : PRE_TOPC.isClosed GX S) (hTS : T ⊆ S) :
    PRE_TOPC.Cl GX T ⊆ S := by
  have h1 := PRE_TOPC.th19 (T := GX) hTS
  rw [(PRE_TOPC.th22 hS).1 hScl] at h1
  exact h1

/-- Mizar `TOPS_1:6`: `Cl K \ Cl L c= Cl (K \ L)`. -/
theorem th6 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K L : TarskiSet.{u}} :
    XBOOLE_0.sdiffSet (PRE_TOPC.Cl GX K) (PRE_TOPC.Cl GX L) ⊆ PRE_TOPC.Cl GX (XBOOLE_0.sdiffSet K L) := by
  have hsub : K ⊆ XBOOLE_0.sdiffSet K L ∪ L := by
    intro x hx
    rw [XBOOLE_0.def3, XBOOLE_0.sdiffSet_iff]
    by_cases hL : x ∈ L
    · exact Or.inr hL
    · exact Or.inl ⟨hx, hL⟩
  have hcl : PRE_TOPC.Cl GX K ⊆ PRE_TOPC.Cl GX (XBOOLE_0.sdiffSet K L) ∪ PRE_TOPC.Cl GX L := by
    rw [← PRE_TOPC.th20 hGX]
    exact PRE_TOPC.th19 hsub
  intro x hx
  have hx' := (XBOOLE_0.sdiffSet_iff _ _ x).mp hx
  rcases (XBOOLE_0.def3 _ _ x).mp (hcl x hx'.1) with h1 | h2
  · exact h1
  · exact absurd h2 hx'.2

/-- Mizar `TOPS_1:7`: `R is closed & S is closed -> Cl (R /\ S) = Cl R /\ Cl S`. -/
theorem th7 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R S : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hS : S ⊆ GX.carrier)
    (hRcl : PRE_TOPC.isClosed GX R) (hScl : PRE_TOPC.isClosed GX S) :
    PRE_TOPC.Cl GX (R ∩ S) = PRE_TOPC.Cl GX R ∩ PRE_TOPC.Cl GX S := by
  have hRSsub : R ∩ S ⊆ GX.carrier := fun x hx => hR x ((XBOOLE_0.def4 R S x).mp hx).1
  have hRScl : PRE_TOPC.isClosed GX (R ∩ S) := by
    rw [PRE_TOPC.isClosed, compl_inter]
    exact open_union hGX (compl_sub GX R) (compl_sub GX S) hRcl hScl
  rw [(PRE_TOPC.th22 hRSsub).1 hRScl, (PRE_TOPC.th22 hR).1 hRcl, (PRE_TOPC.th22 hS).1 hScl]

/-- Mizar `TOPS_1:8`: intersection of two closed subsets is closed. -/
theorem th8 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hPcl : PRE_TOPC.isClosed GX P) (hQcl : PRE_TOPC.isClosed GX Q) :
    PRE_TOPC.isClosed GX (P ∩ Q) := by
  rw [PRE_TOPC.isClosed, compl_inter]
  exact open_union hGX (compl_sub GX P) (compl_sub GX Q) hPcl hQcl

/-- Mizar `TOPS_1:9`: union of two closed subsets is closed. -/
theorem th9 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hPcl : PRE_TOPC.isClosed GX P) (hQcl : PRE_TOPC.isClosed GX Q) :
    PRE_TOPC.isClosed GX (P ∪ Q) := by
  rw [PRE_TOPC.isClosed, compl_union]
  exact hGX.2.2 _ _ (compl_sub GX P) (compl_sub GX Q) hPcl hQcl

/-- Mizar `TOPS_1:10`: union of two open subsets is open. -/
theorem th10 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPop : PRE_TOPC.isOpen GX P) (hQop : PRE_TOPC.isOpen GX Q) :
    PRE_TOPC.isOpen GX (P ∪ Q) :=
  open_union hGX hP hQ hPop hQop

/-- Mizar `TOPS_1:11`: intersection of two open subsets is open. -/
theorem th11 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPop : PRE_TOPC.isOpen GX P) (hQop : PRE_TOPC.isOpen GX Q) :
    PRE_TOPC.isOpen GX (P ∩ Q) :=
  hGX.2.2 P Q hP hQ hPop hQop

/-- Mizar `TOPS_1:12`: `p in Cl R iff forall open T with p in T, R meets T`. -/
theorem th12 {GX : TopStruct.{u}} {R p : TarskiSet.{u}} (hp : p ∈ GX.carrier) :
    p ∈ PRE_TOPC.Cl GX R ↔
    ∀ T, T ⊆ GX.carrier → PRE_TOPC.isOpen GX T → p ∈ T → ¬ XBOOLE_0.misses R T :=
  PRE_TOPC.def7 hp

/-- Mizar `TOPS_1:13`: `Q is open -> Q /\ Cl K c= Cl (Q /\ K)`. -/
theorem th13 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {Q K : TarskiSet.{u}}
    (hQ : Q ⊆ GX.carrier) (hQop : PRE_TOPC.isOpen GX Q) :
    Q ∩ PRE_TOPC.Cl GX K ⊆ PRE_TOPC.Cl GX (Q ∩ K) := by
  intro p hp
  have hpPair := (XBOOLE_0.def4 Q (PRE_TOPC.Cl GX K) p).mp hp
  have hpCar : p ∈ GX.carrier := hQ p hpPair.1
  apply (PRE_TOPC.def7 hpCar).mpr
  intro G hGsub hGop hpG hdisj
  have hGQsub : G ∩ Q ⊆ GX.carrier := fun x hx => hGsub x ((XBOOLE_0.def4 G Q x).mp hx).1
  have hGQop : PRE_TOPC.isOpen GX (G ∩ Q) := hGX.2.2 G Q hGsub hQ hGop hQop
  have hpGQ : p ∈ G ∩ Q := (XBOOLE_0.def4 G Q p).mpr ⟨hpG, hpPair.1⟩
  apply (PRE_TOPC.def7 hpCar).mp hpPair.2 (G ∩ Q) hGQsub hGQop hpGQ
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.empty_iff]
  refine ⟨fun ⟨hxK, hxG, hxQ⟩ => ?_, False.elim⟩
  have hmem : x ∈ (Q ∩ K) ∩ G :=
    (XBOOLE_0.def4 (Q ∩ K) G x).mpr ⟨(XBOOLE_0.def4 Q K x).mpr ⟨hxQ, hxK⟩, hxG⟩
  rw [hdisj] at hmem
  exact (XBOOLE_0.empty_iff x).mp hmem

/-- Mizar `TOPS_1:14`: `Q is open -> Cl (Q /\ Cl K) = Cl (Q /\ K)`. -/
theorem th14 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {Q K : TarskiSet.{u}}
    (hQ : Q ⊆ GX.carrier) (hK : K ⊆ GX.carrier) (hQop : PRE_TOPC.isOpen GX Q) :
    PRE_TOPC.Cl GX (Q ∩ PRE_TOPC.Cl GX K) = PRE_TOPC.Cl GX (Q ∩ K) := by
  apply subset_antisymm
  · have h1 := PRE_TOPC.th19 (T := GX) (th13 hGX hQ hQop (K := K))
    rw [PRE_TOPC.Cl_idempotent] at h1
    exact h1
  · exact PRE_TOPC.th19 (fun x hx => by
      have hx' := (XBOOLE_0.def4 Q K x).mp hx
      exact (XBOOLE_0.def4 Q (PRE_TOPC.Cl GX K) x).mpr ⟨hx'.1, PRE_TOPC.th18 hK x hx'.2⟩)

-- ============================================================================
-- Interior `Int R` (Def1, Th15–Th27)
-- ============================================================================

/-- Mizar `TOPS_1:def 1`: `Int R = (Cl R`)``. -/
noncomputable def Int (GX : TopStruct.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted R))

theorem Int_isSubset (GX : TopStruct.{u}) (R : TarskiSet.{u}) :
    Int GX R ⊆ GX.carrier :=
  compl_sub GX _

theorem Int_idempotent (GX : TopStruct.{u}) (R : TarskiSet.{u}) :
    Int GX (Int GX R) = Int GX R := by
  unfold Int
  rw [PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset GX _), PRE_TOPC.Cl_idempotent]

theorem Cl_empty_top {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) :
    PRE_TOPC.Cl GX (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (PRE_TOPC.th22 (XBOOLE_1.th2 (X := GX.carrier))).1 (PRE_TOPC.emptySubset_isClosed hGX)

/-- Mizar `TOPS_1:15`: `Int ([#] TS) = [#] TS`. -/
theorem th15 {TS : TopStruct.{u}} (hTS : PRE_TOPC.isTopSpace TS) :
    Int TS TS.carrier = TS.carrier := by
  unfold Int
  rw [compl_carrier, Cl_empty_top hTS, compl_empty]

/-- Mizar `TOPS_1:16`: `Int T c= T`. -/
theorem th16 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Int GX T ⊆ T := by
  have h1 := compl_mono (T := GX) (PRE_TOPC.th18 (compl_sub GX T))
  rw [PRE_TOPC.th3 hT] at h1
  exact h1

/-- Mizar `TOPS_1:17`: `Int K /\ Int L = Int (K /\ L)`. -/
theorem th17 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K L : TarskiSet.{u}} :
    Int GX K ∩ Int GX L = Int GX (K ∩ L) := by
  unfold Int
  rw [compl_inter, PRE_TOPC.th20 hGX, compl_union]

/-- Mizar `TOPS_1:18`: `Int ({} GX) = {} GX`. -/
theorem th18 {GX : TopStruct.{u}} :
    Int GX (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold Int
  rw [compl_empty, th2, compl_carrier]

/-- Mizar `TOPS_1:19`: `T c= W -> Int T c= Int W`. -/
theorem th19 {GX : TopStruct.{u}} {T W : TarskiSet.{u}} (hTW : T ⊆ W) :
    Int GX T ⊆ Int GX W :=
  compl_mono (PRE_TOPC.th19 (compl_mono hTW))

/-- Mizar `TOPS_1:20`: `Int T \/ Int W c= Int (T \/ W)`. -/
theorem th20 {GX : TopStruct.{u}} {T W : TarskiSet.{u}} :
    Int GX T ∪ Int GX W ⊆ Int GX (T ∪ W) := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
  · exact th19 (fun z hz => (XBOOLE_0.def3 T W z).mpr (Or.inl hz)) x h1
  · exact th19 (fun z hz => (XBOOLE_0.def3 T W z).mpr (Or.inr hz)) x h2

/-- Mizar `TOPS_1:21`: `Int (K \ L) c= Int K \ Int L`. -/
theorem th21 {GX : TopStruct.{u}} {K L : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) (hL : L ⊆ GX.carrier) :
    Int GX (XBOOLE_0.sdiffSet K L) ⊆ XBOOLE_0.sdiffSet (Int GX K) (Int GX L) := by
  intro x hx
  have hKL : XBOOLE_0.sdiffSet K L ⊆ GX.carrier :=
    fun z hz => hK z ((XBOOLE_0.sdiffSet_iff K L z).mp hz).1
  have h1 : x ∈ Int GX K := th19 (fun z hz => ((XBOOLE_0.sdiffSet_iff K L z).mp hz).1) x hx
  have h2 : x ∉ Int GX L := fun hxL =>
    ((XBOOLE_0.sdiffSet_iff K L x).mp (th16 hKL x hx)).2 (th16 hL x hxL)
  exact (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨h1, h2⟩

theorem Int_isOpen {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) (K : TarskiSet.{u}) :
    PRE_TOPC.isOpen GX (Int GX K) := by
  unfold Int
  have hcl : PRE_TOPC.isClosed GX (PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted K)) :=
    (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX _)).2 hGX PRE_TOPC.Cl_idempotent
  exact hcl

/-- Mizar `TOPS_1:22`: `x in Int K iff ex open Q, Q c= K & x in Q`. -/
theorem th22 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K x : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) :
    x ∈ Int GX K ↔ ∃ Q, Q ⊆ GX.carrier ∧ PRE_TOPC.isOpen GX Q ∧ Q ⊆ K ∧ x ∈ Q := by
  constructor
  · intro hx
    exact ⟨Int GX K, Int_isSubset GX K, Int_isOpen hGX K, th16 hK, hx⟩
  · rintro ⟨Q, hQ, hQop, hQK, hxQ⟩
    have hQeq : Int GX Q = Q := by
      unfold Int
      rw [(PRE_TOPC.th23 hQ).1 hQop, PRE_TOPC.th3 hQ]
    exact th19 hQK x (hQeq.symm ▸ hxQ)

/-- Mizar `TOPS_1:23`: `(R is open -> Int R = R) & (Int P = P -> P is open)`. -/
theorem th23 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) :
    (PRE_TOPC.isOpen GX R → Int GX R = R) ∧ (Int GX R = R → PRE_TOPC.isOpen GX R) := by
  constructor
  · intro hRop
    unfold Int
    rw [(PRE_TOPC.th23 hR).1 hRop, PRE_TOPC.th3 hR]
  · intro heq
    rw [← heq]
    exact Int_isOpen hGX R

/-- Mizar `TOPS_1:24`: `S is open & S c= T -> S c= Int T`. -/
theorem th24 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {S T : TarskiSet.{u}}
    (hS : S ⊆ GX.carrier) (hSop : PRE_TOPC.isOpen GX S) (hST : S ⊆ T) :
    S ⊆ Int GX T := by
  rw [← (th23 hGX hS).1 hSop]
  exact th19 hST

/-- Mizar `TOPS_1:25`: `P is open iff forall x, x in P iff ex open Q, Q c= P & x in Q`. -/
theorem th25 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) :
    PRE_TOPC.isOpen GX P ↔
    ∀ x, x ∈ P ↔ ∃ Q, Q ⊆ GX.carrier ∧ PRE_TOPC.isOpen GX Q ∧ Q ⊆ P ∧ x ∈ Q := by
  constructor
  · intro hPop x
    rw [← th22 hGX hP, (th23 hGX hP).1 hPop]
  · intro hall
    apply (th23 hGX hP).2
    apply TARSKI.extensionality; intro x
    rw [th22 hGX hP]
    exact (hall x).symm

/-- Mizar `TOPS_1:26`: `Cl Int T = Cl Int Cl Int T`. -/
theorem th26 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {T : TarskiSet.{u}} :
    PRE_TOPC.Cl GX (Int GX T) = PRE_TOPC.Cl GX (Int GX (PRE_TOPC.Cl GX (Int GX T))) := by
  apply subset_antisymm
  · apply PRE_TOPC.th19
    apply th24 hGX (Int_isSubset GX T) (Int_isOpen hGX T)
    exact PRE_TOPC.th18 (Int_isSubset GX T)
  · have h1 : Int GX (PRE_TOPC.Cl GX (Int GX T)) ⊆ PRE_TOPC.Cl GX (Int GX T) :=
      th16 (PRE_TOPC.Cl_isSubset GX _)
    have h2 := PRE_TOPC.th19 (T := GX) h1
    rw [PRE_TOPC.Cl_idempotent] at h2
    exact h2

/-- Mizar `TOPS_1:27`: `R is open -> Cl Int Cl R = Cl R`. -/
theorem th27 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hRop : PRE_TOPC.isOpen GX R) :
    PRE_TOPC.Cl GX (Int GX (PRE_TOPC.Cl GX R)) = PRE_TOPC.Cl GX R := by
  have h := th26 hGX (T := R)
  rw [(th23 hGX hR).1 hRop] at h
  exact h.symm

-- ============================================================================
-- Frontier / Boundary `Fr R` (Def2, Th28–Th43)
-- ============================================================================

/-- Mizar `TOPS_1:def 2`: `Fr R = Cl R /\ Cl R`` (frontier/boundary). -/
noncomputable def Fr (GX : TopStruct.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  PRE_TOPC.Cl GX R ∩ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted R)

theorem Fr_isSubset (GX : TopStruct.{u}) (R : TarskiSet.{u}) :
    Fr GX R ⊆ GX.carrier :=
  fun x hx => PRE_TOPC.Cl_isSubset GX R x ((XBOOLE_0.def4 _ _ x).mp hx).1

theorem Fr_isClosed {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) (R : TarskiSet.{u}) :
    PRE_TOPC.isClosed GX (Fr GX R) := by
  apply th8 hGX
  · exact (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX R)).2 hGX PRE_TOPC.Cl_idempotent
  · exact (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX _)).2 hGX PRE_TOPC.Cl_idempotent

/-- Mizar `TOPS_1:28`: `p in Fr R iff forall open S with p in S, R meets S & R` meets S`. -/
theorem th28 {GX : TopStruct.{u}} {R p : TarskiSet.{u}} (hp : p ∈ GX.carrier) :
    p ∈ Fr GX R ↔
    ∀ S, S ⊆ GX.carrier → PRE_TOPC.isOpen GX S → p ∈ S →
      ¬ XBOOLE_0.misses R S ∧ ¬ XBOOLE_0.misses (PRE_TOPC.compl GX.toOneSorted R) S := by
  unfold Fr
  rw [XBOOLE_0.def4, PRE_TOPC.def7 hp, PRE_TOPC.def7 hp]
  exact ⟨fun ⟨h1, h2⟩ S hS hSop hpS => ⟨h1 S hS hSop hpS, h2 S hS hSop hpS⟩,
         fun h => ⟨fun S hS hSop hpS => (h S hS hSop hpS).1,
                   fun S hS hSop hpS => (h S hS hSop hpS).2⟩⟩

/-- Mizar `TOPS_1:29`: `Fr T = Fr T``. -/
theorem th29 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Fr GX T = Fr GX (PRE_TOPC.compl GX.toOneSorted T) := by
  unfold Fr
  rw [PRE_TOPC.th3 hT, XBOOLE_0.inter_comm]

/-- Mizar `TOPS_1:30`: `Fr T = Cl(T`) /\ T \/ (Cl T \ T)`. -/
theorem th30 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Fr GX T = (PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted T) ∩ T) ∪ XBOOLE_0.sdiffSet (PRE_TOPC.Cl GX T) T := by
  apply TARSKI.extensionality; intro x
  unfold Fr
  rw [XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff]
  constructor
  · rintro ⟨hxCl, hxClC⟩
    by_cases hxT : x ∈ T
    · exact Or.inl ⟨hxClC, hxT⟩
    · exact Or.inr ⟨hxCl, hxT⟩
  · rintro (⟨hxClC, hxT⟩ | ⟨hxCl, hnxT⟩)
    · exact ⟨PRE_TOPC.th18 hT x hxT, hxClC⟩
    · have hxCar : x ∈ GX.carrier := PRE_TOPC.Cl_isSubset GX T x hxCl
      exact ⟨hxCl, PRE_TOPC.th18 (compl_sub GX T) x (compl_iff.mpr ⟨hxCar, hnxT⟩)⟩

/-- Mizar `TOPS_1:31`: `Cl T = T \/ Fr T`. -/
theorem th31 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    PRE_TOPC.Cl GX T = T ∪ Fr GX T := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def3]
  unfold Fr
  rw [XBOOLE_0.def4]
  constructor
  · intro hxCl
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · have hxCar : x ∈ GX.carrier := PRE_TOPC.Cl_isSubset GX T x hxCl
      exact Or.inr ⟨hxCl, PRE_TOPC.th18 (compl_sub GX T) x (compl_iff.mpr ⟨hxCar, hxT⟩)⟩
  · rintro (hxT | ⟨hxCl, _⟩)
    · exact PRE_TOPC.th18 hT x hxT
    · exact hxCl

/-- Mizar `TOPS_1:32`: `Fr (K /\ L) c= Fr K \/ Fr L`. -/
theorem th32 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K L : TarskiSet.{u}} :
    Fr GX (K ∩ L) ⊆ Fr GX K ∪ Fr GX L := by
  intro x hx
  unfold Fr at hx ⊢
  rw [XBOOLE_0.def4] at hx
  rw [compl_inter, PRE_TOPC.th20 hGX, XBOOLE_0.def3] at hx
  have h1 := PRE_TOPC.th21 (T := GX) (A := K) (B := L) x hx.1
  have h1' := (XBOOLE_0.def4 _ _ x).mp h1
  rw [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def4]
  rcases hx.2 with hKc | hLc
  · exact Or.inl ⟨h1'.1, hKc⟩
  · exact Or.inr ⟨h1'.2, hLc⟩

/-- Mizar `TOPS_1:33`: `Fr (K \/ L) c= Fr K \/ Fr L`. -/
theorem th33 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K L : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) (hL : L ⊆ GX.carrier) :
    Fr GX (K ∪ L) ⊆ Fr GX K ∪ Fr GX L := by
  have hKL : K ∪ L ⊆ GX.carrier := fun x hx =>
    ((XBOOLE_0.def3 K L x).mp hx).elim (hK x) (hL x)
  rw [th29 hKL, compl_union, th29 hK, th29 hL]
  exact th32 hGX

/-- Mizar `TOPS_1:34`: `Fr (Fr T) c= Fr T`. -/
theorem th34 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {T : TarskiSet.{u}} :
    Fr GX (Fr GX T) ⊆ Fr GX T := by
  intro x hx
  have h1 := ((XBOOLE_0.def4 _ _ x).mp hx).1
  rw [(PRE_TOPC.th22 (Fr_isSubset GX T)).1 (Fr_isClosed hGX T)] at h1
  exact h1

/-- Mizar `TOPS_1:35`: `R is closed -> Fr R c= R`. -/
theorem th35 {GX : TopStruct.{u}} {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hRcl : PRE_TOPC.isClosed GX R) :
    Fr GX R ⊆ R := by
  intro x hx
  have h1 := ((XBOOLE_0.def4 _ _ x).mp hx).1
  rw [(PRE_TOPC.th22 hR).1 hRcl] at h1
  exact h1

/-- Mizar `TOPS_1:36`: `Fr K \/ Fr L = Fr(K \/ L) \/ Fr(K /\ L) \/ (Fr K /\ Fr L)`. -/
theorem th36 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K L : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) (hL : L ⊆ GX.carrier) :
    Fr GX K ∪ Fr GX L = (Fr GX (K ∪ L) ∪ Fr GX (K ∩ L)) ∪ (Fr GX K ∩ Fr GX L) := by
  apply subset_antisymm
  · intro x hx
    rw [XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def4]
    by_cases hboth : x ∈ Fr GX K ∧ x ∈ Fr GX L
    · exact Or.inr hboth
    · left
      rcases (XBOOLE_0.def3 _ _ x).mp hx with hxK | hxL
      · have hnxL : x ∉ Fr GX L := fun h => hboth ⟨hxK, h⟩
        have hxCar : x ∈ GX.carrier := Fr_isSubset GX K x hxK
        have hxK' := (XBOOLE_0.def4 _ _ x).mp hxK
        by_cases hxClL : x ∈ PRE_TOPC.Cl GX L
        · right
          have hxIntL : x ∈ Int GX L := by
            refine compl_iff.mpr ⟨hxCar, fun h => hnxL ((XBOOLE_0.def4 _ _ x).mpr ⟨hxClL, h⟩)⟩
          have h1 : x ∈ PRE_TOPC.Cl GX (K ∩ L) := by
            have hmem : x ∈ Int GX L ∩ PRE_TOPC.Cl GX K :=
              (XBOOLE_0.def4 _ _ x).mpr ⟨hxIntL, hxK'.1⟩
            have hsub := th13 hGX (Int_isSubset GX L) (Int_isOpen hGX L) (K := K) x hmem
            exact PRE_TOPC.th19 (fun z hz => by
              have hz' := (XBOOLE_0.def4 _ _ z).mp hz
              exact (XBOOLE_0.def4 K L z).mpr ⟨hz'.2, th16 hL z hz'.1⟩) x hsub
          have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted (K ∩ L)) := by
            rw [compl_inter, PRE_TOPC.th20 hGX]
            exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxK'.2)
          exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩
        · left
          have h1 : x ∈ PRE_TOPC.Cl GX (K ∪ L) := by
            rw [PRE_TOPC.th20 hGX]
            exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxK'.1)
          have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted (K ∪ L)) := by
            rw [compl_union]
            have hQop : PRE_TOPC.isOpen GX (PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX L)) :=
              (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX L)).2 hGX PRE_TOPC.Cl_idempotent
            have hmem : x ∈ PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX L) ∩
                PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted K) :=
              (XBOOLE_0.def4 _ _ x).mpr ⟨compl_iff.mpr ⟨hxCar, hxClL⟩, hxK'.2⟩
            have hsub := th13 hGX (compl_sub GX _) hQop x hmem
            exact PRE_TOPC.th19 (fun z hz => by
              have hz' := (XBOOLE_0.def4 _ _ z).mp hz
              have hznL : z ∈ PRE_TOPC.compl GX.toOneSorted L :=
                compl_mono (PRE_TOPC.th18 hL) z hz'.1
              exact (XBOOLE_0.def4 _ _ z).mpr ⟨hz'.2, hznL⟩) x hsub
          exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩
      · have hnxK : x ∉ Fr GX K := fun h => hboth ⟨h, hxL⟩
        have hxCar : x ∈ GX.carrier := Fr_isSubset GX L x hxL
        have hxL' := (XBOOLE_0.def4 _ _ x).mp hxL
        by_cases hxClK : x ∈ PRE_TOPC.Cl GX K
        · right
          have hxIntK : x ∈ Int GX K := by
            refine compl_iff.mpr ⟨hxCar, fun h => hnxK ((XBOOLE_0.def4 _ _ x).mpr ⟨hxClK, h⟩)⟩
          have h1 : x ∈ PRE_TOPC.Cl GX (K ∩ L) := by
            have hmem : x ∈ Int GX K ∩ PRE_TOPC.Cl GX L :=
              (XBOOLE_0.def4 _ _ x).mpr ⟨hxIntK, hxL'.1⟩
            have hsub := th13 hGX (Int_isSubset GX K) (Int_isOpen hGX K) (K := L) x hmem
            exact PRE_TOPC.th19 (fun z hz => by
              have hz' := (XBOOLE_0.def4 _ _ z).mp hz
              exact (XBOOLE_0.def4 K L z).mpr ⟨th16 hK z hz'.1, hz'.2⟩) x hsub
          have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted (K ∩ L)) := by
            rw [compl_inter, PRE_TOPC.th20 hGX]
            exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hxL'.2)
          exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩
        · left
          have h1 : x ∈ PRE_TOPC.Cl GX (K ∪ L) := by
            rw [PRE_TOPC.th20 hGX]
            exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hxL'.1)
          have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted (K ∪ L)) := by
            rw [compl_union]
            have hQop : PRE_TOPC.isOpen GX (PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX K)) :=
              (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX K)).2 hGX PRE_TOPC.Cl_idempotent
            have hmem : x ∈ PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX K) ∩
                PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted L) :=
              (XBOOLE_0.def4 _ _ x).mpr ⟨compl_iff.mpr ⟨hxCar, hxClK⟩, hxL'.2⟩
            have hsub := th13 hGX (compl_sub GX _) hQop x hmem
            exact PRE_TOPC.th19 (fun z hz => by
              have hz' := (XBOOLE_0.def4 _ _ z).mp hz
              have hznK : z ∈ PRE_TOPC.compl GX.toOneSorted K :=
                compl_mono (PRE_TOPC.th18 hK) z hz'.1
              exact (XBOOLE_0.def4 _ _ z).mpr ⟨hznK, hz'.2⟩) x hsub
          exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · rcases (XBOOLE_0.def3 _ _ x).mp h1 with hU | hI
      · exact th33 hGX hK hL x hU
      · exact th32 hGX x hI
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def4 _ _ x).mp h2).1)

/-- Mizar `TOPS_1:37`: `Fr Int T c= Fr T`. -/
theorem th37 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Fr GX (Int GX T) ⊆ Fr GX T := by
  intro x hx
  unfold Fr at hx ⊢
  have hx' := (XBOOLE_0.def4 _ _ x).mp hx
  have h1 : x ∈ PRE_TOPC.Cl GX T := PRE_TOPC.th19 (th16 hT) x hx'.1
  have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted T) := by
    have hEq : PRE_TOPC.compl GX.toOneSorted (Int GX T) =
        PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted T) := by
      unfold Int; exact PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset GX _)
    have hx2 := hx'.2
    rw [hEq, PRE_TOPC.Cl_idempotent] at hx2
    exact hx2
  exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩

/-- Mizar `TOPS_1:38`: `Fr Cl T c= Fr T`. -/
theorem th38 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Fr GX (PRE_TOPC.Cl GX T) ⊆ Fr GX T := by
  intro x hx
  unfold Fr at hx ⊢
  have hx' := (XBOOLE_0.def4 _ _ x).mp hx
  have h1 : x ∈ PRE_TOPC.Cl GX T := by
    have hx1 := hx'.1; rw [PRE_TOPC.Cl_idempotent] at hx1; exact hx1
  have h2 : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted T) :=
    PRE_TOPC.th19 (compl_mono (PRE_TOPC.th18 hT)) x hx'.2
  exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, h2⟩

/-- Mizar `TOPS_1:39`: `Int T misses Fr T`. -/
theorem th39 {GX : TopStruct.{u}} {T : TarskiSet.{u}} :
    XBOOLE_0.misses (Int GX T) (Fr GX T) := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
  refine ⟨fun ⟨hInt, hFr⟩ => ?_, False.elim⟩
  exact (compl_iff.mp hInt).2 ((XBOOLE_0.def4 _ _ x).mp hFr).2

/-- Mizar `TOPS_1:40`: `Int T = T \ Fr T`. -/
theorem th40 {GX : TopStruct.{u}} {T : TarskiSet.{u}} (hT : T ⊆ GX.carrier) :
    Int GX T = XBOOLE_0.sdiffSet T (Fr GX T) := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.sdiffSet_iff]
  unfold Int Fr
  rw [compl_iff, XBOOLE_0.def4]
  constructor
  · rintro ⟨hxCar, hnxClC⟩
    have hxT : x ∈ T := Classical.byContradiction fun hnxT =>
      hnxClC (PRE_TOPC.th18 (compl_sub GX T) x (compl_iff.mpr ⟨hxCar, hnxT⟩))
    exact ⟨hxT, fun h => hnxClC h.2⟩
  · rintro ⟨hxT, hnot⟩
    exact ⟨hT x hxT, fun h => hnot ⟨PRE_TOPC.th18 hT x hxT, h⟩⟩

/-- Mizar `TOPS_1:41`: `Fr Fr Fr K = Fr Fr K`. -/
theorem th41 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {K : TarskiSet.{u}} :
    Fr GX (Fr GX (Fr GX K)) = Fr GX (Fr GX K) := by
  apply subset_antisymm (th34 hGX)
  intro x hx
  have h1 : x ∈ PRE_TOPC.Cl GX (Fr GX (Fr GX K)) := PRE_TOPC.th18 (Fr_isSubset GX _) x hx
  have hxFrK : x ∈ Fr GX K := th34 hGX x hx
  have hxCar : x ∈ GX.carrier := Fr_isSubset GX K x hxFrK
  have hIntFr : Int GX (Fr GX (Fr GX K)) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hz => ?_, False.elim⟩
    have hzFrFr : z ∈ Fr GX (Fr GX K) := th16 (Fr_isSubset GX _) z hz
    have hzFrK : z ∈ Fr GX K := th34 hGX z hzFrFr
    have hzIntFrK : z ∈ Int GX (Fr GX K) := th19 (th34 hGX) z hz
    have hdisj : z ∈ Int GX (Fr GX K) ∩ Fr GX (Fr GX K) :=
      (XBOOLE_0.def4 _ _ z).mpr ⟨hzIntFrK, hzFrFr⟩
    rw [th39] at hdisj
    exact (XBOOLE_0.empty_iff z).mp hdisj
  have hClC : PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted (Fr GX (Fr GX K))) = GX.carrier := by
    have h := congrArg (PRE_TOPC.compl GX.toOneSorted) hIntFr
    unfold Int at h
    rw [PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset GX _), compl_empty] at h
    exact h
  exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, hClC.symm ▸ hxCar⟩

/-- Mizar `TOPS_1:42`: `P is open iff Fr P = Cl P \ P`. -/
theorem th42 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) :
    PRE_TOPC.isOpen GX P ↔ Fr GX P = XBOOLE_0.sdiffSet (PRE_TOPC.Cl GX P) P := by
  constructor
  · intro hPop
    unfold Fr
    rw [(PRE_TOPC.th23 hP).1 hPop]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, compl_iff, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, PRE_TOPC.Cl_isSubset GX P x h1, h2⟩⟩
  · intro heq
    apply (th23 hGX hP).2
    rw [th40 hP, heq]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => h.2 hx⟩⟩

/-- Mizar `TOPS_1:43`: `P is closed iff Fr P = P \ Int P`. -/
theorem th43 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) :
    PRE_TOPC.isClosed GX P ↔ Fr GX P = XBOOLE_0.sdiffSet P (Int GX P) := by
  constructor
  · intro hPcl
    unfold Fr Int
    rw [(PRE_TOPC.th22 hP).1 hPcl]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff, compl_iff]
    constructor
    · rintro ⟨hxP, hxClC⟩
      exact ⟨hxP, fun h => h.2 hxClC⟩
    · rintro ⟨hxP, hnot⟩
      exact ⟨hxP, Classical.byContradiction fun h => hnot ⟨hP x hxP, h⟩⟩
  · intro heq
    apply (PRE_TOPC.th22 hP).2 hGX
    rw [th31 hP, heq]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun h => h.elim id (fun h2 => h2.1), Or.inl⟩

-- ============================================================================
-- Dense, Boundary, and Nowhere Dense Subsets (Def3–Def5, Th44–Th60)
-- ============================================================================

/-- Mizar `TOPS_1:def 3`: `R is dense` iff `Cl R = [#] GX`. -/
def isDense (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  PRE_TOPC.Cl GX R = GX.carrier

/-- Mizar `TOPS_1:44`: superset of a dense subset is dense. -/
theorem th44 {GX : TopStruct.{u}} {R S : TarskiSet.{u}}
    (hR : isDense GX R) (hRS : R ⊆ S) :
    isDense GX S :=
  subset_antisymm (PRE_TOPC.Cl_isSubset GX S) (hR ▸ PRE_TOPC.th19 hRS)

/-- Mizar `TOPS_1:45`: `P is dense iff forall nonempty open Q, P meets Q`. -/
theorem th45 {GX : TopStruct.{u}} (_hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}} :
    isDense GX P ↔
    ∀ Q, Q ⊆ GX.carrier → Q ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isOpen GX Q →
      ¬ XBOOLE_0.misses P Q := by
  constructor
  · intro hPd Q hQ hQne hQop
    have hex : ∃ p, p ∈ Q := Classical.byContradiction fun h => hQne (XBOOLE_0.empty_eq h)
    rcases hex with ⟨p, hpQ⟩
    have hpCl : p ∈ PRE_TOPC.Cl GX P := hPd.symm ▸ hQ p hpQ
    exact (PRE_TOPC.def7 (hQ p hpQ)).mp hpCl Q hQ hQop hpQ
  · intro hall
    apply subset_antisymm (PRE_TOPC.Cl_isSubset GX P)
    intro p hp
    apply (PRE_TOPC.def7 hp).mpr
    intro Q hQ hQop hpQ
    have hQne : Q ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff p).mp (h ▸ hpQ)
    exact hall Q hQ hQne hQop

/-- Mizar `TOPS_1:46`: `P is dense & Q is open -> Cl Q = Cl (Q /\ P)`. -/
theorem th46 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPd : isDense GX P) (hQop : PRE_TOPC.isOpen GX Q) :
    PRE_TOPC.Cl GX Q = PRE_TOPC.Cl GX (Q ∩ P) := by
  rw [← th14 hGX hQ hP hQop, hPd]
  have hQeq : Q ∩ GX.carrier = Q := XBOOLE_1.th28 hQ
  rw [hQeq]

/-- Mizar `TOPS_1:47`: `P is dense & Q is dense & Q is open -> P /\ Q is dense`. -/
theorem th47 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPd : isDense GX P) (hQd : isDense GX Q) (hQop : PRE_TOPC.isOpen GX Q) :
    isDense GX (P ∩ Q) := by
  unfold isDense
  rw [XBOOLE_0.inter_comm, ← th46 hGX hP hQ hPd hQop]
  exact hQd

/-- Mizar `TOPS_1:def 4`: `R is boundary` iff `R` is dense`. -/
def isBoundary (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  isDense GX (PRE_TOPC.compl GX.toOneSorted R)

/-- Mizar `TOPS_1:48`: `R is boundary iff Int R = {}`. -/
theorem th48 {GX : TopStruct.{u}} {R : TarskiSet.{u}} :
    isBoundary GX R ↔ Int GX R = (∅ : TarskiSet.{u}) := by
  unfold isBoundary isDense Int
  constructor
  · intro h; rw [h, compl_carrier]
  · intro h
    have h' := congrArg (PRE_TOPC.compl GX.toOneSorted) h
    rw [PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset GX _), compl_empty] at h'
    exact h'

/-- Mizar `TOPS_1:49`: `P is boundary & Q is boundary & Q is closed -> P \/ Q is boundary`. -/
theorem th49 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hPb : isBoundary GX P) (hQb : isBoundary GX Q) (hQcl : PRE_TOPC.isClosed GX Q) :
    isBoundary GX (P ∪ Q) := by
  unfold isBoundary
  rw [compl_union]
  exact th47 hGX (compl_sub GX P) (compl_sub GX Q) hPb hQb hQcl

/-- Mizar `TOPS_1:50`: `P is boundary iff forall open Q c= P, Q = {}`. -/
theorem th50 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) :
    isBoundary GX P ↔
    ∀ Q, Q ⊆ GX.carrier → Q ⊆ P → PRE_TOPC.isOpen GX Q → Q = (∅ : TarskiSet.{u}) := by
  rw [th48]
  constructor
  · intro hInt Q hQ hQP hQop
    have hsub : Q ⊆ Int GX P := th24 hGX hQ hQop hQP
    rw [hInt] at hsub
    exact subset_antisymm hsub (XBOOLE_1.th2 (X := Q))
  · intro hall
    exact hall (Int GX P) (Int_isSubset GX P) (th16 hP) (Int_isOpen hGX P)

/-- Mizar `TOPS_1:51`: for closed `P`, `P` is boundary iff every nonempty open `Q` contains a nonempty open `G` disjoint from `P`. -/
theorem th51 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hPcl : PRE_TOPC.isClosed GX P) :
    isBoundary GX P ↔
    ∀ Q, Q ⊆ GX.carrier → Q ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isOpen GX Q →
      ∃ G, G ⊆ GX.carrier ∧ G ⊆ Q ∧ G ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isOpen GX G ∧ XBOOLE_0.misses P G := by
  constructor
  · intro hPb Q hQ hQne hQop
    have hmeet : ¬ XBOOLE_0.misses (PRE_TOPC.compl GX.toOneSorted P) Q :=
      (th45 hGX).mp hPb Q hQ hQne hQop
    refine ⟨Q ∩ PRE_TOPC.compl GX.toOneSorted P,
      fun x hx => hQ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
      fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1, ?_, ?_, ?_⟩
    · intro hem
      apply hmeet
      unfold XBOOLE_0.misses
      rw [XBOOLE_0.inter_comm]
      exact hem
    · exact th11 hGX hQ (compl_sub GX P) hQop hPcl
    · apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def4, compl_iff, XBOOLE_0.empty_iff]
      exact ⟨fun ⟨hxP, _, _, hnxP⟩ => hnxP hxP, False.elim⟩
  · intro hall
    apply (th50 hGX hP).mpr
    intro Q hQ hQP hQop
    exact Classical.byContradiction fun hQne => by
      rcases hall Q hQ hQne hQop with ⟨G, _, hGQ, hGne, _, hdisj⟩
      have hex : ∃ x, x ∈ G := Classical.byContradiction fun h => hGne (XBOOLE_0.empty_eq h)
      rcases hex with ⟨x, hxG⟩
      have hxP : x ∈ P := hQP x (hGQ x hxG)
      have hmem : x ∈ P ∩ G := (XBOOLE_0.def4 P G x).mpr ⟨hxP, hxG⟩
      rw [hdisj] at hmem
      exact (XBOOLE_0.empty_iff x).mp hmem

/-- Mizar `TOPS_1:52`: `R is boundary iff R c= Fr R`. -/
theorem th52 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier) :
    isBoundary GX R ↔ R ⊆ Fr GX R := by
  rw [th48]
  constructor
  · intro hInt x hxR
    exact Classical.byContradiction fun hnxFr => by
      have hxInt : x ∈ Int GX R := by
        rw [th40 hR]
        exact (XBOOLE_0.sdiffSet_iff R (Fr GX R) x).mpr ⟨hxR, hnxFr⟩
      rw [hInt] at hxInt
      exact (XBOOLE_0.empty_iff x).mp hxInt
  · intro hsub
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hxInt => ?_, False.elim⟩
    have hxR : x ∈ R := th16 hR x hxInt
    have hxFr : x ∈ Fr GX R := hsub x hxR
    have hmem : x ∈ Int GX R ∩ Fr GX R := (XBOOLE_0.def4 _ _ x).mpr ⟨hxInt, hxFr⟩
    rw [th39] at hmem
    exact (XBOOLE_0.empty_iff x).mp hmem

/-- Mizar `TOPS_1:def 5`: `R is nowhere_dense` iff `Cl R is boundary`. -/
def isNowhereDense (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  isBoundary GX (PRE_TOPC.Cl GX R)

/-- Mizar `TOPS_1:53`: union of two nowhere dense subsets is nowhere dense. -/
theorem th53 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : isNowhereDense GX P) (hQ : isNowhereDense GX Q) :
    isNowhereDense GX (P ∪ Q) := by
  unfold isNowhereDense
  rw [PRE_TOPC.th20 hGX]
  exact th49 hGX hP hQ
    ((PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX Q)).2 hGX PRE_TOPC.Cl_idempotent)

/-- Mizar `TOPS_1:54`: `R is nowhere_dense -> R` is dense`. -/
theorem th54 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier)
    (hnd : isNowhereDense GX R) :
    isDense GX (PRE_TOPC.compl GX.toOneSorted R) :=
  th44 hnd (compl_mono (PRE_TOPC.th18 hR))

/-- Mizar `TOPS_1:55`: `R is nowhere_dense -> R is boundary`. -/
theorem th55 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier)
    (hnd : isNowhereDense GX R) :
    isBoundary GX R :=
  th54 hR hnd

/-- Mizar `TOPS_1:56`: `S is boundary & S is closed -> S is nowhere_dense`. -/
theorem th56 {GX : TopStruct.{u}} {S : TarskiSet.{u}} (hS : S ⊆ GX.carrier)
    (hSb : isBoundary GX S) (hScl : PRE_TOPC.isClosed GX S) :
    isNowhereDense GX S := by
  unfold isNowhereDense
  rw [(PRE_TOPC.th22 hS).1 hScl]
  exact hSb

/-- Mizar `TOPS_1:57`: for closed `R`, `R is nowhere_dense iff R = Fr R`. -/
theorem th57 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier)
    (hRcl : PRE_TOPC.isClosed GX R) :
    isNowhereDense GX R ↔ R = Fr GX R := by
  constructor
  · intro hnd
    exact subset_antisymm ((th52 hR).mp (th55 hR hnd)) (th35 hR hRcl)
  · intro heq
    exact th56 hR ((th52 hR).mpr (heq ▸ TARSKI.subset_refl R)) hRcl

/-- Mizar `TOPS_1:58`: `P is open -> Fr P is nowhere_dense`. -/
theorem th58 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hPop : PRE_TOPC.isOpen GX P) :
    isNowhereDense GX (Fr GX P) := by
  apply th56 (Fr_isSubset GX P) _ (Fr_isClosed hGX P)
  rw [th48]
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.empty_iff]
  refine ⟨fun hxInt => ?_, False.elim⟩
  have hxFr : x ∈ Fr GX P := th16 (Fr_isSubset GX P) x hxInt
  have hxCl : x ∈ PRE_TOPC.Cl GX P := ((XBOOLE_0.def4 _ _ x).mp hxFr).1
  have hmeet := (PRE_TOPC.def7 (Fr_isSubset GX P x hxFr)).mp hxCl
    (Int GX (Fr GX P)) (Int_isSubset GX _) (Int_isOpen hGX _) hxInt
  apply hmeet
  apply TARSKI.extensionality; intro z
  rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
  refine ⟨fun ⟨hzP, hzInt⟩ => ?_, False.elim⟩
  have hzFr : z ∈ Fr GX P := th16 (Fr_isSubset GX P) z hzInt
  rw [(th42 hGX hP).mp hPop] at hzFr
  exact ((XBOOLE_0.sdiffSet_iff _ _ z).mp hzFr).2 hzP

/-- Mizar `TOPS_1:59`: `P is closed -> Fr P is nowhere_dense`. -/
theorem th59 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hPcl : PRE_TOPC.isClosed GX P) :
    isNowhereDense GX (Fr GX P) := by
  rw [th29 hP]
  exact th58 hGX (compl_sub GX P) hPcl

/-- Mizar `TOPS_1:60`: `P is open & P is nowhere_dense -> P = {}`. -/
theorem th60 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hPop : PRE_TOPC.isOpen GX P) (hPnd : isNowhereDense GX P) :
    P = (∅ : TarskiSet.{u}) :=
  (th50 hGX hP).mp (th55 hP hPnd) P hP (TARSKI.subset_refl P) hPop

-- ============================================================================
-- Condensed, Closed-Condensed, and Open-Condensed Subsets (Def6–Def8, Th61–Th71)
-- ============================================================================

/-- Mizar `TOPS_1:def 6`: `R is condensed` iff `Int Cl R c= R & R c= Cl Int R`. -/
def isCondensed (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  Int GX (PRE_TOPC.Cl GX R) ⊆ R ∧ R ⊆ PRE_TOPC.Cl GX (Int GX R)

/-- Mizar `TOPS_1:def 7`: `R is closed_condensed` iff `R = Cl Int R`. -/
def isClosedCondensed (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  R = PRE_TOPC.Cl GX (Int GX R)

/-- Mizar `TOPS_1:def 8`: `R is open_condensed` iff `R = Int Cl R`. -/
def isOpenCondensed (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop :=
  R = Int GX (PRE_TOPC.Cl GX R)

/-- Mizar `TOPS_1:61`: `R is open_condensed iff R` is closed_condensed`. -/
theorem th61 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier) :
    isOpenCondensed GX R ↔ isClosedCondensed GX (PRE_TOPC.compl GX.toOneSorted R) := by
  unfold isOpenCondensed isClosedCondensed Int
  rw [PRE_TOPC.th3 hR]
  constructor
  · intro h
    have h' := congrArg (PRE_TOPC.compl GX.toOneSorted) h
    rw [PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset GX _)] at h'
    exact h'
  · intro h
    have h' := congrArg (PRE_TOPC.compl GX.toOneSorted) h
    rw [PRE_TOPC.th3 hR] at h'
    exact h'

/-- Mizar `TOPS_1:62`: `R is closed_condensed -> Fr Int R = Fr R`. -/
theorem th62 {GX : TopStruct.{u}} {R : TarskiSet.{u}} (hR : R ⊆ GX.carrier)
    (hcc : isClosedCondensed GX R) :
    Fr GX (Int GX R) = Fr GX R := by
  apply subset_antisymm (th37 hR)
  have h1 := th38 (T := Int GX R) (Int_isSubset GX R)
  rw [← hcc] at h1
  exact h1

/-- Mizar `TOPS_1:63`: `R is closed_condensed -> Fr R c= Cl Int R`. -/
theorem th63 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hcc : isClosedCondensed GX R) :
    Fr GX R ⊆ PRE_TOPC.Cl GX (Int GX R) := by
  rw [← hcc]
  have hRcl : PRE_TOPC.isClosed GX R := by
    rw [hcc]
    exact (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX _)).2 hGX PRE_TOPC.Cl_idempotent
  exact th35 hR hRcl

/-- Mizar `TOPS_1:64`: `R is open_condensed -> Fr R = Fr Cl R & Fr Cl R = Cl R \ R`. -/
theorem th64 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hoc : isOpenCondensed GX R) :
    Fr GX R = Fr GX (PRE_TOPC.Cl GX R) ∧ Fr GX (PRE_TOPC.Cl GX R) = XBOOLE_0.sdiffSet (PRE_TOPC.Cl GX R) R := by
  have h1 : Fr GX R = Fr GX (PRE_TOPC.Cl GX R) := by
    apply subset_antisymm _ (th38 hR)
    have hsub := th37 (T := PRE_TOPC.Cl GX R) (PRE_TOPC.Cl_isSubset GX R)
    rw [← hoc] at hsub
    exact hsub
  have hRop : PRE_TOPC.isOpen GX R := by
    rw [hoc]; exact Int_isOpen hGX _
  exact ⟨h1, h1.symm.trans ((th42 hGX hR).mp hRop)⟩

/-- Mizar `TOPS_1:65`: for clopen `R`, `R is closed_condensed iff R is open_condensed`. -/
theorem th65 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hRop : PRE_TOPC.isOpen GX R) (hRcl : PRE_TOPC.isClosed GX R) :
    isClosedCondensed GX R ↔ isOpenCondensed GX R := by
  unfold isClosedCondensed isOpenCondensed
  rw [(th23 hGX hR).1 hRop, (PRE_TOPC.th22 hR).1 hRcl, (th23 hGX hR).1 hRop]

/-- Mizar `TOPS_1:66`: `(R is closed & R is condensed -> R is closed_condensed) & (R is closed_condensed -> R is closed & R is condensed)`. -/
theorem th66 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) :
    (PRE_TOPC.isClosed GX R ∧ isCondensed GX R → isClosedCondensed GX R) ∧
    (isClosedCondensed GX R → PRE_TOPC.isClosed GX R ∧ isCondensed GX R) := by
  constructor
  · rintro ⟨hRcl, _, hRsub⟩
    exact subset_antisymm hRsub (th5 hR hRcl (th16 hR))
  · intro hcc
    have hRcl : PRE_TOPC.isClosed GX R := by
      rw [hcc]; exact (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset GX _)).2 hGX PRE_TOPC.Cl_idempotent
    refine ⟨hRcl, ?_, hcc ▸ TARSKI.subset_refl R⟩
    rw [(PRE_TOPC.th22 hR).1 hRcl]
    exact th16 hR

/-- Mizar `TOPS_1:67`: `(R is open & R is condensed -> R is open_condensed) & (R is open_condensed -> R is open & R is condensed)`. -/
theorem th67 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) :
    (PRE_TOPC.isOpen GX R ∧ isCondensed GX R → isOpenCondensed GX R) ∧
    (isOpenCondensed GX R → PRE_TOPC.isOpen GX R ∧ isCondensed GX R) := by
  constructor
  · rintro ⟨hRop, hsub, _⟩
    exact subset_antisymm (th24 hGX hR hRop (PRE_TOPC.th18 hR)) hsub
  · intro hoc
    have hRop : PRE_TOPC.isOpen GX R := by
      rw [hoc]; exact Int_isOpen hGX _
    refine ⟨hRop, hoc ▸ TARSKI.subset_refl R, ?_⟩
    rw [(th23 hGX hR).1 hRop]
    exact PRE_TOPC.th18 hR

/-- Mizar `TOPS_1:68`: union of two closed-condensed subsets is closed-condensed. -/
theorem th68 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPcc : isClosedCondensed GX P) (hQcc : isClosedCondensed GX Q) :
    isClosedCondensed GX (P ∪ Q) := by
  have hPcl := ((th66 hGX hP).2 hPcc).1
  have hQcl := ((th66 hGX hQ).2 hQcc).1
  have hPQsub : P ∪ Q ⊆ GX.carrier := fun x hx =>
    ((XBOOLE_0.def3 P Q x).mp hx).elim (hP x) (hQ x)
  apply subset_antisymm
  · have h1 : P ∪ Q = PRE_TOPC.Cl GX (Int GX P ∪ Int GX Q) := by
      rw [PRE_TOPC.th20 hGX, ← hPcc, ← hQcc]
    exact fun x hx => PRE_TOPC.th19 th20 x (h1 ▸ hx)
  · exact th5 hPQsub (th9 hGX hPcl hQcl) (th16 hPQsub)

/-- Mizar `TOPS_1:69`: intersection of two open-condensed subsets is open-condensed. -/
theorem th69 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P Q : TarskiSet.{u}}
    (hP : P ⊆ GX.carrier) (hQ : Q ⊆ GX.carrier)
    (hPoc : isOpenCondensed GX P) (hQoc : isOpenCondensed GX Q) :
    isOpenCondensed GX (P ∩ Q) := by
  have hPQsub : P ∩ Q ⊆ GX.carrier := fun x hx => hP x ((XBOOLE_0.def4 P Q x).mp hx).1
  rw [th61 hPQsub, compl_inter]
  exact th68 hGX (compl_sub GX P) (compl_sub GX Q)
    ((th61 hP).mp hPoc) ((th61 hQ).mp hQoc)

/-- Mizar `TOPS_1:70`: `P is condensed -> Int Fr P = {}`. -/
theorem th70 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {P : TarskiSet.{u}}
    (_hP : P ⊆ GX.carrier) (hPc : isCondensed GX P) :
    Int GX (Fr GX P) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.empty_iff]
  refine ⟨fun hx => ?_, False.elim⟩
  have hsub1 : Int GX (Fr GX P) ⊆ Int GX (PRE_TOPC.Cl GX P) :=
    th19 (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1)
  have hsub2 : Int GX (Fr GX P) ⊆ P :=
    fun z hz => hPc.1 z (hsub1 z hz)
  have hsub3 : Int GX (Fr GX P) ⊆ Int GX P :=
    th24 hGX (Int_isSubset GX _) (Int_isOpen hGX _) hsub2
  have hxIntP : x ∈ Int GX P := hsub3 x hx
  have hxFrP : x ∈ Fr GX P := th16 (Fr_isSubset GX P) x hx
  have hmem : x ∈ Int GX P ∩ Fr GX P := (XBOOLE_0.def4 _ _ x).mpr ⟨hxIntP, hxFrP⟩
  rw [th39] at hmem
  exact (XBOOLE_0.empty_iff x).mp hmem

/-- Mizar `TOPS_1:71`: `R is condensed -> Int R is condensed & Cl R is condensed`. -/
theorem th71 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {R : TarskiSet.{u}}
    (hR : R ⊆ GX.carrier) (hRc : isCondensed GX R) :
    isCondensed GX (Int GX R) ∧ isCondensed GX (PRE_TOPC.Cl GX R) := by
  constructor
  · refine ⟨?_, ?_⟩
    · have h1 : Int GX (PRE_TOPC.Cl GX (Int GX R)) ⊆ Int GX (PRE_TOPC.Cl GX R) :=
        th19 (PRE_TOPC.th19 (th16 hR))
      have h2 : Int GX (PRE_TOPC.Cl GX (Int GX R)) ⊆ R := fun z hz => hRc.1 z (h1 z hz)
      exact th24 hGX (Int_isSubset GX _) (Int_isOpen hGX _) h2
    · rw [Int_idempotent]
      exact PRE_TOPC.th18 (Int_isSubset GX R)
  · refine ⟨?_, ?_⟩
    · rw [PRE_TOPC.Cl_idempotent]
      exact th16 (PRE_TOPC.Cl_isSubset GX R)
    · have h1 : PRE_TOPC.Cl GX R ⊆ PRE_TOPC.Cl GX (PRE_TOPC.Cl GX (Int GX R)) :=
        PRE_TOPC.th19 hRc.2
      rw [PRE_TOPC.Cl_idempotent] at h1
      exact fun z hz =>
        PRE_TOPC.th19 (th19 (PRE_TOPC.th18 hR)) z (h1 z hz)

end TOPS_1
