
/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/orders_3.miz.
Authors: Adam Grabowski (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.RELSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ALTCAT_1
public import MizarCCL.CARD_1
public import MizarCCL.SYSREL

@[expose] public section

universe u

namespace ORDERS_3

theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-- Mizar ORDERS_3:def 1: discrete RelStr. -/
def isDiscrete (P : ORDERS_2.RelStr.{u}) : Prop :=
  P.InternalRel = RELAT_1.id P.carrier

/-- Restriction of a relation to a square. -/
noncomputable def restrict2 (R X : TarskiSet.{u}) : TarskiSet.{u} :=
  R ∩ ZFMISC_1.product X X

/-- Mizar ORDERS_3:def 2: disconnected subset. -/
def isDisconnectedSubset (P : ORDERS_2.RelStr.{u}) (IT : TarskiSet.{u}) : Prop :=
  ∃ A B, A ≠ (∅ : TarskiSet.{u}) ∧ B ≠ (∅ : TarskiSet.{u}) ∧
    IT = A ∪ B ∧ XBOOLE_0.misses A B ∧
    P.InternalRel = restrict2 P.InternalRel A ∪ restrict2 P.InternalRel B

/-- Connected subset. -/
def isConnectedSubset (P : ORDERS_2.RelStr.{u}) (IT : TarskiSet.{u}) : Prop :=
  ¬ isDisconnectedSubset P IT

/-- Mizar ORDERS_3:def 3. -/
def isDisconnected (P : ORDERS_2.RelStr.{u}) : Prop :=
  isDisconnectedSubset P P.carrier

def isConnected (P : ORDERS_2.RelStr.{u}) : Prop :=
  ¬ isDisconnected P



theorem id_relationOf (X : TarskiSet.{u}) : RELSET_1.isRelationOf (RELAT_1.id X) X X := by
  intro p hp
  have hrel : RELAT_1.isRelation (RELAT_1.id X) := RELAT_1.id_isRelation X
  obtain ⟨x, y, rfl⟩ := hrel p hp
  obtain ⟨hx, hxy⟩ := (RELAT_1.def10 X x y).mp hp
  exact ZFMISC_1.th87.mpr ⟨hx, hxy ▸ hx⟩

/-- Discrete poset existence. -/
theorem discrete_poset_exists :
    ∃ P : ORDERS_2.RelStr.{u}, P.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ORDERS_2.isPoset P ∧ isDiscrete P := by
  let A := TARSKI.singleton (∅ : TarskiSet.{u})
  let P : ORDERS_2.RelStr.{u} :=
    { carrier := A, InternalRel := RELAT_1.id A, internalRel_rel := id_relationOf A }
  refine ⟨P, ?_, ?_, rfl⟩
  · intro h
    have hA : A = (∅ : TarskiSet.{u}) := h
    have : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
    rw [hA] at this
    exact not_mem_empty _ this
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (RELAT_1.def10 A x x).mpr ⟨hx, rfl⟩
    · intro x y z _ _ _ hxy hyz
      obtain ⟨hx, e1⟩ := (RELAT_1.def10 A x y).mp hxy
      obtain ⟨_, e2⟩ := (RELAT_1.def10 A y z).mp hyz
      exact (RELAT_1.def10 A x z).mpr ⟨hx, e1.trans e2⟩
    · intro x y _ _ hxy _
      exact ((RELAT_1.def10 A x y).mp hxy).2

/-- Lm1: empty RelStr is discrete. -/
theorem lm1 {P : ORDERS_2.RelStr.{u}} (h : P.carrier = (∅ : TarskiSet.{u})) : isDiscrete P := by
  have hsub : P.InternalRel ⊆ ZFMISC_1.product P.carrier P.carrier := P.internalRel_rel
  have hp0 : ZFMISC_1.product P.carrier P.carrier = (∅ : TarskiSet.{u}) :=
    (ZFMISC_1.th90).mpr (Or.inl h)
  have hR : P.InternalRel = (∅ : TarskiSet.{u}) :=
    TARSKI.extensionality fun x => ⟨fun hx => hp0 ▸ hsub _ hx, fun hx => (not_mem_empty _ hx).elim⟩
  unfold isDiscrete
  rw [hR, h, RELAT_1.th55]

/-- Unlabeled: discrete order compares equal elements. -/
theorem discrete_le_iff {P : ORDERS_2.RelStr.{u}} (hd : isDiscrete P)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (_hy : y ∈ P.carrier) :
    ORDERS_2.le P x y ↔ x = y := by
  unfold ORDERS_2.le
  rw [hd]
  constructor
  · intro h; exact ((RELAT_1.def10 _ _ _).mp h).2
  · intro h; exact (RELAT_1.def10 _ _ _).mpr ⟨hx, h⟩



/-- Unlabeled: an order of a singleton is the identity. -/
theorem order_singleton {R a : TarskiSet.{u}} (h : ORDERS_1.isOrderOf R (TARSKI.singleton a)) :
    R = RELAT_1.id (TARSKI.singleton a) := by
  have hsub : R ⊆ ZFMISC_1.product (TARSKI.singleton a) (TARSKI.singleton a) := h.1
  rw [ZFMISC_1.th29] at hsub
  have hne : R ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have htot : RELAT_1.dom R = TARSKI.singleton a := h.2.1
    have ha : a ∈ RELAT_1.dom R := htot ▸ (TARSKI.def1 _ _).mpr rfl
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff R a).mp ha
    rw [he] at hy
    exact not_mem_empty _ hy
  have := (ZFMISC_1.th33).mp hsub
  rcases this with h0 | h1
  · exact (hne h0).elim
  · rw [h1, SYSREL.th13]



/-- Unlabeled: a reflexive relation structure on a singleton is discrete. -/
theorem reflexive_singleton_discrete {T : ORDERS_2.RelStr.{u}}
    (href : ORDERS_2.isReflexive T) {a : TarskiSet.{u}}
    (hcar : T.carrier = TARSKI.singleton a) : isDiscrete T := by
  unfold isDiscrete
  rw [hcar]
  apply TARSKI.extensionality
  intro x
  constructor
  · intro hx
    have hsub : T.InternalRel ⊆ ZFMISC_1.product T.carrier T.carrier := T.internalRel_rel
    have := hsub _ hx
    rw [hcar, ZFMISC_1.th29] at this
    rw [SYSREL.th13]
    exact this
  · intro hx
    rw [SYSREL.th13] at hx
    have hx' : x = TARSKI.pair a a := (TARSKI.def1 _ _).mp hx
    have ha : a ∈ T.carrier := hcar ▸ (TARSKI.def1 _ _).mpr rfl
    rw [hx']
    exact href a ha

/-- Mizar ORDERS_3:th 4. -/
theorem th4 {T : ORDERS_2.RelStr.{u}} {a : TarskiSet.{u}}
    (hcar : T.carrier = TARSKI.singleton a) : isConnected T := by
  intro hd
  obtain ⟨A, B, hA, hB, hunion, hmiss, _⟩ := hd
  have hexA : ∃ x, x ∈ A := Classical.byContradiction fun h =>
    hA (TARSKI.extensionality fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (not_mem_empty _ hz).elim⟩)
  have hexB : ∃ y, y ∈ B := Classical.byContradiction fun h =>
    hB (TARSKI.extensionality fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (not_mem_empty _ hz).elim⟩)
  obtain ⟨x, hx⟩ := hexA
  obtain ⟨y, hy⟩ := hexB
  have hxT : x ∈ T.carrier := by
    have : x ∈ A ∪ B := (XBOOLE_0.def3 A B x).mpr (Or.inl hx)
    rw [← hunion, hcar] at this
    exact hcar ▸ this
  have hyT : y ∈ T.carrier := by
    have : y ∈ A ∪ B := (XBOOLE_0.def3 A B y).mpr (Or.inr hy)
    rw [← hunion] at this
    exact this
  have hxa : x = a := (TARSKI.def1 _ _).mp (hcar ▸ hxT)
  have hya : y = a := (TARSKI.def1 _ _).mp (hcar ▸ hyT)
  have : x ∈ A ∩ B := (XBOOLE_0.def4 A B x).mpr ⟨hx, hxa ▸ hya ▸ hy⟩
  rw [hmiss] at this
  exact not_mem_empty _ this



/-- Mizar ORDERS_3:th 5. -/
theorem th5 {DP : ORDERS_2.RelStr.{u}} (hd : isDiscrete DP)
    (_hp : ORDERS_2.isPoset DP)
    (hne : ∃ a b, a ∈ DP.carrier ∧ b ∈ DP.carrier ∧ a ≠ b) :
    isDisconnected DP := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hne
  let A := DP.carrier \ TARSKI.singleton a
  let B := TARSKI.singleton a
  have hbA : b ∈ A := (XBOOLE_0.def5 DP.carrier (TARSKI.singleton a) b).mpr
    ⟨hb, fun h => hab ((TARSKI.def1 _ _).mp h).symm⟩
  have haB : a ∈ B := (TARSKI.def1 _ _).mpr rfl
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h => by rw [h] at hbA; exact not_mem_empty _ hbA
  have hBne : B ≠ (∅ : TarskiSet.{u}) := fun h => by rw [h] at haB; exact not_mem_empty _ haB
  have hunion : DP.carrier = A ∪ B := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      by_cases hxa : x ∈ B
      · exact (XBOOLE_0.def3 A B x).mpr (Or.inr hxa)
      · exact (XBOOLE_0.def3 A B x).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, hxa⟩))
    · intro hx
      rcases (XBOOLE_0.def3 A B x).mp hx with h | h
      · exact ((XBOOLE_0.def5 _ _ _).mp h).1
      · exact ((TARSKI.def1 _ _).mp h) ▸ ha
  have hmiss : XBOOLE_0.misses A B := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := (XBOOLE_0.def4 A B x).mp hx
      exact (((XBOOLE_0.def5 _ _ _).mp hxA).2 hxB).elim
    · intro hx
      exact (not_mem_empty _ hx).elim
  have hsplit : DP.InternalRel =
      restrict2 DP.InternalRel A ∪ restrict2 DP.InternalRel B := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      have hrel : RELAT_1.isRelation DP.InternalRel :=
        RELSET_1.relationOf_isRelation DP.internalRel_rel
      obtain ⟨x1, x2, rfl⟩ := hrel x hx
      have hid : TARSKI.pair x1 x2 ∈ RELAT_1.id DP.carrier := hd ▸ hx
      obtain ⟨hx1, heq⟩ := (RELAT_1.def10 _ _ _).mp hid
      subst heq
      by_cases hin : x1 ∈ A
      · refine (XBOOLE_0.def3 _ _ _).mpr (Or.inl ?_)
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx, ZFMISC_1.th87.mpr ⟨hin, hin⟩⟩
      · have hxB : x1 ∈ B := by
          have : x1 ∈ DP.carrier \ A := (XBOOLE_0.def5 _ _ _).mpr ⟨hx1, hin⟩
          -- carrier \ A = carrier ∩ B
          by_cases hB : x1 ∈ B
          · exact hB
          · have : x1 ∈ A := (XBOOLE_0.def5 _ _ _).mpr ⟨hx1, hB⟩
            exact (hin this).elim
        refine (XBOOLE_0.def3 _ _ _).mpr (Or.inr ?_)
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx, ZFMISC_1.th87.mpr ⟨hxB, hxB⟩⟩
    · intro hx
      rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
      · exact ((XBOOLE_0.def4 _ _ _).mp h).1
      · exact ((XBOOLE_0.def4 _ _ _).mp h).1
  exact ⟨A, B, hAne, hBne, hunion, hmiss, hsplit⟩



/-- Encoding of a relation structure as a set. -/
noncomputable def encodeRelStr (P : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  TARSKI.pair P.carrier P.InternalRel

theorem encodeRelStr_inj {P Q : ORDERS_2.RelStr.{u}} (h : encodeRelStr P = encodeRelStr Q) :
    P = Q := by
  obtain ⟨hc, hr⟩ := XTUPLE_0.th1 h
  cases P with
  | mk sP rP hP =>
    cases Q with
    | mk sQ rQ hQ =>
      cases sP; cases sQ
      simp_all

/-- Carrier extracted from an encoded structure. -/
noncomputable def carrierOf (s : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst s

theorem carrierOf_encode (P : ORDERS_2.RelStr.{u}) : carrierOf (encodeRelStr P) = P.carrier :=
  XTUPLE_0.fst_pair _ _

/-- Mizar ORDERS_3:def 5: monotone function. -/
def isMonotone (L1 L2 : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → ORDERS_2.le L1 x y →
    ORDERS_2.le L2 (FUNCT_1.apply f x) (FUNCT_1.apply f y)

/-- Separation for monotone functions. -/
theorem sep_exists (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ Y : TarskiSet.{u}, ∀ a, a ∈ Y ↔ a ∈ X ∧ P a :=
  ⟨AXIOMS.sep X P, fun a => AXIOMS.sep_iff X P a⟩

/-- Mizar ORDERS_3:def 6: MonFuncs(A,B). -/
noncomputable def MonFuncs (A B : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  (sep_exists (FUNCT_2.Funcs A.carrier B.carrier) (isMonotone A B)).choose

theorem MonFuncs_mem (A B : ORDERS_2.RelStr.{u}) (a : TarskiSet.{u}) :
    a ∈ MonFuncs A B ↔
      a ∈ FUNCT_2.Funcs A.carrier B.carrier ∧ isMonotone A B a :=
  (sep_exists (FUNCT_2.Funcs A.carrier B.carrier) (isMonotone A B)).choose_spec a

/-- Mizar ORDERS_3:def 4. -/
def isPOSetSetLike (IT : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ IT → ∃ P : ORDERS_2.RelStr.{u},
    a = encodeRelStr P ∧ P.carrier ≠ (∅ : TarskiSet.{u}) ∧ ORDERS_2.isPoset P

/-- Mizar ORDERS_3:def 7: Carr X. -/
noncomputable def Carr (X : TarskiSet.{u}) : TarskiSet.{u} :=
  (TARSKI.fraenkel X (fun s a => a = carrierOf s) (fun _ _ _ h1 h2 => h1.trans h2.symm)).choose



theorem Carr_mem (X a : TarskiSet.{u}) :
    a ∈ Carr X ↔ ∃ s, s ∈ X ∧ a = carrierOf s :=
  (TARSKI.fraenkel X (fun s a => a = carrierOf s) (fun _ _ _ h1 h2 => h1.trans h2.symm)).choose_spec a

theorem id_apply {X x : TarskiSet.{u}} (hx : x ∈ X) : FUNCT_1.apply (RELAT_1.id X) x = x := by
  have hd : x ∈ RELAT_1.dom (RELAT_1.id X) := by
    exact (RELAT_1.dom_iff _ _).mpr ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩⟩
  have hpair : TARSKI.pair x (FUNCT_1.apply (RELAT_1.id X) x) ∈ RELAT_1.id X :=
    FUNCT_1.apply_spec hd
  exact ((RELAT_1.def10 X x _).mp hpair).2.symm

/-- Lm3: identity is monotone. -/
theorem lm3 (T : ORDERS_2.RelStr.{u}) : isMonotone T T (RELAT_1.id T.carrier) := by
  intro x y hx hy hle
  rw [id_apply hx, id_apply hy]
  exact hle

theorem id_mem_funcs (X : TarskiSet.{u}) : RELAT_1.id X ∈ FUNCT_2.Funcs X X := by
  refine (FUNCT_2.def2 _ _ _).mpr ⟨RELAT_1.id X, FUNCT_1.id_isFunction X, rfl, ?_, ?_⟩
  · apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hx
      exact ((RELAT_1.def10 X x y).mp hy).1
    · intro hx
      exact (RELAT_1.dom_iff _ _).mpr ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ _).mp hy
    exact ((RELAT_1.def10 X x y).mp hp).2 ▸ ((RELAT_1.def10 X x y).mp hp).1

/-- Mizar ORDERS_3:th 7. -/
theorem th7 (T : ORDERS_2.RelStr.{u}) :
    RELAT_1.id T.carrier ∈ MonFuncs T T :=
  (MonFuncs_mem T T _).mpr ⟨id_mem_funcs T.carrier, lm3 T⟩



theorem funcs_dom {X Y f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs X Y) :
    RELAT_1.dom f = X := by
  obtain ⟨g, _, rfl, hd, _⟩ := (FUNCT_2.def2 _ _ _).mp hf
  exact hd

theorem funcs_apply_mem {X Y f x : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs X Y)
    (hx : x ∈ X) : FUNCT_1.apply f x ∈ Y := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp hf
  exact hr _ (FUNCT_1.th3 hg.2 (hd ▸ hx))

/-- Lm2: composition of monotone functions is monotone. -/
theorem lm2 {A B C : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A.carrier B.carrier)
    (hg : g ∈ FUNCT_2.Funcs B.carrier C.carrier)
    (hmf : isMonotone A B f) (hmg : isMonotone B C g) :
    RELAT_1.comp f g ∈ FUNCT_2.Funcs A.carrier C.carrier ∧
      isMonotone A C (RELAT_1.comp f g) := by
  have hfF := ALTCAT_1.funcs_mem_function hf
  have hgF := ALTCAT_1.funcs_mem_function hg
  refine ⟨ALTCAT_1.th3 hfF hgF hf hg, ?_⟩
  intro x y hx hy hle
  have hdx : x ∈ RELAT_1.dom f := funcs_dom hf ▸ hx
  have hdy : y ∈ RELAT_1.dom f := funcs_dom hf ▸ hy
  rw [FUNCT_1.th13 hfF.2 hgF.2 hdx, FUNCT_1.th13 hfF.2 hgF.2 hdy]
  exact hmg _ _ (funcs_apply_mem hf hx) (funcs_apply_mem hf hy) (hmf x y hx hy hle)

/-- Mizar ORDERS_3:th 6. -/
theorem th6 {A B C : ORDERS_2.RelStr.{u}}
    {f g : TarskiSet.{u}} (hf : f ∈ MonFuncs A B) (hg : g ∈ MonFuncs B C) :
    RELAT_1.comp f g ∈ MonFuncs A C := by
  obtain ⟨hfF, hmf⟩ := (MonFuncs_mem A B f).mp hf
  obtain ⟨hgF, hmg⟩ := (MonFuncs_mem B C g).mp hg
  exact (MonFuncs_mem A C _).mpr (lm2 hfF hgF hmf hmg)



noncomputable def decodeRelStr (s : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  have := Classical.propDecidable (∃ P : ORDERS_2.RelStr.{u}, encodeRelStr P = s)
  if h : ∃ P : ORDERS_2.RelStr.{u}, encodeRelStr P = s then h.choose
  else { carrier := ∅, InternalRel := ∅, internalRel_rel := fun _ hp => (not_mem_empty _ hp).elim }

theorem decode_encode (P : ORDERS_2.RelStr.{u}) : decodeRelStr (encodeRelStr P) = P := by
  have hex : ∃ Q : ORDERS_2.RelStr.{u}, encodeRelStr Q = encodeRelStr P := ⟨P, rfl⟩
  unfold decodeRelStr
  rw [dite_eq_left hex]
  exact encodeRelStr_inj hex.choose_spec

/-- Monotone functions between encoded posets. -/
noncomputable def MonFuncsEnc (i j : TarskiSet.{u}) : TarskiSet.{u} :=
  MonFuncs (decodeRelStr i) (decodeRelStr j)

theorem carr_singleton {P : ORDERS_2.RelStr.{u}} :
    Carr (TARSKI.singleton (encodeRelStr P)) = TARSKI.singleton P.carrier := by
  apply TARSKI.extensionality
  intro a
  constructor
  · intro ha
    obtain ⟨s, hs, rfl⟩ := (Carr_mem _ _).mp ha
    have : s = encodeRelStr P := (TARSKI.def1 _ _).mp hs
    rw [this, carrierOf_encode]
    exact (TARSKI.def1 _ _).mpr rfl
  · intro ha
    have : a = P.carrier := (TARSKI.def1 _ _).mp ha
    rw [this]
    exact (Carr_mem _ _).mpr ⟨encodeRelStr P, (TARSKI.def1 _ _).mpr rfl, (carrierOf_encode P).symm⟩



noncomputable def altArrows (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product A A) (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p))

noncomputable def altComp (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 A A A)
    (fun p => ALTCAT_1.FuncComp (F (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p))
      (F (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p)))

theorem altArrows_apply {A i j : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hi : i ∈ A) (hj : j ∈ A) :
    FUNCT_1.apply (altArrows A F) (TARSKI.pair i j) = F i j := by
  unfold altArrows
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩)]
  simp [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem altComp_apply {A i j k : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
    FUNCT_1.apply (altComp A F) (XTUPLE_0.triple i j k) =
      ALTCAT_1.FuncComp (F i j) (F j k) := by
  unfold altComp ZFMISC_1.product3
  unfold XTUPLE_0.triple
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem funcComp_rng_sub {X Y Z : TarskiSet.{u}}
    (hX : FUNCT_1.isFunctional X) (hY : FUNCT_1.isFunctional Y)
    (hF : ∀ f g, f ∈ X → g ∈ Y → RELAT_1.comp f g ∈ Z) :
    RELAT_1.rng (ALTCAT_1.FuncComp X Y) ⊆ Z := by
  intro i hi
  have hs := ALTCAT_1.FuncComp_spec hX hY
  obtain ⟨j, hj, hij⟩ := (FUNCT_1.def3 hs.1.1.2).mp hi
  obtain ⟨f, g, _hf, _hg, hjeq, hval⟩ := hs.2.2 _ hj
  have hjP : j ∈ ZFMISC_1.product Y X := hs.1.2 ▸ hj
  rw [hjeq] at hjP
  obtain ⟨hgY, hfX⟩ := ZFMISC_1.th87.mp hjP
  rw [hij, hval]
  exact hF f g hfX hgY

theorem altComp_bin {A : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hfun : ∀ i j, i ∈ A → j ∈ A → FUNCT_1.isFunctional (F i j))
    (hcl : ∀ i j k, i ∈ A → j ∈ A → k ∈ A →
      ∀ f g, f ∈ F i j → g ∈ F j k → RELAT_1.comp f g ∈ F i k) :
    ALTCAT_1.isBinComp A (altArrows A F) (altComp A F) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro p hp
  obtain ⟨q, k, hq, hk, rfl⟩ :=
    (ZFMISC_1.def2 _ _ _).mp (show p ∈ ZFMISC_1.product (ZFMISC_1.product A A) A from hp)
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have hb2 := (ALTCAT_1.brace2_spec (I := A) (G := altArrows A F) (H := altArrows A F)).2 i j k hi hj hk
  have hb1 := (ALTCAT_1.brace1_spec (I := A) (G := altArrows A F)).2 i j k hi hj hk
  have hc := altComp_apply (A := A) F hi hj hk
  unfold XTUPLE_0.triple at hb1 hb2 hc
  show FUNCT_2.isFunctionOf _ _ _
  rw [hc, hb2, hb1, altArrows_apply F hi hj, altArrows_apply F hj hk, altArrows_apply F hi hk]
  have hs := ALTCAT_1.FuncComp_spec (hfun i j hi hj) (hfun j k hj hk)
  exact FUNCT_2.functionOf_of hs.1.1 hs.1.2 (funcComp_rng_sub (hfun i j hi hj) (hfun j k hj hk) (hcl i j k hi hj hk))

/-- Scheme AltCatEx. -/
theorem sch_AltCatEx (A : TarskiSet.{u}) (_hA : A ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hfun : ∀ i j, i ∈ A → j ∈ A → FUNCT_1.isFunctional (F i j))
    (hcl : ∀ i j k, i ∈ A → j ∈ A → k ∈ A →
      ∀ f g, f ∈ F i j → g ∈ F j k → RELAT_1.comp f g ∈ F i k) :
    ∃ C : ALTCAT_1.AltCatStr.{u}, C.carrier = A ∧
      (∀ i j, i ∈ A → j ∈ A → ALTCAT_1.homSet C.toAltGraph i j = F i j) ∧
      (∀ i j k, i ∈ A → j ∈ A → k ∈ A →
        ALTCAT_1.compAt C i j k = ALTCAT_1.FuncComp (F i j) (F j k)) := by
  refine ⟨{ carrier := A, Arrows := altArrows A F,
            arrows_mss := PBOOLE.msLambda_isManySortedSet _ _,
            Comp := altComp A F, comp_bin := altComp_bin F hfun hcl }, rfl, ?_, ?_⟩
  · intro i j hi hj
    exact altArrows_apply F hi hj
  · intro i j k hi hj hk
    exact altComp_apply F hi hj hk

/-- Scheme AltCatUniq. -/
theorem sch_AltCatUniq (A : TarskiSet.{u}) (_hA : A ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (h1c : C1.carrier = A)
    (h1a : ∀ i j, i ∈ A → j ∈ A → ALTCAT_1.homSet C1.toAltGraph i j = F i j)
    (h1k : ∀ i j k, i ∈ A → j ∈ A → k ∈ A →
      ALTCAT_1.compAt C1 i j k = ALTCAT_1.FuncComp (F i j) (F j k))
    (h2c : C2.carrier = A)
    (h2a : ∀ i j, i ∈ A → j ∈ A → ALTCAT_1.homSet C2.toAltGraph i j = F i j)
    (h2k : ∀ i j k, i ∈ A → j ∈ A → k ∈ A →
      ALTCAT_1.compAt C2 i j k = ALTCAT_1.FuncComp (F i j) (F j k)) :
    C1 = C2 := by
  have harr : C1.Arrows = C2.Arrows := by
    apply ALTCAT_1.th6 (A := A) (B := A)
    · rw [← h2c]; exact C2.arrows_mss
    · rw [← h1c]; exact C1.arrows_mss
    · intro i j hi hj
      exact (h2a i j hi hj).trans (h1a i j hi hj).symm
  have hcomp : C1.Comp = C2.Comp := by
    apply ALTCAT_1.th8 (A := A)
    · rw [← h2c]; exact C2.comp_bin.1
    · rw [← h1c]; exact C1.comp_bin.1
    · intro i j k hi hj hk
      exact (h2k i j k hi hj hk).trans (h1k i j k hi hj hk).symm
  cases C1 with
  | mk g1 c1 hc1 =>
    cases C2 with
    | mk g2 c2 hc2 =>
      cases g1; cases g2
      simp_all



theorem monFuncs_functional (A B : ORDERS_2.RelStr.{u}) :
    FUNCT_1.isFunctional (MonFuncs A B) := by
  intro z hz
  exact ALTCAT_1.funcs_mem_function ((MonFuncs_mem A B z).mp hz).1

theorem monFuncsEnc_functional (i j : TarskiSet.{u}) :
    FUNCT_1.isFunctional (MonFuncsEnc i j) :=
  monFuncs_functional _ _

/-- Mizar ORDERS_3:def 9: POSAltCat P. -/
noncomputable def POSAltCat (P : TarskiSet.{u}) : ALTCAT_1.AltCatStr.{u} where
  carrier := P
  Arrows := altArrows P MonFuncsEnc
  arrows_mss := PBOOLE.msLambda_isManySortedSet _ _
  Comp := altComp P MonFuncsEnc
  comp_bin := altComp_bin MonFuncsEnc (fun i j _ _ => monFuncsEnc_functional i j)
    (fun i j k _ _ _ f g hf hg => by
      exact th6 (A := decodeRelStr i) (B := decodeRelStr j) (C := decodeRelStr k) hf hg)

theorem POSAltCat_hom {P i j : TarskiSet.{u}} (hi : i ∈ P) (hj : j ∈ P) :
    ALTCAT_1.homSet (POSAltCat P).toAltGraph i j = MonFuncsEnc i j := by
  exact altArrows_apply (A := P) MonFuncsEnc hi hj

theorem POSAltCat_comp {P i j k : TarskiSet.{u}} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) :
    ALTCAT_1.compAt (POSAltCat P) i j k =
      ALTCAT_1.FuncComp (MonFuncsEnc i j) (MonFuncsEnc j k) := by
  exact altComp_apply (A := P) MonFuncsEnc hi hj hk



theorem exists_mem_ne {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hn =>
    h (TARSKI.extensionality fun z => ⟨fun hz => (hn ⟨z, hz⟩).elim, fun hz => (not_mem_empty _ hz).elim⟩)

theorem POSAltCat_transitive (P : TarskiSet.{u}) :
    ALTCAT_1.isTransitive (POSAltCat P).toAltGraph := by
  intro o1 o2 o3 h1 h2 h3 hn12 hn23
  rw [POSAltCat_hom (P := P) h1 h2] at hn12
  rw [POSAltCat_hom (P := P) h2 h3] at hn23
  rw [POSAltCat_hom (P := P) h1 h3]
  obtain ⟨f, hf⟩ := exists_mem_ne hn12
  obtain ⟨g, hg⟩ := exists_mem_ne hn23
  have hcomp := th6 (A := decodeRelStr o1) (B := decodeRelStr o2) (C := decodeRelStr o3) hf hg
  intro he
  have hcomp' : RELAT_1.comp f g ∈ MonFuncsEnc o1 o3 := hcomp
  rw [he] at hcomp'
  exact not_mem_empty _ hcomp'

theorem POSAltCat_comp_apply {P i j k g f : TarskiSet.{u}}
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (hg : g ∈ MonFuncsEnc j k) (hf : f ∈ MonFuncsEnc i j) :
    FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i j k) (TARSKI.pair g f) =
      RELAT_1.comp f g := by
  rw [POSAltCat_comp hi hj hk]
  exact ALTCAT_1.FuncComp_apply (monFuncsEnc_functional i j) (monFuncsEnc_functional j k)
    hg hf (monFuncsEnc_functional j k g hg) (monFuncsEnc_functional i j f hf)

theorem POSAltCat_associative (P : TarskiSet.{u}) : ALTCAT_1.isAssociative (POSAltCat P) := by
  intro i j k l hi hj hk hl f g h hf hg hh
  have hf' : f ∈ MonFuncsEnc i j := (POSAltCat_hom (P := P) hi hj) ▸ hf
  have hg' : g ∈ MonFuncsEnc j k := (POSAltCat_hom (P := P) hj hk) ▸ hg
  have hh' : h ∈ MonFuncsEnc k l := (POSAltCat_hom (P := P) hk hl) ▸ hh
  have hgf : RELAT_1.comp f g ∈ MonFuncsEnc i k :=
    th6 (A := decodeRelStr i) (B := decodeRelStr j) (C := decodeRelStr k) hf' hg'
  have hhg : RELAT_1.comp g h ∈ MonFuncsEnc j l :=
    th6 (A := decodeRelStr j) (B := decodeRelStr k) (C := decodeRelStr l) hg' hh'
  change FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i k l)
      (TARSKI.pair h (FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i j k) (TARSKI.pair g f))) =
    FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i j l)
      (TARSKI.pair (FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) j k l) (TARSKI.pair h g)) f)
  rw [POSAltCat_comp_apply (P := P) hi hj hk hg' hf', POSAltCat_comp_apply (P := P) hj hk hl hh' hg',
    POSAltCat_comp_apply (P := P) hi hk hl hh' hgf, POSAltCat_comp_apply (P := P) hi hj hl hhg hf',
    RELAT_1.th36]



theorem id_left_comp {X Y f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs X Y) :
    RELAT_1.comp f (RELAT_1.id Y) = f := by
  obtain ⟨g, hg, rfl, _, hr⟩ := (FUNCT_2.def2 _ _ _).mp hf
  exact RELAT_1.th53 hg.1 hr

theorem id_right_comp {X Y f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs X Y) :
    RELAT_1.comp (RELAT_1.id X) f = f := by
  obtain ⟨g, hg, rfl, hd, _⟩ := (FUNCT_2.def2 _ _ _).mp hf
  rw [← hd]
  exact RELAT_1.th52 hg.1

theorem POSAltCat_withUnits {P : TarskiSet.{u}} (hP : isPOSetSetLike P) :
    ALTCAT_1.isWithUnits (POSAltCat P) := by
  constructor
  · intro j hj
    have hjP : j ∈ P := hj
    obtain ⟨Q, hQ, _, _⟩ := hP j hjP
    let e := RELAT_1.id Q.carrier
    have he : e ∈ MonFuncsEnc j j := by
      have : MonFuncsEnc j j = MonFuncs Q Q := by
        unfold MonFuncsEnc
        rw [hQ, decode_encode]
      rw [this]
      exact th7 Q
    refine ⟨e, ?_, ?_⟩
    · change e ∈ ALTCAT_1.homSet (POSAltCat P).toAltGraph j j
      rw [POSAltCat_hom (P := P) hjP hjP]
      exact he
    · intro i hi f hf
      have hiP : i ∈ P := hi
      have hf' : f ∈ MonFuncsEnc i j := (POSAltCat_hom (P := P) hiP hjP) ▸ hf
      change FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i j j) (TARSKI.pair e f) = f
      rw [POSAltCat_comp_apply (P := P) hiP hjP hjP he hf']
      have hdj : decodeRelStr j = Q := by rw [hQ, decode_encode]
      have hfF : f ∈ FUNCT_2.Funcs (decodeRelStr i).carrier Q.carrier := by
        have := ((MonFuncs_mem (decodeRelStr i) (decodeRelStr j) f).mp hf').1
        rwa [hdj] at this
      exact id_left_comp hfF
  · intro i hi
    have hiP : i ∈ P := hi
    obtain ⟨Q, hQ, _, _⟩ := hP i hiP
    let e := RELAT_1.id Q.carrier
    have he : e ∈ MonFuncsEnc i i := by
      have : MonFuncsEnc i i = MonFuncs Q Q := by
        unfold MonFuncsEnc
        rw [hQ, decode_encode]
      rw [this]
      exact th7 Q
    refine ⟨e, ?_, ?_⟩
    · change e ∈ ALTCAT_1.homSet (POSAltCat P).toAltGraph i i
      rw [POSAltCat_hom (P := P) hiP hiP]
      exact he
    · intro j hj f hf
      have hjP : j ∈ P := hj
      have hf' : f ∈ MonFuncsEnc i j := (POSAltCat_hom (P := P) hiP hjP) ▸ hf
      change FUNCT_1.apply (ALTCAT_1.compAt (POSAltCat P) i i j) (TARSKI.pair f e) = f
      rw [POSAltCat_comp_apply (P := P) hiP hiP hjP hf' he]
      have hdi : decodeRelStr i = Q := by rw [hQ, decode_encode]
      have hfF : f ∈ FUNCT_2.Funcs Q.carrier (decodeRelStr j).carrier := by
        have := ((MonFuncs_mem (decodeRelStr i) (decodeRelStr j) f).mp hf').1
        rwa [hdi] at this
      exact id_right_comp hfF



/-- Unlabeled: hom-sets of POSAltCat are functions between carriers. -/
theorem posAltCat_hom_sub {P o1 o2 A B : TarskiSet.{u}}
    (h1 : o1 ∈ (POSAltCat P).carrier) (h2 : o2 ∈ (POSAltCat P).carrier)
    (ho1 : o1 = A) (ho2 : o2 = B) :
    ALTCAT_1.homSet (POSAltCat P).toAltGraph o1 o2 ⊆
      FUNCT_2.Funcs (decodeRelStr A).carrier (decodeRelStr B).carrier := by
  intro x hx
  have h1P : o1 ∈ P := h1
  have h2P : o2 ∈ P := h2
  rw [POSAltCat_hom (P := P) h1P h2P, ho1, ho2] at hx
  exact ((MonFuncs_mem (decodeRelStr A) (decodeRelStr B) x).mp hx).1

end ORDERS_3
