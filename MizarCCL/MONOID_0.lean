module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQOP
public import MizarCCL.REALSET1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1

@[expose] public section

/-!
# Mizar MONOID_0 — Monoids

Faithful translation of Mizar MML article MONOID_0 (Grzegorz Bancerek, 1992).
Covers all definitions (Def1–Def42), registrations, and all 44 active theorems:
- Constituted-Functions and constituted-FinSeqs 1-sorted structures (Def1–Def2).
- Binary operation attributes: left/right-invertible, invertible, left/right-cancelable,
  cancelable, uniquely-decomposable (Def3–Def9, Th1–Th3).
- MultMagma attributes: unital, commutative, idempotent, invertible, cancelable,
  uniquely-decomposable (Def10–Def20, Th4, Th6–Th7, Th10, Th13–Th15).
- Monoids (well-unital associative non empty multLoopStr, Def21, Th16–Th17),
  MonoidalExtension (Def22, Th18–Th20), SubStr (Def23), MonoidalSubStr (Def24–Def25,
  Th21, Th23–Th26, Th28, Th30–Th37).
- Concrete monoids: <REAL,+>, <NAT,+>, <NAT,+,0>, <REAL,*>, <NAT,*>, <NAT,*,1>,
  free monoid D*+^ / D*+^+<0>, partial function monoid GPFuncs X / MPFuncs X,
  total function monoid GFuncs X / MFuncs X, and permutation group GPerms X
  (Th39–Th40, Th43, Th50, Th52, Th54, Th60, Th63, Th69–Th71, Th74–Th75, Th77–Th78).
-/

namespace MONOID_0

open TarskiSet
open scoped XBOOLE_0

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

private theorem mem_sep {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) := fun h => by
  rw [h] at hx
  exact (XBOOLE_0.empty_iff x).mp hx

private theorem not_isEmpty_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun h => hX (TARSKI.extensionality fun x =>
  ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)

private theorem mem_of_isElem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (not_isEmpty_of_ne_empty hX) hx

private theorem mem_rng_iff_apply {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    {y : TarskiSet.{u}} :
    y ∈ RELAT_1.rng f ↔ ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := by
  constructor
  · intro hy
    rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
    have ⟨hx, heq⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨x, hx, heq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact (RELAT_1.rng_iff f _).mpr ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hx, rfl⟩⟩

private theorem binOp_apply_mem {f D a b : TarskiSet.{u}} (hf : BINOP_1.isBinOp f D)
    (ha : a ∈ D) (hb : b ∈ D) : BINOP_1.apply2 f a b ∈ D := by
  have hne : D ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem ha
  have hdom : RELAT_1.dom f = ZFMISC_1.product D D := hf.2.1 hne
  have hpair : TARSKI.pair a b ∈ RELAT_1.dom f := by rw [hdom]; exact (ZFMISC_1.th87).mpr ⟨ha, hb⟩
  have hrng : FUNCT_1.apply f (TARSKI.pair a b) ∈ RELAT_1.rng f :=
    (mem_rng_iff_apply hf.1.1).mpr ⟨TARSKI.pair a b, hpair, rfl⟩
  rcases (RELAT_1.rng_iff f _).mp hrng with ⟨p, hp⟩
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hp)).2

private theorem binOp_dom {f D : TarskiSet.{u}} (hf : BINOP_1.isBinOp f D)
    (hD : D ≠ (∅ : TarskiSet.{u})) : RELAT_1.dom f = ZFMISC_1.product D D :=
  hf.2.1 hD

private theorem binOp_eq_of_sub {f g D H : TarskiSet.{u}}
    (hf : BINOP_1.isBinOp f D) (hg : BINOP_1.isBinOp g H)
    (hsub : g ⊆ f) {a b : TarskiSet.{u}} (ha : a ∈ H) (hb : b ∈ H) :
    BINOP_1.apply2 g a b = BINOP_1.apply2 f a b := by
  have hHne : H ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem ha
  have hpair_dom : TARSKI.pair a b ∈ RELAT_1.dom g := by
    rw [binOp_dom hg hHne]; exact (ZFMISC_1.th87).mpr ⟨ha, hb⟩
  have hmem_g : TARSKI.pair (TARSKI.pair a b) (FUNCT_1.apply g (TARSKI.pair a b)) ∈ g :=
    (FUNCT_1.th1 hg.1.1.2).mpr ⟨hpair_dom, rfl⟩
  have hmem_f : TARSKI.pair (TARSKI.pair a b) (FUNCT_1.apply g (TARSKI.pair a b)) ∈ f :=
    hsub _ hmem_g
  exact ((FUNCT_1.th1 hf.1.1.2).mp hmem_f).2

private theorem carrier_sub_of_multF_sub {G H : ALGSTR_0.MultMagma.{u}}
    (hsub : H.multF ⊆ G.multF) : H.carrier ⊆ G.carrier := by
  intro x hx
  have hHne : H.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx
  have hpair : TARSKI.pair x x ∈ RELAT_1.dom H.multF := by
    rw [binOp_dom H.multF_binOp hHne]; exact (ZFMISC_1.th87).mpr ⟨hx, hx⟩
  rcases (RELAT_1.dom_iff H.multF _).mp hpair with ⟨y, hy⟩
  have hyG : TARSKI.pair (TARSKI.pair x x) y ∈ G.multF := hsub _ hy
  have hxx : TARSKI.pair x x ∈ ZFMISC_1.product G.carrier G.carrier :=
    ((ZFMISC_1.th87).mp (G.multF_binOp.1.2 _ hyG)).1
  exact ((ZFMISC_1.th87).mp hxx).1

theorem restrictBinOp_eq {f D H : TarskiSet.{u}}
    (hf : BINOP_1.isBinOp f D) (hHne : H ≠ (∅ : TarskiSet.{u}))
    (hHD : H ⊆ D) (hclosed : ∀ a b, a ∈ H → b ∈ H → BINOP_1.apply2 f a b ∈ H) :
    BINOP_1.isBinOp (REALSET1.restrictBinOp f H) H ∧
    REALSET1.restrictBinOp f H ⊆ f ∧
    ∀ a b, a ∈ H → b ∈ H → BINOP_1.apply2 (REALSET1.restrictBinOp f H) a b = BINOP_1.apply2 f a b := by
  have hDne : D ≠ (∅ : TarskiSet.{u}) := by
    intro h0; apply hHne; apply TARSKI.extensionality; intro x
    exact ⟨fun hx => h0 ▸ hHD x hx, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  have hdomf : RELAT_1.dom f = ZFMISC_1.product D D := binOp_dom hf hDne
  have hsubHH : ZFMISC_1.product H H ⊆ RELAT_1.dom f := by
    rw [hdomf]; intro p hp
    rcases (ZFMISC_1.def2 H H p).mp hp with ⟨a, b, ha, hb, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨hHD a ha, hHD b hb⟩
  have hfn : FUNCT_1.isFunction (REALSET1.restrictBinOp f H) :=
    FUNCT_1.restrict_isFunction hf.1.1
  have hdom : RELAT_1.dom (REALSET1.restrictBinOp f H) = ZFMISC_1.product H H := by
    unfold REALSET1.restrictBinOp
    rw [RELAT_1.th61, XBOOLE_0.inter_comm, XBOOLE_1.th28 hsubHH]
  have hsub : REALSET1.restrictBinOp f H ⊆ f := RELAT_1.th59
  have happ : ∀ a b, a ∈ H → b ∈ H →
      BINOP_1.apply2 (REALSET1.restrictBinOp f H) a b = BINOP_1.apply2 f a b := by
    intro a b ha hb
    have hp : TARSKI.pair a b ∈ ZFMISC_1.product H H := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    exact FUNCT_1.th49 hf.1.1.2 hp
  have hrng : RELAT_1.rng (REALSET1.restrictBinOp f H) ⊆ H := by
    intro y hy
    rcases (mem_rng_iff_apply hfn).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rcases (ZFMISC_1.def2 H H p).mp hp with ⟨a, b, ha, hb, rfl⟩
    change BINOP_1.apply2 (REALSET1.restrictBinOp f H) a b ∈ H
    rw [happ a b ha hb]
    exact hclosed a b ha hb
  exact ⟨FUNCT_2.functionOf_of hfn hdom hrng, hsub, happ⟩

/-! ## Constituted-Functions and Constituted-FinSeqs (Def1–Def2) -/

/-- Mizar MONOID_0:def 1: A 1-sorted structure is constituted-Functions if every element is a Function. -/
def isConstitutedFunctions (S : STRUCT_0.OneSorted.{u}) : Prop :=
  ∀ a, STRUCT_0.isElement a S → FUNCT_1.isFunction a

/-- Mizar MONOID_0:def 2: A 1-sorted structure is constituted-FinSeqs if every element is a FinSequence. -/
def isConstitutedFinSeqs (S : STRUCT_0.OneSorted.{u}) : Prop :=
  ∀ a, STRUCT_0.isElement a S → FINSEQ_1.isFinSequence a

theorem constitutedFinSeqs_isConstitutedFunctions {S : STRUCT_0.OneSorted.{u}}
    (h : isConstitutedFinSeqs S) : isConstitutedFunctions S :=
  fun a ha => (h a ha).1

/-! ## Binary operation attributes (Def3–Def9, Th1–Th3) -/

/-- Mizar MONOID_0:def 3: A BinOp f on D is left-invertible if ∀ a b ∈ D, ∃ l ∈ D, f(l, a) = b. -/
def isLeftInvertibleOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ D → b ∈ D → ∃ l, l ∈ D ∧ BINOP_1.apply2 f l a = b

/-- Mizar MONOID_0:def 4: A BinOp f on D is right-invertible if ∀ a b ∈ D, ∃ r ∈ D, f(a, r) = b. -/
def isRightInvertibleOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ D → b ∈ D → ∃ r, r ∈ D ∧ BINOP_1.apply2 f a r = b

/-- Mizar MONOID_0:def 5: A BinOp f on D is invertible if ∀ a b ∈ D, ∃ r l ∈ D, f(a, r) = b ∧ f(l, a) = b. -/
def isInvertibleOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ D → b ∈ D → ∃ r l, r ∈ D ∧ l ∈ D ∧ BINOP_1.apply2 f a r = b ∧ BINOP_1.apply2 f l a = b

/-- Mizar MONOID_0:def 6: A BinOp f on D is left-cancelable if f(a, b) = f(a, c) → b = c. -/
def isLeftCancelableOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b c, a ∈ D → b ∈ D → c ∈ D → BINOP_1.apply2 f a b = BINOP_1.apply2 f a c → b = c

/-- Mizar MONOID_0:def 7: A BinOp f on D is right-cancelable if f(b, a) = f(c, a) → b = c. -/
def isRightCancelableOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b c, a ∈ D → b ∈ D → c ∈ D → BINOP_1.apply2 f b a = BINOP_1.apply2 f c a → b = c

/-- Mizar MONOID_0:def 8: A BinOp f on D is cancelable if f(a, b) = f(a, c) ∨ f(b, a) = f(c, a) → b = c. -/
def isCancelableOp (f D : TarskiSet.{u}) : Prop :=
  ∀ a b c, a ∈ D → b ∈ D → c ∈ D →
    (BINOP_1.apply2 f a b = BINOP_1.apply2 f a c ∨ BINOP_1.apply2 f b a = BINOP_1.apply2 f c a) → b = c

/-- Mizar MONOID_0:def 9: A BinOp f on D is uniquely-decomposable if it has a unity e and
    f(a, b) = e → a = b ∧ b = e. -/
def isUniquelyDecomposableOp (f D : TarskiSet.{u}) : Prop :=
  SETWISEO.isHavingAUnity f D ∧
  ∀ a b, a ∈ D → b ∈ D → BINOP_1.apply2 f a b = SETWISEO.unity f D →
    a = b ∧ b = SETWISEO.unity f D

/-- Mizar MONOID_0:1: f is invertible ↔ f is left-invertible ∧ right-invertible. -/
theorem th1 (f D : TarskiSet.{u}) :
    isInvertibleOp f D ↔ isLeftInvertibleOp f D ∧ isRightInvertibleOp f D := by
  constructor
  · intro h
    exact ⟨fun a b ha hb => let ⟨_, l, _, hl, _, h2⟩ := h a b ha hb; ⟨l, hl, h2⟩,
           fun a b ha hb => let ⟨r, _, hr, _, h1, _⟩ := h a b ha hb; ⟨r, hr, h1⟩⟩
  · rintro ⟨hl, hr⟩ a b ha hb
    obtain ⟨l, hlD, hle⟩ := hl a b ha hb
    obtain ⟨r, hrD, hre⟩ := hr a b ha hb
    exact ⟨r, l, hrD, hlD, hre, hle⟩

/-- Mizar MONOID_0:2: f is cancelable ↔ f is left-cancelable ∧ right-cancelable. -/
theorem th2 (f D : TarskiSet.{u}) :
    isCancelableOp f D ↔ isLeftCancelableOp f D ∧ isRightCancelableOp f D := by
  constructor
  · intro h
    exact ⟨fun a b c ha hb hc heq => h a b c ha hb hc (Or.inl heq),
           fun a b c ha hb hc heq => h a b c ha hb hc (Or.inr heq)⟩
  · rintro ⟨hl, hr⟩ a b c ha hb hc (heq | heq)
    · exact hl a b c ha hb hc heq
    · exact hr a b c ha hb hc heq

/-- Mizar MONOID_0:3: Every BinOp f on a singleton {x} is constant x, has unity x,
    and is commutative, associative, idempotent, invertible, cancelable, and uniquely-decomposable. -/
theorem th3 {x f : TarskiSet.{u}} (hf : BINOP_1.isBinOp f (TARSKI.singleton x)) :
    (∀ a b, a ∈ TARSKI.singleton x → b ∈ TARSKI.singleton x → BINOP_1.apply2 f a b = x) ∧
    SETWISEO.isHavingAUnity f (TARSKI.singleton x) ∧
    BINOP_1.isCommutative f (TARSKI.singleton x) ∧
    BINOP_1.isAssociative f (TARSKI.singleton x) ∧
    BINOP_1.isIdempotent f (TARSKI.singleton x) ∧
    isInvertibleOp f (TARSKI.singleton x) ∧
    isCancelableOp f (TARSKI.singleton x) ∧
    isUniquelyDecomposableOp f (TARSKI.singleton x) := by
  have hx : x ∈ TARSKI.singleton x := (TARSKI.def1 x x).mpr rfl
  have hval : ∀ a b, a ∈ TARSKI.singleton x → b ∈ TARSKI.singleton x → BINOP_1.apply2 f a b = x :=
    fun a b ha hb => (TARSKI.def1 x _).mp (binOp_apply_mem hf ha hb)
  have hunity : SETWISEO.isHavingAUnity f (TARSKI.singleton x) := by
    refine ⟨x, SUBSET_1.isElement_of hx, ?_, ?_⟩
    · intro a ha
      have haeq : a = x := (TARSKI.def1 x a).mp (mem_of_isElem (ne_empty_of_mem hx) ha)
      rw [haeq]; exact hval x x hx hx
    · intro a ha
      have haeq : a = x := (TARSKI.def1 x a).mp (mem_of_isElem (ne_empty_of_mem hx) ha)
      rw [haeq]; exact hval x x hx hx
  refine ⟨hval, hunity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hval a b (mem_of_isElem (ne_empty_of_mem hx) ha) (mem_of_isElem (ne_empty_of_mem hx) hb),
        hval b a (mem_of_isElem (ne_empty_of_mem hx) hb) (mem_of_isElem (ne_empty_of_mem hx) ha)]
  · intro a b c ha hb hc
    have ha' := mem_of_isElem (ne_empty_of_mem hx) ha
    have hb' := mem_of_isElem (ne_empty_of_mem hx) hb
    have hc' := mem_of_isElem (ne_empty_of_mem hx) hc
    rw [hval a b ha' hb', hval x c hx hc', hval b c hb' hc', hval a x ha' hx]
  · intro a ha
    have ha' := mem_of_isElem (ne_empty_of_mem hx) ha
    rw [hval a a ha' ha', (TARSKI.def1 x a).mp ha']
  · intro a b ha hb
    have hbeq : b = x := (TARSKI.def1 x b).mp hb
    rw [hbeq]
    exact ⟨x, x, hx, hx, hval a x ha hx, hval x a hx ha⟩
  · intro a b c _ hb hc _
    rw [(TARSKI.def1 x b).mp hb, (TARSKI.def1 x c).mp hc]
  · refine ⟨hunity, fun a b ha hb _ => ?_⟩
    have hu : SETWISEO.unity f (TARSKI.singleton x) = x :=
      (TARSKI.def1 x _).mp (mem_of_isElem (ne_empty_of_mem hx) (SETWISEO.unity_isElement hunity))
    rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb, hu]
    exact ⟨rfl, rfl⟩

/-! ## MultMagma attributes (Def10–Def20, Th4, Th6–Th7, Th10, Th13–Th15) -/

/-- Mizar MONOID_0:def 13–20: MultMagma attributes lifted from its multF BinOp. -/
def isIdempotentMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  BINOP_1.isIdempotent G.multF G.carrier

def isLeftInvertibleMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isLeftInvertibleOp G.multF G.carrier

def isRightInvertibleMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isRightInvertibleOp G.multF G.carrier

def isInvertibleMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isInvertibleOp G.multF G.carrier

def isLeftCancelableMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isLeftCancelableOp G.multF G.carrier

def isRightCancelableMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isRightCancelableOp G.multF G.carrier

def isCancelableMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isCancelableOp G.multF G.carrier

def isUniquelyDecomposableMagma (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  isUniquelyDecomposableOp G.multF G.carrier

/-- Mizar MONOID_0:def 10: G is unital ↔ G.multF is having_a_unity. -/
theorem def10 {G : ALGSTR_0.MultMagma.{u}} :
    GROUP_1.isUnital G ↔ SETWISEO.isHavingAUnity G.multF G.carrier := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, ⟨fun a ha => (h a ha).2, fun a ha => (h a ha).1⟩⟩
  · rintro ⟨e, he, hL, hR⟩
    exact ⟨e, he, fun a ha => ⟨hR a ha, hL a ha⟩⟩

/-- Mizar MONOID_0:def 11: G is commutative ↔ G.multF is commutative. -/
theorem def11 {G : ALGSTR_0.MultMagma.{u}} :
    GROUP_1.isCommutative G ↔ BINOP_1.isCommutative G.multF G.carrier :=
  Iff.rfl

/-- Mizar MONOID_0:4: G is unital → unity(G.multF) is_a_unity_wrt G.multF. -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hu : GROUP_1.isUnital G) :
    BINOP_1.is_a_unity_wrt (SETWISEO.unity G.multF G.carrier) G.multF G.carrier :=
  SETWISEO.unity_spec (def10.mp hu)

/-- Mizar MONOID_0:6: G is unital ↔ ∃ a ∈ G, ∀ b ∈ G, a * b = b ∧ b * a = b. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    GROUP_1.isUnital G ↔ ∃ a, a ∈ G.carrier ∧ ∀ b, b ∈ G.carrier →
      ALGSTR_0.mul G a b = b ∧ ALGSTR_0.mul G b a = b := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, mem_of_isElem hne he, fun b hb => ⟨(h b (SUBSET_1.isElement_of hb)).2, (h b (SUBSET_1.isElement_of hb)).1⟩⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, SUBSET_1.isElement_of he, fun b hb => ⟨(h b (mem_of_isElem hne hb)).2, (h b (mem_of_isElem hne hb)).1⟩⟩

/-- Mizar MONOID_0:7: G is idempotent ↔ ∀ a ∈ G, a * a = a. -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    isIdempotentMagma G ↔ ∀ a, a ∈ G.carrier → ALGSTR_0.mul G a a = a := by
  constructor
  · intro h a ha; exact h a (SUBSET_1.isElement_of ha)
  · intro h a ha; exact h a (mem_of_isElem hne ha)

/-- Mizar MONOID_0:10: G is invertible ↔ ∀ a b ∈ G, ∃ r l ∈ G, a * r = b ∧ l * a = b. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} :
    isInvertibleMagma G ↔ ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
      ∃ r l, r ∈ G.carrier ∧ l ∈ G.carrier ∧ ALGSTR_0.mul G a r = b ∧ ALGSTR_0.mul G l a = b :=
  Iff.rfl

/-- Mizar MONOID_0:13: G is cancelable ↔ ∀ a b c ∈ G, (a*b = a*c ∨ b*a = c*a) → b = c. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} :
    isCancelableMagma G ↔ ∀ a b c, a ∈ G.carrier → b ∈ G.carrier → c ∈ G.carrier →
      (ALGSTR_0.mul G a b = ALGSTR_0.mul G a c ∨ ALGSTR_0.mul G b a = ALGSTR_0.mul G c a) → b = c :=
  Iff.rfl

/-- Mizar MONOID_0:14: G is uniquely-decomposable ↔ G.multF has unity e ∧ (a*b = e → a = b ∧ b = e). -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} :
    isUniquelyDecomposableMagma G ↔
      SETWISEO.isHavingAUnity G.multF G.carrier ∧
      ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
        ALGSTR_0.mul G a b = SETWISEO.unity G.multF G.carrier →
          a = b ∧ b = SETWISEO.unity G.multF G.carrier :=
  Iff.rfl

/-- Mizar MONOID_0:15: For associative non empty G, G is invertible ↔ G is unital ∧ multF has inverseOp. -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hassoc : GROUP_1.isAssociative G) :
    isInvertibleMagma G ↔ GROUP_1.isUnital G ∧ FINSEQOP.isHavingAnInverseOp G.carrier G.multF := by
  constructor
  · intro hinv
    have ⟨x0, hx0⟩ : ∃ x, x ∈ G.carrier := by
      apply Classical.byContradiction; intro h; apply hne
      apply TARSKI.extensionality; intro x
      exact ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    obtain ⟨e, _, heG, _, hxe, _⟩ := hinv x0 x0 hx0 hx0
    have hxe' : ALGSTR_0.mul G x0 e = x0 := hxe
    have hright_id : ∀ b, b ∈ G.carrier → ALGSTR_0.mul G b e = b := by
      intro b hb
      obtain ⟨_, l, _, hlG, _, hlb⟩ := hinv x0 b hx0 hb
      have hlb' : ALGSTR_0.mul G l x0 = b := hlb
      rw [← hlb', hassoc l x0 e (SUBSET_1.isElement_of hlG) (SUBSET_1.isElement_of hx0) (SUBSET_1.isElement_of heG), hxe']
    obtain ⟨_, e', _, he'G, _, he'x⟩ := hinv x0 x0 hx0 hx0
    have he'x' : ALGSTR_0.mul G e' x0 = x0 := he'x
    have hleft_id : ∀ b, b ∈ G.carrier → ALGSTR_0.mul G e' b = b := by
      intro b hb
      obtain ⟨r, _, hrG, _, hxr, _⟩ := hinv x0 b hx0 hb
      have hxr' : ALGSTR_0.mul G x0 r = b := hxr
      rw [← hxr', ← hassoc e' x0 r (SUBSET_1.isElement_of he'G) (SUBSET_1.isElement_of hx0) (SUBSET_1.isElement_of hrG), he'x']
    have hee' : e' = e := by
      calc e' = ALGSTR_0.mul G e' e := (hright_id e' he'G).symm
        _ = e := hleft_id e heG
    subst hee'
    have hunital : GROUP_1.isUnital G :=
      (th6 hne).mpr ⟨e', he'G, fun b hb => ⟨hleft_id b hb, hright_id b hb⟩⟩
    have hu : SETWISEO.isHavingAUnity G.multF G.carrier := def10.mp hunital
    have hu_eq : SETWISEO.unity G.multF G.carrier = e' := by
      have hsp := SETWISEO.unity_spec hu
      have huG : SETWISEO.unity G.multF G.carrier ∈ G.carrier :=
        mem_of_isElem hne (SETWISEO.unity_isElement hu)
      calc SETWISEO.unity G.multF G.carrier = ALGSTR_0.mul G (SETWISEO.unity G.multF G.carrier) e' :=
            (hright_id _ huG).symm
        _ = e' := hsp.1 e' (SUBSET_1.isElement_of he'G)
    have hinv_ex : ∀ d, d ∈ G.carrier → ∃ inv, inv ∈ G.carrier ∧
        ALGSTR_0.mul G d inv = SETWISEO.unity G.multF G.carrier ∧
        ALGSTR_0.mul G inv d = SETWISEO.unity G.multF G.carrier := by
      intro d hd
      obtain ⟨r, l, hrG, hlG, hdr, hld⟩ := hinv d e' hd he'G
      have hdr' : ALGSTR_0.mul G d r = e' := hdr
      have hld' : ALGSTR_0.mul G l d = e' := hld
      have hlr : l = r := by
        calc l = ALGSTR_0.mul G l e' := (hright_id l hlG).symm
          _ = ALGSTR_0.mul G l (ALGSTR_0.mul G d r) := by rw [hdr']
          _ = ALGSTR_0.mul G (ALGSTR_0.mul G l d) r :=
              (hassoc l d r (SUBSET_1.isElement_of hlG) (SUBSET_1.isElement_of hd) (SUBSET_1.isElement_of hrG)).symm
          _ = ALGSTR_0.mul G e' r := by rw [hld']
          _ = r := hleft_id r hrG
      rw [hu_eq]
      exact ⟨r, hrG, hdr', hlr ▸ hld'⟩
    classical
    let f := fun d => if h : d ∈ G.carrier then Classical.choose (hinv_ex d h) else (∅ : TarskiSet.{u})
    obtain ⟨u, hufn, hudom, huapp⟩ := FUNCT_1.sch_Lambda G.carrier f
    have hurng : RELAT_1.rng u ⊆ G.carrier := by
      intro y hy
      rcases (mem_rng_iff_apply hufn).mp hy with ⟨d, hd, rfl⟩
      rw [hudom] at hd
      rw [huapp d hd]
      change (if h : d ∈ G.carrier then Classical.choose (hinv_ex d h) else ∅) ∈ G.carrier
      rw [dite_eq_left hd]
      exact (Classical.choose_spec (hinv_ex d hd)).1
    refine ⟨hunital, u, FUNCT_2.functionOf_of hufn hudom hurng, fun d hd => ?_⟩
    rw [huapp d hd]
    change BINOP_1.apply2 G.multF d (if h : d ∈ G.carrier then Classical.choose (hinv_ex d h) else ∅) =
           SETWISEO.unity G.multF G.carrier ∧
           BINOP_1.apply2 G.multF (if h : d ∈ G.carrier then Classical.choose (hinv_ex d h) else ∅) d =
           SETWISEO.unity G.multF G.carrier
    rw [dite_eq_left hd]
    exact (Classical.choose_spec (hinv_ex d hd)).2
  · rintro ⟨hunital, u, hu_unop, hinv_wrt⟩ a b ha hb
    have hu : SETWISEO.isHavingAUnity G.multF G.carrier := def10.mp hunital
    have hsp := SETWISEO.unity_spec hu
    have hua_mem : FUNCT_1.apply u a ∈ G.carrier := by
      have hdom : RELAT_1.dom u = G.carrier := hu_unop.2.1 hne
      have hrng : FUNCT_1.apply u a ∈ RELAT_1.rng u :=
        (mem_rng_iff_apply hu_unop.1.1).mpr ⟨a, hdom.symm ▸ ha, rfl⟩
      rcases (RELAT_1.rng_iff u _).mp hrng with ⟨p, hp⟩
      exact ((ZFMISC_1.th87).mp (hu_unop.1.2 _ hp)).2
    have hmul_ab : ALGSTR_0.mul G (FUNCT_1.apply u a) b ∈ G.carrier :=
      binOp_apply_mem G.multF_binOp hua_mem hb
    have hmul_ba : ALGSTR_0.mul G b (FUNCT_1.apply u a) ∈ G.carrier :=
      binOp_apply_mem G.multF_binOp hb hua_mem
    refine ⟨ALGSTR_0.mul G (FUNCT_1.apply u a) b, ALGSTR_0.mul G b (FUNCT_1.apply u a), hmul_ab, hmul_ba, ?_, ?_⟩
    · change ALGSTR_0.mul G a (ALGSTR_0.mul G (FUNCT_1.apply u a) b) = b
      rw [← hassoc a (FUNCT_1.apply u a) b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hua_mem) (SUBSET_1.isElement_of hb)]
      have h1 : ALGSTR_0.mul G a (FUNCT_1.apply u a) = SETWISEO.unity G.multF G.carrier := (hinv_wrt a ha).1
      rw [h1]; exact hsp.1 b (SUBSET_1.isElement_of hb)
    · change ALGSTR_0.mul G (ALGSTR_0.mul G b (FUNCT_1.apply u a)) a = b
      rw [hassoc b (FUNCT_1.apply u a) a (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hua_mem) (SUBSET_1.isElement_of ha)]
      have h2 : ALGSTR_0.mul G (FUNCT_1.apply u a) a = SETWISEO.unity G.multF G.carrier := (hinv_wrt a ha).2
      rw [h2]; exact hsp.2 b (SUBSET_1.isElement_of hb)

/-! ## Monoids and MonoidalExtensions (Def21–Def22, Th16–Th20) -/

/-- Mizar MONOID_0:mode Monoid = well-unital associative non empty multLoopStr. -/
def isMonoid (M : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  M.carrier ≠ (∅ : TarskiSet.{u}) ∧
  VECTSP_1.isWellUnital M ∧
  GROUP_1.isAssociative M.toMultMagma

/-- Mizar MONOID_0:def 21: M is well-unital ↔ 1.M is_a_unity_wrt M.multF. -/
theorem def21 {M : ALGSTR_0.MultLoopStr.{u}} :
    VECTSP_1.isWellUnital M ↔ BINOP_1.is_a_unity_wrt M.OneF M.multF M.carrier := by
  constructor
  · intro h; exact ⟨fun a ha => (h a ha).2, fun a ha => (h a ha).1⟩
  · rintro ⟨hL, hR⟩ a ha; exact ⟨hR a ha, hL a ha⟩

/-- Mizar MONOID_0:16: M is well-unital ↔ ∀ a ∈ M, (1.M) * a = a ∧ a * (1.M) = a. -/
theorem th16 {M : ALGSTR_0.MultLoopStr.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u})) :
    VECTSP_1.isWellUnital M ↔ ∀ a, a ∈ M.carrier →
      ALGSTR_0.mul M.toMultMagma M.OneF a = a ∧ ALGSTR_0.mul M.toMultMagma a M.OneF = a := by
  constructor
  · intro h a ha; exact ⟨(h a (SUBSET_1.isElement_of ha)).2, (h a (SUBSET_1.isElement_of ha)).1⟩
  · intro h a ha; exact ⟨(h a (mem_of_isElem hne ha)).2, (h a (mem_of_isElem hne ha)).1⟩

/-- Mizar MONOID_0:17: For well-unital non empty M, 1.M = the_unity_wrt M.multF. -/
theorem th17 {M : ALGSTR_0.MultLoopStr.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hwu : VECTSP_1.isWellUnital M) :
    M.OneF = SETWISEO.unity M.multF M.carrier := by
  have hu : SETWISEO.isHavingAUnity M.multF M.carrier :=
    def10.mp (VECTSP_1.isWellUnital_isUnital hwu)
  have hsp := SETWISEO.unity_spec hu
  have huM : SETWISEO.unity M.multF M.carrier ∈ M.carrier :=
    mem_of_isElem hne (SETWISEO.unity_isElement hu)
  have h1M : M.OneF ∈ M.carrier := mem_of_isElem hne M.oneF_elem
  calc M.OneF = ALGSTR_0.mul M.toMultMagma (SETWISEO.unity M.multF M.carrier) M.OneF :=
        (hsp.1 M.OneF (SUBSET_1.isElement_of h1M)).symm
    _ = SETWISEO.unity M.multF M.carrier := ((th16 hne).mp hwu _ huM).2

/-- Mizar MONOID_0:def 22: M is a MonoidalExtension of G if M.toMultMagma = G. -/
def isMonoidalExtension (M : ALGSTR_0.MultLoopStr.{u}) (G : ALGSTR_0.MultMagma.{u}) : Prop :=
  M.toMultMagma = G

/-- Mizar MONOID_0:18: A MonoidalExtension M of G shares carrier, multF, and multiplication. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} {M : ALGSTR_0.MultLoopStr.{u}}
    (h : isMonoidalExtension M G) :
    M.carrier = G.carrier ∧ M.multF = G.multF ∧
    ∀ a b, ALGSTR_0.mul M.toMultMagma a b = ALGSTR_0.mul G a b := by
  refine ⟨congrArg (fun X => X.carrier) h, congrArg (fun X => X.multF) h, fun a b => ?_⟩
  rw [h]

/-- Mizar MONOID_0:19: A MonoidalExtension M of G inherits unital, commutative, associative,
    invertible, uniquely-decomposable, and cancelable. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} {M : ALGSTR_0.MultLoopStr.{u}}
    (h : isMonoidalExtension M G) :
    (GROUP_1.isUnital G → GROUP_1.isUnital M.toMultMagma) ∧
    (GROUP_1.isCommutative G → GROUP_1.isCommutative M.toMultMagma) ∧
    (GROUP_1.isAssociative G → GROUP_1.isAssociative M.toMultMagma) ∧
    (isInvertibleMagma G → isInvertibleMagma M.toMultMagma) ∧
    (isUniquelyDecomposableMagma G → isUniquelyDecomposableMagma M.toMultMagma) ∧
    (isCancelableMagma G → isCancelableMagma M.toMultMagma) := by
  rw [h]; exact ⟨id, id, id, id, id, id⟩

/-- Mizar MONOID_0:20: Any two well-unital MonoidalExtensions of a unital non empty G are equal. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} {M1 M2 : ALGSTR_0.MultLoopStr.{u}}
    (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : isMonoidalExtension M1 G) (h2 : isMonoidalExtension M2 G)
    (hwu1 : VECTSP_1.isWellUnital M1) (hwu2 : VECTSP_1.isWellUnital M2) :
    M1 = M2 := by
  have hne1 : M1.carrier ≠ (∅ : TarskiSet.{u}) := (th18 h1).1.symm ▸ hne
  have hne2 : M2.carrier ≠ (∅ : TarskiSet.{u}) := (th18 h2).1.symm ▸ hne
  have hone : M1.OneF = M2.OneF := by
    rw [th17 hne1 hwu1, th17 hne2 hwu2, (th18 h1).1, (th18 h1).2.1, (th18 h2).1, (th18 h2).2.1]
  have hmg : M1.toMultMagma = M2.toMultMagma := h1.trans h2.symm
  have hcarr : M1.carrier = M2.carrier := congrArg (fun X => X.carrier) hmg
  have hmf : M1.multF = M2.multF := congrArg (fun X => X.multF) hmg
  cases M1 with | mk o1 m1 b1 =>
  cases M2 with | mk o2 m2 b2 =>
  cases o1 with | mk s1 f1 e1 =>
  cases o2 with | mk s2 f2 e2 =>
  cases s1; cases s2
  simp only at hcarr hmf hone
  subst hcarr; subst hmf; subst hone
  rfl

/-! ## SubStr and MonoidalSubStr (Def23–Def25, Th21, Th23–Th26, Th28, Th30–Th37) -/

/-- Mizar MONOID_0:def 23: H is a SubStr of G if H.multF ⊆ G.multF. -/
def isSubStr (H G : ALGSTR_0.MultMagma.{u}) : Prop :=
  H.multF ⊆ G.multF

/-- Mizar MONOID_0:def 24 & def 25: N is a MonoidalSubStr of M if N.multF ⊆ M.multF ∧ N.OneF = M.OneF. -/
def isMonoidalSubStr (N M : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  N.multF ⊆ M.multF ∧ N.OneF = M.OneF

/-- Mizar MONOID_0:21: Every MonoidalSubStr of M is a SubStr of M. -/
theorem th21 {N M : ALGSTR_0.MultLoopStr.{u}} (h : isMonoidalSubStr N M) :
    isSubStr N.toMultMagma M.toMultMagma := h.1

/-- Mizar MONOID_0:23: If H is a SubStr of G (and N a MonoidalSubStr of M), carrier ⊆ carrier. -/
theorem th23 {H G : ALGSTR_0.MultMagma.{u}} (h : isSubStr H G) :
    H.carrier ⊆ G.carrier :=
  carrier_sub_of_multF_sub h

/-- Mizar MONOID_0:24: For non empty SubStr H of G, H.multF = G.multF || H.carrier. -/
theorem th24 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) :
    H.multF = REALSET1.restrictBinOp G.multF H.carrier := by
  have hHsubG := th23 hsub
  have hclosed : ∀ a b, a ∈ H.carrier → b ∈ H.carrier → BINOP_1.apply2 G.multF a b ∈ H.carrier := by
    intro a b ha hb
    rw [← binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hb]
    exact binOp_apply_mem H.multF_binOp ha hb
  have ⟨hRbin, _, hRapp⟩ := restrictBinOp_eq G.multF_binOp hHne hHsubG hclosed
  apply FUNCT_1.th2 H.multF_binOp.1.1 hRbin.1.1
  · rw [binOp_dom H.multF_binOp hHne, binOp_dom hRbin hHne]
  · intro p hp
    rw [binOp_dom H.multF_binOp hHne] at hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
    change BINOP_1.apply2 H.multF a b = BINOP_1.apply2 (REALSET1.restrictBinOp G.multF H.carrier) a b
    rw [hRapp a b ha hb]
    exact binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hb

/-- Mizar MONOID_0:25: For SubStr H of G and a, b ∈ H, a *_H b = a *_G b. -/
theorem th25 {H G : ALGSTR_0.MultMagma.{u}} (hsub : isSubStr H G)
    {a b : TarskiSet.{u}} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) :
    ALGSTR_0.mul H a b = ALGSTR_0.mul G a b :=
  binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hb

/-- Mizar MONOID_0:26: Two non empty SubStrs H1, H2 of G with the same carrier are equal. -/
theorem th26 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1ne : H1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : isSubStr H1 G) (h2 : isSubStr H2 G)
    (hcarr : H1.carrier = H2.carrier) :
    H1 = H2 := by
  have h2ne : H2.carrier ≠ (∅ : TarskiSet.{u}) := hcarr ▸ h1ne
  have hmf : H1.multF = H2.multF := by
    rw [th24 h1ne h1, th24 h2ne h2, hcarr]
  cases H1 with | mk s1 m1 b1 =>
  cases H2 with | mk s2 m2 b2 =>
  cases s1; cases s2
  simp only at hcarr hmf
  subst hcarr; subst hmf; rfl

/-- Mizar MONOID_0:28: If H1, H2 are non empty SubStrs of G with carrier H1 ⊆ carrier H2,
    then H1 is a SubStr of H2. -/
theorem th28 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1ne : H1.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : isSubStr H1 G) (h2 : isSubStr H2 G)
    (hsub : H1.carrier ⊆ H2.carrier) :
    isSubStr H1 H2 := by
  intro p hp
  rcases H1.multF_binOp.1.1.1 p hp with ⟨ab, y, rfl⟩
  have hab : ab ∈ RELAT_1.dom H1.multF := (RELAT_1.dom_iff H1.multF ab).mpr ⟨y, hp⟩
  rw [binOp_dom H1.multF_binOp h1ne] at hab
  rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
  have hy : y = ALGSTR_0.mul H1 a b := ((FUNCT_1.th1 H1.multF_binOp.1.1.2).mp hp).2
  have hy2 : y = ALGSTR_0.mul H2 a b := by
    rw [hy, th25 h1 ha hb, ← th25 h2 (hsub a ha) (hsub b hb)]
  have h2ne : H2.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (hsub a ha)
  have hab2 : TARSKI.pair a b ∈ RELAT_1.dom H2.multF := by
    rw [binOp_dom H2.multF_binOp h2ne]; exact (ZFMISC_1.th87).mpr ⟨hsub a ha, hsub b hb⟩
  exact (FUNCT_1.th1 H2.multF_binOp.1.1.2).mpr ⟨hab2, hy2⟩

/-- Mizar MONOID_0:30: If G is unital and unity(G) ∈ H for non empty SubStr H of G,
    then H is unital and unity(G) = unity(H). -/
theorem th30 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) (huG : GROUP_1.isUnital G)
    (heH : SETWISEO.unity G.multF G.carrier ∈ H.carrier) :
    GROUP_1.isUnital H ∧ SETWISEO.unity G.multF G.carrier = SETWISEO.unity H.multF H.carrier := by
  have hspG := SETWISEO.unity_spec (def10.mp huG)
  have hHsubG := th23 hsub
  have huH : GROUP_1.isUnital H := (th6 hHne).mpr ⟨SETWISEO.unity G.multF G.carrier, heH, fun b hb => by
    rw [th25 hsub heH hb, th25 hsub hb heH]
    exact ⟨hspG.1 b (SUBSET_1.isElement_of (hHsubG b hb)), hspG.2 b (SUBSET_1.isElement_of (hHsubG b hb))⟩⟩
  refine ⟨huH, ?_⟩
  have hspH := SETWISEO.unity_spec (def10.mp huH)
  have he'H : SETWISEO.unity H.multF H.carrier ∈ H.carrier :=
    mem_of_isElem hHne (SETWISEO.unity_isElement (def10.mp huH))
  calc SETWISEO.unity G.multF G.carrier
      = ALGSTR_0.mul H (SETWISEO.unity G.multF G.carrier) (SETWISEO.unity H.multF H.carrier) :=
        (hspH.2 _ (SUBSET_1.isElement_of heH)).symm
    _ = ALGSTR_0.mul G (SETWISEO.unity G.multF G.carrier) (SETWISEO.unity H.multF H.carrier) :=
        th25 hsub heH he'H
    _ = SETWISEO.unity H.multF H.carrier :=
        hspG.1 _ (SUBSET_1.isElement_of (hHsubG _ he'H))

/-- Mizar MONOID_0:31: Every non empty MonoidalSubStr N of a well-unital M is well-unital. -/
theorem th31 {N M : ALGSTR_0.MultLoopStr.{u}} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isMonoidalSubStr N M) (hwu : VECTSP_1.isWellUnital M) :
    VECTSP_1.isWellUnital N := by
  have hNsubM := th23 (th21 hsub)
  refine (th16 hNne).mpr fun a ha => ?_
  have h1N : N.OneF ∈ N.carrier := mem_of_isElem hNne N.oneF_elem
  rw [th25 (th21 hsub) h1N ha, th25 (th21 hsub) ha h1N, hsub.2]
  exact (th16 hMne).mp hwu a (hNsubM a ha)

/-- Mizar MONOID_0:32: SubStr H of commutative G is commutative. -/
theorem th32 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) (hcomm : GROUP_1.isCommutative G) :
    GROUP_1.isCommutative H := by
  have hHsubG := th23 hsub
  intro a b ha hb
  have ha' := mem_of_isElem hHne ha
  have hb' := mem_of_isElem hHne hb
  rw [th25 hsub ha' hb', th25 hsub hb' ha']
  exact hcomm a b (SUBSET_1.isElement_of (hHsubG a ha')) (SUBSET_1.isElement_of (hHsubG b hb'))

/-- Mizar MONOID_0:33: SubStr H of associative G is associative. -/
theorem th33 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) (hassoc : GROUP_1.isAssociative G) :
    GROUP_1.isAssociative H := by
  have hHsubG := th23 hsub
  intro a b c ha hb hc
  have ha' := mem_of_isElem hHne ha
  have hb' := mem_of_isElem hHne hb
  have hc' := mem_of_isElem hHne hc
  have hab : ALGSTR_0.mul H a b ∈ H.carrier := binOp_apply_mem H.multF_binOp ha' hb'
  have hbc : ALGSTR_0.mul H b c ∈ H.carrier := binOp_apply_mem H.multF_binOp hb' hc'
  rw [th25 hsub hab hc', th25 hsub ha' hb', th25 hsub ha' hbc, th25 hsub hb' hc']
  exact hassoc a b c (SUBSET_1.isElement_of (hHsubG a ha'))
    (SUBSET_1.isElement_of (hHsubG b hb')) (SUBSET_1.isElement_of (hHsubG c hc'))

/-- Mizar MONOID_0:34: SubStr H of idempotent G is idempotent. -/
theorem th34 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) (hid : isIdempotentMagma G) :
    isIdempotentMagma H := by
  have hHsubG := th23 hsub
  refine (th7 hHne).mpr fun a ha => ?_
  rw [th25 hsub ha ha]
  exact hid a (SUBSET_1.isElement_of (hHsubG a ha))

/-- Mizar MONOID_0:35: SubStr H of cancelable G is cancelable. -/
theorem th35 {H G : ALGSTR_0.MultMagma.{u}}
    (hsub : isSubStr H G) (hcanc : isCancelableMagma G) :
    isCancelableMagma H := by
  have hHsubG := th23 hsub
  intro a b c ha hb hc h
  rw [binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hb,
      binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hc,
      binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub hb ha,
      binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub hc ha] at h
  exact hcanc a b c (hHsubG a ha) (hHsubG b hb) (hHsubG c hc) h

/-- Mizar MONOID_0:36: If unity(G) ∈ H and G is uniquely-decomposable, then H is uniquely-decomposable. -/
theorem th36 {H G : ALGSTR_0.MultMagma.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr H G) (heH : SETWISEO.unity G.multF G.carrier ∈ H.carrier)
    (hud : isUniquelyDecomposableMagma G) :
    isUniquelyDecomposableMagma H := by
  have hHsubG := th23 hsub
  have ⟨huH, heq⟩ := th30 hHne hsub (def10.mpr hud.1) heH
  refine ⟨def10.mp huH, fun a b ha hb hab => ?_⟩
  rw [← heq] at hab ⊢
  rw [binOp_eq_of_sub G.multF_binOp H.multF_binOp hsub ha hb] at hab
  exact hud.2 a b (hHsubG a ha) (hHsubG b hb) hab

/-- Mizar MONOID_0:37: Every non empty MonoidalSubStr N of well-unital uniquely-decomposable M
    is uniquely-decomposable. -/
theorem th37 {N M : ALGSTR_0.MultLoopStr.{u}} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isMonoidalSubStr N M) (hwu : VECTSP_1.isWellUnital M)
    (hud : isUniquelyDecomposableMagma M.toMultMagma) :
    isUniquelyDecomposableMagma N.toMultMagma := by
  have heN : SETWISEO.unity M.multF M.carrier ∈ N.carrier := by
    rw [← th17 hMne hwu, ← hsub.2]
    exact mem_of_isElem hNne N.oneF_elem
  exact th36 hNne (th21 hsub) heN hud

/-! ## Concrete Monoids: <REAL,+>, <NAT,+>, <REAL,*>, <NAT,*> (Def26–Def33, Th39–Th54) -/

/-- Mizar MONOID_0:def 26: <REAL,+> = multMagma(# REAL, addreal #). -/
noncomputable def REAL_add : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.REAL, multF := BINOP_2.addreal, multF_binOp := BINOP_2.addreal_isBinOp }

theorem REAL_add_props :
    REAL_add.{u}.carrier ≠ (∅ : TarskiSet.{u}) ∧
    GROUP_1.isUnital REAL_add.{u} ∧
    GROUP_1.isCommutative REAL_add.{u} ∧
    GROUP_1.isAssociative REAL_add.{u} := by
  have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.th19 ∅ ORDINAL1.empty_isNatural
  exact ⟨ne_empty_of_mem h0r, def10.mpr BINOP_2.addreal_having_a_unity,
         BINOP_2.addreal_isCommutative,
         fun a b c ha hb hc => (BINOP_2.addreal_isAssociative a b c ha hb hc).symm⟩

/-- Mizar MONOID_0:39: For non empty SubStr N of <REAL,+> and x, y ∈ N, x *_N y = x + y. -/
theorem th39 {N : ALGSTR_0.MultMagma.{u}} (hsub : isSubStr N REAL_add.{u})
    {x y : TarskiSet.{u}} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    ALGSTR_0.mul N x y = XCMPLX_0.add x y := by
  have hNsubR := th23 hsub
  rw [th25 hsub hx hy]
  exact BINOP_2.def9 (hNsubR x hx) (hNsubR y hy)

/-- Mizar MONOID_0:40: For unital non empty SubStr N of <REAL,+>, unity(N) = 0. -/
theorem th40 {N : ALGSTR_0.MultMagma.{u}} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : isSubStr N REAL_add.{u}) (huN : GROUP_1.isUnital N) :
    SETWISEO.unity N.multF N.carrier = (∅ : TarskiSet.{u}) := by
  have hNsubR := th23 hsub
  have hsp := SETWISEO.unity_spec (def10.mp huN)
  have heN : SETWISEO.unity N.multF N.carrier ∈ N.carrier :=
    mem_of_isElem hNne (SETWISEO.unity_isElement (def10.mp huN))
  have heR : SETWISEO.unity N.multF N.carrier ∈ NUMBERS.REAL := hNsubR _ heN
  have heC : XCMPLX_0.isComplex (SETWISEO.unity N.multF N.carrier) := XCMPLX_0.real_isComplex heR
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.th19 ∅ ORDINAL1.empty_isNatural
  have h0C : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XCMPLX_0.real_isComplex h0R
  have hee : XCMPLX_0.add (SETWISEO.unity N.multF N.carrier) (SETWISEO.unity N.multF N.carrier) =
      SETWISEO.unity N.multF N.carrier := by
    rw [← th39 hsub heN heN]
    exact hsp.1 _ (SUBSET_1.isElement_of heN)
  have hadd0 : XCMPLX_0.add (∅ : TarskiSet.{u}) (SETWISEO.unity N.multF N.carrier) =
      SETWISEO.unity N.multF N.carrier := by
    have h0u : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addreal NUMBERS.REAL := by
      have h2 := BINOP_2.th2
      have hsp := BINOP_1.def8 BINOP_2.addreal_having_a_unity
      rwa [h2] at hsp
    rw [← BINOP_2.def9 h0R heR]
    exact h0u.1 _ (SUBSET_1.isElement_of heR)
  exact XCMPLX_1.th2 heC h0C heC (hee.trans hadd0.symm)

/-- Mizar MONOID_0:def 27: <NAT,+> = multMagma(# NAT, addnat #). -/
noncomputable def NAT_add : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.NAT, multF := BINOP_2.addnat, multF_binOp := BINOP_2.addnat_isBinOp }

/-- Mizar MONOID_0:def 28: <NAT,+,0> = multLoopStr(# NAT, addnat, 0 #). -/
noncomputable def NAT_add_0 : ALGSTR_0.MultLoopStr.{u} :=
  { carrier := NUMBERS.NAT,
    OneF := (∅ : TarskiSet.{u}),
    oneF_elem := SUBSET_1.isElement_of ORDINAL1.empty_isNatural,
    multF := BINOP_2.addnat,
    multF_binOp := BINOP_2.addnat_isBinOp }

/-- Mizar MONOID_0:43: <NAT,+> = multMagma(# NAT, addnat #) and x ∈ <NAT,+,0> ↔ x ∈ NAT. -/
theorem th43 (x : TarskiSet.{u}) :
    NAT_add.{u} = { carrier := NUMBERS.NAT, multF := BINOP_2.addnat, multF_binOp := BINOP_2.addnat_isBinOp } ∧
    (x ∈ NAT_add_0.{u}.carrier ↔ x ∈ NUMBERS.NAT) :=
  ⟨rfl, Iff.rfl⟩

/-- Mizar MONOID_0:def 30: <REAL,*> = multMagma(# REAL, multreal #). -/
noncomputable def REAL_mul : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.REAL, multF := BINOP_2.multreal, multF_binOp := BINOP_2.multreal_isBinOp }

/-- Mizar MONOID_0:50: For non empty SubStr N of <REAL,*> and x, y ∈ N, x *_N y = x * y. -/
theorem th50 {N : ALGSTR_0.MultMagma.{u}} (hsub : isSubStr N REAL_mul.{u})
    {x y : TarskiSet.{u}} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    ALGSTR_0.mul N x y = XCMPLX_0.mul x y := by
  have hNsubR := th23 hsub
  rw [th25 hsub hx hy]
  exact BINOP_2.def11 (hNsubR x hx) (hNsubR y hy)

/-- Mizar MONOID_0:def 31: <NAT,*> = multMagma(# NAT, multnat #). -/
noncomputable def NAT_mul : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.NAT, multF := BINOP_2.multnat, multF_binOp := BINOP_2.multnat_isBinOp }

/-- Mizar MONOID_0:def 32: <NAT,*,1> = multLoopStr(# NAT, multnat, 1 #). -/
noncomputable def NAT_mul_1 : ALGSTR_0.MultLoopStr.{u} :=
  { carrier := NUMBERS.NAT,
    OneF := FUNCT_3.one,
    oneF_elem := SUBSET_1.isElement_of (by
      have h1 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro z
        rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
        exact ⟨fun hz => Or.inr hz, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff z).mp he)) id⟩
      rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural),
    multF := BINOP_2.multnat,
    multF_binOp := BINOP_2.multnat_isBinOp }

/-- Mizar MONOID_0:52: <NAT,*> = multMagma(# NAT, multnat #) and m1 * m2 = n1 * n2. -/
theorem th52 {n1 n2 : TarskiSet.{u}} (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    NAT_mul.{u} = { carrier := NUMBERS.NAT, multF := BINOP_2.multnat, multF_binOp := BINOP_2.multnat_isBinOp } ∧
    ALGSTR_0.mul NAT_mul.{u} n1 n2 = XCMPLX_0.mul n1 n2 :=
  ⟨rfl, BINOP_2.def24 h1 h2⟩

/-- Mizar MONOID_0:54: the_unity_wrt multF of <NAT,*> = 1. -/
theorem th54 : SETWISEO.unity NAT_mul.{u}.multF NAT_mul.{u}.carrier = FUNCT_3.one := by
  have h1nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
    have h1 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z
      rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun hz => Or.inr hz, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff z).mp he)) id⟩
    rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
  have hne : NUMBERS.NAT ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem h1nat
  have hu := BINOP_2.multnat_having_a_unity
  have hsp := SETWISEO.unity_spec hu
  have huN : SETWISEO.unity BINOP_2.multnat NUMBERS.NAT ∈ NUMBERS.NAT :=
    mem_of_isElem hne (SETWISEO.unity_isElement hu)
  have h1u : BINOP_1.is_a_unity_wrt FUNCT_3.one BINOP_2.multnat NUMBERS.NAT := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have ha' : ORDINAL1.isNatural a := mem_of_isElem hne ha
      rw [BINOP_2.def24 h1nat ha']
      have h1r : FUNCT_3.one ∈ NUMBERS.REAL := NUMBERS.th19 _ h1nat
      have har : a ∈ NUMBERS.REAL := NUMBERS.th19 _ ha'
      have hspR := BINOP_1.def8 BINOP_2.multreal_having_a_unity
      rw [BINOP_2.th7] at hspR
      rw [← BINOP_2.def11 h1r har]
      exact hspR.1 a (SUBSET_1.isElement_of har)
    · have ha' : ORDINAL1.isNatural a := mem_of_isElem hne ha
      rw [BINOP_2.def24 ha' h1nat]
      have h1r : FUNCT_3.one ∈ NUMBERS.REAL := NUMBERS.th19 _ h1nat
      have har : a ∈ NUMBERS.REAL := NUMBERS.th19 _ ha'
      have hspR := BINOP_1.def8 BINOP_2.multreal_having_a_unity
      rw [BINOP_2.th7] at hspR
      rw [← BINOP_2.def11 har h1r]
      exact hspR.2 a (SUBSET_1.isElement_of har)
  calc SETWISEO.unity BINOP_2.multnat NUMBERS.NAT
      = BINOP_1.apply2 BINOP_2.multnat (SETWISEO.unity BINOP_2.multnat NUMBERS.NAT) FUNCT_3.one :=
        (h1u.2 _ (SUBSET_1.isElement_of huN)).symm
    _ = FUNCT_3.one := hsp.1 FUNCT_3.one (SUBSET_1.isElement_of h1nat)

/-! ## Free Monoid D*+^ (Def34–Def36, Th60, Th63) -/

/-- Mizar MONOID_0:def 36: D-concatenation on D*. -/
noncomputable def concatOp (D : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D))
    (fun z => FINSEQ_1.concat (XTUPLE_0.fst z) (XTUPLE_0.snd z)))

theorem concatOp_spec (D : TarskiSet.{u}) :
    BINOP_1.isBinOp (concatOp D) (FINSEQ_1.finSeqs D) ∧
    ∀ p q, p ∈ FINSEQ_1.finSeqs D → q ∈ FINSEQ_1.finSeqs D →
      BINOP_1.apply2 (concatOp D) p q = FINSEQ_1.concat p q := by
  have ⟨hfn, hdom, happ⟩ : FUNCT_1.isFunction (concatOp D) ∧
      RELAT_1.dom (concatOp D) = ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D) ∧
      ∀ z, z ∈ ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D) →
        FUNCT_1.apply (concatOp D) z = FINSEQ_1.concat (XTUPLE_0.fst z) (XTUPLE_0.snd z) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda
      (ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D))
      (fun z => FINSEQ_1.concat (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  have hrng : RELAT_1.rng (concatOp D) ⊆ FINSEQ_1.finSeqs D := by
    intro y hy
    rcases (mem_rng_iff_apply hfn).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rw [happ z hz]
    rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨p, q, hp, hq, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hp' := (FINSEQ_1.def11 D _).mp hp
    have hq' := (FINSEQ_1.def11 D _).mp hq
    refine (FINSEQ_1.def11 D _).mpr ⟨FINSEQ_1.concat_isFinSequence hp'.1 hq'.1, fun w hw => ?_⟩
    rw [FINSEQ_1.th31 hp'.1 hq'.1, XBOOLE_0.def3] at hw
    exact hw.elim (hp'.2 w) (hq'.2 w)
  refine ⟨FUNCT_2.functionOf_of hfn hdom hrng, fun p q hp hq => ?_⟩
  have hz : TARSKI.pair p q ∈ ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D) :=
    (ZFMISC_1.th87).mpr ⟨hp, hq⟩
  have h := happ (TARSKI.pair p q) hz
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h
  exact h

/-- Mizar MONOID_0:def 34: D*+^ = multMagma(# D*, D-concatenation #). -/
noncomputable def freeMagma (D : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  { carrier := FINSEQ_1.finSeqs D, multF := concatOp D, multF_binOp := (concatOp_spec D).1 }

/-- Mizar MONOID_0:def 35: D*+^+<0> = multLoopStr(# D*, D-concatenation, {} #). -/
noncomputable def freeMonoid (D : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} :=
  { carrier := FINSEQ_1.finSeqs D,
    OneF := (∅ : TarskiSet.{u}),
    oneF_elem := SUBSET_1.isElement_of (FINSEQ_1.th49 D),
    multF := concatOp D,
    multF_binOp := (concatOp_spec D).1 }

theorem freeMagma_isUnital (D : TarskiSet.{u}) : GROUP_1.isUnital (freeMagma D) := by
  have hne : (freeMagma D).carrier ≠ (∅ : TarskiSet.{u}) := FINSEQ_1.finSeqs_nonempty D
  refine (th6 hne).mpr ⟨∅, FINSEQ_1.th49 D, fun p hp => ?_⟩
  have hpseq : FINSEQ_1.isFinSequence p := ((FINSEQ_1.def11 D p).mp hp).1
  change BINOP_1.apply2 (concatOp D) ∅ p = p ∧ BINOP_1.apply2 (concatOp D) p ∅ = p
  rw [(concatOp_spec D).2 ∅ p (FINSEQ_1.th49 D) hp, (concatOp_spec D).2 p ∅ hp (FINSEQ_1.th49 D)]
  exact ⟨FINSEQ_1.th34 hpseq |>.2, (FINSEQ_1.th34 hpseq).1⟩

/-- Mizar MONOID_0:60: the_unity_wrt multF of D*+^ = {}. -/
theorem th60 (D : TarskiSet.{u}) :
    SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier = (∅ : TarskiSet.{u}) := by
  have hne : (freeMagma D).carrier ≠ (∅ : TarskiSet.{u}) := FINSEQ_1.finSeqs_nonempty D
  have hu : SETWISEO.isHavingAUnity (freeMagma D).multF (freeMagma D).carrier :=
    def10.mp (freeMagma_isUnital D)
  have hsp := SETWISEO.unity_spec hu
  have huD : SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier ∈ FINSEQ_1.finSeqs D :=
    mem_of_isElem hne (SETWISEO.unity_isElement hu)
  have huseq : FINSEQ_1.isFinSequence (SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier) :=
    ((FINSEQ_1.def11 D _).mp huD).1
  calc SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier
      = FINSEQ_1.concat (SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier) ∅ :=
        (FINSEQ_1.th34 huseq).1.symm
    _ = BINOP_1.apply2 (concatOp D) (SETWISEO.unity (freeMagma D).multF (freeMagma D).carrier) ∅ :=
        ((concatOp_spec D).2 _ ∅ huD (FINSEQ_1.th49 D)).symm
    _ = ∅ := hsp.1 ∅ (SUBSET_1.isElement_of (FINSEQ_1.th49 D))

/-- Mizar MONOID_0:63: For SubStr F of D*+^ and p, q ∈ F, p [*] q = p ^ q. -/
theorem th63 {D : TarskiSet.{u}} {F : ALGSTR_0.MultMagma.{u}}
    (hsub : isSubStr F (freeMagma D)) {p q : TarskiSet.{u}}
    (hp : p ∈ F.carrier) (hq : q ∈ F.carrier) :
    ALGSTR_0.mul F p q = FINSEQ_1.concat p q := by
  have hFsub := th23 hsub
  rw [th25 hsub hp hq]
  exact (concatOp_spec D).2 p q (hFsub p hp) (hFsub q hq)

/-! ## Function Monoids: GPFuncs X, MPFuncs X, GFuncs X, MFuncs X, GPerms X (Def37–Def42, Th69–Th78) -/

private theorem comp_mem_PFuncs {X f g : TarskiSet.{u}}
    (hf : f ∈ PARTFUN1.PFuncs X X) (hg : g ∈ PARTFUN1.PFuncs X X) :
    RELAT_1.comp g f ∈ PARTFUN1.PFuncs X X := by
  rcases (PARTFUN1.def3 X X f).mp hf with ⟨_, hffn, rfl, _, hfrng⟩
  rcases (PARTFUN1.def3 X X g).mp hg with ⟨_, hgfn, rfl, hgdom, _⟩
  have hfn : FUNCT_1.isFunction (RELAT_1.comp g f) := FUNCT_1.comp_isFunction hgfn hffn
  have hdom : RELAT_1.dom (RELAT_1.comp g f) ⊆ X := by
    intro x hx
    rcases (RELAT_1.dom_iff _ x).mp hx with ⟨z, hxz⟩
    rcases (RELAT_1.def8 g f x z).mp hxz with ⟨y, hxy, _⟩
    exact hgdom x ((RELAT_1.dom_iff g x).mpr ⟨y, hxy⟩)
  have hrng : RELAT_1.rng (RELAT_1.comp g f) ⊆ X := by
    intro z hz
    rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
    rcases (RELAT_1.def8 g f x z).mp hxz with ⟨y, _, hyz⟩
    exact hfrng z ((RELAT_1.rng_iff f z).mpr ⟨y, hyz⟩)
  exact (PARTFUN1.def3 X X _).mpr ⟨RELAT_1.comp g f, hfn, rfl, hdom, hrng⟩

/-- Mizar MONOID_0:def 39: X-composition on PFuncs(X, X), sending (f, g) ↦ g (*) f = RELAT_1.comp g f. -/
noncomputable def compOp (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (PARTFUN1.PFuncs X X) (PARTFUN1.PFuncs X X))
    (fun z => RELAT_1.comp (XTUPLE_0.snd z) (XTUPLE_0.fst z)))

theorem compOp_spec (X : TarskiSet.{u}) :
    BINOP_1.isBinOp (compOp X) (PARTFUN1.PFuncs X X) ∧
    ∀ f g, f ∈ PARTFUN1.PFuncs X X → g ∈ PARTFUN1.PFuncs X X →
      BINOP_1.apply2 (compOp X) f g = RELAT_1.comp g f := by
  have ⟨hfn, hdom, happ⟩ : FUNCT_1.isFunction (compOp X) ∧
      RELAT_1.dom (compOp X) = ZFMISC_1.product (PARTFUN1.PFuncs X X) (PARTFUN1.PFuncs X X) ∧
      ∀ z, z ∈ ZFMISC_1.product (PARTFUN1.PFuncs X X) (PARTFUN1.PFuncs X X) →
        FUNCT_1.apply (compOp X) z = RELAT_1.comp (XTUPLE_0.snd z) (XTUPLE_0.fst z) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda
      (ZFMISC_1.product (PARTFUN1.PFuncs X X) (PARTFUN1.PFuncs X X))
      (fun z => RELAT_1.comp (XTUPLE_0.snd z) (XTUPLE_0.fst z)))
  have hrng : RELAT_1.rng (compOp X) ⊆ PARTFUN1.PFuncs X X := by
    intro y hy
    rcases (mem_rng_iff_apply hfn).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rw [happ z hz]
    rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨f, g, hf, hg, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact comp_mem_PFuncs hf hg
  refine ⟨FUNCT_2.functionOf_of hfn hdom hrng, fun f g hf hg => ?_⟩
  have hz : TARSKI.pair f g ∈ ZFMISC_1.product (PARTFUN1.PFuncs X X) (PARTFUN1.PFuncs X X) :=
    (ZFMISC_1.th87).mpr ⟨hf, hg⟩
  have h := happ (TARSKI.pair f g) hz
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h
  exact h

theorem id_mem_PFuncs (X : TarskiSet.{u}) : RELAT_1.id X ∈ PARTFUN1.PFuncs X X := by
  have hid := FUNCT_2.id_isPermutation X
  refine (PARTFUN1.def3 X X _).mpr ⟨RELAT_1.id X, hid.1.1.1, rfl, fun x hx => ?_, fun y hy => ?_⟩
  · rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
    exact ((RELAT_1.def10 X x y).mp hxy).1
  · rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    have h := (RELAT_1.def10 X x y).mp hxy
    exact h.2 ▸ h.1

private theorem id_comp_partfunc {X f : TarskiSet.{u}} (hf : f ∈ PARTFUN1.PFuncs X X) :
    RELAT_1.comp (RELAT_1.id X) f = f ∧ RELAT_1.comp f (RELAT_1.id X) = f := by
  have hf' := PARTFUN1.th46 hf
  have hid := (FUNCT_2.id_isPermutation X).1.1
  refine ⟨?_, ?_⟩
  · apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      rcases (FUNCT_1.comp_isFunction hid.1 hf'.1).1 p hp with ⟨x, z, rfl⟩
      rcases (RELAT_1.def8 (RELAT_1.id X) f x z).mp hp with ⟨y, hxy, hyz⟩
      have hxy' := (RELAT_1.def10 X x y).mp hxy
      exact hxy'.2 ▸ hyz
    · intro hp
      rcases hf'.1.1 p hp with ⟨x, z, rfl⟩
      have hx : x ∈ X := ((ZFMISC_1.th87).mp (hf'.2 _ hp)).1
      exact (RELAT_1.def8 (RELAT_1.id X) f x z).mpr ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩, hp⟩
  · apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      rcases (FUNCT_1.comp_isFunction hf'.1 hid.1).1 p hp with ⟨x, z, rfl⟩
      rcases (RELAT_1.def8 f (RELAT_1.id X) x z).mp hp with ⟨y, hxy, hyz⟩
      have hyz' := (RELAT_1.def10 X y z).mp hyz
      exact hyz'.2 ▸ hxy
    · intro hp
      rcases hf'.1.1 p hp with ⟨x, z, rfl⟩
      have hz : z ∈ X := ((ZFMISC_1.th87).mp (hf'.2 _ hp)).2
      exact (RELAT_1.def8 f (RELAT_1.id X) x z).mpr ⟨z, hp, (RELAT_1.def10 X z z).mpr ⟨hz, rfl⟩⟩

/-- Mizar MONOID_0:def 37: GPFuncs X = multMagma(# PFuncs(X, X), X-composition #). -/
noncomputable def GPFuncs (X : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  { carrier := PARTFUN1.PFuncs X X, multF := compOp X, multF_binOp := (compOp_spec X).1 }

/-- Mizar MONOID_0:def 38: MPFuncs X = multLoopStr(# PFuncs(X, X), X-composition, id X #). -/
noncomputable def MPFuncs (X : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} :=
  { carrier := PARTFUN1.PFuncs X X,
    OneF := RELAT_1.id X,
    oneF_elem := SUBSET_1.isElement_of (id_mem_PFuncs X),
    multF := compOp X,
    multF_binOp := (compOp_spec X).1 }

theorem GPFuncs_isUnital (X : TarskiSet.{u}) : GROUP_1.isUnital (GPFuncs X) := by
  have hne : (GPFuncs X).carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (id_mem_PFuncs X)
  refine (th6 hne).mpr ⟨RELAT_1.id X, id_mem_PFuncs X, fun f hf => ?_⟩
  change BINOP_1.apply2 (compOp X) (RELAT_1.id X) f = f ∧ BINOP_1.apply2 (compOp X) f (RELAT_1.id X) = f
  rw [(compOp_spec X).2 _ f (id_mem_PFuncs X) hf, (compOp_spec X).2 f _ hf (id_mem_PFuncs X)]
  exact ⟨(id_comp_partfunc hf).2, (id_comp_partfunc hf).1⟩

/-- Mizar MONOID_0:69: the_unity_wrt multF of GPFuncs X = id X. -/
theorem th69 (X : TarskiSet.{u}) :
    SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier = RELAT_1.id X := by
  have hne : (GPFuncs X).carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (id_mem_PFuncs X)
  have hu : SETWISEO.isHavingAUnity (GPFuncs X).multF (GPFuncs X).carrier :=
    def10.mp (GPFuncs_isUnital X)
  have hsp := SETWISEO.unity_spec hu
  have huP : SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier ∈ PARTFUN1.PFuncs X X :=
    mem_of_isElem hne (SETWISEO.unity_isElement hu)
  calc SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier
      = RELAT_1.comp (RELAT_1.id X) (SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier) :=
        (id_comp_partfunc huP).1.symm
    _ = BINOP_1.apply2 (compOp X) (SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier) (RELAT_1.id X) :=
        ((compOp_spec X).2 _ _ huP (id_mem_PFuncs X)).symm
    _ = RELAT_1.id X := hsp.1 _ (SUBSET_1.isElement_of (id_mem_PFuncs X))

/-- Mizar MONOID_0:70: For SubStr F of GPFuncs X and f, g ∈ F, f [*] g = g (*) f. -/
theorem th70 {X : TarskiSet.{u}} {F : ALGSTR_0.MultMagma.{u}}
    (hsub : isSubStr F (GPFuncs X)) {f g : TarskiSet.{u}}
    (hf : f ∈ F.carrier) (hg : g ∈ F.carrier) :
    ALGSTR_0.mul F f g = RELAT_1.comp g f := by
  have hFsub := th23 hsub
  rw [th25 hsub hf hg]
  exact (compOp_spec X).2 f g (hFsub f hf) (hFsub g hg)

/-- Mizar MONOID_0:71: For non empty SubStr F of GPFuncs X containing id X,
    F is unital and unity(F) = id X. -/
theorem th71 {X : TarskiSet.{u}} {F : ALGSTR_0.MultMagma.{u}}
    (hsub : isSubStr F (GPFuncs X)) (hid : RELAT_1.id X ∈ F.carrier) :
    GROUP_1.isUnital F ∧ SETWISEO.unity F.multF F.carrier = RELAT_1.id X := by
  have hFne : F.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hid
  have heF : SETWISEO.unity (GPFuncs X).multF (GPFuncs X).carrier ∈ F.carrier := by
    rw [th69 X]; exact hid
  have ⟨huF, heq⟩ := th30 hFne hsub (GPFuncs_isUnital X) heF
  exact ⟨huF, heq.symm.trans (th69 X)⟩

theorem funcs_sub_pfuncs (X : TarskiSet.{u}) :
    FUNCT_2.Funcs X X ⊆ PARTFUN1.PFuncs X X := by
  intro f hf
  rcases (FUNCT_2.def2 X X f).mp hf with ⟨_, hgfn, rfl, hdom, hrng⟩
  exact (PARTFUN1.def3 X X _).mpr ⟨f, hgfn, rfl, fun x hx => hdom ▸ hx, hrng⟩

theorem id_mem_Funcs (X : TarskiSet.{u}) : RELAT_1.id X ∈ FUNCT_2.Funcs X X := by
  have hid := FUNCT_2.id_isPermutation X
  have hdom : RELAT_1.dom (RELAT_1.id X) = X := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    exact ⟨fun ⟨y, hxy⟩ => ((RELAT_1.def10 X x y).mp hxy).1,
           fun hx => ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.id X) ⊆ X := fun y hy => by
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    have h := (RELAT_1.def10 X x y).mp hxy
    exact h.2 ▸ h.1
  exact (FUNCT_2.def2 X X _).mpr ⟨RELAT_1.id X, hid.1.1.1, rfl, hdom, hrng⟩

theorem funcs_closed (X : TarskiSet.{u}) :
    ∀ f g, f ∈ FUNCT_2.Funcs X X → g ∈ FUNCT_2.Funcs X X →
      BINOP_1.apply2 (compOp X) f g ∈ FUNCT_2.Funcs X X := by
  intro f g hf hg
  rw [(compOp_spec X).2 f g (funcs_sub_pfuncs X f hf) (funcs_sub_pfuncs X g hg)]
  rcases (FUNCT_2.def2 X X f).mp hf with ⟨_, hf'fn, rfl, hf'dom, hf'rng⟩
  rcases (FUNCT_2.def2 X X g).mp hg with ⟨_, hg'fn, rfl, hg'dom, hg'rng⟩
  have hfn : FUNCT_1.isFunction (RELAT_1.comp g f) := FUNCT_1.comp_isFunction hg'fn hf'fn
  have hdom : RELAT_1.dom (RELAT_1.comp g f) = X := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      rcases (RELAT_1.def8 g f x z).mp hxz with ⟨y, hxy, _⟩
      exact hg'dom ▸ (RELAT_1.dom_iff g x).mpr ⟨y, hxy⟩
    · intro hx
      have hxg : x ∈ RELAT_1.dom g := hg'dom.symm ▸ hx
      have hgx : FUNCT_1.apply g x ∈ X := hg'rng _ ((mem_rng_iff_apply hg'fn).mpr ⟨x, hxg, rfl⟩)
      have hgxf : FUNCT_1.apply g x ∈ RELAT_1.dom f := hf'dom.symm ▸ hgx
      exact ⟨FUNCT_1.apply f (FUNCT_1.apply g x),
             (RELAT_1.def8 g f x _).mpr ⟨FUNCT_1.apply g x,
               (FUNCT_1.th1 hg'fn.2).mpr ⟨hxg, rfl⟩, (FUNCT_1.th1 hf'fn.2).mpr ⟨hgxf, rfl⟩⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp g f) ⊆ X := by
    intro z hz
    rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
    rcases (RELAT_1.def8 g f x z).mp hxz with ⟨y, _, hyz⟩
    exact hf'rng z ((RELAT_1.rng_iff f z).mpr ⟨y, hyz⟩)
  exact (FUNCT_2.def2 X X _).mpr ⟨RELAT_1.comp g f, hfn, rfl, hdom, hrng⟩

/-- Mizar MONOID_0:def 40: GFuncs X = multMagma(# Funcs(X, X), (X-composition) || Funcs(X, X) #). -/
noncomputable def GFuncs (X : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  { carrier := FUNCT_2.Funcs X X,
    multF := REALSET1.restrictBinOp (compOp X) (FUNCT_2.Funcs X X),
    multF_binOp := (restrictBinOp_eq (compOp_spec X).1 (ne_empty_of_mem (id_mem_Funcs X))
      (funcs_sub_pfuncs X) (funcs_closed X)).1 }

/-- Mizar MONOID_0:def 41: MFuncs X = multLoopStr(# Funcs(X, X), (X-composition) || Funcs(X, X), id X #). -/
noncomputable def MFuncs (X : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} :=
  { carrier := FUNCT_2.Funcs X X,
    OneF := RELAT_1.id X,
    oneF_elem := SUBSET_1.isElement_of (id_mem_Funcs X),
    multF := REALSET1.restrictBinOp (compOp X) (FUNCT_2.Funcs X X),
    multF_binOp := (restrictBinOp_eq (compOp_spec X).1 (ne_empty_of_mem (id_mem_Funcs X))
      (funcs_sub_pfuncs X) (funcs_closed X)).1 }

theorem GFuncs_isSubStr (X : TarskiSet.{u}) : isSubStr (GFuncs X) (GPFuncs X) :=
  (restrictBinOp_eq (compOp_spec X).1 (ne_empty_of_mem (id_mem_Funcs X))
    (funcs_sub_pfuncs X) (funcs_closed X)).2.1

/-- Mizar MONOID_0:74: (GFuncs X).multF = (X-composition) || Funcs(X, X). -/
theorem th74 (X : TarskiSet.{u}) :
    (GFuncs X).multF = REALSET1.restrictBinOp (compOp X) (FUNCT_2.Funcs X X) :=
  rfl

/-- Mizar MONOID_0:75: the_unity_wrt multF of GFuncs X = id X. -/
theorem th75 (X : TarskiSet.{u}) :
    SETWISEO.unity (GFuncs X).multF (GFuncs X).carrier = RELAT_1.id X :=
  (th71 (GFuncs_isSubStr X) (id_mem_Funcs X)).2

/-- Carrier of GPerms X: all permutations of X. -/
noncomputable def permsCarrier (X : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (FUNCT_2.Funcs X X) (fun f => FUNCT_2.isPermutation f X)

theorem mem_permsCarrier {X f : TarskiSet.{u}} :
    f ∈ permsCarrier X ↔ FUNCT_2.isPermutation f X := by
  unfold permsCarrier
  rw [mem_sep]
  refine ⟨fun h => h.2, fun hf => ⟨?_, hf⟩⟩
  have hdom : RELAT_1.dom f = X := by
    by_cases hX : X = (∅ : TarskiSet.{u})
    · subst hX; apply TARSKI.extensionality; intro x
      exact ⟨fun hx => let ⟨y, hxy⟩ := (RELAT_1.dom_iff f x).mp hx; ((ZFMISC_1.th87).mp (hf.1.1.2 _ hxy)).1,
             fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    · exact hf.1.2.1 hX
  have hrng : RELAT_1.rng f ⊆ X := fun y hy => by
    rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hf.1.1.2 _ hxy)).2
  exact (FUNCT_2.def2 X X f).mpr ⟨f, hf.1.1.1, rfl, hdom, hrng⟩

theorem perms_sub_funcs (X : TarskiSet.{u}) :
    permsCarrier X ⊆ FUNCT_2.Funcs X X := fun _ hf => (mem_sep.mp hf).1

theorem perms_closed (X : TarskiSet.{u}) :
    ∀ f g, f ∈ permsCarrier X → g ∈ permsCarrier X →
      BINOP_1.apply2 (GFuncs X).multF f g ∈ permsCarrier X := by
  intro f g hf hg
  have hfp := mem_permsCarrier.mp hf
  have hgp := mem_permsCarrier.mp hg
  have hfF := perms_sub_funcs X f hf
  have hgF := perms_sub_funcs X g hg
  change ALGSTR_0.mul (GFuncs X) f g ∈ permsCarrier X
  rw [th70 (GFuncs_isSubStr X) hfF hgF]
  refine mem_permsCarrier.mpr ?_
  have hcompF : RELAT_1.comp g f ∈ FUNCT_2.Funcs X X := by
    have h := funcs_closed X f g hfF hgF
    rwa [(compOp_spec X).2 f g (funcs_sub_pfuncs X f hfF) (funcs_sub_pfuncs X g hgF)] at h
  rcases (FUNCT_2.def2 X X _).mp hcompF with ⟨h', hh'fn, heq, hdom, hrng⟩
  rw [← heq] at hh'fn hdom hrng
  have h11 : FUNCT_1.isOneToOne (RELAT_1.comp g f) :=
    FUNCT_1.th24 hgp.1.1.1.2 hfp.1.1.1.2 hgp.2.1 hfp.2.1
  have hrng_eq : RELAT_1.rng (RELAT_1.comp g f) = X := by
    apply TARSKI.extensionality; intro z
    refine ⟨fun hz => hrng z hz, fun hz => ?_⟩
    have hzf : z ∈ RELAT_1.rng f := hfp.2.2.symm ▸ hz
    rcases (RELAT_1.rng_iff f z).mp hzf with ⟨y, hyz⟩
    have hyX : y ∈ X := ((ZFMISC_1.th87).mp (hfp.1.1.2 _ hyz)).1
    have hyg : y ∈ RELAT_1.rng g := hgp.2.2.symm ▸ hyX
    rcases (RELAT_1.rng_iff g y).mp hyg with ⟨x, hxy⟩
    exact (RELAT_1.rng_iff _ z).mpr ⟨x, (RELAT_1.def8 g f x z).mpr ⟨y, hxy, hyz⟩⟩
  exact FUNCT_2.th57 (FUNCT_2.functionOf_of hh'fn hdom hrng) h11 hrng_eq

/-- Mizar MONOID_0:def 42: GPerms X = SubStr of GFuncs X on all permutations of X. -/
noncomputable def GPerms (X : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} :=
  { carrier := permsCarrier X,
    multF := REALSET1.restrictBinOp (GFuncs X).multF (permsCarrier X),
    multF_binOp := (restrictBinOp_eq (GFuncs X).multF_binOp
      (ne_empty_of_mem (mem_permsCarrier.mpr (FUNCT_2.id_isPermutation X)))
      (perms_sub_funcs X) (perms_closed X)).1 }

theorem GPerms_isSubStr_GFuncs (X : TarskiSet.{u}) : isSubStr (GPerms X) (GFuncs X) :=
  (restrictBinOp_eq (GFuncs X).multF_binOp
    (ne_empty_of_mem (mem_permsCarrier.mpr (FUNCT_2.id_isPermutation X)))
    (perms_sub_funcs X) (perms_closed X)).2.1

/-- Mizar MONOID_0:77: x ∈ GPerms X ↔ x is a Permutation of X. -/
theorem th77 (X x : TarskiSet.{u}) :
    x ∈ (GPerms X).carrier ↔ FUNCT_2.isPermutation x X :=
  mem_permsCarrier

/-- Mizar MONOID_0:78: the_unity_wrt multF of GPerms X = id X. -/
theorem th78 (X : TarskiSet.{u}) :
    SETWISEO.unity (GPerms X).multF (GPerms X).carrier = RELAT_1.id X := by
  have hsub : isSubStr (GPerms X) (GPFuncs X) := fun p hp =>
    GFuncs_isSubStr X p (GPerms_isSubStr_GFuncs X p hp)
  exact (th71 hsub (mem_permsCarrier.mpr (FUNCT_2.id_isPermutation X))).2

end MONOID_0



