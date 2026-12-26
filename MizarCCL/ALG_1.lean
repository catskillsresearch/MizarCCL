module

public import MizarCCL.UNIALG_2
public import MizarCCL.EQREL_1

/-!
# Mizar ALG_1 — Homomorphisms of Algebras. Quotient Universal Algebra

Translation of Mizar MML article ALG_1 (Małgorzata Korolkiewicz).
-/

@[expose] public section

namespace ALG_1

open UNIALG_1 UNIALG_2

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

theorem rng_sub_codomain {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hx)).2

theorem pf_rng_sub {f X Y : TarskiSet.{u}} (hpf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hpf.2 _ hx)).2

theorem apply_mem_cod {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y :=
  rng_sub_codomain hf _
    ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (FUNCT_2.functionOf_dom_eq hf hY).symm ▸ hx, rfl⟩)

theorem comp_apply_eq {f g X Y Z x : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hZ : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z) (hx : x ∈ X) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) := by
  have hfc := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hfx : FUNCT_1.apply f x ∈ Y := apply_mem_cod hf hY hx
  have hp1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
    (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf hY) ▸ hx, rfl⟩
  have hp2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
    (FUNCT_1.th1 hg.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hg hZ) ▸ hfx, rfl⟩
  have hp : TARSKI.pair x (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ RELAT_1.comp f g :=
    (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x, hp1, hp2⟩
  exact (((FUNCT_1.th1 hfc.2).mp hp).2).symm

/-- Helper: composition of a finite sequence a : FinSequence of X with f : X → Y is a FinSequence of Y of the same length. -/
theorem comp_finSeq_spec {X Y f a : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f X Y)
    (ha : FINSEQ_1.isFinSequenceOf X a) :
    FINSEQ_1.isFinSequenceOf Y (RELAT_1.comp a f) ∧
      FINSEQ_1.len (RELAT_1.comp a f) = FINSEQ_1.len a ∧
      RELAT_1.dom (RELAT_1.comp a f) = RELAT_1.dom a ∧
      ∀ k, k ∈ RELAT_1.dom a → FUNCT_1.apply (RELAT_1.comp a f) k = FUNCT_1.apply f (FUNCT_1.apply a k) := by
  have hfc := FUNCT_1.comp_isFunction ha.1.1 hf.1.1
  have hdomf : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hY
  have hdom : RELAT_1.dom (RELAT_1.comp a f) = RELAT_1.dom a := by
    apply TARSKI.extensionality; intro k; constructor
    · intro hk
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ k).mp hk
      obtain ⟨x, hp1, _⟩ := (RELAT_1.def8 a f k y).mp hp
      exact (RELAT_1.dom_iff a k).mpr ⟨x, hp1⟩
    · intro hk
      have hax : FUNCT_1.apply a k ∈ X := ha.2 _ ((FUNCT_1.def3 ha.1.1.2).mpr ⟨k, hk, rfl⟩)
      have hp1 : TARSKI.pair k (FUNCT_1.apply a k) ∈ a := (FUNCT_1.th1 ha.1.1.2).mpr ⟨hk, rfl⟩
      have hp2 : TARSKI.pair (FUNCT_1.apply a k) (FUNCT_1.apply f (FUNCT_1.apply a k)) ∈ f :=
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hax, rfl⟩
      exact (RELAT_1.dom_iff _ k).mpr ⟨_, (RELAT_1.def8 a f k _).mpr ⟨FUNCT_1.apply a k, hp1, hp2⟩⟩
  have hfs : FINSEQ_1.isFinSequence (RELAT_1.comp a f) :=
    ⟨hfc, FINSEQ_1.len a, FINSEQ_1.len_isNatural ha.1, hdom.trans (FINSEQ_1.def3 ha.1).symm⟩
  have hlen : FINSEQ_1.len (RELAT_1.comp a f) = FINSEQ_1.len a :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural ha.1)
      ((FINSEQ_1.def3 hfs).trans (hdom.trans (FINSEQ_1.def3 ha.1).symm))
  have hrng : RELAT_1.rng (RELAT_1.comp a f) ⊆ Y := by
    intro y hy
    obtain ⟨k, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    obtain ⟨x, _, hp2⟩ := (RELAT_1.def8 a f k y).mp hp
    exact rng_sub_codomain hf y ((RELAT_1.rng_iff f y).mpr ⟨x, hp2⟩)
  refine ⟨⟨hfs, hrng⟩, hlen, hdom, fun k hk => ?_⟩
  have hax : FUNCT_1.apply a k ∈ X := ha.2 _ ((FUNCT_1.def3 ha.1.1.2).mpr ⟨k, hk, rfl⟩)
  have hp1 : TARSKI.pair k (FUNCT_1.apply a k) ∈ a := (FUNCT_1.th1 ha.1.1.2).mpr ⟨hk, rfl⟩
  have hp2 : TARSKI.pair (FUNCT_1.apply a k) (FUNCT_1.apply f (FUNCT_1.apply a k)) ∈ f :=
    (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hax, rfl⟩
  have hp : TARSKI.pair k (FUNCT_1.apply f (FUNCT_1.apply a k)) ∈ RELAT_1.comp a f :=
    (RELAT_1.def8 a f k _).mpr ⟨FUNCT_1.apply a k, hp1, hp2⟩
  exact (((FUNCT_1.th1 hfc.2).mp hp).2).symm

/-- Helper: dom o = (arity o)-tuples_on U.carrier for an operation o of Universal_Algebra U. -/
theorem op_dom_eq {U : UAStr.{u}} (hU : isUniversalAlgebra U) {o : TarskiSet.{u}}
    (ho : isOperation U o) :
    RELAT_1.dom o = FINSEQ_2.tuplesOn (MARGREL1.arity o) U.carrier := by
  obtain ⟨hpf, hhom, hqt, hne⟩ := operation_props hU ho
  exact MARGREL1.th22 hpf hhom hqt hne

/-- Helper: for similar U1, U2 and n ∈ dom U1.charact, arity (U1.charact.n) = arity (U2.charact.n). -/
theorem similar_op_arity {U1 U2 : UAStr.{u}} (hsim : areSimilar U1 U2) {n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom U1.charact) :
    n ∈ RELAT_1.dom U2.charact ∧
      MARGREL1.arity (FUNCT_1.apply U1.charact n) = MARGREL1.arity (FUNCT_1.apply U2.charact n) := by
  have h1 := UNIALG_1.def4 U1
  have h2 := UNIALG_1.def4 U2
  have hlen := UNIALG_2.th1 hsim
  have hdom1 : RELAT_1.dom U1.charact = FINSEQ_1.Seg (FINSEQ_1.len U1.charact) :=
    (FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1).symm
  have hdom2 : RELAT_1.dom U2.charact = FINSEQ_1.Seg (FINSEQ_1.len U2.charact) :=
    (FINSEQ_1.def3 U2.charact_isPFuncFinSequence.1).symm
  have hn2 : n ∈ RELAT_1.dom U2.charact := by rw [hdom2, ← hlen, ← hdom1]; exact hn
  have hns1 : n ∈ RELAT_1.dom (signature U1) := by
    rw [← FINSEQ_1.def3 (UNIALG_1.signature_isFinSequenceOf_NAT U1).1, h1.1, ← hdom1]; exact hn
  have hns2 : n ∈ RELAT_1.dom (signature U2) := by rw [← hsim]; exact hns1
  refine ⟨hn2, ?_⟩
  rw [← h1.2 n hns1 _ rfl, ← h2.2 n hns2 _ rfl, hsim]

/-! ## Preliminary Theorems (Th1–Th4) -/

/-- ALG_1:1: Opers(U1, U1.carrier) = U1.charact. -/
theorem th1 {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) :
    Opers U1 U1.carrier = U1.charact := by
  have h4 := UNIALG_2.th4 hU1
  have hp := UNIALG_2.Opers_props hU1 (fun _ h => h) hU1.1 h4.1
  apply FUNCT_1.th2 hp.1.1.1 U1.charact_isPFuncFinSequence.1.1 hp.2.1
  intro n hn
  have hn2 : n ∈ RELAT_1.dom U1.charact := hp.2.1 ▸ hn
  rw [hp.2.2 n hn]
  have hop : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩
  exact h4.2 _ hop

/-- ALG_1:2: f * (<*> U1) = <*> U2. -/
theorem th2 {f : TarskiSet.{u}} : RELAT_1.comp (∅ : TarskiSet.{u}) f = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro p; constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := RELAT_1.comp_isRelation (∅ : TarskiSet.{u}) f p hp
    obtain ⟨z, hz, _⟩ := (RELAT_1.def8 (∅ : TarskiSet.{u}) f x y).mp hp
    exact (not_mem_empty _ hz).elim
  · intro hp; exact (not_mem_empty p hp).elim

/-- ALG_1:3: (id U1) * a = a for a : FinSequence of U1. -/
theorem th3 {X a : TarskiSet.{u}} (ha : FINSEQ_1.isFinSequenceOf X a) :
    RELAT_1.comp a (RELAT_1.id X) = a := by
  apply TARSKI.extensionality; intro p; constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := RELAT_1.comp_isRelation a (RELAT_1.id X) p hp
    obtain ⟨z, hxz, hzy⟩ := (RELAT_1.def8 a (RELAT_1.id X) x y).mp hp
    have ⟨_, hzeq⟩ := (RELAT_1.def10 X z y).mp hzy
    exact hzeq ▸ hxz
  · intro hp
    obtain ⟨x, y, rfl⟩ := ha.1.1.1 p hp
    have hyX : y ∈ X := ha.2 y ((RELAT_1.rng_iff a y).mpr ⟨x, hp⟩)
    exact (RELAT_1.def8 a (RELAT_1.id X) x y).mpr ⟨y, hp, (RELAT_1.def10 X y y).mpr ⟨hyX, rfl⟩⟩

/-- ALG_1:4: h2 * (h1 * a) = (h2 * h1) * a. -/
theorem th4 {h1 h2 a : TarskiSet.{u}} :
    RELAT_1.comp (RELAT_1.comp a h1) h2 = RELAT_1.comp a (RELAT_1.comp h1 h2) :=
  RELAT_1.rel_eq (RELAT_1.comp_isRelation _ _) (RELAT_1.comp_isRelation _ _) fun x y => by
    constructor
    · intro h
      obtain ⟨z, h1', h2'⟩ := (RELAT_1.def8 _ _ x y).mp h
      obtain ⟨w, hw1, hw2⟩ := (RELAT_1.def8 _ _ x z).mp h1'
      exact (RELAT_1.def8 _ _ x y).mpr ⟨w, hw1, (RELAT_1.def8 _ _ w y).mpr ⟨z, hw2, h2'⟩⟩
    · intro h
      obtain ⟨w, h1', h2'⟩ := (RELAT_1.def8 _ _ x y).mp h
      obtain ⟨z, hz1, hz2⟩ := (RELAT_1.def8 _ _ w y).mp h2'
      exact (RELAT_1.def8 _ _ x y).mpr ⟨z, (RELAT_1.def8 _ _ x z).mpr ⟨w, h1', hz1⟩, hz2⟩

/-! ## Homomorphisms, Monomorphisms, Epimorphisms, Isomorphisms (Def1–Def5, Th5–Th14) -/

/-- ALG_1:def 1: f is_homomorphism U1, U2. -/
def isHomomorphism (U1 U2 : UAStr.{u}) (f : TarskiSet.{u}) : Prop :=
  areSimilar U1 U2 ∧
    ∀ n, n ∈ RELAT_1.dom U1.charact →
      let o1 := FUNCT_1.apply U1.charact n
      let o2 := FUNCT_1.apply U2.charact n
      ∀ x, FINSEQ_1.isFinSequenceOf U1.carrier x → x ∈ RELAT_1.dom o1 →
        FUNCT_1.apply f (FUNCT_1.apply o1 x) = FUNCT_1.apply o2 (RELAT_1.comp x f)

/-- ALG_1:def 2: f is_monomorphism U1, U2. -/
def isMonomorphism (U1 U2 : UAStr.{u}) (f : TarskiSet.{u}) : Prop :=
  isHomomorphism U1 U2 f ∧ FUNCT_1.isOneToOne f

/-- ALG_1:def 3: f is_epimorphism U1, U2. -/
def isEpimorphism (U1 U2 : UAStr.{u}) (f : TarskiSet.{u}) : Prop :=
  isHomomorphism U1 U2 f ∧ RELAT_1.rng f = U2.carrier

/-- ALG_1:def 4: f is_isomorphism U1, U2. -/
def isIsomorphism (U1 U2 : UAStr.{u}) (f : TarskiSet.{u}) : Prop :=
  isMonomorphism U1 U2 f ∧ isEpimorphism U1 U2 f

/-- ALG_1:def 5: U1, U2 are_isomorphic. -/
def areIsomorphic (U1 U2 : UAStr.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f U1.carrier U2.carrier ∧ isIsomorphism U1 U2 f

/-- ALG_1:5: id U1 is_homomorphism U1, U1. -/
theorem th5 {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) :
    isHomomorphism U1 U1 (RELAT_1.id U1.carrier) := by
  refine ⟨rfl, fun n hn x hx hxd => ?_⟩
  have hop : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hpf := (operation_props hU1 hop).1
  have hval : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
    pf_rng_sub hpf _ ((FUNCT_1.def3 hpf.1.2).mpr ⟨x, hxd, rfl⟩)
  have hid : FUNCT_1.apply (RELAT_1.id U1.carrier) (FUNCT_1.apply (FUNCT_1.apply U1.charact n) x) =
      FUNCT_1.apply (FUNCT_1.apply U1.charact n) x := by
    have hf := FUNCT_1.id_isFunction U1.carrier
    exact (((FUNCT_1.th1 hf.2).mp ((RELAT_1.def10 U1.carrier _ _).mpr ⟨hval, rfl⟩)).2).symm
  rw [hid, th3 hx]

/-- ALG_1:6: composition of homomorphisms is a homomorphism. -/
theorem th6 {U1 U2 U3 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hU3 : isUniversalAlgebra U3) {h1 h2 : TarskiSet.{u}}
    (hh1 : FUNCT_2.isFunctionOf h1 U1.carrier U2.carrier)
    (hh2 : FUNCT_2.isFunctionOf h2 U2.carrier U3.carrier)
    (hm1 : isHomomorphism U1 U2 h1) (hm2 : isHomomorphism U2 U3 h2) :
    isHomomorphism U1 U3 (RELAT_1.comp h1 h2) := by
  refine ⟨hm1.1.trans hm2.1, fun n hn x hx hxd => ?_⟩
  have hop1 : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hpf1 := (operation_props hU1 hop1).1
  have hval1 : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
    pf_rng_sub hpf1 _ ((FUNCT_1.def3 hpf1.1.2).mpr ⟨x, hxd, rfl⟩)
  have ⟨hn2, har12⟩ := similar_op_arity hm1.1 hn
  have hop2 : isOperation U2 (FUNCT_1.apply U2.charact n) :=
    (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩
  have hcs := comp_finSeq_spec hU2.1 hh1 hx
  have hxd2 : RELAT_1.comp x h1 ∈ RELAT_1.dom (FUNCT_1.apply U2.charact n) := by
    rw [op_dom_eq hU2 hop2, FINSEQ_2.mem_tuplesOn_iff]
    have hxt := (FINSEQ_2.mem_tuplesOn_iff _ _ x).mp (op_dom_eq hU1 hop1 ▸ hxd)
    exact ⟨hcs.1, hcs.2.1.trans (hxt.2.trans har12)⟩
  rw [comp_apply_eq hU2.1 hU3.1 hh1 hh2 hval1, hm1.2 n hn x hx hxd, hm2.2 n hn2 _ hcs.1 hxd2, th4]

/-- ALG_1:7: f is_isomorphism U1, U2 ↔ f is_homomorphism ∧ rng f = U2.carrier ∧ one-to-one. -/
theorem th7 {U1 U2 : UAStr.{u}} {f : TarskiSet.{u}} :
    isIsomorphism U1 U2 f ↔
      isHomomorphism U1 U2 f ∧ RELAT_1.rng f = U2.carrier ∧ FUNCT_1.isOneToOne f :=
  ⟨fun ⟨⟨hh, ho⟩, ⟨_, hr⟩⟩ => ⟨hh, hr, ho⟩, fun ⟨hh, hr, ho⟩ => ⟨⟨hh, ho⟩, ⟨hh, hr⟩⟩⟩

/-- ALG_1:8: f is_isomorphism U1, U2 → dom f = U1.carrier ∧ rng f = U2.carrier. -/
theorem th8 {U1 U2 : UAStr.{u}} (hU2 : isUniversalAlgebra U2) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier) (hiso : isIsomorphism U1 U2 f) :
    RELAT_1.dom f = U1.carrier ∧ RELAT_1.rng f = U2.carrier :=
  ⟨FUNCT_2.functionOf_dom_eq hf hU2.1, hiso.2.2⟩

/-- ALG_1:9: inverse of an isomorphism is a homomorphism. -/
theorem th9 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hiso : isIsomorphism U1 U2 h) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv h) U2.carrier U1.carrier ∧
      isHomomorphism U2 U1 (FUNCT_1.inv h) := by
  have hoto := hiso.1.2
  have hinvf := FUNCT_1.inv_isFunction hh.1.1 hoto
  have hdomh : RELAT_1.dom h = U1.carrier := FUNCT_2.functionOf_dom_eq hh hU2.1
  have hrngh : RELAT_1.rng h = U2.carrier := hiso.2.2
  have hdom_inv : RELAT_1.dom (FUNCT_1.inv h) = U2.carrier := by
    rw [← (FUNCT_1.th33 hoto).1, hrngh]
  have hrng_inv : RELAT_1.rng (FUNCT_1.inv h) = U1.carrier := by
    rw [← (FUNCT_1.th33 hoto).2, hdomh]
  have hinv_fun : FUNCT_2.isFunctionOf (FUNCT_1.inv h) U2.carrier U1.carrier := by
    have hsub : RELAT_1.rng (FUNCT_1.inv h) ⊆ U1.carrier := fun y hy => hrng_inv ▸ hy
    have := FUNCT_2.th2 hinvf hsub
    rwa [hdom_inv] at this
  have hinv_left : ∀ a, a ∈ U1.carrier → FUNCT_1.apply (FUNCT_1.inv h) (FUNCT_1.apply h a) = a := by
    intro a ha
    have hp : TARSKI.pair a (FUNCT_1.apply h a) ∈ h := (FUNCT_1.th1 hh.1.1.2).mpr ⟨hdomh.symm ▸ ha, rfl⟩
    have hpi : TARSKI.pair (FUNCT_1.apply h a) a ∈ FUNCT_1.inv h := by
      rw [FUNCT_1.def5 hoto]; exact (RELAT_1.def7 h _ _).mpr hp
    exact (((FUNCT_1.th1 hinvf.2).mp hpi).2).symm
  have hinv_right : ∀ b, b ∈ U2.carrier → FUNCT_1.apply h (FUNCT_1.apply (FUNCT_1.inv h) b) = b := by
    intro b hb
    have hpi : TARSKI.pair b (FUNCT_1.apply (FUNCT_1.inv h) b) ∈ FUNCT_1.inv h :=
      (FUNCT_1.th1 hinvf.2).mpr ⟨hdom_inv.symm ▸ hb, rfl⟩
    rw [FUNCT_1.def5 hoto] at hpi
    have hp : TARSKI.pair (FUNCT_1.apply (FUNCT_1.inv h) b) b ∈ h := (RELAT_1.def7 h _ _).mp hpi
    exact (((FUNCT_1.th1 hh.1.1.2).mp hp).2).symm
  refine ⟨hinv_fun, hiso.1.1.1.symm, fun n hn x hx hxd => ?_⟩
  have ⟨hn1, har21⟩ := similar_op_arity hiso.1.1.1.symm hn
  have hop1 : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩
  have hop2 : isOperation U2 (FUNCT_1.apply U2.charact n) :=
    (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hcs := comp_finSeq_spec hU1.1 hinv_fun hx
  have hxd1 : RELAT_1.comp x (FUNCT_1.inv h) ∈ RELAT_1.dom (FUNCT_1.apply U1.charact n) := by
    rw [op_dom_eq hU1 hop1, FINSEQ_2.mem_tuplesOn_iff]
    have hxt := (FINSEQ_2.mem_tuplesOn_iff _ _ x).mp (op_dom_eq hU2 hop2 ▸ hxd)
    exact ⟨hcs.1, hcs.2.1.trans (hxt.2.trans har21)⟩
  have hval1 : FUNCT_1.apply (FUNCT_1.apply U1.charact n) (RELAT_1.comp x (FUNCT_1.inv h)) ∈ U1.carrier :=
    pf_rng_sub (operation_props hU1 hop1).1 _
      ((FUNCT_1.def3 (operation_props hU1 hop1).1.1.2).mpr ⟨_, hxd1, rfl⟩)
  have hxx : RELAT_1.comp (RELAT_1.comp x (FUNCT_1.inv h)) h = x := by
    have hcs2 := comp_finSeq_spec hU2.1 hh hcs.1
    apply FUNCT_1.th2 hcs2.1.1.1 hx.1.1 (hcs2.2.2.1.trans hcs.2.2.1)
    intro k hk
    have hkx : k ∈ RELAT_1.dom x := (hcs2.2.2.1.trans hcs.2.2.1) ▸ hk
    rw [hcs2.2.2.2 k (hcs.2.2.1.symm ▸ hkx), hcs.2.2.2 k hkx]
    exact hinv_right _ (hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨k, hkx, rfl⟩))
  have hhm := hiso.1.1.2 n hn1 _ hcs.1 hxd1
  rw [hxx] at hhm
  rw [← hhm, hinv_left _ hval1]

/-- ALG_1:10: inverse of an isomorphism is an isomorphism. -/
theorem th10 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hiso : isIsomorphism U1 U2 h) :
    isIsomorphism U2 U1 (FUNCT_1.inv h) := by
  have h9 := th9 hU1 hU2 hh hiso
  have hoto := hiso.1.2
  have hrng : RELAT_1.rng (FUNCT_1.inv h) = U1.carrier := by
    rw [← (FUNCT_1.th33 hoto).2, FUNCT_2.functionOf_dom_eq hh hU2.1]
  have hinv_oto : FUNCT_1.isOneToOne (FUNCT_1.inv h) := by
    intro y1 y2 hy1 hy2 heq
    have hinvf := FUNCT_1.inv_isFunction hh.1.1 hoto
    have hp1 : TARSKI.pair (FUNCT_1.apply (FUNCT_1.inv h) y1) y1 ∈ h := by
      have := (FUNCT_1.th1 hinvf.2).mpr ⟨hy1, rfl⟩
      rw [FUNCT_1.def5 hoto] at this; exact (RELAT_1.def7 h _ _).mp this
    have hp2 : TARSKI.pair (FUNCT_1.apply (FUNCT_1.inv h) y2) y2 ∈ h := by
      have := (FUNCT_1.th1 hinvf.2).mpr ⟨hy2, rfl⟩
      rw [FUNCT_1.def5 hoto] at this; exact (RELAT_1.def7 h _ _).mp this
    rw [heq] at hp1
    exact hh.1.1.2 _ y1 y2 hp1 hp2
  exact th7.mpr ⟨h9.2, hrng, hinv_oto⟩

/-- ALG_1:11: composition of isomorphisms is an isomorphism. -/
theorem th11 {U1 U2 U3 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hU3 : isUniversalAlgebra U3) {h1 h2 : TarskiSet.{u}}
    (hh1 : FUNCT_2.isFunctionOf h1 U1.carrier U2.carrier)
    (hh2 : FUNCT_2.isFunctionOf h2 U2.carrier U3.carrier)
    (hi1 : isIsomorphism U1 U2 h1) (hi2 : isIsomorphism U2 U3 h2) :
    isIsomorphism U1 U3 (RELAT_1.comp h1 h2) := by
  have hhom := th6 hU1 hU2 hU3 hh1 hh2 hi1.1.1 hi2.1.1
  have hdom1 := FUNCT_2.functionOf_dom_eq hh1 hU2.1
  have hdom2 := FUNCT_2.functionOf_dom_eq hh2 hU3.1
  have hrng : RELAT_1.rng (RELAT_1.comp h1 h2) = U3.carrier := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ z).mp hz
      obtain ⟨y, _, hp2⟩ := (RELAT_1.def8 h1 h2 x z).mp hp
      exact rng_sub_codomain hh2 z ((RELAT_1.rng_iff h2 z).mpr ⟨y, hp2⟩)
    · intro hz
      have hzr : z ∈ RELAT_1.rng h2 := hi2.2.2.symm ▸ hz
      obtain ⟨y, hy2, hzy⟩ := (FUNCT_1.def3 hh2.1.1.2).mp hzr
      have hyr : y ∈ RELAT_1.rng h1 := hi1.2.2.symm ▸ (hdom2 ▸ hy2)
      obtain ⟨x, hx1, hyx⟩ := (FUNCT_1.def3 hh1.1.1.2).mp hyr
      have hp1 : TARSKI.pair x y ∈ h1 := (FUNCT_1.th1 hh1.1.1.2).mpr ⟨hx1, hyx⟩
      have hp2 : TARSKI.pair y z ∈ h2 := (FUNCT_1.th1 hh2.1.1.2).mpr ⟨hy2, hzy⟩
      exact (RELAT_1.rng_iff _ z).mpr ⟨x, (RELAT_1.def8 h1 h2 x z).mpr ⟨y, hp1, hp2⟩⟩
  have hoto : FUNCT_1.isOneToOne (RELAT_1.comp h1 h2) := by
    intro x1 x2 hx1 hx2 heq
    have hx1d : x1 ∈ U1.carrier := by
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ x1).mp hx1
      obtain ⟨y, hp1, _⟩ := (RELAT_1.def8 h1 h2 x1 z).mp hp
      exact hdom1 ▸ (RELAT_1.dom_iff h1 x1).mpr ⟨y, hp1⟩
    have hx2d : x2 ∈ U1.carrier := by
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ x2).mp hx2
      obtain ⟨y, hp1, _⟩ := (RELAT_1.def8 h1 h2 x2 z).mp hp
      exact hdom1 ▸ (RELAT_1.dom_iff h1 x2).mpr ⟨y, hp1⟩
    rw [comp_apply_eq hU2.1 hU3.1 hh1 hh2 hx1d, comp_apply_eq hU2.1 hU3.1 hh1 hh2 hx2d] at heq
    have hy12 : FUNCT_1.apply h1 x1 = FUNCT_1.apply h1 x2 :=
      hi2.1.2 _ _ (hdom2.symm ▸ apply_mem_cod hh1 hU2.1 hx1d)
        (hdom2.symm ▸ apply_mem_cod hh1 hU2.1 hx2d) heq
    exact hi1.1.2 x1 x2 (hdom1.symm ▸ hx1d) (hdom1.symm ▸ hx2d) hy12
  exact th7.mpr ⟨hhom, hrng, hoto⟩

/-- ALG_1:12: reflexivity of are_isomorphic. -/
theorem th12 {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) : areIsomorphic U1 U1 := by
  have hid_fun : FUNCT_2.isFunctionOf (RELAT_1.id U1.carrier) U1.carrier U1.carrier := by
    have hsub : RELAT_1.rng (RELAT_1.id U1.carrier) ⊆ U1.carrier := fun y hy =>
      RELAT_1.id_rng U1.carrier ▸ hy
    have := FUNCT_2.th2 (FUNCT_1.id_isFunction U1.carrier) hsub
    rwa [RELAT_1.id_dom U1.carrier] at this
  refine ⟨RELAT_1.id U1.carrier, hid_fun, th7.mpr ⟨th5 hU1, RELAT_1.id_rng _, ?_⟩⟩
  intro x1 x2 hx1 hx2 heq
  have hx1' : x1 ∈ U1.carrier := RELAT_1.id_dom U1.carrier ▸ hx1
  have hx2' : x2 ∈ U1.carrier := RELAT_1.id_dom U1.carrier ▸ hx2
  have hf := FUNCT_1.id_isFunction U1.carrier
  have h1 : FUNCT_1.apply (RELAT_1.id U1.carrier) x1 = x1 :=
    (((FUNCT_1.th1 hf.2).mp ((RELAT_1.def10 U1.carrier x1 x1).mpr ⟨hx1', rfl⟩)).2).symm
  have h2 : FUNCT_1.apply (RELAT_1.id U1.carrier) x2 = x2 :=
    (((FUNCT_1.th1 hf.2).mp ((RELAT_1.def10 U1.carrier x2 x2).mpr ⟨hx2', rfl⟩)).2).symm
  rwa [h1, h2] at heq

/-- ALG_1:13: symmetry of are_isomorphic. -/
theorem th13 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (h : areIsomorphic U1 U2) : areIsomorphic U2 U1 := by
  obtain ⟨f, hf, hiso⟩ := h
  exact ⟨FUNCT_1.inv f, (th9 hU1 hU2 hf hiso).1, th10 hU1 hU2 hf hiso⟩

/-- ALG_1:14: transitivity of are_isomorphic. -/
theorem th14 {U1 U2 U3 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hU3 : isUniversalAlgebra U3) (h12 : areIsomorphic U1 U2) (h23 : areIsomorphic U2 U3) :
    areIsomorphic U1 U3 := by
  obtain ⟨f, hf, hif⟩ := h12
  obtain ⟨g, hg, hig⟩ := h23
  have hfc := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = U1.carrier := by
    apply TARSKI.extensionality; intro x; constructor
    · intro hx
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      obtain ⟨y, hp1, _⟩ := (RELAT_1.def8 f g x z).mp hp
      exact FUNCT_2.functionOf_dom_eq hf hU2.1 ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hp1⟩
    · intro hx
      have hfx := apply_mem_cod hf hU2.1 hx
      have hp1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨FUNCT_2.functionOf_dom_eq hf hU2.1 ▸ hx, rfl⟩
      have hp2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
        (FUNCT_1.th1 hg.1.1.2).mpr ⟨FUNCT_2.functionOf_dom_eq hg hU3.1 ▸ hfx, rfl⟩
      exact (RELAT_1.dom_iff _ x).mpr ⟨_, (RELAT_1.def8 f g x _).mpr ⟨_, hp1, hp2⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ U3.carrier := by
    intro z hz
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hp2⟩ := (RELAT_1.def8 f g x z).mp hp
    exact rng_sub_codomain hg z ((RELAT_1.rng_iff g z).mpr ⟨y, hp2⟩)
  have hfg : FUNCT_2.isFunctionOf (RELAT_1.comp f g) U1.carrier U3.carrier := by
    have := FUNCT_2.th2 hfc hrng; rwa [hdom] at this
  exact ⟨RELAT_1.comp f g, hfg, th11 hU1 hU2 hU3 hf hg hif hig⟩

/-! ## Image SubAlgebra (Def6, Th15–Th16) -/

/-- Helper: rng f is opers-closed in U2 for a homomorphism f : U1 → U2. -/
theorem hom_rng_opersClosed {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    isOpersClosed U2 (RELAT_1.rng f) := by
  intro o2 ho2 s hs hlen
  obtain ⟨n, hn2, rfl⟩ := (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mp ho2
  have ⟨hn1, har21⟩ := similar_op_arity hhom.1.symm hn2
  have hop1 : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩
  have hdomf : RELAT_1.dom f = U1.carrier := FUNCT_2.functionOf_dom_eq hf hU2.1
  have hpick : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len s) →
      ∃ a, a ∈ U1.carrier ∧ FUNCT_1.apply f a = FUNCT_1.apply s k := by
    intro k hk
    have hsk : FUNCT_1.apply s k ∈ RELAT_1.rng f :=
      hs.2 _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨k, (FINSEQ_1.def3 hs.1) ▸ hk, rfl⟩)
    obtain ⟨a, hadom, haeq⟩ := (FUNCT_1.def3 hf.1.1.2).mp hsk
    exact ⟨a, hdomf ▸ hadom, haeq.symm⟩
  obtain ⟨x, hx, hdomx, hallx⟩ := FINSEQ_1.sch_SeqDEx (FINSEQ_1.len_isNatural hs.1)
    (fun k a => FUNCT_1.apply f a = FUNCT_1.apply s k) hpick
  have hlenx : FINSEQ_1.len x = FINSEQ_1.len s :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hx.1) (FINSEQ_1.len_isNatural hs.1)
      ((FINSEQ_1.def3 hx.1).trans hdomx)
  have hcs := comp_finSeq_spec hU2.1 hf hx
  have hxf_eq : RELAT_1.comp x f = s := by
    apply FUNCT_1.th2 hcs.1.1.1 hs.1.1 (hcs.2.2.1.trans (hdomx.trans (FINSEQ_1.def3 hs.1)))
    intro k hk
    have hkx : k ∈ RELAT_1.dom x := hcs.2.2.1 ▸ hk
    rw [hcs.2.2.2 k hkx]
    exact hallx k (hdomx ▸ hkx)
  have hxd1 : x ∈ RELAT_1.dom (FUNCT_1.apply U1.charact n) := by
    rw [op_dom_eq hU1 hop1, FINSEQ_2.mem_tuplesOn_iff]
    exact ⟨hx, hlenx.trans (hlen.trans har21)⟩
  have hval1 : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
    pf_rng_sub (operation_props hU1 hop1).1 _
      ((FUNCT_1.def3 (operation_props hU1 hop1).1.1.2).mpr ⟨x, hxd1, rfl⟩)
  rw [← hxf_eq, ← hhom.2 n hn1 x hx hxd1]
  exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨_, hdomf.symm ▸ hval1, rfl⟩

theorem hom_rng_ne_empty {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier) :
    RELAT_1.rng f ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hU1.1
  intro he
  have hm : FUNCT_1.apply f x0 ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨x0, (FUNCT_2.functionOf_dom_eq hf hU2.1).symm ▸ hx0, rfl⟩
  rw [he] at hm
  exact not_mem_empty _ hm

/-- ALG_1:def 6: Image f as a strict SubAlgebra of U2 (carrier = rng f, charact = Opers U2 (rng f)). -/
noncomputable def Image {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) : UAStr.{u} :=
  UAStr.mk (STRUCT_0.OneSorted.mk (RELAT_1.rng f)) (Opers U2 (RELAT_1.rng f))
    (UNIALG_2.Opers_props hU2 (rng_sub_codomain hf) (hom_rng_ne_empty hU1 hU2 hf)
      (hom_rng_opersClosed hU1 hU2 hf hhom)).1

theorem Image_isSubAlgebra {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    isSubAlgebra U2 (Image hU1 hU2 hf hhom) :=
  ⟨UNIALG_2.th14 hU2 (rng_sub_codomain hf) (hom_rng_ne_empty hU1 hU2 hf)
      (hom_rng_opersClosed hU1 hU2 hf hhom),
    rng_sub_codomain hf, rfl, hom_rng_opersClosed hU1 hU2 hf hhom⟩

/-- ALG_1:15: rng f = (Image f).carrier. -/
theorem th15 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    RELAT_1.rng f = (Image hU1 hU2 hf hhom).carrier := rfl

/-- ALG_1:16: f is_epimorphism U1, U2 ↔ Image f = U2. -/
theorem th16 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    isEpimorphism U1 U2 f ↔ Image hU1 hU2 hf hhom = U2 := by
  constructor
  · intro hepi
    have hcar : RELAT_1.rng f = U2.carrier := hepi.2
    have hch : Opers U2 U2.carrier = U2.charact := th1 hU2
    cases U2 with | mk os ch hch_pfs =>
    cases os with | mk car =>
    dsimp only at hcar hch
    unfold Image
    simp only [hcar, hch]
  · intro heq
    exact ⟨hhom, congrArg (fun U => U.carrier) heq⟩

/-! ## Congruences and Quotient Universal Algebra (Def7–Def11, Th17–Th18) -/

/-- ALG_1:def 7: E is a Congruence of U1 (equivalence relation on U1.carrier compatible with every operation). -/
def isCongruence (U1 : UAStr.{u}) (E : TarskiSet.{u}) : Prop :=
  EQREL_1.isEquivalenceRelation U1.carrier E ∧
    ∀ n, n ∈ RELAT_1.dom U1.charact →
      let o := FUNCT_1.apply U1.charact n
      ∀ x y, FINSEQ_1.isFinSequenceOf U1.carrier x → FINSEQ_1.isFinSequenceOf U1.carrier y →
        x ∈ RELAT_1.dom o → y ∈ RELAT_1.dom o →
        TARSKI.pair x y ∈ FINSEQ_3.ExtendRel U1.carrier E →
        TARSKI.pair (FUNCT_1.apply o x) (FUNCT_1.apply o y) ∈ E

/-- Helper: Class(E) is nonempty when U1.carrier is nonempty. -/
theorem classes_nonempty {D E : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hE : EQREL_1.isEquivalenceRelation D E) :
    EQREL_1.Classes D E ≠ (∅ : TarskiSet.{u}) :=
  EQREL_1.partition_nonempty hD (EQREL_1.th33 hE)

/-- Helper: tuplesOn n A is nonempty when n is natural and A is nonempty. -/
theorem tuplesOn_nonempty {n A : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : A ≠ (∅ : TarskiSet.{u})) :
    FINSEQ_2.tuplesOn n A ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA
  obtain ⟨s, hs, hdoms, _⟩ := FINSEQ_1.sch_SeqDEx hn (fun _ x => x = a)
    (fun _ _ => ⟨a, ha, rfl⟩)
  have hlen : FINSEQ_1.len s = n :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hs.1) hn ((FINSEQ_1.def3 hs.1).trans hdoms)
  intro he
  have hm : s ∈ FINSEQ_2.tuplesOn n A := (FINSEQ_2.mem_tuplesOn_iff n A s).mpr ⟨hs, hlen⟩
  rw [he] at hm
  exact not_mem_empty s hm

/-- ALG_1:def 8: QuotOp(o, E) as a homogeneous quasi-total nonempty operation on Classes(U1.carrier, E). -/
noncomputable def QuotOp (U1 : UAStr.{u}) (o E : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (FINSEQ_2.tuplesOn (MARGREL1.arity o) (EQREL_1.Classes U1.carrier E))
      (EQREL_1.Classes U1.carrier E))
    (fun p => ∃ y c, p = TARSKI.pair y c ∧
      ∃ x, FINSEQ_1.isFinSequenceOf U1.carrier x ∧ FINSEQ_3.isRepresentativesFS E y x ∧
        c = EQREL_1.Class E (FUNCT_1.apply o x)))

theorem mem_QuotOp {U1 : UAStr.{u}} {o E p : TarskiSet.{u}} :
    p ∈ QuotOp U1 o E ↔
      p ∈ ZFMISC_1.product (FINSEQ_2.tuplesOn (MARGREL1.arity o) (EQREL_1.Classes U1.carrier E))
        (EQREL_1.Classes U1.carrier E) ∧
      ∃ y c, p = TARSKI.pair y c ∧
        ∃ x, FINSEQ_1.isFinSequenceOf U1.carrier x ∧ FINSEQ_3.isRepresentativesFS E y x ∧
          c = EQREL_1.Class E (FUNCT_1.apply o x) :=
  Classical.choose_spec (XBOOLE_0.sch_separation _ _) p

/-- Specification and operation properties of QuotOp(o, E) (ALG_1:def 8). -/
theorem QuotOp_props {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {n E : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom U1.charact) (hE : isCongruence U1 E) :
    let o := FUNCT_1.apply U1.charact n
    let C := EQREL_1.Classes U1.carrier E
    let qo := QuotOp U1 o E
    PARTFUN1.isPartFunc qo (FINSEQ_1.finSeqs C) C ∧
      MARGREL1.isHomogeneous qo ∧
      MARGREL1.isQuasiTotal C qo ∧
      qo ≠ (∅ : TarskiSet.{u}) ∧
      RELAT_1.dom qo = FINSEQ_2.tuplesOn (MARGREL1.arity o) C ∧
      MARGREL1.arity qo = MARGREL1.arity o ∧
      ∀ y x, y ∈ FINSEQ_2.tuplesOn (MARGREL1.arity o) C →
        FINSEQ_1.isFinSequenceOf U1.carrier x →
        FINSEQ_3.isRepresentativesFS E y x →
        FUNCT_1.apply qo y = EQREL_1.Class E (FUNCT_1.apply o x) := by
  let o := FUNCT_1.apply U1.charact n
  let C := EQREL_1.Classes U1.carrier E
  let qo := QuotOp U1 o E
  have hop : isOperation U1 o := (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hdomo : RELAT_1.dom o = FINSEQ_2.tuplesOn (MARGREL1.arity o) U1.carrier := op_dom_eq hU1 hop
  have hpfo := (operation_props hU1 hop).1
  have hrel : RELAT_1.isRelation qo := fun p hp => by
    obtain ⟨_, y, c, rfl, _⟩ := mem_QuotOp.mp hp; exact ⟨y, c, rfl⟩
  have hwell : ∀ y x1 x2, y ∈ FINSEQ_2.tuplesOn (MARGREL1.arity o) C →
      FINSEQ_1.isFinSequenceOf U1.carrier x1 → FINSEQ_3.isRepresentativesFS E y x1 →
      FINSEQ_1.isFinSequenceOf U1.carrier x2 → FINSEQ_3.isRepresentativesFS E y x2 →
      EQREL_1.Class E (FUNCT_1.apply o x1) = EQREL_1.Class E (FUNCT_1.apply o x2) := by
    intro y x1 x2 hy hx1 hr1 hx2 hr2
    have hyt := (FINSEQ_2.mem_tuplesOn_iff _ _ y).mp hy
    have hxd1 : x1 ∈ RELAT_1.dom o := by
      rw [hdomo, FINSEQ_2.mem_tuplesOn_iff]; exact ⟨hx1, hr1.1.trans hyt.2⟩
    have hxd2 : x2 ∈ RELAT_1.dom o := by
      rw [hdomo, FINSEQ_2.mem_tuplesOn_iff]; exact ⟨hx2, hr2.1.trans hyt.2⟩
    have hext : TARSKI.pair x1 x2 ∈ FINSEQ_3.ExtendRel U1.carrier E := by
      refine (FINSEQ_3.def3 hx1 hx2).mpr ⟨hr1.1.trans hr2.1.symm, fun k hk => ?_⟩
      have hdom12 : RELAT_1.dom x1 = RELAT_1.dom x2 := by
        rw [← FINSEQ_1.def3 hx1.1, ← FINSEQ_1.def3 hx2.1, hr1.1, hr2.1]
      have hx1k : FUNCT_1.apply x1 k ∈ U1.carrier :=
        hx1.2 _ ((FUNCT_1.def3 hx1.1.1.2).mpr ⟨k, hk, rfl⟩)
      exact (EQREL_1.th35 hE.1 hx1k).mpr ((hr1.2 k hk).trans (hr2.2 k (hdom12 ▸ hk)).symm)
    have hcong := hE.2 n hn x1 x2 hx1 hx2 hxd1 hxd2 hext
    have hv1 : FUNCT_1.apply o x1 ∈ U1.carrier :=
      pf_rng_sub hpfo _ ((FUNCT_1.def3 hpfo.1.2).mpr ⟨x1, hxd1, rfl⟩)
    exact (EQREL_1.th35 hE.1 hv1).mp hcong
  have hfunlike : FUNCT_1.isFunctionLike qo := fun y c1 c2 h1 h2 => by
    obtain ⟨hp1, y1, c1', heq1, x1, hx1, hr1, hc1⟩ := mem_QuotOp.mp h1
    obtain ⟨_, y2, c2', heq2, x2, hx2, hr2, hc2⟩ := mem_QuotOp.mp h2
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq1
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq2
    have hy : y ∈ FINSEQ_2.tuplesOn (MARGREL1.arity o) C := (ZFMISC_1.th87.mp hp1).1
    rw [hc1, hc2]
    exact hwell y x1 x2 hy hx1 hr1 hx2 hr2
  have hsub : qo ⊆ ZFMISC_1.product (FINSEQ_1.finSeqs C) C := fun p hp => by
    obtain ⟨hprod, _⟩ := mem_QuotOp.mp hp
    obtain ⟨y, c, rfl⟩ := hrel p hp
    have ⟨hy, hc⟩ := ZFMISC_1.th87.mp hprod
    exact ZFMISC_1.th87.mpr ⟨(FINSEQ_1.def11 C y).mpr ((FINSEQ_2.mem_tuplesOn_iff _ _ y).mp hy).1, hc⟩
  have hpf : PARTFUN1.isPartFunc qo (FINSEQ_1.finSeqs C) C := ⟨⟨hrel, hfunlike⟩, hsub⟩
  have hpair : ∀ y x, y ∈ FINSEQ_2.tuplesOn (MARGREL1.arity o) C →
      FINSEQ_1.isFinSequenceOf U1.carrier x → FINSEQ_3.isRepresentativesFS E y x →
      TARSKI.pair y (EQREL_1.Class E (FUNCT_1.apply o x)) ∈ qo := by
    intro y x hy hx hr
    have hyt := (FINSEQ_2.mem_tuplesOn_iff _ _ y).mp hy
    have hxd : x ∈ RELAT_1.dom o := by
      rw [hdomo, FINSEQ_2.mem_tuplesOn_iff]; exact ⟨hx, hr.1.trans hyt.2⟩
    have hv : FUNCT_1.apply o x ∈ U1.carrier :=
      pf_rng_sub hpfo _ ((FUNCT_1.def3 hpfo.1.2).mpr ⟨x, hxd, rfl⟩)
    have hclC : EQREL_1.Class E (FUNCT_1.apply o x) ∈ C := (EQREL_1.def3 hE.1).mpr ⟨_, hv, rfl⟩
    exact mem_QuotOp.mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hclC⟩, y, _, rfl, x, hx, hr, rfl⟩
  have hdom : RELAT_1.dom qo = FINSEQ_2.tuplesOn (MARGREL1.arity o) C := by
    apply TARSKI.extensionality; intro y; constructor
    · intro hy
      obtain ⟨c, hp⟩ := (RELAT_1.dom_iff qo y).mp hy
      exact (ZFMISC_1.th87.mp (mem_QuotOp.mp hp).1).1
    · intro hy
      have hyfs := ((FINSEQ_2.mem_tuplesOn_iff _ _ y).mp hy).1
      obtain ⟨x, hx, hr⟩ := FINSEQ_3.th122 hU1.1 hE.1 hyfs
      exact (RELAT_1.dom_iff qo y).mpr ⟨_, hpair y x hy hx hr⟩
  have hhom : MARGREL1.isHomogeneous qo := by
    intro x y _ _ hx hy
    have hx' := (FINSEQ_2.mem_tuplesOn_iff _ _ x).mp (hdom ▸ hx)
    have hy' := (FINSEQ_2.mem_tuplesOn_iff _ _ y).mp (hdom ▸ hy)
    rw [← FINSEQ_1.def3 hx'.1.1, ← FINSEQ_1.def3 hy'.1.1, hx'.2, hy'.2]
  have hqt : MARGREL1.isQuasiTotal C qo := by
    intro x y _ hy hlen hxdom
    have hx' := (FINSEQ_2.mem_tuplesOn_iff _ _ x).mp (hdom ▸ hxdom)
    rw [hdom, FINSEQ_2.mem_tuplesOn_iff]
    exact ⟨hy, hlen.symm.trans hx'.2⟩
  have hne_dom : RELAT_1.dom qo ≠ (∅ : TarskiSet.{u}) := by
    rw [hdom]
    exact tuplesOn_nonempty (MARGREL1.def25_isNatural o) (classes_nonempty hU1.1 hE.1)
  have hne : qo ≠ (∅ : TarskiSet.{u}) := fun h0 => hne_dom (by
    apply TARSKI.extensionality; intro x; constructor
    · intro hx; obtain ⟨y, hp⟩ := (RELAT_1.dom_iff qo x).mp hx; rw [h0] at hp; exact (not_mem_empty _ hp).elim
    · intro hx; exact (not_mem_empty _ hx).elim)
  have har : MARGREL1.arity qo = MARGREL1.arity o := by
    obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hne_dom
    have hy0' := (FINSEQ_2.mem_tuplesOn_iff _ _ y0).mp (hdom ▸ hy0)
    exact ((MARGREL1.def25 hhom).1 ⟨y0, hy0'.1.1, hy0⟩ y0 hy0'.1.1 hy0).trans hy0'.2
  refine ⟨hpf, hhom, hqt, hne, hdom, har, fun y x hy hx hr => ?_⟩
  exact (((FUNCT_1.th1 hfunlike).mp (hpair y x hy hx hr)).2).symm

/-- ALG_1:def 9: QuotOpSeq(U1, E), the PFuncFinSequence of quotient operations on Classes(U1.carrier, E). -/
noncomputable def QuotOpSeq (U1 : UAStr.{u}) (E : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (RELAT_1.dom U1.charact)
      (PARTFUN1.PFuncs (FINSEQ_1.finSeqs (EQREL_1.Classes U1.carrier E)) (EQREL_1.Classes U1.carrier E)))
    (fun p => ∃ n, n ∈ RELAT_1.dom U1.charact ∧
      p = TARSKI.pair n (QuotOp U1 (FUNCT_1.apply U1.charact n) E)))

theorem QuotOpSeq_props {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {E : TarskiSet.{u}}
    (hE : isCongruence U1 E) :
    MARGREL1.isPFuncFinSequence (EQREL_1.Classes U1.carrier E) (QuotOpSeq U1 E) ∧
      FINSEQ_1.len (QuotOpSeq U1 E) = FINSEQ_1.len U1.charact ∧
      RELAT_1.dom (QuotOpSeq U1 E) = RELAT_1.dom U1.charact ∧
      ∀ n, n ∈ RELAT_1.dom (QuotOpSeq U1 E) →
        FUNCT_1.apply (QuotOpSeq U1 E) n = QuotOp U1 (FUNCT_1.apply U1.charact n) E := by
  let C := EQREL_1.Classes U1.carrier E
  let S := QuotOpSeq U1 E
  have hmem : ∀ p, p ∈ S ↔
      p ∈ ZFMISC_1.product (RELAT_1.dom U1.charact) (PARTFUN1.PFuncs (FINSEQ_1.finSeqs C) C) ∧
      ∃ n, n ∈ RELAT_1.dom U1.charact ∧ p = TARSKI.pair n (QuotOp U1 (FUNCT_1.apply U1.charact n) E) :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hrel : RELAT_1.isRelation S := fun p hp => by
    obtain ⟨_, n, _, rfl⟩ := (hmem p).mp hp; exact ⟨n, _, rfl⟩
  have hfl : FUNCT_1.isFunctionLike S := fun x y1 y2 h1 h2 => by
    obtain ⟨_, n1, _, he1⟩ := (hmem _).mp h1
    obtain ⟨_, n2, _, he2⟩ := (hmem _).mp h2
    have ⟨hn1, hy1⟩ := XTUPLE_0.th1 he1
    have ⟨hn2, hy2⟩ := XTUPLE_0.th1 he2
    rw [hy1, hy2, ← hn1, ← hn2]
  have hpair : ∀ n, n ∈ RELAT_1.dom U1.charact →
      TARSKI.pair n (QuotOp U1 (FUNCT_1.apply U1.charact n) E) ∈ S := fun n hn => by
    have hq := (QuotOp_props hU1 hn hE).1
    have hdom_sub : RELAT_1.dom (QuotOp U1 (FUNCT_1.apply U1.charact n) E) ⊆ FINSEQ_1.finSeqs C := fun x hx => by
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      exact (ZFMISC_1.th87.mp (hq.2 _ hp)).1
    exact (hmem _).mpr ⟨ZFMISC_1.th87.mpr
      ⟨hn, (PARTFUN1.def3 _ _ _).mpr ⟨_, hq.1, rfl, hdom_sub, pf_rng_sub hq⟩⟩, n, hn, rfl⟩
  have hdom : RELAT_1.dom S = RELAT_1.dom U1.charact := by
    apply TARSKI.extensionality; intro n; constructor
    · intro hn
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff S n).mp hn
      exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).1
    · intro hn
      exact (RELAT_1.dom_iff S n).mpr ⟨_, hpair n hn⟩
  have hfs1 := U1.charact_isPFuncFinSequence.1
  have hfsS : FINSEQ_1.isFinSequence S :=
    ⟨⟨hrel, hfl⟩, FINSEQ_1.len U1.charact, FINSEQ_1.len_isNatural hfs1,
      hdom.trans (FINSEQ_1.def3 hfs1).symm⟩
  have hlenS : FINSEQ_1.len S = FINSEQ_1.len U1.charact :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfsS) (FINSEQ_1.len_isNatural hfs1)
      ((FINSEQ_1.def3 hfsS).trans (hdom.trans (FINSEQ_1.def3 hfs1).symm))
  have hrng : RELAT_1.rng S ⊆ PARTFUN1.PFuncs (FINSEQ_1.finSeqs C) C := fun y hy => by
    obtain ⟨n, hp⟩ := (RELAT_1.rng_iff S y).mp hy
    exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).2
  refine ⟨⟨hfsS, hrng⟩, hlenS, hdom, fun n hn => ?_⟩
  exact (((FUNCT_1.th1 hfl).mp (hpair n (hdom ▸ hn))).2).symm

/-- ALG_1:def 10: QuotUnivAlg(U1, E) = UAStr(# Classes(U1.carrier, E), QuotOpSeq(U1, E) #). -/
noncomputable def QuotUnivAlg {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {E : TarskiSet.{u}}
    (hE : isCongruence U1 E) : UAStr.{u} :=
  UAStr.mk (STRUCT_0.OneSorted.mk (EQREL_1.Classes U1.carrier E)) (QuotOpSeq U1 E)
    (QuotOpSeq_props hU1 hE).1

/-- Registration: QuotUnivAlg(U1, E) is a Universal_Algebra similar to U1. -/
theorem QuotUnivAlg_isUniversalAlgebra {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1)
    {E : TarskiSet.{u}} (hE : isCongruence U1 E) :
    isUniversalAlgebra (QuotUnivAlg hU1 hE) ∧ areSimilar U1 (QuotUnivAlg hU1 hE) := by
  let Q := QuotUnivAlg hU1 hE
  have hqs := QuotOpSeq_props hU1 hE
  have hCne : Q.carrier ≠ (∅ : TarskiSet.{u}) := classes_nonempty hU1.1 hE.1
  have hpart : isPartial Q := by
    intro n h hn heq
    have hn1 : n ∈ RELAT_1.dom U1.charact := hqs.2.2.1 ▸ hn
    change h = FUNCT_1.apply (QuotOpSeq U1 E) n at heq
    rw [heq, hqs.2.2.2 n hn]
    exact (QuotOp_props hU1 hn1 hE).2.1
  have hqt : isQuasiTotal Q := by
    intro n h hn heq
    have hn1 : n ∈ RELAT_1.dom U1.charact := hqs.2.2.1 ▸ hn
    change h = FUNCT_1.apply (QuotOpSeq U1 E) n at heq
    rw [heq, hqs.2.2.2 n hn]
    exact (QuotOp_props hU1 hn1 hE).2.2.1
  have hne_ops : ∀ n, n ∈ RELAT_1.dom Q.charact → FUNCT_1.apply Q.charact n ≠ (∅ : TarskiSet.{u}) := by
    intro n hn
    have hn1 : n ∈ RELAT_1.dom U1.charact := hqs.2.2.1 ▸ hn
    change FUNCT_1.apply (QuotOpSeq U1 E) n ≠ (∅ : TarskiSet.{u})
    rw [hqs.2.2.2 n hn]
    exact (QuotOp_props hU1 hn1 hE).2.2.2.1
  have hcne : Q.charact ≠ (∅ : TarskiSet.{u}) := by
    have hdom_ne : RELAT_1.dom U1.charact ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU1.2.2.2.1 (RELAT_1.th41 U1.charact_isPFuncFinSequence.1.1.1 (Or.inl h0))
    intro h0
    apply hdom_ne
    rw [← hqs.2.2.1]
    apply TARSKI.extensionality; intro x; constructor
    · intro hx; obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp hx; change TARSKI.pair x y ∈ Q.charact at hp
      rw [h0] at hp; exact (not_mem_empty _ hp).elim
    · intro hx; exact (not_mem_empty _ hx).elim
  have hUA : isUniversalAlgebra Q := ⟨hCne, hpart, hqt, hcne, hne_ops⟩
  have hsim : areSimilar U1 Q := by
    have h1 := UNIALG_1.def4 U1
    have h2 := UNIALG_1.def4 Q
    have hfs1 := (UNIALG_1.signature_isFinSequenceOf_NAT U1).1
    have hfs2 := (UNIALG_1.signature_isFinSequenceOf_NAT Q).1
    have hdom : RELAT_1.dom (signature U1) = RELAT_1.dom (signature Q) := by
      rw [← FINSEQ_1.def3 hfs1, ← FINSEQ_1.def3 hfs2, h1.1, h2.1, ← hqs.2.1]; rfl
    apply FUNCT_1.th2 hfs1.1 hfs2.1 hdom
    intro n hn
    have hn2 : n ∈ RELAT_1.dom (signature Q) := hdom ▸ hn
    have hnd1 : n ∈ RELAT_1.dom U1.charact := by
      rw [← FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1, ← h1.1, FINSEQ_1.def3 hfs1]; exact hn
    have hnd2 : n ∈ RELAT_1.dom Q.charact := hqs.2.2.1.symm ▸ hnd1
    rw [h1.2 n hn _ rfl, h2.2 n hn2 _ rfl]
    change MARGREL1.arity (FUNCT_1.apply U1.charact n) = MARGREL1.arity (FUNCT_1.apply (QuotOpSeq U1 E) n)
    rw [hqs.2.2.2 n hnd2]
    exact (QuotOp_props hU1 hnd1 hE).2.2.2.2.2.1.symm
  exact ⟨hUA, hsim⟩

/-- ALG_1:def 11: Nat_Hom(U1, E) : U1 → QuotUnivAlg(U1, E), x ↦ Class(E, x). -/
noncomputable def Nat_Hom (U1 : UAStr.{u}) (E : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product U1.carrier (EQREL_1.Classes U1.carrier E))
    (fun p => ∃ x, x ∈ U1.carrier ∧ p = TARSKI.pair x (EQREL_1.Class E x)))

theorem Nat_Hom_props {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {E : TarskiSet.{u}}
    (hE : isCongruence U1 E) :
    FUNCT_2.isFunctionOf (Nat_Hom U1 E) U1.carrier (QuotUnivAlg hU1 hE).carrier ∧
      ∀ x, x ∈ U1.carrier → FUNCT_1.apply (Nat_Hom U1 E) x = EQREL_1.Class E x := by
  let C := EQREL_1.Classes U1.carrier E
  let f := Nat_Hom U1 E
  have hmem : ∀ p, p ∈ f ↔
      p ∈ ZFMISC_1.product U1.carrier C ∧ ∃ x, x ∈ U1.carrier ∧ p = TARSKI.pair x (EQREL_1.Class E x) :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hrel : RELAT_1.isRelation f := fun p hp => by
    obtain ⟨_, x, _, rfl⟩ := (hmem p).mp hp; exact ⟨x, _, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    obtain ⟨_, x1, _, he1⟩ := (hmem _).mp h1
    obtain ⟨_, x2, _, he2⟩ := (hmem _).mp h2
    have ⟨hx1, hy1⟩ := XTUPLE_0.th1 he1
    have ⟨hx2, hy2⟩ := XTUPLE_0.th1 he2
    rw [hy1, hy2, ← hx1, ← hx2]
  have hpair : ∀ x, x ∈ U1.carrier → TARSKI.pair x (EQREL_1.Class E x) ∈ f := fun x hx =>
    (hmem _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, (EQREL_1.def3 hE.1).mpr ⟨x, hx, rfl⟩⟩, x, hx, rfl⟩
  have hdom : RELAT_1.dom f = U1.carrier := by
    apply TARSKI.extensionality; intro x; constructor
    · intro hx
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff f x).mp hx
      exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).1
    · intro hx
      exact (RELAT_1.dom_iff f x).mpr ⟨_, hpair x hx⟩
  have hrng : RELAT_1.rng f ⊆ C := fun y hy => by
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff f y).mp hy
    exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).2
  have hfun : FUNCT_2.isFunctionOf f U1.carrier C := by
    have := FUNCT_2.th2 ⟨hrel, hfl⟩ hrng; rwa [hdom] at this
  exact ⟨hfun, fun x hx => (((FUNCT_1.th1 hfl).mp (hpair x hx)).2).symm⟩

/-- ALG_1:17: Nat_Hom(U1, E) is a homomorphism from U1 to QuotUnivAlg(U1, E). -/
theorem th17 {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {E : TarskiSet.{u}}
    (hE : isCongruence U1 E) :
    isHomomorphism U1 (QuotUnivAlg hU1 hE) (Nat_Hom U1 E) := by
  have ⟨hQ, hsim⟩ := QuotUnivAlg_isUniversalAlgebra hU1 hE
  have hnh := Nat_Hom_props hU1 hE
  have hqs := QuotOpSeq_props hU1 hE
  refine ⟨hsim, fun n hn x hx hxd => ?_⟩
  have hop : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hpfo := (operation_props hU1 hop).1
  have hval : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
    pf_rng_sub hpfo _ ((FUNCT_1.def3 hpfo.1.2).mpr ⟨x, hxd, rfl⟩)
  have hcs := comp_finSeq_spec hQ.1 hnh.1 hx
  have hxt := (FINSEQ_2.mem_tuplesOn_iff _ _ x).mp (op_dom_eq hU1 hop ▸ hxd)
  have hyt : RELAT_1.comp x (Nat_Hom U1 E) ∈
      FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U1.charact n)) (QuotUnivAlg hU1 hE).carrier :=
    (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨hcs.1, hcs.2.1.trans hxt.2⟩
  have hrep : FINSEQ_3.isRepresentativesFS E (RELAT_1.comp x (Nat_Hom U1 E)) x := by
    refine ⟨hcs.2.1.symm, fun k hk => ?_⟩
    rw [hcs.2.2.2 k hk]
    exact (hnh.2 _ (hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨k, hk, rfl⟩))).symm
  have hnQ : n ∈ RELAT_1.dom (QuotUnivAlg hU1 hE).charact := hqs.2.2.1.symm ▸ hn
  change FUNCT_1.apply (Nat_Hom U1 E) (FUNCT_1.apply (FUNCT_1.apply U1.charact n) x) =
    FUNCT_1.apply (FUNCT_1.apply (QuotOpSeq U1 E) n) (RELAT_1.comp x (Nat_Hom U1 E))
  rw [hnh.2 _ hval, hqs.2.2.2 n hnQ]
  exact ((QuotOp_props hU1 hn hE).2.2.2.2.2.2 _ x hyt hx hrep).symm

/-- ALG_1:18: Nat_Hom(U1, E) is an epimorphism from U1 to QuotUnivAlg(U1, E). -/
theorem th18 {U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) {E : TarskiSet.{u}}
    (hE : isCongruence U1 E) :
    isEpimorphism U1 (QuotUnivAlg hU1 hE) (Nat_Hom U1 E) := by
  have ⟨hQ, _⟩ := QuotUnivAlg_isUniversalAlgebra hU1 hE
  have hnh := Nat_Hom_props hU1 hE
  refine ⟨th17 hU1 hE, ?_⟩
  apply TARSKI.extensionality; intro c; constructor
  · exact fun hc => rng_sub_codomain hnh.1 c hc
  · intro hc
    obtain ⟨x, hx, rfl⟩ := EQREL_1.th36 hE.1 hc
    rw [← hnh.2 x hx]
    exact (FUNCT_1.def3 hnh.1.1.1.2).mpr ⟨x, (FUNCT_2.functionOf_dom_eq hnh.1 hQ.1).symm ▸ hx, rfl⟩

/-! ## Kernel Congruence Cng(f), HomQuot(f), and First Isomorphism Theorem (Def12–Def13, Th19–Th21) -/

/-- ALG_1:def 12: Cng(f) = { [a, b] ∈ U1 × U1 | f.a = f.b }, the kernel congruence of homomorphism f. -/
noncomputable def Cng (U1 : UAStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product U1.carrier U1.carrier)
    (fun p => ∃ a b, p = TARSKI.pair a b ∧ FUNCT_1.apply f a = FUNCT_1.apply f b))

theorem mem_Cng {U1 : UAStr.{u}} {f a b : TarskiSet.{u}} :
    TARSKI.pair a b ∈ Cng U1 f ↔
      a ∈ U1.carrier ∧ b ∈ U1.carrier ∧ FUNCT_1.apply f a = FUNCT_1.apply f b := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product U1.carrier U1.carrier)
    (fun p => ∃ a b, p = TARSKI.pair a b ∧ FUNCT_1.apply f a = FUNCT_1.apply f b)) (TARSKI.pair a b)
  unfold Cng; rw [hspec, ZFMISC_1.th87]
  constructor
  · rintro ⟨⟨ha, hb⟩, a', b', heq, hfeq⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    exact ⟨ha, hb, hfeq⟩
  · rintro ⟨ha, hb, hfeq⟩
    exact ⟨⟨ha, hb⟩, a, b, rfl, hfeq⟩

/-- Cng(f) is a Congruence of U1 for any homomorphism f : U1 → U2 (ALG_1:def 12). -/
theorem Cng_isCongruence {U1 U2 : UAStr.{u}} (_hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    isCongruence U1 (Cng U1 f) := by
  have hsub : Cng U1 f ⊆ ZFMISC_1.product U1.carrier U1.carrier := fun p hp =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation _ _) p).mp hp).1
  have hrel : RELSET_1.isRelationOf (Cng U1 f) U1.carrier U1.carrier := hsub
  have htot : PARTFUN1.isTotal (Cng U1 f) U1.carrier := by
    apply TARSKI.extensionality; intro x; constructor
    · intro hx
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      exact (mem_Cng.mp hp).1
    · intro hx
      exact (RELAT_1.dom_iff _ x).mpr ⟨x, mem_Cng.mpr ⟨hx, hx, rfl⟩⟩
  have hsym : RELAT_2.isSymmetric (Cng U1 f) := fun x y _ _ hxy => by
    have ⟨hx, hy, heq⟩ := mem_Cng.mp hxy
    exact mem_Cng.mpr ⟨hy, hx, heq.symm⟩
  have htra : RELAT_2.isTransitive (Cng U1 f) := fun x y z _ _ _ hxy hyz => by
    have ⟨hx, _, h1⟩ := mem_Cng.mp hxy
    have ⟨_, hz, h2⟩ := mem_Cng.mp hyz
    exact mem_Cng.mpr ⟨hx, hz, h1.trans h2⟩
  have hEq : EQREL_1.isEquivalenceRelation U1.carrier (Cng U1 f) :=
    ⟨hrel, htot, hsym, htra⟩
  refine ⟨hEq, fun n hn x y hx hy hxd hyd hext => ?_⟩
  have hop : isOperation U1 (FUNCT_1.apply U1.charact n) :=
    (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
  have hpfo := (operation_props _hU1 hop).1
  have hvx : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
    pf_rng_sub hpfo _ ((FUNCT_1.def3 hpfo.1.2).mpr ⟨x, hxd, rfl⟩)
  have hvy : FUNCT_1.apply (FUNCT_1.apply U1.charact n) y ∈ U1.carrier :=
    pf_rng_sub hpfo _ ((FUNCT_1.def3 hpfo.1.2).mpr ⟨y, hyd, rfl⟩)
  have ⟨hlen, hall⟩ := (FINSEQ_3.def3 hx hy).mp hext
  have hcsx := comp_finSeq_spec hU2.1 hf hx
  have hcsy := comp_finSeq_spec hU2.1 hf hy
  have hdomxy : RELAT_1.dom x = RELAT_1.dom y := by
    rw [← FINSEQ_1.def3 hx.1, ← FINSEQ_1.def3 hy.1, hlen]
  have hxf_eq : RELAT_1.comp x f = RELAT_1.comp y f := by
    apply FUNCT_1.th2 hcsx.1.1.1 hcsy.1.1.1 (hcsx.2.2.1.trans (hdomxy.trans hcsy.2.2.1.symm))
    intro k hk
    have hkx : k ∈ RELAT_1.dom x := hcsx.2.2.1 ▸ hk
    rw [hcsx.2.2.2 k hkx, hcsy.2.2.2 k (hdomxy ▸ hkx)]
    exact (mem_Cng.mp (hall k hkx)).2.2
  refine mem_Cng.mpr ⟨hvx, hvy, ?_⟩
  rw [hhom.2 n hn x hx hxd, hhom.2 n hn y hy hyd, hxf_eq]

/-- ALG_1:def 13: HomQuot(f) : QuotUnivAlg(U1, Cng(f)) → U2, Class(Cng(f), a) ↦ f.a. -/
noncomputable def HomQuot (U1 U2 : UAStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (EQREL_1.Classes U1.carrier (Cng U1 f)) U2.carrier)
    (fun p => ∃ a, a ∈ U1.carrier ∧ p = TARSKI.pair (EQREL_1.Class (Cng U1 f) a) (FUNCT_1.apply f a)))

theorem HomQuot_props {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    let hE := Cng_isCongruence hU1 hU2 hf hhom
    FUNCT_2.isFunctionOf (HomQuot U1 U2 f) (QuotUnivAlg hU1 hE).carrier U2.carrier ∧
      ∀ a, a ∈ U1.carrier →
        FUNCT_1.apply (HomQuot U1 U2 f) (EQREL_1.Class (Cng U1 f) a) = FUNCT_1.apply f a := by
  have hE := Cng_isCongruence hU1 hU2 hf hhom
  let C := EQREL_1.Classes U1.carrier (Cng U1 f)
  let g := HomQuot U1 U2 f
  have hmem : ∀ p, p ∈ g ↔
      p ∈ ZFMISC_1.product C U2.carrier ∧
      ∃ a, a ∈ U1.carrier ∧ p = TARSKI.pair (EQREL_1.Class (Cng U1 f) a) (FUNCT_1.apply f a) :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hrel : RELAT_1.isRelation g := fun p hp => by
    obtain ⟨_, a, _, rfl⟩ := (hmem p).mp hp; exact ⟨_, _, rfl⟩
  have hfl : FUNCT_1.isFunctionLike g := fun c y1 y2 h1 h2 => by
    obtain ⟨_, a1, ha1, he1⟩ := (hmem _).mp h1
    obtain ⟨_, a2, _, he2⟩ := (hmem _).mp h2
    have ⟨hc1, hy1⟩ := XTUPLE_0.th1 he1
    have ⟨hc2, hy2⟩ := XTUPLE_0.th1 he2
    have hceq : EQREL_1.Class (Cng U1 f) a1 = EQREL_1.Class (Cng U1 f) a2 := hc1.symm.trans hc2
    rw [hy1, hy2]
    exact (mem_Cng.mp ((EQREL_1.th35 hE.1 ha1).mpr hceq)).2.2
  have hpair : ∀ a, a ∈ U1.carrier →
      TARSKI.pair (EQREL_1.Class (Cng U1 f) a) (FUNCT_1.apply f a) ∈ g := fun a ha =>
    (hmem _).mpr ⟨ZFMISC_1.th87.mpr
      ⟨(EQREL_1.def3 hE.1).mpr ⟨a, ha, rfl⟩, apply_mem_cod hf hU2.1 ha⟩, a, ha, rfl⟩
  have hdom : RELAT_1.dom g = C := by
    apply TARSKI.extensionality; intro c; constructor
    · intro hc
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff g c).mp hc
      exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).1
    · intro hc
      obtain ⟨a, ha, rfl⟩ := EQREL_1.th36 hE.1 hc
      exact (RELAT_1.dom_iff g _).mpr ⟨_, hpair a ha⟩
  have hrng : RELAT_1.rng g ⊆ U2.carrier := fun y hy => by
    obtain ⟨c, hp⟩ := (RELAT_1.rng_iff g y).mp hy
    exact (ZFMISC_1.th87.mp ((hmem _).mp hp).1).2
  have hfun : FUNCT_2.isFunctionOf g C U2.carrier := by
    have := FUNCT_2.th2 ⟨hrel, hfl⟩ hrng; rwa [hdom] at this
  exact ⟨hfun, fun a ha => (((FUNCT_1.th1 hfl).mp (hpair a ha)).2).symm⟩

/-- ALG_1:19: HomQuot(f) is a monomorphism from QuotUnivAlg(U1, Cng(f)) to U2. -/
theorem th19 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hhom : isHomomorphism U1 U2 f) :
    isMonomorphism (QuotUnivAlg hU1 (Cng_isCongruence hU1 hU2 hf hhom)) U2 (HomQuot U1 U2 f) := by
  have hE := Cng_isCongruence hU1 hU2 hf hhom
  have ⟨hQ, hsim1Q⟩ := QuotUnivAlg_isUniversalAlgebra hU1 hE
  have hqs := QuotOpSeq_props hU1 hE
  have hhq := HomQuot_props hU1 hU2 hf hhom
  have hhomQ : isHomomorphism (QuotUnivAlg hU1 hE) U2 (HomQuot U1 U2 f) := by
    refine ⟨hsim1Q.symm.trans hhom.1, fun n hn y hy hyd => ?_⟩
    have hn1 : n ∈ RELAT_1.dom U1.charact := hqs.2.2.1 ▸ hn
    have hop1 : isOperation U1 (FUNCT_1.apply U1.charact n) :=
      (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩
    have hqop := QuotOp_props hU1 hn1 hE
    have hyt : y ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U1.charact n))
        (EQREL_1.Classes U1.carrier (Cng U1 f)) := by
      change y ∈ RELAT_1.dom (FUNCT_1.apply (QuotOpSeq U1 (Cng U1 f)) n) at hyd
      rw [← hqop.2.2.2.2.1, ← hqs.2.2.2 n hn]; exact hyd
    obtain ⟨x, hx, hrep⟩ := FINSEQ_3.th122 hU1.1 hE.1 hy
    have hxd : x ∈ RELAT_1.dom (FUNCT_1.apply U1.charact n) := by
      rw [op_dom_eq hU1 hop1, FINSEQ_2.mem_tuplesOn_iff]
      exact ⟨hx, hrep.1.trans ((FINSEQ_2.mem_tuplesOn_iff _ _ y).mp hyt).2⟩
    have hval1 : FUNCT_1.apply (FUNCT_1.apply U1.charact n) x ∈ U1.carrier :=
      pf_rng_sub (operation_props hU1 hop1).1 _
        ((FUNCT_1.def3 (operation_props hU1 hop1).1.1.2).mpr ⟨x, hxd, rfl⟩)
    have hcsy := comp_finSeq_spec hU2.1 hhq.1 hy
    have hcsx := comp_finSeq_spec hU2.1 hf hx
    have hdomxy : RELAT_1.dom x = RELAT_1.dom y := by
      rw [← FINSEQ_1.def3 hx.1, ← FINSEQ_1.def3 hy.1, hrep.1]
    have hcomp_eq : RELAT_1.comp y (HomQuot U1 U2 f) = RELAT_1.comp x f := by
      apply FUNCT_1.th2 hcsy.1.1.1 hcsx.1.1.1 (hcsy.2.2.1.trans (hdomxy.symm.trans hcsx.2.2.1.symm))
      intro k hk
      have hky : k ∈ RELAT_1.dom y := hcsy.2.2.1 ▸ hk
      have hkx : k ∈ RELAT_1.dom x := hdomxy.symm ▸ hky
      rw [hcsy.2.2.2 k hky, hcsx.2.2.2 k hkx, ← hrep.2 k hkx]
      exact hhq.2 _ (hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨k, hkx, rfl⟩))
    change FUNCT_1.apply (HomQuot U1 U2 f) (FUNCT_1.apply (FUNCT_1.apply (QuotOpSeq U1 (Cng U1 f)) n) y) =
      FUNCT_1.apply (FUNCT_1.apply U2.charact n) (RELAT_1.comp y (HomQuot U1 U2 f))
    rw [hqs.2.2.2 n hn, hqop.2.2.2.2.2.2 y x hyt hx hrep, hhq.2 _ hval1, hcomp_eq]
    exact hhom.2 n hn1 x hx hxd
  have hoto : FUNCT_1.isOneToOne (HomQuot U1 U2 f) := by
    intro c1 c2 hc1 hc2 heq
    have hdomg : RELAT_1.dom (HomQuot U1 U2 f) = (QuotUnivAlg hU1 hE).carrier :=
      FUNCT_2.functionOf_dom_eq hhq.1 hU2.1
    obtain ⟨a1, ha1, rfl⟩ := EQREL_1.th36 hE.1 (hdomg ▸ hc1)
    obtain ⟨a2, ha2, rfl⟩ := EQREL_1.th36 hE.1 (hdomg ▸ hc2)
    rw [hhq.2 a1 ha1, hhq.2 a2 ha2] at heq
    exact (EQREL_1.th35 hE.1 ha1).mp (mem_Cng.mpr ⟨ha1, ha2, heq⟩)
  exact ⟨hhomQ, hoto⟩

/-- ALG_1:20: If f is an epimorphism U1 → U2, then HomQuot(f) is an isomorphism QuotUnivAlg(U1, Cng(f)) → U2. -/
theorem th20 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hepi : isEpimorphism U1 U2 f) :
    isIsomorphism (QuotUnivAlg hU1 (Cng_isCongruence hU1 hU2 hf hepi.1)) U2 (HomQuot U1 U2 f) := by
  have hE := Cng_isCongruence hU1 hU2 hf hepi.1
  have hmono := th19 hU1 hU2 hf hepi.1
  have hhq := HomQuot_props hU1 hU2 hf hepi.1
  have hrng : RELAT_1.rng (HomQuot U1 U2 f) = U2.carrier := by
    apply TARSKI.extensionality; intro y; constructor
    · exact fun hy => rng_sub_codomain hhq.1 y hy
    · intro hy
      obtain ⟨a, hadom, hay⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hepi.2.symm ▸ hy)
      have ha : a ∈ U1.carrier := FUNCT_2.functionOf_dom_eq hf hU2.1 ▸ hadom
      rw [hay, ← hhq.2 a ha]
      have hc : EQREL_1.Class (Cng U1 f) a ∈ RELAT_1.dom (HomQuot U1 U2 f) := by
        rw [FUNCT_2.functionOf_dom_eq hhq.1 hU2.1]
        exact (EQREL_1.def3 hE.1).mpr ⟨a, ha, rfl⟩
      exact (FUNCT_1.def3 hhq.1.1.1.2).mpr ⟨_, hc, rfl⟩
  exact ⟨hmono, ⟨hmono.1, hrng⟩⟩

/-- ALG_1:21 (First Isomorphism Theorem): If f is an epimorphism U1 → U2, then QuotUnivAlg(U1, Cng(f)) and U2 are isomorphic. -/
theorem th21 {U1 U2 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f U1.carrier U2.carrier)
    (hepi : isEpimorphism U1 U2 f) :
    areIsomorphic (QuotUnivAlg hU1 (Cng_isCongruence hU1 hU2 hf hepi.1)) U2 :=
  ⟨HomQuot U1 U2 f, (HomQuot_props hU1 hU2 hf hepi.1).1, th20 hU1 hU2 hf hepi⟩

end ALG_1
