module

/-
Copyright (c) 1990-2012 Association of Mizar Users (Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0. See doc/COPYING.* and PROVENANCE.md.
-/

/-!
# MizarCCL Palomar Challenge — Compendium of Continuous Lattices (Curated Sample)

Self-contained Init-only Palomar **Challenge** surface for eight headline theorems
from the Lean 4 translation of Mizar's *Compendium of Continuous Lattices*
(Gierz, Hofmann, Keimel, Lawson, Mislove, Scott): `WAYBEL29.reg_Omega_injective_Scott`,
`WAYBEL29.reg_Scott_injective_T0`, `WAYBEL25.th38`, `WAYBEL14.th32`,
`WAYBEL19.Lawson_isHausdorff`, `WAYBEL27.th43`, `WAYBEL_4.th52`, and `WAYBEL15.th29`
(combined proof coverage 1,547 / 27,050 library theorems; full 27,050-theorem
coverage is verified by the 15 capstones in `MizarCCL.Capstone.Domains`).
All definitions are concrete (zero `definition_names` holes) over Aczel's `TarskiSet`.
The 20 supporting theorems referenced by inlined definitions are listed in `comparator.json`.
Tarski-class hypotheses (`CLASSES1.hasTarskiClass`) remain explicit.
-/

@[expose] public section
universe u

/-- Aczel pre-set: a family of pre-sets indexed by a `Type u`. -/
inductive PreSet : Type (u + 1) where
  | mk : (α : Type u) → (α → PreSet) → PreSet
namespace PreSet
/-- Extensional equivalence of pre-sets. -/
def Equiv : PreSet.{u} → PreSet.{u} → Prop
  | mk _ A, mk _ B => (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))
/-- `HIDDEN`: every Aczel pre-set is extensionally equivalent to itself. -/
theorem equiv_refl (x : PreSet.{u}) : Equiv x x := by sorry
/-- `HIDDEN`: if a pre-set `x` is extensionally equivalent to `y`, then `y` is extensionally equivalent to `x`. -/
theorem equiv_symm {x y : PreSet.{u}} (h : Equiv x y) : Equiv y x := by sorry
/-- `HIDDEN`: if pre-sets `x` and `y` are extensionally equivalent and `y` and `z` are extensionally equivalent, then `x` and `z` are extensionally equivalent. -/
theorem equiv_trans {x y z : PreSet.{u}} (hxy : Equiv x y) (hyz : Equiv y z) : Equiv x z := by sorry
/-- Setoid structure on `PreSet` induced by extensional equivalence. -/
def instSetoid : Setoid PreSet.{u} where
  r := Equiv
  iseqv := ⟨equiv_refl, fun h => equiv_symm h, fun hxy hyz => equiv_trans hxy hyz⟩
/-- Index type of an Aczel pre-set. -/
def idx : PreSet.{u} → Type u | mk α _ => α
/-- Member family of an Aczel pre-set. -/
def fam : (s : PreSet.{u}) → (s.idx → PreSet.{u}) | mk _ A => A
/-- Membership relation on Aczel pre-sets. -/
def Mem (x y : PreSet.{u}) : Prop := match y with | mk _ A => ∃ a, Equiv x (A a)
end PreSet

/-- Extensional sets: Aczel pre-sets modulo extensional equivalence. -/
def TarskiSet : Type (u + 1) := Quotient PreSet.instSetoid.{u}
namespace TarskiSet
/-- Quotient constructor mapping an Aczel pre-set to a `TarskiSet`. -/
def mk (p : PreSet.{u}) : TarskiSet.{u} := Quotient.mk PreSet.instSetoid p
/-- `HIDDEN`: extensionally equivalent pre-sets represent the same set. -/
theorem sound {p q : PreSet.{u}} (h : PreSet.Equiv p q) : mk p = mk q := by sorry
/-- Set membership (`x ∈ y`) on `TarskiSet`. -/
def mem (x y : TarskiSet.{u}) : Prop := ∃ p q : PreSet.{u}, mk p = x ∧ mk q = y ∧ PreSet.Mem p q
end TarskiSet

/-- Lean `Membership` instance exposing `x ∈ X` as `TarskiSet.mem x X`. -/
instance instMembership : Membership TarskiSet.{u} TarskiSet.{u} where mem X x := TarskiSet.mem x X
namespace TARSKI
open TarskiSet
/-- Pre-set singleton `{p}`: the one-element family pointing to `p`. -/
def singletonPre (p : PreSet.{u}) : PreSet.{u} := PreSet.mk PUnit.{u + 1} fun _ => p
/-- `TARSKI`: the singletons formed from extensionally equivalent pre-sets are extensionally equivalent. -/
theorem singletonPre_equiv {p q : PreSet.{u}} (h : PreSet.Equiv p q) :
    PreSet.Equiv (singletonPre p) (singletonPre q) := by sorry
/-- `TARSKI:def 1`: singleton set `{y}`. -/
def singleton (y : TarskiSet.{u}) : TarskiSet.{u} :=
  Quotient.liftOn y (fun p => mk (singletonPre p)) fun _ _ h =>
    sound (singletonPre_equiv h)
/-- Pre-set unordered pair `{p, q}`: the two-element family pointing to `p` and `q`. -/
def upairPre (p q : PreSet.{u}) : PreSet.{u} := PreSet.mk (ULift.{u} Bool) fun b => if b.down then p else q
/-- `TARSKI`: replacing either pre-set in an unordered pair by an extensionally equivalent pre-set gives an extensionally equivalent unordered pair. -/
theorem upairPre_equiv {p p' q q' : PreSet.{u}}
    (hp : PreSet.Equiv p p') (hq : PreSet.Equiv q q') :
    PreSet.Equiv (upairPre p q) (upairPre p' q') := by sorry
/-- `TARSKI:def 2`: unordered pair `{y, z}`. -/
def upair (y z : TarskiSet.{u}) : TarskiSet.{u} :=
  Quotient.liftOn₂ y z (fun p q => mk (upairPre p q)) fun _ _ _ _ hp hq =>
    sound (upairPre_equiv hp hq)
/-- `TARSKI:def 3`: set inclusion `X ⊆ Y` (`∀ x, x ∈ X → x ∈ Y`). -/
def subset (X Y : TarskiSet.{u}) : Prop := ∀ x, x ∈ X → x ∈ Y
/-- Lean `HasSubset` instance exposing `X ⊆ Y` as `TARSKI.subset X Y`. -/
instance instHasSubset : HasSubset TarskiSet.{u} where Subset := subset
/-- Pre-set union: combines all elements of elements of a pre-set. -/
def unionPre : PreSet.{u} → PreSet.{u} := fun x =>
  .mk (Σ a : x.idx, (x.fam a).idx) fun p => (x.fam p.1).fam p.2
/-- `TARSKI`: the unions of extensionally equivalent pre-sets are extensionally equivalent. -/
theorem unionPre_equiv {p q : PreSet.{u}} (h : PreSet.Equiv p q) :
    PreSet.Equiv (unionPre p) (unionPre q) := by sorry
/-- `TARSKI:def 4`: big union `⋃ X` of a family of sets. -/
def union (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Quotient.liftOn X (fun p => mk (unionPre p)) fun _ _ h =>
    sound (unionPre_equiv h)
/-- `TARSKI:def 5`: Kuratowski ordered pair `⟨x, y⟩ = {{x, y}, {x}}`. -/
def pair (x y : TarskiSet.{u}) : TarskiSet.{u} := upair (upair x y) (singleton x)
/-- `TARSKI:def 6`: equipotence of sets (existence of a bijection encoded as a relation). -/
def are_equipotent (X Y : TarskiSet.{u}) : Prop :=
  ∃ Z : TarskiSet.{u},
    (∀ x, x ∈ X → ∃ y, y ∈ Y ∧ pair x y ∈ Z) ∧
    (∀ y, y ∈ Y → ∃ x, x ∈ X ∧ pair x y ∈ Z) ∧
    ∀ x y z u, pair x y ∈ Z → pair z u ∈ Z → (x = z ↔ y = u)
end TARSKI
namespace XBOOLE_0
open TarskiSet TARSKI
/-- Mizar `the set`: an arbitrary inhabitant used only to feed Separation when constructing the empty set. -/
def theSet : TarskiSet.{u} := TARSKI.singleton (mk (.mk PEmpty fun e => nomatch e))
/-- `XBOOLE_0:sch Separation`: for any set `A` and property `P`, there is a set whose elements are exactly the elements of `A` satisfying `P`. -/
theorem sch_separation (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, ∀ x, x ∈ X ↔ x ∈ A ∧ P x := by sorry
/-- `XBOOLE_0:def 1`: predicate `X is empty` (`¬ ∃ x, x ∈ X`). -/
def isEmpty (X : TarskiSet.{u}) : Prop := ¬ ∃ x, x ∈ X
/-- `XBOOLE_0`: there exists a set with no elements. -/
theorem empty_exists : ∃ Y : TarskiSet.{u}, isEmpty Y := by sorry
/-- `XBOOLE_0:def 2`: the empty set `∅`. -/
noncomputable def emptySet : TarskiSet.{u} := Classical.choose empty_exists
/-- Lean `EmptyCollection` instance exposing `∅` as `XBOOLE_0.emptySet`. -/
noncomputable instance : EmptyCollection TarskiSet.{u} where emptyCollection := emptySet
/-- `XBOOLE_0:def 3`: binary union `X ∪ Y = ⋃ {X, Y}`. -/
def unionSet (X Y : TarskiSet.{u}) : TarskiSet.{u} := union (upair X Y)
/-- Lean `Union` instance exposing `X ∪ Y` as `XBOOLE_0.unionSet X Y`. -/
noncomputable instance : Union TarskiSet.{u} where union := unionSet
/-- `XBOOLE_0:def 4`: binary intersection `X ∩ Y = {x ∈ X | x ∈ Y}`. -/
noncomputable def interSet (X Y : TarskiSet.{u}) : TarskiSet.{u} := Classical.choose (sch_separation X (fun x => x ∈ Y))
/-- Lean `Inter` instance exposing `X ∩ Y` as `XBOOLE_0.interSet X Y`. -/
noncomputable instance : Inter TarskiSet.{u} where inter := interSet
/-- `XBOOLE_0:def 4`: an element belongs to the intersection of `X` and `Y` if and only if it belongs to both `X` and `Y`. -/
theorem def4 (X Y x : TarskiSet.{u}) : x ∈ X ∩ Y ↔ x ∈ X ∧ x ∈ Y := by sorry
/-- `XBOOLE_0:def 5`: set difference `X \ Y = {x ∈ X | x ∉ Y}`. -/
noncomputable def sdiffSet (X Y : TarskiSet.{u}) : TarskiSet.{u} := Classical.choose (sch_separation X (fun x => x ∉ Y))
/-- Lean `SDiff` instance exposing `X \ Y` as `XBOOLE_0.sdiffSet X Y`. -/
noncomputable instance : SDiff TarskiSet.{u} where sdiff := sdiffSet
/-- `XBOOLE_0:def 7`: disjointness predicate `X ∩ Y = ∅`. -/
def misses (X Y : TarskiSet.{u}) : Prop := X ∩ Y = (∅ : TarskiSet.{u})
/-- Antonym `meets`. -/
def meets (X Y : TarskiSet.{u}) : Prop := ¬ misses X Y
end XBOOLE_0
namespace XTUPLE_0
open TarskiSet TARSKI
/-- `XTUPLE_0`: predicate that `x` is a Kuratowski ordered pair. -/
def isPair (x : TarskiSet.{u}) : Prop := ∃ x1 x2, x = pair x1 x2
/-- `XTUPLE_0:def 1`: first coordinate `y₁` of an ordered pair `[y₁, y₂]`, or the fixed set `XBOOLE_0.theSet` if `x` is not an ordered pair. -/
noncomputable def fst (x : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable (isPair x)
  if h : isPair x then Classical.choose h else XBOOLE_0.theSet
/-- `XTUPLE_0:def 4`: first projection `{x | ∃ y, ⟨x, y⟩ ∈ X}` of a set of pairs. -/
noncomputable def proj1 (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose <|
    XBOOLE_0.sch_separation (union (union X)) (fun x => ∃ y, pair x y ∈ X)
/-- `XTUPLE_0:def 5`: second projection `{y | ∃ x, ⟨x, y⟩ ∈ X}` of a set of pairs. -/
noncomputable def proj2 (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose <|
    XBOOLE_0.sch_separation (union (union X)) (fun x => ∃ y, pair y x ∈ X)
end XTUPLE_0
namespace ZFMISC_1
open TarskiSet TARSKI
/-- Pre-set power set: forms all subfamilies of a pre-set. -/
def boolPre : PreSet.{u} → PreSet.{u} := fun x =>
  .mk (x.idx → Prop) fun P =>
    .mk { a : x.idx // P a } fun p => x.fam p.1
/-- `ZFMISC_1`: the power sets of extensionally equivalent pre-sets are extensionally equivalent. -/
theorem boolPre_equiv {p q : PreSet.{u}} (h : PreSet.Equiv p q) :
    PreSet.Equiv (boolPre p) (boolPre q) := by sorry
/-- `ZFMISC_1:def 1`: power set `𝒫(X)` of all subsets of `X`. -/
def bool (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Quotient.liftOn X (fun p => mk (boolPre p)) fun _ _ h =>
    sound (boolPre_equiv h)
/-- `ZFMISC_1:def 2`: Cartesian product `X₁ × X₂` of Kuratowski pairs. -/
noncomputable def product (X1 X2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose <|
    XBOOLE_0.sch_separation (bool (bool (X1 ∪ X2)))
      (fun z => ∃ x y, x ∈ X1 ∧ y ∈ X2 ∧ z = TARSKI.pair x y)
end ZFMISC_1
namespace SUBSET_1
open TarskiSet TARSKI
/-- Mizar `Element of X`: membership if `X` is nonempty, otherwise
the empty set. Not a Lean subtype (the empty case would be uninhabited). -/
def isElement (x X : TarskiSet.{u}) : Prop :=
  XBOOLE_0.isEmpty X ∧ XBOOLE_0.isEmpty x ∨
    ¬ XBOOLE_0.isEmpty X ∧ x ∈ X
end SUBSET_1
namespace RELAT_1
open TarskiSet TARSKI
/-- `RELAT_1:def 1`: predicate that every element of `IT` is an ordered pair. -/
def isRelation (IT : TarskiSet.{u}) : Prop := ∀ x, x ∈ IT → ∃ y z, x = TARSKI.pair y z
/-- `RELAT_1:sch RelExistence`: for any sets `A` and `B` and condition `P`, there is a relation consisting exactly of the ordered pairs whose first component is in `A`, whose second component is in `B`, and which satisfy `P`. -/
theorem sch_RelExistence (A B : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ R, isRelation R ∧
      ∀ x y, TARSKI.pair x y ∈ R ↔ x ∈ A ∧ y ∈ B ∧ P x y := by sorry
/-- `RELAT_1` (synonym for `XTUPLE_0:def 4`): domain `{x | ∃ y, ⟨x, y⟩ ∈ R}` of a relation `R`. -/
noncomputable def dom (R : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.proj1 R
/-- `RELAT_1` (synonym for `XTUPLE_0:def 5`): range `{y | ∃ x, ⟨x, y⟩ ∈ R}` of a relation `R`. -/
noncomputable def rng (R : TarskiSet.{u}) : TarskiSet.{u} := XTUPLE_0.proj2 R
/-- `RELAT_1`: an element `x` is in the domain of `R` if and only if some ordered pair starting with `x` belongs to `R`. -/
theorem dom_iff (R x : TarskiSet.{u}) :
    x ∈ dom R ↔ ∃ y, TARSKI.pair x y ∈ R := by sorry
/-- `RELAT_1:def 11`: domain restriction `R |_ X = {⟨x, y⟩ ∈ R | x ∈ X}`. -/
noncomputable def restrict (R X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (sch_RelExistence (dom R) (rng R)
      (fun x y => x ∈ X ∧ TARSKI.pair x y ∈ R))
/-- `RELAT_1:def 13`: direct image `R .: X = {y | ∃ x ∈ X, ⟨x, y⟩ ∈ R}`. -/
noncomputable def image (R X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (XBOOLE_0.sch_separation (rng R)
      (fun y => ∃ x, TARSKI.pair x y ∈ R ∧ x ∈ X))
/-- `RELAT_1:def 14`: inverse image `R⁻¹(Y) = {x | ∃ y ∈ Y, ⟨x, y⟩ ∈ R}`. -/
noncomputable def invimage (R Y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (XBOOLE_0.sch_separation (dom R)
      (fun x => ∃ y, TARSKI.pair x y ∈ R ∧ y ∈ Y))
end RELAT_1
namespace RELAT_2
open TarskiSet TARSKI
/-- `RELAT_2:def 1`: reflexivity of relation `R` on `X`. -/
def isReflexiveIn (R X : TarskiSet.{u}) : Prop := ∀ x, x ∈ X → TARSKI.pair x x ∈ R
/-- `RELAT_2:def 4`: antisymmetry of relation `R` on `X`. -/
def isAntisymmetricIn (R X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ X → y ∈ X → TARSKI.pair x y ∈ R → TARSKI.pair y x ∈ R → x = y
/-- `RELAT_2:def 8`: transitivity of relation `R` on `X`. -/
def isTransitiveIn (R X : TarskiSet.{u}) : Prop :=
  ∀ x y z, x ∈ X → y ∈ X → z ∈ X →
    TARSKI.pair x y ∈ R → TARSKI.pair y z ∈ R → TARSKI.pair x z ∈ R
end RELAT_2
namespace RELSET_1
open TarskiSet TARSKI
/-- Mizar mode `Relation of X,Y` is `Subset of [:X,Y:]`. -/
def isRelationOf (R X Y : TarskiSet.{u}) : Prop := R ⊆ ZFMISC_1.product X Y
end RELSET_1
namespace SETFAM_1
open TarskiSet TARSKI
/-- `SETFAM_1:def 1`: intersection `⋂ X` of a non-empty family of sets (or `∅` if `X = ∅`). -/
noncomputable def meet (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (XBOOLE_0.sch_separation (union X) (fun x => ∀ Y, Y ∈ X → x ∈ Y))
/-- `SETFAM_1`: predicate that `F` is a family of subsets of `D` (`F ⊆ 𝒫(D)`). -/
def isSubsetFamily (F D : TarskiSet.{u}) : Prop := F ⊆ ZFMISC_1.bool D
/-- `SETFAM_1:def 9`: intersection `⋂ B` of a non-empty family `B`, and `M` when `B = ∅`. -/
noncomputable def Intersect (M B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose <|
    show ∃ Z, (B ≠ (∅ : TarskiSet.{u}) → Z = meet B) ∧
        (B = (∅ : TarskiSet.{u}) → Z = M) from by
      by_cases h : B = (∅ : TarskiSet.{u})
      · exact ⟨M, fun hne => (hne h).elim, fun _ => rfl⟩
      · exact ⟨meet B, fun _ => rfl, fun he => (h he).elim⟩
/-- `SETFAM_1:def 11`: predicate that family `F` covers `X` (`X ⊆ ⋃ F`). -/
def isCover (F X : TarskiSet.{u}) : Prop := X ⊆ union F
end SETFAM_1
namespace FUNCT_1
open TarskiSet TARSKI RELAT_1
/-- `FUNCT_1:def 1`: single-valuedness of a set of ordered pairs. -/
def isFunctionLike (IT : TarskiSet.{u}) : Prop := ∀ x y1 y2, TARSKI.pair x y1 ∈ IT → TARSKI.pair x y2 ∈ IT → y1 = y2
/-- `FUNCT_1`: predicate that `IT` is a single-valued relation (a function). -/
def isFunction (IT : TarskiSet.{u}) : Prop := isRelation IT ∧ isFunctionLike IT
/-- `FUNCT_1:def 2`: function application `f(x)` (the unique `y` with `⟨x, y⟩ ∈ f`, or `∅`). -/
noncomputable def apply (f x : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable (x ∈ dom f)
  if h : x ∈ dom f then Classical.choose ((dom_iff f x).mp h) else ∅
/-- `FUNCT_1:sch Lambda`: for any set `A` and rule `F` assigning a set to each set, there is a function with domain `A` that sends each element `x` of `A` to `F x`. -/
theorem sch_Lambda (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f, isFunction f ∧ dom f = A ∧ ∀ x, x ∈ A → apply f x = F x := by sorry
end FUNCT_1
namespace ORDINAL1
open TarskiSet TARSKI
/-- `ORDINAL1:def 1` — `succ X = X ∪ {X}`. -/
noncomputable def succ (X : TarskiSet.{u}) : TarskiSet.{u} := X ∪ TARSKI.singleton X
/-- `ORDINAL1:def 2` -/
def isEpsilonTransitive (X : TarskiSet.{u}) : Prop := ∀ x, x ∈ X → x ⊆ X
/-- `ORDINAL1:def 3` -/
def isEpsilonConnected (X : TarskiSet.{u}) : Prop := ∀ x y, x ∈ X → y ∈ X → x ∈ y ∨ x = y ∨ y ∈ x
/-- `ORDINAL1:def 4` -/
def isOrdinal (IT : TarskiSet.{u}) : Prop := isEpsilonTransitive IT ∧ isEpsilonConnected IT
/-- `ORDINAL1:sch OrdinalMin`: if some ordinal satisfies a property `P`, there is a least such ordinal, contained in every ordinal satisfying `P`. -/
theorem sch_OrdinalMin (P : TarskiSet.{u} → Prop)
    (hex : ∃ A, isOrdinal A ∧ P A) :
    ∃ A, isOrdinal A ∧ P A ∧ ∀ B, isOrdinal B → P B → A ⊆ B := by sorry
/-- `ORDINAL1:def 6` -/
def isLimitOrdinal (A : TarskiSet.{u}) : Prop := A = TARSKI.union A
/-- `ORDINAL1`: there exists a limit ordinal that contains the empty set. -/
theorem omega_hex :
    ∃ A, isOrdinal A ∧
      ((∅ : TarskiSet.{u}) ∈ A ∧ isLimitOrdinal A) := by sorry
/-- `ORDINAL1:def 11` -/
noncomputable def omega : TarskiSet.{u} :=
  Classical.choose (sch_OrdinalMin
    (fun A => (∅ : TarskiSet.{u}) ∈ A ∧ isLimitOrdinal A) omega_hex)
/-- `ORDINAL1:def 12` -/
def isNatural (A : TarskiSet.{u}) : Prop := A ∈ omega
end ORDINAL1
namespace PARTFUN1
open TarskiSet TARSKI
/-- Mizar mode `PartFunc of X,Y`. -/
def isPartFunc (f X Y : TarskiSet.{u}) : Prop := FUNCT_1.isFunction f ∧ RELSET_1.isRelationOf f X Y
end PARTFUN1
namespace FUNCT_2
open TarskiSet TARSKI
/-- `FUNCT_2:def 1` — `R is quasi_total` (as Relation of `X`,`Y`). -/
def isQuasiTotal (R X Y : TarskiSet.{u}) : Prop :=
  (Y ≠ (∅ : TarskiSet.{u}) → RELAT_1.dom R = X) ∧
  (Y = (∅ : TarskiSet.{u}) → R = (∅ : TarskiSet.{u}))
/-- Mode `Function of X,Y`: quasi-total PartFunc of `X`,`Y`. -/
def isFunctionOf (f X Y : TarskiSet.{u}) : Prop := PARTFUN1.isPartFunc f X Y ∧ isQuasiTotal f X Y
/-- `FUNCT_2:def 2` — set of functions from `X` into `Y`. -/
noncomputable def Funcs (X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X Y))
      (fun z => FUNCT_1.isFunction z ∧ RELAT_1.dom z = X ∧
        RELAT_1.rng z ⊆ Y))
end FUNCT_2
namespace WELLORD1
open TarskiSet TARSKI
/-- `WELLORD1:def 6` — `R |_2 Y = R ∩ [:Y,Y:]`. -/
noncomputable def restrict2 (R Y : TarskiSet.{u}) : TarskiSet.{u} := R ∩ ZFMISC_1.product Y Y
end WELLORD1
namespace FUNCOP_1
open TarskiSet TARSKI
/-- `FUNCOP_1:def 2` — `A --> z`. -/
noncomputable def mapsTo (A z : TarskiSet.{u}) : TarskiSet.{u} := ZFMISC_1.product A (TARSKI.singleton z)
end FUNCOP_1
namespace FINSET_1
open TarskiSet TARSKI XBOOLE_0
/-- `FINSET_1:def 1`: Mizar's finite attribute. -/
def isFinite (A : TarskiSet.{u}) : Prop :=
  ∃ p, FUNCT_1.isFunction p ∧ RELAT_1.rng p = A ∧
    ORDINAL1.isNatural (RELAT_1.dom p)
end FINSET_1
namespace CARD_1
open TarskiSet TARSKI XBOOLE_0
/-- `CARD_1:def 1` — a cardinal is an initial ordinal. -/
def isCardinal (IT : TarskiSet.{u}) : Prop :=
  ∃ B, ORDINAL1.isOrdinal B ∧ IT = B ∧
    ∀ A, ORDINAL1.isOrdinal A → TARSKI.are_equipotent A B → B ⊆ A
/-- `CARD_1:def 2`: for every set `X`, there is a cardinal with a one-to-one correspondence between its elements and those of `X`. -/
theorem card_exists (X : TarskiSet.{u}) :
    ∃ M, isCardinal M ∧ TARSKI.are_equipotent X M := by sorry
/-- `CARD_1:def 2` — cardinality of a set `X`. -/
noncomputable def card (X : TarskiSet.{u}) : TarskiSet.{u} := Classical.choose (card_exists X)
end CARD_1
namespace AXIOMS
attribute [local instance] Classical.propDecidable
open TarskiSet TARSKI
/-- Separation helper `{ x ∈ A | P x }` via `XBOOLE_0.sch_separation`. -/
noncomputable def sep (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)
/-- `AXIOMS`: an element belongs to the separated subset chosen from `A` and `P` if and only if it belongs to `A` and satisfies `P`. -/
theorem sep_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep A P ↔ x ∈ A ∧ P x := by sorry
end AXIOMS
namespace CLASSES1
attribute [local instance] Classical.propDecidable
open TarskiSet TARSKI
/-- `CLASSES1`: for any set `X` and property `P`, the set of elements of `X` satisfying `P` exists; this constructs the separated subsets used to define classes. -/
theorem sep_exists (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ Y : TarskiSet.{u}, ∀ x, x ∈ Y ↔ x ∈ X ∧ P x := by sorry
/-- `CLASSES1`: subset comprehension `{x ∈ X | P x}` chosen by `Classical.choose`. -/
noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    TarskiSet.{u} :=
  Classical.choose (sep_exists X P)
/-- `CLASSES1:def 1` (`Def1`): `B` is subset-closed. -/
def isSubsetClosed (B : TarskiSet.{u}) : Prop := ∀ X Y, X ∈ B → Y ⊆ X → Y ∈ B
/-- `CLASSES1:def 2` (`Def2`): `B` is a Tarski class. -/
def isTarski (B : TarskiSet.{u}) : Prop :=
  isSubsetClosed B ∧
    (∀ X, X ∈ B → ZFMISC_1.bool X ∈ B) ∧
    (∀ X, X ⊆ B → TARSKI.are_equipotent X B ∨ X ∈ B)
/-- `CLASSES1:def 3` (`Def3`): `B` is a Tarski class of `A`. -/
def isTarskiClassOf (B A : TarskiSet.{u}) : Prop := A ∈ B ∧ isTarski B
/-- Existence of a Tarski class containing `A` (Tarski's Axiom of Universes
for `A`). Passed explicitly to `TarskiClass` theorems so the module stays
free of extra Lean axioms. -/
def hasTarskiClass (A : TarskiSet.{u}) : Prop := ∃ B : TarskiSet.{u}, isTarskiClassOf B A
/-- `CLASSES1:def 4` (`Def4`): the least Tarski class containing `A` (when `hasTarskiClass A` holds; `∅` otherwise). -/
noncomputable def TarskiClass (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : hasTarskiClass A then
    let B0 := Classical.choose h
    SETFAM_1.meet (sep (ZFMISC_1.bool B0) (fun D => isTarskiClassOf D A))
  else
    (∅ : TarskiSet.{u})
/-- `CLASSES1`: for every set `X`, there is a sequence indexed by the natural numbers that starts at `X` and whose next term is the union of the previous term. -/
theorem tcSeq_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u},
      FUNCT_1.isFunction f ∧ RELAT_1.dom f = ORDINAL1.omega ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = X ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply f (ORDINAL1.succ k) = TARSKI.union (FUNCT_1.apply f k) := by sorry
/-- `CLASSES1:def 7` (`Def7`): transitive closure `the_transitive-closure_of X`. -/
noncomputable def theTransitiveClosureOf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (Classical.choose (tcSeq_exists X)))
end CLASSES1
namespace CARD_3
attribute [local instance] Classical.propDecidable
open TarskiSet TARSKI
/-- `CARD_3:def 4`: `Union f = union rng f`. -/
noncomputable def Union (f : TarskiSet.{u}) : TarskiSet.{u} := TARSKI.union (RELAT_1.rng f)
/-- `CARD_3:def 5` (`Def5`): Cartesian product `product f`. -/
noncomputable def product (f : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (FUNCT_2.Funcs (RELAT_1.dom f) (Union f)) (fun x =>
    ∃ g, FUNCT_1.isFunction g ∧ x = g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ y, y ∈ RELAT_1.dom f → FUNCT_1.apply g y ∈ FUNCT_1.apply f y)
/-- `CARD_3:def 14` (`Def14`): `X is countable`. -/
def isCountable (X : TarskiSet.{u}) : Prop := CARD_1.card X ⊆ ORDINAL1.omega
end CARD_3
namespace STRUCT_0
/-- Mizar `struct 1-sorted (# carrier -> set #)`. -/
structure OneSorted where
  carrier : TarskiSet.{u}
/-- `STRUCT_0:def 1` — `S is empty` iff `the carrier of S is empty`. -/
def isEmpty (S : OneSorted.{u}) : Prop := S.carrier = (∅ : TarskiSet.{u})
/-- `Element of S` — `Element of the carrier of S`. -/
def isElement (x : TarskiSet.{u}) (S : OneSorted.{u}) : Prop := SUBSET_1.isElement x S.carrier
/-- `STRUCT_0:def 3` — `[#]T` (the whole carrier as a subset of `T`). -/
def wholeSubset (T : OneSorted.{u}) : TarskiSet.{u} := T.carrier
end STRUCT_0
namespace ORDERS_2
/-- Mizar `struct (1-sorted) RelStr (# carrier -> set, InternalRel -> Relation of the carrier #)`. -/
structure RelStr extends STRUCT_0.OneSorted.{u} where
  InternalRel : TarskiSet.{u}
  internalRel_rel : RELSET_1.isRelationOf InternalRel carrier carrier
/-- `ORDERS_2:def 2` — `A is reflexive`. -/
def isReflexive (A : RelStr.{u}) : Prop := RELAT_2.isReflexiveIn A.InternalRel A.carrier
/-- `ORDERS_2:def 3` — `A is transitive`. -/
def isTransitive (A : RelStr.{u}) : Prop := RELAT_2.isTransitiveIn A.InternalRel A.carrier
/-- `ORDERS_2:def 4` — `A is antisymmetric`. -/
def isAntisymmetric (A : RelStr.{u}) : Prop := RELAT_2.isAntisymmetricIn A.InternalRel A.carrier
/-- Mode `Poset` — `reflexive transitive antisymmetric RelStr`. -/
def isPoset (A : RelStr.{u}) : Prop := isReflexive A ∧ isTransitive A ∧ isAntisymmetric A
/-- `ORDERS_2:def 5` — `a1 <= a2` iff `[a1, a2] ∈ the InternalRel of A`. -/
def le (A : RelStr.{u}) (a1 a2 : TarskiSet.{u}) : Prop := TARSKI.pair a1 a2 ∈ A.InternalRel
end ORDERS_2
namespace LATTICE3
open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 SETFAM_1 RELAT_1 RELAT_2 RELSET_1
open FUNCT_1 FUNCT_2 AXIOMS STRUCT_0 ORDERS_2
/-- Mizar `LATTICE3:def 8`: `a is_<=_than X`. -/
def isLEThan (A : ORDERS_2.RelStr.{u}) (a X : TarskiSet.{u}) : Prop := ∀ b, b ∈ A.carrier → b ∈ X → ORDERS_2.le A a b
/-- Mizar `LATTICE3:def 9`: `X is_<=_than a`. -/
def isSetLEThan (A : ORDERS_2.RelStr.{u}) (X a : TarskiSet.{u}) : Prop := ∀ b, b ∈ A.carrier → b ∈ X → ORDERS_2.le A b a
/-- Mizar `LATTICE3:def 10`: `IT is with_suprema`. -/
def withSuprema (A : ORDERS_2.RelStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty A.toOneSorted ∧
  ∀ x y, x ∈ A.carrier → y ∈ A.carrier →
    ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A x z ∧ ORDERS_2.le A y z ∧
      ∀ z', z' ∈ A.carrier → ORDERS_2.le A x z' → ORDERS_2.le A y z' → ORDERS_2.le A z z'
/-- Mizar `LATTICE3:def 11`: `IT is with_infima`. -/
def withInfima (A : ORDERS_2.RelStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty A.toOneSorted ∧
  ∀ x y, x ∈ A.carrier → y ∈ A.carrier →
    ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A z x ∧ ORDERS_2.le A z y ∧
      ∀ z', z' ∈ A.carrier → ORDERS_2.le A z' x → ORDERS_2.le A z' y → ORDERS_2.le A z' z
/-- Mizar `LATTICE3:def 12`: `IT is complete` Poset. -/
def isCompletePoset (A : ORDERS_2.RelStr.{u}) : Prop :=
  ∀ X, ∃ a, a ∈ A.carrier ∧ isSetLEThan A X a ∧
    ∀ b, b ∈ A.carrier → isSetLEThan A X b → ORDERS_2.le A a b
/-- Mizar `LATTICE3:def 13`: join `a "/" b` in a poset with suprema. -/
noncomputable def posetJoin (A : ORDERS_2.RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A a z ∧ ORDERS_2.le A b z ∧
      ∀ c, c ∈ A.carrier → ORDERS_2.le A a c → ORDERS_2.le A b c → ORDERS_2.le A z c
    then Classical.choose h else (∅ : TarskiSet.{u})
/-- Mizar `LATTICE3:def 14`: meet `a "/" b` in a poset with infima. -/
noncomputable def posetMeet (A : ORDERS_2.RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A z a ∧ ORDERS_2.le A z b ∧
      ∀ c, c ∈ A.carrier → ORDERS_2.le A c a → ORDERS_2.le A c b → ORDERS_2.le A c z
    then Classical.choose h else (∅ : TarskiSet.{u})
end LATTICE3
namespace ORDERS_3
/-- Encoding of a relation structure as a set. -/
noncomputable def encodeRelStr (P : ORDERS_2.RelStr.{u}) : TarskiSet.{u} := TARSKI.pair P.carrier P.InternalRel
end ORDERS_3
namespace PRALG_1
attribute [local instance] Classical.propDecidable
open TarskiSet
open XBOOLE_0
/-- Mizar `PRALG_1:def 13`: `Carrier A`, the many-sorted set of carriers of a `1-sorted-yielding` family `A`. -/
noncomputable def Carrier (J A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda J (fun j => XTUPLE_0.fst (FUNCT_1.apply A j)))
end PRALG_1
namespace PRE_TOPC
/-- Mizar `struct (1-sorted) TopStruct (# carrier -> set, topology -> Subset-Family of the carrier #)`. -/
structure TopStruct extends STRUCT_0.OneSorted.{u} where
  topology : TarskiSet.{u}
  topology_family : topology ⊆ ZFMISC_1.bool carrier
/-- `PRE_TOPC:def 1` — `IT is TopSpace-like`. -/
def isTopSpace (T : TopStruct.{u}) : Prop :=
  T.carrier ∈ T.topology ∧
  (∀ a, a ⊆ ZFMISC_1.bool T.carrier → a ⊆ T.topology → TARSKI.union a ∈ T.topology) ∧
  (∀ a b, a ⊆ T.carrier → b ⊆ T.carrier → a ∈ T.topology → b ∈ T.topology → a ∩ b ∈ T.topology)
/-- Mode `Point of S` — `Element of S`. -/
def isPoint (x : TarskiSet.{u}) (S : STRUCT_0.OneSorted.{u}) : Prop := STRUCT_0.isElement x S
/-- Complement of a subset `P` of `T`: `P` = [#]T \ P`. -/
noncomputable def compl (T : STRUCT_0.OneSorted.{u}) (P : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (STRUCT_0.wholeSubset T) P
/-- `PRE_TOPC:def 2` — `P is open` iff `P ∈ the topology of T`. -/
def isOpen (T : TopStruct.{u}) (P : TarskiSet.{u}) : Prop := P ∈ T.topology
/-- `PRE_TOPC:def 3` — `P is closed` iff `[#]T \ P is open`. -/
def isClosed (T : TopStruct.{u}) (P : TarskiSet.{u}) : Prop := isOpen T (compl T.toOneSorted P)
/-- `PRE_TOPC:def 4` — `S is SubSpace of T`. -/
def isSubSpace (S T : TopStruct.{u}) : Prop :=
  S.carrier ⊆ T.carrier ∧
  ∀ P, P ⊆ S.carrier → (P ∈ S.topology ↔ ∃ Q, Q ⊆ T.carrier ∧ Q ∈ T.topology ∧ P = Q ∩ S.carrier)
/-- `PRE_TOPC:def 6` — `f is continuous` iff the preimage of every closed subset is closed. -/
def isContinuous (S T : TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ P1, P1 ⊆ T.carrier → isClosed T P1 → isClosed S (RELAT_1.invimage f P1)
/-- `PRE_TOPC:def 7` — closure `Cl A` of a subset `A` of `GX`. -/
noncomputable def Cl (GX : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep GX.carrier (fun p =>
    ∀ G, G ⊆ GX.carrier → isOpen GX G → p ∈ G → ¬ XBOOLE_0.misses A G)
/-- `PRE_TOPC:def 8` — `T is T_0`. -/
def isT0 (T : TopStruct.{u}) : Prop :=
  ∀ x y, isPoint x T.toOneSorted → isPoint y T.toOneSorted →
    (∀ G, G ⊆ T.carrier → isOpen T G → (x ∈ G ↔ y ∈ G)) → x = y
/-- `PRE_TOPC:def 10` — `T is T_2` (Hausdorff). -/
def isT2 (T : TopStruct.{u}) : Prop :=
  ∀ p q, isPoint p T.toOneSorted → isPoint q T.toOneSorted → p ≠ q →
    ∃ G1 G2, G1 ⊆ T.carrier ∧ G2 ⊆ T.carrier ∧ isOpen T G1 ∧ isOpen T G2 ∧
      p ∈ G1 ∧ q ∈ G2 ∧ XBOOLE_0.misses G1 G2
end PRE_TOPC
namespace TOPS_1
open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 STRUCT_0 PRE_TOPC
/-- Mizar `TOPS_1:def 1`: `Int R = (Cl R`)``. -/
noncomputable def Int (GX : TopStruct.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  PRE_TOPC.compl GX.toOneSorted (PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted R))
/-- Mizar `TOPS_1:def 3`: `R is dense` iff `Cl R = [#] GX`. -/
def isDense (GX : TopStruct.{u}) (R : TarskiSet.{u}) : Prop := PRE_TOPC.Cl GX R = GX.carrier
end TOPS_1
namespace TOPS_2
open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 SETFAM_1 RELAT_1 FUNCT_1 FUNCT_2
open FINSET_1 STRUCT_0 PRE_TOPC TOPS_1
/-- Mizar `TOPS_2:def 1`: `F is open` (every member is open in `T`). -/
def isOpenFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop := ∀ P, P ∈ F → PRE_TOPC.isOpen T P
end TOPS_2
namespace CANTOR_1
open XBOOLE_0
/-- Mizar `CANTOR_1:def 1`: Union closure `UniCl(A)` of a subset-family `A` of `X`. -/
noncomputable def UniCl (X A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X) (fun x => ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ x = TARSKI.union Y)
/-- Mizar `CANTOR_1:def 2`: `F is quasi_basis` for `X` iff `the topology of X ⊆ UniCl F`. -/
def isQuasiBasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop := X.topology ⊆ UniCl X.carrier F
/-- Mizar `CANTOR_1` mode `Basis of X`: an open quasi-basis subset-family of `X`. -/
def isBasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool X.carrier ∧ TOPS_2.isOpenFamily X F ∧ isQuasiBasis X F
/-- Mizar `CANTOR_1:def 3`: Finite-intersection closure `FinMeetCl(A)` of a subset-family `A` of `X`. -/
noncomputable def FinMeetCl (X A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X) (fun x =>
    ∃ Y, Y ⊆ ZFMISC_1.bool X ∧ Y ⊆ A ∧ FINSET_1.isFinite Y ∧ x = SETFAM_1.Intersect X Y)
/-- Mizar `CANTOR_1:def 4`: `F is quasi_prebasis` for `X` iff some `Basis` `G` of `X` satisfies `G ⊆ FinMeetCl F`. -/
def isQuasiPrebasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∃ G, isBasis X G ∧ G ⊆ FinMeetCl X.carrier F
/-- Mizar `CANTOR_1` mode `prebasis of X`: an open quasi-prebasis subset-family of `X`. -/
def isPrebasis (X : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool X.carrier ∧ TOPS_2.isOpenFamily X F ∧ isQuasiPrebasis X F
end CANTOR_1
namespace COMPTS_1
/-- Mizar COMPTS_1:def 1: T is compact. -/
def isCompact (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
    SETFAM_1.isCover F T.carrier → TOPS_2.isOpenFamily T F →
    ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ⊆ F ∧
      SETFAM_1.isCover G T.carrier ∧ FINSET_1.isFinite G
/-- Mizar COMPTS_1:def 4: P is compact (compact subset of T). -/
def isCompactSubset (T : PRE_TOPC.TopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  ∀ F, SETFAM_1.isSubsetFamily F T.carrier →
    SETFAM_1.isCover F P → TOPS_2.isOpenFamily T F →
    ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ⊆ F ∧
      SETFAM_1.isCover G P ∧ FINSET_1.isFinite G
end COMPTS_1
namespace TOPS_3
open TarskiSet PRE_TOPC TOPS_1
/-- Mizar `TOPS_3:def 4`: `A is everywhere_dense` iff `Cl (Int A) = X.carrier`. -/
def isEverywhereDense (X : TopStruct.{u}) (A : TarskiSet.{u}) : Prop := PRE_TOPC.Cl X (TOPS_1.Int X A) = X.carrier
end TOPS_3
namespace T_0TOPSP
open XBOOLE_0
/-- Mizar `T_0TOPSP` mode `T_0-TopSpace`: a non-empty `T_0` topological space. -/
def isT0TopSpace (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T ∧ PRE_TOPC.isT0 T
end T_0TOPSP
namespace YELLOW_0
attribute [local instance] Classical.propDecidable
open TarskiSet ORDERS_2 LATTICE3
open XBOOLE_0
/-- Mizar `YELLOW_0:def 4`: `L is lower-bounded`. -/
def isLowerBounded (L : RelStr.{u}) : Prop := ∃ x, x ∈ L.carrier ∧ LATTICE3.isLEThan L x L.carrier
/-- Mizar `YELLOW_0:def 5`: `L is upper-bounded`. -/
def isUpperBounded (L : RelStr.{u}) : Prop := ∃ x, x ∈ L.carrier ∧ LATTICE3.isSetLEThan L L.carrier x
/-- Mizar `YELLOW_0:def 6`: `L is bounded`. -/
def isBounded (L : RelStr.{u}) : Prop := isLowerBounded L ∧ isUpperBounded L
/-- Mizar `YELLOW_0:def 7`: `ex_sup_of X, L`. -/
def exSupOf (X : TarskiSet.{u}) (L : RelStr.{u}) : Prop :=
  ∃ a, a ∈ L.carrier ∧ LATTICE3.isSetLEThan L X a ∧
    (∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isSetLEThan L X c →
      (∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L c b) → c = a
/-- Mizar `YELLOW_0:def 8`: `ex_inf_of X, L`. -/
def exInfOf (X : TarskiSet.{u}) (L : RelStr.{u}) : Prop :=
  ∃ a, a ∈ L.carrier ∧ LATTICE3.isLEThan L a X ∧
    (∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isLEThan L c X →
      (∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b c) → c = a
/-- Mizar `YELLOW_0:def 9`: `"/"(X, L)` (supremum of `X` in `L`). -/
noncomputable def sup (X : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  if h : exSupOf X L then Classical.choose h else (∅ : TarskiSet.{u})
/-- Mizar `YELLOW_0:def 10`: `"/"(X, L)` (infimum of `X` in `L`). -/
noncomputable def inf (X : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  if h : exInfOf X L then Classical.choose h else (∅ : TarskiSet.{u})
/-- Mizar `YELLOW_0:def 11`: `Bottom L = sup ∅ L`. -/
noncomputable def Bottom (L : RelStr.{u}) : TarskiSet.{u} := sup (∅ : TarskiSet.{u}) L
/-- Mizar `YELLOW_0:def 12`: `Top L = inf ∅ L`. -/
noncomputable def Top (L : RelStr.{u}) : TarskiSet.{u} := inf (∅ : TarskiSet.{u}) L
/-- Mizar `YELLOW_0:def 15`: `subrelstr X` for `X ⊆ L.carrier`. -/
noncomputable def subrelstr (L : RelStr.{u}) (X : TarskiSet.{u}) : RelStr.{u} where
  carrier := X
  InternalRel := WELLORD1.restrict2 L.InternalRel X
  internalRel_rel := fun p hp => by
    unfold WELLORD1.restrict2 at hp
    exact ((XBOOLE_0.def4 _ _ p).mp hp).2
/-- Mizar `YELLOW_0:def 16`: `S is meet-inheriting`. -/
def isMeetInheriting (L S : RelStr.{u}) : Prop :=
  ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
    exInfOf (TARSKI.upair x y) L → inf (TARSKI.upair x y) L ∈ S.carrier
end YELLOW_0
namespace YELLOW_1
/-- Pointwise order predicate on `CARD_3.product (PRALG_1.Carrier I J)`. -/
def productLePred (I J : TarskiSet.{u}) (p : TarskiSet.{u}) : Prop :=
  ∃ f g, p = TARSKI.pair f g ∧ FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧
    ∀ i, i ∈ I → ∃ R : ORDERS_2.RelStr.{u},
      FUNCT_1.apply J i = ORDERS_3.encodeRelStr R ∧
      FUNCT_1.apply f i ∈ R.carrier ∧ FUNCT_1.apply g i ∈ R.carrier ∧
      ORDERS_2.le R (FUNCT_1.apply f i) (FUNCT_1.apply g i)
/-- Mizar `YELLOW_1:def 4`: `product J`, the product of a family of relational structures. -/
noncomputable def product (I J : TarskiSet.{u}) : ORDERS_2.RelStr.{u} where
  carrier := CARD_3.product (PRALG_1.Carrier I J)
  InternalRel :=
    AXIOMS.sep
      (ZFMISC_1.product (CARD_3.product (PRALG_1.Carrier I J))
        (CARD_3.product (PRALG_1.Carrier I J)))
      (productLePred I J)
  internalRel_rel := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
/-- Mizar `YELLOW_1:def 5`: `T |^ I`, the power relational structure `product (I --> T)`. -/
noncomputable def powerRelStr (I : TarskiSet.{u}) (T : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T))
end YELLOW_1
namespace WAYBEL_0
open ORDERS_2
/-- Mizar `WAYBEL_0:def 1`: `X is directed`. -/
def isDirected (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
    ∃ z, z ∈ L.carrier ∧ z ∈ X ∧ ORDERS_2.le L x z ∧ ORDERS_2.le L y z
/-- Mizar `WAYBEL_0:struct NetStr over L`. -/
structure NetStr (L : STRUCT_0.OneSorted.{u}) extends RelStr.{u} where
  mapping : TarskiSet.{u}
  mapping_fn : FUNCT_2.isFunctionOf mapping carrier L.carrier
/-- Mizar `WAYBEL_0:def 6`: `N is directed` (for a `RelStr`). -/
def isDirectedRelStr (N : RelStr.{u}) : Prop := isDirected N N.carrier
/-- Mizar `WAYBEL_0:mode prenet of L`. -/
def isPrenet {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) : Prop :=
  isDirectedRelStr N.toRelStr ∧ ¬ STRUCT_0.isEmpty N.toOneSorted
/-- Mizar `WAYBEL_0:mode net of L`. -/
def isNet {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) : Prop := ORDERS_2.isTransitive N.toRelStr ∧ isPrenet N
/-- Mizar `WAYBEL_0:def 8`: `N.i`. -/
noncomputable def netApply {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) (i : TarskiSet.{u}) :
    TarskiSet.{u} :=
  FUNCT_1.apply N.mapping i
/-- Mizar `WAYBEL_0:def 11`: `N is_eventually_in X`. -/
def isEventuallyIn {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) (X : TarskiSet.{u}) : Prop :=
  ∃ i, i ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i j → netApply N j ∈ X
/-- Mizar `WAYBEL_0:def 16`: `uparrow X`. -/
noncomputable def uparrow (L : RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L y x ∧ y ∈ X)
/-- Mizar `WAYBEL_0:def 18`: `uparrow x`. -/
noncomputable def uparrowPt (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := uparrow L (TARSKI.singleton x)
/-- Mizar `WAYBEL_0:def 20`: `X is upper`. -/
def isUpper (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → ORDERS_2.le L x y → y ∈ X
/-- Mizar `WAYBEL_0:mode LATTICE`. -/
def isLATTICE (L : RelStr.{u}) : Prop := LATTICE3.withInfima L ∧ LATTICE3.withSuprema L ∧ ORDERS_2.isPoset L
/-- Mizar `WAYBEL_0:def 31`: `f preserves_sup_of X`. -/
def preservesSupOf (S T : RelStr.{u}) (f X : TarskiSet.{u}) : Prop :=
  YELLOW_0.exSupOf X S →
    YELLOW_0.exSupOf (RELAT_1.image f X) T ∧
      YELLOW_0.sup (RELAT_1.image f X) T = FUNCT_1.apply f (YELLOW_0.sup X S)
/-- `WAYBEL_0`: predicate that `f : L₁ → L₂` preserves suprema of all non-empty directed subsets. -/
def isDirectedSupsPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L1.carrier → X ≠ (∅ : TarskiSet.{u}) → isDirected L1 X → preservesSupOf L1 L2 f X
/-- Mizar `WAYBEL_0:def 39`: `L is up-complete`. -/
def isUpComplete (L : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) → isDirected L X →
    ∃ x, x ∈ L.carrier ∧ LATTICE3.isSetLEThan L X x ∧
      ∀ y, y ∈ L.carrier → LATTICE3.isSetLEThan L X y → ORDERS_2.le L x y
end WAYBEL_0
namespace WAYBEL_1
open ORDERS_2
/-- Mizar `WAYBEL_1:def 3` (`Def3`): `L is distributive`. -/
def isDistributive (L : RelStr.{u}) : Prop :=
  ∀ x y z, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier →
    LATTICE3.posetMeet L x (LATTICE3.posetJoin L y z) =
      LATTICE3.posetJoin L (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L x z)
/-- Mizar `WAYBEL_1:def 23` (`Def23`): `y is_a_complement_of x`. -/
def isComplementOf (L : RelStr.{u}) (y x : TarskiSet.{u}) : Prop :=
  LATTICE3.posetJoin L x y = YELLOW_0.Top L ∧ LATTICE3.posetMeet L x y = YELLOW_0.Bottom L
/-- Mizar `WAYBEL_1:def 24` (`Def24`): `L is complemented`. -/
def isComplemented (L : RelStr.{u}) : Prop := ∀ x, x ∈ L.carrier → ∃ y, y ∈ L.carrier ∧ isComplementOf L y x
/-- Mizar `WAYBEL_1:def 25` (`Def25`): `B is Boolean`. -/
def isBoolean (B : RelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE B ∧ YELLOW_0.isBounded B ∧ isDistributive B ∧ isComplemented B
end WAYBEL_1
namespace WAYBEL_3
open ORDERS_2
/-- Mizar `WAYBEL_3:def 1` (`Def1`): `x is_way_below y` (`x << y`). -/
def isWayBelow (L : RelStr.{u}) (x y : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ L.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected L D →
    ORDERS_2.le L y (YELLOW_0.sup D L) →
    ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ ORDERS_2.le L x d
/-- Mizar `WAYBEL_3:def 2` (`Def2`): `x is compact` (`x << x`). -/
def isCompact (L : RelStr.{u}) (x : TarskiSet.{u}) : Prop := isWayBelow L x x
/-- Mizar `WAYBEL_3:def 3` (`Def3`): `waybelow x = { y ∈ L : y << x }`. -/
noncomputable def waybelow (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => isWayBelow L y x)
/-- Mizar `WAYBEL_3:def 5` (`Def5`): `L is satisfying_axiom_of_approximation`. -/
def isSatisfyingAxiomOfApproximation (L : RelStr.{u}) : Prop := ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (waybelow L x) L
/-- Mizar `WAYBEL_3:def 6` (`Def6`): `L is continuous`. -/
def isContinuous (L : RelStr.{u}) : Prop :=
  (∀ x, x ∈ L.carrier → waybelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (waybelow L x)) ∧
    WAYBEL_0.isUpComplete L ∧ isSatisfyingAxiomOfApproximation L
/-- Mizar `WAYBEL_3:def 9` (`Def9`): `T is locally-compact`. -/
def isLocallyCompact (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ x X, x ∈ T.carrier → X ⊆ T.carrier → PRE_TOPC.isOpen T X → x ∈ X →
    ∃ Y, Y ⊆ T.carrier ∧ x ∈ TOPS_1.Int T Y ∧ Y ⊆ X ∧ COMPTS_1.isCompactSubset T Y
end WAYBEL_3
namespace WAYBEL_4
open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 WAYBEL_3
local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y
/-- `WAYBEL_4:52`: interpolation property of the way-below relation `≪` in a complete continuous lattice. -/
theorem th52 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : x ≪[L] y) :
    ∃ x', x' ∈ L.carrier ∧ x ≪[L] x' ∧ x' ≪[L] y := by sorry
end WAYBEL_4
namespace YELLOW_6
/-- Mizar YELLOW_6:def 1: the_universe_of X = Tarski-Class (the_transitive-closure_of X). -/
noncomputable def theUniverseOf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.TarskiClass (CLASSES1.theTransitiveClosureOf X)
/-- Canonical encoding of a NetStr as a TarskiSet (automatically 1-sorted-yielding). -/
def encodeNetStr {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) : TarskiSet.{u} :=
  TARSKI.pair N.carrier (TARSKI.pair N.InternalRel N.mapping)
/-- Mizar YELLOW_6:def 11: NetUniv X — set of all strict nets of X with carrier in the_universe_of X.carrier. -/
noncomputable def NetUniv (X : STRUCT_0.OneSorted.{u}) : TarskiSet.{u} :=
  let U := theUniverseOf X.carrier
  let ambient := ZFMISC_1.product U (ZFMISC_1.product (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union U) (TARSKI.union U)))
    (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union U) X.carrier)))
  AXIOMS.sep ambient (fun x => ∃ N : WAYBEL_0.NetStr X, WAYBEL_0.isNet N ∧ encodeNetStr N = x ∧ N.carrier ∈ U)
/-- Mizar YELLOW_6:def 24: ConvergenceSpace C. -/
noncomputable def ConvergenceSpace (S : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := S.carrier
  topology := AXIOMS.sep (ZFMISC_1.bool S.carrier) (fun V =>
    ∀ p, p ∈ V → ∀ N : WAYBEL_0.NetStr S, WAYBEL_0.isNet N → TARSKI.pair (encodeNetStr N) p ∈ C → WAYBEL_0.isEventuallyIn N V)
  topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
end YELLOW_6
namespace WAYBEL_8
open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 WAYBEL_1 WAYBEL_3 WAYBEL_4
local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y
/-- WAYBEL_8:def 1 (Definition 4.1): CompactSublatt L is the full subrelstr of compact elements of L. -/
noncomputable def CompactSublatt (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr L (AXIOMS.sep L.carrier (fun x => WAYBEL_3.isCompact L x))
/-- WAYBEL_8:def 2: compactbelow x = { y ∈ L | y ≤ x ∧ y is compact }. -/
noncomputable def compactbelow (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => y ≤[L] x ∧ WAYBEL_3.isCompact L y)
/-- WAYBEL_8:def 3: L satisfies axiom K iff ∀ x ∈ L, x = sup (compactbelow x). -/
def isSatisfyingAxiomK (L : RelStr.{u}) : Prop := ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (compactbelow L x) L
/-- WAYBEL_8:def 4 (Definition 4.4): L is algebraic iff
∀ x ∈ L, compactbelow x is non-empty and directed, L is up-complete, and L satisfies axiom K. -/
def isAlgebraic (L : RelStr.{u}) : Prop :=
  (∀ x, x ∈ L.carrier → compactbelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (compactbelow L x)) ∧
    WAYBEL_0.isUpComplete L ∧ isSatisfyingAxiomK L
/-- WAYBEL_8:def 5: L is arithmetic iff L is algebraic and CompactSublatt L is meet-inheriting. -/
def isArithmetic (L : RelStr.{u}) : Prop := isAlgebraic L ∧ YELLOW_0.isMeetInheriting L (CompactSublatt L)
end WAYBEL_8
namespace WAYBEL_9
open ORDERS_2 LATTICE3
local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
/-- WAYBEL_9:struct TopRelStr: combines TopStruct and RelStr on a common carrier. -/
structure TopRelStr extends PRE_TOPC.TopStruct.{u} where
  InternalRel : TarskiSet.{u}
  internalRel_rel : RELSET_1.isRelationOf InternalRel carrier carrier
/-- Project a TopRelStr to its underlying RelStr. -/
def TopRelStr.toRelStr (T : TopRelStr.{u}) : ORDERS_2.RelStr.{u} where
  carrier := T.carrier
  InternalRel := T.InternalRel
  internalRel_rel := T.internalRel_rel
end WAYBEL_9
namespace WAYBEL11
open ORDERS_2 LATTICE3
local notation:50 a:51 " ≤[" R "] " b:51 => ORDERS_2.le R a b
/-- WAYBEL11:def 1: S is inaccessible by directed joins. -/
def isInaccessible (T : ORDERS_2.RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected T D →
    YELLOW_0.sup D T ∈ S → XBOOLE_0.meets D S
/-- WAYBEL11:def 4: A TopRelStr T is Scott iff its open sets are precisely the inaccessible upper subsets. -/
def isScott (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ S, S ⊆ T.carrier → (PRE_TOPC.isOpen T.toTopStruct S ↔ isInaccessible T.toRelStr S ∧ WAYBEL_0.isUpper T.toRelStr S)
/-- Helper: tail values { N.i | i ∈ N ∧ j ≤ i }. -/
noncomputable def tailSet {R : ORDERS_2.RelStr.{u}}
    (N : WAYBEL_0.NetStr R.toOneSorted) (j : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep R.carrier (fun z => ∃ i, i ∈ N.carrier ∧ j ≤[N.toRelStr] i ∧ FUNCT_1.apply N.mapping i = z)
/-- Helper: set of tail infima { inf { N.i | i ≥ j } | j ∈ N }. -/
noncomputable def tailInfs {R : ORDERS_2.RelStr.{u}}
    (N : WAYBEL_0.NetStr R.toOneSorted) : TarskiSet.{u} :=
  AXIOMS.sep R.carrier (fun y => ∃ j, j ∈ N.carrier ∧ y = YELLOW_0.inf (tailSet N j) R)
/-- WAYBEL11:def 6: lim_inf N = sup { inf { N.i | i ≥ j } | j ∈ N }. -/
noncomputable def limInf {R : ORDERS_2.RelStr.{u}} (N : WAYBEL_0.NetStr R.toOneSorted) : TarskiSet.{u} :=
  YELLOW_0.sup (tailInfs N) R
/-- WAYBEL11:def 7: p is an S-limit of N iff p ≤ lim_inf N. -/
def isSLimitOf {R : ORDERS_2.RelStr.{u}} (p : TarskiSet.{u}) (N : WAYBEL_0.NetStr R.toOneSorted) : Prop :=
  p ≤[R] limInf N
/-- WAYBEL11:def 8: Scott-Convergence R = { [N, p] ∈ [:NetUniv R, |R|:] | p is_S-limit_of N }. -/
noncomputable def ScottConvergence (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (YELLOW_6.NetUniv R.toOneSorted) R.carrier)
    (fun x => ∃ N : WAYBEL_0.NetStr R.toOneSorted, ∃ p,
      x = TARSKI.pair (YELLOW_6.encodeNetStr N) p ∧ isSLimitOf p N)
/-- WAYBEL11:def 12: sigma L = the topology of ConvergenceSpace (Scott-Convergence L). -/
noncomputable def sigma (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  (YELLOW_6.ConvergenceSpace L.toOneSorted (ScottConvergence L)).topology
end WAYBEL11
namespace WAYBEL18
open PRE_TOPC
/-- `WAYBEL18:def 5` (`Def5`, Gierz et al. II-3 Definition 3.1) — `Z is injective`. -/
def isInjective (Z : TopStruct.{u}) : Prop :=
  ∀ X Y : TopStruct.{u},
    X.carrier ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isTopSpace X →
    Y.carrier ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isTopSpace Y →
    PRE_TOPC.isSubSpace X Y →
    ∀ f, FUNCT_2.isFunctionOf f X.carrier Z.carrier → PRE_TOPC.isContinuous X Z f →
      ∃ g, FUNCT_2.isFunctionOf g Y.carrier Z.carrier ∧ PRE_TOPC.isContinuous Y Z g ∧
        RELAT_1.restrict g X.carrier = f
end WAYBEL18
namespace WAYBEL19
/-- Helper: `{(uparrow x)\` | x ∈ R}`, the canonical subbasis of the lower topology on `R`:
the complement `R.carrier \ uparrow x` in the carrier of each principal upper set `uparrow x`. -/
noncomputable def lowerSubbasis (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool R.carrier)
    (fun U => ∃ x, x ∈ R.carrier ∧ U = R.carrier \ WAYBEL_0.uparrowPt R x)
/-- Mizar `WAYBEL19:def 2` (1.1. DEFINITION, p. 142 part II): the lower topology `omega R`. -/
noncomputable def omega (R : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  CANTOR_1.UniCl R.carrier (CANTOR_1.FinMeetCl R.carrier (lowerSubbasis R))
/-- Mizar `WAYBEL19:def 3` (1.5. DEFINITION, p. 144, part I) — `T is Lawson` iff `omega T ∪ sigma T` is a prebasis of `T`. -/
def isLawson (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CANTOR_1.isPrebasis T.toTopStruct (omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr)
/-- Mizar `WAYBEL19` cluster registration (1.10. THEOREM, p. 146):
`cluster Lawson -> Hausdorff for complete continuous TopLattice`.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `T.carrier`. -/
theorem Lawson_isHausdorff {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTtop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTlat : WAYBEL_0.isLATTICE T.toRelStr) (hTc : LATTICE3.isCompletePoset T.toRelStr)
    (hCont : WAYBEL_3.isContinuous T.toRelStr) (hLaw : isLawson T) :
    PRE_TOPC.isT2 T.toTopStruct := by sorry
end WAYBEL19
namespace YELLOW_8
open PRE_TOPC
/-- Mizar YELLOW_8:def 2: T is a Baire space. -/
def isBaire (T : TopStruct.{u}) : Prop :=
  ∀ F, F ⊆ ZFMISC_1.bool T.carrier → CARD_3.isCountable F →
    (∀ S, S ∈ F → TOPS_3.isEverywhereDense T S) →
    TOPS_1.isDense T (SETFAM_1.Intersect T.carrier F)
/-- Mizar YELLOW_8:def 3: S is irreducible. -/
def isIrreducible (T : TopStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  S ≠ (∅ : TarskiSet.{u}) ∧ S ⊆ T.carrier ∧ PRE_TOPC.isClosed T S ∧
  ∀ S1 S2, S1 ⊆ T.carrier → S2 ⊆ T.carrier → PRE_TOPC.isClosed T S1 → PRE_TOPC.isClosed T S2 →
    S = S1 ∪ S2 → S1 = S ∨ S2 = S
/-- Mizar YELLOW_8:def 4: p is_dense_point_of S. -/
def isDensePointOf (T : TopStruct.{u}) (p S : TarskiSet.{u}) : Prop := p ∈ S ∧ S ⊆ PRE_TOPC.Cl T (TARSKI.singleton p)
/-- Mizar YELLOW_8:def 5: T is sober. -/
def isSober (T : TopStruct.{u}) : Prop :=
  ∀ S, S ⊆ T.carrier → isIrreducible T S →
    ∃ p, p ∈ T.carrier ∧ isDensePointOf T p S ∧
      ∀ q, q ∈ T.carrier → isDensePointOf T q S → p = q
end YELLOW_8
namespace WAYBEL14
open TarskiSet
local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y
/-- Mizar `WAYBEL14:32` (Corollary II-1.13): A continuous complete Scott TopLattice is
    compact, locally compact, sober, and Baire.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `L.carrier`. -/
theorem th32 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) (hCont : WAYBEL_3.isContinuous L.toRelStr) :
    COMPTS_1.isCompact L.toTopStruct ∧
      WAYBEL_3.isLocallyCompact L.toTopStruct ∧
      YELLOW_8.isSober L.toTopStruct ∧
      YELLOW_8.isBaire L.toTopStruct := by sorry
end WAYBEL14
namespace WAYBEL15
open ORDERS_2
/-- `WAYBEL15:29` (Compendium Theorem 4.18 (2) ↔ (4)): a Boolean lattice is arithmetic iff it is continuous. -/
theorem th29 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hB : WAYBEL_1.isBoolean L) :
    WAYBEL_8.isArithmetic L ↔ WAYBEL_3.isContinuous L := by sorry
end WAYBEL15
namespace WAYBEL25
/-- `WAYBEL25:def 2` (p. 124 Definition 3.6) — `Omega T`, the specialization order on a `TopStruct`:
same carrier and topology as `T`, with `x ≤ y ↔ x ∈ Cl {y}`. -/
noncomputable def Omega (T : PRE_TOPC.TopStruct.{u}) : WAYBEL_9.TopRelStr.{u} where
  carrier := T.carrier
  topology := T.topology
  topology_family := T.topology_family
  InternalRel := AXIOMS.sep (ZFMISC_1.product T.carrier T.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ∈ PRE_TOPC.Cl T (TARSKI.singleton y))
  internalRel_rel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
/-- `WAYBEL25:38`: every injective `T_0` topological space is compact, locally compact, and sober.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `T.carrier`. -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T) :
    COMPTS_1.isCompact T ∧ WAYBEL_3.isLocallyCompact T ∧ YELLOW_8.isSober T := by sorry
end WAYBEL25
namespace WAYBEL27
/-- WAYBEL27:def 4 — the full subposet of directed-suprema-preserving functions. -/
noncomputable def UPS (S T : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  YELLOW_0.subrelstr (YELLOW_1.powerRelStr S.carrier T)
    (AXIOMS.sep (YELLOW_1.powerRelStr S.carrier T).carrier
      (fun f => WAYBEL_0.isDirectedSupsPreserving S T f))
/-- `WAYBEL27:43` (Compendium Theorem 2.8, p. 116): the pointwise-ordered space of directed-suprema-preserving maps between continuous complete lattices is continuous.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the source carrier `S.carrier`. -/
theorem th43 {S T : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hScont : WAYBEL_3.isContinuous S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hTcont : WAYBEL_3.isContinuous T) :
    WAYBEL_3.isContinuous (UPS S T) := by sorry
end WAYBEL27
namespace WAYBEL29
/-- `WAYBEL29` cluster registration (Compendium Theorem 3.8(i, part a), p. 124; see `WAYBEL25:12`): every complete continuous Scott topological lattice is injective and `T_0`. -/
theorem reg_Scott_injective_T0 {T : WAYBEL_9.TopRelStr.{u}}
    (hne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE T.toRelStr) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hcont : WAYBEL_3.isContinuous T.toRelStr) (hSc : WAYBEL11.isScott T) :
    WAYBEL18.isInjective T.toTopStruct ∧ PRE_TOPC.isT0 T.toTopStruct := by sorry
/-- `WAYBEL29` cluster registration (stronger form of `WAYBEL25:37`, Compendium Theorem 3.8(ii, part b), p. 124): the specialization order `Omega S` of an injective `T_0` space carries the Scott topology. -/
theorem reg_Omega_injective_Scott {S : PRE_TOPC.TopStruct.{u}}
    (hS : T_0TOPSP.isT0TopSpace S) (hi : WAYBEL18.isInjective S) :
    WAYBEL11.isScott (WAYBEL25.Omega S) := by sorry
end WAYBEL29
