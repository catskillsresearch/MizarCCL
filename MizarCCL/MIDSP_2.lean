module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1
public import MizarCCL.MIDSP_1

/-!
# MizarCCL.MIDSP_2 — Atlas of Midpoint Algebra

Formalization of Mizar MML article MIDSP_2 (Michał Muzalewski, 1991):
Double and Half operators on uniquely 2-divisible Abelian groups
(midpoint_operator), atlases w : S × S → G of a set S over an Abelian group G,
associating atlases, midpoint operations @(w) and MidSp.w induced by an atlas,
the representation theorem M is MidSp ↔ ∃ G w, w is_atlas_of M, G ∧ w is associating,
and the AtlasStr / ATLAS structure over a midpoint space.
-/

@[expose] public section

namespace MIDSP_2

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem ne_empty_not_isEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X :=
  fun hE => hE (XBOOLE_0.th7 hX)

private theorem elem_mem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  (SUBSET_1.isElement_iff_mem (ne_empty_not_isEmpty hX)).mp hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

private theorem add_elem {G : ALGSTR_0.AddMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.add G x y) G.toOneSorted :=
  ALGSTR_0.add_isElement G hx hy

private theorem neg_elem {G : ALGSTR_0.AddLoopStr.{u}} (_hG : VECTSP_1.isAbGroup G)
    {x : TarskiSet.{u}} (_hx : STRUCT_0.isElement x G.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.neg G x) G.toOneSorted :=
  ALGSTR_0.neg_isElement G x

private theorem add_neg_self {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) :
    ALGSTR_0.add G.toAddMagma x (ALGSTR_0.neg G x) = STRUCT_0.zero G.toZeroStr :=
  (RLVECT_1.th5 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hx).1

private theorem zero_add {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) :
    ALGSTR_0.add G.toAddMagma (STRUCT_0.zero G.toZeroStr) x = x := by
  change ALGSTR_0.add G.toAddMagma G.ZeroF x = x
  rw [hG.1 _ _ G.zeroF_elem hx]
  exact hG.2.2.2.1 x hx

private theorem neg_unique {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {x y : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted)
    (hy : STRUCT_0.isElement y G.toOneSorted)
    (hxy : ALGSTR_0.add G.toAddMagma x y = STRUCT_0.zero G.toZeroStr) :
    y = ALGSTR_0.neg G x := by
  have hnx := neg_elem hG hx
  calc y = ALGSTR_0.add G.toAddMagma (STRUCT_0.zero G.toZeroStr) y := (zero_add hG hy).symm
    _ = ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G x) x) y := by
          rw [hG.1 _ _ hnx hx, add_neg_self hG hx]
    _ = ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G x) (ALGSTR_0.add G.toAddMagma x y) :=
          hG.2.2.1 _ _ _ hnx hx hy
    _ = ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G x) (STRUCT_0.zero G.toZeroStr) := by rw [hxy]
    _ = ALGSTR_0.neg G x := hG.2.2.2.1 _ hnx

private theorem add_left_cancel {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {a x y : TarskiSet.{u}} (ha : STRUCT_0.isElement a G.toOneSorted)
    (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted)
    (heq : ALGSTR_0.add G.toAddMagma a x = ALGSTR_0.add G.toAddMagma a y) : x = y := by
  have hna := neg_elem hG ha
  have h1 : ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G a) (ALGSTR_0.add G.toAddMagma a x) =
            ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G a) (ALGSTR_0.add G.toAddMagma a y) :=
    congrArg (ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G a)) heq
  rw [← hG.2.2.1 _ _ _ hna ha hx, ← hG.2.2.1 _ _ _ hna ha hy,
      hG.1 _ _ hna ha, add_neg_self hG ha, zero_add hG hx, zero_add hG hy] at h1
  exact h1

private theorem add_right_cancel {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {a x y : TarskiSet.{u}} (ha : STRUCT_0.isElement a G.toOneSorted)
    (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted)
    (heq : ALGSTR_0.add G.toAddMagma x a = ALGSTR_0.add G.toAddMagma y a) : x = y := by
  rw [hG.1 _ _ hx ha, hG.1 _ _ hy ha] at heq
  exact add_left_cancel hG ha hx hy heq

private theorem neg_add {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {x y : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted)
    (hy : STRUCT_0.isElement y G.toOneSorted) :
    ALGSTR_0.neg G (ALGSTR_0.add G.toAddMagma x y) =
      ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G x) (ALGSTR_0.neg G y) := by
  symm
  apply neg_unique hG (add_elem hx hy) (add_elem (neg_elem hG hx) (neg_elem hG hy))
  have hnx := neg_elem hG hx
  have hny := neg_elem hG hy
  rw [hG.2.2.1 _ _ _ hx hy (add_elem hnx hny),
      ← hG.2.2.1 _ _ _ hy hnx hny,
      hG.1 _ _ hy hnx,
      hG.2.2.1 _ _ _ hnx hy hny,
      add_neg_self hG hy, hG.2.2.2.1 _ hnx, add_neg_self hG hx]

private theorem w_elem {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a b : TarskiSet.{u}}
    (_hS : S ≠ (∅ : TarskiSet.{u})) (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hw : FUNCT_2.isFunctionOf w (ZFMISC_1.product S S) G.carrier)
    (ha : a ∈ S) (hb : b ∈ S) :
    STRUCT_0.isElement (BINOP_1.apply2 w a b) G.toOneSorted := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product S S := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
  have hd : TARSKI.pair a b ∈ RELAT_1.dom w := (hw.2.1 hGne).symm ▸ hp
  have hpair : TARSKI.pair (TARSKI.pair a b) (BINOP_1.apply2 w a b) ∈ w := (@FUNCT_1.def2 w (TARSKI.pair a b)).1 hd
  exact mem_elem ((ZFMISC_1.th87).mp (hw.1.2 _ hpair)).2

-- ============================================================================
-- Double, Associating, Atlas (Def1..Def4, Th1..Th14)
-- ============================================================================

/-- Mizar MIDSP_2:def 1: Double x = x + x. -/
noncomputable def Double (G : ALGSTR_0.AddMagma.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.add G x x

/-- Mizar MIDSP_2:def 2: w is associating for MidStr M and AddMagma G. -/
def isAssociating (M : MIDSP_1.MidStr.{u}) (w : TarskiSet.{u}) : Prop :=
  ∀ p q r, p ∈ M.carrier → q ∈ M.carrier → r ∈ M.carrier →
    (MIDSP_1.mid M p q = r ↔ BINOP_1.apply2 w p r = BINOP_1.apply2 w r q)

/-- Mizar MIDSP_2:1: w is associating → p @ p = p. -/
theorem th1 {M : MIDSP_1.MidStr.{u}} {w p : TarskiSet.{u}}
    (hw : isAssociating M w) (hp : p ∈ M.carrier) :
    MIDSP_1.mid M p p = p :=
  (hw p p p hp hp hp).mpr rfl

/-- Mizar MIDSP_2:def 3: w is_atlas_of S, G. -/
def isAtlasOf (w S : TarskiSet.{u}) (G : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  FUNCT_2.isFunctionOf w (ZFMISC_1.product S S) G.carrier ∧
  (∀ a x, a ∈ S → STRUCT_0.isElement x G.toOneSorted → ∃ b, b ∈ S ∧ BINOP_1.apply2 w a b = x) ∧
  (∀ a b c, a ∈ S → b ∈ S → c ∈ S → BINOP_1.apply2 w a b = BINOP_1.apply2 w a c → b = c) ∧
  (∀ a b c, a ∈ S → b ∈ S → c ∈ S →
    ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a b) (BINOP_1.apply2 w b c) = BINOP_1.apply2 w a c)

/-- Mizar MIDSP_2:def 4: (a, x).w, the unique b ∈ S with w.(a, b) = x. -/
noncomputable def atlasPoint (w S : TarskiSet.{u}) (G : ALGSTR_0.AddLoopStr.{u}) (a x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isAtlasOf w S G ∧ a ∈ S ∧ STRUCT_0.isElement x G.toOneSorted then
    Classical.choose (h.1.2.1 a x h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem atlasPoint_spec {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a x : TarskiSet.{u}}
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hx : STRUCT_0.isElement x G.toOneSorted) :
    atlasPoint w S G a x ∈ S ∧ BINOP_1.apply2 w a (atlasPoint w S G a x) = x := by
  classical
  unfold atlasPoint
  rw [dite_eq_left ⟨hat, ha, hx⟩]
  exact Classical.choose_spec (hat.2.1 a x ha hx)

theorem atlasPoint_unique {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b x : TarskiSet.{u}}
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) (hx : STRUCT_0.isElement x G.toOneSorted) :
    BINOP_1.apply2 w a b = x ↔ atlasPoint w S G a x = b := by
  have ⟨hpS, hpw⟩ := atlasPoint_spec hat ha hx
  exact ⟨fun h => hat.2.2.1 a _ b ha hpS hb (hpw.trans h.symm), fun h => h ▸ hpw⟩

/-- Mizar MIDSP_2:2: w is_atlas_of S, G → w.(a, a) = 0.G. -/
theorem th2 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) :
    BINOP_1.apply2 w a a = STRUCT_0.zero G.toZeroStr := by
  have hwaa : STRUCT_0.isElement (BINOP_1.apply2 w a a) G.toOneSorted := w_elem hS hG.2.1 hat.1 ha ha
  have h1 : ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a a) (BINOP_1.apply2 w a a) =
            ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a a) (STRUCT_0.zero G.toZeroStr) := by
    rw [hat.2.2.2 a a a ha ha ha, hG.2.2.2.1 _ hwaa]
  exact add_left_cancel hG hwaa hwaa G.zeroF_elem h1

/-- Mizar MIDSP_2:3: w is_atlas_of S, G ∧ w.(a, b) = 0.G → a = b. -/
theorem th3 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S)
    (h0 : BINOP_1.apply2 w a b = STRUCT_0.zero G.toZeroStr) : a = b :=
  hat.2.2.1 a a b ha ha hb ((th2 hS hG hat ha).trans h0.symm)

/-- Mizar MIDSP_2:4: w is_atlas_of S, G → w.(a, b) = -w.(b, a). -/
theorem th4 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) :
    BINOP_1.apply2 w a b = ALGSTR_0.neg G (BINOP_1.apply2 w b a) := by
  have hwba := w_elem hS hG.2.1 hat.1 hb ha
  have hwab := w_elem hS hG.2.1 hat.1 ha hb
  exact neg_unique hG hwba hwab ((hat.2.2.2 b a b hb ha hb).trans (th2 hS hG hat hb))

/-- Mizar MIDSP_2:5: w is_atlas_of S, G ∧ w.(a, b) = w.(c, d) → w.(b, a) = w.(d, c). -/
theorem th5 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b c d : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (h : BINOP_1.apply2 w a b = BINOP_1.apply2 w c d) :
    BINOP_1.apply2 w b a = BINOP_1.apply2 w d c := by
  rw [th4 hS hG hat hb ha, th4 hS hG hat hd hc, h]

/-- Mizar MIDSP_2:6: w is_atlas_of S, G → ∀ b x, ∃ a, w.(a, b) = x. -/
theorem th6 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {b x : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (hb : b ∈ S) (hx : STRUCT_0.isElement x G.toOneSorted) :
    ∃ a, a ∈ S ∧ BINOP_1.apply2 w a b = x := by
  have hnx := neg_elem hG hx
  rcases hat.2.1 b (ALGSTR_0.neg G x) hb hnx with ⟨a, haS, hba⟩
  refine ⟨a, haS, ?_⟩
  rw [th4 hS hG hat haS hb, hba]
  exact (neg_unique hG hnx hx (by rw [hG.1 _ _ hnx hx]; exact add_neg_self hG hx)).symm

/-- Mizar MIDSP_2:7: w is_atlas_of S, G ∧ w.(b, a) = w.(c, a) → b = c. -/
theorem th7 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b c : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : BINOP_1.apply2 w b a = BINOP_1.apply2 w c a) : b = c :=
  hat.2.2.1 a b c ha hb hc (th5 hS hG hat hb ha hc ha h)

/-- Mizar MIDSP_2:8: w atlas ∧ associating → p @ q = q @ p. -/
theorem th8 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w p q : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (hp : p ∈ M.carrier) (hq : q ∈ M.carrier) :
    MIDSP_1.mid M p q = MIDSP_1.mid M q p := by
  let r := MIDSP_1.mid M p q
  have hr : r ∈ M.carrier := MIDSP_1.mid_mem hMne hp hq
  have h1 : BINOP_1.apply2 w p r = BINOP_1.apply2 w r q := (hass p q r hp hq hr).mp rfl
  have h2 : BINOP_1.apply2 w q r = BINOP_1.apply2 w r p := (th5 hMne hG hat hp hr hr hq h1).symm
  exact ((hass q p r hq hp hr).mpr h2).symm

/-- Mizar MIDSP_2:9: w atlas ∧ associating → ∀ p q, ∃ r, r @ p = q. -/
theorem th9 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w p q : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (hp : p ∈ M.carrier) (hq : q ∈ M.carrier) :
    ∃ r, r ∈ M.carrier ∧ MIDSP_1.mid M r p = q := by
  have hwqp := w_elem hMne hG.2.1 hat.1 hq hp
  rcases th6 hMne hG hat hq hwqp with ⟨r, hr, hrq⟩
  exact ⟨r, hr, (hass r p q hr hp hq).mpr hrq⟩

/-- Mizar MIDSP_2:10: (x + y) + (z + t) = (x + z) + (y + t) in an Abelian add-associative AddLoopStr. -/
theorem th10 {G : ALGSTR_0.AddLoopStr.{u}}
    (hAssoc : RLVECT_1.isAddAssociative G.toAddMagma) (hAb : RLVECT_1.isAbelian G.toAddMagma)
    {x y z t : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted)
    (hy : STRUCT_0.isElement y G.toOneSorted) (hz : STRUCT_0.isElement z G.toOneSorted)
    (ht : STRUCT_0.isElement t G.toOneSorted) :
    ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma x y) (ALGSTR_0.add G.toAddMagma z t) =
    ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma x z) (ALGSTR_0.add G.toAddMagma y t) := by
  rw [hAssoc x y _ hx hy (add_elem hz ht),
      ← hAssoc y z t hy hz ht,
      hAb y z hy hz,
      hAssoc z y t hz hy ht,
      ← hAssoc x z _ hx hz (add_elem hy ht)]

/-- Mizar MIDSP_2:11: Double (x + y) = Double x + Double y. -/
theorem th11 {G : ALGSTR_0.AddLoopStr.{u}}
    (hAssoc : RLVECT_1.isAddAssociative G.toAddMagma) (hAb : RLVECT_1.isAbelian G.toAddMagma)
    {x y : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted) :
    Double G.toAddMagma (ALGSTR_0.add G.toAddMagma x y) =
    ALGSTR_0.add G.toAddMagma (Double G.toAddMagma x) (Double G.toAddMagma y) :=
  th10 hAssoc hAb hx hy hx hy

/-- Mizar MIDSP_2:12: Double (-x) = -(Double x). -/
theorem th12 {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) :
    Double G.toAddMagma (ALGSTR_0.neg G x) = ALGSTR_0.neg G (Double G.toAddMagma x) :=
  (neg_add hG hx hx).symm

/-- Mizar MIDSP_2:13: w atlas ∧ associating → (a @ b = c @ d ↔ w.(a, d) = w.(c, b)). -/
theorem th13 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a b c d : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier) :
    MIDSP_1.mid M a b = MIDSP_1.mid M c d ↔ BINOP_1.apply2 w a d = BINOP_1.apply2 w c b := by
  let p := MIDSP_1.mid M a b
  have hp : p ∈ M.carrier := MIDSP_1.mid_mem hMne ha hb
  have h1 : BINOP_1.apply2 w a p = BINOP_1.apply2 w p b := (hass a b p ha hb hp).mp rfl
  constructor
  · intro heq
    have h2 : BINOP_1.apply2 w c p = BINOP_1.apply2 w p d := (hass c d p hc hd hp).mp heq.symm
    rw [← hat.2.2.2 a p d ha hp hd, ← hat.2.2.2 c p b hc hp hb, h1, h2,
        hG.1 _ _ (w_elem hMne hG.2.1 hat.1 hp hb) (w_elem hMne hG.2.1 hat.1 hp hd)]
  · intro hwd
    have h2 : BINOP_1.apply2 w c p = BINOP_1.apply2 w p d := by
      have hsum : ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a p) (BINOP_1.apply2 w p d) =
                  ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w c p) (BINOP_1.apply2 w p b) := by
        rw [hat.2.2.2 a p d ha hp hd, hat.2.2.2 c p b hc hp hb]; exact hwd
      rw [h1, hG.1 _ _ (w_elem hMne hG.2.1 hat.1 hp hb) (w_elem hMne hG.2.1 hat.1 hp hd)] at hsum
      exact (add_right_cancel hG (w_elem hMne hG.2.1 hat.1 hp hb)
        (w_elem hMne hG.2.1 hat.1 hp hd) (w_elem hMne hG.2.1 hat.1 hc hp) hsum).symm
    exact ((hass c d p hc hd hp).mpr h2).symm

/-- Mizar MIDSP_2:14: w.(a,b) = w.(b,c) ∧ w.(a,b') = w.(b',c') → w.(c,c') = Double w.(b,b'). -/
theorem th14 {w S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {a b b' c c' : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) (hc : c ∈ S) (hc' : c' ∈ S)
    (h1 : BINOP_1.apply2 w a b = BINOP_1.apply2 w b c)
    (h2 : BINOP_1.apply2 w a b' = BINOP_1.apply2 w b' c') :
    BINOP_1.apply2 w c c' = Double G.toAddMagma (BINOP_1.apply2 w b b') := by
  have hca : BINOP_1.apply2 w c a = Double G.toAddMagma (BINOP_1.apply2 w b a) := by
    rw [← hat.2.2.2 c b a hc hb ha]
    have hcb : BINOP_1.apply2 w c b = BINOP_1.apply2 w b a := th5 hS hG hat hb hc ha hb h1.symm
    rw [hcb]; rfl
  have hac' : BINOP_1.apply2 w a c' = Double G.toAddMagma (BINOP_1.apply2 w a b') := by
    rw [← hat.2.2.2 a b' c' ha hb' hc', h2]; rfl
  rw [← hat.2.2.2 c a c' hc ha hc', hca, hac', ← th11 hG.2.2.1 hG.1 (w_elem hS hG.2.1 hat.1 hb ha) (w_elem hS hG.2.1 hat.1 ha hb'),
      hat.2.2.2 b a b' hb ha hb']

-- ============================================================================
-- vectgroup(M), midpoint_operator, Fanoian, Half (Def5..Def8, Th15..Th23)
-- ============================================================================

/-- Mizar MIDSP_2 registration 1: vectgroup(M) is an AbGroup. -/
theorem vectgroup_isAbGroup {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    VECTSP_1.isAbGroup (MIDSP_1.vectgroup hM) :=
  let h := MIDSP_1.th56 hM
  ⟨h.2.2.2, MIDSP_1.setvect_nonempty hM, h.1, h.2.1, h.2.2.1⟩

/-- Mizar MIDSP_2:15: carrier, zero, and addition of vectgroup(M). -/
theorem th15 {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    (∀ a, a ∈ (MIDSP_1.vectgroup hM).carrier ↔ MIDSP_1.isVector M a) ∧
    STRUCT_0.zero (MIDSP_1.vectgroup hM).toZeroStr = MIDSP_1.ID M ∧
    ∀ a b, a ∈ (MIDSP_1.vectgroup hM).carrier → b ∈ (MIDSP_1.vectgroup hM).carrier →
      ALGSTR_0.add (MIDSP_1.vectgroup hM).toAddMagma a b = MIDSP_1.setvectAdd M a b :=
  ⟨fun _ => (MIDSP_1.th48 hM).symm, rfl, fun _ _ ha hb => MIDSP_1.addvect_apply hM ha hb⟩

/-- Mizar MIDSP_2:def 5: G is midpoint_operator (2-divisible and 2-torsion-free). -/
def isMidpointOperator (G : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  (∀ a, STRUCT_0.isElement a G.toOneSorted → ∃ x, STRUCT_0.isElement x G.toOneSorted ∧ Double G.toAddMagma x = a) ∧
  (∀ a, STRUCT_0.isElement a G.toOneSorted → Double G.toAddMagma a = STRUCT_0.zero G.toZeroStr → a = STRUCT_0.zero G.toZeroStr)

/-- Mizar MIDSP_2 registration 2: midpoint_operator → Fanoian. -/
theorem midpointOperator_isFanoian {G : ALGSTR_0.AddLoopStr.{u}} (h : isMidpointOperator G) :
    VECTSP_1.isFanoian G :=
  h.2

/-- Mizar MIDSP_2:16: Fanoian AbGroup: x = -x → x = 0.G. -/
theorem th16 {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G) (hF : VECTSP_1.isFanoian G)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted)
    (h : x = ALGSTR_0.neg G x) : x = STRUCT_0.zero G.toZeroStr := by
  apply hF x hx
  have h1 : ALGSTR_0.add G.toAddMagma x x = STRUCT_0.zero G.toZeroStr :=
    (congrArg (ALGSTR_0.add G.toAddMagma x) h).trans (add_neg_self hG hx)
  exact h1

/-- Mizar MIDSP_2:17: Fanoian AbGroup: Double x = Double y → x = y. -/
theorem th17 {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G) (hF : VECTSP_1.isFanoian G)
    {x y : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted)
    (h : Double G.toAddMagma x = Double G.toAddMagma y) : x = y := by
  have hny := neg_elem hG hy
  have hdiff : Double G.toAddMagma (ALGSTR_0.add G.toAddMagma x (ALGSTR_0.neg G y)) = STRUCT_0.zero G.toZeroStr := by
    rw [th11 hG.2.2.1 hG.1 hx hny, th12 hG hy, ← h]
    exact add_neg_self hG (add_elem hx hx)
  have h0 : ALGSTR_0.add G.toAddMagma x (ALGSTR_0.neg G y) = STRUCT_0.zero G.toZeroStr :=
    hF _ (add_elem hx hny) hdiff
  have h1 : ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma x (ALGSTR_0.neg G y)) y =
            ALGSTR_0.add G.toAddMagma (STRUCT_0.zero G.toZeroStr) y :=
    congrArg (fun z => ALGSTR_0.add G.toAddMagma z y) h0
  rw [hG.2.2.1 _ _ _ hx hny hy, hG.1 _ _ hny hy, add_neg_self hG hy, hG.2.2.2.1 _ hx, zero_add hG hy] at h1
  exact h1

/-- Mizar MIDSP_2:def 6: Half x, the unique y with Double y = x. -/
noncomputable def Half (G : ALGSTR_0.AddLoopStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isMidpointOperator G ∧ STRUCT_0.isElement x G.toOneSorted then
    Classical.choose (h.1.1 x h.2)
  else (∅ : TarskiSet.{u})

theorem Half_spec {G : ALGSTR_0.AddLoopStr.{u}} (hM : isMidpointOperator G)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) :
    STRUCT_0.isElement (Half G x) G.toOneSorted ∧ Double G.toAddMagma (Half G x) = x := by
  classical
  unfold Half
  rw [dite_eq_left ⟨hM, hx⟩]
  exact Classical.choose_spec (hM.1 x hx)

/-- Mizar MIDSP_2:18: properties of Half (Half 0 = 0, additive, injective, Half (Double x) = x). -/
theorem th18 {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    {x y : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) (hy : STRUCT_0.isElement y G.toOneSorted) :
    Half G (STRUCT_0.zero G.toZeroStr) = STRUCT_0.zero G.toZeroStr ∧
    Half G (ALGSTR_0.add G.toAddMagma x y) = ALGSTR_0.add G.toAddMagma (Half G x) (Half G y) ∧
    (Half G x = Half G y → x = y) ∧
    Half G (Double G.toAddMagma x) = x := by
  have hF := midpointOperator_isFanoian hM
  have ⟨h0e, h0d⟩ := Half_spec hM G.zeroF_elem
  have ⟨hxe, hxd⟩ := Half_spec hM hx
  have ⟨hye, hyd⟩ := Half_spec hM hy
  have ⟨hxye, hxyd⟩ := Half_spec hM (add_elem (G := G.toAddMagma) hx hy)
  have ⟨hdxe, hdxd⟩ := Half_spec hM (add_elem (G := G.toAddMagma) hx hx)
  refine ⟨hF _ h0e h0d, ?_, ?_, ?_⟩
  · apply th17 hG hF hxye (add_elem hxe hye)
    rw [hxyd, th11 hG.2.2.1 hG.1 hxe hye, hxd, hyd]
  · intro h; rw [← hxd, ← hyd, h]
  · exact th17 hG hF hdxe hx hdxd

/-- Mizar MIDSP_2:19: w atlas ∧ associating (over Fanoian G) → (a @ b) @ (c @ d) = (a @ c) @ (b @ d). -/
theorem th19 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a b c d : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hF : VECTSP_1.isFanoian G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier) :
    MIDSP_1.mid M (MIDSP_1.mid M a b) (MIDSP_1.mid M c d) =
    MIDSP_1.mid M (MIDSP_1.mid M a c) (MIDSP_1.mid M b d) := by
  let p := MIDSP_1.mid M a b
  let q := MIDSP_1.mid M c d
  let r := MIDSP_1.mid M a c
  let s := MIDSP_1.mid M b d
  let x := MIDSP_1.mid M p q
  have hp : p ∈ M.carrier := MIDSP_1.mid_mem hMne ha hb
  have hq : q ∈ M.carrier := MIDSP_1.mid_mem hMne hc hd
  have hr : r ∈ M.carrier := MIDSP_1.mid_mem hMne ha hc
  have hs : s ∈ M.carrier := MIDSP_1.mid_mem hMne hb hd
  have hx : x ∈ M.carrier := MIDSP_1.mid_mem hMne hp hq
  have hap : BINOP_1.apply2 w a p = BINOP_1.apply2 w p b := (hass a b p ha hb hp).mp rfl
  have hcq : BINOP_1.apply2 w c q = BINOP_1.apply2 w q d := (hass c d q hc hd hq).mp rfl
  have har : BINOP_1.apply2 w a r = BINOP_1.apply2 w r c := (hass a c r ha hc hr).mp rfl
  have hbs : BINOP_1.apply2 w b s = BINOP_1.apply2 w s d := (hass b d s hb hd hs).mp rfl
  have hpx : BINOP_1.apply2 w p x = BINOP_1.apply2 w x q := (hass p q x hp hq hx).mp rfl
  -- Show Double w.(r, x) = Double w.(x, s) using w.(r,x) + w.(r,x) = w.(a,x) + w.(c,x) - ...
  -- Actually: 2 * w.(r, x) = w.(a, p) + w.(p, x) + w.(c, q) + w.(q, x) - ... let's compute directly:
  -- w.(a, x) + w.(c, x) = (w.(a, r) + w.(r, x)) + (w.(c, r) + w.(r, x)) = Double w.(r, x) since w.(a, r) + w.(c, r) = 0
  have hax_cx : ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a x) (BINOP_1.apply2 w c x) =
                Double G.toAddMagma (BINOP_1.apply2 w r x) := by
    have hcr : BINOP_1.apply2 w c r = ALGSTR_0.neg G (BINOP_1.apply2 w a r) := by
      rw [th4 hMne hG hat hc hr, har]
    rw [← hat.2.2.2 a r x ha hr hx, ← hat.2.2.2 c r x hc hr hx, hcr,
        th10 hG.2.2.1 hG.1 (w_elem hMne hG.2.1 hat.1 ha hr) (w_elem hMne hG.2.1 hat.1 hr hx)
          (neg_elem hG (w_elem hMne hG.2.1 hat.1 ha hr)) (w_elem hMne hG.2.1 hat.1 hr hx),
        add_neg_self hG (w_elem hMne hG.2.1 hat.1 ha hr),
        zero_add hG (add_elem (w_elem hMne hG.2.1 hat.1 hr hx) (w_elem hMne hG.2.1 hat.1 hr hx))]
    rfl
  have hxb_xd : ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w x b) (BINOP_1.apply2 w x d) =
                Double G.toAddMagma (BINOP_1.apply2 w x s) := by
    have hsd : BINOP_1.apply2 w s d = ALGSTR_0.neg G (BINOP_1.apply2 w s b) := by
      rw [← hbs, th4 hMne hG hat hb hs]
    rw [← hat.2.2.2 x s b hx hs hb, ← hat.2.2.2 x s d hx hs hd, hsd,
        th10 hG.2.2.1 hG.1 (w_elem hMne hG.2.1 hat.1 hx hs) (w_elem hMne hG.2.1 hat.1 hs hb)
          (w_elem hMne hG.2.1 hat.1 hx hs) (neg_elem hG (w_elem hMne hG.2.1 hat.1 hs hb)),
        add_neg_self hG (w_elem hMne hG.2.1 hat.1 hs hb),
        hG.2.2.2.1 _ (add_elem (w_elem hMne hG.2.1 hat.1 hx hs) (w_elem hMne hG.2.1 hat.1 hx hs))]
    rfl
  -- Also w.(a, x) + w.(c, x) = w.(a, p) + w.(p, x) + w.(c, q) + w.(q, x)
  -- = w.(p, b) + w.(x, q) + w.(q, d) + w.(x, p) = (w.(x, p) + w.(p, b)) + (w.(x, q) + w.(q, d)) = w.(x, b) + w.(x, d)!
  have hqx : BINOP_1.apply2 w q x = BINOP_1.apply2 w x p := th5 hMne hG hat hp hx hx hq hpx |>.symm
  have heq : Double G.toAddMagma (BINOP_1.apply2 w r x) = Double G.toAddMagma (BINOP_1.apply2 w x s) := by
    rw [← hax_cx, ← hxb_xd, ← hat.2.2.2 a p x ha hp hx, ← hat.2.2.2 c q x hc hq hx,
        ← hat.2.2.2 x p b hx hp hb, ← hat.2.2.2 x q d hx hq hd, hap, hcq, hpx, hqx,
        th10 hG.2.2.1 hG.1 (w_elem hMne hG.2.1 hat.1 hp hb) (w_elem hMne hG.2.1 hat.1 hx hq)
          (w_elem hMne hG.2.1 hat.1 hq hd) (w_elem hMne hG.2.1 hat.1 hx hp),
        hG.1 _ _ (w_elem hMne hG.2.1 hat.1 hx hq) (w_elem hMne hG.2.1 hat.1 hx hp),
        th10 hG.2.2.1 hG.1 (w_elem hMne hG.2.1 hat.1 hp hb) (w_elem hMne hG.2.1 hat.1 hq hd)
          (w_elem hMne hG.2.1 hat.1 hx hp) (w_elem hMne hG.2.1 hat.1 hx hq),
        hG.1 _ _ (w_elem hMne hG.2.1 hat.1 hp hb) (w_elem hMne hG.2.1 hat.1 hx hp),
        hG.1 _ _ (w_elem hMne hG.2.1 hat.1 hq hd) (w_elem hMne hG.2.1 hat.1 hx hq)]
  have hrxs : BINOP_1.apply2 w r x = BINOP_1.apply2 w x s :=
    th17 hG hF (w_elem hMne hG.2.1 hat.1 hr hx) (w_elem hMne hG.2.1 hat.1 hx hs) heq
  exact ((hass r s x hr hs hx).mpr hrxs).symm

/-- Mizar MIDSP_2:20: w atlas ∧ associating (over Fanoian AbGroup G) → M is MidSp. -/
theorem th20 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hF : VECTSP_1.isFanoian G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w) :
    MIDSP_1.isMidSp M :=
  ⟨hMne, fun _ _ _ _ ha hb hc hd =>
    ⟨th1 hass ha,
     th8 hMne hG hat hass ha hb,
     th19 hMne hG hF hat hass ha hb hc hd,
     th9 hMne hG hat hass ha hb⟩⟩

/-- Mizar MIDSP_2 registration 4: vectgroup(M) is midpoint_operator. -/
theorem vectgroup_isMidpointOperator {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    isMidpointOperator (MIDSP_1.vectgroup hM) := by
  have hMne := hM.1
  have hGne := MIDSP_1.setvect_nonempty hM
  rcases XBOOLE_0.th7 hMne with ⟨p, hp⟩
  constructor
  · intro u hu
    have huS : u ∈ MIDSP_1.setvect M := elem_mem hGne hu
    rcases MIDSP_1.th35 hM ((MIDSP_1.th48 hM).mpr huS) hp with ⟨q, hq, hupq⟩
    let r := MIDSP_1.mid M p q
    have hr : r ∈ M.carrier := MIDSP_1.mid_mem hMne hp hq
    have hvpr : MIDSP_1.vect M p r ∈ MIDSP_1.setvect M :=
      (MIDSP_1.th48 hM).mp (MIDSP_1.vect_isVector hp hr)
    refine ⟨MIDSP_1.vect M p r, mem_elem hvpr, ?_⟩
    unfold Double
    rw [(th15 hM).2.2 _ _ hvpr hvpr]
    exact (MIDSP_1.th42 hM hp hq).trans hupq.symm
  · intro u hu h2u
    have huS : u ∈ MIDSP_1.setvect M := elem_mem hGne hu
    rcases MIDSP_1.th35 hM ((MIDSP_1.th48 hM).mpr huS) hp with ⟨q, hq, hupq⟩
    rcases MIDSP_1.th35 hM ((MIDSP_1.th48 hM).mpr huS) hq with ⟨r, hr, huqr⟩
    have hadd : MIDSP_1.setvectAdd M (MIDSP_1.vect M p q) (MIDSP_1.vect M q r) = MIDSP_1.vect M p r :=
      MIDSP_1.th40 hM hp hq hr
    have hdouble : MIDSP_1.vect M p r = MIDSP_1.ID M := by
      rw [← hadd, ← hupq, ← huqr, ← (th15 hM).2.2 u u huS huS]; exact h2u
    have hpr : p = r := MIDSP_1.th39 hM hp hp hr ((MIDSP_1.th38 hM hp).symm.trans hdouble.symm)
    have hpq_eq_qp : MIDSP_1.vect M p q = MIDSP_1.vect M q p := hupq.symm.trans (hpr ▸ huqr)
    have hmid : MIDSP_1.mid M p p = MIDSP_1.mid M q q := MIDSP_1.th37 hM hp hq hpq_eq_qp
    rw [(hM.2 p p p p hp hp hp hp).1, (hM.2 q q q q hq hq hq hq).1] at hmid
    rw [hupq, ← hmid]
    exact (MIDSP_1.th38 hM hp).symm

/-- Mizar MIDSP_2 registration 3: existence of a strict midpoint_operator AbGroup. -/
theorem midpointOperator_AbGroup_exists :
    ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAbGroup G ∧ isMidpointOperator G :=
  ⟨MIDSP_1.vectgroup MIDSP_1.Example_isMidSp,
   vectgroup_isAbGroup MIDSP_1.Example_isMidSp,
   vectgroup_isMidpointOperator MIDSP_1.Example_isMidSp⟩

/-- Mizar MIDSP_2:def 7: vector(p, q) = vect(p, q) as element of vectgroup(M). -/
noncomputable def vector (M : MIDSP_1.MidStr.{u}) (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  MIDSP_1.vect M p q

/-- Mizar MIDSP_2:def 8: vect(M) : M × M → vectgroup(M). -/
noncomputable def vectFn (M : MIDSP_1.MidStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product M.carrier M.carrier)
    (fun p => MIDSP_1.vect M (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem vectFn_spec {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    FUNCT_2.isFunctionOf (vectFn M) (ZFMISC_1.product M.carrier M.carrier) (MIDSP_1.vectgroup hM).carrier ∧
    ∀ p q, p ∈ M.carrier → q ∈ M.carrier → BINOP_1.apply2 (vectFn M) p q = MIDSP_1.vect M p q := by
  let fn := vectFn M
  have ⟨hfn, hdom, happ⟩ : FUNCT_1.isFunction fn ∧ RELAT_1.dom fn = ZFMISC_1.product M.carrier M.carrier ∧
      ∀ z, z ∈ ZFMISC_1.product M.carrier M.carrier →
        FUNCT_1.apply fn z = MIDSP_1.vect M (XTUPLE_0.fst z) (XTUPLE_0.snd z) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product M.carrier M.carrier)
      (fun p => MIDSP_1.vect M (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hrng : RELAT_1.rng fn ⊆ MIDSP_1.setvect M := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rcases (ZFMISC_1.def2 M.carrier M.carrier z).mp hz with ⟨a, b, ha, hb, rfl⟩
    rw [happ _ hz, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact (MIDSP_1.th48 hM).mp (MIDSP_1.vect_isVector ha hb)
  refine ⟨FUNCT_2.functionOf_of hfn hdom hrng, fun p q hp hq => ?_⟩
  have hz : TARSKI.pair p q ∈ ZFMISC_1.product M.carrier M.carrier := (ZFMISC_1.th87).mpr ⟨hp, hq⟩
  have h := happ (TARSKI.pair p q) hz
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h
  exact h

/-- Mizar MIDSP_2:21: vect(M) is_atlas_of M, vectgroup(M). -/
theorem th21 {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    isAtlasOf (vectFn M) M.carrier (MIDSP_1.vectgroup hM) := by
  have ⟨hfn, happ⟩ := vectFn_spec hM
  have hGne := MIDSP_1.setvect_nonempty hM
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro a x ha hx
    have hxS : x ∈ MIDSP_1.setvect M := elem_mem hGne hx
    rcases MIDSP_1.th35 hM ((MIDSP_1.th48 hM).mpr hxS) ha with ⟨b, hb, hxab⟩
    exact ⟨b, hb, (happ a b ha hb).trans hxab.symm⟩
  · intro a b c ha hb hc heq
    rw [happ a b ha hb, happ a c ha hc] at heq
    exact MIDSP_1.th39 hM ha hb hc heq
  · intro a b c ha hb hc
    rw [happ a b ha hb, happ b c hb hc, happ a c ha hc]
    have hab : MIDSP_1.vect M a b ∈ MIDSP_1.setvect M := (MIDSP_1.th48 hM).mp (MIDSP_1.vect_isVector ha hb)
    have hbc : MIDSP_1.vect M b c ∈ MIDSP_1.setvect M := (MIDSP_1.th48 hM).mp (MIDSP_1.vect_isVector hb hc)
    rw [(th15 hM).2.2 _ _ hab hbc]
    exact MIDSP_1.th40 hM ha hb hc

/-- Mizar MIDSP_2:22: vect(p, q) = vect(r, s) ↔ p @ s = q @ r. -/
theorem th22 {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) {p q r s : TarskiSet.{u}}
    (hp : p ∈ M.carrier) (hq : q ∈ M.carrier) (hr : r ∈ M.carrier) (hs : s ∈ M.carrier) :
    MIDSP_1.vect M p q = MIDSP_1.vect M r s ↔ MIDSP_1.mid M p s = MIDSP_1.mid M q r :=
  ⟨fun h => MIDSP_1.th37 hM hp hq h,
   fun h => MIDSP_1.th36 hM hp hq hr hs (MIDSP_1.th19 h)⟩

/-- Mizar MIDSP_2:23: p @ q = r ↔ vect(p, r) = vect(r, q). -/
theorem th23 {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) {p q r : TarskiSet.{u}}
    (hp : p ∈ M.carrier) (hq : q ∈ M.carrier) (hr : r ∈ M.carrier) :
    MIDSP_1.mid M p q = r ↔ MIDSP_1.vect M p r = MIDSP_1.vect M r q := by
  rw [th22 hM hp hr hr hq, (hM.2 r r r r hr hr hr hr).1]

/-- Mizar MIDSP_2 registration 5: vect(M) is associating. (Note: Th24 is canceled in MML.) -/
theorem vectFn_isAssociating {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    isAssociating M (vectFn M) := by
  intro p q r hp hq hr
  rw [(vectFn_spec hM).2 p r hp hr, (vectFn_spec hM).2 r q hr hq]
  exact th23 hM hp hq hr

-- ============================================================================
-- Midpoint Operation @(w), MidSp.w, Representation Theorem (Def9..Def11, Th25..Th27)
-- ============================================================================

/-- Mizar MIDSP_2:def 9: @(w), the midpoint BinOp on S induced by an atlas w over a midpoint_operator AbGroup G. -/
theorem midOp_exists {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) :
    ∃ op, BINOP_1.isBinOp op S ∧
      ∀ a b, a ∈ S → b ∈ S →
        BINOP_1.apply2 w a (BINOP_1.apply2 op a b) = BINOP_1.apply2 w (BINOP_1.apply2 op a b) b := by
  let f : TarskiSet.{u} → TarskiSet.{u} := fun p =>
    atlasPoint w S G (XTUPLE_0.fst p) (Half G (BINOP_1.apply2 w (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product S S) f with ⟨op, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng op ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rcases (ZFMISC_1.def2 S S z).mp hz with ⟨a, b, ha, hb, rfl⟩
    rw [happ _ hz]; dsimp only [f]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hwab := w_elem hS hG.2.1 hat.1 ha hb
    exact (atlasPoint_spec hat ha (Half_spec hM hwab).1).1
  refine ⟨op, FUNCT_2.functionOf_of hfn hdom hrng, fun a b ha hb => ?_⟩
  have hz : TARSKI.pair a b ∈ ZFMISC_1.product S S := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
  have hop : BINOP_1.apply2 op a b = atlasPoint w S G a (Half G (BINOP_1.apply2 w a b)) := by
    change FUNCT_1.apply op (TARSKI.pair a b) = _
    rw [happ _ hz]; dsimp only [f]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  rw [hop]
  have hwab := w_elem hS hG.2.1 hat.1 ha hb
  have ⟨hhE, hhD⟩ := Half_spec hM hwab
  let c := atlasPoint w S G a (Half G (BINOP_1.apply2 w a b))
  have ⟨hcS, hcw⟩ : c ∈ S ∧ BINOP_1.apply2 w a c = Half G (BINOP_1.apply2 w a b) := atlasPoint_spec hat ha hhE
  have hsum : ALGSTR_0.add G.toAddMagma (Half G (BINOP_1.apply2 w a b)) (BINOP_1.apply2 w c b) =
              ALGSTR_0.add G.toAddMagma (Half G (BINOP_1.apply2 w a b)) (Half G (BINOP_1.apply2 w a b)) := by
    calc ALGSTR_0.add G.toAddMagma (Half G (BINOP_1.apply2 w a b)) (BINOP_1.apply2 w c b)
        = ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a c) (BINOP_1.apply2 w c b) := by rw [hcw]
      _ = BINOP_1.apply2 w a b := hat.2.2.2 a c b ha hcS hb
      _ = Double G.toAddMagma (Half G (BINOP_1.apply2 w a b)) := hhD.symm
  show BINOP_1.apply2 w a c = BINOP_1.apply2 w c b
  rw [hcw]
  exact (add_left_cancel hG hhE (w_elem hS hG.2.1 hat.1 hcS hb) hhE hsum).symm

noncomputable def midOp {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) : TarskiSet.{u} :=
  Classical.choose (midOp_exists hS hG hM hat)

theorem midOp_spec {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) :
    BINOP_1.isBinOp (midOp hS hG hM hat) S ∧
    ∀ a b, a ∈ S → b ∈ S →
      BINOP_1.apply2 w a (BINOP_1.apply2 (midOp hS hG hM hat) a b) =
      BINOP_1.apply2 w (BINOP_1.apply2 (midOp hS hG hM hat) a b) b :=
  Classical.choose_spec (midOp_exists hS hG hM hat)

/-- Mizar MIDSP_2:25: @(w).(a, b) = c ↔ w.(a, c) = w.(c, b). -/
theorem th25 {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a b c : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    BINOP_1.apply2 (midOp hS hG hM hat) a b = c ↔ BINOP_1.apply2 w a c = BINOP_1.apply2 w c b := by
  have ⟨hbin, hprop⟩ := midOp_spec hS hG hM hat
  let m := BINOP_1.apply2 (midOp hS hG hM hat) a b
  have hmS : m ∈ S := elem_mem hS (BINOP_1.apply2_isElement hS hS hbin (mem_elem ha) (mem_elem hb))
  constructor
  · rintro rfl; exact hprop a b ha hb
  · intro hwc
    have hdm : Double G.toAddMagma (BINOP_1.apply2 w a m) = BINOP_1.apply2 w a b :=
      (congrArg (ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a m)) (hprop a b ha hb)).trans (hat.2.2.2 a m b ha hmS hb)
    have hdc : Double G.toAddMagma (BINOP_1.apply2 w a c) = BINOP_1.apply2 w a b :=
      (congrArg (ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a c)) hwc).trans (hat.2.2.2 a c b ha hc hb)
    have hwa : BINOP_1.apply2 w a m = BINOP_1.apply2 w a c :=
      th17 hG (midpointOperator_isFanoian hM) (w_elem hS hG.2.1 hat.1 ha hmS) (w_elem hS hG.2.1 hat.1 ha hc) (hdm.trans hdc.symm)
    exact hat.2.2.1 a m c ha hmS hc hwa

/-- Mizar MIDSP_2:def 10 & def 11: MidSp.w = MidStr(# S, @(w) #) and Atlas(w) = w. -/
noncomputable def MidSpOf {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) : MIDSP_1.MidStr.{u} where
  carrier := S
  MIDPOINT := midOp hS hG hM hat
  MIDPOINT_binOp := (midOp_spec hS hG hM hat).1

/-- Mizar MIDSP_2:26: Atlas(w) is associating on MidSp.w. -/
theorem th26 {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) :
    isAssociating (MidSpOf hS hG hM hat) w :=
  fun _ _ _ ha hb hc => th25 hS hG hM hat ha hb hc

/-- Mizar MIDSP_2 registration 6 & 7: MidSp.w is a non empty MidSp. -/
theorem MidSpOf_isMidSp {S : TarskiSet.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w : TarskiSet.{u}}
    (hS : S ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G) (hM : isMidpointOperator G)
    (hat : isAtlasOf w S G) :
    MIDSP_1.isMidSp (MidSpOf hS hG hM hat) :=
  th20 hS hG (midpointOperator_isFanoian hM) hat (th26 hS hG hM hat)

/-- Mizar MIDSP_2:27: M is MidSp ↔ ∃ G (midpoint_operator AbGroup), ∃ w, w is_atlas_of M, G ∧ w is associating. -/
theorem th27 {M : MIDSP_1.MidStr.{u}} (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) :
    MIDSP_1.isMidSp M ↔
      ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAbGroup G ∧ isMidpointOperator G ∧
        ∃ w, isAtlasOf w M.carrier G ∧ isAssociating M w := by
  constructor
  · intro hM
    exact ⟨MIDSP_1.vectgroup hM, vectgroup_isAbGroup hM, vectgroup_isMidpointOperator hM,
           vectFn M, th21 hM, vectFn_isAssociating hM⟩
  · rintro ⟨G, hG, hMo, w, hat, hass⟩
    exact th20 hMne hG (midpointOperator_isFanoian hMo) hat hass

-- ============================================================================
-- AtlasStr, ATLAS of M, and Atlas Identities (Def12..Def16, Th28..Th34)
-- ============================================================================

/-- Mizar MIDSP_2 struct AtlasStr over M. -/
structure AtlasStr (M : MIDSP_1.MidStr.{u}) where
  algebra : ALGSTR_0.AddLoopStr.{u}
  fn : TarskiSet.{u}
  fn_isFunctionOf : FUNCT_2.isFunctionOf fn (ZFMISC_1.product M.carrier M.carrier) algebra.carrier

/-- Mizar MIDSP_2:def 12: W is ATLAS-like (ATLAS of M). -/
def isAtlasLike {M : MIDSP_1.MidStr.{u}} (W : AtlasStr M) : Prop :=
  VECTSP_1.isAbGroup W.algebra ∧ isMidpointOperator W.algebra ∧
  isAssociating M W.fn ∧ isAtlasOf W.fn M.carrier W.algebra

/-- Mizar MIDSP_2 registration 8: existence of an ATLAS-like AtlasStr over any MidSp M. -/
theorem atlas_exists {M : MIDSP_1.MidStr.{u}} (hM : MIDSP_1.isMidSp M) :
    ∃ W : AtlasStr M, isAtlasLike W :=
  ⟨{ algebra := MIDSP_1.vectgroup hM
     fn := vectFn M
     fn_isFunctionOf := (vectFn_spec hM).1 },
   vectgroup_isAbGroup hM, vectgroup_isMidpointOperator hM, vectFn_isAssociating hM, th21 hM⟩

/-- Mizar MIDSP_2:def 13: W.(a, b). -/
noncomputable def atlasVal {M : MIDSP_1.MidStr.{u}} (W : AtlasStr M) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 W.fn a b

/-- Mizar MIDSP_2:def 14: (a, x).W. -/
noncomputable def atlasPt {M : MIDSP_1.MidStr.{u}} (W : AtlasStr M) (a x : TarskiSet.{u}) : TarskiSet.{u} :=
  atlasPoint W.fn M.carrier W.algebra a x

/-- Mizar MIDSP_2:def 15: 0.W = 0.(W.algebra). -/
noncomputable def atlasZero {M : MIDSP_1.MidStr.{u}} (W : AtlasStr M) : TarskiSet.{u} :=
  STRUCT_0.zero W.algebra.toZeroStr

/-- Mizar MIDSP_2:28: a @ c = b1 @ b2 ↔ w.(a, c) = w.(a, b1) + w.(a, b2). -/
theorem th28 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a c b1 b2 : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) (hb1 : b1 ∈ M.carrier) (hb2 : b2 ∈ M.carrier) :
    MIDSP_1.mid M a c = MIDSP_1.mid M b1 b2 ↔
    BINOP_1.apply2 w a c = ALGSTR_0.add G.toAddMagma (BINOP_1.apply2 w a b1) (BINOP_1.apply2 w a b2) := by
  rw [th13 hMne hG hat hass ha hc hb1 hb2]
  constructor
  · intro h
    rw [← hat.2.2.2 a b1 c ha hb1 hc, ← h]
  · intro h
    rw [← hat.2.2.2 a b1 c ha hb1 hc] at h
    exact (add_left_cancel hG (w_elem hMne hG.2.1 hat.1 ha hb1)
      (w_elem hMne hG.2.1 hat.1 hb1 hc) (w_elem hMne hG.2.1 hat.1 ha hb2) h).symm

/-- Mizar MIDSP_2:29: a @ c = b ↔ w.(a, c) = Double w.(a, b). -/
theorem th29 {M : MIDSP_1.MidStr.{u}} {G : ALGSTR_0.AddLoopStr.{u}} {w a b c : TarskiSet.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hG : VECTSP_1.isAbGroup G)
    (hat : isAtlasOf w M.carrier G) (hass : isAssociating M w)
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    MIDSP_1.mid M a c = b ↔ BINOP_1.apply2 w a c = Double G.toAddMagma (BINOP_1.apply2 w a b) := by
  have hbb : MIDSP_1.mid M b b = b := th1 hass hb
  have h28 := th28 hMne hG hat hass ha hc hb hb
  rw [hbb] at h28
  exact h28

/-- Mizar MIDSP_2:30: for ATLAS W of M, a @ c = b1 @ b2 ↔ W.(a, c) = W.(a, b1) + W.(a, b2). -/
theorem th30 {M : MIDSP_1.MidStr.{u}} {W : AtlasStr M} (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hW : isAtlasLike W) {a c b1 b2 : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier) (hb1 : b1 ∈ M.carrier) (hb2 : b2 ∈ M.carrier) :
    MIDSP_1.mid M a c = MIDSP_1.mid M b1 b2 ↔
    atlasVal W a c = ALGSTR_0.add W.algebra.toAddMagma (atlasVal W a b1) (atlasVal W a b2) :=
  th28 hMne hW.1 hW.2.2.2 hW.2.2.1 ha hc hb1 hb2

/-- Mizar MIDSP_2:31: for ATLAS W of M, a @ c = b ↔ W.(a, c) = Double W.(a, b). -/
theorem th31 {M : MIDSP_1.MidStr.{u}} {W : AtlasStr M} (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hW : isAtlasLike W) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    MIDSP_1.mid M a c = b ↔ atlasVal W a c = Double W.algebra.toAddMagma (atlasVal W a b) :=
  th29 hMne hW.1 hW.2.2.2 hW.2.2.1 ha hb hc

/-- Mizar MIDSP_2:32: atlas axioms for ATLAS W of M. -/
theorem th32 {M : MIDSP_1.MidStr.{u}} {W : AtlasStr M} (hW : isAtlasLike W) :
    (∀ a x, a ∈ M.carrier → STRUCT_0.isElement x W.algebra.toOneSorted → ∃ b, b ∈ M.carrier ∧ atlasVal W a b = x) ∧
    (∀ a b c, a ∈ M.carrier → b ∈ M.carrier → c ∈ M.carrier → atlasVal W a b = atlasVal W a c → b = c) ∧
    (∀ a b c, a ∈ M.carrier → b ∈ M.carrier → c ∈ M.carrier →
      ALGSTR_0.add W.algebra.toAddMagma (atlasVal W a b) (atlasVal W b c) = atlasVal W a c) :=
  ⟨hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2⟩

/-- Mizar MIDSP_2:33: summary of nine atlas properties for ATLAS W of M. -/
theorem th33 {M : MIDSP_1.MidStr.{u}} {W : AtlasStr M} (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hW : isAtlasLike W) {a b c d x : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier)
    (hx : STRUCT_0.isElement x W.algebra.toOneSorted) :
    atlasVal W a a = atlasZero W ∧
    (atlasVal W a b = atlasZero W → a = b) ∧
    atlasVal W a b = ALGSTR_0.neg W.algebra (atlasVal W b a) ∧
    (atlasVal W a b = atlasVal W c d → atlasVal W b a = atlasVal W d c) ∧
    (∃ e, e ∈ M.carrier ∧ atlasVal W e b = x) ∧
    (atlasVal W b a = atlasVal W c a → b = c) ∧
    (MIDSP_1.mid M a b = c ↔ atlasVal W a c = atlasVal W c b) ∧
    (MIDSP_1.mid M a b = MIDSP_1.mid M c d ↔ atlasVal W a d = atlasVal W c b) ∧
    (atlasVal W a b = x ↔ atlasPt W a x = b) :=
  ⟨th2 hMne hW.1 hW.2.2.2 ha,
   th3 hMne hW.1 hW.2.2.2 ha hb,
   th4 hMne hW.1 hW.2.2.2 ha hb,
   th5 hMne hW.1 hW.2.2.2 ha hb hc hd,
   th6 hMne hW.1 hW.2.2.2 hb hx,
   th7 hMne hW.1 hW.2.2.2 ha hb hc,
   hW.2.2.1 a b c ha hb hc,
   th13 hMne hW.1 hW.2.2.2 hW.2.2.1 ha hb hc hd,
   atlasPoint_unique hW.2.2.2 ha hb hx⟩

/-- Mizar MIDSP_2:34: (a, 0.W).W = a. -/
theorem th34 {M : MIDSP_1.MidStr.{u}} {W : AtlasStr M} (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hW : isAtlasLike W) {a : TarskiSet.{u}} (ha : a ∈ M.carrier) :
    atlasPt W a (atlasZero W) = a :=
  (atlasPoint_unique hW.2.2.2 ha ha W.algebra.zeroF_elem).mp (th2 hMne hW.1 hW.2.2.2 ha)

end MIDSP_2

end
