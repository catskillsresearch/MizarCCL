module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_5
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1

@[expose] public section

namespace MIDSP_1

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  VECTSP_1.elem_mem hne hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  VECTSP_1.mem_elem hx

private theorem num1_nonempty : CARD_1.num1 ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : CARD_1.num0 ∈ CARD_1.num1 := by
    rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
  exact (XBOOLE_0.empty_iff _).mp (h ▸ hm)

private theorem mem_num1_eq {x : TarskiSet.{u}} (hx : x ∈ CARD_1.num1) : x = CARD_1.num0 := by
  rw [CARD_1.th49] at hx
  exact (TARSKI.def1 _ _).mp hx

-- ============================================================================
-- PRELIMINARY: MidStr, midpoint operation, Example (Def 1 - Def 2 & Th1 - Th4)
-- ============================================================================

/-- Mizar `MIDSP_1:struct 1`: `MidStr (# carrier -> set, MIDPOINT -> BinOp of the carrier #)`. -/
structure MidStr.{u} extends STRUCT_0.OneSorted.{u} where
  MIDPOINT : TarskiSet.{u}
  MIDPOINT_binOp : BINOP_1.isBinOp MIDPOINT carrier

/-- Mizar `MIDSP_1:def 1`: `a @ b = (the MIDPOINT of MS).(a, b)`. -/
noncomputable def mid (MS : MidStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 MS.MIDPOINT a b

theorem mid_isElement (MS : MidStr.{u}) {a b : TarskiSet.{u}}
    (ha : SUBSET_1.isElement a MS.carrier) (hb : SUBSET_1.isElement b MS.carrier) :
    SUBSET_1.isElement (mid MS a b) MS.carrier :=
  BINOP_1.apply2_binop_isElement MS.MIDPOINT_binOp ha hb

theorem mid_mem {MS : MidStr.{u}} (hne : MS.carrier ≠ (∅ : TarskiSet.{u}))
    {a b : TarskiSet.{u}} (ha : a ∈ MS.carrier) (hb : b ∈ MS.carrier) :
    mid MS a b ∈ MS.carrier :=
  elem_mem hne (mid_isElement MS (mem_elem ha) (mem_elem hb))

/-- Mizar `MIDSP_1:def 2`: `Example = MidStr (# 1, op2 #)`. -/
noncomputable def Example : MidStr.{u} :=
  { carrier := CARD_1.num1
    MIDPOINT := FUNCT_5.op2
    MIDPOINT_binOp := FUNCT_5.op2_isBinOp }

theorem Example_nonempty : Example.carrier ≠ (∅ : TarskiSet.{u}) := num1_nonempty

/-- Mizar `MIDSP_1:1`: `the carrier of Example = 1`. -/
theorem th1 : Example.carrier = CARD_1.num1 := rfl

/-- Mizar `MIDSP_1:2`: `the MIDPOINT of Example = op2`. -/
theorem th2 : Example.MIDPOINT = FUNCT_5.op2 := rfl

/-- Mizar `MIDSP_1:3`: `a @ b = op2.(a, b)`. -/
theorem th3 (a b : TarskiSet.{u}) : mid Example a b = BINOP_1.apply2 FUNCT_5.op2 a b := rfl

/-- Mizar `MIDSP_1:4`: `Example` satisfies all four midpoint-algebra axioms. -/
theorem th4 {a b c d : TarskiSet.{u}}
    (ha : a ∈ Example.carrier) (hb : b ∈ Example.carrier)
    (hc : c ∈ Example.carrier) (hd : d ∈ Example.carrier) :
    mid Example a a = a ∧
    mid Example a b = mid Example b a ∧
    mid Example (mid Example a b) (mid Example c d) =
      mid Example (mid Example a c) (mid Example b d) ∧
    ∃ x, x ∈ Example.carrier ∧ mid Example x a = b := by
  have hm : ∀ u v, u ∈ Example.carrier → v ∈ Example.carrier → mid Example u v = CARD_1.num0 :=
    fun u v hu hv => mem_num1_eq (mid_mem Example_nonempty hu hv)
  have ha0 := mem_num1_eq ha
  have hb0 := mem_num1_eq hb
  refine ⟨(hm a a ha ha).trans ha0.symm,
    (hm a b ha hb).trans (hm b a hb ha).symm,
    (hm _ _ (mid_mem Example_nonempty ha hb) (mid_mem Example_nonempty hc hd)).trans
      (hm _ _ (mid_mem Example_nonempty ha hc) (mid_mem Example_nonempty hb hd)).symm,
    a, ha, (hm a a ha ha).trans hb0.symm⟩

-- ============================================================================
-- A. MIDPOINT ALGEBRAS (Def 3 & Th5 - Th9)
-- ============================================================================

/-- Mizar `MIDSP_1:def 3`: `IT is MidSp-like`. -/
def isMidSpLike (M : MidStr.{u}) : Prop :=
  ∀ a b c d, a ∈ M.carrier → b ∈ M.carrier → c ∈ M.carrier → d ∈ M.carrier →
    mid M a a = a ∧
    mid M a b = mid M b a ∧
    mid M (mid M a b) (mid M c d) = mid M (mid M a c) (mid M b d) ∧
    ∃ x, x ∈ M.carrier ∧ mid M x a = b

/-- Mizar `MIDSP_1:mode 1`: `MidSp` = `MidSp-like non empty MidStr`. -/
def isMidSp (M : MidStr.{u}) : Prop :=
  M.carrier ≠ (∅ : TarskiSet.{u}) ∧ isMidSpLike M

theorem Example_isMidSp : isMidSp Example.{u} :=
  ⟨Example_nonempty, fun _ _ _ _ ha hb hc hd => th4 ha hb hc hd⟩

private theorem mid_idem {M : MidStr.{u}} (hM : isMidSp M) {a : TarskiSet.{u}}
    (ha : a ∈ M.carrier) : mid M a a = a :=
  (hM.2 a a a a ha ha ha ha).1

private theorem mid_comm {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : mid M a b = mid M b a :=
  (hM.2 a b a a ha hb ha ha).2.1

private theorem mid_medial {M : MidStr.{u}} (hM : isMidSp M) {a b c d : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier) :
    mid M (mid M a b) (mid M c d) = mid M (mid M a c) (mid M b d) :=
  (hM.2 a b c d ha hb hc hd).2.2.1

private theorem mid_solv {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ∃ x, x ∈ M.carrier ∧ mid M x a = b :=
  (hM.2 a b a a ha hb ha ha).2.2.2

/-- Mizar `MIDSP_1:5`: `(a @ b) @ c = (a @ c) @ (b @ c)`. -/
theorem th5 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    mid M (mid M a b) c = mid M (mid M a c) (mid M b c) := by
  calc mid M (mid M a b) c = mid M (mid M a b) (mid M c c) := by rw [mid_idem hM hc]
    _ = mid M (mid M a c) (mid M b c) := mid_medial hM ha hb hc hc

/-- Mizar `MIDSP_1:6`: `a @ (b @ c) = (a @ b) @ (a @ c)`. -/
theorem th6 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    mid M a (mid M b c) = mid M (mid M a b) (mid M a c) := by
  calc mid M a (mid M b c) = mid M (mid M a a) (mid M b c) := by rw [mid_idem hM ha]
    _ = mid M (mid M a b) (mid M a c) := mid_medial hM ha ha hb hc

/-- Mizar `MIDSP_1:7`: `a @ b = a → a = b`. -/
theorem th7 {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (h : mid M a b = a) : a = b := by
  rcases mid_solv hM ha hb with ⟨x, hx, hxa⟩
  have hba : mid M b a = a := (mid_comm hM hb ha).trans h
  have h1 : b = a := calc
    b = mid M b b := (mid_idem hM hb).symm
    _ = mid M (mid M x a) b := by rw [hxa]
    _ = mid M (mid M x b) (mid M a b) := th5 hM hx ha hb
    _ = mid M (mid M x b) a := by rw [h]
    _ = mid M (mid M x a) (mid M b a) := th5 hM hx hb ha
    _ = a := by rw [hxa, hba, hba]
  exact h1.symm

/-- Mizar `MIDSP_1:8`: `x @ a = x' @ a → x = x'` (right cancellation). -/
theorem th8 {M : MidStr.{u}} (hM : isMidSp M) {x x' a : TarskiSet.{u}}
    (hx : x ∈ M.carrier) (hx' : x' ∈ M.carrier) (ha : a ∈ M.carrier)
    (h : mid M x a = mid M x' a) : x = x' := by
  rcases mid_solv hM ha hx with ⟨y, hy, hya⟩
  have h1 : x = mid M x (mid M x x') := calc
    x = mid M x x := (mid_idem hM hx).symm
    _ = mid M x (mid M y a) := by rw [hya]
    _ = mid M (mid M x y) (mid M x a) := th6 hM hx hy ha
    _ = mid M (mid M x y) (mid M x' a) := by rw [h]
    _ = mid M (mid M x x') (mid M y a) := mid_medial hM hx hy hx' ha
    _ = mid M (mid M x x') x := by rw [hya]
    _ = mid M x (mid M x x') := mid_comm hM (mid_mem hM.1 hx hx') hx
  have h2 : x = mid M x x' := th7 hM hx (mid_mem hM.1 hx hx') h1.symm
  exact th7 hM hx hx' h2.symm

/-- Mizar `MIDSP_1:9`: `a @ x = a @ x' → x = x'` (left cancellation). -/
theorem th9 {M : MidStr.{u}} (hM : isMidSp M) {a x x' : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hx : x ∈ M.carrier) (hx' : x' ∈ M.carrier)
    (h : mid M a x = mid M a x') : x = x' := by
  rw [mid_comm hM ha hx, mid_comm hM ha hx'] at h
  exact th8 hM hx hx' ha h

-- ============================================================================
-- B. CONGRUENCE RELATION (Def 4 & Th10 - Th18)
-- ============================================================================

/-- Mizar `MIDSP_1:def 4`: `a, b @@ c, d ↔ a @ d = b @ c`. -/
def cong (M : MidStr.{u}) (a b c d : TarskiSet.{u}) : Prop :=
  mid M a d = mid M b c

/-- Mizar `MIDSP_1:10`: `a, a @@ b, b`. -/
theorem th10 {M : MidStr.{u}} (_hM : isMidSp M) {a b : TarskiSet.{u}}
    (_ha : a ∈ M.carrier) (_hb : b ∈ M.carrier) : cong M a a b b :=
  rfl

/-- Mizar `MIDSP_1:11`: `a, b @@ c, d → c, d @@ a, b`. -/
theorem th11 {M : MidStr.{u}} (hM : isMidSp M) {a b c d : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier)
    (h : cong M a b c d) : cong M c d a b := by
  unfold cong at h ⊢
  rw [mid_comm hM hc hb, ← h, mid_comm hM ha hd]

/-- Mizar `MIDSP_1:12`: `a, a @@ b, c → b = c`. -/
theorem th12 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (h : cong M a a b c) : b = c :=
  (th9 hM ha hc hb h).symm

/-- Mizar `MIDSP_1:13`: `a, b @@ c, c → a = b`. -/
theorem th13 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (h : cong M a b c c) : a = b :=
  th12 hM hc ha hb (th11 hM ha hb hc hc h)

/-- Mizar `MIDSP_1:14`: `a, b @@ a, b`. -/
theorem th14 {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : cong M a b a b :=
  mid_comm hM ha hb

/-- Mizar `MIDSP_1:15`: `∃ d, a, b @@ c, d`. -/
theorem th15 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    ∃ d, d ∈ M.carrier ∧ cong M a b c d := by
  rcases mid_solv hM ha (mid_mem hM.1 hb hc) with ⟨d, hd, hda⟩
  exact ⟨d, hd, (mid_comm hM ha hd).trans hda⟩

/-- Mizar `MIDSP_1:16`: `a, b @@ c, d ∧ a, b @@ c, d' → d = d'`. -/
theorem th16 {M : MidStr.{u}} (hM : isMidSp M) {a b c d d' : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hd : d ∈ M.carrier) (hd' : d' ∈ M.carrier)
    (h1 : cong M a b c d) (h2 : cong M a b c d') : d = d' :=
  th9 hM ha hd hd' (h1.trans h2.symm)

/-- Mizar `MIDSP_1:17`: `x, y @@ a, b ∧ x, y @@ c, d → a, b @@ c, d`. -/
theorem th17 {M : MidStr.{u}} (hM : isMidSp M) {x y a b c d : TarskiSet.{u}}
    (hx : x ∈ M.carrier) (hy : y ∈ M.carrier) (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier)
    (h1 : cong M x y a b) (h2 : cong M x y c d) : cong M a b c d := by
  unfold cong at h1 h2 ⊢
  have h : mid M (mid M x y) (mid M a d) = mid M (mid M x y) (mid M b c) := calc
    mid M (mid M x y) (mid M a d) = mid M (mid M x y) (mid M d a) := by rw [mid_comm hM ha hd]
    _ = mid M (mid M x d) (mid M y a) := mid_medial hM hx hy hd ha
    _ = mid M (mid M y c) (mid M x b) := by rw [h2, ← h1]
    _ = mid M (mid M x b) (mid M y c) := mid_comm hM (mid_mem hM.1 hy hc) (mid_mem hM.1 hx hb)
    _ = mid M (mid M x y) (mid M b c) := mid_medial hM hx hb hy hc
  exact th9 hM (mid_mem hM.1 hx hy) (mid_mem hM.1 ha hd) (mid_mem hM.1 hb hc) h

/-- Mizar `MIDSP_1:18`: `a, b @@ a', b' ∧ b, c @@ b', c' → a, c @@ a', c'`. -/
theorem th18 {M : MidStr.{u}} (hM : isMidSp M) {a b c a' b' c' : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (ha' : a' ∈ M.carrier) (hb' : b' ∈ M.carrier) (hc' : c' ∈ M.carrier)
    (h1 : cong M a b a' b') (h2 : cong M b c b' c') : cong M a c a' c' := by
  unfold cong at h1 h2 ⊢
  have h : mid M (mid M a c') (mid M b b') = mid M (mid M c a') (mid M b b') := calc
    mid M (mid M a c') (mid M b b') = mid M (mid M a b') (mid M c' b) := by
      rw [mid_comm hM hb hb', mid_medial hM ha hc' hb' hb]
    _ = mid M (mid M b a') (mid M b' c) := by
      rw [h1, mid_comm hM hc' hb, h2, mid_comm hM hc hb']
    _ = mid M (mid M a' b) (mid M c b') := by
      rw [mid_comm hM hb ha', mid_comm hM hb' hc]
    _ = mid M (mid M a' c) (mid M b b') := mid_medial hM ha' hb hc hb'
    _ = mid M (mid M c a') (mid M b b') := by rw [mid_comm hM ha' hc]
  exact th8 hM (mid_mem hM.1 ha hc') (mid_mem hM.1 hc ha') (mid_mem hM.1 hb hb') h

-- ============================================================================
-- C. BOUND-VECTORS (Def 5 & Th19 - Th25)
-- ============================================================================

/-- Mizar `MIDSP_1:def 5`: `p ## q ↔ p`1, p`2 @@ q`1, q`2`. -/
def bvEq (M : MidStr.{u}) (p q : TarskiSet.{u}) : Prop :=
  cong M (XTUPLE_0.fst p) (XTUPLE_0.snd p) (XTUPLE_0.fst q) (XTUPLE_0.snd q)

private theorem pair_mem_fst {A p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A A) : XTUPLE_0.fst p ∈ A := by
  rcases (ZFMISC_1.def2 A A p).mp hp with ⟨a, b, ha, _, rfl⟩
  rw [XTUPLE_0.fst_pair]; exact ha

private theorem pair_mem_snd {A p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A A) : XTUPLE_0.snd p ∈ A := by
  rcases (ZFMISC_1.def2 A A p).mp hp with ⟨a, b, _, hb, rfl⟩
  rw [XTUPLE_0.snd_pair]; exact hb

theorem bvEq_refl {M : MidStr.{u}} (hM : isMidSp M) {p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier) : bvEq M p p :=
  th14 hM (pair_mem_fst hp) (pair_mem_snd hp)

theorem bvEq_symm {M : MidStr.{u}} (hM : isMidSp M) {p q : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (h : bvEq M p q) : bvEq M q p :=
  th11 hM (pair_mem_fst hp) (pair_mem_snd hp) (pair_mem_fst hq) (pair_mem_snd hq) h

/-- Mizar `MIDSP_1:19`: `a, b @@ c, d → [a, b] ## [c, d]`. -/
theorem th19 {M : MidStr.{u}} {a b c d : TarskiSet.{u}}
    (h : cong M a b c d) : bvEq M (TARSKI.pair a b) (TARSKI.pair c d) := by
  unfold bvEq
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact h

/-- Mizar `MIDSP_1:20`: `[a, b] ## [c, d] → a, b @@ c, d`. -/
theorem th20 {M : MidStr.{u}} {a b c d : TarskiSet.{u}}
    (h : bvEq M (TARSKI.pair a b) (TARSKI.pair c d)) : cong M a b c d := by
  unfold bvEq at h
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h
  exact h

/-- Mizar `MIDSP_1:21`: `p ## q ∧ p ## r → q ## r`. -/
theorem th21 {M : MidStr.{u}} (hM : isMidSp M) {p q r : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (hr : r ∈ ZFMISC_1.product M.carrier M.carrier)
    (h1 : bvEq M p q) (h2 : bvEq M p r) : bvEq M q r :=
  th17 hM (pair_mem_fst hp) (pair_mem_snd hp) (pair_mem_fst hq) (pair_mem_snd hq)
    (pair_mem_fst hr) (pair_mem_snd hr) h1 h2

/-- Mizar `MIDSP_1:22`: `p ## r ∧ q ## r → p ## q`. -/
theorem th22 {M : MidStr.{u}} (hM : isMidSp M) {p q r : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (hr : r ∈ ZFMISC_1.product M.carrier M.carrier)
    (h1 : bvEq M p r) (h2 : bvEq M q r) : bvEq M p q :=
  th21 hM hr hp hq (bvEq_symm hM hp hr h1) (bvEq_symm hM hq hr h2)

/-- Mizar `MIDSP_1:23`: `p ## q ∧ q ## r → p ## r`. -/
theorem th23 {M : MidStr.{u}} (hM : isMidSp M) {p q r : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (hr : r ∈ ZFMISC_1.product M.carrier M.carrier)
    (h1 : bvEq M p q) (h2 : bvEq M q r) : bvEq M p r :=
  th21 hM hq hp hr (bvEq_symm hM hp hq h1) h2

/-- Mizar `MIDSP_1:24`: `p ## q → (r ## p ↔ r ## q)`. -/
theorem th24 {M : MidStr.{u}} (hM : isMidSp M) {p q r : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (hr : r ∈ ZFMISC_1.product M.carrier M.carrier)
    (h : bvEq M p q) : bvEq M r p ↔ bvEq M r q :=
  ⟨fun h1 => th23 hM hr hp hq h1 h, fun h2 => th22 hM hr hp hq h2 h⟩

-- ============================================================================
-- D. (FREE) VECTORS (Def 6 - Def 9 & Th25 - Th33)
-- ============================================================================

/-- Mizar `MIDSP_1:def 6`: `p~ = { q ∈ [:M, M:] : q ## p }`. -/
noncomputable def equivClass (M : MidStr.{u}) (p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product M.carrier M.carrier)
    (fun q => bvEq M q p))

theorem equivClass_mem {M : MidStr.{u}} {p q : TarskiSet.{u}} :
    q ∈ equivClass M p ↔ q ∈ ZFMISC_1.product M.carrier M.carrier ∧ bvEq M q p := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product M.carrier M.carrier) (fun q => bvEq M q p))
  unfold equivClass
  exact hspec q

/-- Mizar `MIDSP_1:25`: `p~` is a non-empty subset of `[:M, M:]`. -/
theorem th25 {M : MidStr.{u}} (hM : isMidSp M) {p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier) :
    equivClass M p ≠ (∅ : TarskiSet.{u}) ∧
    equivClass M p ⊆ ZFMISC_1.product M.carrier M.carrier :=
  ⟨fun h => (XBOOLE_0.empty_iff _).mp (h ▸ equivClass_mem.mpr ⟨hp, bvEq_refl hM hp⟩),
   fun _ hq => (equivClass_mem.mp hq).1⟩

/-- Mizar `MIDSP_1:26`: `r ∈ p~ ↔ r ## p` (for `r ∈ [:M, M:]`). -/
theorem th26 {M : MidStr.{u}} {p r : TarskiSet.{u}}
    (hr : r ∈ ZFMISC_1.product M.carrier M.carrier) :
    r ∈ equivClass M p ↔ bvEq M r p :=
  ⟨fun h => (equivClass_mem.mp h).2, fun h => equivClass_mem.mpr ⟨hr, h⟩⟩

/-- Mizar `MIDSP_1:27`: `p ## q → p~ = q~`. -/
theorem th27 {M : MidStr.{u}} (hM : isMidSp M) {p q : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (hq : q ∈ ZFMISC_1.product M.carrier M.carrier)
    (h : bvEq M p q) : equivClass M p = equivClass M q := by
  apply TARSKI.extensionality; intro r
  rw [equivClass_mem, equivClass_mem]
  exact ⟨fun ⟨hr, hrp⟩ => ⟨hr, (th24 hM hp hq hr h).mp hrp⟩,
         fun ⟨hr, hrq⟩ => ⟨hr, (th24 hM hp hq hr h).mpr hrq⟩⟩

/-- Mizar `MIDSP_1:30`: `p ∈ p~`. -/
theorem th30 {M : MidStr.{u}} (hM : isMidSp M) {p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier) : p ∈ equivClass M p :=
  equivClass_mem.mpr ⟨hp, bvEq_refl hM hp⟩

/-- Mizar `MIDSP_1:28`: `p~ = q~ → p ## q`. -/
theorem th28 {M : MidStr.{u}} (hM : isMidSp M) {p q : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier)
    (h : equivClass M p = equivClass M q) : bvEq M p q :=
  (equivClass_mem.mp (h ▸ th30 hM hp)).2

/-- Mizar `MIDSP_1:29`: `[a, b]~ = [c, d]~ → a @ d = b @ c`. -/
theorem th29 {M : MidStr.{u}} (hM : isMidSp M) {a b c d : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (h : equivClass M (TARSKI.pair a b) = equivClass M (TARSKI.pair c d)) :
    mid M a d = mid M b c :=
  th20 (th28 hM ((ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩) h)

/-- Mizar `MIDSP_1:def 7` (mode `Vector of M`): `∃ p ∈ [:M, M:], u = p~`. -/
def isVector (M : MidStr.{u}) (u : TarskiSet.{u}) : Prop :=
  ∃ p, p ∈ ZFMISC_1.product M.carrier M.carrier ∧ u = equivClass M p

theorem equivClass_isVector {M : MidStr.{u}} {p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product M.carrier M.carrier) : isVector M (equivClass M p) :=
  ⟨p, hp, rfl⟩

/-- Mizar `MIDSP_1:31`: `∃ u, isVector M u ∧ ∀ p ∈ [:M, M:], p ∈ u ↔ p`1 = p`2`. -/
theorem th31 {M : MidStr.{u}} (hM : isMidSp M) :
    ∃ u, isVector M u ∧ ∀ p, p ∈ ZFMISC_1.product M.carrier M.carrier →
      (p ∈ u ↔ XTUPLE_0.fst p = XTUPLE_0.snd p) := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  have hpa : TARSKI.pair a a ∈ ZFMISC_1.product M.carrier M.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨a, a, ha, ha, rfl⟩
  refine ⟨equivClass M (TARSKI.pair a a), equivClass_isVector hpa, fun p hp => ?_⟩
  rw [th26 hp]
  unfold bvEq
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => th13 hM (pair_mem_fst hp) (pair_mem_snd hp) ha h,
         fun h => h ▸ th10 hM (pair_mem_fst hp) ha⟩

/-- Mizar `MIDSP_1:def 8`: `ID(M) = { p ∈ [:M, M:] : p`1 = p`2 }` (zero vector). -/
noncomputable def ID (M : MidStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product M.carrier M.carrier)
    (fun p => XTUPLE_0.fst p = XTUPLE_0.snd p))

theorem ID_mem {M : MidStr.{u}} {p : TarskiSet.{u}} :
    p ∈ ID M ↔ p ∈ ZFMISC_1.product M.carrier M.carrier ∧ XTUPLE_0.fst p = XTUPLE_0.snd p := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product M.carrier M.carrier) (fun p => XTUPLE_0.fst p = XTUPLE_0.snd p))
  unfold ID
  exact hspec p

/-- Mizar `MIDSP_1:32`: `ID(M) = [b, b]~`. -/
theorem th32 {M : MidStr.{u}} (hM : isMidSp M) {b : TarskiSet.{u}} (hb : b ∈ M.carrier) :
    ID M = equivClass M (TARSKI.pair b b) := by
  apply TARSKI.extensionality; intro p
  rw [ID_mem, equivClass_mem]
  constructor
  · rintro ⟨hp, h12⟩
    refine ⟨hp, ?_⟩
    unfold bvEq
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, h12]
    exact th10 hM (pair_mem_snd hp) hb
  · rintro ⟨hp, hbv⟩
    unfold bvEq at hbv
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hbv
    exact ⟨hp, th13 hM (pair_mem_fst hp) (pair_mem_snd hp) hb hbv⟩

theorem ID_isVector {M : MidStr.{u}} (hM : isMidSp M) : isVector M (ID M) := by
  rcases XBOOLE_0.th7 hM.1 with ⟨b, hb⟩
  exact ⟨TARSKI.pair b b, (ZFMISC_1.def2 _ _ _).mpr ⟨b, b, hb, hb, rfl⟩, th32 hM hb⟩

/-- Mizar `MIDSP_1:33`: well-definedness (uniqueness) of free-vector addition. -/
theorem th33 {M : MidStr.{u}} (hM : isMidSp M) {u v w w' : TarskiSet.{u}}
    (h1 : ∃ p q, p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
      u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
      w = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q)))
    (h2 : ∃ p q, p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
      u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
      w' = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q))) :
    w = w' := by
  rcases h1 with ⟨p, q, hp, hq, hu1, hv1, hpq1, rfl⟩
  rcases h2 with ⟨p', q', hp', hq', hu2, hv2, hpq2, rfl⟩
  have hpp : bvEq M p p' := th28 hM hp (hu1.symm.trans hu2)
  have hqq : bvEq M q q' := th28 hM hq (hv1.symm.trans hv2)
  have hcong : cong M (XTUPLE_0.fst p) (XTUPLE_0.snd q) (XTUPLE_0.fst p') (XTUPLE_0.snd q') := by
    have hq1 : cong M (XTUPLE_0.snd p) (XTUPLE_0.snd q) (XTUPLE_0.snd p') (XTUPLE_0.snd q') := by
      rw [hpq1, hpq2]; exact hqq
    exact th18 hM (pair_mem_fst hp) (pair_mem_snd hp) (pair_mem_snd hq)
      (pair_mem_fst hp') (pair_mem_snd hp') (pair_mem_snd hq') hpp hq1
  exact th27 hM
    ((ZFMISC_1.def2 _ _ _).mpr ⟨_, _, pair_mem_fst hp, pair_mem_snd hq, rfl⟩)
    ((ZFMISC_1.def2 _ _ _).mpr ⟨_, _, pair_mem_fst hp', pair_mem_snd hq', rfl⟩)
    (th19 hcong)

/-- Mizar `MIDSP_1:34`: `∃ b ∈ M, u = [a, b]~`. -/
theorem th34 {M : MidStr.{u}} (hM : isMidSp M) {u a : TarskiSet.{u}}
    (hu : isVector M u) (ha : a ∈ M.carrier) :
    ∃ b, b ∈ M.carrier ∧ u = equivClass M (TARSKI.pair a b) := by
  rcases hu with ⟨p, hp, rfl⟩
  rcases th15 hM (pair_mem_fst hp) (pair_mem_snd hp) ha with ⟨b, hb, hcong⟩
  have hab : TARSKI.pair a b ∈ ZFMISC_1.product M.carrier M.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩
  have hbv : bvEq M p (TARSKI.pair a b) := by
    unfold bvEq; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hcong
  exact ⟨b, hb, th27 hM hp hab hbv⟩

private theorem vecAdd_exists {M : MidStr.{u}} (hM : isMidSp M) {u v : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) :
    ∃ w, ∃ p q, p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
      u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
      w = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q)) := by
  rcases hu with ⟨p, hp, rfl⟩
  rcases th34 hM hv (pair_mem_snd hp) with ⟨c, hc, hvEq⟩
  let q := TARSKI.pair (XTUPLE_0.snd p) c
  have hq : q ∈ ZFMISC_1.product M.carrier M.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨_, _, pair_mem_snd hp, hc, rfl⟩
  exact ⟨equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q)),
    p, q, hp, hq, rfl, hvEq, (XTUPLE_0.fst_pair _ _).symm, rfl⟩

/-- Mizar `MIDSP_1:def 9`: free-vector addition `u + v`. -/
noncomputable def vecAdd (M : MidStr.{u}) (u v : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable (∃ w, ∃ p q,
    p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
    u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
    w = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q)))
  if h : ∃ w, ∃ p q,
    p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
    u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
    w = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q))
  then Classical.choose h
  else (∅ : TarskiSet.{u})

theorem vecAdd_spec {M : MidStr.{u}} (hM : isMidSp M) {u v : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) :
    ∃ p q, p ∈ ZFMISC_1.product M.carrier M.carrier ∧ q ∈ ZFMISC_1.product M.carrier M.carrier ∧
      u = equivClass M p ∧ v = equivClass M q ∧ XTUPLE_0.snd p = XTUPLE_0.fst q ∧
      vecAdd M u v = equivClass M (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q)) := by
  have hex := vecAdd_exists hM hu hv
  unfold vecAdd
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem vecAdd_isVector {M : MidStr.{u}} (hM : isMidSp M) {u v : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) : isVector M (vecAdd M u v) := by
  rcases vecAdd_spec hM hu hv with ⟨p, q, hp, hq, _, _, _, heq⟩
  exact ⟨TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd q),
    (ZFMISC_1.def2 _ _ _).mpr ⟨_, _, pair_mem_fst hp, pair_mem_snd hq, rfl⟩, heq⟩

-- ============================================================================
-- E. ATLAS (Def 10 & Th35 - Th40)
-- ============================================================================

/-- Mizar `MIDSP_1:def 10`: `vect(a, b) = [a, b]~`. -/
noncomputable def vect (M : MidStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  equivClass M (TARSKI.pair a b)

theorem vect_isVector {M : MidStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : isVector M (vect M a b) :=
  equivClass_isVector ((ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩)

/-- Mizar `MIDSP_1:35`: `∃ b ∈ M, u = vect(a, b)`. -/
theorem th35 {M : MidStr.{u}} (hM : isMidSp M) {u a : TarskiSet.{u}}
    (hu : isVector M u) (ha : a ∈ M.carrier) : ∃ b, b ∈ M.carrier ∧ u = vect M a b :=
  th34 hM hu ha

/-- Mizar `MIDSP_1:36`: `[a, b] ## [c, d] → vect(a, b) = vect(c, d)`. -/
theorem th36 {M : MidStr.{u}} (hM : isMidSp M) {a b c d : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier)
    (h : bvEq M (TARSKI.pair a b) (TARSKI.pair c d)) : vect M a b = vect M c d :=
  th27 hM ((ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩)
    ((ZFMISC_1.def2 _ _ _).mpr ⟨c, d, hc, hd, rfl⟩) h

/-- Mizar `MIDSP_1:37`: `vect(a, b) = vect(c, d) → a @ d = b @ c`. -/
theorem th37 {M : MidStr.{u}} (hM : isMidSp M) {a b c d : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier)
    (h : vect M a b = vect M c d) : mid M a d = mid M b c :=
  th29 hM ha hb h

/-- Mizar `MIDSP_1:38`: `ID(M) = vect(b, b)`. -/
theorem th38 {M : MidStr.{u}} (hM : isMidSp M) {b : TarskiSet.{u}} (hb : b ∈ M.carrier) :
    ID M = vect M b b :=
  th32 hM hb

/-- Mizar `MIDSP_1:39`: `vect(a, b) = vect(a, c) → b = c`. -/
theorem th39 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier)
    (h : vect M a b = vect M a c) : b = c :=
  th16 hM ha hb hc (th14 hM ha hb) (th37 hM ha hb h)

/-- Mizar `MIDSP_1:40`: `vect(a, b) + vect(b, c) = vect(a, c)`. -/
theorem th40 {M : MidStr.{u}} (hM : isMidSp M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    vecAdd M (vect M a b) (vect M b c) = vect M a c := by
  have hab := (ZFMISC_1.def2 M.carrier M.carrier (TARSKI.pair a b)).mpr ⟨a, b, ha, hb, rfl⟩
  have hbc := (ZFMISC_1.def2 M.carrier M.carrier (TARSKI.pair b c)).mpr ⟨b, c, hb, hc, rfl⟩
  exact th33 hM (vecAdd_spec hM (vect_isVector ha hb) (vect_isVector hb hc))
    ⟨TARSKI.pair a b, TARSKI.pair b c, hab, hbc, rfl, rfl,
     by rw [XTUPLE_0.snd_pair, XTUPLE_0.fst_pair],
     by unfold vect; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩

-- ============================================================================
-- F. VECTOR GROUPS (Def 11 - Def 17 & Th41 - Th56)
-- ============================================================================

/-- Mizar `MIDSP_1:41`: `[a, a @ b] ## [a @ b, b]`. -/
theorem th41 {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    bvEq M (TARSKI.pair a (mid M a b)) (TARSKI.pair (mid M a b) b) :=
  th19 (mid_idem hM (mid_mem hM.1 ha hb)).symm

/-- Mizar `MIDSP_1:42`: `vect(a, a @ b) + vect(a, a @ b) = vect(a, b)`. -/
theorem th42 {M : MidStr.{u}} (hM : isMidSp M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    vecAdd M (vect M a (mid M a b)) (vect M a (mid M a b)) = vect M a b := by
  have hm := mid_mem hM.1 ha hb
  have heq : vect M a (mid M a b) = vect M (mid M a b) b := th36 hM ha hm hm hb (th41 hM ha hb)
  calc vecAdd M (vect M a (mid M a b)) (vect M a (mid M a b))
      = vecAdd M (vect M a (mid M a b)) (vect M (mid M a b) b) := by rw [← heq]
    _ = vect M a b := th40 hM ha hm hb

/-- Mizar `MIDSP_1:43`: `(u + v) + w = u + (v + w)`. -/
theorem th43 {M : MidStr.{u}} (hM : isMidSp M) {u v w : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) (hw : isVector M w) :
    vecAdd M (vecAdd M u v) w = vecAdd M u (vecAdd M v w) := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  rcases th35 hM hu ha with ⟨b, hb, rfl⟩
  rcases th35 hM hv hb with ⟨c, hc, rfl⟩
  rcases th35 hM hw hc with ⟨d, hd, rfl⟩
  rw [th40 hM ha hb hc, th40 hM ha hc hd, th40 hM hb hc hd, th40 hM ha hb hd]

/-- Mizar `MIDSP_1:44`: `u + ID(M) = u`. -/
theorem th44 {M : MidStr.{u}} (hM : isMidSp M) {u : TarskiSet.{u}} (hu : isVector M u) :
    vecAdd M u (ID M) = u := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  rcases th35 hM hu ha with ⟨b, hb, rfl⟩
  rw [th38 hM hb, th40 hM ha hb hb]

/-- Mizar `MIDSP_1:45`: `∃ v, isVector M v ∧ u + v = ID(M)`. -/
theorem th45 {M : MidStr.{u}} (hM : isMidSp M) {u : TarskiSet.{u}} (hu : isVector M u) :
    ∃ v, isVector M v ∧ vecAdd M u v = ID M := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  rcases th35 hM hu ha with ⟨b, hb, rfl⟩
  exact ⟨vect M b a, vect_isVector hb ha, (th40 hM ha hb ha).trans (th38 hM ha).symm⟩

/-- Mizar `MIDSP_1:46`: `u + v = v + u`. -/
theorem th46 {M : MidStr.{u}} (hM : isMidSp M) {u v : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) : vecAdd M u v = vecAdd M v u := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  rcases th35 hM hu ha with ⟨b, hb, rfl⟩
  rcases th35 hM hv hb with ⟨c, hc, rfl⟩
  rcases th35 hM (vect_isVector hb hc) ha with ⟨d, hd, hbc_ad⟩
  have h1 : mid M b d = mid M c a := th37 hM hb hc hbc_ad
  have h2 : cong M a b d c := by
    unfold cong
    rw [mid_comm hM ha hc, ← h1]
  have hab_dc : vect M a b = vect M d c := th36 hM ha hb hd hc (th19 h2)
  rw [th40 hM ha hb hc, hbc_ad, hab_dc, th40 hM ha hd hc]

/-- Mizar `MIDSP_1:47`: `u + v = u + w → v = w`. -/
theorem th47 {M : MidStr.{u}} (hM : isMidSp M) {u v w : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) (hw : isVector M w)
    (h : vecAdd M u v = vecAdd M u w) : v = w := by
  rcases XBOOLE_0.th7 hM.1 with ⟨a, ha⟩
  rcases th35 hM hu ha with ⟨b, hb, rfl⟩
  rcases th35 hM hv hb with ⟨c, hc, rfl⟩
  rcases th35 hM hw hb with ⟨d, hd, rfl⟩
  rw [th40 hM ha hb hc, th40 hM ha hb hd] at h
  have hcd : c = d := th39 hM ha hc hd h
  rw [hcd]

/-- Mizar `MIDSP_1:def 11`: `-u` (additive inverse of a free vector). -/
noncomputable def vecNeg (M : MidStr.{u}) (u : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable (∃ v, isVector M v ∧ vecAdd M u v = ID M)
  if h : ∃ v, isVector M v ∧ vecAdd M u v = ID M then Classical.choose h else (∅ : TarskiSet.{u})

theorem vecNeg_spec {M : MidStr.{u}} (hM : isMidSp M) {u : TarskiSet.{u}} (hu : isVector M u) :
    isVector M (vecNeg M u) ∧ vecAdd M u (vecNeg M u) = ID M := by
  have hex := th45 hM hu
  unfold vecNeg
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem vecNeg_unique {M : MidStr.{u}} (hM : isMidSp M) {u v : TarskiSet.{u}}
    (hu : isVector M u) (hv : isVector M v) (h : vecAdd M u v = ID M) : v = vecNeg M u :=
  th47 hM hu hv (vecNeg_spec hM hu).1 (h.trans (vecNeg_spec hM hu).2.symm)

/-- Mizar `MIDSP_1:def 12`: `setvect(M) = { X ⊆ [:M, M:] : X is Vector of M }`. -/
noncomputable def setvect (M : MidStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.bool (ZFMISC_1.product M.carrier M.carrier))
    (fun X => isVector M X))

/-- Mizar `MIDSP_1:48`: `x is Vector of M ↔ x ∈ setvect(M)`. -/
theorem th48 {M : MidStr.{u}} (hM : isMidSp M) {x : TarskiSet.{u}} :
    isVector M x ↔ x ∈ setvect M := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.bool (ZFMISC_1.product M.carrier M.carrier))
    (fun X => isVector M X))
  unfold setvect
  rw [hspec x]
  refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
  rcases hx with ⟨p, hp, rfl⟩
  exact (ZFMISC_1.def1 _ _).mpr (th25 hM hp).2

theorem setvect_nonempty {M : MidStr.{u}} (hM : isMidSp M) :
    setvect M ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (th48 hM).mp (ID_isVector hM))

/-- Mizar `MIDSP_1:def 13`: addition on elements of `setvect(M)` (same operation as `vecAdd`). -/
noncomputable def setvectAdd (M : MidStr.{u}) (u1 v1 : TarskiSet.{u}) : TarskiSet.{u} :=
  vecAdd M u1 v1

theorem setvectAdd_mem {M : MidStr.{u}} (hM : isMidSp M) {u1 v1 : TarskiSet.{u}}
    (hu : u1 ∈ setvect M) (hv : v1 ∈ setvect M) : setvectAdd M u1 v1 ∈ setvect M :=
  (th48 hM).mp (vecAdd_isVector hM ((th48 hM).mpr hu) ((th48 hM).mpr hv))

/-- Mizar `MIDSP_1:49`: `u1 + v1 = v1 + u1` on `setvect(M)`. -/
theorem th49 {M : MidStr.{u}} (hM : isMidSp M) {u1 v1 : TarskiSet.{u}}
    (hu : u1 ∈ setvect M) (hv : v1 ∈ setvect M) :
    setvectAdd M u1 v1 = setvectAdd M v1 u1 :=
  th46 hM ((th48 hM).mpr hu) ((th48 hM).mpr hv)

/-- Mizar `MIDSP_1:50`: `(u1 + v1) + w1 = u1 + (v1 + w1)` on `setvect(M)`. -/
theorem th50 {M : MidStr.{u}} (hM : isMidSp M) {u1 v1 w1 : TarskiSet.{u}}
    (hu : u1 ∈ setvect M) (hv : v1 ∈ setvect M) (hw : w1 ∈ setvect M) :
    setvectAdd M (setvectAdd M u1 v1) w1 = setvectAdd M u1 (setvectAdd M v1 w1) :=
  th43 hM ((th48 hM).mpr hu) ((th48 hM).mpr hv) ((th48 hM).mpr hw)

theorem addvect_exists {M : MidStr.{u}} (hM : isMidSp M) :
    ∃ f, BINOP_1.isBinOp f (setvect M) ∧
      ∀ u1 v1, u1 ∈ setvect M → v1 ∈ setvect M →
        BINOP_1.apply2 f u1 v1 = setvectAdd M u1 v1 := by
  let S := setvect M
  let F : TarskiSet.{u} → TarskiSet.{u} := fun p => setvectAdd M (XTUPLE_0.fst p) (XTUPLE_0.snd p)
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product S S) F with ⟨f, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng f ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rw [happ p hp]
    exact setvectAdd_mem hM (pair_mem_fst hp) (pair_mem_snd hp)
  have hbin : BINOP_1.isBinOp f S := FUNCT_2.functionOf_of hfn hdom hrng
  refine ⟨f, hbin, fun u1 v1 hu hv => ?_⟩
  have hp : TARSKI.pair u1 v1 ∈ ZFMISC_1.product S S :=
    (ZFMISC_1.def2 S S _).mpr ⟨u1, v1, hu, hv, rfl⟩
  change FUNCT_1.apply f (TARSKI.pair u1 v1) = _
  rw [happ _ hp]
  show setvectAdd M (XTUPLE_0.fst (TARSKI.pair u1 v1)) (XTUPLE_0.snd (TARSKI.pair u1 v1)) = _
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `MIDSP_1:def 14`: `addvect(M)` as a `BinOp of setvect(M)`. -/
noncomputable def addvect {M : MidStr.{u}} (hM : isMidSp M) : TarskiSet.{u} :=
  Classical.choose (addvect_exists hM)

theorem addvect_isBinOp {M : MidStr.{u}} (hM : isMidSp M) :
    BINOP_1.isBinOp (addvect hM) (setvect M) :=
  (Classical.choose_spec (addvect_exists hM)).1

theorem addvect_apply {M : MidStr.{u}} (hM : isMidSp M) {u1 v1 : TarskiSet.{u}}
    (hu : u1 ∈ setvect M) (hv : v1 ∈ setvect M) :
    BINOP_1.apply2 (addvect hM) u1 v1 = setvectAdd M u1 v1 :=
  (Classical.choose_spec (addvect_exists hM)).2 u1 v1 hu hv

/-- Mizar `MIDSP_1:51`: `∀ W ∈ setvect(M), ∃ T ∈ setvect(M), W + T = ID(M)`. -/
theorem th51 {M : MidStr.{u}} (hM : isMidSp M) {W : TarskiSet.{u}} (hW : W ∈ setvect M) :
    ∃ T, T ∈ setvect M ∧ setvectAdd M W T = ID M := by
  rcases th45 hM ((th48 hM).mpr hW) with ⟨T, hT, hWT⟩
  exact ⟨T, (th48 hM).mp hT, hWT⟩

/-- Mizar `MIDSP_1:52`: `W + W1 = ID(M) ∧ W + W2 = ID(M) → W1 = W2`. -/
theorem th52 {M : MidStr.{u}} (hM : isMidSp M) {W W1 W2 : TarskiSet.{u}}
    (hW : W ∈ setvect M) (hW1 : W1 ∈ setvect M) (hW2 : W2 ∈ setvect M)
    (h1 : setvectAdd M W W1 = ID M) (h2 : setvectAdd M W W2 = ID M) : W1 = W2 :=
  th47 hM ((th48 hM).mpr hW) ((th48 hM).mpr hW1) ((th48 hM).mpr hW2) (h1.trans h2.symm)

theorem complvect_exists {M : MidStr.{u}} (hM : isMidSp M) :
    ∃ f, BINOP_1.isUnOp f (setvect M) ∧
      ∀ W, W ∈ setvect M → setvectAdd M W (FUNCT_1.apply f W) = ID M := by
  let S := setvect M
  rcases FUNCT_1.sch_Lambda S (fun W => vecNeg M W) with ⟨f, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng f ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨W, hW, rfl⟩
    rw [hdom] at hW
    rw [happ W hW]
    exact (th48 hM).mp (vecNeg_spec hM ((th48 hM).mpr hW)).1
  have hun : BINOP_1.isUnOp f S := FUNCT_2.functionOf_of hfn hdom hrng
  refine ⟨f, hun, fun W hW => ?_⟩
  rw [happ W hW]
  exact (vecNeg_spec hM ((th48 hM).mpr hW)).2

/-- Mizar `MIDSP_1:def 15`: `complvect(M)` as a `UnOp of setvect(M)`. -/
noncomputable def complvect {M : MidStr.{u}} (hM : isMidSp M) : TarskiSet.{u} :=
  Classical.choose (complvect_exists hM)

theorem complvect_isUnOp {M : MidStr.{u}} (hM : isMidSp M) :
    BINOP_1.isUnOp (complvect hM) (setvect M) :=
  (Classical.choose_spec (complvect_exists hM)).1

theorem complvect_apply {M : MidStr.{u}} (hM : isMidSp M) {W : TarskiSet.{u}}
    (hW : W ∈ setvect M) : setvectAdd M W (FUNCT_1.apply (complvect hM) W) = ID M :=
  (Classical.choose_spec (complvect_exists hM)).2 W hW

/-- Mizar `MIDSP_1:def 16`: `zerovect(M) = ID(M)`. -/
noncomputable def zerovect (M : MidStr.{u}) : TarskiSet.{u} :=
  ID M

theorem zerovect_isElement {M : MidStr.{u}} (hM : isMidSp M) :
    SUBSET_1.isElement (zerovect M) (setvect M) :=
  mem_elem ((th48 hM).mp (ID_isVector hM))

/-- Mizar `MIDSP_1:def 17`: `vectgroup(M) = addLoopStr (# setvect(M), addvect(M), zerovect(M) #)`. -/
noncomputable def vectgroup {M : MidStr.{u}} (hM : isMidSp M) : ALGSTR_0.AddLoopStr.{u} :=
  { carrier := setvect M
    ZeroF := zerovect M
    zeroF_elem := zerovect_isElement hM
    addF := addvect hM
    addF_binOp := addvect_isBinOp hM }

/-- Mizar `MIDSP_1:53`: `the carrier of vectgroup(M) = setvect(M)`. -/
theorem th53 {M : MidStr.{u}} (hM : isMidSp M) : (vectgroup hM).carrier = setvect M := rfl

/-- Mizar `MIDSP_1:54`: `the addF of vectgroup(M) = addvect(M)`. -/
theorem th54 {M : MidStr.{u}} (hM : isMidSp M) : (vectgroup hM).addF = addvect hM := rfl

/-- Mizar `MIDSP_1:55`: `0.(vectgroup M) = zerovect M`. -/
theorem th55 {M : MidStr.{u}} (hM : isMidSp M) :
    STRUCT_0.zero (vectgroup hM).toZeroStr = zerovect M := rfl

/-- Mizar `MIDSP_1:56`: `vectgroup(M)` is add-associative, right_zeroed, right_complementable, and Abelian. -/
theorem th56 {M : MidStr.{u}} (hM : isMidSp M) :
    RLVECT_1.isAddAssociative (vectgroup hM).toAddMagma ∧
    RLVECT_1.isRightZeroed (vectgroup hM) ∧
    ALGSTR_0.isRightComplementable (vectgroup hM) ∧
    RLVECT_1.isAbelian (vectgroup hM).toAddMagma := by
  have hne := setvect_nonempty hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hx hy hz
    have hx' := elem_mem hne hx
    have hy' := elem_mem hne hy
    have hz' := elem_mem hne hz
    change BINOP_1.apply2 (addvect hM) (BINOP_1.apply2 (addvect hM) x y) z =
           BINOP_1.apply2 (addvect hM) x (BINOP_1.apply2 (addvect hM) y z)
    rw [addvect_apply hM hx' hy', addvect_apply hM hy' hz',
        addvect_apply hM (setvectAdd_mem hM hx' hy') hz',
        addvect_apply hM hx' (setvectAdd_mem hM hy' hz'),
        th50 hM hx' hy' hz']
  · intro x hx
    have hx' := elem_mem hne hx
    have h0' : zerovect M ∈ setvect M := (th48 hM).mp (ID_isVector hM)
    change BINOP_1.apply2 (addvect hM) x (zerovect M) = x
    rw [addvect_apply hM hx' h0']
    exact th44 hM ((th48 hM).mpr hx')
  · intro x hx
    have hx' := elem_mem hne hx
    rcases th51 hM hx' with ⟨y, hy', hxy⟩
    refine ⟨y, mem_elem hy', ?_⟩
    change BINOP_1.apply2 (addvect hM) x y = zerovect M
    rw [addvect_apply hM hx' hy']
    exact hxy
  · intro x y hx hy
    have hx' := elem_mem hne hx
    have hy' := elem_mem hne hy
    change BINOP_1.apply2 (addvect hM) x y = BINOP_1.apply2 (addvect hM) y x
    rw [addvect_apply hM hx' hy', addvect_apply hM hy' hx', th49 hM hx' hy']

end MIDSP_1
