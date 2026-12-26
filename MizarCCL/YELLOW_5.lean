module

public import MizarCCL.WAYBEL_1

/-!
# Mizar YELLOW_5 — Miscellaneous Facts about Relation Structure

Translation of Mizar MML article YELLOW_5 (Agnieszka Julia Marasik).
-/

@[expose] public section

namespace YELLOW_5

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_1

/-! ## Introduction (Th1–Th10) -/

/-- YELLOW_5:1: a \/ a = a. -/
theorem th1 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) {a : TarskiSet.{u}} (haL : a ∈ L.carrier) :
    posetJoin L a a = a := by
  have hs := posetJoin_spec hS haL haL
  exact ha _ _ hs.1 haL (hs.2.2.2 a haL (hr a haL) (hr a haL)) hs.2.1

/-- YELLOW_5:2: a /\ a = a. -/
theorem th2 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) {a : TarskiSet.{u}} (haL : a ∈ L.carrier) :
    posetMeet L a a = a := by
  have hm := posetMeet_spec hI haL haL
  exact ha _ _ hm.1 haL hm.2.1 (hm.2.2.2 a haL (hr a haL) (hr a haL))

/-- YELLOW_5:3: a \/ b ≤ c → a ≤ c. -/
theorem th3 {L : RelStr.{u}} (ht : isTransitive L)
    (hS : withSuprema L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h : le L (posetJoin L a b) c) : le L a c := by
  have hs := posetJoin_spec hS haL hbL
  exact ht a _ c haL hs.1 hcL hs.2.1 h

/-- YELLOW_5:4: c ≤ a /\ b → c ≤ a. -/
theorem th4 {L : RelStr.{u}} (ht : isTransitive L)
    (hI : withInfima L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h : le L c (posetMeet L a b)) : le L c a := by
  have hm := posetMeet_spec hI haL hbL
  exact ht c _ a hcL hm.1 haL h hm.2.1

/-- YELLOW_5:5: a /\ b ≤ a \/ c. -/
theorem th5 {L : RelStr.{u}} (ht : isTransitive L)
    (hS : withSuprema L) (hI : withInfima L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier) :
    le L (posetMeet L a b) (posetJoin L a c) := by
  have hm := posetMeet_spec hI haL hbL
  have hs := posetJoin_spec hS haL hcL
  exact ht _ a _ hm.1 haL hs.1 hm.2.1 hs.2.1

/-- YELLOW_5:6: a ≤ b → a /\ c ≤ b /\ c. -/
theorem th6 {L : RelStr.{u}} (ht : isTransitive L)
    (hI : withInfima L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : le L a b) : le L (posetMeet L a c) (posetMeet L b c) := by
  have hmac := posetMeet_spec hI haL hcL
  have hmbc := posetMeet_spec hI hbL hcL
  exact hmbc.2.2.2 _ hmac.1 (ht _ a b hmac.1 haL hbL hmac.2.1 hab) hmac.2.2.1

/-- YELLOW_5:7: a ≤ b → a \/ c ≤ b \/ c. -/
theorem th7 {L : RelStr.{u}} (ht : isTransitive L)
    (hS : withSuprema L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : le L a b) : le L (posetJoin L a c) (posetJoin L b c) := by
  have hsac := posetJoin_spec hS haL hcL
  have hsbc := posetJoin_spec hS hbL hcL
  exact hsac.2.2.2 _ hsbc.1 (ht a b _ haL hbL hsbc.1 hab hsbc.2.1) hsbc.2.2.1

/-- YELLOW_5:8: a ≤ b → a \/ b = b. -/
theorem th8 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) {a b : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hab : le L a b) :
    posetJoin L a b = b := by
  have hs := posetJoin_spec hS haL hbL
  exact ha _ _ hs.1 hbL (hs.2.2.2 b hbL hab (hr b hbL)) hs.2.2.1

/-- YELLOW_5:9: a ≤ c ∧ b ≤ c → a \/ b ≤ c. -/
theorem th9 {L : RelStr.{u}} (hS : withSuprema L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hac : le L a c) (hbc : le L b c) : le L (posetJoin L a b) c :=
  (posetJoin_spec hS haL hbL).2.2.2 c hcL hac hbc

/-- YELLOW_5:10: b ≤ a → a /\ b = b. -/
theorem th10 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) {a b : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hba : le L b a) :
    posetMeet L a b = b := by
  have hm := posetMeet_spec hI haL hbL
  exact ha _ _ hm.1 hbL hm.2.2.1 (hm.2.2.2 b hbL hba (hr b hbL))

/-! ## Difference in Relation Structure (Th11–Th18, Def1–Def3) -/

/-- YELLOW_5:11: in a Boolean lattice, y is a complement of x iff y = 'not' x. -/
theorem th11 {L : RelStr.{u}} (hB : isBoolean L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    isComplementOf L y x ↔ y = neg L x := by
  have hH := Boolean_isHeyting hB
  have hP := hB.1.2.2
  have hdn := ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2
  have hnxM := WAYBEL_1.neg_mem hH hB.2.1.1 hx
  have hnxC := WAYBEL_1.th86 hB.2.1 hH hdn hx
  constructor
  · rintro ⟨hxyT, hxyB⟩
    have hbotM : Bottom L ∈ L.carrier :=
      (YELLOW_0.def9 (YELLOW_0.th42 hB.2.1.1 hP.2.2).1).1
    have htopM : Top L ∈ L.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th43 hB.2.1.2 hP.2.2).1).1
    have h1 : posetMeet L y (posetJoin L x (neg L x)) = y := by
      rw [hnxC.1]
      exact th10 hP.1 hP.2.2 hB.1.1 htopM hy (YELLOW_0.th45 hB.2.1.2 hP.2.2 hy) |>.symm ▸
        (LATTICE3.th15 hP.2.2 hB.1.1 hy htopM).trans
          (th10 hP.1 hP.2.2 hB.1.1 htopM hy (YELLOW_0.th45 hB.2.1.2 hP.2.2 hy))
    have h2 : posetMeet L (neg L x) (posetJoin L x y) = neg L x := by
      rw [hxyT]
      exact (LATTICE3.th15 hP.2.2 hB.1.1 hnxM htopM).trans
        (th10 hP.1 hP.2.2 hB.1.1 htopM hnxM (YELLOW_0.th45 hB.2.1.2 hP.2.2 hnxM))
    have h3 : posetMeet L y (neg L x) = y := by
      have hd := hB.2.2.1 y x (neg L x) hy hx hnxM
      rw [h1] at hd
      rw [LATTICE3.th15 hP.2.2 hB.1.1 hy hx, hxyB] at hd
      have hynxM := (posetMeet_spec hB.1.1 hy hnxM).1
      rw [th8 hP.1 hP.2.2 hB.1.2.1 hbotM hynxM (YELLOW_0.th44 hB.2.1.1 hP.2.2 hynxM)] at hd
      exact hd.symm
    have h4 : posetMeet L (neg L x) y = neg L x := by
      have hd := hB.2.2.1 (neg L x) x y hnxM hx hy
      rw [h2] at hd
      rw [LATTICE3.th15 hP.2.2 hB.1.1 hnxM hx, hnxC.2] at hd
      have hnxyM := (posetMeet_spec hB.1.1 hnxM hy).1
      rw [th8 hP.1 hP.2.2 hB.1.2.1 hbotM hnxyM (YELLOW_0.th44 hB.2.1.1 hP.2.2 hnxyM)] at hd
      exact hd.symm
    rw [← h3, LATTICE3.th15 hP.2.2 hB.1.1 hy hnxM, h4]
  · rintro rfl; exact hnxC

/-- YELLOW_5:def 1: difference a \ b = a /\ 'not' b. -/
noncomputable def diff (L : RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  posetMeet L a (neg L b)

/-- YELLOW_5:def 2: symmetric difference a \+\ b = (a \ b) \/ (b \ a). -/
noncomputable def symDiff (L : RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  posetJoin L (diff L a b) (diff L b a)

/-- Commutativity of symDiff. -/
theorem symDiff_comm {L : RelStr.{u}} (ha : isAntisymmetric L)
    (hS : withSuprema L) {a b : TarskiSet.{u}}
    (hab : diff L a b ∈ L.carrier) (hba : diff L b a ∈ L.carrier) :
    symDiff L a b = symDiff L b a :=
  LATTICE3.th13 ha hS hab hba

/-- YELLOW_5:def 3: a meets b iff a /\ b ≠ Bottom L. -/
def meets (L : RelStr.{u}) (a b : TarskiSet.{u}) : Prop :=
  posetMeet L a b ≠ Bottom L

/-- YELLOW_5 antonym: a misses b iff ¬ a meets b (i.e. a /\ b = Bottom L). -/
def misses (L : RelStr.{u}) (a b : TarskiSet.{u}) : Prop :=
  ¬ meets L a b

theorem misses_iff {L : RelStr.{u}} {a b : TarskiSet.{u}} :
    misses L a b ↔ posetMeet L a b = Bottom L :=
  Classical.not_not

/-- Symmetry of meets. -/
theorem meets_symm {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    {a b : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) :
    meets L a b → meets L b a := by
  intro h; unfold meets at *; rwa [LATTICE3.th15 ha hI hbL haL]

/-- YELLOW_5:12: a ≤ c → a \ b ≤ c. -/
theorem th12 {L : RelStr.{u}} (ht : isTransitive L) (hI : withInfima L)
    {a b c : TarskiSet.{u}} (haL : a ∈ L.carrier) (hnbL : neg L b ∈ L.carrier)
    (hcL : c ∈ L.carrier) (hac : le L a c) : le L (diff L a b) c := by
  have hm := posetMeet_spec hI haL hnbL
  exact ht _ a c hm.1 haL hcL hm.2.1 hac

/-- YELLOW_5:13: a ≤ b → a \ c ≤ b \ c. -/
theorem th13 {L : RelStr.{u}} (ht : isTransitive L) (hI : withInfima L)
    {a b c : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (hncL : neg L c ∈ L.carrier) (hab : le L a b) : le L (diff L a c) (diff L b c) :=
  th6 ht hI haL hbL hncL hab

/-- YELLOW_5:14: a \ b ≤ c ∧ b \ a ≤ c → a \+\ b ≤ c. -/
theorem th14 {L : RelStr.{u}} (hS : withSuprema L) {a b c : TarskiSet.{u}}
    (hab : diff L a b ∈ L.carrier) (hba : diff L b a ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h1 : le L (diff L a b) c) (h2 : le L (diff L b a) c) : le L (symDiff L a b) c :=
  th9 hS hab hba hcL h1 h2

/-- YELLOW_5:15: a meets a ↔ a ≠ Bottom L. -/
theorem th15 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) {a : TarskiSet.{u}} (haL : a ∈ L.carrier) :
    meets L a a ↔ a ≠ Bottom L := by
  unfold meets; rw [th2 hr ha hI haL]

/-- YELLOW_5:16: in a distributive lattice, (a /\ b) \/ (a /\ c) = a → a ≤ b \/ c. -/
theorem th16 {L : RelStr.{u}} (hI : withInfima L) (hS : withSuprema L)
    (hdist : isDistributive L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h : posetJoin L (posetMeet L a b) (posetMeet L a c) = a) :
    le L a (posetJoin L b c) := by
  rw [← hdist a b c haL hbL hcL] at h
  have hm := posetMeet_spec hI haL (posetJoin_spec hS hbL hcL).1
  rw [← h]; exact hm.2.2.1

/-- YELLOW_5:17: in a distributive lattice, a \/ (b /\ c) = (a \/ b) /\ (a \/ c). -/
theorem th17 {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) (hdist : isDistributive L)
    {a b c : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier) :
    posetJoin L a (posetMeet L b c) = posetMeet L (posetJoin L a b) (posetJoin L a c) := by
  have hP := hLat.2.2
  have hI := hLat.1
  have hS := hLat.2.1
  have hab := (posetJoin_spec hS haL hbL).1
  have hac := (posetJoin_spec hS haL hcL).1
  have hbc := (posetMeet_spec hI hbL hcL).1
  have h1 : posetMeet L (posetJoin L a b) (posetJoin L a c) =
      posetJoin L (posetMeet L (posetJoin L a b) a) (posetMeet L (posetJoin L a b) c) :=
    hdist _ a c hab haL hcL
  have h2 : posetMeet L (posetJoin L a b) a = a := by
    rw [LATTICE3.th15 hP.2.2 hI hab haL]
    exact LATTICE3.th18 hP.1 hP.2.2 hS hI haL hbL
  have h3 : posetMeet L (posetJoin L a b) c = posetJoin L (posetMeet L a c) (posetMeet L b c) := by
    rw [LATTICE3.th15 hP.2.2 hI hab hcL, hdist c a b hcL haL hbL,
        LATTICE3.th15 hP.2.2 hI hcL haL, LATTICE3.th15 hP.2.2 hI hcL hbL]
  rw [h1, h2, h3, ← LATTICE3.th14 hP.2.1 hP.2.2 hS haL (posetMeet_spec hI haL hcL).1 hbc]
  have h4 : posetJoin L a (posetMeet L a c) = a := by
    rw [LATTICE3.th13 hP.2.2 hS haL (posetMeet_spec hI haL hcL).1,
        LATTICE3.th15 hP.2.2 hI haL hcL]
    exact LATTICE3.th17 hP.1 hP.2.2 hS hI hcL haL
  rw [h4]

/-- YELLOW_5:18: in a distributive lattice, (a \/ b) \ c = (a \ c) \/ (b \ c). -/
theorem th18 {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) (hdist : isDistributive L)
    {a b c : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (hncL : neg L c ∈ L.carrier) :
    diff L (posetJoin L a b) c = posetJoin L (diff L a c) (diff L b c) := by
  have hP := hLat.2.2
  have hI := hLat.1
  have hab := (posetJoin_spec hLat.2.1 haL hbL).1
  unfold diff
  rw [LATTICE3.th15 hP.2.2 hI hab hncL, hdist _ a b hncL haL hbL,
      LATTICE3.th15 hP.2.2 hI hncL haL, LATTICE3.th15 hP.2.2 hI hncL hbL]

/-! ## Lower-bound in Relation Structure (Th19–Th32) -/

/-- YELLOW_5:19: a ≤ Bottom L → a = Bottom L. -/
theorem th19 {L : RelStr.{u}} (ha : isAntisymmetric L) (hlb : isLowerBounded L)
    {a : TarskiSet.{u}} (haL : a ∈ L.carrier) (h : le L a (Bottom L)) :
    a = Bottom L :=
  ha a (Bottom L) haL (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1 h (YELLOW_0.th44 hlb ha haL)

/-- YELLOW_5:20: a ≤ b ∧ a ≤ c ∧ b /\ c = Bottom L → a = Bottom L. -/
theorem th20 {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : le L a b) (hac : le L a c) (hbc : posetMeet L b c = Bottom L) :
    a = Bottom L := by
  have hle : le L a (Bottom L) := hbc ▸ (posetMeet_spec hI hbL hcL).2.2.2 a haL hab hac
  exact th19 ha hlb haL hle

/-- YELLOW_5:21: a \/ b = Bottom L → a = Bottom L ∧ b = Bottom L. -/
theorem th21 {L : RelStr.{u}} (ha : isAntisymmetric L) (hS : withSuprema L)
    (hlb : isLowerBounded L) {a b : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (h : posetJoin L a b = Bottom L) :
    a = Bottom L ∧ b = Bottom L := by
  have hs := posetJoin_spec hS haL hbL
  rw [h] at hs
  exact ⟨th19 ha hlb haL hs.2.1, th19 ha hlb hbL hs.2.2.1⟩

/-- YELLOW_5:22: a ≤ b ∧ b /\ c = Bottom L → a /\ c = Bottom L. -/
theorem th22 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : le L a b) (hbc : posetMeet L b c = Bottom L) :
    posetMeet L a c = Bottom L :=
  th19 ha hlb (posetMeet_spec hI haL hcL).1 (hbc ▸ th6 ht hI haL hbL hcL hab)

/-- YELLOW_5:23: Bottom L \ a = Bottom L. -/
theorem th23 {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    (hlb : isLowerBounded L) {a : TarskiSet.{u}} (hnaL : neg L a ∈ L.carrier) :
    diff L (Bottom L) a = Bottom L := by
  have hbotM : Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1
  have hm := posetMeet_spec hI hbotM hnaL
  exact th19 ha hlb hm.1 hm.2.1

/-- YELLOW_5:24: a meets b ∧ b ≤ c → a meets c. -/
theorem th24 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : meets L a b) (hbc : le L b c) : meets L a c := by
  intro hac
  apply hab
  rw [LATTICE3.th15 ha hI haL hbL]
  rw [LATTICE3.th15 ha hI haL hcL] at hac
  exact th22 ht ha hI hlb hbL hcL haL hbc hac

/-- YELLOW_5:25: a /\ Bottom L = Bottom L. -/
theorem th25 {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    (hlb : isLowerBounded L) {a : TarskiSet.{u}} (haL : a ∈ L.carrier) :
    posetMeet L a (Bottom L) = Bottom L := by
  have hbotM : Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1
  have hm := posetMeet_spec hI haL hbotM
  exact th19 ha hlb hm.1 hm.2.2.1

/-- YELLOW_5:26: a meets (b /\ c) → a meets b. -/
theorem th26 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h : meets L a (posetMeet L b c)) : meets L a b :=
  th24 ht ha hI hlb haL (posetMeet_spec hI hbL hcL).1 hbL h (posetMeet_spec hI hbL hcL).2.1

/-- YELLOW_5:27: a meets (b \ c) → a meets b. -/
theorem th27 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hncL : neg L c ∈ L.carrier)
    (h : meets L a (diff L b c)) : meets L a b :=
  th26 ht ha hI hlb haL hbL hncL h

/-- YELLOW_5:28: a misses Bottom L. -/
theorem th28 {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    (hlb : isLowerBounded L) {a : TarskiSet.{u}} (haL : a ∈ L.carrier) :
    misses L a (Bottom L) :=
  misses_iff.mpr (th25 ha hI hlb haL)

/-- YELLOW_5:29: a misses c ∧ b ≤ c → a misses b. -/
theorem th29 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hac : misses L a c) (hbc : le L b c) : misses L a b :=
  fun hab => hac (th24 ht ha hI hlb haL hbL hcL hab hbc)

/-- YELLOW_5:30: a misses b ∨ a misses c → a misses (b /\ c). -/
theorem th30 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (h : misses L a b ∨ misses L a c) : misses L a (posetMeet L b c) := by
  have hm := posetMeet_spec hI hbL hcL
  rcases h with hab | hac
  · exact th29 ht ha hI hlb haL hm.1 hbL hab hm.2.1
  · exact th29 ht ha hI hlb haL hm.1 hcL hac hm.2.2.1

/-- YELLOW_5:31: a ≤ b ∧ a ≤ c ∧ b misses c → a = Bottom L. -/
theorem th31 {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : le L a b) (hac : le L a c) (hbc : misses L b c) : a = Bottom L :=
  th20 ha hI hlb haL hbL hcL hab hac (misses_iff.mp hbc)

/-- YELLOW_5:32: a misses b → (a /\ c) misses (b /\ c). -/
theorem th32 {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hlb : isLowerBounded L) {a b c : TarskiSet.{u}}
    (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) (hcL : c ∈ L.carrier)
    (hab : misses L a b) : misses L (posetMeet L a c) (posetMeet L b c) := by
  have hmac := posetMeet_spec hI haL hcL
  have hmbc := posetMeet_spec hI hbL hcL
  have h1 : misses L a (posetMeet L b c) := th29 ht ha hI hlb haL hmbc.1 hbL hab hmbc.2.1
  have h2 : misses L (posetMeet L b c) a := fun h => h1 (meets_symm ha hI hmbc.1 haL h)
  have h3 : misses L (posetMeet L b c) (posetMeet L a c) :=
    th29 ht ha hI hlb hmbc.1 hmac.1 haL h2 hmac.2.1
  exact fun h => h3 (meets_symm ha hI hmac.1 hmbc.1 h)


/-! ## Boolean Lattice (Th33–Th69) -/

private theorem bool_bot_mem {L : RelStr.{u}} (hB : isBoolean L) : Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hB.2.1.1 hB.1.2.2.2.2).1).1

private theorem bool_top_mem {L : RelStr.{u}} (hB : isBoolean L) : Top L ∈ L.carrier :=
  (YELLOW_0.def10 (YELLOW_0.th43 hB.2.1.2 hB.1.2.2.2.2).1).1

private theorem bool_neg_mem {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : neg L a ∈ L.carrier :=
  WAYBEL_1.neg_mem (Boolean_isHeyting hB) hB.2.1.1 ha

private theorem bool_diff_mem {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) : diff L a b ∈ L.carrier :=
  (posetMeet_spec hB.1.1 ha (bool_neg_mem hB hb)).1

private theorem bool_dn {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : neg L (neg L a) = a :=
  ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2 a ha

private theorem bool_join_bot {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetJoin L a (Bottom L) = a := by
  have hP := hB.1.2.2
  rw [LATTICE3.th13 hP.2.2 hB.1.2.1 ha (bool_bot_mem hB)]
  exact th8 hP.1 hP.2.2 hB.1.2.1 (bool_bot_mem hB) ha (YELLOW_0.th44 hB.2.1.1 hP.2.2 ha)

private theorem bool_bot_join {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetJoin L (Bottom L) a = a := by
  rw [LATTICE3.th13 hB.1.2.2.2.2 hB.1.2.1 (bool_bot_mem hB) ha]
  exact bool_join_bot hB ha

private theorem bool_meet_top {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetMeet L a (Top L) = a := by
  have hP := hB.1.2.2
  rw [LATTICE3.th15 hP.2.2 hB.1.1 ha (bool_top_mem hB)]
  exact th10 hP.1 hP.2.2 hB.1.1 (bool_top_mem hB) ha (YELLOW_0.th45 hB.2.1.2 hP.2.2 ha)

private theorem bool_top_meet {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetMeet L (Top L) a = a := by
  rw [LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 (bool_top_mem hB) ha]
  exact bool_meet_top hB ha

private theorem bool_join_top {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetJoin L a (Top L) = Top L :=
  th8 hB.1.2.2.1 hB.1.2.2.2.2 hB.1.2.1 ha (bool_top_mem hB) (YELLOW_0.th45 hB.2.1.2 hB.1.2.2.2.2 ha)

private theorem bool_meet_bot {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetMeet L a (Bottom L) = Bottom L :=
  th25 hB.1.2.2.2.2 hB.1.1 hB.2.1.1 ha

private theorem bool_bot_meet {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) : posetMeet L (Bottom L) a = Bottom L := by
  rw [LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 (bool_bot_mem hB) ha]
  exact bool_meet_bot hB ha

/-- YELLOW_5:33: (a/\b)\/(b/\c)\/(c/\a) = (a\/b)/\(b\/c)/\(c\/a). -/
theorem th33 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    posetJoin L (posetJoin L (posetMeet L a b) (posetMeet L b c)) (posetMeet L c a) =
      posetMeet L (posetMeet L (posetJoin L a b) (posetJoin L b c)) (posetJoin L c a) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  have hS := hB.1.2.1
  have hdist := hB.2.2.1
  have hab := (posetMeet_spec hI ha hb).1
  have hbc := (posetMeet_spec hI hb hc).1
  have hca := (posetMeet_spec hI hc ha).1
  have hjab := (posetJoin_spec hS ha hb).1
  have hjbc := (posetJoin_spec hS hb hc).1
  have hjca := (posetJoin_spec hS hc ha).1
  -- Expand RHS: (a/b) / (b/c) = b / (a/c)
  have h1 : posetMeet L (posetJoin L a b) (posetJoin L b c) = posetJoin L b (posetMeet L a c) := by
    rw [LATTICE3.th13 hP.2.2 hS ha hb, ← th17 hB.1 hdist hb ha hc]
  -- Then (b / (a/c)) / (c/a) = ((c/a)/) / ((c/a)/(a/c))
  --   = ((c/) / (a/)) / (a/c)
  rw [h1, LATTICE3.th15 hP.2.2 hI (posetJoin_spec hS hb (posetMeet_spec hI ha hc).1).1 hjca,
      hdist _ b (posetMeet L a c) hjca hb (posetMeet_spec hI ha hc).1]
  have h2 : posetMeet L (posetJoin L c a) b = posetJoin L (posetMeet L a b) (posetMeet L b c) := by
    rw [LATTICE3.th15 hP.2.2 hI hjca hb, hdist b c a hb hc ha,
        LATTICE3.th15 hP.2.2 hI hb ha, LATTICE3.th13 hP.2.2 hS hbc hab]
  have h3 : posetMeet L (posetJoin L c a) (posetMeet L a c) = posetMeet L c a := by
    rw [LATTICE3.th15 hP.2.2 hI ha hc]
    have hle : le L (posetMeet L c a) (posetJoin L c a) := th5 hP.2.1 hS hI hc ha ha
    exact th10 hP.1 hP.2.2 hI hjca hca hle
  rw [h2, h3]

/-- YELLOW_5:34: a /\ 'not' a = Bottom L ∧ a \/ 'not' a = Top L. -/
theorem th34 {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    posetMeet L a (neg L a) = Bottom L ∧ posetJoin L a (neg L a) = Top L := by
  have hc := (th11 hB ha (bool_neg_mem hB ha)).mpr rfl
  exact ⟨hc.2, hc.1⟩

/-- YELLOW_5:35: a \ b ≤ c → a ≤ b \/ c. -/
theorem th35 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (h : le L (diff L a b) c) : le L a (posetJoin L b c) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  have hS := hB.1.2.1
  have h1 : a = posetJoin L (posetMeet L a b) (diff L a b) := by
    unfold diff
    rw [← hB.2.2.1 a b (neg L b) ha hb (bool_neg_mem hB hb), (th34 hB hb).2, bool_meet_top hB ha]
  have h2 : le L (posetMeet L a b) (posetJoin L b c) := by
    rw [LATTICE3.th15 hP.2.2 hI ha hb]
    exact th5 hP.2.1 hS hI hb ha hc
  have h3 : le L (diff L a b) (posetJoin L b c) :=
    hP.2.1 _ c _ (bool_diff_mem hB ha hb) hc (posetJoin_spec hS hb hc).1 h (posetJoin_spec hS hb hc).2.2.1
  rw [h1]
  exact th9 hS (posetMeet_spec hI ha hb).1 (bool_diff_mem hB ha hb) (posetJoin_spec hS hb hc).1 h2 h3

/-- YELLOW_5:36: De Morgan laws. -/
theorem th36 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    neg L (posetJoin L a b) = posetMeet L (neg L a) (neg L b) ∧
      neg L (posetMeet L a b) = posetJoin L (neg L a) (neg L b) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  have hS := hB.1.2.1
  have hna := bool_neg_mem hB ha
  have hnb := bool_neg_mem hB hb
  have hab := (posetJoin_spec hS ha hb).1
  have hnanb := (posetMeet_spec hI hna hnb).1
  have hpart1 : neg L (posetJoin L a b) = posetMeet L (neg L a) (neg L b) := by
    apply ((th11 hB hab hnanb).mp ?_).symm
    constructor
    · rw [th17 hB.1 hB.2.2.1 hab hna hnb]
      have h1 : posetJoin L (posetJoin L a b) (neg L a) = Top L := by
        rw [LATTICE3.th13 hP.2.2 hS ha hb, LATTICE3.th14 hP.2.1 hP.2.2 hS hb ha hna,
            (th34 hB ha).2, bool_join_top hB hb]
      have h2 : posetJoin L (posetJoin L a b) (neg L b) = Top L := by
        rw [LATTICE3.th14 hP.2.1 hP.2.2 hS ha hb hnb, (th34 hB hb).2, bool_join_top hB ha]
      rw [h1, h2, th2 hP.1 hP.2.2 hI (bool_top_mem hB)]
    · rw [LATTICE3.th15 hP.2.2 hI hab hnanb, hB.2.2.1 _ a b hnanb ha hb]
      have h1 : posetMeet L (posetMeet L (neg L a) (neg L b)) a = Bottom L := by
        rw [LATTICE3.th15 hP.2.2 hI hna hnb, LATTICE3.th16 hP.2.1 hP.2.2 hI hnb hna ha,
            LATTICE3.th15 hP.2.2 hI hna ha, (th34 hB ha).1, bool_meet_bot hB hnb]
      have h2 : posetMeet L (posetMeet L (neg L a) (neg L b)) b = Bottom L := by
        rw [LATTICE3.th16 hP.2.1 hP.2.2 hI hna hnb hb, LATTICE3.th15 hP.2.2 hI hnb hb,
            (th34 hB hb).1, bool_meet_bot hB hna]
      rw [h1, h2, th1 hP.1 hP.2.2 hS (bool_bot_mem hB)]
  refine ⟨hpart1, ?_⟩
  have hdm := congrArg (neg L) (show neg L (posetJoin L (neg L a) (neg L b)) =
      posetMeet L (neg L (neg L a)) (neg L (neg L b)) from by
    have h := (th11 hB (posetJoin_spec hS hna hnb).1 (posetMeet_spec hI (bool_neg_mem hB hna) (bool_neg_mem hB hnb)).1).mp ?_
    · exact h.symm
    · rw [bool_dn hB ha, bool_dn hB hb]
      constructor
      · rw [th17 hB.1 hB.2.2.1 (posetJoin_spec hS hna hnb).1 ha hb]
        have h1 : posetJoin L (posetJoin L (neg L a) (neg L b)) a = Top L := by
          rw [LATTICE3.th13 hP.2.2 hS hna hnb, LATTICE3.th14 hP.2.1 hP.2.2 hS hnb hna ha,
              LATTICE3.th13 hP.2.2 hS hna ha, (th34 hB ha).2, bool_join_top hB hnb]
        have h2 : posetJoin L (posetJoin L (neg L a) (neg L b)) b = Top L := by
          rw [LATTICE3.th14 hP.2.1 hP.2.2 hS hna hnb hb,
              LATTICE3.th13 hP.2.2 hS hnb hb, (th34 hB hb).2, bool_join_top hB hna]
        rw [h1, h2, th2 hP.1 hP.2.2 hI (bool_top_mem hB)]
      · rw [LATTICE3.th15 hP.2.2 hI (posetJoin_spec hS hna hnb).1 (posetMeet_spec hI ha hb).1,
            hB.2.2.1 _ (neg L a) (neg L b) (posetMeet_spec hI ha hb).1 hna hnb]
        have h1 : posetMeet L (posetMeet L a b) (neg L a) = Bottom L := by
          rw [LATTICE3.th15 hP.2.2 hI ha hb, LATTICE3.th16 hP.2.1 hP.2.2 hI hb ha hna,
              (th34 hB ha).1, bool_meet_bot hB hb]
        have h2 : posetMeet L (posetMeet L a b) (neg L b) = Bottom L := by
          rw [LATTICE3.th16 hP.2.1 hP.2.2 hI ha hb hnb, (th34 hB hb).1, bool_meet_bot hB ha]
        rw [h1, h2, th1 hP.1 hP.2.2 hS (bool_bot_mem hB)])
  rw [bool_dn hB (posetJoin_spec hS hna hnb).1, bool_dn hB ha, bool_dn hB hb] at hdm
  exact hdm.symm

/-- YELLOW_5:37: a ≤ b → 'not' b ≤ 'not' a. -/
theorem th37 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hab : le L a b) :
    le L (neg L b) (neg L a) := by
  have h1 : posetJoin L a b = b := th8 hB.1.2.2.1 hB.1.2.2.2.2 hB.1.2.1 ha hb hab
  have h2 := congrArg (neg L) h1
  rw [(th36 hB ha hb).1] at h2
  rw [← h2]
  exact (posetMeet_spec hB.1.1 (bool_neg_mem hB ha) (bool_neg_mem hB hb)).2.1

/-- YELLOW_5:38: a ≤ b → c \ b ≤ c \ a. -/
theorem th38 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) (hab : le L a b) :
    le L (diff L c b) (diff L c a) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  unfold diff
  rw [LATTICE3.th15 hP.2.2 hI hc (bool_neg_mem hB hb), LATTICE3.th15 hP.2.2 hI hc (bool_neg_mem hB ha)]
  exact th6 hP.2.1 hI (bool_neg_mem hB hb) (bool_neg_mem hB ha) hc (th37 hB ha hb hab)

/-- YELLOW_5:39: a ≤ b ∧ c ≤ d → a \ d ≤ b \ c. -/
theorem th39 {L : RelStr.{u}} (hB : isBoolean L) {a b c d : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (hab : le L a b) (hcd : le L c d) : le L (diff L a d) (diff L b c) :=
  hB.1.2.2.2.1 _ _ _ (bool_diff_mem hB ha hd) (bool_diff_mem hB hb hd) (bool_diff_mem hB hb hc)
    (th13 hB.1.2.2.2.1 hB.1.1 ha hb (bool_neg_mem hB hd) hab)
    (th38 hB hc hd hb hcd)

/-- YELLOW_5:40: a ≤ b \/ c → a \ b ≤ c ∧ a \ c ≤ b. -/
theorem th40 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (h : le L a (posetJoin L b c)) : le L (diff L a b) c ∧ le L (diff L a c) b := by
  have aux : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → le L a (posetJoin L x y) → le L (diff L a x) y := by
    intro x y hx hy hle
    have h1 := th13 hB.1.2.2.2.1 hB.1.1 ha (posetJoin_spec hB.1.2.1 hx hy).1 (bool_neg_mem hB hx) hle
    rw [th18 hB.1 hB.2.2.1 hx hy (bool_neg_mem hB hx)] at h1
    have hxx : diff L x x = Bottom L := (th34 hB hx).1
    rw [hxx, bool_bot_join hB (bool_diff_mem hB hy hx)] at h1
    exact hB.1.2.2.2.1 _ _ _ (bool_diff_mem hB ha hx) (bool_diff_mem hB hy hx) hy h1
      (posetMeet_spec hB.1.1 hy (bool_neg_mem hB hx)).2.1
  exact ⟨aux b c hb hc h, aux c b hc hb (LATTICE3.th13 hB.1.2.2.2.2 hB.1.2.1 hb hc ▸ h)⟩

/-- YELLOW_5:41: 'not' a ≤ 'not' (a /\ b) ∧ 'not' b ≤ 'not' (a /\ b). -/
theorem th41 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    le L (neg L a) (neg L (posetMeet L a b)) ∧ le L (neg L b) (neg L (posetMeet L a b)) := by
  have hm := posetMeet_spec hB.1.1 ha hb
  exact ⟨th37 hB hm.1 ha hm.2.1, th37 hB hm.1 hb hm.2.2.1⟩

/-- YELLOW_5:42: 'not' (a \/ b) ≤ 'not' a ∧ 'not' (a \/ b) ≤ 'not' b. -/
theorem th42 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    le L (neg L (posetJoin L a b)) (neg L a) ∧ le L (neg L (posetJoin L a b)) (neg L b) := by
  have hs := posetJoin_spec hB.1.2.1 ha hb
  exact ⟨th37 hB ha hs.1 hs.2.1, th37 hB hb hs.1 hs.2.2.1⟩

/-- YELLOW_5:43: a ≤ b \ a → a = Bottom L. -/
theorem th43 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (h : le L a (diff L b a)) : a = Bottom L := by
  have h1 : le L a (neg L a) :=
    hB.1.2.2.2.1 _ _ _ ha (bool_diff_mem hB hb ha) (bool_neg_mem hB ha) h
      (posetMeet_spec hB.1.1 hb (bool_neg_mem hB ha)).2.2.1
  have h2 := th10 hB.1.2.2.1 hB.1.2.2.2.2 hB.1.1 (bool_neg_mem hB ha) ha h1
  rw [LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 (bool_neg_mem hB ha) ha, (th34 hB ha).1] at h2
  exact h2.symm

/-- YELLOW_5:44: a ≤ b → b = a \/ (b \ a). -/
theorem th44 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hab : le L a b) :
    b = posetJoin L a (diff L b a) := by
  unfold diff
  rw [th17 hB.1 hB.2.2.1 ha hb (bool_neg_mem hB ha),
      th8 hB.1.2.2.1 hB.1.2.2.2.2 hB.1.2.1 ha hb hab,
      (th34 hB ha).2, bool_meet_top hB hb]

/-- YELLOW_5:45: a \ b = Bottom L ↔ a ≤ b. -/
theorem th45 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L a b = Bottom L ↔ le L a b := by
  constructor
  · intro h
    have h1 := th35 hB ha hb (bool_bot_mem hB) (h.symm ▸ hB.1.2.2.1 _ (bool_bot_mem hB))
    rwa [bool_join_bot hB hb] at h1
  · intro hab
    have h1 := th13 hB.1.2.2.2.1 hB.1.1 ha hb (bool_neg_mem hB hb) hab
    rw [show diff L b b = Bottom L from (th34 hB hb).1] at h1
    exact th19 hB.1.2.2.2.2 hB.2.1.1 (bool_diff_mem hB ha hb) h1

/-- YELLOW_5:46: a ≤ b \/ c ∧ a /\ c = Bottom L → a ≤ b. -/
theorem th46 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (h1 : le L a (posetJoin L b c)) (h2 : posetMeet L a c = Bottom L) : le L a b := by
  have h3 := th6 hB.1.2.2.2.1 hB.1.1 ha (posetJoin_spec hB.1.2.1 hb hc).1 ha h1
  rw [th2 hB.1.2.2.1 hB.1.2.2.2.2 hB.1.1 ha,
      LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 (posetJoin_spec hB.1.2.1 hb hc).1 ha,
      hB.2.2.1 a b c ha hb hc, h2, bool_join_bot hB (posetMeet_spec hB.1.1 ha hb).1] at h3
  exact hB.1.2.2.2.1 a _ b ha (posetMeet_spec hB.1.1 ha hb).1 hb h3
    (posetMeet_spec hB.1.1 ha hb).2.2.1

/-- YELLOW_5:47: a \/ b = (a \ b) \/ b. -/
theorem th47 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetJoin L a b = posetJoin L (diff L a b) b := by
  have hP := hB.1.2.2
  have hS := hB.1.2.1
  unfold diff
  rw [LATTICE3.th13 hP.2.2 hS (posetMeet_spec hB.1.1 ha (bool_neg_mem hB hb)).1 hb,
      th17 hB.1 hB.2.2.1 hb ha (bool_neg_mem hB hb),
      (th34 hB hb).2, bool_meet_top hB (posetJoin_spec hS hb ha).1,
      LATTICE3.th13 hP.2.2 hS hb ha]

/-- YELLOW_5:48: a \ (a \/ b) = Bottom L. -/
theorem th48 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L a (posetJoin L a b) = Bottom L :=
  (th45 hB ha (posetJoin_spec hB.1.2.1 ha hb).1).mpr (posetJoin_spec hB.1.2.1 ha hb).2.1

/-- YELLOW_5:49: a \ (a /\ b) = a \ b. -/
theorem th49 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L a (posetMeet L a b) = diff L a b := by
  unfold diff
  rw [(th36 hB ha hb).2, hB.2.2.1 a (neg L a) (neg L b) ha (bool_neg_mem hB ha) (bool_neg_mem hB hb),
      (th34 hB ha).1, bool_bot_join hB (posetMeet_spec hB.1.1 ha (bool_neg_mem hB hb)).1]

/-- YELLOW_5:50: (a \ b) /\ b = Bottom L. -/
theorem th50 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetMeet L (diff L a b) b = Bottom L := by
  unfold diff
  rw [LATTICE3.th16 hB.1.2.2.2.1 hB.1.2.2.2.2 hB.1.1 ha (bool_neg_mem hB hb) hb,
      LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 (bool_neg_mem hB hb) hb,
      (th34 hB hb).1, bool_meet_bot hB ha]

/-- YELLOW_5:51: a \/ (b \ a) = a \/ b. -/
theorem th51 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetJoin L a (diff L b a) = posetJoin L a b := by
  rw [LATTICE3.th13 hB.1.2.2.2.2 hB.1.2.1 ha (bool_diff_mem hB hb ha),
      ← th47 hB hb ha, LATTICE3.th13 hB.1.2.2.2.2 hB.1.2.1 hb ha]

/-- YELLOW_5:52: (a /\ b) \/ (a \ b) = a. -/
theorem th52 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetJoin L (posetMeet L a b) (diff L a b) = a := by
  unfold diff
  rw [← hB.2.2.1 a b (neg L b) ha hb (bool_neg_mem hB hb), (th34 hB hb).2, bool_meet_top hB ha]

/-- YELLOW_5:53: a \ (b \ c) = (a \ b) \/ (a /\ c). -/
theorem th53 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    diff L a (diff L b c) = posetJoin L (diff L a b) (posetMeet L a c) := by
  unfold diff
  rw [(th36 hB hb (bool_neg_mem hB hc)).2, bool_dn hB hc,
      hB.2.2.1 a (neg L b) c ha (bool_neg_mem hB hb) hc]

/-- YELLOW_5:54: a \ (a \ b) = a /\ b. -/
theorem th54 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L a (diff L a b) = posetMeet L a b := by
  rw [th53 hB ha ha hb, show diff L a a = Bottom L from (th34 hB ha).1,
      bool_bot_join hB (posetMeet_spec hB.1.1 ha hb).1]

/-- YELLOW_5:55: (a \/ b) \ b = a \ b. -/
theorem th55 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L (posetJoin L a b) b = diff L a b := by
  rw [th18 hB.1 hB.2.2.1 ha hb (bool_neg_mem hB hb),
      show diff L b b = Bottom L from (th34 hB hb).1,
      bool_join_bot hB (bool_diff_mem hB ha hb)]

/-- YELLOW_5:56: a /\ b = Bottom L ↔ a \ b = a. -/
theorem th56 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetMeet L a b = Bottom L ↔ diff L a b = a := by
  constructor
  · intro h
    have h52 := th52 hB ha hb
    rw [h, bool_bot_join hB (bool_diff_mem hB ha hb)] at h52
    exact h52
  · intro h
    rw [← h]; exact th50 hB ha hb

/-- YELLOW_5:57: a \ (b \/ c) = (a \ b) /\ (a \ c). -/
theorem th57 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    diff L a (posetJoin L b c) = posetMeet L (diff L a b) (diff L a c) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  have hnb := bool_neg_mem hB hb
  have hnc := bool_neg_mem hB hc
  unfold diff
  rw [(th36 hB hb hc).1]
  have h1 : posetMeet L (posetMeet L a (neg L b)) (posetMeet L a (neg L c)) =
      posetMeet L (posetMeet L a (neg L b)) (posetMeet L (neg L c) a) := by
    rw [LATTICE3.th15 hP.2.2 hI ha hnc]
  have h2 : posetMeet L (posetMeet L a (neg L b)) (posetMeet L (neg L c) a) =
      posetMeet L (posetMeet L (posetMeet L a (neg L b)) (neg L c)) a :=
    (LATTICE3.th16 hP.2.1 hP.2.2 hI (posetMeet_spec hI ha hnb).1 hnc ha).symm
  have h3 : posetMeet L (posetMeet L (posetMeet L a (neg L b)) (neg L c)) a =
      posetMeet L a (posetMeet L (posetMeet L a (neg L b)) (neg L c)) :=
    LATTICE3.th15 hP.2.2 hI (posetMeet_spec hI (posetMeet_spec hI ha hnb).1 hnc).1 ha
  rw [h1, h2, h3, LATTICE3.th16 hP.2.1 hP.2.2 hI ha hnb hnc,
      ← LATTICE3.th16 hP.2.1 hP.2.2 hI ha ha (posetMeet_spec hI hnb hnc).1,
      th2 hP.1 hP.2.2 hI ha]

/-- YELLOW_5:58: a \ (b /\ c) = (a \ b) \/ (a \ c). -/
theorem th58 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    diff L a (posetMeet L b c) = posetJoin L (diff L a b) (diff L a c) := by
  unfold diff
  rw [(th36 hB hb hc).2, hB.2.2.1 a (neg L b) (neg L c) ha (bool_neg_mem hB hb) (bool_neg_mem hB hc)]

/-- YELLOW_5:59: a /\ (b \ c) = (a /\ b) \ (a /\ c). -/
theorem th59 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    posetMeet L a (diff L b c) = diff L (posetMeet L a b) (posetMeet L a c) := by
  have hab := (posetMeet_spec hB.1.1 ha hb).1
  rw [th58 hB hab ha hc]
  have h1 : diff L (posetMeet L a b) a = Bottom L :=
    (th45 hB hab ha).mpr (posetMeet_spec hB.1.1 ha hb).2.1
  rw [h1, bool_bot_join hB (bool_diff_mem hB hab hc)]
  unfold diff
  exact (LATTICE3.th16 hB.1.2.2.2.1 hB.1.2.2.2.2 hB.1.1 ha hb (bool_neg_mem hB hc)).symm

/-- YELLOW_5:60: (a \/ b) \ (a /\ b) = (a \ b) \/ (b \ a). -/
theorem th60 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    diff L (posetJoin L a b) (posetMeet L a b) = symDiff L a b := by
  have hab := (posetMeet_spec hB.1.1 ha hb).1
  rw [th18 hB.1 hB.2.2.1 ha hb (bool_neg_mem hB hab),
      th49 hB ha hb,
      LATTICE3.th15 hB.1.2.2.2.2 hB.1.1 ha hb,
      th49 hB hb ha]
  rfl

/-- YELLOW_5:61: (a \ b) \ c = a \ (b \/ c). -/
theorem th61 {L : RelStr.{u}} (hB : isBoolean L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    diff L (diff L a b) c = diff L a (posetJoin L b c) := by
  unfold diff
  rw [(th36 hB hb hc).1, LATTICE3.th16 hB.1.2.2.2.1 hB.1.2.2.2.2 hB.1.1 ha (bool_neg_mem hB hb) (bool_neg_mem hB hc)]

/-- YELLOW_5:62: 'not' (Bottom L) = Top L. -/
theorem th62 {L : RelStr.{u}} (hB : isBoolean L) : neg L (Bottom L) = Top L := by
  have h1 : isComplementOf L (Top L) (Bottom L) :=
    ⟨bool_bot_join hB (bool_top_mem hB), bool_bot_meet hB (bool_top_mem hB)⟩
  exact ((th11 hB (bool_bot_mem hB) (bool_top_mem hB)).mp h1).symm

/-- YELLOW_5:63: 'not' (Top L) = Bottom L. -/
theorem th63 {L : RelStr.{u}} (hB : isBoolean L) : neg L (Top L) = Bottom L := by
  rw [← th62 hB, bool_dn hB (bool_bot_mem hB)]

/-- YELLOW_5:64: a \ a = Bottom L. -/
theorem th64 {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    diff L a a = Bottom L :=
  (th34 hB ha).1

/-- YELLOW_5:65: a \ Bottom L = a. -/
theorem th65 {L : RelStr.{u}} (hB : isBoolean L) {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    diff L a (Bottom L) = a := by
  unfold diff; rw [th62 hB, bool_meet_top hB ha]

/-- YELLOW_5:66: 'not' (a \ b) = 'not' a \/ b. -/
theorem th66 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    neg L (diff L a b) = posetJoin L (neg L a) b := by
  unfold diff; rw [(th36 hB ha (bool_neg_mem hB hb)).2, bool_dn hB hb]

/-- YELLOW_5:67: (a /\ b) misses (a \ b). -/
theorem th67 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    misses L (posetMeet L a b) (diff L a b) := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  apply misses_iff.mpr
  rw [LATTICE3.th16 hP.2.1 hP.2.2 hI ha hb (bool_diff_mem hB ha hb),
      LATTICE3.th15 hP.2.2 hI hb (bool_diff_mem hB ha hb),
      th50 hB ha hb, bool_meet_bot hB ha]

/-- YELLOW_5:68: (a \ b) misses b. -/
theorem th68 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) : misses L (diff L a b) b :=
  misses_iff.mpr (th50 hB ha hb)

/-- YELLOW_5:69: a misses b → (a \/ b) \ b = a. -/
theorem th69 {L : RelStr.{u}} (hB : isBoolean L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (h : misses L a b) :
    diff L (posetJoin L a b) b = a := by
  rw [th55 hB ha hb]
  exact (th56 hB ha hb).mp (misses_iff.mp h)

end YELLOW_5
