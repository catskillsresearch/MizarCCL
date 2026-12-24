module

public import MizarCCL.SETWISEO
public import MizarCCL.DOMAIN_1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/fraenkel.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Function Domains and Fraenkel Operator

Faithful 1–1 Lean rendering of Mizar article `FRAENKEL` (queue index 35,
`vendor/mml/fraenkel.miz`). Covers all 5 labeled theorems (`th1`–`th5`),
the unlabeled finite-`Funcs` theorem (`th6`) and registration
(`funcs_isFinite`), and all 28 schemes. There are no definitions or
canceled slots in the source.
-/

@[expose] public section

universe u

open TarskiSet TARSKI XBOOLE_0

namespace FRAENKEL

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

/-! ## Fraenkel set-comprehension schemes -/

/-- `FRAENKEL:sch Fraenkel59`. -/
theorem sch_Fraenkel59 (A : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → Prop)
    (h : ∀ v, v ∈ A → P v → Q v) :
    DOMAIN_1.imageSep A F P ⊆ DOMAIN_1.imageSep A F Q := by
  intro x hx
  obtain ⟨v, hvA, hPv, rfl⟩ := (DOMAIN_1.imageSep_iff A F P x).mp hx
  exact (DOMAIN_1.imageSep_iff A F Q (F v)).mpr ⟨v, hvA, h v hvA hPv, rfl⟩

/-- `FRAENKEL:sch Fraenkel599`. -/
theorem sch_Fraenkel599 (A B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ u v, u ∈ A → v ∈ B → P u v → Q u v) :
    DOMAIN_1.imageSep2 A B F P ⊆ DOMAIN_1.imageSep2 A B F Q := by
  intro x hx
  obtain ⟨u, v, huA, hvB, hPuv, rfl⟩ := (DOMAIN_1.imageSep2_iff A B F P x).mp hx
  exact (DOMAIN_1.imageSep2_iff A B F Q (F u v)).mpr
    ⟨u, v, huA, hvB, h u v huA hvB hPuv, rfl⟩

/-- `FRAENKEL:sch Fraenkel69`. -/
theorem sch_Fraenkel69 (B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → Prop)
    (h : ∀ v, v ∈ B → (P v ↔ Q v)) :
    DOMAIN_1.imageSep B F P = DOMAIN_1.imageSep B F Q :=
  XBOOLE_0.eq_iff_subset.mpr
    ⟨sch_Fraenkel59 B F P Q fun v hv hP => (h v hv).mp hP,
     sch_Fraenkel59 B F Q P fun v hv hQ => (h v hv).mpr hQ⟩

/-- `FRAENKEL:sch Fraenkel699`. -/
theorem sch_Fraenkel699 (A B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ u v, u ∈ A → v ∈ B → (P u v ↔ Q u v)) :
    DOMAIN_1.imageSep2 A B F P = DOMAIN_1.imageSep2 A B F Q :=
  XBOOLE_0.eq_iff_subset.mpr
    ⟨sch_Fraenkel599 A B F P Q fun u v hu hv hP => (h u v hu hv).mp hP,
     sch_Fraenkel599 A B F Q P fun u v hu hv hQ => (h u v hu hv).mpr hQ⟩

/-- `FRAENKEL:sch FraenkelF9`. -/
theorem sch_FraenkelF9 (B : TarskiSet.{u})
    (F G : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (h : ∀ v, v ∈ B → F v = G v) :
    DOMAIN_1.imageSep B F P = DOMAIN_1.imageSep B G P := by
  apply eq_of_mem
  intro x
  rw [DOMAIN_1.imageSep_iff, DOMAIN_1.imageSep_iff]
  constructor
  · rintro ⟨v, hvB, hPv, rfl⟩
    exact ⟨v, hvB, hPv, h v hvB⟩
  · rintro ⟨v, hvB, hPv, rfl⟩
    exact ⟨v, hvB, hPv, (h v hvB).symm⟩

/-- `FRAENKEL:sch FraenkelF9R`. -/
theorem sch_FraenkelF9R (B : TarskiSet.{u})
    (F G : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (h : ∀ v, v ∈ B → P v → F v = G v) :
    DOMAIN_1.imageSep B F P = DOMAIN_1.imageSep B G P := by
  apply eq_of_mem
  intro x
  rw [DOMAIN_1.imageSep_iff, DOMAIN_1.imageSep_iff]
  constructor
  · rintro ⟨v, hvB, hPv, rfl⟩
    exact ⟨v, hvB, hPv, h v hvB hPv⟩
  · rintro ⟨v, hvB, hPv, rfl⟩
    exact ⟨v, hvB, hPv, (h v hvB hPv).symm⟩

/-- `FRAENKEL:sch FraenkelF99`. -/
theorem sch_FraenkelF99 (A B : TarskiSet.{u})
    (F G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ u v, u ∈ A → v ∈ B → F u v = G u v) :
    DOMAIN_1.imageSep2 A B F P = DOMAIN_1.imageSep2 A B G P := by
  apply eq_of_mem
  intro x
  rw [DOMAIN_1.imageSep2_iff, DOMAIN_1.imageSep2_iff]
  constructor
  · rintro ⟨u, v, huA, hvB, hPuv, rfl⟩
    exact ⟨u, v, huA, hvB, hPuv, h u v huA hvB⟩
  · rintro ⟨u, v, huA, hvB, hPuv, rfl⟩
    exact ⟨u, v, huA, hvB, hPuv, (h u v huA hvB).symm⟩

/-- `FRAENKEL:sch FraenkelF699`. -/
theorem sch_FraenkelF699 (A B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hPQ : ∀ u v, u ∈ A → v ∈ B → (P u v ↔ Q u v))
    (hF : ∀ u v, u ∈ A → v ∈ B → F u v = F v u) :
    DOMAIN_1.imageSep2 A B F P =
      DOMAIN_1.imageSep2 A B (fun u v => F v u) Q := by
  rw [sch_Fraenkel699 A B F P Q hPQ]
  exact sch_FraenkelF99 A B F (fun u v => F v u) Q hF

/-! ## Function restriction and `Funcs` inclusion -/

/-- `FRAENKEL:1` (`Th1`). -/
theorem th1 {A B F G X x : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F A B)
    (hG : FUNCT_2.isFunctionOf G A B)
    (heq : RELAT_1.restrict F X = RELAT_1.restrict G X)
    (_hxA : x ∈ A) (hxX : x ∈ X) :
    FUNCT_1.apply F x = FUNCT_1.apply G x := by
  calc
    FUNCT_1.apply F x = FUNCT_1.apply (RELAT_1.restrict F X) x :=
      (FUNCT_1.th49 hF.1.1.2 hxX).symm
    _ = FUNCT_1.apply (RELAT_1.restrict G X) x := by rw [heq]
    _ = FUNCT_1.apply G x := FUNCT_1.th49 hG.1.1.2 hxX

/-- `FRAENKEL:2` (`Th2`). -/
theorem th2 (A B : TarskiSet.{u}) :
    FUNCT_2.Funcs A B ⊆ ZFMISC_1.bool (ZFMISC_1.product A B) := by
  intro x hx
  obtain ⟨f, hf, rfl, hdom, hrng⟩ := (FUNCT_2.def2 A B x).mp hx
  have h1 : x ⊆ ZFMISC_1.product (RELAT_1.dom x) (RELAT_1.rng x) :=
    RELAT_1.th7 hf.1
  have h2 : ZFMISC_1.product (RELAT_1.dom x) (RELAT_1.rng x) ⊆
      ZFMISC_1.product A B := by
    rw [hdom]
    exact (ZFMISC_1.th95 hrng).2
  exact (ZFMISC_1.def1 _ _).mpr (XBOOLE_1.th1 h1 h2)

/-- `FRAENKEL:3` (`Th3`). -/
theorem th3 {A B X Y f : TarskiSet.{u}}
    (_hne : FUNCT_2.Funcs X Y ≠ (∅ : TarskiSet.{u}))
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hf : f ∈ FUNCT_2.Funcs X Y) :
    PARTFUN1.isPartFunc f A B := by
  obtain ⟨g, hg, rfl, hdom, hrng⟩ := (FUNCT_2.def2 X Y f).mp hf
  exact PARTFUN1.partFunc_of hg (hdom ▸ hXA) (XBOOLE_1.th1 hrng hYB)

/-! ## Additional Fraenkel schemes -/

/-- `FRAENKEL:sch RelevantArgs`. -/
theorem sch_RelevantArgs {A B X f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B)
    (hg : FUNCT_2.isFunctionOf g A B)
    (P Q : TarskiSet.{u} → Prop)
    (hres : RELAT_1.restrict f X = RELAT_1.restrict g X)
    (hPQ : ∀ u, u ∈ A → u ∈ X → (P u ↔ Q u)) :
    DOMAIN_1.imageSep A (FUNCT_1.apply f) (fun u => P u ∧ u ∈ X) =
      DOMAIN_1.imageSep A (FUNCT_1.apply g) (fun v => Q v ∧ v ∈ X) := by
  have h1 : DOMAIN_1.imageSep A (FUNCT_1.apply g) (fun v => P v ∧ v ∈ X) =
      DOMAIN_1.imageSep A (FUNCT_1.apply g) (fun v => Q v ∧ v ∈ X) :=
    sch_Fraenkel69 A (FUNCT_1.apply g) _ _ fun v hv =>
      ⟨fun ⟨hP, hvX⟩ => ⟨(hPQ v hv hvX).mp hP, hvX⟩,
       fun ⟨hQ, hvX⟩ => ⟨(hPQ v hv hvX).mpr hQ, hvX⟩⟩
  have h2 : DOMAIN_1.imageSep A (FUNCT_1.apply f) (fun u => P u ∧ u ∈ X) =
      DOMAIN_1.imageSep A (FUNCT_1.apply g) (fun v => P v ∧ v ∈ X) :=
    sch_FraenkelF9R A (FUNCT_1.apply f) (FUNCT_1.apply g) _ fun v hv ⟨_, hvX⟩ =>
      th1 hf hg hres hv hvX
  exact h2.trans h1

/-- `FRAENKEL:sch FrSet0`. -/
theorem sch_FrSet0 (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    DOMAIN_1.fraenkel1 A P ⊆ A :=
  DOMAIN_1.sch_Fraenkel1 P A

/-- `FRAENKEL:sch Gen199`. -/
theorem sch_Gen199 {A B : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (Q : TarskiSet.{u} → Prop)
    (h : ∀ st1, st1 ∈ DOMAIN_1.imageSep2 A B F P → Q st1) :
    ∀ s t, s ∈ A → t ∈ B → P s t → Q (F s t) := by
  intro s t hs ht hP
  exact h (F s t) ((DOMAIN_1.imageSep2_iff A B F P (F s t)).mpr ⟨s, t, hs, ht, hP, rfl⟩)

/-- `FRAENKEL:sch Gen199A`. -/
theorem sch_Gen199A {A B : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (Q : TarskiSet.{u} → Prop)
    (h : ∀ s t, s ∈ A → t ∈ B → P s t → Q (F s t)) :
    ∀ st1, st1 ∈ DOMAIN_1.imageSep2 A B F P → Q st1 := by
  intro st1 hst
  obtain ⟨s, t, hs, ht, hP, rfl⟩ := (DOMAIN_1.imageSep2_iff A B F P st1).mp hst
  exact h s t hs ht hP

/-- `FRAENKEL:sch Gen299`. -/
theorem sch_Gen299 {A B C : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hFC : ∀ s t, s ∈ A → t ∈ B → F s t ∈ C)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (Q : TarskiSet.{u} → Prop) :
    DOMAIN_1.fraenkel1 C (fun st1 => st1 ∈ DOMAIN_1.imageSep2 A B F P ∧ Q st1) =
      DOMAIN_1.imageSep2 A B F (fun s t => P s t ∧ Q (F s t)) := by
  apply eq_of_mem
  intro x
  rw [DOMAIN_1.fraenkel1_iff, DOMAIN_1.imageSep2_iff, DOMAIN_1.imageSep2_iff]
  constructor
  · rintro ⟨_, ⟨s, t, hs, ht, hP, rfl⟩, hQx⟩
    exact ⟨s, t, hs, ht, ⟨hP, hQx⟩, rfl⟩
  · rintro ⟨s, t, hs, ht, ⟨hP, hQ⟩, rfl⟩
    exact ⟨hFC s t hs ht, ⟨s, t, hs, ht, hP, rfl⟩, hQ⟩

/-- `FRAENKEL:sch Gen39`. -/
theorem sch_Gen39 (A : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → Prop) :
    DOMAIN_1.imageSep A F (fun s => s ∈ DOMAIN_1.fraenkel1 A Q ∧ P s) =
      DOMAIN_1.imageSep A F (fun s => Q s ∧ P s) := by
  apply sch_Fraenkel69
  intro s hs
  rw [DOMAIN_1.fraenkel1_iff]
  exact ⟨fun ⟨⟨_, hQ⟩, hP⟩ => ⟨hQ, hP⟩, fun ⟨hQ, hP⟩ => ⟨⟨hs, hQ⟩, hP⟩⟩

/-- `FRAENKEL:sch Gen399`. -/
theorem sch_Gen399 (A B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (Q : TarskiSet.{u} → Prop) :
    DOMAIN_1.imageSep2 A B F (fun s t => s ∈ DOMAIN_1.fraenkel1 A Q ∧ P s t) =
      DOMAIN_1.imageSep2 A B F (fun s t => Q s ∧ P s t) := by
  apply sch_Fraenkel699
  intro s t hs _ht
  rw [DOMAIN_1.fraenkel1_iff]
  exact ⟨fun ⟨⟨_, hQ⟩, hP⟩ => ⟨hQ, hP⟩, fun ⟨hQ, hP⟩ => ⟨⟨hs, hQ⟩, hP⟩⟩

/-- `FRAENKEL:sch Gen499`. -/
theorem sch_Gen499 (A B : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ s t, s ∈ A → t ∈ B → P s t →
      ∃ s', s' ∈ A ∧ Q s' t ∧ F s t = F s' t) :
    DOMAIN_1.imageSep2 A B F P ⊆ DOMAIN_1.imageSep2 A B F Q := by
  intro x hx
  obtain ⟨s, t, hs, ht, hP, rfl⟩ := (DOMAIN_1.imageSep2_iff A B F P x).mp hx
  obtain ⟨s', hs', hQ', hF⟩ := h s t hs ht hP
  exact (DOMAIN_1.imageSep2_iff A B F Q (F s t)).mpr ⟨s', t, hs', ht, hQ', hF⟩

/-- `FRAENKEL:sch FrSet1`. -/
theorem sch_FrSet1 (D A : TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    DOMAIN_1.imageSep D F (fun y => F y ∈ A ∧ P y) ⊆ A := by
  intro x hx
  obtain ⟨y, _, ⟨hFyA, _⟩, rfl⟩ := (DOMAIN_1.imageSep_iff D F _ x).mp hx
  exact hFyA

/-- `FRAENKEL:sch FrSet2`. -/
theorem sch_FrSet2 (D A : TarskiSet.{u})
    (Q : TarskiSet.{u} → Prop)
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    XBOOLE_0.misses (DOMAIN_1.imageSep D F (fun y => Q y ∧ F y ∉ A)) A := by
  apply eq_of_mem
  intro x
  rw [XBOOLE_0.def4, DOMAIN_1.imageSep_iff]
  constructor
  · rintro ⟨⟨y, _, ⟨_, hnotA⟩, rfl⟩, hxA⟩
    exact (hnotA hxA).elim
  · intro hx
    exact ((XBOOLE_0.empty_iff x).mp hx).elim

/-- `FRAENKEL:sch FrEqua1`. -/
theorem sch_FrEqua1 {A B x : TarskiSet.{u}}
    (hxB : x ∈ B)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ s t, s ∈ A → t ∈ B → (Q s t ↔ t = x ∧ P s t)) :
    DOMAIN_1.imageSep2 A B F Q =
      DOMAIN_1.imageSep A (fun s => F s x) (fun s => P s x) := by
  apply eq_of_mem
  intro w
  rw [DOMAIN_1.imageSep2_iff, DOMAIN_1.imageSep_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hQ, rfl⟩
    obtain ⟨rfl, hP⟩ := (h s t hs ht).mp hQ
    exact ⟨s, hs, hP, rfl⟩
  · rintro ⟨s, hs, hP, rfl⟩
    exact ⟨s, x, hs, hxB, (h s x hs hxB).mpr ⟨rfl, hP⟩, rfl⟩

/-- `FRAENKEL:sch FrEqua2`. -/
theorem sch_FrEqua2 {A B x : TarskiSet.{u}}
    (hxB : x ∈ B)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    DOMAIN_1.imageSep2 A B F (fun s t => t = x ∧ P s t) =
      DOMAIN_1.imageSep A (fun s => F s x) (fun s => P s x) :=
  sch_FrEqua1 hxB F P (fun s t => t = x ∧ P s t) (fun _ _ _ _ => Iff.rfl)

/-! ## Function domains -/

/-- `FRAENKEL:4` (`Th4`). -/
theorem th4 {A B X Y f : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hne : FUNCT_2.Funcs X Y ≠ (∅ : TarskiSet.{u}))
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hf : f ∈ FUNCT_2.Funcs X Y) :
    ∃ phi, phi ∈ FUNCT_2.Funcs A B ∧ RELAT_1.restrict phi X = f := by
  have hf_pf : PARTFUN1.isPartFunc f A B := th3 hne hXA hYB hf
  obtain ⟨phi, hphi, hval⟩ := FUNCT_2.th71 hf_pf (fun h => (hB h).elim)
  have hphi_mem : phi ∈ FUNCT_2.Funcs A B :=
    FUNCT_2.th8 hphi (fun h => (hB h).elim)
  refine ⟨phi, hphi_mem, ?_⟩
  obtain ⟨_, hg, rfl, hdom_f, _⟩ := (FUNCT_2.def2 X Y f).mp hf
  have hdom_phi : RELAT_1.dom phi = A := (FUNCT_2.def1 phi A B).mp hphi.2 |>.1 hB
  have hdom_eq : RELAT_1.dom f = RELAT_1.dom phi ∩ X := by
    rw [hdom_f, hdom_phi, XBOOLE_0.inter_comm, XBOOLE_1.th28 hXA]
  exact (FUNCT_1.th46 hphi.1.1 hg hdom_eq fun x hx => (hval x hx).symm).symm

/-- `FRAENKEL:5` (`Th5`). -/
theorem th5 {A B X phi : TarskiSet.{u}}
    (hphi : phi ∈ FUNCT_2.Funcs A B) :
    RELAT_1.restrict phi X = RELAT_1.restrict phi (A ∩ X) := by
  obtain ⟨_, hg, rfl, hdom, _⟩ := (FUNCT_2.def2 A B phi).mp hphi
  have hdom1 : RELAT_1.dom (RELAT_1.restrict phi X) = RELAT_1.dom phi ∩ (A ∩ X) := by
    calc
      RELAT_1.dom (RELAT_1.restrict phi X) = RELAT_1.dom phi ∩ X := RELAT_1.th61
      _ = (RELAT_1.dom phi ∩ A) ∩ X := by rw [hdom, XBOOLE_0.inter_idem]
      _ = RELAT_1.dom phi ∩ (A ∩ X) := XBOOLE_1.th16
  exact FUNCT_1.th46 hg (FUNCT_1.restrict_isFunction hg) hdom1 fun x hx =>
    FUNCT_1.th47 hg.2 hx

/-! ## Finite sets and Fraenkel images -/

/-- `FRAENKEL:sch FraenkelFin`. -/
theorem sch_FraenkelFin {A X : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (DOMAIN_1.imageSep A F (fun w => w ∈ X)) := by
  obtain ⟨f, hf, hdom, hval⟩ := FUNCT_1.sch_Lambda (X ∩ A) F
  have heq : DOMAIN_1.imageSep A F (fun w => w ∈ X) = RELAT_1.image f X := by
    apply eq_of_mem
    intro x
    rw [DOMAIN_1.imageSep_iff, FUNCT_1.def6 hf.2]
    constructor
    · rintro ⟨u, huA, huX, rfl⟩
      have huDom : u ∈ RELAT_1.dom f :=
        hdom ▸ (XBOOLE_0.def4 X A u).mpr ⟨huX, huA⟩
      exact ⟨u, huDom, huX, (hval u ((XBOOLE_0.def4 X A u).mpr ⟨huX, huA⟩)).symm⟩
    · rintro ⟨y, hyDom, hyX, rfl⟩
      have hyXA : y ∈ X ∩ A := hdom ▸ hyDom
      have hyA : y ∈ A := ((XBOOLE_0.def4 X A y).mp hyXA).2
      exact ⟨y, hyA, hyX, hval y hyXA⟩
  rw [heq]
  exact FINSET_1.th5 hf hX

/-- `FRAENKEL:sch CartFin`. -/
theorem sch_CartFin {A B X Y : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) :
    FINSET_1.isFinite (DOMAIN_1.imageSep2 A B F (fun u v => u ∈ X ∧ v ∈ Y)) := by
  let G : TarskiSet.{u} → TarskiSet.{u} := fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p)
  obtain ⟨f, hf, hdom, hval⟩ :=
    FUNCT_1.sch_Lambda (ZFMISC_1.product (X ∩ A) (Y ∩ B)) G
  have hdom' : RELAT_1.dom f = ZFMISC_1.product X Y ∩ ZFMISC_1.product A B :=
    hdom.trans ZFMISC_1.th100
  have heq : DOMAIN_1.imageSep2 A B F (fun u v => u ∈ X ∧ v ∈ Y) =
      RELAT_1.image f (ZFMISC_1.product X Y) := by
    apply eq_of_mem
    intro x
    rw [DOMAIN_1.imageSep2_iff, FUNCT_1.def6 hf.2]
    constructor
    · rintro ⟨u, v, huA, hvB, ⟨huX, hvY⟩, rfl⟩
      have hpXY : TARSKI.pair u v ∈ ZFMISC_1.product X Y :=
        ZFMISC_1.th87.mpr ⟨huX, hvY⟩
      have hpAB : TARSKI.pair u v ∈ ZFMISC_1.product A B :=
        ZFMISC_1.th87.mpr ⟨huA, hvB⟩
      have hpDom : TARSKI.pair u v ∈ RELAT_1.dom f :=
        hdom' ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hpXY, hpAB⟩
      have hpDom0 : TARSKI.pair u v ∈ ZFMISC_1.product (X ∩ A) (Y ∩ B) :=
        hdom ▸ hpDom
      have hfv : FUNCT_1.apply f (TARSKI.pair u v) = F u v := by
        rw [hval _ hpDom0]
        change F (XTUPLE_0.fst (TARSKI.pair u v)) (XTUPLE_0.snd (TARSKI.pair u v)) = F u v
        rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨TARSKI.pair u v, hpDom, hpXY, hfv.symm⟩
    · rintro ⟨y, hyDom, hyXY, rfl⟩
      have hyInter : y ∈ ZFMISC_1.product X Y ∩ ZFMISC_1.product A B := hdom' ▸ hyDom
      have hyAB : y ∈ ZFMISC_1.product A B := ((XBOOLE_0.def4 _ _ y).mp hyInter).2
      have hpy : y = TARSKI.pair (XTUPLE_0.fst y) (XTUPLE_0.snd y) :=
        MCART_1.th21 (RELAT_1.product_isRelation A B) hyAB
      have ⟨huA, hvB⟩ := ZFMISC_1.th87.mp (hpy ▸ hyAB)
      have ⟨huX, hvY⟩ := ZFMISC_1.th87.mp (hpy ▸ hyXY)
      exact ⟨XTUPLE_0.fst y, XTUPLE_0.snd y, huA, hvB, ⟨huX, hvY⟩, hval y (hdom ▸ hyDom)⟩
  rw [heq]
  exact FINSET_1.th5 hf (FINSET_1.product_isFinite hX hY)

/-- `FRAENKEL:sch Finiteness`. -/
theorem sch_Finiteness {A B : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u}))
    (hB : B ∈ FINSUB_1.Fin A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hrefl : ∀ x, x ∈ A → P x x)
    (htrans : ∀ x y z, x ∈ A → y ∈ A → z ∈ A → P x y → P y z → P x z) :
    ∀ x, x ∈ A → x ∈ B →
      ∃ y, y ∈ A ∧ y ∈ B ∧ P y x ∧
        ∀ z, z ∈ A → z ∈ B → P z y → P y z := by
  let Q : TarskiSet.{u} → Prop := fun C =>
    ∀ x, x ∈ A → x ∈ C →
      ∃ y, y ∈ A ∧ y ∈ C ∧ P y x ∧
        ∀ z, z ∈ A → z ∈ C → P z y → P y z
  have hQ0 : Q (SETWISEO.emptyFin A) := by
    intro x _ hx
    exact ((XBOOLE_0.empty_iff x).mp hx).elim
  have hQstep : ∀ C x, C ∈ FINSUB_1.Fin A → x ∈ A → Q C →
      Q (C ∪ TARSKI.singleton x) := by
    intro C x _hC hxA ih z hzA hzU
    rcases ZFMISC_1.th136.mp hzU with hzC | hzx
    · obtain ⟨y, hyA, hyC, hPyz, hmin⟩ := ih z hzA hzC
      by_cases hPxy : P x y
      · refine ⟨x, hxA, ZFMISC_1.th136.mpr (Or.inr rfl),
          htrans x y z hxA hyA hzA hPxy hPyz, ?_⟩
        intro v hvA hvU hPvx
        rcases ZFMISC_1.th136.mp hvU with hvC | hvx
        · have hPvy : P v y := htrans v x y hvA hxA hyA hPvx hPxy
          have hPyv : P y v := hmin v hvA hvC hPvy
          exact htrans x y v hxA hyA hvA hPxy hPyv
        · rw [hvx]; exact hrefl x hxA
      · refine ⟨y, hyA, (XBOOLE_0.def3 C _ y).mpr (Or.inl hyC), hPyz, ?_⟩
        intro v hvA hvU hPvy
        rcases ZFMISC_1.th136.mp hvU with hvC | hvx
        · exact hmin v hvA hvC hPvy
        · rw [hvx] at hPvy; exact (hPxy hPvy).elim
    · rw [hzx]
      by_cases hex : ∃ w, w ∈ A ∧ w ∈ C ∧ P w x
      · obtain ⟨w, hwA, hwC, hPwx⟩ := hex
        obtain ⟨y, hyA, hyC, hPyw, hmin⟩ := ih w hwA hwC
        refine ⟨y, hyA, (XBOOLE_0.def3 C _ y).mpr (Or.inl hyC),
          htrans y w x hyA hwA hxA hPyw hPwx, ?_⟩
        intro v hvA hvU hPvy
        rcases ZFMISC_1.th136.mp hvU with hvC | hvx
        · exact hmin v hvA hvC hPvy
        · rw [hvx]; exact htrans y w x hyA hwA hxA hPyw hPwx
      · refine ⟨x, hxA, ZFMISC_1.th136.mpr (Or.inr rfl), hrefl x hxA, ?_⟩
        intro v hvA hvU hPvx
        rcases ZFMISC_1.th136.mp hvU with hvC | hvx
        · exact (hex ⟨v, hvA, hvC, hPvx⟩).elim
        · rw [hvx]; exact hrefl x hxA
  exact SETWISEO.FinSubInd3 hA Q hQ0 hQstep B hB

/-- `FRAENKEL:sch FinIm`. -/
theorem sch_FinIm {A B x : TarskiSet.{u}}
    (_hA : A ≠ (∅ : TarskiSet.{u})) (_hB : B ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ FINSUB_1.Fin B)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (_hFA : ∀ t', t' ∈ B → F t' ∈ A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ c1, c1 ∈ FINSUB_1.Fin A ∧
      ∀ t, t ∈ A →
        (t ∈ c1 ↔ ∃ t', t' ∈ B ∧ t' ∈ x ∧ t = F t' ∧ P t t') := by
  let c := DOMAIN_1.imageSep B F (fun t' => t' ∈ x)
  let c1 := DOMAIN_1.fraenkel1 A (fun tt => ∃ t', t' ∈ B ∧ t' ∈ x ∧ tt = F t' ∧ P tt t')
  have hc1_sub_c : c1 ⊆ c := by
    intro y hy
    obtain ⟨_, t', ht'B, ht'x, rfl, _⟩ := (DOMAIN_1.fraenkel1_iff A _ y).mp hy
    exact (DOMAIN_1.imageSep_iff B F _ (F t')).mpr ⟨t', ht'B, ht'x, rfl⟩
  have hc1_sub_A : c1 ⊆ A := sch_FrSet0 A _
  have hx_fin : FINSET_1.isFinite x := ((FINSUB_1.def5 B x).mp hx).2
  have hc_fin : FINSET_1.isFinite c := sch_FraenkelFin F hx_fin
  have hc1_mem : c1 ∈ FINSUB_1.Fin A :=
    (FINSUB_1.def5 A c1).mpr ⟨hc1_sub_A, FINSET_1.th1 hc1_sub_c hc_fin⟩
  refine ⟨c1, hc1_mem, fun t htA => ?_⟩
  rw [DOMAIN_1.fraenkel1_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨htA, h⟩⟩

/-- Registration: `Funcs(A, B)` is finite when `A` and `B` are finite. -/
theorem funcs_isFinite {A B : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B) :
    FINSET_1.isFinite (FUNCT_2.Funcs A B) :=
  FINSET_1.th1 (th2 A B) (FINSET_1.bool_isFinite (FINSET_1.product_isFinite hA hB))

/-- `FRAENKEL:6` (unlabeled, `L791`). -/
theorem th6 {A B : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B) :
    FINSET_1.isFinite (FUNCT_2.Funcs A B) :=
  funcs_isFinite hA hB

/-- `FRAENKEL:sch ImFin`. -/
theorem sch_ImFin {A B X Y : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y)
    (hF : ∀ phi psi, phi ∈ FUNCT_2.Funcs A B → psi ∈ FUNCT_2.Funcs A B →
      RELAT_1.restrict phi X = RELAT_1.restrict psi X → F phi = F psi) :
    FINSET_1.isFinite
      (DOMAIN_1.imageSep (FUNCT_2.Funcs A B) F (fun phi => RELAT_1.image phi X ⊆ Y)) := by
  let Z := DOMAIN_1.imageSep (FUNCT_2.Funcs A B) F (fun phi => RELAT_1.image phi X ⊆ Y)
  change FINSET_1.isFinite Z
  by_cases hZ : Z = (∅ : TarskiSet.{u})
  · rw [hZ]
    exact FINSET_1.empty_isFinite
  · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hZ
    obtain ⟨phi0, hphi0, himg0, _⟩ := (DOMAIN_1.imageSep_iff _ F _ x0).mp hx0
    have hFF_ne : FUNCT_2.Funcs (A ∩ X) (B ∩ Y) ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨_, hfn0, heq0, hdom0, hrng0⟩ := (FUNCT_2.def2 A B phi0).mp hphi0
      subst heq0
      have hdom_res : RELAT_1.dom (RELAT_1.restrict phi0 X) = A ∩ X := by
        rw [RELAT_1.th61, hdom0]
      have hrng_res : RELAT_1.rng (RELAT_1.restrict phi0 X) ⊆ B ∩ Y := by
        intro y hy
        rw [RELAT_1.th115] at hy
        obtain ⟨u, hu_mem, _⟩ := (RELAT_1.def13 phi0 X y).mp hy
        have hyRng : y ∈ RELAT_1.rng phi0 := (RELAT_1.rng_iff phi0 y).mpr ⟨u, hu_mem⟩
        exact (XBOOLE_0.def4 B Y y).mpr ⟨hrng0 y hyRng, himg0 y hy⟩
      have hmem : RELAT_1.restrict phi0 X ∈ FUNCT_2.Funcs (A ∩ X) (B ∩ Y) :=
        (FUNCT_2.def2 _ _ _).mpr
          ⟨RELAT_1.restrict phi0 X, FUNCT_1.restrict_isFunction hfn0, rfl, hdom_res, hrng_res⟩
      intro hemp
      exact (XBOOLE_0.empty_iff _).mp (hemp ▸ hmem)
    let FF := FUNCT_2.Funcs (A ∩ X) (B ∩ Y)
    let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun f g =>
      ∀ phi, phi ∈ FUNCT_2.Funcs A B → RELAT_1.restrict phi X = f → g = F phi
    have hP : ∀ f, f ∈ FF → ∃ g, g ∈ Z ∧ P f g := by
      intro f hf
      have hBY_B : B ∩ Y ⊆ B := XBOOLE_1.th17
      have hAX_A : A ∩ X ⊆ A := XBOOLE_1.th17
      have hBY_Y : B ∩ Y ⊆ Y := by
        rw [XBOOLE_0.inter_comm]
        exact XBOOLE_1.th17
      obtain ⟨phi, hphi, hresAX⟩ := th4 hB hFF_ne hAX_A hBY_B hf
      have hresX : RELAT_1.restrict phi X = f := (th5 hphi).trans hresAX
      have himg : RELAT_1.image phi X ⊆ Y := by
        obtain ⟨_, _, heqf, _, hrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
        subst heqf
        rw [← RELAT_1.th115, hresX]
        exact XBOOLE_1.th1 hrng hBY_Y
      have hFmem : F phi ∈ Z :=
        (DOMAIN_1.imageSep_iff _ F _ (F phi)).mpr ⟨phi, hphi, himg, rfl⟩
      refine ⟨F phi, hFmem, fun psi hpsi hpsi_res => ?_⟩
      exact hF phi psi hphi hpsi (hresX.trans hpsi_res.symm)
    obtain ⟨G, hG, hGP⟩ := FUNCT_2.sch_FuncEx1 FF Z P hP
    have hZ_sub : Z ⊆ RELAT_1.image G FF := by
      intro y hy
      obtain ⟨phi, hphi, himg, rfl⟩ := (DOMAIN_1.imageSep_iff _ F _ y).mp hy
      obtain ⟨_, hg, heq_phi, hdom_g, hrng_g⟩ := (FUNCT_2.def2 A B phi).mp hphi
      subst heq_phi
      have hrng_res : RELAT_1.rng (RELAT_1.restrict phi X) ⊆ B ∩ Y := by
        intro w hw
        rw [RELAT_1.th115] at hw
        obtain ⟨u, hu_mem, _⟩ := (RELAT_1.def13 phi X w).mp hw
        have hwRng : w ∈ RELAT_1.rng phi := (RELAT_1.rng_iff phi w).mpr ⟨u, hu_mem⟩
        exact (XBOOLE_0.def4 B Y w).mpr ⟨hrng_g w hwRng, himg w hw⟩
      have hdom_res : RELAT_1.dom (RELAT_1.restrict phi X) = A ∩ X := by
        rw [RELAT_1.th61, hdom_g]
      have hres_mem : RELAT_1.restrict phi X ∈ FF :=
        (FUNCT_2.def2 _ _ _).mpr
          ⟨RELAT_1.restrict phi X, FUNCT_1.restrict_isFunction hg, rfl, hdom_res, hrng_res⟩
      have hdomG : RELAT_1.dom G = FF :=
        (FUNCT_2.def1 G FF Z).mp hG.2 |>.1 hZ
      have hGx : FUNCT_1.apply G (RELAT_1.restrict phi X) = F phi :=
        hGP (RELAT_1.restrict phi X) hres_mem phi hphi rfl
      exact (FUNCT_1.def6 hG.1.1.2).mpr
        ⟨RELAT_1.restrict phi X, hdomG ▸ hres_mem, hres_mem, hGx.symm⟩
    have hFF_fin : FINSET_1.isFinite FF :=
      funcs_isFinite (FINSET_1.inter_right_isFinite hX) (FINSET_1.inter_right_isFinite hY)
    exact FINSET_1.th1 hZ_sub (FINSET_1.th5 hG.1.1 hFF_fin)

/-! ## Choice schemes -/

/-- `FRAENKEL:sch FunctChoice`. -/
theorem sch_FunctChoice {A B x : TarskiSet.{u}}
    (_hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (_hx : x ∈ FINSUB_1.Fin A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ t, t ∈ A → t ∈ x → ∃ ff, ff ∈ B ∧ P t ff) :
    ∃ ff, FUNCT_2.isFunctionOf ff A B ∧
      ∀ t, t ∈ A → t ∈ x → P t (FUNCT_1.apply ff t) := by
  obtain ⟨b, hbB⟩ := XBOOLE_0.th7 hB
  let M := DOMAIN_1.imageSep A
    (fun tt => DOMAIN_1.fraenkel1 B (fun ff => P tt ff))
    (fun tt => tt ∈ x)
  have hM_ne : ∀ X, X ∈ M → X ≠ (∅ : TarskiSet.{u}) := by
    intro X hXM
    obtain ⟨t, htA, htx, rfl⟩ := (DOMAIN_1.imageSep_iff _ _ _ X).mp hXM
    obtain ⟨ff, hffB, hPt⟩ := hP t htA htx
    intro hemp
    have hmem : ff ∈ DOMAIN_1.fraenkel1 B (fun ff => P t ff) :=
      (DOMAIN_1.fraenkel1_iff B _ ff).mpr ⟨hffB, hPt⟩
    exact (XBOOLE_0.empty_iff ff).mp (hemp ▸ hmem)
  obtain ⟨Choice, _, _, hChoice⟩ := FUNCT_1.th111 hM_ne
  let Q : TarskiSet.{u} → TarskiSet.{u} → Prop := fun t y =>
    (t ∈ x → y = FUNCT_1.apply Choice (DOMAIN_1.fraenkel1 B (fun ff => P t ff))) ∧
    (t ∉ x → y = b)
  have hQ : ∀ t, t ∈ A → ∃ y, y ∈ B ∧ Q t y := by
    intro t htA
    by_cases htx : t ∈ x
    · let s := DOMAIN_1.fraenkel1 B (fun ff => P t ff)
      have hsM : s ∈ M :=
        (DOMAIN_1.imageSep_iff _ _ _ s).mpr ⟨t, htA, htx, rfl⟩
      have hCs : FUNCT_1.apply Choice s ∈ s := hChoice s hsM
      have hCB : FUNCT_1.apply Choice s ∈ B :=
        ((DOMAIN_1.fraenkel1_iff B _ _).mp hCs).1
      exact ⟨FUNCT_1.apply Choice s, hCB, fun _ => rfl, fun hnot => (hnot htx).elim⟩
    · exact ⟨b, hbB, fun h => (htx h).elim, fun _ => rfl⟩
  obtain ⟨f, hf, hfQ⟩ := FUNCT_2.sch_FuncEx1 A B Q hQ
  refine ⟨f, hf, fun t htA htx => ?_⟩
  let s := DOMAIN_1.fraenkel1 B (fun ff => P t ff)
  have hsM : s ∈ M :=
    (DOMAIN_1.imageSep_iff _ _ _ s).mpr ⟨t, htA, htx, rfl⟩
  have hft : FUNCT_1.apply f t = FUNCT_1.apply Choice s := (hfQ t htA).1 htx
  have hfs : FUNCT_1.apply f t ∈ s := hft ▸ hChoice s hsM
  exact ((DOMAIN_1.fraenkel1_iff B _ _).mp hfs).2

/-- `FRAENKEL:sch FuncsChoice`. -/
theorem sch_FuncsChoice {A B x : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ FINSUB_1.Fin A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ t, t ∈ A → t ∈ x → ∃ ff, ff ∈ B ∧ P t ff) :
    ∃ ff, ff ∈ FUNCT_2.Funcs A B ∧
      ∀ t, t ∈ A → t ∈ x → P t (FUNCT_1.apply ff t) := by
  obtain ⟨ff, hff, hval⟩ := sch_FunctChoice hA hB hx P hP
  exact ⟨ff, FUNCT_2.th8 hff (fun h => (hB h).elim), hval⟩

/-- `FRAENKEL:sch FraenkelFin9`. -/
theorem sch_FraenkelFin9 {A B X : TarskiSet.{u}}
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hX : FINSET_1.isFinite X)
    (huniq : ∀ w x y, w ∈ A → x ∈ B → y ∈ B → P w x → P w y → x = y) :
    FINSET_1.isFinite
      (DOMAIN_1.fraenkel1 B (fun x => ∃ w, w ∈ A ∧ P w x ∧ w ∈ X)) := by
  let Q : TarskiSet.{u} → TarskiSet.{u} → Prop := fun w y =>
    P w y ∧ w ∈ X ∧ y ∈ B
  obtain ⟨f, hf, hdom, hval⟩ :=
    PARTFUN1.sch_PartFuncEx A B Q
      (fun _ _ _ hQ => hQ.2.2)
      (fun w y1 y2 hw hQ1 hQ2 => huniq w y1 y2 hw hQ1.2.2 hQ2.2.2 hQ1.1 hQ2.1)
  have heq : DOMAIN_1.fraenkel1 B (fun x => ∃ w, w ∈ A ∧ P w x ∧ w ∈ X) =
      RELAT_1.image f X := by
    apply eq_of_mem
    intro x
    rw [DOMAIN_1.fraenkel1_iff, FUNCT_1.def6 hf.1.2]
    constructor
    · rintro ⟨hxB, w, hwA, hPwx, hwX⟩
      have hwDom : w ∈ RELAT_1.dom f :=
        (hdom w).mpr ⟨hwA, x, hPwx, hwX, hxB⟩
      have hQfw := hval w hwDom
      have hfx : FUNCT_1.apply f w = x :=
        huniq w (FUNCT_1.apply f w) x hwA hQfw.2.2 hxB hQfw.1 hPwx
      exact ⟨w, hwDom, hwX, hfx.symm⟩
    · rintro ⟨w, hwDom, hwX, rfl⟩
      have hwA : w ∈ A := ((hdom w).mp hwDom).1
      have hQfw := hval w hwDom
      exact ⟨hQfw.2.2, w, hwA, hQfw.1, hwX⟩
  rw [heq]
  exact FINSET_1.th5 hf.1 hX

end FRAENKEL
