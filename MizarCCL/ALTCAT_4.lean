module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_3
public import MizarCCL.ALTCAT_1
public import MizarCCL.ALTCAT_2
public import MizarCCL.ALTCAT_3
public import MizarCCL.FUNCTOR0
public import MizarCCL.FUNCTOR2

/-
Copyright (c) 1997-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# ALTCAT_4 — Categories Without Uniqueness of cod and dom: Morphisms, Functors, and Subcategories

Lean 4 translation of Mizar `ALTCAT_4` (Artur Kornilowicz, 1997).

Covers:
- Preliminaries (`Th1`–`Th6`, 3 cluster registrations);
- Initial, terminal, and zero objects (`Th7`–`Th12`);
- Properties of covariant and contravariant functors (`Th13`–`Th33`);
- Subcategories of morphisms (`Th34`–`Th40`, `AllMono`, `AllEpi`, `AllRetr`, `AllCoretr`,
  `AllIso`, 6 cluster registrations, and `Th41`–`Th59`).
-/

@[expose] public section

namespace ALTCAT_4

/-! ## Section 1: Preliminaries (`Th1`–`Th6`, 3 registrations) -/

/-- Cluster registration: in a `with_units` `AltCatStr`, `<^o, o^>` is non-empty. -/
theorem homSet_self_nonEmpty {C : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ALTCAT_1.homSet C.toAltGraph o o ≠ (∅ : TarskiSet.{u}) :=
  ALTCAT_1.th18 hu ho

/-- `ALTCAT_4:1` (`Th1`) — left cancellation by a left inverse. -/
theorem th1 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 o3 v u f : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) (ho3 : o3 ∈ C.carrier)
    (hv : v ∈ ALTCAT_1.homSet C.toAltGraph o1 o2)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph o2 o3)
    (hfinv : ALTCAT_3.inv C o2 o3 f ∈ ALTCAT_1.homSet C.toAltGraph o3 o2)
    (hu : u = ALTCAT_1.comp C o1 o2 o3 f v)
    (hinv : ALTCAT_1.comp C o2 o3 o2 (ALTCAT_3.inv C o2 o3 f) f = ALTCAT_1.idm C o2) :
    v = ALTCAT_1.comp C o1 o3 o2 (ALTCAT_3.inv C o2 o3 f) u := by
  have h12 : ALTCAT_1.homSet C.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.mem_nonempty hv
  rw [hu, ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho1 ho2 ho3 ho2 hv hf hfinv, hinv,
      ALTCAT_1.idm_left hCat.2.2 ho1 ho2 h12 hv]

/-- `ALTCAT_4:2` (`Th2`) — right cancellation by a right inverse. -/
theorem th2 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 o3 v u f : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) (ho3 : o3 ∈ C.carrier)
    (hv : v ∈ ALTCAT_1.homSet C.toAltGraph o2 o3)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2)
    (hfinv : ALTCAT_3.inv C o1 o2 f ∈ ALTCAT_1.homSet C.toAltGraph o2 o1)
    (hu : u = ALTCAT_1.comp C o1 o2 o3 v f)
    (hinv : ALTCAT_1.comp C o2 o1 o2 f (ALTCAT_3.inv C o1 o2 f) = ALTCAT_1.idm C o2) :
    v = ALTCAT_1.comp C o2 o1 o3 u (ALTCAT_3.inv C o1 o2 f) := by
  have h23 : ALTCAT_1.homSet C.toAltGraph o2 o3 ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.mem_nonempty hv
  rw [hu, ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho1 ho2 ho3 hfinv hf hv, hinv,
      (ALTCAT_1.idm_spec hCat.2.2 ho2).2 o3 ho3 h23 v hv]

/-- `ALTCAT_4:3` (`Th3`) — if `m` is iso, then `m"` is iso. -/
theorem th3 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier)
    (hm : m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2)
    (hiso : ALTCAT_3.isIso C o1 o2 m) :
    ALTCAT_3.isIso C o2 o1 (ALTCAT_3.inv C o1 o2 m) := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  have hinv_inv := ALTCAT_3.th3 hCat ho1 ho2 hm hret hcor
  have h2 := ALTCAT_3.th2 hCat ho1 ho2 hm hret hcor
  exact ⟨by rw [hinv_inv]; exact hm, by rw [hinv_inv]; exact h2.1, by rw [hinv_inv]; exact h2.2⟩

/-- `ALTCAT_4:4` (`Th4`) — `idm o` is epi and mono. -/
theorem th4 {C : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ALTCAT_3.isEpi C o o (ALTCAT_1.idm C o) ∧ ALTCAT_3.isMono C o o (ALTCAT_1.idm C o) := by
  constructor
  · intro o1 ho1 B C' hB hC' heq
    have hne := ALTCAT_1.mem_nonempty hB
    rw [(ALTCAT_1.idm_spec hu ho).2 o1 ho1 hne B hB,
        (ALTCAT_1.idm_spec hu ho).2 o1 ho1 hne C' hC'] at heq
    exact heq
  · intro o1 ho1 B C' hB hC' heq
    have hne := ALTCAT_1.mem_nonempty hB
    rw [ALTCAT_1.idm_left hu ho1 ho hne hB,
        ALTCAT_1.idm_left hu ho1 ho hne hC'] at heq
    exact heq

/-- Cluster registration: `idm o` is epi, mono, retraction, and coretraction. -/
theorem idm_epi_mono_retr_coretr {C : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ALTCAT_3.isEpi C o o (ALTCAT_1.idm C o) ∧ ALTCAT_3.isMono C o o (ALTCAT_1.idm C o) ∧
    ALTCAT_3.isRetraction C o o (ALTCAT_1.idm C o) ∧ ALTCAT_3.isCoretraction C o o (ALTCAT_1.idm C o) :=
  ⟨(th4 hu ho).1, (th4 hu ho).2, (ALTCAT_3.th1 hu ho).1, (ALTCAT_3.th1 hu ho).2⟩

/-- Cluster registration: in a category, `idm o` is iso. -/
theorem idm_iso {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ALTCAT_3.isIso C o o (ALTCAT_1.idm C o) :=
  (ALTCAT_3.th6 hCat ho ho (ALTCAT_1.th19 hCat.2.2 ho)).mpr (ALTCAT_3.th1 hCat.2.2 ho)

/-- `ALTCAT_4:5` (unlabeled `Th5`) — if `h * f = idm o1` and `f * g = idm o2`, then `g = h`. -/
theorem th5 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 f g h : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2)
    (hg : g ∈ ALTCAT_1.homSet C.toAltGraph o2 o1)
    (hh : h ∈ ALTCAT_1.homSet C.toAltGraph o2 o1)
    (h1 : ALTCAT_1.comp C o1 o2 o1 h f = ALTCAT_1.idm C o1)
    (h2 : ALTCAT_1.comp C o2 o1 o2 f g = ALTCAT_1.idm C o2) :
    g = h := by
  have h21 : ALTCAT_1.homSet C.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.mem_nonempty hg
  calc g = ALTCAT_1.comp C o2 o1 o1 (ALTCAT_1.idm C o1) g := (ALTCAT_1.idm_left hCat.2.2 ho2 ho1 h21 hg).symm
    _ = ALTCAT_1.comp C o2 o1 o1 (ALTCAT_1.comp C o1 o2 o1 h f) g := by rw [h1]
    _ = ALTCAT_1.comp C o2 o2 o1 h (ALTCAT_1.comp C o2 o1 o2 f g) :=
        (ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho1 ho2 ho1 hg hf hh).symm
    _ = ALTCAT_1.comp C o2 o2 o1 h (ALTCAT_1.idm C o2) := by rw [h2]
    _ = h := (ALTCAT_1.idm_spec hCat.2.2 ho2).2 o1 ho1 h21 h hh

/-- `ALTCAT_4:6` (unlabeled `Th6`) — if every morphism in `C` is a coretraction, then every
morphism is iso. -/
theorem th6 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2, o1 ∈ C.carrier → o2 ∈ C.carrier →
      ∀ f, f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 → ALTCAT_3.isCoretraction C o1 o2 f)
    {a b g : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hg : g ∈ ALTCAT_1.homSet C.toAltGraph a b) :
    ALTCAT_3.isIso C a b g := by
  have hgcor : ALTCAT_3.isCoretraction C a b g := hall a b ha hb g hg
  have hgret : ALTCAT_3.isRetraction C a b g := by
    obtain ⟨f, hf, hfg⟩ := hgcor
    have hba : ALTCAT_1.homSet C.toAltGraph b a ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.mem_nonempty hf
    have hfmono : ALTCAT_3.isMono C b a f :=
      ALTCAT_3.th16 hCat hb ha hf (hall b a hb ha f hf)
    have hbb : ALTCAT_1.homSet C.toAltGraph b b ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.th18 hCat.2.2 hb
    have hgf_mem : ALTCAT_1.comp C b a b g f ∈ ALTCAT_1.homSet C.toAltGraph b b :=
      ALTCAT_1.comp_mem C hb ha hb hg hf hbb
    have heq : ALTCAT_1.comp C b b a f (ALTCAT_1.comp C b a b g f) =
        ALTCAT_1.comp C b b a f (ALTCAT_1.idm C b) := by
      rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 hb ha hb ha hf hg hf, hfg,
          ALTCAT_1.idm_left hCat.2.2 hb ha hba hf,
          (ALTCAT_1.idm_spec hCat.2.2 hb).2 a ha hba f hf]
    exact ⟨f, hf, hfmono b hb (ALTCAT_1.comp C b a b g f) (ALTCAT_1.idm C b)
      hgf_mem (ALTCAT_1.th19 hCat.2.2 hb) heq⟩
  exact (ALTCAT_3.th6 hCat ha hb hg).mpr ⟨hgret, hgcor⟩

/-! ## Section 2: Initial, Terminal, and Zero Objects (`Th7`–`Th12`) -/

/-- `ALTCAT_4:7` (unlabeled `Th7`) — uniqueness of zero morphisms when `C` has a zero object. -/
theorem th7 {C : ALTCAT_1.AltCatStr.{u}}
    {o1 o2 m m' O : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) (hO : O ∈ C.carrier)
    (hO0 : ALTCAT_3.isZeroObj C.toAltGraph O)
    (hm : ALTCAT_3.isZeroMorph C o1 o2 m) (hm' : ALTCAT_3.isZeroMorph C o1 o2 m') :
    m = m' := by
  obtain ⟨a, ha, _⟩ := hO0.2 o1 ho1
  obtain ⟨b, hb, _⟩ := hO0.1 o2 ho2
  exact (hm O hO hO0 a b ha hb).trans (hm' O hO hO0 a b ha hb).symm

/-- `ALTCAT_4:8` (unlabeled `Th8`) — every morphism out of a terminal object is mono. -/
theorem th8 {C : ALTCAT_1.AltCatStr.{u}}
    {O A M : TarskiSet.{u}} (hOterm : ALTCAT_3.isTerminal C.toAltGraph O) :
    ALTCAT_3.isMono C O A M := by
  intro o ho a b ha hb _
  obtain ⟨N, _, huniq⟩ := (ALTCAT_3.th27 C.toAltGraph O).mp hOterm o ho
  exact (huniq a ha).symm.trans (huniq b hb)

/-- `ALTCAT_4:9` (unlabeled `Th9`) — every morphism into an initial object is epi. -/
theorem th9 {C : ALTCAT_1.AltCatStr.{u}}
    {O A M : TarskiSet.{u}} (hOinit : ALTCAT_3.isInitial C.toAltGraph O) :
    ALTCAT_3.isEpi C A O M := by
  intro o ho a b ha hb _
  obtain ⟨N, _, huniq⟩ := (ALTCAT_3.th25 C.toAltGraph O).mp hOinit o ho
  exact (huniq a ha).symm.trans (huniq b hb)

/-- `ALTCAT_4:10` (unlabeled `Th10`) — an object isomorphic to a terminal object is terminal. -/
theorem th10 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier)
    (hterm : ALTCAT_3.isTerminal C.toAltGraph o2) (hiso : ALTCAT_3.areIso C o1 o2) :
    ALTCAT_3.isTerminal C.toAltGraph o1 := by
  rw [ALTCAT_3.th27]
  obtain ⟨_, h21, f, hf, hfiso⟩ := hiso
  have ⟨hfret, hfcor⟩ := ALTCAT_3.th5 hfiso
  have hfinv_mem : ALTCAT_3.inv C o1 o2 f ∈ ALTCAT_1.homSet C.toAltGraph o2 o1 :=
    (ALTCAT_3.def4 hCat ho1 ho2 hf hfret hfcor).1
  intro o3 ho3
  obtain ⟨u, hu, huniq⟩ := (ALTCAT_3.th27 C.toAltGraph o2).mp hterm o3 ho3
  have h31 : ALTCAT_1.homSet C.toAltGraph o3 o1 ≠ (∅ : TarskiSet.{u}) :=
    hCat.1 o3 o2 o1 ho3 ho2 ho1 (ALTCAT_1.mem_nonempty hu) h21
  refine ⟨ALTCAT_1.comp C o3 o2 o1 (ALTCAT_3.inv C o1 o2 f) u,
    ALTCAT_1.comp_mem C ho3 ho2 ho1 hfinv_mem hu h31, fun v hv => ?_⟩
  have hfv : ALTCAT_1.comp C o3 o1 o2 f v = u :=
    (huniq _ (ALTCAT_1.comp_mem C ho3 ho1 ho2 hf hv (ALTCAT_1.mem_nonempty hu))).symm
  exact (th1 hCat ho3 ho1 ho2 hv hf hfinv_mem hfv.symm hfiso.2.2).symm

/-- `ALTCAT_4:11` (unlabeled `Th11`) — an object isomorphic to an initial object is initial. -/
theorem th11 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier)
    (hinit : ALTCAT_3.isInitial C.toAltGraph o1) (hiso : ALTCAT_3.areIso C o1 o2) :
    ALTCAT_3.isInitial C.toAltGraph o2 := by
  rw [ALTCAT_3.th25]
  obtain ⟨_, h21, f, hf, hfiso⟩ := hiso
  have ⟨hfret, hfcor⟩ := ALTCAT_3.th5 hfiso
  have hfinv_mem : ALTCAT_3.inv C o1 o2 f ∈ ALTCAT_1.homSet C.toAltGraph o2 o1 :=
    (ALTCAT_3.def4 hCat ho1 ho2 hf hfret hfcor).1
  intro o3 ho3
  obtain ⟨u, hu, huniq⟩ := (ALTCAT_3.th25 C.toAltGraph o1).mp hinit o3 ho3
  have h23 : ALTCAT_1.homSet C.toAltGraph o2 o3 ≠ (∅ : TarskiSet.{u}) :=
    hCat.1 o2 o1 o3 ho2 ho1 ho3 h21 (ALTCAT_1.mem_nonempty hu)
  refine ⟨ALTCAT_1.comp C o2 o1 o3 u (ALTCAT_3.inv C o1 o2 f),
    ALTCAT_1.comp_mem C ho2 ho1 ho3 hu hfinv_mem h23, fun v hv => ?_⟩
  have hvf : ALTCAT_1.comp C o1 o2 o3 v f = u :=
    (huniq _ (ALTCAT_1.comp_mem C ho1 ho2 ho3 hv hf (ALTCAT_1.mem_nonempty hu))).symm
  exact (th2 hCat ho1 ho2 ho3 hv hf hfinv_mem hvf.symm hfiso.2.1).symm

/-- `ALTCAT_4:12` (unlabeled `Th12`) — if `o1` is initial, `o2` is terminal, and `<^o2, o1^> ≠ {}`,
then `o2` is initial and `o1` is terminal. -/
theorem th12 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier)
    (hinit : ALTCAT_3.isInitial C.toAltGraph o1) (hterm : ALTCAT_3.isTerminal C.toAltGraph o2)
    (h21 : ALTCAT_1.homSet C.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u})) :
    ALTCAT_3.isInitial C.toAltGraph o2 ∧ ALTCAT_3.isTerminal C.toAltGraph o1 := by
  obtain ⟨l, hl, _⟩ := (ALTCAT_3.th25 C.toAltGraph o1).mp hinit o2 ho2
  obtain ⟨m, hm⟩ := XBOOLE_0.th7 h21
  constructor
  · rw [ALTCAT_3.th25]
    intro o3 ho3
    obtain ⟨M, hM, huniqM⟩ := (ALTCAT_3.th25 C.toAltGraph o1).mp hinit o3 ho3
    have h23 : ALTCAT_1.homSet C.toAltGraph o2 o3 ≠ (∅ : TarskiSet.{u}) :=
      hCat.1 o2 o1 o3 ho2 ho1 ho3 h21 (ALTCAT_1.mem_nonempty hM)
    refine ⟨ALTCAT_1.comp C o2 o1 o3 M m, ALTCAT_1.comp_mem C ho2 ho1 ho3 hM hm h23, fun M1 hM1 => ?_⟩
    obtain ⟨i2, _, huniqi2⟩ := (ALTCAT_3.th27 C.toAltGraph o2).mp hterm o2 ho2
    have hM_eq : M = ALTCAT_1.comp C o1 o2 o3 M1 l :=
      huniqM _ (ALTCAT_1.comp_mem C ho1 ho2 ho3 hM1 hl (ALTCAT_1.mem_nonempty hM))
    have hlm_eq : ALTCAT_1.comp C o2 o1 o2 l m = ALTCAT_1.idm C o2 :=
      (huniqi2 _ (ALTCAT_1.comp_mem C ho2 ho1 ho2 hl hm (ALTCAT_1.th18 hCat.2.2 ho2))).symm.trans
        (huniqi2 _ (ALTCAT_1.th19 hCat.2.2 ho2))
    rw [hM_eq, ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho1 ho2 ho3 hm hl hM1, hlm_eq,
        (ALTCAT_1.idm_spec hCat.2.2 ho2).2 o3 ho3 (ALTCAT_1.mem_nonempty hM1) M1 hM1]
  · rw [ALTCAT_3.th27]
    intro o3 ho3
    obtain ⟨M, hM, huniqM⟩ := (ALTCAT_3.th27 C.toAltGraph o2).mp hterm o3 ho3
    have h31 : ALTCAT_1.homSet C.toAltGraph o3 o1 ≠ (∅ : TarskiSet.{u}) :=
      hCat.1 o3 o2 o1 ho3 ho2 ho1 (ALTCAT_1.mem_nonempty hM) h21
    refine ⟨ALTCAT_1.comp C o3 o2 o1 m M, ALTCAT_1.comp_mem C ho3 ho2 ho1 hm hM h31, fun M1 hM1 => ?_⟩
    obtain ⟨i1, _, huniqi1⟩ := (ALTCAT_3.th25 C.toAltGraph o1).mp hinit o1 ho1
    have hM_eq : M = ALTCAT_1.comp C o3 o1 o2 l M1 :=
      huniqM _ (ALTCAT_1.comp_mem C ho3 ho1 ho2 hl hM1 (ALTCAT_1.mem_nonempty hM))
    have hml_eq : ALTCAT_1.comp C o1 o2 o1 m l = ALTCAT_1.idm C o1 :=
      (huniqi1 _ (ALTCAT_1.comp_mem C ho1 ho2 ho1 hm hl (ALTCAT_1.th18 hCat.2.2 ho1))).symm.trans
        (huniqi1 _ (ALTCAT_1.th19 hCat.2.2 ho1))
    rw [hM_eq, ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho3 ho1 ho2 ho1 hM1 hl hm, hml_eq,
        ALTCAT_1.idm_left hCat.2.2 ho3 ho1 (ALTCAT_1.mem_nonempty hM1) hM1]

/-! ## Section 3: Properties of Functors (`Th13`–`Th33`) -/

/-- `ALTCAT_4:13` (`Th13`) — a contravariant functor preserves identity morphisms. -/
theorem th13 {A B : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (_hcon : FUNCTOR0.isContravariantFunctor F)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    FUNCTOR0.morphMap F a a (ALTCAT_1.idm A a) =
      ALTCAT_1.idm B (FUNCTOR0.objMap F.toBimapStr a) :=
  hF.2.1 a ha

/-- `ALTCAT_4:14` (`Th14`) — a Contravariant `FunctorStr` is full iff `Morph-Map(F, o2, o1)` is onto
for all `o1, o2`. -/
theorem th14 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr C1.toAltGraph C2.toAltGraph}
    (hcon : FUNCTOR0.isContravariant F.toBimapStr) :
    FUNCTOR0.isFull F ↔
      ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
        RELAT_1.rng (FUNCT_1.apply F.MorphMap (TARSKI.pair o2 o1)) =
          ALTCAT_1.homSet C2.toAltGraph (FUNCTOR0.objMap F.toBimapStr o1)
            (FUNCTOR0.objMap F.toBimapStr o2) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hO_fn := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hcomp_at : ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
      FUNCT_1.apply (RELAT_1.comp F.ObjectMap C2.Arrows) (TARSKI.pair o2 o1) =
        ALTCAT_1.homSet C2.toAltGraph (FUNCTOR0.objMap F.toBimapStr o1)
          (FUNCTOR0.objMap F.toBimapStr o2) := by
    intro o1 o2 ho1 ho2
    have hp : TARSKI.pair o2 o1 ∈ ZFMISC_1.product C1.carrier C1.carrier := ZFMISC_1.th87.mpr ⟨ho2, ho1⟩
    have hp_domO : TARSKI.pair o2 o1 ∈ RELAT_1.dom F.ObjectMap :=
      (FUNCT_2.functionOf_dom_eq F.objectMap_bif hC2p).symm ▸ hp
    have hOp : FUNCT_1.apply F.ObjectMap (TARSKI.pair o2 o1) ∈ ZFMISC_1.product C2.carrier C2.carrier :=
      FUNCT_2.th5 F.objectMap_bif hC2p hp
    have hp_comp : TARSKI.pair o2 o1 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
      (FUNCT_1.th11 hO_fn.2).mpr ⟨hp_domO, C2.arrows_mss.2.symm ▸ hOp⟩
    rw [FUNCT_1.th12 hO_fn.2 C2.arrows_mss.1.2 hp_comp,
        FUNCTOR0.th23 hC1 hC2 F.toBimapStr hcon ho2 ho1]
    rfl
  constructor
  · intro hfull o1 o2 ho1 ho2
    rw [← hcomp_at o1 o2 ho1 ho2]
    exact hfull (TARSKI.pair o2 o1) (ZFMISC_1.th87.mpr ⟨ho2, ho1⟩)
  · intro honto p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨o2, o1, ho2, ho1, rfl⟩
    rw [hcomp_at o1 o2 ho1 ho2]
    exact honto o1 o2 ho1 ho2

/-- `ALTCAT_4:15` (`Th15`) — a Contravariant `FunctorStr` is faithful iff `Morph-Map(F, o2, o1)`
is one-to-one for all `o1, o2`. -/
theorem th15 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr C1.toAltGraph C2.toAltGraph} :
    FUNCTOR0.isFaithful F ↔
      ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
        FUNCT_1.isOneToOne (FUNCT_1.apply F.MorphMap (TARSKI.pair o2 o1)) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hM := (FUNCTOR0.def4 hC2p).mp F.morphMap_untrans
  constructor
  · intro hfaith o1 o2 ho1 ho2
    exact hfaith (TARSKI.pair o2 o1) (hM.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho2, ho1⟩)
  · intro h11 p hp
    have hp' : p ∈ ZFMISC_1.product C1.carrier C1.carrier := hM.1.2 ▸ hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨o2, o1, ho2, ho1, rfl⟩
    exact h11 o1 o2 ho1 ho2

/-- `ALTCAT_4:16` (`Th16`) — for a full feasible Covariant `FunctorStr`, every morphism `F.o1 → F.o2`
lifts to a morphism `o1 → o2` when `<^o1, o2^> ≠ {}`. -/
theorem th16 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr C1.toAltGraph C2.toAltGraph}
    (hcov : FUNCTOR0.isCovariant F.toBimapStr) (hfull : FUNCTOR0.isFull F)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    {o1 o2 Fm : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (h12 : ALTCAT_1.homSet C1.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}))
    (hFm : Fm ∈ ALTCAT_1.homSet C2.toAltGraph (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.objMap F.toBimapStr o2)) :
    ∃ m, m ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 ∧ Fm = FUNCTOR0.morphMap F o1 o2 m := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hO_fn := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp : TARSKI.pair o1 o2 ∈ ZFMISC_1.product C1.carrier C1.carrier := ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  have hp_domO : TARSKI.pair o1 o2 ∈ RELAT_1.dom F.ObjectMap :=
    (FUNCT_2.functionOf_dom_eq F.objectMap_bif hC2p).symm ▸ hp
  have hOp : FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2) ∈ ZFMISC_1.product C2.carrier C2.carrier :=
    FUNCT_2.th5 F.objectMap_bif hC2p hp
  have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
    (FUNCT_1.th11 hO_fn.2).mpr ⟨hp_domO, C2.arrows_mss.2.symm ▸ hOp⟩
  have hrng : RELAT_1.rng (FUNCT_1.apply F.MorphMap (TARSKI.pair o1 o2)) =
      ALTCAT_1.homSet C2.toAltGraph (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2) := by
    have h := hfull (TARSKI.pair o1 o2) hp
    rw [FUNCT_1.th12 hO_fn.2 C2.arrows_mss.1.2 hp_comp,
        FUNCTOR0.th22 hC1 hC2 F.toBimapStr hcov ho1 ho2] at h
    exact h
  have hfn := FUNCTOR0.MorphMap_cov_isFunctionOf hC1 hC2 F hcov ho1 ho2
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom := FUNCT_2.functionOf_dom_eq hfn
    ((FUNCTOR0.def18 hC1 hC2 F.toBimapStr hcov).mp hfeas o1 o2 ho1 ho2 h12)
  rcases (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hFm) with ⟨m, hm, hmeq⟩
  exact ⟨m, hdom ▸ hm, hmeq⟩

/-- `ALTCAT_4:17` (`Th17`) — for a full feasible Contravariant `FunctorStr`, every morphism
`F.o2 → F.o1` lifts to a morphism `o1 → o2` when `<^o1, o2^> ≠ {}`. -/
theorem th17 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr C1.toAltGraph C2.toAltGraph}
    (hcon : FUNCTOR0.isContravariant F.toBimapStr) (hfull : FUNCTOR0.isFull F)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    {o1 o2 Fm : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (h12 : ALTCAT_1.homSet C1.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}))
    (hFm : Fm ∈ ALTCAT_1.homSet C2.toAltGraph (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.objMap F.toBimapStr o1)) :
    ∃ m, m ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 ∧ Fm = FUNCTOR0.morphMap F o1 o2 m := by
  have hrng := (th14 hC1 hC2 hcon).mp hfull o2 o1 ho2 ho1
  have hfn := FUNCTOR0.MorphMap_contra_isFunctionOf hC1 hC2 F hcon ho1 ho2
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom := FUNCT_2.functionOf_dom_eq hfn
    ((FUNCTOR0.def19 hC1 hC2 F.toBimapStr hcon).mp hfeas o1 o2 ho1 ho2 h12)
  rcases (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hFm) with ⟨m, hm, hmeq⟩
  exact ⟨m, hdom ▸ hm, hmeq⟩

/-- `ALTCAT_4:18` (`Th18`) — a covariant functor preserves retractions. -/
theorem th18 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hret : ALTCAT_3.isRetraction A o1 o2 a) :
    ALTCAT_3.isRetraction B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  obtain ⟨b, hb, hab⟩ := hret
  have h21B := (FUNCTOR0.def18 hA hB F.toBimapStr hcov.1).mp hF.1 o2 o1 ho2 ho1 (ALTCAT_1.mem_nonempty hb)
  refine ⟨FUNCTOR0.morphMap F o2 o1 b, FUNCTOR0.morphMap_cov_mem hA hB F hcov.1 ho2 ho1 h21B hb, ?_⟩
  unfold ALTCAT_3.isRightInverseOf ALTCAT_3.isLeftInverseOf
  rw [← (FUNCTOR0.def23 hA hB F hcov.1 hF.1).mp hcov.2 o2 o1 o2 b a ho2 ho1 ho2 hb ha, hab,
      FUNCTOR2.th1 hF hcov ho2]

/-- `ALTCAT_4:19` (`Th19`) — a covariant functor preserves coretractions. -/
theorem th19 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hcor : ALTCAT_3.isCoretraction A o1 o2 a) :
    ALTCAT_3.isCoretraction B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  obtain ⟨b, hb, hba⟩ := hcor
  have h21B := (FUNCTOR0.def18 hA hB F.toBimapStr hcov.1).mp hF.1 o2 o1 ho2 ho1 (ALTCAT_1.mem_nonempty hb)
  refine ⟨FUNCTOR0.morphMap F o2 o1 b, FUNCTOR0.morphMap_cov_mem hA hB F hcov.1 ho2 ho1 h21B hb, ?_⟩
  unfold ALTCAT_3.isLeftInverseOf
  rw [← (FUNCTOR0.def23 hA hB F hcov.1 hF.1).mp hcov.2 o1 o2 o1 a b ho1 ho2 ho1 ha hb, hba,
      FUNCTOR2.th1 hF hcov ho1]

/-- `ALTCAT_4:20` (`Th20`) — a covariant functor preserves isomorphisms. -/
theorem th20 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatB : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hiso : ALTCAT_3.isIso A o1 o2 a) :
    ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  have h12B := (FUNCTOR0.def18 hA hB F.toBimapStr hcov.1).mp hF.1 o1 o2 ho1 ho2 (ALTCAT_1.mem_nonempty ha)
  exact (ALTCAT_3.th6 hCatB (FUNCTOR0.objMap_mem hB F.toBimapStr ho1) (FUNCTOR0.objMap_mem hB F.toBimapStr ho2)
    (FUNCTOR0.morphMap_cov_mem hA hB F hcov.1 ho1 ho2 h12B ha)).mpr
    ⟨th18 hA hB hF hcov ho1 ho2 ha hret, th19 hA hB hF hcov ho1 ho2 ha hcor⟩

/-- `ALTCAT_4:21` (unlabeled `Th21`) — a covariant functor preserves `are_iso`. -/
theorem th21 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatB : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hiso : ALTCAT_3.areIso A o1 o2) :
    ALTCAT_3.areIso B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2) := by
  obtain ⟨h12, h21, a, ha, haiso⟩ := hiso
  have h12B := (FUNCTOR0.def18 hA hB F.toBimapStr hcov.1).mp hF.1 o1 o2 ho1 ho2 h12
  have h21B := (FUNCTOR0.def18 hA hB F.toBimapStr hcov.1).mp hF.1 o2 o1 ho2 ho1 h21
  exact ⟨h12B, h21B, FUNCTOR0.morphMap F o1 o2 a,
    FUNCTOR0.morphMap_cov_mem hA hB F hcov.1 ho1 ho2 h12B ha,
    th20 hA hB hCatB hF hcov ho1 ho2 ha haiso⟩

/-- `ALTCAT_4:22` (`Th22`) — a contravariant functor maps retractions to coretractions. -/
theorem th22 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hret : ALTCAT_3.isRetraction A o1 o2 a) :
    ALTCAT_3.isCoretraction B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  obtain ⟨b, hb, hab⟩ := hret
  have h12B := (FUNCTOR0.def19 hA hB F.toBimapStr hcon.1).mp hF.1 o2 o1 ho2 ho1 (ALTCAT_1.mem_nonempty hb)
  refine ⟨FUNCTOR0.morphMap F o2 o1 b, FUNCTOR0.morphMap_contra_mem hA hB F hcon.1 ho2 ho1 h12B hb, ?_⟩
  unfold ALTCAT_3.isLeftInverseOf
  rw [← (FUNCTOR0.def24 hA hB F hcon.1 hF.1).mp hcon.2 o2 o1 o2 b a ho2 ho1 ho2 hb ha, hab,
      th13 hF hcon ho2]

/-- `ALTCAT_4:23` (`Th23`) — a contravariant functor maps coretractions to retractions. -/
theorem th23 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hcor : ALTCAT_3.isCoretraction A o1 o2 a) :
    ALTCAT_3.isRetraction B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  obtain ⟨b, hb, hba⟩ := hcor
  have h12B := (FUNCTOR0.def19 hA hB F.toBimapStr hcon.1).mp hF.1 o2 o1 ho2 ho1 (ALTCAT_1.mem_nonempty hb)
  refine ⟨FUNCTOR0.morphMap F o2 o1 b, FUNCTOR0.morphMap_contra_mem hA hB F hcon.1 ho2 ho1 h12B hb, ?_⟩
  unfold ALTCAT_3.isRightInverseOf ALTCAT_3.isLeftInverseOf
  rw [← (FUNCTOR0.def24 hA hB F hcon.1 hF.1).mp hcon.2 o1 o2 o1 a b ho1 ho2 ho1 ha hb, hba,
      th13 hF hcon ho1]

/-- `ALTCAT_4:24` (`Th24`) — a contravariant functor preserves isomorphisms. -/
theorem th24 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatB : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hiso : ALTCAT_3.isIso A o1 o2 a) :
    ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a) := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  have h21B := (FUNCTOR0.def19 hA hB F.toBimapStr hcon.1).mp hF.1 o1 o2 ho1 ho2 (ALTCAT_1.mem_nonempty ha)
  exact (ALTCAT_3.th6 hCatB (FUNCTOR0.objMap_mem hB F.toBimapStr ho2) (FUNCTOR0.objMap_mem hB F.toBimapStr ho1)
    (FUNCTOR0.morphMap_contra_mem hA hB F hcon.1 ho1 ho2 h21B ha)).mpr
    ⟨th23 hA hB hF hcon ho1 ho2 ha hcor, th22 hA hB hF hcon ho1 ho2 ha hret⟩

/-- `ALTCAT_4:25` (unlabeled `Th25`) — a contravariant functor preserves `are_iso` (reversing order). -/
theorem th25 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatB : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hiso : ALTCAT_3.areIso A o1 o2) :
    ALTCAT_3.areIso B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1) := by
  obtain ⟨h12, h21, a, ha, haiso⟩ := hiso
  have h21B := (FUNCTOR0.def19 hA hB F.toBimapStr hcon.1).mp hF.1 o1 o2 ho1 ho2 h12
  have h12B := (FUNCTOR0.def19 hA hB F.toBimapStr hcon.1).mp hF.1 o2 o1 ho2 ho1 h21
  exact ⟨h21B, h12B, FUNCTOR0.morphMap F o1 o2 a,
    FUNCTOR0.morphMap_contra_mem hA hB F hcon.1 ho1 ho2 h21B ha,
    th24 hA hB hCatB hF hcon ho1 ho2 ha haiso⟩

/-- Helper: faithfulness injects `morphMap F o1 o2`. -/
private theorem faithful_morphMap_inj {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 m1 m2 : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm1 : m1 ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hm2 : m2 ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (heq : FUNCTOR0.morphMap F o1 o2 m1 = FUNCTOR0.morphMap F o1 o2 m2) :
    m1 = m2 := by
  have h11 : FUNCT_1.isOneToOne (FUNCT_1.apply F.MorphMap (TARSKI.pair o1 o2)) :=
    (th15 hB).mp hfaith o2 o1 ho2 ho1
  have h12 : ALTCAT_1.homSet A.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}) := ALTCAT_1.mem_nonempty hm1
  rcases hF.2.2 with ⟨hcov, _⟩ | ⟨hcon, _⟩
  · have hfn := FUNCTOR0.MorphMap_cov_isFunctionOf hA hB F hcov ho1 ho2
    have hdom := FUNCT_2.functionOf_dom_eq hfn
      ((FUNCTOR0.def18 hA hB F.toBimapStr hcov).mp hF.1 o1 o2 ho1 ho2 h12)
    exact h11 m1 m2 (hdom.symm ▸ hm1) (hdom.symm ▸ hm2) heq
  · have hfn := FUNCTOR0.MorphMap_contra_isFunctionOf hA hB F hcon ho1 ho2
    have hdom := FUNCT_2.functionOf_dom_eq hfn
      ((FUNCTOR0.def19 hA hB F.toBimapStr hcon).mp hF.1 o1 o2 ho1 ho2 h12)
    exact h11 m1 m2 (hdom.symm ▸ hm1) (hdom.symm ▸ hm2) heq

/-- `ALTCAT_4:26` (`Th26`) — a full faithful covariant functor reflects retractions. -/
theorem th26 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hret : ALTCAT_3.isRetraction B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isRetraction A o1 o2 a := by
  obtain ⟨Fb, hFb, hFab⟩ := hret
  obtain ⟨b, hb, rfl⟩ := th16 hA hB hcov.1 hfull hF.1 ho2 ho1 h21 hFb
  refine ⟨b, hb, faithful_morphMap_inj hA hB hF hfaith ho2 ho2
    (ALTCAT_1.comp_mem A ho2 ho1 ho2 ha hb (hTA o2 o1 o2 ho2 ho1 ho2 h21 (ALTCAT_1.mem_nonempty ha)))
    (ALTCAT_1.th19 hUA ho2) ?_⟩
  rw [(FUNCTOR0.def23 hA hB F hcov.1 hF.1).mp hcov.2 o2 o1 o2 b a ho2 ho1 ho2 hb ha,
      FUNCTOR2.th1 hF hcov ho2]
  exact hFab

/-- `ALTCAT_4:27` (`Th27`) — a full faithful covariant functor reflects coretractions. -/
theorem th27 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hcor : ALTCAT_3.isCoretraction B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isCoretraction A o1 o2 a := by
  obtain ⟨Fb, hFb, hFba⟩ := hcor
  obtain ⟨b, hb, rfl⟩ := th16 hA hB hcov.1 hfull hF.1 ho2 ho1 h21 hFb
  refine ⟨b, hb, faithful_morphMap_inj hA hB hF hfaith ho1 ho1
    (ALTCAT_1.comp_mem A ho1 ho2 ho1 hb ha (hTA o1 o2 o1 ho1 ho2 ho1 (ALTCAT_1.mem_nonempty ha) h21))
    (ALTCAT_1.th19 hUA ho1) ?_⟩
  rw [(FUNCTOR0.def23 hA hB F hcov.1 hF.1).mp hcov.2 o1 o2 o1 a b ho1 ho2 ho1 ha hb,
      FUNCTOR2.th1 hF hcov ho1]
  exact hFba

/-- `ALTCAT_4:28` (`Th28`) — a full faithful covariant functor reflects isomorphisms. -/
theorem th28 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatA : ALTCAT_3.isCategory A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hiso : ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isIso A o1 o2 a := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  exact (ALTCAT_3.th6 hCatA ho1 ho2 ha).mpr
    ⟨th26 hA hB hCatA.1 hCatA.2.2 hF hcov hfull hfaith ho1 ho2 ha h21 hret,
     th27 hA hB hCatA.1 hCatA.2.2 hF hcov hfull hfaith ho1 ho2 ha h21 hcor⟩

/-- `ALTCAT_4:29` (unlabeled `Th29`) — a full faithful covariant functor reflects `are_iso`. -/
theorem th29 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatA : ALTCAT_3.isCategory A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (h12 : ALTCAT_1.homSet A.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}))
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hiso : ALTCAT_3.areIso B (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)) :
    ALTCAT_3.areIso A o1 o2 := by
  obtain ⟨_, _, Fa, hFa, hFaiso⟩ := hiso
  obtain ⟨a, ha, rfl⟩ := th16 hA hB hcov.1 hfull hF.1 ho1 ho2 h12 hFa
  exact ⟨h12, h21, a, ha, th28 hA hB hCatA hF hcov hfull hfaith ho1 ho2 ha h21 hFaiso⟩

/-- `ALTCAT_4:30` (`Th30`) — a full faithful contravariant functor reflects retractions to coretractions. -/
theorem th30 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hret : ALTCAT_3.isRetraction B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isCoretraction A o1 o2 a := by
  obtain ⟨Fb, hFb, hFab⟩ := hret
  obtain ⟨b, hb, rfl⟩ := th17 hA hB hcon.1 hfull hF.1 ho2 ho1 h21 hFb
  refine ⟨b, hb, faithful_morphMap_inj hA hB hF hfaith ho1 ho1
    (ALTCAT_1.comp_mem A ho1 ho2 ho1 hb ha (hTA o1 o2 o1 ho1 ho2 ho1 (ALTCAT_1.mem_nonempty ha) h21))
    (ALTCAT_1.th19 hUA ho1) ?_⟩
  rw [(FUNCTOR0.def24 hA hB F hcon.1 hF.1).mp hcon.2 o1 o2 o1 a b ho1 ho2 ho1 ha hb,
      th13 hF hcon ho1]
  exact hFab

/-- `ALTCAT_4:31` (`Th31`) — a full faithful contravariant functor reflects coretractions to retractions. -/
theorem th31 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hcor : ALTCAT_3.isCoretraction B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isRetraction A o1 o2 a := by
  obtain ⟨Fb, hFb, hFba⟩ := hcor
  obtain ⟨b, hb, rfl⟩ := th17 hA hB hcon.1 hfull hF.1 ho2 ho1 h21 hFb
  refine ⟨b, hb, faithful_morphMap_inj hA hB hF hfaith ho2 ho2
    (ALTCAT_1.comp_mem A ho2 ho1 ho2 ha hb (hTA o2 o1 o2 ho2 ho1 ho2 h21 (ALTCAT_1.mem_nonempty ha)))
    (ALTCAT_1.th19 hUA ho2) ?_⟩
  rw [(FUNCTOR0.def24 hA hB F hcon.1 hF.1).mp hcon.2 o2 o1 o2 b a ho2 ho1 ho2 hb ha,
      th13 hF hcon ho2]
  exact hFba

/-- `ALTCAT_4:32` (`Th32`) — a full faithful contravariant functor reflects isomorphisms. -/
theorem th32 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatA : ALTCAT_3.isCategory A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 a : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (ha : a ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hiso : ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)
      (FUNCTOR0.morphMap F o1 o2 a)) :
    ALTCAT_3.isIso A o1 o2 a := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  exact (ALTCAT_3.th6 hCatA ho1 ho2 ha).mpr
    ⟨th31 hA hB hCatA.1 hCatA.2.2 hF hcon hfull hfaith ho1 ho2 ha h21 hcor,
     th30 hA hB hCatA.1 hCatA.2.2 hF hcon hfull hfaith ho1 ho2 ha h21 hret⟩

/-- `ALTCAT_4:33` (unlabeled `Th33`) — a full faithful contravariant functor reflects `are_iso`. -/
theorem th33 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCatA : ALTCAT_3.isCategory A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcon : FUNCTOR0.isContravariantFunctor F)
    (hfull : FUNCTOR0.isFull F) (hfaith : FUNCTOR0.isFaithful F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (h12 : ALTCAT_1.homSet A.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}))
    (h21 : ALTCAT_1.homSet A.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}))
    (hiso : ALTCAT_3.areIso B (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1)) :
    ALTCAT_3.areIso A o1 o2 := by
  obtain ⟨_, _, Fa, hFa, hFaiso⟩ := hiso
  obtain ⟨a, ha, rfl⟩ := th17 hA hB hcon.1 hfull hF.1 ho1 ho2 h12 hFa
  exact ⟨h12, h21, a, ha, th32 hA hB hCatA hF hcon hfull hfaith ho1 ho2 ha h21 hFaiso⟩

/-! ## Section 4: Subcategories of Morphisms (`Th34`–`Th59`, `Def1`–`Def5`, 6 registrations) -/

/-- `ALTCAT_4:34` (`Th34`) — a `SubCatStr` with the same carrier and arrows is full. -/
theorem th34 {C D : ALTCAT_1.AltCatStr.{u}}
    (hc : C.carrier = D.carrier) (ha : C.Arrows = D.Arrows) :
    ALTCAT_2.isFull C D := by
  unfold ALTCAT_2.isFull
  rw [← hc, ← ha, ← C.arrows_mss.2, RELAT_1.th69 C.arrows_mss.1.1]

/-- `ALTCAT_4:35` (`Th35`) — a `SubCatStr` with the same carrier and arrows is id-inheriting. -/
theorem th35 {C D : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    (hc : C.carrier = D.carrier) (ha : C.Arrows = D.Arrows) :
    ALTCAT_2.isIdInheriting C D := by
  intro o ho
  unfold ALTCAT_1.homSet
  rw [← ha]
  exact ALTCAT_1.th19 hu (hc.symm ▸ ho)

/-- Cluster registration: every category `C` has a full non-empty strict subcategory (namely `C` itself). -/
theorem exists_full_nonEmpty_subcategory {C : ALTCAT_1.AltCatStr.{u}}
    (hC : C.carrier ≠ (∅ : TarskiSet.{u})) (hCat : ALTCAT_3.isCategory C) :
    ∃ D : ALTCAT_1.AltCatStr.{u},
      D.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_2.isSubcategory C D ∧ ALTCAT_2.isFull C D :=
  ⟨C, hC, ⟨ALTCAT_2.th20 C, th35 hCat.2.2 rfl rfl, hCat.1⟩, ALTCAT_2.self_isFull C⟩

/-- `ALTCAT_4:36` (`Th36`) — transitivity of `subcategory`. -/
theorem th36 {C B A : ALTCAT_1.AltCatStr.{u}}
    (hu : ALTCAT_1.isWithUnits C)
    (hBC : ALTCAT_2.isSubcategory C B) (hAB : ALTCAT_2.isSubcategory B A) :
    ALTCAT_2.isSubcategory C A := by
  refine ⟨ALTCAT_2.th21 hAB.1 hBC.1, fun o ho => ?_, hAB.2.2⟩
  rw [← ALTCAT_2.th34 hu hBC (hAB.1.1 o ho)]
  exact hAB.2.1 o ho

/-- `ALTCAT_4:37` (`Th37`) — mono and epi are inherited by transitive `SubCatStr`s. -/
theorem th37 {C D : ALTCAT_1.AltCatStr.{u}}
    (hD : ALTCAT_2.isSubCatStr C D) (htrD : ALTCAT_1.isTransitive D.toAltGraph)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier)
    (hm : m ∈ ALTCAT_1.homSet D.toAltGraph o1 o2) :
    (ALTCAT_3.isMono C o1 o2 m → ALTCAT_3.isMono D o1 o2 m) ∧
    (ALTCAT_3.isEpi C o1 o2 m → ALTCAT_3.isEpi D o1 o2 m) := by
  constructor
  · intro hmono o ho a b ha hb heq
    have haC := ALTCAT_2.th33 hD ho ho1 ha
    have hbC := ALTCAT_2.th33 hD ho ho1 hb
    rw [← ALTCAT_2.th32 hD htrD ho ho1 ho2 ha hm,
        ← ALTCAT_2.th32 hD htrD ho ho1 ho2 hb hm] at heq
    exact hmono o (hD.1 o ho) a b haC hbC heq
  · intro hepi o ho a b ha hb heq
    have haC := ALTCAT_2.th33 hD ho2 ho ha
    have hbC := ALTCAT_2.th33 hD ho2 ho hb
    rw [← ALTCAT_2.th32 hD htrD ho1 ho2 ho hm ha,
        ← ALTCAT_2.th32 hD htrD ho1 ho2 ho hm hb] at heq
    exact hepi o (hD.1 o ho) a b haC hbC heq

/-- `ALTCAT_4:38` (`Th38`) — `is_left_inverse_of` and `is_right_inverse_of` agree in a subcategory. -/
theorem th38 {C D : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C) (hsub : ALTCAT_2.isSubcategory C D)
    {o1 o2 m m1 : TarskiSet.{u}}
    (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier)
    (hm : m ∈ ALTCAT_1.homSet D.toAltGraph o1 o2)
    (hm1 : m1 ∈ ALTCAT_1.homSet D.toAltGraph o2 o1) :
    (ALTCAT_3.isLeftInverseOf C o1 o2 m m1 ↔ ALTCAT_3.isLeftInverseOf D o1 o2 m m1) ∧
    (ALTCAT_3.isRightInverseOf C o2 o1 m m1 ↔ ALTCAT_3.isRightInverseOf D o2 o1 m m1) := by
  constructor
  · unfold ALTCAT_3.isLeftInverseOf
    rw [ALTCAT_2.th32 hsub.1 hsub.2.2 ho2 ho1 ho2 hm1 hm,
        ALTCAT_2.th34 hCat.2.2 hsub ho2]
  · unfold ALTCAT_3.isRightInverseOf ALTCAT_3.isLeftInverseOf
    rw [ALTCAT_2.th32 hsub.1 hsub.2.2 ho1 ho2 ho1 hm hm1,
        ALTCAT_2.th34 hCat.2.2 hsub ho1]

/-- Helper: a subcategory of a category is itself a category. -/
theorem subcategory_isCategory {C D : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C) (hsub : ALTCAT_2.isSubcategory C D) :
    ALTCAT_3.isCategory D :=
  ⟨hsub.2.2,
   ALTCAT_2.transitive_subCatStr_associative hCat.2.1 hsub.1 hsub.2.2,
   ALTCAT_2.idInheriting_transitive_withUnits hCat.2.2 hsub.1 hsub.2.1 hsub.2.2⟩

/-- Helper: in a full subcategory, hom-sets equal those of the ambient category. -/
theorem full_homSet_eq {C D : ALTCAT_1.AltCatStr.{u}}
    (hfull : ALTCAT_2.isFull C D) {o1 o2 : TarskiSet.{u}}
    (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier) :
    ALTCAT_1.homSet D.toAltGraph o1 o2 = ALTCAT_1.homSet C.toAltGraph o1 o2 := by
  unfold ALTCAT_1.homSet
  rw [hfull]
  exact FUNCT_1.th49 C.arrows_mss.1.2 (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)

/-- `ALTCAT_4:39` (unlabeled `Th39`) — in a full subcategory, retraction, coretraction, and iso
are inherited from `C` to `D`. -/
theorem th39 {C D : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C) (hsub : ALTCAT_2.isSubcategory C D)
    (hfull : ALTCAT_2.isFull C D)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier)
    (hm : m ∈ ALTCAT_1.homSet D.toAltGraph o1 o2) :
    (ALTCAT_3.isRetraction C o1 o2 m → ALTCAT_3.isRetraction D o1 o2 m) ∧
    (ALTCAT_3.isCoretraction C o1 o2 m → ALTCAT_3.isCoretraction D o1 o2 m) ∧
    (ALTCAT_3.isIso C o1 o2 m → ALTCAT_3.isIso D o1 o2 m) := by
  have h21_eq := full_homSet_eq hfull ho2 ho1
  have hret : ALTCAT_3.isRetraction C o1 o2 m → ALTCAT_3.isRetraction D o1 o2 m := by
    rintro ⟨f, hf, hfm⟩
    have hfD : f ∈ ALTCAT_1.homSet D.toAltGraph o2 o1 := h21_eq.symm ▸ hf
    exact ⟨f, hfD, (th38 hCat hsub ho2 ho1 hfD hm).2.mp hfm⟩
  have hcor : ALTCAT_3.isCoretraction C o1 o2 m → ALTCAT_3.isCoretraction D o1 o2 m := by
    rintro ⟨f, hf, hfm⟩
    have hfD : f ∈ ALTCAT_1.homSet D.toAltGraph o2 o1 := h21_eq.symm ▸ hf
    exact ⟨f, hfD, (th38 hCat hsub ho2 ho1 hfD hm).1.mp hfm⟩
  refine ⟨hret, hcor, fun hiso => ?_⟩
  have ⟨hr, hc⟩ := ALTCAT_3.th5 hiso
  exact (ALTCAT_3.th6 (subcategory_isCategory hCat hsub) ho1 ho2 hm).mpr ⟨hret hr, hcor hc⟩

/-- `ALTCAT_4:40` (`Th40`) — in any subcategory, retraction, coretraction, and iso reflect from `D` to `C`. -/
theorem th40 {C D : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C) (hsub : ALTCAT_2.isSubcategory C D)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier)
    (hm : m ∈ ALTCAT_1.homSet D.toAltGraph o1 o2) :
    (ALTCAT_3.isRetraction D o1 o2 m → ALTCAT_3.isRetraction C o1 o2 m) ∧
    (ALTCAT_3.isCoretraction D o1 o2 m → ALTCAT_3.isCoretraction C o1 o2 m) ∧
    (ALTCAT_3.isIso D o1 o2 m → ALTCAT_3.isIso C o1 o2 m) := by
  have hret : ALTCAT_3.isRetraction D o1 o2 m → ALTCAT_3.isRetraction C o1 o2 m := by
    rintro ⟨f, hfD, hfm⟩
    exact ⟨f, ALTCAT_2.th33 hsub.1 ho2 ho1 hfD, (th38 hCat hsub ho2 ho1 hfD hm).2.mpr hfm⟩
  have hcor : ALTCAT_3.isCoretraction D o1 o2 m → ALTCAT_3.isCoretraction C o1 o2 m := by
    rintro ⟨f, hfD, hfm⟩
    exact ⟨f, ALTCAT_2.th33 hsub.1 ho2 ho1 hfD, (th38 hCat hsub ho2 ho1 hfD hm).1.mpr hfm⟩
  refine ⟨hret, hcor, fun hiso => ?_⟩
  have ⟨hr, hc⟩ := ALTCAT_3.th5 hiso
  exact (ALTCAT_3.th6 hCat (hsub.1.1 o1 ho1) (hsub.1.1 o2 ho2) (ALTCAT_2.th33 hsub.1 ho1 ho2 hm)).mpr
    ⟨hret hr, hcor hc⟩

/-- Generic wide subcategory builder for a morphism property `P` closed under composition. -/
noncomputable def wideSubCat (C : ALTCAT_1.AltCatStr.{u})
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP_comp : ∀ o1 o2 o3 f g, o1 ∈ C.carrier → o2 ∈ C.carrier → o3 ∈ C.carrier →
      f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 → g ∈ ALTCAT_1.homSet C.toAltGraph o2 o3 →
      P o1 o2 f → P o2 o3 g → P o1 o3 (ALTCAT_1.comp C o1 o2 o3 g f)) :
    ALTCAT_1.AltCatStr.{u} :=
  let Ob := C.carrier
  let Arr := PBOOLE.msLambda (ZFMISC_1.product Ob Ob) (fun p =>
    AXIOMS.sep (FUNCT_1.apply C.Arrows p) (P (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  let Cmp := PBOOLE.msLambda (ZFMISC_1.product3 Ob Ob Ob) (fun q =>
    RELAT_1.restrict (FUNCT_1.apply C.Comp q)
      (ZFMISC_1.product
        (FUNCT_1.apply Arr (TARSKI.pair (XTUPLE_0.snd3 q) (XTUPLE_0.thd3 q)))
        (FUNCT_1.apply Arr (TARSKI.pair (XTUPLE_0.fst3 q) (XTUPLE_0.snd3 q)))))
  have hArr_ms : PBOOLE.isManySortedSet (ZFMISC_1.product Ob Ob) Arr :=
    PBOOLE.msLambda_isManySortedSet _ _
  have hArr_at : ∀ {a b : TarskiSet.{u}} (ha : a ∈ Ob) (hb : b ∈ Ob),
      FUNCT_1.apply Arr (TARSKI.pair a b) =
        AXIOMS.sep (ALTCAT_1.homSet C.toAltGraph a b) (P a b) := by
    intro a b ha hb
    dsimp only [Arr]
    rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩),
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rfl
  have hCmp_bin : ALTCAT_1.isBinComp Ob Arr Cmp := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun q hq => ?_⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hq with ⟨ab, c, hab, hc, rfl⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hq_eq : TARSKI.pair (TARSKI.pair a b) c = XTUPLE_0.triple a b c := rfl
    rw [hq_eq, ALTCAT_1.brace2_spec.2 a b c ha hb hc, ALTCAT_1.brace1_spec.2 a b c ha hb hc]
    dsimp only [Cmp]
    rw [PBOOLE.msLambda_apply _ (hq_eq ▸ hq)]
    have h1 : XTUPLE_0.fst3 (XTUPLE_0.triple a b c) = a := by
      simp [XTUPLE_0.fst3, XTUPLE_0.triple, XTUPLE_0.fst_pair]
    have h2 : XTUPLE_0.snd3 (XTUPLE_0.triple a b c) = b := by
      simp [XTUPLE_0.snd3, XTUPLE_0.triple, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have h3 : XTUPLE_0.thd3 (XTUPLE_0.triple a b c) = c := by
      simp [XTUPLE_0.thd3, XTUPLE_0.triple, XTUPLE_0.snd_pair]
    rw [h1, h2, h3]
    have hCfn := C.comp_bin.2 (XTUPLE_0.triple a b c) (hq_eq ▸ hq)
    rw [ALTCAT_1.brace2_spec.2 a b c ha hb hc, ALTCAT_1.brace1_spec.2 a b c ha hb hc] at hCfn
    have hCfun := FUNCT_2.functionOf_isFunction hCfn
    let DomR := ZFMISC_1.product (FUNCT_1.apply Arr (TARSKI.pair b c)) (FUNCT_1.apply Arr (TARSKI.pair a b))
    have hDomR_sub : DomR ⊆ ZFMISC_1.product (ALTCAT_1.homSet C.toAltGraph b c) (ALTCAT_1.homSet C.toAltGraph a b) := by
      intro w hw
      rcases (ZFMISC_1.def2 _ _ _).mp hw with ⟨g, f, hg, hf, rfl⟩
      rw [hArr_at hb hc, AXIOMS.sep_iff] at hg
      rw [hArr_at ha hb, AXIOMS.sep_iff] at hf
      exact ZFMISC_1.th87.mpr ⟨hg.1, hf.1⟩
    by_cases hDom_empty : DomR = (∅ : TarskiSet.{u})
    · have hres0 : RELAT_1.restrict (FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c)) DomR = (∅ : TarskiSet.{u}) := by
        rw [hDom_empty]
        exact RELAT_1.th41 (FUNCT_1.restrict_isFunction hCfun).1
          (Or.inl (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp ((RELAT_1.th57.mp hx).1)))
      change FUNCT_2.isFunctionOf (RELAT_1.restrict (FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c)) DomR) DomR _
      rw [hres0, hDom_empty]
      exact FUNCT_2.functionOf_of FUNCT_1.empty_isFunction (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩; exact (XBOOLE_0.empty_iff _).mp hy) (fun _ hy => by rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hx⟩; exact ((XBOOLE_0.empty_iff _).mp hx).elim)
    · obtain ⟨w0, hw0⟩ := XBOOLE_0.th7 hDom_empty
      rcases (ZFMISC_1.def2 _ _ _).mp hw0 with ⟨g0, f0, hg0, hf0, rfl⟩
      rw [hArr_at hb hc, AXIOMS.sep_iff] at hg0
      rw [hArr_at ha hb, AXIOMS.sep_iff] at hf0
      have hCac_ne : ALTCAT_1.homSet C.toAltGraph a c ≠ (∅ : TarskiSet.{u}) :=
        hTr a b c ha hb hc (ALTCAT_1.mem_nonempty hf0.1) (ALTCAT_1.mem_nonempty hg0.1)
      have hCdom : RELAT_1.dom (FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c)) =
          ZFMISC_1.product (ALTCAT_1.homSet C.toAltGraph b c) (ALTCAT_1.homSet C.toAltGraph a b) :=
        FUNCT_2.functionOf_dom_eq hCfn hCac_ne
      have hRdom : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c)) DomR) = DomR :=
        RELAT_1.th62 (hCdom.symm ▸ hDomR_sub)
      refine FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hCfun) hRdom fun y hy => ?_
      rcases (RELAT_1.rng_iff _ y).mp hy with ⟨w, hwy⟩
      have hwDom : w ∈ DomR := ((RELAT_1.def11 _ _ w y).mp hwy).1
      have hwyC : TARSKI.pair w y ∈ FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c) :=
        ((RELAT_1.def11 _ _ w y).mp hwy).2
      have hy_eq : y = FUNCT_1.apply (FUNCT_1.apply C.Comp (XTUPLE_0.triple a b c)) w :=
        ((FUNCT_1.th1 hCfun.2).mp hwyC).2
      rcases (ZFMISC_1.def2 _ _ _).mp hwDom with ⟨g, f, hg, hf, rfl⟩
      rw [hArr_at hb hc, AXIOMS.sep_iff] at hg
      rw [hArr_at ha hb, AXIOMS.sep_iff] at hf
      rw [hArr_at ha hc, AXIOMS.sep_iff, hy_eq]
      exact ⟨ALTCAT_1.comp_mem C ha hb hc hg.1 hf.1 hCac_ne,
        hP_comp a b c f g ha hb hc hf.1 hg.1 hf.2 hg.2⟩
  { carrier := Ob
    Arrows := Arr
    arrows_mss := hArr_ms
    Comp := Cmp
    comp_bin := hCmp_bin }

theorem wideSubCat_carrier (C : ALTCAT_1.AltCatStr.{u})
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp) :
    (wideSubCat C hTr P hP_comp).carrier = C.carrier := rfl

theorem wideSubCat_homSet {C : ALTCAT_1.AltCatStr.{u}}
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) :
    ALTCAT_1.homSet (wideSubCat C hTr P hP_comp).toAltGraph o1 o2 =
      AXIOMS.sep (ALTCAT_1.homSet C.toAltGraph o1 o2) (P o1 o2) := by
  unfold ALTCAT_1.homSet wideSubCat
  dsimp only
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩),
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem wideSubCat_mem_homSet {C : ALTCAT_1.AltCatStr.{u}}
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) :
    m ∈ ALTCAT_1.homSet (wideSubCat C hTr P hP_comp).toAltGraph o1 o2 ↔
      m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ P o1 o2 m := by
  rw [wideSubCat_homSet hTr P hP_comp ho1 ho2, AXIOMS.sep_iff]

theorem wideSubCat_isSubCatStr (C : ALTCAT_1.AltCatStr.{u})
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp) :
    ALTCAT_2.isSubCatStr C (wideSubCat C hTr P hP_comp) := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · refine ⟨(wideSubCat C hTr P hP_comp).arrows_mss.2.symm ▸ C.arrows_mss.2.symm ▸ (fun _ h => h), fun p hp => ?_⟩
    have hp' : p ∈ ZFMISC_1.product C.carrier C.carrier := (wideSubCat C hTr P hP_comp).arrows_mss.2 ▸ hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨a, b, ha, hb, rfl⟩
    intro m hm
    exact ((wideSubCat_mem_homSet hTr P hP_comp ha hb).mp hm).1
  · refine ⟨(wideSubCat C hTr P hP_comp).comp_bin.1.2.symm ▸ C.comp_bin.1.2.symm ▸ (fun _ h => h), fun q hq => ?_⟩
    have hq' : q ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier :=
      (wideSubCat C hTr P hP_comp).comp_bin.1.2 ▸ hq
    unfold wideSubCat; dsimp only
    rw [PBOOLE.msLambda_apply _ hq']
    exact fun z hz => by rcases (RELAT_1.restrict_isRelation _ _) z hz with ⟨w, y, rfl⟩; exact ((RELAT_1.def11 _ _ w y).mp hz).2

theorem wideSubCat_isTransitive (C : ALTCAT_1.AltCatStr.{u})
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp) :
    ALTCAT_1.isTransitive (wideSubCat C hTr P hP_comp).toAltGraph := by
  intro o1 o2 o3 ho1 ho2 ho3 h12 h23
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 h12
  obtain ⟨g, hg⟩ := XBOOLE_0.th7 h23
  rw [wideSubCat_mem_homSet hTr P hP_comp ho1 ho2] at hf
  rw [wideSubCat_mem_homSet hTr P hP_comp ho2 ho3] at hg
  have h13C : ALTCAT_1.homSet C.toAltGraph o1 o3 ≠ (∅ : TarskiSet.{u}) :=
    hTr o1 o2 o3 ho1 ho2 ho3 (ALTCAT_1.mem_nonempty hf.1) (ALTCAT_1.mem_nonempty hg.1)
  exact ALTCAT_1.mem_nonempty ((wideSubCat_mem_homSet hTr P hP_comp ho1 ho3).mpr
    ⟨ALTCAT_1.comp_mem C ho1 ho2 ho3 hg.1 hf.1 h13C,
     hP_comp o1 o2 o3 f g ho1 ho2 ho3 hf.1 hg.1 hf.2 hg.2⟩)

theorem wideSubCat_isSubcategory (C : ALTCAT_1.AltCatStr.{u})
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (hP_comp)
    (hP_id : ∀ o, o ∈ C.carrier → ALTCAT_1.idm C o ∈ ALTCAT_1.homSet C.toAltGraph o o ∧ P o o (ALTCAT_1.idm C o)) :
    ALTCAT_2.isSubcategory C (wideSubCat C hTr P hP_comp) :=
  ⟨wideSubCat_isSubCatStr C hTr P hP_comp,
   fun o ho => (wideSubCat_mem_homSet hTr P hP_comp ho ho).mpr (hP_id o ho),
   wideSubCat_isTransitive C hTr P hP_comp⟩

theorem wideSubCat_sub_of_imp {C : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C)
    {P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop}
    {hP_comp hQ_comp}
    (hP_id : ∀ o, o ∈ C.carrier → ALTCAT_1.idm C o ∈ ALTCAT_1.homSet C.toAltGraph o o ∧ P o o (ALTCAT_1.idm C o))
    (hQ_id : ∀ o, o ∈ C.carrier → ALTCAT_1.idm C o ∈ ALTCAT_1.homSet C.toAltGraph o o ∧ Q o o (ALTCAT_1.idm C o))
    (himp : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      P o1 o2 m → Q o1 o2 m) :
    ALTCAT_2.isSubcategory (wideSubCat C hCat.1 Q hQ_comp) (wideSubCat C hCat.1 P hP_comp) := by
  let DP := wideSubCat C hCat.1 P hP_comp
  let DQ := wideSubCat C hCat.1 Q hQ_comp
  have hQsub := wideSubCat_isSubcategory C hCat.1 Q hQ_comp hQ_id
  have harr_sub : ∀ a b, a ∈ C.carrier → b ∈ C.carrier →
      ALTCAT_1.homSet DP.toAltGraph a b ⊆ ALTCAT_1.homSet DQ.toAltGraph a b := by
    intro a b ha hb m hm
    have hm' := (wideSubCat_mem_homSet hCat.1 P hP_comp ha hb).mp hm
    exact (wideSubCat_mem_homSet hCat.1 Q hQ_comp ha hb).mpr ⟨hm'.1, himp a b m ha hb hm'.1 hm'.2⟩
  refine ⟨⟨fun _ h => h, ?_, ?_⟩, ?_, wideSubCat_isTransitive C hCat.1 P hP_comp⟩
  · refine ⟨DP.arrows_mss.2.symm ▸ DQ.arrows_mss.2.symm ▸ (fun _ h => h), fun p hp => ?_⟩
    have hp' : p ∈ ZFMISC_1.product C.carrier C.carrier := DP.arrows_mss.2 ▸ hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨a, b, ha, hb, rfl⟩
    exact harr_sub a b ha hb
  · refine ⟨DP.comp_bin.1.2.symm ▸ DQ.comp_bin.1.2.symm ▸ (fun _ h => h), fun q hq => ?_⟩
    have hq' : q ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier := DP.comp_bin.1.2 ▸ hq
    rcases (ZFMISC_1.def2 _ _ _).mp hq' with ⟨ab, c, hab, hc, rfl⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
    dsimp only [DP, DQ, wideSubCat]
    rw [PBOOLE.msLambda_apply _ hq', PBOOLE.msLambda_apply _ hq']
    have hCrel := (FUNCT_2.functionOf_isFunction (C.comp_bin.2 _ hq')).1
    intro z hz
    rcases (RELAT_1.restrict_isRelation _ _) z hz with ⟨w, y, rfl⟩
    have h1 := (RELAT_1.def11 _ _ w y).mp hz
    refine (RELAT_1.def11 _ _ w y).mpr ⟨?_, h1.2⟩
    rcases (ZFMISC_1.def2 _ _ _).mp h1.1 with ⟨g, f, hg, hf, rfl⟩
    have hfst : XTUPLE_0.fst3 (TARSKI.pair (TARSKI.pair a b) c) = a := by
      simp [XTUPLE_0.fst3, XTUPLE_0.fst_pair]
    have hsnd : XTUPLE_0.snd3 (TARSKI.pair (TARSKI.pair a b) c) = b := by
      simp [XTUPLE_0.snd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hthd : XTUPLE_0.thd3 (TARSKI.pair (TARSKI.pair a b) c) = c := by
      simp [XTUPLE_0.thd3, XTUPLE_0.snd_pair]
    simp only [hfst, hsnd, hthd] at hg hf ⊢
    exact ZFMISC_1.th87.mpr ⟨harr_sub b c hb hc g hg, harr_sub a b ha hb f hf⟩
  · intro o ho
    rw [ALTCAT_2.th34 hCat.2.2 hQsub ho]
    exact (wideSubCat_mem_homSet hCat.1 P hP_comp ho ho).mpr (hP_id o ho)

theorem wideSubCat_eq_self {C : ALTCAT_1.AltCatStr.{u}}
    (hTr : ALTCAT_1.isTransitive C.toAltGraph)
    {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop} {hP_comp}
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 → P o1 o2 m) :
    C = wideSubCat C hTr P hP_comp := by
  let D := wideSubCat C hTr P hP_comp
  have hCD : ALTCAT_2.isSubCatStr C D := wideSubCat_isSubCatStr C hTr P hP_comp
  have harr_eq : D.Arrows = C.Arrows := by
    refine FUNCT_1.th2 D.arrows_mss.1 C.arrows_mss.1 (D.arrows_mss.2.trans C.arrows_mss.2.symm) fun p hp => ?_
    have hp' : p ∈ ZFMISC_1.product C.carrier C.carrier := D.arrows_mss.2 ▸ hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨a, b, ha, hb, rfl⟩
    apply TARSKI.extensionality; intro m
    rw [show FUNCT_1.apply D.Arrows (TARSKI.pair a b) = ALTCAT_1.homSet D.toAltGraph a b from rfl,
        wideSubCat_mem_homSet hTr P hP_comp ha hb]
    exact ⟨fun h => h.1, fun hm => ⟨hm, hall a b m ha hb hm⟩⟩
  have hDC : ALTCAT_2.isSubCatStr D C := by
    refine ⟨fun _ h => h, harr_eq ▸ ALTCAT_2.ccSub_refl C.Arrows, ?_⟩
    refine ⟨C.comp_bin.1.2.symm ▸ D.comp_bin.1.2.symm ▸ (fun _ h => h), fun q hq => ?_⟩
    have hq' : q ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier := C.comp_bin.1.2 ▸ hq
    rcases (ZFMISC_1.def2 _ _ _).mp hq' with ⟨ab, c, hab, hc, rfl⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hq_eq : TARSKI.pair (TARSKI.pair a b) c = XTUPLE_0.triple a b c := rfl
    dsimp only [D, wideSubCat]
    rw [PBOOLE.msLambda_apply _ hq']
    have hCfn := C.comp_bin.2 _ hq'
    rw [hq_eq, ALTCAT_1.brace2_spec.2 a b c ha hb hc, ALTCAT_1.brace1_spec.2 a b c ha hb hc] at hCfn
    have hCfun := FUNCT_2.functionOf_isFunction hCfn
    have hfst : XTUPLE_0.fst3 (TARSKI.pair (TARSKI.pair a b) c) = a := by simp [XTUPLE_0.fst3, XTUPLE_0.fst_pair]
    have hsnd : XTUPLE_0.snd3 (TARSKI.pair (TARSKI.pair a b) c) = b := by simp [XTUPLE_0.snd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hthd : XTUPLE_0.thd3 (TARSKI.pair (TARSKI.pair a b) c) = c := by simp [XTUPLE_0.thd3, XTUPLE_0.snd_pair]
    rw [hfst, hsnd, hthd]
    have hA1 : FUNCT_1.apply D.Arrows (TARSKI.pair b c) = ALTCAT_1.homSet C.toAltGraph b c := by
      rw [harr_eq]; rfl
    have hA2 : FUNCT_1.apply D.Arrows (TARSKI.pair a b) = ALTCAT_1.homSet C.toAltGraph a b := by
      rw [harr_eq]; rfl
    rw [show FUNCT_1.apply (PBOOLE.msLambda (ZFMISC_1.product C.carrier C.carrier) _) (TARSKI.pair b c) =
          FUNCT_1.apply D.Arrows (TARSKI.pair b c) from rfl,
        show FUNCT_1.apply (PBOOLE.msLambda (ZFMISC_1.product C.carrier C.carrier) _) (TARSKI.pair a b) =
          FUNCT_1.apply D.Arrows (TARSKI.pair a b) from rfl,
        hA1, hA2]
    intro z hz
    rcases hCfun.1 z hz with ⟨w, y, rfl⟩
    refine (RELAT_1.def11 _ _ w y).mpr ⟨?_, hz⟩
    exact (ZFMISC_1.th87.mp (hCfn.1.2 _ hz)).1
  exact ALTCAT_2.th22 hDC hCD

/-- `ALTCAT_4:def 1` (`Def1`) — `AllMono C`, the wide subcategory of all monomorphisms of `C`. -/
noncomputable def AllMono (C : ALTCAT_1.AltCatStr.{u}) (hCat : ALTCAT_3.isCategory C) : ALTCAT_1.AltCatStr.{u} :=
  wideSubCat C hCat.1 (fun o1 o2 m => ALTCAT_3.isMono C o1 o2 m)
    (fun _o1 _o2 _o3 _f _g ho1 ho2 ho3 hf hg hmf hmg =>
      ALTCAT_3.th9 hCat.2.1 hCat.1 ho1 ho2 ho3 hf hg hmf hmg)

theorem def1 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    (AllMono C hCat).carrier = C.carrier ∧
    ALTCAT_2.isSubCatStr C (AllMono C hCat) ∧
    ALTCAT_1.isTransitive (AllMono C hCat).toAltGraph ∧
    ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier →
      (m ∈ ALTCAT_1.homSet (AllMono C hCat).toAltGraph o1 o2 ↔
        m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ ALTCAT_3.isMono C o1 o2 m) :=
  ⟨rfl, wideSubCat_isSubCatStr C hCat.1 _ _, wideSubCat_isTransitive C hCat.1 _ _,
   fun _ _ _ ho1 ho2 => wideSubCat_mem_homSet hCat.1 _ _ ho1 ho2⟩

/-- Cluster registration: `AllMono C` is an id-inheriting subcategory (hence a category). -/
theorem AllMono_isSubcategory {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory C (AllMono C hCat) :=
  wideSubCat_isSubcategory C hCat.1 _ _ fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (th4 hCat.2.2 ho).2⟩

/-- `ALTCAT_4:def 2` (`Def2`) — `AllEpi C`, the wide subcategory of all epimorphisms of `C`. -/
noncomputable def AllEpi (C : ALTCAT_1.AltCatStr.{u}) (hCat : ALTCAT_3.isCategory C) : ALTCAT_1.AltCatStr.{u} :=
  wideSubCat C hCat.1 (fun o1 o2 m => ALTCAT_3.isEpi C o1 o2 m)
    (fun _o1 _o2 _o3 _f _g ho1 ho2 ho3 hf hg hef heg =>
      ALTCAT_3.th10 hCat.2.1 hCat.1 ho1 ho2 ho3 hf hg hef heg)

theorem def2 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    (AllEpi C hCat).carrier = C.carrier ∧
    ALTCAT_2.isSubCatStr C (AllEpi C hCat) ∧
    ALTCAT_1.isTransitive (AllEpi C hCat).toAltGraph ∧
    ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier →
      (m ∈ ALTCAT_1.homSet (AllEpi C hCat).toAltGraph o1 o2 ↔
        m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ ALTCAT_3.isEpi C o1 o2 m) :=
  ⟨rfl, wideSubCat_isSubCatStr C hCat.1 _ _, wideSubCat_isTransitive C hCat.1 _ _,
   fun _ _ _ ho1 ho2 => wideSubCat_mem_homSet hCat.1 _ _ ho1 ho2⟩

/-- Cluster registration: `AllEpi C` is an id-inheriting subcategory. -/
theorem AllEpi_isSubcategory {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory C (AllEpi C hCat) :=
  wideSubCat_isSubcategory C hCat.1 _ _ fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (th4 hCat.2.2 ho).1⟩

/-- `ALTCAT_4:def 3` (`Def3`) — `AllRetr C`, the wide subcategory of all retractions of `C`. -/
noncomputable def AllRetr (C : ALTCAT_1.AltCatStr.{u}) (hCat : ALTCAT_3.isCategory C) : ALTCAT_1.AltCatStr.{u} :=
  wideSubCat C hCat.1 (fun o1 o2 m => ALTCAT_3.isRetraction C o1 o2 m)
    (fun _o1 _o2 _o3 _f _g ho1 ho2 ho3 hf hg hrf hrg =>
      ALTCAT_3.th18 hCat ho1 ho2 ho3 hf hg hrf hrg)

theorem def3 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    (AllRetr C hCat).carrier = C.carrier ∧
    ALTCAT_2.isSubCatStr C (AllRetr C hCat) ∧
    ALTCAT_1.isTransitive (AllRetr C hCat).toAltGraph ∧
    ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier →
      (m ∈ ALTCAT_1.homSet (AllRetr C hCat).toAltGraph o1 o2 ↔
        m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ ALTCAT_3.isRetraction C o1 o2 m) :=
  ⟨rfl, wideSubCat_isSubCatStr C hCat.1 _ _, wideSubCat_isTransitive C hCat.1 _ _,
   fun _ _ _ ho1 ho2 => wideSubCat_mem_homSet hCat.1 _ _ ho1 ho2⟩

/-- Cluster registration: `AllRetr C` is an id-inheriting subcategory. -/
theorem AllRetr_isSubcategory {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory C (AllRetr C hCat) :=
  wideSubCat_isSubcategory C hCat.1 _ _ fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).1⟩

/-- `ALTCAT_4:def 4` (`Def4`) — `AllCoretr C`, the wide subcategory of all coretractions of `C`. -/
noncomputable def AllCoretr (C : ALTCAT_1.AltCatStr.{u}) (hCat : ALTCAT_3.isCategory C) : ALTCAT_1.AltCatStr.{u} :=
  wideSubCat C hCat.1 (fun o1 o2 m => ALTCAT_3.isCoretraction C o1 o2 m)
    (fun _o1 _o2 _o3 _f _g ho1 ho2 ho3 hf hg hcf hcg =>
      ALTCAT_3.th19 hCat ho1 ho2 ho3 hf hg hcf hcg)

theorem def4 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    (AllCoretr C hCat).carrier = C.carrier ∧
    ALTCAT_2.isSubCatStr C (AllCoretr C hCat) ∧
    ALTCAT_1.isTransitive (AllCoretr C hCat).toAltGraph ∧
    ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier →
      (m ∈ ALTCAT_1.homSet (AllCoretr C hCat).toAltGraph o1 o2 ↔
        m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ ALTCAT_3.isCoretraction C o1 o2 m) :=
  ⟨rfl, wideSubCat_isSubCatStr C hCat.1 _ _, wideSubCat_isTransitive C hCat.1 _ _,
   fun _ _ _ ho1 ho2 => wideSubCat_mem_homSet hCat.1 _ _ ho1 ho2⟩

/-- Cluster registration: `AllCoretr C` is an id-inheriting subcategory. -/
theorem AllCoretr_isSubcategory {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory C (AllCoretr C hCat) :=
  wideSubCat_isSubcategory C hCat.1 _ _ fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).2⟩

/-- `ALTCAT_4:def 5` (`Def5`) — `AllIso C`, the wide subcategory of all isomorphisms of `C`. -/
noncomputable def AllIso (C : ALTCAT_1.AltCatStr.{u}) (hCat : ALTCAT_3.isCategory C) : ALTCAT_1.AltCatStr.{u} :=
  wideSubCat C hCat.1 (fun o1 o2 m => ALTCAT_3.isIso C o1 o2 m)
    (fun _o1 _o2 _o3 _f _g ho1 ho2 ho3 hf hg hif hig =>
      (ALTCAT_3.th7 hCat ho1 ho2 ho3 hf hg hif hig).1)

theorem def5 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    (AllIso C hCat).carrier = C.carrier ∧
    ALTCAT_2.isSubCatStr C (AllIso C hCat) ∧
    ALTCAT_1.isTransitive (AllIso C hCat).toAltGraph ∧
    ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier →
      (m ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph o1 o2 ↔
        m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 ∧ ALTCAT_3.isIso C o1 o2 m) :=
  ⟨rfl, wideSubCat_isSubCatStr C hCat.1 _ _, wideSubCat_isTransitive C hCat.1 _ _,
   fun _ _ _ ho1 ho2 => wideSubCat_mem_homSet hCat.1 _ _ ho1 ho2⟩

/-- Cluster registration: `AllIso C` is an id-inheriting subcategory. -/
theorem AllIso_isSubcategory {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory C (AllIso C hCat) :=
  wideSubCat_isSubcategory C hCat.1 _ _ fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, idm_iso hCat ho⟩

/-- `ALTCAT_4:41` (`Th41`) — `AllIso C` is a subcategory of `AllRetr C`. -/
theorem th41 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory (AllRetr C hCat) (AllIso C hCat) :=
  wideSubCat_sub_of_imp hCat
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, idm_iso hCat ho⟩)
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).1⟩)
    (fun _ _ _ _ _ _ hiso => (ALTCAT_3.th5 hiso).1)

/-- `ALTCAT_4:42` (`Th42`) — `AllIso C` is a subcategory of `AllCoretr C`. -/
theorem th42 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory (AllCoretr C hCat) (AllIso C hCat) :=
  wideSubCat_sub_of_imp hCat
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, idm_iso hCat ho⟩)
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).2⟩)
    (fun _ _ _ _ _ _ hiso => (ALTCAT_3.th5 hiso).2)

/-- `ALTCAT_4:43` (`Th43`) — `AllCoretr C` is a subcategory of `AllMono C`. -/
theorem th43 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory (AllMono C hCat) (AllCoretr C hCat) :=
  wideSubCat_sub_of_imp hCat
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).2⟩)
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (th4 hCat.2.2 ho).2⟩)
    (fun _ _ _ ho1 ho2 hm hcor => ALTCAT_3.th16 hCat ho1 ho2 hm hcor)

/-- `ALTCAT_4:44` (`Th44`) — `AllRetr C` is a subcategory of `AllEpi C`. -/
theorem th44 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    ALTCAT_2.isSubcategory (AllEpi C hCat) (AllRetr C hCat) :=
  wideSubCat_sub_of_imp hCat
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (ALTCAT_3.th1 hCat.2.2 ho).1⟩)
    (fun _o ho => ⟨ALTCAT_1.th19 hCat.2.2 ho, (th4 hCat.2.2 ho).1⟩)
    (fun _ _ _ ho1 ho2 hm hret => ALTCAT_3.th15 hCat ho1 ho2 hm hret)

/-- `ALTCAT_4:45` (unlabeled `Th45`) — if every morphism in `C` is mono, then `C = AllMono C`. -/
theorem th45 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      ALTCAT_3.isMono C o1 o2 m) :
    C = AllMono C hCat :=
  wideSubCat_eq_self hCat.1 hall

/-- `ALTCAT_4:46` (unlabeled `Th46`) — if every morphism in `C` is epi, then `C = AllEpi C`. -/
theorem th46 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      ALTCAT_3.isEpi C o1 o2 m) :
    C = AllEpi C hCat :=
  wideSubCat_eq_self hCat.1 hall

/-- `ALTCAT_4:47` (unlabeled `Th47`) — if every morphism in `C` is a retraction, then `C = AllRetr C`. -/
theorem th47 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      ALTCAT_3.isRetraction C o1 o2 m) :
    C = AllRetr C hCat :=
  wideSubCat_eq_self hCat.1 hall

/-- `ALTCAT_4:48` (unlabeled `Th48`) — if every morphism in `C` is a coretraction, then `C = AllCoretr C`. -/
theorem th48 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      ALTCAT_3.isCoretraction C o1 o2 m) :
    C = AllCoretr C hCat :=
  wideSubCat_eq_self hCat.1 hall

/-- `ALTCAT_4:49` (unlabeled `Th49`) — if every morphism in `C` is iso, then `C = AllIso C`. -/
theorem th49 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    (hall : ∀ o1 o2 m, o1 ∈ C.carrier → o2 ∈ C.carrier → m ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
      ALTCAT_3.isIso C o1 o2 m) :
    C = AllIso C hCat :=
  wideSubCat_eq_self hCat.1 hall

/-- `ALTCAT_4:50` (`Th50`) — every morphism in `AllMono C` is mono in `AllMono C`. -/
theorem th50 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ (AllMono C hCat).carrier) (ho2 : o2 ∈ (AllMono C hCat).carrier)
    (hm : m ∈ ALTCAT_1.homSet (AllMono C hCat).toAltGraph o1 o2) :
    ALTCAT_3.isMono (AllMono C hCat) o1 o2 m :=
  (th37 (def1 hCat).2.1 (def1 hCat).2.2.1 ho1 ho2 hm).1 (((def1 hCat).2.2.2 o1 o2 m ho1 ho2).mp hm).2

/-- `ALTCAT_4:51` (`Th51`) — every morphism in `AllEpi C` is epi in `AllEpi C`. -/
theorem th51 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ (AllEpi C hCat).carrier) (ho2 : o2 ∈ (AllEpi C hCat).carrier)
    (hm : m ∈ ALTCAT_1.homSet (AllEpi C hCat).toAltGraph o1 o2) :
    ALTCAT_3.isEpi (AllEpi C hCat) o1 o2 m :=
  (th37 (def2 hCat).2.1 (def2 hCat).2.2.1 ho1 ho2 hm).2 (((def2 hCat).2.2.2 o1 o2 m ho1 ho2).mp hm).2

/-- `ALTCAT_4:52` (`Th52`) — every morphism in `AllIso C` is iso in `AllIso C` and its inverse lies in `AllIso C`. -/
theorem th52 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ (AllIso C hCat).carrier) (ho2 : o2 ∈ (AllIso C hCat).carrier)
    (hm : m ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph o1 o2) :
    ALTCAT_3.isIso (AllIso C hCat) o1 o2 m ∧
      ALTCAT_3.inv (AllIso C hCat) o1 o2 m ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph o2 o1 := by
  have hsub := AllIso_isSubcategory hCat
  have hCatIso := subcategory_isCategory hCat hsub
  obtain ⟨hmC, hisoC⟩ := ((def5 hCat).2.2.2 o1 o2 m ho1 ho2).mp hm
  have ⟨hretC, hcorC⟩ := ALTCAT_3.th5 hisoC
  have hinv_memC : ALTCAT_3.inv C o1 o2 m ∈ ALTCAT_1.homSet C.toAltGraph o2 o1 := hisoC.1
  have hinv_isoC : ALTCAT_3.isIso C o2 o1 (ALTCAT_3.inv C o1 o2 m) := th3 hCat ho1 ho2 hmC hisoC
  have hinv_memIso : ALTCAT_3.inv C o1 o2 m ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph o2 o1 :=
    ((def5 hCat).2.2.2 o2 o1 _ ho2 ho1).mpr ⟨hinv_memC, hinv_isoC⟩
  have hretIso : ALTCAT_3.isRetraction (AllIso C hCat) o1 o2 m :=
    ⟨ALTCAT_3.inv C o1 o2 m, hinv_memIso, (th38 hCat hsub ho2 ho1 hinv_memIso hm).2.mp hisoC.2.1⟩
  have hcorIso : ALTCAT_3.isCoretraction (AllIso C hCat) o1 o2 m :=
    ⟨ALTCAT_3.inv C o1 o2 m, hinv_memIso, (th38 hCat hsub ho2 ho1 hinv_memIso hm).1.mp hisoC.2.2⟩
  have hisoIso : ALTCAT_3.isIso (AllIso C hCat) o1 o2 m :=
    (ALTCAT_3.th6 hCatIso ho1 ho2 hm).mpr ⟨hretIso, hcorIso⟩
  exact ⟨hisoIso, hisoIso.1⟩

/-- `ALTCAT_4:53` (unlabeled `Th53`) — `AllMono (AllMono C) = AllMono C`. -/
theorem th53 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllMono (AllMono C hCat) (subcategory_isCategory hCat (AllMono_isSubcategory hCat)) = AllMono C hCat :=
  (th45 (subcategory_isCategory hCat (AllMono_isSubcategory hCat))
    fun _ _ _ ho1 ho2 hm => th50 hCat ho1 ho2 hm).symm

/-- `ALTCAT_4:54` (unlabeled `Th54`) — `AllEpi (AllEpi C) = AllEpi C`. -/
theorem th54 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllEpi (AllEpi C hCat) (subcategory_isCategory hCat (AllEpi_isSubcategory hCat)) = AllEpi C hCat :=
  (th46 (subcategory_isCategory hCat (AllEpi_isSubcategory hCat))
    fun _ _ _ ho1 ho2 hm => th51 hCat ho1 ho2 hm).symm

/-- `ALTCAT_4:55` (unlabeled `Th55`) — `AllIso (AllIso C) = AllIso C`. -/
theorem th55 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllIso (AllIso C hCat) (subcategory_isCategory hCat (AllIso_isSubcategory hCat)) = AllIso C hCat :=
  (th49 (subcategory_isCategory hCat (AllIso_isSubcategory hCat))
    fun _ _ _ ho1 ho2 hm => (th52 hCat ho1 ho2 hm).1).symm

/-- Helper: if `AllIso C` is a subcategory of `D` (which is a subcategory of `C`), then `AllIso D = AllIso C`. -/
private theorem AllIso_of_intermediate {C D : ALTCAT_1.AltCatStr.{u}}
    (hCat : ALTCAT_3.isCategory C)
    (hDC : ALTCAT_2.isSubcategory C D)
    (hIsoD : ALTCAT_2.isSubcategory D (AllIso C hCat)) :
    AllIso D (subcategory_isCategory hCat hDC) = AllIso C hCat := by
  have hCatD := subcategory_isCategory hCat hDC
  have hIsoD_sub : ALTCAT_2.isSubCatStr (AllIso C hCat) (AllIso D hCatD) := by
    refine ⟨hDC.1.1, ?_, ?_⟩
    · refine ⟨(AllIso D hCatD).arrows_mss.2.symm ▸ (AllIso C hCat).arrows_mss.2.symm ▸
        (fun z hz => by
          rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨a, b, ha, hb, rfl⟩
          exact ZFMISC_1.th87.mpr ⟨hDC.1.1 a ha, hDC.1.1 b hb⟩), fun p hp => ?_⟩
      have hp' : p ∈ ZFMISC_1.product D.carrier D.carrier := (AllIso D hCatD).arrows_mss.2 ▸ hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨a, b, ha, hb, rfl⟩
      intro m hm
      obtain ⟨hmD, hisoD⟩ := ((def5 hCatD).2.2.2 a b m ha hb).mp hm
      exact ((def5 hCat).2.2.2 a b m (hDC.1.1 a ha) (hDC.1.1 b hb)).mpr
        ⟨ALTCAT_2.th33 hDC.1 ha hb hmD, (th40 hCat hDC ha hb hmD).2.2 hisoD⟩
    · have hsub1 : ALTCAT_2.isSubCatStr C (AllIso D hCatD) := ALTCAT_2.th21 (def5 hCatD).2.1 hDC.1
      refine ⟨(AllIso D hCatD).comp_bin.1.2.symm ▸ (AllIso C hCat).comp_bin.1.2.symm ▸
        (fun z hz => by
          rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨ab, c, hab, hc, rfl⟩
          rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
          exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hDC.1.1 a ha, hDC.1.1 b hb⟩, hDC.1.1 c hc⟩), fun q hq => ?_⟩
      have hq' : q ∈ ZFMISC_1.product3 D.carrier D.carrier D.carrier := (AllIso D hCatD).comp_bin.1.2 ▸ hq
      rcases (ZFMISC_1.def2 _ _ _).mp hq' with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
      have haC := hDC.1.1 a ha; have hbC := hDC.1.1 b hb; have hcC := hDC.1.1 c hc
      have hqC : TARSKI.pair (TARSKI.pair a b) c ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier :=
        ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨haC, hbC⟩, hcC⟩
      intro z hz
      have hzC : z ∈ FUNCT_1.apply C.Comp (TARSKI.pair (TARSKI.pair a b) c) :=
        hsub1.2.2.2 _ ((AllIso D hCatD).comp_bin.1.2.symm ▸ hq') z hz
      have hCrel := (FUNCT_2.functionOf_isFunction (C.comp_bin.2 _ hqC)).1
      rcases hCrel z hzC with ⟨w, y, rfl⟩
      have hwDom : w ∈ ZFMISC_1.product (ALTCAT_1.homSet (AllIso D hCatD).toAltGraph b c)
          (ALTCAT_1.homSet (AllIso D hCatD).toAltGraph a b) := by
        have hfn := (AllIso D hCatD).comp_bin.2 (XTUPLE_0.triple a b c) hq'
        rw [(ALTCAT_1.brace2_spec (I := (AllIso D hCatD).carrier)).2 a b c ha hb hc,
            (ALTCAT_1.brace1_spec (I := (AllIso D hCatD).carrier)).2 a b c ha hb hc] at hfn
        exact (ZFMISC_1.th87.mp (hfn.1.2 _ hz)).1
      rcases (ZFMISC_1.def2 _ _ _).mp hwDom with ⟨g, f, hg, hf, rfl⟩
      obtain ⟨hgD, hgisD⟩ := ((def5 hCatD).2.2.2 b c g hb hc).mp hg
      obtain ⟨hfD, hfisD⟩ := ((def5 hCatD).2.2.2 a b f ha hb).mp hf
      have hgIsoC : g ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph b c :=
        ((def5 hCat).2.2.2 b c g hbC hcC).mpr ⟨ALTCAT_2.th33 hDC.1 hb hc hgD, (th40 hCat hDC hb hc hgD).2.2 hgisD⟩
      have hfIsoC : f ∈ ALTCAT_1.homSet (AllIso C hCat).toAltGraph a b :=
        ((def5 hCat).2.2.2 a b f haC hbC).mpr ⟨ALTCAT_2.th33 hDC.1 ha hb hfD, (th40 hCat hDC ha hb hfD).2.2 hfisD⟩
      unfold AllIso wideSubCat; dsimp only
      rw [PBOOLE.msLambda_apply _ hqC]
      have hfst : XTUPLE_0.fst3 (TARSKI.pair (TARSKI.pair a b) c) = a := by simp [XTUPLE_0.fst3, XTUPLE_0.fst_pair]
      have hsnd : XTUPLE_0.snd3 (TARSKI.pair (TARSKI.pair a b) c) = b := by simp [XTUPLE_0.snd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have hthd : XTUPLE_0.thd3 (TARSKI.pair (TARSKI.pair a b) c) = c := by simp [XTUPLE_0.thd3, XTUPLE_0.snd_pair]
      rw [hfst, hsnd, hthd]
      exact (RELAT_1.def11 _ _ (TARSKI.pair g f) y).mpr ⟨ZFMISC_1.th87.mpr ⟨hgIsoC, hfIsoC⟩, hzC⟩
  have hIsoC_sub : ALTCAT_2.isSubCatStr (AllIso D hCatD) (AllIso C hCat) := by
    refine ⟨hIsoD.1.1, ?_, ?_⟩
    · refine ⟨(AllIso C hCat).arrows_mss.2.symm ▸ (AllIso D hCatD).arrows_mss.2.symm ▸
        (fun z hz => by
          rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨a, b, ha, hb, rfl⟩
          exact ZFMISC_1.th87.mpr ⟨hIsoD.1.1 a ha, hIsoD.1.1 b hb⟩), fun p hp => ?_⟩
      have hp' : p ∈ ZFMISC_1.product C.carrier C.carrier := (AllIso C hCat).arrows_mss.2 ▸ hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp' with ⟨a, b, ha, hb, rfl⟩
      intro m hm
      have haD := hIsoD.1.1 a ha; have hbD := hIsoD.1.1 b hb
      have hmD : m ∈ ALTCAT_1.homSet D.toAltGraph a b := ALTCAT_2.th33 hIsoD.1 ha hb hm
      have hisoIso := (th52 hCat ha hb hm).1
      exact ((def5 hCatD).2.2.2 a b m haD hbD).mpr ⟨hmD, (th40 hCatD hIsoD ha hb hm).2.2 hisoIso⟩
    · refine ⟨(AllIso C hCat).comp_bin.1.2.symm ▸ (AllIso D hCatD).comp_bin.1.2.symm ▸
        (fun z hz => by
          rcases (ZFMISC_1.def2 _ _ _).mp hz with ⟨ab, c, hab, hc, rfl⟩
          rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
          exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hIsoD.1.1 a ha, hIsoD.1.1 b hb⟩, hIsoD.1.1 c hc⟩), fun q hq => ?_⟩
      have hq' : q ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier := (AllIso C hCat).comp_bin.1.2 ▸ hq
      rcases (ZFMISC_1.def2 _ _ _).mp hq' with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
      have haD := hIsoD.1.1 a ha; have hbD := hIsoD.1.1 b hb; have hcD := hIsoD.1.1 c hc
      have hqD : TARSKI.pair (TARSKI.pair a b) c ∈ ZFMISC_1.product3 D.carrier D.carrier D.carrier :=
        ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨haD, hbD⟩, hcD⟩
      intro z hz
      have hzD : z ∈ FUNCT_1.apply D.Comp (TARSKI.pair (TARSKI.pair a b) c) :=
        hIsoD.1.2.2.2 _ ((AllIso C hCat).comp_bin.1.2.symm ▸ hq') z hz
      have hDrel := (FUNCT_2.functionOf_isFunction (D.comp_bin.2 _ hqD)).1
      rcases hDrel z hzD with ⟨w, y, rfl⟩
      have hwDom : w ∈ ZFMISC_1.product (ALTCAT_1.homSet (AllIso C hCat).toAltGraph b c)
          (ALTCAT_1.homSet (AllIso C hCat).toAltGraph a b) := by
        have hfn := (AllIso C hCat).comp_bin.2 (XTUPLE_0.triple a b c) hq'
        rw [(ALTCAT_1.brace2_spec (I := (AllIso C hCat).carrier)).2 a b c ha hb hc,
            (ALTCAT_1.brace1_spec (I := (AllIso C hCat).carrier)).2 a b c ha hb hc] at hfn
        exact (ZFMISC_1.th87.mp (hfn.1.2 _ hz)).1
      rcases (ZFMISC_1.def2 _ _ _).mp hwDom with ⟨g, f, hg, hf, rfl⟩
      have hgIsoD : g ∈ ALTCAT_1.homSet (AllIso D hCatD).toAltGraph b c :=
        ((def5 hCatD).2.2.2 b c g hbD hcD).mpr
          ⟨ALTCAT_2.th33 hIsoD.1 hb hc hg, (th40 hCatD hIsoD hb hc hg).2.2 (th52 hCat hb hc hg).1⟩
      have hfIsoD : f ∈ ALTCAT_1.homSet (AllIso D hCatD).toAltGraph a b :=
        ((def5 hCatD).2.2.2 a b f haD hbD).mpr
          ⟨ALTCAT_2.th33 hIsoD.1 ha hb hf, (th40 hCatD hIsoD ha hb hf).2.2 (th52 hCat ha hb hf).1⟩
      unfold AllIso wideSubCat; dsimp only
      rw [PBOOLE.msLambda_apply _ hqD]
      have hfst : XTUPLE_0.fst3 (TARSKI.pair (TARSKI.pair a b) c) = a := by simp [XTUPLE_0.fst3, XTUPLE_0.fst_pair]
      have hsnd : XTUPLE_0.snd3 (TARSKI.pair (TARSKI.pair a b) c) = b := by simp [XTUPLE_0.snd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have hthd : XTUPLE_0.thd3 (TARSKI.pair (TARSKI.pair a b) c) = c := by simp [XTUPLE_0.thd3, XTUPLE_0.snd_pair]
      rw [hfst, hsnd, hthd]
      exact (RELAT_1.def11 _ _ (TARSKI.pair g f) y).mpr ⟨ZFMISC_1.th87.mpr ⟨hgIsoD, hfIsoD⟩, hzD⟩
  exact ALTCAT_2.th22 hIsoD_sub hIsoC_sub

/-- `ALTCAT_4:56` (unlabeled `Th56`) — `AllIso (AllMono C) = AllIso C`. -/
theorem th56 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllIso (AllMono C hCat) (subcategory_isCategory hCat (AllMono_isSubcategory hCat)) = AllIso C hCat :=
  AllIso_of_intermediate hCat (AllMono_isSubcategory hCat)
    (th36 (subcategory_isCategory hCat (AllMono_isSubcategory hCat)).2.2
      (th43 hCat) (th42 hCat))

/-- `ALTCAT_4:57` (unlabeled `Th57`) — `AllIso (AllEpi C) = AllIso C`. -/
theorem th57 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllIso (AllEpi C hCat) (subcategory_isCategory hCat (AllEpi_isSubcategory hCat)) = AllIso C hCat :=
  AllIso_of_intermediate hCat (AllEpi_isSubcategory hCat)
    (th36 (subcategory_isCategory hCat (AllEpi_isSubcategory hCat)).2.2
      (th44 hCat) (th41 hCat))

/-- `ALTCAT_4:58` (unlabeled `Th58`) — `AllIso (AllRetr C) = AllIso C`. -/
theorem th58 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllIso (AllRetr C hCat) (subcategory_isCategory hCat (AllRetr_isSubcategory hCat)) = AllIso C hCat :=
  AllIso_of_intermediate hCat (AllRetr_isSubcategory hCat) (th41 hCat)

/-- `ALTCAT_4:59` (unlabeled `Th59`) — `AllIso (AllCoretr C) = AllIso C`. -/
theorem th59 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C) :
    AllIso (AllCoretr C hCat) (subcategory_isCategory hCat (AllCoretr_isSubcategory hCat)) = AllIso C hCat :=
  AllIso_of_intermediate hCat (AllCoretr_isSubcategory hCat) (th42 hCat)

end ALTCAT_4
