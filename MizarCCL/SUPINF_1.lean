module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ORDINAL1
public import MizarCCL.DOMAIN_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.MEMBERED
public import MizarCCL.XXREAL_2

@[expose] public section

/-!
# Infimum and Supremum of the Set of Real Numbers. Measure Theory

Lean 4 translation of Mizar MML article `SUPINF_1` (`vendor/mml/supinf_1.miz`,
index 71 of 368).

Defines `isR_eal`, `SetMajorant`, `SetMinorant`, `isBoolDomain`, `SUP`, and
`INF` (`def1`–`def4`), together with all 5 cluster registrations and all 9
theorems (`th1`–`th9`, 0 canceled).
-/

namespace SUPINF_1

open TarskiSet TARSKI

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le

/-- Mode synonym `R_eal` = Element of `ExtREAL`. -/
def isR_eal (x : TarskiSet.{u}) : Prop := x ∈ NUMBERS.ExtREAL

theorem posInfty_isR_eal : isR_eal (XXREAL_0.posInfty : TarskiSet.{u}) :=
  XXREAL_0.posInfty_isExtReal

theorem negInfty_isR_eal : isR_eal (XXREAL_0.negInfty : TarskiSet.{u}) :=
  XXREAL_0.negInfty_isExtReal

/-! ## `SetMajorant` (`Def1`) and `Th1` -/

/-- `SUPINF_1:def 1` — Set of all upper bounds of `X` in `ExtREAL`. -/
noncomputable def SetMajorant (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isUpperBound X x))

theorem SetMajorant_isExtRealMembered (X : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (SetMajorant X) := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isUpperBound X x)) x).mp hx).1

/-- `SUPINF_1:def 1` characterization. -/
theorem def1 {X x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    x ∈ SetMajorant X ↔ XXREAL_2.isUpperBound X x := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isUpperBound X x)) x
  show x ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Registration: `SetMajorant(X)` is non-empty (contains `+∞`). -/
theorem SetMajorant_nonempty (X : TarskiSet.{u}) : SetMajorant X ≠ ∅ := by
  intro h
  have hmem : XXREAL_0.posInfty ∈ SetMajorant X :=
    (def1 XXREAL_0.posInfty_isExtReal).mpr ⟨XXREAL_0.posInfty_isExtReal, fun y _ => XXREAL_0.th3 y⟩
  rw [h] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `SUPINF_1:1` — `X ⊆ Y → x ∈ SetMajorant Y → x ∈ SetMajorant X`. -/
theorem th1 {X Y x : TarskiSet.{u}}
    (hXY : X ⊆ Y) (hx : XXREAL_0.isExtReal x) (h : x ∈ SetMajorant Y) :
    x ∈ SetMajorant X :=
  (def1 hx).mpr (XXREAL_2.th6 hXY ((def1 hx).mp h))

/-! ## `SetMinorant` (`Def2`) and `Th2`–`Th3` -/

/-- `SUPINF_1:def 2` — Set of all lower bounds of `X` in `ExtREAL`. -/
noncomputable def SetMinorant (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isLowerBound X x))

theorem SetMinorant_isExtRealMembered (X : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (SetMinorant X) := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isLowerBound X x)) x).mp hx).1

/-- `SUPINF_1:def 2` characterization. -/
theorem def2 {X x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    x ∈ SetMinorant X ↔ XXREAL_2.isLowerBound X x := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation NUMBERS.ExtREAL (fun x => XXREAL_2.isLowerBound X x)) x
  show x ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Registration: `SetMinorant(X)` is non-empty (contains `-∞`). -/
theorem SetMinorant_nonempty (X : TarskiSet.{u}) : SetMinorant X ≠ ∅ := by
  intro h
  have hmem : XXREAL_0.negInfty ∈ SetMinorant X :=
    (def2 XXREAL_0.negInfty_isExtReal).mpr ⟨XXREAL_0.negInfty_isExtReal, fun y _ => XXREAL_0.th5 y⟩
  rw [h] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `SUPINF_1:2` — `X ⊆ Y → x ∈ SetMinorant Y → x ∈ SetMinorant X`. -/
theorem th2 {X Y x : TarskiSet.{u}}
    (hXY : X ⊆ Y) (hx : XXREAL_0.isExtReal x) (h : x ∈ SetMinorant Y) :
    x ∈ SetMinorant X :=
  (def2 hx).mpr (XXREAL_2.th5 hXY ((def2 hx).mp h))

/-- `SUPINF_1:3` — `sup X = inf (SetMajorant X) ∧ inf X = sup (SetMinorant X)`. -/
theorem th3 {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) (_hne : X ≠ ∅) :
    XXREAL_2.sup X = XXREAL_2.inf (SetMajorant X) ∧
    XXREAL_2.inf X = XXREAL_2.sup (SetMinorant X) := by
  have hsup := XXREAL_2.def3_spec hX
  have hinf := XXREAL_2.def4_spec hX
  have hsup_mem : XXREAL_2.sup X ∈ SetMajorant X := (def1 (XXREAL_2.sup_isExtReal X)).mpr hsup.1
  have hsup_lb : XXREAL_2.isLowerBound (SetMajorant X) (XXREAL_2.sup X) :=
    ⟨XXREAL_2.sup_isExtReal X, fun y hy =>
      hsup.2 y ((def1 (SetMajorant_isExtRealMembered X y hy)).mp hy)⟩
  have hinf_mem : XXREAL_2.inf X ∈ SetMinorant X := (def2 (XXREAL_2.inf_isExtReal X)).mpr hinf.1
  have hinf_ub : XXREAL_2.isUpperBound (SetMinorant X) (XXREAL_2.inf X) :=
    ⟨XXREAL_2.inf_isExtReal X, fun y hy =>
      hinf.2 y ((def2 (SetMinorant_isExtRealMembered X y hy)).mp hy)⟩
  exact ⟨XXREAL_2.th56 (SetMajorant_isExtRealMembered X) hsup_lb hsup_mem,
         XXREAL_2.th55 (SetMinorant_isExtRealMembered X) hinf_ub hinf_mem⟩

/-! ## `bool_DOMAIN`, `SUP` (`Def3`), `INF` (`Def4`), and `Th4`–`Th9` -/

/-- Mode `bool_DOMAIN of X`: non-empty subset family of `X` with non-empty elements. -/
def isBoolDomain (F X : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily F X ∧ F ≠ ∅ ∧ (∅ : TarskiSet.{u}) ∉ F

/-- Registration: for non-empty `X`, there exists a `bool_DOMAIN of X` (namely `{X}`). -/
theorem exists_boolDomain {X : TarskiSet.{u}} (hne : X ≠ ∅) :
    ∃ F : TarskiSet.{u}, isBoolDomain F X := by
  refine ⟨TARSKI.singleton X, ?_, ?_, ?_⟩
  · intro A hA
    rw [(TARSKI.def1 _ _).mp hA]
    exact (ZFMISC_1.def1 X X).mpr (fun _ h => h)
  · intro h
    have hmem : X ∈ TARSKI.singleton X := (TARSKI.def1 _ _).mpr rfl
    rw [h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  · intro h; exact hne ((TARSKI.def1 _ _).mp h).symm

/-- `SUPINF_1:def 3` — `SUP(F) = { sup A | A ∈ F }`. -/
noncomputable def SUP (F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.sup A))

theorem SUP_isExtRealMembered (F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (SUP F) := fun a ha =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.sup A)) a).mp ha).1

/-- `SUPINF_1:def 3` characterization. -/
theorem def3 {F a : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) :
    a ∈ SUP F ↔ ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.sup A := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.sup A)) a
  show a ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- Registration: for `F : bool_DOMAIN of ExtREAL`, `SUP(F)` is non-empty. -/
theorem SUP_nonempty {F : TarskiSet.{u}} (hF : isBoolDomain F NUMBERS.ExtREAL) : SUP F ≠ ∅ := by
  have ⟨A, hAF⟩ : ∃ A, A ∈ F := Classical.byContradiction fun h =>
    hF.2.1 (extensionality fun x => ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  have hA_ext : MEMBERED.isExtRealMembered A := (ZFMISC_1.def1 NUMBERS.ExtREAL A).mp (hF.1 A hAF)
  have hA_ne : A ≠ ∅ := fun h => hF.2.2 (h ▸ hAF)
  intro he
  have hmem : XXREAL_2.sup A ∈ SUP F := (def3 (XXREAL_2.sup_isExtReal A)).mpr ⟨A, hA_ext, hA_ne, hAF, rfl⟩
  rw [he] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `SUPINF_1:4` — For `S = union F`, `sup S` is an upper bound of `SUP(F)`. -/
theorem th4 {F S : TarskiSet.{u}}
    (_hF : isBoolDomain F NUMBERS.ExtREAL) (hS : MEMBERED.isExtRealMembered S)
    (_hSne : S ≠ ∅) (hSeq : S = union F) :
    XXREAL_2.isUpperBound (SUP F) (XXREAL_2.sup S) := by
  refine ⟨XXREAL_2.sup_isExtReal S, fun x hx => ?_⟩
  obtain ⟨A, hA_ext, _, hAF, rfl⟩ := (def3 (SUP_isExtRealMembered F x hx)).mp hx
  have hAS : A ⊆ S := fun a haA => by rw [hSeq]; exact (TARSKI.def4 F a).mpr ⟨A, haA, hAF⟩
  exact XXREAL_2.th59 hA_ext hS hAS

/-- `SUPINF_1:5` — For `S = union F`, `sup (SUP F)` is an upper bound of `S`. -/
theorem th5 {F S : TarskiSet.{u}}
    (hF : isBoolDomain F NUMBERS.ExtREAL) (_hS : MEMBERED.isExtRealMembered S)
    (hSeq : S = union F) :
    XXREAL_2.isUpperBound S (XXREAL_2.sup (SUP F)) := by
  refine ⟨XXREAL_2.sup_isExtReal (SUP F), fun x hxS => ?_⟩
  rw [hSeq] at hxS
  obtain ⟨Z, hxZ, hZF⟩ := (TARSKI.def4 F x).mp hxS
  have hZ_ext : MEMBERED.isExtRealMembered Z := (ZFMISC_1.def1 NUMBERS.ExtREAL Z).mp (hF.1 Z hZF)
  have hZ_ne : Z ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxZ)
  have hsupZ_mem : XXREAL_2.sup Z ∈ SUP F := (def3 (XXREAL_2.sup_isExtReal Z)).mpr ⟨Z, hZ_ext, hZ_ne, hZF, rfl⟩
  have h1 : x ≤ᵉ XXREAL_2.sup Z := (XXREAL_2.def3_spec hZ_ext).1.2 x hxZ
  have h2 : XXREAL_2.sup Z ≤ᵉ XXREAL_2.sup (SUP F) := (XXREAL_2.def3_spec (SUP_isExtRealMembered F)).1.2 _ hsupZ_mem
  exact XXREAL_0.th2 (hZ_ext x hxZ) (XXREAL_2.sup_isExtReal Z) (XXREAL_2.sup_isExtReal (SUP F)) h1 h2

/-- `SUPINF_1:6` — For `S = union F`, `sup S = sup (SUP F)`. -/
theorem th6 {F S : TarskiSet.{u}}
    (hF : isBoolDomain F NUMBERS.ExtREAL) (hS : MEMBERED.isExtRealMembered S)
    (hSne : S ≠ ∅) (hSeq : S = union F) :
    XXREAL_2.sup S = XXREAL_2.sup (SUP F) := by
  have h1 : XXREAL_2.sup (SUP F) ≤ᵉ XXREAL_2.sup S :=
    (XXREAL_2.def3_spec (SUP_isExtRealMembered F)).2 (XXREAL_2.sup S) (th4 hF hS hSne hSeq)
  have h2 : XXREAL_2.sup S ≤ᵉ XXREAL_2.sup (SUP F) :=
    (XXREAL_2.def3_spec hS).2 (XXREAL_2.sup (SUP F)) (th5 hF hS hSeq)
  exact XXREAL_0.th1 (XXREAL_2.sup_isExtReal S) (XXREAL_2.sup_isExtReal (SUP F)) h2 h1

/-- `SUPINF_1:def 4` — `INF(F) = { inf A | A ∈ F }`. -/
noncomputable def INF (F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.inf A))

theorem INF_isExtRealMembered (F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (INF F) := fun a ha =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.inf A)) a).mp ha).1

/-- `SUPINF_1:def 4` characterization. -/
theorem def4 {F a : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) :
    a ∈ INF F ↔ ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.inf A := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.ExtREAL
    (fun a => ∃ A, MEMBERED.isExtRealMembered A ∧ A ≠ ∅ ∧ A ∈ F ∧ a = XXREAL_2.inf A)) a
  show a ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- Registration: for `F : bool_DOMAIN of ExtREAL`, `INF(F)` is non-empty. -/
theorem INF_nonempty {F : TarskiSet.{u}} (hF : isBoolDomain F NUMBERS.ExtREAL) : INF F ≠ ∅ := by
  have ⟨A, hAF⟩ : ∃ A, A ∈ F := Classical.byContradiction fun h =>
    hF.2.1 (extensionality fun x => ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  have hA_ext : MEMBERED.isExtRealMembered A := (ZFMISC_1.def1 NUMBERS.ExtREAL A).mp (hF.1 A hAF)
  have hA_ne : A ≠ ∅ := fun h => hF.2.2 (h ▸ hAF)
  intro he
  have hmem : XXREAL_2.inf A ∈ INF F := (def4 (XXREAL_2.inf_isExtReal A)).mpr ⟨A, hA_ext, hA_ne, hAF, rfl⟩
  rw [he] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `SUPINF_1:7` — For `S = union F`, `inf S` is a lower bound of `INF(F)`. -/
theorem th7 {F S : TarskiSet.{u}}
    (_hF : isBoolDomain F NUMBERS.ExtREAL) (hS : MEMBERED.isExtRealMembered S)
    (_hSne : S ≠ ∅) (hSeq : S = union F) :
    XXREAL_2.isLowerBound (INF F) (XXREAL_2.inf S) := by
  refine ⟨XXREAL_2.inf_isExtReal S, fun x hx => ?_⟩
  obtain ⟨A, hA_ext, _, hAF, rfl⟩ := (def4 (INF_isExtRealMembered F x hx)).mp hx
  have hAS : A ⊆ S := fun a haA => by rw [hSeq]; exact (TARSKI.def4 F a).mpr ⟨A, haA, hAF⟩
  exact XXREAL_2.th60 hA_ext hS hAS

/-- `SUPINF_1:8` — For `S = union F`, `inf (INF F)` is a lower bound of `S`. -/
theorem th8 {F S : TarskiSet.{u}}
    (hF : isBoolDomain F NUMBERS.ExtREAL) (_hS : MEMBERED.isExtRealMembered S)
    (hSeq : S = union F) :
    XXREAL_2.isLowerBound S (XXREAL_2.inf (INF F)) := by
  refine ⟨XXREAL_2.inf_isExtReal (INF F), fun x hxS => ?_⟩
  rw [hSeq] at hxS
  obtain ⟨Z, hxZ, hZF⟩ := (TARSKI.def4 F x).mp hxS
  have hZ_ext : MEMBERED.isExtRealMembered Z := (ZFMISC_1.def1 NUMBERS.ExtREAL Z).mp (hF.1 Z hZF)
  have hZ_ne : Z ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxZ)
  have hinfZ_mem : XXREAL_2.inf Z ∈ INF F := (def4 (XXREAL_2.inf_isExtReal Z)).mpr ⟨Z, hZ_ext, hZ_ne, hZF, rfl⟩
  have h1 : XXREAL_2.inf (INF F) ≤ᵉ XXREAL_2.inf Z := (XXREAL_2.def4_spec (INF_isExtRealMembered F)).1.2 _ hinfZ_mem
  have h2 : XXREAL_2.inf Z ≤ᵉ x := (XXREAL_2.def4_spec hZ_ext).1.2 x hxZ
  exact XXREAL_0.th2 (XXREAL_2.inf_isExtReal (INF F)) (XXREAL_2.inf_isExtReal Z) (hZ_ext x hxZ) h1 h2

/-- `SUPINF_1:9` — For `S = union F`, `inf S = inf (INF F)`. -/
theorem th9 {F S : TarskiSet.{u}}
    (hF : isBoolDomain F NUMBERS.ExtREAL) (hS : MEMBERED.isExtRealMembered S)
    (hSne : S ≠ ∅) (hSeq : S = union F) :
    XXREAL_2.inf S = XXREAL_2.inf (INF F) := by
  have h1 : XXREAL_2.inf S ≤ᵉ XXREAL_2.inf (INF F) :=
    (XXREAL_2.def4_spec (INF_isExtRealMembered F)).2 (XXREAL_2.inf S) (th7 hF hS hSne hSeq)
  have h2 : XXREAL_2.inf (INF F) ≤ᵉ XXREAL_2.inf S :=
    (XXREAL_2.def4_spec hS).2 (XXREAL_2.inf (INF F)) (th8 hF hS hSeq)
  exact XXREAL_0.th1 (XXREAL_2.inf_isExtReal S) (XXREAL_2.inf_isExtReal (INF F)) h1 h2

end SUPINF_1
