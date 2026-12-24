module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RAT_1
public import MizarCCL.MEMBERED
public import MizarCCL.BINOP_2
public import MizarCCL.XXREAL_3

@[expose] public section

/-!
# Operations on Sets of Numbers

Lean 4 translation of Mizar MML article `MEMBER_1` (`vendor/mml/member_1.miz`,
index 70 of 368).

Defines pointwise negation, reciprocal, addition, subtraction, multiplication,
and division on sets of extended reals and complex numbers, as well as scalar-set
variants (`def1`–`def24`), together with all 5 local lemmas (`lm1`–`lm5`),
cluster registrations, and all 235 theorems (`th1`–`th235`, 0 canceled).
-/

namespace MEMBER_1

open TarskiSet TARSKI

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infixl:65 " +ᵉ " => XXREAL_3.extAdd
local infixl:65 " -ᵉ " => XXREAL_3.extSub
local prefix:75 "-ᵉ " => XXREAL_3.extNeg
local infixl:70 " *ᵉ " => XXREAL_3.extMul
local infixl:70 " /ᵉ " => XXREAL_3.extDiv

/-! ## Generic pointwise image combinators on a carrier set `D` -/

noncomputable def img1 (D : TarskiSet.{u}) (f : TarskiSet.{u} → TarskiSet.{u})
    (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation D (fun z => ∃ x, x ∈ D ∧ x ∈ X ∧ z = f x))

private theorem mem_img1 {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X z : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) :
    z ∈ img1 D f X ↔ ∃ x, x ∈ D ∧ x ∈ X ∧ z = f x := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation D (fun z => ∃ x, x ∈ D ∧ x ∈ X ∧ z = f x)) z
  show z ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨x, hxD, hxX, hz⟩ => ⟨hz ▸ hf x hxD, x, hxD, hxX, hz⟩⟩

private theorem img1_sub_carrier {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X : TarskiSet.{u}} : img1 D f X ⊆ D := fun z hz =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation D (fun z => ∃ x, x ∈ D ∧ x ∈ X ∧ z = f x)) z).mp hz).1

private theorem img1_empty {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    (hf : ∀ x, x ∈ D → f x ∈ D) : img1 D f ∅ = ∅ := by
  apply extensionality; intro z
  rw [mem_img1 hf]
  exact ⟨fun ⟨_, _, hx, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hx), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩

private theorem img1_nonempty {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) (hX : X ⊆ D) (hne : X ≠ ∅) :
    img1 D f X ≠ ∅ := by
  have ⟨x, hx⟩ : ∃ x, x ∈ X := Classical.byContradiction fun h => hne (extensionality fun z => ⟨fun hz => False.elim (h ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  intro he
  have hmem : f x ∈ img1 D f X := (mem_img1 hf).mpr ⟨x, hX x hx, hx, rfl⟩
  rw [he] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

private theorem img1_mono {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) (hXY : X ⊆ Y) :
    img1 D f X ⊆ img1 D f Y := fun z hz => by
  obtain ⟨x, hxD, hxX, rfl⟩ := (mem_img1 hf).mp hz
  exact (mem_img1 hf).mpr ⟨x, hxD, hXY x hxX, rfl⟩

private theorem img1_union {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) :
    img1 D f (X ∪ Y) = img1 D f X ∪ img1 D f Y := by
  apply extensionality; intro z
  rw [mem_img1 hf, XBOOLE_0.def3, mem_img1 hf, mem_img1 hf]
  constructor
  · rintro ⟨x, hxD, hxXY, rfl⟩
    rcases (XBOOLE_0.def3 X Y x).mp hxXY with hxX | hxY
    · exact Or.inl ⟨x, hxD, hxX, rfl⟩
    · exact Or.inr ⟨x, hxD, hxY, rfl⟩
  · rintro (⟨x, hxD, hxX, rfl⟩ | ⟨x, hxD, hxY, rfl⟩)
    · exact ⟨x, hxD, (XBOOLE_0.def3 X Y x).mpr (Or.inl hxX), rfl⟩
    · exact ⟨x, hxD, (XBOOLE_0.def3 X Y x).mpr (Or.inr hxY), rfl⟩

private theorem img1_inter_sub {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) :
    img1 D f (X ∩ Y) ⊆ img1 D f X ∩ img1 D f Y := fun z hz => by
  obtain ⟨x, hxD, hxXY, rfl⟩ := (mem_img1 hf).mp hz
  have ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxXY
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨(mem_img1 hf).mpr ⟨x, hxD, hxX, rfl⟩, (mem_img1 hf).mpr ⟨x, hxD, hxY, rfl⟩⟩

private theorem img1_inter_inj {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D)
    (hinj : ∀ x y, x ∈ D → y ∈ D → f x = f y → x = y) :
    img1 D f (X ∩ Y) = img1 D f X ∩ img1 D f Y := by
  apply extensionality; intro z
  constructor
  · exact img1_inter_sub hf z
  · intro hz
    have ⟨hz1, hz2⟩ := (XBOOLE_0.def4 _ _ z).mp hz
    obtain ⟨x, hxD, hxX, rfl⟩ := (mem_img1 hf).mp hz1
    obtain ⟨y, hyD, hyY, hxy⟩ := (mem_img1 hf).mp hz2
    have heq := hinj x y hxD hyD hxy
    exact (mem_img1 hf).mpr ⟨x, hxD, (XBOOLE_0.def4 X Y x).mpr ⟨hxX, heq ▸ hyY⟩, rfl⟩

private theorem img1_diff_sub {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D) :
    img1 D f X \ img1 D f Y ⊆ img1 D f (X \ Y) := fun z hz => by
  have ⟨hz1, hz2⟩ := (XBOOLE_0.def5 _ _ z).mp hz
  obtain ⟨x, hxD, hxX, rfl⟩ := (mem_img1 hf).mp hz1
  exact (mem_img1 hf).mpr ⟨x, hxD, (XBOOLE_0.def5 X Y x).mpr
    ⟨hxX, fun hxY => hz2 ((mem_img1 hf).mpr ⟨x, hxD, hxY, rfl⟩)⟩, rfl⟩

private theorem img1_diff_inj {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D)
    (hinj : ∀ x y, x ∈ D → y ∈ D → f x = f y → x = y) :
    img1 D f (X \ Y) = img1 D f X \ img1 D f Y := by
  apply extensionality; intro z
  constructor
  · intro hz
    obtain ⟨x, hxD, hxXY, rfl⟩ := (mem_img1 hf).mp hz
    have ⟨hxX, hxY⟩ := (XBOOLE_0.def5 X Y x).mp hxXY
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨(mem_img1 hf).mpr ⟨x, hxD, hxX, rfl⟩, fun h => ?_⟩
    obtain ⟨y, hyD, hyY, hxy⟩ := (mem_img1 hf).mp h
    exact hxY ((hinj x y hxD hyD hxy) ▸ hyY)
  · exact img1_diff_sub hf z

private theorem img1_symmdiff_inj {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D)
    (hinj : ∀ x y, x ∈ D → y ∈ D → f x = f y → x = y) :
    img1 D f (X ∆ Y) = img1 D f X ∆ img1 D f Y := by
  unfold XBOOLE_0.symmdiff
  rw [img1_union hf, img1_diff_inj hf hinj, img1_diff_inj hf hinj]

private theorem img1_involutive {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {X : TarskiSet.{u}} (hf : ∀ x, x ∈ D → f x ∈ D)
    (hinv : ∀ x, x ∈ D → f (f x) = x) (hX : X ⊆ D) :
    img1 D f (img1 D f X) = X := by
  apply extensionality; intro z
  rw [mem_img1 hf]
  constructor
  · rintro ⟨y, hyD, hy, rfl⟩
    obtain ⟨x, hxD, hxX, rfl⟩ := (mem_img1 hf).mp hy
    rwa [hinv x hxD]
  · intro hz
    have hzD := hX z hz
    exact ⟨f z, hf z hzD, (mem_img1 hf).mpr ⟨z, hzD, hz, rfl⟩, (hinv z hzD).symm⟩

private theorem img1_singleton {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {x : TarskiSet.{u}} (hf : ∀ a, a ∈ D → f a ∈ D) (hxD : x ∈ D) :
    img1 D f (TARSKI.singleton x) = TARSKI.singleton (f x) := by
  apply extensionality; intro z
  rw [mem_img1 hf, TARSKI.def1]
  constructor
  · rintro ⟨a, _, ha, rfl⟩; rw [(TARSKI.def1 _ _).mp ha]
  · intro hz; exact ⟨x, hxD, (TARSKI.def1 _ _).mpr rfl, hz⟩

private theorem img1_upair {D : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}}
    {x y : TarskiSet.{u}} (hf : ∀ a, a ∈ D → f a ∈ D) (hxD : x ∈ D) (hyD : y ∈ D) :
    img1 D f (upair x y) = upair (f x) (f y) := by
  rw [ENUMSET1.th1, img1_union hf, img1_singleton hf hxD, img1_singleton hf hyD, ← ENUMSET1.th1]

noncomputable def img2 (D : TarskiSet.{u}) (op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation D (fun z => ∃ x y, x ∈ D ∧ y ∈ D ∧ x ∈ X ∧ y ∈ Y ∧ z = op x y))

private theorem mem_img2 {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y z : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) :
    z ∈ img2 D op X Y ↔ ∃ x y, x ∈ D ∧ y ∈ D ∧ x ∈ X ∧ y ∈ Y ∧ z = op x y := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation D (fun z => ∃ x y, x ∈ D ∧ y ∈ D ∧ x ∈ X ∧ y ∈ Y ∧ z = op x y)) z
  show z ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨x, y, hxD, hyD, hxX, hyY, hz⟩ => ⟨hz ▸ hop x y hxD hyD, x, y, hxD, hyD, hxX, hyY, hz⟩⟩

private theorem img2_sub_carrier {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} : img2 D op X Y ⊆ D := fun z hz =>
  ((Classical.choose_spec
    (XBOOLE_0.sch_separation D (fun z => ∃ x y, x ∈ D ∧ y ∈ D ∧ x ∈ X ∧ y ∈ Y ∧ z = op x y)) z).mp hz).1

private theorem img2_empty_left {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Y : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) : img2 D op ∅ Y = ∅ := by
  apply extensionality; intro z
  rw [mem_img2 hop]
  exact ⟨fun ⟨_, _, _, _, hx, _, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hx), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩

private theorem img2_empty_right {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) : img2 D op X ∅ = ∅ := by
  apply extensionality; intro z
  rw [mem_img2 hop]
  exact ⟨fun ⟨_, _, _, _, _, hy, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hy), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩

private theorem img2_nonempty {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D)
    (hX : X ⊆ D) (hY : Y ⊆ D) (hXn : X ≠ ∅) (hYn : Y ≠ ∅) : img2 D op X Y ≠ ∅ := by
  have ⟨x, hx⟩ : ∃ x, x ∈ X := Classical.byContradiction fun h => hXn (extensionality fun z => ⟨fun hz => False.elim (h ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  have ⟨y, hy⟩ : ∃ y, y ∈ Y := Classical.byContradiction fun h => hYn (extensionality fun z => ⟨fun hz => False.elim (h ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  intro he
  have hmem : op x y ∈ img2 D op X Y := (mem_img2 hop).mpr ⟨x, y, hX x hx, hY y hy, hx, hy, rfl⟩
  rw [he] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

private theorem img2_comm {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D)
    (hcomm : ∀ x y, x ∈ D → y ∈ D → op x y = op y x) :
    img2 D op X Y = img2 D op Y X := by
  apply extensionality; intro z
  rw [mem_img2 hop, mem_img2 hop]
  exact ⟨fun ⟨x, y, hxD, hyD, hxX, hyY, hz⟩ => ⟨y, x, hyD, hxD, hyY, hxX, hz.trans (hcomm x y hxD hyD)⟩,
         fun ⟨y, x, hyD, hxD, hyY, hxX, hz⟩ => ⟨x, y, hxD, hyD, hxX, hyY, hz.trans (hcomm y x hyD hxD)⟩⟩

private theorem img2_assoc {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y Z : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D)
    (hassoc : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → op (op x y) z = op x (op y z)) :
    img2 D op (img2 D op X Y) Z = img2 D op X (img2 D op Y Z) := by
  apply extensionality; intro w
  rw [mem_img2 hop, mem_img2 hop]
  constructor
  · rintro ⟨xy, z, _, hzD, hxy, hzZ, rfl⟩
    obtain ⟨x, y, hxD, hyD, hxX, hyY, rfl⟩ := (mem_img2 hop).mp hxy
    exact ⟨x, op y z, hxD, hop y z hyD hzD, hxX, (mem_img2 hop).mpr ⟨y, z, hyD, hzD, hyY, hzZ, rfl⟩,
           hassoc x y z hxD hyD hzD⟩
  · rintro ⟨x, yz, hxD, _, hxX, hyz, rfl⟩
    obtain ⟨y, z, hyD, hzD, hyY, hzZ, rfl⟩ := (mem_img2 hop).mp hyz
    exact ⟨op x y, z, hop x y hxD hyD, hzD, (mem_img2 hop).mpr ⟨x, y, hxD, hyD, hxX, hyY, rfl⟩, hzZ,
           (hassoc x y z hxD hyD hzD).symm⟩

private theorem img2_mono {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X1 X2 Y1 Y2 : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D)
    (hX : X1 ⊆ X2) (hY : Y1 ⊆ Y2) : img2 D op X1 Y1 ⊆ img2 D op X2 Y2 := fun z hz => by
  obtain ⟨x, y, hxD, hyD, hx, hy, rfl⟩ := (mem_img2 hop).mp hz
  exact (mem_img2 hop).mpr ⟨x, y, hxD, hyD, hX x hx, hY y hy, rfl⟩

private theorem img2_union_right {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y Z : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) :
    img2 D op X (Y ∪ Z) = img2 D op X Y ∪ img2 D op X Z := by
  apply extensionality; intro w
  rw [mem_img2 hop, XBOOLE_0.def3, mem_img2 hop, mem_img2 hop]
  constructor
  · rintro ⟨x, y, hxD, hyD, hxX, hyYZ, rfl⟩
    rcases (XBOOLE_0.def3 Y Z y).mp hyYZ with hyY | hyZ
    · exact Or.inl ⟨x, y, hxD, hyD, hxX, hyY, rfl⟩
    · exact Or.inr ⟨x, y, hxD, hyD, hxX, hyZ, rfl⟩
  · rintro (⟨x, y, hxD, hyD, hxX, hyY, rfl⟩ | ⟨x, y, hxD, hyD, hxX, hyZ, rfl⟩)
    · exact ⟨x, y, hxD, hyD, hxX, (XBOOLE_0.def3 Y Z y).mpr (Or.inl hyY), rfl⟩
    · exact ⟨x, y, hxD, hyD, hxX, (XBOOLE_0.def3 Y Z y).mpr (Or.inr hyZ), rfl⟩

private theorem img2_union_left {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y Z : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) :
    img2 D op (X ∪ Y) Z = img2 D op X Z ∪ img2 D op Y Z := by
  apply extensionality; intro w
  rw [mem_img2 hop, XBOOLE_0.def3, mem_img2 hop, mem_img2 hop]
  constructor
  · rintro ⟨x, z, hxD, hzD, hxXY, hzZ, rfl⟩
    rcases (XBOOLE_0.def3 X Y x).mp hxXY with hxX | hxY
    · exact Or.inl ⟨x, z, hxD, hzD, hxX, hzZ, rfl⟩
    · exact Or.inr ⟨x, z, hxD, hzD, hxY, hzZ, rfl⟩
  · rintro (⟨x, z, hxD, hzD, hxX, hzZ, rfl⟩ | ⟨x, z, hxD, hzD, hxY, hzZ, rfl⟩)
    · exact ⟨x, z, hxD, hzD, (XBOOLE_0.def3 X Y x).mpr (Or.inl hxX), hzZ, rfl⟩
    · exact ⟨x, z, hxD, hzD, (XBOOLE_0.def3 X Y x).mpr (Or.inr hxY), hzZ, rfl⟩

private theorem img2_inter_right_sub {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X Y Z : TarskiSet.{u}} (hop : ∀ x y, x ∈ D → y ∈ D → op x y ∈ D) :
    img2 D op X (Y ∩ Z) ⊆ img2 D op X Y ∩ img2 D op X Z := fun w hw => by
  obtain ⟨x, y, hxD, hyD, hxX, hyYZ, rfl⟩ := (mem_img2 hop).mp hw
  have ⟨hyY, hyZ⟩ := (XBOOLE_0.def4 Y Z y).mp hyYZ
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(mem_img2 hop).mpr ⟨x, y, hxD, hyD, hxX, hyY, rfl⟩,
     (mem_img2 hop).mpr ⟨x, y, hxD, hyD, hxX, hyZ, rfl⟩⟩

private theorem img2_singleton {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {x y : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D) (hxD : x ∈ D) (hyD : y ∈ D) :
    img2 D op (TARSKI.singleton x) (TARSKI.singleton y) = TARSKI.singleton (op x y) := by
  apply extensionality; intro w
  rw [mem_img2 hop, TARSKI.def1]
  constructor
  · rintro ⟨a, b, _, _, ha, hb, rfl⟩
    rw [(TARSKI.def1 _ _).mp ha, (TARSKI.def1 _ _).mp hb]
  · intro hw; exact ⟨x, y, hxD, hyD, (TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl, hw⟩

private theorem img2_singleton_upair {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {x y z : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D)
    (hxD : x ∈ D) (hyD : y ∈ D) (hzD : z ∈ D) :
    img2 D op (TARSKI.singleton x) (upair y z) = upair (op x y) (op x z) := by
  rw [ENUMSET1.th1, img2_union_right hop, img2_singleton hop hxD hyD, img2_singleton hop hxD hzD, ← ENUMSET1.th1]

private theorem img2_upair_singleton {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {x y z : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D)
    (hxD : x ∈ D) (hyD : y ∈ D) (hzD : z ∈ D) :
    img2 D op (upair x y) (TARSKI.singleton z) = upair (op x z) (op y z) := by
  rw [ENUMSET1.th1, img2_union_left hop, img2_singleton hop hxD hzD, img2_singleton hop hyD hzD, ← ENUMSET1.th1]

private theorem img2_upair_upair {D : TarskiSet.{u}} {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {x y z w : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D)
    (hxD : x ∈ D) (hyD : y ∈ D) (hzD : z ∈ D) (hwD : w ∈ D) :
    img2 D op (upair x y) (upair z w) =
      ENUMSET1.enumset4 (op x z) (op x w) (op y z) (op y w) := by
  rw [ENUMSET1.th1 (x1 := x) (x2 := y), img2_union_left hop, img2_singleton_upair hop hxD hzD hwD,
      img2_singleton_upair hop hyD hzD hwD, ← ENUMSET1.th5]

private theorem img2_singleton_left_eq_img1 {D : TarskiSet.{u}}
    {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {x Y : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D) (hxD : x ∈ D) :
    img2 D op (TARSKI.singleton x) Y = img1 D (op x) Y := by
  apply extensionality; intro w
  rw [mem_img2 hop, mem_img1 (fun b hb => hop x b hxD hb)]
  constructor
  · rintro ⟨a, b, _, hbD, ha, hbY, rfl⟩
    rw [(TARSKI.def1 _ _).mp ha]; exact ⟨b, hbD, hbY, rfl⟩
  · rintro ⟨b, hbD, hbY, rfl⟩
    exact ⟨x, b, hxD, hbD, (TARSKI.def1 _ _).mpr rfl, hbY, rfl⟩

private theorem img2_singleton_right_eq_img1 {D : TarskiSet.{u}}
    {op : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {X y : TarskiSet.{u}} (hop : ∀ a b, a ∈ D → b ∈ D → op a b ∈ D) (hyD : y ∈ D) :
    img2 D op X (TARSKI.singleton y) = img1 D (fun a => op a y) X := by
  apply extensionality; intro w
  rw [mem_img2 hop, mem_img1 (fun a ha => hop a y ha hyD)]
  constructor
  · rintro ⟨a, b, haD, _, haX, hb, rfl⟩
    rw [(TARSKI.def1 _ _).mp hb]; exact ⟨a, haD, haX, rfl⟩
  · rintro ⟨a, haD, haX, rfl⟩
    exact ⟨a, y, haD, hyD, haX, (TARSKI.def1 _ _).mpr rfl, rfl⟩

/-! ## Carrier closure helpers & quadruple registrations -/

private theorem extNeg_mem : ∀ x : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → (-ᵉ x) ∈ NUMBERS.ExtREAL :=
  fun _ _ => XXREAL_3.extNeg_isExtReal

private theorem cplxNeg_mem : ∀ x : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → (-ᶜ x) ∈ NUMBERS.COMPLEX :=
  fun _ hx => XCMPLX_0.neg_isComplex hx

private theorem extInv_mem : ∀ x : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → XXREAL_3.extInv x ∈ NUMBERS.ExtREAL :=
  fun _ _ => XXREAL_3.extInv_isExtReal

private theorem cplxInv_mem : ∀ x : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → XCMPLX_0.inv x ∈ NUMBERS.COMPLEX :=
  fun _ hx => XCMPLX_0.inv_isComplex hx

private theorem extAdd_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → y ∈ NUMBERS.ExtREAL → (x +ᵉ y) ∈ NUMBERS.ExtREAL :=
  fun _ _ _ _ => XXREAL_3.extAdd_isExtReal

private theorem cplxAdd_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → (x +ᶜ y) ∈ NUMBERS.COMPLEX :=
  fun _ _ hx hy => XCMPLX_0.add_isComplex hx hy

private theorem extSub_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → y ∈ NUMBERS.ExtREAL → (x -ᵉ y) ∈ NUMBERS.ExtREAL :=
  fun _ _ _ _ => XXREAL_3.extSub_isExtReal

private theorem cplxSub_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → (x -ᶜ y) ∈ NUMBERS.COMPLEX :=
  fun _ _ hx hy => XCMPLX_0.sub_isComplex hx hy

private theorem extMul_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → y ∈ NUMBERS.ExtREAL → (x *ᵉ y) ∈ NUMBERS.ExtREAL :=
  fun _ _ _ _ => XXREAL_3.extMul_isExtReal

private theorem cplxMul_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → (x *ᶜ y) ∈ NUMBERS.COMPLEX :=
  fun _ _ hx hy => XCMPLX_0.mul_isComplex hx hy

private theorem extDiv_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.ExtREAL → y ∈ NUMBERS.ExtREAL → (x /ᵉ y) ∈ NUMBERS.ExtREAL :=
  fun _ _ _ _ => XXREAL_3.extDiv_isExtReal

private theorem cplxDiv_mem : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → (x /ᶜ y) ∈ NUMBERS.COMPLEX :=
  fun _ _ hx hy => XCMPLX_0.div_isComplex hx hy

private theorem cplxNeg_inj : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → -ᶜ x = -ᶜ y → x = y := by
  intro x y hx hy h
  have := congrArg XCMPLX_0.neg h
  rwa [XCMPLX_0.neg_involutive hx, XCMPLX_0.neg_involutive hy] at this

private theorem cplxInv_inj : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → XCMPLX_0.inv x = XCMPLX_0.inv y → x = y := by
  intro x y hx hy h
  have := congrArg XCMPLX_0.inv h
  rwa [XCMPLX_0.inv_involutive hx, XCMPLX_0.inv_involutive hy] at this

private theorem enumset4_complex_membered {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    MEMBERED.isComplexMembered (ENUMSET1.enumset4 a b c d) := by
  intro x hx
  rw [ENUMSET1.th5, XBOOLE_0.def3, upair_iff, upair_iff] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption

private theorem enumset4_extReal_membered {a b c d : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (hc : XXREAL_0.isExtReal c) (hd : XXREAL_0.isExtReal d) :
    MEMBERED.isExtRealMembered (ENUMSET1.enumset4 a b c d) := by
  intro x hx
  rw [ENUMSET1.th5, XBOOLE_0.def3, upair_iff, upair_iff] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption

/-! ## `Def1`–`Def4` & `Th1`–`Th38`: Negation & Reciprocal of Sets -/

/-- `MEMBER_1:def 1` — Pointwise negation `--F` of an extended-real-membered set. -/
noncomputable def extNegSet (F : TarskiSet.{u}) : TarskiSet.{u} := img1 NUMBERS.ExtREAL XXREAL_3.extNeg F

theorem extNegSet_isExtRealMembered {F : TarskiSet.{u}} : MEMBERED.isExtRealMembered (extNegSet F) :=
  img1_sub_carrier

theorem extNegSet_involutive {F : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) :
    extNegSet (extNegSet F) = F :=
  img1_involutive extNeg_mem (fun _ hx => XXREAL_3.extNeg_involutive hx) hF

theorem th1 {F f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    f ∈ F ↔ -ᵉ f ∈ extNegSet F := by
  rw [extNegSet, mem_img1 extNeg_mem]
  exact ⟨fun h => ⟨f, hf, h, rfl⟩, fun ⟨w, hw, hwF, heq⟩ => XXREAL_3.th10 hf hw heq ▸ hwF⟩

theorem th2 {F f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    -ᵉ f ∈ F ↔ f ∈ extNegSet F := by
  have h := th1 (F := F) (f := -ᵉ f) XXREAL_3.extNeg_isExtReal
  rwa [XXREAL_3.extNeg_involutive hf] at h

theorem extNegSet_empty : extNegSet (∅ : TarskiSet.{u}) = ∅ := img1_empty extNeg_mem
theorem extNegSet_nonempty {F : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extNegSet F ≠ ∅ := img1_nonempty extNeg_mem hF hne

theorem lm1 {F G : TarskiSet.{u}} (h : F ⊆ G) : extNegSet F ⊆ extNegSet G := img1_mono extNeg_mem h

theorem th3 {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G) :
    F ⊆ G ↔ extNegSet F ⊆ extNegSet G :=
  ⟨lm1, fun h => by rw [← extNegSet_involutive hF, ← extNegSet_involutive hG]; exact lm1 h⟩

theorem th4 {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G)
    (h : extNegSet F = extNegSet G) : F = G := by
  rw [← extNegSet_involutive hF, ← extNegSet_involutive hG, h]

theorem th5 (F G : TarskiSet.{u}) : extNegSet (F ∪ G) = extNegSet F ∪ extNegSet G := img1_union extNeg_mem
theorem th6 (F G : TarskiSet.{u}) : extNegSet (F ∩ G) = extNegSet F ∩ extNegSet G :=
  img1_inter_inj extNeg_mem (fun _ _ hx hy h => XXREAL_3.th10 hx hy h)
theorem th7 (F G : TarskiSet.{u}) : extNegSet (F \ G) = extNegSet F \ extNegSet G :=
  img1_diff_inj extNeg_mem (fun _ _ hx hy h => XXREAL_3.th10 hx hy h)
theorem th8 (F G : TarskiSet.{u}) : extNegSet (F ∆ G) = extNegSet F ∆ extNegSet G :=
  img1_symmdiff_inj extNeg_mem (fun _ _ hx hy h => XXREAL_3.th10 hx hy h)
theorem th9 {f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extNegSet (TARSKI.singleton f) = TARSKI.singleton (-ᵉ f) := img1_singleton extNeg_mem hf
theorem th10 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extNegSet (upair f g) = upair (-ᵉ f) (-ᵉ g) := img1_upair extNeg_mem hf hg

/-- `MEMBER_1:def 2` — Pointwise negation `--A` of a complex-membered set. -/
noncomputable def cplxNegSet (A : TarskiSet.{u}) : TarskiSet.{u} := img1 NUMBERS.COMPLEX XCMPLX_0.neg A

theorem cplxNegSet_isComplexMembered {A : TarskiSet.{u}} : MEMBERED.isComplexMembered (cplxNegSet A) :=
  img1_sub_carrier

theorem cplxNegSet_involutive {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) :
    cplxNegSet (cplxNegSet A) = A :=
  img1_involutive cplxNeg_mem (fun _ hx => XCMPLX_0.neg_involutive hx) hA

theorem th11 {A a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a ∈ A ↔ -ᶜ a ∈ cplxNegSet A := by
  rw [cplxNegSet, mem_img1 cplxNeg_mem]
  exact ⟨fun h => ⟨a, ha, h, rfl⟩, fun ⟨w, hw, hwA, heq⟩ => cplxNeg_inj a w ha hw heq ▸ hwA⟩

theorem th12 {A a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    -ᶜ a ∈ A ↔ a ∈ cplxNegSet A := by
  have h := th11 (A := A) (a := -ᶜ a) (XCMPLX_0.neg_isComplex ha)
  rwa [XCMPLX_0.neg_involutive ha] at h

theorem cplxNegSet_empty : cplxNegSet (∅ : TarskiSet.{u}) = ∅ := img1_empty cplxNeg_mem
theorem cplxNegSet_nonempty {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxNegSet A ≠ ∅ := img1_nonempty cplxNeg_mem hA hne
theorem cplxNegSet_real {A : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxNegSet A) := fun z hz => by
  obtain ⟨x, _, hxA, rfl⟩ := (mem_img1 cplxNeg_mem).mp hz
  exact XREAL_0.neg_isReal (hA x hxA)
theorem cplxNegSet_rat {A : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxNegSet A) := fun z hz => by
  obtain ⟨x, _, hxA, rfl⟩ := (mem_img1 cplxNeg_mem).mp hz
  exact RAT_1.neg_isRational (hA x hxA)
theorem cplxNegSet_int {A : TarskiSet.{u}} (hA : MEMBERED.isIntegerMembered A) :
    MEMBERED.isIntegerMembered (cplxNegSet A) := fun z hz => by
  obtain ⟨x, _, hxA, rfl⟩ := (mem_img1 cplxNeg_mem).mp hz
  exact INT_1.neg_isInteger (hA x hxA)
theorem cplxNegSet_eq_extNegSet {A : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) :
    cplxNegSet A = extNegSet A := by
  apply extensionality; intro z
  rw [cplxNegSet, extNegSet, mem_img1 cplxNeg_mem, mem_img1 extNeg_mem]
  exact ⟨fun ⟨x, _, hxA, hz⟩ => ⟨x, XREAL_0.real_isExtReal (hA x hxA), hxA, hz.trans (XXREAL_3.extNeg_real (hA x hxA)).symm⟩,
         fun ⟨x, _, hxA, hz⟩ => ⟨x, XREAL_0.real_isComplex (hA x hxA), hxA, hz.trans (XXREAL_3.extNeg_real (hA x hxA))⟩⟩

theorem lm2 {A B : TarskiSet.{u}} (h : A ⊆ B) : cplxNegSet A ⊆ cplxNegSet B := img1_mono cplxNeg_mem h
theorem th13 {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B) :
    A ⊆ B ↔ cplxNegSet A ⊆ cplxNegSet B :=
  ⟨lm2, fun h => by rw [← cplxNegSet_involutive hA, ← cplxNegSet_involutive hB]; exact lm2 h⟩
theorem th14 {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (h : cplxNegSet A = cplxNegSet B) : A = B := by
  rw [← cplxNegSet_involutive hA, ← cplxNegSet_involutive hB, h]
theorem th15 (A B : TarskiSet.{u}) : cplxNegSet (A ∪ B) = cplxNegSet A ∪ cplxNegSet B := img1_union cplxNeg_mem
theorem th16 (A B : TarskiSet.{u}) : cplxNegSet (A ∩ B) = cplxNegSet A ∩ cplxNegSet B := img1_inter_inj cplxNeg_mem cplxNeg_inj
theorem th17 (A B : TarskiSet.{u}) : cplxNegSet (A \ B) = cplxNegSet A \ cplxNegSet B := img1_diff_inj cplxNeg_mem cplxNeg_inj
theorem th18 (A B : TarskiSet.{u}) : cplxNegSet (A ∆ B) = cplxNegSet A ∆ cplxNegSet B := img1_symmdiff_inj cplxNeg_mem cplxNeg_inj
theorem th19 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxNegSet (TARSKI.singleton a) = TARSKI.singleton (-ᶜ a) := img1_singleton cplxNeg_mem ha
theorem th20 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxNegSet (upair a b) = upair (-ᶜ a) (-ᶜ b) := img1_upair cplxNeg_mem ha hb

/-- `MEMBER_1:def 3` — Pointwise reciprocal `F""` of an extended-real-membered set. -/
noncomputable def extInvSet (F : TarskiSet.{u}) : TarskiSet.{u} := img1 NUMBERS.ExtREAL XXREAL_3.extInv F

theorem extInvSet_isExtRealMembered {F : TarskiSet.{u}} : MEMBERED.isExtRealMembered (extInvSet F) :=
  img1_sub_carrier
theorem th21 {F f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (h : f ∈ F) :
    XXREAL_3.extInv f ∈ extInvSet F := (mem_img1 extInv_mem).mpr ⟨f, hf, h, rfl⟩
theorem extInvSet_empty : extInvSet (∅ : TarskiSet.{u}) = ∅ := img1_empty extInv_mem
theorem extInvSet_nonempty {F : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extInvSet F ≠ ∅ := img1_nonempty extInv_mem hF hne
theorem th22 {F G : TarskiSet.{u}} (h : F ⊆ G) : extInvSet F ⊆ extInvSet G := img1_mono extInv_mem h
theorem th23 (F G : TarskiSet.{u}) : extInvSet (F ∪ G) = extInvSet F ∪ extInvSet G := img1_union extInv_mem
theorem th24 (F G : TarskiSet.{u}) : extInvSet (F ∩ G) ⊆ extInvSet F ∩ extInvSet G := img1_inter_sub extInv_mem
theorem th25 (F : TarskiSet.{u}) : extNegSet (extInvSet F) = extInvSet (extNegSet F) := by
  apply extensionality; intro z
  simp only [extNegSet, extInvSet, mem_img1 extNeg_mem, mem_img1 extInv_mem]
  constructor
  · rintro ⟨y, _, ⟨x, hxD, hxF, rfl⟩, rfl⟩
    exact ⟨-ᵉ x, XXREAL_3.extNeg_isExtReal, ⟨x, hxD, hxF, rfl⟩, (XXREAL_3.th99 hxD).symm⟩
  · rintro ⟨y, _, ⟨x, hxD, hxF, rfl⟩, rfl⟩
    exact ⟨XXREAL_3.extInv x, XXREAL_3.extInv_isExtReal, ⟨x, hxD, hxF, rfl⟩, XXREAL_3.th99 hxD⟩
theorem th26 {f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extInvSet (TARSKI.singleton f) = TARSKI.singleton (XXREAL_3.extInv f) := img1_singleton extInv_mem hf
theorem th27 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extInvSet (upair f g) = upair (XXREAL_3.extInv f) (XXREAL_3.extInv g) := img1_upair extInv_mem hf hg

/-- `MEMBER_1:def 4` — Pointwise reciprocal `A""` of a complex-membered set. -/
noncomputable def cplxInvSet (A : TarskiSet.{u}) : TarskiSet.{u} := img1 NUMBERS.COMPLEX XCMPLX_0.inv A

theorem cplxInvSet_isComplexMembered {A : TarskiSet.{u}} : MEMBERED.isComplexMembered (cplxInvSet A) :=
  img1_sub_carrier
theorem cplxInvSet_involutive {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) :
    cplxInvSet (cplxInvSet A) = A :=
  img1_involutive cplxInv_mem (fun _ hx => XCMPLX_0.inv_involutive hx) hA
theorem th28 {A a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a ∈ A ↔ XCMPLX_0.inv a ∈ cplxInvSet A := by
  rw [cplxInvSet, mem_img1 cplxInv_mem]
  exact ⟨fun h => ⟨a, ha, h, rfl⟩, fun ⟨w, hw, hwA, heq⟩ => cplxInv_inj a w ha hw heq ▸ hwA⟩
theorem th29 {A a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.inv a ∈ A ↔ a ∈ cplxInvSet A := by
  have h := th28 (A := A) (a := XCMPLX_0.inv a) (XCMPLX_0.inv_isComplex ha)
  rwa [XCMPLX_0.inv_involutive ha] at h
theorem cplxInvSet_empty : cplxInvSet (∅ : TarskiSet.{u}) = ∅ := img1_empty cplxInv_mem
theorem cplxInvSet_nonempty {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxInvSet A ≠ ∅ := img1_nonempty cplxInv_mem hA hne
theorem cplxInvSet_real {A : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxInvSet A) := fun z hz => by
  obtain ⟨x, _, hxA, rfl⟩ := (mem_img1 cplxInv_mem).mp hz
  exact XREAL_0.inv_isReal (hA x hxA)
theorem cplxInvSet_rat {A : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxInvSet A) := fun z hz => by
  obtain ⟨x, _, hxA, rfl⟩ := (mem_img1 cplxInv_mem).mp hz
  exact RAT_1.inv_isRational (hA x hxA)
theorem cplxInvSet_eq_extInvSet {A : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) :
    cplxInvSet A = extInvSet A := by
  apply extensionality; intro z
  rw [cplxInvSet, extInvSet, mem_img1 cplxInv_mem, mem_img1 extInv_mem]
  exact ⟨fun ⟨x, _, hxA, hz⟩ => ⟨x, XREAL_0.real_isExtReal (hA x hxA), hxA, hz.trans (XXREAL_3.extInv_real (hA x hxA)).symm⟩,
         fun ⟨x, _, hxA, hz⟩ => ⟨x, XREAL_0.real_isComplex (hA x hxA), hxA, hz.trans (XXREAL_3.extInv_real (hA x hxA))⟩⟩
theorem lm3 {A B : TarskiSet.{u}} (h : A ⊆ B) : cplxInvSet A ⊆ cplxInvSet B := img1_mono cplxInv_mem h
theorem th30 {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B) :
    A ⊆ B ↔ cplxInvSet A ⊆ cplxInvSet B :=
  ⟨lm3, fun h => by rw [← cplxInvSet_involutive hA, ← cplxInvSet_involutive hB]; exact lm3 h⟩
theorem th31 {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (h : cplxInvSet A = cplxInvSet B) : A = B := by
  rw [← cplxInvSet_involutive hA, ← cplxInvSet_involutive hB, h]
theorem th32 (A B : TarskiSet.{u}) : cplxInvSet (A ∪ B) = cplxInvSet A ∪ cplxInvSet B := img1_union cplxInv_mem
theorem th33 (A B : TarskiSet.{u}) : cplxInvSet (A ∩ B) = cplxInvSet A ∩ cplxInvSet B := img1_inter_inj cplxInv_mem cplxInv_inj
theorem th34 (A B : TarskiSet.{u}) : cplxInvSet (A \ B) = cplxInvSet A \ cplxInvSet B := img1_diff_inj cplxInv_mem cplxInv_inj
theorem th35 (A B : TarskiSet.{u}) : cplxInvSet (A ∆ B) = cplxInvSet A ∆ cplxInvSet B := img1_symmdiff_inj cplxInv_mem cplxInv_inj

private theorem cplx_inv_neg {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_0.inv (-ᶜ a) = -ᶜ (XCMPLX_0.inv a) := by
  by_cases ha0 : a = ∅
  · subst ha0
    have h0 : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
      have := XCMPLX_0.def6 (XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1))
      rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1))
            (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1)))] at this
      have h0r : XREAL_0.isReal (∅ : TarskiSet.{u}) := ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1
      rw [XCMPLX_0.add_real (XREAL_0.neg_isReal h0r) h0r, ARYTM_0.th11 (XREAL_0.neg_isReal h0r) h0r rfl] at this
      exact this
    rw [h0, XCMPLX_0.inv_zero, h0]
  · have hna0 : -ᶜ a ≠ ∅ := fun h => ha0 (XCMPLX_1.th134 ha h)
    refine XCMPLX_1.th5 (XCMPLX_0.inv_isComplex (XCMPLX_0.neg_isComplex ha))
      (XCMPLX_0.neg_isComplex (XCMPLX_0.inv_isComplex ha))
      (XCMPLX_0.neg_isComplex ha) hna0 ?_
    rw [XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex (XCMPLX_0.neg_isComplex ha)) (XCMPLX_0.neg_isComplex ha),
        (XCMPLX_0.def7 (XCMPLX_0.neg_isComplex ha)).1 hna0,
        XCMPLX_1.th174 (XCMPLX_0.inv_isComplex ha) (XCMPLX_0.neg_isComplex ha),
        XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex ha) (XCMPLX_0.neg_isComplex ha),
        XCMPLX_1.th174 ha (XCMPLX_0.inv_isComplex ha),
        XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex ha (XCMPLX_0.inv_isComplex ha)),
        (XCMPLX_0.def7 ha).1 ha0]

theorem th36 (A : TarskiSet.{u}) : cplxNegSet (cplxInvSet A) = cplxInvSet (cplxNegSet A) := by
  apply extensionality; intro z
  simp only [cplxNegSet, cplxInvSet, mem_img1 cplxNeg_mem, mem_img1 cplxInv_mem]
  constructor
  · rintro ⟨y, _, ⟨x, hxD, hxA, rfl⟩, rfl⟩
    exact ⟨-ᶜ x, XCMPLX_0.neg_isComplex hxD, ⟨x, hxD, hxA, rfl⟩, (cplx_inv_neg hxD).symm⟩
  · rintro ⟨y, _, ⟨x, hxD, hxA, rfl⟩, rfl⟩
    exact ⟨XCMPLX_0.inv x, XCMPLX_0.inv_isComplex hxD, ⟨x, hxD, hxA, rfl⟩, cplx_inv_neg hxD⟩
theorem th37 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxInvSet (TARSKI.singleton a) = TARSKI.singleton (XCMPLX_0.inv a) := img1_singleton cplxInv_mem ha
theorem th38 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxInvSet (upair a b) = upair (XCMPLX_0.inv a) (XCMPLX_0.inv b) := img1_upair cplxInv_mem ha hb

/-! ## `Def5`–`Def8` & `Th39`–`Th78`: Addition & Subtraction of Sets -/

/-- `MEMBER_1:def 5` — Pointwise addition `F ++ G` of extended-real-membered sets. -/
noncomputable def extAddSet (F G : TarskiSet.{u}) : TarskiSet.{u} := img2 NUMBERS.ExtREAL XXREAL_3.extAdd F G

theorem extAddSet_comm (F G : TarskiSet.{u}) : extAddSet F G = extAddSet G F :=
  img2_comm extAdd_mem (fun x y _ _ => XXREAL_3.extAdd_comm x y)
theorem th39 {F G f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hfF : f ∈ F) (hgG : g ∈ G) : f +ᵉ g ∈ extAddSet F G :=
  (mem_img2 extAdd_mem).mpr ⟨f, g, hf, hg, hfF, hgG, rfl⟩
theorem extAddSet_empty_left (G : TarskiSet.{u}) : extAddSet ∅ G = ∅ := img2_empty_left extAdd_mem
theorem extAddSet_empty_right (F : TarskiSet.{u}) : extAddSet F ∅ = ∅ := img2_empty_right extAdd_mem
theorem extAddSet_nonempty {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G)
    (hFn : F ≠ ∅) (hGn : G ≠ ∅) : extAddSet F G ≠ ∅ := img2_nonempty extAdd_mem hF hG hFn hGn
theorem extAddSet_isExtRealMembered (F G : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extAddSet F G) := img2_sub_carrier
theorem th40 {F G H I : TarskiSet.{u}} (h1 : F ⊆ G) (h2 : H ⊆ I) : extAddSet F H ⊆ extAddSet G I :=
  img2_mono extAdd_mem h1 h2
theorem th41 (F G H : TarskiSet.{u}) : extAddSet F (G ∪ H) = extAddSet F G ∪ extAddSet F H := img2_union_right extAdd_mem
theorem th42 (F G H : TarskiSet.{u}) : extAddSet F (G ∩ H) ⊆ extAddSet F G ∩ extAddSet F H := img2_inter_right_sub extAdd_mem
theorem th43 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extAddSet (TARSKI.singleton f) (TARSKI.singleton g) = TARSKI.singleton (f +ᵉ g) := img2_singleton extAdd_mem hf hg
theorem th44 {f g h : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hh : XXREAL_0.isExtReal h) :
    extAddSet (TARSKI.singleton f) (upair g h) = upair (f +ᵉ g) (f +ᵉ h) := img2_singleton_upair extAdd_mem hf hg hh
theorem th45 {f g h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extAddSet (upair f g) (upair h i) = ENUMSET1.enumset4 (f +ᵉ h) (f +ᵉ i) (g +ᵉ h) (g +ᵉ i) :=
  img2_upair_upair extAdd_mem hf hg hh hi

/-- `MEMBER_1:def 6` — Pointwise addition `A ++ B` of complex-membered sets. -/
noncomputable def cplxAddSet (A B : TarskiSet.{u}) : TarskiSet.{u} := img2 NUMBERS.COMPLEX XCMPLX_0.add A B

theorem cplxAddSet_comm (A B : TarskiSet.{u}) : cplxAddSet A B = cplxAddSet B A :=
  img2_comm cplxAdd_mem (fun _ _ hx hy => XCMPLX_0.add_comm hx hy)
theorem th46 {A B a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (haA : a ∈ A) (hbB : b ∈ B) : a +ᶜ b ∈ cplxAddSet A B :=
  (mem_img2 cplxAdd_mem).mpr ⟨a, b, ha, hb, haA, hbB, rfl⟩
theorem cplxAddSet_empty_left (B : TarskiSet.{u}) : cplxAddSet ∅ B = ∅ := img2_empty_left cplxAdd_mem
theorem cplxAddSet_empty_right (A : TarskiSet.{u}) : cplxAddSet A ∅ = ∅ := img2_empty_right cplxAdd_mem
theorem cplxAddSet_nonempty {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (hAn : A ≠ ∅) (hBn : B ≠ ∅) : cplxAddSet A B ≠ ∅ := img2_nonempty cplxAdd_mem hA hB hAn hBn
theorem cplxAddSet_isComplexMembered (A B : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxAddSet A B) := img2_sub_carrier
theorem cplxAddSet_real {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    MEMBERED.isRealMembered (cplxAddSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxAdd_mem).mp hz
  exact XREAL_0.add_isReal (hA x hx) (hB y hy)
theorem cplxAddSet_rat {A B : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) (hB : MEMBERED.isRationalMembered B) :
    MEMBERED.isRationalMembered (cplxAddSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxAdd_mem).mp hz
  exact RAT_1.add_isRational (hA x hx) (hB y hy)
theorem cplxAddSet_int {A B : TarskiSet.{u}} (hA : MEMBERED.isIntegerMembered A) (hB : MEMBERED.isIntegerMembered B) :
    MEMBERED.isIntegerMembered (cplxAddSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxAdd_mem).mp hz
  exact INT_1.add_isInteger (hA x hx) (hB y hy)
theorem cplxAddSet_nat {A B : TarskiSet.{u}} (hA : MEMBERED.isNaturalMembered A) (hB : MEMBERED.isNaturalMembered B) :
    MEMBERED.isNaturalMembered (cplxAddSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxAdd_mem).mp hz
  exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural ((ORDINAL1.def12 _).mpr (hA x hx)) ((ORDINAL1.def12 _).mpr (hB y hy)))
theorem cplxAddSet_eq_extAddSet {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    cplxAddSet A B = extAddSet A B := by
  apply extensionality; intro z
  rw [cplxAddSet, extAddSet, mem_img2 cplxAdd_mem, mem_img2 extAdd_mem]
  exact ⟨fun ⟨x, y, _, _, hx, hy, hz⟩ =>
          ⟨x, y, XREAL_0.real_isExtReal (hA x hx), XREAL_0.real_isExtReal (hB y hy), hx, hy,
           hz.trans (XXREAL_3.extAdd_real (hA x hx) (hB y hy)).symm⟩,
         fun ⟨x, y, _, _, hx, hy, hz⟩ =>
          ⟨x, y, XREAL_0.real_isComplex (hA x hx), XREAL_0.real_isComplex (hB y hy), hx, hy,
           hz.trans (XXREAL_3.extAdd_real (hA x hx) (hB y hy))⟩⟩
theorem th47 {A B C D : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : C ⊆ D) : cplxAddSet A C ⊆ cplxAddSet B D :=
  img2_mono cplxAdd_mem h1 h2
theorem th48 (A B C : TarskiSet.{u}) : cplxAddSet A (B ∪ C) = cplxAddSet A B ∪ cplxAddSet A C := img2_union_right cplxAdd_mem
theorem th49 (A B C : TarskiSet.{u}) : cplxAddSet A (B ∩ C) ⊆ cplxAddSet A B ∩ cplxAddSet A C := img2_inter_right_sub cplxAdd_mem
theorem th50 (A B C : TarskiSet.{u}) : cplxAddSet (cplxAddSet A B) C = cplxAddSet A (cplxAddSet B C) :=
  img2_assoc cplxAdd_mem (fun _ _ _ hx hy hz => (XCMPLX_1.th1 hx hy hz).symm)
theorem th51 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxAddSet (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (a +ᶜ b) := img2_singleton cplxAdd_mem ha hb
theorem th52 {a s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxAddSet (TARSKI.singleton a) (upair s t) = upair (a +ᶜ s) (a +ᶜ t) := img2_singleton_upair cplxAdd_mem ha hs ht
theorem th53 {a b s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxAddSet (upair a b) (upair s t) = ENUMSET1.enumset4 (a +ᶜ s) (a +ᶜ t) (b +ᶜ s) (b +ᶜ t) :=
  img2_upair_upair cplxAdd_mem ha hb hs ht

/-- `MEMBER_1:def 7` — Pointwise subtraction `F -- G = F ++ (--G)`. -/
noncomputable def extSubSet (F G : TarskiSet.{u}) : TarskiSet.{u} := extAddSet F (extNegSet G)

theorem th54 (F G : TarskiSet.{u}) : extSubSet F G = img2 NUMBERS.ExtREAL XXREAL_3.extSub F G := by
  apply extensionality; intro z
  rw [extSubSet, extAddSet, mem_img2 extAdd_mem, mem_img2 extSub_mem]
  constructor
  · rintro ⟨w1, nw2, hw1D, _, hw1F, hnw2, rfl⟩
    obtain ⟨w2, hw2D, hw2G, rfl⟩ := (mem_img1 extNeg_mem).mp hnw2
    exact ⟨w1, w2, hw1D, hw2D, hw1F, hw2G, rfl⟩
  · rintro ⟨w1, w2, hw1D, hw2D, hw1F, hw2G, rfl⟩
    exact ⟨w1, -ᵉ w2, hw1D, XXREAL_3.extNeg_isExtReal, hw1F, (mem_img1 extNeg_mem).mpr ⟨w2, hw2D, hw2G, rfl⟩, rfl⟩

theorem th55 {F G f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hfF : f ∈ F) (hgG : g ∈ G) : f -ᵉ g ∈ extSubSet F G := by
  rw [th54]; exact (mem_img2 extSub_mem).mpr ⟨f, g, hf, hg, hfF, hgG, rfl⟩
theorem extSubSet_empty_left (G : TarskiSet.{u}) : extSubSet ∅ G = ∅ := extAddSet_empty_left _
theorem extSubSet_empty_right (F : TarskiSet.{u}) : extSubSet F ∅ = ∅ := by rw [extSubSet, extNegSet_empty, extAddSet_empty_right]
theorem extSubSet_nonempty {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G)
    (hFn : F ≠ ∅) (hGn : G ≠ ∅) : extSubSet F G ≠ ∅ :=
  extAddSet_nonempty hF extNegSet_isExtRealMembered hFn (extNegSet_nonempty hG hGn)
theorem extSubSet_isExtRealMembered (F G : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extSubSet F G) :=
  extAddSet_isExtRealMembered _ _
theorem th56 {F G H I : TarskiSet.{u}} (h1 : F ⊆ G) (h2 : H ⊆ I) : extSubSet F H ⊆ extSubSet G I :=
  th40 h1 (lm1 h2)
theorem th57 (F G H : TarskiSet.{u}) : extSubSet F (G ∪ H) = extSubSet F G ∪ extSubSet F H := by
  rw [extSubSet, th5, th41]; rfl
theorem th58 (F G H : TarskiSet.{u}) : extSubSet F (G ∩ H) ⊆ extSubSet F G ∩ extSubSet F H := by
  rw [extSubSet, th6]; exact th42 F (extNegSet G) (extNegSet H)
theorem lm4 (F G : TarskiSet.{u}) : extNegSet (extAddSet F G) = extAddSet (extNegSet F) (extNegSet G) := by
  apply extensionality; intro z
  simp only [extNegSet, extAddSet, mem_img1 extNeg_mem, mem_img2 extAdd_mem]
  constructor
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩, rfl⟩
    exact ⟨-ᵉ x, -ᵉ y, XXREAL_3.extNeg_isExtReal, XXREAL_3.extNeg_isExtReal,
           ⟨x, hxD, hxF, rfl⟩, ⟨y, hyD, hyG, rfl⟩, XXREAL_3.th9 hxD hyD⟩
  · rintro ⟨nx, ny, _, _, ⟨x, hxD, hxF, rfl⟩, ⟨y, hyD, hyG, rfl⟩, rfl⟩
    exact ⟨x +ᵉ y, XXREAL_3.extAdd_isExtReal, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩,
           (XXREAL_3.th9 hxD hyD).symm⟩
theorem th59 (F G : TarskiSet.{u}) : extNegSet (extAddSet F G) = extSubSet (extNegSet F) G := lm4 F G
theorem th60 {F G : TarskiSet.{u}} (hG : MEMBERED.isExtRealMembered G) :
    extNegSet (extSubSet F G) = extAddSet (extNegSet F) G := by
  rw [extSubSet, lm4, extNegSet_involutive hG]
theorem th61 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extSubSet (TARSKI.singleton f) (TARSKI.singleton g) = TARSKI.singleton (f -ᵉ g) := by
  rw [th54]; exact img2_singleton extSub_mem hf hg
theorem th62 {f h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extSubSet (TARSKI.singleton f) (upair h i) = upair (f -ᵉ h) (f -ᵉ i) := by
  rw [th54]; exact img2_singleton_upair extSub_mem hf hh hi
theorem th63 {f g h : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hh : XXREAL_0.isExtReal h) :
    extSubSet (upair f g) (TARSKI.singleton h) = upair (f -ᵉ h) (g -ᵉ h) := by
  rw [th54]; exact img2_upair_singleton extSub_mem hf hg hh
theorem th64 {f g h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extSubSet (upair f g) (upair h i) = ENUMSET1.enumset4 (f -ᵉ h) (f -ᵉ i) (g -ᵉ h) (g -ᵉ i) := by
  rw [th54]; exact img2_upair_upair extSub_mem hf hg hh hi

/-- `MEMBER_1:def 8` — Pointwise subtraction `A -- B = A ++ (--B)`. -/
noncomputable def cplxSubSet (A B : TarskiSet.{u}) : TarskiSet.{u} := cplxAddSet A (cplxNegSet B)

theorem th65 (A B : TarskiSet.{u}) : cplxSubSet A B = img2 NUMBERS.COMPLEX XCMPLX_0.sub A B := by
  apply extensionality; intro z
  rw [cplxSubSet, cplxAddSet, mem_img2 cplxAdd_mem, mem_img2 cplxSub_mem]
  constructor
  · rintro ⟨c1, nc2, hc1D, _, hc1A, hnc2, rfl⟩
    obtain ⟨c2, hc2D, hc2B, rfl⟩ := (mem_img1 cplxNeg_mem).mp hnc2
    exact ⟨c1, c2, hc1D, hc2D, hc1A, hc2B, rfl⟩
  · rintro ⟨c1, c2, hc1D, hc2D, hc1A, hc2B, rfl⟩
    exact ⟨c1, -ᶜ c2, hc1D, XCMPLX_0.neg_isComplex hc2D, hc1A, (mem_img1 cplxNeg_mem).mpr ⟨c2, hc2D, hc2B, rfl⟩, rfl⟩
theorem th66 {A B a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (haA : a ∈ A) (hbB : b ∈ B) : a -ᶜ b ∈ cplxSubSet A B := by
  rw [th65]; exact (mem_img2 cplxSub_mem).mpr ⟨a, b, ha, hb, haA, hbB, rfl⟩
theorem cplxSubSet_empty_left (B : TarskiSet.{u}) : cplxSubSet ∅ B = ∅ := cplxAddSet_empty_left _
theorem cplxSubSet_empty_right (A : TarskiSet.{u}) : cplxSubSet A ∅ = ∅ := by rw [cplxSubSet, cplxNegSet_empty, cplxAddSet_empty_right]
theorem cplxSubSet_nonempty {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (hAn : A ≠ ∅) (hBn : B ≠ ∅) : cplxSubSet A B ≠ ∅ :=
  cplxAddSet_nonempty hA cplxNegSet_isComplexMembered hAn (cplxNegSet_nonempty hB hBn)
theorem cplxSubSet_isComplexMembered (A B : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxSubSet A B) :=
  cplxAddSet_isComplexMembered _ _
theorem cplxSubSet_real {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    MEMBERED.isRealMembered (cplxSubSet A B) := cplxAddSet_real hA (cplxNegSet_real hB)
theorem cplxSubSet_rat {A B : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) (hB : MEMBERED.isRationalMembered B) :
    MEMBERED.isRationalMembered (cplxSubSet A B) := cplxAddSet_rat hA (cplxNegSet_rat hB)
theorem cplxSubSet_int {A B : TarskiSet.{u}} (hA : MEMBERED.isIntegerMembered A) (hB : MEMBERED.isIntegerMembered B) :
    MEMBERED.isIntegerMembered (cplxSubSet A B) := cplxAddSet_int hA (cplxNegSet_int hB)
theorem cplxSubSet_eq_extSubSet {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    cplxSubSet A B = extSubSet A B := by
  rw [cplxSubSet, extSubSet, cplxNegSet_eq_extNegSet hB, cplxAddSet_eq_extAddSet hA (cplxNegSet_eq_extNegSet hB ▸ cplxNegSet_real hB)]
theorem th67 {A B C D : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : C ⊆ D) : cplxSubSet A C ⊆ cplxSubSet B D :=
  th47 h1 (lm2 h2)
theorem lm5 (A B : TarskiSet.{u}) : cplxNegSet (cplxAddSet A B) = cplxAddSet (cplxNegSet A) (cplxNegSet B) := by
  apply extensionality; intro z
  simp only [cplxNegSet, cplxAddSet, mem_img1 cplxNeg_mem, mem_img2 cplxAdd_mem]
  constructor
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩, rfl⟩
    exact ⟨-ᶜ x, -ᶜ y, XCMPLX_0.neg_isComplex hxD, XCMPLX_0.neg_isComplex hyD,
           ⟨x, hxD, hxA, rfl⟩, ⟨y, hyD, hyB, rfl⟩, XCMPLX_1.th139 hxD hyD⟩
  · rintro ⟨nx, ny, _, _, ⟨x, hxD, hxA, rfl⟩, ⟨y, hyD, hyB, rfl⟩, rfl⟩
    exact ⟨x +ᶜ y, XCMPLX_0.add_isComplex hxD hyD, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩,
           (XCMPLX_1.th139 hxD hyD).symm⟩
theorem th68 (A B C : TarskiSet.{u}) : cplxSubSet A (B ∪ C) = cplxSubSet A B ∪ cplxSubSet A C := by
  rw [cplxSubSet, th15, th48]; rfl
theorem th69 (A B C : TarskiSet.{u}) : cplxSubSet A (B ∩ C) ⊆ cplxSubSet A B ∩ cplxSubSet A C := by
  rw [cplxSubSet, th16]; exact th49 A (cplxNegSet B) (cplxNegSet C)
theorem th70 (A B : TarskiSet.{u}) : cplxNegSet (cplxAddSet A B) = cplxSubSet (cplxNegSet A) B := lm5 A B
theorem th71 {A B : TarskiSet.{u}} (hB : MEMBERED.isComplexMembered B) :
    cplxNegSet (cplxSubSet A B) = cplxAddSet (cplxNegSet A) B := by
  rw [cplxSubSet, lm5, cplxNegSet_involutive hB]
theorem th72 (A B C : TarskiSet.{u}) : cplxAddSet A (cplxSubSet B C) = cplxSubSet (cplxAddSet A B) C :=
  (th50 A B (cplxNegSet C)).symm
theorem th73 (A B C : TarskiSet.{u}) : cplxSubSet A (cplxAddSet B C) = cplxSubSet (cplxSubSet A B) C := by
  rw [cplxSubSet, lm5, ← th50]; rfl
theorem th74 {A B C : TarskiSet.{u}} (hC : MEMBERED.isComplexMembered C) :
    cplxSubSet A (cplxSubSet B C) = cplxAddSet (cplxSubSet A B) C := by
  rw [cplxSubSet, th71 hC, ← th50]; rfl
theorem th75 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxSubSet (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (a -ᶜ b) := by
  rw [th65]; exact img2_singleton cplxSub_mem ha hb
theorem th76 {a s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxSubSet (TARSKI.singleton a) (upair s t) = upair (a -ᶜ s) (a -ᶜ t) := by
  rw [th65]; exact img2_singleton_upair cplxSub_mem ha hs ht
theorem th77 {a b s : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hs : XCMPLX_0.isComplex s) :
    cplxSubSet (upair a b) (TARSKI.singleton s) = upair (a -ᶜ s) (b -ᶜ s) := by
  rw [th65]; exact img2_upair_singleton cplxSub_mem ha hb hs
theorem th78 {a b s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxSubSet (upair a b) (upair s t) = ENUMSET1.enumset4 (a -ᶜ s) (a -ᶜ t) (b -ᶜ s) (b -ᶜ t) := by
  rw [th65]; exact img2_upair_upair cplxSub_mem ha hb hs ht


/-! ## Def9–Def12 & Th79–Th131: Multiplication & Division of Sets -/

/-- MEMBER_1:def 9 — Pointwise multiplication F ** G of extended-real-membered sets. -/
noncomputable def extMulSet (F G : TarskiSet.{u}) : TarskiSet.{u} := img2 NUMBERS.ExtREAL XXREAL_3.extMul F G

theorem extMulSet_comm (F G : TarskiSet.{u}) : extMulSet F G = extMulSet G F :=
  img2_comm extMul_mem (fun x y _ _ => XXREAL_3.extMul_comm x y)
theorem extMulSet_empty_left (G : TarskiSet.{u}) : extMulSet ∅ G = ∅ := img2_empty_left extMul_mem
theorem extMulSet_empty_right (F : TarskiSet.{u}) : extMulSet F ∅ = ∅ := img2_empty_right extMul_mem
theorem extMulSet_isExtRealMembered (F G : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extMulSet F G) := img2_sub_carrier
theorem th79 {F G f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hfF : f ∈ F) (hgG : g ∈ G) : f *ᵉ g ∈ extMulSet F G :=
  (mem_img2 extMul_mem).mpr ⟨f, g, hf, hg, hfF, hgG, rfl⟩
theorem extMulSet_nonempty {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G)
    (hFn : F ≠ ∅) (hGn : G ≠ ∅) : extMulSet F G ≠ ∅ := img2_nonempty extMul_mem hF hG hFn hGn
theorem th80 (F G H : TarskiSet.{u}) : extMulSet (extMulSet F G) H = extMulSet F (extMulSet G H) :=
  img2_assoc extMul_mem (fun _ _ _ hx hy hz => (XXREAL_3.th66 hx hy hz).symm)
theorem th81 {F G H I : TarskiSet.{u}} (h1 : F ⊆ G) (h2 : H ⊆ I) : extMulSet F H ⊆ extMulSet G I :=
  img2_mono extMul_mem h1 h2
theorem th82 (F G H : TarskiSet.{u}) : extMulSet F (G ∪ H) = extMulSet F G ∪ extMulSet F H := img2_union_right extMul_mem
theorem th83 (F G H : TarskiSet.{u}) : extMulSet F (G ∩ H) ⊆ extMulSet F G ∩ extMulSet F H := img2_inter_right_sub extMul_mem
theorem th84 (F G : TarskiSet.{u}) : extMulSet F (extNegSet G) = extNegSet (extMulSet F G) := by
  apply extensionality; intro z
  simp only [extMulSet, extNegSet, mem_img2 extMul_mem, mem_img1 extNeg_mem]
  constructor
  · rintro ⟨x, ny, hxD, _, hxF, ⟨y, hyD, hyG, rfl⟩, rfl⟩
    exact ⟨x *ᵉ y, XXREAL_3.extMul_isExtReal, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩,
      by rw [XXREAL_3.extMul_comm x (-ᵉ y), ← XXREAL_3.th92 hyD hxD, XXREAL_3.extMul_comm y x]⟩
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩, rfl⟩
    exact ⟨x, -ᵉ y, hxD, XXREAL_3.extNeg_isExtReal, hxF, ⟨y, hyD, hyG, rfl⟩,
      by rw [XXREAL_3.extMul_comm x (-ᵉ y), ← XXREAL_3.th92 hyD hxD, XXREAL_3.extMul_comm y x]⟩
theorem th85 (F G : TarskiSet.{u}) : extInvSet (extMulSet F G) = extMulSet (extInvSet F) (extInvSet G) := by
  apply extensionality; intro z
  simp only [extInvSet, extMulSet, mem_img1 extInv_mem, mem_img2 extMul_mem]
  constructor
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩, rfl⟩
    exact ⟨XXREAL_3.extInv x, XXREAL_3.extInv y, XXREAL_3.extInv_isExtReal, XXREAL_3.extInv_isExtReal,
           ⟨x, hxD, hxF, rfl⟩, ⟨y, hyD, hyG, rfl⟩, XXREAL_3.th67 hxD hyD⟩
  · rintro ⟨ix, iy, _, _, ⟨x, hxD, hxF, rfl⟩, ⟨y, hyD, hyG, rfl⟩, rfl⟩
    exact ⟨x *ᵉ y, XXREAL_3.extMul_isExtReal, ⟨x, y, hxD, hyD, hxF, hyG, rfl⟩, (XXREAL_3.th67 hxD hyD).symm⟩
theorem th86 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extMulSet (TARSKI.singleton f) (TARSKI.singleton g) = TARSKI.singleton (f *ᵉ g) := img2_singleton extMul_mem hf hg
theorem th87 {f h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extMulSet (TARSKI.singleton f) (upair h i) = upair (f *ᵉ h) (f *ᵉ i) := img2_singleton_upair extMul_mem hf hh hi
theorem th88 {f g h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extMulSet (upair f g) (upair h i) = ENUMSET1.enumset4 (f *ᵉ h) (f *ᵉ i) (g *ᵉ h) (g *ᵉ i) :=
  img2_upair_upair extMul_mem hf hg hh hi

/-- MEMBER_1:def 10 — Pointwise multiplication A ** B of complex-membered sets. -/
noncomputable def cplxMulSet (A B : TarskiSet.{u}) : TarskiSet.{u} := img2 NUMBERS.COMPLEX XCMPLX_0.mul A B

theorem cplxMulSet_comm (A B : TarskiSet.{u}) : cplxMulSet A B = cplxMulSet B A :=
  img2_comm cplxMul_mem (fun _ _ hx hy => XCMPLX_0.mul_comm hx hy)
theorem th89 {A B a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (haA : a ∈ A) (hbB : b ∈ B) : a *ᶜ b ∈ cplxMulSet A B :=
  (mem_img2 cplxMul_mem).mpr ⟨a, b, ha, hb, haA, hbB, rfl⟩
theorem cplxMulSet_empty_left (B : TarskiSet.{u}) : cplxMulSet ∅ B = ∅ := img2_empty_left cplxMul_mem
theorem cplxMulSet_empty_right (A : TarskiSet.{u}) : cplxMulSet A ∅ = ∅ := img2_empty_right cplxMul_mem
theorem cplxMulSet_nonempty {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (hAn : A ≠ ∅) (hBn : B ≠ ∅) : cplxMulSet A B ≠ ∅ := img2_nonempty cplxMul_mem hA hB hAn hBn
theorem cplxMulSet_isComplexMembered (A B : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxMulSet A B) := img2_sub_carrier
theorem cplxMulSet_real {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    MEMBERED.isRealMembered (cplxMulSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxMul_mem).mp hz
  exact XREAL_0.mul_isReal (hA x hx) (hB y hy)
theorem cplxMulSet_rat {A B : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) (hB : MEMBERED.isRationalMembered B) :
    MEMBERED.isRationalMembered (cplxMulSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxMul_mem).mp hz
  exact RAT_1.mul_isRational (hA x hx) (hB y hy)
theorem cplxMulSet_int {A B : TarskiSet.{u}} (hA : MEMBERED.isIntegerMembered A) (hB : MEMBERED.isIntegerMembered B) :
    MEMBERED.isIntegerMembered (cplxMulSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxMul_mem).mp hz
  exact INT_1.mul_isInteger (hA x hx) (hB y hy)
theorem cplxMulSet_nat {A B : TarskiSet.{u}} (hA : MEMBERED.isNaturalMembered A) (hB : MEMBERED.isNaturalMembered B) :
    MEMBERED.isNaturalMembered (cplxMulSet A B) := fun z hz => by
  obtain ⟨x, y, _, _, hx, hy, rfl⟩ := (mem_img2 cplxMul_mem).mp hz
  exact (ORDINAL1.def12 _).mp (NAT_1.mul_isNatural ((ORDINAL1.def12 _).mpr (hA x hx)) ((ORDINAL1.def12 _).mpr (hB y hy)))
theorem cplxMulSet_eq_extMulSet {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    cplxMulSet A B = extMulSet A B := by
  apply extensionality; intro z
  simp only [cplxMulSet, extMulSet, mem_img2 cplxMul_mem, mem_img2 extMul_mem]
  exact ⟨fun ⟨x, y, _, _, hx, hy, hz⟩ =>
          ⟨x, y, XREAL_0.real_isExtReal (hA x hx), XREAL_0.real_isExtReal (hB y hy), hx, hy,
           hz.trans (XXREAL_3.extMul_real (hA x hx) (hB y hy)).symm⟩,
         fun ⟨x, y, _, _, hx, hy, hz⟩ =>
          ⟨x, y, XREAL_0.real_isComplex (hA x hx), XREAL_0.real_isComplex (hB y hy), hx, hy,
           hz.trans (XXREAL_3.extMul_real (hA x hx) (hB y hy))⟩⟩
theorem th90 (A B C : TarskiSet.{u}) : cplxMulSet (cplxMulSet A B) C = cplxMulSet A (cplxMulSet B C) :=
  img2_assoc cplxMul_mem (fun _ _ _ hx hy hz => (XCMPLX_1.th4 hx hy hz).symm)
theorem th91 {A B C D : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : C ⊆ D) : cplxMulSet A C ⊆ cplxMulSet B D :=
  img2_mono cplxMul_mem h1 h2
theorem th92 (A B C : TarskiSet.{u}) : cplxMulSet A (B ∪ C) = cplxMulSet A B ∪ cplxMulSet A C := img2_union_right cplxMul_mem
theorem th93 (A B C : TarskiSet.{u}) : cplxMulSet A (B ∩ C) ⊆ cplxMulSet A B ∩ cplxMulSet A C := img2_inter_right_sub cplxMul_mem
theorem th94 (A B : TarskiSet.{u}) : cplxMulSet A (cplxNegSet B) = cplxNegSet (cplxMulSet A B) := by
  apply extensionality; intro z
  simp only [cplxMulSet, cplxNegSet, mem_img2 cplxMul_mem, mem_img1 cplxNeg_mem]
  constructor
  · rintro ⟨x, ny, hxD, _, hxA, ⟨y, hyD, hyB, rfl⟩, rfl⟩
    exact ⟨x *ᶜ y, XCMPLX_0.mul_isComplex hxD hyD, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩,
      by rw [XCMPLX_0.mul_comm hxD (XCMPLX_0.neg_isComplex hyD), XCMPLX_1.th174 hyD hxD, XCMPLX_0.mul_comm hyD hxD]⟩
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩, rfl⟩
    exact ⟨x, -ᶜ y, hxD, XCMPLX_0.neg_isComplex hyD, hxA, ⟨y, hyD, hyB, rfl⟩,
      by rw [XCMPLX_0.mul_comm hxD (XCMPLX_0.neg_isComplex hyD), XCMPLX_1.th174 hyD hxD, XCMPLX_0.mul_comm hyD hxD]⟩
theorem th95 (A B C : TarskiSet.{u}) : cplxMulSet A (cplxAddSet B C) ⊆ cplxAddSet (cplxMulSet A B) (cplxMulSet A C) := by
  intro z hz
  obtain ⟨a, bc, haD, _, haA, hbc, rfl⟩ := (mem_img2 cplxMul_mem).mp hz
  obtain ⟨b, c, hbD, hcD, hbB, hcC, rfl⟩ := (mem_img2 cplxAdd_mem).mp hbc
  rw [XCMPLX_1.th8 haD hbD hcD]
  exact (mem_img2 cplxAdd_mem).mpr ⟨a *ᶜ b, a *ᶜ c, XCMPLX_0.mul_isComplex haD hbD, XCMPLX_0.mul_isComplex haD hcD,
    (mem_img2 cplxMul_mem).mpr ⟨a, b, haD, hbD, haA, hbB, rfl⟩,
    (mem_img2 cplxMul_mem).mpr ⟨a, c, haD, hcD, haA, hcC, rfl⟩, rfl⟩
theorem th96 (A B C : TarskiSet.{u}) : cplxMulSet A (cplxSubSet B C) ⊆ cplxSubSet (cplxMulSet A B) (cplxMulSet A C) := by
  rw [cplxSubSet, cplxSubSet, ← th94]; exact th95 A B (cplxNegSet C)
theorem th97 (A B : TarskiSet.{u}) : cplxInvSet (cplxMulSet A B) = cplxMulSet (cplxInvSet A) (cplxInvSet B) := by
  apply extensionality; intro z
  simp only [cplxInvSet, cplxMulSet, mem_img1 cplxInv_mem, mem_img2 cplxMul_mem]
  constructor
  · rintro ⟨w, _, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩, rfl⟩
    exact ⟨XCMPLX_0.inv x, XCMPLX_0.inv y, XCMPLX_0.inv_isComplex hxD, XCMPLX_0.inv_isComplex hyD,
           ⟨x, hxD, hxA, rfl⟩, ⟨y, hyD, hyB, rfl⟩, (XCMPLX_1.th204 hxD hyD).symm⟩
  · rintro ⟨ix, iy, _, _, ⟨x, hxD, hxA, rfl⟩, ⟨y, hyD, hyB, rfl⟩, rfl⟩
    exact ⟨x *ᶜ y, XCMPLX_0.mul_isComplex hxD hyD, ⟨x, y, hxD, hyD, hxA, hyB, rfl⟩, XCMPLX_1.th204 hxD hyD⟩
theorem th98 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxMulSet (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (a *ᶜ b) := img2_singleton cplxMul_mem ha hb
theorem th99 {a s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxMulSet (TARSKI.singleton a) (upair s t) = upair (a *ᶜ s) (a *ᶜ t) := img2_singleton_upair cplxMul_mem ha hs ht
theorem th100 {a b s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxMulSet (upair a b) (upair s t) = ENUMSET1.enumset4 (a *ᶜ s) (a *ᶜ t) (b *ᶜ s) (b *ᶜ t) :=
  img2_upair_upair cplxMul_mem ha hb hs ht

/-- MEMBER_1:def 11 — Pointwise division F /// G = F ** (G""). -/
noncomputable def extDivSet (F G : TarskiSet.{u}) : TarskiSet.{u} := extMulSet F (extInvSet G)

theorem th101 (F G : TarskiSet.{u}) : extDivSet F G = img2 NUMBERS.ExtREAL XXREAL_3.extDiv F G := by
  apply extensionality; intro z
  simp only [extDivSet, extMulSet, extInvSet, mem_img2 extMul_mem, mem_img2 extDiv_mem, mem_img1 extInv_mem]
  constructor
  · rintro ⟨w1, iw2, hw1D, _, hw1F, ⟨w2, hw2D, hw2G, rfl⟩, rfl⟩
    exact ⟨w1, w2, hw1D, hw2D, hw1F, hw2G, rfl⟩
  · rintro ⟨w1, w2, hw1D, hw2D, hw1F, hw2G, rfl⟩
    exact ⟨w1, XXREAL_3.extInv w2, hw1D, XXREAL_3.extInv_isExtReal, hw1F, ⟨w2, hw2D, hw2G, rfl⟩, rfl⟩
theorem th102 {F G f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hfF : f ∈ F) (hgG : g ∈ G) : f /ᵉ g ∈ extDivSet F G := by
  rw [th101]; exact (mem_img2 extDiv_mem).mpr ⟨f, g, hf, hg, hfF, hgG, rfl⟩
theorem extDivSet_empty_left (G : TarskiSet.{u}) : extDivSet ∅ G = ∅ := extMulSet_empty_left _
theorem extDivSet_empty_right (F : TarskiSet.{u}) : extDivSet F ∅ = ∅ := by rw [extDivSet, extInvSet_empty, extMulSet_empty_right]
theorem extDivSet_nonempty {F G : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hG : MEMBERED.isExtRealMembered G)
    (hFn : F ≠ ∅) (hGn : G ≠ ∅) : extDivSet F G ≠ ∅ :=
  extMulSet_nonempty hF extInvSet_isExtRealMembered hFn (extInvSet_nonempty hG hGn)
theorem extDivSet_isExtRealMembered (F G : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extDivSet F G) :=
  extMulSet_isExtRealMembered _ _
theorem th103 {F G H I : TarskiSet.{u}} (h1 : F ⊆ G) (h2 : H ⊆ I) : extDivSet F H ⊆ extDivSet G I :=
  th81 h1 (th22 h2)
theorem th104 (F G H : TarskiSet.{u}) : extDivSet (F ∪ G) H = extDivSet F H ∪ extDivSet G H := by
  rw [extDivSet, extMulSet_comm, th82, extMulSet_comm _ F, extMulSet_comm _ G]; rfl
theorem th105 (F G H : TarskiSet.{u}) : extDivSet (F ∩ G) H ⊆ extDivSet F H ∩ extDivSet G H := by
  rw [extDivSet, extMulSet_comm, extDivSet, extDivSet, extMulSet_comm F, extMulSet_comm G]
  exact th83 (extInvSet H) F G
theorem th106 (F G H : TarskiSet.{u}) : extDivSet F (G ∪ H) = extDivSet F G ∪ extDivSet F H := by
  rw [extDivSet, th23, th82]; rfl
theorem th107 (F G H : TarskiSet.{u}) : extDivSet F (G ∩ H) ⊆ extDivSet F G ∩ extDivSet F H := by
  have h1 := th81 (F := F) (G := F) (H := extInvSet (G ∩ H)) (I := extInvSet G ∩ extInvSet H)
    (fun _ h => h) (th24 G H)
  exact fun z hz => th83 F (extInvSet G) (extInvSet H) z (h1 z hz)
theorem th108 (F G H : TarskiSet.{u}) : extDivSet (extMulSet F G) H = extMulSet F (extDivSet G H) :=
  th80 F G (extInvSet H)
theorem th109 (F G H : TarskiSet.{u}) : extMulSet (extDivSet F G) H = extDivSet (extMulSet F H) G := by
  rw [extDivSet, extDivSet, th80, extMulSet_comm (extInvSet G) H, ← th80]
theorem th110 (F G H : TarskiSet.{u}) : extDivSet (extDivSet F G) H = extDivSet F (extMulSet G H) := by
  rw [extDivSet, extDivSet, extDivSet, th80, th85]
theorem th111 {f g : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extDivSet (TARSKI.singleton f) (TARSKI.singleton g) = TARSKI.singleton (f /ᵉ g) := by
  rw [th101]; exact img2_singleton extDiv_mem hf hg
theorem th112 {f h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extDivSet (TARSKI.singleton f) (upair h i) = upair (f /ᵉ h) (f /ᵉ i) := by
  rw [th101]; exact img2_singleton_upair extDiv_mem hf hh hi
theorem th113 {f g h : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hh : XXREAL_0.isExtReal h) :
    extDivSet (upair f g) (TARSKI.singleton h) = upair (f /ᵉ h) (g /ᵉ h) := by
  rw [th101]; exact img2_upair_singleton extDiv_mem hf hg hh
theorem th114 {f g h i : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hh : XXREAL_0.isExtReal h) (hi : XXREAL_0.isExtReal i) :
    extDivSet (upair f g) (upair h i) = ENUMSET1.enumset4 (f /ᵉ h) (f /ᵉ i) (g /ᵉ h) (g /ᵉ i) := by
  rw [th101]; exact img2_upair_upair extDiv_mem hf hg hh hi

/-- MEMBER_1:def 12 — Pointwise division A /// B = A ** (B""). -/
noncomputable def cplxDivSet (A B : TarskiSet.{u}) : TarskiSet.{u} := cplxMulSet A (cplxInvSet B)

theorem th115 (A B : TarskiSet.{u}) : cplxDivSet A B = img2 NUMBERS.COMPLEX XCMPLX_0.div A B := by
  apply extensionality; intro z
  simp only [cplxDivSet, cplxMulSet, cplxInvSet, mem_img2 cplxMul_mem, mem_img2 cplxDiv_mem, mem_img1 cplxInv_mem]
  constructor
  · rintro ⟨c1, ic2, hc1D, _, hc1A, ⟨c2, hc2D, hc2B, rfl⟩, rfl⟩
    exact ⟨c1, c2, hc1D, hc2D, hc1A, hc2B, rfl⟩
  · rintro ⟨c1, c2, hc1D, hc2D, hc1A, hc2B, rfl⟩
    exact ⟨c1, XCMPLX_0.inv c2, hc1D, XCMPLX_0.inv_isComplex hc2D, hc1A, ⟨c2, hc2D, hc2B, rfl⟩, rfl⟩
theorem th116 {A B a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (haA : a ∈ A) (hbB : b ∈ B) : a /ᶜ b ∈ cplxDivSet A B := by
  rw [th115]; exact (mem_img2 cplxDiv_mem).mpr ⟨a, b, ha, hb, haA, hbB, rfl⟩
theorem cplxDivSet_empty_left (B : TarskiSet.{u}) : cplxDivSet ∅ B = ∅ := cplxMulSet_empty_left _
theorem cplxDivSet_empty_right (A : TarskiSet.{u}) : cplxDivSet A ∅ = ∅ := by rw [cplxDivSet, cplxInvSet_empty, cplxMulSet_empty_right]
theorem cplxDivSet_nonempty {A B : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B)
    (hAn : A ≠ ∅) (hBn : B ≠ ∅) : cplxDivSet A B ≠ ∅ :=
  cplxMulSet_nonempty hA cplxInvSet_isComplexMembered hAn (cplxInvSet_nonempty hB hBn)
theorem cplxDivSet_isComplexMembered (A B : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxDivSet A B) :=
  cplxMulSet_isComplexMembered _ _
theorem cplxDivSet_real {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    MEMBERED.isRealMembered (cplxDivSet A B) := cplxMulSet_real hA (cplxInvSet_real hB)
theorem cplxDivSet_rat {A B : TarskiSet.{u}} (hA : MEMBERED.isRationalMembered A) (hB : MEMBERED.isRationalMembered B) :
    MEMBERED.isRationalMembered (cplxDivSet A B) := cplxMulSet_rat hA (cplxInvSet_rat hB)
theorem cplxDivSet_eq_extDivSet {A B : TarskiSet.{u}} (hA : MEMBERED.isRealMembered A) (hB : MEMBERED.isRealMembered B) :
    cplxDivSet A B = extDivSet A B := by
  rw [cplxDivSet, extDivSet, cplxInvSet_eq_extInvSet hB,
      cplxMulSet_eq_extMulSet hA (cplxInvSet_eq_extInvSet hB ▸ cplxInvSet_real hB)]
theorem th117 {A B C D : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : C ⊆ D) : cplxDivSet A C ⊆ cplxDivSet B D :=
  th91 h1 (lm3 h2)
theorem th118 (A B C : TarskiSet.{u}) : cplxDivSet A (B ∪ C) = cplxDivSet A B ∪ cplxDivSet A C := by
  rw [cplxDivSet, th32, th92]; rfl
theorem th119 (A B C : TarskiSet.{u}) : cplxDivSet A (B ∩ C) ⊆ cplxDivSet A B ∩ cplxDivSet A C := by
  rw [cplxDivSet, th33]; exact th93 A (cplxInvSet B) (cplxInvSet C)
theorem th120 (A B : TarskiSet.{u}) : cplxDivSet A (cplxNegSet B) = cplxNegSet (cplxDivSet A B) := by
  rw [cplxDivSet, ← th36, th94]; rfl
theorem th121 (A B : TarskiSet.{u}) : cplxDivSet (cplxNegSet A) B = cplxNegSet (cplxDivSet A B) := by
  rw [cplxDivSet, cplxMulSet_comm, th94, cplxMulSet_comm]; rfl
theorem th122 (A B C : TarskiSet.{u}) : cplxDivSet (cplxAddSet A B) C ⊆ cplxAddSet (cplxDivSet A C) (cplxDivSet B C) := by
  rw [cplxDivSet, cplxMulSet_comm, cplxDivSet, cplxDivSet, cplxMulSet_comm A, cplxMulSet_comm B]
  exact th95 (cplxInvSet C) A B
theorem th123 (A B C : TarskiSet.{u}) : cplxDivSet (cplxSubSet A B) C ⊆ cplxSubSet (cplxDivSet A C) (cplxDivSet B C) := by
  rw [cplxSubSet, cplxSubSet, ← th121]; exact th122 A (cplxNegSet B) C
theorem th124 (A B C : TarskiSet.{u}) : cplxDivSet (cplxMulSet A B) C = cplxMulSet A (cplxDivSet B C) :=
  th90 A B (cplxInvSet C)
theorem th125 (A B C : TarskiSet.{u}) : cplxMulSet (cplxDivSet A B) C = cplxDivSet (cplxMulSet A C) B := by
  rw [cplxDivSet, cplxDivSet, th90, cplxMulSet_comm (cplxInvSet B) C, ← th90]
theorem th126 (A B C : TarskiSet.{u}) : cplxDivSet (cplxDivSet A B) C = cplxDivSet A (cplxMulSet B C) := by
  rw [cplxDivSet, cplxDivSet, cplxDivSet, th90, th97]
theorem th127 {A B C : TarskiSet.{u}} (hC : MEMBERED.isComplexMembered C) :
    cplxDivSet A (cplxDivSet B C) = cplxDivSet (cplxMulSet A C) B := by
  rw [cplxDivSet, cplxDivSet, th97, cplxInvSet_involutive hC, ← th90, cplxMulSet_comm A (cplxInvSet B), th90,
      cplxMulSet_comm (cplxInvSet B) (cplxMulSet A C)]; rfl
theorem th128 {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxDivSet (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (a /ᶜ b) := by
  rw [th115]; exact img2_singleton cplxDiv_mem ha hb
theorem th129 {a s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxDivSet (TARSKI.singleton a) (upair s t) = upair (a /ᶜ s) (a /ᶜ t) := by
  rw [th115]; exact img2_singleton_upair cplxDiv_mem ha hs ht
theorem th130 {a b s : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hs : XCMPLX_0.isComplex s) :
    cplxDivSet (upair a b) (TARSKI.singleton s) = upair (a /ᶜ s) (b /ᶜ s) := by
  rw [th115]; exact img2_upair_singleton cplxDiv_mem ha hb hs
theorem th131 {a b s t : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hs : XCMPLX_0.isComplex s) (ht : XCMPLX_0.isComplex t) :
    cplxDivSet (upair a b) (upair s t) = ENUMSET1.enumset4 (a /ᶜ s) (a /ᶜ t) (b /ᶜ s) (b /ᶜ t) := by
  rw [th115]; exact img2_upair_upair cplxDiv_mem ha hb hs ht

/-! ## Def13–Def24 & Th132–Th235: Scalar-Set Operations -/

/-- MEMBER_1:def 13 — Scalar-set addition f ++ F = {f} ++ F. -/
noncomputable def extScalarAdd (f F : TarskiSet.{u}) : TarskiSet.{u} := extAddSet (TARSKI.singleton f) F

theorem th132 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    f +ᵉ g ∈ extScalarAdd f G := th39 hf hg ((TARSKI.def1 _ _).mpr rfl) hgG
theorem th133 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarAdd f F = img1 NUMBERS.ExtREAL (fun w => f +ᵉ w) F :=
  img2_singleton_left_eq_img1 extAdd_mem hf
theorem th134 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extScalarAdd f F) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = f +ᵉ w ∧ w ∈ F := by
  rw [th133 hf, mem_img1 (fun _ _ => XXREAL_3.extAdd_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he
  exact ⟨w, hwD, rfl, hwF⟩
theorem extScalarAdd_empty (f : TarskiSet.{u}) : extScalarAdd f ∅ = ∅ := extAddSet_empty_right _
theorem extScalarAdd_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extScalarAdd f F ≠ ∅ := by
  rw [th133 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extAdd_isExtReal) hF hne
theorem extScalarAdd_isExtRealMembered (f F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extScalarAdd f F) :=
  extAddSet_isExtRealMembered _ _
theorem th135 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hF : MEMBERED.isExtRealMembered F)
    (h : extScalarAdd r F ⊆ extScalarAdd r G) : F ⊆ G := fun w hwF => by
  have hmem := h (r +ᵉ w) (th132 (XREAL_0.real_isExtReal hr) (hF w hwF) hwF)
  obtain ⟨w', hw'D, heq, hw'G⟩ := th134 (XREAL_0.real_isExtReal hr) hmem
  exact XXREAL_3.th11 hr (hF w hwF) hw'D heq ▸ hw'G
theorem th136 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hF : MEMBERED.isExtRealMembered F)
    (hG : MEMBERED.isExtRealMembered G) (h : extScalarAdd r F = extScalarAdd r G) : F = G :=
  XBOOLE_0.def10.mpr ⟨th135 hr hF (fun _ hz => h ▸ hz), th135 hr hG (fun _ hz => h.symm ▸ hz)⟩
theorem th137 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarAdd r (F ∩ G) = extScalarAdd r F ∩ extScalarAdd r G := by
  rw [th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr)]
  exact img1_inter_inj (fun _ _ => XXREAL_3.extAdd_isExtReal) (fun _ _ hx hy h => XXREAL_3.th11 hr hx hy h)
theorem th138 {f F G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarAdd f F \ extScalarAdd f G ⊆ extScalarAdd f (F \ G) := by
  rw [th133 hf, th133 hf, th133 hf]; exact img1_diff_sub (fun _ _ => XXREAL_3.extAdd_isExtReal)
theorem th139 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarAdd r (F \ G) = extScalarAdd r F \ extScalarAdd r G := by
  rw [th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr)]
  exact img1_diff_inj (fun _ _ => XXREAL_3.extAdd_isExtReal) (fun _ _ hx hy h => XXREAL_3.th11 hr hx hy h)
theorem th140 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarAdd r (F ∆ G) = extScalarAdd r F ∆ extScalarAdd r G := by
  rw [th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr), th133 (XREAL_0.real_isExtReal hr)]
  exact img1_symmdiff_inj (fun _ _ => XXREAL_3.extAdd_isExtReal) (fun _ _ hx hy h => XXREAL_3.th11 hr hx hy h)

/-- MEMBER_1:def 14 — Scalar-set addition a ++ A = {a} ++ A. -/
noncomputable def cplxScalarAdd (a A : TarskiSet.{u}) : TarskiSet.{u} := cplxAddSet (TARSKI.singleton a) A

private theorem cplx_add_left_inj {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → a +ᶜ x = a +ᶜ y → x = y := by
  intro x y hx hy h
  rw [XCMPLX_0.add_comm ha hx, XCMPLX_0.add_comm ha hy] at h
  exact XCMPLX_1.th2 hx hy ha h

theorem th141 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    a +ᶜ b ∈ cplxScalarAdd a A := th46 ha hb ((TARSKI.def1 _ _).mpr rfl) hbA
theorem th142 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarAdd a A = img1 NUMBERS.COMPLEX (fun c => a +ᶜ c) A :=
  img2_singleton_left_eq_img1 cplxAdd_mem ha
theorem th143 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxScalarAdd a A) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = a +ᶜ c ∧ c ∈ A := by
  rw [th142 ha, mem_img1 (fun _ hc => XCMPLX_0.add_isComplex ha hc)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he
  exact ⟨c, hcD, rfl, hcA⟩
theorem cplxScalarAdd_empty (a : TarskiSet.{u}) : cplxScalarAdd a ∅ = ∅ := cplxAddSet_empty_right _
theorem cplxScalarAdd_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxScalarAdd a A ≠ ∅ := by
  rw [th142 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.add_isComplex ha hc) hA hne
theorem cplxScalarAdd_isComplexMembered (a A : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxScalarAdd a A) :=
  cplxAddSet_isComplexMembered _ _
theorem cplxScalarAdd_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxScalarAdd a A) :=
  cplxAddSet_real (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarAdd_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxScalarAdd a A) :=
  cplxAddSet_rat (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarAdd_int {a A : TarskiSet.{u}} (ha : INT_1.isInteger a) (hA : MEMBERED.isIntegerMembered A) :
    MEMBERED.isIntegerMembered (cplxScalarAdd a A) :=
  cplxAddSet_int (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarAdd_nat {a A : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hA : MEMBERED.isNaturalMembered A) :
    MEMBERED.isNaturalMembered (cplxScalarAdd a A) :=
  cplxAddSet_nat (fun _ h => (TARSKI.def1 _ _).mp h ▸ (ORDINAL1.def12 _).mp ha) hA
theorem cplxScalarAdd_eq_extScalarAdd {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxScalarAdd a A = extScalarAdd a A :=
  cplxAddSet_eq_extAddSet (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem th144 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) :
    A ⊆ B ↔ cplxScalarAdd a A ⊆ cplxScalarAdd a B := by
  constructor
  · exact th47 (fun _ h => h)
  · intro h x hxA
    have hmem := h (a +ᶜ x) (th141 ha (hA x hxA) hxA)
    obtain ⟨y, hyD, heq, hyB⟩ := th143 ha hmem
    exact cplx_add_left_inj ha x y (hA x hxA) hyD heq ▸ hyB
theorem th145 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (h : cplxScalarAdd a A = cplxScalarAdd a B) : A = B :=
  XBOOLE_0.def10.mpr ⟨(th144 ha hA).mpr (fun _ hz => h ▸ hz), (th144 ha hB).mpr (fun _ hz => h.symm ▸ hz)⟩
theorem th146 {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) : cplxScalarAdd ∅ A = A := by
  have h0C : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1)
  apply extensionality; intro z
  rw [th142 h0C, mem_img1 (fun _ hc => XCMPLX_0.add_isComplex h0C hc)]
  constructor
  · rintro ⟨c, hcD, hcA, rfl⟩
    have hz : ∅ +ᶜ c = c := by
      have h1 := XCMPLX_1.th27 hcD hcD
      have h2 := XCMPLX_1.th14 hcD
      rw [h2] at h1; exact h1.symm
    rwa [hz]
  · intro hzA
    have hzD := hA z hzA
    refine ⟨z, hzD, hzA, ?_⟩
    have h1 := XCMPLX_1.th27 hzD hzD
    rw [XCMPLX_1.th14 hzD] at h1; exact h1
theorem th147 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarAdd (a +ᶜ b) A = cplxScalarAdd a (cplxScalarAdd b A) := by
  rw [cplxScalarAdd, cplxScalarAdd, cplxScalarAdd, ← th51 ha hb, th50]
theorem th148 (a A B : TarskiSet.{u}) : cplxScalarAdd a (cplxAddSet A B) = cplxAddSet (cplxScalarAdd a A) B :=
  (th50 (TARSKI.singleton a) A B).symm
theorem th149 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarAdd a (A ∩ B) = cplxScalarAdd a A ∩ cplxScalarAdd a B := by
  rw [th142 ha, th142 ha, th142 ha]
  exact img1_inter_inj (fun _ hc => XCMPLX_0.add_isComplex ha hc) (cplx_add_left_inj ha)
theorem th150 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarAdd a (A \ B) = cplxScalarAdd a A \ cplxScalarAdd a B := by
  rw [th142 ha, th142 ha, th142 ha]
  exact img1_diff_inj (fun _ hc => XCMPLX_0.add_isComplex ha hc) (cplx_add_left_inj ha)
theorem th151 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarAdd a (A ∆ B) = cplxScalarAdd a A ∆ cplxScalarAdd a B := by
  rw [th142 ha, th142 ha, th142 ha]
  exact img1_symmdiff_inj (fun _ hc => XCMPLX_0.add_isComplex ha hc) (cplx_add_left_inj ha)

/-- MEMBER_1:def 15 — Scalar-set subtraction f -- F = {f} -- F. -/
noncomputable def extScalarSub (f F : TarskiSet.{u}) : TarskiSet.{u} := extSubSet (TARSKI.singleton f) F

theorem th152 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    f -ᵉ g ∈ extScalarSub f G := th55 hf hg ((TARSKI.def1 _ _).mpr rfl) hgG
theorem th153 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarSub f F = img1 NUMBERS.ExtREAL (fun w => f -ᵉ w) F := by
  rw [extScalarSub, th54]; exact img2_singleton_left_eq_img1 extSub_mem hf
theorem th154 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extScalarSub f F) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = f -ᵉ w ∧ w ∈ F := by
  rw [th153 hf, mem_img1 (fun _ _ => XXREAL_3.extSub_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he; exact ⟨w, hwD, rfl, hwF⟩
theorem extScalarSub_empty (f : TarskiSet.{u}) : extScalarSub f ∅ = ∅ := extSubSet_empty_right _
theorem extScalarSub_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extScalarSub f F ≠ ∅ := by rw [th153 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extSub_isExtReal) hF hne
theorem extScalarSub_isExtRealMembered (f F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extScalarSub f F) :=
  extSubSet_isExtRealMembered _ _
theorem th155 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hF : MEMBERED.isExtRealMembered F)
    (hG : MEMBERED.isExtRealMembered G) (h : extScalarSub r F ⊆ extScalarSub r G) : F ⊆ G :=
  (th3 hF hG).mpr (th135 hr extNegSet_isExtRealMembered h)
theorem th156 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hF : MEMBERED.isExtRealMembered F)
    (hG : MEMBERED.isExtRealMembered G) (h : extScalarSub r F = extScalarSub r G) : F = G :=
  XBOOLE_0.def10.mpr ⟨th155 hr hF hG (fun _ hz => h ▸ hz), th155 hr hG hF (fun _ hz => h.symm ▸ hz)⟩
theorem th157 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarSub r (F ∩ G) = extScalarSub r F ∩ extScalarSub r G := by
  rw [extScalarSub, extSubSet, th6]; exact th137 hr
theorem th158 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarSub r (F \ G) = extScalarSub r F \ extScalarSub r G := by
  rw [extScalarSub, extSubSet, th7]; exact th139 hr
theorem th159 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extScalarSub r (F ∆ G) = extScalarSub r F ∆ extScalarSub r G := by
  rw [extScalarSub, extSubSet, th8]; exact th140 hr

/-- MEMBER_1:def 16 — Scalar-set subtraction a -- A = {a} -- A. -/
noncomputable def cplxScalarSub (a A : TarskiSet.{u}) : TarskiSet.{u} := cplxSubSet (TARSKI.singleton a) A

theorem th160 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    a -ᶜ b ∈ cplxScalarSub a A := th66 ha hb ((TARSKI.def1 _ _).mpr rfl) hbA
theorem th161 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarSub a A = img1 NUMBERS.COMPLEX (fun c => a -ᶜ c) A := by
  rw [cplxScalarSub, th65]; exact img2_singleton_left_eq_img1 cplxSub_mem ha
theorem th162 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxScalarSub a A) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = a -ᶜ c ∧ c ∈ A := by
  rw [th161 ha, mem_img1 (fun _ hc => XCMPLX_0.sub_isComplex ha hc)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he; exact ⟨c, hcD, rfl, hcA⟩
theorem cplxScalarSub_empty (a : TarskiSet.{u}) : cplxScalarSub a ∅ = ∅ := cplxSubSet_empty_right _
theorem cplxScalarSub_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxScalarSub a A ≠ ∅ := by rw [th161 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.sub_isComplex ha hc) hA hne
theorem cplxScalarSub_isComplexMembered (a A : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxScalarSub a A) :=
  cplxSubSet_isComplexMembered _ _
theorem cplxScalarSub_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxScalarSub a A) := cplxSubSet_real (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarSub_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxScalarSub a A) := cplxSubSet_rat (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarSub_int {a A : TarskiSet.{u}} (ha : INT_1.isInteger a) (hA : MEMBERED.isIntegerMembered A) :
    MEMBERED.isIntegerMembered (cplxScalarSub a A) := cplxSubSet_int (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarSub_eq_extScalarSub {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxScalarSub a A = extScalarSub a A := cplxSubSet_eq_extSubSet (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem th163 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hB : MEMBERED.isComplexMembered B) :
    A ⊆ B ↔ cplxScalarSub a A ⊆ cplxScalarSub a B :=
  (th13 hA hB).trans (th144 ha cplxNegSet_isComplexMembered)
theorem th164 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (h : cplxScalarSub a A = cplxScalarSub a B) : A = B :=
  XBOOLE_0.def10.mpr ⟨(th163 ha hA hB).mpr (fun _ hz => h ▸ hz), (th163 ha hB hA).mpr (fun _ hz => h.symm ▸ hz)⟩
theorem th165 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarSub a (A ∩ B) = cplxScalarSub a A ∩ cplxScalarSub a B := by
  rw [cplxScalarSub, cplxSubSet, th16]; exact th149 ha
theorem th166 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarSub a (A \ B) = cplxScalarSub a A \ cplxScalarSub a B := by
  rw [cplxScalarSub, cplxSubSet, th17]; exact th150 ha
theorem th167 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarSub a (A ∆ B) = cplxScalarSub a A ∆ cplxScalarSub a B := by
  rw [cplxScalarSub, cplxSubSet, th18]; exact th151 ha

/-- MEMBER_1:def 17 — Set-scalar subtraction F -- f = F -- {f}. -/
noncomputable def extSetSubScalar (F f : TarskiSet.{u}) : TarskiSet.{u} := extSubSet F (TARSKI.singleton f)

theorem th168 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    g -ᵉ f ∈ extSetSubScalar G f := th55 hg hf hgG ((TARSKI.def1 _ _).mpr rfl)
theorem th169 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extSetSubScalar F f = img1 NUMBERS.ExtREAL (fun w => w -ᵉ f) F := by
  rw [extSetSubScalar, th54]; exact img2_singleton_right_eq_img1 extSub_mem hf
theorem th170 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extSetSubScalar F f) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = w -ᵉ f ∧ w ∈ F := by
  rw [th169 hf, mem_img1 (fun _ _ => XXREAL_3.extSub_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he; exact ⟨w, hwD, rfl, hwF⟩
theorem extSetSubScalar_empty (f : TarskiSet.{u}) : extSetSubScalar ∅ f = ∅ := extSubSet_empty_left _
theorem extSetSubScalar_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extSetSubScalar F f ≠ ∅ := by rw [th169 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extSub_isExtReal) hF hne
theorem extSetSubScalar_isExtRealMembered (F f : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extSetSubScalar F f) :=
  extSubSet_isExtRealMembered _ _
theorem th171 {F f : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hf : XXREAL_0.isExtReal f) :
    extSetSubScalar F f = extNegSet (extScalarSub f F) := by
  rw [extSetSubScalar, extSubSet, extScalarSub, th60 hF, th9 hf, extAddSet_comm]
theorem th172 {F f : TarskiSet.{u}} (hF : MEMBERED.isExtRealMembered F) (hf : XXREAL_0.isExtReal f) :
    extScalarSub f F = extNegSet (extSetSubScalar F f) := by
  rw [th171 hF hf, extNegSet_involutive (extScalarSub_isExtRealMembered f F)]
theorem th173 {F G r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extSetSubScalar (F ∩ G) r = extSetSubScalar F r ∩ extSetSubScalar G r := by
  rw [extSetSubScalar, extSubSet, th9 (XREAL_0.real_isExtReal hr), extAddSet_comm]
  have := th137 (F := F) (G := G) (XXREAL_3.neg_real_isReal hr)
  simpa only [extScalarAdd, extSetSubScalar, extSubSet, th9 (XREAL_0.real_isExtReal hr), extAddSet_comm] using this
theorem th174 {F G r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extSetSubScalar (F \ G) r = extSetSubScalar F r \ extSetSubScalar G r := by
  have := th139 (F := F) (G := G) (XXREAL_3.neg_real_isReal hr)
  simpa only [extScalarAdd, extSetSubScalar, extSubSet, th9 (XREAL_0.real_isExtReal hr), extAddSet_comm] using this
theorem th175 {F G r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    extSetSubScalar (F ∆ G) r = extSetSubScalar F r ∆ extSetSubScalar G r := by
  have := th140 (F := F) (G := G) (XXREAL_3.neg_real_isReal hr)
  simpa only [extScalarAdd, extSetSubScalar, extSubSet, th9 (XREAL_0.real_isExtReal hr), extAddSet_comm] using this

/-- MEMBER_1:def 18 — Set-scalar subtraction A -- a = A -- {a}. -/
noncomputable def cplxSetSubScalar (A a : TarskiSet.{u}) : TarskiSet.{u} := cplxSubSet A (TARSKI.singleton a)

theorem th176 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    b -ᶜ a ∈ cplxSetSubScalar A a := th66 hb ha hbA ((TARSKI.def1 _ _).mpr rfl)
theorem th177 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetSubScalar A a = img1 NUMBERS.COMPLEX (fun c => c -ᶜ a) A := by
  rw [cplxSetSubScalar, th65]; exact img2_singleton_right_eq_img1 cplxSub_mem ha
theorem th178 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxSetSubScalar A a) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = c -ᶜ a ∧ c ∈ A := by
  rw [th177 ha, mem_img1 (fun _ hc => XCMPLX_0.sub_isComplex hc ha)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he; exact ⟨c, hcD, rfl, hcA⟩
theorem cplxSetSubScalar_empty (a : TarskiSet.{u}) : cplxSetSubScalar ∅ a = ∅ := cplxSubSet_empty_left _
theorem cplxSetSubScalar_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxSetSubScalar A a ≠ ∅ := by rw [th177 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.sub_isComplex hc ha) hA hne
theorem cplxSetSubScalar_isComplexMembered (A a : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxSetSubScalar A a) :=
  cplxSubSet_isComplexMembered _ _
theorem cplxSetSubScalar_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxSetSubScalar A a) := cplxSubSet_real hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem cplxSetSubScalar_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxSetSubScalar A a) := cplxSubSet_rat hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem cplxSetSubScalar_int {a A : TarskiSet.{u}} (ha : INT_1.isInteger a) (hA : MEMBERED.isIntegerMembered A) :
    MEMBERED.isIntegerMembered (cplxSetSubScalar A a) := cplxSubSet_int hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem cplxSetSubScalar_eq_extSetSubScalar {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxSetSubScalar A a = extSetSubScalar A a := cplxSubSet_eq_extSubSet hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem th179 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) :
    A ⊆ B ↔ cplxSetSubScalar A a ⊆ cplxSetSubScalar B a := by
  have h1 : cplxSetSubScalar A a = cplxScalarAdd (-ᶜ a) A := by
    rw [cplxSetSubScalar, cplxSubSet, th19 ha, cplxAddSet_comm]; rfl
  have h2 : cplxSetSubScalar B a = cplxScalarAdd (-ᶜ a) B := by
    rw [cplxSetSubScalar, cplxSubSet, th19 ha, cplxAddSet_comm]; rfl
  rw [h1, h2]; exact th144 (XCMPLX_0.neg_isComplex ha) hA
theorem th180 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (h : cplxSetSubScalar A a = cplxSetSubScalar B a) : A = B :=
  XBOOLE_0.def10.mpr ⟨(th179 ha hA).mpr (fun _ hz => h ▸ hz), (th179 ha hB).mpr (fun _ hz => h.symm ▸ hz)⟩
theorem th181 {A a : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (ha : XCMPLX_0.isComplex a) :
    cplxSetSubScalar A a = cplxNegSet (cplxScalarSub a A) := by
  rw [cplxSetSubScalar, cplxSubSet, cplxScalarSub, th71 hA, th19 ha, cplxAddSet_comm]
theorem th182 {A a : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (ha : XCMPLX_0.isComplex a) :
    cplxScalarSub a A = cplxNegSet (cplxSetSubScalar A a) := by
  rw [th181 hA ha, cplxNegSet_involutive (cplxScalarSub_isComplexMembered a A)]
theorem th183 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetSubScalar (A ∩ B) a = cplxSetSubScalar A a ∩ cplxSetSubScalar B a := by
  have := th149 (A := A) (B := B) (XCMPLX_0.neg_isComplex ha)
  simpa only [cplxScalarAdd, cplxSetSubScalar, cplxSubSet, th19 ha, cplxAddSet_comm] using this
theorem th184 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetSubScalar (A \ B) a = cplxSetSubScalar A a \ cplxSetSubScalar B a := by
  have := th150 (A := A) (B := B) (XCMPLX_0.neg_isComplex ha)
  simpa only [cplxScalarAdd, cplxSetSubScalar, cplxSubSet, th19 ha, cplxAddSet_comm] using this
theorem th185 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetSubScalar (A ∆ B) a = cplxSetSubScalar A a ∆ cplxSetSubScalar B a := by
  have := th151 (A := A) (B := B) (XCMPLX_0.neg_isComplex ha)
  simpa only [cplxScalarAdd, cplxSetSubScalar, cplxSubSet, th19 ha, cplxAddSet_comm] using this

/-- MEMBER_1:def 19 — Scalar-set multiplication f ** F = {f} ** F. -/
noncomputable def extScalarMul (f F : TarskiSet.{u}) : TarskiSet.{u} := extMulSet (TARSKI.singleton f) F

theorem th186 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    f *ᵉ g ∈ extScalarMul f G := th79 hf hg ((TARSKI.def1 _ _).mpr rfl) hgG
theorem th187 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarMul f F = img1 NUMBERS.ExtREAL (fun w => f *ᵉ w) F :=
  img2_singleton_left_eq_img1 extMul_mem hf
theorem th188 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extScalarMul f F) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = f *ᵉ w ∧ w ∈ F := by
  rw [th187 hf, mem_img1 (fun _ _ => XXREAL_3.extMul_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he; exact ⟨w, hwD, rfl, hwF⟩
theorem extScalarMul_empty (f : TarskiSet.{u}) : extScalarMul f ∅ = ∅ := extMulSet_empty_right _
theorem extScalarMul_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extScalarMul f F ≠ ∅ := by rw [th187 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extMul_isExtReal) hF hne
theorem extScalarMul_isExtRealMembered (f F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extScalarMul f F) :=
  extMulSet_isExtRealMembered _ _
theorem th189 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    extScalarMul r (F ∩ G) = extScalarMul r F ∩ extScalarMul r G := by
  rw [th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr)]
  exact img1_inter_inj (fun _ _ => XXREAL_3.extMul_isExtReal) (fun _ _ hx hy h => XXREAL_3.th68 hr hx hy hr0 h)
theorem th190 {f F G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarMul f F \ extScalarMul f G ⊆ extScalarMul f (F \ G) := by
  rw [th187 hf, th187 hf, th187 hf]; exact img1_diff_sub (fun _ _ => XXREAL_3.extMul_isExtReal)
theorem th191 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    extScalarMul r (F \ G) = extScalarMul r F \ extScalarMul r G := by
  rw [th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr)]
  exact img1_diff_inj (fun _ _ => XXREAL_3.extMul_isExtReal) (fun _ _ hx hy h => XXREAL_3.th68 hr hx hy hr0 h)
theorem th192 {r F G : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    extScalarMul r (F ∆ G) = extScalarMul r F ∆ extScalarMul r G := by
  rw [th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr), th187 (XREAL_0.real_isExtReal hr)]
  exact img1_symmdiff_inj (fun _ _ => XXREAL_3.extMul_isExtReal) (fun _ _ hx hy h => XXREAL_3.th68 hr hx hy hr0 h)

/-- MEMBER_1:def 20 — Scalar-set multiplication a ** A = {a} ** A. -/
noncomputable def cplxScalarMul (a A : TarskiSet.{u}) : TarskiSet.{u} := cplxMulSet (TARSKI.singleton a) A

private theorem cplx_mul_left_inj {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.COMPLEX → y ∈ NUMBERS.COMPLEX → a *ᶜ x = a *ᶜ y → x = y := by
  intro x y hx hy h
  rw [XCMPLX_0.mul_comm ha hx, XCMPLX_0.mul_comm ha hy] at h
  exact XCMPLX_1.th5 hx hy ha ha0 h

theorem th193 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    a *ᶜ b ∈ cplxScalarMul a A := th89 ha hb ((TARSKI.def1 _ _).mpr rfl) hbA
theorem th194 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarMul a A = img1 NUMBERS.COMPLEX (fun c => a *ᶜ c) A :=
  img2_singleton_left_eq_img1 cplxMul_mem ha
theorem th195 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxScalarMul a A) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = a *ᶜ c ∧ c ∈ A := by
  rw [th194 ha, mem_img1 (fun _ hc => XCMPLX_0.mul_isComplex ha hc)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he; exact ⟨c, hcD, rfl, hcA⟩
theorem cplxScalarMul_empty (a : TarskiSet.{u}) : cplxScalarMul a ∅ = ∅ := cplxMulSet_empty_right _
theorem cplxScalarMul_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxScalarMul a A ≠ ∅ := by rw [th194 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.mul_isComplex ha hc) hA hne
theorem cplxScalarMul_isComplexMembered (a A : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxScalarMul a A) :=
  cplxMulSet_isComplexMembered _ _
theorem cplxScalarMul_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxScalarMul a A) := cplxMulSet_real (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarMul_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxScalarMul a A) := cplxMulSet_rat (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarMul_int {a A : TarskiSet.{u}} (ha : INT_1.isInteger a) (hA : MEMBERED.isIntegerMembered A) :
    MEMBERED.isIntegerMembered (cplxScalarMul a A) := cplxMulSet_int (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarMul_nat {a A : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hA : MEMBERED.isNaturalMembered A) :
    MEMBERED.isNaturalMembered (cplxScalarMul a A) :=
  cplxMulSet_nat (fun _ h => (TARSKI.def1 _ _).mp h ▸ (ORDINAL1.def12 _).mp ha) hA
theorem cplxScalarMul_eq_extScalarMul {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxScalarMul a A = extScalarMul a A := cplxMulSet_eq_extMulSet (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem th196 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (ha0 : a ≠ ∅) (h : cplxScalarMul a A ⊆ cplxScalarMul a B) : A ⊆ B := fun x hxA => by
  have hmem := h (a *ᶜ x) (th193 ha (hA x hxA) hxA)
  obtain ⟨y, hyD, heq, hyB⟩ := th195 ha hmem
  exact cplx_mul_left_inj ha ha0 x y (hA x hxA) hyD heq ▸ hyB
theorem th197 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (ha0 : a ≠ ∅) (h : cplxScalarMul a A = cplxScalarMul a B) : A = B :=
  XBOOLE_0.def10.mpr ⟨th196 ha hA ha0 (fun _ hz => h ▸ hz), th196 ha hB ha0 (fun _ hz => h.symm ▸ hz)⟩
theorem th198 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarMul a (A ∩ B) = cplxScalarMul a A ∩ cplxScalarMul a B := by
  rw [th194 ha, th194 ha, th194 ha]
  exact img1_inter_inj (fun _ hc => XCMPLX_0.mul_isComplex ha hc) (cplx_mul_left_inj ha ha0)
theorem th199 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarMul a (A \ B) = cplxScalarMul a A \ cplxScalarMul a B := by
  rw [th194 ha, th194 ha, th194 ha]
  exact img1_diff_inj (fun _ hc => XCMPLX_0.mul_isComplex ha hc) (cplx_mul_left_inj ha ha0)
theorem th200 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarMul a (A ∆ B) = cplxScalarMul a A ∆ cplxScalarMul a B := by
  rw [th194 ha, th194 ha, th194 ha]
  exact img1_symmdiff_inj (fun _ hc => XCMPLX_0.mul_isComplex ha hc) (cplx_mul_left_inj ha ha0)
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1)
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex (ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2)
private theorem cplx_zero_mul {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) : ∅ *ᶜ c = ∅ := by
  have h1 := XCMPLX_1.th8 hc zero_isComplex zero_isComplex
  have h00 : (∅ : TarskiSet.{u}) +ᶜ ∅ = ∅ := by
    have h0r : XREAL_0.isReal (∅ : TarskiSet.{u}) := ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1
    rw [XCMPLX_0.add_real h0r h0r]; exact ARYTM_0.th11 h0r h0r rfl
  rw [h00] at h1
  have h2 := XCMPLX_1.th3 (XCMPLX_0.mul_isComplex hc zero_isComplex) (XCMPLX_0.mul_isComplex hc zero_isComplex) h1
  rwa [XCMPLX_0.mul_comm hc zero_isComplex] at h2
private theorem cplx_one_mul {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) : FUNCT_3.one *ᶜ c = c := by
  have h1ne : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
    intro h
    have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
      rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
    rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1
  have h11 : (FUNCT_3.one : TarskiSet.{u}) *ᶜ FUNCT_3.one = FUNCT_3.one := by
    have h1r : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2
    rw [XCMPLX_0.mul_real h1r h1r]; exact ARYTM_0.th19 h1r h1r rfl
  refine XCMPLX_1.th5 (XCMPLX_0.mul_isComplex one_isComplex hc) hc one_isComplex h1ne ?_
  rw [XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex one_isComplex hc) one_isComplex,
      XCMPLX_1.th4 one_isComplex one_isComplex hc, h11, XCMPLX_0.mul_comm one_isComplex hc]

theorem th201 (A : TarskiSet.{u}) : cplxScalarMul ∅ A ⊆ TARSKI.singleton ∅ := fun z hz => by
  obtain ⟨c, hcD, rfl, _⟩ := th195 zero_isComplex hz
  rw [cplx_zero_mul hcD]; exact (TARSKI.def1 _ _).mpr rfl
theorem th202 {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxScalarMul ∅ A = TARSKI.singleton ∅ := by
  apply extensionality; intro z
  constructor
  · exact th201 A z
  · intro hz
    have ⟨c, hcA⟩ : ∃ c, c ∈ A := Classical.byContradiction fun h =>
      hne (extensionality fun x => ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
    have hmem := th193 zero_isComplex (hA c hcA) hcA
    rw [cplx_zero_mul (hA c hcA)] at hmem
    rw [(TARSKI.def1 _ _).mp hz]; exact hmem
theorem th203 {A : TarskiSet.{u}} (hA : MEMBERED.isComplexMembered A) : cplxScalarMul FUNCT_3.one A = A := by
  apply extensionality; intro z
  rw [th194 one_isComplex, mem_img1 (fun _ hc => XCMPLX_0.mul_isComplex one_isComplex hc)]
  exact ⟨fun ⟨c, hcD, hcA, heq⟩ => by rw [heq, cplx_one_mul hcD]; exact hcA,
         fun hzA => ⟨z, hA z hzA, hzA, (cplx_one_mul (hA z hzA)).symm⟩⟩
theorem th204 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarMul (a *ᶜ b) A = cplxScalarMul a (cplxScalarMul b A) := by
  rw [cplxScalarMul, cplxScalarMul, cplxScalarMul, ← th98 ha hb, th90]
theorem th205 (a A B : TarskiSet.{u}) : cplxScalarMul a (cplxMulSet A B) = cplxMulSet (cplxScalarMul a A) B :=
  (th90 (TARSKI.singleton a) A B).symm
theorem th206 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarMul (a +ᶜ b) A ⊆ cplxAddSet (cplxScalarMul a A) (cplxScalarMul b A) := by
  rw [cplxScalarMul, ← th51 ha hb, cplxMulSet_comm, cplxScalarMul, cplxScalarMul,
      cplxMulSet_comm (TARSKI.singleton a) A, cplxMulSet_comm (TARSKI.singleton b) A]
  exact th95 A (TARSKI.singleton a) (TARSKI.singleton b)
theorem th207 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarMul (a -ᶜ b) A ⊆ cplxSubSet (cplxScalarMul a A) (cplxScalarMul b A) := by
  rw [cplxScalarMul, ← th75 ha hb, cplxMulSet_comm, cplxScalarMul, cplxScalarMul,
      cplxMulSet_comm (TARSKI.singleton a) A, cplxMulSet_comm (TARSKI.singleton b) A]
  exact th96 A (TARSKI.singleton a) (TARSKI.singleton b)
theorem th208 {a B C : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarMul a (cplxAddSet B C) = cplxAddSet (cplxScalarMul a B) (cplxScalarMul a C) := by
  apply extensionality; intro z
  constructor
  · exact th95 (TARSKI.singleton a) B C z
  · intro hz
    obtain ⟨ab, ac, _, _, hab, hac, rfl⟩ := (mem_img2 cplxAdd_mem).mp hz
    obtain ⟨b, hbD, rfl, hbB⟩ := th195 ha hab
    obtain ⟨c, hcD, rfl, hcC⟩ := th195 ha hac
    rw [← XCMPLX_1.th8 ha hbD hcD]
    exact th193 ha (XCMPLX_0.add_isComplex hbD hcD) (th46 hbD hcD hbB hcC)
theorem th209 {a B C : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarMul a (cplxSubSet B C) = cplxSubSet (cplxScalarMul a B) (cplxScalarMul a C) := by
  rw [cplxSubSet, cplxSubSet, th208 ha]; unfold cplxScalarMul; rw [th94]

/-- MEMBER_1:def 21 — Scalar-set division f /// F = {f} /// F. -/
noncomputable def extScalarDiv (f F : TarskiSet.{u}) : TarskiSet.{u} := extDivSet (TARSKI.singleton f) F

theorem th210 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    f /ᵉ g ∈ extScalarDiv f G := th102 hf hg ((TARSKI.def1 _ _).mpr rfl) hgG
theorem th211 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extScalarDiv f F = img1 NUMBERS.ExtREAL (fun w => f /ᵉ w) F := by
  rw [extScalarDiv, th101]; exact img2_singleton_left_eq_img1 extDiv_mem hf
theorem th212 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extScalarDiv f F) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = f /ᵉ w ∧ w ∈ F := by
  rw [th211 hf, mem_img1 (fun _ _ => XXREAL_3.extDiv_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he; exact ⟨w, hwD, rfl, hwF⟩
theorem extScalarDiv_empty (f : TarskiSet.{u}) : extScalarDiv f ∅ = ∅ := extDivSet_empty_right _
theorem extScalarDiv_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extScalarDiv f F ≠ ∅ := by rw [th211 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extDiv_isExtReal) hF hne
theorem extScalarDiv_isExtRealMembered (f F : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extScalarDiv f F) :=
  extDivSet_isExtRealMembered _ _

/-- MEMBER_1:def 22 — Scalar-set division a /// A = {a} /// A. -/
noncomputable def cplxScalarDiv (a A : TarskiSet.{u}) : TarskiSet.{u} := cplxDivSet (TARSKI.singleton a) A

theorem th213 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    a /ᶜ b ∈ cplxScalarDiv a A := th116 ha hb ((TARSKI.def1 _ _).mpr rfl) hbA
theorem th214 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxScalarDiv a A = img1 NUMBERS.COMPLEX (fun c => a /ᶜ c) A := by
  rw [cplxScalarDiv, th115]; exact img2_singleton_left_eq_img1 cplxDiv_mem ha
theorem th215 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxScalarDiv a A) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = a /ᶜ c ∧ c ∈ A := by
  rw [th214 ha, mem_img1 (fun _ hc => XCMPLX_0.div_isComplex ha hc)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he; exact ⟨c, hcD, rfl, hcA⟩
theorem cplxScalarDiv_empty (a : TarskiSet.{u}) : cplxScalarDiv a ∅ = ∅ := cplxDivSet_empty_right _
theorem cplxScalarDiv_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxScalarDiv a A ≠ ∅ := by rw [th214 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.div_isComplex ha hc) hA hne
theorem cplxScalarDiv_isComplexMembered (a A : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxScalarDiv a A) :=
  cplxDivSet_isComplexMembered _ _
theorem cplxScalarDiv_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxScalarDiv a A) := cplxDivSet_real (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarDiv_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxScalarDiv a A) := cplxDivSet_rat (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem cplxScalarDiv_eq_extScalarDiv {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxScalarDiv a A = extScalarDiv a A := cplxDivSet_eq_extDivSet (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha) hA
theorem th216 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (ha0 : a ≠ ∅) (h : cplxScalarDiv a A ⊆ cplxScalarDiv a B) : A ⊆ B :=
  (th30 hA hB).mpr (th196 ha cplxInvSet_isComplexMembered ha0 h)
theorem th217 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (ha0 : a ≠ ∅) (h : cplxScalarDiv a A = cplxScalarDiv a B) : A = B :=
  XBOOLE_0.def10.mpr ⟨th216 ha hA hB ha0 (fun _ hz => h ▸ hz), th216 ha hB hA ha0 (fun _ hz => h.symm ▸ hz)⟩
theorem th218 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarDiv a (A ∩ B) = cplxScalarDiv a A ∩ cplxScalarDiv a B := by
  rw [cplxScalarDiv, cplxDivSet, th33]; exact th198 ha ha0
theorem th219 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarDiv a (A \ B) = cplxScalarDiv a A \ cplxScalarDiv a B := by
  rw [cplxScalarDiv, cplxDivSet, th34]; exact th199 ha ha0
theorem th220 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxScalarDiv a (A ∆ B) = cplxScalarDiv a A ∆ cplxScalarDiv a B := by
  rw [cplxScalarDiv, cplxDivSet, th35]; exact th200 ha ha0
theorem th221 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarDiv (a +ᶜ b) A ⊆ cplxAddSet (cplxScalarDiv a A) (cplxScalarDiv b A) := by
  rw [cplxScalarDiv, ← th51 ha hb]; exact th122 (TARSKI.singleton a) (TARSKI.singleton b) A
theorem th222 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    cplxScalarDiv (a -ᶜ b) A ⊆ cplxSubSet (cplxScalarDiv a A) (cplxScalarDiv b A) := by
  rw [cplxScalarDiv, ← th75 ha hb]; exact th123 (TARSKI.singleton a) (TARSKI.singleton b) A

/-- MEMBER_1:def 23 — Set-scalar division F /// f = F /// {f}. -/
noncomputable def extSetDivScalar (F f : TarskiSet.{u}) : TarskiSet.{u} := extDivSet F (TARSKI.singleton f)

theorem th223 {f g G : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (hgG : g ∈ G) :
    g /ᵉ f ∈ extSetDivScalar G f := th102 hg hf hgG ((TARSKI.def1 _ _).mpr rfl)
theorem th224 {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extSetDivScalar F f = img1 NUMBERS.ExtREAL (fun w => w /ᵉ f) F := by
  rw [extSetDivScalar, th101]; exact img2_singleton_right_eq_img1 extDiv_mem hf
theorem th225 {e f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (he : e ∈ extSetDivScalar F f) :
    ∃ w, XXREAL_0.isExtReal w ∧ e = w /ᵉ f ∧ w ∈ F := by
  rw [th224 hf, mem_img1 (fun _ _ => XXREAL_3.extDiv_isExtReal)] at he
  obtain ⟨w, hwD, hwF, rfl⟩ := he; exact ⟨w, hwD, rfl, hwF⟩
theorem extSetDivScalar_empty (f : TarskiSet.{u}) : extSetDivScalar ∅ f = ∅ := extDivSet_empty_left _
theorem extSetDivScalar_nonempty {f F : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) (hF : MEMBERED.isExtRealMembered F) (hne : F ≠ ∅) :
    extSetDivScalar F f ≠ ∅ := by rw [th224 hf]; exact img1_nonempty (fun _ _ => XXREAL_3.extDiv_isExtReal) hF hne
theorem extSetDivScalar_isExtRealMembered (F f : TarskiSet.{u}) : MEMBERED.isExtRealMembered (extSetDivScalar F f) :=
  extDivSet_isExtRealMembered _ _

/-- MEMBER_1:def 24 — Set-scalar division A /// a = A /// {a}. -/
noncomputable def cplxSetDivScalar (A a : TarskiSet.{u}) : TarskiSet.{u} := cplxDivSet A (TARSKI.singleton a)

theorem th226 {a b A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hbA : b ∈ A) :
    b /ᶜ a ∈ cplxSetDivScalar A a := th116 hb ha hbA ((TARSKI.def1 _ _).mpr rfl)
theorem th227 {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetDivScalar A a = img1 NUMBERS.COMPLEX (fun c => c /ᶜ a) A := by
  rw [cplxSetDivScalar, th115]; exact img2_singleton_right_eq_img1 cplxDiv_mem ha
theorem th228 {e a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (he : e ∈ cplxSetDivScalar A a) :
    ∃ c, XCMPLX_0.isComplex c ∧ e = c /ᶜ a ∧ c ∈ A := by
  rw [th227 ha, mem_img1 (fun _ hc => XCMPLX_0.div_isComplex hc ha)] at he
  obtain ⟨c, hcD, hcA, rfl⟩ := he; exact ⟨c, hcD, rfl, hcA⟩
theorem cplxSetDivScalar_empty (a : TarskiSet.{u}) : cplxSetDivScalar ∅ a = ∅ := cplxDivSet_empty_left _
theorem cplxSetDivScalar_nonempty {a A : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A) (hne : A ≠ ∅) :
    cplxSetDivScalar A a ≠ ∅ := by rw [th227 ha]; exact img1_nonempty (fun _ hc => XCMPLX_0.div_isComplex hc ha) hA hne
theorem cplxSetDivScalar_isComplexMembered (A a : TarskiSet.{u}) : MEMBERED.isComplexMembered (cplxSetDivScalar A a) :=
  cplxDivSet_isComplexMembered _ _
theorem cplxSetDivScalar_real {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    MEMBERED.isRealMembered (cplxSetDivScalar A a) := cplxDivSet_real hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem cplxSetDivScalar_rat {a A : TarskiSet.{u}} (ha : RAT_1.isRational a) (hA : MEMBERED.isRationalMembered A) :
    MEMBERED.isRationalMembered (cplxSetDivScalar A a) := cplxDivSet_rat hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
theorem cplxSetDivScalar_eq_extSetDivScalar {a A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hA : MEMBERED.isRealMembered A) :
    cplxSetDivScalar A a = extSetDivScalar A a := cplxDivSet_eq_extDivSet hA (fun _ h => (TARSKI.def1 _ _).mp h ▸ ha)
private theorem cplx_inv_ne_zero {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    XCMPLX_0.inv a ≠ ∅ := by
  intro h
  have h2 := congrArg XCMPLX_0.inv h
  rw [XCMPLX_0.inv_involutive ha, XCMPLX_0.inv_zero] at h2
  exact ha0 h2
theorem th229 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (ha0 : a ≠ ∅) (h : cplxSetDivScalar A a ⊆ cplxSetDivScalar B a) : A ⊆ B := by
  have h1 : cplxSetDivScalar A a = cplxScalarMul (XCMPLX_0.inv a) A := by
    rw [cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm]; rfl
  have h2 : cplxSetDivScalar B a = cplxScalarMul (XCMPLX_0.inv a) B := by
    rw [cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm]; rfl
  rw [h1, h2] at h
  exact th196 (XCMPLX_0.inv_isComplex ha) hA (cplx_inv_ne_zero ha ha0) h
theorem th230 {a A B : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hA : MEMBERED.isComplexMembered A)
    (hB : MEMBERED.isComplexMembered B) (ha0 : a ≠ ∅) (h : cplxSetDivScalar A a = cplxSetDivScalar B a) : A = B :=
  XBOOLE_0.def10.mpr ⟨th229 ha hA ha0 (fun _ hz => h ▸ hz), th229 ha hB ha0 (fun _ hz => h.symm ▸ hz)⟩
theorem th231 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxSetDivScalar (A ∩ B) a = cplxSetDivScalar A a ∩ cplxSetDivScalar B a := by
  have := th198 (A := A) (B := B) (XCMPLX_0.inv_isComplex ha) (cplx_inv_ne_zero ha ha0)
  simpa only [cplxScalarMul, cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm] using this
theorem th232 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxSetDivScalar (A \ B) a = cplxSetDivScalar A a \ cplxSetDivScalar B a := by
  have := th199 (A := A) (B := B) (XCMPLX_0.inv_isComplex ha) (cplx_inv_ne_zero ha ha0)
  simpa only [cplxScalarMul, cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm] using this
theorem th233 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    cplxSetDivScalar (A ∆ B) a = cplxSetDivScalar A a ∆ cplxSetDivScalar B a := by
  have := th200 (A := A) (B := B) (XCMPLX_0.inv_isComplex ha) (cplx_inv_ne_zero ha ha0)
  simpa only [cplxScalarMul, cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm] using this
theorem th234 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetDivScalar (cplxAddSet A B) a = cplxAddSet (cplxSetDivScalar A a) (cplxSetDivScalar B a) := by
  have := th208 (B := A) (C := B) (XCMPLX_0.inv_isComplex ha)
  simpa only [cplxScalarMul, cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm] using this
theorem th235 {A B a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    cplxSetDivScalar (cplxSubSet A B) a = cplxSubSet (cplxSetDivScalar A a) (cplxSetDivScalar B a) := by
  have := th209 (B := A) (C := B) (XCMPLX_0.inv_isComplex ha)
  simpa only [cplxScalarMul, cplxSetDivScalar, cplxDivSet, th37 ha, cplxMulSet_comm] using this

end MEMBER_1
