module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CANTOR_1
public import MizarCCL.BORSUK_1
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_4
public import MizarCCL.YELLOW_8
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL11

/-!
# YELLOW12: On the Characterization of Hausdorff Spaces

Standalone Lean 4 translation of Mizar MML article `YELLOW12`
(Artur Korniłowicz, 1998).

Covers properties of `delta`, `pr1`, `pr2`, and `<:pr2, pr1:>` (`th1`–`th8`),
transport of relational structure properties and inf/sup preservation of `inf_op` and `sup_op`
(`th9`–`th31`), continuity of `delta`, `pr1`, `pr2`, `<:f, g:>`, homeomorphism
`[:S, T:] ≅ [:T, S:]`, Hausdorff characterization via closedness of the diagonal `id X`
(`th32`–`th46`), and refinements of product topologies (`th47`–`th50`).
-/

@[expose] public section

namespace YELLOW12

open TarskiSet

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality (fun x => ⟨h1 x, h2 x⟩)

private theorem mem_bool_iff {X S : TarskiSet.{u}} :
    S ∈ ZFMISC_1.bool X ↔ S ⊆ X :=
  ZFMISC_1.def1 X S

private theorem mem_union_iff {A x : TarskiSet.{u}} :
    x ∈ TARSKI.union A ↔ ∃ Y, x ∈ Y ∧ Y ∈ A :=
  TARSKI.def4 A x

private theorem mem_image_iff {f A y : TarskiSet.{u}} (hfl : FUNCT_1.isFunctionLike f) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ RELAT_1.dom f ∧ x ∈ A ∧ FUNCT_1.apply f x = y := by
  constructor
  · intro hy
    obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
    have hxD : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    exact ⟨x, hxD, hxA, hfl x _ y ((FUNCT_1.def2 (f := f) (x := x)).1 hxD) hxy⟩
  · rintro ⟨x, hxD, hxA, rfl⟩
    exact (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.def2 (f := f) (x := x)).1 hxD, hxA⟩

private theorem mem_invimage_iff {f V x : TarskiSet.{u}} (hfl : FUNCT_1.isFunctionLike f) :
    x ∈ RELAT_1.invimage f V ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ V := by
  constructor
  · intro hx
    obtain ⟨y, hxy, hyV⟩ := (RELAT_1.def14 f V x).mp hx
    have hdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    have happ : FUNCT_1.apply f x = y := hfl x _ y ((FUNCT_1.def2 (f := f) (x := x)).1 hdom) hxy
    exact ⟨hdom, happ ▸ hyV⟩
  · rintro ⟨hdom, happ⟩
    exact (RELAT_1.def14 f V x).mpr ⟨FUNCT_1.apply f x, (FUNCT_1.def2 (f := f) (x := x)).1 hdom, happ⟩

private theorem id_sub_product (X : TarskiSet.{u}) :
    RELAT_1.id X ⊆ ZFMISC_1.product X X :=
  RELAT_1.th47 fun _ hx => ZFMISC_1.th87.mpr ⟨hx, hx⟩

private theorem compl_compl {X A : TarskiSet.{u}} (hA : A ⊆ X) : X \ (X \ A) = A :=
  subset_antisymm
    (fun z hz => by
      rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzX, hzn⟩
      exact Classical.byContradiction fun hza => hzn ((XBOOLE_0.def5 _ _ _).mpr ⟨hzX, hza⟩))
    (fun z hz => (XBOOLE_0.def5 _ _ _).mpr ⟨hA z hz, fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 hz⟩)

/-! ## Section 1: Properties of delta, pr1, pr2, and swap (Th1–Th8) -/

/-- Registration: union of an empty set is empty. -/
theorem union_empty : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  subset_antisymm
    (fun x hx => by obtain ⟨_, _, h⟩ := mem_union_iff.mp hx; exact absurd h (not_mem_empty _))
    (fun _ h => absurd h (not_mem_empty _))

/-- Mizar `YELLOW12:1`: (delta X).:A ⊆ [:A, A:]. -/
theorem th1 (X A : TarskiSet.{u}) :
    RELAT_1.image (FUNCT_3.delta X) A ⊆ ZFMISC_1.product A A := by
  intro y hy
  obtain ⟨x, hxD, hxA, rfl⟩ := (mem_image_iff (FUNCT_3.delta_isFunction X).2).mp hy
  have hxX : x ∈ X := FUNCT_3.delta_dom X ▸ hxD
  rw [FUNCT_3.def6 hxX]
  exact ZFMISC_1.th87.mpr ⟨hxA, hxA⟩

/-- Mizar `YELLOW12:2`: (delta X)"[:A, A:] ⊆ A. -/
theorem th2 (X A : TarskiSet.{u}) :
    RELAT_1.invimage (FUNCT_3.delta X) (ZFMISC_1.product A A) ⊆ A := by
  intro x hx
  have ⟨hxD, happ⟩ := (mem_invimage_iff (FUNCT_3.delta_isFunction X).2).mp hx
  have hxX : x ∈ X := FUNCT_3.delta_dom X ▸ hxD
  rw [FUNCT_3.def6 hxX] at happ
  exact (ZFMISC_1.th87.mp happ).1

/-- Mizar `YELLOW12:3`: For A ⊆ X, (delta X)"[:A, A:] = A. -/
theorem th3 {X A : TarskiSet.{u}} (hAX : A ⊆ X) :
    RELAT_1.invimage (FUNCT_3.delta X) (ZFMISC_1.product A A) = A := by
  apply subset_antisymm (th2 X A)
  intro x hxA
  have hxX : x ∈ X := hAX x hxA
  refine (mem_invimage_iff (FUNCT_3.delta_isFunction X).2).mpr
    ⟨(FUNCT_3.delta_dom X).symm ▸ hxX, ?_⟩
  rw [FUNCT_3.def6 hxX]
  exact ZFMISC_1.th87.mpr ⟨hxA, hxA⟩

private theorem swap_apply {X Y x y : TarskiSet.{u}} (hx : x ∈ X) (hy : y ∈ Y) :
    FUNCT_1.apply (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) (TARSKI.pair x y) =
      TARSKI.pair y x := by
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) := by
    rw [FUNCT_3.complex_dom, FUNCT_3.pr2_dom, FUNCT_3.pr1_dom]
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩
  rw [FUNCT_3.def7 hdom]
  have h1 : FUNCT_1.apply (FUNCT_3.pr2 X Y) (TARSKI.pair x y) = y := FUNCT_3.def5 hx hy
  have h2 : FUNCT_1.apply (FUNCT_3.pr1 X Y) (TARSKI.pair x y) = x := FUNCT_3.def4 hx hy
  rw [h1, h2]

/-- Mizar `YELLOW12:4`: dom <:pr2(X,Y), pr1(X,Y):> = [:X,Y:] and rng = [:Y,X:]. -/
theorem th4 (X Y : TarskiSet.{u}) :
    RELAT_1.dom (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) = ZFMISC_1.product X Y ∧
    RELAT_1.rng (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) = ZFMISC_1.product Y X := by
  have hdom : RELAT_1.dom (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) = ZFMISC_1.product X Y := by
    rw [FUNCT_3.complex_dom, FUNCT_3.pr2_dom, FUNCT_3.pr1_dom]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1) (fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩)
  refine ⟨hdom, subset_antisymm ?_ ?_⟩
  · intro q hq
    obtain ⟨p, hpD, rfl⟩ := (FUNCT_1.def3 (FUNCT_3.complex_isFunction _ _).2).mp hq
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y p).mp (hdom ▸ hpD)
    rw [swap_apply hx hy]
    exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
  · intro q hq
    obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 Y X q).mp hq
    refine (FUNCT_1.def3 (FUNCT_3.complex_isFunction _ _).2).mpr
      ⟨TARSKI.pair x y, hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩, (swap_apply hx hy).symm⟩

/-- Mizar `YELLOW12:5`: <:pr2(X,Y), pr1(X,Y):>.:[:A,B:] ⊆ [:B,A:]. -/
theorem th5 (X Y A B : TarskiSet.{u}) :
    RELAT_1.image (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) (ZFMISC_1.product A B) ⊆
      ZFMISC_1.product B A := by
  intro q hq
  obtain ⟨p, hpD, hpAB, rfl⟩ := (mem_image_iff (FUNCT_3.complex_isFunction _ _).2).mp hq
  obtain ⟨x, y, hxX, hyY, rfl⟩ := (ZFMISC_1.def2 X Y p).mp ((th4 X Y).1 ▸ hpD)
  have ⟨hxA, hyB⟩ := ZFMISC_1.th87.mp hpAB
  rw [swap_apply hxX hyY]
  exact ZFMISC_1.th87.mpr ⟨hyB, hxA⟩

/-- Mizar `YELLOW12:6`: For A ⊆ X, B ⊆ Y, <:pr2(X,Y), pr1(X,Y):>.:[:A,B:] = [:B,A:]. -/
theorem th6 {X Y A B : TarskiSet.{u}} (hAX : A ⊆ X) (hBY : B ⊆ Y) :
    RELAT_1.image (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) (ZFMISC_1.product A B) =
      ZFMISC_1.product B A := by
  apply subset_antisymm (th5 X Y A B)
  intro q hq
  obtain ⟨y, x, hyB, hxA, rfl⟩ := (ZFMISC_1.def2 B A q).mp hq
  have hxX := hAX x hxA
  have hyY := hBY y hyB
  refine (mem_image_iff (FUNCT_3.complex_isFunction _ _).2).mpr
    ⟨TARSKI.pair x y, (th4 X Y).1.symm ▸ ZFMISC_1.th87.mpr ⟨hxX, hyY⟩,
     ZFMISC_1.th87.mpr ⟨hxA, hyB⟩, swap_apply hxX hyY⟩

/-- Mizar `YELLOW12:7` & Registration: <:pr2(X,Y), pr1(X,Y):> is one-to-one. -/
theorem th7 (X Y : TarskiSet.{u}) :
    FUNCT_1.isOneToOne (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) := by
  intro p1 p2 hp1 hp2 heq
  obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 X Y p1).mp ((th4 X Y).1 ▸ hp1)
  obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 X Y p2).mp ((th4 X Y).1 ▸ hp2)
  rw [swap_apply hx1 hy1, swap_apply hx2 hy2] at heq
  have ⟨hy, hx⟩ := XTUPLE_0.th1 heq
  rw [hx, hy]

/-- Mizar `YELLOW12:8`: <:pr2(X,Y), pr1(X,Y):>" = <:pr2(Y,X), pr1(Y,X):>. -/
theorem th8 (X Y : TarskiSet.{u}) :
    FUNCT_1.inv (FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)) =
      FUNCT_3.complex (FUNCT_3.pr2 Y X) (FUNCT_3.pr1 Y X) := by
  let f := FUNCT_3.complex (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)
  let g := FUNCT_3.complex (FUNCT_3.pr2 Y X) (FUNCT_3.pr1 Y X)
  have hf := FUNCT_3.complex_isFunction (FUNCT_3.pr2 X Y) (FUNCT_3.pr1 X Y)
  have hg := FUNCT_3.complex_isFunction (FUNCT_3.pr2 Y X) (FUNCT_3.pr1 Y X)
  have hfinj := th7 X Y
  have hinvf := FUNCT_1.inv_isFunction hf hfinj
  have hdom_eq : RELAT_1.dom (FUNCT_1.inv f) = RELAT_1.dom g := by
    rw [← (FUNCT_1.th33 hfinj).1, (th4 X Y).2, (th4 Y X).1]
  apply FUNCT_1.th2 hinvf hg hdom_eq
  intro q hq
  obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 Y X q).mp ((th4 Y X).1 ▸ (hdom_eq ▸ hq))
  rw [swap_apply hy hx]
  have hxyDom : TARSKI.pair x y ∈ RELAT_1.dom f := (th4 X Y).1.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have happ : FUNCT_1.apply f (TARSKI.pair x y) = TARSKI.pair y x := swap_apply hx hy
  have hpair : TARSKI.pair (TARSKI.pair x y) (TARSKI.pair y x) ∈ f :=
    happ ▸ (FUNCT_1.def2 (f := f) (x := TARSKI.pair x y)).1 hxyDom
  have hinvPair : TARSKI.pair (TARSKI.pair y x) (TARSKI.pair x y) ∈ FUNCT_1.inv f :=
    (RELAT_1.def7 f (TARSKI.pair y x) (TARSKI.pair x y)).mpr hpair
  exact hinvf.2 (TARSKI.pair y x) _ _ ((FUNCT_1.def2 (f := FUNCT_1.inv f) (x := TARSKI.pair y x)).1 hq) hinvPair

/-! ## Section 2: Properties of Relational Structures (Th9–Th31) -/

/-- Mizar `YELLOW12:9`: Equal RelStrs have the same posetMeet. -/
theorem th9 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {x y x1 y1 : TarskiSet.{u}}
    (hx : x = x1) (hy : y = y1) :
    LATTICE3.posetMeet L1 x y = LATTICE3.posetMeet L2 x1 y1 := by
  subst heq; subst hx; subst hy; rfl

/-- Mizar `YELLOW12:10`: Equal RelStrs have the same posetJoin. -/
theorem th10 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {x y x1 y1 : TarskiSet.{u}}
    (hx : x = x1) (hy : y = y1) :
    LATTICE3.posetJoin L1 x y = LATTICE3.posetJoin L2 x1 y1 := by
  subst heq; subst hx; subst hy; rfl

/-- Mizar `YELLOW12:11`: Equal RelStrs have the same subsetMeet. -/
theorem th11 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {X Y X1 Y1 : TarskiSet.{u}}
    (hX : X = X1) (hY : Y = Y1) :
    YELLOW_4.subsetMeet L1 X Y = YELLOW_4.subsetMeet L2 X1 Y1 := by
  subst heq; subst hX; subst hY; rfl

/-- Mizar `YELLOW12:12`: Equal RelStrs have the same subsetJoin. -/
theorem th12 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {X Y X1 Y1 : TarskiSet.{u}}
    (hX : X = X1) (hY : Y = Y1) :
    YELLOW_4.subsetJoin L1 X Y = YELLOW_4.subsetJoin L2 X1 Y1 := by
  subst heq; subst hX; subst hY; rfl

/-- Mizar `YELLOW12:13`: Equal RelStrs have the same waybelow and wayabove. -/
theorem th13 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {x y : TarskiSet.{u}} (hxy : x = y) :
    WAYBEL_3.waybelow L1 x = WAYBEL_3.waybelow L2 y ∧
    WAYBEL_3.wayabove L1 x = WAYBEL_3.wayabove L2 y := by
  subst heq; subst hxy; exact ⟨rfl, rfl⟩

/-- Mizar `YELLOW12:14`: Meet-continuity transfers across equal RelStrs. -/
theorem th14 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) (h : WAYBEL_2.isMeetContinuous L1) :
    WAYBEL_2.isMeetContinuous L2 := heq ▸ h

/-- Mizar `YELLOW12:15`: Continuity transfers across equal RelStrs. -/
theorem th15 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) (h : WAYBEL_3.isContinuous L1) :
    WAYBEL_3.isContinuous L2 := heq ▸ h

/-- Mizar `YELLOW12:16`: Equal RelStrs and equal subsets have the same subrelstr. -/
theorem th16 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {A J : TarskiSet.{u}} (hAJ : A = J) :
    YELLOW_0.subrelstr L1 A = YELLOW_0.subrelstr L2 J := by
  subst heq; subst hAJ; rfl

/-- Mizar `YELLOW12:17`: Meet-inheriting transfers across equal RelStrs. -/
theorem th17 {L1 L2 A J : ORDERS_2.RelStr.{u}} (hL : L1 = L2) (hA : A = J)
    (h : YELLOW_0.isMeetInheriting L1 A) :
    YELLOW_0.isMeetInheriting L2 J := by
  subst hL; subst hA; exact h

/-- Mizar `YELLOW12:18`: Join-inheriting transfers across equal RelStrs. -/
theorem th18 {L1 L2 A J : ORDERS_2.RelStr.{u}} (hL : L1 = L2) (hA : A = J)
    (h : YELLOW_0.isJoinInheriting L1 A) :
    YELLOW_0.isJoinInheriting L2 J := by
  subst hL; subst hA; exact h

/-- Mizar `YELLOW12:19`: Property(S) transfers across equal RelStrs. -/
theorem th19 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {X Y : TarskiSet.{u}} (hXY : X = Y)
    (h : WAYBEL11.hasPropertyS L1 X) :
    WAYBEL11.hasPropertyS L2 Y := by
  subst heq; subst hXY; exact h

/-- Mizar `YELLOW12:20`: Directed-sup-closedness transfers across equal RelStrs. -/
theorem th20 {L1 L2 : ORDERS_2.RelStr.{u}} (heq : L1 = L2) {X Y : TarskiSet.{u}} (hXY : X = Y)
    (h : WAYBEL11.isClosedUnderDirectedSups L1 X) :
    WAYBEL11.isClosedUnderDirectedSups L2 Y := by
  subst heq; subst hXY; exact h

/-- Mizar `YELLOW12:21`: If D misses upper X, then D "/\" E misses X. -/
theorem th21 {N : ORDERS_2.RelStr.{u}} (hinf : LATTICE3.withInfima N)
    {D E X : TarskiSet.{u}} (hXup : WAYBEL_0.isUpper N X)
    (hmiss : XBOOLE_0.misses D X) :
    XBOOLE_0.misses (YELLOW_4.subsetMeet N D E) X := by
  apply subset_antisymm
  · intro z hz
    rcases (XBOOLE_0.def4 _ _ _).mp hz with ⟨hzM, hzX⟩
    obtain ⟨a, b, ha, hb, haD, _, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hinf).mp hzM
    have hm := LATTICE3.posetMeet_spec hinf ha hb
    have haX : a ∈ X := hXup _ a hm.1 ha hzX hm.2.1
    exact absurd (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨haD, haX⟩) (not_mem_empty a)
  · intro _ h; exact absurd h (not_mem_empty _)

/-- Mizar `YELLOW12:22`: For reflexive R, id (R.carrier) ⊆ R.InternalRel ∩ (R.InternalRel)~. -/
theorem th22 {R : ORDERS_2.RelStr.{u}} (hr : ORDERS_2.isReflexive R) :
    RELAT_1.id R.carrier ⊆ R.InternalRel ∩ RELAT_1.converse R.InternalRel := by
  intro p hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp (id_sub_product R.carrier p hp)
  have hxy : x = y := ((RELAT_1.def10 R.carrier x y).mp hp).2
  subst hxy
  have hxx : TARSKI.pair x x ∈ R.InternalRel := hr x hx
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxx, (RELAT_1.def7 R.InternalRel x x).mpr hxx⟩

/-- Mizar `YELLOW12:23`: For antisymmetric R, R.InternalRel ∩ (R.InternalRel)~ ⊆ id (R.carrier). -/
theorem th23 {R : ORDERS_2.RelStr.{u}} (ha : ORDERS_2.isAntisymmetric R) :
    R.InternalRel ∩ RELAT_1.converse R.InternalRel ⊆ RELAT_1.id R.carrier := by
  intro p hp
  rcases (XBOOLE_0.def4 _ _ _).mp hp with ⟨hpR, hpInv⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp (R.internalRel_rel p hpR)
  have hyx : TARSKI.pair y x ∈ R.InternalRel := (RELAT_1.def7 R.InternalRel x y).mp hpInv
  have hxy : x = y := ha x y hx hy hpR hyx
  exact (RELAT_1.def10 R.carrier x y).mpr ⟨hx, hxy⟩

/-- Mizar `YELLOW12:24`: In an upper-bounded Semilattice R, if ex_inf_of (inf_op R).:X, then
    inf_op R preserves_inf_of X. -/
theorem th24 {R : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice R)
    (_hub : YELLOW_0.isUpperBounded R) {X : TarskiSet.{u}}
    (hXsub : X ⊆ (YELLOW_3.prodRelStr R R).carrier)
    (hexImg : YELLOW_0.exInfOf (RELAT_1.image (WAYBEL_2.inf_op R) X) R) :
    WAYBEL_0.preservesInfOf (YELLOW_3.prodRelStr R R) R (WAYBEL_2.inf_op R) X := by
  have hP := hS.2
  have hInf := hS.1
  intro hexX
  refine ⟨hexImg, ?_⟩
  have hI_img := YELLOW_0.def10 hexImg
  have hI_X := YELLOW_0.def10 hexX
  have hinfX_prod : YELLOW_0.inf X (YELLOW_3.prodRelStr R R) ∈ ZFMISC_1.product R.carrier R.carrier := hI_X.1
  obtain ⟨a, b, ha, hb, habEq⟩ := (ZFMISC_1.def2 R.carrier R.carrier _).mp hinfX_prod
  have hfn := WAYBEL_2.inf_op_isFunctionOf hInf
  have hfl := (FUNCT_2.functionOf_isFunction hfn).2
  have hdom : RELAT_1.dom (WAYBEL_2.inf_op R) = ZFMISC_1.product R.carrier R.carrier := by
    have hRne : R.carrier ≠ ∅ := fun h0 => not_mem_empty a (h0 ▸ ha)
    exact hfn.2.1 hRne
  have hmab := LATTICE3.posetMeet_spec hInf ha hb
  have happ_ab : FUNCT_1.apply (WAYBEL_2.inf_op R) (YELLOW_0.inf X (YELLOW_3.prodRelStr R R)) =
      LATTICE3.posetMeet R a b := by
    rw [habEq]; exact WAYBEL_2.inf_op_apply hInf ha hb
  rw [happ_ab]
  apply hP.2.2 _ _ hI_img.1 hmab.1
  · -- inf (inf_op.:X) ≤ a / b: show inf (inf_op.:X) ≤ a and ≤ b
    -- Wait: (inf (inf_op.:X), Top) is a lower bound of X? No!
    -- For every (x, y) ∈ X, inf(inf_op.:X) ≤ x / y ≤ x and ≤ y, so (inf(inf_op.:X), inf(inf_op.:X)) ≤ (x, y)!
    -- Thus (inf(inf_op.:X), inf(inf_op.:X)) ≤ inf X = (a, b), so inf(inf_op.:X) ≤ a and ≤ b, hence ≤ a / b!
    have hlb_diag : LATTICE3.isLEThan (YELLOW_3.prodRelStr R R)
        (TARSKI.pair (YELLOW_0.inf (RELAT_1.image (WAYBEL_2.inf_op R) X) R)
                     (YELLOW_0.inf (RELAT_1.image (WAYBEL_2.inf_op R) X) R)) X := by
      intro p hpCar hpX
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp hpCar
      have hmxy := LATTICE3.posetMeet_spec hInf hx hy
      have hxyImg : LATTICE3.posetMeet R x y ∈ RELAT_1.image (WAYBEL_2.inf_op R) X :=
        (mem_image_iff hfl).mpr ⟨TARSKI.pair x y, hdom.symm ▸ hpCar, hpX, WAYBEL_2.inf_op_apply hInf hx hy⟩
      have hle_m : YELLOW_0.inf (RELAT_1.image (WAYBEL_2.inf_op R) X) R ≤[R] LATTICE3.posetMeet R x y :=
        hI_img.2.1 _ hmxy.1 hxyImg
      exact YELLOW_3.th11.mp
        ⟨hP.2.1 _ _ x hI_img.1 hmxy.1 hx hle_m hmxy.2.1,
         hP.2.1 _ _ y hI_img.1 hmxy.1 hy hle_m hmxy.2.2.1⟩
    have hdiag_le := hI_X.2.2.1 _ (ZFMISC_1.th87.mpr ⟨hI_img.1, hI_img.1⟩) hlb_diag
    rw [habEq] at hdiag_le
    have ⟨hle_a, hle_b⟩ := YELLOW_3.th11.mpr hdiag_le
    exact hmab.2.2.2 _ hI_img.1 hle_a hle_b
  · -- a / b ≤ inf (inf_op.:X): for every (x, y) ∈ X, (a, b) ≤ (x, y), so a / b ≤ x / y
    apply hI_img.2.2.1 _ hmab.1
    intro z _ hzImg
    obtain ⟨p, hpD, hpX, rfl⟩ := (mem_image_iff hfl).mp hzImg
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp (hdom ▸ hpD)
    rw [WAYBEL_2.inf_op_apply hInf hx hy]
    have hle_p := hI_X.2.1 _ (hXsub _ hpX) hpX
    rw [habEq] at hle_p
    have ⟨hax, hby⟩ := YELLOW_3.th11.mpr hle_p
    have hmxy := LATTICE3.posetMeet_spec hInf hx hy
    exact hmxy.2.2.2 _ hmab.1 (hP.2.1 _ a x hmab.1 ha hx hmab.2.1 hax)
      (hP.2.1 _ b y hmab.1 hb hy hmab.2.2.1 hby)

/-- Registration: For a complete Semilattice R, inf_op R is infs-preserving. -/
theorem inf_op_isInfsPreserving {R : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice R)
    (hc : LATTICE3.isCompletePoset R) :
    WAYBEL_0.isInfsPreserving (YELLOW_3.prodRelStr R R) R (WAYBEL_2.inf_op R) := by
  have hP := hS.2
  have hub : YELLOW_0.isUpperBounded R :=
    ⟨YELLOW_0.sup R.carrier R, (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 R.carrier).1).1,
      (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 R.carrier).1).2.1⟩
  intro X hXsub
  exact th24 hS hub hXsub (YELLOW_0.th17 hc hP.2.2 _).2

/-- Mizar `YELLOW12:25`: In a lower-bounded sup-Semilattice R, if ex_sup_of (sup_op R).:X, then
    sup_op R preserves_sup_of X. -/
theorem th25 {R : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice R)
    (_hlb : YELLOW_0.isLowerBounded R) {X : TarskiSet.{u}}
    (hXsub : X ⊆ (YELLOW_3.prodRelStr R R).carrier)
    (hexImg : YELLOW_0.exSupOf (RELAT_1.image (WAYBEL_2.sup_op R) X) R) :
    WAYBEL_0.preservesSupOf (YELLOW_3.prodRelStr R R) R (WAYBEL_2.sup_op R) X := by
  have hP := hS.2
  have hSup := hS.1
  intro hexX
  refine ⟨hexImg, ?_⟩
  have hS_img := YELLOW_0.def9 hexImg
  have hS_X := YELLOW_0.def9 hexX
  have hsupX_prod : YELLOW_0.sup X (YELLOW_3.prodRelStr R R) ∈ ZFMISC_1.product R.carrier R.carrier := hS_X.1
  obtain ⟨a, b, ha, hb, habEq⟩ := (ZFMISC_1.def2 R.carrier R.carrier _).mp hsupX_prod
  have hfn := WAYBEL_2.sup_op_isFunctionOf hSup
  have hfl := (FUNCT_2.functionOf_isFunction hfn).2
  have hdom : RELAT_1.dom (WAYBEL_2.sup_op R) = ZFMISC_1.product R.carrier R.carrier := by
    have hRne : R.carrier ≠ ∅ := fun h0 => not_mem_empty a (h0 ▸ ha)
    exact hfn.2.1 hRne
  have hjab := LATTICE3.posetJoin_spec hSup ha hb
  have happ_ab : FUNCT_1.apply (WAYBEL_2.sup_op R) (YELLOW_0.sup X (YELLOW_3.prodRelStr R R)) =
      LATTICE3.posetJoin R a b := by
    rw [habEq]; exact WAYBEL_2.sup_op_apply hSup ha hb
  rw [happ_ab]
  apply hP.2.2 _ _ hS_img.1 hjab.1
  · apply hS_img.2.2.1 _ hjab.1
    intro z _ hzImg
    obtain ⟨p, hpD, hpX, rfl⟩ := (mem_image_iff hfl).mp hzImg
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp (hdom ▸ hpD)
    rw [WAYBEL_2.sup_op_apply hSup hx hy]
    have hle_p := hS_X.2.1 _ (hXsub _ hpX) hpX
    rw [habEq] at hle_p
    have ⟨hxa, hyb⟩ := YELLOW_3.th11.mpr hle_p
    have hjxy := LATTICE3.posetJoin_spec hSup hx hy
    exact hjxy.2.2.2 _ hjab.1 (hP.2.1 x a _ hx ha hjab.1 hxa hjab.2.1)
      (hP.2.1 y b _ hy hb hjab.1 hyb hjab.2.2.1)
  · have hub_diag : LATTICE3.isSetLEThan (YELLOW_3.prodRelStr R R) X
        (TARSKI.pair (YELLOW_0.sup (RELAT_1.image (WAYBEL_2.sup_op R) X) R)
                     (YELLOW_0.sup (RELAT_1.image (WAYBEL_2.sup_op R) X) R)) := by
      intro p hpCar hpX
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp hpCar
      have hjxy := LATTICE3.posetJoin_spec hSup hx hy
      have hxyImg : LATTICE3.posetJoin R x y ∈ RELAT_1.image (WAYBEL_2.sup_op R) X :=
        (mem_image_iff hfl).mpr ⟨TARSKI.pair x y, hdom.symm ▸ hpCar, hpX, WAYBEL_2.sup_op_apply hSup hx hy⟩
      have hle_j : LATTICE3.posetJoin R x y ≤[R] YELLOW_0.sup (RELAT_1.image (WAYBEL_2.sup_op R) X) R :=
        hS_img.2.1 _ hjxy.1 hxyImg
      exact YELLOW_3.th11.mp
        ⟨hP.2.1 x _ _ hx hjxy.1 hS_img.1 hjxy.2.1 hle_j,
         hP.2.1 y _ _ hy hjxy.1 hS_img.1 hjxy.2.2.1 hle_j⟩
    have hle_diag := hS_X.2.2.1 _ (ZFMISC_1.th87.mpr ⟨hS_img.1, hS_img.1⟩) hub_diag
    rw [habEq] at hle_diag
    have ⟨ha_le, hb_le⟩ := YELLOW_3.th11.mpr hle_diag
    exact hjab.2.2.2 _ hS_img.1 ha_le hb_le

/-- Registration: For a complete sup-Semilattice R, sup_op R is sups-preserving. -/
theorem sup_op_isSupsPreserving {R : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice R)
    (hc : LATTICE3.isCompletePoset R) :
    WAYBEL_0.isSupsPreserving (YELLOW_3.prodRelStr R R) R (WAYBEL_2.sup_op R) := by
  have hP := hS.2
  have hlb : YELLOW_0.isLowerBounded R :=
    ⟨YELLOW_0.inf R.carrier R, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 R.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 R.carrier).2).2.1⟩
  intro X hXsub
  exact th25 hS hlb hXsub (YELLOW_0.th17 hc hP.2.2 _).1

/-- Mizar `YELLOW12:26`: If subrelstr A is meet-inheriting in a Semilattice N, then A is filtered. -/
theorem th26 {N : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSemilattice N)
    {A : TarskiSet.{u}} (_hAsub : A ⊆ N.carrier)
    (hmi : YELLOW_0.isMeetInheriting N (YELLOW_0.subrelstr N A)) :
    WAYBEL_0.isFiltered N A := by
  have hP := hS.2
  intro x y hx hy hxA hyA
  have hm := LATTICE3.posetMeet_spec hS.1 hx hy
  have hex : YELLOW_0.exInfOf (TARSKI.upair x y) N :=
    ((YELLOW_0.th31 hP.2.2 hm.1 (TARSKI.upair x y)).mpr
      ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
       fun d hd hdl => hm.2.2.2 d hd (hdl x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hdl y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).2
  have hinfEq : YELLOW_0.inf (TARSKI.upair x y) N = LATTICE3.posetMeet N x y :=
    ((YELLOW_0.th31 hP.2.2 hm.1 (TARSKI.upair x y)).mpr
      ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
       fun d hd hdl => hm.2.2.2 d hd (hdl x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hdl y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).1.symm
  have hmA : LATTICE3.posetMeet N x y ∈ A := by
    have := hmi x y hxA hyA hex
    rw [hinfEq] at this; exact this
  exact ⟨LATTICE3.posetMeet N x y, hm.1, hmA, hm.2.1, hm.2.2.1⟩

/-- Mizar `YELLOW12:27`: If subrelstr A is join-inheriting in a sup-Semilattice N, then A is directed. -/
theorem th27 {N : ORDERS_2.RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice N)
    {A : TarskiSet.{u}} (_hAsub : A ⊆ N.carrier)
    (hji : YELLOW_0.isJoinInheriting N (YELLOW_0.subrelstr N A)) :
    WAYBEL_0.isDirected N A := by
  have hP := hS.2
  intro x y hx hy hxA hyA
  have hj := LATTICE3.posetJoin_spec hS.1 hx hy
  have hex : YELLOW_0.exSupOf (TARSKI.upair x y) N :=
    ((YELLOW_0.th30 hP.2.2 hj.1 (TARSKI.upair x y)).mpr
      ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
       fun d hd hdu => hj.2.2.2 d hd (hdu x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hdu y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).2
  have hsupEq : YELLOW_0.sup (TARSKI.upair x y) N = LATTICE3.posetJoin N x y :=
    ((YELLOW_0.th30 hP.2.2 hj.1 (TARSKI.upair x y)).mpr
      ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
       fun d hd hdu => hj.2.2.2 d hd (hdu x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hdu y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).1.symm
  have hjA : LATTICE3.posetJoin N x y ∈ A := by
    have := hji x y hxA hyA hex
    rw [hsupEq] at this; exact this
  exact ⟨LATTICE3.posetJoin N x y, hj.1, hjA, hj.2.1, hj.2.2.1⟩

/-- Mizar `YELLOW12:28`: If A is_coarser_than uparrow J in transitive N, then uparrow A ⊆ uparrow J. -/
theorem th28 {N : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive N)
    {A J : TarskiSet.{u}} (hco : YELLOW_4.isCoarserThan N A (WAYBEL_0.uparrow N J)) :
    WAYBEL_0.uparrow N A ⊆ WAYBEL_0.uparrow N J := by
  intro x hx
  have hxN : x ∈ N.carrier := ((AXIOMS.sep_iff _ _ x).mp hx).1
  obtain ⟨a, haN, hax, haA⟩ := (WAYBEL_0.def16 hxN).mp hx
  obtain ⟨b, hbN, hbJ, hba⟩ := hco a haN haA
  obtain ⟨j, hjN, hjb, hjJ⟩ := (WAYBEL_0.def16 hbN).mp hbJ
  exact (WAYBEL_0.def16 hxN).mpr ⟨j, hjN, ht j b x hjN hbN hxN hjb (ht b a x hbN haN hxN hba hax), hjJ⟩

/-- Mizar `YELLOW12:29`: If A is_finer_than downarrow J in transitive N, then downarrow A ⊆ downarrow J. -/
theorem th29 {N : ORDERS_2.RelStr.{u}} (ht : ORDERS_2.isTransitive N)
    {A J : TarskiSet.{u}} (hfi : YELLOW_4.isFinerThan N A (WAYBEL_0.downarrow N J)) :
    WAYBEL_0.downarrow N A ⊆ WAYBEL_0.downarrow N J := by
  intro x hx
  have hxN : x ∈ N.carrier := ((AXIOMS.sep_iff _ _ x).mp hx).1
  obtain ⟨a, haN, hxa, haA⟩ := (WAYBEL_0.def15 hxN).mp hx
  obtain ⟨b, hbN, hbJ, hab⟩ := hfi a haN haA
  obtain ⟨j, hjN, hbj, hjJ⟩ := (WAYBEL_0.def15 hbN).mp hbJ
  exact (WAYBEL_0.def15 hxN).mpr ⟨j, hjN, ht x a j hxN haN hjN hxa (ht a b j haN hbN hjN hab hbj), hjJ⟩

/-- Mizar `YELLOW12:30`: If x ∈ X, then uparrow x ⊆ uparrow X. -/
theorem th30 {N : ORDERS_2.RelStr.{u}} {x X : TarskiSet.{u}}
    (hx : x ∈ N.carrier) (hxX : x ∈ X) :
    WAYBEL_0.uparrowPt N x ⊆ WAYBEL_0.uparrow N X := by
  intro y hy
  have hyN : y ∈ N.carrier := ((AXIOMS.sep_iff _ _ y).mp hy).1
  exact (WAYBEL_0.def16 hyN).mpr ⟨x, hx, (WAYBEL_0.th18 hx hyN).mp hy, hxX⟩

/-- Mizar `YELLOW12:31`: If x ∈ X, then downarrow x ⊆ downarrow X. -/
theorem th31 {N : ORDERS_2.RelStr.{u}} {x X : TarskiSet.{u}}
    (hx : x ∈ N.carrier) (hxX : x ∈ X) :
    WAYBEL_0.downarrowPt N x ⊆ WAYBEL_0.downarrow N X := by
  intro y hy
  have hyN : y ∈ N.carrier := ((AXIOMS.sep_iff _ _ y).mp hy).1
  exact (WAYBEL_0.def15 hyN).mpr ⟨x, hx, (WAYBEL_0.th17 hx hyN).mp hy, hxX⟩

/-! ## Section 3: On Hausdorff Spaces (Th32–Th46) -/

/-- Mizar `YELLOW12:32`: Equal TopStructs have the same Bases. -/
theorem th32 {S T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (heq : S = T) (hB : CANTOR_1.isBasis S B) :
    CANTOR_1.isBasis T B := heq ▸ hB

/-- Mizar `YELLOW12:33`: Equal TopStructs have the same prebases. -/
theorem th33 {S T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (heq : S = T) (hB : CANTOR_1.isPrebasis S B) :
    CANTOR_1.isPrebasis T B := heq ▸ hB

/-- Mizar `YELLOW12:34` & Registration: Every Basis of a non-empty TopSpace is non-empty. -/
theorem th34 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {J : TarskiSet.{u}}
    (hJ : CANTOR_1.isBasis T J) :
    J ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hTne
  obtain ⟨Y, _, hYJ, hTeq⟩ := (CANTOR_1.def1 hJ.1).mp (hJ.2.2 T.carrier hT.1)
  obtain ⟨U, _, hUY⟩ := mem_union_iff.mp (hTeq ▸ hx)
  exact not_mem_empty U (h0 ▸ hYJ U hUY)

/-- Mizar `YELLOW12:35` & Registration: Every local Basis of a point x in a TopSpace is non-empty. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x J : TarskiSet.{u}} (hx : x ∈ T.carrier) (hJ : YELLOW_8.isBasisAt T x J) :
    J ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  obtain ⟨W, hWJ, _⟩ := YELLOW_8.th13 hJ (fun _ h => h) hx hT.1
  exact not_mem_empty W (h0 ▸ hWJ)

/-- Mizar `YELLOW12:36`: Continuity transfers across equal TopStructs. -/
theorem th36 {S1 T1 S2 T2 : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (h1 : S1 = T1) (h2 : S2 = T2) (hfg : f = g) (hcont : PRE_TOPC.isContinuous S1 S2 f) :
    PRE_TOPC.isContinuous T1 T2 g := by
  subst h1; subst h2; subst hfg; exact hcont

/-- Mizar `YELLOW12:37`: id (T.carrier) = {p ∈ [:T, T:] | pr1(p) = pr2(p)}. -/
theorem th37 (T : PRE_TOPC.TopStruct.{u}) :
    RELAT_1.id T.carrier =
      AXIOMS.sep (BORSUK_1.prodTop T T).carrier (fun p =>
        FUNCT_1.apply (FUNCT_3.pr1 T.carrier T.carrier) p =
        FUNCT_1.apply (FUNCT_3.pr2 T.carrier T.carrier) p) := by
  apply subset_antisymm
  · intro p hp
    have hpProd : p ∈ ZFMISC_1.product T.carrier T.carrier := id_sub_product T.carrier p hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hpProd
    have hxy : x = y := ((RELAT_1.def10 T.carrier x y).mp hp).2
    subst hxy
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hpProd, ?_⟩
    have h1 : FUNCT_1.apply (FUNCT_3.pr1 T.carrier T.carrier) (TARSKI.pair x x) = x := FUNCT_3.def4 hx hx
    have h2 : FUNCT_1.apply (FUNCT_3.pr2 T.carrier T.carrier) (TARSKI.pair x x) = x := FUNCT_3.def5 hx hx
    rw [h1, h2]
  · intro p hp
    obtain ⟨hpProd, heq⟩ := (AXIOMS.sep_iff _ _ p).mp hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp hpProd
    have h1 : FUNCT_1.apply (FUNCT_3.pr1 T.carrier T.carrier) (TARSKI.pair x y) = x := FUNCT_3.def4 hx hy
    have h2 : FUNCT_1.apply (FUNCT_3.pr2 T.carrier T.carrier) (TARSKI.pair x y) = y := FUNCT_3.def5 hx hy
    rw [h1, h2] at heq
    exact (RELAT_1.def10 T.carrier x y).mpr ⟨hx, heq⟩

/-- Mizar `YELLOW12:38`: delta (T.carrier) is a continuous Function of T, [:T, T:]. -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (FUNCT_3.delta T.carrier) T.carrier (BORSUK_1.prodTop T T).carrier ∧
    PRE_TOPC.isContinuous T (BORSUK_1.prodTop T T) (FUNCT_3.delta T.carrier) := by
  have hfn : FUNCT_2.isFunctionOf (FUNCT_3.delta T.carrier) T.carrier (BORSUK_1.prodTop T T).carrier :=
    FUNCT_3.delta_isFunctionOf T.carrier
  have hPne : (BORSUK_1.prodTop T T).carrier ≠ ∅ := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hTne
    exact fun h0 => not_mem_empty (TARSKI.pair x x) (h0 ▸ ZFMISC_1.th87.mpr ⟨hx, hx⟩)
  refine ⟨hfn, (TOPS_2.th43 hfn (fun h0 => absurd h0 hPne)).mpr fun G hGsub hGop => ?_⟩
  obtain ⟨AA, _, hAAeq, hAArect⟩ := (BORSUK_1.th5 hT hT hGsub).mp hGop
  let U := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun W =>
    ∃ X1 Y1, X1 ⊆ T.carrier ∧ Y1 ⊆ T.carrier ∧
      ZFMISC_1.product X1 Y1 ∈ AA ∧ PRE_TOPC.isOpen T X1 ∧ PRE_TOPC.isOpen T Y1 ∧ W = X1 ∩ Y1)
  have hUsubTop : U ⊆ T.topology := fun W hW => by
    obtain ⟨X1, Y1, hX1, hY1, _, hX1op, hY1op, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hW).2
    exact hT.2.2 X1 Y1 hX1 hY1 hX1op hY1op
  have hPreEq : RELAT_1.invimage (FUNCT_3.delta T.carrier) G = TARSKI.union U := by
    apply subset_antisymm
    · intro x hx
      have ⟨hxD, happ⟩ := (mem_invimage_iff (FUNCT_3.delta_isFunction T.carrier).2).mp hx
      have hxT : x ∈ T.carrier := FUNCT_3.delta_dom T.carrier ▸ hxD
      rw [FUNCT_3.def6 hxT] at happ
      rcases mem_union_iff.mp (hAAeq ▸ happ) with ⟨E, hxxE, hEAA⟩
      obtain ⟨X1, Y1, hX1, hY1, rfl, hX1op, hY1op⟩ := hAArect E hEAA
      have ⟨hxX1, hxY1⟩ := ZFMISC_1.th87.mp hxxE
      refine mem_union_iff.mpr ⟨X1 ∩ Y1, (XBOOLE_0.def4 _ _ _).mpr ⟨hxX1, hxY1⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun z hz => hX1 z ((XBOOLE_0.def4 _ _ _).mp hz).1),
          X1, Y1, hX1, hY1, hEAA, hX1op, hY1op, rfl⟩⟩
    · intro x hx
      rcases mem_union_iff.mp hx with ⟨W, hxW, hWU⟩
      obtain ⟨X1, Y1, hX1, _, hEAA, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWU).2
      have ⟨hxX1, hxY1⟩ := (XBOOLE_0.def4 _ _ _).mp hxW
      have hxT : x ∈ T.carrier := hX1 x hxX1
      refine (mem_invimage_iff (FUNCT_3.delta_isFunction T.carrier).2).mpr
        ⟨(FUNCT_3.delta_dom T.carrier).symm ▸ hxT, ?_⟩
      rw [FUNCT_3.def6 hxT, hAAeq]
      exact mem_union_iff.mpr ⟨ZFMISC_1.product X1 Y1, ZFMISC_1.th87.mpr ⟨hxX1, hxY1⟩, hEAA⟩
  rw [hPreEq]
  exact hT.2.1 U (fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1) hUsubTop

/-- Mizar `YELLOW12:39`: pr1(S, T) is a continuous Function of [:S, T:], S. -/
theorem th39 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (FUNCT_3.pr1 S.carrier T.carrier) (BORSUK_1.prodTop S T).carrier S.carrier ∧
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S T) S (FUNCT_3.pr1 S.carrier T.carrier) := by
  have hfn : FUNCT_2.isFunctionOf (FUNCT_3.pr1 S.carrier T.carrier) (BORSUK_1.prodTop S T).carrier S.carrier :=
    FUNCT_3.pr1_isFunctionOf S.carrier T.carrier
  refine ⟨hfn, (TOPS_2.th43 hfn (fun h0 => absurd h0 hSne)).mpr fun G hGsub hGop => ?_⟩
  have hPreEq : RELAT_1.invimage (FUNCT_3.pr1 S.carrier T.carrier) G = ZFMISC_1.product G T.carrier := by
    apply subset_antisymm
    · intro p hp
      have ⟨hpD, happ⟩ := (mem_invimage_iff (FUNCT_3.pr1_isFunction S.carrier T.carrier).2).mp hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp (FUNCT_3.pr1_dom S.carrier T.carrier ▸ hpD)
      have h1 : FUNCT_1.apply (FUNCT_3.pr1 S.carrier T.carrier) (TARSKI.pair x y) = x := FUNCT_3.def4 hx hy
      rw [h1] at happ
      exact ZFMISC_1.th87.mpr ⟨happ, hy⟩
    · intro p hp
      obtain ⟨x, y, hxG, hyT, rfl⟩ := (ZFMISC_1.def2 G T.carrier p).mp hp
      have hxS := hGsub x hxG
      refine (mem_invimage_iff (FUNCT_3.pr1_isFunction S.carrier T.carrier).2).mpr
        ⟨(FUNCT_3.pr1_dom S.carrier T.carrier).symm ▸ ZFMISC_1.th87.mpr ⟨hxS, hyT⟩, ?_⟩
      have h1 : FUNCT_1.apply (FUNCT_3.pr1 S.carrier T.carrier) (TARSKI.pair x y) = x := FUNCT_3.def4 hxS hyT
      rw [h1]; exact hxG
  rw [hPreEq]
  exact BORSUK_1.th6 hS hT hGop hT.1

/-- Mizar `YELLOW12:40`: pr2(S, T) is a continuous Function of [:S, T:], T. -/
theorem th40 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (FUNCT_3.pr2 S.carrier T.carrier) (BORSUK_1.prodTop S T).carrier T.carrier ∧
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S T) T (FUNCT_3.pr2 S.carrier T.carrier) := by
  have hfn : FUNCT_2.isFunctionOf (FUNCT_3.pr2 S.carrier T.carrier) (BORSUK_1.prodTop S T).carrier T.carrier :=
    FUNCT_3.pr2_isFunctionOf S.carrier T.carrier
  refine ⟨hfn, (TOPS_2.th43 hfn (fun h0 => absurd h0 hTne)).mpr fun G hGsub hGop => ?_⟩
  have hPreEq : RELAT_1.invimage (FUNCT_3.pr2 S.carrier T.carrier) G = ZFMISC_1.product S.carrier G := by
    apply subset_antisymm
    · intro p hp
      have ⟨hpD, happ⟩ := (mem_invimage_iff (FUNCT_3.pr2_isFunction S.carrier T.carrier).2).mp hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S.carrier T.carrier p).mp (FUNCT_3.pr2_dom S.carrier T.carrier ▸ hpD)
      have h2 : FUNCT_1.apply (FUNCT_3.pr2 S.carrier T.carrier) (TARSKI.pair x y) = y := FUNCT_3.def5 hx hy
      rw [h2] at happ
      exact ZFMISC_1.th87.mpr ⟨hx, happ⟩
    · intro p hp
      obtain ⟨x, y, hxS, hyG, rfl⟩ := (ZFMISC_1.def2 S.carrier G p).mp hp
      have hyT := hGsub y hyG
      refine (mem_invimage_iff (FUNCT_3.pr2_isFunction S.carrier T.carrier).2).mpr
        ⟨(FUNCT_3.pr2_dom S.carrier T.carrier).symm ▸ ZFMISC_1.th87.mpr ⟨hxS, hyT⟩, ?_⟩
      have h2 : FUNCT_1.apply (FUNCT_3.pr2 S.carrier T.carrier) (TARSKI.pair x y) = y := FUNCT_3.def5 hxS hyT
      rw [h2]; exact hyG
  rw [hPreEq]
  exact BORSUK_1.th6 hS hT hS.1 hGop

/-- Mizar `YELLOW12:41`: If f : T → S and g : T → R are continuous, then <:f, g:> : T → [:S, R:] is continuous. -/
theorem th41 {T S R : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hS : PRE_TOPC.isTopSpace S) (hR : PRE_TOPC.isTopSpace R)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hffn : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hfcont : PRE_TOPC.isContinuous T S f)
    (hgfn : FUNCT_2.isFunctionOf g T.carrier R.carrier) (hgcont : PRE_TOPC.isContinuous T R g) :
    FUNCT_2.isFunctionOf (FUNCT_3.complex f g) T.carrier (BORSUK_1.prodTop S R).carrier ∧
    PRE_TOPC.isContinuous T (BORSUK_1.prodTop S R) (FUNCT_3.complex f g) := by
  have hfdom : RELAT_1.dom f = T.carrier := hffn.2.1 hSne
  have hgdom : RELAT_1.dom g = T.carrier := hgfn.2.1 hRne
  have hcdom : RELAT_1.dom (FUNCT_3.complex f g) = T.carrier := by
    rw [FUNCT_3.complex_dom, hfdom, hgdom]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1) (fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩)
  have hcrng : RELAT_1.rng (FUNCT_3.complex f g) ⊆ (BORSUK_1.prodTop S R).carrier := by
    intro y hy
    obtain ⟨x, hxD, rfl⟩ := (FUNCT_1.def3 (FUNCT_3.complex_isFunction f g).2).mp hy
    rw [FUNCT_3.def7 hxD]
    have hxT : x ∈ T.carrier := hcdom ▸ hxD
    have hfx : FUNCT_1.apply f x ∈ S.carrier :=
      FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hffn.1.1.2).mpr ⟨x, hfdom.symm ▸ hxT, rfl⟩)
    have hgx : FUNCT_1.apply g x ∈ R.carrier :=
      FUNCT_2.functionOf_rng_sub hgfn _ ((FUNCT_1.def3 hgfn.1.1.2).mpr ⟨x, hgdom.symm ▸ hxT, rfl⟩)
    exact ZFMISC_1.th87.mpr ⟨hfx, hgx⟩
  have hcfn : FUNCT_2.isFunctionOf (FUNCT_3.complex f g) T.carrier (BORSUK_1.prodTop S R).carrier :=
    FUNCT_2.functionOf_of (FUNCT_3.complex_isFunction f g) hcdom hcrng
  have hPne : (BORSUK_1.prodTop S R).carrier ≠ ∅ := by
    obtain ⟨s, hs⟩ := XBOOLE_0.th7 hSne
    obtain ⟨r, hr⟩ := XBOOLE_0.th7 hRne
    exact fun h0 => not_mem_empty (TARSKI.pair s r) (h0 ▸ ZFMISC_1.th87.mpr ⟨hs, hr⟩)
  refine ⟨hcfn, (TOPS_2.th43 hcfn (fun h0 => absurd h0 hPne)).mpr fun G hGsub hGop => ?_⟩
  obtain ⟨AA, _, hAAeq, hAArect⟩ := (BORSUK_1.th5 hS hR hGsub).mp hGop
  let U := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun W =>
    ∃ X1 Y1, X1 ⊆ S.carrier ∧ Y1 ⊆ R.carrier ∧
      ZFMISC_1.product X1 Y1 ∈ AA ∧ PRE_TOPC.isOpen S X1 ∧ PRE_TOPC.isOpen R Y1 ∧
      W = RELAT_1.invimage f X1 ∩ RELAT_1.invimage g Y1)
  have hUsubTop : U ⊆ T.topology := fun W hW => by
    obtain ⟨X1, Y1, hX1, hY1, _, hX1op, hY1op, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hW).2
    have h1op := (TOPS_2.th43 hffn (fun h0 => absurd h0 hSne)).mp hfcont X1 hX1 hX1op
    have h2op := (TOPS_2.th43 hgfn (fun h0 => absurd h0 hRne)).mp hgcont Y1 hY1 hY1op
    exact hT.2.2 _ _ (fun x hx => hfdom ▸ ((mem_invimage_iff hffn.1.1.2).mp hx).1)
      (fun x hx => hgdom ▸ ((mem_invimage_iff hgfn.1.1.2).mp hx).1) h1op h2op
  have hPreEq : RELAT_1.invimage (FUNCT_3.complex f g) G = TARSKI.union U := by
    apply subset_antisymm
    · intro x hx
      have ⟨hxD, happ⟩ := (mem_invimage_iff (FUNCT_3.complex_isFunction f g).2).mp hx
      have hxT : x ∈ T.carrier := hcdom ▸ hxD
      rw [FUNCT_3.def7 hxD] at happ
      rcases mem_union_iff.mp (hAAeq ▸ happ) with ⟨E, hfgE, hEAA⟩
      obtain ⟨X1, Y1, hX1, hY1, rfl, hX1op, hY1op⟩ := hAArect E hEAA
      have ⟨hfx, hgx⟩ := ZFMISC_1.th87.mp hfgE
      refine mem_union_iff.mpr ⟨RELAT_1.invimage f X1 ∩ RELAT_1.invimage g Y1,
        (XBOOLE_0.def4 _ _ _).mpr ⟨(mem_invimage_iff hffn.1.1.2).mpr ⟨hfdom.symm ▸ hxT, hfx⟩,
          (mem_invimage_iff hgfn.1.1.2).mpr ⟨hgdom.symm ▸ hxT, hgx⟩⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun z hz => hfdom ▸ ((mem_invimage_iff hffn.1.1.2).mp ((XBOOLE_0.def4 _ _ _).mp hz).1).1),
          X1, Y1, hX1, hY1, hEAA, hX1op, hY1op, rfl⟩⟩
    · intro x hx
      rcases mem_union_iff.mp hx with ⟨W, hxW, hWU⟩
      obtain ⟨X1, Y1, _, _, hEAA, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWU).2
      have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hxW
      have ⟨hxDf, hfx⟩ := (mem_invimage_iff hffn.1.1.2).mp hx1
      have ⟨_, hgx⟩ := (mem_invimage_iff hgfn.1.1.2).mp hx2
      have hxD : x ∈ RELAT_1.dom (FUNCT_3.complex f g) := hcdom.symm ▸ (hfdom ▸ hxDf)
      refine (mem_invimage_iff (FUNCT_3.complex_isFunction f g).2).mpr ⟨hxD, ?_⟩
      rw [FUNCT_3.def7 hxD, hAAeq]
      exact mem_union_iff.mpr ⟨ZFMISC_1.product X1 Y1, ZFMISC_1.th87.mpr ⟨hfx, hgx⟩, hEAA⟩
  rw [hPreEq]
  exact hT.2.1 U (fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1) hUsubTop

/-- Mizar `YELLOW12:42`: <:pr2(S, T), pr1(S, T):> is a continuous Function of [:S, T:], [:T, S:]. -/
theorem th42 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (FUNCT_3.complex (FUNCT_3.pr2 S.carrier T.carrier) (FUNCT_3.pr1 S.carrier T.carrier))
      (BORSUK_1.prodTop S T).carrier (BORSUK_1.prodTop T S).carrier ∧
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S T) (BORSUK_1.prodTop T S)
      (FUNCT_3.complex (FUNCT_3.pr2 S.carrier T.carrier) (FUNCT_3.pr1 S.carrier T.carrier)) := by
  have hP := BORSUK_1.prodTop_isTopSpace hS hT
  have ⟨h2fn, h2c⟩ := th40 hS hT hTne
  have ⟨h1fn, h1c⟩ := th39 hS hT hSne
  exact th41 hP hT hS hTne hSne h2fn h2c h1fn h1c

/-- Mizar `YELLOW12:43`: <:pr2(S, T), pr1(S, T):> is a homeomorphism [:S, T:] → [:T, S:]. -/
theorem th43 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    TOPS_2.isHomeomorphism (BORSUK_1.prodTop S T) (BORSUK_1.prodTop T S)
      (FUNCT_3.complex (FUNCT_3.pr2 S.carrier T.carrier) (FUNCT_3.pr1 S.carrier T.carrier)) := by
  have ⟨hfn, hcont⟩ := th42 hS hT hSne hTne
  have ⟨_, hinvcont⟩ := th42 hT hS hTne hSne
  refine ⟨hfn, (th4 S.carrier T.carrier).1, (th4 S.carrier T.carrier).2, th7 S.carrier T.carrier, hcont, ?_⟩
  rw [th8 S.carrier T.carrier]; exact hinvcont

/-- Mizar `YELLOW12:44`: [:S, T:] and [:T, S:] are homeomorphic. -/
theorem th44 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, TOPS_2.isHomeomorphism (BORSUK_1.prodTop S T) (BORSUK_1.prodTop T S) f :=
  ⟨FUNCT_3.complex (FUNCT_3.pr2 S.carrier T.carrier) (FUNCT_3.pr1 S.carrier T.carrier),
   th43 hS hT hSne hTne⟩

/-- Mizar `YELLOW12:45`: For Hausdorff T and continuous f, g : S → T,
    {p ∈ S | f.p ≠ g.p} is open and {p ∈ S | f.p = g.p} is closed. -/
theorem th45 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S)
    (_hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hffn : FUNCT_2.isFunctionOf f S.carrier T.carrier) (hfcont : PRE_TOPC.isContinuous S T f)
    (hgfn : FUNCT_2.isFunctionOf g S.carrier T.carrier) (hgcont : PRE_TOPC.isContinuous S T g) :
    PRE_TOPC.isOpen S (AXIOMS.sep S.carrier (fun p => FUNCT_1.apply f p ≠ FUNCT_1.apply g p)) ∧
    PRE_TOPC.isClosed S (AXIOMS.sep S.carrier (fun p => FUNCT_1.apply f p = FUNCT_1.apply g p)) := by
  have hfdom : RELAT_1.dom f = S.carrier := hffn.2.1 hTne
  have hgdom : RELAT_1.dom g = S.carrier := hgfn.2.1 hTne
  let Xneq := AXIOMS.sep S.carrier (fun p => FUNCT_1.apply f p ≠ FUNCT_1.apply g p)
  let Xeq := AXIOMS.sep S.carrier (fun p => FUNCT_1.apply f p = FUNCT_1.apply g p)
  have hOpen : PRE_TOPC.isOpen S Xneq := by
    let U := AXIOMS.sep (ZFMISC_1.bool S.carrier) (fun W =>
      ∃ G1 G2, G1 ⊆ T.carrier ∧ G2 ⊆ T.carrier ∧ PRE_TOPC.isOpen T G1 ∧ PRE_TOPC.isOpen T G2 ∧
        XBOOLE_0.misses G1 G2 ∧ W = RELAT_1.invimage f G1 ∩ RELAT_1.invimage g G2)
    have hUsubTop : U ⊆ S.topology := fun W hW => by
      obtain ⟨G1, G2, hG1, hG2, hG1op, hG2op, _, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hW).2
      have h1op := (TOPS_2.th43 hffn (fun h0 => absurd h0 hTne)).mp hfcont G1 hG1 hG1op
      have h2op := (TOPS_2.th43 hgfn (fun h0 => absurd h0 hTne)).mp hgcont G2 hG2 hG2op
      exact hS.2.2 _ _ (fun x hx => hfdom ▸ ((mem_invimage_iff hffn.1.1.2).mp hx).1)
        (fun x hx => hgdom ▸ ((mem_invimage_iff hgfn.1.1.2).mp hx).1) h1op h2op
    have hEq : Xneq = TARSKI.union U := by
      apply subset_antisymm
      · intro p hp
        obtain ⟨hpS, hne⟩ := (AXIOMS.sep_iff _ _ p).mp hp
        have hfp : FUNCT_1.apply f p ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hffn.1.1.2).mpr ⟨p, hfdom.symm ▸ hpS, rfl⟩)
        have hgp : FUNCT_1.apply g p ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hgfn _ ((FUNCT_1.def3 hgfn.1.1.2).mpr ⟨p, hgdom.symm ▸ hpS, rfl⟩)
        obtain ⟨G1, G2, hG1, hG2, hG1op, hG2op, hfpG1, hgpG2, hmiss⟩ := hT2 _ _ (Or.inr ⟨fun he => he ⟨_, hfp⟩, hfp⟩) (Or.inr ⟨fun he => he ⟨_, hgp⟩, hgp⟩) hne
        refine mem_union_iff.mpr ⟨RELAT_1.invimage f G1 ∩ RELAT_1.invimage g G2,
          (XBOOLE_0.def4 _ _ _).mpr ⟨(mem_invimage_iff hffn.1.1.2).mpr ⟨hfdom.symm ▸ hpS, hfpG1⟩,
            (mem_invimage_iff hgfn.1.1.2).mpr ⟨hgdom.symm ▸ hpS, hgpG2⟩⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun z hz => hfdom ▸ ((mem_invimage_iff hffn.1.1.2).mp ((XBOOLE_0.def4 _ _ _).mp hz).1).1),
            G1, G2, hG1, hG2, hG1op, hG2op, hmiss, rfl⟩⟩
      · intro p hp
        rcases mem_union_iff.mp hp with ⟨W, hpW, hWU⟩
        obtain ⟨G1, G2, _, _, _, _, hmiss, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hWU).2
        have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ _).mp hpW
        have ⟨hpDf, hfpG1⟩ := (mem_invimage_iff hffn.1.1.2).mp hp1
        have ⟨_, hgpG2⟩ := (mem_invimage_iff hgfn.1.1.2).mp hp2
        refine (AXIOMS.sep_iff _ _ p).mpr ⟨hfdom ▸ hpDf, fun heq => ?_⟩
        exact not_mem_empty (FUNCT_1.apply f p) (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hfpG1, heq ▸ hgpG2⟩)
    rw [hEq]
    exact hS.2.1 U (fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1) hUsubTop
  have hCompl : S.carrier \ Xeq = Xneq := subset_antisymm
    (fun p hp => by
      rcases (XBOOLE_0.def5 _ _ _).mp hp with ⟨hpS, hnp⟩
      exact (AXIOMS.sep_iff _ _ p).mpr ⟨hpS, fun heq => hnp ((AXIOMS.sep_iff _ _ p).mpr ⟨hpS, heq⟩)⟩)
    (fun p hp => by
      rcases (AXIOMS.sep_iff _ _ p).mp hp with ⟨hpS, hne⟩
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hpS, fun heq => hne ((AXIOMS.sep_iff _ _ p).mp heq).2⟩)
  exact ⟨hOpen, by change PRE_TOPC.isOpen S (S.carrier \ Xeq); rw [hCompl]; exact hOpen⟩

/-- Mizar `YELLOW12:46`: T is Hausdorff iff id (T.carrier) is closed in [:T, T:]. -/
theorem th46 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT2 T ↔ PRE_TOPC.isClosed (BORSUK_1.prodTop T T) (RELAT_1.id T.carrier) := by
  constructor
  · intro hT2
    have hP := BORSUK_1.prodTop_isTopSpace hT hT
    have ⟨h1fn, h1c⟩ := th39 hT hT hTne
    have ⟨h2fn, h2c⟩ := th40 hT hT hTne
    have hcl := (th45 hP hT hT2 hTne h1fn h1c h2fn h2c).2
    rwa [← th37 T] at hcl
  · intro hCl p q hpPt hqPt hne
    have hp : p ∈ T.carrier := hpPt.elim (fun h => absurd (subset_antisymm (fun x hx => absurd ⟨x, hx⟩ h.1) (fun _ h0 => absurd h0 (not_mem_empty _))) hTne) (fun h => h.2)
    have hq : q ∈ T.carrier := hqPt.elim (fun h => absurd (subset_antisymm (fun x hx => absurd ⟨x, hx⟩ h.1) (fun _ h0 => absurd h0 (not_mem_empty _))) hTne) (fun h => h.2)
    have hOpen : PRE_TOPC.isOpen (BORSUK_1.prodTop T T)
        ((BORSUK_1.prodTop T T).carrier \ RELAT_1.id T.carrier) := hCl
    have hSub : (BORSUK_1.prodTop T T).carrier \ RELAT_1.id T.carrier ⊆ (BORSUK_1.prodTop T T).carrier :=
      fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
    obtain ⟨AA, _, hAAeq, hAArect⟩ := (BORSUK_1.th5 hT hT hSub).mp hOpen
    have hpqIn : TARSKI.pair p q ∈ (BORSUK_1.prodTop T T).carrier \ RELAT_1.id T.carrier :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hp, hq⟩,
        fun h => hne ((RELAT_1.def10 T.carrier p q).mp h).2⟩
    rcases mem_union_iff.mp (hAAeq ▸ hpqIn) with ⟨E, hpqE, hEAA⟩
    obtain ⟨G1, G2, hG1, hG2, rfl, hG1op, hG2op⟩ := hAArect E hEAA
    have ⟨hpG1, hqG2⟩ := ZFMISC_1.th87.mp hpqE
    refine ⟨G1, G2, hG1, hG2, hG1op, hG2op, hpG1, hqG2, ?_⟩
    apply subset_antisymm
    · intro x hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxG1, hxG2⟩
      have hxxIn : TARSKI.pair x x ∈ (BORSUK_1.prodTop T T).carrier \ RELAT_1.id T.carrier :=
        hAAeq.symm ▸ mem_union_iff.mpr ⟨ZFMISC_1.product G1 G2, ZFMISC_1.th87.mpr ⟨hxG1, hxG2⟩, hEAA⟩
      exact absurd ((RELAT_1.def10 T.carrier x x).mpr ⟨hG1 x hxG1, rfl⟩)
        ((XBOOLE_0.def5 _ _ _).mp hxxIn).2
    · intro _ h; exact absurd h (not_mem_empty _)

/-! ## Section 4: Refinements of Product Topologies (Th47–Th50) -/

/-- Registration: Existence of a strict Refinement of S and T. -/
theorem exists_strict_Refinement (S T : PRE_TOPC.TopStruct.{u}) :
    ∃ R : PRE_TOPC.TopStruct.{u}, YELLOW_9.isRefinement S T R :=
  YELLOW_9.exists_Refinement S T

/-- Registration: Existence of a non-empty Refinement when S is non-empty. -/
theorem exists_nonempty_Refinement {S T : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ R : PRE_TOPC.TopStruct.{u}, YELLOW_9.isRefinement S T R ∧ R.carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨R, hR⟩ := YELLOW_9.exists_Refinement S T
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hSne
  exact ⟨R, hR, fun h0 => not_mem_empty x (h0 ▸ (hR.2.1.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)))⟩

/-- Mizar `YELLOW12:47`: R is Refinement of S, T iff its TopStruct is. -/
theorem th47 (R S T : PRE_TOPC.TopStruct.{u}) :
    YELLOW_9.isRefinement S T R ↔ YELLOW_9.isRefinement S T R := Iff.rfl

/-- Mizar `YELLOW12:48`: For S1, S2 with equal carriers and T1, T2 with equal carriers,
    {[:U1, V1:] ∩ [:U2, V2:] | U1 open in S1, U2 open in S2, V1 open in T1, V2 open in T2}
    is a Basis of any Refinement R of [:S1, T1:] and [:S2, T2:]. -/
private theorem top_isBasis (T : PRE_TOPC.TopStruct.{u}) :
    CANTOR_1.isBasis T T.topology :=
  ⟨T.topology_family, fun _ h => h, fun V hV =>
    (CANTOR_1.def1 T.topology_family).mpr ⟨TARSKI.singleton V,
      fun W hW => T.topology_family W ((TARSKI.def1 V W).mp hW ▸ hV),
      fun W hW => (TARSKI.def1 V W).mp hW ▸ hV,
      subset_antisymm
        (fun x hx => mem_union_iff.mpr ⟨V, hx, (TARSKI.def1 V V).mpr rfl⟩)
        (fun x hx => by obtain ⟨W, hxW, hW⟩ := mem_union_iff.mp hx; exact (TARSKI.def1 V W).mp hW ▸ hxW)⟩⟩

private theorem ref_inter_basis {T1 T2 R : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (hCar : T1.carrier = T2.carrier) (hRef : YELLOW_9.isRefinement T1 T2 R) :
    CANTOR_1.isBasis R
      (AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
        ∃ O1 O2, PRE_TOPC.isOpen T1 O1 ∧ PRE_TOPC.isOpen T2 O2 ∧ W = O1 ∩ O2)) := by
  have h59 := YELLOW_9.th59 h1 h2 hRef (top_isBasis T1) (top_isBasis T2)
  have hCarR : R.carrier = T1.carrier := by
    rw [hRef.2.1, ← hCar]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id)
      (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  let B := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
    ∃ O1 O2, PRE_TOPC.isOpen T1 O1 ∧ PRE_TOPC.isOpen T2 O2 ∧ W = O1 ∩ O2)
  have hBsub : T1.topology ∪ T2.topology ∪ SETFAM_1.familyIntersection T1.topology T2.topology ⊆ B := by
    intro W hW
    have hWbool : W ∈ ZFMISC_1.bool R.carrier := h59.1 W hW
    rcases (XBOOLE_0.def3 _ _ _).mp hW with h12 | hI
    · rcases (XBOOLE_0.def3 _ _ _).mp h12 with hW1 | hW2
      · have hWsub1 := mem_bool_iff.mp (T1.topology_family W hW1)
        refine (AXIOMS.sep_iff _ _ W).mpr ⟨hWbool, W, T2.carrier, hW1, h2.1,
          subset_antisymm (fun z hz => (XBOOLE_0.def4 _ _ _).mpr ⟨hz, hCar ▸ hWsub1 z hz⟩)
            (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1)⟩
      · have hWsub2 := mem_bool_iff.mp (T2.topology_family W hW2)
        refine (AXIOMS.sep_iff _ _ W).mpr ⟨hWbool, T1.carrier, W, h1.1, hW2,
          subset_antisymm (fun z hz => (XBOOLE_0.def4 _ _ _).mpr ⟨hCar.symm ▸ hWsub2 z hz, hz⟩)
            (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2)⟩
    · obtain ⟨O1, O2, hO1, hO2, rfl⟩ := (SETFAM_1.def5 T1.topology T2.topology W).mp hI
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hWbool, O1, O2, hO1, hO2, rfl⟩
  have ⟨hE1, hE2⟩ := YELLOW_9.th57 hCar hRef
  have hBbool : B ⊆ ZFMISC_1.bool R.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hBtop : B ⊆ R.topology := fun W hW => by
    obtain ⟨O1, O2, hO1, hO2, rfl⟩ := ((AXIOMS.sep_iff _ _ W).mp hW).2
    have h1op := hE1.2.2 O1 hO1
    have h2op := hE2.2.2 O2 hO2
    exact hRef.1.2.2 O1 O2 (mem_bool_iff.mp (R.topology_family O1 h1op))
      (mem_bool_iff.mp (R.topology_family O2 h2op)) h1op h2op
  refine ⟨hBbool, hBtop, fun V hV => ?_⟩
  obtain ⟨Y, hYbool, hY59, hVeq⟩ := (CANTOR_1.def1 h59.1).mp (h59.2.2 V hV)
  exact (CANTOR_1.def1 hBbool).mpr ⟨Y, hYbool, fun W hW => hBsub W (hY59 W hW), hVeq⟩

theorem th48 {S1 S2 T1 T2 R : PRE_TOPC.TopStruct.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hS : S1.carrier = S2.carrier) (hT : T1.carrier = T2.carrier)
    (hRef : YELLOW_9.isRefinement (BORSUK_1.prodTop S1 T1) (BORSUK_1.prodTop S2 T2) R) :
    CANTOR_1.isBasis R
      (AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
        ∃ U1 U2 V1 V2, U1 ⊆ S1.carrier ∧ U2 ⊆ S2.carrier ∧ V1 ⊆ T1.carrier ∧ V2 ⊆ T2.carrier ∧
          PRE_TOPC.isOpen S1 U1 ∧ PRE_TOPC.isOpen S2 U2 ∧
          PRE_TOPC.isOpen T1 V1 ∧ PRE_TOPC.isOpen T2 V2 ∧
          W = ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2)) := by
  have hCarP : (BORSUK_1.prodTop S1 T1).carrier = (BORSUK_1.prodTop S2 T2).carrier := by
    change ZFMISC_1.product S1.carrier T1.carrier = ZFMISC_1.product S2.carrier T2.carrier
    rw [hS, hT]
  have hCarR : R.carrier = ZFMISC_1.product S1.carrier T1.carrier := by
    rw [hRef.2.1, ← hCarP]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id)
      (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  let B := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
    ∃ U1 U2 V1 V2, U1 ⊆ S1.carrier ∧ U2 ⊆ S2.carrier ∧ V1 ⊆ T1.carrier ∧ V2 ⊆ T2.carrier ∧
      PRE_TOPC.isOpen S1 U1 ∧ PRE_TOPC.isOpen S2 U2 ∧
      PRE_TOPC.isOpen T1 V1 ∧ PRE_TOPC.isOpen T2 V2 ∧
      W = ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2)
  have hBbool : B ⊆ ZFMISC_1.bool R.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have ⟨hExt1, hExt2⟩ := YELLOW_9.th57 hCarP hRef
  have hBtop : B ⊆ R.topology := fun W hW => by
    obtain ⟨U1, U2, V1, V2, hU1, hU2, hV1, hV2, hU1op, hU2op, hV1op, hV2op, rfl⟩ :=
      ((AXIOMS.sep_iff _ _ W).mp hW).2
    have hP1op : PRE_TOPC.isOpen R (ZFMISC_1.product U1 V1) :=
      hExt1.2.2 _ (BORSUK_1.th6 hS1 hT1 hU1op hV1op)
    have hP2op : PRE_TOPC.isOpen R (ZFMISC_1.product U2 V2) :=
      hExt2.2.2 _ (BORSUK_1.th6 hS2 hT2 hU2op hV2op)
    exact hRef.1.2.2 _ _ (mem_bool_iff.mp (R.topology_family _ hP1op))
      (mem_bool_iff.mp (R.topology_family _ hP2op)) hP1op hP2op
  -- Use YELLOW_9.th59 or show directly: every open set in R is a union of elements of B.
  -- Since (BORSUK_1.prodTop S1 T1).topology ∪ (BORSUK_1.prodTop S2 T2).topology is a prebasis of R,
  -- every open set in R is a union of finite intersections of sets from T1_prod ∪ T2_prod,
  -- i.e. sets of the form O1 ∩ O2 with O1 open in [:S1,T1:] and O2 open in [:S2,T2:].
  -- And O1 is a union of open rectangles [:U1, V1:] and O2 is a union of [:U2, V2:],
  -- so O1 ∩ O2 is a union of [:U1, V1:] ∩ [:U2, V2:] ∈ B!
  have hP1 := BORSUK_1.prodTop_isTopSpace hS1 hT1
  have hP2 := BORSUK_1.prodTop_isTopSpace hS2 hT2
  have hB12 : CANTOR_1.isBasis R
      (AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
        ∃ O1 O2, PRE_TOPC.isOpen (BORSUK_1.prodTop S1 T1) O1 ∧
          PRE_TOPC.isOpen (BORSUK_1.prodTop S2 T2) O2 ∧ W = O1 ∩ O2)) :=
    ref_inter_basis hP1 hP2 hCarP hRef
  refine ⟨hBbool, hBtop, fun V hVop => ?_⟩
  obtain ⟨Y, _, hYB12, hVeq⟩ := (CANTOR_1.def1 hB12.1).mp (hB12.2.2 V hVop)
  let Z := AXIOMS.sep B (fun W => W ⊆ V)
  refine (CANTOR_1.def1 hBbool).mpr ⟨Z, fun W hW => hBbool W ((AXIOMS.sep_iff _ _ W).mp hW).1,
    fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, ?_⟩
  apply subset_antisymm
  · intro p hpV
    rcases mem_union_iff.mp (hVeq ▸ hpV) with ⟨O, hpO, hOY⟩
    obtain ⟨O1, O2, hO1op, hO2op, rfl⟩ := ((AXIOMS.sep_iff _ _ O).mp (hYB12 O hOY)).2
    have ⟨hpO1, hpO2⟩ := (XBOOLE_0.def4 _ _ _).mp hpO
    have hO1sub := mem_bool_iff.mp ((BORSUK_1.prodTop S1 T1).topology_family O1 hO1op)
    have hO2sub := mem_bool_iff.mp ((BORSUK_1.prodTop S2 T2).topology_family O2 hO2op)
    obtain ⟨A1, _, hA1eq, hA1r⟩ := (BORSUK_1.th5 hS1 hT1 hO1sub).mp hO1op
    obtain ⟨A2, _, hA2eq, hA2r⟩ := (BORSUK_1.th5 hS2 hT2 hO2sub).mp hO2op
    rcases mem_union_iff.mp (hA1eq ▸ hpO1) with ⟨E1, hpE1, hE1A⟩
    rcases mem_union_iff.mp (hA2eq ▸ hpO2) with ⟨E2, hpE2, hE2A⟩
    obtain ⟨U1, V1, hU1, hV1, rfl, hU1op, hV1op⟩ := hA1r E1 hE1A
    obtain ⟨U2, V2, hU2, hV2, rfl, hU2op, hV2op⟩ := hA2r E2 hE2A
    let W := ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2
    have hWsubR : W ⊆ R.carrier := fun q hq => by
      rw [hCarR]
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 U1 V1 q).mp ((XBOOLE_0.def4 _ _ _).mp hq).1
      exact ZFMISC_1.th87.mpr ⟨hU1 a ha, hV1 b hb⟩
    have hWB : W ∈ B :=
      (AXIOMS.sep_iff _ _ W).mpr ⟨mem_bool_iff.mpr hWsubR,
        U1, U2, V1, V2, hU1, hU2, hV1, hV2, hU1op, hU2op, hV1op, hV2op, rfl⟩
    have hWsubV : W ⊆ V := fun q hq => by
      rcases (XBOOLE_0.def4 _ _ _).mp hq with ⟨hq1, hq2⟩
      rw [hVeq]
      exact mem_union_iff.mpr ⟨O1 ∩ O2, (XBOOLE_0.def4 _ _ _).mpr
        ⟨hA1eq.symm ▸ mem_union_iff.mpr ⟨_, hq1, hE1A⟩,
         hA2eq.symm ▸ mem_union_iff.mpr ⟨_, hq2, hE2A⟩⟩, hOY⟩
    exact mem_union_iff.mpr ⟨W, (XBOOLE_0.def4 _ _ _).mpr ⟨hpE1, hpE2⟩,
      (AXIOMS.sep_iff _ _ W).mpr ⟨hWB, hWsubV⟩⟩
  · intro p hp
    rcases mem_union_iff.mp hp with ⟨W, hpW, hWZ⟩
    exact ((AXIOMS.sep_iff _ _ W).mp hWZ).2 p hpW

/-- Mizar `YELLOW12:49`: [:R1, R2:] and R have the same carrier and topology. -/
theorem th49 {S1 S2 T1 T2 R R1 R2 : PRE_TOPC.TopStruct.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hS : S1.carrier = S2.carrier) (hT : T1.carrier = T2.carrier)
    (hRef : YELLOW_9.isRefinement (BORSUK_1.prodTop S1 T1) (BORSUK_1.prodTop S2 T2) R)
    (hR1 : YELLOW_9.isRefinement S1 S2 R1) (hR2 : YELLOW_9.isRefinement T1 T2 R2) :
    (BORSUK_1.prodTop R1 R2).carrier = R.carrier ∧
    (BORSUK_1.prodTop R1 R2).topology = R.topology := by
  have hCarR1 : R1.carrier = S1.carrier := by
    rw [hR1.2.1, ← hS]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id)
      (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  have hCarR2 : R2.carrier = T1.carrier := by
    rw [hR2.2.1, ← hT]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id)
      (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  have hCarP : (BORSUK_1.prodTop S1 T1).carrier = (BORSUK_1.prodTop S2 T2).carrier := by
    change ZFMISC_1.product S1.carrier T1.carrier = ZFMISC_1.product S2.carrier T2.carrier
    rw [hS, hT]
  have hCarR : R.carrier = ZFMISC_1.product S1.carrier T1.carrier := by
    rw [hRef.2.1, ← hCarP]
    exact subset_antisymm (fun _ h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id)
      (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  have hCarEq : (BORSUK_1.prodTop R1 R2).carrier = R.carrier := by
    change ZFMISC_1.product R1.carrier R2.carrier = R.carrier
    rw [hCarR1, hCarR2, hCarR]
  refine ⟨hCarEq, ?_⟩
  let B := AXIOMS.sep (ZFMISC_1.bool R.carrier) (fun W =>
    ∃ U1 U2 V1 V2, U1 ⊆ S1.carrier ∧ U2 ⊆ S2.carrier ∧ V1 ⊆ T1.carrier ∧ V2 ⊆ T2.carrier ∧
      PRE_TOPC.isOpen S1 U1 ∧ PRE_TOPC.isOpen S2 U2 ∧
      PRE_TOPC.isOpen T1 V1 ∧ PRE_TOPC.isOpen T2 V2 ∧
      W = ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2)
  have hBR : CANTOR_1.isBasis R B := th48 hS1 hS2 hT1 hT2 hS hT hRef
  -- Show B is ALSO a Basis of [:R1, R2:]!
  have hPR1R2 := BORSUK_1.prodTop_isTopSpace hR1.1 hR2.1
  have hB1 := ref_inter_basis hS1 hS2 hS hR1
  have hB2 := ref_inter_basis hT1 hT2 hT hR2
  have ⟨hE11, hE12⟩ := YELLOW_9.th57 hS hR1
  have ⟨hE21, hE22⟩ := YELLOW_9.th57 hT hR2
  have hB_in_prod : B ⊆ (BORSUK_1.prodTop R1 R2).topology := fun W hW => by
    obtain ⟨U1, U2, V1, V2, hU1, hU2, hV1, hV2, hU1op, hU2op, hV1op, hV2op, rfl⟩ :=
      ((AXIOMS.sep_iff _ _ W).mp hW).2
    have hEq : ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2 =
        ZFMISC_1.product (U1 ∩ U2) (V1 ∩ V2) := subset_antisymm
      (fun p hp => by
        rcases (XBOOLE_0.def4 _ _ _).mp hp with ⟨hp1, hp2⟩
        obtain ⟨a, b, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 U1 V1 p).mp hp1
        have ⟨ha2, hb2⟩ := ZFMISC_1.th87.mp hp2
        exact ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨ha1, ha2⟩, (XBOOLE_0.def4 _ _ _).mpr ⟨hb1, hb2⟩⟩)
      (fun p hp => by
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        exact (XBOOLE_0.def4 _ _ _).mpr
          ⟨ZFMISC_1.th87.mpr ⟨((XBOOLE_0.def4 _ _ _).mp ha).1, ((XBOOLE_0.def4 _ _ _).mp hb).1⟩,
           ZFMISC_1.th87.mpr ⟨((XBOOLE_0.def4 _ _ _).mp ha).2, ((XBOOLE_0.def4 _ _ _).mp hb).2⟩⟩)
    rw [hEq]
    have hUop : PRE_TOPC.isOpen R1 (U1 ∩ U2) :=
      hR1.1.2.2 U1 U2 (hCarR1.symm ▸ hU1) (hCarR1.symm ▸ (hS ▸ hU2)) (hE11.2.2 U1 hU1op) (hE12.2.2 U2 hU2op)
    have hVop : PRE_TOPC.isOpen R2 (V1 ∩ V2) :=
      hR2.1.2.2 V1 V2 (hCarR2.symm ▸ hV1) (hCarR2.symm ▸ (hT ▸ hV2)) (hE21.2.2 V1 hV1op) (hE22.2.2 V2 hV2op)
    exact BORSUK_1.th6 hR1.1 hR2.1 hUop hVop
  have hB_prod : CANTOR_1.isBasis (BORSUK_1.prodTop R1 R2) B := by
    have hBbool : B ⊆ ZFMISC_1.bool (BORSUK_1.prodTop R1 R2).carrier := hCarEq.symm ▸ hBR.1
    refine ⟨hBbool, hB_in_prod, fun V hVop => ?_⟩
    have hVsub := mem_bool_iff.mp ((BORSUK_1.prodTop R1 R2).topology_family V hVop)
    obtain ⟨AA, _, hAAeq, hAArect⟩ := (BORSUK_1.th5 hR1.1 hR2.1 hVsub).mp hVop
    let Z := AXIOMS.sep B (fun W => W ⊆ V)
    refine (CANTOR_1.def1 hBbool).mpr ⟨Z, fun W hW => hBbool W ((AXIOMS.sep_iff _ _ W).mp hW).1,
      fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, ?_⟩
    apply subset_antisymm
    · intro p hpV
      rcases mem_union_iff.mp (hAAeq ▸ hpV) with ⟨E, hpE, hEAA⟩
      obtain ⟨U, V0, _, _, rfl, hUop, hV0op⟩ := hAArect E hEAA
      obtain ⟨a, b, haU, hbV0, rfl⟩ := (ZFMISC_1.def2 U V0 p).mp hpE
      obtain ⟨Y1, _, hY1B, hUeq⟩ := (CANTOR_1.def1 hB1.1).mp (hB1.2.2 U hUop)
      obtain ⟨Y2, _, hY2B, hV0eq⟩ := (CANTOR_1.def1 hB2.1).mp (hB2.2.2 V0 hV0op)
      rcases mem_union_iff.mp (hUeq ▸ haU) with ⟨UU, haUU, hUUY1⟩
      rcases mem_union_iff.mp (hV0eq ▸ hbV0) with ⟨VV, hbVV, hVVY2⟩
      obtain ⟨U1, U2, hU1op, hU2op, rfl⟩ := ((AXIOMS.sep_iff _ _ UU).mp (hY1B UU hUUY1)).2
      obtain ⟨V1, V2, hV1op, hV2op, rfl⟩ := ((AXIOMS.sep_iff _ _ VV).mp (hY2B VV hVVY2)).2
      have hU1 := mem_bool_iff.mp (S1.topology_family U1 hU1op)
      have hU2 := mem_bool_iff.mp (S2.topology_family U2 hU2op)
      have hV1 := mem_bool_iff.mp (T1.topology_family V1 hV1op)
      have hV2 := mem_bool_iff.mp (T2.topology_family V2 hV2op)
      let W := ZFMISC_1.product U1 V1 ∩ ZFMISC_1.product U2 V2
      have hWsubR : W ⊆ R.carrier := fun q hq => by
        rw [hCarR]
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 U1 V1 q).mp ((XBOOLE_0.def4 _ _ _).mp hq).1
        exact ZFMISC_1.th87.mpr ⟨hU1 x hx, hV1 y hy⟩
      have hWB : W ∈ B := (AXIOMS.sep_iff _ _ W).mpr
        ⟨mem_bool_iff.mpr hWsubR, U1, U2, V1, V2, hU1, hU2, hV1, hV2, hU1op, hU2op, hV1op, hV2op, rfl⟩
      have hWsubV : W ⊆ V := fun q hq => by
        rcases (XBOOLE_0.def4 _ _ _).mp hq with ⟨hq1, hq2⟩
        obtain ⟨x, y, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 U1 V1 q).mp hq1
        have ⟨hx2, hy2⟩ := ZFMISC_1.th87.mp hq2
        have hxU : x ∈ U := hUeq.symm ▸ mem_union_iff.mpr ⟨U1 ∩ U2, (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩, hUUY1⟩
        have hyV0 : y ∈ V0 := hV0eq.symm ▸ mem_union_iff.mpr ⟨V1 ∩ V2, (XBOOLE_0.def4 _ _ _).mpr ⟨hy1, hy2⟩, hVVY2⟩
        rw [hAAeq]; exact mem_union_iff.mpr ⟨ZFMISC_1.product U V0, ZFMISC_1.th87.mpr ⟨hxU, hyV0⟩, hEAA⟩
      have ⟨ha1, ha2⟩ := (XBOOLE_0.def4 _ _ _).mp haUU
      have ⟨hb1, hb2⟩ := (XBOOLE_0.def4 _ _ _).mp hbVV
      exact mem_union_iff.mpr ⟨W, (XBOOLE_0.def4 _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨ha1, hb1⟩, ZFMISC_1.th87.mpr ⟨ha2, hb2⟩⟩,
        (AXIOMS.sep_iff _ _ W).mpr ⟨hWB, hWsubV⟩⟩
    · intro p hp
      rcases mem_union_iff.mp hp with ⟨W, hpW, hWZ⟩
      exact ((AXIOMS.sep_iff _ _ W).mp hWZ).2 p hpW
  exact YELLOW_9.th25 hPR1R2 hRef.1 hCarEq hB_prod hBR

/-- Mizar `YELLOW12:50`: [:R1, R2:] is a Refinement of [:S1, T1:] and [:S2, T2:]. -/
theorem th50 {S1 S2 T1 T2 R1 R2 : PRE_TOPC.TopStruct.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hS : S1.carrier = S2.carrier) (hT : T1.carrier = T2.carrier)
    (hR1 : YELLOW_9.isRefinement S1 S2 R1) (hR2 : YELLOW_9.isRefinement T1 T2 R2) :
    YELLOW_9.isRefinement (BORSUK_1.prodTop S1 T1) (BORSUK_1.prodTop S2 T2)
      (BORSUK_1.prodTop R1 R2) := by
  obtain ⟨R, hRef⟩ := YELLOW_9.exists_Refinement (BORSUK_1.prodTop S1 T1) (BORSUK_1.prodTop S2 T2)
  have ⟨hCar, hTop⟩ := th49 hS1 hS2 hT1 hT2 hS hT hRef hR1 hR2
  have hEq : BORSUK_1.prodTop R1 R2 = R := by
    cases hP : BORSUK_1.prodTop R1 R2 with | mk s1 t1 f1 =>
    cases R with | mk s2 t2 f2 =>
    cases s1 with | mk c1 =>
    cases s2 with | mk c2 =>
    rw [hP] at hCar hTop
    simp only at hCar hTop
    subst hCar; subst hTop; rfl
  rw [hEq]; exact hRef

end YELLOW12
