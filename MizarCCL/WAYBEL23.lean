module

public import MizarCCL.WAYBEL16
public import MizarCCL.WAYBEL13
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_0
public import MizarCCL.LATTICE3
public import MizarCCL.ORDERS_3
public import MizarCCL.ORDERS_2
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_2
public import MizarCCL.PRE_TOPC
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.WELLORD1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS

/-!
# WAYBEL23: Bases of Continuous Lattices

1-to-1 Lean 4 translation of Mizar MML article `WAYBEL23`
(Robert Milewski, 1998, *Bases of Continuous Lattices*).

Contains:
- Preliminaries: `lm1`, `th1`–`th14`
- Relational subsets: `isMeetClosed`, `isJoinClosed`, `isInfsClosed`, `isSupsClosed`,
  cluster registrations, `th15`–`th41`
- Bases of continuous lattices: `weight`, `isSecondCountable`, `isCLBasis`,
  `isWithBottom`, `isWithTop`, cluster registrations, `lm2`–`lm3`, `th42`–`th50`
- Maps `supMap`, `idsMap`, `baseMap`, cluster registrations, `th51`–`th69`
- Algebraic characterization and topological weight: `lm4`–`lm5`, `th70`–`th74`.
-/

@[expose] public section

namespace WAYBEL23

open AXIOMS
open ORDERS_2

-- =========================================================================
-- Local helpers
-- =========================================================================

private theorem mem_Ids_iff {L : RelStr.{u}} {I : TarskiSet.{u}} :
    I ∈ WAYBEL_0.Ids L ↔ I ⊆ L.carrier ∧ WAYBEL_0.isIdeal L I := by
  unfold WAYBEL_0.Ids
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]

private theorem subrelstr_le_iff {L : RelStr.{u}} {S x y : TarskiSet.{u}}
    (hx : x ∈ S) (hy : y ∈ S) :
    ORDERS_2.le (YELLOW_0.subrelstr L S) x y ↔ ORDERS_2.le L x y := by
  change TARSKI.pair x y ∈ WELLORD1.restrict2 L.InternalRel S ↔ TARSKI.pair x y ∈ L.InternalRel
  unfold WELLORD1.restrict2
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩

private theorem full_subrelstr_le_iff {L S : RelStr.{u}}
    (hfull : YELLOW_0.isFull L S) {x y : TarskiSet.{u}}
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    ORDERS_2.le S x y ↔ ORDERS_2.le L x y := by
  change TARSKI.pair x y ∈ S.InternalRel ↔ TARSKI.pair x y ∈ L.InternalRel
  rw [hfull]
  unfold WELLORD1.restrict2
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩

private theorem isPoset_subrelstr {L : RelStr.{u}} {S : TarskiSet.{u}}
    (hS : S ⊆ L.carrier) (hP : ORDERS_2.isPoset L) :
    ORDERS_2.isPoset (YELLOW_0.subrelstr L S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (subrelstr_le_iff hx hx).mpr (hP.1 x (hS x hx))
  · intro x y z hx hy hz hxy hyz
    exact (subrelstr_le_iff hx hz).mpr
      (hP.2.1 x y z (hS x hx) (hS y hy) (hS z hz)
        ((subrelstr_le_iff hx hy).mp hxy) ((subrelstr_le_iff hy hz).mp hyz))
  · intro x y hx hy hxy hyx
    exact hP.2.2 x y (hS x hx) (hS y hy)
      ((subrelstr_le_iff hx hy).mp hxy) ((subrelstr_le_iff hy hx).mp hyx)

-- =========================================================================
-- Section 1: Preliminaries (Th1, Lm1, Th2–Th14)
-- =========================================================================

/-- `WAYBEL23:1` (`Th1`): For a non-empty poset `L` and `x ∈ L.carrier`,
`compactbelow x = waybelow x ∩ (CompactSublatt L).carrier`. -/
theorem th1 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_8.compactbelow L x = WAYBEL_3.waybelow L x ∩ (WAYBEL_8.CompactSublatt L).carrier := by
  apply TARSKI.extensionality; intro y
  rw [XBOOLE_0.def4]
  unfold WAYBEL_8.compactbelow WAYBEL_3.waybelow WAYBEL_8.CompactSublatt
  dsimp only [YELLOW_0.subrelstr]
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
  change (y ∈ L.carrier ∧ ORDERS_2.le L y x ∧ WAYBEL_3.isCompact L y) ↔
    (y ∈ L.carrier ∧ WAYBEL_3.isWayBelow L y x) ∧ (y ∈ L.carrier ∧ WAYBEL_3.isCompact L y)
  constructor
  · rintro ⟨hy, hyx, hyc⟩
    refine ⟨⟨hy, ?_⟩, ⟨hy, hyc⟩⟩
    exact WAYBEL_3.th2 hP.2.1 hy hy hy hx (hP.1 y hy) hyc hyx
  · rintro ⟨⟨hy, hywb⟩, ⟨_, hyc⟩⟩
    exact ⟨hy, WAYBEL_3.th1 hP.1 hP.2.2 hx hywb, hyc⟩

/-- Redefinition coherence: for `X ⊆ (InclPoset (Ids L)).carrier`, `union X ⊆ L.carrier`. -/
theorem union_Ids_subset {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hX : X ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    TARSKI.union X ⊆ L.carrier := by
  intro x hx
  obtain ⟨I, hxI, hIX⟩ := (TARSKI.def4 X x).mp hx
  exact (mem_Ids_iff.mp (hX I hIX)).1 x hxI

/-- `WAYBEL23:Lm1`: In `InclPoset X`, if `ex_sup_of Y, InclPoset X`, then `union Y ⊆ sup Y`. -/
theorem lm1 {X Y : TarskiSet.{u}}
    (hY : Y ⊆ (YELLOW_1.InclPoset X).carrier)
    (hex : YELLOW_0.exSupOf Y (YELLOW_1.InclPoset X)) :
    TARSKI.union Y ⊆ YELLOW_0.sup Y (YELLOW_1.InclPoset X) :=
  WAYBEL16.th17 hY hex

/-- `WAYBEL23:2` (`Th2`): `X ⊆ Y → finsups X ⊆ finsups Y`. -/
theorem th2 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    WAYBEL_0.finsups L X ⊆ WAYBEL_0.finsups L Y := by
  intro z hz
  unfold WAYBEL_0.finsups at hz ⊢
  obtain ⟨hzL, F, hFfin, hFX, hex, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, F, hFfin, XBOOLE_1.th1 hFX hXY, hex, rfl⟩

/-- `WAYBEL23:3` (`Th3`): For a `sups-inheriting` non-empty full `SubRelStr S` of a transitive
`RelStr L` and `X ⊆ S.carrier`, `finsups L X ⊆ finsups S X`. -/
theorem th3 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hsups : YELLOW_0.isSupsInheriting L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    WAYBEL_0.finsups L X ⊆ WAYBEL_0.finsups S X := by
  intro z hz
  unfold WAYBEL_0.finsups at hz ⊢
  obtain ⟨_, F, hFfin, hFX, hexL, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
  have hFS : F ⊆ S.carrier := XBOOLE_1.th1 hFX hX
  have hsupS_mem : YELLOW_0.sup F L ∈ S.carrier := hsups F hFS hexL
  have hLspec := YELLOW_0.def9 hexL
  have hexS : YELLOW_0.exSupOf F S := by
    have hubS0 : LATTICE3.isSetLEThan S F (YELLOW_0.sup F L) := fun b hbS hbF =>
      (full_subrelstr_le_iff hfull hbS hsupS_mem).mpr (hLspec.2.1 b (hsub.1 b hbS) hbF)
    have hlubS0 : ∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S F b →
        ORDERS_2.le S (YELLOW_0.sup F L) b := fun b hbS hubS =>
      (full_subrelstr_le_iff hfull hsupS_mem hbS).mpr
        (hLspec.2.2.1 b (hsub.1 b hbS) (fun c _ hcF =>
          (full_subrelstr_le_iff hfull (hFS c hcF) hbS).mp (hubS c (hFS c hcF) hcF)))
    refine ⟨YELLOW_0.sup F L, hsupS_mem, hubS0, hlubS0, fun c hcS hc_ub hc_lub => ?_⟩
    have hc_le : ORDERS_2.le L c (YELLOW_0.sup F L) :=
      (full_subrelstr_le_iff hfull hcS hsupS_mem).mp (hc_lub _ hsupS_mem hubS0)
    exact hLspec.2.2.2 c (hsub.1 c hcS)
      (fun u _ huF => (full_subrelstr_le_iff hfull (hFS u huF) hcS).mp (hc_ub u (hFS u huF) huF))
      (fun b hbL hubL => ht c _ b (hsub.1 c hcS) hLspec.1 hbL hc_le (hLspec.2.2.1 b hbL hubL))
  have heq : YELLOW_0.sup F S = YELLOW_0.sup F L := by
    refine ((YELLOW_0.def9 hexS).2.2.2 (YELLOW_0.sup F L) hsupS_mem ?_ ?_).symm
    · intro b hbS hbF
      exact (full_subrelstr_le_iff hfull hbS hsupS_mem).mpr (hLspec.2.1 b (hsub.1 b hbS) hbF)
    · intro b hbS hubS
      exact (full_subrelstr_le_iff hfull hsupS_mem hbS).mpr
        (hLspec.2.2.1 b (hsub.1 b hbS) (fun c _ hcF =>
          (full_subrelstr_le_iff hfull (hFS c hcF) hbS).mp (hubS c (hFS c hcF) hcF)))
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hsupS_mem, F, hFfin, hFX, hexS, heq.symm⟩

/-- `WAYBEL23:4` (unlabeled `Th4`): For complete transitive antisymmetric `L` and
`sups-inheriting` full `SubRelStr S`, `finsups L X = finsups S X`. -/
theorem th4 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hC : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hsups : YELLOW_0.isSupsInheriting L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    WAYBEL_0.finsups L X = WAYBEL_0.finsups S X := by
  apply TARSKI.extensionality; intro z
  constructor
  · exact th3 ht hsub hfull hsups hX z
  · intro hz
    unfold WAYBEL_0.finsups at hz ⊢
    obtain ⟨_, F, hFfin, hFX, hexS, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
    have hFS : F ⊆ S.carrier := XBOOLE_1.th1 hFX hX
    have hexL : YELLOW_0.exSupOf F L := (YELLOW_0.th17 hC ha F).1
    have hLspec := YELLOW_0.def9 hexL
    have hsupS_mem : YELLOW_0.sup F L ∈ S.carrier := hsups F hFS hexL
    have hSspec := YELLOW_0.def9 hexS
    have heq : YELLOW_0.sup F S = YELLOW_0.sup F L := by
      refine (hSspec.2.2.2 (YELLOW_0.sup F L) hsupS_mem ?_ ?_).symm
      · intro b hbS hbF
        exact (full_subrelstr_le_iff hfull hbS hsupS_mem).mpr (hLspec.2.1 b (hsub.1 b hbS) hbF)
      · intro b hbS hubS
        exact (full_subrelstr_le_iff hfull hsupS_mem hbS).mpr
          (hLspec.2.2.1 b (hsub.1 b hbS) (fun c _ hcF =>
            (full_subrelstr_le_iff hfull (hFS c hcF) hbS).mp (hubS c (hFS c hcF) hcF)))
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hsub.1 _ (heq.symm ▸ hsupS_mem), F, hFfin, hFX, hexL, heq⟩

/-- Helper: in a join-inheriting full `SubRelStr S` of a lower-bounded sup-semilattice `L`
containing `Bottom L`, every finite subset `F ⊆ S.carrier` has `exSupOf F L` and `sup F L ∈ S.carrier`. -/
private theorem finsup_in_joinInheriting {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hS_sup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    (hsub : YELLOW_0.isSubRelStr L S)
    (hjoin : YELLOW_0.isJoinInheriting L S) (hbot : YELLOW_0.Bottom L ∈ S.carrier)
    {F : TarskiSet.{u}} (hFfin : FINSET_1.isFinite F) (hFS : F ⊆ S.carrier) :
    YELLOW_0.exSupOf F L ∧ YELLOW_0.sup F L ∈ S.carrier := by
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  revert hFS
  refine FINSET_1.sch_Finite (A := F) (fun G => G ⊆ S.carrier →
    YELLOW_0.exSupOf G L ∧ YELLOW_0.sup G L ∈ S.carrier) hFfin ?_ ?_
  · intro _
    exact ⟨hbot_ex.1, hbot⟩
  · intro x B _ _ ih hsub'
    have hxS : x ∈ S.carrier := hsub' x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
    have hBS : B ⊆ S.carrier := fun b hb => hsub' b ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hb))
    obtain ⟨hexB, hsupB_S⟩ := ih hBS
    have hBspec := YELLOW_0.def9 hexB
    obtain ⟨j, hjL, hxj, hBj, hleast⟩ := hS_sup.2 x (YELLOW_0.sup B L) (hsub.1 x hxS) (hsub.1 _ hsupB_S)
    have hex_pair : YELLOW_0.exSupOf (TARSKI.upair x (YELLOW_0.sup B L)) L := (YELLOW_0.th15 hP.2.2 _).mpr <| by
      refine ⟨j, hjL, ?_, ?_⟩
      · intro u _ hu
        rcases (TARSKI.def2 x (YELLOW_0.sup B L) u).mp hu with rfl | rfl
        · exact hxj
        · exact hBj
      · intro w hw hub
        exact hleast w hw
          (hub x (hsub.1 x hxS) ((TARSKI.def2 x (YELLOW_0.sup B L) x).mpr (Or.inl rfl)))
          (hub (YELLOW_0.sup B L) (hsub.1 _ hsupB_S) ((TARSKI.def2 x (YELLOW_0.sup B L) _).mpr (Or.inr rfl)))
    have hj_eq : j = YELLOW_0.sup (TARSKI.upair x (YELLOW_0.sup B L)) L := by
      refine (YELLOW_0.def9 hex_pair).2.2.2 j hjL ?_ ?_
      · intro u _ hu
        rcases (TARSKI.def2 x (YELLOW_0.sup B L) u).mp hu with rfl | rfl
        · exact hxj
        · exact hBj
      · intro w hw hub
        exact hleast w hw
          (hub x (hsub.1 x hxS) ((TARSKI.def2 x (YELLOW_0.sup B L) x).mpr (Or.inl rfl)))
          (hub (YELLOW_0.sup B L) (hsub.1 _ hsupB_S) ((TARSKI.def2 x (YELLOW_0.sup B L) _).mpr (Or.inr rfl)))
    have hjS : j ∈ S.carrier := by rw [hj_eq]; exact hjoin x (YELLOW_0.sup B L) hxS hsupB_S hex_pair
    have hex_union : YELLOW_0.exSupOf (B ∪ TARSKI.singleton x) L := (YELLOW_0.th15 hP.2.2 _).mpr <| by
      refine ⟨j, hjL, ?_, ?_⟩
      · intro u huL hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with huB | hux
        · exact hP.2.1 u (YELLOW_0.sup B L) j huL (hsub.1 _ hsupB_S) hjL (hBspec.2.1 u huL huB) hBj
        · rw [(TARSKI.def1 x u).mp hux]; exact hxj
      · intro w hw hub
        apply hleast w hw
        · exact hub x (hsub.1 x hxS) ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        · exact hBspec.2.2.1 w hw (fun u huL huB => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl huB)))
    have hsup_eq : YELLOW_0.sup (B ∪ TARSKI.singleton x) L = j := by
      refine ((YELLOW_0.def9 hex_union).2.2.2 j hjL ?_ ?_).symm
      · intro u huL hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with huB | hux
        · exact hP.2.1 u (YELLOW_0.sup B L) j huL (hsub.1 _ hsupB_S) hjL (hBspec.2.1 u huL huB) hBj
        · rw [(TARSKI.def1 x u).mp hux]; exact hxj
      · intro w hw hub
        apply hleast w hw
        · exact hub x (hsub.1 x hxS) ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        · exact hBspec.2.2.1 w hw (fun u huL huB => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl huB)))
    exact ⟨hex_union, by rw [hsup_eq]; exact hjS⟩

/-- `WAYBEL23:5` (`Th5`): For a lower-bounded sup-semilattice `L` and join-inheriting full
`SubRelStr S` with `Bottom L ∈ S.carrier`, `finsups S X ⊆ finsups L X`. -/
theorem th5 {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS_sup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hjoin : YELLOW_0.isJoinInheriting L S) (hbot : YELLOW_0.Bottom L ∈ S.carrier)
    {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    WAYBEL_0.finsups S X ⊆ WAYBEL_0.finsups L X := by
  intro z hz
  unfold WAYBEL_0.finsups at hz ⊢
  obtain ⟨_, F, hFfin, hFX, hexS, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
  have hFS : F ⊆ S.carrier := XBOOLE_1.th1 hFX hX
  obtain ⟨hexL, hsupL_S⟩ := finsup_in_joinInheriting hP hS_sup hlb hsub hjoin hbot hFfin hFS
  have hLspec := YELLOW_0.def9 hexL
  have hSspec := YELLOW_0.def9 hexS
  have heq : YELLOW_0.sup F S = YELLOW_0.sup F L := by
    refine (hSspec.2.2.2 (YELLOW_0.sup F L) hsupL_S ?_ ?_).symm
    · intro b hbS hbF
      exact (full_subrelstr_le_iff hfull hbS hsupL_S).mpr (hLspec.2.1 b (hsub.1 b hbS) hbF)
    · intro b hbS hubS
      exact (full_subrelstr_le_iff hfull hsupL_S hbS).mpr
        (hLspec.2.2.1 b (hsub.1 b hbS) (fun c _ hcF =>
          (full_subrelstr_le_iff hfull (hFS c hcF) hbS).mp (hubS c (hFS c hcF) hcF)))
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hsub.1 _ (heq.symm ▸ hsupL_S), F, hFfin, hFX, hexL, heq⟩

/-- `WAYBEL23:6` (`Th6`): For a lower-bounded sup-semilattice `L` and `X ⊆ (InclPoset (Ids L)).carrier`,
`sup X (InclPoset (Ids L)) = downarrow L (finsups L (union X))`. -/
theorem th6 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L)
    {X : TarskiSet.{u}} (hX : X ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    YELLOW_0.sup X (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) =
      WAYBEL_0.downarrow L (WAYBEL_0.finsups L (TARSKI.union X)) := by
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  let D := WAYBEL_0.downarrow L (WAYBEL_0.finsups L (TARSKI.union X))
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := hS.1
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 hbot_ex.1).1
  have hbot_in_fs : YELLOW_0.Bottom L ∈ WAYBEL_0.finsups L (TARSKI.union X) :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hbot_mem, (∅ : TarskiSet.{u}), FINSET_1.empty_isFinite,
      fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), hbot_ex.1, rfl⟩
  have hD_sub : D ⊆ L.carrier := WAYBEL_0.downarrow_sub L _
  have hD_ne : D ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hmem : YELLOW_0.Bottom L ∈ D :=
      (WAYBEL_0.def15 hbot_mem).mpr ⟨YELLOW_0.Bottom L, hbot_mem, hP.1 _ hbot_mem, hbot_in_fs⟩
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  have hD_low : WAYBEL_0.isLower L D := by
    intro a b ha hb haD hba
    obtain ⟨c, hc, hac, hcfs⟩ := (WAYBEL_0.def15 ha).mp haD
    exact (WAYBEL_0.def15 hb).mpr ⟨c, hc, hP.2.1 b a c hb ha hc hba hac, hcfs⟩
  have hD_dir : WAYBEL_0.isDirected L D := by
    intro a b ha hb haD hbD
    obtain ⟨c1, hc1, hac1, hc1fs⟩ := (WAYBEL_0.def15 ha).mp haD
    obtain ⟨c2, hc2, hbc2, hc2fs⟩ := (WAYBEL_0.def15 hb).mp hbD
    obtain ⟨_, F1, hF1fin, hF1U, hex1, rfl⟩ := (AXIOMS.sep_iff _ _ c1).mp hc1fs
    obtain ⟨_, F2, hF2fin, hF2U, hex2, rfl⟩ := (AXIOMS.sep_iff _ _ c2).mp hc2fs
    have hF12fin : FINSET_1.isFinite (F1 ∪ F2) := FINSET_1.union_isFinite hF1fin hF2fin
    have hF12U : F1 ∪ F2 ⊆ TARSKI.union X := XBOOLE_1.th8 hF1U hF2U
    obtain ⟨j, hjL, hc1j, hc2j, hleast⟩ := hS.2 _ _ hc1 hc2
    have h1spec := YELLOW_0.def9 hex1
    have h2spec := YELLOW_0.def9 hex2
    have hex12 : YELLOW_0.exSupOf (F1 ∪ F2) L := (YELLOW_0.th15 hP.2.2 _).mpr <| by
      refine ⟨j, hjL, ?_, ?_⟩
      · intro u huL hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with hu1 | hu2
        · exact hP.2.1 u _ j huL hc1 hjL (h1spec.2.1 u huL hu1) hc1j
        · exact hP.2.1 u _ j huL hc2 hjL (h2spec.2.1 u huL hu2) hc2j
      · intro w hw hub
        exact hleast w hw
          (h1spec.2.2.1 w hw (fun u huL hu1 => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu1))))
          (h2spec.2.2.1 w hw (fun u huL hu2 => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hu2))))
    have hj_eq : j = YELLOW_0.sup (F1 ∪ F2) L := by
      refine (YELLOW_0.def9 hex12).2.2.2 j hjL ?_ ?_
      · intro u huL hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with hu1 | hu2
        · exact hP.2.1 u _ j huL hc1 hjL (h1spec.2.1 u huL hu1) hc1j
        · exact hP.2.1 u _ j huL hc2 hjL (h2spec.2.1 u huL hu2) hc2j
      · intro w hw hub
        exact hleast w hw
          (h1spec.2.2.1 w hw (fun u huL hu1 => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu1))))
          (h2spec.2.2.1 w hw (fun u huL hu2 => hub u huL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hu2))))
    have hj_fs : j ∈ WAYBEL_0.finsups L (TARSKI.union X) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hjL, F1 ∪ F2, hF12fin, hF12U, hex12, hj_eq⟩
    have hj_D : j ∈ D := (WAYBEL_0.def15 hjL).mpr ⟨j, hjL, hP.1 j hjL, hj_fs⟩
    exact ⟨j, hjL, hj_D, hP.2.1 a _ j ha hc1 hjL hac1 hc1j, hP.2.1 b _ j hb hc2 hjL hbc2 hc2j⟩
  have hD_in_IP : D ∈ IP.carrier := mem_Ids_iff.mpr ⟨hD_sub, ⟨hD_sub, hD_ne, hD_low, hD_dir⟩⟩
  have hD_ub : LATTICE3.isSetLEThan IP X D := by
    intro I hI hIX
    refine YELLOW_1.InclPoset_le.mpr ⟨hI, hD_in_IP, fun x hxI => ?_⟩
    have hxL : x ∈ L.carrier := (mem_Ids_iff.mp hI).1 x hxI
    have hxU : x ∈ TARSKI.union X := (TARSKI.def4 X x).mpr ⟨I, hxI, hIX⟩
    have hsing_ex := (YELLOW_0.th38 hP.1 hP.2.2 hxL).1
    have hsing_eq : x = YELLOW_0.sup (TARSKI.singleton x) L := (YELLOW_0.th39 hP.1 hP.2.2 hxL).1.symm
    have hx_fs : x ∈ WAYBEL_0.finsups L (TARSKI.union X) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hxL, TARSKI.singleton x, FINSET_1.singleton_isFinite x,
        fun u hu => by rw [(TARSKI.def1 x u).mp hu]; exact hxU, hsing_ex, hsing_eq⟩
    exact (WAYBEL_0.def15 hxL).mpr ⟨x, hxL, hP.1 x hxL, hx_fs⟩
  have hD_least : ∀ J, J ∈ IP.carrier → LATTICE3.isSetLEThan IP X J → ORDERS_2.le IP D J := by
    intro J hJ hJub
    refine YELLOW_1.InclPoset_le.mpr ⟨hD_in_IP, hJ, fun x hxD => ?_⟩
    have hJ_id := (mem_Ids_iff.mp hJ).2
    have hU_sub_J : TARSKI.union X ⊆ J := by
      intro z hz
      obtain ⟨I, hzI, hIX⟩ := (TARSKI.def4 X z).mp hz
      exact (YELLOW_1.InclPoset_le.mp (hJub I (hX I hIX) hIX)).2.2 z hzI
    have hxL : x ∈ L.carrier := hD_sub x hxD
    obtain ⟨y, hyL, hxy, hyfs⟩ := (WAYBEL_0.def15 hxL).mp hxD
    obtain ⟨_, F, hFfin, hFU, hexF, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hyfs
    have hFJ : F ⊆ J := XBOOLE_1.th1 hFU hU_sub_J
    have hF_ub_J : ∃ u, u ∈ L.carrier ∧ u ∈ J ∧ LATTICE3.isSetLEThan L F u := by
      revert hFJ
      refine FINSET_1.sch_Finite (A := F) (fun G => G ⊆ J →
        ∃ u, u ∈ L.carrier ∧ u ∈ J ∧ LATTICE3.isSetLEThan L G u) hFfin ?_ ?_
      · intro _
        obtain ⟨u0, hu0⟩ := XBOOLE_0.th7 hJ_id.2.1
        exact ⟨u0, hJ_id.1 u0 hu0, hu0, fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
      · intro a B _ _ ih hsub'
        have haJ : a ∈ J := hsub' a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
        have hBJ : B ⊆ J := fun b hb => hsub' b ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hb))
        obtain ⟨u, huL, huJ, hub⟩ := ih hBJ
        obtain ⟨v, hvL, hvJ, hav, huv⟩ := hJ_id.2.2.2 a u (hJ_id.1 a haJ) huL haJ huJ
        refine ⟨v, hvL, hvJ, fun w hwL hw => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hw with hwB | hwa
        · exact hP.2.1 w u v hwL huL hvL (hub w hwL hwB) huv
        · rw [(TARSKI.def1 a w).mp hwa]; exact hav
    obtain ⟨u, huL, huJ, hub⟩ := hF_ub_J
    have hsupF_le_u : ORDERS_2.le L (YELLOW_0.sup F L) u := (YELLOW_0.def9 hexF).2.2.1 u huL hub
    exact hJ_id.2.2.1 u x huL hxL huJ (hP.2.1 x (YELLOW_0.sup F L) u hxL hyL huL hxy hsupF_le_u)
  have hsup_ex : YELLOW_0.exSupOf X IP :=
    (YELLOW_0.th15 hIPP.2.2 X).mpr ⟨D, hD_in_IP, hD_ub, hD_least⟩
  exact ((YELLOW_0.def9 hsup_ex).2.2.2 D hD_in_IP hD_ub hD_least).symm

/-- `WAYBEL23:7` (`Th7`): For reflexive transitive `L` and `X ⊆ L.carrier`,
`downarrow (downarrow X) = downarrow X`. -/
theorem th7 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (X : TarskiSet.{u}) :
    WAYBEL_0.downarrow L (WAYBEL_0.downarrow L X) = WAYBEL_0.downarrow L X := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.downarrow_sub L _ x hx
    obtain ⟨y, hyL, hxy, hy⟩ := (WAYBEL_0.def15 hxL).mp hx
    obtain ⟨z, hzL, hyz, hzX⟩ := (WAYBEL_0.def15 hyL).mp hy
    exact (WAYBEL_0.def15 hxL).mpr ⟨z, hzL, ht x y z hxL hyL hzL hxy hyz, hzX⟩
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.downarrow_sub L _ x hx
    exact (WAYBEL_0.def15 hxL).mpr ⟨x, hxL, hr x hxL, hx⟩

/-- `WAYBEL23:8` (unlabeled `Th8`): `uparrow (uparrow X) = uparrow X`. -/
theorem th8 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (X : TarskiSet.{u}) :
    WAYBEL_0.uparrow L (WAYBEL_0.uparrow L X) = WAYBEL_0.uparrow L X := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.uparrow_sub L _ x hx
    obtain ⟨y, hyL, hyx, hy⟩ := (WAYBEL_0.def16 hxL).mp hx
    obtain ⟨z, hzL, hzy, hzX⟩ := (WAYBEL_0.def16 hyL).mp hy
    exact (WAYBEL_0.def16 hxL).mpr ⟨z, hzL, ht z y x hzL hyL hxL hzy hyx, hzX⟩
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.uparrow_sub L _ x hx
    exact (WAYBEL_0.def16 hxL).mpr ⟨x, hxL, hr x hxL, hx⟩

/-- `WAYBEL23:9` (unlabeled `Th9`): `downarrow (downarrowPt x) = downarrowPt x`. -/
theorem th9 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (x : TarskiSet.{u}) :
    WAYBEL_0.downarrow L (WAYBEL_0.downarrowPt L x) = WAYBEL_0.downarrowPt L x :=
  th7 hr ht (TARSKI.singleton x)

/-- `WAYBEL23:10` (unlabeled `Th10`): `uparrow (uparrowPt x) = uparrowPt x`. -/
theorem th10 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (x : TarskiSet.{u}) :
    WAYBEL_0.uparrow L (WAYBEL_0.uparrowPt L x) = WAYBEL_0.uparrowPt L x :=
  th8 hr ht (TARSKI.singleton x)

/-- `WAYBEL23:11` (`Th11`): For `SubRelStr S` of `L`, `downarrow S X ⊆ downarrow L X`. -/
theorem th11 {L S : RelStr.{u}} (hsub : YELLOW_0.isSubRelStr L S) (X : TarskiSet.{u}) :
    WAYBEL_0.downarrow S X ⊆ WAYBEL_0.downarrow L X := by
  intro x hx
  have hxS : x ∈ S.carrier := WAYBEL_0.downarrow_sub S X x hx
  obtain ⟨y, hyS, hxy, hyX⟩ := (WAYBEL_0.def15 hxS).mp hx
  exact (WAYBEL_0.def15 (hsub.1 x hxS)).mpr ⟨y, hsub.1 y hyS, hsub.2 _ hxy, hyX⟩

/-- `WAYBEL23:12` (`Th12`): For `SubRelStr S` of `L`, `uparrow S X ⊆ uparrow L X`. -/
theorem th12 {L S : RelStr.{u}} (hsub : YELLOW_0.isSubRelStr L S) (X : TarskiSet.{u}) :
    WAYBEL_0.uparrow S X ⊆ WAYBEL_0.uparrow L X := by
  intro x hx
  have hxS : x ∈ S.carrier := WAYBEL_0.uparrow_sub S X x hx
  obtain ⟨y, hyS, hyx, hyX⟩ := (WAYBEL_0.def16 hxS).mp hx
  exact (WAYBEL_0.def16 (hsub.1 x hxS)).mpr ⟨y, hsub.1 y hyS, hsub.2 _ hyx, hyX⟩

/-- `WAYBEL23:13` (unlabeled `Th13`): `downarrowPt S x ⊆ downarrowPt L x`. -/
theorem th13 {L S : RelStr.{u}} (hsub : YELLOW_0.isSubRelStr L S) (x : TarskiSet.{u}) :
    WAYBEL_0.downarrowPt S x ⊆ WAYBEL_0.downarrowPt L x :=
  th11 hsub (TARSKI.singleton x)

/-- `WAYBEL23:14` (unlabeled `Th14`): `uparrowPt S x ⊆ uparrowPt L x`. -/
theorem th14 {L S : RelStr.{u}} (hsub : YELLOW_0.isSubRelStr L S) (x : TarskiSet.{u}) :
    WAYBEL_0.uparrowPt S x ⊆ WAYBEL_0.uparrowPt L x :=
  th12 hsub (TARSKI.singleton x)

-- =========================================================================
-- Section 2: Relational Subsets (Def1–Def4, Clusters, Th15–Th41)
-- =========================================================================

/-- `WAYBEL23:def 1` (`Def1`): `S is meet-closed` means `subrelstr S is meet-inheriting`. -/
def isMeetClosed (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.isMeetInheriting L (YELLOW_0.subrelstr L S)

/-- `WAYBEL23:def 2` (`Def2`): `S is join-closed` means `subrelstr S is join-inheriting`. -/
def isJoinClosed (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.isJoinInheriting L (YELLOW_0.subrelstr L S)

/-- `WAYBEL23:def 3` (`Def3`): `S is infs-closed` means `subrelstr S is infs-inheriting`. -/
def isInfsClosed (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.isInfsInheriting L (YELLOW_0.subrelstr L S)

/-- `WAYBEL23:def 4` (`Def4`): `S is sups-closed` means `subrelstr S is sups-inheriting`. -/
def isSupsClosed (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.isSupsInheriting L (YELLOW_0.subrelstr L S)

/-- Cluster registration: `infs-closed → meet-closed`. -/
theorem reg_infsClosed_meetClosed {L : RelStr.{u}} {S : TarskiSet.{u}}
    (h : isInfsClosed L S) : isMeetClosed L S :=
  fun x y hx hy hex => h (TARSKI.upair x y)
    (fun u hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hx) (· ▸ hy)) hex

/-- Cluster registration: `sups-closed → join-closed`. -/
theorem reg_supsClosed_joinClosed {L : RelStr.{u}} {S : TarskiSet.{u}}
    (h : isSupsClosed L S) : isJoinClosed L S :=
  fun x y hx hy hex => h (TARSKI.upair x y)
    (fun u hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hx) (· ▸ hy)) hex

/-- Cluster registration (existence): `L.carrier` is `infs-closed`, `sups-closed`, non-empty. -/
theorem reg_exists_infsClosed_supsClosed {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ S, S ⊆ L.carrier ∧ isInfsClosed L S ∧ isSupsClosed L S ∧ S ≠ (∅ : TarskiSet.{u}) :=
  ⟨L.carrier, fun _ h => h, fun _ _ hex => (YELLOW_0.def10 hex).1,
    fun _ _ hex => (YELLOW_0.def9 hex).1, hLne⟩

/-- `WAYBEL23:15` (`Th15`): `S is meet-closed ↔ ∀ x y ∈ S, ex_inf_of {x,y} L → inf {x,y} L ∈ S`. -/
theorem th15 {L : RelStr.{u}} {S : TarskiSet.{u}} :
    isMeetClosed L S ↔
      ∀ x y, x ∈ S → y ∈ S → YELLOW_0.exInfOf (TARSKI.upair x y) L →
        YELLOW_0.inf (TARSKI.upair x y) L ∈ S :=
  Iff.rfl

/-- `WAYBEL23:16` (`Th16`): `S is join-closed ↔ ∀ x y ∈ S, ex_sup_of {x,y} L → sup {x,y} L ∈ S`. -/
theorem th16 {L : RelStr.{u}} {S : TarskiSet.{u}} :
    isJoinClosed L S ↔
      ∀ x y, x ∈ S → y ∈ S → YELLOW_0.exSupOf (TARSKI.upair x y) L →
        YELLOW_0.sup (TARSKI.upair x y) L ∈ S :=
  Iff.rfl

/-- `WAYBEL23:17` (unlabeled `Th17`): For antisymmetric `with_infima` `L`,
`S is meet-closed ↔ ∀ x y ∈ S, inf {x,y} L ∈ S`. -/
theorem th17 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) :
    isMeetClosed L S ↔ ∀ x y, x ∈ S → y ∈ S → YELLOW_0.inf (TARSKI.upair x y) L ∈ S := by
  constructor
  · intro h x y hx hy
    obtain ⟨z, hz, hzx, hzy, hmax⟩ := hI.2 x y (hS x hx) (hS y hy)
    have hex : YELLOW_0.exInfOf (TARSKI.upair x y) L := (YELLOW_0.th16 ha _).mpr
      ⟨z, hz, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hzx) (· ▸ hzy),
        fun w hw hlb => hmax w hw
          (hlb x (hS x hx) ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
          (hlb y (hS y hy) ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
    exact h x y hx hy hex
  · intro h x y hx hy _
    exact h x y hx hy

/-- `WAYBEL23:18` (`Th18`): For antisymmetric `with_suprema` `L`,
`S is join-closed ↔ ∀ x y ∈ S, sup {x,y} L ∈ S`. -/
theorem th18 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hSup : LATTICE3.withSuprema L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) :
    isJoinClosed L S ↔ ∀ x y, x ∈ S → y ∈ S → YELLOW_0.sup (TARSKI.upair x y) L ∈ S := by
  constructor
  · intro h x y hx hy
    obtain ⟨z, hz, hxz, hyz, hmin⟩ := hSup.2 x y (hS x hx) (hS y hy)
    have hex : YELLOW_0.exSupOf (TARSKI.upair x y) L := (YELLOW_0.th15 ha _).mpr
      ⟨z, hz, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hxz) (· ▸ hyz),
        fun w hw hub => hmin w hw
          (hub x (hS x hx) ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
          (hub y (hS y hy) ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
    exact h x y hx hy hex
  · intro h x y hx hy _
    exact h x y hx hy

/-- `WAYBEL23:19` (unlabeled `Th19`): `S is infs-closed ↔ ∀ X ⊆ S, ex_inf_of X L → inf X L ∈ S`. -/
theorem th19 {L : RelStr.{u}} {S : TarskiSet.{u}} :
    isInfsClosed L S ↔ ∀ X, X ⊆ S → YELLOW_0.exInfOf X L → YELLOW_0.inf X L ∈ S :=
  Iff.rfl

/-- `WAYBEL23:20` (unlabeled `Th20`): `S is sups-closed ↔ ∀ X ⊆ S, ex_sup_of X L → sup X L ∈ S`. -/
theorem th20 {L : RelStr.{u}} {S : TarskiSet.{u}} :
    isSupsClosed L S ↔ ∀ X, X ⊆ S → YELLOW_0.exSupOf X L → YELLOW_0.sup X L ∈ S :=
  Iff.rfl

/-- `WAYBEL23:21` (`Th21`): For `infs-closed` `S ⊆ L.carrier` and `X ⊆ S`,
`ex_inf_of X L → ex_inf_of X (subrelstr L S) ∧ inf X (subrelstr L S) = inf X L`. -/
theorem th21 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {S X : TarskiSet.{u}} (hS : S ⊆ L.carrier)
    (hinfs : isInfsClosed L S) (hXS : X ⊆ S) (hexL : YELLOW_0.exInfOf X L) :
    YELLOW_0.exInfOf X (YELLOW_0.subrelstr L S) ∧
      YELLOW_0.inf X (YELLOW_0.subrelstr L S) = YELLOW_0.inf X L := by
  have hinfS : YELLOW_0.inf X L ∈ S := hinfs X hXS hexL
  have hLspec := YELLOW_0.def10 hexL
  have hexS : YELLOW_0.exInfOf X (YELLOW_0.subrelstr L S) := by
    have hlbS0 : LATTICE3.isLEThan (YELLOW_0.subrelstr L S) (YELLOW_0.inf X L) X := fun b hbS hbX =>
      (subrelstr_le_iff hinfS hbS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    have hglbS0 : ∀ b, b ∈ (YELLOW_0.subrelstr L S).carrier →
        LATTICE3.isLEThan (YELLOW_0.subrelstr L S) b X →
        ORDERS_2.le (YELLOW_0.subrelstr L S) b (YELLOW_0.inf X L) := fun b hbS hlbS =>
      (subrelstr_le_iff hbS hinfS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff hbS (hXS c hcX)).mp (hlbS c (hXS c hcX) hcX)))
    refine ⟨YELLOW_0.inf X L, hinfS, hlbS0, hglbS0, fun c hcS hc_lb hc_glb => ?_⟩
    have hinf_le_c : ORDERS_2.le L (YELLOW_0.inf X L) c :=
      (subrelstr_le_iff hinfS hcS).mp (hc_glb _ hinfS hlbS0)
    exact hLspec.2.2.2 c (hS c hcS)
      (fun u _ huX => (subrelstr_le_iff hcS (hXS u huX)).mp (hc_lb u (hXS u huX) huX))
      (fun b hbL hlbL => ht b _ c hbL hLspec.1 (hS c hcS) (hLspec.2.2.1 b hbL hlbL) hinf_le_c)
  have heq : YELLOW_0.inf X (YELLOW_0.subrelstr L S) = YELLOW_0.inf X L := by
    refine ((YELLOW_0.def10 hexS).2.2.2 (YELLOW_0.inf X L) hinfS ?_ ?_).symm
    · intro b hbS hbX
      exact (subrelstr_le_iff hinfS hbS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    · intro b hbS hlbS
      exact (subrelstr_le_iff hbS hinfS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff hbS (hXS c hcX)).mp (hlbS c (hXS c hcX) hcX)))
  exact ⟨hexS, heq⟩

/-- `WAYBEL23:22` (`Th22`): For `sups-closed` `S ⊆ L.carrier` and `X ⊆ S`,
`ex_sup_of X L → ex_sup_of X (subrelstr L S) ∧ sup X (subrelstr L S) = sup X L`. -/
theorem th22 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {S X : TarskiSet.{u}} (hS : S ⊆ L.carrier)
    (hsups : isSupsClosed L S) (hXS : X ⊆ S) (hexL : YELLOW_0.exSupOf X L) :
    YELLOW_0.exSupOf X (YELLOW_0.subrelstr L S) ∧
      YELLOW_0.sup X (YELLOW_0.subrelstr L S) = YELLOW_0.sup X L := by
  have hsupS : YELLOW_0.sup X L ∈ S := hsups X hXS hexL
  have hLspec := YELLOW_0.def9 hexL
  have hexS : YELLOW_0.exSupOf X (YELLOW_0.subrelstr L S) := by
    have hubS0 : LATTICE3.isSetLEThan (YELLOW_0.subrelstr L S) X (YELLOW_0.sup X L) := fun b hbS hbX =>
      (subrelstr_le_iff hbS hsupS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    have hlubS0 : ∀ b, b ∈ (YELLOW_0.subrelstr L S).carrier →
        LATTICE3.isSetLEThan (YELLOW_0.subrelstr L S) X b →
        ORDERS_2.le (YELLOW_0.subrelstr L S) (YELLOW_0.sup X L) b := fun b hbS hubS =>
      (subrelstr_le_iff hsupS hbS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff (hXS c hcX) hbS).mp (hubS c (hXS c hcX) hcX)))
    refine ⟨YELLOW_0.sup X L, hsupS, hubS0, hlubS0, fun c hcS hc_ub hc_lub => ?_⟩
    have hc_le_sup : ORDERS_2.le L c (YELLOW_0.sup X L) :=
      (subrelstr_le_iff hcS hsupS).mp (hc_lub _ hsupS hubS0)
    exact hLspec.2.2.2 c (hS c hcS)
      (fun u _ huX => (subrelstr_le_iff (hXS u huX) hcS).mp (hc_ub u (hXS u huX) huX))
      (fun b hbL hubL => ht c _ b (hS c hcS) hLspec.1 hbL hc_le_sup (hLspec.2.2.1 b hbL hubL))
  have heq : YELLOW_0.sup X (YELLOW_0.subrelstr L S) = YELLOW_0.sup X L := by
    refine ((YELLOW_0.def9 hexS).2.2.2 (YELLOW_0.sup X L) hsupS ?_ ?_).symm
    · intro b hbS hbX
      exact (subrelstr_le_iff hbS hsupS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    · intro b hbS hubS
      exact (subrelstr_le_iff hsupS hbS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff (hXS c hcX) hbS).mp (hubS c (hXS c hcX) hcX)))
  exact ⟨hexS, heq⟩

/-- `WAYBEL23:23` (unlabeled `Th23`): For `meet-closed` `S` and `x, y ∈ S`,
`ex_inf_of {x,y} L → ex_inf_of {x,y} (subrelstr L S) ∧ inf {x,y} (subrelstr L S) = inf {x,y} L`. -/
theorem th23 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {S x y : TarskiSet.{u}} (hS : S ⊆ L.carrier)
    (hmc : isMeetClosed L S) (hx : x ∈ S) (hy : y ∈ S)
    (hexL : YELLOW_0.exInfOf (TARSKI.upair x y) L) :
    YELLOW_0.exInfOf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) ∧
      YELLOW_0.inf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) = YELLOW_0.inf (TARSKI.upair x y) L := by
  have hinfS : YELLOW_0.inf (TARSKI.upair x y) L ∈ S := hmc x y hx hy hexL
  have hXS : TARSKI.upair x y ⊆ S := fun u hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hx) (· ▸ hy)
  have hLspec := YELLOW_0.def10 hexL
  have hexS : YELLOW_0.exInfOf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) := by
    have hlbS0 : LATTICE3.isLEThan (YELLOW_0.subrelstr L S) (YELLOW_0.inf (TARSKI.upair x y) L) (TARSKI.upair x y) :=
      fun b hbS hbX => (subrelstr_le_iff hinfS hbS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    have hglbS0 : ∀ b, b ∈ (YELLOW_0.subrelstr L S).carrier →
        LATTICE3.isLEThan (YELLOW_0.subrelstr L S) b (TARSKI.upair x y) →
        ORDERS_2.le (YELLOW_0.subrelstr L S) b (YELLOW_0.inf (TARSKI.upair x y) L) := fun b hbS hlbS =>
      (subrelstr_le_iff hbS hinfS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff hbS (hXS c hcX)).mp (hlbS c (hXS c hcX) hcX)))
    refine ⟨YELLOW_0.inf (TARSKI.upair x y) L, hinfS, hlbS0, hglbS0, fun c hcS hc_lb hc_glb => ?_⟩
    have hinf_le_c : ORDERS_2.le L (YELLOW_0.inf (TARSKI.upair x y) L) c :=
      (subrelstr_le_iff hinfS hcS).mp (hc_glb _ hinfS hlbS0)
    exact hLspec.2.2.2 c (hS c hcS)
      (fun u _ huX => (subrelstr_le_iff hcS (hXS u huX)).mp (hc_lb u (hXS u huX) huX))
      (fun b hbL hlbL => ht b _ c hbL hLspec.1 (hS c hcS) (hLspec.2.2.1 b hbL hlbL) hinf_le_c)
  have heq : YELLOW_0.inf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) = YELLOW_0.inf (TARSKI.upair x y) L := by
    refine ((YELLOW_0.def10 hexS).2.2.2 (YELLOW_0.inf (TARSKI.upair x y) L) hinfS ?_ ?_).symm
    · intro b hbS hbX
      exact (subrelstr_le_iff hinfS hbS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    · intro b hbS hlbS
      exact (subrelstr_le_iff hbS hinfS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff hbS (hXS c hcX)).mp (hlbS c (hXS c hcX) hcX)))
  exact ⟨hexS, heq⟩

/-- `WAYBEL23:24` (unlabeled `Th24`): For `join-closed` `S` and `x, y ∈ S`,
`ex_sup_of {x,y} L → ex_sup_of {x,y} (subrelstr L S) ∧ sup {x,y} (subrelstr L S) = sup {x,y} L`. -/
theorem th24 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {S x y : TarskiSet.{u}} (hS : S ⊆ L.carrier)
    (hjc : isJoinClosed L S) (hx : x ∈ S) (hy : y ∈ S)
    (hexL : YELLOW_0.exSupOf (TARSKI.upair x y) L) :
    YELLOW_0.exSupOf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) ∧
      YELLOW_0.sup (TARSKI.upair x y) (YELLOW_0.subrelstr L S) = YELLOW_0.sup (TARSKI.upair x y) L := by
  have hsupS : YELLOW_0.sup (TARSKI.upair x y) L ∈ S := hjc x y hx hy hexL
  have hXS : TARSKI.upair x y ⊆ S := fun u hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hx) (· ▸ hy)
  have hLspec := YELLOW_0.def9 hexL
  have hexS : YELLOW_0.exSupOf (TARSKI.upair x y) (YELLOW_0.subrelstr L S) := by
    have hubS0 : LATTICE3.isSetLEThan (YELLOW_0.subrelstr L S) (TARSKI.upair x y) (YELLOW_0.sup (TARSKI.upair x y) L) :=
      fun b hbS hbX => (subrelstr_le_iff hbS hsupS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    have hlubS0 : ∀ b, b ∈ (YELLOW_0.subrelstr L S).carrier →
        LATTICE3.isSetLEThan (YELLOW_0.subrelstr L S) (TARSKI.upair x y) b →
        ORDERS_2.le (YELLOW_0.subrelstr L S) (YELLOW_0.sup (TARSKI.upair x y) L) b := fun b hbS hubS =>
      (subrelstr_le_iff hsupS hbS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff (hXS c hcX) hbS).mp (hubS c (hXS c hcX) hcX)))
    refine ⟨YELLOW_0.sup (TARSKI.upair x y) L, hsupS, hubS0, hlubS0, fun c hcS hc_ub hc_lub => ?_⟩
    have hc_le_sup : ORDERS_2.le L c (YELLOW_0.sup (TARSKI.upair x y) L) :=
      (subrelstr_le_iff hcS hsupS).mp (hc_lub _ hsupS hubS0)
    exact hLspec.2.2.2 c (hS c hcS)
      (fun u _ huX => (subrelstr_le_iff (hXS u huX) hcS).mp (hc_ub u (hXS u huX) huX))
      (fun b hbL hubL => ht c _ b (hS c hcS) hLspec.1 hbL hc_le_sup (hLspec.2.2.1 b hbL hubL))
  have heq : YELLOW_0.sup (TARSKI.upair x y) (YELLOW_0.subrelstr L S) = YELLOW_0.sup (TARSKI.upair x y) L := by
    refine ((YELLOW_0.def9 hexS).2.2.2 (YELLOW_0.sup (TARSKI.upair x y) L) hsupS ?_ ?_).symm
    · intro b hbS hbX
      exact (subrelstr_le_iff hbS hsupS).mpr (hLspec.2.1 b (hS b hbS) hbX)
    · intro b hbS hubS
      exact (subrelstr_le_iff hsupS hbS).mpr
        (hLspec.2.2.1 b (hS b hbS) (fun c _ hcX =>
          (subrelstr_le_iff (hXS c hcX) hbS).mp (hubS c (hXS c hcX) hcX)))
  exact ⟨hexS, heq⟩

/-- `WAYBEL23:25` (`Th25`): For `with_infima` `L` and non-empty `meet-closed` `S`,
`subrelstr L S` is `with_infima`. -/
theorem th25 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hmc : isMeetClosed L S) :
    LATTICE3.withInfima (YELLOW_0.subrelstr L S) := by
  refine ⟨hSne, fun x y hx hy => ?_⟩
  obtain ⟨z, hz, hzx, hzy, hmax⟩ := hI.2 x y (hS x hx) (hS y hy)
  have hexL : YELLOW_0.exInfOf (TARSKI.upair x y) L := (YELLOW_0.th16 ha _).mpr
    ⟨z, hz, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hzx) (· ▸ hzy),
      fun w hw hlb => hmax w hw
        (hlb x (hS x hx) ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
        (hlb y (hS y hy) ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  obtain ⟨hexS, _⟩ := th23 ht hS hmc hx hy hexL
  have hSspec := YELLOW_0.def10 hexS
  exact ⟨YELLOW_0.inf (TARSKI.upair x y) (YELLOW_0.subrelstr L S), hSspec.1,
    hSspec.2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hSspec.2.1 y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun w hw hwx hwy => hSspec.2.2.1 w hw (fun u _ hu =>
      (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hwx) (· ▸ hwy))⟩

/-- `WAYBEL23:26` (`Th26`): For `with_suprema` `L` and non-empty `join-closed` `S`,
`subrelstr L S` is `with_suprema`. -/
theorem th26 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hSup : LATTICE3.withSuprema L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hjc : isJoinClosed L S) :
    LATTICE3.withSuprema (YELLOW_0.subrelstr L S) := by
  refine ⟨hSne, fun x y hx hy => ?_⟩
  obtain ⟨z, hz, hxz, hyz, hmin⟩ := hSup.2 x y (hS x hx) (hS y hy)
  have hexL : YELLOW_0.exSupOf (TARSKI.upair x y) L := (YELLOW_0.th15 ha _).mpr
    ⟨z, hz, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hxz) (· ▸ hyz),
      fun w hw hub => hmin w hw
        (hub x (hS x hx) ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
        (hub y (hS y hy) ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  obtain ⟨hexS, _⟩ := th24 ht hS hjc hx hy hexL
  have hSspec := YELLOW_0.def9 hexS
  exact ⟨YELLOW_0.sup (TARSKI.upair x y) (YELLOW_0.subrelstr L S), hSspec.1,
    hSspec.2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hSspec.2.1 y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun w hw hxw hyw => hSspec.2.2.1 w hw (fun u _ hu =>
      (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hxw) (· ▸ hyw))⟩

/-- Cluster registrations: `subrelstr S -> with_infima` and `subrelstr S -> with_suprema`. -/
theorem reg_subrelstr_withInfima {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hmc : isMeetClosed L S) : LATTICE3.withInfima (YELLOW_0.subrelstr L S) :=
  th25 ht ha hI hS hSne hmc

theorem reg_subrelstr_withSuprema {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hSup : LATTICE3.withSuprema L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hjc : isJoinClosed L S) : LATTICE3.withSuprema (YELLOW_0.subrelstr L S) :=
  th26 ht ha hSup hS hSne hjc

/-- `WAYBEL23:27` (unlabeled `Th27`): For complete antisymmetric `L` and `infs-closed` `S`,
`inf X (subrelstr L S) = inf X L`. -/
theorem th27 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hC : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L)
    {S X : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hinfs : isInfsClosed L S) (hXS : X ⊆ S) :
    YELLOW_0.inf X (YELLOW_0.subrelstr L S) = YELLOW_0.inf X L :=
  (th21 ht hS hinfs hXS (YELLOW_0.th17 hC ha X).2).2

/-- `WAYBEL23:28` (unlabeled `Th28`): For complete antisymmetric `L` and `sups-closed` `S`,
`sup X (subrelstr L S) = sup X L`. -/
theorem th28 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hC : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L)
    {S X : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hsups : isSupsClosed L S) (hXS : X ⊆ S) :
    YELLOW_0.sup X (YELLOW_0.subrelstr L S) = YELLOW_0.sup X L :=
  (th22 ht hS hsups hXS (YELLOW_0.th17 hC ha X).1).2

/-- `WAYBEL23:29` (`Th29`): In a semilattice `L`, every `meet-closed` subset is `filtered`. -/
theorem th29 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {S : TarskiSet.{u}} (hmc : isMeetClosed L S) :
    WAYBEL_0.isFiltered L S := by
  intro x y hxL hyL hxS hyS
  obtain ⟨z, hzL, hzx, hzy, hmax⟩ := hI.2 x y hxL hyL
  have hex : YELLOW_0.exInfOf (TARSKI.upair x y) L := (YELLOW_0.th16 ha _).mpr
    ⟨z, hzL, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hzx) (· ▸ hzy),
      fun w hw hlb => hmax w hw
        (hlb x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
        (hlb y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  have hspec := YELLOW_0.def10 hex
  exact ⟨YELLOW_0.inf (TARSKI.upair x y) L, hspec.1, hmc x y hxS hyS hex,
    hspec.2.1 x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hspec.2.1 y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- `WAYBEL23:30` (`Th30`): In a sup-semilattice `L`, every `join-closed` subset is `directed`. -/
theorem th30 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hSup : LATTICE3.withSuprema L)
    {S : TarskiSet.{u}} (hjc : isJoinClosed L S) :
    WAYBEL_0.isDirected L S := by
  intro x y hxL hyL hxS hyS
  obtain ⟨z, hzL, hxz, hyz, hmin⟩ := hSup.2 x y hxL hyL
  have hex : YELLOW_0.exSupOf (TARSKI.upair x y) L := (YELLOW_0.th15 ha _).mpr
    ⟨z, hzL, fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hxz) (· ▸ hyz),
      fun w hw hub => hmin w hw
        (hub x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
        (hub y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  have hspec := YELLOW_0.def9 hex
  exact ⟨YELLOW_0.sup (TARSKI.upair x y) L, hspec.1, hjc x y hxS hyS hex,
    hspec.2.1 x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hspec.2.1 y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- Cluster registrations: `meet-closed → filtered` and `join-closed → directed`. -/
theorem reg_meetClosed_filtered {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {S : TarskiSet.{u}} (hmc : isMeetClosed L S) :
    WAYBEL_0.isFiltered L S := th29 ha hI hmc

theorem reg_joinClosed_directed {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hSup : LATTICE3.withSuprema L) {S : TarskiSet.{u}} (hjc : isJoinClosed L S) :
    WAYBEL_0.isDirected L S := th30 ha hSup hjc

/-- `WAYBEL23:31` (unlabeled `Th31`): For an upper non-empty subset `S` of a semilattice `L`,
`S isFilter L ↔ S isMeetClosed L`. -/
theorem th31 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L) {S : TarskiSet.{u}}
    (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u})) (hup : WAYBEL_0.isUpper L S) :
    WAYBEL_0.isFilter L S ↔ isMeetClosed L S := by
  constructor
  · intro hF x y hxS hyS hex
    obtain ⟨c, hcL, hcS, hcx, hcy⟩ := hF.2.2.2 x y (hS x hxS) (hS y hyS) hxS hyS
    have hspec := YELLOW_0.def10 hex
    have hcle : ORDERS_2.le L c (YELLOW_0.inf (TARSKI.upair x y) L) :=
      hspec.2.2.1 c hcL (fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hcx) (· ▸ hcy))
    exact hup c _ hcL hspec.1 hcS hcle
  · intro hmc
    exact ⟨hS, hSne, hup, th29 ha hI hmc⟩

/-- `WAYBEL23:32` (unlabeled `Th32`): For a lower non-empty subset `S` of a sup-semilattice `L`,
`S isIdeal L ↔ S isJoinClosed L`. -/
theorem th32 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hSup : LATTICE3.withSuprema L) {S : TarskiSet.{u}}
    (hS : S ⊆ L.carrier) (hSne : S ≠ (∅ : TarskiSet.{u})) (hlow : WAYBEL_0.isLower L S) :
    WAYBEL_0.isIdeal L S ↔ isJoinClosed L S := by
  constructor
  · intro hId x y hxS hyS hex
    obtain ⟨c, hcL, hcS, hxc, hyc⟩ := hId.2.2.2 x y (hS x hxS) (hS y hyS) hxS hyS
    have hspec := YELLOW_0.def9 hex
    have hlec : ORDERS_2.le L (YELLOW_0.sup (TARSKI.upair x y) L) c :=
      hspec.2.2.1 c hcL (fun u _ hu => (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hxc) (· ▸ hyc))
    exact hlow c _ hcL hspec.1 hcS hlec
  · intro hjc
    exact ⟨hS, hSne, hlow, th30 ha hSup hjc⟩

/-- `WAYBEL23:33` (`Th33`): Intersection of two `join-closed` subsets is `join-closed`. -/
theorem th33 {L : RelStr.{u}} {S1 S2 : TarskiSet.{u}}
    (h1 : isJoinClosed L S1) (h2 : isJoinClosed L S2) :
    isJoinClosed L (S1 ∩ S2) := fun x y hx hy hex =>
  (XBOOLE_0.def4 _ _ _).mpr ⟨h1 x y ((XBOOLE_0.def4 _ _ _).mp hx).1 ((XBOOLE_0.def4 _ _ _).mp hy).1 hex,
    h2 x y ((XBOOLE_0.def4 _ _ _).mp hx).2 ((XBOOLE_0.def4 _ _ _).mp hy).2 hex⟩

/-- `WAYBEL23:34` (unlabeled `Th34`): Intersection of two `meet-closed` subsets is `meet-closed`. -/
theorem th34 {L : RelStr.{u}} {S1 S2 : TarskiSet.{u}}
    (h1 : isMeetClosed L S1) (h2 : isMeetClosed L S2) :
    isMeetClosed L (S1 ∩ S2) := fun x y hx hy hex =>
  (XBOOLE_0.def4 _ _ _).mpr ⟨h1 x y ((XBOOLE_0.def4 _ _ _).mp hx).1 ((XBOOLE_0.def4 _ _ _).mp hy).1 hex,
    h2 x y ((XBOOLE_0.def4 _ _ _).mp hx).2 ((XBOOLE_0.def4 _ _ _).mp hy).2 hex⟩

/-- `WAYBEL23:35` (`Th35`): `downarrowPt L x` is `join-closed`. -/
theorem th35 {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isJoinClosed L (WAYBEL_0.downarrowPt L x) := by
  intro a b ha hb hex
  have haL : a ∈ L.carrier := WAYBEL_0.downarrow_sub L _ a ha
  have hbL : b ∈ L.carrier := WAYBEL_0.downarrow_sub L _ b hb
  have hax : ORDERS_2.le L a x := (WAYBEL_0.th17 hx haL).mp ha
  have hbx : ORDERS_2.le L b x := (WAYBEL_0.th17 hx hbL).mp hb
  have hspec := YELLOW_0.def9 hex
  exact (WAYBEL_0.th17 hx hspec.1).mpr
    (hspec.2.2.1 x hx (fun u _ hu => (TARSKI.def2 a b u).mp hu |>.elim (· ▸ hax) (· ▸ hbx)))

/-- `WAYBEL23:36` (`Th36`): `downarrowPt L x` is `meet-closed`. -/
theorem th36 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isMeetClosed L (WAYBEL_0.downarrowPt L x) := by
  intro a b ha _ hex
  have haL : a ∈ L.carrier := WAYBEL_0.downarrow_sub L _ a ha
  have hax : ORDERS_2.le L a x := (WAYBEL_0.th17 hx haL).mp ha
  have hspec := YELLOW_0.def10 hex
  exact (WAYBEL_0.th17 hx hspec.1).mpr
    (ht _ a x hspec.1 haL hx (hspec.2.1 a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl))) hax)

/-- `WAYBEL23:37` (`Th37`): `uparrowPt L x` is `join-closed`. -/
theorem th37 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isJoinClosed L (WAYBEL_0.uparrowPt L x) := by
  intro a b ha _ hex
  have haL : a ∈ L.carrier := WAYBEL_0.uparrow_sub L _ a ha
  have hxa : ORDERS_2.le L x a := (WAYBEL_0.th18 hx haL).mp ha
  have hspec := YELLOW_0.def9 hex
  exact (WAYBEL_0.th18 hx hspec.1).mpr
    (ht x a _ hx haL hspec.1 hxa (hspec.2.1 a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl))))

/-- `WAYBEL23:38` (`Th38`): `uparrowPt L x` is `meet-closed`. -/
theorem th38 {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isMeetClosed L (WAYBEL_0.uparrowPt L x) := by
  intro a b ha hb hex
  have haL : a ∈ L.carrier := WAYBEL_0.uparrow_sub L _ a ha
  have hbL : b ∈ L.carrier := WAYBEL_0.uparrow_sub L _ b hb
  have hxa : ORDERS_2.le L x a := (WAYBEL_0.th18 hx haL).mp ha
  have hxb : ORDERS_2.le L x b := (WAYBEL_0.th18 hx hbL).mp hb
  have hspec := YELLOW_0.def10 hex
  exact (WAYBEL_0.th18 hx hspec.1).mpr
    (hspec.2.2.1 x hx (fun u _ hu => (TARSKI.def2 a b u).mp hu |>.elim (· ▸ hxa) (· ▸ hxb)))

/-- `WAYBEL23:39` (`Th39`): In a sup-semilattice `L`, `waybelow L x` is `join-closed`. -/
theorem th39 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isJoinClosed L (WAYBEL_3.waybelow L x) := by
  intro a b ha hb hex
  obtain ⟨haL, hawb⟩ := (AXIOMS.sep_iff _ _ a).mp ha
  obtain ⟨hbL, hbwb⟩ := (AXIOMS.sep_iff _ _ b).mp hb
  have hspec := YELLOW_0.def9 hex
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hspec.1, (WAYBEL_3.th3 hP (Or.inl hSup) haL hbL hx hawb hbwb).2⟩

/-- `WAYBEL23:40` (`Th40`): In a semilattice `L`, `waybelow L x` is `meet-closed`. -/
theorem th40 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isMeetClosed L (WAYBEL_3.waybelow L x) := by
  intro a b ha _ hex
  obtain ⟨haL, hawb⟩ := (AXIOMS.sep_iff _ _ a).mp ha
  have hspec := YELLOW_0.def10 hex
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hspec.1, ?_⟩
  exact WAYBEL_3.th2 hP.2.1 hspec.1 haL hx hx
    (hspec.2.1 a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl))) hawb (hP.1 x hx)

/-- `WAYBEL23:41` (`Th41`): In a sup-semilattice `L`, `wayabove L x` is `join-closed`. -/
theorem th41 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isJoinClosed L (WAYBEL_3.wayabove L x) := by
  intro a b ha _ hex
  obtain ⟨haL, hawb⟩ := (AXIOMS.sep_iff _ _ a).mp ha
  have hspec := YELLOW_0.def9 hex
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hspec.1, ?_⟩
  exact WAYBEL_3.th2 hP.2.1 hx hx haL hspec.1 (hP.1 x hx) hawb
    (hspec.2.1 a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl)))

-- =========================================================================
-- Section 3: Weight, Second-Countable, CLbasis (Def5–Def9, Clusters, Th42–Th50)
-- =========================================================================

/-- `WAYBEL23:def 5` (`Def5`): `weight T` is the infimum (meet) of `{ card B | B isBasis T }`. -/
noncomputable def weight (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet
    (AXIOMS.sep (ZFMISC_1.bool (CARD_1.card (ZFMISC_1.bool T.carrier)))
      (fun c => ∃ B, CANTOR_1.isBasis T B ∧ c = CARD_1.card B))

private theorem card_basis_mem_family {T : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (hB : CANTOR_1.isBasis T B) :
    CARD_1.card B ∈
      AXIOMS.sep (ZFMISC_1.bool (CARD_1.card (ZFMISC_1.bool T.carrier)))
        (fun c => ∃ B', CANTOR_1.isBasis T B' ∧ c = CARD_1.card B') :=
  (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (CARD_1.th11 hB.1), B, hB, rfl⟩

private theorem topology_isBasis (T : PRE_TOPC.TopStruct.{u}) :
    CANTOR_1.isBasis T T.topology :=
  ⟨T.topology_family, fun _ h => h, CANTOR_1.th1 T.topology_family⟩

/-- Existence of a basis achieving `weight T` (also gives `weight_isCardinal`, `Th73`, `Th74`). -/
theorem exists_basis_card_eq_weight (T : PRE_TOPC.TopStruct.{u}) :
    ∃ B, CANTOR_1.isBasis T B ∧ CARD_1.card B = weight T := by
  let S := AXIOMS.sep (ZFMISC_1.bool (CARD_1.card (ZFMISC_1.bool T.carrier)))
    (fun c => ∃ B, CANTOR_1.isBasis T B ∧ c = CARD_1.card B)
  have hSne : S ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hmem : CARD_1.card T.topology ∈ S := card_basis_mem_family (topology_isBasis T)
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  have hSord : ∀ c, c ∈ S → ORDINAL1.isOrdinal c := by
    intro c hc
    obtain ⟨_, _, _, rfl⟩ := (AXIOMS.sep_iff _ _ c).mp hc
    exact CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)
  obtain ⟨c0, hc0⟩ := XBOOLE_0.th7 hSne
  obtain ⟨m, _, hmS, hmmin⟩ := ORDINAL1.sch_OrdinalMin (fun c => c ∈ S) ⟨c0, hSord c0 hc0, hc0⟩
  have hmeq : weight T = m := by
    apply TARSKI.extensionality; intro x
    unfold weight
    rw [SETFAM_1.def1 hSne]
    exact ⟨fun h => h m hmS, fun hxm c hc => hmmin c (hSord c hc) hc x hxm⟩
  obtain ⟨_, B, hB, rfl⟩ := (AXIOMS.sep_iff _ _ m).mp hmS
  exact ⟨B, hB, hmeq.symm⟩

/-- Coherence for `Def5`: `weight T` is a cardinal. -/
theorem weight_isCardinal (T : PRE_TOPC.TopStruct.{u}) :
    CARD_1.isCardinal (weight T) := by
  obtain ⟨B, _, hB⟩ := exists_basis_card_eq_weight T
  rw [← hB]
  exact CARD_1.card_isCardinal B

/-- `WAYBEL23:def 6` (`Def6`): `T is second-countable` means `weight T ⊆ omega`. -/
def isSecondCountable (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  weight T ⊆ ORDINAL1.omega

/-- `WAYBEL23:def 7` (`Def7`, Definition 4.1): `B is CLbasis of L` means `B ⊆ L.carrier`,
`B` is `join-closed`, and `∀ x ∈ L.carrier, x = sup (waybelow x ∩ B) L`. -/
def isCLBasis (L : RelStr.{u}) (B : TarskiSet.{u}) : Prop :=
  B ⊆ L.carrier ∧ isJoinClosed L B ∧
    ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (WAYBEL_3.waybelow L x ∩ B) L

/-- `WAYBEL23:def 8` (`Def8`): `S is with_bottom` means `Bottom L ∈ S`. -/
def isWithBottom (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.Bottom L ∈ S

/-- `WAYBEL23:def 9` (`Def9`): `S is with_top` means `Top L ∈ S`. -/
def isWithTop (L : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  YELLOW_0.Top L ∈ S

/-- Cluster registrations: `with_bottom → non empty` and `with_top → non empty`. -/
theorem reg_withBottom_nonempty {L : RelStr.{u}} {S : TarskiSet.{u}}
    (h : isWithBottom L S) : S ≠ (∅ : TarskiSet.{u}) :=
  fun hemp => (XBOOLE_0.empty_iff _).mp (hemp ▸ h)

theorem reg_withTop_nonempty {L : RelStr.{u}} {S : TarskiSet.{u}}
    (h : isWithTop L S) : S ≠ (∅ : TarskiSet.{u}) :=
  fun hemp => (XBOOLE_0.empty_iff _).mp (hemp ▸ h)

/-- Existence of `CLbasis` (`L.carrier` itself). -/
theorem reg_carrier_isCLBasis {L : RelStr.{u}} (hcont : WAYBEL_3.isContinuous L) :
    isCLBasis L L.carrier := by
  refine ⟨fun _ h => h, fun _ _ _ _ hex => (YELLOW_0.def9 hex).1, fun x hx => ?_⟩
  have heq : WAYBEL_3.waybelow L x ∩ L.carrier = WAYBEL_3.waybelow L x := by
    apply TARSKI.extensionality; intro y
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.1, fun h => ⟨h, WAYBEL_3.waybelow_sub L x y h⟩⟩
  rw [heq]
  exact hcont.2.2 x hx

/-- `WAYBEL23:42` (`Th42`): For lower-bounded antisymmetric `L` and `with_bottom` `S ⊆ L.carrier`,
`subrelstr L S` is lower-bounded. -/
theorem th42 {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) (hbot : isWithBottom L S) :
    YELLOW_0.isLowerBounded (YELLOW_0.subrelstr L S) := by
  have hbot_ex := YELLOW_0.th42 hlb ha
  refine ⟨YELLOW_0.Bottom L, hbot, fun y hy _ => ?_⟩
  exact (subrelstr_le_iff hbot hy).mpr
    ((YELLOW_0.def9 hbot_ex.1).2.2.1 y (hS y hy) (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)))

/-- Cluster registration: every `CLbasis` of a non-trivial `L` is non-empty. -/
theorem reg_CLBasis_nonempty {L : RelStr.{u}}
    (hnt : ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ≠ y)
    {B : TarskiSet.{u}} (hB : isCLBasis L B) :
    B ≠ (∅ : TarskiSet.{u}) := by
  intro hemp
  obtain ⟨x, y, hx, hy, hne⟩ := hnt
  have hx1 := hB.2.2 x hx
  have hy1 := hB.2.2 y hy
  have hcap : ∀ z, WAYBEL_3.waybelow L z ∩ B = (∅ : TarskiSet.{u}) := fun z => by
    apply TARSKI.extensionality; intro w
    rw [XBOOLE_0.def4, hemp]
    exact ⟨fun h => h.2, fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
  rw [hcap x] at hx1
  rw [hcap y] at hy1
  exact hne (hx1.trans hy1.symm)

/-- `WAYBEL23:43` (`Th43`): In a sup-semilattice `L`, `(CompactSublatt L).carrier` is `join-closed`. -/
theorem th43 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) :
    isJoinClosed L (WAYBEL_8.CompactSublatt L).carrier := by
  intro a b ha hb hex
  obtain ⟨haL, hac⟩ := WAYBEL_8.mem_CompactSublatt.mp ha
  obtain ⟨hbL, hbc⟩ := WAYBEL_8.mem_CompactSublatt.mp hb
  have hspec := YELLOW_0.def9 hex
  have hjoin_eq : YELLOW_0.sup (TARSKI.upair a b) L = LATTICE3.posetJoin L a b := by
    have hjs := LATTICE3.posetJoin_spec hSup haL hbL
    refine (hspec.2.2.2 (LATTICE3.posetJoin L a b) hjs.1 ?_ ?_).symm
    · intro u _ hu; exact (TARSKI.def2 a b u).mp hu |>.elim (· ▸ hjs.2.1) (· ▸ hjs.2.2.1)
    · intro w hw hub
      exact hjs.2.2.2 w hw
        (hub a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
        (hub b hbL ((TARSKI.def2 a b b).mpr (Or.inr rfl)))
  have hji := WAYBEL_8.CompactSublatt_joinInheriting hP hSup
  exact hji a b ha hb hex

/-- `WAYBEL23:44` (`Th44`, Under 4.1 (i)): In an algebraic lower-bounded `LATTICE L`,
`(CompactSublatt L).carrier` is a `with_bottom CLbasis` of `L`. -/
theorem th44 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (halg : WAYBEL_8.isAlgebraic L) :
    isWithBottom L (WAYBEL_8.CompactSublatt L).carrier ∧
      isCLBasis L (WAYBEL_8.CompactSublatt L).carrier := by
  have hP := hL.2.2
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 hbot_ex.1).1
  have hbot_comp : WAYBEL_3.isCompact L (YELLOW_0.Bottom L) := by
    intro D hD hDne _ _
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hD d hd, hd, (YELLOW_0.def9 hbot_ex.1).2.2.1 d (hD d hd)
      (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h))⟩
  refine ⟨WAYBEL_8.mem_CompactSublatt.mpr ⟨hbot_mem, hbot_comp⟩,
    fun x hx => (WAYBEL_8.mem_CompactSublatt.mp hx).1, th43 hP hL.2.1, fun x hx => ?_⟩
  rw [← th1 hP hx]
  exact halg.2.2 x hx

/-- `WAYBEL23:45` (unlabeled `Th45`, Under 4.1 (ii)): If `L` is a continuous lower-bounded
sup-semilattice and `(CompactSublatt L).carrier` is a `CLbasis` of `L`, then `L` is algebraic. -/
theorem th45 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    (hB : isCLBasis L (WAYBEL_8.CompactSublatt L).carrier) :
    WAYBEL_8.isAlgebraic L := by
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 hbot_ex.1).1
  have hbot_comp : WAYBEL_3.isCompact L (YELLOW_0.Bottom L) := by
    intro D hD hDne _ _
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hD d hd, hd, (YELLOW_0.def9 hbot_ex.1).2.2.1 d (hD d hd)
      (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h))⟩
  refine ⟨fun x hx => ?_, hcont.2.1, fun x hx => ?_⟩
  · have hcb_ne : WAYBEL_8.compactbelow L x ≠ (∅ : TarskiSet.{u}) := by
      intro hemp
      have hmem : YELLOW_0.Bottom L ∈ WAYBEL_8.compactbelow L x :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hbot_mem,
          (YELLOW_0.def9 hbot_ex.1).2.2.1 x hx (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)),
          hbot_comp⟩
      rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
    have hcb_dir : WAYBEL_0.isDirected L (WAYBEL_8.compactbelow L x) := by
      rw [th1 hP hx]
      exact th30 hP.2.2 hSup (th33 (th39 hP hSup hx) (th43 hP hSup))
    exact ⟨hcb_ne, hcb_dir⟩
  · rw [th1 hP hx]
    exact hB.2.2 x hx

-- =========================================================================
-- Section 4: Proposition 4.2 & Ideal Maps (Th46–Th60, Def10–Def12)
-- =========================================================================

/-- Helper: in a lower-bounded poset, `Bottom L` is way-below every element. -/
private theorem bottom_waybelow {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {y : TarskiSet.{u}} :
    WAYBEL_3.isWayBelow L (YELLOW_0.Bottom L) y := by
  have hbot_ex := YELLOW_0.th42 hlb ha
  intro D hD hDne _ _
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
  exact ⟨d, hD d hd, hd, (YELLOW_0.def9 hbot_ex.1).2.2.1 d (hD d hd)
    (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h))⟩

/-- Helper: for a `join-closed` `with_bottom` subset `B` of a lower-bounded sup-semilattice `L`,
`waybelow y ∩ B` is non-empty and directed in `L`. -/
private theorem waybelow_inter_nonempty_directed {L : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {B : TarskiSet.{u}} (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B)
    {y : TarskiSet.{u}} (hy : y ∈ L.carrier) :
    (WAYBEL_3.waybelow L y ∩ B) ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isDirected L (WAYBEL_3.waybelow L y ∩ B) := by
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 hbot_ex.1).1
  refine ⟨fun hemp => ?_, th30 hP.2.2 hSup (th33 (th39 hP hSup hy) hjc)⟩
  have hmem : YELLOW_0.Bottom L ∈ WAYBEL_3.waybelow L y ∩ B :=
    (XBOOLE_0.def4 _ _ _).mpr
      ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hbot_mem, bottom_waybelow hlb hP.2.2⟩, hbot⟩
  rw [hemp] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `WAYBEL23:46` (`Th46`, Proposition 4.2 (1) iff (2)): For a continuous lower-bounded
`LATTICE L` and join-closed `B ⊆ L.carrier`, `B is CLbasis of L` iff
`∀ x y ∈ L, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b << y`. -/
theorem th46 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) :
    isCLBasis L B ↔
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
        ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ WAYBEL_3.isWayBelow L b y := by
  have hP := hL.2.2
  have hSup := hL.2.1
  constructor
  · intro hCL x y hx hy hnyx
    apply Classical.byContradiction; intro hno
    have hD_sub : WAYBEL_3.waybelow L y ∩ B ⊆ L.carrier :=
      fun u hu => hB u ((XBOOLE_0.def4 _ _ _).mp hu).2
    have hD_dir : WAYBEL_0.isDirected L (WAYBEL_3.waybelow L y ∩ B) :=
      th30 hP.2.2 hSup (th33 (th39 hP hSup hy) hjc)
    have hexD : YELLOW_0.exSupOf (WAYBEL_3.waybelow L y ∩ B) L := by
      by_cases hne : WAYBEL_3.waybelow L y ∩ B = (∅ : TarskiSet.{u})
      · rw [hne]; exact (YELLOW_0.th42 hlb hP.2.2).1
      · exact (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _ hD_sub hne hD_dir
    have hle : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L) x := by
      refine (YELLOW_0.def9 hexD).2.2.1 x hx (fun b hbL hb => ?_)
      obtain ⟨hbwb, hbB⟩ := (XBOOLE_0.def4 _ _ _).mp hb
      have hwb : WAYBEL_3.isWayBelow L b y := ((AXIOMS.sep_iff _ _ _).mp hbwb).2
      apply Classical.byContradiction; intro hnbx
      exact hno ⟨b, hbL, hbB, hnbx, hwb⟩
    rw [← hCL.2.2 y hy] at hle
    exact hnyx hle
  · intro hcond
    refine ⟨hB, hjc, fun y hy => ?_⟩
    have hD_sub : WAYBEL_3.waybelow L y ∩ B ⊆ L.carrier :=
      fun u hu => hB u ((XBOOLE_0.def4 _ _ _).mp hu).2
    have hD_dir : WAYBEL_0.isDirected L (WAYBEL_3.waybelow L y ∩ B) :=
      th30 hP.2.2 hSup (th33 (th39 hP hSup hy) hjc)
    have hexD : YELLOW_0.exSupOf (WAYBEL_3.waybelow L y ∩ B) L := by
      by_cases hne : WAYBEL_3.waybelow L y ∩ B = (∅ : TarskiSet.{u})
      · rw [hne]; exact (YELLOW_0.th42 hlb hP.2.2).1
      · exact (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _ hD_sub hne hD_dir
    have hspec := YELLOW_0.def9 hexD
    have hsup_le_y : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L) y :=
      hspec.2.2.1 y hy (fun b _ hb =>
        WAYBEL_3.th1 hP.1 hP.2.2 hy ((AXIOMS.sep_iff _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hb).1).2)
    have hy_le_sup : ORDERS_2.le L y (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L) := by
      apply Classical.byContradiction; intro hny
      obtain ⟨b, hbL, hbB, hnble, hbwb⟩ := hcond _ y hspec.1 hy hny
      have hbmem : b ∈ WAYBEL_3.waybelow L y ∩ B :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hbL, hbwb⟩, hbB⟩
      exact hnble (hspec.2.1 b hbL hbmem)
    exact hP.2.2 y _ hy hspec.1 hy_le_sup hsup_le_y

/-- `WAYBEL23:47` (`Th47`, Proposition 4.2 (1) iff (3)): For a continuous lower-bounded
`LATTICE L` and join-closed `B ⊆ L.carrier` with `Bottom L ∈ B`,
`B is CLbasis of L` iff `∀ x y ∈ L, x << y → ∃ b ∈ B, x ≤ b ∧ b << y`. -/
theorem th47 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    isCLBasis L B ↔
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier → WAYBEL_3.isWayBelow L x y →
        ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ORDERS_2.le L x b ∧ WAYBEL_3.isWayBelow L b y := by
  have hP := hL.2.2
  have hSup := hL.2.1
  constructor
  · intro hCL x y _ hy hxy
    have hD_sub : WAYBEL_3.waybelow L y ∩ B ⊆ L.carrier :=
      fun u hu => hB u ((XBOOLE_0.def4 _ _ _).mp hu).2
    have ⟨hDne, hDdir⟩ := waybelow_inter_nonempty_directed hP hSup hlb hjc hbot hy
    have hyle : ORDERS_2.le L y (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L) := by
      rw [← hCL.2.2 y hy]; exact hP.1 y hy
    obtain ⟨b, hbL, hbmem, hxb⟩ := hxy _ hD_sub hDne hDdir hyle
    obtain ⟨hbwb, hbB⟩ := (XBOOLE_0.def4 _ _ _).mp hbmem
    exact ⟨b, hbL, hbB, hxb, ((AXIOMS.sep_iff _ _ _).mp hbwb).2⟩
  · intro hcond
    rw [th46 hL hlb hcont hB hjc]
    intro x y hx hy hnyx
    have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
    obtain ⟨u, huL, huwb, hnux⟩ :=
      (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 y x hy hx hnyx
    obtain ⟨b, hbL, hbB, hub, hbwb⟩ := hcond u y huL hy huwb
    refine ⟨b, hbL, hbB, fun hbx => hnux (hP.2.1 u b x huL hbL hx hub hbx), hbwb⟩

/-- `WAYBEL23:Lm2`: If `∀ x y, x << y → ∃ b ∈ B, x ≤ b ∧ b << y`, then
`CompactSublatt L ⊆ B` and `∀ x y, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b ≤ y`. -/
theorem lm2 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B)
    (h3 : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → WAYBEL_3.isWayBelow L x y →
      ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ORDERS_2.le L x b ∧ WAYBEL_3.isWayBelow L b y) :
    (WAYBEL_8.CompactSublatt L).carrier ⊆ B ∧
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
        ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ ORDERS_2.le L b y := by
  have hP := hL.2.2
  have hCL : isCLBasis L B := (th47 hL hlb hcont hB hjc hbot).mpr h3
  constructor
  · intro k hk
    obtain ⟨hkL, hkc⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
    obtain ⟨b, hbL, hbB, hkb, hbk⟩ := h3 k k hkL hkL hkc
    have hbk_le : ORDERS_2.le L b k := WAYBEL_3.th1 hP.1 hP.2.2 hkL hbk
    have heq : k = b := hP.2.2 k b hkL hbL hkb hbk_le
    rw [heq]; exact hbB
  · intro x y hx hy hnyx
    obtain ⟨b, hbL, hbB, hnbx, hbwb⟩ := (th46 hL hlb hcont hB hjc).mp hCL x y hx hy hnyx
    exact ⟨b, hbL, hbB, hnbx, WAYBEL_3.th1 hP.1 hP.2.2 hy hbwb⟩

/-- `WAYBEL23:Lm3`: In a continuous lower-bounded `LATTICE L`,
`(∀ x y, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b ≤ y) → (∀ x y, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b << y)`. -/
theorem lm3 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}}
    (h5 : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
      ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ ORDERS_2.le L b y) :
    ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
      ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ WAYBEL_3.isWayBelow L b y := by
  have hP := hL.2.2
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  intro x y hx hy hnyx
  obtain ⟨u, huL, huwb, hnux⟩ :=
    (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 y x hy hx hnyx
  obtain ⟨b, hbL, hbB, hnbx, hbu⟩ := h5 x u hx huL hnux
  exact ⟨b, hbL, hbB, hnbx, WAYBEL_3.th2 hP.2.1 hbL huL hy hy hbu huwb (hP.1 y hy)⟩

/-- `WAYBEL23:48` (`Th48`, Proposition 4.2 (1) iff (4)): For a continuous lower-bounded
`LATTICE L` and join-closed `B ⊆ L.carrier` with `Bottom L ∈ B`, `B is CLbasis of L` iff
`CompactSublatt L ⊆ B ∧ ∀ x y, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b ≤ y`. -/
theorem th48 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    isCLBasis L B ↔
      (WAYBEL_8.CompactSublatt L).carrier ⊆ B ∧
        ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
          ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ ORDERS_2.le L b y := by
  constructor
  · intro hCL
    exact lm2 hL hlb hcont hB hjc hbot ((th47 hL hlb hcont hB hjc hbot).mp hCL)
  · intro ⟨_, h5⟩
    exact (th46 hL hlb hcont hB hjc).mpr (lm3 hL hcont h5)

/-- `WAYBEL23:49` (unlabeled `Th49`, Proposition 4.2 (1) iff (5)): For a continuous
lower-bounded `LATTICE L` and join-closed `B ⊆ L.carrier` with `Bottom L ∈ B`,
`B is CLbasis of L` iff `∀ x y, ¬ y ≤ x → ∃ b ∈ B, ¬ b ≤ x ∧ b ≤ y`. -/
theorem th49 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    isCLBasis L B ↔
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L y x →
        ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ¬ ORDERS_2.le L b x ∧ ORDERS_2.le L b y :=
  ⟨fun hCL => ((th48 hL hlb hcont hB hjc hbot).mp hCL).2,
   fun h5 => (th46 hL hlb hcont hB hjc).mpr (lm3 hL hcont h5)⟩

/-- `WAYBEL23:50` (`Th50`): For a lower-bounded sup-semilattice `L` and full `SubRelStr S`
with `Bottom L ∈ S.carrier` and `S.carrier` join-closed, `waybelow x ∩ S.carrier` is an `Ideal of S`. -/
theorem th50 {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hbot : YELLOW_0.Bottom L ∈ S.carrier) (hjc : isJoinClosed L S.carrier)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isIdeal S (WAYBEL_3.waybelow L x ∩ S.carrier) := by
  have ⟨hne, hdirL⟩ := waybelow_inter_nonempty_directed hP hSup hlb hjc hbot hx
  have hsubS : WAYBEL_3.waybelow L x ∩ S.carrier ⊆ S.carrier :=
    fun u hu => ((XBOOLE_0.def4 _ _ _).mp hu).2
  refine ⟨hsubS, hne, ?_, ?_⟩
  · intro a b haS hbS ha hba
    have hbaL : ORDERS_2.le L b a := (full_subrelstr_le_iff hfull hbS haS).mp hba
    have hawb : WAYBEL_3.isWayBelow L a x :=
      ((AXIOMS.sep_iff _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp ha).1).2
    have hbwb : WAYBEL_3.isWayBelow L b x :=
      WAYBEL_3.th2 hP.2.1 (hsub.1 b hbS) (hsub.1 a haS) hx hx hbaL hawb (hP.1 x hx)
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hsub.1 b hbS, hbwb⟩, hbS⟩
  · intro a b haS hbS ha hb
    obtain ⟨c, _, hc, hac, hbc⟩ := hdirL a b (hsub.1 a haS) (hsub.1 b hbS) ha hb
    have hcS : c ∈ S.carrier := hsubS c hc
    exact ⟨c, hcS, hc, (full_subrelstr_le_iff hfull haS hcS).mpr hac,
      (full_subrelstr_le_iff hfull hbS hcS).mpr hbc⟩

/-- `WAYBEL23:def 10` (`Def10`): `supMap L S : InclPoset (Ids S) → L` maps `I ↦ sup I L`. -/
noncomputable def supMap (L S : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (WAYBEL_0.Ids S) L.carrier)
    (fun p => ∃ I, I ∈ WAYBEL_0.Ids S ∧ p = TARSKI.pair I (YELLOW_0.sup I L))

/-- Helper: every ideal `I` of a full `SubRelStr S` of `L` is a non-empty directed subset of `L`. -/
private theorem ideal_subrelstr_directed_L {L S : RelStr.{u}}
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal S I) :
    I ⊆ L.carrier ∧ I ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L I := by
  refine ⟨XBOOLE_1.th1 hI.1 hsub.1, hI.2.1, fun a b _ _ ha hb => ?_⟩
  obtain ⟨c, hcS, hcI, hac, hbc⟩ := hI.2.2.2 a b (hI.1 a ha) (hI.1 b hb) ha hb
  exact ⟨c, hsub.1 c hcS, hcI,
    (full_subrelstr_le_iff hfull (hI.1 a ha) hcS).mp hac,
    (full_subrelstr_le_iff hfull (hI.1 b hb) hcS).mp hbc⟩

theorem supMap_isFunctionOf {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    FUNCT_2.isFunctionOf (supMap L S) (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier L.carrier := by
  have hrel : RELAT_1.isRelation (supMap L S) := fun p hp => by
    obtain ⟨I, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨I, YELLOW_0.sup I L, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (supMap L S) := fun x y1 y2 h1 h2 => by
    obtain ⟨I1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨I2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom (supMap L S) = WAYBEL_0.Ids S := by
    apply TARSKI.extensionality; intro I
    constructor
    · intro hI
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ I).mp hI
      obtain ⟨I', hI', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hI'
    · intro hI
      have hIid : WAYBEL_0.isIdeal S I := (mem_Ids_iff.mp hI).2
      have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
      have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIL hIne hIdir
      exact (RELAT_1.dom_iff _ I).mpr ⟨YELLOW_0.sup I L,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hI, (YELLOW_0.def9 hexI).1⟩, I, hI, rfl⟩⟩
  have hempty : L.carrier = (∅ : TarskiSet.{u}) → supMap L S = (∅ : TarskiSet.{u}) := fun h0 => by
    apply TARSKI.extensionality; intro p
    exact ⟨fun hp => by
      have hp1 := ((AXIOMS.sep_iff _ _ _).mp hp).1
      obtain ⟨I, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      have h2 := (ZFMISC_1.th87.mp hp1).2
      rw [h0] at h2; exact False.elim ((XBOOLE_0.empty_iff _).mp h2),
      fun hp => False.elim ((XBOOLE_0.empty_iff _).mp hp)⟩
  exact ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩, fun _ => hdom, hempty⟩

theorem supMap_apply {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal S I) :
    FUNCT_1.apply (supMap L S) I = YELLOW_0.sup I L := by
  have hf := supMap_isFunctionOf hP hup hsub hfull
  have hImem : I ∈ WAYBEL_0.Ids S := mem_Ids_iff.mpr ⟨hI.1, hI⟩
  have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hI
  have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIL hIne hIdir
  have hpair : TARSKI.pair I (YELLOW_0.sup I L) ∈ supMap L S :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hImem, (YELLOW_0.def9 hexI).1⟩, I, hImem, rfl⟩
  exact FUNCT_1.apply_of_mem hf.1.1.2 hpair

/-- `WAYBEL23:def 11` (`Def11`): `idsMap L S : InclPoset (Ids S) → InclPoset (Ids L)`
maps `I ↦ downarrow L I`. -/
noncomputable def idsMap (L S : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (WAYBEL_0.Ids S) (WAYBEL_0.Ids L))
    (fun p => ∃ I, I ∈ WAYBEL_0.Ids S ∧ p = TARSKI.pair I (WAYBEL_0.downarrow L I))

private theorem downarrow_ideal_in_Ids {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal S I) :
    WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L I) := by
  have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hI
  have hsubL : WAYBEL_0.downarrow L I ⊆ L.carrier := WAYBEL_0.downarrow_sub L I
  have hne : WAYBEL_0.downarrow L I ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hIne
    have ham : a ∈ WAYBEL_0.downarrow L I :=
      (WAYBEL_0.def15 (hIL a ha)).mpr ⟨a, hIL a ha, hP.1 a (hIL a ha), ha⟩
    rw [hemp] at ham; exact (XBOOLE_0.empty_iff _).mp ham
  have hlow : WAYBEL_0.isLower L (WAYBEL_0.downarrow L I) := by
    intro a b haL hbL ha hba
    obtain ⟨c, hcL, hac, hcI⟩ := (WAYBEL_0.def15 haL).mp ha
    exact (WAYBEL_0.def15 hbL).mpr ⟨c, hcL, hP.2.1 b a c hbL haL hcL hba hac, hcI⟩
  have hdir : WAYBEL_0.isDirected L (WAYBEL_0.downarrow L I) := by
    intro a b haL hbL ha hb
    obtain ⟨c1, hc1L, hac1, hc1I⟩ := (WAYBEL_0.def15 haL).mp ha
    obtain ⟨c2, hc2L, hbc2, hc2I⟩ := (WAYBEL_0.def15 hbL).mp hb
    obtain ⟨c, hcL, hcI, hc1c, hc2c⟩ := hIdir c1 c2 hc1L hc2L hc1I hc2I
    have hcD : c ∈ WAYBEL_0.downarrow L I := (WAYBEL_0.def15 hcL).mpr ⟨c, hcL, hP.1 c hcL, hcI⟩
    exact ⟨c, hcL, hcD, hP.2.1 a c1 c haL hc1L hcL hac1 hc1c, hP.2.1 b c2 c hbL hc2L hcL hbc2 hc2c⟩
  exact ⟨hsubL, hne, hlow, hdir⟩

theorem idsMap_isFunctionOf {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    FUNCT_2.isFunctionOf (idsMap L S)
      (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := by
  have hrel : RELAT_1.isRelation (idsMap L S) := fun p hp => by
    obtain ⟨I, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨I, WAYBEL_0.downarrow L I, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (idsMap L S) := fun x y1 y2 h1 h2 => by
    obtain ⟨I1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨I2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom (idsMap L S) = WAYBEL_0.Ids S := by
    apply TARSKI.extensionality; intro I
    constructor
    · intro hI
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ I).mp hI
      obtain ⟨I', hI', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hI'
    · intro hI
      have hId := downarrow_ideal_in_Ids hP hsub hfull (mem_Ids_iff.mp hI).2
      have hIm : WAYBEL_0.downarrow L I ∈ WAYBEL_0.Ids L := mem_Ids_iff.mpr ⟨hId.1, hId⟩
      exact (RELAT_1.dom_iff _ I).mpr ⟨WAYBEL_0.downarrow L I,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hI, hIm⟩, I, hI, rfl⟩⟩
  have hempty : WAYBEL_0.Ids L = (∅ : TarskiSet.{u}) → idsMap L S = (∅ : TarskiSet.{u}) := fun h0 => by
    apply TARSKI.extensionality; intro p
    exact ⟨fun hp => by
      have hp1 := ((AXIOMS.sep_iff _ _ _).mp hp).1
      obtain ⟨I, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      have h2 := (ZFMISC_1.th87.mp hp1).2
      rw [h0] at h2; exact False.elim ((XBOOLE_0.empty_iff _).mp h2),
      fun hp => False.elim ((XBOOLE_0.empty_iff _).mp hp)⟩
  exact ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩, fun _ => hdom, hempty⟩

theorem idsMap_apply {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal S I) :
    FUNCT_1.apply (idsMap L S) I = WAYBEL_0.downarrow L I := by
  have hf := idsMap_isFunctionOf hP hsub hfull
  have hImem : I ∈ WAYBEL_0.Ids S := mem_Ids_iff.mpr ⟨hI.1, hI⟩
  have hId := downarrow_ideal_in_Ids hP hsub hfull hI
  have hpair : TARSKI.pair I (WAYBEL_0.downarrow L I) ∈ idsMap L S :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨ZFMISC_1.th87.mpr ⟨hImem, mem_Ids_iff.mpr ⟨hId.1, hId⟩⟩, I, hImem, rfl⟩
  exact FUNCT_1.apply_of_mem hf.1.1.2 hpair

/-- Cluster registrations: `subrelstr L B` preserves reflexive, transitive, antisymmetric. -/
theorem reg_subrelstr_reflexive {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) : ORDERS_2.isReflexive (YELLOW_0.subrelstr L B) :=
  fun x hx => (subrelstr_le_iff hx hx).mpr (hr x (hB x hx))

theorem reg_subrelstr_transitive {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) : ORDERS_2.isTransitive (YELLOW_0.subrelstr L B) :=
  fun x y z hx hy hz hxy hyz =>
    (subrelstr_le_iff hx hz).mpr
      (ht x y z (hB x hx) (hB y hy) (hB z hz)
        ((subrelstr_le_iff hx hy).mp hxy) ((subrelstr_le_iff hy hz).mp hyz))

theorem reg_subrelstr_antisymmetric {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) : ORDERS_2.isAntisymmetric (YELLOW_0.subrelstr L B) :=
  fun x y hx hy hxy hyx =>
    ha x y (hB x hx) (hB y hy) ((subrelstr_le_iff hx hy).mp hxy) ((subrelstr_le_iff hy hx).mp hyx)

/-- `WAYBEL23:def 12` (`Def12`): `baseMapFn L B : L → InclPoset (Ids (subrelstr L B))`,
`x ↦ waybelow x ∩ B`. -/
noncomputable def baseMapFn (L : RelStr.{u}) (B : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product L.carrier (WAYBEL_0.Ids (YELLOW_0.subrelstr L B)))
    (fun p => ∃ x, x ∈ L.carrier ∧ p = TARSKI.pair x (WAYBEL_3.waybelow L x ∩ B))

theorem baseMapFn_isFunctionOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hjc : isJoinClosed L B)
    (hbot : YELLOW_0.Bottom L ∈ B) :
    FUNCT_2.isFunctionOf (baseMapFn L B) L.carrier
      (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))).carrier := by
  have hrel : RELAT_1.isRelation (baseMapFn L B) := fun p hp => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨x, WAYBEL_3.waybelow L x ∩ B, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (baseMapFn L B) := fun x y1 y2 h1 h2 => by
    obtain ⟨x1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom (baseMapFn L B) = L.carrier := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
      obtain ⟨x', hx', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hx'
    · intro hx
      have hId := th50 (S := YELLOW_0.subrelstr L B) hP hSup hlb ⟨hB, XBOOLE_1.th17⟩ rfl hbot hjc hx
      have hIm : WAYBEL_3.waybelow L x ∩ B ∈ WAYBEL_0.Ids (YELLOW_0.subrelstr L B) :=
        mem_Ids_iff.mpr ⟨hId.1, hId⟩
      exact (RELAT_1.dom_iff _ x).mpr ⟨WAYBEL_3.waybelow L x ∩ B,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hIm⟩, x, hx, rfl⟩⟩
  have hempty : WAYBEL_0.Ids (YELLOW_0.subrelstr L B) = (∅ : TarskiSet.{u}) → baseMapFn L B = (∅ : TarskiSet.{u}) := fun h0 => by
    apply TARSKI.extensionality; intro p
    exact ⟨fun hp => by
      have hp1 := ((AXIOMS.sep_iff _ _ _).mp hp).1
      obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      have h2 := (ZFMISC_1.th87.mp hp1).2
      rw [h0] at h2; exact False.elim ((XBOOLE_0.empty_iff _).mp h2),
      fun hp => False.elim ((XBOOLE_0.empty_iff _).mp hp)⟩
  exact ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩, fun _ => hdom, hempty⟩

theorem baseMapFn_apply {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hjc : isJoinClosed L B)
    (hbot : YELLOW_0.Bottom L ∈ B) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    FUNCT_1.apply (baseMapFn L B) x = WAYBEL_3.waybelow L x ∩ B := by
  have hf := baseMapFn_isFunctionOf hP hSup hlb hB hjc hbot
  have hId := th50 (S := YELLOW_0.subrelstr L B) hP hSup hlb ⟨hB, XBOOLE_1.th17⟩ rfl hbot hjc hx
  have hIm : WAYBEL_3.waybelow L x ∩ B ∈ WAYBEL_0.Ids (YELLOW_0.subrelstr L B) :=
    mem_Ids_iff.mpr ⟨hId.1, hId⟩
  have hpair : TARSKI.pair x (WAYBEL_3.waybelow L x ∩ B) ∈ baseMapFn L B :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hIm⟩, x, hx, rfl⟩
  exact FUNCT_1.apply_of_mem hf.1.1.2 hpair

/-- `WAYBEL23:51` (`Th51`): `dom (supMap L S) = Ids S ∧ rng (supMap L S) ⊆ L.carrier`. -/
theorem th51 {L S : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    RELAT_1.dom (supMap L S) = WAYBEL_0.Ids S ∧ RELAT_1.rng (supMap L S) ⊆ L.carrier :=
  let hf := supMap_isFunctionOf hP hup hsub hfull
  ⟨hf.2.1 hLne, fun y hy => let ⟨_, hp⟩ := (RELAT_1.rng_iff _ y).mp hy; (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2⟩

/-- `WAYBEL23:52` (`Th52`): `x ∈ dom (supMap L S) ↔ x isIdeal S`. -/
theorem th52 {L S : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) (x : TarskiSet.{u}) :
    x ∈ RELAT_1.dom (supMap L S) ↔ WAYBEL_0.isIdeal S x := by
  rw [(th51 hLne hP hup hsub hfull).1, mem_Ids_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `WAYBEL23:53` (`Th53`): `dom (idsMap L S) = Ids S ∧ rng (idsMap L S) ⊆ Ids L`. -/
theorem th53 {L S : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    RELAT_1.dom (idsMap L S) = WAYBEL_0.Ids S ∧ RELAT_1.rng (idsMap L S) ⊆ WAYBEL_0.Ids L := by
  have hf := idsMap_isFunctionOf hP hsub hfull
  have hIdsL_ne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    have hId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L x) :=
      ⟨WAYBEL_0.downarrow_sub L _, fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)),
       fun a b ha hb haD hba => (WAYBEL_0.th17 hx hb).mpr (hP.2.1 b a x hb ha hx hba ((WAYBEL_0.th17 hx ha).mp haD)),
       fun a b ha hb haD hbD => ⟨x, hx, (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx),
         (WAYBEL_0.th17 hx ha).mp haD, (WAYBEL_0.th17 hx hb).mp hbD⟩⟩
    have hmem : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L := mem_Ids_iff.mpr ⟨hId.1, hId⟩
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  exact ⟨hf.2.1 hIdsL_ne, fun y hy => let ⟨_, hp⟩ := (RELAT_1.rng_iff _ y).mp hy; (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2⟩

/-- `WAYBEL23:54` (`Th54`): `x ∈ dom (idsMap L S) ↔ x isIdeal S`. -/
theorem th54 {L S : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) (x : TarskiSet.{u}) :
    x ∈ RELAT_1.dom (idsMap L S) ↔ WAYBEL_0.isIdeal S x := by
  rw [(th53 hLne hP hsub hfull).1, mem_Ids_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `WAYBEL23:55` (`Th55`): `x ∈ rng (idsMap L S) → x isIdeal L`. -/
theorem th55 {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) {x : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.rng (idsMap L S)) : WAYBEL_0.isIdeal L x :=
  (mem_Ids_iff.mp (let ⟨_, hp⟩ := (RELAT_1.rng_iff _ x).mp hx; (ZFMISC_1.th87.mp ((idsMap_isFunctionOf hP hsub hfull).1.2 _ hp)).2)).2

/-- `WAYBEL23:56` (unlabeled `Th56`): `dom (baseMapFn L B) = L.carrier ∧ rng (baseMapFn L B) ⊆ Ids (subrelstr L B)`. -/
theorem th56 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    RELAT_1.dom (baseMapFn L B) = L.carrier ∧
      RELAT_1.rng (baseMapFn L B) ⊆ WAYBEL_0.Ids (YELLOW_0.subrelstr L B) := by
  have hf := baseMapFn_isFunctionOf hP hSup hlb hB hjc hbot
  have hIdsB_ne : WAYBEL_0.Ids (YELLOW_0.subrelstr L B) ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hId := th50 (S := YELLOW_0.subrelstr L B) hP hSup hlb ⟨hB, XBOOLE_1.th17⟩ rfl hbot hjc (hB _ hbot)
    have hmem : WAYBEL_3.waybelow L (YELLOW_0.Bottom L) ∩ B ∈ WAYBEL_0.Ids (YELLOW_0.subrelstr L B) :=
      mem_Ids_iff.mpr ⟨hId.1, hId⟩
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  exact ⟨hf.2.1 hIdsB_ne, fun y hy => let ⟨_, hp⟩ := (RELAT_1.rng_iff _ y).mp hy; (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2⟩

/-- `WAYBEL23:57` (unlabeled `Th57`): `x ∈ rng (baseMapFn L B) → x isIdeal (subrelstr L B)`. -/
theorem th57 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) {x : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.rng (baseMapFn L B)) : WAYBEL_0.isIdeal (YELLOW_0.subrelstr L B) x :=
  (mem_Ids_iff.mp ((th56 hP hSup hlb hB hjc hbot).2 x hx)).2

/-- `WAYBEL23:58` (`Th58`): `supMap L S` is monotone. -/
theorem th58 {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) L (supMap L S) := by
  intro I J hI hJ hIJ
  have hIid := (mem_Ids_iff.mp hI).2
  have hJid := (mem_Ids_iff.mp hJ).2
  have hIsubJ : I ⊆ J := (YELLOW_1.InclPoset_le.mp hIJ).2.2
  rw [supMap_apply hP hup hsub hfull hIid, supMap_apply hP hup hsub hfull hJid]
  have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
  have ⟨hJL, hJne, hJdir⟩ := ideal_subrelstr_directed_L hsub hfull hJid
  have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIL hIne hIdir
  have hexJ := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup J hJL hJne hJdir
  exact YELLOW_0.th34 hIsubJ hexI hexJ

/-- `WAYBEL23:59` (`Th59`): `idsMap L S` is monotone. -/
theorem th59 {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids S))
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (idsMap L S) := by
  intro I J hI hJ hIJ
  have hIid := (mem_Ids_iff.mp hI).2
  have hJid := (mem_Ids_iff.mp hJ).2
  have hIsubJ : I ⊆ J := (YELLOW_1.InclPoset_le.mp hIJ).2.2
  rw [idsMap_apply hP hsub hfull hIid, idsMap_apply hP hsub hfull hJid]
  have hI' := downarrow_ideal_in_Ids hP hsub hfull hIid
  have hJ' := downarrow_ideal_in_Ids hP hsub hfull hJid
  refine YELLOW_1.InclPoset_le.mpr
    ⟨mem_Ids_iff.mpr ⟨hI'.1, hI'⟩, mem_Ids_iff.mpr ⟨hJ'.1, hJ'⟩, fun u hu => ?_⟩
  have huL := hI'.1 u hu
  obtain ⟨v, hvL, huv, hvI⟩ := (WAYBEL_0.def15 huL).mp hu
  exact (WAYBEL_0.def15 huL).mpr ⟨v, hvL, huv, hIsubJ v hvI⟩

/-- `WAYBEL23:60` (`Th60`): `baseMapFn L B` is monotone. -/
theorem th60 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    ORDERS_3.isMonotone L (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B)))
      (baseMapFn L B) := by
  intro x y hx hy hxy
  rw [baseMapFn_apply hP hSup hlb hB hjc hbot hx, baseMapFn_apply hP hSup hlb hB hjc hbot hy]
  have hIdx := th50 (S := YELLOW_0.subrelstr L B) hP hSup hlb ⟨hB, XBOOLE_1.th17⟩ rfl hbot hjc hx
  have hIdy := th50 (S := YELLOW_0.subrelstr L B) hP hSup hlb ⟨hB, XBOOLE_1.th17⟩ rfl hbot hjc hy
  refine YELLOW_1.InclPoset_le.mpr
    ⟨mem_Ids_iff.mpr ⟨hIdx.1, hIdx⟩, mem_Ids_iff.mpr ⟨hIdy.1, hIdy⟩, fun u hu => ?_⟩
  obtain ⟨huwb, huB⟩ := (XBOOLE_0.def4 _ _ _).mp hu
  obtain ⟨huL, hwb⟩ := (AXIOMS.sep_iff _ _ _).mp huwb
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨huL, WAYBEL_3.th2 hP.2.1 huL huL hx hy (hP.1 u huL) hwb hxy⟩, huB⟩

/-- Cluster registrations: `supMap`, `idsMap`, `baseMapFn` are monotone. -/
theorem reg_supMap_monotone {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) L (supMap L S) :=
  th58 hP hup hsub hfull

theorem reg_idsMap_monotone {L S : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Ids S))
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (idsMap L S) :=
  th59 hP hsub hfull

theorem reg_baseMapFn_monotone {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {B : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hjc : isJoinClosed L B)
    (hbot : YELLOW_0.Bottom L ∈ B) :
    ORDERS_3.isMonotone L (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B)))
      (baseMapFn L B) :=
  th60 hP hSup hlb hB hjc hbot

-- =========================================================================
-- Section 5: Proposition 4.3, Proposition 4.4, and Weight (Th61–Th74, Lm4–Lm5)
-- =========================================================================

/-- Helper: `InclPoset (Ids S)` is complete for any lower-bounded sup-semilattice `S`. -/
private theorem InclPoset_Ids_complete {S : RelStr.{u}} (hP : ORDERS_2.isPoset S)
    (hSup : LATTICE3.withSuprema S) (hlb : YELLOW_0.isLowerBounded S) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) := by
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  intro X
  have hbot_ex := YELLOW_0.th42 hlb hP.2.2
  have hbot_mem : YELLOW_0.Bottom S ∈ S.carrier := (YELLOW_0.def9 hbot_ex.1).1
  let X' := X ∩ IP.carrier
  have hX' : X' ⊆ IP.carrier := fun u hu => ((XBOOLE_0.def4 _ _ _).mp hu).2
  let D := WAYBEL_0.downarrow S (WAYBEL_0.finsups S (TARSKI.union X'))
  have hD_sub : D ⊆ S.carrier := WAYBEL_0.downarrow_sub S _
  have hD_ne : D ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hbfs : YELLOW_0.Bottom S ∈ WAYBEL_0.finsups S (TARSKI.union X') :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hbot_mem, ∅, FINSET_1.empty_isFinite,
        fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), hbot_ex.1, rfl⟩
    have hbm : YELLOW_0.Bottom S ∈ D :=
      (WAYBEL_0.def15 hbot_mem).mpr ⟨YELLOW_0.Bottom S, hbot_mem, hP.1 _ hbot_mem, hbfs⟩
    rw [hemp] at hbm; exact (XBOOLE_0.empty_iff _).mp hbm
  have hD_low : WAYBEL_0.isLower S D := by
    intro a b ha hb haD hba
    obtain ⟨c, hc, hac, hcfs⟩ := (WAYBEL_0.def15 ha).mp haD
    exact (WAYBEL_0.def15 hb).mpr ⟨c, hc, hP.2.1 b a c hb ha hc hba hac, hcfs⟩
  have hD_dir : WAYBEL_0.isDirected S D := by
    intro a b ha hb haD hbD
    obtain ⟨c1, hc1, hac1, hfs1⟩ := (WAYBEL_0.def15 ha).mp haD
    obtain ⟨c2, hc2, hbc2, hfs2⟩ := (WAYBEL_0.def15 hb).mp hbD
    obtain ⟨_, F1, hF1fin, hF1U, hex1, rfl⟩ := (AXIOMS.sep_iff _ _ c1).mp hfs1
    obtain ⟨_, F2, hF2fin, hF2U, hex2, rfl⟩ := (AXIOMS.sep_iff _ _ c2).mp hfs2
    have hF12fin : FINSET_1.isFinite (F1 ∪ F2) := FINSET_1.union_isFinite hF1fin hF2fin
    have hF12U : F1 ∪ F2 ⊆ TARSKI.union X' := XBOOLE_1.th8 hF1U hF2U
    obtain ⟨j, hjS, hc1j, hc2j, hleast⟩ := hSup.2 _ _ hc1 hc2
    have h1spec := YELLOW_0.def9 hex1
    have h2spec := YELLOW_0.def9 hex2
    have hex12 : YELLOW_0.exSupOf (F1 ∪ F2) S := (YELLOW_0.th15 hP.2.2 _).mpr <| by
      refine ⟨j, hjS, ?_, ?_⟩
      · intro u huS hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with hu1 | hu2
        · exact hP.2.1 u _ j huS hc1 hjS (h1spec.2.1 u huS hu1) hc1j
        · exact hP.2.1 u _ j huS hc2 hjS (h2spec.2.1 u huS hu2) hc2j
      · intro w hw hub
        exact hleast w hw
          (h1spec.2.2.1 w hw (fun u huS hu1 => hub u huS ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu1))))
          (h2spec.2.2.1 w hw (fun u huS hu2 => hub u huS ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hu2))))
    have hj_eq : j = YELLOW_0.sup (F1 ∪ F2) S := by
      refine (YELLOW_0.def9 hex12).2.2.2 j hjS ?_ ?_
      · intro u huS hu
        rcases (XBOOLE_0.def3 _ _ _).mp hu with hu1 | hu2
        · exact hP.2.1 u _ j huS hc1 hjS (h1spec.2.1 u huS hu1) hc1j
        · exact hP.2.1 u _ j huS hc2 hjS (h2spec.2.1 u huS hu2) hc2j
      · intro w hw hub
        exact hleast w hw
          (h1spec.2.2.1 w hw (fun u huS hu1 => hub u huS ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu1))))
          (h2spec.2.2.1 w hw (fun u huS hu2 => hub u huS ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hu2))))
    have hj_fs : j ∈ WAYBEL_0.finsups S (TARSKI.union X') :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hjS, F1 ∪ F2, hF12fin, hF12U, hex12, hj_eq⟩
    have hj_D : j ∈ D := (WAYBEL_0.def15 hjS).mpr ⟨j, hjS, hP.1 j hjS, hj_fs⟩
    exact ⟨j, hjS, hj_D, hP.2.1 a _ j ha hc1 hjS hac1 hc1j, hP.2.1 b _ j hb hc2 hjS hbc2 hc2j⟩
  have hD_in_IP : D ∈ IP.carrier := mem_Ids_iff.mpr ⟨hD_sub, ⟨hD_sub, hD_ne, hD_low, hD_dir⟩⟩
  have hD_ub : LATTICE3.isSetLEThan IP X D := by
    intro I hI hIX
    have hIX' : I ∈ X' := (XBOOLE_0.def4 _ _ _).mpr ⟨hIX, hI⟩
    refine YELLOW_1.InclPoset_le.mpr ⟨hI, hD_in_IP, fun x hxI => ?_⟩
    have hxS : x ∈ S.carrier := (mem_Ids_iff.mp hI).1 x hxI
    have hxU : x ∈ TARSKI.union X' := (TARSKI.def4 X' x).mpr ⟨I, hxI, hIX'⟩
    have hsing_ex := (YELLOW_0.th38 hP.1 hP.2.2 hxS).1
    have hsing_eq : x = YELLOW_0.sup (TARSKI.singleton x) S := (YELLOW_0.th39 hP.1 hP.2.2 hxS).1.symm
    have hx_fs : x ∈ WAYBEL_0.finsups S (TARSKI.union X') :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hxS, TARSKI.singleton x, FINSET_1.singleton_isFinite x,
        fun u hu => by rw [(TARSKI.def1 x u).mp hu]; exact hxU, hsing_ex, hsing_eq⟩
    exact (WAYBEL_0.def15 hxS).mpr ⟨x, hxS, hP.1 x hxS, hx_fs⟩
  refine ⟨D, hD_in_IP, hD_ub, fun J hJ hJub => ?_⟩
  refine YELLOW_1.InclPoset_le.mpr ⟨hD_in_IP, hJ, fun x hxD => ?_⟩
  have hJ_id := (mem_Ids_iff.mp hJ).2
  have hU_sub_J : TARSKI.union X' ⊆ J := by
    intro z hz
    obtain ⟨I, hzI, hIX'⟩ := (TARSKI.def4 X' z).mp hz
    obtain ⟨hIX, hI⟩ := (XBOOLE_0.def4 _ _ _).mp hIX'
    exact (YELLOW_1.InclPoset_le.mp (hJub I hI hIX)).2.2 z hzI
  have hxS : x ∈ S.carrier := hD_sub x hxD
  obtain ⟨y, hyS, hxy, hyfs⟩ := (WAYBEL_0.def15 hxS).mp hxD
  obtain ⟨_, F, hFfin, hFU, hexF, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hyfs
  have hFJ : F ⊆ J := XBOOLE_1.th1 hFU hU_sub_J
  have hF_ub_J : ∃ u, u ∈ S.carrier ∧ u ∈ J ∧ LATTICE3.isSetLEThan S F u := by
    revert hFJ
    refine FINSET_1.sch_Finite (A := F) (fun G => G ⊆ J →
      ∃ u, u ∈ S.carrier ∧ u ∈ J ∧ LATTICE3.isSetLEThan S G u) hFfin ?_ ?_
    · intro _
      obtain ⟨u0, hu0⟩ := XBOOLE_0.th7 hJ_id.2.1
      exact ⟨u0, hJ_id.1 u0 hu0, hu0, fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    · intro a B _ _ ih hsub'
      have haJ : a ∈ J := hsub' a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
      have hBJ : B ⊆ J := fun b hb => hsub' b ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hb))
      obtain ⟨u, huS, huJ, hub⟩ := ih hBJ
      obtain ⟨v, hvS, hvJ, hav, huv⟩ := hJ_id.2.2.2 a u (hJ_id.1 a haJ) huS haJ huJ
      refine ⟨v, hvS, hvJ, fun w hwS hw => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hw with hwB | hwa
      · exact hP.2.1 w u v hwS huS hvS (hub w hwS hwB) huv
      · rw [(TARSKI.def1 a w).mp hwa]; exact hav
  obtain ⟨u, huS, huJ, hub⟩ := hF_ub_J
  have hsupF_le_u : ORDERS_2.le S (YELLOW_0.sup F S) u := (YELLOW_0.def9 hexF).2.2.1 u huS hub
  exact hJ_id.2.2.1 u x huS hxS huJ (hP.2.1 x (YELLOW_0.sup F S) u hxS hyS huS hxy hsupF_le_u)

/-- `WAYBEL23:61` (`Th61`): For a lower-bounded continuous sup-semilattice `L` and
`with_bottom CLbasis B`, `idsMap L (subrelstr L B)` is `sups-preserving`. -/
theorem th61 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_0.isSupsPreserving
      (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B)))
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
      (idsMap L (YELLOW_0.subrelstr L B)) := by
  let S := YELLOW_0.subrelstr L B
  let IPS := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  let IPL := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hBne : B ≠ (∅ : TarskiSet.{u}) := reg_withBottom_nonempty hbot
  have hPS : ORDERS_2.isPoset S := isPoset_subrelstr hB hP
  have hSupS : LATTICE3.withSuprema S := th26 hP.2.1 hP.2.2 hSup hB hBne hjc
  have hlbS : YELLOW_0.isLowerBounded S := th42 hlb hP.2.2 hB hbot
  have hIPC_L : LATTICE3.isCompletePoset IPL := InclPoset_Ids_complete hP hSup hlb
  have hIPPL : ORDERS_2.isPoset IPL := YELLOW_1.InclPoset_poset _
  have hhf := idsMap_isFunctionOf hP hsub hfull
  intro X hX hexX
  have hImg_sub : RELAT_1.image (idsMap L S) X ⊆ IPL.carrier := fun y hy => by
    obtain ⟨x, hpair, _⟩ := (RELAT_1.def13 _ _ _).mp hy
    exact (ZFMISC_1.th87.mp (hhf.1.2 _ hpair)).2
  have hexImg : YELLOW_0.exSupOf (RELAT_1.image (idsMap L S) X) IPL :=
    (YELLOW_0.th17 hIPC_L hIPPL.2.2 _).1
  refine ⟨hexImg, ?_⟩
  have hsupX_mem : YELLOW_0.sup X IPS ∈ WAYBEL_0.Ids S := (YELLOW_0.def9 hexX).1
  have hsupX_id : WAYBEL_0.isIdeal S (YELLOW_0.sup X IPS) := (mem_Ids_iff.mp hsupX_mem).2
  rw [idsMap_apply hP hsub hfull hsupX_id]
  rw [th6 hP hSup hlb hImg_sub, th6 hPS hSupS hlbS hX]
  -- Goal: downarrow L (finsups L (union (image (idsMap L S) X))) = downarrow L (downarrow S (finsups S (union X)))
  have hUX_sub_B : TARSKI.union X ⊆ B := fun u hu => by
    obtain ⟨I, huI, hIX⟩ := (TARSKI.def4 X u).mp hu
    exact (mem_Ids_iff.mp (hX I hIX)).1 u huI
  have hjoinS : YELLOW_0.isJoinInheriting L S := fun x y hx hy hex => hjc x y hx hy hex
  have hbotS : YELLOW_0.Bottom L ∈ S.carrier := hbot
  have hfs_sub : WAYBEL_0.finsups S (TARSKI.union X) ⊆ WAYBEL_0.finsups L (TARSKI.union X) :=
    th5 hP hSup hlb hsub hfull hjoinS hbotS hUX_sub_B
  -- Also finsups L (union X) ⊆ finsups L (union (image (idsMap L S) X))
  have hU_sub_UImg : TARSKI.union X ⊆ TARSKI.union (RELAT_1.image (idsMap L S) X) := by
    intro u hu
    obtain ⟨I, huI, hIX⟩ := (TARSKI.def4 X u).mp hu
    have hIid := (mem_Ids_iff.mp (hX I hIX)).2
    have hImem_img : WAYBEL_0.downarrow L I ∈ RELAT_1.image (idsMap L S) X := by
      have hId := downarrow_ideal_in_Ids hP hsub hfull hIid
      exact (RELAT_1.def13 _ _ _).mpr ⟨I,
        (AXIOMS.sep_iff _ _ _).mpr
          ⟨ZFMISC_1.th87.mpr ⟨hX I hIX, mem_Ids_iff.mpr ⟨hId.1, hId⟩⟩, I, hX I hIX, rfl⟩, hIX⟩
    have huL : u ∈ L.carrier := hB u (hIid.1 u huI)
    have huD : u ∈ WAYBEL_0.downarrow L I := (WAYBEL_0.def15 huL).mpr ⟨u, huL, hP.1 u huL, huI⟩
    exact (TARSKI.def4 _ u).mpr ⟨WAYBEL_0.downarrow L I, huD, hImem_img⟩
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.downarrow_sub L _ x hx
    obtain ⟨y, hyL, hxy, hyfs⟩ := (WAYBEL_0.def15 hxL).mp hx
    obtain ⟨_, F, hFfin, hFU, hexF, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hyfs
    -- Each u ∈ F is ≤ some v ∈ union X, so finite F has a finite G ⊆ union X with sup F L ≤ sup G L
    have hexG : ∃ G, FINSET_1.isFinite G ∧ G ⊆ TARSKI.union X ∧
        YELLOW_0.exSupOf G S ∧ ORDERS_2.le L (YELLOW_0.sup F L) (YELLOW_0.sup G S) := by
      revert hFU hexF
      refine FINSET_1.sch_Finite (A := F) (fun F0 => F0 ⊆ TARSKI.union (RELAT_1.image (idsMap L S) X) →
        YELLOW_0.exSupOf F0 L → ∃ G, FINSET_1.isFinite G ∧ G ⊆ TARSKI.union X ∧
          YELLOW_0.exSupOf G S ∧ ORDERS_2.le L (YELLOW_0.sup F0 L) (YELLOW_0.sup G S)) hFfin ?_ ?_
      · intro _ _
        have hbot_exL := YELLOW_0.th42 hlb hP.2.2
        have hbot_exS := YELLOW_0.th42 hlbS hPS.2.2
        have hbot_eq : YELLOW_0.Bottom S = YELLOW_0.Bottom L := by
          have h1 : ORDERS_2.le L (YELLOW_0.Bottom L) (YELLOW_0.Bottom S) :=
            (YELLOW_0.def9 hbot_exL.1).2.2.1 _ (hB _ (YELLOW_0.def9 hbot_exS.1).1)
              (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h))
          have h2 : ORDERS_2.le L (YELLOW_0.Bottom S) (YELLOW_0.Bottom L) :=
            (subrelstr_le_iff (YELLOW_0.def9 hbot_exS.1).1 hbot).mp
              ((YELLOW_0.def9 hbot_exS.1).2.2.1 _ hbot
                (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)))
          exact hP.2.2 _ _ (hB _ (YELLOW_0.def9 hbot_exS.1).1) (YELLOW_0.def9 hbot_exL.1).1 h2 h1
        have hle_bot : ORDERS_2.le L (YELLOW_0.sup (∅ : TarskiSet.{u}) L) (YELLOW_0.sup (∅ : TarskiSet.{u}) S) := by
          change ORDERS_2.le L (YELLOW_0.Bottom L) (YELLOW_0.Bottom S)
          rw [hbot_eq]; exact hP.1 _ (YELLOW_0.def9 hbot_exL.1).1
        exact ⟨∅, FINSET_1.empty_isFinite, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h),
          hbot_exS.1, hle_bot⟩
      · intro a F0 _ hF0F ih hsub' hexU
        have haU : a ∈ TARSKI.union (RELAT_1.image (idsMap L S) X) :=
          hsub' a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
        have hF0U : F0 ⊆ TARSKI.union (RELAT_1.image (idsMap L S) X) :=
          fun u hu => hsub' u ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hu))
        obtain ⟨J, haJ, hJimg⟩ := (TARSKI.def4 _ a).mp haU
        obtain ⟨I, hpair, hIX⟩ := (RELAT_1.def13 _ _ _).mp hJimg
        have hIid := (mem_Ids_iff.mp (hX I hIX)).2
        have hJeq : J = WAYBEL_0.downarrow L I := by
          have := FUNCT_1.apply_of_mem hhf.1.1.2 hpair
          rw [idsMap_apply hP hsub hfull hIid] at this; exact this.symm
        rw [hJeq] at haJ
        have haL : a ∈ L.carrier := WAYBEL_0.downarrow_sub L I a haJ
        obtain ⟨v, hvL, hav, hvI⟩ := (WAYBEL_0.def15 haL).mp haJ
        have hvB : v ∈ B := hIid.1 v hvI
        have hvUX : v ∈ TARSKI.union X := (TARSKI.def4 X v).mpr ⟨I, hvI, hIX⟩
        -- F0 is finite subset of L.carrier, so exSupOf F0 L
        have hF0L : F0 ⊆ L.carrier := fun u hu => by
          obtain ⟨J', huJ', hJ'img⟩ := (TARSKI.def4 _ u).mp (hF0U u hu)
          exact (mem_Ids_iff.mp (hImg_sub J' hJ'img)).1 u huJ'
        have hexF0 : YELLOW_0.exSupOf F0 L :=
          (finsup_in_joinInheriting hP hSup hlb ⟨fun _ h => h, fun _ h => h⟩
            (fun _ _ _ _ hex => (YELLOW_0.def9 hex).1) (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
            (FINSET_1.subset_isFinite hF0F hFfin) hF0L).1
        obtain ⟨G0, hG0fin, hG0UX, hexG0, hle0⟩ := ih hF0U hexF0
        have hG1fin : FINSET_1.isFinite (G0 ∪ TARSKI.singleton v) :=
          FINSET_1.union_isFinite hG0fin (FINSET_1.singleton_isFinite v)
        have hG1UX : G0 ∪ TARSKI.singleton v ⊆ TARSKI.union X := fun u hu => by
          rcases (XBOOLE_0.def3 _ _ _).mp hu with hu0 | huv
          · exact hG0UX u hu0
          · rw [(TARSKI.def1 v u).mp huv]; exact hvUX
        have hG1B : G0 ∪ TARSKI.singleton v ⊆ S.carrier := XBOOLE_1.th1 hG1UX hUX_sub_B
        have ⟨hexG1L, hsupG1_B⟩ := finsup_in_joinInheriting hP hSup hlb hsub hjoinS hbotS hG1fin hG1B
        have hexG1S : YELLOW_0.exSupOf (G0 ∪ TARSKI.singleton v) S :=
          (YELLOW_0.th15 hPS.2.2 _).mpr ⟨YELLOW_0.sup (G0 ∪ TARSKI.singleton v) L, hsupG1_B,
            fun u huS huG => (subrelstr_le_iff huS hsupG1_B).mpr
              ((YELLOW_0.def9 hexG1L).2.1 u (hB u huS) huG),
            fun b hbS hub => (subrelstr_le_iff hsupG1_B hbS).mpr
              ((YELLOW_0.def9 hexG1L).2.2.1 b (hB b hbS) (fun u _ huG =>
                (subrelstr_le_iff (hG1B u huG) hbS).mp (hub u (hG1B u huG) huG)))⟩
        have hsupG1_eq : YELLOW_0.sup (G0 ∪ TARSKI.singleton v) S =
            YELLOW_0.sup (G0 ∪ TARSKI.singleton v) L := by
          refine ((YELLOW_0.def9 hexG1S).2.2.2 _ hsupG1_B ?_ ?_).symm
          · intro u huS huG
            exact (subrelstr_le_iff huS hsupG1_B).mpr ((YELLOW_0.def9 hexG1L).2.1 u (hB u huS) huG)
          · intro b hbS hub
            exact (subrelstr_le_iff hsupG1_B hbS).mpr
              ((YELLOW_0.def9 hexG1L).2.2.1 b (hB b hbS) (fun u _ huG =>
                (subrelstr_le_iff (hG1B u huG) hbS).mp (hub u (hG1B u huG) huG)))
        refine ⟨G0 ∪ TARSKI.singleton v, hG1fin, hG1UX, hexG1S, ?_⟩
        rw [hsupG1_eq]
        refine (YELLOW_0.def9 hexU).2.2.1 _ (hB _ hsupG1_B) (fun u huL hu => ?_)
        rcases (XBOOLE_0.def3 _ _ _).mp hu with hu0 | hua
        · have hle_F0 : ORDERS_2.le L u (YELLOW_0.sup F0 L) := (YELLOW_0.def9 hexF0).2.1 u huL hu0
          have hG0_le_G1 : ORDERS_2.le L (YELLOW_0.sup G0 S) (YELLOW_0.sup (G0 ∪ TARSKI.singleton v) L) := by
            have hsupG0_B : YELLOW_0.sup G0 S ∈ B := (YELLOW_0.def9 hexG0).1
            exact (subrelstr_le_iff hsupG0_B hsupG1_B).mp
              ((YELLOW_0.def9 hexG0).2.2.1 _ hsupG1_B (fun w hwS hwG0 =>
                (subrelstr_le_iff hwS hsupG1_B).mpr
                  ((YELLOW_0.def9 hexG1L).2.1 w (hB w hwS) ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hwG0)))))
          exact hP.2.1 u _ _ huL (hB _ (YELLOW_0.def9 hexG0).1) (hB _ hsupG1_B)
            (hP.2.1 u _ _ huL (YELLOW_0.def9 hexF0).1 (hB _ (YELLOW_0.def9 hexG0).1) hle_F0 hle0) hG0_le_G1
        · rw [(TARSKI.def1 a u).mp hua]
          exact hP.2.1 a v _ haL hvL (hB _ hsupG1_B) hav
            ((YELLOW_0.def9 hexG1L).2.1 v hvL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl))))
    obtain ⟨G, hGfin, hGUX, hexGS, hleG⟩ := hexG
    have hsupGS_B : YELLOW_0.sup G S ∈ S.carrier := (YELLOW_0.def9 hexGS).1
    have hsupGS_fs : YELLOW_0.sup G S ∈ WAYBEL_0.finsups S (TARSKI.union X) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hsupGS_B, G, hGfin, hGUX, hexGS, rfl⟩
    have hsupGS_DS : YELLOW_0.sup G S ∈ WAYBEL_0.downarrow S (WAYBEL_0.finsups S (TARSKI.union X)) :=
      (WAYBEL_0.def15 hsupGS_B).mpr ⟨_, hsupGS_B, hPS.1 _ hsupGS_B, hsupGS_fs⟩
    exact (WAYBEL_0.def15 hxL).mpr
      ⟨YELLOW_0.sup G S, hB _ hsupGS_B, hP.2.1 x _ _ hxL hyL (hB _ hsupGS_B) hxy hleG, hsupGS_DS⟩
  · intro hx
    have hxL : x ∈ L.carrier := WAYBEL_0.downarrow_sub L _ x hx
    obtain ⟨y, hyL, hxy, hyDS⟩ := (WAYBEL_0.def15 hxL).mp hx
    have hyB : y ∈ S.carrier := WAYBEL_0.downarrow_sub S _ y hyDS
    obtain ⟨z, hzB, hyzS, hzfsS⟩ := (WAYBEL_0.def15 hyB).mp hyDS
    have hyzL : ORDERS_2.le L y z := (subrelstr_le_iff hyB hzB).mp hyzS
    have hzfsL : z ∈ WAYBEL_0.finsups L (TARSKI.union X) := hfs_sub z hzfsS
    obtain ⟨hzL, F, hFfin, hFUX, hexFL, hzeq⟩ := (AXIOMS.sep_iff _ _ z).mp hzfsL
    have hzfsImg : z ∈ WAYBEL_0.finsups L (TARSKI.union (RELAT_1.image (idsMap L S) X)) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, F, hFfin, XBOOLE_1.th1 hFUX hU_sub_UImg, hexFL, hzeq⟩
    exact (WAYBEL_0.def15 hxL).mpr ⟨z, hzL, hP.2.1 x y z hxL hyL hzL hxy hyzL, hzfsImg⟩

/-- `WAYBEL23:62` (`Th62`): For up-complete non-empty poset `L` and full `SubRelStr S`,
`supMap L S = RELAT_1.comp (idsMap L S) (YELLOW_2.SupMap L)`. -/
theorem th62 {L S : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hsub : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S) :
    supMap L S = RELAT_1.comp (idsMap L S) (YELLOW_2.SupMap L) := by
  have hf1 := supMap_isFunctionOf hP hup hsub hfull
  have hf2 := idsMap_isFunctionOf hP hsub hfull
  have hf3 := YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (idsMap L S) (YELLOW_2.SupMap L)) :=
    FUNCT_1.comp_isFunction hf2.1.1 hf3.1.1
  have hdom1 : RELAT_1.dom (supMap L S) = WAYBEL_0.Ids S := hf1.2.1 hLne
  have hdom_ids : RELAT_1.dom (idsMap L S) = WAYBEL_0.Ids S := (th53 hLne hP hsub hfull).1
  have hdom_Sup : RELAT_1.dom (YELLOW_2.SupMap L) = WAYBEL_0.Ids L := hf3.2.1 hLne
  have hdom2 : RELAT_1.dom (RELAT_1.comp (idsMap L S) (YELLOW_2.SupMap L)) = WAYBEL_0.Ids S := by
    apply TARSKI.extensionality; intro I
    constructor
    · intro hI
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ I).mp hI
      obtain ⟨z, hp1, _⟩ := (RELAT_1.def8 _ _ _ _).mp hp
      rw [← hdom_ids]; exact (RELAT_1.dom_iff _ I).mpr ⟨z, hp1⟩
    · intro hI
      have hI_dom : I ∈ RELAT_1.dom (idsMap L S) := hdom_ids.symm ▸ hI
      have hId := downarrow_ideal_in_Ids hP hsub hfull (mem_Ids_iff.mp hI).2
      have hD_mem : WAYBEL_0.downarrow L I ∈ WAYBEL_0.Ids L := mem_Ids_iff.mpr ⟨hId.1, hId⟩
      have hp1 : TARSKI.pair I (WAYBEL_0.downarrow L I) ∈ idsMap L S := by
        rw [← idsMap_apply hP hsub hfull (mem_Ids_iff.mp hI).2]
        exact FUNCT_1.apply_spec hI_dom
      have hD_dom : WAYBEL_0.downarrow L I ∈ RELAT_1.dom (YELLOW_2.SupMap L) := hdom_Sup.symm ▸ hD_mem
      exact (RELAT_1.dom_iff _ I).mpr ⟨FUNCT_1.apply (YELLOW_2.SupMap L) (WAYBEL_0.downarrow L I),
        (RELAT_1.def8 _ _ _ _).mpr ⟨WAYBEL_0.downarrow L I, hp1, FUNCT_1.apply_spec hD_dom⟩⟩
  refine FUNCT_1.th2 hf1.1.1 hcomp_fun (hdom1.trans hdom2.symm) (fun I hI => ?_)
  rw [hdom1] at hI
  have hIid := (mem_Ids_iff.mp hI).2
  have hI_dom : I ∈ RELAT_1.dom (idsMap L S) := hdom_ids.symm ▸ hI
  rw [supMap_apply hP hup hsub hfull hIid, FUNCT_1.th13 hf2.1.1.2 hf3.1.1.2 hI_dom,
    idsMap_apply hP hsub hfull hIid]
  have hId := downarrow_ideal_in_Ids hP hsub hfull hIid
  rw [YELLOW_2.SupMap_apply hLne hP hup hId]
  -- sup I L = sup (downarrow L I) L
  have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
  have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hIL hIne hIdir
  have hexD := (WAYBEL_0.th75 hP.1 hP.2.2).mp hup _ hId.1 hId.2.1 hId.2.2.2
  have hI_sub_D : I ⊆ WAYBEL_0.downarrow L I := fun u hu =>
    (WAYBEL_0.def15 (hIL u hu)).mpr ⟨u, hIL u hu, hP.1 u (hIL u hu), hu⟩
  have h1 : ORDERS_2.le L (YELLOW_0.sup I L) (YELLOW_0.sup (WAYBEL_0.downarrow L I) L) :=
    YELLOW_0.th34 hI_sub_D hexI hexD
  have h2 : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_0.downarrow L I) L) (YELLOW_0.sup I L) := by
    refine (YELLOW_0.def9 hexD).2.2.1 _ (YELLOW_0.def9 hexI).1 (fun u huL huD => ?_)
    obtain ⟨v, hvL, huv, hvI⟩ := (WAYBEL_0.def15 huL).mp huD
    exact hP.2.1 u v _ huL hvL (YELLOW_0.def9 hexI).1 huv ((YELLOW_0.def9 hexI).2.1 v hvL hvI)
  exact hP.2.2 _ _ (YELLOW_0.def9 hexI).1 (YELLOW_0.def9 hexD).1 h1 h2

/-- `WAYBEL23:63` (`Th63`, Proposition 4.3 (i)): `[supMap (subrelstr L B), baseMapFn L B]`
is a Galois connection between `InclPoset (Ids (subrelstr L B))` and `L`. -/
theorem th63 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_1.isGalois
      (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
      (TARSKI.pair (supMap L (YELLOW_0.subrelstr L B)) (baseMapFn L B)) := by
  let S := YELLOW_0.subrelstr L B
  let IPS := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB_CL.1, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hg := supMap_isFunctionOf hP hcont.2.1 hsub hfull
  have hd := baseMapFn_isFunctionOf hP hSup hlb hB_CL.1 hB_CL.2.1 hbot
  refine (WAYBEL_1.th8 hg hd).mpr ⟨th58 hP hcont.2.1 hsub hfull,
    th60 hP hSup hlb hB_CL.1 hB_CL.2.1 hbot, fun x I hx hI => ?_⟩
  have hIid := (mem_Ids_iff.mp hI).2
  have hIdx := th50 (S := S) hP hSup hlb hsub hfull hbot hB_CL.2.1 hx
  rw [supMap_apply hP hcont.2.1 hsub hfull hIid,
    baseMapFn_apply hP hSup hlb hB_CL.1 hB_CL.2.1 hbot hx]
  constructor
  · intro hxle
    refine YELLOW_1.InclPoset_le.mpr ⟨mem_Ids_iff.mpr ⟨hIdx.1, hIdx⟩, hI, fun u hu => ?_⟩
    obtain ⟨huwb, huB⟩ := (XBOOLE_0.def4 _ _ _).mp hu
    obtain ⟨_, hwb⟩ := (AXIOMS.sep_iff _ _ _).mp huwb
    have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
    obtain ⟨d, _, hdI, hud⟩ := hwb I hIL hIne hIdir hxle
    exact hIid.2.2.1 d u (hIid.1 d hdI) huB hdI ((subrelstr_le_iff huB (hIid.1 d hdI)).mpr hud)
  · intro hsub_le
    have hsubI : WAYBEL_3.waybelow L x ∩ B ⊆ I := (YELLOW_1.InclPoset_le.mp hsub_le).2.2
    have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
    have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 I hIL hIne hIdir
    have ⟨hDne, hDdir⟩ := waybelow_inter_nonempty_directed hP hSup hlb hB_CL.2.1 hbot hx
    have hexD := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _
      (fun u hu => hB_CL.1 u ((XBOOLE_0.def4 _ _ _).mp hu).2) hDne hDdir
    rw [hB_CL.2.2 x hx]
    exact YELLOW_0.th34 hsubI hexD hexI

/-- `WAYBEL23:64` (`Th64`, Proposition 4.3 (ii)): `supMap (subrelstr L B)` is `upper_adjoint`
and `baseMapFn L B` is `lower_adjoint`. -/
theorem th64 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_1.isUpperAdjoint (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (supMap L (YELLOW_0.subrelstr L B)) ∧
      WAYBEL_1.isLowerAdjoint (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (baseMapFn L B) := by
  have hg := supMap_isFunctionOf hP hcont.2.1 ⟨hB_CL.1, XBOOLE_1.th17⟩ (rfl : YELLOW_0.isFull L (YELLOW_0.subrelstr L B))
  have hd := baseMapFn_isFunctionOf hP hSup hlb hB_CL.1 hB_CL.2.1 hbot
  exact WAYBEL_1.th9 hg hd (th63 hP hSup hlb hcont hB_CL hbot)

/-- `WAYBEL23:65` (`Th65`, Proposition 4.3 (iii)): `rng (supMap L (subrelstr L B)) = L.carrier`. -/
theorem th65 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    RELAT_1.rng (supMap L (YELLOW_0.subrelstr L B)) = L.carrier := by
  let S := YELLOW_0.subrelstr L B
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB_CL.1, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hf := supMap_isFunctionOf hP hcont.2.1 hsub hfull
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    obtain ⟨_, hp⟩ := (RELAT_1.rng_iff _ x).mp hx
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
  · intro hx
    have hId := th50 (S := S) hP hSup hlb hsub hfull hbot hB_CL.2.1 hx
    have hIm : WAYBEL_3.waybelow L x ∩ B ∈ WAYBEL_0.Ids S := mem_Ids_iff.mpr ⟨hId.1, hId⟩
    have hpair : TARSKI.pair (WAYBEL_3.waybelow L x ∩ B) x ∈ supMap L S := by
      have hsup : YELLOW_0.sup (WAYBEL_3.waybelow L x ∩ B) L = x := (hB_CL.2.2 x hx).symm
      have hsup_mem : YELLOW_0.sup (WAYBEL_3.waybelow L x ∩ B) L ∈ L.carrier := by rw [hsup]; exact hx
      have hpair0 : TARSKI.pair (WAYBEL_3.waybelow L x ∩ B) (YELLOW_0.sup (WAYBEL_3.waybelow L x ∩ B) L) ∈ supMap L S :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hIm, hsup_mem⟩, _, hIm, rfl⟩
      rw [hsup] at hpair0; exact hpair0
    exact (RELAT_1.rng_iff _ x).mpr ⟨_, hpair⟩

/-- `WAYBEL23:66` (`Th66`, Proposition 4.3 (iv)): `supMap L (subrelstr L B)` is
`infs-preserving` and `sups-preserving`. -/
theorem th66 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_0.isInfsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (supMap L (YELLOW_0.subrelstr L B)) ∧
      WAYBEL_0.isSupsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (supMap L (YELLOW_0.subrelstr L B)) := by
  let S := YELLOW_0.subrelstr L B
  let IPS := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  let IPL := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB_CL.1, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := hSup.1
  have hBne : B ≠ (∅ : TarskiSet.{u}) := reg_withBottom_nonempty hbot
  have hIPS_ne : IPS.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hId := th50 (S := S) hP hSup hlb hsub hfull hbot hB_CL.2.1 (hB_CL.1 _ hbot)
    have hIm : WAYBEL_3.waybelow L (YELLOW_0.Bottom L) ∩ B ∈ IPS.carrier := mem_Ids_iff.mpr ⟨hId.1, hId⟩
    rw [hemp] at hIm; exact (XBOOLE_0.empty_iff _).mp hIm
  have hPS : ORDERS_2.isPoset S := isPoset_subrelstr hB_CL.1 hP
  have hSupS : LATTICE3.withSuprema S := th26 hP.2.1 hP.2.2 hSup hB_CL.1 hBne hB_CL.2.1
  have hlbS : YELLOW_0.isLowerBounded S := th42 hlb hP.2.2 hB_CL.1 hbot
  have hIPPS : ORDERS_2.isPoset IPS := YELLOW_1.InclPoset_poset _
  have hg := supMap_isFunctionOf hP hcont.2.1 hsub hfull
  have hinfs : WAYBEL_0.isInfsPreserving IPS L (supMap L S) :=
    WAYBEL_1.th12 hIPS_ne hLne hIPPS hP hg (th64 hP hSup hlb hcont hB_CL hbot).1
  -- sups-preserving: SupMap L is sups-preserving (upper/lower? No: SupMap L is sups-preserving in continuous lattice!)
  -- Direct proof: supMap L S preserves sup of X via th61 + SupMap L being sups-preserving?
  -- Even simpler: direct proof using sup (image (supMap L S) X) L = sup (sup X IPS) L!
  have hsups : WAYBEL_0.isSupsPreserving IPS L (supMap L S) := by
    intro X hX hexX
    have hsupX_mem : YELLOW_0.sup X IPS ∈ WAYBEL_0.Ids S := (YELLOW_0.def9 hexX).1
    have hsupX_id : WAYBEL_0.isIdeal S (YELLOW_0.sup X IPS) := (mem_Ids_iff.mp hsupX_mem).2
    rw [supMap_apply hP hcont.2.1 hsub hfull hsupX_id]
    have ⟨hSL, hSne, hSdir⟩ := ideal_subrelstr_directed_L hsub hfull hsupX_id
    have hexSupX := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _ hSL hSne hSdir
    have hspec := YELLOW_0.def9 hexSupX
    have hdom_g : RELAT_1.dom (supMap L S) = WAYBEL_0.Ids S := hg.2.1 hLne
    have hub : LATTICE3.isSetLEThan L (RELAT_1.image (supMap L S) X) (YELLOW_0.sup (YELLOW_0.sup X IPS) L) := by
      intro y hyL hyimg
      obtain ⟨I, hpair, hIX⟩ := (RELAT_1.def13 _ _ _).mp hyimg
      have hIid := (mem_Ids_iff.mp (hX I hIX)).2
      have hyeq : y = YELLOW_0.sup I L := by
        have := FUNCT_1.apply_of_mem hg.1.1.2 hpair
        rw [supMap_apply hP hcont.2.1 hsub hfull hIid] at this; exact this.symm
      rw [hyeq]
      have hI_le : ORDERS_2.le IPS I (YELLOW_0.sup X IPS) := (YELLOW_0.def9 hexX).2.1 I (hX I hIX) hIX
      have hI_sub : I ⊆ YELLOW_0.sup X IPS := (YELLOW_1.InclPoset_le.mp hI_le).2.2
      have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
      exact YELLOW_0.th34 hI_sub ((WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 I hIL hIne hIdir) hexSupX
    have hlub : ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L (RELAT_1.image (supMap L S) X) b →
        ORDERS_2.le L (YELLOW_0.sup (YELLOW_0.sup X IPS) L) b := by
      intro b hbL hbub
      -- By th6, sup X IPS = downarrow S (finsups S (union X)).
      -- Every element of union X is in some I ∈ X, so ≤ sup I L ≤ b.
      -- Hence every finite sup of union X is ≤ b, hence every element of sup X IPS is ≤ b!
      refine hspec.2.2.1 b hbL (fun u huL huSup => ?_)
      rw [th6 hPS hSupS hlbS hX] at huSup
      have huB : u ∈ S.carrier := hsupX_id.1 u (th6 hPS hSupS hlbS hX ▸ huSup)
      obtain ⟨y, hyB, huyS, hyfs⟩ := (WAYBEL_0.def15 huB).mp huSup
      have huyL : ORDERS_2.le L u y := (subrelstr_le_iff huB hyB).mp huyS
      obtain ⟨_, F, hFfin, hFUX, hexFS, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hyfs
      have hUX_sub_B : TARSKI.union X ⊆ B := fun v hv => by
        obtain ⟨I, hvI, hIX⟩ := (TARSKI.def4 X v).mp hv
        exact (mem_Ids_iff.mp (hX I hIX)).1 v hvI
      have hFB : F ⊆ S.carrier := XBOOLE_1.th1 hFUX hUX_sub_B
      have hjoinS : YELLOW_0.isJoinInheriting L S := fun x y hx hy hex => hB_CL.2.1 x y hx hy hex
      have ⟨hexFL, hsupFL_B⟩ := finsup_in_joinInheriting hP hSup hlb hsub hjoinS hbot hFfin hFB
      have hsup_eq : YELLOW_0.sup F S = YELLOW_0.sup F L := by
        refine ((YELLOW_0.def9 hexFS).2.2.2 _ hsupFL_B ?_ ?_).symm
        · intro v hvS hvF
          exact (subrelstr_le_iff hvS hsupFL_B).mpr ((YELLOW_0.def9 hexFL).2.1 v (hB_CL.1 v hvS) hvF)
        · intro w hwS hwu
          exact (subrelstr_le_iff hsupFL_B hwS).mpr
            ((YELLOW_0.def9 hexFL).2.2.1 w (hB_CL.1 w hwS) (fun v _ hvF =>
              (subrelstr_le_iff (hFB v hvF) hwS).mp (hwu v (hFB v hvF) hvF)))
      rw [hsup_eq] at huyL
      have hsupFL_le_b : ORDERS_2.le L (YELLOW_0.sup F L) b := by
        refine (YELLOW_0.def9 hexFL).2.2.1 b hbL (fun v hvL hvF => ?_)
        obtain ⟨I, hvI, hIX⟩ := (TARSKI.def4 X v).mp (hFUX v hvF)
        have hIid := (mem_Ids_iff.mp (hX I hIX)).2
        have ⟨hIL, hIne, hIdir⟩ := ideal_subrelstr_directed_L hsub hfull hIid
        have hexI := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 I hIL hIne hIdir
        have hv_le_supI : ORDERS_2.le L v (YELLOW_0.sup I L) := (YELLOW_0.def9 hexI).2.1 v hvL hvI
        have hsupI_img : YELLOW_0.sup I L ∈ RELAT_1.image (supMap L S) X := by
          refine (RELAT_1.def13 _ _ _).mpr ⟨I, ?_, hIX⟩
          rw [← supMap_apply hP hcont.2.1 hsub hfull hIid]
          exact FUNCT_1.apply_spec (hdom_g.symm ▸ hX I hIX)
        exact hP.2.1 v _ b hvL (YELLOW_0.def9 hexI).1 hbL hv_le_supI
          (hbub _ (YELLOW_0.def9 hexI).1 hsupI_img)
      exact hP.2.1 u _ b huL (hB_CL.1 _ hsupFL_B) hbL huyL hsupFL_le_b
    have hexImg : YELLOW_0.exSupOf (RELAT_1.image (supMap L S) X) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr ⟨YELLOW_0.sup (YELLOW_0.sup X IPS) L, hspec.1, hub, hlub⟩
    exact ⟨hexImg, ((YELLOW_0.def9 hexImg).2.2.2 _ hspec.1 hub hlub).symm⟩
  exact ⟨hinfs, hsups⟩

/-- `WAYBEL23:67` (unlabeled `Th67`): `baseMapFn L B` is `sups-preserving`. -/
theorem th67 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_0.isSupsPreserving L
      (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) (baseMapFn L B) := by
  let S := YELLOW_0.subrelstr L B
  let IPS := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB_CL.1, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := hSup.1
  have hIPS_ne : IPS.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hId := th50 (S := S) hP hSup hlb hsub hfull hbot hB_CL.2.1 (hB_CL.1 _ hbot)
    have hIm : WAYBEL_3.waybelow L (YELLOW_0.Bottom L) ∩ B ∈ IPS.carrier := mem_Ids_iff.mpr ⟨hId.1, hId⟩
    rw [hemp] at hIm; exact (XBOOLE_0.empty_iff _).mp hIm
  have hd := baseMapFn_isFunctionOf hP hSup hlb hB_CL.1 hB_CL.2.1 hbot
  exact WAYBEL_1.th13 hIPS_ne hLne (YELLOW_1.InclPoset_poset _) hP hd
    (th64 hP hSup hlb hcont hB_CL hbot).2

/-- Cluster registration: `supMap L (subrelstr L B)` is infs-preserving and sups-preserving. -/
theorem reg_supMap_infs_sups {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hB_CL : isCLBasis L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_0.isInfsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (supMap L (YELLOW_0.subrelstr L B)) ∧
      WAYBEL_0.isSupsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))) L
        (supMap L (YELLOW_0.subrelstr L B)) :=
  th66 hP hSup hlb hcont hB_CL hbot

/-- `WAYBEL23:68` (`Th68`, Proposition 4.3 (vi)):
`(CompactSublatt (InclPoset (Ids (subrelstr L B)))).carrier = { downarrowPt (subrelstr L B) b | b ∈ B }`. -/
theorem th68 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    (WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B)))).carrier =
      AXIOMS.sep (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))
        (fun x => ∃ b, b ∈ B ∧ x = WAYBEL_0.downarrowPt (YELLOW_0.subrelstr L B) b) := by
  let S := YELLOW_0.subrelstr L B
  have hBne : B ≠ (∅ : TarskiSet.{u}) := reg_withBottom_nonempty hbot
  have hPS : ORDERS_2.isPoset S := isPoset_subrelstr hB hP
  have hSupS : LATTICE3.withSuprema S := th26 hP.2.1 hP.2.2 hSup hB hBne hjc
  have hlbS : YELLOW_0.isLowerBounded S := th42 hlb hP.2.2 hB hbot
  apply TARSKI.extensionality; intro x
  rw [WAYBEL_8.mem_CompactSublatt, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨hx, (WAYBEL13.th12 (show ¬ STRUCT_0.isEmpty S.toOneSorted from hBne) hPS hSupS hlbS hx).mp hxc⟩
  · rintro ⟨hx, hex⟩
    exact ⟨hx, (WAYBEL13.th12 (show ¬ STRUCT_0.isEmpty S.toOneSorted from hBne) hPS hSupS hlbS hx).mpr hex⟩

/-- `WAYBEL23:69` (unlabeled `Th69`, Proposition 4.3 (vii)):
`CompactSublatt (InclPoset (Ids (subrelstr L B)))` and `subrelstr L B` are isomorphic. -/
theorem th69 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) {B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hjc : isJoinClosed L B) (hbot : YELLOW_0.Bottom L ∈ B) :
    WAYBEL_1.areIsomorphic
      (WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))))
      (YELLOW_0.subrelstr L B) := by
  let S := YELLOW_0.subrelstr L B
  let K := WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids S))
  have hBne : B ≠ (∅ : TarskiSet.{u}) := reg_withBottom_nonempty hbot
  have hPS : ORDERS_2.isPoset S := isPoset_subrelstr hB hP
  have hSupS : LATTICE3.withSuprema S := th26 hP.2.1 hP.2.2 hSup hB hBne hjc
  have hlbS : YELLOW_0.isLowerBounded S := th42 hlb hP.2.2 hB hbot
  -- Construct f : S → K, b ↦ downarrowPt S b, apply WAYBEL13.th13, then invert via WAYBEL_1.th6
  let f := AXIOMS.sep (ZFMISC_1.product S.carrier K.carrier)
    (fun p => ∃ b, b ∈ S.carrier ∧ p = TARSKI.pair b (WAYBEL_0.downarrowPt S b))
  have hmemK : ∀ b, b ∈ S.carrier → WAYBEL_0.downarrowPt S b ∈ K.carrier := fun b hb => by
    have hId : WAYBEL_0.isIdeal S (WAYBEL_0.downarrowPt S b) :=
      ⟨WAYBEL_0.downarrow_sub S _,
       fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (WAYBEL_0.th17 hb hb).mpr (hPS.1 b hb)),
       fun a c ha hc haD hca => (WAYBEL_0.th17 hb hc).mpr
         (hPS.2.1 c a b hc ha hb hca ((WAYBEL_0.th17 hb ha).mp haD)),
       fun a c ha hc haD hcD => ⟨b, hb, (WAYBEL_0.th17 hb hb).mpr (hPS.1 b hb),
         (WAYBEL_0.th17 hb ha).mp haD, (WAYBEL_0.th17 hb hc).mp hcD⟩⟩
    have hIm : WAYBEL_0.downarrowPt S b ∈ WAYBEL_0.Ids S := mem_Ids_iff.mpr ⟨hId.1, hId⟩
    exact WAYBEL_8.mem_CompactSublatt.mpr ⟨hIm, (WAYBEL13.th12 (show ¬ STRUCT_0.isEmpty S.toOneSorted from hBne) hPS hSupS hlbS hIm).mpr ⟨b, hb, rfl⟩⟩
  have hrel : RELAT_1.isRelation f := fun p hp => by
    obtain ⟨b, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨b, WAYBEL_0.downarrowPt S b, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    obtain ⟨b1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨b2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    rw [(XTUPLE_0.th1 hp1).2, (XTUPLE_0.th1 hp2).2, ← (XTUPLE_0.th1 hp1).1, (XTUPLE_0.th1 hp2).1]
  have hdom : RELAT_1.dom f = S.carrier := by
    apply TARSKI.extensionality; intro b
    constructor
    · intro hb
      obtain ⟨_, hp⟩ := (RELAT_1.dom_iff _ b).mp hb
      obtain ⟨b', hb', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hb'
    · intro hb
      exact (RELAT_1.dom_iff _ b).mpr ⟨WAYBEL_0.downarrowPt S b,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hb, hmemK b hb⟩, b, hb, rfl⟩⟩
  have hKne : K.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff _).mp (h0 ▸ hmemK _ hbot)
  have hf : FUNCT_2.isFunctionOf f S.carrier K.carrier :=
    ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩, fun _ => hdom,
     fun h0 => False.elim (hKne h0)⟩
  have hval : ∀ b, b ∈ S.carrier → FUNCT_1.apply f b = WAYBEL_0.downarrowPt S b := fun b hb =>
    FUNCT_1.apply_of_mem hfl
      ((AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hb, hmemK b hb⟩, b, hb, rfl⟩)
  have hSne' : ¬ STRUCT_0.isEmpty S.toOneSorted := hBne
  have hKne' : ¬ STRUCT_0.isEmpty K.toOneSorted := hKne
  have hiso : WAYBEL_0.isIsomorphic S K f := WAYBEL13.th13 hSne' hPS hSupS hlbS hf hval
  exact WAYBEL_1.th6 hSne' hKne' ⟨f, hf, hiso⟩

/-- `WAYBEL23:Lm4`: If `L` is an algebraic lower-bounded `LATTICE`, then
`(CompactSublatt L).carrier` is a `with_bottom CLbasis` of `L` and is contained in every
`with_bottom CLbasis` of `L`. -/
theorem lm4 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) (halg : WAYBEL_8.isAlgebraic L) :
    (isWithBottom L (WAYBEL_8.CompactSublatt L).carrier ∧
      isCLBasis L (WAYBEL_8.CompactSublatt L).carrier) ∧
      ∀ B, isWithBottom L B → isCLBasis L B → (WAYBEL_8.CompactSublatt L).carrier ⊆ B := by
  refine ⟨th44 hL hlb halg, fun B hbot hB_CL => ?_⟩
  exact ((th48 hL hlb hcont hB_CL.1 hB_CL.2.1 hbot).mp hB_CL).1

/-- `WAYBEL23:70` (`Th70`): If `B` is a smallest `with_bottom CLbasis` of a continuous
lower-bounded `LATTICE L`, then for every `J ∈ Ids (subrelstr L B)`, `J = waybelow (sup J L) ∩ B`. -/
theorem th70 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L)
    {B : TarskiSet.{u}} (hbot : isWithBottom L B) (hB_CL : isCLBasis L B)
    (hmin : ∀ B1, isWithBottom L B1 → isCLBasis L B1 → B ⊆ B1)
    {J : TarskiSet.{u}} (hJ : J ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_0.subrelstr L B))).carrier) :
    J = WAYBEL_3.waybelow L (YELLOW_0.sup J L) ∩ B := by
  have hP := hL.2.2
  have hSup := hL.2.1
  let S := YELLOW_0.subrelstr L B
  have hsub : YELLOW_0.isSubRelStr L S := ⟨hB_CL.1, XBOOLE_1.th17⟩
  have hfull : YELLOW_0.isFull L S := rfl
  have hJid : WAYBEL_0.isIdeal S J := (mem_Ids_iff.mp hJ).2
  have ⟨hJL, hJne, hJdir⟩ := ideal_subrelstr_directed_L hsub hfull hJid
  have hexJ := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 J hJL hJne hJdir
  let x := YELLOW_0.sup J L
  have hxL : x ∈ L.carrier := (YELLOW_0.def9 hexJ).1
  let C := XBOOLE_0.sdiffSet B J ∪ (WAYBEL_3.waybelow L x ∩ B)
  have hC_sub_B : C ⊆ B := fun u hu => by
    rcases (XBOOLE_0.def3 _ _ _).mp hu with hu1 | hu2
    · exact ((XBOOLE_0.def5 _ _ _).mp hu1).1
    · exact ((XBOOLE_0.def4 _ _ _).mp hu2).2
  have hC_sub_L : C ⊆ L.carrier := XBOOLE_1.th1 hC_sub_B hB_CL.1
  have hbot_mem : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
  have hC_bot : isWithBottom L C :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr
      ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hbot_mem, bottom_waybelow hlb hP.2.2⟩, hbot⟩))
  have hC_jc : isJoinClosed L C := by
    intro a b haC hbC hex
    have hspec := YELLOW_0.def9 hex
    have haB : a ∈ B := hC_sub_B a haC
    have hbB : b ∈ B := hC_sub_B b hbC
    have habB : YELLOW_0.sup (TARSKI.upair a b) L ∈ B := hB_CL.2.1 a b haB hbB hex
    have ha_le : ORDERS_2.le L a (YELLOW_0.sup (TARSKI.upair a b) L) :=
      hspec.2.1 a (hB_CL.1 a haB) ((TARSKI.def2 a b a).mpr (Or.inl rfl))
    have hb_le : ORDERS_2.le L b (YELLOW_0.sup (TARSKI.upair a b) L) :=
      hspec.2.1 b (hB_CL.1 b hbB) ((TARSKI.def2 a b b).mpr (Or.inr rfl))
    rcases (XBOOLE_0.def3 _ _ _).mp haC with ha1 | ha2
    · have haNotJ : a ∉ J := ((XBOOLE_0.def5 _ _ _).mp ha1).2
      have habNotJ : YELLOW_0.sup (TARSKI.upair a b) L ∉ J := fun habJ =>
        haNotJ (hJid.2.2.1 _ a habB haB habJ ((subrelstr_le_iff haB habB).mpr ha_le))
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨habB, habNotJ⟩))
    · rcases (XBOOLE_0.def3 _ _ _).mp hbC with hb1 | hb2
      · have hbNotJ : b ∉ J := ((XBOOLE_0.def5 _ _ _).mp hb1).2
        have habNotJ : YELLOW_0.sup (TARSKI.upair a b) L ∉ J := fun habJ =>
          hbNotJ (hJid.2.2.1 _ b habB hbB habJ ((subrelstr_le_iff hbB habB).mpr hb_le))
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨habB, habNotJ⟩))
      · have habwb : YELLOW_0.sup (TARSKI.upair a b) L ∈ WAYBEL_3.waybelow L x :=
          th39 hP hSup hxL a b ((XBOOLE_0.def4 _ _ _).mp ha2).1 ((XBOOLE_0.def4 _ _ _).mp hb2).1 hex
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨habwb, habB⟩))
  have hC_CL : isCLBasis L C := by
    refine ⟨hC_sub_L, hC_jc, fun y hy => ?_⟩
    by_cases hyx : ORDERS_2.le L y x
    · have heq : WAYBEL_3.waybelow L y ∩ B = WAYBEL_3.waybelow L y ∩ C := by
        apply TARSKI.extensionality; intro a
        rw [XBOOLE_0.def4, XBOOLE_0.def4]
        constructor
        · rintro ⟨hawb, haB⟩
          obtain ⟨haL, hwb⟩ := (AXIOMS.sep_iff _ _ _).mp hawb
          have hax : a ∈ WAYBEL_3.waybelow L x :=
            (AXIOMS.sep_iff _ _ _).mpr ⟨haL, WAYBEL_3.th2 hP.2.1 haL haL hy hxL (hP.1 a haL) hwb hyx⟩
          exact ⟨hawb, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hax, haB⟩))⟩
        · rintro ⟨hawb, haC⟩
          exact ⟨hawb, hC_sub_B a haC⟩
      rw [← heq]; exact hB_CL.2.2 y hy
    · obtain ⟨u, huL, huB, hnux, huwb⟩ :=
        (th46 hL hlb hcont hB_CL.1 hB_CL.2.1).mp hB_CL x y hxL hy hyx
      have ⟨hDCne, hDCdir⟩ := waybelow_inter_nonempty_directed hP hSup hlb hC_jc hC_bot hy
      have hexDC := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _
        (fun a ha => hC_sub_L a ((XBOOLE_0.def4 _ _ _).mp ha).2) hDCne hDCdir
      have ⟨hDBne, hDBdir⟩ := waybelow_inter_nonempty_directed hP hSup hlb hB_CL.2.1 hbot hy
      have hexDB := (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _
        (fun a ha => hB_CL.1 a ((XBOOLE_0.def4 _ _ _).mp ha).2) hDBne hDBdir
      have h1 : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ C) L)
          (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L) :=
        YELLOW_0.th34 (fun a ha => (XBOOLE_0.def4 _ _ _).mpr
          ⟨((XBOOLE_0.def4 _ _ _).mp ha).1, hC_sub_B a ((XBOOLE_0.def4 _ _ _).mp ha).2⟩) hexDC hexDB
      have h2 : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ B) L)
          (YELLOW_0.sup (WAYBEL_3.waybelow L y ∩ C) L) := by
        refine (YELLOW_0.def9 hexDB).2.2.1 _ (YELLOW_0.def9 hexDC).1 (fun c hcL hc => ?_)
        obtain ⟨hcwb, hcB⟩ := (XBOOLE_0.def4 _ _ _).mp hc
        have hcwby := ((AXIOMS.sep_iff _ _ _).mp hcwb).2
        have ⟨hex_cu, hcu_wb⟩ := WAYBEL_3.th3 hP (Or.inl hSup) hcL huL hy hcwby huwb
        have hcu_spec := YELLOW_0.def9 hex_cu
        have hcu_B : YELLOW_0.sup (TARSKI.upair c u) L ∈ B := hB_CL.2.1 c u hcB huB hex_cu
        have hu_le_cu : ORDERS_2.le L u (YELLOW_0.sup (TARSKI.upair c u) L) :=
          hcu_spec.2.1 u huL ((TARSKI.def2 c u u).mpr (Or.inr rfl))
        have hc_le_cu : ORDERS_2.le L c (YELLOW_0.sup (TARSKI.upair c u) L) :=
          hcu_spec.2.1 c hcL ((TARSKI.def2 c u c).mpr (Or.inl rfl))
        have hcu_not_J : YELLOW_0.sup (TARSKI.upair c u) L ∉ J := fun hcuJ =>
          hnux (hP.2.1 u _ x huL hcu_spec.1 hxL hu_le_cu
            ((YELLOW_0.def9 hexJ).2.1 _ hcu_spec.1 hcuJ))
        have hcu_C : YELLOW_0.sup (TARSKI.upair c u) L ∈ C :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hcu_B, hcu_not_J⟩))
        have hcu_DC : YELLOW_0.sup (TARSKI.upair c u) L ∈ WAYBEL_3.waybelow L y ∩ C :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hcu_spec.1, hcu_wb⟩, hcu_C⟩
        exact hP.2.1 c _ _ hcL hcu_spec.1 (YELLOW_0.def9 hexDC).1 hc_le_cu
          ((YELLOW_0.def9 hexDC).2.1 _ hcu_spec.1 hcu_DC)
      have heq := hP.2.2 _ _ (YELLOW_0.def9 hexDB).1 (YELLOW_0.def9 hexDC).1 h2 h1
      rw [← heq]; exact hB_CL.2.2 y hy
  have hB_sub_C : B ⊆ C := hmin C hC_bot hC_CL
  apply TARSKI.extensionality; intro a
  constructor
  · intro haJ
    have haB : a ∈ B := hJid.1 a haJ
    have haC : a ∈ C := hB_sub_C a haB
    rcases (XBOOLE_0.def3 _ _ _).mp haC with ha1 | ha2
    · exact False.elim (((XBOOLE_0.def5 _ _ _).mp ha1).2 haJ)
    · exact ha2
  · intro ha
    obtain ⟨hawb, haB⟩ := (XBOOLE_0.def4 _ _ _).mp ha
    have hwb := ((AXIOMS.sep_iff _ _ _).mp hawb).2
    obtain ⟨d, _, hdJ, had⟩ := hwb J hJL hJne hJdir (hP.1 x hxL)
    exact hJid.2.2.1 d a (hJid.1 d hdJ) haB hdJ ((subrelstr_le_iff haB (hJid.1 d hdJ)).mpr had)

/-- `WAYBEL23:Lm5`: If a continuous lower-bounded `LATTICE L` has a smallest `with_bottom CLbasis`,
then `L` is algebraic. -/
theorem lm5 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L)
    (hex : ∃ B, isWithBottom L B ∧ isCLBasis L B ∧
      ∀ B1, isWithBottom L B1 → isCLBasis L B1 → B ⊆ B1) :
    WAYBEL_8.isAlgebraic L := by
  have hP := hL.2.2
  obtain ⟨B, hbot, hB_CL, hmin⟩ := hex
  let S := YELLOW_0.subrelstr L B
  have hPS : ORDERS_2.isPoset S := isPoset_subrelstr hB_CL.1 hP
  have hB_sub_K : B ⊆ (WAYBEL_8.CompactSublatt L).carrier := by
    intro b hbB
    have hbL : b ∈ L.carrier := hB_CL.1 b hbB
    let J := WAYBEL_0.downarrowPt S b
    have hJid : WAYBEL_0.isIdeal S J :=
      ⟨WAYBEL_0.downarrow_sub S _,
       fun h0 => by have h : b ∈ J := (WAYBEL_0.th17 hbB hbB).mpr (hPS.1 b hbB); rw [h0] at h; exact (XBOOLE_0.empty_iff _).mp h,
       fun a c ha hc haD hca => (WAYBEL_0.th17 hbB hc).mpr
         (hPS.2.1 c a b hc ha hbB hca ((WAYBEL_0.th17 hbB ha).mp haD)),
       fun a c ha hc haD hcD => ⟨b, hbB, (WAYBEL_0.th17 hbB hbB).mpr (hPS.1 b hbB),
         (WAYBEL_0.th17 hbB ha).mp haD, (WAYBEL_0.th17 hbB hc).mp hcD⟩⟩
    have hJm : J ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier := mem_Ids_iff.mpr ⟨hJid.1, hJid⟩
    have hbJ : b ∈ J := (WAYBEL_0.th17 hbB hbB).mpr (hPS.1 b hbB)
    have hsupJ_eq : YELLOW_0.sup J L = b := by
      have hexJ : YELLOW_0.exSupOf J L := (YELLOW_0.th15 hP.2.2 J).mpr
        ⟨b, hbL, fun u _ huJ => (subrelstr_le_iff (hJid.1 u huJ) hbB).mp ((WAYBEL_0.th17 hbB (hJid.1 u huJ)).mp huJ),
         fun w hw hwu => hwu b hbL hbJ⟩
      exact ((YELLOW_0.def9 hexJ).2.2.2 b hbL
        (fun u _ huJ => (subrelstr_le_iff (hJid.1 u huJ) hbB).mp ((WAYBEL_0.th17 hbB (hJid.1 u huJ)).mp huJ))
        (fun w hw hwu => hwu b hbL hbJ)).symm
    have hJeq := th70 hL hlb hcont hbot hB_CL hmin hJm
    rw [hsupJ_eq] at hJeq
    have hbJ' : b ∈ WAYBEL_3.waybelow L b ∩ B := by rw [← hJeq]; exact hbJ
    have hbwb : b ∈ WAYBEL_3.waybelow L b := ((XBOOLE_0.def4 _ _ _).mp hbJ').1
    exact WAYBEL_8.mem_CompactSublatt.mpr ⟨hbL, ((AXIOMS.sep_iff _ _ _).mp hbwb).2⟩
  have hK_sub_B : (WAYBEL_8.CompactSublatt L).carrier ⊆ B :=
    ((th48 hL hlb hcont hB_CL.1 hB_CL.2.1 hbot).mp hB_CL).1
  have hBeqK : B = (WAYBEL_8.CompactSublatt L).carrier := TARSKI.extensionality fun x => ⟨hB_sub_K x, hK_sub_B x⟩
  rw [hBeqK] at hB_CL
  exact th45 hP hL.2.1 hlb hcont hB_CL

/-- `WAYBEL23:71` (unlabeled `Th71`, Proposition 4.4 (1) iff (2)): A continuous lower-bounded
`LATTICE L` is algebraic iff `(CompactSublatt L).carrier` is a smallest `with_bottom CLbasis` of `L`. -/
theorem th71 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_8.isAlgebraic L ↔
      (isWithBottom L (WAYBEL_8.CompactSublatt L).carrier ∧
        isCLBasis L (WAYBEL_8.CompactSublatt L).carrier) ∧
        ∀ B, isWithBottom L B → isCLBasis L B → (WAYBEL_8.CompactSublatt L).carrier ⊆ B :=
  ⟨fun halg => lm4 hL hlb hcont halg,
   fun ⟨⟨hbot, hCL⟩, hmin⟩ => lm5 hL hlb hcont ⟨(WAYBEL_8.CompactSublatt L).carrier, hbot, hCL, hmin⟩⟩

/-- `WAYBEL23:72` (unlabeled `Th72`, Proposition 4.4 (1) iff (3)): A continuous lower-bounded
`LATTICE L` is algebraic iff it has a smallest `with_bottom CLbasis`. -/
theorem th72 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_8.isAlgebraic L ↔
      ∃ B, isWithBottom L B ∧ isCLBasis L B ∧
        ∀ B1, isWithBottom L B1 → isCLBasis L B1 → B ⊆ B1 :=
  ⟨fun halg =>
    let ⟨⟨hbot, hCL⟩, hmin⟩ := lm4 hL hlb hcont halg
    ⟨(WAYBEL_8.CompactSublatt L).carrier, hbot, hCL, hmin⟩,
   fun hex => lm5 hL hlb hcont hex⟩

/-- `WAYBEL23:73` (unlabeled `Th73`, from `WAYBEL31:1`): For any `TopStruct T` and basis `b`
of `T`, `weight T ⊆ card b`. -/
theorem th73 {T : PRE_TOPC.TopStruct.{u}} {b : TarskiSet.{u}} (hb : CANTOR_1.isBasis T b) :
    weight T ⊆ CARD_1.card b := by
  let S := AXIOMS.sep (ZFMISC_1.bool (CARD_1.card (ZFMISC_1.bool T.carrier)))
    (fun c => ∃ B, CANTOR_1.isBasis T B ∧ c = CARD_1.card B)
  have hmem : CARD_1.card b ∈ S := card_basis_mem_family hb
  have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  intro x hx
  exact (SETFAM_1.def1 hSne).mp hx (CARD_1.card b) hmem

/-- `WAYBEL23:74` (unlabeled `Th74`, from `WAYBEL31:1`): For any `TopStruct T`, there exists
a basis `b` of `T` with `card b = weight T`. -/
theorem th74 (T : PRE_TOPC.TopStruct.{u}) :
    ∃ b, CANTOR_1.isBasis T b ∧ CARD_1.card b = weight T :=
  exists_basis_card_eq_weight T

end WAYBEL23
