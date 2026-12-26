module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_0

@[expose] public section

/-!
# YELLOW_3: Cartesian Products of Relational Structures

Translation of Mizar MML article `YELLOW_3` (index 241 of 368).
Covers preliminaries (sup/inf union schemes, binary meet/join preservation),
the product relation `["P, R"]`, the Cartesian product relational structure
`[:X, Y:]`, order-theoretic properties of products, projections of directed,
filtered, upper, and lower subsets, void structures, and suprema/infima in
Cartesian products.
-/

namespace YELLOW_3

universe u

open ORDERS_2 (RelStr)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun w =>
    ⟨fun hw => (h ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem sup_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 h).1

private theorem inf_mem {X : TarskiSet.{u}} {L : RelStr.{u}} (h : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf X L ∈ L.carrier := (YELLOW_0.def10 h).1

private theorem fun_dom_eq {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = A :=
  ((FUNCT_2.def1 f A B).mp hf.2).1 hB

private theorem fun_apply_mem {A B f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B :=
  FUNCT_2.th5 hf hB hx

/-! ## Preliminaries -/

/-- Mizar `YELLOW_3:scheme FraenkelA2`. -/
theorem sch_FraenkelA2 (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hF : ∀ s t, s ∈ A → t ∈ A → F s t ∈ A) :
    AXIOMS.sep A (fun z => ∃ s t, s ∈ A ∧ t ∈ A ∧ P s t ∧ z = F s t) ⊆ A :=
  fun z hz => by
    obtain ⟨_, s, t, hs, ht, _, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
    exact hF s t hs ht

/-- Cluster registration: `downarrow ∅ = ∅`. -/
theorem downarrow_empty (L : RelStr.{u}) :
    WAYBEL_0.downarrow L (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun hx => by
      obtain ⟨_, _, _, _, hy0⟩ := (AXIOMS.sep_iff _ _ x).mp hx
      exact (not_mem_empty _ hy0).elim,
     fun hx => (not_mem_empty x hx).elim⟩

/-- Mizar `YELLOW_3:1` (`Th1`): `D ⊆ [:proj1 D, proj2 D:]` for `D ⊆ [:X, Y:]`. -/
theorem th1 {X Y D : TarskiSet.{u}} (hD : D ⊆ ZFMISC_1.product X Y) :
    D ⊆ ZFMISC_1.product (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
  intro p hp
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 X Y p).mp (hD p hp)
  exact ZFMISC_1.th87.mpr ⟨(RELAT_1.dom_iff D a).mpr ⟨b, hp⟩, (RELAT_1.rng_iff D b).mpr ⟨a, hp⟩⟩

/-- Mizar `YELLOW_3:Lm1`. -/
theorem lm1 {x a1 a2 b1 b2 : TarskiSet.{u}}
    (hx : x = TARSKI.pair (TARSKI.pair a1 a2) (TARSKI.pair b1 b2)) :
    XTUPLE_0.fst (XTUPLE_0.fst x) = a1 ∧ XTUPLE_0.snd (XTUPLE_0.fst x) = a2 ∧
      XTUPLE_0.fst (XTUPLE_0.snd x) = b1 ∧ XTUPLE_0.snd (XTUPLE_0.snd x) = b2 := by
  subst hx
  simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, and_self]

/-- Mizar `YELLOW_3:2`: `a ≤ c ∧ b ≤ d → a /\ b ≤ c /\ d`. -/
theorem th2 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    {a b c d : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) (hdm : d ∈ L.carrier)
    (hac : ORDERS_2.le L a c) (hbd : ORDERS_2.le L b d) :
    ORDERS_2.le L (LATTICE3.posetMeet L a b) (LATTICE3.posetMeet L c d) := by
  have hab := LATTICE3.posetMeet_spec hI ham hbm
  have hcd := LATTICE3.posetMeet_spec hI hcm hdm
  have hc := (YELLOW_0.th23 ha hI hcm hdm hcd.1).mp rfl
  exact hc.2.2 _ hab.1 (ht _ a c hab.1 ham hcm hab.2.1 hac) (ht _ b d hab.1 hbm hdm hab.2.2.1 hbd)

/-- Mizar `YELLOW_3:3`: `a ≤ c ∧ b ≤ d → a \/ b ≤ c \/ d`. -/
theorem th3 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    {a b c d : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) (hdm : d ∈ L.carrier)
    (hac : ORDERS_2.le L a c) (hbd : ORDERS_2.le L b d) :
    ORDERS_2.le L (LATTICE3.posetJoin L a b) (LATTICE3.posetJoin L c d) := by
  have hab := LATTICE3.posetJoin_spec hS ham hbm
  have hcd := LATTICE3.posetJoin_spec hS hcm hdm
  have hc := (YELLOW_0.th22 ha hS ham hbm hab.1).mp rfl
  exact hc.2.2 _ hcd.1 (ht a c _ ham hcm hcd.1 hac hcd.2.1) (ht b d _ hbm hdm hcd.1 hbd hcd.2.2.1)

/-- Mizar `YELLOW_3:4`: `x ∈ D → (sup D) /\ x = x` in a complete reflexive antisymmetric `RelStr`. -/
theorem th4 {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {D x : TarskiSet.{u}}
    (_hD : D ⊆ L.carrier) (hx : x ∈ L.carrier) (hxD : x ∈ D) :
    LATTICE3.posetMeet L (YELLOW_0.sup D L) x = x := by
  have hex := (YELLOW_0.th17 hc ha D).1
  have hs := (YELLOW_0.th32 hc ha (sup_mem hex) D).mp rfl
  exact ((YELLOW_0.th23 ha hI (sup_mem hex) hx hx).mpr
    ⟨hs.1 x hx hxD, hr x hx, fun _ _ _ hcx => hcx⟩).symm

/-- Mizar `YELLOW_3:5`: `x ∈ D → (inf D) \/ x = x` in a complete reflexive antisymmetric `RelStr`. -/
theorem th5 {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {D x : TarskiSet.{u}}
    (_hD : D ⊆ L.carrier) (hx : x ∈ L.carrier) (hxD : x ∈ D) :
    LATTICE3.posetJoin L (YELLOW_0.inf D L) x = x := by
  have hex := (YELLOW_0.th17 hc ha D).2
  have hi := (YELLOW_0.th33 hc ha (inf_mem hex) D).mp rfl
  exact ((YELLOW_0.th22 ha hS (inf_mem hex) hx hx).mpr
    ⟨hi.1 x hx hxD, hr x hx, fun _ _ _ hxc => hxc⟩).symm

/-- Mizar `YELLOW_3:6`: `X ⊆ Y → downarrow X ⊆ downarrow Y`. -/
theorem th6 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hsub : X ⊆ Y) :
    WAYBEL_0.downarrow L X ⊆ WAYBEL_0.downarrow L Y := by
  intro a ha
  obtain ⟨haL, y, hyL, hay, hyX⟩ := (AXIOMS.sep_iff _ _ a).mp ha
  exact (AXIOMS.sep_iff _ _ a).mpr ⟨haL, y, hyL, hay, hsub y hyX⟩

/-- Mizar `YELLOW_3:7`: `X ⊆ Y → uparrow X ⊆ uparrow Y`. -/
theorem th7 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hsub : X ⊆ Y) :
    WAYBEL_0.uparrow L X ⊆ WAYBEL_0.uparrow L Y := by
  intro a ha
  obtain ⟨haL, y, hyL, hya, hyX⟩ := (AXIOMS.sep_iff _ _ a).mp ha
  exact (AXIOMS.sep_iff _ _ a).mpr ⟨haL, y, hyL, hya, hsub y hyX⟩

/-- Mizar `YELLOW_3:8`: `f preserves_inf_of {x, y} ↔ f.(x /\ y) = f.x /\ f.y`. -/
theorem th8 {S T : RelStr.{u}}
    (hIS : LATTICE3.withInfima S) (hPS : ORDERS_2.isPoset S)
    (hIT : LATTICE3.withInfima T) (hPT : ORDERS_2.isPoset T)
    {f x y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    WAYBEL_0.preservesInfOf S T f (TARSKI.upair x y) ↔
      FUNCT_1.apply f (LATTICE3.posetMeet S x y) =
        LATTICE3.posetMeet T (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have hdomf := fun_dom_eq hf hIT.1
  have hfx := fun_apply_mem hf hIT.1 hx
  have hfy := fun_apply_mem hf hIT.1 hy
  have hIm : RELAT_1.image f (TARSKI.upair x y) = TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨w, hpw, hw⟩ := (RELAT_1.def13 f _ z).mp hz
      have hzeq := ((FUNCT_1.th1 hf.1.1.2).mp hpw).2
      rcases (TARSKI.def2 x y w).mp hw with rfl | rfl
      · exact (TARSKI.def2 _ _ z).mpr (Or.inl hzeq)
      · exact (TARSKI.def2 _ _ z).mpr (Or.inr hzeq)
    · intro hz
      rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
      · exact (RELAT_1.def13 f _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hx, rfl⟩,
          (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
      · exact (RELAT_1.def13 f _ _).mpr ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hy, rfl⟩,
          (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
  have hMS := LATTICE3.posetMeet_spec hIS hx hy
  have hMT := LATTICE3.posetMeet_spec hIT hfx hfy
  have hinfS : LATTICE3.posetMeet S x y = YELLOW_0.inf (TARSKI.upair x y) S ∧
      YELLOW_0.exInfOf (TARSKI.upair x y) S :=
    (YELLOW_0.th31 hPS.2.2 hMS.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hMS.2.1) (fun h => h ▸ hMS.2.2.1),
       fun b hb hbl => hMS.2.2.2 b hb (hbl x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hbl y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  have hinfT : LATTICE3.posetMeet T (FUNCT_1.apply f x) (FUNCT_1.apply f y) =
      YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) T ∧
      YELLOW_0.exInfOf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) T :=
    (YELLOW_0.th31 hPT.2.2 hMT.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (fun h => h ▸ hMT.2.1) (fun h => h ▸ hMT.2.2.1),
       fun b hb hbl => hMT.2.2.2 b hb (hbl _ hfx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbl _ hfy ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
  constructor
  · intro hpres
    have hp := hpres hinfS.2
    rw [hIm, ← hinfT.1, ← hinfS.1] at hp
    exact hp.2.symm
  · intro heq _
    rw [hIm]
    refine ⟨hinfT.2, ?_⟩
    rw [← hinfT.1, ← hinfS.1, heq]

/-- Mizar `YELLOW_3:9`: `f preserves_sup_of {x, y} ↔ f.(x \/ y) = f.x \/ f.y`. -/
theorem th9 {S T : RelStr.{u}}
    (hSS : LATTICE3.withSuprema S) (hPS : ORDERS_2.isPoset S)
    (hST : LATTICE3.withSuprema T) (hPT : ORDERS_2.isPoset T)
    {f x y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    WAYBEL_0.preservesSupOf S T f (TARSKI.upair x y) ↔
      FUNCT_1.apply f (LATTICE3.posetJoin S x y) =
        LATTICE3.posetJoin T (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have hdomf := fun_dom_eq hf hST.1
  have hfx := fun_apply_mem hf hST.1 hx
  have hfy := fun_apply_mem hf hST.1 hy
  have hIm : RELAT_1.image f (TARSKI.upair x y) = TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨w, hpw, hw⟩ := (RELAT_1.def13 f _ z).mp hz
      have hzeq := ((FUNCT_1.th1 hf.1.1.2).mp hpw).2
      rcases (TARSKI.def2 x y w).mp hw with rfl | rfl
      · exact (TARSKI.def2 _ _ z).mpr (Or.inl hzeq)
      · exact (TARSKI.def2 _ _ z).mpr (Or.inr hzeq)
    · intro hz
      rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
      · exact (RELAT_1.def13 f _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hx, rfl⟩,
          (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
      · exact (RELAT_1.def13 f _ _).mpr ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hy, rfl⟩,
          (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
  have hJS := LATTICE3.posetJoin_spec hSS hx hy
  have hJT := LATTICE3.posetJoin_spec hST hfx hfy
  have hsupS : LATTICE3.posetJoin S x y = YELLOW_0.sup (TARSKI.upair x y) S ∧
      YELLOW_0.exSupOf (TARSKI.upair x y) S :=
    (YELLOW_0.th30 hPS.2.2 hJS.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hJS.2.1) (fun h => h ▸ hJS.2.2.1),
       fun b hb hbu => hJS.2.2.2 b hb (hbu x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
         (hbu y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  have hsupT : LATTICE3.posetJoin T (FUNCT_1.apply f x) (FUNCT_1.apply f y) =
      YELLOW_0.sup (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) T ∧
      YELLOW_0.exSupOf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) T :=
    (YELLOW_0.th30 hPT.2.2 hJT.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (fun h => h ▸ hJT.2.1) (fun h => h ▸ hJT.2.2.1),
       fun b hb hbu => hJT.2.2.2 b hb (hbu _ hfx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbu _ hfy ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
  constructor
  · intro hpres
    have hp := hpres hsupS.2
    rw [hIm, ← hsupT.1, ← hsupS.1] at hp
    exact hp.2.symm
  · intro heq _
    rw [hIm]
    refine ⟨hsupT.2, ?_⟩
    rw [← hsupT.1, ← hsupS.1, heq]

/-- Mizar `YELLOW_3:scheme InfUnion`. -/
theorem sch_InfUnion {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    (P : TarskiSet.{u} → Prop) :
    let F := AXIOMS.sep (ZFMISC_1.bool L.carrier) P
    let I := AXIOMS.sep L.carrier (fun z => ∃ X, X ∈ F ∧ z = YELLOW_0.inf X L)
    ORDERS_2.le L (YELLOW_0.inf (TARSKI.union F) L) (YELLOW_0.inf I L) := by
  intro F I
  have hexU := (YELLOW_0.th17 hc ha (TARSKI.union F)).2
  have hexI := (YELLOW_0.th17 hc ha I).2
  have hiU := (YELLOW_0.th33 hc ha (inf_mem hexU) (TARSKI.union F)).mp rfl
  have hiI := (YELLOW_0.th33 hc ha (inf_mem hexI) I).mp rfl
  apply hiI.2 _ (inf_mem hexU)
  intro z _ hzI
  obtain ⟨_, X, hXF, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hzI
  have hexX := (YELLOW_0.th17 hc ha X).2
  have hiX := (YELLOW_0.th33 hc ha (inf_mem hexX) X).mp rfl
  apply hiX.2 _ (inf_mem hexU)
  intro x hx hxX
  exact hiU.1 x hx ((TARSKI.def4 F x).mpr ⟨X, hxX, hXF⟩)

/-- Mizar `YELLOW_3:scheme InfofInfs`. -/
theorem sch_InfofInfs {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    (P : TarskiSet.{u} → Prop) :
    let F := AXIOMS.sep (ZFMISC_1.bool L.carrier) P
    let I := AXIOMS.sep L.carrier (fun z => ∃ X, X ∈ F ∧ z = YELLOW_0.inf X L)
    YELLOW_0.inf I L = YELLOW_0.inf (TARSKI.union F) L := by
  intro F I
  have hexU := (YELLOW_0.th17 hc hP.2.2 (TARSKI.union F)).2
  have hexI := (YELLOW_0.th17 hc hP.2.2 I).2
  have hiU := (YELLOW_0.th33 hc hP.2.2 (inf_mem hexU) (TARSKI.union F)).mp rfl
  have hiI := (YELLOW_0.th33 hc hP.2.2 (inf_mem hexI) I).mp rfl
  have hle1 : ORDERS_2.le L (YELLOW_0.inf I L) (YELLOW_0.inf (TARSKI.union F) L) := by
    apply hiU.2 _ (inf_mem hexI)
    intro x hx hxU
    obtain ⟨X, hxX, hXF⟩ := (TARSKI.def4 F x).mp hxU
    have hexX := (YELLOW_0.th17 hc hP.2.2 X).2
    have hiX := (YELLOW_0.th33 hc hP.2.2 (inf_mem hexX) X).mp rfl
    have hinfX_in_I : YELLOW_0.inf X L ∈ I :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨inf_mem hexX, X, hXF, rfl⟩
    exact hP.2.1 _ (YELLOW_0.inf X L) x (inf_mem hexI) (inf_mem hexX) hx
      (hiI.1 _ (inf_mem hexX) hinfX_in_I) (hiX.1 x hx hxX)
  exact hP.2.2 _ _ (inf_mem hexI) (inf_mem hexU) hle1 (sch_InfUnion hc hP.2.2 P)

/-- Mizar `YELLOW_3:scheme SupUnion`. -/
theorem sch_SupUnion {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    (P : TarskiSet.{u} → Prop) :
    let F := AXIOMS.sep (ZFMISC_1.bool L.carrier) P
    let S := AXIOMS.sep L.carrier (fun z => ∃ X, X ∈ F ∧ z = YELLOW_0.sup X L)
    ORDERS_2.le L (YELLOW_0.sup S L) (YELLOW_0.sup (TARSKI.union F) L) := by
  intro F S
  have hexU := (YELLOW_0.th17 hc ha (TARSKI.union F)).1
  have hexS := (YELLOW_0.th17 hc ha S).1
  have hsU := (YELLOW_0.th32 hc ha (sup_mem hexU) (TARSKI.union F)).mp rfl
  have hsS := (YELLOW_0.th32 hc ha (sup_mem hexS) S).mp rfl
  apply hsS.2 _ (sup_mem hexU)
  intro z _ hzS
  obtain ⟨_, X, hXF, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hzS
  have hexX := (YELLOW_0.th17 hc ha X).1
  have hsX := (YELLOW_0.th32 hc ha (sup_mem hexX) X).mp rfl
  apply hsX.2 _ (sup_mem hexU)
  intro x hx hxX
  exact hsU.1 x hx ((TARSKI.def4 F x).mpr ⟨X, hxX, hXF⟩)

/-- Mizar `YELLOW_3:scheme SupofSups`. -/
theorem sch_SupofSups {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    (P : TarskiSet.{u} → Prop) :
    let F := AXIOMS.sep (ZFMISC_1.bool L.carrier) P
    let S := AXIOMS.sep L.carrier (fun z => ∃ X, X ∈ F ∧ z = YELLOW_0.sup X L)
    YELLOW_0.sup S L = YELLOW_0.sup (TARSKI.union F) L := by
  intro F S
  have hexU := (YELLOW_0.th17 hc hP.2.2 (TARSKI.union F)).1
  have hexS := (YELLOW_0.th17 hc hP.2.2 S).1
  have hsU := (YELLOW_0.th32 hc hP.2.2 (sup_mem hexU) (TARSKI.union F)).mp rfl
  have hsS := (YELLOW_0.th32 hc hP.2.2 (sup_mem hexS) S).mp rfl
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (TARSKI.union F) L) (YELLOW_0.sup S L) := by
    apply hsU.2 _ (sup_mem hexS)
    intro x hx hxU
    obtain ⟨X, hxX, hXF⟩ := (TARSKI.def4 F x).mp hxU
    have hexX := (YELLOW_0.th17 hc hP.2.2 X).1
    have hsX := (YELLOW_0.th32 hc hP.2.2 (sup_mem hexX) X).mp rfl
    have hsupX_in_S : YELLOW_0.sup X L ∈ S :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨sup_mem hexX, X, hXF, rfl⟩
    exact hP.2.1 x (YELLOW_0.sup X L) _ hx (sup_mem hexX) (sup_mem hexS)
      (hsX.1 x hx hxX) (hsS.1 _ (sup_mem hexX) hsupX_in_S)
  exact hP.2.2 _ _ (sup_mem hexS) (sup_mem hexU) (sch_SupUnion hc hP.2.2 P) hle1

/-! ## Properties of Cartesian Products of Relational Structures -/

/-- Mizar `YELLOW_3:def 1` (`Def1`): product relation `["P, R"]`. -/
noncomputable def relProd (P R : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep
    (ZFMISC_1.product (ZFMISC_1.product (RELAT_1.dom P) (RELAT_1.dom R))
                      (ZFMISC_1.product (RELAT_1.rng P) (RELAT_1.rng R)))
    (fun z => ∃ p q s t,
      z = TARSKI.pair (TARSKI.pair p q) (TARSKI.pair s t) ∧
        TARSKI.pair p s ∈ P ∧ TARSKI.pair q t ∈ R)

theorem relProd_isRelation (P R : TarskiSet.{u}) : RELAT_1.isRelation (relProd P R) :=
  fun z hz => by
    obtain ⟨p, q, s, t, rfl, _, _⟩ := ((AXIOMS.sep_iff _ _ z).mp hz).2
    exact ⟨TARSKI.pair p q, TARSKI.pair s t, rfl⟩

theorem def1 {P R x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ relProd P R ↔
      ∃ p q s t, x = TARSKI.pair p q ∧ y = TARSKI.pair s t ∧
        TARSKI.pair p s ∈ P ∧ TARSKI.pair q t ∈ R := by
  constructor
  · intro h
    obtain ⟨p, q, s, t, hpair, hps, hqt⟩ := ((AXIOMS.sep_iff _ _ _).mp h).2
    obtain ⟨hx, hy⟩ := XTUPLE_0.th1 hpair
    exact ⟨p, q, s, t, hx, hy, hps, hqt⟩
  · rintro ⟨p, q, s, t, rfl, rfl, hps, hqt⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr
      ⟨ZFMISC_1.th87.mpr ⟨(RELAT_1.dom_iff P p).mpr ⟨s, hps⟩, (RELAT_1.dom_iff R q).mpr ⟨t, hqt⟩⟩,
       ZFMISC_1.th87.mpr ⟨(RELAT_1.rng_iff P s).mpr ⟨p, hps⟩, (RELAT_1.rng_iff R t).mpr ⟨q, hqt⟩⟩⟩,
      p, q, s, t, rfl, hps, hqt⟩

/-- Mizar `YELLOW_3:10` (`Th10`): characterization of `x ∈ ["P, R"]`. -/
theorem th10 {P R x : TarskiSet.{u}} :
    x ∈ relProd P R ↔
      TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst x)) (XTUPLE_0.fst (XTUPLE_0.snd x)) ∈ P ∧
      TARSKI.pair (XTUPLE_0.snd (XTUPLE_0.fst x)) (XTUPLE_0.snd (XTUPLE_0.snd x)) ∈ R ∧
      (∃ a b, x = TARSKI.pair a b) ∧
      (∃ c d, XTUPLE_0.fst x = TARSKI.pair c d) ∧
      (∃ e f, XTUPLE_0.snd x = TARSKI.pair e f) := by
  constructor
  · intro hx
    obtain ⟨p, q, s, t, rfl, hps, hqt⟩ := ((AXIOMS.sep_iff _ _ x).mp hx).2
    simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨hps, hqt, ⟨_, _, rfl⟩, ⟨p, q, rfl⟩, ⟨s, t, rfl⟩⟩
  · rintro ⟨hps, hqt, ⟨a, b, rfl⟩, ⟨c, d, ha⟩, ⟨e, f, hb⟩⟩
    simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hps hqt ha hb
    subst ha; subst hb
    simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hps hqt
    exact def1.mpr ⟨c, d, e, f, rfl, rfl, hps, hqt⟩

theorem relProd_isRelationOf {A B X Y P R : TarskiSet.{u}}
    (hP : RELSET_1.isRelationOf P A B) (hR : RELSET_1.isRelationOf R X Y) :
    RELSET_1.isRelationOf (relProd P R) (ZFMISC_1.product A X) (ZFMISC_1.product B Y) := by
  intro z hz
  obtain ⟨p, q, s, t, rfl, hps, hqt⟩ := ((AXIOMS.sep_iff _ _ z).mp hz).2
  have ⟨hpA, hsB⟩ := ZFMISC_1.th87.mp (hP _ hps)
  have ⟨hqX, htY⟩ := ZFMISC_1.th87.mp (hR _ hqt)
  exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hpA, hqX⟩, ZFMISC_1.th87.mpr ⟨hsB, htY⟩⟩

/-- Mizar `YELLOW_3:def 2` (`Def2`): Cartesian product relational structure `[:X, Y:]`. -/
noncomputable def prodRelStr (X Y : RelStr.{u}) : RelStr.{u} where
  carrier := ZFMISC_1.product X.carrier Y.carrier
  InternalRel := relProd X.InternalRel Y.InternalRel
  internalRel_rel := relProd_isRelationOf X.internalRel_rel Y.internalRel_rel

/-- Mizar `YELLOW_3:11` (`Th11`): `a ≤ c ∧ b ≤ d ↔ [a, b] ≤ [c, d]` in `[:S1, S2:]`. -/
theorem th11 {S1 S2 : RelStr.{u}} {a b c d : TarskiSet.{u}} :
    (ORDERS_2.le S1 a c ∧ ORDERS_2.le S2 b d) ↔
      ORDERS_2.le (prodRelStr S1 S2) (TARSKI.pair a b) (TARSKI.pair c d) := by
  change (TARSKI.pair a c ∈ S1.InternalRel ∧ TARSKI.pair b d ∈ S2.InternalRel) ↔
    TARSKI.pair (TARSKI.pair a b) (TARSKI.pair c d) ∈ relProd S1.InternalRel S2.InternalRel
  constructor
  · rintro ⟨h1, h2⟩; exact def1.mpr ⟨a, b, c, d, rfl, rfl, h1, h2⟩
  · intro h
    obtain ⟨p, q, s, t, h1, h2, hps, hqt⟩ := def1.mp h
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 h1
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 h2
    exact ⟨hps, hqt⟩

/-- Mizar `YELLOW_3:12` (`Th12`): `x ≤ y ↔ x`1 ≤ y`1 ∧ x`2 ≤ y`2` in `[:S1, S2:]`. -/
theorem th12 {S1 S2 : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ (prodRelStr S1 S2).carrier) (hy : y ∈ (prodRelStr S1 S2).carrier) :
    ORDERS_2.le (prodRelStr S1 S2) x y ↔
      ORDERS_2.le S1 (XTUPLE_0.fst x) (XTUPLE_0.fst y) ∧
      ORDERS_2.le S2 (XTUPLE_0.snd x) (XTUPLE_0.snd y) := by
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier x).mp hx
  obtain ⟨c, d, _, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier y).mp hy
  simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th11.symm

/-- Mizar `YELLOW_3:13`: extensionality of functions from `[:A, B:]` to `C`. -/
theorem th13 {A B C : RelStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (prodRelStr A B).carrier C.carrier)
    (hg : FUNCT_2.isFunctionOf g (prodRelStr A B).carrier C.carrier)
    (heq : ∀ x y, x ∈ A.carrier → y ∈ B.carrier →
      FUNCT_1.apply f (TARSKI.pair x y) = FUNCT_1.apply g (TARSKI.pair x y)) :
    f = g := by
  have hdomf := fun_dom_eq hf hCne
  have hdomg := fun_dom_eq hg hCne
  refine FUNCT_1.th2 hf.1.1 hg.1.1 (hdomf.trans hdomg.symm) fun p hp => ?_
  rw [hdomf] at hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A.carrier B.carrier p).mp hp
  exact heq x y hx hy

/-! ## Cluster Registrations and Converses for `[:X, Y:]` -/

theorem prodRelStr_nonempty {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) :
    ¬ STRUCT_0.isEmpty (prodRelStr X Y).toOneSorted := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hY
  intro hemp
  have hmem : TARSKI.pair x y ∈ (prodRelStr X Y).carrier := ZFMISC_1.th87.mpr ⟨hx, hy⟩
  rw [hemp] at hmem; exact not_mem_empty _ hmem

theorem prodRelStr_reflexive {X Y : RelStr.{u}}
    (hX : ORDERS_2.isReflexive X) (hY : ORDERS_2.isReflexive Y) :
    ORDERS_2.isReflexive (prodRelStr X Y) := by
  intro p hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  exact th11.mp ⟨hX x hx, hY y hy⟩

theorem prodRelStr_antisymmetric {X Y : RelStr.{u}}
    (hX : ORDERS_2.isAntisymmetric X) (hY : ORDERS_2.isAntisymmetric Y) :
    ORDERS_2.isAntisymmetric (prodRelStr X Y) := by
  intro p q hp hq hpq hqp
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier q).mp hq
  obtain ⟨hac, hbd⟩ := th11.mpr hpq
  obtain ⟨hca, hdb⟩ := th11.mpr hqp
  rw [hX a c ha hc hac hca, hY b d hb hd hbd hdb]

theorem prodRelStr_transitive {X Y : RelStr.{u}}
    (hX : ORDERS_2.isTransitive X) (hY : ORDERS_2.isTransitive Y) :
    ORDERS_2.isTransitive (prodRelStr X Y) := by
  intro p q r hp hq hr hpq hqr
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier q).mp hq
  obtain ⟨e, f, he, hf, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier r).mp hr
  obtain ⟨hac, hbd⟩ := th11.mpr hpq
  obtain ⟨hce, hdf⟩ := th11.mpr hqr
  exact th11.mp ⟨hX a c e ha hc he hac hce, hY b d f hb hd hf hbd hdf⟩

theorem prodRelStr_withSuprema {X Y : RelStr.{u}}
    (hX : LATTICE3.withSuprema X) (hY : LATTICE3.withSuprema Y) :
    LATTICE3.withSuprema (prodRelStr X Y) := by
  refine ⟨prodRelStr_nonempty hX.1 hY.1, fun p q hp hq => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier q).mp hq
  obtain ⟨u, hu, hau, hcu, hule⟩ := hX.2 a c ha hc
  obtain ⟨v, hv, hbv, hdv, hvle⟩ := hY.2 b d hb hd
  refine ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, th11.mp ⟨hau, hbv⟩, th11.mp ⟨hcu, hdv⟩,
    fun r hr hpr hqr => ?_⟩
  obtain ⟨e, f, he, hf, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier r).mp hr
  exact th11.mp ⟨hule e he (th11.mpr hpr).1 (th11.mpr hqr).1, hvle f hf (th11.mpr hpr).2 (th11.mpr hqr).2⟩

theorem prodRelStr_withInfima {X Y : RelStr.{u}}
    (hX : LATTICE3.withInfima X) (hY : LATTICE3.withInfima Y) :
    LATTICE3.withInfima (prodRelStr X Y) := by
  refine ⟨prodRelStr_nonempty hX.1 hY.1, fun p q hp hq => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier q).mp hq
  obtain ⟨u, hu, hua, huc, hugr⟩ := hX.2 a c ha hc
  obtain ⟨v, hv, hvb, hvd, hvgr⟩ := hY.2 b d hb hd
  refine ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, th11.mp ⟨hua, hvb⟩, th11.mp ⟨huc, hvd⟩,
    fun r hr hrp hrq => ?_⟩
  obtain ⟨e, f, he, hf, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier r).mp hr
  exact th11.mp ⟨hugr e he (th11.mpr hrp).1 (th11.mpr hrq).1, hvgr f hf (th11.mpr hrp).2 (th11.mpr hrq).2⟩

/-- Mizar `YELLOW_3:14`: `[:X, Y:]` non-empty → `X` and `Y` non-empty. -/
theorem th14 {X Y : RelStr.{u}} (hne : ¬ STRUCT_0.isEmpty (prodRelStr X Y).toOneSorted) :
    ¬ STRUCT_0.isEmpty X.toOneSorted ∧ ¬ STRUCT_0.isEmpty Y.toOneSorted := by
  obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hne
  obtain ⟨x, y, hx, hy, _⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
  exact ⟨fun h => by rw [h] at hx; exact not_mem_empty x hx,
         fun h => by rw [h] at hy; exact not_mem_empty y hy⟩

/-- Mizar `YELLOW_3:15`: `[:X, Y:]` reflexive → `X` and `Y` reflexive. -/
theorem th15 {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hr : ORDERS_2.isReflexive (prodRelStr X Y)) :
    ORDERS_2.isReflexive X ∧ ORDERS_2.isReflexive Y := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hY
  exact ⟨fun x hx => (th11.mpr (hr _ (ZFMISC_1.th87.mpr ⟨hx, hy0⟩))).1,
         fun y hy => (th11.mpr (hr _ (ZFMISC_1.th87.mpr ⟨hx0, hy⟩))).2⟩

/-- Mizar `YELLOW_3:16`: `[:X, Y:]` antisymmetric → `X` and `Y` antisymmetric. -/
theorem th16 {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hrX : ORDERS_2.isReflexive X) (hrY : ORDERS_2.isReflexive Y)
    (ha : ORDERS_2.isAntisymmetric (prodRelStr X Y)) :
    ORDERS_2.isAntisymmetric X ∧ ORDERS_2.isAntisymmetric Y := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hY
  refine ⟨fun a c haX hcX hac hca => ?_, fun b d hbY hdY hbd hdb => ?_⟩
  · have heq := ha _ _ (ZFMISC_1.th87.mpr ⟨haX, hy0⟩) (ZFMISC_1.th87.mpr ⟨hcX, hy0⟩)
      (th11.mp ⟨hac, hrY y0 hy0⟩) (th11.mp ⟨hca, hrY y0 hy0⟩)
    exact (XTUPLE_0.th1 heq).1
  · have heq := ha _ _ (ZFMISC_1.th87.mpr ⟨hx0, hbY⟩) (ZFMISC_1.th87.mpr ⟨hx0, hdY⟩)
      (th11.mp ⟨hrX x0 hx0, hbd⟩) (th11.mp ⟨hrX x0 hx0, hdb⟩)
    exact (XTUPLE_0.th1 heq).2

/-- Mizar `YELLOW_3:17`: `[:X, Y:]` transitive → `X` and `Y` transitive. -/
theorem th17 {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hrX : ORDERS_2.isReflexive X) (hrY : ORDERS_2.isReflexive Y)
    (ht : ORDERS_2.isTransitive (prodRelStr X Y)) :
    ORDERS_2.isTransitive X ∧ ORDERS_2.isTransitive Y := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hY
  refine ⟨fun a c e ha hc he hac hce => ?_, fun b d f hb hd hf hbd hdf => ?_⟩
  · exact (th11.mpr (ht _ _ _ (ZFMISC_1.th87.mpr ⟨ha, hy0⟩) (ZFMISC_1.th87.mpr ⟨hc, hy0⟩)
      (ZFMISC_1.th87.mpr ⟨he, hy0⟩) (th11.mp ⟨hac, hrY y0 hy0⟩) (th11.mp ⟨hce, hrY y0 hy0⟩))).1
  · exact (th11.mpr (ht _ _ _ (ZFMISC_1.th87.mpr ⟨hx0, hb⟩) (ZFMISC_1.th87.mpr ⟨hx0, hd⟩)
      (ZFMISC_1.th87.mpr ⟨hx0, hf⟩) (th11.mp ⟨hrX x0 hx0, hbd⟩) (th11.mp ⟨hrX x0 hx0, hdf⟩))).2

/-- Mizar `YELLOW_3:18`: `[:X, Y:]` with_suprema → `X` and `Y` with_suprema. -/
theorem th18 {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hrX : ORDERS_2.isReflexive X) (hrY : ORDERS_2.isReflexive Y)
    (hS : LATTICE3.withSuprema (prodRelStr X Y)) :
    LATTICE3.withSuprema X ∧ LATTICE3.withSuprema Y := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hY
  refine ⟨⟨hX, fun a c ha hc => ?_⟩, ⟨hY, fun b d hb hd => ?_⟩⟩
  · obtain ⟨p, hp, h1, h2, hle⟩ := hS.2 _ _ (ZFMISC_1.th87.mpr ⟨ha, hy0⟩) (ZFMISC_1.th87.mpr ⟨hc, hy0⟩)
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
    exact ⟨u, hu, (th11.mpr h1).1, (th11.mpr h2).1, fun z hz haz hcz =>
      (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨hz, hy0⟩) (th11.mp ⟨haz, hrY y0 hy0⟩) (th11.mp ⟨hcz, hrY y0 hy0⟩))).1⟩
  · obtain ⟨p, hp, h1, h2, hle⟩ := hS.2 _ _ (ZFMISC_1.th87.mpr ⟨hx0, hb⟩) (ZFMISC_1.th87.mpr ⟨hx0, hd⟩)
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
    exact ⟨v, hv, (th11.mpr h1).2, (th11.mpr h2).2, fun z hz hbz hdz =>
      (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨hx0, hz⟩) (th11.mp ⟨hrX x0 hx0, hbz⟩) (th11.mp ⟨hrX x0 hx0, hdz⟩))).2⟩

/-- Mizar `YELLOW_3:19`: `[:X, Y:]` with_infima → `X` and `Y` with_infima. -/
theorem th19 {X Y : RelStr.{u}}
    (hX : ¬ STRUCT_0.isEmpty X.toOneSorted) (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hrX : ORDERS_2.isReflexive X) (hrY : ORDERS_2.isReflexive Y)
    (hI : LATTICE3.withInfima (prodRelStr X Y)) :
    LATTICE3.withInfima X ∧ LATTICE3.withInfima Y := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hY
  refine ⟨⟨hX, fun a c ha hc => ?_⟩, ⟨hY, fun b d hb hd => ?_⟩⟩
  · obtain ⟨p, hp, h1, h2, hgr⟩ := hI.2 _ _ (ZFMISC_1.th87.mpr ⟨ha, hy0⟩) (ZFMISC_1.th87.mpr ⟨hc, hy0⟩)
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
    exact ⟨u, hu, (th11.mpr h1).1, (th11.mpr h2).1, fun z hz hza hzc =>
      (th11.mpr (hgr _ (ZFMISC_1.th87.mpr ⟨hz, hy0⟩) (th11.mp ⟨hza, hrY y0 hy0⟩) (th11.mp ⟨hzc, hrY y0 hy0⟩))).1⟩
  · obtain ⟨p, hp, h1, h2, hgr⟩ := hI.2 _ _ (ZFMISC_1.th87.mpr ⟨hx0, hb⟩) (ZFMISC_1.th87.mpr ⟨hx0, hd⟩)
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
    exact ⟨v, hv, (th11.mpr h1).2, (th11.mpr h2).2, fun z hz hzb hzd =>
      (th11.mpr (hgr _ (ZFMISC_1.th87.mpr ⟨hx0, hz⟩) (th11.mp ⟨hrX x0 hx0, hzb⟩) (th11.mp ⟨hrX x0 hx0, hzd⟩))).2⟩

/-! ## Directed, Filtered, Upper, and Lower Subsets of Products -/

theorem prod_directed {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1 : WAYBEL_0.isDirected S1 D1) (hD2 : WAYBEL_0.isDirected S2 D2) :
    WAYBEL_0.isDirected (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) := by
  intro p q hp hq hpD hqD
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier q).mp hq
  obtain ⟨u, hu, huD, hau, hcu⟩ := hD1 a c ha hc (ZFMISC_1.th87.mp hpD).1 (ZFMISC_1.th87.mp hqD).1
  obtain ⟨v, hv, hvD, hbv, hdv⟩ := hD2 b d hb hd (ZFMISC_1.th87.mp hpD).2 (ZFMISC_1.th87.mp hqD).2
  exact ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, ZFMISC_1.th87.mpr ⟨huD, hvD⟩,
    th11.mp ⟨hau, hbv⟩, th11.mp ⟨hcu, hdv⟩⟩

/-- Mizar `YELLOW_3:20`: `[:D1, D2:]` directed → `D1` and `D2` directed. -/
theorem th20 {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hd : WAYBEL_0.isDirected (prodRelStr S1 S2) (ZFMISC_1.product D1 D2)) :
    WAYBEL_0.isDirected S1 D1 ∧ WAYBEL_0.isDirected S2 D2 := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hD2ne
  refine ⟨fun a c ha hc haD hcD => ?_, fun b d hb hd' hbD hdD => ?_⟩
  · obtain ⟨p, hp, hpD, h1, h2⟩ := hd _ _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub y0 hy0⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hD2sub y0 hy0⟩) (ZFMISC_1.th87.mpr ⟨haD, hy0⟩) (ZFMISC_1.th87.mpr ⟨hcD, hy0⟩)
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨u, hu, (ZFMISC_1.th87.mp hpD).1, (th11.mpr h1).1, (th11.mpr h2).1⟩
  · obtain ⟨p, hp, hpD, h1, h2⟩ := hd _ _ (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hd'⟩) (ZFMISC_1.th87.mpr ⟨hx0, hbD⟩) (ZFMISC_1.th87.mpr ⟨hx0, hdD⟩)
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨v, hv, (ZFMISC_1.th87.mp hpD).2, (th11.mpr h1).2, (th11.mpr h2).2⟩

/-- Mizar `YELLOW_3:21` (`Th21`): projections of a non-empty subset of `[:S1, S2:]` are non-empty. -/
theorem th21 {S1 S2 : RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    XTUPLE_0.proj1 D ≠ (∅ : TarskiSet.{u}) ∧ XTUPLE_0.proj2 D ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hDne
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp (hD p hp)
  exact ⟨fun h => by have m : a ∈ XTUPLE_0.proj1 D := (RELAT_1.dom_iff D a).mpr ⟨b, hp⟩; rw [h] at m; exact not_mem_empty a m,
         fun h => by have m : b ∈ XTUPLE_0.proj2 D := (RELAT_1.rng_iff D b).mpr ⟨a, hp⟩; rw [h] at m; exact not_mem_empty b m⟩

/-- Mizar `YELLOW_3:22`: projections of a directed subset of `[:S1, S2:]` are directed. -/
theorem th22 {S1 S2 : RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier) (hd : WAYBEL_0.isDirected (prodRelStr S1 S2) D) :
    WAYBEL_0.isDirected S1 (XTUPLE_0.proj1 D) ∧ WAYBEL_0.isDirected S2 (XTUPLE_0.proj2 D) := by
  refine ⟨fun a c ha hc ha1 hc1 => ?_, fun b d hb hd' hb2 hd2 => ?_⟩
  · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
    obtain ⟨d, hcd⟩ := (RELAT_1.dom_iff D c).mp hc1
    obtain ⟨p, hp, hpD, h1, h2⟩ := hd _ _ (hD _ hab) (hD _ hcd) hab hcd
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨u, hu, (RELAT_1.dom_iff D u).mpr ⟨v, hpD⟩, (th11.mpr h1).1, (th11.mpr h2).1⟩
  · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
    obtain ⟨c, hcd⟩ := (RELAT_1.rng_iff D d).mp hd2
    obtain ⟨p, hp, hpD, h1, h2⟩ := hd _ _ (hD _ hab) (hD _ hcd) hab hcd
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨v, hv, (RELAT_1.rng_iff D v).mpr ⟨u, hpD⟩, (th11.mpr h1).2, (th11.mpr h2).2⟩

theorem prod_filtered {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1 : WAYBEL_0.isFiltered S1 D1) (hD2 : WAYBEL_0.isFiltered S2 D2) :
    WAYBEL_0.isFiltered (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) := by
  intro p q hp hq hpD hqD
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier q).mp hq
  obtain ⟨u, hu, huD, hua, huc⟩ := hD1 a c ha hc (ZFMISC_1.th87.mp hpD).1 (ZFMISC_1.th87.mp hqD).1
  obtain ⟨v, hv, hvD, hvb, hvd⟩ := hD2 b d hb hd (ZFMISC_1.th87.mp hpD).2 (ZFMISC_1.th87.mp hqD).2
  exact ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, ZFMISC_1.th87.mpr ⟨huD, hvD⟩,
    th11.mp ⟨hua, hvb⟩, th11.mp ⟨huc, hvd⟩⟩

/-- Mizar `YELLOW_3:23`: `[:D1, D2:]` filtered → `D1` and `D2` filtered. -/
theorem th23 {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hf : WAYBEL_0.isFiltered (prodRelStr S1 S2) (ZFMISC_1.product D1 D2)) :
    WAYBEL_0.isFiltered S1 D1 ∧ WAYBEL_0.isFiltered S2 D2 := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hD2ne
  refine ⟨fun a c ha hc haD hcD => ?_, fun b d hb hd' hbD hdD => ?_⟩
  · obtain ⟨p, hp, hpD, h1, h2⟩ := hf _ _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub y0 hy0⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hD2sub y0 hy0⟩) (ZFMISC_1.th87.mpr ⟨haD, hy0⟩) (ZFMISC_1.th87.mpr ⟨hcD, hy0⟩)
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨u, hu, (ZFMISC_1.th87.mp hpD).1, (th11.mpr h1).1, (th11.mpr h2).1⟩
  · obtain ⟨p, hp, hpD, h1, h2⟩ := hf _ _ (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hd'⟩) (ZFMISC_1.th87.mpr ⟨hx0, hbD⟩) (ZFMISC_1.th87.mpr ⟨hx0, hdD⟩)
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨v, hv, (ZFMISC_1.th87.mp hpD).2, (th11.mpr h1).2, (th11.mpr h2).2⟩

/-- Mizar `YELLOW_3:24`: projections of a filtered subset of `[:S1, S2:]` are filtered. -/
theorem th24 {S1 S2 : RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier) (hf : WAYBEL_0.isFiltered (prodRelStr S1 S2) D) :
    WAYBEL_0.isFiltered S1 (XTUPLE_0.proj1 D) ∧ WAYBEL_0.isFiltered S2 (XTUPLE_0.proj2 D) := by
  refine ⟨fun a c ha hc ha1 hc1 => ?_, fun b d hb hd' hb2 hd2 => ?_⟩
  · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
    obtain ⟨d, hcd⟩ := (RELAT_1.dom_iff D c).mp hc1
    obtain ⟨p, hp, hpD, h1, h2⟩ := hf _ _ (hD _ hab) (hD _ hcd) hab hcd
    obtain ⟨u, v, hu, _, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨u, hu, (RELAT_1.dom_iff D u).mpr ⟨v, hpD⟩, (th11.mpr h1).1, (th11.mpr h2).1⟩
  · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
    obtain ⟨c, hcd⟩ := (RELAT_1.rng_iff D d).mp hd2
    obtain ⟨p, hp, hpD, h1, h2⟩ := hf _ _ (hD _ hab) (hD _ hcd) hab hcd
    obtain ⟨u, v, _, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact ⟨v, hv, (RELAT_1.rng_iff D v).mpr ⟨u, hpD⟩, (th11.mpr h1).2, (th11.mpr h2).2⟩

theorem prod_upper {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1 : WAYBEL_0.isUpper S1 D1) (hD2 : WAYBEL_0.isUpper S2 D2) :
    WAYBEL_0.isUpper (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) := by
  intro p q hp hq hpD hpq
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier q).mp hq
  obtain ⟨hac, hbd⟩ := th11.mpr hpq
  exact ZFMISC_1.th87.mpr
    ⟨hD1 a c ha hc (ZFMISC_1.th87.mp hpD).1 hac, hD2 b d hb hd (ZFMISC_1.th87.mp hpD).2 hbd⟩

/-- Mizar `YELLOW_3:25`: `[:D1, D2:]` upper → `D1` and `D2` upper. -/
theorem th25 {S1 S2 : RelStr.{u}}
    (hr1 : ORDERS_2.isReflexive S1) (hr2 : ORDERS_2.isReflexive S2)
    {D1 D2 : TarskiSet.{u}} (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hu : WAYBEL_0.isUpper (prodRelStr S1 S2) (ZFMISC_1.product D1 D2)) :
    WAYBEL_0.isUpper S1 D1 ∧ WAYBEL_0.isUpper S2 D2 := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hD2ne
  refine ⟨fun a c ha hc haD hac => ?_, fun b d hb hd hbD hbd => ?_⟩
  · exact (ZFMISC_1.th87.mp (hu _ _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub y0 hy0⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hD2sub y0 hy0⟩) (ZFMISC_1.th87.mpr ⟨haD, hy0⟩)
      (th11.mp ⟨hac, hr2 y0 (hD2sub y0 hy0)⟩))).1
  · exact (ZFMISC_1.th87.mp (hu _ _ (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hd⟩) (ZFMISC_1.th87.mpr ⟨hx0, hbD⟩)
      (th11.mp ⟨hr1 x0 (hD1sub x0 hx0), hbd⟩))).2

/-- Mizar `YELLOW_3:26`: projections of an upper subset of `[:S1, S2:]` are upper. -/
theorem th26 {S1 S2 : RelStr.{u}}
    (hr1 : ORDERS_2.isReflexive S1) (hr2 : ORDERS_2.isReflexive S2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S1 S2).carrier)
    (hu : WAYBEL_0.isUpper (prodRelStr S1 S2) D) :
    WAYBEL_0.isUpper S1 (XTUPLE_0.proj1 D) ∧ WAYBEL_0.isUpper S2 (XTUPLE_0.proj2 D) := by
  refine ⟨fun a c ha hc ha1 hac => ?_, fun b d hb hd hb2 hbd => ?_⟩
  · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
    have hb : b ∈ S2.carrier := (ZFMISC_1.th87.mp (hD _ hab)).2
    have hcb : TARSKI.pair c b ∈ D := hu _ _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hb⟩) hab (th11.mp ⟨hac, hr2 b hb⟩)
    exact (RELAT_1.dom_iff D c).mpr ⟨b, hcb⟩
  · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
    have ha : a ∈ S1.carrier := (ZFMISC_1.th87.mp (hD _ hab)).1
    have had : TARSKI.pair a d ∈ D := hu _ _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      (ZFMISC_1.th87.mpr ⟨ha, hd⟩) hab (th11.mp ⟨hr1 a ha, hbd⟩)
    exact (RELAT_1.rng_iff D d).mpr ⟨a, had⟩

theorem prod_lower {S1 S2 : RelStr.{u}} {D1 D2 : TarskiSet.{u}}
    (hD1 : WAYBEL_0.isLower S1 D1) (hD2 : WAYBEL_0.isLower S2 D2) :
    WAYBEL_0.isLower (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) := by
  intro p q hp hq hpD hqp
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier q).mp hq
  obtain ⟨hca, hdb⟩ := th11.mpr hqp
  exact ZFMISC_1.th87.mpr
    ⟨hD1 a c ha hc (ZFMISC_1.th87.mp hpD).1 hca, hD2 b d hb hd (ZFMISC_1.th87.mp hpD).2 hdb⟩

/-- Mizar `YELLOW_3:27`: `[:D1, D2:]` lower → `D1` and `D2` lower. -/
theorem th27 {S1 S2 : RelStr.{u}}
    (hr1 : ORDERS_2.isReflexive S1) (hr2 : ORDERS_2.isReflexive S2)
    {D1 D2 : TarskiSet.{u}} (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hl : WAYBEL_0.isLower (prodRelStr S1 S2) (ZFMISC_1.product D1 D2)) :
    WAYBEL_0.isLower S1 D1 ∧ WAYBEL_0.isLower S2 D2 := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hD2ne
  refine ⟨fun a c ha hc haD hca => ?_, fun b d hb hd hbD hdb => ?_⟩
  · exact (ZFMISC_1.th87.mp (hl _ _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub y0 hy0⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hD2sub y0 hy0⟩) (ZFMISC_1.th87.mpr ⟨haD, hy0⟩)
      (th11.mp ⟨hca, hr2 y0 (hD2sub y0 hy0)⟩))).1
  · exact (ZFMISC_1.th87.mp (hl _ _ (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hD1sub x0 hx0, hd⟩) (ZFMISC_1.th87.mpr ⟨hx0, hbD⟩)
      (th11.mp ⟨hr1 x0 (hD1sub x0 hx0), hdb⟩))).2

/-- Mizar `YELLOW_3:28`: projections of a lower subset of `[:S1, S2:]` are lower. -/
theorem th28 {S1 S2 : RelStr.{u}}
    (hr1 : ORDERS_2.isReflexive S1) (hr2 : ORDERS_2.isReflexive S2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S1 S2).carrier)
    (hl : WAYBEL_0.isLower (prodRelStr S1 S2) D) :
    WAYBEL_0.isLower S1 (XTUPLE_0.proj1 D) ∧ WAYBEL_0.isLower S2 (XTUPLE_0.proj2 D) := by
  refine ⟨fun a c ha hc ha1 hca => ?_, fun b d hb hd hb2 hdb => ?_⟩
  · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
    have hb : b ∈ S2.carrier := (ZFMISC_1.th87.mp (hD _ hab)).2
    have hcb : TARSKI.pair c b ∈ D := hl _ _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      (ZFMISC_1.th87.mpr ⟨hc, hb⟩) hab (th11.mp ⟨hca, hr2 b hb⟩)
    exact (RELAT_1.dom_iff D c).mpr ⟨b, hcb⟩
  · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
    have ha : a ∈ S1.carrier := (ZFMISC_1.th87.mp (hD _ hab)).1
    have had : TARSKI.pair a d ∈ D := hl _ _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      (ZFMISC_1.th87.mpr ⟨ha, hd⟩) hab (th11.mp ⟨hr1 a ha, hdb⟩)
    exact (RELAT_1.rng_iff D d).mpr ⟨a, had⟩

/-! ## Void Structures and Bounds/Suprema/Infima in Products -/

/-- Mizar `YELLOW_3:def 3` (`Def3`): `R is void`. -/
def isVoid (R : RelStr.{u}) : Prop :=
  R.InternalRel = (∅ : TarskiSet.{u})

theorem empty_isVoid {R : RelStr.{u}} (he : STRUCT_0.isEmpty R.toOneSorted) : isVoid R :=
  TARSKI.extensionality fun p =>
    ⟨fun hp => by
      obtain ⟨a, _, ha, _, _⟩ := (ZFMISC_1.def2 R.carrier R.carrier p).mp (R.internalRel_rel p hp)
      rw [he] at ha; exact (not_mem_empty a ha).elim,
     fun hp => (not_mem_empty p hp).elim⟩

theorem nonvoid_nonempty {R : RelStr.{u}} (hnv : ¬ isVoid R) : ¬ STRUCT_0.isEmpty R.toOneSorted :=
  fun he => hnv (empty_isVoid he)

theorem nonempty_reflexive_nonvoid {R : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty R.toOneSorted) (hr : ORDERS_2.isReflexive R) : ¬ isVoid R := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hne
  intro hv
  have hmem : TARSKI.pair x x ∈ R.InternalRel := hr x hx
  rw [hv] at hmem; exact not_mem_empty _ hmem

/-- Mizar `YELLOW_3:29` (`Th29`): `[x, y] is_>=_than [:D1, D2:] → x is_>=_than D1 ∧ y is_>=_than D2`. -/
theorem th29 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hle : LATTICE3.isSetLEThan (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) (TARSKI.pair x y)) :
    LATTICE3.isSetLEThan S1 D1 x ∧ LATTICE3.isSetLEThan S2 D2 y := by
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨b0, hb0⟩ := exists_mem_of_ne_empty hD2ne
  exact ⟨fun a ha haD => (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub b0 hb0⟩) (ZFMISC_1.th87.mpr ⟨haD, hb0⟩))).1,
         fun b hb hbD => (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨hD1sub a0 ha0, hb⟩) (ZFMISC_1.th87.mpr ⟨ha0, hbD⟩))).2⟩

/-- Mizar `YELLOW_3:30` (`Th30`): `x is_>=_than D1 ∧ y is_>=_than D2 → [x, y] is_>=_than [:D1, D2:]`. -/
theorem th30 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (h1 : LATTICE3.isSetLEThan S1 D1 x) (h2 : LATTICE3.isSetLEThan S2 D2 y) :
    LATTICE3.isSetLEThan (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) (TARSKI.pair x y) := by
  intro p hp hpD
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  exact th11.mp ⟨h1 a ha (ZFMISC_1.th87.mp hpD).1, h2 b hb (ZFMISC_1.th87.mp hpD).2⟩

/-- Mizar `YELLOW_3:31` (`Th31`): `[x, y] is_>=_than D ↔ x is_>=_than proj1 D ∧ y is_>=_than proj2 D`. -/
theorem th31 {S1 S2 : RelStr.{u}} {D x y : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier) :
    LATTICE3.isSetLEThan (prodRelStr S1 S2) D (TARSKI.pair x y) ↔
      LATTICE3.isSetLEThan S1 (XTUPLE_0.proj1 D) x ∧ LATTICE3.isSetLEThan S2 (XTUPLE_0.proj2 D) y := by
  constructor
  · intro h
    refine ⟨fun a _ ha1 => ?_, fun b _ hb2 => ?_⟩
    · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
      exact (th11.mpr (h _ (hD _ hab) hab)).1
    · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
      exact (th11.mpr (h _ (hD _ hab) hab)).2
  · rintro ⟨h1, h2⟩ p hp hpD
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact th11.mp ⟨h1 a ha ((RELAT_1.dom_iff D a).mpr ⟨b, hpD⟩),
                   h2 b hb ((RELAT_1.rng_iff D b).mpr ⟨a, hpD⟩)⟩

/-- Mizar `YELLOW_3:32` (`Th32`): `[x, y] is_<=_than [:D1, D2:] → x is_<=_than D1 ∧ y is_<=_than D2`. -/
theorem th32 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hle : LATTICE3.isLEThan (prodRelStr S1 S2) (TARSKI.pair x y) (ZFMISC_1.product D1 D2)) :
    LATTICE3.isLEThan S1 x D1 ∧ LATTICE3.isLEThan S2 y D2 := by
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hD1ne
  obtain ⟨b0, hb0⟩ := exists_mem_of_ne_empty hD2ne
  exact ⟨fun a ha haD => (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨ha, hD2sub b0 hb0⟩) (ZFMISC_1.th87.mpr ⟨haD, hb0⟩))).1,
         fun b hb hbD => (th11.mpr (hle _ (ZFMISC_1.th87.mpr ⟨hD1sub a0 ha0, hb⟩) (ZFMISC_1.th87.mpr ⟨ha0, hbD⟩))).2⟩

/-- Mizar `YELLOW_3:33` (`Th33`): `x is_<=_than D1 ∧ y is_<=_than D2 → [x, y] is_<=_than [:D1, D2:]`. -/
theorem th33 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (h1 : LATTICE3.isLEThan S1 x D1) (h2 : LATTICE3.isLEThan S2 y D2) :
    LATTICE3.isLEThan (prodRelStr S1 S2) (TARSKI.pair x y) (ZFMISC_1.product D1 D2) := by
  intro p hp hpD
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
  exact th11.mp ⟨h1 a ha (ZFMISC_1.th87.mp hpD).1, h2 b hb (ZFMISC_1.th87.mp hpD).2⟩

/-- Mizar `YELLOW_3:34` (`Th34`): `[x, y] is_<=_than D ↔ x is_<=_than proj1 D ∧ y is_<=_than proj2 D`. -/
theorem th34 {S1 S2 : RelStr.{u}} {D x y : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier) :
    LATTICE3.isLEThan (prodRelStr S1 S2) (TARSKI.pair x y) D ↔
      LATTICE3.isLEThan S1 x (XTUPLE_0.proj1 D) ∧ LATTICE3.isLEThan S2 y (XTUPLE_0.proj2 D) := by
  constructor
  · intro h
    refine ⟨fun a _ ha1 => ?_, fun b _ hb2 => ?_⟩
    · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff D a).mp ha1
      exact (th11.mpr (h _ (hD _ hab) hab)).1
    · obtain ⟨a, hab⟩ := (RELAT_1.rng_iff D b).mp hb2
      exact (th11.mpr (h _ (hD _ hab) hab)).2
  · rintro ⟨h1, h2⟩ p hp hpD
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    exact th11.mp ⟨h1 a ha ((RELAT_1.dom_iff D a).mpr ⟨b, hpD⟩),
                   h2 b hb ((RELAT_1.rng_iff D b).mpr ⟨a, hpD⟩)⟩

/-- Mizar `YELLOW_3:35` (`Th35`). -/
theorem th35 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 x y : TarskiSet.{u}}
    (hex1 : YELLOW_0.exSupOf D1 S1) (hex2 : YELLOW_0.exSupOf D2 S2)
    (hleast : ∀ b, b ∈ (prodRelStr S1 S2).carrier →
      LATTICE3.isSetLEThan (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) b →
      ORDERS_2.le (prodRelStr S1 S2) (TARSKI.pair x y) b) :
    (∀ c, c ∈ S1.carrier → LATTICE3.isSetLEThan S1 D1 c → ORDERS_2.le S1 x c) ∧
    (∀ d, d ∈ S2.carrier → LATTICE3.isSetLEThan S2 D2 d → ORDERS_2.le S2 y d) := by
  have hs1 := (YELLOW_0.th30 ha1 (sup_mem hex1) D1).mp ⟨rfl, hex1⟩
  have hs2 := (YELLOW_0.th30 ha2 (sup_mem hex2) D2).mp ⟨rfl, hex2⟩
  refine ⟨fun c hc hcD => ?_, fun d hd hdD => ?_⟩
  · exact (th11.mpr (hleast _ (ZFMISC_1.th87.mpr ⟨hc, sup_mem hex2⟩) (th30 hcD hs2.1))).1
  · exact (th11.mpr (hleast _ (ZFMISC_1.th87.mpr ⟨sup_mem hex1, hd⟩) (th30 hs1.1 hdD))).2

/-- Mizar `YELLOW_3:36` (`Th36`). -/
theorem th36 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 x y : TarskiSet.{u}}
    (hex1 : YELLOW_0.exInfOf D1 S1) (hex2 : YELLOW_0.exInfOf D2 S2)
    (hgreat : ∀ b, b ∈ (prodRelStr S1 S2).carrier →
      LATTICE3.isLEThan (prodRelStr S1 S2) b (ZFMISC_1.product D1 D2) →
      ORDERS_2.le (prodRelStr S1 S2) b (TARSKI.pair x y)) :
    (∀ c, c ∈ S1.carrier → LATTICE3.isLEThan S1 c D1 → ORDERS_2.le S1 c x) ∧
    (∀ d, d ∈ S2.carrier → LATTICE3.isLEThan S2 d D2 → ORDERS_2.le S2 d y) := by
  have hi1 := (YELLOW_0.th31 ha1 (inf_mem hex1) D1).mp ⟨rfl, hex1⟩
  have hi2 := (YELLOW_0.th31 ha2 (inf_mem hex2) D2).mp ⟨rfl, hex2⟩
  refine ⟨fun c hc hcD => ?_, fun d hd hdD => ?_⟩
  · exact (th11.mpr (hgreat _ (ZFMISC_1.th87.mpr ⟨hc, inf_mem hex2⟩) (th33 hcD hi2.1))).1
  · exact (th11.mpr (hgreat _ (ZFMISC_1.th87.mpr ⟨inf_mem hex1, hd⟩) (th33 hi1.1 hdD))).2

/-- Mizar `YELLOW_3:37`. -/
theorem th37 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (h1 : ∀ c, c ∈ S1.carrier → LATTICE3.isSetLEThan S1 D1 c → ORDERS_2.le S1 x c)
    (h2 : ∀ d, d ∈ S2.carrier → LATTICE3.isSetLEThan S2 D2 d → ORDERS_2.le S2 y d) :
    ∀ b, b ∈ (prodRelStr S1 S2).carrier →
      LATTICE3.isSetLEThan (prodRelStr S1 S2) (ZFMISC_1.product D1 D2) b →
      ORDERS_2.le (prodRelStr S1 S2) (TARSKI.pair x y) b := by
  intro b hb hbD
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier b).mp hb
  obtain ⟨hcD, hdD⟩ := th29 hD1sub hD2sub hD1ne hD2ne hbD
  exact th11.mp ⟨h1 c hc hcD, h2 d hd hdD⟩

/-- Mizar `YELLOW_3:38`. -/
theorem th38 {S1 S2 : RelStr.{u}} {D1 D2 x y : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (h1 : ∀ c, c ∈ S1.carrier → LATTICE3.isLEThan S1 c D1 → ORDERS_2.le S1 c x)
    (h2 : ∀ d, d ∈ S2.carrier → LATTICE3.isLEThan S2 d D2 → ORDERS_2.le S2 d y) :
    ∀ b, b ∈ (prodRelStr S1 S2).carrier →
      LATTICE3.isLEThan (prodRelStr S1 S2) b (ZFMISC_1.product D1 D2) →
      ORDERS_2.le (prodRelStr S1 S2) b (TARSKI.pair x y) := by
  intro b hb hbD
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier b).mp hb
  obtain ⟨hcD, hdD⟩ := th32 hD1sub hD2sub hD1ne hD2ne hbD
  exact th11.mp ⟨h1 c hc hcD, h2 d hd hdD⟩

/-- Mizar `YELLOW_3:39` (`Th39`): `ex_sup_of D1, S1 ∧ ex_sup_of D2, S2 ↔ ex_sup_of [:D1, D2:], [:S1, S2:]`. -/
theorem th39 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u})) :
    (YELLOW_0.exSupOf D1 S1 ∧ YELLOW_0.exSupOf D2 S2) ↔
      YELLOW_0.exSupOf (ZFMISC_1.product D1 D2) (prodRelStr S1 S2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  constructor
  · rintro ⟨hex1, hex2⟩
    have hs1 := (YELLOW_0.th30 ha1 (sup_mem hex1) D1).mp ⟨rfl, hex1⟩
    have hs2 := (YELLOW_0.th30 ha2 (sup_mem hex2) D2).mp ⟨rfl, hex2⟩
    exact (YELLOW_0.th15 hap _).mpr ⟨TARSKI.pair (YELLOW_0.sup D1 S1) (YELLOW_0.sup D2 S2),
      ZFMISC_1.th87.mpr ⟨sup_mem hex1, sup_mem hex2⟩, th30 hs1.1 hs2.1,
      th37 hD1sub hD2sub hD1ne hD2ne hs1.2 hs2.2⟩
  · intro hexP
    obtain ⟨p, hp, hpU, hple⟩ := (YELLOW_0.th15 hap _).mp hexP
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    obtain ⟨hxU, hyU⟩ := th29 hD1sub hD2sub hD1ne hD2ne hpU
    refine ⟨(YELLOW_0.th15 ha1 D1).mpr ⟨x, hx, hxU, fun c hc hcU => ?_⟩,
            (YELLOW_0.th15 ha2 D2).mpr ⟨y, hy, hyU, fun d hd hdU => ?_⟩⟩
    · exact (th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨hc, hy⟩) (th30 hcU hyU))).1
    · exact (th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨hx, hd⟩) (th30 hxU hdU))).2

/-- Mizar `YELLOW_3:40` (`Th40`): `ex_inf_of D1, S1 ∧ ex_inf_of D2, S2 ↔ ex_inf_of [:D1, D2:], [:S1, S2:]`. -/
theorem th40 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u})) :
    (YELLOW_0.exInfOf D1 S1 ∧ YELLOW_0.exInfOf D2 S2) ↔
      YELLOW_0.exInfOf (ZFMISC_1.product D1 D2) (prodRelStr S1 S2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  constructor
  · rintro ⟨hex1, hex2⟩
    have hi1 := (YELLOW_0.th31 ha1 (inf_mem hex1) D1).mp ⟨rfl, hex1⟩
    have hi2 := (YELLOW_0.th31 ha2 (inf_mem hex2) D2).mp ⟨rfl, hex2⟩
    exact (YELLOW_0.th16 hap _).mpr ⟨TARSKI.pair (YELLOW_0.inf D1 S1) (YELLOW_0.inf D2 S2),
      ZFMISC_1.th87.mpr ⟨inf_mem hex1, inf_mem hex2⟩, th33 hi1.1 hi2.1,
      th38 hD1sub hD2sub hD1ne hD2ne hi1.2 hi2.2⟩
  · intro hexP
    obtain ⟨p, hp, hpL, hpgr⟩ := (YELLOW_0.th16 hap _).mp hexP
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    obtain ⟨hxL, hyL⟩ := th32 hD1sub hD2sub hD1ne hD2ne hpL
    refine ⟨(YELLOW_0.th16 ha1 D1).mpr ⟨x, hx, hxL, fun c hc hcL => ?_⟩,
            (YELLOW_0.th16 ha2 D2).mpr ⟨y, hy, hyL, fun d hd hdL => ?_⟩⟩
    · exact (th11.mpr (hpgr _ (ZFMISC_1.th87.mpr ⟨hc, hy⟩) (th33 hcL hyL))).1
    · exact (th11.mpr (hpgr _ (ZFMISC_1.th87.mpr ⟨hx, hd⟩) (th33 hxL hdL))).2

/-- Mizar `YELLOW_3:41` (`Th41`): `ex_sup_of proj1 D, S1 ∧ ex_sup_of proj2 D, S2 ↔ ex_sup_of D, [:S1, S2:]`. -/
theorem th41 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S1 S2).carrier) :
    (YELLOW_0.exSupOf (XTUPLE_0.proj1 D) S1 ∧ YELLOW_0.exSupOf (XTUPLE_0.proj2 D) S2) ↔
      YELLOW_0.exSupOf D (prodRelStr S1 S2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  constructor
  · rintro ⟨hex1, hex2⟩
    have hs1 := (YELLOW_0.th30 ha1 (sup_mem hex1) _).mp ⟨rfl, hex1⟩
    have hs2 := (YELLOW_0.th30 ha2 (sup_mem hex2) _).mp ⟨rfl, hex2⟩
    refine (YELLOW_0.th15 hap D).mpr ⟨TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) S1) (YELLOW_0.sup (XTUPLE_0.proj2 D) S2),
      ZFMISC_1.th87.mpr ⟨sup_mem hex1, sup_mem hex2⟩, (th31 hD).mpr ⟨hs1.1, hs2.1⟩, fun b hb hbD => ?_⟩
    obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier b).mp hb
    obtain ⟨hcD, hdD⟩ := (th31 hD).mp hbD
    exact th11.mp ⟨hs1.2 c hc hcD, hs2.2 d hd hdD⟩
  · intro hexP
    obtain ⟨p, hp, hpU, hple⟩ := (YELLOW_0.th15 hap D).mp hexP
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    obtain ⟨hxU, hyU⟩ := (th31 hD).mp hpU
    refine ⟨(YELLOW_0.th15 ha1 _).mpr ⟨x, hx, hxU, fun c hc hcU => ?_⟩,
            (YELLOW_0.th15 ha2 _).mpr ⟨y, hy, hyU, fun d hd hdU => ?_⟩⟩
    · exact (th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨hc, hy⟩) ((th31 hD).mpr ⟨hcU, hyU⟩))).1
    · exact (th11.mpr (hple _ (ZFMISC_1.th87.mpr ⟨hx, hd⟩) ((th31 hD).mpr ⟨hxU, hdU⟩))).2

/-- Mizar `YELLOW_3:42` (`Th42`): `ex_inf_of proj1 D, S1 ∧ ex_inf_of proj2 D, S2 ↔ ex_inf_of D, [:S1, S2:]`. -/
theorem th42 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr S1 S2).carrier) :
    (YELLOW_0.exInfOf (XTUPLE_0.proj1 D) S1 ∧ YELLOW_0.exInfOf (XTUPLE_0.proj2 D) S2) ↔
      YELLOW_0.exInfOf D (prodRelStr S1 S2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  constructor
  · rintro ⟨hex1, hex2⟩
    have hi1 := (YELLOW_0.th31 ha1 (inf_mem hex1) _).mp ⟨rfl, hex1⟩
    have hi2 := (YELLOW_0.th31 ha2 (inf_mem hex2) _).mp ⟨rfl, hex2⟩
    refine (YELLOW_0.th16 hap D).mpr ⟨TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) S1) (YELLOW_0.inf (XTUPLE_0.proj2 D) S2),
      ZFMISC_1.th87.mpr ⟨inf_mem hex1, inf_mem hex2⟩, (th34 hD).mpr ⟨hi1.1, hi2.1⟩, fun b hb hbD => ?_⟩
    obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier b).mp hb
    obtain ⟨hcD, hdD⟩ := (th34 hD).mp hbD
    exact th11.mp ⟨hi1.2 c hc hcD, hi2.2 d hd hdD⟩
  · intro hexP
    obtain ⟨p, hp, hpL, hpgr⟩ := (YELLOW_0.th16 hap D).mp hexP
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp
    obtain ⟨hxL, hyL⟩ := (th34 hD).mp hpL
    refine ⟨(YELLOW_0.th16 ha1 _).mpr ⟨x, hx, hxL, fun c hc hcL => ?_⟩,
            (YELLOW_0.th16 ha2 _).mpr ⟨y, hy, hyL, fun d hd hdL => ?_⟩⟩
    · exact (th11.mpr (hpgr _ (ZFMISC_1.th87.mpr ⟨hc, hy⟩) ((th34 hD).mpr ⟨hcL, hyL⟩))).1
    · exact (th11.mpr (hpgr _ (ZFMISC_1.th87.mpr ⟨hx, hd⟩) ((th34 hD).mpr ⟨hxL, hdL⟩))).2

/-- Mizar `YELLOW_3:43` (`Th43`): `sup [:D1, D2:] = [sup D1, sup D2]`. -/
theorem th43 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hex1 : YELLOW_0.exSupOf D1 S1) (hex2 : YELLOW_0.exSupOf D2 S2) :
    YELLOW_0.sup (ZFMISC_1.product D1 D2) (prodRelStr S1 S2) =
      TARSKI.pair (YELLOW_0.sup D1 S1) (YELLOW_0.sup D2 S2) := by
  have hs1 := (YELLOW_0.th30 ha1 (sup_mem hex1) D1).mp ⟨rfl, hex1⟩
  have hs2 := (YELLOW_0.th30 ha2 (sup_mem hex2) D2).mp ⟨rfl, hex2⟩
  exact ((YELLOW_0.th30 (prodRelStr_antisymmetric ha1 ha2)
    (ZFMISC_1.th87.mpr ⟨sup_mem hex1, sup_mem hex2⟩) (ZFMISC_1.product D1 D2)).mpr
    ⟨th30 hs1.1 hs2.1, th37 hD1sub hD2sub hD1ne hD2ne hs1.2 hs2.2⟩).1.symm

/-- Mizar `YELLOW_3:44` (`Th44`): `inf [:D1, D2:] = [inf D1, inf D2]`. -/
theorem th44 {S1 S2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric S1) (ha2 : ORDERS_2.isAntisymmetric S2)
    {D1 D2 : TarskiSet.{u}}
    (hD1sub : D1 ⊆ S1.carrier) (hD2sub : D2 ⊆ S2.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hex1 : YELLOW_0.exInfOf D1 S1) (hex2 : YELLOW_0.exInfOf D2 S2) :
    YELLOW_0.inf (ZFMISC_1.product D1 D2) (prodRelStr S1 S2) =
      TARSKI.pair (YELLOW_0.inf D1 S1) (YELLOW_0.inf D2 S2) := by
  have hi1 := (YELLOW_0.th31 ha1 (inf_mem hex1) D1).mp ⟨rfl, hex1⟩
  have hi2 := (YELLOW_0.th31 ha2 (inf_mem hex2) D2).mp ⟨rfl, hex2⟩
  exact ((YELLOW_0.th31 (prodRelStr_antisymmetric ha1 ha2)
    (ZFMISC_1.th87.mpr ⟨inf_mem hex1, inf_mem hex2⟩) (ZFMISC_1.product D1 D2)).mpr
    ⟨th33 hi1.1 hi2.1, th38 hD1sub hD2sub hD1ne hD2ne hi1.2 hi2.2⟩).1.symm

/-- Cluster registration: `[:X, Y:]` is complete when `X` and `Y` are complete antisymmetric non-empty `RelStr`s. -/
theorem prodRelStr_complete {X Y : RelStr.{u}}
    (hXne : ¬ STRUCT_0.isEmpty X.toOneSorted) (hYne : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hcX : LATTICE3.isCompletePoset X) (hcY : LATTICE3.isCompletePoset Y)
    (haX : ORDERS_2.isAntisymmetric X) (haY : ORDERS_2.isAntisymmetric Y) :
    LATTICE3.isCompletePoset (prodRelStr X Y) :=
  YELLOW_2.th28 (prodRelStr_nonempty hXne hYne) fun _ hA =>
    (th42 haX haY hA).mp ⟨(YELLOW_0.th17 hcX haX _).2, (YELLOW_0.th17 hcY haY _).2⟩

/-- Mizar `YELLOW_3:45`: `[:X, Y:]` complete → `X` and `Y` complete (for non-empty lower-bounded antisymmetric `X, Y`). -/
theorem th45 {X Y : RelStr.{u}}
    (hXne : ¬ STRUCT_0.isEmpty X.toOneSorted) (hYne : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (_hlbX : YELLOW_0.isLowerBounded X) (_hlbY : YELLOW_0.isLowerBounded Y)
    (haX : ORDERS_2.isAntisymmetric X) (haY : ORDERS_2.isAntisymmetric Y)
    (hcP : LATTICE3.isCompletePoset (prodRelStr X Y)) :
    LATTICE3.isCompletePoset X ∧ LATTICE3.isCompletePoset Y := by
  have hap := prodRelStr_antisymmetric haX haY
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_empty hYne
  refine ⟨YELLOW_2.th24 hXne fun A => (YELLOW_2.th27 hXne (fun D1 hD1 => ?_) A).1,
          YELLOW_2.th24 hYne fun B => (YELLOW_2.th27 hYne (fun D2 hD2 => ?_) B).1⟩
  · by_cases hDe : D1 = (∅ : TarskiSet.{u})
    · rw [hDe]; exact (YELLOW_0.th42 _hlbX haX).1
    · have hne2 : TARSKI.singleton y0 ≠ (∅ : TarskiSet.{u}) := fun h => by
        have m : y0 ∈ TARSKI.singleton y0 := (TARSKI.def1 y0 y0).mpr rfl
        rw [h] at m; exact not_mem_empty y0 m
      have hsub2 : TARSKI.singleton y0 ⊆ Y.carrier := fun z hz => ((TARSKI.def1 y0 z).mp hz) ▸ hy0
      exact ((th39 haX haY hD1 hsub2 hDe hne2).mpr (YELLOW_0.th17 hcP hap _).1).1
  · by_cases hDe : D2 = (∅ : TarskiSet.{u})
    · rw [hDe]; exact (YELLOW_0.th42 _hlbY haY).1
    · have hne1 : TARSKI.singleton x0 ≠ (∅ : TarskiSet.{u}) := fun h => by
        have m : x0 ∈ TARSKI.singleton x0 := (TARSKI.def1 x0 x0).mpr rfl
        rw [h] at m; exact not_mem_empty x0 m
      have hsub1 : TARSKI.singleton x0 ⊆ X.carrier := fun z hz => ((TARSKI.def1 x0 z).mp hz) ▸ hx0
      exact ((th39 haX haY hsub1 hD2 hne1 hDe).mpr (YELLOW_0.th17 hcP hap _).1).2

/-- Mizar `YELLOW_3:46`: `sup D = [sup proj1 D, sup proj2 D]`. -/
theorem th46 {L1 L2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr L1 L2).carrier)
    (hex : LATTICE3.isCompletePoset (prodRelStr L1 L2) ∨ YELLOW_0.exSupOf D (prodRelStr L1 L2)) :
    YELLOW_0.sup D (prodRelStr L1 L2) =
      TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L1) (YELLOW_0.sup (XTUPLE_0.proj2 D) L2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  have hexD : YELLOW_0.exSupOf D (prodRelStr L1 L2) :=
    hex.elim (fun hc => (YELLOW_0.th17 hc hap D).1) id
  have ⟨hex1, hex2⟩ := (th41 ha1 ha2 hD).mpr hexD
  have hs1 := (YELLOW_0.th30 ha1 (sup_mem hex1) _).mp ⟨rfl, hex1⟩
  have hs2 := (YELLOW_0.th30 ha2 (sup_mem hex2) _).mp ⟨rfl, hex2⟩
  refine ((YELLOW_0.th30 hap (ZFMISC_1.th87.mpr ⟨sup_mem hex1, sup_mem hex2⟩) D).mpr
    ⟨(th31 hD).mpr ⟨hs1.1, hs2.1⟩, fun b hb hbD => ?_⟩).1.symm
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb
  obtain ⟨hcD, hdD⟩ := (th31 hD).mp hbD
  exact th11.mp ⟨hs1.2 c hc hcD, hs2.2 d hd hdD⟩

/-- Mizar `YELLOW_3:47`: `inf D = [inf proj1 D, inf proj2 D]`. -/
theorem th47 {L1 L2 : RelStr.{u}}
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {D : TarskiSet.{u}} (hD : D ⊆ (prodRelStr L1 L2).carrier)
    (hex : LATTICE3.isCompletePoset (prodRelStr L1 L2) ∨ YELLOW_0.exInfOf D (prodRelStr L1 L2)) :
    YELLOW_0.inf D (prodRelStr L1 L2) =
      TARSKI.pair (YELLOW_0.inf (XTUPLE_0.proj1 D) L1) (YELLOW_0.inf (XTUPLE_0.proj2 D) L2) := by
  have hap := prodRelStr_antisymmetric ha1 ha2
  have hexD : YELLOW_0.exInfOf D (prodRelStr L1 L2) :=
    hex.elim (fun hc => (YELLOW_0.th17 hc hap D).2) id
  have ⟨hex1, hex2⟩ := (th42 ha1 ha2 hD).mpr hexD
  have hi1 := (YELLOW_0.th31 ha1 (inf_mem hex1) _).mp ⟨rfl, hex1⟩
  have hi2 := (YELLOW_0.th31 ha2 (inf_mem hex2) _).mp ⟨rfl, hex2⟩
  refine ((YELLOW_0.th31 hap (ZFMISC_1.th87.mpr ⟨inf_mem hex1, inf_mem hex2⟩) D).mpr
    ⟨(th34 hD).mpr ⟨hi1.1, hi2.1⟩, fun b hb hbD => ?_⟩).1.symm
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb
  obtain ⟨hcD, hdD⟩ := (th34 hD).mp hbD
  exact th11.mp ⟨hi1.2 c hc hcD, hi2.2 d hd hdD⟩

/-- Mizar `YELLOW_3:48`: for a directed subset `D` of `[:S1, S2:]`, `[:proj1 D, proj2 D:] ⊆ downarrow D`. -/
theorem th48 {S1 S2 : RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier)
    (hd : WAYBEL_0.isDirected (prodRelStr S1 S2) D) :
    ZFMISC_1.product (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) ⊆ WAYBEL_0.downarrow (prodRelStr S1 S2) D := by
  intro p hp
  obtain ⟨a, b, ha1, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
  obtain ⟨b', hab'⟩ := (RELAT_1.dom_iff D a).mp ha1
  obtain ⟨a', ha'b⟩ := (RELAT_1.rng_iff D b).mp hb2
  have ha : a ∈ S1.carrier := (ZFMISC_1.th87.mp (hD _ hab')).1
  have hb : b ∈ S2.carrier := (ZFMISC_1.th87.mp (hD _ ha'b)).2
  obtain ⟨z, hz, hzD, h1, h2⟩ := hd _ _ (hD _ hab') (hD _ ha'b) hab' ha'b
  obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier z).mp hz
  exact (WAYBEL_0.def15 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)).mpr
    ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, th11.mp ⟨(th11.mpr h1).1, (th11.mpr h2).2⟩, hzD⟩

/-- Mizar `YELLOW_3:49`: for a filtered subset `D` of `[:S1, S2:]`, `[:proj1 D, proj2 D:] ⊆ uparrow D`. -/
theorem th49 {S1 S2 : RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (prodRelStr S1 S2).carrier)
    (hf : WAYBEL_0.isFiltered (prodRelStr S1 S2) D) :
    ZFMISC_1.product (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) ⊆ WAYBEL_0.uparrow (prodRelStr S1 S2) D := by
  intro p hp
  obtain ⟨a, b, ha1, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
  obtain ⟨b', hab'⟩ := (RELAT_1.dom_iff D a).mp ha1
  obtain ⟨a', ha'b⟩ := (RELAT_1.rng_iff D b).mp hb2
  have ha : a ∈ S1.carrier := (ZFMISC_1.th87.mp (hD _ hab')).1
  have hb : b ∈ S2.carrier := (ZFMISC_1.th87.mp (hD _ ha'b)).2
  obtain ⟨z, hz, hzD, h1, h2⟩ := hf _ _ (hD _ hab') (hD _ ha'b) hab' ha'b
  obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 S1.carrier S2.carrier z).mp hz
  exact (WAYBEL_0.def16 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)).mpr
    ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨hu, hv⟩, th11.mp ⟨(th11.mpr h1).1, (th11.mpr h2).2⟩, hzD⟩

/-- Mizar `YELLOW_3:scheme Kappa2DS`: defining a function `[:X, Y:] → Z` from a binary operation `F`. -/
theorem sch_Kappa2DS {X Y Z : RelStr.{u}} (hZne : ¬ STRUCT_0.isEmpty Z.toOneSorted)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, x ∈ X.carrier → y ∈ Y.carrier → F x y ∈ Z.carrier) :
    ∃ f, FUNCT_2.isFunctionOf f (prodRelStr X Y).carrier Z.carrier ∧
      ∀ x y, x ∈ X.carrier → y ∈ Y.carrier → FUNCT_1.apply f (TARSKI.pair x y) = F x y := by
  let f := AXIOMS.sep (ZFMISC_1.product (prodRelStr X Y).carrier Z.carrier)
    (fun q => ∃ x y, x ∈ X.carrier ∧ y ∈ Y.carrier ∧ q = TARSKI.pair (TARSKI.pair x y) (F x y))
  have hrel : RELAT_1.isRelation f := fun q hq => by
    obtain ⟨x, y, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ q).mp hq).2
    exact ⟨TARSKI.pair x y, F x y, rfl⟩
  have hfl : FUNCT_1.isFunctionLike f := fun p z1 z2 h1 h2 => by
    obtain ⟨x1, y1, _, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, y2, _, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨hp, rfl⟩ := XTUPLE_0.th1 hp2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp
    rfl
  have hdom : RELAT_1.dom f = (prodRelStr X Y).carrier := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      obtain ⟨_, hq⟩ := (RELAT_1.dom_iff f p).mp hp
      obtain ⟨x, y, hx, hy, hqeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hq).2
      rw [(XTUPLE_0.th1 hqeq).1]
      exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X.carrier Y.carrier p).mp hp
      exact (RELAT_1.dom_iff f _).mpr ⟨F x y, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, hF x y hx hy⟩, x, y, hx, hy, rfl⟩⟩
  have hf : FUNCT_2.isFunctionOf f (prodRelStr X Y).carrier Z.carrier :=
    ⟨⟨⟨hrel, hfl⟩, fun q hq => ((AXIOMS.sep_iff _ _ q).mp hq).1⟩,
     (FUNCT_2.def1 f _ Z.carrier).mpr ⟨fun _ => hdom, fun he => (hZne he).elim⟩⟩
  refine ⟨f, hf, fun x y hx hy => ?_⟩
  have hq : TARSKI.pair (TARSKI.pair x y) (F x y) ∈ f :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, hF x y hx hy⟩, x, y, hx, hy, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hq).2.symm

end YELLOW_3
