module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import RiehlVerity.CategoryTheory.GenericBrownPathFactorization

/-!
# Fibrant slices

Riehl–Verity, Elements of ∞-Category Theory, Definition C.1.1 and
Corollary C.1.7, author pre-publication PDF pp. 455–457.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite

namespace LeanFormalizations.RVBrownPath

namespace FibrantSlice

section ConnectedLimits

universe v u w z

variable {C : Type u} [Category.{v} C]

abbrev Slice (F : MorphismProperty C) (B : C) := F.Over (⊤ : MorphismProperty C) B

abbrev domain (F : MorphismProperty C) (B : C) : Slice F B ⥤ C :=
  MorphismProperty.Over.forget F ⊤ B ⋙ CategoryTheory.Over.forget B

@[instance_reducible]
noncomputable def createsConnected {J : Type w} [Category.{z} J] [IsConnected J]
    {F : MorphismProperty C} [F.IsStableUnderComposition] {B : C}
    (D : J ⥤ Slice F B) [HasLimit (D ⋙ domain F B)] (j : J)
    (proj : ∀ c : Cone (D ⋙ domain F B), IsLimit c → F (c.π.app j)) :
    CreatesLimit D (domain F B) := by
  let I := MorphismProperty.Over.forget F ⊤ B
  let U := CategoryTheory.Over.forget B
  letI : HasLimit ((D ⋙ I) ⋙ U) := inferInstanceAs (HasLimit (D ⋙ domain F B))
  letI : HasLimit (D ⋙ I) := hasLimit_of_created _ U
  let c := limit.cone (D ⋙ I)
  have hc : F c.pt.hom := by
    erw [← CategoryTheory.Over.w (c.π.app j)]
    exact F.comp_mem _ _ (proj _ (isLimitOfPreserves U (limit.isLimit (D ⋙ I))))
      (D.obj j).prop
  letI : CreatesLimit D I :=
    createsLimitOfFullyFaithfulOfIso (MorphismProperty.Over.mk ⊤ c.pt.hom hc) (Iso.refl _)
  exact compCreatesLimit I U

def TowerSteps (P : MorphismProperty C) (D : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ n : ℕ, P (D.map (homOfLE (Nat.le_succ n)).op)

def TowerAxiom (P : MorphismProperty C) : Prop :=
  ∀ (D : ℕᵒᵖ ⥤ C), TowerSteps P D →
    ∃ c : Cone D, Nonempty (IsLimit c) ∧ P (c.π.app (op 0))

theorem towerHasLimit {P : MorphismProperty C} (h : TowerAxiom P) {D : ℕᵒᵖ ⥤ C}
    (steps : TowerSteps P D) : HasLimit D := by
  obtain ⟨c, ⟨hc⟩, _⟩ := h D steps
  exact ⟨⟨⟨c, hc⟩⟩⟩

theorem towerProjection {P : MorphismProperty C} [P.IsStableUnderBaseChange]
    (h : TowerAxiom P) {D : ℕᵒᵖ ⥤ C} (steps : TowerSteps P D)
    (c : Cone D) (hc : IsLimit c) : P (c.π.app (op 0)) := by
  obtain ⟨d, ⟨hd⟩, hp⟩ := h D steps
  rw [← hc.conePointUniqueUpToIso_hom_comp hd (op 0)]
  exact RespectsIso.precomp P _ _ hp

@[instance_reducible]
noncomputable def createsTower {F P : MorphismProperty C} [F.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] {B : C} (D : ℕᵒᵖ ⥤ Slice F B) (hPF : P ≤ F)
    (h : TowerAxiom P) (steps : TowerSteps (P.inverseImage (domain F B)) D) :
    CreatesLimit D (domain F B) := by
  letI : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  letI := towerHasLimit h (D := D ⋙ domain F B) steps
  exact createsConnected D (op 0) fun c hc => hPF _ (towerProjection h (D := D ⋙ domain F B) steps c hc)

theorem towerProjectionSlice {F P : MorphismProperty C} [F.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] {B : C} (D : ℕᵒᵖ ⥤ Slice F B) (hPF : P ≤ F)
    (h : TowerAxiom P) (steps : TowerSteps (P.inverseImage (domain F B)) D)
    (c : Cone D) (hc : IsLimit c) : P ((c.π.app (op 0)).left) := by
  let := towerHasLimit h (D := D ⋙ domain F B) steps
  let := createsTower D hPF h steps
  exact towerProjection h (D := D ⋙ domain F B) steps _
    (isLimitOfPreserves (domain F B) hc)

theorem towerAxiomSlice {F P : MorphismProperty C} [F.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] {B : C} (hPF : P ≤ F) (h : TowerAxiom P) :
    TowerAxiom (P.inverseImage (domain F B)) := by
  intro D steps
  let := towerHasLimit h (D := D ⋙ domain F B) steps
  let := createsTower D hPF h steps
  let := hasLimit_of_created D (domain F B)
  exact ⟨limit.cone D, ⟨limit.isLimit D⟩, towerProjectionSlice D hPF h steps _ (limit.isLimit D)⟩

theorem fibrationTowerSlice {F : MorphismProperty C} [F.IsStableUnderComposition]
    [F.IsStableUnderBaseChange] {B : C} (h : TowerAxiom F) :
    TowerAxiom (F.inverseImage (domain F B)) :=
  towerAxiomSlice le_rfl h

theorem trivialFibrationTowerSlice {F W : MorphismProperty C} [F.IsStableUnderComposition]
    [(F ⊓ W).IsStableUnderBaseChange] {B : C} (h : TowerAxiom (F ⊓ W)) :
    TowerAxiom ((F ⊓ W).inverseImage (domain F B)) :=
  towerAxiomSlice inf_le_left h

end ConnectedLimits

section Products

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] {F : MorphismProperty C} {B : C}

variable {J : Type w} [HasLimitsOfShape (Discrete J) C]
  [F.IsStableUnderProductsOfShape J]
  (X : J → Slice F B)

abbrev productMap : (∏ᶜ fun j ↦ (X j).left) ⟶ (∏ᶜ fun _ : J ↦ B) :=
  Limits.Pi.map (fun j ↦ (X j).hom)

abbrev diagonal (J : Type w) (B : C) [HasProduct (fun _ : J ↦ B)] :=
  Pi.lift (fun _ : J ↦ 𝟙 B)

private theorem productMap_mem : F (productMap X) :=
  F.limMap (Discrete.natTrans _) (fun j ↦ (X j.as).prop)

variable [F.HasPullbacks] [F.IsStableUnderBaseChange]

local instance : HasPullback (productMap X) (diagonal J B) :=
  F.hasPullback _ (productMap_mem X)

private def productObject : Slice F B :=
  MorphismProperty.Over.mk ⊤ (pullback.snd (productMap X) (diagonal J B))
    (F.of_isPullback (IsPullback.of_hasPullback _ _) (productMap_mem X))

private def productLeg (j : J) : productObject X ⟶ X j :=
  MorphismProperty.Over.homMk (pullback.fst (productMap X) (diagonal J B) ≫ Pi.π _ j) (by
    have h := (IsPullback.of_hasPullback (productMap X) (diagonal J B)).w_assoc (Pi.π _ j)
    change _ ≫ _ ≫ Pi.π (fun _ : J ↦ B) j =
      _ ≫ _ ≫ Pi.π (fun _ : J ↦ B) j at h
    rw [Limits.Pi.map_π, Pi.lift_comp_π, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h)

private def fanLift (s : Fan X) : s.pt ⟶ productObject X :=
  MorphismProperty.Over.homMk (pullback.lift (Pi.lift (fun j ↦ (s.proj j).left)) s.pt.hom
    (show _ ≫ productMap X = _ ≫ diagonal J B by
      apply Pi.hom_ext
      intro j
      erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π, Category.comp_id,
        Pi.lift_comp_π_assoc, MorphismProperty.Over.w])) (pullback.lift_snd (f := productMap X) (g := diagonal J B) _ _ _)

private theorem fanLift_leg (s : Fan X) (j : J) : fanLift X s ≫ productLeg X j = s.proj j := by
  apply MorphismProperty.Over.Hom.ext
  change (pullback.lift _ _ _ : _ ⟶ Limits.pullback (productMap X) (diagonal J B)) ≫
    pullback.fst _ _ ≫ Pi.π _ j = _
  erw [pullback.lift_fst_assoc, Pi.lift_comp_π]

private def fanLimit : IsLimit (Fan.mk (productObject X) (productLeg X)) := by
  refine Fan.IsLimit.mk _ (fanLift X) (fanLift_leg X) ?_
  intro s m hm
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply Pi.hom_ext
    intro j
    erw [Category.assoc, Category.assoc]
    exact congrArg (fun a : s.pt ⟶ X j ↦ a.left) ((hm j).trans (fanLift_leg X s j).symm)
  · exact (MorphismProperty.Over.w m).trans (MorphismProperty.Over.w (fanLift X s)).symm

theorem hasProduct : HasProduct X := ⟨⟨_, fanLimit X⟩⟩

theorem hasProductsOfShape : HasLimitsOfShape (Discrete J) (Slice F B) where
  has_limit D := by
    let := hasProduct (D.obj ∘ Discrete.mk)
    exact hasLimit_of_iso Discrete.natIsoFunctor.symm

omit [HasLimitsOfShape (Discrete J) C] [F.IsStableUnderProductsOfShape J] in
theorem hasProducts [HasProducts.{w} C]
    (hF : ∀ I : Type w, F.IsStableUnderProductsOfShape I) :
    HasProducts.{w} (Slice F B) := by
  intro I
  let := hF I
  exact hasProductsOfShape

theorem productPullback [HasProduct X] :
    IsPullback (Pi.lift (fun j ↦ (Pi.π X j).left)) (∏ᶜ X).hom
      (Limits.Pi.map (fun j ↦ (X j).hom)) (Pi.lift (fun _ : J ↦ 𝟙 B)) := by
  let c : LimitCone (Discrete.functor X) := ⟨_, fanLimit X⟩
  let e := (limit.isoLimitCone c).symm
  refine (IsPullback.of_hasPullback (productMap X) (diagonal J B)).of_iso
    ((domain F B).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Pi.lift_comp_π]
    exact congrArg (fun f : productObject X ⟶ X j ↦ f.left)
      (limit.isoLimitCone_inv_π c (Discrete.mk j)).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (MorphismProperty.Over.w e.hom).symm

variable {X} {P : MorphismProperty C} [P.IsStableUnderProductsOfShape J]
  [P.IsStableUnderBaseChange]

theorem productMap_lifted {Y : J → Slice F B} [HasProduct X] [HasProduct Y]
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, P (f j).left) : P (Limits.Pi.map f).left := by
  let u := Limits.Pi.map (fun j ↦ (f j).left)
  have hu : u ≫ productMap Y = productMap X := by
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, MorphismProperty.Over.w,
      Limits.Pi.map_π]
  have w : Pi.lift (fun j ↦ (Pi.π X j).left) ≫ u =
      (Limits.Pi.map f).left ≫ Pi.lift (fun j ↦ (Pi.π Y j).left) := by
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    exact congrArg (fun a : ∏ᶜ X ⟶ Y j ↦ a.left) (Limits.Pi.map_π f j).symm
  have hp : P u := P.limMap (Discrete.natTrans _) (fun j ↦ hf j.as)
  refine P.of_isPullback (IsPullback.of_bot ?_ w (productPullback Y)) hp
  erw [MorphismProperty.Over.w (Limits.Pi.map f), hu]
  exact productPullback X

theorem lifted_isStableUnderProductsOfShape :
    (P.inverseImage (domain F B)).IsStableUnderProductsOfShape J :=
  IsStableUnderProductsOfShape.mk _ J (@fun _ _ _ _ f hf ↦ productMap_lifted f hf)

end

end Products

section Factorization

universe u v

variable {C : Type u} [Category.{v} C]

section Pullbacks

variable {F : MorphismProperty C} [F.IsStableUnderComposition]
  [F.IsStableUnderBaseChange] [F.HasPullbacks] {B : C}
  {X Y Z : F.Over ⊤ B} (f : X ⟶ Z) (g : Y ⟶ Z)

omit [F.IsStableUnderComposition] [F.IsStableUnderBaseChange] in
private theorem ambientPullback (hf : F f.left) : HasLimit (cospan f g ⋙ domain F B) := by
  let : HasPullback ((domain F B).map f) ((domain F B).map g) := F.hasPullback _ hf
  exact hasLimit_of_iso (cospanCompIso (domain F B) f g).symm

/-- The domain functor creates pullbacks along fibrations in the slice. -/
@[instance_reducible]
noncomputable def createsPullback (hf : F f.left) :
    CreatesLimit (cospan f g) (domain F B) := by
  let := ambientPullback f g hf
  apply createsConnected _ WalkingCospan.right
  intro c hc
  have h := (IsLimit.postcomposeHomEquiv (cospanCompIso (domain F B) f g) c).symm hc
  have hright := F.of_isPullback (IsPullback.of_isLimit h) hf
  change F (c.π.app WalkingCospan.right ≫ 𝟙 _) at hright
  simpa only [Category.comp_id] using hright

/-- The fibration class created by the domain functor has restricted pullbacks. -/
theorem hasPullbacks : (F.inverseImage (domain F B)).HasPullbacks where
  hasPullback g hf := by
    let := ambientPullback _ g hf
    let := createsPullback _ g hf
    exact hasLimit_of_created _ (domain F B)

end Pullbacks

/-- A pullback-stable subclass of the ambient fibrations pulls back in
the slice by the same square. -/
theorem isStableUnderBaseChange (F P : MorphismProperty C) [F.IsStableUnderComposition]
    [F.IsStableUnderBaseChange] [F.HasPullbacks] [P.IsStableUnderBaseChange]
    (hPF : P ≤ F) (B : C) : (P.inverseImage (domain F B)).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f g _ _} h hf := by
    let := ambientPullback g f (hPF _ hf)
    let := createsPullback g f (hPF _ hf)
    exact P.of_isPullback (h.map (domain F B)) hf

/-- Every map to a terminal object of the fibrant slice is a fibration. -/
theorem toTerminal (F : MorphismProperty C) [F.ContainsIdentities]
    [F.IsStableUnderBaseChange] {B : C} {T : F.Over ⊤ B} (hT : IsTerminal T)
    (X : F.Over ⊤ B) : F (hT.from X).left := by
  let h0 := MorphismProperty.Over.mkIdTerminal F B
  let e := h0.uniqueUpToIso hT
  have h0_left : (h0.from X).left = X.hom := by
    let f : X.left ⟶ B := (h0.from X).left
    exact (Category.comp_id f).symm.trans (MorphismProperty.Over.w (h0.from X))
  rw [hT.hom_ext (hT.from X) (h0.from X ≫ e.hom)]
  exact RespectsIso.postcomp F ((domain F B).map e.hom) ((domain F B).map (h0.from X))
    (by change F (h0.from X).left; exact h0_left.symm ▸ X.prop)

/-- Apply C.1.6 to the actual relative diagonal to obtain the path
object and both arrows over the chosen base. -/
theorem pathObjects (W F : MorphismProperty C) [HasBinaryProducts C] [HasTerminal C]
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    [F.IsMultiplicative] [F.IsStableUnderBaseChange] [F.HasPullbacks]
    [(F ⊓ W).IsStableUnderBaseChange]
    (terminalFibration : ∀ X : C, F (terminal.from X))
    (ambientPaths : ∀ B : C, ∃ (P : C) (d : B ⟶ P) (e : P ⟶ B ⨯ B),
      d ≫ e = prod.lift (𝟙 B) (𝟙 B) ∧ W d ∧ F e)
    (B : C) [HasBinaryProducts (F.Over ⊤ B)] (X : F.Over ⊤ B) :
    ∃ (P : F.Over ⊤ B) (d : X ⟶ P) (e : P ⟶ X ⨯ X),
      d ≫ e = prod.lift (𝟙 X) (𝟙 X) ∧
        (W.inverseImage (domain F B)) d ∧ (F.inverseImage (domain F B)) e := by
  let δ : X ⟶ X ⨯ X := prod.lift (𝟙 X) (𝟙 X)
  obtain ⟨_, _, _, _, _, _, ⟨h⟩⟩ :=
    exists_pathFactorization W F terminalFibration ambientPaths δ.left
  let P : F.Over ⊤ B := MorphismProperty.Over.mk ⊤ (h.p ≫ (X ⨯ X).hom)
    (F.comp_mem _ _ h.fibrationProjection (X ⨯ X).prop)
  let d : X ⟶ P := MorphismProperty.Over.homMk h.s (by
    change h.s ≫ h.p ≫ (X ⨯ X).hom = X.hom
    rw [← Category.assoc, h.factorization]
    exact MorphismProperty.Over.w δ)
  let e : P ⟶ X ⨯ X := MorphismProperty.Over.homMk h.p rfl
  exact ⟨P, d, e, MorphismProperty.Over.Hom.ext h.factorization,
    h.weakSection, h.fibrationProjection⟩

end Factorization

end FibrantSlice

/-- The six axioms of RV C.1.1 for the given weak equivalences and
fibrations, with products indexed by types in universe `w`. -/
structure FibrantObjectAxioms.{w, v, u} {C : Type u} [Category.{v} C]
    (W F : MorphismProperty C) : Prop where
  hasProducts : HasProducts.{w} C
  fibrationProducts (J : Type w) : F.IsStableUnderProductsOfShape J
  trivialFibrationProducts (J : Type w) : (F ⊓ W).IsStableUnderProductsOfShape J
  weakIdentities : W.ContainsIdentities
  weakTwoOutOfThree : W.HasTwoOutOfThreeProperty
  fibrationMultiplicative : F.IsMultiplicative
  fibrationPullbacks : F.HasPullbacks
  fibrationBaseChange : F.IsStableUnderBaseChange
  trivialFibrationBaseChange : (F ⊓ W).IsStableUnderBaseChange
  fibrationTowers : FibrantSlice.TowerAxiom F
  trivialFibrationTowers : FibrantSlice.TowerAxiom (F ⊓ W)
  terminalFibration [HasTerminal C] (X : C) : F (terminal.from X)
  pathObjects [HasBinaryProducts C] (B : C) :
    ∃ (P : C) (d : B ⟶ P) (e : P ⟶ B ⨯ B),
      d ≫ e = prod.lift (𝟙 B) (𝟙 B) ∧ W d ∧ F e

universe w v u

/-- RV C.1.7. Fibrations into `B` form a category of fibrant objects
with both morphism classes created by the domain functor. -/
theorem FibrantObjectAxioms.slice {C : Type u} [Category.{v} C]
    {W F : MorphismProperty C} (h : FibrantObjectAxioms.{w, v, u} W F) (B : C) :
    FibrantObjectAxioms.{w} (W.inverseImage (FibrantSlice.domain F B))
      (F.inverseImage (FibrantSlice.domain F B)) := by
  let : HasProducts.{w} C := h.hasProducts
  let := h.weakIdentities
  let := h.weakTwoOutOfThree
  let := h.fibrationMultiplicative
  let := h.fibrationPullbacks
  let := h.fibrationBaseChange
  let := h.trivialFibrationBaseChange
  refine
    { hasProducts := FibrantSlice.hasProducts (F := F) (B := B) h.fibrationProducts
      fibrationProducts := ?_
      trivialFibrationProducts := ?_
      weakIdentities := inferInstance
      weakTwoOutOfThree := inferInstance
      fibrationMultiplicative := inferInstance
      fibrationPullbacks := FibrantSlice.hasPullbacks
      fibrationBaseChange := FibrantSlice.isStableUnderBaseChange F F le_rfl B
      trivialFibrationBaseChange := FibrantSlice.isStableUnderBaseChange F (F ⊓ W) inf_le_left B
      fibrationTowers := FibrantSlice.fibrationTowerSlice h.fibrationTowers
      trivialFibrationTowers := FibrantSlice.trivialFibrationTowerSlice h.trivialFibrationTowers
      terminalFibration := ?_
      pathObjects := ?_ }
  · intro J
    let := h.fibrationProducts J
    exact FibrantSlice.lifted_isStableUnderProductsOfShape (P := F) (J := J)
  · intro J
    let := h.fibrationProducts J
    let := h.trivialFibrationProducts J
    exact FibrantSlice.lifted_isStableUnderProductsOfShape (P := F ⊓ W) (J := J)
  · intro _ X
    exact FibrantSlice.toTerminal F terminalIsTerminal X
  · intro _ X
    let small : HasProducts.{0} C := has_smallest_products_of_hasProducts
    let : HasTerminal C := small PEmpty
    let : HasBinaryProducts C := small WalkingPair
    exact FibrantSlice.pathObjects W F h.terminalFibration h.pathObjects B X

end LeanFormalizations.RVBrownPath
