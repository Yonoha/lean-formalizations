module

public import RiehlVerity.CategoryTheory.FibrantSlice
public import RiehlVerity.CategoryTheory.KenBrownFibrantObjects

/-!
# Base change of weak equivalences between fibrations

Riehl–Verity, Elements of ∞-Category Theory, Lemma C.1.11,
author pre-publication PDF p. 459 (printed p. 445). Restricted pullback
preserves trivial fibrations. Ken Brown's lemma then gives preservation
of weak equivalences, with comparison maps determined by the supplied
pullback cones.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace LeanFormalizations.RVBrownPath

/-- The C.1.11 application of the fibrant slice and Ken Brown's lemma
to the actual restricted pullback functor. -/
theorem FibrantObjectAxioms.pullback_map_weakEquivalence
    {C : Type u} [Category.{v} C] {W F : MorphismProperty C}
    (h : FibrantObjectAxioms.{w, v, u} W F)
    {A B : C} (f : A ⟶ B) {X Y : F.Over ⊤ B} (g : X ⟶ Y) (hg : W g.left) :
    letI := h.fibrationPullbacks
    letI := h.fibrationBaseChange
    W ((MorphismProperty.Over.pullback F ⊤ f).map g).left := by
  let := h.fibrationPullbacks
  let := h.fibrationBaseChange
  let := h.trivialFibrationBaseChange
  let Wₛ := W.inverseImage (FibrantSlice.domain F B)
  let Fₛ := F.inverseImage (FibrantSlice.domain F B)
  let T := W.inverseImage (FibrantSlice.domain F A)
  let G := MorphismProperty.Over.pullback F ⊤ f
  let source := h.slice B
  let : HasProducts.{w} (F.Over ⊤ B) := source.hasProducts
  let small : HasProducts.{0} (F.Over ⊤ B) := has_smallest_products_of_hasProducts
  let : HasTerminal (F.Over ⊤ B) := small PEmpty
  let : HasBinaryProducts (F.Over ⊤ B) := small WalkingPair
  let : Wₛ.ContainsIdentities := source.weakIdentities
  let : Wₛ.HasTwoOutOfThreeProperty := source.weakTwoOutOfThree
  let : Fₛ.IsMultiplicative := source.fibrationMultiplicative
  let : Fₛ.IsStableUnderBaseChange := source.fibrationBaseChange
  let : Fₛ.HasPullbacks := source.fibrationPullbacks
  let : (Fₛ ⊓ Wₛ).IsStableUnderBaseChange := source.trivialFibrationBaseChange
  let : W.ContainsIdentities := h.weakIdentities
  let : W.HasTwoOutOfThreeProperty := h.weakTwoOutOfThree
  let : T.ContainsIdentities := inferInstanceAs
    ((W.inverseImage (FibrantSlice.domain F A)).ContainsIdentities)
  let : T.HasTwoOutOfThreeProperty := inferInstanceAs
    ((W.inverseImage (FibrantSlice.domain F A)).HasTwoOutOfThreeProperty)
  have mapTrivial : ∀ ⦃X Y : F.Over ⊤ B⦄ (e : X ⟶ Y), (Fₛ ⊓ Wₛ) e → T (G.map e) := by
    intro X Y e he
    have hmap : (F ⊓ W) (G.map e).left :=
      (F ⊓ W).pullbackLift_fst_snd f (MorphismProperty.Over.w e).symm he
    exact hmap.2
  exact map_weakEquivalence_of_map_trivialFibration Wₛ Fₛ
    source.terminalFibration source.pathObjects G T mapTrivial g hg

/-- C.1.11 for the indicated comparison between any two supplied pullback
squares. The comparison agrees with the restricted pullback functor
under the isomorphisms of pullback cones. -/
theorem FibrantObjectAxioms.pullback_weakEquivalence_of_isPullback
    {C : Type u} [Category.{v} C] {W F : MorphismProperty C}
    (h : FibrantObjectAxioms.{w, v, u} W F)
    {X Y A B P Q : C} {p : X ⟶ B} {q : Y ⟶ B} (f : A ⟶ B) (g : X ⟶ Y)
    (hp : F p) (hq : F q) (hg : W g) (comm : g ≫ q = p)
    {a : P ⟶ X} {b : P ⟶ A} {c : Q ⟶ Y} {d : Q ⟶ A}
    (left : IsPullback a b p f) (right : IsPullback c d q f)
    (u : P ⟶ Q) (uc : u ≫ c = a ≫ g) (ud : u ≫ d = b) : W u := by
  let := h.fibrationPullbacks
  let := h.fibrationBaseChange
  let := h.trivialFibrationBaseChange
  let := h.fibrationMultiplicative
  let := h.weakIdentities
  let := h.weakTwoOutOfThree
  let : HasPullback p f := F.hasPullback f hp
  let : HasPullback q f := F.hasPullback f hq
  let X' : F.Over ⊤ B := MorphismProperty.Over.mk ⊤ p hp
  let Y' : F.Over ⊤ B := MorphismProperty.Over.mk ⊤ q hq
  let g' : X' ⟶ Y' := MorphismProperty.Over.homMk g comm
  let G := MorphismProperty.Over.pullback F ⊤ f
  let m : pullback p f ⟶ pullback q f := (G.map g').left
  let i := left.isoPullback
  let j := right.isoPullback
  have hm : W m := h.pullback_map_weakEquivalence f g' hg
  have m_fst : m ≫ pullback.fst q f = pullback.fst p f ≫ g :=
    pullback.lift_fst (f := q) (g := f) _ _ _
  have m_snd : m ≫ pullback.snd q f = pullback.snd p f :=
    pullback.lift_snd (f := q) (g := f) _ _ _
  have compare : u ≫ j.hom = i.hom ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, right.isoPullback_hom_fst, Category.assoc, m_fst,
        ← Category.assoc, left.isoPullback_hom_fst]
      exact uc
    · rw [Category.assoc, right.isoPullback_hom_snd, Category.assoc, m_snd,
        left.isoPullback_hom_snd]
      exact ud
  have weakIso {U V : C} (e : U ≅ V) : W e.hom := by
    have ht : (F ⊓ W) (𝟙 U) := ⟨F.id_mem U, W.id_mem U⟩
    simpa only [Category.id_comp] using (RespectsIso.postcomp (F ⊓ W) e.hom _ ht).2
  have huj : W (u ≫ j.hom) := by
    rw [compare]
    exact W.comp_mem i.hom m (weakIso i) hm
  exact W.of_postcomp u j.hom (weakIso j) huj

end LeanFormalizations.RVBrownPath
