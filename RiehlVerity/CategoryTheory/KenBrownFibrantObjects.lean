module

public import RiehlVerity.CategoryTheory.GenericBrownPathFactorization

/-!
# Ken Brown's lemma for a category of fibrant objects

Riehl–Verity, Elements of ∞-Category Theory, Lemma C.1.10,
author pre-publication PDF p. 459 (printed p. 445).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u v u' v'

namespace LeanFormalizations.RVBrownPath

/-- A functor sending trivial fibrations to weak equivalences sends all
weak equivalences to weak equivalences. Apply C.1.6 to the original map. -/
theorem map_weakEquivalence_of_map_trivialFibration
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
    {D : Type u'} [Category.{v'} D]
    (W F : MorphismProperty C) [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    [F.IsMultiplicative] [F.IsStableUnderBaseChange] [F.HasPullbacks]
    [(F ⊓ W).IsStableUnderBaseChange]
    (terminalFibration : ∀ X : C, F (terminal.from X))
    (pathObjects : ∀ B : C, ∃ (P : C) (d : B ⟶ P) (e : P ⟶ B ⨯ B),
      d ≫ e = prod.lift (𝟙 B) (𝟙 B) ∧ W d ∧ F e)
    (G : C ⥤ D) (T : MorphismProperty D)
    [T.ContainsIdentities] [T.HasTwoOutOfThreeProperty]
    (mapTrivialFibration : ∀ ⦃X Y : C⦄ (i : X ⟶ Y), (F ⊓ W) i → T (G.map i))
    {A B : C} (f : A ⟶ B) (hf : W f) : T (G.map f) := by
  obtain ⟨_, _, _, _, _, _, ⟨h⟩⟩ := exists_pathFactorization W F terminalFibration pathObjects f
  have mapQ : T (G.map h.q) := mapTrivialFibration h.q h.trivialRetraction
  have mapSQ : T (G.map h.s ≫ G.map h.q) := by
    rw [← G.map_comp, h.sectionRetraction, G.map_id]
    exact T.id_mem _
  have mapS : T (G.map h.s) := T.of_postcomp _ _ mapQ mapSQ
  have mapP : T (G.map h.p) := mapTrivialFibration h.p (h.weakIffTrivialProjection.mp hf)
  rw [← h.factorization, G.map_comp]
  exact T.comp_mem _ _ mapS mapP

end LeanFormalizations.RVBrownPath
