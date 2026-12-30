module

public import LeanFormalizations.InfinityCosmos.CosmologicalRepresentability

import RiehlVerity.CategoryTheory.TwoOfSixBrown
import RiehlVerity.InfinityCosmos.BrownFactorization

/-!
# Two out of six for equivalences in an ∞-cosmos

Riehl–Verity, *Elements of ∞-Category Theory*, [Corollary C.1.9][rv], p. 444.
The existing Brown factorization and the conical pullbacks of trivial fibrations
give the hypotheses for the arbitrary-class two-out-of-six theorem.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=458
-/

public section

open CategoryTheory CategoryTheory.Limits Enriched

universe v u

namespace LeanFormalizations.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- If both neighboring composites are equivalences, each of the three maps and
their composite are equivalences in the given ∞-cosmos. -/
theorem representableEquivalence_twoOfSix (K : InfinityCosmos C) {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
    (hfg : IsRepresentableEquivalence (f ≫ g))
    (hgh : IsRepresentableEquivalence (g ≫ h)) :
    IsRepresentableEquivalence f ∧ IsRepresentableEquivalence g ∧
      IsRepresentableEquivalence h ∧ IsRepresentableEquivalence (f ≫ g ≫ h) := by
  let : (K.isofibrations ⊓ representableEquivalences C).IsStableUnderBaseChange :=
    ⟨fun square hp ↦ K.trivialFibration_of_isPullback square.flip hp.1 hp.2⟩
  have hasPullbacks :
      TwoOfSixBrown.HasTrivialPullbacks (representableEquivalences C) K.isofibrations := by
    intro X Y S p k hp
    let : HasConicalPullback SSet.{v} p k := K.pullback p k hp.1
    infer_instance
  have factorEquivalence :
      TwoOfSixBrown.HasSectionTrivialFactorizations (representableEquivalences C) K.isofibrations := by
    intro X Y a ha
    exact ⟨brownObject K a, brownSection K a, brownRetraction K a, brownProjection K a,
      brownSection_retraction K a, trivialFibration_brownRetraction K a,
      (representableEquivalence_iff_trivialFibration_brownProjection K a).mp ha,
      brownSection_projection K a⟩
  exact TwoOfSixBrown.twoOfSix (representableEquivalences C) K.isofibrations
    hasPullbacks factorEquivalence f g h hfg hgh

end LeanFormalizations.InfinityCosmos
