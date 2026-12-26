/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

import LeanFormalizations.InfinityCosmos.RepresentableEquivalenceWhiskering
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.InfinityCosmos.RVFunctorSpaceEquivalenceTests

open HomotopyTwoCategory

noncomputable section

private abbrev X : QCat.{0} := ⟨coherentIso, inferInstance⟩
private abbrev Y : QCat.{0} := ⟨⊤_ SSet,
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩
private abbrev f : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
private abbrev K : InfinityCosmos QCat.{0} := quasicategoryInfinityCosmos.{0}

private theorem projection_equivalence : IsRepresentableEquivalence f :=
  (QCat.categoricalEquivalences_iff_representable f).1
    (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)

/-- The probe uses a map identifying distinct vertices, not an isomorphism of simplicial sets. -/
theorem projection_not_iso : ¬ IsIso f := by
  intro hf
  let := hf
  let p := (ObjectProperty.ι Quasicategory).map f
  have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  exact (by decide : false ≠ true)
    (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) (hinj he))

/-- Vary the domain by that actual nonisomorphism while retaining the coherent target. -/
theorem moving_precomposition :
    categoricalEquivalences (eHomWhiskerRight SSet.{0} f X) :=
  categoricalEquivalences_precomposition K projection_equivalence X

/-- Vary both arguments through the original ordered composites. -/
theorem moving_both_variables :
    categoricalEquivalences (eHomWhiskerRight SSet.{0} f X ≫
      (eCoyoneda SSet.{0} X).map f) :=
  categoricalEquivalences_functorSpaceMap K projection_equivalence projection_equivalence

end

end LeanFormalizations.InfinityCosmos.RVFunctorSpaceEquivalenceTests
