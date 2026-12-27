import LeanFormalizations

open CategoryTheory MorphismProperty
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial

namespace LeanFormalizations.Regression.TriangleHornGeneration

/-- A genuine higher-dimensional horn is an arrow retract of the actual
subcomplex union obtained by taking its product with the triangle horn. -/
noncomputable example :
    RetractArrow (horn.{0} 3 2).ι (triangleHorn.unionProd (horn 3 2)).ι :=
  innerHornRetractTriangleHornProduct 2 (by decide) (by decide)

/-- Lifts against the triangle-horn boundary products detect all inner
fibrations on arbitrary simplicial sets. -/
example {X Y : SSet.{0}} (p : X ⟶ Y) (hp : triangleHornBoundaryProducts.rlp p) :
    InnerFibration p := by
  rw [rlp_triangleHornBoundaryProducts_eq, rlp_triangleHornMonoProducts_eq] at hp
  exact (innerFibration_iff p).2 hp

end LeanFormalizations.Regression.TriangleHornGeneration
