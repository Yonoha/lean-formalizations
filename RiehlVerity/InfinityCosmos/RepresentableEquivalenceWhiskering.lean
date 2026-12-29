/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables
public import LeanFormalizations.Quasicategories.CategoricalInverses
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Equivalence invariance of both variables of an actual simplicial representable

Riehl–Verity, Elements, Corollary 1.4.8 (PDF p. 50, printed p. 36).
The covariant action is already a categorical equivalence by the given
representable equivalence. The contravariant computation is the dual of
the existing covariant calculation in RepresentableEquivalenceOfInverse:
curry the *braided* enriched composition and identify its actual vertices.
-/

public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory SSet
open BraidedCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {A B : C}

private theorem precomposition_vertex (T : C) (f : A ⟶ B) :
    (curry ((β_ (sHom B T) (sHom A B)).hom ≫ sHomComp A B T)).app
      (Opposite.op ⦋0⦌) (homEquiv' A B f) =
        functionSpaceVertexEquiv (sHom B T) (sHom A T)
          (eHomWhiskerRight SSet.{v} f T) := by
  have h : eHomEquiv SSet.{v} f ≫
      curry ((β_ (sHom B T) (sHom A B)).hom ≫ sHomComp A B T) =
        curry' (eHomWhiskerRight SSet.{v} f T) := by
    rw [← curry_natural_left, curry', eHomWhiskerRight]
    congr 1
  simp only [functionSpaceVertexEquiv, homEquiv', Equiv.trans_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rewrite [← h, SSet.yonedaEquiv_comp]
  rfl

/-- An invertible 2-cell induces an isomorphism of the actual precomposition vertices. -/
theorem precomposition_isoClass_eq (T : C) {f g : A ⟶ B}
    (e : ofHom f ≅ ofHom g) :
    functionSpaceIsoClass (eHomWhiskerRight SSet.{v} f T) =
      functionSpaceIsoClass (eHomWhiskerRight SSet.{v} g T) := by
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv
      (sHom B T) (sHom A T) (eHomWhiskerRight SSet.{v} f T)) ≅
    HomotopyCategory.mk (functionSpaceVertexEquiv
      (sHom B T) (sHom A T) (eHomWhiskerRight SSet.{v} g T)))
  rw [← precomposition_vertex T f, ← precomposition_vertex T g]
  exact ⟨((homFunctor A B) ⋙ mapHomotopyCategory
    (curry ((β_ (sHom B T) (sHom A B)).hom ≫ sHomComp A B T))).mapIso e⟩

/-- The original contravariant representable sends a representable equivalence
to a categorical equivalence, not merely to an equivalence of homotopy categories. -/
theorem categoricalEquivalences_precomposition (K : InfinityCosmos C)
    {f : A ⟶ B} (hf : IsRepresentableEquivalence f) (T : C) :
    categoricalEquivalences (eHomWhiskerRight SSet.{v} f T) := by
  let : Quasicategory (sHom B T) := K.functorSpaceQuasicategory B T
  let : Quasicategory (sHom A T) := K.functorSpaceQuasicategory A T
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_representableEquivalence K hf
  let g' : B ⟶ A := g
  apply (categoricalEquivalences_iff_exists_inverse
    (eHomWhiskerRight SSet.{v} f T)).mpr
  refine ⟨eHomWhiskerRight SSet.{v} g' T, ?_, ?_⟩
  · calc
      functionSpaceIsoClass (eHomWhiskerRight SSet.{v} f T ≫
        eHomWhiskerRight SSet.{v} g' T) =
          functionSpaceIsoClass (eHomWhiskerRight SSet.{v} (g' ≫ f) T) := by
            rw [eHomWhiskerRight_comp]
      _ = functionSpaceIsoClass (eHomWhiskerRight SSet.{v} (𝟙 B) T) :=
        precomposition_isoClass_eq T ε
      _ = functionSpaceIsoClass (𝟙 (sHom B T)) := by rw [eHomWhiskerRight_id]
  · calc
      functionSpaceIsoClass (eHomWhiskerRight SSet.{v} g' T ≫
        eHomWhiskerRight SSet.{v} f T) =
          functionSpaceIsoClass (eHomWhiskerRight SSet.{v} (f ≫ g') T) := by
            rw [eHomWhiskerRight_comp]
      _ = functionSpaceIsoClass (eHomWhiskerRight SSet.{v} (𝟙 A) T) :=
        precomposition_isoClass_eq T η.symm
      _ = functionSpaceIsoClass (𝟙 (sHom A T)) := by rw [eHomWhiskerRight_id]

/-- RV 1.4.8: the given maps in both variables induce a categorical equivalence
between the actual functor spaces by precomposition followed by postcomposition. -/
theorem categoricalEquivalences_functorSpaceMap (K : InfinityCosmos C)
    {A' A B B' : C} {a : A' ⟶ A} {b : B ⟶ B'}
    (ha : IsRepresentableEquivalence a) (hb : IsRepresentableEquivalence b) :
    categoricalEquivalences (eHomWhiskerRight SSet.{v} a B ≫
      (eCoyoneda SSet.{v} A').map b) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_precomposition K ha B) (hb A')

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
