/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.LimitProperties
public import StacksFrontier.AlgebraicGeometry.Limits.EmptyFibreAtStage
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
import Grothendieck.Attr

/-!
# Geometric fibres of algebras of finite presentation and filtering limits of rings

Let `K` be the colimit of a filtering system of rings `K_j` and `A₀` an algebra of finite
presentation over one of them. The fibres of `Spec (K ⊗ A₀) ⟶ Spec K` are geometrically connected
(resp. geometrically irreducible) if and only if those of `Spec (K_j ⊗ A₀) ⟶ Spec K_j` are, for
all `j` after some index. The proof uses the constructibility of the set of the points of the base
whose fibre has the property (Stacks project, tags 055B and 055I). The case of the geometrically
normal fibres is not treated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

universe u

namespace Buffalo.Topos.Part03

variable {J : Type u} [SmallCategory J] {D : J ⥤ CommRingCat.{u}} {c : Cocone D}
  (j₀ : J) (A₀ : Type u) [CommRing A₀] [Algebra (D.obj j₀) A₀]
  (hc : IsColimit c) [Algebra.FinitePresentation (D.obj j₀) A₀] [IsFiltered J]

include hc in
/-- A property of the fibres of a morphism, invariant under the extension of the field, whose locus
is constructible for the morphisms of finite presentation. -/
lemma iffLargeStages_of_fibres (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hP : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), P f ↔ ∀ y, P (f.fiberToSpecResidueField y))
    (hbc : ∀ {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (i : X' ⟶ X) (g : Y' ⟶ Y),
      IsPullback i f' f g → {y' : Y' | P (f'.fiberToSpecResidueField y')} =
        g ⁻¹' {y : Y | P (f.fiberToSpecResidueField y)})
    (hloc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), AlgebraicGeometry.FinitePresentation f →
      IsLocallyConstructible {y : Y | P (f.fiberToSpecResidueField y)}) :
    IffLargeStages c j₀ A₀ P := by
  refine iffLargeStages_of_exists j₀ A₀ P fun h => ?_
  let f : Spec (.of A₀) ⟶ Spec (D.obj j₀) := Spec.map (CommRingCat.ofHom (algebraMap _ A₀))
  have hf : LocallyOfFinitePresentation f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 ‹_›
  have : InitiallySmall.{u} Jᵒᵖ := initiallySmall_of_essentiallySmall Jᵒᵖ
  have hE := (hloc f ⟨hf, inferInstance, inferInstance⟩).isConstructible.compl
  obtain ⟨T, _, _, t, ht⟩ := exists_affine_scheme_with_range hE
  have h1 : IsEmpty (pullback ((Scheme.Spec.mapCone c.op).π.app (op j₀)) t : Scheme.{u}) := by
    rw [Scheme.isEmpty_pullback_iff, ht, Set.disjoint_compl_right_iff_subset]
    rintro _ ⟨y, rfl⟩
    have h2 := hbc _ _ _ _ (isPullback_baseChangeHom (c.ι.app j₀) A₀)
    exact (Set.ext_iff.1 h2 y).1 ((hP _).1 h y)
  obtain ⟨j, g, hg⟩ := exists_isEmpty_pullback_map_of_isEmpty_pullback_π_app (D.op ⋙ Scheme.Spec)
    (Scheme.Spec.mapCone c.op) (isLimitOfPreserves Scheme.Spec hc.op) (op j₀) t h1
  rw [Scheme.isEmpty_pullback_iff, ht, Set.disjoint_compl_right_iff_subset] at hg
  refine ⟨j.unop, g.unop, (hP _).2 fun y => ?_⟩
  have h2 := hbc _ _ _ _ (isPullback_baseChangeHom (D.map g.unop) A₀)
  exact (Set.ext_iff.1 h2 y).2 (hg ⟨y, rfl⟩)

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], geometrically irreducible fibres. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_geometricallyIrreducible :
    IffLargeStages c j₀ A₀ @GeometricallyIrreducible :=
  iffLargeStages_of_fibres j₀ A₀ hc _ GeometricallyIrreducible.iff_geometricallyIrreducible_fiber
    geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback
    fun f hf => isLocallyConstructible_geometricallyIrreducible_fiber f hf

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], geometrically connected fibres. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_geometricallyConnected :
    IffLargeStages c j₀ A₀ @GeometricallyConnected := by
  refine iffLargeStages_of_fibres j₀ A₀ hc _
    GeometricallyConnected.iff_geometricallyConnected_fiber (fun f f' i g h => ?_) fun f hf => ?_
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      geometricallyConnected_iff_numGeometricConnectedComponents_eq_one]
    rw [congrFun (numGeometricConnectedComponents_eq_of_isPullback f f' i g h) y]
    exact Iff.rfl
  · simp_rw [geometricallyConnected_iff_numGeometricConnectedComponents_eq_one]
    exact isLocallyConstructible_numGeometricConnectedComponents f hf 1

end Buffalo.Topos.Part03
