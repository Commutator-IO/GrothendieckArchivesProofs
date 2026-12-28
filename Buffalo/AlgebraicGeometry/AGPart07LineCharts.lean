/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart

/-!
# Buffalo, algebraic geometry, part 07: the two charts of the projective line

The projective line over a ring is covered by two affine lines, and a point of one of them belongs
to the other one exactly when the coordinate does not vanish there.

## Main results

* `Buffalo.AG.Part07.lineChart`: the two charts.
* `Buffalo.AG.Part07.mem_range_lineChart`: they cover the projective line.
* `Buffalo.AG.Part07.lineChart_mem_range_iff`: their intersection.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HomogeneousLocalization Stacks.SectionsToProjectiveSpace Stacks.AlgebraicGeometry.ProjPolyChart

universe u

namespace Buffalo.AG.Part07

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] projectiveSpaceAtUniverse

/-- The index of the coordinate on a chart of the projective line. -/
def lineIndex (i : Fin 2) : PUnit.{u + 1} ≃ {j : Fin (1 + 1) // j ≠ i} where
  toFun _ := ⟨1 - i, by fin_cases i <;> decide⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl

/-- The coordinate ring of a chart: the coordinate is the quotient of the two variables. -/
theorem chartRingHom_isLocalizationElem (i : Fin 2) :
    projectiveSpaceOver.chartRingHom.{u} 1 i (lineIndex i)
      (Away.isLocalizationElem (X_mem_one (ULift.{u} ℤ) 1 i) (X_mem_one (ULift.{u} ℤ) 1 (1 - i))) =
      MvPolynomial.X PUnit.unit := by
  refine (RingEquiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (congrArg (chartEquiv (ULift.{u} ℤ) 1 i)
    (MvPolynomial.rename_X (lineIndex i) PUnit.unit).symm)
  refine Eq.trans ?_ (chartHom_X (ULift.{u} ℤ) 1 i _).symm
  ext
  simp [chartCoord, Away.val_mk, lineIndex]

/-- On the integral model, the inverse image of one chart in the other one. -/
theorem affineChartAtUniverse_preimage (i : Fin 2) :
    projectiveSpaceOver.affineChartAtUniverse.{u} 1 i (lineIndex i) ⁻¹ᵁ
      Proj.basicOpen (coordGrading.{u} 1) (MvPolynomial.X (1 - i)) =
      PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit) := by
  have h : projectiveSpaceOver.affineChartAtUniverse.{u} 1 i (lineIndex i) =
      Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom.{u} 1 i (lineIndex i))) ≫
        Proj.awayι (coordGrading.{u} 1) (MvPolynomial.X i)
          (X_mem_one (ULift.{u} ℤ) 1 i) one_pos := by
    rw [projectiveSpaceOver.affineChartAtUniverse, projectiveSpaceOver.chartIsoBasicOpen,
      Iso.trans_hom, Category.assoc]
    rfl
  rw [h, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ _ (X_mem_one (ULift.{u} ℤ) 1 (1 - i)) one_pos]
  refine (PrimeSpectrum.comap_basicOpen _ _).trans ?_
  exact congrArg PrimeSpectrum.basicOpen (chartRingHom_isLocalizationElem i)

/-- The function on a spectrum given by an element of the ring. -/
abbrev specFun {R : Type u} [CommRing R] (a : R) : Γ(Spec (.of R), ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv a

theorem specMap_appTop_specFun {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop (specFun a) = specFun (φ a) := by
  rw [specFun, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable (k : Type u) [CommRing k]

/-- The two charts of the projective line over a ring. -/
def lineChart (i : Fin 2) :
    Spec (.of (MvPolynomial PUnit.{u + 1} k)) ⟶ projectiveSpaceOver 1 (Spec (.of k)) :=
  (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv ≫
    projectiveSpaceOver.affineChart 1 i (lineIndex i) _

instance (i : Fin 2) : IsOpenImmersion (lineChart k i) :=
  inferInstanceAs (IsOpenImmersion (_ ≫ _))

theorem opensRange_lineChart (i : Fin 2) :
    (lineChart k i).opensRange = projectiveSpaceOver.standardChart 1 (Spec (.of k)) i := by
  refine (Scheme.Hom.opensRange_comp_of_isIso _ _).trans ?_
  exact projectiveSpaceOver.opensRange_affineChart 1 i (lineIndex i) _

/-- The two charts cover the projective line. -/
theorem iSup_opensRange_lineChart : ⨆ i, (lineChart k i).opensRange = ⊤ := by
  simp only [opensRange_lineChart]
  exact projectiveSpaceOver.iSup_standardChart 1 (Spec (.of k))

theorem mem_range_lineChart (y : projectiveSpaceOver 1 (Spec (.of k))) :
    y ∈ Set.range (lineChart k 0) ∨ y ∈ Set.range (lineChart k 1) := by
  have hy : y ∈ ⨆ i, (lineChart k i).opensRange := iSup_opensRange_lineChart k ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- The projection of a chart to the integral chart. -/
theorem specIso_inv_toSpecMvPoly :
    (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv ≫ AffineSpace.toSpecMvPoly _ _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map
        ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom))) := by
  apply (AffineSpace.toSpecMvPolyIntEquiv _).injective
  funext i
  rw [AffineSpace.toSpecMvPolyIntEquiv_comp]
  refine (AffineSpace.SpecIso_inv_appTop_coord _ i).trans ?_
  change _ = (Spec.map _).appTop ((Scheme.ΓSpecIso
    (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))).inv (MvPolynomial.X i))
  exact ((specMap_appTop_specFun _ _).trans (by rw [MvPolynomial.map_X])).symm

/-- A point of a chart belongs to the other chart if and only if the coordinate does not vanish at
this point. -/
theorem lineChart_mem_range_iff (i : Fin 2) (x : Spec (.of (MvPolynomial PUnit.{u + 1} k))) :
    lineChart k i x ∈ Set.range (lineChart k (1 - i)) ↔
      x ∈ PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit) := by
  have h₁ : lineChart k i x ∈ Set.range (lineChart k (1 - i)) ↔
      lineChart k i x ∈ (lineChart k (1 - i)).opensRange := Iff.rfl
  rw [h₁, opensRange_lineChart]
  have h₂ : lineChart k i ≫ projectiveSpaceOver.toIntegralAtUniverse 1 _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map
        ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom))) ≫
        projectiveSpaceOver.affineChartAtUniverse 1 i (lineIndex i) := by
    rw [lineChart, Category.assoc, projectiveSpaceOver.affineChart_toIntegralAtUniverse,
      reassoc_of% specIso_inv_toSpecMvPoly]
  change (lineChart k i ≫ projectiveSpaceOver.toIntegralAtUniverse 1 _) x ∈
    Proj.basicOpen (coordGrading.{u} 1) (MvPolynomial.X (1 - i)) ↔ _
  rw [h₂]
  change x ∈ Spec.map (CommRingCat.ofHom (MvPolynomial.map
    ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom))) ⁻¹ᵁ
      (projectiveSpaceOver.affineChartAtUniverse 1 i (lineIndex i) ⁻¹ᵁ
        Proj.basicOpen (coordGrading.{u} 1) (MvPolynomial.X (1 - i))) ↔ _
  rw [affineChartAtUniverse_preimage]
  change MvPolynomial.map _ (MvPolynomial.X PUnit.unit) ∉ x.asIdeal ↔ _
  rw [MvPolynomial.map_X]
  rfl

end Buffalo.AG.Part07

end
