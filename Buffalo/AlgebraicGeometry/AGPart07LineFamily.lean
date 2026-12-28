/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07LineDegree
public import Buffalo.AlgebraicGeometry.AGPart07TwoChartGluing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveCategoryClosure
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleBaseChange.Basic

/-!
# Buffalo, algebraic geometry, part 07: projective space glued to a line, in families

Let `σ` be a closed immersion of the projective line in a projective space over `S`, let `T` be a
scheme over `S` and `s` a function on `T`. The union of the constant families `ℙᴺ_T` and `ℙ¹_T`,
glued along `σ` over the zeros of `s`, is projective over `T` if `T` is affine. Over the open set
where `s` is invertible it is the disjoint union of the two families, whatever `σ` is.

## Main results

* `Buffalo.AG.Part07.lineFamily`: the family.
* `Buffalo.AG.Part07.isProjective_lineFamily`: it is projective over an affine base.
* `Buffalo.AG.Part07.isPullback_lineFamily`: its restriction to an open set where `s` is
  invertible.
* `Buffalo.AG.Part07.comp_lineIn`: over a point where `s` vanishes, the line is glued along `σ`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample

universe u

namespace Buffalo.AG.Part07

variable {S T : Scheme.{u}} {N : ℕ} (σ : projectiveSpaceOver 1 S ⟶ projectiveSpaceOver N S)
  (hσ : σ ≫ projSpaceToBase N S = projSpaceToBase 1 S) (g : T ⟶ S)

/-- The square which exhibits projective space over `T` as a base change. -/
theorem isPullback_projMap (n : ℕ) {S T : Scheme.{u}} (g : T ⟶ S) :
    IsPullback (projectiveSpaceOverMap n g) (projSpaceToBase n T) (projSpaceToBase n S) g :=
  isPullback_projectiveSpaceOverMap n g

@[reassoc]
theorem projMap_toBase (n : ℕ) {S T : Scheme.{u}} (g : T ⟶ S) :
    projectiveSpaceOverMap n g ≫ projSpaceToBase n S = projSpaceToBase n T ≫ g :=
  projectiveSpaceOverMap_fst n g

/-- The base change to `T` of the morphism `σ` over `S`. -/
def lineBaseChange : projectiveSpaceOver 1 T ⟶ projectiveSpaceOver N T :=
  (isPullback_projMap N g).lift (projectiveSpaceOverMap 1 g ≫ σ) (projSpaceToBase 1 T)
    (by rw [Category.assoc, hσ, projMap_toBase])

@[reassoc (attr := simp)]
theorem lineBaseChange_toBase :
    lineBaseChange σ hσ g ≫ projSpaceToBase N T = projSpaceToBase 1 T :=
  IsPullback.lift_snd _ _ _ _

@[reassoc]
theorem lineBaseChange_map :
    lineBaseChange σ hσ g ≫ projectiveSpaceOverMap N g = projectiveSpaceOverMap 1 g ≫ σ :=
  IsPullback.lift_fst _ _ _ _

theorem isPullback_lineBaseChange : IsPullback (projectiveSpaceOverMap 1 g)
    (lineBaseChange σ hσ g) σ (projectiveSpaceOverMap N g) := by
  refine IsPullback.of_bot (h₃₁ := g) (v₂₁ := projSpaceToBase N T) (v₂₂ := projSpaceToBase N S) ?_
    (lineBaseChange_map σ hσ g).symm (isPullback_projMap N g)
  rw [lineBaseChange_toBase, hσ]
  exact isPullback_projMap 1 g

instance [IsClosedImmersion σ] : IsClosedImmersion (lineBaseChange σ hσ g) :=
  MorphismProperty.of_isPullback (isPullback_lineBaseChange σ hσ g) ‹_›

/-- Base change in two steps. -/
theorem isPullback_lineBaseChange_comp {V : Scheme.{u}} (j : V ⟶ T) :
    IsPullback (projectiveSpaceOverMap 1 j) (lineBaseChange σ hσ (j ≫ g))
      (lineBaseChange σ hσ g) (projectiveSpaceOverMap N j) := by
  refine IsPullback.of_bot (h₃₁ := j) (v₂₁ := projSpaceToBase N V) (v₂₂ := projSpaceToBase N T) ?_
    ?_ (isPullback_projMap N j)
  · rw [lineBaseChange_toBase, lineBaseChange_toBase]
    exact isPullback_projMap 1 j
  · refine (isPullback_projMap N g).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, lineBaseChange_map, projectiveSpaceOverMap_comp,
        lineBaseChange_map, ← projectiveSpaceOverMap_comp, Category.assoc]
    · rw [Category.assoc, Category.assoc, lineBaseChange_toBase, projMap_toBase, projMap_toBase,
        lineBaseChange_toBase_assoc]

variable (s : Γ(T, ⊤))

/-- The union of the constant families `ℙᴺ_T` and `ℙ¹_T`, glued along `σ` over the zeros of the
function `s`. -/
abbrev lineFamily : Scheme.{u} := Attached (lineBaseChange σ hσ g) (projSpaceToBase N T) s

/-- The projection of the family to its base. -/
abbrev lineFamilyToBase : lineFamily σ hσ g s ⟶ T :=
  Attached.toBase (lineBaseChange σ hσ g) (projSpaceToBase N T) s ≫ projSpaceToBase N T

/-- The constant family of projective spaces in the family. -/
abbrev spaceIn : projectiveSpaceOver N T ⟶ lineFamily σ hσ g s :=
  Attached.inl (lineBaseChange σ hσ g) (projSpaceToBase N T) s

/-- The constant family of projective lines in the family. -/
abbrev lineIn : projectiveSpaceOver 1 T ⟶ lineFamily σ hσ g s :=
  Attached.inr (lineBaseChange σ hσ g) (projSpaceToBase N T) s

/-- Over an affine base the projection of projective space is projective. -/
theorem isProjective_projSpaceToBase (n : ℕ) [IsAffine T] : IsProjective (projSpaceToBase n T) :=
  (isProjective_iff_isQuasiProjective_and_isProper _).2 ⟨⟨⟨inferInstance, inferInstance⟩,
    Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n T, inferInstance,
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).2
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n T)⟩, inferInstance⟩

/-- Over an affine base the family is projective. -/
theorem isProjective_lineFamily [IsClosedImmersion σ] [IsAffine T] :
    IsProjective (lineFamilyToBase σ hσ g s) := by
  have h := isProjective_projSpaceToBase (T := T) N
  have h₁ : CompactSpace (projectiveSpaceOver N T) :=
    QuasiCompact.compactSpace_of_compactSpace (projSpaceToBase N T)
  have h₂ : QuasiSeparatedSpace (projectiveSpaceOver N T) :=
    quasiSeparatedSpace_of_quasiSeparated (projSpaceToBase N T)
  have hfin : IsProjective (Attached.toBase (lineBaseChange σ hσ g) (projSpaceToBase N T) s) :=
    (isProjective_iff_isQuasiProjective_and_isProper _).2
      ⟨isQuasiProjective_of_isQuasiAffineHom _ inferInstance, inferInstance⟩
  exact hfin.comp h

/-- Over an open set on which `s` is invertible, the family is the disjoint union of the two
constant families. -/
theorem isPullback_lineFamily [IsClosedImmersion σ] {V : Scheme.{u}} (j : V ⟶ T)
    [IsOpenImmersion j] (hs : IsUnit (j.appTop s)) :
    IsPullback (coprod.desc (projectiveSpaceOverMap N j ≫ spaceIn σ hσ g s)
        (projectiveSpaceOverMap 1 j ≫ lineIn σ hσ g s))
      (coprod.desc (projSpaceToBase N V) (projSpaceToBase 1 V)) (lineFamilyToBase σ hσ g s) j := by
  have h := isPullback_attached (lineBaseChange σ hσ g) (projSpaceToBase N T) s j
    (isPullback_projMap N j) (isPullback_lineBaseChange_comp σ hσ g j) hs
  rwa [lineBaseChange_toBase] at h

/-- At a section of the base where `s` vanishes, the line is glued to the projective space along
`σ`. -/
theorem comp_lineIn (z : S ⟶ T) (hz : z ≫ g = 𝟙 S) (h₀ : z.appTop s = 0) :
    projectiveSpaceOverMap 1 z ≫ lineIn σ hσ g s =
      σ ≫ projectiveSpaceOverMap N z ≫ spaceIn σ hσ g s := by
  have h₁ : projectiveSpaceOverMap 1 z ≫ lineBaseChange σ hσ g =
      σ ≫ projectiveSpaceOverMap N z := by
    refine (isPullback_projMap N g).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, lineBaseChange_map, projectiveSpaceOverMap_comp, hz,
        projectiveSpaceOverMap_id, Category.comp_id, ← Category.assoc,
        projectiveSpaceOverMap_comp, hz, projectiveSpaceOverMap_id, Category.id_comp]
    · rw [Category.assoc, Category.assoc, lineBaseChange_toBase, projMap_toBase, projMap_toBase,
        reassoc_of% hσ]
  rw [lineIn, Attached.comp_inr_eq, reassoc_of% h₁]
  rw [lineBaseChange_toBase, projMap_toBase, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h₀,
    map_zero]

/-- The constant family of projective spaces is closed in the family. -/
instance [IsClosedImmersion σ] : IsClosedImmersion (spaceIn σ hσ g s) := by
  have : IsClosedImmersion (spaceIn σ hσ g s ≫
      Attached.toBase (lineBaseChange σ hσ g) (projSpaceToBase N T) s) := by
    rw [Attached.inl_toBase]
    infer_instance
  exact IsClosedImmersion.of_comp _
    (Attached.toBase (lineBaseChange σ hσ g) (projSpaceToBase N T) s)

end Buffalo.AG.Part07

end
