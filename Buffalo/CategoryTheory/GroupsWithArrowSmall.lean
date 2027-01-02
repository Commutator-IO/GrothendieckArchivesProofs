/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.GroupsWithArrow
public import Buffalo.CategoryTheory.SmallClassRules
import Grothendieck.Attr

/-!
# Groups with an additional arrow, for a small class of limits and colimits

Let `D` be a small class of limits and colimits which contains the finite products. The groups with
an additional arrow `G^ab ⟶ G × G`, or `G³ ⟶ G⁴`, are represented in `Cat_D`. These are the
statements of `GroupsWithArrow` without hypothesis (H): the category which represents the groups is
essentially small, and an arrow can be adjoined to it (`exists_isArrowAdjunction`).

## Main results

* `exists_represents_groupWithArrow_of_isSmall`, `exists_represents_groupWithArrow'_of_isSmall`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:02:23
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe t

open CategoryTheory Limits Opposite Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Groups

open TheoryOfGroups

variable {D : ShapeClass.{0, t}} (a : ℕ → D.LimIndex)
  (ha : ∀ n, Nonempty (D.limShape (a n) ≌ Discrete (Fin n)))

include ha

/-- For a small class `D` which contains the finite products, the theory of groups is represented in
`Cat_D` by an essentially small category. -/
theorem exists_represents_groups_of_isSmall (hD : D.IsSmall) :
    ∃ (R : Type 1) (_ : Category.{0} R) (j : FreeGrpᵒᵖ ⥤ R),
      IsRelativeEnvelope (prods a) D j ∧ EssentiallySmall.{0} R := by
  have hR : HasDLimits (prods a) FreeGrpᵒᵖ :=
    ⟨fun n => hasLimitsOfShape_of_equivalence (ha n).some.symm, fun k => k.elim⟩
  obtain ⟨R, _, j, hj, h⟩ := exists_isRelativeEnvelope_of_small (R := FreeGrpᵒᵖ) a
    (PEmpty.elim : PEmpty.{1} → D.ColimIndex) (hasRules_of_small.{0, t, 1} hD)
    (equivSmallModel.{0} FreeGrpᵒᵖ).symm
  exact ⟨R, _, j, hj, (h.conditionG D).essentiallySmall hD⟩

/-- The groups with an additional arrow `Φ G ⟶ Ψ G`, for two constructions given by objects of the
category which represents the groups, are represented by the adjunction of an arrow. -/
theorem represents_of_isGivenBy_of_isSmall (hD : D.IsSmall) {R : Type 1} [Category.{0} R]
    [EssentiallySmall.{0} R] {j : FreeGrpᵒᵖ ⥤ R} (hj : IsRelativeEnvelope (prods a) D j)
    (x y : R) : ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C] (Φ Ψ : Models C ⥤ C),
        IsGivenBy a ha hj x Φ → IsGivenBy a ha hj y Ψ →
          ∃ K : DFunctor D R' C ⥤ WithArrow Φ Ψ, K.IsEquivalence ∧
            ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  have := hj.hasDLimits
  obtain ⟨R', _, F, γ, -, h⟩ := exists_isArrowAdjunction.{0, t, 1} hD
    (fun _ : PUnit => x) (fun _ => y)
  refine ⟨R', _, j ⋙ F, h.hasDLimits, fun C _ _ Φ Ψ ⟨α⟩ ⟨β⟩ => ?_⟩
  have h₁ := IsArrowAdjunction.isEquivalence (γ := γ PUnit.unit) h C
  have := toModels_isEquivalence a ha hj C
  have h₂ := WithArrow.map_isEquivalence (toModels a ha hj C) α β
  exact ⟨restrictArrow h.isDFunctor (γ PUnit.unit) C ⋙ WithArrow.map _ α β, inferInstance,
    fun r => ⟨Iso.refl _⟩⟩

/-- PqCQM3Pcl6Q-32543 (9:02:23) [ex] The groups `G` with an additional arrow `G^ab ⟶ G × G`. Let `D`
be a small class which contains the finite products and the coequalisers. There are a category `R'`
of `Cat_D` and a group `i` of `R'` such that, for every category `C` of `Cat_D`, the `D`-functors
`r : R' ⥤ C` are the groups `G` of `C` with an arrow `G^ab ⟶ G × G`, the group being `r(i)`. This is
`exists_represents_groupWithArrow` without hypothesis (H). -/
@[buffalo "PqCQM3Pcl6Q-32543"]
theorem exists_represents_groupWithArrow_of_isSmall (hD : D.IsSmall) {k : D.ColimIndex}
    (hk : D.colimShape k ≌ WalkingParallelPair) :
    ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C] [HasCoequalizers C],
        ∃ K : DFunctor D R' C ⥤ WithArrow (abelianized C) (power C (Fin 2)), K.IsEquivalence ∧
          ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  obtain ⟨R, _, j, hj, _⟩ := exists_represents_groups_of_isSmall a ha hD
  have : HasCoequalizers R :=
    have := hj.hasDLimits.hasColimitsOfShape k
    hasColimitsOfShape_of_equivalence hk
  obtain ⟨R', _, i, h, h'⟩ := represents_of_isGivenBy_of_isSmall a ha hD hj _ _
  exact ⟨R', _, i, h, fun C _ _ _ =>
    h' C _ _ (isGivenBy_abelianized a ha hj C hk) (isGivenBy_power a ha hj (Fin 2) C)⟩

/-- PqCQM3Pcl6Q-32543 (9:02:23) [ex] The groups `G` with an additional arrow `G³ ⟶ G⁴`, for a small
class `D` which contains the finite products, are represented in `Cat_D`. This is
`exists_represents_groupWithArrow'` without hypothesis (H). -/
@[buffalo "PqCQM3Pcl6Q-32543"]
theorem exists_represents_groupWithArrow'_of_isSmall (hD : D.IsSmall) :
    ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C],
        ∃ K : DFunctor D R' C ⥤ WithArrow (power C (Fin 3)) (power C (Fin 4)), K.IsEquivalence ∧
          ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  obtain ⟨R, _, j, hj, _⟩ := exists_represents_groups_of_isSmall a ha hD
  obtain ⟨R', _, i, h, h'⟩ := represents_of_isGivenBy_of_isSmall a ha hD hj _ _
  exact ⟨R', _, i, h, fun C _ _ =>
    h' C _ _ (isGivenBy_power a ha hj (Fin 3) C) (isGivenBy_power a ha hj (Fin 4) C)⟩

end Groups

end

end Buffalo.RelativeLimits
