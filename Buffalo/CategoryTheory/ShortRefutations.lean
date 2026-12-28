/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ExactnessSequents
public import Buffalo.CategoryTheory.ProblemThree
public import OpenProblems.Buffalo
public import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Grothendieck.Attr

/-!
# Three short refutations of Buffalo questions

`OpenProblems/Buffalo.lean` states the open problems of the Buffalo lectures as `Prop`s, with the
answers of the edition's note (`docs/buffalo-open/article.tex`) in their docstrings. This file
proves the negation of three of them, where the refutation is short: the triage is in
Commutator-IO/grothendieck-project#276.

## Main results

* `OpenProblems.Buffalo.not_exactnessPropertiesAreFactorisationConditions` (p:exactness, first
  question): « some object is not terminal » is invariant under equivalence and is not a
  factorisation property (`Buffalo.Exactness.not_forall_isFactorisationProperty`).
* `OpenProblems.Buffalo.not_algebraicTheoriesAreRepresentable` (p:representable): `Set` is an
  object of `Cat_D` for `D` all small limits, so the question fails if `Set` is not algebraic
  (`OpenProblems.Buffalo.SetIsNotAlgebraic`, proved in
  `Buffalo/CategoryTheory/SetNotAlgebraic.lean`).
* `OpenProblems.Buffalo.not_accessibleSelfDualIsPoint` (p:dual): the discrete category on two
  objects is its own opposite up to `IsDiscrete`, is accessible, and is not the point.

## References

* the Buffalo lectures (1973), videos `PqCQM3Pcl6Q` (8:34:57, 8:38:47) and `4gynb9uTEE4`
  (4:48:17)
* the edition's note on the open problems, `docs/buffalo-open/article.tex`
-/

@[expose] public section

universe u v

open CategoryTheory Limits Cardinal Buffalo.RelativeLimits

namespace OpenProblems.Buffalo

/-- **p:exactness, first question, is false.** Every factorisation condition holds in the
trivial category, so « some object is not terminal », which is invariant under equivalence, is
not a factorisation property. -/
@[buffalo "PqCQM3Pcl6Q-31127"]
theorem not_exactnessPropertiesAreFactorisationConditions :
    ¬ ExactnessPropertiesAreFactorisationConditions.{u, v} :=
  fun h => Buffalo.Exactness.not_forall_isFactorisationProperty h

/-- **p:representable is false, given that `Set` is not algebraic.** For `D` all small limits,
`Set` has all `D`-limits, so it is an object of `Cat_D` (2-representing `C ↦ Hom_D(Set, C)`), and
the question would make it algebraic. -/
@[buffalo "PqCQM3Pcl6Q-30897"]
theorem not_algebraicTheoriesAreRepresentable (h : SetIsNotAlgebraic.{v}) :
    ¬ AlgebraicTheoriesAreRepresentable.{v} :=
  fun h' => h (h' ShapeClass.limits.{v} (Type v))

section Discrete

attribute [local instance] fact_isRegular_aleph0 IsFiltered.nonempty

variable (C : Type u) [Category.{u} C] [IsDiscrete C]

/-- In a discrete category, a filtered diagram is constant, so it has a colimit: its value at any
index. -/
theorem IsDiscrete.hasColimitsOfShape (J : Type u) [SmallCategory J] [IsFiltered J] :
    HasColimitsOfShape J C := by
  refine ⟨fun F => ⟨⟨{ pt := F.obj (Classical.arbitrary J), ι := ?_ }, ?_⟩⟩⟩
  · exact
      { app k := eqToHom (IsDiscrete.eq_of_hom
            (F.map (IsFiltered.leftToMax k (Classical.arbitrary J)) ≫
              inv (F.map (IsFiltered.rightToMax k (Classical.arbitrary J)))))
        naturality _ _ _ := Subsingleton.elim _ _ }
  · exact
      { desc s := s.ι.app (Classical.arbitrary J)
        fac _ _ := Subsingleton.elim _ _
        uniq _ _ _ := Subsingleton.elim _ _ }

/-- A discrete category with objects in `Type u` is finitely accessible: its filtered colimits
exist, every object is presentable (`CategoryTheory.IsDiscrete.isCardinalPresentable`), and every
object is the colimit of the one-object diagram on itself. -/
instance IsDiscrete.isCardinalAccessibleCategory :
    IsCardinalAccessibleCategory.{u} C ℵ₀ where
  hasColimitsOfShape' J _ _ :=
    have := isFiltered_of_isCardinalFiltered J ℵ₀
    IsDiscrete.hasColimitsOfShape C J
  exists_generator := by
    refine ⟨.ofObj (fun X : C => X), inferInstance,
      fun _ _ => CategoryTheory.IsDiscrete.isCardinalPresentable _ _, fun Y => ?_⟩
    exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, ⟨
      { diag := (Functor.const _).obj Y
        ι := 𝟙 _
        isColimit.desc s := s.ι.app PUnit.unit
        prop_diag_obj _ := ⟨Y⟩ }⟩⟩

instance IsDiscrete.isAccessibleCategory : IsAccessibleCategory.{u} C :=
  ⟨ℵ₀, fact_isRegular_aleph0, inferInstance⟩

end Discrete

/-- The discrete category on two objects is not equivalent to the point. -/
theorem not_nonempty_discrete_bool_equiv_point :
    ¬ Nonempty (Discrete (ULift.{u} Bool) ≌ Discrete PUnit.{u + 1}) := by
  rintro ⟨e⟩
  have := Discrete.eq_of_hom (e.functor.preimage
    (Discrete.eqToHom (Subsingleton.elim _ _) :
      e.functor.obj ⟨⟨true⟩⟩ ⟶ e.functor.obj ⟨⟨false⟩⟩))
  simp at this

/-- **p:dual is false.** The discrete category on two objects and its opposite are accessible
(both are discrete), and it is not equivalent to the point. -/
@[buffalo "4gynb9uTEE4-17297"]
theorem not_accessibleSelfDualIsPoint : ¬ AccessibleSelfDualIsPoint.{u, u} := fun h =>
  not_nonempty_discrete_bool_equiv_point
    (h (Discrete (ULift.{u} Bool)) inferInstance inferInstance)

end OpenProblems.Buffalo
