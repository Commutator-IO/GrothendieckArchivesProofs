/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BasicOfConditionG
public import Buffalo.CategoryTheory.OppositeAlgebraic
import Grothendieck.Attr

/-!
# The basic families for all small limits

`D` is the class of all small limits. The free constructions exist among the categories whose
opposite is locally presentable, without any hypothesis. Hence a small family of objects of `R` is
basic if and only if it satisfies condition (G) and `Rᵒᵖ` is locally presentable.

## Main results

* `goodClass_limits`: the class of the categories with a locally presentable opposite;
* `isDBasic_limits_iff`: the characterization of the basic families.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, Theorem 4.2
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe v

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-- For small limits, the categories with a locally presentable opposite contain the envelopes of
the small sets and are stable under the steps and the 2-colimits of small well-ordered chains. -/
theorem goodClass_limits : GoodClass ShapeClass.limits.{v}
    (fun R _ => IsLocallyPresentable.{v} Rᵒᵖ) where
  rules := hasRules_limits
  chain K _ _ _ _ Ψ _ hΨ hΨ' := by
    have (k l : K) (f : k ⟶ l) : (Ψ.map f).toFunctor.op.IsLeftAdjoint :=
      ((isDFunctor_op_iff _).1 (hΨ' f)).isLeftAdjoint
    exact ⟨_, _, _, opposite_isBicolimitD Ψ,
      isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl⟩
  of_equiv {R R'} _ _ e h := isLocallyPresentable_op_of_equiv (M := Rᵒᵖ)
    (e.symm.trans (opOpEquivalence R).symm)

/-- For small limits, a category is algebraic if and only if its opposite is locally
presentable. -/
theorem isDAlgebraic_limits_iff_isLocallyPresentable (R : Type (v + 1)) [Category.{v} R] :
    IsDAlgebraic ShapeClass.limits.{v} R ↔ IsLocallyPresentable.{v} Rᵒᵖ :=
  ⟨fun h => h.isLocallyPresentable_op, fun _ =>
    (isDAlgebraic_limits_iff_envelope R).2 (exists_isRelativeEnvelope R)⟩

/-- 4gynb9uTEE4-7434 (2:03:54) [q, partial] For all small limits, without hypothesis (H): a small
family `i : I → R` is basic if and only if it satisfies condition (G) and `Rᵒᵖ` is locally
presentable. For this class the answer to problem three is negative, and this is the condition
which is missing. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem isDBasic_limits_iff {R : Type (v + 1)} [Category.{v} R] {I : Type v} (i : I → R) :
    IsDBasic ShapeClass.limits.{v} i ↔
      ConditionG ShapeClass.limits.{v} i ∧ IsLocallyPresentable.{v} Rᵒᵖ := by
  rw [goodClass_limits.isDBasic_iff, isDAlgebraic_limits_iff_isLocallyPresentable]

end

end Buffalo.RelativeLimits
