/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.Saturation
public import Buffalo.CategoryTheory.SetNotAlgebraic
import Grothendieck.Attr

/-!
# The number of steps of the saturation

Let `i : I → R` be a small family of objects which satisfies condition (G): the transfinite
saturation of its image under the limits and colimits of `D` reaches every object of `R`. If `R` is
algebraic for all small limits, the saturation stops at a small stage. More precisely there is a
small ordinal `α` such that every object of `R` is the limit of one small diagram of objects of the
stage `α`, so that the stage `α + 1` is `R`.

The proof is short once the opposite of `R` is known to be locally presentable: `R` has a small
family of objects of which every object is one small limit (`IsDAlgebraic.hasSmallCogenerating`),
and by (G) the family is contained in one stage.

## Main results

* `ConditionG.exists_satur_of_small`: a small family of objects is contained in one stage;
* `IsDAlgebraic.exists_limitsOfShape_satur`, `IsDAlgebraic.exists_satur_add_one`: the statement
  above, for all small limits;
* `not_isDAlgebraic_of_satur`: if (G) holds and no small stage is `R`, then `R` is not algebraic;
* `exists_satur_add_one_of_isLocallyPresentable`: the dual bound, for all small colimits and a
  locally presentable category `R`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:06:04
* the companion article on problem three, `docs/problem-three/article.tex`, Proposition 7.7
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w t v u

open CategoryTheory Limits Opposite

namespace Buffalo.RelativeLimits

/-- Under condition (G), a small family of objects is contained in one small stage of the
saturation. -/
theorem ConditionG.exists_satur_of_small {D : ShapeClass.{w, t}} {R : Type u} [Category.{v} R]
    {I : Type w} {i : I → R} (h : ConditionG D i) {ι : Type w} (G : ι → R) :
    ∃ α : Ordinal.{w}, ∀ x, satur D i α (G x) := by
  choose f hf using fun x => conditionG_iff_satur.1 h (G x)
  exact ⟨⨆ x, f x, fun x => satur_mono D i (Ordinal.le_iSup f x) _ (hf x)⟩

section Limits

variable {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

/-- 4gynb9uTEE4-7564 (2:06:04) [prop] For all small limits, let `R` be algebraic and let the small
family `i : I → R` satisfy (G). There is a small ordinal `α` such that every object of `R` is the
limit of one small diagram of objects of the stage `α` of the saturation. -/
@[buffalo "4gynb9uTEE4-7564"]
theorem IsDAlgebraic.exists_limitsOfShape_satur (hR : IsDAlgebraic ShapeClass.limits.{v} R)
    (h : ConditionG ShapeClass.limits.{v} i) : ∃ α : Ordinal.{v}, ∀ X : R,
      ∃ (K : Type v) (_ : SmallCategory K),
        (satur ShapeClass.limits.{v} i α).limitsOfShape K X := by
  obtain ⟨ι, J, hJ⟩ := hR.hasSmallCogenerating
  obtain ⟨α, hα⟩ := h.exists_satur_of_small J
  refine ⟨α, fun X => ?_⟩
  obtain ⟨K, _, F, c, hF, ⟨hc⟩, ⟨e⟩⟩ := hJ X
  refine ⟨K, inferInstance, ObjectProperty.prop_of_iso _ e ⟨.mk ⟨F, c.π, hc⟩ fun k => ?_⟩⟩
  obtain ⟨x, ⟨e'⟩⟩ := hF k
  exact (satur ShapeClass.limits.{v} i α).prop_of_iso e'.symm (hα x)

/-- 4gynb9uTEE4-7564 (2:06:04) [prop] For all small limits, let `R` be algebraic and let the small
family `i : I → R` satisfy (G). The saturation stops at a small stage: there is a small ordinal `α`
such that the stage `α + 1` is `R`. -/
@[buffalo "4gynb9uTEE4-7564"]
theorem IsDAlgebraic.exists_satur_add_one (hR : IsDAlgebraic ShapeClass.limits.{v} R)
    (h : ConditionG ShapeClass.limits.{v} i) :
    ∃ α : Ordinal.{v}, satur ShapeClass.limits.{v} i (α + 1) = ⊤ := by
  obtain ⟨α, hα⟩ := hR.exists_limitsOfShape_satur h
  refine ⟨α, top_le_iff.1 fun X _ => ?_⟩
  obtain ⟨K, hK, hX⟩ := hα X
  exact satur_of_bound (.inl ⟨⟨K, hK⟩, hX⟩)

/-- For all small limits, if the saturation of a small family satisfying (G) is not `R` at any small
stage, then `R` is not algebraic, and the family is a counterexample to the converse of
« basic implies (G) ». -/
theorem not_isDAlgebraic_of_satur (h : ConditionG ShapeClass.limits.{v} i)
    (hs : ∀ α : Ordinal.{v}, satur ShapeClass.limits.{v} i α ≠ ⊤) :
    ¬ IsDAlgebraic ShapeClass.limits.{v} R ∧ ¬ IsDBasic ShapeClass.limits.{v} i := by
  have hR : ¬ IsDAlgebraic ShapeClass.limits.{v} R := fun hR =>
    have ⟨α, hα⟩ := hR.exists_satur_add_one h
    hs _ hα
  exact ⟨hR, fun hi => hR ⟨I, i, hi⟩⟩

end Limits

/-- For all small colimits, let `R` be locally presentable and let the small family `i : I → R`
satisfy (G). There is a small ordinal `α` such that the stage `α + 1` of the saturation is `R`.
(That an algebraic category is locally presentable is proved here only in the dual form, for small
limits.) -/
theorem exists_satur_add_one_of_isLocallyPresentable {R : Type u} [Category.{v} R]
    [IsLocallyPresentable.{v} R] {I : Type v} {i : I → R}
    (h : ConditionG ShapeClass.colimits.{v} i) :
    ∃ α : Ordinal.{v}, satur ShapeClass.colimits.{v} i (α + 1) = ⊤ := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} R
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator R κ
  obtain ⟨Q, _, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{v} P
  obtain ⟨α, hα⟩ := h.exists_satur_of_small
    fun x : Shrink.{v} (Subtype Q) => ((equivShrink _).symm x).val
  have hP' : P ≤ satur ShapeClass.colimits.{v} i α := by
    refine hQ.trans ((ObjectProperty.isoClosure_le_iff _ _).2 fun Y hY => ?_)
    have := hα (equivShrink _ ⟨Y, hY⟩)
    rwa [Equiv.symm_apply_apply] at this
  refine ⟨α, top_le_iff.1 fun X _ => ?_⟩
  obtain ⟨K, hK, _, hX⟩ := hP.exists_colimitsOfShape X
  exact satur_of_bound (.inr ⟨⟨K, hK⟩, ObjectProperty.colimitsOfShape_monotone _ hP' _ hX⟩)

end Buffalo.RelativeLimits
