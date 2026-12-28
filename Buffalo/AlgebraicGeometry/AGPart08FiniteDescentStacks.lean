/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08DescentPropsStacks
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcIntegral
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 08: affine, integral and finite morphisms descend

Let `g : S' ⟶ S` be a faithfully flat and quasi-compact morphism of schemes and `f : X ⟶ S` any
morphism, with base change `f'`. Then `f` is affine (resp. quasi-affine, integral, finite,
quasi-finite) if and only if `f'` is. A finite morphism is an integral morphism which is locally of
finite type.

## Main results

* `Buffalo.AG.Part08.prop_14623_scheme`: the entry of the index.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (4:03:43)
* [Stacks, Tags 02L5, 02L7, 02L9, 02LA, 02VI](https://stacks.math.columbia.edu/)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part08

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

/-- vuys5SNs2eQ-14623 (4:03:43) [prop] For `g` faithfully flat and quasi-compact, `f` is affine
(resp. quasi-affine, integral, finite, quasi-finite) if and only if `f'` is. Quasi-finite means of
finite type with finite fibres. Stacks 02L5, 02L7, 02L9, 02LA, 02VI. -/
@[buffalo "vuys5SNs2eQ-14623"]
theorem prop_14623_scheme [Surjective g] [Flat g] [QuasiCompact g] :
    (IsAffineHom (pullback.snd f g) ↔ IsAffineHom f) ∧
      (IsQuasiAffineHom (pullback.snd f g) ↔ IsQuasiAffineHom f) ∧
      (IsIntegralHom (pullback.snd f g) ↔ IsIntegralHom f) ∧
      (IsFinite (pullback.snd f g) ↔ IsFinite f) ∧
      ((LocallyOfFiniteType (pullback.snd f g) ∧ QuasiCompact (pullback.snd f g) ∧
          LocallyQuasiFinite (pullback.snd f g)) ↔
        (LocallyOfFiniteType f ∧ QuasiCompact f ∧ LocallyQuasiFinite f)) := by
  have := Stacks.Descent.isIntegralHom_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have h₁ : IsAffineHom (pullback.snd f g) ↔ IsAffineHom f :=
    MorphismProperty.pullback_snd_iff (P := @IsAffineHom) (fpqc_hyp g)
  have h₂ : IsIntegralHom (pullback.snd f g) ↔ IsIntegralHom f :=
    MorphismProperty.pullback_snd_iff (P := @IsIntegralHom) (fpqc_hyp g)
  have h₃ : LocallyOfFiniteType (pullback.snd f g) ↔ LocallyOfFiniteType f :=
    MorphismProperty.pullback_snd_iff (P := @LocallyOfFiniteType) (fpqc_hyp g)
  exact ⟨h₁, (prop_14623_quasi g f).1, h₂,
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).trans
      ((and_congr h₂ h₃).trans (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).symm),
    (prop_14623_quasi g f).2⟩

end Buffalo.AG.Part08
