/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08FaithfullyFlatStacks
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DescentData
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: morphisms of descent of rank 0 and 1

Let `g : S' ⟶ S` be a morphism of schemes. The inverse image of a quasi-coherent module on `S` is a
quasi-coherent module on `S'` with a descent datum relative to `g`.

## Main definitions

* `Buffalo.AG.Part08.IsDescentRankZero`: this functor is faithful.
* `Buffalo.AG.Part08.IsDescentRankOne`: this functor is fully faithful.

## Main results

* `Buffalo.AG.Part08.prop_7642_scheme`: a flat surjective morphism is of descent of rank `0`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (2:07:22)
* Stacks Project, tag 023D
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part08

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- The morphism `g` is of descent of rank `0` (for the quasi-coherent modules) if the functor from
quasi-coherent modules on `S` to quasi-coherent modules on `S'` with descent data is faithful. -/
def IsDescentRankZero : Prop := (canonicalDescentFunctor fun _ : Unit => g).Faithful

/-- The morphism `g` is of descent of rank `1` (for the quasi-coherent modules) if the functor from
quasi-coherent modules on `S` to quasi-coherent modules on `S'` with descent data is fully
faithful. -/
def IsDescentRankOne : Prop :=
  (canonicalDescentFunctor fun _ : Unit => g).Full ∧
    (canonicalDescentFunctor fun _ : Unit => g).Faithful

/-- vuys5SNs2eQ-7642 (2:07:22) [prop] A faithfully flat morphism of schemes is of descent of rank
`0` for the quasi-coherent modules. It need not be quasi-compact. The definitions of the ranks `0`
and `1` are `IsDescentRankZero` and `IsDescentRankOne`. -/
@[buffalo "vuys5SNs2eQ-7642"]
theorem prop_7642_scheme [Flat g] [Surjective g] : IsDescentRankZero g :=
  ⟨fun {M N φ ψ} h => by
    have hM : M.obj.IsQuasicoherent := M.property
    have hN : N.obj.IsQuasicoherent := N.property
    refine ObjectProperty.hom_ext _ (((prop_6217_scheme g).2 M.obj N.obj).1 ?_)
    exact congrArg (fun χ : (canonicalDescentFunctor fun _ : Unit => g).obj M ⟶
      (canonicalDescentFunctor fun _ : Unit => g).obj N => χ.hom.hom ()) h⟩

end Buffalo.AG.Part08
