/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 03: the sheaf associated to a module as an inverse image

The functor `M ↦ M~` is the inverse image functor along the morphism of ringed spaces
`(Spec A, 𝒪) ⟶ (pt, A)`.

## Implementation notes

The modules on the ringed space `(pt, A)` are identified with the `A`-modules. The direct image of
an `𝒪_X`-module `F` along `(X, 𝒪_X) ⟶ (pt, A)` is then the `A`-module `Γ(X, F)`, and the inverse
image is the left adjoint of this functor.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`, 1:11:48
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace Buffalo.AG.Part03

noncomputable section

/-- thSz9ZHDK9o-4308 (1:11:48) [prop] For `X = Spec A`, the functor `M ↦ M~` is the inverse image
functor along `(X, 𝒪_X) ⟶ (pt, A)`: it is left adjoint to the direct image `F ↦ Γ(X, F)`, so every
left adjoint `π^*` of this functor satisfies `π^* M ≃ M~`, naturally in `M`. (On the sections on
`X_f`, `M~(X_f) = M ⊗_A A_f`.) -/
@[buffalo "thSz9ZHDK9o-4308"]
def prop_4308_inverseImage (A : CommRingCat.{u}) (invImage : ModuleCat A ⥤ (Spec A).Modules)
    (adj : invImage ⊣ moduleSpecΓFunctor) : tilde.functor A ≅ invImage :=
  tilde.adjunction.leftAdjointUniq adj

/-- The isomorphism `M~ ≃ π^* M` is the one that corresponds to the unit `M → Γ(X, π^* M)`. -/
theorem prop_4308_inverseImage_unit (A : CommRingCat.{u})
    (invImage : ModuleCat A ⥤ (Spec A).Modules) (adj : invImage ⊣ moduleSpecΓFunctor)
    (M : ModuleCat A) :
    tilde.adjunction.unit.app M ≫
      moduleSpecΓFunctor.map ((prop_4308_inverseImage A invImage adj).hom.app M) =
        adj.unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

end

end Buffalo.AG.Part03
