/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.RingTheory.Depth.FlatLocalDimension
public import StacksFrontier.RingTheory.Flat.MiracleFlatness
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: flatness over a regular scheme

Let `f : X ⟶ Y` be a morphism of locally noetherian schemes with `Y` regular and `X`
Cohen–Macaulay. Then `f` is flat if and only if, for every `x` with image `y`,
`dim 𝒪_{X, x} = dim 𝒪_{Y, y} + dim 𝒪_{X_y, x}`, where `𝒪_{X_y, x} = 𝒪_{X, x} / m_y 𝒪_{X, x}`.

The dimensions in the criterion are those of the local rings. With the topological dimensions of
`X`, `Y` and `X_y` at the points `x` and `y` (the lower bound of the dimensions of the
neighbourhoods of the point) the equality fails for the affine line over a discrete valuation ring,
which is flat, at a point of the generic fibre which is closed in `X`: the three dimensions are `2`,
`0` and `1`.

## Main results

* `Buffalo.AG.Part08.prop_712_scheme`: the criterion.

The ring statements are those of the Stacks development (tags 00R4 and 00ON).

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (0:11:52)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Buffalo.AG.Part08

/-- vuys5SNs2eQ-712 (0:11:52) [prop] Let `Y` be a regular scheme and `X` a locally noetherian
Cohen–Macaulay scheme over `Y`. Then `X` is flat over `Y` if and only if, for every point `x` of `X`
with image `y`, the dimension of `𝒪_{X, x}` is the sum of the dimensions of `𝒪_{Y, y}` and of the
local ring `𝒪_{X, x} / m_y 𝒪_{X, x}` of the fibre `X_y` at `x`. -/
@[buffalo "vuys5SNs2eQ-712"]
theorem prop_712_scheme {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
    (hX : ∀ x : X, Module.IsMaximalCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x))
    (f : X ⟶ Y) :
    Flat f ↔ ∀ x : X, ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim (Y.presheaf.stalk (f x)) + ringKrullDim (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  rw [Flat.iff_flat_stalkMap]
  refine forall_congr' fun x => ?_
  have : IsLocalHom (f.stalkMap x).hom := inferInstance
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) := ‹_›
  refine ⟨fun h => ?_,
    fun h => Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add (hX x) h⟩
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := h
  exact Stacks.FlatLocalDimension.ringKrullDim_eq_add_ringKrullDim_closedFibre_of_flat

end Buffalo.AG.Part08
