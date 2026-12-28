/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07aStacks
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: coherent modules and modules of finite presentation

## Main results

* `Buffalo.AG.Part07.prop_22637_scheme`: if the structure sheaf of a scheme `X` is coherent, an
  `𝒪_X`-module is coherent if and only if it is of finite presentation; the structure sheaf of a
  locally noetherian scheme is coherent.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (6:17:17)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Buffalo.AG.Part07

/-- Oqhr-Gt66es-22637 (6:17:17) [prop] (on a scheme) If `𝒪_X` is coherent, the coherent
`𝒪_X`-modules are exactly those of finite presentation; if `X` is locally noetherian, `𝒪_X` is
coherent. -/
@[buffalo "Oqhr-Gt66es-22637"]
theorem prop_22637_scheme (X : Scheme.{u}) :
    (Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) → ∀ M : X.Modules,
      (Stacks.SheafOfModules.IsCoherent M ↔ M.IsFinitePresentation)) ∧
    (IsLocallyNoetherian X →
      Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)) :=
  ⟨fun _ M => isCoherent_iff_isFinitePresentation_22510 M, fun _ =>
    structureSheaf_isCoherent_22510⟩

end Buffalo.AG.Part07
