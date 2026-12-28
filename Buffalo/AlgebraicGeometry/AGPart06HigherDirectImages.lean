/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs
import Grothendieck.Attr
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Buffalo, algebraic geometry, part 06: higher direct images of quasi-coherent modules

A morphism of schemes is « coherent » in the lectures when it is quasi-compact and quasi-separated.

## Main results

* `Buffalo.AG.Part06.prop_16538`: the higher direct images of a quasi-coherent module along a
  coherent morphism are quasi-coherent, for the right derived functors of Mathlib.
* `Buffalo.AG.Part06.prop_16538_derived`: the same statement for the functors `Rᵖ f_*` on the
  bounded below derived category, for every integer `p`.

Both are the theorem of the Stacks library with tag 01XJ.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (4:35:38)
* [EGA III] 1.4.10
* Stacks Project, tag 01XJ
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Buffalo.AG.Part06

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (F : X.Modules)
  [F.IsQuasicoherent]

/-- Oqhr-Gt66es-16538 (4:35:38) [prop] If `f : X ⟶ S` is quasi-compact and quasi-separated and `F`
is a quasi-coherent module on `X`, the higher direct images `R^q f_* F` are quasi-coherent. -/
@[buffalo "Oqhr-Gt66es-16538", ega "III 1.4.10"]
theorem prop_16538 (q : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived q).obj F).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived f F q

/-- Oqhr-Gt66es-16538 (4:35:38) [prop] The same statement for the functors `Rᵖ f_*` computed in the
bounded below derived category. -/
theorem prop_16538_derived (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f F p

end Buffalo.AG.Part06
