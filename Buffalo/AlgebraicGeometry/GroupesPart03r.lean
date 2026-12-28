/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03y
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (r): group schemes in characteristic zero

Entry `3ULFIl_2Wis-19065` of `docs/buffalo-groupes/index.tex`: over a field of characteristic `0`,
a group scheme locally of finite type is smooth.

## Main results

* `grp_smooth_of_charZero`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- 3ULFIl_2Wis-19065 (5:17:45) [prop] **In characteristic `0`, a group scheme locally of finite
type over a field is smooth.** -/
@[buffalo "3ULFIl_2Wis-19065"]
theorem grp_smooth_of_charZero [CharZero k] (f : X ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
    [LocallyOfFiniteType f] : Smooth f :=
  smooth_of_groupScheme_of_charZero k X f

end Buffalo.Groupes.Part03
