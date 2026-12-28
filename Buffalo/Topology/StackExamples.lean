/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TorsorsStack
public import Buffalo.CategoryTheory.ToposPart02b
public import Buffalo.Topology.FibreSpacesStack
public import Mathlib.Algebra.Category.Grp.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the examples of stacks over a topological space

Over the open sets of a topological space `X`, the sheaves, the fibre spaces, the sheaves of
groups and the torsors under a sheaf of groups `G` form stacks, in the sense of `IsStackOver`.
These are the four examples of URU5jgTvjhU-27167. The sheaves on `U` are taken as the sheaves on
the site of the open sets over `U`.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:32:47 (18 May 1973)
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Buffalo.Topos.Part02

namespace Buffalo.Topos.Stack

/-- URU5jgTvjhU-27167 (7:32:47) [ex] Over the open sets `U` of a topological space `X`, the
sheaves on `U`, the topological spaces over `U`, the sheaves of groups on `U` and the
`G|_U`-torsors, for a sheaf of groups `G` on `X`, form stacks. -/
@[buffalo "URU5jgTvjhU-27167"]
theorem stackExamples (X : TopCat.{u}) (G : Sheaf (Opens.grothendieckTopology X) GrpCat.{u}) :
    IsStackOver (sheavesFibred X) ∧ IsStackOver (topDisp X).total ∧
      IsStackOver ((Opens.grothendieckTopology X).pseudofunctorOver GrpCat.{u}) ∧
        IsStackOver (torsorDisp G).total :=
  ⟨pseudofunctorOver_isStack _ _, fibreSpaces_isStack X, pseudofunctorOver_isStack _ _,
    torsors_isStack G⟩

end Buffalo.Topos.Stack
