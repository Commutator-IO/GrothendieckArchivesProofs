/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart02e
public import StacksFrontier.RingTheory.Smooth.RegularRing
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 02: reduced affine algebraic groups are regular

The ring of a reduced affine group of finite type over an algebraically closed field is regular:
it is smooth (`Buffalo.AG.Part02.prop_29738_hopf`), and a smooth algebra over a field is regular.

## References

* the Buffalo lectures on algebraic geometry (1973), video `51wmmpHand0`, 8:15:38
  (`docs/buffalo-ag/index.tex`)
* [Stacks Project](https://stacks.math.columbia.edu), tags 00TT and 07NF
-/

@[expose] public section

universe u

namespace Buffalo.AG.Part02

/-- 51wmmpHand0-29738 (8:15:38) [prop] The ring of a reduced affine group of finite type over an
algebraically closed field `K`, that is a reduced commutative Hopf algebra `A` of finite type over
`K`, is a smooth `K`-algebra and a regular ring. Partial: the statement on the function field of a
connected group is not formalised. -/
@[buffalo "51wmmpHand0-29738"]
theorem prop_29738_regular (K : Type u) [Field K] [IsAlgClosed K] (A : Type u) [CommRing A]
    [HopfAlgebra K A] [Algebra.FiniteType K A] [IsReduced A] :
    Algebra.Smooth K A ∧ IsRegularRing A :=
  have h : Algebra.Smooth K A := prop_29738_hopf K A
  ⟨h, Stacks.Smooth.RegularRingAscent.isRegularRing_of_formallySmooth K A⟩

end Buffalo.AG.Part02
