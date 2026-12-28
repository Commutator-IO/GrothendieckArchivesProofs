/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Group.Smooth
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 02: smoothness of reduced algebraic groups

A reduced group scheme of finite type over an algebraically closed field is smooth; for an affine
group, its coordinate ring is a smooth algebra.

## References

* the Buffalo lectures on algebraic geometry (1973), 20 June 1973, video `51wmmpHand0`, 8:15:38
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part02

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- 51wmmpHand0-29738 (8:15:38) [prop] A reduced group scheme locally of finite type (in particular
a reduced affine group of finite type) over an algebraically closed field is smooth. Partial: the
regularity of the coordinate ring is not stated separately, and the statement on the function field
of a connected group is not formalised. -/
@[buffalo "51wmmpHand0-29738"]
theorem prop_29738_smooth {G : Scheme.{u}} (f : G ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [GrpObj (Over.mk f)] [IsReduced G] : Smooth f :=
  TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_isAlgClosed_of_isReduced f

/-- 51wmmpHand0-29738 (8:15:38) [prop] For affine groups: a reduced commutative Hopf algebra of
finite type over an algebraically closed field is a smooth algebra. Partial, as
`prop_29738_smooth`. -/
@[buffalo "51wmmpHand0-29738"]
theorem prop_29738_hopf (A : Type u) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A]
    [_root_.IsReduced A] : Algebra.Smooth K A := by
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 ?_
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have h2 : IsReduced (Spec (.of A)) := (affine_isReduced_iff (.of A)).2 inferInstance
  have h3 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    @prop_29738_smooth K _ _ (Spec (.of A)) (Spec.map (CommRingCat.ofHom (algebraMap K A))) h1
      ((hopfSpec (CommRingCat.of K)).obj (Opposite.op (CommHopfAlgCat.of K A))).grp h2
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h3)

end Buffalo.AG.Part02
