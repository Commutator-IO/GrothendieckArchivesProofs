/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Group.Smooth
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

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

universe u

namespace Buffalo.AG.Part02

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- 51wmmpHand0-29738 (8:15:38) [prop] A reduced group scheme locally of finite type (in particular
a reduced affine group of finite type) over an algebraically closed field is smooth. Partial: the
regularity of the coordinate ring is not stated separately, and the statement on the function field
of a connected group is not formalised. -/
@[buffalo "51wmmpHand0-29738"]
theorem prop_29738_smooth {G : Scheme.{u}} (f : G ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [GrpObj (Over.mk f)] [IsReduced G] : Smooth f := by
  -- The proof is that of `smooth_of_grpObj_of_isAlgClosed_of_isReduced` in Tau Ceti (NOTICE, 6), a
  -- file that Tau Ceti v4.37.0 no longer has; it follows a private lemma of Mathlib.
  have := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty G := ⟨η[Over.mk f].left (IsLocalRing.closedPoint _)⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro h
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints h f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ f.smoothLocus, hyc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.isOpen.isLocallyClosed
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).property
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).property
  let e := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫ GrpObj.mulRight (A := Over.mk f) y'
  have he : x' ≫ e.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, e]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have he' : e.hom.left x = y := by
    have h := congrArg Over.Hom.left he
    simp only [Over.comp_left, x', y', Over.homMk_left,
      pointEquivClosedPoint_symm_apply_coe] at h
    rw [← pointOfClosedPoint_apply f x hxc (IsLocalRing.closedPoint K),
      ← pointOfClosedPoint_apply f y hyc (IsLocalRing.closedPoint K)]
    exact congr(($h) (IsLocalRing.closedPoint K))
  -- `Over.w e.hom` has right-hand side `(Over.mk f).hom`, which is only definitionally `f`;
  -- restate it with `f` so `rw!` can match `hy` syntactically.
  have hef : e.hom.left ≫ f = f := Over.w e.hom
  rw! [← he', ← e.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq, hef] at hy
  exact hx hy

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
