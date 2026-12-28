/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07BundleQuotientsStacks
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleProperFiniteType.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: the valuative criterion for projective bundles

For a quasi-coherent module `E` of finite type on `Y`, the points of `ℙ(E)` with values in a
discrete valuation ring are the points with values in its fraction field. In terms of quotients,
every invertible quotient of the inverse image of `E` on the generic point extends, in one way, to
an invertible quotient over the spectrum of the ring.

## Main results

* `Buffalo.AG.Part07.prop_29317_bundle`: the bijection between points of `ℙ(E)`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (8:08:37)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For `f : X ⟶ Y` proper, `A` a discrete valuation ring with fraction field `K` and a morphism
`y : Spec A ⟶ Y`, the sections of `X` over `Spec A` correspond bijectively to the sections over
`Spec K`. -/
theorem bijective_generic_point [IsProper f] (A K : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    (y : Spec (.of A) ⟶ Y) :
    Function.Bijective
      (fun s : {s : Spec (.of A) ⟶ X // s ≫ f = y} =>
        (⟨Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ s.val,
          (Category.assoc _ _ _).trans (congrArg _ s.property)⟩ :
          {t : Spec (.of K) ⟶ X //
            t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ y})) := by
  have hf : ValuativeCriterion f := by
    have h : IsProper f := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  constructor
  · intro s t hst
    let S : ValuativeCommSq f :=
      { R := A, K := K, i₁ := Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ s.val, i₂ := y
        commSq := ⟨(Category.assoc _ _ _).trans (congrArg _ s.property)⟩ }
    have := hf.uniqueness S
    have h := Subsingleton.elim (α := S.commSq.LiftStruct) ⟨s.val, rfl, s.property⟩
      ⟨t.val, (congrArg Subtype.val hst).symm, t.property⟩
    exact Subtype.ext (congrArg CommSq.LiftStruct.l h)
  · intro t
    let S : ValuativeCommSq f :=
      { R := A, K := K, i₁ := t.val, i₂ := y, commSq := ⟨t.property⟩ }
    have := hf.existence S
    exact ⟨⟨S.commSq.lift, S.commSq.fac_right⟩, Subtype.ext S.commSq.fac_left⟩

open Stacks.SymGraded Stacks.RelativeProj

/-- Oqhr-Gt66es-29317 (8:08:37) [prop] (the consequence for the projective bundle) Let `E` be a
quasi-coherent module of finite type on `Y`, `A` a discrete valuation ring with fraction field `K`
and `y : Spec A ⟶ Y`. The points of `ℙ(E)` over `y` with values in `A` correspond bijectively to
the points with values in `K`. The case of the lecture is `Y = Spec A`, `y = 𝟙`, `E = M~`. -/
@[buffalo "Oqhr-Gt66es-29317"]
theorem prop_29317_bundle (E : Y.Modules) [E.IsQuasicoherent] [E.IsFiniteType] (A K : Type u)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] (y : Spec (.of A) ⟶ Y) :
    Function.Bijective
      (fun s : {s : Spec (.of A) ⟶ projectiveBundle Y E // s ≫ projectiveBundleToBase Y E = y} =>
        (⟨Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ s.val,
          (Category.assoc _ _ _).trans (congrArg _ s.property)⟩ :
          {t : Spec (.of K) ⟶ projectiveBundle Y E // t ≫ projectiveBundleToBase Y E =
            Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ y})) := by
  have : IsProper (projectiveBundleToBase Y E) :=
    isProper_projectiveBundleToBase_of_isFiniteType Y E
  exact bijective_generic_point (projectiveBundleToBase Y E) A K y

end Buffalo.AG.Part07

end
