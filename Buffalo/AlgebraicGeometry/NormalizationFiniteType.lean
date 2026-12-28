/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalProperties.Reduced
public import StacksFrontier.RingTheory.Nagata.Examples
public import StacksFrontier.RingTheory.Nagata.IntegralClosure
import Grothendieck.Attr

/-!
# The normalization of a reduced ring of finite type over the integers

The normalization of a reduced ring `A` is its integral closure in its total ring of fractions.
If `A` is of finite type over `ℤ`, the normalization is a finite `A`-module, hence of finite type
over `ℤ`. The proof is an application of the theorems of Nagata on the rings called after him
(Stacks project, tags 0334, 0335 and 03GH): `ℤ` is such a ring, hence so is `A`.
-/

@[expose] public section

universe u

namespace Buffalo.Topos.Part03

/-- PqCQM3Pcl6Q-8242 (2:17:22) [prop] Let `A` be a reduced algebra of finite type over `ℤ`. Its
normalization, the integral closure of `A` in its total ring of fractions, is a finite `A`-module
and an algebra of finite type over `ℤ`. -/
@[buffalo "PqCQM3Pcl6Q-8242"]
theorem normalization_finiteType_int (A : Type u) [CommRing A] [IsReduced A]
    [Algebra.FiniteType ℤ A] :
    Module.Finite A (integralClosure A (FractionRing A)) ∧
      Algebra.FiniteType ℤ (integralClosure A (FractionRing A)) := by
  let _ : Algebra (ULift.{u} ℤ) A := ULift.algebra' ℤ A
  have : IsScalarTower ℤ (ULift.{u} ℤ) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (ULift.{u} ℤ) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ULift.{u} ℤ) A
  have h0 : IsNagataRing (ULift.{u} ℤ) :=
    MonogenicN1.isNagataRing_of_ringEquiv ULift.ringEquiv.symm Int.isNagataRing
  have h1 := (isNagataRing_tfae (R := ULift.{u} ℤ)).out 1 2
  have hA : IsNagataRing A := h1.1 h0 A
  have : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have h : Module.Finite A (integralClosure A (FractionRing A)) :=
    IsIntegralClosure.finite_of_essFiniteType_of_isReduced (S := FractionRing A)
      fun p _ => hA.isJapaneseRing_quotient p
  exact ⟨h, Algebra.FiniteType.trans ‹_› inferInstance⟩

end Buffalo.Topos.Part03
