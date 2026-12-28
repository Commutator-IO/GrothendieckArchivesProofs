/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.AGPart06h
public import StacksFrontier.RingTheory.Nagata.Examples
public import StacksFrontier.RingTheory.Nagata.MonogenicN1
public import StacksFrontier.RingTheory.Nagata.Universes
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic geometry, part 6: finiteness of the normalization

Entry `Oqhr-Gt66es-7413` of `docs/buffalo-ag/index.tex`. For an integral scheme locally of finite
type over a field, the normalization in the function field is a finite morphism, so its fibres are
finite. This removes the finiteness hypothesis of `prop_7413_scheme`.

## Main results

* `isFinite_normalizationHom`: the normalization of an integral scheme locally of finite type over
  a field is finite.
* `prop_7413_field`: it is birational, with finite fibres, and an isomorphism if and only if the
  scheme is normal.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`, 2:03:33
-/

@[expose] public section

namespace Buffalo.AG.Part06

open CategoryTheory AlgebraicGeometry

universe u

/-- The integral closure of a domain of finite type over a field in its field of fractions is a
finite module. -/
theorem finite_integralClosure_of_field (k : Type u) [Field k] (A K : Type u) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing K] [Algebra A K]
    [IsFractionRing A K] : Module.Finite A (integralClosure A K) := by
  have : IsJapaneseRing A := MonogenicN1.isJapaneseRing_of_isNagataRing
    (IsNagataRing.of_finiteType (S := A) (IsNagataRing.of_field (K := k)))
  have : Module.Finite A (integralClosure A (FractionRing A)) :=
    IsJapaneseRing.finite (FractionRing A)
  exact .equiv (FractionRing.algEquiv A K).mapIntegralClosure.toLinearEquiv

variable {k : Type u} [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
  (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
/-- **The normalization of an integral scheme locally of finite type over a field is finite.** -/
theorem isFinite_normalizationHom : IsFinite (normalizationHom X) := by
  rw [isFinite_iff]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  let f := genericInclusion X
  let _ := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective _
    ((ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2))
    (RingHom.finite_algebraMap.2 ?_)
  have : IsFractionRing Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU
  rcases isEmpty_or_nonempty U with hU0 | hU0
  · have : U = ⊥ := by
      ext x
      exact ⟨fun hx ↦ (hU0.false ⟨x, hx⟩).elim, fun hx ↦ hx.elim⟩
    have h0 : Subsingleton Γ(X, U) := by
      subst this
      infer_instance
    have := Module.subsingleton Γ(X, U) (integralClosure Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U))
    infer_instance
  · let φ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ U le_top
    have hφ : φ.hom.FiniteType := by
      have h1 : (p.appLE ⊤ U le_top).hom.FiniteType :=
        p.finiteType_appLE (isAffineOpen_top _) hU _
      rw [CommRingCat.hom_comp]
      exact h1.comp (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
    let _ : Algebra k Γ(X, U) := φ.hom.toAlgebra
    have : Algebra.FiniteType k Γ(X, U) := hφ
    exact finite_integralClosure_of_field k Γ(X, U) _

include p in
/-- Oqhr-Gt66es-7413 (2:03:33) [prop] **The normalization `ν : X' ⟶ X` of an integral scheme locally
of finite type over a field is birational with finite fibres, and it is an isomorphism if and only
if `X` is normal.** It is moreover a finite morphism. -/
@[buffalo "Oqhr-Gt66es-7413"]
theorem prop_7413_field :
    IsBirationalHom (normalizationHom X) ∧ IsFinite (normalizationHom X) ∧
      (∀ x, (normalizationHom X ⁻¹' {x}).Finite) ∧
      (IsIso (normalizationHom X) ↔ IsNormalScheme X) := by
  have h := isFinite_normalizationHom X p
  have h1 := prop_7413_scheme X
  exact ⟨h1.1, h, (h1.2.2 h).1, h1.2.1⟩

end Buffalo.AG.Part06
