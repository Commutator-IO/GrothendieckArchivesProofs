/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06f
public import TauCeti.AlgebraicGeometry.Normalization.IsIso
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the normalization of an integral scheme

The normalization `ν : X' ⟶ X` of an integral scheme `X` in its function field is birational; it is
an isomorphism if and only if `X` is normal; if it is finite, its fibres are finite and, for `X`
noetherian, it is an isomorphism over a nonempty open subset.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`, 2:03:33
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part06

noncomputable section

/-- The local ring at the generic point of an integral scheme is a field. -/
theorem isField_stalk {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {x : X}
    (hx : x = genericPoint X) : IsField (X.presheaf.stalk x) := by
  subst hx
  exact Field.toIsField X.functionField

/-- A homomorphism from the local ring at the generic point to a nonzero ring is injective. -/
theorem injective_of_eq_genericPoint {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {x : X}
    (hx : x = genericPoint X) {B : Type u} [CommRing B] [Nontrivial B]
    (φ : X.presheaf.stalk x →+* B) : Function.Injective φ := by
  let _ : Field (X.presheaf.stalk x) := (isField_stalk hx).toField
  exact φ.injective

variable (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]

/-- The normalization `X' ⟶ X` of an integral scheme in its function field. -/
abbrev normalizationHom : (genericInclusion X).normalization ⟶ X :=
  (genericInclusion X).fromNormalization

theorem genericInclusion_apply (p : Spec X.functionField) :
    genericInclusion X p = genericPoint X := by
  have h1 : p = IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)) :=
    Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
  rw [h1]
  exact Scheme.fromSpecStalk_closedPoint

/-- The normalization of an integral scheme is birational. -/
theorem isBirationalHom_normalizationHom : IsBirationalHom (normalizationHom X) := by
  let f := genericInclusion X
  let j := f.toNormalization
  let ν := normalizationHom X
  have hjν : j ≫ ν = f := f.toNormalization_fromNormalization
  let p : Spec X.functionField := genericPoint _
  have hj : j p = genericPoint f.normalization := by
    have h1 := (genericPoint_spec (Spec X.functionField)).image j.continuous
    rw [Set.image_univ, j.denseRange.closure_eq] at h1
    exact h1.eq (genericPoint_spec _)
  have hν : ν (j p) = genericPoint X :=
    (Scheme.Hom.comp_apply j ν p).symm.trans
      ((congrArg (fun φ : Spec X.functionField ⟶ X => φ p) hjν).trans (genericInclusion_apply X p))
  have hsurj : Function.Surjective ((j ≫ ν).stalkMap p) := by
    rw [hjν]
    exact f.stalkMap_surjective p
  have hbij : Function.Bijective (ν.stalkMap (j p)).hom := by
    refine ⟨injective_of_eq_genericPoint hν _, fun b => ?_⟩
    obtain ⟨a, ha⟩ := hsurj (j.stalkMap p b)
    refine ⟨a, injective_of_eq_genericPoint hj (j.stalkMap p).hom ?_⟩
    rw [Scheme.Hom.stalkMap_comp] at ha
    exact ha
  have h2 : IsIso (ν.stalkMap (j p)) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact ⟨hj ▸ hν, hj ▸ h2⟩

/-- If the normalization is an isomorphism, the scheme is normal. -/
theorem isNormalScheme_of_isIso [IsIso (normalizationHom X)] : IsNormalScheme X := by
  intro x
  refine ⟨inferInstance, ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let f := genericInclusion X
  let _ : Algebra Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have h1 : IsFractionRing Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU
  have h2 := (Scheme.Hom.isIso_fromNormalization_iff (f := f)).1 inferInstance U hU
  have h3 : IsIntegrallyClosed Γ(X, U) :=
    (isIntegrallyClosed_iff Γ(Spec X.functionField, f ⁻¹ᵁ U)).2 fun {s} hs => h2.2 s hs
  let _ := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  have h4 : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact isIntegrallyClosed_of_isLocalization (R := Γ(X, U)) _
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors (hU.primeIdealOf ⟨x, hxU⟩).asIdeal)

/-- Oqhr-Gt66es-7413 (2:03:33) [prop] For an integral scheme `X`, the normalization morphism
`ν : X' ⟶ X` (in the function field) is birational, and it is an isomorphism if and only if `X` is
normal. If `ν` is finite (as for `X` of finite type over a field), its fibres are finite, and if
moreover `X` is noetherian, `ν` is an isomorphism over a nonempty open subset of `X`. The
finiteness of `ν` is an added hypothesis for the last two assertions. -/
@[buffalo "Oqhr-Gt66es-7413"]
theorem prop_7413_scheme :
    IsBirationalHom (normalizationHom X) ∧ (IsIso (normalizationHom X) ↔ IsNormalScheme X) ∧
      (IsFinite (normalizationHom X) →
        (∀ x, (normalizationHom X ⁻¹' {x}).Finite) ∧
        (IsNoetherian X → ∃ V : X.Opens, (V : Set X).Nonempty ∧
          IsIso (normalizationHom X ∣_ V))) := by
  have h := isBirationalHom_normalizationHom X
  refine ⟨h, ⟨fun _ => isNormalScheme_of_isIso X, fun hX => isIso_of_isIntegralHom hX _ h⟩,
    fun _ => ⟨fun x => ?_, fun _ => prop_7023_scheme _ h⟩⟩
  exact (normalizationHom X).finite_preimage_singleton x

end

end Buffalo.AG.Part06
