/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineRelativeSpec
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 07 and 08: quasi-affine morphisms

`AlgebraicGeometry.IsQuasiAffineHom` is the definition of Mathlib: the inverse image of every affine
open subset is a quasi-affine scheme.

## Main results

* `Buffalo.AG.Part07.prop_33870`: stability under base change and composition.
* `Buffalo.AG.Part07.prop_33935_scheme`: immersions, and cancellation.
* `Buffalo.AG.Part07.prop_27098_scheme`: `𝒪_X` is ample relative to `Y` if and only if `X` is
  quasi-affine over `Y`, and `X ⟶ Y` is then finite if it is proper.
* `Buffalo.AG.Part08.prop_14816_scheme`: the characterization by `X ⟶ Spec f_* 𝒪_X`.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` (7:31:38, 9:24:30,
  9:25:35) and `vuys5SNs2eQ` (4:06:56)
* Stacks Project, tags 01SM, 01SN, 01SO, 054G and 0891
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Stacks.RelativeSpec

universe u

namespace Buffalo.AG

namespace Part07

/-- Oqhr-Gt66es-33870 (9:24:30) [prop] Quasi-affine morphisms are stable under composition and under
every base change. -/
@[buffalo "Oqhr-Gt66es-33870"]
theorem prop_33870 :
    (∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), IsQuasiAffineHom f → IsQuasiAffineHom g →
      IsQuasiAffineHom (f ≫ g)) ∧
    (∀ {X Y X' Y' : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
      IsPullback h f' f g → IsQuasiAffineHom f → IsQuasiAffineHom f') :=
  ⟨fun f g hf hg => MorphismProperty.comp_mem (@IsQuasiAffineHom) f g hf hg,
    fun sq hf => MorphismProperty.of_isPullback (P := @IsQuasiAffineHom) sq hf⟩

/-- Oqhr-Gt66es-33935 (9:25:35) [prop] An immersion is quasi-affine if and only if it is
quasi-compact; if `g ∘ f` is quasi-affine and `g` quasi-separated, `f` is quasi-affine. -/
@[buffalo "Oqhr-Gt66es-33935"]
theorem prop_33935_scheme {X Y Z : Scheme.{u}} :
    (∀ (f : X ⟶ Y) [IsImmersion f], IsQuasiAffineHom f ↔ QuasiCompact f) ∧
    ∀ (f : X ⟶ Y) (g : Y ⟶ Z) [QuasiSeparated g], IsQuasiAffineHom (f ≫ g) →
      IsQuasiAffineHom f := by
  refine ⟨fun f _ => ⟨fun _ => inferInstance, fun _ => ⟨fun U hU => ?_⟩⟩,
    fun f g _ _ => IsQuasiAffineHom.of_comp f g⟩
  have : IsAffine U.toScheme := hU
  have : CompactSpace (f ⁻¹ᵁ U).toScheme := QuasiCompact.compactSpace_of_compactSpace (f ∣_ U)
  exact Scheme.IsQuasiAffine.of_isImmersion (f ∣_ U)

/-- A proper quasi-affine morphism is finite. -/
theorem isFinite_of_isProper_of_isQuasiAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [IsQuasiAffineHom f] : IsFinite f := by
  rw [IsFinite.iff_isProper_and_isAffineHom]
  refine ⟨inferInstance, ⟨fun U hU => ?_⟩⟩
  have : IsAffine U.toScheme := hU
  have : (f ⁻¹ᵁ U).toScheme.IsQuasiAffine := IsQuasiAffineHom.isQuasiAffine_preimage U hU
  have hc : (f ⁻¹ᵁ U).toScheme.toSpecΓ ≫ Spec.map (f ∣_ U).appTop ≫ U.toScheme.isoSpec.inv =
      f ∣_ U := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, ← Scheme.isoSpec_hom,
      Iso.hom_inv_id, Category.comp_id]
  have : IsProper (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  have : IsProper ((f ⁻¹ᵁ U).toScheme.toSpecΓ ≫ Spec.map (f ∣_ U).appTop ≫
    U.toScheme.isoSpec.inv) := by rwa [hc]
  have : IsProper (f ⁻¹ᵁ U).toScheme.toSpecΓ := IsProper.of_comp _
    (Spec.map (f ∣_ U).appTop ≫ U.toScheme.isoSpec.inv)
  have : IsClosedImmersion (f ⁻¹ᵁ U).toScheme.toSpecΓ :=
    .of_isPreimmersion _ (f ⁻¹ᵁ U).toScheme.toSpecΓ.isClosedMap.isClosed_range
  exact isAffine_of_isAffineHom (f ⁻¹ᵁ U).toScheme.toSpecΓ

/-- Oqhr-Gt66es-27098 (7:31:38) [prop] `𝒪_X` is ample relative to `Y` if and only if `X` is
quasi-affine over `Y`; if moreover `X` is proper over `Y`, then `X ⟶ Y` is finite. No hypothesis on
`Y` is needed. -/
@[buffalo "Oqhr-Gt66es-27098"]
theorem prop_27098_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Stacks.RelativeAmple.IsRelativelyAmple f (Stacks.Ample.unitModule X) ↔ IsQuasiAffineHom f) ∧
      (IsProper f → Stacks.RelativeAmple.IsRelativelyAmple f (Stacks.Ample.unitModule X) →
        IsFinite f) := by
  have h : Stacks.RelativeAmple.IsRelativelyAmple f (Stacks.Ample.unitModule X) ↔
      IsQuasiAffineHom f := by
    rw [Stacks.RelativeAmple.isRelativelyAmple_unitModule_iff, isQuasiAffineHom_iff]
  refine ⟨h, fun _ ha => ?_⟩
  have := h.1 ha
  exact isFinite_of_isProper_of_isQuasiAffineHom f

end Part07

/-- vuys5SNs2eQ-14816 (4:06:56) [prop] A quasi-compact and quasi-separated morphism `f : X ⟶ Y` is
quasi-affine if and only if the canonical morphism `X ⟶ Spec f_* 𝒪_X` (relative spectrum of a
quasi-coherent algebra on `Y`) is an open immersion. -/
@[buffalo "vuys5SNs2eQ-14816"]
theorem Part08.prop_14816_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] :
    IsQuasiAffineHom f ↔ IsOpenImmersion (canonicalMorphism f) := by
  rw [isQuasiAffineHom_iff_canonicalMorphism]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have : QuasiCompact (canonicalMorphism f ≫ (pushforwardSpectrum f).toBase) := by
    rwa [canonicalMorphism_comp_toBase]
  exact QuasiCompact.of_comp _ (pushforwardSpectrum f).toBase

end Buffalo.AG
