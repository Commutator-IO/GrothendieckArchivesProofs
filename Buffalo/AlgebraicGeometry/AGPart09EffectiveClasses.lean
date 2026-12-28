/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08ModuleDescentStacks
public import Buffalo.AlgebraicGeometry.AGPart08NonEffective
public import Buffalo.AlgebraicGeometry.AGPart08DescentPropsStacks
public import Buffalo.AlgebraicGeometry.AGPart09EffectiveDescentStacks
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: for which objects descent is effective

Faithfully flat quasi-compact descent is effective for the quasi-coherent modules and for the
schemes affine over the base; it is not for all schemes over the base.

## Main results

* `Buffalo.AG.Part09.prop_21730_scheme`: the two positive statements.
* `Buffalo.AG.Part09.cex_21730`: a faithfully flat finite morphism, and a scheme with a descent
  datum which is not effective.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:02:10)
* Stacks Project, tags 023T and 0245
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part09

/-- 3ULFIl_2Wis-21730 (6:02:10) [prop] (first half) Let `g : S' ⟶ S` be faithfully flat and
quasi-compact. The quasi-coherent modules on `S` are the quasi-coherent modules on `S'` with a
descent datum, and every affine `S'`-scheme with a descent datum comes from an affine
`S`-scheme. -/
@[buffalo "3ULFIl_2Wis-21730"]
theorem prop_21730_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [QuasiCompact g] :
    (Part08.descentFunctor g).IsEquivalence ∧
      ∀ D : DescentDatum g, IsAffineHom D.over.hom →
        ∃ Q : D.Descended, IsAffineHom Q.base.hom := by
  refine ⟨Part08.thm_7970_scheme g, fun D hD => ?_⟩
  obtain ⟨Q⟩ := (DescentDatum.isEffective_iff_nonempty_descended D).1
    (DescentDatum.isEffective_of_isAffineHom D hD)
  exact ⟨Q, MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    Q.isPullback (Part08.fpqc_hyp g) hD⟩

/-- 3ULFIl_2Wis-21730 (6:02:10) [prop] (second half) There are fields `k ⊆ K`, `K` finite over `k`,
and a `K`-scheme with a descent datum relative to `Spec K ⟶ Spec k` which is not effective. -/
@[buffalo "3ULFIl_2Wis-21730"]
theorem cex_21730 : ∃ (S S' : Scheme.{0}) (g : S' ⟶ S), Flat g ∧ Surjective g ∧ QuasiCompact g ∧
    ∃ D : DescentDatum g, ¬ D.IsEffective := by
  have : Normal ℝ ℂ :=
    normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois ℝ ℂ := IsGalois.mk
  have : Nontrivial (ℂ ≃ₐ[ℝ] ℂ) := ⟨Complex.conjAe, 1, fun h => by
    have h₁ := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im) h
    simp only [Complex.conjAe_coe, Complex.conj_I, Complex.neg_im, Complex.I_im,
      AlgEquiv.one_apply] at h₁
    linarith⟩
  refine ⟨_, _, Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)),
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance),
    ⟨fun y => ⟨(⊥ : PrimeSpectrum ℂ), Subsingleton.elim (α := PrimeSpectrum ℝ) _ y⟩⟩,
    inferInstance, (Part08.orbitDatum ℝ ℂ).datum, Part08.cex_14220 ℝ ℂ⟩

end Buffalo.AG.Part09
