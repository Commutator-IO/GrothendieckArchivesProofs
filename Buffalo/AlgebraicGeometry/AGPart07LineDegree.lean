/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.LinearEmbedding
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteOfAmplePullback
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PuncturedSpectrumDimensionOne
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceSpecialization
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Ample

/-!
# Buffalo, algebraic geometry, part 07: lines in projective space and their degrees

Over a field, invertible modules on projective space are classified by an integer. This file
records two consequences used for the counterexamples on projective morphisms.

## Main results

* `Buffalo.AG.Part07.exists_embeddings`: there are two closed immersions of the projective line in
  the same projective space which multiply this integer by `1` and by some other integer.
* `Buffalo.AG.Part07.picardClass_ne_zero_of_isAmple`: on a projective space of positive dimension
  the class of an ample invertible module is not zero.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
open Stacks.AmpleProjectiveImmersion Stacks.SheafOfModules Stacks.PicardUFD Stacks.ProjectiveSpace

universe u

namespace Buffalo.AG.Part07

/-- The projection of projective space to the base. -/
abbrev projSpaceToBase (n : ℕ) (S : Scheme.{u}) : projectiveSpaceOver n S ⟶ S :=
  pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))

/-- The class of a tensor power. -/
theorem picardClass_tensorPowModule {X : Scheme.{u}} (L : X.Modules) [hL : IsInvertibleModule X L]
    (n : ℕ) (h : IsInvertibleModule X (tensorPowModule X L (n : ℤ))) :
    X.picardClass (tensorPowModule X L (n : ℤ)) h = n • X.picardClass L hL := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact (X.picardClass_eq_zero_iff _ _).2 ⟨tensorPowModuleZeroIso X L⟩
  | succ n ih =>
    have h₀ : IsInvertibleModule X (tensorPowModule X L (n : ℤ)) := inferInstance
    have h₁ : IsInvertibleModule X (tensorPowModule X L ((n : ℤ) + 1)) := inferInstance
    have h₂ : IsInvertibleModule X (tensorPowModule X L 1) := inferInstance
    rw [succ_nsmul, ← ih h₀]
    have e₁ : X.picardClass (tensorPowModule X L 1) h₂ = X.picardClass L hL :=
      (X.picardClass_eq_iff _ _ _ _).2 ⟨tensorPowModuleOneIso X L⟩
    rw [← e₁]
    refine Eq.trans ?_ (X.picardClass_tensorSheaf _ _ h₀ h₂
      (Stacks.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatIsSheaf _ _)).symm
    exact (X.picardClass_eq_iff _ _ _ _).2 ⟨(tensorPowModuleAddIso X L (n : ℤ) 1).symm⟩

/-- The class of the twisting sheaf on projective space. -/
theorem picardClass_projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u})
    (h : IsInvertibleModule _ (projectiveSpaceTwistingSheaf n S)) :
    (projectiveSpaceOver n S).picardClass (projectiveSpaceTwistingSheaf n S) h =
      projectiveTwistClassHom n S 1 := by
  rw [projectiveTwistClassHom_apply]
  exact (pullbackPicardHom_picardClass _ _ _).symm

/-- A homomorphism from the integers to a group is determined by its value at `1`. -/
theorem pullbackPicardHom_twist {m n : ℕ} {S : Scheme.{u}}
    (i : projectiveSpaceOver m S ⟶ projectiveSpaceOver n S) (d : ℤ)
    (h : pullbackPicardHom i (projectiveTwistClassHom n S 1) = projectiveTwistClassHom m S d)
    (e : ℤ) :
    pullbackPicardHom i (projectiveTwistClassHom n S e) =
      projectiveTwistClassHom m S (d * e) := by
  have h₁ : projectiveTwistClassHom n S e = e • projectiveTwistClassHom n S 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [h₁, map_zsmul, h, ← map_zsmul, smul_eq_mul, mul_comm]

theorem pullbackPicardHom_linearEmbeddingOver (S : Scheme.{u}) {n N : ℕ} (h : n ≤ N) :
    pullbackPicardHom (linearEmbeddingOver S h)
      (projectiveTwistClassHom N S 1) = projectiveTwistClassHom n S 1 := by
  obtain ⟨e⟩ := nonempty_pullback_linearEmbeddingOver_projectiveSpaceTwistingSheaf S h
  have h₁ := isInvertibleModule_projectiveSpaceTwistingSheaf N S
  have h₂ := isInvertibleModule_projectiveSpaceTwistingSheaf n S
  rw [← picardClass_projectiveSpaceTwistingSheaf N S h₁,
    ← picardClass_projectiveSpaceTwistingSheaf n S h₂]
  exact (pullbackPicardHom_picardClass _ _ _).trans ((Scheme.picardClass_eq_iff _ _ _ _ _).2 ⟨e⟩)

/-- Over a field there are two closed immersions of the projective line in the same projective
space such that the first preserves the degree of invertible modules and the second multiplies it
by an integer different from `1`. -/
theorem exists_embeddings (k : Type u) [Field k] :
    ∃ (N : ℕ) (n : ℤ) (σ₁ σ₂ : projectiveSpaceOver 1 (Spec (.of k)) ⟶
        projectiveSpaceOver N (Spec (.of k))), 1 ≤ N ∧ n ≠ 1 ∧
      IsClosedImmersion σ₁ ∧ IsClosedImmersion σ₂ ∧
      σ₁ ≫ projSpaceToBase N _ = projSpaceToBase 1 _ ∧
      σ₂ ≫ projSpaceToBase N _ = projSpaceToBase 1 _ ∧
      (∀ d, pullbackPicardHom σ₁ (projectiveTwistClassHom N _ d) =
        projectiveTwistClassHom 1 _ d) ∧
      ∀ d, pullbackPicardHom σ₂ (projectiveTwistClassHom N _ d) =
        projectiveTwistClassHom 1 _ (n * d) := by
  let S : Scheme.{u} := Spec (.of k)
  have hinv := isInvertibleModule_projectiveSpaceTwistingSheaf 1 S
  obtain ⟨d₀, h₀, h⟩ := Stacks.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple
    (projSpaceToBase 1 S) (projectiveSpaceTwistingSheaf 1 S)
    (isAmple_projectiveSpaceTwistingSheaf 1 S)
  obtain ⟨m, i, hi, hiS, ⟨e⟩⟩ := h (d₀ + 1) (by omega)
  let N := max 1 m
  have hm := isInvertibleModule_projectiveSpaceTwistingSheaf m S
  have hdeg : pullbackPicardHom i (projectiveTwistClassHom m S 1) =
      projectiveTwistClassHom 1 S ((d₀ + 1 : ℕ) : ℤ) := by
    rw [← picardClass_projectiveSpaceTwistingSheaf m S hm]
    refine (pullbackPicardHom_picardClass _ _ _).trans ?_
    have h₁ := picardClass_tensorPowModule (projectiveSpaceTwistingSheaf 1 S) (d₀ + 1)
      inferInstance
    rw [picardClass_projectiveSpaceTwistingSheaf 1 S, ← map_nsmul, nsmul_eq_mul, mul_one] at h₁
    exact ((Scheme.picardClass_eq_iff _ _ _ _ _).2 ⟨e.symm⟩).trans h₁
  have hclosed : ∀ {a b : ℕ} (j : projectiveSpaceOver a S ⟶ projectiveSpaceOver b S)
      [IsImmersion j], j ≫ projSpaceToBase b S = projSpaceToBase a S → IsClosedImmersion j := by
    intro a b j _ hj
    have : IsProper (j ≫ projSpaceToBase b S) := by rw [hj]; infer_instance
    have : IsProper j := IsProper.of_comp j (projSpaceToBase b S)
    exact .of_isPreimmersion j j.isClosedMap.isClosed_range
  have hlin : ∀ {a b : ℕ} (hab : a ≤ b), linearEmbeddingOver S hab
      ≫ projSpaceToBase b S = projSpaceToBase a S := fun hab =>
    linearEmbeddingOver_comp_fst S hab
  let l₁ := linearEmbeddingOver S (le_max_left 1 m)
  let l₂ := linearEmbeddingOver S (le_max_right 1 m)
  have hl₁ : IsImmersion l₁ := isImmersion_linearEmbeddingOver S _
  have hl₂ : IsImmersion l₂ := isImmersion_linearEmbeddingOver S _
  have hs₂ : (i ≫ l₂) ≫ projSpaceToBase N S = projSpaceToBase 1 S := by
    rw [Category.assoc, hlin, hiS]
  refine ⟨N, ((d₀ + 1 : ℕ) : ℤ), l₁, i ≫ l₂, le_max_left _ _, by omega, hclosed l₁ (hlin _),
    hclosed (i ≫ l₂) hs₂, hlin _, hs₂, fun d => ?_, pullbackPicardHom_twist _ _ ?_⟩
  · exact (pullbackPicardHom_twist l₁ 1 (pullbackPicardHom_linearEmbeddingOver S _) d).trans
      (by rw [one_mul])
  · rw [pullbackPicardHom_comp_apply]
    exact (congrArg _ (pullbackPicardHom_linearEmbeddingOver S _)).trans hdeg

/-- On a projective space of positive dimension over a field, the class of an ample invertible
module is not zero. -/
theorem picardClass_ne_zero_of_isAmple (k : Type u) [Field k] {N : ℕ} (hN : 1 ≤ N)
    (L : (projectiveSpaceOver N (Spec (.of k))).Modules) [hL : IsInvertibleModule _ L]
    (hA : IsAmple _ L) : (projectiveSpaceOver N (Spec (.of k))).picardClass L hL ≠ 0 := by
  intro h
  obtain ⟨e⟩ := (Scheme.picardClass_eq_zero_iff _ _ _).1 h
  have hq : (projectiveSpaceOver N (Spec (.of k))).IsQuasiAffine :=
    (Stacks.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule _ L e).2 hA
  have hf : IsFinite (projSpaceToBase N (Spec (.of k))) :=
    have := isAffine_of_isQuasiAffine_of_universallyClosed (projSpaceToBase N (Spec (.of k)))
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  have hdisc : DiscreteTopology (projectiveSpaceOver N (Spec (.of k))) := by
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have h₁ := (projSpaceToBase N (Spec (.of k))).isDiscrete_preimage_singleton default
    have h₂ : projSpaceToBase N (Spec (.of k)) ⁻¹' {default} = Set.univ :=
      Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
    rw [h₂] at h₁
    exact isDiscrete_univ_iff.1 h₁
  have hs := Stacks.PuncturedSpectrumArtinian.subsingleton_picardGroup_of_discreteTopology
    (projectiveSpaceOver N (Spec (.of k)))
  have h₁ := (bijective_projectiveTwistClassHom k N hN).injective (hs.elim _ _ :
    projectiveTwistClassHom N (Spec (.of k)) 0 = projectiveTwistClassHom N (Spec (.of k)) 1)
  exact zero_ne_one h₁

end Buffalo.AG.Part07

end
