/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07LineDegree
public import StacksFrontier.AlgebraicGeometry.SectionRatioNoAmple.Pullback
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: an inverse image of an ample sheaf which is not ample

The inverse image of an ample invertible module along a quasi-affine morphism is ample
(`Buffalo.AG.Part09.prop_19516`). This file shows that the hypothesis on the morphism cannot be
left out. Let `S` be a nonempty separated scheme, `n ≥ 1` and `π : ℙⁿ_S ⟶ S` the projection. No
inverse image by `π` of an invertible module on `S` is ample: its restriction to a fibre of `π`,
which is a projective space over a field, is trivial. For `S = ℙ¹_k` and the module `𝒪(1)` this is
the projection `ℙ¹ × ℙ¹ ⟶ ℙ¹`.

## Main results

* `Buffalo.AG.Part09.not_isAmple_pullback_projSpaceToBase`: the general statement.
* `Buffalo.AG.Part09.cex_19516`: the example `ℙ¹ × ℙ¹ ⟶ ℙ¹` over a field.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (5:25:16)
* [EGA II] 5.1.12
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
open Stacks.AmpleProjectiveImmersion Stacks.SheafOfModules Stacks.PicardUFD Stacks.ProjectiveSpace
open Buffalo.AG.Part07

universe u

namespace Buffalo.AG.Part09

/-- The projective space over a separated scheme is separated. -/
theorem isSeparated_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) [S.IsSeparated] :
    (projectiveSpaceOver n S).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (projSpaceToBase n S)]
  infer_instance

/-- The class of an invertible module on the spectrum of a field is zero. -/
theorem picardHom_spec_field_eq_zero {S : Scheme.{u}} (K : Type u) [Field K]
    (i : Spec (.of K) ⟶ S) (M : S.Modules) [hM : IsInvertibleModule S M] :
    pullbackPicardHom i (S.picardClass M hM) = 0 := by
  have h : Stacks.SheafOfModules.IsInvertible (Spec (.of K)).presheaf (Spec (.of K)).ringCatIsSheaf
      ((RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom).obj M) :=
    Stacks.RingedSpace.modulePullback_isInvertible _ M
  refine (pullbackPicardHom_picardClass i M hM).trans
    ((Scheme.picardClass_eq_zero_iff _ _ h).2 ?_)
  exact Stacks.PicardUFD.isTrivial_of_isInvertible_spec K _

/-- Let `S` be a nonempty separated scheme, `n ≥ 1` and `π` the projection of the projective space
of dimension `n` over `S` to `S`. The inverse image by `π` of an invertible module on `S` is not
ample. -/
theorem not_isAmple_pullback_projSpaceToBase {n : ℕ} (hn : 1 ≤ n) (S : Scheme.{u}) [S.IsSeparated]
    [Nonempty S] (M : S.Modules) [hM : IsInvertibleModule S M] :
    ¬ IsAmple (projectiveSpaceOver n S)
      ((RingedSpaceModuleAdjunction.modulePullback
        (projSpaceToBase n S).toLRSHom.toShHom).obj M) := by
  intro hA
  obtain ⟨s⟩ := ‹Nonempty S›
  let i : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  let j := projectiveSpaceOverMap n i
  have hi : IsAffineHom i :=
    have : IsAffineHom (i ≫ terminal.from S) := isAffineHom_of_isAffine _
    IsAffineHom.of_comp i (terminal.from S)
  have hj : IsAffineHom j :=
    MorphismProperty.of_isPullback (isPullback_projectiveSpaceOverMap n i).flip hi
  have hP : IsInvertibleModule _ ((RingedSpaceModuleAdjunction.modulePullback
      (projSpaceToBase n S).toLRSHom.toShHom).obj M) :=
    Stacks.RingedSpace.modulePullback_isInvertible _ M
  have hB := Stacks.SectionRatioNoAmple.isAmple_modulePullback_of_isQuasiAffineHom j _ hA
  have hQ : IsInvertibleModule _ ((RingedSpaceModuleAdjunction.modulePullback
      j.toLRSHom.toShHom).obj ((RingedSpaceModuleAdjunction.modulePullback
        (projSpaceToBase n S).toLRSHom.toShHom).obj M)) :=
    Stacks.RingedSpace.modulePullback_isInvertible _ _
  refine picardClass_ne_zero_of_isAmple (S.residueField s) hn _ hB ?_
  refine (pullbackPicardHom_picardClass j _ hP).symm.trans ?_
  refine (congrArg (pullbackPicardHom j)
    (pullbackPicardHom_picardClass (projSpaceToBase n S) M hM).symm).trans ?_
  have hc : j ≫ projSpaceToBase n S = projSpaceToBase n _ ≫ i := projectiveSpaceOverMap_fst n i
  rw [← pullbackPicardHom_comp_apply, hc, pullbackPicardHom_comp_apply,
    picardHom_spec_field_eq_zero, map_zero]

/-- vuys5SNs2eQ-19516 (5:25:16) [prop] (the hypothesis on the morphism) Over a field `k`, let
`f : ℙ¹ × ℙ¹ ⟶ ℙ¹` be the projection. The module `𝒪(1)` on `ℙ¹` is ample and its inverse image by
`f` is not ample. So the inverse image of an ample module is not ample without a condition on the
morphism, even for a projective morphism. -/
@[buffalo "vuys5SNs2eQ-19516"]
theorem cex_19516 (k : Type u) [Field k] :
    IsAmple (projectiveSpaceOver 1 (Spec (.of k)))
        (projectiveSpaceTwistingSheaf 1 (Spec (.of k))) ∧
      ¬ IsAmple (projectiveSpaceOver 1 (projectiveSpaceOver 1 (Spec (.of k))))
        ((RingedSpaceModuleAdjunction.modulePullback (projSpaceToBase 1
          (projectiveSpaceOver 1 (Spec (.of k)))).toLRSHom.toShHom).obj
            (projectiveSpaceTwistingSheaf 1 (Spec (.of k)))) := by
  have := isSeparated_projectiveSpaceOver 1 (Spec (.of k))
  have hM := isInvertibleModule_projectiveSpaceTwistingSheaf 1 (Spec (.of k))
  have : Nonempty (projectiveSpaceOver 1 (Spec (.of k))) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : DiscreteTopology (projectiveSpaceOver 1 (Spec (.of k))) :=
      ⟨Subsingleton.elim _ _⟩
    have hs := Stacks.PuncturedSpectrumArtinian.subsingleton_picardGroup_of_discreteTopology
      (projectiveSpaceOver 1 (Spec (.of k)))
    exact picardClass_ne_zero_of_isAmple k le_rfl _
      (isAmple_projectiveSpaceTwistingSheaf 1 (Spec (.of k))) (hs.elim _ _)
  exact ⟨isAmple_projectiveSpaceTwistingSheaf 1 (Spec (.of k)),
    not_isAmple_pullback_projSpaceToBase le_rfl _ _⟩

end Buffalo.AG.Part09
