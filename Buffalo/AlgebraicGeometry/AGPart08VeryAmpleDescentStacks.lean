/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08VeryAmpleStacks
public import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.Immersion
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.RelativeAmpleFpqcLocalOnBaseFull
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.VeryAmple
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.RelativelyAmple.Separated
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of ample and very ample modules

Let `g : S' ⟶ S` be faithfully flat and quasi-compact, `f : X ⟶ S` a morphism and `f' : X' ⟶ S'` its
base change. An invertible module `L` on `X` is ample relative to `f` if and only if its inverse
image `L'` on `X'` is so relative to `f'`; if `f` is quasi-compact, the same holds for very ample
modules.

## Main results

* `Buffalo.AG.Part08.isRelativelyVeryAmple_of_isPullback`: very ample modules are stable under any
  base change.
* `Buffalo.AG.Part08.isRelativelyVeryAmple_of_fpqc`: descent of the property of being very ample.
* `Buffalo.AG.Part08.prop_15139`: both equivalences.

## Implementation notes

The ample case is Tag 0D2P of the Stacks library. For the very ample case we use the criterion
`Buffalo.AG.Part08.prop_15264`: the formation of `f_*L` and of `ℙ(f_*L)` commutes with the flat base
change `g`, hence so does the morphism `X ⟶ ℙ(f_*L)`, and quasi-compact immersions descend.

## References

* Buffalo lectures, algebraic geometry (1973)
* EGA IV, 2.7.2
* [Stacks Project, Tag 0D2P](https://stacks.math.columbia.edu/tag/0D2P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.RelativeProj Stacks.Divisors Buffalo.AG.Part07
open Buffalo.AG.Part07.BundleQuotient Buffalo.AG.Part07.TensorQuotient
open Stacks.Ample (IsInvertibleModule)
open Stacks.Tag01VMVeryAmple (IsRelativelyVeryAmple)

universe u

namespace Buffalo.AG.Part08

section BaseChange

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {E : S.Modules} {E' : S'.Modules} [E.IsQuasicoherent]
  [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The identity of `classifies_projectiveBundleBaseChange`, for any commutative square of schemes
and any two quotients which are compatible. -/
theorem pullbackQuotient_comp_eq_of_square {P P' : Scheme.{u}} (β : P' ⟶ P) (p : P ⟶ S)
    (p' : P' ⟶ S') (g : S' ⟶ S) (e : β ≫ p = p' ≫ g) {E : S.Modules} {E' : S'.Modules}
    (i : (Scheme.Modules.pullback g).obj E ⟶ E') {T : P.Modules} {T' : P'.Modules}
    (u : (Scheme.Modules.pullback p).obj E ⟶ T) (u' : (Scheme.Modules.pullback p').obj E' ⟶ T')
    (θ : (Scheme.Modules.pullback β).obj T ⟶ T')
    (h : (Scheme.Modules.pullback β).map u ≫ θ =
      (Scheme.Modules.pullbackComp β p).hom.app E ≫ (Scheme.Modules.pullbackCongr e).hom.app E ≫
        (Scheme.Modules.pullbackComp p' g).inv.app E ≫ (Scheme.Modules.pullback p').map i ≫ u') :
    pullbackQuotient β e u ≫ θ = pullbackQuotient p' rfl i ≫ u' := by
  rw [pullbackQuotient, pullbackQuotient, compIso_rfl, Category.assoc, h, Category.assoc]
  simp only [compIso, Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The morphism `ℙ(E') ⟶ ℙ(E)` over `g`, for `E' ≅ g^*E`, is given by the fundamental quotient of
`ℙ(E')`. -/
theorem classifies_projectiveBundleBaseChange :
    Classifies E (projectiveBundleBaseChange g E E' hE) (projectiveBundleToBase S' E' ≫ g)
      (pullbackQuotient (projectiveBundleToBase S' E') rfl hE.inv ≫
        (tautologicalDatum E').univ) := by
  have e := projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE
  exact ⟨e, tautologicalDatumTwistBaseChangeIso g E E' hE,
    pullbackQuotient_comp_eq_of_square _ _ _ g e hE.inv (tautologicalDatumUniv E)
      (tautologicalDatumUniv E') _ (tautologicalDatumTwistBaseChangeIso_spec g E E' hE)⟩

variable {g} in
/-- If `r'` is given by the quotient `q'` of `f'^*E'`, its composite with `ℙ(E') ⟶ ℙ(E)` is given
by the corresponding quotient of the inverse image of `E`. -/
theorem _root_.Buffalo.AG.Part07.Classifies.comp_baseChange {X' : Scheme.{u}} {f' : X' ⟶ S'}
    {L' : X'.Modules} {r' : X' ⟶ projectiveBundle S' E'}
    {q' : (Scheme.Modules.pullback f').obj E' ⟶ L'} (H : Classifies E' r' f' q') :
    Classifies E (r' ≫ projectiveBundleBaseChange g E E' hE) (f' ≫ g)
      (pullbackQuotient f' rfl hE.inv ≫ q') := by
  obtain ⟨e, ι, rfl⟩ := H
  have h := (classifies_projectiveBundleBaseChange g hE).pullback r' (f' := f' ≫ g)
    (by rw [← Category.assoc, e])
  rw [pullbackQuotient_comp, pullbackQuotient_pullbackQuotient r' _ e rfl _ rfl] at h
  have h₂ := h.comp_iso ι
  rw [Category.assoc, Category.assoc] at h₂
  rw [pullbackQuotient, Category.assoc]
  exact h₂

/-- Base change of the morphism to `ℙ(E)` given by a quotient `f^*E ⟶ L`. -/
theorem isPullback_of_classifies {X X' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {p : X' ⟶ X}
    (hsq : IsPullback p f' f g) {L : X.Modules} {q : (Scheme.Modules.pullback f).obj E ⟶ L}
    {r : X ⟶ projectiveBundle S E} (H : Classifies E r f q)
    {q' : (Scheme.Modules.pullback f').obj E' ⟶ (Scheme.Modules.pullback p).obj L}
    {r' : X' ⟶ projectiveBundle S' E'} (H' : Classifies E' r' f' q')
    (h : pullbackQuotient f' rfl hE.inv ≫ q' = pullbackQuotient p hsq.w q) :
    IsPullback p r' r (projectiveBundleBaseChange g E E' hE) := by
  have h₁ := H'.comp_baseChange hE
  rw [h] at h₁
  have h₂ := (H.pullback p hsq.w).eq h₁
  have hb := isPullback_projectiveBundleBaseChange g E E' hE
  refine IsPullback.of_bot ?_ h₂ hb.flip.flip
  rw [H.choose, H'.choose]
  exact hsq

end BaseChange

section Descent

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {p : X' ⟶ X} {g : S' ⟶ S}

/-- Being very ample is stable under base change, for any cartesian square. -/
theorem isRelativelyVeryAmple_of_isPullback (hsq : IsPullback p f' f g) (L : X.Modules)
    [IsInvertibleModule X L] [IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L)]
    (h : IsRelativelyVeryAmple f L) :
    IsRelativelyVeryAmple f' ((Scheme.Modules.pullback p).obj L) := by
  rw [isRelativelyVeryAmple_iff_exists_classifies] at h ⊢
  obtain ⟨E, hE, r, q, hr, hq, H⟩ := h
  have := isQuasicoherent_pullback' g E
  let q' : (Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback g).obj E) ⟶
      (Scheme.Modules.pullback p).obj L :=
    (compIso f' g _ rfl).hom.app E ≫ pullbackQuotient p hsq.w q
  obtain ⟨r', H'⟩ := exists_classifies f' ((isInvertibleModule_iff _).mp inferInstance) q'
  have hsq' := isPullback_of_classifies g (Iso.refl _) hsq H H' (by
    simp only [pullbackQuotient, Iso.refl_inv, CategoryTheory.Functor.map_id, q']
    exact (eq_whisker (Category.comp_id _) _).trans (Iso.inv_hom_id_app_assoc _ _ _))
  exact ⟨_, inferInstance, r', q', IsImmersion.isStableUnderBaseChange.of_isPullback hsq' hr,
    inferInstance, H'⟩

/-- For `g` flat, surjective and quasi-compact, and `f` quasi-compact, `L` is very ample relative
to `f` as soon as its inverse image is so relative to `f'`. -/
theorem isRelativelyVeryAmple_of_fpqc [Flat g] [Surjective g] [QuasiCompact g] [QuasiCompact f]
    (hsq : IsPullback p f' f g) (L : X.Modules)
    [IsInvertibleModule X L] [IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L)]
    (h : IsRelativelyVeryAmple f' ((Scheme.Modules.pullback p).obj L)) :
    IsRelativelyVeryAmple f L := by
  have hfqc : QuasiCompact f' := MorphismProperty.of_isPullback hsq inferInstance
  have hps : Surjective p := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hf's : IsSeparated f' := Scheme.Modules.IsRelativelyAmple.isSeparated
    (Stacks.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple f' _ inferInstance h)
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have hfs : IsSeparated f := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hf's
  obtain ⟨hepi', r', hr', H'⟩ := (prop_15264 f' _).mp h
  have hLq := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have hβ := Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat
    hsq L
  let β : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj L) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback p).obj L) := @asIso _ _ _ _ _ hβ
  have key : pullbackQuotient f' rfl β.symm.inv ≫ canonicalMap f' _ =
      pullbackQuotient p hsq.w (canonicalMap f L) := by
    have h₀ := Stacks.Modules.pullback_map_baseChangeNatTrans_app_comp_counit hsq.w L
    refine (Category.assoc _ _ _).trans ((whisker_eq _ h₀).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
    rw [compIso_rfl]
    refine (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp f' g) _ _).trans ?_
    rfl
  have hepi : Epi (canonicalMap f L) := by
    have h₁ : Epi (pullbackQuotient p hsq.w (canonicalMap f L)) := by
      rw [← key]
      infer_instance
    rw [epi_pullbackQuotient_iff] at h₁
    rw [epi_iff_forall_mem_epiLocus]
    intro x
    obtain ⟨x', rfl⟩ := p.surjective x
    exact h₁ x'
  obtain ⟨r, H⟩ := exists_classifies f ((isInvertibleModule_iff L).mp inferInstance)
    (canonicalMap f L)
  have hsq' := isPullback_of_classifies g β.symm hsq H H' key
  have hb := (isPullback_projectiveBundleBaseChange g _ _ β.symm).flip
  have hq' : QuasiCompact r' := by
    have : QuasiCompact (r' ≫ projectiveBundleToBase S' _) := by rwa [H'.choose]
    have : IsSeparated (projectiveBundleToBase S'
      ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback p).obj L))) := inferInstance
    exact QuasiCompact.of_comp r' (projectiveBundleToBase S' _)
  have hr : (@IsImmersion ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) r :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq'.flip
      ⟨⟨MorphismProperty.of_isPullback hb inferInstance,
        MorphismProperty.of_isPullback hb inferInstance⟩,
        MorphismProperty.of_isPullback hb inferInstance⟩ ⟨hr', hq'⟩
  exact (prop_15264 f L).mpr ⟨hepi, r, hr.1, H⟩

/-- vuys5SNs2eQ-15139 (4:12:19) [prop] For `g` faithfully flat and quasi-compact, an invertible
module `L` on `X` is ample relative to `f` if and only if its inverse image is so relative to `f'`;
for `f` quasi-compact, the same holds for very ample modules. -/
@[buffalo "vuys5SNs2eQ-15139"]
theorem prop_15139 [Flat g] [Surjective g] [QuasiCompact g] (hsq : IsPullback p f' f g)
    (L : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L)] :
    (Stacks.RelativeAmple.IsRelativelyAmple f L ↔
      Stacks.RelativeAmple.IsRelativelyAmple f' ((Scheme.Modules.pullback p).obj L)) ∧
    ([QuasiCompact f] → (IsRelativelyVeryAmple f L ↔
      IsRelativelyVeryAmple f' ((Scheme.Modules.pullback p).obj L))) := by
  refine ⟨?_, ⟨isRelativelyVeryAmple_of_isPullback hsq L,
    isRelativelyVeryAmple_of_fpqc hsq L⟩⟩
  have hcov : Presieve.ofArrows (fun _ : PUnit.{u + 1} => S') (fun _ => g) ∈
      Scheme.fpqcPrecoverage S := by
    rw [Presieve.ofArrows_pUnit]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage g
  let e : Stacks.AmpleLocallyClosed.pullbackModule p L ≅ (Scheme.Modules.pullback p).obj L :=
    ((Stacks.ProjectiveBundleQuotients.pullbackIso p).app L).symm
  have : IsInvertibleModule _ (Stacks.AmpleLocallyClosed.pullbackModule p L) :=
    Stacks.SheafOfModules.Invertible.isInvertible_of_iso _ _ e.symm
  rw [Stacks.Descent.isRelativelyAmple_iff_forall_of_fpqcCover hcov f L (p := fun _ => p)
    (f' := fun _ => f') (fun _ => hsq), ← Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e]
  exact ⟨fun h => h PUnit.unit, fun h _ => h⟩

end Descent

end Buffalo.AG.Part08

end
