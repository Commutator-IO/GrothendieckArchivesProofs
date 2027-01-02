/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09NormStacks
public import Buffalo.AlgebraicGeometry.AGPart09QuasiProjectiveStacks
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Degree
public import StacksFrontier.AlgebraicGeometry.NormInvertible.BaseChange
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.LocalOnBase
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: the norm of a relatively ample sheaf

Let `g : S' ⟶ S` be finite locally free and surjective, `X` a scheme over `S` and
`X' = X ×_S S'`. The norm to `X` of an invertible sheaf on `X'` which is ample relative to `S'` is
ample relative to `S`. So quasi-projectivity descends along `g`, over an arbitrary base `S`.

## Main results

* `Buffalo.AG.Part09.isRelativelyAmple_normInvertible`: the norm of a relatively ample sheaf is
  relatively ample. The absolute statement is `isAmple_normInvertible`.
* `Buffalo.AG.Part09.isQuasiProjective_of_isPullback_of_isFiniteLocallyFree`: the descent of
  quasi-projectivity.
* `Buffalo.AG.Part09.thm_18872`: descent data on quasi-projective schemes.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (5:14:32)
* [EGA II] 6.5 and 6.6.1
* Stacks Project, tags 01VJ, 0BCY, 0BD2 and 0BD4
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Morphisms Stacks.Ample
open Stacks.Norm Stacks.Divisors

universe u

namespace Buffalo.AG.Part09

/-- Ampleness of the restriction to an open subscheme depends only on the open. -/
private theorem isAmple_restrict_of_eq {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]
    {U V : X.Opens} (h : U = V)
    (hV : IsAmple V.toScheme (Stacks.AmpleLocallyClosed.pullbackModule V.ι L)) :
    IsAmple U.toScheme (Stacks.AmpleLocallyClosed.pullbackModule U.ι L) := by
  subst h
  exact hV

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- Let `X' = X ×_S S'` with `S' ⟶ S` finite locally free and surjective. The norm to `X` of an
invertible sheaf on `X'` ample relative to `S'` is ample relative to `S`. -/
theorem isRelativelyAmple_normInvertible [Surjective g] [IsFiniteLocallyFree g]
    {X X' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} (h : IsPullback f' p g f)
    [QuasiCompact f] [IsFiniteLocallyFree p] [IsFinite p] [Surjective p] (L : X'.Modules)
    [IsInvertibleModule X' L] (hL : Stacks.RelativeAmple.IsRelativelyAmple f' L) :
    Stacks.RelativeAmple.IsRelativelyAmple f
      (normInvertible p (Stacks.Norm.finiteLocallyFreeNorm p).toMorphismNormMap L) := by
  rw [Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
    inferInstance]
  intro s
  obtain ⟨U, hU, hrank⟩ := exists_isClopenDecomposition_isFiniteLocallyFreeOfRank g
  obtain ⟨d, hsd⟩ := hU.exists_mem s
  obtain ⟨-, ⟨V, hV, rfl⟩, hsV, hVU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hsd (U d).isOpen
  refine ⟨V, hV, hsV, ?_⟩
  have := hrank d
  have : IsFiniteLocallyFree (g ∣_ U d) := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ d
  have : Surjective (g ∣_ U d) := IsZariskiLocalAtTarget.restrict ‹Surjective g› (U d)
  let W : X.Opens := f ⁻¹ᵁ V
  have hW : Set.range (W.ι ≫ f) ⊆ Set.range (U d).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hVU w.property
  let j : W.toScheme ⟶ (U d).toScheme := IsOpenImmersion.lift (U d).ι (W.ι ≫ f) hW
  have hj : j ≫ (U d).ι = W.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hsq := (isPullback_morphismRestrict p W).flip.paste_horiz h
  rw [← hj] at hsq
  have hrk : IsFiniteLocallyFreeOfRank (p ∣_ W) d :=
    IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_right' hsq (isPullback_morphismRestrict g (U d)).flip)
  have : IsFiniteLocallyFree (p ∣_ W) := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ d
  have : IsFinite (p ∣_ W) := MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_morphismRestrict p W).flip ‹IsFinite p›
  have : Surjective (p ∣_ W) := IsZariskiLocalAtTarget.restrict ‹Surjective p› W
  let N : MorphismNorm (p ∣_ W) d :=
    { toMorphismNormMap := (Stacks.Norm.finiteLocallyFreeNorm (p ∣_ W)).toMorphismNormMap
      app_pullback := (Stacks.Norm.finiteLocallyFreeNorm (p ∣_ W)).app_pullback d }
  have hopen : p ⁻¹ᵁ W = f' ⁻¹ᵁ (g ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
  have hgV : IsAffineOpen (g ⁻¹ᵁ V) := hV.preimage g
  have hL' : IsAmple (p ⁻¹ᵁ W).toScheme
      (Stacks.AmpleLocallyClosed.pullbackModule (p ⁻¹ᵁ W).ι L) :=
    isAmple_restrict_of_eq L hopen (hL.2 _ hgV)
  have : IsInvertibleModule (p ⁻¹ᵁ W).toScheme
      ((RingedSpaceModuleAdjunction.modulePullback (p ⁻¹ᵁ W).ι.toLRSHom.toShHom).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback _ L
  have := isInvertibleModule_normInvertible (p ∣_ W) N.toMorphismNormMap
    ((RingedSpaceModuleAdjunction.modulePullback (p ⁻¹ᵁ W).ι.toLRSHom.toShHom).obj L)
  obtain ⟨x, hx⟩ := (g ∣_ U d).surjective ⟨s, hsd⟩
  have hd : 0 < d := pos_of_morphismNorm (g ∣_ U d)
    { toMorphismNormMap := (Stacks.Norm.finiteLocallyFreeNorm (g ∣_ U d)).toMorphismNormMap
      app_pullback := (Stacks.Norm.finiteLocallyFreeNorm (g ∣_ U d)).app_pullback d } x
  obtain ⟨hM, hN⟩ := isAmple_normInvertible (p ∣_ W) hd N _
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 hL')
  replace hN := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).1 hN
  let e := pullbackNormInvertibleIso p (p ∣_ W) (p ⁻¹ᵁ W).ι W.ι
    (isPullback_morphismRestrict p W).flip.w (Stacks.Norm.finiteLocallyFreeNorm p).toMorphismNormMap
    N.toMorphismNormMap (fun O s => by
      refine (Stacks.Norm.finiteLocallyFreeNorm_app (p ∣_ W) (W.ι ⁻¹ᵁ O) _).trans ?_
      refine Eq.trans ?_
        (congrArg (W.ι.app O) (Stacks.Norm.finiteLocallyFreeNorm_app p O s)).symm
      exact normApp_baseChange p (p ∣_ W) (p ⁻¹ᵁ W).ι W.ι
        (isPullback_morphismRestrict p W).flip O s) L
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 ‹_›)
    (hasTrivializingTargetCover_of_isInvertible p L)
    (hasTrivializingTargetCover_of_isInvertible (p ∣_ W) _)
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).2 hN

/-- Let `X' = X ×_S S'` with `S' ⟶ S` finite locally free and surjective. If `X'` is
quasi-projective over `S'`, then `X` is quasi-projective over `S`. -/
theorem isQuasiProjective_of_isPullback_of_isFiniteLocallyFree [Surjective g]
    [IsFiniteLocallyFree g] {X X' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S}
    (h : IsPullback f' p g f) (hf : IsQuasiProjective f') : IsQuasiProjective f := by
  obtain ⟨hfin, hflat, -⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    g).1 inferInstance
  obtain ⟨⟨hft, hqc⟩, L, hL, hample⟩ := hf
  have hg : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) g :=
    ⟨⟨inferInstance, hflat⟩, inferInstance⟩
  have h₁ : LocallyOfFiniteType f := MorphismProperty.of_isPullback_of_descendsAlong h hg hft
  have h₂ : QuasiCompact f := MorphismProperty.of_isPullback_of_descendsAlong h hg hqc
  have hp : IsFiniteLocallyFree p :=
    isFiniteLocallyFree_isStableUnderBaseChange.of_isPullback h inferInstance
  have hp' : Surjective p := MorphismProperty.of_isPullback h inferInstance
  have hp'' : IsFinite p := MorphismProperty.of_isPullback h inferInstance
  exact ⟨⟨h₁, h₂⟩, _, inferInstance, isRelativelyAmple_normInvertible h L hample⟩

/-- vuys5SNs2eQ-18872 (5:14:32) [prop] Let `S' ⟶ S` be finite locally free of nowhere zero rank,
that is, surjective. Every descent datum on a quasi-projective `S'`-scheme is effective, and the
descended scheme is quasi-projective over `S`. -/
@[buffalo "vuys5SNs2eQ-18872"]
theorem thm_18872 [Surjective g] [IsFiniteLocallyFree g] (D : DescentDatum g)
    (hD : IsQuasiProjective D.over.hom) :
    DescentData.IsEffective D ∧ ∀ E : D.Descended, IsQuasiProjective E.base.hom :=
  ⟨(prop_18872 D hD).1, fun E =>
    isQuasiProjective_of_isPullback_of_isFiniteLocallyFree E.isPullback hD⟩

end Buffalo.AG.Part09
