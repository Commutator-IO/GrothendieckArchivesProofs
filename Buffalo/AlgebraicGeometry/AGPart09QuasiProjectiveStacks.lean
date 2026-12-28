/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeConstantGroupAction
public import StacksFrontier.AlgebraicGeometry.BoundedFibreDescent.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Projective
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Ample
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent of quasi-projective schemes

## Main results

* `Buffalo.AG.Part09.prop_18872`: for `S' ⟶ S` finite locally free and surjective, every descent
  datum on a quasi-projective `S'`-scheme is effective; over an affine base the descended scheme is
  quasi-projective.
* `Buffalo.AG.Part09.prop_18281_finite`: the same with a relatively ample sheaf.
* `Buffalo.AG.Part09.prop_18155_finite`: the case of a radicial morphism, without hypothesis on the
  scheme.
* `Buffalo.AG.Part09.prop_19653`: quasi-projectivity and projectivity over a field descend from any
  extension of the field.
* `Buffalo.AG.Part09.prop_20037`: for a finite Galois extension, the descent data are the compatible
  actions of the Galois group, and they are effective on quasi-projective schemes.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `vuys5SNs2eQ` (5:02:35 to 5:27:33) and
  `3ULFIl_2Wis` (5:33:57)
* Stacks Project, tags 0CCI, 0CCJ, 0BD4, 0BDE and 0BDG
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Morphisms

universe u

namespace Buffalo.AG.Part09

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- If `X'` is quasi-projective over `S'`, `S' ⟶ S` is finite locally free and surjective and `S` is
affine, a scheme `X` over `S` with `X' = X ×_S S'` is quasi-projective over `S`. -/
theorem isQuasiProjective_of_isPullback [IsAffine S] [Surjective g] [IsFiniteLocallyFree g]
    {X X' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} (h : IsPullback f' p g f)
    (hf : IsQuasiProjective f') : IsQuasiProjective f := by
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
  have hS' : IsAffine S' := isAffine_of_isAffineHom g
  obtain ⟨M, hM, hMa⟩ := Stacks.Divisors.exists_isAmple_of_isFiniteLocallyFree p L
    ((Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f' L).1 hample)
  exact ⟨⟨h₁, h₂⟩, M, hM, (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f M).2 hMa⟩

/-- vuys5SNs2eQ-18872 (5:14:32) [prop] If `g : S' ⟶ S` is finite locally free of nowhere zero rank,
every descent datum relative to `g` on a quasi-projective `S'`-scheme is effective. If moreover `S`
is affine, the descended scheme is quasi-projective over `S`. -/
@[buffalo "vuys5SNs2eQ-18872"]
theorem prop_18872 [Surjective g] [IsFiniteLocallyFree g] (D : DescentDatum g)
    (hD : IsQuasiProjective D.over.hom) :
    DescentData.IsEffective D ∧
      ∀ [IsAffine S] (E : D.Descended), IsQuasiProjective E.base.hom :=
  ⟨DescentDatum.isEffective_of_isQuasiProjective D hD, fun E =>
    isQuasiProjective_of_isPullback E.isPullback hD⟩

/-- vuys5SNs2eQ-18281 (5:04:41) [prop] (for `g` finite locally free) If `X'` carries an invertible
sheaf which is ample relative to `S'`, every descent datum on `X'` is effective. For such a `g` no
descent datum on the sheaf is needed. -/
@[buffalo "vuys5SNs2eQ-18281"]
theorem prop_18281_finite [Surjective g] [IsFiniteLocallyFree g] (D : DescentDatum g)
    (L : D.over.left.Modules) [Stacks.Ample.IsInvertibleModule D.over.left L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L) : DescentData.IsEffective D :=
  DescentDatum.isEffective_of_isRelativelyAmple D L hL

/-- vuys5SNs2eQ-18155 (5:02:35) [prop] (effectivity, for `g` finite locally free) If `g` is moreover
radicial, every descent datum relative to `g` is effective, for every `S'`-scheme. -/
@[buffalo "vuys5SNs2eQ-18155"]
theorem prop_18155_finite [Surjective g] [IsFiniteLocallyFree g] [UniversallyInjective g]
    (D : DescentDatum g) : DescentData.IsEffective D :=
  DescentDatum.isEffective_of_universallyInjective D

section Field

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- vuys5SNs2eQ-19653 (5:27:33) [prop] Let `f : X ⟶ Spec k` be a scheme over a field `k` and `K/k`
an extension. If `X_K` is quasi-projective over `K` (resp. projective), then `X` is quasi-projective
(resp. projective) over `k`. -/
@[buffalo "vuys5SNs2eQ-19653"]
theorem prop_19653 {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    (IsQuasiProjective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) →
      IsQuasiProjective f) ∧
    (IsProjective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) →
      IsProjective f) :=
  ⟨isQuasiProjective_of_fieldExtension k K f, isProjective_of_fieldExtension k K f⟩

/-- 3ULFIl_2Wis-20037 (5:33:57) [prop] Let `K/k` be a finite Galois extension with group `Γ`. The
descent data on a `K`-scheme `V` relative to `K/k` correspond bijectively to the actions of `Γ` on
`V` compatible with its action on `K`; every descent datum on a quasi-projective `K`-scheme is
effective. -/
@[buffalo "3ULFIl_2Wis-20037"]
theorem prop_20037 [FiniteDimensional k K] [IsGalois k K] (V : Over (Spec (.of K))) :
    Function.Bijective (galoisDescentStructureEquiv k K V) ∧
      (IsQuasiProjective V.hom → ∀ D : DescentStructure
        (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) V,
          DescentData.IsEffective D.datum) := by
  refine ⟨(galoisDescentStructureEquiv k K V).bijective, fun hV D => ?_⟩
  have hflf : IsFiniteLocallyFree (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    refine (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2 ⟨?_, ?_, ?_⟩
    · exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
    · exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    · exact (LocallyOfFinitePresentation.SpecMap_iff _).2
        (RingHom.finitePresentation_algebraMap.2
          ((Algebra.FinitePresentation.of_finiteType (R := k) (A := K)).1 inferInstance))
  exact (prop_18872 D.datum hV).1

end Field

end Buffalo.AG.Part09
