/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03t
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleAffineSpace
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular
public import StacksFrontier.FieldTheory.Separable.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (z): smooth points of a scheme over a field

Entries `3ULFIl_2Wis-10989` and `-11054` of `docs/buffalo-groupes/index.tex`, with smoothness at a
point in place of geometric regularity at the point; the two are equivalent by
`geomRegularAt_iff_smooth`, in the file `GroupesPart03y`.

## Main results

* `smooth_near_iff_etale_affineSpace`: `X` is smooth near `x` iff some open neighbourhood of `x` is
  étale over an affine space.
* `smooth_near_of_separable_point`: `X` is smooth near a regular point that comes from a
  separable extension.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem smooth_respectsIso : MorphismProperty.RespectsIso (@Smooth.{u}) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

theorem smooth_resLE_top_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) :
    Smooth (f.resLE ⊤ U le_top) ↔ Smooth (U.ι ≫ f) := by
  have h : f.resLE ⊤ U le_top ≫ (⊤ : Y.Opens).ι = U.ι ≫ f := f.resLE_comp_ι _
  have : IsIso (⊤ : Y.Opens).ι := inferInstanceAs (IsIso Y.topIso.hom)
  have := smooth_respectsIso.{u}
  rw [← h]
  exact (MorphismProperty.cancel_right_of_respectsIso @Smooth.{u} _ _).symm

/-- 3ULFIl_2Wis-11054 (3:04:14) [thm] **Jacobian criterion**: `X` is smooth near `x` iff there are
an open neighbourhood `U` of `x` and an étale `k`-morphism from `U` to an affine space. -/
@[buffalo "3ULFIl_2Wis-11054"]
theorem smooth_near_iff_etale_affineSpace (f : X ⟶ Spec (.of k)) (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f)) ↔
      ∃ (n : ℕ) (U : X.Opens) (π : U.toScheme ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))),
        x ∈ U ∧ Etale π ∧ π ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = U.ι ≫ f := by
  constructor
  · rintro ⟨U, hxU, hU⟩
    have hs : InfinitesimalLifting.SmoothAt f x := ⟨U, hxU, (smooth_resLE_top_iff f U).2 hU⟩
    obtain ⟨n, V, _, hxV, hV, π, hπ, h⟩ :=
      exists_affine_open_etale_affineSpace f x ⊤ (isAffineOpen_top _) trivial hs
    refine ⟨n, V, π ≫ AffineSpace.map _ (⊤ : (Spec (.of k)).Opens).ι, hxV, ?_, ?_⟩
    · have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin n)) (⊤ : (Spec (.of k)).Opens).ι) :=
        MorphismProperty.of_isPullback (AffineSpace.isPullback_map _).flip inferInstance
      infer_instance
    · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, h]
      exact f.resLE_comp_ι _
  · rintro ⟨n, U, π, hxU, _, h⟩
    refine ⟨U, hxU, h ▸ ?_⟩
    infer_instance

/-- 3ULFIl_2Wis-10989 (3:03:09) [prop] **Let `X` be locally of finite type over `k` and regular at
`x`. If `x` is the image of a point of `X` with values in a separable extension of `k`, then `X` is
smooth near `x`.** -/
@[buffalo "3ULFIl_2Wis-10989"]
theorem smooth_near_of_separable_point (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (K : Type u)
    [Field K] [Algebra k K] [Algebra.IsTranscendentalSeparable k K] (a : Spec (.of K) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))) (z : Spec (.of K))
    (h : IsRegularLocalRing (X.presheaf.stalk (a z))) :
    ∃ U : X.Opens, a z ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨c, p, hp⟩ := exists_chart f (a z)
  have hz : ∀ w : Spec (.of K), w = z := fun w ↦ Subsingleton.elim _ _
  have hr : Set.range a ⊆ Set.range c.i := by
    rintro _ ⟨w, rfl⟩
    exact hz w ▸ ⟨p, hp⟩
  let b : Spec (.of K) ⟶ Spec (.of c.A) := IsOpenImmersion.lift c.i a hr
  have hb : b ≫ c.i = a := IsOpenImmersion.lift_fac _ _ _
  let φ : CommRingCat.of c.A ⟶ CommRingCat.of K := Spec.preimage b
  have hφ : Spec.map φ = b := Spec.map_preimage b
  have hpz : p = b z := c.i.isOpenEmbedding.injective (by
    rw [hp, ← hb, Scheme.Hom.comp_apply])
  let ψ : c.A →ₐ[k] K :=
    { φ.hom with
      commutes' := fun r ↦ by
        have h1 : CommRingCat.ofHom (algebraMap k c.A) ≫ φ =
            CommRingCat.ofHom (algebraMap k K) := Spec.map_injective (by
          rw [Spec.map_comp, hφ, ← c.comp, ← Category.assoc, hb, ha])
        exact congr($(h1).hom r) }
  let q : PrimeSpectrum c.A := p
  have hq : RingHom.ker ψ.toRingHom = q.asIdeal := by
    have h1 : q = PrimeSpectrum.comap φ.hom z := by
      change p = _
      rw [hpz, ← hφ]
      rfl
    rw [h1]
    have h2 : (show PrimeSpectrum K from z).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (PrimeSpectrum.isPrime _).ne_top
    ext x
    change ψ x = 0 ↔ φ.hom x ∈ (show PrimeSpectrum K from z).asIdeal
    rw [h2]
    exact Iff.rfl
  let ρ : q.asIdeal.ResidueField →ₐ[k] K := Ideal.ResidueField.liftₐ q.asIdeal ψ hq.ge
    fun x hx ↦ by
      have : ψ x ≠ 0 := fun h0 ↦ hx (hq ▸ h0)
      exact this.isUnit
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower k q.asIdeal.ResidueField K := .of_algebraMap_eq fun r ↦ (ρ.commutes r).symm
  have : Algebra.IsTranscendentalSeparable k q.asIdeal.ResidueField :=
    Algebra.isTranscendentalSeparable_tower_bot_of_isTranscendentalSeparable k _ K
  have h0 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k c.A))) :=
    c.comp ▸ inferInstance
  have h1 : (algebraMap k c.A).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h0
  have : Algebra.FiniteType k c.A := RingHom.finiteType_algebraMap.1 h1
  have : Algebra.FinitePresentation k c.A := Algebra.FinitePresentation.of_finiteType.1 this
  have hreg : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
    (stalk_iff ringInvariant_regular c.i q).1 (by
      change IsRegularLocalRing (X.presheaf.stalk (c.i p))
      rw [hp]; exact h)
  have : Algebra.IsSmoothAt k q.asIdeal :=
    (Algebra.isSmoothAt_iff_isRegularLocalRing q.asIdeal (Localization.AtPrime q.asIdeal)).2 hreg
  obtain ⟨g, hg, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k q.asIdeal
  let l : Spec (.of (Localization.Away g)) ⟶ Spec (.of c.A) :=
    Spec.map (CommRingCat.ofHom (algebraMap c.A (Localization.Away g)))
  have : IsOpenImmersion l := IsOpenImmersion.of_isLocalization g
  let j := l ≫ c.i
  refine ⟨j.opensRange, ?_, ?_⟩
  · have hm : p ∈ Set.range l := by
      have : Set.range l = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum c.A)) :=
        PrimeSpectrum.localization_away_comap_range _ g
      rw [this]
      exact hg
    obtain ⟨w, hw⟩ := hm
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hp]⟩
  · have h2 : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away g))) := by
      rw [Category.assoc, c.comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]
    have h3 : Smooth (j ≫ f) := by
      rw [h2]
      exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hs)
    have h4 : j.isoOpensRange.hom ≫ j.opensRange.ι ≫ f = j ≫ f := by
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    have := smooth_respectsIso.{u}
    exact (MorphismProperty.cancel_left_of_respectsIso @Smooth.{u} _ _).1 (h4 ▸ h3)

/-- 3ULFIl_2Wis-10989 (3:03:09) [prop] **If `X` is locally of finite type over `k` and regular at
`x`, and if the residue field at `x` is separable over `k`, then `X` is smooth near `x`.** -/
@[buffalo "3ULFIl_2Wis-10989"]
theorem smooth_near_of_separable (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (h : IsRegularLocalRing (X.presheaf.stalk x))
    (hs : letI := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
      Algebra.IsTranscendentalSeparable k (X.residueField x)) :
    ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  let := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
  have h1 := smooth_near_of_separable_point f (X.residueField x) (X.fromSpecResidueField x)
    (Spec.map_preimage _).symm (IsLocalRing.closedPoint (X.residueField x))
  rw [show X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) = x from
    X.fromSpecResidueField_apply x _] at h1
  exact h1 h

end Buffalo.Groupes.Part03
