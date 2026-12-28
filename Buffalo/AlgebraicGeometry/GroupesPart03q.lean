/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03y
public import StacksFrontier.RingTheory.FormallySmooth.Field
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (q): density of the smooth locus

Entry `3ULFIl_2Wis-12486` of `docs/buffalo-groupes/index.tex`: for `X` locally of finite type over a
field `k`, the smooth locus is dense iff `X` is smooth at its maximal points, that is iff `X` is
reduced at its maximal points and the residue fields there are separable over `k`.

## Main results

* `dense_smoothLocus_iff_generic`, `mem_smoothLocus_generic_iff`, `dense_smoothLocus_iff_separable`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- In a locally noetherian scheme, an open subset is dense iff it contains the maximal points. -/
theorem dense_iff_generic [IsLocallyNoetherian X] {U : Set X} (hU : IsOpen U) :
    Dense U ↔ ∀ x : X, closure {x} ∈ irreducibleComponents X → x ∈ U := by
  constructor
  · intro hd x hx
    obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    have : IsAffine V.toScheme := hV
    have : IsNoetherian V.toScheme := { __ := isLocallyNoetherian_of_isOpenImmersion V.ι }
    have hdV : Dense (V.ι ⁻¹' U) := hd.preimage V.ι.isOpenEmbedding.isOpenMap
    let y : V.toScheme := (⟨x, hxV⟩ : V)
    have hy : closure {y} = V.ι ⁻¹' closure {x} := by
      rw [V.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
      rfl
    have hc : closure {y} ∈ irreducibleComponents V.toScheme := by
      rw [hy]
      exact preimage_mem_irreducibleComponents hx V.ι.isOpenEmbedding
        ⟨x, subset_closure rfl, y, rfl⟩
    exact (dense_iff_genericPoints
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (hU.preimage V.ι.continuous)).1 hdV _ hc y rfl
  · intro h
    rw [dense_iff_inter_open]
    rintro V hV ⟨y, hy⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := y))
      isClosed_irreducibleComponent
    have hyx : x ⤳ y := by
      rw [specializes_iff_mem_closure, hx]
      exact mem_irreducibleComponent
    exact ⟨x, hyx.mem_open hV hy, h x (hx.symm ▸ irreducibleComponent_mem_irreducibleComponents y)⟩

/-- 3ULFIl_2Wis-12486 (3:28:06) [prop] **The smooth locus is dense iff it contains the maximal
points**, `X` locally of finite type over `k`. -/
@[buffalo "3ULFIl_2Wis-12486"]
theorem dense_smoothLocus_iff_generic (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Dense (f.smoothLocus : Set X) ↔
      ∀ x : X, closure {x} ∈ irreducibleComponents X → x ∈ f.smoothLocus :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  dense_iff_generic f.smoothLocus.isOpen

theorem mem_smoothLocus_iff_exists (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    x ∈ f.smoothLocus ↔ ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  constructor
  · intro h
    exact ⟨f.smoothLocus, h, Scheme.Hom.smoothLocus_eq_top_iff.1 (by
      rw [← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_le_iff.1 fun y _ ↦ y.property)⟩
  · rintro ⟨U, hx, hU⟩
    have h := Scheme.Hom.preimage_smoothLocus_eq U.ι f
    rw [Scheme.Hom.smoothLocus_eq_top (U.ι ≫ f)] at h
    exact h.ge (show (⟨x, hx⟩ : U) ∈ (⊤ : U.toScheme.Opens) from trivial)

/-- The local ring at a maximal point, if it is reduced, is a field. -/
theorem isField_stalk {x : X} (hx : closure {x} ∈ irreducibleComponents X)
    (h : _root_.IsReduced (X.presheaf.stalk x)) : IsField (X.presheaf.stalk x) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← le_bot_iff]
  have h0 : (⊥ : Ideal (X.presheaf.stalk x)) = nilradical _ := (nilradical_eq_zero _).symm
  rw [h0, nilradical_eq_sInf]
  refine le_sInf fun P (hP : P.IsPrime) ↦ ?_
  let p : Spec (X.presheaf.stalk x) := (⟨P, hP⟩ : PrimeSpectrum _)
  have h1 : X.fromSpecStalk x p ⤳ x := by
    have : X.fromSpecStalk x p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  have h2 : x ⤳ X.fromSpecStalk x p := by
    rw [specializes_iff_mem_closure]
    exact hx.2 (isIrreducible_singleton.closure) h1.closure_subset (subset_closure rfl)
  have h3 : X.fromSpecStalk x p = X.fromSpecStalk x (IsLocalRing.closedPoint _) := by
    rw [Scheme.fromSpecStalk_closedPoint]
    exact (h1.antisymm h2).eq
  have h4 : p = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
    (X.fromSpecStalk x).isEmbedding.injective h3
  exact (congrArg PrimeSpectrum.asIdeal h4).ge

theorem bijective_toStalk (y : Spec (.of k)) :
    Function.Bijective (StructureSheaf.toStalk k y).hom := by
  obtain rfl : y = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  have h : StructureSheaf.toStalk k (IsLocalRing.closedPoint k) =
      (stalkClosedPointIso (.of k)).inv := (stalkClosedPointIso_inv _).symm
  rw [h]
  exact (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.symm.bijective

theorem GeomRegular.isRegular [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)} (h : GeomRegular f) :
    IsRegularScheme X := by
  intro z
  have : IsIso (str k k) := by
    have h2 : str k k = 𝟙 _ := by
      change Spec.map (𝟙 (CommRingCat.of k)) = _
      exact Spec.map_id _
    exact h2 ▸ inferInstance
  let e : (Limits.pullback f (str k k) : Scheme.{u}) ⟶ X := Limits.pullback.fst f (str k k)
  obtain ⟨w, rfl⟩ := e.surjective z
  exact ringInvariant_regular _ _ (asIso (e.stalkMap w)).commRingCatIsoToRingEquiv.symm (h k w)

/-- The stalks of `X` at smooth points are regular. -/
theorem isRegularLocalRing_of_mem_smoothLocus (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X}
    (h : x ∈ f.smoothLocus) : IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hx, hU⟩ := (mem_smoothLocus_iff_exists f x).1 h
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ f)
  have h1 := ((smooth_iff_geomRegular _).1 hU).isRegular (show U.toScheme from (⟨x, hx⟩ : U))
  exact ringInvariant_regular _ _ (U.stalkIso ⟨x, hx⟩).commRingCatIsoToRingEquiv h1

/-- 3ULFIl_2Wis-12486 (3:28:06) [prop] **At a maximal point `x`, `X` is smooth iff the local ring is
reduced and the residue field is separable over `k`.** -/
@[buffalo "3ULFIl_2Wis-12486"]
theorem mem_smoothLocus_generic_iff (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X}
    (hx : closure {x} ∈ irreducibleComponents X) :
    x ∈ f.smoothLocus ↔ _root_.IsReduced (X.presheaf.stalk x) ∧
      letI := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
      Algebra.IsTranscendentalSeparable k (X.residueField x) := by
  constructor
  · intro h
    have hr := isRegularLocalRing_of_mem_smoothLocus f h
    have := IsRegularLocalRing.isDomain (X.presheaf.stalk x)
    have hred : _root_.IsReduced (X.presheaf.stalk x) := inferInstance
    refine ⟨hred, ?_⟩
    have hF := isField_stalk hx hred
    have hb : Function.Bijective (X.residue x).hom := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, IsLocalRing.residue_surjective⟩
      have : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
        (IsLocalRing.residue_eq_zero_iff a).1 ha
      rwa [IsLocalRing.isField_iff_maximalIdeal_eq.1 hF] at this
    let t : CommRingCat.of k ⟶ (Spec (.of k)).presheaf.stalk (f x) :=
      StructureSheaf.toStalk k (f x)
    have ht : Spec.map t = (Spec (.of k)).fromSpecStalk (f x) := (Spec.fromSpecStalk_eq' _ _).symm
    have he : Spec.preimage (X.fromSpecResidueField x ≫ f) =
        t ≫ f.stalkMap x ≫ X.residue x := by
      apply Spec.map_injective
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_comp, Scheme.fromSpecResidueField,
        Category.assoc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ht]
    have h1 : (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.FormallySmooth := by
      rw [he]
      exact ((RingHom.FormallySmooth.of_bijective (bijective_toStalk (f x))).comp h).comp
        (.of_bijective hb)
    let := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
    exact (Algebra.FormallySmooth.iff_isTranscendentalSeparable k (X.residueField x)).1 h1
  · rintro ⟨h, hs⟩
    have hF := isField_stalk hx h
    have : IsDomain (X.presheaf.stalk x) := hF.isDomain
    have : IsPrincipalIdealRing (X.presheaf.stalk x) := by
      let := hF.toField
      infer_instance
    exact (mem_smoothLocus_iff_exists f x).2
      (smooth_near_of_separable f x inferInstance hs)

/-- 3ULFIl_2Wis-12486 (3:28:06) [prop] **The smooth locus is dense iff `X` is reduced at its maximal
points, with residue fields separable over `k`.** -/
@[buffalo "3ULFIl_2Wis-12486"]
theorem dense_smoothLocus_iff_separable (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Dense (f.smoothLocus : Set X) ↔ ∀ x : X, closure {x} ∈ irreducibleComponents X →
      _root_.IsReduced (X.presheaf.stalk x) ∧
        letI := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
        Algebra.IsTranscendentalSeparable k (X.residueField x) :=
  (dense_smoothLocus_iff_generic f).trans
    (forall₂_congr fun _ hx ↦ mem_smoothLocus_generic_iff f hx)

end Buffalo.Groupes.Part03
