/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.IrreducibleComponentsBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.GaloisOrbit
public import Buffalo.AlgebraicGeometry.GroupesPart03m
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: a criterion of geometric irreducibility

Entries `3ULFIl_2Wis-5435` and `-5696` of `docs/buffalo-groupes/index.tex` (session of
11 July 1973).

## Main definitions

* `meetLocus p`: for `p : Y → X`, the union of the images of the intersections of two distinct
  irreducible components of `Y`.
* `sigmaLocus f K`: the case of the projection `X_K → X`; it is the set `Σ` of the lecture when
  `K` is a separable closure of `k`.

## Main results

* `sigmaLocus_eq`: `Σ` is the same for all separably closed extensions of `k`.
* `geometricallyIrreducible_of_hom`: the criterion.

## Implementation notes

The transitivity of the Galois group on the irreducible components of `X_K` above a given component
of `X` comes from the Lean library of the Stacks project (tag 04KY).

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
* [Stacks Project](https://stacks.math.columbia.edu), tags 038I, 04KY
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

section Topology

variable {X Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- The union of the images of the intersections of two distinct irreducible components. -/
def meetLocus (p : Y → X) : Set X :=
  {x | ∃ Z ∈ irreducibleComponents Y, ∃ Z' ∈ irreducibleComponents Y, Z ≠ Z' ∧ x ∈ p '' (Z ∩ Z')}

/-- The set `meetLocus` does not change along a surjective map which induces a bijection on the
irreducible components. -/
theorem meetLocus_comp (p : Y → X) (q : Y' → Y) (hq : Function.Surjective q)
    (hb : Set.BijOn (q '' ·) (irreducibleComponents Y') (irreducibleComponents Y))
    (hp : ∀ T ∈ irreducibleComponents Y,
      q ⁻¹' T = ⋃₀ {Z | Z ∈ irreducibleComponents Y' ∧ Z ⊆ q ⁻¹' T}) :
    meetLocus (p ∘ q) = meetLocus p := by
  have hpre : ∀ Z ∈ irreducibleComponents Y', q ⁻¹' (q '' Z) = Z := fun Z hZ ↦ by
    rw [hp _ (hb.mapsTo hZ)]
    refine Set.Subset.antisymm (Set.sUnion_subset fun W hW ↦ ?_)
      (Set.subset_sUnion_of_mem ⟨hZ, Set.subset_preimage_image _ _⟩)
    have h1 : q '' W ⊆ q '' Z := Set.image_subset_iff.2 hW.2
    have h2 : q '' W = q '' Z :=
      h1.antisymm ((hb.mapsTo hW.1).2 (hb.mapsTo hZ).1 h1)
    exact (hb.injOn hW.1 hZ h2).le
  ext x
  constructor
  · rintro ⟨Z, hZ, Z', hZ', hne, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨_, hb.mapsTo hZ, _, hb.mapsTo hZ', fun h ↦ hne (hb.injOn hZ hZ' h), q y,
      ⟨⟨y, hy, rfl⟩, ⟨y, hy', rfl⟩⟩, rfl⟩
  · rintro ⟨T, hT, T', hT', hne, y, ⟨hy, hy'⟩, rfl⟩
    obtain ⟨Z, hZ, rfl⟩ := hb.surjOn hT
    obtain ⟨Z', hZ', rfl⟩ := hb.surjOn hT'
    obtain ⟨w, rfl⟩ := hq y
    refine ⟨Z, hZ, Z', hZ', fun h ↦ hne (by rw [h]), w, ⟨?_, ?_⟩, rfl⟩
    · rw [← hpre Z hZ]
      exact hy
    · rw [← hpre Z' hZ']
      exact hy'

theorem image_homeomorph_mem (e : Y' ≃ₜ Y) {Z : Set Y'} (hZ : Z ∈ irreducibleComponents Y') :
    e '' Z ∈ irreducibleComponents Y := by
  refine ⟨hZ.1.image e e.continuous.continuousOn, fun T hT h ↦ ?_⟩
  have h1 : IsIrreducible (e.symm '' T) := hT.image _ e.symm.continuous.continuousOn
  have h2 := hZ.2 h1 fun z hz ↦ ⟨e z, h ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
  exact fun t ht ↦ ⟨e.symm t, h2 ⟨t, ht, rfl⟩, e.apply_symm_apply t⟩

theorem meetLocus_homeomorph (p : Y → X) (e : Y' ≃ₜ Y) : meetLocus (p ∘ e) = meetLocus p := by
  have h : ∀ T : Set Y, e '' (e.symm '' T) = T := fun T ↦ by
    rw [Set.image_image]
    simp
  refine meetLocus_comp p e e.surjective ⟨fun Z hZ ↦ image_homeomorph_mem e hZ,
    fun Z _ Z' _ h ↦ e.injective.image_injective h,
    fun T hT ↦ ⟨e.symm '' T, image_homeomorph_mem e.symm hT, h T⟩⟩ fun T hT ↦ ?_
  refine Set.Subset.antisymm (Set.subset_sUnion_of_mem ⟨?_, le_rfl⟩)
    (Set.sUnion_subset fun W hW ↦ hW.2)
  rw [← e.image_symm]
  exact image_homeomorph_mem e.symm hT

end Topology

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The projection `X_K → X`. -/
noncomputable abbrev projBaseChange (K : Type u) [Field K] [Algebra k K] :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ X :=
  pullback.fst f _

/-- 3ULFIl_2Wis-5435 (1:30:35) [def] The subset `Σ` of `X`: the union, for `i ≠ j`, of the images in
`X` of the intersections of the irreducible components `X'_i` and `X'_j` of `X_K`. In the lecture,
`K` is a separable closure of `k`. -/
@[buffalo "3ULFIl_2Wis-5435"]
noncomputable def sigmaLocus (K : Type u) [Field K] [Algebra k K] : Set X :=
  meetLocus (projBaseChange f K)

/-- `Σ` does not change when a separably closed extension is enlarged. -/
theorem sigmaLocus_tower (K L : Type u) [Field K] [Algebra k K] [IsSepClosed K] [Field L]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] : sigmaLocus f L = sigmaLocus f K := by
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let gL := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hg : g ≫ gK = gL := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let fK := pullback.snd f gK
  let q := pullback.fst fK g
  have hsq : IsPullback (q ≫ pullback.fst f gK) (pullback.snd fK g) f gL := by
    rw [← hg]
    exact ((IsPullback.of_hasPullback fK g).flip.paste_vert
      (IsPullback.of_hasPullback f gK).flip).flip
  let e := hsq.isoPullback
  have h1 : e.hom ≫ projBaseChange f L = q ≫ projBaseChange f K := hsq.isoPullback_hom_fst
  have h2 : (projBaseChange f L : _ → X) ∘ e.hom.homeomorph = projBaseChange f K ∘ q := by
    funext y
    change (projBaseChange f L) (e.hom y) = (projBaseChange f K) (q y)
    rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
  have hs : Surjective q := by
    have : Surjective g := ⟨fun y ↦ ⟨(default : PrimeSpectrum L),
      Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
    exact Part03.pullback_fst_mem @Surjective fK g this
  rw [sigmaLocus, ← meetLocus_homeomorph _ e.hom.homeomorph, h2]
  exact meetLocus_comp _ _ q.surjective
    (bijOn_irreducibleComponents_baseChange_of_isSepClosed K L _ fK)
    fun T hT ↦ preimage_irreducibleComponent_eq_sUnion K L _ fK T hT

/-- 3ULFIl_2Wis-5435 (1:30:35) [def] `Σ` does not depend on the separable closure of `k`, nor even
on the separably closed extension with which it is computed. -/
@[buffalo "3ULFIl_2Wis-5435"]
theorem sigmaLocus_eq (K L : Type u) [Field K] [Algebra k K] [IsSepClosed K] [Field L]
    [Algebra k L] [IsSepClosed L] : sigmaLocus f K = sigmaLocus f L := by
  obtain ⟨M, _, _, ⟨i⟩, ⟨j⟩⟩ := Part03.exists_common_field (k := k) K L
  have key : ∀ (E : Type u) [Field E] [Algebra k E] [IsSepClosed E]
      (_ : EtalePi.sp k M ⟶ EtalePi.sp k E), sigmaLocus f M = sigmaLocus f E := by
    intro E _ _ _ i
    obtain ⟨φ, hφ⟩ := Spec.map_surjective i.left
    let _ : Algebra E M := φ.hom.toAlgebra
    have h1 : i.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      Spec.map (CommRingCat.ofHom (algebraMap k M)) := Over.w i
    have : IsScalarTower k E M := .of_algebraMap_eq' <| by
      rw [← hφ, ← Spec.map_comp] at h1
      exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)).symm
    exact sigmaLocus_tower f E M
  rw [← key K i, key L j]

/-- 3ULFIl_2Wis-5696 (1:34:56) [prop] Let `X` be an irreducible `k`-scheme, and `Z` a (non-empty)
geometrically irreducible `k`-scheme with a `k`-morphism `h : Z → X` such that `h(Z)` is not
contained in `Σ`. Then `X` is geometrically irreducible. -/
@[buffalo "3ULFIl_2Wis-5696"]
theorem geometricallyIrreducible_of_hom (K : Type u) [Field K] [Algebra k K] [IsSepClosure k K]
    [IrreducibleSpace X] {Z : Scheme.{u}} (h : Z ⟶ X) [GeometricallyIrreducible (h ≫ f)]
    (hZ : ¬ Set.range h ⊆ sigmaLocus f K) : GeometricallyIrreducible f := by
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hiso : ∀ (Y : Scheme.{u}) (φ : Y ⟶ Spec (.of k)) [GeometricallyIrreducible φ],
      IrreducibleSpace (pullback φ gK : Scheme.{u}) := fun Y φ _ ↦
    (((geometricallyIrreducible_tfae_of_isSepClosure k Y φ K).out 1 3 :) :
      GeometricallyIrreducible φ ↔ IrreducibleSpace (pullback φ gK : Scheme.{u})).1 inferInstance
  have hZK := hiso Z (h ≫ f)
  refine ((geometricallyIrreducible_tfae_of_isSepClosure k X f K).out 1 3).2 ?_
  let p := pullback.fst f gK
  -- the morphism induced over `K`
  let hK : pullback (h ≫ f) gK ⟶ pullback f gK :=
    pullback.map _ _ _ _ h (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have hKp : hK ≫ p = pullback.fst (h ≫ f) gK ≫ h := pullback.lift_fst _ _ _
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Set.not_subset.1 hZ
  obtain ⟨z', hz', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h ≫ f) (g := gK) z
    (default : PrimeSpectrum K) (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  -- the component of `X_K` which contains the image of `Z_K`
  obtain ⟨C, hC, hCZ⟩ : ∃ C ∈ irreducibleComponents (pullback f gK : Scheme.{u}),
      Set.range hK ⊆ C := by
    have h1 : IsIrreducible (Set.range hK) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ hK.continuous.continuousOn
    obtain ⟨C, h2, h3, h4⟩ := exists_preirreducible _ h1.isPreirreducible
    refine ⟨C, ⟨⟨h1.nonempty.mono h3, h2⟩, fun T hT hCT ↦ (h4 T hT.isPreirreducible hCT).le⟩, h3⟩
  have key : ∀ W ∈ irreducibleComponents (pullback f gK : Scheme.{u}), W = C := by
    intro W hW
    have h1 : (⟨W, hW⟩ : (galoisActionOnGeometricIrreducibleComponents k K (Over.mk f)).V) ∈
        (irreducibleComponentsBaseChangeMap k K (Over.mk f)) ⁻¹'
          {irreducibleComponentsBaseChangeMap k K (Over.mk f) ⟨C, hC⟩} := by
      refine Subtype.ext ?_
      have h2 : ∀ T ∈ irreducibleComponents X, T = Set.univ := fun T hT ↦
        Set.univ_subset_iff.1 (hT.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
      exact (h2 _ (irreducibleComponentsBaseChangeMap k K (Over.mk f) ⟨W, hW⟩).property).trans
        (h2 _ (irreducibleComponentsBaseChangeMap k K (Over.mk f) ⟨C, hC⟩).property).symm
    have : IsGalois k K := IsSepClosure.isGalois
    obtain ⟨σ, hσ⟩ :=
      (fiber_irreducibleComponentsBaseChangeMap_eq_orbit k K (Over.mk f) ⟨C, hC⟩).le h1
    have h3 := (galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe k K (Over.mk f) σ
      ⟨C, hC⟩).symm.trans (congrArg Subtype.val hσ)
    let s := specMapAlgAut k K σ.unop
    have hs : gK ≫ 𝟙 _ = s ≫ gK := by
      rw [Category.comp_id]
      exact (specMapAlgAut_comp_structureMap k K σ.unop).symm
    let a : pullback f gK ⟶ pullback f gK := pullback.map _ _ _ _ (𝟙 _) s (𝟙 _) (by simp) hs
    let b : pullback (h ≫ f) gK ⟶ pullback (h ≫ f) gK :=
      pullback.map _ _ _ _ (𝟙 _) s (𝟙 _) (by simp) hs
    have hab : hK ≫ a = b ≫ hK := by
      ext1 <;> simp [hK, a, b]
    have hap : a ≫ p = p := by simp [a, p]
    change a '' C = W at h3
    by_contra hne
    refine hz ⟨W, hW, C, hC, hne, a (hK z'), ⟨?_, ?_⟩, ?_⟩
    · rw [← h3]
      exact ⟨_, hCZ ⟨_, rfl⟩, rfl⟩
    · rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply]
      exact hCZ ⟨_, rfl⟩
    · change p (a (hK z')) = h z
      rw [← Scheme.Hom.comp_apply, hap, ← Scheme.Hom.comp_apply, hKp, Scheme.Hom.comp_apply, hz']
  have hu : C = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    rw [← key _ (irreducibleComponent_mem_irreducibleComponents y)]
    exact mem_irreducibleComponent
  have hC' := hC.1
  rw [hu] at hC'
  exact (irreducibleSpace_def _).2 hC'

end Buffalo.Groupes.Part02
