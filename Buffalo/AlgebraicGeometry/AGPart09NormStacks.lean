/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.NormAmple.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: the norm of an ample sheaf

Let `f : X ⟶ Y` be a finite locally free morphism of rank `d > 0` and `L` an invertible module on
`X`. The norm of `L` is an invertible module on `Y`. If `L` is ample, so is its norm.

## Main results

* `Buffalo.AG.Part09.isAmple_normInvertible`: for a finite morphism with a norm of positive degree
  on functions, the norm of an ample invertible module is ample.
* `Buffalo.AG.Part09.prop_19516_norm`: the case of a finite locally free morphism.

## Implementation notes

The library proves that `Y` has an ample invertible module (Stacks tag 0BD0), without saying in the
statement which one. We follow the same proof and keep the module: the norm of a section `s` of
`L^n` does not vanish at `y` if and only if `s` vanishes nowhere on the fibre of `y`, and the norm
of `L^n` is the `n`-th power of the norm of `L`.

The inverse image of an ample module is treated in `Buffalo.AlgebraicGeometry.AGPart09AmpleStacks`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (5:25:16)
* [EGA II] 6.5, 6.6.1
* Stacks Project, tags 0BD0, 0BCY, 0BCZ
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules Stacks.SheafOfModules.Invertible Stacks.Divisors
open Stacks.Norm (MorphismNormMap MorphismNorm)

universe u

namespace Buffalo.AG.Part09

variable {X Y : Scheme.{u}}

/-- The norm of an invertible module along a finite morphism is invertible. -/
theorem isInvertible_normInvertible_finite (f : X ⟶ Y) [IsFinite f] (N : MorphismNormMap f)
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L) :
    Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N L) :=
  isInvertible_normInvertible f N L (hasTrivializingTargetCover_of_isFinite_of_isInvertible f L hL)

/-- The norm of a section `s` of `L^m`, for `f` finite with a norm on functions: a section of the
`m`-th power of the norm of `L`, which does not vanish at `y` if and only if `s` does not vanish on
the fibre of `y`. -/
theorem exists_norm_section (f : X ⟶ Y) [IsFinite f] {d : ℕ} (N : MorphismNorm f d) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hNL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N.toMorphismNormMap L))
    (m : ℕ) (s : (tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)).sections) :
    ∃ t : (@tensorPowerModule' Y.toRingedSpace
        (normInvertible f N.toMorphismNormMap L) hNL (m : ℤ)).sections,
      ∀ y : Y, y ∈ nonvanishingLocus (X := Y.toRingedSpace) _ t ↔
        ∀ x : X, f.base x = y → x ∈ nonvanishingLocus (X := X.toRingedSpace) _ s := by
  classical
  let O := _root_.SheafOfModules.unit (structureSheafRing X.toRingedSpace)
  let P := tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)
  have hO : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property O :=
    Stacks.SheafOfModules.isInvertible_unit X.presheaf (structureSheafRing X.toRingedSpace).property
  have hone : ∀ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace) O
      (unitSections X.toRingedSpace) :=
    fun x => (nonvanishingLocus_unitSections X.toRingedSpace).ge (Set.mem_univ x)
  have hP' : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P :=
    tensorPower_isInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L (m : ℤ)
  have hP : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P := inferInstance
  obtain ⟨σ, hσ⟩ : ∃ σ : O ⟶ P,
      _root_.SheafOfModules.sectionsMap σ (unitSections X.toRingedSpace) = s :=
    ⟨_, sectionsMap_unitHomEquiv_symm_unitSections _ s⟩
  have hXs := nonvanishingLocus_sectionsMap_eq_setOf_not_zeroAt O P σ
    (unitSections X.toRingedSpace) hone
  rw [hσ] at hXs
  have hNO := isInvertible_normInvertible_finite f N.toMorphismNormMap O hO
  have hNP := isInvertible_normInvertible_finite f N.toMorphismNormMap P hP
  let g := normGenerator f N.toMorphismNormMap O
    (hasTrivializingTargetCover_of_isFinite_of_isInvertible f _ hO) ⊤
    (generatorSectionsOfNonvanishing _ (unitSections X.toRingedSpace) hone _)
  have hg : ∀ y : Y, y ∈ nonvanishingLocus (X := Y.toRingedSpace)
      (normInvertible f N.toMorphismNormMap O) (sectionsOfTop _ g.val) :=
    fun y => (nonvanishingLocus_sectionsOfTop_generator _ g).ge (Set.mem_univ y)
  let ψ := normMap f N O P σ
  have hYt := nonvanishingLocus_sectionsMap_eq_setOf_not_zeroAt
    (normInvertible f N.toMorphismNormMap O) (normInvertible f N.toMorphismNormMap P) ψ
    (sectionsOfTop _ g.val) hg
  obtain ⟨e⟩ := nonempty_normInvertible_tensorPowerModule'_iso f N L hNL m
  refine ⟨_root_.SheafOfModules.sectionsMap e.hom
    (_root_.SheafOfModules.sectionsMap ψ (sectionsOfTop _ g.val)), fun y => ?_⟩
  rw [Set.ext_iff.1 (nonvanishingLocus_sectionsMap Y.toRingedSpace e
      (_root_.SheafOfModules.sectionsMap ψ (sectionsOfTop _ g.val))) y,
    Set.ext_iff.1 hYt y, Set.mem_ofPred_eq, normMap_zeroAt_iff f N _ _ σ y]
  exact ⟨fun h x hx => (Set.ext_iff.1 hXs x).2 fun hz => h ⟨x, hx, hz⟩,
    fun h hex => hex.elim fun x hx => (Set.ext_iff.1 hXs x).1 (h x hx.1) hx.2⟩

/-- Let `f : X ⟶ Y` be a finite morphism with a norm of degree `d ≥ 1` on functions. The norm of an
ample invertible module on `X` is an ample invertible module on `Y`. -/
theorem isAmple_normInvertible (f : X ⟶ Y) [IsFinite f] {d : ℕ} (hd : 1 ≤ d) (N : MorphismNorm f d)
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    ∃ hM : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property (normInvertible f N.toMorphismNormMap L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple Y (normInvertible f N.toMorphismNormMap L) hM := by
  have hsurj := surjective_of_morphismNorm f hd N
  have hNL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N.toMorphismNormMap L) :=
    (isInvertible_iff_algebraicGeometry _ _ _).1
      (isInvertible_normInvertible_finite f N.toMorphismNormMap L
        ((isInvertible_iff_algebraicGeometry _ _ L).2 ‹_›))
  refine ⟨hNL, ?_⟩
  have hcX : CompactSpace X := hL.compactSpace
  have hcpt : CompactSpace Y := ⟨hsurj.range_eq ▸ isCompact_range f.continuous⟩
  refine (AlgebraicGeometry.Scheme.Modules.isAmple_iff Y _).2 ⟨hcpt, fun y => ?_⟩
  obtain ⟨V, hVaff, hyV, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := (⊤ : Y.Opens))
      (Opens.mem_top y)
  have hEW : (f.base ⁻¹' {y}) ⊆ ((f ⁻¹ᵁ V : X.Opens) : Set X) := by
    rintro x (rfl : f.base x = y)
    exact hyV
  obtain ⟨m, hm, s, -, hsE, hsW⟩ :=
    exists_sections_finite_subset_nonvanishingOpen_le_of_isAmple L hL
      (f.finite_preimage_singleton y) (f ⁻¹ᵁ V) hEW
  obtain ⟨t, ht⟩ := exists_norm_section f N L hNL m s
  refine ⟨m, hm, t, (ht y).2 fun x hx => hsE hx, ?_⟩
  refine AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_of_le _ _ V hVaff ?_
  intro y' hy'
  obtain ⟨x, rfl⟩ := hsurj y'
  exact hsW ((ht _).1 hy' x rfl)

/-- vuys5SNs2eQ-19516 (5:25:16) [prop] (norm) Let `f : X ⟶ Y` be a finite locally free morphism of
constant rank `d > 0`. The norm relative to `f` of an ample invertible module on `X` is an ample
invertible module on `Y`. The inverse image is `prop_19516`. -/
@[buffalo "vuys5SNs2eQ-19516"]
theorem prop_19516_norm (f : X ⟶ Y) (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d]
    (hd : 0 < d) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    ∃ hM : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property
        (normInvertible f
          (Stacks.Norm.finiteLocallyFreeNormOfRank f d hd).val.toMorphismNormMap L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple Y _ hM := by
  have : IsFinite f :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f d)).1
  exact isAmple_normInvertible f hd _ L hL

end Buffalo.AG.Part09
