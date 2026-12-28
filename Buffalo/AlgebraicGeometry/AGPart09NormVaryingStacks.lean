/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09NormStacks
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: the norm of an ample sheaf, varying rank

Let `f : X ⟶ Y` be a finite locally free surjective morphism, whose rank may vary on `Y`, and `L`
an ample invertible module on `X`. The norm of `L` is an ample invertible module on `Y`.

## Main results

* `Buffalo.AG.Part09.normMapIso`: isomorphic modules have isomorphic norms.
* `Buffalo.AG.Part09.normTensorIso`: the norm of a tensor product is the tensor product of the
  norms.
* `Buffalo.AG.Part09.isAmple_normInvertible_of_surjective`: for a finite surjective morphism with
  a norm on functions, the norm of an ample module is ample.
* `Buffalo.AG.Part09.prop_19516_norm_surjective`: the case of a finite locally free surjective
  morphism.

## Implementation notes

`AGPart09NormStacks` treats a norm of constant degree `d > 0`. The degree is used there for two
things only: the surjectivity of `f`, and the additivity of the norm, which the Stacks library
states for a norm of constant degree. We prove the additivity for every multiplicative norm map, by
the method of the library (Stacks tag 0BCY): two modules with generators over the members of one
covering, and the same transition units, are isomorphic.

Surjectivity cannot be left out: over the open and closed part of `Y` where the rank is zero the
norm of `L` is the structure sheaf, which is ample only if that part is quasi-affine.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (5:25:16)
* [EGA II] 6.5, 6.6.1
* Stacks Project, tags 0BD0, 0BCY, 0BCZ, 0BD2
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules Stacks.SheafOfModules.Invertible Stacks.Divisors
open Stacks.SheafOfModules.TensorStalkRingedSpace
open Stacks.Norm (MorphismNormMap)

universe u

namespace Buffalo.AG.Part09

variable {X Y : Scheme.{u}}

/-- The tensor product of two modules on a scheme, in the form used by the library for norms. -/
noncomputable abbrev tensModule (X : Scheme.{u}) (L M : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj M

/-- The transition unit of a generator with itself is `1`. -/
theorem generatorRatioUnit_self_eq_one (Z : Scheme.{u}) (P : Z.Modules) (A : Z.Opens)
    (s : GeneratorSections Z.toRingedSpace P A) :
    generatorRatioUnit (X := Z.toRingedSpace) P A s s = 1 :=
  generatorRatioUnit_eq (X := Z.toRingedSpace) P A s s 1 (one_smul _ _).symm

/-- The transition unit of the norms of two generators, on a smaller open, is the norm of the
transition unit of the two generators. -/
theorem generatorRatioUnit_restrict_normGenerator (f : X ⟶ Y) (N : MorphismNormMap f)
    (K : X.Modules) (hK : HasTrivializingTargetCover f K) {A U V : Y.Opens} (hU : A ≤ U)
    (hV : A ≤ V) (s : GeneratorSections X.toRingedSpace K (f ⁻¹ᵁ U))
    (t : GeneratorSections X.toRingedSpace K (f ⁻¹ᵁ V)) :
    generatorRatioUnit (X := Y.toRingedSpace) (normInvertible f N K) A
        (generatorRestrict (X := Y.toRingedSpace) _ hU (normGenerator f N K hK U s))
        (generatorRestrict (X := Y.toRingedSpace) _ hV (normGenerator f N K hK V t)) =
      normUnitsMap f N A (generatorRatioUnit (X := X.toRingedSpace) K (f ⁻¹ᵁ A)
        (generatorRestrict (X := X.toRingedSpace) K ((Opens.map f.base).map (homOfLE hU)).le s)
        (generatorRestrict (X := X.toRingedSpace) K
          ((Opens.map f.base).map (homOfLE hV)).le t)) := by
  have h₁ : generatorRestrict (X := Y.toRingedSpace) _ hU (normGenerator f N K hK U s) = _ :=
    (Subtype.ext (normGenerator_restrict f N K hK hU s)).symm
  have h₂ : generatorRestrict (X := Y.toRingedSpace) _ hV (normGenerator f N K hK V t) = _ :=
    (Subtype.ext (normGenerator_restrict f N K hK hV t)).symm
  exact (congrArg₂ (generatorRatioUnit (X := Y.toRingedSpace) _ A) h₁ h₂).trans
    (generatorRatioUnit_normGenerator f N K hK A _ _)

/-- Isomorphic modules have isomorphic norms. -/
noncomputable def normMapIso (f : X ⟶ Y) (N : MorphismNormMap f) {L M : X.Modules} (e : L ≅ M)
    (hL : HasTrivializingTargetCover f L) (hM : HasTrivializingTargetCover f M) :
    normInvertible f N L ≅ normInvertible f N M :=
  isoOfChartGenerators (X := Y.toRingedSpace) (ι := NormChart f L) (U := fun c => c.val)
    (normInvertible f N L) (normInvertible f N M)
    (fun c => normGenerator f N L hL c.val (normChartSourceGenerator f L c))
    (fun c => normGenerator f N M hM c.val
      (generatorMapIso (X := X.toRingedSpace) e _ (normChartSourceGenerator f L c)))
    (fun i j A hi hj => by
      refine (generatorRatioUnit_restrict_normGenerator f N M hM hj hi _ _).trans
        (Eq.trans (congrArg (normUnitsMap f N A) ?_)
          (generatorRatioUnit_restrict_normGenerator f N L hL hj hi _ _).symm)
      refine (congrArg₂ (generatorRatioUnit (X := X.toRingedSpace) M (f ⁻¹ᵁ A))
        (generatorMapIso_restrict (X := X.toRingedSpace) e _ _).symm
        (generatorMapIso_restrict (X := X.toRingedSpace) e _ _).symm).trans ?_
      exact generatorRatioUnit_mapIso (X := X.toRingedSpace) e _ _ _)
    (normChart_cover hL)

/-- The norm of a tensor product is the tensor product of the norms, for every multiplicative norm
map on functions. -/
noncomputable def normTensorIso (f : X ⟶ Y) (N : MorphismNormMap f) {L M : X.Modules}
    (hL : HasTrivializingTargetCover f L) (hM : HasTrivializingTargetCover f M)
    (hLM : HasTrivializingTargetCover f (tensModule X L M)) :
    normInvertible f N (tensModule X L M) ≅
      tensModule Y (normInvertible f N L) (normInvertible f N M) :=
  isoOfChartGenerators (X := Y.toRingedSpace) (ι := NormChart f L × NormChart f M)
    (U := fun c => c.1.val ⊓ c.2.val) _ _
    (fun c => normGenerator f N (tensModule X L M) hLM (c.1.val ⊓ c.2.val)
      (tmulGenerator (X := X.toRingedSpace)
        (normChartGeneratorOver f L c.1 (c.1.val ⊓ c.2.val) inf_le_left)
        (normChartGeneratorOver f M c.2 (c.1.val ⊓ c.2.val) inf_le_right)))
    (fun c => tmulGenerator (X := Y.toRingedSpace)
      (normGenerator f N L hL (c.1.val ⊓ c.2.val)
        (normChartGeneratorOver f L c.1 (c.1.val ⊓ c.2.val) inf_le_left))
      (normGenerator f N M hM (c.1.val ⊓ c.2.val)
        (normChartGeneratorOver f M c.2 (c.1.val ⊓ c.2.val) inf_le_right)))
    (fun i j A hi hj => by
      refine Eq.trans ?_
        (generatorRatioUnit_restrict_normGenerator f N (tensModule X L M) hLM hj hi _ _).symm
      refine (congrArg₂ (generatorRatioUnit (X := Y.toRingedSpace) _ A)
        (tmulGenerator_restrict (X := Y.toRingedSpace) _ _ hj)
        (tmulGenerator_restrict (X := Y.toRingedSpace) _ _ hi)).trans ?_
      refine (generatorRatioUnit_tmulGenerator (X := Y.toRingedSpace) _ _ _ _).trans ?_
      refine (congrArg₂ (fun y z : (Γ(Y, A))ˣ => y * z)
        (generatorRatioUnit_restrict_normGenerator f N L hL hj hi _ _)
        (generatorRatioUnit_restrict_normGenerator f N M hM hj hi _ _)).trans ?_
      refine (map_mul (normUnitsMap f N A) _ _).symm.trans (congrArg (normUnitsMap f N A) ?_)
      refine (generatorRatioUnit_tmulGenerator (X := X.toRingedSpace) _ _ _ _).symm.trans ?_
      exact (congrArg₂ (generatorRatioUnit (X := X.toRingedSpace) _ (f ⁻¹ᵁ A))
        (tmulGenerator_restrict (X := X.toRingedSpace) _ _ _)
        (tmulGenerator_restrict (X := X.toRingedSpace) _ _ _)).symm)
    (by
      intro y _
      obtain ⟨U₁, hy₁, e₁⟩ := hL y
      obtain ⟨U₂, hy₂, e₂⟩ := hM y
      exact Opens.mem_iSup.mpr ⟨(⟨U₁, e₁⟩, ⟨U₂, e₂⟩), ⟨hy₁, hy₂⟩⟩)

/-- The nowhere vanishing global section of the structure sheaf, as a generator over an open. -/
noncomputable def unitGenerator (Z : Scheme.{u}) (A : Z.Opens) :
    GeneratorSections Z.toRingedSpace
      (_root_.SheafOfModules.unit (structureSheafRing Z.toRingedSpace)) A :=
  generatorSectionsOfNonvanishing _ (unitSections Z.toRingedSpace)
    (fun x => (nonvanishingLocus_unitSections Z.toRingedSpace).ge (Set.mem_univ x)) _

/-- The norm of the structure sheaf is the structure sheaf. -/
noncomputable def normUnitIso (f : X ⟶ Y) (N : MorphismNormMap f)
    (hO : HasTrivializingTargetCover f
      (_root_.SheafOfModules.unit (structureSheafRing X.toRingedSpace))) :
    normInvertible f N (_root_.SheafOfModules.unit (structureSheafRing X.toRingedSpace)) ≅
      _root_.SheafOfModules.unit (structureSheafRing Y.toRingedSpace) :=
  isoOfChartGenerators (X := Y.toRingedSpace) (ι := PUnit.{u + 1}) (U := fun _ => (⊤ : Y.Opens))
    _ _ (fun _ => normGenerator f N _ hO ⊤ (unitGenerator X (f ⁻¹ᵁ ⊤)))
    (fun _ => unitGenerator Y ⊤)
    (fun _ _ A _ _ => (generatorRatioUnit_self_eq_one Y _ A _).trans
      (generatorRatioUnit_self_eq_one Y _ A _).symm)
    (fun _ _ => Opens.mem_iSup.mpr ⟨PUnit.unit, trivial⟩)

/-- The norm of the `m`-th power of `L` is the `m`-th power of the norm of `L`, for every
multiplicative norm map on functions. -/
theorem nonempty_norm_pow_iso (f : X ⟶ Y) [IsFinite f] (N : MorphismNormMap f) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hNL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N L)) (m : ℕ) :
    Nonempty (normInvertible f N (tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)) ≅
      @tensorPowerModule' Y.toRingedSpace (normInvertible f N L) hNL (m : ℤ)) := by
  have cov : ∀ M : X.Modules, Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property M → HasTrivializingTargetCover f M :=
    fun M hM => hasTrivializingTargetCover_of_isFinite_of_isInvertible f M hM
  have hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    (isInvertible_iff_algebraicGeometry _ _ L).2 ‹_›
  have hNL' : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N L) :=
    (isInvertible_iff_algebraicGeometry _ _ _).2 hNL
  induction m with
  | zero =>
    exact ⟨normUnitIso f N (cov _ (Stacks.SheafOfModules.isInvertible_unit X.presheaf
      (structureSheafRing X.toRingedSpace).property))⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    have hpow : Stacks.SheafOfModules.IsInvertible X.presheaf
        (structureSheafRing X.toRingedSpace).property
        (tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)) := inferInstance
    have hpow' : Stacks.SheafOfModules.IsInvertible X.presheaf
        (structureSheafRing X.toRingedSpace).property
        (tensorPowerModule' (X := X.toRingedSpace) L ((m + 1 : ℕ) : ℤ)) := inferInstance
    have htens := isInvertible_tensorSheaf X.presheaf (structureSheafRing X.toRingedSpace).property
      (tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)) L
    let a : _ ≅ tensorPowerModule' (X := X.toRingedSpace) L ((m + 1 : ℕ) : ℤ) :=
      tensorPowerSuccIso X.presheaf (structureSheafRing X.toRingedSpace).property L (m : ℤ) ≪≫
        eqToIso (congrArg (tensorPower X.presheaf (structureSheafRing X.toRingedSpace).property L)
          (Nat.cast_succ m).symm)
    let b : _ ≅ @tensorPowerModule' Y.toRingedSpace (normInvertible f N L) hNL ((m + 1 : ℕ) : ℤ) :=
      tensorPowerSuccIso Y.presheaf (structureSheafRing Y.toRingedSpace).property
          (normInvertible f N L) (m : ℤ) ≪≫
        eqToIso (congrArg (tensorPower Y.presheaf (structureSheafRing Y.toRingedSpace).property
          (normInvertible f N L)) (Nat.cast_succ m).symm)
    exact ⟨normMapIso f N a.symm (cov _ hpow') (cov _ htens) ≪≫
      normTensorIso f N (cov _ hpow) (cov _ hL) (cov _ htens) ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).mapIso e).app _ ≪≫ b⟩

/-- The norm of a section `s` of `L^m`, for `f` finite with a multiplicative norm map on functions:
a section of the `m`-th power of the norm of `L`, which does not vanish at `y` if and only if `s`
does not vanish on the fibre of `y`. -/
theorem exists_norm_section_of_normMap (f : X ⟶ Y) [IsFinite f] (N : MorphismNormMap f)
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hNL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N L))
    (m : ℕ) (s : (tensorPowerModule' (X := X.toRingedSpace) L (m : ℤ)).sections) :
    ∃ t : (@tensorPowerModule' Y.toRingedSpace (normInvertible f N L) hNL (m : ℤ)).sections,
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
  have hP : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P := inferInstance
  have cO := hasTrivializingTargetCover_of_isFinite_of_isInvertible f O hO
  have cP := hasTrivializingTargetCover_of_isFinite_of_isInvertible f P hP
  obtain ⟨σ, hσ⟩ : ∃ σ : O ⟶ P,
      _root_.SheafOfModules.sectionsMap σ (unitSections X.toRingedSpace) = s :=
    ⟨_, sectionsMap_unitHomEquiv_symm_unitSections _ s⟩
  have hXs := nonvanishingLocus_sectionsMap_eq_setOf_not_zeroAt O P σ
    (unitSections X.toRingedSpace) hone
  rw [hσ] at hXs
  have hNO := isInvertible_normInvertible_finite f N O hO
  have hNP := isInvertible_normInvertible_finite f N P hP
  let g := normGenerator f N O cO ⊤ (unitGenerator X (f ⁻¹ᵁ ⊤))
  have hg : ∀ y : Y, y ∈ nonvanishingLocus (X := Y.toRingedSpace)
      (normInvertible f N O) (sectionsOfTop _ g.val) :=
    fun y => (nonvanishingLocus_sectionsOfTop_generator _ g).ge (Set.mem_univ y)
  let ψ := normMapOfCover f N O P cO cP σ
  have hYt := nonvanishingLocus_sectionsMap_eq_setOf_not_zeroAt
    (normInvertible f N O) (normInvertible f N P) ψ (sectionsOfTop _ g.val) hg
  obtain ⟨e⟩ := nonempty_norm_pow_iso f N L hNL m
  refine ⟨_root_.SheafOfModules.sectionsMap e.hom
    (_root_.SheafOfModules.sectionsMap ψ (sectionsOfTop _ g.val)), fun y => ?_⟩
  rw [Set.ext_iff.1 (nonvanishingLocus_sectionsMap Y.toRingedSpace e
      (_root_.SheafOfModules.sectionsMap ψ (sectionsOfTop _ g.val))) y,
    Set.ext_iff.1 hYt y, Set.mem_ofPred_eq, normMapOfCover_zeroAt_iff f N _ _ cO cP σ y]
  exact ⟨fun h x hx => (Set.ext_iff.1 hXs x).2 fun hz => h ⟨x, hx, hz⟩,
    fun h hex => hex.elim fun x hx => (Set.ext_iff.1 hXs x).1 (h x hx.1) hx.2⟩

/-- Let `f : X ⟶ Y` be a finite surjective morphism with a multiplicative norm map on functions.
The norm of an ample invertible module on `X` is an ample invertible module on `Y`. -/
theorem isAmple_normInvertible_of_surjective (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (N : MorphismNormMap f) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    ∃ hM : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property (normInvertible f N L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple Y (normInvertible f N L) hM := by
  have hsurj : Function.Surjective f.base := f.surjective
  have hNL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property (normInvertible f N L) :=
    (isInvertible_iff_algebraicGeometry _ _ _).1
      (isInvertible_normInvertible_finite f N L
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
  obtain ⟨t, ht⟩ := exists_norm_section_of_normMap f N L hNL m s
  refine ⟨m, hm, t, (ht y).2 fun x hx => hsE hx, ?_⟩
  refine AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_of_le _ _ V hVaff ?_
  intro y' hy'
  obtain ⟨x, rfl⟩ := hsurj y'
  exact hsW ((ht _).1 hy' x rfl)

/-- vuys5SNs2eQ-19516 (5:25:16) [prop] (norm, varying rank) Let `f : X ⟶ Y` be a finite locally
free surjective morphism. The rank of `f` may vary on `Y`. The norm relative to `f` of an ample
invertible module on `X` is an ample invertible module on `Y`. -/
@[buffalo "vuys5SNs2eQ-19516"]
theorem prop_19516_norm_surjective (f : X ⟶ Y) [Stacks.Morphisms.IsFiniteLocallyFree f]
    [Surjective f] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    ∃ hM : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing Y.toRingedSpace).property
        (normInvertible f (Stacks.Norm.finiteLocallyFreeNorm f).toMorphismNormMap L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple Y _ hM := by
  have : IsFinite f :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp
      inferInstance).1
  exact isAmple_normInvertible_of_surjective f _ L hL

end Buffalo.AG.Part09
