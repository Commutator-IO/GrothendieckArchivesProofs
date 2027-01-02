/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03v
import Mathlib
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (x): geometric normality, products and perfect fields

Entry `3ULFIl_2Wis-13011` of `docs/buffalo-groupes/index.tex`; base change and the implication from
geometric normality to normality are in the file `GroupesPart03b`.

## Main results

* `geometricallyNormal_iff`: the two definitions of geometric normality agree.
* `geometricallyNormal_pullback`: products of geometrically normal schemes are geometrically normal.
* `perfectField_iff_forall_geometricallyNormal`: a field is perfect iff all the normal schemes over
  it are geometrically normal.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem isNormalScheme_of_iso (e : X ≅ Y) (h : IsNormalScheme X) : IsNormalScheme Y := fun y ↦
  ringInvariant_normal _ _ (asIso (e.inv.stalkMap y)).commRingCatIsoToRingEquiv (h (e.inv y))

/-- Geometric normality, tested on all the extensions of `k` or on the finite purely inseparable
ones. -/
theorem geometricallyNormal_iff (f : X ⟶ Spec (.of k)) : GeometricallyNormal f ↔ GeomNormal f := by
  constructor
  · exact fun h K _ _ _ _ ↦ pullback_of_geometrically h K (str k K)
  · intro h K _ y Z fst snd hZ
    let : Algebra k K := (Spec.preimage y).hom.toAlgebra
    have hy : y = str k K := (Spec.map_preimage y).symm
    have hZ' : IsPullback fst snd f (str k K) := by rw [← hy]; exact hZ
    have h1 : ∀ (K : Type u) [Field K] [Algebra k K], IsNormalScheme (pullback f (str k K)) :=
      ((isNormal_tfae f (AlgebraicClosure k)).out 4 2).1 h
    exact isNormalScheme_of_iso hZ'.isoPullback.symm (h1 K)

/-- 3ULFIl_2Wis-13011 (3:36:51) [prop] **The product of two geometrically normal schemes is
geometrically normal.** -/
@[buffalo "3ULFIl_2Wis-13011"]
theorem geometricallyNormal_pullback {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    (hf : GeometricallyNormal f) (hg : GeometricallyNormal g) :
    GeometricallyNormal (pullback.snd f g ≫ g) :=
  (geometricallyNormal_iff _).2 fun K _ _ _ _ ↦
    isNormalScheme_of_iso (pullbackAssoc f g g (str k K)).symm
      (((geometricallyNormal_iff f).1 hf).pullback ((geometricallyNormal_iff g).1 hg K))

theorem isReduced_of_isNormalRing {A : Type u} [CommRing A] (h : IsNormalRing A) :
    _root_.IsReduced A := by
  refine isReduced_ofLocalizationMaximal A fun p _ ↦ ?_
  have := (h p).1
  infer_instance

/-- 3ULFIl_2Wis-13011 (3:36:51) [prop] **A field `k` is perfect iff every normal `k`-scheme is
geometrically normal.** -/
@[buffalo "3ULFIl_2Wis-13011"]
theorem perfectField_iff_forall_geometricallyNormal : PerfectField k ↔
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), IsNormalScheme X → GeometricallyNormal f := by
  refine ⟨fun _ X f hX ↦ (geometricallyNormal_iff f).2 fun K _ _ _ _ ↦
    isNormal_pullback_of_perfectField hX (isNormalScheme_spec (isNormalRing_field K)),
    fun h ↦ ⟨fun {f} hf ↦ ?_⟩⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have h0 := (geometricallyNormal_iff _).1
    (h _ (str k (AdjoinRoot f)) (isNormalScheme_spec (isNormalRing_field _)))
  have h1 : IsNormalRing (AlgebraicClosure k ⊗[k] AdjoinRoot f) :=
    isNormalRing_of_baseChange (((isNormal_tfae _ (AlgebraicClosure k)).out 4 3).1 h0)
      (Chart.self (AdjoinRoot f))
  have : Algebra.IsGeometricallyReduced k (AdjoinRoot f) :=
    (Algebra.isGeometricallyReduced_field_iff k _).2 (isReduced_of_isNormalRing h1)
  have h2 : Algebra.IsTranscendentalSeparable k (AdjoinRoot f) :=
    ((field_tfae k (AdjoinRoot f)).out 3 2).1 this
  have h3 : Algebra.IsSeparable k (AdjoinRoot f) :=
    (Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic k _).2 ⟨h2, inferInstance⟩
  have h4 := h3.isSeparable k (AdjoinRoot.root f)
  rw [IsSeparable, AdjoinRoot.minpoly_root hf.ne_zero] at h4
  exact h4.of_mul_left

end Buffalo.Groupes.Part03
