/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03v
public import Buffalo.AlgebraicGeometry.GroupesPart03z
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.RegularSmooth
public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (y): geometric regularity and smoothness

Entries `3ULFIl_2Wis-9541`, `-10920`, `-10989`, `-11054`, `-11314` and `-13091` of
`docs/buffalo-groupes/index.tex`. `X` is locally of finite type over a field `k`.

## Main results

* `geomRegularAt_iff_smooth`: geometric regularity at a point is smoothness at the point.
* `geomRegularAt_of_separable`, `geomRegularAt_iff_etale_affineSpace`: regular points with separable
  residue field, and the Jacobian criterion.
* `smooth_iff_geomRegular`, `isSmoothGR_iff`: smooth means geometrically regular.
* `grp_smooth_tfae`: for a group scheme locally of finite type, geometrically reduced, geometrically
  normal and smooth are equivalent.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- `X` is geometrically regular at `x`: for every finite purely inseparable extension `K` of `k`,
the local rings of `X_K` at the points over `x` are regular. -/
def GeomRegularAt (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K]
    (z : (pullback f (str k K) : Scheme.{u})), pullback.fst f (str k K) z = x →
      IsRegularLocalRing ((pullback f (str k K) : Scheme.{u}).presheaf.stalk z)

theorem geomRegular_iff_forall (f : X ⟶ Spec (.of k)) :
    GeomRegular f ↔ ∀ x, GeomRegularAt f x :=
  ⟨fun h _ K _ _ _ _ z _ ↦ h K z, fun h K _ _ _ _ z ↦ h _ K z rfl⟩

/-- 3ULFIl_2Wis-10920 (3:02:00) [def] **The equivalent forms of geometric regularity at a point**:
finite purely inseparable extensions, finitely generated extensions. -/
@[buffalo "3ULFIl_2Wis-10920"]
theorem geomRegularAt_iff [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) (x : X) :
    GeomRegularAt f x ↔ ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
      (z : (pullback f (str k K) : Scheme.{u})), pullback.fst f (str k K) z = x →
        IsRegularLocalRing ((pullback f (str k K) : Scheme.{u}).presheaf.stalk z) :=
  ((geometricallyRegularAt_tfae k X f x).out 1 2).symm

/-- 3ULFIl_2Wis-11314 (3:08:34) [def] **For `X` locally of finite type, geometric regularity at `x`
is smoothness at `x`.** -/
@[buffalo "3ULFIl_2Wis-11314"]
theorem geomRegularAt_iff_smooth (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    GeomRegularAt f x ↔ ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  refine ((geometricallyRegularAt_tfae k X f x).out 1 2).symm.trans
    ((isGeometricallyRegularAt_iff_smoothAt f x).trans
      (exists_congr fun U ↦ and_congr_right fun _ ↦ smooth_resLE_top_iff f U))

/-- 3ULFIl_2Wis-10989 (3:03:09) [prop] **If `X` is locally of finite type over `k` and regular at
`x`, with residue field separable over `k`, then `X` is geometrically regular at `x`.** -/
@[buffalo "3ULFIl_2Wis-10989"]
theorem geomRegularAt_of_separable (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (h : IsRegularLocalRing (X.presheaf.stalk x))
    (hs : letI := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
      Algebra.IsTranscendentalSeparable k (X.residueField x)) : GeomRegularAt f x :=
  (geomRegularAt_iff_smooth f x).2 (smooth_near_of_separable f x h hs)

/-- 3ULFIl_2Wis-11054 (3:04:14) [thm] **Jacobian criterion**: `X`, locally of finite type over `k`,
is geometrically regular at `x` iff an open neighbourhood of `x` is étale over an affine space. -/
@[buffalo "3ULFIl_2Wis-11054"]
theorem geomRegularAt_iff_etale_affineSpace (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    GeomRegularAt f x ↔
      ∃ (n : ℕ) (U : X.Opens) (π : U.toScheme ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))),
        x ∈ U ∧ Etale π ∧ π ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = U.ι ≫ f :=
  (geomRegularAt_iff_smooth f x).trans (smooth_near_iff_etale_affineSpace f x)

/-- 3ULFIl_2Wis-9541 (2:39:01) [def] **`X` is smooth over `k` iff it is geometrically regular** (`X`
locally of finite type). -/
@[buffalo "3ULFIl_2Wis-9541"]
theorem smooth_iff_geomRegular (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ GeomRegular f := by
  rw [geomRegular_iff_forall]
  constructor
  · intro h x
    exact (geomRegularAt_iff_smooth f x).2 ⟨⊤, trivial, inferInstance⟩
  · intro h
    choose U hU hs using fun x ↦ (geomRegularAt_iff_smooth f x).1 (h x)
    have : IsZariskiLocalAtSource (@Smooth.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) U ?_).2 hs
    exact top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩

theorem locallyEssFiniteType_of_finiteType (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    LocallyEssFiniteType f := fun x ↦ by
  obtain ⟨c, hc⟩ := exists_chart f x
  have h : LocallyOfFiniteType (str k c.A) := by
    rw [str, ← c.comp]
    infer_instance
  have h1 : (algebraMap k c.A).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h
  have : Algebra.FiniteType k c.A := RingHom.finiteType_algebraMap.1 h1
  exact ⟨c, hc, inferInstance⟩

/-- 3ULFIl_2Wis-9541 (2:39:01) [def] The two definitions of smoothness agree: a scheme locally of
finite type over `k` is smooth iff all its base changes to fields are regular. -/
@[buffalo "3ULFIl_2Wis-9541"]
theorem isSmoothGR_iff (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsSmoothGR f ↔ Smooth f := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  constructor
  · exact fun h ↦ (smooth_iff_geomRegular f).2 fun K _ _ _ _ ↦
      pullback_of_geometrically h.2 K (str k K)
  · intro h
    refine ⟨inferInstance, fun K _ y Z fst snd hZ ↦ ?_⟩
    have hs : Smooth snd := MorphismProperty.of_isPullback hZ h
    have := LocallyOfFiniteType.isLocallyNoetherian snd
    have h1 : ∀ (F : Type u) [Field F] [Algebra K F] [Algebra.EssFiniteType K F],
        IsRegularScheme (pullback snd (str K F)) :=
      ((isRegular_tfae snd).out 3 2).1 ((smooth_iff_geomRegular snd).1 hs)
    have h2 : str K K = 𝟙 _ := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      exact Spec.map_id _
    intro z
    let e : (pullback snd (str K K) : Scheme.{u}) ⟶ Z := pullback.fst snd (str K K)
    have : IsIso e := by
      have : IsIso (str K K) := h2 ▸ inferInstance
      infer_instance
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ringInvariant_regular _ _ (asIso (e.stalkMap w)).commRingCatIsoToRingEquiv.symm (h1 K w)

/-! ## Group schemes -/

theorem isNormalScheme_of_isRegular [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (h : IsRegularScheme X) :
    IsNormalScheme X := fun x ↦ by
  obtain ⟨c, p, rfl⟩ := exists_chart f x
  have := c.isRegularRing h
  let q : PrimeSpectrum c.A := p
  exact (stalk_iff ringInvariant_normal c.i q).2 (main_theorem0567 c.A q.asIdeal)

/-- 3ULFIl_2Wis-13091 (3:38:11) [prop] **For a group scheme locally of finite type over `k`,
geometrically reduced, geometrically normal and smooth are equivalent.** -/
@[buffalo "3ULFIl_2Wis-13091"]
theorem grp_smooth_tfae (f : X ⟶ Spec (.of k)) [GrpObj (Over.mk f)] [LocallyOfFiniteType f] :
    List.TFAE [GeometricallyReduced f, GeomNormal f, Smooth f] := by
  tfae_have 1 → 3 := fun _ ↦ smooth_of_grpObj f
  tfae_have 3 → 2 := fun h K _ _ _ _ ↦ by
    have : LocallyOfFiniteType (pullback.snd f (str k K)) := inferInstance
    have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (str k K))
    exact isNormalScheme_of_isRegular (pullback.snd f (str k K)) ((smooth_iff_geomRegular f).1 h K)
  tfae_have 2 → 1 := fun h ↦ by
    refine ⟨fun K _ y Z fst snd hZ ↦ ?_⟩
    let φ : CommRingCat.of k ⟶ CommRingCat.of K := Spec.preimage y
    let : Algebra k K := φ.hom.toAlgebra
    have hy : y = str k K := (Spec.map_preimage y).symm
    have hZ' : IsPullback fst snd f (str k K) := by rw [← hy]; exact hZ
    have h1 : ∀ (K : Type u) [Field K] [Algebra k K], IsNormalScheme (pullback f (str k K)) :=
      ((isNormal_tfae f (AlgebraicClosure k)).out 4 2).1 h
    have : IsReduced (pullback f (str k K)) := by
      have (z : (pullback f (str k K) : Scheme.{u})) :
          _root_.IsReduced ((pullback f (str k K) : Scheme.{u}).presheaf.stalk z) := by
        have := (h1 K z).1
        infer_instance
      exact isReduced_of_isReduced_stalk _
    exact isReduced_of_isOpenImmersion hZ'.isoPullback.hom
  tfae_finish

end Buffalo.Groupes.Part03
