/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03v
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (p): geometric regularity, products and descent

Entry `3ULFIl_2Wis-10525` of `docs/buffalo-groupes/index.tex`, for schemes over a field `k`.

## Main results

* `geomRegular_pullback`: the product of two geometrically regular schemes, one of them locally
  essentially of finite type, is geometrically regular.
* `isRegularScheme_of_flat`: regularity descends along flat surjective morphisms.
* `geomRegular_of_baseChange`: if `X_K` is geometrically regular over `K`, then `X` is geometrically
  regular over `k`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem isRegularScheme_of_iso (e : X ≅ Y) (h : IsRegularScheme X) : IsRegularScheme Y := fun y ↦
  ringInvariant_regular _ _ (asIso (e.inv.stalkMap y)).commRingCatIsoToRingEquiv (h (e.inv y))

theorem finiteType_str (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] :
    LocallyOfFiniteType (str k K) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- 3ULFIl_2Wis-10525 (2:55:25) [prop] **The product of two geometrically regular schemes, one of
them locally essentially of finite type, is geometrically regular.** -/
@[buffalo "3ULFIl_2Wis-10525"]
theorem geomRegular_pullback [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} (hf : GeomRegular f)
    (hX : LocallyEssFiniteType f) (hg : GeomRegular g) :
    GeomRegular (pullback.snd f g ≫ g) := fun K _ _ _ _ ↦ by
  have := finiteType_str (k := k) K
  have : LocallyOfFiniteType (pullback.fst g (str k K)) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g (str k K))
  exact isRegularScheme_of_iso (pullbackAssoc f g g (str k K)).symm
    (hf.pullback_of_essFiniteType hX (hg K))

/-- Regularity descends along flat surjective morphisms. -/
theorem isRegularScheme_of_flat [IsLocallyNoetherian Y] (h : X ⟶ Y) [Flat h] [Surjective h]
    (hX : IsRegularScheme X) : IsRegularScheme Y := fun y ↦ by
  obtain ⟨x, rfl⟩ := h.surjective y
  have h1 : (h.stalkMap x).hom.Flat := Flat.stalkMap h x
  have := hX x
  algebraize [(h.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (h x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (h.stalkMap x).hom)
  exact isRegularLocalRing_of_flat_descent _ (X.presheaf.stalk x)

theorem flat_surjective_str (F L : Type u) [Field F] [Field L] [Algebra F L] :
    Flat (str F L) ∧ Surjective (str F L) := by
  refine ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).2
    ((RingHom.flat_algebraMap_iff).2 inferInstance), ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, ?_⟩⟩⟩
  exact Subsingleton.elim _ _

/-- 3ULFIl_2Wis-10525 (2:55:25) [prop] **Geometric regularity descends along an extension `K` of the
base field**: if `X_K` is locally noetherian and geometrically regular over `K`, then `X` is
geometrically regular over `k`. -/
@[buffalo "3ULFIl_2Wis-10525"]
theorem geomRegular_of_baseChange [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] [IsLocallyNoetherian (pullback f (str k K))]
    (h : GeomRegular (pullback.snd f (str k K))) : GeomRegular f := fun F _ _ _ _ ↦ by
  have : Nontrivial (K ⊗[k] F) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] F)
  let L := (K ⊗[k] F) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite K L := inferInstance
  let := ((Ideal.Quotient.mkₐ k m).comp
    (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F)).toRingHom.toAlgebra
  have h1 : ∀ (E : Type u) [Field E] [Algebra K E] [Algebra.EssFiniteType K E],
      IsRegularScheme (pullback (pullback.snd f (str k K)) (str K E)) :=
    ((isRegular_tfae (pullback.snd f (str k K))).out 3 2).1 h
  have hc : str F L ≫ str k F = str K L ≫ str k K := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a
    change Ideal.Quotient.mk m (1 ⊗ₜ algebraMap k F a) = Ideal.Quotient.mk m (algebraMap k K a ⊗ₜ 1)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have h2 : IsRegularScheme (pullback f (str K L ≫ str k K)) :=
    isRegularScheme_of_iso (pullbackLeftPullbackSndIso f (str k K) (str K L)) (h1 L)
  rw [← hc] at h2
  have h3 := isRegularScheme_of_iso (pullbackLeftPullbackSndIso f (str k F) (str F L)).symm h2
  obtain ⟨_, _⟩ := flat_surjective_str F L
  have := finiteType_str (k := k) F
  have : LocallyOfFiniteType (pullback.fst f (str k F)) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (str k F))
  exact isRegularScheme_of_flat (pullback.fst (pullback.snd f (str k F)) (str F L)) h3

end Buffalo.Groupes.Part03
