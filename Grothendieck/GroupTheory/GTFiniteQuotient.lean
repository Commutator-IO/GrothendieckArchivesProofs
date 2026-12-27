/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.GTInvertibility

/-!
# The relations (I) and (II) modulo a finite quotient

`GTInvertibility.bijective_gtHom` says that the endomorphism `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f` of `F̂₂` is
an automorphism as soon as `λ` is a unit and the relations (I) and (II) hold in `F̂₂`. If the
relations hold only modulo an open normal subgroup, the image can be smaller: the example below is
modulo the kernel of a homomorphism onto the alternating group `𝔄₄`, with `λ = 1`, `m = 0` and
`f = y⁻¹ x y x⁻¹`. The homomorphism maps `x`, `y`, `z` to cycles of length 3 that are conjugate in
`𝔄₄`, and `f⁻¹ y f` has the same image as `x`.

So, in the definition of the GT-shadows of I. Bortnovskyi, V. A. Dolgushev, B. Holikov and
V. Pashkovskyi, the condition that the homomorphism be surjective does not follow from the others.
The definition there is in terms of the braid group on three strands; we prove here the invariance
of the kernel under `x ↦ y, y ↦ x` and `x ↦ y, y ↦ z`, and do not formalise the braid group.

The example was found by a computer search by an AI and is checked by Lean; no person has reviewed
it. No claim of novelty is made.

## References

* I. Bortnovskyi, V. A. Dolgushev, B. Holikov, V. Pashkovskyi, *Accessing non-abelian quotients of
  the Grothendieck–Teichmueller group via elementary tools*, arXiv 2405.11725, definitions 2.1
  and 2.3, proposition 2.2
-/

@[expose] public section

namespace Grothendieck.GTInvertibility

open Folder140_2 Folder140_3 Equiv
open scoped commutatorElement

universe u

variable {π : Type u} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π}

/-- The relations (I) and (II) modulo an open normal subgroup do not imply that the image generates
the quotient. There are a finite discrete group `P` and a homomorphism `φ : F̂₂ → P` whose kernel is
invariant under `x ↦ y, y ↦ x` and `x ↦ y, y ↦ z`, such that for `λ = 1`, `m = 0` and the
commutator `f = y⁻¹ x y x⁻¹` the relations (I) and (II) hold after `φ`, while the endomorphism
`x ↦ x`, `y ↦ f⁻¹ y f` is not surjective onto `φ(F̂₂)`. -/
theorem exists_not_surjective_mod (hb : IsFreeProfinite ![x, y]) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (_ : TopologicalSpace P) (_ : DiscreteTopology P)
      (φ : π →ₜ* P),
      (∀ w, φ (subst hb y x w) = 1 ↔ φ w = 1) ∧
      (∀ w, φ (subst hb y (x * y)⁻¹ w) = 1 ↔ φ w = 1) ∧
      φ (subst hb x y ⁅y⁻¹, x⁆ * subst hb y x ⁅y⁻¹, x⁆) = 1 ∧
      φ (subst hb x y ⁅y⁻¹, x⁆ * pow x 0 * subst hb (x * y)⁻¹ x ⁅y⁻¹, x⁆ * pow (x * y)⁻¹ 0 *
        subst hb y (x * y)⁻¹ ⁅y⁻¹, x⁆ * pow y 0) = 1 ∧
      ∃ w, ∀ v, φ (gtHom hb 1 ⁅y⁻¹, x⁆ v) ≠ φ w := by
  let P := ULift.{u} (Perm (Fin 4))
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  -- the images `(0 1 2)` and `(1 3 2)` of `x` and `y`
  let s : P := ⟨swap 0 1 * swap 1 2⟩
  let t : P := ⟨swap 1 3 * swap 3 2⟩
  let φ : π →ₜ* P := subst hb s t
  have hx : φ x = s := subst_x hb s t
  have hy : φ y = t := subst_y hb s t
  have hpow (g : π) : pow g 0 = 1 := map_one (TauCeti.zHat.lift g)
  -- the two substitutions are conjugations in `𝔖₄`
  have h1 (w : π) : φ (subst hb y x w) =
      (⟨swap 0 3 * swap 1 2⟩ : P) * φ w * ⟨swap 0 3 * swap 1 2⟩⁻¹ := by
    rw [map_subst, hx, hy, ← subst_conj]
    congr 2 <;> exact ULift.down_injective (by decide)
  have h2 (w : π) : φ (subst hb y (x * y)⁻¹ w) =
      (⟨swap 0 2 * swap 2 3⟩ : P) * φ w * ⟨swap 0 2 * swap 2 3⟩⁻¹ := by
    rw [map_subst, map_inv, map_mul, hx, hy, ← subst_conj]
    congr 2 <;> exact ULift.down_injective (by decide)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, φ,
    fun w => by rw [h1, conj_eq_one_iff], fun w => by rw [h2, conj_eq_one_iff], ?_, ?_, y, ?_⟩
  · simp only [map_mul, map_inv, map_commutatorElement, subst_x, subst_y, hx, hy]
    exact ULift.down_injective (by decide)
  · simp only [hpow, mul_one, map_mul, map_inv, map_commutatorElement, subst_x, subst_y, hx, hy]
    exact ULift.down_injective (by decide +kernel)
  intro v hv
  let H : Subgroup π :=
    (Subgroup.centralizer {s}).comap (φ.comp (gtHom hb 1 ⁅y⁻¹, x⁆)).toMonoidHom
  have hH : H = ⊤ := by
    refine hb.eq_top_of_isClosed H ((isClosed_discrete _).preimage
      (map_continuous (φ.comp (gtHom hb 1 ⁅y⁻¹, x⁆)))) fun i => ?_
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    fin_cases i
    · change φ (gtHom hb 1 ⁅y⁻¹, x⁆ x) * s = s * φ (gtHom hb 1 ⁅y⁻¹, x⁆ x)
      rw [gtHom, subst_x, pow_one, hx]
    · change φ (gtHom hb 1 ⁅y⁻¹, x⁆ y) * s = s * φ (gtHom hb 1 ⁅y⁻¹, x⁆ y)
      rw [gtHom, subst_y, pow_one]
      simp only [map_mul, map_inv, map_commutatorElement, hx, hy]
      exact ULift.down_injective (by decide)
  have h3 : φ (gtHom hb 1 ⁅y⁻¹, x⁆ v) * s = s * φ (gtHom hb 1 ⁅y⁻¹, x⁆ v) :=
    Subgroup.mem_centralizer_singleton_iff.1 (hH.ge (Subgroup.mem_top v))
  rw [hv, hy] at h3
  exact absurd (congr_arg ULift.down h3) (by decide)

end Grothendieck.GTInvertibility
