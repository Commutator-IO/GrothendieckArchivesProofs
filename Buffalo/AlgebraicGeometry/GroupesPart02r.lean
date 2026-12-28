/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (r): `ℤ/2` and `μ_2`

Entry `_lTf_L0yvrU-28615` of `docs/buffalo-groupes/index.tex`: the homomorphism `ℤ/2 → μ_2` is an
isomorphism when `2` is invertible. The case of characteristic `2` is in Part 02 (b).

## Main results

* `mu2_iso`: the map of coordinate rings is bijective.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

universe u

open Polynomial

variable (k : Type u) [CommRing k]

/-- _lTf_L0yvrU-28615 (7:56:55) [ex] **`ℤ/2 → μ_2` is an isomorphism when `2` is invertible**: the
map of coordinate rings `k[x]/(x² - 1) → k × k`, `x ↦ (1, -1)`, is bijective. -/
@[buffalo "_lTf_L0yvrU-28615"]
theorem mu2_iso (h2 : IsUnit (2 : k)) :
    Function.Bijective (AdjoinRoot.liftAlgHom (X ^ 2 - 1 : k[X]) (Algebra.ofId k (k × k))
      ((1, -1) : k × k) (by simp [Prod.ext_iff])) := by
  obtain ⟨c, hc⟩ := h2.exists_right_inv
  set f := AdjoinRoot.liftAlgHom (X ^ 2 - 1 : k[X]) (Algebra.ofId k (k × k))
      ((1, -1) : k × k) (by simp [Prod.ext_iff])
  have hval : ∀ a b : k, f (AdjoinRoot.mk _ (C a * X + C b)) = (a + b, b - a) := by
    intro a b
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, map_add, map_mul]
    simp only [f, AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_of]
    simp [Prod.ext_iff, Algebra.ofId_apply]
    ring
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    nontriviality k
    have hm : (X ^ 2 - 1 : k[X]).Monic := monic_X_pow_sub_C (1 : k) two_ne_zero
    have hnd : (X ^ 2 - 1 : k[X]).natDegree = 2 := by
      rw [← C_1]
      exact natDegree_X_pow_sub_C (a := (1 : k))
    have hd : (p %ₘ (X ^ 2 - 1)).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt p hm (fun h ↦ by
        have := congrArg natDegree h
        rw [hnd, natDegree_one] at this
        lia)
      rw [hnd] at this
      lia
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
    have h3 : AdjoinRoot.mk (X ^ 2 - 1 : k[X]) p = AdjoinRoot.mk _ (C a * X + C b) := by
      rw [← hab, AdjoinRoot.mk_eq_mk]
      exact ⟨p /ₘ (X ^ 2 - 1), by linear_combination - modByMonic_add_div p (X ^ 2 - 1)⟩
    rw [h3, hval, Prod.mk_eq_zero] at hx
    have hb : b = 0 := by linear_combination c * hx.1 + c * hx.2 - b * hc
    have ha : a = 0 := by linear_combination hx.1 - hb
    rw [h3, ha, hb]
    simp
  · rintro ⟨x, y⟩
    refine ⟨AdjoinRoot.mk _ (C (c * (x - y)) * X + C (c * (x + y))), ?_⟩
    rw [hval]
    exact Prod.ext (by linear_combination x * hc) (by linear_combination y * hc)

end Buffalo.Groupes.Part02
