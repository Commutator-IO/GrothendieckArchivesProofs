/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.02944, Lemma 3.1: polynomials that vanish on integers

*Grothendieck's positive-power question for quasi-unipotent sections of group schemes*, Alderliefste
(AI-produced research programme; not checked by a human), hexagon:2612.02944, version 1
(https://hexagonmath.org/2612.02944v1). It bears on folder 140-4, § 50.2 of *La Longue Marche à
travers la théorie de Galois*, on homomorphisms from the additive group to a group scheme.

## Main results

* `factorial_mul_coeff`: over any commutative ring, if `f` has degree at most `D` and
  `f(0) = … = f(D) = 0`, then `D!` kills every coefficient of `f`.
* `comp_factorial_eq_zero`: in this case `f(D! T) = 0`, for `D ≥ 1`. The lemma asks moreover
  `f(0) = 0`, which is one of the hypotheses `f(n) = 0`, `0 ≤ n ≤ D`; for `D = 0` it is the
  statement `f = 0`.
* `factorial_mul_coeff₂`, `comp_factorial_eq_zero₂`: the same in two variables, with `D!²`.
* `eq_zero_of_eval_natCast`, `eq_zero_of_eval_natCast₂`: if the additive group of the ring is
  torsion-free, for instance over `ℚ`, a polynomial that vanishes at all `n ∈ ℕ` is zero.

Theorem E of the same paper is in `Alderliefste2612_02944TheoremE`, which lists what is not checked.
-/

@[expose] public section

namespace Literature.Alderliefste2612_02944

open Polynomial Finset
open scoped Nat

/-- The numerator of the `j`-th Lagrange polynomial for the nodes `0, …, D`. -/
noncomputable def lagr (D j : ℕ) : ℤ[X] :=
  ∏ i ∈ range (D + 1), if i = j then 1 else (X - C (i : ℤ))

lemma eval_lagr_of_ne {D j n : ℕ} (hn : n ≤ D) (h : n ≠ j) : (lagr D j).eval (n : ℤ) = 0 := by
  rw [lagr, eval_prod]
  exact prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hn)) (by rw [ite_eq_right h]; simp)

lemma prod_sub_eq (j : ℕ) : ∏ i ∈ range j, ((j : ℤ) - i) = j ! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ', Nat.factorial_succ, Nat.cast_mul, ← ih, mul_comm ((j + 1 : ℕ) : ℤ)]
    exact congr_arg₂ (· * ·) (prod_congr rfl fun i _ => by push_cast; ring)
      (by push_cast; ring)

lemma prod_sub_eq' (j m : ℕ) :
    ∏ i ∈ range m, ((j : ℤ) - (j + 1 + i : ℕ)) = (-1) ^ m * m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma eval_lagr_self {D j : ℕ} (hj : j ≤ D) :
    (lagr D j).eval (j : ℤ) = j ! * ((-1) ^ (D - j) * (D - j)!) := by
  rw [lagr, eval_prod]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m + 1 = j + 1 + m by ring, prod_range_add, prod_range_succ, ite_eq_left rfl,
    eval_one, mul_one, Nat.add_sub_cancel_left, ← prod_sub_eq, ← prod_sub_eq' j m]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (mem_range.1 hi).ne]
    simp
  · refine prod_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega)]
    simp

lemma natDegree_lagr_le (D j : ℕ) (hj : j ≤ D) : (lagr D j).natDegree ≤ D := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ range (D + 1), (if i = j then (1 : ℤ[X]) else X - C (i : ℤ)).natDegree
      ≤ ∑ i ∈ range (D + 1), if i = j then 0 else 1 := by
        refine sum_le_sum fun i _ => ?_
        split_ifs
        · simp
        · exact natDegree_X_sub_C_le _
    _ = D := by
        rw [← sum_erase_add _ _ (mem_range.2 (Nat.lt_succ_of_le hj)), ite_eq_left rfl, add_zero,
          sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)]
        simp [Nat.lt_succ_of_le hj]

/-- The Lagrange identity without denominators, for the monomials. -/
lemma lagrange_identity {D i : ℕ} (hi : i ≤ D) : C (D ! : ℤ) * X ^ i =
    ∑ j ∈ range (D + 1), C ((-1) ^ (D - j) * (D.choose j : ℤ) * (j : ℤ) ^ i) * lagr D j := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _
    ((range (D + 1)).map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩) ?_ ?_
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hx
    have hn' : n ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hn)
    change eval (n : ℤ) _ = eval (n : ℤ) _
    rw [eval_finsetSum, sum_eq_single_of_mem n hn fun j _ hj => by
      rw [eval_mul, eval_lagr_of_ne hn' hj.symm, mul_zero], eval_mul, eval_mul,
      eval_lagr_self hn', eval_C, eval_C, eval_pow, eval_X]
    have h1 : ((-1 : ℤ) ^ (D - n)) * (-1) ^ (D - n) = 1 := by
      rw [← mul_pow]; simp
    have h2 : (D.choose n : ℤ) * n ! * (D - n)! = D ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn'
    linear_combination (-(n : ℤ) ^ i) * h2 -
      (n : ℤ) ^ i * (D.choose n : ℤ) * n ! * (D - n)! * h1
  · rw [card_map, card_range, Nat.lt_succ_iff]
    refine max_le ?_ (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    · exact (natDegree_C_mul_X_pow_le _ _).trans hi
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_lagr_le D j (Nat.lt_succ_iff.1 (mem_range.1 hj)))

variable {R : Type*} [CommRing R]

/-- **Lemma 3.1.** Over any ring, `D!` kills the coefficients of a polynomial of degree at most `D`
that vanishes at `0, 1, …, D`. -/
theorem factorial_mul_coeff {f : R[X]} {D : ℕ} (hf : f.natDegree ≤ D)
    (h : ∀ n ≤ D, f.eval (n : R) = 0) (i : ℕ) : (D ! : R) * f.coeff i = 0 := by
  have h1 : C (D ! : R) * f = ∑ j ∈ range (D + 1), C ((-1) ^ (D - j) * (D.choose j : R) *
      f.eval (j : R)) * (lagr D j).map (Int.castRingHom R) := by
    have h2 (i : ℕ) (hi : i ≤ D) := congr_arg (Polynomial.map (Int.castRingHom R))
      (lagrange_identity hi)
    have h3 (j i : ℕ) : Int.castRingHom R ((-1) ^ (D - j) * (D.choose j : ℤ) * (j : ℤ) ^ i) =
        (-1) ^ (D - j) * (D.choose j : R) * (j : R) ^ i := by simp
    have h4 : Int.castRingHom R (D ! : ℤ) = (D ! : R) := by simp
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Polynomial.map_sum, h3,
      h4] at h2
    conv_lhs => rw [f.as_sum_range' (D + 1) (Nat.lt_succ_of_le hf)]
    simp only [← C_mul_X_pow_eq_monomial, mul_sum]
    rw [sum_congr rfl fun i hi => show C (D ! : R) * (C (f.coeff i) * X ^ i) =
      C (f.coeff i) * ∑ j ∈ range (D + 1), C ((-1) ^ (D - j) * (D.choose j : R) * (j : R) ^ i) *
        (lagr D j).map (Int.castRingHom R) by
        rw [← h2 i (Nat.lt_succ_iff.1 (mem_range.1 hi))]; ring]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), mul_sum, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul]
    ring
  rw [← coeff_C_mul, h1, sum_eq_zero, coeff_zero]
  intro j hj
  rw [h j (Nat.lt_succ_iff.1 (mem_range.1 hj)), mul_zero, map_zero, zero_mul]

/-- **Lemma 3.1.** Such a polynomial is killed by the substitution `T ↦ D! T`. -/
theorem comp_factorial_eq_zero {f : R[X]} {D : ℕ} (hf : f.natDegree ≤ D)
    (h : ∀ n ≤ D, f.eval (n : R) = 0) : f.comp (C (D ! : R) * X) = 0 := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_zero]
  obtain _ | i := i
  · have h1 := h 0 (Nat.zero_le _)
    rw [Nat.cast_zero, ← coeff_zero_eq_eval_zero] at h1
    rw [h1, zero_mul]
  · rw [pow_succ', ← mul_assoc, mul_comm (f.coeff _), factorial_mul_coeff hf h, zero_mul]

/-- **Lemma 3.1, two variables.** `D!²` kills the coefficients of a polynomial `f ∈ R[S][T]` of
degree at most `D` in each variable that vanishes on the grid `{0, …, D}²`. -/
theorem factorial_mul_coeff₂ {f : R[X][X]} {D : ℕ} (hf : f.natDegree ≤ D)
    (hf' : ∀ j, (f.coeff j).natDegree ≤ D)
    (h : ∀ m ≤ D, ∀ n ≤ D, (f.eval (C (n : R))).eval (m : R) = 0) (i j : ℕ) :
    (D ! : R) ^ 2 * (f.coeff j).coeff i = 0 := by
  -- the polynomial of the `i`-th coefficients
  let g : R[X] := ∑ l ∈ range (D + 1), C ((D ! : R) * (f.coeff l).coeff i) * X ^ l
  have hg : ∀ l ≤ D, g.coeff l = (D ! : R) * (f.coeff l).coeff i := by
    intro l hl
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 (Nat.lt_succ_of_le hl))]
  have hd : g.natDegree ≤ D := natDegree_sum_le_of_forall_le _ _ fun l hl =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hl))
  by_cases hj : j ≤ D
  · rw [sq, mul_assoc, ← hg j hj]
    refine factorial_mul_coeff hd (fun n hn => ?_) j
    have h1 := factorial_mul_coeff (f := f.eval (C (n : R))) (D := D) (by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
      refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      rw [← C_pow]
      exact (natDegree_mul_C_le _ _).trans (hf' l)) (fun m hm => h m hm n hn) i
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), finsetSum_coeff, mul_sum] at h1
    rw [← h1, eval_finsetSum]
    refine sum_congr rfl fun l _ => ?_
    rw [← C_pow, coeff_mul_C, eval_mul, eval_C, eval_pow, eval_X, mul_assoc]
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (not_le.1 hj)), coeff_zero, mul_zero]

/-- **Lemma 3.1, two variables.** Such a polynomial is killed by the substitution
`(S, T) ↦ (D!² S, D!² T)`. -/
theorem comp_factorial_eq_zero₂ {f : R[X][X]} {D : ℕ} (hf : f.natDegree ≤ D)
    (hf' : ∀ j, (f.coeff j).natDegree ≤ D)
    (h : ∀ m ≤ D, ∀ n ≤ D, (f.eval (C (n : R))).eval (m : R) = 0) :
    (f.map (compRingHom (C ((D ! : R) ^ 2) * X))).comp (C (C ((D ! : R) ^ 2)) * X) = 0 := by
  ext j i
  rw [comp_C_mul_X_coeff, coeff_map, coe_compRingHom, ← C_pow, coeff_mul_C, comp_C_mul_X_coeff,
    coeff_zero, coeff_zero]
  have h1 := factorial_mul_coeff₂ hf hf' h i j
  obtain _ | i := i
  · obtain _ | j := j
    · have h2 := h 0 (Nat.zero_le _) 0 (Nat.zero_le _)
      rw [Nat.cast_zero, map_zero, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero] at h2
      rw [h2, zero_mul, zero_mul]
    · linear_combination ((D ! : R) ^ 2) ^ 0 * ((D ! : R) ^ 2) ^ j * h1
  · linear_combination ((D ! : R) ^ 2) ^ i * ((D ! : R) ^ 2) ^ j * h1

/-- **Lemma 3.1.** If the additive group of the ring is torsion-free, a polynomial that vanishes at
all natural numbers is zero. -/
theorem eq_zero_of_eval_natCast [IsAddTorsionFree R] {f : R[X]}
    (h : ∀ n : ℕ, f.eval (n : R) = 0) : f = 0 := by
  ext i
  have h1 := factorial_mul_coeff le_rfl (fun n _ => h n) i
  rw [← nsmul_eq_mul, nsmul_eq_zero_iff_right (Nat.factorial_ne_zero _)] at h1
  rw [h1, coeff_zero]

/-- **Lemma 3.1**, two variables, for a ring with a torsion-free additive group. -/
theorem eq_zero_of_eval_natCast₂ [IsAddTorsionFree R] {f : R[X][X]}
    (h : ∀ m n : ℕ, (f.eval (C (n : R))).eval (m : R) = 0) : f = 0 := by
  ext j i
  let D := max f.natDegree (f.support.sup fun l => (f.coeff l).natDegree)
  have h1 := factorial_mul_coeff₂ (D := D) (le_max_left _ _) (fun l => by
    by_cases hl : l ∈ f.support
    · exact (le_sup (f := fun l => (f.coeff l).natDegree) hl).trans (le_max_right _ _)
    · rw [notMem_support_iff.1 hl, natDegree_zero]; exact Nat.zero_le _)
    (fun m _ n _ => h m n) i j
  rw [← Nat.cast_pow, ← nsmul_eq_mul,
    nsmul_eq_zero_iff_right (pow_ne_zero _ (Nat.factorial_ne_zero _))] at h1
  rw [h1, coeff_zero, coeff_zero]

end Literature.Alderliefste2612_02944
