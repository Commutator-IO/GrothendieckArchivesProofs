/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.RingTheory.Alderliefste2612_02944IntegerZeros

/-!
# Alderliefste, hexagon:2612.02944: polynomials with the values `C(m n, k)`

Tools for `Alderliefste2612_02944TheoremE`, where the source is given.

## Main results

* `exists_choose_mul_choose`: `C(n, i) C(n, j)` is a combination of the `C(n, k)`, `k ≤ i + j`, with
  integral coefficients that do not depend on `n`.
* `eq_zero_of_sum_choose`: over any commutative ring, the values at `n = 0, …, r - 1` determine the
  coefficients of a combination of the `C(n, k)`, `k < r`.
* `IsBinom m r p`: `p k`, for `k < r`, is a polynomial that takes the values `C(m n, k)` at `n ∈ ℕ`.
* `exists_isBinom_int`: such polynomials exist with coefficients in `ℤ` when every `k` with
  `1 ≤ k < r` divides `m`; `exists_isBinom_rat`: they exist over `ℚ` for `m = 1`.
* `IsBinom.mul`, `IsBinom.aeval_add`: their products, and Vandermonde's identity.
-/

@[expose] public section

namespace Literature.Alderliefste2612_02944

open Polynomial Finset WithConv
open scoped Nat

/-! ### Products of binomial coefficients -/

/-- The product of `C(n, i)` and `C(n, j)` is an integral combination of the `C(n, k)`,
`k ≤ i + j`, with coefficients that do not depend on `n`. -/
lemma exists_choose_mul_choose (i j : ℕ) : ∃ N : ℕ → ℤ, (∀ k, i + j < k → N k = 0) ∧
    ∀ n M : ℕ, i + j < M →
      (n.choose i * n.choose j : ℤ) = ∑ k ∈ range M, N k * (n.choose k : ℤ) := by
  induction i generalizing j with
  | zero =>
    refine ⟨fun k => if k = j then 1 else 0, fun k hk => ite_eq_right (by omega), fun n M hM => ?_⟩
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left (mem_range.2 (by omega))]
    simp
  | succ i ihi =>
    induction j with
    | zero =>
      refine ⟨fun k => if k = i + 1 then 1 else 0, fun k hk => ite_eq_right (by omega),
        fun n M hM => ?_⟩
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq', ite_eq_left (mem_range.2 (by omega))]
      simp
    | succ j ihj =>
      obtain ⟨N₁, h1, h1'⟩ := ihi (j + 1)
      obtain ⟨N₂, h2, h2'⟩ := ihj
      obtain ⟨N₃, h3, h3'⟩ := ihi j
      refine ⟨fun k => Nat.casesOn k 0 fun k => N₁ k + N₂ k + N₃ k, fun k hk => ?_,
        fun n M hM => ?_⟩
      · obtain _ | k := k
        · rfl
        · change N₁ k + N₂ k + N₃ k = 0
          rw [h1 k (by omega), h2 k (by omega), h3 k (by omega)]; rfl
      · obtain _ | M := M
        · omega
        rw [sum_range_succ']
        change _ = ∑ k ∈ range M, (N₁ k + N₂ k + N₃ k) * (n.choose (k + 1) : ℤ) + 0 * _
        rw [zero_mul, add_zero]
        induction n with
        | zero => simp
        | succ n ih =>
          have h4 := h1' n M (by omega)
          have h5 := h2' n M (by omega)
          have h6 := h3' n M (by omega)
          have h7 : ∑ k ∈ range M, (N₁ k + N₂ k + N₃ k) * ((n + 1).choose (k + 1) : ℤ) =
              (∑ k ∈ range M, N₁ k * (n.choose k : ℤ) + ∑ k ∈ range M, N₂ k * (n.choose k : ℤ) +
                ∑ k ∈ range M, N₃ k * (n.choose k : ℤ)) +
              ∑ k ∈ range M, (N₁ k + N₂ k + N₃ k) * (n.choose (k + 1) : ℤ) := by
            rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun k _ => ?_
            rw [Nat.choose_succ_succ]; push_cast; ring
          rw [h7, ← ih, ← h4, ← h5, ← h6, Nat.choose_succ_succ, Nat.choose_succ_succ]
          push_cast
          ring

variable {A : Type*} [CommRing A]

/-- The values at `0, …, r - 1` determine the coefficients in the basis of the `C(n, k)`, over every
ring. -/
lemma eq_zero_of_sum_choose {r : ℕ} {a : ℕ → A}
    (h : ∀ n < r, ∑ k ∈ range r, a k * (n.choose k : A) = 0) : ∀ k < r, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := h k hk
    rwa [sum_eq_single_of_mem k (mem_range.2 hk) fun j hj hjk => by
      obtain h2 | h2 := lt_or_gt_of_ne hjk
      · rw [ih j h2 (mem_range.1 hj), zero_mul]
      · rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero], Nat.choose_self, Nat.cast_one,
      mul_one] at h1

lemma eq_of_sum_choose {r : ℕ} {a b : ℕ → A}
    (h : ∀ n < r, ∑ k ∈ range r, a k * (n.choose k : A) = ∑ k ∈ range r, b k * (n.choose k : A)) :
    ∀ k < r, a k = b k := fun k hk =>
  sub_eq_zero.1 (eq_zero_of_sum_choose (a := fun k => a k - b k) (fun n hn => by
    simp only [sub_mul, sum_sub_distrib, h n hn, sub_self]) k hk)

/-- A double sum whose terms vanish for `i + j ≥ r`, by diagonals. -/
lemma sum_range_eq_antidiagonal {B : Type*} [AddCommMonoid B] {r : ℕ} (f : ℕ → ℕ → B)
    (hf : ∀ i j, r ≤ i + j → f i j = 0) : ∑ i ∈ range r, ∑ j ∈ range r, f i j =
      ∑ k ∈ range r, ∑ p ∈ antidiagonal k, f p.1 p.2 := by
  rw [← sum_product']
  rw [← sum_filter_of_ne (p := fun p => p.1 + p.2 < r) (fun p _ hp => by
    by_contra h1; exact hp (hf _ _ (not_lt.1 h1)))]
  rw [← sum_fiberwise_of_maps_to (s := {p ∈ range r ×ˢ range r | p.1 + p.2 < r})
    (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range r)
    (fun p hp => mem_range.2 (mem_filter.1 hp).2) (fun p => f p.1 p.2)]
  refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_product, mem_range,
    HasAntidiagonal.mem_antidiagonal]
  have := mem_range.1 hk
  omega

/-! ### Binomial polynomials -/

section Binom

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

/-- `p k`, for `k < r`, is the polynomial `t ↦ C(m t, k)`, with coefficients in `K`. -/
def IsBinom (m r : ℕ) (p : ℕ → K[X]) : Prop :=
  ∀ k < r, ∀ n : ℕ, (p k).eval (n : K) = ((m * n).choose k : K)

/-- Polynomials with the same values on `ℕ` are equal. -/
lemma eq_of_eval_natCast {f g : K[X]}
    (h : ∀ n : ℕ, f.eval (n : K) = g.eval (n : K)) : f = g :=
  eq_of_infinite_eval_eq f g ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := K))).mono (by rintro _ ⟨n, rfl⟩; exact h n))

variable {m r : ℕ} {p : ℕ → K[X]}

lemma IsBinom.zero (hp : IsBinom m r p) (hr : 0 < r) : p 0 = 1 :=
  eq_of_eval_natCast fun n => by rw [hp 0 hr, eval_one, Nat.choose_zero_right, Nat.cast_one]

lemma IsBinom.mul (hp : IsBinom m r p) {i j : ℕ} (hij : i + j < r) {N : ℕ → ℤ}
    (hN : ∀ n M : ℕ, i + j < M →
      (n.choose i * n.choose j : ℤ) = ∑ k ∈ range M, N k * (n.choose k : ℤ)) :
    p i * p j = ∑ k ∈ range r, C (N k : K) * p k := by
  refine eq_of_eval_natCast fun n => ?_
  rw [eval_mul, hp i (by omega), hp j (by omega), eval_finsetSum]
  have h1 := congr_arg (Int.cast : ℤ → K) (hN (m * n) r hij)
  push_cast at h1
  rw [h1]
  exact sum_congr rfl fun k hk => by
    rw [eval_mul, eval_C, hp k (mem_range.1 hk)]

/-- Vandermonde's identity `C(m (s + t), k) = ∑ C(m s, i) C(m t, j)`, in any `K`-algebra. -/
lemma IsBinom.aeval_add (hp : IsBinom m r p) {k : ℕ} (hk : k < r) {S : Type*} [CommRing S]
    [Algebra K S] (s t : S) : aeval (s + t) (p k) =
      ∑ q ∈ antidiagonal k, aeval s (p q.1) * aeval t (p q.2) := by
  have hle {q : ℕ × ℕ} (hq : q ∈ antidiagonal k) : q.1 < r ∧ q.2 < r := by
    rw [HasAntidiagonal.mem_antidiagonal] at hq; omega
  have h1 (n : ℕ) : (p k).comp (X + C (n : K)) =
      ∑ q ∈ antidiagonal k, p q.1 * C ((p q.2).eval (n : K)) := by
    refine eq_of_eval_natCast fun l => ?_
    rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, hp k hk, eval_finsetSum, mul_add,
      Nat.add_choose_eq, Nat.cast_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [eval_mul, eval_C, hp _ (hle hq).1, hp _ (hle hq).2, Nat.cast_mul]
  have h2 : ((p k).map C).comp (C X + X) =
      ∑ q ∈ antidiagonal k, C (p q.1) * (p q.2).map C := by
    refine eq_of_eval_natCast fun n => ?_
    have h3 := h1 n
    rw [eval_comp, eval_add, eval_C, eval_X, eval_map, eval_finsetSum]
    rw [comp] at h3
    rw [← C_eq_natCast, h3]
    refine sum_congr rfl fun q _ => ?_
    rw [eval_mul, eval_C, eval_map, eval₂_at_apply]
  have h3 := congr_arg (eval₂RingHom (aeval s : K[X] →ₐ[K] S).toRingHom t) h2
  have h4 : (aeval s : K[X] →ₐ[K] S).toRingHom.comp C = algebraMap K S :=
    RingHom.ext fun a => aeval_C s a
  rw [coe_eval₂RingHom, eval₂_comp, eval₂_map, h4, eval₂_add, eval₂_C, eval₂_X,
    eval₂_finsetSum] at h3
  have h5 : (aeval s : K[X] →ₐ[K] S).toRingHom X = s := aeval_X s
  rw [h5] at h3
  refine h3.trans (sum_congr rfl fun q _ => ?_)
  rw [eval₂_mul, eval₂_C, eval₂_map, h4]
  rfl

end Binom

/-- If every `k`, `1 ≤ k < r`, divides `m`, the polynomials `C(m t, k)` have integral
coefficients, for `k < r`; formula (10) of the paper. -/
lemma exists_isBinom_int {m r : ℕ} (hm : ∀ k, 1 ≤ k → k < r → k ∣ m) :
    ∃ p : ℕ → ℤ[X], IsBinom m r p := by
  refine ⟨fun k => Nat.casesOn k 1 fun k => C ((m / (k + 1) : ℕ) : ℤ) * X *
    ∏ j ∈ range k, (C ((m / (j + 1) : ℕ) : ℤ) * X - 1), fun k hk n => ?_⟩
  obtain _ | k := k
  · simp
  change eval (n : ℤ) (C ((m / (k + 1) : ℕ) : ℤ) * X *
    ∏ j ∈ range k, (C ((m / (j + 1) : ℕ) : ℤ) * X - 1)) = _
  have hd (j : ℕ) (hj : j + 1 < r) : ((j + 1 : ℕ) : ℤ) * ((m / (j + 1) : ℕ) : ℤ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (hm (j + 1) (by omega) hj)
  have h1 : ((k + 1)! : ℤ) * eval (n : ℤ) (C ((m / (k + 1) : ℕ) : ℤ) * X *
      ∏ j ∈ range k, (C ((m / (j + 1) : ℕ) : ℤ) * X - 1)) =
      ∏ j ∈ range (k + 1), (((m * n : ℕ) : ℤ) - j) := by
    rw [prod_range_succ', eval_mul, eval_prod, Nat.factorial_succ,
      ← prod_range_add_one_eq_factorial, eval_mul, eval_C, eval_X]
    have h2 : ∏ j ∈ range k, (((m * n : ℕ) : ℤ) - (j + 1 : ℕ)) =
        ((∏ j ∈ range k, (j + 1) : ℕ) : ℤ) *
          ∏ j ∈ range k, eval (n : ℤ) (C ((m / (j + 1) : ℕ) : ℤ) * X - 1) := by
      rw [Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      have h3 := hd j (by have := mem_range.1 hj; omega)
      rw [eval_sub, eval_mul, eval_C, eval_X, eval_one]
      push_cast at h3 ⊢
      linear_combination (-(n : ℤ)) * h3
    rw [h2]
    have h3 := hd k hk
    push_cast at h3 ⊢
    linear_combination (n : ℤ) * (∏ j ∈ range k, ((j : ℤ) + 1)) *
      (∏ j ∈ range k, eval (n : ℤ) (C ((m : ℤ) / ((j : ℤ) + 1)) * X - 1)) * h3
  have h4 : ((k + 1)! : ℤ) * ((m * n).choose (k + 1) : ℤ) =
      ∏ j ∈ range (k + 1), (((m * n : ℕ) : ℤ) - j) := by
    rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_left_cancel₀ (by exact_mod_cast (k + 1).factorial_ne_zero) (h1.trans h4.symm)

/-- Over `ℚ` the polynomials `C(t, k)` have coefficients in the field. -/
lemma exists_isBinom_rat (r : ℕ) : ∃ p : ℕ → ℚ[X], IsBinom 1 r p := by
  refine ⟨fun k => C ((k ! : ℚ)⁻¹) * descPochhammer ℚ k, fun k _ n => ?_⟩
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, one_mul, Nat.cast_mul, inv_mul_cancel_left₀]
  exact_mod_cast k.factorial_ne_zero

end Literature.Alderliefste2612_02944
