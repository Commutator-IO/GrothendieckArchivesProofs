/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder85
public import Grothendieck.NumberTheory.Folder78
public import LeanPool.NumberTheoryToolkit.MinpolyTwoCos
import Grothendieck.Attr

/-!
# Folders 85 and 78: `F_n = ∏_{d ∣ n, d ≥ 3} Ψ_d`, and the order criterion of folder 85, p. 29

The **Proposition** of folder 85, page 29 (reading `transcripts/85/85.modern.tex`, « L'ordre
d'un élément, lu sur son invariant »): let `G` be a form of `PGL₂` or `SL₂` over `S`, `u` a
section of `G`, `α = A(u)`, `n ≥ 3`, with `(α + 2)(α − 2)` invertible; let `F_n`, `Ψ_n ∈ ℤ[U]`
be the monic polynomials whose roots are the `ζ + ζ⁻¹`, `ζ` running over the `n`-th roots of
unity other than `±1` (for `F_n`) and over the primitive ones (for `Ψ_n`). Then

> 1°) `u^n = 1` if and only if `F_n(α) = 0`;
> 2°) `u^n = 1` with `u_s` of order exactly `n` at every point iff `Ψ_n(α) = 0` (the reading adds
> « and `n` invertible on `S` »).

Folder 78 (pages 109–113, `Folder78.F`) defines `F_n` by
`F_n(T + T⁻¹) = (T^n − 1)/(T^ε − 1) · T^{−(n−ε)/2}`, `ε ∈ {1, 2}` the parity of `n`, and
page 114 defines `Ψ_n` by `Ψ_n(T + T⁻¹) = T^{−φ(n)/2} Φ_n(T)`. The factorisation
`F_n = ∏_{d ∣ n, d ≥ 3} Ψ_d`, which identifies the two definitions of `F_n`, is not on the pages:
the reading of folder 78 (`transcripts/78/78.modern.tex`, introduction) says « Cette
factorisation est de nous ». It is the edition's complement here, without page attribution;
so is the identification of the recursion `Folder85.chebP` with `F_n` for every `n`, which the
docstring of `Folder85.lean` listed as not formalised. Pages 115 and 116 of folder 78 state the
two cases `Ψ_p = F_p` (`p` an odd prime) and `Ψ_4 = U = F_4`, which follow.

`Ψ_d` is `Psi d`, the minimal polynomial over `ℤ` of `2 cos(2π/d)`; for `d ≥ 3` it satisfies
page 114's definition by Lehmer's theorem `compAddInv_minpoly_two_mul_cos` (lean-pool,
`LeanPool.NumberTheoryToolkit.MinpolyTwoCos`, also `Folder70.recip_minpoly_cos`). It is the
`Psi` of `Literature/Geometry/Alderliefste2612_00011RotationOrders.lean`, restated here so that
this file does not import the literature tree.

## Main results

* `F_eq_prod_Psi`: `F_n = ∏_{d ∣ n, d ≥ 3} Ψ_d` in `ℤ[U]`, for every `n ≥ 1`. Proof: both
  sides are compared at `w = z + z⁻¹ ∈ ℂ`, `z ≠ 0, ±1`; the closed forms `F_odd_closed`,
  `F_even_closed` of `Folder78`, `prod_cyclotomic_eq_X_pow_sub_one` and
  `z^{deg Ψ_d} Ψ_d(z + z⁻¹) = Φ_d(z)` give `z^m (z^ε − 1) F_n(w) = z^n − 1 =
  z^m (z^ε − 1) ∏ Ψ_d(w)` (the degrees add up to `m = (n − ε)/2` by `Nat.sum_totient`); the
  two polynomials agree on the infinite set `ℂ ∖ {±2}`.
* `chebP_eq_eval`: `P_n(a) = F_n(a)` for every `n` and every `a` in any commutative ring, with
  `P_n = Folder85.chebP` (`P₀ = 0`, `P₁ = 1`, `P_{2k+2} = P_{2k+1} − P_{2k}`,
  `P_{2k+3} = (a + 2) P_{2k+2} − P_{2k+1}`); `chebP_eq_aeval_prod_Psi`, the same with the
  product of the `Ψ_d`. On the way: `F_two_mul_add_two`, `F_two_mul_add_three`, `map_F`,
  `aeval_F`.
* `isScalar_pow_iff_F` (**Proposition 1°), page 29**, on split `PGL₂`): for `g ∈ GL₂(R)`, `R`
  any commutative ring, `det g` a unit and `(A(g) + 2)(A(g) − 2)` a unit, `gⁿ` is scalar iff
  `F_n(A(g)) = 0`, for every `n ≥ 0` (the page takes `n ≥ 3`). `nps_of_isUnit_sub_two`:
  `A(g) − 2` a unit forces `g` nowhere scalar, as `(A(g) − 2) det g = (a − d)² + 4bc`.
  `isScalar_pow_iff_prod_Psi`: the same with `∏_{d ∣ n, d ≥ 3} Ψ_d(A(g)) = 0`.
* `Psi_prime_eq_F` (folder 78, p. 115) and `Psi_four` (folder 78, p. 116).

## Not formalised

* Part 2°) of the Proposition of page 29 (order exactly `n` at every point iff `Ψ_n(α) = 0`
  and `n` invertible): it needs the passage to residue fields and the order of `ζ` there.
* Forms of `PGL₂` other than the split one, and forms of `SL₂`: only split `PGL₂`, through a
  lift `g ∈ GL₂(R)`, is treated, as in `Folder85.lean`.

## References

* A. Grothendieck, folder 85, page 29 (reading `transcripts/85/85.modern.tex`,
  « L'ordre d'un élément, lu sur son invariant »); folder 78, pages 109–116 (reading
  `transcripts/78/78.modern.tex`, introduction and § V)
* D. H. Lehmer, *A note on trigonometric algebraic numbers*, Amer. Math. Monthly 40 (1933),
  165–166
-/

@[expose] public section

namespace Grothendieck.Folder85Factorisation

open Polynomial Polynomial.Chebyshev Grothendieck.Folder78 Finset

/-- `Ψ_d`, the minimal polynomial over `ℤ` of `2 cos(2π/d)`. -/
noncomputable def Psi (d : ℕ) : ℤ[X] := minpoly ℤ (2 * Real.cos (2 * Real.pi / d))

theorem compAddInv_Psi {d : ℕ} (hd : 3 ≤ d) : compAddInv (Psi d) = cyclotomic d ℤ :=
  compAddInv_minpoly_two_mul_cos hd

theorem two_mul_natDegree_Psi {d : ℕ} (hd : 3 ≤ d) : 2 * (Psi d).natDegree = d.totient :=
  two_mul_natDegree_minpoly_two_mul_cos hd

section Rec

variable (R : Type*) [CommRing R]

theorem F_two_mul_add_two (m : ℤ) : F R (2 * m + 2) = F R (2 * m + 1) - F R (2 * m) := by
  rw [F_even R _ (m + 1) (by ring), F_odd R _ m rfl, F_even R _ m rfl, add_sub_cancel_right]
  ring

theorem F_two_mul_add_three (m : ℤ) :
    F R (2 * m + 3) = (X + 2) * F R (2 * m + 2) - F R (2 * m + 1) := by
  rw [F_odd R _ (m + 1) (by ring), F_even R _ (m + 1) (by ring), F_odd R _ m rfl,
    add_sub_cancel_right]
  have h := S_add_two R (m - 1)
  rw [show m - 1 + 2 = m + 1 by ring, sub_add_cancel] at h
  rw [h]
  ring

theorem map_F {R' : Type*} [CommRing R'] (f : R →+* R') (n : ℤ) : (F R n).map f = F R' n := by
  unfold F
  split_ifs <;> simp only [Polynomial.map_add, map_S]

/-- The recursion `chebP` of `Folder85` computes `F_n`. -/
theorem chebP_eq_eval (a : R) (n : ℕ) : Folder85.chebP a n = (F R n).eval a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Folder85.chebP, F_zero]
  | one => simp [Folder85.chebP, F_one]
  | more n ih0 ih1 =>
    rw [Folder85.chebP, ih0, ih1]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h2 : 2 * m % 2 = 0 := by omega
      simp only [h2, ↓reduceIte, one_mul]
      have h := F_two_mul_add_two R m
      push_cast at h ⊢
      rw [h, eval_sub]
    · have h2 : (2 * m + 1) % 2 = 1 := by omega
      simp only [h2, one_ne_zero, ↓reduceIte]
      have h := F_two_mul_add_three R m
      push_cast at h ⊢
      rw [show 2 * (m : ℤ) + 1 + 2 = 2 * m + 3 by ring,
        show 2 * (m : ℤ) + 1 + 1 = 2 * m + 2 by ring, h, eval_sub, eval_mul, eval_add, eval_X,
        eval_ofNat]

theorem aeval_F (a : R) (n : ℤ) : aeval a (F ℤ n) = (F R n).eval a := by
  rw [← eval_map_algebraMap, algebraMap_int_eq, map_F]

end Rec

/-! ## The factorisation -/

section Factorisation

variable {n : ℕ}

/-- The computation at `z + z⁻¹`, and the degree count. -/
theorem key (hn : n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (∏ d ∈ n.divisors with ¬3 ≤ d, eval z (cyclotomic d ℂ)) *
        (z ^ (∑ d ∈ n.divisors with 3 ≤ d, (Psi d).natDegree) *
          aeval (z + z⁻¹) (∏ d ∈ n.divisors with 3 ≤ d, Psi d)) = z ^ n - 1 ∧
      (∑ d ∈ n.divisors with ¬3 ≤ d, d.totient) +
        2 * (∑ d ∈ n.divisors with 3 ≤ d, (Psi d).natDegree) = n := by
  constructor
  · rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    have h : ∀ d ∈ n.divisors.filter (3 ≤ ·),
        z ^ (Psi d).natDegree * aeval (z + z⁻¹) (Psi d) = eval z (cyclotomic d ℂ) := by
      intro d hd
      rw [← aeval_compAddInv _ hz, compAddInv_Psi (mem_filter.1 hd).2, aeval_def,
        eval₂_eq_eval_map, map_cyclotomic]
    rw [prod_congr rfl h, mul_comm, prod_filter_mul_prod_filter_not, ← eval_prod,
      prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hn)]
    simp
  · rw [mul_sum, sum_congr rfl fun d hd => two_mul_natDegree_Psi (mem_filter.1 hd).2,
      add_comm, sum_filter_add_sum_filter_not, Nat.sum_totient]

theorem small_odd (m : ℕ) : (2 * m + 1).divisors.filter (¬3 ≤ ·) = {1} := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_singleton]
  constructor
  · rintro ⟨⟨hd, -⟩, h3⟩
    interval_cases d
    · simp at hd
    · rfl
    · omega
  · rintro rfl; simp

theorem small_even (m : ℕ) : (2 * m + 2).divisors.filter (¬3 ≤ ·) = {1, 2} := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hd, -⟩, h3⟩
    interval_cases d
    · simp at hd
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · simp
    · exact ⟨⟨⟨m + 1, by ring⟩, by omega⟩, by omega⟩

theorem eval_F_eq (hn : n ≠ 0) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    aeval (z + z⁻¹) (F ℤ n) = aeval (z + z⁻¹) (∏ d ∈ n.divisors with 3 ≤ d, Psi d) := by
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  obtain ⟨hk, hs⟩ := key hn hz
  rw [aeval_F]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hk hs ⊢
    rw [small_even] at hk hs
    simp only [prod_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), prod_singleton, sum_insert
      (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, cyclotomic_one, cyclotomic_two,
      eval_sub, eval_add, eval_X, eval_one, Nat.totient_one, Nat.totient_two] at hk hs
    have hD : ∑ d ∈ (2 * m + 2).divisors with 3 ≤ d, (Psi d).natDegree = m := by omega
    rw [hD] at hk
    have hc := F_even_closed z z⁻¹ hzz m
    have hne : (z ^ 2 - 1) * z ^ m ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero _ hz)
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.2 h1) (fun h => h2 (eq_neg_of_add_eq_zero_left h))
    apply mul_left_cancel₀ hne
    push_cast
    linear_combination hc - hk
  · rw [small_odd] at hk hs
    simp only [prod_singleton, sum_singleton, cyclotomic_one, eval_sub, eval_X, eval_one,
      Nat.totient_one] at hk hs
    have hD : ∑ d ∈ (2 * m + 1).divisors with 3 ≤ d, (Psi d).natDegree = m := by omega
    rw [hD] at hk
    have hc := F_odd_closed z z⁻¹ hzz m
    have hne : (z - 1) * z ^ m ≠ 0 := mul_ne_zero (sub_ne_zero.2 h1) (pow_ne_zero _ hz)
    apply mul_left_cancel₀ hne
    push_cast
    linear_combination hc - hk

/-- `F_n = ∏_{d ∣ n, d ≥ 3} Ψ_d`. -/
theorem F_eq_prod_Psi (hn : n ≠ 0) : F ℤ n = ∏ d ∈ n.divisors with 3 ≤ d, Psi d := by
  apply map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := ({2, -2} : Set ℂ)ᶜ) ?_ (Set.toFinite _).infinite_compl
  intro w hw
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  obtain ⟨z, hz0, rfl⟩ := IsAlgClosed.exists_eq_add_inv w
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hw
  have h2 : z ≠ -1 := by rintro rfl; norm_num at hw
  change eval _ _ = eval _ _
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact eval_F_eq hn hz0 h1 h2

/-- **Folder 78, page 115.** For `p` an odd prime, `Ψ_p = F_p`. -/
@[montpellier "78, 115"]
theorem Psi_prime_eq_F {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Psi p = F ℤ p := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rw [F_eq_prod_Psi hp.ne_zero, Nat.Prime.divisors hp]
  rw [show ({1, p} : Finset ℕ).filter (3 ≤ ·) = {p} by
    ext d; simp only [mem_filter, mem_insert, mem_singleton]; omega, prod_singleton]

/-- **Folder 78, page 116.** `Ψ_4 = U = F_4`. -/
@[montpellier "78, 116"]
theorem Psi_four : Psi 4 = X ∧ F ℤ 4 = X := by
  have h := F_eq_prod_Psi (n := 4) (by norm_num)
  rw [show (Nat.divisors 4).filter (3 ≤ ·) = {4} by decide, prod_singleton,
    Nat.cast_ofNat] at h
  exact ⟨h ▸ F_four ℤ, F_four ℤ⟩

end Factorisation

/-! ## Proposition 1°) of page 29, on split `PGL₂` -/

section Order

open Matrix Grothendieck.Folder85

variable {R : Type*} [CommRing R]

/-- If `A(g) − 2` is a unit, `g` is nowhere scalar: `(A(g) − 2) det g = (a − d)² + 4bc`. -/
theorem nps_of_isUnit_sub_two {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    (h : IsUnit (invA g - 2)) : NullePartScalaire g := by
  have hi := Ring.inverse_mul_cancel _ hd
  have e : (invA g - 2) * g.det
      = (g 0 0 - g 1 1) * (g 0 0 - g 1 1) + 4 * g 1 0 * g 0 1 := by
    simp only [invA, det_fin_two, trace_fin_two] at hi ⊢
    linear_combination (g 0 0 + g 1 1) ^ 2 * hi
  have hu := h.mul hd
  rw [e] at hu
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_) <;>
    exact Ideal.subset_span (by simp)

/-- **Proposition 1°) (page 29)**, on split `PGL₂`: for `g ∈ GL₂(R)` with
`(A(g) + 2)(A(g) − 2)` a unit, `gⁿ` is scalar iff `F_n(A(g)) = 0`. Every `n ≥ 0`. -/
@[montpellier "85, 29"]
theorem isScalar_pow_iff_F {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    (hα : IsUnit ((invA g + 2) * (invA g - 2))) (n : ℕ) :
    IsScalar (g ^ n) ↔ aeval (invA g) (F ℤ n) = 0 := by
  have hg := nps_of_isUnit_sub_two hd (isUnit_of_mul_isUnit_right hα)
  have ht : IsUnit g.trace := by
    have h2 := isUnit_of_mul_isUnit_left hα
    rw [← isUnit_pow_iff two_ne_zero, trace_sq_eq g hd]
    exact h2.mul hd
  rw [aeval_F, ← chebP_eq_eval]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases m with _ | k
    · simp only [mul_zero, pow_zero]
      exact ⟨fun _ => rfl, fun _ => ⟨1, (one_smul R _).symm⟩⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact isScalar_pow_even_iff hg hd ht k
  · exact isScalar_pow_odd_iff hg hd m

/-- Proposition 1°) with `F_n` written as `∏_{d ∣ n, d ≥ 3} Ψ_d`, `n ≥ 1`. -/
theorem isScalar_pow_iff_prod_Psi {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    (hα : IsUnit ((invA g + 2) * (invA g - 2))) {n : ℕ} (hn : n ≠ 0) :
    IsScalar (g ^ n) ↔ aeval (invA g) (∏ d ∈ n.divisors with 3 ≤ d, Psi d) = 0 := by
  rw [isScalar_pow_iff_F hd hα, F_eq_prod_Psi hn]

/-- The identification asked by the docstring of `Folder85`: `P_n(a) = F_n(a)`, `F_n` as the
product of the `Ψ_d`. -/
theorem chebP_eq_aeval_prod_Psi (a : R) {n : ℕ} (hn : n ≠ 0) :
    chebP a n = aeval a (∏ d ∈ n.divisors with 3 ≤ d, Psi d) := by
  rw [← F_eq_prod_Psi hn, aeval_F, chebP_eq_eval]

end Order

end Grothendieck.Folder85Factorisation
