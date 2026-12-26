/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 78, pages 65–73: invariant polynomial functions and the circumscribed conic

Pages 62–65 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`) put a pinned regular
`n`-gon over an algebraically closed field `k` of characteristic prime to `n` in the normal form
`u(x, y) = (ζx, ζ⁻¹y)`, `σ(x, y) = (y, x)`, vertices `s_i = (ζ^i, ζ^{−i})`, `ζ` a primitive
`n`-th root of unity. Pages 65–73 (« Formes invariantes ») compute the polynomial functions
invariant under `D_ζ = ⟨u, σ⟩`:

> **p. 65.** If `F = Σ c_{αβ} x^α y^β`, then `F ∘ u = Σ c_{αβ} ζ^{α−β} x^α y^β`, so
> `F ≡ F ∘ u ⟺ c_{αβ} = 0` if `β − α ≢ 0 (n)`.
>
> **p. 67, Corollaire.** The polynomial functions of degree `≤ 2` invariant under `D_ζ` are the
> `axy + b`; there is a unique invariant « conique affine circonscrite », `xy − 1 = 0`.
>
> **p. 72–73.** The eigenvalues `ζ^{−2}, …, ζ²` of `u` in degree `≤ 2` are distinct if `n ≥ 5`;
> for `n = 4`, `x² − y²` is only quasi-invariant and `x² − y² = 0` passes through the vertices.

Polynomial functions are `MvPolynomial (Fin 2) K` (`X 0 = x`, `X 1 = y`), `rot ζ` is `F ↦ F ∘ u`
and `swap` is `F ↦ F ∘ σ`. Page numbers are those of the archive (our transcription).

## Main results

* `coeff_rot`: `F ∘ u` multiplies `c_{αβ}` by `ζ^α ζ^{−β}`.
* `rot_eq_self_iff` (p. 65): `F ∘ u = F` iff `n ∣ β − α` for every monomial `x^α y^β` of `F`.
* `corollaire` (p. 67): for `n ≥ 3`, a polynomial of total degree `≤ 2` is invariant under `u`
  and `σ` iff it is `axy + b`; `circumscribed` (p. 67): the invariant ones of degree `≤ 2` that
  vanish at every vertex are the multiples of `xy − 1`.
* `eigen_injective` (p. 72): `ζ^i = ζ^j`, `−2 ≤ i, j ≤ 2`, forces `i = j` when `n ≥ 5`.
* `four_quasi` (p. 73): for `n = 4`, `x² − y²` changes sign under `u` and under `σ`, and vanishes
  at the vertices.

## Not formalised

The ring of invariants `k[x, y]^D = k[xy, xⁿ + yⁿ]` (p. 66) and of semi-invariants
`k[x, y]^{G⁺} = k[xy, xⁿ, yⁿ]` (p. 71).

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 62–73.
-/

@[expose] public section

namespace Grothendieck.Folder78Invariants

open MvPolynomial

variable {K : Type*} [Field K]

/-- `F ↦ F ∘ u`, `u(x, y) = (ζx, ζ⁻¹y)`. -/
noncomputable def rot (ζ : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C ζ * X 0, C ζ⁻¹ * X 1]

/-- `F ↦ F ∘ σ`, `σ(x, y) = (y, x)`. -/
noncomputable def swap : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  rename (Equiv.swap 0 1)

/-- The weight `ζ^α ζ^{−β}` of `x^α y^β`. -/
theorem rot_monomial (ζ : K) (d : Fin 2 →₀ ℕ) (a : K) :
    rot ζ (monomial d a) = monomial d (ζ ^ d 0 * ζ⁻¹ ^ d 1 * a) := by
  rw [rot, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq, mul_pow, map_mul,
    map_pow]
  ring

/-- `F ∘ u` multiplies the coefficient of `x^α y^β` by `ζ^α ζ^{−β}`. -/
theorem coeff_rot (ζ : K) (F : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    (rot ζ F).coeff m = ζ ^ m 0 * ζ⁻¹ ^ m 1 * F.coeff m := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [rot_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
    ring

theorem weight_eq_one_iff {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (m : Fin 2 →₀ ℕ) : ζ ^ m 0 * ζ⁻¹ ^ m 1 = 1 ↔ (n : ℤ) ∣ (m 1 : ℤ) - m 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  rw [← hζ.zpow_eq_one_iff_dvd, ← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ hz,
    show ((m 1 : ℕ) : ℤ) - m 0 = -((m 0 : ℤ) + -(m 1 : ℤ)) by ring, zpow_neg, inv_eq_one]

/-- **Page 65.** `F ∘ u = F` iff every monomial `x^α y^β` of `F` has `β − α ≡ 0 (n)`. -/
@[montpellier "78, 65"]
theorem rot_eq_self_iff {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (F : MvPolynomial (Fin 2) K) :
    rot ζ F = F ↔ ∀ m ∈ F.support, (n : ℤ) ∣ (m 1 : ℤ) - m 0 := by
  constructor
  · intro h m hm
    rw [← weight_eq_one_iff hn hζ]
    have := congrArg (fun G : MvPolynomial (Fin 2) K => G.coeff m) h
    rw [coeff_rot] at this
    exact mul_right_cancel₀ (mem_support_iff.1 hm) (this.trans (one_mul _).symm)
  · intro h
    ext m
    rw [coeff_rot]
    by_cases hm : m ∈ F.support
    · rw [(weight_eq_one_iff hn hζ m).2 (h m hm), one_mul]
    · rw [notMem_support_iff.1 hm, mul_zero]

/-- The exponent `(1, 1)` of `xy`. -/
noncomputable def e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem C_mul_X_mul_X (a : K) :
    (C a * X 0 * X 1 : MvPolynomial (Fin 2) K) = monomial e11 a := by
  rw [mul_assoc, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rfl

theorem e11_ne_zero : e11 ≠ 0 := by
  intro h
  have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  simp [e11] at this

/-- Under `u`-invariance, `n ≥ 3` and total degree `≤ 2`, the only monomials are `1` and `xy`. -/
theorem support_subset {ζ : K} {n : ℕ} (hn : 3 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    {F : MvPolynomial (Fin 2) K} (hF : F.totalDegree ≤ 2) (hu : rot ζ F = F) :
    ∀ m ∈ F.support, m = 0 ∨ m = e11 := by
  intro m hm
  obtain ⟨c, hc⟩ := (rot_eq_self_iff (by omega) hζ F).1 hu m hm
  have hdeg : m 0 + m 1 ≤ 2 := by
    have := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    omega
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hc0, mul_zero, sub_eq_zero] at hc
  have h01 : m 1 = m 0 := by exact_mod_cast hc
  have hm1 : ∀ i, m i = m 0 := by
    intro i; fin_cases i
    · rfl
    · exact h01
  rcases (show m 0 = 0 ∨ m 0 = 1 by omega) with h | h
  · left
    ext i
    rw [hm1 i, h, Finsupp.coe_zero, Pi.zero_apply]
  · right
    ext i
    rw [hm1 i, h]
    fin_cases i <;> simp [e11]

/-- **Page 67, Corollaire.** For `n ≥ 3`, the polynomial functions of degree `≤ 2` invariant under
`D_ζ = ⟨u, σ⟩` are the `axy + b`. (Invariance under `u` alone already forces this.) -/
@[montpellier "78, 67"]
theorem corollaire {ζ : K} {n : ℕ} (hn : 3 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    {F : MvPolynomial (Fin 2) K} (hF : F.totalDegree ≤ 2) :
    (rot ζ F = F ∧ swap F = F) ↔ ∃ a b : K, F = C a * X 0 * X 1 + C b := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  constructor
  · rintro ⟨hu, -⟩
    refine ⟨F.coeff e11, F.coeff 0, ?_⟩
    ext m
    rw [C_mul_X_mul_X, C_apply]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_monomial]
    split_ifs with h1 h0 h0
    · exact absurd (h1.trans h0.symm) e11_ne_zero
    · rw [h1, add_zero]
    · rw [← h0, zero_add]
    · rw [add_zero]
      by_contra hm
      rcases support_subset hn hζ hF hu m (mem_support_iff.2 hm) with h | h
      · exact h0 h.symm
      · exact h1 h.symm
  · rintro ⟨a, b, rfl⟩
    constructor
    · have h : (C ζ * C ζ⁻¹ : MvPolynomial (Fin 2) K) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hz, map_one]
      simp only [rot, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, algebraMap_eq]
      linear_combination (C a * X 0 * X 1) * h
    · simp only [swap, map_add, map_mul, rename_C, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring

/-- **Page 67.** Among the invariant polynomial functions of degree `≤ 2`, those vanishing at
every vertex `s_i = (ζ^i, ζ^{−i})` are the multiples of `xy − 1`: one invariant circumscribed
conic, `xy − 1 = 0`. -/
@[montpellier "78, 67"]
theorem circumscribed {ζ : K} {n : ℕ} (hn : 3 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    {F : MvPolynomial (Fin 2) K} (hF : F.totalDegree ≤ 2) :
    (rot ζ F = F ∧ swap F = F ∧ ∀ i : ℕ, eval ![ζ ^ i, ζ⁻¹ ^ i] F = 0) ↔
      ∃ a : K, F = C a * (X 0 * X 1 - 1) := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hF' : ∀ a : K, C a * (X 0 * X 1 - 1) = (C a * X 0 * X 1 + C (-a) :
      MvPolynomial (Fin 2) K) := fun a => by rw [map_neg]; ring
  constructor
  · rintro ⟨hu, hs, hv⟩
    obtain ⟨a, b, rfl⟩ := (corollaire hn hζ hF).1 ⟨hu, hs⟩
    have h0 := hv 0
    simp only [pow_zero, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0
    refine ⟨a, ?_⟩
    rw [hF', show b = -a by linear_combination h0]
  · rintro ⟨a, rfl⟩
    rw [hF'] at hF ⊢
    obtain ⟨hu, hs⟩ := (corollaire hn hζ hF).2 ⟨a, -a, rfl⟩
    refine ⟨hu, hs, fun i => ?_⟩
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
    ring

/-- **Page 72.** For `n ≥ 5` the five eigenvalues `ζ^{−2}, ζ^{−1}, 1, ζ, ζ²` of `u` on the
polynomial functions of degree `≤ 2` are distinct. -/
@[montpellier "78, 72"]
theorem eigen_injective {ζ : K} {n : ℕ} (hn : 5 ≤ n) (hζ : IsPrimitiveRoot ζ n) {i j : ℤ}
    (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) (h : ζ ^ i = ζ ^ j) : i = j := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ζ ^ (i - j) = 1 := by rw [zpow_sub₀ hz, h, div_self (zpow_ne_zero _ hz)]
  obtain ⟨c, hc⟩ := (hζ.zpow_eq_one_iff_dvd _).1 h1
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hc0, mul_zero, sub_eq_zero] at hc
  exact hc

/-- **Page 73, case `n = 4`.** `x² − y²` is only quasi-invariant: `u` and `σ` change its sign; and
`x² − y² = 0` passes through the vertices `s_i = (ζ^i, ζ^{−i})`. -/
@[montpellier "78, 73"]
theorem four_quasi {ζ : K} (hζ : IsPrimitiveRoot ζ 4) :
    rot ζ (X 0 ^ 2 - X 1 ^ 2) = -(X 0 ^ 2 - X 1 ^ 2) ∧
      swap (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K) = -(X 0 ^ 2 - X 1 ^ 2) ∧
      ∀ i : ℕ, eval ![ζ ^ i, ζ⁻¹ ^ i] (X 0 ^ 2 - X 1 ^ 2) = 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h2 : ζ ^ 2 = -1 := by
    have h4 := hζ.pow_eq_one
    have hne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination h
  have h2' : ζ⁻¹ ^ 2 = -1 := by rw [inv_pow, h2, inv_neg, inv_one]
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [rot, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, h2, h2', map_neg, map_one]
    ring
  · simp only [swap, map_sub, map_pow, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← pow_mul, ← pow_mul, mul_comm i 2, pow_mul, pow_mul, h2, h2', sub_self]

end Grothendieck.Folder78Invariants
