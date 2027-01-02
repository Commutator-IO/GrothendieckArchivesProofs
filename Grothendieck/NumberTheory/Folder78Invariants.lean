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
* `invariants_eq_adjoin` (p. 66): `k[x, y]^D = k[σ₂, S_n]`, `σ₂ = xy`, `S_n = xⁿ + yⁿ`, for every
  `n ≥ 1` as his NB says; his proof (`(xⁿ)^i + (yⁿ)^i` is a polynomial in `xⁿ + yⁿ` and `(xy)ⁿ`,
  `pow_add_pow_mem`). The basis written just before on the page misses `xy` (register).
* `rot_eq_self_iff_mem_adjoin` (p. 71): `Sym*(Ě)^{G⁺} = k[xy, xⁿ, yⁿ]`, `G⁺ = ⟨u⟩`.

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
    simp only [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, hp, hq]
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
    rw [hm1 i, h, FunLike.coe_zero, Pi.zero_apply]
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
    simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_monomial]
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

/-! ### The rings of invariants (pp. 66 and 71) -/

/-- `x^a y^b` as a monomial. -/
theorem monomial_fin2 (m : Fin 2 →₀ ℕ) (a : K) :
    (monomial m a : MvPolynomial (Fin 2) K) = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, mul_assoc]

/-- The exponent of `σ(x^a y^b) = x^b y^a`. -/
noncomputable def sw (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ := m.mapDomain (Equiv.swap 0 1)

theorem sw_zero (m : Fin 2 →₀ ℕ) : sw m 0 = m 1 := by
  have := Finsupp.mapDomain_apply_of_injective (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 1
  rwa [Equiv.swap_apply_right] at this

theorem sw_one (m : Fin 2 →₀ ℕ) : sw m 1 = m 0 := by
  have := Finsupp.mapDomain_apply_of_injective (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 0
  rwa [Equiv.swap_apply_left] at this

theorem sw_sw (m : Fin 2 →₀ ℕ) : sw (sw m) = m := by
  ext i
  fin_cases i
  · exact (sw_zero _).trans (sw_one m)
  · exact (sw_one _).trans (sw_zero m)

theorem sw_eq_iff {m m' : Fin 2 →₀ ℕ} : sw m = m' ↔ m = sw m' := by
  constructor
  · rintro rfl; rw [sw_sw]
  · rintro rfl; rw [sw_sw]

theorem coeff_swap (F : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    (swap F).coeff (sw m) = F.coeff m :=
  coeff_rename_mapDomain _ (Equiv.injective _) F m

theorem exists_eq_add_mul {n a b : ℕ} (h : (n : ℤ) ∣ (b : ℤ) - a) (hab : a ≤ b) :
    ∃ c, b = a + n * c := by
  rw [← Nat.cast_sub hab, Int.natCast_dvd_natCast] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by omega⟩

/-- **Page 71.** The polynomial functions invariant under `G⁺ = ⟨u⟩`:
`Sym*(Ě)^{G⁺} = k[xy, xⁿ, yⁿ]`. -/
@[montpellier "78, 71"]
theorem rot_eq_self_iff_mem_adjoin {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (F : MvPolynomial (Fin 2) K) :
    rot ζ F = F ↔ F ∈ Algebra.adjoin K {X 0 * X 1, X 0 ^ n, X 1 ^ n} := by
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  set A := Algebra.adjoin K ({X 0 * X 1, X 0 ^ n, X 1 ^ n} : Set (MvPolynomial (Fin 2) K))
  have hW : (X 0 * X 1 : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  have hU : (X 0 ^ n : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  have hV : (X 1 ^ n : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  constructor
  · intro h
    rw [as_sum F]
    refine Subalgebra.sum_mem _ fun m hm => ?_
    have hd := (rot_eq_self_iff hn hζ F).1 h m hm
    rw [monomial_fin2]
    rcases le_total (m 0) (m 1) with hle | hle
    · obtain ⟨c, hc⟩ := exists_eq_add_mul hd hle
      rw [hc, show (C (F.coeff m) * X 0 ^ m 0 * X 1 ^ (m 0 + n * c) : MvPolynomial (Fin 2) K) =
          algebraMap K _ (F.coeff m) * (X 0 * X 1) ^ m 0 * (X 1 ^ n) ^ c by
        rw [algebraMap_eq]; ring]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ hW _)) (Subalgebra.pow_mem _ hV _)
    · obtain ⟨c, hc⟩ := exists_eq_add_mul (dvd_sub_comm.1 hd) hle
      rw [hc, show (C (F.coeff m) * X 0 ^ (m 1 + n * c) * X 1 ^ m 1 : MvPolynomial (Fin 2) K) =
          algebraMap K _ (F.coeff m) * (X 0 * X 1) ^ m 1 * (X 0 ^ n) ^ c by
        rw [algebraMap_eq]; ring]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ hW _)) (Subalgebra.pow_mem _ hU _)
  · intro h
    have hle : A ≤ AlgHom.equalizer (rot ζ) (AlgHom.id K _) := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl)
      · change rot ζ (X 0 * X 1) = X 0 * X 1
        simp only [rot, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (C ζ * X 0 * (C ζ⁻¹ * X 1) : MvPolynomial (Fin 2) K) =
          C (ζ * ζ⁻¹) * (X 0 * X 1) by rw [map_mul]; ring, mul_inv_cancel₀ hz, map_one, one_mul]
      · change rot ζ (X 0 ^ n) = X 0 ^ n
        simp only [rot, map_pow, aeval_X, Matrix.cons_val_zero]
        rw [mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
      · change rot ζ (X 1 ^ n) = X 1 ^ n
        simp only [rot, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_pow, ← map_pow, inv_pow, hζ.pow_eq_one, inv_one, map_one, one_mul]
    exact hle h

/-- `(xⁿ)^c + (yⁿ)^c ∈ k[xy, xⁿ + yⁿ]`, the page's `S_i(x^n + y^n, (xy)^n)`. -/
theorem pow_add_pow_mem (n c : ℕ) :
    (X 0 ^ (n * c) + X 1 ^ (n * c) : MvPolynomial (Fin 2) K) ∈
      Algebra.adjoin K {X 0 * X 1, X 0 ^ n + X 1 ^ n} := by
  set A := Algebra.adjoin K
    ({X 0 * X 1, X 0 ^ n + X 1 ^ n} : Set (MvPolynomial (Fin 2) K))
  have hW : (X 0 * X 1 : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  have hS : (X 0 ^ n + X 1 ^ n : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  have key : ∀ c, (X 0 ^ (n * c) + X 1 ^ (n * c) : MvPolynomial (Fin 2) K) ∈ A ∧
      (X 0 ^ (n * (c + 1)) + X 1 ^ (n * (c + 1)) : MvPolynomial (Fin 2) K) ∈ A := by
    intro c
    induction c with
    | zero =>
      rw [mul_zero, pow_zero, pow_zero, zero_add, mul_one]
      exact ⟨Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.one_mem _), hS⟩
    | succ c ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (X 0 ^ (n * (c + 1 + 1)) + X 1 ^ (n * (c + 1 + 1)) : MvPolynomial (Fin 2) K) =
          (X 0 ^ n + X 1 ^ n) * (X 0 ^ (n * (c + 1)) + X 1 ^ (n * (c + 1))) -
            (X 0 * X 1) ^ n * (X 0 ^ (n * c) + X 1 ^ (n * c)) by ring]
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hS ih.2)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hW _) ih.1)
  exact (key c).1

/-- **Page 66.** The polynomial functions invariant under `D = Aut(Π_{ζ,n}) = ⟨u, σ⟩`:
`k[x, y]^D = k[σ₂, S_n]`, `σ₂ = xy`, `S_n = xⁿ + yⁿ`, for every `n ≥ 1` (his NB). -/
@[montpellier "78, 66"]
theorem invariants_eq_adjoin {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (F : MvPolynomial (Fin 2) K) :
    (rot ζ F = F ∧ swap F = F) ↔ F ∈ Algebra.adjoin K {X 0 * X 1, X 0 ^ n + X 1 ^ n} := by
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  set A := Algebra.adjoin K
    ({X 0 * X 1, X 0 ^ n + X 1 ^ n} : Set (MvPolynomial (Fin 2) K))
  have hW : (X 0 * X 1 : MvPolynomial (Fin 2) K) ∈ A := Algebra.subset_adjoin (by simp)
  constructor
  · rintro ⟨hu, hs⟩
    have hsym : ∀ m, F.coeff (sw m) = F.coeff m := fun m => by
      conv_lhs => rw [← hs]
      exact coeff_swap F m
    set L := F.support.filter (fun m => m 0 < m 1)
    set D := F.support.filter (fun m => m 0 = m 1)
    have key : F = ∑ m ∈ L, (monomial m (F.coeff m) + monomial (sw m) (F.coeff m)) +
        ∑ m ∈ D, monomial m (F.coeff m) := by
      ext m'
      simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_sum,
        coeff_monomial, Finset.sum_add_distrib, sw_eq_iff, Finset.sum_ite_eq', L, D,
        Finset.mem_filter, mem_support_iff]
      rcases lt_trichotomy (m' 0) (m' 1) with h | h | h
      · by_cases h0 : F.coeff m' = 0
        · simp [h0, hsym]
        · simp [h0, h, h.ne, hsym, sw_zero, sw_one, h.le]
      · by_cases h0 : F.coeff m' = 0
        · simp [h0, hsym]
        · simp [h0, h, hsym, sw_zero, sw_one]
      · by_cases h0 : F.coeff m' = 0
        · simp [h0, hsym]
        · simp [h0, h.ne', not_lt.2 h.le, hsym, sw_zero, sw_one, h]
    rw [key]
    refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun m hm => ?_)
      (Subalgebra.sum_mem _ fun m hm => ?_)
    · obtain ⟨hm, hlt⟩ := Finset.mem_filter.1 hm
      obtain ⟨c, hc⟩ := exists_eq_add_mul ((rot_eq_self_iff hn hζ F).1 hu m hm) hlt.le
      rw [monomial_fin2, monomial_fin2, sw_zero, sw_one, hc,
        show (C (F.coeff m) * X 0 ^ m 0 * X 1 ^ (m 0 + n * c) +
            C (F.coeff m) * X 0 ^ (m 0 + n * c) * X 1 ^ m 0 : MvPolynomial (Fin 2) K) =
          algebraMap K _ (F.coeff m) * (X 0 * X 1) ^ m 0 * (X 0 ^ (n * c) + X 1 ^ (n * c)) by
        rw [algebraMap_eq]; ring]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ hW _)) (pow_add_pow_mem n c)
    · obtain ⟨-, heq⟩ := Finset.mem_filter.1 hm
      rw [monomial_fin2, ← heq, show (C (F.coeff m) * X 0 ^ m 0 * X 1 ^ m 0 :
          MvPolynomial (Fin 2) K) = algebraMap K _ (F.coeff m) * (X 0 * X 1) ^ m 0 by
        rw [algebraMap_eq]; ring]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hW _)
  · intro h
    have hle : A ≤ AlgHom.equalizer (rot ζ) (AlgHom.id K _) ⊓
        AlgHom.equalizer swap (AlgHom.id K _) := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · change rot ζ (X 0 * X 1) = X 0 * X 1
          simp only [rot, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (C ζ * X 0 * (C ζ⁻¹ * X 1) : MvPolynomial (Fin 2) K) =
            C (ζ * ζ⁻¹) * (X 0 * X 1) by rw [map_mul]; ring, mul_inv_cancel₀ hz, map_one,
            one_mul]
        · change swap (X 0 * X 1) = X 0 * X 1
          simp only [swap, map_mul, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
      · refine ⟨?_, ?_⟩
        · change rot ζ (X 0 ^ n + X 1 ^ n) = X 0 ^ n + X 1 ^ n
          simp only [rot, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow, inv_pow, hζ.pow_eq_one, inv_one, map_one,
            one_mul, one_mul]
        · change swap (X 0 ^ n + X 1 ^ n) = X 0 ^ n + X 1 ^ n
          simp only [swap, map_add, map_pow, rename_X, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          ring
    exact hle h

end Grothendieck.Folder78Invariants
