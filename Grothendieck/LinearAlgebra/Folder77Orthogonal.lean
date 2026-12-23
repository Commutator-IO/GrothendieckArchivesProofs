/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 77: discriminants and dimensions of the orthogonal part (pp. 127–153)

« Formes quadratiques. Fibrés en drapeaux quad., groupes orthogonaux » (folder 77,
pp. 127–157) works with group schemes, isotropic flag schemes and their dimensions over an
arbitrary base, none of which Mathlib has. What is formalised here is the arithmetic the pages
carry out in coordinates.

## Main results

* Page 127, 1.: `δ'(λq) = λⁿ δ'(q)`, from `det(λM) = λⁿ det M` (`disc_smul`).
* Page 128, 2.: for `q = Σ xᵢyᵢ + z²` of rank `2ν + 1`, `δ(q) = 2(-1)^ν`, so `δ'(q) = (-1)^ν`
  (`det_std_odd`); page 131, 4.: for `q = Σ xᵢyᵢ`, `δ'(q) = δ(q) = (-1)^ν` (`det_std_even`).
  The latter is also the computation of p. 139, `δ(q) = (-1)ⁿ ω_F^{-2}` in a basis adapted to
  a Lagrangian `F` and a totally isotropic supplement.
* Page 129, 3.: in odd rank `n = 2ν + 1`, `det(t g) = t (t²)^ν det g`, which inverts
  `(g, t) ↦ (tg, t²)` by `t = det u / λ^ν` (`det_smul_odd`).
* Pages 152–153: the dimension count, `Σ_{j<i} dᵢdⱼ = ½(d² - Σ dᵢ²)` and the formulas for
  `dim O_D(q)⁺`, `dim O_D(q)`, `dim Δ_H(q)`, `dim Δ_{d}(q)` and `n(n - 1)/2`
  (`sum_lt_mul`, `dim_formulas`). Only the arithmetic is checked: that these are the
  dimensions is the page's geometry, not formalised.

## Implementation notes

The standard forms are written in the basis `(x₁, y₁, …, x_ν, y_ν)` (and `z`), so that the
matrix of the polar form is block diagonal with blocks `!![0, 1; 1, 0]` (and `2` for `z`).

## References

* A. Grothendieck, folder 77 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder77Orthogonal

open Matrix

variable {R : Type*} [CommRing R]

/-- **Page 127, 1.** Scaling a form by `λ` scales the determinant of its polar matrix by `λⁿ`,
`n` the rank: `δ'(λq) = λⁿ δ'(q)`. -/
@[montpellier "77, 127"]
theorem disc_smul {n : ℕ} (c : R) (M : Matrix (Fin n) (Fin n) R) : (c • M).det = c ^ n * M.det := by
  rw [det_smul, Fintype.card_fin]

/-- The polar matrix of `Σ xᵢyᵢ` in the basis `(x₁, y₁, …, x_ν, y_ν)`. -/
def hyp (ν : ℕ) : Matrix (Fin 2 × Fin ν) (Fin 2 × Fin ν) R := blockDiagonal fun _ => !![0, 1; 1, 0]

/-- **Page 131, 4. (and p. 139).** The standard form `q_{2ν} = Σ xᵢyᵢ` has
`δ'(q_{2ν}) = δ(q_{2ν}) = (-1)^ν`. -/
@[montpellier "77, 131"]
theorem det_std_even (ν : ℕ) :
    (hyp ν : Matrix (Fin 2 × Fin ν) (Fin 2 × Fin ν) R).det = (-1) ^ ν := by
  rw [hyp, det_blockDiagonal, det_fin_two_of, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The polar matrix of `Σ xᵢyᵢ + z²`. -/
def stdOdd (ν : ℕ) : Matrix ((Fin 2 × Fin ν) ⊕ Unit) ((Fin 2 × Fin ν) ⊕ Unit) R :=
  fromBlocks (hyp ν) 0 0 (Matrix.of fun _ _ => 2)

/-- **Page 128, 2.** The standard form `q_{2ν+1} = Σ xᵢyᵢ + z²` has `δ(q) = 2(-1)^ν`, so its half
discriminant is `δ'(q_{2ν+1}) = (-1)^ν`. -/
@[montpellier "77, 128"]
theorem det_std_odd (ν : ℕ) :
    (stdOdd ν : Matrix ((Fin 2 × Fin ν) ⊕ Unit) ((Fin 2 × Fin ν) ⊕ Unit) R).det =
      2 * (-1) ^ ν := by
  rw [stdOdd, det_fromBlocks_zero₂₁, det_std_even, det_unique, Matrix.of_apply]
  ring

/-- **Page 129, 3.** In odd rank `2ν + 1`, `det(t g) = t (t²)^ν det g`: on `O'(q)`,
`(g, t) ↦ (tg, t²)` is inverted by `t = det u / λ^ν`. -/
@[montpellier "77, 129"]
theorem det_smul_odd {ν : ℕ} (t : R) (g : Matrix (Fin (2 * ν + 1)) (Fin (2 * ν + 1)) R) :
    (t • g).det = t * (t ^ 2) ^ ν * g.det := by
  rw [det_smul, Fintype.card_fin]
  ring

/-- **Page 152.** `Σ_{j<i} dᵢdⱼ = ½(d² - Σ dᵢ²)`, `d = Σ dᵢ` (the brace of the page). -/
@[montpellier "77, 152"]
theorem sum_lt_mul (dd : ℕ → ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, dd i * dd j =
      ((∑ i ∈ Finset.range k, dd i) ^ 2 - ∑ i ∈ Finset.range k, dd i ^ 2) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ (fun i => dd i ^ 2),
      ← Finset.mul_sum]
    ring

/-- **Pages 152–153, the dimension count.** With `dᵢ = rg Rᵢ`, `d = Σ dᵢ`, `ρ = rg Q`,
`N = 2d + ρ`: `dim Σ₀ = d(d + ρ) - d(d + 1)/2 = d(d - 1)/2 + dρ`;
`dim O_D(q)⁺ = Σ_{j<i} dᵢdⱼ + d(d - 1)/2 + dρ = d² + dρ - Σ dᵢ(dᵢ + 1)/2`;
`dim O_D(q) = dim O_D(q)⁺ + Σ dᵢ² + ρ(ρ - 1)/2 = d² + dρ + ρ(ρ - 1)/2 + Σ dᵢ(dᵢ - 1)/2`;
`N(N - 1)/2 = 2d² + d(2ρ - 1) + ρ(ρ - 1)/2`, and
`dim Δ_H(q) = N(N - 1)/2 - dim O_D(q) = d² + dρ - d - Σ dᵢ(dᵢ - 1)/2`. -/
@[montpellier "77, 152–153"]
theorem dim_formulas (dd : ℕ → ℚ) (k : ℕ) (ρ : ℚ) :
    let d := ∑ i ∈ Finset.range k, dd i
    let P := ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, dd i * dd j
    let N := 2 * d + ρ
    let dimOplus := P + d * (d - 1) / 2 + d * ρ
    let dimO := dimOplus + ∑ i ∈ Finset.range k, dd i ^ 2 + ρ * (ρ - 1) / 2
    d * (d + ρ) - d * (d + 1) / 2 = d * (d - 1) / 2 + d * ρ ∧
      dimOplus = d ^ 2 + d * ρ - ∑ i ∈ Finset.range k, dd i * (dd i + 1) / 2 ∧
      dimO = d ^ 2 + d * ρ + ρ * (ρ - 1) / 2 + ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 ∧
      N * (N - 1) / 2 = 2 * d ^ 2 + d * (2 * ρ - 1) + ρ * (ρ - 1) / 2 ∧
      N * (N - 1) / 2 - dimO = d ^ 2 + d * ρ - d - ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 := by
  intro d P N dimOplus dimO
  have hP : P = (d ^ 2 - ∑ i ∈ Finset.range k, dd i ^ 2) / 2 := sum_lt_mul dd k
  have h1 : ∑ i ∈ Finset.range k, dd i * (dd i + 1) / 2 =
      (∑ i ∈ Finset.range k, dd i ^ 2 + d) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 =
      (∑ i ∈ Finset.range k, dd i ^ 2 - d) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by ring, ?_, ?_, by ring, ?_⟩
  · simp only [dimOplus, hP, h1]
    ring
  · simp only [dimO, dimOplus, hP, h2]
    ring
  · simp only [dimO, dimOplus, N, hP, h2]
    ring

/-- **Page 153, examples.** For a single step `H = {d}`:
`d² + dρ - d - d(d - 1)/2 = d(d + 1)/2 + d(ρ - 1)`; for `N = 2n`, `d = n`, `ρ = 0`:
`n(n + 1)/2 - n = n(n - 1)/2`, the dimension of the orthogonal Grassmannian. -/
@[montpellier "77, 153"]
theorem dim_examples (d ρ n : ℚ) :
    d ^ 2 + d * ρ - d - d * (d - 1) / 2 = d * (d + 1) / 2 + d * (ρ - 1) ∧
      n * (n + 1) / 2 - n = n * (n - 1) / 2 := by
  constructor <;> ring

end Grothendieck.Folder77Orthogonal
