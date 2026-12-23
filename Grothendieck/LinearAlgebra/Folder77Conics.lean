/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 77: conics, `2 × 2` matrices and the circumscribed conic (pp. 3–19, 89–116)

Statements of folder 77 (« Quadriques affines, extensions quadratiques ») that are identities
between matrices or polynomials, over any commutative ring unless said. Page numbers are those of
the transcription (`transcripts/77/batch-*.fr.tex` in the edition).

## Main results

* Page 3, the margin « faux »: `x² + y²` and `-(x² + y²)` are not equivalent over `ℝ`
  (`margin_three`).
* Page 5, the boxed formula: for `σ` of trace `0` with `σ² = 1`,
  `σ u* σ = (σ u σ)* = u - Tr(uσ) σ`, `u* = Tr(u) - u` (`reflection_formula`,
  `reflection_formula'`); it sends `σ` to `-σ` (`reflection_self`).
* Page 10: the matrix of `Q = a z² + b xy` has determinant `-2ab²` (`det_Q`); the page's
  `δ(Q) = 2ab²` fails (`page10_fails`). `Q` takes the value `a + b` at the vertices
  `(ζⁱ, ζ⁻ⁱ, 1)` (`Q_vertex`).
* Page 12, « Étudier la multiplicité dudit déterminant ? »: the `5 × 5` determinant is
  `Δ(ζ) = (α - 2)⁵ (α + 2)² α (α + 1)²`, `α = ζ + ζ⁻¹` (`det_five`).
* Page 13: the homogenised principal form has determinant `-2(α + 2)` (`det_q0`); page 14:
  `x² + y² - αxy = (x - ζy)(x - ζ⁻¹y)` (`q0_factor`).
* Page 18: the values of a conic through `s₀, s₁, s₋₁` at `s₂, s₋₂` (`conic_values`); if `1 + α`
  and `α` are invertible, a conic through the five vertices is `a q₀` (`conic_unique`); the
  page's condition « `α - 1` inversible » does not suffice (`page18_fails`, the triangle);
  `q₀` is invariant under the rotation and the symmetry (`q0_invariant`).
* Page 19: the tangent plane along `D_ζ` (`tangent_plane`).
* Pages 89–116, for `2 × 2` matrices of trace `0`: `uv + vu = Tr(uv)` (`anticomm_trace`),
  `Tr([u, v] w) = 2 Tr(uvw)` (`trace_commutator_mul`), (21 bis)
  `q([x, y]) = -4 q(x) q(y) + φ(x, y)²` for `q = -det` over any commutative ring
  (`commutator_det`), and `Tr(αβ) - [α, β] = 2βα` (`F_M_eq`, p. 114).
* Page 116, the boxed identity: true with `+ (det u)(Tr v)² + (det v)(Tr u)²`
  (`page116_identity`), false with the page's signs (`page116_fails`).

## Implementation notes

Matrices are `Matrix (Fin 2) (Fin 2) R`; a matrix of trace `0` is written `!![p, q; r, -p]`.
The determinant of page 12 is computed over a field with `ζ ≠ 0`; it is an identity of
Laurent polynomials, so it holds over `ℤ[T, T⁻¹]` (which embeds in its fraction field).

## References

* A. Grothendieck, folder 77 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder77Conics

open Matrix

variable {R : Type*} [CommRing R]

/-! ## Page 3: the margin « faux » -/

/-- **Page 3, margin.** Over `ℝ`, no map sends the form `x² + y²` to `-(x² + y²)`: the two forms
of the margin are not equivalent, although they are over `ℂ`. -/
@[montpellier "77, 3"]
theorem margin_three :
    ¬ ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ), ∀ x : Fin 2 → ℝ,
      f x 0 ^ 2 + f x 1 ^ 2 = -(x 0 ^ 2 + x 1 ^ 2) := by
  rintro ⟨f, hf⟩
  have h := hf ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (f ![1, 0] 0), sq_nonneg (f ![1, 0] 1)]

/-! ## Page 5: the reflection attached to `σ` -/

/-- The difference in the boxed formula of page 5 is `(p² + qr - 1) u`. -/
theorem reflection_aux (a b c d p q r : R) :
    !![p, q; r, -p] * ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).trace • 1 - !![a, b; c, d]) *
        !![p, q; r, -p] -
      (!![a, b; c, d] - (!![a, b; c, d] * !![p, q; r, -p]).trace • !![p, q; r, -p]) =
      (p ^ 2 + q * r - 1) • !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, trace_fin_two] <;>
      ring

/-- **Page 5, boxed.** For `σ = !![p, q; r, -p]` of trace `0` with `σ² = 1` (`p² + qr = 1`) and
`u* = Tr(u) - u`: `σ u* σ = u - Tr(uσ) σ`, the orthogonal reflection of `(M₂, det)` along `σ`. -/
@[montpellier "77, 5"]
theorem reflection_formula (u : Matrix (Fin 2) (Fin 2) R) {p q r : R} (h : p ^ 2 + q * r = 1) :
    !![p, q; r, -p] * (u.trace • 1 - u) * !![p, q; r, -p] =
      u - (u * !![p, q; r, -p]).trace • !![p, q; r, -p] := by
  have e := reflection_aux (u 0 0) (u 0 1) (u 1 0) (u 1 1) p q r
  rw [← Matrix.eta_fin_two u, h, sub_self, zero_smul] at e
  exact sub_eq_zero.mp e

/-- The difference in the second equality of page 5 is `(p² + qr - 1) u`. -/
theorem reflection_aux' (a b c d p q r : R) :
    (!![p, q; r, -p] * !![a, b; c, d] * !![p, q; r, -p]).trace • (1 : Matrix (Fin 2) (Fin 2) R) -
        !![p, q; r, -p] * !![a, b; c, d] * !![p, q; r, -p] -
      (!![a, b; c, d] - (!![a, b; c, d] * !![p, q; r, -p]).trace • !![p, q; r, -p]) =
      (p ^ 2 + q * r - 1) • !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

/-- The second equality of page 5: `(σ u σ)* = u - Tr(uσ) σ`. -/
@[montpellier "77, 5"]
theorem reflection_formula' (u : Matrix (Fin 2) (Fin 2) R) {p q r : R} (h : p ^ 2 + q * r = 1) :
    (!![p, q; r, -p] * u * !![p, q; r, -p]).trace • 1 - !![p, q; r, -p] * u * !![p, q; r, -p] =
      u - (u * !![p, q; r, -p]).trace • !![p, q; r, -p] := by
  have e := reflection_aux' (u 0 0) (u 0 1) (u 1 0) (u 1 1) p q r
  rw [← Matrix.eta_fin_two u, h, sub_self, zero_smul] at e
  exact sub_eq_zero.mp e

/-- The reflection of page 5 sends `σ` to `-σ`. -/
theorem reflection_self {p q r : R} (h : p ^ 2 + q * r = 1) :
    !![p, q; r, -p] - (!![p, q; r, -p] * !![p, q; r, -p]).trace • !![p, q; r, -p] =
      -!![p, q; r, -p] := by
  have ht : (!![p, q; r, -p] * !![p, q; r, -p] : Matrix (Fin 2) (Fin 2) R).trace = 2 := by
    rw [Matrix.mul_fin_two, trace_fin_two_of]
    linear_combination 2 * h
  rw [ht, two_smul]
  abel

/-! ## Page 10: the invariant forms `a z² + b xy` -/

/-- **Page 10, (5)–(6).** The matrix of `Q = a z² + b xy` written on the page has determinant
`-2ab²`, so the half-discriminant is `-ab²`; `Q` is regular iff `a` and `b` are invertible. -/
@[montpellier "77, 10"]
theorem det_Q (a b : R) : !![0, b, 0; b, 0, 0; 0, 0, 2 * a].det = 2 * (-(a * b ^ 2)) := by
  simp [det_fin_three]
  ring

/-- **Page 10, (6).** The page's value `δ(Q) = 2ab²` is not the determinant of its matrix:
for `a = b = 1` over `ℤ` the determinant is `-2`. -/
@[montpellier "77, 10"]
theorem page10_fails :
    ¬ ∀ a b : ℤ, (!![0, b, 0; b, 0, 0; 0, 0, 2 * a] : Matrix (Fin 3) (Fin 3) ℤ).det =
      2 * a * b ^ 2 := by
  intro h
  have := h 1 1
  rw [det_Q] at this
  norm_num at this

/-- **Page 10, (8).** At a vertex `(ζⁱ, ζ⁻ⁱ, 1)`, `Q = a z² + b xy` takes the value `a + b`. -/
@[montpellier "77, 10"]
theorem Q_vertex (a b : R) (ζ : Rˣ) (i : ℤ) :
    a * 1 ^ 2 + b * (((ζ ^ i : Rˣ) : R) * ((ζ ^ (-i) : Rˣ) : R)) = a + b := by
  rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  ring

/-! ## Page 12: the determinant `Δ(ζ)` -/

/-- **Page 12.** The `5 × 5` determinant of the page, the conditions for a conic through the
five vertices `(ζⁱ, ζ⁻ⁱ)`, `-2 ≤ i ≤ 2`, is `(α - 2)⁵ (α + 2)² α (α + 1)²` with
`α = ζ + ζ⁻¹`. This answers « Étudier la multiplicité dudit déterminant ? »: it is invertible
exactly when `α (α² - 4) (α + 1)` is, the divisibility the page guesses. -/
@[montpellier "77, 12"]
theorem det_five {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0) :
    (!![1, 1, 1, 1, 1; ζ ^ 2, ζ⁻¹ ^ 2, ζ, ζ⁻¹, 1; ζ⁻¹ ^ 2, ζ ^ 2, ζ⁻¹, ζ, 1;
        ζ ^ 4, ζ⁻¹ ^ 4, ζ ^ 2, ζ⁻¹ ^ 2, 1; ζ⁻¹ ^ 4, ζ ^ 4, ζ⁻¹ ^ 2, ζ ^ 2, 1] :
        Matrix (Fin 5) (Fin 5) K).det =
      (ζ + ζ⁻¹ - 2) ^ 5 * (ζ + ζ⁻¹ + 2) ^ 2 * (ζ + ζ⁻¹) * (ζ + ζ⁻¹ + 1) ^ 2 := by
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp
  ring

/-! ## Pages 13–14: the principal form -/

/-- **Page 13, (5)–(6').** The homogenised principal form `x² + y² - αxy - xz - yz` has the
matrix of the page, of determinant `-2(α + 2)`; its half-discriminant is `-(α + 2)`. -/
@[montpellier "77, 13"]
theorem det_q0 (α : R) : !![2, -α, -1; -α, 2, -1; -1, -1, 0].det = 2 * (-(α + 2)) := by
  simp [det_fin_three]
  ring

/-- **Page 14, (7)–(8).** If `ζ ζ' = 1` and `α = ζ + ζ'`, then
`x² + y² - αxy = (x - ζ y)(x - ζ' y)`. -/
@[montpellier "77, 14"]
theorem q0_factor {ζ ζ' α : R} (h : ζ * ζ' = 1) (hα : α = ζ + ζ') (x y : R) :
    x ^ 2 + y ^ 2 - α * x * y = (x - ζ * y) * (x - ζ' * y) := by
  subst hα
  linear_combination (-(y ^ 2)) * h

/-! ## Page 18: conics circumscribed to a regular polygon -/

/-- The affine conic `a x² + b xy + c y² + u x + v y + d` of page 18. -/
def conic (a b c u v d x y : R) : R := a * x ^ 2 + b * x * y + c * y ^ 2 + u * x + v * y + d

/-- The universal conic `q₀ = (x² - x) + (y² - y) - α xy` of page 18, (2). -/
def q0 (α x y : R) : R := (x ^ 2 - x) + (y ^ 2 - y) - α * x * y

/-- **Page 18.** Through `s₀ = (0, 0)`, `s₁ = (1, 0)`, `s₋₁ = (0, 1)` the conic is
`a(x² - x) + c(y² - y) + bxy`, and its values at `s₂ = (1 + α, 1)`, `s₋₂ = (1, 1 + α)` are
`(1 + α)(αa + b)` and `(1 + α)(αc + b)`. -/
@[montpellier "77, 18"]
theorem conic_values (a b c α : R) :
    conic a b c (-a) (-c) 0 (1 + α) 1 = (1 + α) * (α * a + b) ∧
      conic a b c (-a) (-c) 0 1 (1 + α) = (1 + α) * (α * c + b) := by
  constructor <;> (simp only [conic]; ring)

/-- **Page 18, corrected.** If `1 + α` (no triangle) and `α` (no square) are invertible, a conic
through the five vertices `s₀, s₁, s₋₁, s₂, s₋₂` is `a q₀`. -/
@[montpellier "77, 18"]
theorem conic_unique {a b c u v d α : R} (h1 : IsUnit (1 + α)) (hα : IsUnit α)
    (h0 : conic a b c u v d 0 0 = 0) (h1' : conic a b c u v d 1 0 = 0)
    (hm1 : conic a b c u v d 0 1 = 0) (h2 : conic a b c u v d (1 + α) 1 = 0)
    (hm2 : conic a b c u v d 1 (1 + α) = 0) :
    ∀ x y, conic a b c u v d x y = a * q0 α x y := by
  simp only [conic] at h0 h1' hm1 h2 hm2
  have hd : d = 0 := by linear_combination h0
  have hu : u = -a := by linear_combination h1' - h0
  have hv : v = -c := by linear_combination hm1 - h0
  subst hd hu hv
  have hb : α * a + b = 0 := by
    have : (1 + α) * (α * a + b) = 0 := by linear_combination h2
    exact (h1.mul_right_eq_zero).mp this
  have hc : α * c + b = 0 := by
    have : (1 + α) * (α * c + b) = 0 := by linear_combination hm2
    exact (h1.mul_right_eq_zero).mp this
  have hac : c = a := by
    have : α * (c - a) = 0 := by linear_combination hc - hb
    exact sub_eq_zero.mp ((hα.mul_right_eq_zero).mp this)
  subst hac
  intro x y
  simp only [conic, q0]
  linear_combination (x * y) * hb

/-- **Page 18, as written.** « Si `α - 1` inv. » does not give `b = -αa`: for `α = -1` (the
triangle) over `ℚ`, `α - 1 = -2` is invertible and the conic `xy` passes through the five points,
with `b = 1 ≠ -αa = 0`. The factor in play is `1 + α`, as the line above on the page has it. -/
@[montpellier "77, 18"]
theorem page18_fails :
    ∃ α a b c : ℚ, IsUnit (α - 1) ∧ conic a b c (-a) (-c) 0 (1 + α) 1 = 0 ∧
      conic a b c (-a) (-c) 0 1 (1 + α) = 0 ∧ b ≠ -α * a := by
  refine ⟨-1, 0, 1, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num [conic]

/-- **Page 18.** `q₀` is invariant under the rotation `u(x, y) = (1 - y + αx, x)` of the
universal coordinates and under the symmetry `(x, y) ↦ (y, x)`. -/
@[montpellier "77, 18"]
theorem q0_invariant (α x y : R) :
    q0 α (1 - y + α * x) x = q0 α x y ∧ q0 α y x = q0 α x y := by
  constructor <;> (simp only [q0]; ring)

/-! ## Page 19: the tangent plane along `D_ζ` -/

/-- **Page 19.** With `ζ ζ' = 1`, `α = ζ + ζ'`, the matrix of page 13 applied to `(1, ζ, 0)`
gives `A = 1 - ζ²`, `B = ζ - ζ' = -ζ'(1 - ζ)(1 + ζ)`, `C = -(1 + ζ)`; so the tangent plane is
`(1 + ζ)((1 - ζ)x - ζ'(1 - ζ)y - z) = 0`. -/
@[montpellier "77, 19"]
theorem tangent_plane {ζ ζ' α : R} (h : ζ * ζ' = 1) (hα : α = ζ + ζ') :
    2 * 1 + -α * ζ + -1 * 0 = (1 + ζ) * (1 - ζ) ∧
      -α * 1 + 2 * ζ + -1 * 0 = (1 + ζ) * (-ζ' * (1 - ζ)) ∧
      -1 * 1 + -1 * ζ + 0 * 0 = (1 + ζ) * (-1) := by
  subst hα
  refine ⟨by linear_combination -h, by linear_combination (-ζ) * h, by ring⟩

/-! ## Pages 89–116: `2 × 2` matrices of trace `0` -/

/-- For `u, v` of trace `0`, `uv + vu = Tr(uv)` (the identity behind (4) and (8), p. 89). -/
theorem anticomm_trace (a b c e f g : R) :
    !![a, b; c, -a] * !![e, f; g, -e] + !![e, f; g, -e] * !![a, b; c, -a] =
      (!![a, b; c, -a] * !![e, f; g, -e]).trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

/-- **Page 89, (4) and (8).** For `u, v, w` of trace `0`, `Tr([u, v] w) = 2 Tr(uvw)`. -/
@[montpellier "77, 89"]
theorem trace_commutator_mul (a b c e f g p q r : R) :
    ((!![a, b; c, -a] * !![e, f; g, -e] - !![e, f; g, -e] * !![a, b; c, -a]) *
        !![p, q; r, -p]).trace =
      2 * (!![a, b; c, -a] * !![e, f; g, -e] * !![p, q; r, -p]).trace := by
  simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  ring

/-- **Pages 93 and 115, (21 bis), over any commutative ring.** On the matrices of trace `0`,
with `q = -det` and `φ(x, y) = q(x + y) - q(x) - q(y)`:
`q([x, y]) = -4 q(x) q(y) + φ(x, y)²`. -/
@[montpellier "77, 93"]
theorem commutator_det (a b c e f g : R) :
    -(!![a, b; c, -a] * !![e, f; g, -e] - !![e, f; g, -e] * !![a, b; c, -a]).det =
      -4 * (-(!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) R).det) * (-(!![e, f; g, -e]).det) +
        (-(!![a, b; c, -a] + !![e, f; g, -e]).det + (!![a, b; c, -a]).det +
          (!![e, f; g, -e]).det) ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

/-- **Page 114.** For `α, β` of trace `0`, `Tr(αβ) - [α, β] = 2βα`: the rank-one endomorphism
with kernel the line of `α` and image that of `β` when they are nilpotent. In particular the
formula vanishes on the diagonal (`α = β` nilpotent gives `2α² = 0`). -/
@[montpellier "77, 114"]
theorem F_M_eq (a b c e f g : R) :
    (!![a, b; c, -a] * !![e, f; g, -e]).trace • (1 : Matrix (Fin 2) (Fin 2) R) -
        (!![a, b; c, -a] * !![e, f; g, -e] - !![e, f; g, -e] * !![a, b; c, -a]) =
      (2 : R) • (!![e, f; g, -e] * !![a, b; c, -a]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

/-! ## Page 116: the boxed identity -/

/-- **Page 116, corrected.** For all `2 × 2` matrices `u, v` over a commutative ring,
`det[u, v] + (det u)(Tr v)² + (det v)(Tr u)² - 4(det u)(det v) + (Tr uv)² - Tr(uv) Tr u Tr v = 0`.
The page has minus signs before the second and third terms, from `det(u - s) = s² + det u`
in its (3), where `det u - s²` is right. -/
@[montpellier "77, 116"]
theorem page116_identity (u v : Matrix (Fin 2) (Fin 2) R) :
    (u * v - v * u).det + u.det * v.trace ^ 2 + v.det * u.trace ^ 2 - 4 * u.det * v.det +
        (u * v).trace ^ 2 - (u * v).trace * u.trace * v.trace = 0 := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  ring

/-- **Page 116, the box as written.** With `- (det v)(Tr u)²` (both transcriptions) and either
sign before `(det u)(Tr v)²` (ours reads `-`, the second transcription hesitates), the boxed
identity fails for `u = v = 1` over `ℤ`. -/
@[montpellier "77, 116"]
theorem page116_fails (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ¬ ∀ u v : Matrix (Fin 2) (Fin 2) ℤ,
      (u * v - v * u).det + ε * u.det * v.trace ^ 2 - v.det * u.trace ^ 2 - 4 * u.det * v.det +
        (u * v).trace ^ 2 - (u * v).trace * u.trace * v.trace = 0 := by
  intro h
  have h1 := h 1 1
  simp only [mul_one, sub_self, det_zero, det_one, trace_one, Fintype.card_fin] at h1
  rcases hε with rfl | rfl <;> norm_num at h1

end Grothendieck.Folder77Conics
