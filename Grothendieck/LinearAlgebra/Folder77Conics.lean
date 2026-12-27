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
  `reflection_formula'`); it sends `σ` to `-σ` (`reflection_self`). Conjugation by
  `σ = diag(1, -1)` has eigenvalues `1, -1`, each twice (`conj_diag`), and is not a reflection
  `u ↦ u - ℓ(u) v` when `4 ≠ 0` (`conj_not_reflection`).
* Pages 7–11, over a field, `ζ⁴ ≠ 1`: a nonzero ternary form quasi-invariant under the rotation
  and the symmetry is invariant and is `C z² + D xy` (`quasi_invariant_ternary`,
  `quasi_invariant_nondeg`); with the vertices on it, it is a multiple of `z² - xy`
  (`circumscribed_unique`). With only `ζ² ≠ 1`, as the facsimile of p. 10 reads, the same holds
  for non-degenerate forms (`quasi_invariant_nondeg_of_sq`, `circumscribed_unique_of_sq`). On
  the square, `x² - y²` vanishes at the vertices and `xy` is `±1`
  on the opposite pairs (`square_vertices`).
* Page 10: the matrix of `Q = a z² + b xy` has determinant `-2ab²` (`det_Q`); the page's
  `δ(Q) = 2ab²` fails (`page10_fails`). `Q` takes the value `a + b` at the vertices
  `(ζⁱ, ζ⁻ⁱ, 1)` (`Q_vertex`).
* Page 12, « Étudier la multiplicité dudit déterminant ? »: the `5 × 5` determinant is
  `Δ(ζ) = (α - 2)⁵ (α + 2)² α (α + 1)²`, `α = ζ + ζ⁻¹` (`det_five`).
* Page 13: the homogenised principal form has determinant `-2(α + 2)` (`det_q0`); page 14:
  `x² + y² - αxy = (x - ζy)(x - ζ⁻¹y)` (`q0_factor`).
* Page 17, over a field: binary quasi-invariant forms on the translations are multiples of `xy`
  if `α` and `α² - 4` are invertible (`quasi_invariant_binary`); for `ζ² = -1`, of `xy`,
  `x² + y²` or `x² - y²` (`quasi_invariant_square`), with the values `±2` and `0`
  (`square_values`).
* Page 18: the values of a conic through `s₀, s₁, s₋₁` at `s₂, s₋₂` (`conic_values`); if `1 + α`
  and `α` are invertible, a conic through the five vertices is `a q₀` (`conic_unique`); the
  page's condition « `α - 1` inversible » does not suffice (`page18_fails`, the triangle);
  `q₀` is invariant under the rotation and the symmetry (`q0_invariant`).
* Page 19: the tangent plane along `D_ζ` (`tangent_plane`).
* Pages 89–116, for `2 × 2` matrices of trace `0`: `uv + vu = Tr(uv)` (`anticomm_trace`),
  `Tr([u, v] w) = 2 Tr(uvw)` (`trace_commutator_mul`), (21 bis)
  `q([x, y]) = -4 q(x) q(y) + φ(x, y)²` for `q = -det` over any commutative ring
  (`commutator_det`), and `Tr(αβ) - [α, β] = 2βα` (`F_M_eq`, p. 114). Page 101, characteristic
  `2`: `[x, y] = φ(x, y) · 1` (`page101`, `polar_trace_zero`).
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

/-- **Page 5.** Conjugation by `σ = diag(1, -1)` fixes `1` and `σ` and changes the sign of the
matrices anticommuting with `σ`: its eigenvalues are `1` and `-1`, each twice. -/
@[montpellier "77, 5"]
theorem conj_diag (a b c d : R) :
    !![1, 0; 0, -1] * !![a, b; c, d] * !![1, 0; 0, -1] = !![a, -b; -c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Page 5.** « ce n'est pas une réflexion de `M` »: if `4 ≠ 0`, conjugation by
`σ = diag(1, -1)` is not of the form `u ↦ u - ℓ(u) v`, for any function `ℓ` and any `v`. -/
@[montpellier "77, 5"]
theorem conj_not_reflection (h4 : (4 : R) ≠ 0) :
    ¬ ∃ (ℓ : Matrix (Fin 2) (Fin 2) R → R) (v : Matrix (Fin 2) (Fin 2) R), ∀ u,
      !![1, 0; 0, -1] * u * !![1, 0; 0, -1] = u - ℓ u • v := by
  rintro ⟨ℓ, v, h⟩
  have h1 := h !![0, 1; 0, 0]
  have h2 := h !![0, 0; 1, 0]
  rw [conj_diag] at h1 h2
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 1) 0
  have e3 := congrFun (congrFun h2 1) 0
  have e4 := congrFun (congrFun h2 0) 1
  simp only [neg_zero, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, zero_sub, zero_eq_neg] at e1 e2 e3 e4
  apply h4
  linear_combination (-(ℓ !![0, 0; 1, 0] * v 1 0)) * e1 + (ℓ !![0, 0; 1, 0] * v 0 1) * e2 -
    2 * e3

/-! ## Pages 7–11: quasi-invariant forms under the dihedral group

Over a field `K` with `ζ ≠ 0`, in the diagonal coordinates of page 7: the rotation is
`u(x, y, z) = (ζx, ζ⁻¹y, z)`, the symmetry `σ(x, y, z) = (y, x, z)`; a form `Q` is
quasi-invariant if `Q ∘ u = λQ` and `Q ∘ σ = μQ`, invariant if `λ = μ = 1`. -/

section Dihedral

variable {K : Type*} [Field K]

/-- The ternary quadratic form `A x² + B y² + C z² + D xy + E xz + F yz`. -/
def tern (A B C D E F x y z : K) : K :=
  A * x ^ 2 + B * y ^ 2 + C * z ^ 2 + D * x * y + E * x * z + F * y * z

/-- The half-discriminant of `tern A B C D E F`: half the determinant of the matrix of its polar
form. -/
def ternDisc (A B C D E F : K) : K :=
  4 * A * B * C + D * E * F - A * F ^ 2 - B * E ^ 2 - C * D ^ 2

/-- The matrix of the polar form of `tern A B C D E F` has determinant `2 · ternDisc`. -/
theorem det_tern (A B C D E F : K) :
    !![2 * A, D, E; D, 2 * B, F; E, F, 2 * C].det = 2 * ternDisc A B C D E F := by
  simp [det_fin_three, ternDisc]
  ring

/-- **Pages 7–8.** Let `ζ ≠ 0` with `ζ⁴ ≠ 1` (so `ζ ≠ ±1` and `ζ² ≠ -1`; `ζ³ = 1` is allowed, as
on p. 8). A nonzero ternary form `Q` that is quasi-invariant under the rotation
`u(x, y, z) = (ζx, ζ⁻¹y, z)` and the symmetry `σ(x, y, z) = (y, x, z)` (`Q ∘ u = λQ`,
`Q ∘ σ = μQ`) is invariant (`λ = μ = 1`) and is `C z² + D xy`. -/
@[montpellier "77, 7–8"]
theorem quasi_invariant_ternary {ζ l m A B C D E F : K} (hζ : ζ ≠ 0) (h4 : ζ ^ 4 ≠ 1)
    (hQ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0)
    (hu : ∀ x y z, tern A B C D E F (ζ * x) (ζ⁻¹ * y) z = l * tern A B C D E F x y z)
    (hσ : ∀ x y z, tern A B C D E F y x z = m * tern A B C D E F x y z) :
    l = 1 ∧ m = 1 ∧ A = 0 ∧ B = 0 ∧ E = 0 ∧ F = 0 := by
  have h2 : ζ ^ 2 ≠ 1 := fun h => h4 (by rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, h, one_pow])
  have h1 : ζ ≠ 1 := fun h => h2 (by rw [h, one_pow])
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  have u1 := hu 1 0 0; have u2 := hu 0 1 0; have u3 := hu 0 0 1
  have u4 := hu 1 1 0; have u5 := hu 1 0 1; have u6 := hu 0 1 1
  have s1 := hσ 1 0 0; have s2 := hσ 0 1 0; have s3 := hσ 0 0 1
  have s4 := hσ 1 1 0; have s5 := hσ 1 0 1; have s6 := hσ 0 1 1
  simp only [tern] at u1 u2 u3 u4 u5 u6 s1 s2 s3 s4 s5 s6
  have eA : A * ζ ^ 2 = l * A := by linear_combination u1
  have eB : B * ζ⁻¹ ^ 2 = l * B := by linear_combination u2
  have eC : C = l * C := by linear_combination u3
  have eD : D = l * D := by linear_combination u4 - u1 - u2 - D * hz
  have eE : E * ζ = l * E := by linear_combination u5 - u1 - u3
  have eF : F * ζ⁻¹ = l * F := by linear_combination u6 - u2 - u3
  have fB : B = m * A := by linear_combination s1
  have fA : A = m * B := by linear_combination s2
  have fC : C = m * C := by linear_combination s3
  have fD : D = m * D := by linear_combination s4 - s1 - s2
  have fF : F = m * E := by linear_combination s5 - s1 - s3
  have fE : E = m * F := by linear_combination s6 - s2 - s3
  have hi2 : ζ⁻¹ ^ 2 ≠ 1 := by
    rw [inv_pow]; exact fun h => h2 (by rw [inv_eq_one.mp h])
  have hi1 : ζ⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
  by_cases hCD : C ≠ 0 ∨ D ≠ 0
  · have hl : l = 1 := by
      rcases hCD with h | h
      · exact (mul_left_eq_self₀.mp eC.symm).resolve_right h
      · exact (mul_left_eq_self₀.mp eD.symm).resolve_right h
    have hm : m = 1 := by
      rcases hCD with h | h
      · exact (mul_left_eq_self₀.mp fC.symm).resolve_right h
      · exact (mul_left_eq_self₀.mp fD.symm).resolve_right h
    subst hl hm
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · have : A * (ζ ^ 2 - 1) = 0 := by linear_combination eA
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h2)
    · have : B * (ζ⁻¹ ^ 2 - 1) = 0 := by linear_combination eB
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hi2)
    · have : E * (ζ - 1) = 0 := by linear_combination eE
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)
    · have : F * (ζ⁻¹ - 1) = 0 := by linear_combination eF
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hi1)
  · push Not at hCD
    obtain ⟨rfl, rfl⟩ := hCD
    exfalso
    by_cases hA : A = 0
    · have hB : B = 0 := by rw [fB, hA, mul_zero]
      by_cases hE : E = 0
      · have hF : F = 0 := by rw [fF, hE, mul_zero]
        simp [hA, hB, hE, hF] at hQ
      · have hm2 : m ^ 2 = 1 := by
          have : E * (m ^ 2 - 1) = 0 := by linear_combination -fE - m * fF
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hE)
        have hF : F ≠ 0 := fun h => hE (by rw [fE, h, mul_zero])
        have hl : l = ζ := by
          have : E * (ζ - l) = 0 := by linear_combination eE
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hE)).symm
        have : F * (ζ⁻¹ - l) = 0 := by linear_combination eF
        have hl' := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hF)
        apply h2
        rw [hl] at hl'
        calc ζ ^ 2 = ζ * ζ := by ring
          _ = ζ⁻¹ * ζ := by rw [hl']
          _ = 1 := inv_mul_cancel₀ hζ
    · have hm2 : m ^ 2 = 1 := by
        have : A * (m ^ 2 - 1) = 0 := by linear_combination -fA - m * fB
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA)
      have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm2
      have hB : B ≠ 0 := by rw [fB]; exact mul_ne_zero hm0 hA
      have hl : l = ζ ^ 2 := by
        have : A * (ζ ^ 2 - l) = 0 := by linear_combination eA
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA)).symm
      have : B * (ζ⁻¹ ^ 2 - l) = 0 := by linear_combination eB
      have hl' := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hB)
      apply h4
      rw [hl] at hl'
      calc ζ ^ 4 = ζ ^ 2 * ζ ^ 2 := by ring
        _ = ζ⁻¹ ^ 2 * ζ ^ 2 := by rw [hl']
        _ = (ζ⁻¹ * ζ) ^ 2 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hζ, one_pow]

/-- **Pages 9–10, the square.** At the vertices `(±1, ±1)`, `x² - y² = (x - y)(x + y)` vanishes
(the conic `x² - y² = 0` is the two diagonals) and `xy` takes the value `1` at
`s₀ = (1, 1)`, `s₂ = (-1, -1)` and `-1` at `s₁ = (-1, 1)`, `s₃ = (1, -1)`. -/
@[montpellier "77, 9–10"]
theorem square_vertices (x y : R) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    x ^ 2 - y ^ 2 = (x - y) * (x + y) ∧ x ^ 2 - y ^ 2 = 0 ∧
      (1 : R) * 1 = 1 ∧ (-1 : R) * 1 = -1 ∧ (-1 : R) * -1 = 1 ∧ (1 : R) * -1 = -1 := by
  refine ⟨by ring, by rw [hx, hy, sub_self], by ring, by ring, by ring, by ring⟩

/-- **Page 10.** If `ζ⁴ - 1` is invertible, a quasi-invariant form that is non-degenerate
(half-discriminant `≠ 0`) is invariant and is a combination of `z²` and `xy`. -/
@[montpellier "77, 10"]
theorem quasi_invariant_nondeg {ζ l m A B C D E F : K} (hζ : ζ ≠ 0) (h4 : ζ ^ 4 ≠ 1)
    (hd : ternDisc A B C D E F ≠ 0)
    (hu : ∀ x y z, tern A B C D E F (ζ * x) (ζ⁻¹ * y) z = l * tern A B C D E F x y z)
    (hσ : ∀ x y z, tern A B C D E F y x z = m * tern A B C D E F x y z) :
    l = 1 ∧ m = 1 ∧ ∀ x y z, tern A B C D E F x y z = C * z ^ 2 + D * x * y := by
  have hQ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [ternDisc] at hd
  obtain ⟨hl, hm, rfl, rfl, rfl, rfl⟩ := quasi_invariant_ternary hζ h4 hQ hu hσ
  exact ⟨hl, hm, fun x y z => by simp only [tern]; ring⟩

/-- **Pages 10–11, (8)–(9).** If `ζ⁴ - 1` is invertible, a non-degenerate quasi-invariant form
vanishing at the vertices `(ζⁱ, ζ⁻ⁱ, 1)` is a nonzero multiple of `z² - xy`: the invariant
circumscribed conic is unique. -/
@[montpellier "77, 10–11"]
theorem circumscribed_unique {ζ l m A B C D E F : K} (hζ : ζ ≠ 0) (h4 : ζ ^ 4 ≠ 1)
    (hd : ternDisc A B C D E F ≠ 0)
    (hu : ∀ x y z, tern A B C D E F (ζ * x) (ζ⁻¹ * y) z = l * tern A B C D E F x y z)
    (hσ : ∀ x y z, tern A B C D E F y x z = m * tern A B C D E F x y z)
    (hv : ∀ i : ℕ, tern A B C D E F (ζ ^ i) (ζ⁻¹ ^ i) 1 = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x y z, tern A B C D E F x y z = c * (z ^ 2 - x * y) := by
  obtain ⟨-, -, hQ⟩ := quasi_invariant_nondeg hζ h4 hd hu hσ
  have h0 := hv 0
  rw [hQ] at h0
  have hD : D = -C := by linear_combination h0
  refine ⟨C, fun hC => hd ?_, fun x y z => by rw [hQ, hD]; ring⟩
  have hQ' := quasi_invariant_ternary hζ h4 (by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [ternDisc] at hd) hu hσ
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := hQ'
  simp [ternDisc, hC, hD]
/-- **Page 10, as on the facsimile** (« `ζ² − 1` inv. i.e. `(α² − 4)` inv. »). If only
`ζ² ≠ 1`, a non-degenerate quasi-invariant form is still invariant and is `C z² + D xy`: when
`ζ⁴ = 1` the extra quasi-invariant forms `A x² + B y²` of the square are degenerate. -/
@[montpellier "77, 10"]
theorem quasi_invariant_nondeg_of_sq {ζ l m A B C D E F : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1)
    (hd : ternDisc A B C D E F ≠ 0)
    (hu : ∀ x y z, tern A B C D E F (ζ * x) (ζ⁻¹ * y) z = l * tern A B C D E F x y z)
    (hσ : ∀ x y z, tern A B C D E F y x z = m * tern A B C D E F x y z) :
    l = 1 ∧ m = 1 ∧ ∀ x y z, tern A B C D E F x y z = C * z ^ 2 + D * x * y := by
  have h1 : ζ ≠ 1 := fun h => h2 (by rw [h, one_pow])
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  have u1 := hu 1 0 0; have u2 := hu 0 1 0; have u3 := hu 0 0 1
  have u4 := hu 1 1 0; have u5 := hu 1 0 1; have u6 := hu 0 1 1
  have s1 := hσ 1 0 0; have s2 := hσ 0 1 0; have s3 := hσ 0 0 1
  have s4 := hσ 1 1 0; have s5 := hσ 1 0 1
  simp only [tern] at u1 u2 u3 u4 u5 u6 s1 s2 s3 s4 s5
  have eA : A * ζ ^ 2 = l * A := by linear_combination u1
  have eB : B * ζ⁻¹ ^ 2 = l * B := by linear_combination u2
  have eC : C = l * C := by linear_combination u3
  have eD : D = l * D := by linear_combination u4 - u1 - u2 - D * hz
  have eE : E * ζ = l * E := by linear_combination u5 - u1 - u3
  have eF : F * ζ⁻¹ = l * F := by linear_combination u6 - u2 - u3
  have fB : B = m * A := by linear_combination s1
  have fA : A = m * B := by linear_combination s2
  have fC : C = m * C := by linear_combination s3
  have fD : D = m * D := by linear_combination s4 - s1 - s2
  have fF : F = m * E := by linear_combination s5 - s1 - s3
  have hi2 : ζ⁻¹ ^ 2 ≠ 1 := by
    rw [inv_pow]; exact fun h => h2 (by rw [inv_eq_one.mp h])
  have hi1 : ζ⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
  by_cases hCD : C ≠ 0 ∨ D ≠ 0
  · have hl : l = 1 := by
      rcases hCD with h | h
      · exact (mul_left_eq_self₀.mp eC.symm).resolve_right h
      · exact (mul_left_eq_self₀.mp eD.symm).resolve_right h
    have hm : m = 1 := by
      rcases hCD with h | h
      · exact (mul_left_eq_self₀.mp fC.symm).resolve_right h
      · exact (mul_left_eq_self₀.mp fD.symm).resolve_right h
    subst hl hm
    have hA : A = 0 := by
      have : A * (ζ ^ 2 - 1) = 0 := by linear_combination eA
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h2)
    have hB : B = 0 := by
      have : B * (ζ⁻¹ ^ 2 - 1) = 0 := by linear_combination eB
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hi2)
    have hE : E = 0 := by
      have : E * (ζ - 1) = 0 := by linear_combination eE
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)
    have hF : F = 0 := by
      have : F * (ζ⁻¹ - 1) = 0 := by linear_combination eF
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hi1)
    subst hA hB hE hF
    exact ⟨rfl, rfl, fun x y z => by simp only [tern]; ring⟩
  · exfalso
    push Not at hCD
    obtain ⟨rfl, rfl⟩ := hCD
    apply hd
    by_cases hA : A = 0
    · have hB : B = 0 := by rw [fB, hA, mul_zero]
      simp [ternDisc, hA, hB]
    · have hl : l = ζ ^ 2 := by
        have : A * (ζ ^ 2 - l) = 0 := by linear_combination eA
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA)).symm
      have hE : E = 0 := by
        have : E * (ζ * (1 - ζ)) = 0 := by linear_combination eE + E * hl
        exact (mul_eq_zero.mp this).resolve_right
          (mul_ne_zero hζ (sub_ne_zero.mpr (Ne.symm h1)))
      have hF : F = 0 := by rw [fF, hE, mul_zero]
      simp [ternDisc, hE, hF]

/-- **Pages 10–11, as on the facsimile.** If `ζ² ≠ 1`, a non-degenerate quasi-invariant form
vanishing at the vertices `(ζⁱ, ζ⁻ⁱ, 1)` is a nonzero multiple of `z² - xy`. -/
@[montpellier "77, 10–11"]
theorem circumscribed_unique_of_sq {ζ l m A B C D E F : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1)
    (hd : ternDisc A B C D E F ≠ 0)
    (hu : ∀ x y z, tern A B C D E F (ζ * x) (ζ⁻¹ * y) z = l * tern A B C D E F x y z)
    (hσ : ∀ x y z, tern A B C D E F y x z = m * tern A B C D E F x y z)
    (hv : ∀ i : ℕ, tern A B C D E F (ζ ^ i) (ζ⁻¹ ^ i) 1 = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x y z, tern A B C D E F x y z = c * (z ^ 2 - x * y) := by
  obtain ⟨-, -, hQ⟩ := quasi_invariant_nondeg_of_sq hζ h2 hd hu hσ
  have h0 := hv 0
  rw [hQ] at h0
  have hD : D = -C := by linear_combination h0
  refine ⟨C, fun hC => hd ?_, fun x y z => by rw [hQ, hD]; ring⟩
  have hd' : ternDisc A B C D E F = ternDisc 0 0 C D 0 0 := by
    have e := fun x y z => (hQ x y z).trans (by simp only [tern]; ring :
      C * z ^ 2 + D * x * y = tern 0 0 C D 0 0 x y z)
    have hA := e 1 0 0; have hB := e 0 1 0; have hE := e 1 0 1; have hF := e 0 1 1
    simp only [tern] at hA hB hE hF
    have hA' : A = 0 := by linear_combination hA
    have hB' : B = 0 := by linear_combination hB
    have hE' : E = 0 := by linear_combination hE - hA
    have hF' : F = 0 := by linear_combination hF - hB
    rw [hA', hB', hE', hF']
  rw [hd']
  simp [ternDisc, hC]

end Dihedral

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

/-! ## Page 17: quasi-invariant forms on the translations -/

section Translations

variable {K : Type*} [Field K]

/-- The binary form `A x² + B y² + D xy` on the translations. -/
def bin (A B D x y : K) : K := A * x ^ 2 + B * y ^ 2 + D * x * y

/-- If `α = ζ + ζ⁻¹` and `α² - 4` are invertible, `ζ⁴ ≠ 1`. -/
theorem zeta_four_ne_one {ζ : K} (hζ : ζ ≠ 0) (hα : ζ + ζ⁻¹ ≠ 0)
    (hα4 : (ζ + ζ⁻¹) ^ 2 - 4 ≠ 0) : ζ ^ 4 ≠ 1 := by
  intro h
  have key : (ζ * (ζ + ζ⁻¹)) * (ζ ^ 2 * ((ζ + ζ⁻¹) ^ 2 - 4)) = (ζ ^ 4 - 1) * (ζ ^ 2 - 1) := by
    field_simp
    ring
  rw [h, sub_self, zero_mul] at key
  exact mul_ne_zero (mul_ne_zero hζ hα) (mul_ne_zero (pow_ne_zero 2 hζ) hα4) key

/-- **Page 17.** If `α` and `α² - 4` are invertible, a nonzero binary form on the translations
quasi-invariant under `u` and `σ` is a multiple of `xy` (and is invariant). -/
@[montpellier "77, 17"]
theorem quasi_invariant_binary {ζ l m A B D : K} (hζ : ζ ≠ 0) (hα : ζ + ζ⁻¹ ≠ 0)
    (hα4 : (ζ + ζ⁻¹) ^ 2 - 4 ≠ 0) (hQ : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hu : ∀ x y, bin A B D (ζ * x) (ζ⁻¹ * y) = l * bin A B D x y)
    (hσ : ∀ x y, bin A B D y x = m * bin A B D x y) :
    l = 1 ∧ m = 1 ∧ A = 0 ∧ B = 0 := by
  have h := quasi_invariant_ternary (l := l) (m := m) (A := A) (B := B) (C := 0) (D := D) (E := 0)
    (F := 0) hζ
    (zeta_four_ne_one hζ hα hα4) (by tauto)
    (fun x y z => by have := hu x y; simp only [tern, bin] at this ⊢; linear_combination this)
    (fun x y z => by have := hσ x y; simp only [tern, bin] at this ⊢; linear_combination this)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Page 17, the square `α = 0`.** If `ζ² = -1` and `2 ≠ 0`, a nonzero binary form
quasi-invariant under `u` and `σ` is a multiple of `xy`, or of `x² + y²` or `x² - y²`. -/
@[montpellier "77, 17"]
theorem quasi_invariant_square {ζ l m A B D : K} (hζ : ζ ^ 2 = -1) (h2 : (2 : K) ≠ 0)
    (hQ : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hu : ∀ x y, bin A B D (ζ * x) (ζ⁻¹ * y) = l * bin A B D x y)
    (hσ : ∀ x y, bin A B D y x = m * bin A B D x y) :
    (A = 0 ∧ B = 0) ∨ (D = 0 ∧ (B = A ∨ B = -A)) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hi : ζ⁻¹ ^ 2 = -1 := by rw [inv_pow, hζ, inv_neg, inv_one]
  have u1 := hu 1 0; have u2 := hu 0 1; have u3 := hu 1 1
  have s1 := hσ 1 0; have s2 := hσ 0 1; have s3 := hσ 1 1
  simp only [bin] at u1 u2 u3 s1 s2 s3
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  have eA : -A = l * A := by linear_combination u1 - A * hζ
  have eB : -B = l * B := by linear_combination u2 - B * hi
  have eD : D = l * D := by linear_combination u3 - u1 - u2 - D * hz
  have fB : B = m * A := by linear_combination s1
  have fA : A = m * B := by linear_combination s2
  by_cases hD : D = 0
  · right
    refine ⟨hD, ?_⟩
    by_cases hA : A = 0
    · exfalso
      have hB : B = 0 := by rw [fB, hA, mul_zero]
      tauto
    · have hm2 : (m - 1) * (m + 1) = 0 := by
        have : A * (m ^ 2 - 1) = 0 := by linear_combination -fA - m * fB
        rw [← (mul_eq_zero.mp this).resolve_left hA]; ring
      rcases mul_eq_zero.mp hm2 with h | h
      · left; rw [fB, sub_eq_zero.mp h, one_mul]
      · right; rw [fB, eq_neg_of_add_eq_zero_left h]; ring
  · left
    have hl : l = 1 := (mul_left_eq_self₀.mp eD.symm).resolve_right hD
    subst hl
    constructor
    · have : 2 * A = 0 := by linear_combination -eA
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : 2 * B = 0 := by linear_combination -eB
      exact (mul_eq_zero.mp this).resolve_left h2

/-- **Page 17.** If `ζ² = -1`, at the vertex `(ζⁱ, ζ⁻ⁱ)` the form `x² + y²` takes the value
`2 (-1)ⁱ` (that is `2` and `α² - 2 = -2`) and `x² - y²` the value `0`. -/
@[montpellier "77, 17"]
theorem square_values {ζ : K} (hζ : ζ ^ 2 = -1) (i : ℕ) :
    (ζ ^ i) ^ 2 + (ζ⁻¹ ^ i) ^ 2 = 2 * (-1) ^ i ∧ (ζ ^ i) ^ 2 - (ζ⁻¹ ^ i) ^ 2 = 0 := by
  have hi : ζ⁻¹ ^ 2 = -1 := by rw [inv_pow, hζ, inv_neg, inv_one]
  rw [← pow_mul, ← pow_mul, mul_comm i 2, pow_mul, pow_mul, hζ, hi]
  constructor <;> ring

end Translations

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

/-- The polar form of `q = -det` on matrices of trace `0`: `φ(x, y) = 2pp' + qr' + q'r`. -/
theorem polar_trace_zero (p q r p' q' r' : R) :
    -(!![p, q; r, -p] + !![p', q'; r', -p']).det + (!![p, q; r, -p]).det +
      (!![p', q'; r', -p']).det = 2 * p * p' + q * r' + q' * r := by
  simp [det_fin_two]
  ring

/-- **Page 101.** In characteristic `2`, for `2 × 2` matrices of trace `0`,
`[x, y] = φ(x, y) H` with `H = 1`, a basis of the centre, and `q(1) = -det 1 = 1`; with (21 bis)
(`commutator_det`) this gives `q([x, y]) = φ(x, y)²`. -/
@[montpellier "77, 101"]
theorem page101 (h2 : (2 : R) = 0) (p q r p' q' r' : R) :
    !![p, q; r, -p] * !![p', q'; r', -p'] - !![p', q'; r', -p'] * !![p, q; r, -p] =
      (2 * p * p' + q * r' + q' * r) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
    linear_combination (-(p * p') - q' * r) * h2
  · simp
    linear_combination (p * q' - q * p') * h2
  · simp
    linear_combination (r * p' - p * r') * h2
  · simp
    linear_combination (-(r' * q) - p * p') * h2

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
