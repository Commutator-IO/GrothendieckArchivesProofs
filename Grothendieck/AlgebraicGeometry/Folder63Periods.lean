/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 63, pages 65–76: periods, quasi-periods and the two splittings of `H¹_dR`

On pages 65–76 of folder 63 (his hand, ink) he compares, for `y² = x³ + γ₄x + γ₆` over `ℂ`, the
algebraic splitting `(ω, η)`, `ω = dx/2y`, `η = xω`, of the forms of the second kind with the
Hodge splitting `(ω, ω̄)`. Everything is done here on periods: a closed 1-form `θ` on the torus
`ℂ/(ℤω₁ + ℤω₂)` is known in cohomology by its two periods `(θ₁, θ₂)`, complex conjugation acts on
them, and `∫ θ ∧ φ = θ₁φ₂ − θ₂φ₁` (Riemann's bilinear relation). This is the linear algebra of the
pages; Mathlib has the Weierstrass `℘` but neither `ζ`, nor quasi-periods, nor the de Rham
cohomology of a torus, so the passage from forms to periods is not formalised.

## Main results

* p. 65: the normalisation `x = ω⁻²x₂`, `y = ω⁻³y₃`, `γ₄ = ω⁻⁴g₄`, `γ₆ = ω⁻⁶g₆` keeps
  the equation (`p65_normalisation`); `dy = (3x² + γ₄)ω` once `dx = 2yω` (`p65_dy`, for any
  derivation, up to the factor `2y`; `p65_dy_div` once `2y` is a non-zero-divisor). The page's
  `x` and `y` are `℘` and `℘'/2` (`p65_x_y`), and `y² = x³ + γ₄x + γ₆` with `γ₄ = −g₂/4`,
  `γ₆ = −g₃/4` (`p65_curve`); the uniformisation `X^an ≃ ℂ/E` is not in Mathlib.
* p. 66: `η + αω = βω̄` forces `α = −(ω̄₁η₂ − ω̄₂η₁)/(ω̄₁ω₂ − ω̄₂ω₁)` (`p66_alpha`), the
  denominator is `2i|ω₁|² Im τ` (`p66_denominator`), and `αω²` does not depend on `ω`
  (`p66_alpha_scale`).
* p. 68: the summand `1/(a(a − ω₁)) − 1/a² = ω₁/(a²(a − ω₁))` (`p68_summand`), the two separated
  terms (`p68_pair`) and their limit `−3/ω₁²` as `u → 0` (`p68_limit`).
* p. 70: the combination of the two series, term by term (`p70_term`, `p70_corner`,
  `p70_minus_three`); in `τ = ω₂/ω₁` the page drops the factor 3 of the middle term
  (`p70_tau_middle`, `p70_page_middle_ne`) and the sign of the last term of the summand
  (`p70_tau_summand`, `p70_page_summand_ne`).
* pp. 72–74: `∫ ω ∧ ω̄` is purely imaginary (`p72_beta_imaginary`) and equals
  `−2i|ω₁|² Im τ = |ω₁|²(τ̄ − τ)` (`p74_beta`).
* pp. 74–76: with `ω̄ = αω + βη`, `ρ = −(1/2i)∫ω∧ω̄`, `σ = −(1/2i)∫η∧η̄`, `c = ∫ω∧η`:
  `4ρσ = |c|²(αᾱ − 1)` (`p74_four_rho_sigma`). The page's `4ρσ = 1 − αᾱ` and its consequence
  `0 ≤ αᾱ ≤ 1` (p. 76) fail in this setting for `ω = (1, i)`, `η = (1, 1 + i)`, `c = 1`,
  `α = 1 + 2i`, `β = −2i`, `ρ = 1` (`p74_page_false`; `p76_page_false`, with every condition of
  pp. 72–74; `p76_bound_false`, the bare inequality). For the curve itself (`η = x dx/2y`) the
  page's identity fails too (at `τ = i`, `α = 0` and `σ < 0`), which is not formalised: it needs
  the quasi-periods.
* p. 76: replacing `ω` by `ζω`, `ζ¹² = 1`, multiplies `α` by `ζ̄/ζ`, a sixth root of unity
  (`p76_alpha_scale`, `p76_sixth_root`).

## References

* A. Grothendieck, folder 63, pp. 65–76; transcription `transcripts/63/batch-04.fr.tex`; the
  second transcription (Book I) agrees on the formulas checked here (pp. 65, 70, 74, 76;
  scan = page + 1); modernised reading `transcripts/63/63.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder63Periods

open Complex ComplexConjugate Filter Topology

/-! ### Page 65 -/

/-- **Page 65**: `x = ω⁻²x₂`, `y = ω⁻³y₃`, `γ₄ = ω⁻⁴g₄`, `γ₆ = ω⁻⁶g₆` turn `y₃² = x₂³ + g₄x₂ + g₆`
into `y² = x³ + γ₄x + γ₆`. -/
@[montpellier "63, 65"]
theorem p65_normalisation {K : Type*} [Field K] (x₂ y₃ g₄ g₆ w : K)
    (h : y₃ ^ 2 = x₂ ^ 3 + g₄ * x₂ + g₆) :
    (w⁻¹ ^ 3 * y₃) ^ 2 = (w⁻¹ ^ 2 * x₂) ^ 3 + (w⁻¹ ^ 4 * g₄) * (w⁻¹ ^ 2 * x₂) + w⁻¹ ^ 6 * g₆ := by
  linear_combination w⁻¹ ^ 6 * h

/-- **Page 65**: from `y² = x³ + γ₄x + γ₆` and `dx = 2yω`, `2y dy = 2y (3x² + γ₄) ω`, for any
derivation `d` (the page then divides by `2y`). -/
@[montpellier "63, 65"]
theorem p65_dy {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M] (d : Derivation R A M) (x y : A) (γ₄ γ₆ : R)
    (ω : M) (h : y ^ 2 = x ^ 3 + algebraMap R A γ₄ * x + algebraMap R A γ₆)
    (hx : d x = (2 * y) • ω) :
    (2 * y) • d y = (2 * y) • ((3 * x ^ 2 + algebraMap R A γ₄) • ω) := by
  have h' := congrArg d h
  simp only [Derivation.leibniz_pow, map_add, Derivation.leibniz, Derivation.map_algebraMap,
    smul_zero, add_zero, hx, Nat.reduceSub, pow_one, ← Nat.cast_smul_eq_nsmul A, smul_smul,
    Nat.cast_ofNat] at h'
  rw [h', smul_smul, ← add_smul]
  congr 1
  ring

/-- **Page 65** (the boxed `dy = (3x² + γ₄)ω`): the division by `2y` of `p65_dy`, wherever `2y`
is a non-zero-divisor on `M` (for the differentials of the function field over a field of
characteristic `≠ 2`, as soon as `y ≠ 0`). -/
@[montpellier "63, 65"]
theorem p65_dy_div {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M] (d : Derivation R A M) (x y : A) (γ₄ γ₆ : R)
    (ω : M) (h : y ^ 2 = x ^ 3 + algebraMap R A γ₄ * x + algebraMap R A γ₆)
    (hx : d x = (2 * y) • ω) (hy : IsSMulRegular M (2 * y)) :
    d y = (3 * x ^ 2 + algebraMap R A γ₄) • ω :=
  hy (p65_dy d x y γ₄ γ₆ ω h hx)

/-- **Page 65**: `x = 1/z² + Σ' [1/(z − a)² − 1/a²]` is Mathlib's `℘` (its term `a = 0` is
`1/z²`), and `y = −Σ_a 1/(z − a)³` (the page's `−1/z³` is the term `a = 0`) is `℘'/2`. -/
@[montpellier "63, 65"]
theorem p65_x_y (L : PeriodPair) (z : ℂ) :
    HasSum (fun a : L.lattice => 1 / (z - a) ^ 2 - 1 / (a : ℂ) ^ 2) (L.weierstrassP z) ∧
      HasSum (fun a : L.lattice => -(1 / (z - a) ^ 3)) (L.derivWeierstrassP z / 2) := by
  refine ⟨L.hasSum_weierstrassP z, ?_⟩
  convert (L.hasSum_derivWeierstrassP z).div_const 2 using 2 with a
  ring

/-- **Page 65**: with `x = ℘(z)`, `y = ℘'(z)/2` the curve is `y² = x³ + γ₄x + γ₆`, with
`γ₄ = −g₂/4`, `γ₆ = −g₃/4` (left blank on the page). -/
@[montpellier "63, 65"]
theorem p65_curve (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    (L.derivWeierstrassP z / 2) ^ 2 =
      L.weierstrassP z ^ 3 + (-L.g₂ / 4) * L.weierstrassP z + (-L.g₃ / 4) := by
  rw [div_pow, L.derivWeierstrassP_sq z hz]
  ring

/-! ### Page 66 -/

/-- The coefficient `α` of page 66. -/
noncomputable def alphaP (ω₁ ω₂ η₁ η₂ : ℂ) : ℂ :=
  -(conj ω₁ * η₂ - conj ω₂ * η₁) / (conj ω₁ * ω₂ - conj ω₂ * ω₁)

/-- **Page 66**: if `η + αω = βω̄` on both periods, then
`α = −(ω̄₁η₂ − ω̄₂η₁)/(ω̄₁ω₂ − ω̄₂ω₁)`. -/
@[montpellier "63, 66"]
theorem p66_alpha {ω₁ ω₂ η₁ η₂ α β : ℂ} (hden : conj ω₁ * ω₂ - conj ω₂ * ω₁ ≠ 0)
    (h₁ : η₁ + α * ω₁ = β * conj ω₁) (h₂ : η₂ + α * ω₂ = β * conj ω₂) :
    α = alphaP ω₁ ω₂ η₁ η₂ := by
  rw [alphaP, eq_div_iff hden]
  linear_combination conj ω₁ * h₂ - conj ω₂ * h₁

/-- **Page 66, margin**: the denominator is `2i|ω₁|² Im τ`, `τ = ω₂/ω₁`. -/
@[montpellier "63, 66"]
theorem p66_denominator {ω₁ τ : ℂ} :
    conj ω₁ * (τ * ω₁) - conj (τ * ω₁) * ω₁ = 2 * I * (normSq ω₁ : ℂ) * τ.im := by
  have h₁ : ω₁ * conj ω₁ = (normSq ω₁ : ℂ) := mul_conj ω₁
  have h₂ : τ - conj τ = (2 * τ.im : ℝ) * I := sub_conj τ
  rw [map_mul]
  push_cast at h₂
  linear_combination (τ - conj τ) * h₁ + (normSq ω₁ : ℂ) * h₂

/-- **Page 66, NB**: `ϖ = αω²` is canonical: replacing `ω` by `λω` replaces `η = xω` by
`λ⁻¹η`, and `α` by `λ⁻²α`. -/
@[montpellier "63, 66"]
theorem p66_alpha_scale {ω₁ ω₂ η₁ η₂ l : ℂ} (hl : l ≠ 0)
    (hden : conj ω₁ * ω₂ - conj ω₂ * ω₁ ≠ 0) :
    alphaP (l * ω₁) (l * ω₂) (l⁻¹ * η₁) (l⁻¹ * η₂) * l ^ 2 = alphaP ω₁ ω₂ η₁ η₂ := by
  have hl' : conj l ≠ 0 := (map_ne_zero _).2 hl
  simp only [alphaP, map_mul]
  rw [show conj l * conj ω₁ * (l * ω₂) - conj l * conj ω₂ * (l * ω₁) =
      conj l * l * (conj ω₁ * ω₂ - conj ω₂ * ω₁) by ring]
  field_simp

/-! ### Page 68 -/

/-- **Page 68**: the summand at `u = 0`. -/
@[montpellier "63, 68"]
theorem p68_summand {a ω : ℂ} (ha : a ≠ 0) (haω : a - ω ≠ 0) :
    1 / (a * (a - ω)) - 1 / a ^ 2 = ω / (a ^ 2 * (a - ω)) := by
  field_simp
  ring

/-- **Page 68**: the terms `a = 0` and `a = ω₁`, set apart, add up to `2/((u + ω₁)(u − ω₁))`. -/
@[montpellier "63, 68"]
theorem p68_pair {u ω : ℂ} (hu : u ≠ 0) (h₁ : u + ω ≠ 0) (h₂ : u - ω ≠ 0) :
    1 / (u * (u + ω)) + 1 / ((u - ω) * u) = 2 / ((u + ω) * (u - ω)) := by
  field_simp
  ring

/-- **Page 68**: as `u → 0` the separated terms, with the `−1/ω₁²` of `a = ω₁`, tend to
`−3/ω₁²`. -/
@[montpellier "63, 68"]
theorem p68_limit {ω : ℂ} (hω : ω ≠ 0) :
    Tendsto (fun u : ℂ => 2 / ((u + ω) * (u - ω)) - 1 / ω ^ 2) (𝓝 0) (𝓝 (-3 / ω ^ 2)) := by
  have hden : (0 + ω) * (0 - ω) ≠ 0 := by simpa using hω
  have hc : ContinuousAt (fun u : ℂ => 2 / ((u + ω) * (u - ω)) - 1 / ω ^ 2) 0 := by
    fun_prop (disch := exact hden)
  convert hc.tendsto using 2
  simp only [zero_add, zero_sub, mul_neg]
  field_simp
  ring

/-! ### Page 70 -/

/-- **Page 70**: the `(m, n)` terms of `ω̄₁η₂` and `ω̄₂η₁` combine into `N_{m,n}/D_{m,n}` (with
`|ω|² = ω̄ω`). -/
@[montpellier "63, 70"]
theorem p70_term {ω₁ ω₂ : ℂ} (m n : ℂ) (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0)
    (ha : m * ω₁ + n * ω₂ ≠ 0) (ha₁ : (m - 1) * ω₁ + n * ω₂ ≠ 0)
    (ha₂ : m * ω₁ + (n - 1) * ω₂ ≠ 0) :
    conj ω₁ * (ω₂ ^ 2 * (1 / (m * ω₁ + n * ω₂) ^ 2 * (1 / (m * ω₁ + (n - 1) * ω₂)))) -
        conj ω₂ * (ω₁ ^ 2 * (1 / (m * ω₁ + n * ω₂) ^ 2 * (1 / ((m - 1) * ω₁ + n * ω₂)))) =
      (conj ω₁ * ω₁ * ((m - 1) * ω₂ ^ 2 + n * (ω₂ ^ 3 / ω₁)) -
          conj ω₂ * ω₂ * ((n - 1) * ω₁ ^ 2 + m * (ω₁ ^ 3 / ω₂))) /
        ((m * ω₁ + n * ω₂) ^ 2 * ((m - 1) * ω₁ + n * ω₂) * (m * ω₁ + (n - 1) * ω₂)) := by
  have e : conj ω₁ * ω₁ * ((m - 1) * ω₂ ^ 2 + n * (ω₂ ^ 3 / ω₁)) -
      conj ω₂ * ω₂ * ((n - 1) * ω₁ ^ 2 + m * (ω₁ ^ 3 / ω₂)) =
      conj ω₁ * ω₂ ^ 2 * ((m - 1) * ω₁ + n * ω₂) - conj ω₂ * ω₁ ^ 2 * (m * ω₁ + (n - 1) * ω₂) := by
    field_simp
    ring
  rw [e]
  generalize m * ω₁ + n * ω₂ = a at *
  generalize (m - 1) * ω₁ + n * ω₂ = a₁ at *
  generalize m * ω₁ + (n - 1) * ω₂ = a₂ at *
  field_simp

/-- **Page 70**: the two terms `(0, 1)` of `η₁` and `(1, 0)` of `η₂`, under the brace. -/
@[montpellier "63, 70"]
theorem p70_corner {ω₁ ω₂ : ℂ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (h : ω₁ - ω₂ ≠ 0) :
    conj ω₁ * ω₂ ^ 2 * (1 / (ω₁ ^ 2 * (ω₁ - ω₂))) - conj ω₂ * ω₁ ^ 2 * (1 / (ω₂ ^ 2 * (ω₂ - ω₁))) =
      (conj ω₁ * ω₂ ^ 4 + conj ω₂ * ω₁ ^ 4) / (ω₁ ^ 2 * ω₂ ^ 2 * (ω₁ - ω₂)) := by
  have h' : ω₂ - ω₁ ≠ 0 := fun e => h (by linear_combination -e)
  field_simp
  ring

/-- **Page 70**: `−3(ω̄₁/ω₂ − ω̄₂/ω₁) = −3(|ω₁|² − |ω₂|²)/(ω₁ω₂)`. -/
@[montpellier "63, 70"]
theorem p70_minus_three {ω₁ ω₂ : ℂ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    -3 * (conj ω₁ / ω₂ - conj ω₂ / ω₁) = -3 * (conj ω₁ * ω₁ - conj ω₂ * ω₂) / (ω₁ * ω₂) := by
  field_simp

/-- The middle term in `τ`, correctly: `−3 (|ω₁|²/ω₁²)(1 − |τ|²)/τ` for `ω₂ = τω₁`. -/
theorem p70_tau_middle {ω₁ τ : ℂ} (h₁ : ω₁ ≠ 0) (hτ : τ ≠ 0) :
    -3 * (conj ω₁ * ω₁ - conj (τ * ω₁) * (τ * ω₁)) / (ω₁ * (τ * ω₁)) =
      -3 * (conj ω₁ * ω₁ / ω₁ ^ 2) * ((1 - conj τ * τ) / τ) := by
  rw [map_mul]
  field_simp

/-- **Page 70**: the page writes the middle term as `−(|ω₁|²/ω₁²)(1 − |τ|²)/τ`, without the
factor 3 that the line before has: the page's term is a third of the true one, and differs from it
as soon as `|τ| ≠ 1`. -/
@[montpellier "63, 70"]
theorem p70_page_middle_ne {ω₁ τ : ℂ} (h₁ : ω₁ ≠ 0) (hτ : τ ≠ 0) (hτ1 : normSq τ ≠ 1) :
    -(conj ω₁ * ω₁ / ω₁ ^ 2) * ((1 - conj τ * τ) / τ) ≠
      -3 * (conj ω₁ * ω₁ - conj (τ * ω₁) * (τ * ω₁)) / (ω₁ * (τ * ω₁)) := by
  rw [p70_tau_middle h₁ hτ]
  have hω : conj ω₁ * ω₁ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h₁) h₁
  have hn : 1 - conj τ * τ ≠ 0 := by
    rw [mul_comm, mul_conj, sub_ne_zero]
    exact_mod_cast hτ1.symm
  intro h
  have : 2 * (conj ω₁ * ω₁ / ω₁ ^ 2 * ((1 - conj τ * τ) / τ)) = 0 := by
    linear_combination h
  simp [hω, hn, hτ, h₁] at this

/-- The summand in `τ`, correctly: its numerator ends in `− m|τ|²τ⁻¹`. -/
theorem p70_tau_summand {ω₁ τ : ℂ} (m n : ℂ) (h₁ : ω₁ ≠ 0) (hτ : τ ≠ 0) :
    (conj ω₁ * ω₁ * ((m - 1) * (τ * ω₁) ^ 2 + n * ((τ * ω₁) ^ 3 / ω₁)) -
        conj (τ * ω₁) * (τ * ω₁) * ((n - 1) * ω₁ ^ 2 + m * (ω₁ ^ 3 / (τ * ω₁)))) /
        ((m * ω₁ + n * (τ * ω₁)) ^ 2 * ((m - 1) * ω₁ + n * (τ * ω₁)) *
          (m * ω₁ + (n - 1) * (τ * ω₁))) =
      conj ω₁ * ω₁ / ω₁ ^ 2 *
        (((m - 1) * τ ^ 2 + n * τ ^ 3 - (n - 1) * (conj τ * τ) - m * (conj τ * τ) * τ⁻¹) /
          ((m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ))) := by
  rw [map_mul]
  have e : (m * ω₁ + n * (τ * ω₁)) ^ 2 * ((m - 1) * ω₁ + n * (τ * ω₁)) *
      (m * ω₁ + (n - 1) * (τ * ω₁)) =
      ω₁ ^ 4 * ((m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ)) := by ring
  rw [e]
  field_simp
  ring

/-- **Page 70**: the page's summand, with `+ m|τ|²τ⁻¹`, differs from the true one by
`(|ω₁|²/ω₁²) 2m|τ|²τ⁻¹/D`, which is not zero for `m ≠ 0`. -/
@[montpellier "63, 70"]
theorem p70_page_summand_ne {ω₁ τ : ℂ} (m n : ℂ) (h₁ : ω₁ ≠ 0) (hτ : τ ≠ 0) (hm : m ≠ 0)
    (hD : (m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ) ≠ 0) :
    conj ω₁ * ω₁ / ω₁ ^ 2 *
        (((m - 1) * τ ^ 2 + n * τ ^ 3 - (n - 1) * (conj τ * τ) + m * (conj τ * τ) * τ⁻¹) /
          ((m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ))) ≠
      conj ω₁ * ω₁ / ω₁ ^ 2 *
        (((m - 1) * τ ^ 2 + n * τ ^ 3 - (n - 1) * (conj τ * τ) - m * (conj τ * τ) * τ⁻¹) /
          ((m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ))) := by
  intro h
  have hω : conj ω₁ * ω₁ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h₁) h₁
  have hτ' : conj τ * τ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hτ) hτ
  have : conj ω₁ * ω₁ / ω₁ ^ 2 * (2 * m * (conj τ * τ) * τ⁻¹ /
      ((m + n * τ) ^ 2 * ((m - 1) + n * τ) * (m + (n - 1) * τ))) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h]
    ring
  simp only [mul_eq_zero, div_eq_zero_iff, hD, or_false, inv_eq_zero, hτ, hm, hω, hτ',
    pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, h₁, not_false_eq_true] at this

/-! ### Pages 72–74: the Hodge form on periods -/

/-- `∫ θ ∧ φ` on periods. -/
def wedge (θ φ : ℂ × ℂ) : ℂ := θ.1 * φ.2 - θ.2 * φ.1

/-- Complex conjugation on periods. -/
def cj (θ : ℂ × ℂ) : ℂ × ℂ := (conj θ.1, conj θ.2)

/-- **Page 72**: `β = ∫ ω ∧ ω̄` is purely imaginary, `β + β̄ = 0`. -/
@[montpellier "63, 72"]
theorem p72_beta_imaginary (ω : ℂ × ℂ) : wedge ω (cj ω) + conj (wedge ω (cj ω)) = 0 := by
  simp only [wedge, cj, map_sub, map_mul, conj_conj]
  ring

/-- **Page 74**: `β(ω, ω) = ∫ ω ∧ ω̄ = −2i|ω₁|² Im τ = |ω₁|²(τ̄ − τ)`, `ω₂ = τω₁`. -/
@[montpellier "63, 74"]
theorem p74_beta (ω₁ τ : ℂ) :
    wedge (ω₁, τ * ω₁) (cj (ω₁, τ * ω₁)) = -2 * I * (normSq ω₁ : ℂ) * τ.im ∧
      wedge (ω₁, τ * ω₁) (cj (ω₁, τ * ω₁)) = (normSq ω₁ : ℂ) * (conj τ - τ) := by
  have h₁ : ω₁ * conj ω₁ = (normSq ω₁ : ℂ) := mul_conj ω₁
  have h₂ : τ - conj τ = (2 * τ.im : ℝ) * I := sub_conj τ
  push_cast at h₂
  simp only [wedge, cj, map_mul]
  constructor
  · linear_combination (conj τ - τ) * h₁ - (normSq ω₁ : ℂ) * h₂
  · linear_combination (conj τ - τ) * h₁

/-- `ρ = −(1/2i) ∫ ω ∧ ω̄`. -/
noncomputable def rho (ω : ℂ × ℂ) : ℂ := -(1 / (2 * I)) * wedge ω (cj ω)

/-- **Pages 74–76**: with `ω̄ = αω + βη` (page 72) and `c = ∫ ω ∧ η`,
`4ρσ = |c|²(αᾱ − 1)`, where `σ = −(1/2i) ∫ η ∧ η̄`. The page has `4ρσ = 1 − αᾱ`: one global
sign, for every normalisation of the pairing. The corrected form, not the page's statement. -/
theorem p74_four_rho_sigma {ω η : ℂ × ℂ} {α β : ℂ} (hβ : β ≠ 0)
    (h₁ : conj ω.1 = α * ω.1 + β * η.1) (h₂ : conj ω.2 = α * ω.2 + β * η.2) :
    4 * rho ω * rho η = conj (wedge ω η) * wedge ω η * (conj α * α - 1) := by
  obtain ⟨w₁, w₂⟩ := ω
  obtain ⟨e₁, e₂⟩ := η
  simp only at h₁ h₂
  have hβ' : conj β ≠ 0 := (map_ne_zero _).2 hβ
  have k₁ : w₁ = conj α * conj w₁ + conj β * conj e₁ := by
    simpa using congrArg conj h₁
  have k₂ : w₂ = conj α * conj w₂ + conj β * conj e₂ := by
    simpa using congrArg conj h₂
  have he₁ : e₁ = (conj w₁ - α * w₁) / β := by
    rw [eq_div_iff hβ]; linear_combination -h₁
  have he₂ : e₂ = (conj w₂ - α * w₂) / β := by
    rw [eq_div_iff hβ]; linear_combination -h₂
  have hE₁ : conj e₁ = (w₁ - conj α * conj w₁) / conj β := by
    rw [eq_div_iff hβ']; linear_combination -k₁
  have hE₂ : conj e₂ = (w₂ - conj α * conj w₂) / conj β := by
    rw [eq_div_iff hβ']; linear_combination -k₂
  simp only [rho, wedge, cj, map_sub, map_mul, hE₁, hE₂]
  rw [he₁, he₂]
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **Page 74**: the page's `4ρσ = 1 − αᾱ` (with the pairing normalised, `∫ ω ∧ η = 1`) fails in
the setting of page 72: `ω = (1, i)`, `η = (1, 1 + i)`, `α = 1 + 2i`, `β = −2i`. -/
@[montpellier "63, 74"]
theorem p74_page_false :
    let ω : ℂ × ℂ := (1, I)
    let η : ℂ × ℂ := (1, 1 + I)
    conj ω.1 = (1 + 2 * I) * ω.1 + (-2 * I) * η.1 ∧
      conj ω.2 = (1 + 2 * I) * ω.2 + (-2 * I) * η.2 ∧ wedge ω η = 1 ∧
      4 * rho ω * rho η ≠ 1 - conj (1 + 2 * I) * (1 + 2 * I) := by
  intro ω η
  have e₁ : conj ω.1 = (1 + 2 * I) * ω.1 + (-2 * I) * η.1 := by
    norm_num [ω, η, Complex.ext_iff]
  have e₂ : conj ω.2 = (1 + 2 * I) * ω.2 + (-2 * I) * η.2 := by
    norm_num [ω, η, Complex.ext_iff]
  have key := p74_four_rho_sigma (ω := ω) (η := η) (α := 1 + 2 * I) (β := -2 * I)
    (by norm_num [Complex.ext_iff]) e₁ e₂
  have hw : wedge ω η = 1 := by norm_num [wedge, ω, η, Complex.ext_iff]
  refine ⟨e₁, e₂, hw, ?_⟩
  rw [key, hw]
  have hc : conj (1 + 2 * I) * (1 + 2 * I) = 5 := by norm_num [Complex.ext_iff]
  rw [hc]
  norm_num

/-- **Page 76**: « Ainsi `0 ≤ αᾱ ≤ 1` » fails in the same example: `αᾱ = 5`. The bare
inequality; `p76_page_false` states it inside the setting of page 72. -/
@[montpellier "63, 76"]
theorem p76_bound_false : ¬ (normSq (1 + 2 * I) ≤ 1) := by
  norm_num [normSq_apply]

/-- **Page 76**: « Ainsi `0 ≤ αᾱ ≤ 1` » fails inside the setting of page 72, under every condition
the pages impose: `ω̄ = αω + βη` on both periods, `β` purely imaginary (page 72), `ρ > 0`
(page 74) and `∫ ω ∧ η = 1`; there `4ρσ = c̄c(αᾱ − 1) = 4` (`p74_four_rho_sigma`) and
`αᾱ = 5`. -/
@[montpellier "63, 76"]
theorem p76_page_false :
    let ω : ℂ × ℂ := (1, I)
    let η : ℂ × ℂ := (1, 1 + I)
    let α : ℂ := 1 + 2 * I
    let β : ℂ := -2 * I
    conj ω.1 = α * ω.1 + β * η.1 ∧ conj ω.2 = α * ω.2 + β * η.2 ∧ β + conj β = 0 ∧
      rho ω = 1 ∧ wedge ω η = 1 ∧ 4 * rho ω * rho η = 4 ∧ ¬ (normSq α ≤ 1) := by
  intro ω η α β
  obtain ⟨e₁, e₂, hw, -⟩ := p74_page_false
  have key := p74_four_rho_sigma (ω := ω) (η := η) (α := α) (β := β)
    (by norm_num [β, Complex.ext_iff]) e₁ e₂
  have hc : conj α * α = 5 := by norm_num [α, Complex.ext_iff]
  have hr : rho ω = 1 := by
    simp only [rho, wedge, cj, ω, map_one, conj_I]
    field_simp
    ring
  refine ⟨e₁, e₂, by norm_num [β, Complex.ext_iff], hr, hw, ?_, p76_bound_false⟩
  rw [key, hw, hc]
  norm_num

/-- **Page 76**: replacing `ω` by `lω` and `η` by `l⁻¹η` (which keeps `∫ ω ∧ η`) replaces `α` by
`(l̄/l)α` and `β` by `l̄lβ`. -/
@[montpellier "63, 76"]
theorem p76_alpha_scale {ω η : ℂ × ℂ} {α β l : ℂ} (hl : l ≠ 0)
    (h₁ : conj ω.1 = α * ω.1 + β * η.1) :
    conj (l * ω.1) = (conj l / l * α) * (l * ω.1) + (conj l * l * β) * (l⁻¹ * η.1) := by
  rw [map_mul, h₁]
  field_simp

/-- **Page 76**: for `ζ¹² = 1`, `ζ̄/ζ` is a sixth root of unity of modulus 1: normalising
`ω¹² = Δ` fixes `α` up to a sixth root of unity, so `(α/|α|)⁶` is canonical. -/
@[montpellier "63, 76"]
theorem p76_sixth_root {ζ : ℂ} (hζ : ζ ^ 12 = 1) : (conj ζ / ζ) ^ 6 = 1 ∧ ‖conj ζ / ζ‖ = 1 := by
  have hn : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ 12 = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have hz : ζ ≠ 0 := by rintro rfl; simp at hn
  have hc : conj ζ = ζ⁻¹ := by
    rw [inv_def, normSq_eq_norm_sq, hn]; simp
  refine ⟨?_, ?_⟩
  · have h6 : ζ ^ 6 * ζ ^ 6 = 1 := by rw [← pow_add]; exact hζ
    have hz6 : ζ ^ 6 ≠ 0 := pow_ne_zero 6 hz
    rw [hc, div_pow, inv_pow, div_eq_one_iff_eq hz6, inv_eq_of_mul_eq_one_right h6]
  · rw [norm_div, norm_conj, hn, div_one]

end Grothendieck.Folder63Periods
