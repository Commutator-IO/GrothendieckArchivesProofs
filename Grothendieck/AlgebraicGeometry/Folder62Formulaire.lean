/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62
import Grothendieck.Attr

/-!
# Folder 62, pages 13–56: the formulas of the old general draft

Folder 62, « Courbes elliptiques (généralités – vieille rédaction) », pages 3–57: an elliptic
curve over a base through the sheaves `𝓔ₙ = f_*(𝓛^{⊗n})`, its equation in a « base spéciale »,
the symmetry, the cubic of the 2-torsion, the cross-ratio and its six substitutions, the quotient
maps of `P¹` by `ℤ/3` and `𝔖₃`, and the invariant `j`. This file checks the formulas of those
pages; `Folder62.lean` already has the invariant `j(t)` of pages 35–47.

His letters are kept; on pages 8–16 his `x` has a pole of order 3 and his `y` of order 2.

## Main results

* p. 13: the automorphisms `(λ, diag(1, λ², λ³))` are the pairs `λ, μ` of units with
  `μ² = λ³` (`p13_mu_sq_eq_lambda_cube`, `p13_unique`).
* p. 15: the symmetry `x ↦ −x` changes `a, c` into `−a, −c` (`p15_symmetry`), so `a = c = 0`
  when 2 is a unit (`p15_a_c_zero`); then `Δ = 16 disc(y³ + ay² + by + c)`
  (`p15_discriminant`).
* p. 18: the boxed `b³/c² = 27(j − 1)/j` and the cubic `x³ + 27((j − 1)/j)(x + 1)` rest on
  `j = −27c²/(b³ − 27c²)`, false for the invariant of `x³ + bx + c` (`p18_page_j_false`,
  `p18_page_cubic_false`); corrected: `b³/c² = 27(1 − j)/4j` (`p18_corrected`) and the cubic
  `x³ + h(x + 1)`, `h = 27(1 − j)/4j` (`p18_cubic_corrected`).
* p. 20: `∏_{i ≠ j}(xᵢ − xⱼ) = ∏ f'(xᵢ)` (`p20_prod_deriv`); for `x³ + bx + c`,
  `∏(3xᵢ² + b) = 4b³ + 27c²` (`p20_prod`), not the `b³ − 27c²` boxed with a « ? »
  (`p20_page_false`).
* p. 22: `j` in terms of the roots (`p22_j_roots`), and `√(−27Δj) = −2a³ + 9ab − 27c`, whence
  `j = (27c + 2a³ − 9ab)²/(−27Δ)` (`p22_sqrt`, `p22_j`); the identity between the cross-ratio
  form and the roots holds up to sign for the cross-ratio of p. 24, exactly for its inverse
  (`p22_cross_ratio`, `p22_cross_ratio_inv`).
* p. 24: the « generic » curve `y² = 4x³ − h(x + 1)`, `h = 27j/(j − 12³)`, has invariant `j`
  (`p24_generic`); `t − 1`, `t + 1`, `2t − 1`, `t − 2` for `t = (x₃ − x₁)/(x₃ − x₂)`
  (`p24_cross_ratio`).
* p. 27: the table 3) a)–d) of `𝔖₃ = {1, φ, ψ, λ, μ, ν}`, as Möbius matrices up to sign, for
  the composition « first the left factor » (`p27_table_a` … `p27_table_d`), the conjugations
  4), 5) (`p27_conj`), and the three
  involutions as the only elements of order 2 (`p27_order_two`); `σ² = 1`, and `σ` commutes
  with `𝔖₃` without being in it (`p27_sigma`); `σ 0 = 2`, `σ 1 = −1` (`p29_sigma_values`).
  Over a field, a Möbius map permuting `0, 1, ∞` is one of the six (`p27_automorphisms`).
* p. 29: the fixed points `(1, −1)`, `(∞, ½)`, `(0, 2)` of `λ, μ, ν` and `Φ₆` for `φ`
  (`p29_fixed`), also the fixed points of `σ` (`p29_sigma_fixed`).
* pp. 37–39: `x'`, `x''` (`p37_roots`); `f(t)`, its expanded form and `f = v⁻¹hu`
  (`p37_f`); (10)–(11): `f² = j` (`p39_f_sq`); (12): `f(σt) f(t) = 1`, i.e. `σ' = 1/s`
  (`p39_sigma'`).
* p. 56: the weights `u ↦ λ²u`, `b ↦ λ⁴b`, `c ↦ λ⁶c` (`p56_weights`).

## Not formalised

Everything over a base: the sheaves `𝓔ₙ`, Riemann–Roch, ampleness, the embedding in
`P(𝓔₃)`, the representability of the functor of curves with a special base (pp. 3–14), Brauer–
Severi schemes, étale trisections, torsors and descent (pp. 15–16, 29–33, 41–53), and the
discriminant `δ` of a ternary cubic, which the page does not write.

## References

* A. Grothendieck, folder 62, pp. 13–56; transcription `transcripts/62/batch-0{1,2,3}.fr.tex`;
  the second transcription (Book I, scan = page + 1); modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Formulaire

/-! ### Page 13 -/

section Units

variable {R : Type*} [CommRing R]

/-- **Page 13**: the pairs `(λ', diag(1, λ'², λ'³))` are the diagonals `(1, λ, μ)` with
`μ² − λ³ = 0` (boxed): `μ² = λ³` iff `λ = u²`, `μ = u³` for a unit `u`. -/
@[montpellier "62, 13"]
theorem p13_mu_sq_eq_lambda_cube (l m : Rˣ) : m ^ 2 = l ^ 3 ↔ ∃ u : Rˣ, u ^ 2 = l ∧ u ^ 3 = m := by
  constructor
  · intro h
    refine ⟨m * l⁻¹, ?_, ?_⟩
    · rw [mul_pow, h, inv_pow]
      group
    · rw [mul_pow, inv_pow, pow_succ m 2, h, mul_comm (l ^ 3) m, mul_assoc, mul_inv_cancel,
        mul_one]
  · rintro ⟨u, rfl, rfl⟩
    rw [← pow_mul, ← pow_mul]

/-- **Page 13**: and `u = μ/λ` (his `λ = (μ/λ)²`, `μ = (μ/λ)³`). -/
@[montpellier "62, 13"]
theorem p13_unique {l m u : Rˣ} (h₂ : u ^ 2 = l) (h₃ : u ^ 3 = m) : u = m * l⁻¹ := by
  rw [← h₂, ← h₃]
  group

end Units

/-! ### Page 15 -/

section Symmetry

variable {R : Type*} [CommRing R]

/-- **Page 15**: transforming `x² = y³ + axy + by² + cx + dy + e` by `x ↦ −x` gives
`x² = y³ − axy + by² − cx + dy + e`. -/
@[montpellier "62, 15"]
theorem p15_symmetry (a b c d e x y : R) :
    ((-x) ^ 2 = y ^ 3 + a * (-x) * y + b * y ^ 2 + c * (-x) + d * y + e) ↔
      (x ^ 2 = y ^ 3 - a * x * y + b * y ^ 2 - c * x + d * y + e) := by
  constructor <;> intro h <;> linear_combination h

/-- **Page 15**: « en comparant on trouve `a = c = 0` »: if the symmetry preserves the
equation (the two right-hand sides agree as functions) and 2 is a unit, then `a = c = 0`. -/
@[montpellier "62, 15"]
theorem p15_a_c_zero (h2 : IsUnit (2 : R)) (a b c d e : R)
    (h : ∀ x y : R, y ^ 3 + a * x * y + b * y ^ 2 + c * x + d * y + e =
      y ^ 3 - a * x * y + b * y ^ 2 - c * x + d * y + e) : a = 0 ∧ c = 0 := by
  have h10 := h 1 0
  have h11 := h 1 1
  have hc : 2 * c = 0 := by linear_combination h10
  have hc' : c = 0 := h2.mul_right_eq_zero.1 hc
  refine ⟨h2.mul_right_eq_zero.1 ?_, hc'⟩
  linear_combination h11 - hc

/-- **Page 15**: for `x² = y³ + ay² + by + c` (Mathlib's `⟨0, a, 0, b, c⟩`), the discriminant is
`16` times that of `P(y) = y³ + ay² + by + c`, i.e. `16 ∏(yᵢ − yⱼ)²`: « `δ ≠ 0` ne fait
qu'exprimer que les solutions de `P(y)` sont distinctes ». -/
@[montpellier "62, 15"]
theorem p15_discriminant (a b c y₁ y₂ y₃ : R) (h₁ : y₁ + y₂ + y₃ = -a)
    (h₂ : y₁ * y₂ + y₂ * y₃ + y₃ * y₁ = b) (h₃ : y₁ * y₂ * y₃ = -c) :
    (⟨0, a, 0, b, c⟩ : WeierstrassCurve R).Δ =
      16 * ((y₁ - y₂) * (y₂ - y₃) * (y₃ - y₁)) ^ 2 := by
  obtain rfl : a = -(y₁ + y₂ + y₃) := by linear_combination h₁
  obtain rfl : b = y₁ * y₂ + y₂ * y₃ + y₃ * y₁ := h₂.symm
  obtain rfl : c = -(y₁ * y₂ * y₃) := by linear_combination h₃
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

end Symmetry

/-! ### Pages 18, 20, 22, 24: the cubic and its invariant -/

section Cubic

variable {K : Type*} [Field K]

/-- **Page 20**: `∏_{i ≠ j}(xᵢ − xⱼ) = ∏ᵢ f'(xᵢ)` for `f = (x − x₁)(x − x₂)(x − x₃)`. -/
@[montpellier "62, 20"]
theorem p20_prod_deriv (x₁ x₂ x₃ : K) :
    (x₁ - x₂) * (x₁ - x₃) * ((x₂ - x₁) * (x₂ - x₃)) * ((x₃ - x₁) * (x₃ - x₂)) =
      ((x₁ - x₂) * (x₁ - x₃)) * ((x₂ - x₁) * (x₂ - x₃)) * ((x₃ - x₁) * (x₃ - x₂)) := rfl

/-- **Page 20**: for `x³ + bx + c` with roots `xᵢ` (`a = 0`), `∏ f'(xᵢ) = ∏(3xᵢ² + b) =
4b³ + 27c²`. The corrected value of the box (the page has « `b³ − 27c²` ? »). Since
`∏ f'(xᵢ) = −disc`, the discriminant is `Δ = −(4b³ + 27c²)`, the value `jc` uses. -/
theorem p20_prod (b c x₁ x₂ x₃ : K) (h₁ : x₁ + x₂ + x₃ = 0)
    (h₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = b) (h₃ : x₁ * x₂ * x₃ = -c) :
    (3 * x₁ ^ 2 + b) * (3 * x₂ ^ 2 + b) * (3 * x₃ ^ 2 + b) = 4 * b ^ 3 + 27 * c ^ 2 := by
  obtain rfl : x₃ = -x₁ - x₂ := by linear_combination h₁
  obtain rfl : b = x₁ * x₂ + x₂ * (-x₁ - x₂) + (-x₁ - x₂) * x₁ := h₂.symm
  obtain rfl : c = -(x₁ * x₂ * (-x₁ - x₂)) := by linear_combination h₃
  ring

/-- **Page 20**: the boxed « `Δ = b³ − 27c²` ? » (his question mark) is not `∏ f'(xᵢ)`: for
`x³ − x` (roots `0, 1, −1`, `b = −1`, `c = 0`) the product is `−4`, `b³ − 27c² = −1`. -/
@[montpellier "62, 20"]
theorem p20_page_false :
    (3 * (0 : ℚ) ^ 2 + -1) * (3 * 1 ^ 2 + -1) * (3 * (-1) ^ 2 + -1) ≠ (-1) ^ 3 - 27 * 0 ^ 2 := by
  norm_num

/-- The invariant of `x³ + bx + c` as on pages 20 and 22: `j = −27c²/Δ`, `Δ = −(4b³ + 27c²)` the
discriminant. -/
noncomputable def jc (b c : K) : K := 27 * c ^ 2 / (4 * b ^ 3 + 27 * c ^ 2)

/-- **Page 18**: the page puts `j = −27c²/(b³ − 27c²)`, from the « `Δ = b³ − 27c²` » of p. 20;
it is not the invariant `jc` (here `b = c = 1`). -/
@[montpellier "62, 18"]
theorem p18_page_j_false : jc (1 : ℚ) 1 ≠ -27 * 1 ^ 2 / (1 ^ 3 - 27 * 1 ^ 2) := by
  norm_num [jc]

/-- **Page 18**: corrected, `b³/c² = 27(1 − j)/(4j)` (the box has `27(j − 1)/j`). The corrected
form, not the page's statement. -/
theorem p18_corrected {b c : K} (hd : 4 * b ^ 3 + 27 * c ^ 2 ≠ 0)
    (h4 : (4 : K) ≠ 0) (h27 : (27 : K) ≠ 0) :
    b ^ 3 / c ^ 2 = 27 * (1 - jc b c) / (4 * jc b c) := by
  have hJ : 1 - jc b c = 4 * b ^ 3 / (4 * b ^ 3 + 27 * c ^ 2) := by
    rw [jc]; field_simp; ring
  rw [hJ, jc, mul_div_assoc', mul_div_assoc', div_div_div_cancel_right₀ hd,
    show 27 * (4 * b ^ 3) = (4 * 27) * b ^ 3 by ring,
    show 4 * (27 * c ^ 2) = (4 * 27) * c ^ 2 by ring,
    mul_div_mul_left _ _ (mul_ne_zero h4 h27)]

/-- **Page 18**: the boxed cubic `x³ + 27((j − 1)/j)(x + 1)` does not have invariant `j`
(here `j = 1/2`: its invariant is `−1/3`). -/
@[montpellier "62, 18"]
theorem p18_page_cubic_false :
    jc (27 * ((1 / 2 - 1) / (1 / 2)) : ℚ) (27 * ((1 / 2 - 1) / (1 / 2))) ≠ 1 / 2 := by
  norm_num [jc]

/-- **Page 18**, corrected: `x³ + h(x + 1)` with `h = 27(1 − j)/(4j)` has invariant `j`. -/
theorem p18_cubic_corrected {j : K} (hj : j ≠ 0) (h4 : (4 : K) ≠ 0) (h27 : (27 : K) ≠ 0)
    (h1 : j ≠ 1) :
    jc (27 * (1 - j) / (4 * j)) (27 * (1 - j) / (4 * j)) = j := by
  have h1' : 1 - j ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  rw [jc]
  have hden : 4 * (27 * (1 - j) / (4 * j)) ^ 3 + 27 * (27 * (1 - j) / (4 * j)) ^ 2 ≠ 0 := by
    have : 4 * (27 * (1 - j) / (4 * j)) ^ 3 + 27 * (27 * (1 - j) / (4 * j)) ^ 2 =
        27 ^ 3 * (1 - j) ^ 2 / (16 * j ^ 3) := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 h27) (pow_ne_zero 2 h1'))
      (mul_ne_zero h16 (pow_ne_zero 3 hj))
  field_simp
  ring

/-- **Page 22**: with `Σ xᵢ = −a`, `2x₁ − x₂ − x₃ = 3x₁ + a`, and
`(3x₁ + a)(3x₂ + a)(3x₃ + a) = −2a³ + 9ab − 27c` (« `√(−27Δj)` »). -/
@[montpellier "62, 22"]
theorem p22_sqrt (a b c x₁ x₂ x₃ : K) (h₁ : x₁ + x₂ + x₃ = -a)
    (h₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = b) (h₃ : x₁ * x₂ * x₃ = -c) :
    (2 * x₁ - x₂ - x₃) * (2 * x₂ - x₃ - x₁) * (2 * x₃ - x₁ - x₂) =
        (3 * x₁ + a) * (3 * x₂ + a) * (3 * x₃ + a) ∧
      (3 * x₁ + a) * (3 * x₂ + a) * (3 * x₃ + a) = -2 * a ^ 3 + 9 * a * b - 27 * c := by
  obtain rfl : a = -(x₁ + x₂ + x₃) := by linear_combination h₁
  obtain rfl : b = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ := h₂.symm
  obtain rfl : c = -(x₁ * x₂ * x₃) := by linear_combination h₃
  constructor <;> ring

/-- The cross-ratio form `(t + 1)(2t − 1)(t − 2)/(t(t − 1))` of `Folder62`. -/
noncomputable def cr (t : K) : K := Folder62.num t / Folder62.den t

theorem cr_div {F δ : K} (hδ : δ ≠ 0) (hF : F ≠ 0) (hFδ : F - δ ≠ 0) :
    cr (F / δ) = (F + δ) * (2 * F - δ) * (F - 2 * δ) / (δ * (F * (F - δ))) := by
  have e : F / δ - 1 = (F - δ) / δ := by field_simp
  simp only [cr, Folder62.num, Folder62.den, e]
  field_simp

/-- **Page 22**, first line, for the cross-ratio `t = (x₃ − x₁)/(x₃ − x₂)` of page 24: the identity
holds up to sign. -/
@[montpellier "62, 22"]
theorem p22_cross_ratio {x₁ x₂ x₃ : K} (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₃₁ : x₃ ≠ x₁) :
    cr ((x₃ - x₁) / (x₃ - x₂)) =
      -((2 * x₁ - x₂ - x₃) * (2 * x₂ - x₃ - x₁) * (2 * x₃ - x₁ - x₂) /
        ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁))) := by
  have a := sub_ne_zero.2 h₁₂
  have b := sub_ne_zero.2 h₂₃
  have c := sub_ne_zero.2 h₃₁
  have b' : x₃ - x₂ ≠ 0 := sub_ne_zero.2 h₂₃.symm
  have hF : x₃ - x₁ - (x₃ - x₂) ≠ 0 := by
    rw [sub_sub_sub_cancel_left]; exact sub_ne_zero.2 h₁₂.symm
  rw [cr_div b' c hF]
  field_simp
  ring

/-- **Page 22**, first line, exactly, for the inverse cross-ratio `t = (x₃ − x₂)/(x₃ − x₁)`. -/
@[montpellier "62, 22"]
theorem p22_cross_ratio_inv {x₁ x₂ x₃ : K} (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₃₁ : x₃ ≠ x₁) :
    cr ((x₃ - x₂) / (x₃ - x₁)) =
      (2 * x₁ - x₂ - x₃) * (2 * x₂ - x₃ - x₁) * (2 * x₃ - x₁ - x₂) /
        ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) := by
  have a := sub_ne_zero.2 h₁₂
  have b := sub_ne_zero.2 h₂₃
  have c := sub_ne_zero.2 h₃₁
  have b' : x₃ - x₂ ≠ 0 := sub_ne_zero.2 h₂₃.symm
  have hF : x₃ - x₂ - (x₃ - x₁) ≠ 0 := by
    rw [sub_sub_sub_cancel_left]; exact a
  rw [cr_div c b' hF]
  field_simp
  ring

/-- **Page 22**, boxed: `j = −(1/27Δ)[(2x₁ − x₂ − x₃)(2x₂ − x₃ − x₁)(2x₃ − x₁ − x₂)]²` with
`Δ = ((x₁ − x₂)(x₂ − x₃)(x₃ − x₁))²`, and `j = (27c + 2a³ − 9ab)²/(−27Δ)`: the invariant `j` of
`Folder62` at the cross-ratio of the roots. -/
@[montpellier "62, 22"]
theorem p22_j {a b c x₁ x₂ x₃ : K} (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₃₁ : x₃ ≠ x₁)
    (h₁ : x₁ + x₂ + x₃ = -a) (h₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = b) (h₃ : x₁ * x₂ * x₃ = -c) :
    Folder62.j ((x₃ - x₁) / (x₃ - x₂)) =
        -(1 / (27 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2)) *
          ((2 * x₁ - x₂ - x₃) * (2 * x₂ - x₃ - x₁) * (2 * x₃ - x₁ - x₂)) ^ 2 ∧
      Folder62.j ((x₃ - x₁) / (x₃ - x₂)) =
        (27 * c + 2 * a ^ 3 - 9 * a * b) ^ 2 / (-27 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2) := by
  have hj : Folder62.j ((x₃ - x₁) / (x₃ - x₂)) = -(1 / 27) * cr ((x₃ - x₁) / (x₃ - x₂)) ^ 2 := rfl
  rw [hj, p22_cross_ratio h₁₂ h₂₃ h₃₁]
  obtain ⟨e₁, e₂⟩ := p22_sqrt a b c x₁ x₂ x₃ h₁ h₂ h₃
  have hΔ : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h₁₂) (sub_ne_zero.2 h₂₃)) (sub_ne_zero.2 h₃₁)
  constructor
  · rw [neg_sq, div_pow]
    field_simp
  · rw [neg_sq, div_pow, e₁, e₂]
    field_simp
    ring

/-- **Page 24**: `t − 1`, `t + 1`, `2t − 1`, `t − 2` for `t = (x₃ − x₁)/(x₃ − x₂)`. -/
@[montpellier "62, 24"]
theorem p24_cross_ratio {x₁ x₂ x₃ : K} (h : x₃ - x₂ ≠ 0) :
    (x₃ - x₁) / (x₃ - x₂) - 1 = (x₂ - x₁) / (x₃ - x₂) ∧
      (x₃ - x₁) / (x₃ - x₂) + 1 = (2 * x₃ - x₁ - x₂) / (x₃ - x₂) ∧
      2 * ((x₃ - x₁) / (x₃ - x₂)) - 1 = (x₃ - 2 * x₁ + x₂) / (x₃ - x₂) ∧
      (x₃ - x₁) / (x₃ - x₂) - 2 = (-x₃ - x₁ + 2 * x₂) / (x₃ - x₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Page 24**: `y² = 4x³ − h(x + 1)` with `h = 27j/(j − 2⁶3³)` has invariant `j` (written
`Y² = x³ − (h/4)x − h/4`, `y = 2Y`). -/
@[montpellier "62, 24"]
theorem p24_generic {j : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hj : j ≠ 0)
    (hj' : j ≠ 1728) :
    let h := 27 * j / (j - 2 ^ 6 * 3 ^ 3)
    ∃ _ : (⟨0, 0, 0, -h / 4, -h / 4⟩ : WeierstrassCurve K).IsElliptic,
      (⟨0, 0, 0, -h / 4, -h / 4⟩ : WeierstrassCurve K).j = j := by
  intro h
  have h1728 : (2 : K) ^ 6 * 3 ^ 3 = 1728 := by norm_num
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hj1 : j - 1728 ≠ 0 := sub_ne_zero.2 hj'
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  have h1728' : (1728 : K) ≠ 0 := by
    rw [← h1728]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have hΔ : (⟨0, 0, 0, -h / 4, -h / 4⟩ : WeierstrassCurve K).Δ =
      27 ^ 3 * 1728 * j ^ 2 / (j - 1728) ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h, h1728]
    field_simp
    ring
  have hΔ0 : (⟨0, 0, 0, -h / 4, -h / 4⟩ : WeierstrassCurve K).Δ ≠ 0 := by
    rw [hΔ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h27) h1728')
      (pow_ne_zero 2 hj)) (pow_ne_zero 3 hj1)
  refine ⟨⟨isUnit_iff_ne_zero.2 hΔ0⟩, ?_⟩
  rw [WeierstrassCurve.j_eq, hΔ]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, h, h1728]
  field_simp
  ring

end Cubic

/-! ### Pages 27–29: the six substitutions -/

section Substitutions

variable {K : Type*} [Field K]

/-- `φ(t) = 1 − 1/t`. -/
noncomputable def φ (t : K) : K := 1 - 1 / t
/-- `ψ(t) = 1/(1 − t)`. -/
noncomputable def ψ (t : K) : K := 1 / (1 - t)
/-- `λ t = 1/t`. -/
noncomputable def lam (t : K) : K := 1 / t
/-- `μ t = 1 − t`. -/
def mu (t : K) : K := 1 - t
/-- `ν t = t/(t − 1)`. -/
noncomputable def nu (t : K) : K := t / (t - 1)

/-! The substitutions as Möbius matrices, `t ↦ (at + b)/(ct + d)` for `(a b; c d)`, determined up
to a scalar; the product « `g` then `h` » is the matrix `M_h M_g`. -/

/-- The matrix of `φ`. -/
def Mphi : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 0]
/-- The matrix of `ψ`. -/
def Mpsi : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 1]
/-- The matrix of `λ`. -/
def Mlam : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
/-- The matrix of `μ`. -/
def Mmu : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]
/-- The matrix of `ν`. -/
def Mnu : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]
/-- The matrix of `σ(t) = (t − 2)/(2t − 1)`. -/
def Msig : Matrix (Fin 2) (Fin 2) ℤ := !![1, -2; 2, -1]

/-- Equality in `PGL₂(ℤ)`: equal up to sign. -/
def Proj (A B : Matrix (Fin 2) (Fin 2) ℤ) : Prop := A = B ∨ A = -B

instance (A B : Matrix (Fin 2) (Fin 2) ℤ) : Decidable (Proj A B) := by
  unfold Proj; infer_instance

/-- **Page 27, 3) a)**: `φ² = ψ`, `ψ² = φ`, `φψ = ψφ = 1`. -/
@[montpellier "62, 27"]
theorem p27_table_a : Proj (Mphi * Mphi) Mpsi ∧ Proj (Mpsi * Mpsi) Mphi ∧ Proj (Mpsi * Mphi) 1 ∧
    Proj (Mphi * Mpsi) 1 := by
  decide

/-- **Page 27, 3) b)**: `λ² = μ² = ν² = 1`. -/
@[montpellier "62, 27"]
theorem p27_table_b : Proj (Mlam * Mlam) 1 ∧ Proj (Mmu * Mmu) 1 ∧ Proj (Mnu * Mnu) 1 := by
  decide

/-- **Page 27, 3) c)**, the product `gh` read as « `g`, then `h` »: `λμ = μν = νλ = φ`,
`μλ = νμ = λν = ψ`. For the usual composition `g ∘ h` each product would be the other element
of its class. -/
@[montpellier "62, 27"]
theorem p27_table_c :
    Proj (Mmu * Mlam) Mphi ∧ Proj (Mnu * Mmu) Mphi ∧ Proj (Mlam * Mnu) Mphi ∧
      Proj (Mlam * Mmu) Mpsi ∧ Proj (Mmu * Mnu) Mpsi ∧ Proj (Mnu * Mlam) Mpsi := by
  decide

/-- **Page 27, 3) d)**: `φλ = μφ = ν`, `φμ = νφ = λ`, `φν = λφ = μ`, `ψν = μψ = λ`,
`ψμ = λψ = ν`, `ψλ = νψ = μ`. -/
@[montpellier "62, 27"]
theorem p27_table_d :
    Proj (Mlam * Mphi) Mnu ∧ Proj (Mphi * Mmu) Mnu ∧ Proj (Mmu * Mphi) Mlam ∧
    Proj (Mphi * Mnu) Mlam ∧
      Proj (Mnu * Mphi) Mmu ∧ Proj (Mphi * Mlam) Mmu ∧ Proj (Mnu * Mpsi) Mlam ∧
      Proj (Mpsi * Mmu) Mlam ∧
      Proj (Mmu * Mpsi) Mnu ∧ Proj (Mpsi * Mlam) Mnu ∧ Proj (Mlam * Mpsi) Mmu ∧
      Proj (Mpsi * Mnu) Mmu := by
  decide

/-- **Page 27, 4) and 5)**: `^φλ = μ`, `^φμ = ν`, `^φν = λ`, `^ψν = μ`, `^ψμ = λ`, `^ψλ = ν`,
`^λφ = ^μφ = ^νφ = ψ`, `^λψ = ^μψ = ^νψ = φ` (`^gh = g h g⁻¹`, products as in 3)). -/
@[montpellier "62, 27"]
theorem p27_conj :
    Proj (Mpsi * Mlam * Mphi) Mmu ∧ Proj (Mpsi * Mmu * Mphi) Mnu ∧ Proj (Mpsi * Mnu * Mphi) Mlam ∧
      Proj (Mphi * Mnu * Mpsi) Mmu ∧ Proj (Mphi * Mmu * Mpsi) Mlam ∧ Proj (Mphi * Mlam * Mpsi) Mnu ∧
      Proj (Mlam * Mphi * Mlam) Mpsi ∧ Proj (Mmu * Mphi * Mmu) Mpsi ∧ Proj (Mnu * Mphi * Mnu) Mpsi ∧
      Proj (Mlam * Mpsi * Mlam) Mphi ∧ Proj (Mmu * Mpsi * Mmu) Mphi ∧
      Proj (Mnu * Mpsi * Mnu) Mphi := by
  decide

/-- **Page 27, 6)**: `σ² = id`, and (margin of p. 29) `σ` commutes with `𝔖₃` and is not in it:
`𝔖₃ × ℤ/2` lies in the normaliser of `𝔖₃` in `Aut P¹` (the other inclusion of « Prouver : le
normalisateur … est `𝔖₃ × (ℤ/2)` » is not formalised). -/
@[montpellier "62, 27"]
theorem p27_sigma :
    (∃ c : ℤ, Msig * Msig = c • 1) ∧ Proj (Msig * Mlam) (Mlam * Msig) ∧
    Proj (Msig * Mmu) (Mmu * Msig) ∧
      Proj (Msig * Mphi) (Mphi * Msig) ∧ ¬ Proj Msig 1 ∧ ¬ Proj Msig Mphi ∧ ¬ Proj Msig Mpsi ∧
      ¬ Proj Msig Mlam ∧
      ¬ Proj Msig Mmu ∧ ¬ Proj Msig Mnu := by
  refine ⟨⟨-3, by decide⟩, by decide⟩

/-- A `2 × 2` matrix is `k` times an integer matrix, entry by entry. -/
theorem mat_eq {a b c d k : K} (n₀₀ n₀₁ n₁₀ n₁₁ : ℤ) (ha : a = k * n₀₀) (hb : b = k * n₀₁)
    (hc : c = k * n₁₀) (hd : d = k * n₁₁) :
    !![a, b; c, d] = k • (!![n₀₀, n₀₁; n₁₀, n₁₁] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.isValue] <;> assumption

/-- **Page 27** (« Le groupe des automorphismes s'identifie au groupe `𝔖₃` des permutations des
trois points `0, 1, ∞` »), over a field: a Möbius map `t ↦ (at + b)/(ct + d)`, `ad − bc ≠ 0`,
sending each of `0 = (0 : 1)`, `∞ = (1 : 0)`, `1 = (1 : 1)` to one of them (`(b : d)`, `(a : c)`,
`(a + b : c + d)` each with first coordinate `0`, or equal coordinates, or second coordinate `0`)
is, up to a scalar, one of `1, φ, ψ, λ, μ, ν`. -/
@[montpellier "62, 27"]
theorem p27_automorphisms {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (h0 : b = 0 ∨ b = d ∨ d = 0) (hinf : a = 0 ∨ a = c ∨ c = 0)
    (h1 : a + b = 0 ∨ a + b = c + d ∨ c + d = 0) :
    ∃ k : K, k ≠ 0 ∧ ∃ N ∈ [1, Mphi, Mpsi, Mlam, Mmu, Mnu],
      !![a, b; c, d] = k • N.map (Int.cast : ℤ → K) := by
  have e1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases h0 with h0 | h0 | h0 <;> rcases hinf with h2 | h2 | h2 <;>
    rcases h1 with h1 | h1 | h1 <;>
    first
    | exact absurd (by grind) hdet
    | exact ⟨a, fun h => hdet (by grind), 1, List.mem_cons_self, e1 ▸ mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩
    | exact ⟨a, fun h => hdet (by grind), Mphi, by decide, mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩
    | exact ⟨b, fun h => hdet (by grind), Mpsi, by decide, mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩
    | exact ⟨b, fun h => hdet (by grind), Mlam, by decide, mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩
    | exact ⟨b, fun h => hdet (by grind), Mmu, by decide, mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩
    | exact ⟨a, fun h => hdet (by grind), Mnu, by decide, mat_eq _ _ _ _
        (by grind) (by grind) (by grind) (by grind)⟩

end Substitutions

/-- **Page 29**: `σ 0 = 2`, `σ 1 = −1`, `σ 2 = 0`, `σ(−1) = 1` (and `σ ∞ = ½`, `σ ½ = ∞` on
`P¹`): `σ` exchanges the pairs `(0, 2)` and `(1, −1)`. -/
@[montpellier "62, 29"]
theorem p29_sigma_values {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    Folder62.kappa (0 : K) = 2 ∧ Folder62.kappa (1 : K) = -1 ∧ Folder62.kappa (2 : K) = 0 ∧
      Folder62.kappa (-1 : K) = 1 := by
  have h3' : (2 * (-1) - 1 : K) = -3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Folder62.kappa]
  · norm_num
  · norm_num
  · norm_num
  · rw [h3']; field_simp; norm_num

/-- **Page 29**: the ramification points: `λ` fixes `±1`, `μ` fixes `½` (and `∞`), `ν` fixes `0`
and `2`, `φ` fixes the roots of `Φ₆ = t² − t + 1`. -/
@[montpellier "62, 29"]
theorem p29_fixed {K : Type*} [Field K] {t : K} (h0 : t ≠ 0)
    (h1 : t - 1 ≠ 0) :
    (lam t = t ↔ t = 1 ∨ t = -1) ∧ (mu t = t ↔ 2 * t = 1) ∧ (nu t = t ↔ t = 2) ∧
      (φ t = t ↔ t ^ 2 - t + 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lam, div_eq_iff h0]
    constructor
    · intro h
      have : (t - 1) * (t + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linear_combination h')
      · exact Or.inr (by linear_combination h')
    · rintro (rfl | rfl) <;> ring
  · rw [mu]
    constructor <;> intro h <;> linear_combination -h
  · rw [nu, div_eq_iff h1]
    constructor
    · intro h
      have : t * (t - 2) = 0 := by linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
    · rintro rfl; ring
  · have e : φ t = (t - 1) / t := by rw [φ]; field_simp
    rw [e, div_eq_iff h0]
    constructor <;> intro h <;> linear_combination -h

/-- **Page 29**: « `S̄` est aussi l'un des pts fixes sous `σ` »: `σ t = t` iff `Φ₆(t) = 0`. -/
@[montpellier "62, 29"]
theorem p29_sigma_fixed {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {t : K} (ht : 2 * t - 1 ≠ 0) :
    Folder62.kappa t = t ↔ t ^ 2 - t + 1 = 0 := by
  rw [Folder62.kappa, div_eq_iff ht]
  constructor
  · intro h
    have : 2 * (t ^ 2 - t + 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left h2
  · intro h
    linear_combination -2 * h

/-- **Page 27**: in `𝔖₃` the elements of order 2 are exactly three (the transpositions `λ, μ, ν`),
and those of order dividing 3 form a subgroup of order 3 (`1, φ, ψ`). -/
@[montpellier "62, 27"]
theorem p27_order_two :
    (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g * g = 1 ∧ g ≠ 1).card = 3 ∧
      (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g * g * g = 1).card = 3 := by
  decide

/-! ### Pages 37–39: the quotient maps -/

section Quotients

variable {K : Type*} [Field K]

/-- **Page 37**: `x' = ½(1 + √−3)`, `x'' = ½(1 − √−3)`, written `2x' = 1 + w`, `2x'' = 1 − w`
with `w² = −3`: `(2x')³ = (2x'')³ = −8` (`x'³ = x''³ = −1`), `(2x')(2x'') = 4` (`x'x'' = 1`),
`(2x')² + (2x'')² = −4` (`x'² + x''² = −1`), `(2x' − 2x'')² = −12` (`(x' − x'')² = −3`),
`(2x'')² − (2x')² = −4w` (`x''² − x'² = −√−3`). -/
@[montpellier "62, 37"]
theorem p37_roots {w : K} (hw : w ^ 2 = -3) :
    (1 + w) ^ 3 = -8 ∧ (1 - w) ^ 3 = -8 ∧ (1 + w) + (1 - w) = 2 ∧ (1 + w) * (1 - w) = 4 ∧
      (1 + w) ^ 2 + (1 - w) ^ 2 = -4 ∧ ((1 + w) - (1 - w)) ^ 2 = -12 ∧
      (1 - w) ^ 2 - (1 + w) ^ 2 = -4 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (w + 3) * hw
  · linear_combination (3 - w) * hw
  · ring
  · linear_combination (-1 : K) * hw
  · linear_combination 2 * hw
  · linear_combination 4 * hw
  · ring

/-- **Page 37**: `f = v⁻¹hu`, `f(t) = (1 + u³)/(1 − u³)` with `u = (t − x')/(t − x'')`, equals
`((t − x'')³ + (t − x')³)/((t − x'')³ − (t − x')³)`, and, with the page's relations
`x' + x'' = 1`, `x'x'' = 1`, equals `(t + 1)(2t − 1)(t − 2)/(3(x' − x'') t(t − 1))`; here
`x' − x''` is a square root of `−3` (`p37_roots`). -/
@[montpellier "62, 37"]
theorem p37_f {x' x'' t : K} (hs : x' + x'' = 1) (hp : x' * x'' = 1) (h'' : t - x'' ≠ 0)
    (hd : (t - x'') ^ 3 - (t - x') ^ 3 ≠ 0) :
    (1 + ((t - x') / (t - x'')) ^ 3) / (1 - ((t - x') / (t - x'')) ^ 3) =
        ((t - x'') ^ 3 + (t - x') ^ 3) / ((t - x'') ^ 3 - (t - x') ^ 3) ∧
      ((t - x'') ^ 3 + (t - x') ^ 3) / ((t - x'') ^ 3 - (t - x') ^ 3) =
        (t + 1) * (2 * t - 1) * (t - 2) / (3 * (x' - x'') * (t * (t - 1))) := by
  constructor
  · rw [div_pow]
    have e1 : 1 + (t - x') ^ 3 / (t - x'') ^ 3 =
        ((t - x'') ^ 3 + (t - x') ^ 3) / (t - x'') ^ 3 := by field_simp
    have e2 : 1 - (t - x') ^ 3 / (t - x'') ^ 3 =
        ((t - x'') ^ 3 - (t - x') ^ 3) / (t - x'') ^ 3 := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ (pow_ne_zero 3 h'')]
  · have en : (t - x'') ^ 3 + (t - x') ^ 3 = (t + 1) * (2 * t - 1) * (t - 2) := by
      obtain rfl : x'' = 1 - x' := by linear_combination hs
      linear_combination (-3 * (2 * t - 1)) * hp
    have ed : (t - x'') ^ 3 - (t - x') ^ 3 = 3 * (x' - x'') * (t * (t - 1)) := by
      obtain rfl : x'' = 1 - x' := by linear_combination hs
      linear_combination (1 - 2 * x') * hp
    rw [en, ed]

/-- The first quotient map (10): `f(t) = (1/(3d)) (t + 1)(2t − 1)(t − 2)/(t(t − 1))`, `d = x' − x''`
a square root of `−3`. -/
noncomputable def f (d t : K) : K := Folder62.num t / (3 * d * Folder62.den t)

/-- **Page 39, (11)**: `(gf)^*(t) = f(t)² = j = −(1/27)((t + 1)(2t − 1)(t − 2)/(t(t − 1)))²`,
defined over `S` itself: `√−3` has disappeared. -/
@[montpellier "62, 39"]
theorem p39_f_sq {d t : K} (hd : d ^ 2 = -3) (h3 : (3 : K) ≠ 0) (ht : Folder62.den t ≠ 0) :
    f d t ^ 2 = Folder62.j t := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h3 (by linear_combination hd)
  have h9 : (9 : K) ≠ 0 := by rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  simp only [f, Folder62.j]
  have h27 : (27 : K) = -(9 * d ^ 2) := by linear_combination 9 * hd
  rw [h27]
  field_simp
  ring

/-- **Page 39, (12)**: `σ' = 1/s` on the middle line: `f(σt) · f(t) = 1`. (With `g(s) = s²`,
`σ'' = 1/r` follows: `j(σt) j(t) = 1`, `Folder62.j_kappa_mul`.) -/
@[montpellier "62, 39"]
theorem p39_sigma' {d t : K} (hd : d ^ 2 = -3) (h3 : (3 : K) ≠ 0) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (htm : t + 1 ≠ 0) (ht2 : t - 2 ≠ 0) (ht : 2 * t - 1 ≠ 0) :
    f d (Folder62.kappa t) * f d t = 1 := by
  set k := Folder62.kappa t with hkdef
  have hk : k * (2 * t - 1) = t - 2 := div_mul_cancel₀ _ ht
  have hk0 : k ≠ 0 := div_ne_zero ht2 ht
  have hk1 : k ≠ 1 := fun h => htm (by linear_combination hk - (2 * t - 1) * h)
  have hA : Folder62.num k * (2 * t - 1) ^ 3 = 27 * Folder62.den t := by
    have e1 : (k + 1) * (2 * t - 1) = 3 * (t - 1) := by linear_combination hk
    have e2 : (2 * k - 1) * (2 * t - 1) = -3 := by linear_combination 2 * hk
    have e3 : (k - 2) * (2 * t - 1) = -3 * t := by linear_combination hk
    calc Folder62.num k * (2 * t - 1) ^ 3
        = ((k + 1) * (2 * t - 1)) * ((2 * k - 1) * (2 * t - 1)) * ((k - 2) * (2 * t - 1)) := by
          simp only [Folder62.num]; ring
      _ = 27 * Folder62.den t := by rw [e1, e2, e3]; simp only [Folder62.den]; ring
  have hB : Folder62.den k * (2 * t - 1) ^ 2 = -((t + 1) * (t - 2)) := by
    have e4 : (k - 1) * (2 * t - 1) = -(t + 1) := by linear_combination hk
    calc Folder62.den k * (2 * t - 1) ^ 2 = (k * (2 * t - 1)) * ((k - 1) * (2 * t - 1)) := by
          simp only [Folder62.den]; ring
      _ = -((t + 1) * (t - 2)) := by rw [hk, e4]; ring
  have key : Folder62.num k * Folder62.num t = -27 * (Folder62.den k * Folder62.den t) := by
    refine mul_right_cancel₀ (pow_ne_zero 3 ht) ?_
    rw [show Folder62.num t = (t + 1) * (2 * t - 1) * (t - 2) from rfl]
    linear_combination (t + 1) * (2 * t - 1) * (t - 2) * hA + 27 * Folder62.den t *
      (2 * t - 1) * hB
  have hDk := Folder62.den_ne hk0 hk1
  have hDt := Folder62.den_ne ht0 ht1
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h3 (by linear_combination hd)
  have h9 : (9 : K) ≠ 0 := by rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  simp only [f]
  rw [div_mul_div_comm, key]
  have h27 : (27 : K) = -(9 * d ^ 2) := by linear_combination 9 * hd
  rw [h27]
  field_simp
  ring

end Quotients

/-! ### Page 56 -/

/-- **Page 56**: `(D u)² = 4u³ + bu + c`, and with `ρ = λ²`, `b_{λξ} = λ⁴b`, `c_{λξ} = λ⁶c`:
`λ²ρ²(D u)² = 4ρ³u³ + ρ b_{λξ} u + c_{λξ}`. -/
@[montpellier "62, 56"]
theorem p56_weights {K : Type*} [CommRing K] (Du u b c l : K)
    (h : Du ^ 2 = 4 * u ^ 3 + b * u + c) :
    l ^ 2 * (l ^ 2) ^ 2 * Du ^ 2 =
      4 * (l ^ 2) ^ 3 * u ^ 3 + l ^ 2 * (l ^ 4 * b) * u + l ^ 6 * c := by
  linear_combination l ^ 6 * h

end Grothendieck.Folder62Formulaire
