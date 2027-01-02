/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Real.Sqrt
public import Grothendieck.GroupTheory.Folder144Formulary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Grothendieck.Attr

/-!
# Folder 144, pages 33 and 41–46: `SL(2, ℤ)` on the pairs of periods and on the half plane

* `PD`, `act`, `act_mem`, `act_conj_mem` (p. 41): the space `P𝒟` of the pairs `(z₁, z₂)` with
  `z₁/z₂` in the upper half plane, the action of the matrices of determinant `1`, and that of the
  matrices of determinant `-1` through the complex conjugation.
* `bracket`, `bracketEquiv`, `smul_bracket`, `act_bracket` (p. 42): the coordinates `[τ, λ]`.
* `fixed_iff`, `discriminant`, `exists_fixed_iff` (p. 42): the fixed points. The page has
  `|a + d| ≤ 1`; the matrices `1` and `-1`, which fix all the points, are to be excluded.
* `page42_root`, `page42_root_fails` (p. 42): in the case `a + d = 0` the roots are `(a ± i)/c`.
* `page42_sigma`, `page44_rho` (pp. 42, 44): the points `i` and `exp(2iπ/6)`.
* `page46` (p. 46): the sense of rotation of `ρ` and `σ`, with `page46_pairs`.
* `page33_tau_fails` (p. 33): two matrices of the « formulaire (1981) ».

The moduli stacks `M_{1,1}`, `PM_{1,1}` of these pages are not formalised.

## References

* A. Grothendieck, folder 144, pp. 33, 41-46, transcription `transcripts/144/batch-02.fr.tex`,
  `transcripts/144/batch-03.fr.tex`. The facsimile was read for pp. 33, 41, 42, 44, 46.
-/

@[expose] public section

open Complex ComplexConjugate Real
open UpperHalfPlane hiding I re im

namespace Grothendieck.Folder144

/-! ### The pairs of periods (p. 41) -/

/-- P. 41: the space `P𝒟` of the pairs `(z₁, z₂)` with `z₁/z₂` in the upper half plane. -/
@[montpellier "144, 41"]
def PD : Set (ℂ × ℂ) := {p | 0 < (p.1 / p.2).im}

/-- The area `Im(z₁ z̄₂)`, up to the sign the determinant of `(z₁, z₂)` over `ℝ`. -/
def area (p : ℂ × ℂ) : ℝ := p.1.im * p.2.re - p.1.re * p.2.im

theorem mem_PD {p : ℂ × ℂ} : p ∈ PD ↔ 0 < area p := by
  have h : (p.1 / p.2).im = area p / normSq p.2 := by
    rw [Complex.div_im, area, sub_div]
  change 0 < (p.1 / p.2).im ↔ _
  rw [h]
  constructor
  · intro h1
    by_contra h2
    exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) (normSq_nonneg p.2)) (not_le.2 h1)
  · intro h1
    refine div_pos h1 (normSq_pos.2 fun h2 => ?_)
    simp [area, h2] at h1

/-- P. 41: the action of the matrices on the pairs, `(z₁, z₂) ↦ (az₁ + bz₂, cz₁ + dz₂)`. -/
@[montpellier "144, 41"]
def act (g : Matrix (Fin 2) (Fin 2) ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (g 0 0 * p.1 + g 0 1 * p.2, g 1 0 * p.1 + g 1 1 * p.2)

theorem act_one (p : ℂ × ℂ) : act 1 p = p := by simp [act]

theorem act_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) (p : ℂ × ℂ) : act (g * h) p = act g (act h p) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [act, Matrix.mul_apply, Fin.sum_univ_two, ofReal_add, ofReal_mul]
    ring

theorem area_act (g : Matrix (Fin 2) (Fin 2) ℝ) (p : ℂ × ℂ) :
    area (act g p) = g.det * area p := by
  simp only [area, act, add_im, add_re, mul_im, mul_re, ofReal_re, ofReal_im, Matrix.det_fin_two]
  ring

/-- P. 41: a matrix of positive determinant, in particular an element of `SL(2, ℤ)`, preserves the
space `P𝒟`. -/
@[montpellier "144, 41"]
theorem act_mem {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det) {p : ℂ × ℂ} (hp : p ∈ PD) :
    act g p ∈ PD := by
  rw [mem_PD] at hp ⊢
  rw [area_act]
  exact mul_pos hg hp

/-- P. 41: a matrix of negative determinant, in particular of determinant `-1`, preserves `P𝒟` when
it is composed with the complex conjugation (`u_g = τ^{α(g)} g`). -/
@[montpellier "144, 41"]
theorem act_conj_mem {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det < 0) {p : ℂ × ℂ} (hp : p ∈ PD) :
    act g (conj p.1, conj p.2) ∈ PD := by
  rw [mem_PD] at hp ⊢
  have h : area (conj p.1, conj p.2) = -area p := by
    simp only [area, conj_re, conj_im]
    ring
  rw [area_act, h]
  exact mul_pos_of_neg_of_neg hg (neg_neg_of_pos hp)

/-! ### The coordinates of p. 42 -/

theorem snd_ne_zero {p : ℂ × ℂ} (hp : p ∈ PD) : p.2 ≠ 0 := by
  intro h
  rw [mem_PD, area, h] at hp
  simp at hp

/-- P. 42: `[τ, λ] = (λτ, λ)`. -/
@[montpellier "144, 42"]
def bracket (τ l : ℂ) : ℂ × ℂ := (l * τ, l)

/-- P. 42: the bijection `𝒟 × ℂ* ≃ P𝒟`, `(τ, λ) ↦ [τ, λ]`. -/
@[montpellier "144, 42"]
noncomputable def bracketEquiv : {τ : ℂ // 0 < τ.im} × ℂˣ ≃ PD where
  toFun x := ⟨bracket x.1 x.2, by
    change 0 < ((x.2 : ℂ) * x.1 / x.2).im
    rw [mul_div_cancel_left₀ _ x.2.ne_zero]
    exact x.1.property⟩
  invFun p := (⟨p.val.1 / p.val.2, p.property⟩, Units.mk0 p.val.2 (snd_ne_zero p.property))
  left_inv x := Prod.ext (Subtype.ext (mul_div_cancel_left₀ _ x.2.ne_zero)) (Units.ext rfl)
  right_inv p := Subtype.ext (Prod.ext (mul_div_cancel₀ _ (snd_ne_zero p.property)) rfl)

/-- P. 42: `λ'[τ, λ] = [τ, λ'λ]`. -/
@[montpellier "144, 42"]
theorem smul_bracket (τ l l' : ℂ) : l' • bracket τ l = bracket τ (l' * l) :=
  Prod.ext (mul_assoc _ _ _).symm rfl

/-- P. 42: `g[τ, λ] = [(aτ + b)/(cτ + d), λ(cτ + d)]`. -/
@[montpellier "144, 42"]
theorem act_bracket (g : Matrix (Fin 2) (Fin 2) ℝ) (τ l : ℂ) (h : g 1 0 * τ + g 1 1 ≠ 0) :
    act g (bracket τ l) =
      bracket ((g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1)) (l * (g 1 0 * τ + g 1 1)) := by
  refine Prod.ext ?_ ?_
  · change _ = l * (g 1 0 * τ + g 1 1) * ((g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1))
    rw [mul_assoc, mul_div_cancel₀ _ h]
    simp only [act, bracket]
    ring
  · simp only [act, bracket]
    ring

/-! ### The fixed points -/

section Fixed

open scoped MatrixGroups

variable (g : SL(2, ℤ))

/-- P. 42: the fixed points of `z ↦ (az + b)/(cz + d)` in the upper half plane are the roots of
`cz² + (d - a)z - b = 0`. -/
@[montpellier "144, 42"]
theorem fixed_iff (τ : ℍ) :
    g • τ = τ ↔ (g 1 0 : ℂ) * (τ : ℂ) ^ 2 + (g 1 1 - g 0 0) * τ - g 0 1 = 0 := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.specialLinearGroup_apply]
  have h : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
    simpa [UpperHalfPlane.denom] using this
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
  rw [div_eq_iff h, ← sub_eq_zero, ← neg_eq_zero]
  refine Eq.congr_left ?_
  ring

/-- P. 42: `Δ = (d - a)² + 4bc = (a + d)² - 4`, because `bc = ad - 1`. -/
@[montpellier "144, 42"]
theorem discriminant : (g 1 1 - g 0 0) ^ 2 + 4 * (g 0 1 * g 1 0) = (g 0 0 + g 1 1) ^ 2 - 4 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  linear_combination -4 * h

/-- P. 42: `g` has a fixed point in the upper half plane if and only if `Δ < 0`, that is
`|a + d| ≤ 1`, or `g = ±1`, a case which the page leaves aside. -/
@[montpellier "144, 42"]
theorem exists_fixed_iff : (∃ τ : ℍ, g • τ = τ) ↔ |g 0 0 + g 1 1| ≤ 1 ∨ g = 1 ∨ g = -1 := by
  have hd := discriminant g
  constructor
  · rintro ⟨τ, h⟩
    rw [fixed_iff] at h
    have hy := τ.im_pos
    have h1 := congrArg im h
    have h2 := congrArg re h
    simp only [sq, sub_im, add_im, mul_im, sub_re, add_re, mul_re, intCast_re, intCast_im,
      Complex.zero_re, Complex.zero_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at h1 h2
    have h3 : 2 * (g 1 0 : ℝ) * τ.re = g 0 0 - g 1 1 := by
      have : τ.im * (2 * (g 1 0 : ℝ) * τ.re + (g 1 1 - g 0 0)) = 0 := by linear_combination h1
      have := (mul_eq_zero.1 this).resolve_left hy.ne'
      linear_combination this
    have hd' : ((g 1 1 : ℝ) - g 0 0) ^ 2 + 4 * (g 0 1 * g 1 0) = (g 0 0 + g 1 1) ^ 2 - 4 := by
      exact_mod_cast hd
    have h4 : 4 * ((g 1 0 : ℝ) * τ.im) ^ 2 = 4 - (g 0 0 + g 1 1) ^ 2 := by
      linear_combination -hd' - 4 * (g 1 0 : ℝ) * h2 +
        (2 * g 1 0 * τ.re + g 0 0 - g 1 1 + 2 * (g 1 1 - g 0 0)) * h3
    by_cases hc : g 1 0 = 0
    · right
      rw [hc, Int.cast_zero, mul_zero, zero_mul] at h3
      have h5 : g 0 0 = g 1 1 := by exact_mod_cast (sub_eq_zero.1 h3.symm)
      have h6 := g.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero, h5] at h6
      have h7 : g 0 1 = 0 := by
        rw [hc, h5] at h2
        have : (g 0 1 : ℝ) = 0 := by linear_combination -h2
        exact_mod_cast this
      rcases mul_self_eq_one_iff.1 h6 with h8 | h8
      · left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc, h5, h7, h8]
      · right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc, h5, h7, h8]
    · left
      have h5 : (0 : ℝ) < ((g 1 0 : ℝ) * τ.im) ^ 2 := by
        have : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
        positivity
      have h6 : ((g 0 0 : ℝ) + g 1 1) ^ 2 < 4 := by linarith
      have h7 : (g 0 0 + g 1 1) ^ 2 < 2 ^ 2 := by
        have : (g 0 0 + g 1 1) ^ 2 < 4 := by exact_mod_cast h6
        lia
      have h8 := abs_lt_of_sq_lt_sq h7 (by norm_num)
      lia
  · rintro (h | rfl | rfl)
    · have hc : g 1 0 ≠ 0 := by
        intro hc
        have h1 := abs_le.1 h
        rw [hc, mul_zero, mul_zero, add_zero] at hd
        nlinarith [sq_nonneg (g 1 1 - g 0 0)]
      have hc' : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
      have h1 : (0 : ℝ) < 4 - (g 0 0 + g 1 1) ^ 2 := by
        have h1 := abs_le.1 h
        have : (g 0 0 + g 1 1) ^ 2 < 4 := by nlinarith
        have : ((g 0 0 : ℝ) + g 1 1) ^ 2 < 4 := by exact_mod_cast this
        linarith
      have h2 : (0 : ℝ) < √(4 - (g 0 0 + g 1 1) ^ 2) / (2 * |(g 1 0 : ℝ)|) := by positivity
      refine ⟨⟨⟨(g 0 0 - g 1 1) / (2 * g 1 0), _⟩, h2⟩, ?_⟩
      rw [fixed_iff]
      have hd' : ((g 1 1 : ℝ) - g 0 0) ^ 2 + 4 * (g 0 1 * g 1 0) = (g 0 0 + g 1 1) ^ 2 - 4 := by
        exact_mod_cast hd
      have h3 := Real.sq_sqrt h1.le
      have h4 : (g 1 0 : ℝ) * (√(4 - (g 0 0 + g 1 1) ^ 2) / (2 * |(g 1 0 : ℝ)|)) ^ 2 =
          (4 - (g 0 0 + g 1 1) ^ 2) / (4 * g 1 0) := by
        rw [div_pow, h3, mul_pow, sq_abs]
        field_simp
        ring
      apply Complex.ext
      · simp only [sq, sub_im, mul_im, sub_re, add_re, mul_re, intCast_re, intCast_im,
          Complex.zero_re]
        have h5 : (g 1 0 : ℝ) * ((g 0 0 - g 1 1) / (2 * g 1 0)) ^ 2 +
            (g 1 1 - g 0 0) * ((g 0 0 - g 1 1) / (2 * g 1 0)) - g 0 1 -
            (4 - (g 0 0 + g 1 1) ^ 2) / (4 * g 1 0) = 0 := by
          field_simp
          linear_combination -4 * hd'
        simp only [sq] at h4 h5
        linear_combination h5 - h4
      · simp only [sq, sub_im, add_im, mul_im, sub_re, mul_re, intCast_re, intCast_im,
          Complex.zero_im]
        field_simp
        ring
    · exact ⟨UpperHalfPlane.I, one_smul _ _⟩
    · refine ⟨UpperHalfPlane.I, ?_⟩
      rw [fixed_iff]
      simp

end Fixed

/-- P. 42: in the case `a + d = 0` the roots of `cz² - 2az - b = 0` are `(a ± i)/c`. -/
@[montpellier "144, 42"]
theorem page42_root {a b c : ℤ} (h : b * c = -1 - a ^ 2) (z : ℂ) :
    (c : ℂ) * z ^ 2 - 2 * a * z - b = 0 ↔ z = (a + I) / c ∨ z = (a - I) / c := by
  have hc : c ≠ 0 := by
    rintro rfl
    have := sq_nonneg a
    lia
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h' : (b : ℂ) * c = -1 - a ^ 2 := by exact_mod_cast h
  rw [eq_div_iff hc', eq_div_iff hc', ← sub_eq_zero (b := (a : ℂ) + I),
    ← sub_eq_zero (b := (a : ℂ) - I), ← mul_eq_zero, ← mul_right_inj' hc', mul_zero]
  refine Eq.congr_left ?_
  linear_combination (norm := ring_nf) -h' + I_sq

/-- P. 42: the page writes the roots `(a ± 2i)/2c`. This is right only for `a = 0`, the example of
the page: for `a = 1`, `b = -2`, `c = 1` neither of the two numbers is a root. -/
@[montpellier "144, 42"]
theorem page42_root_fails : (-2 * 1 : ℤ) = -1 - 1 ^ 2 ∧
    ∀ z : ℂ, z = (1 + 2 * I) / (2 * 1) ∨ z = (1 - 2 * I) / (2 * 1) →
      (1 : ℂ) * z ^ 2 - 2 * 1 * z - (-2 : ℤ) ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  rintro z (rfl | rfl) h
  · have := congrArg re h
    simp [sq] at this
    norm_num at this
  · have := congrArg re h
    simp [sq] at this
    norm_num at this

/-- P. 42: for `a = d = 0`, `b = -1`, `c = 1` the fixed point is `z = i`. -/
@[montpellier "144, 42"]
theorem page42_sigma : (((0 : ℤ) : ℂ) * I + (-1 : ℤ)) / ((1 : ℤ) * I + (0 : ℤ)) = I := by
  rw [div_eq_iff (by simp)]
  simp

/-- P. 44: the fixed point of `ρ`, `z ↦ 1/(-z + 1)`, is `1/2 + i√3/2 = exp(2iπ/6)`. -/
@[montpellier "144, 44"]
theorem page44_rho : cexp (2 * π * I / 6) = 1 / 2 + (√3 / 2 : ℝ) * I ∧
    1 / (-cexp (2 * π * I / 6) + 1) = cexp (2 * π * I / 6) := by
  have h : cexp (2 * π * I / 6) = 1 / 2 + (√3 / 2 : ℝ) * I := by
    rw [show 2 * π * I / 6 = (π / 3 : ℝ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    rfl
  refine ⟨h, ?_⟩
  rw [h]
  have h1 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : (1 / 2 + (√3 / 2 : ℝ) * I) * (-(1 / 2 + (√3 / 2 : ℝ) * I) + 1) = 1 := by
    push_cast
    linear_combination (-(√3 : ℝ) ^ 2 / 4 : ℂ) * I_sq + h1 / 4
  rw [one_div]
  exact inv_eq_of_mul_eq_one_left h2

/-! ### The sense of rotation (p. 46) -/

/-- P. 46: let `(z₁, z₂)` be a pair of `P𝒟`, and let `u` be the endomorphism of the real vector
space `ℂ` whose matrix in the basis `(z₁, z₂)` is `ρ`, or `σ = (0 1; -1 0)`: then `(z₁, u(z₁))` and
`(z₂, u(z₂))` are direct bases. (For `ρ`, `u(z₁) = -z₂` and `u(z₂) = z₁ + z₂`, for `σ`,
`u(z₁) = -z₂` and `u(z₂) = z₁`.) The basis `(x, y)` is direct when `area (x, y) < 0`. -/
@[montpellier "144, 46"]
theorem page46 {p : ℂ × ℂ} (hp : p ∈ PD) :
    area (p.1, -p.2) < 0 ∧ area (p.2, p.1 + p.2) < 0 ∧ area (p.2, p.1) < 0 := by
  rw [mem_PD] at hp
  simp only [area, neg_re, neg_im, add_re, add_im] at hp ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- P. 46, a precision on the reading: with the action `act` of p. 41 on the pairs, in place of the
endomorphism of `page46`, `ρ` and `σ` replace `(z₁, z₂)` by `(z₂, z₂ - z₁)` and `(z₂, -z₁)`, and the
four bases are indirect. -/
theorem page46_pairs {p : ℂ × ℂ} (hp : p ∈ PD) :
    act !![0, 1; -1, 1] p = (p.2, p.2 - p.1) ∧ act !![0, 1; -1, 0] p = (p.2, -p.1) ∧
    0 < area (p.1, p.2) ∧ 0 < area (p.2, p.2 - p.1) ∧ 0 < area (p.2, -p.1) := by
  rw [mem_PD] at hp
  refine ⟨Prod.ext (by simp [act]) (by simp [act]; ring), Prod.ext (by simp [act]) (by simp [act]),
    hp, ?_, ?_⟩ <;>
  · simp only [area, neg_re, neg_im, sub_re, sub_im] at hp ⊢
    linarith

/-! ### Page 33 -/

/-- P. 33, « formulaire (1981) »: the matrices written there for `τ₀` and `τ₁` have determinant
`1`, they are not of square `1` and are not the conjugates `ρτ_∞ρ⁻¹`, `ρ²τ_∞ρ⁻²`, as the lines
beside them require. Those of p. 29, `tau 0 = (1 0; 2 -1)` and `tau 1 = (1 -2; 0 -1)`, satisfy all
of them (`tau_relations`): the sign of the first coefficient is to be changed, with that of `-2` in
the first matrix. -/
@[montpellier "144, 33"]
theorem page33_tau_fails :
    (!![-1, 0; -2, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 ≠ 1 ∧
    (!![-1, -2; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 ≠ 1 ∧
    (rho * tau 2 * rho⁻¹).val = !![1, 0; 2, -1] ∧
    (rho ^ 2 * tau 2 * (rho ^ 2)⁻¹).val = !![1, -2; 0, -1] := by
  decide +kernel

end Grothendieck.Folder144
