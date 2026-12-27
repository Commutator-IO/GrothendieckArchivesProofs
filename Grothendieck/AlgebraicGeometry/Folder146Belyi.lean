/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 146, pages 64 and 66: the equations of the monogon and of the bigon

Page 64 finds the rational functions `g₁(z) = -(z - 1)²/(4z)` and
`g₂(z) = g₁(z²) = -(z - 1/z)²/4`, called on the page the equations of the monogon and of the bigon.
Many words of the page are illegible.

## Main results

* `g1_eq`: (26), `g₁(z) = ψ(φ(z)²)` with `φ(z) = (z - 1)/(z + 1)` and `ψ(z) = z/(z - 1)`;
  `phi_values`, `psi_values`: the values of `φ` and `ψ`;
* `g2_eq`: (27);
* `g1_mem_iff`, `g2_mem_iff` (ours): the inverse image of the segment `[0, 1]` is the unit circle,
  for both; `g1_eq_zero_iff`, `g2_eq_zero_iff`: it has one point above `0` for `g₁`, two for `g₂`,
  which are the vertices of the monogon and of the bigon;
* `g1_deriv_eq_zero`, `g2_deriv_eq_zero` (ours): the critical values, for `z ≠ 0`, are `0` and `1`.
-/

@[expose] public section

namespace Grothendieck.Folder146.Belyi

/-- P. 64: `φ(z) = (z - 1)/(z + 1)`. -/
@[montpellier "146, 64"]
noncomputable def phi (z : ℂ) : ℂ := (z - 1) / (z + 1)

/-- P. 64: `ψ(z) = σ₀(z) = z/(z - 1)`. -/
@[montpellier "146, 64"]
noncomputable def psi (z : ℂ) : ℂ := z / (z - 1)

/-- P. 64, (26): `g₁(z) = -(z - 1)²/(4z)`. -/
@[montpellier "146, 64"]
noncomputable def g1 (z : ℂ) : ℂ := -(1 / 4) * ((z - 1) ^ 2 / z)

/-- P. 64, (27): `g₂(z) = g₁(z²)`. -/
@[montpellier "146, 64"]
noncomputable def g2 (z : ℂ) : ℂ := g1 (z ^ 2)

/-- P. 64: `φ` sends `1` to `0`, and its pole is `-1`. The page also asks that `0` or `∞` be sent to
`1`: this is the case of `∞`, and for `0` it is so after the square, `φ(0) = -1`. -/
@[montpellier "146, 64"]
theorem phi_values : phi 1 = 0 ∧ phi 0 = -1 ∧ phi 0 ^ 2 = 1 := by
  norm_num [phi]

/-- P. 64: `ψ` sends `0` to `0`; `ψ(z) = 1` has no finite solution, and `ψ` has its pole at `1`. -/
@[montpellier "146, 64"]
theorem psi_values : psi 0 = 0 ∧ ∀ z, z ≠ 1 → psi z ≠ 1 := by
  refine ⟨by simp [psi], fun z hz h => ?_⟩
  rw [psi, div_eq_one_iff_eq (sub_ne_zero.2 hz)] at h
  exact one_ne_zero (by linear_combination h : (1 : ℂ) = 0)

/-- P. 64, (26): `g₁(z) = ψ(φ(z)²)`. -/
@[montpellier "146, 64"]
theorem g1_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ -1) : g1 z = psi (phi z ^ 2) := by
  have h2 : z + 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have h3 : ((z - 1) / (z + 1)) ^ 2 - 1 = -4 * z / (z + 1) ^ 2 := by
    field_simp
    ring
  rw [psi, phi, h3, g1]
  field_simp

/-- P. 64, (27): `g₂(z) = -(z² - 1)²/(4z²) = -(z - 1/z)²/4`. -/
@[montpellier "146, 64"]
theorem g2_eq (z : ℂ) (h : z ≠ 0) : g2 z = -(1 / 4) * ((z ^ 2 - 1) ^ 2 / z ^ 2) ∧
    g2 z = -(1 / 4) * (z - 1 / z) ^ 2 := by
  refine ⟨rfl, ?_⟩
  rw [g2, g1]
  field_simp

/-- P. 66: the value at `i`. -/
@[montpellier "146, 66"]
theorem g1_I : g1 Complex.I = 1 / 2 := by
  have h : (Complex.I - 1) ^ 2 = -2 * Complex.I := by linear_combination Complex.I_sq
  rw [g1, h, mul_div_assoc, div_self Complex.I_ne_zero]
  norm_num

theorem g1_sub_one {z : ℂ} (h : z ≠ 0) : g1 z - 1 = -(1 / 4) * ((z + 1) ^ 2 / z) := by
  rw [g1]
  field_simp
  ring

/-- The only point above `0` is `1`, and the only point above `1` is `-1`. -/
theorem g1_eq_zero_iff {z : ℂ} (h : z ≠ 0) : (g1 z = 0 ↔ z = 1) ∧ (g1 z = 1 ↔ z = -1) := by
  constructor
  · rw [g1, mul_eq_zero, or_iff_right (by norm_num), div_eq_zero_iff, or_iff_left h, sq_eq_zero_iff,
      sub_eq_zero]
  · rw [← sub_eq_zero, g1_sub_one h, mul_eq_zero, or_iff_right (by norm_num), div_eq_zero_iff,
      or_iff_left h, sq_eq_zero_iff, eq_neg_iff_add_eq_zero]

/-- The points above `0` are `1` and `-1`, and the points above `1` are `i` and `-i`. -/
theorem g2_eq_zero_iff {z : ℂ} (h : z ≠ 0) :
    (g2 z = 0 ↔ z = 1 ∨ z = -1) ∧ (g2 z = 1 ↔ z = Complex.I ∨ z = -Complex.I) := by
  have h2 := g1_eq_zero_iff (pow_ne_zero 2 h)
  refine ⟨h2.1.trans sq_eq_one_iff, h2.2.trans ?_⟩
  rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- The inverse image by `g₁` of the segment `[0, 1]` is the unit circle. -/
theorem g1_mem_iff {z : ℂ} (h : z ≠ 0) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ g1 z = t) ↔ ‖z‖ = 1 := by
  have key (t : ℂ) : g1 z = t ↔ z ^ 2 - (2 - 4 * t) * z + 1 = 0 := by
    rw [g1, ← sub_eq_zero]
    constructor
    · intro h1
      field_simp at h1
      linear_combination -h1
    · intro h1
      field_simp
      linear_combination -h1
  have hn : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  constructor
  · rintro ⟨t, h0, h1, ht⟩
    have h2 := (key t).1 ht
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at hr hi
    have h3 : z.im * (z.re - (1 - 2 * t)) = 0 := by linear_combination hi / 2
    have h4 : z.re * z.re + z.im * z.im = 1 := by
      obtain h5 | h5 := mul_eq_zero.1 h3
      · rw [h5] at hr ⊢
        have h6 : (z.re - (1 - 2 * t)) ^ 2 + 4 * t * (1 - t) = 0 := by linear_combination hr
        have h7 : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
        have h8 : (z.re - (1 - 2 * t)) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - (1 - 2 * t))]
        have h9 : z.re = 1 - 2 * t := by linear_combination pow_eq_zero_iff two_ne_zero |>.1 h8
        have h10 : t * (1 - t) = 0 := by nlinarith
        rw [h9]
        linear_combination -4 * h10
      · have h6 : z.re = 1 - 2 * t := by linear_combination h5
        rw [h6] at hr ⊢
        linear_combination -hr
    have h5 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hn, h4]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h5
  · intro h1
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← hn, Complex.normSq_eq_norm_sq, h1, one_pow]
    have h3 := abs_le.1 ((Complex.abs_re_le_norm z).trans h1.le)
    refine ⟨(1 - z.re) / 2, by linarith [h3.2], by linarith [h3.1], (key _).2 ?_⟩
    have h4 : (2 - 4 * (((1 - z.re) / 2 : ℝ) : ℂ)) = 2 * (z.re : ℂ) := by
      push_cast
      ring
    rw [h4]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re, Complex.re_ofNat,
        Complex.im_ofNat]
      linear_combination -h2
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring

/-- The inverse image by `g₂` of the segment `[0, 1]` is the unit circle. -/
theorem g2_mem_iff {z : ℂ} (h : z ≠ 0) : (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ g2 z = t) ↔ ‖z‖ = 1 := by
  refine (g1_mem_iff (pow_ne_zero 2 h)).trans ?_
  rw [norm_pow]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero

theorem hasDerivAt_g1 {z : ℂ} (h : z ≠ 0) :
    HasDerivAt g1 (-(1 / 4) * ((z - 1) * (z + 1) / z ^ 2)) z := by
  have h1 : HasDerivAt g1 _ z :=
    ((((hasDerivAt_id z).sub_const 1).pow 2).div (hasDerivAt_id z) h).const_mul (-(1 / 4))
  refine h1.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The critical points of `g₁` in `ℂ*` are `1` and `-1`, with the values `0` and `1`. -/
theorem g1_deriv_eq_zero {z : ℂ} (h : z ≠ 0) (hd : deriv g1 z = 0) : g1 z = 0 ∨ g1 z = 1 := by
  rw [(hasDerivAt_g1 h).deriv, mul_eq_zero, or_iff_right (by norm_num), div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 h), mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero] at hd
  exact hd.imp (g1_eq_zero_iff h).1.2 (g1_eq_zero_iff h).2.2

/-- The critical values of `g₂` on `ℂ*` are `0` and `1`. -/
theorem g2_deriv_eq_zero {z : ℂ} (h : z ≠ 0) (hd : deriv g2 z = 0) : g2 z = 0 ∨ g2 z = 1 := by
  have h0 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h1 : HasDerivAt g2 _ z :=
    HasDerivAt.comp (h₂ := g1) (h := fun w : ℂ => w ^ 2) z (hasDerivAt_g1 (pow_ne_zero 2 h)) h0
  have h2 : deriv g1 (z ^ 2) = 0 := by
    rw [(hasDerivAt_g1 (pow_ne_zero 2 h)).deriv]
    rw [h1.deriv] at hd
    refine (mul_eq_zero.1 hd).resolve_right ?_
    exact mul_ne_zero two_ne_zero h
  exact g1_deriv_eq_zero (pow_ne_zero 2 h) h2

end Grothendieck.Folder146.Belyi
