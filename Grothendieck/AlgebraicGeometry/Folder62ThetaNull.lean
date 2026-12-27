/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiTheta
public import Grothendieck.AlgebraicGeometry.Folder62ThetaComplements
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, page 89: the `eᵢ` and `η₁` through `Θ`, and `Θ'0 = πΘ₁0 Θ₂0 Θ₃0`

For `(ω₁, ω₂)` direct (`Im t > 0`, `t = ω₂/ω₁`), derivatives in `v` at `0`.

## Main results

* `p89_e_theta`: `eᵢ = (1/2ω₁)²(⅓ Θ'''0/Θ'0 − Θᵢ''0/Θᵢ0)` and `2η₁ω₁ = −Θ'''0/(6Θ'0)`.
* `p89_theta_null`: `Θ'0 = πΘ₁0 Θ₂0 Θ₃0`, from `e₁ + e₂ + e₃ = 0` and the heat equation.
* `p89_e_fourth_powers`: (15), the `eᵢ` through the fourth powers of the `Θᵢ0`, with `⅓` before
  `e₃`; the page reads « ½ », and `p89_e₃_half_fails` shows that this fails.
* `p89_jacobi_identity`: `Θ₃0⁴ = Θ₁0⁴ + Θ₂0⁴`.

## References

* A. Grothendieck, folder 62, p. 89; transcription
  `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62ThetaNull

open Complex PeriodPair Filter Folder62Zeta Folder62Classical Folder62Jacobi
open scoped Real Topology

/-! ### The series `Σ cₙ (2iπ(n − s))ᵏ e^{(n − s)² iπt + 2(n − s) iπv}` -/

/-- The general term of the four `Θ` series and of their derivatives in `v`. -/
noncomputable def serTerm (c : ℤ → ℂ) (s : ℝ) (k : ℕ) (v t : ℂ) (n : ℤ) : ℂ :=
  c n * (2 * ((n : ℂ) - s) * I * π) ^ k *
    exp (((n : ℂ) - s) ^ 2 * I * π * t + 2 * ((n : ℂ) - s) * I * π * v)

/-- `Σ cₙ (2iπ(n − s))ᵏ e^{(n − s)² iπt + 2(n − s) iπv}`. -/
noncomputable def ser (c : ℤ → ℂ) (s : ℝ) (k : ℕ) (v t : ℂ) : ℂ := ∑' n : ℤ, serTerm c s k v t n

/-- A bound of the terms for `Im t ≥ δ`, `|Im v| ≤ R`. -/
noncomputable def serBound (δ R : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  (2 * π) ^ k * (|(n : ℝ)| + 1) ^ k *
    (Real.exp (2 * π * R) * Real.exp (-π * (δ * n ^ 2 - 2 * (δ + R) * |(n : ℝ)|)))

theorem summable_serBound {δ : ℝ} (hδ : 0 < δ) (R : ℝ) (k : ℕ) : Summable (serBound δ R k) := by
  have h : ∀ j : ℕ, Summable fun n : ℤ =>
      (|(n : ℝ)| ^ j * Real.exp (-π * (δ * n ^ 2 - 2 * (δ + R) * |(n : ℝ)|))) := fun j => by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound (δ + R) hδ j
  have h1 := (((h k).add (h 0)).mul_left (2 ^ (k - 1))).mul_left
    ((2 * π) ^ k * Real.exp (2 * π * R))
  refine Summable.of_nonneg_of_le (fun n => by unfold serBound; positivity) (fun n => ?_) h1
  have h2 := add_pow_le (abs_nonneg (n : ℝ)) zero_le_one k
  rw [serBound, one_pow] at *
  calc _ = (2 * π) ^ k * Real.exp (2 * π * R) * ((|(n : ℝ)| + 1) ^ k *
        Real.exp (-π * (δ * n ^ 2 - 2 * (δ + R) * |(n : ℝ)|))) := by ring
    _ ≤ (2 * π) ^ k * Real.exp (2 * π * R) * ((2 ^ (k - 1) * (|(n : ℝ)| ^ k + 1)) *
        Real.exp (-π * (δ * n ^ 2 - 2 * (δ + R) * |(n : ℝ)|))) := by gcongr
    _ = _ := by rw [pow_zero]; ring

variable {c : ℤ → ℂ} {s : ℝ}

theorem norm_serTerm_le (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) {δ R : ℝ} (hδ : 0 < δ)
    {v t : ℂ} (ht : δ ≤ t.im) (hv : |v.im| ≤ R) (k : ℕ) (n : ℤ) :
    ‖serTerm c s k v t n‖ ≤ serBound δ R k n := by
  have hα : ((n : ℂ) - s) = (((n : ℝ) - s : ℝ) : ℂ) := by push_cast; ring
  set α : ℝ := (n : ℝ) - s with hαd
  have h1 : |α| ≤ |(n : ℝ)| + 1 := by
    rw [hαd]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hs]; linarith
  have h2 : (n : ℝ) ^ 2 - 2 * |(n : ℝ)| ≤ α ^ 2 := by
    have h3 : (n : ℝ) * s ≤ |(n : ℝ)| := by
      calc (n : ℝ) * s ≤ |(n : ℝ)| * s := by gcongr; exact le_abs_self _
        _ ≤ |(n : ℝ)| * 1 := by gcongr
        _ = _ := mul_one _
    rw [hαd]; nlinarith [sq_nonneg s]
  have h3 : (((α : ℂ)) ^ 2 * I * π * t + 2 * (α : ℂ) * I * π * v).re =
      -π * (α ^ 2 * t.im) - 2 * π * (α * v.im) := by
    rw [show ((α : ℂ)) ^ 2 * I * π * t + 2 * (α : ℂ) * I * π * v =
      ((α ^ 2 * π : ℝ) : ℂ) * (I * t) + ((2 * α * π : ℝ) : ℂ) * (I * v) by push_cast; ring]
    rw [add_re, re_ofReal_mul, re_ofReal_mul, I_mul_re, I_mul_re]
    ring
  have h4 : -(α * v.im) ≤ (|(n : ℝ)| + 1) * R := by
    calc -(α * v.im) ≤ |α * v.im| := neg_le_abs _
      _ = |α| * |v.im| := abs_mul _ _
      _ ≤ _ := by gcongr
  have h5 : δ * ((n : ℝ) ^ 2 - 2 * |(n : ℝ)|) ≤ α ^ 2 * t.im := by
    calc δ * ((n : ℝ) ^ 2 - 2 * |(n : ℝ)|) ≤ δ * α ^ 2 := by gcongr
      _ ≤ t.im * α ^ 2 := by gcongr
      _ = _ := mul_comm _ _
  have hπ := Real.pi_pos
  rw [serTerm, hα, norm_mul, norm_mul, norm_pow, Complex.norm_exp, h3, serBound, ← Real.exp_add]
  have h6 : ‖(2 * (α : ℂ) * I * π)‖ = 2 * π * |α| := by
    simp [abs_of_pos hπ]; ring
  rw [h6]
  have h7 : ‖c n‖ * (2 * π * |α|) ^ k ≤ (2 * π) ^ k * (|(n : ℝ)| + 1) ^ k := by
    rw [← mul_pow]
    calc ‖c n‖ * (2 * π * |α|) ^ k ≤ 1 * (2 * π * |α|) ^ k := by gcongr; exact hc n
      _ ≤ 1 * (2 * π * (|(n : ℝ)| + 1)) ^ k := by gcongr
      _ = _ := one_mul _
  refine mul_le_mul h7 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h5 hπ.le, mul_le_mul_of_nonneg_left h4 hπ.le]

theorem summable_serTerm (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) (v : ℂ) {t : ℂ}
    (ht : 0 < t.im) : Summable (serTerm c s k v t) :=
  Summable.of_norm_bounded (summable_serBound ht |v.im| k)
    fun n => norm_serTerm_le hc hs hs1 ht le_rfl le_rfl k n

/-- The derivative in `v` of the series is the next one. -/
theorem hasDerivAt_ser_left (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) (v : ℂ)
    {t : ℂ} (ht : 0 < t.im) : HasDerivAt (fun v => ser c s k v t) (ser c s (k + 1) v t) v := by
  have hU : IsOpen {w : ℂ | |w.im| < |v.im| + 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hv : v ∈ {w : ℂ | |w.im| < |v.im| + 1} := by simp
  have hterm : ∀ n w, HasDerivAt (fun w => serTerm c s k w t n) (serTerm c s (k + 1) w t n) w := by
    intro n w
    have h1 := ((((hasDerivAt_id w).const_mul (2 * ((n : ℂ) - s) * I * π)).const_add
      (((n : ℂ) - s) ^ 2 * I * π * t)).cexp).const_mul (c n * (2 * ((n : ℂ) - s) * I * π) ^ k)
    refine h1.congr_deriv ?_
    rw [serTerm, id]
    ring
  have hd := differentiableOn_tsum_of_summable_norm (summable_serBound ht (|v.im| + 1) k)
    (F := fun n w => serTerm c s k w t n)
    (fun n w _ => (hterm n w).differentiableAt.differentiableWithinAt) hU
    (fun n w hw => norm_serTerm_le hc hs hs1 ht le_rfl (le_of_lt hw) k n)
  have h1 := hasSum_deriv_of_summable_norm (summable_serBound ht (|v.im| + 1) k)
    (F := fun n w => serTerm c s k w t n)
    (fun n w _ => (hterm n w).differentiableAt.differentiableWithinAt) hU
    (fun n w hw => norm_serTerm_le hc hs hs1 ht le_rfl (le_of_lt hw) k n) hv
  have h2 := (hd.differentiableAt (hU.mem_nhds hv)).hasDerivAt
  rw [← h1.tsum_eq] at h2
  refine h2.congr_deriv ?_
  exact tsum_congr fun n => (hterm n v).deriv

/-- The heat equation: the derivative in `t` is `1/4iπ` times the second derivative in `v`. -/
theorem hasDerivAt_ser_right (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) (v : ℂ)
    {t : ℂ} (ht : 0 < t.im) :
    HasDerivAt (fun t => ser c s k v t) (1 / (4 * π * I) * ser c s (k + 2) v t) t := by
  have hδ : 0 < t.im / 2 := half_pos ht
  have hU : IsOpen {w : ℂ | t.im / 2 < w.im} := isOpen_lt continuous_const (by fun_prop)
  have hv : t ∈ {w : ℂ | t.im / 2 < w.im} := half_lt_self ht
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hterm : ∀ n w, HasDerivAt (fun w => serTerm c s k v w n)
      (1 / (4 * π * I) * serTerm c s (k + 2) v w n) w := by
    intro n w
    have h1 := ((((hasDerivAt_id w).const_mul (((n : ℂ) - s) ^ 2 * I * π)).add_const
      (2 * ((n : ℂ) - s) * I * π * v)).cexp).const_mul (c n * (2 * ((n : ℂ) - s) * I * π) ^ k)
    refine h1.congr_deriv ?_
    rw [serTerm, id, pow_add]
    field_simp
    ring_nf
  have hd := differentiableOn_tsum_of_summable_norm (summable_serBound hδ |v.im| k)
    (F := fun n w => serTerm c s k v w n)
    (fun n w _ => (hterm n w).differentiableAt.differentiableWithinAt) hU
    (fun n w hw => norm_serTerm_le hc hs hs1 hδ (le_of_lt hw) le_rfl k n)
  have h1 := hasSum_deriv_of_summable_norm (summable_serBound hδ |v.im| k)
    (F := fun n w => serTerm c s k v w n)
    (fun n w _ => (hterm n w).differentiableAt.differentiableWithinAt) hU
    (fun n w hw => norm_serTerm_le hc hs hs1 hδ (le_of_lt hw) le_rfl k n) hv
  have h2 := (hd.differentiableAt (hU.mem_nhds hv)).hasDerivAt
  rw [← h1.tsum_eq] at h2
  refine h2.congr_deriv ?_
  rw [ser, ← tsum_mul_left]
  exact tsum_congr fun n => (hterm n t).deriv

/-! ### The four functions -/

/-- The coefficients `(−1)ⁿ`. -/
noncomputable def cAlt (n : ℤ) : ℂ := (-1) ^ n

/-- The coefficients `−(1/i)(−1)ⁿ` of `Θ`. -/
noncomputable def cΘ (n : ℤ) : ℂ := -(1 / I) * (-1) ^ n

/-- The coefficients `1`. -/
def cOne (_ : ℤ) : ℂ := 1

theorem norm_cAlt (n : ℤ) : ‖cAlt n‖ ≤ 1 := by simp [cAlt]

theorem norm_cΘ (n : ℤ) : ‖cΘ n‖ ≤ 1 := by simp [cΘ]

theorem norm_cOne (n : ℤ) : ‖cOne n‖ ≤ 1 := by simp [cOne]

theorem Θ_eq_ser (v t : ℂ) : Θ v t = ser cΘ (1 / 2) 0 v t := by
  rw [Θ, ser, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [θterm, serTerm, cΘ]
  push_cast
  ring_nf

theorem Θ₁_eq_ser (v t : ℂ) : Θ₁ v t = ser cOne (1 / 2) 0 v t := by
  rw [Θ₁, ser]
  refine tsum_congr fun n => ?_
  rw [serTerm, cOne]
  push_cast
  ring_nf

theorem Θ₂_eq_ser (v t : ℂ) : Θ₂ v t = ser cAlt 0 0 v t := by
  rw [Θ₂, ser]
  refine tsum_congr fun n => ?_
  rw [serTerm, cAlt]
  push_cast
  ring_nf

theorem Θ₃_eq_ser (v t : ℂ) : Θ₃ v t = ser cOne 0 0 v t := by
  rw [Θ₃, ser]
  refine tsum_congr fun n => ?_
  rw [serTerm, cOne]
  push_cast
  ring_nf

/-! ### The `eᵢ` and `η₁` through the derivatives at `0` -/

section Lattice

variable {L : PeriodPair} {a b : ℂ}

/-- `Θ₃(v + t/2|t) = e^{−iπ(t/4 + v)} Θ₁(v|t)`. -/
theorem Θ₃_add_half_t (v t : ℂ) :
    Θ₃ (v + t / 2) t = exp (-(I * π * (t / 4 + v))) * Θ₁ v t := by
  rw [Θ₃, Θ₁, ← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← exp_add, Equiv.subRight_apply]
  push_cast
  ring_nf

theorem hasDerivAt_gauss (ha : a ≠ 0) (z u : ℂ) :
    HasDerivAt (fun u => exp (z * u ^ 2 / (2 * a)))
      (exp (z * u ^ 2 / (2 * a)) * (z * u / a)) u := by
  refine ((((hasDerivAt_pow 2 u).const_mul z).div_const (2 * a)).cexp).congr_deriv ?_
  push_cast
  field_simp

/-- `℘w` from `σ_w = e^{zu²/2a} F(u/2a)/F(0)`: compare the second derivatives at `0`. -/
theorem e_of_sigmaAt {w z : ℂ} (hw : IsHalf L w) (ha : a ≠ 0) {F F₁ : ℂ → ℂ} {F₂ : ℂ}
    (hF : ∀ v, HasDerivAt F (F₁ v) v) (hF₁ : HasDerivAt F₁ F₂ 0) (F0 : F 0 ≠ 0)
    (h : ∀ u, sigmaAt L w u = exp (z * u ^ 2 / (2 * a)) * (F (u / (2 * a)) / F 0)) :
    ℘[L] w = -(z / a) - F₂ / F 0 / (2 * a) ^ 2 := by
  have hE := hasDerivAt_gauss ha z
  have hS : ∀ u, HasDerivAt (fun u : ℂ => u / (2 * a)) (1 / (2 * a)) u :=
    fun u => (hasDerivAt_id u).div_const _
  have h1 : ∀ u, HasDerivAt (sigmaAt L w) (exp (z * u ^ 2 / (2 * a)) * (z * u / a) *
      (F (u / (2 * a)) / F 0) + exp (z * u ^ 2 / (2 * a)) *
        (F₁ (u / (2 * a)) * (1 / (2 * a)) / F 0)) u := by
    intro u
    exact ((hE u).mul (((hF _).comp u (hS u)).div_const _)).congr_of_eventuallyEq (.of_forall h)
  -- the derivative of `σ_w` is `(ζ(u + w) − ζw)σ_w`
  have h2 : ∀ u, u + w ∉ L.lattice → HasDerivAt (sigmaAt L w)
      ((weierstrassZeta L (u + w) - weierstrassZeta L w) * sigmaAt L w u) u := by
    intro u hu
    have d1 : HasDerivAt (fun u => weierstrassSigma L (u + w)) _ u :=
      (hasDerivAt_weierstrassSigma L hu).comp_add_const u w
    have d2 : HasDerivAt (fun z => exp (-weierstrassZeta L w * z)) _ u :=
      ((hasDerivAt_id u).const_mul (-weierstrassZeta L w)).cexp
    have d3 : HasDerivAt (sigmaAt L w) _ u :=
      (d1.const_mul (1 / weierstrassSigma L w)).mul d2
    refine d3.congr_deriv ?_
    rw [sigmaAt, id]
    ring
  have h3 : (fun u => exp (z * u ^ 2 / (2 * a)) * (z * u / a) *
      (F (u / (2 * a)) / F 0) + exp (z * u ^ 2 / (2 * a)) *
        (F₁ (u / (2 * a)) * (1 / (2 * a)) / F 0)) =ᶠ[𝓝 0]
      fun u => (weierstrassZeta L (u + w) - weierstrassZeta L w) * sigmaAt L w u := by
    filter_upwards [hw.isOpen_domain.mem_nhds hw.zero_mem_domain] with u hu
      using (h1 u).unique (h2 u hu)
  have hw0 := hw.zero_mem_domain
  have d1 : HasDerivAt (fun u => (weierstrassZeta L (u + w) - weierstrassZeta L w) * sigmaAt L w u)
      _ 0 := (((hasDerivAt_weierstrassZeta L hw0).comp_add_const 0 w).sub_const _).mul (h2 0 hw0)
  have hF₁' : HasDerivAt F₁ F₂ ((0 : ℂ) / (2 * a)) := by rwa [zero_div]
  have d2 := (((hE 0).mul (((hasDerivAt_id (0 : ℂ)).const_mul z).div_const a)).mul
    (((hF _).comp 0 (hS 0)).div_const (F 0))).add
      ((hE 0).mul (((hF₁'.comp 0 (hS 0)).mul_const (1 / (2 * a))).div_const (F 0)))
  have h4 := d1.unique (d2.congr_of_eventuallyEq h3.symm)
  simp only [zero_add, hw.sigmaAt_zero, sub_self, id, mul_zero, zero_mul, zero_div, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, exp_zero, one_mul, add_zero,
    Function.comp_apply, Pi.mul_apply] at h4
  rw [div_self F0] at h4
  rw [← neg_neg (℘[L] w), h4]
  field_simp
  ring

/-- The third derivative of `σ` at `0` is `0`. -/
theorem sigma_third (L : PeriodPair) : deriv (deriv (deriv (weierstrassSigma L))) 0 = 0 := by
  have hSd := differentiable_sigmaProd L
  have hd : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ (deriv f) := fun hf =>
    (hf.contDiff (n := 2)).differentiable_deriv_two
  have h0 : weierstrassSigma L = fun u => u * sigmaProd L u := rfl
  have h1 : deriv (weierstrassSigma L) = fun u => sigmaProd L u + u * deriv (sigmaProd L) u := by
    funext u
    have d : HasDerivAt (fun u => u * sigmaProd L u) _ u :=
      (hasDerivAt_id u).mul (hSd u).hasDerivAt
    rw [h0, d.deriv]
    simp
  have h2 : deriv (deriv (weierstrassSigma L)) =
      fun u => 2 * deriv (sigmaProd L) u + u * deriv (deriv (sigmaProd L)) u := by
    funext u
    have d : HasDerivAt (fun u => sigmaProd L u + u * deriv (sigmaProd L) u) _ u :=
      (hSd u).hasDerivAt.add ((hasDerivAt_id u).mul (hd hSd u).hasDerivAt)
    rw [h1, d.deriv]
    simp only [id]; ring
  have d : HasDerivAt
      (fun u => 2 * deriv (sigmaProd L) u + u * deriv (deriv (sigmaProd L)) u) _ 0 :=
    ((hd hSd 0).hasDerivAt.const_mul 2).add
      ((hasDerivAt_id (0 : ℂ)).mul (hd (hd hSd) 0).hasDerivAt)
  rw [h2, d.deriv]
  have h3 := (Folder62ThetaComplements.sigmaProd_derivatives L).2.2.1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h3
  simp [h3]

/-- `ζa` from `σ = C e^{zu²/2a} F(u/2a)`: compare the third derivatives at `0`. -/
theorem zeta_of_sigma {C z : ℂ} (hC : C ≠ 0) (ha : a ≠ 0) {F F₁ F₂ : ℂ → ℂ} {F₃ : ℂ}
    (hF : ∀ v, HasDerivAt F (F₁ v) v) (hF₁ : ∀ v, HasDerivAt F₁ (F₂ v) v)
    (hF₂ : HasDerivAt F₂ F₃ 0) (F0 : F 0 = 0)
    (h : ∀ u, weierstrassSigma L u = C * exp (z * u ^ 2 / (2 * a)) * F (u / (2 * a))) :
    3 * (z / a) * F₁ 0 + F₃ / (2 * a) ^ 2 = 0 := by
  have hE := hasDerivAt_gauss ha z
  have hS : ∀ u, HasDerivAt (fun u : ℂ => u / (2 * a)) (1 / (2 * a)) u :=
    fun u => (hasDerivAt_id u).div_const _
  have hl : ∀ u, HasDerivAt (fun u : ℂ => z * u / a) (z * 1 / a) u :=
    fun u => ((hasDerivAt_id u).const_mul z).div_const a
  have h1 : deriv (weierstrassSigma L) = fun u => C * (exp (z * u ^ 2 / (2 * a)) *
      (z * u / a * F (u / (2 * a)) + F₁ (u / (2 * a)) * (1 / (2 * a)))) := by
    funext u
    have d : HasDerivAt (fun u => C * (exp (z * u ^ 2 / (2 * a)) * F (u / (2 * a)))) _ u :=
      ((hE u).mul ((hF _).comp u (hS u))).const_mul C
    rw [show weierstrassSigma L = fun u => C * (exp (z * u ^ 2 / (2 * a)) * F (u / (2 * a))) from
      funext fun u => by rw [h, mul_assoc], d.deriv]
    simp only [Function.comp_apply]
    ring
  have h2 : deriv (deriv (weierstrassSigma L)) = fun u => C * (exp (z * u ^ 2 / (2 * a)) *
      (((z * u / a) * (z * u / a) + z / a) * F (u / (2 * a)) +
        2 * (z * u / a) * (F₁ (u / (2 * a)) * (1 / (2 * a))) +
          F₂ (u / (2 * a)) * (1 / (2 * a)) ^ 2)) := by
    funext u
    have d : HasDerivAt (fun u => C * (exp (z * u ^ 2 / (2 * a)) *
        (z * u / a * F (u / (2 * a)) + F₁ (u / (2 * a)) * (1 / (2 * a))))) _ u :=
      ((hE u).mul (((hl u).mul ((hF _).comp u (hS u))).add
        (((hF₁ _).comp u (hS u)).mul_const (1 / (2 * a))))).const_mul C
    rw [h1, d.deriv]
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have h3 := sigma_third L
  have hF₂' : HasDerivAt F₂ F₃ ((0 : ℂ) / (2 * a)) := by rwa [zero_div]
  have d : HasDerivAt (fun u => C * (exp (z * u ^ 2 / (2 * a)) *
      (((z * u / a) * (z * u / a) + z / a) * F (u / (2 * a)) +
        2 * (z * u / a) * (F₁ (u / (2 * a)) * (1 / (2 * a))) +
          F₂ (u / (2 * a)) * (1 / (2 * a)) ^ 2))) _ 0 :=
    ((hE 0).mul (((((hl 0).mul (hl 0)).add_const (z / a)).mul ((hF _).comp 0 (hS 0))).add
      (((hl 0).const_mul 2).mul (((hF₁ _).comp 0 (hS 0)).mul_const (1 / (2 * a)))) |>.add
        ((hF₂'.comp 0 (hS 0)).mul_const ((1 / (2 * a)) ^ 2)))).const_mul C
  rw [h2, d.deriv] at h3
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply,
    zero_div, F0, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, exp_zero, one_mul] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left hC
  field_simp at h4 ⊢
  linear_combination h4

theorem iteratedDeriv_ser (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℂ} (ht : 0 < t.im)
    (k : ℕ) : iteratedDeriv k (fun v => ser c s 0 v t) = fun v => ser c s k v t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun v => (hasDerivAt_ser_left hc hs hs1 k v ht).deriv

theorem iteratedDeriv_Θ {t : ℂ} (ht : 0 < t.im) (k : ℕ) :
    iteratedDeriv k (fun v => Θ v t) 0 = ser cΘ (1 / 2) k 0 t := by
  rw [show (fun v => Θ v t) = fun v => ser cΘ (1 / 2) 0 v t from funext fun v => Θ_eq_ser v t,
    iteratedDeriv_ser norm_cΘ (by norm_num) (by norm_num) ht]

theorem iteratedDeriv_Θ₁ {t : ℂ} (ht : 0 < t.im) (k : ℕ) :
    iteratedDeriv k (fun v => Θ₁ v t) 0 = ser cOne (1 / 2) k 0 t := by
  rw [show (fun v => Θ₁ v t) = fun v => ser cOne (1 / 2) 0 v t from funext fun v => Θ₁_eq_ser v t,
    iteratedDeriv_ser norm_cOne (by norm_num) (by norm_num) ht]

theorem iteratedDeriv_Θ₂ {t : ℂ} (ht : 0 < t.im) (k : ℕ) :
    iteratedDeriv k (fun v => Θ₂ v t) 0 = ser cAlt 0 k 0 t := by
  rw [show (fun v => Θ₂ v t) = fun v => ser cAlt 0 0 v t from funext fun v => Θ₂_eq_ser v t,
    iteratedDeriv_ser norm_cAlt le_rfl zero_le_one ht]

theorem iteratedDeriv_Θ₃ {t : ℂ} (ht : 0 < t.im) (k : ℕ) :
    iteratedDeriv k (fun v => Θ₃ v t) 0 = ser cOne 0 k 0 t := by
  rw [show (fun v => Θ₃ v t) = fun v => ser cOne 0 0 v t from funext fun v => Θ₃_eq_ser v t,
    iteratedDeriv_ser norm_cOne le_rfl zero_le_one ht]

variable {L : PeriodPair} {a b : ℂ}

theorem deriv_Θ_eq {t : ℂ} (ht : 0 < t.im) : deriv (fun v => Θ v t) 0 = ser cΘ (1 / 2) 1 0 t := by
  rw [← iteratedDeriv_Θ ht, iteratedDeriv_one]

/-- `ηₐ/a = −Θ'''0/(12a² Θ'0)` for a direct pair. -/
theorem zeta_div (h : IsDirect L a b) : weierstrassZeta L a / a =
    -(iteratedDeriv 3 (fun v => Θ v (b / a)) 0 / deriv (fun v => Θ v (b / a)) 0) /
      (3 * (2 * a) ^ 2) := by
  have ha : a ≠ 0 := by rintro rfl; exact h.triple.ha.notMem (zero_mem _)
  obtain ⟨hD, hσ⟩ := p85_sigma_theta h
  have hd := fun k v => hasDerivAt_ser_left (s := 1 / 2) norm_cΘ (by norm_num) (by norm_num) k v
    h.im_pos
  have h1 := zeta_of_sigma (L := L) (a := a)
    (div_ne_zero (mul_ne_zero two_ne_zero ha) hD) ha
    (hd 0) (hd 1) (hd 2 0) (by rw [← Θ_eq_ser, Θ_zero]) fun u => by rw [← Θ_eq_ser]; exact hσ u
  simp only [zero_add, Nat.reduceAdd] at h1
  rw [← deriv_Θ_eq h.im_pos, ← iteratedDeriv_Θ h.im_pos] at h1
  field_simp at h1 ⊢
  linear_combination h1

/-- `eᵢ = (1/2a)²(⅓ Θ'''0/Θ'0 − Θᵢ''0/Θᵢ0)` for a direct pair `(a, b)` of half periods. -/
theorem e_theta (h : IsDirect L a b) :
    ℘[L] a = (1 / (2 * a)) ^ 2 *
        (1 / 3 * (iteratedDeriv 3 (fun v => Θ v (b / a)) 0 / deriv (fun v => Θ v (b / a)) 0) -
          iteratedDeriv 2 (fun v => Θ₁ v (b / a)) 0 / Θ₁ 0 (b / a)) ∧
      ℘[L] b = (1 / (2 * a)) ^ 2 *
        (1 / 3 * (iteratedDeriv 3 (fun v => Θ v (b / a)) 0 / deriv (fun v => Θ v (b / a)) 0) -
          iteratedDeriv 2 (fun v => Θ₂ v (b / a)) 0 / Θ₂ 0 (b / a)) ∧
      ℘[L] (hω₃ L) = (1 / (2 * a)) ^ 2 *
        (1 / 3 * (iteratedDeriv 3 (fun v => Θ v (b / a)) 0 / deriv (fun v => Θ v (b / a)) 0) -
          iteratedDeriv 2 (fun v => Θ₃ v (b / a)) 0 / Θ₃ 0 (b / a)) := by
  have T := h.triple
  have ha : a ≠ 0 := by rintro rfl; exact T.ha.notMem (zero_mem _)
  have hz := zeta_div h
  obtain ⟨⟨n1, n2, n3⟩, hs⟩ := sigma_i_theta h
  have ht := h.im_pos
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have e1 := e_of_sigmaAt T.ha ha (F := fun v => ser cOne (1 / 2) 0 v (b / a))
    (fun v => hasDerivAt_ser_left norm_cOne h0 h1 0 v ht)
    (hasDerivAt_ser_left norm_cOne h0 h1 1 0 ht) (by rwa [← Θ₁_eq_ser])
    fun u => by rw [← Θ₁_eq_ser, ← Θ₁_eq_ser]; exact (hs u).1
  have e2 := e_of_sigmaAt T.hb ha (F := fun v => ser cAlt 0 0 v (b / a))
    (fun v => hasDerivAt_ser_left norm_cAlt le_rfl zero_le_one 0 v ht)
    (hasDerivAt_ser_left norm_cAlt le_rfl zero_le_one 1 0 ht) (by rwa [← Θ₂_eq_ser])
    fun u => by rw [← Θ₂_eq_ser, ← Θ₂_eq_ser]; exact (hs u).2.1
  have e3 := e_of_sigmaAt T.hc ha (F := fun v => ser cOne 0 0 v (b / a))
    (fun v => hasDerivAt_ser_left norm_cOne le_rfl zero_le_one 0 v ht)
    (hasDerivAt_ser_left norm_cOne le_rfl zero_le_one 1 0 ht) (by rwa [← Θ₃_eq_ser])
    fun u => by rw [← Θ₃_eq_ser, ← Θ₃_eq_ser]; exact (hs u).2.2
  rw [hz, ← Θ₁_eq_ser] at e1
  rw [hz, ← Θ₂_eq_ser] at e2
  rw [hz, ← Θ₃_eq_ser] at e3
  rw [iteratedDeriv_Θ₁ ht, iteratedDeriv_Θ₂ ht, iteratedDeriv_Θ₃ ht, e1, e2, e3]
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [Nat.reduceAdd]; field_simp

/-- **Page 89**: `eᵢ = (1/2ω₁)²(⅓ Θ'''0/Θ'0 − Θᵢ''0/Θᵢ0)`, `i = 1, 2, 3`, and
`2η₁ω₁ = −Θ'''0/(6Θ'0)`, for `(ω₁, ω₂)` direct, `t = ω₂/ω₁`, the derivatives in `v`. -/
@[montpellier "62, 89"]
theorem p89_e_theta (L : PeriodPair) (h : 0 < (hω₂ L / hω₁ L).im) :
    (∀ w Θi, (w = hω₁ L ∧ Θi = Θ₁) ∨ (w = hω₂ L ∧ Θi = Θ₂) ∨ (w = hω₃ L ∧ Θi = Θ₃) →
      ℘[L] w = (1 / (2 * hω₁ L)) ^ 2 *
        (1 / 3 * (iteratedDeriv 3 (fun v => Θ v (hω₂ L / hω₁ L)) 0 /
            deriv (fun v => Θ v (hω₂ L / hω₁ L)) 0) -
          iteratedDeriv 2 (fun v => Θi v (hω₂ L / hω₁ L)) 0 / Θi 0 (hω₂ L / hω₁ L))) ∧
      2 * η L (hω₁ L) * hω₁ L = -(iteratedDeriv 3 (fun v => Θ v (hω₂ L / hω₁ L)) 0 /
        (6 * deriv (fun v => Θ v (hω₂ L / hω₁ L)) 0)) := by
  have hd : IsDirect L (hω₁ L) (hω₂ L) := ⟨Or.inl ⟨rfl, rfl⟩, h⟩
  have ha : hω₁ L ≠ 0 := fun h => (triple L).ha.notMem (h ▸ zero_mem _)
  obtain ⟨e1, e2, e3⟩ := e_theta hd
  refine ⟨?_, ?_⟩
  · rintro w Θi (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [e1, e2, e3]
  · have hz := zeta_div hd
    have hD := (p85_sigma_theta hd).1
    rw [η]
    field_simp at hz ⊢
    linear_combination hz

/-! ### `Θ'0 = πΘ₁0 Θ₂0 Θ₃0` -/

/-- The behaviour of the series at `v = 0` when `t = iT`, `T → ∞`: only the terms with the least
`(n − s)²` remain. -/
theorem tendsto_ser (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) {m : ℝ}
    (hm : ∀ n : ℤ, m ≤ ((n : ℝ) - s) ^ 2) :
    Tendsto (fun T : ℝ => exp (π * m * T) * ser c s k 0 (T * I)) atTop
      (𝓝 (∑' n : ℤ,
        if ((n : ℝ) - s) ^ 2 = m then c n * (2 * ((n : ℂ) - s) * I * π) ^ k else 0)) := by
  have hπ := Real.pi_pos
  have hr : ∀ (T : ℝ) (n : ℤ), exp (π * m * T) * serTerm c s k 0 (T * I) n =
      c n * (2 * ((n : ℂ) - s) * I * π) ^ k *
        ((Real.exp (-(π * (((n : ℝ) - s) ^ 2 - m)) * T) : ℝ) : ℂ) := by
    intro T n
    rw [serTerm, ofReal_exp, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    linear_combination ((n : ℂ) - s) ^ 2 * π * T * I_sq
  simp_rw [ser, ← tsum_mul_left, hr]
  have hsum := ((summable_serTerm hc hs hs1 k 0 (t := I) (by simp)).norm).mul_left
    (Real.exp (π * m))
  refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) ?_
  · split_ifs with h
    · simp only [h, sub_self, mul_zero, neg_zero, zero_mul, Real.exp_zero, ofReal_one, mul_one]
      exact tendsto_const_nhds
    · have h1 : 0 < π * (((n : ℝ) - s) ^ 2 - m) :=
        mul_pos hπ (sub_pos.2 (lt_of_le_of_ne (hm n) (Ne.symm h)))
      have h2 : Tendsto (fun T : ℝ => Real.exp (-(π * (((n : ℝ) - s) ^ 2 - m)) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 h1)).2
          tendsto_id)
      have h3 := ((continuous_ofReal.tendsto 0).comp h2).const_mul
        (c n * (2 * ((n : ℂ) - s) * I * π) ^ k)
      simpa using h3
  · filter_upwards [eventually_ge_atTop 1] with T hT n
    have h1 := hr 1 n
    rw [ofReal_one, mul_one, one_mul] at h1
    have h2 : ‖exp (π * m : ℂ)‖ = Real.exp (π * m) := by
      rw [← ofReal_mul, Complex.norm_exp, ofReal_re]
    rw [← h2, ← norm_mul, h1, norm_mul, norm_mul (c n * _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hπ.le (sub_nonneg.2 (hm n))
    nlinarith

theorem quarter_le (n : ℤ) : (1 / 4 : ℝ) ≤ ((n : ℝ) - (1 / 2 : ℝ)) ^ 2 := by
  have : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have : (0 : ℝ) ≤ n * (n - 1) := by exact_mod_cast this
  nlinarith

theorem tsum_half (f : ℤ → ℂ) :
    (∑' n : ℤ, if ((n : ℝ) - (1 / 2 : ℝ)) ^ 2 = 1 / 4 then f n else 0) = f 0 + f 1 := by
  rw [tsum_eq_sum (s := {0, 1}) fun n hn => ite_eq_right fun h => hn ?_]
  · rw [Finset.sum_pair (by norm_num)]
    norm_num
  · have h1 : (n : ℝ) * (n - 1) = 0 := by linear_combination h
    have h2 : n * (n - 1) = 0 := by exact_mod_cast h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simp [h3]
    · simp [sub_eq_zero.1 h3]

theorem tsum_int (f : ℤ → ℂ) :
    (∑' n : ℤ, if ((n : ℝ) - (0 : ℝ)) ^ 2 = 0 then f n else 0) = f 0 := by
  rw [tsum_eq_single 0 fun n hn => ite_eq_right fun h => hn (by simpa using h)]
  simp

/-- The limits of `Θ'0`, `Θ₁0`, `Θ₂0`, `Θ₃0` for `t = iT`, `T → ∞`. -/
theorem tendsto_theta_null :
    Tendsto (fun T : ℝ => exp (π * (1 / 4 : ℝ) * T) * ser cΘ (1 / 2) 1 0 (T * I)) atTop
        (𝓝 (2 * π)) ∧
      Tendsto (fun T : ℝ => exp (π * (1 / 4 : ℝ) * T) * Θ₁ 0 (T * I)) atTop (𝓝 2) ∧
      Tendsto (fun T : ℝ => Θ₂ 0 (T * I)) atTop (𝓝 1) ∧
      Tendsto (fun T : ℝ => Θ₃ 0 (T * I)) atTop (𝓝 1) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have k0 : ∀ n : ℤ, (0 : ℝ) ≤ ((n : ℝ) - (0 : ℝ)) ^ 2 := fun n => sq_nonneg _
  have a1 := tendsto_ser norm_cΘ h0 h1 1 quarter_le
  have a2 := tendsto_ser norm_cOne h0 h1 0 quarter_le
  have a3 := tendsto_ser norm_cAlt le_rfl zero_le_one 0 k0
  have a4 := tendsto_ser norm_cOne le_rfl zero_le_one 0 k0
  rw [tsum_half] at a1 a2
  rw [tsum_int] at a3 a4
  simp_rw [← Θ₁_eq_ser] at a2
  simp_rw [← Θ₂_eq_ser] at a3
  simp_rw [← Θ₃_eq_ser] at a4
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert a1 using 2
    simp only [cΘ, zpow_zero, zpow_one, pow_one]
    push_cast
    field_simp
    ring
  · convert a2 using 2
    norm_num [cOne]
  · simpa [cAlt] using a3
  · simpa [cOne] using a4

/-- **Page 89**: `Θ'0 = πΘ₁0 Θ₂0 Θ₃0` for `Im t > 0`. The logarithmic derivatives in `t` of the two
sides agree, by the heat equation (9) and `e₁ + e₂ + e₃ = 0`; the constant is found at `t → i∞`. -/
@[montpellier "62, 89"]
theorem p89_theta_null {t : ℂ} (ht : 0 < t.im) :
    deriv (fun v => Θ v t) 0 = π * Θ₁ 0 t * Θ₂ 0 t * Θ₃ 0 t := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let U : Set ℂ := {t | 0 < t.im}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  let q : ℂ → ℂ := fun t => ser cΘ (1 / 2) 1 0 t /
    (ser cOne (1 / 2) 0 0 t * ser cAlt 0 0 0 t * ser cOne 0 0 0 t)
  have key : ∀ t ∈ U, (ser cOne (1 / 2) 0 0 t ≠ 0 ∧ ser cAlt 0 0 0 t ≠ 0 ∧ ser cOne 0 0 0 t ≠ 0) ∧
      HasDerivAt q 0 t := by
    intro t ht
    let L : PeriodPair := directPair 1 t (by rwa [div_one])
    have w1 : hω₁ L = 1 / 2 := by rw [hω₁, show L.ω₁ = 1 from rfl]
    have w3 : hω₂ L = t / 2 := by rw [hω₂, show L.ω₂ = t from rfl]
    have w2 : hω₂ L / hω₁ L = t := by rw [w1, w3]; field_simp
    have hd : IsDirect L (hω₁ L) (hω₂ L) := ⟨Or.inl ⟨rfl, rfl⟩, by rwa [w2]⟩
    have hD := (p85_sigma_theta hd).1
    obtain ⟨n1, n2, n3⟩ := (sigma_i_theta hd).1
    obtain ⟨e1, e2, e3⟩ := e_theta hd
    have hsum := (triple L).e_sum.1
    rw [e1, e2, e3, w2, w1, iteratedDeriv_Θ₁ ht, iteratedDeriv_Θ₂ ht, iteratedDeriv_Θ₃ ht,
      iteratedDeriv_Θ ht, deriv_Θ_eq ht, Θ₁_eq_ser, Θ₂_eq_ser, Θ₃_eq_ser] at hsum
    rw [w2, deriv_Θ_eq ht] at hD
    rw [w2, Θ₁_eq_ser] at n1
    rw [w2, Θ₂_eq_ser] at n2
    rw [w2, Θ₃_eq_ser] at n3
    refine ⟨⟨n1, n2, n3⟩, ?_⟩
    have d0 := hasDerivAt_ser_right norm_cΘ h0 h1 1 0 ht
    have d1 := hasDerivAt_ser_right norm_cOne h0 h1 0 0 ht
    have d2 := hasDerivAt_ser_right norm_cAlt le_rfl zero_le_one 0 0 ht
    have d3 := hasDerivAt_ser_right norm_cOne le_rfl zero_le_one 0 0 ht
    have d : HasDerivAt q _ t := d0.div ((d1.mul d2).mul d3) (mul_ne_zero (mul_ne_zero n1 n2) n3)
    refine d.congr_deriv ?_
    simp only [Pi.mul_apply, Nat.reduceAdd] at hsum ⊢
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp at hsum ⊢
    linear_combination hsum / 3
  have hconst : ∀ x ∈ U, ∀ y ∈ U, q x = q y := fun x hx y hy =>
    hU.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (key z hz).2.differentiableAt.differentiableWithinAt)
      (fun z hz => (key z hz).2.deriv) hx hy
  obtain ⟨a1, a2, a3, a4⟩ := tendsto_theta_null
  have hlim := a1.div ((a2.mul a3).mul a4) (by norm_num)
  have hq : (fun T : ℝ => q t) =ᶠ[atTop] fun T : ℝ =>
      exp (π * (1 / 4 : ℝ) * T) * ser cΘ (1 / 2) 1 0 (T * I) /
        (exp (π * (1 / 4 : ℝ) * T) * Θ₁ 0 (T * I) * Θ₂ 0 (T * I) * Θ₃ 0 (T * I)) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (T * I : ℂ) ∈ U := by simpa [U] using hT
    rw [hconst t ht _ hT', Θ₁_eq_ser, Θ₂_eq_ser, Θ₃_eq_ser]
    have := Complex.exp_ne_zero (π * (1 / 4 : ℝ) * T)
    rw [mul_assoc (exp _), mul_assoc (exp _), mul_div_mul_left _ _ this]
  have h2 : q t = π := by
    refine (tendsto_nhds_unique (tendsto_const_nhds.congr' hq) hlim).trans ?_
    norm_num
  obtain ⟨⟨n1, n2, n3⟩, -⟩ := key t ht
  rw [deriv_Θ_eq ht, Θ₁_eq_ser, Θ₂_eq_ser, Θ₃_eq_ser]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero n1 n2) n3)] at h2
  rw [h2]
  ring

/-! ### (15): the `eᵢ` through the fourth powers -/

/-- `e₁ − e₂`, `e₁ − e₃`, `e₃ − e₂` for a direct pair, from the values of `σᵢ/σ` at the
half-periods. -/
theorem e_sub (h : IsDirect L a b) :
    ℘[L] a - ℘[L] b = (π / (2 * a)) ^ 2 * Θ₃ 0 (b / a) ^ 4 ∧
      ℘[L] a - ℘[L] (hω₃ L) = (π / (2 * a)) ^ 2 * Θ₂ 0 (b / a) ^ 4 ∧
      ℘[L] (hω₃ L) - ℘[L] b = (π / (2 * a)) ^ 2 * Θ₁ 0 (b / a) ^ 4 := by
  have T := h.triple
  have ha : a ≠ 0 := by rintro rfl; exact T.ha.notMem (zero_mem _)
  have hnull := p89_theta_null h.im_pos
  obtain ⟨hD, hσ⟩ := p85_sigma_theta h
  obtain ⟨⟨n1, n2, n3⟩, hs⟩ := sigma_i_theta h
  have va : a / (2 * a) = 0 + 1 / 2 := by field_simp; ring
  have vb : b / (2 * a) = 0 + b / a / 2 := by field_simp; ring
  have E1 := Complex.exp_ne_zero (weierstrassZeta L a * a ^ 2 / (2 * a))
  have E2 := Complex.exp_ne_zero (weierstrassZeta L a * b ^ 2 / (2 * a))
  have E3 := Complex.exp_ne_zero (-(I * π * (b / a / 4 + 0)))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have za : sigmaAt L a a = 0 := T.ha.sigmaAt_eq_zero_iff.2 T.ha.add_self_mem
  have zb : sigmaAt L b b = 0 := T.hb.sigmaAt_eq_zero_iff.2 T.hb.add_self_mem
  have h1 := sigmaAt_sq_sub T.ha T.hb a
  have h2 := sigmaAt_sq_sub T.ha T.hc a
  have h3 := sigmaAt_sq_sub T.hb T.hc b
  rw [za, (hs a).2.1, hσ a, va, Θ₂_add_half, Θ_add_half, hnull] at h1
  rw [za, (hs a).2.2, hσ a, va, Θ₃_add_half, Θ_add_half, hnull] at h2
  rw [zb, (hs b).2.2, hσ b, vb, Θ₃_add_half_t, Θ_add_half_t, hnull] at h3
  generalize exp (weierstrassZeta L a * a ^ 2 / (2 * a)) = X at h1 h2 E1
  generalize exp (weierstrassZeta L a * b ^ 2 / (2 * a)) = Y at h3 E2
  generalize exp (-(I * π * (b / a / 4 + 0))) = Z at h3 E3
  refine ⟨?_, ?_, ?_⟩
  · field_simp at h1 ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 E1)
    linear_combination h1
  · field_simp at h2 ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 E1)
    linear_combination h2
  · field_simp at h3 ⊢
    rw [I_sq] at h3
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero E2 E3))
    linear_combination h3

/-- **Page 89, (15)**: `e₁ = ⅓(π/2ω₁)²(Θ₂0⁴ + Θ₃0⁴)`, `e₂ = −⅓(π/2ω₁)²(Θ₁0⁴ + Θ₃0⁴)`,
`e₃ = ⅓(π/2ω₁)²(Θ₁0⁴ − Θ₂0⁴)`, for `(ω₁, ω₂)` direct and `t = ω₂/ω₁`. The page has « ½ » before
`e₃`, and the index of its last `Θ` is illegible (`p89_e₃_half_fails`). -/
@[montpellier "62, 89"]
theorem p89_e_fourth_powers (L : PeriodPair) (h : 0 < (hω₂ L / hω₁ L).im) :
    ℘[L] (hω₁ L) = 1 / 3 * (π / (2 * hω₁ L)) ^ 2 *
        (Θ₂ 0 (hω₂ L / hω₁ L) ^ 4 + Θ₃ 0 (hω₂ L / hω₁ L) ^ 4) ∧
      ℘[L] (hω₂ L) = 1 / 3 * (π / (2 * hω₁ L)) ^ 2 *
        (-Θ₁ 0 (hω₂ L / hω₁ L) ^ 4 - Θ₃ 0 (hω₂ L / hω₁ L) ^ 4) ∧
      ℘[L] (hω₃ L) = 1 / 3 * (π / (2 * hω₁ L)) ^ 2 *
        (Θ₁ 0 (hω₂ L / hω₁ L) ^ 4 - Θ₂ 0 (hω₂ L / hω₁ L) ^ 4) := by
  obtain ⟨h1, h2, h3⟩ := e_sub ⟨Or.inl ⟨rfl, rfl⟩, h⟩
  have h4 := (triple L).e_sum.1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h4 + h1 + h2) / 3
  · linear_combination (h4 - h1 - h3) / 3
  · linear_combination (h4 - h2 + h3) / 3

/-- `Θ₃0⁴ = Θ₁0⁴ + Θ₂0⁴`. The page does not write it; it follows from (15) by
`(e₁ − e₃) + (e₃ − e₂) = e₁ − e₂`. -/
theorem p89_jacobi_identity {t : ℂ} (ht : 0 < t.im) : Θ₃ 0 t ^ 4 = Θ₁ 0 t ^ 4 + Θ₂ 0 t ^ 4 := by
  let L : PeriodPair := directPair 1 t (by rwa [div_one])
  have w1 : hω₁ L = 1 / 2 := by rw [hω₁, show L.ω₁ = 1 from rfl]
  have w3 : hω₂ L = t / 2 := by rw [hω₂, show L.ω₂ = t from rfl]
  have w2 : hω₂ L / hω₁ L = t := by rw [w1, w3]; field_simp
  obtain ⟨h1, h2, h3⟩ := e_sub (L := L) (a := hω₁ L) (b := hω₂ L)
    ⟨Or.inl ⟨rfl, rfl⟩, by rwa [w2]⟩
  rw [w2, w1] at h1 h2 h3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h4 : (π : ℂ) ^ 2 * (Θ₃ 0 t ^ 4 - (Θ₁ 0 t ^ 4 + Θ₂ 0 t ^ 4)) = 0 := by
    linear_combination h2 + h3 - h1
  linear_combination (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 hπ)

/-- **Page 89, (15)**: with « ½ » before `e₃`, as the page reads, and `Θ₂` for the illegible `Θ`,
the third line fails for some direct lattice; with `⅓` it holds (`p89_e_fourth_powers`). -/
@[montpellier "62, 89"]
theorem p89_e₃_half_fails : ∃ L : PeriodPair, 0 < (hω₂ L / hω₁ L).im ∧
    ℘[L] (hω₃ L) ≠ 1 / 2 * (π / (2 * hω₁ L)) ^ 2 *
      (Θ₁ 0 (hω₂ L / hω₁ L) ^ 4 - Θ₂ 0 (hω₂ L / hω₁ L) ^ 4) := by
  by_contra! hall
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ T : ℝ, 0 < T → Θ₁ 0 (T * I) ^ 4 = Θ₂ 0 (T * I) ^ 4 := by
    intro T hT
    have ht : 0 < (T * I : ℂ).im := by simpa using hT
    let L : PeriodPair := directPair 1 (T * I) (by rwa [div_one])
    have w1 : hω₁ L = 1 / 2 := by rw [hω₁, show L.ω₁ = 1 from rfl]
    have w3 : hω₂ L = T * I / 2 := by rw [hω₂, show L.ω₂ = T * I from rfl]
    have w2 : hω₂ L / hω₁ L = T * I := by rw [w1, w3]; field_simp
    have hd : 0 < (hω₂ L / hω₁ L).im := by rwa [w2]
    have h1 := hall L hd
    rw [(p89_e_fourth_powers L hd).2.2, w2, w1] at h1
    have h4 : (π : ℂ) ^ 2 * (Θ₁ 0 (T * I) ^ 4 - Θ₂ 0 (T * I) ^ 4) = 0 := by
      linear_combination -6 * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 hπ))
  obtain ⟨-, a2, a3, -⟩ := tendsto_theta_null
  have hE : Tendsto (fun T : ℝ => exp (-(π * (1 / 4 : ℝ) * T : ℂ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => Real.exp (-(π * (1 / 4)) * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (neg_lt_zero.2 (by positivity))).2 tendsto_id)
    refine ((continuous_ofReal.tendsto 0).comp h2).congr fun T => ?_
    simp only [Function.comp_apply, ofReal_exp]
    push_cast
    ring_nf
  have h1 : Tendsto (fun T : ℝ => Θ₁ 0 (T * I)) atTop (𝓝 (0 * 2)) := by
    refine (hE.mul a2).congr fun T => ?_
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have h2 : Tendsto (fun T : ℝ => Θ₂ 0 (T * I) ^ 4) atTop (𝓝 ((0 * 2) ^ 4)) := by
    refine (h1.pow 4).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using key T hT
  have h3 := tendsto_nhds_unique h2 (a3.pow 4)
  norm_num at h3

/-- **Page 89, (15)**, third line, whose last index is not legible: with « ½ » before `e₃`, as the
page reads, the line fails for some direct lattice whichever of `Θ₁`, `Θ₂`, `Θ₃` is read in the
second term (`Θ₂`: `p89_e₃_half_fails`; with `⅓` and `Θ₂` it holds, `p89_e_fourth_powers`). -/
@[montpellier "62, 89"]
theorem p89_e₃_half_fails_all : ∀ Θ ∈ [Θ₁, Θ₂, Θ₃], ∃ L : PeriodPair, 0 < (hω₂ L / hω₁ L).im ∧
    ℘[L] (hω₃ L) ≠ 1 / 2 * (π / (2 * hω₁ L)) ^ 2 *
      (Θ₁ 0 (hω₂ L / hω₁ L) ^ 4 - Θ 0 (hω₂ L / hω₁ L) ^ 4) := by
  intro Θ hΘ
  by_contra! hall
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ T : ℝ, 0 < T →
      2 * (Θ₁ 0 (T * I) ^ 4 - Θ₂ 0 (T * I) ^ 4) = 3 * (Θ₁ 0 (T * I) ^ 4 - Θ 0 (T * I) ^ 4) := by
    intro T hT
    have ht : 0 < (T * I : ℂ).im := by simpa using hT
    let L : PeriodPair := directPair 1 (T * I) (by rwa [div_one])
    have w1 : hω₁ L = 1 / 2 := by rw [hω₁, show L.ω₁ = 1 from rfl]
    have w3 : hω₂ L = T * I / 2 := by rw [hω₂, show L.ω₂ = T * I from rfl]
    have w2 : hω₂ L / hω₁ L = T * I := by rw [w1, w3]; field_simp
    have hd : 0 < (hω₂ L / hω₁ L).im := by rwa [w2]
    have h1 := hall L hd
    rw [(p89_e_fourth_powers L hd).2.2, w2, w1] at h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (π : ℂ) ^ 2 * _ = 0)).resolve_left
      (pow_ne_zero 2 hπ))
    linear_combination 6 * h1
  obtain ⟨-, a2, a3, a4⟩ := tendsto_theta_null
  have hE : Tendsto (fun T : ℝ => exp (-(π * (1 / 4 : ℝ) * T : ℂ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => Real.exp (-(π * (1 / 4)) * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (neg_lt_zero.2 (by positivity))).2 tendsto_id)
    refine ((continuous_ofReal.tendsto 0).comp h2).congr fun T => ?_
    simp only [Function.comp_apply, ofReal_exp]
    push_cast
    ring_nf
  have h1 : Tendsto (fun T : ℝ => Θ₁ 0 (T * I)) atTop (𝓝 0) := by
    have h := (hE.mul a2).congr fun T => by
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    rwa [zero_mul] at h
  -- at `T → ∞`: `2(0 − 1) = 3(0 − c)`, `c` the limit of `Θ`, `0` or `1`
  have hlim : ∀ c : ℂ, Tendsto (fun T : ℝ => Θ 0 (T * I)) atTop (𝓝 c) →
      2 * ((0 : ℂ) ^ 4 - 1 ^ 4) = 3 * (0 ^ 4 - c ^ 4) := fun c hc =>
    tendsto_nhds_unique (((h1.pow 4).sub (a3.pow 4)).const_mul 2)
      ((((h1.pow 4).sub (hc.pow 4)).const_mul 3).congr' (by
        filter_upwards [eventually_gt_atTop 0] with T hT using (key T hT).symm))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΘ
  rcases hΘ with rfl | rfl | rfl
  · have := hlim 0 h1; norm_num at this
  · have := hlim 1 a3; norm_num at this
  · have := hlim 1 a4; norm_num at this

end Lattice

end Grothendieck.Folder62ThetaNull
