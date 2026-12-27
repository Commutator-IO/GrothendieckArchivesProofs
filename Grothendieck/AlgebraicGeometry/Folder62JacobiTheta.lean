/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiModulus
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 85, 88 and 96: `σ`, `σᵢ`, `sn`, `cn`, `dn` through the functions `Θ`

* p. 85: `σ` through `Θ`, (3) (`p85_sigma_theta`); the zeros of `Θ` are exactly the `m₁ + m₂t`
  (`p85_theta_eq_zero_iff`);
* pp. 88–89: `σᵢ` through `Θᵢ`, (13), with the series (14) (`p88_sigma_i_theta`);
* p. 96: `sn`, `cn`, `dn` through `Θ`, `Θᵢ`, with the determinations of `√k` and `√k'` that make
  the formulas true (`p96_theta`).

`Θ` and `Θ₂` are those of `Folder62Classical`; `Θ₁`, `Θ₃` are defined here by the series (14).

## References

* A. Grothendieck, folder 62, pp. 85, 88–89, 96; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Jacobi

open Complex PeriodPair Filter Folder62Zeta Folder62Classical
open scoped Real Topology

/-! ### The functions `Θᵢ` (pages 88 and 89) -/

/-- The page's `Θ₁(v|t) = Σ e^{(n − ½)² iπt + (2n − 1) iπv}` (p. 88, (14)). -/
noncomputable def Θ₁ (v t : ℂ) : ℂ :=
  ∑' n : ℤ, exp ((n - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v)

/-- The page's `Θ₃(v|t) = Σ e^{n² iπt + 2niπv}` (p. 89, (14)). -/
noncomputable def Θ₃ (v t : ℂ) : ℂ :=
  ∑' n : ℤ, exp (n ^ 2 * I * π * t + 2 * n * I * π * v)

/-- `Θ(v + ½|t) = Θ₁(v|t)`. -/
theorem Θ_add_half (v t : ℂ) : Θ (v + 1 / 2) t = Θ₁ v t := by
  rw [Θ, Θ₁, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exp (((2 * n - 1) * I * π) * (1 / 2)) = (-1 : ℂ) ^ n * -I := by
    rw [show ((2 * n - 1) * I * π) * (1 / 2) = n * (π * I) + -(π / 2 * I) by ring, exp_add,
      exp_intCast_mul, exp_pi_mul_I, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [θterm, show ((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * (v + 1 / 2) =
    ((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v +
      ((2 * n - 1) * I * π) * (1 / 2) by ring, exp_add, e, one_div, inv_I]
  linear_combination exp (((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v) *
    (-I * I * h1 - I_sq)

/-- `Θ₂(v + ½|t) = Θ₃(v|t)`. -/
theorem Θ₂_add_half (v t : ℂ) : Θ₂ (v + 1 / 2) t = Θ₃ v t := by
  rw [Θ₂, Θ₃]
  refine tsum_congr fun n => ?_
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [show (n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * (v + 1 / 2) =
    (n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * v + n * (π * I) by ring, exp_add _ (n * (π * I)),
    exp_intCast_mul, exp_pi_mul_I]
  linear_combination exp ((n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * v) * h1

/-- `Θ₃(v + ½|t) = Θ₂(v|t)`. -/
theorem Θ₃_add_half (v t : ℂ) : Θ₃ (v + 1 / 2) t = Θ₂ v t := by
  rw [Θ₂, Θ₃]
  refine tsum_congr fun n => ?_
  rw [show (n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * (v + 1 / 2) =
    (n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * v + n * (π * I) by ring, exp_add _ (n * (π * I)),
    exp_intCast_mul, exp_pi_mul_I, mul_comm]

/-- `Θ(v + t/2|t) = i e^{−iπ(t/4 + v)} Θ₂(v|t)`. -/
theorem Θ_add_half_t (v t : ℂ) :
    Θ (v + t / 2) t = I * exp (-(I * π * (t / 4 + v))) * Θ₂ v t := by
  rw [Θ, Θ₂, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exp (((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * (v + t / 2)) =
      exp (-(I * π * (t / 4 + v))) * exp ((n : ℂ) ^ 2 * I * π * t + 2 * n * I * π * v) := by
    rw [← exp_add]; ring_nf
  rw [θterm, e, one_div, inv_I]
  ring

/-- `Θ(v + ½ + t/2|t) = e^{−iπ(t/4 + v)} Θ₃(v|t)`. -/
theorem Θ_add_half_add_half_t (v t : ℂ) :
    Θ (v + 1 / 2 + t / 2) t = exp (-(I * π * (t / 4 + v))) * Θ₃ v t := by
  have e : exp (-(I * π * (t / 4 + (v + 1 / 2)))) = exp (-(I * π * (t / 4 + v))) * -I := by
    rw [show -(I * π * (t / 4 + (v + 1 / 2))) = -(I * π * (t / 4 + v)) + -(π / 2 * I) by ring,
      exp_add, exp_neg (π / 2 * I), exp_pi_div_two_mul_I, inv_I]
  rw [Θ_add_half_t, Θ₂_add_half, e]
  linear_combination -(exp (-(I * π * (t / 4 + v))) * Θ₃ v t) * I_sq

/-- `Θ(·|t)` is not the zero function: the constant Fourier coefficient of `jacobiTheta₂` on the
real axis is `1`. -/
theorem exists_Θ_ne_zero {t : ℂ} (ht : 0 < t.im) : ∃ v, Θ v t ≠ 0 := by
  by_contra! hall
  have hJ : ∀ z, jacobiTheta₂ z t = 0 := by
    intro z
    have h1 := Θ_eq_jacobiTheta₂ (z - 1 / 2 + t / 2) t
    rw [hall, show z - 1 / 2 + t / 2 + 1 / 2 - t / 2 = z by ring] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
  have hn : ∀ (n : ℤ) (x : ℝ), ‖jacobiTheta₂_term n x t‖ = ‖jacobiTheta₂_term n 0 t‖ := by
    intro n x
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
    simp
  have hsum := (summable_jacobiTheta₂_term_iff 0 t).2 ht
  have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 1)
    (μ := MeasureTheory.volume) (F := fun (n : ℤ) (x : ℝ) => jacobiTheta₂_term n x t)
    (f := fun _ => 0) (fun n _ => ‖jacobiTheta₂_term n 0 t‖)
    (fun n => by
      refine Continuous.aestronglyMeasurable ?_
      unfold jacobiTheta₂_term
      fun_prop)
    (fun n => .of_forall fun x _ => (hn n x).le)
    (.of_forall fun x _ => hsum.norm)
    (by simp)
    (.of_forall fun x _ => by
      have := ((summable_jacobiTheta₂_term_iff x t).2 ht).hasSum
      rwa [show ∑' n : ℤ, jacobiTheta₂_term n x t = 0 from hJ x] at this)
  simp only [intervalIntegral.integral_zero] at h1
  have h2 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n x t = if n = 0 then 1 else 0 := by
    intro n
    split_ifs with h
    · subst h; simp [jacobiTheta₂_term]
    · have hc : 2 * π * I * (n : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero, h]
      have e : ∀ x : ℝ, jacobiTheta₂_term n x t =
          exp (2 * π * I * n * x) * exp (π * I * n ^ 2 * t) := fun x => by
        rw [jacobiTheta₂_term, exp_add]
      simp_rw [e]
      rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
      have h3 : exp (2 * π * I * n * (1 : ℝ)) = 1 := by
        rw [show 2 * π * I * n * ((1 : ℝ) : ℂ) = n * (2 * π * I) by push_cast; ring]
        exact exp_int_mul_two_pi_mul_I n
      rw [h3]
      simp
  simp_rw [h2] at h1
  exact zero_ne_one (h1.unique (hasSum_ite_eq (0 : ℤ) (1 : ℂ)))

/-! ### `σ` and `σᵢ` through `Θ` (pages 85 and 88) -/

section

variable {L : PeriodPair}

/-- An entire function that vanishes at `0` and has the quasi-periods of `σ` is a multiple of
`σ`: the quotient extends to an entire elliptic function. -/
theorem eq_const_mul_sigma {f : ℂ → ℂ} (hf : Differentiable ℂ f) (f0 : f 0 = 0)
    (hper : ∀ w, w = hω₁ L ∨ w = hω₂ L →
      ∀ u, f (u + 2 * w) = -exp (2 * weierstrassZeta L w * (u + w)) * f u) (u : ℂ) :
    f u = deriv f 0 * weierstrassSigma L u := by
  classical
  have T := triple L
  have hsd := differentiable_weierstrassSigma L
  set q : ℂ → ℂ := fun u => if u ∈ L.lattice then deriv f 0 else f u / weierstrassSigma L u with hq
  have hstep : ∀ w, w = hω₁ L ∨ w = hω₂ L → ∀ u, q (u + 2 * w) = q u := by
    intro w hw u
    have hh : IsHalf L w := by rcases hw with rfl | rfl; exacts [T.ha, T.hb]
    have hm : u + 2 * w ∈ L.lattice ↔ u ∈ L.lattice := by
      rw [add_comm]; exact add_mem_cancel_left hh.two_mem
    simp only [hq, hm]
    split_ifs
    · rfl
    · rw [hper w hw, hh.sigma_add,
        mul_div_mul_left _ _ (neg_ne_zero.2 (Complex.exp_ne_zero _))]
  have hp1 : ∀ u, q (u + L.ω₁) = q u := fun u => by
    have := hstep _ (Or.inl rfl) u
    rwa [hω₁, mul_div_cancel₀ _ two_ne_zero] at this
  have hp2 : ∀ u, q (u + L.ω₂) = q u := fun u => by
    have := hstep _ (Or.inr rfl) u
    rwa [hω₂, mul_div_cancel₀ _ two_ne_zero] at this
  -- analytic at `0`
  have hq0 : DifferentiableAt ℂ q 0 := by
    have d1 : Differentiable ℂ (dslope f 0) := fun z =>
      ((differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn).differentiableAt
        Filter.univ_mem
    have d2 : Differentiable ℂ (dslope (weierstrassSigma L) 0) := fun z =>
      ((differentiableOn_dslope Filter.univ_mem).2 hsd.differentiableOn).differentiableAt
        Filter.univ_mem
    have hs1 : dslope (weierstrassSigma L) 0 0 = 1 := by
      rw [dslope_same]; exact hasDerivAt_sigma_zero.deriv
    refine ((d1 0).div (d2 0) (by rw [hs1]; exact one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    rcases eq_or_ne z 0 with rfl | h0
    · simp only [hq, zero_mem, ite_true, Pi.div_apply, hs1, dslope_same, div_one]
    · have hzL : z ∉ L.lattice := fun h => hz ⟨h, h0⟩
      have hs0 : weierstrassSigma L 0 = 0 := (weierstrassSigma_eq_zero_iff L).2 (zero_mem _)
      simp only [hq, hzL, ite_false, Pi.div_apply]
      rw [dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field, f0, hs0,
        sub_zero, sub_zero, sub_zero, div_div_div_cancel_right₀ h0]
  have hqL : ∀ l ∈ L.lattice, ∀ u, q (u + l) = q u := by
    intro l hl u
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
    have h1 : Function.Periodic q L.ω₁ := hp1
    have h2 : Function.Periodic q L.ω₂ := hp2
    rw [← add_assoc, h2.int_mul n, h1.int_mul m]
  have hqd : Differentiable ℂ q := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have h1 : DifferentiableAt ℂ (fun w => q (w + -z)) z :=
        DifferentiableAt.comp (g := q) (f := fun w => w + -z) z
          (by rw [add_neg_cancel]; exact hq0) (by fun_prop)
      refine h1.congr_of_eventuallyEq (.of_forall fun w => ?_)
      exact (hqL (-z) (neg_mem hz) w).symm
    · have h1 : DifferentiableAt ℂ (fun u => f u / weierstrassSigma L u) z :=
        (hf z).div (hsd z) (weierstrassSigma_ne_zero L hz)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      simp only [hq]
      exact ite_eq_right hw
  have hq0' : q 0 = deriv f 0 := by simp [hq]
  have hoff : ∀ z ∉ L.lattice, f z = deriv f 0 * weierstrassSigma L z := by
    intro z hz
    have hconst := p60_theorem_I L q hqd hp1 hp2 z 0
    rw [hq0'] at hconst
    simp only [hq, hz, ite_false] at hconst
    rwa [div_eq_iff (weierstrassSigma_ne_zero L hz)] at hconst
  exact congrFun (Continuous.ext_on (dense_compl_lattice L) (f := f)
    (g := fun z => deriv f 0 * weierstrassSigma L z) hf.continuous
    (continuous_const.mul hsd.continuous) hoff) u

/-- Legendre's relation when `(ω₂, ω₁)` is direct. -/
theorem legendre_swap (L : PeriodPair) (h : 0 < (hω₁ L / hω₂ L).im) :
    weierstrassZeta L (hω₂ L) * hω₁ L - weierstrassZeta L (hω₁ L) * hω₂ L = π * I / 2 := by
  let L' : PeriodPair := swapPair L 1 1 (Or.inl rfl) one_ne_zero
  have hs : IsScaled 1 L L' := isScaled_swap (Or.inl rfl) one_ne_zero rfl rfl
  have e1 : L'.ω₁ = L.ω₂ := one_mul _
  have e2 : L'.ω₂ = L.ω₁ := one_mul _
  have h1 := p62_legendre L' (by
    rw [e1, e2]; rwa [hω₁, hω₂, div_div_div_cancel_right₀ two_ne_zero] at h)
  have h2 := zeta_scale one_ne_zero hs (hω₁ L)
  have h3 := zeta_scale one_ne_zero hs (hω₂ L)
  rw [e1, e2] at h1
  simp only [one_mul, inv_one, hω₁, hω₂] at h2 h3
  rw [h2, h3] at h1
  rw [hω₁, hω₂]
  linear_combination h1

/-- A pair of half-periods `(a, b)`: the page's `(ω₁, ω₂)`, or the same exchanged, with
`Im(b/a) > 0`. -/
structure IsDirect (L : PeriodPair) (a b : ℂ) : Prop where
  /-- `(a, b)` is `(ω₁, ω₂)` or `(ω₂, ω₁)`. -/
  basis : (a = hω₁ L ∧ b = hω₂ L) ∨ (a = hω₂ L ∧ b = hω₁ L)
  /-- `(a, b)` is direct. -/
  im_pos : 0 < (b / a).im

theorem IsDirect.triple {a b : ℂ} (h : IsDirect L a b) : IsTriple L a b (hω₃ L) := by
  rcases h.basis with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Folder62Jacobi.triple L
  · exact (Folder62Jacobi.triple L).rot.swap

theorem IsDirect.legendre {a b : ℂ} (h : IsDirect L a b) :
    weierstrassZeta L a * b - weierstrassZeta L b * a = π * I / 2 := by
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h2⟩ := h
  · have := p62_legendre L (by rwa [hω₁, hω₂, div_div_div_cancel_right₀ two_ne_zero] at h2)
    rw [hω₁, hω₂]
    linear_combination this
  · exact legendre_swap L h2

/-- **Page 85, (3)**: `σ(u|ω₁, ω₂) = 2ω₁/Θ'_v(0|ω₂/ω₁) · e^{η₁u²/2ω₁} Θ(u/2ω₁|ω₂/ω₁)` for
`(ω₁, ω₂)` direct (`Im t > 0`); in particular `Θ'_v(0) ≠ 0`. The statement holds for the pair
`(a, b) = (ω₁, ω₂)` and for the pair `(ω₂, ω₁)`, whichever is direct. -/
@[montpellier "62, 85"]
theorem p85_sigma_theta {a b : ℂ} (h : IsDirect L a b) :
    deriv (fun v => Θ v (b / a)) 0 ≠ 0 ∧ ∀ u, weierstrassSigma L u =
      2 * a / deriv (fun v => Θ v (b / a)) 0 *
        exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * Θ (u / (2 * a)) (b / a) := by
  have T := h.triple
  have ha : a ≠ 0 := by rintro rfl; exact T.ha.notMem (zero_mem _)
  set t := b / a with ht
  have hb : b = t * a := by rw [ht]; field_simp
  set f : ℂ → ℂ := fun u => exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * Θ (u / (2 * a)) t with hf
  have hfd : Differentiable ℂ f := fun u => by
    have h1 : DifferentiableAt ℂ (fun u => Θ (u / (2 * a)) t) u :=
      DifferentiableAt.comp (g := fun v => Θ v t) (f := fun u : ℂ => u / (2 * a)) u
        (differentiableAt_Θ _ h.im_pos) (by fun_prop)
    exact DifferentiableAt.mul (by fun_prop) h1
  have f0 : f 0 = 0 := by simp only [hf, zero_div, Θ_zero, mul_zero]
  have pa : ∀ u, f (u + 2 * a) = -exp (2 * weierstrassZeta L a * (u + a)) * f u := by
    intro u
    simp only [hf]
    rw [show (u + 2 * a) / (2 * a) = u / (2 * a) + 1 by field_simp, p85_theta_add_one,
      show weierstrassZeta L a * (u + 2 * a) ^ 2 / (2 * a) =
        2 * weierstrassZeta L a * (u + a) + weierstrassZeta L a * u ^ 2 / (2 * a) by
          field_simp; ring, exp_add]
    ring
  have pb : ∀ u, f (u + 2 * b) = -exp (2 * weierstrassZeta L b * (u + b)) * f u := by
    intro u
    simp only [hf]
    have e : exp (weierstrassZeta L a * (u + 2 * b) ^ 2 / (2 * a)) *
        exp (-2 * I * π * (u / (2 * a)) - I * π * t - I * π) =
        -exp (2 * weierstrassZeta L b * (u + b)) *
          exp (weierstrassZeta L a * u ^ 2 / (2 * a)) := by
      have e1 : exp (-(I * π)) = -1 := by rw [exp_neg, mul_comm, exp_pi_mul_I]; norm_num
      rw [show -exp (2 * weierstrassZeta L b * (u + b)) *
          exp (weierstrassZeta L a * u ^ 2 / (2 * a)) =
        -1 * (exp (2 * weierstrassZeta L b * (u + b)) *
          exp (weierstrassZeta L a * u ^ 2 / (2 * a))) by ring, ← e1, ← exp_add, ← exp_add,
        ← exp_add]
      congr 1
      have h2 : weierstrassZeta L b = weierstrassZeta L a * b / a - π * I / (2 * a) := by
        field_simp
        linear_combination -2 * h.legendre
      rw [h2, ht]
      field_simp
      ring
    rw [show (u + 2 * b) / (2 * a) = u / (2 * a) + t by rw [ht]; field_simp, p85_theta_add_t]
    linear_combination Θ (u / (2 * a)) t * e
  have key := eq_const_mul_sigma hfd f0 (by
    rintro w hw
    rcases h.basis with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl
    exacts [pa, pb, pb, pa])
  have hd : deriv f 0 = deriv (fun v => Θ v t) 0 / (2 * a) := by
    have h1 : HasDerivAt (fun u : ℂ => u / (2 * a)) (1 / (2 * a)) 0 :=
      (hasDerivAt_id 0).div_const _
    have h2 := (differentiableAt_Θ (0 / (2 * a)) h.im_pos).hasDerivAt.comp 0 h1
    have h3 : HasDerivAt (fun u : ℂ => exp (weierstrassZeta L a * u ^ 2 / (2 * a))) 0 0 := by
      refine ((((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (weierstrassZeta L a)).div_const
        (2 * a)).cexp.congr_deriv ?_
      simp
    have h4 := (h3.mul h2).deriv
    simp only [Function.comp_apply, zero_div, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, exp_zero, one_mul] at h4
    rw [mul_one_div] at h4
    exact h4
  have hD : deriv (fun v => Θ v t) 0 ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hd
    obtain ⟨v, hv⟩ := exists_Θ_ne_zero h.im_pos
    have h1 := key (2 * a * v)
    simp only [hf] at h1
    rw [show 2 * a * v / (2 * a) = v by field_simp] at h1
    rw [show deriv (fun u => exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * Θ (u / (2 * a)) t) 0 =
      0 from hd, zero_mul] at h1
    exact mul_ne_zero (Complex.exp_ne_zero _) hv h1
  refine ⟨hD, fun u => ?_⟩
  have h1 := key u
  rw [hd] at h1
  rw [mul_assoc, show exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * Θ (u / (2 * a)) t =
    f u from rfl, h1]
  field_simp

section

variable {a b : ℂ}

/-- **Page 85** (« Les zéros de `Θ(v|t)` sont déterminés par ceux de `σu`, ce sont les nombres
`v = m₁ + m₂t` »): exactly these, for `Im t > 0`. -/
@[montpellier "62, 85"]
theorem p85_theta_eq_zero_iff {t : ℂ} (ht : 0 < t.im) (v : ℂ) :
    Θ v t = 0 ↔ ∃ m₁ m₂ : ℤ, v = m₁ + m₂ * t := by
  let L : PeriodPair := directPair 1 t (by rwa [div_one])
  have w1 : 2 * hω₁ L = 1 := by rw [hω₁, show L.ω₁ = 1 from rfl]; norm_num
  have w2 : hω₂ L / hω₁ L = t := by
    rw [hω₁, hω₂, show L.ω₁ = 1 from rfl, show L.ω₂ = t from rfl]; field_simp
  obtain ⟨hD, hσ⟩ := p85_sigma_theta (L := L) (a := hω₁ L) (b := hω₂ L)
    ⟨Or.inl ⟨rfl, rfl⟩, by rwa [w2]⟩
  have h1 := hσ v
  rw [w2] at hD h1
  rw [w1, div_one, div_one] at h1
  have h2 : Θ v t = 0 ↔ weierstrassSigma L v = 0 := by
    rw [h1, mul_eq_zero, or_iff_right (mul_ne_zero (one_div_ne_zero hD) (Complex.exp_ne_zero _))]
  rw [h2, weierstrassSigma_eq_zero_iff, PeriodPair.mem_lattice]
  refine exists_congr fun m => exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (m : ℂ) * 1 + n * t = v := h
    linear_combination -h'
  · change (m : ℂ) * 1 + n * t = v
    linear_combination -h

/-- The values `Θᵢ(0|t)` and the formulas (13) of p. 88 before division by `Θᵢ(0)`. -/
theorem sigma_i_theta (h : IsDirect L a b) :
    (Θ₁ 0 (b / a) ≠ 0 ∧ Θ₂ 0 (b / a) ≠ 0 ∧ Θ₃ 0 (b / a) ≠ 0) ∧ ∀ u,
      sigmaAt L a u = exp (weierstrassZeta L a * u ^ 2 / (2 * a)) *
        (Θ₁ (u / (2 * a)) (b / a) / Θ₁ 0 (b / a)) ∧
      sigmaAt L b u = exp (weierstrassZeta L a * u ^ 2 / (2 * a)) *
        (Θ₂ (u / (2 * a)) (b / a) / Θ₂ 0 (b / a)) ∧
      sigmaAt L (hω₃ L) u = exp (weierstrassZeta L a * u ^ 2 / (2 * a)) *
        (Θ₃ (u / (2 * a)) (b / a) / Θ₃ 0 (b / a)) := by
  have T := h.triple
  have ha : a ≠ 0 := by rintro rfl; exact T.ha.notMem (zero_mem _)
  obtain ⟨hD, hσ⟩ := p85_sigma_theta h
  set t := b / a with ht
  have hb : b = t * a := by rw [ht]; field_simp
  set C := 2 * a / deriv (fun v => Θ v t) 0 with hC
  have hC0 : C ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ha) hD
  have hleg := h.legendre
  -- a common computation: if `Θ(v + s) = A e^{−2iπqv} F(v)` with `w = 2as`, then `σ_w` is as stated
  have key : ∀ (w : ℂ) (hw : IsHalf L w) (F : ℂ → ℂ) (A q : ℂ), A ≠ 0 →
      (∀ v, Θ (v + w / (2 * a)) t = A * exp (-(2 * I * π * q * v)) * F v) →
      weierstrassZeta L a * w - weierstrassZeta L w * a = π * I * q →
      F 0 ≠ 0 ∧ ∀ u, sigmaAt L w u = exp (weierstrassZeta L a * u ^ 2 / (2 * a)) *
        (F (u / (2 * a)) / F 0) := by
    intro w hw F A q hA hF hq
    have h1 : ∀ u, weierstrassSigma L (u + w) = C * A *
        exp (weierstrassZeta L a * w ^ 2 / (2 * a)) *
        (exp (weierstrassZeta L w * u) * exp (weierstrassZeta L a * u ^ 2 / (2 * a))) *
          F (u / (2 * a)) := by
      intro u
      have e : exp (weierstrassZeta L a * (u + w) ^ 2 / (2 * a)) *
          exp (-(2 * I * π * q * (u / (2 * a)))) =
          exp (weierstrassZeta L a * w ^ 2 / (2 * a)) *
          (exp (weierstrassZeta L w * u) * exp (weierstrassZeta L a * u ^ 2 / (2 * a))) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        field_simp
        linear_combination 2 * u * hq
      rw [hσ, add_div, hF]
      linear_combination C * A * F (u / (2 * a)) * e
    have h2 := h1 0
    rw [zero_add] at h2
    simp only [mul_zero, exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_one] at h2
    have hF0 : F 0 ≠ 0 := by
      intro h0
      exact hw.sigma_ne_zero (by rw [h2, h0, mul_zero])
    refine ⟨hF0, fun u => ?_⟩
    rw [sigmaAt_eq, h1, h2]
    have e : exp (weierstrassZeta L w * u) * exp (-weierstrassZeta L w * u) = 1 := by
      rw [← exp_add]; simp
    have h3 := Complex.exp_ne_zero (weierstrassZeta L a * w ^ 2 / (2 * a))
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hC0 hA) h3) hF0)]
    have h4 : F (u / (2 * a)) / F 0 * F 0 = F (u / (2 * a)) := div_mul_cancel₀ _ hF0
    linear_combination C * A * exp (weierstrassZeta L a * w ^ 2 / (2 * a)) *
      exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * (F (u / (2 * a)) * e - h4)
  have k1 := key a T.ha (fun v => Θ₁ v t) 1 0 one_ne_zero
    (fun v => by
      rw [show a / (2 * a) = 1 / 2 by field_simp, Θ_add_half]; simp) (by ring)
  have k2 := key b T.hb (fun v => Θ₂ v t) (I * exp (-(I * π * (t / 4)))) (1 / 2)
    (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
    (fun v => by
      rw [show b / (2 * a) = t / 2 by rw [ht]; field_simp, Θ_add_half_t,
        show -(I * π * (t / 4 + v)) = -(I * π * (t / 4)) + -(2 * I * π * (1 / 2) * v) by ring,
        exp_add]
      ring) (by linear_combination hleg)
  have hsum : -hω₃ L = a + b := by linear_combination -T.sum
  have k3 := key (-hω₃ L) T.hc.neg (fun v => Θ₃ v t) (exp (-(I * π * (t / 4)))) (1 / 2)
    (Complex.exp_ne_zero _)
    (fun v => by
      rw [hsum, show v + (a + b) / (2 * a) = v + 1 / 2 + t / 2 by
        rw [ht]; field_simp; ring,
        Θ_add_half_add_half_t,
        show -(I * π * (t / 4 + v)) = -(I * π * (t / 4)) + -(2 * I * π * (1 / 2) * v) by ring,
        exp_add])
    (by
      rw [weierstrassZeta_neg]
      linear_combination hleg - weierstrassZeta L a * T.sum + a * T.zeta_sum)
  refine ⟨⟨k1.1, k2.1, k3.1⟩, fun u => ⟨k1.2 u, k2.2 u, ?_⟩⟩
  rw [← T.hc.sigmaAt_neg_left]
  exact k3.2 u

/-- **Page 88, (13)**: `σᵢu = e^{η₁u²/2ω₁} Θᵢ(u/2ω₁|ω₂/ω₁)/Θᵢ(0|ω₂/ω₁)`, `i = 1, 2, 3`, with the
series (14) of `Θᵢ`, for `(ω₁, ω₂)` direct. -/
@[montpellier "62, 88", montpellier "62, 89"]
theorem p88_sigma_i_theta (L : PeriodPair) (h : 0 < (hω₂ L / hω₁ L).im) (u : ℂ) :
    sigmaAt L (hω₁ L) u = exp (η L (hω₁ L) * u ^ 2 / (2 * hω₁ L)) *
        (Θ₁ (u / (2 * hω₁ L)) (hω₂ L / hω₁ L) / Θ₁ 0 (hω₂ L / hω₁ L)) ∧
      sigmaAt L (hω₂ L) u = exp (η L (hω₁ L) * u ^ 2 / (2 * hω₁ L)) *
        (Θ₂ (u / (2 * hω₁ L)) (hω₂ L / hω₁ L) / Θ₂ 0 (hω₂ L / hω₁ L)) ∧
      sigmaAt L (hω₃ L) u = exp (η L (hω₁ L) * u ^ 2 / (2 * hω₁ L)) *
        (Θ₃ (u / (2 * hω₁ L)) (hω₂ L / hω₁ L) / Θ₃ 0 (hω₂ L / hω₁ L)) :=
  (sigma_i_theta ⟨Or.inl ⟨rfl, rfl⟩, h⟩).2 u

end

/-! ### `sn`, `cn`, `dn` through `Θ` (page 96) -/

/-- **Page 96**: with `K = ω₂`, `iK' = ω₁` in the notation of pp. 65–72, `sn K = 1`,
`Im(iK'/K) > 0`, `t = iK'/K`, `v = u/2K` and `k' = dn K`:
`sn u = (1/√k) Θ(v|t)/Θ₂(v|t)`, `cn u = √(k'/k) Θ₁(v|t)/Θ₂(v|t)`, `dn u = √k' Θ₃(v|t)/Θ₂(v|t)`,
for the determinations `√k = Θ₁(0|t)/Θ₃(0|t)`, `√k' = Θ₂(0|t)/Θ₃(0|t)`, which the page leaves
unsaid. The page starts from `k`; here one starts from a lattice with `e₂ − e₁ = 1`, whose `k` is
`k₁`, as in `p72_sn`. -/
@[montpellier "62, 96"]
theorem p96_theta (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) (hτ : 0 < (hω₁ L / hω₂ L).im) :
    ∃ r r' : ℂ, r = Θ₁ 0 (hω₁ L / hω₂ L) / Θ₃ 0 (hω₁ L / hω₂ L) ∧
      r' = Θ₂ 0 (hω₁ L / hω₂ L) / Θ₃ 0 (hω₁ L / hω₂ L) ∧
      r ^ 2 = k₁ L ∧ r' ^ 2 = dn₁ L (hω₂ L) ∧ ∀ u,
        sn₁ L u = 1 / r * (Θ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L) /
          Θ₂ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L)) ∧
        cn₁ L u = r' / r * (Θ₁ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L) /
          Θ₂ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L)) ∧
        dn₁ L u = r' * (Θ₃ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L) /
          Θ₂ (u / (2 * hω₂ L)) (hω₁ L / hω₂ L)) := by
  have hdir : IsDirect L (hω₂ L) (hω₁ L) := ⟨Or.inr ⟨rfl, rfl⟩, hτ⟩
  have T := triple L
  have ha : hω₂ L ≠ 0 := by intro h; exact T.hb.notMem (by rw [h]; exact zero_mem _)
  obtain ⟨hD, hσ⟩ := p85_sigma_theta hdir
  obtain ⟨⟨n1, n2, n3⟩, hσi⟩ := sigma_i_theta hdir
  set t := hω₁ L / hω₂ L with ht
  have hb : hω₁ L = t * hω₂ L := by rw [ht]; field_simp
  set C := 2 * hω₂ L / deriv (fun v => Θ v t) 0 with hC
  have fs : ∀ u, sn₁ L u = C * Θ₂ 0 t * (Θ (u / (2 * hω₂ L)) t / Θ₂ (u / (2 * hω₂ L)) t) := by
    intro u
    have h3 := Complex.exp_ne_zero (weierstrassZeta L (hω₂ L) * u ^ 2 / (2 * hω₂ L))
    rw [sn₁, snAt, hσ, (hσi u).2.1, mul_assoc C, mul_div_assoc C, mul_div_mul_left _ _ h3]
    rcases eq_or_ne (Θ₂ (u / (2 * hω₂ L)) t) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have fc : ∀ u, cn₁ L u = Θ₂ 0 t / Θ₁ 0 t *
      (Θ₁ (u / (2 * hω₂ L)) t / Θ₂ (u / (2 * hω₂ L)) t) := by
    intro u
    have h3 := Complex.exp_ne_zero (weierstrassZeta L (hω₂ L) * u ^ 2 / (2 * hω₂ L))
    rw [cn₁, cnAt, (hσi u).1, (hσi u).2.1, mul_div_mul_left _ _ h3, div_div_div_eq,
      div_mul_div_comm, mul_comm (Θ₁ _ t)]
  have fd : ∀ u, dn₁ L u = Θ₂ 0 t / Θ₃ 0 t *
      (Θ₃ (u / (2 * hω₂ L)) t / Θ₂ (u / (2 * hω₂ L)) t) := by
    intro u
    have h3 := Complex.exp_ne_zero (weierstrassZeta L (hω₂ L) * u ^ 2 / (2 * hω₂ L))
    rw [dn₁, cnAt, (hσi u).2.2, (hσi u).2.1, mul_div_mul_left _ _ h3, div_div_div_eq,
      div_mul_div_comm, mul_comm (Θ₃ _ t)]
  have hv : hω₂ L / (2 * hω₂ L) = 1 / 2 := by field_simp
  have v1 : Θ (1 / 2) t = Θ₁ 0 t := by rw [← Θ_add_half, zero_add]
  have v2 : Θ₂ (1 / 2) t = Θ₃ 0 t := by rw [← Θ₂_add_half, zero_add]
  have v3 : Θ₃ (1 / 2) t = Θ₂ 0 t := by rw [← Θ₃_add_half, zero_add]
  -- `sn K = 1`
  have g1 : C * Θ₂ 0 t = Θ₃ 0 t / Θ₁ 0 t := by
    have := fs (hω₂ L)
    rw [h1, hv, v1, v2] at this
    field_simp at this ⊢
    exact this.symm
  -- `sn (K + iK') = 1/k`
  have g2 : (Θ₃ 0 t / Θ₁ 0 t) ^ 2 = 1 / k₁ L := by
    have h2 := fs (hω₁ L + hω₂ L)
    rw [((p67_values hL).2.2.2 h1).2.2.1, g1,
      show (hω₁ L + hω₂ L) / (2 * hω₂ L) = 1 / 2 + t / 2 by rw [ht]; field_simp; ring] at h2
    have e1 : Θ (1 / 2 + t / 2) t = exp (-(I * π * (t / 4))) * Θ₃ 0 t := by
      have := Θ_add_half_add_half_t 0 t
      rwa [zero_add, add_zero] at this
    have e2 : Θ₂ (1 / 2 + t / 2) t = exp (-(I * π * (t / 4))) * Θ₁ 0 t := by
      have h3 := Θ_add_half_t (1 / 2 + t / 2) t
      rw [show (1 / 2 + t / 2 + t / 2 : ℂ) = 1 / 2 + t by ring, p85_theta_add_t, v1] at h3
      have e3 : exp (-2 * I * π * (1 / 2) - I * π * t - I * π) =
          exp (-(I * π * (t / 4))) * exp (-(I * π * (t / 4 + t / 2))) := by
        rw [show -2 * I * π * (1 / 2) - I * π * t - I * π =
          -(I * π * (t / 4)) + -(I * π * (t / 4 + t / 2)) + ((-1 : ℤ) : ℂ) * (2 * π * I) by
            push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]
      have e4 : exp (-(I * π * (t / 4 + (1 / 2 + t / 2)))) =
          exp (-(I * π * (t / 4 + t / 2))) * -I := by
        rw [show -(I * π * (t / 4 + (1 / 2 + t / 2))) =
          -(I * π * (t / 4 + t / 2)) + -(π / 2 * I) by ring, exp_add, exp_neg (π / 2 * I),
          exp_pi_div_two_mul_I, inv_I]
      rw [e3, e4] at h3
      have h4 := Complex.exp_ne_zero (-(I * π * (t / 4 + t / 2)))
      refine mul_left_cancel₀ h4 ?_
      linear_combination -h3 + exp (-(I * π * (t / 4 + t / 2))) * Θ₂ (1 / 2 + t / 2) t * I_sq
    rw [e1, e2, mul_div_mul_left _ _ (Complex.exp_ne_zero _), ← sq] at h2
    exact h2.symm
  refine ⟨_, _, rfl, rfl, ?_, ?_, fun u => ⟨?_, ?_, ?_⟩⟩
  · have hk0 : k₁ L ≠ 0 := T.ha.kAt_ne_zero
    rw [← inv_div, inv_pow, g2, one_div, inv_inv]
  · rw [fd, hv, v3, v2, sq]
  · rw [fs, g1, one_div_div]
  · rw [fc, div_div_div_cancel_right₀ n3]
  · exact fd u

end

end Grothendieck.Folder62Jacobi
