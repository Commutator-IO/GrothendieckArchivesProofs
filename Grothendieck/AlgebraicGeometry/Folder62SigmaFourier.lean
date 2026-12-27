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
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 84 and 85: the Fourier development of `σ`

The start of the section « Les fonctions `Θ` ». Here `(a, b)` is the page's `(ω₁, ω₂)`, a pair of
half-periods with `Im(ω₂/ω₁) > 0` (`Folder62Jacobi.IsDirect`), and `η₁ = ζ(ω₁)`.

## Main results

* `p84_quotient_periodic`: `σu` and `e^{η₁u²/2ω₁ − iπu/2ω₁}` are multiplied by the same factor under
  `u → u + 2ω₁`; their quotient is entire with the period `2ω₁`.
* `p84_sigma_fourier`: `σu = e^{η₁u²/2ω₁} Σ Aₙ e^{(2n − 1)iπu/2ω₁}` for one and only one sequence
  `(Aₙ)`, `n ∈ ℤ`.
* `p84_recurrence`: `A_{n+1} = −h^{2n}Aₙ`, `h = e^{iπω₂/ω₁}`; `p84_recurrence_exponent_fails`: with
  the exponent `n`, as the page has it, the relation does not hold.
* `p84_coeff`, `p84_recurrence_iff`: the recurrence determines the `Aₙ` up to the factor `A₀`, and
  its solutions are the sequences `cAₙ`.
* `p85_theta_holomorphic`: `Θ(v|t)` is defined and holomorphic for `Im t > 0` and every `v`.

The existence of the series is deduced from (3) of p. 85 (`Folder62Jacobi.p85_sigma_theta`),
which is proved there without Fourier series; the page goes the other way.

## References

* A. Grothendieck, folder 62, pp. 84–85; transcription `transcripts/62/batch-05.fr.tex`; modernised
  reading `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62SigmaFourier

open Complex PeriodPair Filter Folder62Zeta Folder62Classical Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair} {a b : ℂ}

theorem sigma_add_two {w : ℂ} (hw : IsHalf L w) (u : ℂ) : weierstrassSigma L (u + 2 * w) =
    weierstrassSigma L u * exp (2 * weierstrassZeta L w * (u + w) - I * π) := by
  have hm : 2 * w ∈ L.lattice := by rw [two_mul]; exact hw.add_self_mem
  have hn : 2 * w / 2 ∉ L.lattice := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hw.notMem
  rw [weierstrassSigma_add L hm hn, quasiPeriod_eq_two_mul L hm hn,
    mul_div_cancel_left₀ _ two_ne_zero, exp_sub, mul_comm I, exp_pi_mul_I]
  ring

/-- **Page 84**: under `u → u + 2ω₁`, `σu` and `e^{η₁u²/2ω₁ − iπu/2ω₁}` are multiplied by the same
factor `e^{2η₁(u + ω₁) − iπ}`, so their quotient, an entire function, has the period `2ω₁`. Here `a`
is any half-period. -/
@[montpellier "62, 84"]
theorem p84_quotient_periodic (ha : IsHalf L a) :
    (∀ u, weierstrassSigma L (u + 2 * a) =
      weierstrassSigma L u * exp (2 * weierstrassZeta L a * (u + a) - I * π)) ∧
    (∀ u, exp (weierstrassZeta L a * (u + 2 * a) ^ 2 / (2 * a) - I * π * (u + 2 * a) / (2 * a)) =
      exp (weierstrassZeta L a * u ^ 2 / (2 * a) - I * π * u / (2 * a)) *
        exp (2 * weierstrassZeta L a * (u + a) - I * π)) ∧
    Differentiable ℂ (fun u => weierstrassSigma L u /
      exp (weierstrassZeta L a * u ^ 2 / (2 * a) - I * π * u / (2 * a))) ∧
    (fun u => weierstrassSigma L u /
      exp (weierstrassZeta L a * u ^ 2 / (2 * a) - I * π * u / (2 * a))).Periodic (2 * a) := by
  have h0 : a ≠ 0 := by rintro rfl; exact ha.notMem (zero_mem _)
  have h2 : ∀ u, exp (weierstrassZeta L a * (u + 2 * a) ^ 2 / (2 * a) -
      I * π * (u + 2 * a) / (2 * a)) =
      exp (weierstrassZeta L a * u ^ 2 / (2 * a) - I * π * u / (2 * a)) *
        exp (2 * weierstrassZeta L a * (u + a) - I * π) := fun u => by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  refine ⟨sigma_add_two ha, h2, ?_, fun u => ?_⟩
  · exact (differentiable_weierstrassSigma L).div (by fun_prop) fun u => Complex.exp_ne_zero _
  · beta_reduce
    rw [h2, sigma_add_two ha, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

/-! ### Uniqueness of Fourier coefficients -/

theorem integral_exp_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * k * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : 2 * π * I * (k : ℂ) ≠ 0 :=
      mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.2 hk)
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * π * I * k * (1 : ℝ)) = 1 := by
      rw [ofReal_one, mul_one, mul_comm]
      exact exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- A trigonometric series which converges to `0` at every real point, absolutely, is `0`. -/
theorem coeff_eq_zero {c : ℤ → ℂ}
    (h : ∀ x : ℝ, HasSum (fun n : ℤ => c n * exp (2 * π * I * n * x)) 0) (m : ℤ) : c m = 0 := by
  have hs : Summable fun n => ‖c n‖ := by
    have := (h 0).summable
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at this
    exact this.norm
  have hn : ∀ (n : ℤ) (x : ℝ), ‖c n * exp (2 * π * I * (n - m : ℤ) * x)‖ = ‖c n‖ := by
    intro n x
    rw [norm_mul, show 2 * π * I * ((n - m : ℤ) : ℂ) * x =
      ((2 * π * (n - m : ℤ) * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 1)
    (μ := MeasureTheory.volume)
    (F := fun (n : ℤ) (x : ℝ) => c n * exp (2 * π * I * (n - m : ℤ) * x))
    (f := fun _ => 0) (fun n _ => ‖c n‖)
    (fun n => (by fun_prop : Continuous fun x : ℝ =>
      c n * exp (2 * π * I * (n - m : ℤ) * x)).aestronglyMeasurable)
    (fun n => .of_forall fun x _ => (hn n x).le) (.of_forall fun x _ => hs)
    intervalIntegrable_const (.of_forall fun x _ => by
      have := (h x).mul_right (exp (-(2 * π * I * m * x)))
      rw [zero_mul] at this
      refine this.congr_fun fun n => ?_
      rw [mul_assoc (c n), ← exp_add]
      congr 2
      push_cast
      ring)
  have h2 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, c n * exp (2 * π * I * (n - m : ℤ) * x) =
      if n = m then c m else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hnm : n = m
    · simp [hnm]
    · simp [hnm, sub_eq_zero]
  simp only [h2, intervalIntegral.integral_zero] at h1
  exact (hasSum_ite_eq m (c m)).unique h1

/-- The general term `Aₙ e^{(2n − 1)iπu/2ω₁}` of the page's series. -/
noncomputable def fterm (a : ℂ) (A : ℤ → ℂ) (u : ℂ) (n : ℤ) : ℂ :=
  A n * exp ((2 * n - 1) * I * π * (u / (2 * a)))

theorem fterm_unique (ha : a ≠ 0) {A B : ℤ → ℂ} {s : ℂ → ℂ} (hA : ∀ u, HasSum (fterm a A u) (s u))
    (hB : ∀ u, HasSum (fterm a B u) (s u)) : A = B := by
  funext n
  refine sub_eq_zero.1 (coeff_eq_zero (c := fun n => A n - B n) (fun x => ?_) n)
  have h := ((hA (2 * a * x)).sub (hB (2 * a * x))).mul_right (exp (I * π * x))
  rw [sub_self, zero_mul] at h
  refine h.congr_fun fun k => ?_
  rw [fterm, fterm, ← sub_mul, mul_assoc (A k - B k), ← exp_add]
  congr 2
  field_simp
  ring

/-- `σu = e^{η₁u²/2ω₁} Σ Aₙ e^{(2n − 1)iπu/2ω₁}` for every `u`, with a convergent series; here
`a = ω₁`. -/
def IsSigmaFourier (L : PeriodPair) (a : ℂ) (A : ℤ → ℂ) : Prop :=
  ∀ u, Summable (fterm a A u) ∧
    weierstrassSigma L u = exp (weierstrassZeta L a * u ^ 2 / (2 * a)) * ∑' n, fterm a A u n

theorem isSigmaFourier_iff {A : ℤ → ℂ} : IsSigmaFourier L a A ↔ ∀ u, HasSum (fterm a A u)
    (weierstrassSigma L u / exp (weierstrassZeta L a * u ^ 2 / (2 * a))) := by
  refine forall_congr' fun u => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨h.summable, ?_⟩⟩
  · rw [h2, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact h1.hasSum
  · rw [h.tsum_eq, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-- The coefficients which (1) and (3) of p. 85 give:
`Aₙ = −(1/i)(2ω₁/Θ'(0)) (−1)ⁿ e^{(n − ½)² iπω₂/ω₁}`. -/
noncomputable def thetaCoeff (a b : ℂ) (n : ℤ) : ℂ :=
  2 * a / deriv (fun v => Θ v (b / a)) 0 * -(1 / I) *
    ((-1) ^ n * exp ((n - 1 / 2) ^ 2 * I * π * (b / a)))

theorem isSigmaFourier_thetaCoeff (h : IsDirect L a b) :
    IsSigmaFourier L a (thetaCoeff a b) := by
  refine isSigmaFourier_iff.2 fun u => ?_
  have h1 := ((summable_θterm (u / (2 * a)) h.im_pos).hasSum).mul_left
    (2 * a / deriv (fun v => Θ v (b / a)) 0 * -(1 / I))
  rw [(p85_sigma_theta h).2 u, Θ]
  convert h1 using 1
  · funext n
    rw [fterm, thetaCoeff, θterm, exp_add]
    ring
  · field_simp

/-- **Page 84**: the Fourier development `σu = e^{η₁u²/2ω₁} Σ Aₙ e^{(2n − 1)iπu/2ω₁}`, the sum over
all `n ∈ ℤ`, with one and only one sequence `(Aₙ)`. `(ω₁, ω₂) = (a, b)` is supposed direct,
`Im(ω₂/ω₁) > 0`, a condition the page states with the recurrence. -/
@[montpellier "62, 84"]
theorem p84_sigma_fourier (h : IsDirect L a b) : ∃! A : ℤ → ℂ, IsSigmaFourier L a A := by
  have ha : a ≠ 0 := by rintro rfl; exact h.triple.ha.notMem (zero_mem _)
  exact ⟨thetaCoeff a b, isSigmaFourier_thetaCoeff h, fun B hB =>
    fterm_unique ha (isSigmaFourier_iff.1 hB) (isSigmaFourier_iff.1 (isSigmaFourier_thetaCoeff h))⟩

/-! ### The recurrence -/

/-- The page's `h = e^{iπω₂/ω₁}`, `ω₁ = a`, `ω₂ = b`. -/
noncomputable def hAt (a b : ℂ) : ℂ := exp (I * π * (b / a))

theorem hAt_ne_zero : hAt a b ≠ 0 := Complex.exp_ne_zero _

theorem norm_hAt_lt_one (h : 0 < (b / a).im) : ‖hAt a b‖ < 1 := by
  rw [hAt, norm_exp, Real.exp_lt_one_iff]
  have : (I * π * (b / a)).re = -(π * (b / a).im) := by
    rw [show I * π * (b / a) = I * (((π : ℝ) : ℂ) * (b / a)) by ring, I_mul_re, im_ofReal_mul]
  rw [this]
  have := mul_pos Real.pi_pos h
  linarith

theorem thetaCoeff_succ (n : ℤ) :
    thetaCoeff a b (n + 1) = -hAt a b ^ (2 * n) * thetaCoeff a b n := by
  have e : exp (((n + 1 : ℤ) - 1 / 2 : ℂ) ^ 2 * I * π * (b / a)) =
      exp (I * π * (b / a)) ^ (2 * n) * exp ((n - 1 / 2) ^ 2 * I * π * (b / a)) := by
    rw [← exp_intCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [thetaCoeff, thetaCoeff, hAt, e, zpow_add_one₀ (by norm_num)]
  ring

/-- **Page 84**: `σ(u + 2ω₂) = σu e^{2η₂(u + ω₂) − iπ}` gives `A_{n+1} = −h^{2n}Aₙ`, where
`h = e^{iπω₂/ω₁}`, `Im(ω₂/ω₁) > 0`. On the page the exponent of `h` is small and reads `n`; see
`p84_recurrence_exponent_fails`. Here the relation is read off the coefficients of p. 85. -/
@[montpellier "62, 84"]
theorem p84_recurrence (h : IsDirect L a b) {A : ℤ → ℂ} (hA : IsSigmaFourier L a A) (n : ℤ) :
    A (n + 1) = -hAt a b ^ (2 * n) * A n := by
  rw [(p84_sigma_fourier h).unique hA (isSigmaFourier_thetaCoeff h), thetaCoeff_succ]

/-- A sequence with `A_{n+1} = −h^{2n}Aₙ` is `A₀(−1)ⁿh^{n(n − 1)}`. -/
theorem eq_of_recurrence {A : ℤ → ℂ} {q : ℂ} (hq : q ≠ 0)
    (hrec : ∀ n, A (n + 1) = -q ^ (2 * n) * A n) (n : ℤ) :
    A n = A 0 * ((-1) ^ n * q ^ (n * (n - 1))) := by
  have step : ∀ n : ℤ, A 0 * ((-1) ^ (n + 1) * q ^ ((n + 1) * (n + 1 - 1))) =
      -q ^ (2 * n) * (A 0 * ((-1) ^ n * q ^ (n * (n - 1)))) := fun n => by
    rw [zpow_add_one₀ (by norm_num), show (n + 1) * (n + 1 - 1) = 2 * n + n * (n - 1) by ring,
      zpow_add₀ hq]
    ring
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hrec, ih, step]
  | pred n ih =>
    have h1 := hrec (-n - 1)
    have h2 := step (-n - 1)
    rw [sub_add_cancel] at h1 h2
    exact mul_left_cancel₀ (neg_ne_zero.2 (zpow_ne_zero _ hq)) (h1.symm.trans (ih.trans h2))

/-- **Page 84**: the recurrence determines the `Aₙ` up to the factor `A₀`:
`Aₙ = A₀(−1)ⁿh^{n(n − 1)}`, and `A₀ ≠ 0`. -/
@[montpellier "62, 84"]
theorem p84_coeff (h : IsDirect L a b) {A : ℤ → ℂ} (hA : IsSigmaFourier L a A) :
    A 0 ≠ 0 ∧ ∀ n, A n = A 0 * ((-1) ^ n * hAt a b ^ (n * (n - 1))) := by
  refine ⟨?_, eq_of_recurrence hAt_ne_zero (p84_recurrence h hA)⟩
  rw [(p84_sigma_fourier h).unique hA (isSigmaFourier_thetaCoeff h), thetaCoeff]
  have ha : a ≠ 0 := by rintro rfl; exact h.triple.ha.notMem (zero_mem _)
  have hd := (p85_sigma_theta h).1
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero ha) hd) ?_)
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
  exact neg_ne_zero.2 (one_div_ne_zero I_ne_zero)

/-- **Page 84**: conversely, the sequences with `B_{n+1} = −h^{2n}Bₙ` are the `cAₙ`, `(Aₙ)` the
coefficients of `σ`: the recurrence characterises the development of `σ` « au facteur `A₀` près ».
-/
@[montpellier "62, 84"]
theorem p84_recurrence_iff (h : IsDirect L a b) {A : ℤ → ℂ} (hA : IsSigmaFourier L a A)
    (B : ℤ → ℂ) :
    (∀ n, B (n + 1) = -hAt a b ^ (2 * n) * B n) ↔ ∃ c, ∀ n, B n = c * A n := by
  obtain ⟨h0, h1⟩ := p84_coeff h hA
  constructor
  · intro hB
    refine ⟨B 0 / A 0, fun n => ?_⟩
    rw [eq_of_recurrence hAt_ne_zero hB n, h1 n]
    field_simp
  · rintro ⟨c, hc⟩ n
    rw [hc, hc, p84_recurrence h hA]
    ring

/-- **Page 84**: on the page the recurrence reads `A_{n+1} = −hⁿAₙ` with `h = e^{iπω₂/ω₁}` (the
transcription has `2n`, « sous réserve »). With the exponent `n` it does not hold, already at
`n = 1`: the exponent is `2n` (`p84_recurrence`), or `h` is `e^{2iπω₂/ω₁}`. -/
@[montpellier "62, 84"]
theorem p84_recurrence_exponent_fails (h : IsDirect L a b) {A : ℤ → ℂ}
    (hA : IsSigmaFourier L a A) : ¬ ∀ n : ℤ, A (n + 1) = -hAt a b ^ n * A n := by
  intro hn
  obtain ⟨h0, h1⟩ := p84_coeff h hA
  have hA1 : A 1 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero h0 (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ hAt_ne_zero))
  have h2 := (hn 1).symm.trans (p84_recurrence h hA 1)
  have h3 := neg_injective (mul_right_cancel₀ hA1 h2)
  rw [zpow_one, mul_one, zpow_ofNat, sq] at h3
  have h4 : hAt a b = 1 := (mul_left_cancel₀ hAt_ne_zero ((mul_one _).trans h3)).symm
  have h5 := norm_hAt_lt_one h.im_pos
  rw [h4, norm_one] at h5
  exact lt_irrefl _ h5

/-! ### Page 85: `Θ` is holomorphic -/

/-- **Page 85**: `Θ(v|t)` is « définie et holomorphe pour `Im t > 0` et pour `v` quelconque », as a
function of the two variables; the series (1) converges absolutely. -/
@[montpellier "62, 85"]
theorem p85_theta_holomorphic (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    Summable (fun n => ‖θterm v t n‖) ∧
      DifferentiableAt ℂ (fun p : ℂ × ℂ => Θ p.1 p.2) (v, t) := by
  refine ⟨(summable_θterm v ht).norm, ?_⟩
  simp_rw [Θ_eq_jacobiTheta₂]
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ (p.1 + 1 / 2 - p.2 / 2) p.2)
      (v, t) :=
    ((hasFDerivAt_jacobiTheta₂ (v + 1 / 2 - t / 2) ht).differentiableAt).comp (v, t)
      (f := fun p : ℂ × ℂ => (p.1 + 1 / 2 - p.2 / 2, p.2)) (by fun_prop)
  exact DifferentiableAt.mul (by fun_prop) h1

end Grothendieck.Folder62SigmaFourier
