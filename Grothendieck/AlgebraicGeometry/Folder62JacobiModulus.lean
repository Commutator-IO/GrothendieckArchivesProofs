/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 65 and 93–96: uniqueness of `sn`, Taylor expansions, addition formulas

With `sn₁`, `cn₁`, `dn₁`, `k₁` of `Folder62Jacobi`, for a lattice with `e₂ − e₁ = 1`:

* p. 65: `sn` is the only solution near `0` of `Z'² = (1 − Z²)(1 − k²Z²)`, `Z(0) = 0`,
  `Z'(0) = 1` (`p65_unique`);
* p. 93: `sn` is the inverse of the integral, near `0` (`p93_inverse`); the coefficients of (3)
  (`p93_taylor_sn`, `p93_taylor_cn`, `p93_taylor_dn`); `k = 0` and `k = 1` (`p93_k_zero`,
  `p93_k_one`, `p93_degenerate_cn`);
* p. 94: the shifts by `2K`, `2iK'`, `2K''` (`p94_double_shifts`), by `K`, `iK'`, `K''`
  (`p94_shifts`), the table of values (`p94_values`), the imaginary transformation
  (`p94_imaginary`). The sign of `dn(u + K'')` is `−` (`p94_dn_shift_fails`);
* p. 95: `sn`, `cn`, `dn` through `σ`, `σᵢ` and `℘ = e₂ + M²/sn²(Mu)` (`p95_weierstrass_legendre`);
* p. 96: the addition formulas (`p96_addition`, `p96_addition_mul`).

## References

* A. Grothendieck, folder 62, pp. 65, 93–96; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Jacobi

open Complex PeriodPair Filter Folder62Zeta
open scoped Real Topology

/-! ### Uniqueness of `sn` and the inversion of the integral (pages 65 and 93) -/

/-- An analytic function with `g 0 = 0`, `g' 0 = 1` has an analytic local inverse at `0`. -/
theorem exists_local_inverse {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (g0 : g 0 = 0)
    (g1 : HasDerivAt g 1 0) : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, g (h y) = y := by
  have hs : HasStrictDerivAt g 1 0 := by
    have := hg.hasStrictDerivAt
    rwa [g1.deriv] at this
  have hs' := hs.hasStrictFDerivAt_equiv one_ne_zero
  set e := hs'.toOpenPartialHomeomorph g with he
  have hsrc : (0 : ℂ) ∈ e.source := hs'.mem_toOpenPartialHomeomorph_source
  have htgt : (0 : ℂ) ∈ e.target := by
    have := hs'.image_mem_toOpenPartialHomeomorph_target
    rwa [g0] at this
  have h0 : e.symm 0 = 0 := by
    have := e.left_inv hsrc
    rwa [show e 0 = 0 from g0] at this
  refine ⟨e.symm, ?_, h0, ?_⟩
  · refine e.analyticAt_symm htgt (i := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 1
      one_ne_zero)) ?_ ?_
    · rw [h0]; exact hg
    · rw [h0]; exact hs'.hasFDerivAt.fderiv
  · filter_upwards [e.open_target.mem_nhds htgt] with y hy using e.right_inv hy

/-- Two analytic functions vanishing at `0` with derivative `1` there and satisfying the same
equation `Z'² = P(Z)` coincide near `0`: with `h` the local inverse of the second,
`(h ∘ f)' = 1`. -/
theorem eventuallyEq_of_sq_deriv {f g P : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (f1 : HasDerivAt f 1 0) (g1 : HasDerivAt g 1 0)
    (hfP : ∀ᶠ z in 𝓝 0, deriv f z ^ 2 = P (f z)) (hgP : ∀ᶠ z in 𝓝 0, deriv g z ^ 2 = P (g z)) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨h, ha, h0, hr⟩ := exists_local_inverse hg g0 g1
  have hft : Tendsto f (𝓝 0) (𝓝 0) := by simpa [f0] using hf.continuousAt.tendsto
  have hht : Tendsto h (𝓝 0) (𝓝 0) := by simpa [h0] using ha.continuousAt.tendsto
  have hφt : Tendsto (fun z => h (f z)) (𝓝 0) (𝓝 0) := hht.comp hft
  have hsum : ∀ᶠ z in 𝓝 0, deriv f z + deriv g (h (f z)) ≠ 0 := by
    have h1 : Tendsto (deriv f) (𝓝 0) (𝓝 1) := by
      have := hf.deriv.continuousAt.tendsto; rwa [f1.deriv] at this
    have h2 : Tendsto (deriv g) (𝓝 0) (𝓝 1) := by
      have := hg.deriv.continuousAt.tendsto; rwa [g1.deriv] at this
    exact (h1.add (h2.comp hφt)).eventually_ne (by norm_num)
  have hg0 : ∀ᶠ z in 𝓝 0, deriv g (h (f z)) ≠ 0 := by
    have h2 : Tendsto (deriv g) (𝓝 0) (𝓝 1) := by
      have := hg.deriv.continuousAt.tendsto; rwa [g1.deriv] at this
    exact (h2.comp hφt).eventually_ne one_ne_zero
  have hd : ∀ᶠ z in 𝓝 0, HasDerivAt (fun z => h (f z)) 1 z := by
    filter_upwards [hsum, hg0, hfP, hφt.eventually hgP, hft.eventually hr,
      hft.eventually hr.eventually_nhds, hft.eventually ha.eventually_analyticAt,
      hφt.eventually hg.eventually_analyticAt, hf.eventually_analyticAt]
      with z k1 k2 k3 k4 k5 k6 k7 k8 k9
    rw [k5] at k4
    have e1 : deriv f z = deriv g (h (f z)) := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (deriv f z - deriv g (h (f z))) *
        (deriv f z + deriv g (h (f z))) = 0)).resolve_right k1)
      linear_combination k3 - k4
    have e2 : deriv g (h (f z)) * deriv h (f z) = 1 := by
      have := (k8.differentiableAt.hasDerivAt.comp (f z) k7.differentiableAt.hasDerivAt)
      exact this.unique ((hasDerivAt_id (f z)).congr_of_eventuallyEq k6)
    have := k7.differentiableAt.hasDerivAt.comp z k9.differentiableAt.hasDerivAt
    refine this.congr_deriv ?_
    rw [e1, mul_comm, e2]
  obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.1 hd
  obtain ⟨r, hr0, hrs⟩ := Metric.isOpen_iff.1 hso 0 hs0
  have hid : ∀ z ∈ Metric.ball (0 : ℂ) r, h (f z) = z := by
    intro z hz
    have hd' : ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun z => h (f z) - z) 0 w := fun w hw =>
      ((hs w (hrs hw)).sub (hasDerivAt_id w)).congr_deriv (sub_self 1)
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw => (hd' w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd' w hw).deriv) hz (Metric.mem_ball_self hr0)
    simp only [f0, h0, sub_self] at this
    exact sub_eq_zero.1 this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0, hft.eventually hr] with z hz hz'
  rw [hid z hz] at hz'
  exact hz'.symm

theorem analyticAt_sn₁ (L : PeriodPair) : AnalyticAt ℂ (sn₁ L) 0 :=
  (triple L).ha.analyticOnNhd_snAt 0 (triple L).ha.zero_mem_domain

theorem analyticAt_cn (L : PeriodPair) : AnalyticAt ℂ (cn₁ L) 0 :=
  (triple L).ha.analyticOnNhd_cnAt _ 0 (triple L).ha.zero_mem_domain

/-- `sn'² = (1 − sn²)(1 − k²sn²)` near `0`. -/
theorem eventually_sn₁ {L : PeriodPair} (h : IsLegendre L) : ∀ᶠ z in 𝓝 0,
    deriv (sn₁ L) z ^ 2 = (1 - sn₁ L z ^ 2) * (1 - k₁ L ^ 2 * sn₁ L z ^ 2) := by
  filter_upwards [(triple L).ha.isOpen_domain.mem_nhds (triple L).ha.zero_mem_domain] with z hz
    using ((p72_sn h).2.1 z hz).2

/-- **Page 65** (« L'unicité de cette solution se montre de diverses façons »): `sn` is the only
solution, near `0`, of `Z'² = (1 − Z²)(1 − k²Z²)` with `Z(0) = 0`, `Z'(0) = 1`, among analytic
functions. So near `0` the function of the pages does not depend on the lattice chosen for `k`; this
is a statement about germs; that two lattices with the same `k²` give the same function everywhere
is `Folder62JacobiComplements.p65_independent`. -/
@[montpellier "62, 65"]
theorem p65_unique {L : PeriodPair} (h : IsLegendre L) {Z : ℂ → ℂ} (hZ : AnalyticAt ℂ Z 0)
    (Z0 : Z 0 = 0) (Z1 : HasDerivAt Z 1 0) (hZP : ∀ᶠ z in 𝓝 0,
      deriv Z z ^ 2 = (1 - Z z ^ 2) * (1 - k₁ L ^ 2 * Z z ^ 2)) : Z =ᶠ[𝓝 0] sn₁ L :=
  eventuallyEq_of_sq_deriv (P := fun x => (1 - x ^ 2) * (1 - k₁ L ^ 2 * x ^ 2)) hZ
    (analyticAt_sn₁ L) Z0 (snAt_zero _) Z1 (triple L).ha.hasDerivAt_snAt_zero hZP
    (eventually_sn₁ h)

/-- **Page 93**: `sn u` is the inverse function of `∫₀ᵘ dx/√((1 − x²)(1 − k²x²))`, near `0`: for
`w` near `0`, `sn` of the integral from `0` to `w`, taken along the segment, is `w`. The square
root is the principal one, which is near `1`. -/
@[montpellier "62, 93"]
theorem p93_inverse {L : PeriodPair} (h : IsLegendre L) : ∀ᶠ w in 𝓝 (0 : ℂ),
    sn₁ L (∫ t in (0 : ℝ)..1, w / ((1 - (t * w) ^ 2) *
      (1 - k₁ L ^ 2 * (t * w) ^ 2)) ^ (1 / 2 : ℂ)) = w := by
  obtain ⟨g, ha, g0, hr⟩ := exists_local_inverse (analyticAt_sn₁ L) (snAt_zero _)
    (triple L).ha.hasDerivAt_snAt_zero
  set P : ℂ → ℂ := fun x => (1 - x ^ 2) * (1 - k₁ L ^ 2 * x ^ 2) with hP
  set R : ℂ → ℂ := fun x => P x ^ (1 / 2 : ℂ) with hR
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [g0] using ha.continuousAt.tendsto
  have hPc : Continuous P := by fun_prop
  have hP0 : P 0 = 1 := by simp [hP]
  have hslit : ∀ᶠ x in 𝓝 0, P x ∈ slitPlane := by
    refine hPc.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    rw [hP0]; exact one_mem_slitPlane
  have hR0 : R 0 = 1 := by simp [hR, hP0]
  have hRc : ContinuousAt R 0 := by
    refine hPc.continuousAt.cpow continuousAt_const ?_
    rw [hP0]; exact one_mem_slitPlane
  have hd1 : Tendsto (fun x => deriv (sn₁ L) (g x)) (𝓝 0) (𝓝 1) := by
    have h1 := (analyticAt_sn₁ L).deriv.continuousAt.tendsto
    rw [show deriv (sn₁ L) 0 = 1 from (triple L).ha.hasDerivAt_snAt_zero.deriv] at h1
    exact h1.comp hgt
  have hsum : ∀ᶠ x in 𝓝 0, deriv (sn₁ L) (g x) + R x ≠ 0 := by
    have h2 := hRc.tendsto
    rw [hR0] at h2
    exact (hd1.add h2).eventually_ne (by norm_num)
  -- `g' = 1/R` near `0`
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt g (1 / R x) x ∧ ContinuousAt (fun x => 1 / R x) x := by
    filter_upwards [hslit, hsum, hd1.eventually_ne one_ne_zero, hr, hr.eventually_nhds,
      hgt.eventually (eventually_sn₁ h), ha.eventually_analyticAt,
      hgt.eventually (analyticAt_sn₁ L).eventually_analyticAt] with x k1 k2 k3 k4 k5 k6 k7 k8
    have hRx : R x ≠ 0 := by
      simp only [hR]
      rw [cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)]
      exact slitPlane_ne_zero k1
    refine ⟨?_, continuousAt_const.div (hPc.continuousAt.cpow continuousAt_const k1) hRx⟩
    have hR2 : R x ^ 2 = P x := by
      simp only [hR]
      rw [← cpow_nat_mul]
      norm_num
    rw [k4] at k6
    have e1 : deriv (sn₁ L) (g x) = R x := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (deriv (sn₁ L) (g x) - R x) *
        (deriv (sn₁ L) (g x) + R x) = 0)).resolve_right k2)
      linear_combination k6 - hR2
    have e2 : deriv (sn₁ L) (g x) * deriv g x = 1 := by
      have := k8.differentiableAt.hasDerivAt.comp x k7.differentiableAt.hasDerivAt
      exact this.unique ((hasDerivAt_id x).congr_of_eventuallyEq k5)
    rw [e1] at e2
    rw [one_div, ← eq_inv_of_mul_eq_one_right e2]
    exact k7.differentiableAt.hasDerivAt
  obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.1 hd
  obtain ⟨r, hr0, hrs⟩ := Metric.isOpen_iff.1 hso 0 hs0
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0, hr] with w hw hw'
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * w ∈ s := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    apply hrs
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact ht.2
      _ < r := by rwa [one_mul]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => g (t * w)) (f' := fun t : ℝ => w / R (t * w)) (fun t ht => by
      have h1 := (hs _ (hseg t ht)).1
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
      have h3 := h1.comp t h2
      refine h3.congr_deriv ?_
      ring)
    (ContinuousOn.intervalIntegrable fun t ht => by
      have h1 := (hs _ (hseg t ht)).2
      have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) * w) t := by fun_prop
      have h3 := (h1.comp (f := fun t : ℝ => (t : ℂ) * w) h2).const_mul w
      refine (h3.congr (.of_forall fun u => ?_)).continuousWithinAt
      simp [div_eq_mul_inv])
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, g0, sub_zero] at hint
  simp only [hR, hP] at hint
  rw [hint, hw']

/-! ### Taylor expansions at `0` (page 93, (3)) -/

section Taylor

open Polynomial in
/-- The operator `p ↦ p''Q + p'H`: when `f' = g`, `g² = Q(f)`, `g' = H(f)`, it sends `p` to the
polynomial of `(p(f))''`. -/
noncomputable def stepPoly (Q H p : ℂ[X]) : ℂ[X] :=
  derivative (derivative p) * Q + derivative p * H

open Polynomial in
theorem iteratedDeriv_of_sq {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} {Q H : ℂ[X]}
    (hf : ∀ z ∈ U, HasDerivAt f (g z) z) (hg : ∀ z ∈ U, HasDerivAt g (H.eval (f z)) z)
    (hQ : ∀ z ∈ U, g z ^ 2 = Q.eval (f z)) (j : ℕ) : ∀ z ∈ U,
      iteratedDeriv (2 * j) f z = ((stepPoly Q H)^[j] X).eval (f z) ∧
      iteratedDeriv (2 * j + 1) f z =
        (derivative ((stepPoly Q H)^[j] X)).eval (f z) * g z := by
  have odd : ∀ (p : ℂ[X]) (n : ℕ), (∀ z ∈ U, iteratedDeriv n f z = p.eval (f z)) →
      ∀ z ∈ U, iteratedDeriv (n + 1) f z = (derivative p).eval (f z) * g z := by
    intro p n h z hz
    rw [iteratedDeriv_succ]
    have h1 := (p.hasDerivAt (f z)).comp z (hf z hz)
    exact (h1.congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hz] with u hu using h u hu)).deriv
  induction j with
  | zero =>
    have h0 : ∀ z ∈ U, iteratedDeriv (2 * 0) f z = ((stepPoly Q H)^[0] X).eval (f z) := by
      intro z _; simp
    exact fun z hz => ⟨h0 z hz, odd _ _ h0 z hz⟩
  | succ j ih =>
    have h0 : ∀ z ∈ U, iteratedDeriv (2 * (j + 1)) f z =
        ((stepPoly Q H)^[j + 1] X).eval (f z) := by
      intro z hz
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iteratedDeriv_succ,
        Function.iterate_succ_apply']
      set p := (stepPoly Q H)^[j] X
      have h1 := (((derivative p).hasDerivAt (f z)).comp z (hf z hz)).mul (hg z hz)
      rw [(h1.congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hz] with u hu using (ih u hu).2)).deriv]
      simp only [Function.comp_apply, stepPoly, eval_add, eval_mul]
      rw [← hQ z hz]
      ring
    exact fun z hz => ⟨h0 z hz, odd _ _ h0 z hz⟩

open Polynomial in
/-- The first iterates for `Q = (1 − X²)(1 − mX²)` (`sn`). -/
theorem step_sn (m : ℂ) (Q H : ℂ[X]) (hQ : Q = (1 - X ^ 2) * (1 - C m * X ^ 2))
    (hH : H = 2 * C m * X ^ 3 - (1 + C m) * X) :
    stepPoly Q H X = 2 * C m * X ^ 3 - (1 + C m) * X ∧
      stepPoly Q H (2 * C m * X ^ 3 - (1 + C m) * X) = 24 * C m ^ 2 * X ^ 5 -
        20 * C m * (C m + 1) * X ^ 3 + (C m ^ 2 + 14 * C m + 1) * X ∧
      stepPoly Q H (24 * C m ^ 2 * X ^ 5 - 20 * C m * (C m + 1) * X ^ 3 +
        (C m ^ 2 + 14 * C m + 1) * X) = 720 * C m ^ 3 * X ^ 7 -
          840 * C m ^ 2 * (C m + 1) * X ^ 5 +
          14 * C m * (13 * C m ^ 2 + 62 * C m + 13) * X ^ 3 -
          (C m + 1) * (C m ^ 2 + 134 * C m + 1) * X := by
  subst hQ hH
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [stepPoly, derivative_add, derivative_sub, derivative_mul, derivative_zero,
      derivative_X, derivative_C, derivative_ofNat, derivative_one, derivative_pow]
    push_cast [map_ofNat]
    ring

open Polynomial in
/-- The first iterates for `Q = (1 − X²)(1 − m + mX²)` (`cn`). -/
theorem step_cn (m : ℂ) (Q H : ℂ[X]) (hQ : Q = (1 - X ^ 2) * (1 - C m + C m * X ^ 2))
    (hH : H = -2 * C m * X ^ 3 + (2 * C m - 1) * X) :
    stepPoly Q H X = -2 * C m * X ^ 3 + (2 * C m - 1) * X ∧
      stepPoly Q H (-2 * C m * X ^ 3 + (2 * C m - 1) * X) = 24 * C m ^ 2 * X ^ 5 -
        20 * C m * (2 * C m - 1) * X ^ 3 + (16 * C m ^ 2 - 16 * C m + 1) * X ∧
      stepPoly Q H (24 * C m ^ 2 * X ^ 5 - 20 * C m * (2 * C m - 1) * X ^ 3 +
        (16 * C m ^ 2 - 16 * C m + 1) * X) = -720 * C m ^ 3 * X ^ 7 +
          840 * C m ^ 2 * (2 * C m - 1) * X ^ 5 -
          14 * C m * (88 * C m ^ 2 - 88 * C m + 13) * X ^ 3 +
          (2 * C m - 1) * (136 * C m ^ 2 - 136 * C m + 1) * X := by
  subst hQ hH
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [stepPoly, derivative_add, derivative_sub, derivative_mul, derivative_zero,
      derivative_X, derivative_C, derivative_ofNat, derivative_one, derivative_pow, derivative_neg]
    push_cast [map_ofNat]
    ring

open Polynomial in
/-- The first iterates for `Q = (1 − X²)(X² − (1 − m))` (`dn`). -/
theorem step_dn (m : ℂ) (Q H : ℂ[X]) (hQ : Q = (1 - X ^ 2) * (X ^ 2 - (1 - C m)))
    (hH : H = -2 * X ^ 3 + (2 - C m) * X) :
    stepPoly Q H X = -2 * X ^ 3 + (2 - C m) * X ∧
      stepPoly Q H (-2 * X ^ 3 + (2 - C m) * X) = 24 * X ^ 5 +
        20 * (C m - 2) * X ^ 3 + (C m ^ 2 - 16 * C m + 16) * X ∧
      stepPoly Q H (24 * X ^ 5 + 20 * (C m - 2) * X ^ 3 +
        (C m ^ 2 - 16 * C m + 16) * X) = -720 * X ^ 7 -
          840 * (C m - 2) * X ^ 5 -
          14 * (13 * C m ^ 2 - 88 * C m + 88) * X ^ 3 -
          (C m - 2) * (C m ^ 2 - 136 * C m + 136) * X := by
  subst hQ hH
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [stepPoly, derivative_add, derivative_sub, derivative_mul, derivative_zero,
      derivative_X, derivative_C, derivative_ofNat, derivative_one, derivative_pow, derivative_neg]
    push_cast [map_ofNat]
    ring

open Polynomial in
/-- **Page 93, (3)**: the Taylor coefficients of `sn` at `0` up to order 7, with
`α = ½(k + 1/k)`: the derivatives of orders `0, …, 7` are `0`, `1`, `0`, `−2αk`, `0`,
`4k²(α² + 3)`, `0`, `−8k³(α³ + 33α)`. -/
@[montpellier "62, 93"]
theorem p93_taylor_sn {L : PeriodPair} (h : IsLegendre L) (α : ℂ)
    (hα : α = (k₁ L + 1 / k₁ L) / 2) :
    (iteratedDeriv 0 (sn₁ L) 0 = 0 ∧ iteratedDeriv 2 (sn₁ L) 0 = 0 ∧
      iteratedDeriv 4 (sn₁ L) 0 = 0 ∧ iteratedDeriv 6 (sn₁ L) 0 = 0) ∧
    iteratedDeriv 1 (sn₁ L) 0 = 1 ∧ iteratedDeriv 3 (sn₁ L) 0 = -(2 * α * k₁ L) ∧
      iteratedDeriv 5 (sn₁ L) 0 = 4 * k₁ L ^ 2 * (α ^ 2 + 3) ∧
      iteratedDeriv 7 (sn₁ L) 0 = -(8 * k₁ L ^ 3 * (α ^ 3 + 33 * α)) := by
  have T := triple L
  have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  obtain ⟨s1, s2, s3⟩ := step_sn (k₁ L ^ 2) _ _ rfl rfl
  have key := iteratedDeriv_of_sq T.ha.isOpen_domain (f := sn₁ L)
    (g := fun z => cn₁ L z * dn₁ L z)
    (Q := (1 - X ^ 2) * (1 - C (k₁ L ^ 2) * X ^ 2))
    (H := 2 * C (k₁ L ^ 2) * X ^ 3 - (1 + C (k₁ L ^ 2)) * X)
    (fun z hz => (p69_derivatives h hz).1.1)
    (fun z hz => by
      obtain ⟨⟨-, h2, h3⟩, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      refine (h2.mul h3).congr_deriv ?_
      simp only [eval_sub, eval_mul, eval_add, eval_ofNat, eval_C, eval_pow, eval_X, eval_one]
      linear_combination -sn₁ L z * h5 - k₁ L ^ 2 * sn₁ L z * h4)
    (fun z hz => by
      obtain ⟨-, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      linear_combination dn₁ L z ^ 2 * h4 + (1 - sn₁ L z ^ 2) * h5)
  have h0 := T.ha.zero_mem_domain
  have v0 : sn₁ L 0 = 0 := snAt_zero _
  have v1 : cn₁ L 0 * dn₁ L 0 = 1 := by
    rw [(p71_cn₁_dn₁ L).2.2.1, (p71_cn₁_dn₁ L).2.2.2.1, one_mul]
  obtain ⟨a0, a1⟩ := key 0 0 h0
  obtain ⟨a2, a3⟩ := key 1 0 h0
  obtain ⟨a4, a5⟩ := key 2 0 h0
  obtain ⟨a6, a7⟩ := key 3 0 h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s1, s2, s3, v0, v1,
    mul_one] at a0 a1 a2 a3 a4 a5 a6 a7
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7
  refine ⟨⟨by simpa using v0, a2, a4, a6⟩, ?_, ?_, ?_, ?_⟩
  · simpa using a1
  · rw [a3, hα]; field_simp; ring
  · rw [a5, hα]; field_simp; ring
  · rw [a7, hα]; field_simp; ring

open Polynomial in
/-- **Page 93, (3)**: the Taylor coefficients of `cn` at `0` up to order 6: the derivatives of
even orders are `1`, `−1`, `1 + 4k²`, `−(1 + 44k² + 16k⁴)`, those of odd orders are `0`. -/
@[montpellier "62, 93"]
theorem p93_taylor_cn {L : PeriodPair} (h : IsLegendre L) :
    (iteratedDeriv 1 (cn₁ L) 0 = 0 ∧ iteratedDeriv 3 (cn₁ L) 0 = 0 ∧
      iteratedDeriv 5 (cn₁ L) 0 = 0) ∧
    iteratedDeriv 0 (cn₁ L) 0 = 1 ∧ iteratedDeriv 2 (cn₁ L) 0 = -1 ∧
      iteratedDeriv 4 (cn₁ L) 0 = 1 + 4 * k₁ L ^ 2 ∧
      iteratedDeriv 6 (cn₁ L) 0 = -(1 + 44 * k₁ L ^ 2 + 16 * k₁ L ^ 4) := by
  have T := triple L
  obtain ⟨s1, s2, s3⟩ := step_cn (k₁ L ^ 2) _ _ rfl rfl
  have key := iteratedDeriv_of_sq T.ha.isOpen_domain (f := cn₁ L)
    (g := fun z => -sn₁ L z * dn₁ L z)
    (Q := (1 - X ^ 2) * (1 - C (k₁ L ^ 2) + C (k₁ L ^ 2) * X ^ 2))
    (H := -2 * C (k₁ L ^ 2) * X ^ 3 + (2 * C (k₁ L ^ 2) - 1) * X)
    (fun z hz => (p69_derivatives h hz).1.2.1)
    (fun z hz => by
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      refine (h1.neg.mul h3).congr_deriv ?_
      simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_ofNat, eval_C, eval_pow, eval_X,
        eval_one, Pi.neg_apply]
      linear_combination -cn₁ L z * h5 + 2 * k₁ L ^ 2 * cn₁ L z * h4)
    (fun z hz => by
      obtain ⟨-, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_one]
      linear_combination sn₁ L z ^ 2 * h5 +
        (1 - k₁ L ^ 2 * sn₁ L z ^ 2 - k₁ L ^ 2 * (1 - cn₁ L z ^ 2)) * h4)
  have h0 := T.ha.zero_mem_domain
  have v0 : cn₁ L 0 = 1 := (p71_cn₁_dn₁ L).2.2.1
  have v1 : -sn₁ L 0 * dn₁ L 0 = 0 := by rw [show sn₁ L 0 = 0 from snAt_zero _]; ring
  obtain ⟨a0, a1⟩ := key 0 0 h0
  obtain ⟨a2, a3⟩ := key 1 0 h0
  obtain ⟨a4, a5⟩ := key 2 0 h0
  obtain ⟨a6, -⟩ := key 3 0 h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s1, s2, s3, v0, v1,
    mul_zero] at a0 a1 a2 a3 a4 a5 a6
  norm_num at a0 a1 a2 a3 a4 a5 a6
  refine ⟨⟨by simpa using a1, a3, a5⟩, by simpa using v0, ?_, ?_, ?_⟩
  · rw [a2]; ring
  · rw [a4]; ring
  · rw [a6]; ring

open Polynomial in
/-- **Page 93, (3)**: the Taylor coefficients of `dn` at `0` up to order 6: the derivatives of
even orders are `1`, `−k²`, `k²(4 + k²)`, `−k²(16 + 44k² + k⁴)`, those of odd orders are `0`. -/
@[montpellier "62, 93"]
theorem p93_taylor_dn {L : PeriodPair} (h : IsLegendre L) :
    (iteratedDeriv 1 (dn₁ L) 0 = 0 ∧ iteratedDeriv 3 (dn₁ L) 0 = 0 ∧
      iteratedDeriv 5 (dn₁ L) 0 = 0) ∧
    iteratedDeriv 0 (dn₁ L) 0 = 1 ∧ iteratedDeriv 2 (dn₁ L) 0 = -k₁ L ^ 2 ∧
      iteratedDeriv 4 (dn₁ L) 0 = k₁ L ^ 2 * (4 + k₁ L ^ 2) ∧
      iteratedDeriv 6 (dn₁ L) 0 = -(k₁ L ^ 2 * (16 + 44 * k₁ L ^ 2 + k₁ L ^ 4)) := by
  have T := triple L
  obtain ⟨s1, s2, s3⟩ := step_dn (k₁ L ^ 2) _ _ rfl rfl
  have key := iteratedDeriv_of_sq T.ha.isOpen_domain (f := dn₁ L)
    (g := fun z => -k₁ L ^ 2 * sn₁ L z * cn₁ L z)
    (Q := (1 - X ^ 2) * (X ^ 2 - (1 - C (k₁ L ^ 2))))
    (H := -2 * X ^ 3 + (2 - C (k₁ L ^ 2)) * X)
    (fun z hz => (p69_derivatives h hz).1.2.2)
    (fun z hz => by
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      refine ((h1.const_mul (-k₁ L ^ 2)).mul h2).congr_deriv ?_
      simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_ofNat, eval_C, eval_pow, eval_X]
      linear_combination -k₁ L ^ 2 * dn₁ L z * h4 + 2 * dn₁ L z * h5)
    (fun z hz => by
      obtain ⟨-, ⟨h4, h5, -⟩, -⟩ := p69_derivatives h hz
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      linear_combination k₁ L ^ 4 * sn₁ L z ^ 2 * h4 +
        (k₁ L ^ 2 - k₁ L ^ 2 * sn₁ L z ^ 2 + dn₁ L z ^ 2 - 1) * h5)
  have h0 := T.ha.zero_mem_domain
  have v0 : dn₁ L 0 = 1 := (p71_cn₁_dn₁ L).2.2.2.1
  have v1 : -k₁ L ^ 2 * sn₁ L 0 * cn₁ L 0 = 0 := by rw [show sn₁ L 0 = 0 from snAt_zero _]; ring
  obtain ⟨a0, a1⟩ := key 0 0 h0
  obtain ⟨a2, a3⟩ := key 1 0 h0
  obtain ⟨a4, a5⟩ := key 2 0 h0
  obtain ⟨a6, -⟩ := key 3 0 h0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s1, s2, s3, v0, v1,
    mul_zero] at a0 a1 a2 a3 a4 a5 a6
  norm_num at a0 a1 a2 a3 a4 a5 a6
  refine ⟨⟨by simpa using a1, a3, a5⟩, by simpa using v0, ?_, ?_, ?_⟩
  · rw [a2]; ring
  · rw [a4]; ring
  · rw [a6]; ring

end Taylor

/-! ### The degenerate cases `k = 0` and `k = 1` (page 93) -/

/-- **Page 93** (« Dégénérescence », `k = 0`): the solution of `Z'² = (1 − Z²)(1 − k²Z²)`,
`Z(0) = 0`, `Z'(0) = 1` is `sin` near `0`. No lattice has `k = 0` (`k₁ ≠ 0`), so the degenerate
`sn` is the solution of the equation of p. 65. -/
@[montpellier "62, 93"]
theorem p93_k_zero {Z : ℂ → ℂ} (hZ : AnalyticAt ℂ Z 0) (Z0 : Z 0 = 0) (Z1 : HasDerivAt Z 1 0)
    (hZP : ∀ᶠ z in 𝓝 0, deriv Z z ^ 2 = (1 - Z z ^ 2) * (1 - 0 ^ 2 * Z z ^ 2)) :
    Z =ᶠ[𝓝 0] Complex.sin :=
  eventuallyEq_of_sq_deriv (P := fun x => (1 - x ^ 2) * (1 - 0 ^ 2 * x ^ 2)) hZ
    (by fun_prop) Z0 Complex.sin_zero Z1 (by simpa using Complex.hasDerivAt_sin 0) hZP
    (.of_forall fun z => by
      rw [Complex.deriv_sin]
      linear_combination Complex.sin_sq_add_cos_sq z)

/-- **Page 93** (« Dégénérescence », `k = 1`): the solution of the same equation for `k = 1` is
`th` near `0`. -/
@[montpellier "62, 93"]
theorem p93_k_one {Z : ℂ → ℂ} (hZ : AnalyticAt ℂ Z 0) (Z0 : Z 0 = 0) (Z1 : HasDerivAt Z 1 0)
    (hZP : ∀ᶠ z in 𝓝 0, deriv Z z ^ 2 = (1 - Z z ^ 2) * (1 - 1 ^ 2 * Z z ^ 2)) :
    Z =ᶠ[𝓝 0] fun z => Complex.sinh z / Complex.cosh z := by
  have hc : ∀ z, Complex.cosh z ≠ 0 → HasDerivAt (fun z => Complex.sinh z / Complex.cosh z)
      (1 / Complex.cosh z ^ 2) z := fun z hz =>
    ((Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hz).congr_deriv (by
      congr 1
      linear_combination Complex.cosh_sq_sub_sinh_sq z)
  have h0 : Complex.cosh 0 ≠ 0 := by simp
  have hcont : Continuous Complex.cosh := Complex.continuous_cosh
  refine eventuallyEq_of_sq_deriv (P := fun x => (1 - x ^ 2) * (1 - 1 ^ 2 * x ^ 2)) hZ
    ?_ Z0 (by simp) Z1 (by simpa using hc 0 h0) hZP ?_
  · exact (Complex.differentiable_sinh.analyticAt 0).div
      (Complex.differentiable_cosh.analyticAt 0) h0
  · filter_upwards [hcont.continuousAt.eventually_ne h0] with z hz
    rw [(hc z hz).deriv]
    field_simp
    linear_combination (1 + (Complex.cosh z ^ 2 - Complex.sinh z ^ 2)) *
      (-Complex.cosh_sq_sub_sinh_sq z)

/-- **Page 93**, `k = 0` and `k = 1`, for `cn` and `dn`: a function continuous at `0`, with value
`1` there and square `1 − k²sn²`, is `cos` when the square is `1 − sin²`, and `1/ch` when it is
`1 − th²`: so `cn = cos` for `k = 0` and `cn = dn = 1/ch` for `k = 1` (the page writes
`dn = 1/th`, `Folder62Classical.p93_dn_page_false`). For `k = 0` the page's `dn = 1` is
`Folder62JacobiComplements.p93_degenerate_dn`. -/
@[montpellier "62, 93"]
theorem p93_degenerate_cn {f : ℂ → ℂ} (hf : ContinuousAt f 0) (f0 : f 0 = 1) :
    ((∀ᶠ z in 𝓝 0, f z ^ 2 + Complex.sin z ^ 2 = 1) → f =ᶠ[𝓝 0] Complex.cos) ∧
    ((∀ᶠ z in 𝓝 0, f z ^ 2 + (Complex.sinh z / Complex.cosh z) ^ 2 = 1) →
      f =ᶠ[𝓝 0] fun z => 1 / Complex.cosh z) := by
  have key : ∀ g : ℂ → ℂ, ContinuousAt g 0 → g 0 = 1 → (∀ᶠ z in 𝓝 0, f z ^ 2 = g z ^ 2) →
      f =ᶠ[𝓝 0] g := by
    intro g hg g0 h
    have hne := (hf.add hg).eventually_ne (y := 0) (by
      simp only [Pi.add_apply]; rw [f0, g0]; norm_num)
    filter_upwards [h, hne] with z h1 h2
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (f z - g z) * (f z + g z) = 0)).resolve_right h2)
    linear_combination h1
  have h0 : Complex.cosh 0 ≠ 0 := by simp
  refine ⟨fun h => key _ (by fun_prop) (by simp) ?_, fun h => key _ ?_ (by simp) ?_⟩
  · filter_upwards [h] with z hz
    linear_combination hz - Complex.sin_sq_add_cos_sq z
  · exact continuousAt_const.div Complex.continuous_cosh.continuousAt h0
  · filter_upwards [h, Complex.continuous_cosh.continuousAt.eventually_ne h0] with z hz hz0
    have h1 : (1 / Complex.cosh z) ^ 2 + (Complex.sinh z / Complex.cosh z) ^ 2 = 1 := by
      field_simp
      linear_combination -Complex.cosh_sq_sub_sinh_sq z
    linear_combination hz - h1

/-! ### Page 94: the shifts by `K`, `iK'`, `K''` -/

section Shifts

variable {L : PeriodPair}

/-- **Page 94**, the shifts by `2K`, `2iK'`, `2K''`, `K = ω₂`, `iK' = ω₁`, `K'' = −K − iK' = ω₃`
in the notation of pp. 65–72. -/
@[montpellier "62, 94"]
theorem p94_double_shifts (L : PeriodPair) (u : ℂ) :
    (sn₁ L (u + 2 * hω₂ L) = -sn₁ L u ∧ cn₁ L (u + 2 * hω₂ L) = -cn₁ L u ∧
      dn₁ L (u + 2 * hω₂ L) = dn₁ L u) ∧
    (sn₁ L (u + 2 * hω₁ L) = sn₁ L u ∧ cn₁ L (u + 2 * hω₁ L) = -cn₁ L u ∧
      dn₁ L (u + 2 * hω₁ L) = -dn₁ L u) ∧
    (sn₁ L (u + 2 * hω₃ L) = -sn₁ L u ∧ cn₁ L (u + 2 * hω₃ L) = cn₁ L u ∧
      dn₁ L (u + 2 * hω₃ L) = -dn₁ L u) := by
  obtain ⟨a1, a2, a3, -⟩ := p70_table L u
  obtain ⟨⟨-, b1, b2, b3, -⟩, -, c1, c3, c2, -⟩ := p71_table L u
  exact ⟨⟨a2, b2, c2⟩, ⟨a1, b1, c1⟩, a3, b3, c3⟩

/-- **Page 94**, the shifts by `K = ω₂`, `iK' = ω₁`, `K'' = ω₃` (`sn K = 1`, `Im(iK'/K) > 0`,
`k' = dn K`, so `k'² = 1 − k²`), at every `u` that is not a pole. The last formula,
`dn(u + K'') = −ik' sn u/cn u`, has the sign `−` where the page has `+`
(`p94_dn_shift_fails`). Lean's value of a quotient at a pole is `0` on both sides. The
page starts from `k`; here one starts from
a lattice with `e₂ − e₁ = 1`, whose `k` is `k₁`,
as in `p72_sn`. -/
@[montpellier "62, 94"]
theorem p94_shifts (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) (hτ : 0 < (L.ω₁ / L.ω₂).im)
    {k' : ℂ} (hk' : k' = dn₁ L (hω₂ L)) {u : ℂ} (hu : u + hω₁ L ∉ L.lattice) :
    k' ^ 2 = 1 - k₁ L ^ 2 ∧
    (sn₁ L (u + hω₂ L) = cn₁ L u / dn₁ L u ∧
      cn₁ L (u + hω₂ L) = -k' * (sn₁ L u / dn₁ L u) ∧
      dn₁ L (u + hω₂ L) = k' / dn₁ L u) ∧
    (sn₁ L (u + hω₁ L) = 1 / (k₁ L * sn₁ L u) ∧
      cn₁ L (u + hω₁ L) = -(I / k₁ L) * (dn₁ L u / sn₁ L u) ∧
      dn₁ L (u + hω₁ L) = -I * (cn₁ L u / sn₁ L u)) ∧
    (sn₁ L (u + hω₃ L) = -(1 / k₁ L) * (dn₁ L u / cn₁ L u) ∧
      cn₁ L (u + hω₃ L) = -(I * k') / (k₁ L * cn₁ L u) ∧
      dn₁ L (u + hω₃ L) = -(I * k') * (sn₁ L u / cn₁ L u)) := by
  have T := triple L
  have hk0 : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  have h1' : snAt L (hω₁ L) (hω₂ L) = 1 := h1
  have h3 := ((p67_values hL).2.2.2 h1).2.2.2
  have h3' : snAt L (hω₁ L) (hω₃ L) = -1 / k₁ L := h3
  have he : ℘[L] (hω₂ L) - ℘[L] (hω₁ L) = 1 := hL
  have he' : ℘[L] (hω₃ L) - ℘[L] (hω₁ L) = k₁ L ^ 2 := hL.k_sq
  have hb : hω₂ L + hω₁ L ∉ L.lattice := by rw [add_comm]; exact T.add_notMem
  have hd : cnAt L (hω₁ L) (hω₃ L) (hω₂ L) = k' := hk'.symm
  have r1 := T.resAt_eq
  have r2 := T.swap.resAt_eq
  rw [T.epsAt_swap, epsAt_eq_neg_I L hτ, h3'] at r2
  rw [epsAt_eq_neg_I L hτ, h1'] at r1
  have hv : cnAt L (hω₁ L) (hω₂ L) (hω₃ L) = -(I * k') / k₁ L := by
    have h4 := T.cnAt_add_left hb
    rw [show hω₂ L + hω₁ L = -hω₃ L by linear_combination T.sum, cnAt_neg T.ha T.hb, h1', hd,
      r1, div_one, mul_one] at h4
    rw [h4]
    change _ / k₁ L * _ = _
    ring
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨T.ha.snAt_add_self u, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hk', ((p68_cn_dn hL).1 _ hb).2.1, h1]; ring
  · exact (T.snAt_add hu).trans (by rw [h1', one_mul]; rfl)
  · refine (T.cnAt_add_right hu).trans ?_
    rw [he, h1', hd]
    change _ * (sn₁ L u / dn₁ L u) = _
    ring
  · exact (T.cnAt_add_third hu).trans (by rw [hd]; rfl)
  · refine (T.cnAt_add_left hu).trans ?_
    rw [r1]
    change -I / (k₁ L * 1) * (dn₁ L u / sn₁ L u) = _
    ring
  · refine (T.swap.cnAt_add_left hu).trans ?_
    rw [r2]
    change - -I / (k₁ L * (-1 / k₁ L)) * (cn₁ L u / sn₁ L u) = _
    field_simp
  · refine (T.swap.snAt_add hu).trans ?_
    rw [h3']
    change -1 / k₁ L * (dn₁ L u / cn₁ L u) = _
    ring
  · refine (T.swap.cnAt_add_third hu).trans ?_
    rw [hv]
    change -(I * k') / k₁ L / cn₁ L u = _
    rw [div_div]
  · refine (T.swap.cnAt_add_right hu).trans ?_
    rw [he', h3', hv]
    change _ * (sn₁ L u / cn₁ L u) = _
    field_simp

/-- **Page 94**, last formula of the table of the shifts, as read:
« `dn(u + K'') = ik' sn u/cn u` » (the numerator is overwritten; the facsimile shows no sign `−`
before `ik'`, while the neighbouring formulas have one). Under the hypotheses of the
table (`p94_shifts`) it fails: the sign is `−`. With the page's own formulas,
`dn(u + K'') = dn((u − K) − iK')` gives `−ik' sn u/cn u`. -/
@[montpellier "62, 94"]
theorem p94_dn_shift_fails (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1)
    (hτ : 0 < (L.ω₁ / L.ω₂).im) : ¬ ∀ u, u + hω₁ L ∉ L.lattice →
      dn₁ L (u + hω₃ L) = I * dn₁ L (hω₂ L) * (sn₁ L u / cn₁ L u) := by
  have T := triple L
  intro h
  -- a point near `0` where neither side vanishes
  have hsn : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with u hu hu0 hl using hu ⟨hl, hu0⟩
  have hcn := ((analyticAt_cn L).continuousAt.eventually_ne (y := 0) (by
    rw [(p71_cn₁_dn₁ L).2.2.1]; exact one_ne_zero)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hdom := nhdsWithin_le_nhds (s := {0}ᶜ) (T.ha.isOpen_domain.mem_nhds T.ha.zero_mem_domain)
  obtain ⟨u, h2, h3, h4⟩ := (hsn.and (hcn.and hdom)).exists
  have h5 := (p94_shifts hL h1 hτ rfl h4).2.2.2.2.2
  rw [h u h4] at h5
  have hs : sn₁ L u ≠ 0 := div_ne_zero (weierstrassSigma_ne_zero L h2)
    fun h => h4 (T.ha.sigmaAt_eq_zero_iff.1 h)
  have hd : dn₁ L (hω₂ L) ≠ 0 := by
    intro h6
    have hb : hω₂ L + hω₁ L ∉ L.lattice := by rw [add_comm]; exact T.add_notMem
    have h7 : sigmaAt L (hω₃ L) (hω₂ L) = 0 :=
      (div_eq_zero_iff.1 h6).resolve_right fun h => hb (T.ha.sigmaAt_eq_zero_iff.1 h)
    exact T.rot.add_notMem (T.hc.sigmaAt_eq_zero_iff.1 h7)
  have h8 : 2 * (I * dn₁ L (hω₂ L) * (sn₁ L u / cn₁ L u)) = 0 := by linear_combination h5
  simp [I_ne_zero, hd, hs, h3] at h8

/-- **Page 94**, the table of the values at `0`, `K`, `2K`, `3K`, `iK'`, `2iK'`, `3iK'`, `K''`,
`2K''`, `3K''`, for `sn K = 1`, `Im(iK'/K) > 0`, `k' = dn K`; for `sn`, the values `∞` at `iK'` and
`3iK'` are points where it is not differentiable. For the poles of the three functions there, see
`Folder62JacobiComplements.p94_poles`. The page starts from `k`; here one starts
from a lattice with `e₂ − e₁ = 1`, whose `k` is `k₁`, as in `p72_sn`. -/
@[montpellier "62, 94"]
theorem p94_values (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) (hτ : 0 < (L.ω₁ / L.ω₂).im)
    {k' : ℂ} (hk' : k' = dn₁ L (hω₂ L)) :
    (sn₁ L 0 = 0 ∧ sn₁ L (hω₂ L) = 1 ∧ sn₁ L (2 * hω₂ L) = 0 ∧ sn₁ L (3 * hω₂ L) = -1 ∧
      sn₁ L (2 * hω₁ L) = 0 ∧ sn₁ L (hω₃ L) = -1 / k₁ L ∧ sn₁ L (2 * hω₃ L) = 0 ∧
      sn₁ L (3 * hω₃ L) = 1 / k₁ L) ∧
    (cn₁ L 0 = 1 ∧ cn₁ L (hω₂ L) = 0 ∧ cn₁ L (2 * hω₂ L) = -1 ∧ cn₁ L (3 * hω₂ L) = 0 ∧
      cn₁ L (2 * hω₁ L) = -1 ∧ cn₁ L (hω₃ L) = -I * (k' / k₁ L) ∧ cn₁ L (2 * hω₃ L) = 1 ∧
      cn₁ L (3 * hω₃ L) = -I * (k' / k₁ L)) ∧
    (dn₁ L 0 = 1 ∧ dn₁ L (hω₂ L) = k' ∧ dn₁ L (2 * hω₂ L) = 1 ∧ dn₁ L (3 * hω₂ L) = k' ∧
      dn₁ L (2 * hω₁ L) = -1 ∧ dn₁ L (hω₃ L) = 0 ∧ dn₁ L (2 * hω₃ L) = -1 ∧
      dn₁ L (3 * hω₃ L) = 0) ∧
    (¬ DifferentiableAt ℂ (sn₁ L) (hω₁ L) ∧ ¬ DifferentiableAt ℂ (sn₁ L) (3 * hω₁ L)) := by
  have T := triple L
  have s0 : sn₁ L 0 = 0 := snAt_zero _
  have c0 := (p71_cn₁_dn₁ L).2.2.1
  have d0 := (p71_cn₁_dn₁ L).2.2.2.1
  have z0 := T.ha.zero_mem_domain
  have hD := p94_double_shifts L
  obtain ⟨-, ⟨-, x1, -⟩, -, x2, x3, x4⟩ := p94_shifts hL h1 hτ hk' z0
  rw [s0, zero_div, mul_zero, zero_add] at x1 x4
  rw [d0, c0, div_one, mul_one, zero_add] at x2
  rw [c0, mul_one, zero_add] at x3
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := hD 0
  rw [zero_add] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hD (hω₂ L)
  obtain ⟨-, -, b7, b8, b9⟩ := hD (hω₃ L)
  rw [show hω₂ L + 2 * hω₂ L = 3 * hω₂ L by ring] at b1 b2 b3
  rw [show hω₃ L + 2 * hω₃ L = 3 * hω₃ L by ring] at b7 b8 b9
  have hp := (p70_zeros_poles L).2.1
  refine ⟨⟨s0, h1, by rw [a1, s0, neg_zero], by rw [b1, h1], by rw [a4, s0],
    by rw [x2]; ring, by rw [a7, s0, neg_zero], by rw [b7, x2, neg_neg]⟩,
    ⟨c0, x1, by rw [a2, c0], by rw [b2, x1, neg_zero], by rw [a5, c0], by rw [x3]; ring,
      by rw [a8, c0], by rw [b8, x3]; ring⟩,
    ⟨d0, hk'.symm, by rw [a3, d0], by rw [b3, hk'], by rw [a6, d0], x4, by rw [a9, d0],
      by rw [b9, x4, neg_zero]⟩, ?_, ?_⟩
  · exact (hp _).2 ⟨0, 0, by simp⟩
  · exact (hp _).2 ⟨1, 0, by push_cast; ring⟩

end Shifts

/-! ### The addition formulas (page 96) -/

section Addition

variable {L : PeriodPair}

/-- The three addition formulas in product form, for `u`, `v` and `u + v` not poles. Put
`c = u + v`; for `z` near `0`, the quotient `N(z, c − z)/D(z, c − z)` has derivative `0`, so it is
its value at `0`, `sn c` (`cn c`, `dn c`); then `N − D·sn c` vanishes near `0`, hence off the
poles of `sn z` and `sn(c − z)`, whose complement is connected. -/
theorem addition_aux (h : IsLegendre L) {N : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ} {f : ℂ → ℂ}
    (hN0 : ∀ z, N 0 1 1 (sn₁ L z) (cn₁ L z) (dn₁ L z) = f z)
    {c : ℂ} (hc : c + hω₁ L ∉ L.lattice)
    (hd : ∀ z, z + hω₁ L ∉ L.lattice → c - z + hω₁ L ∉ L.lattice →
      ∃ N', HasDerivAt (fun z => N (sn₁ L z) (cn₁ L z) (dn₁ L z) (sn₁ L (c - z)) (cn₁ L (c - z))
        (dn₁ L (c - z))) N' z ∧
        N' * (1 - k₁ L ^ 2 * sn₁ L z ^ 2 * sn₁ L (c - z) ^ 2) -
          N (sn₁ L z) (cn₁ L z) (dn₁ L z) (sn₁ L (c - z)) (cn₁ L (c - z)) (dn₁ L (c - z)) *
          (2 * k₁ L ^ 2 * sn₁ L z * sn₁ L (c - z) * (cn₁ L (c - z) * dn₁ L (c - z) * sn₁ L z -
            cn₁ L z * dn₁ L z * sn₁ L (c - z))) = 0)
    {u : ℂ} (hu : u + hω₁ L ∉ L.lattice) (hv : c - u + hω₁ L ∉ L.lattice) :
    (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L (c - u) ^ 2) * f c =
      N (sn₁ L u) (cn₁ L u) (dn₁ L u) (sn₁ L (c - u)) (cn₁ L (c - u)) (dn₁ L (c - u)) := by
  have T := triple L
  set U : Set ℂ := {z | z + hω₁ L ∉ L.lattice} ∩ {z | c - z + hω₁ L ∉ L.lattice} with hU
  have hUo : IsOpen U := T.ha.isOpen_domain.inter
    (T.ha.isOpen_domain.preimage (continuous_const.sub continuous_id))
  have hUc : IsPreconnected U := by
    have hcl : (L.lattice : Set ℂ).Countable :=
      countable_of_Lindelof_of_discrete (X := L.lattice)
    have h1 : U = (((fun z => z - hω₁ L) '' (L.lattice : Set ℂ)) ∪
        ((fun z => c + hω₁ L - z) '' (L.lattice : Set ℂ)))ᶜ := by
      ext z
      simp only [hU, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
        Set.mem_image, not_or, not_exists, not_and]
      refine and_congr ⟨fun h1 x hx h2 => h1 ?_, fun h1 h2 => h1 _ h2 (by ring)⟩
        ⟨fun h1 x hx h2 => h1 ?_, fun h1 h2 => h1 _ h2 (by ring)⟩
      · rw [← h2, sub_add_cancel]; exact hx
      · rw [← h2, show c - (c + hω₁ L - x) + hω₁ L = x by ring]; exact hx
    rw [h1]
    exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      ((hcl.image _).union (hcl.image _))).2
  have h0U : (0 : ℂ) ∈ U := ⟨T.ha.zero_mem_domain, by simpa using hc⟩
  set M : ℂ → ℂ := fun z => N (sn₁ L z) (cn₁ L z) (dn₁ L z) (sn₁ L (c - z)) (cn₁ L (c - z))
    (dn₁ L (c - z)) with hM
  set D : ℂ → ℂ := fun z => 1 - k₁ L ^ 2 * sn₁ L z ^ 2 * sn₁ L (c - z) ^ 2 with hD
  have hsn0 : sn₁ L 0 = 0 := snAt_zero _
  have hM0 : M 0 = f c := by
    simp only [hM, sub_zero, hsn0, (p71_cn₁_dn₁ L).2.2.1, (p71_cn₁_dn₁ L).2.2.2.1, hN0]
  have hD0 : D 0 = 1 := by simp [hD, hsn0]
  have hDd : ∀ z ∈ U, HasDerivAt D (2 * k₁ L ^ 2 * sn₁ L z * sn₁ L (c - z) *
      (cn₁ L (c - z) * dn₁ L (c - z) * sn₁ L z - cn₁ L z * dn₁ L z * sn₁ L (c - z))) z := by
    intro z hz
    have h1 := (p69_derivatives h hz.1).1.1
    have h2 := (p69_derivatives h hz.2).1.1.comp z ((hasDerivAt_id z).const_sub c)
    have h3 := (((h1.pow 2).const_mul (k₁ L ^ 2)).mul (h2.pow 2)).const_sub 1
    refine h3.congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply]
    push_cast
    ring
  have hMd : ∀ z ∈ U, DifferentiableAt ℂ M z := fun z hz =>
    (hd z hz.1 hz.2).choose_spec.1.differentiableAt
  -- near `0` the quotient is constant
  have hev : ∀ᶠ z in 𝓝 0, D z * f c - M z = 0 := by
    have h1 : ∀ᶠ z in 𝓝 0, z ∈ U ∧ D z ≠ 0 :=
      (show ∀ᶠ z in 𝓝 0, z ∈ U from hUo.mem_nhds h0U).and
        ((hDd 0 h0U).continuousAt.eventually_ne (by
        rw [hD0]; exact one_ne_zero))
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h2 : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun z => M z / D z) 0 z := by
      intro z hz
      obtain ⟨hzU, hzD⟩ := hrs z hz
      obtain ⟨N', h3, h4⟩ := hd z hzU.1 hzU.2
      refine (h3.div (hDd z hzU) hzD).congr_deriv ?_
      rw [div_eq_zero_iff]
      exact Or.inl h4
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have h3 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw => (h2 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (h2 w hw).deriv) hz (Metric.mem_ball_self hr)
    simp only [hM0, hD0, div_one] at h3
    rw [div_eq_iff (hrs z hz).2] at h3
    rw [h3]; ring
  have han : AnalyticOnNhd ℂ (fun z => D z * f c - M z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (((hDd z hz).differentiableAt.mul_const _).sub
      (hMd z hz)).differentiableWithinAt) hUo
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0U hev
    (show u ∈ U from ⟨hu, hv⟩)
  exact sub_eq_zero.1 this

/-- **Page 96**, « Formules d'addition », multiplied by the denominator
`1 − k²sn²u sn²v`: for a lattice with `e₂ − e₁ = 1`, `k = k₁`, and `u`, `v`, `u + v` not
poles. The page starts from `k`, not from the lattice; see `p72_sn`. -/
@[montpellier "62, 96"]
theorem p96_addition_mul (h : IsLegendre L) {u v : ℂ} (hu : u + hω₁ L ∉ L.lattice)
    (hv : v + hω₁ L ∉ L.lattice) (huv : u + v + hω₁ L ∉ L.lattice) :
    (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) * sn₁ L (u + v) =
        sn₁ L u * cn₁ L v * dn₁ L v + sn₁ L v * cn₁ L u * dn₁ L u ∧
      (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) * cn₁ L (u + v) =
        cn₁ L u * cn₁ L v - sn₁ L u * sn₁ L v * dn₁ L u * dn₁ L v ∧
      (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) * dn₁ L (u + v) =
        dn₁ L u * dn₁ L v - k₁ L ^ 2 * sn₁ L u * sn₁ L v * cn₁ L u * cn₁ L v := by
  have hv' : u + v - u + hω₁ L ∉ L.lattice := by rwa [add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · have := addition_aux h (f := sn₁ L) (c := u + v)
      (N := fun s₁ c₁ d₁ s₂ c₂ d₂ => s₁ * c₂ * d₂ + s₂ * c₁ * d₁) (fun z => by ring) huv
      (fun z hz hz' => ?_) hu hv'
    · simpa only [add_sub_cancel_left] using this
    · obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, -⟩, -⟩ := p69_derivatives h hz
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, -⟩, -⟩ := p69_derivatives h hz'
      have hc := (hasDerivAt_id z).const_sub (u + v)
      refine ⟨_, ((a1.mul (b2.comp z hc)).mul (b3.comp z hc)).add
        (((b1.comp z hc).mul a2).mul a3), ?_⟩
      simp only [Function.comp_apply, Pi.mul_apply]
      generalize sn₁ L z = s₁, cn₁ L z = c₁, dn₁ L z = d₁, sn₁ L (u + v - z) = s₂,
        cn₁ L (u + v - z) = c₂, dn₁ L (u + v - z) = d₂ at a4 a5 b4 b5 ⊢
      generalize k₁ L = k at a5 b5 ⊢
      linear_combination
        (k ^ 2 * s₁ * s₂ * (2 * d₁ ^ 2 * s₂ ^ 2 + k ^ 2 * s₁ ^ 2 * s₂ ^ 2 - 1)) * a4 -
        s₁ * s₂ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 - 2 * k ^ 2 * s₂ ^ 2 + 1) * a5 -
        k ^ 2 * s₁ * s₂ * (2 * d₂ ^ 2 * s₁ ^ 2 + k ^ 2 * s₁ ^ 2 * s₂ ^ 2 - 1) * b4 +
        s₁ * s₂ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 - 2 * k ^ 2 * s₁ ^ 2 + 1) * b5
  · have := addition_aux h (f := cn₁ L) (c := u + v)
      (N := fun s₁ c₁ d₁ s₂ c₂ d₂ => c₁ * c₂ - s₁ * s₂ * d₁ * d₂) (fun z => by ring) huv
      (fun z hz hz' => ?_) hu hv'
    · simpa only [add_sub_cancel_left] using this
    · obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, -⟩, -⟩ := p69_derivatives h hz
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, -⟩, -⟩ := p69_derivatives h hz'
      have hc := (hasDerivAt_id z).const_sub (u + v)
      refine ⟨_, (a2.mul (b2.comp z hc)).sub
        (((a1.mul (b1.comp z hc)).mul a3).mul (b3.comp z hc)), ?_⟩
      simp only [Function.comp_apply, Pi.mul_apply]
      generalize sn₁ L z = s₁, cn₁ L z = c₁, dn₁ L z = d₁, sn₁ L (u + v - z) = s₂,
        cn₁ L (u + v - z) = c₂, dn₁ L (u + v - z) = d₂ at a4 a5 b4 b5 ⊢
      generalize k₁ L = k at a5 b5 ⊢
      linear_combination (2 * c₂ * d₁ * k ^ 2 * s₁ * s₂ ^ 2) * a4 -
        c₁ * d₂ * s₂ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 1) * a5 -
        2 * c₁ * d₂ * k ^ 2 * s₁ ^ 2 * s₂ * b4 +
        c₂ * d₁ * s₁ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 1) * b5
  · have := addition_aux h (f := dn₁ L) (c := u + v)
      (N := fun s₁ c₁ d₁ s₂ c₂ d₂ => d₁ * d₂ - k₁ L ^ 2 * s₁ * s₂ * c₁ * c₂)
      (fun z => by ring) huv (fun z hz hz' => ?_) hu hv'
    · simpa only [add_sub_cancel_left] using this
    · obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, -⟩, -⟩ := p69_derivatives h hz
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, -⟩, -⟩ := p69_derivatives h hz'
      have hc := (hasDerivAt_id z).const_sub (u + v)
      refine ⟨_, (a3.mul (b3.comp z hc)).sub
        ((((a1.const_mul (k₁ L ^ 2)).mul (b1.comp z hc)).mul a2).mul (b2.comp z hc)), ?_⟩
      simp only [Function.comp_apply, Pi.mul_apply]
      generalize sn₁ L z = s₁, cn₁ L z = c₁, dn₁ L z = d₁, sn₁ L (u + v - z) = s₂,
        cn₁ L (u + v - z) = c₂, dn₁ L (u + v - z) = d₂ at a4 a5 b4 b5 ⊢
      generalize k₁ L = k at a5 b5 ⊢
      linear_combination (-c₂ * d₁ * k ^ 2 * s₂ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 1)) * a4 +
        2 * c₁ * d₂ * k ^ 2 * s₁ * s₂ ^ 2 * a5 +
        c₁ * d₂ * k ^ 2 * s₁ * (k ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 1) * b4 -
        2 * c₂ * d₁ * k ^ 2 * s₁ ^ 2 * s₂ * b5

/-- **Page 96**, « Formules d'addition »: `sn(u + v)`, `cn(u + v)`, `dn(u + v)`, for `u`, `v`,
`u + v` not poles and `1 − k²sn²u sn²v ≠ 0` (the page leaves both conditions out; where the
denominator vanishes the numerators vanish too, `p96_addition_mul`). The page starts from `k`; here
one starts from a lattice with `e₂ − e₁ = 1`, whose `k` is `k₁`, as in `p72_sn`. -/
@[montpellier "62, 96"]
theorem p96_addition (h : IsLegendre L) {u v : ℂ} (hu : u + hω₁ L ∉ L.lattice)
    (hv : v + hω₁ L ∉ L.lattice) (huv : u + v + hω₁ L ∉ L.lattice)
    (hD : 1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2 ≠ 0) :
    sn₁ L (u + v) = (sn₁ L u * cn₁ L v * dn₁ L v + sn₁ L v * cn₁ L u * dn₁ L u) /
        (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) ∧
      cn₁ L (u + v) = (cn₁ L u * cn₁ L v - sn₁ L u * sn₁ L v * dn₁ L u * dn₁ L v) /
        (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) ∧
      dn₁ L (u + v) = (dn₁ L u * dn₁ L v - k₁ L ^ 2 * sn₁ L u * sn₁ L v * cn₁ L u * cn₁ L v) /
        (1 - k₁ L ^ 2 * sn₁ L u ^ 2 * sn₁ L v ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := p96_addition_mul h hu hv huv
  exact ⟨eq_div_of_mul_eq hD (by rw [mul_comm, h1]), eq_div_of_mul_eq hD (by rw [mul_comm, h2]),
    eq_div_of_mul_eq hD (by rw [mul_comm, h3])⟩

end Addition

/-! ### Weierstrass and Legendre (page 95) -/

/-- **Page 95**: for any lattice, `M² = e₁ − e₂`: the lattice `M·Λ`, with `iK' = Mω₂`,
`K = Mω₁`, is normalised (`e₂ − e₁ = 1` in the notation of p. 72, where the first half-period is
the pole), its `k` has `k² = (e₃ − e₂)/(e₁ − e₂)`, and `sn(u|k) = Mσ(u/M)/σ₂(u/M)`,
`cn(u|k) = σ₁(u/M)/σ₂(u/M)`, `dn(u|k) = σ₃(u/M)/σ₂(u/M)` (the index of this last denominator is
hard to read), `℘u = e₂ + M²/sn²(Mu)` off the periods, `sn²K = 1`, and with `k'² = 1 − k²`,
`3e₁ = (1 + k'²)M²`, `3e₂ = (−2 + k'²)M²` (first term overwritten on the page),
`3e₃ = (1 − 2k'²)M²`. The page supposes `ω₁` real and `ω₂` purely imaginary; the formulas do not
need it. In particular every lattice is homothetic to a normalised one. -/
@[montpellier "62, 95"]
theorem p95_weierstrass_legendre (L : PeriodPair) {M : ℂ} (hM : M ^ 2 = e₁ L - e₂ L) :
    ∃ L' : PeriodPair, hω₁ L' = M * hω₂ L ∧ hω₂ L' = M * hω₁ L ∧ hω₃ L' = M * hω₃ L ∧
      IsScaled M L L' ∧ IsLegendre L' ∧ k₁ L' ^ 2 = (e₃ L - e₂ L) / (e₁ L - e₂ L) ∧
      (∀ u, sn₁ L' u = M * (weierstrassSigma L (u / M) / sigmaAt L (hω₂ L) (u / M)) ∧
        cn₁ L' u = sigmaAt L (hω₁ L) (u / M) / sigmaAt L (hω₂ L) (u / M) ∧
        dn₁ L' u = sigmaAt L (hω₃ L) (u / M) / sigmaAt L (hω₂ L) (u / M)) ∧
      (∀ u ∉ L.lattice, ℘[L] u = e₂ L + M ^ 2 / sn₁ L' (M * u) ^ 2) ∧
      sn₁ L' (M * hω₁ L) ^ 2 = 1 ∧
      ∀ k'2 : ℂ, k'2 = 1 - k₁ L' ^ 2 → 3 * e₁ L = (1 + k'2) * M ^ 2 ∧
        3 * e₂ L = (-2 + k'2) * M ^ 2 ∧ 3 * e₃ L = (1 - 2 * k'2) * M ^ 2 := by
  have T := triple L
  have hne : e₁ L - e₂ L ≠ 0 := sub_ne_zero.2 fun h => T.e_ne (by
    rw [show ℘[L] (hω₂ L) = ℘[L] (hω₁ L) from h.symm, sub_self])
  have hM0 : M ≠ 0 := by rintro rfl; exact hne (by rw [← hM]; ring)
  let L' : PeriodPair := swapPair L M M (Or.inl rfl) hM0
  have hs : IsScaled M L L' := isScaled_swap (Or.inl rfl) hM0 rfl rfl
  have w1 : hω₁ L' = M * hω₂ L := by rw [hω₁, hω₂]; exact mul_div_assoc _ _ _
  have w2 : hω₂ L' = M * hω₁ L := by rw [hω₁, hω₂]; exact mul_div_assoc _ _ _
  have w3 : hω₃ L' = M * hω₃ L := by
    rw [hω₃, hω₃, show L'.ω₁ = M * L.ω₂ from rfl, show L'.ω₂ = M * L.ω₁ from rfl]; ring
  have p1 : e₁ L' = M⁻¹ ^ 2 * e₂ L := by
    rw [e₁, w1, weierstrassP_scale hM0 hs T.hb.notMem, e₂]
  have p2 : e₂ L' = M⁻¹ ^ 2 * e₁ L := by
    rw [e₂, w2, weierstrassP_scale hM0 hs T.ha.notMem, e₁]
  have p3 : e₃ L' = M⁻¹ ^ 2 * e₃ L := by
    rw [e₃, w3, weierstrassP_scale hM0 hs T.hc.notMem, e₃]
  have hleg : IsLegendre L' := by
    rw [IsLegendre, p1, p2, ← mul_sub, ← hM, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hM0)]
  have hk : k₁ L' ^ 2 = (e₃ L - e₂ L) / (e₁ L - e₂ L) := by
    rw [← hleg.k_sq, p1, p3, ← hM]; field_simp
  have hf : ∀ u, sn₁ L' u = M * (weierstrassSigma L (u / M) / sigmaAt L (hω₂ L) (u / M)) ∧
        cn₁ L' u = sigmaAt L (hω₁ L) (u / M) / sigmaAt L (hω₂ L) (u / M) ∧
        dn₁ L' u = sigmaAt L (hω₃ L) (u / M) / sigmaAt L (hω₂ L) (u / M) := by
    intro u
    obtain ⟨z, rfl⟩ : ∃ z, u = M * z := ⟨u / M, by field_simp⟩
    rw [mul_div_cancel_left₀ _ hM0, sn₁, cn₁, dn₁, w1, w2, w3, snAt_scale hM0 hs,
      cnAt_scale hM0 hs, cnAt_scale hM0 hs]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨L', w1, w2, w3, hs, hleg, hk, hf, fun u hu => ?_, ?_, fun k'2 hk' => ?_⟩
  · have h1 := (p72_sn hleg).2.2.2.2.1 (M * u) (fun h => hu ((hs u).1 h))
    rw [h1, p1, weierstrassP_scale hM0 hs hu]
    field_simp
    ring
  · rw [← w2]; exact (p67_values hleg).1
  · have h1 : e₁ L + e₂ L + e₃ L = 0 := T.e_sum.1
    have h2 : k₁ L' ^ 2 * M ^ 2 = e₃ L - e₂ L := by rw [hk, hM, div_mul_cancel₀ _ hne]
    subst hk'
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 + h2 - 2 * hM
    · linear_combination h1 + h2 + hM
    · linear_combination h1 - 2 * h2 + hM

/-! ### The imaginary transformation (page 94) -/

/-- `σ_w` depends on the half-period `w` modulo the lattice only. -/
theorem sigmaAt_add_period {L : PeriodPair} {w a : ℂ} (hw : IsHalf L w) (ha : IsHalf L a)
    (z : ℂ) : sigmaAt L (w + 2 * a) z = sigmaAt L w z := by
  have h1 : weierstrassZeta L (w + 2 * a) = weierstrassZeta L w + 2 * weierstrassZeta L a := by
    rw [weierstrassZeta_add L ha.two_mem hw.notMem, ha.quasiPeriod]
  have h2 := hw.sigma_ne_zero
  have h3 := Complex.exp_ne_zero (2 * weierstrassZeta L a * (w + a))
  rw [sigmaAt_eq, sigmaAt_eq, h1, ← add_assoc, ha.sigma_add, ha.sigma_add,
    div_eq_div_iff (mul_ne_zero (neg_ne_zero.2 h3) h2) h2]
  have e : exp (2 * weierstrassZeta L a * (z + w + a)) *
      exp (-(weierstrassZeta L w + 2 * weierstrassZeta L a) * z) =
      exp (2 * weierstrassZeta L a * (w + a)) * exp (-weierstrassZeta L w * z) := by
    rw [← exp_add, ← exp_add]; ring_nf
  linear_combination -weierstrassSigma L (z + w) * weierstrassSigma L w * e

/-- `sn` for the pole `b` at the half-period `a`: the quotient by `sn_a(b)` is `ε`. -/
theorem IsTriple.snAt_div_snAt {L : PeriodPair} {a b c : ℂ} (T : IsTriple L a b c) :
    snAt L a b = epsAt L a b c * snAt L b a := by
  have T' : IsTriple L b a c := T.rot.swap
  rw [T.snAt_eq, T'.snAt_eq, T.epsAt_eq, sub_eq_add_neg, exp_add, exp_neg]
  have := Complex.exp_ne_zero (weierstrassZeta L b * a)
  field_simp

/-- **Page 94**, the imaginary transformation: for the lattice `Λ` of `k` with `sn K = 1`,
`Im(iK'/K) > 0`, the lattice `iΛ`, with `iK'₁ = iK` and `K₁ = K' = −i·(iK')`, is normalised, has
`k₁² = k'² = 1 − k²`, `sn K₁ = 1` and the same orientation, and
`sn(iu|k) = i sn(u|k')/cn(u|k')`, `cn(iu|k) = 1/cn(u|k')`, `dn(iu|k) = dn(u|k')/cn(u|k')` for `u`
not a pole of `sn(·|k')`. The page starts from `k` and `k'`; here one starts from a lattice with
`e₂ − e₁ = 1`, whose `k` is `k₁`, as in `p72_sn`, and the lattice of `k'` is built from it. -/
@[montpellier "62, 94"]
theorem p94_imaginary {L : PeriodPair} (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1)
    (hτ : 0 < (L.ω₁ / L.ω₂).im) :
    ∃ L' : PeriodPair, hω₁ L' = I * hω₂ L ∧ hω₂ L' = -I * hω₁ L ∧ IsLegendre L' ∧
      k₁ L' ^ 2 = 1 - k₁ L ^ 2 ∧ sn₁ L' (hω₂ L') = 1 ∧ 0 < (L'.ω₁ / L'.ω₂).im ∧
      ∀ u, u + hω₁ L' ∉ L'.lattice → sn₁ L (I * u) = I * (sn₁ L' u / cn₁ L' u) ∧
        cn₁ L (I * u) = 1 / cn₁ L' u ∧ dn₁ L (I * u) = dn₁ L' u / cn₁ L' u := by
  have T := triple L
  have hI : -I ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hII : I = - -I := (neg_neg I).symm
  let L' : PeriodPair := swapPair L I (-I) (Or.inr hII) hI
  have hs : IsScaled (-I) L L' := isScaled_swap (Or.inr hII) hI rfl rfl
  have w1 : hω₁ L' = -I * -hω₂ L := by
    rw [hω₁, hω₂, show L'.ω₁ = I * L.ω₂ from rfl]; ring
  have w2 : hω₂ L' = -I * hω₁ L := by
    rw [hω₁, hω₂, show L'.ω₂ = -I * L.ω₁ from rfl]; ring
  have w3 : hω₃ L' = -I * (hω₃ L + 2 * hω₂ L) := by
    rw [hω₃, hω₃, hω₂, show L'.ω₁ = I * L.ω₂ from rfl, show L'.ω₂ = -I * L.ω₁ from rfl]; ring
  have hi2 : (-I)⁻¹ ^ 2 = (-1 : ℂ) := by rw [inv_pow, neg_sq, I_sq]; norm_num
  have p1 : e₁ L' = -e₂ L := by
    rw [e₁, w1, weierstrassP_scale hI hs T.hb.neg.notMem, hi2, L.weierstrassP_neg, e₂]; ring
  have p2 : e₂ L' = -e₁ L := by
    rw [e₂, w2, weierstrassP_scale hI hs T.ha.notMem, hi2, e₁]; ring
  have hleg : IsLegendre L' := by
    have : e₂ L - e₁ L = 1 := hL
    rw [IsLegendre, p1, p2]; linear_combination this
  have hk : k₁ L' ^ 2 = 1 - k₁ L ^ 2 := by
    have a1 := (p72_sn hL).1.2.1
    have a2 := (p72_sn hleg).1.2.1
    have a3 := (p72_sn hL).1.2.2.1
    rw [p1] at a2
    linear_combination 3 * a2 + 3 * a3
  have hf : ∀ z, sn₁ L' (-I * z) = -I * snAt L (hω₂ L) z ∧
      cn₁ L' (-I * z) = cnAt L (hω₂ L) (hω₁ L) z ∧
      dn₁ L' (-I * z) = cnAt L (hω₂ L) (hω₃ L) z := by
    intro z
    rw [sn₁, cn₁, dn₁, w1, w2, w3, snAt_scale hI hs, cnAt_scale hI hs, cnAt_scale hI hs]
    simp only [snAt, cnAt, T.hb.sigmaAt_neg_left, sigmaAt_add_period T.hc T.hb, and_self]
  refine ⟨L', by rw [w1]; ring, w2, hleg, hk, ?_, ?_, fun u hu => ?_⟩
  · have h2 := T.snAt_div_snAt
    rw [show snAt L (hω₁ L) (hω₂ L) = 1 from h1, epsAt_eq_neg_I L hτ] at h2
    rw [w2, (hf _).1, h2]
  · have h2 : L'.ω₁ / L'.ω₂ = -(L.ω₁ / L.ω₂)⁻¹ := by
      rw [show L'.ω₁ = I * L.ω₂ from rfl, show L'.ω₂ = -I * L.ω₁ from rfl, inv_div]
      field_simp
    have h3 : L.ω₁ / L.ω₂ ≠ 0 := by rintro h; rw [h] at hτ; simp at hτ
    rw [h2, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.2 h3)
  · obtain ⟨f1, f2, f3⟩ := hf (I * u)
    rw [show -I * (I * u) = u by linear_combination -u * I_sq] at f1 f2 f3
    have hσ : sigmaAt L (hω₂ L) (I * u) ≠ 0 := by
      intro h
      apply hu
      have h4 := T.hb.sigmaAt_eq_zero_iff.1 h
      have h5 := (hs _).2 (sub_mem h4 T.hb.two_mem)
      rw [w1]
      convert! h5 using 1
      linear_combination u * I_sq
    rw [f1, f2, f3, sn₁, cn₁, dn₁]
    simp only [snAt, cnAt]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_div_assoc, div_div_div_cancel_right₀ hσ, ← mul_assoc,
        show I * -I = 1 by linear_combination -I_sq, one_mul]
    · rw [one_div_div]
    · rw [div_div_div_cancel_right₀ hσ]

end Grothendieck.Folder62Jacobi
