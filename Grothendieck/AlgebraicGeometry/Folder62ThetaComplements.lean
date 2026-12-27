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
# Folder 62, pages 81 and 85: the expansion of `σ`, and `Θ` characterised by (4)

## Main results

* `p81_sigma_simple`: the zeros of `σ` are simple.
* `p81_sigma_integral`: `σz = z exp ∫₀ᶻ (ζu − 1/u) du` along the segment, (14).
* `p81_sigma_expansion`: `σu = u − (c₁/12)u⁵ − (c₂/30)u⁷ + O(u⁹)`, (15).
* `p85_theta_characterisation`: an entire function with the relations (4) of `Θ(·|t)`, `Im t > 0`,
  is a constant multiple of `Θ(·|t)`. The proof goes through `σ`: an entire function with the
  quasi-periods of `σ` is a multiple of `σ` (`eq_const_mul_sigma'`).

## References

* A. Grothendieck, folder 62, pp. 81, 85; transcription
  `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62ThetaComplements

open Complex PeriodPair Filter Folder62Zeta Folder62Classical Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair}

/-! ### The zeros of `σ` are simple; the expansion (15) (page 81) -/

/-- **Page 81**: the zeros of `σ`, the periods, are simple. -/
@[montpellier "62, 81"]
theorem p81_sigma_simple {l : ℂ} (hl : l ∈ L.lattice) : deriv (weierstrassSigma L) l ≠ 0 := by
  -- `σ(u + l) = F(u)σ(u)` with `F` entire and never zero
  have key : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ u, F u ≠ 0) ∧
      ∀ u, weierstrassSigma L (u + l) = F u * weierstrassSigma L u := by
    by_cases h2 : l / 2 ∈ L.lattice
    · have h3 : l - L.ω₁ ∈ L.lattice := sub_mem hl L.ω₁_mem_lattice
      have h4 : (l - L.ω₁) / 2 ∉ L.lattice := fun h => L.ω₁_div_two_notMem_lattice (by
        have := sub_mem h2 h
        rwa [show l / 2 - (l - L.ω₁) / 2 = L.ω₁ / 2 by ring] at this)
      refine ⟨fun u => exp (quasiPeriod L L.ω₁ * (u + (l - L.ω₁) + L.ω₁ / 2)) *
        exp (quasiPeriod L (l - L.ω₁) * (u + (l - L.ω₁) / 2)), by fun_prop,
        fun u => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun u => ?_⟩
      rw [show u + l = u + (l - L.ω₁) + L.ω₁ by ring,
        weierstrassSigma_add L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice,
        weierstrassSigma_add L h3 h4]
      ring
    · exact ⟨fun u => -exp (quasiPeriod L l * (u + l / 2)), by fun_prop,
        fun u => neg_ne_zero.2 (Complex.exp_ne_zero _), weierstrassSigma_add L hl h2⟩
  obtain ⟨F, hF, hF0, h⟩ := key
  have h0 : weierstrassSigma L 0 = 0 := (weierstrassSigma_eq_zero_iff L).2 (zero_mem _)
  have d1 : HasDerivAt (fun u => weierstrassSigma L (u + l)) (F 0) 0 := by
    have := (hF 0).hasDerivAt.mul (hasDerivAt_sigma_zero (L := L))
    rw [h0, mul_zero, zero_add, mul_one] at this
    exact this.congr_of_eventuallyEq (.of_forall h)
  have d2 : HasDerivAt (fun u => weierstrassSigma L (u + l))
      (deriv (weierstrassSigma L) (0 + l)) 0 :=
    (differentiable_weierstrassSigma L (0 + l)).hasDerivAt.comp_add_const 0 l
  rw [zero_add] at d2
  rw [d2.unique d1]
  exact hF0 0

/-- `S' = (ζ − 1/u)S` for `S = σu/u`, at `0` also. -/
theorem hasDerivAt_sigmaProd_except (L : PeriodPair) {z : ℂ} (hz : z ∈ L.lattice → z = 0) :
    HasDerivAt (sigmaProd L) (zetaExcept L z * sigmaProd L z) z := by
  by_cases h : z ∈ L.lattice
  · obtain rfl := hz h
    have hE : ContinuousAt (zetaExcept L) 0 := ((differentiableOn_zetaExcept L).analyticAt
      (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt
    have hS := differentiable_sigmaProd L
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (sigmaProd L) z = zetaExcept L z * sigmaProd L z := by
      have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (L.lattice \ {0} : Set ℂ)ᶜ :=
        mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [h2, self_mem_nhdsWithin] with z h3 h4
      exact (hasDerivAt_sigmaProd L fun h5 => h3 ⟨h5, h4⟩).deriv
    have h2 : deriv (sigmaProd L) 0 = zetaExcept L 0 * sigmaProd L 0 :=
      tendsto_nhds_unique (((hS.contDiff (n := 2)).continuous_deriv (by norm_num)).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds)
        (((hE.mul hS.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
          (h1.mono fun z hz => hz.symm))
    rw [← h2]
    exact (hS 0).hasDerivAt
  · exact hasDerivAt_sigmaProd L h

/-- The derivatives at `0`, up to order 7, of the product `S = σu/u`, from `S' = (ζ − 1/u)S`. -/
theorem sigmaProd_derivatives (L : PeriodPair) :
    iteratedDeriv 0 (sigmaProd L) 0 = 1 ∧ iteratedDeriv 1 (sigmaProd L) 0 = 0 ∧
      iteratedDeriv 2 (sigmaProd L) 0 = 0 ∧ iteratedDeriv 3 (sigmaProd L) 0 = 0 ∧
      iteratedDeriv 4 (sigmaProd L) 0 = -(6 * L.G 4) ∧ iteratedDeriv 5 (sigmaProd L) 0 = 0 ∧
      iteratedDeriv 6 (sigmaProd L) 0 = -(120 * L.G 6) ∧
      iteratedDeriv 7 (sigmaProd L) 0 = 0 := by
  have hSd := differentiable_sigmaProd L
  have hSa : AnalyticAt ℂ (sigmaProd L) 0 := hSd.analyticAt 0
  have hEa : AnalyticAt ℂ (zetaExcept L) 0 :=
    (differentiableOn_zetaExcept L).analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  -- `S' = E S` near `0`, for `σ = uS`, `ζ = 1/u + E`
  have hode : deriv (sigmaProd L) =ᶠ[𝓝 0] zetaExcept L * sigmaProd L := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (sigmaProd L) z = (zetaExcept L * sigmaProd L) z := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu hu0
      exact (hasDerivAt_sigmaProd L fun hl => hu ⟨hl, hu0⟩).deriv
    exact (hSa.deriv.frequently_eq_iff_eventually_eq (hEa.mul hSa)).1 h1.frequently
  have hrec : ∀ n : ℕ, iteratedDeriv (n + 1) (sigmaProd L) 0 = ∑ i ∈ Finset.range (n + 1),
      n.choose i * iteratedDeriv i (zetaExcept L) 0 * iteratedDeriv (n - i) (sigmaProd L) 0 := by
    intro n
    rw [iteratedDeriv_succ', (hode.iteratedDeriv n).eq_of_nhds,
      iteratedDeriv_mul hEa.contDiffAt hSa.contDiffAt]
  have E0 : iteratedDeriv 0 (zetaExcept L) 0 = 0 := by rw [iteratedDeriv_zero, zetaExcept_zero]
  have hE1 : iteratedDeriv 1 (zetaExcept L) 0 = 0 := by
    rw [iteratedDeriv_one]
    have := eqOn_deriv_zetaExcept L (x := 0) (by simp)
    refine this.trans ?_
    change -L.weierstrassPExcept 0 0 = 0
    rw [weierstrassPExcept_zero_eq, L.weierstrassP_zero]
    simp
  have E2 : iteratedDeriv 2 (zetaExcept L) 0 = 0 := by
    rw [iteratedDeriv_zetaExcept_zero L (n := 1) one_ne_zero, L.G_eq_zero_of_odd 3 (by decide)]
    simp
  have E3 : iteratedDeriv 3 (zetaExcept L) 0 = -(6 * L.G 4) := by
    rw [iteratedDeriv_zetaExcept_zero L (n := 2) two_ne_zero]; norm_num [Nat.factorial]
  have E4 : iteratedDeriv 4 (zetaExcept L) 0 = 0 := by
    rw [iteratedDeriv_zetaExcept_zero L (n := 3) three_ne_zero, L.G_eq_zero_of_odd 5 (by decide)]
    simp
  have E5 : iteratedDeriv 5 (zetaExcept L) 0 = -(120 * L.G 6) := by
    rw [iteratedDeriv_zetaExcept_zero L (n := 4) four_ne_zero]; norm_num [Nat.factorial]
  have E6 : iteratedDeriv 6 (zetaExcept L) 0 = 0 := by
    rw [iteratedDeriv_zetaExcept_zero L (n := 5) (by norm_num),
      L.G_eq_zero_of_odd 7 (by decide)]
    simp
  have S0 : iteratedDeriv 0 (sigmaProd L) 0 = 1 := by
    rw [iteratedDeriv_zero, sigmaProd]
    refine (tprod_congr fun l => ?_).trans tprod_one
    simp only [sigmaFactor]
    split_ifs <;> simp
  have S1 : iteratedDeriv 1 (sigmaProd L) 0 = 0 := by
    rw [hrec 0]; simp [E0, -iteratedDeriv_zero]
  have S2 : iteratedDeriv 2 (sigmaProd L) 0 = 0 := by
    rw [hrec 1]; simp [Finset.sum_range_succ, E0, hE1, -iteratedDeriv_zero, -iteratedDeriv_one]
  have S3 : iteratedDeriv 3 (sigmaProd L) 0 = 0 := by
    rw [hrec 2]; simp [Finset.sum_range_succ, E0, hE1, E2, -iteratedDeriv_zero, -iteratedDeriv_one]
  have S4 : iteratedDeriv 4 (sigmaProd L) 0 = -(6 * L.G 4) := by
    rw [hrec 3]
    simp [Finset.sum_range_succ, E0, hE1, E2, E3, S0, -iteratedDeriv_zero, -iteratedDeriv_one]
  have S5 : iteratedDeriv 5 (sigmaProd L) 0 = 0 := by
    rw [hrec 4]
    simp [Finset.sum_range_succ, E0, hE1, E2, E4, S1, -iteratedDeriv_zero, -iteratedDeriv_one]
  have S6 : iteratedDeriv 6 (sigmaProd L) 0 = -(120 * L.G 6) := by
    rw [hrec 5]
    simp [Finset.sum_range_succ, E0, hE1, E2, E4, E5, S0, S2, -iteratedDeriv_zero,
      -iteratedDeriv_one]
  have S7 : iteratedDeriv 7 (sigmaProd L) 0 = 0 := by
    rw [hrec 6]
    simp [Finset.sum_range_succ, E0, hE1, E2, E4, E6, S1, S3, -iteratedDeriv_zero,
      -iteratedDeriv_one]
  exact ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩

/-- **Page 81, (14)**, second form: `σz = z exp ∫₀ᶻ (ζu − 1/u) du`, the integral taken along the
segment `[0, z]`, for `z` such that this segment contains no period other than `0`. The page does
not say the path; here the domain is the plane without the half-lines `{sω : s ≥ 1}`, `ω ≠ 0` a
period, which is star-shaped about `0`, and contains a disc of centre `0`. -/
@[montpellier "62, 81"]
theorem p81_sigma_integral (L : PeriodPair) {z : ℂ}
    (hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ L.lattice → (s : ℂ) * z = 0) :
    weierstrassSigma L z =
      z * exp (∫ s in (0 : ℝ)..1, (weierstrassZeta L (s * z) - 1 / (s * z)) * z) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => sigmaProd L (s * z))
      (zetaExcept L (s * z) * z * sigmaProd L (s * z)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
      simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const z
    have h2 : HasDerivAt (fun s : ℝ => sigmaProd L (s * z)) _ s :=
      HasDerivAt.comp (h₂ := sigmaProd L) (h := fun s : ℝ => (s : ℂ) * z) s
        (hasDerivAt_sigmaProd_except L (hz s hs)) h1
    exact h2.congr_deriv (by ring)
  have hc : ContinuousOn (fun s : ℝ => zetaExcept L (s * z) * z) (Set.uIcc 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine (differentiableOn_zetaExcept L).continuousOn.comp (by fun_prop) fun s hs h => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact h.2 (hz s hs h.1)
  rw [Set.uIcc_of_le zero_le_one] at hd hc
  -- `G` extends the integrand to a continuous function on `ℝ`
  set G : ℝ → ℂ := Set.IccExtend zero_le_one
    ((Set.Icc (0 : ℝ) 1).domRestrict fun s : ℝ => zetaExcept L (s * z) * z) with hG
  have hGc : Continuous G := hc.domRestrict.Icc_extend'
  have hGe : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s = zetaExcept L (s * z) * z := fun s hs => by
    rw [hG, Set.IccExtend_of_mem _ _ hs, Set.domRestrict_apply]
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => sigmaProd L (s * z) * exp (-∫ t in (0 : ℝ)..s, G t)) 0 s := by
    intro s hs
    have h1 := (hGc.integral_hasStrictDerivAt 0 s).hasDerivAt
    refine ((hd s hs).mul h1.neg.cexp).congr_deriv ?_
    rw [hGe s hs]
    ring
  have h1 := constant_of_has_deriv_right_zero
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 (Set.right_mem_Icc.2 zero_le_one)
  have h2 : sigmaProd L 0 = 1 := by simpa using (sigmaProd_derivatives L).1
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, h2, intervalIntegral.integral_same,
    neg_zero, exp_zero, mul_one] at h1
  have h3 : ∫ s in (0 : ℝ)..1, (weierstrassZeta L (s * z) - 1 / (s * z)) * z =
      ∫ s in (0 : ℝ)..1, G s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [hGe s hs, weierstrassZeta]
    ring
  have h4 : sigmaProd L z = exp (∫ s in (0 : ℝ)..1, G s) := by
    rw [exp_neg] at h1
    field_simp at h1
    exact h1
  rw [h3, ← h4]
  rfl

/-- **Page 81, (15)**: `σu = u − (c₁/12)u⁵ − (c₂/30)u⁷ + O(u⁹)` at `0`, with the coefficients
`c₁ = 3G₄`, `c₂ = 5G₆` of `℘` (p. 78). The page writes the three terms and stops. -/
@[montpellier "62, 81"]
theorem p81_sigma_expansion (L : PeriodPair) :
    (fun u => weierstrassSigma L u - (u - cCoeff L 1 * u ^ 5 / 12 - cCoeff L 2 * u ^ 7 / 30))
      =O[𝓝 0] fun u => u ^ 9 := by
  have hSa : AnalyticAt ℂ (sigmaProd L) 0 := (differentiable_sigmaProd L).analyticAt 0
  obtain ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ := sigmaProd_derivatives L
  have h1 := hSa.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 8
  have h2 : (fun u => sigmaProd L u - (1 - cCoeff L 1 * u ^ 4 / 12 - cCoeff L 2 * u ^ 6 / 30))
      =O[𝓝 0] fun u : ℂ => u ^ 8 := by
    refine (h1.trans (Asymptotics.isBigO_of_le _ fun u => by simp)).congr_left fun u => ?_
    simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, S0, S1, S2,
      S3, S4, S5, S6, S7, cCoeff]
    norm_num [Nat.factorial]
    ring
  refine ((Asymptotics.isBigO_refl (fun u : ℂ => u) (𝓝 0)).mul h2).congr (fun u => ?_)
    fun u => by ring
  rw [show weierstrassSigma L u = u * sigmaProd L u from rfl]
  ring

/-! ### (4) characterises `Θ` (page 85) -/

/-- If `g` is entire with simple zeros and `h` is entire and vanishes there, then `h = q g` with `q`
entire. -/
theorem exists_entire_quotient {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (h1 : ∀ z, g z = 0 → deriv g z ≠ 0 ∧ h z = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, h z = q z * g z := by
  classical
  refine ⟨fun z => if g z = 0 then deriv h z / deriv g z else h z / g z, fun z => ?_, fun z => ?_⟩
  · by_cases hz : g z = 0
    · obtain ⟨h2, h3⟩ := h1 z hz
      have d1 : DifferentiableAt ℂ (dslope h z) z :=
        ((differentiableOn_dslope Filter.univ_mem).2 hh.differentiableOn).differentiableAt
          Filter.univ_mem
      have d2 : DifferentiableAt ℂ (dslope g z) z :=
        ((differentiableOn_dslope Filter.univ_mem).2 hg.differentiableOn).differentiableAt
          Filter.univ_mem
      have h4 : dslope g z z ≠ 0 := by rwa [dslope_same]
      refine (d1.div d2 h4).congr_of_eventuallyEq ?_
      filter_upwards [d2.continuousAt.eventually_ne h4] with w hw
      rcases eq_or_ne w z with rfl | hne
      · simp [hz]
      · have h5 : w - z ≠ 0 := sub_ne_zero.2 hne
        have hw' : g w ≠ 0 := fun h => hw (by
          rw [dslope_of_ne _ hne, slope_def_field, h, hz, sub_zero, zero_div])
        simp only [hw', ite_false, Pi.div_apply]
        rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, hz, h3,
          sub_zero, sub_zero, div_div_div_cancel_right₀ h5]
    · refine ((hh z).div (hg z) hz).congr_of_eventuallyEq ?_
      filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
      simp [hw]
  · by_cases hz : g z = 0
    · simp [hz, (h1 z hz).2]
    · simp [hz]

/-- An even entire function with the quasi-periods of `σ` is zero: it vanishes at `ω₁`, so its
quotient by `σ₁` is entire, with the period `2ω₁` and changing sign under `2ω₂`. -/
theorem eq_zero_of_even {h : ℂ → ℂ} (hh : Differentiable ℂ h) (he : ∀ u, h (-u) = h u)
    (hper : ∀ w, w = hω₁ L ∨ w = hω₂ L →
      ∀ u, h (u + 2 * w) = -exp (2 * weierstrassZeta L w * (u + w)) * h u) (u : ℂ) : h u = 0 := by
  have T := triple L
  have hs := T.ha.sigma_ne_zero
  have hda : ∀ z, sigmaAt L (hω₁ L) z = 0 → deriv (sigmaAt L (hω₁ L)) z ≠ 0 := by
    intro z hz
    have hz' := T.ha.sigmaAt_eq_zero_iff.1 hz
    have d1 : HasDerivAt (fun z => weierstrassSigma L (z + hω₁ L))
        (deriv (weierstrassSigma L) (z + hω₁ L)) z :=
      (differentiable_weierstrassSigma L _).hasDerivAt.comp_add_const z _
    have d2 : HasDerivAt (fun z => exp (-weierstrassZeta L (hω₁ L) * z)) _ z :=
      ((hasDerivAt_id z).const_mul (-weierstrassZeta L (hω₁ L))).cexp
    have d3 := (d1.const_mul (1 / weierstrassSigma L (hω₁ L))).mul d2
    rw [(weierstrassSigma_eq_zero_iff L).2 hz', mul_zero, zero_mul, add_zero] at d3
    have d4 : HasDerivAt (sigmaAt L (hω₁ L)) _ z := d3
    rw [d4.deriv]
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero hs) (p81_sigma_simple hz'))
      (Complex.exp_ne_zero _)
  -- `h` vanishes at the homologues of `ω₁`
  have ha0 : h (hω₁ L) = 0 := by
    have h1 := hper _ (Or.inl rfl) (-hω₁ L)
    rw [neg_add_cancel, mul_zero, exp_zero, he, show -hω₁ L + 2 * hω₁ L = hω₁ L by ring,
      neg_one_mul] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  have hz : ∀ (w : ℂ) (_ : w = hω₁ L ∨ w = hω₂ L) (n : ℤ) (z : ℂ), h z = 0 →
      h (z + n * (2 * w)) = 0 := by
    intro w hw n
    have up : ∀ z, h z = 0 → h (z + 2 * w) = 0 := fun z hz => by rw [hper w hw, hz, mul_zero]
    have down : ∀ z, h z = 0 → h (z - 2 * w) = 0 := fun z hz => by
      have h1 := hper w hw (z - 2 * w)
      rw [sub_add_cancel, hz] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (Complex.exp_ne_zero _))
    induction n using Int.induction_on with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      have := up _ (ih z hz)
      rwa [show z + ((n : ℤ) : ℂ) * (2 * w) + 2 * w = z + ((n + 1 : ℤ) : ℂ) * (2 * w) by
        push_cast; ring] at this
    | pred n ih =>
      intro z hz
      have := down _ (ih z hz)
      rwa [show z + ((-n : ℤ) : ℂ) * (2 * w) - 2 * w = z + ((-n - 1 : ℤ) : ℂ) * (2 * w) by
        push_cast; ring] at this
  obtain ⟨q, hq, hqe⟩ := exists_entire_quotient (differentiable_sigmaAt (L := L) (hω₁ L)) hh
    fun z hz' => ⟨hda z hz', by
      obtain ⟨m, n, rfl⟩ := (add_mem_iff L z).1 (T.ha.sigmaAt_eq_zero_iff.1 hz')
      have := hz _ (Or.inr rfl) n _ (hz _ (Or.inl rfl) m _ ha0)
      rwa [show hω₁ L + m * (2 * hω₁ L) + n * (2 * hω₂ L) =
        hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L) by ring] at this⟩
  -- `q` is doubly periodic up to sign, off the zeros of `σ₁`, hence everywhere
  have hdense : Dense {z : ℂ | sigmaAt L (hω₁ L) z ≠ 0} := by
    have : {z : ℂ | sigmaAt L (hω₁ L) z ≠ 0} = (fun z => z + hω₁ L) ⁻¹' (L.lattice : Set ℂ)ᶜ := by
      ext z; exact (T.ha.sigmaAt_eq_zero_iff (z := z)).not
    rw [this]
    exact (dense_compl_lattice L).preimage (Homeomorph.addRight (hω₁ L)).isOpenMap
  have hext : ∀ {f g : ℂ → ℂ}, Continuous f → Continuous g →
      (∀ z, sigmaAt L (hω₁ L) z ≠ 0 → f z = g z) → ∀ z, f z = g z := fun hf hg h z =>
    congrFun (Continuous.ext_on hdense hf hg h) z
  have hqc := hq.continuous
  have p1 : ∀ z, q (z + 2 * hω₁ L) = q z :=
    hext (by fun_prop) hqc fun z hz0 => by
      have h1 := hqe (z + 2 * hω₁ L)
      rw [hper _ (Or.inl rfl), T.ha.sigmaAt_add_two, hqe z] at h1
      have := Complex.exp_ne_zero (2 * weierstrassZeta L (hω₁ L) * (z + hω₁ L))
      apply mul_right_cancel₀ (mul_ne_zero this hz0)
      linear_combination h1
  have p2 : ∀ z, q (z + 2 * hω₂ L) = -q z :=
    hext (by fun_prop) (by fun_prop) fun z hz0 => by
      have h1 := hqe (z + 2 * hω₂ L)
      rw [hper _ (Or.inr rfl), T.rot.swap.sigmaAt_add_two, hqe z] at h1
      have := Complex.exp_ne_zero (2 * weierstrassZeta L (hω₂ L) * (z + hω₂ L))
      apply mul_right_cancel₀ (mul_ne_zero this hz0)
      linear_combination -h1
  have hcst := p60_theorem_I (snPair L) q hq
    (fun z => by
      have := p1 z
      rwa [hω₁, mul_div_cancel₀ _ two_ne_zero] at this)
    (fun z => by
      rw [show (snPair L).ω₂ = 2 * hω₂ L + 2 * hω₂ L by
        rw [hω₂, show (snPair L).ω₂ = 2 * L.ω₂ from rfl]; ring, ← add_assoc, p2, p2, neg_neg])
  have h0 : q u = 0 := by
    have h1 := p2 u
    rw [hcst (u + 2 * hω₂ L) u] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  rw [hqe, h0, zero_mul]

/-- An entire function with the quasi-periods of `σ` is a multiple of `σ`. -/
theorem eq_const_mul_sigma' {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ w, w = hω₁ L ∨ w = hω₂ L →
      ∀ u, f (u + 2 * w) = -exp (2 * weierstrassZeta L w * (u + w)) * f u) (u : ℂ) :
    f u = deriv f 0 * weierstrassSigma L u := by
  refine eq_const_mul_sigma hf ?_ hper u
  have h1 := eq_zero_of_even (L := L) (h := fun u => f u + f (-u)) (by fun_prop)
    (fun u => by rw [neg_neg, add_comm]) (fun w hw u => ?_) 0
  · rw [neg_zero, ← two_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  · have h2 := hper w hw (-(u + 2 * w))
    rw [show -(u + 2 * w) + 2 * w = -u by ring] at h2
    have e : exp (2 * weierstrassZeta L w * (u + w)) *
        exp (2 * weierstrassZeta L w * (-(u + 2 * w) + w)) = 1 := by
      rw [← exp_add, ← exp_zero]; ring_nf
    rw [hper w hw, h2]
    linear_combination -f (-(u + 2 * w)) * e

/-- **Page 85**: the relations (4), `Θ(v + 1) = −Θ(v)`, `Θ(v + t) = Θ(v)e^{−2iπv − iπt − iπ}`,
« caractérisent `Θ` à un facteur constant près, pour `t` donné », among the entire functions of `v`,
for `Im t > 0`. The page refers to the Fourier series of p. 84; here the quotient by a `σᵢ` is an
entire elliptic function. -/
@[montpellier "62, 85"]
theorem p85_theta_characterisation {t : ℂ} (ht : 0 < t.im) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ v, f (v + 1) = -f v)
    (h2 : ∀ v, f (v + t) = f v * exp (-2 * I * π * v - I * π * t - I * π)) :
    ∃ C : ℂ, ∀ v, f v = C * Θ v t := by
  let L : PeriodPair := directPair 1 t (by rwa [div_one])
  have w1 : hω₁ L = 1 / 2 := by rw [hω₁, show L.ω₁ = 1 from rfl]
  have w3 : hω₂ L = t / 2 := by rw [hω₂, show L.ω₂ = t from rfl]
  have w2 : hω₂ L / hω₁ L = t := by rw [w1, w3]; field_simp
  have hd : IsDirect L (hω₁ L) (hω₂ L) := ⟨Or.inl ⟨rfl, rfl⟩, by rwa [w2]⟩
  have hσ := (p85_sigma_theta hd).2
  have hleg := hd.legendre
  rw [w2] at hσ
  set ζ₁ := weierstrassZeta L (hω₁ L) with hζ
  have h3 := eq_const_mul_sigma' (L := L) (f := fun u => exp (ζ₁ * u ^ 2) * f u) (by fun_prop) ?_
  · refine ⟨deriv (fun u => exp (ζ₁ * u ^ 2) * f u) 0 * (2 * hω₁ L /
      deriv (fun v => Θ v t) 0), fun v => ?_⟩
    have h4 := h3 v
    rw [hσ v, w1] at h4
    rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, div_one, div_one] at h4
    rw [w1]
    apply mul_left_cancel₀ (Complex.exp_ne_zero (ζ₁ * v ^ 2))
    linear_combination h4
  · rintro w (rfl | rfl) u
    · rw [w1, show u + 2 * (1 / 2) = u + 1 by ring, h1,
        show ζ₁ * (u + 1) ^ 2 = 2 * weierstrassZeta L (1 / 2) * (u + 1 / 2) + ζ₁ * u ^ 2 by
          rw [hζ, w1]; ring, exp_add]
      ring
    · have e : exp (ζ₁ * (u + t) ^ 2) * exp (-2 * I * π * u - I * π * t - I * π) =
          -exp (2 * weierstrassZeta L (hω₂ L) * (u + hω₂ L)) * exp (ζ₁ * u ^ 2) := by
        rw [show -exp (2 * weierstrassZeta L (hω₂ L) * (u + hω₂ L)) * exp (ζ₁ * u ^ 2) =
          exp (π * I) * exp (2 * weierstrassZeta L (hω₂ L) * (u + hω₂ L)) * exp (ζ₁ * u ^ 2) by
            rw [exp_pi_mul_I]; ring, ← exp_add, ← exp_add, ← exp_add,
          Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-1, ?_⟩
        rw [w1, w3] at hleg
        rw [w3]
        push_cast
        linear_combination (4 * u + 2 * t) * hleg
      rw [show u + 2 * hω₂ L = u + t by rw [w3]; ring, h2]
      linear_combination f u * e

end Grothendieck.Folder62ThetaComplements
