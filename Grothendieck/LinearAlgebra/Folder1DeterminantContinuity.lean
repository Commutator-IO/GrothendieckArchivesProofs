/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 1, pages 28–29: the determinant is not continuous in trace norm

Folder 1 of the Montpellier notes, pages 27–29 (edition transcription
`transcripts/1/batch-02.fr.tex`): Prop. 8, `Δ(AB) = Δ(A) Δ(B)` for `A, B ∈ 1 + 𝔞`, with
`Δ(A) = exp ∫ log φ_{|A|}` (page 27, (1)), the determinant later defined by Fuglede and Kadison;
page 29 reduces the proof « par raison de continuité » to the case of a finite trace. No finding
row of Commutator-IO/grothendieck-project covers this page yet.

In `L^∞[0, 1]` with the trace `τ(f) = ∫₀¹ f`, the Fuglede–Kadison determinant is
`Δ(a) = exp τ(log |a|)`. For `n ≥ 1` let `a_n = e^{−n}` on `[0, 1/n]` and `1` on `(1/n, 1]`.

> **Example.** Every `a_n` is invertible, `‖a_n − 1‖₁ = (1 − e^{−n})/n → 0`, and
> `Δ(a_n) = e^{−1} ≠ 1 = Δ(1)`.

So `Δ` is not continuous for the trace norm on `1 + L¹`, and the continuity argument of page 29
cannot be the ordinary trace-norm one (Fuglede and Kadison prove upper semicontinuity instead).

## Main results

* `a`, `exp_neg_le_a`, `a_le_one`, `memLp_top_a`: `a_n` is an element of `L^∞[0, 1]` with
  values in `[e^{−n}, 1]`, so invertible there.
* `traceNorm_sub_one` and `tendsto_traceNorm_sub_one`: `∫₀¹ |a_n − 1| = (1 − e^{−n})/n → 0`.
* `fkDet_a` and `fkDet_one`: `Δ(a_n) = e^{−1}` for every `n ≥ 1`, `Δ(1) = 1`.
* `not_continuous_fkDet`: hence `Δ(a_n) ↛ Δ(1)` although `a_n → 1` in trace norm.

In the commutative model `L^∞(μ)`, trace `∫ · ∂μ`, `Δ_μ(f) = exp ∫ log |f| ∂μ` (`fkDetμ`):

* `log_abs_le_add`, `integral_log_abs_le`, `fkDetμ_le`: if `|f| ≥ δ > 0` then
  `Δ(g) ≤ Δ(f) · exp(‖g − f‖₁ / δ)` (concavity of `log`), for any measure `μ`.
* `eventually_fkDetμ_lt`, and for `L^∞[0, 1]` `eventually_fkDet_lt`: the upper semicontinuity of
  `Δ` at invertible elements for the trace norm, the property that takes the place of
  continuity: if `‖g_n − f‖₁ → 0` then eventually `Δ(g_n) < Δ(f) + ε`.
* `fkDetμ_mul`: Prop. 8, `Δ(ab) = Δ(a) Δ(b)`, in the commutative model.
* The semifinite algebra `L^∞[0, ∞[`, trace `∫₀^∞`, on `1 + L¹` (`fkDetS`):
  `integrable_log_abs_one_add` (`Δ(1 + x)` is defined for `x ∈ L¹` with `1 + x` invertible),
  `fkDetS_mul` (Prop. 8) and `eventually_fkDetS_lt` (upper semicontinuity for `‖x_n − x‖₁`).

## Not formalised

The determinant on a general (noncommutative) von Neumann algebra, through the spectral
measure `φ_{|A|}` of page 27, and Prop. 8 and the upper semicontinuity there: Mathlib has no
von Neumann algebra traces or spectral measures of unbounded type. In the commutative model,
`L^∞` is modelled by functions with `MemLp f ⊤` (on `[0, 1]`) or by functions with
`|1 + x| ≥ δ`, `x ∈ L¹` (on `[0, ∞[`); the trace norm `τ(|a − b|)` by `∫ |a − b|`.

## References

* B. Fuglede and R. V. Kadison, *Determinant theory in finite factors*, Ann. of Math. (2) 55
  (1952), 520–530: the determinant `Δ`, its multiplicativity, and its upper semicontinuity, the
  property that takes the place of continuity. The example below is elementary.
* A. Grothendieck, folder 1, pp. 27–29, edition transcription `transcripts/1/batch-02.fr.tex`.
-/

@[expose] public section

namespace Grothendieck.Folder1DeterminantContinuity

open MeasureTheory Set Filter Topology

/-- `a_n = e^{−n}` on `[0, 1/n]` (and below), `1` elsewhere. -/
noncomputable def a (n : ℕ) : ℝ → ℝ :=
  fun x => 1 + (Iic (1 / n : ℝ)).indicator (fun _ => Real.exp (-n) - 1) x

/-- The Fuglede–Kadison determinant of `L^∞[0, 1]`, `Δ(f) = exp ∫₀¹ log |f|`. -/
noncomputable def fkDet (f : ℝ → ℝ) : ℝ := Real.exp (∫ x in Icc 0 1, Real.log |f x|)

theorem a_of_le {n : ℕ} {x : ℝ} (hx : x ≤ 1 / n) : a n x = Real.exp (-n) := by
  rw [a, indicator_of_mem (show x ∈ Iic (1 / n : ℝ) from hx)]; ring

theorem a_of_lt {n : ℕ} {x : ℝ} (hx : 1 / n < x) : a n x = 1 := by
  rw [a, indicator_of_notMem (show x ∉ Iic (1 / n : ℝ) from not_le.2 hx), add_zero]

theorem exp_neg_le_a (n : ℕ) (x : ℝ) : Real.exp (-n) ≤ a n x := by
  rcases le_or_gt x (1 / n) with hx | hx
  · rw [a_of_le hx]
  · rw [a_of_lt hx]; exact Real.exp_le_one_iff.2 (by simp)

theorem a_le_one (n : ℕ) (x : ℝ) : a n x ≤ 1 := by
  rcases le_or_gt x (1 / n) with hx | hx
  · rw [a_of_le hx]; exact Real.exp_le_one_iff.2 (by simp)
  · rw [a_of_lt hx]

theorem measurable_a (n : ℕ) : Measurable (a n) :=
  measurable_const.add (measurable_const.indicator measurableSet_Iic)

/-- `a_n ∈ L^∞[0, 1]`. -/
theorem memLp_top_a (n : ℕ) : MemLp (a n) ⊤ (volume.restrict (Icc (0 : ℝ) 1)) :=
  memLp_top_of_bound (measurable_a n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [exp_neg_le_a n x, Real.exp_pos (-n : ℝ)], a_le_one n x⟩)

theorem abs_a_sub_one (n : ℕ) (x : ℝ) :
    |a n x - 1| = (Iic (1 / n : ℝ)).indicator (fun _ => 1 - Real.exp (-n)) x := by
  rcases le_or_gt x (1 / n) with hx | hx
  · rw [a_of_le hx, indicator_of_mem (show x ∈ Iic (1 / n : ℝ) from hx), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp)))]
  · rw [a_of_lt hx, indicator_of_notMem (show x ∉ Iic (1 / n : ℝ) from not_le.2 hx), sub_self,
      abs_zero]

theorem log_abs_a (n : ℕ) (x : ℝ) :
    Real.log |a n x| = (Iic (1 / n : ℝ)).indicator (fun _ => -(n : ℝ)) x := by
  rcases le_or_gt x (1 / n) with hx | hx
  · rw [a_of_le hx, indicator_of_mem (show x ∈ Iic (1 / n : ℝ) from hx),
      abs_of_pos (Real.exp_pos _), Real.log_exp]
  · rw [a_of_lt hx, indicator_of_notMem (show x ∉ Iic (1 / n : ℝ) from not_le.2 hx), abs_one,
      Real.log_one]

/-- `[0, 1/n]` has measure `1/n` in `[0, 1]`. -/
theorem measureReal_Iic {n : ℕ} (hn : 1 ≤ n) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic (1 / n : ℝ)) = 1 / n := by
  have h1 : (1 / n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hn
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Iic (1 / n : ℝ) ∩ Icc 0 1 = Icc (0 : ℝ) (1 / n) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h, h0, -⟩; exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩; exact ⟨h, h0, h.trans h1⟩,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]

/-- `‖a_n − 1‖₁ = (1 − e^{−n})/n`. -/
@[montpellier "1, 28–29"]
theorem traceNorm_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Icc 0 1, |a n x - 1| = (1 - Real.exp (-n)) / n := by
  simp_rw [abs_a_sub_one]
  rw [integral_indicator_const _ measurableSet_Iic, measureReal_Iic hn, smul_eq_mul]
  ring

/-- `‖a_n − 1‖₁ → 0`. -/
@[montpellier "1, 28–29"]
theorem tendsto_traceNorm_sub_one :
    Tendsto (fun n : ℕ => ∫ x in Icc 0 1, |a n x - 1|) atTop (𝓝 0) := by
  have hle (n : ℕ) : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (fun n => ?_) fun n => ?_).congr'
    ((eventually_ge_atTop 1).mono fun n hn => (traceNorm_sub_one hn).symm)
  · exact div_nonneg (sub_nonneg.2 (hle n)) n.cast_nonneg
  · exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-n : ℝ)]) n.cast_nonneg

/-- `Δ(a_n) = e^{−1}` for every `n ≥ 1`. -/
@[montpellier "1, 28–29"]
theorem fkDet_a {n : ℕ} (hn : 1 ≤ n) : fkDet (a n) = Real.exp (-1) := by
  rw [fkDet]
  simp_rw [log_abs_a]
  rw [integral_indicator_const _ measurableSet_Iic, measureReal_Iic hn, smul_eq_mul,
    one_div_mul_eq_div, neg_div, div_self (by positivity)]

/-- `Δ(1) = 1`. -/
theorem fkDet_one : fkDet (fun _ => 1) = 1 := by
  simp [fkDet]

/-- **The example**: `a_n → 1` in trace norm while `Δ(a_n) = e^{−1}` stays away from
`Δ(1) = 1`. -/
@[montpellier "1, 28–29"]
theorem not_continuous_fkDet :
    Tendsto (fun n : ℕ => ∫ x in Icc 0 1, |a n x - 1|) atTop (𝓝 0) ∧
      ¬Tendsto (fun n : ℕ => fkDet (a n)) atTop (𝓝 (fkDet fun _ => 1)) := by
  refine ⟨tendsto_traceNorm_sub_one, fun h => ?_⟩
  have h' : Tendsto (fun n : ℕ => fkDet (a n)) atTop (𝓝 (Real.exp (-1))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (fkDet_a hn).symm)
  rw [fkDet_one] at h
  have := tendsto_nhds_unique h' h
  rw [Real.exp_eq_one_iff] at this
  norm_num at this

/-! ## Upper semicontinuity and multiplicativity in the commutative model -/

section General

variable {α : Type*} [MeasurableSpace α]

/-- The Fuglede–Kadison determinant of the commutative algebra `L^∞(μ)` with the trace
`τ = ∫ · ∂μ`: `Δ_μ(f) = exp τ(log |f|)`. For `μ` the Lebesgue measure on `[0, 1]` this is
`fkDet`; for the Lebesgue measure on `[0, ∞[` it is the semifinite determinant of `1 + L¹`. -/
noncomputable def fkDetμ (μ : Measure α) (f : α → ℝ) : ℝ := Real.exp (∫ x, Real.log |f x| ∂μ)

theorem fkDet_eq_fkDetμ (f : ℝ → ℝ) : fkDet f = fkDetμ (volume.restrict (Icc 0 1)) f := rfl

/-- The pointwise inequality behind upper semicontinuity: for `|a| ≥ δ > 0` and `b ≠ 0`,
`log |b| ≤ log |a| + |b − a| / δ` (concavity of `log`). -/
theorem log_abs_le_add {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ |a|) (hb : b ≠ 0) :
    Real.log |b| ≤ Real.log |a| + δ⁻¹ * |b - a| := by
  have ha0 : 0 < |a| := hδ.trans_le ha
  have hb0 : 0 < |b| := abs_pos.2 hb
  have h1 : Real.log |b| - Real.log |a| ≤ |b| / |a| - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : |b| / |a| - 1 ≤ |b - a| / |a| := by
    rw [div_sub_one ha0.ne']
    exact div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub b a) ha0.le
  have h3 : |b - a| / |a| ≤ δ⁻¹ * |b - a| := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ha) (abs_nonneg _)
  linarith

/-- The integrated inequality: `τ(log |g|) ≤ τ(log |f|) + δ⁻¹ ‖g − f‖₁` when `|f| ≥ δ > 0`. -/
theorem integral_log_abs_le {μ : Measure α} {f g : α → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᵐ x ∂μ, δ ≤ |f x|) (hg : ∀ᵐ x ∂μ, g x ≠ 0)
    (hlf : Integrable (fun x => Real.log |f x|) μ) (hlg : Integrable (fun x => Real.log |g x|) μ)
    (hgf : Integrable (fun x => g x - f x) μ) :
    ∫ x, Real.log |g x| ∂μ ≤ ∫ x, Real.log |f x| ∂μ + δ⁻¹ * ∫ x, |g x - f x| ∂μ := by
  rw [← integral_const_mul, ← integral_add hlf (hgf.abs.const_mul _)]
  exact integral_mono_ae hlg (hlf.add (hgf.abs.const_mul _))
    ((hf.and hg).mono fun x hx => log_abs_le_add hδ hx.1 hx.2)

/-- **Upper semicontinuity, quantitatively** (Fuglede–Kadison, in the commutative model): if `f`
is invertible, `|f| ≥ δ > 0`, then `Δ(g) ≤ Δ(f) · exp(‖g − f‖₁ / δ)`. -/
@[montpellier "1, 28–29"]
theorem fkDetμ_le {μ : Measure α} {f g : α → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᵐ x ∂μ, δ ≤ |f x|) (hg : ∀ᵐ x ∂μ, g x ≠ 0)
    (hlf : Integrable (fun x => Real.log |f x|) μ) (hlg : Integrable (fun x => Real.log |g x|) μ)
    (hgf : Integrable (fun x => g x - f x) μ) :
    fkDetμ μ g ≤ fkDetμ μ f * Real.exp (δ⁻¹ * ∫ x, |g x - f x| ∂μ) := by
  rw [fkDetμ, fkDetμ, ← Real.exp_add]
  exact Real.exp_le_exp.2 (integral_log_abs_le hδ hf hg hlf hlg hgf)

/-- **Upper semicontinuity** of `Δ` at an invertible element for the trace norm: if
`‖g_n − f‖₁ → 0`, then eventually `Δ(g_n) < Δ(f) + ε`. -/
@[montpellier "1, 28–29"]
theorem eventually_fkDetμ_lt {μ : Measure α} {f : α → ℝ} {g : ℕ → α → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᵐ x ∂μ, δ ≤ |f x|) (hlf : Integrable (fun x => Real.log |f x|) μ)
    (hg : ∀ n, ∀ᵐ x ∂μ, g n x ≠ 0) (hlg : ∀ n, Integrable (fun x => Real.log |g n x|) μ)
    (hgf : ∀ n, Integrable (fun x => g n x - f x) μ)
    (hlim : Tendsto (fun n => ∫ x, |g n x - f x| ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, fkDetμ μ (g n) < fkDetμ μ f + ε := by
  have h : Tendsto (fun n => fkDetμ μ f * Real.exp (δ⁻¹ * ∫ x, |g n x - f x| ∂μ)) atTop
      (𝓝 (fkDetμ μ f)) := by
    have := ((Real.continuous_exp.tendsto _).comp (hlim.const_mul δ⁻¹)).const_mul (fkDetμ μ f)
    simpa using this
  filter_upwards [h.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with n hn
  exact (fkDetμ_le hδ hf (hg n) hlf (hlg n) (hgf n)).trans_lt hn

/-- **Prop. 8 in the commutative model**: `Δ(ab) = Δ(a) Δ(b)`. -/
@[montpellier "1, 27–29"]
theorem fkDetμ_mul {μ : Measure α} {a b : α → ℝ} (ha : ∀ᵐ x ∂μ, a x ≠ 0) (hb : ∀ᵐ x ∂μ, b x ≠ 0)
    (hla : Integrable (fun x => Real.log |a x|) μ) (hlb : Integrable (fun x => Real.log |b x|) μ) :
    fkDetμ μ (fun x => a x * b x) = fkDetμ μ a * fkDetμ μ b := by
  rw [fkDetμ, fkDetμ, fkDetμ, ← Real.exp_add, ← integral_add hla hlb]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 hax) (abs_ne_zero.2 hbx)]

/-- On `1 + L¹`: if `x` is integrable and `|1 + x| ≥ δ > 0`, then `log |1 + x|` is integrable,
with `|log |1 + x|| ≤ (1 + δ⁻¹) |x|`. -/
theorem integrable_log_abs_one_add {μ : Measure α} {x : α → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : Integrable x μ) (h : ∀ᵐ t ∂μ, δ ≤ |1 + x t|) :
    Integrable (fun t => Real.log |1 + x t|) μ := by
  refine (hx.norm.const_mul (1 + δ⁻¹)).mono'
    ((Real.measurable_log.comp measurable_abs).comp_aemeasurable
      (aemeasurable_const.add hx.aemeasurable)).aestronglyMeasurable (h.mono fun t ht => ?_)
  have hpos : 0 < |1 + x t| := hδ.trans_le ht
  have hup : Real.log |1 + x t| ≤ |x t| := by
    have := Real.log_le_sub_one_of_pos hpos
    have := abs_add_le 1 (x t)
    rw [abs_one] at this
    linarith
  have hlow : -Real.log |1 + x t| ≤ δ⁻¹ * |x t| := by
    have := log_abs_le_add hδ ht one_ne_zero
    rw [abs_one, Real.log_one, show (1 : ℝ) - (1 + x t) = -x t by ring, abs_neg] at this
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have : 0 ≤ δ⁻¹ * |x t| := mul_nonneg (inv_nonneg.2 hδ.le) (abs_nonneg _)
  constructor <;> nlinarith [abs_nonneg (x t)]

/-- In a finite measure space, an essentially bounded `f` with `|f| ≥ δ > 0` (an invertible
element of `L^∞(μ)`) has an integrable `log |f|`. -/
theorem integrable_log_abs_of_memLp_top {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ᵐ x ∂μ, δ ≤ |f x|) (hfm : MemLp f ⊤ μ) :
    Integrable (fun x => Real.log |f x|) μ := by
  have hfin : eLpNormEssSup f μ < ⊤ := by
    rw [← eLpNorm_exponent_top hfm.aestronglyMeasurable]
    exact hfm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hfin
  refine (integrable_const ((C : ℝ) + |Real.log δ|)).mono'
    ((Real.measurable_log.comp measurable_abs).comp_aemeasurable
      hfm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hf, Filter.eventually_map.1 hC] with x hx hCx
  have hCx' : |f x| ≤ C := by
    rw [← Real.norm_eq_abs, ← coe_nnNorm]
    exact_mod_cast hCx
  have hpos := hδ.trans_le hx
  rw [Real.norm_eq_abs, abs_le]
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  constructor
  · have := Real.log_le_log hδ hx
    have := neg_abs_le (Real.log δ)
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    have := abs_nonneg (Real.log δ)
    linarith

end General

/-! ## The semifinite algebra `L^∞[0, ∞[` -/

/-- The determinant of the semifinite algebra `L^∞[0, ∞[` (trace `∫₀^∞`) on `1 + L¹`:
`Δ(1 + x) = exp ∫₀^∞ log |1 + x|`. -/
noncomputable def fkDetS (x : ℝ → ℝ) : ℝ := fkDetμ (volume.restrict (Ici 0)) fun t => 1 + x t

/-- **Prop. 8, semifinite commutative model**: for `x, y ∈ L¹[0, ∞[` with `1 + x`, `1 + y`
invertible, `Δ((1 + x)(1 + y)) = Δ(1 + x) Δ(1 + y)`. -/
@[montpellier "1, 27–29"]
theorem fkDetS_mul {x y : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hx : IntegrableOn x (Ici 0))
    (hy : IntegrableOn y (Ici 0)) (hx' : ∀ t, δ ≤ |1 + x t|) (hy' : ∀ t, δ ≤ |1 + y t|) :
    fkDetμ (volume.restrict (Ici 0)) (fun t => (1 + x t) * (1 + y t)) = fkDetS x * fkDetS y :=
  fkDetμ_mul (ae_of_all _ fun t => abs_pos.1 (hδ.trans_le (hx' t)))
    (ae_of_all _ fun t => abs_pos.1 (hδ.trans_le (hy' t)))
    (integrable_log_abs_one_add hδ hx (ae_of_all _ hx'))
    (integrable_log_abs_one_add hδ hy (ae_of_all _ hy'))

/-- **Upper semicontinuity, semifinite model**: on `1 + L¹[0, ∞[`, if `1 + x` is invertible,
`|1 + x| ≥ δ > 0`, and `‖x_n − x‖₁ → 0` with every `1 + x_n` invertible, then eventually
`Δ(1 + x_n) < Δ(1 + x) + ε`. -/
@[montpellier "1, 28–29"]
theorem eventually_fkDetS_lt {x : ℝ → ℝ} {xs : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : IntegrableOn x (Ici 0)) (hx' : ∀ t, δ ≤ |1 + x t|)
    (hxs : ∀ n, IntegrableOn (xs n) (Ici 0))
    (hxs' : ∀ n, ∃ δn > 0, ∀ t, δn ≤ |1 + xs n t|)
    (hlim : Tendsto (fun n => ∫ t in Ici 0, |xs n t - x t|) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, fkDetS (xs n) < fkDetS x + ε := by
  refine eventually_fkDetμ_lt hδ (ae_of_all _ hx') (integrable_log_abs_one_add hδ hx
    (ae_of_all _ hx')) (fun n => ?_) (fun n => ?_) (fun n => ?_) ?_ hε
  · obtain ⟨δn, hδn, h⟩ := hxs' n
    exact ae_of_all _ fun t => abs_pos.1 (hδn.trans_le (h t))
  · obtain ⟨δn, hδn, h⟩ := hxs' n
    exact integrable_log_abs_one_add hδn (hxs n) (ae_of_all _ h)
  · refine ((hxs n).sub hx).congr (ae_of_all _ fun t => ?_)
    simp
  · simpa using hlim

/-- In `L^∞[0, 1]`: upper semicontinuity at an invertible `f` for the trace norm. With
`not_continuous_fkDet`, `Δ` is upper semicontinuous but not continuous there. -/
@[montpellier "1, 28–29"]
theorem eventually_fkDet_lt {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x, δ ≤ |f x|) (hfm : MemLp f ⊤ (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : ∀ n, ∃ δn > 0, ∀ x, δn ≤ |g n x|) (hgm : ∀ n, MemLp (g n) ⊤ (volume.restrict (Icc 0 1)))
    (hlim : Tendsto (fun n => ∫ x in Icc 0 1, |g n x - f x|) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, fkDet (g n) < fkDet f + ε := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine eventually_fkDetμ_lt hδ (ae_of_all _ hf)
    (integrable_log_abs_of_memLp_top hδ (ae_of_all _ hf) hfm) (fun n => ?_) (fun n => ?_)
    (fun n => ((hgm n).integrable le_top).sub (hfm.integrable le_top)) hlim hε
  · obtain ⟨δn, hδn, h⟩ := hg n
    exact ae_of_all _ fun t => abs_pos.1 (hδn.trans_le (h t))
  · obtain ⟨δn, hδn, h⟩ := hg n
    exact integrable_log_abs_of_memLp_top hδn (ae_of_all _ h) (hgm n)

end Grothendieck.Folder1DeterminantContinuity
