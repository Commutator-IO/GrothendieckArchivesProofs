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

## Not formalised

The determinant on a general von Neumann algebra, its multiplicativity (Prop. 8) and the upper
semicontinuity of Fuglede and Kadison that takes the place of continuity. `L^∞[0, 1]` is modelled by functions on `ℝ` integrated over
`[0, 1]`; the trace norm `τ(|a − 1|)` by the integral of `|a − 1|`.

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

end Grothendieck.Folder1DeterminantContinuity
