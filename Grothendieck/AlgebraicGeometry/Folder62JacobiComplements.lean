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
# Folder 62, pages 65–94: periods, poles and values of `σᵢ/σ`, `sn`, `cn`, `dn`

Complements to `Folder62Jacobi` and `Folder62JacobiModulus`, with the same notation.

## Main results

* `p71_poles`, `p94_poles`: the functions tend to `∞` at their poles; residues at `±ω₁`.
* `p78_zeros`: the zeros of `℘'`; the values `eᵢ` are taken twice at the `ωᵢ` and are distinct.
* `p68_sigma_values`: values at `ω₂`, `ω₃` through `σ`.
* `p93_degenerate_dn`: `dn = 1` for `k = 0`.
* `p65_independent`: `sn` depends only on `k²`, not on the lattice.
* `p84_periods`, `p94_periods`: the exact period groups of the `σᵢ/σ` and of `sn`, `cn`, `dn`.
* `p94_orders`: orders 2 and 4 of `sn`, `cn`, `dn`.

## References

* A. Grothendieck, folder 62, pp. 65–94; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62JacobiComplements

open Complex PeriodPair Filter Folder62Zeta Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair} {a b c : ℂ}

/-! ### Poles -/

/-- If `(z − p)f(z)` has a nonzero limit at `p`, then `f` tends to `∞` at `p`. -/
theorem tendsto_cobounded_of_residue {f : ℂ → ℂ} {p r : ℂ} (hr : r ≠ 0)
    (h : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 r)) :
    Tendsto f (𝓝[≠] p) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z => ‖(z - p)⁻¹‖) (𝓝[≠] p) atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : ContinuousAt (fun z : ℂ => z - p) p := by fun_prop
      have h := this.tendsto
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
  refine (Tendsto.pos_mul_atTop (norm_pos_iff.2 hr) h.norm h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : z - p ≠ 0 := sub_ne_zero.2 hz
  rw [← norm_mul]
  congr 1
  field_simp

/-- Then `f` is not differentiable at `p`, whatever its value there. -/
theorem not_differentiableAt_of_residue {f : ℂ → ℂ} {p r : ℂ} (hr : r ≠ 0)
    (h : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 r)) : ¬ DifferentiableAt ℂ f p := by
  intro hd
  have h3 : ContinuousAt (fun z => (z - p) * f z) p :=
    (continuousAt_id.sub continuousAt_const).mul hd.continuousAt
  have h4 := h3.tendsto
  rw [sub_self, zero_mul] at h4
  exact hr (tendsto_nhds_unique h (h4.mono_left nhdsWithin_le_nhds))

/-- The residue of `σ_b/σₐ` at the pole `a + 2ma + 2nb` is `(−1)^{m + n}` times that at `a`. -/
theorem tendsto_cnAt_period (T : IsTriple L a b c) (m n : ℤ) :
    Tendsto (fun z => (z - (a + (2 * m * a + 2 * n * b))) * cnAt L a b z)
      (𝓝[≠] (a + (2 * m * a + 2 * n * b))) (𝓝 ((-1) ^ (m + n) * resAt L a b c)) := by
  refine tendsto_sub_mul (g := fun u => (-1) ^ (m + n) * cnAt L a b (u + a))
    (.of_forall fun u => ?_) ?_
  · rw [← add_assoc, T.cnAt_add_period]
  · have hm : Tendsto (fun u : ℂ => u + a) (𝓝[≠] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun u : ℂ => u + a) 0 := by fun_prop
        have h := this.tendsto
        rw [zero_add] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz hz'
        exact hz (by simpa using hz')
    refine ((T.tendsto_cnAt.comp hm).const_mul ((-1) ^ (m + n))).congr fun u => ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    ring

/-- **Page 71** (also pp. 68–69), the poles of `cn₁` and `dn₁`, for any lattice: they are the
`ω₁ + 2mω₁ + 2nω₂`, simple; the residues there are `(−1)^{m + n}` times `ε/(k₁sn₁ω₂)` for `cn₁`
and `(−1)^m` times `−ε/(k₁sn₁ω₃)` for `dn₁`, with `ε² = −1` as in `p71_zeros_poles`. In particular
the residues at `−ω₁` (`m = −1`, `n = 0`) are opposite to those at `ω₁`. -/
@[montpellier "62, 71", montpellier "62, 68", montpellier "62, 69"]
theorem p71_poles (L : PeriodPair) :
    (∀ z, ¬ DifferentiableAt ℂ (cn₁ L) z ↔
      ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)) ∧
    (∀ z, ¬ DifferentiableAt ℂ (dn₁ L) z ↔
      ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)) ∧
    ∃ ε : ℂ, ε ^ 2 = -1 ∧
      (∀ m n : ℤ, Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * cn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)))
          (𝓝 ((-1) ^ (m + n) * (ε / (k₁ L * sn₁ L (hω₂ L)))))) ∧
      (∀ m n : ℤ, Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * dn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)))
          (𝓝 ((-1) ^ m * (-ε / (k₁ L * sn₁ L (hω₃ L)))))) ∧
      Tendsto (fun z => (z - -hω₁ L) * cn₁ L z) (𝓝[≠] (-hω₁ L))
        (𝓝 (-(ε / (k₁ L * sn₁ L (hω₂ L))))) ∧
      Tendsto (fun z => (z - -hω₁ L) * dn₁ L z) (𝓝[≠] (-hω₁ L))
        (𝓝 (-(-ε / (k₁ L * sn₁ L (hω₃ L))))) := by
  have T := triple L
  have h1 := T.resAt_eq
  have h2 := T.swap.resAt_eq
  rw [T.epsAt_swap] at h2
  have hc : ∀ m n : ℤ,
      Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * cn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)))
          (𝓝 ((-1) ^ (m + n) * resAt L (hω₁ L) (hω₂ L) (hω₃ L))) := tendsto_cnAt_period T
  have hd : ∀ m n : ℤ,
      Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * dn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)))
          (𝓝 ((-1) ^ m * resAt L (hω₁ L) (hω₃ L) (hω₂ L))) := by
    intro m n
    have h := tendsto_cnAt_period T.swap (m - n) (-n)
    have e : (2 * ((m - n : ℤ) : ℂ) * hω₁ L + 2 * ((-n : ℤ) : ℂ) * hω₃ L) =
        2 * m * hω₁ L + 2 * n * hω₂ L := by
      push_cast; linear_combination -2 * (n : ℂ) * T.sum
    have e2 : (-1 : ℂ) ^ (m - n + -n) = (-1) ^ m := by
      rw [show m - n + -n = m + 2 * -n by ring, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rwa [e, e2] at h
  have hz : ∀ z, z + hω₁ L ∉ L.lattice →
      ¬ ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L) :=
    fun z h h' => h ((add_mem_iff L z).2 h')
  have hs : ∀ k : ℤ, ((-1 : ℂ)) ^ k ≠ 0 := fun k => zpow_ne_zero k (by norm_num)
  refine ⟨fun z => ⟨fun h => ?_, ?_⟩, fun z => ⟨fun h => ?_, ?_⟩,
    epsAt L (hω₁ L) (hω₂ L) (hω₃ L), T.epsAt_sq, ?_⟩
  · by_contra h'
    exact h (T.ha.differentiableAt_cnAt _ fun h1 => h' ((add_mem_iff L z).1 h1))
  · rintro ⟨m, n, rfl⟩
    exact not_differentiableAt_of_residue (mul_ne_zero (hs _) T.resAt_ne_zero) (hc m n)
  · by_contra h'
    exact h (T.ha.differentiableAt_cnAt _ fun h1 => h' ((add_mem_iff L z).1 h1))
  · rintro ⟨m, n, rfl⟩
    exact not_differentiableAt_of_residue (mul_ne_zero (hs _) T.swap.resAt_ne_zero) (hd m n)
  · have e : hω₁ L + (2 * ((-1 : ℤ) : ℂ) * hω₁ L + 2 * ((0 : ℤ) : ℂ) * hω₂ L) = -hω₁ L := by
      push_cast; ring
    have c1 := hc (-1) 0
    have d1 := hd (-1) 0
    rw [e] at c1 d1
    rw [h1] at hc c1
    rw [h2] at hd d1
    have e3 : (-1 : ℂ) ^ (-1 + 0 : ℤ) = -1 := by norm_num
    have e4 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    rw [e3, neg_one_mul] at c1
    rw [e4, neg_one_mul] at d1
    exact ⟨hc, hd, c1, d1⟩

/-- **Page 94**, the table of the values, columns `iK'` and `3iK'` (`iK' = ω₁`): `sn`, `cn`, `dn`
tend to `∞` there, and are not differentiable there. This holds for any lattice. -/
@[montpellier "62, 94"]
theorem p94_poles (L : PeriodPair) : ∀ f ∈ ({sn₁ L, cn₁ L, dn₁ L} : Set (ℂ → ℂ)),
    ∀ p ∈ ({hω₁ L, 3 * hω₁ L} : Set ℂ),
      Tendsto f (𝓝[≠] p) (Bornology.cobounded ℂ) ∧ ¬ DifferentiableAt ℂ f p := by
  have T := triple L
  have hs : ∀ k : ℤ, ((-1 : ℂ)) ^ k ≠ 0 := fun k => zpow_ne_zero k (by norm_num)
  have key : ∀ f ∈ ({sn₁ L, cn₁ L, dn₁ L} : Set (ℂ → ℂ)), ∀ m : ℤ, ∃ r : ℂ, r ≠ 0 ∧
      Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * (0 : ℤ) * hω₂ L))) * f z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * (0 : ℤ) * hω₂ L))) (𝓝 r) := by
    obtain ⟨-, -, ε, hε, hc, hd, -, -⟩ := p71_poles L
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
    intro f hf m
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, div_ne_zero (hs 0) hk, (p70_zeros_poles L).2.2.1 m 0⟩
    · exact ⟨_, mul_ne_zero (hs _) (div_ne_zero hε0 (mul_ne_zero hk T.snAt_ne_zero)), hc m 0⟩
    · exact ⟨_, mul_ne_zero (hs _) (div_ne_zero (neg_ne_zero.2 hε0)
        (mul_ne_zero hk T.swap.snAt_ne_zero)), hd m 0⟩
  intro f hf p hp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, hω₁ L + (2 * m * hω₁ L + 2 * (0 : ℤ) * hω₂ L) = p := by
    rcases hp with rfl | rfl
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
  obtain ⟨r, hr, h⟩ := key f hf m
  rw [hm] at h
  exact ⟨tendsto_cobounded_of_residue hr h, not_differentiableAt_of_residue hr h⟩

/-! ### The zeros of `℘'` and the `eᵢ` (page 78) -/

theorem IsHalf.weierstrassP_eq_iff (h : IsHalf L a) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘[L] z = ℘[L] a ↔ z - a ∈ L.lattice := by
  rw [← sub_eq_zero, h.weierstrassP_sub_e hz, sq_eq_zero_iff, div_eq_zero_iff,
    or_iff_left (weierstrassSigma_ne_zero L hz), h.sigmaAt_eq_zero_iff, h.sub_mem_iff]

theorem IsTriple.second_deriv (T : IsTriple L a b c) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 2 * ((℘[L] z - ℘[L] a) * (℘[L] z - ℘[L] b) +
      (℘[L] z - ℘[L] b) * (℘[L] z - ℘[L] c) + (℘[L] z - ℘[L] c) * (℘[L] z - ℘[L] a)) := by
  obtain ⟨h1, h2, -⟩ := T.e_sum
  rw [Folder62Classical.p61_second_derivative L hz, h2]
  linear_combination 4 * ℘[L] z * h1

/-- **Page 78**: off the periods, the zeros of `℘'` are the homologues of `ω₁`, `ω₂`, `ω₃` (the
page has `ω₃ = ω₁ + ω₂`, here `ω₃ = −ω₁ − ω₂`, which differs by a period); `eᵢ = ℘ωᵢ` is taken at
the homologues of `ωᵢ` only, and there twice (`℘'ωᵢ = 0`, `℘''ωᵢ ≠ 0`); the `eᵢ` are distinct. -/
@[montpellier "62, 78"]
theorem p78_zeros (L : PeriodPair) :
    (∀ z ∉ L.lattice, ℘'[L] z = 0 ↔
      z - hω₁ L ∈ L.lattice ∨ z - hω₂ L ∈ L.lattice ∨ z - hω₃ L ∈ L.lattice) ∧
    (∀ w ∈ ({hω₁ L, hω₂ L, hω₃ L} : Set ℂ),
      (∀ z ∉ L.lattice, ℘[L] z = ℘[L] w ↔ z - w ∈ L.lattice) ∧
        ℘'[L] w = 0 ∧ deriv ℘'[L] w ≠ 0) ∧
    e₁ L ≠ e₂ L ∧ e₂ L ≠ e₃ L ∧ e₃ L ≠ e₁ L := by
  have T := triple L
  have hzero : ∀ z ∉ L.lattice, ℘'[L] z = 0 ↔
      z - hω₁ L ∈ L.lattice ∨ z - hω₂ L ∈ L.lattice ∨ z - hω₃ L ∈ L.lattice := by
    intro z hz
    rw [← sq_eq_zero_iff, T.derivWeierstrassP_sq hz, mul_eq_zero, mul_eq_zero, mul_eq_zero,
      or_iff_right (by norm_num : ¬ (4 : ℂ) = 0), sub_eq_zero, sub_eq_zero, sub_eq_zero,
      IsHalf.weierstrassP_eq_iff T.ha hz, IsHalf.weierstrassP_eq_iff T.hb hz,
      IsHalf.weierstrassP_eq_iff T.hc hz, or_assoc]
  have hd : ∀ {a b c}, IsTriple L a b c → deriv ℘'[L] a ≠ 0 := by
    intro a b c T
    rw [IsTriple.second_deriv T T.ha.notMem, show 2 * ((℘[L] a - ℘[L] a) * (℘[L] a - ℘[L] b) +
      (℘[L] a - ℘[L] b) * (℘[L] a - ℘[L] c) + (℘[L] a - ℘[L] c) * (℘[L] a - ℘[L] a)) =
      2 * ((℘[L] b - ℘[L] a) * (℘[L] c - ℘[L] a)) by ring]
    exact mul_ne_zero two_ne_zero (mul_ne_zero T.e_ne T.swap.e_ne)
  refine ⟨hzero, ?_, fun h => T.e_ne (sub_eq_zero.2 h.symm),
    fun h => T.rot.e_ne (sub_eq_zero.2 h.symm), fun h => T.rot.rot.e_ne (sub_eq_zero.2 h.symm)⟩
  rintro w (rfl | rfl | rfl)
  · exact ⟨fun z hz => IsHalf.weierstrassP_eq_iff T.ha hz,
      (hzero _ T.ha.notMem).2 (Or.inl (by simp)), hd T⟩
  · exact ⟨fun z hz => IsHalf.weierstrassP_eq_iff T.hb hz,
      (hzero _ T.hb.notMem).2 (Or.inr (Or.inl (by simp))), hd T.rot⟩
  · exact ⟨fun z hz => IsHalf.weierstrassP_eq_iff T.hc hz,
      (hzero _ T.hc.notMem).2 (Or.inr (Or.inr (by simp))), hd T.rot.rot⟩

/-! ### Values through `σ` (pages 68–69) -/

/-- **Pages 68–69**: with `e₂ − e₁ = 1`, `sn ω₂ = 1` and `(ω₁, ω₂)` direct, the values
`cn'ω₂ = −e^{η₂ω₂}/σ²ω₂`, `cn ω₃ = (i/k)e^{η₂ω₂}/σ²ω₂`, `dn'ω₃ = i e^{η₂ω₂}/σ²ω₂`,
`dn ω₂ = e^{η₂ω₂}/σ²ω₂`, whose squares are `1 − k²`, `−(1 − k²)/k²`, `−(1 − k²)`, `1 − k²`. The
transcription reads « `σ'ω₂` » in the denominators; it is `σ²ω₂`, as for `k` (`p70_sn₁`). -/
@[montpellier "62, 68", montpellier "62, 69"]
theorem p68_sigma_values (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1)
    (h : 0 < (L.ω₂ / L.ω₁).im) {E : ℂ}
    (hE : E = exp (η L (hω₂ L) * hω₂ L) / weierstrassSigma L (hω₂ L) ^ 2) :
    dn₁ L (hω₂ L) = E ∧ HasDerivAt (cn₁ L) (-E) (hω₂ L) ∧ cn₁ L (hω₃ L) = I / k₁ L * E ∧
      HasDerivAt (dn₁ L) (I * E) (hω₃ L) ∧ E ^ 2 = 1 - k₁ L ^ 2 := by
  have T := triple L
  obtain ⟨-, ⟨h2, h3, -⟩, ⟨h4, -⟩, h5, h6⟩ := p68_values hL h1 h
  have key : dn₁ L (hω₂ L) = E := by
    have s1 := T.ha.sigma_ne_zero
    have s2 := T.hb.sigma_ne_zero
    have s3 := T.hc.sigma_ne_zero
    have h7 : snAt L (hω₁ L) (hω₂ L) = 1 := h1
    rw [T.snAt_eq, div_eq_iff s3, one_mul] at h7
    have e : exp (-weierstrassZeta L (hω₃ L) * hω₂ L) =
        exp (weierstrassZeta L (hω₁ L) * hω₂ L) * exp (weierstrassZeta L (hω₂ L) * hω₂ L) := by
      rw [← exp_add]; congr 1; linear_combination -hω₂ L * T.zeta_sum
    have e' : exp (-weierstrassZeta L (hω₁ L) * hω₂ L) =
        (exp (weierstrassZeta L (hω₁ L) * hω₂ L))⁻¹ := by rw [← exp_neg, neg_mul]
    rw [hE, dn₁, cnAt, sigmaAt_eq, sigmaAt_eq,
      show hω₂ L + hω₃ L = -hω₁ L by linear_combination T.sum,
      show hω₂ L + hω₁ L = -hω₃ L by linear_combination T.sum, weierstrassSigma_neg,
      weierstrassSigma_neg, e, e', η, ← h7]
    have e1 := Complex.exp_ne_zero (weierstrassZeta L (hω₁ L) * hω₂ L)
    field_simp
  rw [key] at h2 h3 h4 h6
  rw [h6] at h5
  exact ⟨key, h2, h4, h5, h3⟩

/-! ### The case `k = 0` for `dn` (page 93) -/

/-- **Page 93** (« Dégénérescence », `k = 0`), `dn = 1`: a function continuous at `0`, with value
`1` there and square `1 − k²sn²` for `k = 0`, whatever `sn` is, is `1` near `0`. No lattice has
`k = 0`. -/
@[montpellier "62, 93"]
theorem p93_degenerate_dn {f s : ℂ → ℂ} (hf : ContinuousAt f 0) (f0 : f 0 = 1)
    (h : ∀ᶠ z in 𝓝 0, f z ^ 2 = 1 - 0 ^ 2 * s z ^ 2) : f =ᶠ[𝓝 0] fun _ => 1 := by
  have hc : ContinuousAt (fun z => f z + 1) 0 := hf.add continuousAt_const
  have hne := hc.eventually_ne (y := 0) (by rw [f0]; norm_num)
  filter_upwards [h, hne] with z h1 h2
  refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (f z - 1) * (f z + 1) = 0)).resolve_right h2)
  linear_combination h1

/-! ### Uniqueness of `sn` for a given `k` (page 65) -/

/-- **Page 65**: two lattices with `e₂ − e₁ = 1` and the same `k²` have the same function `sn`, off
the poles of both: `sn` depends on `k²` only (`p65_unique` and analytic continuation). -/
@[montpellier "62, 65"]
theorem p65_independent {L L' : PeriodPair} (hL : IsLegendre L) (hL' : IsLegendre L')
    (hk : k₁ L ^ 2 = k₁ L' ^ 2) {z : ℂ} (hz : z + hω₁ L ∉ L.lattice)
    (hz' : z + hω₁ L' ∉ L'.lattice) : sn₁ L z = sn₁ L' z := by
  have A := (triple L).ha
  have A' := (triple L').ha
  have hcount : ∀ M : PeriodPair, {w : ℂ | w + hω₁ M ∈ M.lattice}.Countable := fun M =>
    (Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := M.lattice))).preimage
      (add_left_injective (hω₁ M))
  have hU : IsPreconnected ({w : ℂ | w + hω₁ L ∈ L.lattice} ∪
      {w | w + hω₁ L' ∈ L'.lattice})ᶜ :=
    (((hcount L).union (hcount L')).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h0 : (0 : ℂ) ∈ ({w : ℂ | w + hω₁ L ∈ L.lattice} ∪ {w | w + hω₁ L' ∈ L'.lattice})ᶜ := by
    rintro (h | h)
    · exact A.zero_mem_domain h
    · exact A'.zero_mem_domain h
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (A.analyticOnNhd_snAt.mono fun w hw h => (hw : ¬ _) (Or.inl h))
    (A'.analyticOnNhd_snAt.mono fun w hw h => (hw : ¬ _) (Or.inr h)) hU h0 ?_
    (show z ∈ _ from ?_)
  · refine p65_unique hL' (analyticAt_sn₁ L) (snAt_zero _) A.hasDerivAt_snAt_zero ?_
    filter_upwards [eventually_sn₁ hL] with w hw
    rw [← hk]; exact hw
  · rintro (h | h)
    · exact hz h
    · exact hz' h

/-! ### Period groups (pages 84 and 94) -/

theorem even_of_neg_one_zpow {n : ℤ} (h : (-1 : ℂ) ^ n = 1) : Even n := by
  rcases Int.even_or_odd n with h' | h'
  · exact h'
  · rw [h'.neg_one_zpow] at h
    norm_num at h

theorem IsTriple.sigmaDiv_sq (T : IsTriple L a b c) {z : ℂ} (hz : z ∉ L.lattice) :
    (sigmaAt L a z / weierstrassSigma L z) ^ 2 = ℘[L] z - ℘[L] a :=
  (T.ha.weierstrassP_sub_e hz).symm

/-- The period group of `σₐ/σ`, when `2a`, `2b` generate the lattice. -/
theorem IsTriple.sigmaDiv_period_iff (T : IsTriple L a b c)
    (hg : ∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * a + 2 * n * b) (p : ℂ) :
    (∀ u, sigmaAt L a (u + p) / weierstrassSigma L (u + p) =
      sigmaAt L a u / weierstrassSigma L u) ↔ ∃ m n : ℤ, p = m * (2 * a) + n * (4 * b) := by
  have hp : Function.Periodic (fun u => sigmaAt L a u / weierstrassSigma L u) (2 * a) :=
    fun u => (p84_sigma_i L T u).2.2.2.2.1
  have hq : ∀ u, sigmaAt L a (u + 2 * b) / weierstrassSigma L (u + 2 * b) =
      -(sigmaAt L a u / weierstrassSigma L u) := fun u => (p84_sigma_i L T u).2.2.2.2.2
  have hadd : ∀ (m n : ℤ) (u : ℂ),
      sigmaAt L a (u + (2 * m * a + 2 * n * b)) /
        weierstrassSigma L (u + (2 * m * a + 2 * n * b)) =
      (-1) ^ n * (sigmaAt L a u / weierstrassSigma L u) := by
    intro m n u
    have h1 := antiperiodic_int (f := fun u => sigmaAt L a u / weierstrassSigma L u) hq n
      (u + m * (2 * a))
    have h2 := hp.int_mul m u
    beta_reduce at h1 h2
    rw [h2] at h1
    rw [← h1]
    ring_nf
  constructor
  · intro h
    -- `℘ − eₐ` has the period `p` where defined, and the values of the `eᵢ` force `p ∈ L`
    have hpL : p ∈ L.lattice := by
      by_contra hpL
      have h0 := h 0
      rw [zero_add, (weierstrassSigma_eq_zero_iff L).2 (zero_mem _), div_zero,
        div_eq_zero_iff, or_iff_left (weierstrassSigma_ne_zero L hpL),
        T.ha.sigmaAt_eq_zero_iff] at h0
      have hbp : b + p ∉ L.lattice := fun h1 => T.add_notMem (by
        have := add_mem (sub_mem h1 h0) T.ha.two_mem
        rwa [show b + p - (p + a) + 2 * a = a + b by ring] at this)
      have h1 := congrArg (· ^ 2) (h b)
      simp only [IsTriple.sigmaDiv_sq T hbp, IsTriple.sigmaDiv_sq T T.hb.notMem] at h1
      have h2 : ℘[L] (b + p) = ℘[L] c := by
        have := L.weierstrassP_add_coe (-c) ⟨p + a - 2 * a, sub_mem h0 T.ha.two_mem⟩
        rw [L.weierstrassP_neg] at this
        rw [← this]
        congr 1
        change b + p = -c + (p + a - 2 * a)
        linear_combination T.sum
      exact T.rot.e_ne (by rw [← h2]; linear_combination h1)
    obtain ⟨m, n, rfl⟩ := hg p hpL
    have h1 := (hadd m n b).symm.trans (h b)
    have h2 : sigmaAt L a b / weierstrassSigma L b ≠ 0 :=
      div_ne_zero (fun h => T.add_notMem (by
        rw [add_comm]; exact T.ha.sigmaAt_eq_zero_iff.1 h)) T.hb.sigma_ne_zero
    obtain ⟨k, rfl⟩ := even_of_neg_one_zpow (mul_right_cancel₀ h2 (h1.trans (one_mul _).symm))
    exact ⟨m, k, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩ u
    have h1 := hadd m (2 * n) u
    rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul] at h1
    rw [← h1]
    congr 2 <;> · push_cast; ring_nf

theorem gen₁₂ (L : PeriodPair) :
    ∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * hω₁ L + 2 * n * hω₂ L :=
  fun p => (mem_lattice_iff L p).1

theorem gen₁₃ (L : PeriodPair) :
    ∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * hω₁ L + 2 * n * hω₃ L := by
  intro p hp
  obtain ⟨m, n, rfl⟩ := gen₁₂ L p hp
  exact ⟨m - n, -n, by push_cast; linear_combination 2 * (n : ℂ) * (triple L).sum⟩

theorem gen₂₃ (L : PeriodPair) :
    ∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * hω₂ L + 2 * n * hω₃ L := by
  intro p hp
  obtain ⟨m, n, rfl⟩ := gen₁₂ L p hp
  exact ⟨n - m, -m, by push_cast; linear_combination 2 * (m : ℂ) * (triple L).sum⟩

theorem gen₃₁ (L : PeriodPair) :
    ∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * hω₃ L + 2 * n * hω₁ L := by
  intro p hp
  obtain ⟨m, n, rfl⟩ := gen₁₃ L p hp
  exact ⟨n, m, by ring⟩

/-- **Page 84**: `√(℘u − e₁) = σ₁u/σu` has « `2ω₁`, `4ω₂` comme système fondamental de périodes »,
`√(℘u − e₂)` has `2ω₂`, `4ω₃`, and `√(℘u − e₃)` has `2ω₃`, `4ω₁`: the periods are exactly the
integral combinations of these two. (They are independent over `ℝ`, as `ω₁`, `ω₂` are.) -/
@[montpellier "62, 84"]
theorem p84_periods (L : PeriodPair) (p : ℂ) :
    ((∀ u, sigmaAt L (hω₁ L) (u + p) / weierstrassSigma L (u + p) =
        sigmaAt L (hω₁ L) u / weierstrassSigma L u) ↔
      ∃ m n : ℤ, p = m * (2 * hω₁ L) + n * (4 * hω₂ L)) ∧
    ((∀ u, sigmaAt L (hω₂ L) (u + p) / weierstrassSigma L (u + p) =
        sigmaAt L (hω₂ L) u / weierstrassSigma L u) ↔
      ∃ m n : ℤ, p = m * (2 * hω₂ L) + n * (4 * hω₃ L)) ∧
    ((∀ u, sigmaAt L (hω₃ L) (u + p) / weierstrassSigma L (u + p) =
        sigmaAt L (hω₃ L) u / weierstrassSigma L u) ↔
      ∃ m n : ℤ, p = m * (2 * hω₃ L) + n * (4 * hω₁ L)) :=
  have T := triple L
  ⟨IsTriple.sigmaDiv_period_iff T (gen₁₂ L) p,
    IsTriple.sigmaDiv_period_iff T.rot (gen₂₃ L) p,
    IsTriple.sigmaDiv_period_iff T.rot.rot (gen₃₁ L) p⟩

/-- **Page 94**, the columns « périodes » (`K = ω₂`, `iK' = ω₁`, `K'' = ω₃`), for any lattice: the
periods of `sn` are exactly the combinations of `4K`, `2iK'`, those of `cn` the combinations of
`4K`, `−2K''`, those of `dn` the combinations of `2K`, `4iK'`; so these are the « périodes
propres » of the three functions. -/
@[montpellier "62, 94"]
theorem p94_periods (L : PeriodPair) (p : ℂ) :
    ((sn₁ L).Periodic p ↔ ∃ m n : ℤ, p = m * (4 * hω₂ L) + n * (2 * hω₁ L)) ∧
    ((cn₁ L).Periodic p ↔ ∃ m n : ℤ, p = m * (4 * hω₂ L) + n * (-2 * hω₃ L)) ∧
    ((dn₁ L).Periodic p ↔ ∃ m n : ℤ, p = m * (2 * hω₂ L) + n * (4 * hω₁ L)) := by
  have T := triple L
  -- a point where `cn₁` or `dn₁` takes the value `1` is a period of the lattice
  have hone : ∀ {b c}, IsTriple L (hω₁ L) b c → ∀ p, cnAt L (hω₁ L) b p = 1 →
      p ∈ L.lattice := by
    intro b c T p h
    have h0 : p + hω₁ L ∉ L.lattice := fun h1 => by
      rw [cnAt, T.ha.sigmaAt_eq_zero_iff.2 h1, div_zero] at h
      exact zero_ne_one h
    have h1 := cnAt_sq_eq T.ha T.hb h0
    rw [h] at h1
    have h2 : snAt L (hω₁ L) p ^ 2 = 0 :=
      (mul_eq_zero.1 (by linear_combination h1 :
        (℘[L] b - ℘[L] (hω₁ L)) * snAt L (hω₁ L) p ^ 2 = 0)).resolve_left T.e_ne
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
    rw [snAt, div_eq_zero_iff, weierstrassSigma_eq_zero_iff, T.ha.sigmaAt_eq_zero_iff] at h3
    exact h3.resolve_right h0
  have hcn : ∀ {b c}, IsTriple L (hω₁ L) b c →
      (∀ p ∈ L.lattice, ∃ m n : ℤ, p = 2 * m * hω₁ L + 2 * n * b) →
      ((cnAt L (hω₁ L) b).Periodic p ↔ ∃ m n : ℤ, p = m * (4 * b) + n * (-2 * c)) := by
    intro b c T hg
    constructor
    · intro h
      have h1 := h 0
      rw [zero_add, cnAt_zero T.ha T.hb] at h1
      obtain ⟨m, n, rfl⟩ := hg p (hone T p h1)
      have h2 := T.cnAt_add_period m n 0
      rw [zero_add, h1, cnAt_zero T.ha T.hb, mul_one] at h2
      obtain ⟨k, hk⟩ := even_of_neg_one_zpow h2.symm
      have hk' : (m : ℂ) + n = k + k := by exact_mod_cast hk
      refine ⟨k - m, m, ?_⟩
      push_cast
      linear_combination 2 * b * hk' + 2 * (m : ℂ) * T.sum
    · rintro ⟨m, n, rfl⟩ u
      have h2 := T.cnAt_add_period n (2 * m + n) u
      rw [show n + (2 * m + n) = 2 * (n + m) by ring, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul] at h2
      rw [← h2]
      congr 1
      push_cast
      linear_combination -2 * (n : ℂ) * T.sum
  refine ⟨?_, hcn T (gen₁₂ L), ?_⟩
  · have h := (p84_periods L p).1
    have e : (sn₁ L).Periodic p ↔ ∀ u, sigmaAt L (hω₁ L) (u + p) / weierstrassSigma L (u + p) =
        sigmaAt L (hω₁ L) u / weierstrassSigma L u := by
      refine forall_congr' fun u => ?_
      rw [sn₁, sn₁, snAt, snAt, ← inv_div, ← inv_div (sigmaAt L (hω₁ L) u), inv_inj]
    rw [e, h]
    exact ⟨fun ⟨m, n, h⟩ => ⟨n, m, by rw [h]; ring⟩, fun ⟨m, n, h⟩ => ⟨n, m, by rw [h]; ring⟩⟩
  · rw [show dn₁ L = cnAt L (hω₁ L) (hω₃ L) from rfl, hcn T.swap (gen₁₃ L)]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨-2 * m - n, -m, by push_cast; linear_combination 4 * (m : ℂ) * T.sum⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨-n, 2 * n - m, by push_cast; linear_combination 4 * (n : ℂ) * T.sum⟩

/-! ### Orders 2 and 4 (page 94) -/

/-- A point where `(z − p)f(z)` has a nonzero limit is a simple pole. -/
theorem order_of_residue {f : ℂ → ℂ} {p r : ℂ} (hf : MeromorphicAt f p) (hr : r ≠ 0)
    (h : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 r)) : meromorphicOrderAt f p = -1 := by
  have hid : MeromorphicAt (fun z : ℂ => z - p) p := by fun_prop
  have h1 : meromorphicOrderAt (fun z : ℂ => z - p) p = (1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hid]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, .of_forall fun z => by simp⟩
  have h2 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hid.mul hf)).1 ⟨r, hr, h⟩
  rw [meromorphicOrderAt_mul hid hf, h1] at h2
  cases ho : meromorphicOrderAt f p with
  | top => rw [ho] at h2; simp at h2
  | coe n =>
    rw [ho] at h2
    have h3 : (1 : ℤ) + n = 0 := by exact_mod_cast h2
    rw [show n = -1 by omega]
    rfl

/-- The points where `f` is not differentiable, modulo a group `M` of periods. For `sn`, `cn`, `dn`
these are the classes of poles. -/
def poleClasses (f : ℂ → ℂ) (M : AddSubgroup ℂ) : Set (ℂ ⧸ M) :=
  (fun z : ℂ => (z : ℂ ⧸ M)) '' {z | ¬ DifferentiableAt ℂ f z}

theorem ncard_poleClasses {f : ℂ → ℂ} {M : AddSubgroup ℂ} {p a b : ℂ} {φ : ℤ → ℤ → Prop}
    (hf : ∀ z, ¬ DifferentiableAt ℂ f z ↔ ∃ m n : ℤ, z = p + (2 * m * a + 2 * n * b))
    (hM : ∀ m n : ℤ, 2 * m * a + 2 * n * b ∈ M ↔ φ m n) {k : ℕ} (r : Fin k → ℤ × ℤ)
    (hcov : ∀ m n, ∃ i, φ (m - (r i).1) (n - (r i).2))
    (hinj : ∀ i j, φ ((r j).1 - (r i).1) ((r j).2 - (r i).2) → i = j) :
    (poleClasses f M).ncard = k := by
  have key : ∀ m n m' n' : ℤ, (((p + (2 * m * a + 2 * n * b) : ℂ)) : ℂ ⧸ M) =
      ((p + (2 * m' * a + 2 * n' * b) : ℂ) : ℂ ⧸ M) ↔ φ (m' - m) (n' - n) := by
    intro m n m' n'
    rw [QuotientAddGroup.eq, ← hM]
    push_cast
    ring_nf
  have h : poleClasses f M = Set.range fun i : Fin k =>
      ((p + (2 * ((r i).1 : ℂ) * a + 2 * ((r i).2 : ℂ) * b) : ℂ) : ℂ ⧸ M) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨m, n, rfl⟩ := (hf z).1 hz
      obtain ⟨i, hi⟩ := hcov m n
      exact ⟨i, (key _ _ _ _).2 hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (hf _).2 ⟨_, _, rfl⟩, rfl⟩
  rw [h, Set.ncard_range_of_injective fun i j hij => hinj i j ((key _ _ _ _).1 hij), Nat.card_fin]

/-- **Page 94**: « sn, cn, dn sont, pour leurs périodes propres, d'ordre 2 ; pour leurs périodes
communes, d'ordre 4 ». The poles of the three functions are simple; so the order, the number of
poles modulo the periods, is the number of classes of poles. It is `2` modulo the periods `4K`,
`2iK'` of `sn`, `4K`, `−2K''` of `cn`, `2K`, `4iK'` of `dn` (`K = ω₂`, `iK' = ω₁`, `K'' = ω₃`,
`p94_periods`); the common periods are the combinations of `4K` and `4iK'`, and modulo these it is
`4` for each function. For any lattice. The words « propres » and « leurs » are read with
doubt. -/
@[montpellier "62, 94", montpellier "62, 68"]
theorem p94_orders (L : PeriodPair) :
    (∀ f ∈ ({sn₁ L, cn₁ L, dn₁ L} : Set (ℂ → ℂ)), ∀ z, ¬ DifferentiableAt ℂ f z →
      meromorphicOrderAt f z = -1) ∧
    (poleClasses (sn₁ L) (AddSubgroup.closure {4 * hω₂ L, 2 * hω₁ L})).ncard = 2 ∧
    (poleClasses (cn₁ L) (AddSubgroup.closure {4 * hω₂ L, -2 * hω₃ L})).ncard = 2 ∧
    (poleClasses (dn₁ L) (AddSubgroup.closure {2 * hω₂ L, 4 * hω₁ L})).ncard = 2 ∧
    (∀ p, p ∈ AddSubgroup.closure {4 * hω₂ L, 4 * hω₁ L} ↔
      (sn₁ L).Periodic p ∧ (cn₁ L).Periodic p ∧ (dn₁ L).Periodic p) ∧
    ∀ f ∈ ({sn₁ L, cn₁ L, dn₁ L} : Set (ℂ → ℂ)),
      (poleClasses f (AddSubgroup.closure {4 * hω₂ L, 4 * hω₁ L})).ncard = 4 := by
  have T := triple L
  have hs : ∀ k : ℤ, ((-1 : ℂ)) ^ k ≠ 0 := fun k => zpow_ne_zero k (by norm_num)
  obtain ⟨pc, pd, ε, hε, rc, rd, -, -⟩ := p71_poles L
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  obtain ⟨-, ps, rs, -, -⟩ := p70_zeros_poles L
  have mero : ∀ {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g → ∀ z,
      MeromorphicAt (fun u => f u / g u) z := fun hf hg z =>
    (hf.analyticAt z).meromorphicAt.div (hg.analyticAt z).meromorphicAt
  -- the periods in terms of the coordinates
  have qs : ∀ m n : ℤ, (sn₁ L).Periodic (2 * m * hω₁ L + 2 * n * hω₂ L) ↔ Even n := by
    intro m n
    constructor
    · intro h
      have h1 := h (hω₂ L)
      rw [sn₁, T.snAt_add_period] at h1
      exact even_of_neg_one_zpow (mul_right_cancel₀ T.snAt_ne_zero (h1.trans (one_mul _).symm))
    · intro h z
      rw [sn₁, T.snAt_add_period, h.neg_one_zpow, one_mul]
      rfl
  have qc : ∀ m n : ℤ, (cn₁ L).Periodic (2 * m * hω₁ L + 2 * n * hω₂ L) ↔ Even (m + n) := by
    intro m n
    constructor
    · intro h
      have h1 := h 0
      rw [cn₁, T.cnAt_add_period, cnAt_zero T.ha T.hb, mul_one] at h1
      exact even_of_neg_one_zpow (h1.trans (cnAt_zero T.ha T.hb))
    · intro h z
      rw [cn₁, T.cnAt_add_period, h.neg_one_zpow, one_mul]
      rfl
  have qd : ∀ m n : ℤ, (dn₁ L).Periodic (2 * m * hω₁ L + 2 * n * hω₂ L) ↔ Even m := by
    intro m n
    have e : 2 * (m : ℂ) * hω₁ L + 2 * n * hω₂ L =
        2 * ((m - n : ℤ) : ℂ) * hω₁ L + 2 * ((-n : ℤ) : ℂ) * hω₃ L := by
      push_cast; linear_combination 2 * (n : ℂ) * T.sum
    have e2 : Even (m - n + -n) ↔ Even m := by
      rw [show m - n + -n = m - (n + n) by ring, Int.even_sub]
      simp
    rw [e, ← e2]
    constructor
    · intro h
      have h1 := h 0
      rw [dn₁, T.swap.cnAt_add_period, cnAt_zero T.ha T.hc, mul_one] at h1
      exact even_of_neg_one_zpow (h1.trans (cnAt_zero T.ha T.hc))
    · intro h z
      rw [dn₁, T.swap.cnAt_add_period, h.neg_one_zpow, one_mul]
      rfl
  have mem : ∀ {x y p : ℂ}, p ∈ AddSubgroup.closure {x, y} ↔ ∃ m n : ℤ, p = m * x + n * y := by
    intro x y p
    rw [AddSubgroup.mem_closure_pair]
    simp only [zsmul_eq_mul, eq_comm]
  have common : ∀ p, p ∈ AddSubgroup.closure {4 * hω₂ L, 4 * hω₁ L} ↔
      (sn₁ L).Periodic p ∧ (cn₁ L).Periodic p ∧ (dn₁ L).Periodic p := by
    intro p
    rw [mem]
    constructor
    · rintro ⟨m, n, rfl⟩
      rw [show (m : ℂ) * (4 * hω₂ L) + n * (4 * hω₁ L) =
        2 * ((2 * n : ℤ) : ℂ) * hω₁ L + 2 * ((2 * m : ℤ) : ℂ) * hω₂ L by push_cast; ring,
        qs, qc, qd]
      exact ⟨even_two_mul _, (even_two_mul _).add (even_two_mul _), even_two_mul _⟩
    · rintro ⟨h1, -, h3⟩
      obtain ⟨m, n, rfl⟩ := ((p94_periods L p).1).1 h1
      rw [show (m : ℂ) * (4 * hω₂ L) + n * (2 * hω₁ L) =
        2 * (n : ℂ) * hω₁ L + 2 * ((2 * m : ℤ) : ℂ) * hω₂ L by push_cast; ring, qd] at h3
      obtain ⟨k, rfl⟩ := h3
      exact ⟨m, k, by push_cast; ring⟩
  have c4 : ∀ m n : ℤ, ∃ i : Fin 4, Even (m - ((![(0, 0), (1, 0), (0, 1), (1, 1)] :
      Fin 4 → ℤ × ℤ) i).1) ∧ Even (n - ((![(0, 0), (1, 0), (0, 1), (1, 1)] :
      Fin 4 → ℤ × ℤ) i).2) := by
    intro m n
    rcases Int.even_or_odd m with h1 | h1 <;> rcases Int.even_or_odd n with h2 | h2
    · exact ⟨0, by simpa using h1, by simpa using h2⟩
    · exact ⟨2, by simpa using h1, h2.sub_odd odd_one⟩
    · exact ⟨1, h1.sub_odd odd_one, by simpa using h2⟩
    · exact ⟨3, h1.sub_odd odd_one, h2.sub_odd odd_one⟩
  have m4 : ∀ m n : ℤ, 2 * (m : ℂ) * hω₁ L + 2 * n * hω₂ L ∈
      AddSubgroup.closure {4 * hω₂ L, 4 * hω₁ L} ↔ Even m ∧ Even n := by
    intro m n
    rw [common, qs, qc, qd]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, h.1.add h.2, h.1⟩⟩
  have hfour : ∀ {f : ℂ → ℂ}, (∀ z, ¬ DifferentiableAt ℂ f z ↔
      ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)) →
      (poleClasses f (AddSubgroup.closure {4 * hω₂ L, 4 * hω₁ L})).ncard = 4 := fun hf =>
    ncard_poleClasses (φ := fun m n => Even m ∧ Even n) hf m4
      (![(0, 0), (1, 0), (0, 1), (1, 1)] : Fin 4 → ℤ × ℤ) c4 (by decide)
  refine ⟨?_, ?_, ?_, ?_, common, ?_⟩
  · rintro f (rfl | rfl | rfl) z hz
    · obtain ⟨m, n, rfl⟩ := (ps z).1 hz
      exact order_of_residue (mero (differentiable_weierstrassSigma L)
        (differentiable_sigmaAt _) _) (div_ne_zero (hs n) hk) (rs m n)
    · obtain ⟨m, n, rfl⟩ := (pc z).1 hz
      exact order_of_residue (mero (differentiable_sigmaAt _) (differentiable_sigmaAt _) _)
        (mul_ne_zero (hs _) (div_ne_zero hε0 (mul_ne_zero hk T.snAt_ne_zero))) (rc m n)
    · obtain ⟨m, n, rfl⟩ := (pd z).1 hz
      exact order_of_residue (mero (differentiable_sigmaAt _) (differentiable_sigmaAt _) _)
        (mul_ne_zero (hs _) (div_ne_zero (neg_ne_zero.2 hε0)
          (mul_ne_zero hk T.swap.snAt_ne_zero))) (rd m n)
  · refine ncard_poleClasses (φ := fun _ n => Even n) ps (fun m n => ?_)
      (![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) (fun m n => ?_) (by decide)
    · rw [mem, ← (p94_periods L _).1, qs]
    · rcases Int.even_or_odd n with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, h.sub_odd odd_one⟩
  · refine ncard_poleClasses (φ := fun m n => Even (m + n)) pc (fun m n => ?_)
      (![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) (fun m n => ?_) (by decide)
    · rw [mem, ← (p94_periods L _).2.1, qc]
    · rcases Int.even_or_odd (m + n) with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa [add_sub_assoc] using h.sub_odd odd_one⟩
  · refine ncard_poleClasses (φ := fun m _ => Even m) pd (fun m n => ?_)
      (![(0, 0), (1, 0)] : Fin 2 → ℤ × ℤ) (fun m n => ?_) (by decide)
    · rw [mem, ← (p94_periods L _).2.2, qd]
    · rcases Int.even_or_odd m with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, h.sub_odd odd_one⟩
  · rintro f (rfl | rfl | rfl)
    · exact hfour ps
    · exact hfour pc
    · exact hfour pd

end Grothendieck.Folder62JacobiComplements
