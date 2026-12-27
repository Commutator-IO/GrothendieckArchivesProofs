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

end Grothendieck.Folder62JacobiComplements
