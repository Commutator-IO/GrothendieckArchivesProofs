/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiComplements
public import Grothendieck.AlgebraicGeometry.Folder62JacobiFirst
public import Grothendieck.AlgebraicGeometry.Folder62JacobiModulus
public import Grothendieck.AlgebraicGeometry.Folder62JacobiReal
import Grothendieck.Attr

/-!
# Folder 62, pages 65, 91 and 93: the inversion problem

* p. 91: `J` takes all values (`p91_J_surjective`), and `g₂`, `g₃` can be taken arbitrary as long as
  `g₂³ − 27g₃² ≠ 0` (`p91_exists_g₂_g₃`). The page deduces the first from the second; here it is
  the other way round.
* Every triple of distinct numbers of sum `0` is `(e₁, e₂, e₃)` for some pair of periods, in this
  order (`p90_exists_e`; p. 90 takes the `eᵢ` as data without stating this).
* p. 65: for `k² ≠ 0, 1` there is a lattice with `e₂ − e₁ = 1` whose `k₁` is `k`, sign included,
  with `sn ω₂ = 1` and the orientation of p. 94 (`p65_exists_lattice`); hence the existence and the
  uniqueness of `sn` for a given `k` (`p65_exists_sn`), and formula (1) starting from `k`
  (`p65_formula_one_of_k`).
* p. 93: for `0 < k < 1` the two integrals `K`, `K'` give such a lattice, with `ω₁ = iK'`,
  `ω₂ = K` (`p93_exists_lattice`).

The image of `J` is open, `J` being holomorphic and not constant (`J(i) = 1`,
`J(½ + i√3/2) = 0`), and closed: `1/J → 0` at `i∞`, since `Δ` is a cusp form and `E₄ → 1`, and the
part of Mathlib's fundamental domain below a given height is compact. For `0 < k < 1`, the
uniqueness of `sn` makes the lattice stable under conjugation, and `sn ω₂ = 1` makes it
rectangular; the order of the `eᵢ` (`p95_real`) tells which half-period is real.

## References

* A. Grothendieck, folder 62, pp. 65–67, 90, 91, 93; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Inversion

open Complex PeriodPair Filter Folder62Classical Folder62Zeta Folder62Jacobi
open scoped Real Topology MatrixGroups Modular

/-! ### Page 91: `J` takes all values -/

/-- `J` of the lattice of `1`, `τ`, as a function on `ℂ` (it is `J` for `Im τ ≠ 0`, `J_eq_Jτ`). -/
noncomputable def Jτ (τ : ℂ) : ℂ :=
  (60 * Gτ 4 τ) ^ 3 / ((60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2)

/-- `J` of a pair of periods is `Jτ` at `τ = ω₂/ω₁`. -/
theorem J_eq_Jτ (L : PeriodPair) : J L = Jτ (L.ω₂ / L.ω₁) := by
  have ht := ω₁_ne_zero L
  have h := p91_homogeneous (L := tauPair (L.ω₂ / L.ω₁) (im_div_ne_zero L)) (L' := L) ht
    (by simp [tauPair]) (by simp [tauPair, mul_div_cancel₀ _ ht])
  rw [h.2.2]
  exact (g_eq_Gτ rfl rfl).2.2

/-- `J` is invariant under `SL(2, ℤ)`, on Mathlib's upper half-plane. -/
theorem Jτ_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) : Jτ (g • τ : UpperHalfPlane) = Jτ τ := by
  have him : 0 < (((g 0 0 : ℤ) * (τ : ℂ) + (g 0 1 : ℤ)) /
      ((g 1 0 : ℤ) * (τ : ℂ) + (g 1 1 : ℤ))).im := by
    have := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply] at this
    simpa using this
  let L := tauPair τ τ.im_pos.ne'
  let L' := directPair _ _ him
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := (p91_modular (L := L) (L' := L') (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1)
    (by simp [L, L', tauPair, directPair]) (by simp [L, L', tauPair, directPair]) hdet).2.2
  rw [J_eq_Jτ, J_eq_Jτ] at h
  have e1 : L'.ω₂ / L'.ω₁ = (g • τ : UpperHalfPlane) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [L', directPair]
  have e2 : L.ω₂ / L.ω₁ = τ := by simp [L, tauPair]
  rwa [e1, e2] at h

/-- `1/J → 0` at `i∞`. -/
theorem tendsto_inv_Jτ :
    Tendsto (fun τ : UpperHalfPlane => (Jτ τ)⁻¹) UpperHalfPlane.atImInfty (𝓝 0) := by
  have h4 := EisensteinSeries.tendsto_E_atImInfty (k := 4)
  have hΔ : Tendsto ModularForm.discriminant UpperHalfPlane.atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hζ : riemannZeta ((4 : ℕ) : ℂ) ≠ 0 := by
    have : riemannZeta ((4 : ℕ) : ℂ) = π ^ 4 / 90 := by exact_mod_cast riemannZeta_four
    rw [this]
    exact div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)) (by norm_num)
  have h := (hΔ.const_mul (4096 * (π : ℂ) ^ 12)).div
    (((h4.const_mul (2 * riemannZeta ((4 : ℕ) : ℂ))).const_mul 60).pow 3)
    (by simpa using hζ)
  rw [mul_zero, zero_div] at h
  refine h.congr fun τ => ?_
  rw [Jτ, inv_div, disc_Gτ, Gτ_eq_E (by norm_num)]
  rfl

/-- `Jτ` is holomorphic on the upper half-plane. -/
theorem differentiableOn_Jτ : DifferentiableOn ℂ Jτ {z | 0 < z.im} := p91_J_holomorphic

/-- `J` is not constant: `J(i) = 1`, `J(½ + i√3/2) = 0`. -/
theorem Jτ_values : Jτ I = 1 ∧ Jτ ρ = 0 := by
  constructor
  · rw [← p92_J_square.2.1, J_eq_Jτ]; simp [square]
  · rw [← p92_J_hexagonal.2.1, J_eq_Jτ]; simp [hex]

/-- The image of the upper half-plane under `J` is open. -/
theorem isOpen_image_Jτ : IsOpen (Jτ '' {z | 0 < z.im}) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hρ : 0 < ρ.im := by rw [ρ_im]; positivity
  rcases (differentiableOn_Jτ.analyticOnNhd hU).is_constant_or_isOpen
    (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
  · have h1 := hw I (by simp)
    have h2 := hw ρ hρ
    rw [Jτ_values.1] at h1
    rw [Jτ_values.2, ← h1] at h2
    exact absurd h2 zero_ne_one
  · exact h _ subset_rfl hU

/-- The image of the upper half-plane under `J` is closed. -/
theorem isClosed_image_Jτ : IsClosed (Jτ '' {z | 0 < z.im}) := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have hR : 0 < ‖v‖ + 1 := by positivity
  have hev := tendsto_inv_Jτ.eventually (Metric.ball_mem_nhds 0 (inv_pos.2 hR))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).1 hev
  have hcont : Continuous fun τ : UpperHalfPlane => Jτ τ :=
    differentiableOn_Jτ.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      fun τ => τ.im_pos
  have hK := (ModularGroup.isCompact_truncatedFundamentalDomain A).image hcont
  have hsub : Jτ '' {z | 0 < z.im} ⊆
      (fun τ : UpperHalfPlane => Jτ τ) '' ModularGroup.truncatedFundamentalDomain A ∪
        ({0} ∪ {w | ‖v‖ + 1 ≤ ‖w‖}) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd ⟨z, hz⟩
    have hgz : Jτ z = Jτ (g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) :=
      (Jτ_smul g ⟨z, hz⟩).symm
    rw [hgz]
    by_cases h : (g • (⟨z, hz⟩ : UpperHalfPlane)).im ≤ A
    · exact Or.inl ⟨_, ⟨hg, h⟩, rfl⟩
    · refine Or.inr ?_
      have h1 := hA _ (not_le.1 h).le
      rw [Set.mem_ofPred_eq, dist_zero_right, norm_inv] at h1
      by_cases h0 : Jτ (g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) = 0
      · exact Or.inl h0
      · exact Or.inr ((inv_lt_inv₀ (norm_pos_iff.2 h0) hR).1 h1).le
  have hcl : IsClosed ((fun τ : UpperHalfPlane => Jτ τ) ''
      ModularGroup.truncatedFundamentalDomain A ∪ ({0} ∪ {w : ℂ | ‖v‖ + 1 ≤ ‖w‖})) :=
    hK.isClosed.union (isClosed_singleton.union (isClosed_le continuous_const continuous_norm))
  rcases closure_minimal hsub hcl hv with ⟨τ, -, h⟩ | h | h
  · exact ⟨τ, τ.im_pos, h⟩
  · exact ⟨ρ, by rw [Set.mem_ofPred_eq, ρ_im]; positivity, Jτ_values.2.trans h.symm⟩
  · have : ‖v‖ + 1 ≤ ‖v‖ := h
    linarith

/-- `Jτ` takes all values on the upper half-plane. -/
theorem image_Jτ : Jτ '' {z | 0 < z.im} = Set.univ :=
  IsClopen.eq_univ ⟨isClosed_image_Jτ, isOpen_image_Jτ⟩ ⟨_, I, by simp, rfl⟩

/-- **Page 91** (« `J(τ)` prend [toutes] les valeurs »; a word is struck out before « les
valeurs »): for every `a ∈ ℂ` there is `τ` with `Im τ > 0` such that `J = g₂³/(g₂³ − 27g₃²)` of the
lattice of `1`, `τ` is `a`. The page deduces this from the arbitrary choice of `g₂`, `g₃`; here
the image of `J` is open and closed in `ℂ`. -/
@[montpellier "62, 91"]
theorem p91_J_surjective (a : ℂ) : ∃ (τ : ℂ) (hτ : 0 < τ.im), J (tauPair τ hτ.ne') = a := by
  obtain ⟨τ, hτ, h⟩ := image_Jτ.ge (Set.mem_univ a)
  refine ⟨τ, hτ, ?_⟩
  rw [J_eq_Jτ, ← h]
  simp [tauPair]

/-! ### Page 91: `g₂` and `g₃` are arbitrary -/

/-- Two pairs `(A, B)`, `(a, b)` with nonzero discriminants and the same `J` are exchanged by a
weighted homothety. -/
theorem exists_weight {A B a b : ℂ} (hD : A ^ 3 - 27 * B ^ 2 ≠ 0) (hd : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (h : A ^ 3 * (a ^ 3 - 27 * b ^ 2) = a ^ 3 * (A ^ 3 - 27 * B ^ 2)) :
    ∃ u : ℂ, u ≠ 0 ∧ u ^ 4 * A = a ∧ u ^ 6 * B = b := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((a ^ 3 - 27 * b ^ 2) / (A ^ 3 - 27 * B ^ 2)) (n := 12) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact div_ne_zero hd hD (by rw [← hw]; norm_num)
  rw [eq_div_iff hD] at hw
  have h3 : (w ^ 4 * A) ^ 3 = a ^ 3 := mul_right_cancel₀ hD (by linear_combination A ^ 3 * hw + h)
  have h2 : (w ^ 6 * B) ^ 2 = b ^ 2 := by linear_combination (h3 - hw) / 27
  -- a cube root of unity corrects `a`
  obtain ⟨v, hv0, hv4, hv6⟩ : ∃ v : ℂ, v ≠ 0 ∧ v ^ 4 * A = a ∧ (v ^ 6 * B) ^ 2 = b ^ 2 := by
    by_cases ha : a = 0
    · refine ⟨w, hw0, ?_, h2⟩
      rw [ha, zero_pow three_ne_zero] at h3
      rw [ha]; exact eq_zero_of_pow_eq_zero h3
    · have hz : ((w ^ 4 * A) / a) ^ 3 = 1 := by
        rw [div_pow, h3, div_self (pow_ne_zero 3 ha)]
      set z := (w ^ 4 * A) / a with hz'
      have hwA : w ^ 4 * A = z * a := by rw [hz', div_mul_cancel₀ _ ha]
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; norm_num at hz
      refine ⟨z ^ 2 * w, mul_ne_zero (pow_ne_zero 2 hz0) hw0, ?_, ?_⟩
      · linear_combination z ^ 8 * hwA + a * (z ^ 6 + z ^ 3 + 1) * hz
      · linear_combination h2 +
          (w ^ 6 * B) ^ 2 * (z ^ 21 + z ^ 18 + z ^ 15 + z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) * hz
  -- a fourth root of unity corrects the sign of `b`
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv6 with h6 | h6
  · exact ⟨v, hv0, hv4, h6⟩
  · refine ⟨I * v, mul_ne_zero I_ne_zero hv0, ?_, ?_⟩
    · rw [mul_pow, I_pow_four, one_mul, hv4]
    · linear_combination -h6 + v ^ 6 * B * (I ^ 4 - I ^ 2 + 1) * I_sq

/-- The pair `(tω₁, tω₂)`. -/
theorem exists_homothety (L : PeriodPair) {t : ℂ} (ht : t ≠ 0) :
    ∃ L' : PeriodPair, L'.ω₁ = t * L.ω₁ ∧ L'.ω₂ = t * L.ω₂ := by
  refine ⟨⟨t * L.ω₁, t * L.ω₂, ?_⟩, rfl, rfl⟩
  have h := L.indep
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  refine h x y (mul_left_cancel₀ ht ?_)
  simp only [Complex.real_smul] at hxy ⊢
  linear_combination hxy

/-- **Page 91** (« `g₂` et `g₃` peuvent être pris arbitraires, à la condition
`Δ = g₂³ − 27g₃² ≠ 0` près »): for all `g₂`, `g₃` with `g₂³ − 27g₃² ≠ 0` there is a pair of periods
with `Im(ω₂/ω₁) > 0` and these invariants. The condition is necessary
(`Folder62Classical.disc_ne_zero`). -/
@[montpellier "62, 91"]
theorem p91_exists_g₂_g₃ {a b : ℂ} (h : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im ∧ L.g₂ = a ∧ L.g₃ = b := by
  obtain ⟨τ, hτ, hJ⟩ := p91_J_surjective (a ^ 3 / (a ^ 3 - 27 * b ^ 2))
  set L := tauPair τ hτ.ne' with hL
  have hD := disc_ne_zero L
  rw [J, div_eq_div_iff hD h] at hJ
  obtain ⟨u, hu, h4, h6⟩ := exists_weight hD h hJ
  obtain ⟨L', e1, e2⟩ := exists_homothety L (inv_ne_zero hu)
  obtain ⟨g2, g3, -⟩ := p91_homogeneous (inv_ne_zero hu) e1 e2
  rw [inv_inv] at g2 g3
  refine ⟨L', ?_, g2.trans h4, g3.trans h6⟩
  rw [e1, e2, mul_div_mul_left _ _ (inv_ne_zero hu)]
  simpa [hL, tauPair] using hτ

/-! ### Changes of basis -/

/-- The pair `(aω₁ + bω₂, cω₁ + dω₂)`, `ad − bc = ±1`, has the same lattice. -/
theorem exists_basis (L : PeriodPair) {a b c d : ℤ} (h : (a * d - b * c) ^ 2 = 1) :
    ∃ L' : PeriodPair, L'.ω₁ = a * L.ω₁ + b * L.ω₂ ∧ L'.ω₂ = c * L.ω₁ + d * L.ω₂ ∧
      IsScaled 1 L L' := by
  have hC : ((a : ℂ) * d - b * c) ^ 2 = 1 := by exact_mod_cast h
  have hR : ((a : ℝ) * d - b * c) ^ 2 = 1 := by exact_mod_cast h
  refine ⟨⟨a * L.ω₁ + b * L.ω₂, c * L.ω₁ + d * L.ω₂, ?_⟩, rfl, rfl, fun x => ?_⟩
  · have hi := L.indep
    rw [LinearIndependent.pair_iff] at hi ⊢
    intro x y hxy
    simp only [Complex.real_smul] at hxy hi
    obtain ⟨h1, h2⟩ := hi (x * a + y * c) (x * b + y * d) (by
      push_cast; linear_combination hxy)
    constructor
    · linear_combination ((a : ℝ) * d - b * c) * (d * h1 - c * h2) - x * hR
    · linear_combination ((a : ℝ) * d - b * c) * (a * h2 - b * h1) - y * hR
  · rw [one_mul, PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, n, e⟩
      exact ⟨m * a + n * c, m * b + n * d, by rw [← e]; push_cast; ring⟩
    · rintro ⟨m, n, e⟩
      refine ⟨(a * d - b * c) * (m * d - n * c), (a * d - b * c) * (n * a - m * b), ?_⟩
      rw [← e]; push_cast
      linear_combination (m * L.ω₁ + n * L.ω₂) * hC

/-- `℘` depends on the lattice only. -/
theorem weierstrassP_eq_of_isScaled_one {L L' : PeriodPair} (h : IsScaled 1 L L') {z : ℂ}
    (hz : z ∉ L.lattice) : ℘[L'] z = ℘[L] z := by
  have := weierstrassP_scale one_ne_zero h hz
  simpa using this

/-- Exchange of `e₁` and `e₂`. -/
theorem exists_swap (L : PeriodPair) :
    ∃ L' : PeriodPair, e₁ L' = e₂ L ∧ e₂ L' = e₁ L ∧ e₃ L' = e₃ L := by
  obtain ⟨L', h1, h2, hs⟩ := exists_basis L (a := 0) (b := 1) (c := 1) (d := 0) (by norm_num)
  have T := triple L
  have w1 : hω₁ L' = hω₂ L := by rw [hω₁, hω₂, h1]; push_cast; ring
  have w2 : hω₂ L' = hω₁ L := by rw [hω₁, hω₂, h2]; push_cast; ring
  have w3 : hω₃ L' = hω₃ L := by rw [hω₃, hω₃, h1, h2]; push_cast; ring
  refine ⟨L', ?_, ?_, ?_⟩
  · rw [e₁, w1, weierstrassP_eq_of_isScaled_one hs T.hb.notMem, e₂]
  · rw [e₂, w2, weierstrassP_eq_of_isScaled_one hs T.ha.notMem, e₁]
  · rw [e₃, w3, weierstrassP_eq_of_isScaled_one hs T.hc.notMem, e₃]

/-- Exchange of `e₂` and `e₃`. -/
theorem exists_swap' (L : PeriodPair) :
    ∃ L' : PeriodPair, e₁ L' = e₁ L ∧ e₂ L' = e₃ L ∧ e₃ L' = e₂ L := by
  obtain ⟨L', h1, h2, hs⟩ := exists_basis L (a := 1) (b := 0) (c := -1) (d := -1) (by norm_num)
  have T := triple L
  have w1 : hω₁ L' = hω₁ L := by rw [hω₁, hω₁, h1]; push_cast; ring
  have w2 : hω₂ L' = hω₃ L := by rw [hω₂, hω₃, h2]; push_cast; ring
  have w3 : hω₃ L' = hω₂ L := by rw [hω₃, hω₂, h1, h2]; push_cast; ring
  refine ⟨L', ?_, ?_, ?_⟩
  · rw [e₁, w1, weierstrassP_eq_of_isScaled_one hs T.ha.notMem, e₁]
  · rw [e₂, w2, weierstrassP_eq_of_isScaled_one hs T.hc.notMem, e₃]
  · rw [e₃, w3, weierstrassP_eq_of_isScaled_one hs T.hb.notMem, e₂]

/-! ### Page 90: the `eᵢ` are arbitrary -/

/-- Every triple of distinct complex numbers of sum `0` is `(e₁, e₂, e₃) = (℘ω₁, ℘ω₂, ℘ω₃)` for
some pair of periods `2ω₁`, `2ω₂` and `ω₃ = −ω₁ − ω₂`. Page 90 takes the `eᵢ` as data
(« Expression en fonction de `e₁`, `e₂`, `e₃` ») without stating this; its integrals for the `ωᵢ`
are not here. -/
theorem p90_exists_e {a b c : ℂ} (hs : a + b + c = 0) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ L : PeriodPair, e₁ L = a ∧ e₂ L = b ∧ e₃ L = c := by
  obtain ⟨L, -, h2, h3⟩ := p91_exists_g₂_g₃ (a := -4 * (b * c + c * a + a * b))
    (b := 4 * (a * b * c)) (by
      have hc : c = -a - b := by linear_combination hs
      have h := mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hbc))
        (sub_ne_zero.2 hca)
      have e : (-4 * (b * c + c * a + a * b)) ^ 3 - 27 * (4 * (a * b * c)) ^ 2 =
          16 * ((a - b) * (b - c) * (c - a)) ^ 2 := by
        rw [hc]; ring
      rw [e]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h))
  obtain ⟨s1, s2, s3⟩ := (triple L).e_sum
  have s1' : e₁ L + e₂ L + e₃ L = 0 := s1
  have hr : ∀ x, 4 * x ^ 3 - L.g₂ * x - L.g₃ =
      4 * ((x - e₁ L) * (x - e₂ L) * (x - e₃ L)) := by
    intro x
    rw [s2, s3]
    simp only [e₁, e₂, e₃]
    linear_combination (4 * x ^ 2) * s1
  have hra : (a - e₁ L) * (a - e₂ L) * (a - e₃ L) = 0 := by
    have h := hr a
    rw [h2, h3] at h
    linear_combination -h / 4 + a ^ 2 * hs
  have hrb : (b - e₁ L) * (b - e₂ L) * (b - e₃ L) = 0 := by
    have h := hr b
    rw [h2, h3] at h
    linear_combination -h / 4 + b ^ 2 * hs
  -- first put `a` in the first place, then `b` in the second
  obtain ⟨M, m1, m2, m3⟩ : ∃ M : PeriodPair, e₁ M = a ∧ e₁ M + e₂ M + e₃ M = 0 ∧
      (b - e₁ M) * (b - e₂ M) * (b - e₃ M) = 0 := by
    rcases mul_eq_zero.1 hra with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨L, (sub_eq_zero.1 h).symm, s1', hrb⟩
      · obtain ⟨M, m1, m2, m3⟩ := exists_swap L
        refine ⟨M, by rw [m1]; exact (sub_eq_zero.1 h).symm, ?_, ?_⟩
        · rw [m1, m2, m3]; linear_combination s1'
        · rw [m1, m2, m3]; linear_combination hrb
    · obtain ⟨N, n1, n2, n3⟩ := exists_swap' L
      obtain ⟨M, m1, m2, m3⟩ := exists_swap N
      refine ⟨M, by rw [m1, n2]; exact (sub_eq_zero.1 h).symm, ?_, ?_⟩
      · rw [m1, m2, m3, n1, n2, n3]; linear_combination s1'
      · rw [m1, m2, m3, n1, n2, n3]; linear_combination hrb
  rcases mul_eq_zero.1 m3 with h | h
  · have h' := (mul_eq_zero.1 h).resolve_left fun h => hab (by linear_combination -m1 - h)
    exact ⟨M, m1, (sub_eq_zero.1 h').symm, by linear_combination m2 - m1 + h' - hs⟩
  · obtain ⟨N, n1, n2, n3⟩ := exists_swap' M
    exact ⟨N, n1.trans m1, by rw [n2]; exact (sub_eq_zero.1 h).symm,
      by rw [n3]; linear_combination m2 - m1 + h - hs⟩

/-! ### Page 65: every `k` with `k² ≠ 0, 1` -/

/-- Replacing `ω₁` by `ω₁ + 2ω₂` keeps the lattice and `sn₁`, and changes the sign of `k₁`. -/
theorem exists_neg_k₁ (L : PeriodPair) : ∃ L' : PeriodPair, L'.ω₁ = L.ω₁ + 2 * L.ω₂ ∧
    L'.ω₂ = L.ω₂ ∧ IsScaled 1 L L' ∧ e₁ L' = e₁ L ∧ e₂ L' = e₂ L ∧ sn₁ L' = sn₁ L ∧
      k₁ L' = -k₁ L := by
  obtain ⟨L', h1, h2, hs⟩ := exists_basis L (a := 1) (b := 2) (c := 0) (d := 1) (by norm_num)
  have T := triple L
  have w1 : hω₁ L' = hω₁ L + 2 * hω₂ L := by rw [hω₁, hω₁, hω₂, h1]; push_cast; ring
  have w2 : hω₂ L' = hω₂ L := by rw [hω₂, hω₂, h2]; push_cast; ring
  have hsn : sn₁ L' = sn₁ L := by
    funext z
    have h := snAt_scale one_ne_zero hs (hω₁ L + 2 * hω₂ L) z
    simp only [one_mul] at h
    rw [sn₁, w1, h, snAt, sigmaAt_add_period T.ha T.hb, sn₁, snAt]
  have hne : sn₁ L (hω₂ L) ≠ 0 := T.snAt_ne_zero
  refine ⟨L', by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring, hs, ?_, ?_, hsn, ?_⟩
  · have hn : hω₁ L + 2 * hω₂ L ∉ L.lattice := fun h =>
      T.ha.notMem (by simpa using sub_mem h T.hb.two_mem)
    rw [e₁, w1, weierstrassP_eq_of_isScaled_one hs hn, e₁]
    exact L.weierstrassP_add_coe _ ⟨_, T.hb.two_mem⟩
  · rw [e₂, w2, weierstrassP_eq_of_isScaled_one hs T.hb.notMem, e₂]
  · have h3 := (triple L').ha.snAt_add_self (hω₂ L)
    have h4 := T.ha.snAt_add_self (hω₂ L)
    change sn₁ L' _ = 1 / (k₁ L' * sn₁ L' _) at h3
    change sn₁ L _ = 1 / (k₁ L * sn₁ L _) at h4
    have h5 := (p70_table L (hω₂ L + hω₁ L)).2.1
    rw [hsn, w1, ← add_assoc, h5, h4] at h3
    have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
    have hk' : k₁ L' ≠ 0 := (triple L').ha.kAt_ne_zero
    field_simp at h3
    linear_combination -h3

/-- Replacing `ω₁` by `−ω₁` keeps the lattice, `sn₁` and `k₁`, and changes the orientation. -/
theorem exists_neg_ω₁ (L : PeriodPair) : ∃ L' : PeriodPair, L'.ω₁ = -L.ω₁ ∧ L'.ω₂ = L.ω₂ ∧
    e₁ L' = e₁ L ∧ e₂ L' = e₂ L ∧ sn₁ L' = sn₁ L ∧ k₁ L' = k₁ L := by
  obtain ⟨L', h1, h2, hs⟩ := exists_basis L (a := -1) (b := 0) (c := 0) (d := 1) (by norm_num)
  have T := triple L
  have w1 : hω₁ L' = -hω₁ L := by rw [hω₁, hω₁, h1]; push_cast; ring
  have w2 : hω₂ L' = hω₂ L := by rw [hω₂, hω₂, h2]; push_cast; ring
  refine ⟨L', by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring, ?_, ?_, ?_, ?_⟩
  · rw [e₁, w1, weierstrassP_eq_of_isScaled_one hs T.ha.neg.notMem, L.weierstrassP_neg, e₁]
  · rw [e₂, w2, weierstrassP_eq_of_isScaled_one hs T.hb.notMem, e₂]
  · funext z
    have h := snAt_scale one_ne_zero hs (-hω₁ L) z
    simp only [one_mul] at h
    rw [sn₁, w1, h, snAt, T.ha.sigmaAt_neg_left, sn₁, snAt]
  · have h := kAt_scale one_ne_zero hs (-hω₁ L)
    simp only [one_mul, inv_one, one_pow] at h
    rw [k₁, w1, h, k₁, kAt, kAt, weierstrassSigma_neg, weierstrassZeta_neg, neg_mul_neg, neg_sq]

/-- **Page 65** (« on voit l'existence de `sn z` »), with the choices of signs of **page 67**: for
every `k` with `k² ≠ 0, 1` there is a pair of periods `2ω₁`, `2ω₂` with `e₂ − e₁ = 1` whose
`k₁ = −e^{η₁ω₁}/σ²ω₁` is `k`; moreover `sn ω₂ = 1` and `Im(ω₁/ω₂) > 0`, as in the
theorems on pp. 94 and 96. The sign of `k` is reached by changing `ω₁` into `ω₁ + 2ω₂`, that of
`sn ω₂` by changing `ω₂` into `−ω₂`. The page does not state the conditions on `k`; they are
necessary (`k₁_sq_ne`). -/
@[montpellier "62, 65", montpellier "62, 67"]
theorem p65_exists_lattice {k : ℂ} (h0 : k ^ 2 ≠ 0) (h1 : k ^ 2 ≠ 1) :
    ∃ L : PeriodPair, IsLegendre L ∧ k₁ L = k ∧ sn₁ L (hω₂ L) = 1 ∧ 0 < (L.ω₁ / L.ω₂).im := by
  obtain ⟨L, e1, e2, e3⟩ := p90_exists_e (a := -(1 + k ^ 2) / 3) (b := (2 - k ^ 2) / 3)
    (c := (2 * k ^ 2 - 1) / 3) (by ring) (fun h => one_ne_zero (α := ℂ) (by linear_combination -h))
    (fun h => h1 (by linear_combination -h)) (fun h => h0 (by linear_combination h))
  have hL : IsLegendre L := by rw [IsLegendre, e1, e2]; ring
  have hk : k₁ L ^ 2 = k ^ 2 := by rw [← hL.k_sq, e1, e3]; ring
  obtain ⟨M, hM, hkM⟩ : ∃ M : PeriodPair, IsLegendre M ∧ k₁ M = k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h | h
    · exact ⟨L, hL, h⟩
    · obtain ⟨M, -, -, -, m1, m2, -, m3⟩ := exists_neg_k₁ L
      exact ⟨M, by rw [IsLegendre, m1, m2]; exact hL, by rw [m3, h, neg_neg]⟩
  obtain ⟨N, n1, -, n3, n4, hN, hN1⟩ := p67_choice hM
  have hs : IsScaled 1 M N := fun x => by rw [one_mul, n3]
  have hkN : k₁ N = k := by
    have h := kAt_scale one_ne_zero hs (hω₁ M)
    simp only [one_mul, inv_one, one_pow] at h
    rw [k₁, show hω₁ N = hω₁ M by rw [hω₁, hω₁, n1], h]
    exact hkM
  have hinv : (N.ω₁ / N.ω₂).im ≠ 0 := by
    have h := im_div_ne_zero ⟨N.ω₂, N.ω₁, LinearIndependent.pair_symm_iff.1 N.indep⟩
    exact h
  rcases hinv.lt_or_gt with h | h
  · obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := exists_neg_ω₁ N
    refine ⟨P, by rw [IsLegendre, p3, p4]; exact hN, p6.trans hkN, ?_, ?_⟩
    · rw [p5, show hω₂ P = hω₂ N by rw [hω₂, hω₂, p2]]; exact hN1
    · rw [p1, p2, neg_div, neg_im]; exact neg_pos.2 h
  · exact ⟨N, hN, hkN, hN1, h⟩

/-- For a lattice with `e₂ − e₁ = 1`, `k₁² ≠ 0, 1`: the conditions of `p65_exists_lattice` are
necessary. -/
theorem k₁_sq_ne {L : PeriodPair} (h : IsLegendre L) : k₁ L ^ 2 ≠ 0 ∧ k₁ L ^ 2 ≠ 1 := by
  refine ⟨pow_ne_zero 2 (triple L).ha.kAt_ne_zero, fun hk => (triple L).rot.e_ne ?_⟩
  have h1 := h.k_sq
  have h2 : e₂ L - e₁ L = 1 := h
  change e₃ L - e₂ L = 0
  linear_combination h1 - h2 + hk

/-- **Page 65**, the function `sn` for a given `k`, `k² ≠ 0, 1` (the page does not state the
conditions): there is an elliptic function `Z`, for some lattice, with `Z(0) = 0`, `Z'(0) = 1`, and
`Z'² = (1 − Z²)(1 − k²Z²)` wherever `Z` is differentiable; elsewhere it has poles; and near `0` it
is the only analytic solution with these initial values. -/
@[montpellier "62, 65"]
theorem p65_exists_sn {k : ℂ} (h0 : k ^ 2 ≠ 0) (h1 : k ^ 2 ≠ 1) :
    ∃ (L : PeriodPair) (Z : ℂ → ℂ), IsEllipticFn L Z ∧ Z 0 = 0 ∧ HasDerivAt Z 1 0 ∧
      (∀ z, DifferentiableAt ℂ Z z →
        deriv Z z ^ 2 = (1 - Z z ^ 2) * (1 - k ^ 2 * Z z ^ 2)) ∧
      (∀ z, ¬ DifferentiableAt ℂ Z z → Tendsto Z (𝓝[≠] z) (Bornology.cobounded ℂ)) ∧
      ∀ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 → Y 0 = 0 → HasDerivAt Y 1 0 →
        (∀ᶠ z in 𝓝 0, deriv Y z ^ 2 = (1 - Y z ^ 2) * (1 - k ^ 2 * Y z ^ 2)) →
          Y =ᶠ[𝓝 0] Z := by
  obtain ⟨L, hL, rfl, -, -⟩ := p65_exists_lattice h0 h1
  obtain ⟨hE, hP, hR, -, -⟩ := p70_zeros_poles L
  obtain ⟨-, hO, hz, hd, -⟩ := p72_sn hL
  refine ⟨snPair L, sn₁ L, hE, hz, hd, fun z h => (hO z fun h' => ?_).2, fun z h => ?_,
    fun Y hY Y0 Y1 hYP => p65_unique hL hY Y0 Y1 hYP⟩
  · exact (hP z).2 ((add_mem_iff L z).1 h') h
  · obtain ⟨m, n, rfl⟩ := (hP z).1 h
    exact Folder62JacobiComplements.tendsto_cobounded_of_residue
      (div_ne_zero (zpow_ne_zero n (by norm_num)) (triple L).ha.kAt_ne_zero) (hR m n)

/-- **Page 65, (1)**, starting from `k` as on the page, `k² ≠ 0, 1`: there are a lattice `Λ` whose
`℘` takes the page's values `e₁ = (1 + k²)/6`, `e₂ = −(k² + 6k + 1)/12`, `e₃ = −(k² − 6k + 1)/12` at
the half-periods (`ω₂`, `ω₁`, `ω₃` in the numbering of `Λ`), and `z₀` with `℘z₀ = (5 − k²)/12`,
`℘'z₀ = −(1 − k²)/2`, such that off the points `z₀ + Λ`
`sn z = (12℘(z − z₀) − (5 − k²))/(12℘(z − z₀) − (5k² − 1))`, for `sn` the function `sn₁` of a
lattice with `e₂ − e₁ = 1` and `k₁ = k`. -/
@[montpellier "62, 65"]
theorem p65_formula_one_of_k {k : ℂ} (h0 : k ^ 2 ≠ 0) (h1 : k ^ 2 ≠ 1) :
    ∃ (L Λ : PeriodPair) (z₀ : ℂ), IsLegendre L ∧ k₁ L = k ∧
      (∀ z, z - z₀ ∉ Λ.lattice → sn₁ L z =
        (12 * ℘[Λ] (z - z₀) - (5 - k ^ 2)) / (12 * ℘[Λ] (z - z₀) - (5 * k ^ 2 - 1))) ∧
      ℘[Λ] z₀ = (5 - k ^ 2) / 12 ∧ ℘'[Λ] z₀ = -(1 - k ^ 2) / 2 ∧
      e₂ Λ = 1 / 6 * (1 + k ^ 2) ∧ e₁ Λ = -(1 / 12) * (k ^ 2 + 6 * k + 1) ∧
      e₃ Λ = -(1 / 12) * (k ^ 2 - 6 * k + 1) := by
  obtain ⟨L, hL, rfl, -, -⟩ := p65_exists_lattice h0 h1
  obtain ⟨z₀, -, h⟩ := Folder62JacobiFirst.p65_formula_one hL
  exact ⟨L, snPair L, z₀, hL, rfl, h⟩

/-! ### Page 93: `0 < k < 1` -/

section Real

open scoped ComplexConjugate

variable {L : PeriodPair}

/-- `z ↦ conj (f (conj z))` is differentiable when `f` is. -/
theorem differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun z => conj (f (conj z)) := fun z => by
  have h := (hf (conj z)).hasDerivAt.conj_conj
  rw [conj_conj] at h
  exact h.differentiableAt

/-- When `k²` is real, `σ(z)·conj(σ₁(conj z)) = conj(σ(conj z))·σ₁(z)`: by the uniqueness of `sn`
(p. 65), `conj(sn(conj z)) = sn z`. -/
theorem sigma_mul_conj (hL : IsLegendre L) {q : ℝ} (hk : k₁ L ^ 2 = q) (z : ℂ) :
    weierstrassSigma L z * conj (sigmaAt L (hω₁ L) (conj z)) =
      conj (weierstrassSigma L (conj z)) * sigmaAt L (hω₁ L) z := by
  have A := (triple L).ha
  have d1 := differentiable_weierstrassSigma L
  have d2 := differentiable_sigmaAt (L := L) (hω₁ L)
  have d3 := differentiable_conj_conj d1
  have d4 := differentiable_conj_conj d2
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_conj : Continuous (conj : ℂ → ℂ)).tendsto 0
  have hZ : ∀ w, conj (sn₁ L (conj w)) =
      conj (weierstrassSigma L (conj w)) / conj (sigmaAt L (hω₁ L) (conj w)) := fun w => by
    rw [sn₁, snAt, map_div₀]
  have hne : conj (sigmaAt L (hω₁ L) (conj 0)) ≠ 0 := by simp [A.sigmaAt_zero]
  have hu : (fun w => conj (sn₁ L (conj w))) =ᶠ[𝓝 0] sn₁ L := by
    refine p65_unique hL ?_ (by simp [sn₁, snAt_zero]) ?_ ?_
    · simp only [hZ]
      exact (d3.analyticAt 0).div (d4.analyticAt 0) hne
    · have h := A.hasDerivAt_snAt_zero.conj_conj
      simp only [map_zero, map_one] at h
      exact h
    · filter_upwards [hc.eventually (eventually_sn₁ hL), hc.eventually
        (A.isOpen_domain.mem_nhds A.zero_mem_domain)] with w hw hw'
      have h := (A.differentiableAt_snAt hw').hasDerivAt.conj_conj
      rw [conj_conj] at h
      have h' : deriv (fun w => conj (sn₁ L (conj w))) w = conj (deriv (sn₁ L) (conj w)) := h.deriv
      rw [h', ← map_pow, hw, hk]
      simp
  have hev : (fun w => weierstrassSigma L w * conj (sigmaAt L (hω₁ L) (conj w))) =ᶠ[𝓝 0]
      fun w => conj (weierstrassSigma L (conj w)) * sigmaAt L (hω₁ L) w := by
    filter_upwards [hu, d4.continuous.continuousAt.eventually_ne hne,
      d2.continuous.continuousAt.eventually_ne (by rw [A.sigmaAt_zero]; exact one_ne_zero)]
      with w h1 h2 h3
    rw [hZ, sn₁, snAt, div_eq_div_iff h2 h3] at h1
    exact h1.symm
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => (d1.mul d4).analyticAt w)
    (fun w _ => (d3.mul d2).analyticAt w) hev) z

/-- `σ` and `σ₁` have no common zero. -/
theorem sigmaAt_ne_zero_of_mem {z : ℂ} (hz : z ∈ L.lattice) : sigmaAt L (hω₁ L) z ≠ 0 := fun h =>
  (triple L).ha.notMem (by
    simpa using sub_mem ((triple L).ha.sigmaAt_eq_zero_iff.1 h) hz)

/-- When `k²` is real, the lattice is stable under conjugation. -/
theorem isConj_of_real (hL : IsLegendre L) {q : ℝ} (hk : k₁ L ^ 2 = q) : IsConj L := by
  intro x hx
  have h := sigma_mul_conj hL hk x
  rw [(weierstrassSigma_eq_zero_iff L).2 hx, zero_mul, eq_comm, mul_eq_zero, map_eq_zero,
    or_iff_left (sigmaAt_ne_zero_of_mem hx)] at h
  exact (weierstrassSigma_eq_zero_iff L).1 h

/-- When `k²` is real, `conj ω₁ − ω₁` and `conj ω₂ − ω₂` are periods. -/
theorem conj_sub_mem (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) {q : ℝ} (hk : k₁ L ^ 2 = q) :
    conj (hω₁ L) - hω₁ L ∈ L.lattice ∧ conj (hω₂ L) - hω₂ L ∈ L.lattice := by
  have T := triple L
  have hc := isConj_of_real hL hk
  have hc' : ∀ {x : ℂ}, conj x ∈ L.lattice → x ∈ L.lattice := fun {x} h => by
    have := hc _ h; rwa [conj_conj] at this
  have m1 : conj (hω₁ L) - hω₁ L ∈ L.lattice := by
    have h := sigma_mul_conj hL hk (hω₁ L)
    rw [T.ha.sigmaAt_eq_zero_iff.2 T.ha.add_self_mem, mul_zero, mul_eq_zero,
      or_iff_right (weierstrassSigma_ne_zero L T.ha.notMem), map_eq_zero,
      T.ha.sigmaAt_eq_zero_iff] at h
    exact T.ha.sub_mem_iff.2 h
  refine ⟨m1, ?_⟩
  have hn : conj (hω₂ L) ∉ L.lattice := fun h => T.hb.notMem (hc' h)
  have hs : sigmaAt L (hω₁ L) (hω₂ L) ≠ 0 := fun h =>
    T.add_notMem (by rw [add_comm]; exact T.ha.sigmaAt_eq_zero_iff.1 h)
  have hs' : sigmaAt L (hω₁ L) (conj (hω₂ L)) ≠ 0 := fun h => by
    have h2 := T.ha.sigmaAt_eq_zero_iff.1 h
    have h3 := add_mem h2 m1
    rw [add_add_sub_cancel, ← map_add] at h3
    exact T.add_notMem (by rw [add_comm]; exact hc' h3)
  have h := sigma_mul_conj hL hk (hω₂ L)
  have e : sn₁ L (conj (hω₂ L)) = 1 := by
    rw [sn₁, snAt, div_eq_one_iff_eq hs] at h1
    rw [h1, mul_comm] at h
    have := mul_right_cancel₀ hs h
    rw [sn₁, snAt, div_eq_one_iff_eq hs']
    exact ((starRingEnd ℂ).injective this).symm
  have p1 := (p72_sn hL).2.2.2.2.1 _ hn
  have p2 := (p72_sn hL).2.2.2.2.1 _ T.hb.notMem
  rw [e] at p1
  rw [h1] at p2
  rw [← Folder62JacobiComplements.IsHalf.weierstrassP_eq_iff T.hb hn]
  have h5 : 1 / (℘[L] (conj (hω₂ L)) - e₁ L) = 1 / (℘[L] (hω₂ L) - e₁ L) := p1.symm.trans p2
  rw [one_div, one_div, inv_inj] at h5
  linear_combination h5

/-- The real numbers `x` with `ux` a period are the multiples of one of them. -/
theorem exists_generator (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x : ℝ, u * x ∈ L.lattice ↔ ∃ n : ℤ, x = n * a := by
  let f : ℝ →+ ℂ := (AddMonoidHom.mulLeft u).comp ofRealHom.toAddMonoidHom
  let G : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap f
  have hG : ∀ x : ℝ, x ∈ G ↔ u * x ∈ L.lattice := fun x => Iff.rfl
  have hcl : IsClosed (G : Set ℝ) := L.isClosed_lattice.preimage
    (show Continuous f from continuous_const.mul continuous_ofReal)
  rcases G.dense_or_isCyclic with h | ⟨⟨a, haG⟩, ha⟩
  · exfalso
    have hc : (G : Set ℝ).Countable :=
      (Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))).preimage
        fun x y h => ofReal_injective (mul_left_cancel₀ hu h)
    rw [← hcl.closure_eq, h.closure_eq] at hc
    exact Set.not_countable_univ hc
  · have hx : ∀ x : ℝ, u * x ∈ L.lattice ↔ ∃ n : ℤ, x = n * a := by
      intro x
      rw [← hG]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := ha ⟨x, h⟩
        exact ⟨n, by rw [← zsmul_eq_mul]; exact (congrArg Subtype.val hn).symm⟩
      · rintro ⟨n, rfl⟩
        rw [← zsmul_eq_mul]; exact zsmul_mem haG n
    refine ⟨|a|, abs_nonneg a, fun x => ?_⟩
    rw [hx]
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩

/-- When `k²` is real, the lattice is rectangular: it is the lattice of `2A`, `2iB`. -/
theorem exists_rectangular (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) {q : ℝ}
    (hk : k₁ L ^ 2 = q) : ∃ (P : PeriodPair) (A B : ℝ), 0 < A ∧ 0 < B ∧ hω₁ P = A ∧
      hω₂ P = I * B ∧ P.lattice = L.lattice := by
  obtain ⟨m1, m2⟩ := conj_sub_mem hL h1 hk
  -- the real part and `i` times the imaginary part of a period are periods
  have him : ∀ x ∈ L.lattice, I * (x.im : ℂ) ∈ L.lattice := by
    intro x hx
    obtain ⟨m, n, rfl⟩ := (mem_lattice_iff L x).1 hx
    have h := neg_mem (add_mem (L.lattice.smul_mem m m1) (L.lattice.smul_mem n m2))
    convert! h using 1
    set y := 2 * (m : ℂ) * hω₁ L + 2 * n * hω₂ L with hy
    have h2 := sub_conj y
    have h3 : conj y = 2 * m * conj (hω₁ L) + 2 * n * conj (hω₂ L) := by
      simp only [hy, map_add, map_mul, map_ofNat, map_intCast]
    rw [h3] at h2
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast at h2
    linear_combination -h2 / 2 + hy / 2
  have hre : ∀ x ∈ L.lattice, 1 * (x.re : ℂ) ∈ L.lattice := by
    intro x hx
    have h := sub_mem hx (him x hx)
    convert! h using 1
    linear_combination re_add_im x
  obtain ⟨A, hA0, hA⟩ := exists_generator L one_ne_zero
  obtain ⟨B, hB0, hB⟩ := exists_generator L I_ne_zero
  have hdiv := im_div_ne_zero L
  have hApos : 0 < A := by
    refine hA0.lt_of_ne fun h0 => hdiv ?_
    have hz : ∀ x ∈ L.lattice, x.re = 0 := fun x hx => by
      obtain ⟨n, hn⟩ := (hA _).1 (hre x hx)
      rw [hn, ← h0, mul_zero]
    rw [div_im, hz _ L.ω₁_mem_lattice, hz _ L.ω₂_mem_lattice]; simp
  have hBpos : 0 < B := by
    refine hB0.lt_of_ne fun h0 => hdiv ?_
    have hz : ∀ x ∈ L.lattice, x.im = 0 := fun x hx => by
      obtain ⟨n, hn⟩ := (hB _).1 (him x hx)
      rw [hn, ← h0, mul_zero]
    rw [div_im, hz _ L.ω₁_mem_lattice, hz _ L.ω₂_mem_lattice]; simp
  have hdir : 0 < ((I * B : ℂ) / A).im := by
    rw [show I * (B : ℂ) / A = ((B / A : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, I_im,
      mul_one]
    exact div_pos hBpos hApos
  refine ⟨directPair A (I * B) hdir, A / 2, B / 2, half_pos hApos, half_pos hBpos, ?_, ?_, ?_⟩
  · rw [hω₁, directPair]; push_cast; rfl
  · rw [hω₂, directPair]; push_cast; ring
  · ext x
    rw [PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, n, rfl⟩
      have e1 := (hA (m * A)).2 ⟨m, rfl⟩
      have e2 := (hB (n * B)).2 ⟨n, rfl⟩
      convert! add_mem e1 e2 using 1
      rw [directPair]; push_cast; ring
    · intro hx
      obtain ⟨m, hm⟩ := (hA _).1 (hre x hx)
      obtain ⟨n, hn⟩ := (hB _).1 (him x hx)
      refine ⟨m, n, ?_⟩
      rw [← re_add_im x, hm, hn, directPair]; push_cast; ring

/-- **Page 93**, « Périodes et valeurs remarquables », starting from `k` as on the page: for
`0 < k < 1` the integrals `K = ∫₀¹ dx/√((1 − x²)(1 − k²x²))` and
`K' = ∫₀¹ dx/√((1 − x²)(1 − k'²x²))`, `k'² = 1 − k²`, are positive, and the pair of half-periods
`ω₁ = iK'`, `ω₂ = K` has `e₂ − e₁ = 1` and `k₁ = k`. The page writes the integrals without a
condition on `k`; other `k` are not treated here. The periods `4K`, `4iK'`, zeros and poles of
its `sn`, `cn`, `dn` are in `p94_double_shifts`, `p94_real`, `p70_zeros_poles` and
`p71_zeros_poles`. -/
@[montpellier "62, 93"]
theorem p93_exists_lattice {k : ℝ} (k0 : 0 < k) (k1 : k < 1) :
    ∃ L : PeriodPair, IsRect L (∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)))
        (∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - (1 - k ^ 2) * x ^ 2))) ∧
      IsLegendre L ∧ k₁ L = k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk0 : 0 < k ^ 2 := by positivity
  obtain ⟨L, hL, hk, h1, -⟩ := p65_exists_lattice (k := (k : ℂ))
    (by exact_mod_cast hk0.ne') (by exact_mod_cast hk2.ne)
  obtain ⟨P, A, B, hA, hB, w1, w2, hlat⟩ :=
    exists_rectangular (q := k ^ 2) hL h1 (by rw [hk]; push_cast; rfl)
  obtain ⟨r₁, r₂, r₃, -, -, -, ⟨p1, p2, p3⟩, ⟨o1, o2⟩, -⟩ := p95_real P hA hB w1 w2
  -- the `eᵢ` of the two pairs are the roots of the same cubic
  have g2 : P.g₂ = L.g₂ := by simp only [PeriodPair.g₂, G_eq_of_lattice_eq hlat]
  have g3 : P.g₃ = L.g₃ := by simp only [PeriodPair.g₃, G_eq_of_lattice_eq hlat]
  obtain ⟨s1, s2, s3⟩ := (triple L).e_sum
  obtain ⟨t1, t2, t3⟩ := (triple P).e_sum
  obtain ⟨-, q1, q2, q3⟩ := (p72_sn hL).1
  rw [hk] at q1 q2 q3
  have key : ∀ r : ℝ, (r - r₁) * (r - r₂) * (r - r₃) = 0 →
      r = -(1 + k ^ 2) / 3 ∨ r = (2 - k ^ 2) / 3 ∨ r = (2 * k ^ 2 - 1) / 3 := by
    intro r hr
    have hrC : ((r : ℂ) - e₁ P) * (r - e₂ P) * (r - e₃ P) = 0 := by
      rw [p1, p2, p3]; exact_mod_cast hr
    have h : ((r : ℂ) - e₁ L) * (r - e₂ L) * (r - e₃ L) = 0 := by
      rw [t2, s2] at g2
      rw [t3, s3] at g3
      simp only [e₁, e₂, e₃] at hrC ⊢
      linear_combination hrC + (r : ℂ) ^ 2 * (t1 - s1) + (r : ℂ) / 4 * g2 + g3 / 4
    rw [q1, q2, q3] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by exact_mod_cast sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (by exact_mod_cast sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (by exact_mod_cast sub_eq_zero.1 h))
  have hr : r₁ - r₂ = 1 ∧ r₃ - r₂ = k ^ 2 := by
    rcases key r₁ (by ring) with a | a | a <;> rcases key r₂ (by ring) with b | b | b <;>
      rcases key r₃ (by ring) with c | c | c <;> constructor <;> linarith
  have hM : (1 : ℂ) ^ 2 = e₁ P - e₂ P := by
    rw [p1, p2]; exact_mod_cast (one_pow 2).trans hr.1.symm
  obtain ⟨N, n1, n2, -, -, hN, hkN, -⟩ := p95_weierstrass_legendre P hM
  have hR : IsRect N A B := ⟨by rw [n2, one_mul, w1], by rw [n1, one_mul, w2], hA, hB⟩
  obtain ⟨-, k', k0', -, hk', i1, i2⟩ := p93_periods hR hN
  have hkk : k' = k := by
    have h : k' ^ 2 = k ^ 2 := by
      rw [hk', p1, p2, p3] at hkN
      have h' : k' ^ 2 = (r₃ - r₂) / (r₁ - r₂) := by exact_mod_cast hkN
      rw [h', hr.1, hr.2, div_one]
    exact (pow_left_inj₀ k0'.le k0.le two_ne_zero).1 h
  rw [hkk] at i1 i2 hk'
  rw [← i1, ← i2]
  exact ⟨N, hR, hN, hk'⟩

end Real

end Grothendieck.Folder62Inversion
