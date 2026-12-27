/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 62, pages 59–96: the classical transcendental theory

Under the cover « Théorie transcendante (Généralités classiques) » (p. 58), folder 62 holds two
older drafts of the classical theory of elliptic functions: pages 59–73 (Théorèmes I–V, `℘`,
`ζ`, `σ`, Hermite, Jacobi, Legendre's `sn`, `cn`, `dn`) and pages 74–96 (« Fonctions
elliptiques »: the field of elliptic functions, `℘` and `℘'`, `ζ`, `σ`, the `Θ` functions, the
modular function `J`, Legendre's functions). Mathlib has Weierstrass's `℘` and `℘'` for a
`PeriodPair`, the Eisenstein sums `G n`, `g₂ = 60 G₄`, `g₃ = 140 G₆` and the differential
equation; it has neither `ζ`, `σ`, quasi-periods, `sn`, `cn`, `dn`, nor residues on a
parallelogram. This file checks what is within reach: the statements Mathlib already proves,
under the page's names, and the algebraic identities between the classical formulas.

## Main results

* p. 59: « deux périodes distinctes » does not force a non-real ratio: `exp` has the periods
  `2πi`, `4πi` (`p59_exp_periods`), hence his own marginal correction.
* p. 60, Théorème I: an elliptic function without poles is constant (`p60_theorem_I`, Liouville).
* p. 60: a function with the periods `ω₁`, `ω₂` takes all its values on the half-open
  parallelogram (`p60_values`); sums, products, quotients and derivatives of elliptic functions
  with the same periods are elliptic with these periods (`p60_closed`).
* p. 61 and p. 80, (6): `℘'' = 6℘² − g₂/2`, `℘''' = 12℘℘'` (`p61_second_derivative`,
  `p61_third_derivative`); `℘^{(2n)}` is a polynomial of degree `n + 1` in `℘`, `℘^{(2n+1)}` is
  `℘'` times a polynomial of degree `n` (`p61_higher_derivatives`).
* p. 78, (2), (3): `℘ − z⁻²` has at `0` the power series `Σ (i + 1)G_{i+2} zⁱ`, so
  `℘ = z⁻² + c₁z² + c₂z⁴ + ⋯` with `c_k = (2k + 1)Σ'w^{-2k-2}` (`p78_series`, `p78_coeff_even`,
  `p78_coeff_odd`), and `g₂ = 20c₁`, `g₃ = 28c₂` (`p79_g`).
* p. 61, the intrinsic definition: a function with the periods `ω₁`, `ω₂`, holomorphic off the
  lattice, with `f − z⁻² → 0` at `0`, is `℘` (`p61_unique`, Liouville).
* p. 91: `g₂`, `g₃` scale by `t⁻⁴`, `t⁻⁶` under `(ω₁, ω₂) ↦ (tω₁, tω₂)` and `J` is homogeneous of
  degree 0 (`p91_homogeneous`); `J` is invariant under the modular group (`p91_modular`);
  `J = 1/(1 − 27g₃²/g₂³)` (`p91_J_eq`); for the lattice of `1`, `τ`, `g₂`, `g₃` are holomorphic
  in `τ` (Mathlib's Eisenstein series, `p91_holomorphic`); `g₂³ − 27g₃² ≠ 0` for every lattice
  (`disc_ne_zero`, from Mathlib's `Δ = η²⁴`), so `J` is holomorphic on the upper half-plane
  (`p91_J_holomorphic`).
* pp. 61, 74–79: `℘` is even (`p61_even`); `℘'² = 4℘³ − g₂℘ − g₃` with `g₂ = 20c₁`,
  `g₃ = 28c₂`, `c₁ = 3Σ'w⁻⁴`, `c₂ = 5Σ'w⁻⁶` (`p61_differential_equation`).
* p. 80, (7): `c₃ = c₁²/3`, `c₄ = 3c₁c₂/11` from the coefficient equations of `℘'' = 6℘² − g₂/2`
  (`p80_coefficients`); from the series of `℘` and (6), by Leibniz's rule at `0`
  (`p80_series_coefficients`).
* pp. 65–66, 72: Legendre's `sn` through `℘`: the substitution of 1° satisfies
  `Z'² = (1 − Z²)(1 − k²Z²)`, with the page's `℘(z₀)`, `℘'(z₀)` (`p65_sn_first`); 2° and 3°
  (`p66_sn_second`, `p66_sn_third`); `(e₁ − e₂)(e₁ − e₃) = 3e₁² − g₂/4 = k²`
  (`p66_product`, `p72_e`).
* p. 69: (11) and (12) give (13) (`p69_thirteen`); the substitution for `cn` needs
  `ρ = ik/√(1 − k²)`, not the page's `ρ = k/√(1 − k²)` (`p69_rho_page_false`, `p69_rho_corrected`).
* p. 61: `℘'` vanishes at the half-periods and `℘(ω/2)` is a root of `4Z³ − g₂Z − g₃`
  (`p61_derivWeierstrassP_half`, `p61_e_root`).
* p. 85: `Θ` is odd in `v` (`p85_theta_odd`); `Θ(v + 1|t) = −Θ(v|t)`, `Θ(v + 2|t) = Θ(v|t)`,
  `Θ(v + t|t) = Θ(v|t) e^{−2iπv − iπt − iπ}` (`p85_theta_add_one`, `p85_theta_add_two`,
  `p85_theta_add_t`), `Θ(v|t + 4) = −Θ(v|t)`, `Θ(v|t + 8) = Θ(v|t)` (`p85_theta_t_add_four`,
  `p85_theta_t_add_eight`), term by term; `Θ` vanishes at every `m₁ + m₂t` (`p85_theta_zeros`).
* pp. 86–88: `Θ(v|t) = i e^{iπt/4 − iπv} θ(v + ½ − t/2 | t)` with Mathlib's `jacobiTheta₂`
  (`Θ_eq_jacobiTheta₂`); the sine form (6) (`p86_sine_form`); (7),
  `Σ e^{−an² + bn + c} = −e^{c + b/2 − a/4} Θ((b − a − iπ)/2iπ | ia/π)` (`p86_sum`); the boxed
  transformation (10), `Θ(v|t) = e^{−iπv²/t} Θ(v/t | −1/t) i√(i/t)` (`p87_transformation`), and
  (11) (`p87_derivative`); the heat equation (9) (`p86_heat`, with the `τ`- and second
  `z`-derivatives of `jacobiTheta₂` taken term by term); the cosine series (12 bis) of `Θ'_v`
  (`p87_derivative_cos`) and the identity (12) of the two series in `T`
  (`p87_series_identity`). As read (the sign before the ratio is read as a product), (8) lacks
  the factor `t` and fails at `t = i` (`p86_eq8_fails`, using `Θ(½|i) > 0`); with `t` it holds
  (`p86_eq8_corrected`). On p. 88 the reduction to `Re T ≥ 1` or `Re 1/T ≥ 1`, partly uncertain
  and with an addition, fails for complex `T` (`p88_reduction_fails`; it holds for real `T`,
  `p88_reduction_real`), and the cosine form of `Θ₂` lacks `(−1)ⁿ`
  (`p88_Θ₂_page_false`; corrected, `p88_Θ₂_cos`).
* p. 90: `g₂ = −4(e₂e₃ + e₃e₁ + e₁e₂)`, `g₃ = 4e₁e₂e₃` (`p90_g`); the page's `g₂` without
  the sign is false (`p90_page_false`).
* p. 92: for the hexagonal lattice `G₄ = 0`, so `J(½ + i√3/2) = 0`, not 1 as the page says
  (`p92_J_hexagonal`); for the square lattice `G₆ = 0`, so `g₃ = 0` there (`p92_g₃_square`), and
  `J(i) = 1`, not 0 (`p92_J_square`).
* p. 93: for `k = 1`, `dn = 1/th` is incompatible with `dn² + k²sn² = 1` (`p93_dn_page_false`);
  `dn = 1/ch` (`p93_dn_corrected`).
* p. 96: the addition formulas keep `sn² + cn² = 1` and `dn² + k²sn² = 1`
  (`p96_addition_consistent`).

## References

* A. Grothendieck, folder 62, pp. 59–96; transcription `transcripts/62/batch-0{3,4,5}.fr.tex`;
  the second transcription (Book I, scan = page + 1); modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Classical

open Complex PeriodPair Filter
open scoped Real Topology

/-! ### Pages 59–61 -/

/-- **Page 59**: « admettant deux périodes distinctes `ω₁` et `ω₂` … si `f(z)` n'est pas une
constante, le rapport de `ω₁` et `ω₂` n'est pas réel »: false as written, `exp` has the distinct
periods `2πi` and `4πi`, of ratio 2. His interlinear addition (« il faut remplacer `ω₁` et
`ω₂` ! », a primitive pair) is the correction. -/
@[montpellier "62, 59"]
theorem p59_exp_periods :
    (∀ z, exp (z + 2 * π * I) = exp z) ∧ (∀ z, exp (z + 4 * π * I) = exp z) ∧
      (4 * π * I) / (2 * π * I) = (2 : ℝ) ∧ exp 0 ≠ exp 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨fun z => by rw [exp_add, exp_two_pi_mul_I, mul_one], fun z => ?_, ?_, ?_⟩
  · rw [show z + 4 * π * I = z + 2 * π * I + 2 * π * I by ring, exp_add, exp_add,
      exp_two_pi_mul_I, mul_one, mul_one]
  · field_simp
    push_cast
    ring
  · rw [exp_zero]
    intro h
    have h' : ((Real.exp 1 : ℝ) : ℂ) = 1 := by rw [ofReal_exp]; push_cast; exact h.symm
    have h'' : Real.exp 1 = 1 := by exact_mod_cast h'
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith

/-- **Page 60, Théorème I** (the cross in the margin): an elliptic function without poles is a
constant. Also p. 74, a'). -/
@[montpellier "62, 60", montpellier "62, 74"]
theorem p60_theorem_I (L : PeriodPair) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h₁ : ∀ z, f (z + L.ω₁) = f z) (h₂ : ∀ z, f (z + L.ω₂) = f z) (z w : ℂ) : f z = f w := by
  have hper : ∀ z w, w ∈ L.lattice → f (z + w) = f z := by
    intro z w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hw
    have p₁ : Function.Periodic f L.ω₁ := h₁
    have p₂ : Function.Periodic f L.ω₂ := h₂
    rw [← add_assoc, (p₂.int_mul n) _, (p₁.int_mul m) _]
  exact hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous hper).isBounded z w

/-- An elliptic function of periods `ω₁`, `ω₂`: meromorphic on `ℂ` and periodic with both. -/
def IsEllipticFn (L : PeriodPair) (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ f.Periodic L.ω₁ ∧ f.Periodic L.ω₂

/-- **Page 60** (« L'ens. des val. prises par `f(z)` dans un par. des périodes est égal à
l'ensemble des valeurs prises dans tout le plan »): a function with the periods `ω₁`, `ω₂` takes
on the half-open parallelogram `{aω₁ + bω₂ | 0 ≤ a, b < 1}` all its values. -/
@[montpellier "62, 60"]
theorem p60_values (L : PeriodPair) {α : Type*} (f : ℂ → α) (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) : f '' ZSpan.fundamentalDomain L.basis = Set.range f := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨ZSpan.fract L.basis z, ZSpan.fract_mem_fundamentalDomain _ z, ?_⟩
  have hm : (ZSpan.floor L.basis z : ℂ) ∈ L.lattice := by
    rw [L.lattice_eq_span_range_basis]; exact (ZSpan.floor L.basis z).property
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
  rw [ZSpan.fract_apply, ← hmn, sub_add_eq_sub_sub]
  rw [(h₂.int_mul n).sub_eq, (h₁.int_mul m).sub_eq]

theorem periodic_deriv {f : ℂ → ℂ} {c : ℂ} (h : f.Periodic c) : (deriv f).Periodic c :=
  fun x => by rw [← deriv_comp_add_const, show (fun y => f (y + c)) = f from funext h]

/-- **Page 60** (« Remarque que la somme, le produit, le quotient, la dérivée, de fonctions
elliptiques de m. périodes sont de m. périodes »). -/
@[montpellier "62, 60"]
theorem p60_closed (L : PeriodPair) {f g : ℂ → ℂ} (hf : IsEllipticFn L f)
    (hg : IsEllipticFn L g) :
    IsEllipticFn L (f + g) ∧ IsEllipticFn L (f * g) ∧ IsEllipticFn L (f / g) ∧
      IsEllipticFn L (deriv f) := by
  obtain ⟨mf, f₁, f₂⟩ := hf
  obtain ⟨mg, g₁, g₂⟩ := hg
  exact ⟨⟨mf.add mg, f₁.add g₁, f₂.add g₂⟩, ⟨mf.mul mg, f₁.mul g₁, f₂.mul g₂⟩,
    ⟨mf.div mg, f₁.div g₁, f₂.div g₂⟩, ⟨mf.deriv, periodic_deriv f₁, periodic_deriv f₂⟩⟩

/-- **Page 61** (« Elle est paire »), and p. 75: `℘` is even (Mathlib). -/
@[montpellier "62, 61"]
theorem p61_even (L : PeriodPair) (z : ℂ) : ℘[L] (-z) = ℘[L] z :=
  L.weierstrassP_neg z

/-- **Pages 61, 79**: `℘'² = 4℘³ − g₂℘ − g₃` with `g₂ = 20c₁`, `g₃ = 28c₂`, where (pp. 63, 78)
`c₁ = 3 Σ' w⁻⁴`, `c₂ = 5 Σ' w⁻⁶` (Mathlib's `G₄`, `G₆`; its `℘` is that of the lattice of
`PeriodPair`, his `2ω₁ℤ + 2ω₂ℤ`). -/
@[montpellier "62, 61"]
theorem p61_differential_equation (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * ℘[L] z ^ 3 - 20 * (3 * L.G 4) * ℘[L] z - 28 * (5 * L.G 6) := by
  rw [L.derivWeierstrassP_sq z hz, PeriodPair.g₂, PeriodPair.g₃]
  ring

/-- **Page 61** (« `℘'ω₁ = ℘'ω₂ = ℘'ω₃ = 0` », and p. 78): `℘'` vanishes at the half-periods,
since it is odd and periodic. -/
@[montpellier "62, 61"]
theorem p61_derivWeierstrassP_half (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    ℘'[L] (w / 2) = 0 := by
  have h : ℘'[L] (w / 2) = -℘'[L] (w / 2) := by
    calc ℘'[L] (w / 2) = ℘'[L] (-(w / 2) + (⟨w, hw⟩ : L.lattice)) := by congr 1; push_cast; ring
      _ = ℘'[L] (-(w / 2)) := L.derivWeierstrassP_add_coe _ _
      _ = -℘'[L] (w / 2) := L.derivWeierstrassP_neg _
  exact CharZero.eq_neg_self_iff.1 h

/-- **Page 61**: `e = ℘(ω/2)` is a root of `4Z³ − g₂Z − g₃` at each half-period not in the
lattice (`ω₁/2`, `ω₂/2`, `(ω₁ + ω₂)/2`). -/
@[montpellier "62, 61"]
theorem p61_e_root (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) (hw2 : w / 2 ∉ L.lattice) :
    4 * ℘[L] (w / 2) ^ 3 - L.g₂ * ℘[L] (w / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (w / 2) hw2
  rw [p61_derivWeierstrassP_half L hw] at this
  linear_combination -this

theorem isOpen_compl_lattice (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

/-- The complement of the lattice is connected (the lattice is countable). -/
theorem isPreconnected_compl_lattice (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).isPreconnected

/-- `℘'` does not vanish identically off the lattice: otherwise `℘` would be constant there,
against its double pole at `0`. -/
theorem not_eqOn_derivWeierstrassP_zero (L : PeriodPair) :
    ¬ Set.EqOn ℘'[L] 0 (L.lattice : Set ℂ)ᶜ := by
  intro h
  obtain ⟨a, ha⟩ := (isOpen_compl_lattice L).exists_is_const_of_deriv_eq_zero
    (isPreconnected_compl_lattice L) L.differentiableOn_weierstrassP
    (fun z hz => by rw [L.deriv_weierstrassP]; exact h hz)
  have h1 : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => a := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hz0
    exact ha z fun hzl => hz ⟨hzl, hz0⟩
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr h1] at h2
  classical
  rw [meromorphicOrderAt_const] at h2
  split_ifs at h2 <;> exact absurd h2 (by decide)

theorem hasDerivAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := ((L.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

/-- **Page 61** (and p. 80, (6)): `℘'' = 6℘² − g₂/2` off the lattice. Differentiating the
differential equation gives `2℘'(℘'' − 6℘² + g₂/2) = 0`; `℘'` is not identically zero, and the
complement of the lattice is connected. -/
@[montpellier "62, 61"]
theorem p61_second_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hU := isOpen_compl_lattice L
  have hP : AnalyticOnNhd ℂ ℘[L] (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  have hP' : AnalyticOnNhd ℂ ℘'[L] (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_derivWeierstrassP
  set h : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hdef
  have hh : AnalyticOnNhd ℂ h (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    have := (hP' w hw).deriv
    have := hP w hw
    fun_prop
  have key : ∀ w ∉ L.lattice, ℘'[L] w * h w = 0 := by
    intro w hw
    have hev : (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)) =ᶠ[𝓝 w]
        fun _ => (0 : ℂ) := by
      filter_upwards [hU.mem_nhds hw] with x hx
      rw [L.derivWeierstrassP_sq x hx]; ring
    have hd := hev.deriv_eq
    have d1 := hasDerivAt_weierstrassP L hw
    have d2 : HasDerivAt ℘'[L] (deriv ℘'[L] w) w := (hP' w hw).differentiableAt.hasDerivAt
    have d3 : HasDerivAt (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃))
        (2 * ℘'[L] w * deriv ℘'[L] w - (12 * ℘[L] w ^ 2 * ℘'[L] w - L.g₂ * ℘'[L] w)) w := by
      convert (d2.pow 2).sub ((((d1.pow 3).const_mul 4).sub (d1.const_mul L.g₂)).sub_const L.g₃)
        using 1
      norm_num
      ring
    rw [d3.deriv, deriv_const] at hd
    simp only [hdef]
    linear_combination hd / 2
  rcases (hP' z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (hP'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_lattice L) hz h0) (not_eqOn_derivWeierstrassP_zero L)
  · have hfreq : ∃ᶠ w in 𝓝[≠] z, h w = 0 := by
      refine Eventually.frequently ?_
      filter_upwards [hne, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
      exact (mul_eq_zero.1 (key w hwU)).resolve_left hw
    have := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_compl_lattice L)
      hz hfreq hz
    simp only [hdef, Pi.zero_apply] at this
    exact sub_eq_zero.1 this

/-- **Page 61** (and p. 80, (6)): `℘''' = 12℘℘'` off the lattice. -/
@[montpellier "62, 61"]
theorem p61_third_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv ℘'[L]) z = 12 * ℘[L] z * ℘'[L] z := by
  have hev : deriv ℘'[L] =ᶠ[𝓝 z] fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw using
      p61_second_derivative L hw
  rw [hev.deriv_eq]
  have d : HasDerivAt (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) (12 * ℘[L] z * ℘'[L] z) z := by
    convert (((hasDerivAt_weierstrassP L hz).pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1
    norm_num
    ring
  exact d.deriv

open Polynomial in
/-- The polynomials of page 61: `P₀ = X`,
`P_{n+1} = (6X² − g₂/2) P_n' + (4X³ − g₂X − g₃) P_n''`, so that `℘^{(2n)} = P_n(℘)`. -/
noncomputable def wpPoly (g₂ g₃ : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (C 6 * X ^ 2 - C (g₂ / 2)) * derivative (wpPoly g₂ g₃ n) +
      (C 4 * X ^ 3 - C g₂ * X - C g₃) * derivative (derivative (wpPoly g₂ g₃ n))

open Polynomial in
/-- `P_n` has degree at most `n + 1`, and its coefficient of `X^{n+1}` is `(2n + 1)!`. -/
theorem wpPoly_degree (g₂ g₃ : ℂ) (n : ℕ) :
    (wpPoly g₂ g₃ n).natDegree ≤ n + 1 ∧
      (wpPoly g₂ g₃ n).coeff (n + 1) = (Nat.factorial (2 * n + 1) : ℂ) := by
  induction n with
  | zero => simp [wpPoly]
  | succ n ih =>
    obtain ⟨hd, hc⟩ := ih
    set P := wpPoly g₂ g₃ n with hP
    have hz : ∀ m, n + 1 < m → P.coeff m = 0 := fun m hm =>
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hm)
    have hd1 : (derivative P).natDegree ≤ n := by
      have := natDegree_derivative_le P; omega
    constructor
    · show (wpPoly g₂ g₃ (n + 1)).natDegree ≤ n + 1 + 1
      simp only [wpPoly, ← hP]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · refine (natDegree_mul_le).trans ?_
        have : (C (6 : ℂ) * X ^ 2 - C (g₂ / 2)).natDegree ≤ 2 := by compute_degree
        omega
      · rcases n with _ | k
        · have h0 : (derivative P).natDegree = 0 := by omega
          rw [derivative_of_natDegree_zero h0, mul_zero, natDegree_zero]; omega
        · refine (natDegree_mul_le).trans ?_
          have : (C (4 : ℂ) * X ^ 3 - C g₂ * X - C g₃).natDegree ≤ 3 := by compute_degree
          have := natDegree_derivative_le (derivative P)
          omega
    · show (wpPoly g₂ g₃ (n + 1)).coeff (n + 1 + 1) = _
      simp only [wpPoly, ← hP]
      have e1 : (C (6 : ℂ) * X ^ 2 - C (g₂ / 2)) * derivative P =
          C 6 * (X ^ 2 * derivative P) - C (g₂ / 2) * derivative P := by ring
      have e2 : (C (4 : ℂ) * X ^ 3 - C g₂ * X - C g₃) * derivative (derivative P) =
          C 4 * (X ^ 3 * derivative (derivative P)) - C g₂ * (X ^ 1 * derivative (derivative P))
            - C g₃ * derivative (derivative P) := by ring
      rw [coeff_add, e1, e2]
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
      rw [hz (n + 1 + 1 + 1) (by omega), hz (n + 1 + 1 + 1 + 1) (by omega),
        hz (n + 1 + 1 - 1 + 1 + 1) (by omega)]
      rcases n with _ | k
      · simp only [hc]; norm_num [Nat.factorial]
      · simp only [show 2 ≤ k + 1 + 1 + 1 from by omega, show 3 ≤ k + 1 + 1 + 1 from by omega,
          ite_true, show k + 1 + 1 + 1 - 2 = k + 1 from by omega,
          show k + 1 + 1 + 1 - 3 + 1 + 1 = k + 1 + 1 from by omega, hc]
        have hf : ((2 * (k + 1 + 1) + 1).factorial : ℂ) =
            (2 * (k + 1) + 1 + 1 + 1) * ((2 * (k + 1) + 1 + 1) * (2 * (k + 1) + 1).factorial) := by
          rw [show 2 * (k + 1 + 1) + 1 = (2 * (k + 1) + 1) + 1 + 1 from by ring,
            Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        rw [hf]
        push_cast
        ring

theorem iteratedDeriv_weierstrassP_eq (L : PeriodPair) (n : ℕ) :
    (∀ z ∉ L.lattice, iteratedDeriv (2 * n) ℘[L] z = (wpPoly L.g₂ L.g₃ n).eval (℘[L] z)) ∧
    (∀ z ∉ L.lattice, iteratedDeriv (2 * n + 1) ℘[L] z =
      ℘'[L] z * (Polynomial.derivative (wpPoly L.g₂ L.g₃ n)).eval (℘[L] z)) := by
  have hU := isOpen_compl_lattice L
  induction n with
  | zero =>
    refine ⟨fun z _ => by simp [wpPoly], fun z _ => by simp [wpPoly]⟩
  | succ n ih =>
    obtain ⟨-, h1⟩ := ih
    set Q := Polynomial.derivative (wpPoly L.g₂ L.g₃ n)
    have hev : ∀ z ∉ L.lattice, iteratedDeriv (2 * n + 1) ℘[L] =ᶠ[𝓝 z]
        fun w => ℘'[L] w * Q.eval (℘[L] w) := fun z hz => by
      filter_upwards [hU.mem_nhds hz] with w hw using h1 w hw
    have heven : ∀ z ∉ L.lattice,
        iteratedDeriv (2 * (n + 1)) ℘[L] z = (wpPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] z) := by
      intro z hz
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iteratedDeriv_succ, (hev z hz).deriv_eq]
      have d1 := hasDerivAt_weierstrassP L hz
      have d2 : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
        (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
      have d : HasDerivAt (fun w => ℘'[L] w * Q.eval (℘[L] w))
          (deriv ℘'[L] z * Q.eval (℘[L] z) +
            ℘'[L] z * ((Polynomial.derivative Q).eval (℘[L] z) * ℘'[L] z)) z :=
        d2.mul ((Q.hasDerivAt (℘[L] z)).comp z d1)
      rw [d.deriv, p61_second_derivative L hz]
      have hsq := L.derivWeierstrassP_sq z hz
      simp only [wpPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [show Polynomial.derivative (Polynomial.derivative (wpPoly L.g₂ L.g₃ n)) =
        Polynomial.derivative Q from rfl]
      linear_combination (Polynomial.eval (℘[L] z) (Polynomial.derivative Q)) * hsq
    refine ⟨heven, fun z hz => ?_⟩
    have hev2 : iteratedDeriv (2 * (n + 1)) ℘[L] =ᶠ[𝓝 z]
        fun w => (wpPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] w) := by
      filter_upwards [hU.mem_nhds hz] with w hw using heven w hw
    have d : HasDerivAt (fun w => (wpPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] w))
        ((Polynomial.derivative (wpPoly L.g₂ L.g₃ (n + 1))).eval (℘[L] z) * ℘'[L] z) z :=
      (Polynomial.hasDerivAt _ _).comp z (hasDerivAt_weierstrassP L hz)
    rw [iteratedDeriv_succ, hev2.deriv_eq, d.deriv]
    ring

/-- **Page 61** (« `℘^{(2n)}z` s'exprime en fonction de `℘z` par un polynôme de degré `n + 1` ;
`℘^{(2n+1)}z` par le produit par `℘'z` d'un polynôme en `℘z` de degré `n` »). -/
@[montpellier "62, 61"]
theorem p61_higher_derivatives (L : PeriodPair) (n : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree = n + 1 ∧ (Polynomial.derivative P).natDegree = n ∧
      ∀ z ∉ L.lattice, iteratedDeriv (2 * n) ℘[L] z = P.eval (℘[L] z) ∧
        iteratedDeriv (2 * n + 1) ℘[L] z = ℘'[L] z * (Polynomial.derivative P).eval (℘[L] z) := by
  obtain ⟨hd, hc⟩ := wpPoly_degree L.g₂ L.g₃ n
  have hdeg : (wpPoly L.g₂ L.g₃ n).natDegree = n + 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (by
      rw [hc]; exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨wpPoly L.g₂ L.g₃ n, hdeg, by rw [Polynomial.natDegree_derivative, hdeg]; rfl,
    fun z hz => ⟨(iteratedDeriv_weierstrassP_eq L n).1 z hz,
      (iteratedDeriv_weierstrassP_eq L n).2 z hz⟩⟩

/-- His `c_k = (2k + 1) Σ' w^{-2k-2}` (p. 78, (3)), in Mathlib's `G`. -/
noncomputable def cCoeff (L : PeriodPair) (k : ℕ) : ℂ := (2 * k + 1) * L.G (2 * k + 2)

theorem weierstrassP_sub_inv_sq (L : PeriodPair) (z : ℂ) :
    ℘[L] z - 1 / z ^ 2 = L.weierstrassPExcept 0 z := by
  have := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]; ring

/-- **Page 78, (2), (3)**: `℘z − 1/z²` is analytic at `0`, with the power series
`Σ_{i ≥ 1} (i + 1) G_{i+2} zⁱ`: its coefficient of `z^{2k}` is `c_k` (`p78_coeff_even`), those of
odd order vanish (`p78_coeff_odd`), and so does the constant term. -/
@[montpellier "62, 78"]
theorem p78_series (L : PeriodPair) :
    HasFPowerSeriesAt (fun z => ℘[L] z - 1 / z ^ 2)
      (FormalMultilinearSeries.ofScalars ℂ fun i : ℕ =>
        if i = 0 then 0 else (i + 1) * L.G (i + 2)) 0 := by
  have := L.hasFPowerSeriesAt_weierstrassPExcept 0
  simp only [weierstrassPExcept_zero, sumInvPow_zero] at this
  convert this using 1
  ext z
  exact weierstrassP_sub_inv_sq L z

@[montpellier "62, 78"]
theorem p78_coeff_even (L : PeriodPair) (k : ℕ) (hk : k ≠ 0) :
    (fun i : ℕ => if i = 0 then (0 : ℂ) else (i + 1) * L.G (i + 2)) (2 * k) = cCoeff L k := by
  simp only [cCoeff, hk, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ite_false]
  push_cast; ring

@[montpellier "62, 78"]
theorem p78_coeff_odd (L : PeriodPair) (k : ℕ) :
    (fun i : ℕ => if i = 0 then (0 : ℂ) else (i + 1) * L.G (i + 2)) (2 * k + 1) = 0 := by
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  rw [L.G_eq_zero_of_odd _ ⟨k + 1, by ring⟩, mul_zero]

/-- **Page 79** (« `g₂ = 20c₁`, `g₃ = 28c₂` »), with `c₁`, `c₂` the coefficients of
`p78_series`. -/
@[montpellier "62, 79"]
theorem p79_g (L : PeriodPair) : L.g₂ = 20 * cCoeff L 1 ∧ L.g₃ = 28 * cCoeff L 2 := by
  constructor <;> simp only [PeriodPair.g₂, PeriodPair.g₃, cCoeff] <;> norm_num <;> ring

/-- A function with the periods `ω₁`, `ω₂` has every period of the lattice. -/
theorem periodic_of_mem_lattice (L : PeriodPair) {g : ℂ → ℂ} (h₁ : g.Periodic L.ω₁)
    (h₂ : g.Periodic L.ω₂) {l : ℂ} (hl : l ∈ L.lattice) : g.Periodic l := by
  induction hl using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  | zero => exact fun z => by rw [add_zero]
  | add x y _ _ hx hy => exact hx.add_period hy
  | smul a x _ hx => exact hx.zsmul a

/-- **Page 61** (« fonction elliptique d'ordre 2, admettant pour pôle double l'origine … et telle
que `℘z − 1/z² → 0` »): the intrinsic definition determines `℘`. A function with the periods
`ω₁`, `ω₂`, holomorphic off the lattice, with `f z − 1/z² → 0` at `0`, is `℘` off the lattice:
`f − ℘` extends to a bounded entire function, constant by Liouville, and zero at `0`.
Also p. 75. -/
@[montpellier "62, 61", montpellier "62, 75"]
theorem p61_unique (L : PeriodPair) {f : ℂ → ℂ} (h₁ : f.Periodic L.ω₁) (h₂ : f.Periodic L.ω₂)
    (hd : ∀ z ∉ L.lattice, DifferentiableAt ℂ f z)
    (h0 : Tendsto (fun z => f z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ∀ z ∉ L.lattice, f z = ℘[L] z := by
  classical
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else f z - ℘[L] z with hg
  have hper : ∀ l ∈ L.lattice, g.Periodic l := by
    intro l hl z
    have hfl : f.Periodic l := periodic_of_mem_lattice L h₁ h₂ hl
    have hp : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := by
      constructor
      · intro h
        have := L.lattice.sub_mem h hl
        rwa [add_sub_cancel_right] at this
      · intro h
        exact L.lattice.add_mem h hl
    simp only [hg, hmem, hfl z, hp]
  have hdiff : ∀ z ∉ L.lattice, DifferentiableAt ℂ g z := by
    intro z hz
    have hev : g =ᶠ[𝓝 z] fun w => f w - ℘[L] w := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      have hw' : w ∉ L.lattice := hw
      simp only [hg, hw', ↓reduceIte]
    exact ((hd z hz).sub
      ((L.analyticOnNhd_weierstrassP z hz).differentiableAt)).congr_of_eventuallyEq hev
  have hc0 : ContinuousAt g 0 := by
    have hl : Tendsto (fun z => ℘[L] z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have := (p78_series L).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      simp only [L.weierstrassP_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, sub_zero] at this
      exact this
    have hlim : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      have := h0.sub hl
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw0 hw
      have hwl : w ∉ L.lattice := fun h => hw ⟨h, hw0⟩
      simp only [hg, hwl, ↓reduceIte]
      ring
    have hg0 : g 0 = 0 := by simp only [hg, zero_mem, ↓reduceIte]
    refine continuousWithinAt_compl_self.1 ?_
    rw [ContinuousWithinAt, hg0]
    exact hlim
  have hcl : ∀ l ∈ L.lattice, ContinuousAt g l := by
    intro l hl
    have e : g = fun w => g (w - l) := funext fun w => by
      have := hper l hl (w - l)
      rwa [sub_add_cancel] at this
    rw [e]
    exact ContinuousAt.comp_of_eq hc0 (by fun_prop) (sub_self l)
  have hdl : ∀ l ∈ L.lattice, DifferentiableAt ℂ g l := by
    intro l hl
    have hs := L.compl_lattice_sdiff_singleton_mem_nhds l
    have hon : DifferentiableOn ℂ g ((L.lattice : Set ℂ) \ {l})ᶜ := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
        ⟨?_, hcl l hl⟩
      intro w hw
      have hwl : w ∉ L.lattice := fun h => hw.1 ⟨h, hw.2⟩
      exact (hdiff w hwl).differentiableWithinAt
    exact hon.differentiableAt hs
  have hD : Differentiable ℂ g := fun z => by
    by_cases hz : z ∈ L.lattice
    · exact hdl z hz
    · exact hdiff z hz
  have hb : Bornology.IsBounded (Set.range g) := by
    rw [← p60_values L g (hper _ L.ω₁_mem_lattice) (hper _ L.ω₂_mem_lattice)]
    have hK : IsCompact (closure (ZSpan.fundamentalDomain L.basis)) :=
      (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
    exact (hK.image hD.continuous).isBounded.subset (Set.image_mono subset_closure)
  intro z hz
  have hz0 := hD.apply_eq_apply_of_bounded hb z 0
  have hg0 : g 0 = 0 := by simp only [hg, zero_mem, ↓reduceIte]
  rw [hg0] at hz0
  simp only [hg, hz, ↓reduceIte] at hz0
  exact sub_eq_zero.1 hz0

/-- **Page 80, (7)**: from `℘ = z⁻² + c₁z² + c₂z⁴ + c₃z⁶ + c₄z⁸ + ⋯` and `℘'' = 6℘² − g₂/2`
(`g₂ = 20c₁`), the coefficients of `z⁴` and `z⁶` give `30c₃ = 6(2c₃ + c₁²)` and
`56c₄ = 6(2c₄ + 2c₁c₂)`, whence `c₃ = c₁²/3` and `c₄ = 3c₁c₂/11`. The algebraic step. -/
@[montpellier "62, 80"]
theorem p80_coefficients {c₁ c₂ c₃ c₄ : ℂ} (h₃ : 30 * c₃ = 6 * (2 * c₃ + c₁ ^ 2))
    (h₄ : 56 * c₄ = 6 * (2 * c₄ + 2 * c₁ * c₂)) : c₃ = c₁ ^ 2 / 3 ∧ c₄ = 3 / 11 * c₁ * c₂ := by
  constructor
  · linear_combination h₃ / 18
  · linear_combination h₄ / 44

/-- The `(k + 2)`-th derivative of `z² f(z)` at `0`. -/
theorem iteratedDeriv_sq_mul_zero {f : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (k : ℕ) :
    iteratedDeriv (k + 2) (fun z => z ^ 2 * f z) 0 =
      ((k + 2).choose 2 * 2 : ℕ) * iteratedDeriv k f 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (hf.of_le le_top), Finset.sum_eq_single 2]
  · simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte, show k + 2 - 2 = k by omega]
    push_cast
    ring
  · intro b _ hb
    simp only [iteratedDeriv_fun_pow_zero, hb, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

open scoped Nat in
/-- **Page 80, (7)**, from the series: `c₃ = c₁²/3`, `c₄ = 3c₁c₂/11` for the coefficients
`c_k = (2k + 1)G_{2k+2}` of `℘`. With `F = ℘ − z⁻²`, (6) gives
`z²F'' = 12F + 6z²F² − (g₂/2)z²` near `0`; its derivatives of order 6 and 8 at `0`, by Leibniz's
rule, are the coefficient equations of `p80_coefficients`. -/
@[montpellier "62, 80"]
theorem p80_series_coefficients (L : PeriodPair) :
    cCoeff L 3 = cCoeff L 1 ^ 2 / 3 ∧ cCoeff L 4 = 3 / 11 * cCoeff L 1 * cCoeff L 2 := by
  set F := L.weierstrassPExcept 0 with hFdef
  have hA : AnalyticAt ℂ F 0 := L.analyticAt_weierstrassPExcept 0
  have hF0 : F 0 = 0 := by
    have := weierstrassP_sub_inv_sq L 0
    rw [L.weierstrassP_zero] at this
    rw [hFdef, ← this]
    simp
  have hd : ∀ n, iteratedDeriv n F 0 = if n = 0 then 0 else ((n + 1)! : ℂ) * L.G (n + 2) := by
    intro n
    have := L.iteratedDeriv_weierstrassPExcept_self 0 (n := n)
    rw [L.sumInvPow_zero] at this
    rw [hFdef, this]
    split_ifs
    · exact hF0
    · rfl
  have hodd : ∀ m, L.G (2 * m + 1) = 0 := fun m => L.G_eq_zero_of_odd _ ⟨m, rfl⟩
  -- the differential equation, near `0`
  set A := deriv (deriv F) with hAdef
  have hAz : ∀ z ∉ L.lattice,
      z ^ 2 * A z = 12 * F z + 6 * (z ^ 2 * (F z * F z)) - L.g₂ / 2 * z ^ 2 := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
    have hU : IsOpen ((L.lattice : Set ℂ) \ {0})ᶜ := L.isOpen_compl_lattice_sdiff
    have hzU : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := fun h => hz h.1
    have hev : deriv F =ᶠ[𝓝 z] L.derivWeierstrassPExcept 0 := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw
    have h1 : A z = deriv (L.derivWeierstrassPExcept 0) z := hev.deriv_eq
    have hdef : L.derivWeierstrassPExcept 0 = fun w => ℘'[L] w + 2 / w ^ 3 := by
      funext w
      have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ w
      simpa using this
    have hP' : HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
      rw [← p61_second_derivative L hz]
      exact ((L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt
    have hinv : HasDerivAt (fun w : ℂ => 2 / w ^ 3) (-6 / z ^ 4) z := by
      have := ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz0)).const_mul 2
      convert this using 1
      · funext w; simp only [div_eq_mul_inv, Pi.inv_apply]
      · field_simp
        ring
    have h2 : deriv (fun w => ℘'[L] w + 2 / w ^ 3) z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 + -6 / z ^ 4 :=
      (hP'.add hinv).deriv
    rw [h1, hdef, h2]
    have hP : ℘[L] z = F z + 1 / z ^ 2 := by
      rw [hFdef, ← weierstrassP_sub_inv_sq L z]; ring
    rw [hP]
    field_simp
    ring
  have hFc : ContDiffAt ℂ ⊤ F 0 := hA.contDiffAt
  have hAc : ContDiffAt ℂ ⊤ A 0 := hA.deriv.deriv.contDiffAt
  have hH : (fun z => z ^ 2 * A z - 12 * F z - 6 * (z ^ 2 * (F z * F z)) + L.g₂ / 2 * z ^ 2)
      =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases h0 : z = 0
    · rw [h0, hF0]; ring
    · have hz' : z ∉ L.lattice := fun h => hz ⟨h, h0⟩
      rw [hAz z hz']; ring
  have hAk : ∀ k, iteratedDeriv k A 0 = iteratedDeriv (k + 2) F 0 := fun k => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have expand : ∀ k, iteratedDeriv (k + 2)
      (fun z => z ^ 2 * A z - 12 * F z - 6 * (z ^ 2 * (F z * F z)) + L.g₂ / 2 * z ^ 2) 0 =
      ((k + 2).choose 2 * 2 : ℕ) * iteratedDeriv (k + 2) F 0 - 12 * iteratedDeriv (k + 2) F 0 -
        6 * (((k + 2).choose 2 * 2 : ℕ) * iteratedDeriv k (fun z => F z * F z) 0) +
        L.g₂ / 2 * iteratedDeriv (k + 2) (fun z : ℂ => z ^ 2) 0 := by
    intro k
    have hAn : ContDiffAt ℂ (k + 2 : ℕ) A 0 := hAc.of_le le_top
    have hFn : ContDiffAt ℂ (k + 2 : ℕ) F 0 := hFc.of_le le_top
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_sq_mul_zero hAc, iteratedDeriv_sq_mul_zero (hFc.mul hFc), hAk]
  have hsq : ∀ m, iteratedDeriv m (fun z => F z * F z) 0 =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * iteratedDeriv i F 0 *
        iteratedDeriv (m - i) F 0 := fun m =>
    iteratedDeriv_fun_mul (hFc.of_le le_top) (hFc.of_le le_top)
  have h3 : L.G 3 = 0 := hodd 1
  have h5 : L.G 5 = 0 := hodd 2
  have h7 : L.G 7 = 0 := hodd 3
  have e6 := (expand 4).symm.trans ((hH.iteratedDeriv 6).eq_of_nhds)
  have e8 := (expand 6).symm.trans ((hH.iteratedDeriv 8).eq_of_nhds)
  rw [hsq] at e6 e8
  norm_num [Finset.sum_range_succ, hd, Nat.factorial, Nat.choose, h3, h5, h7,
    iteratedDeriv_fun_pow_zero] at e6 e8
  have c1 : cCoeff L 1 = 3 * L.G 4 := by simp only [cCoeff]; norm_num
  have c2 : cCoeff L 2 = 5 * L.G 6 := by simp only [cCoeff]; norm_num
  have c3 : cCoeff L 3 = 7 * L.G 8 := by simp only [cCoeff]; norm_num
  have c4 : cCoeff L 4 = 9 * L.G 10 := by simp only [cCoeff]; norm_num
  rw [c1, c2, c3, c4]
  constructor
  · linear_combination e6 / 12960
  · linear_combination e8 / 1774080

/-! ### Pages 65–72: Legendre's functions through `℘` -/

/-- **Page 65, 1°**: with `e₁ = (1 + k²)/6`, `e₂ = −(k² + 6k + 1)/12`, `e₃ = −(k² − 6k + 1)/12`
and `℘'² = 4Π(℘ − eᵢ)`, `Z = (12℘ − (5 − k²))/(12℘ − (5k² − 1))` satisfies
`Z'²(12℘ − (5k² − 1))⁴ = ((12℘ − (5k² − 1))² − N²)((12℘ − (5k² − 1))² − k²N²)`, i.e.
`Z'² = (1 − Z²)(1 − k²Z²)`, where `N = 12℘ − (5 − k²)` and `Z' = 72(1 − k²)℘'/(12℘ − (5k² − 1))²`;
and `℘(z₀) = (5 − k²)/12`, `℘'(z₀) = −(1 − k²)/2` are consistent and give `Z(0) = 0`,
`Z'(0) = 1`. -/
@[montpellier "62, 65"]
theorem p65_sn_first (k P P' : ℂ)
    (hP : P' ^ 2 = 4 * (P - (1 + k ^ 2) / 6) * (P + (k ^ 2 + 6 * k + 1) / 12) *
      (P + (k ^ 2 - 6 * k + 1) / 12)) :
    (72 * (1 - k ^ 2) * P') ^ 2 =
      ((12 * P - (5 * k ^ 2 - 1)) ^ 2 - (12 * P - (5 - k ^ 2)) ^ 2) *
        ((12 * P - (5 * k ^ 2 - 1)) ^ 2 - k ^ 2 * (12 * P - (5 - k ^ 2)) ^ 2) := by
  linear_combination 72 ^ 2 * (1 - k ^ 2) ^ 2 * hP

theorem p65_sn_initial (k : ℂ) (hk : 1 - k ^ 2 ≠ 0) :
    (-(1 - k ^ 2) / 2) ^ 2 = 4 * ((5 - k ^ 2) / 12 - (1 + k ^ 2) / 6) *
        ((5 - k ^ 2) / 12 + (k ^ 2 + 6 * k + 1) / 12) *
          ((5 - k ^ 2) / 12 + (k ^ 2 - 6 * k + 1) / 12) ∧
      12 * ((5 - k ^ 2) / 12) - (5 - k ^ 2) = 0 ∧
      72 * (1 - k ^ 2) * ((1 - k ^ 2) / 2) /
        (12 * ((5 - k ^ 2) / 12) - (5 * k ^ 2 - 1)) ^ 2 = 1 := by
  refine ⟨by ring, by ring, ?_⟩
  rw [show 12 * ((5 - k ^ 2) / 12) - (5 * k ^ 2 - 1) = 6 * (1 - k ^ 2) by ring]
  field_simp
  ring

/-- `℘'² = 4Π(℘ − eᵢ)` for `e₁ = −(1 + k²)/3`, `e₂ = (2 − k²)/3`, `e₃ = (2k² − 1)/3`, in the form
`4(℘ − e₁)(k² − (℘ − e₁))(1 − (℘ − e₁))`. -/
theorem key_second (k P P' : ℂ)
    (hP : P' ^ 2 = 4 * (P + (1 + k ^ 2) / 3) * (P - (2 - k ^ 2) / 3) * (P - (2 * k ^ 2 - 1) / 3)) :
    P' ^ 2 = 4 * (P + (1 + k ^ 2) / 3) * (k ^ 2 - (P + (1 + k ^ 2) / 3)) *
      (1 - (P + (1 + k ^ 2) / 3)) := by
  linear_combination hP

/-- **Page 66, 2°**: `Z² = (1/k²)(℘ − e₁)` solves `(Z²)'² = 4Z²(1 − Z²)(1 − k²Z²)`. -/
@[montpellier "62, 66"]
theorem p66_sn_second (k P P' : ℂ) (hk : k ≠ 0)
    (hP : P' ^ 2 = 4 * (P + (1 + k ^ 2) / 3) * (P - (2 - k ^ 2) / 3) * (P - (2 * k ^ 2 - 1) / 3)) :
    (P' / k ^ 2) ^ 2 = 4 * ((P + (1 + k ^ 2) / 3) / k ^ 2) * (1 - (P + (1 + k ^ 2) / 3) / k ^ 2) *
      (1 - k ^ 2 * ((P + (1 + k ^ 2) / 3) / k ^ 2)) := by
  rw [div_pow, key_second k P P' hP]
  field_simp

/-- **Page 66, 3°**: `Z² = 1/(℘ − e₁)` solves the same equation. -/
@[montpellier "62, 66"]
theorem p66_sn_third (k P P' : ℂ) (hP1 : P + (1 + k ^ 2) / 3 ≠ 0)
    (hP : P' ^ 2 = 4 * (P + (1 + k ^ 2) / 3) * (P - (2 - k ^ 2) / 3) * (P - (2 * k ^ 2 - 1) / 3)) :
    (-P' / (P + (1 + k ^ 2) / 3) ^ 2) ^ 2 = 4 * (1 / (P + (1 + k ^ 2) / 3)) *
      (1 - 1 / (P + (1 + k ^ 2) / 3)) * (1 - k ^ 2 * (1 / (P + (1 + k ^ 2) / 3))) := by
  have key := key_second k P P' hP
  generalize P + (1 + k ^ 2) / 3 = Q at *
  rw [div_pow, neg_sq, key]
  field_simp
  ring

/-- **Page 66**: `(℘ z − e₁)(℘(z − ω₁) − e₁)` is the constant `(e₁ − e₂)(e₁ − e₃) = 3e₁² − g₂/4`
(`Σ eᵢ = 0`, `g₂ = −4Σ eᵢeⱼ`), which is `k²` for the roots of 2°. -/
@[montpellier "62, 66"]
theorem p66_product (e₁ e₂ e₃ : ℂ) (h : e₁ + e₂ + e₃ = 0) :
    (e₁ - e₂) * (e₁ - e₃) = 3 * e₁ ^ 2 - (-4 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) / 4 := by
  obtain rfl : e₃ = -e₁ - e₂ := by linear_combination h
  ring

/-- **Page 72, (2)**: `e₂ − e₁ = 1`, `e₃ − e₁ = k²`, `Σ eᵢ = 0`, and `(e₁ − e₂)(e₁ − e₃) = k²`. -/
@[montpellier "62, 72"]
theorem p72_e (k : ℂ) :
    (2 - k ^ 2) / 3 - -(1 + k ^ 2) / 3 = 1 ∧ (2 * k ^ 2 - 1) / 3 - -(1 + k ^ 2) / 3 = k ^ 2 ∧
      -(1 + k ^ 2) / 3 + (2 - k ^ 2) / 3 + (2 * k ^ 2 - 1) / 3 = 0 ∧
      (-(1 + k ^ 2) / 3 - (2 - k ^ 2) / 3) * (-(1 + k ^ 2) / 3 - (2 * k ^ 2 - 1) / 3) = k ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Page 69**: the derivation formulas (11) and the quadratic relations (12) give (13):
`cn'² = (1 − cn²)(1 − k² + k² cn²)`, `dn'² = (1 − dn²)(dn² − (1 − k²))`, and the third relation
of (12), `dn² − k² cn² = 1 − k²`. -/
@[montpellier "62, 69"]
theorem p69_thirteen {k s c d s' c' d' : ℂ} (h₁ : s' = c * d) (h₂ : c' = -s * d)
    (h₃ : d' = -k ^ 2 * s * c) (hc : c ^ 2 + s ^ 2 = 1) (hd : d ^ 2 + k ^ 2 * s ^ 2 = 1) :
    c' ^ 2 = (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) ∧
      d' ^ 2 = (1 - d ^ 2) * (d ^ 2 - (1 - k ^ 2)) ∧ d ^ 2 - k ^ 2 * c ^ 2 = 1 - k ^ 2 ∧
      s' ^ 2 = (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) := by
  subst h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s ^ 2 * hd + (1 - k ^ 2 * (1 - c ^ 2 + s ^ 2)) * hc
  · linear_combination k ^ 4 * s ^ 2 * hc + (k ^ 2 - k ^ 2 * s ^ 2 + d ^ 2 - 1) * hd
  · linear_combination hd - k ^ 2 * hc
  · linear_combination d ^ 2 * hc + (1 - s ^ 2) * hd

/-- **Page 69**: the page sets `ρ = k/√(1 − k²)` for `cn`; then `1 − ρ²Z²` is not the factor
`1 + (k²/(1 − k²))Z²` of (13) (here `k² = 1/4`, `Z = 1`). -/
@[montpellier "62, 69"]
theorem p69_rho_page_false : (1 : ℝ) - ((1 / 4) / (1 - 1 / 4)) * 1 ^ 2 ≠
    1 + ((1 / 4) / (1 - 1 / 4)) * 1 ^ 2 := by
  norm_num

/-- **Page 69**, corrected: `ρ = ik/√(1 − k²)`, `ρ² = −k²/(1 − k²)`. -/
theorem p69_rho_corrected (k r Z : ℂ) (hr : r ^ 2 = 1 - k ^ 2) :
    1 - (I * k / r) ^ 2 * Z ^ 2 = 1 + k ^ 2 / (1 - k ^ 2) * Z ^ 2 := by
  rw [div_pow, mul_pow, I_sq, hr]
  ring

/-! ### Page 85: the function `Θ` -/

/-- The page's term `(−1)ⁿ e^{(n − ½)² iπt + (2n − 1) iπv}`. -/
noncomputable def θterm (v t : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * exp ((n - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v)

/-- **Page 85, (1)**: `Θ(v|t) = −(1/i) Σ (−1)ⁿ e^{(n − ½)² iπt + (2n − 1) iπv}`. -/
noncomputable def Θ (v t : ℂ) : ℂ := -(1 / I) * ∑' n : ℤ, θterm v t n

theorem exp_odd_mul_pi_I (n : ℤ) : exp ((2 * n - 1) * I * π) = -1 := by
  rw [show (2 * (n : ℂ) - 1) * I * π = n * (2 * π * I) - π * I by ring, exp_sub,
    exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
  ring

/-- **Page 85, (4)**: `Θ(v + 1|t) = −Θ(v|t)`. -/
@[montpellier "62, 85"]
theorem p85_theta_add_one (v t : ℂ) : Θ (v + 1) t = -Θ v t := by
  have h : ∀ n, θterm (v + 1) t n = -θterm v t n := by
    intro n
    simp only [θterm]
    rw [show (n - 1 / 2 : ℂ) ^ 2 * I * π * t + (2 * n - 1) * I * π * (v + 1) =
      ((n - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v) + (2 * n - 1) * I * π by ring,
      exp_add, exp_odd_mul_pi_I]
    ring
  simp only [Θ, h, tsum_neg]
  ring

/-- **Page 85, (4)**: `Θ(v + 2|t) = Θ(v|t)`. -/
@[montpellier "62, 85"]
theorem p85_theta_add_two (v t : ℂ) : Θ (v + 2) t = Θ v t := by
  rw [show v + 2 = v + 1 + 1 by ring, p85_theta_add_one, p85_theta_add_one, neg_neg]

/-- **Page 85, (4)**: `Θ(v + t|t) = Θ(v|t) e^{−2iπv − iπt − iπ}`. -/
@[montpellier "62, 85"]
theorem p85_theta_add_t (v t : ℂ) :
    Θ (v + t) t = Θ v t * exp (-2 * I * π * v - I * π * t - I * π) := by
  have h : ∀ n : ℤ, θterm (v + t) t n =
      exp (-2 * I * π * v - I * π * t - I * π) * θterm v t (n + 1) := by
    intro n
    simp only [θterm]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have e : ((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * (v + t) =
        (-2 * I * π * v - I * π * t - I * π) +
          ((((n + 1 : ℤ) : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * ((n + 1 : ℤ) : ℂ) - 1) * I * π * v) +
          π * I := by
      push_cast; ring
    rw [e, exp_add, exp_add, exp_pi_mul_I]
    ring
  have hs : ∑' n : ℤ, θterm v t (n + 1) = ∑' n : ℤ, θterm v t n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (θterm v t)
  simp only [Θ, h, tsum_mul_left, hs]
  ring

theorem neg_one_zpow_one_sub (n : ℤ) : (-1 : ℂ) ^ (1 - n) = -(-1 : ℂ) ^ n := by
  have h1 : ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [zpow_sub₀ (by norm_num), zpow_one, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]
  ring

/-- **Page 85**: « `Θ(v|t)` est fonction impaire de `v` ». -/
@[montpellier "62, 85"]
theorem p85_theta_odd (v t : ℂ) : Θ (-v) t = -Θ v t := by
  have h : ∀ n : ℤ, θterm (-v) t n = -θterm v t (1 - n) := by
    intro n
    simp only [θterm]
    rw [neg_one_zpow_one_sub]
    push_cast
    rw [show ((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * -v =
      (1 - (n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * (1 - (n : ℂ)) - 1) * I * π * v by ring]
    ring
  have hs : ∑' n : ℤ, θterm v t (1 - n) = ∑' n : ℤ, θterm v t n :=
    (Equiv.subLeft (1 : ℤ)).tsum_eq (θterm v t)
  simp only [Θ, h, tsum_neg, hs]
  ring

/-- **Page 85, (5)**: `Θ(v|t + 4) = −Θ(v|t)`. -/
@[montpellier "62, 85"]
theorem p85_theta_t_add_four (v t : ℂ) : Θ v (t + 4) = -Θ v t := by
  have h : ∀ n : ℤ, θterm v (t + 4) n = -θterm v t n := by
    intro n
    simp only [θterm]
    rw [show ((n : ℂ) - 1 / 2) ^ 2 * I * π * (t + 4) + (2 * n - 1) * I * π * v =
        (((n : ℂ) - 1 / 2) ^ 2 * I * π * t + (2 * n - 1) * I * π * v) +
          (((2 * n ^ 2 - 2 * n : ℤ) : ℂ) * (2 * π * I) + π * I) by push_cast; ring,
      exp_add, exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
    ring
  simp only [Θ, h, tsum_neg]
  ring

/-- **Page 85, (5)**: `Θ(v|t + 8) = Θ(v|t)`. -/
@[montpellier "62, 85"]
theorem p85_theta_t_add_eight (v t : ℂ) : Θ v (t + 8) = Θ v t := by
  rw [show t + 8 = t + 4 + 4 by ring, p85_theta_t_add_four, p85_theta_t_add_four, neg_neg]

theorem Θ_add_int_eq_zero_iff (v t : ℂ) (m : ℤ) : Θ (v + m) t = 0 ↔ Θ v t = 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← ih, show v + ((m + 1 : ℤ) : ℂ) = v + ((m : ℤ) : ℂ) + 1 by push_cast; ring,
      p85_theta_add_one, neg_eq_zero]
  | pred m ih =>
    rw [← ih, show v + ((-(m : ℤ) : ℤ) : ℂ) = v + ((-(m : ℤ) - 1 : ℤ) : ℂ) + 1 by push_cast; ring,
      p85_theta_add_one, neg_eq_zero]

theorem Θ_add_int_mul_eq_zero_iff (v t : ℂ) (m : ℤ) : Θ (v + m * t) t = 0 ↔ Θ v t = 0 := by
  have step : ∀ w, Θ (w + t) t = 0 ↔ Θ w t = 0 := fun w => by
    rw [p85_theta_add_t, mul_eq_zero, or_iff_left (exp_ne_zero _)]
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show v + ((m + 1 : ℤ) : ℂ) * t = v + ((m : ℤ) : ℂ) * t + t by push_cast; ring]
    exact (step _).trans ih
  | pred m ih =>
    have h := step (v + ((-(m : ℤ) - 1 : ℤ) : ℂ) * t)
    rw [show v + ((-(m : ℤ) - 1 : ℤ) : ℂ) * t + t = v + ((-(m : ℤ) : ℤ) : ℂ) * t by
      push_cast; ring] at h
    exact h.symm.trans ih

/-- **Page 85** (« Les zéros de `Θ(v|t)` … ce sont les nombres `v = m₁ + m₂t` »): `Θ` vanishes at
every `m₁ + m₂t` (from `Θ(0|t) = 0` and (4)); that there are no other zeros is
`Folder62Jacobi.p85_theta_eq_zero_iff`. -/
@[montpellier "62, 85"]
theorem p85_theta_zeros (t : ℂ) (m₁ m₂ : ℤ) : Θ (m₁ + m₂ * t) t = 0 := by
  have h0 : Θ 0 t = 0 := by
    have h := p85_theta_odd 0 t
    rw [neg_zero] at h
    exact CharZero.eq_neg_self_iff.1 h
  rw [← zero_add (m₁ : ℂ), Θ_add_int_mul_eq_zero_iff, Θ_add_int_eq_zero_iff]
  exact h0

/-! ### Pages 86–88: `Θ` as a Jacobi theta function, the transformation `t ↦ −1/t` -/

theorem neg_one_zpow_eq_exp (n : ℤ) : (-1 : ℂ) ^ n = exp (π * I * n) := by
  rw [mul_comm, exp_intCast_mul, exp_pi_mul_I]

theorem θterm_eq (v t : ℂ) (n : ℤ) :
    θterm v t n = exp (π * I * t / 4 - π * I * v) *
      jacobiTheta₂_term n (v + 1 / 2 - t / 2) t := by
  rw [θterm, jacobiTheta₂_term, neg_one_zpow_eq_exp, ← exp_add, ← exp_add]
  congr 1
  ring

/-- `Θ(v|t) = i e^{iπt/4 − iπv} θ(v + ½ − t/2 | t)`, with Mathlib's
`jacobiTheta₂ z τ = Σ e^{2πinz + πin²τ}`. -/
theorem Θ_eq_jacobiTheta₂ (v t : ℂ) :
    Θ v t = I * exp (π * I * t / 4 - π * I * v) * jacobiTheta₂ (v + 1 / 2 - t / 2) t := by
  rw [Θ, jacobiTheta₂]
  simp_rw [θterm_eq]
  rw [tsum_mul_left]
  have : -(1 / I) = I := by rw [one_div, inv_I, neg_neg]
  rw [this]
  ring

theorem summable_θterm (v : ℂ) {t : ℂ} (ht : 0 < t.im) : Summable (θterm v t) := by
  rw [show θterm v t = fun n => _ from funext (θterm_eq v t)]
  exact ((summable_jacobiTheta₂_term_iff _ _).2 ht).mul_left _

/-- **Page 86, (6)**: the sine form
`Θ(v|t) = 2 Σ_{n ≥ 1} (−1)^{n−1} e^{(n−½)² iπt} sin (2n − 1)πv` (index shifted to `n ≥ 0`). -/
@[montpellier "62, 86"]
theorem p86_sine_form (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n : ℕ => 2 * ((-1 : ℂ) ^ n * exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * t) *
      sin ((2 * n + 1) * π * v))) (Θ v t) := by
  have hs := (summable_θterm v ht).hasSum
  have hg : HasSum (fun n : ℤ => θterm v t (n + 1)) (∑' n : ℤ, θterm v t n) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 hs
  have hp := (hg.nat_add_neg_add_one).mul_left (-(1 / I))
  rw [← Θ] at hp
  convert hp using 2 with n
  have hI : -(1 / I) = I := by rw [one_div, inv_I, neg_neg]
  have z1 : (-1 : ℂ) ^ ((n : ℤ) + 1) = -(-1 : ℂ) ^ n := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_neg_one]
  have z2 : (-1 : ℂ) ^ (-((n : ℤ) + 1) + 1) = (-1 : ℂ) ^ n := by
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, ← inv_pow, inv_neg,
      inv_one]
  simp only [θterm, z1, z2, hI, sin, Int.cast_add, Int.cast_neg, Int.cast_natCast,
    Int.cast_one]
  rw [show (((n : ℂ) + 1 - 1 / 2) ^ 2 * I * π * t + (2 * ((n : ℂ) + 1) - 1) * I * π * v) =
      ((n : ℂ) + 1 / 2) ^ 2 * I * π * t + (2 * n + 1) * π * v * I by ring,
    show ((-((n : ℂ) + 1) + 1 - 1 / 2) ^ 2 * I * π * t + (2 * (-((n : ℂ) + 1) + 1) - 1) * I * π * v)
      = ((n : ℂ) + 1 / 2) ^ 2 * I * π * t + -((2 * n + 1) * π * v) * I by ring,
    exp_add, exp_add]
  ring_nf

/-- **Page 86, (7)**: `Σ e^{−an² + bn + c} = −e^{c + b/2 − a/4} Θ((b − a − iπ)/2iπ | ia/π)`,
term by term. -/
@[montpellier "62, 86"]
theorem p86_sum (a b c : ℂ) :
    ∑' n : ℤ, exp (-a * n ^ 2 + b * n + c) =
      -exp (c + b / 2 - a / 4) * Θ ((b - a - I * π) / (2 * I * π)) (I * a / π) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hterm : ∀ n : ℤ, θterm ((b - a - I * π) / (2 * I * π)) (I * a / π) n =
      (I * exp (a / 4 - b / 2 - c)) * exp (-a * n ^ 2 + b * n + c) := by
    intro n
    rw [θterm, neg_one_zpow_eq_exp, ← exp_add]
    rw [show I * exp (a / 4 - b / 2 - c) = exp (π * I / 2 + (a / 4 - b / 2 - c)) by
      rw [exp_add, show π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I], ← exp_add]
    congr 1
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [Θ]
  simp_rw [hterm]
  rw [tsum_mul_left, ← mul_assoc, ← mul_assoc]
  have : -exp (c + b / 2 - a / 4) * -(1 / I) * (I * exp (a / 4 - b / 2 - c)) = 1 := by
    rw [show -exp (c + b / 2 - a / 4) * -(1 / I) * (I * exp (a / 4 - b / 2 - c)) =
      exp (c + b / 2 - a / 4) * exp (a / 4 - b / 2 - c) * (I / I) by ring, div_self I_ne_zero,
      ← exp_add]
    simp only [mul_one]
    rw [show c + b / 2 - a / 4 + (a / 4 - b / 2 - c) = 0 by ring, exp_zero]
  rw [this, one_mul]

theorem im_neg_inv_pos {t : ℂ} (ht : 0 < t.im) : 0 < (-1 / t).im := by
  have hn : 0 < normSq t := normSq_pos.2 (fun h => by simp [h] at ht)
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos ht hn

theorem cpow_half_inv {t : ℂ} (ht : 0 < t.im) :
    1 / (-I * t) ^ (1 / 2 : ℂ) = (I / t) ^ (1 / 2 : ℂ) := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have harg : (-I * t).arg ≠ π := by
    rw [Ne, arg_eq_pi_iff]
    intro h
    have : (-I * t).re = t.im := by simp
    linarith [h.1]
  rw [show I / t = (-I * t)⁻¹ by field_simp; exact I_sq, inv_cpow _ _ harg, one_div]

/-- **Page 87, (10)** (boxed): `Θ(v|t) = e^{−iπv²/t} Θ(v/t | −1/t) i √(i/t)`, with the principal
determination of `√(i/t)` (`Re (i/t) > 0`), as the page says; from Mathlib's functional
equation of `θ`. -/
@[montpellier "62, 87"]
theorem p87_transformation (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    Θ v t = exp (-(I * π * v ^ 2 / t)) * Θ (v / t) (-1 / t) * (I * (I / t) ^ (1 / 2 : ℂ)) := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hz : jacobiTheta₂ ((v + 1 / 2 - t / 2) / t) (-1 / t) =
      jacobiTheta₂ (v / t + 1 / 2 - (-1 / t) / 2) (-1 / t) := by
    rw [← jacobiTheta₂_add_left]
    congr 1
    field_simp
    ring
  have he : exp (π * I * t / 4 - π * I * v) * exp (-π * I * (v + 1 / 2 - t / 2) ^ 2 / t) =
      I * (exp (-(I * π * v ^ 2 / t)) * exp (π * I * (-1 / t) / 4 - π * I * (v / t))) := by
    have e : exp (π * I * t / 4 - π * I * v) * exp (-π * I * (v + 1 / 2 - t / 2) ^ 2 / t) =
        exp (π / 2 * I) *
          (exp (-(I * π * v ^ 2 / t)) * exp (π * I * (-1 / t) / 4 - π * I * (v / t))) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    rwa [exp_pi_div_two_mul_I] at e
  rw [Θ_eq_jacobiTheta₂, Θ_eq_jacobiTheta₂, jacobiTheta₂_functional_equation, hz,
    ← cpow_half_inv ht]
  linear_combination (I * (1 / (-I * t) ^ (1 / 2 : ℂ)) *
    jacobiTheta₂ (v / t + 1 / 2 - (-1 / t) / 2) (-1 / t)) * he

theorem differentiableAt_Θ (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    DifferentiableAt ℂ (fun w => Θ w t) v := by
  simp_rw [Θ_eq_jacobiTheta₂]
  have h : DifferentiableAt ℂ (fun w => jacobiTheta₂ (w + 1 / 2 - t / 2) t) v :=
    (differentiableAt_jacobiTheta₂_fst _ ht).comp v (by fun_prop)
  fun_prop

theorem Θ_zero (t : ℂ) : Θ 0 t = 0 := by
  have h := p85_theta_odd 0 t
  rw [neg_zero] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- **Page 87, (11)**: `Θ'_v(0|t) = (i/t) √(i/t) Θ'_v(0 | −1/t)`, by differentiating (10) at
`v = 0`. -/
@[montpellier "62, 87"]
theorem p87_derivative (t : ℂ) (ht : 0 < t.im) :
    deriv (fun v => Θ v t) 0 =
      I / t * (I / t) ^ (1 / 2 : ℂ) * deriv (fun v => Θ v (-1 / t)) 0 := by
  have ht' := im_neg_inv_pos ht
  have hf : (fun v => Θ v t) = fun v => exp (-(I * π * v ^ 2 / t)) * Θ (v / t) (-1 / t) *
      (I * (I / t) ^ (1 / 2 : ℂ)) := funext fun v => p87_transformation v ht
  have d1 : HasDerivAt (fun v => exp (-(I * π * v ^ 2 / t)))
      (exp (-(I * π * 0 ^ 2 / t)) * -(I * π * (2 * 0) / t)) 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (I * π)).div_const t |>.neg |>.cexp
    convert this using 1
    ring
  have d2 : HasDerivAt (fun v => Θ (v / t) (-1 / t))
      (deriv (fun w => Θ w (-1 / t)) (0 / t) * (1 / t)) 0 :=
    (differentiableAt_Θ _ ht').hasDerivAt.comp 0 ((hasDerivAt_id 0).div_const t)
  have d : HasDerivAt (fun v => exp (-(I * π * v ^ 2 / t)) * Θ (v / t) (-1 / t) *
      (I * (I / t) ^ (1 / 2 : ℂ))) ((exp (-(I * π * 0 ^ 2 / t)) * -(I * π * (2 * 0) / t) *
        Θ (0 / t) (-1 / t) + exp (-(I * π * 0 ^ 2 / t)) *
          (deriv (fun w => Θ w (-1 / t)) (0 / t) * (1 / t))) * (I * (I / t) ^ (1 / 2 : ℂ))) 0 :=
    (d1.mul d2).mul_const _
  rw [hf, d.deriv]
  simp only [zero_div, Θ_zero, mul_zero, zero_add, zero_pow two_ne_zero, neg_zero, exp_zero,
    one_mul]
  ring

theorem Θ_half_I_ne_zero : Θ (1 / 2) I ≠ 0 := by
  set a : ℕ → ℝ := fun n => 2 * Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) with ha_def
  have hs := p86_sine_form (1 / 2) (t := I) (by simp)
  have hterm : ∀ n : ℕ, 2 * ((-1 : ℂ) ^ n * exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * I) *
      sin ((2 * n + 1) * π * (1 / 2))) = (a n : ℂ) := by
    intro n
    have hsin : sin ((2 * (n : ℂ) + 1) * π * (1 / 2)) = (-1 : ℂ) ^ n := by
      have hr : Real.sin ((2 * n + 1) * π * (1 / 2)) = (-1 : ℝ) ^ n := by
        rw [show (2 * (n : ℝ) + 1) * π * (1 / 2) = n * π + π / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      have := congrArg (fun x : ℝ => (x : ℂ)) hr
      push_cast at this
      exact this
    have hexp : exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * I) =
        (Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) : ℂ) := by
      rw [ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have hsq : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hsin, hexp, ha_def]
    push_cast
    linear_combination (2 * exp (-(π : ℂ) * ((n : ℂ) + 1 / 2) ^ 2)) * hsq
  simp only [hterm] at hs
  have hsr : Summable a := Complex.summable_ofReal.1 hs.summable
  have heq : Θ (1 / 2) I = ((∑' n, a n : ℝ) : ℂ) :=
    hs.unique (Complex.hasSum_ofReal.2 hsr.hasSum)
  have hpos : 0 < ∑' n, a n :=
    lt_of_lt_of_le (by positivity : 0 < a 0)
      (le_hasSum hsr.hasSum 0 (fun j _ => by positivity))
  rw [heq]
  exact_mod_cast hpos.ne'

/-- **Page 86, (8)**: « `Θ(v|t) = e^{−iπv²/t} Θ(v/t | −1/t) × Θ'_v(0|t)/Θ'_v(0|−1/t)` », with the
sign before the ratio read as a product (it looks like a `+`), fails at `t = i`: the ratio is 1
(or 0), while (10) gives the factor `i`, and `Θ(½|i) ≠ 0`. The page's own (10) and (11) differ
from it by the factor `t`. The name is kept; `p86_eq8_fails` is the same statement. -/
@[montpellier "62, 86"]
theorem p86_eq8_false :
    ¬ ∀ v : ℂ, Θ v I = exp (-(I * π * v ^ 2 / I)) * Θ (v / I) (-1 / I) *
      (deriv (fun w => Θ w I) 0 / deriv (fun w => Θ w (-1 / I)) 0) := by
  intro h
  have hI : (-1 : ℂ) / I = I := by rw [div_I]; ring
  rw [hI] at h
  have h10 : ∀ v : ℂ, Θ v I = exp (-(I * π * v ^ 2 / I)) * Θ (v / I) I * I := by
    intro v
    have := p87_transformation v (t := I) (by simp)
    rw [hI, div_self I_ne_zero, one_cpow, mul_one] at this
    exact this
  apply Θ_half_I_ne_zero
  by_cases hD : deriv (fun w => Θ w I) 0 = 0
  · rw [h, hD, zero_div, mul_zero]
  · simp only [div_self hD, mul_one] at h
    have hX : exp (-(I * π * (1 / 2) ^ 2 / I)) * Θ (1 / 2 / I) I = 0 := by
      have e := (h (1 / 2)).symm.trans (h10 (1 / 2))
      have : exp (-(I * π * (1 / 2) ^ 2 / I)) * Θ (1 / 2 / I) I * (I - 1) = 0 := by
        linear_combination -e
      exact (mul_eq_zero.1 this).resolve_right (by
        intro h0; have := congrArg Complex.re h0; simp at this)
    rw [h, hX]

/-- **Page 86, (8)**, as read (product before the ratio): the formula fails at `t = i`; it lacks
the factor `t` of (10), (11). Same statement as `p86_eq8_false`. -/
@[montpellier "62, 86"]
theorem p86_eq8_fails :
    ¬ ∀ v : ℂ, Θ v I = exp (-(I * π * v ^ 2 / I)) * Θ (v / I) (-1 / I) *
      (deriv (fun w => Θ w I) 0 / deriv (fun w => Θ w (-1 / I)) 0) :=
  p86_eq8_false

/-- **Page 86, (8)**, corrected: with the factor `t`,
`Θ(v|t) = e^{−iπv²/t} Θ(v/t | −1/t) · t Θ'_v(0|t)/Θ'_v(0|−1/t)` (from (10) and (11)). -/
theorem p86_eq8_corrected (v : ℂ) {t : ℂ} (ht : 0 < t.im)
    (hD : deriv (fun w => Θ w (-1 / t)) 0 ≠ 0) :
    Θ v t = exp (-(I * π * v ^ 2 / t)) * Θ (v / t) (-1 / t) *
      (t * deriv (fun w => Θ w t) 0 / deriv (fun w => Θ w (-1 / t)) 0) := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  rw [p87_derivative t ht, p87_transformation v ht]
  congr 1
  rw [eq_div_iff hD]
  field_simp

/-! The heat equation (9) and the derivative series (12), (12 bis), through Mathlib's
`jacobiTheta₂`, whose `τ`-derivative and second `z`-derivative are taken term by term. -/

/-- The `τ`-derivative of Jacobi's `θ`, term by term. -/
noncomputable def jacobiTheta₂τ (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, π * I * n ^ 2 * jacobiTheta₂_term n z τ

/-- The second `z`-derivative of Jacobi's `θ`, term by term. -/
noncomputable def jacobiTheta₂'' (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (2 * π * I * n) ^ 2 * jacobiTheta₂_term n z τ

theorem hasSum_jacobiTheta₂_fderiv_apply (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) :
    HasSum (fun n : ℤ => jacobiTheta₂_term n z τ * (2 * π * I * n * a + π * I * n ^ 2 * b))
      (jacobiTheta₂_fderiv z τ (a, b)) := by
  have h := (hasSum_jacobiTheta₂_term_fderiv z hτ).mapL (ContinuousLinearMap.apply ℂ ℂ (a, b))
  have e : ∀ n : ℤ, (ContinuousLinearMap.apply ℂ ℂ (a, b)) (jacobiTheta₂_term_fderiv n z τ) =
      jacobiTheta₂_term n z τ * (2 * π * I * n * a + π * I * n ^ 2 * b) := by
    intro n
    simp only [ContinuousLinearMap.apply_apply, jacobiTheta₂_term_fderiv, jacobiTheta₂_term,
      smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [e] at h
  exact h

theorem jacobiTheta₂_fderiv_apply (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) :
    jacobiTheta₂_fderiv z τ (a, b) = a * jacobiTheta₂' z τ + b * jacobiTheta₂τ z τ := by
  have h1 := hasSum_jacobiTheta₂'_term z hτ
  have h2 : HasSum (fun n : ℤ => π * I * n ^ 2 * jacobiTheta₂_term n z τ)
      (jacobiTheta₂_fderiv z τ (0, 1)) := by
    convert hasSum_jacobiTheta₂_fderiv_apply z hτ 0 1 using 1
    funext n; ring
  rw [jacobiTheta₂τ, h2.tsum_eq]
  refine (hasSum_jacobiTheta₂_fderiv_apply z hτ a b).unique ?_
  convert (h1.mul_left a).add (h2.mul_left b) using 1
  funext n
  simp only [jacobiTheta₂'_term]
  ring

theorem hasDerivAt_jacobiTheta₂_snd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂ z) (jacobiTheta₂τ z τ) τ := by
  have h := (hasFDerivAt_jacobiTheta₂ z hτ).comp_hasDerivAt τ
    ((hasDerivAt_const τ z).prodMk (hasDerivAt_id τ))
  rw [jacobiTheta₂_fderiv_apply z hτ, zero_mul, zero_add, one_mul] at h
  exact h

theorem hasDerivAt_jacobiTheta₂'_fst (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂' · τ) (jacobiTheta₂'' z τ) z := by
  obtain ⟨T, hT, hτ'⟩ := exists_between hτ
  obtain ⟨S, hz⟩ := exists_gt |z.im|
  have hVo : IsOpen {u : ℂ | |u.im| < S} :=
    (_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hVp : IsPreconnected {u : ℂ | |u.im| < S} := by
    refine Convex.isPreconnected ?_
    have h := (convex_halfSpace_im_gt (-S)).inter (convex_halfSpace_im_lt S)
    convert h using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, abs_lt]
  have hg : ∀ (n : ℤ) (u : ℂ), u ∈ {u : ℂ | |u.im| < S} →
      HasDerivAt (fun u => jacobiTheta₂'_term n u τ)
        ((2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ) u := by
    intro n u _
    have h1 : HasDerivAt (fun u : ℂ => 2 * π * I * n * u + π * I * n ^ 2 * τ)
        (2 * π * I * n) u := by
      have := ((hasDerivAt_id u).const_mul (2 * π * I * (n : ℂ))).add_const
        (π * I * (n : ℂ) ^ 2 * τ)
      simpa only [id, mul_one] using this
    have h2 := h1.cexp.const_mul (2 * π * I * (n : ℂ))
    have e : (fun u => jacobiTheta₂'_term n u τ) =
        fun u => 2 * π * I * n * exp (2 * π * I * n * u + π * I * n ^ 2 * τ) := rfl
    rw [e]
    convert h2 using 1
    rw [jacobiTheta₂_term]
    ring
  have hu : ∀ (n : ℤ) (u : ℂ), u ∈ {u : ℂ | |u.im| < S} →
      ‖(2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ‖ ≤
        (2 * π) ^ 2 * ((|n| ^ 2 : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))) := by
    intro n u hu
    have hn : ‖(2 * π * I * (n : ℂ))‖ = 2 * π * |n| := by
      simp only [norm_mul, Complex.norm_two, norm_I, Complex.norm_of_nonneg Real.pi_pos.le,
        norm_intCast, mul_one, Int.cast_abs]
    rw [norm_mul, norm_pow, hn, mul_pow, mul_assoc]
    gcongr
    exact norm_jacobiTheta₂_term_le hT (le_of_lt hu) hτ'.le n
  have hsum := (summable_pow_mul_jacobiTheta₂_term_bound S hT 2).mul_left ((2 * π) ^ 2)
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℤ) (u : ℂ) => jacobiTheta₂'_term n u τ)
    (g' := fun (n : ℤ) (u : ℂ) => (2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ)
    (u := fun n : ℤ => (2 * π) ^ 2 * ((|n| ^ 2 : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))))
    hsum hVo hVp hg hu hz (hasSum_jacobiTheta₂'_term z hτ).summable hz
  exact key

/-- The heat equation for Jacobi's `θ`: `∂²θ/∂z² = 4πi ∂θ/∂τ`, term by term. -/
theorem jacobiTheta₂''_eq (z τ : ℂ) : jacobiTheta₂'' z τ = 4 * π * I * jacobiTheta₂τ z τ := by
  rw [jacobiTheta₂'', jacobiTheta₂τ, ← tsum_mul_left]
  congr 1
  funext n
  ring

theorem hasDerivAt_Θ_fst (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasDerivAt (fun w => Θ w t) (I * exp (π * I * t / 4 - π * I * v) *
      (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t)) v := by
  have hw : HasDerivAt (fun v : ℂ => v + 1 / 2 - t / 2) 1 v :=
    ((hasDerivAt_id v).add_const (1 / 2 : ℂ)).sub_const (t / 2)
  have hE : HasDerivAt (fun v : ℂ => exp (π * I * t / 4 - π * I * v))
      (exp (π * I * t / 4 - π * I * v) * (-(π * I))) v := by
    have : HasDerivAt (fun v : ℂ => π * I * t / 4 - π * I * v) (-(π * I)) v := by
      convert ((hasDerivAt_id v).const_mul (π * I)).const_sub (π * I * t / 4) using 1 <;>
        first | rfl | ring
    exact this.cexp
  simp_rw [Θ_eq_jacobiTheta₂]
  convert (hE.const_mul I).mul ((hasDerivAt_jacobiTheta₂_fst _ ht).comp v hw)
    using 1 <;> first | rfl | (simp only [Function.comp_def]; ring)

/-- **Page 86, (9)**: `Θ` satisfies the heat equation `∂²Θ/∂v² = 4iπ ∂Θ/∂t` (« vérification
immédiate par la série »). -/
@[montpellier "62, 86"]
theorem p86_heat (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    deriv (fun v => deriv (fun v => Θ v t) v) v = 4 * π * I * deriv (fun t => Θ v t) t := by
  have hw : ∀ v : ℂ, HasDerivAt (fun v : ℂ => v + 1 / 2 - t / 2) 1 v := fun v =>
    ((hasDerivAt_id v).add_const (1 / 2 : ℂ)).sub_const (t / 2)
  have hE : ∀ v : ℂ, HasDerivAt (fun v : ℂ => exp (π * I * t / 4 - π * I * v))
      (exp (π * I * t / 4 - π * I * v) * (-(π * I))) v := fun v => by
    have : HasDerivAt (fun v : ℂ => π * I * t / 4 - π * I * v) (-(π * I)) v := by
      convert ((hasDerivAt_id v).const_mul (π * I)).const_sub (π * I * t / 4) using 1 <;>
        first | rfl | ring
    exact this.cexp
  have hD : deriv (fun v => Θ v t) = fun v => I * exp (π * I * t / 4 - π * I * v) *
      (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t) :=
    funext fun v => (hasDerivAt_Θ_fst v ht).deriv
  have h2 : HasDerivAt (fun v => I * exp (π * I * t / 4 - π * I * v) *
      (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t))
      (I * exp (π * I * t / 4 - π * I * v) * (-(π * I)) *
        (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t) +
        I * exp (π * I * t / 4 - π * I * v) * (-(π * I) * jacobiTheta₂' (v + 1 / 2 - t / 2) t +
          jacobiTheta₂'' (v + 1 / 2 - t / 2) t)) v := by
    convert ((hE v).const_mul I).mul ((((hasDerivAt_jacobiTheta₂_fst _ ht).comp v
      (hw v)).const_mul (-(π * I))).add ((hasDerivAt_jacobiTheta₂'_fst _ ht).comp v (hw v)))
      using 1 <;> first | rfl | (simp only [Function.comp_def, Pi.add_apply]; ring)
  have hcurve : HasDerivAt (fun s : ℂ => (v + 1 / 2 - s / 2, s)) ((-1 / 2 : ℂ), (1 : ℂ)) t := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
    convert ((hasDerivAt_id t).div_const 2).const_sub (v + 1 / 2) using 1 <;>
      first | rfl | ring
  have hEt : HasDerivAt (fun s : ℂ => exp (π * I * s / 4 - π * I * v))
      (exp (π * I * t / 4 - π * I * v) * (π * I / 4)) t := by
    have : HasDerivAt (fun s : ℂ => π * I * s / 4 - π * I * v) (π * I / 4) t := by
      convert (((hasDerivAt_id t).const_mul (π * I)).div_const 4).sub_const (π * I * v)
        using 1 <;> first | rfl | ring
    exact this.cexp
  have h3 : HasDerivAt (fun s => Θ v s) (I * exp (π * I * t / 4 - π * I * v) *
      (π * I / 4 * jacobiTheta₂ (v + 1 / 2 - t / 2) t +
        (-1 / 2 * jacobiTheta₂' (v + 1 / 2 - t / 2) t +
          jacobiTheta₂τ (v + 1 / 2 - t / 2) t))) t := by
    have hF : HasFDerivAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (jacobiTheta₂_fderiv (v + 1 / 2 - t / 2) t) (v + 1 / 2 - t / 2, t) :=
      hasFDerivAt_jacobiTheta₂ (v + 1 / 2 - t / 2) ht
    have hc := HasFDerivAt.comp_hasDerivAt (l := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
      (f := fun s : ℂ => (v + 1 / 2 - s / 2, s)) t hF hcurve
    have := (hEt.const_mul I).mul hc
    rw [jacobiTheta₂_fderiv_apply _ ht] at this
    have e : (fun s => Θ v s) = fun s => I * exp (π * I * s / 4 - π * I * v) *
        ((fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) ∘ fun s => (v + 1 / 2 - s / 2, s)) s :=
      funext fun s => Θ_eq_jacobiTheta₂ v s
    rw [e]
    convert this using 1
    simp only [Function.comp_apply]
    ring
  rw [hD, h2.deriv, h3.deriv, jacobiTheta₂''_eq]
  ring

/-- `Θ'_v(v|t) = −(1/i) Σ (2n − 1)iπ (−1)ⁿ e^{(n − ½)² iπt + (2n − 1) iπv}`, term by term. -/
theorem hasSum_deriv_Θ (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n : ℤ => -(1 / I) * ((2 * n - 1) * I * π * θterm v t n))
      (deriv (fun w => Θ w t) v) := by
  rw [(hasDerivAt_Θ_fst v ht).deriv]
  have h1 := (hasSum_jacobiTheta₂_term (v + 1 / 2 - t / 2) ht).mul_left
    (I * exp (π * I * t / 4 - π * I * v) * (-(π * I)))
  have h2 := (hasSum_jacobiTheta₂'_term (v + 1 / 2 - t / 2) ht).mul_left
    (I * exp (π * I * t / 4 - π * I * v))
  convert h1.add h2 using 1
  · funext n
    rw [θterm_eq, jacobiTheta₂'_term, one_div, inv_I]
    ring
  · ring

/-- **Page 87, (12 bis)**:
`Θ'_v(v|t) = 2π Σ_{n ≥ 1} (−1)^{n−1} (2n − 1) e^{(n−½)² iπt} cos (2n − 1)πv` (index shifted
to `n ≥ 0`; the transcription reads `Θ'_v(0|t)` on the left, with `v` on the right). -/
@[montpellier "62, 87"]
theorem p87_derivative_cos (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n : ℕ => 2 * π * ((-1 : ℂ) ^ n * (2 * n + 1) *
      exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * t) * cos ((2 * n + 1) * π * v)))
      (deriv (fun w => Θ w t) v) := by
  have hg : HasSum (fun n : ℤ => -(1 / I) * ((2 * ((n + 1 : ℤ) : ℂ) - 1) * I * π *
      θterm v t (n + 1))) (deriv (fun w => Θ w t) v) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_deriv_Θ v ht)
  convert hg.nat_add_neg_add_one using 1
  funext n
  have hI : -(1 / I) = I := by rw [one_div, inv_I, neg_neg]
  have z1 : (-1 : ℂ) ^ ((n : ℤ) + 1) = -(-1 : ℂ) ^ n := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_neg_one]
  have z2 : (-1 : ℂ) ^ (-((n : ℤ) + 1) + 1) = (-1 : ℂ) ^ n := by
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, ← inv_pow, inv_neg,
      inv_one]
  simp only [θterm, z1, z2, hI, cos, Int.cast_add, Int.cast_neg, Int.cast_natCast,
    Int.cast_one]
  rw [show (((n : ℂ) + 1 - 1 / 2) ^ 2 * I * π * t + (2 * ((n : ℂ) + 1) - 1) * I * π * v) =
      ((n : ℂ) + 1 / 2) ^ 2 * I * π * t + (2 * n + 1) * π * v * I by ring,
    show ((-((n : ℂ) + 1) + 1 - 1 / 2) ^ 2 * I * π * t + (2 * (-((n : ℂ) + 1) + 1) - 1) * I * π * v)
      = ((n : ℂ) + 1 / 2) ^ 2 * I * π * t + -((2 * n + 1) * π * v) * I by ring,
    exp_add, exp_add]
  linear_combination (π * ((-1 : ℂ) ^ n * (2 * n + 1) * exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * t) *
    (exp ((2 * n + 1) * π * v * I) + exp (-((2 * n + 1) * π * v) * I)))) * I_sq

/-- **Page 87, (12)**: for `Re T > 0`,
`Σ_{n ≥ 1} (−1)^{n−1} (2n − 1) e^{−(n−½)²πT}`
`= T^{−3/2} Σ_{n ≥ 1} (−1)^{n−1} (2n − 1) e^{−(n−½)²π/T}`
(index shifted to `n ≥ 0`, principal determination), from (11) and (12 bis) at `v = 0`. -/
@[montpellier "62, 87"]
theorem p87_series_identity {T : ℂ} (hT : 0 < T.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π * T)) =
      1 / T ^ (3 / 2 : ℂ) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π / T)) := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  have ht : 0 < (I * T).im := by simpa using hT
  have ht' := im_neg_inv_pos ht
  have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hs1 := p87_derivative_cos 0 ht
  have hs2 := p87_derivative_cos 0 ht'
  have e1 : ∀ n : ℕ, exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * (I * T)) =
      exp (-(((n : ℂ) + 1 / 2) ^ 2 * π * T)) := fun n => by
    congr 1; linear_combination (((n : ℂ) + 1 / 2) ^ 2 * π * T) * I_sq
  have e2 : ∀ n : ℕ, exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * (-1 / (I * T))) =
      exp (-(((n : ℂ) + 1 / 2) ^ 2 * π / T)) := fun n => by
    congr 1; field_simp
  simp only [mul_zero, cos_zero, mul_one, e1, e2] at hs1 hs2
  have h := p87_derivative (I * T) ht
  rw [← hs1.tsum_eq, ← hs2.tsum_eq, tsum_mul_left, tsum_mul_left,
    show I / (I * T) = 1 / T by field_simp] at h
  have harg : T.arg ≠ π := fun h => by rw [arg_eq_pi_iff] at h; linarith [h.1]
  have hc : 1 / T ^ (3 / 2 : ℂ) = 1 / T * (1 / T) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ hT0, cpow_one, one_div T,
      inv_cpow _ _ harg, one_div (T * _), mul_inv]
  rw [hc]
  apply mul_left_cancel₀ hπ
  rw [h]
  ring

/-- **Page 88**: « si donc `Re T ≯ 1`, alors on a `Re 1/T > 1` [ou `Re T > 1`] » (« on a »
uncertain, « ou `Re T > 1` » added), to make `|h| ≤ e^{−π}` with `h = e^{−πT}` or `e^{−π/T}`:
the alternative as written fails for complex `T`. For `T = ½ + 10i` (`Re T > 0`), neither
`Re T` nor `Re 1/T` reaches 1, whichever strictness is read. The name is kept;
`p88_reduction_fails` is the same statement. -/
@[montpellier "62, 88"]
theorem p88_reduction_false :
    let T : ℂ := 1 / 2 + 10 * I
    0 < T.re ∧ ¬ 1 ≤ T.re ∧ ¬ 1 ≤ (1 / T).re := by
  intro T
  have hre : T.re = 1 / 2 := by simp [T]
  have hinv : (1 / T).re = 2 / 401 := by
    rw [one_div, inv_re, hre]
    simp only [normSq_apply, T]
    norm_num
  refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, by rw [hinv]; norm_num⟩

/-- **Page 88**: the alternative « `Re T > 1` or `Re 1/T > 1` » as written fails for
`T = ½ + 10i`. Same statement as `p88_reduction_false`. -/
@[montpellier "62, 88"]
theorem p88_reduction_fails :
    let T : ℂ := 1 / 2 + 10 * I
    0 < T.re ∧ ¬ 1 ≤ T.re ∧ ¬ 1 ≤ (1 / T).re :=
  p88_reduction_false

/-- **Page 88**, corrected for real `T > 0`: `T ≥ 1` or `1/T ≥ 1`. -/
theorem p88_reduction_real {T : ℝ} (hT : 0 < T) : 1 ≤ T ∨ 1 ≤ 1 / T := by
  rcases le_total 1 T with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [le_div_iff₀ hT]; linarith)

/-- The page's `Θ₂(v|t) = Σ (−1)ⁿ e^{n² iπt + 2niπv}` (p. 88, (14)). -/
noncomputable def Θ₂ (v t : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * exp (n ^ 2 * I * π * t + 2 * n * I * π * v)

theorem Θ₂_term_eq (v t : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n * exp (n ^ 2 * I * π * t + 2 * n * I * π * v) =
      jacobiTheta₂_term n (v + 1 / 2) t := by
  rw [jacobiTheta₂_term, neg_one_zpow_eq_exp, ← exp_add]
  congr 1
  ring

/-- **Page 88, (14)**, corrected: `Θ₂(v|t) = 1 + 2 Σ_{n ≥ 1} (−1)ⁿ e^{n² iπt} cos 2nπv` (the
factor `(−1)ⁿ` of the exponential form kept; index shifted to `n ≥ 0`). -/
theorem p88_Θ₂_cos (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n : ℕ => 2 * ((-1 : ℂ) ^ (n + 1) * exp (((n : ℂ) + 1) ^ 2 * I * π * t) *
      cos (2 * (n + 1) * π * v))) (Θ₂ v t - 1) := by
  have hs : HasSum (fun n : ℤ => (-1 : ℂ) ^ n * exp (n ^ 2 * I * π * t + 2 * n * I * π * v))
      (Θ₂ v t) := by
    rw [Θ₂]
    refine Summable.hasSum ?_
    simp_rw [Θ₂_term_eq]
    exact (summable_jacobiTheta₂_term_iff _ _).2 ht
  have hp := hs.nat_add_neg
  have h0 : (-1 : ℂ) ^ (0 : ℤ) * exp (((0 : ℤ) : ℂ) ^ 2 * I * π * t + 2 * ((0 : ℤ) : ℂ) * I * π * v)
      = 1 := by simp
  rw [h0] at hp
  have hp' := (hasSum_nat_add_iff' 1).2 hp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero,
    neg_zero, zpow_zero, one_mul, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
    exp_zero] at hp'
  convert hp' using 1
  · funext n
    have z2 : (-1 : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [z2, zpow_natCast, cos]
    push_cast
    rw [show (-((n : ℂ) + 1)) ^ 2 * I * π * t + 2 * -((n : ℂ) + 1) * I * π * v =
        ((n : ℂ) + 1) ^ 2 * I * π * t + -(2 * (n + 1) * π * v * I) by ring,
      show ((n : ℂ) + 1) ^ 2 * I * π * t + 2 * ((n : ℂ) + 1) * I * π * v =
        ((n : ℂ) + 1) ^ 2 * I * π * t + 2 * (n + 1) * π * v * I by ring, exp_add, exp_add]
    ring_nf
  · ring

/-- **Page 88, (14)**: as written, without `(−1)ⁿ`, the cosine form of `Θ₂` is false: at `v = 0`,
`t = i`, `Σ (−1)ⁿ e^{−πn²} < 1 + 2 Σ_{n ≥ 1} e^{−πn²}` (the difference is
`4 Σ_{n odd ≥ 1} e^{−πn²} > 0`). -/
@[montpellier "62, 88"]
theorem p88_Θ₂_page_false :
    Θ₂ 0 I ≠ 1 + 2 * ∑' n : ℕ, exp (((n : ℂ) + 1) ^ 2 * I * π * I) *
      cos (2 * ((n : ℂ) + 1) * π * 0) := by
  intro h
  set a : ℕ → ℝ := fun n => Real.exp (-π * ((n : ℝ) + 1) ^ 2) with ha_def
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have ha : Summable a := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-π)).le
      (Real.exp_lt_one_iff.2 (by linarith))).of_nonneg_of_le (fun n => (Real.exp_pos _).le)
      (fun n => ?_)
    rw [← Real.exp_natCast_mul, ha_def]
    simp only
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hterm : ∀ n : ℕ, exp (((n : ℂ) + 1) ^ 2 * I * π * I) = (a n : ℂ) := by
    intro n
    rw [ha_def, ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hc := p88_Θ₂_cos 0 (show (0 : ℝ) < I.im by simp)
  simp only [mul_zero, cos_zero, mul_one, hterm] at hc h
  rw [← ofReal_tsum] at h
  have hc' : HasSum (fun n : ℕ => 2 * ((-1 : ℂ) ^ (n + 1) * (a n : ℂ))) (2 * ((∑' n, a n : ℝ) : ℂ))
    := by rw [h] at hc; convert hc using 1; ring
  have hb : HasSum (fun n : ℕ => 2 * (a n : ℂ)) (2 * ((∑' n, a n : ℝ) : ℂ)) :=
    (Complex.hasSum_ofReal.2 ha.hasSum).mul_left 2
  have hd := hb.sub hc'
  rw [sub_self] at hd
  set b : ℕ → ℝ := fun n => 2 * a n * (1 - (-1) ^ (n + 1)) with hb_def
  have hbd : HasSum b 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hd using 1
    · funext n
      simp only [hb_def]
      push_cast
      ring
  have hbn : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb_def]
    have : (0 : ℝ) ≤ 1 - (-1) ^ (n + 1) := by
      rcases neg_one_pow_eq_or ℝ (n + 1) with e | e <;> rw [e] <;> norm_num
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) this
  have h0 := congrFun ((hasSum_zero_iff_of_nonneg hbn).1 hbd) 0
  simp only [hb_def, Pi.zero_apply, zero_add, pow_one] at h0
  have : 0 < a 0 := Real.exp_pos _
  linarith

/-! ### Pages 90–92: `g₂`, `g₃` and `J` -/

/-- **Page 90**: if `4z³ − g₂z − g₃ = 4(z − e₁)(z − e₂)(z − e₃)` then `Σ eᵢ = 0`,
`g₂ = −4(e₂e₃ + e₃e₁ + e₁e₂)` and `g₃ = 4e₁e₂e₃`. -/
@[montpellier "62, 90"]
theorem p90_g {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h : ∀ z : ℂ, 4 * z ^ 3 - g₂ * z - g₃ = 4 * (z - e₁) * (z - e₂) * (z - e₃)) :
    e₁ + e₂ + e₃ = 0 ∧ g₂ = -4 * (e₂ * e₃ + e₃ * e₁ + e₁ * e₂) ∧ g₃ = 4 * e₁ * e₂ * e₃ := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have hσ : e₁ + e₂ + e₃ = 0 := by linear_combination (h1 + hm - 2 * h0) / 8
  refine ⟨hσ, ?_, by linear_combination -h0⟩
  linear_combination (hm - h1) / 2

/-- **Page 90**: the page writes `g₂ = 4(e₂e₃ + e₃e₁ + e₁e₂)`, without the sign: for
`e = (1, −1, 0)`, `4z³ − 4z = 4(z − 1)(z + 1)z`, `g₂ = 4`, while `4(e₂e₃ + e₃e₁ + e₁e₂) = −4`. -/
@[montpellier "62, 90"]
theorem p90_page_false :
    (∀ z : ℂ, 4 * z ^ 3 - 4 * z - 0 = 4 * (z - 1) * (z - -1) * (z - 0)) ∧
      (4 : ℂ) ≠ 4 * ((-1) * 0 + 0 * 1 + 1 * (-1)) :=
  ⟨fun z => by ring, by norm_num⟩

/-- The square lattice `ℤ + ℤi`. -/
noncomputable def square : PeriodPair :=
  ⟨1, I, by rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent⟩

theorem mul_I_mem {x : ℂ} (hx : x ∈ square.lattice) : I * x ∈ square.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [square, Int.cast_neg]
  linear_combination (-(n : ℂ)) * I_sq

/-- Multiplication by `i` on the square lattice. -/
noncomputable def eI : square.lattice ≃ square.lattice where
  toFun l := ⟨I * l, mul_I_mem l.property⟩
  invFun l := ⟨I * (I * (I * l)), mul_I_mem (mul_I_mem (mul_I_mem l.property))⟩
  left_inv l := by
    ext; simp only; linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
  right_inv l := by
    ext; simp only; linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq

/-- **Page 92**: for the square lattice (`τ = i`), `G₆ = 0`, so `g₃ = 0`: `J(i) = g₂³/Δ` is 1
(and not 0 as the page says) as soon as `g₂ ≠ 0`, which holds because `Δ ≠ 0`: see
`p92_J_square`, and `p92_J_hexagonal` for `J(½ + i√3/2)`. -/
@[montpellier "62, 92"]
theorem p92_g₃_square : square.g₃ = 0 := by
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  have hG : square.G 6 = 0 := by
    have e : square.G 6 = -square.G 6 := by
      calc square.G 6 = ∑' l : square.lattice, ((eI l : ℂ) ^ 6)⁻¹ := by
            rw [PeriodPair.G]
            exact (eI.tsum_eq (fun l : square.lattice => ((l : ℂ) ^ 6)⁻¹)).symm
        _ = ∑' l : square.lattice, -((l : ℂ) ^ 6)⁻¹ := by
            congr 1
            funext l
            simp only [eI, Equiv.coe_fn_mk, mul_pow, hI6, neg_one_mul, inv_neg]
        _ = -square.G 6 := by rw [tsum_neg, PeriodPair.G]
    exact CharZero.eq_neg_self_iff.1 e
  rw [PeriodPair.g₃, hG, mul_zero]

/-- `ρ = ½ + i√3/2`. -/
noncomputable def ρ : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

theorem ρ_sq : ρ ^ 2 = ρ - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  simp only [ρ]
  push_cast
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq

theorem ρ_im : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]

/-- The hexagonal lattice `ℤ + ℤρ`. -/
noncomputable def hex : PeriodPair :=
  ⟨1, ρ, by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have him : t * (Real.sqrt 3 / 2) = 0 := by
      have := congrArg Complex.im h
      simpa [ρ_im] using this
    have ht : t = 0 := (mul_eq_zero.1 him).resolve_right (by positivity)
    subst ht
    have hre : s = 0 := by simpa using congrArg Complex.re h
    exact ⟨hre, rfl⟩⟩

theorem mul_ρ_mem {x : ℂ} (hx : x ∈ hex.lattice) : ρ * x ∈ hex.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m + n, ?_⟩
  simp only [hex, Int.cast_neg, Int.cast_add]
  linear_combination (-(n : ℂ)) * ρ_sq

theorem one_sub_ρ_mem {x : ℂ} (hx : x ∈ hex.lattice) : (1 - ρ) * x ∈ hex.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨m + n, -m, ?_⟩
  simp only [hex, Int.cast_neg, Int.cast_add]
  linear_combination (n : ℂ) * ρ_sq

/-- Multiplication by `ρ` on the hexagonal lattice. -/
noncomputable def eρ : hex.lattice ≃ hex.lattice where
  toFun l := ⟨ρ * l, mul_ρ_mem l.property⟩
  invFun l := ⟨(1 - ρ) * l, one_sub_ρ_mem l.property⟩
  left_inv l := by ext; simp only; linear_combination (-(l : ℂ)) * ρ_sq
  right_inv l := by ext; simp only; linear_combination (-(l : ℂ)) * ρ_sq

/-- The modular function `J = g₂³/(g₂³ − 27g₃²)` of p. 91. -/
noncomputable def J (L : PeriodPair) : ℂ := L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

/-- `G n` depends only on the lattice. -/
theorem G_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n :=
  (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq (fun l : L'.lattice => ((l : ℂ) ^ n)⁻¹)

theorem lattice_eq_of_unimodular {L L' : PeriodPair} {a b c d : ℤ}
    (h₂ : L'.ω₂ = a * L.ω₂ + b * L.ω₁) (h₁ : L'.ω₁ = c * L.ω₂ + d * L.ω₁)
    (hdet : a * d - b * c = 1) : L'.lattice = L.lattice := by
  have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
    · exact PeriodPair.mem_lattice.2 ⟨d, c, by rw [h₁]; ring⟩
    · exact PeriodPair.mem_lattice.2 ⟨b, a, by rw [h₂]; ring⟩
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
    · refine PeriodPair.mem_lattice.2 ⟨a, -c, ?_⟩
      rw [h₁, h₂]; push_cast; linear_combination L.ω₁ * hdet'
    · refine PeriodPair.mem_lattice.2 ⟨-b, d, ?_⟩
      rw [h₁, h₂]; push_cast; linear_combination L.ω₂ * hdet'

/-- **Page 91** (« `J(τ)` est invariant par le … groupe arithmétique ou modulaire »): the
substitution `τ ↦ (aτ + b)/(cτ + d)`, `ad − bc = 1`, i.e. `ω₂' = aω₂ + bω₁`,
`ω₁' = cω₂ + dω₁`, keeps the lattice, hence `g₂`, `g₃` and `J`. -/
@[montpellier "62, 91"]
theorem p91_modular {L L' : PeriodPair} {a b c d : ℤ}
    (h₂ : L'.ω₂ = a * L.ω₂ + b * L.ω₁) (h₁ : L'.ω₁ = c * L.ω₂ + d * L.ω₁)
    (hdet : a * d - b * c = 1) : L'.g₂ = L.g₂ ∧ L'.g₃ = L.g₃ ∧ J L' = J L := by
  have h := lattice_eq_of_unimodular h₂ h₁ hdet
  simp only [J, PeriodPair.g₂, PeriodPair.g₃, G_eq_of_lattice_eq h, and_self]

/-- Multiplication by `t`, from the lattice of `L` to that of `L' = tL`. -/
noncomputable def scaleEquiv {L L' : PeriodPair} {t : ℂ} (ht : t ≠ 0) (h₁ : L'.ω₁ = t * L.ω₁)
    (h₂ : L'.ω₂ = t * L.ω₂) : L.lattice ≃ L'.lattice where
  toFun l := ⟨t * l, by
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 l.property
    exact PeriodPair.mem_lattice.2 ⟨m, n, by rw [h₁, h₂, ← hmn]; ring⟩⟩
  invFun l := ⟨t⁻¹ * l, by
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 l.property
    exact PeriodPair.mem_lattice.2 ⟨m, n, by rw [← hmn, h₁, h₂]; field_simp⟩⟩
  left_inv l := by ext; simp [ht]
  right_inv l := by ext; simp [ht]

theorem G_scale {L L' : PeriodPair} {t : ℂ} (ht : t ≠ 0) (h₁ : L'.ω₁ = t * L.ω₁)
    (h₂ : L'.ω₂ = t * L.ω₂) (n : ℕ) : L'.G n = (t ^ n)⁻¹ * L.G n := by
  unfold PeriodPair.G
  rw [← (scaleEquiv ht h₁ h₂).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [scaleEquiv, mul_pow, mul_comm]

/-- **Page 91** (« homogènes … homogène de degré zéro, donc une fonction de `τ` »): under
`(ω₁, ω₂) ↦ (tω₁, tω₂)`, `g₂` is multiplied by `t⁻⁴`, `g₃` by `t⁻⁶` (the page's « degré 2 et 3 »
are the indices `k = 2, 3` of the weights `2k`), and `J` does not change. -/
@[montpellier "62, 91"]
theorem p91_homogeneous {L L' : PeriodPair} {t : ℂ} (ht : t ≠ 0) (h₁ : L'.ω₁ = t * L.ω₁)
    (h₂ : L'.ω₂ = t * L.ω₂) :
    L'.g₂ = t⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = t⁻¹ ^ 6 * L.g₃ ∧ J L' = J L := by
  have e2 : L'.g₂ = t⁻¹ ^ 4 * L.g₂ := by
    simp only [PeriodPair.g₂, G_scale ht h₁ h₂, inv_pow]; ring
  have e3 : L'.g₃ = t⁻¹ ^ 6 * L.g₃ := by
    simp only [PeriodPair.g₃, G_scale ht h₁ h₂, inv_pow]; ring
  refine ⟨e2, e3, ?_⟩
  have hu : t⁻¹ ^ 12 ≠ 0 := by positivity
  rw [J, J, e2, e3, show (t⁻¹ ^ 4 * L.g₂) ^ 3 = t⁻¹ ^ 12 * L.g₂ ^ 3 by ring,
    show t⁻¹ ^ 12 * L.g₂ ^ 3 - 27 * (t⁻¹ ^ 6 * L.g₃) ^ 2 =
      t⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring, mul_div_mul_left _ _ hu]

/-- **Page 91**: `J = g₂³/Δ = 1/(1 − 27g₃²/g₂³)` when `g₂ ≠ 0`. -/
@[montpellier "62, 91"]
theorem p91_J_eq (L : PeriodPair) (h : L.g₂ ≠ 0) :
    J L = 1 / (1 - 27 * (L.g₃ ^ 2 / L.g₂ ^ 3)) := by
  have h3 : L.g₂ ^ 3 ≠ 0 := pow_ne_zero 3 h
  rw [J, show 1 - 27 * (L.g₃ ^ 2 / L.g₂ ^ 3) = (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / L.g₂ ^ 3 by
    field_simp, one_div_div]

/-- `G_k` of the lattice `ℤτ + ℤ`, as a function of `τ`. -/
noncomputable def Gτ (k : ℕ) (τ : ℂ) : ℂ := ∑' v : Fin 2 → ℤ, ((v 0 * τ + v 1) ^ k)⁻¹

/-- `G_k` of the lattice spanned by `1`, `τ` is `Gτ k τ`. -/
theorem G_eq_Gτ {L : PeriodPair} {τ : ℂ} (h₁ : L.ω₁ = 1) (h₂ : L.ω₂ = τ) (k : ℕ) :
    L.G k = Gτ k τ := by
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv)
  have he : ∀ v, ((e v : L.lattice) : ℂ) = v 0 * τ + v 1 := by
    intro v
    simp only [e, Equiv.trans_apply, finTwoArrowEquiv_apply, Equiv.prodComm_apply,
      LinearEquiv.coe_toEquiv, latticeEquiv_symm_apply, h₁, h₂, Equiv.toFun_as_coe,
      piFinTwoEquiv_apply, Prod.swap_prod_mk]
    ring
  rw [PeriodPair.G, ← e.tsum_eq, Gτ]
  simp only [he]

open UpperHalfPlane hiding I in
/-- `Gτ k` is holomorphic on the upper half-plane for `k ≥ 3`: it is `ζ(k)` times Mathlib's
Eisenstein series. -/
theorem differentiableOn_Gτ {k : ℕ} (hk : 3 ≤ k) : DifferentiableOn ℂ (Gτ k) {z | 0 < z.im} := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hE := UpperHalfPlane.mdifferentiable_iff.1
    (EisensteinSeries.eisensteinSeriesSIF_mdifferentiable (N := 1) hk' 0)
  refine (hE.const_mul (riemannZeta k)).congr ?_
  intro τ hτ
  have := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk ⟨τ, hτ⟩
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hτ,
    EisensteinSeries.eisensteinSeriesSIF_apply]
  rw [← this, Gτ]
  congr 1 with v
  simp only [EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]

/-- `g₂`, `g₃` and `J` of the lattice spanned by `1`, `τ`, through `Gτ`. -/
theorem g_eq_Gτ {L : PeriodPair} {τ : ℂ} (h₁ : L.ω₁ = 1) (h₂ : L.ω₂ = τ) :
    L.g₂ = 60 * Gτ 4 τ ∧ L.g₃ = 140 * Gτ 6 τ ∧
      J L = (60 * Gτ 4 τ) ^ 3 / ((60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2) := by
  have e₂ : L.g₂ = 60 * Gτ 4 τ := by rw [PeriodPair.g₂, G_eq_Gτ h₁ h₂]
  have e₃ : L.g₃ = 140 * Gτ 6 τ := by rw [PeriodPair.g₃, G_eq_Gτ h₁ h₂]
  exact ⟨e₂, e₃, by rw [J, e₂, e₃]⟩

open UpperHalfPlane hiding I in
/-- **Page 91** (« holomorphe en `τ` »): for `ω₁ = 1`, `ω₂ = τ` (`g_eq_Gτ`), `g₂ = 60G₄(τ)` and
`g₃ = 140G₆(τ)` are holomorphic on the upper half-plane (through Mathlib's Eisenstein series),
and so is `J` wherever `Δ = g₂³ − 27g₃² ≠ 0`; `Δ` never vanishes (`p91_J_holomorphic`). -/
@[montpellier "62, 91"]
theorem p91_holomorphic :
    DifferentiableOn ℂ (fun τ => 60 * Gτ 4 τ) {z | 0 < z.im} ∧
      DifferentiableOn ℂ (fun τ => 140 * Gτ 6 τ) {z | 0 < z.im} ∧
      ∀ τ : ℂ, 0 < τ.im → (60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2 ≠ 0 →
        DifferentiableAt ℂ
          (fun τ => (60 * Gτ 4 τ) ^ 3 / ((60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2)) τ := by
  have h4 := differentiableOn_Gτ (k := 4) (by norm_num)
  have h6 := differentiableOn_Gτ (k := 6) (by norm_num)
  refine ⟨h4.const_mul 60, h6.const_mul 140, fun τ hτ hΔ => ?_⟩
  have d4 := (h4.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).const_mul (60 : ℂ)
  have d6 := (h6.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).const_mul (140 : ℂ)
  exact (d4.pow 3).div ((d4.pow 3).sub ((d6.pow 2).const_mul 27)) hΔ

/-- `Gτ k = 2ζ(k)E_k`, with Mathlib's normalised Eisenstein series `E_k`. -/
theorem Gτ_eq_E {k : ℕ} (hk : 3 ≤ k) (τ : UpperHalfPlane) :
    Gτ k τ = 2 * riemannZeta k * ModularForm.E hk τ := by
  have := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  have hE : ModularForm.E hk τ = 1 / 2 * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [hE, Gτ]
  calc _ = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
        congr 1 with v
        simp only [EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by rw [this]; ring

/-- `ζ(6) = π⁶/945`. -/
theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at this
  rw [this]
  ring

/-- `g₂³ − 27g₃²` for the lattice of `1`, `τ` is `(2π)¹²` times Mathlib's `Δ = η²⁴`. -/
theorem disc_Gτ (τ : UpperHalfPlane) :
    (60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2 = 4096 * π ^ 12 * ModularForm.discriminant τ := by
  rw [Gτ_eq_E (by norm_num), Gτ_eq_E (by norm_num), ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
  have h4 : riemannZeta ((4 : ℕ) : ℂ) = π ^ 4 / 90 := by exact_mod_cast riemannZeta_four
  have h6 : riemannZeta ((6 : ℕ) : ℂ) = π ^ 6 / 945 := by exact_mod_cast riemannZeta_six
  rw [h4, h6]
  ring

/-- `g₂³ − 27g₃² ≠ 0` on the upper half-plane (Mathlib's `discriminant_ne_zero`). -/
theorem disc_Gτ_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    (60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2 ≠ 0 := by
  have := disc_Gτ ⟨τ, hτ⟩
  rw [this]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
    (ModularForm.discriminant_ne_zero _)

/-- The pair `(1, τ)`, for `τ` off the real line. -/
noncomputable def tauPair (τ : ℂ) (hτ : τ.im ≠ 0) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have him : t * τ.im = 0 := by simpa using congrArg Complex.im hst
    obtain rfl := (mul_eq_zero.1 him).resolve_right hτ
    simpa using hst

/-- The first period is nonzero. -/
theorem ω₁_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 L.indep 1 0 (by simp [h])
  norm_num at this

/-- `ω₂/ω₁` is not real. -/
theorem im_div_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  set τ := L.ω₂ / L.ω₁ with hτ
  have hτr : (τ.re : ℂ) = τ := Complex.ext (by simp) (by simp [h])
  have hω : L.ω₂ = (τ.re : ℂ) * L.ω₁ := by
    rw [hτr, hτ, div_mul_cancel₀ _ (ω₁_ne_zero L)]
  have := LinearIndependent.pair_iff.1 L.indep τ.re (-1) (by
    rw [Complex.real_smul, hω]; simp)
  norm_num at this

/-- `g₂³ − 27g₃² ≠ 0` when `Im(ω₂/ω₁) > 0`, by homogeneity from the lattice of `1`, `τ`. -/
theorem disc_ne_zero_of_im_pos (L : PeriodPair) (hτ : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  set τ := L.ω₂ / L.ω₁
  have ht := ω₁_ne_zero L
  have h := p91_homogeneous (L := tauPair τ hτ.ne') (L' := L) ht (by simp [tauPair])
    (by simp [tauPair, τ, mul_div_cancel₀ _ ht])
  obtain ⟨e₂, e₃, -⟩ := g_eq_Gτ (L := tauPair τ hτ.ne') (τ := τ) rfl rfl
  rw [h.1, h.2.1, e₂, e₃]
  have := disc_Gτ_ne_zero hτ
  have hu : L.ω₁⁻¹ ^ 12 ≠ 0 := by positivity
  intro h0
  apply this
  have : L.ω₁⁻¹ ^ 12 * ((60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2) = 0 := by
    rw [← h0]; ring
  exact (mul_eq_zero.1 this).resolve_left hu

/-- The discriminant `g₂³ − 27g₃²` of a lattice never vanishes. -/
theorem disc_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  rcases (im_div_ne_zero L).lt_or_gt with hneg | hpos
  · let L' : PeriodPair := ⟨L.ω₂, L.ω₁, LinearIndependent.pair_symm_iff.1 L.indep⟩
    have hl : L'.lattice = L.lattice := by
      simp only [PeriodPair.lattice, L', Set.pair_comm]
    have hg₂ : L'.g₂ = L.g₂ := by simp only [PeriodPair.g₂, G_eq_of_lattice_eq hl]
    have hg₃ : L'.g₃ = L.g₃ := by simp only [PeriodPair.g₃, G_eq_of_lattice_eq hl]
    rw [← hg₂, ← hg₃]
    refine disc_ne_zero_of_im_pos L' ?_
    have hinv : L'.ω₂ / L'.ω₁ = (L.ω₂ / L.ω₁)⁻¹ := by simp [L']
    rw [hinv, Complex.inv_im, neg_div, neg_pos]
    exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.2 fun h => by simp [h] at hneg)
  · exact disc_ne_zero_of_im_pos L hpos

/-- **Page 91** (« holomorphe en `τ` »): `J(τ) = g₂³/(g₂³ − 27g₃²)` for the lattice of `1`, `τ` is
holomorphic on the whole upper half-plane, since the discriminant never vanishes
(`disc_Gτ_ne_zero`, from Mathlib's `Δ = η²⁴`). -/
@[montpellier "62, 91"]
theorem p91_J_holomorphic :
    DifferentiableOn ℂ
      (fun τ => (60 * Gτ 4 τ) ^ 3 / ((60 * Gτ 4 τ) ^ 3 - 27 * (140 * Gτ 6 τ) ^ 2))
      {z | 0 < z.im} := fun τ hτ =>
  (p91_holomorphic.2.2 τ hτ (disc_Gτ_ne_zero hτ)).differentiableWithinAt


/-- **Page 92**: for the hexagonal lattice (`τ = ½ + i√3/2`), `G₄ = 0`, so `g₂ = 0` and
`J(½ + i√3/2) = 0`, not 1 as the page says: the page pairs `J(i)` with 0 and `g₂ = 0`,
`J(½ + i√3/2)` with 1 and `g₃ = 0`, the other way round. -/
@[montpellier "62, 92"]
theorem p92_J_hexagonal : hex.g₂ = 0 ∧ J hex = 0 ∧ J hex ≠ 1 := by
  have hρ4 : ρ ^ 4 = -ρ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ρ_sq]; linear_combination ρ_sq
  have hρ0 : ρ ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [ρ_im] at this; simp at this
  have hG : hex.G 4 = 0 := by
    have e : hex.G 4 = (ρ - 1) * hex.G 4 := by
      calc hex.G 4 = ∑' l : hex.lattice, ((eρ l : ℂ) ^ 4)⁻¹ := by
            rw [PeriodPair.G]
            exact (eρ.tsum_eq (fun l : hex.lattice => ((l : ℂ) ^ 4)⁻¹)).symm
        _ = ∑' l : hex.lattice, (ρ - 1) * ((l : ℂ) ^ 4)⁻¹ := by
            congr 1
            funext l
            simp only [eρ, Equiv.coe_fn_mk, mul_pow, hρ4, mul_inv, neg_mul, inv_neg]
            have hρi : ρ⁻¹ = 1 - ρ := inv_eq_of_mul_eq_one_right (by linear_combination -ρ_sq)
            rw [hρi]
            ring
        _ = (ρ - 1) * hex.G 4 := by rw [tsum_mul_left, PeriodPair.G]
    have h2 : (2 - ρ) * hex.G 4 = 0 := by linear_combination e
    have hne : 2 - ρ ≠ 0 := by
      intro h; have := congrArg Complex.im h; rw [sub_im, ρ_im] at this; simp at this
    exact (mul_eq_zero.1 h2).resolve_left hne
  have hg : hex.g₂ = 0 := by rw [PeriodPair.g₂, hG, mul_zero]
  refine ⟨hg, ?_, ?_⟩ <;> simp [J, hg]

/-- **Page 92**: for the square lattice (`τ = i`), `g₃ = 0` and `g₂ ≠ 0` (`disc_ne_zero`), so
`J(i) = 1`, not 0 as the page says (the page's « `J(i) = 0` (`g₂ = 0`) »). -/
@[montpellier "62, 92"]
theorem p92_J_square : square.g₂ ≠ 0 ∧ J square = 1 ∧ J square ≠ 0 := by
  have hd := disc_ne_zero square
  rw [p92_g₃_square] at hd
  have hg : square.g₂ ^ 3 ≠ 0 := by simpa using hd
  have hJ : J square = 1 := by
    rw [J, p92_g₃_square]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact div_self hg
  exact ⟨fun h => hg (by rw [h]; ring), hJ, by rw [hJ]; exact one_ne_zero⟩

/-! ### Pages 93–96: Legendre's functions -/

/-- **Page 93**: « `k = 1`: `sn = th`, `cn = 1/ch`, `dn = 1/th` »: with `sn = th`, `dn = 1/th`
breaks `dn² + k² sn² = 1` at every `u ≠ 0`. -/
@[montpellier "62, 93"]
theorem p93_dn_page_false {u : ℝ} (hu : u ≠ 0) :
    (1 / Real.tanh u) ^ 2 + 1 ^ 2 * Real.tanh u ^ 2 ≠ 1 := by
  have hs : Real.tanh u ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (by simpa using hu) (Real.cosh_pos u).ne'
  intro h
  have h' : Real.tanh u ^ 4 - Real.tanh u ^ 2 + 1 = 0 := by
    field_simp at h
    linear_combination h
  nlinarith [sq_nonneg (Real.tanh u ^ 2 - 1 / 2)]

/-- **Page 93**, corrected: `dn = 1/ch` (`dn² = 1 − sn² = cn²` when `k = 1`). -/
theorem p93_dn_corrected (u : ℝ) : (1 / Real.cosh u) ^ 2 + 1 ^ 2 * Real.tanh u ^ 2 = 1 := by
  have hc := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -Real.cosh_sq u

/-- **Page 96**: the addition formulas preserve `sn² + cn² = 1` and `dn² + k²sn² = 1`: with
`cᵢ² = 1 − sᵢ²`, `dᵢ² = 1 − k²sᵢ²`, `D = 1 − k²s₁²s₂²`, the values
`(s₁c₂d₂ + s₂c₁d₁)/D`, `(c₁c₂ − s₁s₂d₁d₂)/D`, `(d₁d₂ − k²s₁s₂c₁c₂)/D` satisfy them. -/
@[montpellier "62, 96"]
theorem p96_addition_consistent {k s₁ s₂ c₁ c₂ d₁ d₂ : ℂ} (h₁ : c₁ ^ 2 = 1 - s₁ ^ 2)
    (h₂ : c₂ ^ 2 = 1 - s₂ ^ 2) (h₃ : d₁ ^ 2 = 1 - k ^ 2 * s₁ ^ 2) (h₄ : d₂ ^ 2 = 1 - k ^ 2 * s₂ ^ 2)
    (hD : 1 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2 ≠ 0) :
    ((s₁ * c₂ * d₂ + s₂ * c₁ * d₁) / (1 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2)) ^ 2 +
        ((c₁ * c₂ - s₁ * s₂ * d₁ * d₂) / (1 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2)) ^ 2 = 1 ∧
      ((d₁ * d₂ - k ^ 2 * s₁ * s₂ * c₁ * c₂) / (1 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2)) ^ 2 +
        k ^ 2 * ((s₁ * c₂ * d₂ + s₂ * c₁ * d₁) / (1 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2)) ^ 2 = 1 := by
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
    linear_combination (c₂ ^ 2 + d₁ ^ 2 * s₂ ^ 2) * h₁ + (d₂ ^ 2 * s₁ ^ 2 - s₁ ^ 2 + 1) * h₂ +
      s₂ ^ 2 * (d₂ ^ 2 * s₁ ^ 2 - s₁ ^ 2 + 1) * h₃ -
      s₁ ^ 2 * (k * s₁ * s₂ - 1) * (k * s₁ * s₂ + 1) * h₄
  · rw [div_pow, div_pow, mul_div_assoc', ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
    linear_combination k ^ 2 * s₂ ^ 2 * (c₂ ^ 2 * k ^ 2 * s₁ ^ 2 + d₁ ^ 2) * h₁ -
      k ^ 2 * s₁ ^ 2 * (-d₂ ^ 2 + k ^ 2 * s₁ ^ 2 * s₂ ^ 2 - k ^ 2 * s₂ ^ 2) * h₂ +
      (d₂ ^ 2 - k ^ 2 * s₁ ^ 2 * s₂ ^ 2 + k ^ 2 * s₂ ^ 2) * h₃ -
      (k * s₁ * s₂ - 1) * (k * s₁ * s₂ + 1) * h₄

end Grothendieck.Folder62Classical
