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
* pp. 61, 74–79: `℘` is even (`p61_even`); `℘'² = 4℘³ − g₂℘ − g₃` with `g₂ = 20c₁`,
  `g₃ = 28c₂`, `c₁ = 3Σ'w⁻⁴`, `c₂ = 5Σ'w⁻⁶` (`p61_differential_equation`).
* p. 80, (7): `c₃ = c₁²/3`, `c₄ = 3c₁c₂/11` from the coefficient equations of `℘'' = 6℘² − g₂/2`
  (`p80_coefficients`).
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
  `p85_theta_t_add_eight`), term by term.
* p. 90: `g₂ = −4(e₂e₃ + e₃e₁ + e₁e₂)`, `g₃ = 4e₁e₂e₃` (`p90_g`); the page's `g₂` without
  the sign is false (`p90_page_false`).
* p. 92: for the hexagonal lattice `G₄ = 0`, so `J(½ + i√3/2) = 0`, not 1 as the page says
  (`p92_J_hexagonal`); for the square lattice `G₆ = 0`, so `g₃ = 0` there (`p92_g₃_square`).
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

open Complex PeriodPair
open scoped Real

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
constant. -/
@[montpellier "62, 60"]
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

/-- **Page 80, (7)**: from `℘ = z⁻² + c₁z² + c₂z⁴ + c₃z⁶ + c₄z⁸ + ⋯` and `℘'' = 6℘² − g₂/2`
(`g₂ = 20c₁`), the coefficients of `z⁴` and `z⁶` give `30c₃ = 6(2c₃ + c₁²)` and
`56c₄ = 6(2c₄ + 2c₁c₂)`, whence `c₃ = c₁²/3` and `c₄ = 3c₁c₂/11`. The algebraic step. -/
@[montpellier "62, 80"]
theorem p80_coefficients {c₁ c₂ c₃ c₄ : ℂ} (h₃ : 30 * c₃ = 6 * (2 * c₃ + c₁ ^ 2))
    (h₄ : 56 * c₄ = 6 * (2 * c₄ + 2 * c₁ * c₂)) : c₃ = c₁ ^ 2 / 3 ∧ c₄ = 3 / 11 * c₁ * c₂ := by
  constructor
  · linear_combination h₃ / 18
  · linear_combination h₄ / 44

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
(and not 0 as the page says) as soon as `g₂ ≠ 0`, which holds because `Δ ≠ 0` (not formalised).
So the half `J(i) = 0` of the page is not refuted in Lean: only `J(½ + i√3/2) = 1` is
(`p92_J_hexagonal`). -/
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
