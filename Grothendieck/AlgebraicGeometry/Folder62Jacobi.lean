/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 62–73 and 80–84: `σᵢ` and Jacobi's functions `sn`, `cn`, `dn`

Mathlib has `℘` but neither `σᵢ` nor `sn`, `cn`, `dn`. From GAP's `ζ` and `σ` (`Folder62Zeta`)
the functions are defined as on the pages, for a lattice `L` with half-periods `ω₁`, `ω₂`,
`ω₃ = −ω₁ − ω₂` (`hω₁`, `hω₂`, `hω₃`; Mathlib's periods are the page's `2ω₁`, `2ω₂`):

* `sigmaAt L w`: `σ_w(u) = σ(u + w)/σ(w) · e^{−ζ(w)u}` (p. 83, (25));
* `sn₁ = σ/σ₁`, `cn₁ = σ₂/σ₁`, `dn₁ = σ₃/σ₁`, `k₁ = −e^{η₁ω₁}/σ²ω₁` (pp. 70–71);
* `sn`, `cn`, `dn`, `k` of pp. 65–69 and 72 are the same functions when `e₂ − e₁ = 1`
  (`IsLegendre`). On these pages `ω₁` is the pole of `sn`, so `ω₁ = iK'`, `ω₂ = K`.

These are quotients of entire functions; at a pole Lean's value is `0`, and the statements say
where they are off the poles.

## Main results

* pp. 62, 80: Legendre's relation (`p62_legendre`).
* pp. 64, 82–84: `℘u − ℘v` through `σ` (`p64_p_sub`); `℘u − eᵢ = (σᵢu/σu)²` (`p83_sigma_i`);
  (23) (`p83_inverse`); the quasi-periods of `σᵢ`, (26) (`p84_sigma_i`).
* pp. 65–66, 72: the equation of `sn`, `sn² = 1/(℘ − e₁)`, `sn z sn(z + ω₁) = 1/k` (`p72_sn`);
  the constant `(℘z − e₁)(℘(z − ω₁) − e₁)` (`p66_identity`).
* p. 67: values at `ω₂`, `ω₃`, choice of the sign of `ω₂` (`p67_values`, `p67_choice`).
* pp. 68–69: `cn²`, `dn²` through `℘` (`p68_cn_dn`), residues and values (`p68_values`), the
  derivatives (`p69_derivatives`).
* p. 70: `sn₁`, its periods, zeros, poles, residues and values (`p70_sn₁`, `p70_table`,
  `p70_zeros_poles`, `p70_values`).
* p. 71: `cn₁`, `dn₁` (`p71_cn₁_dn₁`, `p71_table`, `p71_zeros_poles`, `p71_residues`).
* p. 73: the derivatives of `sn₁`, `cn₁`, `dn₁` (`p73_derivatives`).

As written, the last expressions of the residues on p. 71 fail (`p71_residue_fails`). Two other
lemmas are about readings. `p72_period_fails` refutes `sn(z + 2ω₂) = sn z`, the reading without sign
of a line of p. 72; on the facsimile a short stroke touching the second member may be the sign `−`.
`p68_cn_table_fails` refutes two lines of the period table of `cn` on p. 68 as an earlier
transcription had them; the page has these lines right.

## Further files

That every `k` with `k² ≠ 0, 1` is the `k₁` of some lattice with `e₂ − e₁ = 1` (p. 65, the
existence of `sn` for given `k`) is in `Folder62Inversion`. Formula (1) of p. 65 for the function
`sn` is in `Folder62JacobiFirst`; poles, values through `σ` and period groups are in
`Folder62JacobiComplements`.

## References

* A. Grothendieck, folder 62, pp. 62–73, 80–84; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Jacobi

open Complex PeriodPair Filter Folder62Zeta
open scoped Real Topology

/-! ### Half-periods and the functions `σᵢ` (pages 82–84) -/

section General

variable (L : PeriodPair)

/-- `w` is a half-period: `2w` is a period and `w` is not (the page's `ω₁`, `ω₂`, `ω₃`). -/
structure IsHalf (w : ℂ) : Prop where
  /-- `w` is not a period. -/
  notMem : w ∉ L.lattice
  /-- `2w` is a period. -/
  two_mem : 2 * w ∈ L.lattice

/-- Three half-periods of sum `0`, as the page's `ω₁`, `ω₂`, `ω₃`. -/
structure IsTriple (a b c : ℂ) : Prop where
  /-- `a` is a half-period. -/
  ha : IsHalf L a
  /-- `b` is a half-period. -/
  hb : IsHalf L b
  /-- `c` is a half-period. -/
  hc : IsHalf L c
  /-- `a + b + c = 0`. -/
  sum : a + b + c = 0

/-- The page's `σᵢ`, (25) p. 84: `σᵢ u = (1/σωᵢ) σ(u + ωᵢ) e^{−ηᵢu}`, with `ηᵢ = ζωᵢ`, for the
half-period `w = ωᵢ`. -/
noncomputable def sigmaAt (w z : ℂ) : ℂ :=
  1 / weierstrassSigma L w * weierstrassSigma L (z + w) * exp (-weierstrassZeta L w * z)

/-- `σ/σₐ` for a half-period `a`: with `a = ω₁` this is the page's `sn₁` (p. 70, (2)). It is a
quotient of entire functions; at a zero of `σₐ`, a pole of the quotient, Lean's value is `0`. -/
noncomputable def snAt (a z : ℂ) : ℂ := weierstrassSigma L z / sigmaAt L a z

/-- `σ_b/σₐ` for half-periods `a`, `b`: with `a = ω₁` this is the page's `cn₁` for `b = ω₂` and
`dn₁` for `b = ω₃` (p. 71, (6)). At a zero of `σₐ`, a pole, Lean's value is `0`. -/
noncomputable def cnAt (a b z : ℂ) : ℂ := sigmaAt L b z / sigmaAt L a z

/-- The constant `k₁ = −e^{η₁ω₁}/σ²ω₁` of p. 70, (3), at the half-period `a = ω₁`. -/
noncomputable def kAt (a : ℂ) : ℂ :=
  -exp (weierstrassZeta L a * a) / weierstrassSigma L a ^ 2

variable {L} {a b c w : ℂ}

theorem IsTriple.swap (T : IsTriple L a b c) : IsTriple L a c b :=
  ⟨T.ha, T.hc, T.hb, by linear_combination T.sum⟩

theorem IsTriple.rot (T : IsTriple L a b c) : IsTriple L b c a :=
  ⟨T.hb, T.hc, T.ha, by linear_combination T.sum⟩

theorem IsHalf.neg (h : IsHalf L w) : IsHalf L (-w) :=
  ⟨fun h' => h.notMem (by simpa using neg_mem h'), by simpa using neg_mem h.two_mem⟩

theorem IsHalf.add_self_mem (h : IsHalf L w) : w + w ∈ L.lattice := by
  rw [← two_mul]; exact h.two_mem

theorem IsTriple.add_notMem (T : IsTriple L a b c) : a + b ∉ L.lattice := by
  rw [show a + b = -c by linear_combination T.sum]
  exact T.hc.neg.notMem

theorem IsHalf.sigma_ne_zero (h : IsHalf L w) : weierstrassSigma L w ≠ 0 :=
  weierstrassSigma_ne_zero L h.notMem

theorem IsHalf.quasiPeriod (h : IsHalf L w) :
    quasiPeriod L (2 * w) = 2 * weierstrassZeta L w := by
  have := quasiPeriod_eq_two_mul L h.two_mem (by simpa using h.notMem)
  rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at this

/-- `ηₐ + η_b + η_c = 0` for every triple of half-periods of sum `0`. -/
theorem IsTriple.zeta_sum (T : IsTriple L a b c) :
    weierstrassZeta L a + weierstrassZeta L b + weierstrassZeta L c = 0 := by
  have h := quasiPeriod_add L T.ha.two_mem T.hb.two_mem
  rw [← mul_add, show a + b = -c by linear_combination T.sum, T.hc.neg.quasiPeriod,
    T.ha.quasiPeriod, T.hb.quasiPeriod, weierstrassZeta_neg] at h
  linear_combination -h / 2

/-- `σ(z + 2w) = −e^{2ζ(w)(z + w)} σz` for a half-period `w`. -/
theorem IsHalf.sigma_add (h : IsHalf L w) (z : ℂ) : weierstrassSigma L (z + 2 * w) =
    -exp (2 * weierstrassZeta L w * (z + w)) * weierstrassSigma L z := by
  rw [weierstrassSigma_add L h.two_mem (by simpa using h.notMem), h.quasiPeriod,
    mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]

theorem sigmaAt_eq (w z : ℂ) : sigmaAt L w z =
    weierstrassSigma L (z + w) * exp (-weierstrassZeta L w * z) / weierstrassSigma L w := by
  rw [sigmaAt]; ring

theorem IsHalf.sigmaAt_zero (h : IsHalf L w) : sigmaAt L w 0 = 1 := by
  rw [sigmaAt_eq, zero_add, mul_zero, exp_zero, mul_one, div_self h.sigma_ne_zero]

theorem IsHalf.sigmaAt_eq_zero_iff (h : IsHalf L w) {z : ℂ} :
    sigmaAt L w z = 0 ↔ z + w ∈ L.lattice := by
  rw [sigmaAt_eq, div_eq_zero_iff, mul_eq_zero, weierstrassSigma_eq_zero_iff]
  simp [h.sigma_ne_zero, Complex.exp_ne_zero]

theorem differentiable_sigmaAt (w : ℂ) : Differentiable ℂ (sigmaAt L w) := by
  have := differentiable_weierstrassSigma L
  unfold sigmaAt
  fun_prop

/-- `σᵢ` is even. -/
theorem IsHalf.sigmaAt_neg (h : IsHalf L w) (z : ℂ) : sigmaAt L w (-z) = sigmaAt L w z := by
  have e := h.sigma_add (z - w)
  rw [show z - w + 2 * w = z + w by ring, sub_add_cancel] at e
  rw [sigmaAt_eq, sigmaAt_eq, show -z + w = -(z - w) by ring, weierstrassSigma_neg, e]
  have : exp (2 * weierstrassZeta L w * z) * exp (-weierstrassZeta L w * z) =
      exp (-weierstrassZeta L w * -z) := by rw [← exp_add]; ring_nf
  rw [← this]
  ring

/-- `σ(z + w)` through `σ_w`. -/
theorem IsHalf.sigma_add_self (h : IsHalf L w) (z : ℂ) : weierstrassSigma L (z + w) =
    weierstrassSigma L w * exp (weierstrassZeta L w * z) * sigmaAt L w z := by
  have := h.sigma_ne_zero
  have e : exp (weierstrassZeta L w * z) * exp (-weierstrassZeta L w * z) = 1 := by
    rw [← exp_add]; simp
  rw [sigmaAt_eq, show weierstrassSigma L w * exp (weierstrassZeta L w * z) *
      (weierstrassSigma L (z + w) * exp (-weierstrassZeta L w * z) / weierstrassSigma L w) =
      weierstrassSigma L (z + w) * (exp (weierstrassZeta L w * z) *
        exp (-weierstrassZeta L w * z)) * (weierstrassSigma L w / weierstrassSigma L w) by ring,
    e, div_self this, mul_one, mul_one]

/-- `σ_w(z + w)` through `σ`. -/
theorem IsHalf.sigmaAt_add_self (h : IsHalf L w) (z : ℂ) : sigmaAt L w (z + w) =
    -(exp (weierstrassZeta L w * w) * exp (weierstrassZeta L w * z) * weierstrassSigma L z) /
      weierstrassSigma L w := by
  rw [sigmaAt_eq, show z + w + w = z + 2 * w by ring, h.sigma_add]
  have e : exp (2 * weierstrassZeta L w * (z + w)) * exp (-weierstrassZeta L w * (z + w)) =
      exp (weierstrassZeta L w * w) * exp (weierstrassZeta L w * z) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [← e]
  ring

/-- `σ_b(z + a)` through `σ_c`. -/
theorem IsTriple.sigmaAt_add (T : IsTriple L a b c) (z : ℂ) : sigmaAt L b (z + a) =
    -(weierstrassSigma L c / weierstrassSigma L b * exp (-weierstrassZeta L b * a) *
      exp (weierstrassZeta L a * z) * sigmaAt L c z) := by
  rw [sigmaAt_eq, show z + a + b = -(-z + c) by linear_combination T.sum, weierstrassSigma_neg,
    T.hc.sigma_add_self, T.hc.sigmaAt_neg]
  have e : exp (weierstrassZeta L c * -z) * exp (-weierstrassZeta L b * (z + a)) =
      exp (-weierstrassZeta L b * a) * exp (weierstrassZeta L a * z) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination -z * T.zeta_sum
  linear_combination -(weierstrassSigma L c * sigmaAt L c z / weierstrassSigma L b) * e

/-- (26), p. 84: `σᵢ(z + 2ωᵢ) = −e^{2ηᵢ(z + ωᵢ)} σᵢz`. -/
theorem IsHalf.sigmaAt_add_two (h : IsHalf L w) (z : ℂ) : sigmaAt L w (z + 2 * w) =
    -exp (2 * weierstrassZeta L w * (z + w)) * sigmaAt L w z := by
  rw [show z + 2 * w = z + w + w by ring, h.sigmaAt_add_self, h.sigma_add_self]
  have := h.sigma_ne_zero
  have e : exp (weierstrassZeta L w * w) * exp (weierstrassZeta L w * (z + w)) *
      exp (weierstrassZeta L w * z) = exp (2 * weierstrassZeta L w * (z + w)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [← e]
  field_simp

/-- (26), p. 84: `σᵢ(z + 2ωⱼ) = e^{2ηⱼ(z + ωⱼ)} σᵢz` for `j ≠ i`. -/
theorem IsTriple.sigmaAt_add_two (T : IsTriple L a b c) (z : ℂ) : sigmaAt L b (z + 2 * a) =
    exp (2 * weierstrassZeta L a * (z + a)) * sigmaAt L b z := by
  have key : ∀ z, sigmaAt L b (z + 2 * a) =
      -exp (2 * (weierstrassZeta L a * b - weierstrassZeta L b * a)) *
        (exp (2 * weierstrassZeta L a * (z + a)) * sigmaAt L b z) := by
    intro z
    rw [sigmaAt_eq, sigmaAt_eq, show z + 2 * a + b = z + b + 2 * a by ring, T.ha.sigma_add]
    have e : exp (2 * weierstrassZeta L a * (z + b + a)) *
        exp (-weierstrassZeta L b * (z + 2 * a)) =
        exp (2 * (weierstrassZeta L a * b - weierstrassZeta L b * a)) *
          (exp (2 * weierstrassZeta L a * (z + a)) * exp (-weierstrassZeta L b * z)) := by
      rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
    linear_combination -(weierstrassSigma L (z + b) / weierstrassSigma L b) * e
  have h0 := key (-a)
  have hne : sigmaAt L b a ≠ 0 := fun h => T.add_notMem (T.hb.sigmaAt_eq_zero_iff.1 h)
  rw [show -a + 2 * a = a by ring, neg_add_cancel, mul_zero, exp_zero, one_mul,
    T.hb.sigmaAt_neg] at h0
  have h1 : -exp (2 * (weierstrassZeta L a * b - weierstrassZeta L b * a)) = 1 :=
    mul_right_cancel₀ hne (by rw [one_mul]; exact h0.symm)
  rw [key, h1, one_mul]

/-- **Legendre's relation up to an odd multiple**: `e^{2(ηₐb − η_ba)} = −1`, i.e.
`ηₐb − η_ba ∈ πi/2 + πiℤ`. The page's `ω₂η₁ − ω₁η₂ = πi/2` (p. 62) fixes the integer. -/
theorem IsTriple.exp_legendre (T : IsTriple L a b c) :
    exp (2 * (weierstrassZeta L a * b - weierstrassZeta L b * a)) = -1 := by
  have h := T.sigmaAt_add_two 0
  rw [T.hb.sigmaAt_zero, sigmaAt_eq, show 0 + 2 * a + b = b + 2 * a by ring, T.ha.sigma_add] at h
  have := T.hb.sigma_ne_zero
  have e : exp (2 * weierstrassZeta L a * (b + a)) * exp (-weierstrassZeta L b * (0 + 2 * a)) =
      exp (2 * (weierstrassZeta L a * b - weierstrassZeta L b * a)) *
        exp (2 * weierstrassZeta L a * (0 + a)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have hne := Complex.exp_ne_zero (2 * weierstrassZeta L a * (0 + a))
  rw [div_eq_iff this, mul_one] at h
  apply mul_right_cancel₀ hne
  apply mul_right_cancel₀ this
  linear_combination -h - weierstrassSigma L b * e

/-! ### `℘u − ℘v` through `σ` (pages 64, 82, 83) -/

theorem hasDerivAt_sigma_zero : HasDerivAt (weierstrassSigma L) 1 0 := by
  have h := (hasDerivAt_id (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  have h1 : sigmaProd L 0 = 1 := by
    rw [sigmaProd]
    refine (tprod_congr fun l => ?_).trans tprod_one
    simp only [sigmaFactor]
    split_ifs <;> simp
  refine h.congr_deriv ?_
  simp [h1]

/-- (18): `℘u − ℘v = −σ(u + v)σ(u − v)/(σ²u σ²v)`, for `u`, `v` not periods. -/
theorem weierstrassP_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u - ℘[L] v = -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) /
      (weierstrassSigma L u ^ 2 * weierstrassSigma L v ^ 2) := by
  have hσv := weierstrassSigma_ne_zero L hv
  set g : ℂ → ℂ := fun u => -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) /
      (weierstrassSigma L u ^ 2 * weierstrassSigma L v ^ 2) with hg
  -- `g` is doubly periodic
  have hper : ∀ w, IsHalf L w → ∀ u, g (u + 2 * w) = g u := by
    intro w hw u
    simp only [hg]
    rw [show u + 2 * w + v = u + v + 2 * w by ring, show u + 2 * w - v = u - v + 2 * w by ring,
      hw.sigma_add, hw.sigma_add, hw.sigma_add]
    have e : exp (2 * weierstrassZeta L w * (u + v + w)) *
        exp (2 * weierstrassZeta L w * (u - v + w)) =
        exp (2 * weierstrassZeta L w * (u + w)) ^ 2 := by
      rw [← exp_add, ← exp_natCast_mul]; ring_nf
    rw [show -(-exp (2 * weierstrassZeta L w * (u + v + w)) * weierstrassSigma L (u + v) *
        (-exp (2 * weierstrassZeta L w * (u - v + w)) * weierstrassSigma L (u - v))) =
        exp (2 * weierstrassZeta L w * (u + w)) ^ 2 *
          -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) by rw [← e]; ring,
      show (-exp (2 * weierstrassZeta L w * (u + w)) * weierstrassSigma L u) ^ 2 *
        weierstrassSigma L v ^ 2 = exp (2 * weierstrassZeta L w * (u + w)) ^ 2 *
          (weierstrassSigma L u ^ 2 * weierstrassSigma L v ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.exp_ne_zero _))]
  -- near `0`, `g u = h u / u²` with `h` even and `h 0 = 1`
  set h : ℂ → ℂ := fun u => -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) /
      (sigmaProd L u ^ 2 * weierstrassSigma L v ^ 2) with hh
  have hP0 : sigmaProd L 0 = 1 := by
    have := (hasDerivAt_id (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
    have := this.unique (hasDerivAt_sigma_zero (L := L))
    simpa using this
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), sigmaProd L u ≠ 0 :=
    (differentiable_sigmaProd L).continuous.continuousAt.eventually_ne (by rw [hP0]; simp)
  have hhd : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ h u := by
    filter_upwards [hU] with u hu
    have h1 := differentiable_weierstrassSigma L
    have h2 := differentiable_sigmaProd L
    exact DifferentiableAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hσv))
  have hh0 : h 0 = 1 := by
    simp only [hh, hP0, zero_add, zero_sub, weierstrassSigma_neg]
    field_simp
  have hPeven : ∀ u, sigmaProd L (-u) = sigmaProd L u := by
    intro u
    rcases eq_or_ne u 0 with rfl | h0
    · simp
    · have := weierstrassSigma_neg L u
      change -u * sigmaProd L (-u) = -(u * sigmaProd L u) at this
      exact mul_left_cancel₀ (neg_ne_zero.2 h0) (by linear_combination this)
  have heven : ∀ u, h (-u) = h u := by
    intro u
    simp only [hh, hPeven]
    rw [show -u + v = -(u - v) by ring, show -u - v = -(u + v) by ring, weierstrassSigma_neg,
      weierstrassSigma_neg]
    ring
  have hd0 : deriv h 0 = 0 := by
    have h1 : deriv h 0 = -deriv h 0 := by
      have := deriv_comp_neg h 0
      rw [show (fun x => h (-x)) = h from funext heven, neg_zero] at this
      exact this
    exact CharZero.eq_neg_self_iff.1 h1
  obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.1 hhd
  have hsn : s ∈ 𝓝 (0 : ℂ) := hso.mem_nhds hs0
  have hds : DifferentiableOn ℂ h s := fun x hx => (hs x hx).differentiableWithinAt
  have hk : DifferentiableOn ℂ (dslope h 0) s := (differentiableOn_dslope hsn).2 hds
  have hk2 : DifferentiableOn ℂ (dslope (dslope h 0) 0) s := (differentiableOn_dslope hsn).2 hk
  have hcont : ContinuousAt (dslope (dslope h 0) 0) 0 :=
    (hk2.differentiableAt hsn).continuousAt
  set C := dslope (dslope h 0) 0 0
  have hexp : ∀ᶠ u in 𝓝[≠] (0 : ℂ), g u - 1 / u ^ 2 = dslope (dslope h 0) 0 u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    rw [dslope_of_ne _ hu0, slope_def_field, dslope_same, hd0, dslope_of_ne _ hu0,
      slope_def_field, hh0]
    simp only [hg, hh]
    rw [show weierstrassSigma L u = u * sigmaProd L u from rfl, mul_pow, mul_assoc,
      mul_comm (u ^ 2), ← div_div]
    field_simp
    ring
  have hlim : Tendsto (fun u => (g u - C) - 1 / u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u => dslope (dslope h 0) 0 u - C) (𝓝[≠] 0) (𝓝 (C - C)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).sub_const C
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hexp] with u hu
    rw [← hu]; ring
  have hw₁ : IsHalf L (L.ω₁ / 2) :=
    ⟨L.ω₁_div_two_notMem_lattice, by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice⟩
  have hw₂ : IsHalf L (L.ω₂ / 2) :=
    ⟨L.ω₂_div_two_notMem_lattice, by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice⟩
  have hU := Folder62Classical.p61_unique L (f := fun u => g u - C)
    (fun u => by have := hper _ hw₁ u; rw [mul_div_cancel₀ _ two_ne_zero] at this; simp [this])
    (fun u => by have := hper _ hw₂ u; rw [mul_div_cancel₀ _ two_ne_zero] at this; simp [this])
    (fun z hz => by
      have h1 := differentiable_weierstrassSigma L
      refine DifferentiableAt.sub_const (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_) C
      exact mul_ne_zero (pow_ne_zero 2 (weierstrassSigma_ne_zero L hz)) (pow_ne_zero 2 hσv)) hlim
  have hv0 : g v = 0 := by
    simp only [hg, sub_self, (weierstrassSigma_eq_zero_iff L).2 (zero_mem _), mul_zero, neg_zero,
      zero_div]
  have h1 := hU u hu
  have h2 := hU v hv
  simp only [hv0] at h2
  rw [← h1, ← h2]
  ring

end General

/-! ### `σ/σₐ` and `σ_b/σₐ` for three half-periods of sum zero -/

section Triple

variable {L : PeriodPair} {a b c w : ℂ}

/-- (24), p. 83: `℘u − e_w = (σ_w u/σu)²`. -/
theorem IsHalf.weierstrassP_sub_e (h : IsHalf L w) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘[L] z - ℘[L] w = (sigmaAt L w z / weierstrassSigma L z) ^ 2 := by
  have h1 := weierstrassSigma_ne_zero L hz
  have h2 := h.sigma_ne_zero
  rw [weierstrassP_sub hz h.notMem, div_pow, sq (sigmaAt L w z)]
  nth_rw 2 [← h.sigmaAt_neg]
  rw [sigmaAt_eq, sigmaAt_eq, show -z + w = -(z - w) by ring, weierstrassSigma_neg]
  have e : exp (-weierstrassZeta L w * z) * exp (-weierstrassZeta L w * -z) = 1 := by
    rw [← exp_add]; simp
  rw [show weierstrassSigma L (z + w) * exp (-weierstrassZeta L w * z) / weierstrassSigma L w *
      (-weierstrassSigma L (z - w) * exp (-weierstrassZeta L w * -z) / weierstrassSigma L w) =
      -(weierstrassSigma L (z + w) * weierstrassSigma L (z - w)) *
        (exp (-weierstrassZeta L w * z) * exp (-weierstrassZeta L w * -z)) /
          weierstrassSigma L w ^ 2 by ring, e, mul_one, div_div,
    mul_comm (weierstrassSigma L w ^ 2)]

theorem dense_compl_lattice (L : PeriodPair) : Dense (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.dense_compl ℂ (countable_of_Lindelof_of_discrete (X := L.lattice))

/-- `σₐ² − σ_b² = (e_b − eₐ)σ²`, everywhere. -/
theorem sigmaAt_sq_sub (ha : IsHalf L a) (hb : IsHalf L b) (z : ℂ) :
    sigmaAt L a z ^ 2 - sigmaAt L b z ^ 2 =
      (℘[L] b - ℘[L] a) * weierstrassSigma L z ^ 2 := by
  have h1 := (differentiable_sigmaAt (L := L) a).continuous
  have h2 := (differentiable_sigmaAt (L := L) b).continuous
  have h3 := (differentiable_weierstrassSigma L).continuous
  refine congrFun (Continuous.ext_on (dense_compl_lattice L)
    (f := fun z => sigmaAt L a z ^ 2 - sigmaAt L b z ^ 2)
    (g := fun z => (℘[L] b - ℘[L] a) * weierstrassSigma L z ^ 2)
    (by fun_prop) (by fun_prop) fun z hz => ?_) z
  have hσ := weierstrassSigma_ne_zero L hz
  have e1 := ha.weierstrassP_sub_e hz
  have e2 := hb.weierstrassP_sub_e hz
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hσ)] at e1 e2
  simp only
  linear_combination e2 - e1

/-- **Page 78** (« les `eᵢ` sont distincts »), also p. 90: `eₐ ≠ e_b`. -/
@[montpellier "62, 78", montpellier "62, 90"]
theorem IsTriple.e_ne (T : IsTriple L a b c) : ℘[L] b - ℘[L] a ≠ 0 := by
  intro h
  have := sigmaAt_sq_sub T.ha T.hb a
  rw [h, T.ha.sigmaAt_eq_zero_iff.2 T.ha.add_self_mem] at this
  have h0 : sigmaAt L b a = 0 := by simpa using this
  exact T.add_notMem (T.hb.sigmaAt_eq_zero_iff.1 h0)

/-- **Page 90** (the sum also p. 83): `e₁ + e₂ + e₃ = 0`, `g₂ = −4(e₂e₃ + e₃e₁ + e₁e₂)`,
`g₃ = 4e₁e₂e₃`, for `eᵢ = ℘ωᵢ`. The page has no sign `−` in `g₂` (`Folder62Classical.p90_g`). -/
@[montpellier "62, 90", montpellier "62, 83"]
theorem IsTriple.e_sum (T : IsTriple L a b c) : ℘[L] a + ℘[L] b + ℘[L] c = 0 ∧
    L.g₂ = -4 * (℘[L] a * ℘[L] b + ℘[L] b * ℘[L] c + ℘[L] c * ℘[L] a) ∧
      L.g₃ = 4 * ℘[L] a * ℘[L] b * ℘[L] c := by
  have root : ∀ w, IsHalf L w → 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃ = 0 := by
    intro w h
    have := Folder62Classical.p61_e_root L h.two_mem (by simpa using h.notMem)
    rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at this
  have ra := root a T.ha
  have rb := root b T.hb
  have rc := root c T.hc
  have h1 := T.e_ne
  have h2 := T.swap.e_ne
  have h3 := T.rot.e_ne
  have q1 : L.g₂ = 4 * (℘[L] a ^ 2 + ℘[L] a * ℘[L] b + ℘[L] b ^ 2) :=
    mul_left_cancel₀ h1 (by linear_combination ra - rb)
  have q2 : L.g₂ = 4 * (℘[L] a ^ 2 + ℘[L] a * ℘[L] c + ℘[L] c ^ 2) :=
    mul_left_cancel₀ h2 (by linear_combination ra - rc)
  have hs : ℘[L] a + ℘[L] b + ℘[L] c = 0 := by
    refine (mul_eq_zero.1 (?_ : (℘[L] c - ℘[L] b) * _ = 0)).resolve_left h3
    linear_combination (q1 - q2) / 4
  have hc : ℘[L] c = -℘[L] a - ℘[L] b := by linear_combination hs
  refine ⟨hs, ?_, ?_⟩
  · rw [q1, hc]; ring
  · rw [hc]; linear_combination -ra - ℘[L] a * q1

/-- **Page 90**: `4z³ − g₂z − g₃ = 4(z − e₁)(z − e₂)(z − e₃)`, for every `z`. -/
@[montpellier "62, 90"]
theorem IsTriple.p90_cubic (T : IsTriple L a b c) (z : ℂ) :
    4 * z ^ 3 - L.g₂ * z - L.g₃ = 4 * (z - ℘[L] a) * (z - ℘[L] b) * (z - ℘[L] c) := by
  obtain ⟨h1, h2, h3⟩ := T.e_sum
  rw [h2, h3]
  linear_combination 4 * z ^ 2 * h1

/-- **Page 79**, second boxed formula: `℘'² = 4(℘ − e₁)(℘ − e₂)(℘ − e₃)`, off the periods. Page 90
has the identity between polynomials, `4z³ − g₂z − g₃ = 4(z − e₁)(z − e₂)(z − e₃)`
(`IsTriple.p90_cubic`), of which this is the value at `z = ℘`, by the differential equation. -/
@[montpellier "62, 79", montpellier "62, 90"]
theorem IsTriple.derivWeierstrassP_sq (T : IsTriple L a b c) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * (℘[L] z - ℘[L] a) * (℘[L] z - ℘[L] b) * (℘[L] z - ℘[L] c) := by
  obtain ⟨h1, h2, h3⟩ := T.e_sum
  rw [L.derivWeierstrassP_sq z hz, h2, h3]
  linear_combination 4 * ℘[L] z ^ 2 * h1

/-- (1), p. 70: `sn₁²z = 1/(℘z − e₁)`. -/
theorem IsHalf.snAt_sq (h : IsHalf L a) {z : ℂ} (hz : z ∉ L.lattice) :
    snAt L a z ^ 2 = 1 / (℘[L] z - ℘[L] a) := by
  rw [h.weierstrassP_sub_e hz, snAt, one_div, ← inv_pow, inv_div]

theorem IsTriple.cnAt_sq (T : IsTriple L a b c) {z : ℂ} (hz : z ∉ L.lattice) :
    cnAt L a b z ^ 2 = (℘[L] z - ℘[L] b) / (℘[L] z - ℘[L] a) := by
  have h1 := weierstrassSigma_ne_zero L hz
  rw [T.ha.weierstrassP_sub_e hz, T.hb.weierstrassP_sub_e hz, ← div_pow,
    div_div_div_cancel_right₀ h1, cnAt]

/-- (5), p. 71: `cn₁² = 1 − (e₂ − e₁)sn₁²`, off the poles. -/
theorem cnAt_sq_eq (ha : IsHalf L a) (hb : IsHalf L b) {z : ℂ} (hz : z + a ∉ L.lattice) :
    cnAt L a b z ^ 2 = 1 - (℘[L] b - ℘[L] a) * snAt L a z ^ 2 := by
  have h1 : sigmaAt L a z ≠ 0 := fun h => hz (ha.sigmaAt_eq_zero_iff.1 h)
  have := sigmaAt_sq_sub ha hb z
  rw [cnAt, snAt]
  field_simp
  linear_combination -this

theorem snAt_zero (a : ℂ) : snAt L a 0 = 0 := by
  rw [snAt, (weierstrassSigma_eq_zero_iff L).2 (zero_mem _), zero_div]

theorem cnAt_zero (ha : IsHalf L a) (hb : IsHalf L b) : cnAt L a b 0 = 1 := by
  rw [cnAt, ha.sigmaAt_zero, hb.sigmaAt_zero, div_one]

theorem IsHalf.snAt_neg (h : IsHalf L a) (z : ℂ) : snAt L a (-z) = -snAt L a z := by
  rw [snAt, snAt, h.sigmaAt_neg, weierstrassSigma_neg, neg_div]

theorem cnAt_neg (ha : IsHalf L a) (hb : IsHalf L b) (z : ℂ) :
    cnAt L a b (-z) = cnAt L a b z := by
  rw [cnAt, cnAt, ha.sigmaAt_neg, hb.sigmaAt_neg]

/-! #### Shifts by periods -/

theorem IsHalf.snAt_add_two (h : IsHalf L a) (z : ℂ) : snAt L a (z + 2 * a) = snAt L a z := by
  rw [snAt, snAt, h.sigma_add, h.sigmaAt_add_two,
    mul_div_mul_left _ _ (neg_ne_zero.2 (Complex.exp_ne_zero _))]

theorem IsTriple.snAt_add_two (T : IsTriple L a b c) (z : ℂ) :
    snAt L a (z + 2 * b) = -snAt L a z := by
  have T' : IsTriple L b a c := T.rot.swap
  rw [snAt, snAt, T.hb.sigma_add, T'.sigmaAt_add_two, neg_mul, neg_div,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- `σ_b/σₐ` changes sign under `2a`. -/
theorem IsTriple.cnAt_add_two_left (T : IsTriple L a b c) (z : ℂ) :
    cnAt L a b (z + 2 * a) = -cnAt L a b z := by
  rw [cnAt, cnAt, T.sigmaAt_add_two, T.ha.sigmaAt_add_two, neg_mul, div_neg,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- `σ_b/σₐ` changes sign under `2b`. -/
theorem IsTriple.cnAt_add_two_right (T : IsTriple L a b c) (z : ℂ) :
    cnAt L a b (z + 2 * b) = -cnAt L a b z := by
  have T' : IsTriple L b a c := T.rot.swap
  rw [cnAt, cnAt, T'.sigmaAt_add_two, T.hb.sigmaAt_add_two, neg_mul, neg_div,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- `σ_b/σₐ` has the period `2c`. -/
theorem IsTriple.cnAt_add_two_third (T : IsTriple L a b c) (z : ℂ) :
    cnAt L a b (z + 2 * c) = cnAt L a b z := by
  have T' : IsTriple L c b a := T.rot.rot.swap
  rw [cnAt, cnAt, T.rot.rot.sigmaAt_add_two, T'.sigmaAt_add_two,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-! #### Zeros, poles, differentiability -/

/-- The poles of `σ/σₐ` and `σ_b/σₐ` are the points of `a + L`. -/
theorem IsHalf.sub_mem_iff (h : IsHalf L a) {z : ℂ} :
    z - a ∈ L.lattice ↔ z + a ∈ L.lattice := by
  rw [show z + a = z - a + 2 * a by ring]
  exact ((L.lattice.add_mem_iff_left h.two_mem)).symm

theorem IsHalf.isOpen_domain (_ : IsHalf L a) : IsOpen {z : ℂ | z + a ∉ L.lattice} :=
  (L.isClosed_lattice.preimage (continuous_id.add continuous_const)).isOpen_compl

theorem IsHalf.isPreconnected_domain (_ : IsHalf L a) :
    IsPreconnected {z : ℂ | z + a ∉ L.lattice} := by
  have : {z : ℂ | z + a ∉ L.lattice} = (fun z => z - a) '' (L.lattice : Set ℂ)ᶜ := by
    ext z
    constructor
    · exact fun h => ⟨z + a, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [this]
  exact (isPreconnected_compl_lattice L).image _ (by fun_prop)

theorem IsHalf.zero_mem_domain (h : IsHalf L a) : (0 : ℂ) + a ∉ L.lattice := by
  rw [zero_add]; exact h.notMem

theorem IsHalf.differentiableAt_snAt (h : IsHalf L a) {z : ℂ} (hz : z + a ∉ L.lattice) :
    DifferentiableAt ℂ (snAt L a) z :=
  (differentiable_weierstrassSigma L z).div (differentiable_sigmaAt a z)
    fun h0 => hz (h.sigmaAt_eq_zero_iff.1 h0)

theorem IsHalf.differentiableAt_cnAt (h : IsHalf L a) (b : ℂ) {z : ℂ}
    (hz : z + a ∉ L.lattice) : DifferentiableAt ℂ (cnAt L a b) z :=
  (differentiable_sigmaAt b z).div (differentiable_sigmaAt a z)
    fun h0 => hz (h.sigmaAt_eq_zero_iff.1 h0)

theorem IsHalf.analyticOnNhd_snAt (h : IsHalf L a) :
    AnalyticOnNhd ℂ (snAt L a) {z | z + a ∉ L.lattice} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (h.differentiableAt_snAt hz).differentiableWithinAt) h.isOpen_domain

theorem IsHalf.analyticOnNhd_cnAt (h : IsHalf L a) (b : ℂ) :
    AnalyticOnNhd ℂ (cnAt L a b) {z | z + a ∉ L.lattice} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (h.differentiableAt_cnAt b hz).differentiableWithinAt) h.isOpen_domain

theorem IsHalf.hasDerivAt_snAt_zero (h : IsHalf L a) : HasDerivAt (snAt L a) 1 0 := by
  have h0 : sigmaAt L a 0 ≠ 0 := by rw [h.sigmaAt_zero]; exact one_ne_zero
  refine ((hasDerivAt_sigma_zero (L := L)).div
    (differentiable_sigmaAt a 0).hasDerivAt h0).congr_deriv ?_
  rw [h.sigmaAt_zero, (weierstrassSigma_eq_zero_iff L).2 (zero_mem _)]
  simp

/-! #### Derivatives -/

/-- (9), p. 73, off the periods. -/
theorem IsTriple.deriv_snAt_sq (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice)
    (hz0 : z ∉ L.lattice) : deriv (snAt L a) z ^ 2 = (cnAt L a b z * cnAt L a c z) ^ 2 := by
  have hs : snAt L a z ≠ 0 := div_ne_zero (weierstrassSigma_ne_zero L hz0)
    fun h0 => hz (T.ha.sigmaAt_eq_zero_iff.1 h0)
  have hQ : ℘[L] z - ℘[L] a ≠ 0 := by
    intro h
    have := T.ha.snAt_sq hz0
    rw [h, div_zero] at this
    exact hs (by simpa using this)
  have hd1 := ((T.ha.differentiableAt_snAt hz).hasDerivAt).pow 2
  have hd2 := ((Folder62Classical.hasDerivAt_weierstrassP L hz0).sub_const (℘[L] a)).inv hQ
  have hev : (snAt L a) ^ 2 =ᶠ[𝓝 z] (fun u => ℘[L] u - ℘[L] a)⁻¹ := by
    filter_upwards [(Folder62Classical.isOpen_compl_lattice L).mem_nhds hz0] with u hu
    simp only [Pi.pow_apply, Pi.inv_apply]
    rw [T.ha.snAt_sq hu, one_div]
  have h := hd1.unique (hd2.congr_of_eventuallyEq hev)
  have hP := T.derivWeierstrassP_sq hz0
  have hsq := T.ha.snAt_sq hz0
  have h4 : 4 * snAt L a z ^ 2 * deriv (snAt L a) z ^ 2 =
      ℘'[L] z ^ 2 / (℘[L] z - ℘[L] a) ^ 4 := by
    have := congrArg (· ^ 2) h
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    rw [div_pow, neg_sq, ← pow_mul] at this
    rw [← this]; ring
  rw [mul_pow, T.cnAt_sq hz0, T.swap.cnAt_sq hz0]
  rw [hsq, hP] at h4
  field_simp at h4 ⊢
  linear_combination h4

/-- (8), p. 73: `sn₁' = cn₁dn₁`, off the poles. -/
theorem IsTriple.hasDerivAt_snAt (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    HasDerivAt (snAt L a) (cnAt L a b z * cnAt L a c z) z := by
  have hA := T.ha.analyticOnNhd_snAt.deriv_of_isOpen T.ha.isOpen_domain
  have hB := (T.ha.analyticOnNhd_cnAt b).mul (T.ha.analyticOnNhd_cnAt c)
  have h0 := T.ha.zero_mem_domain
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), deriv (snAt L a) u = (cnAt L a b * cnAt L a c) u := by
    have hc : ContinuousAt (fun u => deriv (snAt L a) u + (cnAt L a b * cnAt L a c) u) 0 :=
      (hA 0 h0).continuousAt.add (hB 0 h0).continuousAt
    have hne := hc.eventually_ne (y := 0) (by
      simp only [Pi.mul_apply]
      rw [T.ha.hasDerivAt_snAt_zero.deriv, cnAt_zero T.ha T.hb, cnAt_zero T.ha T.hc]
      norm_num)
    filter_upwards [nhdsWithin_le_nhds hne, nhdsWithin_le_nhds (T.ha.isOpen_domain.mem_nhds h0),
      nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0), self_mem_nhdsWithin]
      with u hu hua hul hu0
    have := T.deriv_snAt_sq hua fun h => hul ⟨h, hu0⟩
    have hm : (deriv (snAt L a) u - (cnAt L a b * cnAt L a c) u) *
        (deriv (snAt L a) u + (cnAt L a b * cnAt L a c) u) = 0 := by
      simp only [Pi.mul_apply]
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hu)
  have := hA.eqOn_of_preconnected_of_frequently_eq hB T.ha.isPreconnected_domain h0 hev.frequently
  have h1 := (T.ha.differentiableAt_snAt hz).hasDerivAt
  rw [this hz] at h1
  exact h1

/-- (8), p. 73: `cn₁' = −(e₂ − e₁)sn₁dn₁`, off the poles (and `dn₁'` by exchanging `b`, `c`). -/
theorem IsTriple.hasDerivAt_cnAt (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    HasDerivAt (cnAt L a b) (-(℘[L] b - ℘[L] a) * snAt L a z * cnAt L a c z) z := by
  have hA := (T.ha.analyticOnNhd_cnAt b).deriv_of_isOpen T.ha.isOpen_domain
  have hB : AnalyticOnNhd ℂ (fun z => -(℘[L] b - ℘[L] a) * snAt L a z * cnAt L a c z)
      {z | z + a ∉ L.lattice} :=
    (analyticOnNhd_const.mul T.ha.analyticOnNhd_snAt).mul (T.ha.analyticOnNhd_cnAt c)
  have h0 := T.ha.zero_mem_domain
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), deriv (cnAt L a b) u =
      -(℘[L] b - ℘[L] a) * snAt L a u * cnAt L a c u := by
    have hne := (T.ha.analyticOnNhd_cnAt b 0 h0).continuousAt.eventually_ne (y := 0) (by
      rw [cnAt_zero T.ha T.hb]; exact one_ne_zero)
    filter_upwards [hne, T.ha.isOpen_domain.mem_nhds h0] with u hu hua
    have hd1 := ((T.ha.differentiableAt_cnAt b hua).hasDerivAt).pow 2
    have hd2 := (((T.hasDerivAt_snAt hua).pow 2).const_mul (℘[L] b - ℘[L] a)).const_sub 1
    have hev : (cnAt L a b) ^ 2 =ᶠ[𝓝 u]
        fun u => 1 - (℘[L] b - ℘[L] a) * (snAt L a ^ 2) u := by
      filter_upwards [T.ha.isOpen_domain.mem_nhds hua] with v hv
      exact cnAt_sq_eq T.ha T.hb hv
    have h := hd1.unique (hd2.congr_of_eventuallyEq hev)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hu)
    linear_combination h
  have := hA.eqOn_of_preconnected_of_eventuallyEq hB T.ha.isPreconnected_domain h0 hev
  have h1 := (T.ha.differentiableAt_cnAt b hz).hasDerivAt
  rw [this hz] at h1
  exact h1

/-! #### Shifts by half-periods -/

theorem IsHalf.kAt_ne_zero (h : IsHalf L a) : kAt L a ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) (pow_ne_zero 2 h.sigma_ne_zero)

/-- (3), p. 70: `sn₁(z + ω₁) = 1/(k₁ sn₁z)`; with Lean's `x/0 = 0` this holds everywhere. -/
theorem IsHalf.snAt_add_self (h : IsHalf L a) (z : ℂ) :
    snAt L a (z + a) = 1 / (kAt L a * snAt L a z) := by
  have h1 := h.sigma_ne_zero
  have h2 := Complex.exp_ne_zero (weierstrassZeta L a * a)
  have h3 := Complex.exp_ne_zero (weierstrassZeta L a * z)
  rw [snAt, snAt, h.sigma_add_self, h.sigmaAt_add_self, kAt]
  by_cases hs : weierstrassSigma L z = 0
  · simp [hs]
  by_cases ht : sigmaAt L a z = 0
  · simp [ht]
  field_simp

/-- `k₁² = (e₃ − e₁)(e₂ − e₁)`, p. 70, (3). -/
theorem IsTriple.kAt_sq (T : IsTriple L a b c) :
    kAt L a ^ 2 = (℘[L] c - ℘[L] a) * (℘[L] b - ℘[L] a) := by
  have h1 := T.ha.snAt_add_self b
  have h2 := T.ha.snAt_sq T.hb.notMem
  have h3 := T.ha.snAt_sq T.hc.notMem
  have h4 := T.e_ne
  have h5 := T.swap.e_ne
  have h6 := T.ha.kAt_ne_zero
  rw [show b + a = -c by linear_combination T.sum, T.ha.snAt_neg] at h1
  have h7 := congrArg (· ^ 2) h1
  simp only [neg_sq, h3, div_pow, mul_pow, h2, one_pow] at h7
  field_simp at h7
  linear_combination h7

/-- The residue of `σ_b/σₐ` at `a` (`tendsto_cnAt`): `σₐσ_c e^{η_c a}/σ_b`, the values of `σ`
being taken at the half-periods. -/
noncomputable def resAt (L : PeriodPair) (a b c : ℂ) : ℂ :=
  weierstrassSigma L a * weierstrassSigma L c / weierstrassSigma L b *
    exp (weierstrassZeta L c * a)

theorem IsTriple.resAt_ne_zero (T : IsTriple L a b c) : resAt L a b c ≠ 0 :=
  mul_ne_zero (div_ne_zero (mul_ne_zero T.ha.sigma_ne_zero T.hc.sigma_ne_zero)
    T.hb.sigma_ne_zero) (Complex.exp_ne_zero _)

/-- `σ_b/σₐ` shifted by `a`, off the poles. -/
theorem IsTriple.cnAt_add_left (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    cnAt L a b (z + a) = resAt L a b c * (cnAt L a c z / snAt L a z) := by
  have h1 := T.ha.sigma_ne_zero
  have h2 := T.hb.sigma_ne_zero
  have ht : sigmaAt L a z ≠ 0 := fun h => hz (T.ha.sigmaAt_eq_zero_iff.1 h)
  rw [cnAt, cnAt, snAt, T.ha.sigmaAt_add_self, T.sigmaAt_add, resAt]
  have e : exp (-weierstrassZeta L b * a) =
      exp (weierstrassZeta L a * a) * exp (weierstrassZeta L c * a) := by
    rw [← exp_add]; congr 1; linear_combination -a * T.zeta_sum
  rw [e]
  have h4 := Complex.exp_ne_zero (weierstrassZeta L a * a)
  have h3 := Complex.exp_ne_zero (weierstrassZeta L a * z)
  by_cases hs : weierstrassSigma L z = 0
  · simp [hs]
  field_simp

/-- The square of the residue of `cn₁` at `ω₁` is `−1/(e₃ − e₁)`: evaluate at `b`. -/
theorem IsTriple.resAt_sq (T : IsTriple L a b c) :
    resAt L a b c ^ 2 = -1 / (℘[L] c - ℘[L] a) := by
  have h1 := T.cnAt_add_left (z := b) (by rw [add_comm]; exact T.add_notMem)
  rw [show b + a = -c by linear_combination T.sum, cnAt_neg T.ha T.hb] at h1
  have h2 := congrArg (· ^ 2) h1
  simp only [mul_pow, div_pow, T.cnAt_sq T.hc.notMem, T.swap.cnAt_sq T.hb.notMem,
    T.ha.snAt_sq T.hb.notMem] at h2
  have h4 := T.e_ne
  have h5 := T.swap.e_ne
  have h6 : ℘[L] c - ℘[L] b ≠ 0 := T.rot.e_ne
  have h7 : ℘[L] b - ℘[L] c ≠ 0 := T.rot.rot.swap.e_ne
  field_simp at h2 ⊢
  apply mul_left_cancel₀ h7
  linear_combination -h2

/-- Shift of `sn₁` by `ω₂`: `sn₁(z + ω₂) = sn₁ω₂ · cn₁z/dn₁z`, off the poles. -/
theorem IsTriple.snAt_add (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    snAt L a (z + b) = snAt L a b * (cnAt L a b z / cnAt L a c z) := by
  have T' : IsTriple L b a c := T.rot.swap
  have ht : sigmaAt L a z ≠ 0 := fun h => hz (T.ha.sigmaAt_eq_zero_iff.1 h)
  have key : ∀ z, snAt L a (z + b) = weierstrassSigma L b * weierstrassSigma L a /
      (-weierstrassSigma L c * exp (-weierstrassZeta L a * b)) *
        (sigmaAt L b z / sigmaAt L c z) := by
    intro z
    have h3 := Complex.exp_ne_zero (weierstrassZeta L b * z)
    have h4 := T.ha.sigma_ne_zero
    rw [snAt, T.hb.sigma_add_self, T'.sigmaAt_add]
    by_cases hc : sigmaAt L c z = 0
    · simp [hc]
    have h5 := T.hc.sigma_ne_zero
    field_simp
  have h0 := key 0
  rw [T.hb.sigmaAt_zero, T.hc.sigmaAt_zero, div_one, mul_one, zero_add] at h0
  rw [key, ← h0, cnAt, cnAt, div_div_div_cancel_right₀ ht]

/-- Shift of `cn₁` by `ω₂`: `cn₁(z + ω₂) = −(e₂ − e₁)sn₁ω₂ dn₁ω₂ · sn₁z/dn₁z`, off the poles. -/
theorem IsTriple.cnAt_add_right (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    cnAt L a b (z + b) = -(℘[L] b - ℘[L] a) * snAt L a b * cnAt L a c b *
      (snAt L a z / cnAt L a c z) := by
  have T' : IsTriple L b a c := T.rot.swap
  have ht : ∀ {z}, z + a ∉ L.lattice → sigmaAt L a z ≠ 0 :=
    fun hz h => hz (T.ha.sigmaAt_eq_zero_iff.1 h)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, z + a ∉ L.lattice →
      cnAt L a b (z + b) = C * (snAt L a z / cnAt L a c z) := by
    refine ⟨exp (weierstrassZeta L b * b) / weierstrassSigma L b /
      (weierstrassSigma L c / weierstrassSigma L a * exp (-weierstrassZeta L a * b)), ?_⟩
    intro z hz
    have h3 := Complex.exp_ne_zero (weierstrassZeta L b * z)
    have h4 := T.ha.sigma_ne_zero
    rw [cnAt, snAt, cnAt, div_div_div_cancel_right₀ (ht hz), T.hb.sigmaAt_add_self,
      T'.sigmaAt_add]
    by_cases hc : sigmaAt L c z = 0
    · simp [hc]
    have h5 := T.hc.sigma_ne_zero
    have h6 := T.hb.sigma_ne_zero
    field_simp
  -- the constant is the derivative at `0`
  have h0 := T.ha.zero_mem_domain
  have hb : b + a ∉ L.lattice := by rw [add_comm]; exact T.add_notMem
  have hd1 : HasDerivAt (fun z => cnAt L a b (z + b)) _ 0 :=
    HasDerivAt.comp_add_const 0 b (by rw [zero_add]; exact T.hasDerivAt_cnAt hb)
  have hd2 := (((T.hasDerivAt_snAt h0).div (T.swap.hasDerivAt_cnAt h0)
    (by rw [cnAt_zero T.ha T.hc]; exact one_ne_zero)).const_mul C)
  have := hd1.unique (hd2.congr_of_eventuallyEq (by
    filter_upwards [T.ha.isOpen_domain.mem_nhds h0] with u hu using hC u hu))
  rw [cnAt_zero T.ha T.hc, cnAt_zero T.ha T.hb, snAt_zero] at this
  rw [hC z hz, this]
  ring

/-- Shift of `dn₁` by `ω₂`: `dn₁(z + ω₂) = dn₁ω₂/dn₁z`, off the poles. -/
theorem IsTriple.cnAt_add_third (T : IsTriple L a b c) {z : ℂ} (hz : z + a ∉ L.lattice) :
    cnAt L a c (z + b) = cnAt L a c b / cnAt L a c z := by
  have T' : IsTriple L b a c := T.rot.swap
  have ht : sigmaAt L a z ≠ 0 := fun h => hz (T.ha.sigmaAt_eq_zero_iff.1 h)
  have key : ∀ z, cnAt L a c (z + b) = (weierstrassSigma L a / weierstrassSigma L c) ^ 2 *
      exp (-weierstrassZeta L c * b) / exp (-weierstrassZeta L a * b) *
        (sigmaAt L a z / sigmaAt L c z) := by
    intro z
    have h3 := Complex.exp_ne_zero (weierstrassZeta L b * z)
    have h4 := T.ha.sigma_ne_zero
    have h5 := T.hc.sigma_ne_zero
    rw [cnAt, T'.sigmaAt_add, T.rot.sigmaAt_add]
    by_cases hc : sigmaAt L c z = 0
    · simp [hc]
    field_simp
  have h0 := key 0
  rw [T.ha.sigmaAt_zero, T.hc.sigmaAt_zero, div_one, mul_one, zero_add] at h0
  rw [key, ← h0, div_eq_mul_inv (cnAt L a c b), cnAt, cnAt, inv_div]

/-! #### Residues, and the choice of `i` -/

theorem tendsto_sub_mul {f g : ℂ → ℂ} {p r : ℂ} (hf : ∀ᶠ u in 𝓝[≠] (0 : ℂ), f (u + p) = g u)
    (hg : Tendsto (fun u => u * g u) (𝓝[≠] 0) (𝓝 r)) :
    Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 r) := by
  have hm : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun z : ℂ => z - p) p := by fun_prop
      have h := this.tendsto
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
  refine (hg.comp hm).congr' ?_
  filter_upwards [hm.eventually hf] with z hz
  rw [sub_add_cancel] at hz
  simp [hz]

theorem IsHalf.tendsto_div_snAt (h : IsHalf L a) :
    Tendsto (fun u => u / snAt L a u) (𝓝[≠] 0) (𝓝 1) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt_snAt_zero
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun u => ?_
  rw [slope_def_field, snAt_zero, sub_zero, sub_zero, inv_div]

/-- The pole of `sn₁` at `ω₁` is simple, of residue `1/k₁`. -/
theorem IsHalf.tendsto_snAt (h : IsHalf L a) :
    Tendsto (fun z => (z - a) * snAt L a z) (𝓝[≠] a) (𝓝 (1 / kAt L a)) := by
  refine tendsto_sub_mul (.of_forall h.snAt_add_self) ?_
  have := h.tendsto_div_snAt.const_mul (1 / kAt L a)
  rw [mul_one] at this
  refine this.congr fun u => ?_
  rw [one_div, one_div, mul_inv]
  ring

/-- The pole of `σ_b/σₐ` at `a` is simple, of residue `resAt L a b c`. -/
theorem IsTriple.tendsto_cnAt (T : IsTriple L a b c) :
    Tendsto (fun z => (z - a) * cnAt L a b z) (𝓝[≠] a) (𝓝 (resAt L a b c)) := by
  have h0 := T.ha.zero_mem_domain
  refine tendsto_sub_mul (g := fun u => resAt L a b c * (cnAt L a c u / snAt L a u)) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (T.ha.isOpen_domain.mem_nhds h0)] with u hu
      using T.cnAt_add_left hu
  · have hc : Tendsto (cnAt L a c) (𝓝[≠] 0) (𝓝 1) := by
      have := (T.ha.analyticOnNhd_cnAt c 0 h0).continuousAt.tendsto
      rw [cnAt_zero T.ha T.hc] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (T.ha.tendsto_div_snAt.mul hc).const_mul (resAt L a b c)
    rw [mul_one, mul_one] at this
    refine this.congr fun u => ?_
    ring

theorem IsTriple.snAt_eq (T : IsTriple L a b c) : snAt L a b =
    -(weierstrassSigma L a * weierstrassSigma L b * exp (weierstrassZeta L a * b)) /
      weierstrassSigma L c := by
  have e : exp (-weierstrassZeta L a * b) * exp (weierstrassZeta L a * b) = 1 := by
    rw [← exp_add]; simp
  have h1 := Complex.exp_ne_zero (-weierstrassZeta L a * b)
  have h2 := T.hc.sigma_ne_zero
  have h3 := T.ha.sigma_ne_zero
  rw [snAt, sigmaAt_eq, show b + a = -c by linear_combination T.sum, weierstrassSigma_neg,
    div_eq_div_iff (div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) h1) h3) h2]
  rw [show -(weierstrassSigma L a * weierstrassSigma L b * exp (weierstrassZeta L a * b)) *
      (-weierstrassSigma L c * exp (-weierstrassZeta L a * b) / weierstrassSigma L a) =
      weierstrassSigma L b * weierstrassSigma L c * (exp (-weierstrassZeta L a * b) *
        exp (weierstrassZeta L a * b)) * (weierstrassSigma L a / weierstrassSigma L a) by ring,
    e, div_self h3]
  ring

variable (L a b c) in
/-- The square root of `−1` in the residues of `cn₁`, `dn₁` at `ω₁`: `k₁ sn₁ω₂ · Res cn₁`. It is
`i` when `(ω₁, ω₂)` is direct (`epsAt_eq_I`) and `−i` otherwise. -/
noncomputable def epsAt : ℂ := kAt L a * snAt L a b * resAt L a b c

theorem IsTriple.snAt_ne_zero (T : IsTriple L a b c) : snAt L a b ≠ 0 := by
  rw [T.snAt_eq]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero T.ha.sigma_ne_zero
    T.hb.sigma_ne_zero) (Complex.exp_ne_zero _))) T.hc.sigma_ne_zero

/-- `ε = e^{ηₐb − η_ba}`. -/
theorem IsTriple.epsAt_eq (T : IsTriple L a b c) :
    epsAt L a b c = exp (weierstrassZeta L a * b - weierstrassZeta L b * a) := by
  have h1 := T.ha.sigma_ne_zero
  have h2 := T.hb.sigma_ne_zero
  have h3 := T.hc.sigma_ne_zero
  have e : exp (weierstrassZeta L a * b - weierstrassZeta L b * a) =
      exp (weierstrassZeta L a * a) * exp (weierstrassZeta L a * b) *
        exp (weierstrassZeta L c * a) := by
    rw [← exp_add, ← exp_add]; congr 1; linear_combination -a * T.zeta_sum
  rw [epsAt, T.snAt_eq, kAt, resAt, e]
  field_simp

theorem IsTriple.epsAt_sq (T : IsTriple L a b c) : epsAt L a b c ^ 2 = -1 := by
  rw [T.epsAt_eq, ← exp_natCast_mul, ← T.exp_legendre]
  norm_num

/-- Exchanging `b` and `c` (that is `cn₁` and `dn₁`) changes the sign of `ε`. -/
theorem IsTriple.epsAt_swap (T : IsTriple L a b c) : epsAt L a c b = -epsAt L a b c := by
  have h : exp (weierstrassZeta L a * c - weierstrassZeta L c * a) *
      exp (weierstrassZeta L a * b - weierstrassZeta L b * a) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    linear_combination weierstrassZeta L a * T.sum - a * T.zeta_sum
  have hs := T.epsAt_sq
  rw [← T.epsAt_eq, ← T.swap.epsAt_eq] at h
  linear_combination epsAt L a c b * hs - epsAt L a b c * h

theorem IsTriple.resAt_eq (T : IsTriple L a b c) :
    resAt L a b c = epsAt L a b c / (kAt L a * snAt L a b) := by
  rw [epsAt, mul_div_cancel_left₀ _ (mul_ne_zero T.ha.kAt_ne_zero T.snAt_ne_zero)]

theorem antiperiodic_int {f : ℂ → ℂ} {p : ℂ} (h : ∀ z, f (z + p) = -f z) (n : ℤ) (z : ℂ) :
    f (z + n * p) = (-1) ^ n * f z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + ((n + 1 : ℤ) : ℂ) * p = z + ((n : ℤ) : ℂ) * p + p by push_cast; ring, h, ih,
      zpow_add_one₀ (by norm_num)]
    ring
  | pred n ih =>
    have := h (z + ((-n - 1 : ℤ) : ℂ) * p)
    rw [show z + ((-n - 1 : ℤ) : ℂ) * p + p = z + ((-n : ℤ) : ℂ) * p by push_cast; ring, ih] at this
    rw [zpow_sub_one₀ (by norm_num)]
    linear_combination this

/-- `sn₁(z + 2mω₁ + 2nω₂) = (−1)ⁿ sn₁z`. -/
theorem IsTriple.snAt_add_period (T : IsTriple L a b c) (m n : ℤ) (z : ℂ) :
    snAt L a (z + (2 * m * a + 2 * n * b)) = (-1) ^ n * snAt L a z := by
  have hp : Function.Periodic (snAt L a) (2 * a) := T.ha.snAt_add_two
  rw [show z + (2 * m * a + 2 * n * b) = z + m * (2 * a) + n * (2 * b) by ring,
    antiperiodic_int T.snAt_add_two, hp.int_mul m z]

/-- `cn₁(z + 2mω₁ + 2nω₂) = (−1)^{m + n} cn₁z`. -/
theorem IsTriple.cnAt_add_period (T : IsTriple L a b c) (m n : ℤ) (z : ℂ) :
    cnAt L a b (z + (2 * m * a + 2 * n * b)) = (-1) ^ (m + n) * cnAt L a b z := by
  rw [show z + (2 * m * a + 2 * n * b) = z + m * (2 * a) + n * (2 * b) by ring,
    antiperiodic_int T.cnAt_add_two_right, antiperiodic_int T.cnAt_add_two_left,
    zpow_add₀ (by norm_num)]
  ring

end Triple

/-! ### Legendre's relation (pages 62 and 80) -/

section Legendre

/-- One side of the parallelogram. `X`, `Y` are the coordinates in the basis `p`, `q`; `ℓ` is an
even primitive of `ζ − 1/z = E` on `|X|, |Y| < 1`; `ζ(z + p) = ζz + η`. Then, with
`A = (p + q)/2` and `B = (q − p)/2`, `ℓ(A) − ℓ(B) + log(A/(−B)) = ηq/2`: the integral of `ζ`
along the side is followed by a continuous logarithm. -/
theorem legendre_side {p q η : ℂ} {X Y : ℂ →L[ℝ] ℝ} (hXp : X p = 1) (hXq : X q = 0)
    (hYp : Y p = 0) (hYq : Y q = 1) {ℓ E : ℂ → ℂ}
    (hℓ : ∀ z, |X z| < 1 → |Y z| < 1 → HasDerivAt ℓ (E z) z) (heven : ∀ z, |X z| < 1 →
      |Y z| < 1 → ℓ (-z) = ℓ z)
    (hE : ∀ z, X z ∈ Set.Ioo (-1) 0 → |Y z| < 1 →
      E (z + p) + 1 / (z + p) = E z + 1 / z + η) :
    ℓ ((p + q) / 2) - ℓ ((q - p) / 2) + log ((p + q) / 2 / -((q - p) / 2)) = η * q / 2 := by
  have half : ∀ (F : ℂ →L[ℝ] ℝ) (z : ℂ), F (z / 2) = F z / 2 := by
    intro F z
    rw [show z / 2 = (1 / 2 : ℝ) • z by rw [Complex.real_smul]; push_cast; ring, map_smul,
      smul_eq_mul]
    ring
  set V : Set ℂ := {z | X z ∈ Set.Ioo (-1) 0 ∧ |Y z| < 1} with hV
  have hVo : IsOpen V := ((isOpen_Ioo).preimage X.continuous).inter
    (isOpen_lt (continuous_abs.comp Y.continuous) continuous_const)
  have hVc : Convex ℝ V := by
    have h1 : Convex ℝ (X ⁻¹' Set.Ioo (-1) 0) := (convex_Ioo _ _).is_linear_preimage X.isLinear
    have h2 : Convex ℝ (Y ⁻¹' Set.Ioo (-1) 1) := (convex_Ioo _ _).is_linear_preimage Y.isLinear
    convert h1.inter h2 using 1
    ext z
    simp [hV, abs_lt]
  set F : ℂ → ℂ := fun z => ℓ (z + p) - ℓ z + log ((z + p) / -z) - η * z with hF
  have hd : ∀ z ∈ V, HasDerivAt F 0 z := by
    rintro z ⟨hx, hy⟩
    have hx' : X (z + p) = X z + 1 := by rw [map_add, hXp]
    have hy' : Y (z + p) = Y z := by rw [map_add, hYp, add_zero]
    have hz0 : z ≠ 0 := by rintro rfl; simp at hx
    have hzp : z + p ≠ 0 := by
      intro h; rw [h, map_zero] at hx'; linarith [hx.1]
    have h1 := (hℓ (z + p) (by rw [hx', abs_lt]; constructor <;> linarith [hx.1, hx.2])
      (by rwa [hy'])).comp_add_const z p
    have h2 := hℓ z (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hy
    have hs : (z + p) / -z ∈ slitPlane := by
      rw [mem_slitPlane_iff_not_le_zero]
      intro hle
      obtain ⟨h3, h4⟩ := Complex.le_def.1 hle
      have h5 : ((((z + p) / -z).re : ℝ) : ℂ) = (z + p) / -z :=
        Complex.ext (by simp) (by simpa using h4.symm)
      have h6 : z + p = (-((z + p) / -z).re : ℝ) • z := by
        rw [Complex.real_smul, ofReal_neg, h5]
        field_simp
      have h7 := congrArg X h6
      rw [map_smul, smul_eq_mul, hx'] at h7
      have h8 : ((z + p) / -z).re ≤ 0 := by simpa using h3
      nlinarith [hx.1, hx.2]
    have h3 := (((hasDerivAt_id z).add_const p).div (hasDerivAt_id z).neg
      (neg_ne_zero.2 hz0)).clog hs
    have h4 := ((h1.sub h2).add h3).sub ((hasDerivAt_id z).const_mul η)
    refine h4.congr_deriv ?_
    have h5 := hE z hx hy
    have h6 : (z + p) / -z ≠ 0 := div_ne_zero hzp (neg_ne_zero.2 hz0)
    simp only [id, Pi.neg_apply, Pi.div_apply]
    have h7 : (1 * -z - (z + p) * -1) / (-z) ^ 2 / ((z + p) / -z) = 1 / (z + p) - 1 / z := by
      field_simp
      ring
    rw [h7]
    linear_combination h5
  have hconst := hVo.is_const_of_deriv_eq_zero hVc.isPreconnected (f := F)
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) (x := (q - p) / 2) (y := -(p / 2))
    ⟨by rw [half, map_sub, hXp, hXq]; norm_num, by rw [half, map_sub, hYp, hYq]; norm_num⟩
    ⟨by rw [map_neg, half, hXp]; norm_num, by rw [map_neg, half, hYp]; norm_num⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hXp
  simp only [hF] at hconst
  rw [show (q - p) / 2 + p = (p + q) / 2 by ring, show -(p / 2) + p = p / 2 by ring, neg_neg,
    heven (p / 2) (by rw [half, hXp]; norm_num) (by rw [half, hYp]; norm_num),
    div_self (div_ne_zero hp0 two_ne_zero), Complex.log_one] at hconst
  linear_combination hconst

/-- `log w − log(−w) = πi` for `w` in the upper half-plane. -/
theorem log_sub_log_neg {w : ℂ} (hw : 0 < w.im) : log w - log (-w) = π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast
  ring

/-- Legendre's relation for the periods `2ω₁`, `2ω₂` of `L`, with `(ω₁, ω₂)` direct. -/
theorem legendre_period (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    quasiPeriod L L.ω₁ * L.ω₂ - quasiPeriod L L.ω₂ * L.ω₁ = 2 * π * I := by
  set X : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (L.basis.coord 0) with hX
  set Y : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (L.basis.coord 1) with hY
  have hX1 : X L.ω₁ = 1 := by
    have : L.basis.coord 0 (L.basis 0) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    rwa [L.basis_zero] at this
  have hX2 : X L.ω₂ = 0 := by
    have : L.basis.coord 0 (L.basis 1) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    rwa [L.basis_one] at this
  have hY1 : Y L.ω₁ = 0 := by
    have : L.basis.coord 1 (L.basis 0) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    rwa [L.basis_zero] at this
  have hY2 : Y L.ω₂ = 1 := by
    have : L.basis.coord 1 (L.basis 1) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    rwa [L.basis_one] at this
  set U : Set ℂ := {z | |X z| < 1 ∧ |Y z| < 1} with hU
  have hUl : ∀ z ∈ U, z ∈ L.lattice → z = 0 := by
    rintro z ⟨h1, h2⟩ hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hz
    have e : ∀ F : ℂ →L[ℝ] ℝ, F (m * L.ω₁ + n * L.ω₂) = m * F L.ω₁ + n * F L.ω₂ := by
      intro F
      rw [map_add, show (m : ℂ) * L.ω₁ = (m : ℝ) • L.ω₁ by simp,
        show (n : ℂ) * L.ω₂ = (n : ℝ) • L.ω₂ by simp, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e, hX1, hX2, mul_one, mul_zero, add_zero] at h1
    rw [e, hY1, hY2, mul_one, mul_zero, zero_add] at h2
    have hm : m = 0 := by rw [← Int.abs_lt_one_iff]; exact_mod_cast h1
    have hn : n = 0 := by rw [← Int.abs_lt_one_iff]; exact_mod_cast h2
    simp [hm, hn]
  have hUo : IsOpen U := (isOpen_lt (continuous_abs.comp X.continuous) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Y.continuous) continuous_const)
  have hUc : Convex ℝ U := by
    have h1 : Convex ℝ (X ⁻¹' Set.Ioo (-1) 1) := (convex_Ioo _ _).is_linear_preimage X.isLinear
    have h2 : Convex ℝ (Y ⁻¹' Set.Ioo (-1) 1) := (convex_Ioo _ _).is_linear_preimage Y.isLinear
    convert h1.inter h2 using 1
    ext z
    simp [hU, abs_lt]
  have h0U : (0 : ℂ) ∈ U := by simp [hU]
  have hUs : U ⊆ ((L.lattice : Set ℂ) \ {0})ᶜ := fun z hz h => h.2 (hUl z hz h.1)
  obtain ⟨ℓ, hℓ⟩ := hUc.exists_forall_hasDerivWithinAt ((differentiableOn_zetaExcept L).mono hUs)
  have hℓ' : ∀ z ∈ U, HasDerivAt ℓ (zetaExcept L z) z := fun z hz =>
    (hℓ z hz).hasDerivAt (hUo.mem_nhds hz)
  have hUneg : ∀ z ∈ U, -z ∈ U := by
    rintro z ⟨h1, h2⟩
    exact ⟨by rwa [map_neg, abs_neg], by rwa [map_neg, abs_neg]⟩
  have heven : ∀ z ∈ U, ℓ (-z) = ℓ z := by
    intro z hz
    have hd : ∀ z ∈ U, HasDerivAt (fun z => ℓ (-z) - ℓ z) 0 z := by
      intro z hz
      have h1 := (hℓ' (-z) (hUneg z hz)).comp z (hasDerivAt_neg z)
      refine (h1.sub (hℓ' z hz)).congr_deriv ?_
      rw [zetaExcept_neg]; ring
    have := hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hz h0U
    simp only [neg_zero, sub_self] at this
    exact sub_eq_zero.1 this
  have hz : ∀ {p : ℂ}, p ∈ L.lattice → ∀ z ∉ L.lattice,
      zetaExcept L (z + p) + 1 / (z + p) = zetaExcept L z + 1 / z + quasiPeriod L p := by
    intro p hp z hz
    have := weierstrassZeta_add L hp hz
    rw [weierstrassZeta, weierstrassZeta] at this
    linear_combination this
  have s1 := legendre_side (η := quasiPeriod L L.ω₁) hX1 hX2 hY1 hY2 (fun z h1 h2 => hℓ' z ⟨h1, h2⟩)
    (fun z h1 h2 => heven z ⟨h1, h2⟩) (fun z h1 h2 => hz L.ω₁_mem_lattice z fun hl => by
      rw [hUl z ⟨by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2], h2⟩ hl] at h1
      simp at h1)
  have s2 := legendre_side (η := quasiPeriod L L.ω₂) hY2 hY1 hX2 hX1 (fun z h1 h2 => hℓ' z ⟨h2, h1⟩)
    (fun z h1 h2 => heven z ⟨h2, h1⟩) (fun z h1 h2 => hz L.ω₂_mem_lattice z fun hl => by
      rw [hUl z ⟨h2, by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]⟩ hl] at h1
      simp at h1)
  have hB : (L.ω₂ - L.ω₁) / 2 ∈ U := by
    have half : ∀ (F : ℂ →L[ℝ] ℝ) (z : ℂ), F (z / 2) = F z / 2 := by
      intro F z
      rw [show z / 2 = (1 / 2 : ℝ) • z by rw [Complex.real_smul]; push_cast; ring, map_smul,
        smul_eq_mul]
      ring
    constructor
    · rw [half, map_sub, hX1, hX2]; norm_num
    · rw [half, map_sub, hY1, hY2]; norm_num
  have h1 := Folder62Classical.ω₁_ne_zero L
  set τ := L.ω₂ / L.ω₁ with hτ
  have h2 : L.ω₂ = τ * L.ω₁ := by rw [hτ, div_mul_cancel₀ _ h1]
  have hτ1 : 1 - τ ≠ 0 := by
    intro h3
    have := congrArg Complex.im h3
    simp only [sub_im, one_im, zero_im] at this
    linarith
  have hw : (L.ω₁ + L.ω₂) / 2 / -((L.ω₂ - L.ω₁) / 2) = (1 + τ) / (1 - τ) := by
    rw [h2, show -((τ * L.ω₁ - L.ω₁) / 2) = (1 - τ) * (L.ω₁ / 2) by ring,
      show (L.ω₁ + τ * L.ω₁) / 2 = (1 + τ) * (L.ω₁ / 2) by ring,
      mul_div_mul_right _ _ (div_ne_zero h1 two_ne_zero)]
  have hw' : (L.ω₂ + L.ω₁) / 2 / -((L.ω₁ - L.ω₂) / 2) = -((1 + τ) / (1 - τ)) := by
    rw [← hw, show (L.ω₁ - L.ω₂) / 2 = -((L.ω₂ - L.ω₁) / 2) by ring, div_neg, add_comm L.ω₂,
      ← div_neg]
  have him : 0 < ((1 + τ) / (1 - τ)).im := by
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hτ1)
    simp only [add_im, one_im, sub_re, one_re, add_re, sub_im]
    linarith
  rw [hw] at s1
  rw [hw', show (L.ω₁ - L.ω₂) / 2 = -((L.ω₂ - L.ω₁) / 2) by ring, heven _ hB,
    add_comm L.ω₂ L.ω₁] at s2
  linear_combination 2 * (s2 - s1) + 2 * log_sub_log_neg him

/-- **Page 62** (« On établit par une intégration de `∫ζz dz` sur un contour convenable
`ω₂η₁ − ω₁η₂ = πi/2` ») and **page 80, (11)**: Legendre's relation, for `(ω₁, ω₂)` direct, as
p. 80 says. The proof integrates `ζ` along two sides of the parallelogram of the periods centred
at `0`, where `ζ − 1/z` has a primitive, and follows the logarithm. -/
@[montpellier "62, 62", montpellier "62, 80"]
theorem p62_legendre (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.ω₂ / 2 * weierstrassZeta L (L.ω₁ / 2) - L.ω₁ / 2 * weierstrassZeta L (L.ω₂ / 2) =
      π * I / 2 := by
  have h1 := legendre_period L h
  rw [quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice,
    quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice] at h1
  linear_combination h1 / 4

end Legendre

/-! ### Homothety and choice of the periods -/

section Homothety

variable {L L' : PeriodPair} {t : ℂ}

/-- `L'` has the lattice `t·L`. -/
def IsScaled (t : ℂ) (L L' : PeriodPair) : Prop := ∀ x, t * x ∈ L'.lattice ↔ x ∈ L.lattice

/-- Multiplication by `t` from the lattice of `L` to that of `L'`. -/
noncomputable def scaleLattice (ht : t ≠ 0) (h : IsScaled t L L') : L.lattice ≃ L'.lattice where
  toFun x := ⟨t * x, (h x).2 x.property⟩
  invFun y := ⟨t⁻¹ * y, (h _).1 (by rw [mul_inv_cancel_left₀ ht]; exact y.property)⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ ht _)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ ht _)

theorem sigmaFactor_scale (ht : t ≠ 0) {l : L.lattice} {l' : L'.lattice}
    (hl : (l' : ℂ) = t * l) (z : ℂ) : sigmaFactor L' l' (t * z) = sigmaFactor L l z := by
  by_cases h : (l : ℂ) = 0
  · rw [sigmaFactor, sigmaFactor, ite_eq_left h, ite_eq_left (by rw [hl, h, mul_zero])]
    rfl
  · rw [sigmaFactor, sigmaFactor, ite_eq_right h, ite_eq_right (by rw [hl]; exact mul_ne_zero ht h),
      hl]
    rw [mul_div_mul_left _ _ ht]

theorem zetaSummand_scale (ht : t ≠ 0) {l : L.lattice} {l' : L'.lattice}
    (hl : (l' : ℂ) = t * l) (z : ℂ) :
    zetaSummand L' l' (t * z) = t⁻¹ * zetaSummand L l z := by
  by_cases h : (l : ℂ) = 0
  · rw [zetaSummand, zetaSummand, ite_eq_left h, ite_eq_left (by rw [hl, h, mul_zero])]
    simp
  · rw [zetaSummand, zetaSummand, ite_eq_right h, ite_eq_right (by rw [hl]; exact mul_ne_zero ht h),
      hl]
    rw [← mul_sub, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_pow, mul_add,
      mul_add]
    congr 1
    field_simp

theorem sigma_scale (ht : t ≠ 0) (h : IsScaled t L L') (z : ℂ) :
    weierstrassSigma L' (t * z) = t * weierstrassSigma L z := by
  rw [weierstrassSigma, weierstrassSigma, ← (scaleLattice ht h).tprod_eq, mul_assoc]
  congr 2
  exact tprod_congr fun l => sigmaFactor_scale ht rfl z

theorem zeta_scale (ht : t ≠ 0) (h : IsScaled t L L') (z : ℂ) :
    weierstrassZeta L' (t * z) = t⁻¹ * weierstrassZeta L z := by
  rw [weierstrassZeta, weierstrassZeta, zetaExcept, zetaExcept,
    ← (scaleLattice ht h).tsum_eq, mul_add, ← tsum_mul_left]
  congr 1
  · rw [one_div, one_div, mul_inv]
  exact tsum_congr fun l => zetaSummand_scale ht rfl z

theorem weierstrassP_scale (ht : t ≠ 0) (h : IsScaled t L L') {z : ℂ} (hz : z ∉ L.lattice) :
    ℘[L'] (t * z) = t⁻¹ ^ 2 * ℘[L] z := by
  have h1 := hasDerivAt_weierstrassZeta L' (z := t * z) (by rwa [h z])
  have h2 := h1.comp z ((hasDerivAt_id z).const_mul t)
  have h3 := (hasDerivAt_weierstrassZeta L hz).const_mul t⁻¹
  have h4 := h2.unique (h3.congr_of_eventuallyEq (.of_forall fun u => zeta_scale ht h u))
  have h5 : t * ℘[L'] (t * z) = t * (t⁻¹ ^ 2 * ℘[L] z) := by
    rw [show t * (t⁻¹ ^ 2 * ℘[L] z) = t * t⁻¹ * (t⁻¹ * ℘[L] z) by ring, mul_inv_cancel₀ ht]
    linear_combination -h4
  exact mul_left_cancel₀ ht h5

theorem sigmaAt_scale (ht : t ≠ 0) (h : IsScaled t L L') (w z : ℂ) :
    sigmaAt L' (t * w) (t * z) = sigmaAt L w z := by
  rw [sigmaAt_eq, sigmaAt_eq, ← mul_add, sigma_scale ht h, sigma_scale ht h, zeta_scale ht h,
    mul_assoc t, mul_div_mul_left _ _ ht]
  congr 3
  field_simp

theorem snAt_scale (ht : t ≠ 0) (h : IsScaled t L L') (a z : ℂ) :
    snAt L' (t * a) (t * z) = t * snAt L a z := by
  rw [snAt, snAt, sigma_scale ht h, sigmaAt_scale ht h, mul_div_assoc]

theorem cnAt_scale (ht : t ≠ 0) (h : IsScaled t L L') (a b z : ℂ) :
    cnAt L' (t * a) (t * b) (t * z) = cnAt L a b z := by
  rw [cnAt, cnAt, sigmaAt_scale ht h, sigmaAt_scale ht h]

theorem kAt_scale (ht : t ≠ 0) (h : IsScaled t L L') (a : ℂ) :
    kAt L' (t * a) = t⁻¹ ^ 2 * kAt L a := by
  rw [kAt, kAt, sigma_scale ht h, zeta_scale ht h, mul_mul_mul_comm, inv_mul_cancel₀ ht,
    one_mul, mul_pow, inv_pow]
  field_simp

/-- `σ_{−w} = σ_w`. -/
theorem IsHalf.sigmaAt_neg_left {w : ℂ} (h : IsHalf L w) (z : ℂ) :
    sigmaAt L (-w) z = sigmaAt L w z := by
  rw [← h.sigmaAt_neg z, sigmaAt_eq, sigmaAt_eq, weierstrassSigma_neg, weierstrassZeta_neg,
    show z + -w = -(-z + w) by ring, weierstrassSigma_neg, neg_mul, neg_div_neg_eq]
  ring_nf

/-- The pair of periods `s·L.ω₂`, `t·L.ω₁`, with the two periods exchanged (`s`, `t ≠ 0`,
`s = ±t`). -/
theorem isScaled_swap {s : ℂ} (hs : s = t ∨ s = -t) (ht : t ≠ 0) (h₁ : L'.ω₁ = s * L.ω₂)
    (h₂ : L'.ω₂ = t * L.ω₁) : IsScaled t L L' := by
  intro x
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice, h₁, h₂]
  rcases hs with rfl | rfl
  · constructor
    · rintro ⟨m, n, h⟩
      exact ⟨n, m, mul_left_cancel₀ ht (by linear_combination h)⟩
    · rintro ⟨m, n, h⟩
      exact ⟨n, m, by linear_combination s * h⟩
  · constructor
    · rintro ⟨m, n, h⟩
      exact ⟨n, -m, mul_left_cancel₀ ht (by push_cast; linear_combination h)⟩
    · rintro ⟨m, n, h⟩
      exact ⟨-n, m, by push_cast; linear_combination t * h⟩

/-- The pair `(s·L.ω₂, t·L.ω₁)`. -/
noncomputable def swapPair (L : PeriodPair) (s t : ℂ) (hs : s = t ∨ s = -t) (ht : t ≠ 0) :
    PeriodPair where
  ω₁ := s * L.ω₂
  ω₂ := t * L.ω₁
  indep := by
    have h := L.indep
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    simp only [Complex.real_smul] at hxy
    rcases hs with rfl | rfl
    · have := h y x (by
        simp only [Complex.real_smul]
        exact mul_left_cancel₀ ht (by linear_combination hxy))
      exact ⟨this.2, this.1⟩
    · have := h y (-x) (by
        simp only [Complex.real_smul]
        push_cast
        exact mul_left_cancel₀ ht (by linear_combination hxy))
      exact ⟨neg_eq_zero.1 this.2, this.1⟩

/-- The pair `(L.ω₁, −L.ω₂)`. -/
noncomputable def negPair (L : PeriodPair) : PeriodPair where
  ω₁ := L.ω₁
  ω₂ := -L.ω₂
  indep := by
    have h := L.indep
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    have := h x (-y) (by rw [← hxy]; simp)
    exact ⟨this.1, neg_eq_zero.1 this.2⟩

theorem isScaled_negPair (L : PeriodPair) : IsScaled 1 L (negPair L) := by
  intro x
  rw [one_mul, PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, -n, by rw [← h, negPair]; push_cast; ring⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, -n, by rw [← h, negPair]; push_cast; ring⟩

/-- The pair of periods `(x, y)`, for `Im(y/x) > 0`. -/
noncomputable def directPair (x y : ℂ) (h : 0 < (y / x).im) : PeriodPair where
  ω₁ := x
  ω₂ := y
  indep := by
    have hx : x ≠ 0 := by rintro rfl; simp at h
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Complex.real_smul] at hst
    have h1 : (s : ℂ) + t * (y / x) = 0 := by field_simp; linear_combination hst
    have h2 := congrArg Complex.im h1
    simp only [add_im, ofReal_im, im_ofReal_mul, zero_add, zero_im] at h2
    have ht : t = 0 := (mul_eq_zero.1 h2).resolve_right h.ne'
    rw [ht, ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at h1
    exact ⟨h1, ht⟩

end Homothety

/-! ### The functions of the pages: the half-periods `ω₁`, `ω₂`, `ω₃ = −ω₁ − ω₂` -/

section Pages

variable (L : PeriodPair)

/-- The page's `ω₁`: half of Mathlib's first period. -/
noncomputable def hω₁ : ℂ := L.ω₁ / 2

/-- The page's `ω₂`: half of Mathlib's second period. -/
noncomputable def hω₂ : ℂ := L.ω₂ / 2

/-- The page's `ω₃ = −ω₁ − ω₂`. -/
noncomputable def hω₃ : ℂ := -(L.ω₁ + L.ω₂) / 2

/-- The page's `e₁ = ℘ω₁`. -/
noncomputable def e₁ : ℂ := ℘[L] (hω₁ L)

/-- The page's `e₂ = ℘ω₂`. -/
noncomputable def e₂ : ℂ := ℘[L] (hω₂ L)

/-- The page's `e₃ = ℘ω₃`. -/
noncomputable def e₃ : ℂ := ℘[L] (hω₃ L)

/-- The page's `ηᵢ = ζωᵢ`. -/
noncomputable def η (w : ℂ) : ℂ := weierstrassZeta L w

/-- `sn₁ = σ/σ₁` (p. 70, (2)); on pp. 65–69 and 72, where `e₂ − e₁ = 1`, this is `sn`. A
meromorphic quotient; Lean's value at a pole is `0`. -/
noncomputable def sn₁ (z : ℂ) : ℂ := snAt L (hω₁ L) z

/-- `cn₁ = σ₂/σ₁` (p. 71, (6)); on pp. 68–69, where `e₂ − e₁ = 1`, this is `cn`. A meromorphic
quotient; Lean's value at a pole is `0`. -/
noncomputable def cn₁ (z : ℂ) : ℂ := cnAt L (hω₁ L) (hω₂ L) z

/-- `dn₁ = σ₃/σ₁` (p. 71, (6)); on pp. 68–69, where `e₂ − e₁ = 1`, this is `dn`. A meromorphic
quotient; Lean's value at a pole is `0`. -/
noncomputable def dn₁ (z : ℂ) : ℂ := cnAt L (hω₁ L) (hω₃ L) z

/-- `k₁ = −e^{η₁ω₁}/σ²ω₁` (p. 70, (3); p. 72: `k`). -/
noncomputable def k₁ : ℂ := kAt L (hω₁ L)

/-- The normalisation of pp. 65–69 and 72: `e₂ − e₁ = 1` ((2), p. 72). With `k = k₁` it gives
`e₃ − e₁ = k²` and the page's values of the `eᵢ` (`p72_sn`). -/
def IsLegendre : Prop := e₂ L - e₁ L = 1

theorem triple : IsTriple L (hω₁ L) (hω₂ L) (hω₃ L) where
  ha := ⟨L.ω₁_div_two_notMem_lattice, by
    rw [hω₁, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice⟩
  hb := ⟨L.ω₂_div_two_notMem_lattice, by
    rw [hω₂, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice⟩
  hc := ⟨fun h => half_sum_notMem L (by
      have := neg_mem h; rwa [hω₃, neg_div, neg_neg] at this), by
    rw [hω₃, mul_div_cancel₀ _ two_ne_zero]
    exact neg_mem (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)⟩
  sum := by rw [hω₁, hω₂, hω₃]; ring

theorem mem_lattice_iff (z : ℂ) :
    z ∈ L.lattice ↔ ∃ m n : ℤ, z = 2 * m * hω₁ L + 2 * n * hω₂ L := by
  rw [PeriodPair.mem_lattice]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [hω₁, hω₂, eq_comm]
  ring_nf

/-- The poles of `sn₁`, `cn₁`, `dn₁` are `ω₁ + 2mω₁ + 2nω₂`. -/
theorem add_mem_iff (z : ℂ) : z + hω₁ L ∈ L.lattice ↔
    ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L) := by
  rw [← (triple L).ha.sub_mem_iff, mem_lattice_iff]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [sub_eq_iff_eq_add, add_comm (hω₁ L)]

/-! #### Pages 64 and 82–84 -/

/-- **Page 64** (« Formules d'addition ») and **page 82, (18)**:
`℘u − ℘v = −σ(u + v)σ(u − v)/(σ²u σ²v)`, for `u`, `v` not periods. The proof is the page's: the
right side is elliptic in `u`, with the double pole of `℘` at the periods, and vanishes at `v`. -/
@[montpellier "62, 64", montpellier "62, 82"]
theorem p64_p_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u - ℘[L] v = -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) /
      (weierstrassSigma L u ^ 2 * weierstrassSigma L v ^ 2) :=
  weierstrassP_sub hu hv

/-- **Page 83, (24), (25)**: `℘u − eᵢ = −σ(u + ωᵢ)σ(u − ωᵢ)/(σ²u σ²ωᵢ) = (σᵢu/σu)²`, with
`σᵢu = (1/σωᵢ)σ(u + ωᵢ)e^{−ηᵢu}` (`sigmaAt`), for each half-period `ωᵢ` (`w`). -/
@[montpellier "62, 83"]
theorem p83_sigma_i {w : ℂ} (hw : IsHalf L w) {u : ℂ} (hu : u ∉ L.lattice) :
    ℘[L] u - ℘[L] w = -(weierstrassSigma L (u + w) * weierstrassSigma L (u - w)) /
        (weierstrassSigma L u ^ 2 * weierstrassSigma L w ^ 2) ∧
      ℘[L] u - ℘[L] w = (sigmaAt L w u / weierstrassSigma L u) ^ 2 :=
  ⟨weierstrassP_sub hu hw.notMem, hw.weierstrassP_sub_e hu⟩

/-- **Page 83, (23)**: `1/(℘u − eᵢ) = (℘(u + ωᵢ) − eᵢ)/((eⱼ − eᵢ)(e_k − eᵢ))`, `(i, j, k)` any
permutation of `(1, 2, 3)` (here three half-periods `a`, `b`, `c` of sum `0`), for `u` and
`u + ωᵢ` not periods. -/
@[montpellier "62, 83"]
theorem p83_inverse {a b c : ℂ} (T : IsTriple L a b c) {u : ℂ} (hu : u ∉ L.lattice)
    (hua : u + a ∉ L.lattice) :
    1 / (℘[L] u - ℘[L] a) =
      (℘[L] (u + a) - ℘[L] a) / ((℘[L] b - ℘[L] a) * (℘[L] c - ℘[L] a)) := by
  have h1 := T.ha.snAt_sq hu
  have h2 := T.ha.snAt_sq hua
  have h3 := T.kAt_sq
  have h4 := T.ha.kAt_ne_zero
  rw [T.ha.snAt_add_self, div_pow, mul_pow, h1, h3] at h2
  have h5 := T.e_ne
  have h6 := T.swap.e_ne
  have h7 : ℘[L] u - ℘[L] a ≠ 0 := by
    rw [T.ha.weierstrassP_sub_e hu]
    exact pow_ne_zero 2 (div_ne_zero (fun h => hua (T.ha.sigmaAt_eq_zero_iff.1 h))
      (weierstrassSigma_ne_zero L hu))
  have h8 : ℘[L] (u + a) - ℘[L] a ≠ 0 := by
    intro h
    rw [h, div_zero] at h2
    simp [h5, h6, h7] at h2
  field_simp at h2 ⊢
  linear_combination -h2

/-- **Page 84, (26)**: `σᵢ(u + 2ωᵢ) = σᵢu e^{2ηᵢ(u + ωᵢ) + iπ}`,
`σᵢ(u + 2ωⱼ) = σᵢu e^{2ηⱼ(u + ωⱼ)}` for `j ≠ i`; `σᵢ` is even and `σᵢ(0) = 1`; and
`√(℘u − eᵢ) = σᵢu/σu` has the period `2ωᵢ` and changes sign under `2ωⱼ` (p. 83), so it has the
period `4ωⱼ`. Here `ωᵢ = a`, `ωⱼ = b`. That `2ωᵢ`, `4ωⱼ` is a fundamental system of periods (the
page's « système fondamental de périodes ») is `Folder62JacobiComplements.p84_periods`. -/
@[montpellier "62, 84", montpellier "62, 83"]
theorem p84_sigma_i {a b c : ℂ} (T : IsTriple L a b c) (u : ℂ) :
    sigmaAt L a (u + 2 * a) = sigmaAt L a u * exp (2 * η L a * (u + a) + I * π) ∧
      sigmaAt L a (u + 2 * b) = sigmaAt L a u * exp (2 * η L b * (u + b)) ∧
      sigmaAt L a (-u) = sigmaAt L a u ∧ sigmaAt L a 0 = 1 ∧
      sigmaAt L a (u + 2 * a) / weierstrassSigma L (u + 2 * a) =
        sigmaAt L a u / weierstrassSigma L u ∧
      sigmaAt L a (u + 2 * b) / weierstrassSigma L (u + 2 * b) =
        -(sigmaAt L a u / weierstrassSigma L u) := by
  have h1 := T.ha.snAt_add_two u
  have h2 := T.snAt_add_two u
  refine ⟨?_, ?_, T.ha.sigmaAt_neg u, T.ha.sigmaAt_zero, ?_, ?_⟩
  · rw [T.ha.sigmaAt_add_two, exp_add, mul_comm I, exp_pi_mul_I, η]; ring
  · rw [T.rot.swap.sigmaAt_add_two, η]; ring
  · rw [snAt, snAt] at h1; rw [← inv_div, h1, inv_div]
  · rw [snAt, snAt] at h2; rw [← inv_div, h2, inv_neg, inv_div]

/-! #### Pages 70–73: `sn₁`, `cn₁`, `dn₁` for any lattice -/

/-- **Page 70, (1)–(3)**, for any lattice: `sn₁²z = 1/(℘z − e₁)`, `sn₁'0 = 1`; the two
expressions (2) through `σ`; `sn₁z · sn₁(z + ω₁) = 1/k₁` for `z` neither a zero nor a pole,
`sn₁²z = (1/k₁²)(℘(z − ω₁) − e₁)` off the poles, with `k₁ = −e^{η₁ω₁}/σ²ω₁` and
`k₁² = (e₃ − e₁)(e₂ − e₁)`. In the normalised case these are (6) of p. 67 and (3), (4) of p. 72. The
page writes `(e₃ − e₁)` twice in `k₁²`, a slip; on p. 67 it has a prime for the square in `σ²ω₁`,
which pp. 70 and 72 have. -/
@[montpellier "62, 70", montpellier "62, 67", montpellier "62, 72"]
theorem p70_sn₁ :
    (∀ z ∉ L.lattice, sn₁ L z ^ 2 = 1 / (℘[L] z - e₁ L)) ∧ HasDerivAt (sn₁ L) 1 0 ∧
      (∀ z, sn₁ L z = weierstrassSigma L (hω₁ L) * exp (η L (hω₁ L) * z) *
        (weierstrassSigma L z / weierstrassSigma L (z + hω₁ L))) ∧
      (∀ z, sn₁ L z = -weierstrassSigma L (hω₁ L) * exp (-η L (hω₁ L) * z) *
        (weierstrassSigma L z / weierstrassSigma L (z - hω₁ L))) ∧
      (∀ z ∉ L.lattice, z + hω₁ L ∉ L.lattice →
        sn₁ L z * sn₁ L (z + hω₁ L) = 1 / k₁ L) ∧
      (∀ z, z - hω₁ L ∉ L.lattice →
        sn₁ L z ^ 2 = 1 / k₁ L ^ 2 * (℘[L] (z - hω₁ L) - e₁ L)) ∧
      k₁ L = -exp (η L (hω₁ L) * hω₁ L) / weierstrassSigma L (hω₁ L) ^ 2 ∧
      k₁ L ^ 2 = (e₃ L - e₁ L) * (e₂ L - e₁ L) := by
  have T := triple L
  have hs := T.ha.sigma_ne_zero
  have h2 : ∀ z, sn₁ L z = weierstrassSigma L (hω₁ L) * exp (η L (hω₁ L) * z) *
      (weierstrassSigma L z / weierstrassSigma L (z + hω₁ L)) := by
    intro z
    have h1 := Complex.exp_ne_zero (weierstrassZeta L (hω₁ L) * z)
    rw [sn₁, snAt, sigmaAt_eq, neg_mul, exp_neg, η]
    by_cases h : weierstrassSigma L (z + hω₁ L) = 0
    · simp [h]
    field_simp
  refine ⟨fun z hz => T.ha.snAt_sq hz, T.ha.hasDerivAt_snAt_zero, h2, fun z => ?_, ?_, ?_, rfl,
    T.kAt_sq⟩
  · have h3 := h2 (-z)
    rw [sn₁, T.ha.snAt_neg, weierstrassSigma_neg, show -z + hω₁ L = -(z - hω₁ L) by ring,
      weierstrassSigma_neg, neg_div_neg_eq, show η L (hω₁ L) * -z = -η L (hω₁ L) * z by ring] at h3
    rw [sn₁]
    linear_combination -h3
  · intro z hz hz1
    have h1 : snAt L (hω₁ L) z ≠ 0 := div_ne_zero (weierstrassSigma_ne_zero L hz)
      fun h => hz1 (T.ha.sigmaAt_eq_zero_iff.1 h)
    have h3 := T.ha.kAt_ne_zero
    rw [sn₁, sn₁, T.ha.snAt_add_self, k₁]
    field_simp
  · intro z hz
    have h1 := T.ha.snAt_add_self (z - hω₁ L)
    rw [sub_add_cancel] at h1
    rw [sn₁, h1, div_pow, mul_pow, T.ha.snAt_sq hz, k₁, e₁]
    simp only [one_pow, one_div, mul_inv, inv_inv]

/-- **Page 70, (4)**: `sn₁(z + 2ω₁) = sn₁z`, `sn₁(z + 2ω₂) = sn₁(z + 2ω₃) = −sn₁z`, the periods
`4ω₂`, `4ω₃`, `sn₁` odd, `sn₁(2ω₂ − z) = sn₁(2ω₃ − z) = sn₁z`. Also (7) of p. 67, and (5) of p. 72
where the sign of the second line is not clear (`p72_period_fails`). -/
@[montpellier "62, 70", montpellier "62, 67", montpellier "62, 72"]
theorem p70_table (z : ℂ) :
    sn₁ L (z + 2 * hω₁ L) = sn₁ L z ∧ sn₁ L (z + 2 * hω₂ L) = -sn₁ L z ∧
      sn₁ L (z + 2 * hω₃ L) = -sn₁ L z ∧ sn₁ L (z + 4 * hω₂ L) = sn₁ L z ∧
      sn₁ L (z + 4 * hω₃ L) = sn₁ L z ∧ sn₁ L (-z) = -sn₁ L z ∧
      sn₁ L (2 * hω₂ L - z) = sn₁ L z ∧ sn₁ L (2 * hω₃ L - z) = sn₁ L z := by
  have T := triple L
  have h2 : ∀ z, sn₁ L (z + 2 * hω₂ L) = -sn₁ L z := T.snAt_add_two
  have h3 : ∀ z, sn₁ L (z + 2 * hω₃ L) = -sn₁ L z := T.swap.snAt_add_two
  have hn : ∀ z, sn₁ L (-z) = -sn₁ L z := T.ha.snAt_neg
  refine ⟨T.ha.snAt_add_two z, h2 z, h3 z, ?_, ?_, hn z, ?_, ?_⟩
  · rw [show z + 4 * hω₂ L = z + 2 * hω₂ L + 2 * hω₂ L by ring, h2, h2, neg_neg]
  · rw [show z + 4 * hω₃ L = z + 2 * hω₃ L + 2 * hω₃ L by ring, h3, h3, neg_neg]
  · rw [sub_eq_neg_add, h2, hn, neg_neg]
  · rw [sub_eq_neg_add, h3, hn, neg_neg]

/-- The pair of periods `2ω₁`, `4ω₂` of `sn₁`. -/
noncomputable def snPair : PeriodPair where
  ω₁ := L.ω₁
  ω₂ := 2 * L.ω₂
  indep := by
    have h := L.indep
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    have := h s (2 * t) (by
      rw [← hst]; simp only [Complex.real_smul]; push_cast; ring)
    exact ⟨this.1, by linarith [this.2]⟩

/-- **Page 70**: `sn₁` is an elliptic function with the periods `2ω₁`, `4ω₂`; its poles are
`ω₁ + 2mω₁ + 2nω₂`, simple, of residue `(−1)ⁿ/k₁` (so `1/k₁` for the homologues of `ω₁` and
`−1/k₁` for those of `ω₁ + 2ω₂`: two classes modulo the periods, order 2); its zeros are
`2mω₁ + 2nω₂`, with derivative `(−1)ⁿ` (`1` at the homologues of `0`, `−1` at those of `2ω₂`). Also
(6) of p. 72, and p. 67 (poles `ω₁`, `ω₁ + 2ω₂`, zeros `0`, `2ω₂`). -/
@[montpellier "62, 70", montpellier "62, 67", montpellier "62, 72"]
theorem p70_zeros_poles :
    Folder62Classical.IsEllipticFn (snPair L) (sn₁ L) ∧
      (∀ z, ¬ DifferentiableAt ℂ (sn₁ L) z ↔
        ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)) ∧
      (∀ m n : ℤ, Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * sn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) (𝓝 ((-1) ^ n / k₁ L))) ∧
      (∀ z, DifferentiableAt ℂ (sn₁ L) z →
        (sn₁ L z = 0 ↔ ∃ m n : ℤ, z = 2 * m * hω₁ L + 2 * n * hω₂ L)) ∧
      ∀ m n : ℤ, HasDerivAt (sn₁ L) ((-1) ^ n) (2 * m * hω₁ L + 2 * n * hω₂ L) := by
  have T := triple L
  have hres : ∀ m n : ℤ,
      Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * sn₁ L z)
        (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) (𝓝 ((-1) ^ n / k₁ L)) := by
    intro m n
    refine tendsto_sub_mul (g := fun u => (-1) ^ n * snAt L (hω₁ L) (u + hω₁ L))
      (.of_forall fun u => ?_) ?_
    · rw [← add_assoc, sn₁, T.snAt_add_period]
    · have h1 := T.ha.tendsto_div_snAt.const_mul ((-1) ^ n / k₁ L)
      rw [mul_one] at h1
      refine h1.congr fun u => ?_
      rw [T.ha.snAt_add_self, k₁, one_div, mul_inv]
      ring
  have hpole : ∀ z, ¬ DifferentiableAt ℂ (sn₁ L) z ↔
        ∃ m n : ℤ, z = hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L) := by
    intro z
    constructor
    · intro h
      by_contra h'
      exact h (T.ha.differentiableAt_snAt fun h1 => h' ((add_mem_iff L z).1 h1))
    · rintro ⟨m, n, rfl⟩ h
      have h1 := hres m n
      have h2 : Tendsto (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * sn₁ L z)
          (𝓝[≠] (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) (𝓝 0) := by
        have h3 : ContinuousAt
            (fun z => (z - (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L))) * sn₁ L z)
            (hω₁ L + (2 * m * hω₁ L + 2 * n * hω₂ L)) :=
          (continuousAt_id.sub continuousAt_const).mul h.continuousAt
        have h4 := h3.tendsto
        rw [sub_self, zero_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      exact div_ne_zero (zpow_ne_zero n (by norm_num)) T.ha.kAt_ne_zero
        (tendsto_nhds_unique h1 h2)
  refine ⟨⟨?_, ?_, ?_⟩, hpole, hres, fun z hz => ?_, fun m n => ?_⟩
  · intro z
    exact (((differentiable_weierstrassSigma L).analyticAt z).meromorphicAt).div
      ((differentiable_sigmaAt (hω₁ L)).analyticAt z).meromorphicAt
  · intro z
    have := (p70_table L z).1
    rwa [hω₁, mul_div_cancel₀ _ two_ne_zero] at this
  · intro z
    have := (p70_table L z).2.2.2.1
    rwa [hω₂, show 4 * (L.ω₂ / 2) = 2 * L.ω₂ by ring] at this
  · rw [← mem_lattice_iff, ← weierstrassSigma_eq_zero_iff L, sn₁, snAt, div_eq_zero_iff,
      T.ha.sigmaAt_eq_zero_iff, add_mem_iff, ← hpole]
    simp [hz]
  · have h1 : HasDerivAt (fun z => (-1) ^ n *
        sn₁ L (z + -(2 * m * hω₁ L + 2 * n * hω₂ L))) ((-1) ^ n * 1)
        (2 * m * hω₁ L + 2 * n * hω₂ L) := by
      refine (HasDerivAt.comp_add_const _ _ ?_).const_mul _
      rw [add_neg_cancel]
      exact T.ha.hasDerivAt_snAt_zero
    rw [mul_one] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only
    rw [sn₁, sn₁, ← T.snAt_add_period m n, neg_add_cancel_right]

/-- **Page 70**, last lines: `sn₁ω₂ = (σω₁ σω₂/σ(ω₁ + ω₂)) e^{η₁ω₂} = ±1/√(e₂ − e₁)`,
`sn₁ω₃ = (σω₁ σω₃/σ(ω₁ + ω₃)) e^{η₁ω₃} = ±1/√(e₃ − e₁)`, `sn₁'ω₂ = sn₁'ω₃ = 0`. The page's
denominator in the second line, cut by the foot of the sheet, is read `σ(ω₁ + ω₂)`. -/
@[montpellier "62, 70"]
theorem p70_values :
    sn₁ L (hω₂ L) = weierstrassSigma L (hω₁ L) * weierstrassSigma L (hω₂ L) /
        weierstrassSigma L (hω₁ L + hω₂ L) * exp (η L (hω₁ L) * hω₂ L) ∧
      sn₁ L (hω₃ L) = weierstrassSigma L (hω₁ L) * weierstrassSigma L (hω₃ L) /
        weierstrassSigma L (hω₁ L + hω₃ L) * exp (η L (hω₁ L) * hω₃ L) ∧
      sn₁ L (hω₂ L) ^ 2 = 1 / (e₂ L - e₁ L) ∧ sn₁ L (hω₃ L) ^ 2 = 1 / (e₃ L - e₁ L) ∧
      HasDerivAt (sn₁ L) 0 (hω₂ L) ∧ HasDerivAt (sn₁ L) 0 (hω₃ L) := by
  have T := triple L
  have hz : ∀ {b c}, IsTriple L (hω₁ L) b c → HasDerivAt (sn₁ L) 0 b := by
    intro b c T
    have h1 := T.hasDerivAt_snAt (z := b) (by rw [add_comm]; exact T.add_notMem)
    have h2 : cnAt L (hω₁ L) b b = 0 := by
      rw [cnAt, T.hb.sigmaAt_eq_zero_iff.2 T.hb.add_self_mem, zero_div]
    rwa [h2, zero_mul] at h1
  have hv : ∀ {b c}, IsTriple L (hω₁ L) b c → sn₁ L b = weierstrassSigma L (hω₁ L) *
      weierstrassSigma L b / weierstrassSigma L (hω₁ L + b) * exp (η L (hω₁ L) * b) := by
    intro b c T
    rw [sn₁, T.snAt_eq, show hω₁ L + b = -c by linear_combination T.sum, weierstrassSigma_neg, η]
    ring
  exact ⟨hv T, hv T.swap, T.ha.snAt_sq T.hb.notMem, T.ha.snAt_sq T.hc.notMem, hz T, hz T.swap⟩

/-- **Page 71, (5), (6)**, for any lattice: `cn₁² = 1 − (e₂ − e₁)sn₁² = (℘ − e₂)/(℘ − e₁)`,
`dn₁² = 1 − (e₃ − e₁)sn₁² = (℘ − e₃)/(℘ − e₁)` (off the periods and the poles), `cn₁0 = dn₁0 = 1`,
and the expressions through `σ`, for `cn₁` (`b = ω₂`) and `dn₁` (`b = ω₃`), which are also (9) of
p. 68. -/
@[montpellier "62, 71", montpellier "62, 68"]
theorem p71_cn₁_dn₁ :
    (∀ z, z + hω₁ L ∉ L.lattice → cn₁ L z ^ 2 = 1 - (e₂ L - e₁ L) * sn₁ L z ^ 2 ∧
      dn₁ L z ^ 2 = 1 - (e₃ L - e₁ L) * sn₁ L z ^ 2) ∧
      (∀ z ∉ L.lattice, cn₁ L z ^ 2 = (℘[L] z - e₂ L) / (℘[L] z - e₁ L) ∧
        dn₁ L z ^ 2 = (℘[L] z - e₃ L) / (℘[L] z - e₁ L)) ∧
      cn₁ L 0 = 1 ∧ dn₁ L 0 = 1 ∧
      (∀ z, cn₁ L z = weierstrassSigma L (hω₁ L) / weierstrassSigma L (hω₂ L) *
        exp ((η L (hω₂ L) - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z - hω₂ L) / weierstrassSigma L (z - hω₁ L))) ∧
      (∀ z, cn₁ L z = weierstrassSigma L (hω₁ L) / weierstrassSigma L (hω₂ L) *
        exp (-(η L (hω₂ L) - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z + hω₂ L) / weierstrassSigma L (z + hω₁ L))) ∧
      (∀ z, dn₁ L z = weierstrassSigma L (hω₁ L) / weierstrassSigma L (hω₃ L) *
        exp ((η L (hω₃ L) - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z - hω₃ L) / weierstrassSigma L (z - hω₁ L))) ∧
      ∀ z, dn₁ L z = weierstrassSigma L (hω₁ L) / weierstrassSigma L (hω₃ L) *
        exp (-(η L (hω₃ L) - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z + hω₃ L) / weierstrassSigma L (z + hω₁ L)) := by
  have T := triple L
  have hp : ∀ {b c}, IsTriple L (hω₁ L) b c → ∀ z, cnAt L (hω₁ L) b z =
      weierstrassSigma L (hω₁ L) / weierstrassSigma L b *
        exp (-(η L b - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z + b) / weierstrassSigma L (z + hω₁ L)) := by
    intro b c T z
    have h1 := T.ha.sigma_ne_zero
    have h2 := T.hb.sigma_ne_zero
    have h3 := Complex.exp_ne_zero (-weierstrassZeta L (hω₁ L) * z)
    have e : exp (-(η L b - η L (hω₁ L)) * z) * exp (-weierstrassZeta L (hω₁ L) * z) =
        exp (-weierstrassZeta L b * z) := by
      rw [← exp_add, η, η]; ring_nf
    rw [cnAt, sigmaAt_eq, sigmaAt_eq, ← e]
    by_cases h : weierstrassSigma L (z + hω₁ L) = 0
    · simp [h]
    field_simp
  have hm : ∀ {b c}, IsTriple L (hω₁ L) b c → ∀ z, cnAt L (hω₁ L) b z =
      weierstrassSigma L (hω₁ L) / weierstrassSigma L b *
        exp ((η L b - η L (hω₁ L)) * z) *
          (weierstrassSigma L (z - b) / weierstrassSigma L (z - hω₁ L)) := by
    intro b c T z
    have h := hp T (-z)
    rwa [cnAt_neg T.ha T.hb, show -z + b = -(z - b) by ring,
      show -z + hω₁ L = -(z - hω₁ L) by ring, weierstrassSigma_neg, weierstrassSigma_neg,
      neg_div_neg_eq, show -(η L b - η L (hω₁ L)) * -z = (η L b - η L (hω₁ L)) * z by ring] at h
  exact ⟨fun z hz => ⟨cnAt_sq_eq T.ha T.hb hz, cnAt_sq_eq T.ha T.hc hz⟩,
    fun z hz => ⟨T.cnAt_sq hz, T.swap.cnAt_sq hz⟩, cnAt_zero T.ha T.hb, cnAt_zero T.ha T.hc,
    hm T, hp T, hm T.swap, hp T.swap⟩

/-- **Page 71, (7)**: the parity and the periods of `cn₁` and `dn₁`. Also (10) of p. 68;
the list of the periods of `dn` beside (10) is another matter (`p68_dn_list_fails`). -/
@[montpellier "62, 71", montpellier "62, 68"]
theorem p71_table (z : ℂ) :
    (cn₁ L (-z) = cn₁ L z ∧ cn₁ L (z + 2 * hω₁ L) = -cn₁ L z ∧
      cn₁ L (z + 2 * hω₂ L) = -cn₁ L z ∧ cn₁ L (z + 2 * hω₃ L) = cn₁ L z ∧
      cn₁ L (z + 4 * hω₁ L) = cn₁ L z ∧ cn₁ L (z + 4 * hω₂ L) = cn₁ L z) ∧
    (dn₁ L (-z) = dn₁ L z ∧ dn₁ L (z + 2 * hω₁ L) = -dn₁ L z ∧
      dn₁ L (z + 2 * hω₃ L) = -dn₁ L z ∧ dn₁ L (z + 2 * hω₂ L) = dn₁ L z ∧
      dn₁ L (z + 4 * hω₃ L) = dn₁ L z ∧ dn₁ L (z + 4 * hω₁ L) = dn₁ L z) := by
  have key : ∀ {b c}, IsTriple L (hω₁ L) b c → ∀ z,
      cnAt L (hω₁ L) b (-z) = cnAt L (hω₁ L) b z ∧
      cnAt L (hω₁ L) b (z + 2 * hω₁ L) = -cnAt L (hω₁ L) b z ∧
      cnAt L (hω₁ L) b (z + 2 * b) = -cnAt L (hω₁ L) b z ∧
      cnAt L (hω₁ L) b (z + 2 * c) = cnAt L (hω₁ L) b z ∧
      cnAt L (hω₁ L) b (z + 4 * hω₁ L) = cnAt L (hω₁ L) b z ∧
      cnAt L (hω₁ L) b (z + 4 * b) = cnAt L (hω₁ L) b z := by
    intro b c T z
    refine ⟨cnAt_neg T.ha T.hb z, T.cnAt_add_two_left z, T.cnAt_add_two_right z,
      T.cnAt_add_two_third z, ?_, ?_⟩
    · rw [show z + 4 * hω₁ L = z + 2 * hω₁ L + 2 * hω₁ L by ring, T.cnAt_add_two_left,
        T.cnAt_add_two_left, neg_neg]
    · rw [show z + 4 * b = z + 2 * b + 2 * b by ring, T.cnAt_add_two_right,
        T.cnAt_add_two_right, neg_neg]
  have T := triple L
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key T.swap z
  exact ⟨key T z, h1, h2, h3, h4, h6, h5⟩

/-- **Page 71**, poles and zeros of `cn₁` and `dn₁`: the poles are the homologues of `±ω₁`; off
them the zeros of `cn₁` are the homologues of `±ω₂` and those of `dn₁` the homologues of `±ω₃`
(`±ωᵢ` differ by the period `2ωᵢ` of the lattice); the residues at `ω₁` are `ε/(k₁sn₁ω₂)` for
`cn₁` and `−ε/(k₁sn₁ω₃)` for `dn₁`, where `ε² = −1`: the page's `i`. That `ε = i` when `(ω₁, ω₂)`
is direct is `p71_residues`. That the homologues of `±ω₁` are poles, simple, and that the residues
at `−ω₁` are opposite is `Folder62JacobiComplements.p71_poles`. -/
@[montpellier "62, 71"]
theorem p71_zeros_poles :
    (∀ z, z + hω₁ L ∉ L.lattice → DifferentiableAt ℂ (cn₁ L) z ∧ DifferentiableAt ℂ (dn₁ L) z ∧
      (cn₁ L z = 0 ↔ z - hω₂ L ∈ L.lattice) ∧ (dn₁ L z = 0 ↔ z - hω₃ L ∈ L.lattice)) ∧
    ∃ ε : ℂ, ε ^ 2 = -1 ∧
      Tendsto (fun z => (z - hω₁ L) * cn₁ L z) (𝓝[≠] hω₁ L)
        (𝓝 (ε / (k₁ L * sn₁ L (hω₂ L)))) ∧
      Tendsto (fun z => (z - hω₁ L) * dn₁ L z) (𝓝[≠] hω₁ L)
        (𝓝 (-ε / (k₁ L * sn₁ L (hω₃ L)))) ∧
      (ε / (k₁ L * sn₁ L (hω₂ L))) ^ 2 = -1 / (e₃ L - e₁ L) ∧
      (-ε / (k₁ L * sn₁ L (hω₃ L))) ^ 2 = -1 / (e₂ L - e₁ L) := by
  have T := triple L
  have hz : ∀ {b c}, IsTriple L (hω₁ L) b c → ∀ z, z + hω₁ L ∉ L.lattice →
      (cnAt L (hω₁ L) b z = 0 ↔ z - b ∈ L.lattice) := by
    intro b c T z hz
    rw [cnAt, div_eq_zero_iff, T.hb.sigmaAt_eq_zero_iff, T.ha.sigmaAt_eq_zero_iff,
      T.hb.sub_mem_iff]
    simp [hz]
  refine ⟨fun z h => ⟨T.ha.differentiableAt_cnAt _ h, T.ha.differentiableAt_cnAt _ h,
    hz T z h, hz T.swap z h⟩, epsAt L (hω₁ L) (hω₂ L) (hω₃ L), T.epsAt_sq, ?_⟩
  have h1 := T.resAt_eq
  have h2 := T.swap.resAt_eq
  rw [T.epsAt_swap] at h2
  have h3 := T.tendsto_cnAt
  have h4 := T.swap.tendsto_cnAt
  have h5 := T.resAt_sq
  have h6 := T.swap.resAt_sq
  rw [h1] at h3 h5
  rw [h2] at h4 h6
  exact ⟨h3, h4, h5, h6⟩

/-- **Page 73, (8), (9)**: `sn₁' = cn₁dn₁`, `cn₁' = −(e₂ − e₁)sn₁dn₁`,
`dn₁' = −(e₃ − e₁)sn₁cn₁` off the poles, and
`sn₁'² = (1 − (e₂ − e₁)sn₁²)(1 − (e₃ − e₁)sn₁²)`. -/
@[montpellier "62, 73"]
theorem p73_derivatives {z : ℂ} (hz : z + hω₁ L ∉ L.lattice) :
    HasDerivAt (sn₁ L) (cn₁ L z * dn₁ L z) z ∧
      HasDerivAt (cn₁ L) (-(e₂ L - e₁ L) * sn₁ L z * dn₁ L z) z ∧
      HasDerivAt (dn₁ L) (-(e₃ L - e₁ L) * sn₁ L z * cn₁ L z) z ∧
      deriv (sn₁ L) z ^ 2 =
        (1 - (e₂ L - e₁ L) * sn₁ L z ^ 2) * (1 - (e₃ L - e₁ L) * sn₁ L z ^ 2) := by
  have T := triple L
  have h1 : HasDerivAt (sn₁ L) (cn₁ L z * dn₁ L z) z := T.hasDerivAt_snAt hz
  obtain ⟨h2, h3⟩ := (p71_cn₁_dn₁ L).1 z hz
  exact ⟨h1, T.hasDerivAt_cnAt hz, T.swap.hasDerivAt_cnAt hz, by
    rw [h1.deriv, mul_pow, h2, h3]⟩

/-! #### Pages 65–69 and 72: the normalised case `e₂ − e₁ = 1` -/

section Normalised

variable {L : PeriodPair}

theorem IsLegendre.k_sq (h : IsLegendre L) : e₃ L - e₁ L = k₁ L ^ 2 := by
  rw [(p70_sn₁ L).2.2.2.2.2.2.2, h, mul_one]

/-- **Page 66** (« Les deux formules impliquent une identité »), for every lattice:
`(℘z − e₁)(℘(z − ω₁) − e₁)` is the constant `k₁² = e^{2η₁ω₁}/σ⁴ω₁ = 3e₁² − g₂/4`, for `z` and
`z − ω₁` not periods. -/
@[montpellier "62, 66"]
theorem p66_identity (L : PeriodPair) :
    (∀ z ∉ L.lattice, z - hω₁ L ∉ L.lattice →
      (℘[L] z - e₁ L) * (℘[L] (z - hω₁ L) - e₁ L) = k₁ L ^ 2) ∧
      k₁ L ^ 2 = exp (2 * η L (hω₁ L) * hω₁ L) / weierstrassSigma L (hω₁ L) ^ 4 ∧
      k₁ L ^ 2 = 3 * e₁ L ^ 2 - L.g₂ / 4 := by
  have T := triple L
  obtain ⟨h1, -, -, -, -, h2, h3, h4⟩ := p70_sn₁ L
  have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  refine ⟨fun z hz hz1 => ?_, ?_, ?_⟩
  · have h5 := h1 z hz
    have h6 := h2 z hz1
    have h7 : ℘[L] z - e₁ L ≠ 0 := by
      rw [e₁, T.ha.weierstrassP_sub_e hz]
      exact pow_ne_zero 2 (div_ne_zero
        (fun h => hz1 (T.ha.sub_mem_iff.2 (T.ha.sigmaAt_eq_zero_iff.1 h)))
        (weierstrassSigma_ne_zero L hz))
    rw [h5] at h6
    field_simp at h6
    linear_combination -h6
  · rw [h3, div_pow, neg_sq, ← exp_natCast_mul, ← pow_mul]
    ring_nf
  · obtain ⟨h5, h6, -⟩ := T.e_sum
    rw [h4, h6, e₁, e₂, e₃]
    linear_combination -℘[L] (hω₁ L) * 1 * h5 * 2

/-- **Page 72, (1), (2)**, **page 65** (the definition of `sn`) and **page 66, (2)–(5)**: for a
lattice with `e₂ − e₁ = 1`, put `k = k₁`. Then `e₃ − e₁ = k²`, `e₁ = −(1 + k²)/3`,
`e₂ = (2 − k²)/3`, `e₃ = (2k² − 1)/3`; `sn = sn₁` satisfies `sn'² = (1 − sn²)(1 − k²sn²)` off the
poles, `sn 0 = 0`, `sn' 0 = 1`; `sn²z = 1/(℘z − e₁)` off the periods,
`sn²z = (1/k²)(℘(z − ω₁) − e₁)` off the poles, and `sn z · sn(z + ω₁) = 1/k`. Page 72 writes `z`
for `sn z` on the right of (1). The page starts from `k`; that every `k` with `k² ≠ 0, 1` comes
from such a lattice is `Folder62Inversion.p65_exists_lattice`. -/
@[montpellier "62, 72", montpellier "62, 65", montpellier "62, 66"]
theorem p72_sn (h : IsLegendre L) :
    (e₃ L - e₁ L = k₁ L ^ 2 ∧ e₁ L = -(1 + k₁ L ^ 2) / 3 ∧ e₂ L = (2 - k₁ L ^ 2) / 3 ∧
      e₃ L = (2 * k₁ L ^ 2 - 1) / 3) ∧
      (∀ z, z + hω₁ L ∉ L.lattice → DifferentiableAt ℂ (sn₁ L) z ∧
        deriv (sn₁ L) z ^ 2 = (1 - sn₁ L z ^ 2) * (1 - k₁ L ^ 2 * sn₁ L z ^ 2)) ∧
      sn₁ L 0 = 0 ∧ HasDerivAt (sn₁ L) 1 0 ∧
      (∀ z ∉ L.lattice, sn₁ L z ^ 2 = 1 / (℘[L] z - e₁ L)) ∧
      (∀ z, z - hω₁ L ∉ L.lattice →
        sn₁ L z ^ 2 = 1 / k₁ L ^ 2 * (℘[L] (z - hω₁ L) - e₁ L)) ∧
      ∀ z ∉ L.lattice, z + hω₁ L ∉ L.lattice → sn₁ L z * sn₁ L (z + hω₁ L) = 1 / k₁ L := by
  have T := triple L
  have hk := h.k_sq
  obtain ⟨h1, h2, -, -, h5, h6, -, -⟩ := p70_sn₁ L
  have hs : e₁ L + e₂ L + e₃ L = 0 := T.e_sum.1
  have he : e₂ L - e₁ L = 1 := h
  refine ⟨⟨hk, ?_, ?_, ?_⟩, fun z hz => ?_, snAt_zero _, h2, h1, h6, h5⟩
  · linear_combination (hs - he - hk) / 3
  · linear_combination (hs + 2 * he - hk) / 3
  · linear_combination (hs - he + 2 * hk) / 3
  · obtain ⟨h7, -, -, h8⟩ := p73_derivatives L hz
    exact ⟨h7.differentiableAt, by rw [h8, he, hk, one_mul]⟩

/-- **Page 72, (5)**: `sn(z + 2ω₂) = −sn z`, as on p. 67, (7), p. 70, (4), and in the sentence
that follows (5) on the page. -/
theorem p72_period_corrected (L : PeriodPair) (z : ℂ) :
    sn₁ L (z + 2 * hω₂ L) = -sn₁ L z := (p70_table L z).2.1

/-- **Page 72, (5)**, second line, read without a sign: « `sn(z + 2ω₂) = sn z` ». It fails for
every lattice, at `z = ω₂`; the statement with the sign is `p72_period_corrected`, as in the
sentence after the table (« donne un changement de signe »), p. 67, (7) and p. 70, (4). On the
facsimile a short horizontal stroke touches the `s` of the second member, unlike in the first line,
and may be the sign `−`: the lemma is about the reading without sign, not surely about the page. -/
@[montpellier "62, 72"]
theorem p72_period_fails (L : PeriodPair) :
    ¬ ∀ z, sn₁ L (z + 2 * hω₂ L) = sn₁ L z := by
  intro h
  have h1 := h (hω₂ L)
  rw [p72_period_corrected] at h1
  exact (triple L).snAt_ne_zero (CharZero.neg_eq_self_iff.1 h1)

/-- **Page 67**: in the normalised case, `sn'` vanishes at `ω₂` and `ω₃`, `sn²ω₂ = 1`; if
`sn ω₂ = 1` then `sn(−ω₂) = −1`, `sn(ω₁ + ω₂) = 1/k` and `sn ω₃ = −1/k` (also p. 72, end). On
the page the denominators first written under `sn²ω₂` and `sn ω₂` are struck out: both values are
`1`. -/
@[montpellier "62, 67", montpellier "62, 72"]
theorem p67_values (h : IsLegendre L) :
    sn₁ L (hω₂ L) ^ 2 = 1 ∧ HasDerivAt (sn₁ L) 0 (hω₂ L) ∧ HasDerivAt (sn₁ L) 0 (hω₃ L) ∧
      (sn₁ L (hω₂ L) = 1 → sn₁ L (-hω₂ L) = -1 ∧ HasDerivAt (sn₁ L) 0 (-hω₂ L) ∧
        sn₁ L (hω₁ L + hω₂ L) = 1 / k₁ L ∧ sn₁ L (hω₃ L) = -1 / k₁ L) := by
  have T := triple L
  obtain ⟨-, -, h3, -, h5, h6⟩ := p70_values L
  refine ⟨by rw [h3, h, div_one], h5, h6, fun h1 => ?_⟩
  have h2 : sn₁ L (hω₁ L + hω₂ L) = 1 / k₁ L := by
    have := T.ha.snAt_add_self (hω₂ L)
    rw [show snAt L (hω₁ L) (hω₂ L) = 1 from h1, mul_one, add_comm] at this
    exact this
  refine ⟨by rw [sn₁, T.ha.snAt_neg]; exact congrArg _ h1, ?_, h2, ?_⟩
  · have h7 := HasDerivAt.scomp (-hω₂ L) (g₁ := sn₁ L) (h := fun z => -z) (h' := -1) (g₁' := 0)
      (by rw [neg_neg]; exact h5) (hasDerivAt_neg _)
    rw [smul_zero] at h7
    have h8 := h7.neg
    rw [neg_zero] at h8
    refine h8.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [sn₁, sn₁, T.ha.snAt_neg, neg_neg]
  · rw [show hω₃ L = -(hω₁ L + hω₂ L) by rw [hω₁, hω₂, hω₃]; ring, sn₁, T.ha.snAt_neg]
    rw [sn₁] at h2
    rw [h2, neg_div]

/-- **Page 67** (« en choisissant convenablement le signe de `ω₂`, on aura `sn ω₂ = 1` ») and
p. 72: replacing `ω₂` by `−ω₂` changes neither the lattice nor `sn`, and one of the two choices
gives `sn ω₂ = 1`. -/
@[montpellier "62, 67"]
theorem p67_choice (h : IsLegendre L) : ∃ L' : PeriodPair, L'.ω₁ = L.ω₁ ∧
    (L'.ω₂ = L.ω₂ ∨ L'.ω₂ = -L.ω₂) ∧ L'.lattice = L.lattice ∧ sn₁ L' = sn₁ L ∧
      IsLegendre L' ∧ sn₁ L' (hω₂ L') = 1 := by
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans (p67_values h).1) with h1 | h1
  · exact ⟨L, rfl, Or.inl rfl, rfl, rfl, h, h1⟩
  · have hs := isScaled_negPair L
    have hsn : sn₁ (negPair L) = sn₁ L := by
      funext z
      have := snAt_scale one_ne_zero hs (hω₁ L) z
      simp only [one_mul] at this
      exact this
    have hP : ∀ {z}, z ∉ L.lattice → ℘[negPair L] z = ℘[L] z := by
      intro z hz
      have := weierstrassP_scale one_ne_zero hs hz
      simpa using this
    have hω : hω₂ (negPair L) = -hω₂ L := by rw [hω₂, hω₂, negPair, neg_div]
    refine ⟨negPair L, rfl, Or.inr rfl, ?_, hsn, ?_, ?_⟩
    · ext z
      have := hs z
      rwa [one_mul] at this
    · rw [IsLegendre, e₁, e₂, hω, PeriodPair.weierstrassP_neg,
        show hω₁ (negPair L) = hω₁ L from rfl, hP (triple L).hb.notMem, hP (triple L).ha.notMem]
      exact h
    · rw [hsn, hω, sn₁, (triple L).ha.snAt_neg]
      rw [sn₁] at h1
      rw [h1, neg_neg]

/-- **Page 68, (8)**: `cn²z = 1 − sn²z = (℘z − e₂)/(℘z − e₁) = −(1/k²)(℘(z − ω₁) − e₃)` and
`dn²z = 1 − k²sn²z = (℘z − e₃)/(℘z − e₁) = −(℘(z − ω₁) − e₂)`, `cn 0 = dn 0 = 1`; the first
members off the poles, the others where they make sense. -/
@[montpellier "62, 68"]
theorem p68_cn_dn (h : IsLegendre L) :
    (∀ z, z + hω₁ L ∉ L.lattice →
      cn₁ L z ^ 2 = 1 - sn₁ L z ^ 2 ∧ dn₁ L z ^ 2 = 1 - k₁ L ^ 2 * sn₁ L z ^ 2 ∧
      cn₁ L z ^ 2 = -(1 / k₁ L ^ 2) * (℘[L] (z - hω₁ L) - e₃ L) ∧
      dn₁ L z ^ 2 = -(℘[L] (z - hω₁ L) - e₂ L)) ∧
    (∀ z ∉ L.lattice, cn₁ L z ^ 2 = (℘[L] z - e₂ L) / (℘[L] z - e₁ L) ∧
      dn₁ L z ^ 2 = (℘[L] z - e₃ L) / (℘[L] z - e₁ L)) ∧
    cn₁ L 0 = 1 ∧ dn₁ L 0 = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := p71_cn₁_dn₁ L
  have hk := h.k_sq
  have he : e₂ L - e₁ L = 1 := h
  have hk0 : k₁ L ≠ 0 := (triple L).ha.kAt_ne_zero
  refine ⟨fun z hz => ?_, h2, h3, h4⟩
  obtain ⟨h5, h6⟩ := h1 z hz
  have h7 := (p72_sn h).2.2.2.2.2.1 z fun h => hz ((triple L).ha.sub_mem_iff.1 h)
  rw [he, one_mul] at h5
  rw [hk] at h6
  refine ⟨h5, h6, ?_, ?_⟩
  · rw [h5, h7]
    field_simp
    linear_combination -hk
  · rw [h6, h7]
    field_simp
    linear_combination -he

/-- **Page 68**: `2ω₃` is not a period of `dn`. This concerns only the list beside (10), where the
page gives `2ω₃`, `4ω₁`, `4ω₂` as periods of `dn`; its table (10) has the right ones, `2ω₂`, `4ω₃`,
`4ω₁` (`p71_table`). -/
@[montpellier "62, 68"]
theorem p68_dn_list_fails (L : PeriodPair) : ¬ (dn₁ L).Periodic (2 * hω₃ L) := by
  intro h
  have h0 : dn₁ L 0 = 1 := (p71_cn₁_dn₁ L).2.2.2.1
  have h1 := h 0
  rw [(p71_table L 0).2.2.2.1, h0] at h1
  norm_num at h1

/-- About the transcription of p. 68, (10), not about the page. An earlier transcription had
« `cn(z + 2ω₂) = cn z` » and « `cn(z + 2ω₃) = −cn z` », with `ω₂` and `ω₃` exchanged; these two
lines fail for every lattice, at `z = 0`. On the facsimile the page has `cn(z + 2ω₂) = −cn z`,
`cn(z + 2ω₃) = cn z` and the periods `2ω₃`, `4ω₁`, `4ω₂` of `cn`, which are right (`p71_table`), as
in the table (7) of p. 71. -/
theorem p68_cn_table_fails (L : PeriodPair) :
    (¬ ∀ z, cn₁ L (z + 2 * hω₂ L) = cn₁ L z) ∧ ¬ ∀ z, cn₁ L (z + 2 * hω₃ L) = -cn₁ L z := by
  have h0 : cn₁ L 0 = 1 := (p71_cn₁_dn₁ L).2.2.1
  obtain ⟨-, -, h1, h2, -⟩ := (p71_table L 0).1
  constructor
  · intro h
    have := h 0
    rw [h1, h0] at this
    norm_num at this
  · intro h
    have := h 0
    rw [h2, h0] at this
    norm_num at this

/-- **Page 69, (11)–(13)**: the derivatives of `sn`, `cn`, `dn` off the poles, the three quadratic
relations, and the equations of `cn` and `dn`. -/
@[montpellier "62, 69"]
theorem p69_derivatives (h : IsLegendre L) {z : ℂ} (hz : z + hω₁ L ∉ L.lattice) :
    (HasDerivAt (sn₁ L) (cn₁ L z * dn₁ L z) z ∧ HasDerivAt (cn₁ L) (-sn₁ L z * dn₁ L z) z ∧
      HasDerivAt (dn₁ L) (-k₁ L ^ 2 * sn₁ L z * cn₁ L z) z) ∧
    (cn₁ L z ^ 2 + sn₁ L z ^ 2 = 1 ∧ dn₁ L z ^ 2 + k₁ L ^ 2 * sn₁ L z ^ 2 = 1 ∧
      dn₁ L z ^ 2 - k₁ L ^ 2 * cn₁ L z ^ 2 = 1 - k₁ L ^ 2) ∧
    deriv (cn₁ L) z ^ 2 = (1 - cn₁ L z ^ 2) * (1 - k₁ L ^ 2 + k₁ L ^ 2 * cn₁ L z ^ 2) ∧
      deriv (dn₁ L) z ^ 2 = (1 - dn₁ L z ^ 2) * (dn₁ L z ^ 2 - (1 - k₁ L ^ 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := p73_derivatives L hz
  obtain ⟨h4, h5, -⟩ := (p68_cn_dn h).1 z hz
  have he : e₂ L - e₁ L = 1 := h
  rw [he, neg_one_mul] at h2
  rw [h.k_sq] at h3
  have h6 : cn₁ L z ^ 2 + sn₁ L z ^ 2 = 1 := by rw [h4]; ring
  have h7 : dn₁ L z ^ 2 + k₁ L ^ 2 * sn₁ L z ^ 2 = 1 := by rw [h5]; ring
  obtain ⟨h8, h9, h10, -⟩ := Folder62Classical.p69_thirteen h1.deriv h2.deriv h3.deriv h6 h7
  exact ⟨⟨h1, h2, h3⟩, ⟨h6, h7, h10⟩, h8, h9⟩

/-- `ε = e^{η₁ω₂ − η₂ω₁}` is `i` when `(ω₁, ω₂)` is direct, by Legendre's relation. -/
theorem epsAt_eq_I (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    epsAt L (hω₁ L) (hω₂ L) (hω₃ L) = I := by
  have h1 := p62_legendre L h
  rw [(triple L).epsAt_eq, show weierstrassZeta L (hω₁ L) * hω₂ L -
    weierstrassZeta L (hω₂ L) * hω₁ L = π / 2 * I by
      rw [hω₁, hω₂]; linear_combination h1, exp_mul_I, ← ofReal_ofNat, ← ofReal_div,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `ε = −i` when `(ω₂, ω₁)` is direct. -/
theorem epsAt_eq_neg_I (L : PeriodPair) (h : 0 < (L.ω₁ / L.ω₂).im) :
    epsAt L (hω₁ L) (hω₂ L) (hω₃ L) = -I := by
  have T := triple L
  let L' : PeriodPair := swapPair L 1 1 (Or.inl rfl) one_ne_zero
  have hs : IsScaled 1 L L' := isScaled_swap (Or.inl rfl) one_ne_zero rfl rfl
  have h1 := p62_legendre L' (by simpa [L', swapPair] using h)
  have h2 := zeta_scale one_ne_zero hs (hω₁ L)
  have h3 := zeta_scale one_ne_zero hs (hω₂ L)
  rw [show L'.ω₁ = L.ω₂ from one_mul _, show L'.ω₂ = L.ω₁ from one_mul _] at h1
  simp only [one_mul, inv_one, hω₁, hω₂] at h2 h3
  rw [h2, h3] at h1
  rw [T.epsAt_eq, show weierstrassZeta L (hω₁ L) * hω₂ L -
    weierstrassZeta L (hω₂ L) * hω₁ L = -(π / 2 * I) by
      rw [hω₁, hω₂]; linear_combination -h1, exp_neg, exp_mul_I, ← ofReal_ofNat, ← ofReal_div,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **Page 71**, the residues at `ω₁` (« Si la disposition des vecteurs `ω₁`, `ω₂` est
directe »): `i/(k₁sn₁ω₂)` for `cn₁`, `−i/(k₁sn₁ω₃)` for `dn₁`. Their squares are `−1/(e₃ − e₁)`
and `−1/(e₂ − e₁)`, so they are `±i/√(e₃ − e₁)`, `±i/√(e₂ − e₁)`; the page's second members have
the root in the numerator (`p71_residue_fails`). -/
@[montpellier "62, 71"]
theorem p71_residues (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    Tendsto (fun z => (z - hω₁ L) * cn₁ L z) (𝓝[≠] hω₁ L)
        (𝓝 (I / (k₁ L * sn₁ L (hω₂ L)))) ∧
      Tendsto (fun z => (z - hω₁ L) * dn₁ L z) (𝓝[≠] hω₁ L)
        (𝓝 (-I / (k₁ L * sn₁ L (hω₃ L)))) ∧
      (I / (k₁ L * sn₁ L (hω₂ L))) ^ 2 = -1 / (e₃ L - e₁ L) ∧
      (-I / (k₁ L * sn₁ L (hω₃ L))) ^ 2 = -1 / (e₂ L - e₁ L) := by
  have T := triple L
  have h1 := T.resAt_eq
  have h2 := T.swap.resAt_eq
  rw [T.epsAt_swap, epsAt_eq_I L h] at h2
  rw [epsAt_eq_I L h] at h1
  have h3 := T.tendsto_cnAt
  have h4 := T.swap.tendsto_cnAt
  have h5 := T.resAt_sq
  have h6 := T.swap.resAt_sq
  rw [h1] at h3 h5
  rw [h2] at h4 h6
  exact ⟨h3, h4, h5, h6⟩

/-- **Page 71**, the residues at `ω₁` as written, « `±i√(e₃ − e₁)` » for `cn₁` and
« `±i√(e₂ − e₁)` » for `dn₁`, whose squares would be `−(e₃ − e₁)` and `−(e₂ − e₁)`: for each of the
two functions there is a direct lattice where the residue is neither of the two. The residues are
in `p71_residues`. -/
@[montpellier "62, 71"]
theorem p71_residue_fails :
    (∃ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im ∧ ∀ r : ℂ,
      Tendsto (fun z => (z - hω₁ L) * cn₁ L z) (𝓝[≠] hω₁ L) (𝓝 r) → r ^ 2 ≠ -(e₃ L - e₁ L)) ∧
    ∃ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im ∧ ∀ r : ℂ,
      Tendsto (fun z => (z - hω₁ L) * dn₁ L z) (𝓝[≠] hω₁ L) (𝓝 r) → r ^ 2 ≠ -(e₂ L - e₁ L) := by
  have hi : 0 < (I / 1).im := by simp
  have hi2 : 0 < (2 * I / 2).im := by simp
  let L : PeriodPair := directPair 1 I hi
  let L' : PeriodPair := directPair 2 (2 * I) hi2
  have hs : IsScaled 2 L L' := by
    intro x
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (m : ℂ) * 2 + n * (2 * I) = 2 * x := h
      change (m : ℂ) * 1 + n * I = x
      linear_combination h' / 2
    · have h' : (m : ℂ) * 1 + n * I = x := h
      change (m : ℂ) * 2 + n * (2 * I) = 2 * x
      linear_combination 2 * h'
  have T := triple L
  have w1 : hω₁ L' = 2 * hω₁ L := by
    rw [hω₁, hω₁, show L'.ω₁ = 2 from rfl, show L.ω₁ = 1 from rfl]; norm_num
  have w2 : hω₂ L' = 2 * hω₂ L := by
    rw [hω₂, hω₂, show L'.ω₂ = 2 * I from rfl, show L.ω₂ = I from rfl]; ring
  have w3 : hω₃ L' = 2 * hω₃ L := by
    have := (triple L').sum
    rw [w1, w2] at this
    linear_combination this - 2 * T.sum
  have p1 : e₁ L' = 2⁻¹ ^ 2 * e₁ L := by
    rw [e₁, w1, weierstrassP_scale two_ne_zero hs T.ha.notMem, e₁]
  have p2 : e₂ L' = 2⁻¹ ^ 2 * e₂ L := by
    rw [e₂, w2, weierstrassP_scale two_ne_zero hs T.hb.notMem, e₂]
  have p3 : e₃ L' = 2⁻¹ ^ 2 * e₃ L := by
    rw [e₃, w3, weierstrassP_scale two_ne_zero hs T.hc.notMem, e₃]
  -- if `−1/d = −d` and `−1/(d/4) = −d/4`, then `d² = 1` and `d² = 16`
  have num : ∀ d : ℂ, d ≠ 0 → -1 / d = -d → -1 / (2⁻¹ ^ 2 * d) = -(2⁻¹ ^ 2 * d) → False := by
    intro d hd h1 h2
    field_simp at h1 h2
    have h3 : (15 : ℂ) = 0 := by linear_combination -h2 + h1
    norm_num at h3
  have hne3 : e₃ L - e₁ L ≠ 0 := T.swap.e_ne
  have hne2 : e₂ L - e₁ L ≠ 0 := T.e_ne
  obtain ⟨a1, a2, a3, a4⟩ := p71_residues L hi
  obtain ⟨b1, b2, b3, b4⟩ := p71_residues L' hi2
  constructor
  · by_cases h : -1 / (e₃ L - e₁ L) = -(e₃ L - e₁ L)
    · refine ⟨L', hi2, fun r hr h0 => num _ hne3 h ?_⟩
      rw [tendsto_nhds_unique hr b1, b3, p1, p3, ← mul_sub] at h0
      exact h0
    · refine ⟨L, hi, fun r hr h0 => h ?_⟩
      rw [tendsto_nhds_unique hr a1, a3] at h0
      exact h0
  · by_cases h : -1 / (e₂ L - e₁ L) = -(e₂ L - e₁ L)
    · refine ⟨L', hi2, fun r hr h0 => num _ hne2 h ?_⟩
      rw [tendsto_nhds_unique hr b2, b4, p1, p2, ← mul_sub] at h0
      exact h0
    · refine ⟨L, hi, fun r hr h0 => h ?_⟩
      rw [tendsto_nhds_unique hr a2, a4] at h0
      exact h0

/-- **Page 68**: « à partir de la relation de définition de `cn z` », `cn'²ω₂ = −sn''ω₂`, and the
common value is `1 − k²`; in the normalised case `sn ω₂ = 1`, as in `p68_values` (for
`sn ω₂ = −1` the sign of the second member changes). The second member of the page has a
second derivative of `sn`; an earlier transcription had `sn'²ω₂`, which is `0`. -/
@[montpellier "62, 68"]
theorem p68_cn_deriv_sq (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) :
    deriv (cn₁ L) (hω₂ L) ^ 2 = -deriv (deriv (sn₁ L)) (hω₂ L) ∧
      deriv (cn₁ L) (hω₂ L) ^ 2 = 1 - k₁ L ^ 2 ∧ deriv (sn₁ L) (hω₂ L) = 0 := by
  have T := triple L
  have hb : hω₂ L + hω₁ L ∉ L.lattice := by rw [add_comm]; exact T.add_notMem
  obtain ⟨⟨d1, d2, d3⟩, ⟨-, q2, -⟩, -⟩ := p69_derivatives hL hb
  have hc : cn₁ L (hω₂ L) = 0 := by
    have h := T.cnAt_sq T.hb.notMem
    rw [sub_self, zero_div] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  have hev : deriv (sn₁ L) =ᶠ[𝓝 (hω₂ L)] fun z => cn₁ L z * dn₁ L z := by
    have ho : IsOpen {z | z + hω₁ L ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_add_const (hω₁ L))
    filter_upwards [ho.mem_nhds hb] with z hz using (p69_derivatives hL hz).1.1.deriv
  have d4 : HasDerivAt (fun z => cn₁ L z * dn₁ L z) _ (hω₂ L) := d2.mul d3
  rw [h1] at q2
  refine ⟨?_, ?_, by rw [d1.deriv, hc, zero_mul]⟩
  · rw [hev.deriv_eq, d4.deriv, d2.deriv, hc, h1]
    ring
  · rw [d2.deriv, h1]
    linear_combination q2

/-- **Pages 68–69**, poles and special values, in the normalised case with `sn ω₂ = 1` and
`(ω₁, ω₂)` direct: the residues at `ω₁` are `i/k` for `cn` and `i` for `dn`, opposite at `−ω₁`;
`cn'ω₂ = −dn ω₂`, `dn²ω₂ = 1 − k²`, `dn'ω₂ = 0`;
`cn ω₃ = −(i/k)cn'ω₂`, `cn'ω₃ = 0`; `dn'ω₃ = k cn ω₃ = −i cn'ω₂`. The expressions through `σ` are in
`Folder62JacobiComplements.p68_sigma_values`, the relation between `cn'²ω₂` and `sn''ω₂` in
`p68_cn_deriv_sq`. -/
@[montpellier "62, 68", montpellier "62, 69"]
theorem p68_values (hL : IsLegendre L) (h1 : sn₁ L (hω₂ L) = 1) (h : 0 < (L.ω₂ / L.ω₁).im) :
    (Tendsto (fun z => (z - hω₁ L) * cn₁ L z) (𝓝[≠] hω₁ L) (𝓝 (I / k₁ L)) ∧
      Tendsto (fun z => (z - hω₁ L) * dn₁ L z) (𝓝[≠] hω₁ L) (𝓝 I) ∧
      Tendsto (fun z => (z - -hω₁ L) * cn₁ L z) (𝓝[≠] (-hω₁ L)) (𝓝 (-(I / k₁ L))) ∧
      Tendsto (fun z => (z - -hω₁ L) * dn₁ L z) (𝓝[≠] (-hω₁ L)) (𝓝 (-I))) ∧
    (HasDerivAt (cn₁ L) (-dn₁ L (hω₂ L)) (hω₂ L) ∧ dn₁ L (hω₂ L) ^ 2 = 1 - k₁ L ^ 2 ∧
      HasDerivAt (dn₁ L) 0 (hω₂ L)) ∧
    (cn₁ L (hω₃ L) = I / k₁ L * dn₁ L (hω₂ L) ∧ HasDerivAt (cn₁ L) 0 (hω₃ L)) ∧
    HasDerivAt (dn₁ L) (k₁ L * cn₁ L (hω₃ L)) (hω₃ L) ∧
      k₁ L * cn₁ L (hω₃ L) = I * dn₁ L (hω₂ L) := by
  have T := triple L
  have hk0 : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  obtain ⟨-, -, -, h2⟩ := p67_values hL
  have h3 := (h2 h1).2.2.2
  obtain ⟨r1, r2, -, -⟩ := p71_residues L h
  rw [h1, mul_one] at r1
  rw [h3, show -I / (k₁ L * (-1 / k₁ L)) = I by field_simp] at r2
  have hb : hω₂ L + hω₁ L ∉ L.lattice := by rw [add_comm]; exact T.add_notMem
  have hc : hω₃ L + hω₁ L ∉ L.lattice := by rw [add_comm]; exact T.swap.add_notMem
  have hneg : ∀ {f : ℂ → ℂ} {r : ℂ}, (∀ z, f (-z) = f z) →
      Tendsto (fun z => (z - hω₁ L) * f z) (𝓝[≠] hω₁ L) (𝓝 r) →
      Tendsto (fun z => (z - -hω₁ L) * f z) (𝓝[≠] (-hω₁ L)) (𝓝 (-r)) := by
    intro f r hf hr
    have hm : Tendsto (fun z : ℂ => -z) (𝓝[≠] (-hω₁ L)) (𝓝[≠] hω₁ L) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_neg (G := ℂ)).tendsto (-hω₁ L)
        rw [neg_neg] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz hz'
        exact hz (by rw [Set.mem_singleton_iff] at hz' ⊢; rw [← hz', neg_neg])
    refine ((hr.comp hm).neg).congr fun z => ?_
    simp only [Function.comp_apply, hf]
    ring
  obtain ⟨⟨-, d2, d3⟩, -⟩ := p69_derivatives hL hb
  obtain ⟨⟨-, d5, d6⟩, -⟩ := p69_derivatives hL hc
  have cb : cn₁ L (hω₂ L) = 0 := by
    rw [cn₁, cnAt, T.hb.sigmaAt_eq_zero_iff.2 T.hb.add_self_mem, zero_div]
  have dc : dn₁ L (hω₃ L) = 0 := by
    rw [dn₁, cnAt, T.hc.sigmaAt_eq_zero_iff.2 T.hc.add_self_mem, zero_div]
  have hv : cn₁ L (hω₃ L) = I / k₁ L * dn₁ L (hω₂ L) := by
    have h4 := T.cnAt_add_left hb
    rw [show hω₂ L + hω₁ L = -hω₃ L by linear_combination T.sum, cnAt_neg T.ha T.hb,
      show snAt L (hω₁ L) (hω₂ L) = 1 from h1, div_one, T.resAt_eq,
      epsAt_eq_I L h, show snAt L (hω₁ L) (hω₂ L) = 1 from h1, mul_one] at h4
    exact h4
  rw [h1, neg_one_mul] at d2
  rw [cb, mul_zero] at d3
  rw [dc, mul_zero] at d5
  rw [h3, show -k₁ L ^ 2 * (-1 / k₁ L) * cn₁ L (hω₃ L) = k₁ L * cn₁ L (hω₃ L) by
    field_simp] at d6
  refine ⟨⟨r1, r2, hneg (cnAt_neg T.ha T.hb) r1, hneg (cnAt_neg T.ha T.hc) r2⟩, ⟨d2, ?_, d3⟩,
    ⟨hv, d5⟩, d6, ?_⟩
  · have := ((p68_cn_dn hL).1 _ hb).2.1
    rw [this, h1]; ring
  · rw [hv]; field_simp

end Normalised

end Pages

end Grothendieck.Folder62Jacobi
