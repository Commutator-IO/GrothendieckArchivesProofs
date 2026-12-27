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
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, page 65, 1°: formula (1) for the function `sn`

`sn z = (12℘(z − z₀) − (5 − k²))/(12℘(z − z₀) − (5k² − 1))`, where `℘` is that of the periods
`2ω₁`, `4ω₂` of `sn` (`Folder62Jacobi.snPair`), with the page's `e₁`, `e₂`, `e₃`, `℘z₀`, `℘'z₀`
(`p65_formula_one`). `Folder62Classical.p65_sn_first` has the algebra of the substitution.

The page chooses `℘` by its `eᵢ`, for a given `k`; here `sn` is that of a lattice with
`e₂ − e₁ = 1`, whose `k` is `k₁`, and the lattice of `℘` is found from it.

## References

* A. Grothendieck, folder 62, p. 65; transcription `transcripts/62/batch-04.fr.tex`; modernised
  reading `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62JacobiFirst

open Complex PeriodPair Filter Folder62Zeta Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair}

theorem mem_snPair_iff (z : ℂ) : z ∈ (snPair L).lattice ↔
    ∃ m n : ℤ, z = m * (2 * hω₁ L) + n * (4 * hω₂ L) := by
  rw [PeriodPair.mem_lattice]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [show (snPair L).ω₁ = L.ω₁ from rfl, show (snPair L).ω₂ = 2 * L.ω₂ from rfl, hω₁, hω₂,
    eq_comm]
  ring_nf

theorem snPair_le {z : ℂ} (h : z ∈ (snPair L).lattice) : z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_snPair_iff z).1 h
  exact (mem_lattice_iff L _).2 ⟨m, 2 * n, by push_cast; ring⟩

/-- The point `z₀ = ±ω₂` where `sn z₀ = 1`. -/
structure IsBase (L : PeriodPair) (z₀ : ℂ) : Prop where
  /-- `z₀ = ±ω₂`. -/
  eq : z₀ = hω₂ L ∨ z₀ = -hω₂ L
  /-- `sn z₀ = 1`. -/
  sn : sn₁ L z₀ = 1

theorem exists_isBase (h : IsLegendre L) : ∃ z₀, IsBase L z₀ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((p67_values h).1.trans (one_pow 2).symm) with h1 | h1
  · exact ⟨_, Or.inl rfl, h1⟩
  · exact ⟨-hω₂ L, Or.inr rfl, by rw [(p70_table L _).2.2.2.2.2.1, h1, neg_neg]⟩

theorem IsBase.sub_mem_iff {z₀ : ℂ} (h0 : IsBase L z₀) {w : ℂ} :
    w - hω₂ L ∈ L.lattice ↔ w - z₀ ∈ L.lattice := by
  rcases h0.eq with rfl | rfl
  · rfl
  · rw [sub_neg_eq_add]
    exact (triple L).hb.sub_mem_iff

theorem IsBase.notMem {z₀ : ℂ} (h0 : IsBase L z₀) : z₀ ∉ L.lattice := by
  rcases h0.eq with rfl | rfl
  exacts [(triple L).hb.notMem, (triple L).hb.neg.notMem]

/-- `sn(z + z₀) = cn z/dn z`, off the poles. -/
theorem IsBase.sn_add {z₀ : ℂ} (h0 : IsBase L z₀) {z : ℂ} (hz : z + hω₁ L ∉ L.lattice) :
    sn₁ L (z + z₀) = cn₁ L z / dn₁ L z := by
  have T := triple L
  have h1 : sn₁ L (z + hω₂ L) = sn₁ L (hω₂ L) * (cn₁ L z / dn₁ L z) := T.snAt_add hz
  obtain ⟨h2, h3⟩ := h0
  rcases h2 with rfl | rfl
  · rw [h1, h3, one_mul]
  · have h4 := (p70_table L (z + -hω₂ L)).2.1
    rw [show z + -hω₂ L + 2 * hω₂ L = z + hω₂ L by ring, h1] at h4
    rw [(p70_table L _).2.2.2.2.2.1] at h3
    linear_combination h4 + cn₁ L z / dn₁ L z * h3

/-- `σw = σ₁w` only at the points `z₀ + 2mω₁ + 4nω₂`. -/
theorem IsBase.mem_of_eq {z₀ : ℂ} (h0 : IsBase L z₀) (hL : IsLegendre L) {w : ℂ}
    (h : weierstrassSigma L w = sigmaAt L (hω₁ L) w) : w - z₀ ∈ (snPair L).lattice := by
  have T := triple L
  have ht : sigmaAt L (hω₁ L) w ≠ 0 := by
    intro ht
    rw [ht] at h
    have h1 := (weierstrassSigma_eq_zero_iff L).1 h
    have h2 := sub_mem (T.ha.sigmaAt_eq_zero_iff.1 ht) h1
    rw [add_sub_cancel_left] at h2
    exact T.ha.notMem h2
  have hs : sn₁ L w = 1 := by rw [sn₁, snAt, h, div_self ht]
  have hw : w ∉ L.lattice := fun h1 => by
    rw [(weierstrassSigma_eq_zero_iff L).2 h1] at h
    exact ht h.symm
  have h2 := T.ha.snAt_sq hw
  rw [show snAt L (hω₁ L) w = 1 from hs, one_pow] at h2
  have h3 : ℘[L] w = ℘[L] (hω₂ L) := by
    have h4 : ℘[L] w - ℘[L] (hω₁ L) = 1 := by
      rw [eq_comm, one_div] at h2; exact inv_eq_one.1 h2
    have h5 : ℘[L] (hω₂ L) - ℘[L] (hω₁ L) = 1 := hL
    linear_combination h4 - h5
  have h4 := h0.sub_mem_iff.1
    ((Folder62JacobiComplements.IsHalf.weierstrassP_eq_iff T.hb hw).1 h3)
  obtain ⟨m, n, h5⟩ := (mem_lattice_iff L _).1 h4
  have h6 := T.snAt_add_period m n z₀
  rw [← h5, add_sub_cancel, show snAt L (hω₁ L) w = 1 from hs,
    show snAt L (hω₁ L) z₀ = 1 from h0.sn, mul_one] at h6
  obtain ⟨k, rfl⟩ := Folder62JacobiComplements.even_of_neg_one_zpow h6.symm
  exact (mem_snPair_iff _).2 ⟨m, k, by rw [h5]; push_cast; ring⟩

/-- The solution `P` of `sn(z + z₀) = (12P − (5 − k²))/(12P − (5k² − 1))`, written with `σ`, `σ₁`
so that it is defined at the poles of `sn`. -/
noncomputable def pInv (L : PeriodPair) (z₀ z : ℂ) : ℂ :=
  ((5 * k₁ L ^ 2 - 1) * weierstrassSigma L (z + z₀) -
      (5 - k₁ L ^ 2) * sigmaAt L (hω₁ L) (z + z₀)) /
    (12 * (weierstrassSigma L (z + z₀) - sigmaAt L (hω₁ L) (z + z₀)))

theorem pInv_of_ne {z₀ z : ℂ} (h : sigmaAt L (hω₁ L) (z + z₀) ≠ 0) :
    pInv L z₀ z = ((5 * k₁ L ^ 2 - 1) * sn₁ L (z + z₀) - (5 - k₁ L ^ 2)) /
      (12 * (sn₁ L (z + z₀) - 1)) := by
  rw [pInv, sn₁, snAt, ← mul_div_mul_right _ _ (inv_ne_zero h)]
  congr 1 <;> field_simp

theorem pInv_scale {z₀ z z' F : ℂ} (hF : F ≠ 0)
    (h1 : weierstrassSigma L (z' + z₀) = F * weierstrassSigma L (z + z₀))
    (h2 : sigmaAt L (hω₁ L) (z' + z₀) = F * sigmaAt L (hω₁ L) (z + z₀)) :
    pInv L z₀ z' = pInv L z₀ z := by
  rw [pInv, pInv, h1, h2, show (5 * k₁ L ^ 2 - 1) * (F * weierstrassSigma L (z + z₀)) -
      (5 - k₁ L ^ 2) * (F * sigmaAt L (hω₁ L) (z + z₀)) = F * ((5 * k₁ L ^ 2 - 1) *
        weierstrassSigma L (z + z₀) - (5 - k₁ L ^ 2) * sigmaAt L (hω₁ L) (z + z₀)) by ring,
    show 12 * (F * weierstrassSigma L (z + z₀) - F * sigmaAt L (hω₁ L) (z + z₀)) =
      F * (12 * (weierstrassSigma L (z + z₀) - sigmaAt L (hω₁ L) (z + z₀))) by ring,
    mul_div_mul_left _ _ hF]

theorem periodic_pInv (z₀ : ℂ) : (pInv L z₀).Periodic (snPair L).ω₁ ∧
    (pInv L z₀).Periodic (snPair L).ω₂ := by
  have T := triple L
  constructor
  · intro z
    have e : z + (snPair L).ω₁ + z₀ = z + z₀ + 2 * hω₁ L := by
      rw [show (snPair L).ω₁ = L.ω₁ from rfl, hω₁]; ring
    refine pInv_scale (F := -exp (2 * weierstrassZeta L (hω₁ L) * (z + z₀ + hω₁ L)))
      (neg_ne_zero.2 (Complex.exp_ne_zero _)) ?_ ?_
    · rw [e]; exact T.ha.sigma_add _
    · rw [e]; exact T.ha.sigmaAt_add_two _
  · intro z
    have e : z + (snPair L).ω₂ + z₀ = z + z₀ + 2 * hω₂ L + 2 * hω₂ L := by
      rw [show (snPair L).ω₂ = 2 * L.ω₂ from rfl, hω₂]; ring
    have T' : IsTriple L (hω₂ L) (hω₁ L) (hω₃ L) := T.rot.swap
    refine pInv_scale (F := exp (2 * weierstrassZeta L (hω₂ L) * (z + z₀ + 2 * hω₂ L + hω₂ L)) *
      exp (2 * weierstrassZeta L (hω₂ L) * (z + z₀ + hω₂ L)))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) ?_ ?_
    · rw [e, T.hb.sigma_add, T.hb.sigma_add]; ring
    · rw [e, T'.sigmaAt_add_two, T'.sigmaAt_add_two]; ring

/-- `P(z) − 1/z² → 0` at `0`. -/
theorem IsBase.tendsto_pInv {z₀ : ℂ} (h0 : IsBase L z₀) (hL : IsLegendre L) :
    Tendsto (fun z => pInv L z₀ z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have T := triple L
  have hk1 : k₁ L ^ 2 ≠ 1 := fun h => T.rot.e_ne (by
    have h1 := hL.k_sq
    have h2 : e₂ L - e₁ L = 1 := hL
    change e₃ L - e₂ L = 0
    linear_combination h1 - h2 + h)
  have d0 := T.ha.zero_mem_domain
  have cs : ContinuousAt (sn₁ L) 0 := (T.ha.differentiableAt_snAt d0).continuousAt
  have cc : ContinuousAt (cn₁ L) 0 := (T.ha.differentiableAt_cnAt _ d0).continuousAt
  have cd : ContinuousAt (dn₁ L) 0 := (T.ha.differentiableAt_cnAt _ d0).continuousAt
  have s0 : sn₁ L 0 = 0 := snAt_zero _
  have c0 : cn₁ L 0 = 1 := cnAt_zero T.ha T.hb
  have n0 : dn₁ L 0 = 1 := cnAt_zero T.ha T.hc
  set G : ℂ → ℂ := fun z => L.weierstrassPExcept 0 z + ((1 + k₁ L ^ 2) / 3 +
    (5 * k₁ L ^ 2 - 1) / 12 - k₁ L ^ 2 / 2 + (-(1 + k₁ L ^ 2) + k₁ L ^ 2 * sn₁ L z ^ 2) /
      (2 * (cn₁ L z * dn₁ L z + 1))) with hG
  have hG0 : G 0 = 0 := by
    have := weierstrassPExcept_zero_eq L (z := 0)
    rw [L.weierstrassP_zero] at this
    simp only [hG]
    rw [this, s0, c0, n0]
    ring
  have hGc : ContinuousAt G 0 := by
    have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
    have h2 : ContinuousAt (fun z => (-(1 + k₁ L ^ 2) + k₁ L ^ 2 * sn₁ L z ^ 2) /
        (2 * (cn₁ L z * dn₁ L z + 1))) 0 :=
      (continuousAt_const.add (continuousAt_const.mul (cs.pow 2))).div
        (continuousAt_const.mul ((cc.mul cd).add continuousAt_const)) (by
          rw [c0, n0]; norm_num)
    exact h1.add (continuousAt_const.add h2)
  have hlim : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := hGc.tendsto
    rw [hG0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have e1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with u hu hu0 hl using hu ⟨hl, hu0⟩
  have ct : ContinuousAt (fun z => sigmaAt L (hω₁ L) (z + z₀)) 0 :=
    ((differentiable_sigmaAt (L := L) (hω₁ L)).continuous.comp
      (continuous_id.add continuous_const)).continuousAt
  have e2 := nhdsWithin_le_nhds (s := {0}ᶜ) (ct.eventually_ne (y := 0) (by
    rw [zero_add]
    intro h
    have h1 := h0.sn
    rw [sn₁, snAt, h, div_zero] at h1
    exact zero_ne_one h1))
  have e3 := nhdsWithin_le_nhds (s := {0}ᶜ) (T.ha.isOpen_domain.mem_nhds d0)
  have ccd : ContinuousAt (fun z => cn₁ L z * dn₁ L z + 1) 0 := (cc.mul cd).add continuousAt_const
  have e4 := nhdsWithin_le_nhds (s := {0}ᶜ) (ccd.eventually_ne
    (y := 0) (by rw [c0, n0]; norm_num))
  have e5 := nhdsWithin_le_nhds (s := {0}ᶜ) (cd.eventually_ne (y := 0) (by
    rw [n0]; exact one_ne_zero))
  filter_upwards [e1, e2, e3, e4, e5] with z h1 h2 h3 h4 h5
  have q0 := T.ha.snAt_sq h1
  obtain ⟨q1, q2, -⟩ := (p68_cn_dn hL).1 z h3
  have q3 := (p72_sn hL).1.2.1
  have hs : sn₁ L z ≠ 0 := div_ne_zero (weierstrassSigma_ne_zero L h1)
    fun h => h3 (T.ha.sigmaAt_eq_zero_iff.1 h)
  have q4 : ℘[L] z = -(1 + k₁ L ^ 2) / 3 + 1 / sn₁ L z ^ 2 := by
    rw [show sn₁ L z = snAt L (hω₁ L) z from rfl, q0, one_div_one_div, ← q3, e₁]; ring
  have hcd : cn₁ L z - dn₁ L z ≠ 0 := by
    intro h
    have : (1 - k₁ L ^ 2) * sn₁ L z ^ 2 = 0 := by
      linear_combination q1 - q2 - (cn₁ L z + dn₁ L z) * h
    exact (mul_ne_zero (sub_ne_zero.2 hk1.symm) (pow_ne_zero 2 hs)) this
  simp only [hG]
  rw [weierstrassPExcept_zero_eq, pInv_of_ne h2, h0.sn_add h3, q4]
  have h4' : cn₁ L z * dn₁ L z + 1 ≠ 0 := h4
  have hcd' : cn₁ L z / dn₁ L z - 1 ≠ 0 := by
    rw [div_sub_one h5]; exact div_ne_zero hcd h5
  have r1 : ((5 * k₁ L ^ 2 - 1) * (cn₁ L z / dn₁ L z) - (5 - k₁ L ^ 2)) /
      (12 * (cn₁ L z / dn₁ L z - 1)) = (5 * k₁ L ^ 2 - 1) / 12 +
        (dn₁ L z ^ 2 + cn₁ L z * dn₁ L z) / (2 * sn₁ L z ^ 2) := by
    rw [div_sub_one h5, div_add_div _ _ (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)),
      div_eq_div_iff (mul_ne_zero (by norm_num) (div_ne_zero hcd h5))
        (mul_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)))]
    field_simp
    linear_combination 12 * dn₁ L z * (q2 - q1)
  have r2 : (-(1 + k₁ L ^ 2) + k₁ L ^ 2 * sn₁ L z ^ 2) / (2 * (cn₁ L z * dn₁ L z + 1)) =
      (cn₁ L z * dn₁ L z - 1) / (2 * sn₁ L z ^ 2) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero h4') (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs))]
    linear_combination -2 * dn₁ L z ^ 2 * q1 - 2 * (1 - sn₁ L z ^ 2) * q2
  rw [r1, r2, q2]
  field_simp
  ring

/-- `P` is the `℘` of the periods `2ω₁`, `4ω₂`, by the intrinsic definition of `℘` (p. 61). -/
theorem IsBase.pInv_eq {z₀ : ℂ} (h0 : IsBase L z₀) (hL : IsLegendre L) :
    ∀ z ∉ (snPair L).lattice, pInv L z₀ z = ℘[snPair L] z := by
  refine Folder62Classical.p61_unique (snPair L) (periodic_pInv z₀).1 (periodic_pInv z₀).2
    (fun z hz => ?_) (h0.tendsto_pInv hL)
  have h1 : weierstrassSigma L (z + z₀) - sigmaAt L (hω₁ L) (z + z₀) ≠ 0 := fun h =>
    hz (by simpa using h0.mem_of_eq hL (sub_eq_zero.1 h))
  have d1 : DifferentiableAt ℂ (fun z => weierstrassSigma L (z + z₀)) z :=
    ((differentiable_weierstrassSigma L).comp (differentiable_id.add_const z₀)) z
  have d2 : DifferentiableAt ℂ (fun z => sigmaAt L (hω₁ L) (z + z₀)) z :=
    ((differentiable_sigmaAt (L := L) (hω₁ L)).comp (differentiable_id.add_const z₀)) z
  exact ((d1.const_mul _).sub (d2.const_mul _)).div ((d1.sub d2).const_mul _)
    (mul_ne_zero (by norm_num) h1)

/-- **Page 65, (1)**, for the function `sn`: with `k = k₁`, for a lattice with `e₂ − e₁ = 1`, there
is `z₀ = ±ω₂` such that, `℘` being that of the periods `2ω₁`, `4ω₂` of `sn`,
`sn z = (12℘(z − z₀) − (5 − k²))/(12℘(z − z₀) − (5k² − 1))` for `z − z₀` not a period of `℘` (at
`z₀`, where `sn = 1`, the right side is `∞/∞`), with `℘z₀ = (5 − k²)/12`,
`℘'z₀ = −(1 − k²)/2`, and the page's three values `(1 + k²)/6`, `−(k² + 6k + 1)/12`,
`−(k² − 6k + 1)/12` of `℘` at the half-periods `2ω₂`, `ω₁`, `−ω₁ − 2ω₂` (the page's `e₁`, `e₂`,
`e₃`). At the poles of `sn` the denominator vanishes. The page starts from `k`, see `p72_sn`. -/
@[montpellier "62, 65"]
theorem p65_formula_one (hL : IsLegendre L) : ∃ z₀, (z₀ = hω₂ L ∨ z₀ = -hω₂ L) ∧
    (∀ z, z - z₀ ∉ (snPair L).lattice →
      sn₁ L z = (12 * ℘[snPair L] (z - z₀) - (5 - k₁ L ^ 2)) /
        (12 * ℘[snPair L] (z - z₀) - (5 * k₁ L ^ 2 - 1))) ∧
    ℘[snPair L] z₀ = (5 - k₁ L ^ 2) / 12 ∧ ℘'[snPair L] z₀ = -(1 - k₁ L ^ 2) / 2 ∧
    e₂ (snPair L) = 1 / 6 * (1 + k₁ L ^ 2) ∧
    e₁ (snPair L) = -(1 / 12) * (k₁ L ^ 2 + 6 * k₁ L + 1) ∧
    e₃ (snPair L) = -(1 / 12) * (k₁ L ^ 2 - 6 * k₁ L + 1) := by
  have T := triple L
  have T' := triple (snPair L)
  have hk : k₁ L ≠ 0 := T.ha.kAt_ne_zero
  have hk2 : k₁ L ^ 2 - 1 ≠ 0 := fun h => T.rot.e_ne (by
    have h1 := hL.k_sq
    have h2 : e₂ L - e₁ L = 1 := hL
    change e₃ L - e₂ L = 0
    linear_combination h1 - h2 + h)
  have hk3 : k₁ L - 1 ≠ 0 := fun h => hk2 (by linear_combination (k₁ L + 1) * h)
  have hk4 : k₁ L + 1 ≠ 0 := fun h => hk2 (by linear_combination (k₁ L - 1) * h)
  obtain ⟨z₀, h0⟩ := exists_isBase hL
  have hP := h0.pInv_eq hL
  have hz₀ : z₀ ∉ (snPair L).lattice := fun h => h0.notMem (snPair_le h)
  have ht : ∀ w, sn₁ L w ≠ 0 → sigmaAt L (hω₁ L) w ≠ 0 := fun w h h' => h (by
    rw [sn₁, snAt, h', div_zero])
  have w1 : hω₁ (snPair L) = hω₁ L := rfl
  have w2 : hω₂ (snPair L) = 2 * hω₂ L := by
    rw [hω₂, hω₂, show (snPair L).ω₂ = 2 * L.ω₂ from rfl]; ring
  have w3 : hω₃ (snPair L) = -(hω₁ L + 2 * hω₂ L) := by
    linear_combination T'.sum - w1 - w2
  -- `2z₀ = 2nω₂` with `n = ±1`
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℤ, z₀ + z₀ = 2 * (0 : ℤ) * hω₁ L + 2 * n * hω₂ L ∧
      (-1 : ℂ) ^ n = -1 := by
    rcases h0.eq with h | h
    · exact ⟨1, by rw [h]; push_cast; ring, by norm_num⟩
    · exact ⟨-1, by rw [h]; push_cast; ring, by norm_num⟩
  have hmem : z₀ + z₀ ∈ L.lattice := (mem_lattice_iff L _).2 ⟨0, n, hn⟩
  have s2 : sn₁ L (z₀ + z₀) = 0 := by
    rw [sn₁, snAt, (weierstrassSigma_eq_zero_iff L).2 hmem, zero_div]
  have t2 : sigmaAt L (hω₁ L) (z₀ + z₀) ≠ 0 := fun h => T.ha.notMem (by
    have := sub_mem (T.ha.sigmaAt_eq_zero_iff.1 h) hmem
    rwa [add_sub_cancel_left] at this)
  have v1 : sn₁ L (hω₁ L + z₀) = 1 / k₁ L := by
    have := T.ha.snAt_add_self z₀
    rw [show snAt L (hω₁ L) z₀ = 1 from h0.sn, mul_one, add_comm] at this
    exact this
  have v2 : sn₁ L (2 * hω₂ L + z₀) = -1 := by
    rw [add_comm, (p70_table L _).2.1, h0.sn]
  have v3 : sn₁ L (hω₁ L + 2 * hω₂ L + z₀) = -(1 / k₁ L) := by
    rw [show hω₁ L + 2 * hω₂ L + z₀ = hω₁ L + z₀ + 2 * hω₂ L by ring, (p70_table L _).2.1, v1]
  refine ⟨z₀, h0.eq, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : weierstrassSigma L z - sigmaAt L (hω₁ L) z ≠ 0 := fun h =>
      hz (h0.mem_of_eq hL (sub_eq_zero.1 h))
    have e1 : 12 * pInv L z₀ (z - z₀) - (5 - k₁ L ^ 2) =
        6 * (k₁ L ^ 2 - 1) * weierstrassSigma L z /
          (weierstrassSigma L z - sigmaAt L (hω₁ L) z) := by
      rw [pInv, sub_add_cancel]
      field_simp
      ring
    have e2 : 12 * pInv L z₀ (z - z₀) - (5 * k₁ L ^ 2 - 1) =
        6 * (k₁ L ^ 2 - 1) * sigmaAt L (hω₁ L) z /
          (weierstrassSigma L z - sigmaAt L (hω₁ L) z) := by
      rw [pInv, sub_add_cancel]
      field_simp
      ring
    rw [← hP _ hz, e1, e2, div_div_div_cancel_right₀ h1,
      mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hk2), sn₁, snAt]
  · rw [← hP _ hz₀, pInv_of_ne t2, s2]
    ring
  · -- derive `P = b/12 + (b − a)/(12(sn(z + z₀) − 1))` at `z₀`
    have ct : ContinuousAt (fun z => sigmaAt L (hω₁ L) (z + z₀)) z₀ :=
      ((differentiable_sigmaAt (L := L) (hω₁ L)).continuous.comp
        (continuous_id.add continuous_const)).continuousAt
    have h1 : ℘[snPair L] =ᶠ[𝓝 z₀] fun z =>
        ((5 * k₁ L ^ 2 - 1) * sn₁ L (z + z₀) - (5 - k₁ L ^ 2)) /
          (12 * (sn₁ L (z + z₀) - 1)) := by
      filter_upwards [(snPair L).isClosed_lattice.isOpen_compl.mem_nhds hz₀,
        ct.eventually_ne t2] with z h1 h2
      rw [← hP z h1, pInv_of_ne h2]
    have d0 : HasDerivAt (sn₁ L) (-1) (z₀ + z₀) := by
      have := (p70_zeros_poles L).2.2.2.2 0 n
      rwa [← hn, hn1] at this
    have d1 : HasDerivAt (fun z => sn₁ L (z + z₀)) (-1) z₀ := d0.comp_add_const z₀ z₀
    have h2 := (Folder62Classical.hasDerivAt_weierstrassP (snPair L) hz₀).unique
      ((((d1.const_mul (5 * k₁ L ^ 2 - 1)).sub_const (5 - k₁ L ^ 2)).div
        ((d1.sub_const 1).const_mul 12) (by rw [s2]; norm_num)).congr_of_eventuallyEq h1)
    rw [h2, s2]
    ring
  · have h1 := hP _ T'.hb.notMem
    rw [w2, pInv_of_ne (ht _ (by rw [v2]; norm_num)), v2, ← w2] at h1
    rw [e₂, ← h1]
    ring
  · have h1 := hP _ T'.ha.notMem
    rw [w1, pInv_of_ne (ht _ (by rw [v1]; exact one_div_ne_zero hk)), v1, ← w1] at h1
    rw [e₁, ← h1]
    have : 1 - k₁ L ≠ 0 := fun h => hk3 (by linear_combination -h)
    field_simp
    ring
  · have hc := T'.hc.notMem
    have h1 := hP (hω₁ L + 2 * hω₂ L) fun h => hc (by rw [w3]; exact neg_mem h)
    rw [pInv_of_ne (ht _ (by rw [v3]; exact neg_ne_zero.2 (one_div_ne_zero hk))), v3] at h1
    rw [e₃, w3, PeriodPair.weierstrassP_neg, ← h1]
    have : -1 - k₁ L ≠ 0 := fun h => hk4 (by linear_combination -h)
    field_simp
    ring

end Grothendieck.Folder62JacobiFirst
