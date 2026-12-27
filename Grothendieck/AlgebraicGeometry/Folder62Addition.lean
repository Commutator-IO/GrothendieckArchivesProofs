/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 64, 82 and 83: the addition formulas of `ζ` and `℘`

From `℘u − ℘v = −σ(u + v)σ(u − v)/(σ²u σ²v)` (`Folder62Jacobi.p64_p_sub`), by the page's own
route: the logarithmic derivatives in `u` and `v` give (19), their half-sum (20); the case `u = v`
is (20 bis); deriving (20) in `u` gives (21), and (20 bis) gives (21 bis).

## Main results

* `p82_log_derivatives`: (19).
* `p64_zeta_add`: `ζ(u + v) = ζu + ζv + ½(℘'u − ℘'v)/(℘u − ℘v)`, (20).
* `p82_zeta_two_mul`: `ζ(2u) − 2ζu = ½℘''u/℘'u`, (20 bis).
* `p64_p_add`: `℘(u + v) + ℘u + ℘v = ¼((℘'u − ℘'v)/(℘u − ℘v))² = (ζ(u + v) − ζu − ζv)²`, (21).
* `p83_p_two_mul`: `℘(2u) + 2℘u = ¼(℘''u/℘'u)²`, (21 bis).
* `p83_p_two_mul_sum`: `4℘(2u) = ℘u + Σ ℘(u + ωᵢ)`, (22).

The conditions under which the two members make sense, which the pages leave out, are written:
`u`, `v`, `u + v`, `u − v` are not periods.

## References

* A. Grothendieck, folder 62, pp. 64, 82, 83; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Addition

open Complex PeriodPair Filter Folder62Zeta Folder62Jacobi
open scoped Real Topology

variable (L : PeriodPair)

theorem weierstrassP_ne {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (ha : u + v ∉ L.lattice) (hs : u - v ∉ L.lattice) : ℘[L] u - ℘[L] v ≠ 0 := by
  rw [weierstrassP_sub hu hv]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (weierstrassSigma_ne_zero L ha)
    (weierstrassSigma_ne_zero L hs))) (mul_ne_zero (pow_ne_zero 2 (weierstrassSigma_ne_zero L hu))
      (pow_ne_zero 2 (weierstrassSigma_ne_zero L hv)))

/-- (19), first line: the logarithmic derivative of `℘u − ℘v` in `u`. -/
theorem logDeriv_left {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (ha : u + v ∉ L.lattice) (hs : u - v ∉ L.lattice) :
    ℘'[L] u / (℘[L] u - ℘[L] v) =
      weierstrassZeta L (u + v) + weierstrassZeta L (u - v) - 2 * weierstrassZeta L u := by
  have s1 := weierstrassSigma_ne_zero L ha
  have s2 := weierstrassSigma_ne_zero L hs
  have s3 := weierstrassSigma_ne_zero L hu
  have s4 := weierstrassSigma_ne_zero L hv
  have d1 : HasDerivAt (fun u => weierstrassSigma L (u + v)) _ u :=
    (hasDerivAt_weierstrassSigma L ha).comp_add_const u v
  have d2 : HasDerivAt (fun u => weierstrassSigma L (u - v)) _ u :=
    (hasDerivAt_weierstrassSigma L hs).comp_sub_const u v
  have d3 := hasDerivAt_weierstrassSigma L hu
  have h1 : (fun u => (℘[L] u - ℘[L] v) * weierstrassSigma L u ^ 2) =ᶠ[𝓝 u]
      fun u => -(weierstrassSigma L (u + v) * weierstrassSigma L (u - v)) /
        weierstrassSigma L v ^ 2 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with w hw
    have := weierstrassSigma_ne_zero L hw
    rw [weierstrassP_sub hw hv]
    field_simp
  have d4 := (((Folder62Classical.hasDerivAt_weierstrassP L hu).sub_const (℘[L] v)).mul
    (d3.pow 2)).unique (((d1.mul d2).neg.div_const (weierstrassSigma L v ^ 2)).congr_of_eventuallyEq
      h1)
  have h2 := h1.eq_of_nhds
  have h3 := weierstrassP_ne L hu hv ha hs
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply] at d4
  rw [div_eq_iff h3]
  apply mul_right_cancel₀ (pow_ne_zero 2 s3)
  linear_combination d4 + (-weierstrassZeta L (u + v) - weierstrassZeta L (u - v)) * h2

/-- **Page 82, (19)**: `℘'u/(℘u − ℘v) = ζ(u + v) + ζ(u − v) − 2ζu` and
`−℘'v/(℘u − ℘v) = ζ(u + v) − ζ(u − v) − 2ζv`, for `u`, `v`, `u + v`, `u − v` not periods. -/
@[montpellier "62, 82"]
theorem p82_log_derivatives {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (ha : u + v ∉ L.lattice) (hs : u - v ∉ L.lattice) :
    ℘'[L] u / (℘[L] u - ℘[L] v) =
        weierstrassZeta L (u + v) + weierstrassZeta L (u - v) - 2 * weierstrassZeta L u ∧
      -℘'[L] v / (℘[L] u - ℘[L] v) =
        weierstrassZeta L (u + v) - weierstrassZeta L (u - v) - 2 * weierstrassZeta L v := by
  refine ⟨logDeriv_left L hu hv ha hs, ?_⟩
  have h := logDeriv_left L hv hu (by rwa [add_comm]) fun h => hs (by simpa using neg_mem h)
  rw [show v - u = -(u - v) by ring, weierstrassZeta_neg, add_comm v u] at h
  rw [← neg_sub (℘[L] v), neg_div_neg_eq, h]
  ring

/-- **Page 64** (« Formules d'addition ») and **page 82, (20)**:
`ζ(u + v) = ζu + ζv + ½(℘'u − ℘'v)/(℘u − ℘v)`, for `u`, `v`, `u + v`, `u − v` not periods. -/
@[montpellier "62, 64", montpellier "62, 82"]
theorem p64_zeta_add {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (ha : u + v ∉ L.lattice) (hs : u - v ∉ L.lattice) :
    weierstrassZeta L (u + v) = weierstrassZeta L u + weierstrassZeta L v +
      1 / 2 * ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) := by
  obtain ⟨h1, h2⟩ := p82_log_derivatives L hu hv ha hs
  rw [sub_div, sub_eq_add_neg, ← neg_div, h1, h2]
  ring

theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  rw [← Folder62Classical.p61_second_derivative L hz]
  exact (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt

/-- **Page 64** (« Formules d'addition ») and **page 83, (21)**:
`℘(u + v) + ℘u + ℘v = ¼((℘'u − ℘'v)/(℘u − ℘v))² = (ζ(u + v) − ζu − ζv)²`, for `u`, `v`, `u + v`,
`u − v` not periods. The proof derives (20) in `u` and replaces `℘''` by `6℘² − g₂/2`, as on
p. 83. -/
@[montpellier "62, 64", montpellier "62, 83"]
theorem p64_p_add {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (ha : u + v ∉ L.lattice) (hs : u - v ∉ L.lattice) :
    ℘[L] (u + v) + ℘[L] u + ℘[L] v =
        1 / 4 * ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 ∧
      ℘[L] (u + v) + ℘[L] u + ℘[L] v =
        (weierstrassZeta L (u + v) - weierstrassZeta L u - weierstrassZeta L v) ^ 2 := by
  have h3 := weierstrassP_ne L hu hv ha hs
  have key : ℘[L] (u + v) + ℘[L] u + ℘[L] v =
      1 / 4 * ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 := by
    have hopen := L.isClosed_lattice.isOpen_compl
    have e1 : ∀ᶠ w in 𝓝 u, w + v ∉ L.lattice :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds ha)
    have e2 : ∀ᶠ w in 𝓝 u, w - v ∉ L.lattice :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hs)
    have h1 : (fun w => weierstrassZeta L (w + v)) =ᶠ[𝓝 u] fun w => weierstrassZeta L w +
        weierstrassZeta L v + 1 / 2 * ((℘'[L] w - ℘'[L] v) / (℘[L] w - ℘[L] v)) := by
      filter_upwards [hopen.mem_nhds hu, e1, e2] with w hw hw1 hw2
      exact p64_zeta_add L hw hv hw1 hw2
    have d1 : HasDerivAt (fun w => weierstrassZeta L (w + v)) (-℘[L] (u + v)) u :=
      (hasDerivAt_weierstrassZeta L ha).comp_add_const u v
    have d2 := ((hasDerivAt_weierstrassZeta L hu).add_const (weierstrassZeta L v)).add
      ((((hasDerivAt_derivWeierstrassP L hu).sub_const (℘'[L] v)).div
        ((Folder62Classical.hasDerivAt_weierstrassP L hu).sub_const (℘[L] v)) h3).const_mul (1 / 2))
    have h4 := d1.unique (d2.congr_of_eventuallyEq h1)
    have q1 := L.derivWeierstrassP_sq u hu
    have q2 := L.derivWeierstrassP_sq v hv
    rw [show ℘[L] (u + v) = - -℘[L] (u + v) by ring, h4]
    field_simp
    linear_combination 4 * q1 - 4 * q2
  refine ⟨key, ?_⟩
  rw [key, p64_zeta_add L hu hv ha hs]
  ring

/-- `σ(2u) = −℘'u σ⁴u`: (18) divided by `u − v`, for `v → u`. -/
theorem sigma_two_mul {u : ℂ} (hu : u ∉ L.lattice) :
    weierstrassSigma L (2 * u) = -℘'[L] u * weierstrassSigma L u ^ 4 := by
  have s := weierstrassSigma_ne_zero L hu
  have hσ := (differentiable_weierstrassSigma L)
  have d0 : HasDerivAt (fun w => weierstrassSigma L (w - u)) 1 u := by
    have := hasDerivAt_sigma_zero (L := L)
    rw [← sub_self u] at this
    exact this.comp_sub_const u u
  have h1 : (fun w => (℘[L] w - ℘[L] u) * (weierstrassSigma L w ^ 2 * weierstrassSigma L u ^ 2))
      =ᶠ[𝓝 u] fun w => -(weierstrassSigma L (w + u) * weierstrassSigma L (w - u)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with w hw
    have := weierstrassSigma_ne_zero L hw
    rw [weierstrassP_sub hw hu]
    field_simp
  have d1 : HasDerivAt (fun w => weierstrassSigma L (w + u)) _ u :=
    (hσ (u + u)).hasDerivAt.comp_add_const u u
  have d2 := (((Folder62Classical.hasDerivAt_weierstrassP L hu).sub_const (℘[L] u)).mul
    (((hσ u).hasDerivAt.pow 2).mul_const (weierstrassSigma L u ^ 2))).unique
      ((d1.mul d0).neg.congr_of_eventuallyEq h1)
  have h0 : weierstrassSigma L 0 = 0 := (weierstrassSigma_eq_zero_iff L).2 (zero_mem _)
  simp only [sub_self, h0, zero_mul, mul_zero, zero_add, add_zero, mul_one, Pi.pow_apply] at d2
  rw [two_mul]
  linear_combination d2

theorem derivWeierstrassP_ne_zero {u : ℂ} (hu : u ∉ L.lattice) (h2 : 2 * u ∉ L.lattice) :
    ℘'[L] u ≠ 0 := by
  intro h
  have := sigma_two_mul L hu
  rw [h, neg_zero, zero_mul] at this
  exact weierstrassSigma_ne_zero L h2 this

/-- **Page 82, (20 bis)**: `ζ(2u) − 2ζu = ½℘''u/℘'u`, for `2u` not a period. -/
@[montpellier "62, 82"]
theorem p82_zeta_two_mul {u : ℂ} (h2 : 2 * u ∉ L.lattice) :
    weierstrassZeta L (2 * u) - 2 * weierstrassZeta L u = 1 / 2 * (deriv ℘'[L] u / ℘'[L] u) := by
  have hu : u ∉ L.lattice := fun h => h2 (by rw [two_mul]; exact add_mem h h)
  have hd := derivWeierstrassP_ne_zero L hu h2
  have s := weierstrassSigma_ne_zero L hu
  have h1 : (fun w => weierstrassSigma L (2 * w)) =ᶠ[𝓝 u]
      fun w => -℘'[L] w * weierstrassSigma L w ^ 4 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with w hw
    exact sigma_two_mul L hw
  have d1 : HasDerivAt (fun w => weierstrassSigma L (2 * w)) _ u :=
    (hasDerivAt_weierstrassSigma L h2).comp u ((hasDerivAt_id u).const_mul 2)
  have d2 := d1.unique (((hasDerivAt_derivWeierstrassP L hu).neg.mul
    ((hasDerivAt_weierstrassSigma L hu).pow 4)).congr_of_eventuallyEq h1)
  rw [sigma_two_mul L hu] at d2
  simp only [Pi.pow_apply, Pi.neg_apply] at d2
  push_cast at d2
  rw [Folder62Classical.p61_second_derivative L hu]
  field_simp
  apply mul_right_cancel₀ (pow_ne_zero 4 s)
  linear_combination -2 * d2

/-- **Page 83, (21 bis)**: `℘(2u) + 2℘u = ¼(℘''u/℘'u)²`, for `2u` not a period. -/
@[montpellier "62, 83"]
theorem p83_p_two_mul {u : ℂ} (h2 : 2 * u ∉ L.lattice) :
    ℘[L] (2 * u) + 2 * ℘[L] u = 1 / 4 * (deriv ℘'[L] u / ℘'[L] u) ^ 2 := by
  have hu : u ∉ L.lattice := fun h => h2 (by rw [two_mul]; exact add_mem h h)
  have hd := derivWeierstrassP_ne_zero L hu h2
  have hopen := L.isClosed_lattice.isOpen_compl
  have h1 : (fun w => weierstrassZeta L (2 * w)) =ᶠ[𝓝 u] fun w =>
      2 * weierstrassZeta L w + 1 / 2 * ((6 * ℘[L] w ^ 2 - L.g₂ / 2) / ℘'[L] w) := by
    filter_upwards [(continuous_const_mul (2 : ℂ)).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds h2)] with w hw
    have hw' : w ∉ L.lattice := fun h => hw (by
      change 2 * w ∈ _; rw [two_mul]; exact add_mem h h)
    rw [← Folder62Classical.p61_second_derivative L hw', ← p82_zeta_two_mul L hw]
    ring
  have d1 : HasDerivAt (fun w => weierstrassZeta L (2 * w)) _ u :=
    (hasDerivAt_weierstrassZeta L h2).comp u ((hasDerivAt_id u).const_mul 2)
  have d2 := d1.unique ((((hasDerivAt_weierstrassZeta L hu).const_mul 2).add
    ((((((Folder62Classical.hasDerivAt_weierstrassP L hu).pow 2).const_mul 6).sub_const
      (L.g₂ / 2)).div (hasDerivAt_derivWeierstrassP L hu) hd).const_mul
        (1 / 2))).congr_of_eventuallyEq h1)
  simp only [Pi.pow_apply] at d2
  rw [Folder62Classical.p61_second_derivative L hu,
    show ℘[L] (2 * u) = -(-℘[L] (2 * u) * (2 * 1)) / 2 by ring, d2]
  push_cast
  field_simp
  ring

/-- **Page 83, (22)**: `4℘(2u) = ℘u + ℘(u + ω₁) + ℘(u + ω₂) + ℘(u + ω₃)`, for `2u` not a period
(the page has `ω₃ = ω₁ + ω₂`, here `−ω₁ − ω₂`, which differs by a period). The page uses Hermite's
formula; here it is (21 bis) and (23). -/
@[montpellier "62, 83"]
theorem p83_p_two_mul_sum {u : ℂ} (h2 : 2 * u ∉ L.lattice) :
    4 * ℘[L] (2 * u) =
      ℘[L] u + ℘[L] (u + hω₁ L) + ℘[L] (u + hω₂ L) + ℘[L] (u + hω₃ L) := by
  have hu : u ∉ L.lattice := fun h => h2 (by rw [two_mul]; exact add_mem h h)
  have T := triple L
  have hadd : ∀ {a}, IsHalf L a → u + a ∉ L.lattice := fun {a} ha h => h2 (by
    have := sub_mem (add_mem h h) ha.two_mem
    rwa [show u + a + (u + a) - 2 * a = 2 * u by ring] at this)
  have hne : ∀ {a}, IsHalf L a → ℘[L] u - ℘[L] a ≠ 0 := fun {a} ha h => by
    rw [ha.weierstrassP_sub_e hu, sq_eq_zero_iff, div_eq_zero_iff,
      or_iff_left (weierstrassSigma_ne_zero L hu), ha.sigmaAt_eq_zero_iff] at h
    exact hadd ha h
  -- (23) solved for `℘(u + a)`
  have h23 : ∀ {a b c}, IsTriple L a b c → ℘[L] (u + a) =
      ℘[L] a + (℘[L] b - ℘[L] a) * (℘[L] c - ℘[L] a) / (℘[L] u - ℘[L] a) := by
    intro a b c T
    have h := p83_inverse L T hu (hadd T.ha)
    have h5 := T.e_ne
    have h6 := T.swap.e_ne
    have h7 := hne T.ha
    field_simp at h ⊢
    linear_combination -h
  have hc : ℘[L] (hω₃ L) = -℘[L] (hω₁ L) - ℘[L] (hω₂ L) := by linear_combination T.e_sum.1
  have hdd : deriv ℘'[L] u = 2 * ((℘[L] u - ℘[L] (hω₁ L)) * (℘[L] u - ℘[L] (hω₂ L)) +
      (℘[L] u - ℘[L] (hω₂ L)) * (℘[L] u - ℘[L] (hω₃ L)) +
      (℘[L] u - ℘[L] (hω₃ L)) * (℘[L] u - ℘[L] (hω₁ L))) := by
    rw [Folder62Classical.p61_second_derivative L hu, T.e_sum.2.1]
    linear_combination 4 * ℘[L] u * T.e_sum.1
  have h3 := p83_p_two_mul L h2
  rw [div_pow, T.derivWeierstrassP_sq hu, hdd] at h3
  have n1 := hne T.ha
  have n2 := hne T.hb
  have n3 := hne T.hc
  rw [h23 T, h23 T.rot, h23 T.rot.rot,
    show 4 * ℘[L] (2 * u) = 4 * (℘[L] (2 * u) + 2 * ℘[L] u) - 8 * ℘[L] u by ring, h3]
  rw [hc] at n3 ⊢
  field_simp
  ring

end Grothendieck.Folder62Addition
