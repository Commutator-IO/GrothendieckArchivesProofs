/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2Newman
import Grothendieck.Attr

/-!
# The « Lemme » of pages 145–146 of folder 140-2

Pages 145–146: a homeomorphism `u` of finite order of `ℂ`, which commutes with `z ↦ z + 1` and
leaves the origin fixed, is the identity. The page begins the proof and leaves it (« je n'entre pas
dans ces dédales »).

`lemme_p146` is the lemma for a `u` with one more property: `Im u(z) → +∞` when `Im z → +∞`. It
holds in the situation of the page, where `u` is a lifting by `z ↦ exp(2πiz)` of a homeomorphism of
`D^* = ℂ^*` which comes from one of `D = ℂ` with `0` as a fixed point. The words of the lemma do not
give the property, and `lemme_p146_conj` shows that it cannot be left out: `z ↦ z̄` is of order `2`,
commutes with `z ↦ z + 1` and leaves the origin fixed. The hypothesis on the origin is not used.

The proof is ours: `u` gives a homeomorphism `g` of `ℂ`, and `eq_id_of_orbSum` applies to `g`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 145, 146, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Newman

open Complex Set Filter Topology
open scoped Real

/-- The covering `ℂ → ℂ^*` of page 145, `z ↦ exp(2πiz)`. -/
def cov (z : ℂ) : ℂ := exp (2 * π * I * z)

theorem cov_ne (z : ℂ) : cov z ≠ 0 := exp_ne_zero _

/-- The function on `ℂ^*` given by a function on `ℂ` of period `1`. -/
def desc (φ : ℂ → ℂ) (w : ℂ) : ℂ := φ (log w / (2 * π * I))

theorem cov_log {w : ℂ} (hw : w ≠ 0) : cov (log w / (2 * π * I)) = w := by
  rw [cov, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hw]

theorem periodic_one {φ : ℂ → ℂ} (h : ∀ z, φ (z + 1) = φ z) {z z' : ℂ} (hz : cov z = cov z') :
    φ z = φ z' := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 hz
  have h1 : z = z' + k := mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hk)
  have h2 : Function.Periodic φ 1 := h
  rw [h1]
  simpa using h2.int_mul k z'

theorem desc_cov {φ : ℂ → ℂ} (h : ∀ z, φ (z + 1) = φ z) (z : ℂ) : desc φ (cov z) = φ z :=
  periodic_one h (cov_log (cov_ne z))

theorem continuousOn_desc {φ : ℂ → ℂ} (hφ : Continuous φ) (h : ∀ z, φ (z + 1) = φ z) :
    ContinuousOn (desc φ) {0}ᶜ := by
  intro w₀ hw₀
  have hw₀' : w₀ ≠ 0 := hw₀
  refine ContinuousAt.continuousWithinAt ?_
  let s (w : ℂ) : ℂ := (log w₀ + log (w / w₀)) / (2 * π * I)
  have hs : ContinuousAt s w₀ := by
    refine (continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)).div_const _
    rw [div_self hw₀']
    exact one_mem_slitPlane
  refine (ContinuousAt.comp (f := s) (x := w₀) hφ.continuousAt hs).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hw₀'] with w hw
  have hw' : w ≠ 0 := hw
  refine periodic_one h ?_
  rw [cov_log hw', cov, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_add, exp_log hw₀',
    exp_log (div_ne_zero hw' hw₀'), mul_div_cancel₀ _ hw₀']

/-- The continuous maps `ℂ → ℂ` which commute with `z ↦ z + 1` and preserve the upper end. -/
structure IsStrip (v : ℂ → ℂ) : Prop where
  cont : Continuous v
  comm : ∀ z, v (z + 1) = v z + 1
  upper : Tendsto (fun z => (v z).im) (comap im atTop) atTop

theorem IsStrip.id : IsStrip id := ⟨continuous_id, fun _ => rfl, tendsto_comap⟩

theorem IsStrip.comp {v v' : ℂ → ℂ} (h : IsStrip v) (h' : IsStrip v') : IsStrip (v ∘ v') where
  cont := h.cont.comp h'.cont
  comm z := by rw [Function.comp, h'.comm, h.comm]; rfl
  upper := h.upper.comp (tendsto_comap_iff.2 h'.upper)

theorem IsStrip.iterate {v : ℂ → ℂ} (h : IsStrip v) (k : ℕ) : IsStrip v^[k] := by
  induction k with
  | zero => exact IsStrip.id
  | succ k ih => rw [Function.iterate_succ]; exact ih.comp h

/-- The map of `ℂ` given by a map which commutes with `z ↦ z + 1`. -/
def down (v : ℂ → ℂ) (w : ℂ) : ℂ := if w = 0 then 0 else desc (fun z => cov (v z)) w

theorem IsStrip.per {v : ℂ → ℂ} (h : IsStrip v) (z : ℂ) : cov (v (z + 1)) = cov (v z) := by
  rw [h.comm, cov, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one, cov]

theorem down_cov {v : ℂ → ℂ} (h : IsStrip v) (z : ℂ) : down v (cov z) = cov (v z) :=
  (ite_eq_right (cov_ne z)).trans (desc_cov h.per z)

theorem down_zero (v : ℂ → ℂ) : down v 0 = 0 := ite_eq_left rfl

theorem norm_cov (z : ℂ) : ‖cov z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [cov, norm_exp]
  simp

theorem continuous_down {v : ℂ → ℂ} (h : IsStrip v) : Continuous (down v) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    rw [continuousAt_iff_punctured_nhds, down_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun w : ℂ => log w / (2 * π * I)) (𝓝[≠] 0) (comap im atTop) := by
      refine tendsto_comap_iff.2 ?_
      have h2 : ∀ w : ℂ, (log w / (2 * π * I)).im = -Real.log ‖w‖ * (2 * π)⁻¹ := fun w => by
        rw [show log w / (2 * π * I) = -I * ((2 * π)⁻¹ : ℝ) * log w by
          push_cast
          field_simp
          rw [I_sq]
          ring, ← log_re w]
        simp
        ring
      rw [show im ∘ (fun w : ℂ => log w / (2 * π * I)) = fun w => -Real.log ‖w‖ * (2 * π)⁻¹ from
        funext h2]
      refine Tendsto.atTop_mul_const (by positivity) (tendsto_neg_atBot_atTop.comp ?_)
      exact Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    have h3 : Tendsto (fun w : ℂ => Real.exp (-(2 * π * (v (log w / (2 * π * I))).im))) (𝓝[≠] 0)
        (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact (h.upper.comp h1).const_mul_atTop (by positivity)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [show down v w = cov (v (log w / (2 * π * I))) from ite_eq_right hw, norm_cov]
  · have h1 : ContinuousOn (desc fun z => cov (v z)) {0}ᶜ := by
      refine continuousOn_desc ?_ h.per
      have := h.cont
      unfold cov
      fun_prop
    refine (h1.continuousAt (isOpen_ne.mem_nhds hw)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    exact (ite_eq_right hw').symm

theorem down_down {v v' : ℂ → ℂ} (h : IsStrip v) (h' : IsStrip v') (hv : ∀ z, v (v' z) = z)
    (w : ℂ) : down v (down v' w) = w := by
  by_cases hw : w = 0
  · rw [hw, down_zero, down_zero]
  · rw [← cov_log hw, down_cov h', down_cov h, hv]

/-- **Pages 145–146**, « Lemme »: a homeomorphism `u` of finite order of `ℂ` which commutes with
`z ↦ z + 1` is the identity, if it preserves the end `Im z → +∞`. On the page `u` leaves the origin
fixed, which is not used here; the property of the end is not in the words of the page, but it holds
in the situation where the lemma is applied, and `lemme_p146_conj` shows that it is needed. -/
@[montpellier "140-2, 145"]
theorem lemme_p146 (u : ℂ ≃ₜ ℂ) {m : ℕ} (hm : 0 < m) (hu : ∀ z, u^[m] z = z)
    (hc : ∀ z, u (z + 1) = u z + 1) (hup : Tendsto (fun z => (u z).im) (comap im atTop) atTop)
    (z : ℂ) : u z = z := by
  have h : IsStrip u := ⟨u.continuous, hc, hup⟩
  have h' : IsStrip u^[m - 1] := h.iterate _
  have h1 : ∀ z, u (u^[m - 1] z) = z := fun z => by
    rw [← Function.iterate_succ_apply' (⇑u), show (m - 1).succ = m by omega, hu]
  have h2 : ∀ z, u^[m - 1] (u z) = z := fun z => by
    rw [← Function.iterate_succ_apply, show (m - 1).succ = m by omega, hu]
  let g : ℂ ≃ₜ ℂ := {
    toFun := down u
    invFun := down u^[m - 1]
    left_inv := down_down h' h h2
    right_inv := down_down h h' h1
    continuous_toFun := continuous_down h
    continuous_invFun := continuous_down h' }
  have hg : ∀ z, g (cov z) = cov (u z) := down_cov h
  have hgk : ∀ (k : ℕ) (z : ℂ), g^[k] (cov z) = cov (u^[k] z) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun z => by rw [Function.iterate_succ_apply, hg, ih]; rfl
  have hg0 : g 0 = 0 := down_zero _
  let φ (z : ℂ) : ℂ := 2 * π * I * (u z - z)
  have hφ : ∀ z, φ (z + 1) = φ z := fun z => by simp only [φ]; rw [hc]; ring
  have hl : ContinuousOn (desc φ) {0}ᶜ := continuousOn_desc (by fun_prop) hφ
  have hl' : ∀ w ≠ 0, g w - 0 = (w - 0) * exp (desc φ w) := fun w hw => by
    rw [← cov_log hw, desc_cov hφ, hg, sub_zero, sub_zero, cov, cov, ← exp_add]
    congr 1
    simp only [φ]
    ring
  have hd : Direct g := ⟨desc φ, (circles_cocompact 0).ne.mono fun w hw =>
    ⟨hl.continuousAt (isOpen_ne.mem_nhds hw), by rw [zpow_one, ← hl' w hw, sub_zero]⟩⟩
  have hsum : ∀ (k : ℕ) (z : ℂ), orbSum g (desc φ) k (cov z) = 2 * π * I * (u^[k] z - z) :=
    fun k z => by
      induction k with
      | zero => simp [orbSum]
      | succ k ih =>
        rw [orbSum, Finset.sum_range_succ, ← orbSum, ih, hgk, desc_cov hφ,
          Function.iterate_succ_apply']
        simp only [φ]
        ring
  have hid := eq_id_of_orbSum hm (fun w => by
    by_cases hw : w = 0
    · rw [hw, Function.iterate_fixed hg0]
    · rw [← cov_log hw, hgk, hu]) hd hg0 hl hl' fun w hw => by
      rw [← cov_log hw, hsum, hu, sub_self, mul_zero]
  -- `u z - z` is a constant integer
  have h3 : ∀ z, exp (φ z) = 1 := fun z => by
    have h4 := (hg z).symm.trans (hid _)
    rw [show φ z = 2 * π * I * u z - 2 * π * I * z by simp only [φ]; ring, exp_sub]
    exact (div_eq_one_iff_eq (exp_ne_zero _)).2 h4
  have h5 : ∀ z', φ z' = φ z := fun z' => const_of_exp isPreconnected_univ
    (by fun_prop : Continuous φ).continuousOn (fun z _ => h3 z) (mem_univ _) (mem_univ _)
  have h6 : ∀ z', u z' = z' + (u z - z) := fun z' => by
    have := mul_left_cancel₀ two_pi_I_ne_zero (h5 z')
    linear_combination this
  have h7 : ∀ k : ℕ, u^[k] z = z + k * (u z - z) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', h6, ih]; push_cast; ring
  have h8 := h7 m
  rw [hu] at h8
  have h9 : (m : ℂ) * (u z - z) = 0 := by linear_combination -h8
  exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left (Nat.cast_ne_zero.2 hm.ne'))

/-- **Pages 145–146**: `z ↦ z̄` is a homeomorphism of order `2` of `ℂ` which commutes with
`z ↦ z + 1` and leaves the origin fixed. It reverses the orientation, which the page excludes before
the lemma (« car `Γ = Γ°` ») and not in its words. -/
theorem lemme_p146_conj : ∃ u : ℂ ≃ₜ ℂ, (∀ z, u (u z) = z) ∧ (∀ z, u (z + 1) = u z + 1) ∧
    u 0 = 0 ∧ u ≠ Homeomorph.refl ℂ := by
  refine ⟨conjCLE.toHomeomorph, fun z => conj_conj z, fun z => ?_,
    (map_zero (starRingEnd ℂ) :), fun h => ?_⟩
  · change (starRingEnd ℂ) (z + 1) = _
    rw [map_add, map_one]
    rfl
  · have h1 : (starRingEnd ℂ) I = I := congrArg (fun k : ℂ ≃ₜ ℂ => k I) h
    rw [conj_I, neg_eq_iff_add_eq_zero, ← two_mul] at h1
    simp at h1

end Grothendieck.Folder140_2Newman
