/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Pinned
import Grothendieck.Attr

/-!
# Folder 78, page 6: the complex polygons `P_ζ`

Page 6 of folder 78 (transcription `transcripts/78/batch-01.fr.tex`, reading
`transcripts/78/78.modern.tex`) takes `E = ℂ` as a real affine plane, `ζ` a primitive `n`-th root
of unity, `s_i = ζ^i`, `σ z = z̄`, `u z = ζ z`, and states that this is a regular `n`-gon `P_ζ`,
and (a) that `P_ζ ≅ P_ζ'` iff `ζ' = ζ^{±1}` iff `α(ζ) = α(ζ')`, `α(ζ) = ζ + ζ⁻¹`
(« on vérifiera aisément »). Page numbers are those of the archive (our transcription).

## Main results

* `page6`: `P_ζ`, the vertices `ζ^j`, `j ∈ ℤ/n`, with `ω = {j ↦ j ± 1}`, is a regular `n`-gon
  of the real affine plane `ℂ` (`Folder78Flags.IsRegular`), on which `z ↦ ζ z` induces
  `j ↦ j + 1` and `z ↦ z̄` induces `j ↦ −j`.
* `add_inv_eq_add_inv_iff`: `α(ζ) = α(ζ')` iff `ζ' = ζ^{±1}`.
* `page6_iso`: `P_ζ ≅ P_ζ'` (an isomorphism of polygons, `Folder78Flags.Iso`) iff `ζ' = ζ^{±1}`.

## References

* A. Grothendieck, folder 78 (Montpellier), p. 6.
-/

@[expose] public section

namespace Grothendieck.Folder78Complex

open Equiv Folder78Flags Folder78Pinned

/-- Multiplication by `ζ ≠ 0`, an `ℝ`-linear automorphism of `ℂ`. -/
noncomputable def mulLE {ζ : ℂ} (h : ζ ≠ 0) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ζ * z
  invFun z := ζ⁻¹ * z
  map_add' := mul_add ζ
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  left_inv z := inv_mul_cancel_left₀ h z
  right_inv z := mul_inv_cancel_left₀ h z

/-- `u : z ↦ ζ z` as an affinity of the real plane `ℂ`. -/
noncomputable def mulA {ζ : ℂ} (h : ζ ≠ 0) : ℂ ≃ᵃ[ℝ] ℂ := (mulLE h).toAffineEquiv

theorem mulA_apply {ζ : ℂ} (h : ζ ≠ 0) (z : ℂ) : mulA h z = ζ * z := rfl

theorem mulA_pow_apply {ζ : ℂ} (h : ζ ≠ 0) (m : ℕ) (z : ℂ) : (mulA h ^ m) z = ζ ^ m * z := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ m ih => rw [pow_succ', aff_mul_apply, ih, mulA_apply, pow_succ', mul_assoc]

/-- `σ : z ↦ z̄` as an affinity of the real plane `ℂ`. -/
noncomputable def conjA : ℂ ≃ᵃ[ℝ] ℂ := Complex.conjAe.toLinearEquiv.toAffineEquiv

theorem conjA_apply (z : ℂ) : conjA z = (starRingEnd ℂ) z := rfl

/-- The vertices `s_j = ζ^j`, `j ∈ ℤ/n`, of `P_ζ`. -/
def Pz (ζ : ℂ) (n : ℕ) (j : ZMod n) : ℂ := ζ ^ j.val

theorem pow_val_add {ζ : ℂ} {n : ℕ} [NeZero n] (hz : ζ ^ n = 1) (x y : ZMod n) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) n, pow_add, pow_mul, hz, one_pow, mul_one]

theorem conj_eq_inv {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) :
    (starRingEnd ℂ) ζ = ζ⁻¹ := by
  have h1 : ζ * (starRingEnd ℂ) ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hn]
    norm_num
  exact (eq_inv_of_mul_eq_one_right h1)

theorem im_ne_zero {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 3 ≤ n) : ζ.im ≠ 0 := by
  intro h
  have hc : (starRingEnd ℂ) ζ = ζ := Complex.conj_eq_iff_im.2 h
  have h2 : ζ ^ 2 = 1 := by
    have e : ζ = ζ⁻¹ := hc.symm.trans (conj_eq_inv hζ (by omega))
    rw [sq]
    nth_rewrite 2 [e]
    exact mul_inv_cancel₀ (hζ.ne_zero (by omega))
  have := Nat.le_of_dvd two_pos ((hζ.pow_eq_one_iff_dvd 2).1 h2)
  omega

/-- **Page 6.** For `ζ` a primitive `n`-th root of unity, `n ≥ 3`, the points `s_j = ζ^j`,
`j ∈ ℤ/n`, of the real affine plane `ℂ`, with `ω = {j ↦ j ± 1}`, form a regular `n`-gon `P_ζ`;
`u : z ↦ ζ z` induces `j ↦ j + 1` and `σ : z ↦ z̄` induces `j ↦ −j`. -/
@[montpellier "78, 6"]
theorem page6 {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 3 ≤ n) :
    IsRegular ℝ (Pz ζ n) (Equiv.addRight 1) ∧ (∀ j, ζ * Pz ζ n j = Pz ζ n (j + 1)) ∧
      ∀ j, (starRingEnd ℂ) (Pz ζ n j) = Pz ζ n (-j) := by
  have : NeZero n := ⟨by omega⟩
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hv : vtx (mulA h0) 1 n = Pz ζ n := funext fun j => by
    rw [vtx, mulA_pow_apply, mul_one, Pz]
  have hcj := conj_eq_inv hζ (by omega)
  have hA : conjA * mulA h0 * conjA⁻¹ = (mulA h0)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    refine AffineEquiv.ext fun z => ?_
    simp only [aff_mul_apply, mulA_apply, conjA_apply]
    rw [map_mul, hcj, mul_inv_cancel_left₀ h0]
  have hAs : conjA (1 : ℂ) = 1 := by rw [conjA_apply, map_one]
  have hnc : ¬ Collinear ℝ {(1 : ℂ), mulA h0 1, mulA h0 (mulA h0 1)} := by
    rw [mulA_apply, mulA_apply, mul_one, collinear_iff_of_mem (Set.mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨r1, h1⟩ := hv ζ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
      or_true])
    obtain ⟨r2, h2⟩ := hv (ζ * ζ) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      or_true])
    rw [vadd_eq_add, Complex.real_smul] at h1 h2
    have key : (ζ - 1) * ((r1 : ℂ) * (ζ + 1) - r2) = 0 := by
      linear_combination (r1 : ℂ) * h2 - (r2 : ℂ) * h1
    have hz1 : ζ - 1 ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact im_ne_zero hζ hn (by norm_num)
    have him := congrArg Complex.im ((mul_eq_zero.1 key).resolve_left hz1)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.one_im, Complex.zero_im, zero_mul, add_zero,
      sub_zero] at him
    have hr1 : r1 = 0 := (mul_eq_zero.1 him).resolve_right (im_ne_zero hζ hn)
    rw [hr1, Complex.ofReal_zero, zero_mul, zero_add] at h1
    exact hz1 (by rw [h1, sub_self])
  have hord : orderOf (mulA h0) = n := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨AffineEquiv.ext fun z => ?_, fun m hm hm0 h => ?_⟩
    · rw [mulA_pow_apply, hζ.pow_eq_one, one_mul]; rfl
    · have := congrArg (fun f => f (1 : ℂ)) h
      simp only [mulA_pow_apply, mul_one] at this
      exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hm this
  obtain ⟨hreg, -, hu, hs⟩ := isRegular (by rw [Complex.finrank_real_complex]) hA hAs hnc hord
  rw [hv] at hreg hu hs
  refine ⟨hreg, fun j => ?_, fun j => ?_⟩
  · rw [← hu j, mulA_apply]
  · rw [← hs j, conjA_apply]

/-- **Page 6.** `α(ζ) = α(ζ')` iff `ζ' = ζ^{±1}`, `α(ζ) = ζ + ζ⁻¹`. -/
theorem add_inv_eq_add_inv_iff {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a + a⁻¹ = b + b⁻¹ ↔ b = a ∨ b = a⁻¹ := by
  constructor
  · intro h
    have : (b - a) * (b * a - 1) = 0 := by
      field_simp at h
      linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h1))
  · rintro (rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]

/-- **Page 6, a).** `P_ζ ≅ P_ζ'` (isomorphic as polygons) iff `ζ' = ζ^{±1}`, i.e. iff
`α(ζ) = α(ζ')` (`add_inv_eq_add_inv_iff`). -/
@[montpellier "78, 6"]
theorem page6_iso {ζ ζ' : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    (hn : 3 ≤ n) :
    Nonempty (Iso ℝ (Pz ζ n) (Equiv.addRight 1) (Pz ζ' n) (Equiv.addRight 1)) ↔
      ζ' = ζ ∨ ζ' = ζ⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h0' : ζ' ≠ 0 := hζ'.ne_zero (by omega)
  have hval1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  constructor
  · rintro ⟨e⟩
    set q : ZMod n → ℂ := fun j => Pz ζ' n (e.vert j)
    -- the image of `u` is `u'` or `u'⁻¹`
    obtain ⟨w, hw, hq⟩ : ∃ w : ℂ, (w = ζ' ∨ w = ζ'⁻¹) ∧ ∀ j, q (j + 1) = q j * w := by
      rcases mem_omega.1 e.map_omega with h | h
      · refine ⟨ζ', Or.inl rfl, fun j => ?_⟩
        have := congrArg (fun f : Perm (ZMod n) => f (e.vert j)) h
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_addRight] at this
        simp only [q, Pz]
        rw [this, pow_val_add hζ'.pow_eq_one, hval1, pow_one]
      · refine ⟨ζ'⁻¹, Or.inr rfl, fun j => ?_⟩
        have := congrArg (fun f : Perm (ZMod n) => f (e.vert j)) h
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_addRight,
          Perm.inv_def, Equiv.addRight_symm] at this
        simp only [q, Pz]
        rw [this, eq_mul_inv_iff_mul_eq₀ h0']
        have h' := pow_val_add hζ'.pow_eq_one (e.vert j + -1) 1
        rw [neg_add_cancel_right, hval1, pow_one] at h'
        exact h'.symm
    have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> simp [h0']
    have hw1 : w ≠ 1 := by
      rcases hw with rfl | rfl
      · exact hζ'.ne_one (by omega)
      · exact inv_ne_one.2 (hζ'.ne_one (by omega))
    have hP : ∀ j, Pz ζ n (j + 1) = Pz ζ n j * ζ := fun j => by
      rw [Pz, Pz, pow_val_add hζ.pow_eq_one, hval1, pow_one]
    have hP0 : Pz ζ n 0 = 1 := by rw [Pz, ZMod.val_zero, pow_zero]
    have hPm : Pz ζ n (-1) = ζ⁻¹ := by
      have := hP (-1)
      rw [neg_add_cancel, hP0] at this
      exact (eq_inv_of_mul_eq_one_left this.symm)
    have hP1 : Pz ζ n 1 = ζ := by rw [← zero_add (1 : ZMod n), hP, hP0, one_mul]
    have hP2 : Pz ζ n (1 + 1) = ζ * ζ := by rw [hP, hP1]
    have hc : q 0 ≠ 0 := pow_ne_zero _ h0'
    have hqm : q (-1) = q 0 * w⁻¹ := by
      have := hq (-1)
      rw [neg_add_cancel] at this
      rw [this, mul_inv_cancel_right₀ hw0]
    have hq1 : q 1 = q 0 * w := by rw [← zero_add (1 : ZMod n), hq]
    have hq2 : q (1 + 1) = q 0 * w * w := by rw [hq, hq1]
    have ha : ∀ j, e.aff (Pz ζ n j) = q j := fun j => e.map_vert j
    -- the real number `α = ζ + ζ⁻¹`
    have hα : ((2 * ζ.re : ℝ) : ℂ) = ζ + ζ⁻¹ := by
      rw [← conj_eq_inv hζ (by omega), Complex.add_conj]
    set L := (e.aff : ℂ →ᵃ[ℝ] ℂ).linear
    have hL : ∀ x y : ℂ, L (x - y) = e.aff x - e.aff y := fun x y => by
      rw [← vsub_eq_sub, ← vsub_eq_sub]
      exact (e.aff : ℂ →ᵃ[ℝ] ℂ).linear_apply_vsub x y
    have hrel : (Pz ζ n (1 + 1) - Pz ζ n 1) - (2 * ζ.re : ℝ) • (Pz ζ n 1 - Pz ζ n 0) +
        (Pz ζ n 0 - Pz ζ n (-1)) = 0 := by
      rw [hP2, hP1, hP0, hPm, Complex.real_smul, hα]
      field_simp
      ring
    have := congrArg L hrel
    rw [map_add, map_sub L (Pz ζ n (1 + 1) - Pz ζ n 1), map_smul, map_zero, Complex.real_smul,
      hα, hL, hL, hL, ha, ha, ha, ha, hq2, hq1, hqm] at this
    have key : q 0 * (w - 1) * (w + w⁻¹ - (ζ + ζ⁻¹)) = 0 := by
      linear_combination this + q 0 * mul_inv_cancel₀ hw0
    have hww : ζ + ζ⁻¹ = w + w⁻¹ := by
      have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hc (sub_ne_zero.2 hw1))
      exact (sub_eq_zero.1 this).symm
    rcases hw with rfl | rfl
    · exact (add_inv_eq_add_inv_iff h0 h0').1 hww
    · rw [inv_inv, add_comm ζ'⁻¹] at hww
      exact (add_inv_eq_add_inv_iff h0 h0').1 hww
  · rintro (rfl | rfl)
    · exact ⟨⟨AffineEquiv.refl ℝ ℂ, Equiv.refl _, fun j => rfl,
        Or.inl (Equiv.ext fun j => rfl)⟩⟩
    · refine ⟨⟨conjA, Equiv.refl _, fun j => ?_, Or.inl (Equiv.ext fun j => rfl)⟩⟩
      rw [conjA_apply, Pz, Pz, map_pow, conj_eq_inv hζ (by omega)]
      rfl

end Grothendieck.Folder78Complex
