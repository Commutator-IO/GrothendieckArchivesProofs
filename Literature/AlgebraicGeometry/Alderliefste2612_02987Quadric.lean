/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.AlgebraicGeometry.Alderliefste2612_02987VerticalCorrection
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.02987: Theorem A, the quadric pencil

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.02987,
version 1 (16 December 2026, https://hexagonmath.org/2612.02987v1): Theorem A
(`thm-height-quadric`) and its proof in § 7.1 (« Two cones on a smooth quadric »), read in the TeX
source posted on Hexagon.

Folder 44, page 3, Theorem 5 (the height of the restriction would be the signed ambient
self-intersection). On the smooth quadric `X = {uv + Σ wᵢzᵢ = 0} ⊂ ℙ^{2m+1}` with the pencil
`au + bv = 0`, the cycle `Z = P_{∞,+} − P_{∞,−}` (two `m`-planes of the two families) restricts to
zero on the generic member while `(−1)^m Z·Z = 2`: the raw formula would give `0 = 2`. On the
blow-up of the axis each of the two singular fibres (integral cones) contributes `1`, and the
corrected formula gives `0 = 2 − (1 + 1)`. This is a second counterexample to Theorem 5, besides
the edition's on `ℙ² × ℙ²` (finding `44-th5-intermediate-jacobian-pairing-false`).

The file checks the three computations the proof rests on, the geometric input being taken from
the paper as hypotheses (the normal-bundle sequence, the degeneration `hᵐ = α + β`, the strict
transforms `u_∞ = t − e`, `u₀ = −t − e` and the values `t² = e² = 2(−1)^m`, `t·e = 0`).

## Main results

* `two_mul_sum_choose_neg_two_pow` (self-intersection of an `m`-plane): the coefficient of `hᵐ` in
  `(1 + h)^{m+1} / (1 + 2h)`, that is `Σ_{k ≤ m} C(m+1, m−k) (−2)^k`, is `(1 + (−1)^m)/2`.
* `plane_classes`: if `α² = β² = (1 + (−1)^m)/2` and `α² + αβ = 1` (from `deg(hᵐ α) = 1`), then
  `αβ = (1 − (−1)^m)/2` and `(α − β)² = 2(−1)^m`.
* `verticalForm`, `verticalForm_table`: the intersection table on the span of `t = π*Z` and `e`:
  `u_∞² = u₀² = 4(−1)^m`, `u_∞·u₀ = 0`, `t·u_∞ = 2(−1)^m`, `t·u₀ = −2(−1)^m`.
* `corr_t_eq_zero`, `corrected_square`: the admissible correction `t − ½u_∞ + ½u₀` is `0`, and the
  corrected square is `t² − ((−1)^m + (−1)^m) = 0`, through
  `Alderliefste2612_02987.form_corr_corr`; after the sign `(−1)^m`, `0 = 2 − (1 + 1)`
  (`quadric_identity`).

## Not formalised

The geometry: the quadric, its two families of `m`-planes, the rational equivalence `L_+ ∼ L_−`
over `k(t)`, the blow-up and the refined pullbacks.

## References

* A. Grothendieck, folder 44, page 3, Theorem 5 (reading `transcripts/44/44.modern.tex`)
* Alderliefste, hexagon:2612.02987v1, Theorem A and § 7.1
-/

@[expose] public section

namespace Literature.Alderliefste2612_02987

open Finset Matrix

/-- **The self-intersection of an `m`-plane on the quadric**: the coefficient of `hᵐ` in
`(1 + h)^{m+1} / (1 + 2h)`, `Σ_{k ≤ m} C(m+1, m−k) (−2)^k`, is `(1 + (−1)^m)/2`. -/
@[montpellier "44, 3"]
theorem two_mul_sum_choose_neg_two_pow (m : ℕ) :
    2 * ∑ k ∈ range (m + 1), ((m + 1).choose (m - k) : ℤ) * (-2) ^ k = 1 + (-1) ^ m := by
  -- reindex by `j = m − k` and use `(1 − 2)^{m+1}`
  have hre : ∑ k ∈ range (m + 1), ((m + 1).choose (m - k) : ℤ) * (-2) ^ k =
      ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * (-2) ^ (m - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.1 hj
    rw [show m - (m + 1 - 1 - j) = j by omega, show m + 1 - 1 - j = m - j by omega]
  have hbin :
      ∑ j ∈ range (m + 2), ((m + 1).choose j : ℤ) * (-2) ^ (m + 1 - j) = (-1) ^ (m + 1) := by
    have := add_pow (1 : ℤ) (-2) (m + 1)
    rw [show (1 : ℤ) + -2 = -1 by norm_num] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [one_pow, one_mul, mul_comm]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    mul_one] at hbin
  have hshift : ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * (-2) ^ (m + 1 - j) =
      -2 * ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * (-2) ^ (m - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.1 hj
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
    ring
  rw [hshift] at hbin
  rw [hre]
  linear_combination -hbin + (pow_succ (-1 : ℤ) m)

/-- **The two families of `m`-planes**: from `α² = β² = s`, `α² + αβ = 1` and `2s = 1 + (−1)^m`,
`2αβ = 1 − (−1)^m` and `(α − β)² = 2(−1)^m`. -/
@[montpellier "44, 3"]
theorem plane_classes {m : ℕ} {aa ab bb s : ℤ} (haa : aa = s) (hbb : bb = s) (hsum : aa + ab = 1)
    (hs : 2 * s = 1 + (-1) ^ m) :
    2 * ab = 1 - (-1) ^ m ∧ aa - 2 * ab + bb = 2 * (-1) ^ m := by
  constructor
  · linear_combination 2 * hsum - 2 * haa - hs
  · linear_combination 3 * haa + hbb - 2 * hsum + 2 * hs

/-! ### The vertical form on the blow-up -/

/-- The intersection form on the span of `t = π*Z` and `e`: `t² = e² = 2ε`, `t·e = 0`, with
`ε = (−1)^m`. Coordinates `(x₀, x₁) ↦ x₀ t + x₁ e`. -/
noncomputable def verticalForm (ε : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => 2 * ε * (x 0 * y 0 + x 1 * y 1))
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem verticalForm_apply (ε : ℚ) (x y : Fin 2 → ℚ) :
    verticalForm ε x y = 2 * ε * (x 0 * y 0 + x 1 * y 1) := rfl

/-- `t = π*Z`. -/
def tX : Fin 2 → ℚ := ![1, 0]

/-- `u_∞ = t − e`, the difference of the strict transforms of `P_{∞,±}`. -/
def uInf : Fin 2 → ℚ := ![1, -1]

/-- `u₀ = −t − e`, the difference of the strict transforms of `P_{0,±}`. -/
def uZero : Fin 2 → ℚ := ![-1, -1]

/-- The vertical classes of the two singular fibres. -/
def uVert : Fin 2 → Fin 2 → ℚ := ![uInf, uZero]

/-- **The intersection table** (display (7.2) of the paper). -/
@[montpellier "44, 3"]
theorem verticalForm_table (ε : ℚ) :
    verticalForm ε uInf uInf = 4 * ε ∧ verticalForm ε uZero uZero = 4 * ε ∧
      verticalForm ε uInf uZero = 0 ∧ verticalForm ε tX uInf = 2 * ε ∧
      verticalForm ε tX uZero = -2 * ε ∧ verticalForm ε tX tX = 2 * ε := by
  simp only [verticalForm_apply, uInf, uZero, tX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem gram_uVert (ε : ℚ) :
    gram (verticalForm ε) uVert = (4 * ε) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, uVert, uInf, uZero] <;> ring

theorem inv_gram_uVert {ε : ℚ} (hε : ε * ε = 1) :
    (gram (verticalForm ε) uVert)⁻¹ = (4 * ε)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h4 : (4 * ε) ≠ 0 := by
    intro h; have : ε = 0 := by linarith
    rw [this] at hε; norm_num at hε
  rw [gram_uVert]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ h4, one_smul]

theorem isUnit_det_gram_uVert {ε : ℚ} (hε : ε * ε = 1) :
    IsUnit (gram (verticalForm ε) uVert).det := by
  rw [gram_uVert, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  refine isUnit_iff_ne_zero.2 (pow_ne_zero _ ?_)
  intro h; have : ε = 0 := by linarith
  rw [this] at hε; norm_num at hε

/-- **The admissible correction of `t` is `0`**: `t − ½u_∞ + ½u₀ = 0`, so `t` is itself a rational
vertical cycle. -/
@[montpellier "44, 3"]
theorem corr_t_eq_zero {ε : ℚ} (hε : ε * ε = 1) : corr (verticalForm ε) uVert tX = 0 := by
  have hl : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  rw [corr, inv_gram_uVert hε]
  funext i
  fin_cases i <;>
    simp [col, uVert, uInf, uZero, tX, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
  field_simp
  ring

/-- **The corrected square** through the Gram correction: `t² − aᵀG⁻¹a = 2ε − (ε + ε) = 0`, each
singular fibre contributing `ε`. -/
@[montpellier "44, 3"]
theorem corrected_square {ε : ℚ} (hε : ε * ε = 1) :
    ((gram (verticalForm ε) uVert)⁻¹ *ᵥ col (verticalForm ε) uVert tX) ⬝ᵥ
        col (verticalForm ε) uVert tX = ε + ε ∧
      verticalForm ε (corr (verticalForm ε) uVert tX) (corr (verticalForm ε) uVert tX) =
        verticalForm ε tX tX - (ε + ε) := by
  have hl : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  have hterm : ((gram (verticalForm ε) uVert)⁻¹ *ᵥ col (verticalForm ε) uVert tX) ⬝ᵥ
      col (verticalForm ε) uVert tX = ε + ε := by
    rw [inv_gram_uVert hε]
    simp [col, uVert, uInf, uZero, tX, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
    field_simp
    ring
  refine ⟨hterm, ?_⟩
  rw [form_corr_corr (verticalForm ε) uVert (fun x y => by simp only [verticalForm_apply]; ring)
    (isUnit_det_gram_uVert hε), hterm]

/-- **Theorem A, the numbers**: with `ε = (−1)^m`, the signed square is `ε · t² = 2`, each singular
fibre contributes `ε · ε = 1`, and the corrected identity is `0 = 2 − (1 + 1)`. -/
@[montpellier "44, 3"]
theorem quadric_identity (m : ℕ) :
    ((-1 : ℚ) ^ m) * verticalForm ((-1) ^ m) tX tX = 2 ∧
      ((-1 : ℚ) ^ m) * verticalForm ((-1) ^ m) (corr (verticalForm ((-1) ^ m)) uVert tX)
        (corr (verticalForm ((-1) ^ m)) uVert tX) = 0 := by
  have hε : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_⟩
  · rw [(verticalForm_table _).2.2.2.2.2]
    linear_combination 2 * hε
  · rw [corr_t_eq_zero hε]
    simp

end Literature.Alderliefste2612_02987
