/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511Powers

/-!
# Alderliefste, hexagon:2612.01511: words in `ρ`, `σ` when the commutator of the cusps is central

Tools for `Alderliefste2612_01511ClassTwo`; the source is in `Alderliefste2612_01511Main`. `ρ`, `σ`
are elements of a group with `σ² = ρ³ = ω`, `ω² = 1`, and
`e₀ = σ ρ`, `e₁ = ρ σ`, `x = ω e₀²`, `y = ω e₁²`, `c = x y x⁻¹ y⁻¹`, as in § 1 of the paper.

## Main results

* `rho_x`, `rho_y`, `sigma_x`, `sigma_y`: the word identities (1) of the paper.
* `IsMarked`: these relations, and `c` commutes with `x` and `y`. These are the relations of
  `C/γ₃`, the quotient of class two (`Alderliefste2612_01511Profinite`).
* `IsMarked.cube_int`: `y^k (x⁻¹ y⁻¹)^k x^k = c^(k (k + 1) / 2)` for `k ∈ ℤ`, the formula of the
  proof of Theorem 2.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

section Words

variable {G : Type*} [Group G]

/-- The element `x = ω e₀²`, with `ω = ρ³` and `e₀ = σ ρ`. -/
def cuspX (ρ σ : G) : G := ρ ^ 3 * (σ * ρ) ^ 2

/-- The element `y = ω e₁²`, with `ω = ρ³` and `e₁ = ρ σ`. -/
def cuspY (ρ σ : G) : G := ρ ^ 3 * (ρ * σ) ^ 2

/-- The commutator `c = x y x⁻¹ y⁻¹`. -/
def cuspC (ρ σ : G) : G := cuspX ρ σ * cuspY ρ σ * (cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹

/-- The relations of `SL(2, ℤ)`: `σ² = ρ³` is of order two (it may be `1` here). -/
structure IsSL (ρ σ : G) : Prop where
  /-- `σ² = ρ³` -/
  sq_eq : σ ^ 2 = ρ ^ 3
  /-- `σ⁴ = 1` -/
  pow_four : σ ^ 4 = 1

variable {ρ σ : G}

namespace IsSL

lemma omega_sq (h : IsSL ρ σ) : ρ ^ 3 * ρ ^ 3 = 1 := by
  rw [← h.sq_eq, ← pow_add, h.pow_four]

lemma omega_rho (_ : IsSL ρ σ) : Commute (ρ ^ 3) ρ := (Commute.refl ρ).pow_left 3

lemma omega_sigma (h : IsSL ρ σ) : Commute (ρ ^ 3) σ := by
  rw [← h.sq_eq]; exact (Commute.refl σ).pow_left 2

/-- The words in `ρ`, `σ` are reduced by these rules, `w` being `ω`. -/
lemma rules (h : IsSL ρ σ) : ∃ w, w = ρ ^ 3 ∧ σ * σ = w ∧ (∀ t, σ * (σ * t) = w * t) ∧
    ρ * (ρ * ρ) = w ∧ (∀ t, ρ * (ρ * (ρ * t)) = w * t) ∧ ρ * w = w * ρ ∧
    (∀ t, ρ * (w * t) = w * (ρ * t)) ∧ σ * w = w * σ ∧ (∀ t, σ * (w * t) = w * (σ * t)) ∧
    w * w = 1 ∧ (∀ t, w * (w * t) = t) ∧ σ⁻¹ = w * σ ∧ ρ⁻¹ = w * (ρ * ρ) ∧ w⁻¹ = w := by
  have h1 : σ * σ = ρ ^ 3 := by rw [← sq, h.sq_eq]
  have h2 : ρ * (ρ * ρ) = ρ ^ 3 := by rw [pow_succ', pow_two]
  have h3 := h.omega_sq
  have h4 := h.omega_rho.eq
  have h5 := h.omega_sigma.eq
  generalize ρ ^ 3 = w at *
  refine ⟨w, rfl, h1, fun t => ?_, h2, fun t => ?_, h4.symm, fun t => ?_, h5.symm, fun t => ?_,
    h3, fun t => ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, h1]
  · rw [← mul_assoc, ← mul_assoc, mul_assoc ρ, h2]
  · rw [← mul_assoc, ← h4, mul_assoc]
  · rw [← mul_assoc, ← h5, mul_assoc]
  · rw [← mul_assoc, h3, one_mul]
  · exact inv_eq_of_mul_eq_one_left (by rw [mul_assoc, h1, h3])
  · exact inv_eq_of_mul_eq_one_left (by rw [mul_assoc, mul_assoc, h2, h3])
  · exact inv_eq_of_mul_eq_one_left h3

/-- `ρ x ρ⁻¹ = y`. -/
lemma rho_x (h : IsSL ρ σ) : ρ * cuspX ρ σ = cuspY ρ σ * ρ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, cuspY, sq, ← hw, mul_assoc, h]

/-- `σ x σ⁻¹ = y`. -/
lemma sigma_x (h : IsSL ρ σ) : σ * cuspX ρ σ = cuspY ρ σ * σ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, cuspY, sq, ← hw, mul_assoc, h]

/-- `σ y σ⁻¹ = x`. -/
lemma sigma_y (h : IsSL ρ σ) : σ * cuspY ρ σ = cuspX ρ σ * σ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, cuspY, sq, ← hw, mul_assoc, h]

/-- `ρ y ρ⁻¹ = x⁻¹ y⁻¹`. -/
lemma rho_y (h : IsSL ρ σ) :
    ρ * cuspY ρ σ = (cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹ * ρ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, cuspY, sq, ← hw, mul_assoc, h, mul_inv_rev]

/-- `e₀⁻¹ ρ⁻¹ e₀ = x⁻¹ ρ`. -/
lemma conj_rho_inv (h : IsSL ρ σ) :
    (σ * ρ)⁻¹ * ρ⁻¹ * (σ * ρ) = (cuspX ρ σ)⁻¹ * ρ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, sq, ← hw, mul_assoc, h, mul_inv_rev]

/-- `σ ρ σ⁻¹ = x ρ⁻¹`. -/
lemma sigma_rho (h : IsSL ρ σ) : σ * ρ * σ⁻¹ = cuspX ρ σ * ρ⁻¹ := by
  obtain ⟨w, hw, h⟩ := h.rules
  simp only [cuspX, sq, ← hw, mul_assoc, h, mul_one]

lemma omega_x (h : IsSL ρ σ) : Commute (ρ ^ 3) (cuspX ρ σ) :=
  (Commute.refl (ρ ^ 3)).mul_right ((h.omega_sigma.mul_right h.omega_rho).pow_right 2)

lemma omega_y (h : IsSL ρ σ) : Commute (ρ ^ 3) (cuspY ρ σ) :=
  (Commute.refl (ρ ^ 3)).mul_right ((h.omega_rho.mul_right h.omega_sigma).pow_right 2)

lemma e0_x (h : IsSL ρ σ) : Commute (σ * ρ) (cuspX ρ σ) :=
  ((h.omega_sigma.mul_right h.omega_rho).symm).mul_right ((Commute.refl _).pow_right 2)

end IsSL

/-- The relations of the quotient of class two: those of `SL(2, ℤ)`, and `c` commutes with `x` and
`y`. -/
structure IsMarked (ρ σ : G) : Prop extends IsSL ρ σ where
  /-- `c` commutes with `x` -/
  c_x : Commute (cuspC ρ σ) (cuspX ρ σ)
  /-- `c` commutes with `y` -/
  c_y : Commute (cuspC ρ σ) (cuspY ρ σ)

namespace IsMarked

lemma x_y (_ : IsMarked ρ σ) :
    cuspX ρ σ * cuspY ρ σ = cuspC ρ σ * (cuspY ρ σ * cuspX ρ σ) := by
  rw [cuspC]; group

/-- `ρ c ρ⁻¹ = c`. -/
lemma rho_c (h : IsMarked ρ σ) : Commute ρ (cuspC ρ σ) := by
  have h1 : ρ * cuspC ρ σ * ρ⁻¹ = (cuspX ρ σ)⁻¹ * cuspC ρ σ * cuspX ρ σ := by
    have a := mul_inv_eq_iff_eq_mul.2 h.rho_x
    have b := mul_inv_eq_iff_eq_mul.2 h.rho_y
    have e : ρ * cuspC ρ σ * ρ⁻¹ = (ρ * cuspX ρ σ * ρ⁻¹) * (ρ * cuspY ρ σ * ρ⁻¹) *
        (ρ * cuspX ρ σ * ρ⁻¹)⁻¹ * (ρ * cuspY ρ σ * ρ⁻¹)⁻¹ := by rw [cuspC]; group
    rw [e, a, b, cuspC]; group
  rw [mul_assoc (cuspX ρ σ)⁻¹, h.c_x.eq, inv_mul_cancel_left] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- `σ c σ⁻¹ = c⁻¹`. -/
lemma sigma_c (h : IsMarked ρ σ) : σ * cuspC ρ σ = (cuspC ρ σ)⁻¹ * σ := by
  have a := mul_inv_eq_iff_eq_mul.2 h.sigma_x
  have b := mul_inv_eq_iff_eq_mul.2 h.sigma_y
  have e : σ * cuspC ρ σ * σ⁻¹ = (σ * cuspX ρ σ * σ⁻¹) * (σ * cuspY ρ σ * σ⁻¹) *
      (σ * cuspX ρ σ * σ⁻¹)⁻¹ * (σ * cuspY ρ σ * σ⁻¹)⁻¹ := by rw [cuspC]; group
  rw [← mul_inv_eq_iff_eq_mul, e, a, b, cuspC]; group

lemma omega_c (h : IsMarked ρ σ) : Commute (ρ ^ 3) (cuspC ρ σ) := h.rho_c.pow_left 3

/-- `ρ (x⁻¹ y⁻¹) ρ⁻¹ = x`. -/
lemma rho_xy (h : IsMarked ρ σ) :
    ρ * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) = cuspX ρ σ * ρ := by
  have a := mul_inv_eq_iff_eq_mul.2 h.rho_x
  have b := mul_inv_eq_iff_eq_mul.2 h.rho_y
  have e : ρ * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) * ρ⁻¹ =
      (ρ * cuspX ρ σ * ρ⁻¹)⁻¹ * (ρ * cuspY ρ σ * ρ⁻¹)⁻¹ := by group
  rw [← mul_inv_eq_iff_eq_mul, e, a, b]; group

/-- The formula for the cube, for integral exponents. -/
lemma cube_int (h : IsMarked ρ σ) (n : ℤ) : ∃ q : ℤ, 2 * q = n * (n + 1) ∧
    cuspY ρ σ ^ n * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ n * cuspX ρ σ ^ n = cuspC ρ σ ^ q := by
  have hxy := h.x_y
  have hx := h.c_x
  have hy := h.c_y
  generalize cuspX ρ σ = x at *
  generalize cuspY ρ σ = y at *
  generalize cuspC ρ σ = c at *
  have h0 : Commute c (x⁻¹ * y⁻¹) := hx.inv_right.mul_right hy.inv_right
  have h1 : x⁻¹ * y⁻¹ * x = c * y⁻¹ := by
    calc x⁻¹ * y⁻¹ * x = x⁻¹ * y⁻¹ * (x * y) * y⁻¹ := by group
      _ = c * y⁻¹ := by rw [hxy, (hy.mul_right hx).eq]; group
  have h3 : y * (x⁻¹ * y⁻¹) * y⁻¹ = c * (x⁻¹ * y⁻¹) := by
    calc y * (x⁻¹ * y⁻¹) * y⁻¹ = x⁻¹ * (x * y) * x⁻¹ * y⁻¹ * y⁻¹ := by group
      _ = x⁻¹ * c * y⁻¹ := by rw [hxy]; group
      _ = c * (x⁻¹ * y⁻¹) := by rw [← hx.inv_right.eq, mul_assoc]
  have step (n : ℤ) : y ^ (n + 1) * (x⁻¹ * y⁻¹) ^ (n + 1) * x ^ (n + 1) =
      c ^ (n + 1) * (y ^ n * (x⁻¹ * y⁻¹) ^ n * x ^ n) := by
    have h4 : y * (x⁻¹ * y⁻¹) ^ n * y⁻¹ = c ^ n * (x⁻¹ * y⁻¹) ^ n := by
      rw [← conj_zpow, h3, h0.mul_zpow]
    calc y ^ (n + 1) * (x⁻¹ * y⁻¹) ^ (n + 1) * x ^ (n + 1) =
        y ^ n * (y * (x⁻¹ * y⁻¹) ^ n * y⁻¹) * (y * (x⁻¹ * y⁻¹ * x) * x ^ n) := by
          rw [zpow_add_one, zpow_add_one, add_comm n 1, zpow_one_add]; group
      _ = y ^ n * c ^ n * (x⁻¹ * y⁻¹) ^ n * (c * x ^ n) := by
          rw [h4, h1, ← mul_assoc y, ← hy.eq]; group
      _ = c ^ (n + 1) * (y ^ n * (x⁻¹ * y⁻¹) ^ n * x ^ n) := by
          rw [← ((hy.zpow_left n).zpow_right n).eq, mul_assoc (c ^ n * y ^ n), ← mul_assoc _ c,
            ← (h0.zpow_right n).eq, mul_assoc c, mul_assoc (c ^ n), ← mul_assoc (y ^ n) c,
            ← (hy.zpow_right n).eq, zpow_add_one]
          group
  induction n using Int.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, h5⟩ := ih
    exact ⟨n + 1 + q, by linear_combination hq, by
      rw [step, h5, ← zpow_add]⟩
  | pred n ih =>
    obtain ⟨q, hq, h5⟩ := ih
    refine ⟨n + q, by linear_combination hq, ?_⟩
    have h6 := step (-n - 1)
    rw [sub_add_cancel, h5] at h6
    rw [zpow_add, h6, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

end IsMarked

end Words

end Literature.Alderliefste2612_01511
