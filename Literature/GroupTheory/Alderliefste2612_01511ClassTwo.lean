/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511Words

/-!
# Alderliefste, hexagon:2612.01511, Theorem 2: the lift of class two

The source, the notations and what is not checked are in `Alderliefste2612_01511Main`.
`P : Powers A G` gives powers with exponents in a compact ring `A`
in which `ℤ` is dense, and `ρ`, `σ` satisfy `IsMarked`: the relations of `C/γ₃`.

## Main results

* `cube`: `y^k (x⁻¹ y⁻¹)^k x^k = c^q` with `2 q = k (k + 1)`, the formula of the proof.
* `displacement`: if `(c^t y^k ρ)³ = ω`, then `24 t = 1 - (1 + 2 k)²`, when the powers of `c` have
  distinct exponents.
* `lift`: conversely, with this `t` the pair `c^t y^k ρ`, `c^t ω^k σ` satisfies all the relations.
  Its words `x`, `y`, `c` are `x^μ`, `y^μ`, `c^(μ²)` with `μ = 1 + 2 k` (`cuspX_lift`, `cuspY_lift`,
  `cuspC_lift`).
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (P : Powers A G) {ρ σ : G}

local infixr:80 " ^ᴬ " => P.pow

/-- `c^t y^k ρ`, the image of `ρ` under the lift of multiplier `1 + 2 k` and displacement `t`. -/
def liftRho (ρ σ : G) (k t : A) : G := cuspC ρ σ ^ᴬ t * cuspY ρ σ ^ᴬ k * ρ

/-- `c^t ω^k σ`, the image of `σ` under the lift of multiplier `1 + 2 k` and displacement `t`. -/
def liftSigma (ρ σ : G) (k t : A) : G := cuspC ρ σ ^ᴬ t * (ρ ^ 3) ^ᴬ k * σ

namespace IsMarked

lemma sigma_pow_c (h : IsMarked ρ σ) (a : A) :
    σ * cuspC ρ σ ^ᴬ a = (cuspC ρ σ ^ᴬ a)⁻¹ * σ := by
  rw [P.mul_pow_eq h.sigma_c, P.inv_pow]

/-- The square relation is respected, for all exponents. -/
lemma liftSigma_sq (h : IsMarked ρ σ) (k t : A) : liftSigma P ρ σ k t ^ 2 = ρ ^ 3 := by
  have h1 := h.sigma_pow_c P t
  have h2 := P.commute_pow_right h.omega_sigma.symm k
  have h3 := P.commute_pow h.omega_c k t
  have h4 : (ρ ^ 3) ^ᴬ k * (ρ ^ 3) ^ᴬ k = 1 := by
    rw [← P.mul_pow (Commute.refl _), h.omega_sq, P.one_pow]
  rw [liftSigma]
  generalize cuspC ρ σ ^ᴬ t = C at *
  calc (C * (ρ ^ 3) ^ᴬ k * σ) ^ 2 =
      C * ((ρ ^ 3) ^ᴬ k * ((σ * C) * (ρ ^ 3) ^ᴬ k)) * σ := by rw [sq]; group
    _ = C * ((ρ ^ 3) ^ᴬ k * C⁻¹) * (σ * (ρ ^ 3) ^ᴬ k) * σ := by rw [h1]; group
    _ = (ρ ^ 3) ^ᴬ k * (ρ ^ 3) ^ᴬ k * σ ^ 2 := by rw [h3.inv_right.eq, h2.eq, sq]; group
    _ = ρ ^ 3 := by rw [h4, one_mul, h.sq_eq]

/-- `x^k = ω^k e₀^(2k)`. -/
lemma x_pow (h : IsMarked ρ σ) (k : A) :
    cuspX ρ σ ^ᴬ k = (ρ ^ 3) ^ᴬ k * (σ * ρ) ^ᴬ (2 * k) := by
  rw [cuspX, P.mul_pow ((h.omega_sigma.mul_right h.omega_rho).pow_right 2), P.pow_mul, P.pow_two,
    sq]

/-- `y^k = ω^k e₁^(2k)`. -/
lemma y_pow (h : IsMarked ρ σ) (k : A) :
    cuspY ρ σ ^ᴬ k = (ρ ^ 3) ^ᴬ k * (ρ * σ) ^ᴬ (2 * k) := by
  rw [cuspY, P.mul_pow ((h.omega_rho.mul_right h.omega_sigma).pow_right 2), P.pow_mul, P.pow_two,
    sq]

/-- The first cusp is raised to the power `1 + 2 k`, for all `t`. -/
lemma liftSigma_mul_liftRho (h : IsMarked ρ σ) (k t : A) :
    liftSigma P ρ σ k t * liftRho P ρ σ k t = (σ * ρ) ^ᴬ (1 + 2 * k) := by
  have h1 := h.sigma_pow_c P t
  have h3 := P.commute_pow h.omega_c k t
  have h2 : σ * cuspY ρ σ ^ᴬ k = cuspX ρ σ ^ᴬ k * σ := P.mul_pow_eq h.sigma_y k
  have h4 := P.pow_two_mul h.omega_sq k
  have h5 := P.commute_pow_pow (σ * ρ) (2 * k) 1
  rw [two_mul, P.pow_add] at h4
  rw [liftSigma, liftRho, add_comm, P.pow_add, P.pow_one]
  rw [P.pow_one] at h5
  generalize cuspC ρ σ ^ᴬ t = C at *
  calc C * (ρ ^ 3) ^ᴬ k * σ * (C * cuspY ρ σ ^ᴬ k * ρ) =
      C * (ρ ^ 3) ^ᴬ k * (σ * C) * cuspY ρ σ ^ᴬ k * ρ := by group
    _ = C * ((ρ ^ 3) ^ᴬ k * C⁻¹) * (σ * cuspY ρ σ ^ᴬ k) * ρ := by rw [h1]; group
    _ = ((ρ ^ 3) ^ᴬ k * (ρ ^ 3) ^ᴬ k) * (σ * ρ) ^ᴬ (2 * k) * (σ * ρ) := by
        rw [h3.inv_right.eq, h2, h.x_pow]; group
    _ = _ := by rw [h4, one_mul]

/-- The second cusp is raised to the power `1 + 2 k` up to the factor `c^(2t)`. -/
lemma liftRho_mul_liftSigma (h : IsMarked ρ σ) (k t : A) :
    liftRho P ρ σ k t * liftSigma P ρ σ k t =
      cuspC ρ σ ^ᴬ (2 * t) * (ρ * σ) ^ᴬ (1 + 2 * k) := by
  have h1 := P.commute_pow_right h.rho_c t
  have h2 := P.commute_pow h.c_y t k
  have h3 := P.commute_pow_right h.omega_rho.symm k
  have h4 := P.pow_two_mul h.omega_sq k
  rw [two_mul, P.pow_add] at h4
  have h5 := P.commute_pow h.omega_y k k
  rw [liftSigma, liftRho, add_comm 1, P.pow_add, P.pow_one, two_mul t, P.pow_add]
  have h6 := h.y_pow P k
  have h7 : (ρ ^ 3) ^ᴬ k * cuspY ρ σ ^ᴬ k = (ρ * σ) ^ᴬ (2 * k) := by
    rw [h6, ← mul_assoc, h4, one_mul]
  rw [← h7]
  generalize cuspC ρ σ ^ᴬ t = C at *
  generalize cuspY ρ σ ^ᴬ k = Y at *
  calc C * Y * ρ * (C * (ρ ^ 3) ^ᴬ k * σ) = C * Y * (ρ * C) * (ρ ^ 3) ^ᴬ k * σ := by group
    _ = C * (Y * C) * (ρ * (ρ ^ 3) ^ᴬ k) * σ := by rw [h1.eq]; group
    _ = C * C * (Y * (ρ ^ 3) ^ᴬ k) * ρ * σ := by rw [← h2.eq, h3.eq]; group
    _ = _ := by rw [← h5.eq]; group

/-- `x^a y^b = c^(ab) y^b x^a`. -/
lemma x_pow_mul_y_pow (h : IsMarked ρ σ) (a b : A) : cuspX ρ σ ^ᴬ a * cuspY ρ σ ^ᴬ b =
    cuspC ρ σ ^ᴬ (a * b) * (cuspY ρ σ ^ᴬ b * cuspX ρ σ ^ᴬ a) := by
  have h1 : cuspY ρ σ * cuspX ρ σ * (cuspY ρ σ)⁻¹ = (cuspC ρ σ)⁻¹ * cuspX ρ σ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, h.x_y, inv_mul_cancel_left]
  have h2 := P.conj_pow (cuspY ρ σ) (cuspX ρ σ) a
  rw [h1, P.mul_pow h.c_x.inv_left, P.inv_pow, mul_inv_eq_iff_eq_mul] at h2
  have h3 : cuspX ρ σ ^ᴬ a * cuspY ρ σ * (cuspX ρ σ ^ᴬ a)⁻¹ =
      cuspC ρ σ ^ᴬ a * cuspY ρ σ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, h2]
    group
  have h4 := P.conj_pow (cuspX ρ σ ^ᴬ a) (cuspY ρ σ) b
  rw [h3, P.mul_pow (P.commute_pow_right h.c_y.symm a).symm, ← P.pow_mul,
    mul_inv_eq_iff_eq_mul] at h4
  rw [h4, mul_assoc]

section Compact

variable [CompactSpace A] [T2Space A]

/-- The formula of the proof of Theorem 2 for `y^k (x⁻¹ y⁻¹)^k x^k`, for all exponents. -/
lemma cube (h : IsMarked ρ σ) (k : A) : ∃ q : A, 2 * q = k * (k + 1) ∧
    cuspY ρ σ ^ᴬ k * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ k * cuspX ρ σ ^ᴬ k =
      cuspC ρ σ ^ᴬ q := by
  let s : Set (A × A) := {p | 2 * p.2 = p.1 * (p.1 + 1) ∧
    cuspY ρ σ ^ᴬ p.1 * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ p.1 * cuspX ρ σ ^ᴬ p.1 =
      cuspC ρ σ ^ᴬ p.2}
  have h1 : IsClosed s := by
    refine IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq ?_ ?_)
    · exact (((P.continuous_pow _).comp continuous_fst).mul
        ((P.continuous_pow _).comp continuous_fst)).mul ((P.continuous_pow _).comp continuous_fst)
    · exact (P.continuous_pow _).comp continuous_snd
  have h2 : k ∈ Prod.fst '' s := by
    refine P.ind (p := fun k => k ∈ Prod.fst '' s)
      (h1.isCompact.image continuous_fst).isClosed (fun n => ?_) k
    obtain ⟨q, hq, h3⟩ := h.cube_int n
    refine ⟨(n, q), ⟨?_, ?_⟩, rfl⟩
    · have h4 := congr_arg (Int.cast : ℤ → A) hq
      push_cast at h4
      exact h4
    · simpa only [P.pow_intCast] using h3
  obtain ⟨⟨k', q⟩, h3, rfl⟩ := h2
  exact ⟨q, h3⟩

/-- The cube of the image of `ρ`. -/
lemma liftRho_cube (h : IsMarked ρ σ) (k : A) : ∃ q : A, 2 * q = k * (k + 1) ∧
    ∀ t, liftRho P ρ σ k t ^ 3 = cuspC ρ σ ^ᴬ (3 * t + q) * ρ ^ 3 := by
  obtain ⟨q, hq, h1⟩ := h.cube P k
  refine ⟨q, hq, fun t => ?_⟩
  have h2 := P.commute_pow_right h.rho_c t
  have h3 := P.commute_pow h.c_y t k
  have h4 : ρ * cuspY ρ σ ^ᴬ k = ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ k * ρ :=
    P.mul_pow_eq h.rho_y k
  have h5 : ρ * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ k = cuspX ρ σ ^ᴬ k * ρ :=
    P.mul_pow_eq h.rho_xy k
  have h6 : cuspC ρ σ ^ᴬ (3 * t) = (cuspC ρ σ ^ᴬ t) ^ 3 := by
    rw [mul_comm, P.pow_mul]; exact_mod_cast P.pow_intCast _ 3
  rw [liftRho, mul_assoc, (h3.mul_right h2.symm).mul_pow, P.pow_add, h6, ← h1, mul_assoc]
  congr 1
  generalize cuspY ρ σ ^ᴬ k = Y at *
  calc (Y * ρ) ^ 3 = Y * (ρ * Y) * (ρ * Y) * ρ := by rw [pow_succ, sq]; group
    _ = Y * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ k *
        (ρ * ((cuspX ρ σ)⁻¹ * (cuspY ρ σ)⁻¹) ^ᴬ k) * ρ * ρ := by rw [h4]; group
    _ = _ := by rw [h5, pow_succ, sq]; group

section TorsionFree

variable [IsAddTorsionFree A]

lemma _root_.Literature.Alderliefste2612_01511.eq_zero_of_natCast_mul {A : Type*} [Ring A]
    [IsAddTorsionFree A] {n : ℕ} (hn : n ≠ 0) {a : A} (h : (n : A) * a = 0) : a = 0 :=
  (nsmul_eq_zero_iff_right hn).1 (by rwa [nsmul_eq_mul])

/-- The relations hold for the images when `24 t = 1 - (1 + 2 k)²`. -/
lemma liftRho_cube_eq (h : IsMarked ρ σ) {k t : A} (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) :
    liftRho P ρ σ k t ^ 3 = ρ ^ 3 := by
  obtain ⟨q, hq, h1⟩ := h.liftRho_cube P k
  have h2 : 3 * t + q = 0 := eq_zero_of_natCast_mul (n := 8) (by norm_num) (by
    push_cast; linear_combination ht + 4 * hq)
  rw [h1, h2, P.pow_zero, one_mul]

omit [IsAddTorsionFree A] in
/-- **Theorem 2, the displacement.** If `c^a = 1` only for `a = 0`, the cubic relation holds for the
image of `ρ` only when `24 t = 1 - μ²`, `μ = 1 + 2 k`. -/
theorem displacement (h : IsMarked ρ σ) (hc : ∀ a : A, cuspC ρ σ ^ᴬ a = 1 → a = 0) {k t : A}
    (h1 : liftRho P ρ σ k t ^ 3 = ρ ^ 3) : 24 * t = 1 - (1 + 2 * k) ^ 2 := by
  obtain ⟨q, hq, h2⟩ := h.liftRho_cube P k
  have h3 := hc _ (mul_eq_right.1 ((h2 t).symm.trans h1))
  linear_combination 8 * h3 - 4 * hq

variable {k t : A}

/-- The image of `x` is `x^μ`. -/
lemma cuspX_lift (h : IsMarked ρ σ) (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) :
    cuspX (liftRho P ρ σ k t) (liftSigma P ρ σ k t) = cuspX ρ σ ^ᴬ (1 + 2 * k) := by
  rw [cuspX, h.liftRho_cube_eq P ht, h.liftSigma_mul_liftRho, h.x_pow, P.pow_add (ρ ^ 3),
    P.pow_one, P.pow_two_mul h.omega_sq, mul_one, mul_comm 2 (1 + 2 * k), P.pow_mul,
    P.pow_two, sq]

/-- The image of `y` is `y^μ`, although that of `e₁` is `c^(2t) e₁^μ`. -/
lemma cuspY_lift (h : IsMarked ρ σ) (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) :
    cuspY (liftRho P ρ σ k t) (liftSigma P ρ σ k t) = cuspY ρ σ ^ᴬ (1 + 2 * k) := by
  have h1 : (ρ * σ) * cuspC ρ σ = (cuspC ρ σ)⁻¹ * (ρ * σ) := by
    rw [mul_assoc, h.sigma_c, ← mul_assoc, h.rho_c.inv_right.eq, mul_assoc]
  have h2 : (ρ * σ) * cuspC ρ σ ^ᴬ (2 * t) = (cuspC ρ σ ^ᴬ (2 * t))⁻¹ * (ρ * σ) := by
    rw [P.mul_pow_eq h1, P.inv_pow]
  have h3 : (ρ * σ) ^ᴬ (2 * k) * cuspC ρ σ ^ᴬ (2 * t) =
      cuspC ρ σ ^ᴬ (2 * t) * (ρ * σ) ^ᴬ (2 * k) := by
    have h4 : Commute (cuspC ρ σ) ((ρ * σ) * (ρ * σ)) := by
      have h5 := (h.omega_c.symm.inv_right).mul_right h.c_y
      rwa [cuspY, inv_mul_cancel_left, sq] at h5
    rw [P.pow_mul, P.pow_two]
    exact (P.commute_pow h4 _ _).symm.eq
  rw [cuspY, h.liftRho_cube_eq P ht, h.liftRho_mul_liftSigma, h.y_pow, P.pow_add (ρ ^ 3),
    P.pow_one, P.pow_two_mul h.omega_sq, mul_one, mul_comm 2 (1 + 2 * k), P.pow_mul _ (1 + 2 * k),
    P.pow_two]
  congr 1
  rw [add_comm, P.pow_add, P.pow_one]
  generalize cuspC ρ σ ^ᴬ (2 * t) = C at *
  generalize (ρ * σ) ^ᴬ (2 * k) = E at *
  calc (C * (E * (ρ * σ))) ^ 2 = C * E * ((ρ * σ) * C) * E * (ρ * σ) := by rw [sq]; group
    _ = (C * (E * C⁻¹)) * (ρ * σ) * E * (ρ * σ) := by rw [h2]; group
    _ = _ := by rw [(show Commute E C from h3).inv_right.eq]; group

/-- The image of `c` is `c^(μ²)`. -/
lemma cuspC_lift (h : IsMarked ρ σ) (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) :
    cuspC (liftRho P ρ σ k t) (liftSigma P ρ σ k t) = cuspC ρ σ ^ᴬ ((1 + 2 * k) ^ 2) := by
  rw [cuspC, h.cuspX_lift P ht, h.cuspY_lift P ht, h.x_pow_mul_y_pow, sq]
  group

/-- **Theorem 2, the lift.** For `24 t = 1 - μ²` the images of `ρ` and `σ` satisfy the relations of
the quotient of class two. -/
theorem lift (h : IsMarked ρ σ) (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) :
    IsMarked (liftRho P ρ σ k t) (liftSigma P ρ σ k t) where
  sq_eq := by rw [h.liftSigma_sq, h.liftRho_cube_eq P ht]
  pow_four := by rw [show 4 = 2 * 2 from rfl, pow_mul, h.liftSigma_sq, sq, h.omega_sq]
  c_x := by rw [h.cuspC_lift P ht, h.cuspX_lift P ht]; exact P.commute_pow h.c_x _ _
  c_y := by rw [h.cuspC_lift P ht, h.cuspY_lift P ht]; exact P.commute_pow h.c_y _ _

end TorsionFree

end Compact

end IsMarked

end Literature.Alderliefste2612_01511
