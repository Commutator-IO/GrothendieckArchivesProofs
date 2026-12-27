/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.LinearAlgebra.Folder140_3
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 150, 157, 162, 217–224: the matrix attached to an automorphism

The « calcul adélique » of *La Longue Marche à travers la théorie de Galois* takes place in
`GL(2, Ẑ)`. The statements here hold over any commutative ring `R`. The matrices of `σ_∞`, `ρ` and
`ε_0 = σ_∞ ρ` are `(0, -1; 1, 0)`, `(0, 1; -1, 1)` and `(1, -1; 0, 1)`, and `l_0 = ε_0²`.

## What is proved

* `exists_borel`, `exists_borel_comm`: pages 218–220. For `ξ`, `η` in `SL(2, R)` with (150), (152)
  and `ξ = η l_1^ν`, the element `μ = 2 ν + 1` is invertible and `(ξ, η) = ([u, ρ], [u, σ_∞])` for
  `u = (μ, M; 0, 1)`, formulas (155), (160), (163 bis). `borel_eq_of_rho`: `ξ` determines `u`, even
  up to sign. `borel_mul_transpose`: formula (161).
* `comm_cocycle`: page 223, the relation (171) of 1-cocycles.
* `theoreme_p150`: page 150, the multiplier in terms of `ξ` or of `φ`.
* `theoreme_p157`: page 157, the matrix (75) and its properties (76)–(78). `eq_mat75`: it is the
  only one, page 158.
* `IsData162.eqs`, `exists_isData162`, `congr_four`, `congr_three`: page 162, the proposition, with
  (85), (86) and (87).

On page 218 the sign in `η = ± ᵗη` is settled by a congruence modulo `2`; here (152) is a
hypothesis. On page 217 formula (150) comes from (147) by a congruence modulo `2`; here it is a
hypothesis as well. `Folder140_3GL2` obtains both from the conjugacy of the elements of order `2`
and `3`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 149–150, 157, 162, 217–224; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R : Type*} [CommRing R]

/-! ### The matrices of `σ_∞`, `ρ`, `ε_0` and the group `𝓑` -/

/-- Page 223, (169): the matrix `(μ, M; 0, 1)` of the group `𝓑`. -/
def borel (μ : Rˣ) (M : R) : GL (Fin 2) R where
  val := !![(μ : R), M; 0, 1]
  inv := !![((μ⁻¹ : Rˣ) : R), -(((μ⁻¹ : Rˣ) : R) * M); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The one-parameter subgroup `ε_0^x = (1, -x; 0, 1)`; `l_0^n = ε_0^{2n}`. -/
def epsG (x : R) : GL (Fin 2) R := borel 1 (-x)

/-- The matrix `(0, -1; 1, 0)` of `σ_∞`, up to sign. -/
def sigG : GL (Fin 2) R where
  val := !![0, -1; 1, 0]
  inv := !![0, 1; -1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `(0, 1; -1, 1)` of `ρ`. -/
def rhoG : GL (Fin 2) R where
  val := rho (-1) 1
  inv := !![1, -1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rho, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rho, Matrix.mul_apply, Fin.sum_univ_two]

lemma borel_val (μ : Rˣ) (M : R) : (borel μ M).val = !![(μ : R), M; 0, 1] := rfl

lemma borel_inv_val (μ : Rˣ) (M : R) :
    (borel μ M)⁻¹.val = !![((μ⁻¹ : Rˣ) : R), -(((μ⁻¹ : Rˣ) : R) * M); 0, 1] := rfl

lemma epsG_val (x : R) : (epsG x).val = !![1, -x; 0, 1] := rfl

lemma sigG_val : (sigG : GL (Fin 2) R).val = !![0, -1; 1, 0] := rfl

lemma sigG_inv_val : (sigG : GL (Fin 2) R)⁻¹.val = !![0, 1; -1, 0] := rfl

lemma rhoG_val : (rhoG : GL (Fin 2) R).val = !![0, 1; -1, 1] := rfl

lemma rhoG_inv_val : (rhoG : GL (Fin 2) R)⁻¹.val = !![1, -1; 1, 0] := rfl

/-- Two matrices are equal if their coefficients are. -/
lemma glExt {X Y : GL (Fin 2) R} (h1 : X.val 0 0 = Y.val 0 0) (h2 : X.val 0 1 = Y.val 0 1)
    (h3 : X.val 1 0 = Y.val 1 0) (h4 : X.val 1 1 = Y.val 1 1) : X = Y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  exacts [h1, h2, h3, h4]

lemma borel_mul (μ μ' : Rˣ) (M M' : R) :
    borel μ M * borel μ' M' = borel (μ * μ') (μ * M' + M) := by
  apply glExt <;> simp [borel_val, Matrix.mul_apply, Fin.sum_univ_two]

lemma borel_one : borel (1 : Rˣ) 0 = 1 := by
  apply glExt <;> simp [borel_val]

lemma borel_det (μ : Rˣ) (M : R) : (borel μ M).val.det = μ := by
  rw [borel_val, Matrix.det_fin_two_of]
  ring

lemma epsG_add (x y : R) : epsG (x + y) = epsG x * epsG y := by
  rw [epsG, epsG, epsG, borel_mul, one_mul, Units.val_one, one_mul, neg_add_rev]

lemma epsG_zero : epsG (0 : R) = 1 := by rw [epsG, neg_zero, borel_one]

lemma epsG_pow (n : ℕ) (x : R) : epsG x ^ n = epsG (n * x) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, epsG_zero]
  | succ n ih => rw [pow_succ, ih, ← epsG_add, Nat.cast_succ, add_one_mul]

/-- `ε_0 = σ_∞ ρ`. -/
lemma sigG_mul_rhoG : sigG * rhoG = epsG (1 : R) := by
  apply glExt <;> simp [epsG_val, sigG_val, rhoG_val, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigG_sq : (sigG : GL (Fin 2) R) ^ 2 = -1 := by
  rw [sq]
  apply glExt <;> simp [sigG_val, Matrix.mul_apply, Fin.sum_univ_two]

lemma rhoG_cube : (rhoG : GL (Fin 2) R) ^ 3 = -1 := by
  rw [pow_succ, sq]
  apply glExt <;> simp [rhoG_val, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigG_trace : (sigG : GL (Fin 2) R).val.trace = 0 := by
  simp [sigG_val, Matrix.trace_fin_two]

lemma rhoG_trace : (rhoG : GL (Fin 2) R).val.trace = 1 := by
  simp [rhoG_val, Matrix.trace_fin_two]

lemma rhoG_inv_trace : (rhoG : GL (Fin 2) R)⁻¹.val.trace = 1 := by
  simp [-Matrix.coe_units_inv, rhoG_inv_val, Matrix.trace_fin_two]

lemma rhoG_det : (rhoG : GL (Fin 2) R).val.det = 1 := by simp [rhoG_val, Matrix.det_fin_two]

lemma rhoG_inv_det : (rhoG : GL (Fin 2) R)⁻¹.val.det = 1 := by
  simp [-Matrix.coe_units_inv, rhoG_inv_val, Matrix.det_fin_two]

lemma trace_conj (X Y : GL (Fin 2) R) : (X * Y * X⁻¹).val.trace = Y.val.trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]

lemma det_conj_val (X Y : GL (Fin 2) R) : (X * Y * X⁻¹).val.det = Y.val.det := by
  rw [Units.val_mul, Matrix.det_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ### Pages 217–222: the matrix `u_ξ` -/

/-- Pages 218–220, (150)–(160), over any commutative ring: let `A` be of trace `0`, `B` of trace `1`
and determinant `1`, with `A B = ε_0^μ`. Then `μ` is invertible, and `A = u σ_∞ u⁻¹`, `B = u ρ u⁻¹`
for a matrix `u = (μ, M; 0, 1)`. On the pages `A = η σ_∞` and `B = ξ ρ`. -/
@[montpellier "140-3, 218–220"]
theorem exists_borel {A B : GL (Fin 2) R} {m : R} (hA : A.val.trace = 0) (hB : B.val.trace = 1)
    (hB1 : B.val.det = 1) (hAB : A * B = epsG m) :
    ∃ (μ : Rˣ) (M : R), (μ : R) = m ∧ A = borel μ M * sigG * (borel μ M)⁻¹ ∧
      B = borel μ M * rhoG * (borel μ M)⁻¹ := by
  have hA' : A = epsG m * B⁻¹ := eq_mul_inv_of_mul_eq hAB
  have hBi : B⁻¹.val = !![B.val 1 1, -B.val 0 1; -B.val 1 0, B.val 0 0] := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hB1, Ring.inverse_one, one_smul,
      Matrix.adjugate_fin_two]
  rw [Matrix.trace_fin_two] at hB
  rw [Matrix.det_fin_two] at hB1
  have h1 : m * -(B.val 1 0) = 1 := by
    rw [hA', Units.val_mul, hBi, epsG_val, Matrix.trace_fin_two] at hA
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hA
    linear_combination hB - hA
  let μ : Rˣ := ⟨m, -(B.val 1 0), h1, by rw [mul_comm, h1]⟩
  have hμ : (μ : R) = m := rfl
  have hμi : ((μ⁻¹ : Rˣ) : R) = -(B.val 1 0) := rfl
  have h2 : B = borel μ (-(m * B.val 0 0)) * rhoG * (borel μ (-(m * B.val 0 0)))⁻¹ := by
    apply glExt <;>
      simp only [Units.val_mul, borel_val, borel_inv_val, rhoG_val, Matrix.mul_apply, hμ, hμi,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> grind
  refine ⟨μ, _, hμ, ?_, h2⟩
  have h3 : borel μ (-(m * B.val 0 0)) * epsG 1 * (borel μ (-(m * B.val 0 0)))⁻¹ = epsG m := by
    rw [mul_inv_eq_iff_eq_mul, epsG, epsG, borel_mul, borel_mul, mul_one, one_mul, ← hμ]
    congr 1
    simp only [Units.val_one]
    ring
  rw [hA', ← h3, ← sigG_mul_rhoG]
  calc _ = borel μ (-(m * B.val 0 0)) * sigG * (borel μ (-(m * B.val 0 0)))⁻¹ *
        (borel μ (-(m * B.val 0 0)) * rhoG * (borel μ (-(m * B.val 0 0)))⁻¹) * B⁻¹ := by group
    _ = _ := by rw [← h2, mul_inv_cancel_right]

/-- A matrix of `𝓑` is determined by `u ρ u⁻¹`, even up to sign: `u_ξ` is determined by the image of
`ξ` in `SL(2, Ẑ)/{±1}`, pages 220 and 223. -/
theorem borel_eq_of_rho {μ μ' : Rˣ} {M M' : R}
    (h : borel μ M * rhoG * (borel μ M)⁻¹ = borel μ' M' * rhoG * (borel μ' M')⁻¹ ∨
      borel μ M * rhoG * (borel μ M)⁻¹ = -(borel μ' M' * rhoG * (borel μ' M')⁻¹)) :
    μ = μ' ∧ M = M' := by
  have e1 (μ : Rˣ) (M : R) :
      (borel μ M * rhoG * (borel μ M)⁻¹).val 0 0 = -(((μ⁻¹ : Rˣ) : R) * M) := by
    simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, rhoG_val, Matrix.mul_apply,
      Fin.sum_univ_two, mul_comm]
  have e2 (μ : Rˣ) (M : R) : (borel μ M * rhoG * (borel μ M)⁻¹).val 1 0 = -((μ⁻¹ : Rˣ) : R) := by
    simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, rhoG_val, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e3 (μ : Rˣ) (M : R) : (borel μ M * rhoG * (borel μ M)⁻¹).val 1 1 =
      ((μ⁻¹ : Rˣ) : R) * M + 1 := by
    simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, rhoG_val, Matrix.mul_apply,
      Fin.sum_univ_two]
  have key : ((μ⁻¹ : Rˣ) : R) = ((μ'⁻¹ : Rˣ) : R) ∧
      ((μ⁻¹ : Rˣ) : R) * M = ((μ'⁻¹ : Rˣ) : R) * M' := by
    rcases h with h | h
    · have h1 := congr_arg (fun X : GL (Fin 2) R => X.val 0 0) h
      have h2 := congr_arg (fun X : GL (Fin 2) R => X.val 1 0) h
      simp only [e1, e2] at h1 h2
      exact ⟨neg_injective h2, neg_injective h1⟩
    · have h1 := congr_arg (fun X : GL (Fin 2) R => X.val 0 0) h
      have h2 := congr_arg (fun X : GL (Fin 2) R => X.val 1 0) h
      have h3 := congr_arg (fun X : GL (Fin 2) R => X.val 1 1) h
      simp only [Units.val_neg, Matrix.neg_apply, e1, e2, e3] at h1 h2 h3
      have h4 : (2 : R) = 0 := by linear_combination h1 + h3
      exact ⟨by linear_combination -h2 - ((μ'⁻¹ : Rˣ) : R) * h4,
        by linear_combination -h1 - ((μ'⁻¹ : Rˣ) : R) * M' * h4⟩
  have h1 : μ = μ' := inv_injective (Units.ext key.1)
  subst h1
  exact ⟨rfl, (μ⁻¹ : Rˣ).isUnit.mul_left_cancel key.2⟩

/-- Page 220, (156)–(159): for `ξ = (A, B; C, D)` and `η = (R, S; T, U)` in `SL(2)` with
`C + D - B = 1`, `S = T` and `ξ = η l_1^ν`, one has `(2 ν + 1) D = 1`; the pair is
`([u, ρ], [u, σ_∞])` for `u = (μ, μ B; 0, 1)`, `μ = 2 ν + 1`, formulas (160) and (174). -/
@[montpellier "140-3, 220"]
theorem exists_borel_comm {X Y : GL (Fin 2) R} {n : R} (hX : X.val.det = 1)
    (h1 : X.val 1 0 + X.val 1 1 - X.val 0 1 = 1) (h2 : Y.val 0 1 = Y.val 1 0)
    (h3 : X = Y * (sigG * epsG (2 * n) * sigG⁻¹)) :
    ∃ μ : Rˣ, (μ : R) = 2 * n + 1 ∧ (μ : R) * X.val 1 1 = 1 ∧
      X = borel μ (μ * X.val 0 1) * rhoG * (borel μ (μ * X.val 0 1))⁻¹ * rhoG⁻¹ ∧
      Y = borel μ (μ * X.val 0 1) * sigG * (borel μ (μ * X.val 0 1))⁻¹ * sigG⁻¹ := by
  have hY : Y.val 0 0 * Y.val 1 1 - Y.val 0 1 * Y.val 1 0 = 1 := by
    have h4 : (sigG * epsG (2 * n) * sigG⁻¹ : GL (Fin 2) R).val.det = 1 := by
      rw [det_conj_val, epsG_val, Matrix.det_fin_two_of]
      ring
    rw [h3, Units.val_mul, Matrix.det_mul, h4, mul_one, Matrix.det_fin_two] at hX
    exact hX
  have h4 : Y * sigG * Y = sigG := by
    apply glExt <;>
      simp only [Units.val_mul, sigG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      grind
  have h5 : sigG * sigG = (-1 : GL (Fin 2) R) := by rw [← sq, sigG_sq]
  have h6 : (sigG⁻¹ * rhoG : GL (Fin 2) R) = -epsG (1 : R) := by
    rw [inv_mul_eq_iff_eq_mul, mul_neg, ← sigG_mul_rhoG, ← mul_assoc, h5, neg_mul, one_mul,
      neg_neg]
  obtain ⟨μ, M, h7, h8, h9⟩ := exists_borel (A := Y * sigG) (B := X * rhoG) (m := 2 * n + 1)
    (by simp [sigG_val, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h2])
    (by
      simp only [Units.val_mul, rhoG_val, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination h1)
    (by rw [Units.val_mul, Matrix.det_mul, hX, rhoG_det, one_mul])
    (by
      calc Y * sigG * (X * rhoG) = Y * sigG * Y * sigG * epsG (2 * n) * (sigG⁻¹ * rhoG) := by
            rw [h3]; group
        _ = _ := by rw [h4, h5, h6, mul_neg, neg_mul, neg_mul, neg_neg, one_mul, epsG_add])
  have h10 : X = borel μ M * rhoG * (borel μ M)⁻¹ * rhoG⁻¹ := by rw [← h9, mul_inv_cancel_right]
  have h11 : X.val 0 1 = ((μ⁻¹ : Rˣ) : R) * M := by
    rw [h10]
    simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, rhoG_val, rhoG_inv_val,
      Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]
  have h12 : (μ : R) * X.val 0 1 = M := by rw [h11, Units.mul_inv_cancel_left]
  refine ⟨μ, h7, ?_, by rwa [h12], by rw [h12, ← h8, mul_inv_cancel_right]⟩
  rw [h10]
  simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, rhoG_val, rhoG_inv_val, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Page 223, (171), in any group: `u ↦ [u, ρ]` is a cocycle for the action by inner
automorphisms. The page has a factor `(det u)⁻¹` in (170), and leaves it aside since `det` is
multiplicative. -/
@[montpellier "140-3, 223"]
theorem comm_cocycle {G : Type*} [Group G] (u u' r : G) :
    u' * u * r * (u' * u)⁻¹ * r⁻¹ = u' * (u * r * u⁻¹ * r⁻¹) * u'⁻¹ * (u' * r * u'⁻¹ * r⁻¹) := by
  group

/-- Page 220, a margin, (161): `u ᵗu = μ η` for `u = (μ, M; 0, 1)` and `η = [u, σ_∞]`. -/
@[montpellier "140-3, 220"]
theorem borel_mul_transpose (μ : Rˣ) (M : R) :
    (borel μ M).val * (borel μ M).valᵀ =
      (μ : R) • (borel μ M * sigG * (borel μ M)⁻¹ * sigG⁻¹).val := by
  have h1 : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.coe_units_inv, borel_val, borel_inv_val, sigG_val, sigG_inv_val,
      Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-! ### Page 150 -/

/-- Page 150, theorem, (58) and (59), over a commutative ring: let `ξ = (A, B; C, D)` satisfy
`C + D - B = 1` and `φ = (R, S; T, U)` be symmetric, with `ξ = ε l_0^ν φ`, (56). Then `μ D = 1` and
`μ U = ε`, where `μ = 2 ν + 1`. So `ξ` determines `μ`, and `φ` determines it up to sign. -/
@[montpellier "140-3, 149–150"]
theorem theoreme_p150 {X Y : Matrix (Fin 2) (Fin 2) R} {e n : R} (he : e = 1 ∨ e = -1)
    (h1 : X 1 0 + X 1 1 - X 0 1 = 1) (h2 : Y 0 1 = Y 1 0)
    (h3 : X = e • ((epsG (2 * n)).val * Y)) :
    (2 * n + 1) * X 1 1 = 1 ∧ (2 * n + 1) * Y 1 1 = e := by
  subst h3
  simp only [epsG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 ⊢
  rcases he with rfl | rfl
  · constructor <;> linear_combination h1 + h2
  · exact ⟨by linear_combination h1 - h2, by linear_combination h2 - h1⟩

/-! ### Page 157 -/

/-- Page 157, (75): the matrix `μ (t σ_∞ + u) τ_∞^{α₂} = μ (u, ε₂ t; -t, ε₂ u)`. -/
def mat75 (μ e t u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![μ * u, μ * (e * t); -(μ * t), μ * (e * u)]

/-- Page 157, theorem, (76)–(78), over a commutative ring. The hypothesis is `μ (t² + u²) = ε₂`, and
`g` is given by its coefficients. In (77) and (78) the inverse of the matrix is moved to the other
side. -/
@[montpellier "140-3, 157"]
theorem theoreme_p157 {μ e t u : R} (he : e ^ 2 = 1) (h : μ * (t ^ 2 + u ^ 2) = e) :
    (mat75 μ e t u).det = μ ∧
      mat75 μ e t u * sigG.val = e • (sigG.val * mat75 μ e t u) ∧
      mat75 μ e t u * rhoG.val = e • (!![1 + μ * t * (t + u), -(μ * t ^ 2);
        μ * u * (t + u) - 1, 1 - μ * u * t] * rhoG.val * mat75 μ e t u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mat75, Matrix.det_fin_two_of]
    linear_combination μ * e * h + μ * he
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat75, sigG_val, Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat75, rhoG_val, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

lemma sign_sq {e : R} (h : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases h with rfl | rfl <;> ring

lemma inv_val_of_det {X : GL (Fin 2) R} {e : R} (he : e * e = 1) (h : X.val.det = e) :
    X⁻¹.val = !![e * X.val 1 1, -(e * X.val 0 1); -(e * X.val 1 0), e * X.val 0 0] := by
  have h1 : Ring.inverse e = e := Ring.inverse_unit (⟨e, e, he, he⟩ : Rˣ)
  rw [Matrix.coe_units_inv, Matrix.inv_def, h, h1, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Page 157, the converse, which gives the canonical matrix of page 158. Let `f = (r, s; t, u)` be
of determinant `1` and `v = f⁻¹ (μ, M; 0, 1)`. If `v σ_∞ = ε₂ σ_∞ v`, then `v` is the matrix (75),
and `μ (t² + u²) = ε₂`. -/
@[montpellier "140-3, 157–158"]
theorem eq_mat75 {f : GL (Fin 2) R} (hf : f.val.det = 1) {μ : Rˣ} {M e : R} (he : e ^ 2 = 1)
    (h : (f⁻¹ * borel μ M).val * sigG.val = e • (sigG.val * (f⁻¹ * borel μ M).val)) :
    (f⁻¹ * borel μ M).val = mat75 (μ : R) e (f.val 1 0) (f.val 1 1) ∧
      (μ : R) * (f.val 1 0 ^ 2 + f.val 1 1 ^ 2) = e := by
  have hfi := inv_val_of_det (one_mul 1) hf
  have h5 : (f⁻¹ * borel μ M).val.det = μ := by
    rw [Units.val_mul, Matrix.det_mul, borel_det, Matrix.coe_units_inv, Matrix.det_nonsing_inv, hf,
      Ring.inverse_one, one_mul]
  have h1 : (f⁻¹ * borel μ M).val 0 0 = μ * f.val 1 1 := by
    rw [Units.val_mul, hfi, borel_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have h2 : (f⁻¹ * borel μ M).val 1 0 = -(μ * f.val 1 0) := by
    rw [Units.val_mul, hfi, borel_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  generalize (f⁻¹ * borel μ M).val = V at h h1 h2 h5
  have h3 := congr_fun (congr_fun h 0) 0
  have h4 := congr_fun (congr_fun h 1) 0
  simp only [sigG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h3 h4
  have h6 : V = mat75 (μ : R) e (f.val 1 0) (f.val 1 1) := by
    rw [Matrix.eta_fin_two V, mat75, h1, h2, show V 0 1 = μ * (e * f.val 1 0) by
      linear_combination h3 - e * h2, show V 1 1 = μ * (e * f.val 1 1) by
      linear_combination h4 + e * h1]
  refine ⟨h6, ?_⟩
  rw [h6, mat75, Matrix.det_fin_two_of] at h5
  have h8 : e * ((μ : R) * (f.val 1 0 ^ 2 + f.val 1 1 ^ 2)) = 1 :=
    μ.isUnit.mul_left_cancel (by linear_combination h5)
  linear_combination e * h8 - (μ : R) * (f.val 1 0 ^ 2 + f.val 1 1 ^ 2) * he

/-- Pages 157 and 162, (87): `ε₂ ≡ μ` modulo `4`. -/
@[montpellier "140-3, 157", montpellier "140-3, 162"]
theorem congr_four (π : R →+* ZMod 4) {μ e t u : R} (he : e = 1 ∨ e = -1)
    (h : μ * (t ^ 2 + u ^ 2) = e) : π μ = π e := by
  have h1 := congr_arg π h
  rw [map_mul, map_add, map_pow, map_pow] at h1
  have key : ∀ m t u e : ZMod 4, (e = 1 ∨ e = -1) → m * (t ^ 2 + u ^ 2) = e → m = e := by decide
  refine key _ _ _ _ ?_ h1
  rcases he with rfl | rfl
  · exact .inl (map_one π)
  · exact .inr (by rw [map_neg, map_one])

/-- Page 162, (87): `ε₃ ≡ μ` modulo `3`. -/
@[montpellier "140-3, 162"]
theorem congr_three (π : R →+* ZMod 3) {μ e c d : R} (he : e = 1 ∨ e = -1)
    (h : μ * (c ^ 2 + c * d + d ^ 2) = e) : π μ = π e := by
  have h1 := congr_arg π h
  rw [map_mul, map_add, map_add, map_mul, map_pow, map_pow] at h1
  have key : ∀ m c d e : ZMod 3, (e = 1 ∨ e = -1) → m * (c ^ 2 + c * d + d ^ 2) = e → m = e := by
    decide
  refine key _ _ _ _ ?_ h1
  rcases he with rfl | rfl
  · exact .inl (map_one π)
  · exact .inr (by rw [map_neg, map_one])

/-! ### Page 162 -/

/-- Page 162: the data `α_0 = (a, b; c, d)` and `f = (r, s; t, u)`, with `det α_0 = ε₃`, `det f = 1`
and `α_0 ρ(α_0)⁻¹ = ε₂ l_0^ν (f σ_∞(f)⁻¹)`. -/
structure IsData162 (α f : GL (Fin 2) R) (e₂ e₃ n : R) : Prop where
  /-- `ε₂ = ±1` -/
  sign₂ : e₂ = 1 ∨ e₂ = -1
  /-- `ε₃ = ±1` -/
  sign₃ : e₃ = 1 ∨ e₃ = -1
  /-- `a d - b c = ε₃` -/
  detα : α.val.det = e₃
  /-- `r u - s t = 1` -/
  detf : f.val.det = 1
  /-- the relation -/
  rel : (α * rhoG * α⁻¹ * rhoG⁻¹).val =
    e₂ • (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹)).val

lemma rel162_iff (α f : GL (Fin 2) R) (e₂ n : R) :
    (α * rhoG * α⁻¹ * rhoG⁻¹).val = e₂ • (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹)).val ↔
      (α * rhoG * α⁻¹).val = -e₂ • (epsG (2 * n) * (f * sigG * f⁻¹) * epsG 1).val := by
  have h1 : (sigG⁻¹ * rhoG : GL (Fin 2) R) = -epsG (1 : R) := by
    rw [inv_mul_eq_iff_eq_mul, mul_neg, ← sigG_mul_rhoG, ← mul_assoc, ← sq, sigG_sq, neg_mul,
      one_mul, neg_neg]
  have h2 : (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹) * rhoG).val =
      -(epsG (2 * n) * (f * sigG * f⁻¹) * epsG 1).val := by
    rw [← Units.val_neg, ← mul_neg, ← h1]
    congr 1
    group
  have h3 : (α * rhoG * α⁻¹).val = (α * rhoG * α⁻¹ * rhoG⁻¹).val * rhoG.val := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  rw [h3, neg_smul, ← smul_neg, ← h2, Units.val_mul _ rhoG, ← Matrix.smul_mul]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h4 : (α * rhoG * α⁻¹ * rhoG⁻¹).val * rhoG.val * rhoG⁻¹.val =
      e₂ • (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹)).val * rhoG.val * rhoG⁻¹.val := by rw [h]
  have h5 : (rhoG : GL (Fin 2) R).val * rhoG⁻¹.val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rwa [Matrix.mul_assoc, h5, Matrix.mul_assoc, h5, Matrix.mul_one, Matrix.mul_one] at h4

/-- Page 162, proposition, the necessity, and (86): for data as above with `μ = 2 ν + 1`,
`μ (t² + u²) = ε₂` and `μ (c² + c d + d²) = ε₃`. So `c² + c d + d²` is `±(t² + u²)` and is a unit,
(85), and `ε₂` determines `ε₃` and `μ`. In (86) the page writes `u²` for `d²`, a slip: (85) has
`d²`. -/
@[montpellier "140-3, 162"]
theorem IsData162.eqs {α f : GL (Fin 2) R} {e₂ e₃ n : R} (h : IsData162 α f e₂ e₃ n) :
    (2 * n + 1) * (f.val 1 0 ^ 2 + f.val 1 1 ^ 2) = e₂ ∧
      (2 * n + 1) * (α.val 1 0 ^ 2 + α.val 1 0 * α.val 1 1 + α.val 1 1 ^ 2) = e₃ := by
  have h1 := (rel162_iff α f e₂ n).1 h.rel
  have e2 := sign_sq h.sign₂
  have e3 := sign_sq h.sign₃
  have ht := congr_arg Matrix.trace h1
  have hl := congr_fun (congr_fun h1 1) 0
  rw [trace_conj, rhoG_trace] at ht
  simp only [Units.val_mul, Matrix.trace_fin_two, inv_val_of_det e3 h.detα,
    inv_val_of_det (one_mul 1) h.detf, epsG_val, sigG_val, rhoG_val,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at ht hl
  have h2 : (2 * n + 1) * (f.val 1 0 ^ 2 + f.val 1 1 ^ 2) = e₂ := by grind
  exact ⟨h2, by grind⟩

/-- Page 162, proposition, the sufficiency: let `c² + c d + d² = ±(t² + u²)` be a unit, (85). For
each choice of the sign `ε₂` there are data with the second rows `(c, d)` and `(t, u)`. The
hypothesis `h2`, that a unit is of the form `2 ν + 1`, holds in `Ẑ`. -/
@[montpellier "140-3, 162"]
theorem exists_isData162 (h2 : ∀ μ : Rˣ, ∃ n : R, (μ : R) = 2 * n + 1) {c d t u : R}
    (hu : IsUnit (t ^ 2 + u ^ 2))
    (h : c ^ 2 + c * d + d ^ 2 = t ^ 2 + u ^ 2 ∨ c ^ 2 + c * d + d ^ 2 = -(t ^ 2 + u ^ 2)) {e₂ : R}
    (he : e₂ = 1 ∨ e₂ = -1) :
    ∃ (α f : GL (Fin 2) R) (e₃ n : R), IsData162 α f e₂ e₃ n ∧ α.val 1 0 = c ∧ α.val 1 1 = d ∧
      f.val 1 0 = t ∧ f.val 1 1 = u := by
  obtain ⟨N, hN⟩ := hu
  have ee := sign_sq he
  let ε : Rˣ := ⟨e₂, e₂, ee, ee⟩
  obtain ⟨n, hn⟩ := h2 (ε * N⁻¹)
  have hi : (N : R) * ((N⁻¹ : Rˣ) : R) = 1 := N.mul_inv
  rw [Units.val_mul, show (ε : R) = e₂ from rfl] at hn
  generalize ((N⁻¹ : Rˣ) : R) = K at hn hi
  generalize (N : R) = N at hN hi
  -- `δ = ±1` is the sign in (85)
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ : R, (δ = 1 ∨ δ = -1) ∧ c ^ 2 + c * d + d ^ 2 = δ * N := by
    rcases h with h | h
    · exact ⟨1, .inl rfl, by rw [h, hN, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, hN, neg_one_mul]⟩
  have dd := sign_sq hδ
  have h3 : e₂ * δ = 1 ∨ e₂ * δ = -1 := by
    rcases he with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
  let α' : Matrix (Fin 2) (Fin 2) R :=
    !![e₂ * K * (c + d) - 2 * n * c, -(e₂ * K * c) - 2 * n * d; c, d]
  let f' : Matrix (Fin 2) (Fin 2) R := !![K * u, -(K * t); t, u]
  have hα : α'.det = e₂ * δ := by
    rw [Matrix.det_fin_two_of]
    linear_combination e₂ * K * hδN + e₂ * δ * hi
  have hf : f'.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination -K * hN + hi
  let α : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' α' (by
    rw [hα]
    exact IsUnit.of_mul_eq_one _ (sign_sq h3))
  let f : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' f' (by rw [hf]; exact isUnit_one)
  have hαv : α.val = α' := rfl
  have hfv : f.val = f' := rfl
  refine ⟨α, f, e₂ * δ, n, ⟨he, h3, hα, hf, (rel162_iff ..).2 ?_⟩, rfl, rfl, rfl, rfl⟩
  have hαi := inv_val_of_det (sign_sq h3) (X := α) hα
  have hfi := inv_val_of_det (one_mul 1) (X := f) hf
  ext i j
  simp only [Units.val_mul, hαi, hfi, hαv, hfv, epsG_val, sigG_val, rhoG_val, α', f']
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    grind

end Grothendieck.Folder140_3
