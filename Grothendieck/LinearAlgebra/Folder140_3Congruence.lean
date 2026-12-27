/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3
import Grothendieck.Attr

/-!
# Folder 140-3, pages 604–607: the sign of `a τ'(a)⁻¹` modulo 4

To decide whether an extension `ℰ` of order 8 is commutative, Grothendieck takes `a = τ' a₀` in
`GL(2, ℤ̂)`, the product of `τ' = (0 1; 1 0)` and `a₀ = cρ + d`, with `ρ = (0 1; −1 1)`, and computes
the sign to which `a τ'(a)⁻¹` is congruent (« C'est le moment de le calculer ! », page 606). Here
`τ'(x)` is the conjugate `τ' x τ'⁻¹`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').

## Main results

* `loopA_eq` (page 604): (96), (97), `a = τ' a₀ = (−c, c+d; d, c)`; `det_loopA`: (98),
  `det a = −(c² + cd + d²)`; `sigma_mul_loopA`: (100), `σa = (−d, −c; −c, c+d)`;
* `sigma_mul_loopA_congr_iff` (pages 605, 606): `σa ≡ (ξ 0; 0 1)` modulo 2, with
  `ξ = c² + cd + d²`, iff `c ≡ 0` and `d ≡ 1` modulo 2;
* `det_congr_three` (page 605): if `μ = det a` is invertible, `μ ≡ −1` modulo 3;
* `conj_loopA₀`, `sq_conj_loopA₀`, `loopA_mul_conj_inv` (page 606): `τ'(cρ + d) = cρ⁻¹ + d`,
  `(cρ⁻¹ + d)² = −(c² + 2cd)ρ + (2cd + d²)`, `a τ'(a)⁻¹ = (cρ⁻¹ + d)²/(c² + cd + d²)`;
* `sq_conj_congr` (page 606): `(cρ⁻¹ + d)² ≡ 1` modulo 4;
* `proposition_p606` (pages 606, 607): **`a τ'(a)⁻¹ ≡ ε₂(ξ)` modulo 4**, where `ε₂(ξ) = ±1` is
  the class of `ξ` modulo 4; `congr_neg_one`: (109), it is `−1` when `ξ ≡ −1`, that is in the
  Lemme of page 605, where `μ = −ξ ≡ 1` modulo 4.

## The ring

The page works over `ℤ̂`. The statements are over a commutative ring `R`; « modulo 4 » is
« after a homomorphism `R → S` with `4 = 0` in `S` » (such as `R → R/4R`), or a homomorphism
`R → ℤ/4` when a sign is wanted. `ℤ̂`, `ℤ₂` and `ℤ` are cases of it.

## On the `τ'` of page 607

At the top of page 607 a parenthesis gives `τ'` as `(−1 0; 0 1)`, where (96) on page 604 has
`(0 1; 1 0)`, the matrix with which the computation of page 606 is made. `proposition_p606` is for
the matrix of (96). `diag_congr` shows that with `(−1 0; 0 1)` as conjugating matrix, and the same
`a`, one finds `−1` modulo 4 for every `ξ`; the two agree in the case of (109), `ξ ≡ −1`. This
comparison is ours.

## What is elsewhere

The congruence modulo `Π̂₀` (108) is `Folder140_3.lemme_p605`, in `Folder140_3EpsilonGL`; the group
`ℰ` and its corollaries (page 601 and after) are in `Folder140_3Epsilon`.
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `a = (−c, c+d; d, c)`, formula (97) of page 604. -/
@[montpellier "140-3, 604"]
def loopA (c d : R) : Matrix (Fin 2) (Fin 2) R := !![-c, c + d; d, c]

/-- `a₀ = cρ + d` with `ρ = (0 1; −1 1)`, formula (96) of page 604. -/
@[montpellier "140-3, 604"]
def loopA₀ (c d : R) : Matrix (Fin 2) (Fin 2) R := c • rho (-1) 1 + d • 1

/-- `τ' = (0 1; 1 0)`, formula (96) of page 604. -/
@[montpellier "140-3, 604"]
def tau' : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

lemma loopA₀_eq (c d : R) : loopA₀ c d = !![d, c; -c, c + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopA₀, rho]

lemma tau'_mul_self : (tau' : Matrix (Fin 2) (Fin 2) R) * tau' = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau']

/-- `τ'⁻¹ = τ'`. -/
lemma tau'_inv : (tau' : Matrix (Fin 2) (Fin 2) R)⁻¹ = tau' := inv_eq_right_inv tau'_mul_self

/-- (96), (97) of page 604: `a = τ' a₀`. -/
@[montpellier "140-3, 604"]
theorem loopA_eq (c d : R) : loopA c d = tau' * loopA₀ c d := by
  rw [loopA₀_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopA, tau']

/-- (98) of page 604: `det a = −(c² + cd + d²)`. -/
@[montpellier "140-3, 604"]
theorem det_loopA (c d : R) : (loopA c d).det = -(c ^ 2 + c * d + d ^ 2) := by
  rw [loopA, det_fin_two_of]
  ring

/-- (100) of page 604: `σa = (−d, −c; −c, c+d)` for `σ = (0 −1; 1 0)`. -/
@[montpellier "140-3, 604"]
theorem sigma_mul_loopA (c d : R) :
    !![0, -1; 1, 0] * loopA c d = !![-d, -c; -c, c + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopA]

/-- (103) of page 605 and the hypothesis of the Proposition of page 606: modulo 2,
`σa ≡ (ξ 0; 0 1)` with `ξ = c² + cd + d²` iff `c ≡ 0` and `d ≡ 1`. -/
@[montpellier "140-3, 606"]
theorem sigma_mul_loopA_congr_iff (π : R →+* S) (h2 : (2 : S) = 0) (c d : R) :
    (!![0, -1; 1, 0] * loopA c d).map π = !![π (c ^ 2 + c * d + d ^ 2), 0; 0, 1] ↔
      π c = 0 ∧ π d = 1 := by
  rw [sigma_mul_loopA]
  constructor
  · intro h
    have h1 : π c = 0 := by simpa using congrFun (congrFun h 0) 1
    have h2 : π c + π d = 1 := by simpa using congrFun (congrFun h 1) 1
    exact ⟨h1, by rwa [h1, zero_add] at h2⟩
  · rintro ⟨hc, hd⟩
    have : (-1 : S) = 1 := by linear_combination -h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hd, this]

/-- The NB in the margin of page 605: if `μ = −(c² + cd + d²)` is invertible, then `μ ≡ −1`
modulo 3. -/
@[montpellier "140-3, 605"]
theorem det_congr_three (π : R →+* ZMod 3) (c d : R) (h : IsUnit (-(c ^ 2 + c * d + d ^ 2))) :
    π (-(c ^ 2 + c * d + d ^ 2)) = -1 := by
  have key : ∀ x y : ZMod 3, -(x ^ 2 + x * y + y ^ 2) ≠ 0 → -(x ^ 2 + x * y + y ^ 2) = -1 := by
    decide
  have hu := (h.map π).ne_zero
  simp only [map_neg, map_add, map_pow, map_mul] at hu ⊢
  exact key _ _ hu

/-- `ρ⁻¹ = 1 − ρ` for `ρ = (0 1; −1 1)`, used on page 606. -/
@[montpellier "140-3, 606"]
theorem rho_inv : (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ = 1 - rho (-1) 1 := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho, Matrix.mul_apply, Fin.sum_univ_two]

lemma conj_eq (c d : R) : c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1 =
    !![c + d, -c; c, d] := by
  rw [rho_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho]

/-- Page 606: `τ'(a₀) = cρ⁻¹ + d`. -/
@[montpellier "140-3, 606"]
theorem conj_loopA₀ (c d : R) :
    tau' * loopA₀ c d * tau'⁻¹ = c • (rho (-1) 1)⁻¹ + d • 1 := by
  rw [conj_eq, tau'_inv, loopA₀_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau']

/-- Page 606: `(cρ⁻¹ + d)² = −(c² + 2cd)ρ + (2cd + d²)`. -/
@[montpellier "140-3, 606"]
theorem sq_conj_loopA₀ (c d : R) :
    (c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1) ^ 2 =
      -(c ^ 2 + 2 * c * d) • rho (-1) 1 + (2 * c * d + d ^ 2) • 1 := by
  rw [conj_eq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho] <;> ring

/-- Page 606: `a τ'(a)⁻¹ = (cρ⁻¹ + d)²/(c² + cd + d²)`, for `ξ = c² + cd + d²` invertible. -/
@[montpellier "140-3, 606"]
theorem loopA_mul_conj_inv (c d : R) (ξ : Rˣ) (hξ : (ξ : R) = c ^ 2 + c * d + d ^ 2) :
    loopA c d * (tau' * loopA c d * tau'⁻¹)⁻¹ =
      (↑ξ⁻¹ : R) • (c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1) ^ 2 := by
  have h1 : tau' * loopA c d * tau'⁻¹ = loopA₀ c d * tau' := by
    rw [loopA_eq, tau'_inv, ← Matrix.mul_assoc tau' tau', tau'_mul_self, Matrix.one_mul]
  have h2 : (loopA₀ c d * tau')⁻¹ =
      (↑ξ⁻¹ : R) • (tau' * (c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1)) := by
    apply inv_eq_right_inv
    have h3 : loopA₀ c d * (c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1) =
        (ξ : R) • 1 := by
      rw [conj_eq, loopA₀_eq, hξ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc tau' tau', tau'_mul_self,
      Matrix.one_mul, h3, smul_smul, Units.inv_mul, one_smul]
  rw [h1, h2, Matrix.mul_smul, ← Matrix.mul_assoc, sq, ← conj_loopA₀, tau'_inv, ← loopA_eq]

/-- Page 606: if `c ≡ 0` and `d ≡ 1` modulo 2, then `(cρ⁻¹ + d)² ≡ 1` modulo 4. -/
@[montpellier "140-3, 606"]
theorem sq_conj_congr (π : R →+* S) (h4 : (4 : S) = 0) {c d : R} (hc : 2 ∣ c) (hd : 2 ∣ d - 1) :
    ((c • (rho (-1) 1 : Matrix (Fin 2) (Fin 2) R)⁻¹ + d • 1) ^ 2).map π = 1 := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, hy⟩ := hd
  obtain rfl : d = 1 + 2 * y := by linear_combination hy
  have p2 : π 2 = 2 := map_ofNat π 2
  rw [conj_eq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p2]
  · linear_combination (2 * π x * π y + π x + π y + π y ^ 2) * h4
  · linear_combination (-(π x ^ 2) - π x - 2 * π x * π y) * h4
  · linear_combination (π x ^ 2 + π x + 2 * π x * π y) * h4
  · linear_combination (-(π x ^ 2) + π y + π y ^ 2) * h4

/-- Modulo 4, `ξ² ≡ 1` for `ξ = c² + cd + d²`, `c` even and `d` odd. -/
lemma norm_sq_congr (π : R →+* S) (h4 : (4 : S) = 0) {c d : R} (hc : 2 ∣ c) (hd : 2 ∣ d - 1) :
    π (c ^ 2 + c * d + d ^ 2) * π (c ^ 2 + c * d + d ^ 2) = 1 := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, hy⟩ := hd
  obtain rfl : d = 1 + 2 * y := by linear_combination hy
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
  linear_combination ((2 * π x ^ 2 + π x + 2 * π x * π y + 2 * π y + 2 * π y ^ 2) ^ 2 +
    (2 * π x ^ 2 + π x + 2 * π x * π y + 2 * π y + 2 * π y ^ 2)) * h4

/-- **Proposition of pages 606 and 607**: let `ξ = c² + cd + d²` be invertible, `c ≡ 0` and
`d ≡ 1` modulo 2, `a = τ'(cρ + d)`. Then `a τ'(a)⁻¹ ≡ ε₂(ξ)` modulo 4. Here `ε₂(ξ)` is the class
of `ξ`, which in `ℤ/4` is `±1` (`proposition_p606_sign`). The matrix `τ'` is the one of (96), not
the one of the parenthesis of page 607, see the header. -/
@[montpellier "140-3, 607"]
theorem proposition_p606 (π : R →+* S) (h4 : (4 : S) = 0) {c d : R} (ξ : Rˣ)
    (hξ : (ξ : R) = c ^ 2 + c * d + d ^ 2) (hc : 2 ∣ c) (hd : 2 ∣ d - 1) :
    (loopA c d * (tau' * loopA c d * tau'⁻¹)⁻¹).map π = π ξ • 1 := by
  have h1 : π ↑ξ⁻¹ * π ξ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have h2 := norm_sq_congr π h4 hc hd
  rw [← hξ] at h2
  have h3 : π ↑ξ⁻¹ = π ξ := by linear_combination π ξ * h1 - π ↑ξ⁻¹ * h2
  rw [loopA_mul_conj_inv c d ξ hξ, Matrix.map_smul' _ _ _ (map_mul π), sq_conj_congr π h4 hc hd, h3]

/-- The Proposition of pages 606 and 607 with values in `ℤ/4`: the sign is `+1` if `ξ ≡ 1` and
`−1` if `ξ ≡ −1`, and one of the two holds. -/
@[montpellier "140-3, 607"]
theorem proposition_p606_sign (π : R →+* ZMod 4) {c d : R} (ξ : Rˣ)
    (hξ : (ξ : R) = c ^ 2 + c * d + d ^ 2) (hc : 2 ∣ c) (hd : 2 ∣ d - 1) :
    (π ξ = 1 ∧ (loopA c d * (tau' * loopA c d * tau'⁻¹)⁻¹).map π = 1) ∨
      (π ξ = -1 ∧ (loopA c d * (tau' * loopA c d * tau'⁻¹)⁻¹).map π = -1) := by
  have h := proposition_p606 π (by decide) ξ hξ hc hd
  have key : ∀ x : ZMod 4, x * x = 1 → x = 1 ∨ x = -1 := by decide
  have h2 := norm_sq_congr π (by decide) hc hd
  rw [← hξ] at h2
  rcases key _ h2 with h1 | h1 <;> rw [h1] at h
  · exact Or.inl ⟨h1, by rw [h, one_smul]⟩
  · exact Or.inr ⟨h1, by rw [h, neg_smul, one_smul]⟩

/-- (109) of page 606: if moreover `μ = −(c² + cd + d²) ≡ 1` modulo 4, the case of the Lemme of
page 605, then `a τ'(a)⁻¹ ≡ −1` modulo 4. The congruence (108) of the Lemme, modulo `Π̂₀`, whose
sign `ε` is then `−1`, is `lemme_p605`, in `Folder140_3EpsilonGL`. -/
@[montpellier "140-3, 606"]
theorem congr_neg_one (π : R →+* S) (h4 : (4 : S) = 0) {c d : R}
    (hμ : IsUnit (-(c ^ 2 + c * d + d ^ 2))) (hμ4 : π (-(c ^ 2 + c * d + d ^ 2)) = 1)
    (hc : 2 ∣ c) (hd : 2 ∣ d - 1) :
    (loopA c d * (tau' * loopA c d * tau'⁻¹)⁻¹).map π = -1 := by
  obtain ⟨ξ, hξ⟩ := (IsUnit.neg_iff _).1 hμ
  rw [proposition_p606 π h4 ξ hξ hc hd, hξ, ← neg_neg (π _), ← map_neg, hμ4, neg_smul, one_smul]

/-- Ours, not on the page: with `δ = (−1 0; 0 1)` in place of `τ' = (0 1; 1 0)` and the same `a`,
one finds `a δ(a)⁻¹ ≡ −1` modulo 4 for every invertible `ξ`, as soon as `c` is even. See the
header. -/
theorem diag_congr (π : R →+* S) (h4 : (4 : S) = 0) {c d : R} (ξ : Rˣ)
    (hξ : (ξ : R) = c ^ 2 + c * d + d ^ 2) (hc : 2 ∣ c) :
    (loopA c d * (!![-1, 0; 0, 1] * loopA c d * (!![-1, 0; 0, 1])⁻¹)⁻¹).map π = -1 := by
  have hδ : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)⁻¹ = !![-1, 0; 0, 1] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : !![-1, 0; 0, 1] * loopA c d * (!![-1, 0; 0, 1])⁻¹ = !![-c, -(c + d); -d, c] := by
    rw [hδ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [loopA]
  have h2 : (!![-c, -(c + d); -d, c])⁻¹ = (-(↑ξ⁻¹ : R)) • !![c, c + d; d, -c] := by
    apply inv_eq_right_inv
    have : !![-c, -(c + d); -d, c] * !![c, c + d; d, -c] = (-(ξ : R)) • 1 := by
      rw [hξ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.mul_smul, this, smul_smul, neg_mul_neg, Units.inv_mul, one_smul]
  have h3 : (loopA c d * !![c, c + d; d, -c]).map π = π ξ • 1 := by
    rw [hξ]
    obtain ⟨x, rfl⟩ := hc
    have p2 : π 2 = 2 := map_ofNat π 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [loopA, p2]
    · linear_combination (-2 * π x ^ 2) * h4
    · linear_combination (-(2 * π x ^ 2) - π x * π d) * h4
    · linear_combination (π x * π d) * h4
    · linear_combination (-2 * π x ^ 2) * h4
  rw [h1, h2, Matrix.mul_smul, Matrix.map_smul' _ _ _ (map_mul π), h3, smul_smul, ← map_mul,
    neg_mul, Units.inv_mul, map_neg, map_one, neg_smul, one_smul]

end Grothendieck.Folder140_3
