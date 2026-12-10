/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Planat, arXiv:2612.15142: the Vandermonde in characteristic two (Lemma 4, § 5.2)

M. Planat, *Picard groups of marked and unordered configurations on the projective line in
arbitrary characteristic, after a table of Grothendieck*, arXiv:2612.15142v1 (9 December 2026).

Lemma 4 takes for the equation `g_m` of the discriminant divisor of monic polynomials of degree
`m` the discriminant itself when `e = 1` and, when `e = 2`, the Vandermonde
`D_m = ∏_{i<j} (r_i − r_j)` written in the coefficients: in characteristic two `D_m` is symmetric,
hence a polynomial in the elementary symmetric functions, and `disc(f) = D_m²`. Section 5.2 makes
this explicit for `m = 4`.

## Main results

* `vdm`: `D_m = ∏_{i<j} (X_i − X_j)` in `MvPolynomial (Fin m) R`.
* `rename_vdm`, `rename_swap_vdm` (§ 2, Remark 5): a permutation `σ` multiplies `D_m` by its
  sign; a transposition sends it to `−D_m`, over any commutative ring.
* `vdm_isSymmetric`, `exists_esymm_eq_vdm` (Lemma 4): if `2 = 0` in `R`, `D_m` is symmetric, so
  it is a polynomial in the elementary symmetric polynomials (Mathlib's fundamental theorem).
* `vdm_sq`, `vdm_sq_isSymmetric` (Lemma 4): `D_m² = ∏_{i<j} (X_i − X_j)²`, the discriminant,
  symmetric over any commutative ring.
* `vdm_affine` (§ 2, Lemma 4): under `x ↦ a x + b` the Vandermonde is multiplied by `a^{q_m}`,
  `q_m = (m choose 2)`: its affine weight is `q_m`.
* `vandermonde_four`, `disc_four`, `vdm_four` (§ 5.2): in characteristic two, for
  `f = x⁴ + c₁x³ + c₂x² + c₃x + c₄ = ∏ (x − rᵢ)`, `∏_{i<j} (rᵢ − rⱼ) = c₁²c₄ + c₁c₂c₃ + c₃²`
  and `disc(f) = (c₁²c₄ + c₁c₂c₃ + c₃²)²`; signs do not matter in characteristic two.
* `isWeightedHomogeneous_g4`, `g4_smul` (§ 5.2): the three terms have weight `6`.

## Not formalised

The irreducibility of `D_m` (`e = 2`) and of `disc(f)` (`e = 1`) in the coefficient ring, that
the zero locus has no vertical component, and the localisation computing `Pic(U_m)` and the
units `Γ(U_m, O^×) = R^× g_m^ℤ`.
-/

@[expose] public section

namespace Grothendieck.Planat2612

open Finset

variable (m : ℕ) (R : Type*) [CommRing R]

section Vdm

open MvPolynomial

/-- The Vandermonde `D_m = ∏_{i<j} (X_i − X_j)`. -/
noncomputable def vdm : MvPolynomial (Fin m) R := ∏ i : Fin m, ∏ j ∈ Ioi i, (X i - X j)

lemma card_pairs : ∑ i : Fin m, #(Ioi i) = m.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i), sum_range_reflect (fun i => i),
    sum_range_id, Nat.choose_two_right]

variable {R} in
/-- The weight: `∏_{i<j} ((a rᵢ + b) − (a rⱼ + b)) = a^{q_m} ∏_{i<j} (rᵢ − rⱼ)`. -/
theorem vdm_affine {S : Type*} [CommRing S] (r : Fin m → S) (a b : S) :
    ∏ i : Fin m, ∏ j ∈ Ioi i, ((a * r i + b) - (a * r j + b)) =
      a ^ m.choose 2 * ∏ i : Fin m, ∏ j ∈ Ioi i, (r i - r j) := by
  have h : ∀ i j, (a * r i + b) - (a * r j + b) = a * (r i - r j) := fun _ _ => by ring
  simp_rw [h, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, card_pairs]

/-- `D_m = (−1)^{q_m} det(Vandermonde)`. -/
lemma vdm_eq_det : vdm m R =
    (-1) ^ m.choose 2 * (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) R)).det := by
  have h := vdm_affine m (S := MvPolynomial (Fin m) R) (fun i => X i) (-1) 0
  have hl : ∏ i : Fin m, ∏ j ∈ Ioi i, ((-1 * X i + 0) - (-1 * X j + 0)) =
      ∏ i : Fin m, ∏ j ∈ Ioi i, ((X j : MvPolynomial (Fin m) R) - X i) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
  rw [Matrix.det_vandermonde, ← hl, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, vdm]

/-- A permutation multiplies `D_m` by its sign (§ 2, Remark 5). -/
theorem rename_vdm (σ : Equiv.Perm (Fin m)) :
    rename σ (vdm m R) = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) R) * vdm m R := by
  rw [vdm_eq_det, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
  have : (rename σ).mapMatrix (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) R)) =
      (Matrix.vandermonde X).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [this, Matrix.det_permute]
  ring

/-- A transposition sends `D_m` to `−D_m` (§ 2, Lemma 4). -/
theorem rename_swap_vdm {i j : Fin m} (h : i ≠ j) :
    rename (Equiv.swap i j) (vdm m R) = -vdm m R := by
  rw [rename_vdm, Equiv.Perm.sign_swap h]; simp

/-- Lemma 4: if `2 = 0` in `R`, the Vandermonde is symmetric. -/
theorem vdm_isSymmetric (h2 : (2 : R) = 0) : (vdm m R).IsSymmetric := fun σ => by
  have h : (-1 : MvPolynomial (Fin m) R) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, ← map_ofNat C, h2, map_zero]
  rw [rename_vdm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, h]

/-- Lemma 4: if `2 = 0` in `R`, `D_m` is a polynomial in the elementary symmetric polynomials
(`g_m` is « `D_m` expressed in the `cᵢ` »). -/
theorem exists_esymm_eq_vdm (h2 : (2 : R) = 0) :
    ∃ p : MvPolynomial (Fin m) R, (esymmAlgHom (Fin m) R m p : MvPolynomial (Fin m) R) = vdm m R :=
  let ⟨p, hp⟩ := esymmAlgHom_fin_surjective R le_rfl ⟨vdm m R, vdm_isSymmetric m R h2⟩
  ⟨p, congrArg Subtype.val hp⟩

/-- Lemma 4: `D_m²` is the discriminant `∏_{i<j} (X_i − X_j)²`. -/
theorem vdm_sq : vdm m R ^ 2 = ∏ i : Fin m, ∏ j ∈ Ioi i, (X i - X j) ^ 2 := by
  simp [vdm, prod_pow]

/-- The discriminant `D_m²` is symmetric over any commutative ring. -/
theorem vdm_sq_isSymmetric : (vdm m R ^ 2).IsSymmetric := fun σ => by
  rw [map_pow, rename_vdm, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

end Vdm

/-! ## The quartic at five points (§ 5.2) -/

variable {R}

/-- `c₁² c₄ + c₁ c₂ c₃ + c₃²`, the reduced discriminant of § 5.2. -/
def g4 (c₁ c₂ c₃ c₄ : R) : R := c₁ ^ 2 * c₄ + c₁ * c₂ * c₃ + c₃ ^ 2

/-- § 5.2: if `2 = 0`, `∏_{i<j} (rᵢ − rⱼ) = e₁²e₄ + e₁e₂e₃ + e₃²` for four roots, `e_k` the
elementary symmetric functions. -/
theorem vandermonde_four (h2 : (2 : R) = 0) (a b c d : R) :
    (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d) =
      g4 (a + b + c + d) (a * b + a * c + a * d + b * c + b * d + c * d)
        (a * b * c + a * b * d + a * c * d + b * c * d) (a * b * c * d) := by
  rw [g4]
  linear_combination (-a ^ 3 * b ^ 2 * d - a ^ 3 * b * c ^ 2 - 2 * a ^ 3 * b * c * d -
    a ^ 3 * c * d ^ 2 - a ^ 2 * b ^ 3 * c - 2 * a ^ 2 * b ^ 2 * c ^ 2 - 6 * a ^ 2 * b ^ 2 * c * d -
    2 * a ^ 2 * b ^ 2 * d ^ 2 - 6 * a ^ 2 * b * c ^ 2 * d - 6 * a ^ 2 * b * c * d ^ 2 -
    a ^ 2 * b * d ^ 3 - a ^ 2 * c ^ 3 * d - 2 * a ^ 2 * c ^ 2 * d ^ 2 - 2 * a * b ^ 3 * c * d -
    a * b ^ 3 * d ^ 2 - a * b ^ 2 * c ^ 3 - 6 * a * b ^ 2 * c ^ 2 * d - 6 * a * b ^ 2 * c * d ^ 2 -
    2 * a * b * c ^ 3 * d - 6 * a * b * c ^ 2 * d ^ 2 - 2 * a * b * c * d ^ 3 - a * c ^ 2 * d ^ 3 -
    b ^ 3 * c ^ 2 * d - 2 * b ^ 2 * c ^ 2 * d ^ 2 - b ^ 2 * c * d ^ 3 - b * c ^ 3 * d ^ 2) * h2

section PolynomialSection

open Polynomial

/-- § 5.2, with the paper's coefficients: if `2 = 0` and
`x⁴ + c₁x³ + c₂x² + c₃x + c₄ = (x − a)(x − b)(x − c)(x − d)`, then
`∏_{i<j} (rᵢ − rⱼ) = c₁²c₄ + c₁c₂c₃ + c₃²` and `disc(f) = ∏_{i<j} (rᵢ − rⱼ)² =
(c₁²c₄ + c₁c₂c₃ + c₃²)²`. -/
theorem disc_four (h2 : (2 : R) = 0) {a b c d c₁ c₂ c₃ c₄ : R}
    (hf : X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄ =
      (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d) = g4 c₁ c₂ c₃ c₄ ∧
    ((a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)) ^ 2 = g4 c₁ c₂ c₃ c₄ ^ 2 := by
  have e : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + C (-(a + b + c + d)) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 +
        C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * X + C (a * b * c * d) := by
    simp only [map_add, map_mul, map_neg]; ring
  rw [e] at hf
  have k3 := congrArg (fun p : Polynomial R => p.coeff 3) hf
  have k2 := congrArg (fun p : Polynomial R => p.coeff 2) hf
  have k1 := congrArg (fun p : Polynomial R => p.coeff 1) hf
  have k0 := congrArg (fun p : Polynomial R => p.coeff 0) hf
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at k3 k2 k1 k0
  norm_num at k3 k2 k1 k0
  have h1 : c₁ = a + b + c + d := by linear_combination k3 - (a + b + c + d) * h2
  have h3 : c₃ = a * b * c + a * b * d + a * c * d + b * c * d := by
    linear_combination k1 - (a * b * c + a * b * d + a * c * d + b * c * d) * h2
  have hv := vandermonde_four h2 a b c d
  rw [← h1, ← k2, ← h3, ← k0] at hv
  exact ⟨hv, by rw [hv]⟩

end PolynomialSection

section MvSection

open MvPolynomial

/-- `D₄ = c₁²c₄ + c₁c₂c₃ + c₃²` in `MvPolynomial (Fin 4) R`, `c_k` the elementary symmetric
polynomials, when `2 = 0` (§ 5.2). -/
theorem vdm_four (h2 : (2 : R) = 0) :
    vdm 4 R = g4 (esymm (Fin 4) R 1) (esymm (Fin 4) R 2) (esymm (Fin 4) R 3)
      (esymm (Fin 4) R 4) := by
  have h2' : (2 : MvPolynomial (Fin 4) R) = 0 := by rw [← map_ofNat C, h2, map_zero]
  have i0 : Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have i1 : Ioi (1 : Fin 4) = {2, 3} := by decide
  have i2 : Ioi (2 : Fin 4) = {3} := by decide
  have i3 : Ioi (3 : Fin 4) = ∅ := by decide
  have p1 : powersetCard 1 (univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} := by decide
  have p2 : powersetCard 2 (univ : Finset (Fin 4)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have p3 : powersetCard 3 (univ : Finset (Fin 4)) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  have p4 : powersetCard 4 (univ : Finset (Fin 4)) = {{0, 1, 2, 3}} := by decide
  rw [vdm, esymm, esymm, esymm, esymm, p1, p2, p3, p4, Fin.prod_univ_four, i0, i1, i2, i3]
  simp (config := {decide := true}) only [prod_insert, prod_singleton, sum_insert, sum_singleton,
    prod_empty, mem_insert, mem_singleton, mul_one]
  have := vandermonde_four h2' (X 0) (X 1) (X 2) (X 3)
  simp only [g4] at this ⊢
  linear_combination this

/-- § 5.2: the three terms `c₁²c₄`, `c₁c₂c₃`, `c₃²` have weight `6` (`c_k` of weight `k`). -/
theorem isWeightedHomogeneous_g4 :
    IsWeightedHomogeneous (fun i : Fin 4 => (i : ℕ) + 1)
      (g4 (X 0 : MvPolynomial (Fin 4) R) (X 1) (X 2) (X 3)) 6 := by
  have h := isWeightedHomogeneous_X R (fun i : Fin 4 => (i : ℕ) + 1)
  exact (((h 0).pow 2).mul (h 3)).add (((h 0).mul (h 1)).mul (h 2)) |>.add ((h 2).pow 2)

/-- § 5.2: `g4` is homogeneous of degree `6` in the roots. -/
theorem g4_smul (t a b c d : R) :
    g4 (t * a + t * b + t * c + t * d)
      (t * a * (t * b) + t * a * (t * c) + t * a * (t * d) + t * b * (t * c) + t * b * (t * d) +
        t * c * (t * d))
      (t * a * (t * b) * (t * c) + t * a * (t * b) * (t * d) + t * a * (t * c) * (t * d) +
        t * b * (t * c) * (t * d))
      (t * a * (t * b) * (t * c) * (t * d)) =
    t ^ 6 * g4 (a + b + c + d) (a * b + a * c + a * d + b * c + b * d + c * d)
      (a * b * c + a * b * d + a * c * d + b * c * d) (a * b * c * d) := by
  simp only [g4]; ring

end MvSection

end Grothendieck.Planat2612
