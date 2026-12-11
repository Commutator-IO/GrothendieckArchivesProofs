/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import LeanPool.CommutativeAlgebraToolkit.VandermondeIrreducible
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

The general lemmas on the generic Vandermonde product come from lean-pool,
`LeanPool.CommutativeAlgebraToolkit.VandermondeIrreducible` (`MvPolynomial.vandermonde`, from
this file); the names below are kept as one-line wrappers.

* `vdm`: `D_m = ∏_{i<j} (X_i − X_j)` in `MvPolynomial (Fin m) R`, lean-pool's
  `MvPolynomial.vandermonde`.
* `rename_vdm` (§ 2, Remark 5): a permutation `σ` multiplies `D_m` by its sign, over any
  commutative ring (`MvPolynomial.rename_vandermonde`).
* `vdm_isSymmetric`, `exists_esymm_eq_vdm` (Lemma 4): if `2 = 0` in `R`, `D_m` is symmetric, so
  it is a polynomial in the elementary symmetric polynomials (Mathlib's fundamental theorem).
* `vdm_sq_isSymmetric` (Lemma 4): the discriminant `D_m² = ∏_{i<j} (X_i − X_j)²` is symmetric
  over any commutative ring.
* `vandermonde_four`, `disc_four`, `vdm_four` (§ 5.2): in characteristic two, for
  `f = x⁴ + c₁x³ + c₂x² + c₃x + c₄ = ∏ (x − rᵢ)`, `∏_{i<j} (rᵢ − rⱼ) = c₁²c₄ + c₁c₂c₃ + c₃²`
  and `disc(f) = (c₁²c₄ + c₁c₂c₃ + c₃²)²`; signs do not matter in characteristic two.
* `isWeightedHomogeneous_g4`, `g4_smul` (§ 5.2): the three terms have weight `6`.
* `isUnit_or_associated_of_dvd_vdm`, `vdm_irreducible_symm` (Lemma 4, `e = 2`): over any domain,
  a symmetric divisor of `D_m` is a unit or an associate of `D_m` (`D_m` is the product of the
  distinct primes `X_i − X_j`, and a symmetric divisor takes all or none of them); so `D_m` is
  irreducible in the symmetric subring.
* `isUnit_or_associated_of_dvd_vdm_sq`, `vdm_sq_irreducible_symm` (Lemma 4, `e = 1`): if `2 ≠ 0`,
  a symmetric divisor of `disc = D_m²` is a unit or an associate of `D_m²`: all the `X_i − X_j`
  have the same multiplicity in it, and multiplicity `1` is excluded because a transposition
  negates `D_m`.
* `irreducible_g_char_two`, `irreducible_g_disc` (Lemma 4): through
  `K[c₁, …, c_m] ≃ K[r]^{𝔖_m}` (`MvPolynomial.esymmAlgEquiv`), the equation `g_m` (`D_m` if
  `2 = 0`, `disc` if `2 ≠ 0`) is irreducible in the coefficient ring, `K` a domain, `m ≥ 2`.

## Not formalised

That the zero locus has no vertical component over `S`, and the localisation computing
`Pic(U_m)` and the units `Γ(U_m, O^×) = R^× g_m^ℤ`.
-/

@[expose] public section

namespace Grothendieck.Planat2612

open Finset

variable (m : ℕ) (R : Type*) [CommRing R]

section Vdm

open MvPolynomial

/-- The Vandermonde `D_m = ∏_{i<j} (X_i − X_j)`. -/
noncomputable abbrev vdm : MvPolynomial (Fin m) R := MvPolynomial.vandermonde m R

/-- A permutation multiplies `D_m` by its sign (§ 2, Remark 5). -/
theorem rename_vdm (σ : Equiv.Perm (Fin m)) :
    rename σ (vdm m R) = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) R) * vdm m R :=
  rename_vandermonde m R σ

/-- Lemma 4: if `2 = 0` in `R`, the Vandermonde is symmetric. -/
theorem vdm_isSymmetric (h2 : (2 : R) = 0) : (vdm m R).IsSymmetric :=
  isSymmetric_vandermonde m R h2

/-- Lemma 4: if `2 = 0` in `R`, `D_m` is a polynomial in the elementary symmetric polynomials
(`g_m` is « `D_m` expressed in the `cᵢ` »). -/
theorem exists_esymm_eq_vdm (h2 : (2 : R) = 0) :
    ∃ p : MvPolynomial (Fin m) R, (esymmAlgHom (Fin m) R m p : MvPolynomial (Fin m) R) = vdm m R :=
  let ⟨p, hp⟩ := esymmAlgHom_fin_surjective R le_rfl ⟨vdm m R, vdm_isSymmetric m R h2⟩
  ⟨p, congrArg Subtype.val hp⟩

/-- The discriminant `D_m²` is symmetric over any commutative ring. -/
theorem vdm_sq_isSymmetric : (vdm m R ^ 2).IsSymmetric := isSymmetric_vandermonde_sq m R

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
  rw [vdm, vandermonde_eq_det, Matrix.det_vandermonde, show Nat.choose 4 2 = 6 by rfl, esymm,
    esymm, esymm, esymm, p1, p2, p3, p4, Fin.prod_univ_four, i0, i1, i2, i3]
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

/-! ## Lemma 4: symmetric divisors of the Vandermonde

Lemma 4 asserts, for `e = 2`, that `D_m` is irreducible in the symmetric subring, by « the same
argument » as for `e = 1`. The argument needed is this: every symmetric divisor of `D_m` is a
unit or an associate of `D_m`, because `D_m` is a product of the distinct primes `X_i − X_j` and
a symmetric divisor contains either none or all of them. It holds over any domain, in any
characteristic; in characteristic two `D_m` is itself symmetric (`vdm_isSymmetric`). The proofs
are lean-pool's (`LeanPool.CommutativeAlgebraToolkit.VandermondeIrreducible`). -/

section Factors

open MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Lemma 4: a symmetric divisor of `D_m` is a unit or an associate of `D_m`, over any domain. -/
theorem isUnit_or_associated_of_dvd_vdm {p : MvPolynomial (Fin m) K}
    (hp : p.IsSymmetric) (hd : p ∣ vdm m K) : IsUnit p ∨ Associated p (vdm m K) :=
  isUnit_or_associated_vandermonde_of_dvd hp hd

/-- Lemma 4, `e = 2`: `D_m` (`m ≥ 2`) is not a unit, and in every factorisation `D_m = a b` into
symmetric polynomials one factor is a unit: `D_m` is irreducible in the symmetric subring
(its units, the nonzero constants, are symmetric). In characteristic two `D_m` is symmetric. -/
theorem vdm_irreducible_symm (hm : 2 ≤ m) {a b : MvPolynomial (Fin m) K}
    (ha : a.IsSymmetric) (hab : vdm m K = a * b) :
    ¬ IsUnit (vdm m K) ∧ (IsUnit a ∨ IsUnit b) := by
  refine ⟨not_isUnit_vandermonde hm, ?_⟩
  rcases isUnit_or_associated_of_dvd_vdm m ha ⟨b, hab⟩ with h | h
  · exact .inl h
  · refine .inr (isUnit_of_associated_mul (hab ▸ h.symm) ?_)
    rintro rfl; rw [zero_mul] at hab; exact vandermonde_ne_zero hab

/-! ### `e = 1`: symmetric divisors of the discriminant `D_m²` -/

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, a symmetric divisor of `disc = D_m²` is a unit or an associate
of `D_m²`. The multiplicity of every `X_i − X_j` in a symmetric divisor is the same, `0`, `1` or
`2`; the value `1` is excluded because `D_m` changes sign under a transposition. -/
theorem isUnit_or_associated_of_dvd_vdm_sq (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m)
    {p : MvPolynomial (Fin m) K} (hp : p.IsSymmetric) (hd : p ∣ vdm m K ^ 2) :
    IsUnit p ∨ Associated p (vdm m K ^ 2) :=
  isUnit_or_associated_vandermonde_sq_of_dvd h2 hm hp hd

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, `disc = D_m²` (`m ≥ 2`) is not a unit and every factorisation
into symmetric polynomials has a unit factor. -/
theorem vdm_sq_irreducible_symm (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) {a b : MvPolynomial (Fin m) K}
    (ha : a.IsSymmetric) (hab : vdm m K ^ 2 = a * b) :
    ¬ IsUnit (vdm m K ^ 2) ∧ (IsUnit a ∨ IsUnit b) := by
  refine ⟨fun hu => not_isUnit_vandermonde hm
    (isUnit_of_dvd_unit (dvd_pow_self _ two_ne_zero) hu), ?_⟩
  rcases isUnit_or_associated_of_dvd_vdm_sq m h2 hm ha ⟨b, hab⟩ with h | h
  · exact .inl h
  · refine .inr (isUnit_of_associated_mul (hab ▸ h.symm) ?_)
    rintro rfl; rw [zero_mul] at hab; exact pow_ne_zero 2 vandermonde_ne_zero hab

/-! ### The passage to the coefficient ring `K[c]`

By the fundamental theorem (`MvPolynomial.esymmAlgEquiv`), `K[c₁, …, c_m] ≃ K[r]^{𝔖_m}`,
`c_k ↦ e_k`. (The paper's coefficients are `±e_k`; `c_k ↦ (−1)^k c_k` is an automorphism, so
irreducibility does not depend on the sign convention.) -/

/-- Lemma 4, `e = 2`: in characteristic two, `g_m = D_m` written in the `c_k` is irreducible in
`K[c₁, …, c_m]` (`K` a domain, `m ≥ 2`). -/
theorem irreducible_g_char_two (h2 : (2 : K) = 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vdm m K, vdm_isSymmetric m K h2⟩) :=
  irreducible_esymmAlgEquiv_symm_vandermonde h2 hm

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, `g_m = disc = D_m²` written in the `c_k` is irreducible in
`K[c₁, …, c_m]` (`K` a domain, `m ≥ 2`). -/
theorem irreducible_g_disc (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vdm m K ^ 2, vdm_sq_isSymmetric m K⟩) :=
  irreducible_esymmAlgEquiv_symm_vandermonde_sq h2 hm

end Factors

end Grothendieck.Planat2612
