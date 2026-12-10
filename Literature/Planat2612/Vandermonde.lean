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
* `isUnit_or_associated_of_dvd_vdm`, `vdm_irreducible_symm` (Lemma 4, `e = 2`): over any domain,
  a symmetric divisor of `D_m` is a unit or an associate of `D_m` (`D_m` is the product of the
  distinct primes `X_i − X_j`, `prime_fac`, `eq_of_fac_dvd`, and a symmetric divisor takes all
  or none of them, `exists_associated_subprod`); so `D_m` is irreducible in the symmetric subring.
* `isUnit_or_associated_of_dvd_vdm_sq`, `vdm_sq_irreducible_symm` (Lemma 4, `e = 1`): if `2 ≠ 0`,
  a symmetric divisor of `disc = D_m²` is a unit or an associate of `D_m²`: all the `X_i − X_j`
  have the same multiplicity in it (`emultiplicity_fac`), and multiplicity `1` is excluded
  because a transposition negates `D_m`.
* `irreducible_esymm_symm`, `irreducible_g_char_two`, `irreducible_g_disc` (Lemma 4): through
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

/-! ## Lemma 4: symmetric divisors of the Vandermonde

Lemma 4 asserts, for `e = 2`, that `D_m` is irreducible in the symmetric subring, by « the same
argument » as for `e = 1`. The argument needed is this: every symmetric divisor of `D_m` is a
unit or an associate of `D_m`, because `D_m` is a product of the distinct primes `X_i − X_j` and
a symmetric divisor contains either none or all of them. It holds over any domain, in any
characteristic; in characteristic two `D_m` is itself symmetric (`vdm_isSymmetric`). -/

section Factors

open MvPolynomial

/-- A divisor of a product of primes is associated to a subproduct. -/
theorem exists_associated_subprod {ι M : Type*} [CommMonoidWithZero M]
    [IsCancelMulZero M] (π : ι → M) (s : Finset ι) (hπ : ∀ i ∈ s, Prime (π i)) {p : M}
    (h : p ∣ ∏ i ∈ s, π i) : ∃ t ⊆ s, Associated p (∏ i ∈ t, π i) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨∅, subset_rfl, by simpa [associated_one_iff_isUnit] using isUnit_of_dvd_one h⟩
  | insert a s has ih =>
    rw [prod_insert has] at h
    obtain ⟨c, hc⟩ := h
    have hpa := hπ a (mem_insert_self a s)
    have hs : ∀ i ∈ s, Prime (π i) := fun i hi => hπ i (mem_insert_of_mem hi)
    have ha0 := hpa.ne_zero
    rcases hpa.dvd_or_dvd ⟨_, hc.symm⟩ with ⟨p', rfl⟩ | ⟨c', rfl⟩
    · obtain ⟨t, hts, ht⟩ := ih hs (p := p') ⟨c, mul_left_cancel₀ ha0 (by rw [hc, mul_assoc])⟩
      refine ⟨insert a t, insert_subset_insert a hts, ?_⟩
      rw [prod_insert fun hat => has (hts hat)]
      exact ht.mul_left (π a)
    · obtain ⟨t, hts, ht⟩ := ih hs (p := p) ⟨c', mul_left_cancel₀ ha0 (by rw [hc, mul_left_comm])⟩
      exact ⟨t, hts.trans (subset_insert a s), ht⟩

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The pairs `i < j`. -/
def pairs (m : ℕ) : Finset (Fin m × Fin m) := univ.filter fun q => q.1 < q.2

lemma pairs_ne {m : ℕ} {q : Fin m × Fin m} (hq : q ∈ pairs m) : q.1 ≠ q.2 := by
  simp only [pairs, mem_filter] at hq; exact hq.2.ne

/-- The factor `X_i − X_j` of the pair `q = (i, j)`. -/
noncomputable def fac {m : ℕ} (q : Fin m × Fin m) : MvPolynomial (Fin m) K := X q.1 - X q.2

omit [IsDomain K] in
lemma vdm_eq_prod_pairs : vdm m K = ∏ q ∈ pairs m, fac q := by
  rw [pairs, prod_filter, Fintype.prod_prod_type, vdm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  exact prod_congr (by ext j; simp) fun _ _ => rfl

/-- `X_i − X_j` is prime for `i ≠ j`: it is the image of `X_i` under the automorphism
`X_i ↦ X_i − X_j`. -/
theorem prime_fac {m : ℕ} {q : Fin m × Fin m} (hq : q.1 ≠ q.2) :
    Prime (fac q : MvPolynomial (Fin m) K) := by
  classical
  let f : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = q.1 then X q.1 - X q.2 else X x
  let g : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = q.1 then X q.1 + X q.2 else X x
  have h2 : q.2 ≠ q.1 := Ne.symm hq
  let e : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K :=
    AlgEquiv.ofAlgHom f g
      (algHom_ext fun x => by by_cases hx : x = q.1 <;> simp [f, g, hx, h2])
      (algHom_ext fun x => by by_cases hx : x = q.1 <;> simp [f, g, hx, h2])
  have : e (X q.1) = fac q := by simp [e, f, fac]
  rw [← this]
  change Prime (e.toMulEquiv (X q.1))
  exact (MulEquiv.prime_iff e.toMulEquiv).2 prime_X

/-- If `X_k − X_l ∣ X_a − X_b` with `a < b` and `k < l`, the pairs are equal: substitute
`X_l` for `X_k`. -/
theorem eq_of_fac_dvd {m : ℕ} {q q' : Fin m × Fin m} (hq : q ∈ pairs m)
    (hq' : q' ∈ pairs m) (h : (fac q : MvPolynomial (Fin m) K) ∣ fac q') : q = q' := by
  classical
  simp only [pairs, mem_filter, mem_univ, true_and] at hq hq'
  let φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = q.1 then X q.2 else X x
  have h0 : φ (fac q) = 0 := by simp [φ, fac]
  obtain ⟨c, hc⟩ := h
  have e := congrArg φ hc
  rw [map_mul, h0, zero_mul] at e
  simp only [φ, fac, map_sub, aeval_X] at e
  have hne1 : q'.1 ≠ q'.2 := hq'.ne
  have hne2 : q.1 ≠ q.2 := hq.ne
  split_ifs at e with h1 h2 h2 <;> rw [sub_eq_zero, X_inj] at e
  · exact absurd (h1.trans h2.symm) hne1
  · exact Prod.ext h1.symm e
  · rw [e, h2] at hq'; exact absurd hq' (lt_asymm hq)
  · exact absurd e hne1

/-- Two pairs `i < j`, `k < l` are related by a permutation. -/
lemma exists_perm_pair {m : ℕ} {q q' : Fin m × Fin m} (hq : q ∈ pairs m) (hq' : q' ∈ pairs m) :
    ∃ σ : Equiv.Perm (Fin m), σ q.1 = q'.1 ∧ σ q.2 = q'.2 := by
  classical
  let σ := Equiv.swap q.1 q'.1
  have h1 : q'.1 ≠ σ q.2 := fun h => pairs_ne hq (σ.injective (by simp [σ, ← h]))
  refine ⟨Equiv.swap (σ q.2) q'.2 * σ, ?_, by simp⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h1 (pairs_ne hq')

/-- Lemma 4: a symmetric divisor of `D_m` is a unit or an associate of `D_m`, over any domain. -/
theorem isUnit_or_associated_of_dvd_vdm {p : MvPolynomial (Fin m) K}
    (hp : p.IsSymmetric) (hd : p ∣ vdm m K) : IsUnit p ∨ Associated p (vdm m K) := by
  classical
  rw [vdm_eq_prod_pairs] at hd ⊢
  have hpr : ∀ q ∈ pairs m, Prime (fac q : MvPolynomial (Fin m) K) :=
    fun q hq => prime_fac (pairs_ne hq)
  obtain ⟨t, hts, ht⟩ := exists_associated_subprod fac (pairs m) hpr hd
  have key : ∀ q ∈ t, ∀ q' ∈ pairs m, q' ∈ t := by
    intro q hq q' hq'
    by_contra hn
    obtain ⟨σ, h1, h2⟩ := exists_perm_pair (hts hq) hq'
    have hdvd : (fac q' : MvPolynomial (Fin m) K) ∣ ∏ x ∈ t, fac x := by
      have e1 := ht.map (rename σ)
      rw [hp σ] at e1
      refine (Dvd.dvd.trans ?_ e1.symm.dvd).trans ht.dvd
      rw [map_prod]
      have hr : rename σ (fac q : MvPolynomial (Fin m) K) = fac q' := by simp [fac, h1, h2]
      exact hr ▸ dvd_prod_of_mem _ hq
    obtain ⟨x, hx, hdx⟩ := (hpr q' hq').exists_mem_finset_dvd hdvd
    exact hn (eq_of_fac_dvd hq' (hts hx) hdx ▸ hx)
  rcases t.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact .inl (associated_one_iff_isUnit.1 (by simpa using ht))
  · exact .inr (by rwa [Subset.antisymm hts fun q' hq' => key q hq q' hq'] at ht)

/-- Lemma 4, `e = 2`: `D_m` (`m ≥ 2`) is not a unit, and in every factorisation `D_m = a b` into
symmetric polynomials one factor is a unit: `D_m` is irreducible in the symmetric subring
(its units, the nonzero constants, are symmetric). In characteristic two `D_m` is symmetric. -/
theorem vdm_irreducible_symm (hm : 2 ≤ m) {a b : MvPolynomial (Fin m) K}
    (ha : a.IsSymmetric) (hab : vdm m K = a * b) :
    ¬ IsUnit (vdm m K) ∧ (IsUnit a ∨ IsUnit b) := by
  have hq : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin m) ∈ pairs m := by
    simp only [pairs, mem_filter, mem_univ, true_and]; exact Fin.mk_lt_mk.2 zero_lt_one
  have hpq := prime_fac (K := K) (pairs_ne hq)
  have h0 : vdm m K ≠ 0 := by
    rw [vdm_eq_prod_pairs]
    exact prod_ne_zero_iff.2 fun q hq => (prime_fac (pairs_ne hq)).ne_zero
  refine ⟨fun hu => hpq.not_isUnit (isUnit_of_dvd_unit ?_ hu), ?_⟩
  · rw [vdm_eq_prod_pairs]; exact dvd_prod_of_mem _ hq
  rcases isUnit_or_associated_of_dvd_vdm m ha ⟨b, hab⟩ with h | ⟨u, hu⟩
  · exact .inl h
  · refine .inr ?_
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact h0 hab
    have : b = u := mul_left_cancel₀ ha0 (by rw [← hab, hu])
    exact this ▸ u.isUnit

lemma vdm_ne_zero : vdm m K ≠ 0 := by
  rw [vdm_eq_prod_pairs]; exact prod_ne_zero_iff.2 fun q hq => (prime_fac (pairs_ne hq)).ne_zero

lemma vdm_not_isUnit (hm : 2 ≤ m) : ¬ IsUnit (vdm m K) := fun hu => by
  have hq : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin m) ∈ pairs m := by
    simp only [pairs, mem_filter, mem_univ, true_and]; exact Fin.mk_lt_mk.2 zero_lt_one
  refine (prime_fac (K := K) (pairs_ne hq)).not_isUnit (isUnit_of_dvd_unit ?_ hu)
  rw [vdm_eq_prod_pairs]; exact dvd_prod_of_mem _ hq

/-! ### `e = 1`: symmetric divisors of the discriminant `D_m²` -/

/-- The multiplicity of `X_k − X_l` in `X_a − X_b` (pairs `k < l`, `a < b`) is `1` or `0`. -/
lemma emultiplicity_fac {m : ℕ} {q q' : Fin m × Fin m} (hq : q ∈ pairs m) (hq' : q' ∈ pairs m) :
    emultiplicity (fac q : MvPolynomial (Fin m) K) (fac q') = if q' = q then 1 else 0 := by
  split_ifs with h
  · subst h; simpa using emultiplicity_pow_self_of_prime (prime_fac (K := K) (pairs_ne hq)) 1
  · exact emultiplicity_eq_zero.2 fun hd => h (eq_of_fac_dvd hq hq' hd).symm

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, a symmetric divisor of `disc = D_m²` is a unit or an associate
of `D_m²`. The multiplicity of every `X_i − X_j` in a symmetric divisor is the same, `0`, `1` or
`2`; the value `1` is excluded because `D_m` changes sign under a transposition. -/
theorem isUnit_or_associated_of_dvd_vdm_sq (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m)
    {p : MvPolynomial (Fin m) K} (hp : p.IsSymmetric) (hd : p ∣ vdm m K ^ 2) :
    IsUnit p ∨ Associated p (vdm m K ^ 2) := by
  classical
  have hpr : ∀ q ∈ pairs m, Prime (fac q : MvPolynomial (Fin m) K) :=
    fun q hq => prime_fac (pairs_ne hq)
  set s := pairs m ×ˢ (univ : Finset (Fin 2))
  have hs : vdm m K ^ 2 = ∏ x ∈ s, (fac x.1 : MvPolynomial (Fin m) K) := by
    rw [prod_product, vdm_eq_prod_pairs, ← prod_pow]
    exact prod_congr rfl fun q _ => by simp [sq]
  rw [hs] at hd
  obtain ⟨t, hts, ht⟩ := exists_associated_subprod (fun x : (Fin m × Fin m) × Fin 2 => fac x.1) s
    (fun x hx => hpr x.1 (mem_product.1 hx).1) hd
  -- the multiplicity of `fac q` in `p` is the number of copies of `q` in `t`
  let c : Fin m × Fin m → ℕ := fun q => #(t.filter fun x => x.1 = q)
  have hmult : ∀ q ∈ pairs m, emultiplicity (fac q : MvPolynomial (Fin m) K) p = c q := by
    intro q hq
    rw [emultiplicity_eq_of_associated_right ht, Finset.emultiplicity_prod (hpr q hq)]
    rw [sum_congr rfl fun x hx => emultiplicity_fac hq (mem_product.1 (hts hx)).1, sum_ite,
      sum_const_zero, add_zero, sum_const, nsmul_one]
  -- symmetry: the multiplicity does not depend on the pair
  have hconst : ∀ q ∈ pairs m, ∀ q' ∈ pairs m, c q = c q' := by
    intro q hq q' hq'
    obtain ⟨σ, h1, h2⟩ := exists_perm_pair hq hq'
    have hr : renameEquiv K σ (fac q : MvPolynomial (Fin m) K) = fac q' := by
      simp [fac, h1, h2]
    have := emultiplicity_map_eq (renameEquiv K σ) (a := (fac q : MvPolynomial (Fin m) K)) (b := p)
    rw [hr, renameEquiv_apply, hp σ, hmult q' hq', hmult q hq] at this
    exact_mod_cast this.symm
  have hq0 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin m) ∈ pairs m := by
    simp only [pairs, mem_filter, mem_univ, true_and]; exact Fin.mk_lt_mk.2 zero_lt_one
  set k := c (⟨0, by omega⟩, ⟨1, by omega⟩)
  -- `p ~ D_m^k`
  have hprod : ∏ x ∈ t, (fac x.1 : MvPolynomial (Fin m) K) = vdm m K ^ k := by
    rw [← prod_fiberwise_of_maps_to (g := Prod.fst) (t := pairs m)
      fun x hx => (mem_product.1 (hts hx)).1, vdm_eq_prod_pairs, ← prod_pow]
    refine prod_congr rfl fun q hq => ?_
    rw [prod_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
    congr 1
    exact hconst q hq _ hq0
  rw [hprod] at ht
  have hk : k ≤ 2 := by
    have : t.filter (fun x => x.1 = (⟨0, by omega⟩, ⟨1, by omega⟩)) ⊆
        ({(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Fin m × Fin m)) ×ˢ univ := fun x hx => by
      simp only [mem_filter] at hx; exact mem_product.2 ⟨mem_singleton.2 hx.2, mem_univ _⟩
    simpa using card_le_card this
  have h0 : vdm m K ≠ 0 := by
    rw [vdm_eq_prod_pairs]; exact prod_ne_zero_iff.2 fun q hq => (hpr q hq).ne_zero
  interval_cases hk' : k
  · exact .inl (associated_one_iff_isUnit.1 (by simpa using ht))
  · -- `k = 1` is impossible: `p = D_m v` with `v` constant, and a transposition negates `D_m`
    exfalso
    obtain ⟨u, hu⟩ := ht.symm
    obtain ⟨r, hr, hur⟩ := (isUnit_iff_eq_C_of_isReduced).1 u.isUnit
    have hpv : p = vdm m K * C r := by rw [← hur, ← hu, pow_one]
    have e := hp (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    rw [hpv, map_mul, rename_swap_vdm m K (by simp [Fin.ext_iff]), rename_C, neg_mul,
      neg_eq_iff_add_eq_zero, ← two_mul] at e
    have hC : (C r : MvPolynomial (Fin m) K) ≠ 0 :=
      (map_ne_zero_iff _ (C_injective _ _)).2 hr.ne_zero
    have h2' : (2 : MvPolynomial (Fin m) K) ≠ 0 := by
      rw [← map_ofNat C 2]; exact (map_ne_zero_iff _ (C_injective _ _)).2 h2
    exact mul_ne_zero h2' (mul_ne_zero h0 hC) e
  · exact .inr ht

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, `disc = D_m²` (`m ≥ 2`) is not a unit and every factorisation
into symmetric polynomials has a unit factor. -/
theorem vdm_sq_irreducible_symm (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) {a b : MvPolynomial (Fin m) K}
    (ha : a.IsSymmetric) (hab : vdm m K ^ 2 = a * b) :
    ¬ IsUnit (vdm m K ^ 2) ∧ (IsUnit a ∨ IsUnit b) := by
  refine ⟨fun hu => vdm_not_isUnit m hm (isUnit_of_dvd_unit (dvd_pow_self _ two_ne_zero) hu), ?_⟩
  rcases isUnit_or_associated_of_dvd_vdm_sq m h2 hm ha ⟨b, hab⟩ with h | ⟨u, hu⟩
  · exact .inl h
  · refine .inr ?_
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_mul] at hab; exact pow_ne_zero 2 (vdm_ne_zero m) hab
    exact (mul_left_cancel₀ ha0 (by rw [← hab, hu]) : b = u) ▸ u.isUnit

/-! ### The passage to the coefficient ring `K[c]`

By the fundamental theorem (`MvPolynomial.esymmAlgEquiv`), `K[c₁, …, c_m] ≃ K[r]^{𝔖_m}`,
`c_k ↦ e_k`. (The paper's coefficients are `±e_k`; `c_k ↦ (−1)^k c_k` is an automorphism, so
irreducibility does not depend on the sign convention.) -/

/-- A symmetric `D` that is not a unit and has a unit factor in every factorisation into
symmetric polynomials is irreducible as a polynomial in the elementary symmetric ones. -/
theorem irreducible_esymm_symm {D : MvPolynomial (Fin m) K} (hD : D.IsSymmetric)
    (hnu : ¬ IsUnit D) (hfac : ∀ a b : MvPolynomial (Fin m) K, a.IsSymmetric → D = a * b →
      IsUnit a ∨ IsUnit b) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm ⟨D, hD⟩) := by
  set e := esymmAlgEquiv (Fin m) K (Fintype.card_fin m)
  -- a polynomial whose image under `e` is a unit of the ambient ring is a unit
  have back : ∀ x, IsUnit ((e x : symmetricSubalgebra (Fin m) K) : MvPolynomial (Fin m) K) →
      IsUnit x := fun x hx => by
    obtain ⟨r, hr, h⟩ := (isUnit_iff_eq_C_of_isReduced).1 hx
    have : e x = algebraMap K _ r := Subtype.ext (by rw [h]; rfl)
    rw [← e.symm_apply_apply x, this, AlgEquiv.commutes]
    exact hr.map _
  refine ⟨fun hu => hnu ?_, fun a b hab => ?_⟩
  · simpa using hu.map ((symmetricSubalgebra (Fin m) K).val.comp e.toAlgHom)
  · have h := congrArg (fun x => ((e x : symmetricSubalgebra (Fin m) K) : MvPolynomial (Fin m) K))
      hab
    simp only [AlgEquiv.apply_symm_apply, map_mul, Subalgebra.coe_mul] at h
    rcases hfac _ _ (e a).property h with h' | h'
    · exact .inl (back a h')
    · exact .inr (back b h')

/-- Lemma 4, `e = 2`: in characteristic two, `g_m = D_m` written in the `c_k` is irreducible in
`K[c₁, …, c_m]` (`K` a domain, `m ≥ 2`). -/
theorem irreducible_g_char_two (h2 : (2 : K) = 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vdm m K, vdm_isSymmetric m K h2⟩) :=
  irreducible_esymm_symm m _ (vdm_not_isUnit m hm) fun _ _ ha hab =>
    (vdm_irreducible_symm m hm ha hab).2

/-- Lemma 4, `e = 1`: if `2 ≠ 0`, `g_m = disc = D_m²` written in the `c_k` is irreducible in
`K[c₁, …, c_m]` (`K` a domain, `m ≥ 2`). -/
theorem irreducible_g_disc (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vdm m K ^ 2, vdm_sq_isSymmetric m K⟩) :=
  irreducible_esymm_symm m _ (vdm_sq_irreducible_symm m h2 hm (b := 1) (vdm_sq_isSymmetric m K)
    (mul_one _).symm).1 fun _ _ ha hab => (vdm_sq_irreducible_symm m h2 hm ha hab).2

end Factors

end Grothendieck.Planat2612
