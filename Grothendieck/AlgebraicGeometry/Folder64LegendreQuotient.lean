/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder64Legendre
public import TauCeti.AlgebraicGeometry.ModularCurve.LegendreLine
import Grothendieck.Attr

/-!
# Folder 64, pages 84–91: the quotient of `U_{0,3}` by the six substitutions is the `j`-line

The modernised reading `transcripts/64/64.modern.tex` (part III) has `𝔖₃` act on the base
`U_{0,3}` of the Legendre family « tautologically », by the six substitutions of the roots
`0, 1, t`, and `Folder64Legendre` proves the coordinate form of that action on the Weierstrass
models of Mathlib. This file identifies the quotient: on the coordinate ring
`Λ = R[t, (t (t − 1))⁻¹]` of `U_{0,3}`, the six substitutions are the anharmonic group of Tau
Ceti's Legendre line, and when `2` is invertible and `6` is a nonzerodivisor of `R` the ring of
invariants is the polynomial ring in `j(E_t)`, over which `Λ` is free of rank six. In other
words `U_{0,3} → 𝔸¹_j` is the quotient of `U_{0,3}` by `𝔖₃`, a finite free cover of degree six.
It is part of finding `64-legendre-pinning-moduli` of `src/content/findings.ts`: the coarse
quotient of the base, not the groupoid of pinnings.

## Main results

Write `λ` for the coordinate of the Legendre ring `TauCeti.LegendreRing R`, which is
`R[λ, (λ (λ − 1))⁻¹]`, and `u` for the image of the variable of `R[X]`.

* `legendre_lambda_j`: `j(E_λ) = 256 u`, from `Folder64Legendre.legendre_j` and Tau Ceti's
  relation `(λ² − λ + 1)³ = u (λ (λ − 1))²`.
* `exists_anharmonic_of_perm`: for every permutation `σ` of the roots `0, 1, λ`, an element `g`
  of the anharmonic group sends `λ` to the parameter `t'` of `Folder64Legendre`, defined by
  `t' · scale λ σ = numer λ σ`; `exists_perm_of_anharmonic` is the converse. So the six
  substitutions of the page are exactly the anharmonic group.
* `anharmonic_j`: every element of the anharmonic group fixes `j(E_λ)`.
* `exists_eq_aeval_j_of_fixed` (main theorem): if `2` is invertible and `6` is a nonzerodivisor
  of `R`, an element of `Λ` fixed by the six substitutions is a polynomial in `j(E_λ)` with
  coefficients in `R`.
* `TauCeti.finrank_legendreRing` (Tau Ceti): `Λ` is free of rank six over `R[u]`, and `u = j/256`
  by `legendre_lambda_j`.

## Not formalised

The groupoid of Legendre pinnings and its representability by `U_{0,3} × μ₄*`, the action on
`μ₄*` through the sign, and the statement on schemes (this file is about rings: `Spec` of the
inclusion `R[j] → Λ` is the quotient map).

## References

* A. Grothendieck, folder 64, pp. 84–91 (finding `64-legendre-pinning-moduli`).
* Tau Ceti, `TauCeti/AlgebraicGeometry/ModularCurve/LegendreLine.lean`: the Legendre ring, its
  presentation over `R[u]` and its invariants (after Katz–Mazur 8.2.1).
-/

@[expose] public section

namespace Grothendieck.Folder64LegendreQuotient

open Polynomial Equiv TauCeti TauCeti.LegendreRing Grothendieck.Folder64Legendre

variable (R : Type*) [CommRing R]

/-- The image of the variable of `R[X]` in the Legendre ring: the coordinate `u = j / 256`. -/
noncomputable abbrev u : LegendreRing R := algebraMap R[X] (LegendreRing R) X

lemma isUnit_two_legendreRing [Invertible (2 : R)] : IsUnit (2 : LegendreRing R) := by
  have := (isUnit_of_invertible (2 : R)).map (algebraMap R (LegendreRing R))
  rwa [map_ofNat] at this

/-- The Legendre curve `E_λ : y² = x (x − 1) (x − λ)` over the Legendre ring is elliptic when
`2` is invertible. -/
instance instIsElliptic [Invertible (2 : R)] : (legendre (lambda R)).IsElliptic :=
  isElliptic_legendre (isUnit_two_legendreRing R) (isUnit_lambda R) (isUnit_lambda_sub_one R)

/-- `j(E_λ) = 256 u`. -/
@[montpellier "64, 84–91"]
theorem legendre_lambda_j [Invertible (2 : R)] : (legendre (lambda R)).j = 256 * u R := by
  have h := legendre_j (lambda R)
  have hrel := lambda_sq_sub_lambda_add_one_pow_three R
  have hunit : IsUnit (lambda R ^ 2 * (lambda R - 1) ^ 2) :=
    ((isUnit_lambda R).pow 2).mul ((isUnit_lambda_sub_one R).pow 2)
  refine hunit.mul_right_cancel ?_
  rw [h, hrel]
  ring

/-- Every element of the anharmonic group fixes `j(E_λ)`. -/
@[montpellier "64, 84–91"]
theorem anharmonic_j [Invertible (2 : R)] (g : LegendreRing R ≃ₐ[R[X]] LegendreRing R) :
    g (legendre (lambda R)).j = (legendre (lambda R)).j := by
  rw [legendre_lambda_j, map_mul, AlgEquiv.commutes, map_ofNat]

/-- `λ · λ⁻¹ = 1` for the image of `λ` by the inversion. -/
lemma lambda_mul_invAut : lambda R * invAut R (lambda R) = 1 := lambda_mul_invAut_lambda R

/-- The six substitutions of the page are in the anharmonic group: for a permutation `σ` of the
roots `0, 1, λ`, some `g` sends `λ` to the new parameter `t'`, `t' · scale λ σ = numer λ σ`. -/
@[montpellier "64, 84–91"]
theorem exists_anharmonic_of_perm (σ : Perm (Fin 3)) :
    ∃ g ∈ anharmonicGroup R, g (lambda R) * scale (lambda R) σ = numer (lambda R) σ := by
  have hi := lambda_mul_invAut R
  have hk := oneSubAut_invAut_lambda_mul_one_sub_lambda R
  have hS := oneSubAut_mem_anharmonicGroup R
  have hT := invAut_mem_anharmonicGroup R
  have hinv : invAut R (1 - lambda R) = 1 - invAut R (lambda R) := by rw [map_sub, map_one]
  rcases perm_fin_three σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, one_mem _, by simp [scale, numer]⟩
  · exact ⟨oneSubAut R, hS, by simp [scale, numer, swap_apply_def, -invAut_lambda]⟩
  · refine ⟨oneSubAut R * invAut R * oneSubAut R, mul_mem (mul_mem hS hT) hS, ?_⟩
    simp only [AlgEquiv.mul_apply, oneSubAut_lambda, map_sub, map_one]
    simp [scale, numer, swap_apply_def, -invAut_lambda]
    linear_combination -hk
  · exact ⟨invAut R, hT, by
      simp [scale, numer, swap_apply_def, -invAut_lambda]; linear_combination hi⟩
  · refine ⟨invAut R * oneSubAut R, mul_mem hT hS, ?_⟩
    simp only [AlgEquiv.mul_apply, oneSubAut_lambda, hinv]
    simp [scale, numer, swap_apply_def, Perm.mul_apply, -invAut_lambda]
    linear_combination hi
  · refine ⟨oneSubAut R * invAut R, mul_mem hS hT, ?_⟩
    simp only [AlgEquiv.mul_apply]
    simp [scale, numer, swap_apply_def, Perm.mul_apply, -invAut_lambda]
    linear_combination -hk

/-- Conversely, every element of the anharmonic group is one of the six substitutions. -/
@[montpellier "64, 84–91"]
theorem exists_perm_of_anharmonic {g : LegendreRing R ≃ₐ[R[X]] LegendreRing R}
    (hg : g ∈ anharmonicGroup R) :
    ∃ σ : Perm (Fin 3), g (lambda R) * scale (lambda R) σ = numer (lambda R) σ := by
  have hi := lambda_mul_invAut R
  have hk := oneSubAut_invAut_lambda_mul_one_sub_lambda R
  have hinv : invAut R (1 - lambda R) = 1 - invAut R (lambda R) := by rw [map_sub, map_one]
  rcases (mem_anharmonicGroup_iff R).1 hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [scale, numer]⟩
  · exact ⟨swap 0 1, by simp [scale, numer, swap_apply_def, -invAut_lambda]⟩
  · exact ⟨swap 1 2, by simp [scale, numer, swap_apply_def, -invAut_lambda]; linear_combination hi⟩
  · refine ⟨swap 0 2 * swap 0 1, ?_⟩
    simp only [AlgEquiv.mul_apply]
    simp [scale, numer, swap_apply_def, Perm.mul_apply, -invAut_lambda]
    linear_combination -hk
  · refine ⟨swap 0 1 * swap 0 2, ?_⟩
    simp only [AlgEquiv.mul_apply, oneSubAut_lambda, hinv]
    simp [scale, numer, swap_apply_def, Perm.mul_apply, -invAut_lambda]
    linear_combination hi
  · refine ⟨swap 0 2, ?_⟩
    simp only [AlgEquiv.mul_apply, oneSubAut_lambda, map_sub, map_one]
    simp [scale, numer, swap_apply_def, -invAut_lambda]
    linear_combination -hk

/-- An element of `R[X]` evaluated at `u` is its image in the Legendre ring. -/
lemma aeval_u (c : R[X]) : aeval (u R) c = algebraMap R[X] (LegendreRing R) c := by
  have := aeval_algHom_apply (IsScalarTower.toAlgHom R R[X] (LegendreRing R)) X c
  simpa [aeval_X_left_apply] using this

/-- **The quotient of `U_{0,3}` by the six substitutions is the `j`-line.** If `2` is invertible
and `6` is a nonzerodivisor of `R`, an element of `R[λ, (λ (λ − 1))⁻¹]` fixed by the six
substitutions of the roots is a polynomial in `j(E_λ)` with coefficients in `R`. -/
@[montpellier "64, 84–91"]
theorem exists_eq_aeval_j_of_fixed [Invertible (2 : R)] (h6 : (6 : R) ∈ nonZeroDivisors R)
    (a : LegendreRing R) (ha : ∀ g ∈ anharmonicGroup R, g a = a) :
    ∃ P : R[X], a = aeval (legendre (lambda R)).j P := by
  obtain ⟨c, hc⟩ := (isInvariant_anharmonicGroup R h6).isInvariant a fun g => ha g g.property
  refine ⟨c.comp (C ((⅟(2 : R)) ^ 8) * X), ?_⟩
  have hu : aeval (legendre (lambda R)).j (C ((⅟(2 : R)) ^ 8) * X) = u R := by
    rw [map_mul, aeval_C, aeval_X, legendre_lambda_j, ← mul_assoc, map_pow]
    have h2 : algebraMap R (LegendreRing R) (⅟(2 : R)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap R (LegendreRing R)) 2, ← map_mul, invOf_mul_self, map_one]
    linear_combination (algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 7 * 2 ^ 7 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 6 * 2 ^ 6 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 5 * 2 ^ 5 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 4 * 2 ^ 4 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 3 * 2 ^ 3 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) ^ 2 * 2 ^ 2 +
      algebraMap R (LegendreRing R) (⅟(2 : R)) * 2 + 1) * u R * h2
  rw [aeval_comp, hu, aeval_u, hc]

end Grothendieck.Folder64LegendreQuotient
