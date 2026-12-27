/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.LinearAlgebra.Folder140_3Borel
public import Grothendieck.NumberTheory.Folder140_3Norms
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 105–115: the cocycles of `ρ` in `GL(2, ℤ_ℓ)`

`ρ` is the matrix `(0, 1; -1, 1)`, with `ρ³ = -1`, and `ρ(g) = ρ g ρ⁻¹`. The pages solve
`g ρ(g) ρ²(g) = 1`, (82), for `g = (a, b; c, d)` of determinant `δ`.

## What is proved

* `isCocycle_iff`: page 109, the proposition, over any integral domain. The page writes the
  condition 1° as `c + d - b = 1`. The formula (83) of page 107 and the corollary of page 109 have
  `1/δ` there, and this is what is proved; the two agree for `δ = 1`.
  `isCocycle_scalar`: the scalar matrix of `x`, `x³ = 1`, is a solution with `c + d - b = x`.
  `not_both`: the two cases exclude each other if `3 ≠ 0`.
* `isCocycle_iff_of_ne`, `isCocycle_iff_of_eq`: page 109, the corollary.
* `exists_commutator`: an answer to the question 3° of page 110. Over `ℤ_ℓ`, the `ξ` of
  determinant `1` with `C + D - B = 1` are the `λ ρ(λ)⁻¹` with `det λ = ± 1`, and `det λ = 1` is
  possible if `ℓ ≠ 3`. By the proposition, the only other solution of determinant `1` is `-ρ⁻¹`.
  `exists_commutator_two`: for `ℓ = 2` and `ξ ≡ 1` modulo `2`, there is such a `λ ≡ 1` modulo `2`.
* `symm_iff`: pages 113–114, (93) and (96). `mod_three`: pages 114–115, `p ≡ δ` modulo `3`.

The proof of the proposition uses the trace `c + d - b` of `g ρ`, not the coefficients of the pages.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 105–115; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R : Type*} [CommRing R]

/-- Page 106, (82): `g ρ(g) ρ²(g) = 1`, with `ρ(g) = ρ g ρ⁻¹` and `ρ²(g) = ρ⁻¹ g ρ`. -/
def IsCocycle (g : GL (Fin 2) R) : Prop :=
  g * (rhoG * g * rhoG⁻¹) * (rhoG⁻¹ * g * rhoG) = 1

lemma isCocycle_iff_cube (g : GL (Fin 2) R) : IsCocycle g ↔ (g * rhoG) ^ 3 = -1 := by
  have h1 : (rhoG : GL (Fin 2) R)⁻¹ * (rhoG : GL (Fin 2) R)⁻¹ = -(rhoG : GL (Fin 2) R) := by
    rw [← _root_.mul_inv_rev, inv_eq_iff_mul_eq_one]
    apply glExt <;> simp [rhoG_val]
  have h2 : g * (rhoG * g * rhoG⁻¹) * (rhoG⁻¹ * g * rhoG) = -(g * rhoG) ^ 3 := by
    calc _ = g * rhoG * g * (rhoG⁻¹ * rhoG⁻¹) * g * rhoG := by group
      _ = _ := by
        rw [h1, mul_neg, neg_mul, neg_mul, pow_succ, sq]
        simp only [mul_assoc]
  rw [IsCocycle, h2, neg_eq_iff_eq_neg]

/-- The equation (82) in terms of the trace `t = c + d - b` of `g ρ`. -/
lemma isCocycle_iff_coeff (g : GL (Fin 2) R) {a b c d δ t : R} (hg : g.val = !![a, b; c, d])
    (hδ : a * d - b * c = δ) (ht : c + d - b = t) :
    IsCocycle g ↔ (t ^ 2 - δ) * (a + b) = 0 ∧ (t ^ 2 - δ) * d = 0 ∧
      (t ^ 2 - δ) * b + t * δ = 1 ∧ (t ^ 2 - δ) * (c + d) - t * δ = -1 := by
  have h1 : ((g * rhoG) ^ 3).val = !![-((t ^ 2 - δ) * b) - t * δ, (t ^ 2 - δ) * (a + b);
      -((t ^ 2 - δ) * d), (t ^ 2 - δ) * (c + d) - t * δ] := by
    have h2 : ((g * rhoG) ^ 3).val = g.val * !![0, 1; -1, 1] * (g.val * !![0, 1; -1, 1]) *
      (g.val * !![0, 1; -1, 1]) := by
      rw [pow_succ, sq]
      rfl
    rw [h2, hg]
    subst hδ ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [isCocycle_iff_cube, ← Units.val_inj, h1]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, neg_zero]
      at h00 h01 h10 h11
    exact ⟨h01, by linear_combination -h10, by linear_combination -h00, h11⟩
  · rintro ⟨h01, h10, h00, h11⟩
    rw [h01, h10, h11, show -((t ^ 2 - δ) * b) - t * δ = -1 by linear_combination -h00]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Page 109, the proposition, over an integral domain: `g ρ(g) ρ²(g) = 1` if and only if `δ³ = 1`
and one of two cases holds, 1° `c + d - b = 1/δ`, 2° `g = -δ' ρ⁻¹`, where `δ' = 1/δ = δ²`. In 1° the
page writes `1` for `1/δ`; see the header. In 2° the page also writes out the matrix of `ρ⁻¹`, with
the opposite signs in its first row; the formula `-δ' ρ⁻¹` is the right one. -/
@[montpellier "140-3, 109"]
theorem isCocycle_iff [IsDomain R] (g : GL (Fin 2) R) {a b c d δ : R} (hg : g.val = !![a, b; c, d])
    (hδ : a * d - b * c = δ) :
    IsCocycle g ↔ δ ^ 3 = 1 ∧
      (c + d - b = δ ^ 2 ∨ g.val = -δ ^ 2 • (rhoG⁻¹ : GL (Fin 2) R).val) := by
  rw [isCocycle_iff_coeff g hg hδ rfl, rhoG_inv_val, hg]
  set t := c + d - b with ht
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases mul_eq_zero.1 h2 with h5 | rfl
    · have h6 : t * δ = 1 := by linear_combination h3 - b * h5
      have h7 : δ ^ 3 = 1 := by linear_combination -δ ^ 2 * h5 + (t * δ + 1) * h6
      exact ⟨h7, .inl (by linear_combination -t * h7 + δ ^ 2 * h6)⟩
    · by_cases h5 : t ^ 2 - δ = 0
      · have h6 : t * δ = 1 := by linear_combination h3 - b * h5
        have h7 : δ ^ 3 = 1 := by linear_combination -δ ^ 2 * h5 + (t * δ + 1) * h6
        exact ⟨h7, .inl (by linear_combination -t * h7 + δ ^ 2 * h6)⟩
      · have h6 : a + b = 0 := (mul_eq_zero.1 h1).resolve_left h5
        have h7 : c + b = 0 := by
          refine (mul_eq_zero.1 (?_ : (t ^ 2 - δ) * (c + b) = 0)).resolve_left h5
          linear_combination h3 + h4
        have hc : c = -b := by linear_combination h7
        have ha : a = -b := by linear_combination h6
        have hδb : δ = b ^ 2 := by rw [← hδ, hc]; ring
        have htb : t = -2 * b := by rw [ht, hc]; ring
        have h8 : b ^ 3 = 1 := by
          rw [htb, hδb] at h3
          linear_combination h3
        have h9 : δ ^ 2 = b := by rw [hδb]; linear_combination b * h8
        refine ⟨by rw [hδb]; linear_combination (b ^ 3 + 1) * h8, .inr ?_⟩
        rw [h9, ha, hc]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨h1, h2 | h2⟩
    · have h3 : t ^ 2 - δ = 0 := by rw [h2]; linear_combination δ * h1
      have h4 : t * δ = 1 := by rw [h2]; linear_combination h1
      rw [h3, h4]
      simp
    · have h00 : a = -δ ^ 2 := by simpa using congr_fun (congr_fun h2 0) 0
      have h01 : b = δ ^ 2 := by simpa using congr_fun (congr_fun h2 0) 1
      have h10 : c = -δ ^ 2 := by simpa using congr_fun (congr_fun h2 1) 0
      have h11 : d = 0 := by simpa using congr_fun (congr_fun h2 1) 1
      rw [ht, h00, h01, h10, h11]
      refine ⟨by ring, by ring, ?_, ?_⟩
      · linear_combination (4 * δ ^ 3 + 1) * h1
      · linear_combination -(4 * δ ^ 3 + 1) * h1

/-- Page 109: the two cases of the proposition exclude each other, if `3 ≠ 0`. -/
@[montpellier "140-3, 109"]
theorem not_both [IsDomain R] (h3 : (3 : R) ≠ 0) (g : GL (Fin 2) R) {a b c d δ : R}
    (hg : g.val = !![a, b; c, d]) (hδ : δ ^ 3 = 1) :
    ¬ (c + d - b = δ ^ 2 ∧ g.val = -δ ^ 2 • (rhoG⁻¹ : GL (Fin 2) R).val) := by
  rintro ⟨h1, h2⟩
  rw [rhoG_inv_val, hg] at h2
  have h01 : b = δ ^ 2 := by simpa using congr_fun (congr_fun h2 0) 1
  have h10 : c = -δ ^ 2 := by simpa using congr_fun (congr_fun h2 1) 0
  have h11 : d = 0 := by simpa using congr_fun (congr_fun h2 1) 1
  apply h3
  rw [h01, h10, h11] at h1
  linear_combination -δ * h1 - 3 * hδ

/-- The scalar matrix of `x`, with `x³ = 1`, is a solution of (82) for which `c + d - b = x`. -/
lemma isCocycle_scalar (g : GL (Fin 2) R) {x : R} (hx : x ^ 3 = 1) (hg : g.val = !![x, 0; 0, x]) :
    IsCocycle g :=
  (isCocycle_iff_coeff g hg rfl rfl).2
    ⟨by ring, by ring, by linear_combination hx, by linear_combination -hx⟩

/-- Page 109, the corollary, first part: the solutions with `a + b ≠ 0`, which are in the case 1°.
The page writes `c = (a (b + δ') - δ) / (a + b)`. -/
@[montpellier "140-3, 109"]
theorem isCocycle_iff_of_ne [IsDomain R] (g : GL (Fin 2) R) {a b c d δ : R}
    (hg : g.val = !![a, b; c, d]) (hab : a + b ≠ 0) :
    (a * d - b * c = δ ∧ IsCocycle g) ↔
      δ ^ 3 = 1 ∧ d = b - c + δ ^ 2 ∧ (a + b) * c = a * (b + δ ^ 2) - δ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4 | h4⟩ := (isCocycle_iff g hg h1).1 h2
    · exact ⟨h3, by linear_combination h4, by linear_combination -h1 + a * h4⟩
    · rw [rhoG_inv_val, hg] at h4
      have h00 : a = -δ ^ 2 := by simpa using congr_fun (congr_fun h4 0) 0
      have h01 : b = δ ^ 2 := by simpa using congr_fun (congr_fun h4 0) 1
      exact (hab (by rw [h00, h01]; ring)).elim
  · rintro ⟨h1, h2, h3⟩
    have h4 : a * d - b * c = δ := by linear_combination a * h2 - h3
    exact ⟨h4, (isCocycle_iff g hg h4).2 ⟨h1, .inl (by linear_combination h2)⟩⟩

/-- Page 109, the corollary, second part: the solutions in the case 1° with `a + b = 0`; `u` is a
root of `u² + u + 1`, and `u' = u²`. -/
@[montpellier "140-3, 109"]
theorem isCocycle_iff_of_eq [IsDomain R] (g : GL (Fin 2) R) {a b c d δ : R}
    (hg : g.val = !![a, b; c, d]) :
    (a * d - b * c = δ ∧ IsCocycle g ∧ c + d - b = δ ^ 2 ∧ a + b = 0) ↔
      δ ^ 3 = 1 ∧ ∃ u, u ^ 2 + u + 1 = 0 ∧ a = -u * δ ^ 2 ∧ b = u * δ ^ 2 ∧
        d = -δ ^ 2 * u ^ 2 - c := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 := ((isCocycle_iff g hg h1).1 h2).1
    have h6 : b ^ 2 + b * δ ^ 2 + δ = 0 := by
      linear_combination -h1 - b * h3 + d * h4
    refine ⟨h5, b * δ, ?_, ?_, ?_, ?_⟩
    · linear_combination δ ^ 2 * h6 - (1 + b * δ) * h5
    · linear_combination h4 + b * h5
    · linear_combination -b * h5
    · linear_combination h3 + δ * h6 + (δ * b ^ 2 - b) * h5
  · rintro ⟨h1, u, h2, h3, h4, h5⟩
    have h6 : a * d - b * c = δ := by
      rw [h3, h4, h5]
      linear_combination (u - 1) * δ ^ 4 * h2 + δ * h1
    have h7 : c + d - b = δ ^ 2 := by
      rw [h4, h5]
      linear_combination -δ ^ 2 * h2
    exact ⟨h6, (isCocycle_iff g hg h6).2 ⟨h1, .inl h7⟩, h7, by rw [h3, h4]; ring⟩

/-! ### Page 110: the question 3° -/

/-- Page 111: `C + D - B = 1` for `ξ = λ ρ(λ)⁻¹`. -/
@[montpellier "140-3, 111"]
theorem trace_commutator (l : GL (Fin 2) R) {A B C D : R}
    (h : (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D]) : C + D - B = 1 := by
  have h1 : (l * (rhoG * l * rhoG⁻¹)⁻¹ * rhoG).val.trace = C + D - B := by
    rw [Units.val_mul, h, rhoG_val, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h2 : l * (rhoG * l * rhoG⁻¹)⁻¹ * rhoG = l * rhoG * l⁻¹ := by group
  rw [← h1, h2, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left,
    rhoG_val, Matrix.trace_fin_two]
  simp

/-- The matrix with columns `w` and `-ξ ρ w`, for `w = (m + n ξ ρ) (x, y)`. -/
lemma exists_commutator_aux {A B C D : R} (h1 : A * D - B * C = 1) (h2 : C + D - B = 1)
    (x y m n : R) {β : R} (hβ : IsUnit β)
    (h : (m ^ 2 + m * n + n ^ 2) * (D * x ^ 2 - (B + C + D) * x * y + (A + B) * y ^ 2) = β) :
    ∃ l : GL (Fin 2) R, l.val.det = β ∧
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  set w₁ := m * x + n * (-B * x + (A + B) * y) with hw₁
  set w₂ := m * y + n * (-D * x + (C + D) * y) with hw₂
  let L : Matrix (Fin 2) (Fin 2) R :=
    !![w₁, -(-B * w₁ + (A + B) * w₂); w₂, -(-D * w₁ + (C + D) * w₂)]
  have hdet : L.det = β := by
    rw [Matrix.det_fin_two_of, ← h, hw₁, hw₂]
    obtain rfl : B = C + D - 1 := by linear_combination -h2
    linear_combination n ^ 2 * (A * y ^ 2 - 2 * C * x * y + C * y ^ 2 + D * x ^ 2 - 2 * D * x * y +
      D * y ^ 2 + x * y - y ^ 2) * h1
  have hu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).2 (hdet ▸ hβ)
  obtain ⟨l, hl⟩ := hu
  obtain ⟨X, hX⟩ := (Matrix.isUnit_iff_isUnit_det !![A, B; C, D]).2 (by
    rw [Matrix.det_fin_two_of, h1]
    exact isUnit_one)
  refine ⟨l, by rw [hl, hdet], ?_⟩
  have h3 : X * rhoG * l = l * rhoG := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hl, hX, rhoG_val]
    obtain rfl : B = C + D - 1 := by linear_combination -h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination w₁ * h1
    · linear_combination w₂ * h1
  have h4 : l * (rhoG * l * rhoG⁻¹)⁻¹ = X := by
    calc _ = l * rhoG * l⁻¹ * rhoG⁻¹ := by group
      _ = X := by rw [← h3]; group
  rw [h4, hX]

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The quadratic form of the preceding lemma takes a unit as value. -/
lemma exists_unit_value {A B C D : ℤ_[ℓ]} (h1 : A * D - B * C = 1) (h2 : C + D - B = 1) :
    ∃ x y : ℤ_[ℓ], IsUnit (D * x ^ 2 - (B + C + D) * x * y + (A + B) * y ^ 2) := by
  by_contra! h
  have h3 (z : ℤ_[ℓ]) (hz : ¬ IsUnit z) : (ℓ : ℤ_[ℓ]) ∣ z := by
    rwa [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
  obtain ⟨p, hp⟩ := h3 D (by simpa using h 1 0)
  obtain ⟨q, hq⟩ := h3 (A + B) (by simpa using h 0 1)
  obtain ⟨r, hr⟩ := h3 _ (h 1 1)
  have h4 : ((ℓ : ℤ_[ℓ]) ^ 2) ∣ ((3 : ℤ) : ℤ_[ℓ]) := by
    refine ⟨4 * p * q - (p + q - r) ^ 2, ?_⟩
    have h5 : B + C + D = ℓ * (p + q - r) := by linear_combination hp + hq - hr
    have h6 : 4 * (D * (A + B)) - (B + C + D) ^ 2 = 3 := by
      obtain rfl : B = C + D - 1 := by linear_combination -h2
      linear_combination 4 * h1
    push_cast
    rw [← h6, h5, hq, hp]
    ring
  rw [PadicInt.pow_p_dvd_int_iff] at h4
  have h5 := Int.le_of_dvd (by norm_num) h4
  have h6 : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  nlinarith

lemma two_ne_zero_three : (2 : ZMod 3) ≠ 0 := by decide

lemma zmod_three : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide

/-- Up to sign, every unit of `ℤ_ℓ` is `c² + cd + d²`; for `ℓ ≠ 3` the sign is not needed, by the
corollary of page 118. -/
lemma exists_norm (β : ℤ_[ℓ]) (hβ : IsUnit β) :
    ∃ e : ℤ_[ℓ], (e = 1 ∨ e = -1) ∧ (ℓ ≠ 3 → e = 1) ∧
      ∃ c d : ℤ_[ℓ], c ^ 2 + c * d + d ^ 2 = e * β := by
  by_cases h3 : ℓ = 3
  · subst h3
    have hβ0 : PadicInt.toZMod β ≠ 0 := fun h => by
      rw [toZMod_eq_zero_iff, ← PadicInt.isUnit_iff.1 hβ] at h
      exact lt_irrefl _ h
    have h1 : ∃ e : ℤ_[3], (e = 1 ∨ e = -1) ∧ PadicInt.toZMod (e * β) = 1 := by
      rcases zmod_three _ hβ0 with h | h
      · exact ⟨1, .inl rfl, by rw [one_mul, h]⟩
      · exact ⟨-1, .inr rfl, by rw [neg_one_mul, map_neg, h, neg_neg]⟩
    obtain ⟨e, he, h2⟩ := h1
    let F : Polynomial ℤ_[3] := Polynomial.X ^ 2 - Polynomial.C (e * β)
    have hF (z : ℤ_[3]) : F.aeval z = z ^ 2 - e * β := by simp [F]
    have hF' (z : ℤ_[3]) : F.derivative.aeval z = 2 * z := by
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero]
      simp
    have hnorm : ‖F.aeval (1 : ℤ_[3])‖ < ‖F.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
      have h4 : PadicInt.toZMod (2 * 1 : ℤ_[3]) ≠ 0 := by
        rw [mul_one, map_ofNat]
        exact two_ne_zero_three
      rw [hF', norm_eq_one_of_toZMod_ne_zero h4, one_pow, hF, ← toZMod_eq_zero_iff, map_sub, h2]
      simp
    obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
    rw [hF] at hz
    exact ⟨e, he, fun h => (h rfl).elim, z, 0, by linear_combination hz⟩
  · obtain ⟨c, d, h⟩ := corollaire_p118 h3 β hβ
    exact ⟨1, .inl rfl, fun _ => rfl, c, d, by rw [h, one_mul]⟩

/-- Page 110, the question 3°, at a prime `ℓ`: the `ξ = (A, B; C, D)` of determinant `1` with
`C + D - B = 1`, the case 1° of page 109, are the `λ ρ(λ)⁻¹` with `det λ = ± 1`, and `det λ = 1` is
possible if `ℓ ≠ 3`. The page asks for `Ẑ` and says that it is enough to look at each `ℓ`. -/
@[montpellier "140-3, 110"]
theorem exists_commutator {A B C D : ℤ_[ℓ]} (h1 : A * D - B * C = 1) :
    C + D - B = 1 ↔ ∃ l : GL (Fin 2) ℤ_[ℓ], (l.val.det = 1 ∨ l.val.det = -1) ∧
      (ℓ ≠ 3 → l.val.det = 1) ∧ (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  refine ⟨fun h2 => ?_, fun ⟨l, _, _, h⟩ => trace_commutator l h⟩
  obtain ⟨x, y, hxy⟩ := exists_unit_value h1 h2
  obtain ⟨v, hv⟩ := hxy
  obtain ⟨e, he, he3, m, n, hmn⟩ := exists_norm (v⁻¹ : ℤ_[ℓ]ˣ).val (v⁻¹).isUnit
  have h3 : IsUnit e := by
    rcases he with rfl | rfl
    exacts [isUnit_one, isUnit_one.neg]
  obtain ⟨l, hl, h4⟩ := exists_commutator_aux h1 h2 x y m n h3
    (by rw [hmn, ← hv, mul_assoc, Units.inv_mul, mul_one])
  exact ⟨l, by rwa [hl], by rwa [hl], h4⟩

/-- Page 110, the question 3° with the condition `ξ ≡ 1` modulo `2`, which concerns `ℓ = 2` only:
one can take `λ ≡ 1` modulo `2`, of determinant `1`. -/
@[montpellier "140-3, 110"]
theorem exists_commutator_two {A B C D : ℤ_[2]} (h1 : A * D - B * C = 1) (h2 : C + D - B = 1)
    (hA : PadicInt.toZMod A = 1) (hB : PadicInt.toZMod B = 0) (hC : PadicInt.toZMod C = 0)
    (hD : PadicInt.toZMod D = 1) :
    ∃ l : GL (Fin 2) ℤ_[2], l.val.det = 1 ∧ l.val.map PadicInt.toZMod = 1 ∧
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  obtain ⟨l, -, hl, h3⟩ := (exists_commutator h1).1 h2
  have h4 := hl (by decide)
  let f : GL (Fin 2) ℤ_[2] →* GL (Fin 2) (ZMod 2) := Matrix.GeneralLinearGroup.map PadicInt.toZMod
  have hf (z : GL (Fin 2) ℤ_[2]) : (f z).val = z.val.map PadicInt.toZMod := rfl
  have hr : f rhoG = rhoG := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [hf, rhoG_val, rhoG_val]
    fin_cases i <;> fin_cases j <;> simp
  have h5 : f l * (rhoG * f l * rhoG⁻¹)⁻¹ = 1 := by
    rw [← hr, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
    refine Units.ext ?_
    rw [hf, h3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hB, hC, hD]
  have h6 : ∀ z : GL (Fin 2) (ZMod 2), z * (rhoG * z * rhoG⁻¹)⁻¹ = 1 →
      ∃ i : Fin 3, z * rhoG ^ (i : ℕ) = 1 := by decide +kernel
  obtain ⟨i, hi⟩ := h6 _ h5
  refine ⟨l * rhoG ^ (i : ℕ), ?_, ?_, ?_⟩
  · have h7 : (rhoG : GL (Fin 2) ℤ_[2]).val.det = 1 := by
      rw [rhoG_val, Matrix.det_fin_two_of]
      ring
    rw [Units.val_mul, Matrix.det_mul, h4, Units.val_pow_eq_pow_val, Matrix.det_pow, h7, one_pow,
      one_mul]
  · rw [← hf, map_mul, map_pow, hr, hi]
    rfl
  · rw [← h3]
    refine congr_arg Units.val ?_
    have h7 : rhoG * (l * rhoG ^ (i : ℕ)) * rhoG⁻¹ = rhoG * l * rhoG⁻¹ * rhoG ^ (i : ℕ) := by
      have h8 := (Commute.refl (rhoG : GL (Fin 2) ℤ_[2])).pow_right (i : ℕ) |>.inv_left
      rw [mul_assoc, mul_assoc l, ← h8.eq]
      simp only [mul_assoc]
    rw [h7]
    group

/-! ### Pages 113–115: the multiplier -/

/-- Pages 113 and 114, (93) and (96): for `ξ = λ ρ(λ)⁻¹`, with `λ = (a, b; c, d)` of determinant
`δ = ± 1`, one has `D = δ (c² + d² + cd)`, and `h_0 = l_0^{-γ} ξ` is a symmetric matrix if and only
if `(2γ + 1) D = 1`. -/
@[montpellier "140-3, 113", montpellier "140-3, 114"]
theorem symm_iff (l : GL (Fin 2) R) {a b c d δ A B C D : R} (γ : R) (hl : l.val = !![a, b; c, d])
    (hδ : l.val.det = δ) (hδ' : δ = 1 ∨ δ = -1)
    (h : (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D]) :
    D = δ * (c ^ 2 + d ^ 2 + c * d) ∧
      (((epsG (-(2 * γ)) * (l * (rhoG * l * rhoG⁻¹)⁻¹)).val).IsSymm ↔ (2 * γ + 1) * D = 1) := by
  have h1 := trace_commutator l h
  constructor
  · have h2 : l * (rhoG * l * rhoG⁻¹)⁻¹ * (rhoG * l * rhoG⁻¹) = l := by group
    have h3 := congr_arg Units.val h2
    rw [Units.val_mul, h, Units.val_mul, Units.val_mul, rhoG_val, rhoG_inv_val, hl] at h3
    have h10 := congr_fun (congr_fun h3 1) 0
    have h11 := congr_fun (congr_fun h3 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h11
    rw [hl, Matrix.det_fin_two_of] at hδ
    have h4 : δ ^ 2 = 1 := by rcases hδ' with rfl | rfl <;> ring
    have h5 : D * δ = c ^ 2 + d ^ 2 + c * d := by
      rw [← hδ]
      linear_combination c * h10 + (c + d) * h11
    linear_combination δ * h5 - D * h4
  · rw [Units.val_mul, h, epsG_val, Matrix.IsSymm, ← Matrix.ext_iff, Fin.forall_fin_two,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [neg_neg, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons,
      one_smul, tail_cons, smul_cons, smul_eq_mul, smul_empty, empty_vecMul, add_zero, add_cons,
      empty_add_empty, Matrix.symm_of, zero_smul, zero_add, empty_mul, coe_rowEquiv, row_of,
      Fin.isValue, transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, true_and, and_true]
    constructor
    · rintro ⟨h2, -⟩
      linear_combination -h2 + h1
    · intro h2
      exact ⟨by linear_combination -h2 + h1, by linear_combination h2 - h1⟩

/-- Pages 114 and 115, (98): with `p = 2γ + 1` and `p D = 1`, `p ≡ δ` modulo `3`. The reduction
modulo `3` is a homomorphism `f` to `ℤ/3ℤ`. -/
@[montpellier "140-3, 114–115"]
theorem mod_three (f : R →+* ZMod 3) {c d δ p : R} (hδ : δ = 1 ∨ δ = -1)
    (h : p * (δ * (c ^ 2 + d ^ 2 + c * d)) = 1) : f p = f δ := by
  have h1 := congr_arg f h
  have h2 : f δ = 1 ∨ f δ = -1 := by
    rcases hδ with rfl | rfl
    · exact .inl (map_one f)
    · exact .inr (by rw [map_neg, map_one])
  simp only [map_mul, map_add, map_pow, map_one] at h1
  generalize f p = P at *
  generalize f δ = Δ at *
  generalize f c = x at *
  generalize f d = y at *
  revert P Δ x y
  decide +kernel

end Grothendieck.Folder140_3
