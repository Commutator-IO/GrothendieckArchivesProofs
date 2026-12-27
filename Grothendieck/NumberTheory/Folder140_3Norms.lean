/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, page 118: the units of `ℤ_ℓ` are values of `c² + cd + d²`

Page 118 of folder 140-3 (his p. 349), Corollaire: for a prime `ℓ ≠ 3`, every `β ∈ ℤ_ℓ^*` is
of the form `c² + cd + d²`, and also of the form `−(3(c² + cd) + d²)`; for `ℓ = 2` one may take
`c ≡ 0` and `d ≡ 1` modulo 2; for `ℓ = 3`, `β` is of the first form iff `β ≡ 1`, and of the second
iff `β ≡ −1`, modulo 3. (By the determinant
formula of folder 140-1, page 1,
`det(cρ + d) = c² det ρ + cd Tr ρ + d²`, the values of `c² + cd + d²` are the determinants of
the matrices `cρ + d` for `det ρ = Tr ρ = 1`, that is `ρ³ = −1`, folder 140-3, page 329.)

The page was located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours.

## Main results

* `exists_zmod`: over `𝔽_ℓ`, `ℓ ≠ 3`, every non-zero `β` is `c² + cd + d²` with `2c + d ≠ 0`
  (by Mathlib's `FiniteField.exists_root_sum_quadratic` applied to `u² + 3v² = 4β`);
* `corollaire_p118`: every unit of `ℤ_ℓ` is `c² + cd + d²` (Hensel's lemma, Mathlib's
  `hensels_lemma`, in `c` for fixed `d`);
* `corollaire_p118'`: every unit of `ℤ_ℓ` is `−(3(c² + cd) + d²)`;
* `corollaire_p118_two`: for `ℓ = 2`, the same with `c ≡ 0` and `d ≡ 1` modulo 2;
* `corollaire_p118_three`: for `ℓ = 3`, the first form iff `β ≡ 1`, the second iff `β ≡ −1`
  modulo 3, and the two cases exclude each other.

## References

* A. Grothendieck, cote 140-3, p. 118 (his p. 349), Corollaire;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Polynomial

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

lemma three_ne_zero (h3 : ℓ ≠ 3) : (3 : ZMod ℓ) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_three).1 this
  exact h3 this

/-- Over `𝔽_ℓ`, `ℓ ≠ 3`, every non-zero `β` is `c² + cd + d²` with `2c + d ≠ 0`. -/
@[montpellier "140-3, 118"]
theorem exists_zmod (h3 : ℓ ≠ 3) (β : ZMod ℓ) (hβ : β ≠ 0) :
    ∃ c d : ZMod ℓ, c ^ 2 + c * d + d ^ 2 = β ∧ 2 * c + d ≠ 0 := by
  have hrep : ∃ c d : ZMod ℓ, c ^ 2 + c * d + d ^ 2 = β := by
    rcases hℓ.out.eq_two_or_odd with h2 | hodd
    · subst h2
      refine ⟨0, 1, ?_⟩
      unfold ZMod at β hβ
      fin_cases β
      · exact absurd rfl hβ
      · rfl
    · have h2 : (2 : ZMod ℓ) ≠ 0 := by
        intro h
        have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at this
        have := (Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1 this
        omega
      obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic
        (f := X ^ 2) (g := C 3 * X ^ 2 - C (4 * β)) (degree_X_pow 2)
        (by rw [degree_sub_eq_left_of_degree_lt] <;>
              rw [degree_C_mul_X_pow 2 (three_ne_zero h3)] <;>
              [rfl; exact lt_of_le_of_lt degree_C_le (by norm_num)])
        (by rw [ZMod.card]; exact hodd)
      simp only [eval_pow, eval_X, eval_sub, eval_mul, eval_C] at huv
      refine ⟨(u - v) / 2, v, ?_⟩
      field_simp
      linear_combination huv
  obtain ⟨c, d, hcd⟩ := hrep
  by_cases h : 2 * c + d = 0
  · refine ⟨d, c, by linear_combination hcd, fun h' => hβ ?_⟩
    have hc : (3 : ZMod ℓ) * c = 0 := by linear_combination 2 * h - h'
    have hc0 : c = 0 := (mul_eq_zero.1 hc).resolve_left (three_ne_zero h3)
    have hd0 : d = 0 := by rw [hc0] at h; simpa using h
    rw [← hcd, hc0, hd0]
    ring
  · exact ⟨c, d, hcd, h⟩

lemma toZMod_eq_zero_iff (x : ℤ_[ℓ]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

lemma norm_eq_one_of_toZMod_ne_zero {x : ℤ_[ℓ]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (not_lt.1 fun h' => h ((toZMod_eq_zero_iff x).2 h'))

/-- The Corollaire of page 118: for a prime `ℓ ≠ 3`, every unit of `ℤ_ℓ` is `c² + cd + d²`. -/
@[montpellier "140-3, 118"]
theorem corollaire_p118 (h3 : ℓ ≠ 3) (β : ℤ_[ℓ]) (hβ : IsUnit β) :
    ∃ c d : ℤ_[ℓ], c ^ 2 + c * d + d ^ 2 = β := by
  have hβ0 : PadicInt.toZMod β ≠ 0 := fun h =>
    by rw [toZMod_eq_zero_iff, ← PadicInt.isUnit_iff.1 hβ] at h; exact lt_irrefl _ h
  obtain ⟨c₀, d₀, hcd, hder⟩ := exists_zmod h3 _ hβ0
  set a : ℤ_[ℓ] := (c₀.val : ℤ_[ℓ])
  set d : ℤ_[ℓ] := (d₀.val : ℤ_[ℓ])
  have ha : PadicInt.toZMod a = c₀ := by simp [a]
  have hd : PadicInt.toZMod d = d₀ := by simp [d]
  let F : ℤ_[ℓ][X] := X ^ 2 + C d * X + C (d ^ 2 - β)
  have hF : ∀ z : ℤ_[ℓ], F.aeval z = z ^ 2 + z * d + d ^ 2 - β := fun z => by
    simp [F]
    ring
  have hF' : ∀ z : ℤ_[ℓ], F.derivative.aeval z = 2 * z + d := fun z => by
    simp only [F, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C, add_zero]
    simp
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    have h2' : PadicInt.toZMod (2 : ℤ_[ℓ]) = 2 := map_ofNat _ 2
    rw [hF', norm_eq_one_of_toZMod_ne_zero (x := 2 * a + d) (by simpa [ha, hd, h2'] using hder),
      one_pow, hF,
      ← toZMod_eq_zero_iff]
    simp [ha, hd, hcd]
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, d, ?_⟩
  rw [hF] at hz
  linear_combination hz

/-- The Corollaire of page 118, second form: every unit of `ℤ_ℓ` is `−(3(c² + cd) + d²)`. -/
@[montpellier "140-3, 118"]
theorem corollaire_p118' (h3 : ℓ ≠ 3) (β : ℤ_[ℓ]) (hβ : IsUnit β) :
    ∃ c d : ℤ_[ℓ], -(3 * (c ^ 2 + c * d) + d ^ 2) = β := by
  obtain ⟨x, c, h⟩ := corollaire_p118 h3 (-β) hβ.neg
  exact ⟨c, x - c, by linear_combination -h⟩

/-- In `ℤ₂`, every `m` is `z (2 z + 1)`. -/
lemma exists_mul_two_mul_add_one (m : ℤ_[2]) : ∃ z : ℤ_[2], z * (2 * z + 1) = m := by
  let F : ℤ_[2][X] := C 2 * X ^ 2 + X - C m
  have hF : ∀ z : ℤ_[2], F.aeval z = z * (2 * z + 1) - m := fun z => by
    simp [F]
    ring
  have hF' : ∀ z : ℤ_[2], F.derivative.aeval z = 2 * (2 * z) + 1 := fun z => by
    simp [F, one_add_one_eq_two]
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := (map_ofNat _ 2).trans rfl
  have hnorm : ‖F.aeval m‖ < ‖F.derivative.aeval m‖ ^ 2 := by
    rw [hF', norm_eq_one_of_toZMod_ne_zero (x := 2 * (2 * m) + 1) (by simp [h2]), one_pow, hF,
      ← toZMod_eq_zero_iff]
    simp [h2]
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  exact ⟨z, by rw [hF] at hz; linear_combination hz⟩

lemma exists_two_adic_unit_eq {β : ℤ_[2]} (hβ : IsUnit β) : ∃ m, β = 2 * m + 1 := by
  have h : PadicInt.toZMod (β - 1) = 0 := by
    have h0 : PadicInt.toZMod β ≠ 0 := fun h => by
      rw [toZMod_eq_zero_iff, ← PadicInt.isUnit_iff.1 hβ] at h
      exact lt_irrefl _ h
    rw [map_sub, map_one, sub_eq_zero]
    exact Fin.eq_one_of_ne_zero _ h0
  rw [toZMod_eq_zero_iff, PadicInt.norm_lt_one_iff_dvd] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by push_cast at hm; linear_combination hm⟩

/-- The Corollaire of page 118 for `ℓ = 2`: in the two forms one may take `c ≡ 0` and `d ≡ 1`
modulo 2. -/
@[montpellier "140-3, 118"]
theorem corollaire_p118_two (β : ℤ_[2]) (hβ : IsUnit β) :
    (∃ c d : ℤ_[2], 2 ∣ c ∧ 2 ∣ d - 1 ∧ c ^ 2 + c * d + d ^ 2 = β) ∧
      ∃ c d : ℤ_[2], 2 ∣ c ∧ 2 ∣ d - 1 ∧ -(3 * (c ^ 2 + c * d) + d ^ 2) = β := by
  obtain ⟨m, rfl⟩ := exists_two_adic_unit_eq hβ
  obtain ⟨z, hz⟩ := exists_mul_two_mul_add_one m
  have h3 : IsUnit (3 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    exact norm_eq_one_of_toZMod_ne_zero (by rw [map_ofNat]; decide)
  obtain ⟨t, ht⟩ := h3.exists_right_inv
  obtain ⟨w, hw⟩ := exists_mul_two_mul_add_one (-(t * (m + 1)))
  refine ⟨⟨2 * z, 1, dvd_mul_right _ _, by simp, by linear_combination 2 * hz⟩,
    2 * w, 1, dvd_mul_right _ _, by simp, ?_⟩
  linear_combination -6 * hw + 2 * (m + 1) * ht

/-- The Corollaire of page 118 for `ℓ = 3`: a unit `β` of `ℤ₃` is of the form `c² + cd + d²` iff
`β ≡ 1`, and of the form `−(3(c² + cd) + d²)` iff `β ≡ −1`, modulo 3; the two cases exclude each
other. -/
@[montpellier "140-3, 118"]
theorem corollaire_p118_three (β : ℤ_[3]) (hβ : IsUnit β) :
    ((∃ c d : ℤ_[3], c ^ 2 + c * d + d ^ 2 = β) ↔ 3 ∣ β - 1) ∧
      ((∃ c d : ℤ_[3], -(3 * (c ^ 2 + c * d) + d ^ 2) = β) ↔ 3 ∣ β + 1) ∧
        ¬ (3 ∣ β - 1 ∧ 3 ∣ β + 1) := by
  have h3 : ∀ x : ℤ_[3], 3 ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by
    rw [toZMod_eq_zero_iff, PadicInt.norm_lt_one_iff_dvd]
    norm_cast
  have h0 : ∀ {x : ℤ_[3]}, IsUnit x → PadicInt.toZMod x ≠ 0 := fun hx h => by
    rw [toZMod_eq_zero_iff, ← PadicInt.isUnit_iff.1 hx] at h
    exact lt_irrefl _ h
  have hsq : ∀ x : ℤ_[3], PadicInt.toZMod x = 1 → ∃ d, d ^ 2 = x := fun x hx => by
    let F : ℤ_[3][X] := X ^ 2 - C x
    have hF : ∀ z : ℤ_[3], F.aeval z = z ^ 2 - x := fun z => by simp [F]
    have hF' : ∀ z : ℤ_[3], F.derivative.aeval z = 2 * z := fun z => by
      simp [F, one_add_one_eq_two]
    have hnorm : ‖F.aeval (1 : ℤ_[3])‖ < ‖F.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
      rw [hF', norm_eq_one_of_toZMod_ne_zero (x := 2 * 1)
        (by rw [mul_one, map_ofNat]; decide), one_pow, hF, ← toZMod_eq_zero_iff]
      simp [hx]
    obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
    exact ⟨z, by rw [hF] at hz; linear_combination hz⟩
  have key : ∀ b c d : ZMod 3, b ≠ 0 → c ^ 2 + c * d + d ^ 2 = b → b = 1 := by decide
  have key' : ∀ b d : ZMod 3, b ≠ 0 → -(d ^ 2) = b → b + 1 = 0 := by decide
  have t3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := (map_ofNat _ 3).trans rfl
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩, fun h => ?_⟩
  · rintro ⟨c, d, h⟩
    rw [h3, map_sub, map_one, sub_eq_zero]
    exact key _ (PadicInt.toZMod c) (PadicInt.toZMod d) (h0 hβ)
      (by rw [← h]; simp only [map_add, map_mul, map_pow])
  · rw [h3, map_sub, map_one, sub_eq_zero] at h
    obtain ⟨d, hd⟩ := hsq β h
    exact ⟨0, d, by linear_combination hd⟩
  · rintro ⟨c, d, h⟩
    rw [h3, map_add, map_one]
    refine key' _ (PadicInt.toZMod d) (h0 hβ) ?_
    rw [← h, map_neg, map_add, map_mul, t3, map_pow]
    ring
  · rw [h3, map_add, map_one] at h
    obtain ⟨d, hd⟩ := hsq (-β) (by rw [map_neg]; linear_combination -h)
    exact ⟨0, d, by linear_combination -hd⟩
  · rw [h3, h3, map_sub, map_add, map_one] at h
    exact absurd (sub_eq_zero.1 h.1 ▸ h.2) (by decide)

end Grothendieck.Folder140_3
