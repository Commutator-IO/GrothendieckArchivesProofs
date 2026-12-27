/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-4, pages 56 and 57: the functions `ν₂`, `ν₃`, `ν₀`, `ν'`, `ν''` on `𝕆₁₂^*`

The Proposition of pages 56 and 57 writes a section `μ` of the group scheme `𝕆₁₂^*` as
`(−5)^ν₂ · 5^ν₃ + 12ν₀`, with `ν₂`, `ν₃` in `{0, 1}` determined by the classes of `μ` modulo 4 and
modulo 6, (88) and (89). It then introduces `ν'` and `ν''`, (90), with `μ = ε₂ + 4ν' = ε₃ + 6ν''`,
(91), where `ε_p = (−1)^ν_p`.

The scheme `𝕆₁₂^*` is not formalised. The formulas are proved in a commutative ring, and the
existence and uniqueness of `(ν₂, ν₃, ν₀)` for the integers prime to 12.

## The coefficient of `ν₂ν₃` in (90)

With (89) as the page states it, `μ = 1 + 4ν₃ − 6ν₂ + 12(ν₀ − 2ν₂ν₃)`, the relations (91) hold for
`ν' = ν₃ − ν₂ − 6ν₂ν₃ + 3ν₀` and `ν'' = ν₃ − ν₂ − 4ν₂ν₃ + 2ν₀` (`eq_91`); these are the definitions
used here. The facsimile has `−3ν₂ν₃` and `−2ν₂ν₃` in (90), as in (86) and (87) of page 56. With
these coefficients the two right-hand sides of (91) are still equal, but to `μ + 12ν₂ν₃`
(`eq_91_page`): they agree with (89) unless `ν₂ = ν₃ = 1`. A change of `ν₀` into `ν₀ + ν₂ν₃` passes
from one form to the other.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_4MuTwelve

section Ring

variable {R : Type*} [CommRing R]

/-- `μ = (−5)^ν₂ · 5^ν₃ + 12ν₀`, (89). -/
@[montpellier "140-4, 56"]
def mu (n₂ n₃ : ℕ) (n₀ : R) : R := (-5) ^ n₂ * 5 ^ n₃ + 12 * n₀

/-- `ν' = ν₃ − ν₂ − 6ν₂ν₃ + 3ν₀`; see the header for the coefficient 6. -/
def nu' (n₂ n₃ : ℕ) (n₀ : R) : R := n₃ - n₂ - 6 * (n₂ * n₃) + 3 * n₀

/-- `ν'' = ν₃ − ν₂ − 4ν₂ν₃ + 2ν₀`; see the header for the coefficient 4. -/
def nu'' (n₂ n₃ : ℕ) (n₀ : R) : R := n₃ - n₂ - 4 * (n₂ * n₃) + 2 * n₀

/-- `ν = −ν₂ + 2ν'`, (91). -/
@[montpellier "140-4, 57"]
def nu (n₂ n₃ : ℕ) (n₀ : R) : R := -n₂ + 2 * nu' n₂ n₃ n₀

/-- (89): `μ = (1 + 4ν₃)(1 − 6ν₂) + 12ν₀ = 1 + 4ν₃ − 6ν₂ + 12(ν₀ − 2ν₂ν₃)`, for `ν₂`, `ν₃` in
`{0, 1}`. -/
@[montpellier "140-4, 56"]
theorem eq_89 {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : R) :
    mu n₂ n₃ n₀ = (1 + 4 * n₃) * (1 - 6 * n₂) + 12 * n₀ ∧
      mu n₂ n₃ n₀ = 1 + 4 * n₃ - 6 * n₂ + 12 * (n₀ - 2 * (n₂ * n₃)) := by
  rw [mu]
  interval_cases n₂ <;> interval_cases n₃ <;> constructor <;> push_cast <;> ring

/-- The margin of page 57: `ε_p − 1 = −2ν_p`, where `ε_p = (−1)^ν_p`. -/
@[montpellier "140-4, 57"]
theorem eps_sub_one {n : ℕ} (h : n < 2) : (-1 : R) ^ n - 1 = -2 * n := by
  interval_cases n <;> push_cast <;> ring

/-- (91): `μ = 1 − 2ν₂ + 4ν' = 1 − 2ν₃ + 6ν''` and `−ν₂ + 2ν' = −ν₃ + 3ν''`, that is
`2ν' − ν₂ + ν₃ = 3ν''`. For the coefficients of `ν'` and `ν''` see the header. -/
@[montpellier "140-4, 57"]
theorem eq_91 {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : R) :
    (mu n₂ n₃ n₀ = 1 - 2 * n₂ + 4 * nu' n₂ n₃ n₀ ∧
      mu n₂ n₃ n₀ = (-1) ^ n₂ + 4 * nu' n₂ n₃ n₀) ∧
    (mu n₂ n₃ n₀ = 1 - 2 * n₃ + 6 * nu'' n₂ n₃ n₀ ∧
      mu n₂ n₃ n₀ = (-1) ^ n₃ + 6 * nu'' n₂ n₃ n₀) ∧
    nu n₂ n₃ n₀ = -n₃ + 3 * nu'' n₂ n₃ n₀ ∧
      2 * nu' n₂ n₃ n₀ - n₂ + n₃ = 3 * nu'' n₂ n₃ n₀ := by
  have e₂ := eps_sub_one (R := R) h₂
  have e₃ := eps_sub_one (R := R) h₃
  have h := (eq_89 h₂ h₃ n₀).2
  rw [nu, h, nu', nu'']
  refine ⟨⟨by ring, by linear_combination -e₂⟩, ⟨by ring, by linear_combination -e₃⟩,
    by ring, by ring⟩

/-- Ours: with the coefficients `−3ν₂ν₃` and `−2ν₂ν₃` that the facsimile has in (90), the two
expressions of (91) are equal to `μ + 12ν₂ν₃`. -/
theorem eq_91_page {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : R) :
    1 - 2 * n₂ + 4 * (n₃ - n₂ - 3 * (n₂ * n₃) + 3 * n₀) = mu n₂ n₃ n₀ + 12 * (n₂ * n₃) ∧
      1 - 2 * n₃ + 6 * (n₃ - n₂ - 2 * (n₂ * n₃) + 2 * n₀) = mu n₂ n₃ n₀ + 12 * (n₂ * n₃) := by
  rw [(eq_89 h₂ h₃ n₀).2]
  constructor <;> ring

/-- Ours: `ν` is half of `μ − 1`. -/
theorem mu_eq_one_add {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : R) :
    mu n₂ n₃ n₀ = 1 + 2 * nu n₂ n₃ n₀ := by
  rw [(eq_89 h₂ h₃ n₀).2, nu, nu']
  ring

end Ring

/-- (88), over `ℤ`: `(−1)^ν₂` and `(−1)^ν₃` are the classes of `μ` modulo 4 and modulo 6. -/
@[montpellier "140-4, 56"]
theorem eq_88 {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : ℤ) :
    ((mu n₂ n₃ n₀ : ℤ) : ZMod 4) = (-1) ^ n₂ ∧ ((mu n₂ n₃ n₀ : ℤ) : ZMod 6) = (-1) ^ n₃ := by
  obtain ⟨⟨-, h⟩, ⟨-, h'⟩, -⟩ := eq_91 h₂ h₃ n₀
  constructor
  · rw [h]
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
  · rw [h']
    push_cast
    rw [show (6 : ZMod 6) = 0 from rfl, zero_mul, add_zero]

/-- The Proposition of page 56 for the integers prime to 12: there is one and only one triple
`(ν₂, ν₃, ν₀)`, with `ν₂`, `ν₃` in `{0, 1}`, such that `μ = (−5)^ν₂ · 5^ν₃ + 12ν₀`. The page states
it for the sections of the scheme `𝕆₁₂^*`. -/
@[montpellier "140-4, 56"]
theorem existsUnique_nu {m : ℤ} (hm : IsCoprime m 12) :
    ∃! n : (Fin 2 × Fin 2) × ℤ, m = mu n.1.1 n.1.2 n.2 := by
  have h2 : m % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · obtain ⟨a, b, hab⟩ := hm
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
      rw [hk] at hab
      lia
    · exact h
  have h3 : m % 3 ≠ 0 := by
    intro h
    obtain ⟨a, b, hab⟩ := hm
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    rw [hk] at hab
    have : 3 * (a * k + 4 * b) = 1 := by linear_combination hab
    lia
  have key (c : Fin 2 × Fin 2) (n : ℤ) : (m = mu c.1 c.2 n) ↔
      m = (-5) ^ (c.1 : ℕ) * 5 ^ (c.2 : ℕ) + 12 * n := Iff.rfl
  have : m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 7 ∨ m % 12 = 11 := by lia
  have fin (P : Fin 2 × Fin 2 → Prop) (a : P (0, 0)) (b : P (0, 1)) (c : P (1, 0))
      (d : P (1, 1)) : ∀ x, P x := by
    rintro ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> assumption
  rcases this with h | h | h | h
  · refine ⟨((0, 0), m / 12), (key _ _).2 (by norm_num; lia), ?_⟩
    rintro ⟨c, n⟩
    revert c
    refine fin _ ?_ ?_ ?_ ?_ <;> intro hc <;> replace hc := (key _ _).1 hc <;>
      norm_num at hc ⊢ <;> lia
  · refine ⟨((0, 1), (m - 5) / 12), (key _ _).2 (by norm_num; lia), ?_⟩
    rintro ⟨c, n⟩
    revert c
    refine fin _ ?_ ?_ ?_ ?_ <;> intro hc <;> replace hc := (key _ _).1 hc <;>
      norm_num at hc ⊢ <;> lia
  · refine ⟨((1, 0), (m + 5) / 12), (key _ _).2 (by norm_num; lia), ?_⟩
    rintro ⟨c, n⟩
    revert c
    refine fin _ ?_ ?_ ?_ ?_ <;> intro hc <;> replace hc := (key _ _).1 hc <;>
      norm_num at hc ⊢ <;> lia
  · refine ⟨((1, 1), (m + 25) / 12), (key _ _).2 (by norm_num; lia), ?_⟩
    rintro ⟨c, n⟩
    revert c
    refine fin _ ?_ ?_ ?_ ?_ <;> intro hc <;> replace hc := (key _ _).1 hc <;>
      norm_num at hc ⊢ <;> lia

/-- (92), over `ℤ`: `μ = 1` if and only if `ν₂ = ν₃ = ν₀ = 0`. -/
@[montpellier "140-4, 57"]
theorem mu_eq_one_iff {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) (n₀ : ℤ) :
    mu n₂ n₃ n₀ = 1 ↔ n₂ = 0 ∧ n₃ = 0 ∧ n₀ = 0 := by
  rw [mu]
  interval_cases n₂ <;> interval_cases n₃ <;> norm_num <;> lia

/-- (93), over `ℤ`: if `μ = 1`, then `ν = ν' = ν'' = 0`. -/
@[montpellier "140-4, 57"]
theorem nu_eq_zero {n₂ n₃ : ℕ} (h₂ : n₂ < 2) (h₃ : n₃ < 2) {n₀ : ℤ} (h : mu n₂ n₃ n₀ = 1) :
    nu n₂ n₃ n₀ = 0 ∧ nu' n₂ n₃ n₀ = 0 ∧ nu'' n₂ n₃ n₀ = 0 := by
  obtain ⟨rfl, rfl, rfl⟩ := (mu_eq_one_iff h₂ h₃ n₀).1 h
  simp [nu, nu', nu'']

end Grothendieck.Folder140_4MuTwelve
