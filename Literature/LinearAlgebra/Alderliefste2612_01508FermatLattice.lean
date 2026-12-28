/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Alderliefste, hexagon:2612.01508: three lines at the second Fermat stage form a basis

*Three strict translations form an integral basis at Grothendieck's second Fermat stage*,
Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01508, version 1
(https://hexagonmath.org/2612.01508v1). It bears on § 49 and § 51 of *La Longue Marche à travers la
théorie de Galois*.

Only the lattice computation behind Theorem 1.3 is formalised. Over a commutative ring `R` without
additive torsion (the paper: `ℤ̂`), a class of `L = R⁶/R(1, …, 1)` is given by a vector of `R⁶`,
with the coordinates in the order `0, 1, -1, i, -i, ∞`. `W` is the kernel of the map `J : L → R²`,
and the permutations `r` and `s` of the six points act on `L`.

## Main results

* `mem_W_iff`: a vector is in `W` if and only if the sums of its coordinates over the three pairs
  `{0, ∞}`, `{1, -1}`, `{i, -i}` are equal.
* `existsUnique_combination`: every vector of `W` is, modulo the constants, a combination of
  `v = (2, 2, 0, 1, 1, 0)`, `e₁ - e₋₁` and `e₀ + eᵢ + e₁`, with unique coefficients: the three
  vectors form a basis of `W`.
* `fixed_s_iff`, `fixed_r_iff`, `fixed_sr_iff`: in `W`, the classes fixed by `s`, by `r` and by
  `s r` are the multiples of `v`, of `e₀ + eᵢ + e₁` and of `e₁ - e₋₁`.

## What is not checked

* That `W` is the kernel of the second image of the signed automorphisms over the first, that its
  three lines are the kernels of the three strict images, and that they are realised by Galois
  elements: Theorems 1.1, 1.2 and the rest of Theorem 1.3.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01508

variable {R : Type*} [CommRing R]

/-- The map `J : L → F^ab = R x ⊕ R y` of the paper, on the representatives. -/
def J (a : Fin 6 → R) : R × R :=
  (2 * (a 1 + a 2 - a 3 - a 4), 2 * (a 0 + a 5 - a 3 - a 4))

/-- The representatives of the classes of `W = ker J`. -/
def W (R : Type*) [CommRing R] : Set (Fin 6 → R) := { a | J a = 0 }

/-- The permutation `r = (0 i 1)(-1 ∞ -i)` of the six points, on the indices. -/
def r : Fin 6 → Fin 6 := ![3, 0, 5, 1, 2, 4]

/-- The inverse of `r`. -/
def rInv : Fin 6 → Fin 6 := ![1, 3, 4, 0, 5, 2]

/-- The permutation `s = (0 1)(-1 ∞)(i -i)` of the six points, on the indices. -/
def s : Fin 6 → Fin 6 := ![1, 0, 5, 4, 3, 2]

lemma r_rInv : ∀ j, r (rInv j) = j ∧ rInv (r j) = j := by decide

lemma s_s : ∀ j, s (s j) = j := by decide

/-- The generator of the line of the involution `s`. -/
def v : Fin 6 → R := ![2, 2, 0, 1, 1, 0]

/-- The generator `e₁ - e₋₁` of the line of the cusp. -/
def c : Fin 6 → R := ![0, 1, -1, 0, 0, 0]

/-- The generator `e₀ + eᵢ + e₁` of the line of `r`. -/
def d : Fin 6 → R := ![1, 1, 0, 1, 0, 0]

/-- The six coordinates of a combination of the three vectors and of a constant. -/
lemma combination_iff (a : Fin 6 → R) (x y z t : R) :
    (∀ j, a j = x * v j + y * c j + z * d j + t) ↔
      a 0 = 2 * x + z + t ∧ a 1 = 2 * x + y + z + t ∧ a 2 = -y + t ∧ a 3 = x + z + t ∧
        a 4 = x + t ∧ a 5 = t := by
  have h : ∀ j, x * v j + y * c j + z * d j + t =
      (![2 * x + z + t, 2 * x + y + z + t, -y + t, x + z + t, x + t, t] : Fin 6 → R) j := by
    intro j
    fin_cases j <;> simp [v, c, d]
    all_goals ring
  simp only [h]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ j
    fin_cases j
    exacts [h0, h1, h2, h3, h4, h5]

section TorsionFree

variable [IsAddTorsionFree R]

lemma eq_zero_of_mul {n : ℕ} (hn : n ≠ 0) {x : R} (h : (n : R) * x = 0) : x = 0 := by
  rw [← nsmul_eq_mul] at h
  exact (nsmul_eq_zero_iff_right hn).1 h

lemma mem_W_iff (a : Fin 6 → R) :
    a ∈ W R ↔ a 1 + a 2 = a 3 + a 4 ∧ a 0 + a 5 = a 3 + a 4 := by
  simp only [W, J, Set.mem_ofPred_eq, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := eq_zero_of_mul two_ne_zero (x := a 1 + a 2 - a 3 - a 4) (by exact_mod_cast h1)
    have h4 := eq_zero_of_mul two_ne_zero (x := a 0 + a 5 - a 3 - a 4) (by exact_mod_cast h2)
    exact ⟨by linear_combination h3, by linear_combination h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1, by linear_combination 2 * h2⟩

/-- The three vectors are in `W`. -/
lemma v_mem : (v : Fin 6 → R) ∈ W R ∧ (c : Fin 6 → R) ∈ W R ∧ (d : Fin 6 → R) ∈ W R := by
  simp only [mem_W_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [v, c, d]
  all_goals norm_num

/-- **The three lines form a basis of `W`.** Every element of `W` is, modulo the constants, a
combination of `v`, `e₁ - e₋₁` and `e₀ + eᵢ + e₁`, with unique coefficients in `R`. -/
theorem existsUnique_combination {a : Fin 6 → R} (ha : a ∈ W R) :
    ∃! p : R × R × R, ∃ t : R, ∀ j, a j = p.1 * v j + p.2.1 * c j + p.2.2 * d j + t := by
  obtain ⟨h1, h2⟩ := (mem_W_iff a).1 ha
  refine ⟨(a 4 - a 5, a 5 - a 2, a 3 - a 4), ⟨a 5, (combination_iff _ _ _ _ _).2
    ⟨?_, ?_, ?_, ?_, ?_, rfl⟩⟩, ?_⟩
  · linear_combination h2
  · linear_combination h1
  · ring
  · ring
  · ring
  · rintro ⟨x, y, z⟩ ⟨t, h⟩
    obtain ⟨-, -, k2, k3, k4, k5⟩ := (combination_iff a x y z t).1 h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination k5 - k4
    · linear_combination k2 - k5
    · linear_combination k4 - k3

/-- **The line of the involution.** A class of `W` is fixed by `s` if and only if it is a multiple
of `v`. The condition is written on a representative, modulo the constants. -/
theorem fixed_s_iff {a : Fin 6 → R} (ha : a ∈ W R) :
    (∃ k, ∀ j, a (s j) = a j + k) ↔ ∃ x t, ∀ j, a j = x * v j + t := by
  obtain ⟨h1, h2⟩ := (mem_W_iff a).1 ha
  constructor
  · rintro ⟨k, h⟩
    have e0 : a 1 = a 0 + k := h 0
    have e1 : a 0 = a 1 + k := h 1
    have e2 : a 5 = a 2 + k := h 2
    have e3 : a 4 = a 3 + k := h 3
    have hk := eq_zero_of_mul two_ne_zero (x := k) (by push_cast; linear_combination -e0 - e1)
    subst hk
    refine ⟨a 4 - a 5, a 5, fun j => ?_⟩
    have := (combination_iff a (a 4 - a 5) 0 0 (a 5)).2
      ⟨by linear_combination h2 - e3, by linear_combination h2 - e3 + e0,
        by linear_combination -e2, by linear_combination -e3, by ring, by ring⟩ j
    rw [this]
    ring
  · rintro ⟨x, t, h⟩
    refine ⟨0, fun j => ?_⟩
    rw [h, h, add_zero]
    fin_cases j <;> simp [v, s]

/-- **The line of the element of order three.** A class of `W` is fixed by `r` if and only if it is
a multiple of `e₀ + eᵢ + e₁`. -/
theorem fixed_r_iff {a : Fin 6 → R} :
    (∃ k, ∀ j, a (rInv j) = a j + k) ↔ ∃ x t, ∀ j, a j = x * d j + t := by
  constructor
  · rintro ⟨k, h⟩
    have e0 : a 1 = a 0 + k := h 0
    have e1 : a 3 = a 1 + k := h 1
    have e2 : a 4 = a 2 + k := h 2
    have e3 : a 0 = a 3 + k := h 3
    have e4 : a 5 = a 4 + k := h 4
    have hk := eq_zero_of_mul three_ne_zero (x := k)
      (by push_cast; linear_combination -e0 - e1 - e3)
    subst hk
    refine ⟨a 3 - a 4, a 5, fun j => ?_⟩
    have := (combination_iff a 0 0 (a 3 - a 4) (a 5)).2
      ⟨by linear_combination e3 - e4, by linear_combination e0 + e3 - e4,
        by linear_combination -e2 - e4, by linear_combination -e4,
        by linear_combination -e4, by ring⟩ j
    rw [this]
    ring
  · rintro ⟨x, t, h⟩
    refine ⟨0, fun j => ?_⟩
    rw [h, h, add_zero]
    fin_cases j <;> simp [d, rInv]

/-- **The line of the cusp.** A class of `W` is fixed by `s r` if and only if it is a multiple of
`e₁ - e₋₁`. -/
theorem fixed_sr_iff {a : Fin 6 → R} (ha : a ∈ W R) :
    (∃ k, ∀ j, a (rInv (s j)) = a j + k) ↔ ∃ x t, ∀ j, a j = x * c j + t := by
  obtain ⟨h1, h2⟩ := (mem_W_iff a).1 ha
  constructor
  · rintro ⟨k, h⟩
    have e0 : a 3 = a 0 + k := h 0
    have e1 : a 1 = a 1 + k := h 1
    have e3 : a 5 = a 3 + k := h 3
    have e4 : a 0 = a 4 + k := h 4
    obtain rfl : k = 0 := by linear_combination -e1
    refine ⟨a 5 - a 2, a 5, fun j => ?_⟩
    have := (combination_iff a 0 (a 5 - a 2) 0 (a 5)).2
      ⟨by linear_combination -e3 - e0, by linear_combination h1 - 2 * e3 - e4 - e0,
        by ring, by linear_combination -e3, by linear_combination -e3 - e0 - e4, by ring⟩ j
    rw [this]
    ring
  · rintro ⟨x, t, h⟩
    refine ⟨0, fun j => ?_⟩
    rw [h, h, add_zero]
    fin_cases j <;> simp [c, rInv, s]

end TorsionFree

end Literature.Alderliefste2612_01508
