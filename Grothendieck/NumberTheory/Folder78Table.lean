/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 78, page 120: the table of `φ(n)` and of the invariants `α`

Page 120 of folder 78 (transcription `transcripts/78/batch-06.fr.tex`) sorts the regular
`n`-gons by the degree `φ(n)/2` of their invariant `α = ζ + ζ⁻¹` (`ζ` a primitive `n`-th root of
unity): `α` rational for `φ(n) ≤ 2`, quadratic for `φ(n) = 4`, cubic for `φ(n) = 6`. The page
number is that of the archive (our transcription).

## Main results

* `totient_table`: `φ(n)` even for `n ≥ 3`, and the `n` with `φ(n) = 1, 2, 4, 6`; it rests on
  `le_of_totient_le` (`φ(n) ≤ 6 ⇒ n ≤ 26`, by Euler's product formula).
* `totient_primePow`: `φ(p^r) ≥ 6` except for `p^r = 2, 4, 8, 3, 5`.
* `alpha_table`: the values and the equations of `α` in each case, in any field containing a
  primitive `n`-th root of unity.

The remark that the cubics are not solvable by square roots is
`Folder78Reductions.page120_not_constructible`.

## References

* A. Grothendieck, folder 78 (Montpellier), p. 120.
-/

@[expose] public section

namespace Grothendieck.Folder78Table

open Nat

/-! ## Small values of Euler's function -/

theorem mem_of_totient_le {n p : ℕ} (hn : n ≠ 0) (h6 : φ n ≤ 6) (hp : p ∈ n.primeFactors) :
    p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p - 1 ∣ φ n := totient_prime hpp ▸ totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  have hle : p - 1 ≤ 6 := (Nat.le_of_dvd (totient_pos.2 (Nat.pos_of_ne_zero hn)) hd).trans h6
  have h2 := hpp.two_le
  have h7 : p ≤ 7 := by omega
  interval_cases p <;> first | (norm_num at hpp; done) | decide

/-- If `φ(n) ≤ 6` then `n ≤ 26` (all the primes dividing `n` are among `2, 3, 5, 7`, so
`φ(n)/n ≥ 8/35`). -/
theorem le_of_totient_le {n : ℕ} (h6 : φ n ≤ 6) : n ≤ 26 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have hS : n.primeFactors ∈ ({2, 3, 5, 7} : Finset ℕ).powerset :=
    Finset.mem_powerset.2 fun p hp => mem_of_totient_le hn.ne' h6 hp
  have key : ∀ S ∈ ({2, 3, 5, 7} : Finset ℕ).powerset,
      8 * ∏ p ∈ S, p ≤ 35 * ∏ p ∈ S, (p - 1) := by decide
  have h1 := key _ hS
  have h2 := totient_mul_prod_primeFactors n
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have : 8 * n * ∏ p ∈ n.primeFactors, p ≤ 35 * φ n * ∏ p ∈ n.primeFactors, p := by
    calc 8 * n * ∏ p ∈ n.primeFactors, p = n * (8 * ∏ p ∈ n.primeFactors, p) := by ring
      _ ≤ n * (35 * ∏ p ∈ n.primeFactors, (p - 1)) := Nat.mul_le_mul_left _ h1
      _ = 35 * (n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ = 35 * φ n * ∏ p ∈ n.primeFactors, p := by rw [← h2]; ring
  have := Nat.le_of_mul_le_mul_right this hpos
  omega

/-- **Page 120.** `φ(n)` is even for `n ≥ 3`; `φ(n) = 1` only for `n = 1, 2`, `φ(n) = 2` only for
`n = 3, 4, 6`, `φ(n) = 4` only for `n = 5, 8, 10, 12`, `φ(n) = 6` only for `n = 7, 9, 14, 18`. -/
@[montpellier "78, 120"]
theorem totient_table (n : ℕ) :
    (3 ≤ n → Even (φ n)) ∧ (φ n = 1 ↔ n = 1 ∨ n = 2) ∧ (φ n = 2 ↔ n = 3 ∨ n = 4 ∨ n = 6) ∧
      (φ n = 4 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) ∧
      (φ n = 6 ↔ n = 7 ∨ n = 9 ∨ n = 14 ∨ n = 18) := by
  refine ⟨fun h => totient_even (by omega), ?_⟩
  rcases Nat.lt_or_ge 26 n with h | h
  · have : 6 < φ n := Nat.lt_of_not_le fun h' => by have := le_of_totient_le h'; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega
  · interval_cases n <;> decide

/-- **Page 120.** `φ(p^r) ≥ 6` for a prime power `p^r`, `r ≥ 1`, except `p^r = 2, 4, 8, 3, 5`
(`φ = 1, 2, 4, 2, 4`). -/
@[montpellier "78, 120"]
theorem totient_primePow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    φ (p ^ r) < 6 ↔ p ^ r = 2 ∨ p ^ r = 4 ∨ p ^ r = 8 ∨ p ^ r = 3 ∨ p ^ r = 5 := by
  constructor
  · intro h
    have hle := le_of_totient_le h.le
    have h2 := hp.two_le
    have hp26 : p ≤ 26 := (Nat.le_self_pow hr.ne' p).trans hle
    have hr4 : r ≤ 4 := by
      by_contra hc
      have : 2 ^ 5 ≤ p ^ r :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left h2 r)
      omega
    interval_cases p <;> interval_cases r <;>
      first | (norm_num at hp; done) | (norm_num at hle; done) | (revert h; decide)
  · rintro (h | h | h | h | h) <;> rw [h] <;> decide

/-! ## The invariants `α = ζ + ζ⁻¹` -/

section Alpha

variable {K : Type*} [Field K] {ζ : K}

theorem cancel {a b : K} (h : a * b = 0) (ha : a ≠ 0) : b = 0 :=
  (mul_eq_zero.1 h).resolve_left ha

theorem pow_sub_one_ne {n l : ℕ} (h : IsPrimitiveRoot ζ n) (h0 : 0 < l) (hl : l < n) :
    ζ ^ l - 1 ≠ 0 :=
  sub_ne_zero.2 (h.pow_ne_one_of_pos_of_lt h0.ne' hl)

/-- `ζ^l + 1 ≠ 0` when `ζ^(2l) ≠ 1`. -/
theorem pow_add_one_ne {n l : ℕ} (h : IsPrimitiveRoot ζ n) (h0 : 0 < l) (hl : 2 * l < n) :
    ζ ^ l + 1 ≠ 0 := fun h1 =>
  h.pow_ne_one_of_pos_of_lt (by omega) hl (by rw [pow_mul']; linear_combination (ζ ^ l - 1) * h1)

/-- **Page 120.** The invariants `α = ζ + ζ⁻¹` of the regular `n`-gons (`ζ` a primitive `n`-th
root of unity) for `φ(n) ≤ 6`: `α = 2, −2, 0, −1, 1` for `n = 1, 2, 4, 3, 6`;
`α² = 2`, `α² = 3`, `α² + α − 1 = 0`, `α² − α − 1 = 0` for `n = 8, 12, 5, 10`;
`α³ − 3α + 1 = 0`, `α³ + α² − 2α − 1 = 0`, `α³ − 3α − 1 = 0`, `α³ − α² − 2α + 1 = 0` for
`n = 9, 7, 18, 14`. -/
@[montpellier "78, 120"]
theorem alpha_table :
    (IsPrimitiveRoot ζ 1 → ζ + ζ⁻¹ = 2) ∧ (IsPrimitiveRoot ζ 2 → ζ + ζ⁻¹ = -2) ∧
    (IsPrimitiveRoot ζ 4 → ζ + ζ⁻¹ = 0) ∧ (IsPrimitiveRoot ζ 3 → ζ + ζ⁻¹ = -1) ∧
    (IsPrimitiveRoot ζ 6 → ζ + ζ⁻¹ = 1) ∧
    (IsPrimitiveRoot ζ 8 → (ζ + ζ⁻¹) ^ 2 - 2 = 0) ∧
    (IsPrimitiveRoot ζ 12 → (ζ + ζ⁻¹) ^ 2 - 3 = 0) ∧
    (IsPrimitiveRoot ζ 5 → (ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1 = 0) ∧
    (IsPrimitiveRoot ζ 10 → (ζ + ζ⁻¹) ^ 2 - (ζ + ζ⁻¹) - 1 = 0) ∧
    (IsPrimitiveRoot ζ 9 → (ζ + ζ⁻¹) ^ 3 - 3 * (ζ + ζ⁻¹) + 1 = 0) ∧
    (IsPrimitiveRoot ζ 7 → (ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1 = 0) ∧
    (IsPrimitiveRoot ζ 18 → (ζ + ζ⁻¹) ^ 3 - 3 * (ζ + ζ⁻¹) - 1 = 0) ∧
    (IsPrimitiveRoot ζ 14 → (ζ + ζ⁻¹) ^ 3 - (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) + 1 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [IsPrimitiveRoot.one_right_iff.1 h]; norm_num
  · rw [h.eq_neg_one_of_two_right]; norm_num
  all_goals
    have hz : ζ ≠ 0 := h.ne_zero (by norm_num)
    have h1 := h.pow_eq_one
  · have hΦ : ζ ^ 2 + 1 = 0 :=
      cancel (a := ζ ^ 2 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 2) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 1) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 2 + ζ + 1 = 0 :=
      cancel (a := ζ ^ 1 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact sub_eq_zero.1 (cancel (a := ζ ^ 1) (b := ζ + ζ⁻¹ - (-1))
      (by field_simp; linear_combination hΦ) (pow_ne_zero _ hz))
  · have hΦ : ζ ^ 2 - ζ + 1 = 0 := cancel (cancel (a := ζ ^ 3 - 1)
      (b := (ζ ^ 1 + 1) * (ζ ^ 2 - ζ + 1)) (by linear_combination h1)
        (pow_sub_one_ne h (l := 3) (by norm_num) (by norm_num)))
      (pow_add_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact sub_eq_zero.1 (cancel (a := ζ ^ 1) (b := ζ + ζ⁻¹ - (1))
      (by field_simp; linear_combination hΦ) (pow_ne_zero _ hz))
  · have hΦ : ζ ^ 4 + 1 = 0 :=
      cancel (a := ζ ^ 4 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 4) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 2) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 4 - ζ ^ 2 + 1 = 0 := cancel (cancel (a := ζ ^ 6 - 1)
      (b := (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1)) (by linear_combination h1)
        (pow_sub_one_ne h (l := 6) (by norm_num) (by norm_num)))
      (pow_add_one_ne h (l := 2) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 2) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 :=
      cancel (a := ζ ^ 1 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 2) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := cancel (cancel (a := ζ ^ 5 - 1)
      (b := (ζ ^ 1 + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1)) (by linear_combination h1)
        (pow_sub_one_ne h (l := 5) (by norm_num) (by norm_num)))
      (pow_add_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 2) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 6 + ζ ^ 3 + 1 = 0 :=
      cancel (a := ζ ^ 3 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 3) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 3) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 :=
      cancel (a := ζ ^ 1 - 1) (by linear_combination h1)
        (pow_sub_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 3) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 6 - ζ ^ 3 + 1 = 0 := cancel (cancel (a := ζ ^ 9 - 1)
      (b := (ζ ^ 3 + 1) * (ζ ^ 6 - ζ ^ 3 + 1)) (by linear_combination h1)
        (pow_sub_one_ne h (l := 9) (by norm_num) (by norm_num)))
      (pow_add_one_ne h (l := 3) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 3) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)
  · have hΦ : ζ ^ 6 - ζ ^ 5 + ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := cancel (cancel (a := ζ ^ 7 - 1)
      (b := (ζ ^ 1 + 1) * (ζ ^ 6 - ζ ^ 5 + ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1))
      (by linear_combination h1)
        (pow_sub_one_ne h (l := 7) (by norm_num) (by norm_num)))
      (pow_add_one_ne h (l := 1) (by norm_num) (by norm_num))
    exact cancel (a := ζ ^ 3) (by field_simp; linear_combination hΦ)
      (pow_ne_zero _ hz)

end Alpha

end Grothendieck.Folder78Table
