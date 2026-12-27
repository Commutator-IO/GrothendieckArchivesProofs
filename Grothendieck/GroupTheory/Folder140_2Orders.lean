/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-2, pages 214 and 542: two elementary statements of *La Longue Marche*

* **Page 214**, « Théorème bien connu », condition a): for `(g, ν) ∈ ℕ × ℕ`, `2g + ν ≥ 3` iff
  `(g, ν)` is none of the four exceptional cases `(1, 0)`, `(0, 0)`, `(0, 1)`, `(0, 2)`
  (`two_g_add_nu_iff`). The equivalence with the non-commutativity of `π₁(U_{g,ν})` is, on the
  presentation of this group, in `Folder140_2Surface`; the conditions on the automorphism groups
  `A_{g,ν}` are not formalised.
* **Page 542**, Proposition: the two critical orbits of `Γ_n` on `M_{1,1}[n]` (`n ≠ 1, 2`) have
  stabilisers `ℤ/4` and `ℤ/6`, and in `Γ′_n = Γ_n/{±1}` (16) `ℤ/2` and `ℤ/3`. Their generators
  are the images of `S = (0 −1; 1 0)` and `ST = (0 −1; 1 1)`; here: in `SL(2, ℤ/n)`, `n ≥ 3`,
  `S` has order 4 and `ST` order 6 (`orderOf_S`, `orderOf_ST`), and their images in
  `SL(2, ℤ/n)/{±1}` have orders 2 and 3 (`orderOf_mk_S`, `orderOf_mk_ST`). The action on
  `M_{1,1}[n]` and the identification of the stabilisers are not formalised.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, `140-2_scan215`, `140-2_scan543`, AI-produced, checked by no person) and read on
the Montpellier facsimile; page numbers are ours (the archivists').

## References

* A. Grothendieck, cote 140-2, p. 214 (Théorème bien connu) and p. 542 (Proposition, (16));
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2

open Matrix

/-- Page 214, condition a) of the « Théorème bien connu ». -/
@[montpellier "140-2, 214"]
theorem two_g_add_nu_iff (g ν : ℕ) :
    3 ≤ 2 * g + ν ↔ (g, ν) ≠ (1, 0) ∧ (g, ν) ≠ (0, 0) ∧ (g, ν) ≠ (0, 1) ∧ (g, ν) ≠ (0, 2) := by
  simp only [ne_eq, Prod.mk.injEq, not_and]
  omega

variable (n : ℕ)

/-- `S = (0 −1; 1 0)` in `SL(2, ℤ/n)`. -/
def matS : SpecialLinearGroup (Fin 2) (ZMod n) := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- `ST = (0 −1; 1 1)` in `SL(2, ℤ/n)`. -/
def matST : SpecialLinearGroup (Fin 2) (ZMod n) := ⟨!![0, -1; 1, 1], by simp [det_fin_two]⟩

/-- `−1` in `SL(2, ℤ/n)`. -/
def negOne : SpecialLinearGroup (Fin 2) (ZMod n) := ⟨-1, by simp [det_fin_two]⟩

lemma coe_negOne : (negOne n : Matrix (Fin 2) (Fin 2) (ZMod n)) = -1 := rfl

lemma negOne_mul_self : negOne n * negOne n = 1 :=
  Subtype.ext (by simp [coe_negOne])

lemma entry01 (g : SpecialLinearGroup (Fin 2) (ZMod n))
    (h : (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1 ≠ 0) : g ≠ 1 := by
  rintro rfl
  simp at h

variable [Fact (2 < n)]

instance : Fact (1 < n) := ⟨by have := Fact.out (p := 2 < n); omega⟩

instance : NeZero n := ⟨by have := Fact.out (p := 2 < n); omega⟩

lemma neg_one_ne_one : (-1 : ZMod n) ≠ 1 := ZMod.neg_one_ne_one

lemma neg_one_ne_zero : (-1 : ZMod n) ≠ 0 := neg_ne_zero.2 one_ne_zero

omit [Fact (2 < n)] in
lemma negOne_sq : negOne n ^ 2 = 1 := by
  rw [sq, negOne_mul_self]

lemma negOne_ne_one : negOne n ≠ 1 := by
  intro h
  have := congrArg (fun g : SpecialLinearGroup (Fin 2) (ZMod n) =>
    (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0) h
  exact neg_one_ne_one n (by simpa [coe_negOne] using this)

/-- The central subgroup `{±1}`. -/
def pmOne : Subgroup (SpecialLinearGroup (Fin 2) (ZMod n)) where
  carrier := {g | g = 1 ∨ g = negOne n}
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [negOne_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right (negOne_mul_self n))

omit [Fact (2 < n)] in
lemma mem_pmOne {g : SpecialLinearGroup (Fin 2) (ZMod n)} :
    g ∈ pmOne n ↔ g = 1 ∨ g = negOne n := Iff.rfl

instance : (pmOne n).Normal := by
  refine ⟨fun g hg h => ?_⟩
  rcases hg with rfl | rfl
  · simp
  · right
    have hc : h * negOne n = negOne n * h := Subtype.ext (by simp [coe_negOne])
    rw [hc, mul_inv_cancel_right]

omit [Fact (2 < n)] in
lemma coe_matS_sq : ((matS n ^ 2 : SpecialLinearGroup (Fin 2) (ZMod n)) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) = -1 := by
  simp only [Matrix.SpecialLinearGroup.coe_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matS, sq, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fact (2 < n)] in
lemma matS_sq : matS n ^ 2 = negOne n := Subtype.ext (coe_matS_sq n)

omit [Fact (2 < n)] in
lemma coe_matST_sq : ((matST n ^ 2 : SpecialLinearGroup (Fin 2) (ZMod n)) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) = !![-1, -1; 1, 0] := by
  simp only [Matrix.SpecialLinearGroup.coe_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matST, sq, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fact (2 < n)] in
lemma matST_cube : matST n ^ 3 = negOne n := by
  apply Subtype.ext
  rw [pow_succ]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [coe_matST_sq, coe_negOne]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matST, Matrix.mul_apply, Fin.sum_univ_two]

/-- Page 542: `S` has order 4 in `SL(2, ℤ/n)`, `n ≥ 3`. -/
@[montpellier "140-2, 542"]
theorem orderOf_S : orderOf (matS n) = 4 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := matS n)
    (by rw [pow_one, matS_sq]; exact negOne_ne_one n)
    (by rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, matS_sq, negOne_sq])
  simpa using h

/-- Page 542: `ST` has order 6 in `SL(2, ℤ/n)`, `n ≥ 3`. -/
@[montpellier "140-2, 542"]
theorem orderOf_ST : orderOf (matST n) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by rw [show 6 = 3 * 2 by rfl, pow_mul, matST_cube, negOne_sq], fun m hm hm0 => ?_⟩
  interval_cases m
  · rw [pow_one]
    exact entry01 n _ (by simp [matST])
  · apply entry01
    rw [coe_matST_sq]
    simp
  · rw [matST_cube]
    exact negOne_ne_one n
  · apply entry01
    rw [show 4 = 3 + 1 by rfl, pow_succ, matST_cube]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    simp [coe_negOne, matST]
  · apply entry01
    rw [show 5 = 3 + 2 by rfl, pow_add, matST_cube]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [coe_negOne, coe_matST_sq]
    simp

/-- Page 542: the image of `S` in `SL(2, ℤ/n)/{±1}` has order 2. -/
@[montpellier "140-2, 542"]
theorem orderOf_mk_S : orderOf (QuotientGroup.mk (s := pmOne n) (matS n)) = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, matS_sq, mem_pmOne]
    exact Or.inr rfl
  · rw [Ne, QuotientGroup.eq_one_iff, mem_pmOne, not_or]
    refine ⟨entry01 n _ (by simp [matS]), fun h => ?_⟩
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) (ZMod n) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1) h
    simp [matS, coe_negOne] at this

/-- Page 542: the image of `ST` in `SL(2, ℤ/n)/{±1}` has order 3. -/
@[montpellier "140-2, 542"]
theorem orderOf_mk_ST : orderOf (QuotientGroup.mk (s := pmOne n) (matST n)) = 3 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, matST_cube, mem_pmOne]
    exact Or.inr rfl
  · rw [Ne, QuotientGroup.eq_one_iff, mem_pmOne, not_or]
    refine ⟨entry01 n _ (by simp [matST]), fun h => ?_⟩
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) (ZMod n) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1) h
    simp [matST, coe_negOne] at this

end Grothendieck.Folder140_2
