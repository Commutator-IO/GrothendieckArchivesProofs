/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Triangular reduction over a valuation ring

Let `R` be a valuation ring with fraction field `K`. Every square matrix over `K` becomes upper
triangular after a multiplication on the left by an invertible matrix over `R`. For the invertible
matrices this is the decomposition `GL_m(K) = GL_m(R) B(K)`, where `B` is the group of the upper
triangular matrices.
-/

@[expose] public section

open Matrix

namespace Buffalo.FlagVariety

variable {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {m : ℕ}

/-- Among finitely many elements of `K`, one divides the others over `R`. -/
theorem exists_pivot (s : Finset (Fin m)) (hs : s.Nonempty) (a : Fin m → K) :
    ∃ p ∈ s, ∀ i ∈ s, ∃ c : R, a i = algebraMap R K c * a p := by
  obtain ⟨p, hp, h⟩ := s.exists_max_image (fun i ↦ ValuationRing.valuation R K (a i)) hs
  refine ⟨p, hp, fun i hi ↦ ?_⟩
  obtain ⟨c, hc⟩ := h i hi
  exact ⟨c, by rw [← Algebra.smul_def]; exact hc.symm⟩

/-- One step of the reduction: the entries under the diagonal are cleared in one more column. -/
theorem exists_clear_column (A : Matrix (Fin m) (Fin m) K) (j : Fin m)
    (hA : ∀ i l, l < j → l < i → A i l = 0) :
    ∃ u : GL (Fin m) R, ∀ i l, l ≤ j → l < i →
      ((u : Matrix (Fin m) (Fin m) R).map (algebraMap R K) * A) i l = 0 := by
  obtain ⟨p, hp, hc⟩ := exists_pivot (R := R) (Finset.Ici j) ⟨j, Finset.mem_Ici.2 le_rfl⟩
    fun i ↦ A i j
  rw [Finset.mem_Ici] at hp
  let σ : Equiv.Perm (Fin m) := Equiv.swap p j
  have hσ : ∀ i, j ≤ i → j ≤ σ i := fun i hi ↦ by
    change j ≤ Equiv.swap p j i
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [le_rfl, hp, hi]
  have hσ' : ∀ i, i < j → σ i = i := fun i hi ↦
    Equiv.swap_apply_of_ne_of_ne (hi.trans_le hp).ne hi.ne
  have hσj : σ j = p := Equiv.swap_apply_right p j
  have hc' : ∀ i, ∃ c : R, (i ≤ j → c = 0) ∧ (j < i → A (σ i) j = algebraMap R K c * A p j) := by
    intro i
    by_cases hi : j < i
    · obtain ⟨c, h⟩ := hc (σ i) (Finset.mem_Ici.2 (hσ i hi.le))
      exact ⟨c, fun h' ↦ absurd hi h'.not_gt, fun _ ↦ h⟩
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd h hi⟩
  choose c hc₀ hc₁ using hc'
  let N : Matrix (Fin m) (Fin m) R := vecMulVec c (Pi.single j 1)
  have hN : N * N = 0 := by
    rw [vecMulVec_mul_vecMulVec, single_dotProduct, hc₀ j le_rfl]
    simp
  let L : GL (Fin m) R := ⟨1 - N, 1 + N, by
    rw [sub_mul, mul_add, mul_add, hN]; simp, by rw [add_mul, mul_sub, mul_sub, hN]; simp⟩
  let P : GL (Fin m) R := GeneralLinearGroup.mk'' (σ.permMatrix R) (by
    rw [det_permutation]
    exact (Int.isUnit_iff.2 (Int.units_eq_one_or σ.sign |>.imp (by simp_all) (by simp_all))).map
      (Int.castRingHom R))
  refine ⟨L * P, fun i l hl hli ↦ ?_⟩
  have hB : ((P : Matrix (Fin m) (Fin m) R).map (algebraMap R K) * A) = A.submatrix σ id := by
    have : (P : Matrix (Fin m) (Fin m) R).map (algebraMap R K) = σ.permMatrix K := by
      change (σ.toPEquiv.toMatrix).map _ = _
      rw [PEquiv.map_toMatrix]
    rw [this, PEquiv.toMatrix_toPEquiv_mul]
  have hL : (L : Matrix (Fin m) (Fin m) R).map (algebraMap R K) =
      1 - vecMulVec (fun i ↦ algebraMap R K (c i)) (Pi.single j 1) := by
    ext a b
    change algebraMap R K ((1 : Matrix (Fin m) (Fin m) R) a b - c a * (Pi.single j 1 : _ → R) b) =
      (1 : Matrix (Fin m) (Fin m) K) a b - algebraMap R K (c a) * (Pi.single j 1 : _ → K) b
    rw [map_sub, map_mul, Matrix.one_apply, Matrix.one_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have e : (((L * P : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).map (algebraMap R K) * A) i l =
      A (σ i) l - algebraMap R K (c i) * A p l := by
    rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, hB, hL, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_apply, vecMulVec_mul, vecMulVec_apply, single_one_vecMul]
    simp [hσj]
  rw [e]
  rcases hl.lt_or_eq with hl | rfl
  · rw [hA p l hl (hl.trans_le hp), mul_zero, sub_zero]
    by_cases hi : i < j
    · rw [hσ' i hi, hA i l hl hli]
    · exact hA _ l hl (hl.trans_le (hσ i (not_lt.1 hi)))
  · rw [hc₁ i hli, sub_self]

/-- Over the fraction field `K` of a valuation ring `R`, a square matrix is transformed into an
upper triangular one by an invertible matrix over `R`. -/
theorem exists_triangular (A : Matrix (Fin m) (Fin m) K) :
    ∃ u : GL (Fin m) R, ∀ i l, l < i →
      ((u : Matrix (Fin m) (Fin m) R).map (algebraMap R K) * A) i l = 0 := by
  have key : ∀ n : ℕ, ∃ u : GL (Fin m) R, ∀ i l : Fin m, l.val < n → l < i →
      ((u : Matrix (Fin m) (Fin m) R).map (algebraMap R K) * A) i l = 0 := by
    intro n
    induction n with
    | zero => exact ⟨1, fun i l h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      by_cases hn : n < m
      · obtain ⟨v, hv⟩ := exists_clear_column (R := R) _ (⟨n, hn⟩ : Fin m)
          fun i l hl hli ↦ hu i l hl hli
        refine ⟨v * u, fun i l hl hli ↦ ?_⟩
        rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
        exact hv i l (Nat.lt_succ_iff.1 hl) hli
      · exact ⟨u, fun i l _ hli ↦ hu i l (l.isLt.trans_le (not_lt.1 hn)) hli⟩
  obtain ⟨u, hu⟩ := key m
  exact ⟨u, fun i l hli ↦ hu i l l.isLt hli⟩

end Buffalo.FlagVariety
