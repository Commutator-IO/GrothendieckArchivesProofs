/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.AbelianVarieties
import Grothendieck.Attr

/-!
# Folder 123: the second question of the letter to Kostant holds for `n = 2`

A check of the model of `OpenProblems.KostantOuterInvariantClassTypeA`: in type `A₁` there is a
single class of quadruples, and it is invariant under the outer automorphism. With `T` the
diagonal torus (lines `⟨e₀⟩`, `⟨e₁⟩`), `c = (1, 1)`, `E' = [[0, 1], [1, 0]]` with eigenlines
`⟨(1, 1)⟩`, `⟨(1, −1)⟩`, the outer automorphism sends the lines `⟨v⟩` to `⟨v⟩^⊥` and reverses
their order, and `g = [[0, 1], [−1, 0]]` carries the result back.

* `orth_span`: in `ℂ²`, `⟨(a, b)⟩^⊥ = ⟨(−b, a)⟩` for `(a, b) ≠ 0`;
* `kostantOuterInvariantClassTypeA_two`: `KostantOuterInvariantClassTypeA 2`.
-/

@[expose] public section

namespace Grothendieck.Folder123KostantOuterTwo

open OpenProblems.AbelianVarieties Matrix

/-- The dot product on `ℂ²` as the bilinear map of `outerLines`. -/
local notation "B₂" => Matrix.toLinearMap₂' ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)

lemma B₂_apply (x y : Fin 2 → ℂ) : B₂ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [Matrix.toLinearMap₂'_apply', dotProduct, Fin.sum_univ_two]

/-- `⟨(a, b)⟩^⊥ = ⟨(−b, a)⟩` in `ℂ²`. -/
theorem orth_span (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    (ℂ ∙ ![a, b]).orthogonalBilin B₂ = ℂ ∙ ![-b, a] := by
  ext y
  rw [Submodule.mem_orthogonalBilin, Submodule.mem_span_singleton]
  constructor
  · intro hy
    have h0 := hy _ (Submodule.mem_span_singleton_self _)
    rw [B₂_apply] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rcases h with ha | hb
    · refine ⟨y 1 / a, ?_⟩
      ext k
      fin_cases k
      all_goals simp
      all_goals field_simp
      first | linear_combination h0 | linear_combination -h0
    · refine ⟨-y 0 / b, ?_⟩
      ext k
      fin_cases k
      all_goals simp
      all_goals field_simp
      first | linear_combination h0 | linear_combination -h0
  · rintro ⟨t, rfl⟩ x hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [B₂_apply]; simp; ring

/-- For `n = 2`, the only `j ≠ rev i` is `i`. -/
lemma iSup_ne_rev (L : Fin 2 → Submodule ℂ (Fin 2 → ℂ)) (i : Fin 2) :
    (⨆ (j : Fin 2) (_ : j ≠ i.rev), L j) = L i := by
  refine le_antisymm (iSup₂_le fun j hj => ?_) (le_iSup₂_of_le i (by fin_cases i <;> decide) le_rfl)
  fin_cases i <;> fin_cases j <;> simp_all

/-- The swap `g = [[0, 1], [−1, 0]]`. -/
def g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, -v 0]
  invFun v := ![-v 1, v 0]
  map_add' v w := by ext k; fin_cases k <;> simp; ring
  map_smul' c v := by ext k; fin_cases k <;> simp
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp

lemma map_g (a b : ℂ) :
    (ℂ ∙ ![a, b]).map (g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = ℂ ∙ ![b, -a] := by
  rw [Submodule.map_span, Set.image_singleton]
  congr 2

/-- **`n = 2`**: the single class of quadruples of `PGL₂(ℂ)` is invariant under the outer
automorphism. -/
@[montpellier "123, 21–22"]
theorem kostantOuterInvariantClassTypeA_two : KostantOuterInvariantClassTypeA 2 := by
  have e1 : (fun k => (1 : Matrix (Fin 2) (Fin 2) ℂ) k 0) = ![1, 0] := by
    ext k; fin_cases k <;> rfl
  have e2 : (fun k => (1 : Matrix (Fin 2) (Fin 2) ℂ) k 1) = ![0, 1] := by
    ext k; fin_cases k <;> rfl
  let L : Fin 2 → Submodule ℂ (Fin 2 → ℂ) := ![ℂ ∙ ![1, 0], ℂ ∙ ![0, 1]]
  let L' : Fin 2 → Submodule ℂ (Fin 2 → ℂ) := ![ℂ ∙ ![1, 1], ℂ ∙ ![1, -1]]
  refine ⟨L, L', ⟨1, ![1, 1], by simp, Fin.forall_fin_two.2 ⟨by simp, by simp⟩,
    Fin.forall_fin_two.2 ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩, ?_, ?_⟩, g, ?_⟩
  · have ne : (ℂ ∙ ![(1 : ℂ), 1]) ≠ ℂ ∙ ![1, -1] := fun h => by
      have : (![1, 1] : Fin 2 → ℂ) ∈ ℂ ∙ ![1, -1] := h ▸ Submodule.mem_span_singleton_self _
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
      have h0 := congrFun ht 0
      have h1 := congrFun ht 1
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_one, mul_neg] at h0 h1
      rw [h0] at h1; norm_num at h1
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h ne
    · exact absurd h.symm ne
    · rfl
  · refine Fin.forall_fin_two.2 ⟨⟨![1, 1], by simp, ⟨1, ?_⟩, by simp [L']⟩,
      ⟨![1, -1], by simp, ⟨-1, ?_⟩, by simp [L']⟩⟩
    all_goals ext k; fin_cases k <;> simp [cyclicElement, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [outerLines, iSup_ne_rev]
    · change Submodule.map _ ((ℂ ∙ ![(1 : ℂ), 0]).orthogonalBilin B₂) = ℂ ∙ ![1, 0]
      rw [orth_span 1 0 (by simp), map_g]; simp
    · change Submodule.map _ ((ℂ ∙ ![(1 : ℂ), 1]).orthogonalBilin B₂) = ℂ ∙ ![1, 1]
      rw [orth_span 1 1 (by simp), map_g]; simp
    · change Submodule.map _ ((ℂ ∙ ![(0 : ℂ), 1]).orthogonalBilin B₂) = ℂ ∙ ![0, 1]
      rw [orth_span 0 1 (by simp), map_g]; simp
    · change Submodule.map _ ((ℂ ∙ ![(1 : ℂ), -1]).orthogonalBilin B₂) = ℂ ∙ ![1, -1]
      rw [orth_span 1 (-1) (by simp), map_g]; simp

end Grothendieck.Folder123KostantOuterTwo
