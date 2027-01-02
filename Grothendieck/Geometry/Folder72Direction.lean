/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 72: the direction of the middle reflection (page 35)

Page 35 reconstructs the reflection `τᵢ` from the two rotations `ρ_{i−1} = τ_{i−1}τᵢ` and
`ρᵢ = τᵢτ_{i+1}`: its direction is

`({a_{i−1}, aᵢ}^⊥ + {aᵢ, a_{i+1}}^⊥)^⊥ = {a_{i−1}, aᵢ}^⊥⊥ ∩ {aᵢ, a_{i+1}}^⊥⊥`
`= Q(a_{i−1}, aᵢ) ∩ Q(aᵢ, a_{i+1})`,

where `Q(…)` is the subspace generated. The hypotheses displayed are that the `βⱼ`,
`2(α_{i−1} + αᵢ)`, `α_{i−1} − 2` and `αᵢ − 2` are invertible, with `αⱼ = βⱼ − 2` and
`βⱼ = (aⱼ, a_{j+1})²/(f(aⱼ) f(a_{j+1}))` (page 33; the last lines of page 35 exchange the two
names).

## Main results

* `page35_sup`: the first equality, for every bilinear form.
* `page35_nondegenerate`: if the form is non-degenerate on `V` and `a_{i−1}, aᵢ, a_{i+1}` are
  linearly independent, both intersections are the line of `aᵢ`. The hypothesis that the form is
  non-degenerate is ours: page 35 does not write it, and it does not follow from the conditions
  displayed.
* `page35_degenerate_fails`: in rank `4` over `ℚ`, with `(β₀, β₁, β₂) = (1, 1, 8/3)`, all the
  conditions of the page hold, for `i = 1` and for `i = 2`, the `aⱼ` are a basis, and the second
  equality is not correct for `i = 1`: the form has the radical vector `(2, 4, 6, 3)`, which belongs
  to every `S^⊥⊥`.

The identification of `V^{ρᵢ}` with `{aᵢ, a_{i+1}}^⊥` is not treated here.

## Sources

The example is that of Book IV, chapter 26, of the text aiXiv 261217.000002, produced by an AI and
checked by no person; the proofs here are ours.

## References

* A. Grothendieck, folder 72, pp. 33 and 35
-/

@[expose] public section

namespace Grothendieck.Folder72Direction

open LinearMap (BilinForm)
open Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Page 35**, the first equality: `(S^⊥ + T^⊥)^⊥ = S^⊥⊥ ∩ T^⊥⊥`, for every bilinear form. -/
@[montpellier "72, 35"]
theorem page35_sup (B : BilinForm K V) (S T : Submodule K V) :
    B.orthogonal (B.orthogonal S ⊔ B.orthogonal T) =
      B.orthogonal (B.orthogonal S) ⊓ B.orthogonal (B.orthogonal T) := by
  refine le_antisymm (le_inf (BilinForm.orthogonal_le le_sup_left)
    (BilinForm.orthogonal_le le_sup_right)) ?_
  rintro x ⟨h1, h2⟩ y hy
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
  change B (s + t) x = 0
  rw [map_add, LinearMap.add_apply, show B s x = 0 from h1 s hs, show B t x = 0 from h2 t ht,
    add_zero]

/-- The planes of `a, b` and of `b, c` meet in the line of `b`. -/
theorem planes_inf {a b c : V} (h : LinearIndependent K ![a, b, c]) :
    span K {a, b} ⊓ span K {b, c} = K ∙ b := by
  refine le_antisymm ?_ (le_inf (span_mono (by simp)) (span_mono (by simp)))
  rintro x ⟨h1, h2⟩
  obtain ⟨p, q, rfl⟩ := mem_span_pair.1 h1
  obtain ⟨r, s, e⟩ := mem_span_pair.1 h2
  have h4 := Fintype.linearIndependent_iff.1 h ![p, q - r, -s] (by
    rw [Fin.sum_univ_three]
    change p • a + (q - r) • b + -s • c = 0
    linear_combination (norm := module) -e)
  have h5 : p = 0 := h4 0
  rw [h5, zero_smul, zero_add]
  exact smul_mem _ _ (mem_span_singleton_self b)

/-- **Page 35**, with the additional hypothesis that the form is non-degenerate on `V`:
`{a, b}^⊥⊥ ∩ {b, c}^⊥⊥` is the intersection of the planes generated, the line of `b`. -/
@[montpellier "72, 35"]
theorem page35_nondegenerate [FiniteDimensional K V] {B : BilinForm K V} (hB : B.Nondegenerate)
    (hs : B.IsRefl) {a b c : V} (h : LinearIndependent K ![a, b, c]) :
    B.orthogonal (B.orthogonal (span K {a, b})) ⊓ B.orthogonal (B.orthogonal (span K {b, c})) =
        span K {a, b} ⊓ span K {b, c} ∧
      span K {a, b} ⊓ span K {b, c} = K ∙ b := by
  rw [BilinForm.orthogonal_orthogonal hB hs, BilinForm.orthogonal_orthogonal hB hs]
  exact ⟨rfl, planes_inf h⟩

/-! ## A degenerate form -/

/-- The matrix of the form. -/
def M : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -8 / 3; 0, 0, -8 / 3, 16 / 3]

/-- The form `(x, y)`, with `(x, x) = 2 f(x)`. -/
noncomputable def B : BilinForm ℚ (Fin 4 → ℚ) := Matrix.toBilin' M

/-- The vectors `a₀, …, a₃`, the canonical basis. -/
def a (i : Fin 4) : Fin 4 → ℚ := Pi.single i 1

/-- `f(x) = (x, x)/2`. -/
noncomputable def f (x : Fin 4 → ℚ) : ℚ := B x x / 2

/-- `βᵢ = (aᵢ, a_{i+1})²/(f(aᵢ) f(a_{i+1}))`. -/
noncomputable def bet (i j : Fin 4) : ℚ := B (a i) (a j) ^ 2 / (f (a i) * f (a j))

theorem B_a (i j : Fin 4) : B (a i) (a j) = M i j := Matrix.toBilin'_single M i j

theorem bet_values : bet 0 1 = 1 ∧ bet 1 2 = 1 ∧ bet 2 3 = 8 / 3 := by
  simp only [bet, f, B_a]
  norm_num [M]

/-- The vector `(2, 4, 6, 3)` is orthogonal to everything. -/
theorem radical (x : Fin 4 → ℚ) : B x ![2, 4, 6, 3] = 0 := by
  rw [B, Matrix.toBilin'_apply']
  have : M.mulVec ![2, 4, 6, 3] = 0 := by
    ext i
    fin_cases i <;> norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [this, dotProduct_zero]

/-- **Page 35**, for a degenerate form. The page writes
`{a_{i−1}, aᵢ}^⊥⊥ ∩ {aᵢ, a_{i+1}}^⊥⊥ = Q(a_{i−1}, aᵢ) ∩ Q(aᵢ, a_{i+1})` under the hypotheses that
the `βⱼ`, `2(α_{i−1} + αᵢ)`, `α_{i−1} − 2` and `αᵢ − 2` are invertible (`αⱼ = βⱼ − 2`). Here all of
them hold, for `i = 1` and `i = 2`, and the equality is not correct for `i = 1`. -/
@[montpellier "72, 35"]
theorem page35_degenerate_fails :
    B.IsSymm ∧ LinearIndependent ℚ a ∧
      (bet 0 1 ≠ 0 ∧ bet 1 2 ≠ 0 ∧ bet 2 3 ≠ 0) ∧
      (2 * ((bet 0 1 - 2) + (bet 1 2 - 2)) ≠ 0 ∧ 2 * ((bet 1 2 - 2) + (bet 2 3 - 2)) ≠ 0) ∧
      (bet 0 1 - 2 - 2 ≠ 0 ∧ bet 1 2 - 2 - 2 ≠ 0 ∧ bet 2 3 - 2 - 2 ≠ 0) ∧
      B.orthogonal (B.orthogonal (span ℚ {a 0, a 1})) ⊓
          B.orthogonal (B.orthogonal (span ℚ {a 1, a 2})) ≠
        span ℚ {a 0, a 1} ⊓ span ℚ {a 1, a 2} := by
  obtain ⟨h0, h1, h2⟩ := bet_values
  rw [h0, h1, h2]
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, fun h => ?_⟩
  · refine (LinearMap.BilinForm.isSymm_iff_basis (Pi.basisFun ℚ (Fin 4))).2 fun i j => ?_
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    change B (a i) (a j) = B (a j) (a i)
    rw [B_a, B_a]
    fin_cases i <;> fin_cases j <;> rfl
  · have e : a = Pi.basisFun ℚ (Fin 4) := funext fun i => (Pi.basisFun_apply ℚ (Fin 4) i).symm
    rw [e]
    exact (Pi.basisFun ℚ (Fin 4)).linearIndependent
  · have hr : (![2, 4, 6, 3] : Fin 4 → ℚ) ∈ span ℚ {a 0, a 1} ⊓ span ℚ {a 1, a 2} := by
      rw [← h]
      exact ⟨fun x _ => radical x, fun x _ => radical x⟩
    obtain ⟨p, q, e⟩ := mem_span_pair.1 hr.1
    have := congrFun e 3
    simp [a] at this

end Grothendieck.Folder72Direction
