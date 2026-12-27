/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.02987: the vertical correction to the height identity

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.02987,
version 1 (16 December 2026, https://hexagonmath.org/2612.02987v1), *Grothendieck's height
identity for hyperplane pencils fails with integral fibres and holds after a local correction at
each singular fibre*: Lemma `lem-height-radical` (« The radical obstruction »), the choice
independence in the proof of Theorem B (`thm-height-correction`), and the one-dimensional case of
Theorem C (`thm-height-lefschetz`), read in the TeX source posted on Hexagon.

Montpellier folder 44, page 3, Theorem 5, in the reading of Commutator-IO/grothendieck-project
(`transcripts/44/44.modern.tex`): for a Lefschetz pencil on `X` of dimension `2m` and cycles
`Z, Z′` restricting to algebraically trivial classes on the generic member, the height of the
restrictions would be `±Z·Z′`. The edition refutes it as written (finding
`44-th5-intermediate-jacobian-pairing-false`): on `ℙ² × ℙ²`, `Z = a² − ab + b²` restricts to zero
on a smooth `(1, 1)` section while `Z·Z = 3`, with three nodal fibres, and it leaves open « the
corrected formula, with the contribution of each nodal fibre computed ». The paper gives it:

  `h(z, z′) = (−1)ᵐ (Z·Z′ − Σ_s a_s(Z)ᵀ G_s⁻¹ a_s(Z′))`,

`G_s` the intersection matrix of vertical cycles `D_{s,i}` in the fibre `F_s` (a basis modulo the
radical), `a_s(Z) = (π*Z · D_{s,i})_i`; at an ordinary node `G_s = ((−1)ᵐ)`. Its Proposition
`prop-height-three-nodes` is the edition's example: each of the three nodal fibres contributes
`1`, so `0 = 3 − (1 + 1 + 1)`.

What is formalised is the linear algebra that turns the vertical classes into this correction, for
any symmetric bilinear form on a vector space (the numerical classes of the blown-up total
space, with the intersection pairing), and the self-intersection of the edition's example. The
geometry (Kahn's heights, admissible extensions, the blow-up, the computation of `a_s` and `G_s`
at a node) is not.

## Main results

* `corr`, `form_corr_left_D` (Lemma, first part): `αʰ = α − Σ (G⁻¹a)_i D_i` is orthogonal to
  every `D_j`.
* `form_corr_corr` (Lemma, the scalar formula): `αʰ·βʰ = α·β − aᵀG⁻¹b`.
* `form_corr_eq_zero_iff` (Lemma, the radical obstruction): `α` can be corrected by a vertical
  class to annihilate `W = span D ⊔ R` (`R` radical) iff `α` annihilates `R`; `corr` does it.
* `correction_basis_change` (choice independence): replacing `D` by `T D`, `T` invertible, leaves
  `aᵀG⁻¹b` unchanged.
* `correction_node` (Theorem C, one fibre): with `D·D = ε`, `ε² = 1`, the term is `ε c c′`.
* `edition_example_sq` (finding `44-th5-intermediate-jacobian-pairing-false`): in
  `ℤ[a, b]/(a³, b³)`, `(a² − ab + b²)² = 3a²b²`, and `three_nodes`: `0 = 3 − (1 + 1 + 1)`.

The linear algebra of this file was moved to lean-pool, over any commutative ring
(`LeanPool.LinearAlgebraCombinatoricsAndAnalysis.GramCorrection`, LeanPool/lean-pool#1431,
adapted from this file: `LinearMap.bilinGram`, `LinearMap.gramCorrection`). It is not imported
here: lean-pool's definitions are not exposed to other modules and have no unfolding lemmas, while
the quadric pencil check (`Alderliefste2612_02987Quadric`) computes `gram`, `col` and `corr` on
explicit vectors.

## Discrepancies

None found in the parts formalised.

## Not formalised

The geometric input: Kahn's geometric height and its computation by admissible extensions, the
localization sequence, the vertical form of an ordinary node (Lemma `lem-height-node`), Theorem A
(the quadric pencil) and the computation of the three nodal contributions on `ℙ² × ℙ²`.

## References

* A. Grothendieck, folder 44, page 3, Theorem 5 (reading `transcripts/44/44.modern.tex`; finding
  `44-th5-intermediate-jacobian-pairing-false`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_02987

open Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Type*} [Fintype r]
  [DecidableEq r]

/-- The intersection matrix `G_{ij} = D_i · D_j`. -/
def gram (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) : Matrix r r K := Matrix.of fun i j => B (D i) (D j)

/-- The column `a_i = α · D_i`. -/
def col (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) (α : V) : r → K := fun i => B α (D i)

/-- The corrected class `αʰ = α − Σ_i (G⁻¹a)_i D_i`. -/
noncomputable def corr (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) (α : V) : V :=
  α - ∑ i, ((gram B D)⁻¹ *ᵥ col B D α) i • D i

variable (B : V →ₗ[K] V →ₗ[K] K) (D : r → V)

omit [Fintype r] [DecidableEq r] in
theorem gram_transpose (hB : ∀ x y, B x y = B y x) : (gram B D)ᵀ = gram B D := by
  ext i j
  simp [gram, hB (D i) (D j)]

omit [DecidableEq r] in
theorem form_sum_left (c : r → K) (y : V) : B (∑ i, c i • D i) y = ∑ i, c i * B (D i) y := by
  simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

omit [DecidableEq r] in
theorem form_sum_right (c : r → K) (y : V) : B y (∑ i, c i • D i) = ∑ i, c i * B y (D i) := by
  simp [map_sum, map_smul, smul_eq_mul]

/-- **The Lemma, first part**: `αʰ · D_j = 0`. -/
@[montpellier "44, 3"]
theorem form_corr_left_D (hB : ∀ x y, B x y = B y x) (hG : IsUnit (gram B D).det) (α : V)
    (j : r) : B (corr B D α) (D j) = 0 := by
  set x := (gram B D)⁻¹ *ᵥ col B D α with hx
  have key : (gram B D) *ᵥ x = col B D α := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  have hsum : ∑ i, x i * B (D i) (D j) = col B D α j := by
    rw [← key]
    simp only [mulVec, dotProduct, gram, of_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hB (D i) (D j), mul_comm]
  rw [corr, ← hx, map_sub, LinearMap.sub_apply, form_sum_left, hsum, col, sub_self]

/-- `αʰ` is orthogonal to every combination of the `D_i`. -/
theorem form_corr_left_span (hB : ∀ x y, B x y = B y x) (hG : IsUnit (gram B D).det) (α : V)
    {w : V} (hw : w ∈ Submodule.span K (Set.range D)) : B (corr B D α) w = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact form_corr_left_D B D hB hG α j
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- **The Lemma, the scalar formula**: `αʰ · βʰ = α · β − (G⁻¹a) · b`. -/
@[montpellier "44, 3"]
theorem form_corr_corr (hB : ∀ x y, B x y = B y x) (hG : IsUnit (gram B D).det) (α β : V) :
    B (corr B D α) (corr B D β) =
      B α β - ((gram B D)⁻¹ *ᵥ col B D α) ⬝ᵥ col B D β := by
  have h1 : B (corr B D α) (corr B D β) = B (corr B D α) β := by
    rw [show corr B D β = β - ∑ i, ((gram B D)⁻¹ *ᵥ col B D β) i • D i from rfl, map_sub,
      form_sum_right, sub_eq_self]
    exact Finset.sum_eq_zero fun i _ => by rw [form_corr_left_D B D hB hG, mul_zero]
  rw [h1, corr, map_sub, LinearMap.sub_apply, form_sum_left]
  congr 1
  simp only [dotProduct, col]
  exact Finset.sum_congr rfl fun i _ => by rw [hB (D i) β]

/-- The correction term in the paper's form `aᵀG⁻¹b`. -/
theorem correction_eq (hB : ∀ x y, B x y = B y x) (α β : V) :
    ((gram B D)⁻¹ *ᵥ col B D α) ⬝ᵥ col B D β = col B D α ⬝ᵥ ((gram B D)⁻¹ *ᵥ col B D β) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, gram_transpose B D hB]

/-- **The radical obstruction**: with `R` in the radical of `W = span D ⊔ R`, a class `α` can be
corrected by an element of `W` so as to annihilate `W` iff `α` annihilates `R`; then `corr`
does it. -/
@[montpellier "44, 3"]
theorem form_corr_eq_zero_iff (hB : ∀ x y, B x y = B y x) (hG : IsUnit (gram B D).det)
    (R : Submodule K V) (hR : ∀ x ∈ Submodule.span K (Set.range D) ⊔ R, ∀ y ∈ R, B x y = 0)
    (α : V) :
    (∃ v ∈ Submodule.span K (Set.range D) ⊔ R,
        ∀ w ∈ Submodule.span K (Set.range D) ⊔ R, B (α + v) w = 0) ↔
      ∀ y ∈ R, B α y = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩ y hy
    have := h y (Submodule.mem_sup_right hy)
    rwa [map_add, LinearMap.add_apply, hR v hv y hy, add_zero] at this
  · intro hα
    have hsum : ∑ i, ((gram B D)⁻¹ *ᵥ col B D α) i • D i ∈ Submodule.span K (Set.range D) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨-(∑ i, ((gram B D)⁻¹ *ᵥ col B D α) i • D i),
      Submodule.neg_mem _ (Submodule.mem_sup_left hsum), fun w hw => ?_⟩
    rw [← sub_eq_add_neg, ← corr]
    obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, form_corr_left_span B D hB hG α hd, zero_add, corr, map_sub,
      LinearMap.sub_apply, hα y hy, zero_sub, neg_eq_zero, form_sum_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hR (D i) (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)) y hy, mul_zero]

/-- **Choice independence**: replacing the basis `D` by `T D` (`T` invertible) replaces `G` by
`T G Tᵀ` and `a` by `T a`, and leaves `aᵀG⁻¹b` unchanged. -/
theorem correction_basis_change (G T : Matrix r r K) (hG : IsUnit G.det) (hT : IsUnit T.det)
    (a b : r → K) : (T *ᵥ a) ⬝ᵥ ((T * G * Tᵀ)⁻¹ *ᵥ (T *ᵥ b)) = a ⬝ᵥ (G⁻¹ *ᵥ b) := by
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hM : IsUnit (T * G * Tᵀ).det := by
    rw [det_mul, det_mul]
    exact (hT.mul hG).mul hTt
  have e1 : T * G * Tᵀ * Tᵀ⁻¹ = T * G := by
    rw [Matrix.mul_assoc (T * G), mul_nonsing_inv _ hTt, Matrix.mul_one]
  have key : Tᵀ * (T * G * Tᵀ)⁻¹ * T * G = 1 := by
    calc Tᵀ * (T * G * Tᵀ)⁻¹ * T * G = Tᵀ * (T * G * Tᵀ)⁻¹ * (T * G) := by
          simp only [Matrix.mul_assoc]
      _ = Tᵀ * (T * G * Tᵀ)⁻¹ * (T * G * Tᵀ * Tᵀ⁻¹) := by rw [e1]
      _ = Tᵀ * ((T * G * Tᵀ)⁻¹ * (T * G * Tᵀ)) * Tᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hM, Matrix.mul_one, mul_nonsing_inv _ hTt]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← inv_eq_left_inv key]

/-- **Theorem C, one nodal fibre**: with one vertical class `D`, `D · D = ε`, `ε² = 1`, the
correction term `aᵀG⁻¹b` is `ε c c′`, `c = α · D`, `c′ = β · D`. -/
@[montpellier "44, 3"]
theorem correction_node (ε c c' : K) (hε : ε * ε = 1) :
    (fun _ : Unit => c) ⬝ᵥ ((Matrix.of fun _ _ : Unit => ε)⁻¹ *ᵥ fun _ => c') = ε * c * c' := by
  have hinv : (Matrix.of fun _ _ : Unit => ε)⁻¹ = Matrix.of fun _ _ : Unit => ε := by
    apply inv_eq_right_inv
    ext i j
    simp [Matrix.mul_apply, hε]
  rw [hinv]
  simp [dotProduct, mulVec]
  ring

/-- **The edition's example** (finding `44-th5-intermediate-jacobian-pairing-false`): in the
Chow ring `ℤ[a, b]/(a³, b³)` of `ℙ² × ℙ²`, `(a² − ab + b²)² = 3a²b²`. -/
@[montpellier "44, 3"]
theorem edition_example_sq :
    let a : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    let b : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    (a ^ 2 - a * b + b ^ 2) ^ 2 - 3 * a ^ 2 * b ^ 2 ∈ Ideal.span {a ^ 3, b ^ 3} := by
  intro a b
  rw [Ideal.mem_span_pair]
  exact ⟨a - 2 * b, b - 2 * a, by ring⟩

/-- With `m = 2` (`ε = (−1)² = 1`) and the three nodal contributions `1` of the paper's
Proposition `prop-height-three-nodes`, the corrected identity reads `0 = 3 − (1 + 1 + 1)`. -/
theorem three_nodes : (-1 : ℤ) ^ 2 * (3 - ((-1) ^ 2 * 1 * 1 + (-1) ^ 2 * 1 * 1 +
    (-1) ^ 2 * 1 * 1)) = 0 := by
  norm_num

end Literature.Alderliefste2612_02987
