/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder72
import Grothendieck.Attr

/-!
# Folder 72: continuants, discriminants and the invariant form

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-*.fr.tex`, modernised reading
`transcripts/72/72.modern.tex`) realises a regular polytope by `n + 1` reflections
`τᵢ = id + a'ᵢ ⊗ aᵢ` whose pairings are `⟨a_{i−1}, a'ᵢ⟩ = 1`, `⟨aᵢ, a'ᵢ⟩ = −2`,
`⟨a_{i+1}, a'ᵢ⟩ = βᵢ`. Everything is then computed from tridiagonal determinants, which he calls
`Δₙ`, `δₙ` and `Lₖ` (pages 45–56). This file proves those computations in general, for every `n`,
over any commutative ring, in the order of the pages. Page numbers are ours (the archive's).

## Main results

* `det_tri`: the determinant of a tridiagonal matrix is its continuant `K` (expansion along the
  first row). Mathlib has neither the continuant nor this formula.
* `L`: his `Lₖ(B₁, …, B_{k−1})`, the determinant of the tridiagonal matrix with diagonal `2` and
  off-diagonal products `Bᵢ`. `L_succ_succ` is the boxed recursion of p. 51; `L_two`,
  `L_three`, `L_four` the values of p. 49; `L_symm` the symmetry noted on p. 49;
  `L_succ_succ'` the recursion from the other end; `L_even_mod_two` the congruence of p. 50.
* `Δ`: his `Δₙ(C₀, …, C_{n−1})` (p. 48), recursion `Δ_succ_succ` (boxed, p. 48; already p. 45),
  values `Δ_values` (pp. 45, 48); `Δ_cprod`: with `Cᵢ = β₀ ⋯ βᵢ` it factors
  as `β₀ⁿ β₁ⁿ⁻¹ ⋯ β_{n−1} Lₙ(β₁, …, β_{n−1})` (pp. 48–51), and `Δ_bordered`, the bordered
  form `δ_{n+1}(1, B₀, …) = B L_{n+1}(B₀, …)` (pp. 49–50).
* `disc_V`, `disc_E`: the discriminants `δ(f_V) = Bρ` and `δ(f_E) = −Bσ` (pp. 45, 52, 74), as
  determinants of the Gram matrices of p. 45.
* `det_pairing`, `page56_fails`: the matrix `(⟨aⱼ, a'ᵢ⟩)` of p. 56 has determinant
  `(−1)^{n+1} ρ`, not `ρ` as written there (wrong for `n` even).
* `ξ_eq_L`, `ρ_eq_L`, `σ_eq_L`: the coordinates of the centre `c̃` (pp. 47, 51) in the
  coordinates of `Grothendieck.Geometry.Folder72`: `ξ_{n−i} = Lᵢ(β_{n−1}, …, β_{n−i+1})`, so
  `ρ = π(c̃) = L_{n+1}(β₀, …, β_{n−1})` and `σ = ξ₀ = Lₙ(β₁, …, β_{n−1})`.
* `desnanot_jacobi`: the boxed identity `σσ' = β + γρ` of p. 62 (and p. 66, and already p. 6).
* `fV_invariant`, `page17_fails`: the invariant form `f_V` of pp. 16–17 is invariant under every
  `τᵢ` with the cross terms `−(β₀ ⋯ βᵢ) xᵢ x_{i+1}`; with the `+` written on p. 17 it is not.
* `page35_fails`, `page35_corrected`: the trigonometric slip of p. 35.
* `antipode_even`, `antipode_odd`: the solutions of the orthogonality equations of
  pp. 22–23, 40–42 for a section of `𝒰_ρ` that is a unit.
* `circumsphere`, `midsphere_even`, `midsphere_odd`: the scalar computations of pp. 74 and 77;
  `cube_check` (the reading's): the circumradius of the cube.
* `page108`, `page110_diagonal`: the diagonalisations of pp. 108 and 110;
  `page109_counterexample`: the real form `β = (−1, 1)` (`n = 2`), on which the product formula of
  p. 109 predicts trivial Stiefel-Whitney classes although `f_V` is not positive definite.
* `page80c_fails`: the second criterion of p. 80 (c), « il faut et s. », fails for `n = 2`:
  a fifth invariant subspace, in characteristic `2`.
* `schlafli_*` (not on the page, the reading's identification): `βᵢ = 4 cos²(π/pᵢ)` and the
  sign of `ρ` for the regular polytopes and tessellations of dimension `3` and `4`.

## Not formalised

The scheme-level statements (categories over a base, torsors, group schemes), the dual vertices
`tᵢ` (pp. 62–70), the Stiefel-Whitney classes themselves (Mathlib has no Galois or étale
cohomology of quadratic forms): `page109_counterexample` checks only the arithmetic of the
counterexample, the step from the signature to `w₂` is by hand. The expansion of `Lₖ` over sets
of non-consecutive indices (p. 48), the halves `L'` (pp. 48–51) and the values `ψ(c̃)`, `f(c̃)`
(p. 52) are in `Grothendieck.Geometry.Folder72Expansion`.

## References

* A. Grothendieck, folder 72, pp. 17, 35, 40–56, 60–77, 80, 107–111; modernised reading
  `transcripts/72/72.modern.tex`, sections IV, VIII–XIII, XVII.
-/

@[expose] public section

namespace Grothendieck.Folder72Continuants

open Finset

variable {R : Type*} [CommRing R]

/-! ### Tridiagonal determinants -/

/-- The shift of a sequence. -/
def sh (f : ℕ → R) : ℕ → R := fun i => f (i + 1)

/-- The continuant of the tridiagonal matrix with diagonal `d`, superdiagonal `u` and
subdiagonal `l`, by expansion along the first row. -/
def K : ℕ → (ℕ → R) → (ℕ → R) → (ℕ → R) → R
  | 0, _, _, _ => 1
  | 1, d, _, _ => d 0
  | k + 2, d, u, l => d 0 * K (k + 1) (sh d) (sh u) (sh l) -
      u 0 * l 0 * K k (sh (sh d)) (sh (sh u)) (sh (sh l))

/-- The tridiagonal matrix of order `k`: `d i` at `(i, i)`, `u i` at `(i, i + 1)`, `l j` at
`(j + 1, j)`. -/
def tri (d u l : ℕ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R := fun i j =>
  if (j : ℕ) = i then d i else if (j : ℕ) = i + 1 then u i else if (i : ℕ) = j + 1 then l j else 0

lemma tri_shift (d u l : ℕ → R) (k : ℕ) :
    (tri d u l (k + 1)).submatrix Fin.succ Fin.succ = tri (sh d) (sh u) (sh l) k := by
  ext i j
  simp [tri, sh, Fin.val_succ]

/-- The determinant of a tridiagonal matrix is its continuant. -/
theorem det_tri : ∀ (k : ℕ) (d u l : ℕ → R), (tri d u l k).det = K k d u l
  | 0, d, u, l => by simp [K]
  | 1, d, u, l => by simp [K, tri, Matrix.det_unique]
  | k + 2, d, u, l => by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin k, (-1 : R) ^ ((j.succ.succ : Fin (k + 2)) : ℕ) *
        tri d u l (k + 2) 0 j.succ.succ *
        ((tri d u l (k + 2)).submatrix Fin.succ (j.succ.succ).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [tri, Fin.val_succ]
    rw [hrest, add_zero, Fin.succAbove_zero, tri_shift, det_tri (k + 1)]
    -- the term `j = 1`
    have hM : ((tri d u l (k + 2)).submatrix Fin.succ ((0 : Fin (k + 1)).succ.succAbove)).det =
        l 0 * K k (sh (sh d)) (sh (sh u)) (sh (sh l)) := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∑ i : Fin k, (-1 : R) ^ ((i.succ : Fin (k + 1)) : ℕ) *
          (tri d u l (k + 2)).submatrix Fin.succ ((0 : Fin (k + 1)).succ.succAbove) i.succ 0 *
          (((tri d u l (k + 2)).submatrix Fin.succ
            ((0 : Fin (k + 1)).succ.succAbove)).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [tri, Fin.val_succ]
      rw [hz, add_zero, ← det_tri k]
      have hsub : (((tri d u l (k + 2)).submatrix Fin.succ
          ((0 : Fin (k + 1)).succ.succAbove)).submatrix (0 : Fin (k + 1)).succAbove Fin.succ) =
          tri (sh (sh d)) (sh (sh u)) (sh (sh l)) k := by
        ext i j
        simp [tri, sh, Fin.succAbove_zero, Fin.val_succ]
      rw [hsub]
      simp [tri]
    rw [hM, K]
    simp [tri]
    ring

/-- The transpose exchanges the two off-diagonals. -/
lemma tri_transpose (d u l : ℕ → R) (k : ℕ) : (tri d u l k).transpose = tri d l u k := by
  ext i j
  simp only [Matrix.transpose_apply, tri]
  split_ifs <;> first | rfl | (exfalso; omega) | congr 1

/-- Entries beyond the matrix do not matter. -/
lemma tri_congr {k : ℕ} {d u l d' u' l' : ℕ → R} (hd : ∀ i < k, d i = d' i)
    (hu : ∀ i, i + 1 < k → u i = u' i) (hl : ∀ i, i + 1 < k → l i = l' i) :
    tri d u l k = tri d' u' l' k := by
  ext i j
  simp only [tri]
  split_ifs with h1 h2 h3
  · exact hd _ i.isLt
  · exact hu _ (by have := j.isLt; omega)
  · exact hl _ (by have := i.isLt; omega)
  · rfl

/-! ### The continuants `Lₖ` -/

/-- His `Lₖ(B₁, …, B_{k−1})`, with `B₁ = B 0`: the determinant of order `k` with diagonal `2`
whose off-diagonal coefficients have products `B₁, …, B_{k−1}`. -/
def L (k : ℕ) (B : ℕ → R) : R := K k (fun _ => 2) (fun _ => 1) B

lemma L_eq_det (k : ℕ) (B : ℕ → R) : L k B = (tri (fun _ => 2) (fun _ => 1) B k).det :=
  (det_tri k _ _ _).symm

@[simp] lemma L_zero (B : ℕ → R) : L 0 B = 1 := rfl

@[simp] lemma L_one (B : ℕ → R) : L 1 B = 2 := rfl

/-- The boxed recursion of p. 51,
`Lₙ(B₁, …, B_{n−1}) = 2 L_{n−1}(B₂, …, B_{n−1}) − B₁ L_{n−2}(B₃, …, B_{n−1})`. -/
@[montpellier "72, 51"]
theorem L_succ_succ (k : ℕ) (B : ℕ → R) :
    L (k + 2) B = 2 * L (k + 1) (sh B) - B 0 * L k (sh (sh B)) := by
  simp only [L, K, one_mul]
  rfl

/-- `L₂ = 4 − B₁`, `L₃ = 8 − 2(B₁ + B₂)` (p. 49). -/
@[montpellier "72, 49"]
theorem L_two (B : ℕ → R) : L 2 B = 4 - B 0 := by
  rw [L_succ_succ]; simp; ring

@[montpellier "72, 49"]
theorem L_three (B : ℕ → R) : L 3 B = 8 - 2 * (B 0 + B 1) := by
  rw [L_succ_succ, L_two]; simp [sh]; ring

/-- `L₄ = 16 − 4(B₁ + B₂ + B₃) + B₁B₃ = (α₁ − 2)(α₃ − 2) − 4(α₂ + 2)` with `Bᵢ = αᵢ + 2`
(p. 49, the result of his computation; the term « `B₃B₄` » written above it does not occur). -/
@[montpellier "72, 49"]
theorem L_four (B : ℕ → R) :
    L 4 B = 16 - 4 * (B 0 + B 1 + B 2) + B 0 * B 2 ∧
      L 4 B = (B 0 - 4) * (B 2 - 4) - 4 * B 1 := by
  have h : L 4 B = 16 - 4 * (B 0 + B 1 + B 2) + B 0 * B 2 := by
    rw [L_succ_succ, L_three, L_two]; simp [sh]; ring
  exact ⟨h, by rw [h]; ring⟩

/-- `Lₖ` only sees `B₁, …, B_{k−1}`. -/
lemma L_congr {k : ℕ} {B B' : ℕ → R} (h : ∀ i, i + 1 < k → B i = B' i) : L k B = L k B' := by
  rw [L_eq_det, L_eq_det, tri_congr (fun _ _ => rfl) (fun _ _ => rfl) h]

lemma tri_rev (k : ℕ) (B : ℕ → R) :
    (tri (fun _ => (2 : R)) (fun _ => 1) B k).submatrix Fin.revPerm Fin.revPerm =
      tri (fun _ => 2) (fun i => B (k - 2 - i)) (fun _ => 1) k := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.revPerm_apply, tri, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- The symmetry `L_k(B₁, …, B_{k−1}) = L_k(B_{k−1}, …, B₁)` noted on p. 49. -/
@[montpellier "72, 49"]
theorem L_symm (k : ℕ) (B : ℕ → R) : L k B = L k (fun i => B (k - 2 - i)) := by
  rw [L_eq_det, L_eq_det, ← Matrix.det_submatrix_equiv_self Fin.revPerm, tri_rev,
    ← Matrix.det_transpose, tri_transpose]

/-- The recursion from the other end, `L_{k+2}(B₁, …) = 2 L_{k+1}(B₁, …, Bₖ) − B_{k+1} Lₖ(B₁, …)`
(the recursion of the coordinates `ξ` of the centre, p. 51). -/
theorem L_succ_succ' (k : ℕ) (B : ℕ → R) :
    L (k + 2) B = 2 * L (k + 1) B - B k * L k B := by
  rw [L_symm, L_succ_succ, L_symm (k + 1) B, L_symm k B]
  have e1 : sh (fun i => B (k + 2 - 2 - i)) = fun i => B (k + 1 - 2 - i) := by
    funext i; simp only [sh]; congr 1; omega
  have e2 : sh (fun i => B (k + 1 - 2 - i)) = fun i => B (k - 2 - i) := by
    funext i; simp only [sh]; congr 1; omega
  rw [e1, e2, show k + 2 - 2 - 0 = k by omega]

/-- The congruence of p. 50, `L_{2m}(B₁, …, B_{2m−1}) ≡ B₁B₃ ⋯ B_{2m−1} mod 2`. -/
@[montpellier "72, 50"]
theorem L_even_mod_two (m : ℕ) (B : ℕ → R) :
    ∃ c : R, L (2 * m) B = ∏ j ∈ range m, B (2 * j) + 2 * c := by
  induction m generalizing B with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (sh (sh B))
    refine ⟨L (2 * m + 1) (sh B) - B 0 * ∏ j ∈ range m, B (2 * j + 2) - B 0 * c, ?_⟩
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, L_succ_succ, hc, prod_range_succ']
    simp only [sh, mul_zero]
    have : ∀ j, 2 * j + 1 + 1 = 2 * (j + 1) := fun j => by ring
    simp only [this]
    ring

/-! ### His `Δₙ` and the factorisation by `B` -/

/-- His `Δₙ(C₀, …, C_{n−1})` (p. 48): diagonal `2C₀, …, 2C_{n−1}`, off-diagonal `−C₁, …`. -/
def Δ (k : ℕ) (C : ℕ → R) : R := K k (fun i => 2 * C i) (fun i => -C (i + 1)) (fun i => -C (i + 1))

/-- The boxed recursion of p. 48 (already p. 45),
`Δₙ(C₀, …) = 2C₀ Δ_{n−1}(C₁, …) − C₁² Δ_{n−2}(C₂, …)`. -/
@[montpellier "72, 45, 48"]
theorem Δ_succ_succ (k : ℕ) (C : ℕ → R) :
    Δ (k + 2) C = 2 * C 0 * Δ (k + 1) (sh C) - C 1 ^ 2 * Δ k (sh (sh C)) := by
  simp only [Δ, K]
  ring_nf
  rfl

/-- The values of pp. 45 and 48: `Δ₁ = 2C₀`, `Δ₂ = C₁(4C₀ − C₁)`,
`Δ₃ = 2C₂(4C₀C₁ − C₀C₂ − C₁²)`. -/
@[montpellier "72, 45, 48"]
theorem Δ_values (C : ℕ → R) :
    Δ 1 C = 2 * C 0 ∧ Δ 2 C = C 1 * (4 * C 0 - C 1) ∧
      Δ 3 C = 2 * C 2 * (4 * C 0 * C 1 - C 0 * C 2 - C 1 ^ 2) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Δ_succ_succ]; simp [Δ, K, sh]; ring
  · rw [Δ_succ_succ, Δ_succ_succ]; simp [Δ, K, sh]; ring

/-- `β₀ ⋯ βᵢ`. -/
def cprod (β : ℕ → R) (i : ℕ) : R := ∏ j ∈ range (i + 1), β j

/-- `B = β₀ⁿ β₁ⁿ⁻¹ ⋯ β_{n−1}`. -/
def Bf (k : ℕ) (β : ℕ → R) : R := ∏ i ∈ range k, β i ^ (k - i)

lemma Bf_succ (k : ℕ) (β : ℕ → R) : Bf (k + 1) β = β 0 ^ (k + 1) * Bf k (sh β) := by
  rw [Bf, prod_range_succ', mul_comm]
  simp only [Bf, sh]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  congr 1
  omega

lemma cprod_sh (β : ℕ → R) (i : ℕ) : cprod β (i + 1) = β 0 * cprod (sh β) i := by
  simp only [cprod, sh]
  rw [prod_range_succ']
  ring

lemma Δ_smul_cprod : ∀ (k : ℕ) (t : R) (β : ℕ → R),
    Δ k (fun i => t * cprod β i) = t ^ k * Bf k β * L k (sh β)
  | 0, t, β => by simp [Δ, K, Bf]
  | 1, t, β => by simp [Δ, K, Bf, cprod]; ring
  | k + 2, t, β => by
    rw [Δ_succ_succ, L_succ_succ]
    have h1 : sh (fun i => t * cprod β i) = fun i => (t * β 0) * cprod (sh β) i := by
      funext i; simp only [sh, cprod, prod_range_succ', zero_add]; ring
    have h2 : sh (fun i => (t * β 0) * cprod (sh β) i) =
        fun i => (t * β 0 * β 1) * cprod (sh (sh β)) i := by
      funext i; simp only [sh, cprod, prod_range_succ', zero_add]; ring
    rw [h1, h2, Δ_smul_cprod (k + 1), Δ_smul_cprod k, Bf_succ (k + 1), Bf_succ k (sh β)]
    simp only [cprod, sh, prod_range_succ, prod_range_zero, one_mul]
    ring

/-- With `Cᵢ = β₀ ⋯ βᵢ`, `δₙ(β₀, …, β_{n−1}) = Δₙ(C) = β₀ⁿ ⋯ β_{n−1} Lₙ(β₁, …, β_{n−1})`
(pp. 48, 50, 51). -/
@[montpellier "72, 48, 50, 51"]
theorem Δ_cprod (k : ℕ) (β : ℕ → R) : Δ k (cprod β) = Bf k β * L k (sh β) := by
  have := Δ_smul_cprod k 1 β
  simpa using this

/-- `β` with `1` in front: `(1, β₀, β₁, …)`. -/
def cons1 (β : ℕ → R) : ℕ → R := fun i => if i = 0 then 1 else β (i - 1)

/-- The bordered form `δ_{n+1}(1, B₀, …, B_{n−1}) = B₀ⁿ ⋯ B_{n−1} L_{n+1}(B₀, …, B_{n−1})`
(pp. 49–50). -/
@[montpellier "72, 49, 50"]
theorem Δ_bordered (n : ℕ) (β : ℕ → R) :
    Δ (n + 1) (cprod (cons1 β)) = Bf n β * L (n + 1) β := by
  rw [Δ_cprod, Bf_succ]
  have h1 : sh (cons1 β) = β := by funext i; simp [sh, cons1]
  simp [h1, cons1]

/-! ### Discriminants -/

/-- `cᵢ = f(aᵢ) = β₀ ⋯ β_{i−1}`. -/
def c (β : ℕ → R) (i : ℕ) : R := ∏ j ∈ range i, β j

lemma c_eq_cprod (β : ℕ → R) (i : ℕ) : c β i = cprod (cons1 β) i := by
  simp [c, cprod, prod_range_succ', cons1]

/-- The Gram matrix of `φ_V` in the basis `a₀, …, aₙ` (p. 45): `2cᵢ` on the diagonal,
`φ(aᵢ, a_{i+1}) = −c_{i+1}` beside it. -/
def gramV (n : ℕ) (β : ℕ → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  tri (fun i => 2 * c β i) (fun i => -c β (i + 1)) (fun i => -c β (i + 1)) (n + 1)

/-- `δ(f_V) = Bρ` (pp. 52, 74), `ρ = L_{n+1}(β₀, …, β_{n−1})`. -/
@[montpellier "72, 52, 74"]
theorem disc_V (n : ℕ) (β : ℕ → R) : (gramV n β).det = Bf n β * L (n + 1) β := by
  rw [gramV, det_tri, ← Δ_bordered]
  simp only [Δ, ← c_eq_cprod]

/-- The Gram matrix of `φ_E` in the basis `a₋₁ = s₀, a₀, …, aₙ` (p. 45): `f(s₀) = 0`,
`φ(s₀, a₀) = −1`. -/
def gramE (n : ℕ) (β : ℕ → R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  tri (fun i => if i = 0 then 0 else 2 * c β (i - 1)) (fun i => -c β i) (fun i => -c β i) (n + 2)

/-- `δ(f_E) = −Bσ`, `σ = Lₙ(β₁, …, β_{n−1})` (p. 45, « `−δ(f) = Fₙ` »; p. 52 up to sign). -/
@[montpellier "72, 45, 52"]
theorem disc_E (n : ℕ) (β : ℕ → R) : (gramE n β).det = -(Bf n β * L n (sh β)) := by
  have hc : ∀ i, c β (i + 1) = cprod β i := fun i => rfl
  rw [gramE, det_tri, K, ← Δ_cprod]
  have e1 : sh (sh fun i => if i = 0 then (0 : R) else 2 * c β (i - 1)) =
      fun i => 2 * cprod β i := by
    funext i; simp [sh, hc]
  have e2 : sh (sh fun i => -c β i) = fun i => -cprod β (i + 1) := by
    funext i; simp [sh, hc]
  rw [e1, e2]
  simp [c, Δ]

/-- The matrix `(⟨aⱼ, a'ᵢ⟩)` of p. 56 (diagonal `−2`, `1` above, `βᵢ` below). -/
lemma K_neg_two : ∀ (k : ℕ) (B : ℕ → R),
    K k (fun _ => -2) (fun _ => 1) B = (-1) ^ k * L k B
  | 0, B => by simp [K, L]
  | 1, B => by simp [K, L]
  | k + 2, B => by
    have h1 := K_neg_two (k + 1) (sh B)
    have h2 := K_neg_two k (sh (sh B))
    rw [K, L_succ_succ]
    change (-2) * K (k + 1) (fun _ => -2) (fun _ => 1) (sh B) -
      1 * B 0 * K k (fun _ => -2) (fun _ => 1) (sh (sh B)) = _
    rw [h1, h2]
    ring

/-- The determinant of p. 56 is `(−1)^{n+1} ρ`. -/
theorem det_pairing (n : ℕ) (β : ℕ → R) :
    (tri (fun _ => -2) (fun _ => 1) β (n + 1)).det = (-1) ^ (n + 1) * L (n + 1) β := by
  rw [det_tri, K_neg_two]

/-- P. 56 writes this determinant `= L_{n+1}(β₀, …, β_{n−1}) = ρ`: wrong for `n` even
(here `n = 2`, `β = 0` over `ℚ`: `−8 ≠ 8`). -/
@[montpellier "72, 56"]
theorem page56_fails :
    ¬ ∀ (n : ℕ) (β : ℕ → ℚ), (tri (fun _ => -2) (fun _ => 1) β (n + 1)).det = L (n + 1) β := by
  intro h
  have := h 2 0
  rw [det_pairing, L_three] at this
  norm_num at this

/-! ### The centre `c̃` in the coordinates of `Folder72` -/

open Grothendieck.Folder72 in
/-- The coordinates of `c̃` for reflections (`μᵢ = −2`), p. 51 (boxed):
`ξ_{n−i} = Lᵢ(β_{n−1}, …, β_{n−i+1})`; in `Folder72` the coordinate of index `k` is `ξ_{k−1}`. -/
@[montpellier "72, 47, 51"]
theorem ξ_eq_L (n : ℕ) (β : ℕ → R) :
    ∀ i ≤ n + 1, y (fun _ => -2) β (n + 1) (n + 1 - i) = L i (fun j => β (n - 1 - j))
  | 0, _ => by simp [y_top]
  | 1, _ => by
    rw [y_rec (by omega), show n + 1 - 1 + 1 = n + 1 by omega, y_top,
      show n + 1 - 1 + 2 = n + 2 by omega, y_of_lt (by omega)]
    simp
  | i + 2, hi => by
    rw [y_rec (by omega), show n + 1 - (i + 2) + 1 = n + 1 - (i + 1) by omega,
      show n + 1 - (i + 2) + 2 = n + 1 - i by omega, ξ_eq_L n β (i + 1) (by omega),
      ξ_eq_L n β i (by omega), L_succ_succ', show n + 1 - (i + 2) = n - 1 - i by omega]
    ring

open Grothendieck.Folder72 in
/-- `ρ = π(c̃) = L_{n+1}(β_{n−1}, …, β₀) = L_{n+1}(β₀, …, β_{n−1})` (p. 51; already p. 47). -/
@[montpellier "72, 47, 51"]
theorem ρ_eq_L (n : ℕ) (β : ℕ → R) : ρ n (fun _ => -2) β = L (n + 1) β := by
  have h := ξ_eq_L n β (n + 1) le_rfl
  rw [Nat.sub_self] at h
  rw [ρ, h, L_symm]
  exact L_congr fun i hi => by congr 1; omega

open Grothendieck.Folder72 in
/-- `σ = ξ₀ = Lₙ(β₁, …, β_{n−1})` (p. 51). -/
@[montpellier "72, 51"]
theorem σ_eq_L (n : ℕ) (β : ℕ → R) : y (fun _ => -2) β (n + 1) 1 = L n (sh β) := by
  have h := ξ_eq_L n β n (by omega)
  rw [show n + 1 - n = 1 by omega] at h
  rw [h, L_symm]
  exact L_congr fun i hi => by simp only [sh]; congr 1; omega

/-! ### The identity `σσ' = β + γρ` -/

/-- The boxed identity of p. 62, `σσ' = β + γρ`, with `σ = Lₙ(β₁, …, β_{n−1})`,
`σ' = Lₙ(β₀, …, β_{n−2})`, `γ = L_{n−1}(β₁, …, β_{n−2})`, `ρ = L_{n+1}(β₀, …, β_{n−1})`,
`β = β₀ ⋯ β_{n−1}` (here `n = k + 1`); p. 66 boxes it as `σσ' − β = L_{n−1}(β₁, …) ρ`.
It is the Desnanot–Jacobi identity for the tridiagonal matrix of `ρ` (the name is the
reading's). -/
@[montpellier "72, 6, 62, 66"]
theorem desnanot_jacobi : ∀ (k : ℕ) (β : ℕ → R),
    L (k + 1) (sh β) * L (k + 1) β = ∏ i ∈ range (k + 1), β i + L k (sh β) * L (k + 2) β
  | 0, β => by simp [L_two]; norm_num
  | k + 1, β => by
    have ih := desnanot_jacobi k (sh β)
    have e1 : L (k + 2) β = 2 * L (k + 1) (sh β) - β 0 * L k (sh (sh β)) := L_succ_succ k β
    have e2 : L (k + 3) β = 2 * L (k + 2) (sh β) - β 0 * L (k + 1) (sh (sh β)) :=
      L_succ_succ (k + 1) β
    have hp : ∏ i ∈ range (k + 2), β i = β 0 * ∏ i ∈ range (k + 1), sh β i := by
      rw [prod_range_succ']; simp only [sh]; ring
    change L (k + 2) (sh β) * L (k + 2) β =
      ∏ i ∈ range (k + 2), β i + L (k + 1) (sh β) * L (k + 3) β
    rw [e1, e2, hp]
    linear_combination β 0 * ih

/-! ### The invariant form `f_V` (pp. 16–17, 44, 60) -/

/-- `a'ᵢ(x) = x_{i−1} − 2xᵢ + βᵢ x_{i+1}` on `V`, in the coordinates of `a₀, …, aₙ` (no
`x_{i−1}` for `i = 0`, no `x_{i+1}` for `i = n`): the reflections of p. 15 with `λᵢ = −1`. -/
def ap (n : ℕ) (β : ℕ → R) (i : ℕ) (x : ℕ → R) : R :=
  (match i with | 0 => 0 | k + 1 => x k) - 2 * x i + if i < n then β i * x (i + 1) else 0

/-- The reflection `τᵢ = id + a'ᵢ ⊗ aᵢ` of `V`. -/
def tV (n : ℕ) (β : ℕ → R) (i : ℕ) (x : ℕ → R) : ℕ → R :=
  fun j => x j + if j = i then ap n β i x else 0

/-- The invariant form with the cross terms of pp. 44 and 60:
`f_V(Σ xᵢaᵢ) = Σ (β₀ ⋯ β_{i−1}) xᵢ² − Σ (β₀ ⋯ βᵢ) xᵢ x_{i+1}`. -/
def fV (n : ℕ) (β : ℕ → R) (x : ℕ → R) : R :=
  ∑ i ∈ range (n + 1), c β i * x i ^ 2 - ∑ i ∈ range n, c β (i + 1) * x i * x (i + 1)

/-- The form as written on p. 17, with `+` before the cross terms. -/
def fVplus (n : ℕ) (β : ℕ → R) (x : ℕ → R) : R :=
  ∑ i ∈ range (n + 1), c β i * x i ^ 2 + ∑ i ∈ range n, c β (i + 1) * x i * x (i + 1)

lemma c_succ (β : ℕ → R) (i : ℕ) : c β (i + 1) = c β i * β i := by
  simp [c, prod_range_succ]

/-- `f_V` is invariant under every reflection `τᵢ` (p. 17, with the sign of pp. 44 and 60). -/
@[montpellier "72, 17, 44, 60"]
theorem fV_invariant {n i : ℕ} (hi : i ≤ n) (β : ℕ → R) (x : ℕ → R) :
    fV n β (tV n β i x) = fV n β x := by
  set t := ap n β i x with ht
  have hsq : ∀ j, c β j * tV n β i x j ^ 2 =
      c β j * x j ^ 2 + if j = i then c β i * (2 * x i * t + t ^ 2) else 0 := by
    intro j
    simp only [tV, ← ht]
    split_ifs with h
    · subst h; ring
    · ring
  have hcr : ∀ j, c β (j + 1) * tV n β i x j * tV n β i x (j + 1) =
      (c β (j + 1) * x j * x (j + 1) + if j = i then c β (i + 1) * t * x (i + 1) else 0) +
        if j + 1 = i then c β i * x j * t else 0 := by
    intro j
    simp only [tV, ← ht]
    split_ifs <;> subst_vars <;> first | (exfalso; omega) | ring
  simp only [fV, hsq, hcr, sum_add_distrib, sum_ite_eq', mem_range]
  rcases i with _ | k
  · simp only [ht, ap, show (0 : ℕ) < n + 1 by omega, ite_true, c_succ]
    simp [c]
    split_ifs <;> ring
  · have hlast : ∑ j ∈ range n, (if j + 1 = k + 1 then c β (k + 1) * x j * t else 0) =
        c β (k + 1) * x k * t := by
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq']
      simp [show k < n by omega]
    rw [hlast]
    simp only [ht, ap, show k + 1 < n + 1 by omega, ite_true, c_succ]
    split_ifs <;> ring

/-- With the `+` of p. 17 the form is not invariant (`n = 1`, `β₀ = 1`, over `ℚ`): `τ₀`
sends `a₁` to `a₀ + a₁`, of value `3` against `1`. -/
@[montpellier "72, 17"]
theorem page17_fails : ¬ ∀ (i : ℕ) (x : ℕ → ℚ), i ≤ 1 →
    fVplus 1 (fun _ => 1) (tV 1 (fun _ => 1) i x) = fVplus 1 (fun _ => 1) x := by
  intro h
  have := h 0 (fun j => if j = 1 then 1 else 0) (by norm_num)
  norm_num [fVplus, tV, ap, c, sum_range_succ] at this

/-! ### Page 35 -/

/-- P. 35 writes `βᵢ = αᵢ + 2 = 2(2cos²θᵢ + 1) = 4cos 2θᵢ`: false (at `θ = 0`, `6 ≠ 4`). -/
@[montpellier "72, 35"]
theorem page35_fails : ¬ ∀ θ : ℝ, 2 * (2 * Real.cos θ ^ 2 + 1) = 4 * Real.cos (2 * θ) := by
  intro h
  have := h 0
  norm_num at this

/-- What p. 33 has, and p. 35 means: `4cos²θ − 2 = 2cos 2θ`. -/
@[montpellier "72, 33"]
theorem page35_corrected (θ : ℝ) : 4 * Real.cos θ ^ 2 - 2 = 2 * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]; ring

/-! ### The antipodism (pp. 22–23, 40–42) -/

/-- `n` even (`σ̃ = σ`): for `λ` and `σ` units, `u_λ` is orthogonal,
`λ(σ + λσ̃ρ̃) = 0`, iff `1 + λρ̃ = 0`, i.e. `λ = −1/ρ̃` (pp. 23 a), 40 1)). -/
@[montpellier "72, 22, 23, 40"]
theorem antipode_even {σ ρt l : R} (hσ : IsUnit σ) (hl : IsUnit l) :
    l * (σ + l * σ * ρt) = 0 ↔ 1 + l * ρt = 0 := by
  rw [show l * (σ + l * σ * ρt) = (l * σ) * (1 + l * ρt) by ring]
  exact (hl.mul hσ).mul_right_eq_zero

/-- `n` odd (`σ = 2σ̃`, `ρ̃ = ρ`): for `λ` and `σ̃` units, `λσ̃(2 + λρ) = 0` iff `λρ = −2`,
i.e. `λ = −2/ρ` (pp. 23 b), 41 β)). -/
@[montpellier "72, 22, 23, 41"]
theorem antipode_odd {σt ρ l : R} (hσ : IsUnit σt) (hl : IsUnit l) :
    l * (2 * σt + l * σt * ρ) = 0 ↔ l * ρ = -2 := by
  rw [show l * (2 * σt + l * σt * ρ) = (l * σt) * (2 + l * ρ) by ring,
    (hl.mul hσ).mul_right_eq_zero, add_comm, add_eq_zero_iff_eq_neg]

/-! ### Circumsphere and midsphere (pp. 74, 77) -/

/-- P. 77: `f_V(s̃₀) = −σ̃ρ̃/ρ² + σ/ρ = σ̃ρ̃/ρ²` (the value `λ` of p. 74), from `ρσ = 2ρ̃σ̃`. -/
@[montpellier "72, 74, 77"]
theorem circumsphere {K : Type*} [Field K] {ρ σ ρt σt : K} (hρ : ρ ≠ 0)
    (h : ρ * σ = 2 * ρt * σt) : -(σt * ρt) / ρ ^ 2 + σ / ρ = σt * ρt / ρ ^ 2 := by
  field_simp
  linear_combination h

/-- P. 77: `f_V(s'₀ + s'₁) = 4ρ̃σ̃ − ρ²`, `= 4ρ̃(σ̃ − ρ̃)` for `n` even (`ρ = 2ρ̃`). -/
@[montpellier "72, 77"]
theorem midsphere_even (ρt σt : R) : 4 * ρt * σt - (2 * ρt) ^ 2 = 4 * ρt * (σt - ρt) := by
  ring

/-- P. 77: `= ρ̃(4σ̃ − ρ̃)` for `n` odd (`ρ = ρ̃`). -/
@[montpellier "72, 77"]
theorem midsphere_odd (ρt σt : R) : 4 * ρt * σt - ρt ^ 2 = ρt * (4 * σt - ρt) := by
  ring

/-- The reading's check on the cube (`β = (2, 1)`): `σ̃ = 3`, `ρ = 2` (`ρ̃ = 1`), so the square
of the circumradius of the cube of edge `1` is `σ̃/4ρ̃ = 3/4`. -/
theorem cube_check : L 2 (sh (fun i => [(2 : ℚ), 1].getD i 0)) = 3 ∧
    L 3 (fun i => [(2 : ℚ), 1].getD i 0) = 2 := by
  constructor
  · rw [L_two]; norm_num [sh]
  · rw [L_three]; norm_num

/-! ### Stiefel-Whitney classes: the diagonalisations of pp. 108, 110 -/

/-- P. 108 (`n = 1`): `a₀` and `u = βa₀ + 2a₁` are orthogonal, `f(u) = β(4 − β)`:
`f_V(p a₀ + r u) = p² + β(4 − β) r²`. -/
@[montpellier "72, 108"]
theorem page108 (b p r : R) :
    fV 1 (fun _ => b) (fun j => if j = 0 then p + b * r else if j = 1 then 2 * r else 0) =
      p ^ 2 + b * (4 - b) * r ^ 2 := by
  simp [fV, c, sum_range_succ]
  ring

/-- P. 110 (`n = 2`), the computation « sans hypothèse parasite »: `a₀`, `a₂` and
`u = β₀a₀ + 2a₁ + a₂` are orthogonal, of values `1`, `β₀β₁`, `β₀ρ̃` with `ρ̃ = 4 − β₀ − β₁`. -/
@[montpellier "72, 110"]
theorem page110_diagonal (β : ℕ → R) (p q r : R) :
    fV 2 β (fun j => if j = 0 then p + β 0 * r else if j = 1 then 2 * r else
      if j = 2 then q + r else 0) =
      p ^ 2 + β 0 * β 1 * q ^ 2 + β 0 * (4 - β 0 - β 1) * r ^ 2 := by
  simp [fV, c, sum_range_succ, prod_range_succ]
  ring

/-- The arithmetic of the counterexample to the product formula of p. 109 (the reading's):
`n = 2`, `β = (−1, 1)` over `ℝ`. The classes `∂ρ̃ = ∂4`, `∂σ̃ = ∂3`, `∂β₁ = ∂1` of the formula
all vanish, so it predicts `w_*(f_V) = 1`; but `f_V(a₁) = −1`, and by `page110_diagonal`
`f_V ≃ ⟨1, −1, −4⟩` has two negative squares, so `w₂(f_V) = ∂(−1)² ≠ 0` (by hand: Mathlib has no
Stiefel-Whitney classes). -/
@[montpellier "72, 109"]
theorem page109_counterexample :
    0 < L 3 (fun i => [(-1 : ℝ), 1].getD i 0) / 2 ∧
    0 < L 2 (sh (fun i => [(-1 : ℝ), 1].getD i 0)) ∧
    fV 2 (fun i => [(-1 : ℝ), 1].getD i 0) (fun j => if j = 1 then 1 else 0) < 0 ∧
    (-1 : ℝ) * 1 < 0 ∧ (-1 : ℝ) * (4 - (-1) - 1) < 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [L_three]; norm_num
  · rw [L_two]; norm_num [sh]
  · norm_num [fV, c, sum_range_succ]

/-! ### Page 80 (c) -/

open Grothendieck.Folder72 in
/-- P. 80 (c) ends with « Il faut et s. que `βᵢ ≠ 0` (`0 < i < n − 1`), et que
(`β₀ = 0 ⇒ μ₀ = 0`), (`β_{n−1} = 0 ⇒ μₙ = 0`) » for `∅, X, {c}, C` to be the only invariant
subspaces. For `n = 2` this fails, under either reading of the bound (`0 < i` or `0 ≤ i`):
over `𝔽₂` with reflections (`μᵢ = −2 = 0`), `β = (1, 0)`, the line `Z'₁ = H₀ ∩ H₁` through `c`
is invariant and is none of the four. (For `n = 1` the condition is the right one.) -/
@[montpellier "72, 80"]
theorem page80c_fails :
    (∀ i < 2 - 1, (fun i => if i = 0 then (1 : ZMod 2) else 0) i ≠ 0) ∧
    ((fun i => if i = 0 then (1 : ZMod 2) else 0) (2 - 1) = 0 →
      (fun _ => (-2 : ZMod 2)) 2 = 0) ∧
    Invariant 2 (fun _ => (-2 : ZMod 2)) (fun i => if i = 0 then 1 else 0)
      (Zp 2 (fun _ => -2) (fun i => if i = 0 then 1 else 0) 1) ∧
    Zp 2 (fun _ => (-2 : ZMod 2)) (fun i => if i = 0 then 1 else 0) 1 ≠ ⊥ ∧
    Zp 2 (fun _ => (-2 : ZMod 2)) (fun i => if i = 0 then 1 else 0) 1 ≠ ⊤ ∧
    Zp 2 (fun _ => (-2 : ZMod 2)) (fun i => if i = 0 then 1 else 0) 1 ≠ Vh 2 ∧
    Zp 2 (fun _ => (-2 : ZMod 2)) (fun i => if i = 0 then 1 else 0) 1 ≠
      Submodule.span (ZMod 2) {ct 2 (fun _ => -2) (fun i => if i = 0 then 1 else 0)} := by
  set μ : ℕ → ZMod 2 := fun _ => -2 with hμ
  set β : ℕ → ZMod 2 := fun i => if i = 0 then 1 else 0 with hβ
  have hm2 : (-2 : ZMod 2) = 0 := by decide
  have mem : ∀ x : Fin 4 → ZMod 2, x 0 + x 2 = 0 → x 1 = 0 → x ∈ Zp 2 μ β 1 := by
    intro x h0 h1 k hk
    interval_cases k
    · rw [F_apply, co_of_lt (by omega), co_of_lt (by omega), co_of_lt (by omega)]
      simpa [hμ, hβ, hm2] using h0
    · rw [F_apply, co_of_lt (by omega), co_of_lt (by omega), co_of_lt (by omega)]
      simpa [hμ, hβ, hm2] using h1
  have hv : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ Zp 2 μ β 1 := mem _ (by decide) rfl
  have he3 : (![0, 0, 0, 1] : Fin 4 → ZMod 2) ∈ Zp 2 μ β 1 := mem _ (by decide) rfl
  refine ⟨fun i hi => ?_, fun _ => hm2, Zp_invariant (by omega) (by simp [hβ]),
    ?_, ?_, ?_, ?_⟩
  · interval_cases i; simp [hβ]
  · intro h
    rw [h, Submodule.mem_bot] at he3
    exact absurd (congrFun he3 3) (by decide)
  · intro h
    have : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ∈ Zp 2 μ β 1 := h ▸ Submodule.mem_top
    have h1 := this 1 le_rfl
    rw [F_apply, co_of_lt (by omega), co_of_lt (by omega), co_of_lt (by omega)] at h1
    exact absurd h1 (by simp [hμ, hβ, hm2])
  · intro h
    rw [h, Vh, LinearMap.mem_ker, co_zero_apply] at hv
    exact absurd hv (by decide)
  · intro h
    rw [h, Submodule.mem_span_singleton] at hv
    obtain ⟨a, ha⟩ := hv
    have h3 := congrArg (co 2 3) ha
    rw [map_smul, co_ct_top, co_of_lt (by omega)] at h3
    have ha0 : a = 0 := by simpa using h3
    have h0 := congrFun ha 0
    rw [ha0, zero_smul] at h0
    exact absurd h0 (by decide)

/-! ### Schläfli symbols (the reading's identification, not on the page) -/

/-- `βᵢ = 4cos²(π/pᵢ)` for the orders `3, 4, 5, 6` of `τᵢτᵢ₊₁`. -/
theorem beta_cos :
    4 * Real.cos (Real.pi / 3) ^ 2 = 1 ∧ 4 * Real.cos (Real.pi / 4) ^ 2 = 2 ∧
      4 * Real.cos (Real.pi / 5) ^ 2 = (3 + √5) / 2 ∧ 4 * Real.cos (Real.pi / 6) ^ 2 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.cos_pi_div_five, div_pow, add_sq, Real.sq_sqrt (by norm_num)]; ring
  · rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `n = 1`: for every regular `p`-gon, `ρ = 4 − β₀ = 4 sin²(π/p) > 0`. -/
theorem schlafli_polygon {p : ℕ} (hp : 3 ≤ p) :
    0 < L 2 (fun _ => 4 * Real.cos (Real.pi / p) ^ 2) := by
  rw [L_two, show (4 : ℝ) - 4 * Real.cos (Real.pi / p) ^ 2 = 4 * Real.sin (Real.pi / p) ^ 2 by
    rw [Real.sin_sq]; ring]
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < Real.pi / p := div_pos Real.pi_pos (by linarith)
  have h2 : Real.pi / p < Real.pi := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi h1 h2
  positivity

/-- `n = 2`: `ρ = L₃(β₀, β₁) > 0` for the five regular polyhedra `{3,3}`, `{4,3}`, `{3,4}`,
`{5,3}`, `{3,5}`, and `ρ = 0` for the three regular tilings of the plane `{4,4}`, `{3,6}`,
`{6,3}` (the centre goes to infinity). -/
theorem schlafli_three :
    L 3 (fun i => [(1 : ℝ), 1].getD i 0) = 4 ∧ L 3 (fun i => [(2 : ℝ), 1].getD i 0) = 2 ∧
    L 3 (fun i => [(1 : ℝ), 2].getD i 0) = 2 ∧
    L 3 (fun i => [(3 + √5) / 2, (1 : ℝ)].getD i 0) = 3 - √5 ∧ 0 < 3 - √5 ∧
    L 3 (fun i => [(1 : ℝ), (3 + √5) / 2].getD i 0) = 3 - √5 ∧
    L 3 (fun i => [(2 : ℝ), 2].getD i 0) = 0 ∧ L 3 (fun i => [(1 : ℝ), 3].getD i 0) = 0 ∧
    L 3 (fun i => [(3 : ℝ), 1].getD i 0) = 0 := by
  have h5 : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩ <;> rw [L_three] <;> norm_num <;> ring_nf

/-- `n = 3`: `ρ = L₄ > 0` for the regular polytopes `{3,3,3}`, `{4,3,3}`, `{3,4,3}`, `{5,3,3}`,
`= 0` for the cubic honeycomb `{4,3,4}`, `< 0` for the hyperbolic honeycomb `{3,5,3}`. -/
theorem schlafli_four :
    L 4 (fun i => [(1 : ℝ), 1, 1].getD i 0) = 5 ∧ L 4 (fun i => [(2 : ℝ), 1, 1].getD i 0) = 2 ∧
    L 4 (fun i => [(1 : ℝ), 2, 1].getD i 0) = 1 ∧ L 4 (fun i => [(2 : ℝ), 1, 2].getD i 0) = 0 ∧
    0 < L 4 (fun i => [(3 + √5) / 2, (1 : ℝ), 1].getD i 0) ∧
    L 4 (fun i => [(1 : ℝ), (3 + √5) / 2, 1].getD i 0) < 0 := by
  have h5 : 2 < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5' : √5 < 7 / 3 := by
    rw [show (7 / 3 : ℝ) = √(49 / 9) by
      rw [show (49 / 9 : ℝ) = (7 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [(L_four _).1] <;> norm_num <;> linarith

end Grothendieck.Folder72Continuants
