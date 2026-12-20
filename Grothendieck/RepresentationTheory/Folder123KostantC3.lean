/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantEigenFlags
public import Grothendieck.RepresentationTheory.Folder123KostantB3
import Grothendieck.Attr

/-!
# Folder 123: Kostant's question with both Borels varying, type `C₃`: a counterexample

The letter to Kostant of 22 October 1969 (folder 123, pp. 21–22) asks, for maximal tori `T, T'`
in apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, whether `B` and `B'` are in general position
« for some or for all » such quadruples. This file answers the « for all » question in type `C₃`:
no. The statement is `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeC3`, for
`G = Sp₆(ℂ)` (the group of `sympForm 3`), `T` the diagonal torus, `T'` the centraliser of
Kostant's cyclic element `E' = cyclicElementC 3 a`, the Borels through `T` the stabilisers of the
48 coordinate flags `F^π`, `π` in the Weyl group (the permutations commuting with `j ↦ 5 - j`), and
the Borels through `T'` the stabilisers of the `E'`-stable self-orthogonal complete flags `V`.

## Main results

* `not_kostantAllPairsOppositeTypeC3`: `¬ KostantAllPairsOppositeTypeC3`. The counterexample:
  `a = (1, 1, 1, 64)`, for which the eigenvalues of `E'` are `2ζ`, `ζ⁶ = 1`;
  `π = (0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 4, 4 ↦ 2, 5 ↦ 5)` (`piC3`), in the Weyl group;
  `V_k` spanned by the eigenvectors of `E'` for the eigenvalues `2, -1 + √-3, 1 + √-3,
  -1 - √-3, 1 - √-3, -2`, taken in this order (the columns of `PK`), a self-orthogonal flag;
  the vector `v = (-3 + √-3, -6 - 2√-3, 0, -24 + 8√-3, 48 + 16√-3, 0)` of `V₂`, nonzero, with
  `v₂ = v₅ = 0`: `V₂` meets `F^π₄ = {x | x_{π 4} = x_{π 5} = 0}`.

## Method

As in type `B₃` (`Grothendieck/RepresentationTheory/Folder123KostantB3.lean`, whose lemmas on the
flag of an ordered eigenbasis, `flagOf_selfOrth` and its companions, are used here): over `ℤ[√-3]`,
`decide +kernel` checks `QK PK = PK QK = 384`, `QK E' = diag(μ) QK`, that `PKᵀ J PK` is supported
exactly on the antidiagonal (`J` the matrix of `sympForm 3`), and the coordinates of `v` in the
eigenbasis; everything is transported to `ℂ` by `toC : ℤ[√-3] → ℂ`. The same failure occurs for
every `a` with nonzero entries (a diagonal symplectic change of coordinates and a scalar move `a` to
`(1, 1, 1, 64)` and fix the coordinate flags; not formalised, only the one `a` is needed for the
negation). Of the `48 × 48` pairs of a Weyl permutation and an `E'`-stable self-orthogonal flag, 672
triples `(π, V, k)` fail (checked outside Lean, not formalised), at the steps `k = 2, 3, 4`.

## Not formalised

That two Borel subgroups are in general position exactly when their flags are opposite, and that
the Borels through `T` and `T'` are the stabilisers of the coordinate flags `F^π` (`π` in the Weyl
group) and of the `E'`-stable self-orthogonal flags: these are used in the statement, not proved
(Mathlib has no Borel subgroups or Bruhat decomposition).

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* Alderliefste, hexagon:2612.01515v1, Theorem A (AI-produced, checked by no person)
-/

@[expose] public section

namespace Grothendieck.Folder123KostantC3

open Matrix Module OpenProblems.AbelianVarieties Grothendieck.Folder123KostantEigenFlags
open Grothendieck.Folder123KostantB3 (K toC toC_injective ne_zero_map flagOf mem_flagOf
  flagOf_mono flagOf_finrank flagOf_stable flagOf_selfOrth)

/-- Kostant's cyclic element `cyclicElementC 3 (1, 1, 1, 64)` over `ℤ[√-3]`:
`E₀₁ - E₄₅ + E₁₂ - E₃₄ + E₂₃ + 64 E₅₀`. -/
def EK : Matrix (Fin 6) (Fin 6) K :=
  !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
    ⟨64, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- The matrix of `sympForm 3` over `ℤ[√-3]`. -/
def JK : Matrix (Fin 6) (Fin 6) K :=
  !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- An eigenbasis of `EK`, in the order of the flag: the column `j` is an eigenvector for
`μK j`. -/
def PK : Matrix (Fin 6) (Fin 6) K :=
  !![⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩;
    ⟨4, 0⟩, ⟨-2, -2⟩, ⟨-2, 2⟩, ⟨-2, 2⟩, ⟨-2, -2⟩, ⟨4, 0⟩;
    ⟨8, 0⟩, ⟨8, 0⟩, ⟨-8, 0⟩, ⟨8, 0⟩, ⟨-8, 0⟩, ⟨-8, 0⟩;
    ⟨16, 0⟩, ⟨-8, 8⟩, ⟨-8, -8⟩, ⟨-8, -8⟩, ⟨-8, 8⟩, ⟨16, 0⟩;
    ⟨-32, 0⟩, ⟨16, 16⟩, ⟨-16, 16⟩, ⟨16, -16⟩, ⟨-16, -16⟩, ⟨32, 0⟩;
    ⟨64, 0⟩, ⟨64, 0⟩, ⟨64, 0⟩, ⟨64, 0⟩, ⟨64, 0⟩, ⟨64, 0⟩]

/-- `384` times the inverse of `PK`. -/
def QK : Matrix (Fin 6) (Fin 6) K :=
  !![⟨32, 0⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨-2, 0⟩, ⟨1, 0⟩;
    ⟨-16, -16⟩, ⟨-8, 8⟩, ⟨8, 0⟩, ⟨-2, -2⟩, ⟨1, -1⟩, ⟨1, 0⟩;
    ⟨16, -16⟩, ⟨-8, -8⟩, ⟨-8, 0⟩, ⟨-2, 2⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
    ⟨-16, 16⟩, ⟨-8, -8⟩, ⟨8, 0⟩, ⟨-2, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩;
    ⟨16, 16⟩, ⟨-8, 8⟩, ⟨-8, 0⟩, ⟨-2, -2⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
    ⟨-32, 0⟩, ⟨16, 0⟩, ⟨-8, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩]

/-- The eigenvalues `2, -1 + √-3, 1 + √-3, -1 - √-3, 1 - √-3, -2`. -/
def μK : Fin 6 → K := ![⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩]

theorem QK_mul_PK : QK * PK = diagonal fun _ => (⟨384, 0⟩ : K) := by decide +kernel

theorem PK_mul_QK : PK * QK = diagonal fun _ => (⟨384, 0⟩ : K) := by decide +kernel

theorem QK_mul_EK : QK * EK = diagonal μK * QK := by decide +kernel

theorem μK_injective : Function.Injective μK := by decide +kernel

/-- The Gram matrix of the eigenbasis is supported exactly on the antidiagonal: the flag of the
eigenbasis, in this order, is self-orthogonal. -/
theorem gramK : ∀ i j : Fin 6, (PKᵀ * JK * PK) i j = 0 ↔ (i : ℕ) + j + 1 ≠ 6 := by
  decide +kernel

/-- The vector of the counterexample, `P₁ - P₀`, in `V₂`. -/
def vK : Fin 6 → K := ![⟨-3, 1⟩, ⟨-6, -2⟩, ⟨0, 0⟩, ⟨-24, 8⟩, ⟨48, 16⟩, ⟨0, 0⟩]

theorem QK_vK : ∀ j : Fin 6, 2 ≤ (j : ℕ) → (QK *ᵥ vK) j = 0 := by decide +kernel

/-- The Weyl permutation of the counterexample: `0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 4, 4 ↦ 2, 5 ↦ 5`, the
signed permutation `ε₀ ↦ ε₀, ε₁ ↦ -ε₂, ε₂ ↦ ε₁` of the weights. -/
def piC3 : Equiv.Perm (Fin 6) where
  toFun := ![0, 3, 1, 4, 2, 5]
  invFun := ![0, 2, 4, 1, 3, 5]
  left_inv := by decide
  right_inv := by decide

theorem piC3_weyl : ∀ j, piC3 j.rev = (piC3 j).rev := by decide

theorem vK_piC3 : ∀ j : Fin 6, 4 ≤ (j : ℕ) → vK (piC3 j) = 0 := by decide

/-- The eigenbasis over `ℂ`. -/
noncomputable def Pc : Matrix (Fin 6) (Fin 6) ℂ := PK.map toC

/-- The inverse of the eigenbasis over `ℂ`. -/
noncomputable def Qc : Matrix (Fin 6) (Fin 6) ℂ := (384⁻¹ : ℂ) • QK.map toC

/-- The eigenvalues over `ℂ`. -/
noncomputable def μc : Fin 6 → ℂ := fun j => toC (μK j)

theorem EK_map : EK.map toC = cyclicElementC 3 ![1, 1, 1, 64] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EK, cyclicElementC, cyclicElement, coeffC, kostantCoeff, toC]

theorem JK_map : JK.map toC = sympForm 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JK, sympForm, toC]

theorem diag_map : (diagonal fun _ : Fin 6 => (⟨384, 0⟩ : K)).map toC = (384 : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij, toC]

theorem eigenData : EigenData (cyclicElementC 3 ![1, 1, 1, 64]) Pc Qc μc where
  QP := by
    rw [Qc, Pc, Matrix.smul_mul, ← Matrix.map_mul, QK_mul_PK, diag_map, smul_smul]
    norm_num
  PQ := by
    rw [Qc, Pc, Matrix.mul_smul, ← Matrix.map_mul, PK_mul_QK, diag_map, smul_smul]
    norm_num
  QE := by
    rw [Qc, ← EK_map, Matrix.smul_mul, ← Matrix.map_mul, QK_mul_EK, Matrix.map_mul,
      Matrix.mul_smul, Matrix.diagonal_map (map_zero _)]
    rfl
  inj := toC_injective.comp μK_injective

theorem gram : ∀ i j : Fin 6,
    (Pcᵀ * sympForm 3 * Pc) i j = 0 ↔ (i : ℕ) + j + 1 ≠ 6 := by
  intro i j
  rw [Pc, ← JK_map, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, map_apply,
    ← map_zero toC, toC_injective.eq_iff, gramK]

/-- The vector of the counterexample over `ℂ`. -/
noncomputable def vc : Fin 6 → ℂ := fun r => toC (vK r)

theorem vc_mem : vc ∈ flagOf Pc 2 := by
  rw [mem_flagOf eigenData]
  intro j hj
  have : Qc *ᵥ vc = (384⁻¹ : ℂ) • fun r => toC ((QK *ᵥ vK) r) := by
    rw [Qc, Matrix.smul_mulVec]
    congr 1
    funext r
    rw [RingHom.map_mulVec]
    rfl
  rw [this, Pi.smul_apply, QK_vK j hj, map_zero, smul_zero]

/-- **p:kostant in type `C₃`, both Borels varying, is false** (folder 123, pp. 21–22): for
`G = Sp₆(ℂ)`, `a = (1, 1, 1, 64)`, the Weyl permutation `piC3` and the self-orthogonal
`E'`-stable flag spanned by the columns of `Pc`, the plane `V₂` meets the coordinate subspace
`F^π₄ = {x | x₂ = x₅ = 0}` in the nonzero vector `vc`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeC3 : ¬ KostantAllPairsOppositeTypeC3 := by
  intro H
  have h0 := H ![1, 1, 1, 64] (by intro i; fin_cases i <;> norm_num) piC3 piC3_weyl (flagOf Pc)
    (flagOf_mono eigenData) (flagOf_finrank eigenData) (flagOf_stable eigenData)
    (flagOf_selfOrth eigenData _ gram) 2 vc vc_mem
    (fun j hj => by simp [vc, vK_piC3 j (by simpa using hj)])
  exact ne_zero_map (by decide : vK 0 ≠ 0) (congrFun h0 0)

end Grothendieck.Folder123KostantC3
