/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantEigenFlags
import Grothendieck.Attr

/-!
# Folder 123: Kostant's question with both Borels varying, type `B₃`: a counterexample

The letter to Kostant of 22 October 1969 (folder 123, pp. 21–22) asks, for maximal tori `T, T'`
in apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, whether `B` and `B'` are in general position
« for some or for all » such quadruples. This file answers the « for all » question in type `B₃`:
no. The statement is `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeB3`, for
`G = SO₇(ℂ)` (the group of `antidiagForm 7`), `T` the diagonal torus, `T'` the centraliser of
Kostant's cyclic element `E' = cyclicElementB 3 a`, the Borels through `T` the stabilisers of the
48 coordinate flags `F^π`, `π` in the Weyl group (the permutations commuting with `j ↦ 6 - j`), and
the Borels through `T'` the stabilisers of the `E'`-stable self-orthogonal complete flags `V`.

## Main results

* `not_kostantAllPairsOppositeTypeB3`: `¬ KostantAllPairsOppositeTypeB3`. The counterexample:
  `a = (1, 1, 1, 32)`, for which the eigenvalues of `E'` are `0` and `2ζ`, `ζ⁶ = 1`;
  `π = (0 ↦ 4, 1 ↦ 1, 2 ↦ 0, 3 ↦ 3, 4 ↦ 6, 5 ↦ 5, 6 ↦ 2)` (`piB3`), in the Weyl group;
  `V_k` spanned by the eigenvectors of `E'` for the eigenvalues `2, -1 + √-3, 1 + √-3, 0,
  -1 - √-3, 1 - √-3, -2`, taken in this order (the columns of `PK`), a self-orthogonal flag;
  the vector `v = (-3 - √-3, -4√-3, 0, -24 - 8√-3, 32√-3, 0, 96 + 32√-3)` of `V₂`, nonzero, with
  `v₂ = v₅ = 0`: `V₂` meets `F^π₅ = {x | x_{π 5} = x_{π 6} = 0}`.
* `flagOf_selfOrth` and its companions: the flag spanned by the columns of an explicit eigenbasis
  `P` is monotone, of the right dimensions, stable, and self-orthogonal for a form `F` as soon as
  `Pᵀ F P` is supported exactly on the antidiagonal. Used again in type `C₃`
  (`Grothendieck/RepresentationTheory/Folder123KostantC3.lean`).

## Method

A concrete computation, with no appeal to a general theory of reductive groups. Over `ℤ[√-3]`
(`Zsqrtd (-3)`, with decidable equality), `decide +kernel` checks `QK PK = PK QK = 384`,
`QK E' = diag(μ) QK`, that `PKᵀ J PK` is supported exactly on the antidiagonal (`J` the matrix
of `antidiagForm 7`), and the coordinates of `v` in the eigenbasis; everything is transported to
`ℂ` by the injective ring map `toC : ℤ[√-3] → ℂ`. The same failure occurs for every `a` with nonzero
entries (a diagonal change of coordinates and a scalar move `a` to `(1, 1, 1, 32)` and fix the
coordinate flags; not formalised, only the one `a` is needed for the negation). Of the `48 × 48`
pairs of a Weyl permutation and an `E'`-stable self-orthogonal flag, 960 triples `(π, V, k)` fail
(checked outside Lean, not formalised), at the steps `k = 2, 3, 4, 5`.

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

namespace Grothendieck.Folder123KostantB3

open Matrix Module OpenProblems.AbelianVarieties Grothendieck.Folder123KostantEigenFlags

/-! ### The flag of an ordered eigenbasis -/

section Flag

variable {N : ℕ} {E P Q : Matrix (Fin N) (Fin N) ℂ} {μ : Fin N → ℂ}

/-- The flag spanned by the columns of `P` in their order: `V_k = ⟨P_0, …, P_{k-1}⟩`. -/
noncomputable def flagOf (P : Matrix (Fin N) (Fin N) ℂ) (k : Fin (N + 1)) :
    Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ (Set.range fun j : Fin k => pcol P (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j))

theorem Q_mulVec_pcol (h : EigenData E P Q μ) (i j : Fin N) :
    (Q *ᵥ pcol P i) j = (1 : Matrix (Fin N) (Fin N) ℂ) j i := by
  rw [← h.QP]
  simp [mulVec, dotProduct, pcol, Matrix.mul_apply]

/-- **Membership in the flag**: `x ∈ V_k` exactly when the coordinates of `x` in the eigenbasis of
index `≥ k` vanish. -/
theorem mem_flagOf (h : EigenData E P Q μ) (k : Fin (N + 1)) (x : Fin N → ℂ) :
    x ∈ flagOf P k ↔ ∀ j : Fin N, (k : ℕ) ≤ j → (Q *ᵥ x) j = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro j hj
      rw [Q_mulVec_pcol h, Matrix.one_apply_ne]
      intro hji
      have : (j : ℕ) = i := by rw [hji]; simp
      omega
    | zero => intro j _; simp
    | add y z _ _ hy hz => intro j hj; rw [mulVec_add, Pi.add_apply, hy j hj, hz j hj, add_zero]
    | smul c y _ hy => intro j hj; rw [mulVec_smul, Pi.smul_apply, hy j hj, smul_zero]
  · intro hx
    rw [h.eq_sum x]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (k : ℕ) ≤ j
    · rw [hx j hj, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩)
      rfl

theorem flagOf_mono (h : EigenData E P Q μ) : Monotone (flagOf P) := by
  intro k l hkl x hx
  rw [mem_flagOf h] at hx ⊢
  exact fun j hj => hx j (le_trans (Fin.le_def.mp hkl) hj)

theorem flagOf_finrank (h : EigenData E P Q μ) (k : Fin (N + 1)) :
    finrank ℂ (flagOf P k) = k := by
  have li : LinearIndependent ℂ
      (fun j : Fin k => pcol P (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j)) :=
    h.linearIndependent.comp _ (Fin.castLE_injective _)
  rw [flagOf, finrank_span_eq_card li, Fintype.card_fin]

theorem flagOf_stable (h : EigenData E P Q μ) (k : Fin (N + 1)) :
    ∀ v ∈ flagOf P k, E *ᵥ v ∈ flagOf P k := by
  intro v hv
  rw [mem_flagOf h] at hv ⊢
  intro j hj
  rw [h.coord_mulVec, hv j hj, mul_zero]

theorem dotProduct_gram (P F : Matrix (Fin N) (Fin N) ℂ) (c d : Fin N → ℂ) :
    (P *ᵥ c) ⬝ᵥ (F *ᵥ (P *ᵥ d)) = c ⬝ᵥ ((Pᵀ * F * P) *ᵥ d) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, vecMul_transpose]

/-- The form in the eigenbasis, when `Pᵀ F P` is supported on the antidiagonal. -/
theorem form_eq (h : EigenData E P Q μ) (F : Matrix (Fin N) (Fin N) ℂ)
    (hG : ∀ i j : Fin N, (Pᵀ * F * P) i j = 0 ↔ (i : ℕ) + j + 1 ≠ N) (x y : Fin N → ℂ) :
    x ⬝ᵥ (F *ᵥ y) = ∑ i, (Q *ᵥ x) i * ((Pᵀ * F * P) i i.rev * (Q *ᵥ y) i.rev) := by
  have hx : x = P *ᵥ (Q *ᵥ x) := by rw [mulVec_mulVec, h.PQ, one_mulVec]
  have hy : y = P *ᵥ (Q *ᵥ y) := by rw [mulVec_mulVec, h.PQ, one_mulVec]
  conv_lhs => rw [hx, hy]
  rw [dotProduct_gram, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)
  rw [(hG i j).mpr ?_, zero_mul]
  intro hij
  apply hj
  ext
  rw [Fin.val_rev]
  omega

/-- **The flag of an ordered eigenbasis is self-orthogonal** when `Pᵀ F P` is supported exactly
on the antidiagonal: `V_{N-k} = V_k^⊥`. -/
theorem flagOf_selfOrth (h : EigenData E P Q μ) (F : Matrix (Fin N) (Fin N) ℂ)
    (hG : ∀ i j : Fin N, (Pᵀ * F * P) i j = 0 ↔ (i : ℕ) + j + 1 ≠ N) (k : Fin (N + 1)) :
    flagOf P k.rev = (Matrix.toBilin' F).orthogonal (flagOf P k) := by
  ext y
  rw [mem_flagOf h, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hy x hx
    rw [mem_flagOf h] at hx
    rw [Matrix.toBilin'_apply', form_eq h F hG]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : (k : ℕ) ≤ i
    · rw [hx i hi, zero_mul]
    · rw [hy i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega), mul_zero, mul_zero]
  · intro hy j hj
    have hmem : pcol P j.rev ∈ flagOf P k := by
      rw [mem_flagOf h]
      intro l hl
      rw [Q_mulVec_pcol h, Matrix.one_apply_ne]
      intro hlj
      rw [hlj, Fin.val_rev] at hl
      rw [Fin.val_rev] at hj
      omega
    have h0 := hy _ hmem
    rw [Matrix.toBilin'_apply', form_eq h F hG,
      Finset.sum_eq_single j.rev (fun i _ hi => by
        rw [Q_mulVec_pcol h, Matrix.one_apply_ne hi, zero_mul]) (by simp),
      Q_mulVec_pcol h, Matrix.one_apply_eq, one_mul, Fin.rev_rev] at h0
    have hne : (Pᵀ * F * P) j.rev j ≠ 0 := by
      rw [ne_eq, hG, not_not, Fin.val_rev]
      omega
    exact (mul_eq_zero.mp h0).resolve_left hne

end Flag

/-! ### The counterexample, `a = (1, 1, 1, 32)` -/

/-- The ring `ℤ[√-3]`, where the computations are made. -/
abbrev K := Zsqrtd (-3)

/-- The embedding `ℤ[√-3] → ℂ`, `√-3 ↦ i√3`. -/
noncomputable def toC : K →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt 3 : ℂ) * Complex.I, by
    have h : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination (Complex.I * Complex.I) * h + 3 * Complex.I_mul_I⟩

theorem toC_injective : Function.Injective toC :=
  Zsqrtd.lift_injective _ (fun n h => by nlinarith [mul_self_nonneg n])

theorem ne_zero_map {x : K} (hx : x ≠ 0) : toC x ≠ 0 := by
  rwa [ne_eq, ← map_zero toC, toC_injective.eq_iff]

/-- Kostant's cyclic element `cyclicElementB 3 (1, 1, 1, 32)` over `ℤ[√-3]`:
`E₀₁ - E₅₆ + E₁₂ - E₄₅ + E₂₃ - E₃₄ + 32 (E₅₀ - E₆₁)`. -/
def EK : Matrix (Fin 7) (Fin 7) K :=
  !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
    ⟨32, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
    ⟨0, 0⟩, ⟨-32, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- The matrix of `antidiagForm 7` over `ℤ[√-3]`. -/
def JK : Matrix (Fin 7) (Fin 7) K :=
  !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- An eigenbasis of `EK`, in the order of the flag: the column `j` is an eigenvector for
`μK j`. -/
def PK : Matrix (Fin 7) (Fin 7) K :=
  !![⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
    ⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩;
    ⟨-4, 0⟩, ⟨2, 2⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨2, -2⟩, ⟨2, 2⟩, ⟨-4, 0⟩;
    ⟨-8, 0⟩, ⟨-8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨-8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩;
    ⟨16, 0⟩, ⟨-8, 8⟩, ⟨-8, -8⟩, ⟨0, 0⟩, ⟨-8, -8⟩, ⟨-8, 8⟩, ⟨16, 0⟩;
    ⟨-32, 0⟩, ⟨16, 16⟩, ⟨-16, 16⟩, ⟨0, 0⟩, ⟨16, -16⟩, ⟨-16, -16⟩, ⟨32, 0⟩;
    ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩]

/-- `384` times the inverse of `PK`. -/
def QK : Matrix (Fin 7) (Fin 7) K :=
  !![⟨-32, 0⟩, ⟨-32, 0⟩, ⟨-16, 0⟩, ⟨-8, 0⟩, ⟨4, 0⟩, ⟨-2, 0⟩, ⟨1, 0⟩;
    ⟨-32, 0⟩, ⟨16, 16⟩, ⟨8, -8⟩, ⟨-8, 0⟩, ⟨-2, -2⟩, ⟨1, -1⟩, ⟨1, 0⟩;
    ⟨-32, 0⟩, ⟨-16, 16⟩, ⟨8, 8⟩, ⟨8, 0⟩, ⟨-2, 2⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
    ⟨192, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩;
    ⟨-32, 0⟩, ⟨16, -16⟩, ⟨8, 8⟩, ⟨-8, 0⟩, ⟨-2, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩;
    ⟨-32, 0⟩, ⟨-16, -16⟩, ⟨8, -8⟩, ⟨8, 0⟩, ⟨-2, -2⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
    ⟨-32, 0⟩, ⟨32, 0⟩, ⟨-16, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩]

/-- The eigenvalues `2, -1 + √-3, 1 + √-3, 0, -1 - √-3, 1 - √-3, -2`. -/
def μK : Fin 7 → K := ![⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩]

theorem QK_mul_PK : QK * PK = diagonal fun _ => (⟨384, 0⟩ : K) := by decide +kernel

theorem PK_mul_QK : PK * QK = diagonal fun _ => (⟨384, 0⟩ : K) := by decide +kernel

theorem QK_mul_EK : QK * EK = diagonal μK * QK := by decide +kernel

theorem μK_injective : Function.Injective μK := by decide +kernel

/-- The Gram matrix of the eigenbasis is supported exactly on the antidiagonal: the flag of the
eigenbasis, in this order, is self-orthogonal. -/
theorem gramK : ∀ i j : Fin 7, (PKᵀ * JK * PK) i j = 0 ↔ (i : ℕ) + j + 1 ≠ 7 := by
  decide +kernel

/-- The vector of the counterexample, `(1 + √-3) P₀ + 2 P₁`, in `V₂`. -/
def vK : Fin 7 → K := ![⟨-3, -1⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨-24, -8⟩, ⟨0, 32⟩, ⟨0, 0⟩, ⟨96, 32⟩]

theorem QK_vK : ∀ j : Fin 7, 2 ≤ (j : ℕ) → (QK *ᵥ vK) j = 0 := by decide +kernel

/-- The Weyl permutation of the counterexample: `0 ↦ 4, 1 ↦ 1, 2 ↦ 0, 3 ↦ 3, 4 ↦ 6, 5 ↦ 5,
6 ↦ 2`, the signed permutation `ε₀ ↦ -ε₂, ε₁ ↦ ε₁, ε₂ ↦ ε₀` of the weights. -/
def piB3 : Equiv.Perm (Fin 7) where
  toFun := ![4, 1, 0, 3, 6, 5, 2]
  invFun := ![2, 1, 6, 3, 0, 5, 4]
  left_inv := by decide
  right_inv := by decide

theorem piB3_weyl : ∀ j, piB3 j.rev = (piB3 j).rev := by decide

theorem vK_piB3 : ∀ j : Fin 7, 5 ≤ (j : ℕ) → vK (piB3 j) = 0 := by decide

/-- The eigenbasis over `ℂ`. -/
noncomputable def Pc : Matrix (Fin 7) (Fin 7) ℂ := PK.map toC

/-- The inverse of the eigenbasis over `ℂ`. -/
noncomputable def Qc : Matrix (Fin 7) (Fin 7) ℂ := (384⁻¹ : ℂ) • QK.map toC

/-- The eigenvalues over `ℂ`. -/
noncomputable def μc : Fin 7 → ℂ := fun j => toC (μK j)

theorem EK_map : EK.map toC = cyclicElementB 3 ![1, 1, 1, 32] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [EK, cyclicElementB, kostantCoeff, toC]

theorem JK_map : JK.map toC = antidiagForm (2 * 3 + 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JK, antidiagForm, toC]

theorem diag_map : (diagonal fun _ : Fin 7 => (⟨384, 0⟩ : K)).map toC = (384 : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij, toC]

theorem eigenData : EigenData (cyclicElementB 3 ![1, 1, 1, 32]) Pc Qc μc where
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

theorem gram : ∀ i j : Fin 7,
    (Pcᵀ * antidiagForm (2 * 3 + 1) * Pc) i j = 0 ↔ (i : ℕ) + j + 1 ≠ 7 := by
  intro i j
  rw [Pc, ← JK_map, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, map_apply,
    ← map_zero toC, toC_injective.eq_iff, gramK]

/-- The vector of the counterexample over `ℂ`. -/
noncomputable def vc : Fin 7 → ℂ := fun r => toC (vK r)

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

/-- **p:kostant in type `B₃`, both Borels varying, is false** (folder 123, pp. 21–22): for
`G = SO₇(ℂ)`, `a = (1, 1, 1, 32)`, the Weyl permutation `piB3` and the self-orthogonal
`E'`-stable flag spanned by the columns of `Pc`, the plane `V₂` meets the coordinate subspace
`F^π₅ = {x | x₂ = x₅ = 0}` in the nonzero vector `vc`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeB3 : ¬ KostantAllPairsOppositeTypeB3 := by
  intro H
  have h0 := H ![1, 1, 1, 32] (by intro i; fin_cases i <;> norm_num) piB3 piB3_weyl (flagOf Pc)
    (flagOf_mono eigenData) (flagOf_finrank eigenData) (flagOf_stable eigenData)
    (flagOf_selfOrth eigenData _ gram) 2 vc vc_mem
    (fun j hj => by simp [vc, vK_piB3 j (by simpa using hj)])
  exact ne_zero_map (by decide : vK 6 ≠ 0) (congrFun h0 6)

end Grothendieck.Folder123KostantB3
