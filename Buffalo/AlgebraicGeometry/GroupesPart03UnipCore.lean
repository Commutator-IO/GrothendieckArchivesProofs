/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.FieldTheory.Perfect
public import LeanPool.UnipotentGroups.Defect

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, choice of the coordinates

This file contains the main step of the proof that a smooth connected unipotent group over an
algebraically closed field is a successive extension of groups `𝔾_a` (entry `3ULFIl_2Wis-25487` of
`docs/buffalo-groupes/index.tex`, session of 11 July 1973).

## The plan of the proof

Let `A` be the Hopf algebra of a smooth connected unipotent group `G` over `k`, which is a domain,
and write `∂x = Δx - x ⊗ 1 - 1 ⊗ x`. One builds Hopf subalgebras `k = B_0 ⊂ B_1 ⊂ ⋯` of `A` with
`B_(i+1) = B_i[a_i]`, where `a_i` is transcendental over `B_i` and `∂a_i ∈ B_i ⊗ B_i`; then
`Spec B_(i+1) → Spec B_i` is a quotient with kernel `𝔾_a`. The length is bounded by the dimension
of `G`, and one needs `B_n = A` at the end. This is false for an arbitrary choice of the `a_i`: the
kernel of `G → Spec B_i` has to be smooth and connected. In terms of algebras, `B = B_i` has to be
*saturated*: an element `c` of `A` with `∂c ∈ B ⊗ B` which is algebraic over `B` is in `B`.

* As `G` is unipotent, if `B ≠ A` there is `a ∈ A` not in `B` with `∂a ∈ B ⊗ B`. If `B` is
  saturated, `a` is transcendental over `B`.
* An element `c` with `∂c ∈ B ⊗ B` which is algebraic over `B` satisfies a relation
  `c ^ (p ^ m) + ∑_(i < m) γ_i c ^ (p ^ i) ∈ B` with `γ_i ∈ k`.
* Let `M` be the set of the `c ∈ A` with `∂c ∈ B ⊗ B`. One chooses `a` in `M` such that every
  `c ∈ M` with `∑ γ_i c ^ (p ^ i) ∈ B + ∑ k a ^ (p ^ j)` is itself in `B + ∑ k a ^ (p ^ j)`. The
  Euclidean algorithm for additive polynomials reduces this to a maximal degree, which exists as
  `A` is of finite type.
* Then `B[a]` is saturated. This is the theorem of this file: if `∂c = φ` has coefficients in
  `B[a]` and `∑ γ_i c ^ (p ^ i) = b ∈ B[a]`, there is `g ∈ B[a]` with `∂(c - g) ∈ B ⊗ B`. Indeed
  `∂b = ∑ γ_i φ ^ (p ^ i)`. Let `β a ^ e` be the leading term of `b`. Comparing the terms of highest
  degree in the two variables `a ⊗ 1` and `1 ⊗ a`, either `Δβ (X + Y) ^ e = (β ⊗ 1) X ^ e +
  (1 ⊗ β) Y ^ e`, and then `β` is constant and `e` is a power of `p`, or the left hand side is a
  `p ^ m`-th power, and then so are `β` and `a ^ e`. In both cases `β a ^ e = g ^ (p ^ m)` with `g`
  in `B[a]`, unless `φ ∈ B ⊗ B` already, and one replaces `c` by `c - g`, which lowers `e`.

## Main results

* `UnipCore.exists_sub_defect_mem`: the last point.
* `UnipCore.mem_additive_of_defect_mem`: the elements `b` of `B[a]` with `∂b ∈ B ⊗ B` are the
  `β + ∑ γ_i a ^ (p ^ i)`, with `β` in `B` and `γ_i` in `k`.

The proofs are in lean-pool, project `UnipotentGroups`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

open TensorProduct Coalgebra Polynomial

universe u

section Defect

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- The defect of additivity `Δx - x ⊗ 1 - 1 ⊗ x`, for a morphism of algebras `Δ`. -/
@[reducible] alias defect := LeanPool.UnipotentGroups.defect

alias defect_apply := LeanPool.UnipotentGroups.defect_apply

alias defect_pow := LeanPool.UnipotentGroups.defect_pow

/-- The additive relations are transported to the defects. -/
alias defect_sum := LeanPool.UnipotentGroups.defect_sum

end Defect

section Degree

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- The inclusion of `B ⊗ B` in `B[X] ⊗ B[X]`. -/
@[reducible] alias incl := LeanPool.UnipotentGroups.incl

alias incl_tmul := LeanPool.UnipotentGroups.incl_tmul

/-- `B[X] ⊗ B[X]` as an algebra of polynomials in two variables over `B ⊗ B`: the first variable
is the inner one. -/
@[reducible] alias bivar := LeanPool.UnipotentGroups.bivar

/-- The inverse of `bivar`. -/
@[reducible] alias bivarInv := LeanPool.UnipotentGroups.bivarInv

variable {B}

alias bivar_C_left := LeanPool.UnipotentGroups.bivar_C_left

alias bivar_C_right := LeanPool.UnipotentGroups.bivar_C_right

alias bivar_X_left := LeanPool.UnipotentGroups.bivar_X_left

alias bivar_X_right := LeanPool.UnipotentGroups.bivar_X_right

alias bivar_incl := LeanPool.UnipotentGroups.bivar_incl

alias bivarInv_C_C := LeanPool.UnipotentGroups.bivarInv_C_C

alias bivarInv_C_X := LeanPool.UnipotentGroups.bivarInv_C_X

alias bivarInv_X := LeanPool.UnipotentGroups.bivarInv_X

alias polyAlgHom_ext := LeanPool.UnipotentGroups.polyAlgHom_ext

alias bivarInv_bivar := LeanPool.UnipotentGroups.bivarInv_bivar

/-- If `B ⊗ B` is a domain, so is `B[X] ⊗ B[X]`. -/
alias isDomain_poly := LeanPool.UnipotentGroups.isDomain_poly

/-- `B[X] ⊗ B[X]` as an algebra of polynomials in a variable `Z` which counts the total degree:
the first variable is sent to `X Z`, the second one to `Z`. -/
@[reducible] alias tot := LeanPool.UnipotentGroups.tot

alias tot_X_left := LeanPool.UnipotentGroups.tot_X_left

alias tot_X_right := LeanPool.UnipotentGroups.tot_X_right

alias tot_incl := LeanPool.UnipotentGroups.tot_incl

alias coeff_tot := LeanPool.UnipotentGroups.coeff_tot

/-- An element of total degree zero comes from `B ⊗ B`. -/
alias mem_range_of_natDegree_tot := LeanPool.UnipotentGroups.mem_range_of_natDegree_tot

end Degree

section Leading

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

/-- The top coefficient of the total degree of `f b`, for a morphism `f` with `f(X)` of degree
one. -/
alias tot_algHom := LeanPool.UnipotentGroups.tot_algHom

variable {Δ : B[X] →ₐ[k] B[X] ⊗[k] B[X]} {δ : B →ₐ[k] B ⊗[k] B} {s : B ⊗[k] B}

/-- The top coefficient of the total degree of the defect of additivity. -/
alias tot_defect := LeanPool.UnipotentGroups.tot_defect

variable (p : ℕ) [Fact p.Prime]

/-- The additive powers in characteristic `p`. -/
theorem exists_eq_pow_of_add_pow {R : Type*} [CommRing R] [Nontrivial R] [CharP R p] {e : ℕ}
    (he : e ≠ 0) (h : (X + 1 : R[X]) ^ e = X ^ e + 1) : ∃ r, e = p ^ r :=
  LeanPool.UnipotentGroups.exists_eq_pow_of_add_pow p he h

variable [CharP k p]

/-- The evaluation at `-1` of the top coefficient. -/
alias eval_lead := LeanPool.UnipotentGroups.eval_lead

/-- If the top coefficient vanishes, the leading coefficient is constant and the degree is a power
of `p`. -/
theorem lead_eq_zero [Nontrivial B] (ε : B →ₐ[k] k) {β : B} (hβ : β ≠ 0) {e : ℕ} (he : e ≠ 0)
    (h : C (δ β) * (X + 1) ^ e - C (β ⊗ₜ 1) * X ^ e - C (1 ⊗ₜ β) = 0) :
    (∃ c : k, β = algebraMap k B c) ∧ ∃ r, e = p ^ r :=
  LeanPool.UnipotentGroups.lead_eq_zero p ε hβ he h

/-- The leading term is a `p ^ m`-th power. -/
alias exists_root_lead := LeanPool.UnipotentGroups.exists_root_lead

alias natDegree_sum_lt := LeanPool.UnipotentGroups.natDegree_sum_lt

/-- **The main step**: over a perfect field `k` of characteristic `p`, let `B[X]` have a
comultiplication `Δ` with `ΔX - X ⊗ 1 - 1 ⊗ X` in `B ⊗ B`. If `φ` in `B[X] ⊗ B[X]` satisfies
`φ ^ (p ^ m) + ∑ γ_i φ ^ (p ^ i) = Δb - b ⊗ 1 - 1 ⊗ b`, then `φ` is, modulo `B ⊗ B`, the defect of
additivity of an element of `B[X]`. -/
alias exists_sub_defect_mem := LeanPool.UnipotentGroups.exists_sub_defect_mem

/-- **The additive elements**: the elements of `B[X]` with defect of additivity in `B ⊗ B` are the
sums of an element of `B` and of an additive polynomial in `X`. -/
theorem mem_additive_of_defect_mem [Nontrivial B] (ε : B →ₐ[k] k)
    (hC : ∀ x, Δ (C x) = incl k B (δ x)) (hX : Δ X = X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s) (n : ℕ)
    (b : B[X]) (hb : b.natDegree ≤ n) (h : defect Δ b ∈ (incl k B).range) :
    b ∈ LinearMap.range (CAlgHom : B →ₐ[k] B[X]).toLinearMap ⊔
      Submodule.span k (Set.range fun i : ℕ ↦ (X : B[X]) ^ p ^ i) :=
  LeanPool.UnipotentGroups.mem_additive_of_defect_mem p ε hC hX n b hb h

end Leading

end Buffalo.Groupes.Part03.UnipCore
