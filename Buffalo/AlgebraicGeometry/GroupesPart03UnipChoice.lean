/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipPoly
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.FieldTheory.AlgebraicClosure
public import LeanPool.UnipotentGroups.Saturated

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, the saturated Hopf subalgebras

Let `j : B → A` be an injective morphism of commutative Hopf algebras over an algebraically closed
field, `A` being a domain of finite type. The Hopf algebra `B` is *saturated* in `A` if every `c`
in `A` algebraic over `B`, with `Δc - c ⊗ 1 - 1 ⊗ c` in `B ⊗ B`, is in `B`. For the groups, it
means that the kernel of `Spec A → Spec B` has no nontrivial finite quotient of additive type.

* `exists_common`: the Euclidean algorithm for the additive polynomials. If `a` and `c` are related
  by an additive relation modulo a saturated `B`, they are additive polynomials in a same `g`,
  modulo `B`.
* `exists_saturated_step`: if `B` is saturated and `a ∉ B` has `Δa - a ⊗ 1 - 1 ⊗ a` in `B ⊗ B`,
  there is such an element `a'` with `B[a']` saturated.

The proofs are in lean-pool, project `UnipotentGroups`, to which they were contributed from this
repository; this file keeps the names used here.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

open TensorProduct Coalgebra Polynomial

universe u

-- `B[X]` has here the structure of `polyHopf`, and not the one of a monoid algebra

attribute [-instance] AddMonoidAlgebra.instCoalgebra AddMonoidAlgebra.instBialgebra
  AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instHopfAlgebra

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (j : B →ₐc[k] A)

/-- The elements of `A` which are additive modulo `B ⊗ B`. -/
@[reducible] alias addMod := LeanPool.UnipotentGroups.addMod

alias mem_addMod := LeanPool.UnipotentGroups.mem_addMod

/-- The saturated Hopf subalgebras. -/
@[reducible] alias Saturated := LeanPool.UnipotentGroups.Saturated

variable (p : ℕ)

/-- The elements `b + ∑ γ_i g ^ (p ^ i)`, with `b` in `B` and `γ_i` in `k`. -/
@[reducible] alias additiveSpan := LeanPool.UnipotentGroups.additiveSpan

variable {j p}

alias mem_additiveSpan := LeanPool.UnipotentGroups.mem_additiveSpan

alias range_le_additiveSpan := LeanPool.UnipotentGroups.range_le_additiveSpan

alias self_mem_additiveSpan := LeanPool.UnipotentGroups.self_mem_additiveSpan

alias additiveSpan_le_evX := LeanPool.UnipotentGroups.additiveSpan_le_evX

variable [Fact p.Prime] [CharP k p]

alias additiveSpan_pow := LeanPool.UnipotentGroups.additiveSpan_pow

alias addMod_pow := LeanPool.UnipotentGroups.addMod_pow

omit [CharP k p] in
/-- A saturated `B` has no additive torsion. -/
theorem Saturated.mem_of_sum [Nontrivial B] (hs : Saturated j) {c : A} (hc : c ∈ addMod j) {m : ℕ}
    {γ : ℕ → k} (hγ : ∃ i < m, γ i ≠ 0) {b : B}
    (h : ∑ i ∈ Finset.range m, γ i • c ^ p ^ i = j b) : ∃ b, j b = c :=
  LeanPool.UnipotentGroups.Saturated.mem_of_sum hs hc hγ h

/-- **The Euclidean algorithm** for the additive polynomials modulo a saturated Hopf subalgebra. -/
alias exists_common := LeanPool.UnipotentGroups.exists_common

omit [Fact p.Prime] [CharP k p] in
theorem Saturated.evX_injective (hs : Saturated j) {a : A} (ha : a ∈ addMod j)
    (ha' : ∀ b, j b ≠ a) : Function.Injective (evX j a) :=
  LeanPool.UnipotentGroups.Saturated.evX_injective hs ha ha'

section Poly

variable [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

alias instFiniteTypePolynomial_buffalo := LeanPool.UnipotentGroups.instFiniteTypePolynomial_leanPool

variable {a : A} {s : B ⊗[k] B} (has : defect (Bialgebra.comulAlgHom k A) a = sq j s)
  (hinj : Function.Injective (evX j a))

include has hinj

/-- The elements additive modulo `B ⊗ B` which are quotients of elements of `B[a]` are in
`B[a]`. -/
alias exists_evX_of_mul := LeanPool.UnipotentGroups.exists_evX_of_mul

/-- An element additive modulo `B ⊗ B` and algebraic over `B[a]` has an additive polynomial in
the additive span of `a`. -/
theorem exists_additive_relation_poly [IsDomain (B ⊗[k] B)] [Nontrivial B] {c : A}
    (hc : c ∈ addMod j) {Q : B[X][X]} (hQ : Q ≠ 0)
    (h : Q.eval₂ (evX j a : B[X] →+* A) c = 0) : ∃ (m : ℕ) (γ : ℕ → k),
      c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i ∈ additiveSpan j p a :=
  LeanPool.UnipotentGroups.exists_additive_relation_poly has hinj hc hQ h

/-- If the elements additive modulo `B ⊗ B` which are algebraic over `B[a]` are in `B[a]`, then
`B[a]` is saturated: the characteristic `p` case. -/
alias saturated_poly_of_charP := LeanPool.UnipotentGroups.saturated_poly_of_charP

end Poly

/-- In characteristic zero, all the Hopf subalgebras are saturated. -/
alias saturated_of_charZero := LeanPool.UnipotentGroups.saturated_of_charZero

section Fields

variable (F : Type u) [Field F] [Algebra A F] [Algebra k F]

/-- The subfield generated by `B` and an element `a₀`. -/
@[reducible] alias baseField := LeanPool.UnipotentGroups.baseField

/-- The subfield generated by `B`, `a₀` and `a`. -/
@[reducible] alias stepField := LeanPool.UnipotentGroups.stepField

alias evX_mem_stepField := LeanPool.UnipotentGroups.evX_mem_stepField

/-- The elements of the subfield are quotients of elements of `B[a]`. -/
alias exists_of_mem_stepField := LeanPool.UnipotentGroups.exists_of_mem_stepField

/-- The element `a` is algebraic over the subfield generated by `B` and `a₀`. -/
alias stepField_le := LeanPool.UnipotentGroups.stepField_le

end Fields

/-- **The choice of the coordinate** in characteristic `p`. -/
alias exists_good := LeanPool.UnipotentGroups.exists_good

/-- **The step of the construction**: if `B` is saturated in `A` and is not additively closed in
`A`, there is an element `a`, additive modulo `B ⊗ B`, transcendental over `B`, with `B[a]`
saturated. -/
alias exists_saturated_step := LeanPool.UnipotentGroups.exists_saturated_step

end Buffalo.Groupes.Part03.UnipCore
