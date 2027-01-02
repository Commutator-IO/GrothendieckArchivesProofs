/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipRel
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.Basic
public import LeanPool.UnipotentGroups.PolynomialHopf

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, the Hopf algebras `B[a]`

Let `j : B → A` be an injective morphism of commutative Hopf algebras over a field, and let `a` in
`A` be transcendental over `B`, with `Δa - a ⊗ 1 - 1 ⊗ a` in `B ⊗ B`. Then `B[a]`, which is a ring
of polynomials over `B`, is a Hopf subalgebra of `A`.

* `hopfOfInjective`: the structure of Hopf algebra on an algebra `R` with an injective morphism to
  `A`, whose image is stable under the comultiplication and the antipode.
* `polyHopf`, `polyHom`: the case of `B[X]`, with `X` sent to `a`.

The proofs are in lean-pool, project `UnipotentGroups`, to which they were contributed from this
repository; this file keeps the names used here.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

-- `B[X]` has here the structure of `polyHopf`, and not the one of a monoid algebra

attribute [-instance] AddMonoidAlgebra.instCoalgebra AddMonoidAlgebra.instBialgebra
  AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instHopfAlgebra

alias map_injective := LeanPool.UnipotentGroups.map_injective

/-- The factorization of a morphism of algebras through an injective one. -/
@[reducible] alias factor := LeanPool.UnipotentGroups.factor

alias apply_factor := LeanPool.UnipotentGroups.apply_factor

/-- The comultiplication of `R`. -/
@[reducible] alias comulOfInjective := LeanPool.UnipotentGroups.comulOfInjective

alias map_comulOfInjective := LeanPool.UnipotentGroups.map_comulOfInjective

alias map_comp_comulOfInjective := LeanPool.UnipotentGroups.map_comp_comulOfInjective

/-- The structure of bialgebra on `R`. -/
@[reducible] alias bialgebraOfInjective := LeanPool.UnipotentGroups.bialgebraOfInjective

alias lift_antipode_left := LeanPool.UnipotentGroups.lift_antipode_left

alias lift_antipode_right := LeanPool.UnipotentGroups.lift_antipode_right

/-- The antipode of `R`. -/
@[reducible] alias antipodeOfInjective := LeanPool.UnipotentGroups.antipodeOfInjective

alias apply_antipodeOfInjective := LeanPool.UnipotentGroups.apply_antipodeOfInjective

/-- The structure of Hopf algebra on `R`. -/
@[reducible] alias hopfOfInjective := LeanPool.UnipotentGroups.hopfOfInjective

/-- The morphism `B[X] → A` which sends `X` to `a`. -/
@[reducible] alias evX := LeanPool.UnipotentGroups.evX

alias evX_C := LeanPool.UnipotentGroups.evX_C

alias evX_X := LeanPool.UnipotentGroups.evX_X

alias evX_eq_eval₂ := LeanPool.UnipotentGroups.evX_eq_eval₂

alias map_evX_incl := LeanPool.UnipotentGroups.map_evX_incl

alias comul_evX_mem := LeanPool.UnipotentGroups.comul_evX_mem

alias antipode_evX_mem := LeanPool.UnipotentGroups.antipode_evX_mem

/-- The structure of Hopf algebra on `B[X]`, seen as the subalgebra `B[a]` of `A`. -/
@[reducible] alias polyHopf := LeanPool.UnipotentGroups.polyHopf

/-- The morphism of Hopf algebras `B[X] → A`. -/
@[reducible] alias polyHom := LeanPool.UnipotentGroups.polyHom

alias polyHom_apply := LeanPool.UnipotentGroups.polyHom_apply

alias comul_poly_C := LeanPool.UnipotentGroups.comul_poly_C

alias comul_poly_X := LeanPool.UnipotentGroups.comul_poly_X

/-- The morphism of Hopf algebras `B → B[X]`. -/
@[reducible] alias polyIncl := LeanPool.UnipotentGroups.polyIncl

end Buffalo.Groupes.Part03.UnipCore
