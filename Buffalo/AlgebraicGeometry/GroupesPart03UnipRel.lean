/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipCore
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import LeanPool.UnipotentGroups.Relation

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, the additive relations

Let `j : B → A` be an injective morphism of commutative Hopf algebras over an algebraically closed
field `k`, and let `c` be an element of `A` with `Δc - c ⊗ 1 - 1 ⊗ c` in `B ⊗ B`. This file proves
the following two points of the plan given in `GroupesPart03UnipCore.lean`.

* `mem_range_of_mul`: if `v c = w` with `v ≠ 0` and `w` in `B`, then `c` is in `B`. The ideal of
  the `v` in `B` with `v c ∈ B` is stable under the translations by the points of `Spec A`, which
  are dense in `Spec B`; so its set of zeros is empty.
* `exists_additive_relation`: in characteristic `p`, if `c` is algebraic over `B`, there is a
  relation `c ^ (p ^ m) + ∑_(i < m) γ_i c ^ (p ^ i) ∈ B` with `γ_i` in `k`.
* `mem_range_of_isAlgebraic`: in characteristic zero, if `c` is algebraic over `B`, it is in `B`.

The proofs are in lean-pool, project `UnipotentGroups`, to which they were contributed from this
repository; this file keeps the names used here.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

/-- The evaluation of the second factor at a point. -/
@[reducible] alias evR := LeanPool.UnipotentGroups.evR

/-- The evaluation of the first factor at a point. -/
@[reducible] alias evL := LeanPool.UnipotentGroups.evL

alias evR_tmul := LeanPool.UnipotentGroups.evR_tmul

alias evL_tmul := LeanPool.UnipotentGroups.evL_tmul

alias apply_evR := LeanPool.UnipotentGroups.apply_evR

/-- The morphism `B ⊗ B → A ⊗ A`. -/
@[reducible] alias sq := LeanPool.UnipotentGroups.sq

alias sq_tmul := LeanPool.UnipotentGroups.sq_tmul

alias sq_comul := LeanPool.UnipotentGroups.sq_comul

alias evR_sq := LeanPool.UnipotentGroups.evR_sq

alias evL_comul_injective := LeanPool.UnipotentGroups.evL_comul_injective

/-- The elements of `A` which are quotients of elements of `B`, and additive modulo `B ⊗ B`, are
in `B`. -/
alias mem_range_of_mul := LeanPool.UnipotentGroups.mem_range_of_mul

alias sq_injective := LeanPool.UnipotentGroups.sq_injective

/-- The translation of `B` by a point of `Spec A`. -/
@[reducible] alias transl := LeanPool.UnipotentGroups.transl

alias apply_transl := LeanPool.UnipotentGroups.apply_transl

/-- The translation of an additive element. -/
alias transl_defect := LeanPool.UnipotentGroups.transl_defect

/-- The powers of an algebraic element are dependent. -/
alias exists_relation := LeanPool.UnipotentGroups.exists_relation

/-- **The additive relation**: in characteristic `p`, an element of `A` which is additive modulo
`B ⊗ B` and algebraic over `B` satisfies an additive relation with constant coefficients. -/
alias exists_additive_relation := LeanPool.UnipotentGroups.exists_additive_relation

/-- The first two coefficients of `F(X + r)`. -/
alias taylor_coeff_top := LeanPool.UnipotentGroups.taylor_coeff_top

/-- **The characteristic zero case**: an element of `A` which is additive modulo `B ⊗ B` and
algebraic over `B` is in `B`. -/
alias mem_range_of_isAlgebraic := LeanPool.UnipotentGroups.mem_range_of_isAlgebraic

end Buffalo.Groupes.Part03.UnipCore
