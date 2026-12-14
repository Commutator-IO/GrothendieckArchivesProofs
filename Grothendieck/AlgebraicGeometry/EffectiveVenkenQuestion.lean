/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.EffectiveVenken
public import OpenProblems.Buffalo
import Grothendieck.Attr

/-!
# Venken's example answers the question as asked: `¬ FiniteEquivalenceRelationsEffective`

`OpenProblems.Buffalo.FiniteEquivalenceRelationsEffective` states the question of FGA that
Grothendieck gave in Buffalo (group-schemes video `3ULFIl_2Wis`, 6:59:50): for every field `k`,
every finite `k`-algebra `B` and every ideal `I ⊆ B ⊗_k B` cutting out a closed equivalence
relation on `Spec B`, the relation is effective.
`Grothendieck/AlgebraicGeometry/EffectiveVenken.lean` proves, for Venken's algebra `B K` and
ideal `venkenRel K`, that the relation is an equivalence relation and is not effective
(`venken_not_effective`). This file supplies the one missing
hypothesis, that `B K` is finite over `K`, matches Venken's data with the Prop's, and concludes.

## Main results

* `module_finite`: `B K` is a finite `K`-module (spanned by the 33 standard monomials,
  `span_monB`).
* `isEquivalenceRelationIdeal_venkenRel`, `not_isEffectiveIdeal_venkenRel`: Venken's ideal
  satisfies the Prop's hypothesis and violates its conclusion, over any field `K`.
* `not_finiteEquivalenceRelationsEffective`: the question as asked has the answer no, in every
  universe (the field `ULift ℚ` suffices; any field would do).

## Implementation notes

The Prop's `diag`, `pr₁₂`, `pr₁₃`, `pr₂₃` and Venken's `diag`, `p₁₂`, `p₁₃`, `p₂₃` are the same
maps, with the same bracketing `B ⊗ (B ⊗ B)` of the triple product, so they agree by `rfl`; the
Prop's ring of invariants `{b | b ⊗ 1 - 1 ⊗ b ∈ I}` is Venken's `invariants`, and its
effectivity `I = Ideal.span (diag '' invariants)` is `venkenRel = invariantIdeal`.

## References

* J. Venken, « Non effectivité de la descente de modules plats par un morphisme fini d'anneaux
  locaux artiniens », C. R. Acad. Sci. Paris Sér. A 272 (1971), A1553–A1554, Corollary 3.1
* `docs/effective/article.tex`, Sections 1 and 4
-/

@[expose] public section


namespace Grothendieck.EffectiveVenken

open OpenProblems.Buffalo

universe u

variable (K : Type u) [Field K]

/-- `B = K[M, N, X, Y, Z, W] / I` is finite over `K`: the 33 standard monomials span it. -/
theorem module_finite : Module.Finite K (B K) :=
  ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, span_monB K⟩⟩

/-- The Prop's `b ↦ b ⊗ 1 - 1 ⊗ b` is Venken's. -/
theorem diag_eq : OpenProblems.Buffalo.diag K (B K) = diag K := rfl

/-- Venken's ideal satisfies the hypothesis of `FiniteEquivalenceRelationsEffective`: it cuts
out a closed equivalence relation on `Spec B`. -/
theorem isEquivalenceRelationIdeal_venkenRel :
    IsEquivalenceRelationIdeal K (B K) (venkenRel K) :=
  ⟨venkenRel_le_ker_lmul K, map_comm_venkenRel_le K, map_p₁₃_le K⟩

/-- Venken's relation is not effective, in the sense of `IsEffectiveIdeal`. -/
theorem not_isEffectiveIdeal_venkenRel : ¬ IsEffectiveIdeal K (B K) (venkenRel K) := fun h =>
  not_effective K (by rw [IsEffectiveIdeal, diag_eq] at h; exact h.symm)

/-- **The question of FGA, as Grothendieck asked it in Buffalo, has the answer no** (Venken,
CRAS 272 (1971), Corollary 3.1): not every closed equivalence relation on a finite scheme over a
field is effective. The counterexample is Venken's local Artin algebra `B` of dimension 33 over
`ULift ℚ`, with his relation `I_V`; the same holds over every field. -/
@[buffalo "3ULFIl_2Wis-25190"]
theorem not_finiteEquivalenceRelationsEffective :
    ¬ FiniteEquivalenceRelationsEffective.{u} := fun h =>
  not_isEffectiveIdeal_venkenRel (ULift.{u} ℚ)
    (h _ _ (module_finite _) _ (isEquivalenceRelationIdeal_venkenRel _))

end Grothendieck.EffectiveVenken
