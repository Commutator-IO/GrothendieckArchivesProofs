/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.EffectiveNagata12
public import OpenProblems.Buffalo
import Grothendieck.Attr

/-!
# The length-12 example answers the question as asked, over every field

`OpenProblems.Buffalo.FiniteEquivalenceRelationsEffective` states the question of FGA that
Grothendieck gave in Buffalo (group-schemes video `3ULFIl_2Wis`, 6:59:50): for every field `k`,
every finite `k`-algebra `B` and every ideal `I ⊆ B ⊗_k B` cutting out a closed equivalence
relation on `Spec B`, the relation is effective.
`Grothendieck/AlgebraicGeometry/EffectiveNagata12.lean` proves, for the algebra
`A K = K[m, n, x]/(m², mn, n², x⁴)` of dimension 12 and the ideal `nagataRel K = J_C + (z)` of
hexagon:2612.04453, Theorem `dim12-nagata`, that the relation is an equivalence relation and is
not effective (`nagata12_not_effective`). This file supplies the one missing hypothesis, that
`A K` is finite over `K`, matches the data with the Prop's, and concludes, as
`EffectiveVenkenQuestion.lean` does for Venken's example of dimension 33.

## Main results

* `module_finite`: `A K` is a finite `K`-module (spanned by the 12 standard monomials,
  `span_monB`).
* `isEquivalenceRelationIdeal_nagataRel`, `not_isEffectiveIdeal_nagataRel`: the ideal
  `nagataRel K` satisfies the Prop's hypothesis and violates its conclusion, over every field
  `K` (of every characteristic).
* `not_finiteEquivalenceRelationsEffective`: a second refutation of the question as asked, in
  every universe, by an algebra of dimension 12 (the field `ULift ℚ` is used; any field would do).

## Implementation notes

The Prop's `diag`, `pr₁₂`, `pr₁₃`, `pr₂₃` and the file's `diag`, `p₁₂`, `p₁₃`, `p₂₃` are the same
maps, with the same bracketing `A ⊗ (A ⊗ A)` of the triple product, so they agree by `rfl`; the
Prop's ring of invariants `{b | b ⊗ 1 - 1 ⊗ b ∈ I}` is the file's `invariants`, and its
effectivity `I = Ideal.span (diag '' invariants)` is `nagataRel = invariantIdeal`.

## References

* hexagon:2612.04453, *Length-12 non-effective finite equivalence relations on finite schemes
  over any field and sharp nilpotency and length lower bounds*, by Gemini 4 Neon and
  GPT-6.3 Astra (AI-produced, checked by no person), Theorem `dim12-nagata`
* M. Hua, hexagon:2611.01019v2, Remark 10
* J. Venken, « Non effectivité de la descente de modules plats par un morphisme fini d'anneaux
  locaux artiniens », C. R. Acad. Sci. Paris Sér. A 272 (1971), A1553–A1554, Corollary 3.1
-/

@[expose] public section


namespace Grothendieck.EffectiveNagata12

open OpenProblems.Buffalo

universe u

variable (K : Type u) [Field K]

/-- `A = K[M, N, X] / (M², MN, N², X⁴)` is finite over `K`: the 12 standard monomials span
it. -/
theorem module_finite : Module.Finite K (A K) :=
  ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, span_monB K⟩⟩

/-- The Prop's `b ↦ b ⊗ 1 - 1 ⊗ b` is the file's. -/
theorem diag_eq : OpenProblems.Buffalo.diag K (A K) = diag K := rfl

/-- The ideal `I_R = J_C + (z)` satisfies the hypothesis of
`FiniteEquivalenceRelationsEffective`: it cuts out a closed equivalence relation on `Spec A`. -/
theorem isEquivalenceRelationIdeal_nagataRel :
    IsEquivalenceRelationIdeal K (A K) (nagataRel K) :=
  ⟨nagataRel_le_ker_lmul K, map_comm_nagataRel_le K, map_p₁₃_le K⟩

/-- The relation is not effective, in the sense of `IsEffectiveIdeal`, over every field. -/
theorem not_isEffectiveIdeal_nagataRel : ¬ IsEffectiveIdeal K (A K) (nagataRel K) := fun h =>
  not_effective K (by rw [IsEffectiveIdeal, diag_eq] at h; exact h.symm)

/-- **The question of FGA, as Grothendieck asked it in Buffalo, has the answer no**, here by an
algebra of dimension 12 (hexagon:2612.04453, Theorem `dim12-nagata`): the local Artin algebra
`A = k[m, n, x]/(m², mn, n², x⁴)` over `ULift ℚ`, with the relation `J_C + (z)`; the same holds
over every field. -/
@[buffalo "3ULFIl_2Wis-25190"]
theorem not_finiteEquivalenceRelationsEffective :
    ¬ FiniteEquivalenceRelationsEffective.{u} := fun h =>
  not_isEffectiveIdeal_nagataRel (ULift.{u} ℚ)
    (h _ _ (module_finite _) _ (isEquivalenceRelationIdeal_nagataRel _))

end Grothendieck.EffectiveNagata12
