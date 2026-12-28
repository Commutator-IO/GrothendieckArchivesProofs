/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ProblemThree
public import OpenProblems.Buffalo
import Grothendieck.Attr

/-!
# Problem three without hypothesis (H), for all small limits

`OpenProblems/Buffalo.lean` states problem three of the Buffalo lectures (video `4gynb9uTEE4`,
2:03:54) as asked on the board, under hypothesis (H) (`ProblemThree`, `ProblemThreeFor`), and
with (H) dropped (`ProblemThreeUnconditional`, `ProblemThreeUnconditionalLimits`). Under (H) the
counterexample `{2} → Set` of the companion article (`docs/problem-three/article.tex`, §7)
refutes the question only where (H) is known to hold, which for all small limits it is not; the
article's Theorem 7.5 uses no part of (H), and refutes the question without it. This file checks
the reduction of that refutation to one statement, « `Set` is not
algebraic » (`OpenProblems.Buffalo.SetIsNotAlgebraic`), which is proved in
`Buffalo/CategoryTheory/SetNotAlgebraic.lean`. It is a separate module because the
imports of `Buffalo/CategoryTheory/ProblemThree.lean` slow the instance search of
`OpenProblems/Buffalo.lean` beyond the default limit.

## Main results

* `OpenProblems.Buffalo.not_problemThreeUnconditionalLimits`: « `Set` is not algebraic » implies
  that problem three without (H) fails for all small limits; no part of (H) is used.
* `OpenProblems.Buffalo.not_problemThreeUnconditional`: the same for the question over all
  classes `D`.

The other half of the argument, « basic implies (G) » for every `D` and without (H), is
`Buffalo.RelativeLimits.IsDBasic.conditionG`.

## References

* the Buffalo lectures (1973), problem three, video `4gynb9uTEE4`, 2:03:54
* the companion article on problem three, `docs/problem-three/article.tex`, §3 and §7
-/

@[expose] public section

open CategoryTheory Buffalo.RelativeLimits

namespace OpenProblems.Buffalo

/-- **Problem three without (H) fails for all small limits, given that `Set` is not
algebraic.** `{2} → Set` satisfies (G) (`Buffalo.RelativeLimits.conditionG_bool`), so the converse
direction would make `Set` algebraic. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem not_problemThreeUnconditionalLimits (h : SetIsNotAlgebraic.{0}) :
    ¬ ProblemThreeUnconditionalLimits.{0} := fun h3 =>
  h (isDAlgebraic_type_of_conditionG_imp_isDBasic ((problemThreeUnconditionalFor_iff _).1 h3))

/-- **Problem three without (H) is false, given that `Set` is not algebraic.** -/
@[buffalo "4gynb9uTEE4-7434"]
theorem not_problemThreeUnconditional (h : SetIsNotAlgebraic.{0}) :
    ¬ ProblemThreeUnconditional.{0} :=
  fun h3 => not_problemThreeUnconditionalLimits h (h3 _)

end OpenProblems.Buffalo
