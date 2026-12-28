/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.VeryAmplePowersQuasiCompactBase.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: very ample powers over a quasi-compact base

Over a quasi-compact base and for a morphism of finite type, an invertible sheaf is relatively
ample if and only if a positive power is relatively very ample, and then all the powers of large
exponent are. The results are deduced from Stacks 01VU in the AxiomMath/Stacks library; "very
ample" is the notion with respect to `ℙ(E)`, for `E` quasi-coherent on the base.

## Main results

* `Buffalo.AG.Part07.prop_26648`: the equivalence, and the powers of large exponent.
* `Buffalo.AG.Part07.prop_32333_quasiCompactBase`: the two implications, with their own hypotheses.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:24:08 and 8:58:53)
* Stacks Project, tag 01VU
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction Stacks.Ample

universe u

namespace Buffalo.AG.Part07

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L]

/-- Oqhr-Gt66es-26648 (7:24:08) [prop] For `Y` quasi-compact and `X` of finite type over `Y`, `L`
is ample relative to `Y` if and only if some power `L^{⊗ n}`, `n > 0`, is very ample relative to
`Y`; and then `L^{⊗ n}` is very ample relative to `Y` for all `n` large enough. -/
@[buffalo "Oqhr-Gt66es-26648"]
theorem prop_26648 [CompactSpace S] [LocallyOfFiniteType f] [QuasiCompact f] :
    (Stacks.RelativeAmple.IsRelativelyAmple f L ↔ ∃ n : ℕ, 1 ≤ n ∧
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) ∧
    (Stacks.RelativeAmple.IsRelativelyAmple f L → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) :=
  ⟨(Stacks.VeryAmplePowersQuasiCompactBase.tfae f L inferInstance).out 1 2,
    Stacks.VeryAmplePowersQuasiCompactBase.eventuallyVeryAmplePower_of_isRelativelyAmple f L⟩

/-- Oqhr-Gt66es-32333 (8:58:53) [prop] For `f` quasi-compact, which is part of the definition of
relatively ample, if a power `L^{⊗ n}`, `n > 0`, is very ample relative to `Y` then `L` is ample
relative to `Y`. The converse holds if `f` is of finite type and `Y` is quasi-compact. -/
@[buffalo "Oqhr-Gt66es-32333"]
theorem prop_32333_quasiCompactBase [QuasiCompact f] :
    ((∃ n : ℕ, 1 ≤ n ∧
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) →
      Stacks.RelativeAmple.IsRelativelyAmple f L) ∧
    (∀ [CompactSpace S] [LocallyOfFiniteType f], Stacks.RelativeAmple.IsRelativelyAmple f L →
      ∃ n : ℕ, 1 ≤ n ∧
        Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f (tensorPowModule X L (n : ℤ))) :=
  ⟨Stacks.VeryAmplePowersQuasiCompactBase.isRelativelyAmple_of_existsVeryAmplePower f L
    inferInstance, fun {_ _} h => (prop_26648 f L).1.1 h⟩

end Buffalo.AG.Part07
