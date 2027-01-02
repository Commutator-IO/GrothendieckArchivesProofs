/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.SectionRatioNoAmple.Pullback
import Grothendieck.Attr
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Buffalo, algebraic geometry, part 09: inverse image of ample sheaves

Entry `19516` of the index (« ampleness of an invertible sheaf is preserved under inverse image and
under passing to the norm »), stated with the definitions of the AxiomMath/Stacks project (see
`Part07AmpleStacks.lean` for the conventions).

## Main results

* `prop_19516`: the inverse image of an ample invertible sheaf along a quasi-affine morphism (in
  particular along a finite or an affine morphism) is ample (Stacks tag 0892 (2), EGA II 5.1.12).

## Implementation notes

Absolute ampleness is not preserved by an arbitrary inverse image, so the hypothesis on the
morphism is needed: see `Buffalo.AG.Part09.cex_19516` in `AGPart09AmplePullbackExample` for the
module `𝒪(1)` on `ℙ¹` and the projection `ℙ¹ × ℙ¹ ⟶ ℙ¹`.

The norm of an ample sheaf (second half of 19516) is in `AGPart09NormStacks` for a constant rank
and in `AGPart09NormVaryingStacks` for a varying rank.

## References

* the Buffalo lectures on algebraic geometry (1973), entry `19516`
* [EGA II] 5.1.12
* Stacks Project, tag 0892
-/

@[expose] public section


open AlgebraicGeometry CategoryTheory

universe u

namespace Buffalo.AG.Part09

/-- vuys5SNs2eQ-19516 (5:25:16) [prop] (inverse image) If `f : X → S` is quasi-affine and `M` is
an ample invertible sheaf on `S`, then `f^* M` is ample on `X` (Stacks tag 0892 (2),
EGA II 5.1.12). -/
@[buffalo "vuys5SNs2eQ-19516", ega "II 5.1.12"]
theorem prop_19516 {X S : Scheme.{u}} (f : X ⟶ S) [IsQuasiAffineHom f] (M : S.Modules)
    [Stacks.Ample.IsInvertibleModule S M] (hM : Stacks.Ample.IsAmple S M) :
    Stacks.Ample.IsAmple X
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj M) :=
  Stacks.SectionRatioNoAmple.isAmple_modulePullback_of_isQuasiAffineHom f M hM

end Buffalo.AG.Part09
