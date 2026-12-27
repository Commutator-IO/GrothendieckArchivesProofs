/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 91, page 43: `f_*` is left exact, on functors of points

Page 43 of folder 91 writes `f_*(X/T)` for the Weil restriction along `f : T → S` (`T` finite
over `S`) and states that `f_*` is « exact à gauche », in particular `f_*(T/T) = S`,
`f_*(X ×_T Y/T) = f_*(X/T) ×_S f_*(Y/T)` and `f_*(X ×_Z Y/T) = f_*(X/T) ×_{f_*(Z/T)} f_*(Y/T)`.

On functors of points this is formal. The points of `f_*(X/T)` with values in an `S`-object `S'`
are the `T`-morphisms `S' ×_S T → X`; so `f_*` is the Yoneda embedding of `Over T` followed by
precomposition with the base change `Over S ⥤ Over T` (`weilPoints`). Both preserve limits, so
`f_*` does, in any category with finite wide pullbacks (for instance `AlgebraicGeometry.Scheme`),
and without the finiteness of `T/S`, which the page needs only for representability.

## Main results

* `page43_leftExact`: `f_*` preserves finite limits.
* `page43_terminal`: `f_*(T/T) = S` (the functor of points of `S` in `Over S`).
* `page43_prod`, `page43_pullback`: the product and fibre product formulas.

## Not formalised

The representability of `f_*(X/T)` by a scheme (pages 37–42), for which the identities above
then hold for the representing schemes by the Yoneda lemma.

## References

* A. Grothendieck, folder 91, page 43
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace Grothendieck.Folder91WeilRestrictionFunctor

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] {T S : C} (f : T ⟶ S)

/-- The Weil restriction `f_*` on functors of points: `f_*(X/T)(S') = Hom_T(S' ×_S T, X)`. -/
noncomputable def weilPoints : Over T ⥤ (Over S)ᵒᵖ ⥤ Type v :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.pullback f).op

/-- The points of `f_*(X/T)` with values in `S'` are the `T`-morphisms `S' ×_S T → X`. -/
theorem weilPoints_obj_obj (X : Over T) (S' : Over S) :
    ((weilPoints f).obj X).obj (op S') = ((Over.pullback f).obj S' ⟶ X) :=
  rfl

instance preservesLimits_weilPoints : PreservesLimitsOfSize.{v, v} (weilPoints f) := by
  unfold weilPoints
  have : PreservesLimitsOfSize.{v, v}
      ((Functor.whiskeringLeft _ _ (Type v)).obj (Over.pullback f).op) :=
    ⟨fun {_} _ => inferInstance⟩
  infer_instance

/-- **Page 43.** « Le foncteur `f_*` est exact à gauche »: on functors of points, `f_*`
preserves finite limits. -/
@[montpellier "91, 43"]
instance page43_leftExact : PreservesFiniteLimits (weilPoints f) :=
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- **Page 43.** `f_*(T/T) = S`: the functor of points of `f_*(T/T)` is that of `S` (the final
object `S/S` of `Over S`). -/
@[montpellier "91, 43"]
noncomputable def page43_terminal :
    (weilPoints f).obj (Over.mk (𝟙 T)) ≅ yoneda.obj (Over.mk (𝟙 S)) :=
  (Over.mkIdTerminal.isTerminalObj (weilPoints f) _).uniqueUpToIso
    (Over.mkIdTerminal.isTerminalObj yoneda _)

/-- **Page 43.** `f_*(X ×_T Y/T) = f_*(X/T) ×_S f_*(Y/T)` (the product in `Over T` is the fibre
product over `T`, that of functors on `Over S` the fibre product over `S`). -/
@[montpellier "91, 43"]
noncomputable def page43_prod (X Y : Over T) :
    (weilPoints f).obj (X ⨯ Y) ≅ (weilPoints f).obj X ⨯ (weilPoints f).obj Y :=
  PreservesLimitPair.iso _ _ _

/-- **Page 43.** `f_*(X ×_Z Y/T) = f_*(X/T) ×_{f_*(Z/T)} f_*(Y/T)`. -/
@[montpellier "91, 43"]
noncomputable def page43_pullback {X Y Z : Over T} (g : X ⟶ Z) (h : Y ⟶ Z) :
    (weilPoints f).obj (pullback g h) ≅
      pullback ((weilPoints f).map g) ((weilPoints f).map h) :=
  PreservesPullback.iso _ _ _

/-- The statements apply to schemes. -/
example {T S : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S) :
    PreservesFiniteLimits (weilPoints f) :=
  inferInstance

end Grothendieck.Folder91WeilRestrictionFunctor
