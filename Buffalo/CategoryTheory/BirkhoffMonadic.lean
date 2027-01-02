/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module
public import Buffalo.CategoryTheory.ModelsMonadic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Birkhoff subcategories are monadic

Let `S` be the category of the models in sets of a small category `R` with finite products, with
base objects `b_i`, `i ∈ I`. A full subcategory `S' ⊂ S` stable under products, submodels and
quotients is reflective, and `S' ⥤ Set^I` is monadic. With the example of the groups among the
monoids (`Buffalo.CategoryTheory.GroupsMonadic`), this shows that the reflective subcategories
which are monadic over `Set^I` form a larger class than the Birkhoff subcategories
(entry 4gynb9uTEE4-25649 of `docs/buffalo-topos/index.tex`).

The proofs are in lean-pool, project `ManySortedBirkhoff`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 7:07:29
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

variable {R : Type u} [SmallCategory R] {I : Type u} {b : I → R} {P : ObjectProperty (R ⥤ Type u)}

/-- 4gynb9uTEE4-25649 (7:07:29) [prop] The Birkhoff subcategories `S' ⊂ S` (stable under products,
submodels and quotients) belong to the class of the reflective full subcategories for which
`S' ⥤ Set^I` is monadic; by `groups_reflective_monadic_not_birkhoff`, this class is larger. -/
@[buffalo "4gynb9uTEE4-25649"]
theorem birkhoff_monadic [HasFiniteProducts R] (hP : IsBirkhoffClass P) (hb : IsBase b) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint ∧
      Nonempty (MonadicRightAdjoint (ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b)) :=
  LeanPool.ManySortedBirkhoff.birkhoff_monadic hP hb

end

end Buffalo.Topos.Envelope
