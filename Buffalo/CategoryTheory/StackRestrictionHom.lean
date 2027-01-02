/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.CategoryTheory.StackRestriction
public import LeanPool.StacksDenseSubsite.Morphisms

/-!
# Restriction to a dense subsite is an equivalence on the categories of morphisms

Let `i : C ⥤ S` be a functor whose image is dense for the topology `K` of `S`, let `X` be a
fibred category over `S` and `Y` a stack over `(S, K)`. The restriction to `C` is an equivalence
from the category of the cartesian functors `X ⥤ Y` over `S` to the category of the cartesian
functors over `C` between the restrictions.

## Main definitions

* `CartHom`: the category of the cartesian functors between two categories over `S`;
* `restrBased`: the restriction of a based category;
* `restrHom`: the restriction functor on the categories of cartesian functors.

## Main results

* `restrHom_faithful`, `restrHom_full`, `restrHom_essSurj`, `restrHom_isEquivalence`.

The proofs are in lean-pool, project `StacksDenseSubsite`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:45:38
-/

@[expose] public section

namespace Buffalo.Topos.Descent

alias comp_over := LeanPool.StacksDenseSubsite.comp_over

alias comp_cart := LeanPool.StacksDenseSubsite.comp_cart

/-- The category of the cartesian functors between two categories over `S`. -/
@[reducible] alias CartHom := LeanPool.StacksDenseSubsite.CartHom

/-- The restriction to `C` of a category over `S`. -/
@[reducible] alias restrBased := LeanPool.StacksDenseSubsite.restrBased

/-- The restriction of a functor over `S`. -/
@[reducible] alias restrFunctor := LeanPool.StacksDenseSubsite.restrFunctor

/-- The restriction of a transformation over `S`. -/
@[reducible] alias restrTrans := LeanPool.StacksDenseSubsite.restrTrans

/-- The restriction functor on the categories of cartesian functors. -/
@[reducible] alias restrHom := LeanPool.StacksDenseSubsite.restrHom

/-- The inverse images of `x` on the objects of `C`. -/
@[reducible] alias objSection := LeanPool.StacksDenseSubsite.objSection

/-- The object `x` glues its inverse images. -/
@[reducible] alias objGlue := LeanPool.StacksDenseSubsite.objGlue

/-- The inverse images of `x`, in the restriction. -/
@[reducible] alias objRestr := LeanPool.StacksDenseSubsite.objRestr

alias objRestr_cart := LeanPool.StacksDenseSubsite.objRestr_cart

/-- An arrow from an object over `C` to `x` factors through an inverse image of `x`. -/
@[reducible] alias factor := LeanPool.StacksDenseSubsite.factor

alias factor_fac := LeanPool.StacksDenseSubsite.factor_fac
alias factor_fac_assoc := LeanPool.StacksDenseSubsite.factor_fac_assoc

alias factor_cart := LeanPool.StacksDenseSubsite.factor_cart

alias comp_factor := LeanPool.StacksDenseSubsite.comp_factor

/-- The image by a cartesian functor of the gluing of the inverse images of `x`. -/
@[reducible] alias mapSection := LeanPool.StacksDenseSubsite.mapSection
alias mapSection_F := LeanPool.StacksDenseSubsite.mapSection_F

/-- The image by a cartesian functor of the gluing of the inverse images of `x`. -/
@[reducible] alias mapGlue := LeanPool.StacksDenseSubsite.mapGlue
alias mapGlue_leg := LeanPool.StacksDenseSubsite.mapGlue_leg
alias mapGlue_pt := LeanPool.StacksDenseSubsite.mapGlue_pt

alias toOver_full := LeanPool.StacksDenseSubsite.toOver_full

alias toOver_faithful := LeanPool.StacksDenseSubsite.toOver_faithful

alias gluesHom_toOver := LeanPool.StacksDenseSubsite.gluesHom_toOver

/-- The restriction is faithful on the transformations. -/
alias restrHom_faithful := LeanPool.StacksDenseSubsite.restrHom_faithful

/-- The restriction is full on the transformations. -/
alias restrHom_full := LeanPool.StacksDenseSubsite.restrHom_full

/-- The images by `Φ` of the inverse images of `x`. -/
@[reducible] alias imageSection := LeanPool.StacksDenseSubsite.imageSection

alias exists_imageGlue := LeanPool.StacksDenseSubsite.exists_imageGlue

/-- The gluing of the images by `Φ` of the inverse images of `x`. -/
@[reducible] alias imageGlue := LeanPool.StacksDenseSubsite.imageGlue

alias lift_image := LeanPool.StacksDenseSubsite.lift_image

/-- The arrow from the image of an object over `x` to the glued object. -/
@[reducible] alias imageLeg := LeanPool.StacksDenseSubsite.imageLeg

alias imageLeg_over := LeanPool.StacksDenseSubsite.imageLeg_over

alias imageLeg_cart := LeanPool.StacksDenseSubsite.imageLeg_cart

alias map_imageLeg := LeanPool.StacksDenseSubsite.map_imageLeg

alias leg_eq := LeanPool.StacksDenseSubsite.leg_eq

alias exists_imageMap := LeanPool.StacksDenseSubsite.exists_imageMap

alias image_ext := LeanPool.StacksDenseSubsite.image_ext

/-- The extension of `Φ` on the arrows. -/
@[reducible] alias imageMap := LeanPool.StacksDenseSubsite.imageMap

alias imageMap_over := LeanPool.StacksDenseSubsite.imageMap_over

alias imageLeg_map := LeanPool.StacksDenseSubsite.imageLeg_map
alias imageLeg_map_assoc := LeanPool.StacksDenseSubsite.imageLeg_map_assoc

alias imageLeg_congr := LeanPool.StacksDenseSubsite.imageLeg_congr

/-- The extension of `Φ` to `X`. -/
@[reducible] alias extend := LeanPool.StacksDenseSubsite.extend

alias extend_cart := LeanPool.StacksDenseSubsite.extend_cart

alias self_over := LeanPool.StacksDenseSubsite.self_over

alias self_cart := LeanPool.StacksDenseSubsite.self_cart

alias lift_of_eqToHom := LeanPool.StacksDenseSubsite.lift_of_eqToHom

/-- The comparison of `Φ` with the restriction of its extension. -/
@[reducible] alias extendComp := LeanPool.StacksDenseSubsite.extendComp

alias extendComp_cart := LeanPool.StacksDenseSubsite.extendComp_cart

alias extendComp_isIso := LeanPool.StacksDenseSubsite.extendComp_isIso

alias extendComp_naturality := LeanPool.StacksDenseSubsite.extendComp_naturality

/-- Every cartesian functor between the restrictions extends to the stacks. -/
alias restrHom_essSurj := LeanPool.StacksDenseSubsite.restrHom_essSurj

/-- The restriction to a dense subsite is an equivalence on the categories of the cartesian
functors with values in a stack. -/
alias restrHom_isEquivalence := LeanPool.StacksDenseSubsite.restrHom_isEquivalence

end Buffalo.Topos.Descent
