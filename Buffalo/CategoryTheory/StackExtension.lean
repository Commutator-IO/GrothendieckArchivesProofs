/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.CategoryTheory.StackRestrictionHom
public import LeanPool.StacksDenseSubsite.Extension

/-!
# Extension of a stack from a dense subsite

Let `i : C ⥤ S` be a fully faithful functor and `Z` a fibred category over `C`. The extension of
`Z` to `S` is the category over `S` whose objects over `E` are the cartesian functors to `Z` from
the category of the arrows `i(U) ⟶ E`. When `C` is a dense subsite of `S` and `Z` is a stack, the
extension is a stack, whose restriction to `C` is equivalent to `Z`: the first point is proved in
`Buffalo.CategoryTheory.StackEquivalence`.

## Main definitions

* `Extension`, `Extension.proj`: the extension of a category over `C`;
* `Extension.eval`: the evaluation, from the restriction of the extension.

## Main results

* `Extension.isCartesian_of_isIso`, `Extension.isIso_app_of_isCartesian`: the cartesian arrows of
  the extension are those whose components are isomorphisms;
* `Extension.eval_isEquivalence`: the restriction of the extension is equivalent to `Z`.

The proofs are in lean-pool, project `StacksDenseSubsite`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:45:38
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

namespace Buffalo.Topos.Descent

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {Z : Type u₂}
  [Category.{v₂} Z]

/-- The objects of the extension: an object `E` of `S`, and a cartesian functor to `Z` from the
category of the arrows `i(U) ⟶ E`. -/
@[reducible] alias Extension := LeanPool.StacksDenseSubsite.Extension

abbrev Extension.F {q : Z ⥤ C} {i : C ⥤ S} (self : Extension q i) :=
  @LeanPool.StacksDenseSubsite.Extension.F _ _ _ _ _ _ _ _ self

abbrev Extension.base {q : Z ⥤ C} {i : C ⥤ S} (self : Extension q i) :=
  @LeanPool.StacksDenseSubsite.Extension.base _ _ _ _ _ _ _ _ self

theorem Extension.cart {q : Z ⥤ C} {i : C ⥤ S} (self : Extension q i) :
    type_of% (@LeanPool.StacksDenseSubsite.Extension.cart _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.Extension.cart self

@[reducible] alias Extension.instCategory := LeanPool.StacksDenseSubsite.Extension.instCategory
alias Extension.instIsFiberedProj := LeanPool.StacksDenseSubsite.Extension.instIsFiberedProj
alias Extension.mk := LeanPool.StacksDenseSubsite.Extension.mk

namespace Extension

variable {q : Z ⥤ C} {i : C ⥤ S}

/-- The arrow of `C/E` given by the equality of two arrows. -/
@[reducible] alias eqArrow := LeanPool.StacksDenseSubsite.Extension.eqArrow

/-- The arrow of `C/E` given by an arrow of `C`. -/
@[reducible] alias arrow := LeanPool.StacksDenseSubsite.Extension.arrow

/-- The arrows of the extension. -/
abbrev Hom (a b : Extension q i) :=
  LeanPool.StacksDenseSubsite.Extension.Hom a b

abbrev Hom.app {a b : Extension q i} (self : Hom a b) :=
  @LeanPool.StacksDenseSubsite.Extension.Hom.app _ _ _ _ _ _ _ _ _ _ self

abbrev Hom.base {a b : Extension q i} (self : Hom a b) :=
  @LeanPool.StacksDenseSubsite.Extension.Hom.base _ _ _ _ _ _ _ _ _ _ self

theorem Hom.isOver {a b : Extension q i} (self : Hom a b) :
    type_of% (@LeanPool.StacksDenseSubsite.Extension.Hom.isOver _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.Extension.Hom.isOver self

theorem Hom.nat {a b : Extension q i} (self : Hom a b) :
    type_of% (@LeanPool.StacksDenseSubsite.Extension.Hom.nat _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.Extension.Hom.nat self

alias Hom.mk := LeanPool.StacksDenseSubsite.Extension.Hom.mk

alias Hom.ext' := LeanPool.StacksDenseSubsite.Extension.Hom.ext'

theorem over_obj (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base) :
    q.obj (a.F.obj (CostructuredArrow.mk s)) = U :=
  LeanPool.StacksDenseSubsite.Extension.over_obj a s

theorem map_arrow_id (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base)
    (e : i.map (𝟙 U) ≫ s = s) : a.F.map (arrow (𝟙 U) s s e) = 𝟙 _ :=
  LeanPool.StacksDenseSubsite.Extension.map_arrow_id a s e

theorem map_arrow_comp (a : Extension q i) {U V W : C} {h : U ⟶ V} {k : V ⟶ W}
    {s : i.obj U ⟶ a.base} {s' : i.obj V ⟶ a.base} {s'' : i.obj W ⟶ a.base}
    (e : i.map h ≫ s' = s) (e' : i.map k ≫ s'' = s') (e'' : i.map (h ≫ k) ≫ s'' = s) :
    a.F.map (arrow h s s' e) ≫ a.F.map (arrow k s' s'' e') = a.F.map (arrow (h ≫ k) s s'' e'') :=
  LeanPool.StacksDenseSubsite.Extension.map_arrow_comp a e e' e''

/-- The composition of two arrows of the extension. -/
abbrev Hom.comp {a b c : Extension q i} (f : Hom a b) (g : Hom b c) : Hom a c :=
  LeanPool.StacksDenseSubsite.Extension.Hom.comp f g

alias comp_app := LeanPool.StacksDenseSubsite.Extension.comp_app

theorem id_app (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base) (e : s ≫ (𝟙 a : a ⟶ a).base = s) :
    (𝟙 a : a ⟶ a).app s s e = 𝟙 _ := LeanPool.StacksDenseSubsite.Extension.id_app a s e

alias app_congr := LeanPool.StacksDenseSubsite.Extension.app_congr

variable (q i)

/-- The projection of the extension to `S`. -/
@[reducible] alias proj := LeanPool.StacksDenseSubsite.Extension.proj
alias proj_map := LeanPool.StacksDenseSubsite.Extension.proj_map
alias proj_obj := LeanPool.StacksDenseSubsite.Extension.proj_obj

variable {q i}

alias isHomLift_base := LeanPool.StacksDenseSubsite.Extension.isHomLift_base

alias cartesian_base := LeanPool.StacksDenseSubsite.Extension.cartesian_base

alias base_eq := LeanPool.StacksDenseSubsite.Extension.base_eq

section Cartesian

alias isIso_app := LeanPool.StacksDenseSubsite.Extension.isIso_app

/-- The factorisation of an arrow through an arrow whose components are isomorphisms. -/
@[reducible] alias factorIso := LeanPool.StacksDenseSubsite.Extension.factorIso

alias isStronglyCartesian_of_isIso :=
  LeanPool.StacksDenseSubsite.Extension.isStronglyCartesian_of_isIso

/-- The inverse image of an object of the extension. -/
abbrev pull (b : Extension q i) {E : S} (f : E ⟶ b.base) : Extension q i :=
  LeanPool.StacksDenseSubsite.Extension.pull b f
alias pull_F := LeanPool.StacksDenseSubsite.Extension.pull_F
alias pull_base := LeanPool.StacksDenseSubsite.Extension.pull_base

/-- The cartesian arrow from the inverse image. -/
abbrev pullHom (b : Extension q i) {E : S} (f : E ⟶ b.base) : b.pull f ⟶ b :=
  LeanPool.StacksDenseSubsite.Extension.pullHom b f

theorem isIso_map (b : Extension q i) {U : C} {s t : i.obj U ⟶ b.base}
    (e : i.map (𝟙 U) ≫ t = s) : IsIso (b.F.map (arrow (𝟙 U) s t e)) :=
  LeanPool.StacksDenseSubsite.Extension.isIso_map b e

instance pullHom_isIso (b : Extension q i) {E : S} (f : E ⟶ b.base) {U : C}
    (s : i.obj U ⟶ (b.pull f).base) (t : i.obj U ⟶ b.base) (e : s ≫ (b.pullHom f).base = t) :
    IsIso ((b.pullHom f).app s t e) := LeanPool.StacksDenseSubsite.Extension.pullHom_isIso b f s t e

theorem pullHom_cart (b : Extension q i) {E : S} (f : E ⟶ b.base) :
    (proj q i).IsStronglyCartesian f (b.pullHom f) :=
  LeanPool.StacksDenseSubsite.Extension.pullHom_cart b f

/-- The components of a cartesian arrow of the extension are isomorphisms. -/
alias isIso_app_of_isCartesian := LeanPool.StacksDenseSubsite.Extension.isIso_app_of_isCartesian

alias isCartesian_of_isIso := LeanPool.StacksDenseSubsite.Extension.isCartesian_of_isIso

end Cartesian

/-! ## The restriction of the extension -/

section Eval

variable (q i)

/-- The arrow given by the equality of the object below `a` with `i(U)`. -/
@[reducible] alias unit := LeanPool.StacksDenseSubsite.Extension.unit

variable {q i}

alias unit_w := LeanPool.StacksDenseSubsite.Extension.unit_w

/-- The evaluation on the arrows. -/
@[reducible] alias evalMap := LeanPool.StacksDenseSubsite.Extension.evalMap

alias evalMap_eq := LeanPool.StacksDenseSubsite.Extension.evalMap_eq

alias evalMap_over := LeanPool.StacksDenseSubsite.Extension.evalMap_over

/-- The evaluation, from the restriction of the extension. -/
@[reducible] alias eval := LeanPool.StacksDenseSubsite.Extension.eval

alias eval_w := LeanPool.StacksDenseSubsite.Extension.eval_w

alias eval_cart := LeanPool.StacksDenseSubsite.Extension.eval_cart

/-- An arrow is determined by its evaluation. -/
alias app_evalMap := LeanPool.StacksDenseSubsite.Extension.app_evalMap

alias eval_faithful := LeanPool.StacksDenseSubsite.Extension.eval_faithful

section Full

variable [q.IsFibered] [i.Full] [i.Faithful] {a b : Restr (proj q i) i} {h : a.base ⟶ b.base}
  {ψ : eval.obj a ⟶ eval.obj b} (hψ : q.IsHomLift h ψ)

/-- The arrow of `C` below an arrow to an object of the restriction. -/
@[reducible] alias below := LeanPool.StacksDenseSubsite.Extension.below

alias below_w := LeanPool.StacksDenseSubsite.Extension.below_w

alias comp_below := LeanPool.StacksDenseSubsite.Extension.comp_below

alias preimage_w := LeanPool.StacksDenseSubsite.Extension.preimage_w

alias preimage_over := LeanPool.StacksDenseSubsite.Extension.preimage_over

/-- The components of the arrow with a given evaluation. -/
@[reducible] alias preimageApp := LeanPool.StacksDenseSubsite.Extension.preimageApp

alias preimageApp_fac := LeanPool.StacksDenseSubsite.Extension.preimageApp_fac
alias preimageApp_fac_assoc := LeanPool.StacksDenseSubsite.Extension.preimageApp_fac_assoc

/-- The arrow with a given evaluation. -/
@[reducible] alias preimageHom := LeanPool.StacksDenseSubsite.Extension.preimageHom

alias eval_full := LeanPool.StacksDenseSubsite.Extension.eval_full

end Full

section EssSurj

variable [q.IsFibered] [i.Full] [i.Faithful]

/-- The arrows to `i(U)`, as arrows to `U`. -/
@[reducible] alias toOverBase := LeanPool.StacksDenseSubsite.Extension.toOverBase

/-- An object of `Z`, as an object of the restriction of the extension. -/
@[reducible] alias ofObj := LeanPool.StacksDenseSubsite.Extension.ofObj

/-- Every object of `Z` is the evaluation of an object, up to an isomorphism over the identity. -/
alias exists_eval_iso := LeanPool.StacksDenseSubsite.Extension.exists_eval_iso

/-- The restriction of the extension is equivalent to `Z`. -/
alias eval_isEquivalence := LeanPool.StacksDenseSubsite.Extension.eval_isEquivalence

end EssSurj

end Eval

end Extension

end Buffalo.Topos.Descent
