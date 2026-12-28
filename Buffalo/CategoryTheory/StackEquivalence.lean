/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.CategoryTheory.StackExtension
public import LeanPool.StacksDenseSubsite.Equivalence

/-!
# Stacks over a site and over a dense subsite

Let `C` be a dense subsite of `S`, with a fully faithful functor `i : C ⥤ S`. The restriction and
the extension give an equivalence between the stacks over `S` and the stacks over `C`: the
restriction is an equivalence on the categories of the cartesian functors between two stacks, and
every stack over `C` is equivalent to the restriction of a stack over `S`, its extension.

## Main definitions

* `IsEquivOver`: the equivalences between two categories over a base.

## Main results

* `IsDescentStack.of_equiv`: a fibred category equivalent to a stack is a stack;
* `Extension.gluesHom`, `Extension.gluesObj`: gluing in the extension;
* `Extension.isDescentStack`: the extension of a stack is a stack.

The proofs are in lean-pool, project `StacksDenseSubsite`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:45:38
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

open scoped CategoryTheory.BasedFunctor

namespace Buffalo.Topos.Descent

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S]

/-! ## Equivalences over a base -/

/-- A functor over `C` is an equivalence over `C` if it is fully faithful, and if every object is
isomorphic to an image by an isomorphism over an identity. -/
@[reducible] alias IsEquivOver := LeanPool.StacksDenseSubsite.IsEquivOver

theorem IsEquivOver.exists_iso {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C} {Θ : A
    ⥤ᵇ B} (self : IsEquivOver Θ) :
    type_of% (@LeanPool.StacksDenseSubsite.IsEquivOver.exists_iso _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsEquivOver.exists_iso self

theorem IsEquivOver.faithful {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C} {Θ : A ⥤ᵇ
    B} (self : IsEquivOver Θ) :
    type_of% (@LeanPool.StacksDenseSubsite.IsEquivOver.faithful _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsEquivOver.faithful self

theorem IsEquivOver.full {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C} {Θ : A ⥤ᵇ B}
    (self : IsEquivOver Θ) :
    type_of% (@LeanPool.StacksDenseSubsite.IsEquivOver.full _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsEquivOver.full self

alias IsEquivOver.mk := LeanPool.StacksDenseSubsite.IsEquivOver.mk

section Transfer

variable {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C} {Θ : A ⥤ᵇ B}
  (hΘ : IsEquivOver Θ)

include hΘ

/-- An equivalence over `C` reflects the cartesian arrows. -/
theorem IsEquivOver.reflects_cart {R T : C} {f : R ⟶ T} {a b : A.obj} {φ : a ⟶ b}
    (h : B.p.IsCartesian f (Θ.map φ)) : A.p.IsCartesian f φ :=
  LeanPool.StacksDenseSubsite.IsEquivOver.reflects_cart hΘ h

variable (hc : ∀ ⦃R T : C⦄ (f : R ⟶ T) ⦃a b : A.obj⦄ (φ : a ⟶ b), A.p.IsCartesian f φ →
  B.p.IsCartesian f (Θ.map φ))

variable {U : C} {I : Type u₁} [Category.{v₁} I] {P : I ⥤ Over U}

include hc in
/-- The objects are glued in a category equivalent to a category where they are glued. -/
theorem IsEquivOver.gluesObj (h : GluesObj B.p P) : GluesObj A.p P :=
  LeanPool.StacksDenseSubsite.IsEquivOver.gluesObj hΘ hc h

include hc in
/-- The arrows are glued in a category equivalent to a category where they are glued. -/
theorem IsEquivOver.gluesHom (h : GluesHom B.p P) : GluesHom A.p P :=
  LeanPool.StacksDenseSubsite.IsEquivOver.gluesHom hΘ hc h

end Transfer

/-- A fibred category which is equivalent to a stack is a stack. -/
theorem IsDescentStack.of_equiv {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C}
    {Θ : A ⥤ᵇ B} (hΘ : IsEquivOver Θ) (hA : A.p.IsFibered)
    (hc : ∀ ⦃R T : C⦄ (f : R ⟶ T) ⦃a b : A.obj⦄ (φ : a ⟶ b), A.p.IsCartesian f φ →
      B.p.IsCartesian f (Θ.map φ)) {J : GrothendieckTopology C} (hB : IsDescentStack B.p J) :
    IsDescentStack A.p J := LeanPool.StacksDenseSubsite.IsDescentStack.of_equiv hΘ hA hc hB

/-! ## Gluing in the extension -/

namespace Extension

variable {Z : Type u₂} [Category.{v₂} Z] {q : Z ⥤ C} {i : C ⥤ S}

alias inv_over := LeanPool.StacksDenseSubsite.Extension.inv_over

alias base_of_lift := LeanPool.StacksDenseSubsite.Extension.base_of_lift

/-- Compatibility of the components with the arrows of the restriction. -/
alias app_unit_nat := LeanPool.StacksDenseSubsite.Extension.app_unit_nat

variable {E : S} (D : CartSection (proj q i) (CostructuredArrow.toOver i E))

/-- A cartesian section of the extension, with values in the restriction. -/
@[reducible] alias sectionRestr := LeanPool.StacksDenseSubsite.Extension.sectionRestr

alias sectionRestr_cart := LeanPool.StacksDenseSubsite.Extension.sectionRestr_cart

/-- The object of the extension which glues a cartesian section. -/
abbrev glued : Extension q i := LeanPool.StacksDenseSubsite.Extension.glued D

section

variable {D}

alias isIso_section := LeanPool.StacksDenseSubsite.Extension.isIso_section

end

section Hom

variable [q.IsFibered]

omit [q.IsFibered] in
/-- The arrows are glued in the extension along the arrows from the objects of `C`. -/
theorem gluesHom [i.Full] [i.Faithful] (E : S) :
    GluesHom (proj q i) (CostructuredArrow.toOver i E) :=
  LeanPool.StacksDenseSubsite.Extension.gluesHom E

end Hom

section Obj

variable [i.Full]

/-- The arrow to `s` given by an arrow to the object below its value. -/
@[reducible] alias secArrow := LeanPool.StacksDenseSubsite.Extension.secArrow

alias secArrow_base := LeanPool.StacksDenseSubsite.Extension.secArrow_base

/-- The comparison of the values of a cartesian section. -/
@[reducible] alias secApp := LeanPool.StacksDenseSubsite.Extension.secApp

alias instIsIsoSecApp := LeanPool.StacksDenseSubsite.Extension.instIsIsoSecApp

alias secApp_over := LeanPool.StacksDenseSubsite.Extension.secApp_over

variable [i.Faithful]

alias comp_secArrow := LeanPool.StacksDenseSubsite.Extension.comp_secArrow

/-- The arrow from the value of a cartesian section to the glued object. -/
@[reducible] alias gluedLeg := LeanPool.StacksDenseSubsite.Extension.gluedLeg

alias gluedLeg_over := LeanPool.StacksDenseSubsite.Extension.gluedLeg_over

alias map_gluedLeg := LeanPool.StacksDenseSubsite.Extension.map_gluedLeg

/-- The objects are glued in the extension along the arrows from the objects of `C`. -/
theorem gluesObj [q.IsFibered] (E : S) : GluesObj (proj q i) (CostructuredArrow.toOver i E) :=
  LeanPool.StacksDenseSubsite.Extension.gluesObj E

end Obj

/-! ## The equivalence -/

section Main

variable [i.Full] [i.Faithful]

/-- The evaluation, as a functor over `C`. -/
@[reducible] alias evalBased := LeanPool.StacksDenseSubsite.Extension.evalBased

alias evalBased_isEquivOver := LeanPool.StacksDenseSubsite.Extension.evalBased_isEquivOver

/-- The extension of a stack over a dense subsite is a stack. -/
alias isDescentStack := LeanPool.StacksDenseSubsite.Extension.isDescentStack

end Main

end Extension

end Buffalo.Topos.Descent
