/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.CategoryTheory.CartesianGluing
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import LeanPool.StacksDenseSubsite.Converse

/-!
# Restriction of a stack to a dense subsite

Let `i : C ⥤ S` be a fully faithful functor and `p : X ⥤ S` a fibred category. The restriction of
`X` to `C` is the fibre product of `X` and `C` over `S`, a category over `C`. When `C` is a dense
subsite of `S`, the restriction of a stack is a stack. Conversely a fibred category over `S` is a
stack if its restriction is a stack and if the arrows and the objects are glued along the family
of all the arrows `i(U) ⟶ E`, for every object `E` of `S`.

## Main definitions

* `Restr`, `Restr.proj`: the restriction of a category over `S` to `C`.

## Main results

* `Restr.isCartesian_iff`: the cartesian arrows of the restriction;
* `IsDescentStack.restr`: the restriction of a stack is a stack;
* `isDescentStack_of_restr`: the converse, with gluing along the objects of `C`.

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

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {X : Type u₂}
  [Category.{v₂} X]

/-- The objects of the restriction to `C` of a category over `S`. -/
@[reducible] alias Restr := LeanPool.StacksDenseSubsite.Restr

abbrev Restr.base {p : X ⥤ S} {i : C ⥤ S} (self : Restr p i) :=
  @LeanPool.StacksDenseSubsite.Restr.base _ _ _ _ _ _ _ _ self

theorem Restr.isOver {p : X ⥤ S} {i : C ⥤ S} (self : Restr p i) :
    type_of% (@LeanPool.StacksDenseSubsite.Restr.isOver _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.Restr.isOver self

abbrev Restr.pt {p : X ⥤ S} {i : C ⥤ S} (self : Restr p i) :=
  @LeanPool.StacksDenseSubsite.Restr.pt _ _ _ _ _ _ _ _ self

@[reducible] alias Restr.instCategory := LeanPool.StacksDenseSubsite.Restr.instCategory
alias Restr.instIsFiberedProj := LeanPool.StacksDenseSubsite.Restr.instIsFiberedProj
alias Restr.mk := LeanPool.StacksDenseSubsite.Restr.mk

namespace Restr

variable {p : X ⥤ S} {i : C ⥤ S}

/-- The arrows of the restriction. -/
abbrev Hom (a b : Restr p i) :=
  LeanPool.StacksDenseSubsite.Restr.Hom a b

abbrev Hom.base {a b : Restr p i} (self : Hom a b) :=
  @LeanPool.StacksDenseSubsite.Restr.Hom.base _ _ _ _ _ _ _ _ _ _ self

theorem Hom.lift {a b : Restr p i} (self : Hom a b) :
    type_of% (@LeanPool.StacksDenseSubsite.Restr.Hom.lift _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.Restr.Hom.lift self

abbrev Hom.map {a b : Restr p i} (self : Hom a b) :=
  @LeanPool.StacksDenseSubsite.Restr.Hom.map _ _ _ _ _ _ _ _ _ _ self

alias Hom.ext := LeanPool.StacksDenseSubsite.Restr.Hom.ext
alias Hom.ext_iff := LeanPool.StacksDenseSubsite.Restr.Hom.ext_iff
alias Hom.mk := LeanPool.StacksDenseSubsite.Restr.Hom.mk

variable (p i)

/-- The projection of the restriction to `C`. -/
@[reducible] alias proj := LeanPool.StacksDenseSubsite.Restr.proj
alias proj_map := LeanPool.StacksDenseSubsite.Restr.proj_map
alias proj_obj := LeanPool.StacksDenseSubsite.Restr.proj_obj

/-- The projection of the restriction to `X`. -/
@[reducible] alias incl := LeanPool.StacksDenseSubsite.Restr.incl
alias incl_map := LeanPool.StacksDenseSubsite.Restr.incl_map
alias incl_obj := LeanPool.StacksDenseSubsite.Restr.incl_obj

variable {p i}

alias isHomLift_base := LeanPool.StacksDenseSubsite.Restr.isHomLift_base

alias lift_map := LeanPool.StacksDenseSubsite.Restr.lift_map

alias hom_ext := LeanPool.StacksDenseSubsite.Restr.hom_ext

/-- An arrow of the restriction, from an arrow of `X`. -/
@[reducible] alias homMk := LeanPool.StacksDenseSubsite.Restr.homMk

alias homMk_lift := LeanPool.StacksDenseSubsite.Restr.homMk_lift

section Cartesian

variable [p.IsFibered]

alias isCartesian_of_map := LeanPool.StacksDenseSubsite.Restr.isCartesian_of_map

theorem exists_cartesian {R T : C} (f : R ⟶ T) (b : Restr p i) (hb : b.base = T) :
    ∃ (a : Restr p i) (φ : a ⟶ b),
      (proj p i).IsCartesian f φ ∧ p.IsCartesian (i.map f) φ.map :=
  LeanPool.StacksDenseSubsite.Restr.exists_cartesian f b hb

alias isCartesian_map := LeanPool.StacksDenseSubsite.Restr.isCartesian_map

alias isCartesian_iff := LeanPool.StacksDenseSubsite.Restr.isCartesian_iff

/-! ## Cartesian sections of the restriction -/

variable {U : C} {I : Type u₃} [Category.{v₃} I] {P : I ⥤ Over U}

/-- The cartesian section of `X` given by a cartesian section of the restriction. -/
@[reducible] alias toBase := LeanPool.StacksDenseSubsite.Restr.toBase

/-- A gluing in the restriction gives a gluing in `X`. -/
@[reducible] alias toBaseGlue := LeanPool.StacksDenseSubsite.Restr.toBaseGlue

/-- The object of the restriction given by a gluing in `X`. -/
@[reducible] alias ofBaseGlue := LeanPool.StacksDenseSubsite.Restr.ofBaseGlue

/-- The functor to the restriction given by a cartesian section of `X`. -/
@[reducible] alias ofBaseFunctor := LeanPool.StacksDenseSubsite.Restr.ofBaseFunctor

/-- The cartesian section of the restriction given by a cartesian section of `X`. -/
@[reducible] alias ofBase := LeanPool.StacksDenseSubsite.Restr.ofBase

theorem toBase_ofBase (D : CartSection p (P ⋙ Over.post i)) : toBase (ofBase D) = D := rfl

alias gluesObj_iff := LeanPool.StacksDenseSubsite.Restr.gluesObj_iff

alias gluesHom_iff := LeanPool.StacksDenseSubsite.Restr.gluesHom_iff

end Cartesian

end Restr

/-! ## Dense subsites -/

section Dense

variable {p : X ⥤ S} {i : C ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology S}

/-- The arrows of `S` from the images of the objects of `C` cover. -/
alias covers_toOver := LeanPool.StacksDenseSubsite.covers_toOver

/-- The objects of `C` over `E` whose arrow to `E` is in the sieve `R`. -/
@[reducible] alias sieveObjects := LeanPool.StacksDenseSubsite.sieveObjects

alias covers_sieveObjects := LeanPool.StacksDenseSubsite.covers_sieveObjects

alias covers_post := LeanPool.StacksDenseSubsite.covers_post

alias instFaithfulCostructuredArrowOverCompToOverLeftSliceObjects :=
  LeanPool.StacksDenseSubsite.instFaithfulCostructuredArrowOverCompToOverLeftSliceObjects

alias instFaithfulCostructuredArrowOverCompToOverObjLeftSliceBase :=
  LeanPool.StacksDenseSubsite.instFaithfulCostructuredArrowOverCompToOverObjLeftSliceBase

alias instFaithfulOverObjPost_buffalo :=
  LeanPool.StacksDenseSubsite.instFaithfulOverObjPost_leanPool

alias instFullCostructuredArrowOverCompToOverLeftSliceObjects :=
  LeanPool.StacksDenseSubsite.instFullCostructuredArrowOverCompToOverLeftSliceObjects

alias instFullCostructuredArrowOverCompToOverObjLeftSliceBase :=
  LeanPool.StacksDenseSubsite.instFullCostructuredArrowOverCompToOverObjLeftSliceBase

alias instFullOverObjPostOfFaithful_buffalo :=
  LeanPool.StacksDenseSubsite.instFullOverObjPostOfFaithful_leanPool

/-- The restriction of a stack to a dense subsite is a stack. -/
theorem IsDescentStack.restr [i.Full] [i.Faithful] [i.IsDenseSubsite J K]
    (hp : IsDescentStack p K) : IsDescentStack (Restr.proj p i) J :=
  LeanPool.StacksDenseSubsite.IsDescentStack.restr hp

section Converse

variable [i.Full] [i.Faithful] [i.IsDenseSubsite J K] [p.IsFibered]
  {I : Type u₃} [Category.{v₃} I]

/-- The part over `i(U)` of a diagram of objects of `C`, as a diagram of objects of `C/U`. -/
@[reducible] alias sliceBase := LeanPool.StacksDenseSubsite.sliceBase

alias sliceBase_post := LeanPool.StacksDenseSubsite.sliceBase_post

alias covers_sliceBase := LeanPool.StacksDenseSubsite.covers_sliceBase

variable (hr : IsDescentStack (Restr.proj p i) J)

include hr in
/-- Gluing of arrows along a full covering diagram of objects of `C`. -/
theorem gluesHom_of_restr {E : S} (h : GluesHom p (CostructuredArrow.toOver i E))
    {P : I ⥤ CostructuredArrow i E} [P.Full] [P.Faithful]
    (hP : Covers K (P ⋙ CostructuredArrow.toOver i E)) :
    GluesHom p (P ⋙ CostructuredArrow.toOver i E) :=
  LeanPool.StacksDenseSubsite.gluesHom_of_restr hr h hP

/-- Gluing of objects along a full covering diagram of objects of `C`. -/
alias gluesObj_of_restr := LeanPool.StacksDenseSubsite.gluesObj_of_restr

/-- The part over `f` of a diagram of objects of `C`, as a diagram of objects of `C`. -/
@[reducible] alias sliceObjects := LeanPool.StacksDenseSubsite.sliceObjects

/-- A fibred category over `S` is a stack if its restriction to a dense subsite `C` is a stack
and if the arrows and the objects are glued along the objects of `C` over every object of `S`. -/
alias isDescentStack_of_restr := LeanPool.StacksDenseSubsite.isDescentStack_of_restr

end Converse

end Dense

end Buffalo.Topos.Descent
