/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import LeanPool.StacksDenseSubsite.Gluing

/-!
# Gluing cartesian sections of a fibred category

Let `p : X ⥤ S` be a fibred category and `P : I ⥤ S/E` a diagram of objects over `E`. A cartesian
section of `p` over `P` is a functor `F : I ⥤ X` over `S` whose arrows are cartesian; it is glued
by an object over `E` with cartesian arrows from the objects `F a`. When `P` is the inclusion of a
covering sieve, the cartesian sections are the descent data, and `p` is a stack when the objects
and the arrows can be glued along every covering sieve. This is the form of the definition of a
stack which compares the category over `E` with the category of the cartesian sections over a
covering sieve of `E`.

We compare the gluing along several diagrams, and we show that a stack has the gluing property for
every full subcategory of `S/E` which covers.

## Main definitions

* `CartSection`, `CartSection.Glue`: a cartesian section over a diagram, and a gluing of it;
* `GluesHom`, `GluesObj`: the arrows, or the objects, are glued along a diagram;
* `IsDescentStack`: the stacks over a site.

## Main results

* `GluesHom.isCartesian`: an arrow which is locally cartesian is cartesian;
* `GluesHom.trans`, `GluesObj.trans`, `GluesHom.refine`, `GluesObj.refine`: change of diagram;
* `IsDescentStack.gluesHom`, `IsDescentStack.gluesObj`: gluing along a full covering diagram.

The proofs are in lean-pool, project `StacksDenseSubsite`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:44:33
* J. Giraud, *Cohomologie non abélienne*, II, 1.2
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory

namespace Buffalo.Topos.Descent

variable {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X]

/-! ## Lifts through cartesian arrows -/

section Lift

variable {p : X ⥤ S} [p.IsFibered]

/-- The factorisation of an arrow through a cartesian arrow. -/
@[reducible] alias lift := LeanPool.StacksDenseSubsite.lift

alias lift_over := LeanPool.StacksDenseSubsite.lift_over

alias lift_fac := LeanPool.StacksDenseSubsite.lift_fac
alias lift_fac_assoc := LeanPool.StacksDenseSubsite.lift_fac_assoc

/-- Two arrows over the same arrow are equal if they are equal after a cartesian arrow. -/
alias cart_ext := LeanPool.StacksDenseSubsite.cart_ext

/-- If `φ ≫ ψ` and `ψ` are cartesian, then `φ` is cartesian. -/
alias cart_of_comp := LeanPool.StacksDenseSubsite.cart_of_comp

alias lift_cart := LeanPool.StacksDenseSubsite.lift_cart

end Lift

/-! ## Cartesian sections -/

section Sections

variable (p : X ⥤ S) {E : S} {I : Type u₃} [Category.{v₃} I]

/-- A cartesian section of `p` over the diagram `P` of objects over `E`. -/
@[reducible] alias CartSection := LeanPool.StacksDenseSubsite.CartSection

variable {p} in
abbrev CartSection.F {P : I ⥤ Over E} (self : CartSection p P) :=
  @LeanPool.StacksDenseSubsite.CartSection.F _ _ _ _ _ _ _ _ _ self

variable {p} in
theorem CartSection.cart {P : I ⥤ Over E} (self : CartSection p P) :
    type_of% (@LeanPool.StacksDenseSubsite.CartSection.cart _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.CartSection.cart self

alias CartSection.mk := LeanPool.StacksDenseSubsite.CartSection.mk

variable {p} {P : I ⥤ Over E}

theorem CartSection.over_left (D : CartSection p P) (a : I) :
    p.obj (D.F.obj a) = (P.obj a).left := LeanPool.StacksDenseSubsite.CartSection.over_left D a

/-- A gluing of a cartesian section: an object over `E` with compatible cartesian arrows. -/
abbrev CartSection.Glue (D : CartSection p P) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue D

theorem CartSection.Glue.cart {D : CartSection p P} (self : CartSection.Glue D) :
    type_of% (@LeanPool.StacksDenseSubsite.CartSection.Glue.cart _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.cart self

theorem CartSection.Glue.isOver {D : CartSection p P} (self : CartSection.Glue D) :
    type_of% (@LeanPool.StacksDenseSubsite.CartSection.Glue.isOver _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.isOver self

abbrev CartSection.Glue.leg {D : CartSection p P} (self : CartSection.Glue D) :=
  @LeanPool.StacksDenseSubsite.CartSection.Glue.leg _ _ _ _ _ _ _ _ _ _ self

abbrev CartSection.Glue.pt {D : CartSection p P} (self : CartSection.Glue D) :=
  @LeanPool.StacksDenseSubsite.CartSection.Glue.pt _ _ _ _ _ _ _ _ _ _ self

theorem CartSection.Glue.w {D : CartSection p P} (self : CartSection.Glue D) :
    type_of% (@LeanPool.StacksDenseSubsite.CartSection.Glue.w _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.w self

alias CartSection.Glue.mk := LeanPool.StacksDenseSubsite.CartSection.Glue.mk

variable (p P)

/-- The objects are glued along the diagram `P`. -/
@[reducible] alias GluesObj := LeanPool.StacksDenseSubsite.GluesObj

/-- The arrows are glued along the diagram `P`. -/
@[reducible] alias GluesHom := LeanPool.StacksDenseSubsite.GluesHom

variable {p P}

/-- Two arrows from a glued object are equal if they are equal on the pieces. -/
theorem GluesHom.ext (hP : GluesHom p P) {D : CartSection p P} (c : D.Glue) {E' : S}
    {g : E ⟶ E'} {w : X} {φ ψ : c.pt ⟶ w} (hφ : p.IsHomLift g φ) (hψ : p.IsHomLift g ψ)
    (h : ∀ a, c.leg a ≫ φ = c.leg a ≫ ψ) : φ = ψ :=
  LeanPool.StacksDenseSubsite.GluesHom.ext hP c hφ hψ h

/-- It is enough to glue the arrows over the identity. -/
theorem GluesHom.of_id [p.IsFibered]
    (h : ∀ (D : CartSection p P) (c : D.Glue) ⦃w : X⦄ (_ : p.obj w = E)
      (β : ∀ a, D.F.obj a ⟶ w), (∀ a, p.IsHomLift (P.obj a).hom (β a)) →
      (∀ {a b : I} (h : a ⟶ b), D.F.map h ≫ β b = β a) →
      ∃! φ : c.pt ⟶ w, p.IsHomLift (𝟙 E) φ ∧ ∀ a, c.leg a ≫ φ = β a) : GluesHom p P :=
  LeanPool.StacksDenseSubsite.GluesHom.of_id h

/-- An arrow which is locally cartesian is cartesian. -/
theorem GluesHom.isCartesian [p.IsFibered] (hP : GluesHom p P) {D : CartSection p P} (c : D.Glue)
    {E' : S} {g : E ⟶ E'} {w : X} {φ : c.pt ⟶ w} (hφ : p.IsHomLift g φ)
    (h : ∀ a, p.IsCartesian ((P.obj a).hom ≫ g) (c.leg a ≫ φ)) : p.IsCartesian g φ :=
  LeanPool.StacksDenseSubsite.GluesHom.isCartesian hP c hφ h

/-- The cartesian section given by the inverse images of an object. -/
noncomputable abbrev CartSection.ofObj [p.IsFibered] (P : I ⥤ Over E) {y : X} (hy : p.obj y = E) :
    CartSection p P := LeanPool.StacksDenseSubsite.CartSection.ofObj P hy

/-- An object glues the section of its inverse images. -/
@[reducible] alias CartSection.ofObjGlue := LeanPool.StacksDenseSubsite.CartSection.ofObjGlue

/-- Composition of a cartesian section with a functor. -/
abbrev CartSection.precomp {I' : Type u₄} [Category.{v₄} I'] (D : CartSection p P) (K : I' ⥤ I) :
    CartSection p (K ⋙ P) := LeanPool.StacksDenseSubsite.CartSection.precomp D K
alias CartSection.precomp_F := LeanPool.StacksDenseSubsite.CartSection.precomp_F

/-- Composition of a gluing with a functor. -/
abbrev CartSection.Glue.precomp {I' : Type u₄} [Category.{v₄} I'] {D : CartSection p P} (c : D.Glue)
    (K : I' ⥤ I) : (D.precomp K).Glue := LeanPool.StacksDenseSubsite.CartSection.Glue.precomp c K
alias CartSection.Glue.precomp_leg := LeanPool.StacksDenseSubsite.CartSection.Glue.precomp_leg
alias CartSection.Glue.precomp_pt := LeanPool.StacksDenseSubsite.CartSection.Glue.precomp_pt

alias slice_w := LeanPool.StacksDenseSubsite.slice_w

/-- The objects of the diagram `P` over an object `f` over `E`. -/
@[reducible] alias slice := LeanPool.StacksDenseSubsite.slice

/-- The restriction of a cartesian section to the objects over `f`. -/
abbrev CartSection.slice (D : CartSection p P) (f : Over E) : CartSection p (slice P f) :=
  LeanPool.StacksDenseSubsite.CartSection.slice D f

section SliceGlue

variable [p.IsFibered] {D : CartSection p P} (c : D.Glue) {f : Over E} {z : X} {l : z ⟶ c.pt}
  (hl : p.IsCartesian f.hom l)

omit [p.IsFibered] in
theorem CartSection.Glue.leg_cart {a : I} (m : P.obj a ⟶ f) :
    p.IsCartesian (m.left ≫ f.hom) (c.leg a) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.leg_cart c m

/-- The factorisation of a leg through a cartesian arrow. -/
noncomputable abbrev CartSection.Glue.sliceLeg {a : I} (m : P.obj a ⟶ f) : D.F.obj a ⟶ z :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.sliceLeg c hl m

theorem CartSection.Glue.sliceLeg_cart {a : I} (m : P.obj a ⟶ f) :
    p.IsCartesian m.left (c.sliceLeg hl m) :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.sliceLeg_cart c hl m

theorem CartSection.Glue.sliceLeg_fac {a : I} (m : P.obj a ⟶ f) :
    c.sliceLeg hl m ≫ l = c.leg a :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.sliceLeg_fac c hl m
alias CartSection.Glue.sliceLeg_fac_assoc :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.sliceLeg_fac_assoc

theorem CartSection.Glue.map_sliceLeg {a b : I} (h : a ⟶ b) (m : P.obj a ⟶ f)
    (n : P.obj b ⟶ f) (e : P.map h ≫ n = m) : D.F.map h ≫ c.sliceLeg hl n = c.sliceLeg hl m :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.map_sliceLeg c hl h m n e

/-- An object over `f` with a cartesian arrow to a glued object glues the section over `f`. -/
noncomputable abbrev CartSection.Glue.slice : (D.slice f).Glue :=
  LeanPool.StacksDenseSubsite.CartSection.Glue.slice c hl

end SliceGlue

/-! ## Change of diagram -/

section Change

variable [p.IsFibered] {B : Type u₄} [Category.{v₄} B] {Q : B ⥤ Over E}

/-- Gluing of arrows: if the arrows are glued along `Q`, and along the part of `P` over each
object of `Q`, they are glued along `P`. -/
theorem GluesHom.trans (hQ : GluesHom p Q) (hs : ∀ b, GluesHom p (slice P (Q.obj b)))
    (j : I ⥤ B) (θ : P ⟶ j ⋙ Q) : GluesHom p P :=
  LeanPool.StacksDenseSubsite.GluesHom.trans hQ hs j θ

/-- Gluing of objects: a cartesian section over `P` whose restrictions over the objects of `Q`
are glued is glued, if the objects are glued along `Q`. -/
theorem GluesObj.trans (hQ : GluesObj p Q) (hs : ∀ b, GluesHom p (slice P (Q.obj b)))
    (j : I ⥤ B) (θ : P ⟶ j ⋙ Q) (D : CartSection p P)
    (hD : ∀ b, Nonempty (D.slice (Q.obj b)).Glue) : Nonempty D.Glue :=
  LeanPool.StacksDenseSubsite.GluesObj.trans hQ hs j θ D hD

variable {J : Type u₄} [Category.{v₄} J] (K : J ⥤ I) [P.Full] [P.Faithful]

omit [p.IsFibered] in
theorem CartSection.map_preimage_w (D : CartSection p P) {a b i : I} (h : a ⟶ b)
    (m : P.obj a ⟶ P.obj i) (n : P.obj b ⟶ P.obj i) (e : P.map h ≫ n = m) :
    D.F.map h ≫ D.F.map (P.preimage n) = D.F.map (P.preimage m) :=
  LeanPool.StacksDenseSubsite.CartSection.map_preimage_w D h m n e

/-- The object `D.F.obj i` glues the restriction of `D` to the objects over `P.obj i`. -/
noncomputable abbrev CartSection.selfGlue (D : CartSection p P) (i : I) :
    ((D.precomp K).slice (P.obj i)).Glue := LeanPool.StacksDenseSubsite.CartSection.selfGlue K D i

/-- Gluing of arrows along a diagram, from the gluing along a finer diagram. -/
theorem GluesHom.refine (hK : GluesHom p (K ⋙ P))
    (hs : ∀ i, GluesHom p (slice (K ⋙ P) (P.obj i))) : GluesHom p P :=
  LeanPool.StacksDenseSubsite.GluesHom.refine K hK hs

/-- Gluing of objects along a diagram, from the gluing along a finer diagram. -/
theorem GluesObj.refine (hK : GluesObj p (K ⋙ P))
    (hs : ∀ i, GluesHom p (slice (K ⋙ P) (P.obj i))) : GluesObj p P :=
  LeanPool.StacksDenseSubsite.GluesObj.refine K hK hs

end Change

end Sections

/-! ## Stacks -/

section Stack

variable (p : X ⥤ S) (K : GrothendieckTopology S) {E : S} {I : Type u₃} [Category.{v₃} I]

/-- The diagram of the objects of a sieve. -/
@[reducible] alias sieveDiagram := LeanPool.StacksDenseSubsite.sieveDiagram

/-- A stack over a site: a fibred category in which the arrows and the objects are glued along
the covering sieves. -/
@[reducible] alias IsDescentStack := LeanPool.StacksDenseSubsite.IsDescentStack

variable {p} {K} in
theorem IsDescentStack.gluesHom (self : IsDescentStack p K) :
    type_of% (@LeanPool.StacksDenseSubsite.IsDescentStack.gluesHom _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsDescentStack.gluesHom self

variable {p} {K} in
theorem IsDescentStack.gluesObj (self : IsDescentStack p K) :
    type_of% (@LeanPool.StacksDenseSubsite.IsDescentStack.gluesObj _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsDescentStack.gluesObj self

variable {p} {K} in
theorem IsDescentStack.isFibered (self : IsDescentStack p K) :
    type_of% (@LeanPool.StacksDenseSubsite.IsDescentStack.isFibered _ _ _ _ _ _ self) :=
  LeanPool.StacksDenseSubsite.IsDescentStack.isFibered self

alias IsDescentStack.mk := LeanPool.StacksDenseSubsite.IsDescentStack.mk

/-- The arrows to `f` which factor through an object of the diagram `P`. -/
@[reducible] alias sieveOf := LeanPool.StacksDenseSubsite.sieveOf

/-- The diagram `P` covers every object over `E`. -/
@[reducible] alias Covers := LeanPool.StacksDenseSubsite.Covers

variable {p K} {P : I ⥤ Over E}

theorem Covers.slice (h : Covers K P) (f : Over E) : Covers K (slice P f) :=
  LeanPool.StacksDenseSubsite.Covers.slice h f

alias instFaithfulCostructuredArrowOverLeftSlice :=
  LeanPool.StacksDenseSubsite.instFaithfulCostructuredArrowOverLeftSlice

alias instFullCostructuredArrowOverLeftSlice :=
  LeanPool.StacksDenseSubsite.instFullCostructuredArrowOverLeftSlice

/-- Two arrows of a stack are equal if they are equal over a covering sieve. -/
theorem IsDescentStack.hom_ext (hp : IsDescentStack p K) {E' : S} {g : E ⟶ E'} {z w : X}
    {u v : z ⟶ w} (hu : p.IsHomLift g u) (hv : p.IsHomLift g v) {T : Sieve E} (hT : T ∈ K E)
    (h : ∀ ⦃W : S⦄ (t : W ⟶ E), T t → ∀ ⦃z' : X⦄ (l : z' ⟶ z), p.IsCartesian t l →
      l ≫ u = l ≫ v) : u = v := LeanPool.StacksDenseSubsite.IsDescentStack.hom_ext hp hu hv hT h

variable [P.Full] [P.Faithful]

omit [P.Faithful] in
/-- In a stack the arrows are glued along the full covering diagrams. -/
theorem IsDescentStack.gluesHom_of_covers (hp : IsDescentStack p K) (hP : Covers K P) :
    GluesHom p P := LeanPool.StacksDenseSubsite.IsDescentStack.gluesHom_of_covers hp hP

/-- In a stack the objects are glued along the full covering diagrams. -/
theorem IsDescentStack.gluesObj_of_covers (hp : IsDescentStack p K) (hP : Covers K P) :
    GluesObj p P := LeanPool.StacksDenseSubsite.IsDescentStack.gluesObj_of_covers hp hP

end Stack

end Buffalo.Topos.Descent
