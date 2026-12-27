/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder140_2MultigaloisPoints
import Grothendieck.Attr

/-!
# Topoi all of whose objects are locally constant (folder 140-2, page 5)

Page 5, prop. 1.1, asks for the equivalence of a) `ℰ` is a topos and each object of `ℰ` is locally
constant, and b) `ℰ` is equivalent to a category `Ĉ`, `C` a groupoid. The page says that b) ⇒ a) is
immediate, and that it is « moins sûr » for a) ⇒ b), for which it may be necessary to suppose `ℰ`
locally connected with enough points.

We define the locally constant objects of the topos `Ĉ` of the presheaves on a small category `C`
and prove

* `isLocallyConstant_of_groupoid`: b) ⇒ a), for `ℰ = Ĉ` with `C` a groupoid;
* `prop_1_1_a`: for the topoi of presheaves the two conditions are equivalent: each object of `Ĉ` is
  locally constant if and only if `C` is a groupoid.

The implication a) ⇒ b) for any topos is not treated: it stays as open as on the page.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*), p. 5, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Multigalois

open CategoryTheory Opposite

universe u

variable {C : Type u} [Category.{u} C]

/-- The object `T` of `Ĉ` is constant over `U`: `U × T`, as an object over `U`, is isomorphic to
`U × I` for a set `I`. -/
def IsConstantOver (U T : Cᵒᵖ ⥤ Type u) : Prop :=
  ∃ I : Type u, Nonempty (Over.mk (Y := FunctorToTypes.prod U T) FunctorToTypes.prod.fst ≅
    Over.mk (Y := FunctorToTypes.prod U ((Functor.const _).obj I)) FunctorToTypes.prod.fst)

/-- The object `T` of the topos `Ĉ` is locally constant: it is constant over the objects `U_i` of a
family which covers the final object. In `Ĉ` this means that for each `c` some `U_i(c)` is not
empty. -/
@[montpellier "140-2, 5"]
def IsLocallyConstant (T : Cᵒᵖ ⥤ Type u) : Prop :=
  ∃ (ι : Type u) (U : ι → Cᵒᵖ ⥤ Type u), (∀ c, ∃ i, Nonempty ((U i).obj c)) ∧
    ∀ i, IsConstantOver (U i) T

/-- A locally constant presheaf transforms each map of `C` into a bijection. -/
theorem IsLocallyConstant.bijective {T : Cᵒᵖ ⥤ Type u} (h : IsLocallyConstant T) {c d : Cᵒᵖ}
    (f : c ⟶ d) : Function.Bijective (T.map f) := by
  obtain ⟨ι, U, hU, hT⟩ := h
  obtain ⟨i, ⟨u⟩⟩ := hU c
  obtain ⟨I, ⟨e⟩⟩ := hT i
  -- the bijections `T(x) ≃ I` given by the elements of `U(x)`
  let a (x : Cᵒᵖ) (v : (U i).obj x) (t : T.obj x) : I := (e.hom.left.app x (v, t)).2
  let b (x : Cᵒᵖ) (v : (U i).obj x) (z : I) : T.obj x := (e.inv.left.app x (v, z)).2
  have h1 : ∀ x v t, (e.hom.left.app x (v, t)).1 = v := fun x v t =>
    congrArg (fun k => k.app x (v, t)) (Over.w e.hom)
  have h2 : ∀ x v z, (e.inv.left.app x (v, z)).1 = v := fun x v z =>
    congrArg (fun k => k.app x (v, z)) (Over.w e.inv)
  have hba : ∀ x v t, b x v (a x v t) = t := fun x v t => by
    have h3 : e.inv.left.app x (e.hom.left.app x (v, t)) = (v, t) :=
      congrArg (fun k => k.left.app x (v, t)) e.hom_inv_id
    have h4 : e.hom.left.app x (v, t) = (v, a x v t) := Prod.ext (h1 x v t) rfl
    rw [h4] at h3
    exact congrArg Prod.snd h3
  have hab : ∀ x v z, a x v (b x v z) = z := fun x v z => by
    have h3 : e.hom.left.app x (e.inv.left.app x (v, z)) = (v, z) :=
      congrArg (fun k => k.left.app x (v, z)) e.inv_hom_id
    have h4 : e.inv.left.app x (v, z) = (v, b x v z) := Prod.ext (h2 x v z) rfl
    rw [h4] at h3
    exact congrArg Prod.snd h3
  have hf : ∀ t, a d ((U i).map f u) (T.map f t) = a c u t := fun t => by
    have h3 := congrArg (fun k => k (u, t)) (e.hom.left.naturality f)
    exact congrArg Prod.snd h3
  have hT : T.map f = b d ((U i).map f u) ∘ a c u := funext fun t => by
    rw [Function.comp_apply, ← hf, hba]
  rw [hT]
  exact (Function.bijective_iff_has_inverse.2 ⟨a d _, hab d _, hba d _⟩).comp
    (Function.bijective_iff_has_inverse.2 ⟨b c _, hba c _, hab c _⟩)

/-- **Page 5**, prop. 1.1, b) ⇒ a), for the topos `Ĉ`: if `C` is a groupoid, each object of `Ĉ` is
locally constant. The representable presheaves cover the final object, and each object is constant
over them. -/
@[montpellier "140-2, 5"]
theorem isLocallyConstant_of_groupoid {C : Type u} [Groupoid.{u} C] (T : Cᵒᵖ ⥤ Type u) :
    IsLocallyConstant T :=
  ⟨C, fun c => yoneda.obj c, fun c => ⟨c.unop, ⟨𝟙 _⟩⟩, fun c =>
    constant_of_representableBy (Functor.RepresentableBy.yoneda c)
      (Over.mk (Y := FunctorToTypes.prod (yoneda.obj c) T) FunctorToTypes.prod.fst)⟩

/-- **Page 5**, prop. 1.1, a) ⇔ b), for the topoi of presheaves: each object of `Ĉ` is locally
constant if and only if `C` is a groupoid. The page asserts it for any topos, and is less sure of
a) ⇒ b), which is not proved here in this generality. -/
@[montpellier "140-2, 5"]
theorem prop_1_1_a :
    (∀ T : Cᵒᵖ ⥤ Type u, IsLocallyConstant T) ↔ ∀ {c d : C} (f : c ⟶ d), IsIso f := by
  constructor
  · intro h c d f
    refine (isIso_iff_coyoneda_map_bijective f).2 fun x => ?_
    exact (h (yoneda.obj x)).bijective f.op
  · intro h T
    let _ : Groupoid C := Groupoid.ofIsIso h
    exact isLocallyConstant_of_groupoid T

end Grothendieck.Folder140_2Multigalois
