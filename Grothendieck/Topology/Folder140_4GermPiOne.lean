/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermCoverings
public import Mathlib.CategoryTheory.Groupoid
import Grothendieck.Attr

/-!
# Folder 140-4, pages 243 to 253: fundamental groups of germs of spaces

Page 243 defines `π₁(𝒮, T)`, for a morphism of germs `T → 𝒮` with `T` `1`-connected, as the group of
the automorphisms of the fibre functor `Rev(𝒮) → Rev(T) ≃ (Ens)`, the inverse image of coverings.
This file does not use the inverse images, and takes for fibre of a covering `E` of `𝒮` the set
`Hom_𝒮(T, E)` of the sections of its inverse image on `T`, as page 249 does to describe the
homomorphism (60). This functor is `fibre T`, defined for every germ `T` over `𝒮`; it is
isomorphic to the functor of page 243 when `T` is `1`-connected, by `Cov.fibreIso` in
`Folder140_4GermPullback`.

## Main results

* `piOne`: the group (50) in this form;
* `piOneEquiv`: (55), page 246, `π₁(𝒮, 𝒮~) ≃ Aut(𝒮~)`, for a covering `𝒮~` of `𝒮`. On the page it is
  a universal covering; this is not used;
* `kappa`: (60), pages 248 and 249, the homomorphism `K_x` from `Aut(D~)` to `π₁(𝒰, D~)`, for `D~`
  over `D` and a morphism `D → 𝒰`; on the page `D` is the residual germ `D_x*` of a surface at a
  point, `D~` one of its universal coverings, and `Aut(D~)` the module of orientation `T_x`;
  `kappaPi`: its form (61);
* `changeBase`, `changeBase_conj`: (63), page 250: the isomorphism of two fundamental groups defined
  by a choice (62), and its change by an inner automorphism;
* `loop`, `loop_conj`: (64), page 250: the homomorphism `T_x → π₁(𝒰, 𝒰~)` depends on the choice (62)
  only by an inner automorphism;
* `inducedFunctor_isEquivalence`: the argument for the equivalence (75) of page 253.

The groups of automorphisms are those of Mathlib, where the product `a * b` is « first `b`, then
`a` ». An automorphism `a` of `T` acts on `Hom_𝒮(T, E)` by the composition with `a⁻¹`.

That the group of `D_x*` is isomorphic to `ℤ` ((56), page 247) is in `Folder140_4GermPunctured`.
The groupoids of the germs of arcs ((66) to (81)) are in `Folder140_4GermArcs`,
`Folder140_4GermSectors` and `Folder140_4GermTangent`. The groupoid of the arcs of a circle, (82) to
(86bis), is in `Folder140_4Arcs` and `Folder140_4ArcsCircle`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 243–253,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Opposite

universe v u w

/-! ## The change of fibre functor -/

section Conj

variable {𝒞 : Type u} [Category.{v} 𝒞] {F F' : 𝒞}

/-- (63), page 250: an isomorphism of two fibre functors gives one of the fundamental groups. Here
for two objects of any category. -/
@[montpellier "140-4, 250"]
def changeBase (α : F ≅ F') : Aut F ≃* Aut F' := Aut.autMulEquivOfIso α

lemma changeBase_asIso (α : F ≅ F') (a : Aut F) :
    (changeBase α a).asIso = α.symm ≪≫ a.asIso ≪≫ α := rfl

/-- Page 250: the isomorphism (63) changes by an inner automorphism with the choice (62). -/
@[montpellier "140-4, 250"]
theorem changeBase_conj (α β : F ≅ F') (a : Aut F) :
    changeBase β a = MulAut.conj (Aut.of (α.symm ≪≫ β)) (changeBase α a) := by
  ext
  change β.inv ≫ a.asIso.hom ≫ β.hom =
    (β.inv ≫ α.hom) ≫ (α.inv ≫ a.asIso.hom ≫ α.hom) ≫ α.inv ≫ β.hom
  simp

end Conj

namespace Cov

open SpaceGerm

variable {𝒮 : SpaceGerm.{u}}

/-- The functor `E ↦ Hom_𝒮(T, E)` on the coverings of `𝒮`. -/
def fibre (T : Over 𝒮) : Cov 𝒮 ⥤ Type u := toOver ⋙ coyoneda.obj (op T)

/-- The group `π₁(𝒮, T)`, (50), page 243, as the group of the automorphisms of `fibre T`. -/
@[montpellier "140-4, 243"]
abbrev piOne (T : Over 𝒮) : Type (u + 1) := Aut (fibre T)

/-- The action of the automorphisms of `T` over `𝒮` on `fibre T`. -/
def precomp (T : Over 𝒮) : Aut T →* piOne T where
  toFun a := .of (Functor.isoWhiskerLeft toOver (coyoneda.mapIso a.asIso.symm.op))
  map_one' := by
    ext E f
    exact Category.id_comp f
  map_mul' a b := by
    ext E f
    exact Category.assoc a.asIso.inv b.asIso.inv f

/-- The action of `a` is the composition with `a⁻¹`. -/
lemma precomp_app (T : Over 𝒮) (a : Aut T) (E : Cov 𝒮) (f : T ⟶ toOver.obj E) :
    (precomp T a).asIso.hom.app E f = a.asIso.inv ≫ f := rfl

/-- (55), page 246: for a covering `X` of `𝒮`, the group `π₁(𝒮, X)` is that of the automorphisms of
`X`. The page takes for `X` a universal covering. -/
@[montpellier "140-4, 246"]
def piOneEquiv (X : Cov 𝒮) : Aut X ≃* piOne (toOver.obj X) :=
  MulEquiv.ofBijective ((precomp _).comp (toOver.mapAut X)) <| by
    constructor
    · intro a b h
      have h1 : toOver.map a.asIso.inv ≫ 𝟙 (toOver.obj X) =
          toOver.map b.asIso.inv ≫ 𝟙 (toOver.obj X) :=
        congrArg (fun c : piOne (toOver.obj X) => c.asIso.hom.app X (𝟙 (toOver.obj X))) h
      rw [Category.comp_id, Category.comp_id] at h1
      exact Aut.ext (Iso.ext ((Iso.inv_eq_inv a.asIso b.asIso).1 (toOver.map_injective h1)))
    · intro c
      let y : toOver.obj X ⟶ toOver.obj X := c.asIso.hom.app X (𝟙 (toOver.obj X))
      let z : toOver.obj X ⟶ toOver.obj X := c.asIso.inv.app X (𝟙 (toOver.obj X))
      have hy : ∀ (E : Cov 𝒮) (f : toOver.obj X ⟶ toOver.obj E),
          c.asIso.hom.app E f = y ≫ f := fun E f => by
        obtain ⟨f, rfl⟩ := toOver.map_surjective f
        have h := ConcreteCategory.congr_hom (c.asIso.hom.naturality f) (𝟙 (toOver.obj X))
        exact (congrArg (fun k => c.asIso.hom.app E k) (Category.id_comp _).symm).trans h
      have hz : ∀ (E : Cov 𝒮) (f : toOver.obj X ⟶ toOver.obj E),
          c.asIso.inv.app E f = z ≫ f := fun E f => by
        obtain ⟨f, rfl⟩ := toOver.map_surjective f
        have h := ConcreteCategory.congr_hom (c.asIso.inv.naturality f) (𝟙 (toOver.obj X))
        exact (congrArg (fun k => c.asIso.inv.app E k) (Category.id_comp _).symm).trans h
      have h1 : y ≫ z = 𝟙 _ := (hy X z).symm.trans
        (ConcreteCategory.congr_hom (c.asIso.inv_hom_id_app X) (𝟙 (toOver.obj X)))
      have h2 : z ≫ y = 𝟙 _ := (hz X y).symm.trans
        (ConcreteCategory.congr_hom (c.asIso.hom_inv_id_app X) (𝟙 (toOver.obj X)))
      refine ⟨.of (toOver.preimageIso ⟨z, y, h2, h1⟩), ?_⟩
      ext E f
      refine Eq.trans ?_ (hy E f).symm
      change toOver.map (toOver.preimage y) ≫ f = y ≫ f
      rw [toOver.map_preimage]

variable {𝒟 𝒰 : SpaceGerm.{u}} (i : 𝒟 ⟶ 𝒰)

/-- The homomorphism (60), pages 248 and 249, from the automorphisms of `D~` over `D` to
`π₁(𝒰, D~)`: an automorphism of `D~` acts on the sections over `D~` of the coverings of `𝒰`. -/
@[montpellier "140-4, 248", montpellier "140-4, 249"]
def kappa (T : Over 𝒟) : Aut T →* piOne ((Over.map i).obj T) :=
  (precomp _).comp ((Over.map i).mapAut T)

/-- (61), page 248: the homomorphism (60) as an arrow `π₁(D, D~) → π₁(𝒰, D~)`, for a covering `D~`
of `D`. -/
@[montpellier "140-4, 248"]
def kappaPi (X : Cov 𝒟) :
    piOne (toOver.obj X) →* piOne ((Over.map i).obj (toOver.obj X)) :=
  (kappa i _).comp ((toOver.mapAut X).comp (piOneEquiv X).symm.toMonoidHom)

/-- (64), page 250: the homomorphism from the automorphisms of `D~` to the group of a covering `𝒰~`
of `𝒰`, for a choice (62) of an isomorphism `α` of fibre functors. -/
@[montpellier "140-4, 250"]
def loop (T : Over 𝒟) (X : Cov 𝒰)
    (α : fibre ((Over.map i).obj T) ≅ fibre (toOver.obj X)) : Aut T →* Aut X :=
  (piOneEquiv X).symm.toMonoidHom.comp ((changeBase α).toMonoidHom.comp (kappa i T))

/-- Page 250: up to an inner automorphism, the homomorphism (64) does not depend on the choice
(62). It defines the exterior homomorphism (65). -/
@[montpellier "140-4, 250"]
theorem loop_conj (T : Over 𝒟) (X : Cov 𝒰)
    (α β : fibre ((Over.map i).obj T) ≅ fibre (toOver.obj X)) :
    ∃ c : Aut X, ∀ t, loop i T X β t = c * loop i T X α t * c⁻¹ := by
  refine ⟨(piOneEquiv X).symm (.of (α.symm ≪≫ β)), fun t => ?_⟩
  change (piOneEquiv X).symm (changeBase β (kappa i T t)) = _ * (piOneEquiv X).symm _ * _
  rw [changeBase_conj α β, MulAut.conj_apply, map_mul, map_mul, map_inv]
  rfl

end Cov

/-! ## The groupoid of the germs of arcs -/

/-- The argument for (75), page 253. The groupoid of the germs of arcs has the germs of arcs for
objects, and for arrows `γ → γ′` the isomorphisms of the universal coverings which they define. For
any nonempty set `A` and any map `o` from `A` to the objects of a connected groupoid `𝒢`, the
groupoid defined in this way is equivalent to `𝒢`. -/
@[montpellier "140-4, 253"]
theorem inducedFunctor_isEquivalence {A : Type w} [Nonempty A] {𝒢 : Type u} [Groupoid.{v} 𝒢]
    (h : ∀ x y : 𝒢, Nonempty (x ⟶ y)) (o : A → 𝒢) : (inducedFunctor o).IsEquivalence := by
  have : (inducedFunctor o).EssSurj := ⟨fun y => by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨f⟩ := h (o a) y
    exact ⟨a, ⟨asIso f⟩⟩⟩
  exact {}

end Grothendieck.Folder140_4Germs
