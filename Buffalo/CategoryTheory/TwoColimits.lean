/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TwoLimits
import Grothendieck.Attr

/-!
# The theory represented by a 2-colimit

`D` is a class of limits and colimits, `Ψ` a pseudofunctor from the 1-category `K` to categories,
with values in `Cat_D` and transition functors in `Cat_D`.

## Main results

* `cohomPseudo`: the pseudofunctor `k ↦ Hom_D(Ψ(k), E)` on `Kᵒᵖ`: the diagram of the theories
  represented by the `Ψ(k)`, computed at `E`;
* `IsTwoColimit`: `X`, with a pseudo-cocone `ξ`, is the 2-colimit of `Ψ` in `Cat_D` if
  `Hom_D(X, E) ⥤ 2-lim Hom_D(Ψ(k), E)` is an equivalence for every `E` of `Cat_D`, that is, if it
  represents the 2-limit of the theories;
* `IsBicolimitD.isTwoColimit`: for a strict diagram, the 2-colimits of
  `Buffalo.CategoryTheory.RelativeLimits`, defined by functors on the Grothendieck construction,
  have this property.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:12:18, 9:17:10, 9:21:06, and
  video `4gynb9uTEE4`, 1:57:30
-/

@[expose] public section

universe w t v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Opposite Functor Bicategory
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable (D : ShapeClass.{w, t}) {K : Type u₁} [Category.{v₁} K]
  (Ψ : LocallyDiscrete K ⥤ᵖ Cat.{v, u})
  (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor D (transition Ψ f))

section Pseudo

variable (E : Type u₂) [Category.{v₂} E]

/-- The transition functor `Hom_D(Ψ(j), E) ⥤ Hom_D(Ψ(i), E)` of `f : i ⟶ j`. -/
@[simps]
def cohomMap {i j : K} (f : i ⟶ j) : DFunctor D (Ψ.obj ⟨j⟩) E ⥤ DFunctor D (Ψ.obj ⟨i⟩) E where
  obj G := ⟨transition Ψ f ⋙ G.obj, (hΨ f).comp D G.property⟩
  map τ := ObjectProperty.homMk (Functor.whiskerLeft (transition Ψ f) τ.hom)

/-- The unit isomorphism. -/
def cohomMapId (j : K) : cohomMap D Ψ hΨ E (𝟙 j) ≅ 𝟭 (DFunctor D (Ψ.obj ⟨j⟩) E) :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerRight (Cat.Hom.toNatIso (Ψ.mapId ⟨j⟩)) G.obj)) (fun τ => by
      ext r
      exact (τ.hom.naturality ((Ψ.mapId ⟨j⟩).hom.toNatTrans.app r)).symm)

/-- The composition isomorphism. -/
def cohomMapComp {i j l : K} (f : i ⟶ j) (g : j ⟶ l) :
    cohomMap D Ψ hΨ E (f ≫ g) ≅ cohomMap D Ψ hΨ E g ⋙ cohomMap D Ψ hΨ E f :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerRight (Cat.Hom.toNatIso (Ψ.mapComp f.toLoc g.toLoc)) G.obj)) (fun τ => by
      ext r
      exact (τ.hom.naturality ((Ψ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app r)).symm)

theorem cohomMap_eqToHom {i j : K} {f f' : i ⟶ j} (p : f = f') (G : DFunctor D (Ψ.obj ⟨j⟩) E)
    (r : Ψ.obj ⟨i⟩) (h : (cohomMap D Ψ hΨ E f).toCatHom = (cohomMap D Ψ hΨ E f').toCatHom)
    (h' : Ψ.map f.toLoc = Ψ.map f'.toLoc) :
    ((eqToHom h).toNatTrans.app G).hom.app r = G.obj.map ((eqToHom h').toNatTrans.app r) := by
  subst p
  exact (G.obj.map_id _).symm

theorem map₂_assoc_inv {a b c d : LocallyDiscrete K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Ψ.map₂ (α_ f g h).inv = (Ψ.mapComp f (g ≫ h)).hom ≫ Ψ.map f ◁ (Ψ.mapComp g h).hom ≫
      (α_ (Ψ.map f) (Ψ.map g) (Ψ.map h)).inv ≫ (Ψ.mapComp f g).inv ▷ Ψ.map h ≫
        (Ψ.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (Ψ.map₂ (α_ f g h).hom), ← Ψ.map₂_comp, Iso.hom_inv_id, Ψ.map₂_id,
    Ψ.map₂_associator]
  simp

omit [Category.{v₁} K] in
theorem map_comp₄ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B)
    {x y z s o : A} (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ s) (d : s ⟶ o) :
    G.map a ≫ G.map b ≫ 𝟙 _ ≫ G.map c ≫ G.map d = G.map (a ≫ b ≫ c ≫ d) := by simp

omit [Category.{v₁} K] in
theorem map_comp₂ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B)
    {x y z : A} (a : x ⟶ y) (b : y ⟶ z) :
    G.map a ≫ G.map b ≫ 𝟙 _ = G.map (a ≫ b) := by simp

/-- The associativity, evaluated at an object. -/
theorem assoc_app {a b c d : K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (r : Ψ.obj ⟨a⟩)
    (p : f ≫ g ≫ h = (f ≫ g) ≫ h) :
    (Ψ.mapComp f.toLoc (g ≫ h).toLoc).hom.toNatTrans.app r ≫
      (Ψ.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((transition Ψ f).obj r) ≫
        (transition Ψ h).map ((Ψ.mapComp f.toLoc g.toLoc).inv.toNatTrans.app r) ≫
          (Ψ.mapComp (f ≫ g).toLoc h.toLoc).inv.toNatTrans.app r =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((map₂_assoc_inv Ψ f.toLoc g.toLoc h.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₄ (𝟭 _) _ _ _ _).symm

theorem comp_id_app {a b : K} (f : a ⟶ b) (r : Ψ.obj ⟨a⟩) (p : f ≫ 𝟙 b = f) :
    (Ψ.mapComp f.toLoc (𝟙 b).toLoc).hom.toNatTrans.app r ≫
      (Ψ.mapId ⟨b⟩).hom.toNatTrans.app ((transition Ψ f).obj r) =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((Ψ.map₂_right_unitor f.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₂ (𝟭 _) _ _).symm

theorem id_comp_app {a b : K} (f : a ⟶ b) (r : Ψ.obj ⟨a⟩) (p : 𝟙 a ≫ f = f) :
    (Ψ.mapComp (𝟙 a).toLoc f.toLoc).hom.toNatTrans.app r ≫
      (transition Ψ f).map ((Ψ.mapId ⟨a⟩).hom.toNatTrans.app r) =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((Ψ.map₂_left_unitor f.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₂ (𝟭 _) _ _).symm

/-- The pseudofunctor `k ↦ Hom_D(Ψ(k), E)` on `Kᵒᵖ`: the values at `E` of the theories represented
by the `Ψ(k)`. -/
def cohomPseudo : LocallyDiscrete Kᵒᵖ ⥤ᵖ Cat.{max u v₂, max u v u₂ v₂} :=
  LocallyDiscrete.mkPseudofunctor (fun k => Cat.of (DFunctor D (Ψ.obj ⟨k.unop⟩) E))
    (fun f => (cohomMap D Ψ hΨ E f.unop).toCatHom)
    (fun k => Cat.Hom.isoMk (cohomMapId D Ψ hΨ E k.unop))
    (fun f g => Cat.Hom.isoMk (cohomMapComp D Ψ hΨ E g.unop f.unop))
    (fun {_ _ _ _} f g h => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : h.unop ≫ g.unop ≫ f.unop = (h.unop ≫ g.unop) ≫ f.unop := (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₄ G.obj _ _ _ _).trans
        (congrArg G.obj.map (assoc_app Ψ h.unop g.unop f.unop r p)))
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : f.unop ≫ 𝟙 _ = f.unop := Category.comp_id _
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₂ G.obj _ _).trans (congrArg G.obj.map (comp_id_app Ψ f.unop r p)))
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : 𝟙 _ ≫ f.unop = f.unop := Category.id_comp _
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₂ G.obj _ _).trans (congrArg G.obj.map (id_comp_app Ψ f.unop r p)))

end Pseudo

end

end Buffalo.RelativeLimits
