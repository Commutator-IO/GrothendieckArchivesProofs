/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Localization.Construction
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the 2-colimit of a system of small categories

Let `F` be a pseudofunctor from a category `I` to the 2-category of categories, and `∫ F` its
cofibred category over `I` (the Grothendieck construction). The 2-colimit of `F` is obtained from
`∫ F` by inverting the cocartesian arrows: the functors `(∫ F)[W⁻¹] ⥤ D` are the 2-cocones with
vertex `D`.

## Main definitions

* `TwoCocone F D`: the 2-cocones with vertex `D`, that is the pseudonatural transformations from
  `F` to the constant pseudofunctor `D`, written with their components;
* `cocartesian F`: the arrows of `∫ F` whose component in the fibre is an isomorphism.

## Main results

* `functorsInvertingEquiv`: the functors `∫ F ⥤ D` inverting the cocartesian arrows are the
  2-cocones;
* `twoColimitEquiv`: the universal property of the localization.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Bicategory

namespace Buffalo.Bicat

open Pseudofunctor

variable {I : Type u₁} [Category.{v₁} I] (F : LocallyDiscrete I ⥤ᵖ Cat.{v₂, u₂})
  (D : Type u₃) [Category.{v₃} D]

/-- A 2-cocone under `F` with vertex `D`: functors `F(i) ⥤ D`, with isomorphisms which compare them
along the arrows of `I`, compatible with the identities and the compositions. -/
structure TwoCocone where
  /-- The components. -/
  app (i : I) : F.obj ⟨i⟩ ⥤ D
  /-- The comparison isomorphisms. -/
  iso {i j : I} (f : i ⟶ j) (x : F.obj ⟨i⟩) :
    (app i).obj x ≅ (app j).obj ((F.map f.toLoc).toFunctor.obj x)
  naturality {i j : I} (f : i ⟶ j) {x y : F.obj ⟨i⟩} (φ : x ⟶ y) :
    (app i).map φ ≫ (iso f y).hom = (iso f x).hom ≫ (app j).map ((F.map f.toLoc).toFunctor.map φ)
  iso_id (i : I) (x : F.obj ⟨i⟩) :
    (iso (𝟙 i) x).hom ≫ (app i).map ((F.mapId ⟨i⟩).hom.toNatTrans.app x) = 𝟙 _
  iso_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj ⟨i⟩) :
    (iso (f ≫ g) x).hom ≫ (app k).map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
      (iso f x).hom ≫ (iso g _).hom

namespace TwoCocone

variable {F D}

/-- The morphisms of 2-cocones. -/
@[ext]
structure Hom (c d : TwoCocone F D) where
  /-- The components. -/
  app (i : I) : c.app i ⟶ d.app i
  comm {i j : I} (f : i ⟶ j) (x : F.obj ⟨i⟩) :
    (app i).app x ≫ (d.iso f x).hom = (c.iso f x).hom ≫ (app j).app _

instance : Category (TwoCocone F D) where
  Hom := Hom
  id c := { app := fun _ => 𝟙 _, comm := fun f x => by simp }
  comp a b :=
    { app := fun i => a.app i ≫ b.app i
      comm := fun f x => by
        rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, b.comm, ← Category.assoc, a.comm,
          Category.assoc] }

end TwoCocone

/-- The arrows of `∫ F` whose component in the fibre is an isomorphism. -/
def cocartesian : MorphismProperty (Grothendieck F) := fun _ _ u => IsIso u.fiber

variable {F} in
lemma mapId_naturality (i : I) {x y : F.obj ⟨i⟩} (φ : x ⟶ y) :
    (F.map (𝟙 i : i ⟶ i).toLoc).toFunctor.map φ ≫ (F.mapId ⟨i⟩).hom.toNatTrans.app y =
      (F.mapId ⟨i⟩).hom.toNatTrans.app x ≫ φ :=
  (F.mapId ⟨i⟩).hom.toNatTrans.naturality φ

variable {F} in
lemma hom_ext' {X Y : Grothendieck F} (b : X.base ⟶ Y.base)
    {f g : (F.map b.toLoc).toFunctor.obj X.fiber ⟶ Y.fiber} (h : f = g) :
    (⟨b, f⟩ : Grothendieck.Hom X Y) = ⟨b, g⟩ := h ▸ rfl

/-- The inclusion of a fibre in the cofibred category. -/
def fib (i : I) : F.obj ⟨i⟩ ⥤ Grothendieck F where
  obj x := ⟨i, x⟩
  map {x y} φ := ⟨𝟙 i, (F.mapId ⟨i⟩).hom.toNatTrans.app x ≫ φ⟩
  map_id x := by
    exact hom_ext' (X := ⟨i, x⟩) (Y := ⟨i, x⟩) (𝟙 i) (Category.comp_id _)
  map_comp {x y z} φ ψ := by
    let u : (⟨i, x⟩ : Grothendieck F) ⟶ ⟨i, z⟩ :=
      ⟨𝟙 i, (F.mapId ⟨i⟩).hom.toNatTrans.app x ≫ φ ≫ ψ⟩
    refine (Category.id_comp u).symm.trans ?_
    refine hom_ext' (X := ⟨i, x⟩) (Y := ⟨i, z⟩) (𝟙 i ≫ 𝟙 i) (congrArg (_ ≫ ·) ?_)
    let P := (F.map (𝟙 i : i ⟶ i).toLoc).toFunctor
    let m (x : F.obj ⟨i⟩) : P.obj x ⟶ x := (F.mapId ⟨i⟩).hom.toNatTrans.app x
    change P.map (m x) ≫ m x ≫ φ ≫ ψ = P.map (m x ≫ φ) ≫ m y ≫ ψ
    rw [P.map_comp, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) ?_).trans (Category.assoc _ _ _))
    exact (mapId_naturality i φ).symm

variable {F}

/-- The canonical cocartesian arrow over an arrow of `I`. -/
def cart {i j : I} (f : i ⟶ j) (x : F.obj ⟨i⟩) :
    (⟨i, x⟩ : Grothendieck F) ⟶ ⟨j, (F.map f.toLoc).toFunctor.obj x⟩ := ⟨f, 𝟙 _⟩

lemma cart_fib {X Y : Grothendieck F} (u : X ⟶ Y) :
    cart u.base X.fiber ≫ (fib F Y.base).map u.fiber = u := by
  refine Eq.trans ?_ (Category.comp_id u)
  refine hom_ext' (u.base ≫ 𝟙 _) (congrArg (_ ≫ ·) ?_)
  refine Eq.trans ?_ (mapId_naturality Y.base u.fiber).symm
  exact (congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)

lemma fib_cart {i j : I} (f : i ⟶ j) {x y : F.obj ⟨i⟩} (φ : x ⟶ y) :
    (fib F i).map φ ≫ cart f y = cart f x ≫ (fib F j).map ((F.map f.toLoc).toFunctor.map φ) := by
  let u : (⟨i, x⟩ : Grothendieck F) ⟶ ⟨j, (F.map f.toLoc).toFunctor.obj y⟩ :=
    ⟨f, (F.map f.toLoc).toFunctor.map φ⟩
  refine Eq.trans (Eq.trans ?_ (Category.id_comp u)) (cart_fib u).symm
  refine hom_ext' (X := ⟨i, x⟩) (Y := ⟨j, (F.map f.toLoc).toFunctor.obj y⟩) (𝟙 i ≫ f)
    (congrArg (_ ≫ ·) ?_)
  exact (Category.comp_id _).trans (Functor.map_comp _ _ _)

lemma cart_id (i : I) (x : F.obj ⟨i⟩) :
    cart (𝟙 i) x ≫ (fib F i).map ((F.mapId ⟨i⟩).hom.toNatTrans.app x) = 𝟙 _ :=
  cart_fib (𝟙 (⟨i, x⟩ : Grothendieck F))

lemma cart_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj ⟨i⟩) :
    cart (f ≫ g) x ≫ (fib F k).map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
      cart f x ≫ cart g _ := by
  refine Eq.trans ?_ (cart_fib (cart f x ≫ cart g _))
  refine congrArg (fun z => cart (f ≫ g) x ≫ (fib F k).map z) ?_
  let P := (F.map g.toLoc).toFunctor
  have h : P.map (𝟙 ((F.map f.toLoc).toFunctor.obj x)) ≫ 𝟙 _ = 𝟙 _ :=
    (Category.comp_id _).trans (P.map_id _)
  exact ((congrArg ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫ ·) h).trans
    (Category.comp_id _)).symm

lemma cocartesian_cart {i j : I} (f : i ⟶ j) (x : F.obj ⟨i⟩) : cocartesian F (cart f x) :=
  inferInstanceAs (IsIso (𝟙 _))

variable (F)

/-- The 2-cocone given by a functor inverting the cocartesian arrows. -/
noncomputable def toTwoCocone : (cocartesian F).FunctorsInverting D ⥤ TwoCocone F D where
  obj G :=
    { app := fun i => fib F i ⋙ G.obj
      iso := fun f x =>
        have : IsIso (G.obj.map (cart f x)) := G.property _ (cocartesian_cart f x)
        @asIso _ _ _ _ (G.obj.map (cart f x)) this
      naturality := fun f _ _ φ => by
        refine (G.obj.map_comp _ _).symm.trans ?_
        exact (congrArg G.obj.map (fib_cart f φ)).trans (G.obj.map_comp _ _)
      iso_id := fun i x => (G.obj.map_comp _ _).symm.trans
        ((congrArg G.obj.map (cart_id i x)).trans (G.obj.map_id _))
      iso_comp := fun f g x => (G.obj.map_comp _ _).symm.trans
        ((congrArg G.obj.map (cart_comp f g x)).trans (G.obj.map_comp _ _)) }
  map α :=
    { app := fun i => Functor.whiskerLeft (fib F i) α.hom
      comm := fun f x => (α.hom.naturality (cart f x)).symm }

variable {F D}

/-- The functor given by a 2-cocone. -/
def TwoCocone.toFunctor (c : TwoCocone F D) : Grothendieck F ⥤ D where
  obj X := (c.app X.base).obj X.fiber
  map {X Y} u := (c.iso u.base X.fiber).hom ≫ (c.app Y.base).map u.fiber
  map_id X := c.iso_id X.base X.fiber
  map_comp {X Y Z} u w := by
    have h1 := c.iso_comp u.base w.base X.fiber
    have h2 := c.naturality w.base u.fiber
    calc _ = (c.iso (u.base ≫ w.base) X.fiber).hom ≫ (c.app Z.base).map
          ((F.mapComp u.base.toLoc w.base.toLoc).hom.toNatTrans.app X.fiber ≫
            (F.map w.base.toLoc).toFunctor.map u.fiber ≫ w.fiber) := rfl
      _ = _ := by
        refine (congrArg (_ ≫ ·) (((c.app Z.base).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((c.app Z.base).map_comp _ _)))).trans ?_
        rw [← Category.assoc, h1, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _)))

variable (F D)

instance : (toTwoCocone F D).IsEquivalence where
  faithful := ⟨fun {G G'} α β h => by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
    exact congrArg (fun k : TwoCocone.Hom _ _ => (k.app X.base).app X.fiber) h⟩
  full := ⟨fun {G G'} γ => by
    refine ⟨ObjectProperty.homMk
      { app := fun X => (γ.app X.base).app X.fiber
        naturality := fun X Y u => ?_ }, rfl⟩
    have h (H : Grothendieck F ⥤ D) :
        H.map u = H.map (cart u.base X.fiber) ≫ H.map ((fib F Y.base).map u.fiber) :=
      (congrArg H.map (cart_fib u).symm).trans (H.map_comp _ _)
    refine (congrArg (· ≫ _) (h G.obj)).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (h G'.obj)).symm)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((γ.app Y.base).naturality u.fiber)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ _) (γ.comm u.base X.fiber).symm⟩
  essSurj := ⟨fun c => by
    have hc : (cocartesian F).IsInvertedBy c.toFunctor := fun X Y u hu => by
      have : IsIso u.fiber := hu
      exact inferInstanceAs (IsIso ((c.iso u.base X.fiber).hom ≫ (c.app Y.base).map u.fiber))
    refine ⟨⟨c.toFunctor, hc⟩, ⟨?_⟩⟩
    have e (i : I) {x y : F.obj ⟨i⟩} (φ : x ⟶ y) :
        c.toFunctor.map ((fib F i).map φ) = (c.app i).map φ := by
      refine (congrArg ((c.iso (𝟙 i) x).hom ≫ ·) ((c.app i).map_comp _ φ)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ _) (c.iso_id i x)).trans (Category.id_comp _)
    have e' {i j : I} (f : i ⟶ j) (x : F.obj ⟨i⟩) :
        c.toFunctor.map (cart f x) = (c.iso f x).hom :=
      (congrArg ((c.iso f x).hom ≫ ·) ((c.app j).map_id _)).trans (Category.comp_id _)
    exact
      { hom :=
          { app := fun i =>
              { app := fun x => 𝟙 ((c.app i).obj x)
                naturality := fun x y φ => (Category.comp_id _).trans
                  ((e i φ).trans (Category.id_comp _).symm) }
            comm := fun f x => (Category.id_comp _).trans
              ((e' f x).symm.trans (Category.comp_id _).symm) }
        inv :=
          { app := fun i =>
              { app := fun x => 𝟙 ((c.app i).obj x)
                naturality := fun x y φ => (Category.comp_id _).trans
                  ((e i φ).symm.trans (Category.id_comp _).symm) }
            comm := fun f x => (Category.id_comp _).trans
              ((e' f x).trans (Category.comp_id _).symm) }
        hom_inv_id := TwoCocone.Hom.ext (funext fun i => NatTrans.ext (funext fun x =>
          Category.id_comp _))
        inv_hom_id := TwoCocone.Hom.ext (funext fun i => NatTrans.ext (funext fun x =>
          Category.id_comp _)) }⟩

/-- The functors out of the cofibred category which invert the cocartesian arrows are the
2-cocones. -/
noncomputable def functorsInvertingEquiv :
    (cocartesian F).FunctorsInverting D ≌ TwoCocone F D :=
  (toTwoCocone F D).asEquivalence

/-- ORG14LNb5gE-5405 (1:30:05) [prop] The 2-colimit of a system of categories (a pseudofunctor `F`
from a category to the 2-category of categories) is obtained by inverting the cocartesian arrows of
the associated cofibred category `∫ F`: the functors `(∫ F)[W⁻¹] ⥤ D` correspond to the 2-cocones
under `F` with vertex `D`. -/
@[buffalo "ORG14LNb5gE-5405"]
noncomputable def twoColimitEquiv : ((cocartesian F).Localization ⥤ D) ≌ TwoCocone F D :=
  (Localization.Construction.whiskeringLeftEquivalence (cocartesian F) D).trans
    (functorsInvertingEquiv F D)

end Buffalo.Bicat
