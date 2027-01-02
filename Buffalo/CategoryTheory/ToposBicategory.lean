/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposDiaconescu
public import Buffalo.CategoryTheory.ToposTheories
public import Mathlib.CategoryTheory.Category.ULift
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the 2-category of topoi and the constructions of a theory

The 2-category `Δ` has the topoi as objects, the functors commuting with the finite limits and with
the small colimits as arrows (they are the inverse images of the morphisms of topoi, in the opposite
direction) and all the natural transformations as 2-arrows.

## Main results

* `isInverseImage_iff`: the arrows of `Δ` are the functors commuting with the finite limits and with
  the small colimits;
* `ToposCat.constructionsEquiv`: if the topos `R` represents a theory `T`, the category of the
  constructions on `T` is equivalent to `R`;
* `not_small_diagrams`: the types of the small diagrams do not form a small set.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Bicategory Pseudofunctor StrongTrans

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Bicat

/-- PqCQM3Pcl6Q-26963 (7:29:23) [ex] For topoi, the functors commuting with the limits of type `D'`
(the finite diagrams) and with the colimits of type `D''` (all the small diagrams) are the inverse
images of the morphisms of topoi. -/
@[buffalo "PqCQM3Pcl6Q-26963"]
theorem isInverseImage_iff {R E : Type*} [Category.{v} R] [Category.{v} E] (hR : IsGiraudTopos R)
    (F : R ⥤ E) :
    IsInverseImage R E F ↔ PreservesFiniteLimits F ∧ PreservesColimitsOfSize.{v, v} F := by
  refine ⟨fun h => ⟨h.1,
    have := h.2
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits⟩, fun h => ⟨h.1, ?_⟩⟩
  obtain ⟨C, _, J, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hR
  have := h.2
  have : (e.inverse ⋙ F).IsLeftAdjoint := isLeftAdjoint_of_preservesColimits J _
  have : (e.functor ⋙ e.inverse ⋙ F).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm F ≪≫ F.leftUnitor)

/-- PqCQM3Pcl6Q-26963 (7:29:23) [ex] The types of the small diagrams (`D''`) do not form a small
set, even up to equivalence of categories. -/
@[buffalo "PqCQM3Pcl6Q-26963"]
theorem not_small_diagrams (ι : Type v) (D : ι → Cat.{v, v}) :
    ∃ K : Cat.{v, v}, ∀ i, IsEmpty (CategoryTheory.Equivalence K (D i)) := by
  let S : Type v := Set (Σ i, D i)
  refine ⟨Cat.of (Discrete S), fun i => ⟨fun e => ?_⟩⟩
  have h : Function.Injective fun s : S => (⟨i, e.functor.obj ⟨s⟩⟩ : Σ i, D i) := fun s t hst => by
    have h1 : e.functor.obj ⟨s⟩ = e.functor.obj ⟨t⟩ := eq_of_heq (Sigma.mk.inj hst).2
    exact Discrete.eq_of_hom (e.functor.preimage (eqToHom h1))
  exact Function.cantor_injective _ h

/-- PqCQM3Pcl6Q-26963 (7:29:23) [ex] A topos: a category with finite limits and small colimits,
satisfying the exactness properties of Giraud, with a small generating family. -/
@[buffalo "PqCQM3Pcl6Q-26963"]
structure ToposCat where
  /-- The underlying category. -/
  carrier : Cat.{v, v + 1}
  /-- Giraud's axioms. -/
  isTopos : IsGiraudTopos carrier

lemma isInverseImage_id (A : Type*) [Category* A] : IsInverseImage A A (𝟭 A) :=
  ⟨inferInstance, inferInstance⟩

lemma IsInverseImage.comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B}
    {G : B ⥤ C} (hF : IsInverseImage A B F) (hG : IsInverseImage B C G) :
    IsInverseImage A C (F ⋙ G) :=
  have := hF.1
  have := hF.2
  have := hG.1
  have := hG.2
  ⟨comp_preservesFiniteLimits F G, inferInstance⟩

namespace ToposCat

/-- PqCQM3Pcl6Q-26963 (7:29:23) [ex] The 2-category of topoi, with the inverse images as arrows and
the natural transformations as 2-arrows. -/
@[buffalo "PqCQM3Pcl6Q-26963"]
instance : Bicategory ToposCat.{v} where
  Hom A B := InvIm A.carrier B.carrier
  id A := ⟨𝟭 _, isInverseImage_id _⟩
  comp F G := ⟨F.obj ⋙ G.obj, F.property.comp G.property⟩
  homCategory A B := inferInstanceAs (Category (InvIm A.carrier B.carrier))
  whiskerLeft F _ _ α := ObjectProperty.homMk (Functor.whiskerLeft F.obj α.hom)
  whiskerRight α G := ObjectProperty.homMk (Functor.whiskerRight α.hom G.obj)
  associator F G H := ObjectProperty.isoMk _ (Functor.associator F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ F.obj.leftUnitor
  rightUnitor F := ObjectProperty.isoMk _ F.obj.rightUnitor

/-- A theory on the 2-category of topoi: a pseudofunctor `E ↦ T(E)`, where `T(E)` is the category of
the realisations of `T` in the topos `E`. -/
abbrev Theory := ToposCat.{v} ⥤ᵖ Cat.{v + 1, v + 1}

/-- The theory `E ↦ Hom_Δ(R, E)` represented by a topos `R`. -/
abbrev represented (R : ToposCat.{v}) : Theory.{v} := corep R

section Lift

variable {A B : Type*} [Category* A] [Category* B]

/-- The functor induced on the categories with lifted arrows. -/
def liftFunctor (F : A ⥤ B) : ULiftHom.{v + 1} A ⥤ ULiftHom.{v + 1} B :=
  ULiftHom.down ⋙ F ⋙ ULiftHom.up

end Lift

/-- The theory `E ↦ E`: a realisation is an object of the topos. (The sets of arrows of `E` are
regarded as sets of the next universe.) -/
def tau : Theory.{v} where
  obj E := Cat.of (ULiftHom.{v + 1} E.carrier)
  map F := (liftFunctor F.obj).toCatHom
  map₂ α := NatTrans.toCatHom₂
    { app := fun x => ⟨α.hom.app (ULiftHom.objDown.{v + 1, v + 1} x)⟩
      naturality := fun _ _ f => congrArg ULift.up (α.hom.naturality f.down) }
  mapId _ := Cat.Hom.isoMk (Iso.refl _)
  mapComp _ _ := Cat.Hom.isoMk (Iso.refl _)
  map₂_whisker_left F _ _ α := cat_ext fun x =>
    Theories.aux₁ (ULiftHom.up.map (α.hom.app (F.obj.obj (ULiftHom.objDown.{v + 1, v + 1} x))))
  map₂_whisker_right α G := cat_ext fun x =>
    Theories.aux₁ (ULiftHom.up.map (G.obj.map (α.hom.app (ULiftHom.objDown.{v + 1, v + 1} x))))
  map₂_associator _ _ H := cat_ext fun _ => Theories.aux₂ (liftFunctor H.obj)
  map₂_left_unitor F := cat_ext fun _ => Theories.aux₃ (liftFunctor F.obj)
  map₂_right_unitor F := cat_ext fun x =>
    Theories.aux₁ (𝟙 (ULiftHom.up.obj (F.obj.obj (ULiftHom.objDown.{v + 1, v + 1} x))))

/-- Composition with an equivalence of a bicategory is an equivalence of categories. -/
def precompEquivalence {B : Type*} [Bicategory B] {a b : B} (e : Bicategory.Equivalence a b)
    (c : B) : CategoryTheory.Equivalence (b ⟶ c) (a ⟶ c) :=
  CategoryTheory.Equivalence.mk ((precomposing a b c).obj e.hom) ((precomposing b a c).obj e.inv)
    (NatIso.ofComponents (fun α => (λ_ α).symm ≪≫ whiskerRightIso e.counit.symm α ≪≫ α_ _ _ _)
      fun {α β} f => by
        change f ≫ (λ_ β).inv ≫ e.counit.inv ▷ β ≫ (α_ _ _ _).hom =
          ((λ_ α).inv ≫ e.counit.inv ▷ α ≫ (α_ _ _ _).hom) ≫ e.inv ◁ e.hom ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right,
          Category.assoc, Category.assoc])
    (NatIso.ofComponents (fun α => (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm α ≪≫ λ_ α)
      fun {α β} f => by
        change e.hom ◁ e.inv ◁ f ≫ (α_ _ _ _).inv ≫ e.unit.inv ▷ β ≫ (λ_ β).hom =
          ((α_ _ _ _).inv ≫ e.unit.inv ▷ α ≫ (λ_ α).hom) ≫ f
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
          Category.assoc, Category.assoc])

/-- ORG14LNb5gE-8514 (2:21:54) [prop], first half: if the topos `R` represents the theory `T` on the
2-category of topoi, the category of the constructions on `T`, that is of the morphisms of theories
from `T` to `E ↦ E`, is equivalent to `R`. -/
@[buffalo "ORG14LNb5gE-8514"]
def constructionsEquiv {T : Theory.{v}} {R : ToposCat.{v}}
    (e : Bicategory.Equivalence (represented R) T) :
    CategoryTheory.Equivalence (T ⟶ tau) R.carrier :=
  (precompEquivalence e tau).trans ((yonedaEquivalence tau).trans
    (ULiftHom.equiv.{v, v + 1, v + 1} (C := R.carrier)).symm)

end ToposCat

end Buffalo.Topos.Classify
