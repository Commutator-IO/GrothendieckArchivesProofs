/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposEssential
public import Buffalo.Topology.EquivariantEtale
public import Mathlib.CategoryTheory.Monad.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: objects with an action of a group object

Let `M` be a monoid object of a topos `S`, for example a group object. The objects of `S` with a
left action of `M` are the algebras over the monad `X ↦ M × X`, which commutes with colimits. We
deduce that they form a topos `B_M`, and that the restriction of the operations along a morphism of
monoids commutes with all limits and colimits.

## Main results

* `ActObj M`: the category of the objects with an action of `M`;
* `actObj_isGiraudTopos`: it is a topos; `forget_faithful_preserves`: the forgetful functor is
  faithful and commutes with limits and colimits;
* `actRestrict`, `actRestrict_preserves`: restriction along a morphism of monoid objects;
* `trivialAct`, `trivialAct_preserves`: the trivial action.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:22:20–3:24:28, and video
  `PqCQM3Pcl6Q`, 2:58:21
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

noncomputable section

variable {S : Type w} [Category.{v} S] [CartesianMonoidalCategory S]

/-- In a topos, the products with a given object commute with colimits. -/
theorem tensorLeft_preservesColimits (hS : IsGiraudTopos S) (X : S) :
    PreservesColimitsOfSize.{v, v} (tensorLeft X) := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hS
  refine ⟨fun {J _} => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  -- the product with `X` is the base change along `X × c → c`
  have h1 := isUniversalColimit_sheaf K (isColimitOfPreserves e.functor hc)
  let c' : Cocone (F ⋙ tensorLeft X) := (tensorLeft X).mapCocone c
  let α : (F ⋙ tensorLeft X) ⋙ e.functor ⟶ F ⋙ e.functor :=
    { app := fun j => e.functor.map (snd X (F.obj j))
      naturality := fun j k f => by
        change e.functor.map (X ◁ F.map f) ≫ _ = _ ≫ e.functor.map (F.map f)
        rw [← Functor.map_comp, ← Functor.map_comp, whiskerLeft_snd] }
  have hp : ∀ {Y Z : S} (f : Y ⟶ Z), IsPullback (X ◁ f) (snd X Y) (snd X Z) f := fun {Y Z} f =>
    ⟨⟨whiskerLeft_snd X f⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst X Z) s.snd)
      (fun s => by ext <;> simp [s.condition]) (fun s => by simp) fun s m h₁ h₂ => by
        ext
        · simp [← h₁]
        · simpa using h₂⟩⟩
  have h2 := h1 (e.functor.mapCocone c') α (e.functor.map (snd X c.pt)) (by
      refine NatTrans.ext (funext fun j => ?_)
      change e.functor.map (snd X (F.obj j)) ≫ e.functor.map (c.ι.app j) =
        e.functor.map (X ◁ c.ι.app j) ≫ e.functor.map (snd X c.pt)
      rw [← Functor.map_comp, ← Functor.map_comp, whiskerLeft_snd])
    (fun j k f => (hp (F.map f)).map e.functor) fun j => (hp (c.ι.app j)).map e.functor
  exact isColimitOfReflects e.functor h2.some

variable (M : S) [MonObj M]

/-- The monad `X ↦ M × X` attached to a monoid object. -/
def actMonad : Monad S where
  toFunctor := tensorLeft M
  η := { app := fun X => (λ_ X).inv ≫ MonObj.one (X := M) ▷ X
         naturality := fun X Y f => by
          change f ≫ (λ_ Y).inv ≫ MonObj.one (X := M) ▷ Y =
            ((λ_ X).inv ≫ MonObj.one (X := M) ▷ X) ≫ M ◁ f
          rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc] }
  μ := { app := fun X => (α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X
         naturality := fun X Y f => by
          change M ◁ M ◁ f ≫ (α_ M M Y).inv ≫ MonObj.mul (X := M) ▷ Y =
            ((α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X) ≫ M ◁ f
          rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc] }
  assoc X := by
    change M ◁ ((α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X) ≫ (α_ M M X).inv ≫
      MonObj.mul (X := M) ▷ X = ((α_ M M (M ⊗ X)).inv ≫ MonObj.mul (X := M) ▷ (M ⊗ X)) ≫
        (α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X
    have h1 : (M ◁ MonObj.mul (X := M)) ▷ X ≫ MonObj.mul (X := M) ▷ X =
        (α_ M M M).inv ▷ X ≫ (MonObj.mul (X := M) ▷ M) ▷ X ≫ MonObj.mul (X := M) ▷ X := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, MonObj.mul_assoc,
        Iso.inv_hom_id_assoc]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      h1, pentagon_inv_assoc, Category.assoc, whiskerRight_tensor]
    simp
  left_unit X := by
    change ((λ_ (M ⊗ X)).inv ≫ MonObj.one (X := M) ▷ (M ⊗ X)) ≫ (α_ M M X).inv ≫
      MonObj.mul (X := M) ▷ X = 𝟙 _
    simp [← comp_whiskerRight]
  right_unit X := by
    change M ◁ ((λ_ X).inv ≫ MonObj.one (X := M) ▷ X) ≫ (α_ M M X).inv ≫
      MonObj.mul (X := M) ▷ X = 𝟙 _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, MonObj.mul_one]
    simp

/-- The category `B_M` of the objects `X` with a left action `M × X → X` of `M`. -/
abbrev ActObj : Type _ := (actMonad M).Algebra

variable {M} in
/-- The action. -/
abbrev ActObj.act (X : ActObj M) : M ⊗ X.A ⟶ X.A := X.a

/-- An object with an action `a` satisfying the two axioms `1 x = x` and `g (h x) = (g h) x`. -/
def ActObj.mk' (X : S) (a : M ⊗ X ⟶ X) (h1 : MonObj.one (X := M) ▷ X ≫ a = (λ_ X).hom)
    (h2 : MonObj.mul (X := M) ▷ X ≫ a = (α_ M M X).hom ≫ M ◁ a ≫ a) : ActObj M where
  A := X
  a := a
  unit := by
    change ((λ_ X).inv ≫ MonObj.one (X := M) ▷ X) ≫ a = 𝟙 X
    rw [Category.assoc, h1, Iso.inv_hom_id]
  assoc := by
    change ((α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X) ≫ a = M ◁ a ≫ a
    rw [Category.assoc, h2, Iso.inv_hom_id_assoc]

section Topos

variable (hS : IsGiraudTopos S)

include hS

lemma actMonad_preservesColimits : PreservesColimitsOfSize.{v, v} (actMonad M).toFunctor :=
  tensorLeft_preservesColimits hS M

lemma actMonad_preservesColimits' : PreservesColimitsOfSize.{0, 0} (actMonad M).toFunctor :=
  have := actMonad_preservesColimits M hS
  preservesColimitsOfSize_shrink.{0, v, 0, v} _

lemma forget_preservesColimits : PreservesColimitsOfSize.{v, v} (actMonad M).forget := by
  have := actMonad_preservesColimits M hS
  have := hasColimits_of_isGiraudTopos hS
  infer_instance

/-- ORG14LNb5gE-12140 (3:22:20) [prop] The objects of a topos `S` with a left action of a group
object (or only of a monoid object) form a topos. -/
@[buffalo "ORG14LNb5gE-12140"]
theorem actObj_isGiraudTopos : IsGiraudTopos (ActObj M) := by
  have := hS.finiteLimits
  have := hasColimits_of_isGiraudTopos hS
  have := actMonad_preservesColimits M hS
  have := actMonad_preservesColimits' M hS
  have : HasColimitsOfSize.{0, 0} S := hasColimitsOfSizeShrink.{0, 0, v, v} S
  have h1 : HasFiniteLimits (ActObj M) := ⟨fun J _ _ =>
    ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩⟩
  have h2 : HasColimitsOfSize.{v, v} (ActObj M) := ⟨fun J _ =>
    ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩⟩
  have h3 : HasCoequalizers (ActObj M) :=
    ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩
  have h4 := forget_preservesColimits M hS
  have h5 : PreservesColimitsOfSize.{0, 0} (actMonad M).forget :=
    preservesColimitsOfSize_shrink.{0, v, 0, v} _
  exact Equivariant.isGiraudTopos_of_conservative (actMonad M).adj hS

/-- ORG14LNb5gE-12140 (3:22:20) [prop] The forgetful functor `B_M ⥤ S` is faithful and commutes with
all limits. It commutes also with colimits. -/
@[buffalo "ORG14LNb5gE-12140"]
theorem forget_faithful_preserves : (actMonad M).forget.Faithful ∧
    PreservesLimitsOfSize.{v, v} (actMonad M).forget ∧
    PreservesColimitsOfSize.{v, v} (actMonad M).forget :=
  ⟨inferInstance, (actMonad M).adj.rightAdjoint_preservesLimits, forget_preservesColimits M hS⟩

end Topos

/-! ## Restriction of the operations -/

section Restrict

variable {M} {N : S} [MonObj N] (f : M ⟶ N) [IsMonHom f]

/-- The morphism of monads attached to a morphism of monoid objects. -/
def actMonadHom : actMonad M ⟶ actMonad N where
  app X := f ▷ X
  naturality X Y g := whisker_exchange f g
  app_η X := by
    change ((λ_ X).inv ≫ MonObj.one (X := M) ▷ X) ≫ f ▷ X = (λ_ X).inv ≫ MonObj.one (X := N) ▷ X
    rw [Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom]
  app_μ X := by
    change ((α_ M M X).inv ≫ MonObj.mul (X := M) ▷ X) ≫ f ▷ X =
      (M ◁ (f ▷ X) ≫ f ▷ (N ⊗ X)) ≫ (α_ N N X).inv ≫ MonObj.mul (X := N) ▷ X
    have h : MonObj.mul (X := M) ▷ X ≫ f ▷ X = (f ⊗ₘ f) ▷ X ≫ MonObj.mul (X := N) ▷ X := by
      rw [← comp_whiskerRight, IsMonHom.mul_hom, comp_whiskerRight]
    rw [Category.assoc, h]
    simp [tensorHom_def']

/-- The restriction of the operations from `N` to `M` along `f : M → N`. -/
def actRestrict : ActObj N ⥤ ActObj M := Monad.algebraFunctorOfMonadHom (actMonadHom f)

/-- The object underlying a restriction is the same. -/
def actRestrictForget : actRestrict f ⋙ (actMonad M).forget ≅ (actMonad N).forget := Iso.refl _

/-- PqCQM3Pcl6Q-10701 (2:58:21) [prop] For a morphism `f : G → G'` of group objects (or of monoid
objects) of a topos `E`, the inverse image of `B_G → B_{G'}` is the restriction of the action along
`f`; it commutes with all limits and colimits, which are computed in `E`. -/
@[buffalo "PqCQM3Pcl6Q-10701", buffalo "ORG14LNb5gE-12268"]
theorem actRestrict_preserves (hS : IsGiraudTopos S) :
    PreservesLimitsOfSize.{v, v} (actRestrict f) ∧
    PreservesColimitsOfSize.{v, v} (actRestrict f) := by
  have h1 : PreservesLimitsOfSize.{v, v} (actRestrict f ⋙ (actMonad M).forget) :=
    (forget_faithful_preserves N hS).2.1
  have h2 : PreservesColimitsOfSize.{v, v} (actRestrict f ⋙ (actMonad M).forget) :=
    (forget_faithful_preserves N hS).2.2
  have := actMonad_preservesColimits M hS
  exact ⟨preservesLimits_of_reflects_of_preserves _ (actMonad M).forget,
    preservesColimits_of_reflects_of_preserves _ (actMonad M).forget⟩

/-- ORG14LNb5gE-12268 (3:24:28) [prop], second part: a morphism `G → G'` of group objects of a topos
`S` induces by restriction an essential morphism `B_G → B_{G'}`: the restriction functor has a left
and a right adjoint. -/
@[buffalo "ORG14LNb5gE-12268"]
theorem actRestrict_essential (hS : IsGiraudTopos S) :
    (actRestrict f).IsLeftAdjoint ∧ (actRestrict f).IsRightAdjoint := by
  obtain ⟨h1, h2⟩ := actRestrict_preserves f hS
  exact ⟨isLeftAdjoint_of_cocontinuous (actObj_isGiraudTopos N hS) _,
    isRightAdjoint_of_continuous (actObj_isGiraudTopos N hS) _⟩

end Restrict

/-! ## The trivial action -/

section Trivial

/-- The trivial action. -/
def trivialAct : S ⥤ ActObj M where
  obj X := ActObj.mk' M X (snd M X)
    ((whiskerRight_snd _ _).trans (by simp [leftUnitor_hom])) (by simp)
  map {X Y} f :=
    { f := f
      h := whiskerLeft_snd M f }

/-- ORG14LNb5gE-12268 (3:24:28) [prop], first part: the inverse image `p^* : S ⥤ B_G` equips an
object with the trivial action. This functor commutes with limits and colimits, and its composite
with the forgetful functor is the identity. -/
@[buffalo "ORG14LNb5gE-12268"]
theorem trivialAct_preserves (hS : IsGiraudTopos S) :
    trivialAct M ⋙ (actMonad M).forget = 𝟭 S ∧
    PreservesLimitsOfSize.{v, v} (trivialAct M) ∧
    PreservesColimitsOfSize.{v, v} (trivialAct M) := by
  have h1 : PreservesLimitsOfSize.{v, v} (trivialAct M ⋙ (actMonad M).forget) :=
    inferInstanceAs (PreservesLimitsOfSize.{v, v} (𝟭 S))
  have h2 : PreservesColimitsOfSize.{v, v} (trivialAct M ⋙ (actMonad M).forget) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 S))
  have := actMonad_preservesColimits M hS
  exact ⟨rfl, preservesLimits_of_reflects_of_preserves _ (actMonad M).forget,
    preservesColimits_of_reflects_of_preserves _ (actMonad M).forget⟩

end Trivial

end

end Buffalo.Topos.Classify
