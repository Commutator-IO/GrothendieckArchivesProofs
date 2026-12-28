/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.InitialModels
public import Mathlib.CategoryTheory.Limits.Comma
import Grothendieck.Attr

/-!
# The universal property of the initial models, for sets of arrows of any size

Let `D` be a small class of limits and colimits, and let `j : A ⥤ E` be the initial model of a
family of conditions on a small category `A`. By `IsInitialModel.bijective`, the restriction along
`j` is fully faithful on the `D`-functors with values in a category whose sets of arrows have the
size of `E`. We remove this last condition: the target may have large sets of arrows. This is used
to compare a small category of `Cat_D` with a category of a larger universe.

## Main results

* `hasDLimits_comma`, `isDFunctor_comma_iff`: the limits and the colimits of a comma category;
* `IsUniversalFor`: the universal property of a model, for one category of values;
* `IsInitialModel.isUniversalFor`: the initial model has it for every category of `Cat_D`, whatever
  the universes of its objects and of its arrows.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t v u v' u' v₀ u₀ ℓ v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

/-! ## Comma categories -/

section Comma

variable {J : Type u'} [Category.{v'} J] {X : Type u₁} [Category.{v₁} X] {Y : Type u₂}
  [Category.{v₂} Y] {T : Type u₃} [Category.{v₃} T] {L : X ⥤ T} {R : Y ⥤ T}

theorem preservesLimitsOfShape_comma_fst [HasLimitsOfShape J X] [HasLimitsOfShape J Y]
    [PreservesLimitsOfShape J R] : PreservesLimitsOfShape J (Comma.fst L R) where
  preservesLimit := preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)

theorem preservesLimitsOfShape_comma_snd [HasLimitsOfShape J X] [HasLimitsOfShape J Y]
    [PreservesLimitsOfShape J R] : PreservesLimitsOfShape J (Comma.snd L R) where
  preservesLimit := preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)

variable (D : ShapeClass.{w, t})

/-- A comma category is in `Cat_D` if the functor on the right preserves the limits and the functor
on the left preserves the colimits. -/
theorem hasDLimits_comma [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : HasDLimits D (Comma L R) where
  hasLimitsOfShape k :=
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    inferInstance
  hasColimitsOfShape k :=
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance

theorem isDFunctor_comma_fst [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : IsDFunctor D (Comma.fst L R) :=
  ⟨fun k =>
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    preservesLimitsOfShape_comma_fst,
  fun k =>
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance⟩

theorem isDFunctor_comma_snd [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : IsDFunctor D (Comma.snd L R) :=
  ⟨fun k =>
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    preservesLimitsOfShape_comma_snd,
  fun k =>
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance⟩

/-- The `D`-functors with values in a comma category are detected by the two projections. -/
theorem isDFunctor_of_comma {Z : Type u} [Category.{v} Z] {F : Z ⥤ Comma L R}
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R)
    (h₁ : IsDFunctor D (F ⋙ Comma.fst L R)) (h₂ : IsDFunctor D (F ⋙ Comma.snd L R)) :
    IsDFunctor D F := by
  refine ⟨fun k => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩, fun k => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  · have := hR k
    have := h₁.1 k
    have := h₂.1 k
    exact ⟨Comma.fstSndJointlyReflectLimit
      (isLimitOfPreserves (F ⋙ Comma.fst L R) hc) (isLimitOfPreserves (F ⋙ Comma.snd L R) hc)⟩
  · have := hL k
    have := h₁.2 k
    have := h₂.2 k
    exact ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves (F ⋙ Comma.fst L R) hc)
      (isColimitOfPreserves (F ⋙ Comma.snd L R) hc)⟩

end Comma

/-! ## The universal property for one category of values -/

variable {D : ShapeClass.{w, t}}

/-- The universal property of a model `j : A ⥤ E` of `S`, for the category `C`: the restriction
along `j` is an equivalence from the `D`-functors `E ⥤ C` to the models of `S` in `C`. -/
structure IsUniversalFor {A : Type u₀} [Category.{v₀} A] (S : Spec.{w, t, v₀, u₀, ℓ} D A)
    {E : Type u₁} [Category.{v₁} E] (j : A ⥤ E) (C : Type u) [Category.{v} C] : Prop where
  exists_lift (G : A ⥤ C) : S.IsModel G → ∃ r : E ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (r r' : E ⥤ C) : IsDFunctor D r → IsDFunctor D r' →
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft j τ)

/-- An isomorphism between the restrictions extends to an isomorphism. -/
theorem IsUniversalFor.exists_iso {A : Type u₀} [Category.{v₀} A]
    {S : Spec.{w, t, v₀, u₀, ℓ} D A} {E : Type u₁} [Category.{v₁} E] {j : A ⥤ E} {C : Type u}
    [Category.{v} C] (h : IsUniversalFor S j C) {r r' : E ⥤ C} (hr : IsDFunctor D r)
    (hr' : IsDFunctor D r') (σ : j ⋙ r ≅ j ⋙ r') : ∃ τ : r ≅ r', whiskerLeft j τ.hom = σ.hom := by
  obtain ⟨τ, hτ⟩ := (h.bijective r r' hr hr').2 σ.hom
  obtain ⟨τ', hτ'⟩ := (h.bijective r' r hr' hr).2 σ.inv
  refine ⟨⟨τ, τ', (h.bijective r r hr hr).1 ?_, (h.bijective r' r' hr' hr').1 ?_⟩, hτ⟩
  · change whiskerLeft j τ ≫ whiskerLeft j τ' = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ hτ').trans σ.hom_inv_id
  · change whiskerLeft j τ' ≫ whiskerLeft j τ = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ' hτ).trans σ.inv_hom_id

section Universal

variable {A : Type w} [SmallCategory A] {S : Spec.{w, t, w, w, ℓ} D A} {E : Type w}
  [SmallCategory E] {e : Choice D E} {j : A ⥤ E}

/-- The functor to the comma category given by a transformation. -/
def commaOfTrans {C : Type u} [Category.{v} C] {r r' : E ⥤ C} (σ : j ⋙ r ⟶ j ⋙ r') :
    A ⥤ Comma r r' where
  obj a := { left := j.obj a, right := j.obj a, hom := σ.app a }
  map f := { left := j.map f, right := j.map f, w := σ.naturality f }

/-- **The universal property of the initial model, for every category of `Cat_D`**, whatever the
universes of its objects and of its arrows. -/
theorem IsInitialModel.isUniversalFor (hD : D.IsSmall) (h : IsInitialModel S e j) (C : Type u)
    [Category.{v} C] [HasDLimits D C] : IsUniversalFor S j C where
  exists_lift G hG := by
    obtain ⟨s, hs, hj⟩ := h.exists_lift hD (Choice.ofHas D C) hG
    exact ⟨s, hs.isDFunctor, ⟨eqToIso hj⟩⟩
  bijective r r' hr hr' := by
    refine ⟨fun σ τ hστ => h.conditionG.whiskerLeft_injective D hr hr'
      fun x => congrArg (fun α => α.app x) hστ, fun σ => ?_⟩
    have := e.hasDLimits
    have := hasDLimits_comma D hr.2 hr'.1
    have h₁ := isDFunctor_comma_fst D hr.2 hr'.1
    have h₂ := isDFunctor_comma_snd D hr.2 hr'.1
    have hm : S.IsModel (commaOfTrans σ) := by
      refine isModel_of_family (Choice.ofHas D _) (ι := Bool) (X := fun _ => E)
        (fun b => match b with | true => Comma.fst r r' | false => Comma.snd r r')
        (fun b => match b with | true => h₁ | false => h₂) (fun f hf => ?_) (fun f g hfg => ?_)
        (fun b => match b with | true => h.isModel | false => h.isModel)
      · have : IsIso f.left := hf true
        have : IsIso f.right := hf false
        exact (Comma.isoMk (asIso f.left) (asIso f.right) f.w).isIso_hom
      · exact Comma.hom_ext _ _ (hfg true) (hfg false)
    obtain ⟨K, hK, hKj⟩ := h.exists_lift hD (Choice.ofHas D _) hm
    have hid : IsDFunctor D (𝟭 E) := ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    obtain ⟨θ₁, hθ₁⟩ := (h.bijective hid (hK.isDFunctor.comp D h₁)).2
      (eqToHom (congrArg (· ⋙ Comma.fst r r') hKj).symm)
    obtain ⟨θ₂, hθ₂⟩ := (h.bijective (hK.isDFunctor.comp D h₂) hid).2
      (eqToHom (congrArg (· ⋙ Comma.snd r r') hKj))
    refine ⟨whiskerRight θ₁ r ≫ whiskerLeft K (Comma.natTrans r r') ≫ whiskerRight θ₂ r', ?_⟩
    ext a
    have e₁ := NatTrans.congr_app hθ₁ a
    have e₂ := NatTrans.congr_app hθ₂ a
    rw [eqToHom_app] at e₁ e₂
    change r.map (θ₁.app (j.obj a)) ≫ (K.obj (j.obj a)).hom ≫ r'.map (θ₂.app (j.obj a)) = _
    have e₁' : θ₁.app (j.obj a) = _ := e₁
    have e₂' : θ₂.app (j.obj a) = _ := e₂
    rw [e₁', e₂']
    have key (Z : Comma r r') (hZ : (commaOfTrans σ).obj a = Z) (p) (q) :
        r.map (eqToHom p : j.obj a ⟶ Z.left) ≫ Z.hom ≫ r'.map (eqToHom q : Z.right ⟶ j.obj a) =
          σ.app a := by
      subst hZ
      simp [commaOfTrans]
    exact key _ (Functor.congr_obj hKj a).symm _ _

end Universal

end Buffalo.RelativeLimits
