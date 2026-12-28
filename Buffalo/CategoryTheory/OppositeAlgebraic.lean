/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositePresentable
public import Buffalo.CategoryTheory.PresentedAlgebraic
public import Buffalo.CategoryTheory.ContinuousModels
import Grothendieck.Attr

/-!
# The algebraic categories for small limits are the opposites of the locally presentable ones

`D` is the class of all small limits. `Buffalo.CategoryTheory.OppositePresentable` shows that an
algebraic category has a locally presentable opposite. This file proves the converse, and the
characterization of the algebraic categories as the envelopes, under small limits, of the small
categories which have the limits of the diagrams with at most `π` arrows, for some cardinal `π`.

## Main results

* `hasRules_limits`: for small limits, the free constructions exist among the categories with a
  locally presentable opposite;
* `IsRelativeEnvelope`: the envelope under `D` of a category which has the limits and colimits of a
  smaller class `D₀`, keeping them;
* `isDAlgebraic_limits_iff`: `R` is algebraic if and only if `Rᵒᵖ` is accessible and has small
  colimits;
* `isDAlgebraic_limits_iff_envelope`: `R` is algebraic if and only if it is the envelope of a small
  category with the limits of cardinality at most `π`, for some `π`;
* `IsDAlgebraic.realizations`: for `R` algebraic, the category of the functors `R ⥤ Set` commuting
  with small limits is equivalent to `Rᵒᵖ`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:06:26, 4:10:16
-/

@[expose] public section

universe w t t₀ v u u₁ v₀ u₀

open CategoryTheory Limits Opposite Functor Cardinal
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## The rules for small limits -/

/-- For small limits, the free constructions exist among the categories whose opposite is locally
presentable. -/
theorem hasRules_limits : HasRules.{v, v + 1, v, v + 1} ShapeClass.limits.{v}
    (fun R _ => IsLocallyPresentable.{v} Rᵒᵖ) where
  envelope I := ⟨_, _, _, isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl,
    coyonedaOp_isEnvelope (Discrete I)⟩
  arrowAdjunction _ _ _ a b _ := ⟨_, _, _, _,
    isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl,
    (freeArrows_isArrowAdjunction (a := fun k => op (b k)) (b := fun k => op (a k))).rightOp⟩
  equalisation _ _ _ _ _ f g _ := ⟨_, _, _,
    isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl,
    (localisation_isDEqualisation (fun k => (f k).op) (fun k => (g k).op)).rightOp⟩
  localisation _ _ _ _ _ := ⟨_, _, _,
    isLocallyPresentable_op_of_equiv CategoryTheory.Equivalence.refl,
    (localisation_isDLocalisation _).rightOp⟩

/-! ## Relative envelopes -/

/-- `j : A ⥤ R` is the envelope of `A` under `D`, keeping the limits and colimits of the class `D₀`:
`R` is in `Cat_D`, `j` is a `D₀`-functor and, for every `C` in `Cat_D`, restriction along `j` is an
equivalence from the `D`-functors `R ⥤ C` to the `D₀`-functors `A ⥤ C`. -/
structure IsRelativeEnvelope (D₀ : ShapeClass.{w, t₀}) (D : ShapeClass.{w, t}) {A : Type u₀}
    [Category.{v₀} A] {R : Type u} [Category.{v} R] (j : A ⥤ R) : Prop where
  hasDLimits : HasDLimits D R
  isDFunctor : IsDFunctor D₀ j
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) : IsDFunctor D₀ G →
    ∃ r : R ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

/-- The class of the limits of the diagrams with at most `π` arrows. -/
def limitsLE (π : Cardinal.{v}) : ShapeClass.{v, v + 1} where
  LimIndex := {K : Cat.{v, v} // HasCardinalLT (Arrow K) (Order.succ π)}
  limShape K := K.val
  limCat _ := inferInstance
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

section

variable (π : Cardinal.{v})

/-- The shapes with at most `π` arrows, up to equivalence, and their opposites. -/
abbrev shapeLE (a : SmallCategoryCardinalLT.{v} (Order.succ π)) : Type v :=
  SmallCategoryCardinalLT.categoryFamily _ a

theorem isDFunctor_limitsLE_iff {A : Type u} [Category.{v} A] {C : Type u₁} [Category.{v} C]
    (G : A ⥤ C) : IsDFunctor (limitsLE π) G ↔
      ∀ a, PreservesLimitsOfShape (shapeLE π a)ᵒᵖ G := by
  constructor
  · intro h a
    exact h.1 ⟨Cat.of (shapeLE π a)ᵒᵖ, hasCardinalLT_arrow_op_iff _ _ |>.2 a.hasCardinalLT⟩
  · intro h
    refine ⟨fun ⟨K, hK⟩ => ?_, fun i => i.elim⟩
    obtain ⟨a, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence (Order.succ π) (Kᵒᵖ)
      ((hasCardinalLT_arrow_op_iff _ _).2 hK)
    have := h a
    exact preservesLimitsOfShape_of_equiv (e.op.trans (opOpEquivalence K)) G

variable (A : Type v) [SmallCategory A] [HasDLimits (limitsLE π) A]

instance (a : SmallCategoryCardinalLT.{v} (Order.succ π)) :
    HasLimitsOfShape (shapeLE π a)ᵒᵖ A :=
  HasDLimits.hasLimitsOfShape (D := limitsLE π)
    ⟨Cat.of (shapeLE π a)ᵒᵖ, hasCardinalLT_arrow_op_iff _ _ |>.2 a.hasCardinalLT⟩

/-- The axioms which say that the limits of cardinality at most `π` of `A` are preserved. -/
def axiomsLE : Axioms.{v, v + 1, v, v, v} ShapeClass.limits.{v} A where
  L := Σ a, (shapeLE π a)ᵒᵖ ⥤ A
  shapeL l := ⟨(shapeLE π l.1)ᵒᵖ, inferInstance⟩
  diagL l := l.2
  cone l := limit.cone l.2
  M := PEmpty
  shapeM m := m.elim
  diagM m := m.elim
  cocone m := m.elim

variable {A} in
theorem isModel_axiomsLE_iff {C : Type u} [Category.{v} C] (G : A ⥤ C) :
    (axiomsLE π A).IsModel G ↔ IsDFunctor (limitsLE π) G := by
  rw [isDFunctor_limitsLE_iff]
  constructor
  · intro h a
    exact ⟨fun {F} => preservesLimit_of_preserves_limit_cone (limit.isLimit F) (h.1 ⟨a, F⟩).some⟩
  · intro h
    refine ⟨fun l => ?_, fun m => m.elim⟩
    have key (a) (F : (shapeLE π a)ᵒᵖ ⥤ A) : Nonempty (IsLimit (G.mapCone (limit.cone F))) :=
      have := h a
      ⟨isLimitOfPreserves G (limit.isLimit F)⟩
    exact key l.1 l.2

variable {A} in
theorem IsRelativeEnvelope.isPresentedBy {R : Type u} [Category.{v} R] {j : A ⥤ R}
    (h : IsRelativeEnvelope (limitsLE π) ShapeClass.limits.{v} j) :
    IsPresentedBy (axiomsLE π A) j where
  hasDLimits := h.hasDLimits
  isModel := (isModel_axiomsLE_iff π j).2 h.isDFunctor
  exists_lift C _ _ G hG := h.exists_lift C G ((isModel_axiomsLE_iff π G).1 hG)
  bijective := h.bijective

/-- An envelope can be transported along an equivalence. -/
theorem IsRelativeEnvelope.of_equivalence {D₀ : ShapeClass.{w, t₀}} {D : ShapeClass.{w, t}}
    {A : Type u₀} [Category.{v₀} A] {R R' : Type u} [Category.{v} R] [Category.{v} R'] {j : A ⥤ R}
    (h : IsRelativeEnvelope D₀ D j) (e : R ≌ R') : IsRelativeEnvelope D₀ D (j ⋙ e.functor) where
  hasDLimits := by
    have := h.hasDLimits
    exact ⟨fun k => have := HasDLimits.hasLimitsOfShape (D := D) (C := R) k
        Adjunction.hasLimitsOfShape_of_equivalence e.inverse,
      fun k => have := HasDLimits.hasColimitsOfShape (D := D) (C := R) k
        Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  isDFunctor := h.isDFunctor.comp D₀ (isDFunctor_of_isEquivalence _)
  exists_lift C _ _ G hG := by
    obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift C G hG
    exact ⟨e.inverse ⋙ r, (isDFunctor_of_isEquivalence _).comp D hr,
      ⟨isoWhiskerLeft j ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e.unitIso.symm r ≪≫
        leftUnitor r) ≪≫ i⟩⟩
  bijective C _ _ r r' hr hr' := by
    have h₁ := h.bijective C (e.functor ⋙ r) (e.functor ⋙ r')
      ((isDFunctor_of_isEquivalence _).comp D hr) ((isDFunctor_of_isEquivalence _).comp D hr')
    let W := (whiskeringLeft R R' C).obj e.functor
    have h₂ : Function.Bijective (fun τ : r ⟶ r' => whiskerLeft e.functor τ) :=
      ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩
    exact h₁.comp h₂

variable {C : Type v} [SmallCategory C]

theorem models_isRelativeEnvelope : IsRelativeEnvelope (limitsLE π) ShapeClass.limits.{v}
    (toModels (C := C) (shapeLE π)).op where
  hasDLimits := (hasDLimits_limits_iff _).2 inferInstance
  isDFunctor := (isDFunctor_limitsLE_iff π _).2 (fun a =>
    have := preservesColimitsOfShape_of_equiv (opOpEquivalence (shapeLE π a)).symm
      (toModels (C := C) (shapeLE π))
    preservesLimitsOfShape_op _ _)
  exists_lift E _ _ G hG := by
    have := (hasDLimits_limits_iff E).1 inferInstance
    obtain ⟨_, _⟩ := modelsOp_universal (C := C) (F := E) (shapeLE π)
    let G' : ObjectProperty.FullSubcategory (fun A : Cᵒᵖ ⥤ E =>
      ∀ a, PreservesLimitsOfShape (shapeLE π a)ᵒᵖ A) := ⟨G, (isDFunctor_limitsLE_iff π G).1 hG⟩
    let W := restrict (toModels (C := C) (shapeLE π)).op
      (fun G : (Models C (shapeLE π))ᵒᵖ ⥤ E => PreservesLimitsOfSize.{v, v} G)
      (fun A => ∀ a, PreservesLimitsOfShape (shapeLE π a)ᵒᵖ A) (by assumption)
    exact ⟨(W.objPreimage G').obj, (isDFunctor_limits_iff _).2 (W.objPreimage G').property,
      ⟨(ObjectProperty.ι _).mapIso (W.objObjPreimageIso G')⟩⟩
  bijective E _ _ r r' hr hr' := by
    have := (hasDLimits_limits_iff E).1 inferInstance
    obtain ⟨_, _⟩ := modelsOp_universal (C := C) (F := E) (shapeLE π)
    let W := restrict (toModels (C := C) (shapeLE π)).op
      (fun G : (Models C (shapeLE π))ᵒᵖ ⥤ E => PreservesLimitsOfSize.{v, v} G)
      (fun A => ∀ a, PreservesLimitsOfShape (shapeLE π a)ᵒᵖ A) (by assumption)
    let x : ObjectProperty.FullSubcategory (fun G : (Models C (shapeLE π))ᵒᵖ ⥤ E =>
      PreservesLimitsOfSize.{v, v} G) := ⟨r, (isDFunctor_limits_iff _).1 hr⟩
    let y : ObjectProperty.FullSubcategory (fun G : (Models C (shapeLE π))ᵒᵖ ⥤ E =>
      PreservesLimitsOfSize.{v, v} G) := ⟨r', (isDFunctor_limits_iff _).1 hr'⟩
    constructor
    · intro τ τ' h
      exact congrArg (fun t => t.hom) (W.map_injective (X := x) (Y := y)
        (a₁ := ObjectProperty.homMk τ) (a₂ := ObjectProperty.homMk τ')
        (ObjectProperty.hom_ext _ h))
    · intro σ
      obtain ⟨τ, hτ⟩ := W.map_surjective (X := x) (Y := y) (ObjectProperty.homMk σ)
      exact ⟨τ.hom, congrArg (fun t => t.hom) hτ⟩

end

/-! ## Characterizations -/

section Characterization

variable (R : Type (v + 1)) [Category.{v} R]

/-- If `Rᵒᵖ` is locally presentable, `R` is the envelope of a small category with the limits of
cardinality at most `π`. -/
theorem exists_isRelativeEnvelope [IsLocallyPresentable.{v} Rᵒᵖ] :
    ∃ (π : Cardinal.{v}) (A : Type v) (_ : SmallCategory A) (j : A ⥤ R), ℵ₀ ≤ π ∧
      HasDLimits (limitsLE π) A ∧ IsRelativeEnvelope (limitsLE π) ShapeClass.limits.{v} j := by
  obtain ⟨π, hπ, _⟩ := IsLocallyPresentable.exists_cardinal.{v} Rᵒᵖ
  have h₀ : ℵ₀ ≤ π := hπ.out.aleph0_le
  have : Fact (Order.succ π).IsRegular := ⟨isRegular_succ h₀⟩
  have : IsCardinalLocallyPresentable Rᵒᵖ (Order.succ π) :=
    IsCardinalLocallyPresentable.of_le Rᵒᵖ (Order.le_succ π)
  have hC (K : Type v) [SmallCategory K] (hK : HasCardinalLT (Arrow K) (Order.succ π)) :
      HasColimitsOfShape K (SmallPresentable.{v} (Order.succ π) Rᵒᵖ) := by
    have := isClosedUnderColimitsOfShape_isCardinalPresentable Rᵒᵖ (κ := Order.succ π) hK
    have : HasColimitsOfShape K (isCardinalPresentable Rᵒᵖ (Order.succ π)).FullSubcategory :=
      hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
        (isCardinalPresentable Rᵒᵖ (Order.succ π)).ι
    exact Adjunction.hasColimitsOfShape_of_equivalence
      (equivSmallModel.{v} (isCardinalPresentable Rᵒᵖ (Order.succ π)).FullSubcategory).inverse
  let e : Rᵒᵖ ≌ Models (SmallPresentable.{v} (Order.succ π) Rᵒᵖ) (shapeLE π) :=
    (accessibleEquivIndCard.{v} (Order.succ π) Rᵒᵖ).trans
      (ObjectProperty.fullSubcategoryCongr (indCard_eq_models (Order.succ π) _ hC))
  refine ⟨π, (SmallPresentable.{v} (Order.succ π) Rᵒᵖ)ᵒᵖ, inferInstance, _, h₀,
    ⟨fun ⟨K, hK⟩ => ?_, fun i => i.elim⟩, (models_isRelativeEnvelope π).of_equivalence
      (e.op.symm.trans (opOpEquivalence R))⟩
  have : HasColimitsOfShape (K : Type v)ᵒᵖ (SmallPresentable.{v} (Order.succ π) Rᵒᵖ) :=
    hC (Kᵒᵖ) ((hasCardinalLT_arrow_op_iff _ _).2 hK)
  exact inferInstanceAs
    (HasLimitsOfShape K (SmallPresentable.{v} (Order.succ π) Rᵒᵖ)ᵒᵖ)

variable {R}

/-- The envelope of a small category with the limits of cardinality at most `π` is algebraic, with
the set of the objects of this category as base. -/
theorem IsRelativeEnvelope.isDBasic {π : Cardinal.{v}} {A : Type v} [SmallCategory A]
    [HasDLimits (limitsLE π) A] {j : A ⥤ R}
    (h : IsRelativeEnvelope (limitsLE π) ShapeClass.limits.{v} j) :
    IsDBasic ShapeClass.limits.{v} j.obj :=
  (h.isPresentedBy π).isDBasic _ hasRules_limits

variable (R)

/-- 4gynb9uTEE4-15016 (4:10:16) [prop] For small limits, a category represents an algebraic theory
if and only if it is the envelope, under small limits, of a small category with the limits of the
diagrams with at most `π` arrows, for some infinite cardinal `π`. -/
@[buffalo "4gynb9uTEE4-15016"]
theorem isDAlgebraic_limits_iff_envelope : IsDAlgebraic ShapeClass.limits.{v} R ↔
    ∃ (π : Cardinal.{v}) (A : Type v) (_ : SmallCategory A) (j : A ⥤ R), ℵ₀ ≤ π ∧
      HasDLimits (limitsLE π) A ∧ IsRelativeEnvelope (limitsLE π) ShapeClass.limits.{v} j := by
  constructor
  · intro h
    have := h.isLocallyPresentable_op
    exact exists_isRelativeEnvelope R
  · rintro ⟨π, A, _, j, _, _, h⟩
    exact ⟨A, j.obj, h.isDBasic⟩

/-- 4gynb9uTEE4-3986 (1:06:26) [prop] For small limits, a category `R` represents an algebraic
theory if and only if `Rᵒᵖ` is accessible and has small colimits. -/
@[buffalo "4gynb9uTEE4-3986"]
theorem isDAlgebraic_limits_iff : IsDAlgebraic ShapeClass.limits.{v} R ↔
    IsAccessibleCategory.{v} Rᵒᵖ ∧ HasColimitsOfSize.{v, v} Rᵒᵖ := by
  constructor
  · intro h
    have := h.isLocallyPresentable_op
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    have : IsLocallyPresentable.{v} Rᵒᵖ := isLocallyPresentable_of
    exact (isDAlgebraic_limits_iff_envelope R).2 (exists_isRelativeEnvelope R)

variable {R} in
/-- 4gynb9uTEE4-3986 (1:06:26) [prop], the category `T(Set)`: for small limits and `R` algebraic,
the category of the functors `R ⥤ Set` commuting with small limits is equivalent to `Rᵒᵖ`, by
`X ↦ Hom(X, -)`. -/
@[buffalo "4gynb9uTEE4-3986"]
theorem IsDAlgebraic.realizations (h : IsDAlgebraic ShapeClass.limits.{v} R) :
    (ObjectProperty.lift (fun F : R ⥤ Type v => IsDFunctor ShapeClass.limits.{v} F) coyoneda
      (fun _ => (isDFunctor_limits_iff _).2 inferInstance)).IsEquivalence := by
  have := h.isLocallyPresentable_op
  refine { essSurj := ⟨fun F => ?_⟩ }
  have := (isDFunctor_limits_iff _).1 F.property
  have hF : (unopUnop R ⋙ F.obj).IsRepresentable := (isRepresentable_iff _).2 inferInstance
  let e := (unopUnop R ⋙ F.obj).reprW
  refine ⟨(unopUnop R ⋙ F.obj).reprX, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun r => (opEquiv (op r) (unopUnop R ⋙ F.obj).reprX).symm.toIso ≪≫ e.app (op (op r)))
    (fun {x y} f => ?_))⟩⟩
  ext g
  exact congrArg (fun t => t g.op) (e.hom.naturality f.op.op)

end Characterization

end

end Buffalo.RelativeLimits
