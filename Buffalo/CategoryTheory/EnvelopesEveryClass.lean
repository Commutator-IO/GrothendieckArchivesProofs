/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SmallClassRules
public import Buffalo.CategoryTheory.SmallStages
public import Buffalo.CategoryTheory.UnboundedSteps
import Grothendieck.Attr

/-!
# The envelopes exist for every class `D` of limits and colimits

Let `D = (D', D'')` be any class of limits and colimits with small shapes; it may be a proper class
on both sides, for instance all the small limits and all the small colimits. We prove that every
essentially small category `A` has a `D`-envelope `j : A ⥤ E` with small sets of arrows
(`exists_isEnvelope_of_essentiallySmall`), without hypothesis (H). More generally, every small
family of conditions on `A` has a universal model (`exists_isUniversalModel_of_small`).

It follows that the result of `Buffalo/CategoryTheory/UnboundedSteps.lean` on finite limits and all
small colimits holds without hypothesis (`exists_isDBasic_not_bounded_finiteLimitsColimits`).

## Universes

The shapes are in `Type w`, and `A` is essentially `w`-small. The envelope has its objects in
`Type (w + 1)` and its sets of arrows in `Type w`, and its universal property is about the
categories of `Cat_D` with the same universes, as in hypothesis (H) for `v = w` and `u = w + 1`. The
class `D` is indexed by a type of any universe.

## The proof

For a class `D` which is small, this is `exists_isEnvelope`. The class `D` is small for the next
universe, so the envelope exists with large sets of arrows. It is the union of the envelopes for the
small subclasses of `D`, which are full subcategories by a gluing argument
(`Buffalo/CategoryTheory/GluingFullyFaithful.lean`, `Buffalo/CategoryTheory/SmallStages.lean`).
Hence its sets of arrows are small.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33 and 8:08:14
* the companion article on problem three, `docs/problem-three/article.tex`, Question 8.2
* A. Joyal, *Free bicomplete categories*, C. R. Math. Rep. Acad. Sci. Canada 17 (1995), 219-224:
  the free categories with all small limits and colimits
* Alderliefste, hexagon:2612.04454, version 2 (https://hexagonmath.org/2612.04454v2; AI-produced
  research programme, not checked by a human), which announces the case of finite limits and small
  colimits, with another proof
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t u v u' v' u₀ v₀ ℓ v₁ u₁ v₂ u₂

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Transport along an equivalence -/

section Transport

variable {D : ShapeClass.{w, t}} {A : Type u₀} [Category.{v₀} A] {S : Spec.{w, t, v₀, u₀, ℓ} D A}

theorem isDFunctor_equivalence {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (F : X ⥤ Y) [F.IsEquivalence] : IsDFunctor D F :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

theorem HasDLimits.of_equivalence {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (h : HasDLimits D X) (e : X ≌ Y) : HasDLimits D Y :=
  ⟨fun k => have := h.hasLimitsOfShape k
    Adjunction.hasLimitsOfShape_of_equivalence e.inverse,
  fun k => have := h.hasColimitsOfShape k
    Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩

theorem IsUniversalFor.comp_equivalence {E : Type u₁} [Category.{v₁} E] {R : Type u₂}
    [Category.{v₂} R] {j : A ⥤ E} {X : Type u} [Category.{v} X] (h : IsUniversalFor S j X)
    (e : E ≌ R) : IsUniversalFor S (j ⋙ e.functor) X where
  exists_lift G hG := by
    obtain ⟨r, hr, ⟨c⟩⟩ := h.exists_lift G hG
    exact ⟨e.inverse ⋙ r, (isDFunctor_equivalence _).comp D hr,
      ⟨isoWhiskerLeft j (isoWhiskerRight e.unitIso.symm r) ≪≫ c⟩⟩
  bijective r r' hr hr' := by
    let W := (whiskeringLeft E R X).obj e.functor
    exact (h.bijective _ _ ((isDFunctor_equivalence _).comp D hr)
      ((isDFunctor_equivalence _).comp D hr')).comp
        (f := fun τ : r ⟶ r' => whiskerLeft e.functor τ) ⟨W.map_injective, W.map_surjective⟩

theorem ConditionG.comp_equivalence {I : Type w} {X : Type u₁} [Category.{v₁} X] {Y : Type u₂}
    [Category.{v₂} Y] {i : I → X} (h : ConditionG D i) (e : X ≌ Y) :
    ConditionG D (fun x => e.functor.obj (i x)) := fun P _ hI hl hc Y => by
  have hX : ∀ X, P (e.functor.obj X) := h (P.inverseImage e.functor) inferInstance hI
    (fun k => have := hl k; inferInstance) (fun k => have := hc k; inferInstance)
  exact P.prop_of_iso (e.counitIso.app Y) (hX _)

end Transport

/-! ## The universal models of the small families of conditions -/

section Models

variable {D : ShapeClass.{w, w + 1}}

/-- **The universal models exist for every class `D`**: every small family of conditions `S` on a
small category has a universal model in `Cat_D`, with small sets of arrows, whose image satisfies
condition (G). -/
theorem exists_isUniversalModel_of_small {A : Type w} [SmallCategory A]
    (S : Spec.{w, w + 1, w, w, ℓ} D A) [Small.{w} S.ax.L] [Small.{w} S.ax.M] :
    ∃ (R : Type (w + 1)) (_ : Category.{w} R) (j : A ⥤ R), IsUniversalModel S j ∧
      ConditionG D j.obj := by
  obtain ⟨C, _, i, h⟩ := exists_bigModel S
  have := h.locallySmall_hom
  let e := ShrinkHoms.equivalence.{w} C
  have key (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] :=
    (h.locallySmall X).comp_equivalence e
  exact ⟨ShrinkHoms C, inferInstance, i ⋙ e.functor, ⟨h.hasDLimits.of_equivalence e,
    h.isModel.comp (isDFunctor_equivalence _), fun X _ _ => (key X).exists_lift,
    fun X _ _ => (key X).bijective⟩, h.conditionG.comp_equivalence e⟩

end Models

/-! ## The envelopes -/

section Envelopes

/-- The class `D`, indexed by its shapes. -/
def ShapeClass.normal (D : ShapeClass.{w, t}) : ShapeClass.{w, w + 1} where
  LimIndex := {J : Cat.{w, w} // ∃ k, J = Cat.of (D.limShape k)}
  limShape J := J.val
  limCat _ := inferInstance
  ColimIndex := {J : Cat.{w, w} // ∃ k, J = Cat.of (D.colimShape k)}
  colimShape J := J.val
  colimCat _ := inferInstance

variable {D : ShapeClass.{w, t}}

theorem hasDLimits_normal_iff {C : Type u} [Category.{v} C] :
    HasDLimits D.normal C ↔ HasDLimits D C := by
  refine ⟨fun h => ⟨fun k => h.hasLimitsOfShape ⟨_, k, rfl⟩,
    fun k => h.hasColimitsOfShape ⟨_, k, rfl⟩⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    exact h.hasLimitsOfShape k
  · rintro ⟨_, k, rfl⟩
    exact h.hasColimitsOfShape k

theorem isDFunctor_normal_iff {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {F : C ⥤ C'} : IsDFunctor D.normal F ↔ IsDFunctor D F := by
  refine ⟨fun h => ⟨fun k => h.1 ⟨_, k, rfl⟩, fun k => h.2 ⟨_, k, rfl⟩⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    exact h.1 k
  · rintro ⟨_, k, rfl⟩
    exact h.2 k

theorem conditionG_normal_iff {I : Type w} {C : Type u} [Category.{v} C] {i : I → C} :
    ConditionG D.normal i ↔ ConditionG D i := by
  refine ⟨fun h P hP hI hl hc => h P hP hI ?_ ?_, fun h P hP hI hl hc =>
    h P hP hI (fun k => hl ⟨_, k, rfl⟩) fun k => hc ⟨_, k, rfl⟩⟩
  · rintro ⟨_, k, rfl⟩
    exact hl k
  · rintro ⟨_, k, rfl⟩
    exact hc k

/-- PqCQM3Pcl6Q-20613 (5:43:33) [rem, partial] **Existence of the envelopes, for every class `D`.** Every
essentially small category `A` has a `D`-envelope `j : A ⥤ E`, with small sets of arrows. It is
obtained by adjoining the limits of type `D'` and the colimits of type `D''`: every full subcategory
of `E` which contains the image of `A` and is stable under isomorphisms, under these limits and
under these colimits is `E` (condition (G)). Neither `D'` nor `D''` is supposed to be small. (The
index entry is about every category `A`; the categories which are not essentially small are not
treated here.) -/
@[buffalo "PqCQM3Pcl6Q-20613"]
theorem exists_isEnvelope_of_essentiallySmall (D : ShapeClass.{w, t}) (A : Type u₀)
    [Category.{v₀} A] [EssentiallySmall.{w} A] :
    ∃ (E : Type (w + 1)) (_ : Category.{w} E) (j : A ⥤ E), IsEnvelope D j ∧
      ∀ P : ObjectProperty E, P.IsClosedUnderIsomorphisms → (∀ a, P (j.obj a)) →
        (∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k)) →
        (∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) → ∀ X, P X := by
  let e := equivSmallModel.{w} A
  let S : Spec.{w, w + 1, w, w, 0} D.normal (SmallModel.{w} A) :=
    ⟨Axioms.none _ _, fun _ _ _ => False, fun _ _ _ _ => False⟩
  have : Small.{w} S.ax.L := inferInstanceAs (Small.{w} PEmpty)
  have : Small.{w} S.ax.M := inferInstanceAs (Small.{w} PEmpty)
  obtain ⟨E, _, j, h, hG⟩ := exists_isUniversalModel_of_small S
  refine ⟨E, _, e.functor ⋙ j, ⟨hasDLimits_normal_iff.1 h.hasDLimits, fun C _ _ G => ?_,
    fun C _ _ r r' hr hr' => ?_⟩, fun P hP hI => conditionG_normal_iff.1 hG P hP fun x =>
      P.prop_of_iso (j.mapIso (e.counitIso.app x)) (hI (e.inverse.obj x))⟩
  · have : HasDLimits D.normal C := hasDLimits_normal_iff.2 ‹_›
    obtain ⟨r, hr, ⟨c⟩⟩ := h.exists_lift C (e.inverse ⋙ G)
      ⟨⟨fun l => l.elim, fun m => m.elim⟩, fun _ hf => hf.elim, fun _ _ hf => hf.elim⟩
    exact ⟨r, isDFunctor_normal_iff.1 hr,
      ⟨isoWhiskerLeft e.functor c ≪≫ isoWhiskerRight e.unitIso.symm G⟩⟩
  · have : HasDLimits D.normal C := hasDLimits_normal_iff.2 ‹_›
    let W := (whiskeringLeft A _ C).obj e.functor
    exact Function.Bijective.comp (g := fun τ : j ⋙ r ⟶ j ⋙ r' => whiskerLeft e.functor τ)
      ⟨W.map_injective, W.map_surjective⟩
      (h.bijective C r r' (isDFunctor_normal_iff.2 hr) (isDFunctor_normal_iff.2 hr'))

end Envelopes

/-! ## Finite limits and all small colimits -/

/-- PqCQM3Pcl6Q-29294 (8:08:14) [rem, partial] **For finite limits and all small colimits, there is
a basic category in which no small family of objects generates in a small number of steps**: for
every small family `i` of objects and every small ordinal `α`, some object is not at the stage `α`
of the saturation of `i`. The category is the free one on four objects, and its existence is not a
hypothesis. The bounded number of operations expected in the index entry thus fails for this
class. -/
@[buffalo "PqCQM3Pcl6Q-29294"]
theorem exists_isDBasic_not_bounded_finiteLimitsColimits :
    ∃ (R : Type (w + 1)) (_ : Category.{w} R) (I : Type w) (i₀ : I → R),
      IsDBasic ShapeClass.finiteLimitsColimits.{w} i₀ ∧
      ∀ (I' : Type w) (i : I' → R) (α : Ordinal.{w}),
        ∃ X, ¬ satur ShapeClass.finiteLimitsColimits.{w} i α X := by
  obtain ⟨R, _, j, hj, -⟩ := exists_isEnvelope_of_essentiallySmall
    ShapeClass.finiteLimitsColimits.{w} (Discrete (ULift.{w} (Fin 4)))
  exact ⟨R, _, _, _, hj.not_bounded_finiteLimitsColimits Equiv.ulift.symm.toEmbedding⟩

end

end Buffalo.RelativeLimits
