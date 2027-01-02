/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BasicEveryClass
import Grothendieck.Attr

/-!
# A small category is a full subcategory of its envelope

Let `D = (D', D'')` be any class of limits and colimits with small shapes, small or not. We prove
that the functor `j : A ⥤ E` from an essentially small category `A` to its `D`-envelope is fully
faithful (`IsEnvelope.full_faithful`). For all the small limits and all the small colimits, `E` is
the free bicomplete category on `A`.

## The proof

The universal model of the empty family of conditions, for the class without limits and colimits, is
equivalent to `A`: this is the initial model of the stage of the empty subclass of `D`. The
comparison of a small stage with the universal model for `D` is fully faithful
(`Stage.full_faithful`), by the gluing argument of
`Buffalo/CategoryTheory/GluingFullyFaithful.lean`. Hence so is the functor from `A` to the universal
model.

## References

* A. Joyal, *Free bicomplete categories*, C. R. Math. Rep. Acad. Sci. Canada 17 (1995), 219-224:
  the free categories with all small limits and colimits
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t u v u₀ v₀ ℓ

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Empty

variable {D : ShapeClass.{w, w + 1}} {A : Type w} [SmallCategory A]

variable (D A) in
/-- The empty family of conditions on the functors on `A`. -/
def Spec.none : Spec.{w, w + 1, w, w, ℓ} D A :=
  ⟨Axioms.none D A, fun _ _ _ => False, fun _ _ _ _ => False⟩

/-- Every functor satisfies the empty family of conditions. -/
theorem Spec.isModel_none {C : Type u} [Category.{v} C] (G : A ⥤ C) :
    (Spec.none.{w, ℓ} D A).IsModel G :=
  ⟨⟨fun l => l.elim, fun m => m.elim⟩, fun _ h => h.elim, fun _ _ h => h.elim⟩

theorem isDFunctor_subset_empty {C : Type u} [Category.{v} C] {C' : Type u₀} [Category.{v₀} C']
    (F : C ⥤ C') : IsDFunctor (D.subset ∅ ∅) F :=
  ⟨fun k => k.property.elim, fun k => k.property.elim⟩

/-- For the class without limits and colimits, a universal model of the empty family of conditions
is an equivalence. -/
theorem isEquivalence_of_isUniversalFor {S : Spec.{w, w + 1, w, w, ℓ} (D.subset ∅ ∅) A}
    (hS : ∀ {C : Type w} [SmallCategory C] (G : A ⥤ C), S.IsModel G) {E : Type w}
    [SmallCategory E] {j : A ⥤ E} (hA : IsUniversalFor S j A) (hE : IsUniversalFor S j E) :
    j.IsEquivalence := by
  obtain ⟨r, -, ⟨c⟩⟩ := hA.exists_lift (𝟭 A) (hS _)
  obtain ⟨u, -⟩ := hE.exists_iso (isDFunctor_subset_empty (r ⋙ j))
    (isDFunctor_subset_empty (𝟭 E)) (isoWhiskerRight c j)
  exact (CategoryTheory.Equivalence.mk j r c.symm u).isEquivalence_functor

/-- The functor from `A` to the universal model of the empty family of conditions is fully
faithful. -/
theorem IsBigModel.full_faithful {C : Type (w + 1)} [Category.{w + 1} C] {i : A ⥤ C}
    (h : IsBigModel (Spec.none.{w, ℓ} D A) i) : i.Full ∧ i.Faithful := by
  have h₀ : (D.subset ∅ ∅).IsSmall :=
    ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
  obtain ⟨T⟩ := h.nonempty_stage h₀ (fun l => l.elim) fun m => m.elim
  have (X : Type w) [SmallCategory X] : HasDLimits (D.subset ∅ ∅) X :=
    ⟨fun k => k.property.elim, fun k => k.property.elim⟩
  have : T.j.IsEquivalence := isEquivalence_of_isUniversalFor
    (fun G => ((Spec.none D A).isModel_restrict_iff T.memL T.memM).2 (Spec.isModel_none G))
    (T.init.isUniversalFor h₀ A) (T.init.isUniversalFor h₀ T.E)
  obtain ⟨_, _⟩ := T.full_faithful h
  exact ⟨Functor.Full.of_iso T.iso, Functor.Faithful.of_iso T.iso⟩

end Empty

variable {D : ShapeClass.{w, t}} {A : Type u₀} [Category.{v₀} A] {R : Type (w + 1)} [Category.{w} R]
  {j : A ⥤ R}

/-- PqCQM3Pcl6Q-20613 (5:43:33) [rem, partial] **The functor from a category to its envelope is
fully faithful**, for every class `D` of limits and colimits with small shapes and every essentially
small category `A`: the envelope is obtained from `A` by adjoining limits and colimits, without
change of the arrows between the objects of `A`. (The categories which are not essentially small are
not treated here.) -/
@[buffalo "PqCQM3Pcl6Q-20613"]
theorem IsEnvelope.full_faithful [EssentiallySmall.{w} A] (h : IsEnvelope D j) :
    j.Full ∧ j.Faithful := by
  let e := equivSmallModel.{w} A
  let S := Spec.none.{w, 0} D.normal (SmallModel.{w} A)
  have : Small.{w} S.ax.L := inferInstanceAs (Small.{w} PEmpty)
  have : Small.{w} S.ax.M := inferInstanceAs (Small.{w} PEmpty)
  have h₁ := (h.change (sameLimits_normal D)).of_equivalence e
  have h₂ : IsUniversalModel S (e.inverse ⋙ j) := ⟨h₁.hasDLimits, Spec.isModel_none _,
    fun C _ _ G _ => h₁.exists_lift C G, h₁.bijective⟩
  obtain ⟨C, _, i, e', hi, ⟨c⟩⟩ := h₂.exists_equivalence_bigModel
  obtain ⟨_, _⟩ := hi.full_faithful
  have : (e.inverse ⋙ j).Full := Functor.Full.of_iso c
  have : (e.inverse ⋙ j).Faithful := Functor.Faithful.of_iso c
  let c' : e.functor ⋙ e.inverse ⋙ j ≅ j := isoWhiskerRight e.unitIso.symm j
  exact ⟨Functor.Full.of_iso c', Functor.Faithful.of_iso c'⟩

end

end Buffalo.RelativeLimits
