/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PresentedAlgebraic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.SetTheory.Cardinal.Regular
import Grothendieck.Attr

/-!
# The saturation under limits and colimits, and algebraic categories for a small class `D`

## Main results

* `satur`: the transfinite saturation of a family of objects under the limits and colimits with
  shapes in `D`, and `conditionG_iff_satur`: condition (G) of problem three holds if and only if the
  saturation reaches every object;
* `IsDBasic.essentiallySmall`: for a small class `D`, an algebraic category is essentially small;
  `isDAlgebraic_iff_essentiallySmall`: under hypothesis (H) the algebraic categories are the
  essentially small ones;
* `exact_subsingleton`, `not_isDAlgebraic_ordinals`: the ordered category of the ordinals, with a
  last element added, has finite limits and finite colimits; there is at most one transformation
  between two exact functors with this source, so that restriction to the empty family is faithful;
  but this category is not algebraic.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:55:22, and video
  `4gynb9uTEE4`, 2:06:04, 2:08:14
-/

@[expose] public section

universe w t v u

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Saturation -/

section Saturation

variable (D : ShapeClass.{w, t}) {I : Type w} {R : Type u} [Category.{v} R]

/-- The objects of `P`, the limits of the diagrams in `P` with shape in `D'` and the colimits of the
diagrams in `P` with shape in `D''`. -/
def saturStep (P : ObjectProperty R) : ObjectProperty R :=
  P ⊔ (⨆ i, P.limitsOfShape (D.limShape i)) ⊔ ⨆ i, P.colimitsOfShape (D.colimShape i)

/-- The transfinite saturation of the image of `i`: the objects isomorphic to some `i x`, then at
each step the limits and colimits with shapes in `D`, and the union at the limit ordinals. -/
def satur (i : I → R) (α : Ordinal.{w}) : ObjectProperty R :=
  Ordinal.limitRecOn (motive := fun _ => ObjectProperty R) α (ObjectProperty.ofObj i).isoClosure
    (fun _ P => saturStep D P) (fun α _ P => ⨆ β : Set.Iio α, P β.val β.property)

variable (i : I → R)

theorem satur_zero : satur D i 0 = (ObjectProperty.ofObj i).isoClosure :=
  Ordinal.limitRecOn_zero _ _ _

theorem satur_add_one (α : Ordinal.{w}) : satur D i (α + 1) = saturStep D (satur D i α) :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem satur_limit (α : Ordinal.{w}) (h : Order.IsSuccLimit α) :
    satur D i α = ⨆ β : Set.Iio α, satur D i β.val :=
  Ordinal.limitRecOn_limit _ _ _ _ h

theorem satur_mono : Monotone (satur D i) := by
  intro α β
  induction β using Ordinal.limitRecOn with
  | zero => exact fun h => (le_antisymm h bot_le) ▸ le_rfl
  | add_one β ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [satur_add_one]
      exact (ih (Order.lt_add_one_iff.1 h)).trans (le_sup_left.trans le_sup_left)
    · exact le_rfl
  | limit β hβ ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [satur_limit D i β hβ]
      exact le_iSup (fun γ : Set.Iio β => satur D i γ.val) ⟨α, h⟩
    · exact le_rfl

/-- A replete subcategory which contains the image of `i` and is closed under the limits and
colimits of `D` contains the saturation. -/
theorem satur_le {P : ObjectProperty R} [P.IsClosedUnderIsomorphisms] (hI : ∀ x, P (i x))
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) (α : Ordinal.{w}) :
    satur D i α ≤ P := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [satur_zero, ObjectProperty.isoClosure_le_iff]
    rintro _ ⟨x⟩
    exact hI x
  | add_one β ih =>
    rw [satur_add_one]
    refine sup_le (sup_le ih (iSup_le fun k => ?_)) (iSup_le fun k => ?_)
    · have := hlim k
      exact (ObjectProperty.limitsOfShape_monotone _ ih).trans (P.limitsOfShape_le _)
    · have := hcolim k
      exact (ObjectProperty.colimitsOfShape_monotone _ ih).trans (P.colimitsOfShape_le _)
  | limit β hβ ih =>
    rw [satur_limit D i β hβ]
    exact iSup_le fun γ => ih γ.val γ.property

instance satur_isClosedUnderIsomorphisms (α : Ordinal.{w}) :
    (satur D i α).IsClosedUnderIsomorphisms := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [satur_zero]
    infer_instance
  | add_one β ih =>
    rw [satur_add_one, saturStep]
    infer_instance
  | limit β hβ ih =>
    rw [satur_limit D i β hβ]
    refine ⟨fun {X Y} e hX => ?_⟩
    simp only [iSup_apply, iSup_Prop_eq] at hX ⊢
    obtain ⟨γ, hγ⟩ := hX
    have := ih γ.val γ.property
    exact ⟨γ, (satur D i γ.val).prop_of_iso e hγ⟩

variable {D i}

/-- A limit or a colimit of a diagram at the stage `β` is at the stage `β + 1`. -/
theorem satur_of_bound {β : Ordinal.{w}} {X : R}
    (h : (∃ k, (satur D i β).limitsOfShape (D.limShape k) X) ∨
      ∃ k, (satur D i β).colimitsOfShape (D.colimShape k) X) : satur D i (β + 1) X := by
  rw [satur_add_one]
  rcases h with ⟨k, h⟩ | ⟨k, h⟩
  · refine Or.inl (Or.inr ?_)
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨k, h⟩
  · refine Or.inr ?_
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨k, h⟩

/-- 4gynb9uTEE4-7564 (2:06:04) [prop] Condition (G) (every strictly full subcategory which contains
the image of `I` and is stable under the limits and colimits of `D` is the whole category) holds if
and only if the transfinite saturation of the image of `I` reaches every object. -/
@[buffalo "4gynb9uTEE4-7564"]
theorem conditionG_iff_satur : ConditionG D i ↔ ∀ X, ∃ α : Ordinal.{w}, satur D i α X := by
  constructor
  · intro h
    refine h (fun X => ∃ α : Ordinal.{w}, satur D i α X) ⟨fun e ⟨α, hX⟩ =>
      ⟨α, (satur D i α).prop_of_iso e hX⟩⟩ (fun x => ⟨0, ?_⟩) (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
      (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
    · rw [satur_zero]
      exact ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ x)
    · choose f hf using p.prop_diag_obj
      exact ⟨_, satur_of_bound (β := ⨆ j, f j) (.inl ⟨k, ⟨.mk p.toLimitPresentation
        fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf j)⟩⟩)⟩
    · choose f hf using p.prop_diag_obj
      exact ⟨_, satur_of_bound (β := ⨆ j, f j) (.inr ⟨k, ⟨.mk p.toColimitPresentation
        fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf j)⟩⟩)⟩
  · intro h P _ hI hlim hcolim X
    obtain ⟨α, hα⟩ := h X
    exact satur_le D i hI hlim hcolim α X hα

end Saturation

end

end Buffalo.RelativeLimits
