/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.IndContinuous
import Grothendieck.Attr

/-!
# Buffalo, topos theory: limits in the category of realizations of a theory

Let `R` be a category, `D'` and `D''` two families of diagram shapes. The realizations in `C` of the
theory represented by `R` are the functors `R ⥤ C` commuting with the limits of shape in `D'` and
the colimits of shape in `D''`; they form a full subcategory `T(C)` of `R ⥤ C`. If `C` has limits
of shape `δ` which commute with the colimits of shape in `D''`, we prove that `T(C)` has limits of
shape `δ`, computed argumentwise, and that the functors `T(C) ⥤ T'(C)` and `T(C) ⥤ T(C')` defined
by a morphism of theories and by a functor `C ⥤ C'` commute with them. Entries 4gynb9uTEE4-9714,
-9915, -9978 and -10103 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:41:54–2:48:23
-/

@[expose] public section

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Realizations

variable {α : Type u} (K : α → Type v) [∀ a, SmallCategory (K a)]
  {β : Type u} (L : β → Type v) [∀ b, SmallCategory (L b)]
  {R : Type u₁} [Category.{v₁} R] {R' : Type u₄} [Category.{v₄} R']
  {C : Type u₂} [Category.{v₂} C] {C' : Type u₃} [Category.{v₃} C']
  (δ : Type w) [Category.{v} δ]

/-- The functors `R ⥤ C` commuting with the limits of the shapes `K a` (`D'`) and with the colimits
of the shapes `L b` (`D''`). -/
def realizationProperty : ObjectProperty (R ⥤ C) := fun F =>
  (∀ a, PreservesLimitsOfShape (K a) F) ∧ ∀ b, PreservesColimitsOfShape (L b) F

variable (R C) in
/-- The category `T(C)` of the realizations in `C` of the theory represented by `R`. -/
abbrev Realizations := (realizationProperty K L (R := R) (C := C)).FullSubcategory

/-- The limits of shape `δ` of `C` commute with the colimits of the shapes `L b`. -/
abbrev LimitsCommute (C : Type u₂) [Category.{v₂} C] [HasLimitsOfShape δ C] : Prop :=
  ∀ b, PreservesColimitsOfShape (L b) (lim : (δ ⥤ C) ⥤ C)

variable {δ} in
theorem preservesColimitsOfShape_of_isLimit [HasLimitsOfShape δ C] {F : δ ⥤ R ⥤ C} {c : Cone F}
    (hc : IsLimit c) (M : Type v) [SmallCategory M]
    [PreservesColimitsOfShape M (lim : (δ ⥤ C) ⥤ C)]
    (h : ∀ j, PreservesColimitsOfShape M (F.obj j)) : PreservesColimitsOfShape M c.pt := by
  have : PreservesColimitsOfShape M F.flip :=
    preservesColimitsOfShape_of_evaluation _ _ (fun j => h j)
  have e : c.pt ≅ F.flip ⋙ lim :=
    hc.conePointUniqueUpToIso (limit.isLimit F) ≪≫ limitIsoFlipCompLim F
  exact preservesColimitsOfShape_of_natIso e.symm

theorem realizationProperty_isClosedUnderLimits [HasLimitsOfShape δ C] (h : LimitsCommute L δ C) :
    (realizationProperty K L (R := R) (C := C)).IsClosedUnderLimitsOfShape δ where
  limitsOfShape_le := by
    rintro _ ⟨p⟩
    exact ⟨fun a => preservesLimitsOfShape_of_isLimit (K a) δ p.isLimit
      (fun j => (p.prop_diag_obj j).1 a),
      fun b => preservesColimitsOfShape_of_isLimit p.isLimit (L b)
        (fun j => (p.prop_diag_obj j).2 b)⟩

/-- 4gynb9uTEE4-9714 (2:41:54) [prop] If `C` has limits of type `δ` commuting with the colimits of
types `D''`, the category `T(C)` has these limits, and they are computed argumentwise, that is, the
inclusion `T(C) ⥤ Hom(R, C)` commutes with them. -/
@[buffalo "4gynb9uTEE4-9714"]
theorem realizations_hasLimitsOfShape [HasLimitsOfShape δ C] (h : LimitsCommute L δ C) :
    HasLimitsOfShape δ (Realizations K L R C) ∧
      PreservesLimitsOfShape δ (realizationProperty K L (R := R) (C := C)).ι := by
  have := realizationProperty_isClosedUnderLimits K L (R := R) δ h
  exact ⟨hasLimitsOfShape_of_closedUnderLimits _ _, inferInstance⟩

/-- 4gynb9uTEE4-9978 (2:46:18) [prop] For every object `r` of `R`, the evaluation functor
`T(C) ⥤ C`, `F ↦ F(r)`, commutes with limits of type `δ`. -/
@[buffalo "4gynb9uTEE4-9978"]
theorem realizations_evaluation_preserves [HasLimitsOfShape δ C] (h : LimitsCommute L δ C)
    (r : R) : PreservesLimitsOfShape δ
      ((realizationProperty K L (R := R) (C := C)).ι ⋙ (evaluation R C).obj r) := by
  obtain ⟨_, _⟩ := realizations_hasLimitsOfShape K L (R := R) δ h
  infer_instance

/-- 4gynb9uTEE4-10103 (2:48:23) [prop] If `D'' = ∅` and if `C` has limits of type `δ`, `T(C)` has
them too, computed argumentwise ... -/
@[buffalo "4gynb9uTEE4-10103"]
theorem realizations_hasLimitsOfShape_of_isEmpty [IsEmpty β] [HasLimitsOfShape δ C] :
    HasLimitsOfShape δ (Realizations K L R C) ∧
      PreservesLimitsOfShape δ (realizationProperty K L (R := R) (C := C)).ι :=
  realizations_hasLimitsOfShape K L δ (fun b => isEmptyElim b)

/-- ... and if `C` has small limits, so has `T(C)`. -/
@[buffalo "4gynb9uTEE4-10103"]
theorem realizations_hasLimits_of_isEmpty [IsEmpty β] [HasLimitsOfSize.{v, w} C] :
    HasLimitsOfSize.{v, w} (Realizations K L R C) :=
  ⟨fun δ _ => (realizations_hasLimitsOfShape_of_isEmpty K L δ).1⟩

/-- The functor `T(C) ⥤ T'(C)` defined by a morphism of theories `T ⟶ T'`, that is, by a functor
`f : R' ⥤ R` commuting with the limits of types `D'` and the colimits of types `D''`. -/
abbrev realizationsPrecomp (f : R' ⥤ R) (hf : realizationProperty K L f) :
    Realizations K L R C ⥤ Realizations K L R' C :=
  ObjectProperty.lift _
    ((realizationProperty K L (R := R) (C := C)).ι ⋙ (whiskeringLeft R' R C).obj f) (fun F => by
      have hF := F.property
      exact ⟨fun a => by
          have := hf.1 a
          have : PreservesLimitsOfShape (K a) F.obj := hF.1 a
          exact comp_preservesLimitsOfShape f F.obj,
        fun b => by
          have := hf.2 b
          have : PreservesColimitsOfShape (L b) F.obj := hF.2 b
          exact comp_preservesColimitsOfShape f F.obj⟩)

/-- The functor `T(C) ⥤ T(C')` defined by a functor `g : C ⥤ C'` commuting with the limits of types
`D'` and the colimits of types `D''`. -/
abbrev realizationsPostcomp (g : C ⥤ C') (hg : realizationProperty K L g) :
    Realizations K L R C ⥤ Realizations K L R C' :=
  ObjectProperty.lift _
    ((realizationProperty K L (R := R) (C := C)).ι ⋙ (whiskeringRight R C C').obj g) (fun F => by
      have hF := F.property
      exact ⟨fun a => by
          have := hg.1 a
          have : PreservesLimitsOfShape (K a) F.obj := hF.1 a
          exact comp_preservesLimitsOfShape F.obj g,
        fun b => by
          have := hg.2 b
          have : PreservesColimitsOfShape (L b) F.obj := hF.2 b
          exact comp_preservesColimitsOfShape F.obj g⟩)

/-- 4gynb9uTEE4-9915 (2:45:15) [prop] A morphism of representable theories `T ⟶ T'` gives a functor
`T(C) ⥤ T'(C)` commuting with the limits of type `δ` ... -/
@[buffalo "4gynb9uTEE4-9915"]
theorem realizationsPrecomp_preserves [HasLimitsOfShape δ C] (h : LimitsCommute L δ C)
    (f : R' ⥤ R) (hf : realizationProperty K L f) :
    PreservesLimitsOfShape δ (realizationsPrecomp K L (C := C) f hf) := by
  obtain ⟨_, _⟩ := realizations_hasLimitsOfShape K L (R := R) δ h
  have : PreservesLimitsOfShape δ (realizationsPrecomp K L (C := C) f hf ⋙
      (realizationProperty K L (R := R') (C := C)).ι) :=
    inferInstanceAs (PreservesLimitsOfShape δ ((realizationProperty K L (R := R) (C := C)).ι ⋙
      (whiskeringLeft R' R C).obj f))
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (realizationProperty K L (R := R') (C := C)).ι

/-- ... and likewise `T(C) ⥤ T(C')`, if `C ⥤ C'` commutes with them. -/
@[buffalo "4gynb9uTEE4-9915"]
theorem realizationsPostcomp_preserves [HasLimitsOfShape δ C] (h : LimitsCommute L δ C)
    (g : C ⥤ C') (hg : realizationProperty K L g) [PreservesLimitsOfShape δ g] :
    PreservesLimitsOfShape δ (realizationsPostcomp K L (R := R) g hg) := by
  obtain ⟨_, _⟩ := realizations_hasLimitsOfShape K L (R := R) δ h
  have : PreservesLimitsOfShape δ (realizationsPostcomp K L (R := R) g hg ⋙
      (realizationProperty K L (R := R) (C := C')).ι) :=
    inferInstanceAs (PreservesLimitsOfShape δ ((realizationProperty K L (R := R) (C := C)).ι ⋙
      (whiskeringRight R C C').obj g))
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (realizationProperty K L (R := R) (C := C')).ι

end Realizations

end

end Buffalo.Topos.Envelope
