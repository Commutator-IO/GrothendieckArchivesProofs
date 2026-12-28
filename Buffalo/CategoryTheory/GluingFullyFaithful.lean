/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ContinuousModels
public import Buffalo.CategoryTheory.EnvelopeChange
public import Buffalo.CategoryTheory.UniversalModelAllHoms
import Grothendieck.Attr

/-!
# Gluing along the presheaves: the comparison of two universal models is fully faithful

Let `D` be a class of limits and colimits, with shapes in `Type w`, and let `D₀ ⊆ D` be a small
subclass. Let `j : A ⥤ E` be the initial model, for `D₀`, of a family of conditions on a small
category `A`, and let `i : A ⥤ C` have the universal property of the same model, for `D`. We prove
that every `D₀`-functor `t : E ⥤ C` which extends `i` is fully faithful (`full_faithful_of_lift`).

## The proof

Let `L` be the category of the presheaves on `E` which send the `D₀`-colimits of `E` to limits. It
has all limits and colimits, and `E ⥤ L` is a fully faithful `D₀`-functor. The category `G` of the
triples `(P, X, P ⟶ Hom(t -, X))`, with `P` in `L` and `X` in `C`, is in `Cat_D`
(`GluedCat`), and `x ↦ (Hom(-, x), t x, t)` is a `D₀`-functor `E ⥤ G` (`glue`). By the universal
property of `C`, it extends to a `D`-functor `C ⥤ G`, whose composite with the projection to `C` is
isomorphic to the identity. The image of an arrow `t x ⟶ t x'` by this functor contains an arrow
`Hom(-, x) ⟶ Hom(-, x')` of `L`, that is, an arrow `x ⟶ x'`.

This is a gluing argument of the kind used by P. Freyd and by Y. Lafont for free categories.

## Universes

The shapes, `A` and `E` are in `Type w`. The sets of arrows of `C`, and the values of the
presheaves, are in `Type (w + 1)`: the theorem is used with a class `D` which is large for `w`, and
small for `w + 1`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t u ℓ v₁ u₁ v₂ u₂

open CategoryTheory Limits Functor Opposite
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, w + 1}}

section Target

variable {E : Type w} [SmallCategory E]

variable (D) in
/-- The colimit shapes of `D`, in the next universe. -/
def bigShape (k : D.ColimIndex) : Type (w + 1) := AsSmall.{w + 1} (D.colimShape k)

instance (k : D.ColimIndex) : SmallCategory (bigShape D k) :=
  inferInstanceAs (SmallCategory (AsSmall.{w + 1} (D.colimShape k)))

variable (D) in
/-- The shapes in the two universes are equivalent. -/
def bigShapeEquiv (k : D.ColimIndex) : D.colimShape k ≌ bigShape D k :=
  (AsSmall.equiv : D.colimShape k ≌ AsSmall.{w + 1, w, w} (D.colimShape k))

variable (E) in
/-- The equivalence between `E` and its copy in the next universe. -/
abbrev bigDown : AsSmall.{w + 1, w, w} E ⥤ E := AsSmall.down

/-- An object of `E`, in the next universe. -/
abbrev bigObj (x : E) : AsSmall.{w + 1, w, w} E := (AsSmall.up : E ⥤ AsSmall.{w + 1, w, w} E).obj x

variable (D E) in
/-- The presheaves on `E`, with values in `Type (w + 1)`, which send the `D`-colimits to limits. -/
abbrev LexPresheaves : Type (w + 2) := Models (AsSmall.{w + 1} E) (bigShape D)

variable (D E) in
/-- The functor `x ↦ Hom(-, x)`. -/
def lexYoneda : E ⥤ LexPresheaves D E :=
  AsSmall.equiv.functor ⋙ toModels (C := AsSmall.{w + 1} E) (bigShape D)

instance : (lexYoneda D E).Full := by
  have : (toModels (C := AsSmall.{w + 1} E) (bigShape D)).Full :=
    inferInstanceAs ((modelProperty (bigShape D)).lift yoneda _).Full
  exact inferInstanceAs (AsSmall.equiv.functor ⋙ toModels _).Full

instance : (lexYoneda D E).Faithful := by
  have : (toModels (C := AsSmall.{w + 1} E) (bigShape D)).Faithful :=
    inferInstanceAs ((modelProperty (bigShape D)).lift yoneda _).Faithful
  exact inferInstanceAs (AsSmall.equiv.functor ⋙ toModels _).Faithful

theorem isDFunctor_lexYoneda : IsDFunctor D (lexYoneda D E) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have : PreservesLimitsOfShape (D.limShape k)
        (toModels (C := AsSmall.{w + 1} E) (bigShape D)) := by
      have : PreservesLimitsOfShape (D.limShape k) (toModels (C := AsSmall.{w + 1} E)
          (bigShape D) ⋙ (modelProperty (bigShape D)).ι) :=
        inferInstanceAs (PreservesLimitsOfShape _ yoneda)
      exact preservesLimitsOfShape_of_reflects_of_preserves _ (modelProperty (bigShape D)).ι
    exact inferInstanceAs (PreservesLimitsOfShape _ (AsSmall.equiv.functor ⋙ toModels _))
  · have : PreservesColimitsOfShape (D.colimShape k)
        (toModels (C := AsSmall.{w + 1} E) (bigShape D)) :=
      preservesColimitsOfShape_of_equiv (bigShapeEquiv D k).symm _
    exact inferInstanceAs (PreservesColimitsOfShape _ (AsSmall.equiv.functor ⋙ toModels _))

variable {C : Type u} [Category.{w + 1} C] (t : E ⥤ C)

theorem modelProperty_restrictedYoneda (ht : IsDFunctor D t) (X : C) :
    modelProperty (bigShape D)
      ((Presheaf.restrictedYoneda (bigDown E ⋙ t)).obj X) := fun k => by
  have := ht.2 k
  have : PreservesColimitsOfShape (bigShape D k) t :=
    preservesColimitsOfShape_of_equiv (bigShapeEquiv D k) t
  have : PreservesColimitsOfShape (bigShape D k) (bigDown E) :=
    inferInstanceAs (PreservesColimitsOfShape _ AsSmall.equiv.inverse)
  exact (preservesColimitsOfShape_iff_restrictedYoneda _ (bigDown E ⋙ t)).1 inferInstance X

/-- The functor `X ↦ Hom(t -, X)`. -/
def nerve (ht : IsDFunctor D t) : C ⥤ LexPresheaves D E :=
  (modelProperty (bigShape D)).lift
    (Presheaf.restrictedYoneda (bigDown E ⋙ t))
    (modelProperty_restrictedYoneda t ht)

theorem preservesLimitsOfShape_nerve (ht : IsDFunctor D t) (J : Type w) [SmallCategory J] :
    PreservesLimitsOfShape J (nerve t ht) := by
  have : PreservesLimitsOfShape J (nerve t ht ⋙ (modelProperty (bigShape D)).ι) := by
    have : PreservesLimitsOfShape J
        (Presheaf.restrictedYoneda (bigDown E ⋙ t)) := by
      refine preservesLimitsOfShape_of_evaluation _ _ fun x => ?_
      exact inferInstanceAs (PreservesLimitsOfShape J
        (coyoneda.obj (op ((bigDown E ⋙ t).obj x.unop))))
    exact this
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (modelProperty (bigShape D)).ι

/-- The glued category: the triples `(P, X, P ⟶ Hom(t -, X))`. -/
abbrev GluedCat (ht : IsDFunctor D t) := Comma (𝟭 (LexPresheaves D E)) (nerve t ht)

/-- The functor `x ↦ (Hom(-, x), t x, t)`. -/
def glue (ht : IsDFunctor D t) : E ⥤ GluedCat t ht where
  obj x :=
    { left := (lexYoneda D E).obj x
      right := t.obj x
      hom := ObjectProperty.homMk (yonedaMap (bigDown E ⋙ t) (bigObj x)) }
  map f :=
    { left := (lexYoneda D E).map f
      right := t.map f
      w := by
        apply ObjectProperty.hom_ext
        ext y g
        exact t.map_comp g.down f }
  map_id x := Comma.hom_ext _ _ ((lexYoneda D E).map_id x) (t.map_id x)
  map_comp f g := Comma.hom_ext _ _ ((lexYoneda D E).map_comp f g) (t.map_comp f g)

/-- An arrow of the glued category between the images of `x` and `x'` comes from an arrow
`x ⟶ x'`. -/
theorem exists_map_eq_right (ht : IsDFunctor D t) {x x' : E}
    (m : (glue t ht).obj x ⟶ (glue t ht).obj x') :
    ∃ f : x ⟶ x', t.map f = (m.right : t.obj x ⟶ t.obj x') := by
  obtain ⟨f, hf⟩ := (lexYoneda D E).map_surjective
    (m.left : (lexYoneda D E).obj x ⟶ (lexYoneda D E).obj x')
  refine ⟨f, ?_⟩
  have h := NatTrans.congr_app (congrArg InducedCategory.Hom.hom m.w) (op (bigObj x))
  rw [← hf] at h
  have h' := ConcreteCategory.congr_hom h (𝟙 (bigObj x))
  have h₂ : t.map (𝟙 x ≫ f) = t.map (𝟙 x) ≫ (m.right : t.obj x ⟶ t.obj x') := h'
  rwa [Category.id_comp, t.map_id, Category.id_comp] at h₂

theorem glue_map_injective (ht : IsDFunctor D t) {x x' : E} {f f' : x ⟶ x'}
    (h : (glue t ht).map f = (glue t ht).map f') : f = f' :=
  (lexYoneda D E).map_injective (congrArg CommaMorphism.left h)

theorem hasDLimits_lexPresheaves (D' : ShapeClass.{w, w + 1}) :
    HasDLimits D' (LexPresheaves D E) where
  hasLimitsOfShape _ :=
    let _ : Reflective (modelProperty (C := AsSmall.{w + 1} E) (bigShape D)).ι :=
      { L := _, adj := Adjunction.ofIsRightAdjoint _ }
    hasLimitsOfShape_of_reflective (modelProperty (bigShape D)).ι
  hasColimitsOfShape _ :=
    have : HasColimitsOfSize.{w, w} (LexPresheaves D E) :=
      hasColimitsOfSizeShrink.{w, w, w + 1, w + 1} _
    inferInstance

theorem hasDLimits_gluedCat (ht : IsDFunctor D t) (D' : ShapeClass.{w, w + 1})
    [HasDLimits D' C] : HasDLimits D' (GluedCat t ht) :=
  have := hasDLimits_lexPresheaves (D := D) (E := E) D'
  hasDLimits_comma D' (fun _ => inferInstance) fun _ => preservesLimitsOfShape_nerve t ht _

theorem isDFunctor_gluedCat_snd (ht : IsDFunctor D t) (D' : ShapeClass.{w, w + 1})
    [HasDLimits D' C] : IsDFunctor D' (Comma.snd (𝟭 (LexPresheaves D E)) (nerve t ht)) :=
  have := hasDLimits_lexPresheaves (D := D) (E := E) D'
  isDFunctor_comma_snd D' (fun _ => inferInstance) fun _ => preservesLimitsOfShape_nerve t ht _

theorem isDFunctor_glue (ht : IsDFunctor D t) : IsDFunctor D (glue t ht) :=
  isDFunctor_of_comma D (fun _ => inferInstance) (fun _ => preservesLimitsOfShape_nerve t ht _)
    (isDFunctor_lexYoneda (D := D) (E := E)) ht

end Target

/-! ## Subclasses -/

section Subclass

/-- The subclass of `D` given by a set of limit shapes and a set of colimit shapes. -/
abbrev ShapeClass.subset (D : ShapeClass.{w, t}) (a : Set D.LimIndex) (b : Set D.ColimIndex) :
    ShapeClass.{w, t} :=
  D.sub (Subtype.val : a → D.LimIndex) (Subtype.val : b → D.ColimIndex)

variable {D : ShapeClass.{w, t}} {a : Set D.LimIndex} {b : Set D.ColimIndex}

theorem IsDFunctor.subset {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {F : X ⥤ Y} (hF : IsDFunctor D F) : IsDFunctor (D.subset a b) F :=
  ⟨fun k => hF.1 k.val, fun k => hF.2 k.val⟩

theorem HasDLimits.subset {X : Type u₁} [Category.{v₁} X] (h : HasDLimits D X) :
    HasDLimits (D.subset a b) X :=
  ⟨fun k => h.hasLimitsOfShape k.val, fun k => h.hasColimitsOfShape k.val⟩

end Subclass

/-! ## The comparison is fully faithful -/

section Comparison

variable {a : Set D.LimIndex} {b : Set D.ColimIndex} {A : Type w} [SmallCategory A]
  {S : Spec.{w, w + 1, w, w, ℓ} (D.subset a b) A} {E : Type w} [SmallCategory E]
  {e : Choice (D.subset a b) E} {j : A ⥤ E} {C : Type (w + 1)} [Category.{w + 1} C] {i : A ⥤ C}

/-- **The comparison of two universal models is fully faithful.** Let `D₀ = D.subset a b` be a small
subclass of `D` and let `j : A ⥤ E` be the initial model of `S` for `D₀`. Let `i : A ⥤ C` be a
functor to a category of `Cat_D` such that the models of `S` extend to `D`-functors on `C` and the
transformations between two `D`-functors `C ⥤ C` are determined on `A`. Then every `D₀`-functor
`t : E ⥤ C` which extends `i` is fully faithful. -/
theorem full_faithful_of_lift [hC : HasDLimits D C] (hD : (D.subset a b).IsSmall)
    (h : IsInitialModel S e j)
    (hi : ∀ (X : Type (w + 2)) [Category.{w + 1} X] [HasDLimits D X] (G : A ⥤ X), S.IsModel G →
      ∃ r : C ⥤ X, IsDFunctor D r ∧ Nonempty (i ⋙ r ≅ G))
    (hb : ∀ r r' : C ⥤ C, IsDFunctor D r → IsDFunctor D r' →
      Function.Bijective (fun τ : r ⟶ r' => whiskerLeft i τ))
    {t : E ⥤ C} (ht : IsDFunctor (D.subset a b) t) (c : j ⋙ t ≅ i) : t.Full ∧ t.Faithful := by
  have := hC.subset (a := a) (b := b)
  have hG := hasDLimits_gluedCat t ht D
  have hG₀ := hG.subset (a := a) (b := b)
  have hsnd := isDFunctor_gluedCat_snd t ht D
  have hglue := isDFunctor_glue t ht
  obtain ⟨Φ, hΦ, ⟨σ₀⟩⟩ := hi (GluedCat t ht) (j ⋙ glue t ht) (h.isModel.comp hglue)
  let q := Comma.snd (𝟭 (LexPresheaves (D.subset a b) E)) (nerve t ht)
  obtain ⟨β, hβ⟩ := (h.isUniversalFor hD (GluedCat t ht)).exists_iso
    (r := t ⋙ Φ) (r' := glue t ht) (ht.comp _ hΦ.subset) hglue (isoWhiskerRight c Φ ≪≫ σ₀)
  have hid : IsDFunctor D (𝟭 C) := ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  obtain ⟨s, hs⟩ := (hb (Φ ⋙ q) (𝟭 C) (hΦ.comp _ hsnd) hid).2
    ((whiskerRight σ₀.hom q ≫ c.hom : i ⋙ Φ ⋙ q ⟶ i))
  have key : whiskerRight β.hom q = (whiskerLeft t s : t ⋙ Φ ⋙ q ⟶ t) := by
    refine ((h.isUniversalFor hD C).bijective (t ⋙ Φ ⋙ q) t
      (ht.comp _ (hΦ.comp _ hsnd).subset) ht).1 (NatTrans.ext (funext fun x => ?_))
    have h₁ : β.hom.app (j.obj x) = Φ.map (c.hom.app x) ≫ σ₀.hom.app x := NatTrans.congr_app hβ x
    have h₂ : s.app (i.obj x) = q.map (σ₀.hom.app x) ≫ c.hom.app x := NatTrans.congr_app hs x
    change q.map (β.hom.app (j.obj x)) = s.app (t.obj (j.obj x))
    rw [← cancel_mono (c.hom.app x), h₁, q.map_comp, Category.assoc, ← h₂]
    exact s.naturality (c.hom.app x)
  have hnat {x x' : E} (f : t.obj x ⟶ t.obj x') :
      q.map (β.inv.app x ≫ Φ.map f ≫ β.hom.app x') = f := by
    have k₁ : q.map (β.hom.app x) = s.app (t.obj x) := NatTrans.congr_app key x
    have k₂ : q.map (β.hom.app x') = s.app (t.obj x') := NatTrans.congr_app key x'
    have k₃ : q.map (Φ.map f) ≫ s.app (t.obj x') = s.app (t.obj x) ≫ f := s.naturality f
    rw [q.map_comp, q.map_comp, k₂, k₃, ← k₁, ← Category.assoc, ← q.map_comp,
      Iso.inv_hom_id_app, q.map_id]
    exact Category.id_comp f
  refine ⟨⟨fun {x x'} f => ?_⟩, ⟨fun {x x'} f f' hf => ?_⟩⟩
  · obtain ⟨g, hg⟩ := exists_map_eq_right t ht (β.inv.app x ≫ Φ.map f ≫ β.hom.app x')
    exact ⟨g, hg.trans (hnat f)⟩
  · apply glue_map_injective t ht
    have n₁ := β.hom.naturality f
    have n₂ := β.hom.naturality f'
    rw [← cancel_epi (β.hom.app x), ← n₁, ← n₂]
    exact congrArg (· ≫ β.hom.app x') (congrArg Φ.map hf)

end Comparison

end

end Buffalo.RelativeLimits
