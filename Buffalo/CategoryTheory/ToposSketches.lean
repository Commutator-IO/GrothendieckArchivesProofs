/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FreeFiniteColimits
public import Buffalo.CategoryTheory.ToposLocalization
import Grothendieck.Attr

/-!
# Buffalo, topos theory: structures defined by finite limits and arbitrary colimits

A kind of structure defined by finite limits and arbitrary colimits is given by a small category
`J` of objects and arrows, with a family of finite cones and a family of small cocones in `J`: a
structure of this kind in a topos `E` is a functor `J ⥤ E` which sends the given cones to limit
cones and the given cocones to colimit cocones. This way of giving the data is ours (it is a mixed
sketch, with finite cones). Every such kind of structure has a classifying topos.

## Main results

* `diagramsClassified`: the functors out of a small category are classified by a topos;
* `Sketch.classified`: the classifying topos of a kind of structure, and `Sketch.universalModel`;
* `finiteProductsClassified`: the functors commuting with finite products.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w' v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

variable (J : Type v) [SmallCategory J] {E : Type w} [Category.{v} E]

/-! ## The functors out of a small category -/

/-- The topos which classifies the functors out of `J`: the sheaves for the trivial topology, that
is the presheaves, on the envelope of `J` for the finite limits. -/
abbrev DiagramTopos := Sheaf (⊥ : GrothendieckTopology (LexEnvelope J)) (Type v)

/-- The universal functor out of `J`. -/
noncomputable def universalDiagram : J ⥤ DiagramTopos J := LexEnvelope.incl J ⋙ genObj ⊥

lemma lexCont_bot {C : Type v} [SmallCategory C] [HasFiniteLimits C] :
    LexCont (⊥ : GrothendieckTopology C) E = fun F => PreservesFiniteLimits F := by
  funext F
  refine propext ⟨fun h => h.1, fun h => ⟨h, fun X S hS Z g h H => ?_⟩⟩
  obtain rfl : S = ⊤ := (GrothendieckTopology.bot_covering).1 hS
  simpa using H (𝟙 X) trivial

lemma hasLimits_of_isGiraudTopos (hE : IsGiraudTopos E) : HasLimitsOfSize.{v, v} E := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
  exact Adjunction.has_limits_of_equivalence e.functor

/-- For every small category `J`, the functors `J ⥤ E` with values in a topos are classified by a
topos. -/
noncomputable def diagramsClassified (hE : IsGiraudTopos E) :
    InvIm (DiagramTopos J) E ≌ (J ⥤ E) :=
  have := hasLimits_of_isGiraudTopos hE
  (sheafClassifies ⊥ hE).trans ((ObjectProperty.fullSubcategoryCongr lexCont_bot).trans
    (LexEnvelope.restrictEquiv J E))

/-- The functor attached to an inverse image is the image of the universal one. -/
theorem diagramsClassified_obj (hE : IsGiraudTopos E) (G : InvIm (DiagramTopos J) E) :
    (diagramsClassified J hE).functor.obj G = universalDiagram J ⋙ G.obj := rfl

/-! ## Kinds of structures -/

/-- A kind of structure defined by finite limits and arbitrary colimits, on the objects and arrows
of a small category `J`: a family of finite cones and a family of small cocones. -/
structure Sketch : Type (max (w' + 1) (v + 1)) where
  /-- The indices of the cones. -/
  Lim : Type w'
  /-- The shapes of the cones. -/
  limShape : Lim → Type
  /-- The arrows of the shapes of the cones. -/
  limCat : ∀ i, SmallCategory (limShape i)
  /-- The shapes of the cones are finite. -/
  limFin : ∀ i, FinCategory (limShape i)
  /-- The diagrams of the cones. -/
  limDiag : ∀ i, limShape i ⥤ J
  /-- The cones. -/
  limCone : ∀ i, Cone (limDiag i)
  /-- The indices of the cocones. -/
  Col : Type w'
  /-- The shapes of the cocones. -/
  colShape : Col → Type v
  /-- The arrows of the shapes of the cocones. -/
  colCat : ∀ i, SmallCategory (colShape i)
  /-- The diagrams of the cocones. -/
  colDiag : ∀ i, colShape i ⥤ J
  /-- The cocones. -/
  colCocone : ∀ i, Cocone (colDiag i)

namespace Sketch

attribute [instance] limCat limFin colCat

variable {J} (S : Sketch.{w', v} J)

/-- The structures of the given kind in `E`: the functors which send the given cones to limit cones
and the given cocones to colimit cocones. -/
def IsModel {E : Type*} [Category* E] : ObjectProperty (J ⥤ E) := fun F =>
  (∀ i, Nonempty (IsLimit (F.mapCone (S.limCone i)))) ∧
    ∀ i, Nonempty (IsColimit (F.mapCocone (S.colCocone i)))

/-- The arrow which compares the image of a cone in the universal functor with the limit. -/
noncomputable def limArrow (i : S.Lim) : (universalDiagram J).obj (S.limCone i).pt ⟶
    limit (S.limDiag i ⋙ universalDiagram J) :=
  limit.lift _ ((universalDiagram J).mapCone (S.limCone i))

/-- The arrow which compares the image of a cocone in the universal functor with the colimit. -/
noncomputable def colArrow (i : S.Col) : colimit (S.colDiag i ⋙ universalDiagram J) ⟶
    (universalDiagram J).obj (S.colCocone i).pt :=
  colimit.desc _ ((universalDiagram J).mapCocone (S.colCocone i))

/-- The arrows to be inverted. -/
inductive Arr : MorphismProperty (DiagramTopos J)
  | lim (i : S.Lim) : Arr (S.limArrow i)
  | col (i : S.Col) : Arr (S.colArrow i)

/-- The classifying topos of a kind of structure defined by finite limits and arbitrary
colimits. -/
abbrev Classifying := Sheaf (locTopology ⊥ S.Arr) (Type v)

lemma isModel_iff (G : InvIm (DiagramTopos J) E) :
    S.IsModel (universalDiagram J ⋙ G.obj) ↔ InvImInverting ⊥ S.Arr E G := by
  have := G.property.1
  have := G.property.2
  have : PreservesColimitsOfSize.{v, v} G.obj :=
    (Adjunction.ofIsLeftAdjoint G.obj).leftAdjoint_preservesColimits
  have h1 (i : S.Lim) : Nonempty (IsLimit ((universalDiagram J ⋙ G.obj).mapCone (S.limCone i))) ↔
      IsIso (G.obj.map (S.limArrow i)) := by
    have hl := isLimitOfPreserves G.obj (limit.isLimit (S.limDiag i ⋙ universalDiagram J))
    have h2 : hl.lift ((universalDiagram J ⋙ G.obj).mapCone (S.limCone i)) =
        G.obj.map (S.limArrow i) := hl.hom_ext fun j =>
      (hl.fac ((universalDiagram J ⋙ G.obj).mapCone (S.limCone i)) j).trans
        ((congrArg G.obj.map
          (limit.lift_π ((universalDiagram J).mapCone (S.limCone i)) j)).symm.trans
          (G.obj.map_comp _ _))
    rw [← h2]
    exact hl.nonempty_isLimit_iff_isIso_lift
  have h3 (i : S.Col) :
      Nonempty (IsColimit ((universalDiagram J ⋙ G.obj).mapCocone (S.colCocone i))) ↔
      IsIso (G.obj.map (S.colArrow i)) := by
    have hl := isColimitOfPreserves G.obj (colimit.isColimit (S.colDiag i ⋙ universalDiagram J))
    have h2 : hl.desc ((universalDiagram J ⋙ G.obj).mapCocone (S.colCocone i)) =
        G.obj.map (S.colArrow i) := hl.hom_ext fun j =>
      (hl.fac ((universalDiagram J ⋙ G.obj).mapCocone (S.colCocone i)) j).trans
        ((congrArg G.obj.map
          (colimit.ι_desc ((universalDiagram J).mapCocone (S.colCocone i)) j)).symm.trans
          (G.obj.map_comp _ _))
    rw [← h2]
    exact hl.nonempty_isColimit_iff_isIso_desc
  constructor
  · rintro ⟨h4, h5⟩ _ _ _ (i | i)
    · exact (h1 i).1 (h4 i)
    · exact (h3 i).1 (h5 i)
  · exact fun h => ⟨fun i => (h1 i).2 (h _ (.lim i)), fun i => (h3 i).2 (h _ (.col i))⟩

instance : (S.IsModel (E := E)).IsClosedUnderIsomorphisms where
  of_iso {F F'} e h := by
    refine ⟨fun i => (h.1 i).map fun h => ?_, fun i => (h.2 i).map fun h => ?_⟩
    · exact IsLimit.mapConeEquiv e h
    · exact IsColimit.mapCoconeEquiv e h

/-- URU5jgTvjhU-22292 (6:11:32) [prop] Every kind of structure defined by finite limits and
arbitrary colimits has a classifying topos: for every topos `E`, the structures of this kind in `E`
correspond to the inverse images of the morphisms of topoi from `E` to the classifying topos. -/
@[buffalo "URU5jgTvjhU-22292"]
noncomputable def classified (hE : IsGiraudTopos E) :
    InvIm S.Classifying E ≌ (S.IsModel (E := E)).FullSubcategory :=
  (localizationEquiv ⊥ S.Arr hE).trans
    ((diagramsClassified J hE).congrFullSubcategory (funext fun G => propext (S.isModel_iff G)))

/-- The universal functor with values in the classifying topos. -/
noncomputable def universalModel : J ⥤ S.Classifying :=
  universalDiagram J ⋙ locFunctor ⊥ S.Arr

/-- URU5jgTvjhU-22292 (6:11:32) [prop], the universal model: the structure which corresponds to an
inverse image is the image of the universal one. -/
@[buffalo "URU5jgTvjhU-22292"]
theorem classified_obj (hE : IsGiraudTopos E) (G : InvIm S.Classifying E) :
    ((S.classified hE).functor.obj G).obj = S.universalModel ⋙ G.obj := rfl

/-- URU5jgTvjhU-22292 (6:11:32) [prop], the universal model is a structure of the given kind. -/
@[buffalo "URU5jgTvjhU-22292"]
theorem universalModel_isModel : S.IsModel S.universalModel := by
  have h := ((S.classified (sheaf_isGiraudTopos _)).functor.obj
    (⟨𝟭 S.Classifying, inferInstance, inferInstance⟩ :
      InvIm S.Classifying S.Classifying)).property
  exact ObjectProperty.prop_of_iso _ (Functor.rightUnitor _) h

end Sketch

/-! ## The functors commuting with finite products -/

section Products

variable [HasFiniteProducts J]

/-- The kind of structure given by the finite products of `J`. -/
noncomputable def productSketch : Sketch.{v, v} J where
  Lim := Σ n : ℕ, Fin n → J
  limShape i := Discrete (Fin i.1)
  limCat _ := inferInstance
  limFin _ := inferInstance
  limDiag i := Discrete.functor i.2
  limCone i := limit.cone (Discrete.functor i.2)
  Col := PEmpty
  colShape _ := Discrete PEmpty
  colCat _ := inferInstance
  colDiag i := i.elim
  colCocone i := i.elim

lemma productSketch_isModel_iff {E : Type*} [Category* E] (F : J ⥤ E) :
    (productSketch J).IsModel F ↔ PreservesFiniteProducts F := by
  constructor
  · intro h
    refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
    have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) F :=
      preservesLimit_of_preserves_limit_cone (limit.isLimit _) (h.1 ⟨n, fun i => K.obj ⟨i⟩⟩).some
    exact preservesLimit_of_iso_diagram F (Discrete.natIsoFunctor (F := K)).symm
  · intro h
    refine ⟨fun i => ?_, fun i => i.elim⟩
    have hl : IsLimit (F.mapCone (limit.cone (Discrete.functor i.2))) :=
      isLimitOfPreserves F (limit.isLimit (Discrete.functor i.2))
    exact ⟨hl⟩

/-- ORG14LNb5gE-7398 (2:03:18) [prop] For a small category `J` with finite products, the functors
`J ⥤ E` commuting with finite products are classified by a topos. -/
@[buffalo "ORG14LNb5gE-7398"]
noncomputable def finiteProductsClassified (hE : IsGiraudTopos E) :
    InvIm (productSketch J).Classifying E ≌
      ObjectProperty.FullSubcategory fun F : J ⥤ E => PreservesFiniteProducts F :=
  ((productSketch J).classified hE).trans (ObjectProperty.fullSubcategoryCongr
    (funext fun F : J ⥤ E => propext (productSketch_isModel_iff J F)))

end Products

end Buffalo.Topos.Classify
