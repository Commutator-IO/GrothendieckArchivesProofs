/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TheoryMorphisms
import Grothendieck.Attr

/-!
# Buffalo, topos theory: pro-representable functors

A functor `F : E ⥤ Set` is pro-representable by a pro-object with small indexing if it is a small
filtered colimit of functors `Hom(X, -)`. On an accessible category with finite limits, these are
the left exact accessible functors; if `E` has small limits, such a functor is representable if and
only if it commutes with them. Without smallness, a functor commuting with finite limits is always
the filtered colimit of the `Hom(X, -)` over its category of elements. Entries 4gynb9uTEE4-4326,
-4391 and -8339 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Elements

variable {E : Type u₁} [Category.{v} E] (F : E ⥤ Type v)

/-- The functors `Hom(X, -)`, indexed by the opposite of the category of elements `(X, x)` of `F`,
with their canonical transformations to `F`. -/
@[simps]
def elementsCocone : Cocone ((Functor.Elements.π F).op ⋙ coyoneda) where
  pt := F
  ι := { app := fun X => coyonedaEquiv.symm X.unop.val
         naturality := fun X Y f => by
          ext Z g
          have h := f.unop.map_val
          change F.map (f.unop.hom ≫ g) Y.unop.val = F.map g X.unop.val
          rw [← h, F.map_comp]
          rfl }

/-- `F` is the colimit of the `Hom(X, -)` over its elements. -/
def isColimitElementsCocone : IsColimit (elementsCocone F) where
  desc s :=
    { app := fun Y => ↾fun (y : F.obj Y) => (s.ι.app (op (F.elementsMk Y y))).app Y (𝟙 Y)
      naturality := fun Y Y' f => by
        ext y
        let φ : F.elementsMk Y y ⟶ F.elementsMk Y' (F.map f y) := ⟨f, rfl⟩
        have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w φ.op) Y') (𝟙 Y')
        have h₂ := ConcreteCategory.congr_hom ((s.ι.app (op (F.elementsMk Y y))).naturality f) (𝟙 Y)
        refine h₁.symm.trans (Eq.trans ?_ h₂)
        change (s.ι.app (op (F.elementsMk Y y))).app Y' (f ≫ 𝟙 Y') =
          (s.ι.app (op (F.elementsMk Y y))).app Y' (𝟙 Y ≫ f)
        exact congrArg _ ((Category.comp_id f).trans (Category.id_comp f).symm) }
  fac s X := by
    ext Y g
    obtain ⟨⟨x⟩⟩ := X
    rename_i X
    let φ : F.elementsMk X x ⟶ F.elementsMk Y (F.map g x) := ⟨g, rfl⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w φ.op) Y) (𝟙 Y)
    refine h₁.symm.trans ?_
    change (s.ι.app (op (F.elementsMk X x))).app Y (g ≫ 𝟙 Y) =
      (s.ι.app (op (F.elementsMk X x))).app Y g
    exact congrArg _ (Category.comp_id g)
  uniq s m hm := by
    refine NatTrans.ext (funext fun Y => ?_)
    ext (y : F.obj Y)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hm (op (F.elementsMk Y y))) Y) (𝟙 Y)
    refine Eq.trans ?_ h
    change m.app Y y = m.app Y (F.map (𝟙 Y) y)
    rw [F.map_id]
    rfl

theorem elements_isCofiltered [HasFiniteLimits E] [PreservesFiniteLimits F] :
    IsCofiltered F.Elements := by
  have : HasFiniteLimits F.Elements := ⟨fun _ _ _ => inferInstance⟩
  exact IsCofiltered.of_hasFiniteLimits _

/-- 4gynb9uTEE4-8339 (2:18:59) [prop] On a category with small limits, a functor to `Set` that
commutes with these limits is pro-representable by a projective system, possibly non-small: the
category of the elements `(X, x)` of `F` is cofiltered, and `F` is the colimit of the functors
`Hom(X, -)`, indexed by its opposite. (Finite limits are enough.) -/
@[buffalo "4gynb9uTEE4-8339"]
theorem proRepresentable_large [HasLimitsOfSize.{v, v} E] [PreservesLimitsOfSize.{v, v} F] :
    IsFiltered F.Elementsᵒᵖ ∧ Nonempty (IsColimit (elementsCocone F)) := by
  have : HasFiniteLimits E := hasFiniteLimits_of_hasLimitsOfSize.{v, v} E
  have : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits.{v, v} F
  have := elements_isCofiltered F
  exact ⟨inferInstance, ⟨isColimitElementsCocone F⟩⟩

end Elements

section Small

variable {E : Type u₁} [Category.{u} E]

/-- `F` is pro-representable by a pro-object with small indexing: `F = colim_{j ∈ J} Hom(X_j, -)`
for a small filtered `J` and a functor `X : J ⥤ Eᵒᵖ`. -/
def IsProRepresentable (F : E ⥤ Type u) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (X : J ⥤ Eᵒᵖ)
    (ι : X ⋙ coyoneda ⟶ (Functor.const J).obj F), Nonempty (IsColimit (Cocone.mk F ι))

/-- 4gynb9uTEE4-4391 (1:13:11) [prop] If `E` has small limits, a pro-representable functor
`E ⥤ Set` (with small indexing) is representable if and only if it commutes with these limits. -/
@[buffalo "4gynb9uTEE4-4391"]
theorem IsProRepresentable.isCorepresentable_iff [HasLimitsOfSize.{u, u} E] {F : E ⥤ Type u}
    (hF : IsProRepresentable F) : F.IsCorepresentable ↔ PreservesLimitsOfSize.{u, u} F := by
  constructor
  · intro _
    exact preservesLimits_of_natIso F.coreprW
  · intro _
    obtain ⟨J, _, _, X, ι, ⟨hι⟩⟩ := hF
    let B (j : J) : F.Elements := F.elementsMk (X.obj j).unop ((ι.app j).app _ (𝟙 _))
    have hB (A : F.Elements) : ∃ j, Nonempty (B j ⟶ A) := by
      obtain ⟨j, g, hg⟩ := Types.jointly_surjective _
        (isColimitOfPreserves ((evaluation E (Type u)).obj A.obj) hι) A.val
      refine ⟨j, ⟨⟨g, ?_⟩⟩⟩
      refine Eq.trans ?_ hg
      have h := ConcreteCategory.congr_hom ((ι.app j).naturality g) (𝟙 (X.obj j).unop)
      refine h.symm.trans ?_
      change (ι.app j).app A.obj (𝟙 _ ≫ g) = (ι.app j).app A.obj g
      rw [Category.id_comp]
    have : HasLimitsOfSize.{u, u} F.Elements := ⟨fun _ _ => inferInstance⟩
    obtain ⟨T, hT⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts.{u} hB
    have : HasInitial F.Elements := hasInitial_of_weakly_initial_and_hasWideEqualizers.{u} hT
    exact Functor.Elements.isCorepresentable_of_hasInitial F

/-- A pro-representable functor is left exact ... -/
theorem IsProRepresentable.preservesFiniteLimits {F : E ⥤ Type u} (hF : IsProRepresentable F) :
    PreservesFiniteLimits F := by
  obtain ⟨J, _, _, X, ι, ⟨hι⟩⟩ := hF
  refine ⟨fun K _ _ => ?_⟩
  have : (ObjectProperty.preservesLimitsOfShape K : ObjectProperty (E ⥤ Type u)) F :=
    ObjectProperty.prop_of_isColimit _ hι (fun j =>
      inferInstanceAs (PreservesLimitsOfShape K (coyoneda.obj (X.obj j))))
  exact this

/-- ... and accessible, if `E` is accessible. -/
theorem IsProRepresentable.isAccessible [IsAccessibleCategory.{u} E] {F : E ⥤ Type u}
    (hF : IsProRepresentable F) : F.IsAccessible.{u} := by
  obtain ⟨J, _, _, X, ι, ⟨hι⟩⟩ := hF
  let P : ObjectProperty E := ObjectProperty.ofObj (fun j => (X.obj j).unop)
  obtain ⟨κ, _, h⟩ := P.le_isCardinalPresentable.{u}
  have : F.IsCardinalAccessible κ := ⟨fun K _ _ => by
    have hj (j : J) : PreservesColimitsOfShape K ((X ⋙ coyoneda).obj j) := by
      have : IsCardinalPresentable (X.obj j).unop κ :=
        h _ (ObjectProperty.ofObj_apply (fun j => (X.obj j).unop) j)
      exact preservesColimitsOfShape_of_isCardinalPresentable (X.obj j).unop κ K
    exact (ObjectProperty.preservesColimitsOfShape K).prop_of_isColimit hι hj⟩
  exact Functor.isAccessible_of_isCardinalAccessible F κ

theorem isProRepresentable_of_generator [HasFiniteLimits E] (κ : Cardinal.{u}) [Fact κ.IsRegular]
    {C : Type u} [SmallCategory C] (i : C ⥤ E) [i.Full] [i.Faithful]
    (h : (ObjectProperty.ofObj i.obj).IsCardinalFilteredGenerator κ) (F : E ⥤ Type u)
    [PreservesFiniteLimits F] [F.IsCardinalAccessible κ] : IsProRepresentable F := by
  have := elements_isCofiltered F
  let G : (i ⋙ F).Elements ⥤ F.Elements :=
    { obj := fun X => F.elementsMk (i.obj X.obj) X.val
      map := fun f => ⟨i.map f.hom, f.map_val⟩
      map_id := fun X => Functor.Elements.Hom.ext (i.map_id _)
      map_comp := fun f g => Functor.Elements.Hom.ext (i.map_comp _ _) }
  have : G.Faithful := ⟨fun h =>
    Functor.Elements.Hom.ext (i.map_injective (congrArg Functor.Elements.Hom.hom h))⟩
  have : G.Full := ⟨fun {X Y} f => ⟨⟨i.preimage f.hom, by
    change F.map (i.map (i.preimage f.hom)) X.val = Y.val
    rw [i.map_preimage]
    exact f.map_val⟩, Functor.Elements.Hom.ext (i.map_preimage f.hom)⟩⟩
  have hG (A : F.Elements) : ∃ X, Nonempty (G.obj X ⟶ A) := by
    obtain ⟨J, _, _, ⟨p⟩⟩ := h.exists_colimitsOfShape A.obj
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective _ (isColimitOfPreserves F p.isColimit) A.val
    obtain ⟨c, hc⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj j)
    refine ⟨(i ⋙ F).elementsMk c (F.map (eqToHom hc.symm) x), ⟨⟨eqToHom hc ≫ p.ι.app j, ?_⟩⟩⟩
    refine Eq.trans ?_ hx
    change F.map (eqToHom hc ≫ p.ι.app j) (F.map (eqToHom hc.symm) x) = F.map (p.ι.app j) x
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have := IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful G hG
  have := Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful G hG
  let t := (elementsCocone F).whisker G.op
  exact ⟨(i ⋙ F).Elementsᵒᵖ, inferInstance, inferInstance, G.op ⋙ (Functor.Elements.π F).op,
    t.ι, ⟨(Functor.Final.isColimitWhiskerEquiv G.op _).symm (isColimitElementsCocone F)⟩⟩

/-- 4gynb9uTEE4-4326 (1:12:06) [prop] On an accessible category `E` with finite limits, a functor
`F : E ⥤ Set` is pro-representable by a pro-object with small indexing if and only if it is left
exact and accessible. -/
@[buffalo "4gynb9uTEE4-4326"]
theorem isProRepresentable_iff [IsAccessibleCategory.{u} E] [HasFiniteLimits E]
    (F : E ⥤ Type u) :
    IsProRepresentable F ↔ PreservesFiniteLimits F ∧ F.IsAccessible.{u} := by
  constructor
  · intro h
    exact ⟨h.preservesFiniteLimits, h.isAccessible⟩
  · rintro ⟨_, _⟩
    obtain ⟨κ, _, _, _, _, _⟩ := IsCardinalAccessibleCategory.uniformization F
    exact isProRepresentable_of_generator κ _ (smallPresentableι_generator κ E) F

end Small

end

end Buffalo.Topos.Envelope
