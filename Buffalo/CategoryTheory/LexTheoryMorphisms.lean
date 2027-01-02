/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ContinuousModels
import Grothendieck.Attr

/-!
# Buffalo, topos theory: morphisms of theories defined by finite limits

Let `T`, `T'` be the theories represented by the small categories with finite limits `R`, `R'`, and
let `C = Rᵒᵖ`, `C' = R'ᵒᵖ`, so that `S = Ind(C)`, `S' = Ind(C')` are the categories of set-valued
realizations. A morphism `T ⟶ T'` is a left exact functor `R' ⥤ R`, that is, a right exact functor
`C' ⥤ C`. We prove that these functors correspond to the functors `S' ⥤ S` commuting with small
colimits and preserving finitely presented objects. Entry 4gynb9uTEE4-23211 of
`docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:26:51
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- If restriction along `i` is an equivalence between the classes `Q` and `R`, it is one between
corresponding subclasses. -/
theorem restrict_subclass_isEquivalence {C : Type u₁} [Category.{v₁} C] {E : Type u₂}
    [Category.{v₂} E] {F : Type u₃} [Category.{v₃} F] (i : C ⥤ E) {Q Q' : ObjectProperty (E ⥤ F)}
    {R R' : ObjectProperty (C ⥤ F)} (h : ∀ G, Q G → R (i ⋙ G))
    [he : (restrict i Q R h).IsEquivalence] (hQ : Q' ≤ Q) (hR : R' ≤ R)
    [R'.IsClosedUnderIsomorphisms] (h' : ∀ G, Q G → (Q' G ↔ R' (i ⋙ G))) :
    (restrict i Q' R' (fun G hG => (h' G (hQ _ hG)).1 hG)).IsEquivalence where
  faithful := ⟨fun {G H f g} hfg => by
    have := (restrict i Q R h).map_injective (X := ⟨G.obj, hQ _ G.property⟩)
      (Y := ⟨H.obj, hQ _ H.property⟩) (a₁ := ObjectProperty.homMk f.hom)
      (a₂ := ObjectProperty.homMk g.hom)
      (ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) hfg))
    exact ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) this)⟩
  full := ⟨fun {G H} f => by
    let G' : Q.FullSubcategory := ⟨G.obj, hQ _ G.property⟩
    let H' : Q.FullSubcategory := ⟨H.obj, hQ _ H.property⟩
    let f' : (restrict i Q R h).obj G' ⟶ (restrict i Q R h).obj H' := ObjectProperty.homMk f.hom
    obtain ⟨g, hg⟩ := (restrict i Q R h).map_surjective f'
    exact ⟨ObjectProperty.homMk g.hom,
      ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) hg)⟩⟩
  essSurj := ⟨fun A => by
    let G := (restrict i Q R h).objPreimage ⟨A.obj, hR _ A.property⟩
    let e : i ⋙ G.obj ≅ A.obj :=
      (ObjectProperty.ι _).mapIso ((restrict i Q R h).objObjPreimageIso ⟨A.obj, hR _ A.property⟩)
    exact ⟨⟨G.obj, (h' _ G.property).2 (R'.prop_of_iso e.symm A.property)⟩,
      ⟨ObjectProperty.isoMk _ e⟩⟩⟩

section Lex

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (C C' : Type u) [SmallCategory C] [SmallCategory C'] [HasFiniteColimits C]
  [HasFiniteColimits C']

/-- `Ind(C)`. -/
abbrev Ind₀ := IndCard Cardinal.aleph0.{u} C

/-- The finitely presented objects of `Ind(C)`. -/
abbrev isFP : ObjectProperty (Ind₀ C) := isCardinalPresentable (Ind₀ C) Cardinal.aleph0.{u}

/-- The functors `Ind(C') ⥤ Ind(C)` commuting with small colimits and preserving finitely presented
objects. -/
def CocontinuousFP : ObjectProperty (Ind₀ C' ⥤ Ind₀ C) := fun G =>
  PreservesColimitsOfSize.{u, u} G ∧ ∀ X, isFP C' X → isFP C (G.obj X)

/-- The right exact functors `C' ⥤ Ind(C)` with finitely presented values. -/
def RexFP : ObjectProperty (C' ⥤ Ind₀ C) := fun A =>
  PreservesFiniteColimits A ∧ ∀ X, isFP C (A.obj X)

/-- The right exact functors `C' ⥤ C`, that is, the morphisms between the theories represented by
`Cᵒᵖ` and `C'ᵒᵖ`. -/
def Rex : ObjectProperty (C' ⥤ C) := fun A => PreservesFiniteColimits A

instance : (RexFP C C').IsClosedUnderIsomorphisms where
  of_iso e h := by
    have := h.1
    exact ⟨preservesFiniteColimits_of_natIso e, fun X => (isFP C).prop_of_iso (e.app X) (h.2 X)⟩

/-- `C ⥤ Ind(C)` is right exact. -/
theorem toInd_preservesFiniteColimits :
    PreservesFiniteColimits (toIndCard Cardinal.aleph0.{u} C) := by
  have := ind_hasColimits C
  obtain ⟨h, _⟩ := ind_cocontinuous_universal C (Ind₀ C)
  have : PreservesFiniteColimits (toIndCard Cardinal.aleph0.{u} C ⋙ 𝟭 (Ind₀ C)) :=
    h (𝟭 _) inferInstance
  exact preservesFiniteColimits_of_natIso (rightUnitor _)

/-- Restriction to `C'` of the cocontinuous functors preserving finitely presented objects. -/
theorem cocontinuousFP_restrict : ∃ h, (restrict (toIndCard Cardinal.aleph0.{u} C')
    (CocontinuousFP C C') (RexFP C C') h).IsEquivalence := by
  have := ind_hasColimits C
  obtain ⟨h, _⟩ := ind_cocontinuous_universal C' (Ind₀ C)
  refine ⟨_, restrict_subclass_isEquivalence (toIndCard Cardinal.aleph0.{u} C') h
    (Q' := CocontinuousFP C C') (R' := RexFP C C') (fun _ h => h.1) (fun _ h => h.1)
    (fun G hG => ⟨fun h' => ⟨h G hG, fun X => h'.2 _ ?_⟩, fun h' => ⟨hG, fun X hX => ?_⟩⟩)⟩
  · exact inferInstanceAs (IsCardinalPresentable _ _)
  · obtain ⟨Y, ⟨r⟩⟩ := (indCard_isCardinalPresentable_iff Cardinal.aleph0.{u} C' X).1 hX
    exact (isFP C).prop_of_retract (r.map G) (h'.2 Y)

/-- The functor `A ↦ (C' ⟶ C ⟶ Ind(C))`. -/
abbrev rexToInd : (Rex C C').FullSubcategory ⥤ (RexFP C C').FullSubcategory :=
  (RexFP C C').lift ((Rex C C').ι ⋙ (whiskeringRight C' C (Ind₀ C)).obj (toIndCard _ C))
    (fun A => by
      have : PreservesFiniteColimits A.obj := A.property
      have := toInd_preservesFiniteColimits C
      exact ⟨comp_preservesFiniteColimits A.obj (toIndCard _ C), fun X =>
        inferInstanceAs (IsCardinalPresentable ((toIndCard _ C).obj _) _)⟩)

omit [HasFiniteColimits C'] in
theorem rexToInd_isEquivalence : (rexToInd C C').IsEquivalence := by
  have : IsIdempotentComplete C := by
    rw [← Idempotents.isIdempotentComplete_iff_opposite,
      Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
    intro X p _
    infer_instance
  let i := toIndCard Cardinal.aleph0.{u} C
  let W := (whiskeringRight C' C (Ind₀ C)).obj i
  have hF : W.Full := inferInstance
  have hf : W.Faithful := inferInstance
  exact
    { faithful := ⟨fun h => ObjectProperty.hom_ext _
        (hf.map_injective (congrArg (fun t => t.hom) h))⟩
      full := ⟨fun f => by
        obtain ⟨g, hg⟩ := hF.map_surjective f.hom
        exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
      essSurj := ⟨fun A => by
        let e := (toIndCardPresentable Cardinal.aleph0.{u} C).asEquivalence
        let A' : C' ⥤ (isFP C).FullSubcategory := (isFP C).lift A.obj A.property.2
        let A₀ : C' ⥤ C := A' ⋙ e.inverse
        let α : A₀ ⋙ i ≅ A.obj := isoWhiskerLeft A' (isoWhiskerRight e.counitIso (isFP C).ι)
        have := A.property.1
        have : PreservesFiniteColimits (A₀ ⋙ i) := preservesFiniteColimits_of_natIso α.symm
        have hA : PreservesFiniteColimits A₀ :=
          ⟨fun J _ _ => preservesColimitsOfShape_of_reflects_of_preserves A₀ i⟩
        exact ⟨⟨A₀, hA⟩, ⟨ObjectProperty.isoMk _ α⟩⟩⟩ }

/-- 4gynb9uTEE4-23211 (6:26:51) [prop] Let `C`, `C'` be small categories with finite colimits. The
morphisms between the theories defined by finite limits represented by `Cᵒᵖ` and `C'ᵒᵖ`, that is,
the right exact functors `A : C' ⥤ C`, correspond to the functors `G : Ind(C') ⥤ Ind(C)` commuting
with small colimits and preserving finitely presented objects: there is an equivalence of categories
`A ↦ G` such that the restriction of `G` to `C'` is `A`. -/
@[buffalo "4gynb9uTEE4-23211"]
theorem lexTheory_morphisms :
    ∃ E : (Rex C C').FullSubcategory ≌ (CocontinuousFP C C').FullSubcategory,
      ∀ A, Nonempty (toIndCard Cardinal.aleph0.{u} C' ⋙ (E.functor.obj A).obj ≅
        A.obj ⋙ toIndCard Cardinal.aleph0.{u} C) := by
  obtain ⟨h, _⟩ := cocontinuousFP_restrict C C'
  have := rexToInd_isEquivalence C C'
  let r := restrict (toIndCard Cardinal.aleph0.{u} C') (CocontinuousFP C C') (RexFP C C') h
  exact ⟨(rexToInd C C').asEquivalence.trans r.asEquivalence.symm, fun A =>
    ⟨(ObjectProperty.ι _).mapIso (r.asEquivalence.counitIso.app ((rexToInd C C').obj A))⟩⟩

end Lex

end

end Buffalo.Topos.Envelope
