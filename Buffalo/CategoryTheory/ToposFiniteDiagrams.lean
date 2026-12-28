/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposThreeSteps
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the finite limits of the base objects and of the added arrows

Let `I` be a small set. Let `R₁` be the topos deduced from the topos which classifies the families
of objects indexed by `I` by adjoining arrows between finite products of the base objects, and let
`R₂` be deduced from `R₁` by adding axioms. The index asserts that the finite products of the base
objects generate `R₂`, which is false (`Endo.not_generated_by_powers`). We prove the corrected
statement, which is ours: the finite limits formed with the base objects and with the added arrows
generate `R₂`.

The finite limits formed with the base objects and the added arrows are the values of the left exact
functor `M` defined on the envelope for finite limits of the category `Adj s t`, which is deduced
from the category `J₀ I` of the finite products of the base objects by adjoining freely the arrows.
They are the iterated finite limits, starting from the finite products of the base objects, where
the first diagrams are made of the added arrows and of the arrows between finite products.

## Main results

* `IsStep.essSurj`: after an adjunction of axioms, every object is the image of an object;
* `coveredBy_finite_limits`: the corrected statement;
* `exists_finite_limits`: existence of the functor `M`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-! ## The adjunction of axioms -/

section Axioms

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {F : R ⥤ R'}
  {S T : PEmpty.{v + 1} → R} {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} {Sig : MorphismProperty R}

/-- Existence of the adjunction of axioms, with a functor which reaches every object. -/
lemma exists_adjoin_axioms_essSurj (hR : IsGiraudTopos R) (Sig : MorphismProperty R)
    (S T : PEmpty.{v + 1} → R) :
    ∃ (R' : Type (v + 1)) (_ : Category.{v} R') (_ : IsGiraudTopos R') (F : R ⥤ R'),
      IsStep F S T (fun h => h.elim) Sig ∧ F.EssSurj := by
  have := hR.finiteLimits
  obtain ⟨ι, G, hG⟩ := hR.generator
  obtain ⟨C, _, _, i, _, _, _, -, hi'⟩ := exists_lexHull G
  have hi := generates_of_contains hG hi'
  let e := giraudEquivalence (isGiraudTopos_iff.1 hR) hi
  have := localization_essSurj _ (Sig.map e.functor)
  exact ⟨_, _, sheaf_isGiraudTopos _, _,
    (isStep_locFunctor _ (Sig.map e.functor) (fun h => h.elim) fun h => h.elim).equivalence_comp
      (u := fun h => h.elim) e Sig
      (fun _ G => (MorphismProperty.IsInvertedBy.map_iff _ _ G.obj).symm)
      ((MorphismProperty.IsInvertedBy.map_iff _ _ _).1 (locFunctor_inverts _ _)) S T,
    inferInstance⟩

/-- After an adjunction of axioms, every object of the new topos is the image of an object. -/
theorem IsStep.essSurj (hF : IsStep F S T u Sig) (hR : IsGiraudTopos R) (hR' : IsGiraudTopos R') :
    F.EssSurj := by
  obtain ⟨R₁, _, hR₁, F₁, hF₁, _⟩ := exists_adjoin_axioms_essSurj hR Sig S T
  obtain ⟨K, e, -⟩ := hF.exists_lift hR₁ ⟨F₁, hF₁.isInverseImage⟩ hF₁.inverts fun h => h.elim
  obtain ⟨K₁, e₁, -⟩ := hF₁.exists_lift hR' ⟨F, hF.isInverseImage⟩ hF.inverts fun h => h.elim
  obtain ⟨ω⟩ := hF.exists_iso hR' ⟨K.obj ⋙ K₁.obj, isInverseImage_comp K.property K₁.property⟩
    ⟨𝟭 R', ⟨inferInstance, inferInstance⟩⟩ (Functor.isoWhiskerRight e K₁.obj ≪≫ e₁)
    fun h => h.elim
  refine ⟨fun X => ⟨F₁.objPreimage (K.obj.obj X), ⟨?_⟩⟩⟩
  exact (e₁.app _).symm ≪≫ K₁.obj.mapIso (F₁.objObjPreimageIso (K.obj.obj X)) ≪≫ ω.app X

/-- Objects which generate a topos still generate after an adjunction of axioms. -/
theorem IsStep.coveredBy_of_axioms (hF : IsStep F S T u Sig) (hR : IsGiraudTopos R)
    (hR' : IsGiraudTopos R') {P : ObjectProperty R} (hP : ∀ X, CoveredBy P X)
    {P' : ObjectProperty R'} (h : ∀ A, P A → P' (F.obj A)) (X : R') : CoveredBy P' X := by
  have := hF.essSurj hR hR'
  have := hF.isInverseImage.2
  intro Z f g H
  let e := F.objObjPreimageIso X
  refine (cancel_epi e.hom).1 ((hP (F.objPreimage X)).map h _ _ fun Q hQ a => ?_)
  simpa only [Category.assoc] using H hQ (a ≫ e.hom)

end Axioms

/-! ## The adjunction of arrows between the base objects -/

section Arrows

lemma generates_yoneda {C : Type v} [SmallCategory C] :
    Generates (yoneda : C ⥤ Cᵒᵖ ⥤ Type v) := fun X Y f g h => by
  refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h1 := congrArg yonedaEquiv (h c.unop (yonedaEquiv.symm x))
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

variable {I H : Type v} {s t : H → J₀ I} {R₁ : Type (v + 1)} [Category.{v} R₁]
  {F : ((J₀ I)ᵒᵖ ⥤ Type v) ⥤ R₁}
  {u : ∀ h, F.obj (yoneda.obj (s h)) ⟶ F.obj (yoneda.obj (t h))}

/-- The functor `M` exists: a left exact functor, on the envelope for finite limits of the category
of the finite products of the base objects and of the added arrows, which sends these objects and
these arrows to their images in `R₁`. -/
lemma exists_finite_limits (hR₁ : IsGiraudTopos R₁) :
    ∃ (M : LexEnvelope (Adj s t) ⥤ R₁) (_ : PreservesFiniteLimits M)
      (φ : (Adj.of s t ⋙ LexEnvelope.incl _) ⋙ M ≅ yoneda ⋙ F),
      ∀ h, M.map ((LexEnvelope.incl _).map (Adj.new s t h)) ≫ φ.hom.app (t h) =
        φ.hom.app (s h) ≫ u h := by
  have := hasLimits_of_isGiraudTopos hR₁
  let N : Adj s t ⥤ R₁ := Adj.lift (yoneda ⋙ F) u
  let M := (LexEnvelope.restrictEquiv (Adj s t) R₁).inverse.obj N
  let ε : LexEnvelope.incl _ ⋙ M.obj ≅ N := (LexEnvelope.restrictEquiv _ R₁).counitIso.app N
  refine ⟨M.obj, M.property, Functor.isoWhiskerLeft (Adj.of s t) ε ≪≫ Adj.liftIso _ u, fun h => ?_⟩
  have h1 : N.map (Adj.new s t h) = u h := Adj.lift_new (yoneda ⋙ F) u h
  have h2 := ε.hom.naturality (Adj.new s t h)
  rw [h1] at h2
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (h2.trans (congrArg (· ≫ _) (Category.comp_id _).symm))

variable (hF : IsStep F (fun h => yoneda.obj (s h)) (fun h => yoneda.obj (t h)) u ⊥)
  (hR₁ : IsGiraudTopos R₁) {M : LexEnvelope (Adj s t) ⥤ R₁} [PreservesFiniteLimits M]
  (φ : (Adj.of s t ⋙ LexEnvelope.incl _) ⋙ M ≅ yoneda ⋙ F)
  (hφ : ∀ h, M.map ((LexEnvelope.incl _).map (Adj.new s t h)) ≫ φ.hom.app (t h) =
    φ.hom.app (s h) ≫ u h)

include hF hR₁ hφ in
/-- The finite limits formed with the base objects and the added arrows generate `R₁`. -/
theorem coveredBy_finite_limits_of_arrows (X : R₁) :
    CoveredBy (fun A => ∃ d, Nonempty (A ≅ M.obj d)) X := by
  intro Z f g h
  refine hF.separating presheaf_isGiraudTopos hR₁ generates_yoneda (fun _ => Iso.refl _)
    (fun _ => Iso.refl _) (Adj.of s t ⋙ LexEnvelope.incl _) M φ
    (fun h => (LexEnvelope.incl _).map (Adj.new s t h)) (fun h => ?_) f g
    fun d a => h ⟨d, ⟨Iso.refl _⟩⟩ a
  simpa using hφ h

include hF hR₁ hφ in
/-- Correction (ours) of the entries ORG14LNb5gE-6683 (1:51:23) and ORG14LNb5gE-7147 (1:59:07) of
the index. Let `R₁` be the topos deduced from the topos of the families of objects indexed by `I`,
without further structure, by adjoining arrows `u h` between finite products of the base objects,
and let `R₂` be the topos deduced from `R₁` by adding axioms. Then the finite limits formed with the
base objects and the arrows `u h` generate `R₂`: every object of `R₂` is covered by values of the
left exact functor `M ⋙ F₂`. -/
@[buffalo "ORG14LNb5gE-7147", buffalo "ORG14LNb5gE-6683"]
theorem coveredBy_finite_limits {R₂ : Type (v + 1)} [Category.{v} R₂] (hR₂ : IsGiraudTopos R₂)
    {F₂ : R₁ ⥤ R₂} {S T : PEmpty.{v + 1} → R₁} {u₂ : ∀ h, F₂.obj (S h) ⟶ F₂.obj (T h)}
    {Sig : MorphismProperty R₁} (hF₂ : IsStep F₂ S T u₂ Sig) (X : R₂) :
    CoveredBy (fun A => ∃ d, Nonempty (A ≅ (M ⋙ F₂).obj d)) X :=
  hF₂.coveredBy_of_axioms hR₁ hR₂ (coveredBy_finite_limits_of_arrows hF hR₁ φ hφ)
    (fun _ ⟨d, ⟨e⟩⟩ => ⟨d, ⟨F₂.mapIso e⟩⟩) X

end Arrows

end Buffalo.Topos.Step
