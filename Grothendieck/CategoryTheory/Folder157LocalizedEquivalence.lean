/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the Lemme of pp. 66–67

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

**Lemme** (p. 66). Let `(C, W)`, `(C', W')` be categories with localizers, `p : C → C'` and
`φ : C' → C` functors compatible with the localizers, with arrows « à direction non précisée »
`φp — id_C`, `pφ — id_{C'}` that are in `W`, resp. `W'`, « argument par argument ». Then
(p. 67) `p` and `φ` induce equivalences quasi-inverse to each other on the localized categories
(« elles n'ont pas de mérite »): `lemme_p66`.

Moreover (p. 67), for a full subcategory `C'_0` of `C'` through which `p` factors (as `p_0`),
with the localizer `W'_0` induced by `W'`, `p_0` and `φ_0 = φ|C'_0` also induce quasi-inverse
equivalences: `lemme_p66_sub`.

**Théorème-emballage** (p. 86), its formal skeleton (`emballage`): a full subcategory `F` of
`C`, with the induced localiser, receiving a functor `Φ : C → C` joined to the identity by an
arrow in `W`; the inclusion `F → C` induces an equivalence of the localized categories. The page
applies it to `C = Cat_{/S}` and `F` containing `Fib_0 S`, `Parf S` or `Cofib_0 S`; these
categories are not defined here.

A localizer is a `MorphismProperty`, a functor compatible with the localizers a
`LocalizerMorphism`, and the localized categories are any localizations `L`, `L'`.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Localization Functor

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']

/-- Two functors are joined by an arrow, in one direction or the other, whose components are
in `W` (« flèche à direction non précisée … dans `W` argument par argument »). -/
def LinkedIn {A : Type u₅} [Category.{v₅} A] (W : MorphismProperty C) (F G : A ⥤ C) : Prop :=
  (∃ u : F ⟶ G, ∀ X, W (u.app X)) ∨ (∃ u : G ⟶ F, ∀ X, W (u.app X))

lemma LinkedIn.iso {A : Type u₅} [Category.{v₅} A] {W : MorphismProperty C} {F G : A ⥤ C}
    (h : LinkedIn W F G) (L : C ⥤ D) [L.IsLocalization W] : Nonempty (F ⋙ L ≅ G ⋙ L) := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · have : IsIso (whiskerRight u L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts L W _ (hu X)
    exact ⟨asIso (whiskerRight u L)⟩
  · have : IsIso (whiskerRight u L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts L W _ (hu X)
    exact ⟨(asIso (whiskerRight u L)).symm⟩

variable {W : MorphismProperty C} {W' : MorphismProperty C'}

/-- **Lemme** (pp. 66–67): `p` and `φ` induce quasi-inverse equivalences of the localized
categories. -/
@[montpellier "157-2, 66"]
theorem lemme_p66 (p : LocalizerMorphism W W') (φ : LocalizerMorphism W' W)
    (hu : LinkedIn W (p.functor ⋙ φ.functor) (𝟭 C))
    (hv : LinkedIn W' (φ.functor ⋙ p.functor) (𝟭 C'))
    (L : C ⥤ D) [L.IsLocalization W] (L' : C' ⥤ D') [L'.IsLocalization W'] :
    Nonempty (p.localizedFunctor L L' ⋙ φ.localizedFunctor L' L ≅ 𝟭 D) ∧
      Nonempty (φ.localizedFunctor L' L ⋙ p.localizedFunctor L L' ≅ 𝟭 D') := by
  obtain ⟨eu⟩ := hu.iso L
  obtain ⟨ev⟩ := hv.iso L'
  let α : (p.functor ⋙ L') ⋙ φ.localizedFunctor L' L ≅ L :=
    associator _ _ _ ≪≫ isoWhiskerLeft p.functor (Lifting.iso L' W' _ _) ≪≫
      (associator _ _ _).symm ≪≫ eu ≪≫ leftUnitor L
  let β : (φ.functor ⋙ L) ⋙ p.localizedFunctor L L' ≅ L' :=
    associator _ _ _ ≪≫ isoWhiskerLeft φ.functor (Lifting.iso L W _ _) ≪≫
      (associator _ _ _).symm ≪≫ ev ≪≫ leftUnitor L'
  let e := Localization.equivalence L W L' W' (p.functor ⋙ L') (p.localizedFunctor L L')
    (φ.functor ⋙ L) (φ.localizedFunctor L' L) α β
  exact ⟨⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

/-- `p` factored through a full subcategory `C'_0 = P` of `C'` (p. 67). -/
@[simps]
def locToSub (p : LocalizerMorphism W W') (P : ObjectProperty C')
    (hp : ∀ X, P (p.functor.obj X)) : LocalizerMorphism W (W'.inverseImage P.ι) where
  functor := P.lift p.functor hp
  map _ _ f hf := p.map f hf

/-- The restriction `φ_0 = φ|C'_0` (p. 67). -/
@[simps]
def locFromSub (φ : LocalizerMorphism W' W) (P : ObjectProperty C') :
    LocalizerMorphism (W'.inverseImage P.ι) W where
  functor := P.ι ⋙ φ.functor
  map _ _ _ hf := φ.map _ hf

/-- **Lemme**, second part (p. 67): `p_0 : C → C'_0` and `φ_0 = φ|C'_0` also induce
quasi-inverse equivalences of the localized categories. -/
@[montpellier "157-2, 67"]
theorem lemme_p66_sub (p : LocalizerMorphism W W') (φ : LocalizerMorphism W' W)
    (hu : LinkedIn W (p.functor ⋙ φ.functor) (𝟭 C))
    (hv : LinkedIn W' (φ.functor ⋙ p.functor) (𝟭 C'))
    (P : ObjectProperty C') (hp : ∀ X, P (p.functor.obj X))
    (L : C ⥤ D) [L.IsLocalization W] (L' : P.FullSubcategory ⥤ D')
    [L'.IsLocalization (W'.inverseImage P.ι)] :
    Nonempty ((locToSub p P hp).localizedFunctor L L' ⋙ (locFromSub φ P).localizedFunctor L' L ≅
        𝟭 D) ∧
      Nonempty ((locFromSub φ P).localizedFunctor L' L ⋙ (locToSub p P hp).localizedFunctor L L' ≅
        𝟭 D') := by
  refine lemme_p66 (locToSub p P hp) (locFromSub φ P) hu ?_ L L'
  have hF := P.fullyFaithfulι.whiskeringRight P.FullSubcategory
  rcases hv with ⟨v, hv⟩ | ⟨v, hv⟩
  · refine Or.inl ⟨hF.preimage (whiskerLeft P.ι v), fun X => ?_⟩
    have := congrArg (fun t => t.app X)
      (hF.map_preimage (X := (locFromSub φ P).functor ⋙ (locToSub p P hp).functor) (Y := 𝟭 _)
        (whiskerLeft P.ι v))
    change W' (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app,
      whiskerLeft_app] at this
    rw [this]
    exact hv _
  · refine Or.inr ⟨hF.preimage (whiskerLeft P.ι v), fun X => ?_⟩
    have := congrArg (fun t => t.app X)
      (hF.map_preimage (X := 𝟭 _) (Y := (locFromSub φ P).functor ⋙ (locToSub p P hp).functor)
        (whiskerLeft P.ι v))
    change W' (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app,
      whiskerLeft_app] at this
    rw [this]
    exact hv _

/-- The inclusion of a full subcategory `F = P` of `C`, with the induced (« grossier »)
localiser. -/
@[simps]
def locIncl (W : MorphismProperty C) (P : ObjectProperty C) :
    LocalizerMorphism (W.inverseImage P.ι) W where
  functor := P.ι
  map _ _ _ hf := hf

/-- `Φ : C → C` with values in `P`, as a functor `C → P`. -/
@[simps]
def locLift {W : MorphismProperty C} (P : ObjectProperty C) (Φ : C ⥤ C)
    (hΦ : ∀ X, P (Φ.obj X)) (hΦW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (Φ.map f)) :
    LocalizerMorphism W (W.inverseImage P.ι) where
  functor := P.lift Φ hΦ
  map _ _ f hf := hΦW f hf

/-- **Théorème-emballage** (p. 86), its formal skeleton: let `F = P` be a full subcategory of
`C` (`Cat_{/S}` on the page) with the induced localiser, and `Φ : C → C` a functor compatible
with `W`, with values in `F`, joined to the identity by an arrow in `W` argument by argument
(on the page `p_0 Φ_0`, with values in `Fib_0 S`, and the arrow `α : id → p_0 Φ_0` of his
p. 29). Then the inclusion `F → C` induces an equivalence of the localized categories, with
quasi-inverse induced by `Φ`. -/
@[montpellier "157-2, 86"]
theorem emballage {W : MorphismProperty C} (P : ObjectProperty C) (Φ : C ⥤ C)
    (hΦ : ∀ X, P (Φ.obj X)) (hΦW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (Φ.map f))
    (h : LinkedIn W Φ (𝟭 C)) (L : C ⥤ D) [L.IsLocalization W]
    (L' : P.FullSubcategory ⥤ D') [L'.IsLocalization (W.inverseImage P.ι)] :
    Nonempty ((locIncl W P).localizedFunctor L' L ⋙ (locLift P Φ hΦ hΦW).localizedFunctor L L' ≅
        𝟭 D') ∧
      Nonempty ((locLift P Φ hΦ hΦW).localizedFunctor L L' ⋙ (locIncl W P).localizedFunctor L' L ≅
        𝟭 D) := by
  refine lemme_p66 (locIncl W P) (locLift P Φ hΦ hΦW) ?_ h L' L
  have hF := P.fullyFaithfulι.whiskeringRight P.FullSubcategory
  rcases h with ⟨v, hv⟩ | ⟨v, hv⟩
  · refine Or.inl ⟨hF.preimage (whiskerLeft P.ι v), fun X => ?_⟩
    have := congrArg (fun t => t.app X)
      (hF.map_preimage (X := (locIncl W P).functor ⋙ (locLift P Φ hΦ hΦW).functor) (Y := 𝟭 _)
        (whiskerLeft P.ι v))
    change W (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app,
      whiskerLeft_app] at this
    rw [this]
    exact hv _
  · refine Or.inr ⟨hF.preimage (whiskerLeft P.ι v), fun X => ?_⟩
    have := congrArg (fun t => t.app X)
      (hF.map_preimage (X := 𝟭 _) (Y := (locIncl W P).functor ⋙ (locLift P Φ hΦ hΦW).functor)
        (whiskerLeft P.ι v))
    change W (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app,
      whiskerLeft_app] at this
    rw [this]
    exact hv _

end Grothendieck.Folder157
