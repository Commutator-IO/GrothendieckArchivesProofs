/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.UniversalAbelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Abelian.FreydMitchell
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The universal abelian category on an additive category: uniqueness and full faithfulness

`UniversalAbelian.lean` constructs, for a small additive category `A`, an additive functor
`j : A ⥤ E` to a small abelian category such that the restriction along `j` is an equivalence from
the exact functors on `E` to the additive functors on `A`, with values in any abelian category. This
file gives a name to this property, `IsUniversalAbelian`, and proves that it determines `j` and that
`j` is fully faithful. So `A` is a full subcategory of its universal abelian category.

## Main results

* `IsUniversalAbelian`: the universal property. The test categories have their objects in a fixed
  universe; `IsUniversalAbelian.lower`: the property for a universe gives it for the smaller ones.
* `IsUniversalAbelian.exists_equivalence`: two universal abelian categories on `A` are equivalent,
  by an exact functor compatible with the functors from `A`. `IsUniversalAbelian.existsUnique_iso`:
  this functor is unique up to a unique isomorphism compatible with the functors from `A`.
* `IsUniversalAbelian.full_faithful`: `j` is fully faithful.
* `exists_isUniversalAbelian`: existence for a small additive category, with these properties.

## The proof of full faithfulness

Let `r : E ⥤ Ab` be the exact extension of the additive functor `Hom(a, -)` on `A`. If
`j f = j g` with `f, g : a ⟶ b`, then `Hom(a, f) = Hom(a, g)`, so `f = g`. Let now
`φ : j a ⟶ j b`. The image of the identity of `a` by `r φ` is an arrow `f : a ⟶ b`. We compare `j f`
and `φ` after an exact and faithful functor `T : E ⥤ Ab`, which exists by the embedding theorem of
Freyd and Mitchell. An element `x` of `T (j a)` defines a transformation from `Hom(a, -)` to
`j ⋙ T`, by the lemma of Yoneda. It extends to a transformation from `r` to `T`, whose naturality
for `φ` says that `T (j f)` and `T φ` have the same value at `x`.

This is for `E` small, and uses only the universal property, not the construction of `E`; the
general case follows by the uniqueness. An exact functor from `E` to a category of functors in which
`A` embeds fully would give at once that `j` is faithful, but not that it is full, as this functor
need not be faithful on `E`.

## Limits of the statements

The category `A` is small, and has finite products where the existence is used; the test categories
have their arrows in the universe of those of `E`.

## References

* P. Freyd, *Representations in abelian categories*, Proceedings of the Conference on Categorical
  Algebra (La Jolla, 1965), Springer, 1966, 95-120: the universal abelian category (not consulted
  for these proofs)

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

universe w v u t u₀ v₀ u₁ u₂

open CategoryTheory Limits Functor Opposite

namespace Buffalo.RelativeLimits

noncomputable section

variable {A : Type u₀} [Category.{v₀} A] [Preadditive A]

/-- `j : A ⥤ E` is a **universal abelian category** on the preadditive category `A`: it is additive,
and for every abelian category `C` the restriction along `j` is an equivalence from the exact
functors `E ⥤ C` to the additive functors `A ⥤ C`, that is, it is essentially surjective and
bijective on the transformations. The objects of `C` are in the universe `u`. -/
structure IsUniversalAbelian {E : Type u₁} [Category.{w} E] [Abelian E] (j : A ⥤ E) : Prop where
  additive : j.Additive
  exists_lift {C : Type u} [Category.{w} C] [Abelian C] (G : A ⥤ C) :
    G.Additive → ∃ r : E ⥤ C, exactFunctor E C r ∧ Nonempty (j ⋙ r ≅ G)
  bijective {C : Type u} [Category.{w} C] [Abelian C] {r r' : E ⥤ C} :
    exactFunctor E C r → exactFunctor E C r' →
      Function.Bijective (fun τ : r ⟶ r' => whiskerLeft j τ)

/-! ## The size of the test categories -/

attribute [local instance] uliftCategory

theorem nonempty_abelian_uLift (C : Type u) [Category.{v} C] [Abelian C] :
    Nonempty (Abelian (ULift.{t} C)) := by
  let e : C ≌ ULift.{t} C := ULift.equivalence
  have : HasFiniteLimits (ULift.{t} C) :=
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  have : HasFiniteColimits (ULift.{t} C) :=
    ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  exact nonempty_abelian_of_family (ι := Unit) (fun _ => e.inverse) fun f h =>
    have := h (); isIso_of_reflects_iso f e.inverse

theorem exactFunctor_comp {C : Type*} [Category* C] {C' : Type*} [Category* C'] {C'' : Type*}
    [Category* C''] {F : C ⥤ C'} {F' : C' ⥤ C''} (h : exactFunctor C C' F)
    (h' : exactFunctor C' C'' F') : exactFunctor C C'' (F ⋙ F') := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  exact ⟨comp_preservesFiniteLimits F F', comp_preservesFiniteColimits F F'⟩

theorem exactFunctor_of_isEquivalence {C : Type*} [Category* C] {C' : Type*} [Category* C']
    (F : C ⥤ C') [F.IsEquivalence] : exactFunctor C C' F :=
  ⟨inferInstance, inferInstance⟩

theorem additive_of_exactFunctor {C : Type*} [Category* C] [Abelian C] {C' : Type*} [Category* C']
    [Abelian C'] {F : C ⥤ C'} (h : exactFunctor C C' F) : F.Additive := by
  obtain ⟨_, _⟩ := h
  exact F.additive_of_preserves_binary_products

theorem bijective_whiskerRight {B : Type*} [Category* B] {C : Type*} [Category* C] {C' : Type*}
    [Category* C'] (e : C ⥤ C') [e.Full] [e.Faithful] (F F' : B ⥤ C) :
    Function.Bijective (fun τ : F ⟶ F' => whiskerRight τ e) :=
  ⟨((whiskeringRight B C C').obj e).map_injective, ((whiskeringRight B C C').obj e).map_surjective⟩

namespace IsUniversalAbelian

section

variable {E : Type u₁} [Category.{w} E] [Abelian E] {j : A ⥤ E}

/-- The universal property for the abelian categories with objects in a universe gives the universal
property for those with objects in a smaller universe. -/
theorem lower (h : IsUniversalAbelian.{w, max u t} j) :
    IsUniversalAbelian.{w, u} j where
  additive := h.additive
  exists_lift {C} _ _ G hG := by
    let := (nonempty_abelian_uLift.{w, u, t} C).some
    let e : C ≌ ULift.{t} C := ULift.equivalence
    have := additive_of_exactFunctor (exactFunctor_of_isEquivalence e.functor)
    obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift (G ⋙ e.functor) inferInstance
    exact ⟨r ⋙ e.inverse, exactFunctor_comp hr (exactFunctor_of_isEquivalence _),
      ⟨isoWhiskerRight i e.inverse ≪≫ isoWhiskerLeft G e.unitIso.symm ≪≫ G.rightUnitor⟩⟩
  bijective {C} _ _ r r' hr hr' := by
    let := (nonempty_abelian_uLift.{w, u, t} C).some
    let e : C ≌ ULift.{t} C := ULift.equivalence
    have he := exactFunctor_of_isEquivalence e.functor
    have h1 := h.bijective (exactFunctor_comp hr he) (exactFunctor_comp hr' he)
    exact (Function.Bijective.of_comp_iff' (bijective_whiskerRight e.functor _ _) _).1
      (h1.comp (bijective_whiskerRight e.functor r r'))

/-- An isomorphism between the restrictions to `A` of two exact functors extends in a unique way. -/
theorem existsUnique_iso (h : IsUniversalAbelian.{w, u} j) {C : Type u} [Category.{w} C]
    [Abelian C] {r r' : E ⥤ C} (hr : exactFunctor E C r) (hr' : exactFunctor E C r')
    (σ : j ⋙ r ≅ j ⋙ r') : ∃! τ : r ≅ r', isoWhiskerLeft j τ = σ := by
  obtain ⟨τ, hτ⟩ := (h.bijective hr hr').2 σ.hom
  obtain ⟨τ', hτ'⟩ := (h.bijective hr' hr).2 σ.inv
  dsimp only at hτ hτ'
  refine ⟨⟨τ, τ', (h.bijective hr hr).1 ?_, (h.bijective hr' hr').1 ?_⟩, Iso.ext hτ,
    fun ρ hρ => Iso.ext ((h.bijective hr hr').1 ((congrArg Iso.hom hρ).trans hτ.symm))⟩
  · dsimp only
    rw [whiskerLeft_comp, hτ, hτ', σ.hom_inv_id, whiskerLeft_id']
  · dsimp only
    rw [whiskerLeft_comp, hτ, hτ', σ.inv_hom_id, whiskerLeft_id']

end

/-! ## Uniqueness -/

/-- **Uniqueness of the universal abelian category**: two universal abelian categories on `A` are
equivalent, by an exact functor whose composite with the first functor from `A` is isomorphic to
the second one. -/
theorem exists_equivalence {E : Type u₁} [Category.{w} E] [Abelian E] {j : A ⥤ E} {E' : Type u₂}
    [Category.{w} E'] [Abelian E'] {j' : A ⥤ E'} (h : IsUniversalAbelian.{w, max u₁ u₂} j)
    (h' : IsUniversalAbelian.{w, max u₁ u₂} j') :
    ∃ e : E ≌ E', exactFunctor E E' e.functor ∧ Nonempty (j ⋙ e.functor ≅ j') := by
  have h₁ : IsUniversalAbelian.{w, u₁} j := lower.{w, u₁, u₂} h
  have h₂ : IsUniversalAbelian.{w, u₂} j := lower.{w, u₂, u₁} h
  have h₁' : IsUniversalAbelian.{w, u₁} j' := lower.{w, u₁, u₂} h'
  have h₂' : IsUniversalAbelian.{w, u₂} j' := lower.{w, u₂, u₁} h'
  obtain ⟨F, hF, ⟨a⟩⟩ := h₂.exists_lift j' h'.additive
  obtain ⟨G, hG, ⟨b⟩⟩ := h₁'.exists_lift j h.additive
  obtain ⟨s, -⟩ := h₁.existsUnique_iso (exactFunctor_of_isEquivalence (𝟭 E))
    (exactFunctor_comp hF hG) (b.symm ≪≫ isoWhiskerRight a.symm G)
  obtain ⟨s', -⟩ := h₂'.existsUnique_iso (exactFunctor_comp hG hF)
    (exactFunctor_of_isEquivalence (𝟭 E')) (isoWhiskerRight b F ≪≫ a)
  exact ⟨.mk F G s s', hF, ⟨a⟩⟩

/-! ## Full faithfulness -/

section FullFaithful

/-- A small abelian category has a faithful exact functor to the abelian groups, by the theorem of
Freyd and Mitchell. -/
theorem exists_faithful_exactFunctor (E : Type w) [SmallCategory E] [Abelian E] :
    ∃ T : E ⥤ AddCommGrpCat.{w}, exactFunctor E _ T ∧ T.Faithful :=
  ⟨Abelian.FreydMitchell.functor E ⋙ forget₂ _ AddCommGrpCat.{w},
    exactFunctor_comp ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩, inferInstance⟩

variable {B : Type u₀} [Category.{w} B] [Preadditive B]

/-- The transformation from `Hom(a, -)` to an additive functor `H` defined by an element of
`H a`. -/
def yonedaTrans {H : B ⥤ AddCommGrpCat.{w}} [H.Additive] {a : B} (x : H.obj a) :
    preadditiveCoyoneda.obj (op a) ⟶ H where
  app b := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun g : a ⟶ b => H.map g x) fun g g' =>
    ConcreteCategory.congr_hom (H.map_add (f := g) (g := g')) x)
  naturality b b' f := by
    ext g
    exact ConcreteCategory.congr_hom (H.map_comp g f) x

/-- The functor from a preadditive category to its universal abelian category is fully faithful, if
the latter is small. -/
theorem full_faithful_of_small {E : Type w} [SmallCategory E] [Abelian E] {j : B ⥤ E}
    (h : IsUniversalAbelian.{w, w + 1} j) : j.Full ∧ j.Faithful := by
  have := h.additive
  refine ⟨⟨fun {a b} φ => ?_⟩, ⟨fun {a b} f g hfg => ?_⟩⟩
  · obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift (preadditiveCoyoneda.obj (op a)) inferInstance
    obtain ⟨T, hT, _⟩ := exists_faithful_exactFunctor E
    have := additive_of_exactFunctor hT
    let y : r.obj (j.obj a) := i.inv.app a (𝟙 a)
    let f : a ⟶ b := i.hom.app b (r.map φ y)
    refine ⟨f, T.map_injective ?_⟩
    ext x
    obtain ⟨τ, hτ⟩ := (h.bijective hr hT).2 (i.hom ≫ yonedaTrans (H := j ⋙ T) x)
    have hτ' (c : B) (z : r.obj (j.obj c)) :
        τ.app (j.obj c) z = T.map (j.map (i.hom.app c z : a ⟶ c)) x :=
      ConcreteCategory.congr_hom (congrArg (fun α => α.app c) hτ) z
    have h1 : τ.app (j.obj b) (r.map φ y) = T.map φ (τ.app (j.obj a) y) :=
      ConcreteCategory.congr_hom (τ.naturality φ) y
    have h2 : i.hom.app a y = 𝟙 a :=
      ConcreteCategory.congr_hom (i.inv_hom_id_app a) (𝟙 a)
    rw [hτ', hτ', h2, j.map_id, T.map_id] at h1
    exact h1
  · obtain ⟨r, -, ⟨i⟩⟩ := h.exists_lift (preadditiveCoyoneda.obj (op a)) inferInstance
    have h1 : (preadditiveCoyoneda.obj (op a)).map f = (preadditiveCoyoneda.obj (op a)).map g := by
      rw [← cancel_epi (i.hom.app a), ← i.hom.naturality, ← i.hom.naturality]
      exact congrArg (fun ψ => r.map ψ ≫ i.hom.app b) hfg
    have h2 : 𝟙 a ≫ f = 𝟙 a ≫ g := ConcreteCategory.congr_hom h1 (𝟙 a)
    rwa [Category.id_comp, Category.id_comp] at h2

end FullFaithful

end IsUniversalAbelian

/-! ## The case of a small additive category -/

section Additive

variable (A : Type w) [SmallCategory A] [Preadditive A] [HasFiniteProducts A]

/-- **The universal abelian category on a small additive category** `A`: there is a small abelian
category `E` generated by the image of a fully faithful additive functor `j : A ⥤ E`, such that the
restriction along `j` is an equivalence from the exact functors `E ⥤ C` to the additive functors
`A ⥤ C`, for every abelian category `C`. By `IsUniversalAbelian.exists_equivalence` it is unique. -/
theorem exists_isUniversalAbelian :
    ∃ (E : Type w) (_ : SmallCategory E) (_ : Abelian E) (j : A ⥤ E),
      IsUniversalAbelian.{w, u} j ∧ ConditionG finShapes.{w} j.obj ∧ j.Full ∧ j.Faithful := by
  obtain ⟨E, _, _, j, hj, hg, h⟩ := exists_abelian_envelope_additive.{w, max u (w + 1)} A
  have H : IsUniversalAbelian.{w, max u (w + 1)} j :=
    { additive := hj
      exists_lift := fun G hG => let ⟨r, hr⟩ := (h _).1 G hG; ⟨r.obj, r.property, hr⟩
      bijective := fun hr hr' => (h _).2 ⟨_, hr⟩ ⟨_, hr'⟩ }
  exact ⟨E, _, ‹_›, j, IsUniversalAbelian.lower.{w, u, w + 1} H, hg,
    (IsUniversalAbelian.lower.{w, w + 1, u} H).full_faithful_of_small⟩

variable {A}

/-- **A small additive category is a full subcategory of its universal abelian category**: every
universal functor `j : A ⥤ E` is fully faithful. -/
theorem IsUniversalAbelian.full_faithful {E : Type u₁} [Category.{w} E] [Abelian E] {j : A ⥤ E}
    (h : IsUniversalAbelian.{w, max u₁ w} j) : j.Full ∧ j.Faithful := by
  obtain ⟨E₀, _, _, j₀, h₀, -, _, _⟩ := exists_isUniversalAbelian.{w, max u₁ w} A
  obtain ⟨e, -, ⟨i⟩⟩ := IsUniversalAbelian.exists_equivalence h₀ h
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

end Additive

end

end Buffalo.RelativeLimits
