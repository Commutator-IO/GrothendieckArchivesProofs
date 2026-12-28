/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposDiaconescu
public import Buffalo.CategoryTheory.ToposPart03b
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `C ↦ Ĉ` is a 2-functor

The morphism of topoi `Ĉ → Ĉ'` attached to a functor `u : C ⥤ C'` has the inverse image
`u^* : F ↦ F ∘ u`, and a natural transformation `u → v` gives `v^* → u^*`. These constructions are
strictly compatible with the identities, the compositions and the whiskerings.

## Main results

* `restrFunctor`: the functor `Hom(C, C')ᵒᵖ ⥤ InvIm(Ĉ', Ĉ)`;
* `presheaf_twoFunctor`: the axioms of a 2-functor.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part03

variable {C C' C'' : Type u} [SmallCategory C] [SmallCategory C'] [SmallCategory C'']

variable (C C') in
/-- The action of `C ↦ Ĉ` on the arrows and the 2-arrows: a functor `u : C ⥤ C'` gives the inverse
image `u^*` of a morphism of topoi `Ĉ → Ĉ'`, and `u → v` gives `v^* → u^*`. -/
def restrFunctor : (C ⥤ C')ᵒᵖ ⥤ InvIm (C'ᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u) where
  obj φ := ⟨restr φ.unop, (presheafMor φ.unop).lex, (presheafMor φ.unop).adj.isLeftAdjoint⟩
  map α := ObjectProperty.homMk (restrMap α.unop)
  map_id φ := by
    ext F c x
    exact ConcreteCategory.congr_hom (F.map_id _) x
  map_comp α β := by
    ext F c x
    exact ConcreteCategory.congr_hom (F.map_comp _ _) x

/-- PqCQM3Pcl6Q-4342 (1:12:22) [prop] The functors `restrFunctor` make `C ↦ Ĉ` a 2-functor:
`u ↦ u^*` is compatible with the identities and with the compositions, and the action on the natural
transformations is compatible with the compositions on the left and on the right with a functor. All
these compatibilities are equalities. -/
@[buffalo "PqCQM3Pcl6Q-4342"]
theorem presheaf_twoFunctor :
    restr (𝟭 C) = 𝟭 _ ∧
    (∀ (φ : C ⥤ C') (ψ : C' ⥤ C''), restr (φ ⋙ ψ) = restr ψ ⋙ restr φ) ∧
    (∀ (φ : C ⥤ C') {ψ ψ' : C' ⥤ C''} (β : ψ ⟶ ψ'),
      restrMap (Functor.whiskerLeft φ β) = Functor.whiskerRight (restrMap β) (restr φ)) ∧
    ∀ {φ φ' : C ⥤ C'} (α : φ ⟶ φ') (ψ : C' ⥤ C''),
      restrMap (Functor.whiskerRight α ψ) = Functor.whiskerLeft (restr ψ) (restrMap α) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

end Buffalo.Topos.Classify
