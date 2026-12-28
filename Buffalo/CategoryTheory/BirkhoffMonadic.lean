/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ModelsMonadic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Birkhoff subcategories are monadic

Let `S` be the category of the models in sets of a small category `R` with finite products, with
base objects `b_i`, `i ∈ I`. A full subcategory `S' ⊂ S` stable under products, submodels and
quotients is reflective, and `S' ⥤ Set^I` is monadic. With the example of the groups among the
monoids (`Buffalo.CategoryTheory.GroupsMonadic`), this shows that the reflective subcategories
which are monadic over `Set^I` form a larger class than the Birkhoff subcategories
(entry 4gynb9uTEE4-25649 of `docs/buffalo-topos/index.tex`).

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 7:07:29
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

variable {R : Type u} [SmallCategory R] {I : Type u} {b : I → R} {P : ObjectProperty (R ⥤ Type u)}

/-- 4gynb9uTEE4-25649 (7:07:29) [prop] The Birkhoff subcategories `S' ⊂ S` (stable under products,
submodels and quotients) belong to the class of the reflective full subcategories for which
`S' ⥤ Set^I` is monadic; by `groups_reflective_monadic_not_birkhoff`, this class is larger. -/
@[buffalo "4gynb9uTEE4-25649"]
theorem birkhoff_monadic [HasFiniteProducts R] (hP : IsBirkhoffClass P) (hb : IsBase b) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint ∧
      Nonempty (MonadicRightAdjoint (ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b)) := by
  have h₀ := birkhoff_isRightAdjoint hP.toIsStableClass
  have := (baseValues_monadic hb).1
  let U : P.FullSubcategory ⥤ Discrete I ⥤ Type u :=
    ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b
  have hadj : U.IsRightAdjoint := isRightAdjoint_comp
  have := baseValues_reflectsIsomorphisms hb
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _
  have key {M N : P.FullSubcategory} (f g : M ⟶ N) [U.IsSplitPair f g] :
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) U := by
    have hs : HasSplitCoequalizer (U.map f) (U.map g) := inferInstance
    obtain ⟨Z, e, ⟨σ⟩⟩ := hs.splittable
    let π := coequalizer.π f.hom g.hom
    have w := coequalizer.condition f.hom g.hom
    have hQ := isModel_coequalizer hb (hP.isModel _ M.property) (hP.isModel _ N.property)
      f.hom g.hom (fun i => Z.obj ⟨i⟩)
      (fun i => e.app ⟨i⟩) (fun i => σ.rightSection.app ⟨i⟩) (fun i => σ.leftSection.app ⟨i⟩)
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.condition ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_bottom ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_top ⟨i⟩))
      π w (coequalizerIsCoequalizer _ _)
    have hQ' : P (coequalizer f.hom g.hom) := hP.quot π hQ N.property (fun r =>
      (epi_iff_surjective _).1 inferInstance)
    let Q : P.FullSubcategory := ⟨coequalizer f.hom g.hom, hQ'⟩
    let π' : N ⟶ Q := ObjectProperty.homMk π
    have w' : f ≫ π' = g ≫ π' := ObjectProperty.hom_ext _ w
    let c : Cofork f g := Cofork.ofπ π' w'
    have hc : IsColimit (P.ι.mapCocone c) :=
      (isColimitMapCoconeCoforkEquiv P.ι w').symm (coequalizerIsCoequalizer _ _)
    have hc' : IsColimit c := isColimitOfReflects P.ι hc
    have : PreservesColimit (parallelPair f g) P.ι :=
      preservesColimit_of_preserves_colimit_cocone hc' hc
    exact ⟨⟨_, hc'⟩, inferInstanceAs (PreservesColimit (parallelPair f g)
      (P.ι ⋙ (whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)))⟩
  have h₁ : Monad.HasCoequalizerOfIsSplitPair U := ⟨fun f g _ => (key f g).1⟩
  have h₂ : Monad.PreservesColimitOfIsSplitPair U := ⟨fun f g _ => (key f g).2⟩
  exact ⟨h₀, ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint U)⟩⟩

end

end Buffalo.Topos.Envelope
