/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.CocartesianFractions
public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Buffalo.CategoryTheory.ToposTwoColimit
import Grothendieck.Attr

/-!
# Buffalo, topos theory: generators of a filtered 2-colimit of topoi

Let `X` be the 2-colimit, for the inverse images, of a filtered diagram `F` of topoi. If families
`G(k)` of objects generate the topoi `F(k)`, then their images generate `X`.

## Main results

* `separating_total`: the images in `X` of a small base generate `X`;
* `twoColimit_generates`: the images of generating families of the `F(k)` generate `X`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Bicat

/-- The images of a separating family by an essentially surjective functor with a right adjoint form
a separating family. -/
lemma separating_map {Y X : Type*} [Category.{v} Y] [Category.{v} X] (G : Y ⥤ X) [G.IsLeftAdjoint]
    {ι : Type*} {K : ι → Y} (hK : IsSeparatingFamily K) {A : Y} {Z : X} (f g : G.obj A ⟶ Z)
    (h : ∀ i (a : K i ⟶ A), G.map a ≫ f = G.map a ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint G
  refine (adj.homEquiv _ _).injective (hK _ _ fun i a => ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, h]

/-- The objects of the site generate the topos of sheaves. -/
lemma separating_genObj {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) :
    IsSeparatingFamily (genObj J).obj := by
  intro A Z f g h
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => ?_))
  ext a
  let adj := sheafificationAdjunction J (Type v)
  have h1 := h c.unop ((adj.homEquiv _ _).symm (yonedaEquiv.symm a))
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm] at h1
  have h2 := congrArg (fun z => z.app c (𝟙 c.unop)) ((adj.homEquiv _ _).symm.injective h1)
  have h3 : (yonedaEquiv.symm a).app c (𝟙 c.unop) = a := yonedaEquiv.apply_symm_apply a
  exact (congrArg (f.hom.app c) h3).symm.trans (Eq.trans h2 (congrArg (g.hom.app c) h3))

variable {K : Type v} [SmallCategory K] [IsFiltered K] {F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}}
  (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩))
  (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (F.map f.toLoc).toFunctor)
  {X : Type (v + 1)} [Category.{v} X] (hX : IsGiraudTopos X)
  {ξ : Pseudofunctor.Grothendieck F ⥤ X} (hξ : IsTopCocone F X ξ)
  (hU : ∀ (E : Type (v + 1)) [Category.{v} E], IsGiraudTopos E → (hξ.compose E).IsEquivalence)

include hF hT hX hU in
/-- The images in the 2-colimit of the objects of a small base generate it. -/
theorem separating_total (B : SmallBase F) :
    IsSeparatingFamily fun s : B.Total => ξ.obj (B.totalIncl.obj s) := by
  have := preservesFiniteLimits_baseTrans B hF hT
  have hS := isStage_loc B
  have : Nonempty K := IsFiltered.nonempty
  have := hS.hasFiniteLimits
  let Q := (cocB B).Q
  let M₀ : B.Total ⥤ X := B.totalIncl ⋙ ξ
  have hM₀ := restrictBase_prop B hF hξ
  let M : Loc B ⥤ X := Localization.lift M₀ (W := cocB B) hM₀.2 Q
  let μ : Q ⋙ M ≅ M₀ := Localization.fac M₀ (W := cocB B) hM₀.2 Q
  have : PreservesFiniteLimits M := hS.preservesFiniteLimits M fun k =>
    have := (hM₀.1 k).1
    preservesFiniteLimits_of_natIso
      (Functor.isoWhiskerLeft (B.fibIncl k) μ.symm ≪≫ (Functor.associator _ _ _).symm)
  let τ := imageTopology hX M
  have hY : IsGiraudTopos (Sheaf τ (Type v)) := sheaf_isGiraudTopos _
  obtain ⟨G, hG, ⟨γ⟩⟩ := exists_extension τ hX (F := M)
    ⟨inferInstance, fun _ S hS _ g h H => hS g h H⟩
  -- the 2-cocone with values in the sheaves
  let N : B.Total ⥤ Sheaf τ (Type v) := Q ⋙ genObj τ
  have hN : B.IsRealisation hF N := by
    refine ⟨fun k => ⟨?_, fun x S hS' Z g h H => ?_⟩, fun x y u hu => ?_⟩
    · have := hS.preservesFiniteLimits_stage k
      exact comp_preservesFiniteLimits (toLoc B k) (genObj τ)
    · have h1 : S.functorPushforward (toLoc B k) ∈ τ ((toLoc B k).obj x) := by
        intro Z' g' h' H'
        have h2 := ((hM₀.1 k).2.of_iso _
          (Functor.isoWhiskerLeft (B.fibIncl k) μ.symm)) S hS' g' h'
        exact h2 fun y f hf => H' _ (Sieve.image_mem_functorPushforward _ _ hf)
      refine genObj_sendsCovers τ _ h1 g h ?_
      rintro y _ ⟨z, f, r, hf, rfl⟩
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (H f hf)
    · have : IsIso (Q.map u) := Localization.inverts Q (cocB B) u hu
      exact inferInstanceAs (IsIso ((genObj τ).map (Q.map u)))
  have h1 := restrictBase_essSurj B hF hT hY
  obtain ⟨ζ, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := restrictBase B hF (Sheaf τ (Type v)))
    ⟨N, hN⟩
  have := hU _ hY
  obtain ⟨H, ⟨δ⟩⟩ := Functor.EssSurj.mem_essImage (F := hξ.compose (Sheaf τ (Type v))) ζ
  let e₂ : B.totalIncl ⋙ ζ.obj ≅ N := (ObjectProperty.ι _).mapIso e₁
  let e₃ : ξ ⋙ H.obj ≅ ζ.obj := (ObjectProperty.ι _).mapIso δ
  -- the composite `X ⥤ Sh ⥤ X` is the identity
  let H' : InvIm X X := ⟨H.obj ⋙ G, isInverseImage_comp H.property hG⟩
  let I : InvIm X X := ⟨𝟭 X, ⟨inferInstance, inferInstance⟩⟩
  have := restrictBase_isEquivalence B hF hT hX
  have := hU _ hX
  let e₄ : (hξ.compose X ⋙ restrictBase B hF X).obj H' ≅
      (hξ.compose X ⋙ restrictBase B hF X).obj I := ObjectProperty.isoMk _
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft B.totalIncl e₃ ≪≫ e₂) G ≪≫
      Functor.isoWhiskerLeft Q γ ≪≫ μ)
  let ω : H.obj ⋙ G ≅ 𝟭 X := (ObjectProperty.ι _).mapIso
    ((hξ.compose X ⋙ restrictBase B hF X).preimageIso e₄)
  intro A Z f g h
  rw [← cancel_epi (ω.hom.app A)]
  have := hG.2
  refine separating_map G (separating_genObj τ) _ _ fun c a => ?_
  obtain ⟨s, ⟨e₅⟩⟩ := (Localization.essSurj Q (cocB B)).mem_essImage c
  let e₆ : ξ.obj (B.totalIncl.obj s) ≅ G.obj ((genObj τ).obj c) :=
    (μ.app s).symm ≪≫ M.mapIso e₅ ≪≫ (γ.app c).symm
  rw [← cancel_epi e₆.hom]
  simpa only [Category.assoc] using h s (e₆.hom ≫ G.map a ≫ ω.hom.app A)

include hF hT hX hU in
/-- ORG14LNb5gE-7017 (1:56:57) [prop] Limit step: let `X` be the 2-colimit, for the inverse images,
of a filtered diagram `F` of topoi (for instance indexed by the ordinals smaller than a limit
ordinal). If a family `G k` generates the topos `F(k)`, for every `k`, then the images in `X` of
the `G k` generate `X`. In particular, if the transition functors send `G i` to `G j`, up to
isomorphism, the images of a single `G k` generate `X`. -/
@[buffalo "ORG14LNb5gE-7017"]
theorem twoColimit_generates {S : K → Type*} (G : ∀ k, S k → F.obj ⟨k⟩)
    (hG : ∀ k, IsSeparatingFamily (G k)) :
    IsSeparatingFamily fun x : Σ k, S k => (fib F x.1 ⋙ ξ).obj (G x.1 x.2) := by
  obtain ⟨B⟩ := nonempty_smallBase F hF
  intro A Z f g h
  refine separating_total hF hT hX hξ hU B f g fun s a => ?_
  have := (hξ.1 s.1).2
  exact separating_map (fib F s.1 ⋙ ξ) (hG s.1) _ _ fun i b => by
    exact (Category.assoc _ _ _).symm.trans ((h ⟨s.1, i⟩ ((fib F s.1 ⋙ ξ).map b ≫ a)).trans
      (Category.assoc _ _ _))

include hF hT hX hU in
/-- ORG14LNb5gE-7017 (1:56:57) [prop], for one family `J₀` of objects of the first topos: if its
images generate all the topoi of the filtered diagram, its image generates the 2-colimit. -/
@[buffalo "ORG14LNb5gE-7017"]
theorem twoColimit_generates_of_initial {k₀ : K} (i : ∀ k, k₀ ⟶ k) {S : Type*}
    (G : S → F.obj ⟨k₀⟩)
    (hG : ∀ k, IsSeparatingFamily fun s => (F.map (i k).toLoc).toFunctor.obj (G s)) :
    IsSeparatingFamily fun s => (fib F k₀ ⋙ ξ).obj (G s) := by
  intro A Z f g h
  refine twoColimit_generates hF hT hX hξ hU _ hG f g fun x a => ?_
  have h1 : IsIso (ξ.map (cart (i x.1) (G x.2))) := hξ.2 _ (cocartesian_cart _ _)
  refine (cancel_epi (ξ.map (cart (i x.1) (G x.2)))).1 ?_
  exact (Category.assoc _ _ _).symm.trans ((h x.2 (ξ.map (cart (i x.1) (G x.2)) ≫ a)).trans
    (Category.assoc _ _ _))

end Buffalo.Topos.TwoColim
