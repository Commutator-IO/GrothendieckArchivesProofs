/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EtaleSpaces
import Grothendieck.Attr

/-!
# Buffalo, topos theory: inverse images, induced topoi and colimits read on étale spaces

What follows from the equivalence of the sheaves on a space with the étale spaces over it.

## Main results

* `pullbackIso`: `f^* Γ(E) ≅ Γ(X ×_Y E)`.
* `sheafOverEquiv`: for `E` étale over `Y`, `Sh(E) ≌ Sh(Y)/Γ(E)`; `sheafOverEquiv_forget_iso`
  reads the localization morphism `Sh(Y)/Γ(E) → Sh(Y)` as the map of spaces `E → Y`.
* `sigmaIsColimit`, `quotIsColimit`: the sheaf coproduct is the disjoint topological sum, the
  sheaf coequalizer is the topological quotient.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 2:04:10, 2:05:16, 3:54:35,
  5:41:31, 5:44:44, 10:23:20, and video `PqCQM3Pcl6Q`, 2:57:17
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology TypeCat

namespace Buffalo.Topos.Etale

open Buffalo.Topos.Part01

noncomputable section

variable {X Y : TopCat.{u}}

/-! ## Inverse images -/

/-- The base change of a morphism of étale spaces. -/
def pullMap (f : X ⟶ Y) {E E' : Et Y} (h : E ⟶ E') : pull f E ⟶ pull f E' :=
  Et.homMk
    (fun q => pullMk f E' ((pull f E).proj q) (Et.fn h (pullSnd f E q))
      ((pull_condition f E q).trans (Et.proj_fn h _).symm))
    (continuous_pullMk f E' (pull f E).continuous_proj
      ((Et.continuous_fn h).comp (continuous_pullSnd f E)) _) fun _ => rfl

/-- The base change of étale spaces along `f`, a functor. -/
def pullFunctor (f : X ⟶ Y) : Et Y ⥤ Et X where
  obj := pull f
  map := pullMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The morphism `Γ(E) → f_* Γ(X ×_Y E)` sending a section `s` to `x ↦ (x, s(f x))`. -/
def pullUnit (f : X ⟶ Y) (E : Et Y) : (secFunctor Y).obj E ⟶
    (TopCat.Sheaf.pushforward (Type u) f).obj ((secFunctor X).obj (pull f E)) :=
  ⟨pushHom f E (pull f E).obj (𝟙 _)⟩

/-- The canonical morphism `f^* Γ(E) → Γ(X ×_Y E)`. -/
def pullbackHom (f : X ⟶ Y) (E : Et Y) :
    (TopCat.Sheaf.pullback (Type u) f).obj ((secFunctor Y).obj E) ⟶
      (secFunctor X).obj (pull f E) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f).homEquiv _ _).symm (pullUnit f E)

lemma pullUnit_comp_bijective (f : X ⟶ Y) (E : Et Y) (E' : Et X) :
    Function.Bijective fun h : (secFunctor X).obj (pull f E) ⟶ (secFunctor X).obj E' =>
      pullUnit f E ≫ (TopCat.Sheaf.pushforward (Type u) f).map h := by
  let e : ((pull f E) ⟶ E') ≃ ((secFunctor X).obj (pull f E) ⟶ (secFunctor X).obj E') :=
    (Functor.FullyFaithful.ofFullyFaithful (secFunctor X)).homEquiv
  let e' : ((pull f E) ⟶ E') ≃ ((secFunctor Y).obj E ⟶
      (TopCat.Sheaf.pushforward (Type u) f).obj ((secFunctor X).obj E')) :=
    (InducedCategory.homEquiv.trans (homEquivPush f E E'.obj)).trans
      ⟨fun k => ⟨k⟩, fun k => k.hom, fun _ => rfl, fun _ => rfl⟩
  have : (fun h : (secFunctor X).obj (pull f E) ⟶ (secFunctor X).obj E' =>
      pullUnit f E ≫ (TopCat.Sheaf.pushforward (Type u) f).map h) = e.symm.trans e' := by
    funext h
    obtain ⟨k, rfl⟩ := e.surjective h
    change _ = e' (e.symm (e k))
    rw [e.symm_apply_apply]
    rfl
  rw [this]
  exact (e.symm.trans e').bijective

/-- URU5jgTvjhU-14075 (3:54:35) [prop] For sheaves viewed as étale spaces, the inverse image of
`G` by `f : X → Y` corresponds to the fibre product `X ×_Y G`: the canonical morphism
`f^* Γ(G) → Γ(X ×_Y G)` is an isomorphism. -/
@[buffalo "URU5jgTvjhU-14075"]
theorem isIso_pullbackHom (f : X ⟶ Y) (G : Et Y) : IsIso (pullbackHom f G) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro F
  let E' := (secFunctor X).objPreimage F
  let i : (secFunctor X).obj E' ≅ F := (secFunctor X).objObjPreimageIso F
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f
  have key : ∀ h : (secFunctor X).obj (pull f G) ⟶ (secFunctor X).obj E',
      adj.homEquiv _ _ (pullbackHom f G ≫ h) =
        pullUnit f G ≫ (TopCat.Sheaf.pushforward (Type u) f).map h := fun h => by
    rw [Adjunction.homEquiv_naturality_right, pullbackHom, Equiv.apply_symm_apply]
  have hb : Function.Bijective fun h : (secFunctor X).obj (pull f G) ⟶ (secFunctor X).obj E' =>
      pullbackHom f G ≫ h := by
    refine ((adj.homEquiv _ _).bijective.of_comp_iff' _).1 ?_
    exact (funext key : _ ∘ _ = _) ▸ pullUnit_comp_bijective f G E'
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · have : a ≫ i.inv = b ≫ i.inv := hb.1 (by
      simp only [← Category.assoc]
      exact congrArg (· ≫ i.inv) hab)
    exact (cancel_mono i.inv).1 this
  · obtain ⟨h, hh⟩ := hb.2 (k ≫ i.inv)
    refine ⟨h ≫ i.hom, ?_⟩
    have := congrArg (· ≫ i.hom) hh
    simpa using this

/-- `f^* Γ(G) ≅ Γ(X ×_Y G)`, for `G` étale over `Y`. -/
def pullbackIso (f : X ⟶ Y) (G : Et Y) :
    (TopCat.Sheaf.pullback (Type u) f).obj ((secFunctor Y).obj G) ≅
      (secFunctor X).obj (pull f G) :=
  have := isIso_pullbackHom f G
  asIso (pullbackHom f G)

/-- The inverse image of sheaves is the base change of étale spaces, as functors. -/
def pullbackNatIso (f : X ⟶ Y) :
    secFunctor Y ⋙ TopCat.Sheaf.pullback (Type u) f ≅ pullFunctor f ⋙ secFunctor X :=
  NatIso.ofComponents (pullbackIso f) fun {E E'} h => by
    change (TopCat.Sheaf.pullback (Type u) f).map ((secFunctor Y).map h) ≫ pullbackHom f E' =
      pullbackHom f E ≫ (secFunctor X).map (pullMap f h)
    apply ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, pullbackHom,
      pullbackHom, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-! ## Induced topoi -/

/-- The total space of an étale space, as an object of `TopCat`. -/
abbrev totTop (E : Et Y) : TopCat.{u} := E.obj.left

/-- The projection of an étale space, as a morphism of `TopCat`. -/
abbrev projTop (E : Et Y) : totTop E ⟶ Y := E.obj.hom

/-- An étale space `Z` over the total space of `E` is an étale space over `Y`. -/
def compEt (E : Et Y) (Z : Et (totTop E)) : Et Y :=
  Et.mk (fun z => E.proj (Z.proj z)) (E.isLocalHomeomorph.comp Z.isLocalHomeomorph)

/-- A map of étale spaces over the total space of `E`, seen over `Y`. -/
def compMap (E : Et Y) {Z Z' : Et (totTop E)} (h : Z ⟶ Z') : compEt E Z ⟶ compEt E Z' :=
  Et.homMk (E := compEt E Z) (E' := compEt E Z') (Et.fn (E := Z) (E' := Z') h)
    (Et.continuous_fn (E := Z) (E' := Z') h)
    fun z => congrArg E.proj (Et.proj_fn (E := Z) (E' := Z') h z)

/-- The projection of an étale space over the total space of `E`, seen over `Y`. -/
def compProj (E : Et Y) (Z : Et (totTop E)) : compEt E Z ⟶ E :=
  Et.homMk (E := compEt E Z) Z.proj Z.continuous_proj fun _ => rfl

/-- Étale spaces over the total space of `E` are étale spaces over `Y` with a map to `E`. -/
def sliceFunctor (E : Et Y) : Et (totTop E) ⥤ Over E where
  obj Z := Over.mk (compProj E Z)
  map {Z Z'} h := Over.homMk (compMap E h) (Et.hom_ext fun z => Et.proj_fn (E := Z) (E' := Z') h z)
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful_sliceFunctor (E : Et Y) : (sliceFunctor E).Faithful where
  map_injective {Z Z'} a b h := Et.hom_ext fun z => by
    have : compMap E a = compMap E b := congrArg (fun k => k.left) h
    exact congrArg (fun k : compEt E Z ⟶ compEt E Z' => Et.fn k z) this

/-- A map of étale spaces over `Y` and over `E` is a map over the total space of `E`. -/
def ofSlice (E : Et Y) (Z Z' : Et (totTop E)) (k : compEt E Z ⟶ compEt E Z')
    (h : k ≫ compProj E Z' = compProj E Z) : Z ⟶ Z' :=
  Et.homMk (E := Z) (E' := Z') (Et.fn (E := compEt E Z) (E' := compEt E Z') k)
    (Et.continuous_fn (E := compEt E Z) (E' := compEt E Z') k) fun z =>
    congrArg (fun l : compEt E Z ⟶ E => Et.fn l z) h

instance full_sliceFunctor (E : Et Y) : (sliceFunctor E).Full where
  map_surjective {Z Z'} k := ⟨ofSlice E Z Z' k.left (Over.w k), rfl⟩

instance essSurj_sliceFunctor (E : Et Y) : (sliceFunctor E).EssSurj where
  mem_essImage Z := by
    let Z' : Et (totTop E) := Et.mk (Et.fn Z.hom) (Et.isLocalHomeomorph_fn Z.hom)
    let i : compEt E Z' ⟶ Z.left := Et.homMk (E := compEt E Z') (E' := Z.left) id continuous_id
      fun z => (Et.proj_fn Z.hom z).symm
    let j : Z.left ⟶ compEt E Z' := Et.homMk (E := Z.left) (E' := compEt E Z') id continuous_id
      fun z => Et.proj_fn Z.hom z
    have hij : i ≫ j = 𝟙 _ := rfl
    have hji : j ≫ i = 𝟙 _ := rfl
    exact ⟨Z', ⟨Over.isoMk (f := Over.mk (compProj E Z')) ⟨i, j, hij, hji⟩ rfl⟩⟩

instance isEquivalence_sliceFunctor (E : Et Y) : (sliceFunctor E).IsEquivalence where

/-- The étale spaces over the total space of `E` are the étale spaces over `E`. -/
def sliceEquiv (E : Et Y) : Et (totTop E) ≌ Over E := (sliceFunctor E).asEquivalence

/-- URU5jgTvjhU-20491 (5:41:31) [prop] If `f : X → Y` is étale, `X` is an object of `Sh(Y)`,
its sheaf of sections, and `Sh(X)` is equivalent to `Sh(Y)/X`. (That a composite of étale maps is
étale is `compEt`.) -/
@[buffalo "URU5jgTvjhU-20491"]
def sheafOverEquiv (E : Et Y) :
    TopCat.Sheaf (Type u) (totTop E) ≌ Over ((secFunctor Y).obj E) :=
  (etaleEquivSheaf (totTop E)).symm.trans
    ((sliceEquiv E).trans (Over.postEquiv E (etaleEquivSheaf Y)))

/-- URU5jgTvjhU-37400 (10:23:20) [prop] `Sh(Y)/X ≃ Sh(X)` for `X` étale over `Y`, stated for a
local homeomorphism of topological spaces. -/
@[buffalo "URU5jgTvjhU-37400"]
theorem sheaf_over_etale (f : X ⟶ Y) (hf : IsLocalHomeomorph f.hom) :
    Nonempty (Over (sectionSheaf f.hom : TopCat.Sheaf (Type u) Y) ≌ TopCat.Sheaf (Type u) X) :=
  ⟨(sheafOverEquiv (Et.mk f.hom hf)).symm⟩

/-- Maps from an étale space `Z` over `E`, seen over `Y`, to `G`, are maps over `E` from `Z` to
the fibre product `E ×_Y G`. -/
def compEtAdj (E : Et Y) : sliceFunctor E ⋙ Over.forget E ⊣ pullFunctor (projTop E) :=
  Adjunction.mkOfHomEquiv
    { homEquiv Z G :=
        { toFun h := Et.homMk (E := Z) (E' := pull (projTop E) G)
            (fun z => pullMk (projTop E) G (Z.proj z) (Et.fn (E := compEt E Z) (E' := G) h z)
              (Et.proj_fn (E := compEt E Z) (E' := G) h z).symm)
            (continuous_pullMk _ _ Z.continuous_proj
              (Et.continuous_fn (E := compEt E Z) (E' := G) h) _) fun _ => rfl
          invFun k := Et.homMk (E := compEt E Z) (E' := G)
            (fun z => pullSnd (projTop E) G (Et.fn (E := Z) (E' := pull (projTop E) G) k z))
            ((continuous_pullSnd _ _).comp
              (Et.continuous_fn (E := Z) (E' := pull (projTop E) G) k)) fun z =>
              (pull_condition _ _ _).symm.trans
                (congrArg E.proj (Et.proj_fn (E := Z) (E' := pull (projTop E) G) k z))
          left_inv _ := rfl
          right_inv k := Et.hom_ext (E := Z) (E' := pull (projTop E) G) fun z =>
            pull_ext (Et.proj_fn (E := Z) (E' := pull (projTop E) G) k z).symm rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The functor `Sh(E) ≃ Sh(Y)/Γ(E) → Sh(Y)` is left adjoint to the inverse image by `E → Y`. -/
def sheafOverForgetAdj (E : Et Y) :
    (sheafOverEquiv E).functor ⋙ Over.forget _ ⊣ TopCat.Sheaf.pullback (Type u) (projTop E) :=
  (((etaleEquivSheaf (totTop E)).symm.toAdjunction.comp (compEtAdj E)).comp
    (etaleEquivSheaf Y).toAdjunction).ofNatIsoRight
    ((Functor.isoWhiskerLeft (etaleEquivSheaf Y).inverse (pullbackNatIso (projTop E))).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (etaleEquivSheaf Y).counitIso _ ≪≫ Functor.leftUnitor _)

/-- URU5jgTvjhU-20684 (5:44:44) [prop] If `f : X → Y` is étale, the inverse image `f^* G` is the
product `X × G` in `Sh(Y)`, seen as an object of `Sh(Y)/X`: through the equivalence of `Sh(X)` with
`Sh(Y)/X`, the functor `f^*` is `G ↦ (X × G → X)`. -/
@[buffalo "URU5jgTvjhU-20684"]
def pullbackIsoStar (E : Et Y) :
    TopCat.Sheaf.pullback (Type u) (projTop E) ⋙ (sheafOverEquiv E).functor ≅
      Over.star ((secFunctor Y).obj E) :=
  Adjunction.rightAdjointUniq
    (((sheafOverEquiv E).symm.toAdjunction.comp (sheafOverForgetAdj E)).ofNatIsoLeft
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (sheafOverEquiv E).counitIso _ ≪≫ Functor.leftUnitor _))
    (Over.forgetAdjStar _)

/-- PqCQM3Pcl6Q-10637 (2:57:17) [ex] For `S'` étale over `S`, the localization morphism
`Top(S)/S' → Top(S)`, whose inverse image is `F ↦ (S' × F → S')`, is the morphism induced by the map
of spaces `S' → S`: through the equivalence of `Top(S')` with `Top(S)/S'`, the inverse images
agree, and so do the direct images. -/
@[buffalo "PqCQM3Pcl6Q-10637"]
theorem localization_iso (E : Et Y) :
    Nonempty (Over.star ((secFunctor Y).obj E) ≅
      TopCat.Sheaf.pullback (Type u) (projTop E) ⋙ (sheafOverEquiv E).functor) ∧
    ∀ (R : Over ((secFunctor Y).obj E) ⥤ TopCat.Sheaf (Type u) Y),
      (Over.star ((secFunctor Y).obj E) ⊣ R) →
        Nonempty (R ≅ (sheafOverEquiv E).inverse ⋙ TopCat.Sheaf.pushforward (Type u) (projTop E)) :=
  ⟨⟨(pullbackIsoStar E).symm⟩, fun _ hR => ⟨Adjunction.rightAdjointUniq hR
    (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (projTop E)).comp
      (sheafOverEquiv E).toAdjunction).ofNatIsoLeft (pullbackIsoStar E))⟩⟩

/-! ## Colimits -/

section Sigma

variable {ι : Type u} (E : ι → Et X)

/-- The disjoint topological sum of a family of étale spaces. -/
def sigmaEt : Et X :=
  Et.mk (fun z : Σ i, (E i).Tot => (E z.1).proj z.2)
    (sigma_isLocalHomeomorph (fun i => (E i).proj) fun i => (E i).isLocalHomeomorph)

/-- The inclusion of a term in the disjoint sum. -/
def sigmaInj (i : ι) : E i ⟶ sigmaEt E :=
  Et.homMk (E' := sigmaEt E) (Sigma.mk (β := fun i => (E i).Tot) i)
    (continuous_sigmaMk (σ := fun i => (E i).Tot)) fun _ => rfl

/-- The map out of a disjoint sum defined by a family of maps. -/
def sigmaDesc {T : Et X} (h : ∀ i, E i ⟶ T) : sigmaEt E ⟶ T :=
  Et.homMk (E := sigmaEt E) (fun z : Σ i, (E i).Tot => Et.fn (h z.1) z.2)
    (continuous_sigma fun i => Et.continuous_fn (h i)) fun z => Et.proj_fn (h z.1) z.2

/-- The disjoint topological sum is the coproduct of étale spaces. -/
def sigmaIsColimitEt : IsColimit (Cofan.mk (sigmaEt E) (sigmaInj E)) :=
  Cofan.IsColimit.mk _ (fun s => sigmaDesc E s.inj) (fun _ _ => rfl)
    fun s m h => Et.hom_ext (E := sigmaEt E) (E' := s.pt) (by
      rintro ⟨i, e⟩
      exact congrArg (fun k : E i ⟶ s.pt => Et.fn k e) (h i))

instance preservesColimits_secFunctor {J : Type u} [Category.{u} J] (F : J ⥤ Et X) :
    PreservesColimit F (secFunctor X) :=
  (secFunctor X).asEquivalence.toAdjunction.leftAdjoint_preservesColimits
    |>.preservesColimitsOfShape.preservesColimit

/-- URU5jgTvjhU-7450 (2:04:10) [prop] In terms of étale spaces, the coproduct of a family of
sheaves is the disjoint topological sum: the sheaf of sections of `∐ E_i`, with the morphisms
induced by the inclusions, is a coproduct of the sheaves of sections of the `E_i`. -/
@[buffalo "URU5jgTvjhU-7450"]
def sigmaIsColimit : IsColimit (Cofan.mk ((secFunctor X).obj (sigmaEt E))
    fun i => (secFunctor X).map (sigmaInj E i)) :=
  isColimitCofanMkObjOfIsColimit (secFunctor X) _ _ (sigmaIsColimitEt E)

end Sigma

section Quot

variable {E E' : Et X} (a b : E ⟶ E')

/-- The quotient of an étale space `E'` by the relation generated by `a(e) ~ b(e)`. -/
def quotEt : Et X :=
  Et.mk _ (quot_isLocalHomeomorph E'.proj E'.isLocalHomeomorph (Et.fn a) (Et.fn b)
    (Et.continuous_fn a) (Et.continuous_fn b) (Et.isLocalHomeomorph_fn a).isOpenMap
    (Et.isLocalHomeomorph_fn b).isOpenMap fun e => (Et.proj_fn a e).trans (Et.proj_fn b e).symm)

/-- The projection on the quotient. -/
def quotPi : E' ⟶ quotEt a b :=
  Et.homMk (fun e => Quot.mk (Function.Coequalizer.Rel (Et.fn a) (Et.fn b)) e) continuous_quot_mk
    fun _ => rfl

lemma quot_condition : a ≫ quotPi a b = b ≫ quotPi a b :=
  Et.hom_ext fun e => Quot.sound (Function.Coequalizer.Rel.intro e)

/-- The topological quotient is the coequalizer of étale spaces. -/
def quotIsColimitEt : IsColimit (Cofork.ofπ (quotPi a b) (quot_condition a b)) :=
  Cofork.IsColimit.mk _ (fun s => Et.homMk (E := quotEt a b) (E' := s.pt)
      (Quot.lift (Et.fn s.π) (by
        rintro _ _ ⟨e⟩
        exact congrArg (fun k : E ⟶ s.pt => Et.fn k e) s.condition))
      (continuous_quot_lift _ (Et.continuous_fn s.π))
      (by rintro ⟨e⟩; exact Et.proj_fn s.π e))
    (fun _ => rfl)
    fun s m h => Et.hom_ext (by
      rintro ⟨e⟩
      exact congrArg (fun k : E' ⟶ s.pt => Et.fn k e) h)

/-- URU5jgTvjhU-7516 (2:05:16) [prop] The coequalizer of `F ⇉ G`, two morphisms of étale spaces
over `X`, is the quotient `G/R` by the generated relation, with the quotient topology: its sheaf
of sections is a coequalizer of the sheaves of sections. -/
@[buffalo "URU5jgTvjhU-7516"]
def quotIsColimit : IsColimit (Cofork.ofπ ((secFunctor X).map (quotPi a b))
    (by rw [← Functor.map_comp, ← Functor.map_comp, quot_condition]) :
      Cofork ((secFunctor X).map a) ((secFunctor X).map b)) :=
  isColimitCoforkMapOfIsColimit (secFunctor X) (quot_condition a b) (quotIsColimitEt a b)

end Quot

end

end Buffalo.Topos.Etale
