/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposDiaconescu
import Grothendieck.Attr

/-!
# Buffalo, topos theory: localization of a topos at a set of arrows

Let `R = Sh(C, J)` be a topos and `Σ` a set of arrows of `R`. The topos `R[Σ⁻¹]` is the subtopos
of the sheaves for the smallest topology finer than `J` for which the arrows of `Σ` become
isomorphisms.

## Main results

* `localizationEquiv`: the inverse images `R[Σ⁻¹] ⥤ E` correspond to the inverse images `R ⥤ E`
  which invert the arrows of `Σ`;
* `localization_essSurj`, `localization_generates`: every object of `R[Σ⁻¹]` is the image of an
  object of `R`, and the image of a generating family is generating;
* `preservesFiniteProducts_iff`: the preservation of the finite products as an axiom of
  invertibility of arrows;
* `map_eq_iff_isIso`: the equality of two arrows as an axiom of invertibility.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02

/-! ## Covering sieves for a functor -/

section Covers

variable {C : Type v} [SmallCategory C] {E : Type w} [Category.{v} E]

/-- The topology on `C` for which the covering sieves are those which are sent, with all their
pullbacks, to epimorphic families by the functor `F`. -/
def coverTopology (F : C ⥤ E) : GrothendieckTopology C where
  sieves X := {S | ∀ ⦃Y : C⦄ (f : Y ⟶ X) ⦃Z : E⦄ (g h : F.obj Y ⟶ Z),
    (∀ ⦃W : C⦄ (k : W ⟶ Y), S (k ≫ f) → F.map k ≫ g = F.map k ≫ h) → g = h}
  top_mem' X Y f Z g h H := by simpa using H (𝟙 Y) trivial
  pullback_stable' X Y S f hS Y' f' Z g h H := hS (f' ≫ f) g h fun W k hk =>
    H k (by rwa [Sieve.pullback_apply, Category.assoc])
  transitive' X S hS R hR Y f Z g h H := hS f g h fun W k hk => by
    refine hR hk (𝟙 W) _ _ fun V l hl => ?_
    rw [← Category.assoc, ← Category.assoc, ← F.map_comp]
    refine H (l ≫ k) ?_
    rwa [Category.comp_id, Sieve.pullback_apply, ← Category.assoc] at hl

lemma le_coverTopology_iff (J : GrothendieckTopology C) (F : C ⥤ E) :
    J ≤ coverTopology F ↔ SendsCovers J E F := by
  constructor
  · intro h X S hS Z g k H
    refine h X hS (𝟙 X) g k fun Y f hf => H f ?_
    rwa [Category.comp_id] at hf
  · intro h X S hS Y f Z g k H
    exact h (S.pullback f) (J.pullback_stable f hS) g k fun W l hl => H l hl

/-- A morphism `Q ⟶ yoneda.obj X` sent to an epimorphism by a functor with a right adjoint gives a
family of arrows to `X` sent to an epimorphic family. -/
lemma eq_of_epi_map (G : (Cᵒᵖ ⥤ Type v) ⥤ E) [G.IsLeftAdjoint] {X : C} {Q : Cᵒᵖ ⥤ Type v}
    (p : Q ⟶ yoneda.obj X) [Epi (G.map p)] {S : Sieve X}
    (hS : ∀ (Y : C) (q : yoneda.obj Y ⟶ Q) (f : Y ⟶ X), yoneda.map f = q ≫ p → S f)
    {Z : E} (g h : G.obj (yoneda.obj X) ⟶ Z)
    (H : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → G.map (yoneda.map f) ≫ g = G.map (yoneda.map f) ≫ h) :
    g = h := by
  rw [← cancel_epi (G.map p)]
  let adj := Adjunction.ofIsLeftAdjoint G
  apply (adj.homEquiv _ _).injective
  have key : ∀ (Y : C) (q : yoneda.obj Y ⟶ Q), q ≫ (adj.homEquiv _ _) (G.map p ≫ g) =
      q ≫ (adj.homEquiv _ _) (G.map p ≫ h) := fun Y q => by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, ← Category.assoc,
      ← Category.assoc, ← G.map_comp]
    obtain ⟨f, hf⟩ := yoneda.map_surjective (q ≫ p)
    rw [← hf, H f (hS Y q f hf)]
  refine NatTrans.ext (funext fun Y => ?_)
  ext q
  have := congrArg yonedaEquiv (key Y.unop (yonedaEquiv.symm q))
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at this

variable (G : (Cᵒᵖ ⥤ Type v) ⥤ E) [G.IsLeftAdjoint] [PreservesFiniteLimits G]
  {A B : Cᵒᵖ ⥤ Type v} (u : A ⟶ B) [IsIso (G.map u)]

include G in
lemma isLocallySurjective_coverTopology :
    Presheaf.IsLocallySurjective (coverTopology (yoneda ⋙ G)) u where
  imageSieve_mem {X} b Y f Z g h H := by
    have h1 := (IsPullback.of_hasPullback u (yonedaEquiv.symm (B.map f.op b))).map G
    have : IsIso (G.map (pullback.snd u (yonedaEquiv.symm (B.map f.op b)))) :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms E) h1 ‹IsIso (G.map u)›
    refine eq_of_epi_map G (pullback.snd u (yonedaEquiv.symm (B.map f.op b)))
      (S := (Presheaf.imageSieve u b).pullback f) (fun W q k hk => ?_) g h fun W k hk => H k hk
    refine ⟨yonedaEquiv (q ≫ pullback.fst _ _), ?_⟩
    change u.app (op W) (yonedaEquiv (q ≫ pullback.fst _ _)) = B.map (k ≫ f).op b
    rw [← yonedaEquiv_comp, Category.assoc, pullback.condition, ← Category.assoc, ← hk,
      ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (B.map_comp f.op k.op) b).symm

include G in
lemma isLocallyInjective_coverTopology :
    Presheaf.IsLocallyInjective (coverTopology (yoneda ⋙ G)) u where
  equalizerSieve_mem {X} a a' haa' Y f Z g h H := by
    let α := yonedaEquiv.symm (A.map f.op a)
    let α' := yonedaEquiv.symm (A.map f.op a')
    have h1 : α ≫ u = α' ≫ u := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply u f.op a).trans ((congrArg (B.map f.op) haa').trans
        (NatTrans.naturality_apply u f.op a').symm))
    have h2 : G.map α = G.map α' := by
      rw [← cancel_mono (G.map u), ← G.map_comp, ← G.map_comp, h1]
    have : IsIso (G.map (equalizer.ι α α')) := isIso_limit_cone_parallelPair_of_eq h2
      (isLimitForkMapOfIsLimit G _ (equalizerIsEqualizer α α'))
    refine eq_of_epi_map G (equalizer.ι α α')
      (S := (Presheaf.equalizerSieve a a').pullback f) (fun W q k hk => ?_) g h fun W k hk => H k hk
    change A.map (k ≫ f).op a = A.map (k ≫ f).op a'
    have h3 : yoneda.map k ≫ α = yoneda.map k ≫ α' := by
      rw [hk, Category.assoc, Category.assoc, equalizer.condition]
    have h4 := congrArg yonedaEquiv h3
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h4
    exact (ConcreteCategory.congr_hom (A.map_comp f.op k.op) a).trans
      (h4.trans (ConcreteCategory.congr_hom (A.map_comp f.op k.op) a').symm)

end Covers

/-! ## The localization -/

section Localization

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
  (Sig : MorphismProperty (Sheaf J (Type v)))

/-- The smallest topology finer than `J` for which the arrows of `Σ` induce isomorphisms of the
associated sheaves. -/
def locTopology : GrothendieckTopology C :=
  sInf {K | J ≤ K ∧ ∀ ⦃A B : Sheaf J (Type v)⦄ (u : A ⟶ B), Sig u → K.W u.hom}

lemma le_locTopology : J ≤ locTopology J Sig := le_sInf fun _ h => h.1

lemma locTopology_W ⦃A B : Sheaf J (Type v)⦄ (u : A ⟶ B) (hu : Sig u) :
    (locTopology J Sig).W u.hom := by
  refine (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
    ⟨⟨fun {X} a b hab => ?_⟩, ⟨fun b => ?_⟩⟩
  · refine (GrothendieckTopology.mem_sInf _ _).2 fun K hK => ?_
    have := ((GrothendieckTopology.W_iff_isLocallyBijective _ _).1 (hK.2 u hu)).1
    exact Presheaf.equalizerSieve_mem K u.hom a b hab
  · refine (GrothendieckTopology.mem_sInf _ _).2 fun K hK => ?_
    have := ((GrothendieckTopology.W_iff_isLocallyBijective _ _).1 (hK.2 u hu)).2
    exact Presheaf.imageSieve_mem K u.hom b

/-- The localization functor `R ⥤ R[Σ⁻¹]`. -/
noncomputable abbrev locFunctor : Sheaf J (Type v) ⥤ Sheaf (locTopology J Sig) (Type v) :=
  sheafToPresheaf J (Type v) ⋙ presheafToSheaf (locTopology J Sig) (Type v)

lemma locFunctor_inverts : Sig.IsInvertedBy (locFunctor J Sig) := fun _ _ u hu =>
  (GrothendieckTopology.W_iff _ _).1 (locTopology_W J Sig u hu)

/-- ORG14LNb5gE-6100 (1:41:40) [prop], first half: every object of `R[Σ⁻¹]` is the image of an
object of `R`. -/
@[buffalo "ORG14LNb5gE-6100"]
theorem localization_essSurj : (locFunctor J Sig).EssSurj where
  mem_essImage F := ⟨(LeanPool.ToposTheoreticBridges.sheafInclusionOfLE
      (le_locTopology J Sig)).obj F,
    ⟨(asIso (sheafificationAdjunction (locTopology J Sig) (Type v)).counit).app F⟩⟩

/-- ORG14LNb5gE-6100 (1:41:40) [prop], second half: the image in `R[Σ⁻¹]` of a generating family of
`R` is a generating family. -/
@[buffalo "ORG14LNb5gE-6100"]
theorem localization_generates {ι : Type*} (K : ι → Sheaf J (Type v))
    (hK : IsSeparatingFamily K) : IsSeparatingFamily fun i => (locFunctor J Sig).obj (K i) := by
  let adj := LeanPool.ToposTheoreticBridges.sheafInclusionOfLEAdjunction (le_locTopology J Sig)
  intro A B f g h
  have h1 := hK ((LeanPool.ToposTheoreticBridges.sheafInclusionOfLE _).map f)
    ((LeanPool.ToposTheoreticBridges.sheafInclusionOfLE _).map g) fun i a => by
      have h2 := congrArg (adj.homEquiv _ _) (h i ((adj.homEquiv _ _).symm a))
      rwa [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right,
        Equiv.apply_symm_apply] at h2
  exact ObjectProperty.hom_ext _ (congrArg (fun k => k.hom) h1)

variable (E : Type w) [Category.{v} E]

/-- The inverse images `R ⥤ E` which invert the arrows of `Σ`. -/
def InvImInverting : ObjectProperty (InvIm (Sheaf J (Type v)) E) :=
  fun G => Sig.IsInvertedBy G.obj

variable {E}

theorem invImSub_locTopology (hE : IsGiraudTopos E) :
    InvImSub E J (locTopology J Sig) = InvImInverting J Sig E := by
  funext G
  refine propext ⟨fun hG A B u hu => ?_, fun hG => ?_⟩
  · have := subtoposRestrict_isEquivalence (le_locTopology J Sig) hE
    let G' : (InvImSub E J (locTopology J Sig)).FullSubcategory := ⟨G, hG⟩
    let F := (subtoposRestrict (le_locTopology J Sig) E).objPreimage G'
    let e : locFunctor J Sig ⋙ F.obj ≅ G.obj := (IsInverseImage _ _).ι.mapIso
      ((InvImSub E J (locTopology J Sig)).ι.mapIso
        ((subtoposRestrict (le_locTopology J Sig) E).objObjPreimageIso G'))
    have h1 := locFunctor_inverts J Sig u hu
    exact (NatIso.isIso_map_iff e u).1 (inferInstanceAs (IsIso (F.obj.map _)))
  · let a := presheafToSheaf J (Type v)
    have h1 := G.property.1
    have h2 := G.property.2
    have : a.IsLeftAdjoint := (sheafificationAdjunction J (Type v)).isLeftAdjoint
    have : PreservesFiniteLimits (a ⋙ G.obj) := comp_preservesFiniteLimits _ _
    refine (le_coverTopology_iff _ _).1 (sInf_le ⟨?_, fun A B u hu => ?_⟩)
    · exact (le_coverTopology_iff _ _).2 ((genObj_sendsCovers J).comp J G.obj)
    · have h3 : IsIso (G.obj.map u) := hG u hu
      have h4 : IsIso ((a ⋙ G.obj).map u.hom) :=
        (NatIso.isIso_map_iff (Functor.isoWhiskerRight
          (asIso (sheafificationAdjunction J (Type v)).counit) G.obj) u).2 h3
      exact (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
        ⟨isLocallyInjective_coverTopology (a ⋙ G.obj) u.hom,
          isLocallySurjective_coverTopology (a ⋙ G.obj) u.hom⟩

/-- ORG14LNb5gE-6100 (1:41:40) [prop], the localization: for `R = Sh(C, J)` a topos and `Σ` a set of
arrows of `R`, the subtopos `R[Σ⁻¹]` of `R` represents the inverse images out of `R` which invert
the arrows of `Σ`. -/
@[buffalo "ORG14LNb5gE-6100"]
noncomputable def localizationEquiv (hE : IsGiraudTopos E) :
    InvIm (Sheaf (locTopology J Sig) (Type v)) E ≌ (InvImInverting J Sig E).FullSubcategory :=
  have := subtoposRestrict_isEquivalence (le_locTopology J Sig) hE
  (subtoposRestrict (le_locTopology J Sig) E).asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr (invImSub_locTopology J Sig hE))

end Localization

/-! ## Axioms -/

section Axioms

variable {R : Type*} [Category* R] {E : Type*} [Category* E]

/-- ORG14LNb5gE-8191 (2:16:31) [prop] The preservation of the finite products is an axiom of
invertibility of arrows: a functor `F` commutes with them if and only if the canonical arrows
`F(X × Y) → F(X) × F(Y)` and `F(1) → 1` are isomorphisms. -/
@[buffalo "ORG14LNb5gE-8191"]
theorem preservesFiniteProducts_iff [HasFiniteProducts R] [HasFiniteProducts E] (F : R ⥤ E) :
    PreservesFiniteProducts F ↔
      IsIso (terminalComparison F) ∧ ∀ X Y : R, IsIso (prodComparison F X Y) := by
  constructor
  · intro h
    exact ⟨inferInstance, fun X Y => inferInstance⟩
  · rintro ⟨h1, h2⟩
    have := PreservesTerminal.of_iso_comparison F
    have := preservesLimitsOfShape_pempty_of_preservesTerminal F
    have : PreservesLimitsOfShape (Discrete WalkingPair) F := by
      have (X Y : R) : PreservesLimit (pair X Y) F :=
        PreservesLimitPair.of_iso_prod_comparison F X Y
      exact ⟨fun {K} => preservesLimit_of_iso_diagram F (diagramIsoPair K).symm⟩
    exact .of_preserves_binary_and_terminal F

/-- ORG14LNb5gE-8191 (2:16:31) [prop], the arrow of constructions: `F(X × Y) → F(X) × F(Y)` is
natural in the realisation `F`. -/
@[buffalo "ORG14LNb5gE-8191"]
theorem prodComparison_natural [HasFiniteProducts R] [HasFiniteProducts E] {F F' : R ⥤ E}
    (α : F ⟶ F') (X Y : R) :
    α.app (X ⨯ Y) ≫ prodComparison F' X Y =
      prodComparison F X Y ≫ prod.map (α.app X) (α.app Y) := by
  ext <;> simp

/-- ORG14LNb5gE-8514 (2:21:54) [prop], second half: for a functor `F` commuting with the finite
limits, the axiom `F(u) = F(v)` amounts to the axiom that `F` inverts the kernel
`Ker(u, v) → X`. -/
@[buffalo "ORG14LNb5gE-8514"]
theorem map_eq_iff_isIso [HasFiniteLimits R] (F : R ⥤ E) [PreservesFiniteLimits F] {X Y : R}
    (u v : X ⟶ Y) : F.map u = F.map v ↔ IsIso (F.map (equalizer.ι u v)) := by
  constructor
  · intro h
    exact isIso_limit_cone_parallelPair_of_eq h
      (isLimitForkMapOfIsLimit F _ (equalizerIsEqualizer u v))
  · intro h
    rw [← cancel_epi (F.map (equalizer.ι u v)), ← F.map_comp, ← F.map_comp, equalizer.condition]

end Axioms

end Buffalo.Topos.Classify
