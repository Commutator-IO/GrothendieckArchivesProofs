/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposTwoColimitGenerates
import Grothendieck.Attr

/-!
# Buffalo, topos theory: generators after the adjunction of arrows and axioms

Let `R` be a topos. A topos `R'` is deduced from `R` by a step of the construction of the algebraic
theories if it is universal for the inverse images out of `R` together with given arrows between the
images of given objects, and which invert given arrows of `R`. This file gives a criterion for a
family of objects to generate `R'`.

## Main definitions

* `IsStep F S T u Sig`: `F : R ⥤ R'` is the universal inverse image which inverts the arrows of
  `Sig`, with arrows `u h : F(S h) ⟶ F(T h)`.

## Main results

* `reflects_isos_of_imageTopology`: the functor from the sheaves on a site, for the topology defined
  by a left exact functor to a topos, reflects the isomorphisms;
* `separating_of_retract`: the images of the site generate if this functor has a section;
* `IsStep.separating`: the values of a left exact functor `M : D ⥤ R'` generate `R'` if the images
  of a small generating full subcategory of `R` and the arrows `u h` come from `D`.

The statements are ours; they are used to repair three entries of the index.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-! ## The steps -/

section Def

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R']

/-- A step of the construction of the algebraic theories: `F : R ⥤ R'` is the universal inverse
image functor, for the topoi, which inverts the arrows of `Sig` (the axioms) and which is given with
arrows `u h` from `F(S h)` to `F(T h)`. To equalize two arrows is to invert the inclusion of their
kernel. -/
structure IsStep (F : R ⥤ R') {H : Type v} (S T : H → R) (u : ∀ h, F.obj (S h) ⟶ F.obj (T h))
    (Sig : MorphismProperty R) : Prop where
  isInverseImage : IsInverseImage R R' F
  inverts : Sig.IsInvertedBy F
  exists_lift : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ G : InvIm R E,
    Sig.IsInvertedBy G.obj → ∀ t : ∀ h, G.obj.obj (S h) ⟶ G.obj.obj (T h),
      ∃ (G' : InvIm R' E) (e : F ⋙ G'.obj ≅ G.obj),
        ∀ h, G'.obj.map (u h) ≫ e.hom.app (T h) = e.hom.app (S h) ≫ t h
  exists_map : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ (G₁ G₂ : InvIm R' E)
    (a : F ⋙ G₁.obj ⟶ F ⋙ G₂.obj),
      (∀ h, G₁.obj.map (u h) ≫ a.app (T h) = a.app (S h) ≫ G₂.obj.map (u h)) →
        ∃ b : G₁.obj ⟶ G₂.obj, Functor.whiskerLeft F b = a
  map_ext : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ {G₁ G₂ : InvIm R' E}
    (b b' : G₁.obj ⟶ G₂.obj), Functor.whiskerLeft F b = Functor.whiskerLeft F b' → b = b'

variable {F : R ⥤ R'} {H : Type v} {S T : H → R} {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)}
  {Sig : MorphismProperty R}

/-- An isomorphism between the restrictions, compatible with the arrows which are added, comes from
an isomorphism. -/
lemma IsStep.exists_iso (hF : IsStep F S T u Sig) {E : Type (v + 1)} [Category.{v} E]
    (hE : IsGiraudTopos E) (G₁ G₂ : InvIm R' E) (a : F ⋙ G₁.obj ≅ F ⋙ G₂.obj)
    (ha : ∀ h, G₁.obj.map (u h) ≫ a.hom.app (T h) = a.hom.app (S h) ≫ G₂.obj.map (u h)) :
    Nonempty (G₁.obj ≅ G₂.obj) := by
  obtain ⟨b, hb⟩ := hF.exists_map hE G₁ G₂ a.hom ha
  obtain ⟨b', hb'⟩ := hF.exists_map hE G₂ G₁ a.inv fun h => by
    rw [← cancel_mono (a.hom.app (T h)), Category.assoc, Category.assoc, ha,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id (G₂.obj.map (u h))
  refine ⟨⟨b, b', hF.map_ext hE (G₁ := G₁) (G₂ := G₁) _ _ ?_,
    hF.map_ext hE (G₁ := G₂) (G₂ := G₂) _ _ ?_⟩⟩
  · rw [Functor.whiskerLeft_comp, hb, hb', Iso.hom_inv_id, Functor.whiskerLeft_id']
  · rw [Functor.whiskerLeft_comp, hb, hb', Iso.inv_hom_id, Functor.whiskerLeft_id']

end Def

/-! ## Sheaves for the topology defined by a functor -/

section Image

variable {X : Type (v + 1)} [Category.{v} X] (hX : IsGiraudTopos X) {D : Type v} [SmallCategory D]
  [HasFiniteLimits D] (M : D ⥤ X) [PreservesFiniteLimits M]
  {G : Sheaf (imageTopology hX M) (Type v) ⥤ X} (hG : IsInverseImage _ _ G)
  (γ : genObj (imageTopology hX M) ⋙ G ≅ M)

include hG γ in
/-- The functor from the sheaves on `D`, for the topology defined by `M`, to `X`, which extends `M`,
reflects the isomorphisms. -/
theorem reflects_isos_of_imageTopology {A B : Sheaf (imageTopology hX M) (Type v)} (f : A ⟶ B)
    [IsIso (G.map f)] : IsIso f := by
  have := hX.finiteLimits
  have := hG.1
  have := hG.2
  let τ := imageTopology hX M
  let a := presheafToSheaf τ (Type v)
  have : a.IsLeftAdjoint := (sheafificationAdjunction τ (Type v)).isLeftAdjoint
  let ε := (sheafificationAdjunction τ (Type v)).counit
  have h1 : a.map f.hom ≫ ε.app B = ε.app A ≫ f := ε.naturality f
  have h2 : a.map f.hom = ε.app A ≫ f ≫ inv (ε.app B) := by
    rw [← Category.assoc, ← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : PreservesFiniteLimits (a ⋙ G) := comp_preservesFiniteLimits _ _
  have h3 : IsIso ((a ⋙ G).map f.hom) := by
    rw [Functor.comp_map, h2, G.map_comp, G.map_comp]
    infer_instance
  have h4 : coverTopology (yoneda ⋙ a ⋙ G) ≤ τ := by
    intro d S hS Z g h H
    rw [← cancel_epi (γ.hom.app d)]
    refine hS (𝟙 d) _ _ fun W k hk => ?_
    rw [Category.comp_id] at hk
    have h5 : (yoneda ⋙ a ⋙ G).map k ≫ γ.hom.app d = γ.hom.app W ≫ M.map k :=
      γ.hom.naturality k
    refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ g) h5).trans ?_).trans
      ((congrArg (· ≫ h) h5).symm.trans (Category.assoc _ _ _)))
    rw [Category.assoc, Category.assoc, H k hk]
  have h6 : τ.W f.hom := (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
    ⟨⟨fun x y h => h4 _ ((isLocallyInjective_coverTopology (a ⋙ G) f.hom).equalizerSieve_mem
      x y h)⟩, ⟨fun y => h4 _
        ((isLocallySurjective_coverTopology (a ⋙ G) f.hom).imageSieve_mem y)⟩⟩
  have h7 : IsIso (a.map f.hom) := (GrothendieckTopology.W_iff _ _).1 h6
  have h8 : f = inv (ε.app A) ≫ a.map f.hom ≫ ε.app B := by rw [h1, IsIso.inv_hom_id_assoc]
  rw [h8]
  infer_instance

include hG γ in
/-- If the functor from the sheaves on `D` to `X` has a section, then the values of `M` generate
`X`. -/
theorem separating_of_retract (K : X ⥤ Sheaf (imageTopology hX M) (Type v)) (ω : K ⋙ G ≅ 𝟭 X) :
    IsSeparatingFamily M.obj := by
  intro A Z f g h
  rw [← cancel_epi (ω.hom.app A)]
  have := hG.2
  refine separating_map G (separating_genObj (imageTopology hX M)) _ _ fun c a => ?_
  rw [← cancel_epi (γ.inv.app c)]
  simpa only [Category.assoc] using h c (γ.inv.app c ≫ G.map a ≫ ω.hom.app A)

end Image

/-! ## The criterion -/

section Criterion

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {F : R ⥤ R'} {H : Type v}
  {S T : H → R} {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} {Sig : MorphismProperty R}

lemma square_aux {E : Type*} [Category* E] {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₄ B₅ M₂ M₃ : E}
    {a : A₀ ⟶ A₁} {k : A₁ ⟶ A₂} {y : A₂ ⟶ A₃} {k' : A₃ ⟶ A₄} {b : A₄ ⟶ A₅} {θ₅ : A₅ ⟶ B₅}
    {θ₄ : A₄ ⟶ B₄} {f₄ : B₄ ⟶ B₅} {k₄ : A₄ ⟶ A₃} {γ₃ : A₃ ⟶ M₃} {φ₃ : M₃ ⟶ B₄} {γ₂ : A₂ ⟶ M₂}
    {m : M₂ ⟶ M₃} {φ₂ : M₂ ⟶ B₁} {f₁ : B₁ ⟶ B₀} {θ₁ : A₁ ⟶ B₁} {θ₀ : A₀ ⟶ B₀} {u : B₀ ⟶ B₅}
    (h1 : b ≫ θ₅ = θ₄ ≫ f₄) (h2 : θ₄ = k₄ ≫ γ₃ ≫ φ₃) (h3 : k' ≫ k₄ = 𝟙 _)
    (h4 : y ≫ γ₃ = γ₂ ≫ m) (h5 : m ≫ φ₃ ≫ f₄ = φ₂ ≫ f₁ ≫ u) (h6 : θ₁ = k ≫ γ₂ ≫ φ₂)
    (h7 : a ≫ θ₁ ≫ f₁ = θ₀) : (a ≫ k ≫ y ≫ k' ≫ b) ≫ θ₅ = θ₀ ≫ u := by
  subst h2 h6 h7
  simp only [Category.assoc, h1]
  rw [reassoc_of% h3, reassoc_of% h4, h5]

/-- Let `R'` be deduced from `R` by the adjunction of arrows `u h` and of axioms. Let `C` be a small
generating full subcategory of `R` with finite limits, which contains the sources and the targets
of the arrows which are added. Let `D` be a small category with finite limits and let `M : D ⥤ R'`
be left exact. If the images of the arrows of `C` and the arrows `u h` come from `D`, then the
values of `M` generate `R'`. -/
theorem IsStep.separating (hF : IsStep F S T u Sig) (hR : IsGiraudTopos R) (hR' : IsGiraudTopos R')
    {C : Type v} [SmallCategory C] [HasFiniteLimits C] {i : C ⥤ R} [i.Full] [i.Faithful]
    [PreservesFiniteLimits i]
    (hi : Generates i) {s t : H → C} (es : ∀ h, i.obj (s h) ≅ S h) (et : ∀ h, i.obj (t h) ≅ T h)
    {D : Type v} [SmallCategory D] [HasFiniteLimits D] (j : C ⥤ D)
    (M : D ⥤ R') [PreservesFiniteLimits M] (φ : j ⋙ M ≅ i ⋙ F)
    (w : ∀ h, j.obj (s h) ⟶ j.obj (t h))
    (hw : ∀ h, M.map (w h) ≫ φ.hom.app (t h) ≫ F.map (et h).hom =
      φ.hom.app (s h) ≫ F.map (es h).hom ≫ u h) : IsSeparatingFamily M.obj := by
  have := hR.finiteLimits
  have hR₀ := isGiraudTopos_iff.1 hR
  let τ := imageTopology hR' M
  have hY : IsGiraudTopos (Sheaf τ (Type v)) := sheaf_isGiraudTopos _
  obtain ⟨G, hG, ⟨γ⟩⟩ := exists_extension τ hR' (F := M)
    ⟨inferInstance, fun _ S hS _ g h H => hS g h H⟩
  have := hG.1
  let F' : InvIm R R' := ⟨F, hF.isInverseImage⟩
  -- the functor from `R` to the sheaves
  have hN : LexCont (giraudTopology hR₀ hi) (Sheaf τ (Type v)) (j ⋙ genObj τ) := by
    have hj : PreservesFiniteLimits (j ⋙ genObj τ) := by
      have h2 : PreservesFiniteLimits (i ⋙ F) :=
        have := hF.isInverseImage.1
        comp_preservesFiniteLimits _ _
      have h3 : PreservesFiniteLimits ((j ⋙ genObj τ) ⋙ G) :=
        preservesFiniteLimits_of_natIso (Functor.isoWhiskerLeft j γ ≪≫ φ).symm
      have h4 : G.ReflectsIsomorphisms :=
        ⟨fun f _ => reflects_isos_of_imageTopology hR' M hG γ f⟩
      have := hY.finiteLimits
      refine ⟨fun S _ _ => ?_⟩
      have := h3.preservesFiniteLimits S
      have : ReflectsLimitsOfShape S G := reflectsLimitsOfShape_of_reflectsIsomorphisms
      exact preservesLimitsOfShape_of_reflects_of_preserves _ G
    refine ⟨hj, fun c S hS Z g h H => ?_⟩
    have h1 : S.functorPushforward j ∈ τ (j.obj c) := by
      intro Z' g' h' H'
      refine ((restrict_lexCont hR₀ hi R' F').2.of_iso _ φ.symm) S hS g' h' fun y f hf => ?_
      exact H' _ (Sieve.image_mem_functorPushforward _ _ hf)
    refine genObj_sendsCovers τ _ h1 g h ?_
    rintro y _ ⟨z, f, r, hf, rfl⟩
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (H f hf)
  have := restrictTo_isEquivalence hR₀ hi hY
  obtain ⟨F₀, ⟨κ'⟩⟩ := Functor.EssSurj.mem_essImage (F := restrictTo hR₀ hi (Sheaf τ (Type v)))
    ⟨_, hN⟩
  let κ : i ⋙ F₀.obj ≅ j ⋙ genObj τ := (ObjectProperty.ι _).mapIso κ'
  have := restrictTo_isEquivalence hR₀ hi hR'
  let F₁ : InvIm R R' := ⟨F₀.obj ⋙ G, isInverseImage_comp F₀.property hG⟩
  let θ₀ : i ⋙ F₀.obj ⋙ G ≅ i ⋙ F :=
    Functor.isoWhiskerRight κ G ≪≫ Functor.isoWhiskerLeft j γ ≪≫ φ
  let θ' : F₁ ≅ F' := (restrictTo hR₀ hi R').preimageIso (ObjectProperty.isoMk _ θ₀)
  let θ : F₀.obj ⋙ G ≅ F := (ObjectProperty.ι _).mapIso θ'
  have hθ (c : C) : θ.hom.app (i.obj c) =
      G.map (κ.hom.app c) ≫ γ.hom.app (j.obj c) ≫ φ.hom.app c := by
    have h1 : (restrictTo hR₀ hi R').map θ'.hom = (ObjectProperty.isoMk _ θ₀).hom :=
      (restrictTo hR₀ hi R').map_preimage _
    exact congrArg (fun z => z.hom.app c) h1
  have hinv : Sig.IsInvertedBy F₀.obj := fun A B σ hσ => by
    have h1 : IsIso (G.map (F₀.obj.map σ)) := by
      have := hF.inverts σ hσ
      have h2 : (F₀.obj ⋙ G).map σ = θ.hom.app A ≫ F.map σ ≫ θ.inv.app B := by
        rw [← Category.assoc, ← θ.hom.naturality, Category.assoc, Iso.hom_inv_id_app]
        exact (Category.comp_id _).symm
      have h3 : IsIso ((F₀.obj ⋙ G).map σ) := by
        rw [h2]
        infer_instance
      exact h3
    exact reflects_isos_of_imageTopology hR' M hG γ _
  let r (h : H) : F₀.obj.obj (S h) ⟶ F₀.obj.obj (T h) := F₀.obj.map (es h).inv ≫
    κ.hom.app (s h) ≫ (genObj τ).map (w h) ≫ κ.inv.app (t h) ≫ F₀.obj.map (et h).hom
  have hr (h : H) : G.map (r h) ≫ θ.hom.app (T h) = θ.hom.app (S h) ≫ u h := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (square_aux (a := G.map (F₀.obj.map (es h).inv))
      (k' := G.map (κ.inv.app (t h))) (θ.hom.naturality (et h).hom) (hθ (t h)) ?_
      (γ.hom.naturality (w h)) (hw h) (hθ (s h)) ?_)
    · exact (G.map_comp _ _).trans (congrArg (_ ≫ ·) ((G.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _))))))
    · rw [← G.map_comp, Iso.inv_hom_id_app, G.map_id]
    · have h1 : (F₀.obj ⋙ G).map (es h).hom ≫ θ.hom.app (S h) = θ.hom.app _ ≫ F.map (es h).hom :=
        θ.hom.naturality (es h).hom
      rw [← h1, ← Category.assoc]
      have h2 : G.map (F₀.obj.map (es h).inv) ≫ (F₀.obj ⋙ G).map (es h).hom = 𝟙 _ := by
        rw [Functor.comp_map, ← G.map_comp, ← F₀.obj.map_comp, Iso.inv_hom_id, F₀.obj.map_id,
          G.map_id]
      exact (congrArg (· ≫ _) h2).trans (Category.id_comp _)
  obtain ⟨K, e, he⟩ := hF.exists_lift hY F₀ hinv r
  let K₁ : InvIm R' R' := ⟨K.obj ⋙ G, isInverseImage_comp K.property hG⟩
  let I : InvIm R' R' := ⟨𝟭 R', ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨ω⟩ := hF.exists_iso hR' K₁ I (Functor.isoWhiskerRight e G ≪≫ θ) fun h => by
    have h1 : G.map (K.obj.map (u h)) ≫ G.map (e.hom.app (T h)) =
        G.map (e.hom.app (S h)) ≫ G.map (r h) := by rw [← G.map_comp, he, G.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.hom.app (T h)) h1).trans ?_)
    rw [Category.assoc, hr]
    exact (Category.assoc _ _ _).symm
  exact separating_of_retract hR' M hG γ K.obj ω

end Criterion

end Buffalo.Topos.Step
