/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGiraudConverse
public import Buffalo.CategoryTheory.ToposRepresentability
public import Buffalo.CategoryTheory.ClassifyingTopoi
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the functors represented by a topos

For two topoi `R` and `E`, let `InvIm R E` be the category of the functors `R ⥤ E` commuting with
colimits and finite limits: it is opposite to the category of the morphisms of topoi `E → R`. For a
site `(C, J)` with finite limits, `InvIm (Sh(C, J)) E` is the category of the left exact functors
`C ⥤ E` sending the covering families to epimorphic families. This is proved for every category `E`
satisfying Giraud's axioms. The existence of the extension is taken from lean-pool's library on
classifying topoi, where it is proved for the categories of sheaves on a site.

## Main results

* `topMorEquivalence`: `Homtop(E, R)ᵒᵖ ≌ InvIm R E`;
* `sheafClassifies`: the functors represented by `Sh(C, J)`;
* `sheafUniversal`: ... among the functors represented by `Ĉ`, for any site;
* `presheafClassifies`, `isFlatFunctor_iff`: the case of `Ĉ`;
* `restrictTo_isEquivalence`: the case of an arbitrary topos with a small generating full
  subcategory stable under finite limits;
* `existsUnique_topology`, `subtoposRestrict_isEquivalence`, `subtopos_isLUB_isGLB`: the subtopoi.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 1:06:58–1:19:23 and 3:10:03
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Exactness

/-! ## The categories of inverse images -/

section InvIm

variable (R : Type*) [Category* R] (E : Type*) [Category* E]

/-- The functors which are the inverse image of a morphism of topoi `E → R`: the left exact ones
with a right adjoint. -/
def IsInverseImage : ObjectProperty (R ⥤ E) := fun F => PreservesFiniteLimits F ∧ F.IsLeftAdjoint

/-- The category of the inverse images of the morphisms of topoi `E → R`, with the natural
transformations. -/
abbrev InvIm := (IsInverseImage R E).FullSubcategory

/-- The category of the morphisms of topoi `E → R` is opposite to that of their inverse images. -/
def topMorToInvIm : (TopMor E R)ᵒᵖ ⥤ InvIm R E where
  obj f := ⟨f.unop.inv, f.unop.lex, f.unop.adj.isLeftAdjoint⟩
  map {f g} α := ObjectProperty.homMk (TopMor.homEquivInv g.unop f.unop α.unop)
  map_id f := by
    ext1
    exact conjugateEquiv_symm_id _
  map_comp {f g h} α β := by
    ext1
    exact (conjugateEquiv_symm_comp h.unop.adj g.unop.adj f.unop.adj β.unop α.unop).symm

instance : (topMorToInvIm R E).IsEquivalence where
  faithful := ⟨fun {f g} α β h => Quiver.Hom.unop_inj
    ((TopMor.homEquivInv g.unop f.unop).injective (congrArg (fun k => k.hom) h))⟩
  full := ⟨fun {f g} α => ⟨((TopMor.homEquivInv g.unop f.unop).symm α.hom).op, by
    ext1
    exact (TopMor.homEquivInv g.unop f.unop).apply_symm_apply _⟩⟩
  essSurj := ⟨fun F => by
    have := F.property.2
    exact ⟨op ⟨F.obj, F.obj.rightAdjoint, Adjunction.ofIsLeftAdjoint F.obj, F.property.1⟩,
      ⟨Iso.refl _⟩⟩⟩

/-- `Homtop(E, R)ᵒᵖ ≌ InvIm R E`. -/
noncomputable def topMorEquivalence : (TopMor E R)ᵒᵖ ≌ InvIm R E :=
  (topMorToInvIm R E).asEquivalence

variable {R E}

/-- Precomposition with an inverse image. -/
def InvIm.precomp {R' : Type*} [Category* R'] {G : R' ⥤ R} (hG : IsInverseImage R' R G) :
    InvIm R E ⥤ InvIm R' E :=
  ObjectProperty.lift _ ((IsInverseImage R E).ι ⋙ (Functor.whiskeringLeft _ _ _).obj G) fun F => by
    have := hG.1
    have := hG.2
    have := F.property.1
    have := F.property.2
    exact ⟨comp_preservesFiniteLimits G F.obj,
      inferInstanceAs (G ⋙ F.obj).IsLeftAdjoint⟩

/-- An equivalence of the first topos induces an equivalence of the categories of inverse
images. -/
instance {R' : Type*} [Category* R'] {G : R' ⥤ R} [G.IsEquivalence]
    (hG : IsInverseImage R' R G) : (InvIm.precomp (E := E) hG).IsEquivalence := by
  have h1 : ((Functor.whiskeringLeft R' R E).obj G).IsEquivalence := inferInstance
  have h2 : ((IsInverseImage R E).ι ⋙ (Functor.whiskeringLeft _ _ E).obj G).FullyFaithful :=
    (ObjectProperty.fullyFaithfulι _).comp (Functor.FullyFaithful.ofFullyFaithful _)
  have h3 : (InvIm.precomp (E := E) hG ⋙ (IsInverseImage R' E).ι).FullyFaithful := h2
  have h4 := h3.ofCompFaithful
  exact
    { full := h4.full
      faithful := h4.faithful
      essSurj := ⟨fun F => by
        have := F.property.1
        have := F.property.2
        refine ⟨⟨G.inv ⋙ F.obj, comp_preservesFiniteLimits _ _,
          inferInstanceAs (G.inv ⋙ F.obj).IsLeftAdjoint⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
        exact (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight G.asEquivalence.unitIso.symm F.obj ≪≫ Functor.leftUnitor _⟩ }

end InvIm

/-! ## Topoi of sheaves -/

section Sheaves

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
  (E : Type w) [Category.{v} E]

/-- The functor from a site to its topos of sheaves: the sheaf associated to the presheaf
represented by an object. -/
noncomputable abbrev genObj : C ⥤ Sheaf J (Type v) := yoneda ⋙ presheafToSheaf J (Type v)

/-- A functor `C ⥤ E` sends the covering families to epimorphic families. -/
def SendsCovers : ObjectProperty (C ⥤ E) := fun F => ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X →
  ∀ {Z : E} (g h : F.obj X ⟶ Z), (∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f ≫ g = F.map f ≫ h) → g = h

/-- The left exact functors `C ⥤ E` sending the covering families to epimorphic families. -/
def LexCont : ObjectProperty (C ⥤ E) := fun F => PreservesFiniteLimits F ∧ SendsCovers J E F

variable {E}

lemma SendsCovers.of_iso {F G : C ⥤ E} (e : F ≅ G) (h : SendsCovers J E F) :
    SendsCovers J E G := by
  intro X S hS Z g k hgk
  rw [← cancel_epi (e.hom.app X)]
  refine h S hS _ _ fun Y f hf => ?_
  rw [← Category.assoc, ← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc,
    hgk f hf]

lemma LexCont.of_iso {F G : C ⥤ E} (e : F ≅ G) (h : LexCont J E F) : LexCont J E G :=
  have := h.1
  ⟨preservesFiniteLimits_of_natIso e, h.2.of_iso J e⟩

lemma SendsCovers.comp {F : C ⥤ E} (h : SendsCovers J E F) {E' : Type w'} [Category.{v} E']
    (G : E ⥤ E') [G.IsLeftAdjoint] : SendsCovers J E' (F ⋙ G) := by
  intro X S hS Z g k hgk
  let adj := Adjunction.ofIsLeftAdjoint G
  apply (adj.homEquiv _ _).injective
  refine h S hS _ _ fun Y f hf => ?_
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg _ (hgk f hf)

/-- The covering families are epimorphic in the topos of sheaves. -/
theorem genObj_sendsCovers : SendsCovers J (Sheaf J (Type v)) (genObj J) := by
  intro X S hS Z g h hgh
  let adj := sheafificationAdjunction J (Type v)
  apply (adj.homEquiv _ _).injective
  apply yonedaEquiv.injective
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 Z.property) S hS).isSeparatedFor.ext fun Y f hf => ?_
  have h1 := congrArg (adj.homEquiv _ _) (hgh f hf)
  change (adj.homEquiv _ _) ((presheafToSheaf J (Type v)).map (yoneda.map f) ≫ g) =
    (adj.homEquiv _ _) ((presheafToSheaf J (Type v)).map (yoneda.map f) ≫ h) at h1
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at h1
  have h2 := congrArg yonedaEquiv h1
  rwa [← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at h2

/-- A natural transformation between functors out of a topos of sheaves, the first of which
commutes with colimits, is determined by its restriction to the site, which is arbitrary. -/
theorem whiskerLeft_genObj_bijective [HasColimitsOfSize.{v, v} E] (F G : Sheaf J (Type v) ⥤ E)
    [F.IsLeftAdjoint] :
    Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft (genObj J) α) := by
  let a := presheafToSheaf J (Type v)
  have h1 := Localization.full_whiskeringLeft a J.W E
  have h2 := Localization.faithful_whiskeringLeft a J.W E
  have : a.IsLeftAdjoint := (sheafificationAdjunction J (Type v)).isLeftAdjoint
  have h3 := LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda (a ⋙ F) (a ⋙ G)
  have h4 : Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft a α) :=
    ⟨fun α β h => ((Functor.whiskeringLeft _ _ E).obj a).map_injective h,
      fun α => ⟨((Functor.whiskeringLeft _ _ E).obj a).preimage α,
        ((Functor.whiskeringLeft _ _ E).obj a).map_preimage α⟩⟩
  exact h3.comp h4

/-- A category satisfying Giraud's axioms is cocomplete. -/
theorem hasColimits_of_isGiraudTopos (hE : IsGiraudTopos E) : HasColimitsOfSize.{v, v} E := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
  exact Adjunction.has_colimits_of_equivalence e.functor

variable (C E) in
/-- The functors `C ⥤ E` which extend to an inverse image `Ĉ ⥤ E`: those whose extension commuting
with colimits is left exact (flat functors). -/
def IsFlatFunctor : ObjectProperty (C ⥤ E) := fun F =>
  ∃ G : (Cᵒᵖ ⥤ Type v) ⥤ E, IsInverseImage _ _ G ∧ Nonempty (yoneda ⋙ G ≅ F)

lemma IsFlatFunctor.of_iso {F F' : C ⥤ E} (e : F ≅ F') (h : IsFlatFunctor C E F) :
    IsFlatFunctor C E F' := by
  obtain ⟨G, hG, ⟨i⟩⟩ := h
  exact ⟨G, hG, ⟨i ≪≫ e⟩⟩

/-- An inverse image of presheaves sending the covering families to epimorphic families factors
through the associated sheaf functor. -/
theorem exists_factor_sheaf (hE : IsGiraudTopos E) {G : (Cᵒᵖ ⥤ Type v) ⥤ E}
    (hG : IsInverseImage _ _ G) (hc : SendsCovers J E (yoneda ⋙ G)) :
    ∃ G' : Sheaf J (Type v) ⥤ E, IsInverseImage _ _ G' ∧
      Nonempty (presheafToSheaf J (Type v) ⋙ G' ≅ G) := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
  have := hG.1
  have := hG.2
  have : PreservesFiniteLimits (G ⋙ e.functor) := comp_preservesFiniteLimits _ _
  have h1 := hc.comp J e.functor
  obtain ⟨G', h2, h3, ⟨i⟩⟩ := LeanPool.ClassifyingTopoi.exists_presheafToSheaf_comp_iso (J := J)
    (G ⋙ e.functor) (LeanPool.ClassifyingTopoi.isIso_map_shrinkFunctor_ι (J := J)
      (yoneda ⋙ G ⋙ e.functor) h1 (G ⋙ e.functor)
      (Functor.isoWhiskerRight shrinkYonedaIsoYoneda _))
  refine ⟨G' ⋙ e.inverse, ⟨comp_preservesFiniteLimits _ _, inferInstance⟩, ⟨?_⟩⟩
  exact Functor.isoWhiskerRight i e.inverse ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G e.unitIso.symm ≪≫ Functor.rightUnitor _

variable (E) in
/-- The inverse images of presheaves sending the covering families to epimorphic families. -/
def InvImCont : ObjectProperty (InvIm (Cᵒᵖ ⥤ Type v) E) :=
  fun G => SendsCovers J E (yoneda ⋙ G.obj)

lemma presheafToSheaf_isInverseImage :
    IsInverseImage _ _ (presheafToSheaf J (Type v)) :=
  ⟨inferInstance, (sheafificationAdjunction J (Type v)).isLeftAdjoint⟩

variable (E) in
/-- Composition with the associated sheaf functor. -/
noncomputable def sheafToPresheafInvIm : InvIm (Sheaf J (Type v)) E ⥤
    (InvImCont J E).FullSubcategory :=
  ObjectProperty.lift _ (InvIm.precomp (presheafToSheaf_isInverseImage J)) fun F =>
    have := F.property.2
    (genObj_sendsCovers J).comp J F.obj

theorem sheafToPresheafInvIm_isEquivalence (hE : IsGiraudTopos E) :
    (sheafToPresheafInvIm J E).IsEquivalence := by
  let a := presheafToSheaf J (Type v)
  have h1 := Localization.full_whiskeringLeft a J.W E
  have h2 := Localization.faithful_whiskeringLeft a J.W E
  have h3 : ((IsInverseImage (Sheaf J (Type v)) E).ι ⋙
      (Functor.whiskeringLeft _ _ E).obj a).FullyFaithful :=
    (ObjectProperty.fullyFaithfulι _).comp (Functor.FullyFaithful.ofFullyFaithful _)
  have h4 : (sheafToPresheafInvIm J E ⋙ (InvImCont J E).ι ⋙
    (IsInverseImage _ E).ι).FullyFaithful := h3
  have h5 := h4.ofCompFaithful
  exact
    { full := h5.full
      faithful := h5.faithful
      essSurj := ⟨fun G => by
        obtain ⟨G', h, ⟨i⟩⟩ := exists_factor_sheaf J hE G.obj.property G.property
        exact ⟨⟨G', h⟩, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ i)⟩⟩⟩ }

/-- PqCQM3Pcl6Q-17114 (4:45:14) [prop] `Sh(C, J)` is the topos universal for the functors out of
`Ĉ` commuting with colimits and finite limits and sending the covering families to epimorphic
families: for every topos `E`, the inverse images `Sh(C, J) ⥤ E` are, by composition with the
associated sheaf functor, the inverse images `Ĉ ⥤ E` with this property. (That the covering families
are not epimorphic in `Ĉ` in general is not repeated here.) -/
@[buffalo "PqCQM3Pcl6Q-17114"]
noncomputable def sheafUniversal (hE : IsGiraudTopos E) :
    InvIm (Sheaf J (Type v)) E ≌ (InvImCont J E).FullSubcategory :=
  have := sheafToPresheafInvIm_isEquivalence J hE
  (sheafToPresheafInvIm J E).asEquivalence

variable (C E) in
/-- Restriction of the inverse images of presheaves to the representable ones. -/
def restrictPresheaf : InvIm (Cᵒᵖ ⥤ Type v) E ⥤ (IsFlatFunctor C E).FullSubcategory :=
  ObjectProperty.lift _ ((IsInverseImage _ E).ι ⋙ (Functor.whiskeringLeft _ _ _).obj yoneda)
    fun F => ⟨F.obj, F.property, ⟨Iso.refl _⟩⟩

theorem restrictPresheaf_isEquivalence [HasColimitsOfSize.{v, v} E] :
    (restrictPresheaf C E).IsEquivalence := by
  have hb : ∀ F G : InvIm (Cᵒᵖ ⥤ Type v) E, Function.Bijective
      (fun α : F ⟶ G => Functor.whiskerLeft yoneda α.hom) := fun F G =>
    have := F.property.2
    (LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda F.obj G.obj).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  exact
    { faithful := ⟨fun {F G} α β h => (hb F G).1 (congrArg (fun k => k.hom) h)⟩
      full := ⟨fun {F G} α => by
        obtain ⟨β, hβ⟩ := (hb F G).2 α.hom
        exact ⟨β, by ext1; exact hβ⟩⟩
      essSurj := ⟨fun F => by
        obtain ⟨G, hG, ⟨e⟩⟩ := F.property
        exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

/-- ORG14LNb5gE-11403 (3:10:03) [prop] The topos `Ĉ` classifies the functors `C ⥤ E` whose extension
to `Ĉ` commuting with colimits is left exact. -/
@[buffalo "ORG14LNb5gE-11403"]
noncomputable def presheafClassifies [HasColimitsOfSize.{v, v} E] :
    InvIm (Cᵒᵖ ⥤ Type v) E ≌ (IsFlatFunctor C E).FullSubcategory :=
  have := restrictPresheaf_isEquivalence (C := C) (E := E)
  (restrictPresheaf C E).asEquivalence

/-! ## Sites with finite limits -/

variable [HasFiniteLimits C]

/-- ORG14LNb5gE-11403 (3:10:03) [prop] / ORG14LNb5gE-15238 (4:13:58) [prop] If `C` has finite limits
and `E` is a topos, a functor `C ⥤ E` is left exact iff its extension to `Ĉ` commuting with colimits
is. -/
@[buffalo "ORG14LNb5gE-11403"]
theorem isFlatFunctor_iff (hE : IsGiraudTopos E) (F : C ⥤ E) :
    IsFlatFunctor C E F ↔ PreservesFiniteLimits F := by
  constructor
  · rintro ⟨G, hG, ⟨e⟩⟩
    have := hG.1
    have : PreservesFiniteLimits (yoneda ⋙ G) := comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso e
  · intro hF
    obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
    have : PreservesFiniteLimits (F ⋙ e.functor) := comp_preservesFiniteLimits _ _
    have h0 : SendsCovers (⊥ : GrothendieckTopology C) _ (F ⋙ e.functor) := by
      intro X S hS Z g h hgh
      rw [GrothendieckTopology.bot_covering] at hS
      subst hS
      simpa using hgh (𝟙 X) trivial
    obtain ⟨G, h1, h2, ⟨i⟩⟩ :=
      LeanPool.ClassifyingTopoi.exists_leftAdjoint_of_preservesFiniteLimits
        (J := (⊥ : GrothendieckTopology C)) (F ⋙ e.functor) h0
    have := (sheafificationAdjunction (⊥ : GrothendieckTopology C) (Type v)).isLeftAdjoint
    refine ⟨presheafToSheaf _ _ ⋙ G ⋙ e.inverse,
      ⟨have := comp_preservesFiniteLimits G e.inverse; comp_preservesFiniteLimits _ _,
        inferInstance⟩, ⟨?_⟩⟩
    exact Functor.isoWhiskerRight i e.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F e.unitIso.symm ≪≫ Functor.rightUnitor _

/-- ORG14LNb5gE-15238 (4:13:58) [prop] For a topos `E` and `C` with finite limits, the functor
`L : Ĉ ⥤ E` commuting with colimits which extends `F : C ⥤ E` is left exact iff `F` is. -/
@[buffalo "ORG14LNb5gE-15238"]
theorem extension_lex_iff (hE : IsGiraudTopos E) (L : (Cᵒᵖ ⥤ Type v) ⥤ E) [L.IsLeftAdjoint] :
    PreservesFiniteLimits L ↔ PreservesFiniteLimits (yoneda ⋙ L) := by
  refine ⟨fun h => comp_preservesFiniteLimits _ _, fun h => ?_⟩
  obtain ⟨G, hG, ⟨e⟩⟩ := (isFlatFunctor_iff hE _).2 h
  have := hasColimits_of_isGiraudTopos hE
  have := hG.1
  have := hG.2
  have h1 := LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda G L
  have h2 := LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda L G
  have h3 := LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda G G
  have h4 := LeanPool.ClassifyingTopoi.Syntactic.bijective_whiskerLeft_yoneda L L
  obtain ⟨α, hα⟩ := h1.2 e.hom
  obtain ⟨β, hβ⟩ := h2.2 e.inv
  dsimp only at hα hβ
  exact preservesFiniteLimits_of_natIso (F := G)
    { hom := α
      inv := β
      hom_inv_id := h3.1 (by
        dsimp only
        rw [Functor.whiskerLeft_comp, hα, hβ, e.hom_inv_id]
        rfl)
      inv_hom_id := h4.1 (by
        dsimp only
        rw [Functor.whiskerLeft_comp, hα, hβ, e.inv_hom_id]
        rfl) }

/-- For `C` with finite limits, `Ĉ` classifies the left exact functors out of `C`. -/
noncomputable def presheafClassifiesLex (hE : IsGiraudTopos E) :
    InvIm (Cᵒᵖ ⥤ Type v) E ≌
      ObjectProperty.FullSubcategory fun F : C ⥤ E => PreservesFiniteLimits F :=
  have := hasColimits_of_isGiraudTopos hE
  presheafClassifies.trans
    (ObjectProperty.fullSubcategoryCongr (funext fun F => propext (isFlatFunctor_iff hE F)))

instance : PreservesFiniteLimits (genObj J) := comp_preservesFiniteLimits _ _

variable (E) in
/-- Restriction of the inverse images to the site. -/
noncomputable def restrictToSite : InvIm (Sheaf J (Type v)) E ⥤ (LexCont J E).FullSubcategory :=
  ObjectProperty.lift _ ((IsInverseImage _ E).ι ⋙ (Functor.whiskeringLeft _ _ _).obj (genObj J))
    fun F => by
      have := F.property.1
      have := F.property.2
      exact ⟨comp_preservesFiniteLimits (genObj J) F.obj, (genObj_sendsCovers J).comp J F.obj⟩

/-- The extension of a left exact functor sending the covering families to epimorphic families. -/
theorem exists_extension (hE : IsGiraudTopos E) {F : C ⥤ E} (hF : LexCont J E F) :
    ∃ G : Sheaf J (Type v) ⥤ E, IsInverseImage _ _ G ∧ Nonempty (genObj J ⋙ G ≅ F) := by
  obtain ⟨G₀, h1, ⟨i⟩⟩ := (isFlatFunctor_iff hE F).2 hF.1
  obtain ⟨G, h2, ⟨k⟩⟩ := exists_factor_sheaf J hE h1 (hF.2.of_iso J i.symm)
  exact ⟨G, h2, ⟨Functor.isoWhiskerLeft yoneda k ≪≫ i⟩⟩

theorem restrictToSite_isEquivalence (hE : IsGiraudTopos E) :
    (restrictToSite J E).IsEquivalence := by
  have := hasColimits_of_isGiraudTopos hE
  have hb : ∀ F G : InvIm (Sheaf J (Type v)) E, Function.Bijective
      (fun α : F ⟶ G => Functor.whiskerLeft (genObj J) α.hom) := fun F G =>
    have := F.property.2
    (whiskerLeft_genObj_bijective J F.obj G.obj).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  exact
    { faithful := ⟨fun {F G} α β h => (hb F G).1 (congrArg (fun k => k.hom) h)⟩
      full := ⟨fun {F G} α => by
        obtain ⟨β, hβ⟩ := (hb F G).2 α.hom
        exact ⟨β, by ext1; exact hβ⟩⟩
      essSurj := ⟨fun F => by
        obtain ⟨G, hG, ⟨e⟩⟩ := exists_extension J hE F.property
        exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

/-- For a site `(C, J)` with finite limits, `Sh(C, J)` is the universal topos for the left exact
functors out of `C` sending the covering families to epimorphic families: for every topos `E`, the
inverse images `Sh(C, J) ⥤ E` correspond to them. -/
noncomputable def sheafClassifies (hE : IsGiraudTopos E) :
    InvIm (Sheaf J (Type v)) E ≌ (LexCont J E).FullSubcategory :=
  have := restrictToSite_isEquivalence J hE
  (restrictToSite J E).asEquivalence

end Sheaves

/-! ## Arbitrary topoi -/

section Topos

variable {R : Type w} [Category.{v} R] {C : Type v} [SmallCategory C] {i : C ⥤ R} [i.Full]
  [i.Faithful] [HasFiniteLimits R] (hR : GiraudAxioms R) (hi : Generates i)

/-- The sheaf represented by an object `c` of `C` is the image of `i(c)`. -/
noncomputable def genObjIso : genObj (giraudTopology hR hi) ≅ i ⋙ toSheaf hR hi :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun c => NatIso.ofComponents
      (fun d => (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.toIso) fun f => by
        ext g
        exact i.map_comp _ _) fun f => by
      ext d g
      exact i.map_comp _ _ :
    yoneda ≅ (i ⋙ toSheaf hR hi) ⋙ sheafToPresheaf _ _) (presheafToSheaf _ (Type v)) ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft (i ⋙ toSheaf hR hi)
    (asIso (sheafificationAdjunction (giraudTopology hR hi) (Type v)).counit) ≪≫
  Functor.rightUnitor _

variable (E : Type w') [Category.{v} E]

lemma giraudEquivalence_inverse_isInverseImage :
    IsInverseImage _ _ (giraudEquivalence hR hi).inverse := ⟨inferInstance, inferInstance⟩

/-- The restriction to the site of an inverse image is its restriction to `C`. -/
noncomputable def genObjIso' : genObj (giraudTopology hR hi) ⋙ (giraudEquivalence hR hi).inverse ≅
    i :=
  Functor.isoWhiskerRight (genObjIso hR hi) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft i (giraudEquivalence hR hi).unitIso.symm ≪≫ Functor.rightUnitor _

variable [HasFiniteLimits C]

omit [HasFiniteLimits C] in
lemma restrict_lexCont (F : InvIm R E) : LexCont (giraudTopology hR hi) E (i ⋙ F.obj) :=
  (((InvIm.precomp (giraudEquivalence_inverse_isInverseImage hR hi) ⋙
    restrictToSite (giraudTopology hR hi) E).obj F).property).of_iso _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (genObjIso' hR hi) F.obj)

/-- Restriction to `C` of the inverse images out of `R`. -/
def restrictTo : InvIm R E ⥤ (LexCont (giraudTopology hR hi) E).FullSubcategory :=
  ObjectProperty.lift _ ((IsInverseImage R E).ι ⋙ (Functor.whiskeringLeft _ _ _).obj i)
    (restrict_lexCont hR hi E)

variable {E}

/-- ORG14LNb5gE-4236 (1:10:36) [prop] Let `R` be a topos and `i : C ⥤ R` the inclusion of a small
generating full subcategory stable under finite limits. For every topos `E`, the inverse images
`R ⥤ E` of the morphisms of topoi `E → R` correspond, by restriction to `C`, to the left exact
functors `C ⥤ E` sending the families of `C` which are epimorphic in `R` to epimorphic families. -/
@[buffalo "ORG14LNb5gE-4236"]
theorem restrictTo_isEquivalence (hE : IsGiraudTopos E) :
    (restrictTo hR hi E).IsEquivalence := by
  have := restrictToSite_isEquivalence (giraudTopology hR hi) hE
  let e : InvIm.precomp (giraudEquivalence_inverse_isInverseImage hR hi) ⋙
      restrictToSite (giraudTopology hR hi) E ≅ restrictTo hR hi E :=
    NatIso.ofComponents (fun F => ObjectProperty.isoMk _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (genObjIso' hR hi) F.obj))
      fun {F G} α => by
        ext c
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
          (congrArg (· ≫ _) (Category.id_comp _)).symm)
        exact (α.hom.naturality ((genObjIso' hR hi).hom.app c)).symm
  exact Functor.isEquivalence_of_iso e

include hR hi in
/-- ORG14LNb5gE-4018 (1:06:58) [prop] For a topos `R` and a small generating full subcategory `C`
stable under finite limits, the theory `E ↦ InvIm R E` represented by `R` is a full subtheory of the
theory `E ↦ Hom_lex(C, E)`: the restriction to `C` is fully faithful. (Which functors it reaches is
`restrictTo_isEquivalence`.) -/
@[buffalo "ORG14LNb5gE-4018"]
theorem restrictTo_fullyFaithful (hE : IsGiraudTopos E) :
    Nonempty ((IsInverseImage R E).ι ⋙ (Functor.whiskeringLeft _ _ E).obj i).FullyFaithful ∧
      ∀ F : InvIm R E, PreservesFiniteLimits (i ⋙ F.obj) := by
  have := restrictTo_isEquivalence hR hi hE
  exact ⟨⟨(Functor.FullyFaithful.ofFullyFaithful (restrictTo hR hi E)).comp
    (ObjectProperty.fullyFaithfulι _)⟩, fun F => (restrict_lexCont hR hi E F).1⟩

end Topos

/-! ## Subtopoi -/

section Subtopos

variable {C : Type v} [SmallCategory C] {J J' : GrothendieckTopology C} (h : J ≤ J')
  (E : Type w) [Category.{v} E]

open LeanPool.ToposTheoreticBridges

/-- ORG14LNb5gE-4763 (1:19:23) [prop], first half: every subtopos of `Sh(C, J)` (a full subcategory
closed under isomorphisms, whose inclusion has a left exact left adjoint) is the category of the
sheaves for one and only one topology `J'` finer than `J`. This is lean-pool's
`subtoposOrderIso`. -/
@[buffalo "ORG14LNb5gE-4763"]
theorem existsUnique_topology (S : Subtopos (Sheaf J (Type v))) :
    ∃! J' : GrothendieckTopology C, J ≤ J' ∧
      ∀ F, S.prop F ↔ Presheaf.IsSheaf J' F.obj := by
  refine ⟨(OrderDual.ofDual ((subtoposOrderIso J).symm S)).val,
    ⟨(OrderDual.ofDual ((subtoposOrderIso J).symm S)).property, fun F => ?_⟩, fun J' hJ' => ?_⟩
  · rw [← subtoposOrderIso_apply_prop_iff, OrderIso.apply_symm_apply]
  · let T : (Set.Ici J)ᵒᵈ := OrderDual.toDual ⟨J', hJ'.1⟩
    have h1 : subtoposOrderIso J T = S := by
      refine le_antisymm ?_ ?_
      · exact fun F hF => (hJ'.2 F).2 ((subtoposOrderIso_apply_prop_iff T F).1 hF)
      · exact fun F hF => (subtoposOrderIso_apply_prop_iff T F).2 ((hJ'.2 F).1 hF)
    rw [← h1, OrderIso.symm_apply_apply]
    rfl

/-- ORG14LNb5gE-10793 (2:59:53) [prop] The subtopoi of a topos `Sh(C, J)`, ordered by inclusion,
form a complete lattice: every family has an infimum and a supremum. -/
@[buffalo "ORG14LNb5gE-10793"]
theorem subtopos_isLUB_isGLB (𝒮 : Set (Subtopos (Sheaf J (Type v)))) :
    (∃ S, IsLUB 𝒮 S) ∧ ∃ S, IsGLB 𝒮 S := by
  let e := subtoposOrderIso J
  have h1 : ∀ T : Set (Set.Ici J)ᵒᵈ, ∃ S, IsLUB T S := fun T => by
    let U : Set (GrothendieckTopology C) := {K | ∃ hK : J ≤ K, OrderDual.toDual ⟨K, hK⟩ ∈ T}
    refine ⟨OrderDual.toDual ⟨sInf U, le_sInf fun K (hK : K ∈ U) => hK.choose⟩, fun K hK => ?_,
      fun K hK => ?_⟩
    · exact sInf_le (show _ ∈ U from ⟨(OrderDual.ofDual K).property, hK⟩)
    · exact le_sInf fun L (hL : L ∈ U) => hK hL.choose_spec
  have h2 : ∀ T : Set (Subtopos (Sheaf J (Type v))), ∃ S, IsLUB T S := fun T => by
    obtain ⟨S, hS⟩ := h1 (e.symm '' T)
    refine ⟨e S, ?_⟩
    have := (e.isLUB_image' (s := e.symm '' T)).2 hS
    rwa [← Set.image_comp, show ⇑e ∘ ⇑e.symm = _root_.id from funext e.apply_symm_apply,
      Set.image_id] at this
  obtain ⟨S, hS⟩ := h2 (lowerBounds 𝒮)
  exact ⟨h2 𝒮, S, isLUB_lowerBounds.1 hS⟩

/-- The inverse images `Sh(C, J) ⥤ E` sending the families covering for `J'` to epimorphic
families. -/
def InvImSub (J J' : GrothendieckTopology C) : ObjectProperty (InvIm (Sheaf J (Type v)) E) :=
  fun G => SendsCovers J' E (genObj J ⋙ G.obj)

include h in
lemma sheafify_isInverseImage :
    IsInverseImage _ _ (sheafToPresheaf J (Type v) ⋙ presheafToSheaf J' (Type v)) :=
  ⟨comp_preservesFiniteLimits _ _, (sheafInclusionOfLEAdjunction h).isLeftAdjoint⟩

/-- For `J ≤ J'`, the sheaf for `J'` associated to an object of the site is the sheaf for `J'`
associated to its sheaf for `J`. -/
noncomputable def genObjLE :
    presheafToSheaf J (Type v) ⋙ sheafToPresheaf J (Type v) ⋙ presheafToSheaf J' (Type v) ≅
      presheafToSheaf J' (Type v) :=
  ((sheafificationAdjunction J (Type v)).comp (sheafInclusionOfLEAdjunction h)).leftAdjointUniq
    ((sheafificationAdjunction J' (Type v)).ofNatIsoRight (Iso.refl _))

/-- Composition with the associated sheaf functor `Sh(C, J) ⥤ Sh(C, J')`. -/
noncomputable def subtoposRestrict :
    InvIm (Sheaf J' (Type v)) E ⥤ (InvImSub E J J').FullSubcategory :=
  ObjectProperty.lift _ (InvIm.precomp (sheafify_isInverseImage h)) fun F =>
    have := F.property.2
    ((genObj_sendsCovers J').comp J' F.obj).of_iso J'
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft yoneda (genObjLE h).symm) F.obj)

variable {E}

/-- ORG14LNb5gE-4763 (1:19:23) [prop], second half: for `J ≤ J'`, the theory represented by the
subtopos `Sh(C, J')` of `Sh(C, J)` is the theory of the inverse images out of `Sh(C, J)` satisfying
the axioms « this covering family of `J'` is sent to an epimorphic family », which form a small set
since `C` is small. -/
@[buffalo "ORG14LNb5gE-4763"]
theorem subtoposRestrict_isEquivalence (hE : IsGiraudTopos E) :
    (subtoposRestrict h E).IsEquivalence := by
  let a := sheafToPresheaf J (Type v) ⋙ presheafToSheaf J' (Type v)
  have hb : ∀ F G : InvIm (Sheaf J' (Type v)) E, Function.Bijective
      (fun α : F ⟶ G => Functor.whiskerLeft a α.hom) := fun F G =>
    (LeanPool.ClassifyingTopoi.bijective_whiskerLeft_sheafify h F.obj G.obj).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  exact
    { faithful := ⟨fun {F G} α β hαβ => (hb F G).1 (congrArg (fun k => k.hom.hom) hαβ)⟩
      full := ⟨fun {F G} α => by
        obtain ⟨β, hβ⟩ := (hb F G).2 α.hom.hom
        exact ⟨β, by ext1; ext1; exact hβ⟩⟩
      essSurj := ⟨fun G => by
        have := G.obj.property.1
        have := G.obj.property.2
        have := (sheafificationAdjunction J (Type v)).isLeftAdjoint
        obtain ⟨G', hG', ⟨i⟩⟩ := exists_factor_sheaf J' hE
          (G := presheafToSheaf J (Type v) ⋙ G.obj.obj)
          ⟨comp_preservesFiniteLimits _ _, inferInstance⟩ G.property
        refine ⟨⟨G', hG'⟩, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)⟩⟩
        exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafToPresheaf J (Type v)) i ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (asIso (sheafificationAdjunction J (Type v)).counit) G.obj.obj ≪≫
          Functor.leftUnitor _⟩ }

end Subtopos


end Buffalo.Topos.Classify
