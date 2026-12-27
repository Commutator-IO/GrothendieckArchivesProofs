/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.DiaconescuExistence
public import Buffalo.CategoryTheory.SheafExtension
import Grothendieck.Attr

/-!
# Buffalo, topos theory: morphisms into a topos of sheaves, enveloping topoi

For a small site `(C, J)` with finite limits and a topos `𝓔 = Sh(D, K)` of sheaves on a small site,
the category of morphisms of topoi `𝓔 → C̃` is anti-equivalent to the category of the left exact
functors `C ⥤ 𝓔` which send covering families to epimorphic families (`topMor_equiv`). The existence
of the extension of such a functor to `C̃` is a theorem of lean-pool
(`LeanPool.ClassifyingTopoi.exists_leftAdjoint_of_preservesFiniteLimits`); we add the equivalence of
categories, with the extension principle of `Buffalo.CategoryTheory.Envelope`. We deduce the case of
presheaf topoi and the universal property of the enveloping topos of a small category. Entries
4gynb9uTEE4-27151, -26376, -25975, ORG14LNb5gE-5, -388 and -454 of `docs/buffalo-topos/index.tex`.

A morphism of topoi is `Buffalo.Topos.Part03.TopMor`, an arrow `f ⟶ g` between two of them being a
natural transformation `f_* ⟶ g_*`, that is, `g^* ⟶ f^*`.

## References

* the Buffalo lectures on topos theory (1973), videos `4gynb9uTEE4`, 7:12:55–7:32:31, and
  `ORG14LNb5gE`, 0:00:05–0:07:34
* [SGA 4], exposé IV
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor LeanPool.ClassifyingTopoi

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part03 Buffalo.Topos.Part06

noncomputable section

/-! ## Morphisms of topoi and their inverse images -/

section InverseImage

variable (E : Type u₁) [Category.{v₁} E] (F : Type u₂) [Category.{v₂} F]

/-- The left exact functors `F ⥤ E` with a right adjoint: the inverse image functors. -/
def IsInverseImage : ObjectProperty (F ⥤ E) :=
  fun G => PreservesFiniteLimits G ∧ G.IsLeftAdjoint

/-- The functor `f ↦ f^*`. -/
def invFunctor : (TopMor E F)ᵒᵖ ⥤ (IsInverseImage E F).FullSubcategory where
  obj f := ⟨f.unop.inv, f.unop.lex, ⟨_, ⟨f.unop.adj⟩⟩⟩
  map {f g} a := ObjectProperty.homMk (TopMor.homEquivInv g.unop f.unop a.unop)
  map_id f := by
    ext1
    exact conjugateEquiv_symm_id f.unop.adj
  map_comp {f g h} a b := by
    ext1
    exact (conjugateEquiv_symm_comp h.unop.adj g.unop.adj f.unop.adj b.unop a.unop).symm

/-- The category of morphisms of topoi `E → F` is anti-equivalent to that of the inverse image
functors. -/
instance : (invFunctor E F).IsEquivalence where
  faithful := ⟨fun {f g} a b h => Quiver.Hom.unop_inj ((TopMor.homEquivInv g.unop f.unop).injective
    ((IsInverseImage E F).ι.congr_map h))⟩
  full := ⟨fun {f g} b => ⟨((TopMor.homEquivInv g.unop f.unop).symm b.hom).op, by
    ext1
    exact (TopMor.homEquivInv g.unop f.unop).apply_symm_apply b.hom⟩⟩
  essSurj := ⟨fun G => ⟨op
    { inv := G.obj
      dir := @Functor.rightAdjoint _ _ _ _ G.obj G.property.2
      adj := @Adjunction.ofIsLeftAdjoint _ _ _ _ G.obj G.property.2
      lex := G.property.1 }, ⟨Iso.refl _⟩⟩⟩

end InverseImage

/-! ## The topos of sheaves on a site -/

section Sheaves

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D)

/-- The left exact functors `C ⥤ Sh(D, K)` which send the covering families to epimorphic
families. -/
def LexContinuous : ObjectProperty (C ⥤ Sheaf K (Type u)) :=
  fun A => PreservesFiniteLimits A ∧ MapsCoversToEpimorphicFamilies (J := J) A

variable {J K} in
theorem lexContinuous_of_isInverseImage (G : Sheaf J (Type u) ⥤ Sheaf K (Type u))
    (hG : IsInverseImage _ _ G) : LexContinuous J K (toSheaves J ⋙ G) := by
  obtain ⟨_, _⟩ := hG
  have : PreservesFiniteLimits (toSheaves J) := comp_preservesFiniteLimits _ _
  refine ⟨comp_preservesFiniteLimits _ _, fun X S hS Z g h H => ?_⟩
  have hc : PreservesColimitsOfSize.{u, u} G := inferInstance
  obtain ⟨t⟩ := (continuousTo_iff_isColimit J (toSheaves J ⋙ G)).1
    ((homIn_toSheaves_iff J _).1 (homIn_of_cocontinuous (toSheaves J) G)) X S hS
  exact t.hom_ext (fun f => H f.obj.hom f.property)

variable [HasFiniteLimits C]

/-- Restriction along `ε : C ⥤ C̃` is an equivalence from the inverse image functors
`C̃ ⥤ Sh(D, K)` to the left exact functors `C ⥤ Sh(D, K)` which send covering families to
epimorphic families. -/
theorem inverseImage_restrict_isEquivalence :
    (restrict (toSheaves J) (IsInverseImage (Sheaf K (Type u)) (Sheaf J (Type u)))
      (LexContinuous J K) lexContinuous_of_isInverseImage).IsEquivalence :=
  restrict_isEquivalence _ _ _ _
    (fun G hG X => by
      obtain ⟨_, _⟩ := hG
      have hc : PreservesColimitsOfSize.{u, u} G := inferInstance
      exact isExtendedAt_of_cocontinuous _ G X)
    (fun A hA => by
      obtain ⟨_, hA⟩ := hA
      obtain ⟨G, h₁, h₂, ⟨e⟩⟩ := exists_leftAdjoint_of_preservesFiniteLimits A hA
      exact ⟨G, ⟨h₁, h₂⟩, ⟨e⟩⟩)

/-- 4gynb9uTEE4-27151 (7:32:31) [prop] For a site `C` with finite limits and a topos `𝓔` (of sheaves
on a small site), `Top(𝓔, C̃)ᵒᵖ` is equivalent, by `f ↦ f^* ∘ ε`, to the category of the left exact
functors `C ⥤ 𝓔` sending covering families to epimorphic families. -/
@[buffalo "4gynb9uTEE4-27151"]
theorem topMor_equiv :
    (invFunctor (Sheaf K (Type u)) (Sheaf J (Type u)) ⋙ restrict (toSheaves J) _
      (LexContinuous J K) lexContinuous_of_isInverseImage).IsEquivalence :=
  have := inverseImage_restrict_isEquivalence J K
  inferInstance

omit [HasFiniteLimits C] in
/-- 4gynb9uTEE4-25975 (7:12:55) [prop] Between topoi (of sheaves on small sites), the functors
commuting with small colimits and finite limits are the inverse images `f^*` of the morphisms of
topoi in the opposite direction. -/
@[buffalo "4gynb9uTEE4-25975"]
theorem isInverseImage_iff (G : Sheaf J (Type u) ⥤ Sheaf K (Type u)) :
    (PreservesColimitsOfSize.{u, u} G ∧ PreservesFiniteLimits G) ↔
      ∃ f : TopMor (Sheaf K (Type u)) (Sheaf J (Type u)), f.inv = G := by
  constructor
  · rintro ⟨_, h⟩
    have := isLeftAdjoint_of_cocontinuous (toSheaves J) G
    exact ⟨{ inv := G, dir := G.rightAdjoint, adj := .ofIsLeftAdjoint G, lex := h }, rfl⟩
  · rintro ⟨f, rfl⟩
    have := f.adj.isLeftAdjoint
    exact ⟨inferInstance, f.lex⟩

end Sheaves

/-! ## Presheaf topoi -/

section Presheaves

variable (C : Type u) [SmallCategory C] [HasFiniteLimits C] {D : Type u} [SmallCategory D]
  (K : GrothendieckTopology D)

/-- The left exact functors. -/
abbrev Lex (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] :
    ObjectProperty (A ⥤ B) := fun G => PreservesFiniteLimits G

omit [HasFiniteLimits C] in
theorem lex_of_isInverseImage (G : (Cᵒᵖ ⥤ Type u) ⥤ Sheaf K (Type u))
    (hG : IsInverseImage _ _ G) : Lex C (Sheaf K (Type u)) (yoneda ⋙ G) := by
  obtain ⟨_, _⟩ := hG
  exact comp_preservesFiniteLimits _ _

/-- 4gynb9uTEE4-26376 (7:19:36) [prop] (for topoi of sheaves on a small site) For `C` small with
finite limits, restriction to `C` is an equivalence from the functors `Ĉ ⥤ 𝓔` commuting with small
colimits and finite limits (the inverse image functors) to the left exact functors `C ⥤ 𝓔`. -/
@[buffalo "4gynb9uTEE4-26376"]
theorem presheaf_restrict_isEquivalence :
    (restrict yoneda (IsInverseImage (Sheaf K (Type u)) (Cᵒᵖ ⥤ Type u))
      (Lex C (Sheaf K (Type u))) (lex_of_isInverseImage C K)).IsEquivalence :=
  restrict_isEquivalence _ _ _ _
    (fun G hG X => by
      obtain ⟨_, _⟩ := hG
      have hc : PreservesColimitsOfSize.{u, u} G := inferInstance
      exact isExtendedAt_of_cocontinuous _ G X)
    (fun A hA => by
      have : PreservesFiniteLimits A := hA
      have hA' : MapsCoversToEpimorphicFamilies (J := (⊥ : GrothendieckTopology C)) A := by
        intro X S hS Z g h H
        rw [GrothendieckTopology.bot_covering] at hS
        subst hS
        simpa using H (𝟙 X) trivial
      obtain ⟨G, h₁, h₂, ⟨e⟩⟩ := exists_leftAdjoint_of_preservesFiniteLimits A hA'
      have : (presheafToSheaf (⊥ : GrothendieckTopology C) (Type u)).IsLeftAdjoint :=
        (sheafificationAdjunction _ _).isLeftAdjoint
      exact ⟨presheafToSheaf ⊥ (Type u) ⋙ G, ⟨comp_preservesFiniteLimits _ _, inferInstance⟩,
        ⟨e⟩⟩)

/-- ORG14LNb5gE-5 (0:00:05) [thm] If `C` is a small category with finite limits, `Ĉ` classifies the
theory `T_C`: for every topos `𝓔` (of sheaves on a small site), `f ↦ f^* ∘ y` is an equivalence
`Top(𝓔, Ĉ)ᵒᵖ ≃ Lex(C, 𝓔)`. -/
@[buffalo "ORG14LNb5gE-5"]
theorem topMor_presheaf_equiv :
    (invFunctor (Sheaf K (Type u)) (Cᵒᵖ ⥤ Type u) ⋙ restrict yoneda _
      (Lex C (Sheaf K (Type u))) (lex_of_isInverseImage C K)).IsEquivalence :=
  have := presheaf_restrict_isEquivalence C K
  inferInstance

end Presheaves

/-! ## The enveloping topos of a small category -/

section Enveloping

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (I : Type u) [SmallCategory I]

/-- The finitely presented functors `I ⥤ Set`: Mathlib's `κ`-presentable objects for `κ = ℵ₀`. The
envelope of `I` under finite limits is the opposite of their category, with `X ↦ Hom(X, -)`. -/
abbrev LexEnvelope := CardEnvelope I Cardinal.aleph0.{u}

/-- ORG14LNb5gE-325 (0:05:25) [prop] The envelope `Ĩ` of `I` under finite limits is the opposite of
the category of finitely presented functors `I ⥤ Set`: it has finite limits, `I ⥤ Ĩ` is fully
faithful ... -/
@[buffalo "ORG14LNb5gE-325"]
instance : HasFiniteLimits (LexEnvelope I) := by
  have : HasFiniteColimits
      (isCardinalPresentable (I ⥤ Type u) Cardinal.aleph0.{u}).FullSubcategory :=
    hasFiniteColimits_of_hasFiniteColimits_of_size.{u} _ (fun J _ _ => by
      have := isClosedUnderColimitsOfShape_isCardinalPresentable (I ⥤ Type u)
        (κ := Cardinal.aleph0.{u}) ((hasCardinalLT_arrow_aleph0_iff J).2 ⟨inferInstance⟩)
      exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
        (isCardinalPresentable (I ⥤ Type u) Cardinal.aleph0.{u}).ι)
  exact hasFiniteLimits_opposite

/-- ORG14LNb5gE-388 (0:06:28) [prop] ... and if `𝓔` has finite limits, restriction to `I` is an
equivalence `Hom_lex(Ĩ, 𝓔) ≃ Hom(I, 𝓔)`. -/
@[buffalo "ORG14LNb5gE-388"]
theorem lexEnvelope_universal (F : Type u₃) [Category.{v₃} F] [HasFiniteLimits F] :
    (restrictAll (toCardEnvelope I Cardinal.aleph0.{u}) (Lex (LexEnvelope I) F)).IsEquivalence := by
  have h := toCardEnvelope_universal I Cardinal.aleph0.{u} F (fun K _ hK => by
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance)
  have e : (fun G : LexEnvelope I ⥤ F => ∀ (K : Type u) [SmallCategory K],
      HasCardinalLT (Arrow K) Cardinal.aleph0.{u} → PreservesLimitsOfShape K G) =
      Lex (LexEnvelope I) F := by
    funext G
    refine propext ⟨fun h => ?_, fun _ K _ hK => ?_⟩
    · exact preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u} _ (fun J _ _ =>
        h J ((hasCardinalLT_arrow_aleph0_iff _).2 ⟨inferInstance⟩))
    · obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
      infer_instance
  rw [← e]
  exact h

instance : EssentiallySmall.{u} (LexEnvelope I) := inferInstance

/-- A small category equivalent to the envelope `Ĩ` of `I` under finite limits. -/
abbrev SmallLexEnvelope : Type u := SmallModel.{u} (LexEnvelope I)

instance : HasFiniteLimits (SmallLexEnvelope I) :=
  ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence
    (equivSmallModel (LexEnvelope I)).inverse⟩

/-- The functor `I ⥤ Ĩ`. -/
abbrev toSmallLexEnvelope : I ⥤ SmallLexEnvelope I :=
  toCardEnvelope I Cardinal.aleph0.{u} ⋙ (equivSmallModel (LexEnvelope I)).functor

theorem smallLexEnvelope_universal (F : Type u₃) [Category.{v₃} F] [HasFiniteLimits F] :
    (restrictAll (toSmallLexEnvelope I) (Lex (SmallLexEnvelope I) F)).IsEquivalence := by
  let e := equivSmallModel (LexEnvelope I)
  let r : (Lex (SmallLexEnvelope I) F).FullSubcategory ⥤ (Lex (LexEnvelope I) F).FullSubcategory :=
    restrict e.functor _ _ (fun G hG => by
      have : PreservesFiniteLimits G := hG
      exact comp_preservesFiniteLimits e.functor G)
  have hr : r.IsEquivalence :=
    { faithful := ⟨fun {G H f g} h => ObjectProperty.hom_ext _
        (((whiskeringLeft _ _ F).obj e.functor).map_injective
          (congrArg (fun t => t.hom) h))⟩
      full := ⟨fun {G H} f => by
        obtain ⟨g, hg⟩ := ((whiskeringLeft _ _ F).obj e.functor).map_surjective f.hom
        exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
      essSurj := ⟨fun G => by
        have : PreservesFiniteLimits G.obj := G.property
        exact ⟨⟨e.inverse ⋙ G.obj, comp_preservesFiniteLimits e.inverse G.obj⟩,
          ⟨ObjectProperty.isoMk _ (e.funInvIdAssoc G.obj)⟩⟩⟩ }
  have := lexEnvelope_universal I F
  exact Functor.isEquivalence_trans r
    (restrictAll (toCardEnvelope I Cardinal.aleph0.{u}) (Lex (LexEnvelope I) F))

/-- ORG14LNb5gE-454 (0:07:34) [def] The enveloping topos of the small category `I` is the topos of
presheaves on `Ĩ`: for every topos `𝓔` (of sheaves on a small site), the category of the morphisms
of topoi from `𝓔` to it is anti-equivalent to `Hom(I, 𝓔)`, by restriction of the inverse images
to `I`. -/
@[buffalo "ORG14LNb5gE-454"]
theorem envelopingTopos_universal {D : Type u} [SmallCategory D] (K : GrothendieckTopology D) :
    ((invFunctor (Sheaf K (Type u)) ((SmallLexEnvelope I)ᵒᵖ ⥤ Type u) ⋙
      restrict yoneda _ (Lex (SmallLexEnvelope I) (Sheaf K (Type u)))
        (lex_of_isInverseImage (SmallLexEnvelope I) K)) ⋙
      restrictAll (toSmallLexEnvelope I)
        (Lex (SmallLexEnvelope I) (Sheaf K (Type u)))).IsEquivalence :=
  have := topMor_presheaf_equiv (SmallLexEnvelope I) K
  have := smallLexEnvelope_universal I (Sheaf K (Type u))
  Functor.isEquivalence_trans _ _

end Enveloping

end

end Buffalo.Topos.Envelope
