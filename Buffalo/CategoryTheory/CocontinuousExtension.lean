/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.IndContinuous
import Grothendieck.Attr

/-!
# Buffalo, topos theory: cocontinuous functors on a reflective subcategory of `Ĉ`

Let `C` be a small category and `i : C ⥤ E` a dense (strictly generating) functor to a category with
small `Hom`s, for which `E ⥤ Ĉ`, `X ↦ Hom(i(-), X)` has a left adjoint (`E` is a reflective full
subcategory of `Ĉ`). For a category `F` with small colimits, restriction along `i` is an
equivalence from the functors `E ⥤ F` commuting with small colimits to the functors `A : C ⥤ F` such
that all the presheaves `Hom(A(-), Y)` belong to `E` (`cocontinuous_restrict_isEquivalence`).

Applications: the universal property of the category of sheaves on a site (4gynb9uTEE4-26575), of
`Ind_κ(C)` when `C` has colimits of size `< κ` (4gynb9uTEE4-3791, -17880), and of the category of
realizations in sets of a theory defined by limits of given types (4gynb9uTEE4-22054, -22118).

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposés I to IV
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section General

variable {C : Type u} [SmallCategory C] {F : Type u₃} [Category.{u} F]

/-- The extension of `A : C ⥤ F` to a functor on presheaves which has `Y ↦ Hom(A(-), Y)` as a right
adjoint. -/
theorem exists_presheaf_extension [HasColimitsOfSize.{u, u} F] (A : C ⥤ F) :
    ∃ L : (Cᵒᵖ ⥤ Type u) ⥤ F, Nonempty (yoneda ⋙ L ≅ A) ∧
      Nonempty (L ⊣ Presheaf.restrictedYoneda A) := by
  let L := shrinkYoneda.{u}.leftKanExtension A
  let α := shrinkYoneda.{u}.leftKanExtensionUnit A
  exact ⟨L, ⟨isoWhiskerRight shrinkYonedaIsoYoneda.symm L ≪≫ (asIso α).symm⟩,
    ⟨(Presheaf.restrictedShrinkYonedaAdjunction α).ofNatIsoRight
      (Presheaf.restrictedYonedaIso A).symm⟩⟩

/-- A functor on presheaves commuting with small colimits is left adjoint to
`Y ↦ Hom(L(Hom(-, X)), Y)`. -/
theorem exists_adjunction_of_cocontinuous [HasColimitsOfSize.{u, u} F]
    (L : (Cᵒᵖ ⥤ Type u) ⥤ F) [PreservesColimitsOfSize.{u, u} L] :
    Nonempty (L ⊣ Presheaf.restrictedYoneda (yoneda ⋙ L)) := by
  let e : shrinkYoneda.{u} ⋙ L ≅ yoneda ⋙ L := isoWhiskerRight shrinkYonedaIsoYoneda L
  have := Presheaf.isLeftKanExtension_along_shrinkYoneda_of_preservesColimits e
  exact ⟨(Presheaf.restrictedShrinkYonedaAdjunction e.inv).ofNatIsoRight
    (Presheaf.restrictedYonedaIso _).symm⟩

variable {E : Type u₁} [Category.{u} E] (i : C ⥤ E)

/-- The canonical natural transformation `Hom(-, X) ⟶ Hom(i(-), i(X))`. -/
@[simps]
def yonedaToRestricted : yoneda ⟶ i ⋙ Presheaf.restrictedYoneda i where
  app X := { app := fun Y => ↾fun f => i.map f
             naturality := fun Y Z g => by ext f; exact i.map_comp g.unop f }
  naturality X Y f := by ext Z g; exact i.map_comp g f

/-- A morphism `Hom(-, X) ⟶ Hom(i(-), Y)` extends uniquely to `Hom(i(-), i(X))`, for `i` dense. -/
theorem yonedaToRestricted_bijective [i.IsDense] (X : C) (Y : E) :
    Function.Bijective (fun g : (i ⋙ Presheaf.restrictedYoneda i).obj X ⟶
      (Presheaf.restrictedYoneda i).obj Y => (yonedaToRestricted i).app X ≫ g) := by
  have h : (fun f : i.obj X ⟶ Y => yonedaEquiv ((yonedaToRestricted i).app X ≫
      (Presheaf.restrictedYoneda i).map f)) = id := by
    funext f
    have : i.map (𝟙 X) ≫ f = f := by simp
    exact this
  have h₁ : Function.Bijective (fun f : i.obj X ⟶ Y => (yonedaToRestricted i).app X ≫
      (Presheaf.restrictedYoneda i).map f) :=
    (yonedaEquiv.bijective.of_comp_iff' _).1 (by
      change Function.Bijective (fun f : i.obj X ⟶ Y => yonedaEquiv _)
      rw [h]; exact Function.bijective_id)
  exact (Function.Bijective.of_comp_iff _
    ((Functor.FullyFaithful.ofFullyFaithful (Presheaf.restrictedYoneda i)).homEquiv
      (X := i.obj X) (Y := Y)).bijective).1 h₁

/-- The functors `A : C ⥤ F` such that the presheaves `Hom(A(-), Y)` are of the form
`Hom(i(-), X)`. -/
def homIn : ObjectProperty (C ⥤ F) :=
  fun A => ∀ Y, (Presheaf.restrictedYoneda i).essImage ((Presheaf.restrictedYoneda A).obj Y)

variable {i} in
/-- If all the `Hom(A(-), Y)` are of the form `Hom(i(-), X)`, then `A` extends along `i` to a
functor with a right adjoint. -/
theorem homIn.exists_extension [i.IsDense] [HasColimitsOfSize.{u, u} F] {A : C ⥤ F}
    (hA : homIn i A) : ∃ G : E ⥤ F, G.IsLeftAdjoint ∧ Nonempty (i ⋙ G ≅ A) := by
  obtain ⟨L, ⟨e⟩, ⟨adj⟩⟩ := exists_presheaf_extension A
  let r := Presheaf.restrictedYoneda i
  have : IsIso (whiskerRight (yonedaToRestricted i) L) := by
    suffices ∀ X, IsIso ((whiskerRight (yonedaToRestricted i) L).app X) from
      NatIso.isIso_of_isIso_app _
    intro X
    change IsIso (L.map ((yonedaToRestricted i).app X))
    rw [isIso_iff_coyoneda_map_bijective]
    intro Y
    obtain ⟨X', ⟨e'⟩⟩ := hA Y
    let t := (adj.homEquiv (r.obj (i.obj X)) Y).trans (Iso.homToEquiv e'.symm)
    let t' := (adj.homEquiv (yoneda.obj X) Y).trans (Iso.homToEquiv e'.symm)
    have h := yonedaToRestricted_bijective i X X'
    have h' : (fun g : L.obj (r.obj (i.obj X)) ⟶ Y =>
        L.map ((yonedaToRestricted i).app X) ≫ g) = t'.symm ∘ (fun g =>
          (yonedaToRestricted i).app X ≫ g) ∘ t := by
      funext g
      apply t'.injective
      simp [t, t', Iso.homToEquiv, r, Adjunction.homEquiv_naturality_left]
    exact h' ▸ t'.symm.bijective.comp (h.comp t.bijective)
  let R : F ⥤ E := r.essImage.lift (Presheaf.restrictedYoneda A) hA ⋙ r.toEssImage.inv
  let c : R ⋙ r ≅ 𝟭 F ⋙ Presheaf.restrictedYoneda A :=
    isoWhiskerLeft (r.essImage.lift (Presheaf.restrictedYoneda A) hA)
      (isoWhiskerRight r.toEssImage.asEquivalence.counitIso r.essImage.ι)
  refine ⟨r ⋙ L, ⟨R, ⟨adj.restrictFullyFaithful (.ofFullyFaithful r) (.id F)
    (Iso.refl (r ⋙ L)) c.symm⟩⟩, ⟨?_⟩⟩
  exact (asIso (whiskerRight (yonedaToRestricted i) L)).symm ≪≫ e

/-- A functor commuting with small colimits is extended from any dense small subcategory. -/
theorem isExtendedAt_of_cocontinuous [i.IsDense] (G : E ⥤ F) [PreservesColimitsOfSize.{u, u} G]
    (X : E) : IsExtendedAt i G X := by
  have h : IsColimit ((LeftExtension.mk _ (rightUnitor i).inv).coconeAt X) := i.denseAt X
  let c : Cocone ((CostructuredArrow.proj i X ⋙ i) ⋙ G) := (selfExtension i G).coconeAt X
  have h' : IsColimit c := (isColimitOfPreserves G h).ofIsoColimit
    (Cocone.ext (Iso.refl _) (fun g => by simp [c]))
  exact ⟨h'⟩

variable [(Presheaf.restrictedYoneda i).IsRightAdjoint]

/-- If `E` is reflective in `Ĉ` and `G : E ⥤ F` commutes with small colimits, the presheaves
`Hom(G(i(-)), Y)` belong to `E`. -/
theorem homIn_of_cocontinuous [i.IsDense] [HasColimitsOfSize.{u, u} F] (G : E ⥤ F)
    [PreservesColimitsOfSize.{u, u} G] : homIn i (i ⋙ G) := by
  intro Y
  let r := Presheaf.restrictedYoneda i
  let _ : Reflective r := ⟨_, Adjunction.ofIsRightAdjoint r⟩
  let l := reflector r
  let adj : l ⊣ r := reflectorAdjunction r
  -- `l` extends `i`
  have h₀ : IsIso (whiskerRight (yonedaToRestricted i) l) := by
    suffices ∀ X, IsIso ((whiskerRight (yonedaToRestricted i) l).app X) from
      NatIso.isIso_of_isIso_app _
    intro X
    change IsIso (l.map ((yonedaToRestricted i).app X))
    rw [isIso_iff_coyoneda_map_bijective]
    intro Y
    have h := yonedaToRestricted_bijective i X Y
    have h' : (fun g : l.obj (r.obj (i.obj X)) ⟶ Y =>
        l.map ((yonedaToRestricted i).app X) ≫ g) = (adj.homEquiv _ _).symm ∘ (fun g =>
          (yonedaToRestricted i).app X ≫ g) ∘ adj.homEquiv _ _ := by
      funext g
      apply (adj.homEquiv _ _).injective
      simp [r, Adjunction.homEquiv_naturality_left]
    exact h' ▸ (adj.homEquiv _ _).symm.bijective.comp (h.comp (adj.homEquiv _ _).bijective)
  let e : yoneda ⋙ l ≅ i := asIso (whiskerRight (yonedaToRestricted i) l) ≪≫
    isoWhiskerLeft i (asIso adj.counit) ≪≫ rightUnitor i
  have : PreservesColimitsOfSize.{u, u} l := adj.leftAdjoint_preservesColimits
  obtain ⟨adj'⟩ := exists_adjunction_of_cocontinuous (l ⋙ G)
  let r' := Presheaf.restrictedYoneda (yoneda ⋙ l ⋙ G)
  -- the unit at `Q = r' Y` is split by the adjoint of the counit
  let Q := r'.obj Y
  let ν : Q ⟶ r.obj (l.obj Q) := adj.unit.app Q
  have : IsIso (l.map ν) := by
    have := adj.left_triangle_components Q
    exact IsIso.of_isIso_fac_right this
  let ρ : r.obj (l.obj Q) ⟶ Q :=
    adj'.homEquiv _ _ (inv (G.map (l.map ν)) ≫ (adj'.homEquiv _ _).symm (𝟙 Q))
  have hρ : ν ≫ ρ = 𝟙 Q := by
    rw [← adj'.homEquiv_naturality_left]
    simp
  have : IsSplitMono (adj.unit.app Q) := ⟨⟨⟨ρ, hρ⟩⟩⟩
  have hQ : r.essImage Q := mem_essImage_of_unit_isSplitMono
  let e' : i ⋙ G ≅ yoneda ⋙ l ⋙ G := isoWhiskerRight e.symm G
  refine Functor.essImage.ofIso ?_ hQ
  exact NatIso.ofComponents (fun X => ((yoneda.obj Y).mapIso (e'.app X.unop).op))
    (fun f => by
      ext g
      have := e'.hom.naturality_assoc f.unop g
      exact this.symm)

/-- **Universal property of a reflective subcategory of `Ĉ`.** For a category `F` with small
colimits and small `Hom`s, restriction along `i` is an equivalence from the functors `E ⥤ F`
commuting with small colimits to the functors `A : C ⥤ F` such that the `Hom(A(-), Y)` belong to
`E`. -/
theorem cocontinuous_restrict_isEquivalence [i.IsDense] [HasColimitsOfSize.{u, u} F] :
    (restrict i (fun G : E ⥤ F => PreservesColimitsOfSize.{u, u} G) (homIn i)
      (fun G _ => homIn_of_cocontinuous i G)).IsEquivalence :=
  restrict_isEquivalence i _ _ _ (fun G _ X => isExtendedAt_of_cocontinuous i G X) (fun A hA => by
    obtain ⟨G, _, h⟩ := homIn.exists_extension hA
    exact ⟨G, inferInstance, h⟩)

include i in
/-- A functor commuting with small colimits, from a reflective subcategory `E` of `Ĉ` to a category
with small colimits and small `Hom`s, has a right adjoint. -/
theorem isLeftAdjoint_of_cocontinuous [i.IsDense] [HasColimitsOfSize.{u, u} F] (G : E ⥤ F)
    [hG : PreservesColimitsOfSize.{u, u} G] : G.IsLeftAdjoint := by
  obtain ⟨G', h, ⟨e⟩⟩ := (homIn_of_cocontinuous i G).exists_extension
  have hG' : PreservesColimitsOfSize.{u, u} G' := inferInstance
  have hR (G : E ⥤ F) (_ : PreservesColimitsOfSize.{u, u} G) : homIn i (i ⋙ G) :=
    homIn_of_cocontinuous i G
  have := cocontinuous_restrict_isEquivalence (F := F) i
  let Q : ObjectProperty (E ⥤ F) := fun G => PreservesColimitsOfSize.{u, u} G
  let e' : (⟨G', hG'⟩ : Q.FullSubcategory) ≅ ⟨G, hG⟩ :=
    (restrict i Q (homIn i) hR).preimageIso
      (ObjectProperty.isoMk _ e)
  have e'' : G' ≅ G := Q.ι.mapIso e'
  exact Functor.isLeftAdjoint_of_iso e''

end General

end

end Buffalo.Topos.Envelope
