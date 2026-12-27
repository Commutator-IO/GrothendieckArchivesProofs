/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ContinuousModels
public import Buffalo.CategoryTheory.ToposPart05b
import Grothendieck.Attr

/-!
# Buffalo, topos theory: morphisms of theories and adjoint functors

Let `S`, `S'` be accessible categories with small colimits, the categories of set-valued
realizations of the theories `T`, `T'` represented by `R = Sᵒᵖ`, `R' = S'ᵒᵖ`. A morphism `T ⟶ T'` is
a functor `R' ⥤ R` commuting with small limits, that is, a functor `S' ⥤ S` commuting with small
colimits. We prove that it has a right adjoint, which is the functor `T(Set) ⟶ T'(Set)`, and that
the functors `S ⥤ S'` so obtained are the accessible functors commuting with small limits. Entries
4gynb9uTEE4-4391, -4454, -4664, -4853, -6306, -6499 and -23211 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Adjoint functors between accessible categories with small colimits -/

section Adjoint

variable {S : Type u₁} [Category.{u} S] [IsAccessibleCategory.{u} S]
  {S' : Type u₂} [Category.{u} S'] [IsAccessibleCategory.{u} S']

omit [IsAccessibleCategory.{u} S] in
variable (S') in
/-- An accessible category has a small strictly generating full subcategory made of
`κ`-presentable objects. -/
theorem exists_dense_presentable : ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular) (C : Type u)
    (_ : SmallCategory C) (i : C ⥤ S'), i.IsDense ∧ ∀ X, IsCardinalPresentable (i.obj X) κ := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{u} S'
  have h := smallPresentableι_generator κ S'
  exact ⟨κ, inferInstance, SmallPresentable κ S', inferInstance, smallPresentableι κ S',
    isDense_of_generator κ _ h,
    fun X => h.le_isCardinalPresentable _ (ObjectProperty.ofObj_apply _ X)⟩

variable (S') in
/-- An accessible category with small colimits has small limits. -/
theorem hasLimits_of_isAccessibleCategory [HasColimitsOfSize.{u, u} S'] :
    HasLimitsOfSize.{u, u} S' := by
  obtain ⟨_, _, C, _, i, _, _⟩ := exists_dense_presentable S'
  let _ : Reflective (Presheaf.restrictedYoneda i) :=
    ⟨_, Adjunction.ofIsRightAdjoint (Presheaf.restrictedYoneda i)⟩
  exact ⟨fun J _ => hasLimitsOfShape_of_reflective (Presheaf.restrictedYoneda i)⟩

/-- A right adjoint functor between accessible categories is accessible. -/
theorem isAccessible_of_isRightAdjoint (G : S ⥤ S') [G.IsRightAdjoint] : G.IsAccessible.{u} := by
  obtain ⟨κ, _, C, _, i, _, hi⟩ := exists_dense_presentable S'
  let L := G.leftAdjoint
  let adj : L ⊣ G := Adjunction.ofIsRightAdjoint G
  let P : ObjectProperty S := ObjectProperty.ofObj (i ⋙ L).obj
  obtain ⟨κ₂, _, h₂⟩ := P.le_isCardinalPresentable.{u}
  have key (κ' : Cardinal.{u}) [Fact κ'.IsRegular] (h : κ ≤ κ') (h' : κ₂ ≤ κ') :
      G.IsCardinalAccessible κ' := by
    have := restrictedYoneda_isCardinalAccessible κ' i
      (fun X => have := hi X; isCardinalPresentable_of_le _ h)
    have := restrictedYoneda_isCardinalAccessible κ' (i ⋙ L)
      (fun X => isCardinalPresentable_monotone S h' _ (h₂ _ (ObjectProperty.ofObj_apply _ X)))
    let e : Presheaf.restrictedYoneda (i ⋙ L) ≅ G ⋙ Presheaf.restrictedYoneda i :=
      NatIso.ofComponents (fun Y => NatIso.ofComponents
        (fun X => Equiv.toIso (adj.homEquiv (i.obj X.unop) Y))
        (fun f => by ext g; exact adj.homEquiv_naturality_left (i.map f.unop) g))
        (fun f => by ext X g; exact adj.homEquiv_naturality_right g f)
    refine ⟨fun J _ _ => ?_⟩
    have := (Presheaf.restrictedYoneda i).preservesColimitsOfShape_of_isCardinalAccessible κ' J
    have := (Presheaf.restrictedYoneda (i ⋙ L)).preservesColimitsOfShape_of_isCardinalAccessible
      κ' J
    have : PreservesColimitsOfShape J (G ⋙ Presheaf.restrictedYoneda i) :=
      preservesColimitsOfShape_of_natIso e
    exact preservesColimitsOfShape_of_reflects_of_preserves G (Presheaf.restrictedYoneda i)
  rcases le_total κ κ₂ with h | h
  · have := key κ₂ h le_rfl
    exact Functor.isAccessible_of_isCardinalAccessible G κ₂
  · have := key κ le_rfl h
    exact Functor.isAccessible_of_isCardinalAccessible G κ

omit [IsAccessibleCategory.{u} S'] in
/-- 4gynb9uTEE4-4454 (1:14:14) [prop] Between accessible categories with small colimits, a functor
has a right adjoint if and only if it commutes with small colimits ... -/
@[buffalo "4gynb9uTEE4-4454"]
theorem isLeftAdjoint_iff [HasColimitsOfSize.{u, u} S] [HasColimitsOfSize.{u, u} S']
    (F : S ⥤ S') : F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{u, u} F := by
  refine ⟨fun _ => inferInstance, fun _ => ?_⟩
  obtain ⟨_, _, C, _, i, _, _⟩ := exists_dense_presentable S
  exact isLeftAdjoint_of_cocontinuous i F

/-- ... and a left adjoint if and only if it commutes with small limits and is accessible. -/
@[buffalo "4gynb9uTEE4-4454"]
theorem isRightAdjoint_iff [HasColimitsOfSize.{u, u} S] (F : S ⥤ S') :
    F.IsRightAdjoint ↔ PreservesLimitsOfSize.{u, u} F ∧ F.IsAccessible.{u} := by
  constructor
  · intro _
    exact ⟨inferInstance, isAccessible_of_isRightAdjoint F⟩
  · rintro ⟨_, _⟩
    have := hasLimits_of_isAccessibleCategory S
    exact Buffalo.Topos.Part05.isRightAdjoint_of_accessible F

end Adjoint

/-! ## Morphisms of theories -/

section Morphisms

variable {S : Type u₁} [Category.{u} S] {S' : Type u₂} [Category.{u} S']

variable (S) in
/-- The category `T(Set)` of the functors `R = Sᵒᵖ ⥤ Set` commuting with small limits. -/
abbrev SetRealizations :=
  ObjectProperty.FullSubcategory (fun P : Sᵒᵖ ⥤ Type u => PreservesLimitsOfSize.{u, u} P)

variable (S) in
/-- The functor `S = Rᵒᵖ ⥤ T(Set)`, `X ↦ Hom(-, X)`; it is an equivalence if `S` is accessible with
small colimits. -/
abbrev toSetRealizations : S ⥤ SetRealizations S :=
  ObjectProperty.lift (fun P : Sᵒᵖ ⥤ Type u => PreservesLimitsOfSize.{u, u} P) yoneda
    (fun X => inferInstanceAs (PreservesLimitsOfSize.{u, u} (yoneda.obj X)))

instance [IsAccessibleCategory.{u} S] [HasColimitsOfSize.{u, u} S] :
    (toSetRealizations S).IsEquivalence := by
  obtain ⟨_, _, C, _, i, _, _⟩ := exists_dense_presentable S
  exact yoneda_lift_isEquivalence i

variable (L : S' ⥤ S) [PreservesColimitsOfSize.{u, u} L] (F : Type u₃) [Category.{v₃} F]

/-- The functor `T(F) ⥤ T'(F)` defined by the functor `R' ⥤ R` commuting with small limits
opposite to `L : S' ⥤ S`: restriction along `R' ⥤ R`. -/
abbrev theoryMap :
    ObjectProperty.FullSubcategory (fun P : Sᵒᵖ ⥤ F => PreservesLimitsOfSize.{u, u} P) ⥤
      ObjectProperty.FullSubcategory (fun P : S'ᵒᵖ ⥤ F => PreservesLimitsOfSize.{u, u} P) :=
  restrict L.op _ _ (fun G hG => by
    have : PreservesLimitsOfSize.{u, u} G := hG
    have : PreservesLimitsOfSize.{u, u} L.op := preservesLimitsOfSize_op L
    exact comp_preservesLimits _ _)

/-- 4gynb9uTEE4-4664 (1:17:44) [prop] A morphism of theories `T ⟶ T'` is a functor `R' ⥤ R`
commuting with small limits, that is, a functor `L : S' ⥤ S` commuting with small colimits; it has
a right adjoint (`isLeftAdjoint_iff`), and any right adjoint `G : S ⥤ S'` of `L` is the functor
`T(Set) ⥤ T'(Set)`, when `S` is identified with `T(Set)` and `S'` with `T'(Set)`. -/
@[buffalo "4gynb9uTEE4-4664"]
def theoryMapIso {G : S ⥤ S'} (adj : L ⊣ G) :
    toSetRealizations S ⋙ theoryMap L (Type u) ≅ G ⋙ toSetRealizations S' :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun Y => Equiv.toIso (adj.homEquiv Y.unop X))
    (fun f => by ext g; exact adj.homEquiv_naturality_left f.unop g)))
    (fun f => by ext Y g; exact adj.homEquiv_naturality_right g f)

/-- The functor `G ↦ left adjoint of G`, from the opposite of the category of the functors `S ⥤ S'`
having a left adjoint, to that of the functors `S' ⥤ S` having a right adjoint. -/
def leftAdjointFunctor (S : Type u₁) [Category.{v₁} S] (S' : Type u₂) [Category.{v₂} S'] :
    (ObjectProperty.FullSubcategory (fun G : S ⥤ S' => G.IsRightAdjoint))ᵒᵖ ⥤
      ObjectProperty.FullSubcategory (fun L : S' ⥤ S => L.IsLeftAdjoint) where
  obj G := ⟨@Functor.leftAdjoint _ _ _ _ G.unop.obj G.unop.property,
    ⟨_, ⟨@Adjunction.ofIsRightAdjoint _ _ _ _ G.unop.obj G.unop.property⟩⟩⟩
  map {G G'} a := ObjectProperty.homMk ((conjugateEquiv
    (@Adjunction.ofIsRightAdjoint _ _ _ _ G'.unop.obj G'.unop.property)
    (@Adjunction.ofIsRightAdjoint _ _ _ _ G.unop.obj G.unop.property)).symm a.unop.hom)
  map_id G := by
    ext1
    exact conjugateEquiv_symm_id _
  map_comp a b := by
    ext1
    exact (conjugateEquiv_symm_comp _ _ _ b.unop.hom a.unop.hom).symm

instance (S : Type u₁) [Category.{v₁} S] (S' : Type u₂) [Category.{v₂} S'] :
    (leftAdjointFunctor S S').IsEquivalence where
  faithful := ⟨fun {G G'} a b h => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
    ((conjugateEquiv _ _).symm.injective ((ObjectProperty.ι _).congr_map h)))⟩
  full := ⟨fun {G G'} b => ⟨Quiver.Hom.op (ObjectProperty.homMk ((conjugateEquiv
    (@Adjunction.ofIsRightAdjoint _ _ _ _ G'.unop.obj G'.unop.property)
    (@Adjunction.ofIsRightAdjoint _ _ _ _ G.unop.obj G.unop.property)) b.hom)), by
    ext1
    exact (conjugateEquiv _ _).symm_apply_apply b.hom⟩⟩
  essSurj := ⟨fun L => by
    have : L.obj.IsLeftAdjoint := L.property
    refine ⟨op ⟨L.obj.rightAdjoint, inferInstance⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact (Adjunction.ofIsRightAdjoint L.obj.rightAdjoint).leftAdjointUniq
      (Adjunction.ofIsLeftAdjoint L.obj)⟩

variable (S S') in
/-- 4gynb9uTEE4-4853 (1:20:53) [prop] The functors `S ⥤ S'` arising from the morphisms of theories
`T ⟶ T'` are those that commute with small limits and are accessible: `G ↦ left adjoint of G` is an
equivalence from the opposite of their category to the category of the functors `S' ⥤ S` commuting
with small colimits, which are the morphisms `T ⟶ T'`. -/
@[buffalo "4gynb9uTEE4-4853"]
theorem exists_theoryMorphisms_equivalence [IsAccessibleCategory.{u} S]
    [IsAccessibleCategory.{u} S'] [HasColimitsOfSize.{u, u} S] [HasColimitsOfSize.{u, u} S'] :
    ∃ Φ : (ObjectProperty.FullSubcategory (fun G : S ⥤ S' =>
        PreservesLimitsOfSize.{u, u} G ∧ G.IsAccessible.{u}))ᵒᵖ ≌
      ObjectProperty.FullSubcategory (fun L : S' ⥤ S => PreservesColimitsOfSize.{u, u} L),
      ∀ G, Nonempty ((Φ.functor.obj G).obj ⊣ G.unop.obj) := by
  have e₁ : (fun G : S ⥤ S' => PreservesLimitsOfSize.{u, u} G ∧ G.IsAccessible.{u}) =
    fun G => G.IsRightAdjoint := funext fun G => propext (isRightAdjoint_iff G).symm
  have e₂ : (fun L : S' ⥤ S => PreservesColimitsOfSize.{u, u} L) = fun L => L.IsLeftAdjoint :=
    funext fun G => propext (isLeftAdjoint_iff G).symm
  rw [e₁, e₂]
  exact ⟨(leftAdjointFunctor S S').asEquivalence, fun G =>
    ⟨@Adjunction.ofIsRightAdjoint _ _ _ _ G.unop.obj G.unop.property⟩⟩

/-- 4gynb9uTEE4-6306 (1:45:06) [prop] For a morphism of theories `T ⟶ T'`, given by
`L : S' ⥤ S`, the functor `T(Set) ⥤ T'(Set)` has a left adjoint (free structure). -/
@[buffalo "4gynb9uTEE4-6306"]
theorem theoryMap_isRightAdjoint [IsAccessibleCategory.{u} S] [IsAccessibleCategory.{u} S']
    [HasColimitsOfSize.{u, u} S] [HasColimitsOfSize.{u, u} S'] :
    (theoryMap L (Type u)).IsRightAdjoint := by
  have := (isLeftAdjoint_iff L).2 inferInstance
  have e : theoryMap L (Type u) ≅
      (toSetRealizations S).inv ⋙ L.rightAdjoint ⋙ toSetRealizations S' :=
    (leftUnitor _).symm ≪≫ isoWhiskerRight (toSetRealizations S).asEquivalence.counitIso.symm _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (theoryMapIso L (Adjunction.ofIsLeftAdjoint L))
  exact Functor.isRightAdjoint_of_iso e.symm

/-- 4gynb9uTEE4-6499 (1:48:19) [prop] The morphism of theories `T ⟶ T'` given by `L : S' ⥤ S` is
fully faithful (`T(F) ⥤ T'(F)` is fully faithful for every category `F` with small limits: `T` is
a full subtheory of `T'`) if and only if `T(Set) ⥤ T'(Set)`, that is, the right adjoint `S ⥤ S'` of
`L`, is fully faithful, if and only if `L` makes `S` the category of fractions of `S'` for the
arrows which it inverts. -/
@[buffalo "4gynb9uTEE4-6499"]
theorem fullSubtheory_tfae {G : S ⥤ S'} (adj : L ⊣ G) :
    [∀ (F : Type (u + 1)) [Category.{u} F] [HasLimitsOfSize.{u, u} F],
        (theoryMap L F).Full ∧ (theoryMap L F).Faithful,
      G.Full ∧ G.Faithful,
      L.IsLocalization ((MorphismProperty.isomorphisms S).inverseImage L)].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨_, _⟩ := h (Type u)
    have e := theoryMapIso L adj
    have h₁ : (G ⋙ toSetRealizations S').Full := Functor.Full.of_iso e
    have h₂ : (G ⋙ toSetRealizations S').Faithful := Functor.Faithful.of_iso e
    exact ⟨Functor.Full.of_comp_faithful G (toSetRealizations S'),
      Functor.Faithful.of_comp G (toSetRealizations S')⟩
  tfae_have 2 → 3 := by
    rintro ⟨_, _⟩
    exact adj.isLocalization
  tfae_have 3 → 1 := by
    intro _ F _ _
    let W := ((MorphismProperty.isomorphisms S).inverseImage L).op
    have h₁ := (inferInstance : (Localization.whiskeringLeftFunctor' L.op W F).Full)
    have h₂ := (inferInstance : (Localization.whiskeringLeftFunctor' L.op W F).Faithful)
    exact ⟨⟨fun f => ⟨ObjectProperty.homMk (h₁.map_surjective f.hom).choose,
      ObjectProperty.hom_ext _ (h₁.map_surjective f.hom).choose_spec⟩⟩,
      ⟨fun h => ObjectProperty.hom_ext _ (h₂.map_injective (congrArg (fun t => t.hom) h))⟩⟩
  tfae_finish

end Morphisms

end

end Buffalo.Topos.Envelope
