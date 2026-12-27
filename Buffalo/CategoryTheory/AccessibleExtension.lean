/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.EnvelopeTheorems
import Grothendieck.Attr

/-!
# Buffalo, topos theory: accessible functors as extensions `Ind_π(f)`

A `κ`-accessible category `E` is the envelope of its full subcategory `E_κ` of `κ`-presentable
objects under `κ`-filtered colimits (`accessible_isColimEnvelope`), so that the functors `E ⥤ F`
commuting with `κ`-filtered colimits are the extensions `Ind_κ(f)` of the functors `f : E_κ ⥤ F`.
Entries 4gynb9uTEE4-3075, -3135, -3460, -17684 and -19978 of `docs/buffalo-topos/index.tex`.

The lecturer's `π`-accessible objects and functors are Mathlib's for the regular cardinal `κ = π⁺`
(`Buffalo.CategoryTheory.ToposPart06a`).

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- The `κ`-filtered small categories, as a family of shapes. -/
abbrev FilteredShape (κ : Cardinal.{w}) [Fact κ.IsRegular] : Type (w + 1) :=
  {J : Cat.{w, w} // IsCardinalFiltered J κ}

section Accessible

variable (E : Type u₁) [Category.{v₁} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- A `κ`-accessible category is the envelope of the category `E_κ` of its `κ`-presentable objects
under `κ`-filtered colimits. -/
theorem accessible_isColimEnvelope [IsCardinalAccessibleCategory E κ] : IsColimEnvelope
    (isCardinalPresentable E κ).ι (fun J : FilteredShape κ => (J.val : Type w)) where
  full := inferInstance
  faithful := inferInstance
  presentable X J := by
    have := J.property
    have : IsCardinalPresentable ((isCardinalPresentable E κ).ι.obj X) κ := X.property
    exact preservesColimitsOfShape_of_isCardinalPresentable _ κ J.val
  generates Y := by
    obtain ⟨J, _, hJ, ⟨p⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable E κ).exists_colimitsOfShape Y
    exact .of_colimitPresentation (a := ⟨Cat.of J, hJ⟩) p.toColimitPresentation
      (fun j => .of_mem _ (ObjectProperty.ofObj_apply (isCardinalPresentable E κ).ι.obj
        ⟨_, p.prop_diag_obj j⟩))

variable {E} {F : Type u₃} [Category.{v₃} F]

theorem isCardinalAccessible_iff_shapes (G : E ⥤ F) :
    G.IsCardinalAccessible κ ↔ ∀ J : FilteredShape κ, PreservesColimitsOfShape (J.val : Type w) G :=
  ⟨fun _ J => have := J.property; G.preservesColimitsOfShape_of_isCardinalAccessible κ J.val,
    fun h => ⟨fun J _ hJ => h ⟨Cat.of J, hJ⟩⟩⟩

theorem hasColimitsOfShape_filteredShape [HasCardinalFilteredColimits.{w} F κ]
    (J : FilteredShape κ) : HasColimitsOfShape (J.val : Type w) F :=
  have := J.property
  HasCardinalFilteredColimits.hasColimitsOfShape (C := F) κ J.val

variable [IsCardinalAccessibleCategory E κ] [HasCardinalFilteredColimits.{w} F κ]

variable (E F) in
/-- Restriction to `E_κ` is an equivalence from the `κ`-accessible functors `E ⥤ F` to all functors
`E_κ ⥤ F`. -/
theorem accessible_universal : (restrictAll (isCardinalPresentable E κ).ι
    (fun G : E ⥤ F => G.IsCardinalAccessible κ)).IsEquivalence :=
  have := hasColimitsOfShape_filteredShape (F := F) κ
  (accessible_isColimEnvelope E κ).isEquivalence F _ (isCardinalAccessible_iff_shapes κ)

/-- The extension `Ind_κ(f) : E ⥤ F` of a functor `f : E_κ ⥤ F`. -/
def indExtension (f : (isCardinalPresentable E κ).FullSubcategory ⥤ F) : E ⥤ F :=
  have := accessible_universal E κ F
  ((restrictAll (isCardinalPresentable E κ).ι
    (fun G : E ⥤ F => G.IsCardinalAccessible κ)).objPreimage f).obj

instance (f : (isCardinalPresentable E κ).FullSubcategory ⥤ F) :
    (indExtension κ f).IsCardinalAccessible κ :=
  have := accessible_universal E κ F
  ((restrictAll (isCardinalPresentable E κ).ι
    (fun G : E ⥤ F => G.IsCardinalAccessible κ)).objPreimage f).property

/-- `Ind_κ(f)` extends `f`. -/
def indExtensionIso (f : (isCardinalPresentable E κ).FullSubcategory ⥤ F) :
    (isCardinalPresentable E κ).ι ⋙ indExtension κ f ≅ f :=
  have := accessible_universal E κ F
  (restrictAll (isCardinalPresentable E κ).ι
    (fun G : E ⥤ F => G.IsCardinalAccessible κ)).objObjPreimageIso f

/-- Two `κ`-accessible functors on `E` with isomorphic restrictions to `E_κ` are isomorphic. -/
theorem nonempty_iso_of_restrict {G G' : E ⥤ F} [hG : G.IsCardinalAccessible κ]
    [hG' : G'.IsCardinalAccessible κ]
    (e : (isCardinalPresentable E κ).ι ⋙ G ≅ (isCardinalPresentable E κ).ι ⋙ G') :
    Nonempty (G ≅ G') := by
  have := accessible_universal E κ F
  let P : ObjectProperty (E ⥤ F) := fun G => G.IsCardinalAccessible κ
  exact ⟨P.ι.mapIso ((restrictAll (isCardinalPresentable E κ).ι P).preimageIso
    (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) e)⟩

omit [IsCardinalAccessibleCategory E κ] [HasCardinalFilteredColimits.{w} F κ] in
/-- The restriction `E_κ ⥤ E'_κ` of a functor which preserves `κ`-presentable objects. -/
abbrev restrictPresentable (G : E ⥤ F) [G.PreservesCardinalPresentable κ] :
    (isCardinalPresentable E κ).FullSubcategory ⥤ (isCardinalPresentable F κ).FullSubcategory :=
  (isCardinalPresentable F κ).lift ((isCardinalPresentable E κ).ι ⋙ G)
    (fun X => have : IsCardinalPresentable ((isCardinalPresentable E κ).ι.obj X) κ := X.property
      inferInstanceAs (IsCardinalPresentable (G.obj ((isCardinalPresentable E κ).ι.obj X)) κ))

/-- 4gynb9uTEE4-3075 (0:51:15) [prop] If `F : E ⥤ E'` is `π`-accessible and sends `E_π` into
`E'_π`, `F` is the extension `Ind_π` of its restriction `f : E_π ⥤ E'_π`. -/
@[buffalo "4gynb9uTEE4-3075"]
theorem iso_indExtension (G : E ⥤ F) [G.IsCardinalAccessible κ] [G.PreservesCardinalPresentable κ] :
    Nonempty (G ≅ indExtension κ (restrictPresentable κ G ⋙ (isCardinalPresentable F κ).ι)) :=
  nonempty_iso_of_restrict κ (indExtensionIso κ
    (restrictPresentable κ G ⋙ (isCardinalPresentable F κ).ι)).symm

/-- `Ind_κ(f)`, for `f : E_κ ⥤ E'_κ`, is `κ`-accessible and preserves `κ`-presentable objects. -/
instance indExtension_preservesCardinalPresentable
    (f : (isCardinalPresentable E κ).FullSubcategory ⥤
      (isCardinalPresentable F κ).FullSubcategory) :
    (indExtension κ (f ⋙ (isCardinalPresentable F κ).ι)).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable F κ).prop_of_iso
      ((indExtensionIso κ (f ⋙ (isCardinalPresentable F κ).ι)).app ⟨X, hX⟩).symm
      (f.obj ⟨X, hX⟩).property

end Accessible

/-! ## Accessible functors between locally presentable categories -/

section Uniformization

variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']

/-- The uniformization theorem, with the cardinal `κ` as large as one wants. -/
theorem uniformization_ge (κ₀ : Cardinal.{w}) [Fact κ₀.IsRegular] [IsAccessibleCategory.{w} E]
    [IsAccessibleCategory.{w} E'] (G : E ⥤ E') [Functor.IsAccessible.{w} G] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), κ₀ ≤ κ ∧ IsCardinalAccessibleCategory E κ ∧
      IsCardinalAccessibleCategory E' κ ∧ G.IsCardinalAccessible κ ∧
        G.PreservesCardinalPresentable κ := by
  obtain ⟨κ₁, _, _, _, _, _⟩ := IsCardinalAccessibleCategory.uniformization G
  obtain ⟨κ, _, h₀, h₁⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  refine ⟨κ, inferInstance, h₀.le, h₁.isCardinalAccessibleCategory E,
    h₁.isCardinalAccessibleCategory E', G.isCardinalAccessible_of_le h₁.le,
    IsCardinalAccessibleCategory.uniformization_aux G h₁ (fun X hX => ?_)⟩
  exact isCardinalPresentable_monotone _ h₁.le _
    (Functor.PreservesCardinalPresentable.le_inverseImage_isCardinalPresentable G κ₁ X hX)

/-- 4gynb9uTEE4-19978 (5:32:58) [prop] If `E`, `E'` are `π₀`-accessible with small colimits,
`F : E ⥤ E'` is accessible if and only if there are `π ≥ π₀` and `f : E_π ⥤ E'_π` with
`F ≃ Ind_π(f)`. -/
@[buffalo "4gynb9uTEE4-19978"]
theorem isAccessible_iff_exists_indExtension (κ₀ : Cardinal.{w}) [Fact κ₀.IsRegular]
    [IsCardinalLocallyPresentable E κ₀] [IsCardinalLocallyPresentable E' κ₀] (G : E ⥤ E') :
    Functor.IsAccessible.{w} G ↔ ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : κ₀ ≤ κ)
      (_ : IsCardinalAccessibleCategory E κ)
      (f : (isCardinalPresentable E κ).FullSubcategory ⥤
        (isCardinalPresentable E' κ).FullSubcategory),
      Nonempty (G ≅ indExtension κ (f ⋙ (isCardinalPresentable E' κ).ι)) := by
  have : IsLocallyPresentable.{w} E := ⟨κ₀, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{w} E' := ⟨κ₀, inferInstance, inferInstance⟩
  constructor
  · intro _
    obtain ⟨κ, _, h, _, _, _, _⟩ := uniformization_ge κ₀ G
    exact ⟨κ, inferInstance, h, inferInstance, restrictPresentable κ G, iso_indExtension κ G⟩
  · rintro ⟨κ, _, _, _, f, ⟨e⟩⟩
    have := Functor.isCardinalAccessible_of_natIso e.symm κ
    exact G.isAccessible_of_isCardinalAccessible κ

/-- 4gynb9uTEE4-3135 (0:52:15) [prop] For `F` accessible there is `π₀` such that, for `π ≥ π₀`,
`F(E_π) ⊂ E'_{π^π₀}` (`E_π` the `π`-accessible objects, that is, Mathlib's `π⁺`-presentable
ones) ... -/
@[buffalo "4gynb9uTEE4-3135"]
theorem exists_map_presentable_le_pow [IsAccessibleCategory.{w} E] [IsAccessibleCategory.{w} E']
    (G : E ⥤ E') [Functor.IsAccessible.{w} G] :
    ∃ π₀ : Cardinal.{w}, Cardinal.aleph0 ≤ π₀ ∧ ∀ (π : Cardinal.{w}) (_ : π₀ ≤ π)
      (_ : Fact (Order.succ π).IsRegular) (_ : Fact (Order.succ (π ^ π₀)).IsRegular) (X : E),
      IsCardinalPresentable X (Order.succ π) →
        IsCardinalPresentable (G.obj X) (Order.succ (π ^ π₀)) := by
  obtain ⟨κ₁, hκ₁, _, _, _, _⟩ := IsCardinalAccessibleCategory.uniformization G
  have h₁ : Cardinal.aleph0 ≤ κ₁ := hκ₁.out.aleph0_le
  refine ⟨κ₁, h₁, fun π hπ _ _ X hX => ?_⟩
  have hπ' : π ≤ π ^ κ₁ := Cardinal.self_le_power π (Cardinal.one_le_aleph0.trans h₁)
  have hs : Cardinal.SharplyLT κ₁ (Order.succ (π ^ κ₁)) := by
    refine .of_pow_lt (Order.lt_succ_of_le (hπ.trans hπ')) (fun α β hα hβ => ?_)
    rw [Order.lt_succ_iff] at hβ ⊢
    refine (Cardinal.power_le_power_right hβ).trans ?_
    rw [← Cardinal.power_mul]
    refine Cardinal.power_le_power_left ((Cardinal.aleph0_pos.trans_le (h₁.trans hπ)).ne') ?_
    exact Cardinal.mul_le_of_le h₁ le_rfl hα.le
  have := IsCardinalAccessibleCategory.uniformization_aux G hs (fun X hX =>
    isCardinalPresentable_monotone _ hs.le _
      (Functor.PreservesCardinalPresentable.le_inverseImage_isCardinalPresentable G κ₁ X hX))
  have := isCardinalPresentable_of_le X (Order.succ_le_succ hπ')
  infer_instance

/-- ... so that `F(E_π) ⊂ E'_π` as soon as `π = 2^λ` with `λ ≥ π₀`. -/
@[buffalo "4gynb9uTEE4-3135"]
theorem exists_map_presentable_two_pow [IsAccessibleCategory.{w} E] [IsAccessibleCategory.{w} E']
    (G : E ⥤ E') [Functor.IsAccessible.{w} G] :
    ∃ π₀ : Cardinal.{w}, ∀ (lam : Cardinal.{w}) (_ : π₀ ≤ lam)
      (_ : Fact (Order.succ ((2 : Cardinal.{w}) ^ lam)).IsRegular),
      G.PreservesCardinalPresentable (Order.succ ((2 : Cardinal.{w}) ^ lam)) := by
  obtain ⟨π₀, h₀, h⟩ := exists_map_presentable_le_pow G
  refine ⟨π₀, fun lam hlam hreg => ⟨fun X hX => ?_⟩⟩
  have e : ((2 : Cardinal.{w}) ^ lam) ^ π₀ = 2 ^ lam := by
    rw [← Cardinal.power_mul,
      Cardinal.mul_eq_left (h₀.trans hlam) hlam (Cardinal.aleph0_pos.trans_le h₀).ne']
  have := h (2 ^ lam) (hlam.trans (Cardinal.cantor lam).le) hreg (by rw [e]; exact hreg) X hX
  simp only [e] at this
  exact this

end Uniformization

/-! ## `Ind(C)` -/

section Ind

variable (C : Type u) [Category.{v} C]

/-- `Ind(C)` is the envelope of `C` under small filtered colimits. -/
theorem ind_isColimEnvelope : IsColimEnvelope (Ind.yoneda (C := C))
    (fun J : {J : Cat.{v, v} // IsFiltered J} => (J.val : Type v)) where
  full := inferInstance
  faithful := inferInstance
  presentable X J := by
    have := J.property
    let e : coyoneda.obj (op (Ind.yoneda.obj X)) ⋙ uliftFunctor.{u} ≅
        Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op X) ⋙ uliftFunctor.{u} :=
      NatIso.ofComponents (fun Y => Equiv.toIso (Equiv.ulift.trans
        (Ind.inclusion.fullyFaithful.homEquiv.trans
          (((Ind.yonedaCompInclusion.app X).homCongr (Iso.refl _)).trans
            (yonedaEquiv.trans Equiv.ulift.symm)))))
        (fun f => by ext g; simp [yonedaEquiv])
    have := preservesColimitsOfShape_of_natIso (J := (J.val : Type v)) e.symm
    exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{u}
  generates Y := by
    let P := Y.presentation
    refine .of_isoClosure (Ind.colimitPresentationCompYoneda Y)
      (.of_colimitPresentation (a := ⟨Cat.of P.I, inferInstanceAs (IsFiltered P.I)⟩)
        (ColimitPresentation.colimit (P.F ⋙ Ind.yoneda)) (fun j => ?_))
    exact .of_mem _ (ObjectProperty.ofObj_apply _ (P.F.obj j))

/-- 4gynb9uTEE4-17684 (4:54:44) [prop] `C → Ind(C)` is universal: for `E` with filtered colimits,
restriction to `C` is an equivalence from the functors `Ind(C) ⥤ E` commuting with these colimits
to `Hom(C, E)`. -/
@[buffalo "4gynb9uTEE4-17684"]
theorem ind_universal (E : Type u₂) [Category.{v₂} E] [HasFilteredColimitsOfSize.{v, v} E] :
    (restrictAll (Ind.yoneda (C := C))
      (fun G : _ ⥤ E => PreservesFilteredColimitsOfSize.{v, v} G)).IsEquivalence := by
  have (J : {J : Cat.{v, v} // IsFiltered J}) : HasColimitsOfShape (J.val : Type v) E :=
    have := J.property
    HasFilteredColimitsOfSize.HasColimitsOfShape J.val
  exact (ind_isColimEnvelope C).isEquivalence E _
    (fun G => ⟨fun h J => have := J.property; h.preserves_filtered_colimits J.val,
      fun h => ⟨fun J _ hJ => h ⟨Cat.of J, hJ⟩⟩⟩)

end Ind

end

end Buffalo.Topos.Envelope
