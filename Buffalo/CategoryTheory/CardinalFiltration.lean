/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Retracts
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Localization.Construction
public import Buffalo.CategoryTheory.IndCardinal
public import Buffalo.CategoryTheory.AccessibleExtension
public import Buffalo.CategoryTheory.TheoryMorphisms
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the cardinal filtration of `Ind_π(C)`

For regular cardinals `κ ≤ κ'` and a small category `C`, let `Fil(κ')` be the full subcategory of
`Ind_κ(C)` of the colimits of the systems of objects of `C` indexed by a `κ`-directed ordered set
of cardinality `< κ'` (with `κ = π⁺`, `κ' = π'⁺` for the cardinals `π ≤ π'` of the lecture).
We prove that these subcategories are essentially small, increasing and exhaust `Ind_κ(C)`, that the
first one is `C`, that their objects are `κ'`-presentable, and that when `π' ^ π = π'` every
`κ'`-presentable object is a direct summand of an object of `Fil(κ')`.

We also prove that a functor on an accessible category is accessible if and only if it is the left
Kan extension of its restriction to a small full subcategory, and that, for `E` accessible with
small colimits and `I` small, `Hom(I, E)` and `Hom(I[I⁻¹], E)` are accessible.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 5:08:44, 5:09:49, 0:57:40 and
  1:24:21
* SGA 4, exposé I, section 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

section Filtration

variable {E : Type u₁} [Category.{v₁} E] (P : ObjectProperty E) (κ κ' : Cardinal.{w})
  [Fact κ.IsRegular] [Fact κ'.IsRegular]

/-- The objects which are colimits of a system of objects satisfying `P` indexed by a `κ`-directed
ordered set of cardinality `< κ'`. -/
def filProp : ObjectProperty E := fun X => ∃ (J : Type w) (_ : PartialOrder J)
  (_ : IsCardinalFiltered J κ), HasCardinalLT J κ' ∧ P.colimitsOfShape J X

variable {P κ κ'}

omit [Fact κ'.IsRegular] in
theorem filProp_mono {κ'' : Cardinal.{w}} (h : κ' ≤ κ'') : filProp P κ κ' ≤ filProp P κ κ'' := by
  rintro X ⟨J, _, hJ, hc, p⟩
  exact ⟨J, inferInstance, hJ, hc.of_le h, p⟩

theorem filProp_le_closure : filProp P κ κ' ≤ P.colimitsCardinalClosure κ' := by
  rintro X ⟨J, _, _, hc, ⟨p⟩⟩
  have : (P.colimitsCardinalClosure κ').IsClosedUnderColimitsOfShape J := by
    apply ObjectProperty.isClosedUnderColimitsOfShape_colimitsCardinalClosure
    rwa [hasCardinalLT_arrow_iff_of_isThin _ _ (IsRegular.aleph0_le Fact.out)]
  exact this.colimitsOfShape_le _
    ⟨p.toColimitPresentation, fun j => P.le_colimitsCardinalClosure _ _ (p.prop_diag_obj j)⟩

theorem filProp_essentiallySmall [LocallySmall.{w} E] [ObjectProperty.EssentiallySmall.{w} P] :
    ObjectProperty.EssentiallySmall.{w} (filProp P κ κ') :=
  .of_le (filProp_le_closure)

/-- The first step of the filtration is `P`. -/
theorem filProp_self : filProp P κ κ = P.isoClosure := by
  ext X
  constructor
  · rintro ⟨J, _, _, hc, ⟨p⟩⟩
    let t : J := IsCardinalFiltered.max (id : J → J) hc
    have ht (j : J) : j ≤ t := leOfHom (IsCardinalFiltered.toMax id hc j)
    let hT : IsTerminal t := IsTerminal.ofUniqueHom (fun i => homOfLE (ht i))
      (fun _ _ => Subsingleton.elim _ _)
    exact ⟨_, p.prop_diag_obj t,
      ⟨p.isColimit.coconePointUniqueUpToIso (colimitOfDiagramTerminal hT _)⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    refine ⟨PUnit, inferInstance, isCardinalFiltered_preorder _ _ (fun _ _ _ => ⟨⟨⟩, by simp⟩),
      hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out), ⟨?_⟩⟩
    let hT : IsTerminal (PUnit.unit : PUnit.{w + 1}) := IsTerminal.ofUniqueHom
      (fun _ => homOfLE le_rfl) (fun _ _ => Subsingleton.elim _ _)
    exact
      { diag := (Functor.const _).obj Y
        ι := { app := fun _ => e.inv }
        isColimit := (colimitOfDiagramTerminal hT ((Functor.const _).obj Y)).ofIsoColimit
          (Cocone.ext e.symm)
        prop_diag_obj := fun _ => hY }

theorem exists_directed_presentation (hP : P.IsCardinalFilteredGenerator κ) (X : E) :
    ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ), P.colimitsOfShape J X := by
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hP.exists_colimitsOfShape X
  obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  exact ⟨_, _, inferInstance, ⟨p₀.reindex F⟩⟩

/-- The filtration is exhaustive. -/
theorem exists_filProp (hP : P.IsCardinalFilteredGenerator κ) (X : E) :
    ∃ (κ' : Cardinal.{w}) (_ : Fact κ'.IsRegular), κ ≤ κ' ∧ filProp P κ κ' X := by
  obtain ⟨J, _, _, h⟩ := exists_directed_presentation hP X
  have h₀ : ℵ₀ ≤ max κ #J := (IsRegular.aleph0_le Fact.out).trans (le_max_left _ _)
  refine ⟨Order.succ (max κ #J), ⟨isRegular_succ h₀⟩, (le_max_left _ _).trans (Order.le_succ _),
    J, inferInstance, inferInstance, ?_, h⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact Order.lt_succ_of_le (le_max_right _ _)

theorem filProp_isCardinalPresentable [LocallySmall.{w} E] (hκ : κ ≤ κ')
    (hP : P ≤ isCardinalPresentable E κ) : filProp P κ κ' ≤ isCardinalPresentable E κ' :=
  filProp_le_closure.trans (ObjectProperty.colimitsCardinalClosure_le _ _
    (fun _ _ hJ => isClosedUnderColimitsOfShape_isCardinalPresentable E hJ)
    (hP.trans (isCardinalPresentable_monotone _ hκ)))

/-- If `κ` is sharply smaller than `κ'`, every `κ'`-presentable object is a retract of a colimit
of a system indexed by a `κ`-directed ordered set of cardinality `< κ'`. -/
theorem exists_retract_filProp [IsCardinalAccessibleCategory E κ] (h : SharplyLT κ κ')
    (hP : P.IsCardinalFilteredGenerator κ) (X : E) [IsCardinalPresentable X κ'] :
    ∃ Y, filProp P κ κ' Y ∧ Nonempty (Retract X Y) := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := exists_directed_presentation hP X
  let p' : (isCardinalPresentable E κ).ColimitOfShape J X :=
    { toColimitPresentation := p.toColimitPresentation
      prop_diag_obj := fun j => hP.le_isCardinalPresentable _ (p.prop_diag_obj j) }
  have : IsCardinalFiltered
      (Subtype (SharplyLT.IsCardinalFilteredAndHasCardinalLT κ κ' J)) κ' :=
    SharplyLT.IsCardinalFilteredAndHasCardinalLT.isCardinalFiltered_subtype
      (fun A hA => h.exists_isCardinalFiltered_set A hA)
  obtain ⟨A, r, hr⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ'
    (SharplyLT.IsCardinalFilteredAndHasCardinalLT.isColimit κ κ' p') (𝟙 X)
  have : IsCardinalFiltered A.val κ := A.property.1
  have := HasCardinalFilteredColimits.hasColimitsOfShape (C := E) κ A.val
  exact ⟨_, ⟨A.val, inferInstance, A.property.1, A.property.2,
    ⟨{ toColimitPresentation := .colimit ((Set.subtypeVal_monotone A.val).functor ⋙ p.diag)
       prop_diag_obj := fun a => p.prop_diag_obj a.val }⟩⟩, ⟨⟨r, _, hr⟩⟩⟩

end Filtration

/-! ## The cardinal filtration of `Ind_π(C)` -/

section Ind

variable (C : Type u) [SmallCategory C]

/-- `Ind_{π,π'}(C)`, for `κ = π⁺` and `κ' = π'⁺`: the objects of `Ind_π(C)` which are colimits of
systems of objects of `C` indexed by an ordered set dominating `π` of cardinality at most `π'`. -/
abbrev indFil (κ κ' : Cardinal.{u}) [Fact κ.IsRegular] : ObjectProperty (IndCard κ C) :=
  filProp (ObjectProperty.ofObj (toIndCard κ C).obj) κ κ'

/-- 4gynb9uTEE4-18524 (5:08:44) [prop] For `π' ≥ π` (`κ = π⁺`, `κ' = π'⁺`), the subcategories
`Fil^{π'} = Ind_{π,π'}(C)` of `Ind_π(C)` are essentially small, increasing and exhaust `Ind_π(C)`;
and `Fil^π ≃ C`: its objects are those isomorphic to an object of `C`. -/
@[buffalo "4gynb9uTEE4-18524"]
theorem indFil_filtration (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (∀ (κ' : Cardinal.{u}) [Fact κ'.IsRegular],
      ObjectProperty.EssentiallySmall.{u} (indFil C κ κ')) ∧
    (∀ κ' κ'' : Cardinal.{u}, κ' ≤ κ'' → indFil C κ κ' ≤ indFil C κ κ'') ∧
    (∀ X : IndCard κ C, ∃ (κ' : Cardinal.{u}) (_ : Fact κ'.IsRegular), κ ≤ κ' ∧
      indFil C κ κ' X) ∧
    ((indFil C κ κ).lift (toIndCard κ C) (fun X =>
      filProp_self.ge _ (ObjectProperty.le_isoClosure _ _
        (ObjectProperty.ofObj_apply _ X)))).IsEquivalence := by
  have := (indCard_isCardinalFilteredGenerator κ C)
  refine ⟨fun κ' _ => filProp_essentiallySmall, fun _ _ h => filProp_mono h,
    exists_filProp this, ?_⟩
  exact
    { full := inferInstance
      faithful := inferInstance
      essSurj := ⟨fun ⟨X, hX⟩ => by
        obtain ⟨_, ⟨Y⟩, ⟨e⟩⟩ := filProp_self.le _ hX
        exact ⟨Y, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e.symm⟩⟩⟩ }

/-- If `π` is infinite and `π' ^ π = π'`, then `π⁺` is sharply smaller than `π'⁺`. -/
theorem sharplyLT_succ {π π' : Cardinal.{u}} (h₀ : ℵ₀ ≤ π) (h : π ≤ π') (h' : π' ^ π = π')
    [Fact (Order.succ π).IsRegular] [Fact (Order.succ π').IsRegular] :
    SharplyLT (Order.succ π) (Order.succ π') := by
  have hπ : π < π' := (cantor π).trans_le
    ((power_le_power_right ((natCast_lt_aleph0 (n := 2)).le.trans (h₀.trans h))).trans h'.le)
  refine .of_pow_lt (Order.succ_lt_succ hπ) (fun α β hα hβ => ?_)
  rw [Order.lt_succ_iff] at hα hβ ⊢
  refine (power_le_power_right hβ).trans ?_
  exact (power_le_power_left (aleph0_pos.trans_le (h₀.trans h)).ne' hα).trans h'.le

/-- 4gynb9uTEE4-18589 (5:09:49) [prop] The objects of `Fil^{π'}` are `π'`-accessible; if
`π' ^ π = π'`, every `π'`-accessible object of `Ind_π(C)` is a direct summand of an object of
`Fil^{π'}`. -/
@[buffalo "4gynb9uTEE4-18589"]
theorem indFil_presentable {π π' : Cardinal.{u}} (h₀ : ℵ₀ ≤ π) (h : π ≤ π')
    [Fact (Order.succ π).IsRegular] [Fact (Order.succ π').IsRegular] :
    (∀ X, indFil C (Order.succ π) (Order.succ π') X → IsCardinalPresentable X (Order.succ π')) ∧
    (π' ^ π = π' → ∀ X : IndCard (Order.succ π) C, IsCardinalPresentable X (Order.succ π') →
      ∃ Y, indFil C (Order.succ π) (Order.succ π') Y ∧ Nonempty (Retract X Y)) := by
  have hP := indCard_isCardinalFilteredGenerator (Order.succ π) C
  exact ⟨filProp_isCardinalPresentable (Order.succ_le_succ h) hP.le_isCardinalPresentable,
    fun h' X _ => exists_retract_filProp (sharplyLT_succ h₀ h h') hP X⟩

end Ind

/-! ## Accessible functors as left Kan extensions -/

section Kan

variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']

/-- 4gynb9uTEE4-3460 (0:57:40) [prop] For `E` accessible, `F : E ⥤ E'` is accessible if and only if
it is in the essential image of `i_!`, the (pointwise) left Kan extension along the inclusion `i` of
some essentially small full subcategory `C ⊂ E`. -/
@[buffalo "4gynb9uTEE4-3460"]
theorem isAccessible_iff_leftKanExtension [IsAccessibleCategory.{w} E] (F : E ⥤ E') :
    Functor.IsAccessible.{w} F ↔ ∃ (C : ObjectProperty E)
      (_ : ObjectProperty.EssentiallySmall.{w} C) (f : C.FullSubcategory ⥤ E') (α : f ⟶ C.ι ⋙ F),
      Nonempty (LeftExtension.mk F α).IsPointwiseLeftKanExtension := by
  constructor
  · intro ⟨κ₁, _, _⟩
    obtain ⟨κ₀, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} E
    obtain ⟨κ, _, h₀, h₁⟩ := SharplyLT.exists_of_pair κ₀ κ₁
    have := h₀.isCardinalAccessibleCategory E
    have := F.isCardinalAccessible_of_le h₁.le
    refine ⟨isCardinalPresentable E κ, inferInstance, (isCardinalPresentable E κ).ι ⋙ F, 𝟙 _,
      ⟨fun Y => ?_⟩⟩
    have hE := accessible_isColimEnvelope E κ
    have hF := (isCardinalAccessible_iff_shapes κ F).1 inferInstance
    have := hE.presentable
    have key : IsExtendedAt (isCardinalPresentable E κ).ι F Y := by
      induction hE.generates Y with
      | of_mem X hX => obtain ⟨Y⟩ := hX; exact isExtendedAt_obj _ F Y
      | of_isoClosure e _ hX => exact (IsExtendedAt _ F).prop_of_iso e hX
      | of_colimitPresentation pres _ hX =>
        exact isExtendedAt_of_isColimit _ F pres.diag pres.isColimit hX
    exact key.some
  · rintro ⟨C, _, f, α, ⟨h⟩⟩
    obtain ⟨κ, _, hκ⟩ := C.le_isCardinalPresentable.{w}
    refine ⟨κ, inferInstance, ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩⟩
    have (X : C.FullSubcategory) : IsCardinalPresentable (C.ι.obj X) κ := hκ _ X.property
    have (X : C.FullSubcategory) : PreservesColimit K (coyoneda.obj (op (C.ι.obj X))) :=
      (preservesColimitsOfShape_of_isCardinalPresentable (C.ι.obj X) κ J).preservesColimit
    exact preservesColimit_of_isPointwise C.ι (LeftExtension.mk F α) h K

end Kan

/-! ## Categories of functors -/

section Functors

variable {E : Type u₁} [Category.{w} E] (I : Type w) [SmallCategory I]

/-- 4gynb9uTEE4-5061 (1:24:21) [prop] (partial: `E` accessible with small colimits, that is, locally
presentable) `Hom(I, E)` is accessible for `I` small, as is `Hom(I[I⁻¹], E)`, which is the category
of the functors `I ⥤ E` sending every arrow to an isomorphism; both have small colimits. -/
@[buffalo "4gynb9uTEE4-5061"]
theorem functors_isLocallyPresentable [IsLocallyPresentable.{w} E] :
    IsLocallyPresentable.{w} (I ⥤ E) ∧
    IsLocallyPresentable.{w} ((⊤ : MorphismProperty I).Localization ⥤ E) ∧
    IsLocallyPresentable.{w} ((⊤ : MorphismProperty I).FunctorsInverting E) := by
  have : HasLimitsOfSize.{w, w} E := hasLimits_of_isAccessibleCategory E
  have : HasPullbacks E := inferInstance
  have h : IsLocallyPresentable.{w} ((⊤ : MorphismProperty I).Localization ⥤ E) := inferInstance
  exact ⟨inferInstance, h,
    (Localization.Construction.whiskeringLeftEquivalence ⊤ E).isLocallyPresentable⟩

end Functors

end

end Buffalo.Topos.Envelope
