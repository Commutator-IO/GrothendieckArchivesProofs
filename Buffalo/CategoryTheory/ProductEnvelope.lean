/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Buffalo.CategoryTheory.StrictGeneration
public import Buffalo.CategoryTheory.EnvelopeTheorems
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the envelope of an object under products, and a reflector which is not full

* `setLT_universal`: the envelope of one object under the products of cardinality `< κ` is the
  opposite of the category of the sets of cardinality `< κ` (4gynb9uTEE4-23465; `κ = ℵ₀` for the
  finite products, `κ = π⁺` for the products of cardinality `≤ π`);
* `reflector_not_full`, `reflector_essSurj_not_full`: if `C` is a small strictly generating full
  subcategory of `E`, `Ĉ ⥤ E` is a localization, but not a full functor in general
  (4gynb9uTEE4-1104).

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:18:24 and 6:31:05
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## The envelope of an object under products -/

section Products

variable (κ : Cardinal.{u}) [Fact κ.IsRegular]

/-- The class of the sets of cardinality `< κ`. -/
abbrev ltCard : ObjectProperty (Type u) := fun X => HasCardinalLT X κ

/-- The category of the sets of cardinality `< κ`. -/
abbrev SetLT := (ltCard κ).FullSubcategory

theorem hasCardinalLT_punit : HasCardinalLT PUnit.{u + 1} κ :=
  hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)

/-- The one-element set. -/
abbrev SetLT.pt : SetLT κ := ⟨PUnit, hasCardinalLT_punit κ⟩

/-- The set `X` is the coproduct of `X` copies of the point. -/
def SetLT.cofan (X : SetLT κ) : Cofan (fun _ : X.obj => SetLT.pt κ) :=
  Cofan.mk X (fun x => ObjectProperty.homMk (↾fun _ => x))

/-- The set `X` is the coproduct of `X` copies of the point. -/
def SetLT.isColimitCofan (X : SetLT κ) : IsColimit (SetLT.cofan κ X) :=
  Cofan.IsColimit.mk _
    (fun s => ObjectProperty.homMk (↾fun x : X.obj => (s.inj x).hom PUnit.unit))
    (fun s x => rfl)
    (fun s m hm => ObjectProperty.hom_ext _ (by
      ext x
      exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom) (hm x)) PUnit.unit))

/-- The coproducts of size `< κ` of sets of size `< κ` have size `< κ`. -/
theorem ltCard_closed (T : Type u) (hT : HasCardinalLT T κ) :
    (ltCard κ).IsClosedUnderColimitsOfShape (Discrete T) := by
    refine ⟨?_⟩
    rintro X ⟨p⟩
    have h : HasCardinalLT (Σ t : T, p.diag.obj ⟨t⟩) κ :=
      hasCardinalLT_sigma _ κ hT (fun t => p.prop_diag_obj ⟨t⟩)
    refine h.of_surjective (fun y => p.ι.app ⟨y.1⟩ y.2) (fun x => ?_)
    obtain ⟨⟨t⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit p.isColimit x
    exact ⟨⟨t, y⟩, hy⟩

/-- The category of the sets of cardinality `< κ` has coproducts of size `< κ`. -/
theorem SetLT.hasCoproducts (T : Type u) (hT : HasCardinalLT T κ) :
    HasColimitsOfShape (Discrete T) (SetLT κ) := by
  have := ltCard_closed κ T hT
  infer_instance

/-- The inclusion of the point in the category of the sets of cardinality `< κ`. -/
abbrev SetLT.point : (Discrete PUnit.{1})ᵒᵖ ⥤ SetLT κ := (Functor.const _).obj (SetLT.pt κ)

/-- `Hom(pt, -)` commutes with the coproducts of size `< κ`. -/
theorem SetLT.preserves (T : Type u) (hT : HasCardinalLT T κ) :
    PreservesColimitsOfShape (Discrete T) (coyoneda.obj (op (SetLT.pt κ))) := by
  have := ltCard_closed κ T hT
  let e : (ltCard κ).ι ≅ coyoneda.obj (op (SetLT.pt κ)) :=
    NatIso.ofComponents (fun X => Equiv.toIso
      { toFun := fun x : X.obj => (ObjectProperty.homMk (↾fun _ => x) : SetLT.pt κ ⟶ X)
        invFun := fun f => f.hom PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (fun _ => rfl)
  exact preservesColimitsOfShape_of_natIso e

theorem isColimEnvelope_point : IsColimEnvelope (SetLT.point κ)
    (fun T : {T : Type u // HasCardinalLT T κ} => Discrete T.val) where
  full := ⟨fun {x y} f => ⟨(eqToHom (Subsingleton.elim y.unop x.unop)).op,
    ObjectProperty.hom_ext _ (by
    ext a
    rfl)⟩⟩
  faithful := ⟨fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
  presentable _ T := SetLT.preserves κ T.val T.property
  generates X := .of_colimitPresentation (a := ⟨X.obj, X.property⟩)
    { diag := _
      ι := (SetLT.cofan κ X).ι
      isColimit := SetLT.isColimitCofan κ X }
    (fun _ => .of_mem _ (ObjectProperty.ofObj_apply (SetLT.point κ).obj (op ⟨⟨⟩⟩)))

/-- 4gynb9uTEE4-23465 (6:31:05) [prop] The envelope of one object under the products of cardinality
`< κ` is the opposite of the category of the sets of cardinality `< κ`, the object `x` being the one
element set, and the set `X` the power `x ^ X`: for every category `F` with products of cardinality
`< κ`, `G ↦ G(x)` is an equivalence from the functors `(Set_{< κ})ᵒᵖ ⥤ F` commuting with these
products to `F`. For `κ = ℵ₀` these are the finite sets (`setLT_aleph0`); for `κ = π⁺` the sets of
cardinality `≤ π`. -/
@[buffalo "4gynb9uTEE4-23465"]
theorem setLT_universal (F : Type u₃) [Category.{v₃} F]
    (hF : ∀ T : Type u, HasCardinalLT T κ → HasProductsOfShape T F) :
    (ObjectProperty.ι (fun G : (SetLT κ)ᵒᵖ ⥤ F => ∀ T : Type u, HasCardinalLT T κ →
      PreservesLimitsOfShape (Discrete T) G) ⋙ (evaluation _ F).obj (op (SetLT.pt κ))).IsEquivalence
    := by
  let Q : ObjectProperty ((SetLT κ)ᵒᵖ ⥤ F) := fun G => ∀ T : Type u, HasCardinalLT T κ →
      PreservesLimitsOfShape (Discrete T) G
  have (T : {T : Type u // HasCardinalLT T κ}) : HasLimitsOfShape (Discrete T.val)ᵒᵖ F := by
    have := hF T.val T.property
    exact hasLimitsOfShape_of_equivalence (Discrete.opposite T.val).symm
  have h := (isColimEnvelope_point κ).rightOp.isEquivalence F Q (fun G => ⟨fun hG T => ?_,
    fun hG T hT => ?_⟩)
  · have := (Functor.equiv.{0} (C := F)).isEquivalence_functor
    have := Functor.isEquivalence_trans (restrictAll (SetLT.point κ).rightOp Q)
      (Functor.equiv.{0} (C := F)).functor
    exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun G => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm) :
        restrictAll (SetLT.point κ).rightOp Q ⋙ (Functor.equiv.{0} (C := F)).functor ≅ _)
  · have := hG T.val T.property
    exact preservesLimitsOfShape_of_equiv (Discrete.opposite T.val).symm G
  · have := hG ⟨T, hT⟩
    exact preservesLimitsOfShape_of_equiv (Discrete.opposite T) G

/-- The sets of cardinality `< ℵ₀` are the finite sets. -/
theorem setLT_aleph0 (X : Type u) : ltCard Cardinal.aleph0.{u} X ↔ Finite X :=
  hasCardinalLT_aleph0_iff X

end Products

/-! ## A reflector which is not full -/

section NotFull

/-- Let `C` be small, `L : Ĉ ⥤ E` the functor commuting with small colimits which extends
`i : C ⥤ E` (left adjoint to `X ↦ Hom(i(-), X)`). If `i(O)` is an initial object of `E` for some
object `O` of `C`, `L` is not full. -/
theorem reflector_not_full {C : Type u} [SmallCategory C] {E : Type u₂} [Category.{u} E]
    (i : C ⥤ E) {L : (Cᵒᵖ ⥤ Type u) ⥤ E} (adj : L ⊣ Presheaf.restrictedYoneda i) (O : C)
    (hO : IsInitial (i.obj O)) : ¬ L.Full := by
  intro hL
  let Z : Cᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty
  let f : L.obj (yoneda.obj O) ⟶ L.obj Z :=
    (adj.homEquiv _ _).symm (yonedaEquiv.symm (hO.to (L.obj Z)))
  exact ((L.preimage f).app (op O) (𝟙 O)).elim

/-- 4gynb9uTEE4-1104 (0:18:24) [prop] (For `R = Eᵒᵖ`, so that `Ĩ' = Ĉᵒᵖ`.) If `C` is a small
strictly generating full subcategory of a category `E` with small colimits, the functor
`L : Ĉ ⥤ E` commuting with small colimits which extends the inclusion makes `E` a category of
fractions of `Ĉ`; in particular it is essentially surjective ... -/
@[buffalo "4gynb9uTEE4-1104"]
theorem dense_isLocalization {C : Type u} [SmallCategory C] {E : Type u₂} [Category.{u} E]
    (i : C ⥤ E) [i.IsDense] {L : (Cᵒᵖ ⥤ Type u) ⥤ E} (adj : L ⊣ Presheaf.restrictedYoneda i) :
    L.IsLocalization ((MorphismProperty.isomorphisms E).inverseImage L) ∧ L.EssSurj :=
  have h := (isDense_iff_isLocalization i adj).1 inferInstance
  ⟨h, Localization.essSurj L ((MorphismProperty.isomorphisms E).inverseImage L)⟩

/-- ... but it is not full in general, contrary to the statement of the lecture: for `E` the ordered
set `{0 < 1}` and `C = E`, the empty presheaf and the presheaf `Hom(-, 0)` have the same image. -/
@[buffalo "4gynb9uTEE4-1104"]
theorem reflector_essSurj_not_full : (𝟭 Bool).IsDense ∧ HasColimitsOfSize.{0, 0} Bool ∧
    (Presheaf.restrictedYoneda.{0} (𝟭 Bool)).IsRightAdjoint ∧
    ∀ (L : (Boolᵒᵖ ⥤ Type) ⥤ Bool), (L ⊣ Presheaf.restrictedYoneda.{0} (𝟭 Bool)) → ¬ L.Full := by
  let e : yoneda ≅ Presheaf.restrictedYoneda.{0} (𝟭 Bool) := Iso.refl _
  have : (Presheaf.restrictedYoneda.{0} (𝟭 Bool)).Full := Functor.Full.of_iso e
  have : (Presheaf.restrictedYoneda.{0} (𝟭 Bool)).Faithful := Functor.Faithful.of_iso e
  have hc : HasColimitsOfSize.{0, 0} Bool := inferInstance
  obtain ⟨L, _, ⟨adj⟩⟩ := exists_presheaf_extension (𝟭 Bool)
  refine ⟨isDense_of_restrictedYoneda _, hc, ⟨L, ⟨adj⟩⟩, fun L adj => ?_⟩
  exact reflector_not_full (𝟭 Bool) adj false (IsInitial.ofUniqueHom (fun X => homOfLE (by simp))
    (fun _ _ => Subsingleton.elim _ _))

end NotFull

end

end Buffalo.Topos.Envelope
