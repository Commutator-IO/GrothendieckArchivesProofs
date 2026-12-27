/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.Envelope
import Grothendieck.Attr

/-!
# Buffalo, topos theory: envelopes under limits and colimits ("problem one")

Entries of parts 5 and 6 of `docs/buffalo-topos/index.tex` which are cases of one statement, the
universal property `IsColimEnvelope.isEquivalence` of `Buffalo.CategoryTheory.Envelope`:

* the envelope under limits of given types (`limEnvelope`, 4gynb9uTEE4-21923), under all small
  limits (4gynb9uTEE4-11699, -321), under finite limits (ORG14LNb5gE-325, -388), under finite
  products and products of cardinality `≤ π` (4gynb9uTEE4-23465);
* the universal property of `Ind(C)` (4gynb9uTEE4-17684);
* the extension `Ind_π(f)` of functors between accessible categories (4gynb9uTEE4-3075, -19978).

The universal property is that of categories of functors: restriction to `C` is an equivalence from
the functors on the envelope commuting with the limits (or colimits) of the given types to all
functors on `C`.

## References

* the Buffalo lectures on topos theory (1973), videos `4gynb9uTEE4` and `ORG14LNb5gE`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe t w w' v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Envelopes under limits -/

section Opposite

variable {J : Type w} [Category.{w'} J] {R : Type u₂} [Category.{v₂} R]
  {F : Type u₃} [Category.{v₃} F]

/-- A functor commuting with limits of shape `J` has an opposite commuting with colimits of
shape `Jᵒᵖ`. -/
theorem preservesColimitsOfShape_op' (G : R ⥤ F) [PreservesLimitsOfShape J G] :
    PreservesColimitsOfShape Jᵒᵖ G.op := by
  have := preservesLimitsOfShape_of_equiv (opOpEquivalence J).symm G
  exact preservesColimitsOfShape_op Jᵒᵖ G

variable (J F) in
/-- If `F` has limits of shape `J`, its opposite has colimits of shape `Jᵒᵖ`. -/
theorem hasColimitsOfShape_op' [HasLimitsOfShape J F] : HasColimitsOfShape Jᵒᵖ Fᵒᵖ := by
  have : HasLimitsOfShape Jᵒᵖᵒᵖ F := hasLimitsOfShape_of_equivalence (opOpEquivalence J).symm
  exact hasColimitsOfShape_op_of_hasLimitsOfShape

end Opposite

section LimEnvelope

variable {I : Type u₁} [Category.{v₁} I] {R : Type u₂} [Category.{v₂} R] (i : I ⥤ R)
  {α : Type t} (K : α → Type w) [∀ a, Category.{w'} (K a)]

/-- `i : I ⥤ R` is an envelope of `I` under limits of the shapes `K a` (criterion dual to
`IsColimEnvelope`). -/
structure IsLimEnvelope : Prop where
  full : i.Full
  faithful : i.Faithful
  copresentable : ∀ (X : I) (a : α), PreservesColimitsOfShape (K a)ᵒᵖ (yoneda.obj (i.obj X))
  cogenerates : ∀ Y, (ObjectProperty.ofObj i.obj).limitsClosure K Y

variable {i K}

/-- The opposite of an envelope under limits is an envelope under colimits. -/
theorem IsLimEnvelope.op (h : IsLimEnvelope i K) : IsColimEnvelope i.op (fun a => (K a)ᵒᵖ) where
  full := have := h.full; inferInstance
  faithful := have := h.faithful; inferInstance
  presentable X a :=
    have := h.copresentable X.unop a
    preservesColimitsOfShape_of_natIso (Coyoneda.objOpOp (i.obj X.unop)).symm
  generates := by
    rintro ⟨Y⟩
    induction h.cogenerates Y with
    | of_mem X hX =>
      obtain ⟨Y⟩ := hX
      exact .of_mem _ (ObjectProperty.ofObj_apply _ (Opposite.op Y))
    | of_isoClosure e hX hX' => exact .of_isoClosure e.symm.op hX'
    | of_limitPresentation pres hX hX' =>
      exact .of_colimitPresentation
        { diag := pres.diag.op
          ι := NatTrans.op pres.π
          isColimit := pres.isLimit.op } (fun j => hX' j.unop)

/-- **Universal property of the envelope under limits.** If `F` has limits of the shapes `K a`,
restriction along `i` is an equivalence from the functors `R ⥤ F` commuting with these limits to
all functors `I ⥤ F`: `Hom_Δ(R, F) ≃ Hom(I, F)`. -/
theorem IsLimEnvelope.isEquivalence (h : IsLimEnvelope i K) (F : Type u₃) [Category.{v₃} F]
    [∀ a, HasLimitsOfShape (K a) F] (Q : ObjectProperty (R ⥤ F))
    (hQ : ∀ G, Q G ↔ ∀ a, PreservesLimitsOfShape (K a) G) :
    (restrictAll i Q).IsEquivalence := by
  let Q' : ObjectProperty (Rᵒᵖ ⥤ Fᵒᵖ) := fun G => ∀ a, PreservesColimitsOfShape (K a)ᵒᵖ G
  have (a : α) : HasColimitsOfShape (K a)ᵒᵖ Fᵒᵖ := hasColimitsOfShape_op' (K a) F
  have hE := h.op.isEquivalence Fᵒᵖ Q' (fun _ => Iff.rfl)
  let o (G : Q.FullSubcategory) : Q'.FullSubcategory := ⟨G.obj.op, fun a => by
    have := (hQ _).1 G.property a
    exact preservesColimitsOfShape_op' G.obj⟩
  have full : (restrictAll i Q).Full := ⟨fun {G G'} f => by
    obtain ⟨β, hβ⟩ := (restrictAll i.op Q').map_surjective (X := o G') (Y := o G) (NatTrans.op f)
    refine ⟨ObjectProperty.homMk (NatTrans.unop β.hom), ?_⟩
    ext X
    exact congrArg Quiver.Hom.unop (NatTrans.congr_app hβ (Opposite.op X))⟩
  have faithful : (restrictAll i Q).Faithful := ⟨fun {G G'} β β' hh => by
    have : (ObjectProperty.homMk (NatTrans.op β.hom) : o G' ⟶ o G) =
        ObjectProperty.homMk (NatTrans.op β'.hom) :=
      (restrictAll i.op Q').map_injective (congrArg (fun t => NatTrans.op t) hh)
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
    exact congrArg Quiver.Hom.unop
      (NatTrans.congr_app (congrArg (fun t => t.hom) this) (Opposite.op X))⟩
  have ess : (restrictAll i Q).EssSurj := ⟨fun A => by
    let G := (restrictAll i.op Q').objPreimage A.op
    let e := (restrictAll i.op Q').objObjPreimageIso A.op
    refine ⟨⟨G.obj.unop, (hQ _).2 (fun a => ?_)⟩, ⟨NatIso.ofComponents
      (fun X => (e.app (Opposite.op X)).unop.symm) (fun {X Y} f => ?_)⟩⟩
    · have : PreservesColimitsOfShape (K a)ᵒᵖ G.obj := G.property a
      exact preservesLimitsOfShape_unop _ _
    · exact Quiver.Hom.op_inj (e.inv.naturality f.op).symm⟩
  exact {}

/-- `i` is strictly cogenerating in the envelope: every object is the canonical limit of the objects
of `I` under it (`i.op` is dense). -/
theorem IsLimEnvelope.isDense_op (h : IsLimEnvelope i K) : i.op.IsDense := h.op.isDense

variable (i K)

/-- If `i : I ⥤ R` is fully faithful and the `Hom(-, i(X))` send the limits of the shapes `K a`
to colimits, these limits existing in `R`, the closure of `I` in `R` under them is an envelope. -/
theorem isLimEnvelope_closure [i.Full] [i.Faithful] [∀ a, HasLimitsOfShape (K a) R]
    (h : ∀ (X : I) (a : α), PreservesColimitsOfShape (K a)ᵒᵖ (yoneda.obj (i.obj X))) :
    IsLimEnvelope (((ObjectProperty.ofObj i.obj).limitsClosure K).lift i
      (fun X => ObjectProperty.le_limitsClosure _ K _ (ObjectProperty.ofObj_apply _ X))) K where
  full := inferInstance
  faithful := inferInstance
  copresentable X a := by
    have := h X a
    have : PreservesColimitsOfShape (K a)ᵒᵖ
        ((ObjectProperty.ofObj i.obj).limitsClosure K).ι.op :=
      preservesColimitsOfShape_op' _
    exact preservesColimitsOfShape_of_natIso (F := (ObjectProperty.ι _).op ⋙ yoneda.obj (i.obj X))
      (NatIso.ofComponents (fun Y => Equiv.toIso
        { toFun := fun g : Y.unop.obj ⟶ i.obj X => ObjectProperty.homMk g
          invFun := fun g => g.hom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (fun _ => rfl))
  cogenerates := by
    rintro ⟨Y, hY⟩
    induction hY with
    | of_mem X hX => obtain ⟨Y⟩ := hX; exact .of_mem _ (ObjectProperty.ofObj_apply _ Y)
    | of_isoClosure e hX hX' => exact .of_isoClosure (ObjectProperty.isoMk _ e) hX'
    | of_limitPresentation pres hX hX' =>
      exact .of_limitPresentation
        { diag := ObjectProperty.lift _ pres.diag hX
          π := { app j := ObjectProperty.homMk (pres.π.app j)
                 naturality j j' f := ObjectProperty.hom_ext _ (pres.π.naturality f) }
          isLimit := isLimitOfReflects (ObjectProperty.ι _) pres.isLimit } hX'

end LimEnvelope

/-! ## The envelope inside `Hom(I, Set)ᵒᵖ` -/

section Free

variable (I : Type u₁) [Category.{v₁} I]

/-- The embedding `I ⥤ Hom(I, Set)ᵒᵖ`, `X ↦ Hom(X, -)`. -/
abbrev coyonedaOp : I ⥤ (I ⥤ Type v₁)ᵒᵖ := (coyoneda (C := I)).rightOp

theorem coyonedaOp_copresentable (X : I) (K : Type w) [Category.{w'} K]
    [HasColimitsOfShape Kᵒᵖ (Type v₁)] :
    PreservesColimitsOfShape Kᵒᵖ (yoneda.obj ((coyonedaOp I).obj X)) := by
  have e : yoneda.obj ((coyonedaOp I).obj X) ≅
      unopUnop _ ⋙ (evaluation I (Type v₁)).obj X ⋙ uliftFunctor.{u₁} :=
    NatIso.ofComponents (fun P => Equiv.toIso
      { toFun := fun g => ULift.up (coyonedaEquiv g.unop)
        invFun := fun x => (coyonedaEquiv.symm x.down).op
        left_inv := fun g => Quiver.Hom.unop_inj (coyonedaEquiv.symm_apply_apply _)
        right_inv := fun x => congrArg ULift.up (coyonedaEquiv.apply_symm_apply x.down) })
      (fun f => by ext g; exact congrArg ULift.up (coyonedaEquiv_comp _ _))
  exact preservesColimitsOfShape_of_natIso e.symm

variable {α : Type t} (K : α → Type w) [∀ a, Category.{w'} (K a)]

/-- The envelope of `I` under limits of the shapes `K a`: the full subcategory of
`Hom(I, Set)ᵒᵖ` generated by `I` under iterated limits of these shapes. -/
abbrev LimEnvelope : ObjectProperty (I ⥤ Type v₁)ᵒᵖ :=
  (ObjectProperty.ofObj (coyonedaOp I).obj).limitsClosure K

/-- The functor from `I` to its envelope. -/
abbrev toLimEnvelope : I ⥤ (LimEnvelope I K).FullSubcategory :=
  (LimEnvelope I K).lift (coyonedaOp I)
    (fun X => ObjectProperty.le_limitsClosure _ K _ (ObjectProperty.ofObj_apply _ X))

/-- 4gynb9uTEE4-21923 (6:05:23) [prop] For `Δ_D` = categories with limits of given types `D'`, the
envelope of `I` is the subcategory of `Hom(I, Set)ᵒᵖ` generated by `I` under iterated limits of
types `D'`, and `I` embeds fully in it ... -/
@[buffalo "4gynb9uTEE4-21923"]
theorem limEnvelope [∀ a, HasColimitsOfShape (K a)ᵒᵖ (Type v₁)] :
    IsLimEnvelope (toLimEnvelope I K) K :=
  have (a : α) : HasLimitsOfShape (K a) (I ⥤ Type v₁)ᵒᵖ :=
    hasLimitsOfShape_op_of_hasColimitsOfShape
  isLimEnvelope_closure (coyonedaOp I) K (fun X a => coyonedaOp_copresentable I X (K a))

/-- ... that is: it has limits of the types `D'` and, for every `C` having them, restriction to `I`
is an equivalence `Hom_{Δ_D}(Ĩ, C) ≃ Hom(I, C)`. -/
@[buffalo "4gynb9uTEE4-21923"]
theorem limEnvelope_universal [∀ a, HasColimitsOfShape (K a)ᵒᵖ (Type v₁)] :
    (∀ a, HasLimitsOfShape (K a) (LimEnvelope I K).FullSubcategory) ∧
      ∀ (C : Type u₃) [Category.{v₃} C] [∀ a, HasLimitsOfShape (K a) C],
        (restrictAll (toLimEnvelope I K)
          (fun G : _ ⥤ C => ∀ a, PreservesLimitsOfShape (K a) G)).IsEquivalence := by
  have (a : α) : HasLimitsOfShape (K a) (I ⥤ Type v₁)ᵒᵖ :=
    hasLimitsOfShape_op_of_hasColimitsOfShape
  exact ⟨fun a => inferInstance,
    fun C _ _ => (limEnvelope I K).isEquivalence C _ (fun _ => Iff.rfl)⟩

end Free

/-! ## All small limits: `Hom(I, Set)ᵒᵖ` -/

section AllLimits

variable (I : Type u) [SmallCategory I]

instance : (coyoneda (C := I)).IsDense := ⟨fun P => ⟨denseAtCoyoneda P⟩⟩

/-- The canonical cocone of the corepresentable functors over `P`. -/
def denseCocone (P : I ⥤ Type u) : Cocone (CostructuredArrow.proj coyoneda P ⋙ coyoneda) :=
  (LeftExtension.mk _ (rightUnitor coyoneda).inv).coconeAt P

/-- It is a colimit cocone. -/
def denseCoconeIsColimit (P : I ⥤ Type u) : IsColimit (denseCocone I P) := denseAtCoyoneda P

/-- 4gynb9uTEE4-11699 (3:14:59) [prop] Problem one for `Δ` = categories with small limits: the
envelope of a small `I` is `Hom(I, Set)ᵒᵖ`, with the Yoneda embedding ... -/
@[buffalo "4gynb9uTEE4-11699"]
theorem isLimEnvelope_coyonedaOp :
    IsLimEnvelope (coyonedaOp I) (fun K : Cat.{u, u} => (K : Type u)) where
  full := inferInstance
  faithful := inferInstance
  copresentable X K := coyonedaOp_copresentable I X K
  cogenerates := by
    rintro ⟨P⟩
    exact .of_limitPresentation (a := Cat.of (CostructuredArrow coyoneda P)ᵒᵖ)
      { diag := (CostructuredArrow.proj coyoneda P ⋙ coyoneda).op
        π := NatTrans.op (denseCocone I P).ι
        isLimit := (denseCoconeIsColimit I P).op }
      (fun j => .of_mem _ (ObjectProperty.ofObj_apply _ j.unop.left.unop))

/-- ... for every category `C` with small limits, restriction to `I` is an equivalence
`Hom_Δ(Hom(I, Set)ᵒᵖ, C) ≃ Hom(I, C)`. -/
@[buffalo "4gynb9uTEE4-11699"]
theorem coyonedaOp_universal (C : Type u₃) [Category.{v₃} C] [HasLimitsOfSize.{u, u} C] :
    (restrictAll (coyonedaOp I)
      (fun G : _ ⥤ C => PreservesLimitsOfSize.{u, u} G)).IsEquivalence :=
  (isLimEnvelope_coyonedaOp I).isEquivalence C _
    (fun _ => ⟨fun _ _ => inferInstance, fun h => ⟨fun {K} _ => h (Cat.of K)⟩⟩)

/-- 4gynb9uTEE4-321 (0:05:21) [prop] `I` is strictly cogenerating in its envelope `Hom(I, Set)ᵒᵖ`
under small limits: every object is the canonical limit of the objects of `I` under it. -/
@[buffalo "4gynb9uTEE4-321"]
theorem coyonedaOp_isDense_op : (coyonedaOp I).op.IsDense := (isLimEnvelope_coyonedaOp I).isDense_op

end AllLimits

/-! ## From envelopes under colimits to envelopes under limits -/

section RightOp

variable {I : Type u₁} [Category.{v₁} I] {E : Type u₂} [Category.{v₂} E] {j : Iᵒᵖ ⥤ E}
  {α : Type t} {J : α → Type w} [∀ a, Category.{w'} (J a)]

/-- An envelope `Iᵒᵖ ⥤ E` under colimits gives an envelope `I ⥤ Eᵒᵖ` under limits. -/
theorem IsColimEnvelope.rightOp (h : IsColimEnvelope j J) :
    IsLimEnvelope j.rightOp (fun a => (J a)ᵒᵖ) where
  full := have := h.full; inferInstance
  faithful := have := h.faithful; inferInstance
  copresentable X a := by
    have := h.presentable (op X) a
    have : PreservesColimitsOfShape (J a)ᵒᵖᵒᵖ (coyoneda.obj (op (j.obj (op X)))) :=
      preservesColimitsOfShape_of_equiv (opOpEquivalence (J a)).symm _
    exact preservesColimitsOfShape_of_natIso
      (F := unopUnop E ⋙ coyoneda.obj (op (j.obj (op X))))
      (NatIso.ofComponents (fun Y => Equiv.toIso (opEquiv Y.unop (op (j.obj (op X)))).symm)
        (fun _ => rfl))
  cogenerates := by
    rintro ⟨Y⟩
    induction h.generates Y with
    | of_mem X hX => obtain ⟨Y⟩ := hX; exact .of_mem _ (ObjectProperty.ofObj_apply _ Y.unop)
    | of_isoClosure e hX hX' => exact .of_isoClosure e.symm.op hX'
    | of_colimitPresentation pres hX hX' =>
      exact .of_limitPresentation
        { diag := pres.diag.op
          π := NatTrans.op pres.ι
          isLimit := pres.isColimit.op } (fun j => hX' j.unop)

/-- `isColimEnvelope_closure`, for a class of objects equal to the closure. -/
theorem isColimEnvelope_of_eq {C : Type u₁} [Category.{v₁} C] (i : C ⥤ E) [i.Full] [i.Faithful]
    [∀ a, HasColimitsOfShape (J a) E]
    (h : ∀ (X : C) (a : α), PreservesColimitsOfShape (J a) (coyoneda.obj (op (i.obj X))))
    (P : ObjectProperty E) (hP : P = (ObjectProperty.ofObj i.obj).colimitsClosure J)
    (hi : ∀ X, P (i.obj X)) : IsColimEnvelope (P.lift i hi) J := by
  subst hP
  exact isColimEnvelope_closure i J h

end RightOp

/-! ## Finite limits, and limits of size `< κ` -/

section CardinalLimits

variable (I : Type u) [SmallCategory I] (κ : Cardinal.{u}) [Fact κ.IsRegular]

/-- `Hom(Hom(X, -), P) = P(X)`, as functors of `P` (Yoneda). -/
def coyonedaHomIso (X : Iᵒᵖ) :
    coyoneda.obj (op (coyoneda.obj X)) ≅ (evaluation I (Type u)).obj X.unop :=
  NatIso.ofComponents (fun _ => Equiv.toIso (coyonedaEquiv (X := X.unop)))
    (fun _ => by ext g; exact coyonedaEquiv_comp _ _)

theorem coyoneda_preservesColimitsOfShape (X : Iᵒᵖ) (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J (coyoneda.obj (op (coyoneda.obj X))) :=
  preservesColimitsOfShape_of_natIso (coyonedaHomIso I X).symm

theorem coyoneda_isCardinalPresentable (X : Iᵒᵖ) :
    IsCardinalPresentable (coyoneda.obj X) κ where
  preservesColimitOfShape J _ _ := coyoneda_preservesColimitsOfShape I X J

/-- The functors `I ⥤ Set` which are `κ`-presentable are the iterated colimits of size `< κ` of
corepresentable functors. -/
theorem isCardinalPresentable_eq_closure : isCardinalPresentable (I ⥤ Type u) κ =
    (ObjectProperty.ofObj (coyoneda (C := I)).obj).colimitsClosure
      (SmallCategoryCardinalLT.categoryFamily κ) :=
  IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (Functor.isStrongGenerator_of_isDense coyoneda)
    (by rintro _ ⟨X⟩; exact coyoneda_isCardinalPresentable I κ X)

/-- The envelope of a small `I` under limits of size `< κ`: the opposite of the category of
`κ`-presentable functors `I ⥤ Set`. -/
abbrev CardEnvelope := (isCardinalPresentable (I ⥤ Type u) κ).FullSubcategoryᵒᵖ

/-- The functor `X ↦ Hom(X, -)` from `I` to this envelope. -/
abbrev toCardEnvelope : I ⥤ CardEnvelope I κ :=
  ((isCardinalPresentable (I ⥤ Type u) κ).lift coyoneda
    (coyoneda_isCardinalPresentable I κ)).rightOp

theorem isLimEnvelope_toCardEnvelope : IsLimEnvelope (toCardEnvelope I κ)
    (fun S => (SmallCategoryCardinalLT.categoryFamily κ S)ᵒᵖ) :=
  (isColimEnvelope_of_eq coyoneda (fun X _ => coyoneda_preservesColimitsOfShape I X _) _
    (isCardinalPresentable_eq_closure I κ) _).rightOp

/-- `F ↦ F|_I` is an equivalence from the functors on the envelope commuting with limits of size
`< κ` to all functors `I ⥤ F`, for `F` with limits of size `< κ`. -/
theorem toCardEnvelope_universal (F : Type u₃) [Category.{v₃} F]
    (hF : ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasLimitsOfShape K F) :
    (restrictAll (toCardEnvelope I κ) (fun G : _ ⥤ F => ∀ (K : Type u) [SmallCategory K],
      HasCardinalLT (Arrow K) κ → PreservesLimitsOfShape K G)).IsEquivalence := by
  have (S : SmallCategoryCardinalLT κ) :
      HasLimitsOfShape (SmallCategoryCardinalLT.categoryFamily κ S)ᵒᵖ F :=
    hF _ ((hasCardinalLT_arrow_op_iff _ κ).2 S.hasCardinalLT)
  refine (isLimEnvelope_toCardEnvelope I κ).isEquivalence F _ (fun G => ⟨fun h S => ?_, ?_⟩)
  · exact h _ ((hasCardinalLT_arrow_op_iff _ κ).2 S.hasCardinalLT)
  · intro h K _ hK
    obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ Kᵒᵖ
      ((hasCardinalLT_arrow_op_iff _ κ).2 hK)
    exact preservesLimitsOfShape_of_equiv (e.op.trans (opOpEquivalence K)) G

end CardinalLimits

end

end Buffalo.Topos.Envelope
