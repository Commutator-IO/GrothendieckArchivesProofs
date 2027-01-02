/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.IndCardinal
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `Ind_π(C)` for `C` with colimits of cardinality at most `π`

We compare, for a small category `C` and a regular cardinal `κ`, the category `Ind_κ(C)` of
`Buffalo.CategoryTheory.IndCardinal` with the presheaves which transform the colimits of size `< κ`
of `C` into limits, and deduce when it has small colimits. Entries 4gynb9uTEE4-3586, -18911, -22438
and -22638 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part06

noncomputable section

section Continuous

variable {C : Type u} [SmallCategory C] (κ : Cardinal.{u}) [Fact κ.IsRegular]

/-- The functor `K ⥤ C / P` attached to a compatible family of elements of `P`. -/
@[simps]
def sectionFunctor {P : Cᵒᵖ ⥤ Type u} {K : Type u} [SmallCategory K] (D : Kᵒᵖ ⥤ Cᵒᵖ)
    (s : ∀ j, (D ⋙ P).obj j) (hs : s ∈ (D ⋙ P).sections) : K ⥤ CostructuredArrow yoneda P where
  obj k := CostructuredArrow.mk (Y := (D.obj (op k)).unop) (yonedaEquiv.symm (s (op k)))
  map {k k'} f := CostructuredArrow.homMk (D.map f.op).unop (by
    have h := hs f.op
    dsimp at h ⊢
    rw [← h, yonedaEquiv_symm_map])
  map_id k := by ext; simp
  map_comp f g := by ext; simp

theorem map_left_yonedaEquiv {P : Cᵒᵖ ⥤ Type u} {X Y : CostructuredArrow yoneda P} (f : X ⟶ Y) :
    P.map f.left.op (yonedaEquiv Y.hom) = yonedaEquiv X.hom := by
  rw [yonedaEquiv_naturality, CostructuredArrow.w]

/-- A presheaf of `Ind_κ(C)` transforms the colimits of size `< κ` which exist in `C` into
limits. -/
theorem elementsFiltered.preservesLimitsOfShape {P : Cᵒᵖ ⥤ Type u} (hP : elementsFiltered κ P)
    (K : Type u) [SmallCategory K] (hK : HasCardinalLT (Arrow K) κ) :
    PreservesLimitsOfShape Kᵒᵖ P where
  preservesLimit {D} := ⟨fun {c} hc => by
    have : IsCardinalFiltered (CostructuredArrow yoneda P) κ := hP
    have := isFiltered_of_isCardinalFiltered (CostructuredArrow yoneda P) κ
    rw [Types.isLimit_iff]
    intro s hs
    let S := sectionFunctor D s hs
    refine existsUnique_of_exists_of_unique ?_ ?_
    · let t : Cocone S := IsCardinalFiltered.cocone (κ := κ) S hK
      let d : Cone D :=
        { pt := op t.pt.left
          π := { app := fun j => (t.ι.app j.unop).left.op
                 naturality := fun j j' f => by
                  have h := congrArg (fun a => (CommaMorphism.left a).op) (t.w f.unop)
                  exact (Category.id_comp _).trans h.symm } }
      refine ⟨P.map (hc.lift d) (yonedaEquiv t.pt.hom), fun j => ?_⟩
      have h₁ : hc.lift d ≫ c.π.app j = (t.ι.app j.unop).left.op := hc.fac d j
      have h₂ : P.map (t.ι.app j.unop).left.op (yonedaEquiv t.pt.hom) = s j :=
        (map_left_yonedaEquiv (t.ι.app j.unop)).trans (yonedaEquiv.apply_symm_apply _)
      have h₃ : P.map (hc.lift d ≫ c.π.app j) (yonedaEquiv t.pt.hom) = s j := by rw [h₁]; exact h₂
      have h₄ := P.map_comp (hc.lift d) (c.π.app j)
      exact (ConcreteCategory.congr_hom h₄ (yonedaEquiv t.pt.hom)).symm.trans h₃
    · intro x x' hx hx'
      let a : CostructuredArrow yoneda P :=
        CostructuredArrow.mk (Y := c.pt.unop) (yonedaEquiv.symm x)
      let a' : CostructuredArrow yoneda P :=
        CostructuredArrow.mk (Y := c.pt.unop) (yonedaEquiv.symm x')
      let q (k : K) : S.obj k ⟶ a := CostructuredArrow.homMk (c.π.app (op k)).unop (by
        have h := hx (op k)
        exact (yonedaEquiv_symm_map (c.π.app (op k)) x).symm.trans (congrArg yonedaEquiv.symm h))
      let q' (k : K) : S.obj k ⟶ a' := CostructuredArrow.homMk (c.π.app (op k)).unop (by
        have h := hx' (op k)
        exact (yonedaEquiv_symm_map (c.π.app (op k)) x').symm.trans (congrArg yonedaEquiv.symm h))
      let f := IsFiltered.leftToMax a a'
      let f' := IsFiltered.rightToMax a a'
      obtain ⟨m, b, e, hb⟩ := IsCardinalFiltered.wideSpan (κ := κ)
        (fun k => IsFiltered.coeqHom (q k ≫ f) (q' k ≫ f'))
        (hasCardinalLT_of_hasCardinalLT_arrow hK)
      have key (k : K) : (q k ≫ f) ≫ e = (q' k ≫ f') ≫ e := by
        rw [← hb k, ← Category.assoc, ← Category.assoc, IsFiltered.coeq_condition]
      have h : (f ≫ e).left.op = (f' ≫ e).left.op := by
        refine hc.hom_ext (fun j => ?_)
        have h' : ((c.π.app j).unop ≫ f.left) ≫ e.left = ((c.π.app j).unop ≫ f'.left) ≫ e.left :=
          congrArg CommaMorphism.left (key j.unop)
        rw [Category.assoc, Category.assoc] at h'
        exact congrArg Quiver.Hom.op h'
      have h₁ := map_left_yonedaEquiv (f ≫ e)
      have h₂ := map_left_yonedaEquiv (f' ≫ e)
      rw [h] at h₁
      have h₃ : yonedaEquiv a.hom = yonedaEquiv a'.hom := h₁.symm.trans h₂
      simpa [a, a'] using h₃⟩

/-- If `C` has colimits of size `< κ`, then `Ind_κ(C)` is the category of the presheaves which
transform them into limits. -/
theorem elementsFiltered_iff_preservesLimits
    (hC : ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasColimitsOfShape K C)
    (P : Cᵒᵖ ⥤ Type u) : elementsFiltered κ P ↔
      ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ →
        PreservesLimitsOfShape Kᵒᵖ P := by
  refine ⟨fun h K _ hK => h.preservesLimitsOfShape κ K hK, fun h => ⟨fun {K} _ S hK => ?_⟩⟩
  have := hC K hK
  have := h K hK
  have : HasColimitsOfShape Kᵒᵖᵒᵖ C := hasColimitsOfShape_of_equivalence (opOpEquivalence K).symm
  have : HasLimitsOfShape Kᵒᵖ Cᵒᵖ := hasLimitsOfShape_op_of_hasColimitsOfShape
  have : HasLimitsOfShape Kᵒᵖ P.Elements := inferInstance
  have : HasColimitsOfShape K P.Elementsᵒᵖ := by
    have : HasLimitsOfShape Kᵒᵖ P.Elements := this
    exact hasColimitsOfShape_op_of_hasLimitsOfShape
  have : HasColimitsOfShape K (CostructuredArrow yoneda P) :=
    Adjunction.hasColimitsOfShape_of_equivalence
      (Functor.Elements.costructuredArrowYonedaEquivalence P).inverse
  exact ⟨colimit.cocone S⟩

end Continuous

/-! ## Limits of functors commuting with limits -/

section Limits

variable {R : Type u₁} [Category.{v₁} R] {D : Type u₂} [Category.{v₂} D]
  (K : Type w) [Category.{v} K] (J : Type u₃) [Category.{v₃} J]

/-- A limit of functors commuting with limits of shape `K` commutes with limits of shape `K`. -/
theorem preservesLimitsOfShape_of_isLimit [HasLimitsOfShape J D] {F : J ⥤ R ⥤ D} {c : Cone F}
    (hc : IsLimit c) (h : ∀ j, PreservesLimitsOfShape K (F.obj j)) :
    PreservesLimitsOfShape K c.pt := by
  have : PreservesLimitsOfShape K F.flip :=
    preservesLimitsOfShape_of_evaluation _ _ (fun j => h j)
  have e : c.pt ≅ F.flip ⋙ lim :=
    hc.conePointUniqueUpToIso (limit.isLimit F) ≪≫ limitIsoFlipCompLim F
  exact preservesLimitsOfShape_of_natIso e.symm

instance [HasLimitsOfShape J D] : (ObjectProperty.preservesLimitsOfShape K :
    ObjectProperty (R ⥤ D)).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro _ ⟨p⟩
    exact preservesLimitsOfShape_of_isLimit K J p.isLimit p.prop_diag_obj

end Limits

/-! ## Colimits in `Ind_κ(C)` -/

section Colimits

variable (κ : Cardinal.{u}) [Fact κ.IsRegular] (C : Type u) [SmallCategory C]

/-- If `C` has colimits of size `< κ`, then `Ind_κ(C)` is locally `κ`-presentable. -/
theorem indCard_isCardinalLocallyPresentable
    (hC : ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasColimitsOfShape K C) :
    IsCardinalLocallyPresentable (IndCard κ C) κ := by
  have (J : Type u) [SmallCategory J] :
      (elementsFiltered (C := C) κ).IsClosedUnderLimitsOfShape J := ⟨by
      rintro P ⟨p⟩
      rw [elementsFiltered_iff_preservesLimits κ hC]
      intro K _ hK
      exact ObjectProperty.prop_of_isLimit (P := ObjectProperty.preservesLimitsOfShape Kᵒᵖ)
        p.isLimit (fun j => (p.prop_diag_obj j).preservesLimitsOfShape κ K hK)⟩
  have : HasLimitsOfSize.{u, u} (IndCard κ C) := ⟨fun J _ =>
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (elementsFiltered (C := C) κ).ι⟩
  have : PreservesLimitsOfSize.{u, u} (elementsFiltered (C := C) κ).ι := ⟨inferInstance⟩
  have : IsAccessibleCategory.{u} (IndCard κ C) := ⟨κ, inferInstance, inferInstance⟩
  have : Functor.IsAccessible.{u} (elementsFiltered (C := C) κ).ι :=
    Functor.isAccessible_of_isCardinalAccessible _ κ
  have : (elementsFiltered (C := C) κ).ι.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
      (SolutionSetCondition.of_isCardinalAccessible _)
  exact (Adjunction.ofIsRightAdjoint
    (elementsFiltered (C := C) κ).ι).isCardinalLocallyPresentable κ

/-- 4gynb9uTEE4-3586 (0:59:46) [prop] For `C` small with split idempotents, `Ind_π(C)` has
arbitrary (small) colimits if and only if `C` has colimits of cardinality at most `π` (`< κ` for
`κ = π⁺`). -/
@[buffalo "4gynb9uTEE4-3586"]
theorem indCard_hasColimits_iff [IsIdempotentComplete C] :
    HasColimitsOfSize.{u, u} (IndCard κ C) ↔
      ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasColimitsOfShape K C := by
  refine ⟨fun _ K _ hK => ?_, fun h => ?_⟩
  · have := isClosedUnderColimitsOfShape_isCardinalPresentable (IndCard κ C) (κ := κ) hK
    have : HasColimitsOfShape K (isCardinalPresentable (IndCard κ C) κ).FullSubcategory :=
      hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
        (isCardinalPresentable (IndCard κ C) κ).ι
    exact Adjunction.hasColimitsOfShape_of_equivalence (toIndCardPresentable κ C)
  · have := indCard_isCardinalLocallyPresentable κ C h
    infer_instance

end Colimits

/-! ## The three equivalent conditions of the first structure theorem -/

section Structure

variable (κ : Cardinal.{u}) [Fact κ.IsRegular] (E : Type u₁) [Category.{u} E]

/-- A small category equivalent to the category of `κ`-presentable objects of `E`. -/
abbrev SmallPresentable [IsCardinalAccessibleCategory E κ] : Type u :=
  SmallModel.{u} (isCardinalPresentable E κ).FullSubcategory

variable [IsCardinalAccessibleCategory E κ]

/-- Its embedding in `E`. -/
abbrev smallPresentableι : SmallPresentable κ E ⥤ E :=
  (equivSmallModel (isCardinalPresentable E κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable E κ).ι

theorem smallPresentableι_generator :
    (ObjectProperty.ofObj (smallPresentableι κ E).obj).IsCardinalFilteredGenerator κ :=
  (isCardinalFilteredGenerator_isCardinalPresentable E κ).of_le_isoClosure
    (fun X hX => ⟨_, ObjectProperty.ofObj_apply _ ((equivSmallModel
      (isCardinalPresentable E κ).FullSubcategory).functor.obj ⟨X, hX⟩),
      ⟨((isCardinalPresentable E κ).ι.mapIso ((equivSmallModel
        (isCardinalPresentable E κ).FullSubcategory).unitIso.app ⟨X, hX⟩))⟩⟩)
    (by rintro _ ⟨X⟩; exact ((equivSmallModel
      (isCardinalPresentable E κ).FullSubcategory).inverse.obj X).property)

/-- 4gynb9uTEE4-18460 (5:07:40) [prop] ... and `E ≃ Ind_π(E_π)`, for every `π`-accessible `E`. -/
@[buffalo "4gynb9uTEE4-18460"]
def accessibleEquivIndCard : E ≌ IndCard κ (SmallPresentable κ E) :=
  have := toIndCardOfGenerator_isEquivalence κ _ (smallPresentableι_generator κ E)
  (toIndCardOfGenerator κ _ (smallPresentableι_generator κ E)).asEquivalence

omit [IsCardinalAccessibleCategory E κ] in
/-- 4gynb9uTEE4-18911 (5:15:11) [thm] For `E` with small colimits, a) `E` is `π`-accessible if and
only if b) `E ≃ Ind_π(C)` with `C` small ... (the equivalence of a) and c) is
`Buffalo.Topos.Part06.locallyPresentable_iff_dense`). -/
@[buffalo "4gynb9uTEE4-18911"]
theorem isCardinalAccessibleCategory_iff_indCard : IsCardinalAccessibleCategory E κ ↔
    ∃ (C : Type u) (_ : SmallCategory C), Nonempty (E ≌ IndCard κ C) := by
  refine ⟨fun _ => ⟨SmallPresentable κ E, inferInstance, ⟨accessibleEquivIndCard κ E⟩⟩, ?_⟩
  rintro ⟨C, _, ⟨e⟩⟩
  exact { toHasCardinalFilteredGenerator := e.symm.hasCardinalFilteredGenerator κ
          hasColimitsOfShape' := fun J _ _ =>
            Adjunction.hasColimitsOfShape_of_equivalence e.functor }

end Structure

/-! ## Theories defined by finite limits -/

section Lex

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (C : Type u) [SmallCategory C]

theorem hasCardinalLT_arrow_aleph0_iff (K : Type u) [SmallCategory K] :
    HasCardinalLT (Arrow K) Cardinal.aleph0.{u} ↔ Nonempty (FinCategory K) := by
  rw [hasCardinalLT_aleph0_iff, Arrow.finite_iff]

variable {C} in
theorem elementsFiltered_aleph0_iff [HasFiniteColimits C] (P : Cᵒᵖ ⥤ Type u) :
    elementsFiltered Cardinal.aleph0.{u} P ↔ PreservesFiniteLimits P := by
  have hC (K : Type u) [SmallCategory K] (hK : HasCardinalLT (Arrow K) Cardinal.aleph0.{u}) :
      HasColimitsOfShape K C := by
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance
  rw [elementsFiltered_iff_preservesLimits _ hC]
  constructor
  · intro h
    refine preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u} _ (fun J _ _ => ?_)
    have := h Jᵒᵖ ((hasCardinalLT_arrow_aleph0_iff _).2 ⟨inferInstance⟩)
    exact preservesLimitsOfShape_of_equiv (opOpEquivalence J) P
  · intro _ K _ hK
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance

/-- The category `T(Set)` of the realizations in sets of the theory defined by finite limits and
represented by `Cᵒᵖ`, `C` a small category with finite colimits: the left exact functors
`Cᵒᵖ ⥤ Set`. -/
abbrev LexPresheaf :=
  (ObjectProperty.preservesFiniteLimits (J := Cᵒᵖ) (C := Type u)).FullSubcategory

variable [HasFiniteColimits C]

theorem elementsFiltered_aleph0_eq : elementsFiltered (C := C) Cardinal.aleph0.{u} =
    ObjectProperty.preservesFiniteLimits := by
  ext P
  exact elementsFiltered_aleph0_iff P

/-- `S = Ind(Σ₀)`, for `Σ₀ = C`. -/
def lexEquivInd : IndCard Cardinal.aleph0.{u} C ≌ LexPresheaf C :=
  ObjectProperty.fullSubcategoryCongr (elementsFiltered_aleph0_eq C)

/-- `S = T(Set)` is locally finitely presentable. -/
instance : IsLocallyFinitelyPresentable.{u} (LexPresheaf C) := by
  have := indCard_isCardinalLocallyPresentable Cardinal.aleph0.{u} C (fun K _ hK => by
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance)
  exact (lexEquivInd C).isCardinalLocallyPresentable _

/-- The functor `Σ₀ ⥤ S`, `X ↦ Hom(-, X)`. -/
abbrev toLexPresheaf : C ⥤ LexPresheaf C :=
  toIndCard Cardinal.aleph0.{u} C ⋙ (lexEquivInd C).functor

/-- 4gynb9uTEE4-22438 (6:13:58) [prop] For a theory defined by finite limits, represented by
`R₀ = Σ₀ᵒᵖ`, `Σ₀ ≃ S_fp` (so `R₀ ≃ (S_fp)ᵒᵖ`; `S ≃ Ind(Σ₀)` is `lexEquivInd`). -/
@[buffalo "4gynb9uTEE4-22438"]
theorem toLexPresheaf_isEquivalence :
    ((isCardinalPresentable (LexPresheaf C) Cardinal.aleph0.{u}).lift (toLexPresheaf C) (fun X =>
      (isCardinalPresentable_iff_of_isEquivalence ((toIndCard Cardinal.aleph0.{u} C).obj X) _
        (lexEquivInd C).functor).2 inferInstance)).IsEquivalence := by
  have : IsIdempotentComplete C := by
    have : IsIdempotentComplete Cᵒᵖ :=
      (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent Cᵒᵖ).2
        (fun X p hp => inferInstance)
    exact Idempotents.isIdempotentComplete_iff_opposite.1 this
  refine { essSurj := ⟨fun P => ?_⟩ }
  have h : IsCardinalPresentable ((lexEquivInd C).inverse.obj P.obj) Cardinal.aleph0.{u} :=
    have : IsCardinalPresentable P.obj Cardinal.aleph0.{u} := P.property
    (isCardinalPresentable_iff_of_isEquivalence P.obj _ (lexEquivInd C).inverse).2 this
  obtain ⟨X, ⟨e⟩⟩ := (toIndCardPresentable_isEquivalence Cardinal.aleph0.{u} C).essSurj.mem_essImage
    ⟨_, h⟩
  exact ⟨X, ⟨ObjectProperty.isoMk _ ((lexEquivInd C).functor.mapIso
    ((isCardinalPresentable _ _).ι.mapIso e) ≪≫ (lexEquivInd C).counitIso.app P.obj)⟩⟩

/-- 4gynb9uTEE4-22638 (6:17:18) [thm] A category `S` with small colimits (and small `Hom`s) is
`T(Set)` for a theory defined by finite limits if and only if it is locally finitely presentable,
that is, `S_fp` is essentially small and strictly generating
(`Buffalo.Topos.Part06.locallyPresentable_iff_dense`). -/
@[buffalo "4gynb9uTEE4-22638"]
theorem isLocallyFinitelyPresentable_iff_lex (S : Type u₁) [Category.{u} S]
    [HasColimitsOfSize.{u, u} S] : IsLocallyFinitelyPresentable.{u} S ↔
      ∃ (C : Type u) (_ : SmallCategory C) (_ : HasFiniteColimits C),
        Nonempty (S ≌ LexPresheaf C) := by
  constructor
  · intro _
    have : HasFiniteColimits (SmallPresentable Cardinal.aleph0.{u} S) := by
      refine hasFiniteColimits_of_hasFiniteColimits_of_size.{u} _ (fun J _ _ => ?_)
      have := isClosedUnderColimitsOfShape_isCardinalPresentable S (κ := Cardinal.aleph0.{u})
        ((hasCardinalLT_arrow_aleph0_iff J).2 ⟨inferInstance⟩)
      have : HasColimitsOfShape J
          (isCardinalPresentable S Cardinal.aleph0.{u}).FullSubcategory :=
        hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
          (isCardinalPresentable S Cardinal.aleph0.{u}).ι
      exact Adjunction.hasColimitsOfShape_of_equivalence (equivSmallModel _).inverse
    exact ⟨_, _, this, ⟨(accessibleEquivIndCard Cardinal.aleph0.{u} S).trans (lexEquivInd _)⟩⟩
  · rintro ⟨C, _, _, ⟨e⟩⟩
    exact e.symm.isCardinalLocallyPresentable _

end Lex

end

end Buffalo.Topos.Envelope
