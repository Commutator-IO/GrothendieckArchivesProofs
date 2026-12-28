/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Types.PreservesLimit
public import Buffalo.CategoryTheory.StrictGeneration
public import Buffalo.CategoryTheory.IndContinuous
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the category of set-valued models of a small category with limits

Let `R₀` be a small category, `Σ₀ = R₀ᵒᵖ`, and `D` a small set of small diagram shapes. The
realizations in sets of the theory `Hom_D(R₀, -)` form the category `S` of the presheaves on `Σ₀`
which transform the colimits of shape in `D` into limits (`Models K`). We prove that `S` is locally
presentable, that it is the envelope of `Σ₀` under small colimits, keeping the colimits of `Σ₀` of
shape in `D` (`models_universal`), that `R = Sᵒᵖ` represents the theory extended to the categories
with small limits (`modelsOp_universal`), and that conversely every locally presentable category is
of this form. Entries 4gynb9uTEE4-22054, -22118, -3791, -17880, -15016, -15081, -3986, -1845, -4186
and -16782 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Objects orthogonal to a small set of arrows -/

section Orthogonal

variable {E : Type u₁} [Category.{v₁} E] [IsLocallyPresentable.{u} E] (W : MorphismProperty E)
  [MorphismProperty.IsSmall.{u} W]

/-- The sources and the targets of a small set of arrows of a locally presentable category are all
`κ`-presentable, for a `κ` such that the category is locally `κ`-presentable. -/
theorem exists_isCardinalPresentable_of_isSmall : ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
    IsCardinalLocallyPresentable E κ ∧ ∀ ⦃X Y : E⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
  let g : W.toSet ⊕ W.toSet → E := Sum.elim (fun f => f.val.left) (fun f => f.val.right)
  let P : ObjectProperty E := ObjectProperty.ofObj g
  obtain ⟨κ₁, _, h₁⟩ := IsLocallyPresentable.exists_cardinal.{u} E
  obtain ⟨κ₂, _, h₂⟩ := P.le_isCardinalPresentable.{u}
  have key (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : κ₂ ≤ κ) ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) :
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ :=
    ⟨isCardinalPresentable_monotone E hκ _ (h₂ _ (ObjectProperty.ofObj_apply g
      (Sum.inl ⟨Arrow.mk f, hf⟩))), isCardinalPresentable_monotone E hκ _ (h₂ _
      (ObjectProperty.ofObj_apply g (Sum.inr ⟨Arrow.mk f, hf⟩)))⟩
  rcases le_total κ₁ κ₂ with h | h
  · exact ⟨κ₂, inferInstance, .of_le E h, key κ₂ le_rfl⟩
  · exact ⟨κ₁, inferInstance, h₁, key κ₁ h⟩

/-- In a locally presentable category, the objects orthogonal to a small set of arrows form a
reflective subcategory ... -/
theorem isRightAdjoint_ι_isLocal' : W.isLocal.ι.IsRightAdjoint := by
  obtain ⟨κ, _, _, h⟩ := exists_isCardinalPresentable_of_isSmall W
  exact MorphismProperty.isRightAdjoint_ι_isLocal W κ h

/-- ... which is locally presentable. -/
theorem isLocallyPresentable_isLocal' : IsLocallyPresentable.{u} W.isLocal.FullSubcategory := by
  obtain ⟨κ, _, _, h⟩ := exists_isCardinalPresentable_of_isSmall W
  exact ⟨κ, inferInstance, MorphismProperty.isLocallyPresentable_isLocal W κ h⟩

end Orthogonal

/-! ## Topoi are locally presentable -/

section Topos

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The inclusions of the covering sieves in the representable presheaves. -/
def coveringInclusions : MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  MorphismProperty.ofHoms (fun (S : Σ X : C, {S : Sieve X // S ∈ J X}) =>
    (Sieve.shrinkFunctor.{u} S.snd.val).ι)

theorem isLocal_coveringInclusions :
    (coveringInclusions J).isLocal = Presheaf.IsSheaf (A := Type u) J := by
  ext P
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h X S hS
    rw [Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp]
    exact h _ (MorphismProperty.ofHoms.mk
      (f := fun (S : Σ X : C, {S : Sieve X // S ∈ J X}) => (Sieve.shrinkFunctor.{u} S.snd.val).ι)
      ⟨X, S, hS⟩)
  · rintro h _ _ _ ⟨⟨X, S, hS⟩⟩
    exact (Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp S P).1 (h S hS)

instance : MorphismProperty.IsSmall.{u} (coveringInclusions J) := by
  dsimp [coveringInclusions]
  infer_instance

/-- 4gynb9uTEE4-16782 (4:39:42) [ex] Every topos is an accessible category: the category of sheaves
of sets on a small site is even locally presentable. -/
@[buffalo "4gynb9uTEE4-16782"]
instance sheaf_isLocallyPresentable : IsLocallyPresentable.{u} (Sheaf J (Type u)) := by
  have := isLocallyPresentable_isLocal' (coveringInclusions J)
  rwa [isLocal_coveringInclusions] at this

theorem sheaf_isAccessibleCategory : IsAccessibleCategory.{u} (Sheaf J (Type u)) :=
  inferInstance

end Topos

/-! ## Models -/

section Models

variable {C : Type u} [SmallCategory C] {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)]

/-- The presheaves on `C` which transform the colimits of the shapes `K a` which exist in `C` into
limits. For `C = Σ₀ = R₀ᵒᵖ`, these are the functors `R₀ ⥤ Set` commuting with the limits of the
shapes `(K a)ᵒᵖ`. -/
def modelProperty : ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun P => ∀ a, PreservesLimitsOfShape (K a)ᵒᵖ P

/-- The arrows `colim Hom(-, F(k)) ⟶ Hom(-, colim F(k))`. -/
def modelArrows : MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  ⨆ (x : Σ a, (K a)ᵒᵖ ⥤ Cᵒᵖ), MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} x.snd)

theorem modelProperty_eq_isLocal :
    modelProperty (C := C) K = (modelArrows (C := C) K).isLocal := by
  ext P
  have h (a : α) : PreservesLimitsOfShape (K a)ᵒᵖ P ↔ (⨆ (F : (K a)ᵒᵖ ⥤ Cᵒᵖ),
      MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} F)).isLocal P := by
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal]
  change (∀ a, _) ↔ _
  simp only [h, modelArrows, MorphismProperty.isLocal_iSup, iInf_apply, iInf_Prop_eq,
    Sigma.forall]

instance : MorphismProperty.IsSmall.{u} (modelArrows (C := C) K) := by
  dsimp only [modelArrows]
  infer_instance

variable (C) in
/-- The category `S` of the realizations in sets of the theory of the functors `Cᵒᵖ ⥤ ·` commuting
with limits of the shapes `(K a)ᵒᵖ`. -/
abbrev Models := (modelProperty (C := C) K).FullSubcategory

/-- 4gynb9uTEE4-15081 (4:11:21) [prop] The category `S = Rᵒᵖ = T(Set)` of set-theoretic realizations
of a theory defined by a small category `R₀` with limits of given types is an accessible category:
it is even locally presentable. -/
@[buffalo "4gynb9uTEE4-15081"]
instance models_isLocallyPresentable : IsLocallyPresentable.{u} (Models C K) := by
  have := isLocallyPresentable_isLocal' (modelArrows (C := C) K)
  rwa [← modelProperty_eq_isLocal] at this

instance : (modelProperty (C := C) K).ι.IsRightAdjoint := by
  have := isRightAdjoint_ι_isLocal' (modelArrows (C := C) K)
  rwa [← modelProperty_eq_isLocal] at this

theorem modelProperty_yoneda (X : C) : modelProperty K (yoneda.obj X) :=
  fun _ => inferInstance

instance : (modelProperty (C := C) K).IsClosedUnderIsomorphisms where
  of_iso e h a := by
    have := h a
    exact preservesLimitsOfShape_of_natIso e

/-- The functor `Σ₀ ⥤ S`, `X ↦ Hom(-, X)`. -/
abbrev toModels : C ⥤ Models C K :=
  (modelProperty K).lift yoneda (modelProperty_yoneda K)

end Models

/-! ## The universal property of a reflective category of presheaves -/

section Congr

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] {F : Type u₃}
  [Category.{v₃} F]

theorem restrict_congr {i : C ⥤ E} {Q : ObjectProperty (E ⥤ F)} {R R' : ObjectProperty (C ⥤ F)}
    (e : R = R') (H : ∃ h, (restrict i Q R h).IsEquivalence) :
    ∃ h, (restrict i Q R' h).IsEquivalence := by
  subst e
  exact H

end Congr

section Universal

variable {C : Type u} [SmallCategory C] (P : ObjectProperty (Cᵒᵖ ⥤ Type u))
  (hP : ∀ X, P (yoneda.obj X)) {F : Type u₃} [Category.{u} F]

/-- `Hom(Hom(-, X), M) = M(X)`, in a full subcategory of presheaves containing the representable
ones. -/
def restrictedLiftIso : Presheaf.restrictedYoneda (P.lift yoneda hP) ≅ P.ι :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun X => Equiv.toIso
    { toFun := fun g => yonedaEquiv g.hom
      invFun := fun x => ObjectProperty.homMk (yonedaEquiv.symm x)
      left_inv := fun g => ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_apply g.hom)
      right_inv := fun x => yonedaEquiv.apply_symm_apply x })
    (fun f => by ext g; exact (yonedaEquiv_naturality g.hom f.unop).symm))
    (fun f => by ext X g; exact yonedaEquiv_comp g.hom f.hom)

instance isDense_lift : (P.lift yoneda hP).IsDense := by
  have : (Presheaf.restrictedYoneda (P.lift yoneda hP)).Full :=
    Functor.Full.of_iso (restrictedLiftIso P hP).symm
  have : (Presheaf.restrictedYoneda (P.lift yoneda hP)).Faithful :=
    Functor.Faithful.of_iso (restrictedLiftIso P hP).symm
  exact isDense_of_restrictedYoneda _

instance isRightAdjoint_restrictedYoneda_of_hasColimits {E : Type u₁} [Category.{u} E]
    [HasColimitsOfSize.{u, u} E] (i : C ⥤ E) : (Presheaf.restrictedYoneda i).IsRightAdjoint := by
  obtain ⟨L, _, ⟨adj⟩⟩ := exists_presheaf_extension i
  exact ⟨L, ⟨adj⟩⟩

theorem homIn_lift_iff [P.IsClosedUnderIsomorphisms] (A : C ⥤ F) :
    homIn (P.lift yoneda hP) A ↔ ∀ Y, P ((Presheaf.restrictedYoneda A).obj Y) := by
  refine forall_congr' (fun Y => ?_)
  rw [Functor.essImage_eq_of_natIso (restrictedLiftIso P hP)]
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    exact P.prop_of_iso e G.property
  · intro h
    exact ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩

/-- `A` commutes with the colimits of shape `K` if and only if the presheaves `Hom(A(-), Y)`
transform them into limits. -/
theorem preservesColimitsOfShape_iff_restrictedYoneda (K : Type w) [Category.{v} K] (A : C ⥤ F) :
    PreservesColimitsOfShape K A ↔
      ∀ Y, PreservesLimitsOfShape Kᵒᵖ ((Presheaf.restrictedYoneda A).obj Y) := by
  constructor
  · intro _ Y
    have := preservesColimitsOfShape_of_equiv (opOpEquivalence K).symm A
    have : PreservesLimitsOfShape Kᵒᵖ A.op := preservesLimitsOfShape_op Kᵒᵖ A
    exact inferInstanceAs (PreservesLimitsOfShape Kᵒᵖ (A.op ⋙ yoneda.obj Y))
  · intro h
    have : PreservesLimitsOfShape Kᵒᵖ A.op := ⟨⟨fun hc => ⟨yonedaJointlyReflectsLimits _ _
      (fun Y => by
        have := h Y
        exact isLimitOfPreserves ((Presheaf.restrictedYoneda A).obj Y) hc)⟩⟩⟩
    exact preservesColimitsOfShape_of_op K A

/-- 4gynb9uTEE4-22118 (6:08:38) [prop] For a theory relative to the limits of the types
`(K a)ᵒᵖ`, represented by `R₀ = Σ₀ᵒᵖ`, `S = T(Set)` is the envelope of `Σ₀` under small colimits,
keeping the colimits of the types `K a` which `Σ₀` has: `Σ₀ ⥤ S` is fully faithful, commutes with
them, and the functors `S ⥤ F` commuting with small colimits are the functors `Σ₀ ⥤ F` commuting
with the colimits of the types `K a`. -/
@[buffalo "4gynb9uTEE4-22118"]
theorem models_universal {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)]
    [HasColimitsOfSize.{u, u} F] :
    ∃ h, (restrict (toModels (C := C) K)
      (fun G : Models C K ⥤ F => PreservesColimitsOfSize.{u, u} G)
      (fun A => ∀ a, PreservesColimitsOfShape (K a) A) h).IsEquivalence := by
  have key (A : C ⥤ F) : homIn (toModels (C := C) K) A ↔
      ∀ a, PreservesColimitsOfShape (K a) A := by
    rw [homIn_lift_iff]
    simp only [preservesColimitsOfShape_iff_restrictedYoneda]
    exact forall_comm
  exact restrict_congr (funext fun A => propext (key A))
    ⟨_, cocontinuous_restrict_isEquivalence (F := F) (toModels (C := C) K)⟩

instance {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)] (a : α) :
    PreservesColimitsOfShape (K a) (toModels (C := C) K) := by
  rw [preservesColimitsOfShape_iff_restrictedYoneda]
  intro M
  have : PreservesLimitsOfShape (K a)ᵒᵖ ((modelProperty (C := C) K).ι.obj M) := M.property a
  exact preservesLimitsOfShape_of_natIso ((restrictedLiftIso _ _).app M).symm

end Universal

/-! ## Continuous functors on the opposite category -/

section Opposite

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] (i : C ⥤ E)
  {F : Type u₃} [Category.{v₃} F]

/-- If restriction along `i` is an equivalence between classes of functors with values in `Fᵒᵖ`, so
is restriction along `i.op` between the classes of the contravariant functors with values in `F`
which correspond to them. -/
theorem restrict_op_isEquivalence {Q : ObjectProperty (E ⥤ Fᵒᵖ)} {R : ObjectProperty (C ⥤ Fᵒᵖ)}
    {Q' : ObjectProperty (Eᵒᵖ ⥤ F)} {R' : ObjectProperty (Cᵒᵖ ⥤ F)}
    (hQ : ∀ G, Q' G ↔ Q G.rightOp) (hR : ∀ A, R' A ↔ R A.rightOp) (h : ∀ G, Q G → R (i ⋙ G))
    (h' : ∀ G, Q' G → R' (i.op ⋙ G)) (H : (restrict i Q R h).IsEquivalence) :
    (restrict i.op Q' R' h').IsEquivalence := by
  let o (G : Q'.FullSubcategory) : Q.FullSubcategory := ⟨G.obj.rightOp, (hQ _).1 G.property⟩
  have full : (restrict i.op Q' R' h').Full := ⟨fun {G G'} f => by
    obtain ⟨β, hβ⟩ := (restrict i Q R h).map_surjective
      (X := o G') (Y := o G) (ObjectProperty.homMk (NatTrans.rightOp f.hom))
    refine ⟨ObjectProperty.homMk (NatTrans.removeRightOp β.hom), ?_⟩
    ext X
    exact congrArg Quiver.Hom.unop
      (NatTrans.congr_app (congrArg (fun t => t.hom) hβ) X.unop)⟩
  have faithful : (restrict i.op Q' R' h').Faithful := ⟨fun {G G'} β β' hh => by
    have : (ObjectProperty.homMk (NatTrans.rightOp β.hom) : o G' ⟶ o G) =
        ObjectProperty.homMk (NatTrans.rightOp β'.hom) :=
      (restrict i Q R h).map_injective (ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun X => congrArg Quiver.Hom.op
          (NatTrans.congr_app (congrArg (fun t => t.hom) hh) (op X)))))
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
    exact congrArg Quiver.Hom.unop
      (NatTrans.congr_app (congrArg (fun t => t.hom) this) X.unop)⟩
  have ess : (restrict i.op Q' R' h').EssSurj := ⟨fun A => by
    let A' : R.FullSubcategory := ⟨A.obj.rightOp, (hR _).1 A.property⟩
    let G := (restrict i Q R h).objPreimage A'
    let e := R.ι.mapIso ((restrict i Q R h).objObjPreimageIso A')
    refine ⟨⟨G.obj.leftOp, (hQ _).2 G.property⟩, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun X => (e.app X.unop).unop.symm) (fun {X Y} f => ?_))⟩⟩
    exact Quiver.Hom.op_inj (e.inv.naturality f.unop).symm⟩
  exact {}

theorem preservesLimitsOfShape_iff_rightOp (K : Type w) [Category.{v} K] (G : Eᵒᵖ ⥤ F) :
    PreservesLimitsOfShape Kᵒᵖ G ↔ PreservesColimitsOfShape K G.rightOp :=
  ⟨fun _ => preservesColimitsOfShape_rightOp K G, fun _ =>
    have := preservesColimitsOfShape_of_equiv (opOpEquivalence K).symm G.rightOp
    preservesLimitsOfShape_of_rightOp Kᵒᵖ G⟩

theorem preservesLimitsOfSize_iff_rightOp (G : Eᵒᵖ ⥤ F) :
    PreservesLimitsOfSize.{u, u} G ↔ PreservesColimitsOfSize.{u, u} G.rightOp :=
  ⟨fun _ => preservesColimitsOfSize_rightOp G, fun _ => preservesLimitsOfSize_of_rightOp G⟩

end Opposite

section ModelsOp

variable {C : Type u} [SmallCategory C] {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)]
  {F : Type u₃} [Category.{u} F]

/-- 4gynb9uTEE4-22054 (6:07:34) [prop] If `R₀ = Cᵒᵖ` represents a theory for the categories with
limits of the types `(K a)ᵒᵖ`, the theory extended to the categories `F` with small limits is
represented by `R = T(Set)ᵒᵖ`, the envelope of `R₀` under small limits: restriction along
`R₀ ⥤ R`, which is fully faithful, is an equivalence between the functors `R ⥤ F` commuting with
small limits and the functors `R₀ ⥤ F` commuting with the limits of the types `(K a)ᵒᵖ`. -/
@[buffalo "4gynb9uTEE4-22054"]
theorem modelsOp_universal [HasLimitsOfSize.{u, u} F] :
    ∃ h, (restrict (toModels (C := C) K).op
      (fun G : (Models C K)ᵒᵖ ⥤ F => PreservesLimitsOfSize.{u, u} G)
      (fun A => ∀ a, PreservesLimitsOfShape (K a)ᵒᵖ A) h).IsEquivalence := by
  obtain ⟨h, H⟩ := models_universal (C := C) (F := Fᵒᵖ) K
  have hQ (G : (Models C K)ᵒᵖ ⥤ F) : PreservesLimitsOfSize.{u, u} G ↔
    PreservesColimitsOfSize.{u, u} G.rightOp := preservesLimitsOfSize_iff_rightOp G
  have hR (A : Cᵒᵖ ⥤ F) : (∀ a, PreservesLimitsOfShape (K a)ᵒᵖ A) ↔
      ∀ a, PreservesColimitsOfShape (K a) A.rightOp :=
    forall_congr' (fun a => preservesLimitsOfShape_iff_rightOp (K a) A)
  exact ⟨fun G hG => (hR _).2 (h G.rightOp ((hQ G).1 hG)),
    restrict_op_isEquivalence (toModels (C := C) K) hQ hR h _ H⟩

end ModelsOp

/-! ## The case of `Ind_κ(C)` -/

section Ind

variable (κ : Cardinal.{u}) [Fact κ.IsRegular] (C : Type u) [SmallCategory C]
  (F : Type u₃) [Category.{u} F] [HasColimitsOfSize.{u, u} F]

/-- 4gynb9uTEE4-3791 (1:03:11) [prop] If `C` has the colimits of size `< κ`, `Ind_κ(C)` is the
envelope of `C` among the categories with small colimits, relative to the categories with colimits
of size `< κ`: the functors `Ind_κ(C) ⥤ F` commuting with small colimits are the functors `C ⥤ F`
commuting with the colimits of size `< κ`. (The regular cardinal `κ` bounds strictly the size of
the diagrams; the lecturer's `π` is any cardinal, with `κ = π⁺`.) -/
@[buffalo "4gynb9uTEE4-3791"]
theorem indCard_cocontinuous_universal
    (hC : ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasColimitsOfShape K C) :
    ∃ h, (restrict (toIndCard κ C)
      (fun G : IndCard κ C ⥤ F => PreservesColimitsOfSize.{u, u} G)
      (fun A => ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ →
        PreservesColimitsOfShape K A) h).IsEquivalence := by
  have := indCard_isCardinalLocallyPresentable κ C hC
  have key (A : C ⥤ F) : homIn (toIndCard κ C) A ↔ ∀ (K : Type u) [SmallCategory K],
      HasCardinalLT (Arrow K) κ → PreservesColimitsOfShape K A := by
    rw [homIn_lift_iff]
    simp only [preservesColimitsOfShape_iff_restrictedYoneda,
      elementsFiltered_iff_preservesLimits κ hC]
    exact ⟨fun h K _ hK Y => h Y K hK, fun h Y K _ hK => h K hK Y⟩
  exact restrict_congr (funext fun A => propext (key A))
    ⟨_, cocontinuous_restrict_isEquivalence (F := F) (toIndCard κ C)⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- 4gynb9uTEE4-17880 (4:58:00) [prop] If `C` has finite colimits, `Ind(C)` has small colimits
... -/
@[buffalo "4gynb9uTEE4-17880"]
theorem ind_hasColimits [HasFiniteColimits C] :
    HasColimitsOfSize.{u, u} (IndCard Cardinal.aleph0.{u} C) := by
  have := indCard_isCardinalLocallyPresentable Cardinal.aleph0.{u} C (fun K _ hK => by
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance)
  infer_instance

/-- ... and for `F` having small colimits, restriction to `C` identifies the functors
`Ind(C) ⥤ F` commuting with them with the right exact functors `C ⥤ F`. -/
@[buffalo "4gynb9uTEE4-17880"]
theorem ind_cocontinuous_universal [HasFiniteColimits C] :
    ∃ h, (restrict (toIndCard Cardinal.aleph0.{u} C)
      (fun G : IndCard Cardinal.aleph0.{u} C ⥤ F => PreservesColimitsOfSize.{u, u} G)
      (fun A => PreservesFiniteColimits A) h).IsEquivalence := by
  have h := indCard_cocontinuous_universal Cardinal.aleph0.{u} C F (fun K _ hK => by
    obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
    infer_instance)
  have e : (fun A : C ⥤ F => ∀ (K : Type u) [SmallCategory K],
      HasCardinalLT (Arrow K) Cardinal.aleph0.{u} → PreservesColimitsOfShape K A) =
      fun A => PreservesFiniteColimits A := by
    funext A
    refine propext ⟨fun h => ?_, fun _ K _ hK => ?_⟩
    · exact preservesFiniteColimits_of_preservesFiniteColimitsOfSize.{u} _ (fun J _ _ =>
        h J ((hasCardinalLT_arrow_aleph0_iff _).2 ⟨inferInstance⟩))
    · obtain ⟨_⟩ := (hasCardinalLT_arrow_aleph0_iff K).1 hK
      infer_instance
  exact restrict_congr e h

end Ind

/-! ## Representable functors -/

section Representable

variable {S : Type u₁} [Category.{u} S]

/-- If `S` has small colimits and a small strictly generating `C ⥤ S`, a functor `Sᵒᵖ ⥤ Set` is
representable if and only if it transforms the small colimits of `S` into limits. -/
theorem isRepresentable_iff_of_isDense {C : Type u} [SmallCategory C] (i : C ⥤ S) [i.IsDense]
    [HasColimitsOfSize.{u, u} S] (P : Sᵒᵖ ⥤ Type u) :
    P.IsRepresentable ↔ PreservesLimitsOfSize.{u, u} P := by
  constructor
  · intro _
    exact preservesLimits_of_natIso P.reprW
  · intro _
    have : PreservesColimitsOfSize.{u, u} P.rightOp := preservesColimitsOfSize_rightOp P
    have := isLeftAdjoint_of_cocontinuous i P.rightOp
    let adj := Adjunction.ofIsLeftAdjoint P.rightOp
    refine ⟨P.rightOp.rightAdjoint.obj (op PUnit), ⟨
      { homEquiv := fun {X} => (adj.homEquiv X (op PUnit)).symm.trans
          { toFun := fun g => g.unop PUnit.unit
            invFun := fun x => Quiver.Hom.op (↾fun _ => x)
            left_inv := fun g => rfl
            right_inv := fun x => rfl }
        homEquiv_comp := fun f g => ?_ }⟩⟩
    dsimp
    rw [adj.homEquiv_naturality_left_symm]
    rfl

/-- 4gynb9uTEE4-4186 (1:09:46) [prop] On a cocomplete accessible category `E`, a functor
`Eᵒᵖ ⥤ Set` is representable if and only if it sends colimits to limits. -/
@[buffalo "4gynb9uTEE4-4186"]
theorem isRepresentable_iff [IsAccessibleCategory.{u} S] [HasColimitsOfSize.{u, u} S]
    (P : Sᵒᵖ ⥤ Type u) : P.IsRepresentable ↔ PreservesLimitsOfSize.{u, u} P := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{u} S
  have := isDense_of_generator κ _ (smallPresentableι_generator κ S)
  exact isRepresentable_iff_of_isDense (smallPresentableι κ S) P

/-- 4gynb9uTEE4-1845 (0:30:45) [prop] If `T` is represented by a category `R = Sᵒᵖ` with small
limits having a small strictly cogenerating subcategory (`C ⥤ S` strictly generating), the
realizations
of `T` in sets, that is, the functors `R ⥤ Set` commuting with small limits, form a category
equivalent to `Rᵒᵖ = S`, by `X ↦ Hom(-, X)`. -/
@[buffalo "4gynb9uTEE4-1845"]
theorem yoneda_lift_isEquivalence {C : Type u} [SmallCategory C] (i : C ⥤ S) [i.IsDense]
    [HasColimitsOfSize.{u, u} S] :
    (ObjectProperty.lift (fun P : Sᵒᵖ ⥤ Type u => PreservesLimitsOfSize.{u, u} P) yoneda
      (fun X =>
        inferInstanceAs (PreservesLimitsOfSize.{u, u} (yoneda.obj X)))).IsEquivalence where
  essSurj := ⟨fun P => by
    have := (isRepresentable_iff_of_isDense i P.obj).2 P.property
    exact ⟨P.obj.reprX, ⟨ObjectProperty.isoMk _ P.obj.reprW⟩⟩⟩

end Representable

/-! ## The categories of models are the locally presentable ones -/

section Characterization

variable (S : Type u₁) [Category.{u} S]

theorem indCard_eq_models (κ : Cardinal.{u}) [Fact κ.IsRegular] (C : Type u) [SmallCategory C]
    (hC : ∀ (K : Type u) [SmallCategory K], HasCardinalLT (Arrow K) κ → HasColimitsOfShape K C) :
    elementsFiltered (C := C) κ = modelProperty (SmallCategoryCardinalLT.categoryFamily κ) := by
  ext P
  rw [elementsFiltered_iff_preservesLimits κ hC]
  constructor
  · exact fun h a => h _ a.hasCardinalLT
  · intro h K _ hK
    obtain ⟨a, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ K hK
    have : PreservesLimitsOfShape (SmallCategoryCardinalLT.categoryFamily κ a)ᵒᵖ P := h a
    exact preservesLimitsOfShape_of_equiv e.op P

/-- 4gynb9uTEE4-3986 (1:06:26) and 4gynb9uTEE4-15016 (4:10:16) [prop, partial] The categories
`S = T(Set)` attached to the theories defined by a small category `R₀ = Cᵒᵖ` with limits of small
types are exactly the accessible categories with small colimits. (By `modelsOp_universal`, `Sᵒᵖ`
is the envelope of `R₀` under small limits.) That the theories obtained by the
rules of the lectures, by transfinite recursion, are these theories is
`Buffalo.RelativeLimits.isDAlgebraic_limits_iff`
(`Buffalo/CategoryTheory/OppositeAlgebraic.lean`). -/
@[buffalo "4gynb9uTEE4-3986", buffalo "4gynb9uTEE4-15016"]
theorem isLocallyPresentable_iff_models :
    (IsAccessibleCategory.{u} S ∧ HasColimitsOfSize.{u, u} S) ↔
      ∃ (C : Type u) (_ : SmallCategory C) (α : Type u) (K : α → Type u)
        (_ : ∀ a, SmallCategory (K a)) (_ : ∀ a, HasColimitsOfShape (K a) C),
        Nonempty (S ≌ Models C K) := by
  constructor
  · rintro ⟨_, _⟩
    obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{u} S
    have hC (K : Type u) [SmallCategory K] (hK : HasCardinalLT (Arrow K) κ) :
        HasColimitsOfShape K (SmallPresentable κ S) := by
      have := isClosedUnderColimitsOfShape_isCardinalPresentable S (κ := κ) hK
      have : HasColimitsOfShape K (isCardinalPresentable S κ).FullSubcategory :=
        hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
          (isCardinalPresentable S κ).ι
      exact Adjunction.hasColimitsOfShape_of_equivalence
        (equivSmallModel (isCardinalPresentable S κ).FullSubcategory).inverse
    exact ⟨SmallPresentable κ S, inferInstance, _, SmallCategoryCardinalLT.categoryFamily κ,
      inferInstance, fun a => hC _ a.hasCardinalLT, ⟨(accessibleEquivIndCard κ S).trans
        (ObjectProperty.fullSubcategoryCongr (indCard_eq_models κ _ hC))⟩⟩
  · rintro ⟨C, _, α, K, _, _, ⟨e⟩⟩
    have : IsLocallyPresentable.{u} S := e.symm.isLocallyPresentable
    exact ⟨inferInstance, inferInstance⟩

end Characterization

end

end Buffalo.Topos.Envelope
