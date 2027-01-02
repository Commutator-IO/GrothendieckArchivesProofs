/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157Derivateurs
public import Mathlib.CategoryTheory.Sums.Products
public import Mathlib.CategoryTheory.PEmpty
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.GuitartExact.Opposite
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Grothendieck.Attr

/-!
# Folder 157-1: the axioms Der 1, Der 3, Der 4 for `𝔻_ℳ`

Issue #414, step 4. `𝔻_ℳ = ofCategory M` (p. 35) satisfies **Der 1** (p. 36) for any `ℳ`
(`ofCategory_der1`), using `(I ⊔ J)° ≌ I° ⊔ J°` (`sumOpEquiv`) and Mathlib's
`Sum.functorEquiv`. It satisfies **Der 3 (g)** and **Der 4 (g)** when `ℳ` has small limits, and
**Der 3 (d)** and **Der 4 (d)** when `ℳ` has small colimits, so it is a *dérivateur à gauche*,
*à droite*, or a *dérivateur* (p. 37; `ofCategory_isLeftDerivator`, `ofCategory_isRightDerivator`,
`ofCategory_isDerivator`). The adjoints `f_*`, `f_!` are Mathlib's right and left Kan extensions
along `f°`. These hypotheses on `ℳ` are ours: pages 35–39 state the axioms, not which `ℳ`
satisfy them.

For Der 4, the squares `X_{/y} → X → Y`, `X_{/y} → e → Y` and `y\X → X → Y`, `y\X → e → Y` are
Guitart exact (`overCell_guitartExact`, `underCell_guitartExact`: the relevant comma categories
have a terminal or initial object). The mate of the square of inverse images is Mathlib's
`TwoSquare.ranBaseChange` (resp. `lanBaseChange`) of the opposite square, which is invertible for
Guitart exact squares with pointwise Kan extensions. Whether the mate is invertible does not
depend on the choice of adjoints (`isIso_mateEquiv_of_adj`, `isIso_mateEquiv_symm_of_adj`).

For a category with equivalences `(ℳ, Σ)`, `𝔻_{ℳ,Σ} = ofLocalization W` satisfies **Der 1** as
soon as `Σ` contains the identities (`ofLocalization_der1`), by Mathlib's localisation of a
product (`Functor.IsLocalization.prod`). It satisfies **Der 2** when `Σ` is saturated and every
`Σ_I` admits a calculus of left fractions (`ofLocalization_der2`); for a saturated `Σ` alone, a
morphism `Q f` with invertible fibres is invertible (`sigmaI_of_isIso_fibre`), but a general
morphism of `ℳ(I)Σ_I⁻¹` is a zigzag and we neither prove nor refute Der 2 in that generality.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Functor Opposite Limits

universe w' w u

namespace Prederivator

/-- `(I ⊔ J)° ≅ I° ⊔ J°`, the functor `I° ⊔ J° → (I ⊔ J)°`. -/
def sumOpFunctor (I J : Type u) [SmallCategory I] [SmallCategory J] :
    Iᵒᵖ ⊕ Jᵒᵖ ⥤ (I ⊕ J)ᵒᵖ :=
  (Sum.inl_ I J).op.sum' (Sum.inr_ I J).op

/-- Its inverse `(I ⊔ J)° → I° ⊔ J°`. -/
def sumOpInverse (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (I ⊕ J)ᵒᵖ ⥤ Iᵒᵖ ⊕ Jᵒᵖ :=
  ((Sum.inl_ Iᵒᵖ Jᵒᵖ).rightOp.sum' (Sum.inr_ Iᵒᵖ Jᵒᵖ).rightOp).leftOp

/-- `(I ⊔ J)° ≌ I° ⊔ J°`. -/
def sumOpEquiv (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (I ⊕ J)ᵒᵖ ≌ Iᵒᵖ ⊕ Jᵒᵖ :=
  CategoryTheory.Equivalence.mk (sumOpInverse I J) (sumOpFunctor I J)
    (NatIso.ofComponents (fun X => eqToIso (by rcases X with ⟨X | X⟩ <;> rfl)) (by
        rintro ⟨X⟩ ⟨Y⟩ f
        obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ X, f = g.op := ⟨f.unop, rfl⟩
        cases g
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (Functor.sumIsoExt (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
        exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
        exact (Category.comp_id _).trans (Category.id_comp _).symm)))

section OfCategory

variable (M : Type w) [Category.{w'} M]

/-- `𝔻_ℳ(∅)` is the final category. -/
theorem ofCategory_der1_empty :
    (Functor.star.{0} ((ofCategory M : Prederivator.{max u w', max u w w', u}).obj
      (Discrete PEmpty.{u + 1}))).IsEquivalence := by
  have : IsEmpty (Discrete PEmpty.{u + 1})ᵒᵖ := ⟨fun x => isEmptyElim x.unop⟩
  exact (CategoryTheory.Equivalence.mk (Functor.star.{0} ((Discrete PEmpty.{u + 1})ᵒᵖ ⥤ M))
    (fromPUnit (functorOfIsEmpty _ _))
    (NatIso.ofComponents (fun F => Functor.isEmptyExt _ _)
      (fun _ => by ext x; exact isEmptyElim x))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => Subsingleton.elim _ _))).isEquivalence_functor

/-- `𝔻_ℳ(I ⊔ J) → 𝔻_ℳ(I) × 𝔻_ℳ(J)` is an equivalence. -/
theorem ofCategory_der1_sum (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (Functor.prod' ((ofCategory M : Prederivator.{max u w', max u w w', u}).map (Sum.inl_ I J))
      ((ofCategory M).map (Sum.inr_ I J))).IsEquivalence := by
  have : (sumOpFunctor I J).IsEquivalence := (sumOpEquiv I J).isEquivalence_inverse
  have : ((whiskeringLeft _ _ M).obj (sumOpFunctor I J)).IsEquivalence := inferInstance
  have : (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).functor.IsEquivalence :=
    (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (F := (whiskeringLeft _ _ M).obj (sumOpFunctor I J) ⋙
      (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).functor)
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- `𝔻_ℳ` satisfies **Der 1** (p. 36). -/
@[montpellier "157-1, 36"]
theorem ofCategory_der1 : (ofCategory M : Prederivator.{max u w', max u w w', u}).Der1 :=
  ⟨fun I J _ _ => ofCategory_der1_sum M I J, ofCategory_der1_empty M⟩

/-- `𝔻_ℳ` satisfies **Der 3 (g)** (p. 37) when `ℳ` has small limits: `f*` has the right
adjoint `f_*`, the right Kan extension along `f°`. -/
@[montpellier "157-1, 37"]
theorem ofCategory_der3g [HasLimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der3g := fun f =>
  ⟨_, ⟨f.op.ranAdjunction M⟩⟩

/-- `𝔻_ℳ` satisfies **Der 3 (d)** (p. 37) when `ℳ` has small colimits: `f*` has the left
adjoint `f_!`, the left Kan extension along `f°`. -/
@[montpellier "157-1, 37"]
theorem ofCategory_der3d [HasColimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der3d := fun f =>
  ⟨_, ⟨f.op.lanAdjunction M⟩⟩

end OfCategory

/-! ## Der 4 for `𝔻_ℳ`: the comma squares are Guitart exact -/

section Comma

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) (y : Y)

/-- The square `X_{/y} → X → Y`, `X_{/y} → e → Y` is Guitart exact. -/
instance overCell_guitartExact : TwoSquare.GuitartExact (overCell f y) := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro x X₃ g
  refine isConnected_of_isInitial _ (x := TwoSquare.StructuredArrowRightwards.mk (overCell f y) g
    (CostructuredArrow.mk (Y := x) (S := f) (T := y) g) (𝟙 x)
    (eqToHom (Subsingleton.elim _ _)) (by simp [overCell])) ?_
  refine IsInitial.ofUniqueHom (fun O => StructuredArrow.homMk (CostructuredArrow.homMk
    (CostructuredArrow.homMk O.hom.left (by
      have := CostructuredArrow.w O.hom
      simpa [overCell] using this)) (Subsingleton.elim _ _)) (by
        ext
        simp)) ?_
  intro O φ
  ext
  have := congrArg CommaMorphism.left (StructuredArrow.w φ)
  simpa using this

/-- The square `y\X → X → Y`, `y\X → e → Y` is Guitart exact. -/
instance underCell_guitartExact : TwoSquare.GuitartExact (underCell f y) := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro X₂ x g
  refine isConnected_of_isTerminal _ (x := TwoSquare.StructuredArrowRightwards.mk (underCell f y)
    g (StructuredArrow.mk (Y := x) (S := y) (T := f) g) (eqToHom (Subsingleton.elim _ _)) (𝟙 x)
    (by simp [underCell])) ?_
  refine IsTerminal.ofUniqueHom (fun O => StructuredArrow.homMk (CostructuredArrow.homMk
    (StructuredArrow.homMk O.right.hom (by
      have := CostructuredArrow.w O.hom
      simpa [underCell] using this)) (by simp)) (by
        ext
        exact Subsingleton.elim _ _)) ?_
  intro O φ
  ext
  have := CostructuredArrow.w φ.right
  simpa using this

end Comma

section Mates
variable {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
  {G : A ⥤ C} {H : B ⥤ E} {L₁ : A ⥤ B} {R₁ R₁' : B ⥤ A} {L₂ : C ⥤ E} {R₂ R₂' : E ⥤ C}

/-- Whether the mate of a square is invertible does not depend on the choice of the right
adjoints. -/
theorem isIso_mateEquiv_of_adj (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁ ⊣ R₁') (adj₂ : L₂ ⊣ R₂)
    (adj₂' : L₂ ⊣ R₂') (α : TwoSquare G L₁ L₂ H) (h : IsIso (mateEquiv adj₁' adj₂' α)) :
    IsIso (mateEquiv adj₁ adj₂ α) := by
  have h₁ := conjugateEquiv_mateEquiv_vcomp adj₁ adj₁' adj₂ (𝟙 L₁) α
  have h₂ := mateEquiv_conjugateEquiv_vcomp adj₁' adj₂' adj₂ α (𝟙 L₂)
  have e₁ : α.whiskerLeft (𝟙 L₁) = α := by ext; simp
  have e₂ : α.whiskerRight (𝟙 L₂) = α := by ext; simp
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [h₁, h₂]
  dsimp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom]
  infer_instance

/-- Whether the inverse mate of a square is invertible does not depend on the choice of the left
adjoints. -/
theorem isIso_mateEquiv_symm_of_adj {L₁ L₁' : A ⥤ B} {R₁ : B ⥤ A} {L₂ L₂' : C ⥤ E}
    {R₂ : E ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁' ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₂' : L₂' ⊣ R₂)
    (β : TwoSquare R₁ H G R₂) (h : IsIso ((mateEquiv adj₁' adj₂').symm β)) :
    IsIso ((mateEquiv adj₁ adj₂).symm β) := by
  set α' := (mateEquiv adj₁' adj₂').symm β
  set γ₁ : L₁' ⟶ L₁ := (conjugateEquiv adj₁ adj₁').symm (𝟙 R₁)
  set γ₂ : L₂ ⟶ L₂' := (conjugateEquiv adj₂' adj₂).symm (𝟙 R₂)
  have e : mateEquiv adj₁ adj₂ ((α'.whiskerLeft γ₁).whiskerRight γ₂) = β := by
    rw [mateEquiv_conjugateEquiv_vcomp adj₁ adj₂' adj₂,
      conjugateEquiv_mateEquiv_vcomp adj₁ adj₁' adj₂']
    ext x
    simp only [comp_obj, mateEquiv_symm_apply, mateEquiv_apply, whiskerRight_comp,
      whiskerRight_twice, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
      Equiv.apply_symm_apply, TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app,
      NatTrans.id_app, CategoryTheory.Functor.map_id, NatTrans.comp_app, id_obj,
      rightUnitor_inv_app, whiskerLeft_app, associator_hom_app, associator_inv_app,
      whiskerRight_app, leftUnitor_inv_app, Functor.comp_map, rightUnitor_hom_app,
      leftUnitor_hom_app, Category.comp_id, Category.id_comp, Adjunction.unit_naturality_assoc,
      Adjunction.right_triangle_components_assoc, α', γ₁, γ₂]
    have := β.naturality (adj₁'.counit.app x)
    simp only [Functor.comp_map] at this
    erw [← this]
    rw [← G.map_comp_assoc, Adjunction.right_triangle_components, G.map_id, Category.id_comp]
    rfl
  rw [← e, Equiv.symm_apply_apply]
  dsimp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight]
  infer_instance

end Mates

section OfCategoryDer4

variable (M : Type w) [Category.{w'} M]

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) (y : Y)

/-- The square of inverse images of `𝔻_ℳ` for `X_{/y}`, written with Mathlib's whiskering. -/
def overSquareWhisker :
    TwoSquare ((whiskeringLeft _ _ M).obj (fromPUnit.{u} y).op) ((whiskeringLeft _ _ M).obj f.op)
      ((whiskeringLeft _ _ M).obj (Functor.star (CostructuredArrow f y)).op)
      ((whiskeringLeft _ _ M).obj (CostructuredArrow.proj f y).op) :=
  (whiskeringLeft _ _ M).map (TwoSquare.op (overCell.{u, u} f y))

/-- For `𝔻_ℳ`, `overSquare` is `overSquareWhisker`. -/
theorem ofCategory_overSquare :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).overSquare f y =
      overSquareWhisker M f y := by
  dsimp only [overSquare]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The mate of `overSquareWhisker` for the Kan extension adjunctions is Mathlib's base change
morphism `TwoSquare.ranBaseChange`. -/
theorem mateEquiv_overSquareWhisker [HasLimitsOfSize.{u, u} M] :
    mateEquiv (f.op.ranAdjunction M) ((Functor.star (CostructuredArrow f y)).op.ranAdjunction M)
      (overSquareWhisker M f y) = TwoSquare.ranBaseChange (TwoSquare.op (overCell f y)) := by
  ext F : 2
  apply (((Functor.star (CostructuredArrow f y)).op.ranAdjunction M).homEquiv _ _).symm.injective
  rw [TwoSquare.ranBaseChange_app, Equiv.symm_apply_apply, Adjunction.homEquiv_counit,
    mateEquiv_counit]
  ext x
  simp [ranAdjunction_counit, overSquareWhisker]

/-- The square of inverse images of `𝔻_ℳ` for `y\X`, written with Mathlib's whiskering. -/
def underSquareWhisker :
    TwoSquare ((whiskeringLeft _ _ M).obj f.op) ((whiskeringLeft _ _ M).obj (fromPUnit.{u} y).op)
      ((whiskeringLeft _ _ M).obj (StructuredArrow.proj y f).op)
      ((whiskeringLeft _ _ M).obj (Functor.star (StructuredArrow y f)).op) :=
  (whiskeringLeft _ _ M).map (TwoSquare.op (underCell.{u, u} f y))

/-- For `𝔻_ℳ`, `underSquare` is `underSquareWhisker`. -/
theorem ofCategory_underSquare :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).underSquare f y =
      underSquareWhisker M f y := by
  dsimp only [underSquare]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Dually, the inverse mate of `underSquareWhisker` is `TwoSquare.lanBaseChange`. -/
theorem mateEquiv_symm_underSquareWhisker [HasColimitsOfSize.{u, u} M] :
    (mateEquiv (f.op.lanAdjunction M)
      ((Functor.star (StructuredArrow y f)).op.lanAdjunction M)).symm
      (underSquareWhisker M f y) = TwoSquare.lanBaseChange (TwoSquare.op (underCell f y)) := by
  ext F : 2
  apply (((Functor.star (StructuredArrow y f)).op.lanAdjunction M).homEquiv _ _).injective
  rw [TwoSquare.lanBaseChange_app, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  erw [← unit_mateEquiv_symm (f.op.lanAdjunction M)
    ((Functor.star (StructuredArrow y f)).op.lanAdjunction M) (underSquareWhisker M f y) F]
  ext x
  simp [lanAdjunction_unit, underSquareWhisker]

/-- `𝔻_ℳ` satisfies **Der 4 (g)** (p. 39) when `ℳ` has small limits. -/
@[montpellier "157-1, 39"]
theorem ofCategory_der4g [HasLimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der4g := by
  intro X Y _ _ f y R adj R' adj'
  rw [ofCategory_overSquare]
  have : IsIso (mateEquiv (f.op.ranAdjunction M)
      ((Functor.star (CostructuredArrow f y)).op.ranAdjunction M) (overSquareWhisker M f y)) := by
    rw [mateEquiv_overSquareWhisker]
    infer_instance
  exact isIso_mateEquiv_of_adj adj (f.op.ranAdjunction M) adj'
    ((Functor.star (CostructuredArrow f y)).op.ranAdjunction M) _ this

/-- `𝔻_ℳ` satisfies **Der 4 (d)** (pp. 37, 39) when `ℳ` has small colimits. -/
@[montpellier "157-1, 37, 39"]
theorem ofCategory_der4d [HasColimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der4d := by
  intro X Y _ _ f y L adj L' adj'
  rw [ofCategory_underSquare]
  have : IsIso ((mateEquiv (f.op.lanAdjunction M)
      ((Functor.star (StructuredArrow y f)).op.lanAdjunction M)).symm
      (underSquareWhisker M f y)) := by
    rw [mateEquiv_symm_underSquareWhisker]
    infer_instance
  exact isIso_mateEquiv_symm_of_adj adj (f.op.lanAdjunction M) adj'
    ((Functor.star (StructuredArrow y f)).op.lanAdjunction M) _ this

/-- With small limits, `𝔻_ℳ` is a **dérivateur à gauche** (p. 37). -/
@[montpellier "157-1, 37"]
theorem ofCategory_isLeftDerivator [HasLimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).IsLeftDerivator :=
  ⟨ofCategory_der1 M, ofCategory_der2 M, ofCategory_der3g M, ofCategory_der4g M⟩

/-- With small colimits, `𝔻_ℳ` is a **dérivateur à droite** (p. 37). -/
@[montpellier "157-1, 37"]
theorem ofCategory_isRightDerivator [HasColimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).IsRightDerivator :=
  ⟨ofCategory_der1 M, ofCategory_der2 M, ofCategory_der3d M, ofCategory_der4d M⟩

/-- With small limits and colimits, `𝔻_ℳ` is a **dérivateur** (p. 37). -/
@[montpellier "157-1, 37"]
theorem ofCategory_isDerivator [HasLimitsOfSize.{u, u} M] [HasColimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).IsDerivator :=
  ⟨ofCategory_isLeftDerivator M, ofCategory_isRightDerivator M⟩

end OfCategoryDer4

/-! ## Der 1 for `𝔻_{ℳ,Σ}` -/

section OfLocalizationDer1

open Localization.Construction

variable {M : Type w} [Category.{w'} M] (W : MorphismProperty M)

/-- `Σ_I` contains the identities when `Σ` does. -/
instance sigmaI_containsIdentities [W.ContainsIdentities] (I : Type u) [SmallCategory I] :
    (sigmaI W I).ContainsIdentities :=
  ⟨fun _ _ => W.id_mem _⟩

/-- `ℳ(I ⊔ J) ≌ ℳ(I) × ℳ(J)`. -/
noncomputable def sumFunctorEquiv (I J : Type u) [SmallCategory I] [SmallCategory J] :
    ((I ⊕ J)ᵒᵖ ⥤ M) ≌ (Iᵒᵖ ⥤ M) × (Jᵒᵖ ⥤ M) :=
  (sumOpEquiv I J).congrLeft.trans (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M)

/-- `𝔻_{ℳ,Σ}(I ⊔ J) → 𝔻_{ℳ,Σ}(I) × 𝔻_{ℳ,Σ}(J)` is an equivalence when `Σ` contains the
identities: the localisation of a product is the product of the localisations. -/
theorem ofLocalization_der1_sum [W.ContainsIdentities] (I J : Type u) [SmallCategory I]
    [SmallCategory J] :
    (Functor.prod' (locMap W (Sum.inl_ I J)) (locMap W (Sum.inr_ I J))).IsEquivalence := by
  let E := sumFunctorEquiv (M := M) I J
  let L₂ := (sigmaI W I).Q.prod (sigmaI W J).Q
  have hF : ((sigmaI W I).prod (sigmaI W J)).IsInvertedBy (E.inverse ⋙ (sigmaI W (I ⊕ J)).Q) :=
    fun _ _ φ hφ => MorphismProperty.Q_inverts _ _ (by
      rintro ⟨k | k⟩
      · exact hφ.1 (op k)
      · exact hφ.2 (op k))
  let F' := Localization.lift _ hF L₂
  let G' := Functor.prod' (locMap W (Sum.inl_ I J)) (locMap W (Sum.inr_ I J))
  have he : (sigmaI W (I ⊕ J)).Q ⋙ G' = E.functor ⋙ L₂ := by
    change Functor.prod' ((sigmaI W (I ⊕ J)).Q ⋙ locMap W (Sum.inl_ I J))
      ((sigmaI W (I ⊕ J)).Q ⋙ locMap W (Sum.inr_ I J)) = _
    rw [locMap_fac, locMap_fac]
    rfl
  let e : (sigmaI W (I ⊕ J)).Q ⋙ G' ≅ E.functor ⋙ L₂ := eqToIso he
  have : Localization.Lifting (sigmaI W (I ⊕ J)).Q (sigmaI W (I ⊕ J)) (E.functor ⋙ L₂) G' :=
    ⟨e⟩
  exact CategoryTheory.Localization.isEquivalence (sigmaI W (I ⊕ J)).Q (sigmaI W (I ⊕ J)) L₂
    ((sigmaI W I).prod (sigmaI W J)) (E.functor ⋙ L₂) G' (E.inverse ⋙ (sigmaI W (I ⊕ J)).Q) F'
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft E.functor
        (Localization.Lifting.iso L₂ ((sigmaI W I).prod (sigmaI W J)) _ F') ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight E.unitIso.symm _ ≪≫
      Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫ isoWhiskerLeft E.inverse e ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _)

/-- `𝔻_{ℳ,Σ}(∅)` is the final category. -/
theorem ofLocalization_der1_empty :
    (Functor.star.{0} (sigmaI W (Discrete PEmpty.{u + 1})).Localization).IsEquivalence := by
  have hW : sigmaI W (Discrete PEmpty.{u + 1}) ≤ MorphismProperty.isomorphisms _ :=
    fun _ _ φ _ => by
      have : ∀ x, IsIso (φ.app x) := fun x => x.unop.as.elim
      exact NatIso.isIso_of_isIso_app φ
  have : (𝟭 _).IsLocalization (sigmaI W (Discrete PEmpty.{u + 1})) :=
    Functor.IsLocalization.for_id _ hW
  have : (sigmaI W (Discrete PEmpty.{u + 1})).Q.IsEquivalence :=
    Functor.isEquivalence_of_iso (F := (CategoryTheory.Localization.uniq (𝟭 _)
      (sigmaI W (Discrete PEmpty.{u + 1})).Q (sigmaI W (Discrete PEmpty.{u + 1}))).functor)
      ((Functor.leftUnitor _).symm ≪≫ CategoryTheory.Localization.compUniqFunctor _ _ _)
  have : ((sigmaI W (Discrete PEmpty.{u + 1})).Q ⋙ Functor.star.{0} _).IsEquivalence :=
    ofCategory_der1_empty.{w', w, u} M
  exact Functor.isEquivalence_of_comp_left (sigmaI W (Discrete PEmpty.{u + 1})).Q _

/-- `𝔻_{ℳ,Σ}` satisfies **Der 1** (p. 36) when `Σ` contains the identities. The page takes `Σ`
saturated (« supposant maintenant Σ saturé »), which implies this. -/
@[montpellier "157-1, 36"]
theorem ofLocalization_der1 [W.ContainsIdentities] :
    (ofLocalization (M := M) W : Prederivator.{_, _, u}).Der1 :=
  ⟨fun I J _ _ => ofLocalization_der1_sum W I J, ofLocalization_der1_empty W⟩

end OfLocalizationDer1

/-! ## Der 2 for `𝔻_{ℳ,Σ}` -/

section OfLocalizationDer2

open Localization.Construction

variable {M : Type w} [Category.{w'} M] (W : MorphismProperty M)

/-- Every object of a localized category comes from an object of the category. -/
theorem Q_obj_surjective {C : Type*} [Category* C] (W : MorphismProperty C) :
    Function.Surjective W.Q.obj :=
  fun X => ⟨(objEquiv W).symm X, objEquiv_apply_symm_apply W X⟩

/-- Evaluation at the point inverts `Σ_e`. -/
theorem evPt_inverts : (sigmaI W (Discrete PUnit.{u + 1})).IsInvertedBy
    ((evaluation _ M).obj (op ⟨⟨⟩⟩) ⋙ W.Q) :=
  fun _ _ _ hg => MorphismProperty.Q_inverts _ _ (hg _)

/-- Evaluation `ℳ(e)Σ_e⁻¹ → ℳΣ⁻¹` at the point. -/
noncomputable def evPt : (sigmaI W (Discrete PUnit.{u + 1})).Localization ⥤ W.Localization :=
  lift _ (evPt_inverts W)

/-- `evPt` on an object. -/
theorem evPt_obj_Q (F : (Discrete PUnit.{u + 1})ᵒᵖ ⥤ M) :
    (evPt W).obj ((sigmaI W (Discrete PUnit.{u + 1})).Q.obj F) =
      W.Q.obj (F.obj (op ⟨⟨⟩⟩)) :=
  Functor.congr_obj (fac _ (evPt_inverts W)) F

/-- `evPt` on the image of a morphism. -/
theorem evPt_map_Q {F G : (Discrete PUnit.{u + 1})ᵒᵖ ⥤ M} (g : F ⟶ G) :
    (evPt W).map ((sigmaI W (Discrete PUnit.{u + 1})).Q.map g) =
      conj (evPt_obj_Q W F) (evPt_obj_Q W G) (W.Q.map (g.app (op ⟨⟨⟩⟩))) :=
  Functor.congr_hom (fac _ (evPt_inverts W)) g

/-- If `Σ` is saturated and every fibre of `Q f` is invertible, then `f` is in `Σ_I`. -/
theorem sigmaI_of_isIso_fibre
    (hsat : ∀ ⦃X Y : M⦄ (g : X ⟶ Y), IsIso (W.Q.map g) → W g)
    {I : Type u} [SmallCategory I] {F G : Iᵒᵖ ⥤ M} (f : F ⟶ G)
    (h : ∀ i : I, IsIso ((locMap W (fromPUnit i)).map ((sigmaI W I).Q.map f))) :
    sigmaI W I f := by
  intro j
  have h₁ := h j.unop
  rw [locMap_map_Q, isIso_conj_iff] at h₁
  have h₂ : IsIso ((evPt W).map ((sigmaI W (Discrete PUnit.{u + 1})).Q.map
      (whiskerLeft (fromPUnit j.unop).op f))) :=
    ((evPt W).mapIso (@asIso _ _ _ _ _ h₁)).isIso_hom
  rw [evPt_map_Q, isIso_conj_iff] at h₂
  exact hsat _ h₂

/-- **Der 2** (p. 36) for `𝔻_{ℳ,Σ}` when `Σ` is saturated (p. 36) and every `Σ_I` admits a
calculus of left fractions. The second hypothesis is ours: it makes every morphism of
`ℳ(I)Σ_I⁻¹` a fraction `Q f ≫ (Q s)⁻¹`, and the fibres of `Q f` then control `f`. -/
@[montpellier "157-1, 36"]
theorem ofLocalization_der2
    (hsat : ∀ ⦃X Y : M⦄ (g : X ⟶ Y), IsIso (W.Q.map g) → W g)
    (hcalc : ∀ (I : Type u) [SmallCategory I], (sigmaI W I).HasLeftCalculusOfFractions) :
    (ofLocalization (M := M) W : Prederivator.{_, _, u}).Der2 := by
  intro I _ F G φ h
  have := hcalc I
  obtain ⟨F, rfl⟩ := Q_obj_surjective (sigmaI W I) F
  obtain ⟨G, rfl⟩ := Q_obj_surjective (sigmaI W I) G
  obtain ⟨ψ, rfl⟩ := CategoryTheory.Localization.exists_leftFraction (sigmaI W I).Q (sigmaI W I)
    (X := F) (Y := G) φ
  have hf : sigmaI W I ψ.f := by
    refine sigmaI_of_isIso_fibre W hsat ψ.f fun i => ?_
    rw [← MorphismProperty.LeftFraction.map_comp_map_s (hL := Localization.inverts _ _),
      Functor.map_comp]
    exact IsIso.comp_isIso' (h i) (Functor.map_isIso _ _)
  have : IsIso ((sigmaI W I).Q.map ψ.f) := MorphismProperty.Q_inverts _ _ hf
  change IsIso (C := (sigmaI W I).Localization)
    (ψ.map (sigmaI W I).Q (Localization.inverts _ _))
  dsimp only [MorphismProperty.LeftFraction.map]
  infer_instance

/-- **Der 2** for `𝔻_{ℳ,Σ}`, the dual case: `Σ` saturated and every `Σ_I` admitting a right
calculus of fractions. -/
@[montpellier "157-1, 36"]
theorem ofLocalization_der2_right
    (hsat : ∀ ⦃X Y : M⦄ (g : X ⟶ Y), IsIso (W.Q.map g) → W g)
    (hcalc : ∀ (I : Type u) [SmallCategory I], (sigmaI W I).HasRightCalculusOfFractions) :
    (ofLocalization (M := M) W : Prederivator.{_, _, u}).Der2 := by
  intro I _ F G φ h
  have := hcalc I
  obtain ⟨F, rfl⟩ := Q_obj_surjective (sigmaI W I) F
  obtain ⟨G, rfl⟩ := Q_obj_surjective (sigmaI W I) G
  obtain ⟨ψ, rfl⟩ := CategoryTheory.Localization.exists_rightFraction (sigmaI W I).Q
    (sigmaI W I) (X := F) (Y := G) φ
  have hf : sigmaI W I ψ.f := by
    refine sigmaI_of_isIso_fibre W hsat ψ.f fun i => ?_
    rw [← MorphismProperty.RightFraction.map_s_comp_map (hL := Localization.inverts _ _),
      Functor.map_comp]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (h i)
  have : IsIso ((sigmaI W I).Q.map ψ.f) := MorphismProperty.Q_inverts _ _ hf
  change IsIso (C := (sigmaI W I).Localization)
    (ψ.map (sigmaI W I).Q (Localization.inverts _ _))
  dsimp only [MorphismProperty.RightFraction.map]
  infer_instance

end OfLocalizationDer2

end Prederivator

end Grothendieck.Folder157
