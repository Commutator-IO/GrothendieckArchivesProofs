/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PresentableBicolimits
public import Buffalo.CategoryTheory.EnvelopeTheorems
import Grothendieck.Attr

/-!
# Algebraic categories for small limits have a locally presentable opposite

`D` is the class of all small limits, with no colimits. The objects of `Cat_D` are the complete
categories and the 1-cells the continuous functors. This file shows that the categories obtained
from a small set by the rules of the lectures (`IsDAlgebraic`) are, up to equivalence, opposites of
locally presentable categories. The rules are, for the opposite categories, those of
`Buffalo.CategoryTheory.PresentableSteps` and `Buffalo.CategoryTheory.PresentableBicolimits`: the
category of presheaves, a localisation, an equalisation, an adjunction of arrows and the 2-limit
along right adjoints.

## Main results

* `opposite_isBicolimitD`: the opposite of the 2-limit is a 2-colimit in `Cat_D`;
* `IsStep.isLocallyPresentable_op`, `IsBicolimitD.isLocallyPresentable_op`: each rule keeps the
  property to have a locally presentable opposite;
* `IsDAlgebraic.isLocallyPresentable_op`: an algebraic category has a locally presentable opposite.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:12:56, 1:06:26, 2:00:40
* Kelly's book on enriched categories, ch. 6
-/

@[expose] public section

universe w v u u₁ u₂

open CategoryTheory Limits Opposite Functor
open Buffalo.Topos.Envelope Buffalo.Topos.Envelope.FunctorAccessible

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Passage to the opposite categories -/

section Op

theorem hasDLimits_limits_iff_op (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.limits.{w} C ↔ HasDLimits ShapeClass.colimits.{w} Cᵒᵖ :=
  (hasDLimits_limits_iff C).trans
    (hasColimitsOfSize_opposite_iff.symm.trans (hasDLimits_colimits_iff Cᵒᵖ).symm)

variable {R : Type u₁} [Category.{v} R] {M : Type u₂} [Category.{v} M] {C : Type u}
  [Category.{v} C]

theorem isDFunctor_op_iff (ψ : R ⥤ C) :
    IsDFunctor ShapeClass.limits.{w} ψ ↔ IsDFunctor ShapeClass.colimits.{w} ψ.op := by
  rw [isDFunctor_limits_iff, isDFunctor_colimits_iff]
  exact ⟨fun _ => preservesColimitsOfSize_op ψ, fun _ => preservesLimitsOfSize_of_op ψ⟩

theorem IsDFunctor.leftOp {r : M ⥤ Cᵒᵖ} (h : IsDFunctor ShapeClass.colimits.{w} r) :
    IsDFunctor ShapeClass.limits.{w} r.leftOp := by
  rw [isDFunctor_colimits_iff] at h
  rw [isDFunctor_limits_iff]
  exact preservesLimitsOfSize_leftOp r

theorem IsDFunctor.rightOp {r : Mᵒᵖ ⥤ C} (h : IsDFunctor ShapeClass.limits.{w} r) :
    IsDFunctor ShapeClass.colimits.{w} r.rightOp := by
  rw [isDFunctor_limits_iff] at h
  rw [isDFunctor_colimits_iff]
  exact preservesColimitsOfSize_rightOp r

theorem IsDFunctor.rightOp' {L : Rᵒᵖ ⥤ M} (h : IsDFunctor ShapeClass.colimits.{w} L) :
    IsDFunctor ShapeClass.limits.{w} L.rightOp := by
  rw [isDFunctor_colimits_iff] at h
  rw [isDFunctor_limits_iff]
  exact preservesLimitsOfSize_rightOp L

/-- A lift of `ψ.op` along `L` as a lift of `ψ` along `L.rightOp`. -/
def liftOp {L : Rᵒᵖ ⥤ M} {r : M ⥤ Cᵒᵖ} {ψ : R ⥤ C} (e : L ⋙ r ≅ ψ.op) :
    L.rightOp ⋙ r.leftOp ≅ ψ :=
  NatIso.ofComponents (fun x => (e.app (op x)).symm.unop)
    (fun f => Quiver.Hom.op_inj (e.inv.naturality f.op).symm)

/-- A transformation of functors on `R` as a transformation on `Rᵒᵖ`, in the other direction. -/
def transOp {L : Rᵒᵖ ⥤ M} {r r' : Mᵒᵖ ⥤ C} (σ : L.rightOp ⋙ r ⟶ L.rightOp ⋙ r') :
    L ⋙ r'.rightOp ⟶ L ⋙ r.rightOp where
  app x := (σ.app x.unop).op
  naturality _ _ f := congrArg Quiver.Hom.op (σ.naturality f.unop).symm

theorem whisker_injective_op {L : Rᵒᵖ ⥤ M} {r r' : Mᵒᵖ ⥤ C}
    (h : Function.Injective (fun τ : r'.rightOp ⟶ r.rightOp => whiskerLeft L τ)) :
    Function.Injective (fun τ : r ⟶ r' => whiskerLeft L.rightOp τ) := by
  intro τ τ' e
  have := h (a₁ := NatTrans.rightOp τ) (a₂ := NatTrans.rightOp τ') (by
    ext x
    exact congrArg (fun t => NatTrans.app t x.unop) e)
  ext x
  exact congrArg Quiver.Hom.unop (congrArg (fun t => NatTrans.app t x.unop) this)

theorem whisker_surjective_op {L : Rᵒᵖ ⥤ M} {r r' : Mᵒᵖ ⥤ C}
    (σ : L.rightOp ⋙ r ⟶ L.rightOp ⋙ r')
    (h : ∃ τ : r'.rightOp ⟶ r.rightOp, whiskerLeft L τ = transOp σ) :
    ∃ τ : r ⟶ r', whiskerLeft L.rightOp τ = σ := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨{ app := fun x => (τ.app x.unop).unop
            naturality := fun x y f => congrArg Quiver.Hom.unop (τ.naturality f.unop).symm }, ?_⟩
  ext x
  exact congrArg Quiver.Hom.unop (congrArg (fun t => NatTrans.app t (op x)) hτ)

theorem WhiskerBijective.rightOp {M : Type u} [Category.{v} M] {L : Rᵒᵖ ⥤ M}
    (h : WhiskerBijective ShapeClass.colimits.{w} L Cᵒᵖ) :
    WhiskerBijective ShapeClass.limits.{w} L.rightOp C := fun _ _ hr hr' =>
  ⟨whisker_injective_op (h _ _ hr'.rightOp hr.rightOp).1,
    fun σ => whisker_surjective_op σ ((h _ _ hr'.rightOp hr.rightOp).2 (transOp σ))⟩

end Op

/-! ## The rules on the opposite categories -/

section Rules

variable {R : Type u} [Category.{v} R] {M : Type u} [Category.{v} M] {κ : Type v}

theorem IsDLocalisation.rightOp {s : κ → Arrow R} {L : Rᵒᵖ ⥤ M}
    (h : IsDLocalisation ShapeClass.colimits.{v} (fun k => Arrow.mk (s k).hom.op) L) :
    IsDLocalisation ShapeClass.limits.{v} s L.rightOp where
  hasDLimits := (hasDLimits_limits_iff_op _).2 (by
    have := h.hasDLimits
    have := (hasDLimits_colimits_iff M).1 this
    exact (hasDLimits_colimits_iff _).2 inferInstance)
  isDFunctor := h.isDFunctor.rightOp'
  isIso_map k := by
    have : IsIso (L.map (s k).hom.op) := h.isIso_map k
    exact isIso_op (L.map (s k).hom.op)
  exists_lift C _ _ ψ hψ hs := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift Cᵒᵖ ψ.op ((isDFunctor_op_iff ψ).1 hψ) (fun k => by
      have := hs k
      exact isIso_op (ψ.map (s k).hom))
    exact ⟨r.leftOp, hr.leftOp, ⟨liftOp e⟩⟩
  bijective C _ _ := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    exact (h.bijective Cᵒᵖ).rightOp

theorem IsDEqualisation.rightOp {a b : κ → R} {f g : ∀ k, a k ⟶ b k} {L : Rᵒᵖ ⥤ M}
    (h : IsDEqualisation ShapeClass.colimits.{v} (fun k => (f k).op) (fun k => (g k).op) L) :
    IsDEqualisation ShapeClass.limits.{v} f g L.rightOp where
  hasDLimits := (hasDLimits_limits_iff_op _).2 (by
    have := h.hasDLimits
    have := (hasDLimits_colimits_iff M).1 this
    exact (hasDLimits_colimits_iff _).2 inferInstance)
  isDFunctor := h.isDFunctor.rightOp'
  map_eq k := congrArg Quiver.Hom.op (h.map_eq k)
  exists_lift C _ _ ψ hψ hs := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift Cᵒᵖ ψ.op ((isDFunctor_op_iff ψ).1 hψ)
      (fun k => congrArg Quiver.Hom.op (hs k))
    exact ⟨r.leftOp, hr.leftOp, ⟨liftOp e⟩⟩
  bijective C _ _ := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    exact (h.bijective Cᵒᵖ).rightOp

theorem IsArrowAdjunction.rightOp {a b : κ → R} {L : Rᵒᵖ ⥤ M}
    {γ : ∀ k, L.obj (op (b k)) ⟶ L.obj (op (a k))}
    (h : IsArrowAdjunction ShapeClass.colimits.{v} (fun k => op (b k)) (fun k => op (a k)) L γ) :
    IsArrowAdjunction ShapeClass.limits.{v} a b L.rightOp (fun k => (γ k).op) where
  hasDLimits := (hasDLimits_limits_iff_op _).2 (by
    have := h.hasDLimits
    have := (hasDLimits_colimits_iff M).1 this
    exact (hasDLimits_colimits_iff _).2 inferInstance)
  isDFunctor := h.isDFunctor.rightOp'
  exists_lift C _ _ ψ β hψ := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    obtain ⟨r, e, hr, he⟩ := h.exists_lift Cᵒᵖ ψ.op (fun k => (β k).op)
      ((isDFunctor_op_iff ψ).1 hψ)
    refine ⟨r.leftOp, liftOp e, hr.leftOp, fun k => Quiver.Hom.op_inj ?_⟩
    exact ((square_inv (e.app (op (b k))) (e.app (op (a k))) _ _).1 (he k).symm)
  injective C _ _ r r' hr hr' := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    exact whisker_injective_op (h.injective Cᵒᵖ _ _ hr'.rightOp hr.rightOp)
  surjective C _ _ r r' σ hr hr' hσ := by
    have := (hasDLimits_limits_iff_op C).1 inferInstance
    exact whisker_surjective_op σ (h.surjective Cᵒᵖ _ _ (transOp σ) hr'.rightOp hr.rightOp
      (fun k => congrArg Quiver.Hom.op (hσ k).symm))

end Rules

/-! ## The envelope -/

/-- The free category with small limits on a small category `I` is the opposite of the category of
the functors `I ⥤ Type v`, in the sense of `IsEnvelope`. -/
theorem coyonedaOp_isEnvelope (I : Type v) [SmallCategory I] :
    IsEnvelope ShapeClass.limits.{v} (coyonedaOp I) where
  hasDLimits := (hasDLimits_limits_iff _).2 inferInstance
  exists_lift C _ _ G := by
    have := (hasDLimits_limits_iff C).1 inferInstance
    have := coyonedaOp_universal (I := I) C
    let r := (restrictAll (coyonedaOp I) (fun G : _ ⥤ C =>
      PreservesLimitsOfSize.{v, v} G)).objPreimage G
    exact ⟨r.obj, (isDFunctor_limits_iff _).2 r.property,
      ⟨(restrictAll (coyonedaOp I) (fun G : _ ⥤ C =>
        PreservesLimitsOfSize.{v, v} G)).objObjPreimageIso G⟩⟩
  bijective C _ _ r r' hr hr' := by
    have := (hasDLimits_limits_iff C).1 inferInstance
    have := coyonedaOp_universal (I := I) C
    let E := restrictAll (coyonedaOp I) (fun G : _ ⥤ C => PreservesLimitsOfSize.{v, v} G)
    let x : ObjectProperty.FullSubcategory (fun G : _ ⥤ C => PreservesLimitsOfSize.{v, v} G) :=
      ⟨r, (isDFunctor_limits_iff _).1 hr⟩
    let y : ObjectProperty.FullSubcategory (fun G : _ ⥤ C => PreservesLimitsOfSize.{v, v} G) :=
      ⟨r', (isDFunctor_limits_iff _).1 hr'⟩
    constructor
    · intro τ τ' h
      exact congrArg (fun t => t.hom) (E.map_injective (X := x) (Y := y)
        (a₁ := ObjectProperty.homMk τ) (a₂ := ObjectProperty.homMk τ') h)
    · intro σ
      obtain ⟨τ, hτ⟩ := E.map_surjective (X := x) (Y := y) σ
      exact ⟨τ.hom, hτ⟩

/-! ## Uniqueness -/

section Unique

variable (D : ShapeClass.{w, w + 1}) {X X' : Type u} [Category.{v} X] [Category.{v} X']

/-- Two solutions of the same universal problem in `Cat_D` are equivalent. -/
theorem nonempty_equiv {A : Type u₁} [Category.{u₂} A] {F : A ⥤ X} {F' : A ⥤ X'}
    (hX : WhiskerBijective D F X) (hX' : WhiskerBijective D F' X') {r : X ⥤ X'} {r' : X' ⥤ X}
    (hr : IsDFunctor D r) (hr' : IsDFunctor D r') (e : F ⋙ r ≅ F') (e' : F' ⋙ r' ≅ F) :
    Nonempty (X ≌ X') := by
  obtain ⟨i⟩ := hX.nonempty_iso D (hr.comp D hr') (isDFunctor_id D X)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor F).symm)
  obtain ⟨i'⟩ := hX'.nonempty_iso D (hr'.comp D hr) (isDFunctor_id D X')
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor F').symm)
  exact ⟨CategoryTheory.Equivalence.mk r r' i.symm i'⟩

variable {D}

theorem IsEnvelope.nonempty_equiv {A : Type u₁} [Category.{u₂} A] {F : A ⥤ X} {F' : A ⥤ X'}
    (h : IsEnvelope D F) (h' : IsEnvelope D F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F'
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F
  exact RelativeLimits.nonempty_equiv D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsBicolimitD.nonempty_equiv {K : Type u₁} [Category.{u₂} K] {Ψ : K ⥤ Cat.{v, u}}
    {F : Grothendieck Ψ ⥤ X} {F' : Grothendieck Ψ ⥤ X'}
    (h : IsBicolimitD D Ψ X F) (h' : IsBicolimitD D Ψ X' F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isPseudoCocone
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isPseudoCocone
  exact RelativeLimits.nonempty_equiv D (h.bijective X) (h'.bijective X') hr hr' e e'

variable {R : Type u} [Category.{v} R] {κ : Type w}

theorem IsDLocalisation.nonempty_equiv {s : κ → Arrow R} {F : R ⥤ X} {F' : R ⥤ X'}
    (h : IsDLocalisation D s F) (h' : IsDLocalisation D s F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isDFunctor h'.isIso_map
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isDFunctor h.isIso_map
  exact RelativeLimits.nonempty_equiv D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsDEqualisation.nonempty_equiv {a b : κ → R} {f g : ∀ k, a k ⟶ b k} {F : R ⥤ X}
    {F' : R ⥤ X'} (h : IsDEqualisation D f g F) (h' : IsDEqualisation D f g F') :
    Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isDFunctor h'.map_eq
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isDFunctor h.map_eq
  exact RelativeLimits.nonempty_equiv D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsArrowAdjunction.nonempty_equiv {a b : κ → R} {F : R ⥤ X} {F' : R ⥤ X'}
    {γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)} {γ' : ∀ k, F'.obj (a k) ⟶ F'.obj (b k)}
    (h : IsArrowAdjunction D a b F γ) (h' : IsArrowAdjunction D a b F' γ') :
    Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, e, hr, he⟩ := h.exists_lift X' F' γ' h'.isDFunctor
  obtain ⟨r', e', hr', he'⟩ := h'.exists_lift X F γ h.isDFunctor
  obtain ⟨i⟩ := h.nonempty_iso D (hr.comp D hr') (isDFunctor_id D X)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor F).symm)
    (fun k => by simp [he', ← Functor.map_comp_assoc, he])
  obtain ⟨i'⟩ := h'.nonempty_iso D (hr'.comp D hr) (isDFunctor_id D X')
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor F').symm)
    (fun k => by simp [he, ← Functor.map_comp_assoc, he'])
  exact ⟨CategoryTheory.Equivalence.mk r r' i.symm i'⟩

end Unique

/-! ## 2-colimits -/

section Bicolimit

variable {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, v + 1})
  [∀ k, IsLocallyPresentable.{v} (Ψ.obj k)ᵒᵖ]
  [hΨ : ∀ {i j : K} (f : i ⟶ j), (Ψ.map f).toFunctor.op.IsLeftAdjoint]

instance opDiag_isLeftAdjoint {i j : K} (f : i ⟶ j) : ((opDiag Ψ).T f).IsLeftAdjoint := hΨ f

instance opDiag_isLocallyPresentable (i : K) : IsLocallyPresentable.{v} ((opDiag Ψ).S i) :=
  inferInstanceAs (IsLocallyPresentable.{v} (Ψ.obj i)ᵒᵖ)

instance opCoc_isLeftAdjoint (i : K) : ((opDiag Ψ).coc.G i).IsLeftAdjoint :=
  inferInstanceAs ((opDiag Ψ).inc i).IsLeftAdjoint

omit [∀ k, IsLocallyPresentable.{v} (Ψ.obj k)ᵒᵖ] hΨ in
variable {Ψ} in
theorem functorOp_isPseudoCoconeD {C : Type u} [Category.{v} C] (N : (opDiag Ψ).PsCocone C)
    [∀ i, (N.G i).IsLeftAdjoint] :
    IsPseudoCoconeD ShapeClass.limits.{v} Ψ N.functorOp := by
  constructor
  · intro x y f hf
    have : IsIso ((N.G y.base).map f.fiber.op ≫ (N.e f.base).hom.app (op x.fiber)) :=
      IsIso.comp_isIso' (have := isIso_op f.fiber; Functor.map_isIso (N.G y.base) f.fiber.op)
        ((N.e f.base).app (op x.fiber)).isIso_hom
    exact isIso_op _
  · intro k
    refine (IsDFunctor.rightOp' (isDFunctor_of_isLeftAdjoint (ψ := N.G k))).of_iso _ ?_
    exact NatIso.ofComponents (fun p => Iso.refl _) (fun h =>
      (Category.comp_id _).trans ((functorOp_map_vert N h).symm.trans (Category.id_comp _).symm))

/-- The opposite of the 2-limit along the right adjoints is a 2-colimit of the complete categories
`Ψ k`, if their opposites are locally presentable. -/
theorem opposite_isBicolimitD :
    IsBicolimitD ShapeClass.limits.{v} Ψ (opDiag Ψ).Limᵒᵖ (opDiag Ψ).coc.functorOp where
  hasDLimits := (hasDLimits_limits_iff _).2 inferInstance
  isPseudoCocone := functorOp_isPseudoCoconeD _
  exists_lift C _ _ G' hG' := by
    have := (hasDLimits_limits_iff C).1 inferInstance
    let N := psOfOp G' hG'.1
    have hN (i : K) : (N.G i).IsLeftAdjoint :=
      ((isDFunctor_op_iff _).1 (hG'.2 i)).isLeftAdjoint
    obtain ⟨r, _, ζ, hζ⟩ := (opDiag Ψ).exists_lift N
    refine ⟨r.leftOp, (isDFunctor_of_isLeftAdjoint (ψ := r)).leftOp, ⟨NatIso.ofComponents
      (fun x => ((ζ x.base).app (op x.fiber)).symm.unop) (fun {x y} a => ?_)⟩⟩
    refine naturality_of_cc_vert (F := (opDiag Ψ).coc.functorOp ⋙ r.leftOp)
      (fun x => ((ζ x.base).inv.app (op x.fiber)).unop) (fun {i j} f p => ?_)
      (fun {i p q} h => ?_) a
    · refine Quiver.Hom.op_inj ?_
      refine (congrArg (fun t => _ ≫ r.map (Quiver.Hom.unop t)) (functorOp_map_cc _ f p)).trans ?_
      exact (square_inv ((ζ j).app (op ((Ψ.map f).toFunctor.obj p))) ((ζ i).app (op p)) _ _).1
        (hζ f (op p)).symm
    · refine Quiver.Hom.op_inj ?_
      refine (congrArg (fun t => _ ≫ r.map (Quiver.Hom.unop t)) (functorOp_map_vert _ h)).trans ?_
      exact ((ζ i).inv.naturality h.op).symm
  bijective C _ _ r r' hr hr' := by
    have := (hasDLimits_limits_iff C).1 inferInstance
    have := hr.rightOp.isLeftAdjoint
    have := hr'.rightOp.isLeftAdjoint
    constructor
    · intro τ τ' h
      have h' : NatTrans.rightOp τ = NatTrans.rightOp τ' := Diag.hom_ext_of_inc (fun i p =>
        congrArg Quiver.Hom.op (congrArg (fun t => NatTrans.app t ⟨i, p.unop⟩) h))
      ext x
      exact congrArg Quiver.Hom.unop (congrArg (fun t => NatTrans.app t x.unop) h')
    · intro σ
      obtain ⟨τ, hτ⟩ := Diag.exists_hom_of_inc (d := opDiag Ψ) (r := r'.rightOp) (r' := r.rightOp)
        (fun i =>
          { app := fun p => (σ.app ⟨i, p.unop⟩).op
            naturality := fun p q h => by
              refine congrArg Quiver.Hom.op ?_
              refine Eq.trans ?_ ((σ.naturality (vert h.unop)).symm.trans ?_)
              · exact congrArg (fun t => _ ≫ r'.map t)
                  (functorOp_map_vert (opDiag Ψ).coc h.unop).symm
              · exact congrArg (fun t => r.map t ≫ _)
                  (functorOp_map_vert (opDiag Ψ).coc h.unop) })
        (fun {i j} f p => by
          refine congrArg Quiver.Hom.op ?_
          refine Eq.trans ?_ ((σ.naturality (cc f p.unop)).symm.trans ?_)
          · exact congrArg (fun t => _ ≫ r'.map t) (functorOp_map_cc (opDiag Ψ).coc f p.unop).symm
          · exact congrArg (fun t => r.map t ≫ _) (functorOp_map_cc (opDiag Ψ).coc f p.unop))
      refine ⟨{ app := fun x => (τ.app x.unop).unop
                naturality := fun x y f =>
                  congrArg Quiver.Hom.unop (τ.naturality f.unop).symm }, ?_⟩
      ext x
      exact congrArg Quiver.Hom.unop (congrArg (fun t => NatTrans.app t (op x.fiber)) (hτ x.base))

end Bicolimit

/-! ## Small colimits -/

/-- 4gynb9uTEE4-5320 (1:28:40) [th] The 2-colimit of a small diagram of cocomplete accessible
categories and cocontinuous functors, in the 2-category of the cocomplete categories, exists: it is
the opposite, for the arrows of the diagram, of the 2-limit along the right adjoints. It is
accessible. -/
@[buffalo "4gynb9uTEE4-5320"]
theorem exists_isBicolimitD_colimits {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, v + 1})
    (hK : ∀ k, IsAccessibleCategory.{v} (Ψ.obj k))
    (hK' : ∀ k, HasDLimits ShapeClass.colimits.{v} (Ψ.obj k))
    (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor ShapeClass.colimits.{v} (Ψ.map f).toFunctor) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X) (G : Grothendieck Ψ ⥤ X),
      IsBicolimitD ShapeClass.colimits.{v} Ψ X G ∧ IsAccessibleCategory.{v} X := by
  have (k : K) := (hasDLimits_colimits_iff (Ψ.obj k)).1 (hK' k)
  have (k : K) : IsLocallyPresentable.{v} (Ψ.obj k) := isLocallyPresentable_of
  have {i j : K} (f : i ⟶ j) : (Ψ.map f).toFunctor.IsLeftAdjoint := (hΨ f).isLeftAdjoint
  exact ⟨_, _, _, coc_functor_isBicolimitD Ψ, inferInstance⟩

/-- Every 2-colimit of a small diagram of cocomplete accessible categories and cocontinuous
functors, in the 2-category of the cocomplete categories, is accessible. -/
theorem IsBicolimitD.isAccessibleCategory {K : Type v} [SmallCategory K]
    {Ψ : K ⥤ Cat.{v, v + 1}} (hK : ∀ k, IsAccessibleCategory.{v} (Ψ.obj k))
    (hK' : ∀ k, HasDLimits ShapeClass.colimits.{v} (Ψ.obj k))
    (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor ShapeClass.colimits.{v} (Ψ.map f).toFunctor)
    {X : Type (v + 1)} [Category.{v} X] {G : Grothendieck Ψ ⥤ X}
    (h : IsBicolimitD ShapeClass.colimits.{v} Ψ X G) : IsAccessibleCategory.{v} X := by
  obtain ⟨Y, _, G', h', _⟩ := exists_isBicolimitD_colimits Ψ hK hK' hΨ
  obtain ⟨e⟩ := h'.nonempty_equiv h
  exact e.isAccessibleCategory

/-! ## Algebraic categories -/

section Algebraic

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R']

theorem isLocallyPresentable_op_of_equiv {M : Type u₁} [Category.{u₂} M]
    [IsLocallyPresentable.{v} M] (e : R ≌ Mᵒᵖ) : IsLocallyPresentable.{v} Rᵒᵖ :=
  ((opOpEquivalence M).symm.trans e.symm.op).isLocallyPresentable

/-- The localisations, equalisations and adjunctions of small families of arrows, in the 2-category
of the complete categories, keep the property to have a locally presentable opposite. -/
theorem IsStep.isLocallyPresentable_op [IsLocallyPresentable.{v} Rᵒᵖ] {F : R ⥤ R'}
    (h : IsStep ShapeClass.limits.{v} F) : IsLocallyPresentable.{v} R'ᵒᵖ := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · obtain ⟨e⟩ := h.nonempty_equiv (localisation_isDLocalisation _).rightOp
    exact isLocallyPresentable_op_of_equiv e
  · obtain ⟨e⟩ := h.nonempty_equiv
      (localisation_isDEqualisation (fun k => (f k).op) (fun k => (g k).op)).rightOp
    exact isLocallyPresentable_op_of_equiv e
  · obtain ⟨e⟩ := h.nonempty_equiv
      (freeArrows_isArrowAdjunction (a := fun k => op (b k)) (b := fun k => op (a k))).rightOp
    exact isLocallyPresentable_op_of_equiv e

/-- A 2-colimit, in the 2-category of the complete categories, of categories with a locally
presentable opposite has a locally presentable opposite. -/
theorem IsBicolimitD.isLocallyPresentable_op {K : Type v} [SmallCategory K]
    {Ψ : K ⥤ Cat.{v, v + 1}} (hK : ∀ k, IsLocallyPresentable.{v} (Ψ.obj k)ᵒᵖ)
    (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor ShapeClass.limits.{v} (Ψ.map f).toFunctor)
    {G : Grothendieck Ψ ⥤ R} (h : IsBicolimitD ShapeClass.limits.{v} Ψ R G) :
    IsLocallyPresentable.{v} Rᵒᵖ := by
  have {i j : K} (f : i ⟶ j) : (Ψ.map f).toFunctor.op.IsLeftAdjoint :=
    ((isDFunctor_op_iff _).1 (hΨ f)).isLeftAdjoint
  obtain ⟨e⟩ := h.nonempty_equiv (opposite_isBicolimitD Ψ)
  exact isLocallyPresentable_op_of_equiv e

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {I : Type v} {i : I → R} (s : BasicSequence ShapeClass.limits.{v} i)

/-- Every stage of a basic sequence, for small limits, has a locally presentable opposite. -/
theorem isLocallyPresentable_op_stage (j : s.J) : IsLocallyPresentable.{v} (s.Φ.obj j)ᵒᵖ := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    obtain ⟨e⟩ := s.isEnvelope.nonempty_equiv (coyonedaOp_isEnvelope (Discrete I))
    exact isLocallyPresentable_op_of_equiv e
  | succ j hj ih => exact (s.isStep j hj).isLocallyPresentable_op
  | isSuccLimit j hj ih =>
    exact IsBicolimitD.isLocallyPresentable_op (Ψ := (Set.principalSegIio j).monotone.functor ⋙ s.Φ)
      (fun k => ih k.val k.property) (fun f => s.isDFunctor _) (s.isBicolimit j hj)

include s in
theorem isLocallyPresentable_op : IsLocallyPresentable.{v} Rᵒᵖ :=
  have := s.isLocallyPresentable_op_stage ⊤
  s.equiv.op.isLocallyPresentable

end BasicSequence

/-- For `D` the small limits, an algebraic category (a category obtained from a small set by the
rules of the lectures, applied transfinitely) has a locally presentable opposite. -/
theorem IsDAlgebraic.isLocallyPresentable_op (h : IsDAlgebraic ShapeClass.limits.{v} R) :
    IsLocallyPresentable.{v} Rᵒᵖ := by
  obtain ⟨_, _, ⟨s⟩⟩ := h
  exact s.isLocallyPresentable_op

end Algebraic

end

end Buffalo.RelativeLimits
