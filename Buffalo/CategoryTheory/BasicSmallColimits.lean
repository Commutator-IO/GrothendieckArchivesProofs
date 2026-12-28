/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BasicSmallLimits
import Grothendieck.Attr

/-!
# The basic families for all small colimits

`D` is the class of all small colimits. The free constructions exist among the locally presentable
categories, without any hypothesis. Hence a small family of objects of `R` is basic if and only if
it satisfies condition (G) and `R` is locally presentable.

The envelopes and the presentations are deduced from those for small limits, by passage to the
opposite categories.

## Main results

* `goodClass_colimits`: the class of the locally presentable categories;
* `isDAlgebraic_colimits_iff`: the algebraic categories are the locally presentable ones;
* `isDBasic_colimits_iff`: the characterization of the basic families.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, Theorem 4.2
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe v u u₀ v₀

open CategoryTheory Limits Functor Opposite

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## From small limits to small colimits -/

section Transfer

theorem hasDLimits_colimits_iff_op (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.colimits.{v} C ↔ HasDLimits ShapeClass.limits.{v} Cᵒᵖ :=
  (hasDLimits_colimits_iff C).trans
    (hasLimitsOfSize_opposite_iff.symm.trans (hasDLimits_limits_iff Cᵒᵖ).symm)

theorem IsDFunctor.op' {R : Type u} [Category.{v} R] {C : Type u} [Category.{v} C] {r : R ⥤ C}
    (h : IsDFunctor ShapeClass.colimits.{v} r) : IsDFunctor ShapeClass.limits.{v} r.op := by
  rw [isDFunctor_colimits_iff] at h
  rw [isDFunctor_limits_iff]
  exact preservesLimitsOfSize_op r

theorem IsDFunctor.unop' {R : Type u} [Category.{v} R] {C : Type u} [Category.{v} C]
    {r : Rᵒᵖ ⥤ Cᵒᵖ} (h : IsDFunctor ShapeClass.limits.{v} r) :
    IsDFunctor ShapeClass.colimits.{v} r.unop := by
  rw [isDFunctor_limits_iff] at h
  rw [isDFunctor_colimits_iff]
  exact preservesColimitsOfSize_unop r

variable {A : Type u₀} [Category.{v₀} A] {R : Type u} [Category.{v} R] {j : A ⥤ Rᵒᵖ}
  {C : Type u} [Category.{v} C]

/-- A lift of `G.rightOp` along `j` as a lift of `G` along `j.leftOp`. -/
def liftUnop {r : Rᵒᵖ ⥤ Cᵒᵖ} {G : Aᵒᵖ ⥤ C} (e : j ⋙ r ≅ G.rightOp) :
    j.leftOp ⋙ r.unop ≅ G :=
  NatIso.ofComponents (fun x => (e.app x.unop).symm.unop)
    (fun f => Quiver.Hom.op_inj (e.inv.naturality f.unop).symm)

theorem WhiskerBijective.leftOp (h : WhiskerBijective ShapeClass.limits.{v} j Cᵒᵖ) :
    WhiskerBijective ShapeClass.colimits.{v} j.leftOp C := by
  intro r r' hr hr'
  constructor
  · intro τ τ' e
    have := (h _ _ hr'.op' hr.op').1 (a₁ := NatTrans.op τ) (a₂ := NatTrans.op τ') (by
      ext x
      exact congrArg (fun t : j.leftOp ⋙ r ⟶ j.leftOp ⋙ r' => t.app (op x)) e)
    ext x
    exact congrArg (fun t => (NatTrans.app t (op x)).unop) this
  · intro σ
    obtain ⟨τ, hτ⟩ := (h _ _ hr'.op' hr.op').2
      { app := fun x => (σ.app (op x)).op
        naturality := fun _ _ f => congrArg Quiver.Hom.op (σ.naturality f.op).symm }
    refine ⟨NatTrans.unop τ, ?_⟩
    ext x
    exact congrArg (fun t => (NatTrans.app t x.unop).unop) hτ

/-- An envelope for small limits gives an envelope for small colimits. -/
theorem IsEnvelope.leftOp (h : IsEnvelope ShapeClass.limits.{v} j) :
    IsEnvelope ShapeClass.colimits.{v} j.leftOp where
  hasDLimits := (hasDLimits_colimits_iff_op R).2 h.hasDLimits
  exists_lift C _ _ G := by
    have := (hasDLimits_colimits_iff_op C).1 inferInstance
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift Cᵒᵖ G.rightOp
    exact ⟨r.unop, hr.unop', ⟨liftUnop e⟩⟩
  bijective C _ _ := by
    have := (hasDLimits_colimits_iff_op C).1 inferInstance
    exact (h.bijective Cᵒᵖ).leftOp

/-- The axioms on `Aᵒᵖ` opposite to those of `S`: cocones in place of cones. -/
@[simps! L M]
def Axioms.opCocones {A : Type u₀} [Category.{v₀} A]
    (S : Axioms.{v, v + 1, v, v₀, u₀} ShapeClass.limits.{v} A) :
    Axioms.{v, v + 1, v, v₀, u₀} ShapeClass.colimits.{v} Aᵒᵖ where
  L := PEmpty
  shapeL l := l.elim
  diagL l := l.elim
  cone l := l.elim
  M := S.L
  shapeM l := ⟨(ShapeClass.limits.{v}.limShape (S.shapeL l))ᵒᵖ, inferInstance⟩
  diagM l := (S.diagL l).op
  cocone l := (S.cone l).op

theorem Axioms.isModel_opCocones_iff (S : Axioms.{v, v + 1, v, v₀, u₀} ShapeClass.limits.{v} A)
    (G : Aᵒᵖ ⥤ C) : S.opCocones.IsModel G ↔ S.IsModel G.rightOp := by
  constructor
  · intro h
    refine ⟨fun l => ⟨?_⟩, fun m => PEmpty.elim (S.shapeM m)⟩
    exact isLimitConeRightOpOfCocone ((S.diagL l).op ⋙ G) (h.2 l).some
  · intro h
    refine ⟨fun l => l.elim, fun l => ⟨?_⟩⟩
    exact isColimitOfConeRightOpOfCocone ((S.diagL l).op ⋙ G) (h.1 l).some

/-- A presentation for small limits gives a presentation for small colimits. -/
theorem IsPresentedBy.leftOp {S : Axioms.{v, v + 1, v, v₀, u₀} ShapeClass.limits.{v} A}
    (h : IsPresentedBy S j) : IsPresentedBy S.opCocones j.leftOp where
  hasDLimits := (hasDLimits_colimits_iff_op R).2 h.hasDLimits
  isModel := (S.isModel_opCocones_iff _).2 h.isModel
  exists_lift C _ _ G hG := by
    have := (hasDLimits_colimits_iff_op C).1 inferInstance
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift Cᵒᵖ G.rightOp ((S.isModel_opCocones_iff G).1 hG)
    exact ⟨r.unop, hr.unop', ⟨liftUnop e⟩⟩
  bijective C _ _ := by
    have := (hasDLimits_colimits_iff_op C).1 inferInstance
    exact (h.bijective Cᵒᵖ).leftOp

/-- An envelope can be composed with an equivalence. -/
theorem IsEnvelope.precomp {D : ShapeClass.{v, v + 1}} {B : Type u₀} [Category.{v₀} B] {j : A ⥤ R}
    (h : IsEnvelope D j) (e : B ≌ A) : IsEnvelope D (e.functor ⋙ j) where
  hasDLimits := h.hasDLimits
  exists_lift C _ _ G := by
    obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift C (e.inverse ⋙ G)
    exact ⟨r, hr, ⟨isoWhiskerLeft e.functor i ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight e.unitIso.symm G ≪≫ leftUnitor G⟩⟩
  bijective C _ _ r r' hr hr' := by
    let W := (whiskeringLeft B A C).obj e.functor
    have h₂ : Function.Bijective (fun τ : j ⋙ r ⟶ j ⋙ r' => whiskerLeft e.functor τ) :=
      ⟨W.map_injective (X := j ⋙ r) (Y := j ⋙ r'), W.map_surjective (X := j ⋙ r) (Y := j ⋙ r')⟩
    exact h₂.comp (h.bijective C r r' hr hr')

end Transfer

/-! ## The rules for small colimits -/

/-- For small colimits, the free constructions exist among the locally presentable categories. -/
theorem hasRules_colimits : HasRules.{v, v + 1, v, v + 1} ShapeClass.colimits.{v}
    (fun R _ => IsLocallyPresentable.{v} R) where
  envelope I := ⟨_, _, _, inferInstanceAs (IsLocallyPresentable.{v} (Discrete I ⥤ Type v)),
    ((coyonedaOp_isEnvelope (Discrete I)).leftOp).precomp (Discrete.opposite I).symm⟩
  arrowAdjunction _ _ _ a b _ := ⟨_, _, _, _, inferInstance, freeArrows_isArrowAdjunction a b⟩
  equalisation _ _ _ _ _ f g _ := ⟨_, _, _, inferInstance, localisation_isDEqualisation f g⟩
  localisation _ _ _ _ _ := ⟨_, _, _, inferInstance, localisation_isDLocalisation _⟩

/-- For small colimits, the locally presentable categories contain the envelopes of the small sets
and are stable under the steps and the 2-colimits of small well-ordered chains. -/
theorem goodClass_colimits : GoodClass ShapeClass.colimits.{v}
    (fun R _ => IsLocallyPresentable.{v} R) where
  rules := hasRules_colimits
  chain K _ _ _ _ Ψ _ hΨ hΨ' := by
    have (k l : K) (f : k ⟶ l) : (Ψ.map f).toFunctor.IsLeftAdjoint := (hΨ' f).isLeftAdjoint
    exact ⟨_, _, _, coc_functor_isBicolimitD Ψ, inferInstance⟩
  of_equiv e _ := e.isLocallyPresentable

section Algebraic

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R']

/-- The localisations, equalisations and adjunctions of small families of arrows, in the 2-category
of the cocomplete categories, keep the property to be locally presentable. -/
theorem IsStep.isLocallyPresentable [IsLocallyPresentable.{v} R] {F : R ⥤ R'}
    (h : IsStep ShapeClass.colimits.{v} F) : IsLocallyPresentable.{v} R' := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · obtain ⟨e⟩ := (localisation_isDLocalisation _).nonempty_equiv h
    exact e.isLocallyPresentable
  · obtain ⟨e⟩ := (localisation_isDEqualisation f g).nonempty_equiv h
    exact e.isLocallyPresentable
  · obtain ⟨e⟩ := (freeArrows_isArrowAdjunction a b).nonempty_equiv h
    exact e.isLocallyPresentable

/-- A 2-colimit, in the 2-category of the cocomplete categories, of locally presentable categories
is locally presentable. -/
theorem IsBicolimitD.isLocallyPresentable {K : Type v} [SmallCategory K]
    {Ψ : K ⥤ Cat.{v, v + 1}} (hK : ∀ k, IsLocallyPresentable.{v} (Ψ.obj k))
    (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor ShapeClass.colimits.{v} (Ψ.map f).toFunctor)
    {G : Grothendieck Ψ ⥤ R} (h : IsBicolimitD ShapeClass.colimits.{v} Ψ R G) :
    IsLocallyPresentable.{v} R := by
  have {i j : K} (f : i ⟶ j) : (Ψ.map f).toFunctor.IsLeftAdjoint := (hΨ f).isLeftAdjoint
  obtain ⟨e⟩ := (coc_functor_isBicolimitD Ψ).nonempty_equiv h
  exact e.isLocallyPresentable

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {I : Type v} {i : I → R} (s : BasicSequence ShapeClass.colimits.{v} i)

/-- Every stage of a basic sequence, for small colimits, is locally presentable. -/
theorem isLocallyPresentable_stage (j : s.J) : IsLocallyPresentable.{v} (s.Φ.obj j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    obtain ⟨X, _, b, _, hb⟩ := hasRules_colimits.{v}.envelope I
    obtain ⟨e⟩ := hb.nonempty_equiv s.isEnvelope
    exact e.isLocallyPresentable
  | succ j hj ih => exact (s.isStep j hj).isLocallyPresentable
  | isSuccLimit j hj ih =>
    exact IsBicolimitD.isLocallyPresentable (Ψ := (Set.principalSegIio j).monotone.functor ⋙ s.Φ)
      (fun k => ih k.val k.property) (fun f => s.isDFunctor _) (s.isBicolimit j hj)

include s in
/-- A category with a basic sequence, for small colimits, is locally presentable. -/
theorem isLocallyPresentable : IsLocallyPresentable.{v} R :=
  have := s.isLocallyPresentable_stage ⊤
  s.equiv.isLocallyPresentable

end BasicSequence

end Algebraic

/-- For small colimits, a category is algebraic if and only if it is locally presentable. -/
theorem isDAlgebraic_colimits_iff (R : Type (v + 1)) [Category.{v} R] :
    IsDAlgebraic ShapeClass.colimits.{v} R ↔ IsLocallyPresentable.{v} R := by
  constructor
  · rintro ⟨I, i, ⟨s⟩⟩
    exact s.isLocallyPresentable
  · intro h
    have := (opOpEquivalence R).symm.isLocallyPresentable
    obtain ⟨π, A, _, j, _, _, h⟩ := exists_isRelativeEnvelope Rᵒᵖ
    exact ⟨_, _, ((h.isPresentedBy π).leftOp).isDBasic _ hasRules_colimits⟩

/-- 4gynb9uTEE4-7434 (2:03:54) [q, partial] For all small colimits, without hypothesis (H): a small
family `i : I → R` is basic if and only if it satisfies condition (G) and `R` is locally
presentable. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem isDBasic_colimits_iff {R : Type (v + 1)} [Category.{v} R] {I : Type v} (i : I → R) :
    IsDBasic ShapeClass.colimits.{v} i ↔
      ConditionG ShapeClass.colimits.{v} i ∧ IsLocallyPresentable.{v} R := by
  rw [goodClass_colimits.isDBasic_iff, isDAlgebraic_colimits_iff]

end

end Buffalo.RelativeLimits
