/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BasicOfConditionG
public import Buffalo.CategoryTheory.ChainsEveryClass
public import Buffalo.CategoryTheory.OppositePresentable
import Grothendieck.Attr

/-!
# The basic categories over an arbitrary class `D` of limits and colimits

Let `D` be any class of limits and colimits with small shapes. We prove, without hypothesis (H):

* `isDAlgebraic_iff_hasSmallPresentation`: a category of `Cat_D` is algebraic if and only if it has
  a small presentation, that is, if it is the universal model of a small family of conditions on a
  small category;
* `isDBasic_iff`: `i : I → R` is basic if and only if it satisfies condition (G) and `R` is
  algebraic. This is Theorem 4.2 of the companion article, proved in
  `Buffalo/CategoryTheory/BasicOfConditionG.lean` for the classes of categories which are stable
  under the free constructions; the categories with a small presentation are such a class
  (`goodClass_hasSmallPresentation`).

Hypothesis (H) itself (`HypothesisH`) is not proved: it is about all the categories of `Cat_D`, and
here the free constructions are applied to the categories with a small presentation only. Problem
three asks when condition (G) alone suffices; this file does not say when `R` is algebraic.

## Universes

The shapes, the set `I` and the sets of arrows are in `Type w`, the objects of the categories of
`Cat_D` are in `Type (w + 1)`. In `isDBasic_iff`, the class `D` is indexed by a type of any
universe.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:23:03, and video
  `4gynb9uTEE4`, 2:03:54
* the companion article on problem three, `docs/problem-three/article.tex`, Theorem 4.2
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t t' u v u₀ v₀ ℓ

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## The good class -/

section Good

variable {D : ShapeClass.{w, w + 1}} {R R' : Type (w + 1)} [Category.{w} R] [Category.{w} R']

theorem HasSmallPresentation.of_equivalence (h : HasSmallPresentation D R) (e : R ≌ R') :
    HasSmallPresentation D R' := by
  obtain ⟨A, _, S, j, hL, hM, hj⟩ := h
  exact ⟨A, _, S, j ⋙ e.functor, hL, hM, hj.hasDLimits.of_equivalence e,
    hj.isModel.comp (isDFunctor_equivalence _),
    fun X _ _ => ((hj.isUniversalFor X).comp_equivalence e).exists_lift,
    fun X _ _ => ((hj.isUniversalFor X).comp_equivalence e).bijective⟩

variable (D) in
/-- **For every class `D`**, the categories with a small presentation contain the envelopes of the
small sets and are stable under the steps and the 2-colimits of small well-ordered chains. -/
theorem goodClass_hasSmallPresentation : GoodClass D (fun R _ => HasSmallPresentation D R) where
  rules := hasRules_hasSmallPresentation D
  chain _ _ _ _ _ Ψ _ hΨ hΨ' := exists_isBicolimitD_hasSmallPresentation Ψ hΨ hΨ'
  of_equiv e h := h.of_equivalence e

/-- The same axioms, indexed by small types. -/
def Axioms.shrink {A : Type u₀} [Category.{v₀} A] (S : Axioms.{w, w + 1, ℓ, v₀, u₀} D A)
    [Small.{w} S.L] [Small.{w} S.M] : Axioms.{w, w + 1, w, v₀, u₀} D A where
  L := Shrink.{w} S.L
  shapeL l := S.shapeL ((equivShrink _).symm l)
  diagL l := S.diagL ((equivShrink _).symm l)
  cone l := S.cone ((equivShrink _).symm l)
  M := Shrink.{w} S.M
  shapeM m := S.shapeM ((equivShrink _).symm m)
  diagM m := S.diagM ((equivShrink _).symm m)
  cocone m := S.cocone ((equivShrink _).symm m)

theorem Axioms.isModel_shrink_iff {A : Type u₀} [Category.{v₀} A]
    (S : Axioms.{w, w + 1, ℓ, v₀, u₀} D A) [Small.{w} S.L] [Small.{w} S.M] {C : Type u}
    [Category.{v} C] (G : A ⥤ C) : S.shrink.IsModel G ↔ S.IsModel G :=
  ⟨fun h => ⟨(equivShrink S.L).symm.surjective.forall.2 h.1,
    (equivShrink S.M).symm.surjective.forall.2 h.2⟩, fun h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩⟩

/-- A category with a small presentation is algebraic. -/
theorem HasSmallPresentation.isDAlgebraic (h : HasSmallPresentation D R) : IsDAlgebraic D R := by
  obtain ⟨a, b, P, hP, -⟩ := h.exists_isCore (κ := PEmpty) PEmpty.elim
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let e := equivSmallModel.{w} P.FullSubcategory
  let S := coreAxioms (D := D) a b e.functor
  have : Small.{w} S.L := small_coreAxioms_L hP.small _
  have : Small.{w} S.M := small_coreAxioms_M hP.small _
  have hS {X : Type (w + 1)} [Category.{w} X] (G : SmallModel.{w} P.FullSubcategory ⥤ X) :
      S.shrink.IsModel G ↔ IsDFunctor (D.subset a b) (e.functor ⋙ G) :=
    (S.isModel_shrink_iff G).trans
      (isModel_coreAxioms_iff (a := a) (b := b) (H := e.functor) G)
  have hj : IsPresentedBy S.shrink (e.inverse ⋙ P.ι) := by
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    refine ⟨h.hasDLimits, (hS _).2 (hP.isDFunctor_ι.of_iso _
      (isoWhiskerRight e.unitIso P.ι)), fun X _ _ G hG => ?_, fun X _ _ r r' hr hr' => ?_⟩
    · obtain ⟨r, hr, ⟨c⟩⟩ := hP.exists_lift X _ ((hS G).1 hG)
      exact ⟨r, hr, ⟨isoWhiskerLeft e.inverse c ≪≫ isoWhiskerRight e.counitIso G⟩⟩
    · let W := (whiskeringLeft (SmallModel.{w} P.FullSubcategory) _ X).obj e.inverse
      exact Function.Bijective.comp (g := fun τ : P.ι ⋙ r ⟶ P.ι ⋙ r' => whiskerLeft e.inverse τ)
        ⟨W.map_injective, W.map_surjective⟩ (hP.bijective X r r' hr hr')
  exact ⟨_, _, hj.isDBasic _ (hasRules_hasSmallPresentation D)⟩

/-- A step from a category with a small presentation gives a category with a small presentation. -/
theorem IsStep.hasSmallPresentation (hR : HasSmallPresentation D R) {F : R ⥤ R'}
    (h : IsStep D F) : HasSmallPresentation D R' := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · obtain ⟨X, _, F', hX, h'⟩ := hR.exists_isDLocalisation s
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e
  · obtain ⟨X, _, F', hX, h'⟩ := hR.exists_isDEqualisation f g
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e
  · obtain ⟨X, _, F', γ', hX, h'⟩ := hR.exists_isArrowAdjunction a b
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {I : Type w} {i : I → R} (s : BasicSequence D i)

/-- Every stage of a basic sequence has a small presentation. -/
theorem hasSmallPresentation_stage (j : s.J) : HasSmallPresentation D (s.Φ.obj j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    obtain ⟨X, _, b, hX, hb⟩ := exists_isEnvelope_hasSmallPresentation D I
    obtain ⟨e⟩ := hb.nonempty_equiv s.isEnvelope
    exact hX.of_equivalence e
  | succ j hj ih => exact (s.isStep j hj).hasSmallPresentation ih
  | isSuccLimit j hj ih =>
    obtain ⟨X, _, G, hG, hX⟩ := exists_isBicolimitD_hasSmallPresentation (D := D)
      ((Set.principalSegIio j).monotone.functor ⋙ s.Φ) (fun k => ih k.val k.property)
      fun f => s.isDFunctor _
    obtain ⟨e⟩ := hG.nonempty_equiv (s.isBicolimit j hj)
    exact hX.of_equivalence e

end BasicSequence

/-- PqCQM3Pcl6Q-33783 (9:23:03) [def] On this definition: **for every class `D`, a category is
algebraic if and only if it has a small presentation**: it is the universal model, in `Cat_D`, of a small family of
conditions on a small category. -/
@[buffalo "PqCQM3Pcl6Q-33783"]
theorem isDAlgebraic_iff_hasSmallPresentation :
    IsDAlgebraic D R ↔ HasSmallPresentation D R := by
  refine ⟨fun ⟨I, i, ⟨s⟩⟩ => ?_, fun h => h.isDAlgebraic⟩
  let _ := s.orderTop
  exact (s.hasSmallPresentation_stage ⊤).of_equivalence s.equiv

end Good

/-! ## Independence of the index of the class -/

section Change

/-- Two classes which give the same categories and the same functors. -/
structure SameLimits (D : ShapeClass.{w, t}) (D' : ShapeClass.{w, t'}) : Prop where
  hasDLimits (C : Type (w + 1)) [Category.{w} C] : HasDLimits D C → HasDLimits D' C
  hasDLimits' (C : Type (w + 1)) [Category.{w} C] : HasDLimits D' C → HasDLimits D C
  isDFunctor {C C' : Type (w + 1)} [Category.{w} C] [Category.{w} C'] {F : C ⥤ C'} :
    IsDFunctor D F → IsDFunctor D' F
  isDFunctor' {C C' : Type (w + 1)} [Category.{w} C] [Category.{w} C'] {F : C ⥤ C'} :
    IsDFunctor D' F → IsDFunctor D F

variable {D : ShapeClass.{w, t}} {D' : ShapeClass.{w, t'}}

theorem SameLimits.symm (h : SameLimits D D') : SameLimits D' D :=
  ⟨h.hasDLimits', h.hasDLimits, h.isDFunctor', h.isDFunctor⟩

variable (D) in
theorem sameLimits_normal : SameLimits D D.normal :=
  ⟨fun _ _ => hasDLimits_normal_iff.2, fun _ _ => hasDLimits_normal_iff.1,
    isDFunctor_normal_iff.2, isDFunctor_normal_iff.1⟩

variable {R R' : Type (w + 1)} [Category.{w} R] [Category.{w} R']

theorem IsEnvelope.change (hD : SameLimits D D') {A : Type u₀} [Category.{v₀} A] {j : A ⥤ R}
    (h : IsEnvelope D j) : IsEnvelope D' j where
  hasDLimits := hD.hasDLimits _ h.hasDLimits
  exists_lift C _ hC G := by
    have := hD.hasDLimits' C hC
    obtain ⟨r, hr, e⟩ := h.exists_lift C G
    exact ⟨r, hD.isDFunctor hr, e⟩
  bijective C _ hC r r' hr hr' :=
    have := hD.hasDLimits' C hC
    h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsStep.change (hD : SameLimits D D') {F : R ⥤ R'} (h : IsStep D F) : IsStep D' F := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · refine .inl ⟨κ, s, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor, h.isIso_map,
      fun C _ hC ψ hψ hs => ?_, fun C _ hC r r' hr hr' => ?_⟩
    · have := hD.hasDLimits' C hC
      obtain ⟨r, hr, e⟩ := h.exists_lift C ψ (hD.isDFunctor' hψ) hs
      exact ⟨r, hD.isDFunctor hr, e⟩
    · have := hD.hasDLimits' C hC
      exact h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
  · refine .inr (.inl ⟨κ, a, b, f, g, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor,
      h.map_eq, fun C _ hC ψ hψ hs => ?_, fun C _ hC r r' hr hr' => ?_⟩)
    · have := hD.hasDLimits' C hC
      obtain ⟨r, hr, e⟩ := h.exists_lift C ψ (hD.isDFunctor' hψ) hs
      exact ⟨r, hD.isDFunctor hr, e⟩
    · have := hD.hasDLimits' C hC
      exact h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
  · refine .inr (.inr ⟨κ, a, b, γ, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor,
      fun C _ hC ψ β hψ => ?_, fun C _ hC r r' hr hr' => ?_, fun C _ hC r r' σ hr hr' => ?_⟩)
    · have := hD.hasDLimits' C hC
      obtain ⟨r, e, hr, he⟩ := h.exists_lift C ψ β (hD.isDFunctor' hψ)
      exact ⟨r, e, hD.isDFunctor hr, he⟩
    · have := hD.hasDLimits' C hC
      exact h.injective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
    · have := hD.hasDLimits' C hC
      exact h.surjective C r r' σ (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsBicolimitD.change (hD : SameLimits D D') {K : Type u₀} [Category.{v₀} K]
    {Ψ : K ⥤ Cat.{w, w + 1}} {G : Grothendieck Ψ ⥤ R} (h : IsBicolimitD D Ψ R G) :
    IsBicolimitD D' Ψ R G where
  hasDLimits := hD.hasDLimits _ h.hasDLimits
  isPseudoCocone := ⟨h.isPseudoCocone.1, fun k => hD.isDFunctor (h.isPseudoCocone.2 k)⟩
  exists_lift C _ hC G' hG' := by
    have := hD.hasDLimits' C hC
    obtain ⟨r, hr, e⟩ := h.exists_lift C G' ⟨hG'.1, fun k => hD.isDFunctor' (hG'.2 k)⟩
    exact ⟨r, hD.isDFunctor hr, e⟩
  bijective C _ hC r r' hr hr' :=
    have := hD.hasDLimits' C hC
    h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsDBasic.change (hD : SameLimits D D') {I : Type w} {i : I → R} (h : IsDBasic D i) :
    IsDBasic D' i := by
  obtain ⟨s⟩ := h
  exact ⟨{ s with
    hasDLimits := fun j => hD.hasDLimits _ (s.hasDLimits j)
    isDFunctor := fun f => hD.isDFunctor (s.isDFunctor f)
    isEnvelope := s.isEnvelope.change hD
    isStep := fun j hj => (s.isStep j hj).change hD
    isBicolimit := fun j hj => (s.isBicolimit j hj).change hD }⟩

end Change

/-! ## The theorem -/

/-- 4gynb9uTEE4-7434 (2:03:54) [q, partial] **Theorem 4.2 of the companion article, for every class
`D` and without hypothesis (H)**: `i : I → R` is basic if and only if it satisfies condition (G) and
`R` is algebraic. (Problem three asks whether condition (G) alone suffices.) -/
@[buffalo "4gynb9uTEE4-7434"]
theorem isDBasic_iff {D : ShapeClass.{w, t}} {R : Type (w + 1)} [Category.{w} R] {I : Type w}
    (i : I → R) : IsDBasic D i ↔ ConditionG D i ∧ IsDAlgebraic D R := by
  have h := sameLimits_normal D
  have h₁ {I' : Type w} (i' : I' → R) : IsDBasic D i' ↔ IsDBasic D.normal i' :=
    ⟨fun H => H.change h, fun H => H.change h.symm⟩
  have h₂ : IsDAlgebraic D R ↔ IsDAlgebraic D.normal R :=
    exists_congr fun I' => exists_congr fun i' => h₁ i'
  rw [h₁, h₂, ← conditionG_normal_iff]
  exact (goodClass_hasSmallPresentation D.normal).isDBasic_iff i

end

end Buffalo.RelativeLimits
