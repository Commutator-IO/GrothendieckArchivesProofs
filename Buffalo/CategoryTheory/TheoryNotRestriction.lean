/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TwoColimitsExistence
public import Buffalo.CategoryTheory.ProblemThree
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Grothendieck.Attr

/-!
# A theory for all the small limits which does not come from the finite limits

Let `D₀` be a class of finite limits, for instance the finite products. A theory for the categories
with `D₀`-limits, represented by `R`, defines by restriction a theory for the categories with small
limits, represented by the envelope of `R` (`IsRelativeEnvelope D₀ limits`). There is no inverse
operation: we give a theory for the small limits which is not obtained in this way from any `R`. It
is represented by the ordered set `[0, ∞]`, with an arrow `x ⟶ y` for `y ≤ x`, so that the limits
are the suprema. The lecture asserts the fact; the example and the proof are ours.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:46:53
-/

@[expose] public section

universe w t t₀ v u v₀ u₀

open CategoryTheory Limits Functor ENNReal

namespace Buffalo.RelativeLimits

noncomputable section

/-- An envelope `j : A ⥤ R` relative to `D₀` satisfies condition (G), for all the objects of `A`. -/
theorem IsRelativeEnvelope.forall_of_closed {D₀ : ShapeClass.{w, t₀}} {D : ShapeClass.{w, t}}
    {A : Type u₀} [Category.{v₀} A] {R : Type u} [Category.{v} R] {j : A ⥤ R}
    (hj : IsRelativeEnvelope D₀ D j) (P : ObjectProperty R) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ a, P (j.obj a)) (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) (X : R) : P X := by
  have := hj.hasDLimits
  have hι := isDFunctor_ι D P hlim hcolim
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hl : IsDFunctor D₀ (P.lift j hP) :=
    isDFunctor_of_comp_ι D₀ (hj.isDFunctor.of_iso D₀ (P.liftCompιIso j hP).symm)
  obtain ⟨r, hr, ⟨e'⟩⟩ := hj.exists_lift P.FullSubcategory (P.lift j hP) hl
  obtain ⟨f⟩ := (hj.bijective _).nonempty_iso D (hr.comp D hι) (isDFunctor_id D _)
    (liftIso hP e')
  exact P.prop_of_iso (f.app X) (r.obj X).property

/-- The ordered set `[0, ∞]`, in a large universe, with an arrow `x ⟶ y` for `y ≤ x`. -/
structure HalfLine : Type (v + 1) where
  /-- The value. -/
  val : ℝ≥0∞

instance : Category.{v} HalfLine.{v} where
  Hom x y := ULift (PLift (y.val ≤ x.val))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨g.down.down.trans f.down.down⟩⟩

instance (x y : HalfLine.{v}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift (PLift _)))

theorem le_of_hom {x y : HalfLine.{v}} (f : x ⟶ y) : y.val ≤ x.val := f.down.down

/-- The limit cone of a diagram: the supremum. -/
def supCone {J : Type*} [Category* J] (F : J ⥤ HalfLine.{v}) : Cone F where
  pt := ⟨⨆ i, (F.obj i).val⟩
  π := { app := fun i => ⟨⟨le_iSup (fun i => (F.obj i).val) i⟩⟩
         naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- It is a limit cone. -/
def supConeIsLimit {J : Type*} [Category* J] (F : J ⥤ HalfLine.{v}) : IsLimit (supCone F) where
  lift s := ⟨⟨iSup_le fun i => le_of_hom (s.π.app i)⟩⟩
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

theorem val_eq_iSup {J : Type*} [Category* J] {F : J ⥤ HalfLine.{v}} {c : Cone F}
    (hc : IsLimit c) : c.pt.val = ⨆ i, (F.obj i).val :=
  le_antisymm (le_of_hom (hc.lift (supCone F))) (iSup_le fun i => le_of_hom (c.π.app i))

/-- The functor `r ↦ (j r < a)`. -/
def below {R : Type (v + 1)} [Category.{v} R] (j : R ⥤ HalfLine.{v}) (a : ℝ≥0∞) : R ⥤ Type v where
  obj r := ULift (PLift ((j.obj r).val < a))
  map f := TypeCat.ofHom fun h => ⟨⟨(le_of_hom (j.map f)).trans_lt h.down.down⟩⟩
  map_id _ := by ext; exact Subsingleton.elim _ _
  map_comp _ _ := by ext; exact Subsingleton.elim _ _

instance {R : Type (v + 1)} [Category.{v} R] (j : R ⥤ HalfLine.{v}) (a : ℝ≥0∞) (r : R) :
    Subsingleton ((below j a).obj r) :=
  inferInstanceAs (Subsingleton (ULift (PLift _)))

/-- It commutes with the finite limits with which `j` commutes. -/
theorem below_isDFunctor {D₀ : ShapeClass.{v, t₀}} [IsEmpty D₀.ColimIndex]
    (hD : ∀ i, Finite (D₀.limShape i)) {R : Type (v + 1)} [Category.{v} R] {j : R ⥤ HalfLine.{v}}
    (hj : IsDFunctor D₀ j) {a : ℝ≥0∞} (ha : 0 < a) : IsDFunctor D₀ (below j a) := by
  refine ⟨fun i => ⟨fun {F} => ⟨fun {c} hc => (Types.isLimit_iff _).2 fun s _ => ?_⟩⟩,
    fun i => isEmptyElim i⟩
  have := hD i
  have := hj.1 i
  have h : (j.obj c.pt).val < a := by
    refine (val_eq_iSup (isLimitOfPreserves j hc)).trans_lt ?_
    rcases isEmpty_or_nonempty (D₀.limShape i) with hi | hi
    · rwa [iSup_of_empty]
    · obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite
        (f := fun k => ((F ⋙ j).obj k).val)
      exact hk.symm.trans_lt (s k).down.down
  have hs (r : R) (x y : (below j a).obj r) : x = y := Subsingleton.elim x y
  exact ⟨⟨⟨h⟩⟩, fun k => hs (F.obj k) _ _, fun _ _ => hs c.pt _ _⟩

/-- The elements which are suprema of values of `j`. -/
def Dense {R : Type (v + 1)} [Category.{v} R] (j : R ⥤ HalfLine.{v}) :
    ObjectProperty HalfLine.{v} :=
  fun x => ∀ b < x.val, ∃ r, b < (j.obj r).val ∧ (j.obj r).val ≤ x.val

theorem dense_all {D₀ : ShapeClass.{v, t₀}} {R : Type (v + 1)} [Category.{v} R]
    {j : R ⥤ HalfLine.{v}} (hj : IsRelativeEnvelope D₀ ShapeClass.limits.{v} j)
    (x : HalfLine.{v}) : Dense j x := by
  have : (Dense j).IsClosedUnderIsomorphisms := ⟨fun {x y} e h b hb => by
    have he : x.val = y.val := le_antisymm (le_of_hom e.inv) (le_of_hom e.hom)
    rw [← he] at hb ⊢
    exact h b hb⟩
  refine hj.forall_of_closed (Dense j) (fun a b hb => ⟨a, hb, le_rfl⟩) (fun k => ⟨?_⟩)
    (fun k => k.elim) x
  rintro y ⟨p⟩ b hb
  have hy : y.val = ⨆ i, (p.diag.obj i).val := val_eq_iSup p.isLimit
  rw [hy] at hb ⊢
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 hb
  obtain ⟨r, h₁, h₂⟩ := p.prop_diag_obj i b hi
  exact ⟨r, h₁, h₂.trans (le_iSup (fun i => (p.diag.obj i).val) i)⟩

/-- 4gynb9uTEE4-2813 (0:46:53) [cex] There is no inverse to the restriction of the theories from the
categories with limits of a class `D₀` of finite categories to the categories with small limits: the
theory represented by `[0, ∞]`, whose limits are the suprema, is not the restriction of a theory
represented by a category `R` with `D₀`-limits. The example is ours. -/
@[buffalo "4gynb9uTEE4-2813"]
theorem halfLine_not_isRelativeEnvelope {D₀ : ShapeClass.{v, t₀}} [IsEmpty D₀.ColimIndex]
    (hD : ∀ i, Finite (D₀.limShape i)) {R : Type (v + 1)} [Category.{v} R]
    (j : R ⥤ HalfLine.{v}) : ¬ IsRelativeEnvelope D₀ ShapeClass.limits.{v} j := by
  intro hj
  obtain ⟨r₀, h₀, -⟩ := dense_all hj ⟨1⟩ 0 zero_lt_one
  let a := (j.obj r₀).val
  obtain ⟨H, hH, ⟨e⟩⟩ := hj.exists_lift (Type v) (below j a) (below_isDFunctor hD hj.isDFunctor h₀)
  let V := ULift.{v} {x : ℝ≥0∞ // x < a ∧ ∃ r, (j.obj r).val = x}
  let F : Discrete V ⥤ HalfLine.{v} := Discrete.functor fun x => ⟨x.down.val⟩
  have hF (x : Discrete V) : Nonempty (H.obj (F.obj x)) := by
    obtain ⟨h, r, hr⟩ := x.as.down.property
    have hx : j.obj r = F.obj x := congrArg HalfLine.mk hr
    rw [← hx]
    exact ⟨(e.app r).inv ⟨⟨hr.trans_lt h⟩⟩⟩
  have hsup : (supCone F).pt = j.obj r₀ := by
    refine congrArg HalfLine.mk (le_antisymm (iSup_le fun x => x.as.down.property.1.le) ?_)
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨c, hbc, hca⟩ := exists_between hb
    obtain ⟨r, h₁, h₂⟩ := dense_all hj ⟨c⟩ b hbc
    exact h₁.trans_le (le_iSup (fun x : Discrete V => (F.obj x).val)
      ⟨⟨(j.obj r).val, h₂.trans_lt hca, r, rfl⟩⟩)
  have := hH.1 ⟨Discrete V, inferInstance⟩
  have : PreservesLimitsOfShape (Discrete V) H := this
  have hl := isLimitOfPreserves H (supConeIsLimit F)
  let s (x : Discrete V) : H.obj (F.obj x) := (hF x).some
  obtain ⟨z, -⟩ := (Types.isLimit_iff _).1 ⟨hl⟩ s (by
    rintro ⟨x⟩ ⟨y⟩ f
    obtain rfl : x = y := Discrete.eq_of_hom f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ConcreteCategory.congr_hom ((F ⋙ H).map_id _) _)
  have z' : H.obj (j.obj r₀) := hsup ▸ z
  exact lt_irrefl _ ((e.app r₀).hom z').down.down

end

end Buffalo.RelativeLimits
