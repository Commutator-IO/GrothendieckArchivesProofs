/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositePresentable
public import Buffalo.CategoryTheory.ProblemThreeUnconditional
public import Buffalo.CategoryTheory.ShortRefutations
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
import Grothendieck.Attr

/-!
# The category of sets is not algebraic for small limits

`D` is the class of all small limits. By `IsDAlgebraic.isLocallyPresentable_op` an algebraic
category has a locally presentable opposite, so that each of its objects is presentable in the
opposite category. In `Setᵒᵖ` the set with two elements is not presentable. So `Set` is not
algebraic, and the statements which were proved under this hypothesis are proved.

## Main results

* `OpenProblems.Buffalo.setIsNotAlgebraic`: `Set` is not algebraic, for small limits;
* `OpenProblems.Buffalo.problemThreeUnconditional_false`: problem three without hypothesis (H) has a
  negative answer, with `{2} → Set`;
* `OpenProblems.Buffalo.algebraicTheoriesAreRepresentable_false`: a representable theory is not
  always algebraic;
* `IsDAlgebraic.hasSmallCogenerating`: an algebraic category has a small strictly cogenerating
  family (every object is the limit of a small diagram of objects of the family);
* `hasSmallCogenerating_type`: `Set` has one too, the finite sets;
* `faithful_not_isDBasic`: restriction to `{2} → Set` is faithful, and `{2} → Set` is not basic.

The mathematical content of these negative results is that of the companion article on problem
three. The proof that an algebraic category has a locally presentable opposite is a different one:
it does not use sketches.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:12:56, 2:03:54, 3:43:00,
  3:44:08
* the companion article on problem three, `docs/problem-three/article.tex`, §7
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor

/-! ## The set with two elements is not presentable in the opposite of the category of sets -/

namespace Buffalo.ProblemThree

noncomputable section

/-- The chain of the tails `[α, κ)`, `α < κ`, in `Setᵒᵖ`, in any universe. -/
def tails (κ : Cardinal.{v}) : κ.ord.ToType ⥤ (Type v)ᵒᵖ where
  obj α := op {β // α ≤ β}
  map {α α'} h := (TypeCat.ofHom fun β : {β // α' ≤ β} =>
    (⟨β.val, (leOfHom h).trans β.property⟩ : {β // α ≤ β})).op
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isEmpty_cocone_tails (κ : Cardinal.{v}) [Fact κ.IsRegular] (s : Cocone (tails κ)) :
    IsEmpty s.pt.unop := by
  have := Cardinal.noMaxOrder (Fact.out : κ.IsRegular).aleph0_le
  have := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).pos.ne'
  refine ⟨fun y => ?_⟩
  let α₀ : κ.ord.ToType := Classical.arbitrary _
  let β₀ := (s.ι.app α₀).unop y
  obtain ⟨α₁, h₁⟩ := exists_gt β₀.val
  have hw := congrArg (fun m => m.unop y) (s.w (homOfLE (β₀.property.trans h₁.le)))
  have : ((s.ι.app α₁).unop y).val = β₀.val := congrArg Subtype.val hw
  exact absurd ((s.ι.app α₁).unop y).property (by rw [this]; exact not_le.2 h₁)

/-- The empty set, as a cocone in `Setᵒᵖ`. -/
def tailsCocone (κ : Cardinal.{v}) : Cocone (tails κ) where
  pt := op PEmpty
  ι := { app _ := (TypeCat.ofHom PEmpty.elim).op
         naturality _ _ _ := Quiver.Hom.unop_inj (by ext x; exact x.elim) }

/-- The tails have empty intersection. -/
def tailsCoconeIsColimit (κ : Cardinal.{v}) [Fact κ.IsRegular] : IsColimit (tailsCocone κ) where
  desc s := (TypeCat.ofHom fun y => (isEmpty_cocone_tails κ s).elim y).op
  fac s _ := Quiver.Hom.unop_inj (by ext y; exact (isEmpty_cocone_tails κ s).elim y)
  uniq s _ _ := Quiver.Hom.unop_inj (by ext y; exact (isEmpty_cocone_tails κ s).elim y)

/-- In `Setᵒᵖ`, in any universe, the set with two elements is not presentable. -/
theorem not_isPresentable_two : ¬ IsPresentable.{v} (op (ULift.{v} Bool)) := by
  rintro ⟨κ, _, _⟩
  have := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).pos.ne'
  let α₀ : κ.ord.ToType := Classical.arbitrary _
  let f₁ : op (ULift.{v} Bool) ⟶ (tails κ).obj α₀ := (TypeCat.ofHom fun _ => ⟨true⟩).op
  let f₂ : op (ULift.{v} Bool) ⟶ (tails κ).obj α₀ := (TypeCat.ofHom fun _ => ⟨false⟩).op
  obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ (tailsCoconeIsColimit κ)
    f₁ f₂ (Quiver.Hom.unop_inj (by ext x; exact x.elim))
  have := congrArg (fun m => m.unop ⟨j, le_rfl⟩) hu
  exact Bool.noConfusion (congrArg ULift.down this)

end

end Buffalo.ProblemThree

/-! ## Unconditional refutations -/

namespace OpenProblems.Buffalo

open _root_.Buffalo.RelativeLimits _root_.Buffalo.ProblemThree

/-- 4gynb9uTEE4-13448 (3:44:08) [ex] **`Set` is not algebraic** for small limits: `Setᵒᵖ` is not
locally presentable. -/
@[buffalo "4gynb9uTEE4-13448"]
theorem setIsNotAlgebraic : SetIsNotAlgebraic.{v} := fun h => by
  have := h.isLocallyPresentable_op
  exact not_isPresentable_two inferInstance

/-- 4gynb9uTEE4-7434 (2:03:54) [q] Problem three without hypothesis (H) has a negative answer for
all small limits: `{2} → Set` satisfies condition (G) and is not basic. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem problemThreeUnconditionalLimits_false : ¬ ProblemThreeUnconditionalLimits.{0} :=
  not_problemThreeUnconditionalLimits setIsNotAlgebraic

/-- Problem three without hypothesis (H) has a negative answer. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem problemThreeUnconditional_false : ¬ ProblemThreeUnconditional.{0} :=
  not_problemThreeUnconditional setIsNotAlgebraic

/-- A representable theory is not always algebraic: `Set`, for small limits. -/
@[buffalo "PqCQM3Pcl6Q-30897"]
theorem algebraicTheoriesAreRepresentable_false : ¬ AlgebraicTheoriesAreRepresentable.{v} :=
  not_algebraicTheoriesAreRepresentable setIsNotAlgebraic

end OpenProblems.Buffalo

/-! ## Strictly cogenerating families -/

namespace Buffalo.RelativeLimits

noncomputable section

/-- 4gynb9uTEE4-386 (0:06:26), for limits: `R` has a small strictly cogenerating family if there is
a small family of objects such that every object is the limit of a small diagram of objects of the
family, up to isomorphism. -/
def HasSmallCogenerating (R : Type u) [Category.{v} R] : Prop :=
  ∃ (ι : Type v) (J : ι → R), ∀ X : R, ∃ (K : Type v) (_ : SmallCategory K) (F : K ⥤ R)
    (c : Cone F), (∀ k, ∃ i, Nonempty (F.obj k ≅ J i)) ∧ Nonempty (IsLimit c) ∧
      Nonempty (c.pt ≅ X)

/-- If the opposite of `R` is locally presentable, then `R` has a small strictly cogenerating
family. -/
theorem hasSmallCogenerating_of_isLocallyPresentable_op {R : Type u} [Category.{v} R]
    [IsLocallyPresentable.{v} Rᵒᵖ] : HasSmallCogenerating R := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} Rᵒᵖ
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator Rᵒᵖ κ
  obtain ⟨Q, _, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{v} P
  refine ⟨Shrink.{v} (Subtype Q), fun i => ((equivShrink _).symm i).val.unop, fun X => ?_⟩
  obtain ⟨K, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape (op X)
  refine ⟨Kᵒᵖ, inferInstance, p.diag.leftOp, coneLeftOpOfCocone ⟨op X, p.ι⟩, fun k => ?_,
    ⟨isLimitConeLeftOpOfCocone _ p.isColimit⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hQ _ (p.prop_diag_obj k.unop)
  refine ⟨equivShrink _ ⟨Y, hY⟩, ⟨?_⟩⟩
  exact e.symm.unop ≪≫ eqToIso (congrArg (fun i : Subtype Q => i.val.unop)
    ((equivShrink _).symm_apply_apply ⟨Y, hY⟩).symm)

/-- 4gynb9uTEE4-13380 (3:43:00) [prop] and 4gynb9uTEE4-776 (0:12:56) [th, corrected by the
lecturer], first half: for small limits, an algebraic category has a small strictly cogenerating
family. -/
@[buffalo "4gynb9uTEE4-13380", buffalo "4gynb9uTEE4-776"]
theorem IsDAlgebraic.hasSmallCogenerating {R : Type (v + 1)} [Category.{v} R]
    (h : IsDAlgebraic ShapeClass.limits.{v} R) : HasSmallCogenerating R := by
  have := h.isLocallyPresentable_op
  exact hasSmallCogenerating_of_isLocallyPresentable_op

/-! ### Sets as limits of finite sets -/

section Finite

/-- The shape of the diagram: the elements and the pairs of elements of `Y`, with the two
projections. -/
def pairShape (Y : Type v) : MulticospanShape.{v, v} where
  L := Y ⊕ Y × Y
  R := (Y × Y) × ULift.{v} Bool
  fst r := .inr r.1
  snd r := .inl (bif r.2.down then r.1.1 else r.1.2)

/-- The pairs of truth values for a pair `(y, y')`: not both true if `y ≠ y'`. -/
abbrev Pairs {Y : Type v} (p : Y × Y) : Type v :=
  ULift.{v} {a : Bool × Bool // p.1 ≠ p.2 → ¬ (a.1 = true ∧ a.2 = true)}

/-- The diagram: `Bool` at each element, `Pairs p` at each pair. Its limit is the set of the subsets
of `Y` with at most one element. -/
def pairIndex (Y : Type v) : MulticospanIndex (pairShape Y) (Type v) where
  left
    | .inl _ => ULift.{v} Bool
    | .inr p => Pairs p
  right _ := ULift.{v} Bool
  fst r := ↾fun a : Pairs r.1 => ⟨bif r.2.down then a.down.val.1 else a.down.val.2⟩
  snd _ := 𝟙 _

/-- The truth value of a section at an element. -/
def truth {Y : Type v} (s : (pairIndex Y).sections) (y : Y) : Bool :=
  (s.val (.inl y) : ULift.{v} Bool).down

theorem pair_fst {Y : Type v} (s : (pairIndex Y).sections) (p : Y × Y) :
    (s.val (.inr p) : Pairs p).down.val.1 = truth s p.1 :=
  congrArg ULift.down (s.property (p, ⟨true⟩))

theorem pair_snd {Y : Type v} (s : (pairIndex Y).sections) (p : Y × Y) :
    (s.val (.inr p) : Pairs p).down.val.2 = truth s p.2 :=
  congrArg ULift.down (s.property (p, ⟨false⟩))

theorem sections_ext {Y : Type v} {s s' : (pairIndex Y).sections}
    (h : ∀ y, truth s y = truth s' y) : s = s' := by
  apply MulticospanIndex.sections.ext
  funext i
  rcases i with y | p
  · exact congrArg ULift.up (h y)
  · refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ ?_))
    · exact (pair_fst s p).trans ((h _).trans (pair_fst s' p).symm)
    · exact (pair_snd s p).trans ((h _).trans (pair_snd s' p).symm)

theorem eq_of_truth {Y : Type v} (s : (pairIndex Y).sections) {y y' : Y} (h : truth s y = true)
    (h' : truth s y' = true) : y = y' := by
  by_contra hne
  exact (s.val (.inr (y, y')) : Pairs (y, y')).down.property hne
    ⟨(pair_fst s (y, y')).trans h, (pair_snd s (y, y')).trans h'⟩

open Classical in
/-- The section attached to an element of `Option Y`. -/
def ofOption (Y : Type v) (o : Option Y) : (pairIndex Y).sections where
  val
    | .inl y => (⟨decide (o = some y)⟩ : ULift.{v} Bool)
    | .inr p => (⟨⟨(decide (o = some p.1), decide (o = some p.2)), by
        simp only [decide_eq_true_eq, ne_eq]
        rintro h ⟨h₁, h₂⟩
        exact h (Option.some.inj (h₁.symm.trans h₂))⟩⟩ : Pairs p)
  property := by
    rintro ⟨p, ⟨_ | _⟩⟩ <;> rfl

open Classical in
theorem truth_ofOption {Y : Type v} (o : Option Y) (y : Y) :
    truth (ofOption Y o) y = decide (o = some y) := rfl

/-- The subsets of `Y` with at most one element are the elements of `Option Y`. -/
theorem ofOption_bijective (Y : Type v) : Function.Bijective (ofOption Y) := by
  constructor
  · intro o o' h
    have h' (y : Y) : o = some y ↔ o' = some y := by
      have := congrArg (fun s => truth s y) h
      simpa [truth_ofOption] using this
    exact Option.ext h'
  · intro s
    by_cases h : ∃ y, truth s y = true
    · obtain ⟨y, hy⟩ := h
      refine ⟨some y, sections_ext (fun y' => ?_)⟩
      classical
      rw [truth_ofOption, Bool.eq_iff_iff, decide_eq_true_eq, Option.some_inj]
      exact ⟨fun e => e ▸ hy, fun h' => eq_of_truth s hy h'⟩
    · refine ⟨none, sections_ext (fun y' => ?_)⟩
      rw [truth_ofOption, Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun e => by simp at e, fun h' => (h ⟨y', h'⟩).elim⟩

/-- The two maps `1 ⇉ 2`, whose equaliser is empty. -/
def emptyIndex : MulticospanIndex
    (MulticospanShape.mk (L := PUnit.{v + 1}) (R := PUnit.{v + 1}) id id) (Type v) where
  left _ := PUnit
  right _ := ULift.{v} Bool
  fst _ := ↾fun _ => ⟨true⟩
  snd _ := ↾fun _ => ⟨false⟩

theorem isEmpty_sections_emptyIndex : IsEmpty (emptyIndex.{v}).sections :=
  ⟨fun s => Bool.noConfusion (congrArg ULift.down (s.property ⟨⟩) : true = false)⟩

/-- Every set is in bijection with the limit of a small diagram of finite sets, in every
universe. -/
theorem exists_limit_of_finite (X : Type v) : ∃ (J : MulticospanShape.{v, v})
    (I : MulticospanIndex J (Type v)), (∀ i, Finite (I.left i)) ∧ (∀ i, Finite (I.right i)) ∧
      Nonempty (I.sections ≃ X) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have := isEmpty_sections_emptyIndex.{v}
    exact ⟨_, emptyIndex, fun _ => inferInstanceAs (Finite PUnit),
      fun _ => inferInstanceAs (Finite (ULift Bool)), ⟨Equiv.equivOfIsEmpty _ _⟩⟩
  · refine ⟨_, pairIndex {x // x ≠ x₀}, ?_, fun _ => inferInstanceAs (Finite (ULift Bool)),
      ⟨(Equiv.ofBijective _ (ofOption_bijective _)).symm.trans (Equiv.optionSubtypeNe x₀)⟩⟩
    rintro (_ | p)
    · exact inferInstanceAs (Finite (ULift Bool))
    · exact inferInstanceAs (Finite (Pairs p))

/-- 4gynb9uTEE4-13380 (3:43:00) [prop], second half: `Set` has a small strictly cogenerating family,
the finite sets, and it is not algebraic (`OpenProblems.Buffalo.setIsNotAlgebraic`). The family is
ours; the set with two elements alone is not strictly cogenerating in this sense
(`Buffalo.Topos.Part05.no_limit_of_bools`). -/
@[buffalo "4gynb9uTEE4-13380", buffalo "4gynb9uTEE4-776", buffalo "4gynb9uTEE4-13314"]
theorem hasSmallCogenerating_type : HasSmallCogenerating (Type v) := by
  refine ⟨ULift.{v} ℕ, fun n => ULift.{v} (Fin n.down), fun X => ?_⟩
  obtain ⟨J, I, hl, hr, ⟨e⟩⟩ := exists_limit_of_finite X
  refine ⟨WalkingMulticospan J, inferInstance, I.multicospan, limit.cone _, fun k => ?_,
    ⟨limit.isLimit _⟩, ⟨((Types.isLimitEquivSections (limit.isLimit _)).trans
      (I.sectionsEquiv.symm.trans e)).toIso⟩⟩
  have : Finite (I.multicospan.obj k) := by
    rcases k with i | i
    · exact hl i
    · exact hr i
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (I.multicospan.obj k)
  exact ⟨⟨n⟩, ⟨(f.trans Equiv.ulift.symm).toIso⟩⟩

end Finite

/-! ### Faithfulness does not suffice -/

/-- 4gynb9uTEE4-7434 (2:03:54) [cex] For small limits, restriction along `{2} → Set` is faithful on
the functors which commute with small limits, with values in any category, and `{2} → Set` is not
basic. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem faithful_not_isDBasic :
    (∀ (C : Type u) [Category.{v} C] (r r' : Type ⥤ C), IsDFunctor ShapeClass.limits.{0} r →
      IsDFunctor ShapeClass.limits.{0} r' → ∀ σ τ : r ⟶ r', σ.app Bool = τ.app Bool → σ = τ) ∧
    ¬ IsDBasic ShapeClass.limits.{0} (fun _ : PUnit.{1} => (Bool : Type)) :=
  ⟨fun _ _ _ _ hr hr' _ _ h => conditionG_bool.whiskerLeft_injective _ hr hr' (fun _ => h),
    fun h => OpenProblems.Buffalo.setIsNotAlgebraic ⟨_, _, h⟩⟩

end

end Buffalo.RelativeLimits
