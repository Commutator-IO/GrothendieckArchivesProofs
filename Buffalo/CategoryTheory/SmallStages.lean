/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.GluingFullyFaithful
public import Mathlib.CategoryTheory.ShrinkYoneda
import Grothendieck.Attr

/-!
# The universal models for a large class `D` are locally small

Let `D` be any class of limits and colimits with shapes in `Type w`, possibly a proper class such as
all the small categories, and let `S` be a small family of conditions on a small category `A`. The
class `D` is small for the universe `w + 1`; so there is a universal model `i : A ⥤ C` in `Cat_D`,
but the sets of arrows of `C` are in `Type (w + 1)` (`exists_bigModel`). We prove that they are
`w`-small.

For each small subclass `D₀` of `D`, let `E` be the initial model for `D₀`: it is a small category,
and the comparison `E ⥤ C` is fully faithful, by gluing (`Stage.full_faithful`). The union of the
images of these comparisons contains `A` and is stable under the limits and the colimits of `D`: it
is `C`. No transfinite construction of categories is needed.

## Main results

* `ShapeClass.raise`: the class `D` in the next universe;
* `exists_bigModel`: the universal model with large sets of arrows;
* `Stage`: the initial model for a small subclass, with its comparison with `C`;
* `IsBigModel.exists_stage`: every small family of objects of `C` comes from one stage;
* `IsBigModel.locallySmall_hom`: the sets of arrows of `C` are `w`-small.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t u v u' v' u₀ v₀ ℓ v₁ u₁ v₂ u₂

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## The class in the next universe -/

section Raise

/-- The class `D`, with its shapes in the next universe. -/
def ShapeClass.raise (D : ShapeClass.{w, t}) : ShapeClass.{w + 1, t} where
  LimIndex := D.LimIndex
  limShape k := AsSmall.{w + 1, w, w} (D.limShape k)
  limCat _ := inferInstance
  ColimIndex := D.ColimIndex
  colimShape k := AsSmall.{w + 1, w, w} (D.colimShape k)
  colimCat _ := inferInstance

variable (D : ShapeClass.{w, t})

/-- The limit shapes in the two universes are equivalent. -/
def raiseLim (k : D.LimIndex) : D.limShape k ≌ D.raise.limShape k :=
  (AsSmall.equiv : D.limShape k ≌ AsSmall.{w + 1, w, w} (D.limShape k))

/-- The colimit shapes in the two universes are equivalent. -/
def raiseColim (k : D.ColimIndex) : D.colimShape k ≌ D.raise.colimShape k :=
  (AsSmall.equiv : D.colimShape k ≌ AsSmall.{w + 1, w, w} (D.colimShape k))

variable {D}

theorem hasDLimits_raise_iff {C : Type u} [Category.{v} C] :
    HasDLimits D.raise C ↔ HasDLimits D C :=
  ⟨fun h => ⟨fun k => have := h.hasLimitsOfShape k
      hasLimitsOfShape_of_equivalence (raiseLim D k).symm,
    fun k => have := h.hasColimitsOfShape k
      hasColimitsOfShape_of_equivalence (raiseColim D k).symm⟩,
  fun h => ⟨fun k => have := h.hasLimitsOfShape k; hasLimitsOfShape_of_equivalence (raiseLim D k),
    fun k => have := h.hasColimitsOfShape k; hasColimitsOfShape_of_equivalence (raiseColim D k)⟩⟩

theorem isDFunctor_raise_iff {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {F : C ⥤ C'} : IsDFunctor D.raise F ↔ IsDFunctor D F :=
  ⟨fun h => ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_equiv (raiseLim D k).symm F,
    fun k => have := h.2 k; preservesColimitsOfShape_of_equiv (raiseColim D k).symm F⟩,
  fun h => ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_equiv (raiseLim D k) F,
    fun k => have := h.2 k; preservesColimitsOfShape_of_equiv (raiseColim D k) F⟩⟩

theorem ConditionG.of_raise {I : Type w} {I' : Type (w + 1)} {C : Type u} [Category.{v} C]
    {i : I → C} {i' : I' → C} (h : ConditionG D.raise i') (hi : ∀ x, ∃ y, i y = i' x) :
    ConditionG D i := fun P hP hI hl hc =>
  h P hP (fun x => by obtain ⟨y, hy⟩ := hi x; exact hy ▸ hI y)
    (fun k => (P.isClosedUnderLimitsOfShape_iff_of_equivalence (raiseLim D k)).1 (hl k))
    fun k => (P.isClosedUnderColimitsOfShape_iff_of_equivalence (raiseColim D k)).1 (hc k)

variable {A : Type u₀} [Category.{v₀} A]

/-- The same conditions, for the class in the next universe. -/
def Spec.raise (S : Spec.{w, t, v₀, u₀, ℓ} D A) : Spec.{w + 1, t, v₀, u₀, ℓ} D.raise A where
  ax := { L := S.ax.L
          shapeL := S.ax.shapeL
          diagL := fun l => (raiseLim D _).inverse ⋙ S.ax.diagL l
          cone := fun l => (S.ax.cone l).whisker (raiseLim D _).inverse
          M := S.ax.M
          shapeM := S.ax.shapeM
          diagM := fun m => (raiseColim D _).inverse ⋙ S.ax.diagM m
          cocone := fun m => (S.ax.cocone m).whisker (raiseColim D _).inverse }
  inv := S.inv
  rel := S.rel

theorem Spec.isModel_raise_iff (S : Spec.{w, t, v₀, u₀, ℓ} D A) {C : Type u} [Category.{v} C]
    {G : A ⥤ C} : S.raise.IsModel G ↔ S.IsModel G := by
  have h₁ (l : S.ax.L) : Nonempty (IsLimit (G.mapCone (S.ax.cone l))) ↔
      Nonempty (IsLimit (G.mapCone ((S.ax.cone l).whisker (raiseLim D _).inverse))) :=
    (IsLimit.whiskerEquivalenceEquiv (s := G.mapCone (S.ax.cone l))
      (raiseLim D _).symm).nonempty_congr
  have h₂ (m : S.ax.M) : Nonempty (IsColimit (G.mapCocone (S.ax.cocone m))) ↔
      Nonempty (IsColimit (G.mapCocone ((S.ax.cocone m).whisker (raiseColim D _).inverse))) :=
    (IsColimit.whiskerEquivalenceEquiv (s := G.mapCocone (S.ax.cocone m))
      (raiseColim D _).symm).nonempty_congr
  exact ⟨fun h => ⟨⟨fun l => (h₁ l).2 (h.ax.1 l), fun m => (h₂ m).2 (h.ax.2 m)⟩, h.inv, h.rel⟩,
    fun h => ⟨⟨fun l => (h₁ l).1 (h.ax.1 l), fun m => (h₂ m).1 (h.ax.2 m)⟩, h.inv, h.rel⟩⟩

end Raise

/-! ## The universal model with large sets of arrows -/

section BigModel

variable {D : ShapeClass.{w, t}} {A : Type u₀} [Category.{v₀} A]

/-- `i : A ⥤ C` is a universal model of `S` in `Cat_D`, for the categories of values whose objects
and sets of arrows are in the universes which are used below, and its image satisfies (G). -/
structure IsBigModel {A : Type w} [SmallCategory A] (S : Spec.{w, t, w, w, ℓ} D A)
    {C : Type (w + 1)} [Category.{w + 1} C]
    (i : A ⥤ C) : Prop where
  hasDLimits : HasDLimits D C
  isModel : S.IsModel i
  conditionG : ConditionG D i.obj
  large (X : Type (w + 2)) [Category.{w + 1} X] [HasDLimits D X] : IsUniversalFor S i X
  small (X : Type (w + 1)) [Category.{w + 1} X] [HasDLimits D X] : IsUniversalFor S i X
  locallySmall (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] : IsUniversalFor S i X

theorem IsUniversalFor.of_push {S : Spec.{w, t, v₀, u₀, ℓ} D A} {B : Type u₁} [Category.{v₁} B]
    {F : A ⥤ B} [F.IsEquivalence] {E : Type u₂} [Category.{v₂} E] {j : B ⥤ E} {X : Type u}
    [Category.{v} X] (h : IsUniversalFor (S.push F) j X) : IsUniversalFor S (F ⋙ j) X where
  exists_lift G hG := by
    let c : F ⋙ F.inv ⋙ G ≅ G := isoWhiskerRight F.asEquivalence.unitIso.symm G
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift (F.inv ⋙ G)
      ((S.isModel_push_iff F _).2 (hG.of_iso c.symm))
    exact ⟨r, hr, ⟨isoWhiskerLeft F e ≪≫ c⟩⟩
  bijective r r' hr hr' := by
    let W := (whiskeringLeft A B X).obj F
    exact Function.Bijective.comp (g := fun τ : j ⋙ r ⟶ j ⋙ r' => whiskerLeft F τ)
      ⟨W.map_injective, W.map_surjective⟩ (h.bijective r r' hr hr')

theorem IsUniversalFor.of_raise {S : Spec.{w, t, v₀, u₀, ℓ} D A} {E : Type u₂} [Category.{v₂} E]
    {j : A ⥤ E} {X : Type u} [Category.{v} X] (h : IsUniversalFor S.raise j X) :
    IsUniversalFor S j X where
  exists_lift G hG := by
    obtain ⟨r, hr, e⟩ := h.exists_lift G (S.isModel_raise_iff.2 hG)
    exact ⟨r, isDFunctor_raise_iff.1 hr, e⟩
  bijective r r' hr hr' :=
    h.bijective r r' (isDFunctor_raise_iff.2 hr) (isDFunctor_raise_iff.2 hr')

theorem IsInitialModel.isUniversalFor_of_raise {A : Type w} [SmallCategory A]
    [Small.{w + 1} D.LimIndex] [Small.{w + 1} D.ColimIndex] {S : Spec.{w, t, w, w, ℓ} D A}
    {B : Type (w + 1)} [SmallCategory B] {F : A ⥤ B} [F.IsEquivalence] {C : Type (w + 1)}
    [SmallCategory C] {e : Choice D.raise C} {j : B ⥤ C}
    (h : IsInitialModel (S.raise.push F) e j) (X : Type u) [Category.{v} X]
    [hX : HasDLimits D X] : IsUniversalFor S (F ⋙ j) X :=
  have := hasDLimits_raise_iff.2 hX
  (h.isUniversalFor ⟨‹Small.{w + 1} D.LimIndex›, ‹Small.{w + 1} D.ColimIndex›⟩ X).of_push.of_raise

/-- **The universal model with large sets of arrows**: every class with at most `Type (w + 1)`
shapes is small for the next universe. -/
theorem exists_bigModel {A : Type w} [SmallCategory A] [Small.{w + 1} D.LimIndex]
    [Small.{w + 1} D.ColimIndex] (S : Spec.{w, t, w, w, ℓ} D A) :
    ∃ (C : Type (w + 1)) (_ : Category.{w + 1} C) (i : A ⥤ C), IsBigModel S i := by
  let F : A ⥤ AsSmall.{w + 1, w, w} A := AsSmall.up
  have : F.IsEquivalence := AsSmall.equiv.isEquivalence_functor
  have hD : D.raise.IsSmall := ⟨‹Small.{w + 1} D.LimIndex›, ‹Small.{w + 1} D.ColimIndex›⟩
  obtain ⟨C, _, e, j, h⟩ := exists_initial_model (S.raise.push F) hD
  exact ⟨C, _, F ⋙ j, hasDLimits_raise_iff.1 e.hasDLimits,
    S.isModel_raise_iff.1 ((S.raise.isModel_push_iff F j).1 h.isModel),
    h.conditionG.of_raise fun x => ⟨(AsSmall.down : AsSmall.{w + 1, w, w} A ⥤ A).obj x, rfl⟩,
    fun X _ _ => h.isUniversalFor_of_raise X,
    fun X _ _ => h.isUniversalFor_of_raise X, fun X _ _ => h.isUniversalFor_of_raise X⟩

end BigModel

/-! ## The stages -/

section Stages

variable {D : ShapeClass.{w, w + 1}} {A : Type w} [SmallCategory A]

/-- The conditions `S`, for a subclass of `D` which contains the shapes of `S`. -/
def Spec.restrict (S : Spec.{w, w + 1, w, w, ℓ} D A) {a : Set D.LimIndex} {b : Set D.ColimIndex}
    (ha : ∀ l, S.ax.shapeL l ∈ a) (hb : ∀ m, S.ax.shapeM m ∈ b) :
    Spec.{w, w + 1, w, w, ℓ} (D.subset a b) A where
  ax := { L := S.ax.L
          shapeL := fun l => ⟨S.ax.shapeL l, ha l⟩
          diagL := S.ax.diagL
          cone := S.ax.cone
          M := S.ax.M
          shapeM := fun m => ⟨S.ax.shapeM m, hb m⟩
          diagM := S.ax.diagM
          cocone := S.ax.cocone }
  inv := S.inv
  rel := S.rel

theorem Spec.isModel_restrict_iff (S : Spec.{w, w + 1, w, w, ℓ} D A) {a : Set D.LimIndex}
    {b : Set D.ColimIndex} (ha : ∀ l, S.ax.shapeL l ∈ a) (hb : ∀ m, S.ax.shapeM m ∈ b)
    {C : Type u} [Category.{v} C] {G : A ⥤ C} : (S.restrict ha hb).IsModel G ↔ S.IsModel G :=
  ⟨fun h => ⟨h.ax, h.inv, h.rel⟩, fun h => ⟨h.ax, h.inv, h.rel⟩⟩

variable {S : Spec.{w, w + 1, w, w, ℓ} D A} {C : Type (w + 1)} [Category.{w + 1} C] {i : A ⥤ C}

variable (S i) in
/-- The initial model of `S` for a small subclass `D.subset a b` of `D`, with its comparison `t`
with the universal model `i : A ⥤ C` for `D`. -/
structure Stage (a : Set D.LimIndex) (b : Set D.ColimIndex) where
  small : (D.subset a b).IsSmall
  memL (l : S.ax.L) : S.ax.shapeL l ∈ a
  memM (m : S.ax.M) : S.ax.shapeM m ∈ b
  /-- The initial model for the subclass. -/
  E : Type w
  [cat : SmallCategory E]
  /-- Its chosen limits. -/
  e : Choice (D.subset a b) E
  /-- The functor from `A`. -/
  j : A ⥤ E
  init : IsInitialModel (S.restrict memL memM) e j
  /-- The comparison. -/
  t : E ⥤ C
  isDFunctor : IsDFunctor (D.subset a b) t
  /-- The comparison extends `i`. -/
  iso : j ⋙ t ≅ i

attribute [instance] Stage.cat

variable {a a' : Set D.LimIndex} {b b' : Set D.ColimIndex}

theorem IsBigModel.nonempty_stage (h : IsBigModel S i) (hs : (D.subset a b).IsSmall)
    (ha : ∀ l, S.ax.shapeL l ∈ a) (hb : ∀ m, S.ax.shapeM m ∈ b) :
    Nonempty (Stage S i a b) := by
  obtain ⟨E, _, e, j, hj⟩ := exists_initial_model (S.restrict ha hb) hs
  have := h.hasDLimits.subset (a := a) (b := b)
  obtain ⟨t, ht, ⟨c⟩⟩ := (hj.isUniversalFor hs C).exists_lift i
    ((S.isModel_restrict_iff ha hb).2 h.isModel)
  exact ⟨⟨hs, ha, hb, E, e, j, hj, t, ht, c⟩⟩

/-- **The comparison of a small stage with the universal model is fully faithful.** -/
theorem Stage.full_faithful (T : Stage S i a b) (h : IsBigModel S i) :
    T.t.Full ∧ T.t.Faithful := by
  have := h.hasDLimits
  exact full_faithful_of_lift T.small T.init
    (fun X _ _ G hG => (h.large X).exists_lift G
      ((S.isModel_restrict_iff T.memL T.memM).1 hG))
    (h.small C).bijective T.isDFunctor T.iso

/-- The images of the stages increase with the subclass. -/
theorem Stage.essImage_le (T : Stage S i a b) (T' : Stage S i a' b') (h : IsBigModel S i)
    (ha : a ⊆ a') (hb : b ⊆ b') : T.t.essImage ≤ T'.t.essImage := by
  have hE := T'.e.hasDLimits
  have ht : IsDFunctor (D.subset a b) T'.t :=
    ⟨fun k => T'.isDFunctor.1 ⟨k.val, ha k.property⟩,
      fun k => T'.isDFunctor.2 ⟨k.val, hb k.property⟩⟩
  have : HasDLimits (D.subset a b) T'.E :=
    ⟨fun k => hE.hasLimitsOfShape ⟨k.val, ha k.property⟩,
      fun k => hE.hasColimitsOfShape ⟨k.val, hb k.property⟩⟩
  have := h.hasDLimits.subset (a := a) (b := b)
  obtain ⟨r, hr, ⟨c⟩⟩ := (T.init.isUniversalFor T.small T'.E).exists_lift T'.j
    ((S.isModel_restrict_iff T.memL T.memM).2
      ((S.isModel_restrict_iff T'.memL T'.memM).1 T'.init.isModel))
  obtain ⟨τ, -⟩ := (T.init.isUniversalFor T.small C).exists_iso (r := r ⋙ T'.t) (r' := T.t)
    (hr.comp _ ht) T.isDFunctor (isoWhiskerRight c T'.t ≪≫ T'.iso ≪≫ T.iso.symm)
  rintro X ⟨x, ⟨u⟩⟩
  exact ⟨r.obj x, ⟨τ.app x ≪≫ u⟩⟩

theorem subset_isSmall_iUnion {κ : Type w} {α : κ → Set D.LimIndex} {β : κ → Set D.ColimIndex}
    (h : ∀ k, (D.subset (α k) (β k)).IsSmall) : (D.subset (⋃ k, α k) (⋃ k, β k)).IsSmall :=
  ⟨have (k : κ) : Small.{w} (α k) := (h k).1; small_iUnion α,
    have (k : κ) : Small.{w} (β k) := (h k).2; small_iUnion β⟩

theorem subset_isSmall_union (h : (D.subset a b).IsSmall) (h' : (D.subset a' b').IsSmall) :
    (D.subset (a ∪ a') (b ∪ b')).IsSmall :=
  ⟨have : Small.{w} a := h.1; have : Small.{w} a' := h'.1; small_union a a',
    have : Small.{w} b := h.2; have : Small.{w} b' := h'.2; small_union b b'⟩

variable (i) in
/-- The objects which come from a stage. -/
def Reached (S : Spec.{w, w + 1, w, w, ℓ} D A) : ObjectProperty C := fun X =>
  ∃ (a : Set D.LimIndex) (b : Set D.ColimIndex) (T : Stage S i a b), T.t.essImage X

/-- A small family of objects which come from stages comes from one stage, which can be chosen
larger than any given small subclass. -/
theorem IsBigModel.exists_stage_of_reached (h : IsBigModel S i) [Small.{w} S.ax.L]
    [Small.{w} S.ax.M] (hs : (D.subset a b).IsSmall) {κ : Type w} {X : κ → C}
    (hX : ∀ k, Reached i S (X k)) :
    ∃ (a' : Set D.LimIndex) (b' : Set D.ColimIndex) (T : Stage S i a' b'), a ⊆ a' ∧ b ⊆ b' ∧
      ∀ k, T.t.essImage (X k) := by
  choose α β T hT using hX
  have h₀ : (D.subset (Set.range S.ax.shapeL) (Set.range S.ax.shapeM)).IsSmall :=
    ⟨small_range _, small_range _⟩
  have h₁ := subset_isSmall_union (subset_isSmall_union hs h₀)
    (subset_isSmall_iUnion fun k => (T k).small)
  obtain ⟨T'⟩ := h.nonempty_stage h₁ (fun l => .inl (.inr ⟨l, rfl⟩)) fun m => .inl (.inr ⟨m, rfl⟩)
  exact ⟨_, _, T', fun _ hx => .inl (.inl hx), fun _ hx => .inl (.inl hx), fun k =>
    (T k).essImage_le T' h (fun _ hx => .inr (Set.mem_iUnion.2 ⟨k, hx⟩))
      (fun _ hx => .inr (Set.mem_iUnion.2 ⟨k, hx⟩)) _ (hT k)⟩

/-- Every object comes from a stage. -/
theorem IsBigModel.reached (h : IsBigModel S i) [Small.{w} S.ax.L] [Small.{w} S.ax.M] (X : C) :
    Reached i S X := by
  have hsing (k : D.LimIndex) : (D.subset {k} ∅).IsSmall :=
    ⟨inferInstanceAs (Small.{w} ({k} : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
  have hsing' (k : D.ColimIndex) : (D.subset ∅ {k}).IsSmall :=
    ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} ({k} : Set _))⟩
  refine h.conditionG (Reached i S) ⟨?_⟩ (fun x => ?_) (fun k => ⟨?_⟩) (fun k => ⟨?_⟩) X
  · rintro X Y u ⟨a, b, T, hT⟩
    exact ⟨a, b, T, T.t.essImage.prop_of_iso u hT⟩
  · have h₀ : (D.subset (Set.range S.ax.shapeL) (Set.range S.ax.shapeM)).IsSmall :=
      ⟨small_range _, small_range _⟩
    obtain ⟨T⟩ := h.nonempty_stage h₀ (fun l => ⟨l, rfl⟩) fun m => ⟨m, rfl⟩
    exact ⟨_, _, T, T.j.obj x, ⟨T.iso.app x⟩⟩
  · rintro X ⟨p⟩
    obtain ⟨a, b, T, ha, -, hT⟩ := h.exists_stage_of_reached (hsing k) p.prop_diag_obj
    obtain ⟨_, _⟩ := T.full_faithful h
    let k' : (D.subset a b).LimIndex := ⟨k, ha rfl⟩
    let F := essImage.liftFunctor p.diag T.t hT
    have := T.e.hasDLimits.hasLimitsOfShape k'
    have : HasLimitsOfShape (D.limShape k) T.E := this
    have : PreservesLimitsOfShape (D.limShape k) T.t := T.isDFunctor.1 k'
    exact ⟨a, b, T, limit F, ⟨(isLimitOfPreserves T.t (limit.isLimit F)).conePointsIsoOfNatIso
      p.isLimit (essImage.liftFunctorCompIso p.diag T.t hT)⟩⟩
  · rintro X ⟨p⟩
    obtain ⟨a, b, T, -, hb, hT⟩ := h.exists_stage_of_reached (hsing' k) p.prop_diag_obj
    obtain ⟨_, _⟩ := T.full_faithful h
    let k' : (D.subset a b).ColimIndex := ⟨k, hb rfl⟩
    let F := essImage.liftFunctor p.diag T.t hT
    have := T.e.hasDLimits.hasColimitsOfShape k'
    have : HasColimitsOfShape (D.colimShape k) T.E := this
    have : PreservesColimitsOfShape (D.colimShape k) T.t := T.isDFunctor.2 k'
    exact ⟨a, b, T, colimit F,
      ⟨(isColimitOfPreserves T.t (colimit.isColimit F)).coconePointsIsoOfNatIso
        p.isColimit (essImage.liftFunctorCompIso p.diag T.t hT)⟩⟩

/-- **Every small family of objects of the universal model comes from one stage**, which can be
chosen larger than any given small subclass. -/
theorem IsBigModel.exists_stage (h : IsBigModel S i) [Small.{w} S.ax.L] [Small.{w} S.ax.M]
    (hs : (D.subset a b).IsSmall) {κ : Type w} (X : κ → C) :
    ∃ (a' : Set D.LimIndex) (b' : Set D.ColimIndex) (T : Stage S i a' b'), a ⊆ a' ∧ b ⊆ b' ∧
      ∀ k, T.t.essImage (X k) :=
  h.exists_stage_of_reached hs fun k => h.reached (X k)

/-- **The universal model for an arbitrary class `D` has small sets of arrows.** -/
theorem IsBigModel.locallySmall_hom (h : IsBigModel S i) [Small.{w} S.ax.L] [Small.{w} S.ax.M] :
    LocallySmall.{w} C where
  hom_small X Y := by
    have h₀ : (D.subset ∅ ∅).IsSmall :=
      ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
    obtain ⟨a, b, T, -, -, hT⟩ := h.exists_stage h₀
      fun x : ULift.{w} Bool => if x.down then X else Y
    obtain ⟨_, _⟩ := T.full_faithful h
    obtain ⟨x, ⟨c⟩⟩ : T.t.essImage X := hT ⟨true⟩
    obtain ⟨y, ⟨d⟩⟩ : T.t.essImage Y := hT ⟨false⟩
    exact ⟨x ⟶ y, ⟨(c.homCongr d).symm.trans (FullyFaithful.ofFullyFaithful T.t).homEquiv.symm⟩⟩

end Stages

end

end Buffalo.RelativeLimits
