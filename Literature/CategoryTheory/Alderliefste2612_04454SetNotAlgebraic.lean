/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FaithfulLifts
public import Buffalo.CategoryTheory.SetNotAlgebraic
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.04454, Theorem 3.1: the category of sets for mixed classes

*Algebraicity and bounded generation are independent for finite limits and small colimits*,
Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04454,
version 2 (https://hexagonmath.org/2612.04454v2). It bears on problem three of the Buffalo
lectures (1973, video `4gynb9uTEE4`, 2:03:54) and answers Question 8.1 of the companion article
`docs/problem-three/article.tex`.

For finite limits and all small colimits, the result was first announced by Zixuan He (12 December
2026, doi:10.5281/zenodo.25123908); the record has since been deleted, only its abstract was read,
and its argument, by an Ind-completion, is not the one used here.

`D` is a class of small limits and colimits, without any exactness condition. A category is
algebraic if it is obtained from a small set by a small sequence of steps (`IsDAlgebraic`).

## Main results

* `not_isDAlgebraic_type_op`: the opposite of the category of sets is not algebraic if the colimit
  shapes of `D` have unbounded numbers of connected components, whatever the limit shapes are. This
  is the first statement of the theorem of the paper; `not_isDAlgebraic_type` is the dual.
* `conditionG_and_not_isDBasic_op`: for finite limits and all small colimits, `{2}` satisfies
  condition (G) in the opposite of the category of sets, and is not basic;
  `conditionG_and_not_isDBasic` is the dual, for all small limits and any class of colimits.
* `not_problemThreeUnconditionalFor_finiteLimitsColimits`: problem three without hypothesis (H) has
  a negative answer for finite limits and all small colimits.
* `problemThreeFiniteLimitsColimits_iff_not_hypothesisH`: under (H), nothing is decided but this: a
  positive answer means that (H) is false for this class.

## What comes from the paper, and what is changed

The statement and the idea of the obstruction come from the paper: lift the algebraic structure of
the category of sets to a concrete category in which the discrete objects are stable under bounded
operations, and find a large power of `2` which is not discrete. Two things are changed.

* The paper first proves that an algebraic category is presented by a small sketch. Here the lift is
  built along the basic sequence itself (`Buffalo.CategoryTheory.FaithfulLifts`), and no sketch is
  used.
* The paper uses the spaces in which the intersections of fewer than `κ` open sets are open. Here
  they are replaced by sets with a relation of convergence for families indexed by a set of
  cardinality `κ`, with no axiom but the convergence of the families which are almost constant.

## What is not checked

* The other results of the paper: the sketch theorem, the exact numbers of steps, and the free
  envelopes with unbounded numbers of steps.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe t v

open CategoryTheory Limits Functor Cardinal Filter

namespace Literature.Alderliefste2612_04454

open Buffalo.RelativeLimits

noncomputable section

/-! ## Sets with a notion of convergence -/

/-- A set with a relation of convergence between the families indexed by `N` and the points, such
that every family which is constant along the filter `𝓕` converges to its value. -/
structure ConvSet {N : Type v} (𝓕 : Filter N) where
  /-- The set. -/
  carrier : Type v
  /-- The family `n` converges to `x`. -/
  conv : (N → carrier) → carrier → Prop
  conv_of_eventually : ∀ n x, (∀ᶠ a in 𝓕, n a = x) → conv n x

namespace ConvSet

variable {N : Type v} {𝓕 : Filter N}

/-- The morphisms are the maps which preserve convergence. -/
@[ext]
structure Hom (A B : ConvSet 𝓕) where
  /-- The map. -/
  toFun : A.carrier → B.carrier
  conv : ∀ n x, A.conv n x → B.conv (toFun ∘ n) (toFun x)

instance : Category (ConvSet 𝓕) where
  Hom := Hom
  id _ := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ _ h => g.conv _ _ (f.conv _ _ h)⟩

variable (𝓕) in
/-- The underlying set. -/
def forget : ConvSet 𝓕 ⥤ Type v where
  obj A := A.carrier
  map f := ↾f.toFun

instance : (forget 𝓕).Faithful where
  map_injective {_ _ _ _} h := Hom.ext (funext fun x => congrArg (fun m => m x) h)

/-- A map which preserves convergence, as a morphism. -/
def mkHom {A B : ConvSet 𝓕} (f : (forget 𝓕).obj A ⟶ (forget 𝓕).obj B)
    (h : ∀ n x, A.conv n x → B.conv (fun a => f (n a)) (f x)) : A ⟶ B := ⟨fun x => f x, h⟩

theorem forget_map_mkHom {A B : ConvSet 𝓕} (f : (forget 𝓕).obj A ⟶ (forget 𝓕).obj B)
    (h : ∀ n x, A.conv n x → B.conv (fun a => f (n a)) (f x)) :
    (forget 𝓕).map (mkHom f h) = f := rfl

theorem conv_map {A B : ConvSet 𝓕} (f : A ⟶ B) {n : N → A.carrier} {x : A.carrier}
    (h : A.conv n x) : B.conv (fun a => (forget 𝓕).map f (n a)) ((forget 𝓕).map f x) :=
  Hom.conv f n x h

section Limits

variable {J : Type v} [SmallCategory J] (K : J ⥤ ConvSet 𝓕)

/-- The convergence of all the components, on the vertex of a cone. -/
def initial (c : Cone (K ⋙ forget 𝓕)) : ConvSet 𝓕 where
  carrier := c.pt
  conv n x := ∀ j, (K.obj j).conv (fun a => c.π.app j (n a)) (c.π.app j x)
  conv_of_eventually _ _ h j := (K.obj j).conv_of_eventually _ _
    (h.mono fun _ ha => congrArg (fun y => c.π.app j y) ha)

/-- A cone of sets, as a cone of sets with convergence. -/
def initialCone (c : Cone (K ⋙ forget 𝓕)) : Cone K where
  pt := initial K c
  π :=
    { app := fun j => mkHom (A := initial K c) (B := K.obj j) (c.π.app j) fun _ _ h => h j
      naturality := fun _ _ a => (forget 𝓕).map_injective (c.π.naturality a) }

/-- It is a limit if the cone of sets is one. -/
def initialConeIsLimit {c : Cone (K ⋙ forget 𝓕)} (hc : IsLimit c) : IsLimit (initialCone K c) where
  lift s := mkHom (A := s.pt) (B := initial K c) (hc.lift ((forget 𝓕).mapCone s)) fun n x h j => by
    have h₁ (y : s.pt.carrier) : c.π.app j (hc.lift ((forget 𝓕).mapCone s) y) =
        (forget 𝓕).map (s.π.app j) y := congrArg (fun m => m y) (hc.fac ((forget 𝓕).mapCone s) j)
    have h₂ := conv_map (s.π.app j) h
    simp only [← h₁] at h₂
    exact h₂
  fac s j := (forget 𝓕).map_injective (hc.fac ((forget 𝓕).mapCone s) j)
  uniq s m hm := (forget 𝓕).map_injective (hc.uniq ((forget 𝓕).mapCone s) _
    fun j => congrArg (forget 𝓕).map (hm j))

/-- The convergence generated by the images, on the vertex of a cocone. -/
def final (c : Cocone (K ⋙ forget 𝓕)) : ConvSet 𝓕 where
  carrier := c.pt
  conv n x := (∀ᶠ a in 𝓕, n a = x) ∨ ∃ (j : J) (m : N → (K.obj j).carrier) (y : (K.obj j).carrier),
    (K.obj j).conv m y ∧ (∀ a, n a = c.ι.app j (m a)) ∧ x = c.ι.app j y
  conv_of_eventually _ _ h := .inl h

/-- A cocone of sets, as a cocone of sets with convergence. -/
def finalCocone (c : Cocone (K ⋙ forget 𝓕)) : Cocone K where
  pt := final K c
  ι :=
    { app := fun j => mkHom (A := K.obj j) (B := final K c) (c.ι.app j) fun n x h =>
        .inr ⟨j, n, x, h, fun _ => rfl, rfl⟩
      naturality := fun _ _ a => (forget 𝓕).map_injective (c.ι.naturality a) }

/-- It is a colimit if the cocone of sets is one. -/
def finalCoconeIsColimit {c : Cocone (K ⋙ forget 𝓕)} (hc : IsColimit c) :
    IsColimit (finalCocone K c) where
  desc s := mkHom (A := final K c) (B := s.pt) (hc.desc ((forget 𝓕).mapCocone s)) (by
    rintro n x (h | ⟨j, m, y, h, hn, rfl⟩)
    · exact s.pt.conv_of_eventually _ _
        (h.mono fun a ha => congrArg (fun y => hc.desc ((forget 𝓕).mapCocone s) y) ha)
    · have h₁ (z : (K.obj j).carrier) : hc.desc ((forget 𝓕).mapCocone s) (c.ι.app j z) =
          (forget 𝓕).map (s.ι.app j) z :=
        congrArg (fun m => m z) (hc.fac ((forget 𝓕).mapCocone s) j)
      have h₂ : s.pt.conv (fun a => (forget 𝓕).map (s.ι.app j) (m a))
        ((forget 𝓕).map (s.ι.app j) y) := conv_map (s.ι.app j) h
      simp only [← h₁] at h₂
      simp only [hn]
      exact h₂)
  fac s j := (forget 𝓕).map_injective (hc.fac ((forget 𝓕).mapCocone s) j)
  uniq s m hm := (forget 𝓕).map_injective (hc.uniq ((forget 𝓕).mapCocone s) _
    fun j => congrArg (forget 𝓕).map (hm j))

end Limits

instance : HasLimitsOfSize.{v, v} (ConvSet 𝓕) where
  has_limits_of_shape _ _ :=
    { has_limit := fun K => ⟨⟨_, initialConeIsLimit K (limit.isLimit (K ⋙ forget 𝓕))⟩⟩ }

instance : HasColimitsOfSize.{v, v} (ConvSet 𝓕) where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun K => ⟨⟨_, finalCoconeIsColimit K (colimit.isColimit (K ⋙ forget 𝓕))⟩⟩ }

instance : PreservesLimitsOfSize.{v, v} (forget 𝓕) where
  preservesLimitsOfShape := ⟨fun {K} => preservesLimit_of_preserves_limit_cone
    (initialConeIsLimit K (limit.isLimit (K ⋙ forget 𝓕)))
    (IsLimit.ofIsoLimit (limit.isLimit (K ⋙ forget 𝓕)) (Cone.ext (Iso.refl _) fun _ => rfl))⟩

instance : PreservesColimitsOfSize.{v, v} (forget 𝓕) where
  preservesColimitsOfShape := ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone
    (finalCoconeIsColimit K (colimit.isColimit (K ⋙ forget 𝓕)))
    (IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ forget 𝓕))
      (Cocone.ext (Iso.refl _) fun _ => rfl))⟩

/-- In a limit, a family converges as soon as its components converge. -/
theorem conv_of_isLimit {J : Type v} [SmallCategory J] {K : J ⥤ ConvSet 𝓕} {c : Cone K}
    (hc : IsLimit c) {n : N → c.pt.carrier} {x : c.pt.carrier}
    (h : ∀ j, (K.obj j).conv (fun a => (forget 𝓕).map (c.π.app j) (n a))
      ((forget 𝓕).map (c.π.app j) x)) : c.pt.conv n x := by
  let s := initialCone K ((forget 𝓕).mapCone c)
  have h₁ : (forget 𝓕).map (hc.lift s) = 𝟙 _ :=
    (isLimitOfPreserves (forget 𝓕) hc).hom_ext fun j =>
      (congrArg (forget 𝓕).map (hc.fac s j)).trans (Category.id_comp _).symm
  have h₂ := conv_map (hc.lift s) (n := n) (x := x) h
  rw [h₁] at h₂
  exact h₂

/-! ## Free objects -/

/-- The objects in which only the families constant along the filter converge. -/
def Free (𝓕 : Filter N) : ObjectProperty (ConvSet 𝓕) :=
  fun A => ∀ n x, A.conv n x → ∀ᶠ a in 𝓕, n a = x

variable (𝓕) in
/-- The free object on a set. -/
def disc (X : Type v) : ConvSet 𝓕 := ⟨X, fun n x => ∀ᶠ a in 𝓕, n a = x, fun _ _ h => h⟩

theorem Free.exists_map {A B : ConvSet 𝓕} (hA : Free 𝓕 A)
    (f : (forget 𝓕).obj A ⟶ (forget 𝓕).obj B) : ∃ g, (forget 𝓕).map g = f :=
  ⟨mkHom f fun n x h => B.conv_of_eventually _ _ ((hA n x h).mono fun _ ha => congrArg _ ha), rfl⟩

theorem free_of_exists {A : ConvSet 𝓕} (g : A ⟶ disc 𝓕 A.carrier)
    (hg : (forget 𝓕).map g = 𝟙 _) : Free 𝓕 A := fun n x h => by
  have h₁ := conv_map g h
  rw [hg] at h₁
  exact h₁

variable {κ : Cardinal.{v}}

/-- The free objects are stable under the limits with fewer than `κ` vertices, if the filter is
stable under intersections of fewer than `κ` sets. -/
theorem free_limits [CardinalInterFilter 𝓕 κ] (J : Type v) [SmallCategory J]
    (hJ : HasCardinalLT J κ) : (Free 𝓕).IsClosedUnderLimitsOfShape J := by
  refine ⟨fun X ⟨p⟩ n x h => ?_⟩
  have h₁ := (eventually_cardinal_forall ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ)).2
    fun j => p.prop_diag_obj j _ _ (conv_map (p.π.app j) h)
  refine h₁.mono fun a ha => ?_
  exact ((Types.isLimit_iff_bijective_sectionOfCone _).1
    ⟨isLimitOfPreserves (forget 𝓕) p.isLimit⟩).1 (Subtype.ext (funext ha))

/-- The free objects are stable under all small colimits. -/
theorem free_colimits (J : Type v) [SmallCategory J] :
    (Free 𝓕).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X ⟨p⟩ => ?_⟩
  choose g hg using fun j => (p.prop_diag_obj j).exists_map (B := disc 𝓕 X.carrier)
    (show (forget 𝓕).obj (p.diag.obj j) ⟶ (forget 𝓕).obj X from (forget 𝓕).map (p.ι.app j))
  let s : Cocone p.diag :=
    { pt := disc 𝓕 X.carrier
      ι := { app := g
             naturality := fun j j' a => (forget 𝓕).map_injective (by
               have h₁ : p.diag.map a ≫ p.ι.app j' = p.ι.app j :=
                 (p.ι.naturality a).trans (Category.comp_id _)
               refine ((forget 𝓕).map_comp _ _).trans ?_
               rw [hg]
               refine Eq.trans ?_ (congrArg (forget 𝓕).map (Category.comp_id (g j))).symm
               rw [hg]
               exact ((forget 𝓕).map_comp _ _).symm.trans (congrArg (forget 𝓕).map h₁)) } }
  refine free_of_exists (p.isColimit.desc s) ?_
  exact (isColimitOfPreserves (forget 𝓕) p.isColimit).hom_ext fun j =>
    ((forget 𝓕).map_comp _ _).symm.trans ((congrArg (forget 𝓕).map (p.isColimit.fac s j)).trans
      ((hg j).trans (Category.comp_id _).symm))

theorem isFreeClass [CardinalInterFilter 𝓕 κ] (D : ShapeClass.{v, t}) :
    IsFreeClass (forget 𝓕) D κ (Free 𝓕) where
  iso := ⟨fun {A B} e hA n x h => by
    have h₁ := hA _ _ (conv_map e.inv h)
    refine h₁.mono fun a ha => ?_
    have h₂ (y : B.carrier) : (forget 𝓕).map e.hom ((forget 𝓕).map e.inv y) = y :=
      congrArg (fun m => m y) (((forget 𝓕).mapIso e).inv_hom_id)
    rw [← h₂ (n a), ha, h₂]⟩
  exists_map hA _ f := hA.exists_map f
  exists_obj X := ⟨disc 𝓕 X, fun _ _ h => h, ⟨Iso.refl _⟩⟩
  limits k hk := free_limits _ hk
  colimits _ _ := free_colimits _

/-! ## Large powers -/

/-- The projections of a power, as a cone on a constant diagram. -/
def powerCone (J : Type v) [SmallCategory J] (X : Type v) : Cone ((Functor.const J).obj X) where
  pt := CategoryTheory.ConnectedComponents J → X
  π :=
    { app := fun j => ↾fun s => s (CategoryTheory.ConnectedComponents.mk j)
      naturality := fun j j' a => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact congrArg s (Quotient.sound (s := Zigzag.setoid J) (Zigzag.of_hom a)).symm }

/-- The limit of the constant diagram `X` on `J` is the power of `X` by the set of the connected
components of `J`. -/
theorem nonempty_isLimit_powerCone (J : Type v) [SmallCategory J] (X : Type v) :
    Nonempty (IsLimit (powerCone J X)) := by
  refine (Types.isLimit_iff _).2 fun x hx => ?_
  have h {j j' : J} (h : Zigzag j j') : x j = x j' := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      refine ih.trans ?_
      rcases h with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩
      · exact hx a
      · exact (hx a).symm
  exact ⟨Quotient.lift x fun _ _ => h, fun j => rfl,
    fun y hy => funext fun c => Quotient.inductionOn c fun j => hy j⟩

/-- The forgetful functor of the sets with convergence, for the filter of the sets with a complement
of cardinality less than `κ`, has no section which commutes with the limits of shape `J` and sends
the set with two elements to a free object, if `J` has at least `κ` components. -/
theorem no_section {κ : Cardinal.{v}} (hκ : κ.IsRegular) {J : Type v} [SmallCategory J]
    (hJ : κ ≤ #(CategoryTheory.ConnectedComponents J))
    (F : Type v ⥤ ConvSet (cocardinal κ.ord.ToType hκ))
    [PreservesLimitsOfShape J F] (φ : F ⋙ forget _ ≅ 𝟭 (Type v))
    (hF : Free _ (F.obj (ULift.{v} Bool))) : False := by
  classical
  let 𝓕 := cocardinal κ.ord.ToType hκ
  have hN : 𝓕.NeBot := by
    refine ⟨fun h => ?_⟩
    have h₁ : (∅ : Set κ.ord.ToType) ∈ 𝓕 := by rw [h]; exact mem_bot
    rw [mem_cocardinal, Set.compl_empty, mk_univ, mk_ord_toType] at h₁
    exact h₁.false
  rw [← mk_ord_toType κ] at hJ
  obtain ⟨e⟩ := hJ
  let c := powerCone J (ULift.{v} Bool)
  have hc := isLimitOfPreserves F (nonempty_isLimit_powerCone J (ULift.{v} Bool)).some
  let n (a : κ.ord.ToType) : CategoryTheory.ConnectedComponents J → ULift.{v} Bool :=
    fun t => ⟨decide (t = e a)⟩
  have hφ {X Y : Type v} (f : X ⟶ Y) (x : X) : (forget 𝓕).map (F.map f) (φ.inv.app X x) =
      φ.inv.app Y (f x) := congrArg (fun m => m x) (φ.inv.naturality f).symm
  have h₁ : (F.obj c.pt).conv (fun a => φ.inv.app c.pt (n a))
      (φ.inv.app c.pt fun _ => ⟨false⟩) := by
    refine conv_of_isLimit hc fun j => ConvSet.conv_of_eventually _ _ _ ?_
    have hs : {a | e a = CategoryTheory.ConnectedComponents.mk j}.Subsingleton :=
      fun a ha b hb => e.injective ((show e a = _ from ha).trans (show e b = _ from hb).symm)
    have h₂ : ∀ᶠ a in 𝓕, a ∉ {a | e a = CategoryTheory.ConnectedComponents.mk j} :=
      eventually_cocardinal_notMem_of_card_lt ((mk_le_one_iff_set_subsingleton.2 hs).trans_lt
        (one_lt_aleph0.trans_le hκ.aleph0_le))
    refine h₂.mono fun a ha => ?_
    refine (hφ _ _).trans (Eq.trans ?_ (hφ _ _).symm)
    refine congrArg _ (congrArg ULift.up (decide_eq_false fun h => ha h.symm))
  let f : c.pt ⟶ ULift.{v} Bool := ↾fun s => ⟨decide (∃ t, s t = ⟨true⟩)⟩
  have h₂ := hF _ _ (conv_map (F.map f) h₁)
  obtain ⟨a, ha⟩ := h₂.exists
  have h₃ := (hφ f _).symm.trans (ha.trans (hφ f _))
  have h₄ : f (n a) = f fun _ => ⟨false⟩ := by
    have h₅ (x : ULift.{v} Bool) : φ.hom.app _ (φ.inv.app _ x) = x :=
      congrArg (fun m => m x) (φ.inv_hom_id_app (ULift.{v} Bool))
    rw [← h₅ (f (n a)), h₃, h₅]
  have h₆ : f (n a) = ⟨true⟩ := congrArg ULift.up (decide_eq_true ⟨e a, by simp [n]⟩)
  have h₇ : f (fun _ => ⟨false⟩) = ⟨false⟩ := congrArg ULift.up (decide_eq_false (by simp))
  rw [h₆, h₇] at h₄
  exact absurd (congrArg ULift.down h₄) (by simp)

end ConvSet

/-! ## The category of sets -/

/-- The limit shapes of `D` have unbounded numbers of connected components. -/
def UnboundedLimits (D : ShapeClass.{v, t}) : Prop :=
  ∀ κ : Cardinal.{v}, ∃ k : D.LimIndex, κ ≤ #(CategoryTheory.ConnectedComponents (D.limShape k))

/-- The colimit shapes of `D` have unbounded numbers of connected components. -/
def UnboundedColimits (D : ShapeClass.{v, t}) : Prop :=
  ∀ κ : Cardinal.{v}, ∃ k : D.ColimIndex, κ ≤ #(CategoryTheory.ConnectedComponents (D.colimShape k))

theorem hasDLimits_of_size (D : ShapeClass.{v, t}) {C : Type*} [Category* C]
    [HasLimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} C] : HasDLimits D C :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

theorem isDFunctor_of_size (D : ShapeClass.{v, t}) {C C' : Type*} [Category* C] [Category* C']
    (F : C ⥤ C') [PreservesLimitsOfSize.{v, v} F] [PreservesColimitsOfSize.{v, v} F] :
    IsDFunctor D F :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- `Set` is not algebraic, for every class `D` whose limit shapes have unbounded numbers of
components, whatever the colimit shapes are. -/
theorem not_isDAlgebraic_type (D : ShapeClass.{v, t}) (hD : UnboundedLimits D) :
    ¬ IsDAlgebraic D (Type v) := by
  rintro ⟨I, i, hi⟩
  have := hasDLimits_of_size D (C := Type v)
  obtain ⟨κ₀, h₀⟩ := hi.exists_section (ULift.{v} Bool)
  obtain ⟨κ, hκ, h₁, -⟩ := Buffalo.Topos.Part06.exists_regular_ge (fun _ : PUnit => κ₀) PUnit
  obtain ⟨k, hk⟩ := hD κ
  have := hasDLimits_of_size D (C := ConvSet (cocardinal κ.ord.ToType hκ))
  obtain ⟨F, hF, h₂, ⟨φ⟩⟩ := h₀ κ (h₁ ⟨⟩) _ (ConvSet.forget (cocardinal κ.ord.ToType hκ)) _
    (isDFunctor_of_size D _) (ConvSet.isFreeClass D)
  have := hF.1 k
  exact ConvSet.no_section hκ hk F φ h₂

/-- The free objects, in the opposite category. -/
theorem isFreeClass_op {N : Type v} {𝓕 : Filter N} {κ : Cardinal.{v}} [CardinalInterFilter 𝓕 κ]
    (D : ShapeClass.{v, t}) : IsFreeClass (ConvSet.forget 𝓕).op D κ (ConvSet.Free 𝓕).op where
  iso := by
    have := (ConvSet.isFreeClass (𝓕 := 𝓕) (κ := κ) D).iso
    infer_instance
  exists_map {A B} _ hB f := by
    obtain ⟨g, hg⟩ := ConvSet.Free.exists_map (A := B.unop) (B := A.unop) hB f.unop
    exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
  exists_obj X := ⟨Opposite.op (ConvSet.disc 𝓕 X.unop), fun _ _ h => h, ⟨Iso.refl X⟩⟩
  limits k _ := by
    have := ConvSet.free_colimits (𝓕 := 𝓕) (D.limShape k)ᵒᵖ
    infer_instance
  colimits k hk := by
    have := ConvSet.free_limits (𝓕 := 𝓕) (κ := κ) (D.colimShape k)ᵒᵖ
      (hk.of_injective Opposite.unop Opposite.unop_injective)
    infer_instance

theorem le_components_op {κ : Cardinal.{v}} {J : Type v} [SmallCategory J]
    (h : κ ≤ #(CategoryTheory.ConnectedComponents J)) :
    κ ≤ #(CategoryTheory.ConnectedComponents Jᵒᵖ) := by
  refine h.trans (mk_le_of_surjective (f := Quotient.map' (s₁ := Zigzag.setoid Jᵒᵖ)
    (s₂ := Zigzag.setoid J) (Opposite.unop : Jᵒᵖ → J) fun a b h => ?_) ?_)
  · change Zigzag a.unop b.unop
    replace h : Zigzag a b := h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases h with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩
      · exact .inr ⟨a.unop⟩
      · exact .inl ⟨a.unop⟩
  · rintro ⟨j⟩
    exact ⟨CategoryTheory.ConnectedComponents.mk (Opposite.op j), rfl⟩

/-- The opposite of `Set` is not algebraic, for every class `D` whose colimit shapes have unbounded
numbers of components, whatever the limit shapes are. -/
theorem not_isDAlgebraic_type_op (D : ShapeClass.{v, t}) (hD : UnboundedColimits D) :
    ¬ IsDAlgebraic D (Type v)ᵒᵖ := by
  rintro ⟨I, i, hi⟩
  have := hasDLimits_of_size D (C := (Type v)ᵒᵖ)
  obtain ⟨κ₀, h₀⟩ := hi.exists_section (Opposite.op (ULift.{v} Bool))
  obtain ⟨κ, hκ, h₁, -⟩ := Buffalo.Topos.Part06.exists_regular_ge (fun _ : PUnit => κ₀) PUnit
  obtain ⟨k, hk⟩ := hD κ
  have := hasDLimits_of_size D (C := (ConvSet (cocardinal κ.ord.ToType hκ))ᵒᵖ)
  have := preservesLimitsOfSize_op.{v, v} (ConvSet.forget (cocardinal κ.ord.ToType hκ))
  have := preservesColimitsOfSize_op.{v, v} (ConvSet.forget (cocardinal κ.ord.ToType hκ))
  obtain ⟨F, hF, h₂, ⟨φ⟩⟩ := h₀ κ (h₁ ⟨⟩) _ (ConvSet.forget (cocardinal κ.ord.ToType hκ)).op _
    (isDFunctor_of_size D _) (isFreeClass_op D)
  have := hF.2 k
  have : PreservesLimitsOfShape (D.colimShape k)ᵒᵖ F.unop :=
    have := preservesColimitsOfShape_of_equiv (opOpEquivalence (D.colimShape k)).symm F
    preservesLimitsOfShape_unop _ F
  exact ConvSet.no_section hκ (le_components_op hk) F.unop (NatIso.unop φ).symm h₂

/-! ## Problem three for the mixed large classes -/

/-- All small limits, with the colimits of a class `D`. -/
def limitsWith (D : ShapeClass.{v, v + 1}) : ShapeClass.{v, v + 1} where
  LimIndex := Σ J : Type v, SmallCategory J
  limShape i := i.1
  limCat i := i.2
  ColimIndex := D.ColimIndex
  colimShape := D.colimShape
  colimCat := D.colimCat

/-- The discrete categories have unbounded numbers of components. -/
theorem le_components_discrete (κ : Cardinal.{v}) :
    κ ≤ #(CategoryTheory.ConnectedComponents (Discrete κ.out)) :=
  (mk_out κ).ge.trans (mk_le_of_surjective
    (f := CategoryTheory.ConnectedComponents.liftFunctor _ (𝟭 (Discrete κ.out)))
    fun x => ⟨CategoryTheory.ConnectedComponents.mk ⟨x⟩, rfl⟩)

theorem unboundedLimits_limitsWith (D : ShapeClass.{v, v + 1}) : UnboundedLimits (limitsWith D) :=
  fun κ => ⟨⟨Discrete κ.out, inferInstance⟩, le_components_discrete κ⟩

theorem unboundedColimits_finiteLimitsColimits :
    UnboundedColimits ShapeClass.finiteLimitsColimits.{v} :=
  fun κ => ⟨⟨Discrete κ.out, inferInstance⟩, le_components_discrete κ⟩

/-- For all small limits and any class of small colimits, the family `{2}` of the category of sets
satisfies condition (G) and is not basic. -/
theorem conditionG_and_not_isDBasic (D : ShapeClass.{0, 1}) :
    ConditionG (limitsWith D) (fun _ : PUnit.{1} => (Bool : Type)) ∧
      ¬ IsDBasic (limitsWith D) (fun _ : PUnit.{1} => (Bool : Type)) :=
  ⟨fun P h₁ h₂ h₃ _ => conditionG_bool P h₁ h₂ h₃ fun k => k.elim,
    fun h => not_isDAlgebraic_type _ (unboundedLimits_limitsWith D) ⟨_, _, h⟩⟩

/-- For finite limits and all small colimits, the family `{2}` of the opposite of the category of
sets satisfies condition (G) and is not basic. -/
theorem conditionG_and_not_isDBasic_op :
    ConditionG ShapeClass.finiteLimitsColimits.{0}
        (fun _ : PUnit.{1} => Opposite.op (Bool : Type)) ∧
      ¬ IsDBasic ShapeClass.finiteLimitsColimits.{0}
        (fun _ : PUnit.{1} => Opposite.op (Bool : Type)) := by
  refine ⟨fun P h₁ h₂ _ h₄ X => ?_, fun h => not_isDAlgebraic_type_op _
    unboundedColimits_finiteLimitsColimits ⟨_, _, h⟩⟩
  refine conditionG_bool P.unop inferInstance h₂ (fun ⟨J, _⟩ => ?_) (fun k => k.elim) X.unop
  have : P.IsClosedUnderColimitsOfShape Jᵒᵖ := h₄ ⟨Jᵒᵖ, inferInstance⟩
  exact inferInstanceAs (P.unop.IsClosedUnderLimitsOfShape J)

open OpenProblems.Buffalo in
/-- Problem three without hypothesis (H) has a negative answer for all small limits and any class of
small colimits, for instance the finite ones. -/
theorem not_problemThreeUnconditionalFor_limitsWith (D : ShapeClass.{0, 1}) :
    ¬ ProblemThreeUnconditionalFor (limitsWith D) := fun h =>
  have := hasDLimits_of_size (limitsWith D) (C := Type)
  (conditionG_and_not_isDBasic D).2 ((h _ _ _).2 (conditionG_and_not_isDBasic D).1)

open OpenProblems.Buffalo in
/-- Question 8.1 of the companion article, without hypothesis (H): problem three has a negative
answer for finite limits and all small colimits. -/
theorem not_problemThreeUnconditionalFor_finiteLimitsColimits :
    ¬ ProblemThreeUnconditionalFor ShapeClass.finiteLimitsColimits.{0} := fun h =>
  have := hasDLimits_of_size ShapeClass.finiteLimitsColimits.{0} (C := Typeᵒᵖ)
  conditionG_and_not_isDBasic_op.2 ((h _ _ _).2 conditionG_and_not_isDBasic_op.1)

open OpenProblems.Buffalo in
/-- The same question under hypothesis (H): it has a positive answer if and only if (H) is false for
finite limits and all small colimits, in which case it is vacuous. Whether (H) holds for this class
is not decided here. -/
theorem problemThreeFiniteLimitsColimits_iff_not_hypothesisH :
    ProblemThreeFiniteLimitsColimits.{0} ↔
      ¬ HypothesisH.{0, 1, 0, 1} ShapeClass.finiteLimitsColimits.{0} :=
  ⟨fun h hH => not_problemThreeUnconditionalFor_finiteLimitsColimits (h hH),
    fun h hH => (h hH).elim⟩

end

end Literature.Alderliefste2612_04454
