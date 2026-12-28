/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.Order.Interval.Set.InitialSeg
public import Mathlib.Order.SuccPred.Limit
import Grothendieck.Attr

/-!
# Algebraic theories relative to a class `D` of limits and colimits

The framework of the Buffalo lectures for p:representable, p:envelope and p:three (« problem
three »), as the note on the open problems (`docs/buffalo-open/article.tex`) and the companion
article on problem three (`docs/problem-three/article.tex`, §2) set it up. A class
`D = (D', D'')` of small shapes is fixed; `Cat_D` is the 2-category of categories with all
`D'`-limits and `D''`-colimits, the functors preserving them (`D`-functors) and all natural
transformations. A theory is *basic* over a set `I` of base objects if it is built from the free
`D`-envelope of `I` by a small transfinite sequence of localisations, equalisations and
adjunctions of arrows, with 2-colimits at limit stages; a category is *algebraic* if it is basic
over some set. Each free construction is given by its 2-universal property against every object
of `Cat_D`; hypothesis (H) says that they exist.

## Main definitions

* `ShapeClass`: a class `D = (D', D'')`, as two families of small categories; `ShapeClass.IsSmall`,
  and the classes `empty`, `finiteLimits`, `limits`, `colimits`, `finiteLimitsColimits`.
* `HasDLimits D C`, `IsDFunctor D F`: the objects and the 1-cells of `Cat_D`; `DFunctor D R C`
  is the hom-category `Hom_D(R, C)`.
* `IsEnvelope`, `IsDLocalisation`, `IsDEqualisation`, `IsArrowAdjunction`: the free
  constructions of Definition 2.1 of the companion article, by their universal properties.
* `IsPseudoCoconeD`, `IsBicolimitD`: pseudo-cocones in `Cat_D` over a strict diagram `Ψ` of
  categories, as functors out of the Grothendieck construction `∫ Ψ` that invert the
  cocartesian arrows, and 2-colimits in `Cat_D`; `coconeFunctor` is the pseudo-cocone of a
  strict cocone.
* `HypothesisH`: Definition 2.1 of the companion article (« problems one and two solved »).
* `BasicSequence`, `IsDBasic`, `IsDAlgebraic`: Definition 2.2 of the companion article.
* `ConditionG`: condition (G) of problem three.

## Main results

* `hasDLimits_finiteLimits_iff`, `isDFunctor_finiteLimits_iff`, `hasDLimits_limits_iff`,
  `isDFunctor_limits_iff`: for `D` the finite categories, or all small categories, the objects
  and 1-cells of `Cat_D` are the categories with finite (small) limits and the left exact
  (continuous) functors of Mathlib.
* `isEnvelope_id`, `isDLocalisation_of_isLocalization`: for the empty class, the envelope of a
  category is itself and Mathlib's localisations are localisations in `Cat_D`.
* `ConditionG.whiskerLeft_injective` (Remark 2.5 of the companion article): condition (G)
  implies that restriction `Hom_D(R, C) → C^I` is faithful.
* `IsEnvelope.conditionG`: an envelope `I → Ĩ` satisfies (G) (the stage `α = 0` of Theorem 3.2
  of the companion article).
* `IsDBasic.conditionG` (Theorem 3.2 of the companion article): basic implies (G), for every
  class `D` and without hypothesis (H); the steps are `IsStep.conditionG` (successor stages) and
  `IsBicolimitD.conditionG` (limit stages), and the induction is
  `BasicSequence.conditionG_stage`. The proof uses only the universal properties of the stages of
  the given basic sequence, tested against full subcategories of those stages.

Condition (G) for `{2} → Set` and all small limits, in the terms of this file, is
`Buffalo.RelativeLimits.conditionG_bool` in `Buffalo/CategoryTheory/ProblemThree.lean`.

## Implementation notes

* Universes. Shapes, base sets and the data of the steps are small: `Type w`. The objects of
  `Cat_D` are `C : Type u` with `[Category.{v} C]` (locally small when `w = v`), and the universal
  properties are tested against every such `C`. The problems in `OpenProblems/Buffalo.lean` take
  `w = v` and `u = v + 1`: one Grothendieck universe, small = `Type v`, large = `Type (v + 1)`.
* Universal properties are written out as essential surjectivity and full faithfulness of
  restriction (`Function.Bijective` of whiskering), not as an `IsEquivalence` of a restriction
  functor; the two agree. `Cat_D` is used through its hom-categories; no `Bicategory` instance
  is needed for the statements.
* Chains are strict functors `J ⥤ Cat`, and the stage at a limit ordinal is a 2-colimit (a
  bicolimit) of the earlier stages, tested on pseudo-cocones. Any pseudofunctor from a category
  to `Cat` is equivalent to a strict one, so strictness of the chain loses nothing.

## References

* the Buffalo lectures (1973), topos course video `PqCQM3Pcl6Q` (8:34:57, 10:03:06) and video
  `4gynb9uTEE4` (2:03:54, 2:10:23)
* the note on the open problems of the Buffalo lectures (`docs/buffalo-open/article.tex`)
* the companion article on problem three (`docs/problem-three/article.tex`), §2, §3
* Kelly's book on enriched categories, §3.5, ch. 5, 6
-/

@[expose] public section

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

/-! ## Classes of limits and colimits -/

/-- A class `D = (D', D'')` of shapes: a family of small categories `D'` (the limits) and a
family `D''` (the colimits), indexed by types in `Type t`. Large classes, such as all small
categories, have their index in `Type (w + 1)`. -/
structure ShapeClass.{w, t} where
  /-- The index of the limit shapes `D'`. -/
  LimIndex : Type t
  /-- The limit shapes. -/
  limShape : LimIndex → Type w
  /-- The category structure of each limit shape. -/
  limCat (i : LimIndex) : SmallCategory (limShape i)
  /-- The index of the colimit shapes `D''`. -/
  ColimIndex : Type t
  /-- The colimit shapes. -/
  colimShape : ColimIndex → Type w
  /-- The category structure of each colimit shape. -/
  colimCat (i : ColimIndex) : SmallCategory (colimShape i)

attribute [instance] ShapeClass.limCat ShapeClass.colimCat

universe w t w' v u v' u' v₀ u₀

namespace ShapeClass

/-- `D` is small: both families are indexed by `w`-small types. -/
def IsSmall (D : ShapeClass.{w, t}) : Prop :=
  Small.{w} D.LimIndex ∧ Small.{w} D.ColimIndex

/-- The empty class: `Cat_D` is `Cat`. -/
def empty : ShapeClass.{w, t} where
  LimIndex := PEmpty
  limShape i := i.elim
  limCat i := i.elim
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- Finite limits: `D'` the finite categories in `Type w`, `D'' = ∅`. -/
def finiteLimits : ShapeClass.{w, w + 1} where
  LimIndex := Σ (J : Type w) (_ : SmallCategory J), FinCategory J
  limShape i := i.1
  limCat i := i.2.1
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- All small limits: `D'` all the categories in `Type w`, `D'' = ∅`. -/
def limits : ShapeClass.{w, w + 1} where
  LimIndex := Σ J : Type w, SmallCategory J
  limShape i := i.1
  limCat i := i.2
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- All small colimits: `D' = ∅`, `D''` all the categories in `Type w`. -/
def colimits : ShapeClass.{w, w + 1} where
  LimIndex := PEmpty
  limShape i := i.elim
  limCat i := i.elim
  ColimIndex := Σ J : Type w, SmallCategory J
  colimShape i := i.1
  colimCat i := i.2

/-- The mixed large class of Question 8.1 of the companion article: finite limits and all small
colimits, with no exactness condition. -/
def finiteLimitsColimits : ShapeClass.{w, w + 1} where
  LimIndex := Σ (J : Type w) (_ : SmallCategory J), FinCategory J
  limShape i := i.1
  limCat i := i.2.1
  ColimIndex := Σ J : Type w, SmallCategory J
  colimShape i := i.1
  colimCat i := i.2

end ShapeClass

variable (D : ShapeClass.{w, t})

/-! ## The 2-category `Cat_D` -/

/-- `C` is an object of `Cat_D`: it has all `D'`-limits and all `D''`-colimits. -/
class HasDLimits (C : Type u) [Category.{v} C] : Prop where
  hasLimitsOfShape (i : D.LimIndex) : HasLimitsOfShape (D.limShape i) C
  hasColimitsOfShape (i : D.ColimIndex) : HasColimitsOfShape (D.colimShape i) C

/-- `F` is a `D`-functor, a 1-cell of `Cat_D`: it preserves `D'`-limits and `D''`-colimits. -/
def IsDFunctor {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E] (F : C ⥤ E) :
    Prop :=
  (∀ i, PreservesLimitsOfShape (D.limShape i) F) ∧ ∀ i, PreservesColimitsOfShape (D.colimShape i) F

/-- The hom-category `Hom_D(R, C)` of `Cat_D`: the `D`-functors and all natural
transformations. -/
abbrev DFunctor (R : Type u) [Category.{v} R] (C : Type u') [Category.{v'} C] :=
  ObjectProperty.FullSubcategory (fun F : R ⥤ C => IsDFunctor D F)

instance hasDLimits_empty (C : Type u) [Category.{v} C] : HasDLimits ShapeClass.empty.{w, t} C :=
  ⟨fun i => i.elim, fun i => i.elim⟩

lemma isDFunctor_empty {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    (F : C ⥤ E) : IsDFunctor ShapeClass.empty.{w, t} F :=
  ⟨fun i => i.elim, fun i => i.elim⟩

/-- For `D` the finite categories, the objects of `Cat_D` are the categories with finite
limits. -/
theorem hasDLimits_finiteLimits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.finiteLimits.{w} C ↔ HasFiniteLimits C := by
  constructor
  · intro h
    exact hasFiniteLimits_of_hasFiniteLimits_of_size.{w} C fun J _ hJ =>
      h.hasLimitsOfShape ⟨J, _, hJ⟩
  · intro _
    exact ⟨fun ⟨J, _, _⟩ => inferInstanceAs (HasLimitsOfShape J C), fun i => i.elim⟩

/-- For `D` the finite categories, the `D`-functors are the left exact functors. -/
theorem isDFunctor_finiteLimits_iff {C : Type u} [Category.{v} C] {E : Type u'}
    [Category.{v'} E] (F : C ⥤ E) :
    IsDFunctor ShapeClass.finiteLimits.{w} F ↔ PreservesFiniteLimits F := by
  constructor
  · intro h
    exact preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w} F fun J _ hJ =>
      h.1 ⟨J, _, hJ⟩
  · intro _
    exact ⟨fun ⟨J, _, _⟩ => inferInstanceAs (PreservesLimitsOfShape J F), fun i => i.elim⟩

/-- For `D` all small categories, the objects of `Cat_D` are the complete categories. -/
theorem hasDLimits_limits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.limits.{w} C ↔ HasLimitsOfSize.{w, w} C := by
  constructor
  · intro h
    exact ⟨fun J _ => h.hasLimitsOfShape ⟨J, _⟩⟩
  · intro _
    exact ⟨fun ⟨J, _⟩ => inferInstanceAs (HasLimitsOfShape J C), fun i => i.elim⟩

/-- For `D` all small categories, the `D`-functors are the continuous functors. -/
theorem isDFunctor_limits_iff {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    (F : C ⥤ E) : IsDFunctor ShapeClass.limits.{w} F ↔ PreservesLimitsOfSize.{w, w} F := by
  constructor
  · intro h
    exact ⟨fun {J} _ => h.1 ⟨J, _⟩⟩
  · intro _
    exact ⟨fun ⟨J, _⟩ => inferInstanceAs (PreservesLimitsOfShape J F), fun i => i.elim⟩

/-! ## The free constructions -/

section Constructions

variable {R : Type u} [Category.{v} R] {R' : Type u} [Category.{v} R']

/-- Restriction along `F : R ⥤ R'` is fully faithful on the `D`-functors `R' ⥤ C`: whiskering
by `F` is a bijection on natural transformations. -/
def WhiskerBijective {R₀ : Type u₀} [Category.{v₀} R₀] (F : R₀ ⥤ R') (C : Type u)
    [Category.{v} C] : Prop :=
  ∀ r r' : R' ⥤ C, IsDFunctor D r → IsDFunctor D r' →
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft F τ)

/-- The envelope (free `D`-completion) `j : A ⥤ Ã` of a category `A`: `Ã` is in `Cat_D` and, for
every `C` in `Cat_D`, restriction along `j` is an equivalence `Hom_D(Ã, C) → Fun(A, C)`. -/
structure IsEnvelope {A : Type u₀} [Category.{v₀} A] (j : A ⥤ R) : Prop where
  hasDLimits : HasDLimits D R
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) :
    ∃ r : R ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

/-- The localisation `F : R ⥤ R'` of `R` at a small family of arrows `s` in `Cat_D`: for every `C`
in `Cat_D`, restriction along `F` is fully faithful on `D`-functors, with essential image the
`D`-functors that invert `s`. -/
structure IsDLocalisation {κ : Type w'} (s : κ → Arrow R) (F : R ⥤ R') : Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  isIso_map (k : κ) : IsIso (F.map (s k).hom)
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C) :
    IsDFunctor D ψ → (∀ k, IsIso (ψ.map (s k).hom)) →
      ∃ r : R' ⥤ C, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D F C

/-- The equalisation `F : R ⥤ R'` of a small family of parallel pairs `f k, g k` in `Cat_D`:
restriction along `F` is fully faithful on `D`-functors, with essential image the `D`-functors
`ψ` with `ψ (f k) = ψ (g k)` for all `k`. -/
structure IsDEqualisation {κ : Type w'} {a b : κ → R} (f g : ∀ k, a k ⟶ b k) (F : R ⥤ R') :
    Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  map_eq (k : κ) : F.map (f k) = F.map (g k)
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C) :
    IsDFunctor D ψ → (∀ k, ψ.map (f k) = ψ.map (g k)) →
      ∃ r : R' ⥤ C, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D F C

/-- The adjunction of a small family of arrows `γ k : F (a k) ⟶ F (b k)` (Grothendieck's rule 3):
`D`-functors `R' ⥤ C` are the pairs of a `D`-functor `ψ : R ⥤ C` and arrows
`β k : ψ (a k) ⟶ ψ (b k)`, and transformations are those compatible with the arrows. -/
structure IsArrowAdjunction {κ : Type w'} (a b : κ → R) (F : R ⥤ R')
    (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)) : Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C)
      (β : ∀ k, ψ.obj (a k) ⟶ ψ.obj (b k)) : IsDFunctor D ψ →
    ∃ (r : R' ⥤ C) (e : F ⋙ r ≅ ψ), IsDFunctor D r ∧
      ∀ k, r.map (γ k) ≫ e.hom.app (b k) = e.hom.app (a k) ≫ β k
  injective (C : Type u) [Category.{v} C] [HasDLimits D C] (r r' : R' ⥤ C) :
    IsDFunctor D r → IsDFunctor D r' → Function.Injective (fun τ : r ⟶ r' => whiskerLeft F τ)
  surjective (C : Type u) [Category.{v} C] [HasDLimits D C] (r r' : R' ⥤ C)
      (σ : F ⋙ r ⟶ F ⋙ r') : IsDFunctor D r → IsDFunctor D r' →
    (∀ k, r.map (γ k) ≫ σ.app (b k) = σ.app (a k) ≫ r'.map (γ k)) →
      ∃ τ : r ⟶ r', whiskerLeft F τ = σ

/-- A step of a basic sequence: a localisation, an equalisation or an adjunction of arrows,
with data indexed by a small type. -/
def IsStep (F : R ⥤ R') : Prop :=
  (∃ (κ : Type w) (s : κ → Arrow R), IsDLocalisation D s F) ∨
  (∃ (κ : Type w) (a b : κ → R) (f g : ∀ k, a k ⟶ b k), IsDEqualisation D f g F) ∨
  ∃ (κ : Type w) (a b : κ → R) (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
    IsArrowAdjunction D a b F γ

end Constructions

/-! ## 2-colimits in `Cat_D` -/

section Bicolimits

variable {K : Type*} [Category K] (Ψ : K ⥤ Cat.{v, u})

/-- A pseudo-cocone in `Cat_D` over the strict diagram `Ψ`, with vertex `X`: a functor from the
Grothendieck construction `∫ Ψ` that inverts the cocartesian arrows and is a `D`-functor on
each fibre. Natural transformations between such functors are the modifications. -/
def IsPseudoCoconeD {X : Type u'} [Category.{v'} X] (G : Grothendieck Ψ ⥤ X) : Prop :=
  (∀ {x y : Grothendieck Ψ} (f : x ⟶ y), IsIso f.fiber → IsIso (G.map f)) ∧
    ∀ k, IsDFunctor D (Grothendieck.ι Ψ k ⋙ G)

/-- The pseudo-cocone `G` with vertex `X` is a 2-colimit in `Cat_D`: `X` is in `Cat_D` and, for
every `C` in `Cat_D`, composition with `G` is an equivalence from `Hom_D(X, C)` to the
pseudo-cocones with vertex `C`. -/
structure IsBicolimitD (X : Type u) [Category.{v} X] (G : Grothendieck Ψ ⥤ X) : Prop where
  hasDLimits : HasDLimits D X
  isPseudoCocone : IsPseudoCoconeD D Ψ G
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G' : Grothendieck Ψ ⥤ C) :
    IsPseudoCoconeD D Ψ G' → ∃ r : X ⥤ C, IsDFunctor D r ∧ Nonempty (G ⋙ r ≅ G')
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D G C

/-- The projection `∫ (const X) ⥤ X` of the Grothendieck construction of a constant diagram. -/
def constProj (X : Cat.{v, u}) : Grothendieck ((Functor.const K).obj X) ⥤ X where
  obj p := p.fiber
  map f := f.fiber
  map_id _ := rfl
  map_comp _ _ := by simp

/-- The pseudo-cocone `∫ Ψ ⥤ c.pt` of a strict cocone `c` over `Ψ` in `Cat`: `(k, x) ↦ c_k x`. -/
def coconeFunctor (c : Cocone Ψ) : Grothendieck Ψ ⥤ c.pt :=
  Grothendieck.map c.ι ⋙ constProj c.pt

end Bicolimits

/-! ## Hypothesis (H) -/

/-- **Hypothesis (H)** (Definition 2.1 of the companion article; « problems one and two
solved », video `4gynb9uTEE4`, 2:04:30): the free constructions exist in `Cat_D`, for small
data: envelopes of small categories, localisations, equalisations, adjunctions of arrows,
2-colimits of small well-ordered chains and 2-pushouts. -/
structure HypothesisH : Prop where
  envelope (A : Type w) [SmallCategory A] :
    ∃ (R : Type u) (_ : Category.{v} R) (j : A ⥤ R), IsEnvelope D j
  localisation (R : Type u) [Category.{v} R] [HasDLimits D R] (κ : Type w) (s : κ → Arrow R) :
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R'), IsDLocalisation D s F
  equalisation (R : Type u) [Category.{v} R] [HasDLimits D R] (κ : Type w) (a b : κ → R)
      (f g : ∀ k, a k ⟶ b k) :
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R'), IsDEqualisation D f g F
  arrowAdjunction (R : Type u) [Category.{v} R] [HasDLimits D R] (κ : Type w) (a b : κ → R) :
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R') (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
      IsArrowAdjunction D a b F γ
  chain (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
      (Φ : J ⥤ Cat.{v, u}) : (∀ j, HasDLimits D (Φ.obj j)) →
      (∀ {j j' : J} (f : j ⟶ j'), IsDFunctor D (Φ.map f).toFunctor) →
    ∃ (X : Type u) (_ : Category.{v} X) (G : Grothendieck Φ ⥤ X), IsBicolimitD D Φ X G
  pushout (Φ : WalkingSpan ⥤ Cat.{v, u}) : (∀ j, HasDLimits D (Φ.obj j)) →
      (∀ {j j' : WalkingSpan} (f : j ⟶ j'), IsDFunctor D (Φ.map f).toFunctor) →
    ∃ (X : Type u) (_ : Category.{v} X) (G : Grothendieck Φ ⥤ X), IsBicolimitD D Φ X G

/-! ## Basic and algebraic -/

section Basic

variable {I : Type w} {R : Type u} [Category.{v} R]

/-- 4gynb9uTEE4-7240 (2:00:40) [def]
A basic sequence for `i : I → R` (Definition 2.2 of the companion article): a strict chain
`(R_α)_{α ∈ J}` in `Cat_D` indexed by a small well-order with a top element, starting at the
envelope of the discrete category `I`, whose successor steps are steps (`IsStep`) and whose stage
at each limit element is the 2-colimit in `Cat_D` of the earlier stages, with an equivalence
`R_top ≌ R` under which `I → R_⊥ → R_top → R` is isomorphic to `i`. -/
@[buffalo "4gynb9uTEE4-7240"]
structure BasicSequence (i : I → R) where
  /-- The well-ordered index of the sequence. -/
  J : Type w
  [linearOrder : LinearOrder J]
  [orderBot : OrderBot J]
  [orderTop : OrderTop J]
  [succOrder : SuccOrder J]
  [wellFoundedLT : WellFoundedLT J]
  /-- The chain `α ↦ R_α`. -/
  Φ : J ⥤ Cat.{v, u}
  hasDLimits (j : J) : HasDLimits D (Φ.obj j)
  isDFunctor {j j' : J} (f : j ⟶ j') : IsDFunctor D (Φ.map f).toFunctor
  /-- The functor from `I` to the first stage. -/
  base : Discrete I ⥤ Φ.obj ⊥
  isEnvelope : IsEnvelope D base
  isStep (j : J) (hj : ¬ IsMax j) : IsStep D (Φ.map (homOfLE (Order.le_succ j))).toFunctor
  isBicolimit (j : J) (hj : Order.IsSuccLimit j) :
    IsBicolimitD D _ (Φ.obj j) (coconeFunctor _ ((Set.principalSegIio j).cocone Φ))
  /-- The last stage is `R`. -/
  equiv : Φ.obj ⊤ ≌ R
  compat : Nonempty (base ⋙ (Φ.map (homOfLE bot_le)).toFunctor ⋙ equiv.functor ≅
    Discrete.functor i)

/-- `i : I → R` is basic: it has a basic sequence. -/
def IsDBasic (i : I → R) : Prop :=
  Nonempty (BasicSequence D i)

variable (R) in
/-- PqCQM3Pcl6Q-33783 (9:23:03) [def] `R` is algebraic: some map from a small set to `R` is basic,
that is, `R` is obtained from the envelope of a small set by a transfinite sequence of steps. -/
@[buffalo "PqCQM3Pcl6Q-33783"]
def IsDAlgebraic : Prop :=
  ∃ (I' : Type w) (i : I' → R), IsDBasic D i

/-- **Condition (G)** of problem three: every strictly full subcategory of `R` that contains the
image of `i` and is closed under `D'`-limits and `D''`-colimits is `R` itself. -/
def ConditionG (i : I → R) : Prop :=
  ∀ P : ObjectProperty R, P.IsClosedUnderIsomorphisms → (∀ x, P (i x)) →
    (∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k)) →
    (∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) → ∀ X, P X

end Basic

/-! ## Sanity checks -/

/-- For the empty class, every category is its own envelope. -/
theorem isEnvelope_id (A : Type u) [Category.{v} A] :
    IsEnvelope ShapeClass.empty.{w, t} (𝟭 A) where
  hasDLimits := inferInstance
  exists_lift _ _ _ G := ⟨G, isDFunctor_empty G, ⟨Functor.leftUnitor G⟩⟩
  bijective _ _ _ r r' _ _ :=
    ⟨fun τ τ' h => by ext X; exact congrArg (fun σ => NatTrans.app σ X) h,
      fun σ => ⟨σ, rfl⟩⟩

/-- For the empty class, Mathlib's localisations are the localisations in `Cat_D`. -/
theorem isDLocalisation_of_isLocalization {R : Type u} [Category.{v} R] {R' : Type u}
    [Category.{v} R'] {κ : Type w'} (s : κ → Arrow R) (L : R ⥤ R')
    [L.IsLocalization (MorphismProperty.ofHoms fun k => (s k).hom)] :
    IsDLocalisation ShapeClass.empty.{w, t} s L where
  hasDLimits := inferInstance
  isDFunctor := isDFunctor_empty L
  isIso_map k := Localization.inverts L (MorphismProperty.ofHoms fun k => (s k).hom) (s k).hom
    (MorphismProperty.ofHoms.mk k)
  exists_lift _ _ _ ψ _ hψ := by
    have hW : (MorphismProperty.ofHoms fun k => (s k).hom).IsInvertedBy ψ := by
      rintro _ _ _ ⟨k⟩
      exact hψ k
    exact ⟨Localization.lift ψ hW L, isDFunctor_empty _, ⟨Localization.fac ψ hW L⟩⟩
  bijective C _ _ r r' _ _ :=
    ⟨fun τ τ' h => (Localization.whiskeringLeftFunctor' L
        (MorphismProperty.ofHoms fun k => (s k).hom) C).map_injective h,
      fun σ => ⟨(Localization.whiskeringLeftFunctor' L
        (MorphismProperty.ofHoms fun k => (s k).hom) C).preimage σ,
        (Localization.whiskeringLeftFunctor' L
          (MorphismProperty.ofHoms fun k => (s k).hom) C).map_preimage σ⟩⟩

section ConditionG

variable {I : Type w} {R : Type u} [Category.{v} R]

/-- **Remark 2.5 of the companion article.** Condition (G) implies that restriction
`Hom_D(R, C) → C^I` is faithful: two transformations of `D`-functors that agree on the image of
`I` are equal. -/
theorem ConditionG.whiskerLeft_injective {i : I → R} (hi : ConditionG D i) {C : Type u'}
    [Category.{v'} C] {ψ ψ' : R ⥤ C} (hψ : IsDFunctor D ψ) (hψ' : IsDFunctor D ψ')
    {σ τ : ψ ⟶ ψ'} (h : ∀ x, σ.app (i x) = τ.app (i x)) : σ = τ := by
  let P : ObjectProperty R := fun X => σ.app X = τ.app X
  have hiso : P.IsClosedUnderIsomorphisms := ⟨fun {X Y} e (hX : σ.app X = τ.app X) => by
    change σ.app Y = τ.app Y
    rw [← cancel_epi (ψ.map e.hom), σ.naturality, τ.naturality, hX]⟩
  have hlim (k : D.LimIndex) : P.IsClosedUnderLimitsOfShape (D.limShape k) := by
    refine ⟨fun X ⟨p⟩ => ?_⟩
    have := hψ'.1 k
    let hc := isLimitOfPreserves ψ' p.isLimit
    refine hc.hom_ext fun j => ?_
    change σ.app X ≫ ψ'.map (p.π.app j) = τ.app X ≫ ψ'.map (p.π.app j)
    rw [← σ.naturality, ← τ.naturality, show σ.app (p.diag.obj j) = τ.app (p.diag.obj j) from
      p.prop_diag_obj j]
  have hcolim (k : D.ColimIndex) : P.IsClosedUnderColimitsOfShape (D.colimShape k) := by
    refine ⟨fun X ⟨p⟩ => ?_⟩
    have := hψ.2 k
    let hc := isColimitOfPreserves ψ p.isColimit
    refine hc.hom_ext fun j => ?_
    have e₁ := σ.naturality (p.ι.app j)
    have e₂ := τ.naturality (p.ι.app j)
    dsimp at e₁ e₂ ⊢
    rw [e₁, e₂, show σ.app (p.diag.obj j) = τ.app (p.diag.obj j) from p.prop_diag_obj j]
  ext X
  exact hi P hiso h hlim hcolim X

lemma isDFunctor_id (C : Type u) [Category.{v} C] : IsDFunctor D (𝟭 C) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

lemma IsDFunctor.comp {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    {E' : Type u₀} [Category.{v₀} E'] {F : C ⥤ E} {G : E ⥤ E'} (hF : IsDFunctor D F)
    (hG : IsDFunctor D G) : IsDFunctor D (F ⋙ G) :=
  ⟨fun i => have := hF.1 i; have := hG.1 i; inferInstance,
    fun i => have := hF.2 i; have := hG.2 i; inferInstance⟩

/-- **The envelope satisfies (G)** (Theorem 3.2 of the companion article, the stage `α = 0`): a
replete full subcategory of the envelope `Ĩ` of `I` that contains `I` and is closed under
`D`-limits and `D`-colimits is all of `Ĩ`. -/
theorem IsEnvelope.conditionG {j : Discrete I ⥤ R} (hj : IsEnvelope D j) :
    ConditionG D (fun x => j.obj ⟨x⟩) := by
  intro P hiso hI hlim hcolim X
  have hR := hj.hasDLimits
  have : HasDLimits D P.FullSubcategory :=
    ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
      fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩
  have hι : IsDFunctor D P.ι :=
    ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
      fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩
  obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift P.FullSubcategory (P.lift j fun ⟨x⟩ => hI x)
  have hrι : IsDFunctor D (r ⋙ P.ι) := hr.comp D hι
  let e' : j ⋙ r ⋙ P.ι ≅ j ⋙ 𝟭 R :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e P.ι ≪≫ P.liftCompιIso j _ ≪≫
      (Functor.rightUnitor j).symm
  obtain ⟨α, hα⟩ := (hj.bijective R _ _ hrι (isDFunctor_id D R)).2 e'.hom
  obtain ⟨β, hβ⟩ := (hj.bijective R _ _ (isDFunctor_id D R) hrι).2 e'.inv
  dsimp only at hα hβ
  have hαβ : α ≫ β = 𝟙 _ := (hj.bijective R _ _ hrι hrι).1 (by
    change whiskerLeft j (α ≫ β) = whiskerLeft j (𝟙 _)
    rw [whiskerLeft_comp, hα, hβ, e'.hom_inv_id, whiskerLeft_id'])
  have hβα : β ≫ α = 𝟙 _ := (hj.bijective R _ _ (isDFunctor_id D R) (isDFunctor_id D R)).1 (by
    change whiskerLeft j (β ≫ α) = whiskerLeft j (𝟙 _)
    rw [whiskerLeft_comp, hα, hβ, e'.inv_hom_id, whiskerLeft_id'])
  exact P.prop_of_iso ⟨α.app X, β.app X, congrArg (fun τ => NatTrans.app τ X) hαβ,
    congrArg (fun τ => NatTrans.app τ X) hβα⟩ (r.obj X).property

end ConditionG

/-! ## Basic implies (G) -/

section BasicConditionG

variable {R : Type u} [Category.{v} R]

/-- Condition (G) depends on the objects `i x` only up to isomorphism. -/
lemma ConditionG.of_iso {I : Type w} {i i' : I → R} (hi : ConditionG D i)
    (e : ∀ x, i x ≅ i' x) : ConditionG D i' :=
  fun P _ hI hlim hcolim X => hi P inferInstance (fun x => P.prop_of_iso (e x).symm (hI x))
    hlim hcolim X

/-- Condition (G) is carried along an equivalence. -/
lemma ConditionG.map_equivalence {R' : Type u'} [Category.{v'} R'] {I : Type w} {i : I → R}
    (hi : ConditionG D i) (E : R ≌ R') : ConditionG D (fun x => E.functor.obj (i x)) := by
  intro P _ hI hlim hcolim X
  have hP : ∀ Y, P (E.functor.obj Y) := hi (P.inverseImage E.functor) inferInstance hI
    (fun k => have := hlim k; inferInstance) (fun k => have := hcolim k; inferInstance)
  exact P.prop_of_iso (E.counitIso.app X) (hP _)

lemma IsDFunctor.of_iso {X : Type u'} [Category.{v'} X] {Y : Type u₀} [Category.{v₀} Y]
    {F F' : X ⥤ Y} (e : F ≅ F') (h : IsDFunctor D F) : IsDFunctor D F' :=
  ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_natIso e,
    fun k => have := h.2 k; preservesColimitsOfShape_of_natIso e⟩

/-- A functor into a full subcategory is a `D`-functor as soon as its composite with the
inclusion is one: the fully faithful inclusion reflects limits and colimits. -/
lemma isDFunctor_of_comp_ι {X : Type u'} [Category.{v'} X] {P : ObjectProperty R}
    {F : X ⥤ P.FullSubcategory} (h : IsDFunctor D (F ⋙ P.ι)) : IsDFunctor D F :=
  ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_reflects_of_preserves F P.ι,
    fun k => have := h.2 k; preservesColimitsOfShape_of_reflects_of_preserves F P.ι⟩

lemma isDFunctor_lift {X : Type u'} [Category.{v'} X] (P : ObjectProperty R) {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) (hF : IsDFunctor D F) : IsDFunctor D (P.lift F hP) :=
  isDFunctor_of_comp_ι D (hF.of_iso D (P.liftCompιIso F hP).symm)

lemma hasDLimits_fullSubcategory [hR : HasDLimits D R] (P : ObjectProperty R)
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) :
    HasDLimits D P.FullSubcategory :=
  ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
    fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩

lemma isDFunctor_ι [hR : HasDLimits D R] (P : ObjectProperty R)
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) : IsDFunctor D P.ι :=
  ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
    fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩

/-- If restriction along `F` is fully faithful on the `D`-functors `R ⥤ R`, two `D`-functors
`R ⥤ R` that are isomorphic after restriction along `F` are isomorphic. -/
lemma WhiskerBijective.nonempty_iso {R₀ : Type u₀} [Category.{v₀} R₀] {F : R₀ ⥤ R}
    (hF : WhiskerBijective D F R) {G H : R ⥤ R} (hG : IsDFunctor D G) (hH : IsDFunctor D H)
    (e : F ⋙ G ≅ F ⋙ H) : Nonempty (G ≅ H) := by
  obtain ⟨α, hα⟩ := (hF G H hG hH).2 e.hom
  obtain ⟨β, hβ⟩ := (hF H G hH hG).2 e.inv
  dsimp only at hα hβ
  refine ⟨⟨α, β, (hF G G hG hG).1 ?_, (hF H H hH hH).1 ?_⟩⟩
  · change whiskerLeft F (α ≫ β) = whiskerLeft F (𝟙 G)
    rw [whiskerLeft_comp, hα, hβ, e.hom_inv_id, whiskerLeft_id']
  · change whiskerLeft F (β ≫ α) = whiskerLeft F (𝟙 H)
    rw [whiskerLeft_comp, hα, hβ, e.inv_hom_id, whiskerLeft_id']

/-- The same for an adjunction of arrows, whose universal property only reaches the
isomorphisms compatible with the adjoined arrows. -/
lemma IsArrowAdjunction.nonempty_iso [HasDLimits D R] {R₀ : Type u} [Category.{v} R₀]
    {κ : Type w'} {a b : κ → R₀} {F : R₀ ⥤ R} {γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)}
    (hF : IsArrowAdjunction D a b F γ) {G H : R ⥤ R} (hG : IsDFunctor D G)
    (hH : IsDFunctor D H) (e : F ⋙ G ≅ F ⋙ H)
    (he : ∀ k, G.map (γ k) ≫ e.hom.app (b k) = e.hom.app (a k) ≫ H.map (γ k)) :
    Nonempty (G ≅ H) := by
  have he' (k : κ) : H.map (γ k) ≫ e.inv.app (b k) = e.inv.app (a k) ≫ G.map (γ k) := by
    rw [← cancel_epi (e.hom.app (a k)), ← reassoc_of% (he k)]
    simp
  obtain ⟨α, hα⟩ := hF.surjective R G H e.hom hG hH he
  obtain ⟨β, hβ⟩ := hF.surjective R H G e.inv hH hG he'
  refine ⟨⟨α, β, hF.injective R G G hG hG ?_, hF.injective R H H hH hH ?_⟩⟩
  · change whiskerLeft F (α ≫ β) = whiskerLeft F (𝟙 G)
    rw [whiskerLeft_comp, hα, hβ, e.hom_inv_id, whiskerLeft_id']
  · change whiskerLeft F (β ≫ α) = whiskerLeft F (𝟙 H)
    rw [whiskerLeft_comp, hα, hβ, e.inv_hom_id, whiskerLeft_id']

/-- The iso `F ⋙ (r ⋙ P.ι) ≅ F ⋙ 𝟭 R` given by an iso `F ⋙ r ≅ P.lift F hP`. -/
def liftIso {X : Type u'} [Category.{v'} X] {P : ObjectProperty R} {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) {r : R ⥤ P.FullSubcategory} (e : F ⋙ r ≅ P.lift F hP) :
    F ⋙ r ⋙ P.ι ≅ F ⋙ 𝟭 R :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e P.ι ≪≫ P.liftCompιIso F hP ≪≫
    (Functor.rightUnitor F).symm

@[simp]
lemma liftIso_hom_app {X : Type u'} [Category.{v'} X] {P : ObjectProperty R} {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) {r : R ⥤ P.FullSubcategory} (e : F ⋙ r ≅ P.lift F hP) (Y : X) :
    (liftIso hP e).hom.app Y = P.ι.map (e.hom.app Y) := by
  simp [liftIso, ObjectProperty.liftCompιIso]

/-- The successor step of « basic implies (G) »: if `i₀ : I → R₀` satisfies (G) and `F : R₀ ⥤ R`
is a localisation, an equalisation or an adjunction of arrows, then `F ∘ i₀` satisfies (G). -/
theorem IsStep.conditionG [HasDLimits D R] {R₀ : Type u} [Category.{v} R₀] {I : Type w}
    {i₀ : I → R₀} (hi : ConditionG D i₀) {F : R₀ ⥤ R} (hF : IsStep D F) :
    ConditionG D (fun x => F.obj (i₀ x)) := by
  intro P _ hI hlim hcolim X
  have hFD : IsDFunctor D F := by
    rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
  have hP : ∀ Y, P (F.obj Y) := hi (P.inverseImage F) inferInstance hI
    (fun k => have := hlim k; have := hFD.1 k; inferInstance)
    (fun k => have := hcolim k; have := hFD.2 k; inferInstance)
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hι := isDFunctor_ι D P hlim hcolim
  have hψ := isDFunctor_lift D P hP hFD
  have key : ∀ r : R ⥤ P.FullSubcategory, Nonempty (r ⋙ P.ι ≅ 𝟭 R) → P X :=
    fun r ⟨e⟩ => P.prop_of_iso (e.app X) (r.obj X).property
  rcases hF with ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) hψ fun k =>
      (isIso_iff_of_reflects_iso _ P.ι).1 (h.isIso_map k)
    exact key r ((h.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
      (liftIso hP e))
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) hψ fun k =>
      P.ι.map_injective (h.map_eq k)
    exact key r ((h.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
      (liftIso hP e))
  · let β (k : κ) : (P.lift F hP).obj (a k) ⟶ (P.lift F hP).obj (b k) :=
      P.fullyFaithfulι.preimage (γ k)
    obtain ⟨r, e, hr, he⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) β hψ
    refine key r (h.nonempty_iso D (hr.comp D hι) (isDFunctor_id D R) (liftIso hP e) ?_)
    intro k
    have := congrArg P.ι.map (he k)
    simp only [Functor.map_comp] at this
    simpa [β] using this

/-- The limit stage of « basic implies (G) »: if `G : ∫ Ψ ⥤ R` is a 2-colimit in `Cat_D` and,
on each fibre `Ψ k`, a family `i' k : I → Ψ k` satisfies (G) and is carried by `G` to `i` up to
isomorphism, then `i` satisfies (G). -/
theorem IsBicolimitD.conditionG {K : Type*} [Category K] {Ψ : K ⥤ Cat.{v, u}}
    {G : Grothendieck Ψ ⥤ R} (hG : IsBicolimitD D Ψ R G) {I : Type w} {i : I → R}
    (i' : ∀ k, I → Ψ.obj k) (hi' : ∀ k, ConditionG D (i' k))
    (e : ∀ k x, G.obj ⟨k, i' k x⟩ ≅ i x) : ConditionG D i := by
  intro P _ hI hlim hcolim X
  have := hG.hasDLimits
  have hP : ∀ p, P (G.obj p) := by
    rintro ⟨k, y⟩
    have hk := hG.isPseudoCocone.2 k
    exact hi' k (P.inverseImage (Grothendieck.ι Ψ k ⋙ G)) inferInstance
      (fun x => P.prop_of_iso (e k x).symm (hI x))
      (fun k' => have := hlim k'; have := hk.1 k'; inferInstance)
      (fun k' => have := hcolim k'; have := hk.2 k'; inferInstance) y
  have hι := isDFunctor_ι D P hlim hcolim
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hG' : IsPseudoCoconeD D Ψ (P.lift G hP) := by
    refine ⟨fun f hf => ?_, fun k => isDFunctor_of_comp_ι D ?_⟩
    · have : IsIso (P.ι.map ((P.lift G hP).map f)) := hG.isPseudoCocone.1 f hf
      exact isIso_of_reflects_iso _ P.ι
    · exact (hG.isPseudoCocone.2 k).of_iso D
        (isoWhiskerLeft _ (P.liftCompιIso G hP).symm ≪≫ (Functor.associator _ _ _).symm)
  obtain ⟨r, hr, ⟨e'⟩⟩ := hG.exists_lift P.FullSubcategory (P.lift G hP) hG'
  obtain ⟨f⟩ := (hG.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
    (liftIso hP e')
  exact P.prop_of_iso (f.app X) (r.obj X).property

lemma obj_map_comp_eq {J : Type*} [Preorder J] (Φ : J ⥤ Cat.{v, u}) {a b c : J} (h₁ : a ⟶ b)
    (h₂ : b ⟶ c) (h : a ⟶ c) (y : Φ.obj a) :
    (Φ.map h₂).toFunctor.obj ((Φ.map h₁).toFunctor.obj y) = (Φ.map h).toFunctor.obj y := by
  rw [Subsingleton.elim h (h₁ ≫ h₂), Φ.map_comp, Cat.Hom.comp_toFunctor]
  rfl

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {D} {I : Type w} {i : I → R} (s : BasicSequence D i)

/-- The image of the base in the stage `j`. -/
def stage (j : s.J) (x : I) : s.Φ.obj j :=
  (s.Φ.map (homOfLE bot_le : ⊥ ⟶ j)).toFunctor.obj (s.base.obj ⟨x⟩)

/-- Every stage of a basic sequence satisfies (G) (the induction of Theorem 3.2 of the companion
article). -/
theorem conditionG_stage (j : s.J) : ConditionG D (s.stage j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    refine (s.isEnvelope.conditionG D).of_iso D fun x => eqToIso ?_
    simp [stage]
  | succ j hj ih =>
    have := s.hasDLimits (Order.succ j)
    refine (IsStep.conditionG D (R := s.Φ.obj (Order.succ j)) ih (s.isStep j hj)).of_iso D
      fun x => eqToIso (obj_map_comp_eq _ _ _ _ _)
  | isSuccLimit j hj ih =>
    refine IsBicolimitD.conditionG D (s.isBicolimit j hj) (fun k => s.stage k.val)
      (fun k => ih k.val k.property) fun k x => eqToIso ?_
    exact obj_map_comp_eq _ _ _ _ _

include s in
/-- **Basic implies (G)** (Theorem 3.2 of the companion article), with no hypothesis (H): the
proof uses only the universal properties of the stages of the given basic sequence. -/
theorem conditionG : ConditionG D i := by
  obtain ⟨e⟩ := s.compat
  exact ((s.conditionG_stage ⊤).map_equivalence D s.equiv).of_iso D fun x => e.app ⟨x⟩

end BasicSequence

/-- PqCQM3Pcl6Q-33898 (9:24:58) [prop, partial] **Basic implies (G)**, for every class `D`, without
hypothesis (H): the category `R` which represents an algebraic theory is generated by the image of
a small set. That the theory is representable is here part of the definition of « algebraic ». -/
@[buffalo "PqCQM3Pcl6Q-33898"]
theorem IsDBasic.conditionG {I : Type w} {i : I → R} (hi : IsDBasic D i) : ConditionG D i :=
  hi.some.conditionG

end BasicConditionG

end Buffalo.RelativeLimits
