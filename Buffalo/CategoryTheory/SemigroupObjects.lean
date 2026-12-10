/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.PUnit
import Grothendieck.Attr

/-!
# Every semigroup object is a monoid only in the trivial category (Buffalo 1973, p:exactness)

In the discussion after a session of the topos course (video `PqCQM3Pcl6Q`, 8:44:36 and 8:46:26;
`docs/buffalo-topos/index.tex`, entries 31476 and 31586) the room tries examples of exactness
properties: « every monoid object is a group » is expressible by cartesian squares, and the
question is asked whether « every semigroup object is a monoid » is an exactness property. The
note on the open problems (`docs/buffalo-open/article.tex`, Problem p:exactness) answers that
the property holds only in the trivial category. This file proves it.

## Main results

* `isAssociative_fst`, `isAssociative_snd`: on every object `X`, the left-zero multiplication
  `pr₁ : X × X → X` (`x y = x`) and the right-zero multiplication `pr₂` are associative.
* `isTerminal_of_isLeftUnit_fst`: a left unit `e : 1 → X` for `pr₁` gives `𝟙 X = ! ≫ e`, so
  `X` is terminal; `isTerminal_of_isRightUnit_snd` is the mirror statement for `pr₂`.
* `everySemigroupIsMonoid_iff`: in a category with a terminal object and binary products,
  « every semigroup object has a two-sided unit » holds exactly when every object is terminal;
  `everySemigroupHasLeftUnit_iff` and `everySemigroupHasRightUnit_iff`: the same with a unit on
  one side only.
* `nonempty_equivalence_punit_of_isTrivial`: such a category is equivalent to the point.

## What « trivial » means, and what the hypothesis needs

« Trivial » is taken as `IsTrivial C`: every object is terminal. A category with a terminal
object in which every object is terminal is equivalent to `Discrete PUnit`; with finite products
the category is nonempty, so this is the only reading.

The claim of the note is correct, and needs less than it says. Only existence of a unit is used,
never its uniqueness (a two-sided unit is unique anyway), and only for one semigroup structure per
object: a left unit for `pr₁` (or a right unit for `pr₂`) on each object already forces the object
to be terminal. A unit on the wrong side is no constraint: every global element `e` is a right unit
for `pr₁` (`isRightUnit_fst`). Conversely, in the trivial category every semigroup object is a
monoid, with any `e`. So the property « every semigroup object is a monoid » is not an exactness
property in any useful sense: it singles out the trivial category.

## Implementation notes

Semigroup objects are not in Mathlib (it has monoid objects, `MonObj`, in monoidal categories).
They are written here with the chosen binary products `X ⨯ X` and terminal object `⊤_ C` of
`HasBinaryProducts` and `HasTerminal`, that is, in a category with finite products: a
multiplication `μ : X ⨯ X ⟶ X` is associative when `(μ × 1) ≫ μ = α ≫ (1 × μ) ≫ μ`, with `α` the
associator `prod.associator`, and `e : ⊤_ C ⟶ X` is a left (right) unit when
`⟨! ≫ e, 𝟙⟩ ≫ μ = 𝟙` (`⟨𝟙, ! ≫ e⟩ ≫ μ = 𝟙`).

## References

* the Buffalo lectures (1973), topos course, video `PqCQM3Pcl6Q`, 8:38:47, 8:44:36 and 8:46:26
* the note on the open problems of the Buffalo lectures (`docs/buffalo-open/article.tex`),
  Problem p:exactness
* P.-A. Jacqmin, Z. Janelidze, exactness sequents (for the first question, not formalised)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Buffalo.SemigroupObjects

variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasBinaryProducts C]

/-- A multiplication `μ : X ⨯ X ⟶ X` is associative: `(x y) z = x (y z)`, written
`(μ × 1) ≫ μ = α ≫ (1 × μ) ≫ μ` with `α : (X ⨯ X) ⨯ X ≅ X ⨯ (X ⨯ X)` the associator. A
semigroup object is an object with an associative multiplication. -/
def IsAssociative {X : C} (μ : X ⨯ X ⟶ X) : Prop :=
  prod.map μ (𝟙 X) ≫ μ = (prod.associator X X X).hom ≫ prod.map (𝟙 X) μ ≫ μ

/-- A global element `e : ⊤_ C ⟶ X` is a left unit for `μ`: `e x = x`. -/
def IsLeftUnit {X : C} (μ : X ⨯ X ⟶ X) (e : ⊤_ C ⟶ X) : Prop :=
  prod.lift (terminal.from X ≫ e) (𝟙 X) ≫ μ = 𝟙 X

/-- A global element `e : ⊤_ C ⟶ X` is a right unit for `μ`: `x e = x`. -/
def IsRightUnit {X : C} (μ : X ⨯ X ⟶ X) (e : ⊤_ C ⟶ X) : Prop :=
  prod.lift (𝟙 X) (terminal.from X ≫ e) ≫ μ = 𝟙 X

variable (C)

/-- Every semigroup object is a monoid: every associative multiplication has a two-sided unit. -/
def EverySemigroupIsMonoid : Prop :=
  ∀ (X : C) (μ : X ⨯ X ⟶ X), IsAssociative μ → ∃ e, IsLeftUnit μ e ∧ IsRightUnit μ e

/-- Every associative multiplication has a left unit. -/
def EverySemigroupHasLeftUnit : Prop :=
  ∀ (X : C) (μ : X ⨯ X ⟶ X), IsAssociative μ → ∃ e, IsLeftUnit μ e

/-- Every associative multiplication has a right unit. -/
def EverySemigroupHasRightUnit : Prop :=
  ∀ (X : C) (μ : X ⨯ X ⟶ X), IsAssociative μ → ∃ e, IsRightUnit μ e

/-- The category is trivial: every object is terminal. -/
def IsTrivial : Prop :=
  ∀ X : C, Nonempty (IsTerminal X)

variable {C}

omit [HasTerminal C] in
/-- The left-zero multiplication `x y = x` is associative. -/
theorem isAssociative_fst (X : C) : IsAssociative (prod.fst : X ⨯ X ⟶ X) := by
  simp [IsAssociative]

omit [HasTerminal C] in
/-- The right-zero multiplication `x y = y` is associative. -/
theorem isAssociative_snd (X : C) : IsAssociative (prod.snd : X ⨯ X ⟶ X) := by
  simp [IsAssociative]

/-- Every global element is a right unit for the left-zero multiplication. -/
theorem isRightUnit_fst {X : C} (e : ⊤_ C ⟶ X) : IsRightUnit prod.fst e := by
  simp [IsRightUnit]

/-- Every global element is a left unit for the right-zero multiplication. -/
theorem isLeftUnit_snd {X : C} (e : ⊤_ C ⟶ X) : IsLeftUnit prod.snd e := by
  simp [IsLeftUnit]

/-- An object `X` with a global element `e` such that `! ≫ e = 𝟙 X` is terminal. -/
noncomputable def isTerminalOfRetract {X : C} (e : ⊤_ C ⟶ X) (h : terminal.from X ≫ e = 𝟙 X) :
    IsTerminal X :=
  IsTerminal.ofUniqueHom (fun Y => terminal.from Y ≫ e) fun Y m => by
    rw [← Category.comp_id m, ← h, ← Category.assoc, terminal.comp_from]

/-- A left unit `e` for the left-zero multiplication satisfies `𝟙 X = ! ≫ e`, so `X` is
terminal. -/
theorem isTerminal_of_isLeftUnit_fst {X : C} {e : ⊤_ C ⟶ X} (h : IsLeftUnit prod.fst e) :
    Nonempty (IsTerminal X) :=
  ⟨isTerminalOfRetract e (by simpa [IsLeftUnit] using h)⟩

/-- A right unit `e` for the right-zero multiplication satisfies `𝟙 X = ! ≫ e`, so `X` is
terminal. -/
theorem isTerminal_of_isRightUnit_snd {X : C} {e : ⊤_ C ⟶ X} (h : IsRightUnit prod.snd e) :
    Nonempty (IsTerminal X) :=
  ⟨isTerminalOfRetract e (by simpa [IsRightUnit] using h)⟩

/-- If every object is terminal, every multiplication has a two-sided unit (any global element):
all the equations hold, between maps into a terminal object. -/
theorem everySemigroupIsMonoid_of_isTrivial (h : IsTrivial C) : EverySemigroupIsMonoid C :=
  fun X _ _ => (h X).elim fun hX => ⟨hX.from _, hX.hom_ext _ _, hX.hom_ext _ _⟩

/-- If every semigroup object has a left unit, the category is trivial. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem isTrivial_of_everySemigroupHasLeftUnit (h : EverySemigroupHasLeftUnit C) :
    IsTrivial C :=
  fun X => (h X _ (isAssociative_fst X)).elim fun _ he => isTerminal_of_isLeftUnit_fst he

/-- If every semigroup object has a right unit, the category is trivial. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem isTrivial_of_everySemigroupHasRightUnit (h : EverySemigroupHasRightUnit C) :
    IsTrivial C :=
  fun X => (h X _ (isAssociative_snd X)).elim fun _ he => isTerminal_of_isRightUnit_snd he

/-- **p:exactness, second question.** In a category with finite products, every semigroup object
is a monoid exactly when every object is terminal. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem everySemigroupIsMonoid_iff : EverySemigroupIsMonoid C ↔ IsTrivial C :=
  ⟨fun h => isTrivial_of_everySemigroupHasLeftUnit fun X μ hμ =>
      (h X μ hμ).elim fun e he => ⟨e, he.1⟩,
    everySemigroupIsMonoid_of_isTrivial⟩

/-- Left units alone: every semigroup object has a left unit exactly when every object is
terminal. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem everySemigroupHasLeftUnit_iff : EverySemigroupHasLeftUnit C ↔ IsTrivial C :=
  ⟨isTrivial_of_everySemigroupHasLeftUnit, fun h X μ hμ =>
    (everySemigroupIsMonoid_of_isTrivial h X μ hμ).elim fun e he => ⟨e, he.1⟩⟩

/-- Right units alone: every semigroup object has a right unit exactly when every object is
terminal. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem everySemigroupHasRightUnit_iff : EverySemigroupHasRightUnit C ↔ IsTrivial C :=
  ⟨isTrivial_of_everySemigroupHasRightUnit, fun h X μ hμ =>
    (everySemigroupIsMonoid_of_isTrivial h X μ hμ).elim fun e he => ⟨e, he.2⟩⟩

omit [HasBinaryProducts C] in
/-- A category with a terminal object in which every object is terminal is equivalent to the
point. -/
theorem nonempty_equivalence_punit_of_isTrivial (h : IsTrivial C) :
    Nonempty (C ≌ Discrete PUnit.{u + 1}) :=
  (equiv_punit_iff_unique C).2 ⟨⟨⊤_ C⟩, fun X Y =>
    (h Y).elim fun hY => ⟨⟨⟨hY.from X⟩, fun _ => hY.hom_ext _ _⟩⟩⟩

/-- **p:exactness, second question**, in the form of the note: in a category with finite
products in which every semigroup object is a monoid, every object is terminal and the category
is equivalent to the point. -/
@[buffalo "PqCQM3Pcl6Q-31586"]
theorem nonempty_equivalence_punit_of_everySemigroupIsMonoid (h : EverySemigroupIsMonoid C) :
    Nonempty (C ≌ Discrete PUnit.{u + 1}) :=
  nonempty_equivalence_punit_of_isTrivial (everySemigroupIsMonoid_iff.1 h)

end Buffalo.SemigroupObjects
