/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness properties as factorisation conditions

The first question of p:exactness of the Buffalo lectures (topos course, video `PqCQM3Pcl6Q`,
8:38:47 and 8:46:26): can every exactness property of a category `C` be written as « every
`D`-functor `I → C` factors through a given `D`-functor `I → I'` »? The formal counterpart is the
notion of exactness sequent of Jacqmin and Janelidze (Adv. Math. 377 (2021), 107484, § 1): a
sketch is a graph with commutativity conditions and finite limit and colimit conditions; an
exactness sequent `∅ ⊆ A ⊆ B` holds in `C` when every `A`-structure in `C` extends along the
inclusion to a `B`-structure (for a constructible inclusion, up to isomorphism, their Lemma 1.4).

This file sets up that notion and proves the two facts used to state the question:

* a standard instance: « `C` has a terminal object » is a factorisation condition
  (`terminalSequent`, `terminalSequent_holds_iff`);
* the obstruction to the literal reading: every factorisation condition holds in the trivial
  category (`Sequent.holds_of_forall_isTerminal`, `IsFactorisationProperty.trivialCat`), so a
  property invariant under equivalence that fails in the trivial category, such as « `C` has an
  object that is not terminal », is not one (`not_isFactorisationProperty_hasNonterminal`,
  `not_forall_isFactorisationProperty`).

## Choices

* A sketch is written with a small category in place of a graph with commutativity conditions:
  structures of a graph with commutativity conditions in `C` are the functors from the category it
  presents. The designated cones and cocones are over small diagrams; Jacqmin and Janelidze take
  finite graphs and finite diagrams, Grothendieck an arbitrary class `D` of shapes. Finiteness is
  not imposed: every sequent of theirs is one of ours, and the instances below are finite.
* A sequent is a functor `u : A → B` carrying the designated cones and cocones of `A` to designated
  ones of `B` (Grothendieck's `D`-functor `I → I'`, Jacqmin and Janelidze's inclusion `β`), with
  empty base sketch `X = ∅` (properties of the category, not of an internal structure). It holds
  in `E` when every model `G` of `A` in `E` is isomorphic to `u ⋙ H` for a model `H` of `B`
  (Lemma 1.4 (iii) of Jacqmin and Janelidze).
* The universes are `w` for the sketches and `u`, `v` for the categories tested.

## Main definitions

* `SketchCone`, `SketchCocone`: a designated (co)cone of a small category.
* `Sketch`: a small category with sets of designated cones and cocones.
* `Sketch.IsModel`: a functor sending the designated cones to limit cones and the designated
  cocones to colimit cocones.
* `Sequent`, `Sequent.Holds`: a factorisation condition and its validity in a category.
* `IsFactorisationProperty`: a property of categories equivalent to a set of factorisation
  conditions.
* `TrivialCat`: the category with one object and one morphism, in any universes.

## References

* the Buffalo lectures (1973), topos course, video `PqCQM3Pcl6Q`, 8:38:47 and 8:46:26
* P.-A. Jacqmin, Z. Janelidze, On stability of exactness properties under the pro-completion,
  Adv. Math. 377 (2021), 107484, § 1 (exactness sequents; Example 1.11 for regularity)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace Buffalo.Exactness

/-- A designated cone of a small category `S`: a small diagram `K : J ⥤ S` and a cone over it. -/
structure SketchCone (S : Type w) [SmallCategory S] where
  /-- The shape of the diagram. -/
  J : Type w
  /-- The shape is a small category. -/
  [cat : SmallCategory J]
  /-- The diagram. -/
  K : J ⥤ S
  /-- The cone. -/
  cone : Cone K

/-- A designated cocone of a small category `S`: a small diagram `K : J ⥤ S` and a cocone under
it. -/
structure SketchCocone (S : Type w) [SmallCategory S] where
  /-- The shape of the diagram. -/
  J : Type w
  /-- The shape is a small category. -/
  [cat : SmallCategory J]
  /-- The diagram. -/
  K : J ⥤ S
  /-- The cocone. -/
  cocone : Cocone K

attribute [instance] SketchCone.cat SketchCocone.cat

/-- The image of a designated cone under a functor. -/
def SketchCone.map {S T : Type w} [SmallCategory S] [SmallCategory T] (F : S ⥤ T)
    (c : SketchCone S) : SketchCone T :=
  ⟨c.J, c.K ⋙ F, F.mapCone c.cone⟩

/-- The image of a designated cocone under a functor. -/
def SketchCocone.map {S T : Type w} [SmallCategory S] [SmallCategory T] (F : S ⥤ T)
    (c : SketchCocone S) : SketchCocone T :=
  ⟨c.J, c.K ⋙ F, F.mapCocone c.cocone⟩

/-- A sketch: a small category with a set of designated cones and a set of designated cocones
(limit and colimit conditions, in the words of Jacqmin and Janelidze). -/
structure Sketch where
  /-- The underlying small category (the graph with its commutativity conditions). -/
  obj : Type w
  /-- The category structure. -/
  [cat : SmallCategory obj]
  /-- The designated cones, to be sent to limit cones. -/
  cones : Set (SketchCone obj)
  /-- The designated cocones, to be sent to colimit cocones. -/
  cocones : Set (SketchCocone obj)

attribute [instance] Sketch.cat

/-- A model (structure) of the sketch `S` in `E`: a functor sending every designated cone to a
limit cone and every designated cocone to a colimit cocone. -/
def Sketch.IsModel (S : Sketch.{w}) {E : Type u} [Category.{v} E] (F : S.obj ⥤ E) : Prop :=
  (∀ c ∈ S.cones, Nonempty (IsLimit (F.mapCone c.cone))) ∧
    ∀ c ∈ S.cocones, Nonempty (IsColimit (F.mapCocone c.cocone))

/-- A factorisation condition (exactness sequent with empty base): a functor `u : A → B` between
sketches carrying designated cones and cocones of `A` to designated ones of `B`. -/
structure Sequent where
  /-- The sketch of the hypothesis. -/
  A : Sketch.{w}
  /-- The sketch of the conclusion. -/
  B : Sketch.{w}
  /-- The `D`-functor `I → I'` of the lecture. -/
  u : A.obj ⥤ B.obj
  /-- `u` carries designated cones to designated cones. -/
  map_cones : ∀ c ∈ A.cones, c.map u ∈ B.cones
  /-- `u` carries designated cocones to designated cocones. -/
  map_cocones : ∀ c ∈ A.cocones, c.map u ∈ B.cocones

/-- The factorisation condition `σ` holds in `E`: every model `G` of `σ.A` in `E` factors, up to
isomorphism, as `σ.u ⋙ H` with `H` a model of `σ.B`. -/
def Sequent.Holds (σ : Sequent.{w}) (E : Type u) [Category.{v} E] : Prop :=
  ∀ G : σ.A.obj ⥤ E, σ.A.IsModel G → ∃ H : σ.B.obj ⥤ E, σ.B.IsModel H ∧ Nonempty (σ.u ⋙ H ≅ G)

/-- A property of categories (in universes `u`, `v`) is a factorisation property when it is
equivalent to the validity of a set of factorisation conditions (with sketches in universe
`w`). -/
def IsFactorisationProperty (P : (E : Type u) → [Category.{v} E] → Prop) : Prop :=
  ∃ (ι : Type (w + 1)) (σ : ι → Sequent.{w}),
    ∀ (E : Type u) [Category.{v} E], P E ↔ ∀ i, (σ i).Holds E

/-- A property of categories is invariant under equivalence. -/
def IsInvariant (P : (E : Type u) → [Category.{v} E] → Prop) : Prop :=
  ∀ (E E' : Type u) [Category.{v} E] [Category.{v} E'], (E ≌ E') → P E → P E'

/-! ## The trivial category satisfies every factorisation condition -/

section Trivial

variable {E : Type u} [Category.{v} E]

/-- In a nonempty category whose objects are all terminal, every factorisation condition holds:
take for `H` the constant functor; every cone and every cocone is then universal. -/
theorem Sequent.holds_of_forall_isTerminal (σ : Sequent.{w}) [Nonempty E]
    (h : ∀ X : E, Nonempty (IsTerminal X)) : σ.Holds E := by
  have hT : ∀ X : E, IsTerminal X := fun X => (h X).some
  obtain ⟨X₀⟩ := (inferInstance : Nonempty E)
  intro G _
  refine ⟨(Functor.const _).obj X₀, ⟨fun c _ => ⟨?_⟩, fun c _ => ⟨?_⟩⟩, ⟨?_⟩⟩
  · exact { lift := fun s => (hT _).from _
            fac := fun _ _ => (hT _).hom_ext _ _
            uniq := fun _ _ _ => (hT _).hom_ext _ _ }
  · exact { desc := fun s => (hT _).from _
            fac := fun _ _ => (hT _).hom_ext _ _
            uniq := fun _ _ _ => (hT _).hom_ext _ _ }
  · exact NatIso.ofComponents (fun a => (hT _).uniqueUpToIso (hT _))
      (fun _ => (hT _).hom_ext _ _)

/-- The trivial category, with one object and one morphism, in universes `u` and `v`. -/
def TrivialCat : Type u := PUnit

instance : Inhabited TrivialCat.{u} := ⟨PUnit.unit⟩

instance : Category.{v} TrivialCat.{u} where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Every object of the trivial category is terminal. -/
def TrivialCat.isTerminal (X : TrivialCat.{u}) : IsTerminal X :=
  IsTerminal.ofUniqueHom (fun _ => PUnit.unit) (fun _ _ => rfl)

/-- A factorisation property holds in the trivial category. -/
theorem IsFactorisationProperty.trivialCat {P : (E : Type u) → [Category.{v} E] → Prop}
    (hP : IsFactorisationProperty.{w} P) : P TrivialCat.{u} := by
  obtain ⟨ι, σ, h⟩ := hP
  exact (h _).2 fun i => (σ i).holds_of_forall_isTerminal fun X => ⟨TrivialCat.isTerminal X⟩

/-- The property « some object is not terminal ». -/
def HasNonterminal (E : Type u) [Category.{v} E] : Prop :=
  ¬ ∀ X : E, Nonempty (IsTerminal X)

/-- « Some object is not terminal » is invariant under equivalence. -/
theorem isInvariant_hasNonterminal : IsInvariant.{v, u} HasNonterminal := by
  intro E E' _ _ e hE hE'
  refine hE fun X => ?_
  obtain ⟨t⟩ := hE' (e.functor.obj X)
  exact ⟨(t.isTerminalObj e.inverse).ofIso (e.unitIso.app X).symm⟩

/-- « Some object is not terminal » is not a factorisation property. -/
theorem not_isFactorisationProperty_hasNonterminal :
    ¬ IsFactorisationProperty.{w, v, u} HasNonterminal :=
  fun h => h.trivialCat fun X => ⟨TrivialCat.isTerminal X⟩

/-- Not every property of categories invariant under equivalence is a factorisation property. -/
theorem not_forall_isFactorisationProperty :
    ¬ ∀ P : (E : Type u) → [Category.{v} E] → Prop, IsInvariant P →
      IsFactorisationProperty.{w} P :=
  fun h => not_isFactorisationProperty_hasNonterminal (h _ isInvariant_hasNonterminal)

end Trivial

/-! ## A standard instance: having a terminal object -/

section Terminal

/-- The empty sketch. -/
def emptySketch : Sketch.{w} where
  obj := Discrete PEmpty.{w + 1}
  cones := ∅
  cocones := ∅

/-- The sketch with one object `1` and the condition « `1` represents the terminal object »: the
empty cone with vertex `1` is a limit cone. -/
def terminalSketch : Sketch.{w} where
  obj := Discrete PUnit.{w + 1}
  cones :=
    {⟨Discrete PEmpty.{w + 1}, Functor.empty _, ⟨⟨PUnit.unit⟩, { app := fun x => x.as.elim }⟩⟩}
  cocones := ∅

/-- « There is a terminal object », as the factorisation condition `∅ ⊆ {1}` (Jacqmin and
Janelidze, Example 1.11, first sequent). -/
def terminalSequent : Sequent.{w} where
  A := emptySketch
  B := terminalSketch
  u := Functor.empty _
  map_cones := fun _ h => h.elim
  map_cocones := fun _ h => h.elim

/-- The factorisation condition `terminalSequent` holds in `E` exactly when `E` has a terminal
object. -/
theorem terminalSequent_holds_iff (E : Type u) [Category.{v} E] :
    terminalSequent.{w}.Holds E ↔ HasTerminal E := by
  constructor
  · intro h
    obtain ⟨H, ⟨hc, _⟩, _⟩ := h (Functor.empty E) ⟨fun _ h => h.elim, fun _ h => h.elim⟩
    obtain ⟨l⟩ := hc _ rfl
    exact IsTerminal.hasTerminal
      (isLimitEmptyConeEquiv E (H.mapCone _) (asEmptyCone (H.obj ⟨PUnit.unit⟩)) (Iso.refl _) l)
  · intro _ G _
    refine ⟨(Functor.const _).obj (⊤_ E), ⟨?_, fun _ h => h.elim⟩, ⟨Functor.emptyExt _ _⟩⟩
    rintro c rfl
    exact ⟨isLimitEmptyConeEquiv E (asEmptyCone (⊤_ E)) (((Functor.const _).obj (⊤_ E)).mapCone _)
      (Iso.refl _) terminalIsTerminal⟩

end Terminal

end Buffalo.Exactness
