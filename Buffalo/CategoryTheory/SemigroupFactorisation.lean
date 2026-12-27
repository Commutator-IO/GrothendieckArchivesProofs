/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Buffalo
import Grothendieck.Attr

/-!
# « Every semigroup object is a monoid » is a factorisation property (p:exactness)

The second question of p:exactness (Buffalo lectures, topos course, video `PqCQM3Pcl6Q`, 8:46:26)
asks whether « every semigroup object is a monoid » is an exactness property. Read with the
factorisation conditions of Jacqmin and Janelidze (`Buffalo/CategoryTheory/ExactnessSequents.lean`)
it is: the property holds exactly in the trivial categories
(`Buffalo.SemigroupObjects.everySemigroupIsMonoid_iff`), and triviality is the conjunction of two
factorisation conditions, « there is a terminal object » (`Buffalo.Exactness.terminalSequent`) and
« every object is terminal » (`allTerminalSequent`, the sketch with one object made terminal).

## Main results

* `OpenProblems.Buffalo.allTerminalSequent_holds_iff`: the second condition holds in `E` exactly
  when every object of `E` is terminal.
* `OpenProblems.Buffalo.semigroupsAreMonoidsIsFactorisationProperty`: the proposition
  `OpenProblems.Buffalo.SemigroupsAreMonoidsIsFactorisationProperty`, proved.

## References

* the Buffalo lectures (1973), video `PqCQM3Pcl6Q` (8:38:47, 8:46:26)
* the edition's note on the open problems, `docs/buffalo-open/article.tex`, p:exactness
* Z. Janelidze, P.-A. Jacqmin, exactness sequents (2021)
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Buffalo.Exactness Buffalo.SemigroupObjects

namespace OpenProblems.Buffalo

/-- The sketch with one object and no condition. -/
def oneObjectSketch : Sketch.{w} where
  obj := Discrete PUnit.{w + 1}
  cones := ∅
  cocones := ∅

/-- « Every object is terminal », as the factorisation condition along the identity from the
sketch with one object to the sketch with one object made terminal. -/
def allTerminalSequent : Sequent.{w} where
  A := oneObjectSketch
  B := terminalSketch
  u := 𝟭 _
  map_cones := fun _ h => h.elim
  map_cocones := fun _ h => h.elim

/-- The factorisation condition `allTerminalSequent` holds in `E` exactly when every object of `E`
is terminal. -/
theorem allTerminalSequent_holds_iff (E : Type u) [Category.{v} E] :
    allTerminalSequent.{w}.Holds E ↔ ∀ X : E, Nonempty (IsTerminal X) := by
  constructor
  · intro h X
    obtain ⟨H, ⟨hc, _⟩, ⟨e⟩⟩ :=
      h ((Functor.const _).obj X) ⟨fun _ h => h.elim, fun _ h => h.elim⟩
    obtain ⟨l⟩ := hc _ rfl
    have hH : IsTerminal (H.obj ⟨PUnit.unit⟩) :=
      isLimitEmptyConeEquiv E (H.mapCone _) (asEmptyCone (H.obj ⟨PUnit.unit⟩)) (Iso.refl _) l
    exact ⟨hH.ofIso (e.app ⟨PUnit.unit⟩)⟩
  · intro h G _
    refine ⟨G, ⟨?_, fun _ h => h.elim⟩, ⟨Iso.refl _⟩⟩
    rintro c rfl
    exact ⟨isLimitEmptyConeEquiv E (asEmptyCone (G.obj ⟨PUnit.unit⟩)) (G.mapCone _)
      (Iso.refl _) (h _).some⟩

/-- In a nonempty category whose objects are all terminal, every functor has a limit. -/
theorem hasLimit_of_forall_isTerminal {E : Type u} [Category.{v} E] (X₀ : E)
    (h : ∀ X : E, Nonempty (IsTerminal X)) {J : Type*} [Category* J] (F : J ⥤ E) :
    HasLimit F :=
  ⟨⟨{ cone := { pt := X₀, π :=
        { app j := (h (F.obj j)).some.from X₀
          naturality _ _ _ := (h _).some.hom_ext _ _ } }
      isLimit :=
        { lift s := (h X₀).some.from s.pt
          fac _ _ := (h _).some.hom_ext _ _
          uniq _ _ _ := (h X₀).some.hom_ext _ _ } }⟩⟩

/-- `SemigroupsAreMonoids E` holds exactly when `E` has a terminal object and every object of `E`
is terminal. -/
theorem semigroupsAreMonoids_iff (E : Type u) [Category.{v} E] :
    SemigroupsAreMonoids E ↔ HasTerminal E ∧ ∀ X : E, Nonempty (IsTerminal X) := by
  constructor
  · rintro ⟨hT, hP, h⟩
    exact ⟨hT, everySemigroupIsMonoid_iff.mp h⟩
  · rintro ⟨hT, h⟩
    have hP : HasBinaryProducts E :=
      ⟨fun F => hasLimit_of_forall_isTerminal (⊤_ E) h F⟩
    exact ⟨hT, hP, everySemigroupIsMonoid_iff.mpr h⟩

/-- **p:exactness, second question, answered yes** (as read in
`SemigroupsAreMonoidsIsFactorisationProperty`): « every semigroup object is a monoid », with
finite products, is the conjunction of the factorisation conditions « there is a terminal
object » and « every object is terminal ». -/
theorem semigroupsAreMonoidsIsFactorisationProperty :
    SemigroupsAreMonoidsIsFactorisationProperty.{u, v} := by
  refine ⟨ULift Bool, fun i => if i.down then terminalSequent else allTerminalSequent,
    fun E _ => ?_⟩
  rw [semigroupsAreMonoids_iff, ← terminalSequent_holds_iff.{0}, ← allTerminalSequent_holds_iff.{0}]
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨b⟩
    cases b
    · exact h₂
    · exact h₁
  · intro h
    exact ⟨h ⟨true⟩, h ⟨false⟩⟩

end OpenProblems.Buffalo
