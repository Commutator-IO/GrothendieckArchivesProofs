/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ClassifyingSite
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Semantics
import Grothendieck.Attr

/-!
# p:noncoh: the two classifying topoi, stated

Problem p:noncoh of the note on the open problems of the Montpellier notes
(`docs/problems/article.tex`; folder 161-2, pp. 39, 41–42, *Algèbre universelle*): the theories
of commutative rings with irreducible spectrum (nilradical prime) and with zero-dimensional
spectrum are geometric; the page says that their classifying topoi are not coherent. Is that
right, and do these topoi have enough points?

The statements use the geometric theories, classifying sites and Morita equivalence of
lean-pool (`LeanPool.ClassifyingTopoi`) and Mathlib's points of a site
(`GrothendieckTopology.HasEnoughPoints`).

## Main definitions

* `IsGeometricPresentation P T`: the geometric theory `T` over the signature of rings has, among
  the commutative rings, exactly the rings with the property `P` as models in `Set`.
* `HasCoherentClassifyingTopos T`: `T` is Morita-equivalent to a coherent theory (finite
  disjunctions only), that is, its classifying topos is coherent.
* `NoncohNilradicalNotCoherent`, `NoncohZeroDimNotCoherent`: for every presentation, the
  classifying topos is not coherent. Status: announced for every presentation by
  hexagon:2612.04461 (AI-produced, checked by no person; its proofs checked line by line by the
  edition), not checked by a specialist; open in Lean.
* `NoncohEnoughPoints`: for every countable presentation, every classifying site has enough
  points. Status: true, by the theorem of Makkai and Reyes (*First Order Categorical Logic*,
  LNM 611, Theorem 6.2.4) on countable geometric theories (the edition's argument, not checked by
  a specialist); open in Lean, the theorem of Makkai and Reyes not being formalised.

## Status in Lean

Open, for both questions. What is proved: neither class of rings is elementary
(`OpenProblems.TopoiStacksNoncoh.not_isAxiomatizable_nilradical_isPrime`,
`OpenProblems.TopoiStacksNoncoh.not_isAxiomatizable_krullDimLE_zero`), and the ring computation
behind non-coherence (`Literature/CategoryTheory/Alderliefste2612_04461NilpotenceIndex.lean`).
What is missing for non-coherence: quasi-compact objects of a topos and their invariance under
equivalence, and the comparison of the classifying site of a coherent theory with a finitary site
(lean-pool constructs classifying sites, not their coherence). For points: the completeness
theorem of Makkai and Reyes for countable geometric theories.

## Choices

* « Coherent topos » is read through the classifying theory: a Grothendieck topos is coherent if
  and only if it classifies a coherent theory (Johnstone, *Sketches of an Elephant*, D3.3), over
  a signature in the same universe.
* The presentations are quantified over: the page names the theories by their models, and
  hexagon:2612.04461 announces non-coherence for every presentation. A presentation is asked to
  have the right models among the commutative rings only; the page's theory (the axioms of
  commutative rings with the extra geometric axiom) is one of them, so each proposition implies
  the page's claim for its theory.
* For points, the presentations are moreover countable (countably many axioms, countable
  disjunctions), as the page's theories are: Makkai and Reyes need countability, and having
  enough points is not invariant under a change of presentation with the same models.

## References

* the note on the open problems (`docs/problems/article.tex`), problem p:noncoh
* A. Grothendieck, folder 161-2, pp. 39, 41–42, *Algèbre universelle*
* M. Makkai, G. E. Reyes, *First Order Categorical Logic*, LNM 611, Springer, 1977, Thm 6.2.4
* hexagon:2612.04461 (AI-produced, checked by no person)
-/

@[expose] public section

open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Ring LeanPool.ClassifyingTopoi

namespace OpenProblems.TopoiStacksCoherence

/-- The geometric theory `T` over the signature of rings presents the property `P` of commutative
rings: its models in `Set`, among the commutative rings with their ring structure, are exactly the
rings with `P`. -/
def IsGeometricPresentation (P : ∀ (R : Type) [CommRing R], Prop)
    (T : GeometricTheory.{0} Language.ring) : Prop :=
  ∀ (R : Type) [CommRing R], (letI := compatibleRingOfRing R; GeometricTheory.IsSetModel T R) ↔ P R

/-- A geometric theory is coherent when its formulas have finite disjunctions only. -/
def IsCoherentTheory {L : Language.{0, 0}} (T : GeometricTheory.{0} L) : Prop :=
  ∀ σ ∈ T, σ.lhs.IsCoherent ∧ σ.rhs.IsCoherent

/-- The classifying topos of `T` is coherent: `T` is Morita-equivalent to a coherent theory. -/
def HasCoherentClassifyingTopos {L : Language.{0, 0}} (T : GeometricTheory.{0} L) : Prop :=
  ∃ (L' : Language.{0, 0}) (T' : GeometricTheory.{0} L'), IsCoherentTheory T' ∧
    MoritaEquivalent T T'

/-- A geometric formula is countable when all its disjunctions are indexed by countable types. -/
def IsCountableFormula {L : Language.{0, 0}} : {n : ℕ} → GeometricFormula.{0} L n → Prop
  | _, .top => True
  | _, .and φ ψ => IsCountableFormula φ ∧ IsCountableFormula ψ
  | _, .iSup (ι := ι) φ => Countable ι ∧ ∀ i, IsCountableFormula (φ i)
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .ex φ => IsCountableFormula φ

/-- A geometric theory is countable: countably many axioms, each with countable disjunctions. -/
def IsCountableTheory {L : Language.{0, 0}} (T : GeometricTheory.{0} L) : Prop :=
  T.Countable ∧ ∀ σ ∈ T, IsCountableFormula σ.lhs ∧ IsCountableFormula σ.rhs

/-- Rings with irreducible spectrum: the nilradical is prime. -/
def NilradicalIsPrime (R : Type) [CommRing R] : Prop :=
  (nilradical R).IsPrime

/-- Rings with zero-dimensional spectrum: Krull dimension at most `0`. -/
def KrullDimLEZero (R : Type) [CommRing R] : Prop :=
  Ring.KrullDimLE 0 R

/-- **p:noncoh, rings with irreducible spectrum** (folder 161-2, pp. 39, 41–42): the classifying
topos of the theory of commutative rings with prime nilradical is not coherent, for every
presentation of that theory.

Status: announced (hexagon:2612.04461, AI-produced, checked by no person: a presentation as a
presheaf topos in which `y(ℤ[i]) × y(ℤ[i])` is not quasi-compact); open in Lean (see the module
docstring). -/
def NoncohNilradicalNotCoherent : Prop :=
  ∀ T : GeometricTheory.{0} Language.ring, IsGeometricPresentation NilradicalIsPrime T →
    ¬ HasCoherentClassifyingTopos T

/-- **p:noncoh, rings with zero-dimensional spectrum** (folder 161-2, pp. 39, 41–42): the
classifying topos of the theory of commutative rings of Krull dimension `≤ 0` is not coherent,
for every presentation.

Status: announced (hexagon:2612.04461: the terminal object is not quasi-compact); open in Lean. -/
def NoncohZeroDimNotCoherent : Prop :=
  ∀ T : GeometricTheory.{0} Language.ring, IsGeometricPresentation KrullDimLEZero T →
    ¬ HasCoherentClassifyingTopos T

/-- **p:noncoh, points** (folder 161-2, pp. 39, 41–42): do these classifying topoi have enough
points? Stated for every countable presentation of either theory and every classifying site.

Status: true, by the theorem of Makkai and Reyes on countable geometric theories (the edition's
argument, not checked by a specialist; the page's presentations are countable, the
nilpotence of `ab` giving a countable disjunction over the exponents); open in Lean. -/
def NoncohEnoughPoints : Prop :=
  ∀ T : GeometricTheory.{0} Language.ring,
    (IsGeometricPresentation NilradicalIsPrime T ∨ IsGeometricPresentation KrullDimLEZero T) →
    IsCountableTheory T →
    ∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C)
      (U : CatStructure Language.ring (Sheaf J Type)), IsClassifyingSite T J U →
      J.HasEnoughPoints.{0}

end OpenProblems.TopoiStacksCoherence
