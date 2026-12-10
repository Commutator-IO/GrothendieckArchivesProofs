/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Unconditional
import Grothendieck.Attr

/-!
# Classifying topoi: the programme of the Buffalo lectures, for geometric theories

In the topos course (video `PqCQM3Pcl6Q`, 5:18:59) the lecturer sets out a programme: every type
of algebraic structure, in a broad sense, should have a classifying topos with a universal model;
added axioms should correspond to subtopoi; and the homotopy type of the classifying topos should
be a classifying space of the structure. The note on the open problems of the Buffalo lectures
(`docs/buffalo-open/article.tex`, p:classifying) records that the first two points are theorems
for geometric theories. This file states them for the geometric theories of lean-pool's
classifying-topoi library, which proves them.

## Main results

* `exists_classifyingTopos`: every geometric theory has a classifying topos with a universal
  model, the topos of sheaves on a small site.
* `exists_topology_of_quotient`: adding axioms to the theory gives a finer topology on the same
  site, that is a subtopos, which classifies the larger theory with the sheafified universal
  model.
* `exists_quotient_of_topology`: conversely every finer topology, that is every subtopos,
  classifies the theory with some added axioms.

## Implementation notes

« Type of algebraic structure, in a broad sense » is read as a geometric theory over a first-order
language: axioms `φ ⊢ ψ` with `φ`, `ψ` built from atomic formulas by finite conjunctions,
arbitrary disjunctions and existential quantifiers. A subtopos of `Sh(C, J)` is given by a
topology `J'` finer than `J`, and its inclusion by sheafification.

Not formalised: the third point of the programme, on the homotopy type of the classifying topos,
which the note records for groups and for categories.

## References

* the Buffalo lectures (1973), topos course
* the note on the open problems of the Buffalo lectures (`docs/buffalo-open/article.tex`)
-/

@[expose] public section

open CategoryTheory FirstOrder FirstOrder.Language LeanPool.ClassifyingTopoi

universe u₁ u₂ u

namespace Buffalo.ClassifyingTopoi

variable {L : Language.{u₁, u₂}}

/-- **p:classifying, first point.** Every geometric theory has a classifying topos with a
universal model: a small site `(C, J)` and a model `U` of the theory in `Sh(C, J)` such that the
models in any sheaf topos are the inverse images of `U`. -/
@[buffalo "PqCQM3Pcl6Q-19139"]
theorem exists_classifyingTopos (T : GeometricTheory.{max u₁ u₂ u} L) :
    ∃ (C : Type (max u₁ u₂ u)) (_ : SmallCategory C) (J : GrothendieckTopology C)
      (U : CatStructure L (Sheaf J (Type (max u₁ u₂ u)))), IsClassifyingSite T J U :=
  exists_isClassifyingSite.{u₁, u₂, u} T

variable {T : GeometricTheory.{max u₁ u₂ u} L} {C : Type (max u₁ u₂ u)} [SmallCategory C]
  {J : GrothendieckTopology C} {U : CatStructure L (Sheaf J (Type (max u₁ u₂ u)))}

/-- **p:classifying, second point: added axioms give a subtopos.** If `(C, J)` with `U`
classifies `T` and `T'` has more axioms, some topology `J'` finer than `J` classifies `T'`, with
the sheafified universal model. -/
@[buffalo "PqCQM3Pcl6Q-19139"]
theorem exists_topology_of_quotient {T' : GeometricTheory.{max u₁ u₂ u} L}
    (hU : IsClassifyingSite T J U) (hT : T ⊆ T') :
    ∃ J' : GrothendieckTopology C, J ≤ J' ∧
      IsClassifyingSite T' J'
        (U.map (sheafToPresheaf J (Type (max u₁ u₂ u)) ⋙
          presheafToSheaf J' (Type (max u₁ u₂ u)))) :=
  hU.exists_quotient_topology hT

/-- **p:classifying, second point: a subtopos comes from added axioms.** If `(C, J)` with `U`
classifies `T`, every topology `J'` finer than `J` classifies a theory `T'` with more axioms,
with the sheafified universal model. -/
@[buffalo "PqCQM3Pcl6Q-19139"]
theorem exists_quotient_of_topology {J' : GrothendieckTopology C}
    (hU : IsClassifyingSite T J U) (hJ : J ≤ J') :
    ∃ T' : GeometricTheory.{max u₁ u₂ u} L, T ⊆ T' ∧
      IsClassifyingSite T' J'
        (U.map (sheafToPresheaf J (Type (max u₁ u₂ u)) ⋙
          presheafToSheaf J' (Type (max u₁ u₂ u)))) :=
  IsClassifyingSite.exists_quotient_theory.{u₁, u₂, u} hU hJ

end Buffalo.ClassifyingTopoi
