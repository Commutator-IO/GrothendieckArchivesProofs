/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.SingleObj
import Grothendieck.Attr

/-!
# The classifying space of a category, on the side of spaces (Buffalo 1973, p:classifying)

The third point of the programme of p:classifying (topos course, video `PqCQM3Pcl6Q`, 5:18:59;
`docs/buffalo-open/article.tex`, Problem p:classifying) asks that the homotopy type of the
classifying topos of a structure be a classifying space of the structure. For groups and small
categories it is a theorem of Moerdijk (*Classifying spaces and classifying topoi*, LNM 1616): the
presheaf topos on a small category `C`, which classifies the flat functors on `Cᵒᵖ` (for
`C = SingleObj G`, the `G`-torsors), has the weak homotopy type of the classifying space
`B C = |N C|`.

That theorem cannot be stated with the libraries of this repository: neither Mathlib nor
lean-pool defines the homotopy type of a topos (its shape, through hypercovers or through the
Artin–Mazur pro-homotopy type, or the weak homotopy type through points and the
Grothendieck–Verdier homotopy groups), nor weak homotopy equivalences between such an object and
a topological space. What both sides of the theorem have in the libraries is recorded here.

* The topos side. lean-pool proves that the presheaf topos on `SingleObj G` classifies the theory
  of `G`-torsors (`LeanPool.ClassifyingTopoi.isClassifyingSite_genericTorsor`, in
  `LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Examples.TorsorClassification`), and that the
  theories of `G`- and `H`-torsors are Morita equivalent exactly when `G ≃* H`
  (`LeanPool.ClassifyingTopoi.moritaEquivalent_torsorTheory_iff`).
* The space side. Mathlib has the nerve `nerve C`, the geometric realisation `SSet.toTop`, and
  the homotopy category of a simplicial set `SSet.hoFunctor`, left adjoint to the nerve with
  invertible counit (`nerveFunctorCompHoFunctorIso`).

## Main definitions and results

* `classifyingSpace C`: the classifying space `|N C|` of a small category, the geometric
  realisation of its nerve; for a group, `classifyingSpace (SingleObj G)` is `B G`.
* `homotopyCategory_nerve`: the homotopy category of `N C` is `C` again. For `C = SingleObj G`
  (`homotopyCategory_nerve_singleObj`) the nerve of `G` has homotopy category `G`, the
  combinatorial form of « `π₁ (B G) = G` ». This is Mathlib's `nerveFunctorCompHoFunctorIso`,
  restated for the record; it says nothing about the topos.

## Not formalised

* The homotopy type of a topos, and Moerdijk's weak equivalence between the presheaf topos on `C`
  and `classifyingSpace C`.
* The identification of the fundamental group of `SSet.toTop.obj (nerve (SingleObj G))` with
  `G` in Mathlib's `FundamentalGroupoid`; only the homotopy category of the simplicial set is
  used above.

## References

* the Buffalo lectures (1973), topos course, video `PqCQM3Pcl6Q`, 5:18:59
* the note on the open problems of the Buffalo lectures (`docs/buffalo-open/article.tex`),
  Problem p:classifying
* I. Moerdijk, *Classifying spaces and classifying topoi*, Lecture Notes in Math. 1616 (1995)
-/

@[expose] public section

open CategoryTheory

universe u

namespace Buffalo.ClassifyingSpaceNerve

/-- The classifying space `B C = |N C|` of a small category `C`: the geometric realisation of
its nerve. For a group `G`, `classifyingSpace (SingleObj G)` is the classifying space `B G`. -/
noncomputable abbrev classifyingSpace (C : Type u) [Category.{u} C] : TopCat.{u} :=
  SSet.toTop.obj (nerve C)

/-- The homotopy category of the nerve of a small category `C` is `C`. -/
@[buffalo "PqCQM3Pcl6Q-19139"]
theorem homotopyCategory_nerve (C : Type u) [Category.{u} C] :
    Nonempty (SSet.hoFunctor.obj (nerve C) ≅ Cat.of C) :=
  ⟨nerveFunctorCompHoFunctorIso.app (Cat.of C)⟩

/-- The homotopy category of the nerve of a group `G`, seen as a category with one object, is
`G`: the combinatorial form of `π₁ (B G) = G`. -/
@[buffalo "PqCQM3Pcl6Q-19139"]
theorem homotopyCategory_nerve_singleObj (G : Type) [Group G] :
    Nonempty (SSet.hoFunctor.obj (nerve (SingleObj G)) ≅ Cat.of (SingleObj G)) :=
  homotopyCategory_nerve (SingleObj G)

end Buffalo.ClassifyingSpaceNerve
