module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Std.Internal.Order.Automation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation of complex points

* `ptEval s : Pt s → X`, `x ↦ x(∗)`, is continuous for the analytic topology (`continuous_ptEval`), from
  the openness of the points landing in a Zariski open (`isOpen_setOf_mem`);

No comparison of analytic and Zariski connected components is used.
-/

open CategoryTheory AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

section eval

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- Evaluation of a complex point at the point of `Spec ℂ`. -/
noncomputable def ptEval (x : Pt s) : X := x.1 default

/-- **Evaluation into the underlying space of the scheme is continuous** for the analytic topology. -/
theorem continuous_ptEval : Continuous (ptEval s) := by
  rw [continuous_def]
  intro O hO
  exact isOpen_setOf_mem s ⟨O, hO⟩

lemma ptEval_map {Y : Scheme.{0}} {t : Y ⟶ SpecC} (f : X ⟶ Y) (hf : f ≫ t = s) (x : Pt s) :
    ptEval t (Pt.map s f hf x) = f (ptEval s x) := rfl

end eval

/-- On a preconnected space, a continuous map has all its values in one connected component. -/
lemma connectedComponents_mk_eq {T Z : Type*} [TopologicalSpace T] [PreconnectedSpace T] [TopologicalSpace Z]
    {f : T → Z} (hf : Continuous f) (a b : T) :
    ConnectedComponents.mk (f a) = ConnectedComponents.mk (f b) := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponent ⟨b, trivial, rfl⟩
    ⟨a, trivial, rfl⟩

end StableAdams.AlgebraicPermutativeCategories
